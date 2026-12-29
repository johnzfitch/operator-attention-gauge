"""
s1_sym3_task.py -- THE SYM^3 TASK.

Part IV.4 of the superseding-paper findings ends: "a task whose labels live in the
Sym^3 direction is required to test Thm:sym3 at all."  CIFAR-100 cannot see the
structure (gauge proposition, flat kappa across all 111 runs).  This builds the
task that can.

TASK.  A triple of carrier elements (a,b,c) in J^o = R^26.  Let x = a (x) b (x) c
in V^(x)3 = R^17576.  Let C be a 273 x-column orthonormal block of V^(x)3.  The
label is the linear functional

        y = C^T x   in R^273 .

Seven target blocks C, from s0_sym3_theory.py:
    sym3        the Sym^3 copy of the 273              (100% totally symmetric)
    lam3        the Lambda^3 copy                      (100% totally antisym)
    delta273    the cyclic-Jacobiator copy im(O)       (2/3 sign, 1/3 standard)
    f4xV273     the V (x) f4 copy                      (2/3 sign, 1/3 standard)
    rand273     a generic 273-dim subspace of V^(x)3   (mixed)
    symfull273  a generic 273-dim subspace of Sym^3 V  (100% symmetric)
    antifull273 a generic 273-dim subspace of Lam^3 V  (100% antisym)

The last two separate "the obstruction is about the 273" from "the obstruction is
about total symmetry".  The theory says only the second reading is right.

ARMS.  Eleven.  The degree-two channel is the whole point:
    wedge_lin      [ w(a,b)(x)c , a(x)w(b,c) ] -> linear      row space = (Sym^3 V)^perp
    wedge12_lin    [ w(a,b)(x)c ] only         -> linear      row space = im(I-tau12)
    sym12_lin      [ s(a,b)(x)c ] only         -> linear      row space = im(I+tau12)
    sym_lin        [ s(a,b)(x)c , a(x)s(b,c) ] -> linear      row space = (Lam^3 V)^perp
    both_lin       concat of the two           -> linear      row space = everything
    full_lin       a(x)b(x)c                   -> linear      ceiling, solves any target
    wedge_pad_lin  wedge + a fixed sign-permuted copy of itself, padded to the
                   width of both_lin -> linear.  Identical readout parameter count
                   to both_lin, zero additional information.
    wedge_mlp      wedge features -> 2-hidden-layer MLP.  Does NONLINEARITY rescue
                   a target the linear span cannot reach?
    sym_mlp        symmetric features -> MLP
    wedge_mlp_res  [wedge features, a, b, c] -> MLP.  The realistic architecture:
                   a residual path that carries the raw slots alongside the wedge.
    mlp_raw        concat(a,b,c) -> MLP, no bilinear structure at all.

DESIGNS.  Both of the two the lab asked for, plus one control:
    sampled      inputs ARE sampled carrier elements, a,b,c ~ N(0, I_26), fresh
                 every batch.  E[x x^T] = I, so the best achievable R^2 of every
                 linear arm is known in closed form BEFORE training
                 (s0_sym3_theory.py).  Training is a verification, not a probe.
    learned      inputs are LEARNED.  A vocabulary of 64 entities has hidden true
                 carriers v_i (never shown).  An example is an id triple (i,j,k);
                 the label is C^T (v_i (x) v_j (x) v_k).  The model holds a free
                 embedding table and must discover a representation.  70/30 split
                 over the 262144 triples; the test set is held-out COMBINATIONS.
    learned64    a 64-dimensional entity table followed by a shared residual
                 64->26 per-slot recoder.  This is a reparameterisation/control,
                 not a larger attainable table of 26-dimensional channel values.
    learnedwide  the degree-two channel itself runs at 39 dimensions, so this is
                 the design that genuinely enlarges the channel representation.
    fixed_true   embeddings frozen at the true carriers, same finite vocabulary.
                 Separates "learned representation" from "finite vocabulary".

WHAT THE LEARNED DESIGN TESTS THAT THE SAMPLED ONE DOES NOT.  For a linear readout
the obstruction is representation-independent, and the proof does not go through
the carrier at all:  w(e_i,e_j) = -w(e_j,e_i) for ANY embedding table e, so a
wedge-in-(1,2) model computes a function antisymmetric in the first two ids, and a
wedge-in-(2,3) model one antisymmetric in the last two.  A sum of the two,
symmetrised, is zero.  The sym3 label is a symmetric function of the three ids.
Thus the learned-input wedge arm has zero totally symmetric component for every
embedding.  A hash-filtered, non-orbit-closed evaluation distribution can still
correlate the two function classes, so an empirical R^2 of exactly zero does not
follow off the exchangeable `sampled` design.  `learnedwide` checks the same
algebraic restriction with a genuinely wider channel.

Each run record contains per-step curves and final per-component R^2, and the full
test predictions are dumped.  For eligible 26-dimensional linear arms the pulled-
back functional Phi (17576 x 273) is also saved.  Learned-coordinate Phi is not
directly comparable with the true-carrier target C; checkpoints and standalone
readout weights were not saved.
"""
import os
import sys
import json
import time
import argparse
import numpy as np
import torch
import torch.nn as nn

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from cf_core import DUMP                                              # noqa: E402
import s0_sym3_theory as TH                                           # noqa: E402

OUT = os.path.join(DUMP, "raw", "s1_sym3")
RUNS = os.path.join(OUT, "runs")
os.makedirs(RUNS, exist_ok=True)
DEV = "cuda" if torch.cuda.is_available() else "cpu"
torch.backends.cuda.matmul.allow_tf32 = False        # exact fp32; the numbers matter
torch.backends.cudnn.allow_tf32 = False

N = 26
N3 = N ** 3
M_OUT = 273
# 512 entities => 1.34e8 triples against a 4.6M-parameter readout, so the id
# designs cannot be solved by memorising combinations; the model has to find a
# representation.  A first pass at VOCAB=64 (2.6e5 triples) let every arm
# overfit the training combinations and generalise at R^2 ~ -0.06 even on the
# REACHABLE control, which makes the unreachable cell uninterpretable.
VOCAB = 512
WIDE_DIM = 39                       # 1.5 x carrier, for the learnedwide design

TARGETS = ("sym3", "lam3", "delta273", "f4xV273",
           "rand273", "symfull273", "antifull273")

ARMS = {
    "wedge_lin":     dict(feat="wedge",     head="lin"),
    "wedge12_lin":   dict(feat="wedge12",   head="lin"),
    "sym12_lin":     dict(feat="sym12",     head="lin"),
    "sym_lin":       dict(feat="sym",       head="lin"),
    "both_lin":      dict(feat="both",      head="lin"),
    "full_lin":      dict(feat="full",      head="lin"),
    "wedge_pad_lin": dict(feat="wedge_pad", head="lin"),
    "wedge_mlp":     dict(feat="wedge",     head="mlp"),
    "sym_mlp":       dict(feat="sym",       head="mlp"),
    "wedge_mlp_res": dict(feat="wedge_res", head="mlp"),
    "mlp_raw":       dict(feat="raw",       head="mlp"),
}
LINEAR_ARMS = [k for k, v in ARMS.items() if v["head"] == "lin"]

DESIGNS = ("sampled", "learned", "learned64", "learnedwide", "fixed_true")


# ===========================================================================
# feature maps
# ===========================================================================
IU = torch.triu_indices(N, N, offset=1)          # 325 pairs i<j  (cf_core order)
IS = torch.triu_indices(N, N, offset=0)          # 351 pairs i<=j
NW, NS = IU.shape[1], IS.shape[1]                # 325, 351


def feat_dim(kind, d=N):
    nw, ns = d * (d - 1) // 2, d * (d + 1) // 2
    return {"wedge": 2 * nw * d, "sym": 2 * ns * d,
            "wedge12": nw * d, "sym12": ns * d,
            "both": 2 * nw * d + 2 * ns * d, "full": d ** 3,
            "wedge_pad": 2 * nw * d + 2 * ns * d,
            "wedge_res": 2 * nw * d + 3 * d, "raw": 3 * d}[kind]


class Featuriser(nn.Module):
    """
    (a,b,c) -> the arm's feature vector.  No parameters except the fixed pad.
    `d` is the dimension the degree-two channel runs at; it is the carrier
    dimension 26 for every design except learnedwide, where the model is given a
    genuinely WIDER wedge (d = 39) to test whether a different representation
    resurrects the branch.
    """

    def __init__(self, kind, seed=0, d=N):
        super().__init__()
        self.kind = kind
        self.d = d
        iu = torch.triu_indices(d, d, offset=1)
        isy = torch.triu_indices(d, d, offset=0)
        self.nw, self.ns = iu.shape[1], isy.shape[1]
        self.register_buffer("ii", iu[0].clone())
        self.register_buffer("jj", iu[1].clone())
        self.register_buffer("si", isy[0].clone())
        self.register_buffer("sj", isy[1].clone())
        self.dim = feat_dim(kind, d)
        if kind == "wedge_pad":
            # a fixed random sign-permutation remix of the wedge features, tiled
            # to the extra width.  Carries exactly zero information beyond the
            # wedge; exists only to match both_lin's readout parameter count.
            g = torch.Generator().manual_seed(seed)
            nw = 2 * self.nw * d
            extra = self.dim - nw
            self.register_buffer("pad_idx", torch.randint(0, nw, (extra,), generator=g))
            self.register_buffer("pad_sgn",
                                 (torch.randint(0, 2, (extra,), generator=g) * 2 - 1
                                  ).float())

    def _wedge(self, a, b, c):
        w12 = a[:, self.ii] * b[:, self.jj] - a[:, self.jj] * b[:, self.ii]
        w23 = b[:, self.ii] * c[:, self.jj] - b[:, self.jj] * c[:, self.ii]
        f1 = (w12[:, :, None] * c[:, None, :]).reshape(a.shape[0], -1)
        f2 = (a[:, :, None] * w23[:, None, :]).reshape(a.shape[0], -1)
        return torch.cat([f1, f2], 1)

    def _sym(self, a, b, c):
        s12 = a[:, self.si] * b[:, self.sj] + a[:, self.sj] * b[:, self.si]
        s23 = b[:, self.si] * c[:, self.sj] + b[:, self.sj] * c[:, self.si]
        f1 = (s12[:, :, None] * c[:, None, :]).reshape(a.shape[0], -1)
        f2 = (a[:, :, None] * s23[:, None, :]).reshape(a.shape[0], -1)
        return torch.cat([f1, f2], 1)

    def _wedge12(self, a, b, c):
        w12 = a[:, self.ii] * b[:, self.jj] - a[:, self.jj] * b[:, self.ii]
        return (w12[:, :, None] * c[:, None, :]).reshape(a.shape[0], -1)

    def _sym12(self, a, b, c):
        s12 = a[:, self.si] * b[:, self.sj] + a[:, self.sj] * b[:, self.si]
        return (s12[:, :, None] * c[:, None, :]).reshape(a.shape[0], -1)

    def forward(self, a, b, c):
        k = self.kind
        if k == "wedge":
            return self._wedge(a, b, c)
        if k == "sym":
            return self._sym(a, b, c)
        if k == "wedge12":
            return self._wedge12(a, b, c)
        if k == "sym12":
            return self._sym12(a, b, c)
        if k == "both":
            return torch.cat([self._wedge(a, b, c), self._sym(a, b, c)], 1)
        if k == "full":
            return (a[:, :, None, None] * b[:, None, :, None]
                    * c[:, None, None, :]).reshape(a.shape[0], -1)
        if k == "wedge_pad":
            w = self._wedge(a, b, c)
            return torch.cat([w, w[:, self.pad_idx] * self.pad_sgn], 1)
        if k == "wedge_res":
            return torch.cat([self._wedge(a, b, c), a, b, c], 1)
        if k == "raw":
            return torch.cat([a, b, c], 1)
        raise ValueError(k)


def tensor_x(a, b, c):
    return (a[:, :, None, None] * b[:, None, :, None]
            * c[:, None, None, :]).reshape(a.shape[0], -1)


# ===========================================================================
# the adjoint: what functional did a LINEAR arm actually learn?
# ===========================================================================
def phi_from_readout(kind, Weff, pad_idx=None, pad_sgn=None):
    """
    Weff : (273, nfeat) readout already divided by the feature scale, so that
           prediction_alpha(x) = sum_f Weff[alpha,f] * F_f(a,b,c).
    Returns Phi (17576, 273) with  prediction_alpha(x) = <Phi[:,alpha], x>,
    directly comparable to the target block C.
    """
    m = Weff.shape[0]
    Phi = torch.zeros(N, N, N, m, device=Weff.device, dtype=torch.float64)
    W = Weff.double()
    ii, jj = IU[0].to(Weff.device), IU[1].to(Weff.device)
    si, sj = IS[0].to(Weff.device), IS[1].to(Weff.device)

    def add_wedge(Wb):
        # Wb: (m, NW, N)  slot-12 block:  functional  x_{i j c} - x_{j i c}
        B1 = Wb.permute(1, 2, 0)                                # (NW, N, m)
        Phi.index_put_((ii, jj), B1, accumulate=True)
        Phi.index_put_((jj, ii), -B1, accumulate=True)

    def add_wedge23(Wb):
        # Wb: (m, N, NW)  slot-23 block:  functional  x_{c i j} - x_{c j i}
        B2 = Wb.permute(1, 2, 0)                                # (N, NW, m)
        for q in range(NW):
            Phi[:, ii[q], jj[q], :] += B2[:, q, :]
            Phi[:, jj[q], ii[q], :] -= B2[:, q, :]

    def add_sym(Wb):
        B1 = Wb.permute(1, 2, 0)                                # (NS, N, m)
        Phi.index_put_((si, sj), B1, accumulate=True)
        Phi.index_put_((sj, si), B1, accumulate=True)

    def add_sym23(Wb):
        B2 = Wb.permute(1, 2, 0)                                # (N, NS, m)
        for q in range(NS):
            Phi[:, si[q], sj[q], :] += B2[:, q, :]
            Phi[:, sj[q], si[q], :] += B2[:, q, :]

    if kind == "wedge12":
        add_wedge(W.reshape(m, NW, N))
        return Phi.reshape(N3, m)
    if kind == "sym12":
        add_sym(W.reshape(m, NS, N))
        return Phi.reshape(N3, m)

    off = 0
    if kind in ("wedge", "both", "wedge_pad", "wedge_res"):
        if kind == "wedge_pad":
            nw = 2 * NW * N
            Wc = W[:, :nw].clone()
            Wp = W[:, nw:]
            Wc.index_add_(1, pad_idx, Wp * pad_sgn[None, :])
            W = torch.cat([Wc, torch.zeros_like(Wp)], 1)
        add_wedge(W[:, :NW * N].reshape(m, NW, N))
        add_wedge23(W[:, NW * N:2 * NW * N].reshape(m, N, NW))
        off = 2 * NW * N
    if kind in ("sym", "both"):
        add_sym(W[:, off:off + NS * N].reshape(m, NS, N))
        add_sym23(W[:, off + NS * N:off + 2 * NS * N].reshape(m, N, NS))
    if kind == "full":
        Phi += W.T.reshape(N, N, N, m)
    return Phi.reshape(N3, m)


# ===========================================================================
# data
# ===========================================================================
class Task:
    """Holds the target block C and the input design."""

    def __init__(self, target, design, seed=0):
        self.target, self.design, self.seed = target, design, seed
        Ts = TH.load_targets()
        self.C = torch.as_tensor(Ts[target], dtype=torch.float32, device=DEV)
        self.C64 = torch.as_tensor(Ts[target], dtype=torch.float64, device=DEV)
        g = torch.Generator(device="cpu").manual_seed(1234 + seed)
        self.chan_dim = WIDE_DIM if design == "learnedwide" else N
        if design == "sampled":
            self.emb_dim = N
            self.vocab = None
        else:
            self.emb_dim = (WIDE_DIM if design == "learnedwide"
                            else 64 if design == "learned64" else N)
            v = torch.randn(VOCAB, N, generator=g)
            v = v / v.norm(dim=1, keepdim=True)
            self.true = v.to(DEV)                       # hidden true carriers
            # deterministic 70/30 split over ALL VOCAB^3 combinations, by hash,
            # so train batches can be drawn by rejection from an effectively
            # infinite stream and the test set is genuinely held-out COMBINATIONS
            self.vocab = VOCAB
            cand = (torch.arange(8192 * 40, device=DEV) * 7919) % VOCAB ** 3
            held = self._hash(cand)
            self.te_idx = cand[held][:8192]
            self.tr_eval_idx = cand[~held][:8192]

    @staticmethod
    def _hash(flat):
        """True == held out.  Deterministic, combination-level, 30%."""
        h = (flat.to(torch.int64) * 2654435761) % 1000003
        return (h % 10) < 3

    def _ids(self, flat):
        k = flat % VOCAB
        j = (flat // VOCAB) % VOCAB
        i = flat // (VOCAB * VOCAB)
        return i, j, k

    def batch(self, n, gen, split="train"):
        """Returns (a,b,c) true carriers for the label, and the model input."""
        if self.design == "sampled":
            abc = torch.randn(3, n, N, generator=gen, device=DEV)
            return abc[0], abc[1], abc[2], None
        if split == "train":
            # rejection-sample from the full grid until n training triples
            out = []
            got = 0
            while got < n:
                f = torch.randint(0, VOCAB ** 3, (2 * n,), generator=gen,
                                  device=DEV)
                f = f[~self._hash(f)]
                out.append(f)
                got += f.shape[0]
            sel = torch.cat(out)[:n]
        else:
            sel = self.te_idx
        i, j, k = self._ids(sel)
        return self.true[i], self.true[j], self.true[k], (i, j, k)

    def labels(self, a, b, c):
        return tensor_x(a, b, c) @ self.C


class Model(nn.Module):
    def __init__(self, arm, task, seed=0, hidden=1024):
        super().__init__()
        cfg = ARMS[arm]
        self.arm, self.cfg = arm, cfg
        torch.manual_seed(seed)
        self.design = task.design
        if task.design == "sampled":
            self.emb = None
            in_dim = N
        else:
            self.emb = nn.Embedding(VOCAB, task.emb_dim)
            # scale so the slot that ENTERS the degree-two channel has unit norm,
            # not the raw table: with a 64->26 orthogonal recoder the raw scaling
            # leaves the channel input at norm sqrt(26/64) = 0.64
            nn.init.normal_(self.emb.weight, std=1.0 / np.sqrt(task.chan_dim))
            if task.design == "fixed_true":
                with torch.no_grad():
                    self.emb.weight.copy_(task.true)
                self.emb.weight.requires_grad_(False)
            in_dim = task.emb_dim
        # learned64: a residual nonlinear per-slot recoder down to the carrier
        # dimension.  Despite its parametrisation, one vector is still assigned
        # to each finite-vocabulary entity after the shared map, so this does not
        # enlarge the attainable 512 x 26 channel table.  learnedwide has no
        # recoder: the degree-two channel itself runs at WIDE_DIM.
        self.chan_dim = task.chan_dim
        # A bare MLP recoder is untrainable here: measured, it collapses to zero
        # output at every lr in {3e-3, 1e-2, 3e-2, 1e-1}.  So the recoder is
        # residual with a ZERO-initialised nonlinear branch -- at step 0 it is
        # exactly the linear reparameterisation (same function class as the
        # `learned` design, which does train), and it can only add from there.
        if in_dim != self.chan_dim:
            self.pre_lin = nn.Linear(in_dim, self.chan_dim, bias=False)
            nn.init.orthogonal_(self.pre_lin.weight)
            self.pre_mlp = nn.Sequential(nn.Linear(in_dim, 256), nn.GELU(),
                                         nn.Linear(256, 256), nn.GELU(),
                                         nn.Linear(256, self.chan_dim))
            nn.init.zeros_(self.pre_mlp[-1].weight)
            nn.init.zeros_(self.pre_mlp[-1].bias)
            self.pre = True
        else:
            self.pre = None
        self.f = Featuriser(cfg["feat"], seed, d=self.chan_dim)
        self.register_buffer("scale", torch.ones(self.f.dim))
        d = self.f.dim
        if cfg["head"] == "lin":
            self.head = nn.Linear(d, M_OUT, bias=True)
            nn.init.zeros_(self.head.weight)
            nn.init.zeros_(self.head.bias)
        else:
            h = 2048 if cfg["feat"] == "raw" else hidden
            layers = [nn.Linear(d, h), nn.GELU(), nn.Linear(h, h), nn.GELU()]
            if cfg["feat"] == "raw":
                layers += [nn.Linear(h, h), nn.GELU()]
            layers += [nn.Linear(h, M_OUT)]
            self.head = nn.Sequential(*layers)

    def slots(self, a, b, c, ids):
        if self.emb is None:
            return a, b, c
        i, j, k = ids
        e = self.emb(torch.stack([i, j, k]))
        if self.pre is not None:
            e = self.pre_lin(e) + self.pre_mlp(e)
        return e[0], e[1], e[2]

    def features(self, a, b, c, ids):
        return self.f(*self.slots(a, b, c, ids))

    def forward(self, a, b, c, ids):
        return self.head(self.features(a, b, c, ids) / self.scale)


# ===========================================================================
# train / eval
# ===========================================================================
def evaluate(model, task, gen, n=8192, chunk=1024, want_pred=False, on="test"):
    """on='test' = held-out combinations (or fresh samples); on='train' = seen."""
    model.eval()
    ys, ps = [], []
    with torch.no_grad():
        if task.design == "sampled":
            g2 = torch.Generator(device=DEV).manual_seed(999 if on == "test" else 31)
            for s in range(0, n, chunk):
                a, b, c, ids = task.batch(min(chunk, n - s), g2, "test")
                ys.append(task.labels(a, b, c))
                ps.append(model(a, b, c, ids))
        else:
            pool = task.te_idx if on == "test" else task.tr_eval_idx
            i, j, k = task._ids(pool)
            for s in range(0, pool.shape[0], chunk):
                sl = slice(s, s + chunk)
                a, b, c = task.true[i[sl]], task.true[j[sl]], task.true[k[sl]]
                ys.append(task.labels(a, b, c))
                ps.append(model(a, b, c, (i[sl], j[sl], k[sl])))
    y = torch.cat(ys)
    p = torch.cat(ps)
    model.train()
    sse = ((y - p) ** 2).sum()
    sst0 = (y ** 2).sum()
    sstm = ((y - y.mean(0, keepdim=True)) ** 2).sum()
    per = 1.0 - ((y - p) ** 2).sum(0) / ((y - y.mean(0, keepdim=True)) ** 2).sum(0)
    cos = torch.nn.functional.cosine_similarity(y, p, dim=1).mean()
    out = dict(mse=float(sse / y.numel()),
               R2_uncentred=float(1 - sse / sst0),
               R2=float(1 - sse / sstm),
               cos=float(cos),
               pred_rms=float(p.pow(2).mean().sqrt()),
               label_rms=float(y.pow(2).mean().sqrt()))
    if want_pred:
        out["_per_component_R2"] = per.cpu().numpy()
        out["_y"] = y.cpu().numpy()
        out["_p"] = p.cpu().numpy()
    return out


def run_one(arm, target, design, seed=0, steps=None, batch=256, lr=None,
            dump_pred=True, force=False, opt_name="adam"):
    tag = f"{design}__{target}__{arm}__s{seed}__{opt_name}"
    jpath = os.path.join(RUNS, tag + ".json")
    if os.path.exists(jpath) and not force:
        print(f"  [skip] {tag}")
        return json.load(open(jpath, encoding="utf-8"))

    cfg = ARMS[arm]
    if steps is None:
        steps = 8000 if cfg["head"] == "lin" else 6000
    if lr is None:
        # locked by a sweep on the DECIDABLE pair (wedge_lin on lam3 = reachable,
        # on sym3 = provably unreachable), then applied unchanged to every cell.
        # SGD lr 0.03 gives lam3 R^2 = 0.999998 with a sym3 noise floor of
        # -0.019; 0.1 gives exactly 1.0 but a -0.034 floor.  See s0_theory.
        # Adam linear lr is 3e-3, not 1e-2: at 1e-2 the wide design diverges to
        # R^2 = -7e8 mid-run and does not recover.  Measured, both recorded.
        if opt_name == "sgd":
            lr = 0.03 if cfg["head"] == "lin" else 1e-2
        else:
            lr = 3e-3 if cfg["head"] == "lin" else 1e-3

    t0 = time.time()
    task = Task(target, design, seed)
    model = Model(arm, task, seed).to(DEV)
    gen = torch.Generator(device=DEV).manual_seed(7000 + seed)

    # feature scale, from the actual training distribution
    with torch.no_grad():
        a, b, c, ids = task.batch(4096, gen, "train")
        F = model.features(a, b, c, ids)
        model.scale.copy_(F.std(0).clamp_min(1e-6))

    params = [p for p in model.parameters() if p.requires_grad]
    if opt_name == "sgd":
        # Both optimisers are recorded because their measured stability differs
        # at the tested learning rates.  Pre-clip gradient norms were not saved,
        # so this code does not assign a mechanism to that difference.
        opt = torch.optim.SGD(params, lr=lr, momentum=0.9, weight_decay=0.0)
    else:
        opt = torch.optim.AdamW(params, lr=lr, weight_decay=0.0, betas=(0.9, 0.99))
    sched = torch.optim.lr_scheduler.OneCycleLR(
        opt, max_lr=lr, total_steps=steps, pct_start=0.05, anneal_strategy="cos")
    nparam = sum(p.numel() for p in params)

    curve = []
    for st in range(steps):
        a, b, c, ids = task.batch(batch, gen, "train")
        y = task.labels(a, b, c)
        p = model(a, b, c, ids)
        loss = ((p - y) ** 2).mean()
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 5.0)
        opt.step()
        sched.step()
        if st % 250 == 0 or st == steps - 1:
            ev = evaluate(model, task, gen)
            ev["step"] = st
            ev["train_loss"] = float(loss.detach())
            ev["R2_seen"] = evaluate(model, task, gen, on="train")["R2"]
            curve.append(ev)

    ev = evaluate(model, task, gen, want_pred=True)
    ev["R2_seen"] = evaluate(model, task, gen, on="train")["R2"]
    per = ev.pop("_per_component_R2")
    yy, pp = ev.pop("_y"), ev.pop("_p")

    rec = dict(tag=tag, arm=arm, target=target, design=design, seed=seed,
               opt=opt_name,
               steps=steps, batch=batch, lr=lr, n_params=int(nparam),
               feat_dim=int(model.f.dim), emb_dim=int(task.emb_dim),
               head=cfg["head"], feat=cfg["feat"],
               final=ev, curve=curve,
               per_component_R2=dict(min=float(per.min()), max=float(per.max()),
                                     mean=float(per.mean()),
                                     n_above_0p5=int((per > 0.5).sum()),
                                     n_below_0p01=int((per < 0.01).sum())),
               seconds=time.time() - t0)

    # ---- what functional did a linear arm actually learn? ----------------
    if (cfg["head"] == "lin" and model.chan_dim == N
            and cfg["feat"] in ("wedge", "sym", "both", "full", "wedge_pad")):
        try:
          with torch.no_grad():
            Weff = model.head.weight / model.scale[None, :]
            Phi = phi_from_readout(cfg["feat"], Weff,
                                   getattr(model.f, "pad_idx", None),
                                   getattr(model.f, "pad_sgn", None))
            # if the model reparameterised its inputs, the functional is the one
            # on the MODEL's slots, so only compare directly when they coincide
            comparable = (design in ("sampled", "fixed_true")) and model.pre is None
            Cn = task.C64
            nPhi = float((Phi * Phi).sum())
            ov = float((Phi * Cn).sum())
            Pn = Phi.cpu().numpy()
            sym_frac = float((TH.P_sym(Pn) ** 2).sum() / max(nPhi, 1e-30))
            anti_frac = float((TH.P_anti(Pn) ** 2).sum() / max(nPhi, 1e-30))
            sv = np.linalg.svd(Pn.T @ Cn.cpu().numpy(), compute_uv=False)
            rec["learned_functional"] = dict(
                comparable_to_C=bool(comparable),
                norm2_Phi=nPhi, inner_Phi_C=ov,
                rel_err_vs_C=float(np.linalg.norm(Pn - Cn.cpu().numpy())
                                   / np.linalg.norm(Cn.cpu().numpy())),
                sym_frac=sym_frac, anti_frac=anti_frac,
                standard_frac=1.0 - sym_frac - anti_frac,
                sv_max=float(sv.max()), sv_min=float(sv.min()),
                sv_mean=float(sv.mean()))
            if dump_pred:
                np.save(os.path.join(RUNS, tag + ".phi.npy"), Pn.astype(np.float32))
        except Exception as e:                                 # noqa: BLE001
            rec["learned_functional"] = dict(error=f"{type(e).__name__}: {e}")

    if dump_pred:
        np.savez_compressed(os.path.join(RUNS, tag + ".pred.npz"),
                            y=yy.astype(np.float32), p=pp.astype(np.float32),
                            per_component_R2=per.astype(np.float32))
        if task.design != "sampled":
            np.save(os.path.join(RUNS, tag + ".emb.npy"),
                    model.emb.weight.detach().cpu().numpy())

    with open(jpath, "w", encoding="utf-8") as f:
        json.dump(rec, f, indent=1)
    print(f"  {tag:<52} R2={ev['R2']:+.6f} cos={ev['cos']:+.5f} "
          f"({rec['seconds']:.0f}s, {nparam/1e6:.2f}M)", flush=True)
    return rec


# ===========================================================================
CORE = ["wedge_lin", "sym_lin", "both_lin", "wedge_mlp", "wedge_mlp_res"]
WIDE_CORE = ["wedge_lin", "sym_lin", "both_lin", "wedge_mlp"]
OPTS = ("sgd", "adam")


def build_grid(group):
    """
    Every cell is run under BOTH optimisers. This is not redundancy: in the
    `sampled/sym3/wedge_lin` pilot, whose ceiling is exactly zero, Adam at the
    tested lr reached R^2 below -32 mid-run. The grid records optimiser/lr
    sensitivity; without pre-clip gradient norms it does not identify a cause.
    """
    jobs = []
    for o in OPTS:
        if group in ("all", "sampled"):
            for t in TARGETS:
                for a in ARMS:
                    jobs.append((a, t, "sampled", 0, o))
        if group in ("all", "learned"):
            for t in TARGETS:
                for a in ARMS:
                    jobs.append((a, t, "learned", 0, o))
        if group in ("all", "learned64"):
            for t in TARGETS:
                for a in CORE:
                    jobs.append((a, t, "learned64", 0, o))
        if group in ("all", "learnedwide"):
            # the wedge itself runs at 39 dimensions here: the strongest form of
            # "does a different representation resurrect the branch"
            for t in TARGETS:
                for a in WIDE_CORE:
                    jobs.append((a, t, "learnedwide", 0, o))
        if group in ("all", "fixed_true"):
            for t in TARGETS:
                for a in CORE:
                    jobs.append((a, t, "fixed_true", 0, o))
        if group in ("all", "seeds"):
            for d in ("sampled", "learned"):
                for t in ("sym3", "lam3"):
                    for a in ("wedge_lin", "sym_lin", "both_lin"):
                        for s in (1, 2):
                            jobs.append((a, t, d, s, o))
    return jobs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", default="all")
    ap.add_argument("--arm", default=None)
    ap.add_argument("--target", default=None)
    ap.add_argument("--design", default=None)
    ap.add_argument("--steps", type=int, default=None)
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--no-dump", action="store_true")
    args = ap.parse_args()

    if args.arm and args.target and args.design:
        jobs = [(args.arm, args.target, args.design, 0, o) for o in OPTS]
    else:
        jobs = build_grid(args.group)
    print(f"{len(jobs)} runs, device {DEV}")
    t0 = time.time()
    for n, (a, t, d, s, o) in enumerate(jobs):
        print(f"[{n+1}/{len(jobs)}] {d}/{t}/{a}/s{s}/{o}", flush=True)
        try:
            run_one(a, t, d, s, steps=args.steps, force=args.force,
                    dump_pred=not args.no_dump, opt_name=o)
        except Exception as e:                                 # noqa: BLE001
            print(f"  !! FAILED {d}/{t}/{a}/s{s}/{o}: {type(e).__name__}: {e}",
                  flush=True)
            with open(os.path.join(RUNS, "_FAILURES.txt"), "a",
                      encoding="utf-8") as fh:
                fh.write(f"{d}/{t}/{a}/s{s}/{o}\t{type(e).__name__}: {e}\n")
            torch.cuda.empty_cache()
    print(f"\ndone: {len(jobs)} runs in {(time.time()-t0)/60:.1f} min")


if __name__ == "__main__":
    main()
