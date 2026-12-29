"""
albert_exact.py --- the real Albert algebra H_3(O) over Q, exactly.

Pure standard library.  Every number is a fractions.Fraction; there is no
floating point anywhere in this module.

Conventions pinned here are the conventions of the paper:

  packed coordinates      (a_1, a_2, a_3, a, b, c),  a,b,c in O,
                          x = [[a1, c, conj b], [conj c, a2, a], [b, conj a, a3]]
  Jordan product          x o y = (xy + yx)/2   (octonionic matrix product)
  trace                   tr x = a_1 + a_2 + a_3
  trace form              <x,y>_J = tr(x o y),  Gram diag(1,1,1,2 I_24)
  cubic norm              N = e_3 by Newton's identities from p_1,p_2,p_3
                          (so no octonion ordering convention enters N)
  adjoint                 x^# = x o x - (tr x) x + sigma_2(x) e
  cross product           x times y = (x+y)^# - x^# - y^#
  polarization            d_N(x,x,x) = N(x), <x times y, z>_J = 6 d_N(x,y,z)
  multiplication operator L_x y = x o y
  quadratic representation P(x) = 2 L_x^2 - L_{x o x}
"""

from fractions import Fraction as F
import itertools

# ----------------------------------------------------------------- octonions

def _cd_mul(u, v, n):
    """Cayley-Dickson product:  (a,b)(c,d) = (ac - conj(d) b,  d a + b conj(c))."""
    if n == 1:
        return (u[0] * v[0],)
    h = n // 2
    a, b = u[:h], u[h:]
    c, d = v[:h], v[h:]
    ac = _cd_mul(a, c, h)
    dcb = _cd_mul(_cd_conj(d, h), b, h)
    da = _cd_mul(d, a, h)
    bcc = _cd_mul(b, _cd_conj(c, h), h)
    left = tuple(ac[i] - dcb[i] for i in range(h))
    right = tuple(da[i] + bcc[i] for i in range(h))
    return left + right


def _cd_conj(u, n):
    if n == 1:
        return u
    h = n // 2
    return _cd_conj(u[:h], h) + tuple(-x for x in u[h:])


def omul(u, v):
    return _cd_mul(u, v, 8)


def oconj(u):
    return _cd_conj(u, 8)


def onorm(u):
    return sum(x * x for x in u)


def odot(u, v):
    return sum(x * y for x, y in zip(u, v))


ZERO8 = (F(0),) * 8
ONE8 = (F(1),) + (F(0),) * 7


def oadd(u, v):
    return tuple(x + y for x, y in zip(u, v))


def osub(u, v):
    return tuple(x - y for x, y in zip(u, v))


def oscale(c, u):
    return tuple(c * x for x in u)


# ------------------------------------------------------------- packed vectors
#
# index layout:  0,1,2 = a_1,a_2,a_3 ;  3..10 = a ;  11..18 = b ;  19..26 = c

DIM = 27
GRAM = [F(1)] * 3 + [F(2)] * 24            # trace-form Gram, diagonal


def vec(a1, a2, a3, a=ZERO8, b=ZERO8, c=ZERO8):
    return [F(a1), F(a2), F(a3)] + [F(t) for t in a] + \
           [F(t) for t in b] + [F(t) for t in c]


def unpack(x):
    return x[0], x[1], x[2], tuple(x[3:11]), tuple(x[11:19]), tuple(x[19:27])


E = vec(1, 1, 1)


def basis(i):
    v = [F(0)] * DIM
    v[i] = F(1)
    return v


def add(x, y):
    return [p + q for p, q in zip(x, y)]


def sub(x, y):
    return [p - q for p, q in zip(x, y)]


def scale(c, x):
    c = F(c)
    return [c * p for p in x]


def as_matrix(x):
    a1, a2, a3, a, b, c = unpack(x)
    return [[(F(a1),) + (F(0),) * 7, c, oconj(b)],
            [oconj(c), (F(a2),) + (F(0),) * 7, a],
            [b, oconj(a), (F(a3),) + (F(0),) * 7]]


def matmul(M, Nm):
    out = [[ZERO8, ZERO8, ZERO8] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = ZERO8
            for k in range(3):
                s = oadd(s, omul(M[i][k], Nm[k][j]))
            out[i][j] = s
    return out


def from_matrix(M):
    """Read a Hermitian octonionic matrix back into packed coordinates."""
    a1 = M[0][0][0]
    a2 = M[1][1][0]
    a3 = M[2][2][0]
    a = M[1][2]
    b = M[2][0]
    c = M[0][1]
    return [a1, a2, a3] + list(a) + list(b) + list(c)


def jordan(x, y):
    Mx, My = as_matrix(x), as_matrix(y)
    P1, P2 = matmul(Mx, My), matmul(My, Mx)
    S = [[oscale(F(1, 2), oadd(P1[i][j], P2[i][j])) for j in range(3)]
         for i in range(3)]
    return from_matrix(S)


def tr(x):
    return x[0] + x[1] + x[2]


def tf(x, y):
    return sum(g * p * q for g, p, q in zip(GRAM, x, y))


# ---------------------------------------------------- structure tensor (cache)

_STRUCT = None


def struct_tensor():
    """c[i][j] = packed coordinates of E_i o E_j.  Built once."""
    global _STRUCT
    if _STRUCT is None:
        B = [basis(i) for i in range(DIM)]
        _STRUCT = [[jordan(B[i], B[j]) for j in range(DIM)] for i in range(DIM)]
    return _STRUCT


def jordan_fast(x, y):
    c = struct_tensor()
    out = [F(0)] * DIM
    for i in range(DIM):
        if x[i]:
            xi = x[i]
            for j in range(DIM):
                if y[j]:
                    w = xi * y[j]
                    cij = c[i][j]
                    for k in range(DIM):
                        if cij[k]:
                            out[k] += w * cij[k]
    return out


def L(x):
    """L_x as an exact 27x27 matrix in packed coordinates (columns = images)."""
    c = struct_tensor()
    M = [[F(0)] * DIM for _ in range(DIM)]
    for j in range(DIM):
        col = [F(0)] * DIM
        for i in range(DIM):
            if x[i]:
                cij = c[i][j]
                xi = x[i]
                for k in range(DIM):
                    if cij[k]:
                        col[k] += xi * cij[k]
        for k in range(DIM):
            M[k][j] = col[k]
    return M


def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(DIM) if v[j]) for i in range(DIM)]


def matmat(A, B):
    n = len(A)
    Bt = list(zip(*B))
    return [[sum(A[i][k] * Bt[j][k] for k in range(n)) for j in range(n)]
            for i in range(n)]


def matsub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A))] for i in range(len(A))]


def matadd(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A))] for i in range(len(A))]


def matscale(c, A):
    c = F(c)
    return [[c * A[i][j] for j in range(len(A))] for i in range(len(A))]


def eye(n=DIM):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


def mtrace(A):
    return sum(A[i][i] for i in range(len(A)))


def bracket(A, B):
    return matsub(matmat(A, B), matmat(B, A))


def P(x):
    Lx = L(x)
    return matsub(matscale(2, matmat(Lx, Lx)), L(jordan_fast(x, x)))


# ----------------------------------------------------- invariants and adjoint

def power_sums(x):
    x2 = jordan_fast(x, x)
    x3 = jordan_fast(x, x2)
    return tr(x), tr(x2), tr(x3)


def sigma2(x):
    p1, p2, _ = power_sums(x)
    return (p1 * p1 - p2) / 2


def norm_cubic(x):
    p1, p2, p3 = power_sums(x)
    return (p1 ** 3 - 3 * p1 * p2 + 2 * p3) / 6


def adjoint(x):
    return add(sub(jordan_fast(x, x), scale(tr(x), x)), scale(sigma2(x), E))


def cross(x, y):
    return sub(sub(adjoint(add(x, y)), adjoint(x)), adjoint(y))


def dN(x, y, z):
    return tf(cross(x, y), z) / 6


def PiV(x):
    return sub(x, scale(tr(x) / 3, E))


# ------------------------------------------------------- linear algebra over Q

def rank_and_pivots(rows):
    """Exact Gaussian elimination.  Returns (rank, pivot column indices)."""
    Mx = [row[:] for row in rows]
    nr, nc = len(Mx), len(Mx[0]) if Mx else 0
    piv, r = [], 0
    for cidx in range(nc):
        sel = None
        for i in range(r, nr):
            if Mx[i][cidx] != 0:
                sel = i
                break
        if sel is None:
            continue
        Mx[r], Mx[sel] = Mx[sel], Mx[r]
        inv = F(1) / Mx[r][cidx]
        Mx[r] = [inv * v for v in Mx[r]]
        for i in range(nr):
            if i != r and Mx[i][cidx] != 0:
                f = Mx[i][cidx]
                Mx[i] = [a - f * b for a, b in zip(Mx[i], Mx[r])]
        piv.append(cidx)
        r += 1
        if r == nr:
            break
    return r, piv


def determinant(Mx):
    Mx = [row[:] for row in Mx]
    n = len(Mx)
    det = F(1)
    for cidx in range(n):
        sel = None
        for i in range(cidx, n):
            if Mx[i][cidx] != 0:
                sel = i
                break
        if sel is None:
            return F(0)
        if sel != cidx:
            Mx[cidx], Mx[sel] = Mx[sel], Mx[cidx]
            det = -det
        det *= Mx[cidx][cidx]
        inv = F(1) / Mx[cidx][cidx]
        Mx[cidx] = [inv * v for v in Mx[cidx]]
        for i in range(cidx + 1, n):
            if Mx[i][cidx] != 0:
                f = Mx[i][cidx]
                Mx[i] = [a - f * b for a, b in zip(Mx[i], Mx[cidx])]
    return det


# ------------------------------------------------- trace-form orthonormal-ish
#
# The trace form is diagonal in packed coordinates with Gram diag(1,1,1,2I).
# A *rational* orthogonal basis does not exist for the 24 doubled coordinates,
# so wherever an orthonormal sum is needed we use the dual-basis form
#     sum_a  b_a (x) b_a^vee ,   b_a^vee = G^{-1} b_a,
# which is exact and basis-independent.

def dual(v):
    return [p / g for p, g in zip(v, GRAM)]
