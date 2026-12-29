# When is operator-valued attention more than scalar attention?

John Zachary Fitch (zack@internetuniverse.org) · ORCID [0009-0007-7953-1531](https://orcid.org/0009-0007-7953-1531)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25740923.svg)](https://doi.org/10.5281/zenodo.25740923)

**DOI:** [10.5281/zenodo.25740923](https://doi.org/10.5281/zenodo.25740923) (all versions; resolves to the latest). Release `v1.0.0` is archived as [10.5281/zenodo.25740924](https://doi.org/10.5281/zenodo.25740924).

The paper is [`operator-attention-gauge.pdf`](operator-attention-gauge.pdf), 31 pages. This repository also has the LaTeX source and the code.

## Abstract

Attention with operator-valued edges sends each value vector through a linear map that belongs to the edge, from the source’s coordinates into the receiver’s, before the messages are summed. When is such a layer ordinary scalar attention, written in other coordinates? Give each token a key fiber, the vector space from which it sends, and a query fiber, in which it receives. An edge map runs from the key fiber of its source to the query fiber of its receiver. Suppose that every token is routed to itself and that one root token is routed to every receiver, as under full causal self-attention with the first token as root.

The test is a closed route: go back from a receiver to the root along the direct edge, and return through a second token, whose self-edge is undone on the way. This is a role-complete triangle loop through the root. A family of invertible edge maps factors through independent query and key gauges, that is, changes of coordinates, if and only if every such loop is the identity. It factors up to nonzero edge scalars if and only if every such loop is a scalar multiple of the identity. In that case the layer is scalar attention with signed coefficients. When the weights are a softmax, it is softmax attention with shifted logits exactly when the loop scalars are positive. Neither statement needs reciprocity or simple connectivity.

More generally, transport these loops to the root. Up to independent gauges they determine the layer, and they themselves are determined up to one simultaneous conjugation. So the layer is a direct sum of real scalar attentions exactly when the transported root loops are simultaneously diagonalizable over the reals. Standard multi-head attention, whose head value widths sum to the model width, is such a direct sum as soon as one edge map is invertible. Three overlapping heads on four tokens already give a layer that does not split at all.

The usual triangle loop gives each token a single fiber. It is not covariant under independent gauges, and it reads a single ordinary head as curved. A per-token context operator inserted on both sides of every edge is a vertex gauge and conjugates curvature. Inserted on the receiver side only, it creates single-fiber curvature from a flat family, while the role-complete loops stay flat. This makes it a control for curvature measurements. Finally, for every finite-dimensional inner-product space V, linear readouts of alternating pair features in both placements, on the first two slots and on the last two, reach exactly the trilinear functionals orthogonal to the totally symmetric tensors in V ⊗ V ⊗ V, and symmetric pair features exactly those orthogonal to the totally alternating ones.

## Files

| Path | What it is |
|---|---|
| `operator-attention-gauge.pdf` | the paper |
| `operator-attention-gauge.tex` | its LaTeX source |
| `code/` | the programs, with their stored outputs |
| `figs/` | the figures |
| `formal/` | Lean 4 proofs of this paper's results |

## Running the programs

`cd code && python run_all.py` runs the checks; [`code/README.md`](code/README.md) lists them. `fig_gauge.py` needs the style kit (see below). `formal/` is a Lean 4 project of its own, with Mathlib: `cd formal && lake exe cache get && lake build`. [`formal/README.md`](formal/README.md) says what is proved there.

## The source

The LaTeX source uses Etch & Sketch, my own LaTeX style, which is not public. So the PDF in this repository is the reference copy, and the source is here to be read.

## Use of AI

The paper says in its text what language models did in this work.

## License

The paper, its figures, the stored outputs and the data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); the code is under the MIT License. See [`LICENSE`](LICENSE).
