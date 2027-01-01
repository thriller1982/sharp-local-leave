# Sharp local deficit bounds for triangle packings

Qingyong Liu · [ORCID](https://orcid.org/0009-0005-9968-512X) · Revised draft following [v1.0.0](https://doi.org/10.5281/zenodo.25855559) · 1 January 2027

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact checks](check.py)

When the local decomposition criterion fails, how much edge capacity must remain unused? We bound that loss for arbitrary nonnegative capacities and prescribed families of allowed triangles. For each p from 1 through 7, a packing exists whose residual degree vector has p-norm at most 3/2 times the p-norm of the deficit vector. The factor is optimal, and every p above 7 admits counterexamples even with unit capacities. For unit capacities the same leading bound holds for edge-disjoint triangles with a lower-order additive error on the dense scale.

## The critical exponent

Each completion of an edge receives credit equal to the smaller capacity of the other two edges. A vertex inherits the largest deficit among its incident edges. The packing can depend on p. At p = 1, the uncovered edge mass is at most three quarters of the sum of the vertex deficits.

Section 2 allocates dual costs across active edges and reduces the estimate to a two-variable inequality. Convexity reduces the proof to p = 1 and p = 7. Section 4 gives equality examples and a family of obstructions for all p > 7.

## Reproduction and attribution

Run `python check.py` with Python 3.9 or newer and assertions enabled. It checks the two endpoint polynomials, the quadratic coefficient in the obstruction and small cyclic constructions. These checks cover selected calculations only. Run `pdflatex paper.tex` twice to rebuild the paper.

The paper extends the [local criterion](https://doi.org/10.5281/zenodo.25820617) and the [partial Steiner packing argument](https://doi.org/10.5281/zenodo.25839191). The Lean companion to [Traverso Gianini, Paper D](https://doi.org/10.5281/zenodo.25852581) goes beyond the printed Lemma 2.1. Its [weighted_dual](https://github.com/jtraverso/dense-triangle-decompositions/blob/d13f4f97601ddeab55bb7f149927f05251c8fd2f/preprints/DEMAND/05_formalization/lean/WeightedCheck.lean#L1007-L1147) already permits nonnegative balanced arc capacities. Taking the largest allowed budget at each occurrence gives the zero-deficit dual criterion in the three-copy model. We retain the signed shortfalls to quantify the residual degrees.

The [Lean formalization](Lean/README.md) verifies all main results of the paper with zero `sorry` and no custom axioms (82 audited declarations): the fractional upper bound for all real $1 \le p \le 7$ and its $p = 4$ directional refinement, the $p > 7$ and maximum-degree obstructions, the general Section 4 cyclic equality family and leading-coefficient optimality, and the unconditional integral deficit bound (Theorem 2) via a self-contained 3-uniform Rödl nibble and Stopped Freedman concentration proof.

OpenAI tools assisted with discovery, proofs, checks and writing. Released under [CC BY 4.0](LICENSE).
