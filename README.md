# Sharp local deficit bounds for triangle packings

Qingyong Liu · [ORCID](https://orcid.org/0009-0005-9968-512X) · Preprint v1.0.0 · 1 January 2027

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact checks](check.py)

For a graph with prescribed allowed triangles and arbitrary nonnegative edge capacities, we bound the residual degrees of a fractional triangle packing by local deficits in the available completions. For each p from 1 through 7, a packing exists whose residual degree vector has p-norm at most 3/2 times the p-norm of the deficit vector. The factor is optimal, and every p above 7 admits counterexamples even with unit capacities. For unit capacities the same leading bound holds for edge-disjoint triangles with a lower-order additive error on the dense scale.

## The critical exponent

Each completion of an edge receives credit equal to the smaller capacity of the other two edges. A vertex inherits the largest deficit among its incident edges. The packing can depend on p. At p = 1, the uncovered edge mass is at most three quarters of the sum of the vertex deficits.

Section 2 allocates dual costs across active edges and reduces the estimate to a two-variable inequality. Convexity reduces the proof to p = 1 and p = 7. Section 4 gives equality examples and a family of obstructions for all p > 7.

## Reproduction and attribution

Run `python check.py` with Python 3.9 or newer and assertions enabled. It checks the two endpoint polynomials, the quadratic coefficient in the obstruction and small cyclic constructions. These checks cover selected calculations only. Run `pdflatex paper.tex` twice to rebuild the paper.

The paper extends the [local criterion](https://doi.org/10.5281/zenodo.25820617) and the [partial Steiner packing argument](https://doi.org/10.5281/zenodo.25839191). It compares the capacity test with [Traverso Gianini, Lemma 2.1](https://doi.org/10.5281/zenodo.25852581). See the paper for the rounding inputs and references.

OpenAI tools assisted with discovery, proofs, checks and writing. Released under [CC BY 4.0](LICENSE).
