# Local deficit estimates in Lean

Development branch. Lean 4.37.0, mathlib pinned in lake-manifest.json. Run `lake exe cache get`, `lake build` and `lake env lean Audit.lean` here.

* Tripartite/ contains four unchanged modules from Qingyong Liu, [local criterion v1.3.0](https://doi.org/10.5281/zenodo.25820617), commit f3c495c2403cff521a7c29b6975e0728d0c96d3f, CC BY 4.0.
* Deficit.lean adapts [WeightedCheck.lean](https://github.com/jtraverso/dense-triangle-decompositions/blob/d13f4f97601ddeab55bb7f149927f05251c8fd2f/preprints/DEMAND/05_formalization/lean/WeightedCheck.lean#L1007-L1147) by Juan Pablo Traverso Gianini, [Paper D](https://doi.org/10.5281/zenodo.25852581), itself adapting Liu's circulation argument. Original notices are in notices/. The upstream weighted_dual already handles nonnegative balanced capacities and separate occurrence budgets. The minimum of the other two capacities is an admissible budget. We port the argument from Lean 4.35.0-rc3 and retain the signed deficit sum, recovering the upstream zero-deficit conclusion as a corollary.
* Endpoint.lean treats the two denominator-cleared polynomial inequalities from Section 2.

OpenAI Codex assisted with adaptation and proof development. New material is licensed under CC BY 4.0.

## Quantitative dual and exact decomposition

Interpolation.lean and Sharing.lean cover real exponents through 7, including the separate p = 1 argument. Pair.lean symmetrizes a maximizing circulation and tests a feasible paired variation. SharpDual.lean combines them into a normalized dual bound with symmetric prices. Exact.lean generalizes the squared-distance argument from Liu's Tripartite/Duality.lean (same revision as above) to nonnegative capacities and obtains exact decomposition when all deficits vanish.

## Fractional packing

The main declaration is `FractionalTripartite.DirectedTriangles.sharp_packing` in Symmetric.lean. Represent each edge by both orientations, and each permitted triangle by its two cyclic orientations. The reversal data identify the two copies. Each orientation of an edge has the same capacity. A triangle contributes once at an outgoing arc, so summing over outgoing arcs counts the undirected residual degree once. The proof returns equal weights on opposite faces. Its conclusion is the equivalent power-sum inequality with the residual divided by 3/2 before raising it to p.

The formal proof replaces the minimax argument with a squared-distance separation proof in Separation.lean. Packing.lean builds a price-dependent residual, then uses separation to find one packing that satisfies all the normalized tests. The proof treats a zero deficit vector separately. Witness.lean proves optimality over the unrestricted class by using the two orientations of a single edge.

The stronger complete-graph equality construction, the directional refinement at p = 4, the full finite graph counterexample family for p > 7 and integer rounding are outside these declarations.

Obstruction.lean proves that for every real p > 7 there exists a rational ratio strictly between 1 and 3/2 where the two forced means violate the target moment bound. This is the analytic step in the obstruction. Cut.lean converts this rational ratio into finite block sizes, applies Jensen on both sides of the cut and proves a strict violation for every feasible triangle weight array in the weighted two-block example.

The left side has a vertices and no edges. The right side has b vertices with internal capacity d on every pair. Give every cross edge capacity 1/a and allow exactly the triangles with one left vertex. A packing assigns w i j k to the triangle with left vertex i and right pair {j,k}, symmetrically in j,k, with zero diagonal. The cross-edge loads are its row sums. Each internal pair has total load at most d. The theorem even allows asymmetric arrays satisfying these constraints. The unused cross capacity alone forces the violation. The scalar block_deficit checks the two degree and credit formulas. This proof uses a finite array representation, separate from the paired-arc representation. It does not formalize the regular unit-capacity construction in Section 4.
