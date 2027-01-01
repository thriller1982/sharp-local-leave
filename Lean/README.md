# Local deficit estimates in Lean

Development branch. Lean 4.37.0, mathlib pinned in lake-manifest.json. Run `lake exe cache get`, `lake build` and `lake env lean Audit.lean` here.

* Tripartite/ contains four unchanged modules from Qingyong Liu, [local criterion v1.3.0](https://doi.org/10.5281/zenodo.25820617), commit f3c495c2403cff521a7c29b6975e0728d0c96d3f, CC BY 4.0.
* Deficit.lean adapts [WeightedCheck.lean](https://github.com/jtraverso/dense-triangle-decompositions/blob/d13f4f97601ddeab55bb7f149927f05251c8fd2f/preprints/DEMAND/05_formalization/lean/WeightedCheck.lean#L1007-L1147) by Juan Pablo Traverso Gianini, [Paper D](https://doi.org/10.5281/zenodo.25852581), itself adapting Liu's circulation argument. Original notices are in notices/. The upstream weighted_dual already handles nonnegative balanced capacities and separate occurrence budgets. The minimum of the other two capacities is an admissible budget. We port the argument from Lean 4.35.0-rc3 and retain the signed deficit sum, recovering the upstream zero-deficit conclusion as a corollary.
* Endpoint.lean treats the two denominator-cleared polynomial inequalities from Section 2. The project does not yet establish the full packing theorem, interpolation, sharpness or integral rounding in Lean.

OpenAI Codex assisted with adaptation and proof development. New material is licensed under CC BY 4.0.

## Quantitative dual and exact decomposition

Interpolation.lean and Sharing.lean cover real exponents through 7, including the separate p = 1 argument. Pair.lean symmetrizes a maximizing circulation and tests a feasible paired variation. SharpDual.lean combines them into a normalized dual bound with symmetric prices. Exact.lean generalizes the squared-distance argument from Liu's Tripartite/Duality.lean (same revision as above) to nonnegative capacities and obtains exact decomposition when all deficits vanish.
