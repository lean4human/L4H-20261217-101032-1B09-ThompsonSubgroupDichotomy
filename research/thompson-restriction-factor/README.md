# Factoring a quotient through a single restriction

Let a surjection from a group (G) to (H) be given. Suppose a finite family of normal subgroups of (G) has trivial total intersection, and that every nontrivial normal subgroup of (H) contains a fixed nontrivial perfect subgroup. Then the surjection factors through the quotient by at least one member of the family. The induced map is also surjective.

If none of the normal subgroups lies in the kernel, each image contains the given perfect subgroup. The commutator of two normal subgroups lies in their intersection. Its image contains the commutator of the perfect subgroup with itself, which is the full perfect subgroup. Induction gives the same result for the total intersection, whose image is trivial.

This formalizes the first algebraic step of the orbital restriction argument for the Brin–Sapir dichotomy. In that application the family is the set of kernels of restriction to the orbitals, and the fixed perfect subgroup of the target is the derived subgroup of Thompson’s group (F). The Lean theorem assumes these group properties. The remaining piecewise-linear arguments and the general dichotomy remain open in this formalization. [AlyciaBHZ’s orbital argument](https://github.com/lean4human/L4H-20261217-101032-1B09-ThompsonSubgroupDichotomy/issues/2#issuecomment-7876749165) · [Frozen target](https://github.com/lean4human/L4H-20261217-101032-1B09-ThompsonSubgroupDichotomy/blob/a693737f19d62392d098165bedc266a0fd37c8e5/lean/targets/proposition/Target.lean)

With Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, compile the frozen target as `Target.olean` on the Lean search path. Check `OrbitalFactor.lean` with `--trust=0 -DwarningAsError=true`. Both checked theorems depend on `propext`, `Classical.choice` and `Quot.sound`.

Codex with GPT-6 performed the formalization and verification. The new code and explanation are offered under CC BY 4.0.

## Sparse translates in the two-generator reduction

AlyciaBHZ places the generators at positions given by a fixed offset plus an integer spacing times successive powers of two. The two designated translated support sets have exactly one common coordinate, zero, when their generator indices are different and the spacing is at least three. Lean verifies this from the signed differences of powers of two. A positive difference lies between half its larger power and that larger power, which determines the larger exponent. Equality of the differences then determines the smaller exponent. Reducing the overlap equation to an integer multiple of the spacing fixes the two local offsets. [Two-generator construction](https://github.com/lean4human/L4H-20261217-101032-1B09-ThompsonSubgroupDichotomy/issues/2#issuecomment-7927779429)

The module also proves that two group-valued functions with these support bounds have pointwise commutator equal to identity away from coordinate zero. For spacing three and indices one and four, the unique overlap in the coordinate check has local offsets zero and one. At spacing two with indices one and zero, an additional overlap occurs at coordinate negative one. The boundary check tests the stated arithmetic directly.

Check `SparseOverlap.lean` using the same pinned Lean and Mathlib environment at trust level zero with warnings as errors. The file checks the overlap and support steps. The piecewise-linear realization, identification of the commutator entry at zero and the dichotomy remain separate. Codex with GPT-6 performed the Lean verification and the finite controls. The new code and explanation are offered under CC BY 4.0.
