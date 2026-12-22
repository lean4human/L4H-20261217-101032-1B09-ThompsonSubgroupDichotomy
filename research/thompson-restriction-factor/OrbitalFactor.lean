import Target
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace ThompsonOrbital

open Subgroup
open scoped commutatorElement

/-- If each normal image contains a perfect subgroup, so does the image of every finite
intersection. This is the commutator step in the orbital restriction argument. -/
private theorem perfect_le_map_finset_inf {G H ι : Type*} [Group G] [Group H]
    (f : G →* H) (surjective : Function.Surjective f)
    (N : ι → Subgroup G) (normal : ∀ i, (N i).Normal)
    (P : Subgroup H) (perfect : ⁅P, P⁆ = P)
    (contained : ∀ i, P ≤ (N i).map f) (s : Finset ι) :
    (s.inf N).Normal ∧ P ≤ (s.inf N).map f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, map_top_of_surjective f surjective]
    exact ⟨inferInstance, le_top⟩
  | @insert i s missing ih =>
    rw [Finset.inf_insert]
    let : (s.inf N).Normal := ih.1
    let : (N i).Normal := normal i
    refine ⟨inferInstance, ?_⟩
    calc
      P = ⁅P, P⁆ := perfect.symm
      _ ≤ ⁅(N i).map f, (s.inf N).map f⁆ :=
        commutator_mono (contained i) ih.2
      _ = (⁅N i, s.inf N⁆).map f := (map_commutator _ _ f).symm
      _ ≤ (N i ⊓ s.inf N).map f := map_mono (commutator_le_inf (N i) (s.inf N))

/-- If the normal subgroups have trivial total intersection, and every nontrivial image
contains one fixed nontrivial perfect subgroup, the map kills one of the normal subgroups. -/
theorem quotient_factors_through_one_restriction {G H ι : Type*} [Group G] [Group H]
    [Fintype ι] (f : G →* H) (surjective : Function.Surjective f)
    (N : ι → Subgroup G) (normal : ∀ i, (N i).Normal) (faithful : (⨅ i, N i) = ⊥)
    (P : Subgroup H) (nontrivial : P ≠ ⊥) (perfect : ⁅P, P⁆ = P)
    (contained : ∀ i, (N i).map f ≠ ⊥ → P ≤ (N i).map f) :
    ∃ i, N i ≤ f.ker := by
  classical
  by_contra! survivor
  have every (i : ι) : P ≤ (N i).map f := by
    apply contained i
    intro h
    apply survivor i
    intro x hx
    have image := mem_map_of_mem f hx
    rw [h, mem_bot] at image
    exact f.mem_ker.mpr image
  have bound := (perfect_le_map_finset_inf f surjective N normal P perfect every Finset.univ).2
  rw [Finset.inf_univ_eq_iInf, faithful, Subgroup.map_bot] at bound
  exact nontrivial (le_antisymm bound bot_le)


/-- If every nontrivial normal subgroup of the target contains the same nontrivial perfect
subgroup, a surjection factors onto the target through a single restriction quotient. -/
theorem exists_surjective_restriction_factor {G H ι : Type*} [Group G] [Group H]
    [Fintype ι] (f : G →* H) (surjective : Function.Surjective f)
    (N : ι → Subgroup G) [normal : ∀ i, (N i).Normal] (faithful : (⨅ i, N i) = ⊥)
    (P : Subgroup H) (nontrivial : P ≠ ⊥) (perfect : ⁅P, P⁆ = P)
    (normalContains : ∀ Q : Subgroup H, Q.Normal → Q ≠ ⊥ → P ≤ Q) :
    ∃ i, ∃ q : G ⧸ N i →* H,
      Function.Surjective q ∧ q.comp (QuotientGroup.mk' (N i)) = f := by
  obtain ⟨i, kills⟩ :=
    quotient_factors_through_one_restriction f surjective N normal faithful P nontrivial perfect
      (fun i => normalContains _ ((normal i).map f surjective))
  exact ⟨i, QuotientGroup.lift (N i) f kills,
    QuotientGroup.lift_surjective_of_surjective (N i) f surjective kills,
    QuotientGroup.lift_comp_mk' (N i) f kills⟩

end ThompsonOrbital

#print axioms ThompsonOrbital.quotient_factors_through_one_restriction

#print axioms ThompsonOrbital.exists_surjective_restriction_factor
