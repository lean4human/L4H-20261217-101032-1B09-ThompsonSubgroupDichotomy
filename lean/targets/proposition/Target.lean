import Mathlib.GroupTheory.PresentedGroup

def thompsonRelations : Set (FreeGroup Bool) :=
  let x : FreeGroup Bool := FreeGroup.of false
  let y : FreeGroup Bool := FreeGroup.of true
  let comm := fun u v : FreeGroup Bool => u * v * u⁻¹ * v⁻¹
  {comm y (x * y * (x ^ 2)⁻¹), comm y (x ^ 2 * y * (x ^ 3)⁻¹)}

abbrev ThompsonF := PresentedGroup thompsonRelations

def elementaryAmenable (G : Type) [Group G] : Prop :=
  ∀ C : (K : Type) → [Group K] → Prop,
    (∀ (K : Type) [Group K], Finite K → C K) →
    (∀ (K : Type) [Group K], (∀ a b : K, a * b = b * a) → C K) →
    (∀ (K L : Type) [Group K] [Group L] (f : K →* L),
      Function.Injective f → C L → C K) →
    (∀ (K L : Type) [Group K] [Group L] (f : K →* L),
      Function.Surjective f → C K → C L) →
    (∀ (K L : Type) [Group K] [Group L] (f : K →* L),
      Function.Surjective f → C f.ker → C L → C K) →
    (∀ (K : Type) [Group K] (D : Set (Subgroup K)),
      (∀ A ∈ D, ∀ B ∈ D, ∃ H ∈ D, A ≤ H ∧ B ≤ H) →
      (∀ x : K, ∃ H ∈ D, x ∈ H) → (∀ H ∈ D, C H) → C K) →
    C G

def wishpool_target_prop : Prop :=
  ∀ H : Subgroup ThompsonF, elementaryAmenable H ∨
    ∃ f : ThompsonF →* H, Function.Injective f