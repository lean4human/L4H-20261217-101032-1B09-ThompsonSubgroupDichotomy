import Mathlib

namespace ThompsonRestriction

private theorem differenceLower {i j : ℕ} (h : j < i) :
    (2 : ℤ) ^ (i - 1) ≤ 2 ^ i - 2 ^ j := by
  have hi : 1 ≤ i := by omega
  have hj : (2 : ℤ) ^ j ≤ 2 ^ (i - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have split : (2 : ℤ) ^ i = 2 ^ (i - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hi]
    rw [pow_succ]
  linarith

private theorem orderedDifferenceUnique {i j k l : ℕ} (hij : j < i) (hkl : l < k)
    (equal : (2 : ℤ) ^ i - 2 ^ j = 2 ^ k - 2 ^ l) :
    i = k ∧ j = l := by
  have iUpper : (2 : ℤ) ^ i - 2 ^ j < 2 ^ i := sub_lt_self _ (by positivity)
  have kUpper : (2 : ℤ) ^ k - 2 ^ l < 2 ^ k := sub_lt_self _ (by positivity)
  have top : i = k := by
    rcases lt_trichotomy i k with h | eq | h
    · have lead : (2 : ℤ) ^ i ≤ 2 ^ (k - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [differenceLower hkl]
    · exact eq
    · have lead : (2 : ℤ) ^ k ≤ 2 ^ (i - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [differenceLower hij]
  subst k
  have bottom : (2 : ℤ) ^ j = 2 ^ l := by linarith
  exact ⟨rfl, (pow_right_strictMono₀ (by norm_num : (1 : ℤ) < 2)).injective bottom⟩

theorem signedDifferenceUnique {i j k l : ℕ} (distinct : i ≠ j)
    (equal : (2 : ℤ) ^ i - 2 ^ j = 2 ^ k - 2 ^ l) :
    i = k ∧ j = l := by
  have mono := pow_right_strictMono₀ (by norm_num : (1 : ℤ) < 2)
  rcases lt_or_gt_of_ne distinct with hij | hji
  · have hkl : k < l := mono.lt_iff_lt.mp (by linarith [mono hij])
    have reversed : (2 : ℤ) ^ j - 2 ^ i = 2 ^ l - 2 ^ k := by linarith
    obtain ⟨sameJ, sameI⟩ := orderedDifferenceUnique hij hkl reversed
    exact ⟨sameI, sameJ⟩
  · have hlk : l < k := mono.lt_iff_lt.mp (by linarith [mono hji])
    exact orderedDifferenceUnique hji hlk equal

def position (offset spacing : ℤ) (i : ℕ) : ℤ := offset + spacing * 2 ^ i

/-- A coordinate common to the designated translates comes from exactly the designated pair. -/
theorem sparseOverlap {offset spacing e f : ℤ} {i j k l : ℕ}
    (spaced : 3 ≤ spacing) (distinct : i ≠ j) (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (overlap : position offset spacing k - position offset spacing i + e =
      position offset spacing l - position offset spacing j - 1 + f) :
    k = i ∧ l = j ∧ e = 0 ∧ f = 1 := by
  let difference : ℤ := 2 ^ k - 2 ^ l - (2 ^ i - 2 ^ j)
  have multiple : spacing * difference = f - e - 1 := by
    simp only [position] at overlap
    dsimp [difference]
    linarith
  have zero : difference = 0 := by
    rcases lt_trichotomy difference 0 with neg | pos | gt
    · have negOne : difference ≤ -1 := by omega
      have small := mul_le_mul_of_nonneg_left negOne (by omega : 0 ≤ spacing)
      nlinarith only [small, multiple, spaced, he.2, hf.1]
    · exact pos
    · have geOne : 1 ≤ difference := by omega
      have large := mul_le_mul_of_nonneg_left geOne (by omega : 0 ≤ spacing)
      nlinarith only [large, multiple, spaced, he.1, hf.2]
  have powers : (2 : ℤ) ^ i - 2 ^ j = 2 ^ k - 2 ^ l := by
    dsimp [difference] at zero
    omega
  obtain ⟨sameK, sameL⟩ := signedDifferenceUnique distinct powers
  rw [zero, mul_zero] at multiple
  exact ⟨sameK.symm, sameL.symm, by omega, by omega⟩

/-- The commutator of the two translated configurations is identity off coordinate zero. -/
theorem sparseCommutator_supported_at_zero {B : Type*} [Group B] (u v : ℤ → B)
    {offset spacing : ℤ} {i j : ℕ} (spaced : 3 ≤ spacing) (distinct : i ≠ j)
    (supportedU : ∀ x, u x ≠ 1 → ∃ (k : ℕ) (e : ℤ),
      (0 ≤ e ∧ e ≤ 1) ∧ x = position offset spacing k - position offset spacing i + e)
    (supportedV : ∀ x, v x ≠ 1 → ∃ (l : ℕ) (f : ℤ),
      (0 ≤ f ∧ f ≤ 1) ∧ x = position offset spacing l - position offset spacing j - 1 + f) :
    ∀ x : ℤ, x ≠ 0 → u x * v x * (u x)⁻¹ * (v x)⁻¹ = 1 := by
  intro x outside
  by_cases hu : u x = 1
  · simp [hu]
  by_cases hv : v x = 1
  · simp [hv]
  obtain ⟨k, e, he, hku⟩ := supportedU x hu
  obtain ⟨l, f, hf, hlv⟩ := supportedV x hv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := sparseOverlap spaced distinct he hf (hku.symm.trans hlv)
  exact (outside (by simpa using hku)).elim

end ThompsonRestriction

#print axioms ThompsonRestriction.sparseOverlap
#print axioms ThompsonRestriction.sparseCommutator_supported_at_zero
