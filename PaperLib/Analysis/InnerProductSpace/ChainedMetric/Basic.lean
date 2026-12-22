module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.InnerProductSpace.WeightedNorm

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Descending Products and Metric-Twisted Operator Adjoints

Descending monoid and prefix products `ChainedMetric.descendProd` and `ChainedMetric.prefixProd`,
together with metric-twisted operator adjoints
`M.metricAdjoint Λ = Ring.inverse M ∘L Λ† ∘L M`, deformed inner-product cores
`metricInnerProductCore`, antilinear duality equivalences `metricDualEquiv`, and twisted Gram
square-root factorizations relative to a strictly positive operator `M : E →L[𝕜] E` on a Hilbert
space `E` over `RCLike 𝕜`.

## Main declarations

* `ChainedMetric.descendProd`, `ChainedMetric.prefixProd`, `ChainedMetric.descendProd_cutoff_one`,
  `ChainedMetric.isUnit_descendProd`, `ChainedMetric.descendProd_mul_descendProd`,
  `ChainedMetric.star_descendProd_succ_left`, `ChainedMetric.ringInverse_descendProd_succ_left`:
  descending monoid and prefix products with cocycle, peeling, truncation, star, and
  `Ring.inverse` laws.
* `ContinuousLinearMap.metricAdjoint`, `ContinuousLinearMap.metricAdjoint_comp`,
  `ContinuousLinearMap.metricAdjoint_metricAdjoint`,
  `ContinuousLinearMap.metricAdjoint_comp_metric`, `ContinuousLinearMap.metricAdjoint_eq_iff`,
  `ContinuousLinearMap.metricAdjoint_adjoint_eq_iff`,
  `ContinuousLinearMap.isDeformedAdjoint_iff_eq_metricAdjoint`: metric-twisted operator
  conjugation and intertwining characterizations.
* `ContinuousLinearMap.metricInnerProductCore`, `ContinuousLinearMap.metricDualEquiv`:
  deformed inner-product core and antilinear Riesz duality equivalence induced by a strictly
  positive or invertible operator.
* `ContinuousLinearMap.metricAdjoint_conj_cfcSqrt`,
  `ContinuousLinearMap.isStrictlyPositive_comp_of_metricAdjoint`,
  `ContinuousLinearMap.exists_metricAdjoint_comp_self_eq`,
  `ContinuousLinearMap.isStrictlyPositive_comp_of_eq_metricAdjoint_comp`,
  `ContinuousLinearMap.metricAdjoint_comp_self_eq_iff`: unitary similarity via `CFC.sqrt`
  and twisted Gram square-root factorizations.

## References

* Miloslav Znojil, *Feasibility and method of multi-step Hermitization of crypto-Hermitian
  quantum Hamiltonians*, arXiv:2203.02674 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProduct InnerProductSpace

/-! ### Descending Monoid and Prefix Products -/

namespace ChainedMetric

section Monoid

variable {M : Type*} [Monoid M]

/-- Descending monoid product `f i * f (i - 1) * ... * f (j + 1)`, equal to `1` when
`i ≤ j`. -/
def descendProd (f : ℕ → M) : ℕ → ℕ → M
  | 0, _ => 1
  | i + 1, j => if j ≤ i then f (i + 1) * descendProd f i j else 1

/-- Definitional expansion of `ChainedMetric.descendProd`. -/
theorem descendProd_def (f : ℕ → M) (i j : ℕ) :
    descendProd f i j = match i with
      | 0 => 1
      | k + 1 => if j ≤ k then f (k + 1) * descendProd f k j else 1 := by
  cases i <;> rfl

@[simp, grind =]
theorem descendProd_zero_left (f : ℕ → M) (j : ℕ) : descendProd f 0 j = 1 := rfl

@[simp, grind =]
theorem descendProd_eq_one_of_le (f : ℕ → M) {i j : ℕ} (h : i ≤ j) : descendProd f i j = 1 := by
  cases i with
  | zero => rfl
  | succ k => exact ite_eq_right_iff.mpr fun hjk ↦ False.elim (by omega)

theorem descendProd_self (f : ℕ → M) (i : ℕ) : descendProd f i i = 1 :=
  descendProd_eq_one_of_le f le_rfl

/-- Left-peeling identity for `descendProd`: when `j ≤ i`,
`descendProd f (i + 1) j = f (i + 1) * descendProd f i j`. -/
theorem descendProd_succ_left (f : ℕ → M) {i j : ℕ} (h : j ≤ i) :
    descendProd f (i + 1) j = f (i + 1) * descendProd f i j :=
  ite_eq_left_iff.mpr fun hnj ↦ False.elim (hnj h)

@[simp, grind =]
theorem descendProd_succ_self (f : ℕ → M) (i : ℕ) : descendProd f (i + 1) i = f (i + 1) := by
  rw [descendProd_succ_left f le_rfl, descendProd_self, mul_one]

/-- Cocycle multiplication identity for `descendProd`: when `k ≤ j ≤ i`,
`descendProd f i j * descendProd f j k = descendProd f i k`. -/
theorem descendProd_mul_descendProd (f : ℕ → M) {k j i : ℕ} (hkj : k ≤ j) (hji : j ≤ i) :
    descendProd f i j * descendProd f j k = descendProd f i k := by
  induction i with
  | zero =>
      obtain rfl : j = 0 := by omega
      rw [descendProd_self, one_mul]
  | succ m ih =>
      rcases eq_or_lt_of_le hji with rfl | hjlt
      · rw [descendProd_self, one_mul]
      · have hjm : j ≤ m := Nat.lt_succ_iff.mp hjlt
        have hkm : k ≤ m := hkj.trans hjm
        rw [descendProd_succ_left f hjm, descendProd_succ_left f hkm, mul_assoc, ih hjm]

/-- Right-peeling identity for `descendProd`: when `j < i`,
`descendProd f i j = descendProd f i (j + 1) * f (j + 1)`. -/
theorem descendProd_eq_mul_succ_right (f : ℕ → M) {i j : ℕ} (h : j < i) :
    descendProd f i j = descendProd f i (j + 1) * f (j + 1) := by
  calc
    descendProd f i j
        = descendProd f i (j + 1) * descendProd f (j + 1) j :=
          (descendProd_mul_descendProd f (Nat.le_succ j) h).symm
    _ = descendProd f i (j + 1) * f (j + 1) := by rw [descendProd_succ_self]

/-- Invertibility of `descendProd f i j` when every factor `f k` (`j < k ≤ i`) is a unit. -/
theorem isUnit_descendProd {f : ℕ → M} {i j : ℕ} (hf : ∀ k, j < k → k ≤ i → IsUnit (f k)) :
    IsUnit (descendProd f i j) := by
  induction i with
  | zero => simp
  | succ m ih =>
      by_cases hjm : j ≤ m
      · rw [descendProd_succ_left f hjm]
        exact (hf (m + 1) (by omega) le_rfl).mul
          (ih fun k hk1 hk2 ↦ hf k hk1 (hk2.trans (Nat.le_succ m)))
      · rw [descendProd_eq_one_of_le f (by omega)]
        exact isUnit_one

/-- Congruence of `descendProd f i j` on indices `j < k ≤ i`. -/
theorem descendProd_congr {f g : ℕ → M} {i j : ℕ}
    (h : ∀ k, j < k → k ≤ i → f k = g k) : descendProd f i j = descendProd g i j := by
  induction i with
  | zero => simp
  | succ m ih =>
      by_cases hjm : j ≤ m
      · rw [descendProd_succ_left f hjm, descendProd_succ_left g hjm,
          h (m + 1) (by omega) le_rfl,
          ih fun k hk1 hk2 ↦ h k hk1 (hk2.trans (Nat.le_succ m))]
      · rw [descendProd_eq_one_of_le f (by omega), descendProd_eq_one_of_le g (by omega)]

/-- Truncating factors at indices `k ≤ 1` to `1` collapses `descendProd` below index `1` to
`descendProd f N 1`. -/
theorem descendProd_cutoff_one (f : ℕ → M) (N j : ℕ) :
    descendProd (fun k ↦ if k ≤ 1 then 1 else f k) N j =
      if j ≤ 1 then descendProd f N 1 else descendProd f N j := by
  split_ifs with hj
  · have hcongr : descendProd (fun k ↦ if k ≤ 1 then 1 else f k) N 1 = descendProd f N 1 :=
      descendProd_congr fun k hk1 _ ↦ ite_eq_right_iff.mpr fun hk ↦ False.elim (by omega)
    rcases eq_or_lt_of_le hj with rfl | hj0
    · exact hcongr
    · obtain rfl : j = 0 := by omega
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · rw [descendProd_eq_mul_succ_right _ hN, zero_add]
        simp [hcongr]
  · exact descendProd_congr fun k hk1 _ ↦ ite_eq_right_iff.mpr fun hk ↦ False.elim (by omega)

/-- Descending product of the constant family `1`. -/
@[simp, grind =]
theorem descendProd_one (i j : ℕ) : descendProd (fun _ : ℕ ↦ (1 : M)) i j = 1 := by
  induction i with
  | zero => rfl
  | succ m ih =>
      by_cases hjm : j ≤ m
      · rw [descendProd_succ_left _ hjm, one_mul, ih]
      · exact descendProd_eq_one_of_le _ (by omega)

theorem descendProd_one_zero (f : ℕ → M) : descendProd f 1 0 = f 1 :=
  descendProd_succ_self f 0

theorem descendProd_two_one (f : ℕ → M) : descendProd f 2 1 = f 2 :=
  descendProd_succ_self f 1

theorem descendProd_two_zero (f : ℕ → M) : descendProd f 2 0 = f 2 * f 1 := by
  rw [descendProd_succ_left f (by omega), descendProd_one_zero]

theorem descendProd_three_two (f : ℕ → M) : descendProd f 3 2 = f 3 :=
  descendProd_succ_self f 2

theorem descendProd_three_one (f : ℕ → M) : descendProd f 3 1 = f 3 * f 2 := by
  rw [descendProd_succ_left f (by omega), descendProd_two_one]

theorem descendProd_three_zero (f : ℕ → M) : descendProd f 3 0 = f 3 * f 2 * f 1 := by
  rw [descendProd_succ_left f (by omega), descendProd_two_zero, mul_assoc]

/-- Prefix product `f b * f (b - 1) * ... * f a` (equal to `descendProd f b a * f a`). -/
def prefixProd (f : ℕ → M) (b a : ℕ) : M :=
  descendProd f b a * f a

/-- Definitional expansion of `ChainedMetric.prefixProd`. -/
theorem prefixProd_def (f : ℕ → M) (b a : ℕ) : prefixProd f b a = descendProd f b a * f a := rfl

@[simp, grind =]
theorem prefixProd_self (f : ℕ → M) (a : ℕ) : prefixProd f a a = f a := by
  rw [prefixProd_def, descendProd_self, one_mul]

/-- Left-peeling identity for `prefixProd`: when `a ≤ b`,
`prefixProd f (b + 1) a = f (b + 1) * prefixProd f b a`. -/
theorem prefixProd_succ_left (f : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    prefixProd f (b + 1) a = f (b + 1) * prefixProd f b a := by
  rw [prefixProd_def, descendProd_succ_left f hab, mul_assoc, prefixProd_def]

/-- Relation between `descendProd` and `prefixProd` when `a < b`:
`descendProd f b a = prefixProd f b (a + 1)`. -/
theorem descendProd_eq_prefixProd_succ (f : ℕ → M) {a b : ℕ} (hab : a < b) :
    descendProd f b a = prefixProd f b (a + 1) := by
  rw [descendProd_eq_mul_succ_right f hab, prefixProd_def]

@[simp]
theorem prefixProd_one_zero (f : ℕ → M) : prefixProd f 1 0 = f 1 * f 0 := by
  rw [prefixProd_def, descendProd_one_zero]

@[simp]
theorem prefixProd_two_one (f : ℕ → M) : prefixProd f 2 1 = f 2 * f 1 := by
  rw [prefixProd_def, descendProd_two_one]

theorem prefixProd_two_zero (f : ℕ → M) : prefixProd f 2 0 = f 2 * f 1 * f 0 := by
  rw [prefixProd_def, descendProd_two_zero]

@[simp]
theorem prefixProd_three_two (f : ℕ → M) : prefixProd f 3 2 = f 3 * f 2 := by
  rw [prefixProd_def, descendProd_three_two]

theorem prefixProd_three_one (f : ℕ → M) : prefixProd f 3 1 = f 3 * f 2 * f 1 := by
  rw [prefixProd_def, descendProd_three_one]

theorem prefixProd_three_zero (f : ℕ → M) : prefixProd f 3 0 = f 3 * f 2 * f 1 * f 0 := by
  rw [prefixProd_def, descendProd_three_zero]

end Monoid

section StarMul

variable {M : Type*} [Monoid M] [StarMul M]

/-- Star left-peeling for `descendProd`: when `j ≤ i`,
`star (descendProd f (i + 1) j) = star (descendProd f i j) * star (f (i + 1))`. -/
theorem star_descendProd_succ_left (f : ℕ → M) {i j : ℕ} (h : j ≤ i) :
    star (descendProd f (i + 1) j) = star (descendProd f i j) * star (f (i + 1)) := by
  rw [descendProd_succ_left f h, star_mul]

/-- Star right-peeling for `descendProd`: when `j < i`,
`star (descendProd f i j) = star (f (j + 1)) * star (descendProd f i (j + 1))`. -/
theorem star_descendProd_eq_mul_succ_right (f : ℕ → M) {i j : ℕ} (h : j < i) :
    star (descendProd f i j) = star (f (j + 1)) * star (descendProd f i (j + 1)) := by
  rw [descendProd_eq_mul_succ_right f h, star_mul]

end StarMul

section Ring

variable {R : Type*} [Ring R]

private lemma ringInverse_mul {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  obtain ⟨ua, rfl⟩ := ha
  obtain ⟨ub, rfl⟩ := hb
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul]

private lemma ringInverse_ringInverse {a : R} (ha : IsUnit a) :
    Ring.inverse (Ring.inverse a) = a := by
  obtain ⟨ua, rfl⟩ := ha
  rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]

/-- Inverse left-peeling for `descendProd` in a ring. -/
theorem ringInverse_descendProd_succ_left {f : ℕ → R} {i j : ℕ} (h : j ≤ i)
    (hi : IsUnit (f (i + 1))) (hprod : IsUnit (descendProd f i j)) :
    Ring.inverse (descendProd f (i + 1) j) =
      Ring.inverse (descendProd f i j) * Ring.inverse (f (i + 1)) := by
  rw [descendProd_succ_left f h, ringInverse_mul hi hprod]

/-- Inverse right-peeling for `descendProd` in a ring. -/
theorem ringInverse_descendProd_eq_mul_succ_right {f : ℕ → R} {i j : ℕ} (h : j < i)
    (hj : IsUnit (f (j + 1))) (hprod : IsUnit (descendProd f i (j + 1))) :
    Ring.inverse (descendProd f i j) =
      Ring.inverse (f (j + 1)) * Ring.inverse (descendProd f i (j + 1)) := by
  rw [descendProd_eq_mul_succ_right f h, ringInverse_mul hprod hj]

end Ring

end ChainedMetric

/-! ### Metric-Twisted Adjoints, Deformed Inner Products, and Square-Root Factorizations -/

namespace ContinuousLinearMap

section RingInverseHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma comp_ringInverse_cancel {A : E →L[𝕜] E} (hA : IsUnit A) :
    A ∘L Ring.inverse A = 1 :=
  Ring.mul_inverse_cancel A hA

private lemma ringInverse_comp_cancel {A : E →L[𝕜] E} (hA : IsUnit A) :
    Ring.inverse A ∘L A = 1 :=
  Ring.inverse_mul_cancel A hA

end RingInverseHelpers

section MetricAdjoint

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

private lemma isUnit_adjoint {A : E →L[𝕜] E} (hA : IsUnit A) : IsUnit A.adjoint := by
  obtain ⟨u, rfl⟩ := hA
  refine ⟨⟨(u : E →L[𝕜] E).adjoint, (↑u⁻¹ : E →L[𝕜] E).adjoint, ?_, ?_⟩, rfl⟩
  · change (u : E →L[𝕜] E).adjoint ∘L (↑u⁻¹ : E →L[𝕜] E).adjoint = 1
    rw [← adjoint_comp, ← mul_def, u.inv_mul, adjoint_one]
  · change (↑u⁻¹ : E →L[𝕜] E).adjoint ∘L (u : E →L[𝕜] E).adjoint = 1
    rw [← adjoint_comp, ← mul_def, u.mul_inv, adjoint_one]

private lemma adjoint_ringInverse {A : E →L[𝕜] E} (hA : IsUnit A) :
    (Ring.inverse A).adjoint = Ring.inverse (A.adjoint) := by
  obtain ⟨u, rfl⟩ := hA
  have h1 : (↑u⁻¹ : E →L[𝕜] E).adjoint * (u : E →L[𝕜] E).adjoint = 1 := by
    rw [mul_def, ← adjoint_comp, ← mul_def, u.mul_inv, adjoint_one]
  have h2 : (u : E →L[𝕜] E).adjoint * (↑u⁻¹ : E →L[𝕜] E).adjoint = 1 := by
    rw [mul_def, ← adjoint_comp, ← mul_def, u.inv_mul, adjoint_one]
  let ua : (E →L[𝕜] E)ˣ := ⟨(u : E →L[𝕜] E).adjoint, (↑u⁻¹ : E →L[𝕜] E).adjoint, h2, h1⟩
  rw [Ring.inverse_unit, show (u : E →L[𝕜] E).adjoint = (ua : E →L[𝕜] E) from rfl,
    Ring.inverse_unit]
  rfl

/-- Metric-twisted operator adjoint `M⁻¹ ∘L Λ† ∘L M` with respect to `M : E →L[𝕜] E`. -/
def metricAdjoint (M Λ : E →L[𝕜] E) : E →L[𝕜] E :=
  Ring.inverse M ∘L Λ.adjoint ∘L M

/-- Definitional expansion of `ContinuousLinearMap.metricAdjoint`. -/
theorem metricAdjoint_def (M Λ : E →L[𝕜] E) :
    M.metricAdjoint Λ = Ring.inverse M ∘L Λ.adjoint ∘L M := rfl

@[simp, grind =]
theorem metricAdjoint_apply (M Λ : E →L[𝕜] E) (x : E) :
    M.metricAdjoint Λ x = Ring.inverse M (Λ.adjoint (M x)) := rfl

@[simp]
theorem metricAdjoint_one (Λ : E →L[𝕜] E) :
    (1 : E →L[𝕜] E).metricAdjoint Λ = Λ.adjoint := by
  rw [metricAdjoint_def, Ring.inverse_one, one_def, id_comp, comp_id]

@[simp]
theorem metricAdjoint_zero_right (M : E →L[𝕜] E) : M.metricAdjoint 0 = 0 := by
  simp [metricAdjoint_def]

@[simp]
theorem metricAdjoint_one_right {M : E →L[𝕜] E} (hM : IsUnit M) : M.metricAdjoint 1 = 1 := by
  rw [metricAdjoint_def, adjoint_one, one_def, id_comp, ← one_def, ringInverse_comp_cancel hM]

@[simp]
theorem metricAdjoint_add (M A B : E →L[𝕜] E) :
    M.metricAdjoint (A + B) = M.metricAdjoint A + M.metricAdjoint B := by
  simp [metricAdjoint_def, map_add, add_comp, comp_add]

@[simp]
theorem metricAdjoint_neg (M A : E →L[𝕜] E) :
    M.metricAdjoint (-A) = -M.metricAdjoint A := by
  simp [metricAdjoint_def]

@[simp]
theorem metricAdjoint_sub (M A B : E →L[𝕜] E) :
    M.metricAdjoint (A - B) = M.metricAdjoint A - M.metricAdjoint B := by
  simp [metricAdjoint_def, map_sub, sub_comp, comp_sub]

@[simp]
theorem metricAdjoint_smul (M : E →L[𝕜] E) (c : 𝕜) (A : E →L[𝕜] E) :
    M.metricAdjoint (c • A) = star c • M.metricAdjoint A := by
  simp [metricAdjoint_def, map_smulₛₗ, smul_comp]

@[simp]
theorem metricAdjoint_comp {M : E →L[𝕜] E} (hM : IsUnit M) (A B : E →L[𝕜] E) :
    M.metricAdjoint (A ∘L B) = M.metricAdjoint B ∘L M.metricAdjoint A := by
  rw [metricAdjoint_def, metricAdjoint_def, metricAdjoint_def, adjoint_comp]
  calc
    Ring.inverse M ∘L (B.adjoint ∘L A.adjoint) ∘L M
        = Ring.inverse M ∘L B.adjoint ∘L (1 : E →L[𝕜] E) ∘L A.adjoint ∘L M := by
          simp only [comp_assoc, one_def, id_comp]
    _ = Ring.inverse M ∘L B.adjoint ∘L (M ∘L Ring.inverse M) ∘L A.adjoint ∘L M := by
          rw [comp_ringInverse_cancel hM]
    _ = (Ring.inverse M ∘L B.adjoint ∘L M) ∘L (Ring.inverse M ∘L A.adjoint ∘L M) := by
          simp only [comp_assoc]

@[simp]
theorem metricAdjoint_metricAdjoint {M : E →L[𝕜] E} (hM : IsUnit M) (hMsa : IsSelfAdjoint M)
    (A : E →L[𝕜] E) : M.metricAdjoint (M.metricAdjoint A) = A := by
  rw [metricAdjoint_def, metricAdjoint_def, adjoint_comp, adjoint_comp, adjoint_adjoint,
    hMsa.adjoint_eq, adjoint_ringInverse hM, hMsa.adjoint_eq]
  calc
    Ring.inverse M ∘L (M ∘L A ∘L Ring.inverse M) ∘L M
        = (Ring.inverse M ∘L M) ∘L A ∘L (Ring.inverse M ∘L M) := by simp only [comp_assoc]
    _ = A := by rw [ringInverse_comp_cancel hM, one_def, id_comp, comp_id]

/-- Multiplicative composition rule for metric-twisted adjoints:
`(M₁ ∘L M₂).metricAdjoint A = Ring.inverse M₂ ∘L M₁.metricAdjoint A ∘L M₂`. -/
theorem metricAdjoint_comp_metric {M₁ M₂ : E →L[𝕜] E} (h₁ : IsUnit M₁) (h₂ : IsUnit M₂)
    (A : E →L[𝕜] E) :
    (M₁ ∘L M₂).metricAdjoint A = Ring.inverse M₂ ∘L M₁.metricAdjoint A ∘L M₂ := by
  rw [metricAdjoint_def, metricAdjoint_def]
  change Ring.inverse (M₁ * M₂) ∘L A.adjoint ∘L (M₁ ∘L M₂) = _
  rw [ChainedMetric.ringInverse_mul h₁ h₂]
  simp only [mul_def, comp_assoc]

/-- Invertibility preservation for `metricAdjoint`. -/
theorem isUnit_metricAdjoint {M A : E →L[𝕜] E} (hM : IsUnit M) (hA : IsUnit A) :
    IsUnit (M.metricAdjoint A) := by
  rw [metricAdjoint_def]
  exact hM.ringInverse.mul ((isUnit_adjoint hA).mul hM)

/-- Inverse commutation for `metricAdjoint`:
`M.metricAdjoint (Ring.inverse A) = Ring.inverse (M.metricAdjoint A)`. -/
theorem metricAdjoint_ringInverse {M A : E →L[𝕜] E} (hM : IsUnit M) (hA : IsUnit A) :
    M.metricAdjoint (Ring.inverse A) = Ring.inverse (M.metricAdjoint A) := by
  rw [metricAdjoint_def, metricAdjoint_def, adjoint_ringInverse hA]
  have hAadj : IsUnit A.adjoint := isUnit_adjoint hA
  change Ring.inverse M * Ring.inverse A.adjoint * M =
    Ring.inverse (Ring.inverse M * A.adjoint * M)
  rw [ChainedMetric.ringInverse_mul (hM.ringInverse.mul hAadj) hM,
    ChainedMetric.ringInverse_mul hM.ringInverse hAadj,
    ChainedMetric.ringInverse_ringInverse hM, mul_assoc]

/-- Division-free intertwining characterization of `M.metricAdjoint A = B`. -/
theorem metricAdjoint_eq_iff {M A B : E →L[𝕜] E} (hM : IsUnit M) :
    M.metricAdjoint A = B ↔ A.adjoint ∘L M = M ∘L B := by
  rw [metricAdjoint_def]
  constructor
  · intro h
    calc
      A.adjoint ∘L M
          = (M ∘L Ring.inverse M) ∘L (A.adjoint ∘L M) := by
            rw [comp_ringInverse_cancel hM, one_def, id_comp]
      _ = M ∘L (Ring.inverse M ∘L A.adjoint ∘L M) := by simp only [comp_assoc]
      _ = M ∘L B := by rw [h]
  · intro h
    calc
      Ring.inverse M ∘L A.adjoint ∘L M
          = Ring.inverse M ∘L (M ∘L B) := by rw [h]
      _ = (Ring.inverse M ∘L M) ∘L B := by simp only [comp_assoc]
      _ = B := by rw [ringInverse_comp_cancel hM, one_def, id_comp]

/-- Division-free intertwining characterization of `M.metricAdjoint (A.adjoint) = B`. -/
theorem metricAdjoint_adjoint_eq_iff {M A B : E →L[𝕜] E} (hM : IsUnit M) :
    M.metricAdjoint (A.adjoint) = B ↔ A ∘L M = M ∘L B := by
  rw [metricAdjoint_eq_iff hM, adjoint_adjoint]

/-- Division-free characterization of `M`-self-adjointness `M.metricAdjoint A = A`. -/
theorem metricAdjoint_self_iff {M A : E →L[𝕜] E} (hM : IsUnit M) :
    M.metricAdjoint A = A ↔ A.adjoint ∘L M = M ∘L A :=
  metricAdjoint_eq_iff hM

/-- Inner-product adjoint identity for `M.metricAdjoint`. -/
theorem inner_metricAdjoint_left {M : E →L[𝕜] E} (hM : IsUnit M) (hMsa : IsSelfAdjoint M)
    (A : E →L[𝕜] E) (x y : E) : ⟪M.metricAdjoint A x, M y⟫_𝕜 = ⟪x, M (A y)⟫_𝕜 := by
  calc
    ⟪M.metricAdjoint A x, M y⟫_𝕜
        = ⟪x, (M.metricAdjoint A).adjoint (M y)⟫_𝕜 := (adjoint_inner_right _ _ _).symm
    _ = ⟪x, (M ∘L A ∘L Ring.inverse M) (M y)⟫_𝕜 := by
          rw [metricAdjoint_def, adjoint_comp, adjoint_comp, adjoint_adjoint, hMsa.adjoint_eq,
            adjoint_ringInverse hM, hMsa.adjoint_eq, comp_assoc]
    _ = ⟪x, M (A y)⟫_𝕜 := by
          rw [comp_apply, comp_apply, ← comp_apply (Ring.inverse M) M,
            ringInverse_comp_cancel hM, one_apply_eq_self]

/-- `M.metricAdjoint A` is an `M`-deformed adjoint of `A`. -/
theorem isDeformedAdjoint_metricAdjoint {M : E →L[𝕜] E} (hM : IsUnit M) (hMsa : IsSelfAdjoint M)
    (A : E →L[𝕜] E) : M.IsDeformedAdjoint A (M.metricAdjoint A) :=
  inner_metricAdjoint_left hM hMsa A

/-- For strictly positive `M`, `M.IsDeformedAdjoint A A'` holds iff `A' = M.metricAdjoint A`. -/
theorem isDeformedAdjoint_iff_eq_metricAdjoint {M : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (A A' : E →L[𝕜] E) : M.IsDeformedAdjoint A A' ↔ A' = M.metricAdjoint A := by
  rw [isDeformedAdjoint_iff hM.nonneg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      A' = (Ring.inverse M ∘L M) ∘L A' := by
            rw [ringInverse_comp_cancel hM.isUnit, one_def, id_comp]
      _ = Ring.inverse M ∘L (M ∘L A') := by simp only [comp_assoc]
      _ = Ring.inverse M ∘L (A.adjoint ∘L M) := by rw [h]
      _ = M.metricAdjoint A := by rw [metricAdjoint_def]
  · rw [h, metricAdjoint_def, ← comp_assoc, comp_ringInverse_cancel hM.isUnit, one_def, id_comp]

end MetricAdjoint

section MetricInner

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- The `M`-deformed inner product `(x, y) ↦ ⟪x, M y⟫_𝕜` packaged as an
`InnerProductSpace.Core 𝕜 E` when `M` is strictly positive. -/
@[instance_reducible]
def metricInnerProductCore {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    InnerProductSpace.Core 𝕜 E where
  inner x y := ⟪x, M y⟫_𝕜
  conj_inner_symm x y := by
    rw [inner_conj_symm, (nonneg_iff_isPositive.mp hM.nonneg).inner_left_eq_inner_right]
  re_inner_nonneg x := (nonneg_iff_isPositive.mp hM.nonneg).re_inner_nonneg_right x
  add_left x y z := inner_add_left x y (M z)
  smul_left x y r := inner_smul_left x (M y) r
  definite x hx := by
    obtain ⟨_, a, ha, hle⟩ := isStrictlyPositive_iff_exists_coercive.mp hM
    have h0 : a * ‖x‖ ^ 2 ≤ 0 := by
      have h1 := hle x
      rw [hx, map_zero] at h1
      exact h1
    have hnorm : ‖x‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg ‖x‖)))

@[simp]
theorem metricInnerProductCore_inner {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) (x y : E) :
    (metricInnerProductCore hM).inner x y = ⟪x, M y⟫_𝕜 := rfl

end MetricInner

section MetricDual

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Antilinear Riesz duality equivalence `E ≃ₗ⋆[𝕜] StrongDual 𝕜 E` induced by an invertible
operator `M : E →L[𝕜] E`, sending `x` to `(InnerProductSpace.toDual 𝕜 E x).comp M`. -/
def metricDualEquiv {M : E →L[𝕜] E} (hM : IsUnit M) : E ≃ₗ⋆[𝕜] StrongDual 𝕜 E where
  toFun x := (InnerProductSpace.toDual 𝕜 E x).comp M
  invFun φ := (InnerProductSpace.toDual 𝕜 E).symm (φ.comp (Ring.inverse M))
  left_inv x := by
    dsimp only
    have hcomp : ((InnerProductSpace.toDual 𝕜 E x).comp M).comp (Ring.inverse M) =
        InnerProductSpace.toDual 𝕜 E x := by
      ext y
      rw [comp_apply, comp_apply, ← comp_apply M (Ring.inverse M),
        comp_ringInverse_cancel hM, one_apply_eq_self]
    rw [hcomp, LinearIsometryEquiv.symm_apply_apply]
  right_inv φ := by
    dsimp only
    ext y
    rw [comp_apply, LinearIsometryEquiv.apply_symm_apply, comp_apply,
      ← comp_apply (Ring.inverse M) M, ringInverse_comp_cancel hM, one_apply_eq_self]
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp [inner_smul_left]

/-- Definitional expansion of `ContinuousLinearMap.metricDualEquiv`. -/
theorem metricDualEquiv_def {M : E →L[𝕜] E} (hM : IsUnit M) (x : E) :
    metricDualEquiv hM x = (InnerProductSpace.toDual 𝕜 E x).comp M := rfl

@[simp, grind =]
theorem metricDualEquiv_apply {M : E →L[𝕜] E} (hM : IsUnit M) (x y : E) :
    metricDualEquiv hM x y = ⟪x, M y⟫_𝕜 := rfl

end MetricDual

section SquareRootFactorization

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

section ExplicitCFC

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Unitary similarity intertwining `M.metricAdjoint A` with the standard Hilbert adjoint via
`CFC.sqrt M` and `M.invSqrt`. -/
theorem metricAdjoint_conj_cfcSqrt {M : E →L[𝕜] E} (hM : IsStrictlyPositive M) (A : E →L[𝕜] E) :
    CFC.sqrt M ∘L M.metricAdjoint A ∘L M.invSqrt = (CFC.sqrt M ∘L A ∘L M.invSqrt).adjoint := by
  have hR_adj : (CFC.sqrt M).adjoint = CFC.sqrt M := adjoint_cfcSqrt M
  have hRi_adj : (M.invSqrt).adjoint = M.invSqrt := adjoint_invSqrt M
  rw [adjoint_comp, adjoint_comp, hRi_adj, hR_adj, metricAdjoint_def]
  calc
    CFC.sqrt M ∘L (Ring.inverse M ∘L A.adjoint ∘L M) ∘L M.invSqrt
        = CFC.sqrt M ∘L ((M.invSqrt ∘L M.invSqrt) ∘L A.adjoint ∘L
            (CFC.sqrt M ∘L CFC.sqrt M)) ∘L M.invSqrt := by
          rw [invSqrt_comp_invSqrt_eq_inv hM, cfcSqrt_comp_cfcSqrt hM.nonneg]
    _ = (CFC.sqrt M ∘L M.invSqrt) ∘L (M.invSqrt ∘L A.adjoint ∘L CFC.sqrt M) ∘L
          (CFC.sqrt M ∘L M.invSqrt) := by simp only [comp_assoc]
    _ = M.invSqrt ∘L A.adjoint ∘L CFC.sqrt M := by
          rw [cfcSqrt_comp_invSqrt hM, one_def, id_comp, comp_id]

private lemma isStrictlyPositive_comp_of_metricAdjoint_aux {M B : E →L[𝕜] E}
    (hM : IsStrictlyPositive M) (hBsa : M.metricAdjoint B = B) (hBunit : IsUnit B)
    (hBpos : ∀ x : E, 0 ≤ RCLike.re ⟪x, M (B x)⟫_𝕜) : IsStrictlyPositive (M ∘L B) := by
  have hMsa : IsSelfAdjoint M := hM.nonneg.isSelfAdjoint
  have hBM : B.adjoint ∘L M = M ∘L B := (metricAdjoint_self_iff hM.isUnit).mp hBsa
  have hsa : IsSelfAdjoint (M ∘L B) := by
    rw [isSelfAdjoint_iff', adjoint_comp, hMsa.adjoint_eq, hBM]
  have hnonneg : 0 ≤ M ∘L B := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hsa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, inner_re_symm]
    exact hBpos x
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hnonneg, hM.isUnit.mul hBunit⟩

private lemma exists_metricAdjoint_comp_self_eq_aux {M B : E →L[𝕜] E}
    (hM : IsStrictlyPositive M) (hBsa : M.metricAdjoint B = B) (hBunit : IsUnit B)
    (hBpos : ∀ x : E, 0 ≤ RCLike.re ⟪x, M (B x)⟫_𝕜) :
    ∃ S : E →L[𝕜] E, IsUnit S ∧ M.metricAdjoint S = S ∧ M.metricAdjoint S ∘L S = B ∧
      S ∘L S = B := by
  set R : E →L[𝕜] E := CFC.sqrt M
  set Rinv : E →L[𝕜] E := M.invSqrt
  set T : E →L[𝕜] E := R ∘L B ∘L Rinv
  have hTadj : T.adjoint = T := by
    have hconj := metricAdjoint_conj_cfcSqrt hM B
    rw [hBsa] at hconj
    exact hconj.symm
  have hTsa : IsSelfAdjoint T := isSelfAdjoint_iff'.mpr hTadj
  have hTnonneg : 0 ≤ T := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hTsa, fun y ↦ ?_⟩
    rw [reApplyInnerSelf_apply, inner_re_symm]
    set x : E := Rinv y
    have hRx : R x = y := cfcSqrt_apply_invSqrt hM y
    have hinner : ⟪y, T y⟫_𝕜 = ⟪x, M (B x)⟫_𝕜 := by
      calc
        ⟪y, T y⟫_𝕜 = ⟪R x, R (B x)⟫_𝕜 := by rw [hRx]; rfl
        _ = ⟪R.adjoint (R x), B x⟫_𝕜 := (adjoint_inner_left R (B x) (R x)).symm
        _ = ⟪(R ∘L R) x, B x⟫_𝕜 := by rw [adjoint_cfcSqrt M]; rfl
        _ = ⟪M x, B x⟫_𝕜 := by rw [cfcSqrt_comp_cfcSqrt hM.nonneg]
        _ = ⟪x, M (B x)⟫_𝕜 := by
          simpa using (nonneg_iff_isPositive.mp hM.nonneg).isSymmetric.apply_clm x (B x)
    rw [hinner]
    exact hBpos x
  have hTunit : IsUnit T := (isUnit_cfcSqrt hM).mul (hBunit.mul (isUnit_invSqrt hM))
  have hTsp : IsStrictlyPositive T := IsStrictlyPositive.iff_of_unital.mpr ⟨hTnonneg, hTunit⟩
  set Q : E →L[𝕜] E := CFC.sqrt T
  set S : E →L[𝕜] E := Rinv ∘L Q ∘L R
  have hSunit : IsUnit S := (isUnit_invSqrt hM).mul ((isUnit_cfcSqrt hTsp).mul (isUnit_cfcSqrt hM))
  have hSS : S ∘L S = B := by
    calc
      S ∘L S
          = Rinv ∘L Q ∘L (R ∘L Rinv) ∘L Q ∘L R := by simp only [S, comp_assoc]
      _ = Rinv ∘L Q ∘L (1 : E →L[𝕜] E) ∘L Q ∘L R := by rw [cfcSqrt_comp_invSqrt hM]
      _ = Rinv ∘L (Q ∘L Q) ∘L R := by simp only [comp_assoc, one_def, id_comp]
      _ = Rinv ∘L T ∘L R := by rw [cfcSqrt_comp_cfcSqrt hTnonneg]
      _ = (Rinv ∘L R) ∘L B ∘L (Rinv ∘L R) := by simp only [T, comp_assoc]
      _ = B := by rw [invSqrt_comp_cfcSqrt hM, one_def, id_comp, comp_id]
  have hSsa : M.metricAdjoint S = S := by
    rw [metricAdjoint_def, adjoint_comp, adjoint_comp, adjoint_cfcSqrt M, adjoint_cfcSqrt T,
      adjoint_invSqrt M]
    calc
      Ring.inverse M ∘L (R ∘L Q ∘L Rinv) ∘L M
          = (Rinv ∘L Rinv) ∘L (R ∘L Q ∘L Rinv) ∘L (R ∘L R) := by
            rw [invSqrt_comp_invSqrt_eq_inv hM, cfcSqrt_comp_cfcSqrt hM.nonneg]
      _ = Rinv ∘L (Rinv ∘L R) ∘L Q ∘L (Rinv ∘L R) ∘L R := by simp only [comp_assoc]
      _ = Rinv ∘L (1 : E →L[𝕜] E) ∘L Q ∘L (1 : E →L[𝕜] E) ∘L R := by
            rw [invSqrt_comp_cfcSqrt hM]
      _ = S := by simp only [S, one_def, id_comp]
  exact ⟨S, hSunit, hSsa, by rw [hSsa, hSS], hSS⟩

private lemma isStrictlyPositive_comp_of_eq_metricAdjoint_comp_aux {M Ω B : E →L[𝕜] E}
    (hM : IsStrictlyPositive M) (hΩ : IsUnit Ω) (hB : B = M.metricAdjoint Ω ∘L Ω) :
    M.metricAdjoint B = B ∧ IsUnit B ∧ (∀ x : E, 0 ≤ RCLike.re ⟪x, M (B x)⟫_𝕜) ∧
      IsStrictlyPositive (M ∘L B) := by
  have hMsa : IsSelfAdjoint M := hM.nonneg.isSelfAdjoint
  have hBsa : M.metricAdjoint B = B := by
    rw [hB, metricAdjoint_comp hM.isUnit, metricAdjoint_metricAdjoint hM.isUnit hMsa Ω]
  have hBunit : IsUnit B := by
    rw [hB]
    exact (isUnit_metricAdjoint hM.isUnit hΩ).mul hΩ
  have hBpos : ∀ x : E, 0 ≤ RCLike.re ⟪x, M (B x)⟫_𝕜 := by
    intro x
    rw [hB, comp_apply,
      ← inner_metricAdjoint_left hM.isUnit hMsa (M.metricAdjoint Ω) x (Ω x),
      metricAdjoint_metricAdjoint hM.isUnit hMsa Ω]
    exact (nonneg_iff_isPositive.mp hM.nonneg).re_inner_nonneg_right (Ω x)
  exact ⟨hBsa, hBunit, hBpos, isStrictlyPositive_comp_of_metricAdjoint_aux hM hBsa hBunit hBpos⟩

end ExplicitCFC

/-- If `M` is strictly positive and `B` is `M`-self-adjoint, invertible, and `M`-nonnegative,
then `M ∘L B` is strictly positive. -/
theorem isStrictlyPositive_comp_of_metricAdjoint {M B : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (hBsa : M.metricAdjoint B = B) (hBunit : IsUnit B)
    (hBpos : ∀ x : E, 0 ≤ RCLike.re ⟪x, M (B x)⟫_𝕜) : IsStrictlyPositive (M ∘L B) :=
  @isStrictlyPositive_comp_of_metricAdjoint_aux 𝕜 E _ _ _ _
    ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower M B hM hBsa hBunit hBpos

/-- Every `M`-self-adjoint, invertible, `M`-nonnegative operator `B` (for strictly positive `M`)
admits an invertible `M`-self-adjoint square root `S` with `M.metricAdjoint S ∘L S = B` and
`S ∘L S = B`. -/
theorem exists_metricAdjoint_comp_self_eq {M B : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (hBsa : M.metricAdjoint B = B) (hBunit : IsUnit B)
    (hBpos : ∀ x : E, 0 ≤ RCLike.re ⟪x, M (B x)⟫_𝕜) :
    ∃ S : E →L[𝕜] E, IsUnit S ∧ M.metricAdjoint S = S ∧ M.metricAdjoint S ∘L S = B ∧
      S ∘L S = B :=
  @exists_metricAdjoint_comp_self_eq_aux 𝕜 E _ _ _ _
    ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower M B hM hBsa hBunit hBpos

/-- Converse direction: if `M` is strictly positive, `Ω` is invertible, and
`B = M.metricAdjoint Ω ∘L Ω`, then `B` is `M`-self-adjoint, invertible, and `M`-nonnegative,
and `M ∘L B` is strictly positive. -/
theorem isStrictlyPositive_comp_of_eq_metricAdjoint_comp {M Ω B : E →L[𝕜] E}
    (hM : IsStrictlyPositive M) (hΩ : IsUnit Ω) (hB : B = M.metricAdjoint Ω ∘L Ω) :
    M.metricAdjoint B = B ∧ IsUnit B ∧ (∀ x : E, 0 ≤ RCLike.re ⟪x, M (B x)⟫_𝕜) ∧
      IsStrictlyPositive (M ∘L B) :=
  @isStrictlyPositive_comp_of_eq_metricAdjoint_comp_aux 𝕜 E _ _ _ _
    ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower M Ω B hM hΩ hB

/-- Equivalence between admitting a twisted Gram factorization `B = M.metricAdjoint Ω ∘L Ω` with
invertible `Ω` and being `M`-self-adjoint, invertible, and `M`-nonnegative. -/
theorem metricAdjoint_comp_self_eq_iff {M B : E →L[𝕜] E} (hM : IsStrictlyPositive M) :
    (∃ Ω : E →L[𝕜] E, IsUnit Ω ∧ B = M.metricAdjoint Ω ∘L Ω) ↔
      M.metricAdjoint B = B ∧ IsUnit B ∧ ∀ x : E, 0 ≤ RCLike.re ⟪x, M (B x)⟫_𝕜 := by
  refine ⟨?_, fun ⟨hBsa, hBunit, hBpos⟩ ↦ ?_⟩
  · rintro ⟨Ω, hΩ, rfl⟩
    have h := isStrictlyPositive_comp_of_eq_metricAdjoint_comp hM hΩ rfl
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · obtain ⟨S, hSunit, _, hSS, _⟩ := exists_metricAdjoint_comp_self_eq hM hBsa hBunit hBpos
    exact ⟨S, hSunit, hSS.symm⟩

end SquareRootFactorization

end ContinuousLinearMap
