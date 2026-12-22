module

public import PaperLib.Order.Interval.Subdivision
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex One-Dimensional Sobolev Spaces on Bounded Intervals

Distributional complex-valued Lebesgue and first-order Sobolev spaces on a general bounded interval
`[a, b]` (`a, b : ℝ`), built directly on `TauCeti.HasWeakLineDerivOn`: `L²(a, b; ℂ)`, zero-mean
`L₀²(a, b; ℂ)` (submodule guarded by `a ≤ b` against reversed-limit totalization), `H¹(a, b; ℂ)`,
and `H₀¹(a, b; ℂ)`, with absolute-continuity bridges, piecewise gluing across
`Order.IsStrictIntervalSubdivision`, sesquilinear integration by parts, the Du Bois–Reymond lemma
on `H₀¹(a, b; ℂ)`, localized `C¹` bump and affine trace tests, and sharpness witnesses.

## Main declarations

* `L²` & `L₀²`: `IsInL2Interval`, `isInL2Interval_iff_integrableOn_norm_sq`, `l2IntervalSubmodule`,
  `l2IntervalPairing`, `intervalIntegrable_mul_star_of_isInL2Interval`, `star_l2IntervalPairing`,
  `l2IntervalPairing_self`, `IsInZeroMeanL2Interval`, `zeroMeanL2IntervalSubmodule`.
* `H¹` & `H₀¹`: `IsInH1Interval`, `h1IntervalSubmodule`, `IsInH1Interval.isInL2Interval`,
  `.ae_eq_deriv`, `.hasWeakLineDerivOn_deriv`, `.memLp_deriv`, `.intervalIntegrable_deriv`,
  `.ae_hasDerivAt`, `.integral_deriv_eq_sub`, `.absolutelyContinuousOnInterval`,
  `isInH1Interval_iff_absolutelyContinuousOnInterval`, `.star`, `.deriv_star_ae_eq`,
  `isInH1Interval_of_contDiffOn`, `isInH1Interval_of_contDiff`, `isInH1Interval_of_integral_eq_sub`,
  `isInH1Interval_of_hasDerivAt_off_countable`, `isInH1Interval_of_subdivision`,
  `isInH1Interval_of_subdivision_continuousOn`, `IsInH1ZeroInterval`, `h1ZeroIntervalSubmodule`.
* IBP & Du Bois–Reymond: `deriv_star_complex`, `integral_deriv_mul_star_add_mul_deriv_star`,
  `integral_deriv_mul_star_eq_sub`, `integral_deriv_mul_star_of_h1Zero`,
  `l2IntervalPairing_deriv_of_h1Zero`, `quarticBump`, `contDiff_quarticBump`,
  `isInH1ZeroInterval_quarticBump`, `leftAffineTest`, `rightAffineTest`,
  `eq_zero_on_Ioo_of_integral_mul_star_h1Zero`.
* Witnesses: `intervalArch`, `isInH1ZeroInterval_intervalArch`, `not_isInH1ZeroInterval_one`,
  `intervalZeroMeanStep`, `isInZeroMeanL2Interval_step`, `not_isInH1Interval_step`,
  `leftInvWitness`, `not_isInL2Interval_leftInvWitness`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

private lemma isFiniteMeasure_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by simp⟩

private noncomputable def mulLeftCLM (c : ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) c

private lemma memLp_star_of_memLp {μ : Measure ℝ} {w : ℝ → ℂ} (hw : MemLp w 2 μ) :
    MemLp (fun y ↦ star (w y)) 2 μ := by
  have hm : AEStronglyMeasurable (fun y ↦ star (w y)) μ :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simpa only [norm_star] using (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw

private lemma intervalIntegral_conj_eq (a b : ℝ) (f : ℝ → ℂ) :
    ∫ y in a..b, star (f y) = star (∫ y in a..b, f y) := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_conj
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (a := b),
      intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
      Complex.star_def, map_neg, ← integral_conj]

private lemma memLp_of_continuousOn_Icc {a b : ℝ} {w : ℝ → ℂ} (hw : ContinuousOn w (Icc a b)) :
    MemLp w 2 (volume.restrict (Ioo a b)) := by
  rw [memLp_two_iff_integrable_sq_norm
    ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hw.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-! ### Complex Lebesgue space `L²(a, b; ℂ)` and sesquilinear pairing -/

section L2Interval

variable {a b : ℝ} {u v u₁ u₂ v₁ v₂ w q q₁ q₂ : ℝ → ℂ}

/-- Membership predicate for the complex Lebesgue space `L²(a, b; ℂ)` on `Ioo a b`. -/
def IsInL2Interval (a b : ℝ) (w : ℝ → ℂ) : Prop := MemLp w 2 (volume.restrict (Ioo a b))

theorem isInL2Interval_def (a b : ℝ) (w : ℝ → ℂ) :
    IsInL2Interval a b w = MemLp w 2 (volume.restrict (Ioo a b)) := by rfl

@[simp, grind =] theorem isInL2Interval_iff :
    IsInL2Interval a b w ↔ MemLp w 2 (volume.restrict (Ioo a b)) := by rfl

/-- `L²(a, b; ℂ)` membership is equivalent to strong measurability together with integrability of
the squared norm on `Ioo a b`. -/
theorem isInL2Interval_iff_integrableOn_norm_sq :
    IsInL2Interval a b w ↔ AEStronglyMeasurable w (volume.restrict (Ioo a b)) ∧
      IntegrableOn (fun y ↦ ‖w y‖ ^ 2) (Ioo a b) volume :=
  ⟨fun hw ↦ ⟨hw.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw⟩,
    fun ⟨hm, hi⟩ ↦ (memLp_two_iff_integrable_sq_norm hm).2 hi⟩

theorem isInL2Interval_zero (a b : ℝ) : IsInL2Interval a b 0 := MemLp.zero

theorem IsInL2Interval.add (hu : IsInL2Interval a b u) (hv : IsInL2Interval a b v) :
    IsInL2Interval a b (u + v) := MemLp.add hu hv

theorem IsInL2Interval.neg (hu : IsInL2Interval a b u) : IsInL2Interval a b (-u) := MemLp.neg hu

theorem IsInL2Interval.sub (hu : IsInL2Interval a b u) (hv : IsInL2Interval a b v) :
    IsInL2Interval a b (u - v) := MemLp.sub hu hv

theorem IsInL2Interval.const_smul (hu : IsInL2Interval a b u) (c : ℂ) :
    IsInL2Interval a b (c • u) := MemLp.const_smul hu c

theorem IsInL2Interval.star (hu : IsInL2Interval a b u) :
    IsInL2Interval a b (fun y ↦ Star.star (u y)) := memLp_star_of_memLp hu

theorem IsInL2Interval.congr_ae (hu : IsInL2Interval a b u)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) : IsInL2Interval a b v := MemLp.ae_eq huv hu

/-- Every function in `L²(a, b; ℂ)` is integrable on `Ioo a b`. -/
theorem IsInL2Interval.integrableOn (hw : IsInL2Interval a b w) :
    IntegrableOn w (Ioo a b) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_Ioo a b
  exact hw.integrable one_le_two

/-- For `a ≤ b`, every function in `L²(a, b; ℂ)` is interval integrable on `a..b`. -/
theorem IsInL2Interval.intervalIntegrable (hab : a ≤ b) (hw : IsInL2Interval a b w) :
    IntervalIntegrable w volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hw.integrableOn

/-- Every function continuous on `Icc a b` belongs to `L²(a, b; ℂ)`. -/
theorem isInL2Interval_of_continuousOn (hw : ContinuousOn w (Icc a b)) :
    IsInL2Interval a b w := memLp_of_continuousOn_Icc hw

/-- The complex vector subspace of functions in `L²(a, b; ℂ)`. -/
def l2IntervalSubmodule (a b : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {w | IsInL2Interval a b w}
  zero_mem' := isInL2Interval_zero a b
  add_mem' := fun hu hv ↦ hu.add hv
  smul_mem' := fun c _ hu ↦ hu.const_smul c

theorem l2IntervalSubmodule_def (a b : ℝ) :
    (l2IntervalSubmodule a b : Set (ℝ → ℂ)) = {w | IsInL2Interval a b w} := by rfl

@[simp, grind =] theorem mem_l2IntervalSubmodule_iff :
    w ∈ l2IntervalSubmodule a b ↔ IsInL2Interval a b w := by rfl

/-- Sesquilinear `L²(a, b; ℂ)` pairing `∫ y in a..b, u y * star (v y)`, linear in the first
argument and conjugate-linear in the second. -/
noncomputable def l2IntervalPairing (a b : ℝ) (u v : ℝ → ℂ) : ℂ :=
  ∫ y in a..b, u y * star (v y)

theorem l2IntervalPairing_def (a b : ℝ) (u v : ℝ → ℂ) :
    l2IntervalPairing a b u v = ∫ y in a..b, u y * star (v y) := by rfl

@[simp, grind =] theorem l2IntervalPairing_apply (a b : ℝ) (u v : ℝ → ℂ) :
    l2IntervalPairing a b u v = ∫ y in a..b, u y * star (v y) := by rfl

/-- For `a ≤ b` and `u, v ∈ L²(a, b; ℂ)`, `u * star v` is interval integrable on `a..b`. -/
theorem intervalIntegrable_mul_star_of_isInL2Interval (hab : a ≤ b)
    (hu : IsInL2Interval a b u) (hv : IsInL2Interval a b v) :
    IntervalIntegrable (fun y ↦ u y * star (v y)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 <|
    (isInL2Interval_iff.1 hu).integrable_mul (isInL2Interval_iff.1 hv.star)

theorem l2IntervalPairing_zero_left (a b : ℝ) (v : ℝ → ℂ) : l2IntervalPairing a b 0 v = 0 := by simp

theorem l2IntervalPairing_zero_right (a b : ℝ) (u : ℝ → ℂ) : l2IntervalPairing a b u 0 = 0 := by
  simp

/-- Left additivity of `TauCeti.l2IntervalPairing` for `a ≤ b`. -/
theorem l2IntervalPairing_add_left (hab : a ≤ b)
    (hu₁ : IsInL2Interval a b u₁) (hu₂ : IsInL2Interval a b u₂) (hv : IsInL2Interval a b v) :
    l2IntervalPairing a b (u₁ + u₂) v =
      l2IntervalPairing a b u₁ v + l2IntervalPairing a b u₂ v := by
  simp only [l2IntervalPairing_apply, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_mul_star_of_isInL2Interval hab hu₁ hv)
    (intervalIntegrable_mul_star_of_isInL2Interval hab hu₂ hv)

/-- Right additivity of `TauCeti.l2IntervalPairing` for `a ≤ b`. -/
theorem l2IntervalPairing_add_right (hab : a ≤ b)
    (hu : IsInL2Interval a b u) (hv₁ : IsInL2Interval a b v₁) (hv₂ : IsInL2Interval a b v₂) :
    l2IntervalPairing a b u (v₁ + v₂) =
      l2IntervalPairing a b u v₁ + l2IntervalPairing a b u v₂ := by
  simp only [l2IntervalPairing_apply, Pi.add_apply, star_add, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_mul_star_of_isInL2Interval hab hu hv₁)
    (intervalIntegrable_mul_star_of_isInL2Interval hab hu hv₂)

/-- Left complex homogeneity of `TauCeti.l2IntervalPairing`. -/
theorem l2IntervalPairing_smul_left (a b : ℝ) (c : ℂ) (u v : ℝ → ℂ) :
    l2IntervalPairing a b (c • u) v = c * l2IntervalPairing a b u v := by
  simp only [l2IntervalPairing_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- Right conjugate-homogeneity of `TauCeti.l2IntervalPairing`. -/
theorem l2IntervalPairing_smul_right (a b : ℝ) (c : ℂ) (u v : ℝ → ℂ) :
    l2IntervalPairing a b u (c • v) = star c * l2IntervalPairing a b u v := by
  simp only [l2IntervalPairing_apply, Pi.smul_apply, smul_eq_mul, star_mul]
  rw [show (fun y ↦ u y * (star (v y) * star c)) = fun y ↦ star c * (u y * star (v y)) from
    funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]

/-- Hermitian symmetry of `TauCeti.l2IntervalPairing`. -/
theorem star_l2IntervalPairing (a b : ℝ) (u v : ℝ → ℂ) :
    star (l2IntervalPairing a b u v) = l2IntervalPairing a b v u := by
  rw [l2IntervalPairing_apply, l2IntervalPairing_apply, ← intervalIntegral_conj_eq]
  congr 1; ext y; simp [mul_comm]

/-- Self-pairing equals the coerced real integral of the squared norm. -/
theorem l2IntervalPairing_self (a b : ℝ) (u : ℝ → ℂ) :
    l2IntervalPairing a b u u = ((∫ y in a..b, ‖u y‖ ^ 2 : ℝ) : ℂ) := by
  rw [l2IntervalPairing_apply, ← intervalIntegral.integral_ofReal]
  congr 1; ext y; rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Nonnegativity of the real part of the self-pairing when `a ≤ b`. -/
theorem l2IntervalPairing_self_re_nonneg (hab : a ≤ b) (u : ℝ → ℂ) :
    0 ≤ (l2IntervalPairing a b u u).re := by
  rw [l2IntervalPairing_self, Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-! ### Zero-mean complex Lebesgue space `L₀²(a, b; ℂ)` -/

/-- Membership predicate for the zero-mean subspace `L₀²(a, b; ℂ)`. -/
def IsInZeroMeanL2Interval (a b : ℝ) (q : ℝ → ℂ) : Prop :=
  IsInL2Interval a b q ∧ ∫ y in a..b, q y = 0

theorem isInZeroMeanL2Interval_def (a b : ℝ) (q : ℝ → ℂ) :
    IsInZeroMeanL2Interval a b q = (IsInL2Interval a b q ∧ ∫ y in a..b, q y = 0) := by rfl

@[simp, grind =] theorem isInZeroMeanL2Interval_iff :
    IsInZeroMeanL2Interval a b q ↔ IsInL2Interval a b q ∧ ∫ y in a..b, q y = 0 := by rfl

theorem IsInZeroMeanL2Interval.isInL2Interval (hq : IsInZeroMeanL2Interval a b q) :
    IsInL2Interval a b q := hq.1

theorem IsInZeroMeanL2Interval.integral_eq_zero (hq : IsInZeroMeanL2Interval a b q) :
    ∫ y in a..b, q y = 0 := hq.2

theorem isInZeroMeanL2Interval_zero (a b : ℝ) : IsInZeroMeanL2Interval a b 0 :=
  ⟨isInL2Interval_zero a b, by simp⟩

/-- For `a ≤ b`, `L₀²(a, b; ℂ)` is closed under addition. The guard `a ≤ b` is necessary because
for `b < a`, `Ioo a b = ∅` gives no integrability on `(b, a]` against totalized integrals. -/
theorem IsInZeroMeanL2Interval.add (hab : a ≤ b)
    (hq₁ : IsInZeroMeanL2Interval a b q₁) (hq₂ : IsInZeroMeanL2Interval a b q₂) :
    IsInZeroMeanL2Interval a b (q₁ + q₂) :=
  ⟨hq₁.1.add hq₂.1, by
    rw [show (fun y ↦ (q₁ + q₂) y) = fun y ↦ q₁ y + q₂ y from rfl,
      intervalIntegral.integral_add (hq₁.1.intervalIntegrable hab) (hq₂.1.intervalIntegrable hab),
      hq₁.2, hq₂.2, add_zero]⟩

theorem IsInZeroMeanL2Interval.neg (hq : IsInZeroMeanL2Interval a b q) :
    IsInZeroMeanL2Interval a b (-q) := ⟨hq.1.neg, by simp [hq.2]⟩

theorem IsInZeroMeanL2Interval.sub (hab : a ≤ b)
    (hq₁ : IsInZeroMeanL2Interval a b q₁) (hq₂ : IsInZeroMeanL2Interval a b q₂) :
    IsInZeroMeanL2Interval a b (q₁ - q₂) := by
  simpa only [sub_eq_add_neg] using hq₁.add hab hq₂.neg

theorem IsInZeroMeanL2Interval.const_smul (hq : IsInZeroMeanL2Interval a b q) (c : ℂ) :
    IsInZeroMeanL2Interval a b (c • q) :=
  ⟨hq.1.const_smul c, by
    simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul, hq.2, mul_zero]⟩

theorem IsInZeroMeanL2Interval.star (hq : IsInZeroMeanL2Interval a b q) :
    IsInZeroMeanL2Interval a b (fun y ↦ Star.star (q y)) :=
  ⟨hq.1.star, by rw [intervalIntegral_conj_eq, hq.2, star_zero]⟩

/-- For `a ≤ b`, the zero-mean subspace `L₀²(a, b; ℂ)` as a complex `Submodule`. The hypothesis
`a ≤ b` guards against reversed-limit totalization where `Ioo a b = ∅`. -/
def zeroMeanL2IntervalSubmodule (a b : ℝ) (hab : a ≤ b) : Submodule ℂ (ℝ → ℂ) where
  carrier := {q | IsInZeroMeanL2Interval a b q}
  zero_mem' := isInZeroMeanL2Interval_zero a b
  add_mem' := fun hq₁ hq₂ ↦ hq₁.add hab hq₂
  smul_mem' := fun c _ hq ↦ hq.const_smul c

theorem zeroMeanL2IntervalSubmodule_def (a b : ℝ) (hab : a ≤ b) :
    (zeroMeanL2IntervalSubmodule a b hab : Set (ℝ → ℂ)) =
      {q | IsInZeroMeanL2Interval a b q} := by rfl

@[simp, grind =] theorem mem_zeroMeanL2IntervalSubmodule_iff (hab : a ≤ b) :
    q ∈ zeroMeanL2IntervalSubmodule a b hab ↔ IsInZeroMeanL2Interval a b q := by rfl

end L2Interval

/-! ### Distributional Sobolev spaces `H¹(a, b; ℂ)` and `H₀¹(a, b; ℂ)` -/

section H1Interval

variable {a b : ℝ} {u v w w' g : ℝ → ℂ}

/-- Pointwise identity commuting classical real differentiation with complex conjugation. Holds
unconditionally for all `f : ℝ → ℂ` and `t : ℝ`, including at points of non-differentiability. -/
theorem deriv_star_complex (f : ℝ → ℂ) (t : ℝ) :
    deriv (fun y ↦ star (f y)) t = star (deriv f t) := by
  by_cases hf : DifferentiableAt ℝ f t
  · simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.star_def] using (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · have hstar : ¬ DifferentiableAt ℝ (fun y ↦ star (f y)) t := fun hsf ↦
      hf ((show (⇑Complex.conjCLE ∘ fun y ↦ star (f y)) = f from funext fun _ ↦ by simp) ▸
        Complex.conjCLE.differentiableAt.comp t hsf)
    rw [deriv_zero_of_not_differentiableAt hstar, deriv_zero_of_not_differentiableAt hf, star_zero]

/-- Membership predicate for the distributional complex Sobolev space `H¹(a, b; ℂ)`: continuous
on `Icc a b` with a weak derivative in `L²(a, b; ℂ)` via `TauCeti.HasWeakLineDerivOn`. -/
def IsInH1Interval (a b : ℝ) (w : ℝ → ℂ) : Prop :=
  ContinuousOn w (Icc a b) ∧
    ∃ w' : ℝ → ℂ, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1 ∧
      MemLp w' 2 (volume.restrict (Ioo a b))

theorem isInH1Interval_def (a b : ℝ) (w : ℝ → ℂ) :
    IsInH1Interval a b w = (ContinuousOn w (Icc a b) ∧
      ∃ w' : ℝ → ℂ, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1 ∧
        MemLp w' 2 (volume.restrict (Ioo a b))) := by rfl

@[simp, grind =] theorem isInH1Interval_iff :
    IsInH1Interval a b w ↔ ContinuousOn w (Icc a b) ∧
      ∃ w' : ℝ → ℂ, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1 ∧
        MemLp w' 2 (volume.restrict (Ioo a b)) := by rfl

theorem IsInH1Interval.continuousOn (hw : IsInH1Interval a b w) : ContinuousOn w (Icc a b) := hw.1

/-- Embedding `H¹(a, b; ℂ) ⊆ L²(a, b; ℂ)`. -/
theorem IsInH1Interval.isInL2Interval (hw : IsInH1Interval a b w) : IsInL2Interval a b w :=
  isInL2Interval_of_continuousOn hw.1

theorem isInH1Interval_zero (a b : ℝ) : IsInH1Interval a b 0 :=
  ⟨continuousOn_const, 0, hasWeakLineDerivOn_zero, MemLp.zero⟩

theorem isInH1Interval_const (a b : ℝ) (c : ℂ) : IsInH1Interval a b (fun _ ↦ c) :=
  ⟨continuousOn_const, 0, hasWeakLineDerivOn_const c, MemLp.zero⟩

theorem IsInH1Interval.add : IsInH1Interval a b u → IsInH1Interval a b v →
    IsInH1Interval a b (u + v)
  | ⟨hcu, u', hwu, hlu⟩, ⟨hcv, v', hwv, hlv⟩ => ⟨hcu.add hcv, u' + v', hwu.add hwv, hlu.add hlv⟩

theorem IsInH1Interval.neg : IsInH1Interval a b u → IsInH1Interval a b (-u)
  | ⟨hcu, u', hwu, hlu⟩ => ⟨hcu.neg, -u', hwu.neg, hlu.neg⟩

theorem IsInH1Interval.sub : IsInH1Interval a b u → IsInH1Interval a b v →
    IsInH1Interval a b (u - v)
  | ⟨hcu, u', hwu, hlu⟩, ⟨hcv, v', hwv, hlv⟩ => ⟨hcu.sub hcv, u' - v', hwu.sub hwv, hlu.sub hlv⟩

theorem IsInH1Interval.const_smul : IsInH1Interval a b u → (c : ℂ) → IsInH1Interval a b (c • u)
  | ⟨hcu, u', hwu, hlu⟩, c =>
      ⟨hcu.const_smul c, c • u', hwu.clm_comp (mulLeftCLM c), hlu.const_smul c⟩

/-- `H¹(a, b; ℂ)` is closed under complex conjugation. -/
theorem IsInH1Interval.star : IsInH1Interval a b u →
    IsInH1Interval a b (fun y ↦ Star.star (u y))
  | ⟨hcu, u', hwu, hlu⟩ => ⟨Complex.conjCLE.continuous.comp_continuousOn hcu,
      fun y ↦ Star.star (u' y), hwu.clm_comp Complex.conjCLE.toContinuousLinearMap,
      memLp_star_of_memLp hlu⟩

/-- The complex Sobolev space `H¹(a, b; ℂ)` as a complex `Submodule`. -/
def h1IntervalSubmodule (a b : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {w | IsInH1Interval a b w}
  zero_mem' := isInH1Interval_zero a b
  add_mem' := fun hu hv ↦ hu.add hv
  smul_mem' := fun c _ hu ↦ hu.const_smul c

theorem h1IntervalSubmodule_def (a b : ℝ) :
    (h1IntervalSubmodule a b : Set (ℝ → ℂ)) = {w | IsInH1Interval a b w} := by rfl

@[simp, grind =] theorem mem_h1IntervalSubmodule_iff :
    w ∈ h1IntervalSubmodule a b ↔ IsInH1Interval a b w := by rfl

/-- Any weak derivative `w'` of `w ∈ H¹(a, b; ℂ)` agrees almost everywhere on `Ioo a b` with
the classical derivative `deriv w`. -/
theorem IsInH1Interval.ae_eq_deriv (hw : IsInH1Interval a b w)
    (hwd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1) :
    w' =ᵐ[volume.restrict (Ioo a b)] deriv w := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba, EventuallyEq]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hwd.ae_hasDerivAt (hw.1.mono Ioo_subset_Icc_self) EventuallyEq.rfl hab.le]
    with t ht htI
  exact (ht (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self htI)).deriv.symm

/-- For `w ∈ H¹(a, b; ℂ)`, `deriv w` is itself a weak derivative of `w` on `Ioo a b`. -/
theorem IsInH1Interval.hasWeakLineDerivOn_deriv (hw : IsInH1Interval a b w) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w (deriv w) 1 := by
  obtain ⟨w', hwd, _⟩ := hw.2; exact hwd.congr_ae_deriv (hw.ae_eq_deriv hwd)

/-- For `w ∈ H¹(a, b; ℂ)`, `deriv w` belongs to `L²(a, b; ℂ)`. -/
theorem IsInH1Interval.memLp_deriv (hw : IsInH1Interval a b w) :
    MemLp (deriv w) 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨w', hwd, hlp⟩ := hw.2; exact hlp.ae_eq (hw.ae_eq_deriv hwd)

/-- For `a ≤ b` and `w ∈ H¹(a, b; ℂ)`, `deriv w` is interval integrable on `a..b`. -/
theorem IsInH1Interval.intervalIntegrable_deriv (hab : a ≤ b) (hw : IsInH1Interval a b w) :
    IntervalIntegrable (deriv w) volume a b := IsInL2Interval.intervalIntegrable hab hw.memLp_deriv

/-- For `a ≤ b` and `w ∈ H¹(a, b; ℂ)`, `w` has classical derivative `deriv w t` a.e. on
`uIoc a b`. -/
theorem IsInH1Interval.ae_hasDerivAt (hab : a ≤ b) (hw : IsInH1Interval a b w) :
    ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w (deriv w t) t :=
  hw.hasWeakLineDerivOn_deriv.ae_hasDerivAt (hw.1.mono Ioo_subset_Icc_self) EventuallyEq.rfl hab

/-- For `a ≤ b`, `w ∈ H¹(a, b; ℂ)` with weak derivative `w'`, `w` has classical derivative `w' t`
at almost every `t ∈ uIoc a b`. -/
theorem IsInH1Interval.ae_hasDerivAt_of_weak (hab : a ≤ b) (hw : IsInH1Interval a b w)
    (hwd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1) :
    ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w (w' t) t :=
  hwd.ae_hasDerivAt (hw.1.mono Ioo_subset_Icc_self) EventuallyEq.rfl hab

/-- Fundamental theorem of calculus for `w ∈ H¹(a, b; ℂ)`: `∫ t in s..r, deriv w t = w r - w s`
for all `s, r ∈ Icc a b`. -/
theorem IsInH1Interval.integral_deriv_eq_sub {s r : ℝ} (hw : IsInH1Interval a b w)
    (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) : ∫ t in s..r, deriv w t = w r - w s :=
  hw.hasWeakLineDerivOn_deriv.integral_eq_sub (IsInL2Interval.integrableOn hw.memLp_deriv)
    hw.1 EventuallyEq.rfl hs hr

/-- For `a ≤ b`, every function in `H¹(a, b; ℂ)` is absolutely continuous on `[a, b]`. -/
theorem IsInH1Interval.absolutelyContinuousOnInterval (hab : a ≤ b) (hw : IsInH1Interval a b w) :
    AbsolutelyContinuousOnInterval w a b :=
  hw.hasWeakLineDerivOn_deriv.absolutelyContinuousOnInterval
    (IsInL2Interval.integrableOn hw.memLp_deriv) hw.1 EventuallyEq.rfl hab

/-- The conjugate of any weak derivative `w'` of `w ∈ H¹(a, b; ℂ)` agrees almost everywhere on
`Ioo a b` with `deriv (fun y ↦ star (w y))`. -/
theorem IsInH1Interval.deriv_star_ae_eq (hw : IsInH1Interval a b w)
    (hwd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1) :
    (fun y ↦ Star.star (w' y)) =ᵐ[volume.restrict (Ioo a b)]
      deriv (fun y ↦ Star.star (w y)) := by
  filter_upwards [hw.ae_eq_deriv hwd] with t ht; rw [deriv_star_complex, ht]

/-- Fundamental-theorem constructor for `H¹(a, b; ℂ)`: if `w` is continuous on `Icc a b`, `g ∈ L²`,
and `∫ s in a..t, g s = w t - w a` for all `t ∈ Ioo a b`, then `w ∈ H¹(a, b; ℂ)`. -/
theorem isInH1Interval_of_integral_eq_sub (hw : ContinuousOn w (Icc a b))
    (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Ioo a b, ∫ s in a..t, g s = w t - w a) : IsInH1Interval a b w := by
  refine ⟨hw, g, ?_, hg⟩
  have hweak := (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1)
    (w a)).add (hasWeakLineDerivOn_intervalIntegral_left (IsInL2Interval.integrableOn hg))
  refine (hweak.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add g))
  change ((fun _ ↦ w a) + fun t ↦ ∫ s in a..t, g s) =ᵐ[volume.restrict (Ioo a b)] w
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun t ht ↦ by simp only [Pi.add_apply, hftc t ht, add_sub_cancel]

/-- Exact characterization for `a ≤ b`: `w ∈ H¹(a, b; ℂ)` if and only if `w` is absolutely
continuous on `[a, b]` and `deriv w ∈ L²(a, b; ℂ)`. -/
theorem isInH1Interval_iff_absolutelyContinuousOnInterval (hab : a ≤ b) :
    IsInH1Interval a b w ↔
      AbsolutelyContinuousOnInterval w a b ∧ MemLp (deriv w) 2 (volume.restrict (Ioo a b)) := by
  refine ⟨fun hw ↦ ⟨hw.absolutelyContinuousOnInterval hab, hw.memLp_deriv⟩, fun ⟨hac, hlp⟩ ↦ ?_⟩
  refine isInH1Interval_of_integral_eq_sub (uIcc_of_le hab ▸ hac.continuousOn) hlp fun t ht ↦
    (hac.mono ?_).integral_deriv_eq_sub_of_finiteDimensional
  rw [uIcc_of_le ht.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2.le

private lemma isInH1Interval_of_le (hba : b ≤ a) (hw : ContinuousOn w (Icc a b)) :
    IsInH1Interval a b w :=
  ⟨hw, 0, hasWeakLineDerivOn_zero.congr_ae
    (by simp [Ioo_eq_empty_of_le hba, EventuallyEq]), MemLp.zero⟩

/-- Countable-exception constructor for `H¹(a, b; ℂ)`: if `w` is continuous on `Icc a b`, has
derivative `g t` outside a countable set `s`, and `g ∈ L²(a, b; ℂ)`, then `w ∈ H¹(a, b; ℂ)`. -/
theorem isInH1Interval_of_hasDerivAt_off_countable {s : Set ℝ}
    (hw : ContinuousOn w (Icc a b)) (hs : s.Countable)
    (hd : ∀ t ∈ Ioo a b \ s, HasDerivAt w (g t) t)
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) : IsInH1Interval a b w := by
  rcases le_or_gt b a with hba | hab
  · exact isInH1Interval_of_le hba hw
  refine isInH1Interval_of_integral_eq_sub hw hg fun t ht ↦ ?_
  have hsub : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le
  exact integral_eq_of_hasDerivAt_off_countable w g hs (hw.mono hsub)
    (fun r hr ↦ hd r ⟨⟨by simpa [min_eq_left ht.1.le] using hr.1.1,
      (by simpa [max_eq_right ht.1.le] using hr.1.2 : r < t).trans ht.2⟩, hr.2⟩)
    ((IsInL2Interval.intervalIntegrable hab.le hg).mono_set (by rw [uIcc_of_le hab.le]; exact hsub))

/-- Every `C¹` function on `Icc a b` belongs to `H¹(a, b; ℂ)`. -/
theorem isInH1Interval_of_contDiffOn (hw : ContDiffOn ℝ 1 w (Icc a b)) : IsInH1Interval a b w := by
  rcases le_or_gt b a with hba | hab
  · exact isInH1Interval_of_le hba hw.continuousOn
  refine isInH1Interval_of_hasDerivAt_off_countable hw.continuousOn countable_empty (fun t ht ↦ ?_)
    (memLp_of_continuousOn_Icc (hw.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))
  have hdiff : DifferentiableAt ℝ w t :=
    ((hw t (Ioo_subset_Icc_self ht.1)).contDiffAt (Filter.mem_of_superset
      (Ioo_mem_nhds ht.1.1 ht.1.2) Ioo_subset_Icc_self)).differentiableAt one_ne_zero
  rw [hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab t (Ioo_subset_Icc_self ht.1))]
  exact hdiff.hasDerivAt

/-- Every globally `C¹` function `ℝ → ℂ` belongs to `H¹(a, b; ℂ)`. -/
theorem isInH1Interval_of_contDiff (hw : ContDiff ℝ 1 w) : IsInH1Interval a b w :=
  isInH1Interval_of_contDiffOn hw.contDiffOn

private lemma memLp_restrict_iUnion_fin {N : ℕ} {f : ℝ → ℂ} {S : Fin N → Set ℝ}
    (hS : ∀ i : Fin N, MemLp f 2 (volume.restrict (S i))) :
    MemLp f 2 (volume.restrict (⋃ i : Fin N, S i)) := by
  have hm : ∀ s : Finset (Fin N),
      AEStronglyMeasurable f (volume.restrict (⋃ i ∈ s, S i)) ∧
        IntegrableOn (fun y ↦ ‖f y‖ ^ 2) (⋃ i ∈ s, S i) volume := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Measure.restrict_empty]
      exact ⟨aestronglyMeasurable_zero_measure f, integrableOn_empty⟩
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      have hmi := (hS i).aestronglyMeasurable
      exact ⟨(hmi.add_measure ih.1).mono_measure (Measure.restrict_union_le _ _),
        IntegrableOn.union ((memLp_two_iff_integrable_sq_norm hmi).1 (hS i)) ih.2⟩
  obtain ⟨hmeas, hint⟩ := hm Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at hmeas hint
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 hint

/-- **Piecewise-`H¹` gluing across a strict interval subdivision**: if `y` is a strict interval
subdivision of `[a, b]`, `w` is continuous on `Icc a b`, and on every open cell
`Ioo (y j.castSucc) (y j.succ)`, `w` has classical derivative `g` with `g ∈ L²` on that cell,
then `w ∈ H¹(a, b; ℂ)`. -/
theorem isInH1Interval_of_subdivision {N : ℕ} {y : Fin (N + 1) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hw : ContinuousOn w (Icc a b))
    (hd : ∀ j : Fin N, ∀ t ∈ Ioo (y j.castSucc) (y j.succ), HasDerivAt w (g t) t)
    (hg : ∀ j : Fin N, MemLp g 2 (volume.restrict (Ioo (y j.castSucc) (y j.succ)))) :
    IsInH1Interval a b w := by
  have hg_all : MemLp g 2 (volume.restrict (Ioo a b)) :=
    (by rw [← hy.isIntervalSubdivision.iUnion_Ioc_castSucc_succ]
        exact memLp_restrict_iUnion_fin fun j ↦ by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg j :
      MemLp g 2 (volume.restrict (Ioc a b))).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  refine isInH1Interval_of_hasDerivAt_off_countable hw (Set.countable_range y) ?_ hg_all
  intro t ⟨htIoo, htRange⟩
  obtain ⟨j, hj, -⟩ := hy.isIntervalSubdivision.existsUnique_mem_Ioc (Ioo_subset_Ioc_self htIoo)
  exact hd j t ⟨hj.1, lt_of_le_of_ne hj.2 fun hEq ↦ htRange ⟨j.succ, hEq.symm⟩⟩

/-- **Piecewise-`C¹` gluing across a strict interval subdivision**: specialization of
`TauCeti.isInH1Interval_of_subdivision` where `g` is `ContinuousOn` each closed cell. -/
theorem isInH1Interval_of_subdivision_continuousOn {N : ℕ} {y : Fin (N + 1) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hw : ContinuousOn w (Icc a b))
    (hd : ∀ j : Fin N, ∀ t ∈ Ioo (y j.castSucc) (y j.succ), HasDerivAt w (g t) t)
    (hg : ∀ j : Fin N, ContinuousOn g (Icc (y j.castSucc) (y j.succ))) :
    IsInH1Interval a b w :=
  isInH1Interval_of_subdivision hy hw hd fun j ↦ memLp_of_continuousOn_Icc (hg j)

/-! ### Homogeneous Dirichlet Sobolev space `H₀¹(a, b; ℂ)` -/

/-- Membership predicate for `H₀¹(a, b; ℂ)`: functions in `H¹(a, b; ℂ)` vanishing at `a` and `b`. -/
def IsInH1ZeroInterval (a b : ℝ) (w : ℝ → ℂ) : Prop :=
  IsInH1Interval a b w ∧ w a = 0 ∧ w b = 0

theorem isInH1ZeroInterval_def (a b : ℝ) (w : ℝ → ℂ) :
    IsInH1ZeroInterval a b w = (IsInH1Interval a b w ∧ w a = 0 ∧ w b = 0) := by rfl

@[simp, grind =] theorem isInH1ZeroInterval_iff :
    IsInH1ZeroInterval a b w ↔ IsInH1Interval a b w ∧ w a = 0 ∧ w b = 0 := by rfl

theorem IsInH1ZeroInterval.isInH1Interval (hw : IsInH1ZeroInterval a b w) :
    IsInH1Interval a b w := hw.1

theorem IsInH1ZeroInterval.left_eq_zero (hw : IsInH1ZeroInterval a b w) : w a = 0 := hw.2.1

theorem IsInH1ZeroInterval.right_eq_zero (hw : IsInH1ZeroInterval a b w) : w b = 0 := hw.2.2

theorem isInH1ZeroInterval_zero (a b : ℝ) : IsInH1ZeroInterval a b 0 :=
  ⟨isInH1Interval_zero a b, rfl, rfl⟩

theorem IsInH1ZeroInterval.add (hu : IsInH1ZeroInterval a b u) (hv : IsInH1ZeroInterval a b v) :
    IsInH1ZeroInterval a b (u + v) :=
  ⟨hu.1.add hv.1, by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩

theorem IsInH1ZeroInterval.neg (hu : IsInH1ZeroInterval a b u) :
    IsInH1ZeroInterval a b (-u) := ⟨hu.1.neg, by simp [hu.2.1], by simp [hu.2.2]⟩

theorem IsInH1ZeroInterval.sub (hu : IsInH1ZeroInterval a b u) (hv : IsInH1ZeroInterval a b v) :
    IsInH1ZeroInterval a b (u - v) :=
  ⟨hu.1.sub hv.1, by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩

theorem IsInH1ZeroInterval.const_smul (hu : IsInH1ZeroInterval a b u) (c : ℂ) :
    IsInH1ZeroInterval a b (c • u) := ⟨hu.1.const_smul c, by simp [hu.2.1], by simp [hu.2.2]⟩

theorem IsInH1ZeroInterval.star (hu : IsInH1ZeroInterval a b u) :
    IsInH1ZeroInterval a b (fun y ↦ Star.star (u y)) :=
  ⟨hu.1.star, by simp [hu.2.1], by simp [hu.2.2]⟩

/-- The complex Sobolev space `H₀¹(a, b; ℂ)` as a complex `Submodule`. -/
def h1ZeroIntervalSubmodule (a b : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {w | IsInH1ZeroInterval a b w}
  zero_mem' := isInH1ZeroInterval_zero a b
  add_mem' := fun hu hv ↦ hu.add hv
  smul_mem' := fun c _ hu ↦ hu.const_smul c

theorem h1ZeroIntervalSubmodule_def (a b : ℝ) :
    (h1ZeroIntervalSubmodule a b : Set (ℝ → ℂ)) = {w | IsInH1ZeroInterval a b w} := by rfl

@[simp, grind =] theorem mem_h1ZeroIntervalSubmodule_iff :
    w ∈ h1ZeroIntervalSubmodule a b ↔ IsInH1ZeroInterval a b w := by rfl

end H1Interval

/-! ### Integration by parts on `H¹(a, b; ℂ) × H¹(a, b; ℂ)` -/

section IntegrationByParts

variable {a b : ℝ} {u v : ℝ → ℂ}

/-- **Sesquilinear integration by parts** on `H¹(a, b; ℂ) × H¹(a, b; ℂ)` for `a ≤ b`:
`(∫ t in a..b, deriv u t * star (v t)) + (∫ t in a..b, u t * star (deriv v t)) =
  u b * star (v b) - u a * star (v a)`. -/
theorem integral_deriv_mul_star_add_mul_deriv_star (hab : a ≤ b)
    (hu : IsInH1Interval a b u) (hv : IsInH1Interval a b v) :
    (∫ t in a..b, deriv u t * star (v t)) + (∫ t in a..b, u t * star (deriv v t)) =
      u b * star (v b) - u a * star (v a) := by
  have hv' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (fun y ↦ star (v y)) (star (deriv v t)) t := by
    filter_upwards [hv.star.ae_hasDerivAt hab] with t ht hmem
    simpa only [deriv_star_complex] using ht hmem
  have hibp := (hu.absolutelyContinuousOnInterval hab)
    |>.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hv.star.absolutelyContinuousOnInterval hab) (hu.ae_hasDerivAt hab) hv'
  linear_combination hibp

/-- Sesquilinear integration by parts solved for `∫ t in a..b, deriv u t * star (v t)`. -/
theorem integral_deriv_mul_star_eq_sub (hab : a ≤ b)
    (hu : IsInH1Interval a b u) (hv : IsInH1Interval a b v) :
    ∫ t in a..b, deriv u t * star (v t) =
      u b * star (v b) - u a * star (v a) - ∫ t in a..b, u t * star (deriv v t) :=
  eq_sub_of_add_eq (integral_deriv_mul_star_add_mul_deriv_star hab hu hv)

/-- Integration by parts with vanishing boundary terms when `v ∈ H₀¹(a, b; ℂ)`. -/
theorem integral_deriv_mul_star_of_h1Zero (hab : a ≤ b)
    (hu : IsInH1Interval a b u) (hv : IsInH1ZeroInterval a b v) :
    ∫ t in a..b, deriv u t * star (v t) = -∫ t in a..b, u t * star (deriv v t) := by
  rw [integral_deriv_mul_star_eq_sub hab hu hv.1, hv.2.1, hv.2.2]; simp

/-- Integration by parts in `TauCeti.l2IntervalPairing` form when `v ∈ H₀¹(a, b; ℂ)`. -/
theorem l2IntervalPairing_deriv_of_h1Zero (hab : a ≤ b)
    (hu : IsInH1Interval a b u) (hv : IsInH1ZeroInterval a b v) :
    l2IntervalPairing a b (deriv u) v = -l2IntervalPairing a b u (deriv v) :=
  integral_deriv_mul_star_of_h1Zero hab hu hv

end IntegrationByParts

/-! ### Localized bump, affine trace tests, and Du Bois–Reymond lemma -/

section DuBoisReymond

/-- Explicit localized `C¹` quartic bump function supported on `[x₁, x₂]`:
`((t - x₁) * (x₂ - t)) ^ 2` for `t ∈ Icc x₁ x₂` and `0` outside. -/
noncomputable def quarticBump (x₁ x₂ t : ℝ) : ℂ :=
  if t ∈ Icc x₁ x₂ then ((((t - x₁) * (x₂ - t)) ^ 2 : ℝ) : ℂ) else 0

theorem quarticBump_def (x₁ x₂ t : ℝ) :
    quarticBump x₁ x₂ t =
      if t ∈ Icc x₁ x₂ then ((((t - x₁) * (x₂ - t)) ^ 2 : ℝ) : ℂ) else 0 := by rfl

@[simp, grind =] theorem quarticBump_apply (x₁ x₂ t : ℝ) :
    quarticBump x₁ x₂ t =
      if t ∈ Icc x₁ x₂ then ((((t - x₁) * (x₂ - t)) ^ 2 : ℝ) : ℂ) else 0 := by rfl

theorem quarticBump_eq_zero_of_notMem {x₁ x₂ t : ℝ} (ht : t ∉ Icc x₁ x₂) :
    quarticBump x₁ x₂ t = 0 := by simp [ht]

theorem quarticBump_left (x₁ x₂ : ℝ) : quarticBump x₁ x₂ x₁ = 0 := by
  by_cases h : x₁ ≤ x₂ <;> simp [h]

theorem quarticBump_right (x₁ x₂ : ℝ) : quarticBump x₁ x₂ x₂ = 0 := by
  by_cases h : x₁ ≤ x₂ <;> simp [h]

/-- `quarticBump x₁ x₂ t` has strictly positive real part for `t ∈ Ioo x₁ x₂`. -/
theorem quarticBump_re_pos {x₁ x₂ t : ℝ} (ht : t ∈ Ioo x₁ x₂) : 0 < (quarticBump x₁ x₂ t).re := by
  rw [quarticBump_apply, ite_eq_left_iff.2 (fun hn ↦ (hn (Ioo_subset_Icc_self ht)).elim),
    Complex.ofReal_re]
  positivity [sub_pos.2 ht.1, sub_pos.2 ht.2]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) t := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma mul_nonpos_of_notMem_Icc {x₁ x₂ t : ℝ} (h : x₁ ≤ x₂) (ht : t ∉ Icc x₁ x₂) :
    (t - x₁) * (x₂ - t) ≤ 0 := by
  rcases lt_or_ge t x₁ with ht1 | ht1
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht1.le) (sub_nonneg.2 (ht1.le.trans h))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht1)
      (sub_nonpos.2 (lt_of_not_ge fun h2 ↦ ht ⟨ht1, h2⟩).le)

private lemma hasDerivAt_posPartSq (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [max_eq_left hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun s hs ↦ by simp [hs.le]
  · rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ((hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
      (fun s (hs : s ≤ 0) ↦ by simp [max_eq_left hs]) (by simp)) ?_
    exact (show HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) 0 (Ici 0) 0 by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Ici 0)).congr
      (fun s (hs : 0 ≤ s) ↦ by simp [max_eq_right hs]) (by simp)
  · rw [max_eq_right hu.le]
    exact (show HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u by simpa using hasDerivAt_pow 2 u)
      |>.congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Ioi_mem_nhds hu) fun s hs ↦ by simp [hs.le]

private lemma quarticBump_eq_posPartSq {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    quarticBump x₁ x₂ = fun t ↦ (((max 0 ((t - x₁) * (x₂ - t))) ^ 2 : ℝ) : ℂ) := by
  ext t; by_cases ht : t ∈ Icc x₁ x₂
  · rw [quarticBump_apply, ite_eq_left_iff.2 (fun hn ↦ (hn ht).elim),
      max_eq_right (mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2))]
  · rw [quarticBump_eq_zero_of_notMem ht, max_eq_left (mul_nonpos_of_notMem_Icc h ht)]; simp

/-- `quarticBump x₁ x₂` is globally continuous on `ℝ` for `x₁ ≤ x₂`. -/
theorem continuous_quarticBump {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) : Continuous (quarticBump x₁ x₂) := by
  rw [quarticBump_eq_posPartSq h]; fun_prop

/-- Global classical derivative of `quarticBump x₁ x₂` for `x₁ ≤ x₂`. -/
theorem hasDerivAt_quarticBump {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) (t : ℝ) :
    HasDerivAt (quarticBump x₁ x₂)
      ((if t ∈ Icc x₁ x₂ then 2 * ((t - x₁) * (x₂ - t)) * (x₁ + x₂ - 2 * t) else 0 : ℝ) : ℂ)
      t := by
  rw [quarticBump_eq_posPartSq h]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - x₁) * (x₂ - s)) (x₁ + x₂ - 2 * t) t := by
    convert ((hasDerivAt_id' t).sub_const x₁).fun_mul ((hasDerivAt_id' t).const_sub x₂) using 1
    ring
  have hc : HasDerivAt (fun s : ℝ ↦ (max 0 ((s - x₁) * (x₂ - s))) ^ 2)
      (2 * max 0 ((t - x₁) * (x₂ - t)) * (x₁ + x₂ - 2 * t)) t := by
    simpa only [Function.comp_def] using (hasDerivAt_posPartSq ((t - x₁) * (x₂ - t))).comp t h1
  refine hasDerivAt_ofReal_comp (hc.congr_deriv ?_)
  by_cases ht : t ∈ Icc x₁ x₂
  · rw [ite_eq_left_iff.2 (fun hn ↦ (hn ht).elim),
      max_eq_right (mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2))]
  · rw [ite_eq_right_iff.2 (fun hm ↦ (ht hm).elim),
      max_eq_left (mul_nonpos_of_notMem_Icc h ht)]; ring

/-- `quarticBump x₁ x₂` is globally `C¹` on `ℝ` whenever `x₁ ≤ x₂`. -/
theorem contDiff_quarticBump {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) : ContDiff ℝ 1 (quarticBump x₁ x₂) := by
  rw [quarticBump_eq_posPartSq h]
  have hpos : ContDiff ℝ 1 (fun s : ℝ ↦ (max 0 s) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_posPartSq u).differentiableAt, ?_⟩
    rw [show deriv (fun s : ℝ ↦ (max 0 s) ^ 2) = fun u ↦ 2 * max 0 u from
      funext fun u ↦ (hasDerivAt_posPartSq u).deriv]; fun_prop
  exact Complex.ofRealCLM.contDiff.comp (hpos.comp (by fun_prop))

/-- Whenever `a ≤ x₁ ≤ x₂ ≤ b`, `quarticBump x₁ x₂` belongs to `H₀¹(a, b; ℂ)`. -/
theorem isInH1ZeroInterval_quarticBump {a b x₁ x₂ : ℝ}
    (ha : a ≤ x₁) (h : x₁ ≤ x₂) (hb : x₂ ≤ b) : IsInH1ZeroInterval a b (quarticBump x₁ x₂) := by
  refine ⟨isInH1Interval_of_contDiff (contDiff_quarticBump h), ?_, ?_⟩
  · rcases ha.eq_or_lt with rfl | halt
    · exact quarticBump_left a x₂
    · exact quarticBump_eq_zero_of_notMem fun hm ↦ not_le_of_gt halt hm.1
  · rcases hb.eq_or_lt with rfl | hblt
    · exact quarticBump_right x₁ x₂
    · exact quarticBump_eq_zero_of_notMem fun hm ↦ not_le_of_gt hblt hm.2

/-- **Du Bois–Reymond / Fundamental Lemma on `H₀¹(a, b; ℂ)`**: if `F : ℝ → ℂ` is continuous on
`Ioo a b` and orthogonal to every `f ∈ H₀¹(a, b; ℂ)` under the sesquilinear pairing, then `F`
vanishes on `Ioo a b`. No integrability of `F` near `a` or `b` is needed. -/
theorem eq_zero_on_Ioo_of_integral_mul_star_h1Zero {a b : ℝ} {F : ℝ → ℂ}
    (hF : ContinuousOn F (Ioo a b))
    (horth : ∀ f, IsInH1ZeroInterval a b f → ∫ t in a..b, F t * star (f t) = 0)
    {y : ℝ} (hy : y ∈ Ioo a b) : F y = 0 := by
  by_contra hne
  have hre_y : (F y * star (F y)).re = ‖F y‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm : 0 < ‖F y‖ ^ 2 := by positivity
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 <|
    (show ContinuousAt (fun t ↦ (F t * star (F y)).re) y from
      Complex.continuous_re.continuousAt.comp
        ((hF.continuousAt (Ioo_mem_nhds hy.1 hy.2)).mul continuousAt_const)).eventually
      (Ioi_mem_nhds (a := (0 : ℝ)) (by linarith))
  set r := min (δ / 2) (min ((y - a) / 2) ((b - y) / 2))
  have hrpos : 0 < r := lt_min (by linarith) (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
  set x₁ := y - r; set x₂ := y + r
  have hr_left : r ≤ (y - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_right : r ≤ (b - y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hax₁ : a < x₁ := by linarith [hy.1]
  have hx₂b : x₂ < b := by linarith [hy.2]
  have hx₁₂ : x₁ < x₂ := by linarith
  have hzero := horth _ ((isInH1ZeroInterval_quarticBump hax₁.le hx₁₂.le hx₂b.le).const_smul (F y))
  let g : ℝ → ℂ := fun t ↦ (F t * star (F y)) * quarticBump x₁ x₂ t
  have hstar_eq : ∀ t, F t * star ((F y • quarticBump x₁ x₂) t) = g t := fun t ↦ by
    simp only [g, Pi.smul_apply, smul_eq_mul, star_mul]
    rw [quarticBump_eq_posPartSq hx₁₂.le, Complex.star_def, Complex.conj_ofReal]; ring
  have hcont_g : ContinuousOn g (Icc a b) := fun t _ ↦ by
    rcases lt_or_ge t x₁ with ht1 | ht1
    · exact (continuousAt_const.congr (Filter.eventually_of_mem (Iio_mem_nhds ht1) fun s hs ↦ by
        simp only [g, quarticBump_eq_zero_of_notMem (fun hm ↦ not_le_of_gt hs hm.1), mul_zero]
        : (fun _ ↦ (0 : ℂ)) =ᶠ[𝓝 t] g)).continuousWithinAt
    · rcases le_or_gt t x₂ with ht2 | ht2
      · exact (((hF.continuousAt (Ioo_mem_nhds (hax₁.trans_le ht1) (ht2.trans_lt hx₂b))).mul
          continuousAt_const).mul (continuous_quarticBump hx₁₂.le).continuousAt).continuousWithinAt
      · exact (continuousAt_const.congr (Filter.eventually_of_mem (Ioi_mem_nhds ht2) fun s hs ↦ by
          simp only [g, quarticBump_eq_zero_of_notMem (fun hm ↦ not_le_of_gt hs hm.2), mul_zero]
          : (fun _ ↦ (0 : ℂ)) =ᶠ[𝓝 t] g)).continuousWithinAt
  have hre_g : ∀ t, (g t).re = (F t * star (F y)).re * (quarticBump x₁ x₂ t).re := fun t ↦ by
    dsimp only [g]; rw [quarticBump_eq_posPartSq hx₁₂.le, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hre_zero : ∫ t in a..b, (g t).re = 0 := by
    have hg0 : ∫ t in a..b, g t = 0 := by simpa only [hstar_eq] using hzero
    have hint_g : IntervalIntegrable g volume a b :=
      (hcont_g.mono (by rw [uIcc_of_le (hy.1.trans hy.2).le])).intervalIntegrable
    simpa only [Function.comp_def, Complex.reCLM_apply, hg0, Complex.zero_re] using
      Complex.reCLM.intervalIntegral_comp_comm hint_g
  have hnonneg : ∀ t ∈ Ioc a b, 0 ≤ (g t).re := fun t _ ↦ by
    rw [hre_g]; by_cases ht : t ∈ Icc x₁ x₂
    · have hdist : dist t y < δ := by
        rw [Real.dist_eq, abs_lt]; have : r ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [ht.1, ht.2]
      rw [quarticBump_eq_posPartSq hx₁₂.le, Complex.ofReal_re]
      exact mul_nonneg (hδ hdist).le (sq_nonneg _)
    · simp only [quarticBump_eq_zero_of_notMem ht, Complex.zero_re, mul_zero, le_refl]
  have hstrict : 0 < ∫ t in a..b, (g t).re :=
    intervalIntegral.integral_pos (hy.1.trans hy.2)
      (Complex.continuous_re.comp_continuousOn hcont_g) hnonneg ⟨y, Ioo_subset_Icc_self hy, by
        rw [hre_g, hre_y]; exact mul_pos hnorm (quarticBump_re_pos ⟨by linarith, by linarith⟩)⟩
  linarith

/-- Affine boundary-trace test function taking value `1` at `a` and `0` at `b` (for `a ≠ b`). -/
noncomputable def leftAffineTest (a b t : ℝ) : ℂ := (((b - t) / (b - a) : ℝ) : ℂ)

theorem leftAffineTest_def (a b t : ℝ) :
    leftAffineTest a b t = (((b - t) / (b - a) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem leftAffineTest_apply (a b t : ℝ) :
    leftAffineTest a b t = (((b - t) / (b - a) : ℝ) : ℂ) := by rfl

theorem leftAffineTest_left {a b : ℝ} (hab : a ≠ b) : leftAffineTest a b a = 1 := by
  simp [div_self (sub_ne_zero.2 hab.symm)]

theorem leftAffineTest_right (a b : ℝ) : leftAffineTest a b b = 0 := by simp

theorem deriv_leftAffineTest (a b t : ℝ) :
    deriv (leftAffineTest a b) t = ((-(b - a)⁻¹ : ℝ) : ℂ) :=
  (hasDerivAt_ofReal_comp (by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).const_sub b).div_const (b - a))).deriv

theorem isInH1Interval_leftAffineTest (a b : ℝ) : IsInH1Interval a b (leftAffineTest a b) :=
  isInH1Interval_of_contDiff
    (Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ 1 fun s : ℝ ↦ (b - s) / (b - a) by fun_prop))

/-- Affine boundary-trace test function taking value `0` at `a` and `1` at `b` (for `a ≠ b`). -/
noncomputable def rightAffineTest (a b t : ℝ) : ℂ := (((t - a) / (b - a) : ℝ) : ℂ)

theorem rightAffineTest_def (a b t : ℝ) :
    rightAffineTest a b t = (((t - a) / (b - a) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem rightAffineTest_apply (a b t : ℝ) :
    rightAffineTest a b t = (((t - a) / (b - a) : ℝ) : ℂ) := by rfl

theorem rightAffineTest_left (a b : ℝ) : rightAffineTest a b a = 0 := by simp

theorem rightAffineTest_right {a b : ℝ} (hab : a ≠ b) : rightAffineTest a b b = 1 := by
  simp [div_self (sub_ne_zero.2 hab.symm)]

theorem deriv_rightAffineTest (a b t : ℝ) :
    deriv (rightAffineTest a b) t = (((b - a)⁻¹ : ℝ) : ℂ) :=
  (hasDerivAt_ofReal_comp (by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).sub_const a).div_const (b - a))).deriv

theorem isInH1Interval_rightAffineTest (a b : ℝ) : IsInH1Interval a b (rightAffineTest a b) :=
  isInH1Interval_of_contDiff
    (Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ 1 fun s : ℝ ↦ (s - a) / (b - a) by fun_prop))

/-- Partition-of-unity identity for `leftAffineTest` and `rightAffineTest` when `a ≠ b`. -/
theorem leftAffineTest_add_rightAffineTest {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    leftAffineTest a b t + rightAffineTest a b t = 1 := by
  rw [leftAffineTest_apply, rightAffineTest_apply, ← Complex.ofReal_add,
    show (b - t) / (b - a) + (t - a) / (b - a) = 1 by
      rw [← add_div, show b - t + (t - a) = b - a by ring, div_self (sub_ne_zero.2 hab.symm)],
    Complex.ofReal_one]

end DuBoisReymond

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Parabolic arch `(t - a) * (b - t)` valued in `ℂ`: positive witness for `H₀¹(a, b; ℂ)`. -/
def intervalArch (a b t : ℝ) : ℂ := (((t - a) * (b - t) : ℝ) : ℂ)

theorem intervalArch_def (a b t : ℝ) : intervalArch a b t = (((t - a) * (b - t) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem intervalArch_apply (a b t : ℝ) :
    intervalArch a b t = (((t - a) * (b - t) : ℝ) : ℂ) := by rfl

/-- `TauCeti.intervalArch` belongs to `H₀¹(a, b; ℂ)`. -/
theorem isInH1ZeroInterval_intervalArch (a b : ℝ) : IsInH1ZeroInterval a b (intervalArch a b) :=
  ⟨isInH1Interval_of_contDiff (Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ 1 fun t : ℝ ↦ (t - a) * (b - t) by fun_prop)), by simp, by simp⟩

/-- When `a < b`, `intervalArch a b` has strictly positive `L²` norm squared. -/
theorem l2IntervalPairing_intervalArch_self_re_pos {a b : ℝ} (hab : a < b) :
    0 < (l2IntervalPairing a b (intervalArch a b) (intervalArch a b)).re := by
  rw [l2IntervalPairing_self, Complex.ofReal_re]
  refine intervalIntegral.integral_pos hab (Continuous.continuousOn (by
    simp only [intervalArch_apply]; fun_prop)) (fun _ _ ↦ sq_nonneg _)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [intervalArch_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  positivity [show 0 < (a + b) / 2 - a by linarith, show 0 < b - (a + b) / 2 by linarith]

/-- When `a < b`, `intervalArch a b` is nonzero in `L²(a, b; ℂ)`. -/
theorem l2IntervalPairing_intervalArch_ne_zero {a b : ℝ} (hab : a < b) :
    l2IntervalPairing a b (intervalArch a b) (intervalArch a b) ≠ 0 := fun h ↦
  lt_irrefl (0 : ℝ)
    (by simpa only [h, Complex.zero_re] using l2IntervalPairing_intervalArch_self_re_pos hab)

/-- The constant function `1` belongs to `H¹(a, b; ℂ)`. -/
theorem isInH1Interval_one (a b : ℝ) : IsInH1Interval a b (fun _ ↦ (1 : ℂ)) :=
  isInH1Interval_const a b 1

/-- The constant function `1` does not belong to `H₀¹(a, b; ℂ)`, witnessing `H₀¹ ⊊ H¹`. -/
theorem not_isInH1ZeroInterval_one (a b : ℝ) : ¬ IsInH1ZeroInterval a b (fun _ ↦ (1 : ℂ)) :=
  fun h ↦ one_ne_zero h.2.1

/-- Zero-mean Haar-like step function `1` on `(-∞, (a + b) / 2]` and `-1` on `((a + b) / 2, ∞)`:
witnesses `L₀²(a, b; ℂ) \ H¹(a, b; ℂ)`. -/
noncomputable def intervalZeroMeanStep (a b t : ℝ) : ℂ := if t ≤ (a + b) / 2 then 1 else -1

theorem intervalZeroMeanStep_def (a b t : ℝ) :
    intervalZeroMeanStep a b t = if t ≤ (a + b) / 2 then 1 else -1 := by rfl

@[simp, grind =] theorem intervalZeroMeanStep_apply (a b t : ℝ) :
    intervalZeroMeanStep a b t = if t ≤ (a + b) / 2 then 1 else -1 := by rfl

/-- For `a ≤ b`, `TauCeti.intervalZeroMeanStep` belongs to `L₀²(a, b; ℂ)`. -/
theorem isInZeroMeanL2Interval_step {a b : ℝ} (hab : a ≤ b) :
    IsInZeroMeanL2Interval a b (intervalZeroMeanStep a b) := by
  set m := (a + b) / 2 with hm
  have hl2 : IsInL2Interval a b (intervalZeroMeanStep a b) := by
    rw [isInL2Interval_iff_integrableOn_norm_sq]
    have hnorm : (fun t ↦ ‖intervalZeroMeanStep a b t‖ ^ 2) = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
      by_cases ht : t ≤ (a + b) / 2 <;> simp [ht]
    have hm : Measurable (intervalZeroMeanStep a b) :=
      .ite measurableSet_Iic measurable_const measurable_const
    exact ⟨hm.aestronglyMeasurable, by rw [hnorm]; exact integrableOn_const measure_Ioo_lt_top.ne⟩
  refine ⟨hl2, ?_⟩
  have ham : a ≤ m := by linarith
  have hmb : m ≤ b := by linarith
  have hint : IntegrableOn (intervalZeroMeanStep a b) (Ioc a b) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact hl2.integrableOn
  have hdisj : Disjoint (Ioc a m) (Ioc m b) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  rw [intervalIntegral.integral_of_le hab, ← Ioc_union_Ioc_eq_Ioc ham hmb,
    setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right hmb)) (hint.mono_set (Ioc_subset_Ioc_left ham))]
  have h1 : EqOn (intervalZeroMeanStep a b) (fun _ ↦ (1 : ℂ)) (Ioc a m) := fun t ht ↦ by
    rw [intervalZeroMeanStep_apply, ← hm]; simp [ht.2]
  have h2 : EqOn (intervalZeroMeanStep a b) (fun _ ↦ (-1 : ℂ)) (Ioc m b) := fun t ht ↦ by
    rw [intervalZeroMeanStep_apply, ← hm]; simp [not_le_of_gt ht.1]
  rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioc h2,
    setIntegral_const, setIntegral_const, Real.volume_real_Ioc_of_le ham,
    Real.volume_real_Ioc_of_le hmb, show b - m = m - a by linarith]
  simp [Complex.real_smul]

/-- For `a < b`, `TauCeti.intervalZeroMeanStep` does not belong to `H¹(a, b; ℂ)` because it has a
jump discontinuity at `(a + b) / 2`. -/
theorem not_isInH1Interval_step {a b : ℝ} (hab : a < b) :
    ¬ IsInH1Interval a b (intervalZeroMeanStep a b) := fun hw ↦ by
  set m := (a + b) / 2 with hm
  have hcont := (hw.1.mono Ioo_subset_Icc_self).continuousAt
    (Ioo_mem_nhds (by linarith) (by linarith))
  have hval : intervalZeroMeanStep a b m = 1 := by simp [hm]
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1
    (by simpa only [hval, Metric.mem_ball] using
      hcont.eventually (Metric.ball_mem_nhds (intervalZeroMeanStep a b m) zero_lt_one))
  have hstep := hδ (show dist (m + δ / 2) m < δ by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδpos)]; linarith)
  rw [intervalZeroMeanStep_apply, ite_eq_right_iff.2 (fun h ↦ by linarith)] at hstep
  have h2 : dist (-1 : ℂ) (1 : ℂ) = 2 := by rw [dist_eq_norm]; norm_num
  linarith

/-- Reciprocal singularity `t ↦ (t - a)⁻¹` witnessing functions outside `L²(a, b; ℂ)`. -/
noncomputable def leftInvWitness (a t : ℝ) : ℂ := (((t - a)⁻¹ : ℝ) : ℂ)

theorem leftInvWitness_def (a t : ℝ) : leftInvWitness a t = (((t - a)⁻¹ : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem leftInvWitness_apply (a t : ℝ) :
    leftInvWitness a t = (((t - a)⁻¹ : ℝ) : ℂ) := by rfl

/-- For `a < b`, `TauCeti.leftInvWitness a` does not belong to `L²(a, b; ℂ)`. -/
theorem not_isInL2Interval_leftInvWitness {a b : ℝ} (hab : a < b) :
    ¬ IsInL2Interval a b (leftInvWitness a) := fun hl2 ↦ by
  have hint : IntegrableOn (fun t ↦ ‖leftInvWitness a t‖ ^ 2) (Ioc a b) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (isInL2Interval_iff_integrableOn_norm_sq.1 hl2).2
  set M := ∫ t in Ioc a b, ‖leftInvWitness a t‖ ^ 2
  set K := max M 0 + (b - a)⁻¹ + 1
  have hba : 0 < b - a := sub_pos.2 hab
  have hK : 0 < K := by positivity
  set ε := min ((b - a) / 2) K⁻¹
  have hε : 0 < ε := lt_min (half_pos hba) (inv_pos.2 hK)
  have hε_lt : a + ε < b := by have : ε ≤ (b - a) / 2 := min_le_left _ _; linarith
  have hderiv : ∀ t ∈ uIcc (a + ε) b,
      HasDerivAt (fun s : ℝ ↦ -(s - a)⁻¹) (‖leftInvWitness a t‖ ^ 2) t := fun t ht ↦ by
    rw [uIcc_of_le hε_lt.le] at ht
    convert (((hasDerivAt_id' t).sub_const a).inv (by linarith [ht.1] : t - a ≠ 0)).neg using 1
    rw [leftInvWitness_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      neg_div, neg_neg, one_div]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε_lt.le).2
      (hint.mono_set (Ioc_subset_Ioc_left (by linarith))))
  have hbound : ∫ t in (a + ε)..b, ‖leftInvWitness a t‖ ^ 2 ≤ M := by
    rw [intervalIntegral.integral_of_le hε_lt.le]
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ ht ↦ Ioc_subset_Ioc_left (by linarith) ht)
  rw [show -(b - a)⁻¹ - -(a + ε - a)⁻¹ = ε⁻¹ - (b - a)⁻¹ by ring] at hftc
  have : K ≤ ε⁻¹ := (le_inv_comm₀ hK hε).2 (min_le_right _ _)
  linarith [le_max_left M 0]

end Witnesses

end TauCeti
