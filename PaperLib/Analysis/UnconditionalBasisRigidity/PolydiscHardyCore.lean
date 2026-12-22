module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Fourier.Decay

/-!
# Polydisc Hardy Core: Poisson Majorants, Outer Functions, Completeness, and Taylor Functionals

This module provides the complex-analytic core for the polydisc Hardy spaces `PolydiscHardy p d`
($0 < p < \infty$, $d \in \mathbb{N}$):

1. **Poisson kernel on `AddCircle (1 : ℝ)`**: positivity, normalization, explicit Fourier series,
   and Poisson representation of holomorphic maps on discs.
2. **Smooth outer functions on the unit disc**: for any positive `C^2` function `u` on the unit
   circle, construction of the outer function `outerFun u α` holomorphic on `Metric.ball 0 1`,
   continuous on `Metric.closedBall 0 1`, with boundary modulus `u ^ α` and the `L²` defect bound
   `∫ ‖1 - outerFun u 1‖^2 ≤ 2 ∫ (-log u)` when `u ≤ 1`.
3. **Hilbert-space-valued subharmonic Poisson majorant**: for every `q > 0` and every holomorphic
   map `F` from a neighborhood of the closed unit disc into a complex Hilbert space `H`,
   `‖F (r * e^{2πiφ})‖ ^ q ≤ ∫ P_r(φ - ψ) ‖F (e^{2πiψ})‖ ^ q dψ`, and 1D radial mean monotonicity.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace PolydiscHardyCore

/-! ### Section 1: Unit Circle Measure and Poisson Kernel -/

section PoissonKernel

/-- Normalized Haar probability measure on `AddCircle (1 : ℝ)`. -/
noncomputable def unitCircleMeasure : Measure (AddCircle (1 : ℝ)) :=
  @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩

theorem unitCircleMeasure_def :
    unitCircleMeasure = @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := by rfl

instance instIsProbabilityMeasureUnitCircleMeasure : IsProbabilityMeasure unitCircleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  dsimp [unitCircleMeasure]; infer_instance

/-- The unit-circle character `θ ↦ e^{2πi θ}` on `AddCircle (1 : ℝ)`. -/
noncomputable def circleChar (θ : AddCircle (1 : ℝ)) : ℂ :=
  AddCircle.fourier (T := 1) (1 : ℤ) θ

theorem circleChar_def (θ : AddCircle (1 : ℝ)) :
    circleChar θ = AddCircle.fourier (T := 1) (1 : ℤ) θ := by rfl

@[simp]
theorem circleChar_zero : circleChar (0 : AddCircle (1 : ℝ)) = 1 := by
  simp [circleChar]

@[simp]
theorem norm_circleChar (θ : AddCircle (1 : ℝ)) : ‖circleChar θ‖ = 1 := by
  simp [circleChar, AddCircle.fourier_apply, Circle.norm_coe]

theorem circleChar_ne_zero (θ : AddCircle (1 : ℝ)) : circleChar θ ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

theorem circleChar_coe_real (x : ℝ) :
    circleChar (x : AddCircle (1 : ℝ)) = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
  rw [circleChar, AddCircle.fourier_coe_apply]
  congr 1; simp

theorem circleChar_add (θ φ : AddCircle (1 : ℝ)) :
    circleChar (θ + φ) = circleChar θ * circleChar φ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    induction φ using QuotientAddGroup.induction_on with
    | H y =>
      change circleChar ((x + y : ℝ) : AddCircle (1 : ℝ)) = _
      rw [circleChar_coe_real, circleChar_coe_real, circleChar_coe_real, ← Complex.exp_add]
      congr 1; push_cast; ring

theorem circleChar_neg (θ : AddCircle (1 : ℝ)) :
    circleChar (-θ) = star (circleChar θ) := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    change circleChar ((-x : ℝ) : AddCircle (1 : ℝ)) = _
    rw [circleChar_coe_real, circleChar_coe_real, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]

theorem circleChar_inv (θ : AddCircle (1 : ℝ)) :
    (circleChar θ)⁻¹ = star (circleChar θ) := by
  have hmul := Complex.mul_conj (circleChar θ)
  have hns : Complex.normSq (circleChar θ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_circleChar, one_pow]
  rw [hns, Complex.ofReal_one] at hmul
  exact inv_eq_of_mul_eq_one_right (by simpa [RCLike.star_def] using hmul)

theorem circleChar_pow (n : ℕ) (θ : AddCircle (1 : ℝ)) :
    circleChar θ ^ n = AddCircle.fourier (T := 1) (n : ℤ) θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [circleChar_coe_real, AddCircle.fourier_coe_apply, ← Complex.exp_natCast_mul]
    congr 1; simp; ring

theorem circleChar_zpow (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    circleChar θ ^ n = AddCircle.fourier (T := 1) n θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [circleChar_coe_real, AddCircle.fourier_coe_apply, ← Complex.exp_intCast_mul]
    congr 1; simp; ring

theorem continuous_circleChar : Continuous circleChar :=
  (AddCircle.fourier (T := 1) (1 : ℤ)).continuous

private lemma continuous_of_continuous_comp_coe {α : Type*} [TopologicalSpace α]
    {f : AddCircle (1 : ℝ) → α} (hf : Continuous fun x : ℝ ↦ f (x : AddCircle (1 : ℝ))) :
    Continuous f :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hf

private def intEquivNatSumNat : ℕ ⊕ ℕ ≃ ℤ where
  toFun s := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ Int.negSucc n) s
  invFun z := match z with
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  left_inv s := by cases s <;> rfl
  right_inv z := by cases z <;> rfl

private lemma hasSum_int_of_nat_neg {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : ℤ → E} {a b : E}
    (h1 : HasSum (fun n : ℕ ↦ f (n : ℤ)) a)
    (h2 : HasSum (fun n : ℕ ↦ f (Int.negSucc n)) b) :
    HasSum f (a + b) := by
  rw [← intEquivNatSumNat.hasSum_iff]
  exact HasSum.sum (f := f ∘ intEquivNatSumNat) h1 h2

private lemma summable_int_of_nat_neg {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : ℤ → E}
    (h1 : Summable (fun n : ℕ ↦ f (n : ℤ)))
    (h2 : Summable (fun n : ℕ ↦ f (Int.negSucc n))) :
    Summable f :=
  (hasSum_int_of_nat_neg h1.hasSum h2.hasSum).summable

private lemma summable_int_nat_and_neg {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf : Summable f) :
    Summable (fun n : ℕ ↦ f (n : ℤ)) ∧ Summable (fun n : ℕ ↦ f (Int.negSucc n)) := by
  refine ⟨?_, ?_⟩
  · exact hf.comp_injective Int.ofNat_injective
  · exact hf.comp_injective (fun _ _ h ↦ Int.negSucc.inj h)

/-- The Poisson kernel `P_r(θ) = (1 - r^2) / ‖1 - r e^{2πiθ}‖^2` on `AddCircle (1 : ℝ)`. -/
noncomputable def poissonKernel (r : ℝ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  (1 - r ^ 2) / ‖(1 : ℂ) - (r : ℂ) * circleChar θ‖ ^ 2

theorem poissonKernel_def (r : ℝ) (θ : AddCircle (1 : ℝ)) :
    poissonKernel r θ = (1 - r ^ 2) / ‖(1 : ℂ) - (r : ℂ) * circleChar θ‖ ^ 2 := rfl

private lemma norm_one_sub_mul_circleChar_ge {r : ℝ} (hr0 : 0 ≤ r) (θ : AddCircle (1 : ℝ)) :
    1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * circleChar θ‖ := by
  have h1 : ‖(r : ℂ) * circleChar θ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleChar, mul_one]
  have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * circleChar θ)
  rw [norm_one, h1] at htri
  exact htri

private lemma norm_one_sub_mul_circleChar_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) :
    0 < ‖(1 : ℂ) - (r : ℂ) * circleChar θ‖ :=
  lt_of_lt_of_le (sub_pos.mpr hr1) (norm_one_sub_mul_circleChar_ge hr0 θ)

private lemma one_sub_mul_circleChar_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) :
    (1 : ℂ) - (r : ℂ) * circleChar θ ≠ 0 :=
  norm_ne_zero_iff.mp (norm_one_sub_mul_circleChar_pos hr0 hr1 θ).ne'

theorem poissonKernel_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    0 < poissonKernel r θ := by
  rw [poissonKernel_def]
  have hnum : 0 < 1 - r ^ 2 := by nlinarith
  have hden : 0 < ‖(1 : ℂ) - (r : ℂ) * circleChar θ‖ ^ 2 :=
    sq_pos_of_pos (norm_one_sub_mul_circleChar_pos hr0 hr1 θ)
  exact div_pos hnum hden

theorem poissonKernel_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    0 ≤ poissonKernel r θ :=
  (poissonKernel_pos hr0 hr1 θ).le

theorem poissonKernel_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    poissonKernel r θ ≤ (1 + r) / (1 - r) := by
  rw [poissonKernel_def]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hge := norm_one_sub_mul_circleChar_ge hr0 θ
  have hsq : (1 - r) ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * circleChar θ‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * circleChar θ)]) hge
  have hnum : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
  calc
    (1 - r ^ 2) / ‖(1 : ℂ) - (r : ℂ) * circleChar θ‖ ^ 2
        ≤ (1 - r ^ 2) / (1 - r) ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos h1r) hsq
    _ = (1 + r) / (1 - r) := by rw [hnum, sq]; field_simp [h1r.ne']

theorem poissonKernel_neg (r : ℝ) (θ : AddCircle (1 : ℝ)) :
    poissonKernel r (-θ) = poissonKernel r θ := by
  simp only [poissonKernel_def, circleChar_neg]
  have hconj : (1 : ℂ) - (r : ℂ) * star (circleChar θ) =
      star ((1 : ℂ) - (r : ℂ) * circleChar θ) := by
    simp [star_sub, star_mul, mul_comm]
  rw [hconj, norm_star]

theorem continuous_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (poissonKernel r) := by
  unfold poissonKernel
  refine continuous_const.div ?_ fun θ ↦
    (sq_pos_of_pos (norm_one_sub_mul_circleChar_pos hr0 hr1 θ)).ne'
  exact ((continuous_const.sub (continuous_const.mul continuous_circleChar)).norm).pow 2

/-- Shift comparison for the Poisson kernel:
`P_r(φ - ψ) ≤ (1 + ‖e^{2πiφ} - e^{2πiθ}‖ / (1 - r))^2 * P_r(θ - ψ)`. -/
theorem poissonKernel_shift_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ φ ψ : AddCircle (1 : ℝ)) :
    poissonKernel r (φ - ψ) ≤
      (1 + ‖circleChar φ - circleChar θ‖ / (1 - r)) ^ 2 * poissonKernel r (θ - ψ) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden_φ : 0 < ‖(1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)‖ :=
    norm_one_sub_mul_circleChar_pos hr0 hr1 (φ - ψ)
  have hden_θ : 0 < ‖(1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)‖ :=
    norm_one_sub_mul_circleChar_pos hr0 hr1 (θ - ψ)
  have hge_φ : 1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)‖ :=
    norm_one_sub_mul_circleChar_ge hr0 (φ - ψ)
  have hdiff_norm :
      ‖((1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)) - ((1 : ℂ) - (r : ℂ) * circleChar (φ - ψ))‖ =
        r * ‖circleChar φ - circleChar θ‖ := by
    have hrew : ((1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)) -
        ((1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)) =
        (r : ℂ) * (circleChar φ - circleChar θ) * circleChar (-ψ) := by
      rw [sub_eq_add_neg θ ψ, sub_eq_add_neg φ ψ, circleChar_add, circleChar_add]; ring
    rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      norm_circleChar, mul_one]
  have hratio : ‖(1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)‖ ≤
      (1 + ‖circleChar φ - circleChar θ‖ / (1 - r)) *
        ‖(1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)‖ := by
    have htri : ‖(1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)‖ ≤
        ‖(1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)‖ + r * ‖circleChar φ - circleChar θ‖ := by
      rw [← hdiff_norm]
      simpa [add_sub_cancel] using norm_add_le ((1 : ℂ) - (r : ℂ) * circleChar (φ - ψ))
        (((1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)) - ((1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)))
    have hterm : r * ‖circleChar φ - circleChar θ‖ ≤
        (‖circleChar φ - circleChar θ‖ / (1 - r)) *
          ‖(1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)‖ := by
      have h1 : r * ‖circleChar φ - circleChar θ‖ ≤ 1 * ‖circleChar φ - circleChar θ‖ :=
        mul_le_mul_of_nonneg_right hr1.le (norm_nonneg _)
      have h2 : 1 * ‖circleChar φ - circleChar θ‖ ≤
          (‖circleChar φ - circleChar θ‖ / (1 - r)) *
            ‖(1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)‖ := by
        rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ h1r]
        exact mul_le_mul_of_nonneg_left hge_φ (norm_nonneg _)
      exact h1.trans h2
    linarith
  have hsq : ‖(1 : ℂ) - (r : ℂ) * circleChar (θ - ψ)‖ ^ 2 ≤
      (1 + ‖circleChar φ - circleChar θ‖ / (1 - r)) ^ 2 *
        ‖(1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hratio 2
  rw [poissonKernel_def, poissonKernel_def, mul_div_assoc',
    div_le_div_iff₀ (sq_pos_of_pos hden_φ) (sq_pos_of_pos hden_θ)]
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hnum]

/-- Complex Cauchy–Poisson identity:
`P_r(θ) = 1 + w / (1 - w) + star w / (1 - star w)` for `w = r e^{2πiθ}`. -/
theorem ofReal_poissonKernel_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    (poissonKernel r θ : ℂ) =
      1 + ((r : ℂ) * circleChar θ) / (1 - (r : ℂ) * circleChar θ) +
        ((r : ℂ) * circleChar (-θ)) / (1 - (r : ℂ) * circleChar (-θ)) := by
  set w : ℂ := (r : ℂ) * circleChar θ
  have hw_conj : (r : ℂ) * circleChar (-θ) = star w := by
    simp [w, circleChar_neg, star_mul, mul_comm]
  have h1w : 1 - w ≠ 0 := one_sub_mul_circleChar_ne_zero hr0 hr1 θ
  have h1ws : 1 - star w ≠ 0 := by
    have : 1 - star w = star (1 - w) := by simp
    rw [this]; exact star_ne_zero.mpr h1w
  have hmul : (1 - w) * (1 - star w) = ((‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm := Complex.mul_conj (1 - w)
    have hnsq : (Complex.normSq (1 - w) : ℂ) = ((‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_norm_sq]
    simpa [RCLike.star_def, hnsq] using hnorm
  have hwws : w * star w = ((r ^ 2 : ℝ) : ℂ) := by
    have hnorm := Complex.mul_conj w
    have hnw : ‖w‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleChar, mul_one]
    have hnsq : (Complex.normSq w : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_norm_sq, hnw]
    simpa [RCLike.star_def, hnsq] using hnorm
  rw [poissonKernel_def, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, hw_conj]
  change (1 - (r : ℂ) ^ 2) / ((‖1 - w‖ ^ 2 : ℝ) : ℂ) =
    1 + w / (1 - w) + star w / (1 - star w)
  have hr2 : (r : ℂ) ^ 2 = w * star w := by rw [hwws]; push_cast; rfl
  rw [← hmul, hr2]
  field_simp [h1w, h1ws]
  ring

/-- The Fourier series of the Poisson kernel:
`P_r(θ) = ∑_{n : ℤ} r^{|n|} e^{2πinθ}` for `0 ≤ r < 1`. -/
theorem hasSum_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    HasSum (fun n : ℤ ↦ ((r ^ n.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) n θ)
      (poissonKernel r θ : ℂ) := by
  set w : ℂ := (r : ℂ) * circleChar θ
  have hwnorm : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleChar, mul_one]
    exact hr1
  have hpos : HasSum (fun k : ℕ ↦ w * w ^ k) (w / (1 - w)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hwnorm).mul_left w
  set ws : ℂ := (r : ℂ) * circleChar (-θ)
  have hwsnorm : ‖ws‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleChar, mul_one]
    exact hr1
  have hneg : HasSum (fun k : ℕ ↦ ws * ws ^ k) (ws / (1 - ws)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hwsnorm).mul_left ws
  have hterm_pos : ∀ k : ℕ, ((r ^ (k + 1) : ℝ) : ℂ) * AddCircle.fourier (T :=
      1) ((k + 1 : ℕ) : ℤ) θ =
      w * w ^ k := fun k ↦ by
    rw [← pow_succ', ← circleChar_pow (k + 1), mul_pow]
    push_cast; rfl
  have hterm_neg : ∀ k : ℕ, ((r ^ (k + 1) : ℝ) : ℂ) * AddCircle.fourier (T := 1) (Int.negSucc k) θ =
      ws * ws ^ k := fun k ↦ by
    have hneg_pow : AddCircle.fourier (T := 1) (Int.negSucc k) θ = circleChar (-θ) ^ (k + 1) := by
      rw [← circleChar_zpow, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast,
        ← inv_pow, circleChar_inv, ← circleChar_neg]
    rw [hneg_pow, ← pow_succ', mul_pow]
    push_cast; rfl
  have hsum_pos : HasSum
      (fun k : ℕ ↦ ((r ^ (k + 1) : ℝ) : ℂ) * AddCircle.fourier (T := 1) ((k + 1 : ℕ) : ℤ) θ)
      (w / (1 - w)) := by
    simpa only [hterm_pos] using hpos
  have hsum_neg : HasSum
      (fun k : ℕ ↦ ((r ^ (k + 1) : ℝ) : ℂ) * AddCircle.fourier (T := 1) (Int.negSucc k) θ)
      (ws / (1 - ws)) := by
    simpa only [hterm_neg] using hneg
  rw [ofReal_poissonKernel_eq hr0 hr1 θ]
  refine hasSum_int_of_nat_neg ?_ ?_
  · rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, Int.natAbs_zero, pow_zero, Complex.ofReal_one,
      AddCircle.fourier_zero, mul_one, add_sub_cancel_left]
    simpa only [Int.natAbs_natCast] using hsum_pos
  · simpa only [Int.natAbs_negSucc] using hsum_neg

theorem summable_rpow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℤ ↦ r ^ n.natAbs) := by
  have hnat : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
  exact summable_int_of_nat_neg (by simpa using hnat)
    (by simpa [Int.natAbs_negSucc] using (summable_nat_add_iff 1).mpr hnat)

private lemma integral_fourier_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ ψ : AddCircle (1 : ℝ), AddCircle.fourier (T := 1) n ψ ∂unitCircleMeasure = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-n)
  simp only [AddCircle.fourierCoeff, Pi.single_apply, neg_eq_zero, hn, ↓reduceIte, neg_neg,
    smul_eq_mul, mul_one] at hfc
  exact hfc

/-- Integration of the Poisson kernel against a Fourier character multiplies by `r ^ |n|`. -/
theorem integral_poissonKernel_mul_fourier {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℤ) (φ : AddCircle (1 : ℝ)) :
    ∫ ψ, (poissonKernel r (φ - ψ) : ℂ) * AddCircle.fourier (T := 1) n ψ ∂unitCircleMeasure =
      ((r ^ n.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) n φ := by
  have hsum : ∀ ψ : AddCircle (1 : ℝ),
      HasSum (fun m : ℤ ↦ ((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (φ - ψ) *
        AddCircle.fourier (T := 1) n ψ)
        ((poissonKernel r (φ - ψ) : ℂ) * AddCircle.fourier (T := 1) n ψ) := fun ψ ↦
    (hasSum_poissonKernel hr0 hr1 (φ - ψ)).mul_right (AddCircle.fourier (T := 1) n ψ)
  have hint_sum : HasSum
      (fun m : ℤ ↦ ∫ ψ, ((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (φ - ψ) *
        AddCircle.fourier (T := 1) n ψ ∂unitCircleMeasure)
      (∫ ψ, (poissonKernel r (φ - ψ) : ℂ) * AddCircle.fourier (T := 1) n ψ ∂unitCircleMeasure) := by
    refine hasSum_integral_of_dominated_convergence (fun (m : ℤ) _ ↦ r ^ m.natAbs)
      (fun m ↦ Continuous.aestronglyMeasurable
        ((continuous_const.mul ((AddCircle.fourier (T := 1) m).continuous.comp
          (continuous_const.sub continuous_id))).mul (AddCircle.fourier (T := 1) n).continuous))
      (fun m ↦ Eventually.of_forall fun ψ ↦ ?_)
      (Eventually.of_forall fun _ ↦ summable_rpow_natAbs hr0 hr1)
      (integrable_const _)
      (Eventually.of_forall hsum)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _),
      AddCircle.fourier_apply, Circle.norm_coe, mul_one, le_rfl]
  have hterm : ∀ m : ℤ,
      ∫ ψ, ((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (φ - ψ) *
        AddCircle.fourier (T := 1) n ψ ∂unitCircleMeasure =
      if m = n then ((r ^ n.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) n φ else 0 := fun m ↦ by
    have hsplit : ∀ ψ : AddCircle (1 : ℝ),
        ((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T :=
            1) m (φ - ψ) * AddCircle.fourier (T := 1) n ψ =
        (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m φ) * AddCircle.fourier (T :=
            1) (n - m) ψ := by
      intro ψ
      rw [← circleChar_zpow m (φ - ψ), ← circleChar_zpow n ψ, ← circleChar_zpow m φ,
        ← circleChar_zpow (n - m) ψ, sub_eq_add_neg, circleChar_add, mul_zpow,
        zpow_sub₀ (circleChar_ne_zero ψ), circleChar_neg, ← circleChar_inv, inv_zpow,
        div_eq_mul_inv]
      ring
    simp_rw [hsplit, integral_const_mul]
    by_cases hmn : m = n
    · subst hmn
      simp
    · have hne : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
      simp only [hmn, ↓reduceIte, integral_fourier_eq_zero hne, mul_zero]
  have hsingle : HasSum
      (fun m : ℤ ↦ if m = n then ((r ^ n.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) n φ else 0)
      (((r ^ n.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) n φ) := hasSum_ite_eq n _
  simp_rw [hterm] at hint_sum
  exact hint_sum.unique hsingle

/-- The Poisson kernel integrates to `1` over `AddCircle (1 : ℝ)`. -/
theorem integral_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ, poissonKernel r θ ∂unitCircleMeasure = 1 := by
  have hc := integral_poissonKernel_mul_fourier hr0 hr1 0 0
  simp only [AddCircle.fourier_zero, mul_one, zero_sub, poissonKernel_neg, Int.natAbs_zero,
      pow_zero,
    Complex.ofReal_one] at hc
  exact Complex.ofReal_injective (integral_ofReal.symm.trans hc)

/-- Shifted integral of the Poisson kernel equals `1`. -/
theorem integral_poissonKernel_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    ∫ ψ, poissonKernel r (φ - ψ) ∂unitCircleMeasure = 1 := by
  have hc := integral_poissonKernel_mul_fourier hr0 hr1 0 φ
  simp only [AddCircle.fourier_zero, mul_one, Int.natAbs_zero, pow_zero, Complex.ofReal_one] at hc
  exact Complex.ofReal_injective (integral_ofReal.symm.trans hc)

/-- Poisson integral representation for an absolutely convergent analytic power series valued in
any complex Banach space `E`. -/
theorem poissonIntegral_of_hasSum_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {a : ℕ → E} (ha : Summable fun n ↦ ‖a n‖)
    (hF : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • a n) (F z))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    ∫ ψ, poissonKernel r (φ - ψ) • F (circleChar ψ) ∂unitCircleMeasure =
      F ((r : ℂ) * circleChar φ) := by
  have hsum_pt : ∀ ψ : AddCircle (1 : ℝ),
      HasSum (fun n : ℕ ↦ poissonKernel r (φ - ψ) • (circleChar ψ ^ n • a n))
        (poissonKernel r (φ - ψ) • F (circleChar ψ)) := fun ψ ↦ by
    have hmem : circleChar ψ ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    exact (hF (circleChar ψ) hmem).const_smul (poissonKernel r (φ - ψ))
  have hint_sum : HasSum
      (fun n : ℕ ↦ ∫ ψ, poissonKernel r (φ - ψ) • (circleChar ψ ^ n • a n) ∂unitCircleMeasure)
      (∫ ψ, poissonKernel r (φ - ψ) • F (circleChar ψ) ∂unitCircleMeasure) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ ↦ ((1 + r) / (1 - r)) * ‖a n‖)
      (fun n ↦ Continuous.aestronglyMeasurable
        (((continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)).smul
          ((continuous_circleChar.pow n).smul continuous_const)))
      (fun n ↦ Eventually.of_forall fun ψ ↦ ?_)
      (Eventually.of_forall fun _ ↦ ha.mul_left _)
      (integrable_const _)
      (Eventually.of_forall hsum_pt)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg hr0 hr1 _), norm_pow,
      norm_circleChar, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (poissonKernel_le hr0 hr1 _) (norm_nonneg _)
  have hterm : ∀ n : ℕ,
      ∫ ψ, poissonKernel r (φ - ψ) • (circleChar ψ ^ n • a n) ∂unitCircleMeasure =
      ((r : ℂ) * circleChar φ) ^ n • a n := fun n ↦ by
    have hrew : ∀ ψ : AddCircle (1 : ℝ),
        poissonKernel r (φ - ψ) • (circleChar ψ ^ n • a n) =
        ((poissonKernel r (φ - ψ) : ℂ) * AddCircle.fourier (T := 1) (n : ℤ) ψ) • a n := fun ψ ↦ by
      rw [circleChar_pow, ← smul_assoc, Complex.real_smul]
    simp_rw [hrew]
    rw [integral_smul_const, integral_poissonKernel_mul_fourier hr0 hr1 (n : ℤ) φ,
      ← circleChar_pow, Int.natAbs_natCast, mul_pow]
    push_cast; rfl
  simp_rw [hterm] at hint_sum
  have hmem_r : (r : ℂ) * circleChar φ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0, norm_circleChar, mul_one]
    exact hr1.le
  exact hint_sum.unique (hF _ hmem_r)

/-- Poisson integral representation for any holomorphic map `F` on `Metric.ball 0 R` (`1 < R`)
valued in a complex Banach space `E`. -/
theorem poissonIntegral_of_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {R : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    ∫ ψ, poissonKernel r (φ - ψ) • F (circleChar ψ) ∂unitCircleMeasure =
      F ((r : ℂ) * circleChar φ) := by
  set ρ : ℝ := (1 + R) / 2
  have h1ρ : 1 < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := zero_lt_one.trans h1ρ
  let a : ℕ → E := fun n ↦
    Complex.holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ F (z 0)) (fun _ ↦ 0) (fun _ ↦ n)
  have hF1 : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ F (z 0))
      {z : Fin 1 → ℂ | ‖z 0‖ < R} :=
    hF.comp (differentiable_apply 0).differentiableOn fun z hz ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hz
  have hopen1 : IsOpen {z : Fin 1 → ℂ | ‖z 0‖ < R} :=
    isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const
  have hsub1 : (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) ρ) ⊆
      {z : Fin 1 → ℂ | ‖z 0‖ < R} := fun z hz ↦ by
    have h0 := hz 0 trivial
    rw [Metric.mem_closedBall, dist_zero_right] at h0
    exact lt_of_le_of_lt h0 hρR
  have hK : IsCompact (Set.univ.pi fun _ : Fin 1 ↦ Metric.sphere (0 : ℂ) ρ) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere 0 ρ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hF1.continuousOn.mono ((Set.pi_mono fun _ _ ↦ Metric.sphere_subset_closedBall).trans hsub1))
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ M * ρ⁻¹ ^ n := fun n ↦ by
    have hb := Complex.norm_holomorphicTaylorCoeff_le hopen1 hF1 (fun _ ↦ hρ0) hsub1 hM (fun _ ↦ n)
    simpa [a, inv_pow] using hb
  have ha_sum : Summable fun n ↦ ‖a n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_le ?_
    exact (summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le)
      (inv_lt_one_of_one_lt₀ h1ρ)).mul_left M
  have hF_sum : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • a n) (F z) := by
    intro z hz
    have hz1 : (fun _ : Fin 1 ↦ z) ∈ Set.univ.pi (fun _ : Fin 1 ↦ Metric.ball (0 : ℂ) ρ) := by
      intro _ _
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_closedBall_zero_iff.mp hz).trans_lt h1ρ
    have hs := Complex.hasSum_holomorphicTaylorCoeff hopen1 hF1 (fun _ ↦ hρ0) hsub1 hz1
    let e : ℕ ≃ (Fin 1 → ℕ) :=
      { toFun := fun n _ ↦ n
        invFun := fun α ↦ α 0
        left_inv := fun _ ↦ rfl
        right_inv := fun α ↦ funext fun i ↦ by fin_cases i; rfl }
    refine (e.hasSum_iff.mpr hs).congr_fun fun n ↦ ?_
    simp [e, a]
  exact poissonIntegral_of_hasSum_pow ha_sum hF_sum hr0 hr1 φ

end PoissonKernel

/-! ### Section 2: Smooth Outer Functions on the Unit Disc -/

section OuterFunctions

/-- The analytic exponent `g(z) = c_0 + 2 ∑_{n ≥ 1} c_n z^n` built from the Fourier coefficients
of `log u` on `AddCircle (1 : ℝ)`. -/
noncomputable def outerExponent (u : AddCircle (1 : ℝ) → ℝ) (z : ℂ) : ℂ :=
  AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ (Real.log (u θ) : ℂ)) 0 +
    2 * ∑' n : ℕ,
      AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ (Real.log (u θ) : ℂ)) ((n + 1 : ℕ) : ℤ) *
        z ^ (n + 1)

/-- The smooth outer function `h_α(z) = exp(α * outerExponent u z)`. -/
noncomputable def outerFun (u : AddCircle (1 : ℝ) → ℝ) (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * outerExponent u z)

theorem outerFun_def (u : AddCircle (1 : ℝ) → ℝ) (α : ℝ) (z : ℂ) :
    outerFun u α z = Complex.exp ((α : ℂ) * outerExponent u z) := rfl

theorem outerFun_mul_outerFun (u : AddCircle (1 : ℝ) → ℝ) (α β : ℝ) (z : ℂ) :
    outerFun u α z * outerFun u β z = outerFun u (α + β) z := by
  simp only [outerFun_def, ← Complex.exp_add, Complex.ofReal_add]
  congr 1; ring

@[simp]
theorem outerFun_zero_param (u : AddCircle (1 : ℝ) → ℝ) (z : ℂ) :
    outerFun u 0 z = 1 := by
  simp [outerFun_def]

private lemma summable_norm_fourierCoeff_of_contDiff_two {f : AddCircle (1 : ℝ) → ℂ}
    (hf : ContDiff ℝ 2 (fun x : ℝ ↦ f x)) :
    Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff f n‖) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (T := 1) hf
  have hnat : Summable (fun k : ℕ ↦ ‖AddCircle.fourierCoeff f (k : ℤ)‖) := by
    rw [← summable_nat_add_iff 1]
    have hbound : ∀ k : ℕ,
        ‖AddCircle.fourierCoeff f ((k + 1 : ℕ) : ℤ)‖ ≤ C / ((k + 1 : ℝ) ^ 2) := by
      intro k
      have hk := hC ((k + 1 : ℕ) : ℤ)
      have hpos : (0 : ℝ) < (k + 1 : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hpos, mul_comm]
      have habs : |(((k + 1 : ℕ) : ℤ) : ℝ)| = (k + 1 : ℝ) := by
        rw [abs_of_pos (by positivity)]; push_cast; rfl
      simpa only [habs] using hk
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound ?_
    have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
      have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ (2 : ℕ))) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
    simpa only [mul_one_div] using hp.mul_left C
  have hneg : Summable (fun k : ℕ ↦ ‖AddCircle.fourierCoeff f (Int.negSucc k)‖) := by
    have hbound : ∀ k : ℕ,
        ‖AddCircle.fourierCoeff f (Int.negSucc k)‖ ≤ C / ((k + 1 : ℝ) ^ 2) := by
      intro k
      have hk := hC (Int.negSucc k)
      have hpos : (0 : ℝ) < (k + 1 : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hpos, mul_comm]
      have habs : |((Int.negSucc k : ℤ) : ℝ)| = (k + 1 : ℝ) := by
        rw [Int.negSucc_eq, Int.cast_neg, abs_neg, abs_of_pos (by positivity)]
        push_cast; rfl
      simpa only [habs] using hk
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound ?_
    have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
      have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ (2 : ℕ))) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
    simpa only [mul_one_div] using hp.mul_left C
  exact summable_int_of_nat_neg hnat hneg

private lemma fourierCoeff_ofReal_neg (g : AddCircle (1 : ℝ) → ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ (g θ : ℂ)) (-n) =
      star (AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ (g θ : ℂ)) n) := by
  dsimp only [AddCircle.fourierCoeff]
  rw [Complex.star_def, ← integral_conj]
  congr 1; funext θ
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, neg_neg]
  rw [← circleChar_zpow n θ, ← circleChar_zpow (-n) θ, zpow_neg, ← inv_zpow, circleChar_inv,
    Complex.star_def, ← map_zpow₀, Complex.conj_conj]

private lemma fourierCoeff_ofReal_zero_eq_ofReal (g : AddCircle (1 : ℝ) → ℝ) :
    AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ (g θ : ℂ)) 0 =
      ((∫ θ, g θ ∂unitCircleMeasure : ℝ) : ℂ) := by
  dsimp only [AddCircle.fourierCoeff]
  simp only [neg_zero, AddCircle.fourier_zero, one_smul]
  exact integral_ofReal

private lemma contDiff_ofReal_log {u : AddCircle (1 : ℝ) → ℝ} (hu_pos : ∀ θ, 0 < u θ)
    {k : ℕ} (hu : ContDiff ℝ k (fun x : ℝ ↦ u x)) :
    ContDiff ℝ k (fun x : ℝ ↦ (Real.log (u x) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (hu.log fun x ↦ (hu_pos x).ne')

/-- Boundary real part identity: for a positive `C^2` function `u` on `AddCircle (1 : ℝ)`,
`(outerExponent u (circleChar θ)).re = Real.log (u θ)`. -/
theorem re_outerExponent_circleChar {u : AddCircle (1 : ℝ) → ℝ} (hu_pos : ∀ θ, 0 < u θ)
    (hu : ContDiff ℝ 2 (fun x : ℝ ↦ u x)) (θ : AddCircle (1 : ℝ)) :
    (outerExponent u (circleChar θ)).re = Real.log (u θ) := by
  set f : AddCircle (1 : ℝ) → ℂ := fun ψ ↦ (Real.log (u ψ) : ℂ)
  have hf_cont : Continuous f :=
    continuous_of_continuous_comp_coe (contDiff_ofReal_log hu_pos hu).continuous
  have hsum_norm : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff f n‖) :=
    summable_norm_fourierCoeff_of_contDiff_two (contDiff_ofReal_log hu_pos hu)
  have hsum_fc : Summable (AddCircle.fourierCoeff f) := hsum_norm.of_norm
  have hpt := AddCircle.hasSum_fourier_series_apply_of_summable (T := 1) (f :=
      ⟨f, hf_cont⟩) hsum_fc θ
  have hsum_nat :
      Summable (fun n : ℕ ↦ AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) * circleChar θ ^ (n + 1)) :=
    by
    refine Summable.of_norm ?_
    have h1 := (summable_int_nat_and_neg hsum_norm).1
    have h2 := (summable_nat_add_iff 1).mpr h1
    refine h2.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, norm_circleChar, one_pow, mul_one]
  have hpair : ∀ n : ℕ,
      (2 * (AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) * circleChar θ ^ (n + 1))).re =
        (AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) * AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ) θ
          + AddCircle.fourierCoeff f (Int.negSucc n) * AddCircle.fourier (T :=
              1) (Int.negSucc n) θ).re := by
    intro n
    have h1 : AddCircle.fourierCoeff f (Int.negSucc n) =
        star (AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ)) := by
      rw [Int.negSucc_eq]
      exact fourierCoeff_ofReal_neg (fun ψ ↦ Real.log (u ψ)) ((n + 1 : ℕ) : ℤ)
    have h2 : AddCircle.fourier (T := 1) (Int.negSucc n) θ =
        star (AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ) θ) := by
      rw [← circleChar_zpow (Int.negSucc n) θ, ← circleChar_zpow ((n + 1 : ℕ) : ℤ) θ,
        Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast,
        ← inv_pow, circleChar_inv, star_pow]
    rw [h1, h2, ← star_mul', ← circleChar_pow (n + 1), Complex.add_re, Complex.star_def,
      Complex.conj_re]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    ring
  have hre_pt :
      HasSum (fun n : ℤ ↦ (AddCircle.fourierCoeff f n * AddCircle.fourier (T := 1) n θ).re)
        (Real.log (u θ)) := by
    have := Complex.reCLM.hasSum hpt
    simpa [f, smul_eq_mul] using this
  have hre_pos : HasSum
      (fun n : ℕ ↦ (AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) *
        AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ) θ).re)
      (∑' n : ℕ, (AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) *
        AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ) θ).re) :=
    ((summable_nat_add_iff 1).mpr (summable_int_nat_and_neg hre_pt.summable).1).hasSum
  have hre_neg : HasSum
      (fun n : ℕ ↦ (AddCircle.fourierCoeff f (Int.negSucc n) *
        AddCircle.fourier (T := 1) (Int.negSucc n) θ).re)
      (∑' n : ℕ, (AddCircle.fourierCoeff f (Int.negSucc n) *
        AddCircle.fourier (T := 1) (Int.negSucc n) θ).re) :=
    (summable_int_nat_and_neg hre_pt.summable).2.hasSum
  have htot : (AddCircle.fourierCoeff f 0 * AddCircle.fourier (T := 1) 0 θ).re +
      ∑' n : ℕ, ((AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) *
          AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ) θ).re +
        (AddCircle.fourierCoeff f (Int.negSucc n) *
          AddCircle.fourier (T := 1) (Int.negSucc n) θ).re) =
      Real.log (u θ) := by
    have h2 : HasSum (fun n : ℤ ↦ (AddCircle.fourierCoeff f n * AddCircle.fourier (T := 1) n θ).re)
        (((AddCircle.fourierCoeff f 0 * AddCircle.fourier (T := 1) 0 θ).re +
          ∑' n : ℕ, (AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) *
            AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ) θ).re) +
          ∑' n : ℕ, (AddCircle.fourierCoeff f (Int.negSucc n) *
            AddCircle.fourier (T := 1) (Int.negSucc n) θ).re) := by
      refine hasSum_int_of_nat_neg ?_ hre_neg
      rw [← hasSum_nat_add_iff' 1]
      simpa only [Finset.sum_range_one, Nat.cast_zero, add_sub_cancel_left] using hre_pos
    rw [← h2.unique hre_pt, add_assoc]
    congr 1
    exact hre_pos.summable.tsum_add hre_neg.summable
  rw [outerExponent, Complex.add_re]
  have htsum_re :
      (2 * ∑' n : ℕ, AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) * circleChar θ ^ (n + 1)).re =
      ∑' n : ℕ, (2 * (AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) * circleChar θ ^ (n + 1))).re := by
    rw [← tsum_mul_left]
    exact Complex.reCLM.map_tsum (hsum_nat.mul_left 2)
  rw [htsum_re]
  simp_rw [hpair, Complex.add_re]
  simpa [AddCircle.fourier_zero, mul_one] using htot

/-- Boundary modulus identity: `‖outerFun u α (circleChar θ)‖ = (u θ) ^ α`. -/
theorem norm_outerFun_circleChar {u : AddCircle (1 : ℝ) → ℝ} (hu_pos : ∀ θ, 0 < u θ)
    (hu : ContDiff ℝ 2 (fun x : ℝ ↦ u x)) (α : ℝ) (θ : AddCircle (1 : ℝ)) :
    ‖outerFun u α (circleChar θ)‖ = (u θ) ^ α := by
  rw [outerFun, Complex.norm_exp, Complex.re_ofReal_mul, re_outerExponent_circleChar hu_pos hu θ,
    Real.rpow_def_of_pos (hu_pos θ), mul_comm]

/-- Value of `outerFun u α` at `0`: `outerFun u α 0 = Real.exp (α * ∫ log u)`. -/
theorem outerFun_zero (u : AddCircle (1 : ℝ) → ℝ) (α : ℝ) :
    outerFun u α 0 = ((Real.exp (α * ∫ θ, Real.log (u θ) ∂unitCircleMeasure) : ℝ) : ℂ) := by
  rw [outerFun, outerExponent]
  have h0 : (∑' n : ℕ,
      AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ (Real.log (u θ) : ℂ)) ((n + 1 : ℕ) : ℤ) *
        (0 : ℂ) ^ (n + 1)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  rw [h0, mul_zero, add_zero, fourierCoeff_ofReal_zero_eq_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_exp]

/-- Interior real-part Poisson formula for `outerExponent`:
`(outerExponent u (r * circleChar φ)).re = ∫ P_r(φ - ψ) log(u ψ) dψ`. -/
theorem re_outerExponent_eq_poisson {u : AddCircle (1 : ℝ) → ℝ} (hu_pos : ∀ θ, 0 < u θ)
    (hu : ContDiff ℝ 2 (fun x : ℝ ↦ u x)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (φ : AddCircle (1 : ℝ)) :
    (outerExponent u ((r : ℂ) * circleChar φ)).re =
      ∫ ψ, poissonKernel r (φ - ψ) * Real.log (u ψ) ∂unitCircleMeasure := by
  set f : AddCircle (1 : ℝ) → ℂ := fun ψ ↦ (Real.log (u ψ) : ℂ)
  have hsum_norm : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff f n‖) :=
    summable_norm_fourierCoeff_of_contDiff_two (contDiff_ofReal_log hu_pos hu)
  let a : ℕ → ℂ := fun n ↦
    if n = 0 then AddCircle.fourierCoeff f 0 else 2 * AddCircle.fourierCoeff f (n : ℤ)
  have ha_sum : Summable (fun n : ℕ ↦ ‖a n‖) := by
    have hnat := (summable_int_nat_and_neg hsum_norm).1
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hnat.mul_left 2)
    by_cases hn : n = 0
    · simp only [a, hn, ↓reduceIte, Nat.cast_zero]
      linarith [norm_nonneg (AddCircle.fourierCoeff f 0)]
    · simp only [a, hn, ↓reduceIte, norm_mul, Complex.norm_ofNat, le_rfl]
  have hhasSum : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ z ^ n • a n) (outerExponent u z) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hsn :
        Summable (fun n : ℕ ↦ AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) * z ^ (n + 1)) := by
      refine Summable.of_norm ?_
      have h1 := (summable_nat_add_iff 1).mpr (summable_int_nat_and_neg hsum_norm).1
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1)
    rw [← hasSum_nat_add_iff' 1]
    have hsub_val : outerExponent u z - ∑ i ∈ Finset.range 1, z ^ i • a i =
        2 * ∑' n : ℕ, AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) * z ^ (n + 1) := by
      simp only [Finset.sum_range_one, pow_zero, one_smul, a, ↓reduceIte, outerExponent, f]
      ring
    rw [hsub_val]
    have hmul := hsn.hasSum.mul_left (2 : ℂ)
    refine hmul.congr_fun fun n ↦ ?_
    simp only [smul_eq_mul, Nat.succ_ne_zero, ↓reduceIte, a]
    ring
  have hpois := poissonIntegral_of_hasSum_pow ha_sum hhasSum hr0 hr1 φ
  have hre := congrArg Complex.re hpois
  rw [← hre]
  have hint_g : Integrable (fun ψ ↦ poissonKernel r (φ - ψ) • outerExponent u (circleChar ψ))
      unitCircleMeasure := by
    have hcont_g : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ outerExponent u (circleChar ψ)) := by
      refine continuous_const.add (continuous_const.mul ?_)
      refine continuous_tsum (fun n ↦ continuous_const.mul (continuous_circleChar.pow (n + 1)))
        ((summable_nat_add_iff 1).mpr (summable_int_nat_and_neg hsum_norm).1)
        fun n ψ ↦ ?_
      rw [norm_mul, norm_pow, norm_circleChar, one_pow, mul_one]
    exact (((continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)).smul
      hcont_g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm := Complex.reCLM.integral_comp_comm hint_g
  change ∫ ψ, (poissonKernel r (φ - ψ) • outerExponent u (circleChar ψ)).re ∂unitCircleMeasure =
    (∫ ψ, poissonKernel r (φ - ψ) • outerExponent u (circleChar ψ) ∂unitCircleMeasure).re at hcomm
  rw [← hcomm]
  congr 1; funext ψ
  rw [Complex.real_smul, Complex.re_ofReal_mul, re_outerExponent_circleChar hu_pos hu ψ]

/-- Holomorphicity of `outerExponent u` on `Metric.ball 0 1` and continuity on
`Metric.closedBall 0 1`. -/
theorem outerExponent_differentiableOn {u : AddCircle (1 : ℝ) → ℝ} (hu_pos : ∀ θ, 0 < u θ)
    (hu : ContDiff ℝ 2 (fun x : ℝ ↦ u x)) :
    DifferentiableOn ℂ (outerExponent u) (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn (outerExponent u) (Metric.closedBall (0 : ℂ) 1) := by
  set f : AddCircle (1 : ℝ) → ℂ := fun ψ ↦ (Real.log (u ψ) : ℂ)
  have hsum_norm : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff f n‖) :=
    summable_norm_fourierCoeff_of_contDiff_two (contDiff_ofReal_log hu_pos hu)
  have hsum_nat : Summable (fun n : ℕ ↦ ‖AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ)‖) :=
    (summable_nat_add_iff 1).mpr (summable_int_nat_and_neg hsum_norm).1
  let P : ℕ → ℂ → ℂ := fun N z ↦
    AddCircle.fourierCoeff f 0 +
      2 * ∑ n ∈ Finset.range N, AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) * z ^ (n + 1)
  have hP_unif : TendstoUniformlyOn P (outerExponent u) atTop (Metric.closedBall (0 : ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail :
        Tendsto (fun N ↦ ∑' n : ℕ, ‖AddCircle.fourierCoeff f (((n + N) + 1 : ℕ) : ℤ)‖)
          atTop (𝓝 0) := by
      have h1 := hsum_nat.hasSum.tendsto_sum_nat
      have hsub : ∀ N, ∑' n : ℕ, ‖AddCircle.fourierCoeff f (((n + N) + 1 : ℕ) : ℤ)‖ =
          (∑' n : ℕ, ‖AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ)‖) -
            ∑ n ∈ Finset.range N, ‖AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ)‖ := fun N ↦ by
        have h := hsum_nat.sum_add_tsum_nat_add N
        linarith
      simp_rw [hsub]
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' n : ℕ, ‖AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ)‖)).sub h1
    filter_upwards [(tendsto_order.mp htail).2 (ε / 2) (half_pos hε)] with N hN z hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hsz : Summable (fun n : ℕ ↦ AddCircle.fourierCoeff f ((n + 1 : ℕ) : ℤ) * z ^ (n + 1)) :=
      Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1)) hsum_nat
    rw [dist_eq_norm]
    have hdiff : outerExponent u z - P N z =
        2 * ∑' n : ℕ, AddCircle.fourierCoeff f (((n + N) + 1 : ℕ) : ℤ) * z ^ ((n + N) + 1) := by
      dsimp only [outerExponent, P]
      rw [← hsz.sum_add_tsum_nat_add N]
      ring
    rw [hdiff, norm_mul, Complex.norm_ofNat]
    have hszN : Summable (fun n : ℕ ↦
        ‖AddCircle.fourierCoeff f (((n + N) + 1 : ℕ) : ℤ) * z ^ ((n + N) + 1)‖) :=
      (summable_nat_add_iff N).mpr hsz.norm
    have hsumN : Summable (fun n : ℕ ↦ ‖AddCircle.fourierCoeff f (((n + N) + 1 : ℕ) : ℤ)‖) :=
      (summable_nat_add_iff N).mpr hsum_nat
    have hle :
        ‖∑' n : ℕ, AddCircle.fourierCoeff f (((n + N) + 1 : ℕ) : ℤ) * z ^ ((n + N) + 1)‖ ≤
          ∑' n : ℕ, ‖AddCircle.fourierCoeff f (((n + N) + 1 : ℕ) : ℤ)‖ := by
      refine (norm_tsum_le_tsum_norm hszN).trans ?_
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hszN hsumN
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1)
    linarith
  have hP_diff : ∀ N, DifferentiableOn ℂ (P N) (Metric.ball (0 : ℂ) 1) := fun N ↦ by
    refine (differentiableOn_const _).add ((differentiableOn_const _).mul ?_)
    exact DifferentiableOn.fun_sum fun n _ ↦
      (differentiableOn_const _).mul (differentiableOn_id.pow _)
  have hP_cont : ∀ N, ContinuousOn (P N) (Metric.closedBall (0 : ℂ) 1) := fun N ↦ by
    unfold P
    fun_prop
  exact ⟨(hP_unif.mono Metric.ball_subset_closedBall).differentiableOn
      (Eventually.of_forall hP_diff) Metric.isOpen_ball,
    hP_unif.continuousOn (Eventually.of_forall hP_cont).frequently⟩

/-- Holomorphicity of `outerFun u α` on `Metric.ball 0 1` and continuity on
`Metric.closedBall 0 1`. -/
theorem outerFun_differentiableOn {u : AddCircle (1 : ℝ) → ℝ} (hu_pos : ∀ θ, 0 < u θ)
    (hu : ContDiff ℝ 2 (fun x : ℝ ↦ u x)) (α : ℝ) :
    DifferentiableOn ℂ (outerFun u α) (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn (outerFun u α) (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨hg_diff, hg_cont⟩ := outerExponent_differentiableOn hu_pos hu
  refine ⟨?_, ?_⟩
  · exact Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hg_diff)
  · exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hg_cont)

/-- Logarithmic-derivative formula for `outerFun u α` on `Metric.ball 0 1`. -/
theorem deriv_outerFun {u : AddCircle (1 : ℝ) → ℝ} (hu_pos : ∀ θ, 0 < u θ)
    (hu : ContDiff ℝ 2 (fun x : ℝ ↦ u x)) (α : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (outerFun u α) z = (α : ℂ) * deriv (outerExponent u) z * outerFun u α z := by
  have hg : DifferentiableAt ℂ (outerExponent u) z :=
    (outerExponent_differentiableOn hu_pos hu).1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hmul : HasDerivAt (fun w ↦ (α : ℂ) * outerExponent u w)
      ((α : ℂ) * deriv (outerExponent u) z) z :=
    hg.hasDerivAt.const_mul (α : ℂ)
  have hexp : HasDerivAt (outerFun u α)
      (Complex.exp ((α : ℂ) * outerExponent u z) * ((α : ℂ) * deriv (outerExponent u) z)) z :=
    hmul.cexp
  rw [hexp.deriv, outerFun_def]
  ring

/-- Mean value property and vanishing negative Fourier modes of `outerFun u α` on the circle. -/
theorem outerFun_circleFourierCoeff_nonpos {u : AddCircle (1 : ℝ) → ℝ} (hu_pos : ∀ θ, 0 < u θ)
    (hu : ContDiff ℝ 2 (fun x : ℝ ↦ u x)) (α : ℝ) :
    (∫ θ, outerFun u α (circleChar θ) ∂unitCircleMeasure = outerFun u α 0) ∧
      ∀ n : ℤ, n < 0 →
        AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ outerFun u α (circleChar θ)) n = 0 := by
  obtain ⟨hdiff, hcont⟩ := outerFun_differentiableOn hu_pos hu α
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  have hdil : ∀ k : ℕ,
      (∫ θ, outerFun u α (((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ) * circleChar θ) ∂unitCircleMeasure =
        outerFun u α 0) ∧
      ∀ n : ℤ, n < 0 →
        AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦
          outerFun u α (((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ) * circleChar θ)) n = 0 := by
    intro k
    set r : ℝ := 1 - (k + 2 : ℝ)⁻¹
    have hr_pos : 0 < r := by
      have : (k + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hr1 : r < 1 := by
      have : (0 : ℝ) < (k + 2 : ℝ)⁻¹ := by positivity
      linarith
    set G : ℂ → ℂ := fun z ↦ outerFun u α ((r : ℂ) * z)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r⁻¹) :=
      hdiff.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact (mul_lt_mul_of_pos_left hz hr_pos).trans_eq (mul_inv_cancel₀ hr_pos.ne')
    have h1r : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr1
    have h0 : ∫ θ, G (circleChar θ) ∂unitCircleMeasure = G 0 := by
      have hp := poissonIntegral_of_differentiableOn h1r hG_diff le_rfl zero_lt_one 0
      simpa [poissonKernel, zero_mul] using hp
    refine ⟨by simpa [G] using h0, fun n hn ↦ ?_⟩
    set ρ : ℝ := (1 + r⁻¹) / 2
    have h1ρ : 1 < ρ := by dsimp [ρ]; linarith
    have hρr : ρ < r⁻¹ := by dsimp [ρ]; linarith
    have hρ0 : 0 < ρ := zero_lt_one.trans h1ρ
    have hG1 : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ G (z 0)) {z : Fin 1 → ℂ | ‖z 0‖ < r⁻¹} :=
      hG_diff.comp (differentiable_apply 0).differentiableOn fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hz
    have hopen1 : IsOpen {z : Fin 1 → ℂ | ‖z 0‖ < r⁻¹} :=
      isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const
    have hsub1 : (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) ρ) ⊆
        {z : Fin 1 → ℂ | ‖z 0‖ < r⁻¹} := fun z hz ↦ by
      have h0' := hz 0 trivial
      rw [Metric.mem_closedBall, dist_zero_right] at h0'
      exact lt_of_le_of_lt h0' hρr
    have hK : IsCompact (Set.univ.pi fun _ : Fin 1 ↦ Metric.sphere (0 : ℂ) ρ) :=
      isCompact_univ_pi fun _ ↦ isCompact_sphere 0 ρ
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (hG1.continuousOn.mono ((Set.pi_mono fun _ _ ↦ Metric.sphere_subset_closedBall).trans hsub1))
    let a : ℕ → ℂ := fun m ↦
      Complex.holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ G (z 0)) (fun _ ↦ 0) (fun _ ↦ m)
    have ha_sum : Summable fun m ↦ ‖a m‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le)
          (inv_lt_one_of_one_lt₀ h1ρ)).mul_left M)
      simpa [a, inv_pow] using
        Complex.norm_holomorphicTaylorCoeff_le hopen1 hG1 (fun _ ↦ hρ0) hsub1 hM (fun _ ↦ m)
    have hG_sum : ∀ θ : AddCircle (1 : ℝ),
        HasSum (fun m : ℕ ↦ a m * AddCircle.fourier (T := 1) (m : ℤ) θ) (G (circleChar θ)) :=
            fun θ ↦ by
      have hz1 : (fun _ : Fin 1 ↦ circleChar θ) ∈
          Set.univ.pi (fun _ : Fin 1 ↦ Metric.ball (0 : ℂ) ρ) := by
        intro _ _; simp [h1ρ]
      have hs := Complex.hasSum_holomorphicTaylorCoeff hopen1 hG1 (fun _ ↦ hρ0) hsub1 hz1
      let e : ℕ ≃ (Fin 1 → ℕ) :=
        { toFun := fun m _ ↦ m, invFun := fun α ↦ α 0, left_inv := fun _ ↦ rfl,
          right_inv := fun α ↦ funext fun i ↦ by fin_cases i; rfl }
      refine (e.hasSum_iff.mpr hs).congr_fun fun m ↦ ?_
      simp [e, a, circleChar_pow, mul_comm]
    dsimp only [AddCircle.fourierCoeff]
    have hsum_int : HasSum
        (fun m : ℕ ↦ ∫ θ, AddCircle.fourier (T := 1) (-n) θ • (a m * AddCircle.fourier (T :=
            1) (m : ℤ) θ)
          ∂unitCircleMeasure)
        (∫ θ, AddCircle.fourier (T := 1) (-n) θ • G (circleChar θ) ∂unitCircleMeasure) := by
      have hcm : ∀ m : ℕ, Continuous (fun θ : AddCircle (1 : ℝ) ↦
          AddCircle.fourier (T := 1) (-n) θ • (a m * AddCircle.fourier (T := 1) (m : ℤ) θ)) :=
              fun m ↦
        (AddCircle.fourier (T := 1) (-n)).continuous.smul
          (continuous_const.mul (AddCircle.fourier (T := 1) (m : ℤ)).continuous)
      refine hasSum_integral_of_dominated_convergence (fun (m : ℕ) _ ↦ ‖a m‖)
        (fun m ↦ (hcm m).aestronglyMeasurable)
        (fun m ↦ Eventually.of_forall fun θ ↦ by
          simp only [smul_eq_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul,
              mul_one,
            le_rfl])
        (Eventually.of_forall fun _ ↦ ha_sum)
        (integrable_const _)
        (Eventually.of_forall fun θ ↦ (hG_sum θ).const_smul _)
    have hzero : ∀ m : ℕ,
        ∫ θ, AddCircle.fourier (T := 1) (-n) θ • (a m * AddCircle.fourier (T := 1) (m : ℤ) θ)
          ∂unitCircleMeasure = 0 := fun m ↦ by
      have hrew : ∀ θ, AddCircle.fourier (T := 1) (-n) θ • (a m * AddCircle.fourier (T :=
          1) (m : ℤ) θ) =
          a m * AddCircle.fourier (T := 1) (m - n : ℤ) θ := fun θ ↦ by
        rw [smul_eq_mul, ← circleChar_zpow (-n) θ, ← circleChar_zpow (m : ℤ) θ,
          ← circleChar_zpow (m - n : ℤ) θ, sub_eq_add_neg, zpow_add₀ (circleChar_ne_zero θ)]
        ring
      simp_rw [hrew, integral_const_mul]
      have hne : (m : ℤ) - n ≠ 0 := by omega
      rw [integral_fourier_eq_zero hne, mul_zero]
    simp_rw [hzero] at hsum_int
    exact hsum_int.unique hasSum_zero
  have hmem_k : ∀ (k : ℕ) (θ : AddCircle (1 : ℝ)),
      (((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ) * circleChar θ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro k θ
    have hr0 : 0 ≤ 1 - (k + 2 : ℝ)⁻¹ := by
      have : (k + 2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have hr1 : 1 - (k + 2 : ℝ)⁻¹ ≤ 1 := by linarith [show (0 : ℝ) ≤ (k + 2 : ℝ)⁻¹ by positivity]
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0, norm_circleChar, mul_one]
    exact hr1
  have hpt_tend : ∀ θ : AddCircle (1 : ℝ),
      Tendsto (fun k : ℕ ↦ outerFun u α (((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ) * circleChar θ))
        atTop (𝓝 (outerFun u α (circleChar θ))) := fun θ ↦ by
    have hinv : Tendsto (fun k : ℕ ↦ 1 - (k + 2 : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at hinv
    have harg : Tendsto (fun k : ℕ ↦ (((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ) * circleChar θ))
        atTop (𝓝[Metric.closedBall (0 : ℂ) 1] (circleChar θ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ hmem_k k θ)
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul_const
        (circleChar θ)
    exact (hcont (circleChar θ) (by simp)).tendsto.comp harg
  have hcont_k : ∀ k : ℕ, Continuous (fun θ : AddCircle (1 : ℝ) ↦
      outerFun u α (((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ) * circleChar θ)) := fun k ↦
    hcont.comp_continuous (continuous_const.mul continuous_circleChar) (hmem_k k)
  have htend_int : Tendsto
      (fun k : ℕ ↦ ∫ θ, outerFun u α (((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ) * circleChar θ)
        ∂unitCircleMeasure)
      atTop (𝓝 (∫ θ, outerFun u α (circleChar θ) ∂unitCircleMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0)
      (fun k ↦ (hcont_k k).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ Eventually.of_forall fun θ ↦ (hM₀ _ (hmem_k k θ)).trans (le_max_left _ _))
      (Eventually.of_forall hpt_tend)
  refine ⟨tendsto_nhds_unique htend_int
    (by simpa only [fun k ↦ (hdil k).1] using tendsto_const_nhds), fun n hn ↦ ?_⟩
  have htend_n : Tendsto
      (fun k : ℕ ↦ AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦
        outerFun u α (((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ) * circleChar θ)) n)
      atTop (𝓝 (AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦
        outerFun u α (circleChar θ)) n)) := by
    dsimp only [AddCircle.fourierCoeff]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0)
      (fun k ↦ ((AddCircle.fourier (T := 1) (-n)).continuous.smul (hcont_k k)).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ Eventually.of_forall fun θ ↦ by
        rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
        exact (hM₀ _ (hmem_k k θ)).trans (le_max_left _ _))
      (Eventually.of_forall fun θ ↦ tendsto_const_nhds.smul (hpt_tend θ))
  exact tendsto_nhds_unique htend_n
    (by simpa only [fun k ↦ (hdil k).2 n hn] using tendsto_const_nhds)

/-- Key `L²` defect inequality for Bourgain–Kisliakov outer-function interpolation:
if `0 < u θ ≤ 1` and `u` is `C^2`, then
`∫ ‖1 - outerFun u 1 (circleChar θ)‖ ^ 2 ≤ 2 * ∫ (-Real.log (u θ))`. -/
theorem integral_norm_one_sub_outerFun_sq_le {u : AddCircle (1 : ℝ) → ℝ} (hu_pos : ∀ θ, 0 < u θ)
    (hu_le : ∀ θ, u θ ≤ 1) (hu : ContDiff ℝ 2 (fun x : ℝ ↦ u x)) :
    ∫ θ, ‖(1 : ℂ) - outerFun u 1 (circleChar θ)‖ ^ 2 ∂unitCircleMeasure ≤
      2 * ∫ θ, (-Real.log (u θ)) ∂unitCircleMeasure := by
  have hcont_h : Continuous (fun θ : AddCircle (1 : ℝ) ↦ outerFun u 1 (circleChar θ)) :=
    (outerFun_differentiableOn hu_pos hu 1).2.comp_continuous continuous_circleChar fun _ ↦ by simp
  have hint_h : Integrable (fun θ : AddCircle (1 : ℝ) ↦ outerFun u 1 (circleChar θ))
      unitCircleMeasure :=
    hcont_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      ‖(1 : ℂ) - outerFun u 1 (circleChar θ)‖ ^ 2 ≤
        2 - 2 * (outerFun u 1 (circleChar θ)).re := fun θ ↦ by
    have hsq : ‖(1 : ℂ) - outerFun u 1 (circleChar θ)‖ ^ 2 =
        1 - 2 * (outerFun u 1 (circleChar θ)).re + ‖outerFun u 1 (circleChar θ)‖ ^ 2 := by
      have := Complex.normSq_sub (1 : ℂ) (outerFun u 1 (circleChar θ))
      simp only [Complex.normSq_eq_norm_sq, norm_one, one_pow, one_mul, Complex.conj_re] at this
      linarith
    have hnorm_le : ‖outerFun u 1 (circleChar θ)‖ ^ 2 ≤ 1 := by
      rw [norm_outerFun_circleChar hu_pos hu 1 θ, Real.rpow_one]
      nlinarith [hu_pos θ, hu_le θ]
    linarith
  have hint_lhs : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖(1 : ℂ) - outerFun u 1 (circleChar θ)‖ ^ 2) unitCircleMeasure :=
    (((continuous_const.sub hcont_h).norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_re : Integrable (fun θ : AddCircle (1 : ℝ) ↦ (outerFun u 1 (circleChar θ)).re)
      unitCircleMeasure :=
    (Complex.continuous_re.comp hcont_h).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      2 - 2 * (outerFun u 1 (circleChar θ)).re) unitCircleMeasure :=
    (integrable_const (2 : ℝ)).sub (hint_re.const_mul 2)
  have hre_int : ∫ θ, (outerFun u 1 (circleChar θ)).re ∂unitCircleMeasure =
      Real.exp (∫ θ, Real.log (u θ) ∂unitCircleMeasure) := by
    have h1 := Complex.reCLM.integral_comp_comm hint_h
    change ∫ θ, (outerFun u 1 (circleChar θ)).re ∂unitCircleMeasure =
      (∫ θ, outerFun u 1 (circleChar θ) ∂unitCircleMeasure).re at h1
    rw [h1, (outerFun_circleFourierCoeff_nonpos hu_pos hu 1).1, outerFun_zero, one_mul,
      Complex.ofReal_re]
  calc
    ∫ θ, ‖(1 : ℂ) - outerFun u 1 (circleChar θ)‖ ^ 2 ∂unitCircleMeasure
        ≤ ∫ θ, (2 - 2 * (outerFun u 1 (circleChar θ)).re) ∂unitCircleMeasure :=
          integral_mono hint_lhs hint_rhs hpt
    _ = 2 - 2 * ∫ θ, (outerFun u 1 (circleChar θ)).re ∂unitCircleMeasure := by
          rw [integral_sub (integrable_const 2) (hint_re.const_mul 2), integral_const,
            MeasureTheory.probReal_univ, one_smul, integral_const_mul]
    _ = 2 * (1 - Real.exp (∫ θ, Real.log (u θ) ∂unitCircleMeasure)) := by
          rw [hre_int]; ring
    _ ≤ 2 * (-(∫ θ, Real.log (u θ) ∂unitCircleMeasure)) := by
          have hexp := Real.add_one_le_exp (∫ θ, Real.log (u θ) ∂unitCircleMeasure)
          linarith
    _ = 2 * ∫ θ, (-Real.log (u θ)) ∂unitCircleMeasure := by rw [integral_neg]

end OuterFunctions

/-! ### Section 3: Hilbert-Space-Valued Subharmonic Poisson Majorant -/

section SubharmonicMajorant

/-- **1D Hilbert-space-valued subharmonic Poisson majorant**: for any complex Hilbert space `H`,
any `q > 0`, any `F : ℂ → H` holomorphic on `Metric.ball 0 R` (`1 < R`), and any `0 ≤ r < 1`,
`‖F (r * e^{2πiφ})‖ ^ q ≤ ∫ P_r(φ - ψ) ‖F (e^{2πiψ})‖ ^ q dψ`. -/
theorem norm_rpow_le_poissonIntegral_of_differentiableOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℂ → H} {R : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R)) {q : ℝ} (hq : 0 < q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    ‖F ((r : ℂ) * circleChar φ)‖ ^ q ≤
      ∫ ψ, poissonKernel r (φ - ψ) * ‖F (circleChar ψ)‖ ^ q ∂unitCircleMeasure := by
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      ‖F ((r : ℂ) * circleChar φ)‖ ^ q ≤
        ∫ ψ, poissonKernel r (φ - ψ) * (‖F (circleChar ψ)‖ ^ 2 + ε ^ 2) ^ (q / 2)
          ∂unitCircleMeasure := by
    intro ε hε
    let u : AddCircle (1 : ℝ) → ℝ := fun ψ ↦ Real.sqrt (‖F (circleChar ψ)‖ ^ 2 + ε ^ 2)
    have hu_pos : ∀ ψ, 0 < u ψ := fun ψ ↦ Real.sqrt_pos.mpr (by positivity)
    have hF_circ_smooth : ContDiff ℝ 2 (fun x : ℝ ↦ F (circleChar (x : AddCircle (1 : ℝ)))) := by
      have hAn : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) R) :=
        hF.analyticOnNhd Metric.isOpen_ball
      have hF_cd : ContDiffOn ℂ 2 F (Metric.ball (0 : ℂ) R) :=
        (hAn.contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le le_top
      have hF_cdR : ContDiffOn ℝ 2 F (Metric.ball (0 : ℂ) R) := hF_cd.restrict_scalars ℝ
      have hexp_cd : ContDiff ℝ 2 (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) :=
        (Complex.contDiff_exp (n := 2) : ContDiff ℂ 2 Complex.exp).restrict_scalars ℝ |>.comp
          (contDiff_const.mul Complex.ofRealCLM.contDiff)
      have hmaps : ∀ x : ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ∈ Metric.ball (0 : ℂ) R := by
        intro x
        rw [Metric.mem_ball, dist_zero_right, ← circleChar_coe_real, norm_circleChar]
        exact hR
      have hcomp := hF_cdR.comp_contDiff hexp_cd hmaps
      simpa only [Function.comp_def, ← circleChar_coe_real] using hcomp
    have hu_smooth : ContDiff ℝ 2 (fun x : ℝ ↦ u x) :=
      ((hF_circ_smooth.norm_sq ℂ).add contDiff_const).sqrt fun _ ↦ by positivity
    obtain ⟨hh_diff, hh_cont⟩ := outerFun_differentiableOn hu_pos hu_smooth (-1)
    have hG_le : ‖outerFun u (-1) ((r : ℂ) * circleChar φ) • F ((r : ℂ) * circleChar φ)‖ ≤ 1 := by
      have hG_s : ∀ s : ℝ, r < s → s < 1 →
          ‖outerFun u (-1) ((r : ℂ) * circleChar φ) • F ((r : ℂ) * circleChar φ)‖ ≤
            ∫ ψ, poissonKernel (r / s) (φ - ψ) *
              ‖outerFun u (-1) ((s : ℂ) * circleChar ψ) • F ((s : ℂ) * circleChar ψ)‖
              ∂unitCircleMeasure := by
        intro s hrs hs1
        have hs0 : 0 < s := lt_of_le_of_lt hr0 hrs
        let Gs : ℂ → H := fun z ↦ outerFun u (-1) ((s : ℂ) * z) • F ((s : ℂ) * z)
        have hGs_diff : DifferentiableOn ℂ Gs (Metric.ball (0 : ℂ) s⁻¹) := by
          have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ outerFun u (-1) ((s : ℂ) * z))
              (Metric.ball (0 : ℂ) s⁻¹) :=
            hh_diff.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ by
              rw [Metric.mem_ball, dist_zero_right] at hz ⊢
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
              exact (mul_lt_mul_of_pos_left hz hs0).trans_eq (mul_inv_cancel₀ hs0.ne')
          have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ F ((s : ℂ) * z))
              (Metric.ball (0 : ℂ) s⁻¹) :=
            hF.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ by
              rw [Metric.mem_ball, dist_zero_right] at hz ⊢
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
              exact ((mul_lt_mul_of_pos_left hz hs0).trans_eq (mul_inv_cancel₀ hs0.ne')).trans hR
          exact h1.smul h2
        have hpois := poissonIntegral_of_differentiableOn ((one_lt_inv₀ hs0).mpr hs1) hGs_diff
          (div_nonneg hr0 hs0.le) ((div_lt_one hs0).mpr hrs) φ
        have hval : Gs (((r / s : ℝ) : ℂ) * circleChar φ) =
            outerFun u (-1) ((r : ℂ) * circleChar φ) • F ((r : ℂ) * circleChar φ) := by
          simp only [Gs, ← mul_assoc]
          have hmul : (s : ℂ) * ((r / s : ℝ) : ℂ) = (r : ℂ) := by
            rw [← Complex.ofReal_mul, mul_div_cancel₀ r hs0.ne']
          rw [hmul]
        rw [← hval, ← hpois]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        congr 1; funext ψ
        rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg (div_nonneg hr0 hs0.le)
          ((div_lt_one hs0).mpr hrs) _)]
      have hG_cont : ContinuousOn (fun z : ℂ ↦ outerFun u (-1) z • F z)
          (Metric.closedBall (0 : ℂ) 1) :=
        hh_cont.smul (hF.continuousOn.mono (Metric.closedBall_subset_ball hR))
      have hlim_int : Tendsto (fun s : ℝ ↦
          ∫ ψ, poissonKernel (r / s) (φ - ψ) *
            ‖outerFun u (-1) ((s : ℂ) * circleChar ψ) • F ((s : ℂ) * circleChar ψ)‖
            ∂unitCircleMeasure)
          (𝓝[<] (1 : ℝ))
          (𝓝 (∫ ψ, poissonKernel r (φ - ψ) *
            ‖outerFun u (-1) (circleChar ψ) • F (circleChar ψ)‖ ∂unitCircleMeasure)) := by
        set s₀ : ℝ := (r + 1) / 2
        have hrs₀ : r < s₀ := by dsimp [s₀]; linarith
        have hs₀1 : s₀ < 1 := by dsimp [s₀]; linarith
        have hs₀0 : 0 < s₀ := lt_of_le_of_lt hr0 hrs₀
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG_cont
        set C₀ : ℝ := ((1 + r / s₀) / (1 - r / s₀)) * max B 0
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C₀) ?_ ?_
          (integrable_const C₀) ?_
        · filter_upwards [Ioo_mem_nhdsLT hs₀1] with s hs
          have hs0 : 0 < s := hs₀0.trans hs.1
          refine Continuous.aestronglyMeasurable ?_
          refine ((continuous_poissonKernel (div_nonneg hr0 hs0.le)
            ((div_lt_one hs0).mpr (hrs₀.trans hs.1))).comp
            (continuous_const.sub continuous_id)).mul ?_
          have hsc : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ (s : ℂ) * circleChar ψ) :=
            continuous_const.mul continuous_circleChar
          exact (hG_cont.comp_continuous hsc fun ψ ↦ by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hs0.le, norm_circleChar, mul_one]; exact hs.2.le).norm
        · filter_upwards [Ioo_mem_nhdsLT hs₀1] with s hs
          refine Eventually.of_forall fun ψ ↦ ?_
          have hs0 : 0 < s := hs₀0.trans hs.1
          have hrs : r < s := hrs₀.trans hs.1
          have hr_div_le : r / s ≤ r / s₀ := div_le_div_of_nonneg_left hr0 hs₀0 hs.1.le
          have hr_div_lt : r / s₀ < 1 := (div_lt_one hs₀0).mpr hrs₀
          rw [Real.norm_of_nonneg (mul_nonneg
            (poissonKernel_nonneg (div_nonneg hr0 hs0.le) ((div_lt_one hs0).mpr hrs) _)
            (norm_nonneg _))]
          have hP1 : poissonKernel (r / s) (φ - ψ) ≤ (1 + r / s₀) / (1 - r / s₀) := by
            refine (poissonKernel_le (div_nonneg hr0 hs0.le) ((div_lt_one hs0).mpr hrs) _).trans ?_
            exact div_le_div₀ (by linarith [div_nonneg hr0 hs₀0.le]) (by linarith)
              (sub_pos.mpr hr_div_lt) (by linarith)
          have hG1 : ‖outerFun u (-1) ((s : ℂ) * circleChar ψ) • F ((s : ℂ) * circleChar ψ)‖ ≤
              max B 0 := by
            refine (hB _ ?_).trans (le_max_left _ _)
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hs0.le, norm_circleChar, mul_one]
            exact hs.2.le
          exact mul_le_mul hP1 hG1 (norm_nonneg _)
            (div_nonneg (by linarith [div_nonneg hr0 hs₀0.le]) (sub_pos.mpr hr_div_lt).le)
        · refine Eventually.of_forall fun ψ ↦ ?_
          have hP_tend : Tendsto (fun s : ℝ ↦ poissonKernel (r / s) (φ - ψ))
              (𝓝[<] (1 : ℝ)) (𝓝 (poissonKernel r (φ - ψ))) := by
            have hdiv : Tendsto (fun s : ℝ ↦ r / s) (𝓝[<] (1 : ℝ)) (𝓝 r) := by
              have h1 : Tendsto (fun s : ℝ ↦ r / s) (𝓝 (1 : ℝ)) (𝓝 (r / 1)) :=
                tendsto_const_nhds.div tendsto_id one_ne_zero
              rw [div_one] at h1
              exact h1.mono_left nhdsWithin_le_nhds
            have hcontP : ContinuousAt (fun t : ℝ ↦ poissonKernel t (φ - ψ)) r := by
              unfold poissonKernel
              refine ContinuousAt.div (by fun_prop) ?_
                (sq_pos_of_pos (norm_one_sub_mul_circleChar_pos hr0 hr1 _)).ne'
              exact (((continuous_const.sub
                (Complex.continuous_ofReal.mul continuous_const)).norm).pow 2).continuousAt
            exact hcontP.tendsto.comp hdiv
          have hG_tend : Tendsto (fun s : ℝ ↦
              ‖outerFun u (-1) ((s : ℂ) * circleChar ψ) • F ((s : ℂ) * circleChar ψ)‖)
              (𝓝[<] (1 : ℝ)) (𝓝 ‖outerFun u (-1) (circleChar ψ) • F (circleChar ψ)‖) := by
            have hmaps : MapsTo (fun s : ℝ ↦ (s : ℂ) * circleChar ψ) (Set.Ioo (0 : ℝ) 1)
                (Metric.closedBall (0 : ℂ) 1) := fun s hs ↦ by
              rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1.le, norm_circleChar, mul_one]; exact hs.2.le
            have ht1 : Tendsto (fun s : ℝ ↦ (s : ℂ) * circleChar ψ)
                (𝓝[<] (1 : ℝ)) (𝓝[Metric.closedBall (0 : ℂ) 1] (circleChar ψ)) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
              · have hc : Continuous (fun s : ℝ ↦ (s : ℂ) * circleChar ψ) :=
                  Complex.continuous_ofReal.mul continuous_const
                have h1 : Tendsto (fun s : ℝ ↦ (s : ℂ) * circleChar ψ)
                    (𝓝[<] (1 : ℝ)) (𝓝 (((1 : ℝ) : ℂ) * circleChar ψ)) :=
                  (hc.tendsto 1).mono_left nhdsWithin_le_nhds
                simpa only [Complex.ofReal_one, one_mul] using h1
              · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs using hmaps hs
            exact ((hG_cont (circleChar ψ) (by simp)).tendsto.comp ht1).norm
          exact hP_tend.mul hG_tend
      have hle_bdy : ‖outerFun u (-1) ((r : ℂ) * circleChar φ) • F ((r : ℂ) * circleChar φ)‖ ≤
          ∫ ψ, poissonKernel r (φ - ψ) *
            ‖outerFun u (-1) (circleChar ψ) • F (circleChar ψ)‖ ∂unitCircleMeasure :=
        ge_of_tendsto hlim_int <| by
          filter_upwards [Ioo_mem_nhdsLT hr1] with s hs using hG_s s hs.1 hs.2
      refine hle_bdy.trans ?_
      have hpt1 : ∀ ψ : AddCircle (1 : ℝ),
          poissonKernel r (φ - ψ) * ‖outerFun u (-1) (circleChar ψ) • F (circleChar ψ)‖ ≤
            poissonKernel r (φ - ψ) := fun ψ ↦ by
        refine mul_le_of_le_one_right (poissonKernel_nonneg hr0 hr1 _) ?_
        rw [norm_smul, norm_outerFun_circleChar hu_pos hu_smooth (-1) ψ, Real.rpow_neg_one]
        have hle_u : ‖F (circleChar ψ)‖ ≤ u ψ :=
          Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
        exact (mul_le_mul_of_nonneg_left hle_u (inv_nonneg.mpr (hu_pos ψ).le)).trans_eq
          (inv_mul_cancel₀ (hu_pos ψ).ne')
      have hint1 : Integrable (fun ψ ↦ poissonKernel r (φ - ψ) *
          ‖outerFun u (-1) (circleChar ψ) • F (circleChar ψ)‖) unitCircleMeasure :=
        (((continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)).mul
          ((hG_cont.comp_continuous continuous_circleChar fun _ ↦
            by simp).norm)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun ψ ↦ poissonKernel r (φ - ψ)) unitCircleMeasure :=
        ((continuous_poissonKernel hr0 hr1).comp
          (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact (integral_mono hint1 hint2 hpt1).trans_eq (integral_poissonKernel_sub hr0 hr1 φ)
    have hF_le_exp : ‖F ((r : ℂ) * circleChar φ)‖ ≤
        Real.exp (∫ ψ, poissonKernel r (φ - ψ) * Real.log (u ψ) ∂unitCircleMeasure) := by
      rw [norm_smul, outerFun, Complex.norm_exp, Complex.re_ofReal_mul] at hG_le
      have hre := re_outerExponent_eq_poisson hu_pos hu_smooth hr0 hr1 φ
      rw [hre] at hG_le
      have hmul : Real.exp (-(∫ ψ, poissonKernel r (φ - ψ) * Real.log (u ψ)
            ∂unitCircleMeasure)) * ‖F ((r : ℂ) * circleChar φ)‖ ≤ 1 := by
        simpa using hG_le
      calc
        ‖F ((r : ℂ) * circleChar φ)‖
            = Real.exp (∫ ψ, poissonKernel r (φ - ψ) * Real.log (u ψ) ∂unitCircleMeasure) *
              (Real.exp (-(∫ ψ, poissonKernel r (φ - ψ) * Real.log (u ψ)
                ∂unitCircleMeasure)) * ‖F ((r : ℂ) * circleChar φ)‖) := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (∫ ψ, poissonKernel r (φ - ψ) * Real.log (u ψ) ∂unitCircleMeasure) * 1 :=
              mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = Real.exp (∫ ψ, poissonKernel r (φ - ψ) * Real.log (u ψ) ∂unitCircleMeasure) :=
              mul_one _
    have hpow_le : ‖F ((r : ℂ) * circleChar φ)‖ ^ q ≤
        Real.exp (∫ ψ, poissonKernel r (φ - ψ) * (q * Real.log (u ψ)) ∂unitCircleMeasure) := by
      calc
        ‖F ((r : ℂ) * circleChar φ)‖ ^ q
            ≤ (Real.exp (∫ ψ, poissonKernel r (φ - ψ) * Real.log (u ψ)
                ∂unitCircleMeasure)) ^ q :=
              Real.rpow_le_rpow (norm_nonneg _) hF_le_exp hq.le
        _ = Real.exp (q * ∫ ψ, poissonKernel r (φ - ψ) * Real.log (u ψ)
              ∂unitCircleMeasure) := by
              rw [← Real.exp_mul, mul_comm]
        _ = Real.exp (∫ ψ, poissonKernel r (φ - ψ) * (q * Real.log (u ψ))
              ∂unitCircleMeasure) := by
              rw [← integral_const_mul]
              congr 1; refine integral_congr_ae (Eventually.of_forall fun ψ ↦ by ring)
    refine hpow_le.trans ?_
    let w : AddCircle (1 : ℝ) → ℝ≥0∞ := fun ψ ↦ ENNReal.ofReal (poissonKernel r (φ - ψ))
    let ν : Measure (AddCircle (1 : ℝ)) := unitCircleMeasure.withDensity w
    have hw_cont : Continuous (fun ψ ↦ poissonKernel r (φ - ψ)) :=
      (continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)
    have hw_meas : Measurable w := hw_cont.measurable.ennreal_ofReal
    have hw_int : Integrable (fun ψ ↦ poissonKernel r (φ - ψ)) unitCircleMeasure :=
      hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hν_prob : IsProbabilityMeasure ν := by
      constructor
      rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw_int
          (Eventually.of_forall fun ψ ↦ poissonKernel_nonneg hr0 hr1 _),
        integral_poissonKernel_sub hr0 hr1 φ, ENNReal.ofReal_one]
    have hu_cont : Continuous u := continuous_of_continuous_comp_coe hu_smooth.continuous
    have hlog_cont : Continuous (fun ψ ↦ q * Real.log (u ψ)) :=
      continuous_const.mul (hu_cont.log fun ψ ↦ (hu_pos ψ).ne')
    have hlog_int_ν : Integrable (fun ψ ↦ q * Real.log (u ψ)) ν :=
      hlog_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hexp_int_ν : Integrable (fun ψ ↦ Real.exp (q * Real.log (u ψ))) ν :=
      (Real.continuous_exp.comp hlog_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hjensen := convexOn_exp.map_integral_le (μ := ν) Real.continuous_exp.continuousOn
      isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) hlog_int_ν hexp_int_ν
    have hint_ν : ∀ g : AddCircle (1 : ℝ) → ℝ, Continuous g →
        ∫ ψ, g ψ ∂ν = ∫ ψ, poissonKernel r (φ - ψ) * g ψ ∂unitCircleMeasure := fun g _ ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; funext ψ
      rw [ENNReal.toReal_ofReal (poissonKernel_nonneg hr0 hr1 _), smul_eq_mul]
    rw [hint_ν _ hlog_cont,
      hint_ν (fun ψ ↦ Real.exp (q * Real.log (u ψ)))
        (Real.continuous_exp.comp hlog_cont)] at hjensen
    refine hjensen.trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_)
    dsimp only
    congr 1
    rw [mul_comm, ← Real.rpow_def_of_pos (hu_pos ψ)]
    dsimp [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hlim : Tendsto (fun n : ℕ ↦
      ∫ ψ, poissonKernel r (φ - ψ) * (‖F (circleChar ψ)‖ ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2) ^ (q / 2)
        ∂unitCircleMeasure)
      atTop (𝓝 (∫ ψ, poissonKernel r (φ - ψ) * ‖F (circleChar ψ)‖ ^ q ∂unitCircleMeasure)) := by
    have hF_cont : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ F (circleChar ψ)) :=
      hF.continuousOn.comp_continuous continuous_circleChar fun ψ ↦ by
        simp [Metric.mem_ball, hR]
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
    set B : ℝ := ((1 + r) / (1 - r)) * (max M 0 ^ 2 + 1) ^ (q / 2)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
    · intro n
      refine Continuous.aestronglyMeasurable ?_
      exact (((continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)).mul
        (((hF_cont.norm.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)))
    · intro n
      refine Eventually.of_forall fun ψ ↦ ?_
      have hinv1 : ((n + 1 : ℝ)⁻¹) ^ 2 ≤ 1 := by
        have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        nlinarith [show (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ by positivity]
      rw [Real.norm_of_nonneg (mul_nonneg (poissonKernel_nonneg hr0 hr1 _) (by positivity))]
      refine mul_le_mul (poissonKernel_le hr0 hr1 _) ?_ (by positivity)
        (div_nonneg (by linarith) (sub_pos.mpr hr1).le)
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have hFn : ‖F (circleChar ψ)‖ ≤ max M 0 := (hM ψ trivial).trans (le_max_left _ _)
      nlinarith [norm_nonneg (F (circleChar ψ))]
    · refine Eventually.of_forall fun ψ ↦ ?_
      have ht0 : Tendsto (fun n : ℕ ↦ ‖F (circleChar ψ)‖ ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2)
          atTop (𝓝 (‖F (circleChar ψ)‖ ^ 2 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.pow 2
      rw [add_zero] at ht0
      have hrpow : Tendsto (fun n : ℕ ↦ (‖F (circleChar ψ)‖ ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2) ^ (q / 2))
          atTop (𝓝 ((‖F (circleChar ψ)‖ ^ 2) ^ (q / 2))) :=
        ((continuous_id.rpow_const (p := q / 2) fun _ ↦ Or.inr (by positivity)).tendsto
          (‖F (circleChar ψ)‖ ^ 2)).comp ht0
      have heq : (‖F (circleChar ψ)‖ ^ 2) ^ (q / 2) = ‖F (circleChar ψ)‖ ^ q := by
        rw [← Real.rpow_natCast (‖F (circleChar ψ)‖) 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; norm_num; ring
      rw [heq] at hrpow
      exact tendsto_const_nhds.mul hrpow
  exact ge_of_tendsto hlim
    (Eventually.of_forall fun n ↦ hε_bound ((n + 1 : ℝ)⁻¹) (inv_pos.mpr (by positivity)))

/-- 1D radial mean monotonicity for any holomorphic map `F` on `Metric.ball 0 1` into a complex
Hilbert space `H` and any `q > 0`. -/
theorem integral_norm_rpow_mono_of_differentiableOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℂ → H}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1)) {q : ℝ} (hq : 0 < q)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    ∫ θ, ‖F ((r₁ : ℂ) * circleChar θ)‖ ^ q ∂unitCircleMeasure ≤
      ∫ θ, ‖F ((r₂ : ℂ) * circleChar θ)‖ ^ q ∂unitCircleMeasure := by
  rcases eq_or_lt_of_le hr₁₂ with rfl | hlt
  · exact le_rfl
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁ hlt
  let G : ℂ → H := fun z ↦ F ((r₂ : ℂ) * z)
  have hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r₂⁻¹) :=
    hF.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le]
      exact (mul_lt_mul_of_pos_left hz hr₂_pos).trans_eq (mul_inv_cancel₀ hr₂_pos.ne')
  set ρ : ℝ := r₁ / r₂
  have hρ0 : 0 ≤ ρ := div_nonneg hr₁ hr₂_pos.le
  have hρ1 : ρ < 1 := (div_lt_one hr₂_pos).mpr hlt
  have hpt : ∀ φ : AddCircle (1 : ℝ),
      ‖F ((r₁ : ℂ) * circleChar φ)‖ ^ q ≤
        ∫ ψ, poissonKernel ρ (φ - ψ) * ‖F ((r₂ : ℂ) * circleChar ψ)‖ ^ q
          ∂unitCircleMeasure := fun φ ↦ by
    have hsub := norm_rpow_le_poissonIntegral_of_differentiableOn ((one_lt_inv₀ hr₂_pos).mpr hr₂)
      hG hq hρ0 hρ1 φ
    have hval : G ((ρ : ℂ) * circleChar φ) = F ((r₁ : ℂ) * circleChar φ) := by
      simp only [G, ← mul_assoc]
      have : (r₂ : ℂ) * (ρ : ℂ) = (r₁ : ℂ) := by
        rw [← Complex.ofReal_mul]; dsimp [ρ]; rw [mul_div_cancel₀ r₁ hr₂_pos.ne']
      rw [this]
    simpa [G, hval] using hsub
  have hc1 : Continuous (fun φ : AddCircle (1 : ℝ) ↦ (r₁ : ℂ) * circleChar φ) :=
    continuous_const.mul continuous_circleChar
  have hc2 : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ (r₂ : ℂ) * circleChar ψ) :=
    continuous_const.mul continuous_circleChar
  have hcont_lhs : Continuous (fun φ : AddCircle (1 : ℝ) ↦ ‖F ((r₁ : ℂ) * circleChar φ)‖ ^ q) :=
    ((hF.continuousOn.comp_continuous hc1 fun φ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁,
        norm_circleChar, mul_one]; exact hlt.trans hr₂).norm).rpow_const fun _ ↦ Or.inr hq.le
  have hcont_2 : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ ‖F ((r₂ : ℂ) * circleChar ψ)‖ ^ q) :=
    ((hF.continuousOn.comp_continuous hc2 fun ψ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr₂_pos.le, norm_circleChar, mul_one]; exact hr₂).norm).rpow_const
      fun _ ↦ Or.inr hq.le
  have hcont_prod : Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      poissonKernel ρ (p.1 - p.2) * ‖F ((r₂ : ℂ) * circleChar p.2)‖ ^ q) :=
    ((continuous_poissonKernel hρ0 hρ1).comp (continuous_fst.sub continuous_snd)).mul
      (hcont_2.comp continuous_snd)
  have hint_prod : Integrable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      poissonKernel ρ (p.1 - p.2) * ‖F ((r₂ : ℂ) * circleChar p.2)‖ ^ q)
      (unitCircleMeasure.prod unitCircleMeasure) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    ∫ φ, ‖F ((r₁ : ℂ) * circleChar φ)‖ ^ q ∂unitCircleMeasure
        ≤ ∫ φ, (∫ ψ, poissonKernel ρ (φ - ψ) * ‖F ((r₂ : ℂ) * circleChar ψ)‖ ^ q
            ∂unitCircleMeasure) ∂unitCircleMeasure :=
          integral_mono
            (hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            hint_prod.integral_prod_left hpt
    _ = ∫ ψ, (∫ φ, poissonKernel ρ (φ - ψ) * ‖F ((r₂ : ℂ) * circleChar ψ)‖ ^ q
            ∂unitCircleMeasure) ∂unitCircleMeasure :=
          integral_integral_swap hint_prod
    _ = ∫ ψ, ‖F ((r₂ : ℂ) * circleChar ψ)‖ ^ q ∂unitCircleMeasure := by
          congr 1; funext ψ
          rw [integral_mul_const]
          have h1 : ∫ φ, poissonKernel ρ (φ - ψ) ∂unitCircleMeasure = 1 := by
            have hneg : ∀ φ, poissonKernel ρ (φ - ψ) = poissonKernel ρ (ψ - φ) := fun φ ↦ by
              rw [← poissonKernel_neg, neg_sub]
            simp_rw [hneg]
            exact integral_poissonKernel_sub hρ0 hρ1 ψ
          rw [h1, one_mul]

end SubharmonicMajorant

end PolydiscHardyCore
