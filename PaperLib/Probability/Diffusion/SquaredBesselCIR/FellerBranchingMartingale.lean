module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerItoProcess
public import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerLaplace

import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerItoFormula
import PaperLib.Probability.SkorokhodSpace.Cylindrical
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Feller Branching Exponential Martingale and Law Uniqueness

This module proves the Laplace-transform exponential martingale identities and Skorokhod-path law
uniqueness for nonnegative continuous $L^2$ Itô solutions of the Feller branching / squared Bessel
SDE
$$dX_t = c\,dt + \sqrt{2 a X_t^+}\,dW_t \qquad (a \ge 0,\; c \ge 0)$$
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.setIntegral_fellerLaplace_eq_of_isL2ItoProcess`: set-integral Laplace
  martingale identity on any $\mathcal{F}_s$-measurable event $A$.
* `ProbabilityTheory.fellerExpIdentity_of_isL2ItoProcess`: finite-dimensional exponential
  martingale transition identity on $(\Omega, P)$.
* `ProbabilityTheory.toSkorokhodOfContinuous`, `ProbabilityTheory.toSkorokhodOfContinuous_apply`,
  `ProbabilityTheory.toSkorokhodOfContinuous_eq_ofContinuous_of_mem`,
  `ProbabilityTheory.toSkorokhodOfContinuous_eq_zero_of_notMem`,
  `ProbabilityTheory.continuous_toSkorokhodOfContinuous`,
  `ProbabilityTheory.ae_continuous_toSkorokhodOfContinuous`,
  `ProbabilityTheory.measurable_toSkorokhodOfContinuous`,
  `ProbabilityTheory.toSkorokhodOfContinuous_ae_eq`: measurable canonical
  `SkorokhodSpace ℝ` path realization of an almost surely continuous process.
* `ProbabilityTheory.fellerExpIdentity_map_toSkorokhodOfContinuous` and
  `ProbabilityTheory.map_toSkorokhodOfContinuous_eq_of_isL2ItoProcess`: induced exponential
  martingale identity and law uniqueness in `SkorokhodSpace ℝ` for nonnegative Feller branching
  $L^2$ Itô processes starting at $0$.
* `ProbabilityTheory.isL2ItoProcess_zero_feller`,
  `ProbabilityTheory.fellerExpIdentity_zero_process`,
  and `ProbabilityTheory.not_fellerExpIdentity_zero_of_pos_drift`: base and sharpness witnesses.

## References

* Miguel González, Pedro Martín-Chávez, Inés del Puerto, *Diffusion approximation of controlled
  branching processes using limit theorems for random step processes*, arXiv:2112.09887 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Private analytic helpers: Taylor remainder and $C^2$ smooth floor -/

private lemma isProbabilityMeasure_of_isFilteredPreBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) : IsProbabilityMeasure P := by
  have hlaw := hW.toIsPreBrownianReal.hasLaw_eval 0
  rw [← Measure.isProbabilityMeasure_map_iff hlaw.aemeasurable, hlaw.map_eq]
  infer_instance

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma abs_sub_le_of_mem_uIcc {x y s : ℝ} (hs : s ∈ uIcc x y) : |s - x| ≤ |y - x| := by
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith [hs.2]
  · rw [uIcc_of_ge hyx] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hyx)]; linarith [hs.1]

private lemma abs_taylor_order2_le {f f' f'' : ℝ → ℝ} {x y M : ℝ} (hM : 0 ≤ M)
    (hf1 : ∀ s ∈ uIcc x y, HasDerivAt f (f' s) s)
    (hf2 : ∀ s ∈ uIcc x y, HasDerivAt f' (f'' s) s)
    (hbdd : ∀ s ∈ uIcc x y, |f'' s| ≤ M) :
    |f y - f x - f' x * (y - x)| ≤ M * (y - x) ^ 2 := by
  have hconv : Convex ℝ (uIcc x y) := convex_uIcc x y
  have hf'_lip : ∀ s ∈ uIcc x y, |f' s - f' x| ≤ M * |y - x| := fun s hs ↦ by
    have h1 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hf2 z hz).hasDerivWithinAt)
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hbdd z hz) left_mem_uIcc hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIcc hs) hM)
  have h2 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ f s - f' x * s)
    (fun s hs ↦ ((hf1 s hs).sub
      (((hasDerivAt_id s).const_mul (f' x)).congr_deriv (mul_one _))).hasDerivWithinAt)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hf'_lip s hs) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show f y - f' x * y - (f x - f' x * x) = f y - f x - f' x * (y - x) by ring,
    mul_assoc, ← sq, sq_abs] at h2
  exact h2

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ K₁ M₁ K₂ M₂ d : ℝ}
    (hK₁ : 0 ≤ K₁) (hM₁ : 0 ≤ M₁) (hd : 0 ≤ d)
    (ha : |a₁ - a₂| ≤ K₁ * d) (ha₂ : |a₂| ≤ M₁) (hb : |b₁ - b₂| ≤ K₂ * d) (hb₁ : |b₁| ≤ M₂) :
    |a₁ * b₁ - a₂ * b₂| ≤ (K₁ * M₂ + M₁ * K₂) * d := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  have ht := abs_add_le ((a₁ - a₂) * b₁) (a₂ * (b₁ - b₂))
  rw [abs_mul, abs_mul] at ht
  have h1 : |a₁ - a₂| * |b₁| ≤ K₁ * M₂ * d := by
    calc |a₁ - a₂| * |b₁| ≤ (K₁ * d) * M₂ := mul_le_mul ha hb₁ (abs_nonneg _) (mul_nonneg hK₁ hd)
      _ = K₁ * M₂ * d := by ring
  have h2 : |a₂| * |b₁ - b₂| ≤ M₁ * K₂ * d := by
    calc |a₂| * |b₁ - b₂| ≤ M₁ * (K₂ * d) := mul_le_mul ha₂ hb (abs_nonneg _) hM₁
      _ = M₁ * K₂ * d := by ring
  linarith

private lemma hasDerivAt_piecewise_nonneg {f g f' g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : f 0 = g 0) (hd0 : f' 0 = g' 0) (x : ℝ) :
    HasDerivAt (fun y ↦ if 0 ≤ y then g y else f y) (if 0 ≤ x then g' x else f' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [not_le.mpr hx, ↓reduceIte]
    exact (hf x).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with y hy; simp [not_le.mpr hy])
  · simp only [le_rfl, ↓reduceIte]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine ((hf 0).hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp [h0])).congr_deriv hd0
      rcases eq_or_lt_of_le (show y ≤ 0 from hy) with rfl | hlt
      · simp [h0]
      · simp [not_le.mpr hlt]
    · exact (hg 0).hasDerivWithinAt.congr
        (fun y hy ↦ by simp [show (0 : ℝ) ≤ y from hy]) (by simp)
  · simp only [hx.le, ↓reduceIte]
    exact (hg x).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with y hy; simp [hy.le])

private def smoothFloor (x : ℝ) : ℝ := if 0 ≤ x then x else x / Real.sqrt (1 + x ^ 2)

private def smoothFloor' (x : ℝ) : ℝ := if 0 ≤ x then 1 else 1 / Real.sqrt (1 + x ^ 2) ^ 3

private def smoothFloor'' (x : ℝ) : ℝ := if 0 ≤ x then 0 else -3 * x / Real.sqrt (1 + x ^ 2) ^ 5

private lemma one_le_sqrt_sq (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])

private lemma sqrt_sq_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  lt_of_lt_of_le zero_lt_one (one_le_sqrt_sq x)

private lemma neg_one_le_smoothFloor (x : ℝ) : -1 ≤ smoothFloor x := by
  unfold smoothFloor; split_ifs with hx
  · linarith
  · have hs := sqrt_sq_pos x
    rw [le_div_iff₀ hs]
    have hsq : (-x) ^ 2 ≤ Real.sqrt (1 + x ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [hs]

private lemma abs_smoothFloor'_le_one (x : ℝ) : |smoothFloor' x| ≤ 1 := by
  unfold smoothFloor'; split_ifs with hx
  · norm_num
  · have h3 : 1 ≤ Real.sqrt (1 + x ^ 2) ^ 3 := one_le_pow₀ (one_le_sqrt_sq x)
    rw [abs_of_pos (div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one h3)),
      div_le_one (lt_of_lt_of_le zero_lt_one h3)]
    exact h3

private lemma abs_smoothFloor''_le (x : ℝ) : |smoothFloor'' x| ≤ 3 := by
  unfold smoothFloor''; split_ifs with hx
  · norm_num
  · have hpos : 0 < Real.sqrt (1 + x ^ 2) ^ 5 := pow_pos (sqrt_sq_pos x) 5
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have habs : |x| ≤ Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hpow : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + x ^ 2) ^ 5 :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (one_le_sqrt_sq x) (by norm_num))
    linarith

private lemma hasDerivAt_sqrt_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
    ((hasDerivAt_pow 2 x).const_add (1 : ℝ)).congr_deriv (by ring)
  exact (h1.sqrt (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)).congr_deriv (by field_simp)

private lemma hasDerivAt_negBranch (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y / Real.sqrt (1 + y ^ 2)) (1 / Real.sqrt (1 + x ^ 2) ^ 3) x := by
  have hs := sqrt_sq_pos x
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  refine ((hasDerivAt_id x).div (hasDerivAt_sqrt_sq x) hs.ne').congr_deriv ?_
  dsimp only [id]; field_simp [hs.ne']; linarith [hsq]

private lemma hasDerivAt_negBranch' (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 / Real.sqrt (1 + y ^ 2) ^ 3)
      (-3 * x / Real.sqrt (1 + x ^ 2) ^ 5) x := by
  have hs := sqrt_sq_pos x
  refine ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_sqrt_sq x).pow 3)
    (pow_pos hs 3).ne').congr_deriv ?_
  simp only [Pi.pow_apply]; field_simp [hs.ne']; ring

private lemma hasDerivAt_negBranch'' (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -3 * y / Real.sqrt (1 + y ^ 2) ^ 5)
      (3 * (4 * x ^ 2 - 1) / Real.sqrt (1 + x ^ 2) ^ 7) x := by
  have hs := sqrt_sq_pos x
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hnum : HasDerivAt (fun y : ℝ ↦ -3 * y) (-3) x :=
    ((hasDerivAt_id x).const_mul (-3 : ℝ)).congr_deriv (mul_one _)
  refine (hnum.div ((hasDerivAt_sqrt_sq x).pow 5) (pow_pos hs 5).ne').congr_deriv ?_
  have h6 : Real.sqrt (1 + x ^ 2) ^ 6 = Real.sqrt (1 + x ^ 2) ^ 4 * (1 + x ^ 2) :=
    calc Real.sqrt (1 + x ^ 2) ^ 6
        = Real.sqrt (1 + x ^ 2) ^ 4 * Real.sqrt (1 + x ^ 2) ^ 2 := by ring
      _ = Real.sqrt (1 + x ^ 2) ^ 4 * (1 + x ^ 2) := by rw [hsq]
  simp only [Pi.pow_apply]; field_simp [hs.ne']; norm_num; linarith [h6]

private lemma hasDerivAt_smoothFloor (x : ℝ) : HasDerivAt smoothFloor (smoothFloor' x) x :=
  hasDerivAt_piecewise_nonneg hasDerivAt_negBranch hasDerivAt_id (by simp) (by simp) x

private lemma hasDerivAt_smoothFloor' (x : ℝ) : HasDerivAt smoothFloor' (smoothFloor'' x) x :=
  hasDerivAt_piecewise_nonneg hasDerivAt_negBranch' (fun y ↦ hasDerivAt_const y (1 : ℝ))
    (by simp) (by simp) x

private lemma abs_smoothFloor'_sub_le (x y : ℝ) :
    |smoothFloor' y - smoothFloor' x| ≤ 3 * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hasDerivAt_smoothFloor' z).hasDerivWithinAt)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using abs_smoothFloor''_le z)
      (mem_univ x) (mem_univ y)

private lemma abs_smoothFloor''_sub_le (x y : ℝ) :
    |smoothFloor'' y - smoothFloor'' x| ≤ 12 * |y - x| := by
  have hneg : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → |smoothFloor'' b - smoothFloor'' a| ≤ 12 * |b - a| := by
    intro a b ha hb
    have hEq : ∀ z ∈ Iic (0 : ℝ), smoothFloor'' z = -3 * z / Real.sqrt (1 + z ^ 2) ^ 5 := by
      intro z hz
      rcases eq_or_lt_of_le (show z ≤ 0 from hz) with rfl | hlt
      · simp [smoothFloor'']
      · simp [smoothFloor'', not_le.mpr hlt]
    have h1 := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 12)
      (f := fun z : ℝ ↦ -3 * z / Real.sqrt (1 + z ^ 2) ^ 5)
      (fun z _ ↦ (hasDerivAt_negBranch'' z).hasDerivWithinAt)
      (fun z _ ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (sqrt_sq_pos z) 7),
          div_le_iff₀ (pow_pos (sqrt_sq_pos z) 7)]
        have hsq : 1 + z ^ 2 ≤ Real.sqrt (1 + z ^ 2) ^ 7 :=
          (Real.sq_sqrt (by positivity)).symm.trans_le
            (pow_le_pow_right₀ (one_le_sqrt_sq z) (by norm_num))
        have hmid : |4 * z ^ 2 - 1| ≤ 4 * (1 + z ^ 2) := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
        have hnum : |3 * (4 * z ^ 2 - 1)| ≤ 12 * (1 + z ^ 2) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
        linarith) ha hb
    rw [← hEq b hb, ← hEq a ha, Real.norm_eq_abs, Real.norm_eq_abs] at h1; exact h1
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · simp [smoothFloor'', hx, hy]
  · have h0 := hneg 0 y le_rfl hy.le
    simp only [smoothFloor'', le_rfl, ↓reduceIte, sub_zero, hx] at h0 ⊢
    exact h0.trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_neg hy, abs_of_neg (by linarith)]; linarith) (by norm_num))
  · have h0 := hneg 0 x le_rfl hx.le
    simp only [smoothFloor'', le_rfl, ↓reduceIte, sub_zero, hy, zero_sub, abs_neg] at h0 ⊢
    exact h0.trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_neg hx, abs_of_nonneg (by linarith)]; linarith) (by norm_num))
  · exact hneg x y hx.le hy.le

private lemma continuous_smoothFloor'' : Continuous smoothFloor'' := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / 12, by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |smoothFloor'' y - smoothFloor'' x| ≤ 12 * |y - x| := abs_smoothFloor''_sub_le x y
    _ < 12 * (ε / 12) := mul_lt_mul_of_pos_left hy (by norm_num)
    _ = ε := by ring

/-! ### Private bounds for `fellerLaplaceSpaceTime` on $y \ge -1$ -/

private lemma abs_fellerLaplaceSpaceTime_le_exp {a c t lam r y : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hy : -1 ≤ y) :
    |fellerLaplaceSpaceTime a c t lam r y| ≤ Real.exp lam := by
  rw [abs_of_nonneg (fellerLaplaceSpaceTime_nonneg ha hlam hrt), fellerLaplaceSpaceTime_apply]
  have htr : 0 ≤ t - r := sub_nonneg.mpr hrt
  have hΦ := fellerLaplaceFactor_le_one ha hc htr hlam
  have hψ_nn := fellerLaplacePsi_nonneg ha htr hlam
  have hψ_le := fellerLaplacePsi_le ha htr hlam
  exact (mul_le_mul hΦ (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _)
    zero_le_one).trans_eq (one_mul _)

private lemma abs_deriv_time_le_of_neg_one_le {a c t lam r y : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hy : -1 ≤ y) :
    |deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u y) r| ≤
      ((a + c) * lam + a * lam ^ 2) * Real.exp lam := by
  rcases le_or_gt 0 y with hy0 | hy0
  · have h1 := abs_deriv_fellerLaplaceSpaceTime_time_le ha hc hlam hrt hy0
    nlinarith [Real.one_le_exp hlam, mul_nonneg (add_nonneg ha hc) hlam,
      mul_nonneg ha (sq_nonneg lam)]
  · rw [(hasDerivAt_fellerLaplaceSpaceTime_time ha hlam hrt).deriv, abs_mul]
    set ψ := fellerLaplacePsi a (t - r) lam
    have hψ_nn := fellerLaplacePsi_nonneg ha (sub_nonneg.mpr hrt) hlam
    have hψ_le := fellerLaplacePsi_le ha (sub_nonneg.mpr hrt) hlam
    have hcoeff : |c * ψ - a * y * ψ ^ 2| ≤ (a + c) * lam + a * lam ^ 2 := by
      have h1 := abs_sub (c * ψ) (a * y * ψ ^ 2)
      have h2 : |c * ψ| ≤ c * lam := by
        rw [abs_of_nonneg (mul_nonneg hc hψ_nn)]; exact mul_le_mul_of_nonneg_left hψ_le hc
      have h3 : |a * y * ψ ^ 2| ≤ a * lam ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (sq_nonneg ψ)]
        have hy1 : |y| ≤ 1 := by rw [abs_of_neg hy0]; linarith
        have hψ2 : ψ ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hψ_nn hψ_le 2
        calc a * |y| * ψ ^ 2 ≤ a * 1 * lam ^ 2 := by gcongr
          _ = a * lam ^ 2 := by ring
      nlinarith [mul_nonneg ha hlam]
    exact mul_le_mul hcoeff (abs_fellerLaplaceSpaceTime_le_exp ha hc hlam hrt hy)
      (abs_nonneg _) (by positivity)

private lemma hasDerivAt_fellerLaplaceSpaceTime_time_of_pos {a c t lam u y : ℝ}
    (hd : 0 < 1 + a * lam * (t - u)) :
    HasDerivAt (fun v ↦ fellerLaplaceSpaceTime a c t lam v y)
      ((c * fellerLaplacePsi a (t - u) lam - a * y * fellerLaplacePsi a (t - u) lam ^ 2) *
        fellerLaplaceSpaceTime a c t lam u y) u := by
  have hsub : HasDerivAt (fun v : ℝ ↦ t - v) (-1) u := (hasDerivAt_id u).const_sub t
  have hψu : HasDerivAt (fun v ↦ fellerLaplacePsi a (t - v) lam)
      (a * fellerLaplacePsi a (t - u) lam ^ 2) u :=
    ((hasDerivAt_fellerLaplacePsi (a := a) (h := t - u) (lam := lam) hd.ne').comp u
      hsub).congr_deriv (by ring)
  have hΦu : HasDerivAt (fun v ↦ fellerLaplaceFactor a c (t - v) lam)
      (c * fellerLaplacePsi a (t - u) lam * fellerLaplaceFactor a c (t - u) lam) u :=
    ((hasDerivAt_fellerLaplaceFactor (a := a) (c := c) (h := t - u) (lam := lam) hd).comp u
      hsub).congr_deriv (by ring)
  have hEu : HasDerivAt (fun v ↦ Real.exp (-fellerLaplacePsi a (t - v) lam * y))
      ((-a * y * fellerLaplacePsi a (t - u) lam ^ 2) *
        Real.exp (-fellerLaplacePsi a (t - u) lam * y)) u :=
    ((hψu.neg.mul_const y).exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hfun : (fun v ↦ fellerLaplaceSpaceTime a c t lam v y) =
      fun v ↦ fellerLaplaceFactor a c (t - v) lam *
        Real.exp (-fellerLaplacePsi a (t - v) lam * y) :=
    funext fun v ↦ fellerLaplaceSpaceTime_apply a c t lam v y
  rw [hfun, fellerLaplaceSpaceTime_apply]
  exact (hΦu.mul hEu).congr_deriv (by ring)

private lemma hasDerivAt_deriv_time_feller {a c t lam r y : ℝ}
    (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hrt : r ≤ t) :
    HasDerivAt (deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u y))
      ((c * (a + c) * fellerLaplacePsi a (t - r) lam ^ 2 -
          2 * a * (a + c) * y * fellerLaplacePsi a (t - r) lam ^ 3 +
          a ^ 2 * y ^ 2 * fellerLaplacePsi a (t - r) lam ^ 4) *
          fellerLaplaceSpaceTime a c t lam r y) r := by
  have hd_pos : 0 < 1 + a * lam * (t - r) := by nlinarith [sub_nonneg.mpr hrt, mul_nonneg ha hlam]
  have hψ : HasDerivAt (fun u ↦ fellerLaplacePsi a (t - u) lam)
      (a * fellerLaplacePsi a (t - r) lam ^ 2) r :=
    ((hasDerivAt_fellerLaplacePsi (a := a) (h := t - r) (lam := lam) hd_pos.ne').comp r
      ((hasDerivAt_id r).const_sub t)).congr_deriv (by ring)
  have hA : HasDerivAt
      (fun u ↦ c * fellerLaplacePsi a (t - u) lam - a * y * fellerLaplacePsi a (t - u) lam ^ 2)
      (c * (a * fellerLaplacePsi a (t - r) lam ^ 2) -
        a * y * (2 * fellerLaplacePsi a (t - r) lam * (a * fellerLaplacePsi a (t - r) lam ^ 2)))
      r :=
    ((hψ.const_mul c).sub ((hψ.pow 2).const_mul (a * y))).congr_deriv (by ring)
  have hprod := hA.mul (hasDerivAt_fellerLaplaceSpaceTime_time (c := c) (x := y) ha hlam hrt)
  have hopen : {u : ℝ | 0 < 1 + a * lam * (t - u)} ∈ 𝓝 r :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hd_pos
  refine (hprod.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [hopen] with u hu
  exact (hasDerivAt_fellerLaplaceSpaceTime_time_of_pos hu).deriv

private lemma abs_time_taylor_le_of_neg_one_le {a c t lam r₁ r₂ y : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hr : r₁ ≤ r₂) (hr₂t : r₂ ≤ t) (hy : -1 ≤ y) :
    |fellerLaplaceSpaceTime a c t lam r₂ y - fellerLaplaceSpaceTime a c t lam r₁ y -
        deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u y) r₁ * (r₂ - r₁)| ≤
      max (2 * (a + c) ^ 2 * lam ^ 2)
        ((c * (a + c) * lam ^ 2 + 2 * a * (a + c) * lam ^ 3 + a ^ 2 * lam ^ 4) * Real.exp lam) *
        (r₂ - r₁) ^ 2 := by
  rcases le_or_gt 0 y with hy0 | hy0
  · exact (abs_fellerLaplaceSpaceTime_time_taylor_le ha hc hlam hr hr₂t hy0).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · set Mneg := (c * (a + c) * lam ^ 2 + 2 * a * (a + c) * lam ^ 3 + a ^ 2 * lam ^ 4) *
      Real.exp lam
    have hbd := abs_taylor_order2_le (M := Mneg) (by positivity)
      (f := fun u ↦ fellerLaplaceSpaceTime a c t lam u y)
      (f' := deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u y))
      (f'' := fun u ↦ (c * (a + c) * fellerLaplacePsi a (t - u) lam ^ 2 -
        2 * a * (a + c) * y * fellerLaplacePsi a (t - u) lam ^ 3 +
        a ^ 2 * y ^ 2 * fellerLaplacePsi a (t - u) lam ^ 4) *
        fellerLaplaceSpaceTime a c t lam u y) (x := r₁) (y := r₂)
      (fun u hu ↦ by
        rw [uIcc_of_le hr] at hu
        have h := hasDerivAt_fellerLaplaceSpaceTime_time (c := c) (x := y) ha hlam
          (hu.2.trans hr₂t)
        rw [h.deriv]; exact h)
      (fun u hu ↦ by
        rw [uIcc_of_le hr] at hu; exact hasDerivAt_deriv_time_feller ha hlam (hu.2.trans hr₂t))
      (fun u hu ↦ by
        rw [uIcc_of_le hr] at hu
        have hut : u ≤ t := hu.2.trans hr₂t
        set ψ := fellerLaplacePsi a (t - u) lam
        have hψ_nn := fellerLaplacePsi_nonneg ha (sub_nonneg.mpr hut) hlam
        have hψ_le := fellerLaplacePsi_le ha (sub_nonneg.mpr hut) hlam
        have hy1 : |y| ≤ 1 := by rw [abs_of_neg hy0]; linarith
        have hy2 : y ^ 2 ≤ 1 := by nlinarith
        rw [abs_mul]
        have hpoly : |c * (a + c) * ψ ^ 2 - 2 * a * (a + c) * y * ψ ^ 3 + a ^ 2 * y ^ 2 * ψ ^ 4| ≤
            c * (a + c) * lam ^ 2 + 2 * a * (a + c) * lam ^ 3 + a ^ 2 * lam ^ 4 := by
          have ht1 := abs_add_le (c * (a + c) * ψ ^ 2 - 2 * a * (a + c) * y * ψ ^ 3)
            (a ^ 2 * y ^ 2 * ψ ^ 4)
          have ht2 := abs_sub (c * (a + c) * ψ ^ 2) (2 * a * (a + c) * y * ψ ^ 3)
          have hb1 : |c * (a + c) * ψ ^ 2| ≤ c * (a + c) * lam ^ 2 := by
            rw [abs_of_nonneg (by positivity)]
            have := pow_le_pow_left₀ hψ_nn hψ_le 2; gcongr
          have hb2 : |2 * a * (a + c) * y * ψ ^ 3| ≤ 2 * a * (a + c) * lam ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a * (a + c)),
              abs_of_nonneg (pow_nonneg hψ_nn 3)]
            have := pow_le_pow_left₀ hψ_nn hψ_le 3
            calc 2 * a * (a + c) * |y| * ψ ^ 3 ≤ 2 * a * (a + c) * 1 * lam ^ 3 := by gcongr
              _ = 2 * a * (a + c) * lam ^ 3 := by ring
          have hb3 : |a ^ 2 * y ^ 2 * ψ ^ 4| ≤ a ^ 2 * lam ^ 4 := by
            rw [abs_of_nonneg (by positivity)]
            have := pow_le_pow_left₀ hψ_nn hψ_le 4
            calc a ^ 2 * y ^ 2 * ψ ^ 4 ≤ a ^ 2 * 1 * lam ^ 4 := by gcongr
              _ = a ^ 2 * lam ^ 4 := by ring
          linarith
        exact mul_le_mul hpoly (abs_fellerLaplaceSpaceTime_le_exp ha hc hlam hut hy)
          (abs_nonneg _) (by positivity))
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

private lemma continuousOn_fellerLaplacePsi {a lam u : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) (s : ℝ) :
    ContinuousOn (fun r : ℝ ↦ fellerLaplacePsi a (u - r) lam) (Icc s u) := by
  rw [show (fun r : ℝ ↦ fellerLaplacePsi a (u - r) lam) = fun r ↦ lam / (1 + a * lam * (u - r))
    from funext fun r ↦ fellerLaplacePsi_apply a (u - r) lam]
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun r hr ↦ ?_
  linarith [mul_nonneg (mul_nonneg ha hlam) (sub_nonneg.mpr hr.2)]

private lemma continuousOn_fellerLaplaceFactor {a c lam u : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (s : ℝ) :
    ContinuousOn (fun r : ℝ ↦ fellerLaplaceFactor a c (u - r) lam) (Icc s u) := by
  by_cases ha0 : a = 0
  · rw [show (fun r : ℝ ↦ fellerLaplaceFactor a c (u - r) lam) =
      fun r ↦ Real.exp (-c * lam * (u - r)) from funext fun r ↦ by
        simp [fellerLaplaceFactor_apply, ha0]]
    fun_prop
  · rw [show (fun r : ℝ ↦ fellerLaplaceFactor a c (u - r) lam) =
      fun r ↦ (1 + a * lam * (u - r)) ^ (-(c / a)) from funext fun r ↦ by
        simp [fellerLaplaceFactor_apply, ha0]]
    refine ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl ?_
    linarith [mul_nonneg (mul_nonneg ha hlam) (sub_nonneg.mpr hr.2)]

/-! ### Set-integral Laplace martingale identity -/

/-- **Set-integral Feller Laplace martingale identity**: if $X$ is a nonnegative continuous
$L^2$ Itô solution of $dX_t = c\,dt + \sqrt{2 a X_t^+}\,dW_t$ ($a, c \ge 0$), then for every
$s \le u$, $\lambda > 0$, and $A \in \mathcal{F}_s$,
$$\int_A e^{-\lambda X_u}\,dP
  = \Phi_{a,c}(u - s, \lambda) \int_A e^{-\psi_a(u - s, \lambda) X_s}\,dP.$$ -/
theorem setIntegral_fellerLaplace_eq_of_isL2ItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsL2ItoProcess ℱ W P X (fun _ _ ↦ c)
      (fun t ω ↦ Real.sqrt (2 * a * max (X t ω) 0)))
    (hnn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω)
    {s u : ℝ≥0} (hsu : s ≤ u) {lam : ℝ} (hlam : 0 < lam)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, Real.exp (-lam * X u ω) ∂P =
      fellerLaplaceFactor a c ((u : ℝ) - s) lam *
        ∫ ω in A, Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) lam * X s ω) ∂P := by
  let ψ : ℝ → ℝ := fun r ↦ fellerLaplacePsi a ((u : ℝ) - r) lam
  let G : ℝ → ℝ → ℝ := fun r y ↦ fellerLaplaceSpaceTime a c (u : ℝ) lam r y
  let F : ℝ → ℝ → ℝ := fun r x ↦ G r (smoothFloor x)
  let Ft : ℝ → ℝ → ℝ := fun r x ↦
    (c * ψ r - a * smoothFloor x * ψ r ^ 2) * G r (smoothFloor x)
  let Fx : ℝ → ℝ → ℝ := fun r x ↦ -ψ r * G r (smoothFloor x) * smoothFloor' x
  let Fxx : ℝ → ℝ → ℝ := fun r x ↦
    ψ r ^ 2 * G r (smoothFloor x) * smoothFloor' x ^ 2 -
      ψ r * G r (smoothFloor x) * smoothFloor'' x
  have hsu' : (s : ℝ) ≤ (u : ℝ) := NNReal.coe_le_coe.mpr hsu
  have hψ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.1) (Icc (s : ℝ) u ×ˢ Set.univ) :=
    (continuousOn_fellerLaplacePsi ha hlam.le (s : ℝ)).comp continuousOn_fst fun _ hp ↦ hp.1
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fellerLaplaceFactor a c ((u : ℝ) - p.1) lam)
      (Icc (s : ℝ) u ×ˢ Set.univ) :=
    (continuousOn_fellerLaplaceFactor ha hlam.le (s : ℝ)).comp continuousOn_fst fun _ hp ↦ hp.1
  have hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ smoothFloor p.2) (Icc (s : ℝ) u ×ˢ Set.univ) :=
    ((continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothFloor x).continuousAt).comp
      continuous_snd).continuousOn
  have hρ'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ smoothFloor' p.2) (Icc (s : ℝ) u ×ˢ Set.univ) :=
    ((continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothFloor' x).continuousAt).comp
      continuous_snd).continuousOn
  have hρ''_cont : ContinuousOn (fun p : ℝ × ℝ ↦ smoothFloor'' p.2) (Icc (s : ℝ) u ×ˢ Set.univ) :=
    (continuous_smoothFloor''.comp continuous_snd).continuousOn
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (s : ℝ) u ×ˢ Set.univ) := by
    rw [show Function.uncurry F = fun p : ℝ × ℝ ↦
        fellerLaplaceFactor a c ((u : ℝ) - p.1) lam * Real.exp (-ψ p.1 * smoothFloor p.2)
      from funext fun p ↦ fellerLaplaceSpaceTime_apply a c (u : ℝ) lam p.1 (smoothFloor p.2)]
    exact hΦ_cont.mul (Real.continuous_exp.comp_continuousOn (hψ_cont.neg.mul hρ_cont))
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc (s : ℝ) u ×ˢ Set.univ) :=
    ((continuousOn_const.mul hψ_cont).sub
      ((continuousOn_const.mul hρ_cont).mul (hψ_cont.pow 2))).mul hF_cont
  have hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc (s : ℝ) u ×ˢ Set.univ) :=
    (hψ_cont.neg.mul hF_cont).mul hρ'_cont
  have hFxx_cont : ContinuousOn (Function.uncurry Fxx) (Icc (s : ℝ) u ×ˢ Set.univ) :=
    (((hψ_cont.pow 2).mul hF_cont).mul (hρ'_cont.pow 2)).sub
      ((hψ_cont.mul hF_cont).mul hρ''_cont)
  have hFt_eq : ∀ r ∈ Icc (s : ℝ) u, ∀ x, Ft r x = deriv (fun v ↦ G v (smoothFloor x)) r :=
    fun r hr x ↦ ((hasDerivAt_fellerLaplaceSpaceTime_time ha hlam.le hr.2).deriv).symm
  have hFx_deriv : ∀ r x, HasDerivAt (F r) (Fx r x) x := fun r x ↦
    (hasDerivAt_fellerLaplaceSpaceTime_space a c (u : ℝ) lam r (smoothFloor x)).comp
      x (hasDerivAt_smoothFloor x)
  have hFxx_deriv : ∀ r x, HasDerivAt (Fx r) (Fxx r x) x := fun r x ↦
    (((hFx_deriv r x).const_mul (-ψ r)).mul (hasDerivAt_smoothFloor' x)).congr_deriv
      (by dsimp [Fx, Fxx, G, ψ]; ring)
  set M := (1 + (a + c) * lam + a * lam ^ 2 + 4 * lam + lam ^ 2) * Real.exp lam
  have hG_bdd : ∀ r ∈ Icc (s : ℝ) u, ∀ x, |F r x| ≤ Real.exp lam := fun r hr x ↦
    abs_fellerLaplaceSpaceTime_le_exp ha hc hlam.le hr.2 (neg_one_le_smoothFloor x)
  have hFx_tight : ∀ r ∈ Icc (s : ℝ) u, ∀ x, |Fx r x| ≤ lam * Real.exp lam := fun r hr x ↦ by
    have hψ_nn := fellerLaplacePsi_nonneg ha (sub_nonneg.mpr hr.2) hlam.le
    have hψ_le := fellerLaplacePsi_le ha (sub_nonneg.mpr hr.2) hlam.le
    dsimp [Fx]; rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hψ_nn]
    calc ψ r * |G r (smoothFloor x)| * |smoothFloor' x|
        ≤ lam * Real.exp lam * 1 := by
          gcongr
          · exact hG_bdd r hr x
          · exact abs_smoothFloor'_le_one x
      _ = lam * Real.exp lam := mul_one _
  have hFxx_tight : ∀ r ∈ Icc (s : ℝ) u, ∀ x, |Fxx r x| ≤ (lam ^ 2 + 3 * lam) * Real.exp lam :=
    fun r hr x ↦ by
      have hψ_nn := fellerLaplacePsi_nonneg ha (sub_nonneg.mpr hr.2) hlam.le
      have hψ_le := fellerLaplacePsi_le ha (sub_nonneg.mpr hr.2) hlam.le
      have hψ2 : ψ r ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hψ_nn hψ_le 2
      have hρ'2 : smoothFloor' x ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_smoothFloor'_le_one x, abs_nonneg (smoothFloor' x)]
      dsimp [Fxx]
      have ht := abs_sub (ψ r ^ 2 * G r (smoothFloor x) * smoothFloor' x ^ 2)
        (ψ r * G r (smoothFloor x) * smoothFloor'' x)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ r)),
        abs_of_nonneg (sq_nonneg (smoothFloor' x)), abs_of_nonneg hψ_nn] at ht
      have h1 : ψ r ^ 2 * |G r (smoothFloor x)| * smoothFloor' x ^ 2 ≤ lam ^ 2 * Real.exp lam :=
        (by gcongr; exact hG_bdd r hr x : _ ≤ lam ^ 2 * Real.exp lam * 1).trans_eq (mul_one _)
      have h2 : ψ r * |G r (smoothFloor x)| * |smoothFloor'' x| ≤ 3 * lam * Real.exp lam := by
        have hmul : ψ r * |G r (smoothFloor x)| * |smoothFloor'' x| ≤ lam * Real.exp lam * 3 := by
          gcongr
          · exact hG_bdd r hr x
          · exact abs_smoothFloor''_le x
        linarith
      linarith
  have hF_bdd : ∀ r ∈ Icc (s : ℝ) u, ∀ x, |F r x| ≤ M := fun r hr x ↦ by
    have := hG_bdd r hr x; have := Real.exp_pos lam
    have : 0 ≤ (a + c) * lam + a * lam ^ 2 + 4 * lam + lam ^ 2 := by positivity
    nlinarith
  have hFt_bdd : ∀ r ∈ Icc (s : ℝ) u, ∀ x, |Ft r x| ≤ M := fun r hr x ↦ by
    rw [hFt_eq r hr x]
    have := abs_deriv_time_le_of_neg_one_le ha hc hlam.le hr.2 (neg_one_le_smoothFloor x)
    have := Real.exp_pos lam; have : 0 ≤ 1 + 4 * lam + lam ^ 2 := by positivity
    nlinarith
  have hFx_bdd : ∀ r ∈ Icc (s : ℝ) u, ∀ x, |Fx r x| ≤ M := fun r hr x ↦ by
    have := hFx_tight r hr x; have := Real.exp_pos lam
    have : 0 ≤ 1 + (a + c) * lam + a * lam ^ 2 + 3 * lam + lam ^ 2 := by positivity
    nlinarith
  have hFxx_bdd : ∀ r ∈ Icc (s : ℝ) u, ∀ x, |Fxx r x| ≤ M := fun r hr x ↦ by
    have := hFxx_tight r hr x; have := Real.exp_pos lam
    have : 0 ≤ 1 + (a + c) * lam + a * lam ^ 2 + lam := by positivity
    nlinarith
  set Ct := max (2 * (a + c) ^ 2 * lam ^ 2)
    ((c * (a + c) * lam ^ 2 + 2 * a * (a + c) * lam ^ 3 + a ^ 2 * lam ^ 4) * Real.exp lam)
  have hTaylor_t : ∀ r₁ ∈ Icc (s : ℝ) u, ∀ r₂ ∈ Icc (s : ℝ) u, r₁ ≤ r₂ → ∀ x,
      |F r₂ x - F r₁ x - Ft r₁ x * (r₂ - r₁)| ≤ Ct * (r₂ - r₁) ^ 2 := fun r₁ hr₁ r₂ hr₂ h12 x ↦ by
    rw [hFt_eq r₁ hr₁ x]
    exact abs_time_taylor_le_of_neg_one_le ha hc hlam.le h12 hr₂.2 (neg_one_le_smoothFloor x)
  set C₂ := (3 / 2 : ℝ) * (lam ^ 2 + 3 * lam) * Real.exp lam
  set C₃ := (lam ^ 3 + 9 * lam ^ 2 + 12 * lam) * Real.exp lam
  have hFxx_lip : ∀ r ∈ Icc (s : ℝ) u, ∀ x z, |Fxx r z - Fxx r x| ≤ C₃ * |z - x| := by
    intro r hr x z
    have hψ_nn := fellerLaplacePsi_nonneg ha (sub_nonneg.mpr hr.2) hlam.le
    have hψ_le := fellerLaplacePsi_le ha (sub_nonneg.mpr hr.2) hlam.le
    have hF_lip : |F r z - F r x| ≤ lam * Real.exp lam * |z - x| := by
      simpa only [Real.norm_eq_abs] using
        (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w _ ↦ (hFx_deriv r w).hasDerivWithinAt)
          (fun w _ ↦ by simpa only [Real.norm_eq_abs] using hFx_tight r hr w)
          (mem_univ x) (mem_univ z)
    have hsq_lip : |smoothFloor' z ^ 2 - smoothFloor' x ^ 2| ≤ 6 * |z - x| := by
      rw [show smoothFloor' z ^ 2 - smoothFloor' x ^ 2 =
        (smoothFloor' z + smoothFloor' x) * (smoothFloor' z - smoothFloor' x) by ring, abs_mul]
      have hsum : |smoothFloor' z + smoothFloor' x| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [abs_smoothFloor'_le_one z, abs_smoothFloor'_le_one x])
      exact (mul_le_mul hsum (abs_smoothFloor'_sub_le x z) (abs_nonneg _)
        (by norm_num)).trans_eq (by ring)
    have hρ'2 : |smoothFloor' z ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_smoothFloor'_le_one z, abs_nonneg (smoothFloor' z)]
    have hterm1 := abs_mul_sub_mul_le (by positivity) (Real.exp_nonneg _) (abs_nonneg (z - x))
      hF_lip (hG_bdd r hr x) hsq_lip hρ'2
    have hterm2 := abs_mul_sub_mul_le (by positivity) (Real.exp_nonneg _) (abs_nonneg (z - x))
      hF_lip (hG_bdd r hr x) (abs_smoothFloor''_sub_le x z) (abs_smoothFloor''_le z)
    have hrew : Fxx r z - Fxx r x =
        ψ r ^ 2 * (F r z * smoothFloor' z ^ 2 - F r x * smoothFloor' x ^ 2) -
          ψ r * (F r z * smoothFloor'' z - F r x * smoothFloor'' x) := by
      dsimp [Fxx, F]; ring
    rw [hrew]
    have ht := abs_sub (ψ r ^ 2 * (F r z * smoothFloor' z ^ 2 - F r x * smoothFloor' x ^ 2))
      (ψ r * (F r z * smoothFloor'' z - F r x * smoothFloor'' x))
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ r)), abs_of_nonneg hψ_nn] at ht
    have hp1 := mul_le_mul (pow_le_pow_left₀ hψ_nn hψ_le 2) hterm1 (abs_nonneg _) (sq_nonneg lam)
    have hp2 := mul_le_mul hψ_le hterm2 (abs_nonneg _) hlam.le
    dsimp [C₃]; linarith
  have hTaylor_x : ∀ r ∈ Icc (s : ℝ) u, ∀ x y,
      |F r y - F r x - Fx r x * (y - x) - (1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2| ≤
        min (C₂ * (y - x) ^ 2) (C₃ * |y - x| ^ 3) := by
    intro r hr x y
    refine le_min ?_ ?_
    · have h2 := abs_taylor_order2_le (by positivity : 0 ≤ (lam ^ 2 + 3 * lam) * Real.exp lam)
        (fun z _ ↦ hFx_deriv r z) (fun z _ ↦ hFxx_deriv r z)
        (fun z _ ↦ hFxx_tight r hr z) (x := x) (y := y)
      have hterm : |(1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2| ≤
          (1 / 2 : ℝ) * ((lam ^ 2 + 3 * lam) * Real.exp lam) * (y - x) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg (y - x))]
        nlinarith [hFxx_tight r hr x, sq_nonneg (y - x)]
      have := abs_sub (F r y - F r x - Fx r x * (y - x)) ((1 / 2 : ℝ) * Fxx r x * (y - x) ^ 2)
      dsimp [C₂]; linarith
    · let h : ℝ → ℝ := fun z ↦
        F r z - F r x - Fx r x * (z - x) - (1 / 2 : ℝ) * Fxx r x * (z - x) ^ 2
      let h' : ℝ → ℝ := fun z ↦ Fx r z - Fx r x - Fxx r x * (z - x)
      have hh1 : ∀ z ∈ uIcc x y, HasDerivAt h (h' z) z := fun z _ ↦
        ((((hFx_deriv r z).sub_const (F r x)).sub
          (((hasDerivAt_id z).sub_const x).const_mul (Fx r x))).sub
          ((((hasDerivAt_id z).sub_const x).pow 2).const_mul
            ((1 / 2 : ℝ) * Fxx r x))).congr_deriv (by dsimp [h']; ring)
      have hh2 : ∀ z ∈ uIcc x y, HasDerivAt h' (Fxx r z - Fxx r x) z := fun z _ ↦
        (((hFxx_deriv r z).sub_const (Fx r x)).sub
          (((hasDerivAt_id z).sub_const x).const_mul (Fxx r x))).congr_deriv (by ring)
      have h3 := abs_taylor_order2_le (by positivity : 0 ≤ C₃ * |y - x|) hh1 hh2 fun z hz ↦
        (hFxx_lip r hr x z).trans (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIcc hz)
          (by positivity))
      have hhx : h x = 0 := by dsimp [h]; ring
      have hh'x : h' x = 0 := by dsimp [h']; ring
      rw [hhx, hh'x, sub_zero, zero_mul, sub_zero, mul_assoc, ← sq_abs (y - x),
        ← pow_succ'] at h3
      exact h3
  have hito := setIntegral_ito_spaceTime hX hsu hA hF_cont hFt_cont hFx_cont hFxx_cont
    hF_bdd hFt_bdd hFx_bdd hFxx_bdd hTaylor_t hTaylor_x
  have hrhs_zero : ∫ r in (s : ℝ)..(u : ℝ),
      ∫ ω in A, (Ft r (X r.toNNReal ω) + Fx r (X r.toNNReal ω) * c +
        (1 / 2 : ℝ) * Fxx r (X r.toNNReal ω) *
          Real.sqrt (2 * a * max (X r.toNNReal ω) 0) ^ 2) ∂P = 0 := by
    rw [intervalIntegral.integral_congr fun r hr ↦ ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le hsu'] at hr
    have hae : ∀ᵐ ω ∂(P.restrict A),
        Ft r (X r.toNNReal ω) + Fx r (X r.toNNReal ω) * c +
          (1 / 2 : ℝ) * Fxx r (X r.toNNReal ω) *
            Real.sqrt (2 * a * max (X r.toNNReal ω) 0) ^ 2 = 0 := by
      filter_upwards [ae_restrict_of_ae hnn] with ω hω
      have hx0 : 0 ≤ X r.toNNReal ω := hω r.toNNReal
      have hpde := fellerLaplaceSpaceTime_pde (a := a) (c := c) (t := (u : ℝ)) (lam := lam)
        (r := r) (x := X r.toNNReal ω) ha hlam.le hr.2
      rw [(hasDerivAt_fellerLaplaceSpaceTime_time ha hlam.le hr.2).deriv,
        (hasDerivAt_fellerLaplaceSpaceTime_space a c (u : ℝ) lam r (X r.toNNReal ω)).deriv,
        (hasDerivAt_deriv_fellerLaplaceSpaceTime_space a c (u : ℝ) lam r (X r.toNNReal ω)).deriv]
        at hpde
      rw [max_eq_left hx0, Real.sq_sqrt (by positivity)]
      dsimp [Ft, Fx, Fxx, G, ψ]
      simp only [smoothFloor, smoothFloor', smoothFloor'', hx0, ↓reduceIte]
      linarith
    rw [integral_congr_ae hae, integral_zero]
  rw [hrhs_zero, sub_eq_zero] at hito
  have hL : ∫ ω in A, F (u : ℝ) (X u ω) ∂P = ∫ ω in A, Real.exp (-lam * X u ω) ∂P :=
    integral_congr_ae (by
      filter_upwards [ae_restrict_of_ae hnn] with ω hω
      simp [F, G, smoothFloor, hω u])
  have hR : ∫ ω in A, F (s : ℝ) (X s ω) ∂P =
      fellerLaplaceFactor a c ((u : ℝ) - s) lam *
        ∫ ω in A, Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) lam * X s ω) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hnn] with ω hω
    simp [F, G, smoothFloor, hω s, fellerLaplaceSpaceTime_apply]
  rw [← hL, ← hR, hito]

/-! ### Finite-dimensional exponential martingale identity -/

private lemma sum_indicator_floor_div {N : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (∑ k : Fin (N + 1),
      if ((k : ℝ) + 1) / ((N : ℝ) + 1) ≤ y then (1 : ℝ) else 0) / ((N : ℝ) + 1) =
      (⌊((N : ℝ) + 1) * y⌋₊ : ℝ) / ((N : ℝ) + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  congr 1
  have hiff : ∀ k : Fin (N + 1),
      (((k : ℝ) + 1) / ((N : ℝ) + 1) ≤ y) ↔ (k : ℕ) < ⌊((N : ℝ) + 1) * y⌋₊ := fun k ↦ by
    rw [div_le_iff₀ hNpos, mul_comm y, ← Nat.cast_add_one,
      ← Nat.le_floor_iff (mul_nonneg hNpos.le hy0), Nat.add_one_le_iff]
  simp_rw [hiff, Finset.sum_boole]
  have hm_le : ⌊((N : ℝ) + 1) * y⌋₊ ≤ N + 1 :=
    Nat.lt_succ_iff.mp ((Nat.floor_lt' (by positivity)).mpr (by push_cast; nlinarith))
  have hcard : (Finset.univ.filter fun k : Fin (N + 1) ↦ (k : ℕ) < ⌊((N : ℝ) + 1) * y⌋₊).card =
      ⌊((N : ℝ) + 1) * y⌋₊ := by
    have hbij : (Finset.univ.filter fun k : Fin (N + 1) ↦ (k : ℕ) < ⌊((N : ℝ) + 1) * y⌋₊).card =
        (Finset.range ⌊((N : ℝ) + 1) * y⌋₊).card :=
      Finset.card_bij (fun k _ ↦ (k : ℕ))
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hm_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  exact_mod_cast hcard

/-- **Finite-dimensional Feller exponential martingale identity**: for a nonnegative continuous
$L^2$ Itô solution of $dX_t = c\,dt + \sqrt{2 a X_t^+}\,dW_t$ ($a, c \ge 0$), every finite past
grid $t_1, \dots, t_r \le s \le u$, nonnegative weights $m_i \ge 0$, and $\lambda > 0$ satisfy
$$\mathbb{E}\!\left[e^{-\sum_i m_i X_{t_i}} e^{-\lambda X_u}\right]
  = \Phi_{a,c}(u - s, \lambda)\,
    \mathbb{E}\!\left[e^{-\sum_i m_i X_{t_i}} e^{-\psi_a(u - s, \lambda) X_s}\right].$$ -/
theorem fellerExpIdentity_of_isL2ItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsL2ItoProcess ℱ W P X (fun _ _ ↦ c)
      (fun t ω ↦ Real.sqrt (2 * a * max (X t ω) 0)))
    (hnn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω)
    (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (hsu : s ≤ u) (lam : ℝ) (hlam : 0 < lam)
    (m : Fin r → ℝ) (hti : ∀ i, t i ≤ s) (hm : ∀ i, 0 ≤ m i) :
    ∫ ω, Real.exp (- ∑ i, m i * X (t i) ω) * Real.exp (-lam * X u ω) ∂P =
      fellerLaplaceFactor a c ((u : ℝ) - s) lam *
        ∫ ω, Real.exp (- ∑ i, m i * X (t i) ω) *
          Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) lam * X s ω) ∂P := by
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isFilteredPreBrownian hX.isFilteredPreBrownian
  set ψ := fellerLaplacePsi a ((u : ℝ) - s) lam
  set Φ := fellerLaplaceFactor a c ((u : ℝ) - s) lam
  have hψ_nn := fellerLaplacePsi_nonneg ha (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu)) hlam.le
  let g : Ω → ℝ := fun ω ↦ min (Real.exp (- ∑ i, m i * X (t i) ω)) 1
  let Y : ℝ → ℝ≥0 → Ω → ℝ := fun θ v ω ↦ Real.exp (-θ * max (X v ω) 0)
  have hX_meas : ∀ v : ℝ≥0, Measurable[ℱ v] (X v) := fun v ↦
    (hX.isStronglyPredictable_X.stronglyAdapted v).measurable
  have hg_meas : Measurable[ℱ s] g :=
    (Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hX_meas (t i)).mono (ℱ.mono (hti i)) le_rfl).const_mul (m i)).neg).min measurable_const
  have hY_meas : ∀ θ v, Measurable (Y θ v) := fun θ v ↦
    Real.continuous_exp.measurable.comp
      ((((hX_meas v).mono (ℱ.le v) le_rfl).max measurable_const).const_mul (-θ))
  have hY_bdd : ∀ {θ : ℝ}, 0 ≤ θ → ∀ v ω, 0 ≤ Y θ v ω ∧ Y θ v ω ≤ 1 := fun hθ v ω ↦
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (X v ω) 0])⟩
  have hg_bdd : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1 := fun ω ↦
    ⟨le_min (Real.exp_nonneg _) zero_le_one, min_le_right _ _⟩
  let A : (N : ℕ) → Fin (N + 1) → Set Ω :=
    fun N k ↦ {ω | ((k : ℝ) + 1) / ((N : ℝ) + 1) ≤ g ω}
  have hA_meas : ∀ N k, MeasurableSet[ℱ s] (A N k) := fun N k ↦ hg_meas measurableSet_Ici
  let gN : ℕ → Ω → ℝ := fun N ω ↦
    (∑ k : Fin (N + 1), (A N k).indicator (fun _ ↦ (1 : ℝ)) ω) / ((N : ℝ) + 1)
  have hgN_eq : ∀ N ω, gN N ω = (⌊((N : ℝ) + 1) * g ω⌋₊ : ℝ) / ((N : ℝ) + 1) := fun N ω ↦ by
    simpa only [gN, Set.indicator_apply, Set.mem_ofPred_eq, A] using
      sum_indicator_floor_div (hg_bdd ω).1 (hg_bdd ω).2
  have hgN_bdd : ∀ N ω, 0 ≤ gN N ω ∧ gN N ω ≤ 1 := fun N ω ↦ by
    rw [hgN_eq N ω]
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    exact ⟨by positivity, (div_le_one hNpos).mpr
      ((Nat.floor_le (mul_nonneg hNpos.le (hg_bdd ω).1)).trans (by nlinarith [(hg_bdd ω).2]))⟩
  have hgN_meas : ∀ N, Measurable (gN N) := fun N ↦
    (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.indicator (ℱ.le s _ (hA_meas N k))).div_const _
  have hgN_tendsto : ∀ ω, Tendsto (fun N ↦ gN N ω) atTop (𝓝 (g ω)) := fun ω ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, hgN_eq N ω]
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hfl1 := Nat.floor_le (mul_nonneg hNpos.le (hg_bdd ω).1)
    have hfl2 := Nat.lt_floor_add_one (((N : ℝ) + 1) * g ω)
    have hinv : (1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) = 1 := div_mul_cancel₀ 1 hNpos.ne'
    have hsub : |(⌊((N : ℝ) + 1) * g ω⌋₊ : ℝ) / ((N : ℝ) + 1) - g ω| ≤ 1 / ((N : ℝ) + 1) := by
      rw [abs_le]
      exact ⟨by rw [le_sub_iff_add_le, le_div_iff₀ hNpos]; linarith,
        by rw [sub_le_iff_le_add, div_le_iff₀ hNpos]; linarith⟩
    have hlt : 1 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hNpos]
      have h1 : 1 < ε * (M : ℝ) := by have := (div_lt_iff₀ hε).mp hM; linarith
      nlinarith [show (M : ℝ) ≤ (N : ℝ) from Nat.cast_le.mpr hN]
    exact lt_of_le_of_lt hsub hlt
  have hInt_ind : ∀ (θ : ℝ), 0 ≤ θ → ∀ (v : ℝ≥0) (N : ℕ) (k : Fin (N + 1)),
      Integrable (fun ω ↦ (A N k).indicator (fun _ ↦ (1 : ℝ)) ω * Y θ v ω) P :=
    fun θ hθ v N k ↦ Integrable.of_bound
      ((measurable_const.indicator (ℱ.le s _ (hA_meas N k))).mul (hY_meas θ v)).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |(A N k).indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
          by_cases hω : ω ∈ A N k <;> simp [hω]
        have h2 : |Y θ v ω| ≤ 1 := by rw [abs_of_nonneg (hY_bdd hθ v ω).1]; exact (hY_bdd hθ v ω).2
        nlinarith [abs_nonneg ((A N k).indicator (fun _ ↦ (1 : ℝ)) ω)])
  have hind_eq : ∀ (θ : ℝ) (v : ℝ≥0) (N : ℕ) (k : Fin (N + 1)),
      ∫ ω, (A N k).indicator (fun _ ↦ (1 : ℝ)) ω * Y θ v ω ∂P =
        ∫ ω in A N k, Real.exp (-θ * X v ω) ∂P := fun θ v N k ↦ by
    rw [show (fun ω ↦ (A N k).indicator (fun _ ↦ (1 : ℝ)) ω * Y θ v ω) = (A N k).indicator (Y θ v)
      from funext fun ω ↦ by by_cases hω : ω ∈ A N k <;> simp [hω],
      integral_indicator (ℱ.le s _ (hA_meas N k))]
    exact integral_congr_ae (by
      filter_upwards [ae_restrict_of_ae hnn] with ω hω; simp [Y, max_eq_left (hω v)])
  have hstep : ∀ N : ℕ, ∫ ω, gN N ω * Y lam u ω ∂P = Φ * ∫ ω, gN N ω * Y ψ s ω ∂P := fun N ↦ by
    have hsum : ∀ (θ : ℝ) (v : ℝ≥0), (fun ω ↦ gN N ω * Y θ v ω) = fun ω ↦
        (((N : ℝ) + 1)⁻¹) * ∑ k : Fin (N + 1),
          ((A N k).indicator (fun _ ↦ (1 : ℝ)) ω * Y θ v ω) := fun θ v ↦ funext fun ω ↦ by
      dsimp [gN]; rw [div_eq_inv_mul, mul_assoc, Finset.sum_mul]
    rw [hsum lam u, hsum ψ s, integral_const_mul, integral_const_mul,
      integral_finset_sum_real _ (fun k _ ↦ hInt_ind lam hlam.le u N k),
      integral_finset_sum_real _ (fun k _ ↦ hInt_ind ψ hψ_nn s N k)]
    simp_rw [hind_eq]
    have hpiece : ∀ k : Fin (N + 1), ∫ ω in A N k, Real.exp (-lam * X u ω) ∂P =
        Φ * ∫ ω in A N k, Real.exp (-ψ * X s ω) ∂P := fun k ↦
      setIntegral_fellerLaplace_eq_of_isL2ItoProcess ha hc hX hnn hsu hlam (hA_meas N k)
    simp_rw [hpiece, ← Finset.mul_sum]; ring
  have hLim : ∀ (θ : ℝ), 0 ≤ θ → ∀ (v : ℝ≥0),
      Tendsto (fun N ↦ ∫ ω, gN N ω * Y θ v ω ∂P) atTop (𝓝 (∫ ω, g ω * Y θ v ω ∂P)) :=
    fun θ hθ v ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ ((hgN_meas N).mul (hY_meas θ v)).aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgN_bdd N ω).1 (hY_bdd hθ v ω).1)]
        exact (mul_le_mul (hgN_bdd N ω).2 (hY_bdd hθ v ω).2 (hY_bdd hθ v ω).1 zero_le_one).trans_eq
          (one_mul 1))
      (.of_forall fun ω ↦ (hgN_tendsto ω).mul tendsto_const_nhds)
  have hlim_eq : ∫ ω, g ω * Y lam u ω ∂P = Φ * ∫ ω, g ω * Y ψ s ω ∂P :=
    tendsto_nhds_unique (hLim lam hlam.le u)
      (by simpa only [← hstep] using (tendsto_const_nhds (x := Φ)).mul (hLim ψ hψ_nn s))
  have hcongr : ∀ (θ : ℝ) (v : ℝ≥0), ∫ ω, g ω * Y θ v ω ∂P =
      ∫ ω, Real.exp (- ∑ i, m i * X (t i) ω) * Real.exp (-θ * X v ω) ∂P := fun θ v ↦
    integral_congr_ae (by
      filter_upwards [hnn] with ω hω
      have hexp : Real.exp (- ∑ i, m i * X (t i) ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hm i) (hω (t i))))
      simp [g, Y, min_eq_left hexp, max_eq_left (hω v)])
  rw [← hcongr lam u, ← hcongr ψ s, hlim_eq]

/-! ### Canonical measurable `SkorokhodSpace ℝ` path realization -/

/-- Canonical measurable `SkorokhodSpace ℝ` path realization of a real-valued process $X$ on
$(\Omega, P)$: on the measurable complement of a measurable hull of
$\{\omega \mid \neg \mathrm{Continuous}(t \mapsto X_t(\omega))\}$, it embeds the continuous path
via `SkorokhodSpace.ofContinuous`, and outside that set it takes the zero path `0`. -/
def toSkorokhodOfContinuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : SkorokhodSpace ℝ := by
  classical
  exact if h : ω ∈ (toMeasurable P {ω | ¬ Continuous (fun t ↦ X t ω)})ᶜ then
    SkorokhodSpace.ofContinuous
      ⟨fun t ↦ X t ω, by by_contra hnc; exact h (subset_toMeasurable P _ hnc)⟩
  else 0

/-- On the good measurable set, `toSkorokhodOfContinuous P X ω` equals the continuous path
embedding `SkorokhodSpace.ofContinuous`. -/
theorem toSkorokhodOfContinuous_eq_ofContinuous_of_mem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (h : ω ∈ (toMeasurable P {ω | ¬ Continuous (fun t ↦ X t ω)})ᶜ) :
    toSkorokhodOfContinuous P X ω =
      SkorokhodSpace.ofContinuous
        ⟨fun t ↦ X t ω, by by_contra hnc; exact h (subset_toMeasurable P _ hnc)⟩ := by
  classical
  unfold toSkorokhodOfContinuous
  simp [h]

/-- Outside the good measurable set, `toSkorokhodOfContinuous P X ω` equals `0`. -/
theorem toSkorokhodOfContinuous_eq_zero_of_notMem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (h : ω ∉ (toMeasurable P {ω | ¬ Continuous (fun t ↦ X t ω)})ᶜ) :
    toSkorokhodOfContinuous P X ω = 0 := by
  classical
  unfold toSkorokhodOfContinuous
  simp [h]

/-- Pointwise evaluation formula for `ProbabilityTheory.toSkorokhodOfContinuous` as a measurable
indicator of $X_t$. -/
@[simp, grind =]
theorem toSkorokhodOfContinuous_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    toSkorokhodOfContinuous P X ω t =
      Set.indicator (toMeasurable P {ω | ¬ Continuous (fun s ↦ X s ω)})ᶜ (X t) ω := by
  by_cases h : ω ∈ (toMeasurable P {ω | ¬ Continuous (fun s ↦ X s ω)})ᶜ
  · rw [toSkorokhodOfContinuous_eq_ofContinuous_of_mem P X h, Set.indicator_of_mem h]
    simp
  · rw [toSkorokhodOfContinuous_eq_zero_of_notMem P X h, Set.indicator_of_notMem h]
    simp

/-- Every realized path `toSkorokhodOfContinuous P X ω` is continuous on $\mathbb{R}_{\ge 0}$. -/
theorem continuous_toSkorokhodOfContinuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Continuous (toSkorokhodOfContinuous P X ω : ℝ≥0 → ℝ) := by
  by_cases h : ω ∈ (toMeasurable P {ω | ¬ Continuous (fun s ↦ X s ω)})ᶜ
  · rw [toSkorokhodOfContinuous_eq_ofContinuous_of_mem P X h, SkorokhodSpace.coe_ofContinuous]
    exact ContinuousMap.continuous _
  · rw [toSkorokhodOfContinuous_eq_zero_of_notMem P X h]
    have h0 : ⇑(0 : SkorokhodSpace ℝ) = fun _ : ℝ≥0 ↦ (0 : ℝ) := funext SkorokhodSpace.zero_apply
    rw [h0]
    exact continuous_const

/-- Almost every realized path `toSkorokhodOfContinuous P X ω` is continuous on
$\mathbb{R}_{\ge 0}$. -/
theorem ae_continuous_toSkorokhodOfContinuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) :
    ∀ᵐ ω ∂P, Continuous (toSkorokhodOfContinuous P X ω : ℝ≥0 → ℝ) :=
  .of_forall (continuous_toSkorokhodOfContinuous P X)

/-- `toSkorokhodOfContinuous P X` is strictly measurable into `SkorokhodSpace ℝ` whenever every
coordinate $X_t$ is measurable. -/
theorem measurable_toSkorokhodOfContinuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) :
    Measurable (toSkorokhodOfContinuous P X) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (toSkorokhodOfContinuous P X)
    (inferInstance : MeasurableSpace (SkorokhodSpace ℝ)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  have hm : Measurable (fun ω ↦ toSkorokhodOfContinuous P X ω t) := by
    simp only [toSkorokhodOfContinuous_apply]
    exact (hX_meas t).indicator (measurableSet_toMeasurable P _).compl
  exact hm.comap_le

/-- If $X$ has almost surely continuous sample paths, then `toSkorokhodOfContinuous P X` agrees
with $X$ simultaneously at all $t \in \mathbb{R}_{\ge 0}$ almost surely. -/
theorem toSkorokhodOfContinuous_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, toSkorokhodOfContinuous P X ω t = X t ω := by
  have hnull : P (toMeasurable P {ω | ¬ Continuous (fun t ↦ X t ω)}) = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hX_cont
  have hmem : ∀ᵐ ω ∂P, ω ∈ (toMeasurable P {ω | ¬ Continuous (fun t ↦ X t ω)})ᶜ := by
    rw [ae_iff]; simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hmem] with ω hω t
  simp [toSkorokhodOfContinuous_apply, hω]

/-! ### Induced exponential martingale identity and law uniqueness in `SkorokhodSpace ℝ` -/

private lemma stronglyMeasurable_exp_past_mul_eval {r : ℕ} (t : Fin r → ℝ≥0) (m : Fin r → ℝ)
    (v : ℝ≥0) (θ : ℝ) :
    StronglyMeasurable (fun x : SkorokhodSpace ℝ ↦
      Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-θ * x v)) :=
  ((Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
    (SkorokhodSpace.measurable_eval (t i)).const_mul (m i)).neg).mul
    (Real.continuous_exp.measurable.comp
      ((SkorokhodSpace.measurable_eval v).const_mul (-θ)))).stronglyMeasurable

private lemma measurableSet_nonneg_skorokhodPath :
    MeasurableSet {x : SkorokhodSpace ℝ | ∀ t : ℝ≥0, 0 ≤ x t} := by
  have heq : {x : SkorokhodSpace ℝ | ∀ t : ℝ≥0, 0 ≤ x t} =
      ⋂ q : ℚ, {x : SkorokhodSpace ℝ | 0 ≤ x (Real.toNNReal (q : ℝ))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h q ↦ h (Real.toNNReal (q : ℝ)), fun h t ↦ ?_⟩
    choose q hq_gt hq_lt using fun n : ℕ ↦
      exists_rat_btwn (show (t : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hq_nn : ∀ n : ℕ, (0 : ℝ) ≤ (q n : ℝ) := fun n ↦ le_trans t.coe_nonneg (hq_gt n).le
    have htend : Tendsto (fun n ↦ Real.toNNReal (q n : ℝ)) atTop (𝓝[>] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, .of_forall fun n ↦ by
        rw [Set.mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hq_nn n)]; exact hq_gt n⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      change dist ((Real.toNNReal (q n : ℝ) : ℝ≥0) : ℝ) (t : ℝ) < ε
      rw [Real.coe_toNNReal _ (hq_nn n), Real.dist_eq, abs_of_pos (sub_pos.mpr (hq_gt n))]
      have hlt : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < ε * (N : ℝ) := by have := (div_lt_iff₀ hε).mp hN; linarith
        nlinarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
      linarith [hq_lt n]
    exact ge_of_tendsto ((x.isRightContinuous t).tendsto.comp htend) (.of_forall fun n ↦ h (q n))
  rw [heq]
  exact MeasurableSet.iInter fun q ↦
    measurableSet_le measurable_const (SkorokhodSpace.measurable_eval (Real.toNNReal (q : ℝ)))

/-- **Induced `SkorokhodSpace ℝ` exponential martingale identity**: the pushforward law
`P.map (toSkorokhodOfContinuous P X)` of any nonnegative continuous $L^2$ Itô solution of
$dX_t = c\,dt + \sqrt{2 a X_t^+}\,dW_t$ satisfies the Feller exponential transition identity. -/
theorem fellerExpIdentity_map_toSkorokhodOfContinuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsL2ItoProcess ℱ W P X (fun _ _ ↦ c)
      (fun t ω ↦ Real.sqrt (2 * a * max (X t ω) 0)))
    (hnn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω)
    (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (hsu : s ≤ u) (lam : ℝ) (hlam : 0 < lam)
    (m : Fin r → ℝ) (hti : ∀ i, t i ≤ s) (hm : ∀ i, 0 ≤ m i) :
    ∫ x, Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-lam * x u)
        ∂(P.map (toSkorokhodOfContinuous P X)) =
      fellerLaplaceFactor a c ((u : ℝ) - s) lam *
        ∫ x, Real.exp (- ∑ i, m i * x (t i)) *
          Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) lam * x s)
          ∂(P.map (toSkorokhodOfContinuous P X)) := by
  have hmeas : Measurable (toSkorokhodOfContinuous P X) :=
    measurable_toSkorokhodOfContinuous fun v ↦
      ((hX.isStronglyPredictable_X.stronglyAdapted v).mono (ℱ.le v)).measurable
  rw [integral_map hmeas.aemeasurable
      (stronglyMeasurable_exp_past_mul_eval t m u lam).aestronglyMeasurable,
    integral_map hmeas.aemeasurable
      (stronglyMeasurable_exp_past_mul_eval t m s
        (fellerLaplacePsi a ((u : ℝ) - s) lam)).aestronglyMeasurable]
  have hcongr : ∀ (θ : ℝ) (v : ℝ≥0),
      ∫ ω, Real.exp (- ∑ i, m i * toSkorokhodOfContinuous P X ω (t i)) *
          Real.exp (-θ * toSkorokhodOfContinuous P X ω v) ∂P =
        ∫ ω, Real.exp (- ∑ i, m i * X (t i) ω) * Real.exp (-θ * X v ω) ∂P := fun θ v ↦
    integral_congr_ae (by
      filter_upwards [toSkorokhodOfContinuous_ae_eq hX.ae_continuous_X] with ω hω; simp [hω])
  rw [hcongr lam u, hcongr (fellerLaplacePsi a ((u : ℝ) - s) lam) s]
  exact fellerExpIdentity_of_isL2ItoProcess ha hc hX hnn r t s u hsu lam hlam m hti hm

/-- **Law uniqueness in `SkorokhodSpace ℝ` for Feller branching $L^2$ Itô processes**: any two
nonnegative continuous $L^2$ Itô solutions of $dX_t = c\,dt + \sqrt{2 a X_t^+}\,dW_t$ ($a, c \ge 0$)
starting at $0$ almost surely (possibly defined on different filtered probability spaces) induce
the same probability measure on `SkorokhodSpace ℝ`. -/
theorem map_toSkorokhodOfContinuous_eq_of_isL2ItoProcess
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    {X₁ : ℝ≥0 → Ω₁ → ℝ} {X₂ : ℝ≥0 → Ω₂ → ℝ}
    (hX₁ : IsL2ItoProcess ℱ₁ W₁ P₁ X₁ (fun _ _ ↦ c)
      (fun t ω ↦ Real.sqrt (2 * a * max (X₁ t ω) 0)))
    (hX₂ : IsL2ItoProcess ℱ₂ W₂ P₂ X₂ (fun _ _ ↦ c)
      (fun t ω ↦ Real.sqrt (2 * a * max (X₂ t ω) 0)))
    (h0₁ : ∀ᵐ ω ∂P₁, X₁ 0 ω = 0) (h0₂ : ∀ᵐ ω ∂P₂, X₂ 0 ω = 0)
    (hnn₁ : ∀ᵐ ω ∂P₁, ∀ t : ℝ≥0, 0 ≤ X₁ t ω) (hnn₂ : ∀ᵐ ω ∂P₂, ∀ t : ℝ≥0, 0 ≤ X₂ t ω) :
    P₁.map (toSkorokhodOfContinuous P₁ X₁) = P₂.map (toSkorokhodOfContinuous P₂ X₂) := by
  have _ : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_of_isFilteredPreBrownian hX₁.isFilteredPreBrownian
  have _ : IsProbabilityMeasure P₂ :=
    isProbabilityMeasure_of_isFilteredPreBrownian hX₂.isFilteredPreBrownian
  have hm₁ : Measurable (toSkorokhodOfContinuous P₁ X₁) :=
    measurable_toSkorokhodOfContinuous fun v ↦
      ((hX₁.isStronglyPredictable_X.stronglyAdapted v).mono (ℱ₁.le v)).measurable
  have hm₂ : Measurable (toSkorokhodOfContinuous P₂ X₂) :=
    measurable_toSkorokhodOfContinuous fun v ↦
      ((hX₂.isStronglyPredictable_X.stronglyAdapted v).mono (ℱ₂.le v)).measurable
  have _ : IsProbabilityMeasure (P₁.map (toSkorokhodOfContinuous P₁ X₁)) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P₂.map (toSkorokhodOfContinuous P₂ X₂)) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr inferInstance
  have hz : MeasurableSet {x : SkorokhodSpace ℝ | x 0 = 0} :=
    measurableSet_eq_fun (SkorokhodSpace.measurable_eval 0) measurable_const
  refine measure_eq_of_feller_exp_martingale ha ?_ ?_ ?_ ?_
    (fun r t s u lam m hsu hlam hti hm ↦
      fellerExpIdentity_map_toSkorokhodOfContinuous ha hc hX₁ hnn₁ r t s u hsu lam hlam m hti hm)
    (fun r t s u lam m hsu hlam hti hm ↦
      fellerExpIdentity_map_toSkorokhodOfContinuous ha hc hX₂ hnn₂ r t s u hsu lam hlam m hti hm)
  · rw [ae_map_iff hm₁.aemeasurable hz]
    filter_upwards [toSkorokhodOfContinuous_ae_eq hX₁.ae_continuous_X, h0₁] with ω hω h0
    rw [hω 0, h0]
  · rw [ae_map_iff hm₂.aemeasurable hz]
    filter_upwards [toSkorokhodOfContinuous_ae_eq hX₂.ae_continuous_X, h0₂] with ω hω h0
    rw [hω 0, h0]
  · rw [ae_map_iff hm₁.aemeasurable measurableSet_nonneg_skorokhodPath]
    filter_upwards [toSkorokhodOfContinuous_ae_eq hX₁.ae_continuous_X, hnn₁] with ω hω hnn t
    rw [hω t]; exact hnn t
  · rw [ae_map_iff hm₂.aemeasurable measurableSet_nonneg_skorokhodPath]
    filter_upwards [toSkorokhodOfContinuous_ae_eq hX₂.ae_continuous_X, hnn₂] with ω hω hnn t
    rw [hω t]; exact hnn t

/-! ### Base and sharpness witnesses -/

/-- Base witness: on any filtered probability space carrying an almost surely continuous filtered
pre-Brownian motion, the identically zero process is a continuous $L^2$ Itô solution of the
degenerate Feller branching SDE with $a = 0$ and $c = 0$. -/
theorem isL2ItoProcess_zero_feller {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    IsL2ItoProcess ℱ W P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0)
      (fun t ω ↦ Real.sqrt (2 * 0 * max ((fun _ _ ↦ (0 : ℝ)) t ω) 0)) := by
  have h0 := isL2ItoProcess_zero_diff_affine hW hcW 0 0
  rw [show (fun (t : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) + 0 * (t : ℝ)) = fun _ _ ↦ (0 : ℝ)
    by funext _ _; ring] at h0
  rw [show (fun t ω ↦ Real.sqrt (2 * 0 * max ((fun _ _ ↦ (0 : ℝ)) t ω) 0)) =
    fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) by funext _ _; simp]
  exact h0

/-- Positive witness: the identically zero process satisfies the finite-dimensional Feller
exponential martingale identity with parameters $a = 0$ and $c = 0$. -/
theorem fellerExpIdentity_zero_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (hsu : s ≤ u) (lam : ℝ) (hlam : 0 < lam)
    (m : Fin r → ℝ) (hti : ∀ i, t i ≤ s) (hm : ∀ i, 0 ≤ m i) :
    ∫ ω, Real.exp (- ∑ i, m i * ((fun _ _ ↦ (0 : ℝ)) (t i) ω)) *
        Real.exp (-lam * ((fun _ _ ↦ (0 : ℝ)) u ω)) ∂P =
      fellerLaplaceFactor 0 0 ((u : ℝ) - s) lam *
        ∫ ω, Real.exp (- ∑ i, m i * ((fun _ _ ↦ (0 : ℝ)) (t i) ω)) *
          Real.exp (-fellerLaplacePsi 0 ((u : ℝ) - s) lam * ((fun _ _ ↦ (0 : ℝ)) s ω)) ∂P :=
  fellerExpIdentity_of_isL2ItoProcess le_rfl le_rfl (isL2ItoProcess_zero_feller hW hcW)
    (.of_forall fun _ _ ↦ le_rfl) r t s u hsu lam hlam m hti hm

/-- Negative sharpness witness: on any probability space $(\Omega, P)$, the identically zero
process fails the Feller exponential martingale identity whenever the drift $c$ is strictly
positive (with $a = 0$). -/
theorem not_fellerExpIdentity_zero_of_pos_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) :
    ¬ (∀ (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (lam : ℝ) (m : Fin r → ℝ),
      s ≤ u → 0 < lam → (∀ i, t i ≤ s) → (∀ i, 0 ≤ m i) →
      ∫ ω, Real.exp (- ∑ i, m i * ((fun _ _ ↦ (0 : ℝ)) (t i) ω)) *
          Real.exp (-lam * ((fun _ _ ↦ (0 : ℝ)) u ω)) ∂P =
        fellerLaplaceFactor 0 c ((u : ℝ) - s) lam *
          ∫ ω, Real.exp (- ∑ i, m i * ((fun _ _ ↦ (0 : ℝ)) (t i) ω)) *
            Real.exp (-fellerLaplacePsi 0 ((u : ℝ) - s) lam *
              ((fun _ _ ↦ (0 : ℝ)) s ω)) ∂P) := by
  intro h
  have h1 := h 0 Fin.elim0 0 1 1 Fin.elim0 zero_le_one zero_lt_one
    (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Real.exp_zero, mul_zero, mul_one,
    integral_const, probReal_univ, smul_eq_mul, fellerLaplaceFactor_apply, ↓reduceIte,
    NNReal.coe_one, NNReal.coe_zero, sub_zero] at h1
  have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  linarith

end ProbabilityTheory

end

end
