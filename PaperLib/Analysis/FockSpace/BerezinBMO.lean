module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# Gaussian Heat and Berezin Transforms on Planar $\mathrm{BMO}$

This module formalizes condition $(\mathrm{I}_1)$, the planar Gaussian heat transform
$B_\beta \varphi$, and the $t$-Berezin transform $\widetilde{\varphi}_t = B_{\alpha t / 2} \varphi$
for measurable symbols $\varphi : \mathbb{C} \to \mathbb{C}$, together with Gaussian oscillation,
$L^\infty$-invariance across scales and modulus, and $C_0(\mathbb{C})$ scale invariance via
Gaussian semigroup convolution and Vitali's convergence theorem on
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$.

## Main declarations

- `Complex.SatisfiesConditionI1`, `Complex.HasGaussianHeat`, `Complex.gaussianHeatTransform`,
  `Complex.berezinFun`, `Complex.berezinFun_two_eq`,
  `Complex.satisfiesConditionI1_iff_hasGaussianHeat_norm`,
  `Complex.satisfiesConditionI1_iff_hasGaussianHeat`
- `Complex.exists_gaussianHeat_ball_one_oscillation_bound`,
  `Complex.hasGaussianHeat_of_memBMO`, `Complex.satisfiesConditionI1_of_memBMO`,
  `Complex.continuous_gaussianHeatTransform_of_memBMO`,
  `Complex.continuous_berezinFun_of_memBMO`,
  `Complex.integrable_norm_sub_gaussianHeatTransform_mul_exp`,
  `Complex.exists_gaussianHeat_oscillation_bound`,
  `Complex.exists_norm_gaussianHeatTransform_sub_le`
- `Complex.memLp_top_gaussianHeatTransform_iff_of_memBMO`,
  `Complex.memLp_top_gaussianHeatTransform_iff_norm_of_memBMO`,
  `Complex.memLp_top_berezinFun_iff_of_memBMO`,
  `Complex.memLp_top_berezinFun_iff_norm_of_memBMO`
- `Complex.gaussianHeatTransform_eq_convolution_of_memBMO`,
  `Complex.tendsto_cocompact_gaussianHeatTransform_iff_of_memBMO`,
  `Complex.exists_c0_gaussianHeatTransform_iff_of_memBMO`,
  `Complex.tendsto_cocompact_berezinFun_iff_of_memBMO`,
  `Complex.exists_c0_berezinFun_iff_of_memBMO`
- `Complex.gaussianHeatTransform_const`, `Complex.berezinFun_const`,
  `Complex.memBMO_and_memLp_top_and_not_c0_gaussianHeatTransform_const_one`,
  `Complex.gaussianHeatTransform_exp_neg_norm_sq`,
  `Complex.memBMO_and_exists_c0_gaussianHeatTransform_exp_neg_norm_sq`

## References

* Sui Huang, Xin Hu, *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$*, arXiv:2502.09983
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate ZeroAtInfty

namespace Complex

/-! ### 1. Condition $(\mathrm{I}_1)$ and Gaussian Heat / Berezin Transforms -/

/-- A function `φ : ℂ → ℂ` satisfies *condition $(\mathrm{I}_1)$* at scale `α : ℝ` if it is a.e.
strongly measurable with respect to planar Lebesgue `volume` and for every `z : ℂ`,
`w ↦ ‖φ w‖ * ‖exp (α * conj z * w)‖ ^ 2` is integrable against `gaussianPlanarMeasure α`. -/
def SatisfiesConditionI1 (α : ℝ) (φ : ℂ → ℂ) : Prop :=
  AEStronglyMeasurable φ volume ∧
    ∀ z : ℂ, Integrable (fun w : ℂ ↦ ‖φ w‖ * ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2)
      (gaussianPlanarMeasure α)

/-- Definitional unfolding of `Complex.SatisfiesConditionI1`. -/
theorem satisfiesConditionI1_def (α : ℝ) (φ : ℂ → ℂ) :
    SatisfiesConditionI1 α φ ↔
      AEStronglyMeasurable φ volume ∧
        ∀ z : ℂ, Integrable (fun w : ℂ ↦ ‖φ w‖ * ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2)
          (gaussianPlanarMeasure α) := Iff.rfl

@[simp, grind =]
theorem satisfiesConditionI1_iff (α : ℝ) (φ : ℂ → ℂ) :
    SatisfiesConditionI1 α φ ↔
      AEStronglyMeasurable φ volume ∧
        ∀ z : ℂ, Integrable (fun w : ℂ ↦ ‖φ w‖ * ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2)
          (gaussianPlanarMeasure α) := Iff.rfl

/-- A function `φ : ℂ → ℂ` admits the planar Gaussian heat integral at parameter `β : ℝ` if
`w ↦ φ w * exp (-β * ‖z - w‖ ^ 2)` is integrable with respect to planar `volume` for every
`z : ℂ`. -/
def HasGaussianHeat (β : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, Integrable (fun w : ℂ ↦ φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume

/-- Definitional unfolding of `Complex.HasGaussianHeat`. -/
theorem hasGaussianHeat_def (β : ℝ) (φ : ℂ → ℂ) :
    HasGaussianHeat β φ ↔
      ∀ z : ℂ, Integrable (fun w : ℂ ↦ φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume := Iff.rfl

@[simp, grind =]
theorem hasGaussianHeat_iff (β : ℝ) (φ : ℂ → ℂ) :
    HasGaussianHeat β φ ↔
      ∀ z : ℂ, Integrable (fun w : ℂ ↦ φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume := Iff.rfl

/-- The planar Gaussian heat transform
$B_\beta \varphi(z) = \frac{\beta}{\pi} \int_{\mathbb{C}} \varphi(w)\,
e^{-\beta |z - w|^2}\, \mathrm{d}A(w)$. -/
def gaussianHeatTransform (β : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (β / π : ℂ) * ∫ w : ℂ, φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)

/-- Definitional unfolding of `Complex.gaussianHeatTransform`. -/
theorem gaussianHeatTransform_def (β : ℝ) (φ : ℂ → ℂ) :
    gaussianHeatTransform β φ =
      fun z : ℂ ↦ (β / π : ℂ) * ∫ w : ℂ, φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ) := rfl

@[simp, grind =]
theorem gaussianHeatTransform_apply (β : ℝ) (φ : ℂ → ℂ) (z : ℂ) :
    gaussianHeatTransform β φ z =
      (β / π : ℂ) * ∫ w : ℂ, φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ) := rfl

/-- The $t$-Berezin transform $\widetilde{\varphi}_t(z) = B_{\alpha t / 2} \varphi(z)$ of a
function `φ : ℂ → ℂ` at Fock scale `α : ℝ` and parameter `t : ℝ`. -/
def berezinFun (α t : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  gaussianHeatTransform (α * t / 2) φ z

/-- Definitional unfolding of `Complex.berezinFun`. -/
theorem berezinFun_def (α t : ℝ) (φ : ℂ → ℂ) :
    berezinFun α t φ = gaussianHeatTransform (α * t / 2) φ := rfl

@[simp, grind =]
theorem berezinFun_apply (α t : ℝ) (φ : ℂ → ℂ) (z : ℂ) :
    berezinFun α t φ z = gaussianHeatTransform (α * t / 2) φ z := rfl

/-- At `t = 2`, the $t$-Berezin transform `berezinFun α 2 φ` coincides with
`gaussianHeatTransform α φ`. -/
theorem berezinFun_two_eq (α : ℝ) (φ : ℂ → ℂ) :
    berezinFun α 2 φ = gaussianHeatTransform α φ := by
  ext z; rw [berezinFun_apply, mul_div_cancel_right₀ α two_ne_zero]

private lemma norm_mul_ofReal_exp (a : ℂ) (x : ℝ) :
    ‖a * (Real.exp x : ℂ)‖ = ‖a‖ * Real.exp x := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le]

private lemma exp_re_conj_mul_eq_exp_sub_sq (α : ℝ) (z w : ℂ) :
    Real.exp (-α * ‖w‖ ^ 2) * ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2 =
      Real.exp (α * ‖z‖ ^ 2) * Real.exp (-α * ‖z - w‖ ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-- For `α > 0`, `SatisfiesConditionI1 α φ` is equivalent to `AEStronglyMeasurable φ volume`
together with planar Gaussian integrability of `w ↦ ‖φ w‖ * Real.exp (-α * ‖z - w‖ ^ 2)` for
every `z : ℂ`. -/
theorem satisfiesConditionI1_iff_hasGaussianHeat_norm {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ} :
    SatisfiesConditionI1 α φ ↔
      AEStronglyMeasurable φ volume ∧
        ∀ z : ℂ, Integrable (fun w : ℂ ↦ ‖φ w‖ * Real.exp (-α * ‖z - w‖ ^ 2)) volume := by
  rw [satisfiesConditionI1_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  rw [integrable_gaussianPlanarMeasure_iff hα.le]
  have hconst : (α / π) * Real.exp (α * ‖z‖ ^ 2) ≠ 0 := by positivity
  have hfun : (fun w : ℂ ↦ ((α / π) * Real.exp (-α * ‖w‖ ^ 2)) •
      (‖φ w‖ * ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2)) =
      fun w : ℂ ↦ ((α / π) * Real.exp (α * ‖z‖ ^ 2)) * (‖φ w‖ * Real.exp (-α * ‖z - w‖ ^ 2)) := by
    ext w
    simp only [smul_eq_mul]
    calc (α / π) * Real.exp (-α * ‖w‖ ^ 2) * (‖φ w‖ * ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2)
        = (α / π) * ‖φ w‖ *
            (Real.exp (-α * ‖w‖ ^ 2) * ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2) := by ring
      _ = (α / π) * ‖φ w‖ * (Real.exp (α * ‖z‖ ^ 2) * Real.exp (-α * ‖z - w‖ ^ 2)) := by
            rw [exp_re_conj_mul_eq_exp_sub_sq]
      _ = (α / π) * Real.exp (α * ‖z‖ ^ 2) * (‖φ w‖ * Real.exp (-α * ‖z - w‖ ^ 2)) := by ring
  rw [hfun, integrable_const_mul_iff hconst.isUnit]

/-- For `α > 0`, `SatisfiesConditionI1 α φ` is equivalent to `AEStronglyMeasurable φ volume` and
`HasGaussianHeat α φ`. -/
theorem satisfiesConditionI1_iff_hasGaussianHeat {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ} :
    SatisfiesConditionI1 α φ ↔ AEStronglyMeasurable φ volume ∧ HasGaussianHeat α φ := by
  rw [satisfiesConditionI1_iff_hasGaussianHeat_norm hα, hasGaussianHeat_iff]
  refine and_congr_right fun hmeas ↦ forall_congr' fun z ↦ ?_
  have hm : AEStronglyMeasurable
      (fun w : ℂ ↦ φ w * (Real.exp (-α * ‖z - w‖ ^ 2) : ℂ)) volume := hmeas.mul (by fun_prop)
  rw [← integrable_norm_iff hm]
  exact integrable_congr (.of_forall fun _ ↦ (norm_mul_ofReal_exp _ _).symm)

private lemma integrable_exp_neg_mul_norm_sub_sq {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    Integrable (fun w : ℂ ↦ Real.exp (-β * ‖z - w‖ ^ 2)) volume := by
  have h0 : Integrable (fun w : ℂ ↦ (β / π) * Real.exp (-β * ‖w‖ ^ 2)) volume := by
    simpa using (integrable_gaussianPlanarMeasure_iff hβ.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hβ 0)
  have hc : β / π ≠ 0 := by positivity
  have h1 : Integrable (fun w : ℂ ↦ Real.exp (-β * ‖w‖ ^ 2)) volume :=
    ((integrable_const_mul_iff hc.isUnit) _).mp h0
  exact (h1.comp_sub_right z).congr (.of_forall fun w ↦ by dsimp only; rw [norm_sub_rev])

private lemma integral_exp_neg_mul_norm_sub_sq {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    (∫ w : ℂ, Real.exp (-β * ‖z - w‖ ^ 2)) = π / β := by
  have : IsProbabilityMeasure (gaussianPlanarMeasure β) := ⟨gaussianPlanarMeasure_univ hβ⟩
  have hprob : (∫ w : ℂ, (1 : ℝ) ∂gaussianPlanarMeasure β) = 1 := by simp
  rw [integral_gaussianPlanarMeasure hβ.le] at hprob
  simp only [smul_eq_mul, mul_one, integral_const_mul] at hprob
  have h0 : (∫ w : ℂ, Real.exp (-β * ‖w‖ ^ 2)) = π / β := by
    field_simp [hβ.ne', Real.pi_pos.ne'] at hprob ⊢; linarith
  calc (∫ w : ℂ, Real.exp (-β * ‖z - w‖ ^ 2))
      = ∫ w : ℂ, Real.exp (-β * ‖w - z‖ ^ 2) :=
          integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [norm_sub_rev])
    _ = ∫ u : ℂ, Real.exp (-β * ‖u‖ ^ 2) :=
          integral_sub_right_eq_self (fun u : ℂ ↦ Real.exp (-β * ‖u‖ ^ 2)) z
    _ = π / β := h0

/-- The Gaussian heat transform of any constant function `fun _ ↦ c` is constantly `c` when
`β > 0`. -/
theorem gaussianHeatTransform_const {β : ℝ} (hβ : 0 < β) (c z : ℂ) :
    gaussianHeatTransform β (fun _ ↦ c) z = c := by
  rw [gaussianHeatTransform_apply, integral_const_mul, integral_complex_ofReal,
    integral_exp_neg_mul_norm_sub_sq hβ z]
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast; field_simp [hβ0, hπ0]

/-- The $t$-Berezin transform of any constant function `fun _ ↦ c` is constantly `c` when `α > 0`
and `t > 0`. -/
theorem berezinFun_const {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (c z : ℂ) :
    berezinFun α t (fun _ ↦ c) z = c :=
  gaussianHeatTransform_const (by positivity) c z

/-! ### 2. Gaussian Oscillation on $\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$ -/

private lemma setLIntegral_enorm_sub_ball_one_le {φ : ℂ → ℂ} (hφ : AEStronglyMeasurable φ volume)
    (z : ℂ) (k : ℕ) :
    (∫⁻ w in ball z (2 ^ k), ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ₑ ∂volume) ≤
      ENNReal.ofReal (π * (4 : ℝ) ^ k * (4 * (k : ℝ) + 9)) * TauCeti.bmoSeminorm φ volume := by
  set B := ball z ((2 : ℝ) ^ k)
  set φ₁ := ⨍ ζ in ball z 1, φ ζ
  set φk := ⨍ ζ in B, φ ζ
  have hdrift : ‖φk - φ₁‖ₑ ≤ ((k + 2 : ℕ) : ℝ≥0∞) * 4 * TauCeti.bmoSeminorm φ volume := by
    have h := TauCeti.enorm_setAverage_ball_sub_setAverage_ball_le hφ z
      (by positivity : (0 : ℝ) < 1 / 2) (k + 1)
    rw [show (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) = (2 : ℝ) ^ k by ring,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, Complex.finrank_real_complex] at h
    exact h.trans_eq (by push_cast; ring)
  have havg : (⨍⁻ w in B, ‖φ w - φ₁‖ₑ ∂volume) ≤
      ((4 * k + 9 : ℕ) : ℝ≥0∞) * TauCeti.bmoSeminorm φ volume := by
    have h0 : volume B ≠ 0 := (measure_ball_pos volume z (by positivity)).ne'
    have htop : volume B ≠ ∞ := measure_ball_lt_top.ne
    calc (⨍⁻ w in B, ‖φ w - φ₁‖ₑ ∂volume)
        ≤ ⨍⁻ w in B, (‖φ w - φk‖ₑ + ‖φk - φ₁‖ₑ) ∂volume :=
            setLAverage_mono_ae B (.of_forall fun w ↦ by
              simpa only [sub_add_sub_cancel] using eNorm_add_le (φ w - φk) (φk - φ₁))
      _ = (⨍⁻ w in B, ‖φ w - φk‖ₑ ∂volume) + ‖φk - φ₁‖ₑ := by
            rw [setLAverage_eq, lintegral_add_right _ measurable_const, setLIntegral_const,
              ENNReal.add_div, ENNReal.mul_div_cancel_right h0 htop, ← setLAverage_eq]
      _ ≤ TauCeti.bmoSeminorm φ volume +
            ((k + 2 : ℕ) : ℝ≥0∞) * 4 * TauCeti.bmoSeminorm φ volume :=
          add_le_add (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm φ volume z (2 ^ k))
            hdrift
      _ = ((4 * k + 9 : ℕ) : ℝ≥0∞) * TauCeti.bmoSeminorm φ volume := by push_cast; ring
  have hvol : volume B = ENNReal.ofReal (π * (4 : ℝ) ^ k) := by
    rw [Complex.volume_ball z ((2 : ℝ) ^ k), ENNReal.coe_nnreal_eq, NNReal.coe_real_pi,
      ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_nonneg, mul_comm]
    congr 2; rw [← pow_right_comm]; norm_num
  rw [← measure_mul_setLAverage _ (measure_ball_lt_top (x := z) (r := (2 : ℝ) ^ k)).ne, hvol]
  refine (mul_le_mul_right havg _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_natCast (4 * k + 9), ← ENNReal.ofReal_mul (by positivity)]
  push_cast; rfl

private lemma univ_subset_ball_one_union_annuli (z : ℂ) :
    (univ : Set ℂ) ⊆ ball z 1 ∪ ⋃ k : ℕ, (ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k)) := by
  intro w _
  by_cases hw : w ∈ ball z 1
  · exact Or.inl hw
  · right
    rw [mem_ball, not_lt] at hw
    let P : ℕ → Prop := fun n ↦ dist w z < (2 : ℝ) ^ n
    have hex : ∃ N : ℕ, P N :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop (dist w z)).exists
    classical
    let m := Nat.find hex
    have hm_spec : dist w z < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, pow_zero] at hm_spec; linarith
    refine mem_iUnion.mpr ⟨m - 1, ?_⟩
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)]
    refine ⟨mem_ball.mpr hm_spec, fun hlt ↦ ?_⟩
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) zero_lt_one) (mem_ball.mp hlt)

private lemma linear_le_pow_four (k : ℕ) : 4 * (k : ℝ) + 13 ≤ 13 * (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]; push_cast
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith

private lemma exp_neg_le_six_div_cube {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 6 / x ^ 3 := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le 4
  have hterm : x ^ 3 / 6 ≤ ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; positivity
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) (hterm.trans hsum)).trans_eq (by ring)

/-- Concentric dyadic oscillation bound: for every `β > 0`, there exists `M_β > 0` (independent of
`φ` and `z`) such that for every `φ ∈ BMO(ℂ, dA)` and `z : ℂ`,
`w ↦ ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2)` is `volume`-integrable with
`(β / π) * ∫ w, ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
M_β * (TauCeti.bmoSeminorm φ volume).toReal`. -/
theorem exists_gaussianHeat_ball_one_oscillation_bound {β : ℝ} (hβ : 0 < β) :
    ∃ M > 0, ∀ φ : ℂ → ℂ, TauCeti.MemBMO φ volume → ∀ z : ℂ,
      Integrable (fun w : ℂ ↦ ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2))
        volume ∧
      (β / π) * ∫ w : ℂ, ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
        M * (TauCeti.bmoSeminorm φ volume).toReal := by
  refine ⟨β + 416 / β ^ 2, by positivity, fun φ hφ z ↦ ?_⟩
  set φ₁ := ⨍ ζ in ball z 1, φ ζ
  set g : ℂ → ℝ := fun w ↦ ‖φ w - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)
  have hg_nonneg : ∀ w, 0 ≤ g w := fun _ ↦ by positivity
  have hmeas_φ : AEStronglyMeasurable φ volume := hφ.locallyIntegrable.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    (hmeas_φ.sub aestronglyMeasurable_const).norm.mul (by fun_prop)
  let a : ℕ → ℝ := fun k ↦
    Real.exp (-β * (4 : ℝ) ^ k) * (π * (4 : ℝ) ^ (k + 1) * (4 * ((k + 1 : ℕ) : ℝ) + 9))
  have ha_nonneg : ∀ k, 0 ≤ a k := fun _ ↦ by positivity
  have ha_le : ∀ k : ℕ, a k ≤ (312 * π / β ^ 3) * (1 / 4 : ℝ) ^ k := fun k ↦ by
    have hexp : Real.exp (-β * (4 : ℝ) ^ k) ≤ 6 / (β * (4 : ℝ) ^ k) ^ 3 := by
      simpa [neg_mul] using exp_neg_le_six_div_cube (by positivity : 0 < β * (4 : ℝ) ^ k)
    have hlin : 4 * ((k + 1 : ℕ) : ℝ) + 9 ≤ 13 * (4 : ℝ) ^ k := by
      have h := linear_le_pow_four k; push_cast; linarith
    have hpow : ((4 : ℝ) ^ k) ^ 2 / ((4 : ℝ) ^ k) ^ 3 = (1 / 4 : ℝ) ^ k := by
      rw [one_div, inv_pow]; have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h4k]
    dsimp only [a]
    calc Real.exp (-β * (4 : ℝ) ^ k) * (π * (4 : ℝ) ^ (k + 1) * (4 * ((k + 1 : ℕ) : ℝ) + 9))
        ≤ (6 / (β * (4 : ℝ) ^ k) ^ 3) * (π * (4 : ℝ) ^ (k + 1) * (13 * (4 : ℝ) ^ k)) := by gcongr
      _ = (312 * π / β ^ 3) * (((4 : ℝ) ^ k) ^ 2 / ((4 : ℝ) ^ k) ^ 3) := by
          rw [pow_succ, mul_pow]; ring
      _ = (312 * π / β ^ 3) * (1 / 4 : ℝ) ^ k := by rw [hpow]
  have ha_sum_geom : Summable (fun k : ℕ ↦ (312 * π / β ^ 3) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have ha_summable : Summable a := Summable.of_nonneg_of_le ha_nonneg ha_le ha_sum_geom
  have ha_tsum_le : (∑' k : ℕ, a k) ≤ 416 * π / β ^ 3 := by
    refine (ha_summable.tsum_le_tsum ha_le ha_sum_geom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hlint_ball1 :
      (∫⁻ w in ball z 1, ENNReal.ofReal (g w) ∂volume) ≤
        ENNReal.ofReal π * TauCeti.bmoSeminorm φ volume := by
    have hvol1 : volume (ball z 1) = ENNReal.ofReal π := by
      rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_nnreal_eq,
        NNReal.coe_real_pi]
    calc (∫⁻ w in ball z 1, ENNReal.ofReal (g w) ∂volume)
        ≤ ∫⁻ w in ball z 1, ‖φ w - φ₁‖ₑ ∂volume :=
            setLIntegral_mono' measurableSet_ball fun w _ ↦ by
              have hexp1 : Real.exp (-β * ‖z - w‖ ^ 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z - w‖])
              exact (ENNReal.ofReal_le_ofReal
                (mul_le_of_le_one_right (norm_nonneg _) hexp1)).trans_eq (ofReal_norm _)
      _ = volume (ball z 1) * ⨍⁻ w in ball z 1, ‖φ w - φ₁‖ₑ ∂volume :=
            (measure_mul_setLAverage _ measure_ball_lt_top.ne).symm
      _ ≤ ENNReal.ofReal π * TauCeti.bmoSeminorm φ volume := by
            rw [hvol1]; gcongr
            exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm φ volume z 1
  have hlint_ann (k : ℕ) :
      (∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k), ENNReal.ofReal (g w) ∂volume) ≤
        ENNReal.ofReal (a k) * TauCeti.bmoSeminorm φ volume := by
    calc (∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k), ENNReal.ofReal (g w) ∂volume)
        ≤ ∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k),
            ENNReal.ofReal (Real.exp (-β * (4 : ℝ) ^ k)) * ‖φ w - φ₁‖ₑ ∂volume := by
            refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun w hw ↦ ?_
            have hdist : (2 : ℝ) ^ k ≤ ‖z - w‖ := by
              have hnot := hw.2; rwa [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hnot
            have hsq : (4 : ℝ) ^ k ≤ ‖z - w‖ ^ 2 := by
              rw [show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_right_comm]; norm_num]
              exact sq_le_sq' (by linarith [(by positivity : (0 : ℝ) < 2 ^ k)]) hdist
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))) zero_le
      _ ≤ ∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)),
            ENNReal.ofReal (Real.exp (-β * (4 : ℝ) ^ k)) * ‖φ w - φ₁‖ₑ ∂volume :=
          lintegral_mono_set sdiff_subset
      _ = ENNReal.ofReal (Real.exp (-β * (4 : ℝ) ^ k)) *
            ∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)), ‖φ w - φ₁‖ₑ ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (a k) * TauCeti.bmoSeminorm φ volume := by
          refine (mul_le_mul_right (setLIntegral_enorm_sub_ball_one_le hmeas_φ z (k + 1))
            _).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hlint_univ :
      (∫⁻ w : ℂ, ENNReal.ofReal (g w) ∂volume) ≤
        ENNReal.ofReal (π + 416 * π / β ^ 3) * TauCeti.bmoSeminorm φ volume := by
    calc (∫⁻ w : ℂ, ENNReal.ofReal (g w) ∂volume)
        = ∫⁻ w in univ, ENNReal.ofReal (g w) ∂volume := Measure.restrict_univ.symm ▸ rfl
      _ ≤ (∫⁻ w in ball z 1, ENNReal.ofReal (g w) ∂volume) +
            ∑' k : ℕ, ∫⁻ w in ball z ((2 : ℝ) ^ (k + 1)) \ ball z ((2 : ℝ) ^ k),
              ENNReal.ofReal (g w) ∂volume :=
          (lintegral_mono_set (univ_subset_ball_one_union_annuli z)).trans
            ((lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_iUnion_le _ _) _))
      _ ≤ ENNReal.ofReal π * TauCeti.bmoSeminorm φ volume +
            ∑' k : ℕ, ENNReal.ofReal (a k) * TauCeti.bmoSeminorm φ volume := by
          gcongr with k; exact hlint_ann k
      _ = (ENNReal.ofReal π + ∑' k : ℕ, ENNReal.ofReal (a k)) *
            TauCeti.bmoSeminorm φ volume := by rw [ENNReal.tsum_mul_right, add_mul]
      _ ≤ ENNReal.ofReal (π + 416 * π / β ^ 3) * TauCeti.bmoSeminorm φ volume := by
          rw [ENNReal.ofReal_add Real.pi_nonneg (by positivity)]
          gcongr
          rw [← ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_summable]
          exact ENNReal.ofReal_le_ofReal ha_tsum_le
  have hg_int : Integrable g volume :=
    ⟨hg_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nonneg)).mpr
      (hlint_univ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.bmoSeminorm_lt_top))⟩
  refine ⟨hg_int, ?_⟩
  have hint_le : (∫ w : ℂ, g w) ≤
      (π + 416 * π / β ^ 3) * (TauCeti.bmoSeminorm φ volume).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_meas]
    refine (ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.bmoSeminorm_lt_top).ne hlint_univ).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  calc (β / π) * ∫ w : ℂ, g w
      ≤ (β / π) * ((π + 416 * π / β ^ 3) * (TauCeti.bmoSeminorm φ volume).toReal) := by gcongr
    _ = (β + 416 / β ^ 2) * (TauCeti.bmoSeminorm φ volume).toReal := by
          field_simp [hβ.ne', Real.pi_pos.ne']

/-- Every function `φ ∈ BMO(ℂ, dA)` admits the Gaussian heat integral `HasGaussianHeat β φ` for
every `β > 0`. -/
theorem hasGaussianHeat_of_memBMO {β : ℝ} (hβ : 0 < β) {φ : ℂ → ℂ}
    (hφ : TauCeti.MemBMO φ volume) : HasGaussianHeat β φ := by
  rw [hasGaussianHeat_iff]; intro z
  obtain ⟨_, _, hosc⟩ := exists_gaussianHeat_ball_one_oscillation_bound hβ
  set φ₁ := ⨍ ζ in ball z 1, φ ζ
  have hm : AEStronglyMeasurable
      (fun w : ℂ ↦ (φ w - φ₁) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    (hφ.locallyIntegrable.aestronglyMeasurable.sub aestronglyMeasurable_const).mul (by fun_prop)
  have hint1 : Integrable (fun w : ℂ ↦ (φ w - φ₁) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    (integrable_norm_iff hm).mp
      ((hosc φ hφ z).1.congr (.of_forall fun _ ↦ (norm_mul_ofReal_exp _ _).symm))
  have hint2 : Integrable (fun w : ℂ ↦ φ₁ * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    (integrable_exp_neg_mul_norm_sub_sq hβ z).ofReal.const_mul φ₁
  exact (hint1.add hint2).congr (.of_forall fun w ↦ by dsimp only [Pi.add_apply]; ring)

/-- Every function `φ ∈ BMO(ℂ, dA)` satisfies condition $(\mathrm{I}_1)$ at scale `α` for every
`α > 0`. -/
theorem satisfiesConditionI1_of_memBMO {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : TauCeti.MemBMO φ volume) : SatisfiesConditionI1 α φ :=
  (satisfiesConditionI1_iff_hasGaussianHeat hα).mpr
    ⟨hφ.locallyIntegrable.aestronglyMeasurable, hasGaussianHeat_of_memBMO hα hφ⟩

private lemma integrable_norm_mul_exp_of_memBMO {β : ℝ} (hβ : 0 < β) {φ : ℂ → ℂ}
    (hφ : TauCeti.MemBMO φ volume) (z : ℂ) :
    Integrable (fun w : ℂ ↦ ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume :=
  ((satisfiesConditionI1_iff_hasGaussianHeat_norm hβ).mp (satisfiesConditionI1_of_memBMO hβ hφ)).2 z

/-- For every `β > 0` and `φ ∈ BMO(ℂ, dA)`, `gaussianHeatTransform β φ` is continuous on `ℂ`. -/
theorem continuous_gaussianHeatTransform_of_memBMO {β : ℝ} (hβ : 0 < β) {φ : ℂ → ℂ}
    (hφ : TauCeti.MemBMO φ volume) : Continuous (gaussianHeatTransform β φ) := by
  rw [gaussianHeatTransform_def]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)
  let F : ℂ → ℂ → ℂ := fun z w ↦ φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)
  let bound : ℂ → ℝ := fun w ↦ Real.exp β * (‖φ w‖ * Real.exp (-(β / 2) * ‖z₀ - w‖ ^ 2))
  refine continuousAt_of_dominated
    (.of_forall fun z ↦ hφ.locallyIntegrable.aestronglyMeasurable.mul (by fun_prop))
    ?_ ((integrable_norm_mul_exp_of_memBMO (half_pos hβ) hφ z₀).const_mul (Real.exp β))
    (.of_forall fun _ ↦ Continuous.continuousAt (by fun_prop))
  filter_upwards [ball_mem_nhds z₀ zero_lt_one] with z hz
  refine .of_forall fun w ↦ ?_
  have hz1 : ‖z₀ - z‖ ≤ 1 := by rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz; exact hz.le
  have htri : ‖z₀ - w‖ ≤ ‖z₀ - z‖ + ‖z - w‖ := by simpa using norm_add_le (z₀ - z) (z - w)
  have hsq : ‖z₀ - w‖ ^ 2 / 2 - 1 ≤ ‖z - w‖ ^ 2 := by
    have h1 : ‖z₀ - w‖ ^ 2 ≤ (‖z₀ - z‖ + ‖z - w‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (z₀ - w), norm_nonneg (z₀ - z), norm_nonneg (z - w)]) htri
    nlinarith [sq_nonneg (‖z₀ - z‖ - ‖z - w‖), norm_nonneg (z₀ - z)]
  have hexp : Real.exp (-β * ‖z - w‖ ^ 2) ≤ Real.exp β * Real.exp (-(β / 2) * ‖z₀ - w‖ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  rw [norm_mul_ofReal_exp]; nlinarith [norm_nonneg (φ w)]

/-- For every `α > 0`, `t > 0`, and `φ ∈ BMO(ℂ, dA)`, `berezinFun α t φ` is continuous on `ℂ`. -/
theorem continuous_berezinFun_of_memBMO {α t : ℝ} (hα : 0 < α) (ht : 0 < t) {φ : ℂ → ℂ}
    (hφ : TauCeti.MemBMO φ volume) : Continuous (berezinFun α t φ) :=
  continuous_gaussianHeatTransform_of_memBMO (by positivity) hφ

private lemma norm_gaussianHeatTransform_sub_setAverage_ball_one_le {β M : ℝ} (hβ : 0 < β)
    {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) (z : ℂ)
    (hM : (β / π) * ∫ w : ℂ, ‖φ w - ⨍ ζ in ball z 1, φ ζ‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
      M * (TauCeti.bmoSeminorm φ volume).toReal) :
    ‖gaussianHeatTransform β φ z - ⨍ ζ in ball z 1, φ ζ‖ ≤
      M * (TauCeti.bmoSeminorm φ volume).toReal := by
  set φ₁ := ⨍ ζ in ball z 1, φ ζ
  have hint_φ : Integrable (fun w : ℂ ↦ φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    hasGaussianHeat_of_memBMO hβ hφ z
  have hint_c : Integrable (fun w : ℂ ↦ φ₁ * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    (integrable_exp_neg_mul_norm_sub_sq hβ z).ofReal.const_mul φ₁
  have hsub : gaussianHeatTransform β φ z - φ₁ =
      (β / π : ℂ) * ∫ w : ℂ, (φ w - φ₁) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ) := by
    calc gaussianHeatTransform β φ z - φ₁
        = gaussianHeatTransform β φ z - gaussianHeatTransform β (fun _ ↦ φ₁) z := by
            rw [gaussianHeatTransform_const hβ]
      _ = (β / π : ℂ) * ((∫ w : ℂ, φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) -
            ∫ w : ℂ, φ₁ * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) := by
            rw [gaussianHeatTransform_apply, gaussianHeatTransform_apply, mul_sub]
      _ = (β / π : ℂ) * ∫ w : ℂ, (φ w - φ₁) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ) := by
            rw [← integral_sub hint_φ hint_c]
            congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  rw [hsub, norm_mul, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ β / π)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
  rwa [integral_congr_ae (.of_forall fun _ ↦ norm_mul_ofReal_exp _ _)]

/-- For every `β > 0`, `φ ∈ BMO(ℂ, dA)`, and `z : ℂ`, the Gaussian oscillation integrand
`w ↦ ‖φ w - gaussianHeatTransform β φ z‖ * Real.exp (-β * ‖z - w‖ ^ 2)` is `volume`-integrable. -/
theorem integrable_norm_sub_gaussianHeatTransform_mul_exp {β : ℝ} (hβ : 0 < β) {φ : ℂ → ℂ}
    (hφ : TauCeti.MemBMO φ volume) (z : ℂ) :
    Integrable
      (fun w : ℂ ↦ ‖φ w - gaussianHeatTransform β φ z‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume := by
  have hint1 : Integrable (fun w : ℂ ↦ φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    hasGaussianHeat_of_memBMO hβ hφ z
  have hint2 : Integrable
      (fun w : ℂ ↦ gaussianHeatTransform β φ z * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) volume :=
    (integrable_exp_neg_mul_norm_sub_sq hβ z).ofReal.const_mul _
  have hint : Integrable
      (fun w : ℂ ↦ (φ w - gaussianHeatTransform β φ z) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ))
      volume := (hint1.sub hint2).congr (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  exact hint.norm.congr (.of_forall fun _ ↦ norm_mul_ofReal_exp _ _)

private lemma gaussianHeatTransform_ofReal (β : ℝ) (g : ℂ → ℝ) (z : ℂ) :
    gaussianHeatTransform β (fun w ↦ (g w : ℂ)) z =
      (((β / π) * ∫ w : ℂ, g w * Real.exp (-β * ‖z - w‖ ^ 2) : ℝ) : ℂ) := by
  rw [gaussianHeatTransform_apply]
  have h : (fun w : ℂ ↦ (g w : ℂ) * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) =
      fun w : ℂ ↦ ((g w * Real.exp (-β * ‖z - w‖ ^ 2) : ℝ) : ℂ) := by ext w; push_cast; rfl
  rw [h, integral_complex_ofReal]; push_cast; rfl

/-- Gaussian oscillation bound on $\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for every `β > 0`, there
exists `C_β > 0` (depending only on `β`) such that for every `φ ∈ BMO(ℂ, dA)` and `z : ℂ`,
`(β / π) * ∫ w, ‖φ w - B_β φ(z)‖ * exp(-β ‖z - w‖²) ≤ C_β ‖φ‖_{BMO}` and
`0 ≤ Re(B_β |φ|(z)) - ‖B_β φ(z)‖ ≤ C_β ‖φ‖_{BMO}`. -/
theorem exists_gaussianHeat_oscillation_bound {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ φ : ℂ → ℂ, TauCeti.MemBMO φ volume → ∀ z : ℂ,
      (β / π) * ∫ w : ℂ,
          ‖φ w - gaussianHeatTransform β φ z‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
        C * (TauCeti.bmoSeminorm φ volume).toReal ∧
      0 ≤ (gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re -
        ‖gaussianHeatTransform β φ z‖ ∧
      (gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re -
          ‖gaussianHeatTransform β φ z‖ ≤
        C * (TauCeti.bmoSeminorm φ volume).toReal := by
  obtain ⟨M, _, hM⟩ := exists_gaussianHeat_ball_one_oscillation_bound hβ
  refine ⟨2 * M, by positivity, fun φ hφ z ↦ ?_⟩
  obtain ⟨hint_ball, hle_ball⟩ := hM φ hφ z
  set φ₁ := ⨍ ζ in ball z 1, φ ζ
  set Bφ := gaussianHeatTransform β φ z
  have hdiff_le : ‖Bφ - φ₁‖ ≤ M * (TauCeti.bmoSeminorm φ volume).toReal :=
    norm_gaussianHeatTransform_sub_setAverage_ball_one_le hβ hφ z hle_ball
  have hint_osc := integrable_norm_sub_gaussianHeatTransform_mul_exp hβ hφ z
  have hint_const : Integrable (fun w : ℂ ↦ ‖Bφ - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sub_sq hβ z).const_mul _
  have hosc_bound :
      (β / π) * ∫ w : ℂ, ‖φ w - Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2) ≤
        (2 * M) * (TauCeti.bmoSeminorm φ volume).toReal := by
    have hint_sum : Integrable (fun w : ℂ ↦ ‖φ w - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2) +
        ‖Bφ - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume := hint_ball.add hint_const
    have hint_le := integral_mono hint_osc hint_sum fun w ↦ by
      dsimp only; rw [← add_mul]; gcongr
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (φ w - φ₁) (Bφ - φ₁)
    rw [integral_add hint_ball hint_const, integral_const_mul,
      integral_exp_neg_mul_norm_sub_sq hβ z] at hint_le
    calc (β / π) * ∫ w : ℂ, ‖φ w - Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2)
        ≤ (β / π) * ((∫ w : ℂ, ‖φ w - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)) +
            ‖Bφ - φ₁‖ * (π / β)) := by gcongr
      _ = (β / π) * (∫ w : ℂ, ‖φ w - φ₁‖ * Real.exp (-β * ‖z - w‖ ^ 2)) + ‖Bφ - φ₁‖ := by
            field_simp [hβ.ne', Real.pi_pos.ne']
      _ ≤ (2 * M) * (TauCeti.bmoSeminorm φ volume).toReal := by linarith
  have hre_norm : (gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re =
      (β / π) * ∫ w : ℂ, ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2) := by
    rw [gaussianHeatTransform_ofReal, Complex.ofReal_re]
  have hnonneg : 0 ≤ (gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re - ‖Bφ‖ := by
    rw [hre_norm, sub_nonneg, show Bφ = gaussianHeatTransform β φ z from rfl,
      gaussianHeatTransform_apply, norm_mul, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ β / π)]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (by positivity)).trans_eq ?_
    congr 1; exact integral_congr_ae (.of_forall fun _ ↦ norm_mul_ofReal_exp _ _)
  have hupper : (gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re - ‖Bφ‖ ≤
      (2 * M) * (TauCeti.bmoSeminorm φ volume).toReal := by
    rw [hre_norm]
    have hint_n := integrable_norm_mul_exp_of_memBMO hβ hφ z
    have hint_b : Integrable (fun w : ℂ ↦ ‖Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume :=
      (integrable_exp_neg_mul_norm_sub_sq hβ z).const_mul _
    have hint_diff : Integrable (fun w : ℂ ↦ ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2) -
        ‖Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2)) volume := hint_n.sub hint_b
    have h1 : (∫ w : ℂ, (‖φ w‖ - ‖Bφ‖) * Real.exp (-β * ‖z - w‖ ^ 2)) =
        (∫ w : ℂ, ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) - ‖Bφ‖ * (π / β) := by
      have hfun : (fun w : ℂ ↦ (‖φ w‖ - ‖Bφ‖) * Real.exp (-β * ‖z - w‖ ^ 2)) =
          fun w ↦ ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2) - ‖Bφ‖ * Real.exp (-β * ‖z - w‖ ^ 2) := by
        ext w; ring
      rw [hfun, integral_sub hint_n hint_b, integral_const_mul,
        integral_exp_neg_mul_norm_sub_sq hβ z]
    have hid : (β / π) * (∫ w : ℂ, ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) - ‖Bφ‖ =
        (β / π) * ∫ w : ℂ, (‖φ w‖ - ‖Bφ‖) * Real.exp (-β * ‖z - w‖ ^ 2) := by
      rw [h1]; field_simp [hβ.ne', Real.pi_pos.ne']
    rw [hid]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hosc_bound
    refine integral_mono (hint_diff.congr (.of_forall fun _ ↦ by dsimp only; ring)) hint_osc
      fun w ↦ ?_
    dsimp only; gcongr; exact norm_sub_norm_le (φ w) Bφ
  exact ⟨hosc_bound, hnonneg, hupper⟩

/-- Cross-scale difference bound on $\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for all `α > 0` and
`β > 0`, there exists `K > 0` such that
`‖gaussianHeatTransform β φ z - gaussianHeatTransform α φ z‖ ≤ K * ‖φ‖_{BMO}` for all
`φ ∈ BMO(ℂ, dA)` and `z : ℂ`. -/
theorem exists_norm_gaussianHeatTransform_sub_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ K > 0, ∀ φ : ℂ → ℂ, TauCeti.MemBMO φ volume → ∀ z : ℂ,
      ‖gaussianHeatTransform β φ z - gaussianHeatTransform α φ z‖ ≤
        K * (TauCeti.bmoSeminorm φ volume).toReal := by
  obtain ⟨Mα, _, hMα⟩ := exists_gaussianHeat_ball_one_oscillation_bound hα
  obtain ⟨Mβ, _, hMβ⟩ := exists_gaussianHeat_ball_one_oscillation_bound hβ
  refine ⟨Mβ + Mα, by positivity, fun φ hφ z ↦ ?_⟩
  have h1 := norm_gaussianHeatTransform_sub_setAverage_ball_one_le hβ hφ z (hMβ φ hφ z).2
  have h2 := norm_gaussianHeatTransform_sub_setAverage_ball_one_le hα hφ z (hMα φ hφ z).2
  have htri : ‖gaussianHeatTransform β φ z - gaussianHeatTransform α φ z‖ ≤
      ‖gaussianHeatTransform β φ z - ⨍ ζ in ball z 1, φ ζ‖ +
        ‖gaussianHeatTransform α φ z - ⨍ ζ in ball z 1, φ ζ‖ := by
    simpa only [sub_sub_sub_cancel_right] using
      norm_sub_le (gaussianHeatTransform β φ z - ⨍ ζ in ball z 1, φ ζ)
        (gaussianHeatTransform α φ z - ⨍ ζ in ball z 1, φ ζ)
  linarith

/-! ### 3. $L^\infty$ Invariance Across Scales and Modulus -/

private lemma exists_forall_norm_le_of_memLp_top_of_continuous {f : ℂ → ℂ} (hcont : Continuous f)
    (hf : MemLp f ∞ volume) : ∃ A ≥ 0, ∀ z : ℂ, ‖f z‖ ≤ A := by
  refine ⟨(eLpNorm f ∞ volume).toReal, ENNReal.toReal_nonneg, fun z₀ ↦ ?_⟩
  by_contra! hgt
  have hU_pos : volume {z : ℂ | (eLpNorm f ∞ volume).toReal < ‖f z‖} ≠ 0 :=
    (isOpen_lt continuous_const hcont.norm).measure_ne_zero volume ⟨z₀, hgt⟩
  have hae : ∀ᵐ z : ℂ ∂volume, ‖f z‖ ≤ (eLpNorm f ∞ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with z hz
    simpa [toReal_eNorm] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
      (hz.trans eLpNormEssSup_le_eLpNorm_top)
  exact hU_pos (measure_mono_null (fun _ hz ↦ not_le.mpr hz) (ae_iff.mp hae))

private lemma memLp_top_gaussianHeatTransform_of_memBMO_of_memLp_top {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume)
    (hLp : MemLp (gaussianHeatTransform α φ) ∞ volume) :
    MemLp (gaussianHeatTransform β φ) ∞ volume := by
  obtain ⟨A, _, hA⟩ := exists_forall_norm_le_of_memLp_top_of_continuous
    (continuous_gaussianHeatTransform_of_memBMO hα hφ) hLp
  obtain ⟨K, _, hK⟩ := exists_norm_gaussianHeatTransform_sub_le hα hβ
  refine memLp_top_of_bound (continuous_gaussianHeatTransform_of_memBMO hβ hφ).aestronglyMeasurable
    (A + K * (TauCeti.bmoSeminorm φ volume).toReal) (.of_forall fun z ↦ ?_)
  have htri : ‖gaussianHeatTransform β φ z‖ ≤ ‖gaussianHeatTransform α φ z‖ +
      ‖gaussianHeatTransform β φ z - gaussianHeatTransform α φ z‖ := by
    simpa only [add_sub_cancel] using norm_add_le (gaussianHeatTransform α φ z)
      (gaussianHeatTransform β φ z - gaussianHeatTransform α φ z)
  linarith [hA z, hK φ hφ z]

/-- Scale invariance of $L^\infty$ boundedness for Gaussian heat transforms on
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for all `α > 0`, `β > 0`, and `φ ∈ BMO(ℂ, dA)`,
`gaussianHeatTransform α φ` belongs to `L^∞(ℂ, dA)` if and only if `gaussianHeatTransform β φ`
belongs to `L^∞(ℂ, dA)`. -/
theorem memLp_top_gaussianHeatTransform_iff_of_memBMO {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) :
    MemLp (gaussianHeatTransform α φ) ∞ volume ↔ MemLp (gaussianHeatTransform β φ) ∞ volume :=
  ⟨memLp_top_gaussianHeatTransform_of_memBMO_of_memLp_top hα hβ hφ,
    memLp_top_gaussianHeatTransform_of_memBMO_of_memLp_top hβ hα hφ⟩

private lemma norm_gaussianHeatTransform_ofReal_norm_eq_re {β : ℝ} (hβ : 0 < β) (φ : ℂ → ℂ)
    (z : ℂ) :
    ‖gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z‖ =
      (gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ)) z).re := by
  have hnn : 0 ≤ (β / π) * ∫ w : ℂ, ‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  rw [gaussianHeatTransform_ofReal, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hnn]

/-- Modulus invariance of $L^\infty$ boundedness for Gaussian heat transforms on
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for every `β > 0` and `φ ∈ BMO(ℂ, dA)`,
`gaussianHeatTransform β φ` belongs to `L^∞(ℂ, dA)` if and only if
`gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ))` belongs to `L^∞(ℂ, dA)`. -/
theorem memLp_top_gaussianHeatTransform_iff_norm_of_memBMO {β : ℝ} (hβ : 0 < β) {φ : ℂ → ℂ}
    (hφ : TauCeti.MemBMO φ volume) :
    MemLp (gaussianHeatTransform β φ) ∞ volume ↔
      MemLp (gaussianHeatTransform β (fun w ↦ (‖φ w‖ : ℂ))) ∞ volume := by
  obtain ⟨C, _, hC⟩ := exists_gaussianHeat_oscillation_bound hβ
  have hφ_norm_bmo : TauCeti.MemBMO (fun w ↦ (‖φ w‖ : ℂ)) volume :=
    hφ.comp_lipschitz (Complex.isometry_ofReal.lipschitzWith.comp lipschitzWith_one_norm)
  constructor
  · intro hLp
    obtain ⟨A, _, hA⟩ := exists_forall_norm_le_of_memLp_top_of_continuous
      (continuous_gaussianHeatTransform_of_memBMO hβ hφ) hLp
    refine memLp_top_of_bound
      (continuous_gaussianHeatTransform_of_memBMO hβ hφ_norm_bmo).aestronglyMeasurable
      (A + C * (TauCeti.bmoSeminorm φ volume).toReal) (.of_forall fun z ↦ ?_)
    rw [norm_gaussianHeatTransform_ofReal_norm_eq_re hβ]
    linarith [(hC φ hφ z).2.2, hA z]
  · intro hLp
    obtain ⟨A, _, hA⟩ := exists_forall_norm_le_of_memLp_top_of_continuous
      (continuous_gaussianHeatTransform_of_memBMO hβ hφ_norm_bmo) hLp
    refine memLp_top_of_bound
      (continuous_gaussianHeatTransform_of_memBMO hβ hφ).aestronglyMeasurable A
      (.of_forall fun z ↦ ?_)
    have hz := hA z
    rw [norm_gaussianHeatTransform_ofReal_norm_eq_re hβ] at hz
    linarith [(hC φ hφ z).2.1]

/-- Parameter invariance of $L^\infty$ boundedness for $t$-Berezin transforms on
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for all `α > 0`, `s > 0`, `t > 0`, and `φ ∈ BMO(ℂ, dA)`,
`berezinFun α s φ` belongs to `L^∞(ℂ, dA)` if and only if `berezinFun α t φ` belongs to
`L^∞(ℂ, dA)`. -/
theorem memLp_top_berezinFun_iff_of_memBMO {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) :
    MemLp (berezinFun α s φ) ∞ volume ↔ MemLp (berezinFun α t φ) ∞ volume :=
  memLp_top_gaussianHeatTransform_iff_of_memBMO (by positivity) (by positivity) hφ

/-- Modulus invariance of $L^\infty$ boundedness for $t$-Berezin transforms on
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for all `α > 0`, `t > 0`, and `φ ∈ BMO(ℂ, dA)`,
`berezinFun α t φ` belongs to `L^∞(ℂ, dA)` if and only if
`berezinFun α t (fun w ↦ (‖φ w‖ : ℂ))` belongs to `L^∞(ℂ, dA)`. -/
theorem memLp_top_berezinFun_iff_norm_of_memBMO {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) :
    MemLp (berezinFun α t φ) ∞ volume ↔
      MemLp (berezinFun α t (fun w ↦ (‖φ w‖ : ℂ))) ∞ volume :=
  memLp_top_gaussianHeatTransform_iff_norm_of_memBMO (by positivity) hφ

/-! ### 4. Semigroup Convolution and Vitali $C_0(\mathbb{C})$ Scale Invariance -/

private lemma complete_square_gaussian_exponent {α β : ℝ} (hα : 0 < α) (hβlt : β < α)
    (v u : ℂ) :
    -α * ‖v - u‖ ^ 2 - (α * β / (α - β)) * ‖u‖ ^ 2 =
      -β * ‖v‖ ^ 2 + -(α + α * β / (α - β)) * ‖(((α - β) / α : ℝ) : ℂ) * v - u‖ ^ 2 := by
  have hsub0 : α - β ≠ 0 := sub_ne_zero.mpr hβlt.ne'
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hα.ne', hsub0]; ring

/-- Planar Gaussian semigroup convolution identity on $\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$:
for `0 < β < α` and `γ = α * β / (α - β)`, `gaussianHeatTransform β φ` is the Gaussian
convolution of `gaussianHeatTransform α φ` at parameter `γ`. -/
theorem gaussianHeatTransform_eq_convolution_of_memBMO {α β : ℝ} (hβ : 0 < β) (hβlt : β < α)
    {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) (z : ℂ) :
    gaussianHeatTransform β φ z =
      (((α * β / (α - β) : ℝ) : ℂ) / π) *
        ∫ u : ℂ, gaussianHeatTransform α φ (z - u) *
          (Real.exp (-(α * β / (α - β)) * ‖u‖ ^ 2) : ℂ) := by
  have hα : 0 < α := hβ.trans hβlt
  have hsub_pos : 0 < α - β := sub_pos.mpr hβlt
  set γ : ℝ := α * β / (α - β)
  have hγ : 0 < γ := by positivity
  have hαγ : 0 < α + γ := by positivity
  set c : ℝ := (α - β) / α
  let H : ℂ → ℂ → ℂ := fun u w ↦ φ w * (Real.exp (-α * ‖z - u - w‖ ^ 2 - γ * ‖u‖ ^ 2) : ℂ)
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) :=
    (hφ.locallyIntegrable.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul (by fun_prop)
  have hexp_split : ∀ u w : ℂ, Real.exp (-α * ‖z - u - w‖ ^ 2 - γ * ‖u‖ ^ 2) =
      Real.exp (-β * ‖z - w‖ ^ 2) * Real.exp (-(α + γ) * ‖(c : ℂ) * (z - w) - u‖ ^ 2) :=
    fun u w ↦ by
      rw [show z - u - w = (z - w) - u by abel,
        complete_square_gaussian_exponent hα hβlt (z - w) u, Real.exp_add]
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine ⟨hH_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hH_meas.eNorm]
    have hinner : ∀ w : ℂ, (∫⁻ u : ℂ, ‖H u w‖ₑ ∂volume) =
        ENNReal.ofReal (π / (α + γ)) * ENNReal.ofReal (‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) :=
      fun w ↦ by
        have hnorm : ∀ u : ℂ, ‖H u w‖ₑ =
            ENNReal.ofReal (‖φ w‖ * Real.exp (-β * ‖z - w‖ ^ 2)) *
              ENNReal.ofReal (Real.exp (-(α + γ) * ‖(c : ℂ) * (z - w) - u‖ ^ 2)) := fun u ↦ by
          rw [← ofReal_norm]; dsimp only [H]
          rw [norm_mul_ofReal_exp, hexp_split u w, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
        simp_rw [hnorm]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_norm_sub_sq hαγ _)
            (ae_of_all _ fun _ ↦ by positivity),
          integral_exp_neg_mul_norm_sub_sq hαγ, mul_comm]
    simp_rw [Function.uncurry_apply_pair, hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_mul_exp_of_memBMO hβ hφ z)
        (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h_rhs : ((γ : ℂ) / π) * (∫ u : ℂ, gaussianHeatTransform α φ (z - u) *
      (Real.exp (-γ * ‖u‖ ^ 2) : ℂ)) =
      ((γ : ℂ) / π) * ((α / π : ℂ) * ∫ u : ℂ, ∫ w : ℂ, H u w) := by
    congr 1
    simp_rw [gaussianHeatTransform_apply, mul_assoc]
    rw [integral_const_mul]; congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [H]; rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun w ↦ by
      dsimp only; rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring)
  rw [h_rhs, integral_integral_swap hH_int]
  have h_eval_w : ∀ w : ℂ, (∫ u : ℂ, H u w) =
      (π / ((α + γ : ℝ) : ℂ)) * (φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) := fun w ↦ by
    have hfun : (fun u : ℂ ↦ H u w) = fun u : ℂ ↦
        (φ w * (Real.exp (-β * ‖z - w‖ ^ 2) : ℂ)) *
          (Real.exp (-(α + γ) * ‖(c : ℂ) * (z - w) - u‖ ^ 2) : ℂ) := by
      ext u; dsimp only [H]; rw [hexp_split u w, Complex.ofReal_mul, mul_assoc]
    rw [hfun, integral_const_mul, integral_complex_ofReal,
      integral_exp_neg_mul_norm_sub_sq hαγ, mul_comm, Complex.ofReal_div]
  simp_rw [h_eval_w, integral_const_mul, gaussianHeatTransform_apply, ← mul_assoc]
  congr 1
  have hcoef : (γ / π) * (α / π) * (π / (α + γ)) = β / π := by
    dsimp only [γ]; field_simp [hα.ne', hsub_pos.ne', Real.pi_pos.ne']; ring
  exact_mod_cast hcoef.symm

private lemma exists_forall_norm_le_of_continuous_of_tendsto_cocompact {f : ℂ → ℂ}
    (hf : Continuous f) (hc0 : Tendsto f (cocompact ℂ) (𝓝 0)) :
    ∃ B ≥ 0, ∀ z : ℂ, ‖f z‖ ≤ B := by
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (hc0 (ball_mem_nhds 0 zero_lt_one)) (0 : ℂ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image hf.norm.continuousOn
  refine ⟨max 1 M, by positivity, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : ℂ) r
  · exact (hM ⟨z, hz, rfl⟩).trans (le_max_right 1 M)
  · have hz' : f z ∈ ball (0 : ℂ) 1 := hr hz
    rw [mem_ball, dist_zero_right] at hz'
    exact hz'.le.trans (le_max_left 1 M)

private lemma isCountablyGenerated_cocompact_complex : (cocompact ℂ).IsCountablyGenerated := by
  rw [← comap_dist_left_atTop_eq_cocompact (0 : ℂ)]; infer_instance

private lemma tendsto_sub_right_cocompact (u : ℂ) :
    Tendsto (fun z : ℂ ↦ z - u) (cocompact ℂ) (cocompact ℂ) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) (Filter.tendsto_atTop.mpr fun b ↦ ?_)
  filter_upwards [(tendsto_dist_right_cocompact_atTop (0 : ℂ)).eventually_ge_atTop (b + ‖u‖)]
    with z hz
  rw [dist_zero_right] at hz ⊢
  linarith [show ‖z‖ ≤ ‖z - u‖ + ‖u‖ by simpa using norm_add_le (z - u) u]

private lemma tendsto_cocompact_gaussianHeatTransform_of_lt {α β : ℝ} (hβ : 0 < β)
    (hβlt : β < α) {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume)
    (hc0 : Tendsto (gaussianHeatTransform α φ) (cocompact ℂ) (𝓝 0)) :
    Tendsto (gaussianHeatTransform β φ) (cocompact ℂ) (𝓝 0) := by
  have : (cocompact ℂ).IsCountablyGenerated := isCountablyGenerated_cocompact_complex
  have hα : 0 < α := hβ.trans hβlt
  set f := gaussianHeatTransform α φ
  have hf_cont := continuous_gaussianHeatTransform_of_memBMO hα hφ
  obtain ⟨B, _, hB⟩ := exists_forall_norm_le_of_continuous_of_tendsto_cocompact hf_cont hc0
  set γ : ℝ := α * β / (α - β)
  have hγ : 0 < γ := div_pos (mul_pos hα hβ) (sub_pos.mpr hβlt)
  have hconv : gaussianHeatTransform β φ = fun z : ℂ ↦
      ((γ : ℂ) / π) * ∫ u : ℂ, f (z - u) * (Real.exp (-γ * ‖u‖ ^ 2) : ℂ) :=
    funext (gaussianHeatTransform_eq_convolution_of_memBMO hβ hβlt hφ)
  rw [hconv]
  suffices hlim : Tendsto
      (fun z : ℂ ↦ ∫ u : ℂ, f (z - u) * (Real.exp (-γ * ‖u‖ ^ 2) : ℂ))
      (cocompact ℂ) (𝓝 (∫ _u : ℂ, (0 : ℂ))) by
    have h0 := hlim.const_mul ((γ : ℂ) / π)
    rwa [integral_zero, mul_zero] at h0
  have hint_dom : Integrable (fun u : ℂ ↦ B * Real.exp (-γ * ‖u‖ ^ 2)) volume :=
    ((integrable_exp_neg_mul_norm_sub_sq hγ 0).const_mul B).congr
      (.of_forall fun u ↦ by dsimp only; rw [zero_sub, norm_neg])
  have hker_cont : Continuous (fun u : ℂ ↦ (Real.exp (-γ * ‖u‖ ^ 2) : ℂ)) := by fun_prop
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable
      (fun u : ℂ ↦ f (z - u) * (Real.exp (-γ * ‖u‖ ^ 2) : ℂ)) volume := fun z ↦
    ((hf_cont.comp (continuous_const.sub continuous_id)).mul hker_cont).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℂ ↦ B * Real.exp (-γ * ‖u‖ ^ 2))
    (.of_forall hF_meas)
    (.of_forall fun z ↦ .of_forall fun u ↦ ?_) hint_dom (.of_forall fun u ↦ ?_)
  · rw [norm_mul_ofReal_exp]; gcongr; exact hB (z - u)
  · have hu := (hc0.comp (tendsto_sub_right_cocompact u)).mul_const
      (Real.exp (-γ * ‖u‖ ^ 2) : ℂ)
    rwa [zero_mul] at hu

private lemma memBMO_comp_add_right {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) (z : ℂ) :
    TauCeti.MemBMO (fun u : ℂ ↦ φ (u + z)) volume := by
  have hmap : Measure.map (Homeomorph.addRight z) (volume : Measure ℂ) = volume :=
    map_add_right_eq_self volume z
  have hli : LocallyIntegrable (fun u : ℂ ↦ φ (u + z)) volume :=
    (locallyIntegrable_map_homeomorph (Homeomorph.addRight z)).mp
      (hmap.symm ▸ hφ.locallyIntegrable)
  refine TauCeti.memBMO_iff.mpr ⟨hli, ?_⟩
  rw [TauCeti.bmoSeminorm_comp_add_right]; exact hφ.bmoSeminorm_lt_top

private lemma re_neg_mul_ofReal_norm_sq (ζ u : ℂ) :
    (-ζ * (‖u‖ ^ 2 : ℂ)).re = -ζ.re * ‖u‖ ^ 2 := by
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma norm_mul_cexp_neg_norm_sq (a ζ u : ℂ) :
    ‖a * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖ = ‖a‖ * Real.exp (-ζ.re * ‖u‖ ^ 2) := by
  rw [norm_mul, Complex.norm_exp, re_neg_mul_ofReal_norm_sq]

private lemma differentiableOn_holomorphicGaussianHeat {ψ : ℂ → ℂ}
    (hψ : TauCeti.MemBMO ψ volume) :
    DifferentiableOn ℂ
      (fun ζ : ℂ ↦ (ζ / π) * ∫ u : ℂ, ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ)))
      {ζ : ℂ | 0 < ζ.re} := by
  refine DifferentiableOn.mul (differentiable_id.div_const (π : ℂ)).differentiableOn
    fun ζ₀ (hζ₀ : 0 < ζ₀.re) ↦ ?_
  set δ : ℝ := ζ₀.re / 2
  have hδ : 0 < δ := half_pos hζ₀
  let s : Set ℂ := {ζ : ℂ | δ < ζ.re}
  have hs : s ∈ 𝓝 ζ₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hζ₀)
  let G : ℂ → ℂ → ℂ := fun ζ u ↦ ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))
  let G' : ℂ → ℂ → ℂ := fun ζ u ↦ ψ u * (Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ)) * -(‖u‖ ^ 2 : ℂ))
  let bound : ℂ → ℝ := fun u ↦ (2 / δ) * (‖ψ u‖ * Real.exp (-(δ / 2) * ‖0 - u‖ ^ 2))
  have hG_int : Integrable (G ζ₀) volume := by
    have hm : AEStronglyMeasurable (G ζ₀) volume :=
      hψ.locallyIntegrable.aestronglyMeasurable.mul (by fun_prop)
    rw [← integrable_norm_iff hm]
    refine (integrable_norm_mul_exp_of_memBMO hζ₀ hψ 0).congr (.of_forall fun u ↦ ?_)
    dsimp only [G]; rw [norm_mul_cexp_neg_norm_sq, zero_sub, norm_neg]
  have h_bound : ∀ᵐ u ∂volume, ∀ ζ ∈ s, ‖G' ζ u‖ ≤ bound u := by
    refine .of_forall fun u ζ (hζ : δ < ζ.re) ↦ ?_
    have h1 : (δ / 2) * ‖u‖ ^ 2 ≤ Real.exp ((δ / 2) * ‖u‖ ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h2 : ‖u‖ ^ 2 ≤ (2 / δ) * Real.exp ((δ / 2) * ‖u‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    have hu_sq : ‖u‖ ^ 2 * Real.exp (-δ * ‖u‖ ^ 2) ≤ (2 / δ) * Real.exp (-(δ / 2) * ‖u‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hexp_le : Real.exp (-ζ.re * ‖u‖ ^ 2) ≤ Real.exp (-δ * ‖u‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖u‖])
    dsimp only [G', bound]
    rw [← mul_assoc, norm_mul, norm_mul_cexp_neg_norm_sq, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg u), zero_sub, norm_neg]
    calc ‖ψ u‖ * Real.exp (-ζ.re * ‖u‖ ^ 2) * ‖u‖ ^ 2
        ≤ ‖ψ u‖ * Real.exp (-δ * ‖u‖ ^ 2) * ‖u‖ ^ 2 := by gcongr
      _ = ‖ψ u‖ * (‖u‖ ^ 2 * Real.exp (-δ * ‖u‖ ^ 2)) := by ring
      _ ≤ ‖ψ u‖ * ((2 / δ) * Real.exp (-(δ / 2) * ‖u‖ ^ 2)) := by gcongr
      _ = (2 / δ) * (‖ψ u‖ * Real.exp (-(δ / 2) * ‖u‖ ^ 2)) := by ring
  have h_diff : ∀ᵐ u ∂volume, ∀ ζ ∈ s, HasDerivAt (G · u) (G' ζ u) ζ :=
    .of_forall fun u ζ _ ↦
      ((by simpa using (hasDerivAt_id ζ).neg.mul_const (‖u‖ ^ 2 : ℂ) :
        HasDerivAt (fun w : ℂ ↦ -w * (‖u‖ ^ 2 : ℂ)) (-(‖u‖ ^ 2 : ℂ)) ζ).cexp).const_mul (ψ u)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (.of_forall fun _ ↦ hψ.locallyIntegrable.aestronglyMeasurable.mul (by fun_prop))
    hG_int (hψ.locallyIntegrable.aestronglyMeasurable.mul (by fun_prop)) h_bound
    ((integrable_norm_mul_exp_of_memBMO (half_pos hδ) hψ 0).const_mul (2 / δ))
    h_diff).2.differentiableAt.differentiableWithinAt

private lemma isLocallyBoundedOn_holomorphicGaussianHeat {φ : ℂ → ℂ}
    (hφ : TauCeti.MemBMO φ volume) {A_avg : ℝ}
    (havg_le : ∀ z : ℂ, ‖⨍ ζ in ball z 1, φ ζ‖ ≤ A_avg) (zseq : ℕ → ℂ) :
    TauCeti.IsLocallyBoundedOn
      (fun n ζ ↦ (ζ / π) * ∫ u : ℂ, φ (u + zseq n) * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ)))
      {ζ : ℂ | 0 < ζ.re} := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKΩ hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
  obtain ⟨ζmin, hζminK, hζmin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  set δ : ℝ := ζmin.re
  have hδ : 0 < δ := hKΩ hζminK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R : ℝ := max R₀ 1
  obtain ⟨Mδ, _, hMδ⟩ := exists_gaussianHeat_ball_one_oscillation_bound hδ
  refine ⟨(R / δ) * (Mδ * (TauCeti.bmoSeminorm φ volume).toReal + A_avg), fun n ζ hζK ↦ ?_⟩
  have hζ_re : δ ≤ ζ.re := hζmin hζK
  have hζ_norm : ‖ζ‖ ≤ R := (hR₀ ζ hζK).trans (le_max_left R₀ 1)
  set ψ : ℂ → ℂ := fun u ↦ φ (u + zseq n)
  have hψ_bmo := memBMO_comp_add_right hφ (zseq n)
  set c_n : ℂ := ⨍ u in ball (0 : ℂ) 1, ψ u
  have hc_eq : c_n = ⨍ w in ball (zseq n) 1, φ w := by
    have hpre : (MeasurableEquiv.addRight (zseq n)) ⁻¹' ball (zseq n) 1 = ball (0 : ℂ) 1 := by
      simp [preimage_add_right_ball]
    simpa [c_n, ψ, hpre] using
      TauCeti.setAverage_comp_preimage_of_map_eq_smul
        (e := MeasurableEquiv.addRight (zseq n)) (a := 1)
        (by simpa using map_add_right_eq_self (volume : Measure ℂ) (zseq n))
        one_ne_zero ENNReal.one_ne_top φ (ball (zseq n) 1)
  have hc_le : ‖c_n‖ ≤ A_avg := hc_eq ▸ havg_le (zseq n)
  obtain ⟨hint_osc, hle_osc⟩ := hMδ ψ hψ_bmo 0
  have hint_c : Integrable (fun u : ℂ ↦ ‖c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sub_sq hδ 0).const_mul ‖c_n‖
  have hint_ψζ : Integrable (fun u : ℂ ↦ ‖ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖) volume :=
    (integrable_norm_mul_exp_of_memBMO (hδ.trans_le hζ_re) hψ_bmo 0).congr
      (.of_forall fun u ↦ by dsimp only; rw [norm_mul_cexp_neg_norm_sq, zero_sub, norm_neg])
  have hint_sum : Integrable (fun u : ℂ ↦ ‖ψ u - c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2) +
      ‖c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2)) volume := hint_osc.add hint_c
  have hle1 := integral_mono hint_ψζ hint_sum fun u ↦ by
    dsimp only; rw [norm_mul_cexp_neg_norm_sq, zero_sub, norm_neg, ← add_mul]
    exact mul_le_mul (by simpa using norm_add_le (ψ u - c_n) c_n)
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖u‖])) (Real.exp_pos _).le (by positivity)
  rw [integral_add hint_osc hint_c, integral_const_mul,
    integral_exp_neg_mul_norm_sub_sq hδ 0] at hle1
  rw [TauCeti.bmoSeminorm_comp_add_right φ (zseq n)] at hle_osc
  have hosc_pi : (∫ u : ℂ, ‖ψ u - c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2)) ≤
      (π / δ) * (Mδ * (TauCeti.bmoSeminorm φ volume).toReal) := by
    calc (∫ u : ℂ, ‖ψ u - c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2))
        = (π / δ) * ((δ / π) * ∫ u : ℂ, ‖ψ u - c_n‖ * Real.exp (-δ * ‖0 - u‖ ^ 2)) := by
            field_simp [hδ.ne', Real.pi_pos.ne']
      _ ≤ (π / δ) * (Mδ * (TauCeti.bmoSeminorm φ volume).toReal) := by gcongr
  have hint_bound : (∫ u : ℂ, ‖ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖) ≤
      (π / δ) * (Mδ * (TauCeti.bmoSeminorm φ volume).toReal + A_avg) :=
    calc (∫ u : ℂ, ‖ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖)
        ≤ (π / δ) * (Mδ * (TauCeti.bmoSeminorm φ volume).toReal) + A_avg * (π / δ) :=
            hle1.trans (add_le_add hosc_pi (by gcongr))
      _ = (π / δ) * (Mδ * (TauCeti.bmoSeminorm φ volume).toReal + A_avg) := by ring
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc (‖ζ‖ / π) * ‖∫ u : ℂ, ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖
      ≤ (R / π) * (∫ u : ℂ, ‖ψ u * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))‖) := by
          gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (R / π) * ((π / δ) * (Mδ * (TauCeti.bmoSeminorm φ volume).toReal + A_avg)) := by gcongr
    _ = (R / δ) * (Mδ * (TauCeti.bmoSeminorm φ volume).toReal + A_avg) := by
          field_simp [hδ.ne', Real.pi_pos.ne']

private lemma tendsto_cocompact_gaussianHeatTransform_of_gt {α β : ℝ} (hα : 0 < α)
    (hαlt : α < β) {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume)
    (hc0 : Tendsto (gaussianHeatTransform α φ) (cocompact ℂ) (𝓝 0)) :
    Tendsto (gaussianHeatTransform β φ) (cocompact ℂ) (𝓝 0) := by
  have : (cocompact ℂ).IsCountablyGenerated := isCountablyGenerated_cocompact_complex
  have hβ : 0 < β := hα.trans hαlt
  rw [tendsto_iff_seq_tendsto]
  intro zseq hzseq
  obtain ⟨B, _, hB⟩ := exists_forall_norm_le_of_continuous_of_tendsto_cocompact
    (continuous_gaussianHeatTransform_of_memBMO hα hφ) hc0
  obtain ⟨Mα, _, hMα⟩ := exists_gaussianHeat_ball_one_oscillation_bound hα
  have havg_le : ∀ z : ℂ, ‖⨍ ζ in ball z 1, φ ζ‖ ≤
      B + Mα * (TauCeti.bmoSeminorm φ volume).toReal := fun z ↦ by
    have h1 := norm_gaussianHeatTransform_sub_setAverage_ball_one_le hα hφ z (hMα φ hφ z).2
    have htri : ‖⨍ ζ in ball z 1, φ ζ‖ ≤ ‖gaussianHeatTransform α φ z‖ +
        ‖gaussianHeatTransform α φ z - ⨍ ζ in ball z 1, φ ζ‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (gaussianHeatTransform α φ z)
        (gaussianHeatTransform α φ z - ⨍ ζ in ball z 1, φ ζ)
    linarith [hB z]
  set Ω : Set ℂ := {ζ : ℂ | 0 < ζ.re}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected Ω :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  let F : ℕ → ℂ → ℂ := fun n ζ ↦
    (ζ / π) * ∫ u : ℂ, φ (u + zseq n) * Complex.exp (-ζ * (‖u‖ ^ 2 : ℂ))
  have hF_holo : ∀ n, DifferentiableOn ℂ (F n) Ω := fun n ↦
    differentiableOn_holomorphicGaussianHeat (memBMO_comp_add_right hφ (zseq n))
  have hF_real : ∀ n : ℕ, ∀ γ : ℝ, F n (γ : ℂ) = gaussianHeatTransform γ φ (zseq n) :=
    fun n γ ↦ by
      dsimp only [F]; rw [gaussianHeatTransform_apply]; congr 1
      have hint_eq : (∫ u : ℂ, φ (u + zseq n) * Complex.exp (-(γ : ℂ) * (‖u‖ ^ 2 : ℂ))) =
          ∫ u : ℂ, φ (u + zseq n) * (Real.exp (-γ * ‖zseq n - (u + zseq n)‖ ^ 2) : ℂ) :=
        integral_congr_ae (.of_forall fun u ↦ by
          dsimp only; congr 1
          rw [show -(γ : ℂ) * (‖u‖ ^ 2 : ℂ) = ((-γ * ‖u‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp, show zseq n - (u + zseq n) = -u by abel, norm_neg])
      rw [hint_eq, integral_add_right_eq_self
        (fun w : ℂ ↦ φ w * (Real.exp (-γ * ‖zseq n - w‖ ^ 2) : ℂ)) (zseq n)]
  have hb := isLocallyBoundedOn_holomorphicGaussianHeat hφ havg_le zseq
  set S : Set ℂ := Complex.ofReal '' Ioc 0 α
  have hSΩ : S ⊆ Ω := by rintro _ ⟨γ, hγ, rfl⟩; exact hγ.1
  have hz₀ : ((α / 2 : ℝ) : ℂ) ∈ Ω := by simp [Ω, half_pos hα]
  have hacc : AccPt ((α / 2 : ℝ) : ℂ) (𝓟 S) := by
    rw [accPt_iff_nhds]; intro U hU
    obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
    set η : ℝ := min (ε / 2) (α / 4)
    have hη : 0 < η := lt_min (half_pos hε) (by positivity)
    refine ⟨((α / 2 + η : ℝ) : ℂ), ⟨?_, ⟨α / 2 + η, ⟨by positivity, ?_⟩, rfl⟩⟩, ?_⟩
    · apply hballU
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show α / 2 + η - α / 2 = η by ring, abs_of_pos hη]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · linarith [show η ≤ α / 4 from min_le_right _ _]
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re] at hre; linarith
  have hpoint : ∀ ζ ∈ S, Tendsto (fun n ↦ F n ζ) atTop (𝓝 (0 : ℂ)) := by
    rintro _ ⟨γ, ⟨hγ_pos, hγ_le⟩, rfl⟩
    simp_rw [hF_real]
    rcases eq_or_lt_of_le hγ_le with rfl | hγ_lt
    · exact hc0.comp hzseq
    · exact (tendsto_cocompact_gaussianHeatTransform_of_lt hγ_pos hγ_lt hφ hc0).comp hzseq
  obtain ⟨q, hq, hqS, hconv⟩ :=
    TauCeti.vitali_of_tendsto hΩ hconn hF_holo hb hSΩ hz₀ hacc (g := fun _ ↦ 0) hpoint
  have hq0 : Ω.EqOn q (fun _ ↦ 0) :=
    (hq.analyticOnNhd hΩ).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_const (v := (0 : ℂ))) hconn hz₀
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz ↦ hqS hz)
  have hβΩ : (β : ℂ) ∈ Ω := by simp [Ω, hβ]
  have hconvβ := hconv.tendsto_at hβΩ
  rw [hq0 hβΩ] at hconvβ
  change Tendsto (fun n ↦ gaussianHeatTransform β φ (zseq n)) atTop (𝓝 0)
  simpa only [hF_real] using hconvβ

/-- Scale invariance of vanishing at infinity for Gaussian heat transforms on
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for all `α > 0`, `β > 0`, and `φ ∈ BMO(ℂ, dA)`,
`gaussianHeatTransform α φ` tends to `0` along `cocompact ℂ` if and only if
`gaussianHeatTransform β φ` tends to `0` along `cocompact ℂ`. -/
theorem tendsto_cocompact_gaussianHeatTransform_iff_of_memBMO {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) :
    Tendsto (gaussianHeatTransform α φ) (cocompact ℂ) (𝓝 0) ↔
      Tendsto (gaussianHeatTransform β φ) (cocompact ℂ) (𝓝 0) := by
  have himp : ∀ {γ₁ γ₂ : ℝ}, 0 < γ₁ → 0 < γ₂ →
      Tendsto (gaussianHeatTransform γ₁ φ) (cocompact ℂ) (𝓝 0) →
        Tendsto (gaussianHeatTransform γ₂ φ) (cocompact ℂ) (𝓝 0) := by
    intro γ₁ γ₂ hγ₁ hγ₂ hc0
    rcases lt_trichotomy γ₂ γ₁ with hlt | rfl | hgt
    · exact tendsto_cocompact_gaussianHeatTransform_of_lt hγ₂ hlt hφ hc0
    · exact hc0
    · exact tendsto_cocompact_gaussianHeatTransform_of_gt hγ₁ hgt hφ hc0
  exact ⟨himp hα hβ, himp hβ hα⟩

/-- Scale invariance of $C_0(\mathbb{C})$ membership for Gaussian heat transforms on
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for all `α > 0`, `β > 0`, and `φ ∈ BMO(ℂ, dA)`,
`gaussianHeatTransform α φ` lifts to `C₀(ℂ, ℂ)` if and only if `gaussianHeatTransform β φ` lifts
to `C₀(ℂ, ℂ)`. -/
theorem exists_c0_gaussianHeatTransform_iff_of_memBMO {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) :
    (∃ h : C₀(ℂ, ℂ), ⇑h = gaussianHeatTransform α φ) ↔
      (∃ h : C₀(ℂ, ℂ), ⇑h = gaussianHeatTransform β φ) := by
  have hc0_iff : ∀ {γ : ℝ}, 0 < γ →
      ((∃ h : C₀(ℂ, ℂ), ⇑h = gaussianHeatTransform γ φ) ↔
        Tendsto (gaussianHeatTransform γ φ) (cocompact ℂ) (𝓝 0)) := fun {γ} hγ ↦
    ⟨fun ⟨h, hh⟩ ↦ hh ▸ zero_at_infty h,
      fun ht ↦ ⟨⟨⟨gaussianHeatTransform γ φ, continuous_gaussianHeatTransform_of_memBMO hγ hφ⟩,
        ht⟩, rfl⟩⟩
  rw [hc0_iff hα, hc0_iff hβ]
  exact tendsto_cocompact_gaussianHeatTransform_iff_of_memBMO hα hβ hφ

/-- Parameter invariance of vanishing at infinity for $t$-Berezin transforms on
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for all `α > 0`, `s > 0`, `t > 0`, and `φ ∈ BMO(ℂ, dA)`,
`berezinFun α s φ` tends to `0` along `cocompact ℂ` if and only if `berezinFun α t φ` tends to `0`
along `cocompact ℂ`. -/
theorem tendsto_cocompact_berezinFun_iff_of_memBMO {α s t : ℝ} (hα : 0 < α) (hs : 0 < s)
    (ht : 0 < t) {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) :
    Tendsto (berezinFun α s φ) (cocompact ℂ) (𝓝 0) ↔
      Tendsto (berezinFun α t φ) (cocompact ℂ) (𝓝 0) :=
  tendsto_cocompact_gaussianHeatTransform_iff_of_memBMO (by positivity) (by positivity) hφ

/-- Parameter invariance of $C_0(\mathbb{C})$ membership for $t$-Berezin transforms on
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$: for all `α > 0`, `s > 0`, `t > 0`, and `φ ∈ BMO(ℂ, dA)`,
`berezinFun α s φ` lifts to `C₀(ℂ, ℂ)` if and only if `berezinFun α t φ` lifts to `C₀(ℂ, ℂ)`. -/
theorem exists_c0_berezinFun_iff_of_memBMO {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) :
    (∃ h : C₀(ℂ, ℂ), ⇑h = berezinFun α s φ) ↔
      (∃ h : C₀(ℂ, ℂ), ⇑h = berezinFun α t φ) :=
  exists_c0_gaussianHeatTransform_iff_of_memBMO (by positivity) (by positivity) hφ

/-! ### 5. Non-Vacuous Benchmark Examples -/

/-- The constant symbol `fun _ : ℂ ↦ (1 : ℂ)` belongs to $\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$
and its Gaussian heat transform belongs to $L^\infty(\mathbb{C}, \mathrm{d}A)$, yet it neither
tends to `0` along `cocompact ℂ` nor lifts to `C₀(ℂ, ℂ)`. -/
theorem memBMO_and_memLp_top_and_not_c0_gaussianHeatTransform_const_one {β : ℝ} (hβ : 0 < β) :
    TauCeti.MemBMO (fun _ : ℂ ↦ (1 : ℂ)) volume ∧
      MemLp (gaussianHeatTransform β (fun _ : ℂ ↦ (1 : ℂ))) ∞ volume ∧
      ¬ Tendsto (gaussianHeatTransform β (fun _ : ℂ ↦ (1 : ℂ))) (cocompact ℂ) (𝓝 0) ∧
      ¬ ∃ h : C₀(ℂ, ℂ), ⇑h = gaussianHeatTransform β (fun _ : ℂ ↦ (1 : ℂ)) := by
  have hconst : gaussianHeatTransform β (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) :=
    funext (gaussianHeatTransform_const hβ 1)
  have hnot_tendsto : ¬ Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (cocompact ℂ) (𝓝 0) := fun ht ↦ by
    have : (cocompact ℂ).NeBot := Filter.cocompact_neBot_iff.mpr inferInstance
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  rw [hconst]
  refine ⟨TauCeti.memBMO_const 1, memLp_top_const (1 : ℂ), hnot_tendsto, ?_⟩
  rintro ⟨h, hh⟩
  exact hnot_tendsto (hh ▸ zero_at_infty h)

/-- Explicit Gaussian heat transform of the Gaussian symbol `w ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)` for
`β > 0`. -/
theorem gaussianHeatTransform_exp_neg_norm_sq {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    gaussianHeatTransform β (fun w : ℂ ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) z =
      ((β / (β + 1) : ℝ) : ℂ) * (Real.exp (-(β / (β + 1)) * ‖z‖ ^ 2) : ℂ) := by
  have hβ1 : 0 < β + 1 := by linarith
  have hsq : ∀ w : ℂ, -‖w‖ ^ 2 + -β * ‖z - w‖ ^ 2 =
      -(β / (β + 1)) * ‖z‖ ^ 2 + -(β + 1) * ‖((β / (β + 1) : ℝ) : ℂ) * z - w‖ ^ 2 := fun w ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hβ1.ne']; ring
  rw [gaussianHeatTransform_ofReal]
  have hfun : (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2) * Real.exp (-β * ‖z - w‖ ^ 2)) =
      fun w : ℂ ↦ Real.exp (-(β / (β + 1)) * ‖z‖ ^ 2) *
        Real.exp (-(β + 1) * ‖((β / (β + 1) : ℝ) : ℂ) * z - w‖ ^ 2) := by
    ext w; rw [← Real.exp_add, hsq w, Real.exp_add]
  rw [hfun, integral_const_mul, integral_exp_neg_mul_norm_sub_sq hβ1]
  push_cast
  have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hβ1c : (β : ℂ) + 1 ≠ 0 := by exact_mod_cast hβ1.ne'
  field_simp [hπ0, hβ1c]

/-- The non-zero Gaussian symbol `w ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)` belongs to
$\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$ and its Gaussian heat transform is non-zero and lifts to
`C₀(ℂ, ℂ)` for every `β > 0`. -/
theorem memBMO_and_exists_c0_gaussianHeatTransform_exp_neg_norm_sq {β : ℝ} (hβ : 0 < β) :
    TauCeti.MemBMO (fun w : ℂ ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) volume ∧
      gaussianHeatTransform β (fun w : ℂ ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) 0 ≠ 0 ∧
      ∃ h : C₀(ℂ, ℂ),
        ⇑h = gaussianHeatTransform β (fun w : ℂ ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) := by
  set φ : ℂ → ℂ := fun w ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)
  have hLp : MemLp φ ∞ volume :=
    memLp_top_of_bound (by fun_prop) 1 (.of_forall fun w ↦ by
      dsimp only [φ]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖]))
  have hφ_bmo : TauCeti.MemBMO φ volume := hLp.memBMO
  have hne0 : gaussianHeatTransform β φ 0 ≠ 0 := by
    rw [gaussianHeatTransform_exp_neg_norm_sq hβ 0, norm_zero, sq, mul_zero, mul_zero,
      Real.exp_zero, Complex.ofReal_one, mul_one]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have htendsto : Tendsto (gaussianHeatTransform β φ) (cocompact ℂ) (𝓝 0) := by
    have hγ : 0 < β / (β + 1) := by positivity
    have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) (cocompact ℂ) atTop := by
      simpa [dist_zero_right] using tendsto_dist_right_cocompact_atTop (0 : ℂ)
    have h1 : Tendsto (fun z : ℂ ↦ (β / (β + 1)) * ‖z‖ ^ 2) (cocompact ℂ) atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hγ).comp hnorm
    have h2 : Tendsto (fun z : ℂ ↦ (Real.exp (-((β / (β + 1)) * ‖z‖ ^ 2)) : ℂ))
        (cocompact ℂ) (𝓝 0) :=
      (Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0)).comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1)
    have h3 := h2.const_mul ((β / (β + 1) : ℝ) : ℂ)
    rw [mul_zero] at h3
    refine h3.congr fun z ↦ ?_
    rw [gaussianHeatTransform_exp_neg_norm_sq hβ z, neg_mul]
  exact ⟨hφ_bmo, hne0, ⟨⟨gaussianHeatTransform β φ,
    continuous_gaussianHeatTransform_of_memBMO hβ hφ_bmo⟩, htendsto⟩, rfl⟩

end Complex
