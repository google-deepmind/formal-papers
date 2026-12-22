module

public import PaperLib.Analysis.LiebThirring.HoffmannOstenhof

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Normalized Gaussian State and Density-Matrix Equality Witness

Constructs the normalized radial Gaussian state `g(x) = (2 / π)^(d / 4) * exp (-‖x‖²)` on an
arbitrary nontrivial finite-dimensional real inner product space `E` of dimension `d ≥ 1`, lifts it
into `TauCeti.W1p (volume : Measure E) ⊤ 2`, and computes its exact rank-one density-matrix
invariants and Hoffmann–Ostenhof equality.

## Main declarations

* `LiebThirring.gaussianStateFun`: explicit real Gaussian `x ↦ (2 / π)^(d / 4) * exp (-‖x‖²)`.
* `LiebThirring.gaussianW1p`, `LiebThirring.gaussianW1p_value_ae`,
  `LiebThirring.gaussianW1p_gradient_ae`, `LiebThirring.norm_gaussianW1p_eq_one`,
  `LiebThirring.norm_gradient_gaussianW1p_sq`: Sobolev `W^{1,2}(E; ℝ)` representative of `g`
  with `‖g‖₂ = 1` and `‖∇ g‖₂² = Module.finrank ℝ E`.
* `LiebThirring.gaussianDensityMatrix`, `LiebThirring.gaussianDensityMatrix_spec`: rank-one
  projection `γ_g` satisfying `0 ≤ γ_g ≤ 1`, `γ_g.nuclearENorm = 1`, `oneBodyDensity γ_g =ᵐ g²`,
  and `0 < kineticEnergy γ_g = Module.finrank ℝ E`.
* `LiebThirring.hoffmannOstenhof_gaussian`: specialization of
  `LiebThirring.hoffmannOstenhof_rankOne` showing exact Hoffmann–Ostenhof equality for `γ_g` with
  strictly positive kinetic energy `d`.

## References

* Robert Seiringer, Jan Philip Solovej, *A simple approach to Lieb--Thirring type inequalities*,
  arXiv:2303.04504 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Gradient Real

namespace LiebThirring

section GaussianWitness

/-- Normalized Gaussian state `g(x) = (2 / π) ^ (d / 4) * exp (-‖x‖ ^ 2)` on a
real inner product space `E` of dimension `d = Module.finrank ℝ E`. -/
@[expose]
def gaussianStateFun (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : ℝ :=
  (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 4) * Real.exp (-‖x‖ ^ 2)

/-- Definitional unfolding of `gaussianStateFun`. -/
theorem gaussianStateFun_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) :
    gaussianStateFun E x =
      (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 4) * Real.exp (-‖x‖ ^ 2) := rfl

/-- Evaluation of `gaussianStateFun` at the origin `0`. -/
@[simp]
theorem gaussianStateFun_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    gaussianStateFun E 0 = (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 4) := by
  simp [gaussianStateFun_def]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_restrict_top :
    (volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E) = volume := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

private lemma ae_of_restrict_top {P : E → Prop}
    (h : ∀ᵐ x ∂(volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E), P x) :
    ∀ᵐ x ∂(volume : Measure E), P x := by rwa [volume_restrict_top] at h

private lemma setIntegral_top_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} :
    ∫ x in ((⊤ : TopologicalSpace.Opens E) : Set E), f x ∂(volume : Measure E) = ∫ x, f x := by
  rw [TopologicalSpace.Opens.coe_top, setIntegral_univ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gaussianStateFun_nonneg (x : E) : 0 ≤ gaussianStateFun E x := by
  rw [gaussianStateFun_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_gaussianStateFun : ContDiff ℝ (1 : ℕ∞) (gaussianStateFun E) := by
  have hfn : gaussianStateFun E =
      fun x : E ↦ (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 4) * Real.exp (-‖x‖ ^ 2) :=
    funext fun x ↦ gaussianStateFun_def E x
  rw [hfn]
  exact contDiff_const.mul (contDiff_norm_sq ℝ |>.neg.exp)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_gaussianStateFun (x : E) :
    ∇ (gaussianStateFun E) x = (-2 * gaussianStateFun E x) • x := by
  let c : ℝ := (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 4)
  have h1 : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    have h := TauCeti.hasGradientAt_norm_sq_sub (x₀ := (0 : E)) x
    simpa only [sub_zero, two_smul] using h
  have hfd : HasFDerivAt (fun y : E ↦ c * Real.exp (-‖y‖ ^ 2))
      ((c * (Real.exp (-‖x‖ ^ 2) * (-1))) • (innerSL ℝ ((2 : ℝ) • x))) x := by
    have hneg : HasFDerivAt (fun y : E ↦ -‖y‖ ^ 2) (-(innerSL ℝ ((2 : ℝ) • x))) x :=
      h1.hasFDerivAt.neg
    have hexp : HasFDerivAt (fun y : E ↦ Real.exp (-‖y‖ ^ 2))
        (Real.exp (-‖x‖ ^ 2) • (-(innerSL ℝ ((2 : ℝ) • x)))) x :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt x hneg
    simpa only [smul_neg, neg_smul, smul_smul, mul_neg, mul_one] using hexp.const_mul c
  have hfd_eq : HasFDerivAt (gaussianStateFun E)
      (innerSL ℝ ((-2 * gaussianStateFun E x) • x)) x := by
    have hclm : ((c * (Real.exp (-‖x‖ ^ 2) * (-1))) • (innerSL ℝ ((2 : ℝ) • x))) =
        innerSL ℝ ((-2 * gaussianStateFun E x) • x) := by
      ext y
      simp only [FunLike.coe_smul, Pi.smul_apply,
        innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, gaussianStateFun_def, c]
      ring
    exact hclm ▸ hfd
  rw [gradient, hfd_eq.fderiv]
  apply (InnerProductSpace.toDual ℝ E).injective
  ext y
  rw [LinearIsometryEquiv.apply_symm_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply]

private lemma integrable_sq_mul_exp_neg_two_mul_sq :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2)) volume := by
  have hdom : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
    simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq zero_lt_one
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
  have htsq : t ^ 2 ≤ Real.exp (t ^ 2) := by
    have := Real.add_one_le_exp (t ^ 2)
    linarith
  calc t ^ 2 * Real.exp (-2 * t ^ 2)
      ≤ Real.exp (t ^ 2) * Real.exp (-2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right htsq (Real.exp_pos _).le
    _ = Real.exp (-t ^ 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma tendsto_mul_exp_neg_two_mul_sq_atTop :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-2 * t ^ 2)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hbound : ∀ t : ℝ, ‖t * Real.exp (-2 * t ^ 2)‖ ≤ Real.exp (-t ^ 2) := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle : |t| ≤ Real.exp (t ^ 2) := by
      have h1 : |t| ≤ t ^ 2 + 1 := by
        nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      exact h1.trans (by linarith [Real.add_one_le_exp (t ^ 2)])
    calc |t| * Real.exp (-2 * t ^ 2)
        ≤ Real.exp (t ^ 2) * Real.exp (-2 * t ^ 2) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hzero : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero

private lemma integral_sq_mul_exp_neg_two_mul_sq :
    ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) = (1 / 4 : ℝ) * ∫ t : ℝ, Real.exp (-2 * t ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ t * Real.exp (-2 * t ^ 2)
  let f : ℝ → ℝ := fun t ↦ Real.exp (-2 * t ^ 2) - 4 * (t ^ 2 * Real.exp (-2 * t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s ^ 2) (-4 * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (-2)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s ^ 2))
        (Real.exp (-2 * t ^ 2) * (-4 * t)) t :=
      (Real.hasDerivAt_exp _).comp t h1
    have hmul := (hasDerivAt_id t).mul hexp
    exact hmul.congr_deriv (by dsimp only [f, id_eq]; ring)
  have hf_int : Integrable f volume :=
    (integrable_exp_neg_mul_sq (by norm_num)).sub (integrable_sq_mul_exp_neg_two_mul_sq.const_mul 4)
  have hf_zero : ∫ t : ℝ, f t = 0 := by
    have htend := intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
    have hF_eval (R : ℝ) : ∫ t in -R..R, f t = F R - F (-R) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        hf_int.intervalIntegrable
    have hF_bot : Tendsto (fun R : ℝ ↦ F (-R)) atTop (𝓝 0) := by
      have heq : (fun R : ℝ ↦ F (-R)) = fun R : ℝ ↦ -(F R) := funext fun R ↦ by
        simp only [F, neg_sq, neg_mul]
      rw [heq]
      simpa only [neg_zero] using tendsto_mul_exp_neg_two_mul_sq_atTop.neg
    have hdiff : Tendsto (fun R : ℝ ↦ F R - F (-R)) atTop (𝓝 0) := by
      simpa only [sub_zero] using tendsto_mul_exp_neg_two_mul_sq_atTop.sub hF_bot
    exact tendsto_nhds_unique (htend.congr fun R ↦ hF_eval R) hdiff
  have hsub : ∫ t : ℝ, f t =
      (∫ t : ℝ, Real.exp (-2 * t ^ 2)) - 4 * ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) := by
    rw [integral_sub (integrable_exp_neg_mul_sq (by norm_num))
      (integrable_sq_mul_exp_neg_two_mul_sq.const_mul 4), integral_const_mul]
  linarith

private lemma exp_neg_two_norm_sq_eq_prod {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-2 * ‖y‖ ^ 2) = ∏ i : Fin d, Real.exp (-2 * y.ofLp i ^ 2) := by
  rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Finset.sum_neg_distrib, neg_mul]

private lemma integrable_exp_neg_two_norm_sq_euclid (d : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * ‖y‖ ^ 2)) volume := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hprod : Integrable (fun z : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-2 * z i ^ 2)) volume := by
    simpa only [volume_pi] using
      Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
        fun _ ↦ integrable_exp_neg_mul_sq (by norm_num)
  have hcomp := hmp.integrable_comp_of_integrable hprod
  exact hcomp.congr (.of_forall fun y ↦ (exp_neg_two_norm_sq_eq_prod y).symm)

private lemma integral_exp_neg_two_norm_sq_euclid (d : ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-2 * ‖y‖ ^ 2) = (Real.pi / 2) ^ ((d : ℝ) / 2) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * ‖y‖ ^ 2)) =
      fun y ↦ (fun z : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-2 * z i ^ 2))
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm y) :=
    funext exp_neg_two_norm_sq_eq_prod
  have hcomp : ∫ y : EuclideanSpace ℝ (Fin d),
      (fun z : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-2 * z i ^ 2))
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm y) =
      ∫ z : Fin d → ℝ, ∏ i : Fin d, Real.exp (-2 * z i ^ 2) :=
    hmp.integral_comp' (fun z : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-2 * z i ^ 2))
  have hprod : ∫ z : Fin d → ℝ, ∏ i : Fin d, Real.exp (-2 * z i ^ 2) =
      (∫ t : ℝ, Real.exp (-2 * t ^ 2)) ^ d := by
    simpa only [Fintype.card_fin] using
      integral_fintype_prod_volume_eq_pow (ι := Fin d) (fun t : ℝ ↦ Real.exp (-2 * t ^ 2))
  rw [hrew, hcomp, hprod, integral_gaussian]
  have hpos : 0 ≤ Real.pi / 2 := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.pi / 2) ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_mul hpos]
  congr 1; ring

private lemma coord_sq_mul_exp_neg_two_norm_sq_eq_prod {d : ℕ} (j : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    y.ofLp j ^ 2 * Real.exp (-2 * ‖y‖ ^ 2) =
      ∏ i : Fin d,
        (if i = j then y.ofLp i ^ 2 * Real.exp (-2 * y.ofLp i ^ 2)
         else Real.exp (-2 * y.ofLp i ^ 2)) := by
  let f : Fin d → ℝ → ℝ := fun i t ↦
    if i = j then t ^ 2 * Real.exp (-2 * t ^ 2) else Real.exp (-2 * t ^ 2)
  change y.ofLp j ^ 2 * Real.exp (-2 * ‖y‖ ^ 2) = ∏ i : Fin d, f i (y.ofLp i)
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
    (fun i ↦ f i (y.ofLp i)) (Finset.mem_univ j)
  rw [← hsplit]
  have herase : ∏ i ∈ Finset.univ.erase j, f i (y.ofLp i) =
      ∏ i ∈ Finset.univ.erase j, Real.exp (-2 * y.ofLp i ^ 2) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp only [f, ite_eq_right_iff]
      intro h; exact absurd h (Finset.ne_of_mem_erase hi)
  rw [herase, exp_neg_two_norm_sq_eq_prod]
  have hprod_exp : (∏ i : Fin d, Real.exp (-2 * y.ofLp i ^ 2)) =
      Real.exp (-2 * y.ofLp j ^ 2) *
        ∏ i ∈ Finset.univ.erase j, Real.exp (-2 * y.ofLp i ^ 2) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  rw [hprod_exp]
  simp only [f, ↓reduceIte]
  ring

private lemma integrable_coord_sq_mul_exp_neg_two_norm_sq_euclid (d : ℕ) (j : Fin d) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j ^ 2 * Real.exp (-2 * ‖y‖ ^ 2))
      volume := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  let f : Fin d → ℝ → ℝ := fun i t ↦
    if i = j then t ^ 2 * Real.exp (-2 * t ^ 2) else Real.exp (-2 * t ^ 2)
  have hf_int (i : Fin d) : Integrable (f i) volume := by
    dsimp only [f]; split_ifs
    · exact integrable_sq_mul_exp_neg_two_mul_sq
    · exact integrable_exp_neg_mul_sq (by norm_num)
  have hprod : Integrable (fun z : Fin d → ℝ ↦ ∏ i : Fin d, f i (z i)) volume := by
    simpa only [volume_pi] using Integrable.fintype_prod hf_int
  have hcomp := hmp.integrable_comp_of_integrable hprod
  exact hcomp.congr (.of_forall fun y ↦ (coord_sq_mul_exp_neg_two_norm_sq_eq_prod j y).symm)

private lemma integral_coord_sq_mul_exp_neg_two_norm_sq_euclid (d : ℕ) (j : Fin d) :
    ∫ y : EuclideanSpace ℝ (Fin d), y.ofLp j ^ 2 * Real.exp (-2 * ‖y‖ ^ 2) =
      (1 / 4 : ℝ) * (Real.pi / 2) ^ ((d : ℝ) / 2) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let f : Fin d → ℝ → ℝ := fun i t ↦
    if i = j then t ^ 2 * Real.exp (-2 * t ^ 2) else Real.exp (-2 * t ^ 2)
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j ^ 2 * Real.exp (-2 * ‖y‖ ^ 2)) =
      fun y ↦ (fun z : Fin d → ℝ ↦ ∏ i : Fin d, f i (z i))
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm y) :=
    funext (coord_sq_mul_exp_neg_two_norm_sq_eq_prod j)
  have hcomp : ∫ y : EuclideanSpace ℝ (Fin d),
      (fun z : Fin d → ℝ ↦ ∏ i : Fin d, f i (z i))
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm y) =
      ∫ z : Fin d → ℝ, ∏ i : Fin d, f i (z i) :=
    hmp.integral_comp' (fun z : Fin d → ℝ ↦ ∏ i : Fin d, f i (z i))
  rw [hrew, hcomp, integral_fintype_prod_volume_eq_prod]
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
    (fun i ↦ ∫ t : ℝ, f i t) (Finset.mem_univ j)
  rw [← hsplit]
  have hf_j : ∫ t : ℝ, f j t = (1 / 4 : ℝ) * ∫ t : ℝ, Real.exp (-2 * t ^ 2) := by
    simp only [f, ↓reduceIte]; exact integral_sq_mul_exp_neg_two_mul_sq
  have hf_other : ∀ i ∈ Finset.univ.erase j, ∫ t : ℝ, f i t = ∫ t : ℝ, Real.exp (-2 * t ^ 2) :=
    fun i hi ↦ by
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp only [f, hij, ↓reduceIte]
  rw [hf_j, Finset.prod_congr rfl hf_other, mul_assoc,
    Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
      (fun _ ↦ ∫ t : ℝ, Real.exp (-2 * t ^ 2)) (Finset.mem_univ j),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_gaussian]
  have hpos : 0 ≤ Real.pi / 2 := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.pi / 2) ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_mul hpos]
  congr 2; ring

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gaussianStateFun_sq_eq (x : E) :
    gaussianStateFun E x ^ 2 =
      (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-2 * ‖x‖ ^ 2) := by
  have hpow : ((2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 4)) ^ 2 =
      (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((2 / Real.pi) ^ _) 2, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hexp : (Real.exp (-‖x‖ ^ 2)) ^ 2 = Real.exp (-2 * ‖x‖ ^ 2) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [gaussianStateFun_def, mul_pow, hpow, hexp]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_gaussianStateFun_norm_sq_eq (x : E) :
    ‖∇ (gaussianStateFun E) x‖ ^ 2 =
      4 * (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (‖x‖ ^ 2 * Real.exp (-2 * ‖x‖ ^ 2)) := by
  rw [gradient_gaussianStateFun, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg,
    abs_of_nonneg (gaussianStateFun_nonneg x), mul_pow, mul_pow, gaussianStateFun_sq_eq]
  ring

private lemma pow_inv_mul_pow_eq_one (d : ℕ) :
    (2 / Real.pi) ^ ((d : ℝ) / 2) * (Real.pi / 2) ^ ((d : ℝ) / 2) = 1 := by
  have hinv : (2 / Real.pi) ^ ((d : ℝ) / 2) = ((Real.pi / 2) ^ ((d : ℝ) / 2))⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [hinv]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne'

private lemma memLp_gaussianStateFun :
    MemLp (gaussianStateFun E) 2 (volume : Measure E) := by
  let b := (stdOrthonormalBasis ℝ E).repr
  have hmp : MeasurePreserving (⇑b) volume volume :=
    (stdOrthonormalBasis ℝ E).measurePreserving_repr
  have hint_sq : Integrable (fun x : E ↦ ‖gaussianStateFun E x‖ ^ 2) volume := by
    have heq : (fun x : E ↦ ‖gaussianStateFun E x‖ ^ 2) =
        fun x ↦ (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-2 * ‖x‖ ^ 2) := by
      ext x
      rw [Real.norm_of_nonneg (gaussianStateFun_nonneg x), gaussianStateFun_sq_eq]
    rw [heq]
    refine Integrable.const_mul ?_ _
    have hcomp := hmp.integrable_comp_of_integrable
      (integrable_exp_neg_two_norm_sq_euclid (Module.finrank ℝ E))
    refine hcomp.congr (.of_forall fun x ↦ ?_)
    simp [b.norm_map]
  exact (memLp_two_iff_integrable_sq_norm
    contDiff_gaussianStateFun.continuous.aestronglyMeasurable).mpr hint_sq

private lemma memLp_gradient_gaussianStateFun :
    MemLp (∇ (gaussianStateFun E)) 2 (volume : Measure E) := by
  let b := (stdOrthonormalBasis ℝ E).repr
  have hmp : MeasurePreserving (⇑b) volume volume :=
    (stdOrthonormalBasis ℝ E).measurePreserving_repr
  have hint_sq : Integrable (fun x : E ↦ ‖∇ (gaussianStateFun E) x‖ ^ 2) volume := by
    have heq : (fun x : E ↦ ‖∇ (gaussianStateFun E) x‖ ^ 2) =
        fun x ↦ 4 * (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (‖x‖ ^ 2 * Real.exp (-2 * ‖x‖ ^ 2)) :=
      funext gradient_gaussianStateFun_norm_sq_eq
    rw [heq]
    refine Integrable.const_mul ?_ _
    have hsum : (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
        ‖y‖ ^ 2 * Real.exp (-2 * ‖y‖ ^ 2)) =
        fun y ↦ ∑ j : Fin (Module.finrank ℝ E), y.ofLp j ^ 2 * Real.exp (-2 * ‖y‖ ^ 2) := by
      ext y; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      simp only [Real.norm_eq_abs, sq_abs]
    have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
        ‖y‖ ^ 2 * Real.exp (-2 * ‖y‖ ^ 2)) volume := by
      rw [hsum]
      exact integrable_finset_sum_real _ fun j _ ↦
        integrable_coord_sq_mul_exp_neg_two_norm_sq_euclid (Module.finrank ℝ E) j
    have hcomp := hmp.integrable_comp_of_integrable hy_int
    refine hcomp.congr (.of_forall fun x ↦ ?_)
    simp [b.norm_map]
  exact (memLp_two_iff_integrable_sq_norm
    (contDiff_gaussianStateFun.continuous_gradient (by simp)).aestronglyMeasurable).mpr hint_sq

private lemma integral_sq_gaussianStateFun :
    ∫ x : E, gaussianStateFun E x ^ 2 = 1 := by
  let b := (stdOrthonormalBasis ℝ E).measurableEquiv
  have hmp : MeasurePreserving b volume volume :=
    (stdOrthonormalBasis ℝ E).measurePreserving_measurableEquiv
  have heq : (fun x : E ↦ gaussianStateFun E x ^ 2) =
      fun x ↦ (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-2 * ‖x‖ ^ 2) :=
    funext gaussianStateFun_sq_eq
  rw [heq, integral_const_mul]
  have hcomp : ∫ x : E, Real.exp (-2 * ‖x‖ ^ 2) =
      ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), Real.exp (-2 * ‖y‖ ^ 2) := by
    have h := hmp.integral_comp' (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      Real.exp (-2 * ‖y‖ ^ 2))
    have heq' : ∫ x : E, Real.exp (-2 * ‖x‖ ^ 2) =
        ∫ x : E, Real.exp (-2 * ‖b x‖ ^ 2) :=
      integral_congr_ae (.of_forall fun x ↦ by
        simp [b, OrthonormalBasis.measurableEquiv])
    exact heq'.trans h
  rw [hcomp, integral_exp_neg_two_norm_sq_euclid, pow_inv_mul_pow_eq_one]

private lemma integral_norm_sq_gradient_gaussianStateFun :
    ∫ x : E, ‖∇ (gaussianStateFun E) x‖ ^ 2 = (Module.finrank ℝ E : ℝ) := by
  let b := (stdOrthonormalBasis ℝ E).measurableEquiv
  have hmp : MeasurePreserving b volume volume :=
    (stdOrthonormalBasis ℝ E).measurePreserving_measurableEquiv
  have heq : (fun x : E ↦ ‖∇ (gaussianStateFun E) x‖ ^ 2) =
      fun x ↦ 4 * (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (‖x‖ ^ 2 * Real.exp (-2 * ‖x‖ ^ 2)) :=
    funext gradient_gaussianStateFun_norm_sq_eq
  rw [heq, integral_const_mul]
  have hcomp : ∫ x : E, ‖x‖ ^ 2 * Real.exp (-2 * ‖x‖ ^ 2) =
      ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖y‖ ^ 2 * Real.exp (-2 * ‖y‖ ^ 2) := by
    have h := hmp.integral_comp' (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      ‖y‖ ^ 2 * Real.exp (-2 * ‖y‖ ^ 2))
    have heq' : ∫ x : E, ‖x‖ ^ 2 * Real.exp (-2 * ‖x‖ ^ 2) =
        ∫ x : E, ‖b x‖ ^ 2 * Real.exp (-2 * ‖b x‖ ^ 2) :=
      integral_congr_ae (.of_forall fun x ↦ by
        simp [b, OrthonormalBasis.measurableEquiv])
    exact heq'.trans h
  have hy_eq : ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ‖y‖ ^ 2 * Real.exp (-2 * ‖y‖ ^ 2) =
      (Module.finrank ℝ E : ℝ) *
        ((1 / 4 : ℝ) * (Real.pi / 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
    have hsum : (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
        ‖y‖ ^ 2 * Real.exp (-2 * ‖y‖ ^ 2)) =
        fun y ↦ ∑ j : Fin (Module.finrank ℝ E), y.ofLp j ^ 2 * Real.exp (-2 * ‖y‖ ^ 2) := by
      ext y; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hsum, integral_finset_sum_real _ fun j _ ↦
      integrable_coord_sq_mul_exp_neg_two_norm_sq_euclid (Module.finrank ℝ E) j]
    simp only [integral_coord_sq_mul_exp_neg_two_norm_sq_euclid, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcomp, hy_eq]
  calc 4 * (2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ((Module.finrank ℝ E : ℝ) * ((1 / 4 : ℝ) *
            (Real.pi / 2) ^ ((Module.finrank ℝ E : ℝ) / 2)))
      = (Module.finrank ℝ E : ℝ) *
          ((2 / Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (Real.pi / 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by ring
    _ = (Module.finrank ℝ E : ℝ) := by rw [pow_inv_mul_pow_eq_one, mul_one]

private lemma exists_gaussianW1p :
    ∃ u : TauCeti.W1p (volume : Measure E) ⊤ 2,
      (TauCeti.W1p.value u : E → ℝ) =ᵐ[volume] gaussianStateFun E ∧
      (TauCeti.W1p.gradient u : E → E) =ᵐ[volume] ∇ (gaussianStateFun E) := by
  have hv : MemLp (gaussianStateFun E) 2
      ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E)) := by
    rw [volume_restrict_top]; exact memLp_gaussianStateFun
  have hg : MemLp (∇ (gaussianStateFun E)) 2
      ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E)) := by
    rw [volume_restrict_top]; exact memLp_gradient_gaussianStateFun
  obtain ⟨u, huv, hug⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    contDiff_gaussianStateFun.contDiffOn hv hg
  exact ⟨u, ae_of_restrict_top huv, ae_of_restrict_top hug⟩

end GaussianWitness

section GaussianW1pDef

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical `W^{1,2}(E; ℝ)` Sobolev representative of the normalized Gaussian state
`g(x) = (2 / π) ^ (d / 4) * exp (-‖x‖ ^ 2)`. -/
def gaussianW1p : TauCeti.W1p (volume : Measure E) ⊤ 2 :=
  (exists_gaussianW1p (E := E)).choose

end GaussianW1pDef

section GaussianW1pProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Almost-everywhere equality between `TauCeti.W1p.value (gaussianW1p E)` and
`gaussianStateFun E`. -/
theorem gaussianW1p_value_ae :
    (TauCeti.W1p.value (gaussianW1p E) : E → ℝ) =ᵐ[volume] gaussianStateFun E :=
  (exists_gaussianW1p (E := E)).choose_spec.1

/-- Almost-everywhere equality between `TauCeti.W1p.gradient (gaussianW1p E)` and the classical
gradient `∇ (gaussianStateFun E)`. -/
theorem gaussianW1p_gradient_ae :
    (TauCeti.W1p.gradient (gaussianW1p E) : E → E) =ᵐ[volume] ∇ (gaussianStateFun E) :=
  (exists_gaussianW1p (E := E)).choose_spec.2

/-- Nonnegativity almost everywhere of `TauCeti.W1p.value (gaussianW1p E)`. -/
theorem gaussianW1p_value_nonneg_ae :
    ∀ᵐ x ∂(volume : Measure E), 0 ≤ TauCeti.W1p.value (gaussianW1p E) x :=
  gaussianW1p_value_ae.mono fun x hx ↦ by rw [hx]; exact gaussianStateFun_nonneg x

/-- Normalization `‖gaussianW1p E‖₂ = 1`. -/
theorem norm_gaussianW1p_eq_one : ‖TauCeti.W1p.value (gaussianW1p E)‖ = 1 := by
  have hsq : ‖TauCeti.W1p.value (gaussianW1p E)‖ ^ 2 = 1 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
    have hcongr : ∫ x : E, ‖TauCeti.W1p.value (gaussianW1p E) x‖ ^ 2 =
        ∫ x : E, gaussianStateFun E x ^ 2 :=
      integral_congr_ae (gaussianW1p_value_ae.mono fun x hx ↦ by
        change ‖TauCeti.W1p.value (gaussianW1p E) x‖ ^ 2 = gaussianStateFun E x ^ 2
        rw [hx, Real.norm_of_nonneg (gaussianStateFun_nonneg x)])
    rw [hcongr, integral_sq_gaussianStateFun]
  nlinarith [norm_nonneg (TauCeti.W1p.value (gaussianW1p E))]

/-- Exact Dirichlet energy `‖∇ (gaussianW1p E)‖₂² = Module.finrank ℝ E`. -/
theorem norm_gradient_gaussianW1p_sq :
    ‖TauCeti.W1p.gradient (gaussianW1p E)‖ ^ 2 = (Module.finrank ℝ E : ℝ) := by
  have h1 := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (gaussianW1p E)
  rw [setIntegral_top_eq] at h1
  rw [← h1]
  have hcongr : ∫ x : E, ‖TauCeti.W1p.gradient (gaussianW1p E) x‖ ^ 2 =
      ∫ x : E, ‖∇ (gaussianStateFun E) x‖ ^ 2 :=
    integral_congr_ae (gaussianW1p_gradient_ae.mono fun x hx ↦ by
      change ‖TauCeti.W1p.gradient (gaussianW1p E) x‖ ^ 2 = ‖∇ (gaussianStateFun E) x‖ ^ 2
      rw [hx])
  rw [hcongr, integral_norm_sq_gradient_gaussianStateFun]

end GaussianW1pProps

section GaussianRankOne

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Rank-one orthogonal projection `γ_g` onto the normalized Gaussian state `gaussianW1p E`
in `L²(E; ℂ)`. -/
@[expose]
def gaussianDensityMatrix :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  let ψ := w12ToL2 (TauCeti.W12Complex.mk (gaussianW1p E) 0)
  rankOne ℂ ψ ψ

end GaussianRankOne

section GaussianRankOneProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definitional unfolding of `gaussianDensityMatrix`. -/
theorem gaussianDensityMatrix_def :
    gaussianDensityMatrix E =
      let ψ := w12ToL2 (TauCeti.W12Complex.mk (gaussianW1p E) 0)
      rankOne ℂ ψ ψ := rfl

/-- **Gaussian rank-one witness.** On every nontrivial finite-dimensional real inner product space
`E`, the rank-one projection `γ_g = gaussianDensityMatrix E` satisfies `0 ≤ γ_g ≤ 1`,
`γ_g.nuclearENorm = 1`, `oneBodyDensity γ_g =ᵐ g²`, `0 < kineticEnergy γ_g`, and
`kineticEnergy γ_g = Module.finrank ℝ E`. -/
theorem gaussian_densityMatrix_spec [Nontrivial E] :
    0 ≤ gaussianDensityMatrix E ∧ gaussianDensityMatrix E ≤ 1 ∧
      (gaussianDensityMatrix E).nuclearENorm = 1 ∧
      kineticEnergyENorm (gaussianDensityMatrix E) ≠ ∞ ∧
      oneBodyDensity (gaussianDensityMatrix E) =ᵐ[volume] (fun x ↦ gaussianStateFun E x ^ 2) ∧
      0 < kineticEnergy (gaussianDensityMatrix E) ∧
      kineticEnergy (gaussianDensityMatrix E) = (Module.finrank ℝ E : ℝ) := by
  obtain ⟨hγ_pos, hγ_le, hγ_nuc, hkin_ne_top, hsqrt_eq, _, hkin_eq⟩ :=
    hoffmannOstenhof_rankOne (gaussianW1p E) gaussianW1p_value_nonneg_ae norm_gaussianW1p_eq_one
  have hkin_val : kineticEnergy (gaussianDensityMatrix E) = (Module.finrank ℝ E : ℝ) := by
    rw [gaussianDensityMatrix_def]
    exact hkin_eq.trans norm_gradient_gaussianW1p_sq
  have hkin_pos : 0 < kineticEnergy (gaussianDensityMatrix E) := by
    rw [hkin_val]
    exact Nat.cast_pos.mpr Module.finrank_pos
  have hρ_ae : oneBodyDensity (gaussianDensityMatrix E) =ᵐ[volume]
      (fun x ↦ gaussianStateFun E x ^ 2) := by
    have hρ_sq : oneBodyDensity (gaussianDensityMatrix E) =ᵐ[volume]
        fun x ↦ TauCeti.W1p.value (gaussianW1p E) x ^ 2 := by
      filter_upwards [value_sqrtOneBodyDensity_ae hγ_pos (by rw [hγ_nuc]; exact ENNReal.one_ne_top)
        hkin_ne_top] with x hx
      have hx' : Real.sqrt (oneBodyDensity (gaussianDensityMatrix E) x) =
          TauCeti.W1p.value (gaussianW1p E) x := by
        simpa only [gaussianDensityMatrix_def, hsqrt_eq] using hx.symm
      rw [← hx', Real.sq_sqrt (oneBodyDensity_nonneg _ x)]
    filter_upwards [hρ_sq, gaussianW1p_value_ae] with x hx1 hx2
    rw [hx1, hx2]
  exact ⟨hγ_pos, hγ_le, hγ_nuc, hkin_ne_top, hρ_ae, hkin_pos, hkin_val⟩

/-- **Gaussian equality attainment in the Hoffmann–Ostenhof inequality.** On every nontrivial
finite-dimensional real inner product space `E`, `γ_g = gaussianDensityMatrix E` attains exact
equality `∫ ‖∇ √ρ_{γ_g}‖² = kineticEnergy γ_g = Module.finrank ℝ E > 0`. -/
theorem hoffmannOstenhof_gaussian [Nontrivial E] :
    ∫ x : E, ‖TauCeti.W1p.gradient (sqrtOneBodyDensity (gaussianDensityMatrix E)) x‖ ^ 2 =
      kineticEnergy (gaussianDensityMatrix E) ∧
      kineticEnergy (gaussianDensityMatrix E) = (Module.finrank ℝ E : ℝ) ∧
      0 < kineticEnergy (gaussianDensityMatrix E) := by
  obtain ⟨_, _, _, _, hsqrt_eq, hint_eq, hkin_eq⟩ :=
    hoffmannOstenhof_rankOne (gaussianW1p E) gaussianW1p_value_nonneg_ae norm_gaussianW1p_eq_one
  have hkin_val : kineticEnergy (gaussianDensityMatrix E) = (Module.finrank ℝ E : ℝ) := by
    rw [gaussianDensityMatrix_def]
    exact hkin_eq.trans norm_gradient_gaussianW1p_sq
  have hkin_pos : 0 < kineticEnergy (gaussianDensityMatrix E) := by
    rw [hkin_val]
    exact Nat.cast_pos.mpr Module.finrank_pos
  exact ⟨by simpa only [gaussianDensityMatrix_def] using hint_eq, hkin_val, hkin_pos⟩

end GaussianRankOneProps

end LiebThirring

end
