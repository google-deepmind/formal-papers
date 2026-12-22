module

public import PaperLib.Analysis.Holder.Equiv
public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward

import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Basic

/-!
# Global Backward Terminal-Value Parabolic Schauder Estimates and Sharpness Witnesses

This module establishes the global variable-coefficient backward terminal-value parabolic Schauder
a priori estimates on closed Euclidean space-time slabs `ℝⁿ × [t₀, t₁]` (`EuclideanSpace ℝ ι`,
`0 < α < 1`, `t₀ < t₁`), together with active nontriviality and initial-trace sharpness witnesses:

1. **Backward terminal-value Schauder estimates**
   (`exists_norm_le_euclideanBackwardParabolicOperatorL`, its max-norm `C2HolderSpace` trace
   companion `_c2`, and the single-operator specialization
   `exists_norm_le_of_euclideanBackwardParabolicOperatorL`): obtained from the forward estimates in
   `PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Basic` by reversing time about
   `t₀ + t₁` via `timeReverseLIE (t₀ + t₁)`.
2. **Active witness and initial-trace sharpness**: exhibits an active nontrivial witness on
   `EuclideanSpace ℝ (Fin 1) × [0, 1]` (`norm_const_one_and_euclideanParabolicOperatorL_neg_one`)
   and proves that the initial spatial trace term cannot be omitted even for the damped heat
   operator `∂ₜ - Δ + 1` (`c = -1`), witnessed by `u(x, t) = exp(-t)`
   (`not_exists_norm_le_mul_norm_euclideanParabolicOperatorL_neg_one`).

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanBackwardParabolicOperatorL`: uniform
  global variable-coefficient backward terminal-value Schauder estimate.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanBackwardParabolicOperatorL_c2`:
  `C2HolderSpace` terminal-trace companion to the backward estimate.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_of_euclideanBackwardParabolicOperatorL`:
  single-operator backward terminal-value Schauder estimate.
* `TauCeti.ParabolicC2HolderSpace.norm_const_one_and_euclideanParabolicOperatorL_neg_one`: active
  nontrivial witness on `EuclideanSpace ℝ (Fin 1) × [0, 1]` with `0 < ‖u‖`.
* `TauCeti.ParabolicC2HolderSpace.not_exists_norm_le_mul_norm_euclideanParabolicOperatorL_neg_one`:
  sharpness of the initial-trace norm in the parabolic Cauchy Schauder estimate even at `c = -1`.
-/

public section

noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Metric Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction

/-! ### Global backward variable-coefficient parabolic Schauder estimates -/

section BackwardSchauder

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Global variable-coefficient backward terminal-value Schauder estimate.** By reversing time
about `t₀ + t₁` via `timeReverseLIE (t₀ + t₁)` and `euclideanParabolicOperatorL_timeReverseLIE`,
every backward parabolic operator `P_back u = ∂ₜ u + aⁱʲ ∂ᵢ∂ⱼ u + bⁱ ∂ᵢ u + c u` in the
`(lam, Lam, M_coeff, T_max)` class satisfies
`‖u‖ ≤ C_par * (‖P_back u‖ + ‖spatialTraceL ⟨t₁, _⟩ u‖)`. -/
theorem exists_norm_le_euclideanBackwardParabolicOperatorL
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par : ℝ, 0 < C_par ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C_par * (‖euclideanBackwardParabolicOperatorL hα1.le a b c u‖ +
            ‖spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u‖) := by
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨C_par, hC_pos, fun {t₀ t₁} ht hT a b c ha_low ha_high ha_norm hb_norm hc_norm u ↦ ?_⟩
  have ha_eq : t₀ = t₀ + t₁ - t₁ := by ring
  have hb_eq : t₁ = t₀ + t₁ - t₀ := by ring
  let R := slabTimeReverse (E := EuclideanSpace ℝ ι) (t₀ + t₁) ha_eq hb_eq
  have hR_lip := R.isometry.lipschitzWith
  have hop : ‖HolderSpace.compLipschitzL (α := α) (Y := ℝ) _ hR_lip‖ ≤ 1 :=
    HolderSpace.norm_compLipschitzL_le_one hR_lip
  let aR : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    fun i j ↦ HolderSpace.compLipschitzL _ hR_lip (a i j)
  let bR : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    fun i ↦ HolderSpace.compLipschitzL _ hR_lip (b i)
  let cR : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    HolderSpace.compLipschitzL _ hR_lip c
  have haR_norm : ∀ i j, ‖aR i j‖ ≤ M_coeff := fun i j ↦ by
    have h1 := (HolderSpace.compLipschitzL _ hR_lip).le_of_opNorm_le hop (a i j)
    linarith [ha_norm i j]
  have hbR_norm : ∀ i, ‖bR i‖ ≤ M_coeff := fun i ↦ by
    have h1 := (HolderSpace.compLipschitzL _ hR_lip).le_of_opNorm_le hop (b i)
    linarith [hb_norm i]
  have hcR_norm : ‖cR‖ ≤ M_coeff := by
    have h1 := (HolderSpace.compLipschitzL _ hR_lip).le_of_opNorm_le hop c
    linarith [hc_norm]
  let v := timeReverseLIE (t₀ + t₁) ha_eq hb_eq u
  have hv_est := hC _ hT aR bR cR
    (fun p ξ ↦ by simpa [aR] using ha_low (R p) ξ)
    (fun p ξ ↦ by simpa [aR] using ha_high (R p) ξ)
    haR_norm hbR_norm hcR_norm v
  have hv_norm : ‖v‖ = ‖u‖ := by
    dsimp only [v]
    exact LinearIsometryEquiv.norm_map _ u
  have hv_tr : spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ v =
      spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u := by
    dsimp only [v]
    exact spatialTraceL_timeReverseLIE_left u
  have hv_P : ‖euclideanParabolicOperatorL hα1.le aR bR cR v‖ ≤
      ‖euclideanBackwardParabolicOperatorL hα1.le a b c u‖ := by
    dsimp only [aR, bR, cR, v]
    rw [euclideanParabolicOperatorL_timeReverseLIE, norm_neg]
    have h1 := (HolderSpace.compLipschitzL _ hR_lip).le_of_opNorm_le hop
      (euclideanBackwardParabolicOperatorL hα1.le a b c u)
    linarith
  rw [hv_norm, hv_tr] at hv_est
  exact hv_est.trans (mul_le_mul_of_nonneg_left (add_le_add_left hv_P _) hC_pos.le)

/-- Max-norm `C2HolderSpace` terminal-trace companion to
`exists_norm_le_euclideanBackwardParabolicOperatorL`. -/
theorem exists_norm_le_euclideanBackwardParabolicOperatorL_c2
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par : ℝ, 0 < C_par ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C_par * (‖euclideanBackwardParabolicOperatorL hα1.le a b c u‖ +
            ‖CkHolderSpace.equivC2HolderSpaceCLE
              (spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u)‖) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_le_euclideanBackwardParabolicOperatorL (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨3 * C₀, by positivity,
    fun {t₀ t₁} ht hT a b c ha_low ha_high ha_n hb_n hc_n u ↦ ?_⟩
  have hest := hC₀ ht hT a b c ha_low ha_high ha_n hb_n hc_n u
  have htr := CkHolderSpace.norm_le_three_mul_norm_equivC2HolderSpaceCLE
    (spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u)
  nlinarith [norm_nonneg (euclideanBackwardParabolicOperatorL hα1.le a b c u)]

/-- **Single-operator global backward terminal-value Schauder estimate.** Given fixed Hölder
coefficients `a, b, c` on `ℝⁿ × [t₀, t₁]` (`t₀ < t₁`) whose principal part satisfies
`lam * ‖ξ‖ ^ 2 ≤ (a p).toQuadraticForm' ξ` with `0 < lam`, there exists `C_par > 0` such that
`‖u‖ ≤ C_par * (‖euclideanBackwardParabolicOperatorL hα1.le a b c u‖ + ‖spatialTraceL ⟨t₁, _⟩ u‖)`
for all `u`. -/
theorem exists_norm_le_of_euclideanBackwardParabolicOperatorL
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ∃ C_par : ℝ, 0 < C_par ∧
      ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
        ‖u‖ ≤ C_par * (‖euclideanBackwardParabolicOperatorL hα1.le a b c u‖ +
          ‖spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u‖) := by
  obtain ⟨M_coeff, Lam, hM, ha_high, ha_norm, hb_norm, hc_norm⟩ := coeff_bounds_of_fixed a b c
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_le_euclideanBackwardParabolicOperatorL (ι := ι) hα hα1 hlam Lam hM
      (sub_nonneg.2 ht.le)
  exact ⟨C_par, hC_pos, hC ht le_rfl a b c ha_low ha_high ha_norm hb_norm hc_norm⟩

end BackwardSchauder

/-! ### Active witness and sharpness of the initial spatial trace -/

section SharpnessWitness

variable {α : ℝ≥0}

private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := inferInstance

/-- Spatially homogeneous exponentially decaying solution `u(x, t) = exp(-t)` on
`EuclideanSpace ℝ (Fin 1) × [0, 1]`, satisfying `(∂ₜ - Δ + 1) u = 0` with nonzero initial trace. -/
private def expNegTime (hα : α ≤ 1) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ zero_lt_one :=
  let E := EuclideanSpace ℝ (Fin 1)
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖Real.exp (-t)‖ ≤ 1 := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith [ht.1])
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).neg.exp
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (Real.exp (-s)) (Real.exp (-t)) ≤ dist s t := fun s hs t ht ↦ by
    have h := convex_Icc (0 : ℝ) 1 |>.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ ↦ (hderiv τ).hasDerivWithinAt)
      (fun τ hτ ↦ by rw [norm_neg]; exact hM τ hτ) ht hs
    rwa [one_mul, ← dist_eq_norm, ← dist_eq_norm] at h
  let valBCF : slab (E := E) 0 1 →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ Real.exp (-(p : ParabolicSpaceTime E).time))
      (Real.continuous_exp.comp (continuous_time.comp continuous_subtypeVal).neg)
      1 (fun p ↦ hM _ (mem_slab.mp p.property))
  have hHol : HolderWith 1 α ((-valBCF : slab (E := E) 0 1 →ᵇ ℝ) : slab (E := E) 0 1 → ℝ) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    have hp := mem_slab.mp p.property
    have hq := mem_slab.mp q.property
    have hd_time : |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| ≤ 1 :=
      abs_le.2 ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩
    have hd_sqrt : |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| ≤
        dist p q := by
      have hsq : √|(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| ≤
          dist p q := by
        rw [Subtype.dist_eq]
        exact sqrt_abs_time_sub_le_dist _ _
      have hle1 : √|(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hd_time
      have hsq2 := Real.sq_sqrt (abs_nonneg
        ((p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time))
      nlinarith [Real.sqrt_nonneg
        |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time|]
    rw [NNReal.coe_one, one_mul, FunLike.coe_neg, Pi.neg_apply, Pi.neg_apply, dist_neg_neg]
    calc dist (valBCF p) (valBCF q)
        ≤ dist (p : ParabolicSpaceTime E).time (q : ParabolicSpaceTime E).time :=
          hlip _ hp _ hq
      _ = |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| := Real.dist_eq _ _
      _ ≤ dist p q ^ (α : ℝ) := by
          rcases le_or_gt (dist p q) 1 with h1 | h1
          · rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with hd0 | hdpos
            · have h0 : |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| ≤ 0 :=
                hd_sqrt.trans_eq hd0.symm
              exact h0.trans (by positivity)
            · exact hd_sqrt.trans (by
                simpa using Real.rpow_le_rpow_of_exponent_ge hdpos h1 (NNReal.coe_le_coe.2 hα))
          · exact hd_time.trans (Real.one_le_rpow h1.le α.coe_nonneg)
  let ut : HolderSpace α (slab (E := E) 0 1) ℝ :=
    HolderSpace.ofBoundedContinuousFunction (-valBCF) hHol.memHolder
  mk valBCF 0 0 ut
    (fun t x ↦ by
      have hconst : (fun y : E ↦ valBCF (slabMk y t)) = fun _ ↦ Real.exp (-(t : ℝ)) :=
        funext fun y ↦ by simp [valBCF]
      rw [hconst]
      simpa using hasFDerivAt_const (x := x) (c := Real.exp (-(t : ℝ))))
    (fun _ x ↦ by simpa using hasFDerivAt_const (x := x) (c := (0 : E →L[ℝ] ℝ)))
    (fun x t ↦ by
      have hut : ut (slabMk x t) = -Real.exp (-(t : ℝ)) := by
        change HolderSpace.ofBoundedContinuousFunction (-valBCF) hHol.memHolder (slabMk x t) = _
        rw [HolderSpace.ofBoundedContinuousFunction_apply]
        simp [valBCF]
      rw [hut]
      refine (hderiv t).hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) t.property
      simp [timeExtension_def, projIcc_of_mem zero_le_one hs, valBCF])

/-- Active nontrivial witness for the global parabolic Cauchy Schauder theorem on
`EuclideanSpace ℝ (Fin 1) × [0, 1]`: for `a = 1`, `b = 0`, `c = -1`, the constant function `u = 1`
in `ParabolicC2HolderSpace` satisfies uniform ellipticity with `lam = Lam = 1`, `0 < ‖u‖`,
`‖euclideanParabolicOperatorL hα1.le a 0 (-1) u‖ = 1`, and
`‖spatialTraceL ⟨0, left_mem_Icc.2 zero_le_one⟩ u‖ = 1`. -/
theorem norm_const_one_and_euclideanParabolicOperatorL_neg_one (hα1 : α < 1) :
    let E := EuclideanSpace ℝ (Fin 1)
    let a : Fin 1 → Fin 1 → HolderSpace α (slab (E := E) 0 1) ℝ :=
      fun i j ↦ HolderSpace.const ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
    let u : ParabolicC2HolderSpace α E ℝ zero_lt_one := const 1
    (∀ p (ξ : E), 1 * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) ∧
      (∀ p (ξ : E), (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ 1 * ‖ξ‖ ^ 2) ∧
      0 < ‖u‖ ∧
      ‖euclideanParabolicOperatorL hα1.le a 0 (HolderSpace.const (-1)) u‖ = 1 ∧
      ‖spatialTraceL ⟨0, left_mem_Icc.2 zero_le_one⟩ u‖ = 1 := by
  intro E a u
  have : Nonempty (slab (E := E) 0 1) := ⟨slabMk 0 ⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  have hmat : ∀ p : slab (E := E) 0 1,
      (Matrix.of fun i j ↦ a i j p) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun p ↦ by
    ext i j
    simp [a]
  have ha_low : ∀ p (ξ : E), 1 * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ :=
    fun p ξ ↦ by rw [hmat p, PDE.toQuadraticForm'_one, one_mul]
  have ha_high : ∀ p (ξ : E), (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ 1 * ‖ξ‖ ^ 2 :=
    fun p ξ ↦ by rw [hmat p, PDE.toQuadraticForm'_one, one_mul]
  have hu_pos : 0 < ‖u‖ := by
    have h1 : (1 : ℝ) = |u (slabMk 0 ⟨0, left_mem_Icc.2 zero_le_one⟩)| := by
      simp [u]
    have h2 : |u (slabMk 0 ⟨0, left_mem_Icc.2 zero_le_one⟩)| ≤ ‖valueL u‖ := by
      simpa [Real.norm_eq_abs] using (valueL u).norm_coe_le_norm
        (slabMk 0 ⟨0, left_mem_Icc.2 zero_le_one⟩)
    linarith [norm_valueL_le u]
  have hPu : euclideanParabolicOperatorL hα1.le a 0 (HolderSpace.const (-1)) u =
      HolderSpace.const 1 := by
    apply HolderSpace.ext
    intro p
    simp [u, euclideanParabolicOperatorL_apply]
  have hPu_norm : ‖euclideanParabolicOperatorL hα1.le a 0 (HolderSpace.const (-1)) u‖ = 1 := by
    rw [hPu, HolderSpace.norm_const, norm_one]
  have htr_norm : ‖spatialTraceL ⟨0, left_mem_Icc.2 zero_le_one⟩ u‖ = 1 := by
    set g := spatialTraceL ⟨0, left_mem_Icc.2 zero_le_one⟩ u
    have hg_coe : (g : E → ℝ) = fun _ ↦ 1 := by
      ext x
      simp [g, u, spatialTraceL_apply]
    have hle : ‖g‖ ≤ 1 := by
      have hu1 : ‖u‖ = 1 := by
        have hv : ‖valueL u‖ = 1 := by
          dsimp only [u]
          rw [valueL_const, BoundedContinuousFunction.norm_const_eq, norm_one]
        have hx : ‖spatialFDerivL u‖ = 0 := by simp [u]
        have hxx : ‖spatialSecondFDerivL u‖ = 0 := by simp [u]
        have htt : ‖timeDerivL u‖ = 0 := by simp [u]
        rw [norm_eq, hv, hx, hxx, htt]
        ring
      exact (norm_spatialTraceL_le u _).trans_eq hu1
    have hge : 1 ≤ ‖g‖ := by
      simpa [hg_coe] using g.norm_apply_le 0
    exact le_antisymm hle hge
  exact ⟨ha_low, ha_high, hu_pos, hPu_norm, htr_norm⟩

/-- **Sharpness of the initial-trace norm in parabolic Schauder estimates.** Unlike stationary
elliptic operators with coercive zeroth-order coefficient `c ≤ -γ₀ < 0`, the parabolic Cauchy
problem on `ℝⁿ × [0, 1]` cannot bound `‖u‖` solely by `‖(∂ₜ - Δ + 1) u‖` (`a = 1`, `b = 0`,
`c = -1`): the spatially homogeneous decaying mode `u(x, t) = exp(-t)` satisfies `(∂ₜ - Δ + 1) u =
0` with `‖u‖ > 0`. -/
theorem not_exists_norm_le_mul_norm_euclideanParabolicOperatorL_neg_one
    (hα1 : α < 1) :
    let a : Fin 1 → Fin 1 → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin 1)) 0 1) ℝ :=
      fun i j ↦ HolderSpace.const ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
    ¬ ∃ C : ℝ, ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ zero_lt_one,
      ‖u‖ ≤ C * ‖euclideanParabolicOperatorL hα1.le a 0 (HolderSpace.const (-1)) u‖ := by
  intro a ⟨C, hC⟩
  let u := expNegTime (α := α) hα1.le
  have hu_pos : 0 < ‖u‖ := by
    have h1 : (1 : ℝ) = |u (slabMk 0 ⟨0, left_mem_Icc.2 zero_le_one⟩)| := by
      dsimp only [u, expNegTime]
      rw [mk_apply]
      simp
    have h2 : |u (slabMk 0 ⟨0, left_mem_Icc.2 zero_le_one⟩)| ≤ ‖valueL u‖ := by
      simpa [Real.norm_eq_abs] using (valueL u).norm_coe_le_norm
        (slabMk 0 ⟨0, left_mem_Icc.2 zero_le_one⟩)
    linarith [norm_valueL_le u]
  have hPu : euclideanParabolicOperatorL hα1.le a 0 (HolderSpace.const (-1)) u = 0 := by
    apply HolderSpace.ext
    intro p
    have hut : timeDerivL u p =
        -Real.exp (-((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).time)) := by
      dsimp only [u, expNegTime]
      rw [timeDerivL_mk, HolderSpace.ofBoundedContinuousFunction_apply]
      simp
    have huval : u p = Real.exp (-((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).time)) := by
      dsimp only [u, expNegTime]
      rw [mk_apply]
      simp
    have hux : spatialFDerivL u p = 0 := by
      dsimp only [u, expNegTime]
      rw [spatialFDerivL_mk]
      rfl
    have huxx : spatialSecondFDerivL u p = 0 := by
      dsimp only [u, expNegTime]
      rw [spatialSecondFDerivL_mk]
      rfl
    rw [euclideanParabolicOperatorL_apply, hut, huval, hux, huxx]
    simp
  have h := hC u
  rw [hPu, norm_zero, mul_zero] at h
  linarith

end SharpnessWitness

end TauCeti.ParabolicC2HolderSpace
