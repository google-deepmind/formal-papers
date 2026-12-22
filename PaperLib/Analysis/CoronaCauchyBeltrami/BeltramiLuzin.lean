module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Courant–Lebesgue Oscillation, Luzin `(N)`, and Planar Change of Variables

This module establishes the geometric measure-theoretic prerequisites for `PSL₂(ℂ)` Möbius rigidity
of global Beltrami solutions:

1. **Courant–Lebesgue area-energy bound** (`volume_image_closedSquare_half_le`) on concentric
   closed squares for global `ACL²` planar homeomorphisms.
2. **Dyadic Whitney decomposition** of open subsets of `ℂ` with bounded overlap `36`.
3. **Luzin `(N)` property** (`volume_image_eq_zero_of_isACLOn`) for global `ACL²` planar
   homeomorphisms.
4. **Planar change-of-variables formula** (`setIntegral_image_eq_complexJacobian`) on open sets
   `U ⊆ ℂ` for global quasiconformal homeomorphisms.
-/

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate Topology ENNReal

/-! ### Step 1: Courant–Lebesgue oscillation and Luzin `(N)` for `ACL²` homeomorphisms -/

section CourantLebesgueAndLuzinN

/-- Closed axis-parallel square of half-side `r` centered at `z₀`. -/
private def closedSquare (z₀ : ℂ) (r : ℝ) : Set ℂ :=
  closedComplexRect (z₀.re - r) (z₀.re + r) (z₀.im - r) (z₀.im + r)

private lemma closedSquare_eq_reProdIm (z₀ : ℂ) (r : ℝ) :
    closedSquare z₀ r =
      Icc (z₀.re - r) (z₀.re + r) ×ℂ Icc (z₀.im - r) (z₀.im + r) := by
  ext z
  simp [closedSquare, Complex.mem_reProdIm]

private lemma isCompact_closedSquare (z₀ : ℂ) (r : ℝ) : IsCompact (closedSquare z₀ r) :=
  isCompact_closedComplexRect _ _ _ _

private lemma self_mem_closedSquare (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    z₀ ∈ closedSquare z₀ r := by
  simp only [closedSquare, mem_closedComplexRect_iff, mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma closedSquare_mono {z₀ : ℂ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedSquare z₀ r₁ ⊆ closedSquare z₀ r₂ := by
  intro z hz
  simp only [closedSquare, mem_closedComplexRect_iff, mem_Icc] at hz ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For compact `K ⊆ ℂ`, pairwise distances inside `K` are bounded by `diam (frontier K)`. -/
private lemma dist_le_diam_frontier_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    dist x y ≤ Metric.diam (frontier K) := by
  by_cases hxy : x = y
  · rw [hxy, dist_self]
    exact Metric.diam_nonneg
  let v : ℂ := y - x
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let L : ℝ → ℂ := fun t ↦ x + (t : ℂ) * v
  have hL_cont : Continuous L :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  let S : Set ℝ := {t : ℝ | L t ∈ K}
  have hS_closed : IsClosed S := hK.isClosed.preimage hL_cont
  have h0 : (0 : ℝ) ∈ S := by simp [S, L, hx]
  have h1 : (1 : ℝ) ∈ S := by simp [S, L, v, hy]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hS_abs : ∀ t ∈ S, |t| * ‖v‖ ≤ R + ‖x‖ := fun t ht ↦ by
    have hLt : ‖L t‖ ≤ R := by simpa using hR ht
    calc |t| * ‖v‖
        = ‖(t : ℂ) * v‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖L t - x‖ := by simp [L]
      _ ≤ ‖L t‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + ‖x‖ := by linarith
  have hS_bddAbove : BddAbove S := by
    refine ⟨(R + ‖x‖) / ‖v‖, fun t ht ↦ (le_div_iff₀ hv_pos).mpr ?_⟩
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) hv_pos.le).trans (hS_abs t ht)
  have hS_bddBelow : BddBelow S := by
    refine ⟨-((R + ‖x‖) / ‖v‖), fun t ht ↦ ?_⟩
    have hle : -t ≤ (R + ‖x‖) / ‖v‖ := (le_div_iff₀ hv_pos).mpr
      ((mul_le_mul_of_nonneg_right (neg_le_abs t) hv_pos.le).trans (hS_abs t ht))
    linarith
  let tMax : ℝ := sSup S
  let tMin : ℝ := sInf S
  have htMax_mem : tMax ∈ S := hS_closed.csSup_mem ⟨1, h1⟩ hS_bddAbove
  have htMin_mem : tMin ∈ S := hS_closed.csInf_mem ⟨0, h0⟩ hS_bddBelow
  have h1_le : (1 : ℝ) ≤ tMax := le_csSup hS_bddAbove h1
  have hle_0 : tMin ≤ 0 := csInf_le hS_bddBelow h0
  have htMax_fr : L tMax ∈ frontier K := by
    refine ⟨subset_closure htMax_mem, fun hint ↦ ?_⟩
    have hnhds : L ⁻¹' interior K ∈ 𝓝 tMax :=
      hL_cont.continuousAt (isOpen_interior.mem_nhds hint)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem_ball : tMax + ε / 2 ∈ Metric.ball tMax ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hmem_S : tMax + ε / 2 ∈ S :=
      show L (tMax + ε / 2) ∈ K from interior_subset (hball hmem_ball)
    linarith [le_csSup hS_bddAbove hmem_S]
  have htMin_fr : L tMin ∈ frontier K := by
    refine ⟨subset_closure htMin_mem, fun hint ↦ ?_⟩
    have hnhds : L ⁻¹' interior K ∈ 𝓝 tMin :=
      hL_cont.continuousAt (isOpen_interior.mem_nhds hint)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem_ball : tMin - ε / 2 ∈ Metric.ball tMin ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hmem_S : tMin - ε / 2 ∈ S :=
      show L (tMin - ε / 2) ∈ K from interior_subset (hball hmem_ball)
    linarith [csInf_le hS_bddBelow hmem_S]
  have hfr_bdd : Bornology.IsBounded (frontier K) :=
    hK.isBounded.subset (frontier_subset_closure.trans hK.isClosed.closure_eq.subset)
  have hdist_eq : dist (L tMax) (L tMin) = (tMax - tMin) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : L tMax - L tMin = ((tMax - tMin : ℝ) : ℂ) * v := by
      simp only [L, Complex.ofReal_sub]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev]
  have hle_dist : dist x y ≤ dist (L tMax) (L tMin) := by
    rw [hdist_eq]
    nlinarith [dist_nonneg (x := x) (y := y)]
  exact hle_dist.trans (Metric.dist_le_diam_of_mem hfr_bdd htMax_fr htMin_fr)

/-- Elementary `L¹` integrability on a compact interval from `L²` integrability. -/
private lemma integrableOn_of_sq_Icc {a b : ℝ} {u : ℝ → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_sq : IntegrableOn (fun x ↦ u x ^ 2) (Icc a b) volume) :
    IntegrableOn u (Icc a b) volume := by
  refine Integrable.mono'
    ((integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)).add hu_sq)
    hu_meas ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (hu_nn x)]
  change u x ≤ 1 + u x ^ 2
  nlinarith [sq_nonneg (u x - 1)]

/-- Elementary 1D Cauchy–Schwarz inequality on a compact interval `Icc a b`. -/
private lemma sq_setIntegral_Icc_le {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_sq : IntegrableOn (fun x ↦ u x ^ 2) (Icc a b) volume) :
    (∫ x in Icc a b, u x ∂volume) ^ 2 ≤ (b - a) * ∫ x in Icc a b, u x ^ 2 ∂volume := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [Icc_self]
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  have hu_int : IntegrableOn u (Icc a b) volume := integrableOn_of_sq_Icc hu_nn hu_meas hu_sq
  let t : ℝ := (∫ x in Icc a b, u x ∂volume) / (b - a)
  have hquad : 0 ≤ ∫ x in Icc a b, (u x - t) ^ 2 ∂volume :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦ sq_nonneg _
  have hexpand : (fun x ↦ (u x - t) ^ 2) =
      fun x ↦ u x ^ 2 - (2 * t) * u x + t ^ 2 := by
    ext x; ring
  have hint_sub : IntegrableOn (fun x ↦ u x ^ 2 - (2 * t) * u x) (Icc a b) volume :=
    hu_sq.sub (hu_int.const_mul (2 * t))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ t ^ 2) (Icc a b) volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  rw [hexpand, integral_add hint_sub hconst_int,
    integral_sub hu_sq (hu_int.const_mul (2 * t)), integral_const_mul,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal hba_pos.le] at hquad
  have hmul : 0 ≤ (b - a) * ((∫ x in Icc a b, u x ^ 2 ∂volume) -
      2 * t * (∫ x in Icc a b, u x ∂volume) + (b - a) * t ^ 2) :=
    mul_nonneg hba_pos.le hquad
  have hcancel : (b - a) * t = ∫ x in Icc a b, u x ∂volume := mul_div_cancel₀ _ hba_pos.ne'
  nlinarith [sq_nonneg ((b - a) * t - ∫ x in Icc a b, u x ∂volume)]

/-- Measure-preserving reflection-translation `t ↦ c - t` between compact intervals. -/
private lemma measurePreserving_sub_Icc (c a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ c - t) (volume.restrict (Icc a b))
      (volume.restrict (Icc (c - b) (c - a))) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ c - t) volume volume := by
    convert (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)
      using 1
    ext t; simp [sub_eq_add_neg]
  have hpre : (fun t : ℝ ↦ c - t) ⁻¹' Icc (c - b) (c - a) = Icc a b := by
    ext t; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre]
  exact hmp.restrict_preimage measurableSet_Icc

/-- Measure-preserving translation `t ↦ c + t` between compact intervals. -/
private lemma measurePreserving_add_Icc (c a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ c + t) (volume.restrict (Icc a b))
      (volume.restrict (Icc (c + a) (c + b))) := by
  have hpre : (fun t : ℝ ↦ c + t) ⁻¹' Icc (c + a) (c + b) = Icc a b := by
    ext t; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre]
  exact (measurePreserving_add_left volume c).restrict_preimage measurableSet_Icc

/-- Change of variables under `t ↦ c - t` on compact intervals. -/
private lemma setIntegral_sub_Icc (c a b : ℝ) (F : ℝ → ℝ) :
    ∫ t in Icc a b, F (c - t) ∂volume = ∫ y in Icc (c - b) (c - a), F y ∂volume :=
  (measurePreserving_sub_Icc c a b).integral_comp
    (Homeomorph.subLeft c).measurableEmbedding F

/-- Change of variables under `t ↦ c + t` on compact intervals. -/
private lemma setIntegral_add_Icc (c a b : ℝ) (F : ℝ → ℝ) :
    ∫ t in Icc a b, F (c + t) ∂volume = ∫ y in Icc (c + a) (c + b), F y ∂volume :=
  (measurePreserving_add_Icc c a b).integral_comp
    (Homeomorph.addLeft c).measurableEmbedding F

/-- Pullback of integrability along `t ↦ c - t` on compact intervals. -/
private lemma integrableOn_comp_sub_Icc {c a b : ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Icc (c - b) (c - a)) volume) :
    IntegrableOn (fun t : ℝ ↦ F (c - t)) (Icc a b) volume :=
  ((measurePreserving_sub_Icc c a b).integrable_comp_emb
    (Homeomorph.subLeft c).measurableEmbedding).mpr hF

/-- Pullback of integrability along `t ↦ c + t` on compact intervals. -/
private lemma integrableOn_comp_add_Icc {c a b : ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Icc (c + a) (c + b)) volume) :
    IntegrableOn (fun t : ℝ ↦ F (c + t)) (Icc a b) volume :=
  ((measurePreserving_add_Icc c a b).integrable_comp_emb
    (Homeomorph.addLeft c).measurableEmbedding).mpr hF

/-- Pullback of an a.e. predicate on `Icc (c - b) (c - a)` along `t ↦ c - t`. -/
private lemma ae_comp_sub_Icc {c a b : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂volume.restrict (Icc (c - b) (c - a)), P y) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (c - t) :=
  (measurePreserving_sub_Icc c a b).quasiMeasurePreserving.ae hP

/-- Pullback of an a.e. predicate on `Icc (c + a) (c + b)` along `t ↦ c + t`. -/
private lemma ae_comp_add_Icc {c a b : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂volume.restrict (Icc (c + a) (c + b)), P y) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (c + t) :=
  (measurePreserving_add_Icc c a b).quasiMeasurePreserving.ae hP

/-- Horizontal AC slice displacement bound via the `L¹` norm of `fderiv ℝ f`. -/
private lemma norm_sub_le_setIntegral_horiz {f : ℂ → ℂ} {a b y x₁ x₂ : ℝ}
    (hab : a ≤ b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a b)
    (hdiff : ∀ᵐ (x : ℝ) ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I))
    (hint : IntegrableOn (fun x : ℝ ↦ ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖)
      (Icc a b) volume) :
    ‖f ((x₂ : ℂ) + (y : ℂ) * I) - f ((x₁ : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ x in Icc a b, ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ ∂volume := by
  let γ : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (y : ℂ) * I)
  have hsub : uIcc x₁ x₂ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hx₁ hx₂
  have hftc := (hac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  have hderiv_le : ∀ᵐ (x : ℝ) ∂volume.restrict (Icc a b),
      ‖deriv γ x‖ ≤ ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ := by
    filter_upwards [hdiff] with x hdx
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * I) (1 : ℂ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    have hd : HasDerivAt γ (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1) x :=
      hdx.hasFDerivAt.comp_hasDerivAt x hlin
    rw [hd.deriv]
    simpa using (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)).le_opNorm 1
  have hnorm_le : ‖γ x₂ - γ x₁‖ ≤ ∫ x in uIoc x₁ x₂, ‖deriv γ x‖ ∂volume := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have huIoc_sub : uIoc x₁ x₂ ⊆ Icc a b :=
    Ioc_subset_Icc_self.trans (uIcc_subset_Icc hx₁ hx₂)
  have hderiv_int : IntegrableOn (fun x ↦ ‖deriv γ x‖) (Icc a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      hac.intervalIntegrable_deriv_of_finiteDimensional).norm
  calc ‖γ x₂ - γ x₁‖
      ≤ ∫ x in uIoc x₁ x₂, ‖deriv γ x‖ ∂volume := hnorm_le
    _ ≤ ∫ x in Icc a b, ‖deriv γ x‖ ∂volume :=
        setIntegral_mono_set hderiv_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          huIoc_sub.eventuallySubset
    _ ≤ ∫ x in Icc a b, ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ ∂volume :=
        integral_mono_ae hderiv_int hint hderiv_le

/-- Vertical AC slice displacement bound via the `L¹` norm of `fderiv ℝ f`. -/
private lemma norm_sub_le_setIntegral_vert {f : ℂ → ℂ} {a b x y₁ y₂ : ℝ}
    (hab : a ≤ b) (hy₁ : y₁ ∈ Icc a b) (hy₂ : y₂ ∈ Icc a b)
    (hac : AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a b)
    (hdiff : ∀ᵐ (y : ℝ) ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I))
    (hint : IntegrableOn (fun y : ℝ ↦ ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖)
      (Icc a b) volume) :
    ‖f ((x : ℂ) + (y₂ : ℂ) * I) - f ((x : ℂ) + (y₁ : ℂ) * I)‖ ≤
      ∫ y in Icc a b, ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ ∂volume := by
  let γ : ℝ → ℂ := fun y ↦ f ((x : ℂ) + (y : ℂ) * I)
  have hsub : uIcc y₁ y₂ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hy₁ hy₂
  have hftc := (hac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  have hderiv_le : ∀ᵐ (y : ℝ) ∂volume.restrict (Icc a b),
      ‖deriv γ y‖ ≤ ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ := by
    filter_upwards [hdiff] with y hdy
    have hlin : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I y := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) (1 * I) y :=
        (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      simpa using h1.const_add (x : ℂ)
    have hd : HasDerivAt γ (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I) y :=
      hdy.hasFDerivAt.comp_hasDerivAt y hlin
    rw [hd.deriv]
    simpa using (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)).le_opNorm I
  have hnorm_le : ‖γ y₂ - γ y₁‖ ≤ ∫ y in uIoc y₁ y₂, ‖deriv γ y‖ ∂volume := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have huIoc_sub : uIoc y₁ y₂ ⊆ Icc a b :=
    Ioc_subset_Icc_self.trans (uIcc_subset_Icc hy₁ hy₂)
  have hderiv_int : IntegrableOn (fun y ↦ ‖deriv γ y‖) (Icc a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      hac.intervalIntegrable_deriv_of_finiteDimensional).norm
  calc ‖γ y₂ - γ y₁‖
      ≤ ∫ y in uIoc y₁ y₂, ‖deriv γ y‖ ∂volume := hnorm_le
    _ ≤ ∫ y in Icc a b, ‖deriv γ y‖ ∂volume :=
        setIntegral_mono_set hderiv_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          huIoc_sub.eventuallySubset
    _ ≤ ∫ y in Icc a b, ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ ∂volume :=
        integral_mono_ae hderiv_int hint hderiv_le

/-- On a good radius `t ∈ [r/2, r]`, the diameter of `frontier (f '' closedSquare z₀ t)` is bounded
by twice the sum of the four side `L¹` integrals of `‖Df‖`. -/
private lemma diam_frontier_image_closedSquare_le {f : ℂ ≃ₜ ℂ}
    (z₀ : ℂ) {r t : ℝ} (hr : 0 < r) (ht_mem : t ∈ Icc (r / 2) r)
    (hac_bot : AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)) (z₀.re - r) (z₀.re + r))
    (hac_top : AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)) (z₀.re - r) (z₀.re + r))
    (hac_left : AbsolutelyContinuousOnInterval
      (fun y : ℝ ↦ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)) (z₀.im - r) (z₀.im + r))
    (hac_right : AbsolutelyContinuousOnInterval
      (fun y : ℝ ↦ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)) (z₀.im - r) (z₀.im + r))
    (hdiff_bot : ∀ᵐ (x : ℝ) ∂volume.restrict (Icc (z₀.re - r) (z₀.re + r)),
      DifferentiableAt ℝ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I))
    (hdiff_top : ∀ᵐ (x : ℝ) ∂volume.restrict (Icc (z₀.re - r) (z₀.re + r)),
      DifferentiableAt ℝ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I))
    (hdiff_left : ∀ᵐ (y : ℝ) ∂volume.restrict (Icc (z₀.im - r) (z₀.im + r)),
      DifferentiableAt ℝ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I))
    (hdiff_right : ∀ᵐ (y : ℝ) ∂volume.restrict (Icc (z₀.im - r) (z₀.im + r)),
      DifferentiableAt ℝ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I))
    (hint_bot : IntegrableOn
      (fun x : ℝ ↦ ‖fderiv ℝ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖)
      (Icc (z₀.re - r) (z₀.re + r)) volume)
    (hint_top : IntegrableOn
      (fun x : ℝ ↦ ‖fderiv ℝ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖)
      (Icc (z₀.re - r) (z₀.re + r)) volume)
    (hint_left : IntegrableOn
      (fun y : ℝ ↦ ‖fderiv ℝ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖)
      (Icc (z₀.im - r) (z₀.im + r)) volume)
    (hint_right : IntegrableOn
      (fun y : ℝ ↦ ‖fderiv ℝ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖)
      (Icc (z₀.im - r) (z₀.im + r)) volume) :
    Metric.diam (frontier (f '' closedSquare z₀ t)) ≤
      2 * ((∫ x in Icc (z₀.re - r) (z₀.re + r),
              ‖fderiv ℝ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖ ∂volume) +
           (∫ x in Icc (z₀.re - r) (z₀.re + r),
              ‖fderiv ℝ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖ ∂volume) +
           (∫ y in Icc (z₀.im - r) (z₀.im + r),
              ‖fderiv ℝ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume) +
           (∫ y in Icc (z₀.im - r) (z₀.im + r),
              ‖fderiv ℝ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume)) := by
  let a₁ := z₀.re - r
  let b₁ := z₀.re + r
  let a₂ := z₀.im - r
  let b₂ := z₀.im + r
  have ha₁b₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
  have ha₂b₂ : a₂ ≤ b₂ := by dsimp [a₂, b₂]; linarith
  let Lbot : ℝ := ∫ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖ ∂volume
  let Ltop : ℝ := ∫ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖ ∂volume
  let Lleft : ℝ := ∫ y in Icc a₂ b₂, ‖fderiv ℝ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume
  let Lright : ℝ := ∫ y in Icc a₂ b₂, ‖fderiv ℝ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume
  have hLbot_nn : 0 ≤ Lbot := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hLtop_nn : 0 ≤ Ltop := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hLleft_nn : 0 ≤ Lleft := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hLright_nn : 0 ≤ Lright := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  let c₀₀ : ℂ := ((z₀.re - t : ℝ) : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I
  let c₁₀ : ℂ := ((z₀.re + t : ℝ) : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I
  let c₀₁ : ℂ := ((z₀.re - t : ℝ) : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I
  have hxt_lo : z₀.re - t ∈ Icc a₁ b₁ :=
    ⟨by dsimp [a₁]; linarith [ht_mem.2], by dsimp [b₁]; linarith [ht_mem.1]⟩
  have hxt_hi : z₀.re + t ∈ Icc a₁ b₁ :=
    ⟨by dsimp [a₁]; linarith [ht_mem.1], by dsimp [b₁]; linarith [ht_mem.2]⟩
  have hyt_lo : z₀.im - t ∈ Icc a₂ b₂ :=
    ⟨by dsimp [a₂]; linarith [ht_mem.2], by dsimp [b₂]; linarith [ht_mem.1]⟩
  have hyt_hi : z₀.im + t ∈ Icc a₂ b₂ :=
    ⟨by dsimp [a₂]; linarith [ht_mem.1], by dsimp [b₂]; linarith [ht_mem.2]⟩
  have hdist_corner : ∀ p ∈ frontier (closedSquare z₀ t),
      ‖f p - f c₀₀‖ ≤ Lbot + Ltop + Lleft + Lright := by
    intro p hp
    have hp_sq : p ∈ closedSquare z₀ t :=
      (isCompact_closedSquare z₀ t).isClosed.closure_eq ▸ frontier_subset_closure hp
    have hp_re : p.re ∈ Icc a₁ b₁ := by
      have := hp_sq.1; simp only [mem_Icc] at this ⊢
      exact ⟨by dsimp [a₁]; linarith [ht_mem.2], by dsimp [b₁]; linarith [ht_mem.2]⟩
    have hp_im : p.im ∈ Icc a₂ b₂ := by
      have := hp_sq.2; simp only [mem_Icc] at this ⊢
      exact ⟨by dsimp [a₂]; linarith [ht_mem.2], by dsimp [b₂]; linarith [ht_mem.2]⟩
    have hnot_open : ¬ ((z₀.re - t < p.re ∧ p.re < z₀.re + t) ∧
        (z₀.im - t < p.im ∧ p.im < z₀.im + t)) := by
      intro hopen
      let W : Set ℂ := {z : ℂ | (z₀.re - t < z.re ∧ z.re < z₀.re + t) ∧
        (z₀.im - t < z.im ∧ z.im < z₀.im + t)}
      have hW_open : IsOpen W :=
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const))
      have hW_sub : W ⊆ closedSquare z₀ t := fun z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
        ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
      exact hp.2 (interior_maximal hW_sub hW_open hopen)
    have hcases : p.im = z₀.im - t ∨ p.im = z₀.im + t ∨
        p.re = z₀.re - t ∨ p.re = z₀.re + t := by
      have h1 := hp_sq.1.1; have h2 := hp_sq.1.2; have h3 := hp_sq.2.1; have h4 := hp_sq.2.2
      by_contra hne
      push Not at hne
      exact hnot_open ⟨⟨lt_of_le_of_ne h1 hne.2.2.1.symm, lt_of_le_of_ne h2 hne.2.2.2⟩,
        ⟨lt_of_le_of_ne h3 hne.1.symm, lt_of_le_of_ne h4 hne.2.1⟩⟩
    rcases hcases with hbot | htop | hleft | hright
    · have hp_eq : p = (p.re : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I := by
        rw [← hbot, Complex.re_add_im]
      rw [hp_eq]
      have hle := norm_sub_le_setIntegral_horiz ha₁b₁ hxt_lo hp_re hac_bot hdiff_bot hint_bot
      linarith
    · have hp_eq : p = (p.re : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I := by
        rw [← htop, Complex.re_add_im]
      rw [hp_eq]
      have h1 := norm_sub_le_setIntegral_horiz ha₁b₁ hxt_lo hp_re hac_top hdiff_top hint_top
      have h2 := norm_sub_le_setIntegral_vert ha₂b₂ hyt_lo hyt_hi hac_left hdiff_left hint_left
      have htri : ‖f ((p.re : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I) - f c₀₀‖ ≤
          ‖f ((p.re : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I) - f c₀₁‖ + ‖f c₀₁ - f c₀₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    · have hp_eq : p = ((z₀.re - t : ℝ) : ℂ) + (p.im : ℂ) * I := by
        rw [← hleft, Complex.re_add_im]
      rw [hp_eq]
      have hle := norm_sub_le_setIntegral_vert ha₂b₂ hyt_lo hp_im hac_left hdiff_left hint_left
      linarith
    · have hp_eq : p = ((z₀.re + t : ℝ) : ℂ) + (p.im : ℂ) * I := by
        rw [← hright, Complex.re_add_im]
      rw [hp_eq]
      have h1 := norm_sub_le_setIntegral_vert ha₂b₂ hyt_lo hp_im hac_right hdiff_right hint_right
      have h2 := norm_sub_le_setIntegral_horiz ha₁b₁ hxt_lo hxt_hi hac_bot hdiff_bot hint_bot
      have htri : ‖f (((z₀.re + t : ℝ) : ℂ) + (p.im : ℂ) * I) - f c₀₀‖ ≤
          ‖f (((z₀.re + t : ℝ) : ℂ) + (p.im : ℂ) * I) - f c₁₀‖ + ‖f c₁₀ - f c₀₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  rw [← f.image_frontier (closedSquare z₀ t)]
  refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [dist_eq_norm]
  have htri : ‖f p - f q‖ ≤ ‖f p - f c₀₀‖ + ‖f q - f c₀₀‖ := by
    calc ‖f p - f q‖ = ‖(f p - f c₀₀) - (f q - f c₀₀)‖ := by congr 1; ring
      _ ≤ ‖f p - f c₀₀‖ + ‖f q - f c₀₀‖ := norm_sub_le _ _
  linarith [hdist_corner p hp, hdist_corner q hq]

/-- Averaging selection on `Icc (r / 2) r`: if `E` is integrable on `Icc (r / 2) r` with
`∫ E ≤ 4 * I` and `Good` holds a.e. on `Icc (r / 2) r`, then some good `t` satisfies
`E t ≤ (8 / r) * I`. -/
private lemma exists_good_le_avg_Icc {r I : ℝ} (hr : 0 < r) {E : ℝ → ℝ} {Good : ℝ → Prop}
    (hE_int : IntegrableOn E (Icc (r / 2) r) volume)
    (hE_le : ∫ t in Icc (r / 2) r, E t ∂volume ≤ 4 * I)
    (hgood_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Icc (r / 2) r), Good t) :
    ∃ t, Good t ∧ E t ≤ (8 / r) * I := by
  by_contra hnone
  push Not at hnone
  have hgt_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Icc (r / 2) r), (8 / r) * I < E t := by
    filter_upwards [hgood_ae] with t ht
    exact hnone t ht
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (8 / r) * I) (Icc (r / 2) r) volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hpos_int : 0 < ∫ t in Icc (r / 2) r, (E t - (8 / r) * I) ∂volume := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun t ↦ E t - (8 / r) * I) ∩ Icc (r / 2) r =ᵐ[volume]
          Icc (r / 2) r := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (sdiff_eq_empty.mpr inter_subset_right ▸ subset_rfl)
          measure_empty, ?_⟩
        have hnull : volume {t : ℝ | t ∈ Icc (r / 2) r ∧ ¬ (8 / r) * I < E t} = 0 := by
          rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hgt_ae
          simpa [not_imp, and_assoc] using hgt_ae
        refine measure_mono_null (fun t ht ↦ ?_) hnull
        exact ⟨ht.1, fun hlt ↦ ht.2 ⟨sub_ne_zero.mpr hlt.ne', ht.1⟩⟩
      rw [measure_congr hsupp, Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    · filter_upwards [hgt_ae] with t ht using sub_nonneg.mpr ht.le
    · exact hE_int.sub hconst_int
  rw [integral_sub hE_int hconst_int, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hpos_int
  have hconst : (r - r / 2) * ((8 / r) * I) = 4 * I := by field_simp [hr.ne']; ring
  linarith

/-- **Courant–Lebesgue area-energy bound on concentric squares**: for a global `ACL²` planar
homeomorphism `f : ℂ ≃ₜ ℂ`, `volume (f '' closedSquare z₀ (r/2))` is controlled by a universal
multiple of `∫⁻ z in closedSquare z₀ r, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)`. -/
private theorem volume_image_closedSquare_half_le {f : ℂ ≃ₜ ℂ}
    (hacl : IsACLOn Set.univ f)
    (hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Set.univ volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ f z)
    (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    volume (f '' closedSquare z₀ (r / 2)) ≤
      ENNReal.ofReal (256 * Real.pi) *
        ∫⁻ z in closedSquare z₀ r, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ∂volume := by
  let a₁ := z₀.re - r
  let b₁ := z₀.re + r
  let a₂ := z₀.im - r
  let b₂ := z₀.im + r
  have ha₁b₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
  have ha₂b₂ : a₂ ≤ b₂ := by dsimp [a₂, b₂]; linarith
  let g : ℂ → ℝ := fun z ↦ ‖fderiv ℝ f z‖ ^ 2
  have hDf_meas : Measurable (fun z : ℂ ↦ ‖fderiv ℝ f z‖) := (measurable_fderiv ℝ f).norm
  have hg_int : IntegrableOn g (closedSquare z₀ r) volume :=
    hloc.integrableOn_compact_subset (subset_univ _) (isCompact_closedSquare z₀ r)
  have hmp := Complex.measurePreserving_measurableEquivRealProd_reProdIm
    (s := Icc a₁ b₁) (t := Icc a₂ b₂) measurableSet_Icc measurableSet_Icc
  have hg_prod : Integrable (fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) + (p.2 : ℂ) * I))
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    have h1 : Integrable ((fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) + (p.2 : ℂ) * I)) ∘
        Complex.measurableEquivRealProd) (volume.restrict (Icc a₁ b₁ ×ℂ Icc a₂ b₂)) := by
      have heq : ((fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) + (p.2 : ℂ) * I)) ∘
          Complex.measurableEquivRealProd) = g := by
        ext z; simp [Complex.re_add_im]
      rw [heq, ← closedSquare_eq_reProdIm]
      exact hg_int
    exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp h1
  let Ebot : ℝ → ℝ :=
    fun t ↦ ∫ x in Icc a₁ b₁, g ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I) ∂volume
  let Etop : ℝ → ℝ :=
    fun t ↦ ∫ x in Icc a₁ b₁, g ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I) ∂volume
  let Eleft : ℝ → ℝ :=
    fun t ↦ ∫ y in Icc a₂ b₂, g (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I) ∂volume
  let Eright : ℝ → ℝ :=
    fun t ↦ ∫ y in Icc a₂ b₂, g (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I) ∂volume
  let I_Q : ℝ := ∫ z in closedSquare z₀ r, g z ∂volume
  have hI_Q_eq_symm : I_Q = ∫ y in Icc a₂ b₂,
      (∫ x in Icc a₁ b₁, g ((x : ℂ) + (y : ℂ) * I) ∂volume) ∂volume := by
    have h1 := hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) + (p.2 : ℂ) * I))
    rw [MeasureTheory.integral_prod_symm _ hg_prod] at h1
    rw [← h1]
    dsimp [I_Q]
    rw [closedSquare_eq_reProdIm]
    congr 1; ext z; simp [Complex.re_add_im]
  have hI_Q_eq_prod : I_Q = ∫ x in Icc a₁ b₁,
      (∫ y in Icc a₂ b₂, g ((x : ℂ) + (y : ℂ) * I) ∂volume) ∂volume := by
    have h1 := hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) + (p.2 : ℂ) * I))
    rw [MeasureTheory.integral_prod _ hg_prod] at h1
    rw [← h1]
    dsimp [I_Q]
    rw [closedSquare_eq_reProdIm]
    congr 1; ext z; simp [Complex.re_add_im]
  have hEy_int : IntegrableOn
      (fun y : ℝ ↦ ∫ x in Icc a₁ b₁, g ((x : ℂ) + (y : ℂ) * I) ∂volume)
      (Icc a₂ b₂) volume := hg_prod.integral_prod_right
  have hEx_int : IntegrableOn
      (fun x : ℝ ↦ ∫ y in Icc a₂ b₂, g ((x : ℂ) + (y : ℂ) * I) ∂volume)
      (Icc a₁ b₁) volume := hg_prod.integral_prod_left
  have hsub_bot : Icc (z₀.im - r) (z₀.im - r / 2) ⊆ Icc a₂ b₂ :=
    Icc_subset_Icc le_rfl (by dsimp [b₂]; linarith)
  have hsub_top : Icc (z₀.im + r / 2) (z₀.im + r) ⊆ Icc a₂ b₂ :=
    Icc_subset_Icc (by dsimp [a₂]; linarith) le_rfl
  have hsub_left : Icc (z₀.re - r) (z₀.re - r / 2) ⊆ Icc a₁ b₁ :=
    Icc_subset_Icc le_rfl (by dsimp [b₁]; linarith)
  have hsub_right : Icc (z₀.re + r / 2) (z₀.re + r) ⊆ Icc a₁ b₁ :=
    Icc_subset_Icc (by dsimp [a₁]; linarith) le_rfl
  have hEbot_le : ∫ t in Icc (r / 2) r, Ebot t ∂volume ≤ I_Q := by
    rw [setIntegral_sub_Icc z₀.im (r / 2) r
      (fun y : ℝ ↦ ∫ x in Icc a₁ b₁, g ((x : ℂ) + (y : ℂ) * I) ∂volume), hI_Q_eq_symm]
    exact setIntegral_mono_set hEy_int
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      hsub_bot.eventuallySubset
  have hEtop_le : ∫ t in Icc (r / 2) r, Etop t ∂volume ≤ I_Q := by
    rw [setIntegral_add_Icc z₀.im (r / 2) r
      (fun y : ℝ ↦ ∫ x in Icc a₁ b₁, g ((x : ℂ) + (y : ℂ) * I) ∂volume), hI_Q_eq_symm]
    exact setIntegral_mono_set hEy_int
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      hsub_top.eventuallySubset
  have hEleft_le : ∫ t in Icc (r / 2) r, Eleft t ∂volume ≤ I_Q := by
    rw [setIntegral_sub_Icc z₀.re (r / 2) r
      (fun x : ℝ ↦ ∫ y in Icc a₂ b₂, g ((x : ℂ) + (y : ℂ) * I) ∂volume), hI_Q_eq_prod]
    exact setIntegral_mono_set hEx_int
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      hsub_left.eventuallySubset
  have hEright_le : ∫ t in Icc (r / 2) r, Eright t ∂volume ≤ I_Q := by
    rw [setIntegral_add_Icc z₀.re (r / 2) r
      (fun x : ℝ ↦ ∫ y in Icc a₂ b₂, g ((x : ℂ) + (y : ℂ) * I) ∂volume), hI_Q_eq_prod]
    exact setIntegral_mono_set hEx_int
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      hsub_right.eventuallySubset
  have hEbot_int : IntegrableOn Ebot (Icc (r / 2) r) volume :=
    integrableOn_comp_sub_Icc
      (F := fun y : ℝ ↦ ∫ x in Icc a₁ b₁, g ((x : ℂ) + (y : ℂ) * I) ∂volume)
      (hEy_int.mono_set hsub_bot)
  have hEtop_int : IntegrableOn Etop (Icc (r / 2) r) volume :=
    integrableOn_comp_add_Icc
      (F := fun y : ℝ ↦ ∫ x in Icc a₁ b₁, g ((x : ℂ) + (y : ℂ) * I) ∂volume)
      (hEy_int.mono_set hsub_top)
  have hEleft_int : IntegrableOn Eleft (Icc (r / 2) r) volume :=
    integrableOn_comp_sub_Icc
      (F := fun x : ℝ ↦ ∫ y in Icc a₂ b₂, g ((x : ℂ) + (y : ℂ) * I) ∂volume)
      (hEx_int.mono_set hsub_left)
  have hEright_int : IntegrableOn Eright (Icc (r / 2) r) volume :=
    integrableOn_comp_add_Icc
      (F := fun x : ℝ ↦ ∫ y in Icc a₂ b₂, g ((x : ℂ) + (y : ℂ) * I) ∂volume)
      (hEx_int.mono_set hsub_right)
  obtain ⟨hacl_h, hacl_v⟩ := hacl a₁ b₁ a₂ b₂ ha₁b₁ ha₂b₂ (subset_univ _)
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc a₁ b₁)).prod
      (volume.restrict (Icc a₂ b₂))),
      DifferentiableAt ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    have h1 : ∀ᵐ z ∂volume.restrict (Icc a₁ b₁ ×ℂ Icc a₂ b₂),
        DifferentiableAt ℝ f ((z.re : ℂ) + (z.im : ℂ) * I) := by
      filter_upwards [ae_restrict_of_ae hdiff] with z hz
      rwa [Complex.re_add_im]
    exact hmp.symm.quasiMeasurePreserving.ae h1
  have hdiff_y : ∀ᵐ (y : ℝ) ∂volume.restrict (Icc a₂ b₂),
      ∀ᵐ (x : ℝ) ∂volume.restrict (Icc a₁ b₁),
        DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_prod)
  have hdiff_x : ∀ᵐ (x : ℝ) ∂volume.restrict (Icc a₁ b₁),
      ∀ᵐ (y : ℝ) ∂volume.restrict (Icc a₂ b₂),
        DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) :=
    Measure.ae_ae_of_ae_prod hdiff_prod
  have hsq_y : ∀ᵐ (y : ℝ) ∂volume.restrict (Icc a₂ b₂),
      IntegrableOn (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) (Icc a₁ b₁) volume :=
    hg_prod.prod_left_ae
  have hsq_x : ∀ᵐ (x : ℝ) ∂volume.restrict (Icc a₁ b₁),
      IntegrableOn (fun y : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) (Icc a₂ b₂) volume :=
    hg_prod.prod_right_ae
  let Good : ℝ → Prop := fun t ↦
    t ∈ Icc (r / 2) r ∧
    AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)) a₁ b₁ ∧
    AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)) a₁ b₁ ∧
    AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)) a₂ b₂ ∧
    AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)) a₂ b₂ ∧
    (∀ᵐ (x : ℝ) ∂volume.restrict (Icc a₁ b₁),
      DifferentiableAt ℝ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)) ∧
    (∀ᵐ (x : ℝ) ∂volume.restrict (Icc a₁ b₁),
      DifferentiableAt ℝ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)) ∧
    (∀ᵐ (y : ℝ) ∂volume.restrict (Icc a₂ b₂),
      DifferentiableAt ℝ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)) ∧
    (∀ᵐ (y : ℝ) ∂volume.restrict (Icc a₂ b₂),
      DifferentiableAt ℝ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)) ∧
    IntegrableOn (fun x : ℝ ↦ g ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)) (Icc a₁ b₁) volume ∧
    IntegrableOn (fun x : ℝ ↦ g ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)) (Icc a₁ b₁) volume ∧
    IntegrableOn (fun y : ℝ ↦ g (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)) (Icc a₂ b₂) volume ∧
    IntegrableOn (fun y : ℝ ↦ g (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)) (Icc a₂ b₂) volume
  have hgood_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Icc (r / 2) r), Good t := by
    have hmem : ∀ᵐ (t : ℝ) ∂volume.restrict (Icc (r / 2) r), t ∈ Icc (r / 2) r :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem,
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_bot hacl_h),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_top hacl_h),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_left hacl_v),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_right hacl_v),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_bot hdiff_y),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_top hdiff_y),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_left hdiff_x),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_right hdiff_x),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_bot hsq_y),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_top hsq_y),
      ae_comp_sub_Icc (ae_restrict_of_ae_restrict_of_subset hsub_left hsq_x),
      ae_comp_add_Icc (ae_restrict_of_ae_restrict_of_subset hsub_right hsq_x)] with
        t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  let Esum : ℝ → ℝ := fun t ↦ Ebot t + Etop t + Eleft t + Eright t
  have hEsum_int : IntegrableOn Esum (Icc (r / 2) r) volume :=
    ((hEbot_int.add hEtop_int).add hEleft_int).add hEright_int
  have hEsum_integral_le : ∫ t in Icc (r / 2) r, Esum t ∂volume ≤ 4 * I_Q := by
    have h12 : IntegrableOn (fun t ↦ Ebot t + Etop t) (Icc (r / 2) r) volume :=
      hEbot_int.add hEtop_int
    have h123 : IntegrableOn (fun t ↦ Ebot t + Etop t + Eleft t) (Icc (r / 2) r) volume :=
      h12.add hEleft_int
    have heq : ∫ t in Icc (r / 2) r, Esum t ∂volume =
        (∫ t in Icc (r / 2) r, Ebot t ∂volume) + (∫ t in Icc (r / 2) r, Etop t ∂volume) +
        (∫ t in Icc (r / 2) r, Eleft t ∂volume) + (∫ t in Icc (r / 2) r, Eright t ∂volume) := by
      dsimp only [Esum]
      rw [integral_add h123 hEright_int, integral_add h12 hEleft_int,
        integral_add hEbot_int hEtop_int]
    linarith
  obtain ⟨t, ⟨ht_mem, hac_bot, hac_top, hac_left, hac_right,
    hdiff_bot, hdiff_top, hdiff_left, hdiff_right,
    hsq_bot, hsq_top, hsq_left, hsq_right⟩, hEsum_le⟩ :=
    exists_good_le_avg_Icc hr hEsum_int hEsum_integral_le hgood_ae
  let Lbot : ℝ := ∫ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖ ∂volume
  let Ltop : ℝ := ∫ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖ ∂volume
  let Lleft : ℝ := ∫ y in Icc a₂ b₂, ‖fderiv ℝ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume
  let Lright : ℝ := ∫ y in Icc a₂ b₂, ‖fderiv ℝ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖ ∂volume
  have hint_bot : IntegrableOn
      (fun x : ℝ ↦ ‖fderiv ℝ f ((x : ℂ) + ((z₀.im - t : ℝ) : ℂ) * I)‖) (Icc a₁ b₁) volume :=
    integrableOn_of_sq_Icc (fun _ ↦ norm_nonneg _)
      (hDf_meas.comp (continuous_ofReal.add continuous_const).measurable).aestronglyMeasurable
      hsq_bot
  have hint_top : IntegrableOn
      (fun x : ℝ ↦ ‖fderiv ℝ f ((x : ℂ) + ((z₀.im + t : ℝ) : ℂ) * I)‖) (Icc a₁ b₁) volume :=
    integrableOn_of_sq_Icc (fun _ ↦ norm_nonneg _)
      (hDf_meas.comp (continuous_ofReal.add continuous_const).measurable).aestronglyMeasurable
      hsq_top
  have hint_left : IntegrableOn
      (fun y : ℝ ↦ ‖fderiv ℝ f (((z₀.re - t : ℝ) : ℂ) + (y : ℂ) * I)‖) (Icc a₂ b₂) volume :=
    integrableOn_of_sq_Icc (fun _ ↦ norm_nonneg _)
      (hDf_meas.comp (continuous_const.add
        (continuous_ofReal.mul continuous_const)).measurable).aestronglyMeasurable
      hsq_left
  have hint_right : IntegrableOn
      (fun y : ℝ ↦ ‖fderiv ℝ f (((z₀.re + t : ℝ) : ℂ) + (y : ℂ) * I)‖) (Icc a₂ b₂) volume :=
    integrableOn_of_sq_Icc (fun _ ↦ norm_nonneg _)
      (hDf_meas.comp (continuous_const.add
        (continuous_ofReal.mul continuous_const)).measurable).aestronglyMeasurable
      hsq_right
  let D : ℝ := 2 * (Lbot + Ltop + Lleft + Lright)
  have hD_nn : 0 ≤ D := by
    have h1 : 0 ≤ Lbot := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ Ltop := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
    have h3 : 0 ≤ Lleft := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
    have h4 : 0 ≤ Lright := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
    dsimp only [D]; linarith
  have hdiam_le : Metric.diam (frontier (f '' closedSquare z₀ t)) ≤ D :=
    diam_frontier_image_closedSquare_le z₀ hr ht_mem hac_bot hac_top hac_left hac_right
      hdiff_bot hdiff_top hdiff_left hdiff_right hint_bot hint_top hint_left hint_right
  have hCS_bot : Lbot ^ 2 ≤ (2 * r) * Ebot t := by
    simpa [Lbot, Ebot, a₁, b₁, show z₀.re + r - (z₀.re - r) = 2 * r by ring] using
      sq_setIntegral_Icc_le ha₁b₁ (fun _ ↦ norm_nonneg _) hint_bot.aestronglyMeasurable hsq_bot
  have hCS_top : Ltop ^ 2 ≤ (2 * r) * Etop t := by
    simpa [Ltop, Etop, a₁, b₁, show z₀.re + r - (z₀.re - r) = 2 * r by ring] using
      sq_setIntegral_Icc_le ha₁b₁ (fun _ ↦ norm_nonneg _) hint_top.aestronglyMeasurable hsq_top
  have hCS_left : Lleft ^ 2 ≤ (2 * r) * Eleft t := by
    simpa [Lleft, Eleft, a₂, b₂, show z₀.im + r - (z₀.im - r) = 2 * r by ring] using
      sq_setIntegral_Icc_le ha₂b₂ (fun _ ↦ norm_nonneg _) hint_left.aestronglyMeasurable hsq_left
  have hCS_right : Lright ^ 2 ≤ (2 * r) * Eright t := by
    simpa [Lright, Eright, a₂, b₂, show z₀.im + r - (z₀.im - r) = 2 * r by ring] using
      sq_setIntegral_Icc_le ha₂b₂ (fun _ ↦ norm_nonneg _) hint_right.aestronglyMeasurable hsq_right
  have hD_sq : D ^ 2 ≤ 256 * I_Q := by
    have hsum4 : (Lbot + Ltop + Lleft + Lright) ^ 2 ≤
        4 * (Lbot ^ 2 + Ltop ^ 2 + Lleft ^ 2 + Lright ^ 2) := by
      have hsq : 0 ≤ (Lbot - Ltop) ^ 2 + (Lbot - Lleft) ^ 2 + (Lbot - Lright) ^ 2 +
          (Ltop - Lleft) ^ 2 + (Ltop - Lright) ^ 2 + (Lleft - Lright) ^ 2 := by positivity
      linarith
    have h1 : D ^ 2 ≤ 32 * r * Esum t := by
      have hcs : Lbot ^ 2 + Ltop ^ 2 + Lleft ^ 2 + Lright ^ 2 ≤ 2 * r * Esum t := by
        dsimp only [Esum]; linarith
      have hD_eq : D ^ 2 = 4 * (Lbot + Ltop + Lleft + Lright) ^ 2 := by dsimp only [D]; ring
      linarith
    have h2 : 32 * r * Esum t ≤ 32 * r * ((8 / r) * I_Q) :=
      mul_le_mul_of_nonneg_left hEsum_le (by linarith)
    have h3 : 32 * r * ((8 / r) * I_Q) = 256 * I_Q := by field_simp [hr.ne']; ring
    linarith
  have hball_sub : f '' closedSquare z₀ (r / 2) ⊆ Metric.closedBall (f z₀) D := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall]
    have hK_cpt : IsCompact (f '' closedSquare z₀ t) :=
      (isCompact_closedSquare z₀ t).image f.continuous
    have hz_mem : f z ∈ f '' closedSquare z₀ t :=
      mem_image_of_mem f (closedSquare_mono ht_mem.1 hz)
    have hz₀_mem : f z₀ ∈ f '' closedSquare z₀ t :=
      mem_image_of_mem f (self_mem_closedSquare z₀ (by linarith [ht_mem.1]))
    exact (dist_le_diam_frontier_of_isCompact hK_cpt hz_mem hz₀_mem).trans hdiam_le
  have hpi_eq : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
  have hpiD : Real.pi * D ^ 2 ≤ 256 * Real.pi * I_Q := by
    calc Real.pi * D ^ 2 ≤ Real.pi * (256 * I_Q) :=
          mul_le_mul_of_nonneg_left hD_sq Real.pi_pos.le
      _ = 256 * Real.pi * I_Q := by ring
  have hvol_le : volume (f '' closedSquare z₀ (r / 2)) ≤
      ENNReal.ofReal (256 * Real.pi * I_Q) := by
    calc volume (f '' closedSquare z₀ (r / 2))
        ≤ volume (Metric.closedBall (f z₀) D) := measure_mono hball_sub
      _ = ENNReal.ofReal D ^ 2 * NNReal.pi := Complex.volume_closedBall (f z₀) D
      _ = ENNReal.ofReal (Real.pi * D ^ 2) := by
          rw [← ENNReal.ofReal_pow hD_nn, hpi_eq, ← ENNReal.ofReal_mul (sq_nonneg D), mul_comm]
      _ ≤ ENNReal.ofReal (256 * Real.pi * I_Q) := ENNReal.ofReal_le_ofReal hpiD
  calc volume (f '' closedSquare z₀ (r / 2))
      ≤ ENNReal.ofReal (256 * Real.pi * I_Q) := hvol_le
    _ = ENNReal.ofReal (256 * Real.pi) * ENNReal.ofReal I_Q :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (256 * Real.pi) *
          ∫⁻ z in closedSquare z₀ r, ENNReal.ofReal (g z) ∂volume := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-! #### Dyadic Whitney decomposition of an open subset of `ℂ` -/

/-- Dyadic side length `2^(-k)` for generation `k : ℕ`. -/
private noncomputable def dyadicSide (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

private lemma dyadicSide_pos (k : ℕ) : 0 < dyadicSide k :=
  pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k

private lemma dyadicSide_succ (k : ℕ) : dyadicSide (k + 1) = dyadicSide k / 2 := by
  rw [dyadicSide, dyadicSide, pow_succ, div_eq_mul_inv]

/-- Center of the dyadic square `(k, m, n)`. -/
private noncomputable def dyadicCenter (q : ℕ × ℤ × ℤ) : ℂ :=
  (((q.2.1 : ℝ) + 1 / 2) * dyadicSide q.1 : ℝ) +
    ((((q.2.2 : ℝ) + 1 / 2) * dyadicSide q.1 : ℝ) : ℂ) * I

/-- Closed dyadic square `D(k, m, n)` of half-side `dyadicSide k / 2`. -/
private noncomputable def dyadicSquare (q : ℕ × ℤ × ℤ) : Set ℂ :=
  closedSquare (dyadicCenter q) (dyadicSide q.1 / 2)

/-- Doubled dyadic square `2 D(k, m, n)` of half-side `dyadicSide k`. -/
private noncomputable def dyadicSquareTwo (q : ℕ × ℤ × ℤ) : Set ℂ :=
  closedSquare (dyadicCenter q) (dyadicSide q.1)

/-- Tripled dyadic square `3 D(k, m, n)` of half-side `(3 / 2) * dyadicSide k`. -/
private noncomputable def dyadicSquareThree (q : ℕ × ℤ × ℤ) : Set ℂ :=
  closedSquare (dyadicCenter q) ((3 / 2) * dyadicSide q.1)

/-- Parent of a dyadic index `(k + 1, m, n)` at generation `k`. -/
private def dyadicParent (q : ℕ × ℤ × ℤ) : ℕ × ℤ × ℤ :=
  (q.1 - 1, q.2.1 / 2, q.2.2 / 2)

private lemma two_mul_ediv_two_bounds (m : ℤ) :
    (2 * ((m / 2 : ℤ) : ℝ) ≤ (m : ℝ)) ∧ ((m : ℝ) ≤ 2 * ((m / 2 : ℤ) : ℝ) + 1) := by
  have h1 : 2 * (m / 2) ≤ m := by omega
  have h2 : m ≤ 2 * (m / 2) + 1 := by omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma dyadicSquare_subset_parent {q : ℕ × ℤ × ℤ} (hq : 0 < q.1) :
    dyadicSquare q ⊆ dyadicSquare (dyadicParent q) := by
  rcases q with ⟨k, m, n⟩
  rcases k with _ | k'
  · exact absurd hq (lt_irrefl 0)
  have hs : dyadicSide (k' + 1) = dyadicSide k' / 2 := dyadicSide_succ k'
  have hs_pos : 0 < dyadicSide (k' + 1) := dyadicSide_pos (k' + 1)
  obtain ⟨hm_lo, hm_hi⟩ := two_mul_ediv_two_bounds m
  obtain ⟨hn_lo, hn_hi⟩ := two_mul_ediv_two_bounds n
  intro z hz
  simp only [dyadicSquare, dyadicParent, closedSquare, dyadicCenter, mem_closedComplexRect_iff,
    mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add, Nat.add_sub_cancel] at hz ⊢
  rw [hs] at hz
  constructor <;> constructor <;> nlinarith

private lemma dyadicSquareThree_parent_subset_of_add_four {q₁ q₂ : ℕ × ℤ × ℤ} {w : ℂ}
    (hw₁ : w ∈ dyadicSquareTwo q₁) (hw₂ : w ∈ dyadicSquareTwo q₂) (hk : q₁.1 + 4 ≤ q₂.1) :
    dyadicSquareThree (dyadicParent q₂) ⊆ dyadicSquareThree q₁ := by
  rcases q₁ with ⟨k₁, m₁, n₁⟩
  rcases q₂ with ⟨k₂, m₂, n₂⟩
  dsimp only at hk
  rcases k₂ with _ | k₂'
  · omega
  have hs_le : dyadicSide (k₂' + 1) ≤ dyadicSide k₁ / 16 := by
    calc dyadicSide (k₂' + 1)
        ≤ dyadicSide (k₁ + 4) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = dyadicSide k₁ / 16 := by rw [dyadicSide, dyadicSide, pow_add]; norm_num; ring
  have hs_par : dyadicSide k₂' = 2 * dyadicSide (k₂' + 1) := by
    rw [dyadicSide_succ]; ring
  have hs₂_pos : 0 < dyadicSide (k₂' + 1) := dyadicSide_pos (k₂' + 1)
  obtain ⟨hm_lo, hm_hi⟩ := two_mul_ediv_two_bounds m₂
  obtain ⟨hn_lo, hn_hi⟩ := two_mul_ediv_two_bounds n₂
  intro z hz
  simp only [dyadicSquareTwo, dyadicSquareThree, dyadicParent, closedSquare, dyadicCenter,
    mem_closedComplexRect_iff, mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
    I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add,
    Nat.add_sub_cancel] at hw₁ hw₂ hz ⊢
  rw [hs_par] at hz
  constructor <;> constructor <;> nlinarith

/-- Whitney dyadic indices for an open set `G ⊆ ℂ`: maximal dyadic squares with `3 D ⊆ G`. -/
private def whitneySet (G : Set ℂ) : Set (ℕ × ℤ × ℤ) :=
  {q | dyadicSquareThree q ⊆ G ∧ (0 < q.1 → ¬ dyadicSquareThree (dyadicParent q) ⊆ G)}

private lemma subset_iUnion_whitneySet {G : Set ℂ} (hG : IsOpen G) :
    G ⊆ ⋃ q : whitneySet G, dyadicSquare q.val := by
  classical
  intro z hz
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hG z hz
  have hex : ∃ k : ℕ, ∃ m n : ℤ,
      z ∈ dyadicSquare (k, m, n) ∧ dyadicSquareThree (k, m, n) ⊆ G := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < r / 4 by linarith)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hsk_pos : 0 < dyadicSide k := dyadicSide_pos k
    let m : ℤ := ⌊z.re / dyadicSide k⌋
    let n : ℤ := ⌊z.im / dyadicSide k⌋
    have hm1 : (m : ℝ) * dyadicSide k ≤ z.re :=
      (le_div_iff₀ hsk_pos).mp (Int.floor_le (z.re / dyadicSide k))
    have hm2 : z.re < ((m : ℝ) + 1) * dyadicSide k :=
      (div_lt_iff₀ hsk_pos).mp (Int.lt_floor_add_one (z.re / dyadicSide k))
    have hn1 : (n : ℝ) * dyadicSide k ≤ z.im :=
      (le_div_iff₀ hsk_pos).mp (Int.floor_le (z.im / dyadicSide k))
    have hn2 : z.im < ((n : ℝ) + 1) * dyadicSide k :=
      (div_lt_iff₀ hsk_pos).mp (Int.lt_floor_add_one (z.im / dyadicSide k))
    refine ⟨k, m, n, ?_, ?_⟩
    · simp only [dyadicSquare, closedSquare, dyadicCenter, mem_closedComplexRect_iff, mem_Icc,
        add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
        add_im, mul_im, zero_add]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · intro u hu
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [dyadicSquareThree, closedSquare, dyadicCenter, mem_closedComplexRect_iff, mem_Icc,
        add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
        add_im, mul_im, zero_add] at hu
      have hre : |(u - z).re| ≤ 2 * dyadicSide k := by
        rw [sub_re, abs_le]; constructor <;> linarith
      have him : |(u - z).im| ≤ 2 * dyadicSide k := by
        rw [sub_im, abs_le]; constructor <;> linarith
      have hnorm : ‖u - z‖ ≤ |(u - z).re| + |(u - z).im| := by
        calc ‖u - z‖ = ‖(((u - z).re : ℂ) + ((u - z).im : ℂ) * I)‖ := by rw [Complex.re_add_im]
          _ ≤ ‖((u - z).re : ℂ)‖ + ‖((u - z).im : ℂ) * I‖ := norm_add_le _ _
          _ = |(u - z).re| + |(u - z).im| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_eq_abs, Real.norm_eq_abs]
      have hsk_lt : dyadicSide k < r / 4 := hk
      linarith
  let k₀ : ℕ := Nat.find hex
  obtain ⟨m, n, hz_in, hsub⟩ := Nat.find_spec hex
  have hmem_W : (k₀, m, n) ∈ whitneySet G := by
    refine ⟨hsub, fun hk_pos hpar ↦ ?_⟩
    have hlt : k₀ - 1 < k₀ := Nat.sub_lt hk_pos one_pos
    exact Nat.find_min hex hlt ⟨m / 2, n / 2, dyadicSquare_subset_parent hk_pos hz_in, hpar⟩
  exact mem_iUnion.mpr ⟨⟨(k₀, m, n), hmem_W⟩, hz_in⟩

/-- Every point `w ∈ ℂ` belongs to at most `36` doubled Whitney squares `2 D(q)`. -/
private lemma tsum_indicator_dyadicSquareTwo_le (G : Set ℂ) (φ : ℂ → ℝ≥0∞) (w : ℂ) :
    ∑' q : whitneySet G, (dyadicSquareTwo q.val).indicator φ w ≤
      36 * G.indicator φ w := by
  classical
  by_cases hne : ∃ q : whitneySet G, w ∈ dyadicSquareTwo q.val
  · have hwG : w ∈ G := by
      obtain ⟨q, hq⟩ := hne
      exact q.property.1 (closedSquare_mono (by linarith [dyadicSide_pos q.val.1]) hq)
    have hex_k : ∃ k : ℕ, ∃ q : whitneySet G, q.val.1 = k ∧ w ∈ dyadicSquareTwo q.val := by
      obtain ⟨q, hq⟩ := hne
      exact ⟨q.val.1, q, rfl, hq⟩
    let k₀ : ℕ := Nat.find hex_k
    obtain ⟨q₀, hq₀_k, hq₀_w⟩ := Nat.find_spec hex_k
    let box (k : ℕ) : Finset (ℕ × ℤ × ℤ) :=
      let m₀ : ℤ := ⌊w.re / dyadicSide k - 3 / 2⌋
      let n₀ : ℤ := ⌊w.im / dyadicSide k - 3 / 2⌋
      (({k} : Finset ℕ) ×ˢ (({m₀, m₀ + 1, m₀ + 2} : Finset ℤ) ×ˢ
        ({n₀, n₀ + 1, n₀ + 2} : Finset ℤ)))
    let F_raw : Finset (ℕ × ℤ × ℤ) :=
      (Finset.Ico k₀ (k₀ + 4)).biUnion box
    let F : Finset (whitneySet G) := F_raw.subtype (· ∈ whitneySet G)
    have hF_card : F.card ≤ 36 := by
      calc F.card ≤ F_raw.card := by
            rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
        _ ≤ ∑ k ∈ Finset.Ico k₀ (k₀ + 4), (box k).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Finset.Ico k₀ (k₀ + 4), 9 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            dsimp only [box]
            rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul]
            have h3 (a : ℤ) : ({a, a + 1, a + 2} : Finset ℤ).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                (by simp)))
            exact Nat.mul_le_mul (h3 _) (h3 _)
        _ = 36 := by simp
    have hsupp : Function.support
        (fun q : whitneySet G ↦ (dyadicSquareTwo q.val).indicator φ w) ⊆
        (F : Set (whitneySet G)) := by
      intro q hq_supp
      have hwq : w ∈ dyadicSquareTwo q.val := by
        by_contra hnot
        exact hq_supp (indicator_of_notMem hnot φ)
      have hk_lo : k₀ ≤ q.val.1 := Nat.find_min' hex_k ⟨q, rfl, hwq⟩
      have hk_hi : q.val.1 < k₀ + 4 := by
        by_contra hge
        push Not at hge
        have hpar_sub :=
          dyadicSquareThree_parent_subset_of_add_four hq₀_w hwq (hq₀_k.symm ▸ hge)
        exact q.property.2 (by omega) (hpar_sub.trans q₀.property.1)
      rw [Finset.mem_coe, Finset.mem_subtype]
      refine Finset.mem_biUnion.mpr ⟨q.val.1, Finset.mem_Ico.mpr ⟨hk_lo, hk_hi⟩, ?_⟩
      dsimp only [box]
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_insert]
      have hsk_pos : 0 < dyadicSide q.val.1 := dyadicSide_pos q.val.1
      simp only [dyadicSquareTwo, closedSquare, dyadicCenter, mem_closedComplexRect_iff, mem_Icc,
        add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
        add_im, mul_im, zero_add] at hwq
      have hbound_int : ∀ (x : ℝ) (j : ℤ),
          ((j : ℝ) + 1 / 2) * dyadicSide q.val.1 - dyadicSide q.val.1 ≤ x →
          x ≤ ((j : ℝ) + 1 / 2) * dyadicSide q.val.1 + dyadicSide q.val.1 →
          j = ⌊x / dyadicSide q.val.1 - 3 / 2⌋ ∨
          j = ⌊x / dyadicSide q.val.1 - 3 / 2⌋ + 1 ∨
          j = ⌊x / dyadicSide q.val.1 - 3 / 2⌋ + 2 := by
        intro x j h1 h2
        let u : ℝ := x / dyadicSide q.val.1 - 3 / 2
        have hj1 : u ≤ (j : ℝ) := by
          dsimp only [u]
          rw [sub_le_iff_le_add, div_le_iff₀ hsk_pos]; linarith
        have hj2 : (j : ℝ) ≤ u + 2 := by
          have hdiv : (j : ℝ) ≤ x / dyadicSide q.val.1 + 1 / 2 := by
            rw [← sub_le_iff_le_add, le_div_iff₀ hsk_pos]; linarith
          dsimp only [u]; linarith
        have hfl_le : (⌊u⌋ : ℝ) ≤ (j : ℝ) := (Int.floor_le u).trans hj1
        have hfl_gt : (j : ℝ) < (⌊u⌋ : ℝ) + 3 := by
          have := Int.lt_floor_add_one u
          linarith
        have h1' : ⌊u⌋ ≤ j := by exact_mod_cast hfl_le
        have h2' : j < ⌊u⌋ + 3 := by exact_mod_cast hfl_gt
        dsimp only [u] at h1' h2'
        omega
      exact ⟨trivial, hbound_int w.re q.val.2.1 hwq.1.1 hwq.1.2,
        hbound_int w.im q.val.2.2 hwq.2.1 hwq.2.2⟩
    rw [tsum_eq_sum (s := F) fun q hq ↦ by
      by_contra hne0
      exact hq (hsupp hne0)]
    rw [indicator_of_mem hwG]
    calc ∑ q ∈ F, (dyadicSquareTwo q.val).indicator φ w
        ≤ ∑ _q ∈ F, φ w := Finset.sum_le_sum fun q _ ↦ indicator_le_self _ _ w
      _ = (F.card : ℝ≥0∞) * φ w := by simp
      _ ≤ 36 * φ w := by gcongr; exact_mod_cast hF_card
  · push Not at hne
    have hzero : ∀ q : whitneySet G, (dyadicSquareTwo q.val).indicator φ w = 0 := fun q ↦
      indicator_of_notMem (hne q) φ
    simp [hzero]

/-- Area bound for the image of any subset `E` of an open set `G` via the dyadic Whitney
decomposition. -/
private lemma volume_image_le_of_isOpen {f : ℂ ≃ₜ ℂ}
    (hacl : IsACLOn Set.univ f)
    (hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Set.univ volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ f z)
    {E G : Set ℂ} (hG : IsOpen G) (hEG : E ⊆ G) :
    volume (f '' E) ≤ ENNReal.ofReal (256 * Real.pi) * 36 *
      ∫⁻ z in G, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ∂volume := by
  let φ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)
  have hφ_meas : Measurable φ := ((measurable_fderiv ℝ f).norm.pow_const 2).ennreal_ofReal
  have hdyad_meas (q : ℕ × ℤ × ℤ) : MeasurableSet (dyadicSquareTwo q) :=
    (isCompact_closedSquare _ _).measurableSet
  have hcov : f '' E ⊆ ⋃ q : whitneySet G, f '' dyadicSquare q.val := by
    calc f '' E ⊆ f '' G := image_mono hEG
      _ ⊆ f '' ⋃ q : whitneySet G, dyadicSquare q.val :=
          image_mono (subset_iUnion_whitneySet hG)
      _ = ⋃ q : whitneySet G, f '' dyadicSquare q.val := image_iUnion
  have htsum_eq :
      ∑' q : whitneySet G, ∫⁻ z, (dyadicSquareTwo q.val).indicator φ z ∂volume =
      ∫⁻ z, ∑' q : whitneySet G, (dyadicSquareTwo q.val).indicator φ z ∂volume :=
    (lintegral_tsum (f := fun (q : whitneySet G) (z : ℂ) ↦
      (dyadicSquareTwo q.val).indicator φ z)
      (fun q ↦ (hφ_meas.indicator (hdyad_meas q.val)).aemeasurable)).symm
  have hmono_int :
      ∫⁻ z, ∑' q : whitneySet G, (dyadicSquareTwo q.val).indicator φ z ∂volume ≤
      ∫⁻ z, 36 * G.indicator φ z ∂volume :=
    lintegral_mono fun z ↦ tsum_indicator_dyadicSquareTwo_le G φ z
  have hconst_int :
      ∫⁻ z, 36 * G.indicator φ z ∂volume = 36 * ∫⁻ z in G, φ z ∂volume := by
    rw [lintegral_const_mul _ (hφ_meas.indicator hG.measurableSet),
      lintegral_indicator hG.measurableSet]
  calc volume (f '' E)
      ≤ volume (⋃ q : whitneySet G, f '' dyadicSquare q.val) := measure_mono hcov
    _ ≤ ∑' q : whitneySet G, volume (f '' dyadicSquare q.val) := measure_iUnion_le _
    _ ≤ ∑' q : whitneySet G,
          ENNReal.ofReal (256 * Real.pi) *
            ∫⁻ z in dyadicSquareTwo q.val, φ z ∂volume :=
        tsum_le_tsum fun q ↦ volume_image_closedSquare_half_le hacl hloc hdiff
          (dyadicCenter q.val) (dyadicSide_pos q.val.1)
    _ = ENNReal.ofReal (256 * Real.pi) *
          ∑' q : whitneySet G, ∫⁻ z, (dyadicSquareTwo q.val).indicator φ z ∂volume := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun q ↦ (lintegral_indicator (hdyad_meas q.val) φ).symm
    _ = ENNReal.ofReal (256 * Real.pi) *
          ∫⁻ z, ∑' q : whitneySet G, (dyadicSquareTwo q.val).indicator φ z ∂volume := by
        rw [htsum_eq]
    _ ≤ ENNReal.ofReal (256 * Real.pi) * ∫⁻ z, 36 * G.indicator φ z ∂volume :=
        mul_le_mul_of_nonneg_left hmono_int zero_le
    _ = ENNReal.ofReal (256 * Real.pi) * 36 * ∫⁻ z in G, φ z ∂volume := by
        rw [hconst_int, mul_assoc]

/-- Bounded-ball case of Luzin `(N)` for global `ACL²` planar homeomorphisms. -/
private lemma volume_image_inter_closedBall_eq_zero {f : ℂ ≃ₜ ℂ}
    (hacl : IsACLOn Set.univ f)
    (hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Set.univ volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ f z)
    {E : Set ℂ} (hE : volume E = 0) (R : ℕ) :
    volume (f '' (E ∩ Metric.closedBall (0 : ℂ) R)) = 0 := by
  let g : ℂ → ℝ := fun z ↦ ‖fderiv ℝ f z‖ ^ 2
  let φ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (g z)
  have hφ_meas : Measurable φ := ((measurable_fderiv ℝ f).norm.pow_const 2).ennreal_ofReal
  let ER : Set ℂ := E ∩ Metric.closedBall (0 : ℂ) R
  have hER_null : volume ER = 0 := measure_mono_null inter_subset_left hE
  let K : Set ℂ := Metric.closedBall (0 : ℂ) (R + 1)
  have hK_int : IntegrableOn g K volume :=
    hloc.integrableOn_compact_subset (subset_univ _) (isCompact_closedBall _ _)
  have hexU : ∀ n : ℕ, ∃ U : Set ℂ, ER ⊆ U ∧ IsOpen U ∧ volume U < ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    exact ER.exists_isOpen_lt_of_lt _ (hER_null.symm ▸ hpos)
  choose U hER_U hU_open hU_vol using hexU
  let G : ℕ → Set ℂ := fun n ↦ (⋂ i ≤ n, U i) ∩ Metric.ball (0 : ℂ) (R + 1)
  have hG_open : ∀ n, IsOpen (G n) := fun n ↦ by
    have hEq : (⋂ i ≤ n, U i) = ⋂ i ∈ Finset.range (n + 1), U i := by
      ext z; simp
    dsimp only [G]
    rw [hEq]
    exact (isOpen_biInter_finset fun i _ ↦ hU_open i).inter Metric.isOpen_ball
  have hER_G : ∀ n, ER ⊆ G n := fun n z hz ↦ by
    refine ⟨mem_iInter₂.mpr fun i _ ↦ hER_U i hz, ?_⟩
    have hz_ball : dist z 0 ≤ (R : ℝ) := mem_closedBall.mp hz.2
    exact Metric.mem_ball.mpr (by linarith)
  have hG_sub_K : ∀ n, G n ⊆ K := fun n ↦ inter_subset_right.trans Metric.ball_subset_closedBall
  have hInter_null : volume (⋂ n : ℕ, G n) = 0 := by
    refine le_antisymm ?_ zero_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    calc volume (⋂ n : ℕ, G n)
        ≤ volume (G N) := measure_mono (iInter_subset G N)
      _ ≤ volume (U N) := measure_mono fun z hz ↦ mem_iInter₂.mp hz.1 N le_rfl
      _ ≤ ((N : ℝ≥0∞) + 1)⁻¹ := (hU_vol N).le
      _ ≤ (N : ℝ≥0∞)⁻¹ := by
          rcases eq_or_ne N 0 with rfl | hN0
          · simp
          · exact ENNReal.inv_le_inv.mpr (by simp)
      _ ≤ ε := hN.le
  have hbound_n : ∀ n : ℕ,
      volume (f '' ER) ≤ ENNReal.ofReal (256 * Real.pi) * 36 * ∫⁻ z in G n, φ z ∂volume :=
    fun n ↦ volume_image_le_of_isOpen hacl hloc hdiff (hG_open n) (hER_G n)
  have htend : Tendsto (fun n ↦ ∫⁻ z in G n, φ z ∂volume) atTop (𝓝 0) := by
    have heq : (fun n ↦ ∫⁻ z in G n, φ z ∂volume) =
        fun n ↦ ∫⁻ z, (G n).indicator φ z ∂volume := by
      ext n; rw [lintegral_indicator (hG_open n).measurableSet]
    rw [heq, ← lintegral_zero (μ := (volume : Measure ℂ))]
    refine tendsto_lintegral_of_dominated_convergence
      (bound := K.indicator φ)
      (fun n ↦ hφ_meas.indicator (hG_open n).measurableSet)
      (fun n ↦ Eventually.of_forall fun z ↦
        indicator_le_indicator_of_subset (hG_sub_K n) (fun _ ↦ zero_le) z)
      ?_ ?_
    · rw [lintegral_indicator measurableSet_closedBall]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hK_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)) ▸ ENNReal.ofReal_ne_top
    · have hae_not : ∀ᵐ z ∂volume, z ∉ ⋂ n : ℕ, G n := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using hInter_null
      filter_upwards [hae_not] with z hz
      rw [mem_iInter, not_forall] at hz
      obtain ⟨N, hN⟩ := hz
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hnot : z ∉ G n := fun hzn ↦ hN ⟨mem_iInter₂.mpr fun i hi ↦
        mem_iInter₂.mp hzn.1 i (hi.trans hn), hzn.2⟩
      exact indicator_of_notMem hnot _
  have htend_mul : Tendsto (fun n ↦ ENNReal.ofReal (256 * Real.pi) * 36 *
      ∫⁻ z in G n, φ z ∂volume) atTop (𝓝 0) := by
    have hc : ENNReal.ofReal (256 * Real.pi) * 36 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    simpa using ENNReal.Tendsto.const_mul htend (Or.inr hc)
  exact le_antisymm (ge_of_tendsto' htend_mul hbound_n) zero_le

/-- **Luzin `(N)` property for global `ACL²` planar homeomorphisms**: `f : ℂ ≃ₜ ℂ` maps Lebesgue
null sets to Lebesgue null sets. -/
public theorem volume_image_eq_zero_of_isACLOn {f : ℂ ≃ₜ ℂ}
    (hacl : IsACLOn Set.univ f)
    (hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Set.univ volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ f z)
    {E : Set ℂ} (hE : volume E = 0) :
    volume (f '' E) = 0 := by
  have hcov : f '' E ⊆ ⋃ R : ℕ, f '' (E ∩ Metric.closedBall (0 : ℂ) R) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨R, hR⟩ := exists_nat_ge ‖z‖
    exact mem_iUnion.mpr ⟨R, mem_image_of_mem f ⟨hz, by simpa [Metric.mem_closedBall] using hR⟩⟩
  exact measure_mono_null hcov
    (measure_iUnion_null (volume_image_inter_closedBall_eq_zero hacl hloc hdiff hE))

end CourantLebesgueAndLuzinN

/-! ### Step 2: Determinant identity and planar change of variables -/

section ChangeOfVariables

/-- The real Jacobian determinant `(fderiv ℝ u z).det` equals `complexJacobian u z`. -/
private lemma det_fderiv_eq_complexJacobian (u : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ u z).det = complexJacobian u z := by
  let L : ℂ →L[ℝ] ℂ := fderiv ℝ u z
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap =
      !![(L 1).re, (L I).re; (L 1).im, (L I).im] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have hdet : L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
    change L.toLinearMap.det = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two_of]
  rw [show (fderiv ℝ u z).det = L.det from rfl, hdet, complexJacobian_apply,
    planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  change (L 1).re * (L I).im - (L I).re * (L 1).im =
    ‖(2 : ℂ)⁻¹ * (L 1 - I * L I)‖ ^ 2 - ‖(2 : ℂ)⁻¹ * (L 1 + I * L I)‖ ^ 2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, I_re, I_im, inv_re, inv_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
  ring

/-- Planar change-of-variables formula on an open set `U ⊆ ℂ` for a global quasiconformal
homeomorphism `f : ℂ ≃ₜ ℂ`. -/
public theorem setIntegral_image_eq_complexJacobian {K : ℝ} {f : ℂ ≃ₜ ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Set.univ Set.univ)
    {U : Set ℂ} (hU : IsOpen U) (F : ℂ → ℂ) :
    ∫ w in f '' U, F w ∂volume =
      ∫ z in U, (complexJacobian f z : ℂ) * F (f z) ∂volume := by
  have hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ f z := by
    simpa [Measure.restrict_univ] using hf.ae_differentiableAt
  have hJpos : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian f z := by
    simpa [Measure.restrict_univ] using hf.ae_complexJacobian_pos
  let bad : Set ℂ := {z : ℂ | ¬ DifferentiableAt ℝ f z ∨ ¬ 0 < complexJacobian f z}
  have hbad_null : volume bad = 0 := by
    have hae : ∀ᵐ z : ℂ ∂volume, z ∉ bad := by
      filter_upwards [hdiff, hJpos] with z h1 h2
      simp [bad, h1, h2]
    rw [ae_iff] at hae
    simpa using hae
  let N : Set ℂ := toMeasurable volume bad
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume bad
  have hN_null : volume N = 0 := (measure_toMeasurable bad).trans hbad_null
  let s : Set ℂ := U \ N
  have hs_meas : MeasurableSet s := hU.measurableSet.diff hN_meas
  have hs_ae : s =ᵐ[volume] U := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (sdiff_eq_empty.mpr sdiff_subset ▸ subset_rfl) measure_empty, ?_⟩
    refine measure_mono_null (fun z hz ↦ ?_) hN_null
    by_contra hnot
    exact hz.2 ⟨hz.1, hnot⟩
  have hfs_ae : f '' s =ᵐ[volume] f '' U := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (sdiff_eq_empty.mpr (image_mono sdiff_subset) ▸ subset_rfl)
      measure_empty, ?_⟩
    have hdiff_sub : f '' U \ f '' s ⊆ f '' N := by
      rintro w ⟨⟨z, hzU, rfl⟩, hnot⟩
      by_cases hzN : z ∈ N
      · exact mem_image_of_mem f hzN
      · exact (hnot (mem_image_of_mem f ⟨hzU, hzN⟩)).elim
    exact measure_mono_null hdiff_sub
      (volume_image_eq_zero_of_isACLOn hf.isACLOn hf.locallyIntegrableOn hdiff hN_null)
  have hderiv : ∀ z ∈ s, HasFDerivWithinAt f (fderiv ℝ f z) s z := by
    intro z hz
    have hnot : z ∉ bad := fun h ↦ hz.2 (subset_toMeasurable volume bad h)
    simp only [bad, mem_ofPred_eq, not_or, not_not] at hnot
    exact hnot.1.hasFDerivAt.hasFDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs_meas
    hderiv (f.injective.injOn) F
  rw [← setIntegral_congr_set hfs_ae, hchg, setIntegral_congr_set hs_ae.symm]
  refine setIntegral_congr_fun hs_meas fun z hz ↦ ?_
  have hnot : z ∉ bad := fun h ↦ hz.2 (subset_toMeasurable volume bad h)
  simp only [bad, mem_ofPred_eq, not_or, not_not] at hnot
  rw [det_fderiv_eq_complexJacobian, abs_of_pos hnot.2, Complex.real_smul]

end ChangeOfVariables

end Complex
