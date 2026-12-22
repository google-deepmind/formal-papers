/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Basic
public import PaperLib.Analysis.OperatorBV.Symbol

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius

/-!
# One-Dimensional Elliptic $L^1$-Sobolev Base Case and $\bar{\partial}$ Sharpness

This module establishes under standard Lean axioms the one-dimensional elliptic $L^1 \to L^\infty$
Sobolev inequality (`OperatorBV.IsEllipticSymbol.exists_eLpNorm_top_le_of_finrank_eq_one`) together
with sharpness counterexamples refuting the $L^1$ Sobolev estimate when ellipticity (`A = 0`) or
cancellation (`OperatorBV.dbarSymbol` on `ℝ²`) fails.

## Main declarations

* `OperatorBV.IsEllipticSymbol.exists_eLpNorm_top_le_of_finrank_eq_one`
* `OperatorBV.not_exists_eLpNorm_sobolev_le_zero`
* `OperatorBV.not_exists_eLpNorm_sobolev_le_dbarSymbol`

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real Topology

namespace OperatorBV

/-! ### Section 1: Unconditional 1D Base Case via Fundamental Theorem of Calculus -/

section OneDimBaseCase

/-- **One-dimensional elliptic $L^1 \to L^\infty$ Sobolev inequality (under standard Lean axioms).**
When `dim E = 1`, any real-elliptic symbol `A : E →L[ℝ] (V →L[ℝ] W)` satisfies
`‖u‖_{L^∞} ≤ C ‖A(D)u‖_{L^1}` for all smooth compactly supported test fields `u ∈ 𝓓(⊤, V)`. -/
theorem IsEllipticSymbol.exists_eLpNorm_top_le_of_finrank_eq_one
    {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hE : Module.finrank ℝ E = 1) {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓((⊤ : Opens E), V),
      eLpNorm (u : E → V) ∞ volume ≤
        ENNReal.ofReal C * eLpNorm (firstOrderApply A (u : E → V)) 1 volume := by
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let e₀ : E := b i₀
  have he₀_norm : ‖e₀‖ = 1 := b.norm_eq_one i₀
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hspan : Submodule.span ℝ {e₀} = ⊤ :=
    (Submodule.span_singleton_eq_top_iff ℝ e₀).2 (exists_smul_eq_of_finrank_eq_one hE he₀_ne)
  let iso : ℝ ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.toSpanUnitSingleton e₀ he₀_norm).trans
      (LinearIsometryEquiv.ofTop E (Submodule.span ℝ {e₀}) hspan)
  have hiso_apply (t : ℝ) : iso t = t • e₀ := by simp [iso]
  have hinj : LinearMap.ker (A e₀).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.2 ((isEllipticSymbol_iff A).1 hA e₀ he₀_ne)
  let L : W →L[ℝ] V := (A e₀).toLinearMap.leftInverse.toContinuousLinearMap
  have hL_inv (v : V) : L (A e₀ v) = v := LinearMap.leftInverse_apply_of_inj hinj v
  have hfirst (u : E → V) (x : E) :
      firstOrderApply A u x = A e₀ (fderiv ℝ u x e₀) := by
    rw [firstOrderApply_def]
    refine Finset.sum_eq_single i₀ ?_ (by simp)
    intro i _ hi
    exact False.elim (hi (Fin.ext (by omega)))
  refine ⟨‖L‖ + 1, by positivity, fun u ↦ ?_⟩
  have hAu_cont : Continuous (firstOrderApply A (u : E → V)) :=
    (contDiff_firstOrderApply A u.contDiff).continuous
  have hAu_int : Integrable (firstOrderApply A (u : E → V)) volume :=
    hAu_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_firstOrderApply A u.hasCompactSupport)
  have hAu_norm_int : Integrable (fun y : E ↦ ‖firstOrderApply A (u : E → V) y‖) volume :=
    hAu_int.norm
  have hInt_eq : (∫ t : ℝ, ‖firstOrderApply A (u : E → V) (t • e₀)‖) =
      ∫ y : E, ‖firstOrderApply A (u : E → V) y‖ := by
    simpa only [hiso_apply] using
      iso.measurePreserving.integral_comp iso.toHomeomorph.measurableEmbedding
        (fun y : E ↦ ‖firstOrderApply A (u : E → V) y‖)
  have hInt_line : Integrable (fun t : ℝ ↦ ‖firstOrderApply A (u : E → V) (t • e₀)‖) volume := by
    have hcomp : Integrable (fun t : ℝ ↦ ‖firstOrderApply A (u : E → V) (iso t)‖) volume :=
      (iso.measurePreserving.integrable_comp_emb iso.toHomeomorph.measurableEmbedding).2
        hAu_norm_int
    simpa only [hiso_apply] using hcomp
  let g : ℝ → V := fun t ↦ (u : E → V) (t • e₀)
  have hg_cont : ContDiff ℝ ∞ g :=
    u.contDiff.comp (contDiff_id.smul contDiff_const)
  have hg_diff (t : ℝ) : DifferentiableAt ℝ g t := hg_cont.differentiable (by simp) t
  have hg_deriv (t : ℝ) :
      deriv g t = L (firstOrderApply A (u : E → V) (t • e₀)) := by
    have hline : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
      simpa using (hasDerivAt_id t).smul_const e₀
    have hu_fd : HasFDerivAt (u : E → V) (fderiv ℝ (u : E → V) (t • e₀)) (t • e₀) :=
      (u.contDiff.differentiable (by simp) (t • e₀)).hasFDerivAt
    have hcomp := hu_fd.comp_hasDerivAt t hline
    change deriv (⇑u ∘ fun s : ℝ ↦ s • e₀) t = _
    rw [hcomp.deriv, hfirst, hL_inv]
  have hg_supp : HasCompactSupport g := by
    have hcomp : HasCompactSupport (fun t : ℝ ↦ (u : E → V) (iso t)) :=
      u.hasCompactSupport.comp_homeomorph iso.toHomeomorph
    simpa only [g, hiso_apply] using hcomp
  obtain ⟨R₀, hR₀⟩ := hg_supp.isCompact.isBounded.subset_ball 0
  have hbound : ∀ x : E,
      ‖(u : E → V) x‖ ≤ (‖L‖ + 1) * ∫ y : E, ‖firstOrderApply A (u : E → V) y‖ := by
    intro x
    let t₀ : ℝ := iso.symm x
    have hx_eq : x = t₀ • e₀ := by
      simpa only [t₀, hiso_apply] using (iso.apply_symm_apply x).symm
    let R : ℝ := max R₀ (|t₀| + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hR_le : -R ≤ t₀ := by
      have h1 : |t₀| + 1 ≤ R := le_max_right _ _
      linarith [neg_abs_le t₀]
    have hgR : g (-R) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hball := hR₀ hmem
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos hR_pos] at hball
      have h2 : R₀ ≤ R := le_max_left _ _
      linarith
    have hg_cont_der : Continuous (deriv g) := hg_cont.continuous_deriv (by simp)
    have hg_ftc : ∫ t in (-R)..t₀, deriv g t = g t₀ - g (-R) :=
      intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hg_diff t)
        (hg_cont_der.intervalIntegrable (-R) t₀)
    have hu_eq_int : (u : E → V) x = ∫ t in (-R)..t₀, deriv g t := by
      rw [hg_ftc, hgR, sub_zero, show g t₀ = (u : E → V) x by simp [g, ← hx_eq]]
    have hle_norm : ‖(u : E → V) x‖ ≤ ∫ t in (-R)..t₀, ‖deriv g t‖ := by
      rw [hu_eq_int]
      exact intervalIntegral.norm_integral_le_integral_norm hR_le
    have hle_deriv : ∫ t in (-R)..t₀, ‖deriv g t‖ ≤
        ∫ t in (-R)..t₀, (‖L‖ + 1) * ‖firstOrderApply A (u : E → V) (t • e₀)‖ := by
      refine intervalIntegral.integral_mono_on hR_le
        (hg_cont_der.norm.intervalIntegrable (-R) t₀)
        (Continuous.intervalIntegrable (by fun_prop) (-R) t₀) fun t _ ↦ ?_
      rw [hg_deriv t]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hle_full : ∫ t in (-R)..t₀, ‖firstOrderApply A (u : E → V) (t • e₀)‖ ≤
        ∫ t : ℝ, ‖firstOrderApply A (u : E → V) (t • e₀)‖ := by
      rw [intervalIntegral.integral_of_le hR_le]
      exact setIntegral_le_integral hInt_line (.of_forall fun _ ↦ norm_nonneg _)
    calc ‖(u : E → V) x‖
        ≤ ∫ t in (-R)..t₀, (‖L‖ + 1) * ‖firstOrderApply A (u : E → V) (t • e₀)‖ :=
          hle_norm.trans hle_deriv
      _ = (‖L‖ + 1) * ∫ t in (-R)..t₀, ‖firstOrderApply A (u : E → V) (t • e₀)‖ := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ (‖L‖ + 1) * ∫ t : ℝ, ‖firstOrderApply A (u : E → V) (t • e₀)‖ :=
          mul_le_mul_of_nonneg_left hle_full (by positivity)
      _ = (‖L‖ + 1) * ∫ y : E, ‖firstOrderApply A (u : E → V) y‖ := by rw [hInt_eq]
  calc eLpNorm (u : E → V) ∞ volume
      ≤ ENNReal.ofReal ((‖L‖ + 1) * ∫ y : E, ‖firstOrderApply A (u : E → V) y‖) := by
        simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using
          eLpNorm_le_of_ae_bound (p := ∞) u.continuous.aestronglyMeasurable (.of_forall hbound)
    _ = ENNReal.ofReal (‖L‖ + 1) * ENNReal.ofReal (∫ y : E, ‖firstOrderApply A (u : E → V) y‖) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (‖L‖ + 1) * eLpNorm (firstOrderApply A (u : E → V)) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hAu_cont.aestronglyMeasurable]
        congr 1
        simp_rw [← ofReal_norm]
        exact ofReal_integral_eq_lintegral_ofReal hAu_norm_int (.of_forall fun _ ↦ norm_nonneg _)

end OneDimBaseCase

/-! ### Section 3: Unconditional Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness counterexample (under standard Lean axioms): ellipticity cannot be dropped.**
When `1 ≤ Module.finrank ℝ E` and `V` is nontrivial, the zero symbol `0` (which is cancelling yet
not elliptic) admits no Sobolev bound of the form `‖u‖_{L^{d/(d-1)}} ≤ C ‖0(D)u‖_{L^1}` on
`𝓓(⊤, V)`. -/
theorem not_exists_eLpNorm_sobolev_le_zero
    {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hE : 1 ≤ Module.finrank ℝ E) :
    ¬ ∃ C : ℝ, ∀ u : 𝓓((⊤ : Opens E), V),
      eLpNorm (u : E → V)
        ((Module.finrank ℝ E : ℝ≥0∞) / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) volume ≤
        ENNReal.ofReal C *
          eLpNorm (firstOrderApply (0 : E →L[ℝ] (V →L[ℝ] W)) (u : E → V)) 1 volume := by
  rintro ⟨C, hC⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : 𝓓((⊤ : Opens E), V) :=
    TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v₀)
      ⟨χ, χ.contDiff, χ.hasCompactSupport, fun _ _ ↦ Opens.mem_top _⟩
  have hu_apply (x : E) : (u : E → V) x = χ x • v₀ := rfl
  have hu0 : firstOrderApply (0 : E →L[ℝ] (V →L[ℝ] W)) (u : E → V) = 0 := by
    ext x; simp [firstOrderApply_def]
  have hp_ne :
      ((Module.finrank ℝ E : ℝ≥0∞) / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by
    have hd_ne : (Module.finrank ℝ E : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (show Module.finrank ℝ E ≠ 0 by omega)
    rw [div_eq_mul_inv]
    exact mul_ne_zero hd_ne (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  have hzero : eLpNorm (u : E → V)
      ((Module.finrank ℝ E : ℝ≥0∞) / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) volume = 0 := by
    have hle := hC u
    rw [hu0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero] at hle
    exact hle
  have hae : (u : E → V) =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hp_ne).1 hzero
  have hsub : Metric.ball (0 : E) 1 ⊆ {x : E | (u : E → V) x ≠ 0} := fun x hx ↦ by
    have hχ : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    rw [Set.mem_ofPred_eq, hu_apply, hχ, one_smul]
    exact hv₀
  have hpos : 0 < volume (Metric.ball (0 : E) 1) := Metric.measure_ball_pos volume 0 one_pos
  have hle : volume (Metric.ball (0 : E) 1) ≤ 0 :=
    (measure_mono hsub).trans_eq (ae_iff.1 hae)
  exact hpos.not_ge hle

private def dbarConjCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[x 0, -x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }

@[simp] private theorem dbarConjCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    dbarConjCLM x = !₂[x 0, -x 1] := rfl

private theorem norm_dbarConjCLM (x : EuclideanSpace ℝ (Fin 2)) :
    ‖dbarConjCLM x‖ = ‖x‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dbarConjCLM_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]

private def dbarRSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + x 1 ^ 2

private theorem dbarRSq_eq_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    dbarRSq x = ‖x‖ ^ 2 := by
  simp [dbarRSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem dbarRSq_eq_inner (x : EuclideanSpace ℝ (Fin 2)) :
    dbarRSq x = ⟪x, x⟫_ℝ := by
  rw [dbarRSq_eq_norm_sq, real_inner_self_eq_norm_sq]

private theorem contDiff_dbarRSq : ContDiff ℝ ∞ dbarRSq := by
  have h : dbarRSq = fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, x⟫_ℝ := funext dbarRSq_eq_inner
  rw [h]
  exact contDiff_id.inner ℝ contDiff_id

private theorem hasFDerivAt_dbarRSq (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt dbarRSq (2 • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
  have h : dbarRSq = fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ := funext dbarRSq_eq_inner
  rw [h]
  refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
  ext h'
  simp [two_mul, real_inner_comm]

private def dbarBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private def dbarProfile (ε s : ℝ) : ℝ := dbarBump s * (s + ε ^ 2)⁻¹

private theorem dbarProfile_differentiableAt {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
    DifferentiableAt ℝ (dbarProfile ε) s :=
  ((dbarBump.contDiff (n := (1 : ℕ∞))).differentiable (by simp) s).mul
    ((differentiableAt_id.add (differentiableAt_const (ε ^ 2))).inv
      (add_pos_of_nonneg_of_pos hs (sq_pos_of_pos hε)).ne')

private def dbarTestField (ε : ℝ) (hε : 0 < ε) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)) where
  toFun x := dbarProfile ε (dbarRSq x) • dbarConjCLM x
  contDiff' := by
    have hsm : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ dbarProfile ε (dbarRSq x)) := by
      refine (dbarBump.contDiff.comp contDiff_dbarRSq).mul ?_
      exact (contDiff_dbarRSq.add contDiff_const).inv fun x ↦ by
        rw [dbarRSq_eq_norm_sq]; positivity
    exact hsm.smul dbarConjCLM.contDiff
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ ?_
    by_contra hx2
    rw [mem_closedBall_zero_iff, not_le] at hx2
    have hr : dbarBump.rOut ≤ dist (dbarRSq x) 0 := by
      rw [dist_zero_right, Real.norm_of_nonneg (by rw [dbarRSq_eq_norm_sq]; positivity),
        dbarRSq_eq_norm_sq]
      change (2 : ℝ) ≤ ‖x‖ ^ 2
      nlinarith
    exact hx (by simp [dbarProfile, dbarBump.zero_of_le_dist hr])
  tsupport_subset' _ _ := Opens.mem_top _

private theorem firstOrderApply_dbarTestField (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 2)) :
    firstOrderApply dbarSymbol (dbarTestField ε hε : _ → _) x =
      !₂[2 * (dbarProfile ε (dbarRSq x) + dbarRSq x * deriv (dbarProfile ε) (dbarRSq x)), 0] := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [firstOrderApply_eq_sum b, Fin.sum_univ_two]
  have hs0 : 0 ≤ dbarRSq x := by rw [dbarRSq_eq_norm_sq]; positivity
  have hg : HasDerivAt (dbarProfile ε) (deriv (dbarProfile ε) (dbarRSq x)) (dbarRSq x) :=
    (dbarProfile_differentiableAt hε hs0).hasDerivAt
  have hcomp : HasFDerivAt (fun y ↦ dbarProfile ε (dbarRSq y))
      (deriv (dbarProfile ε) (dbarRSq x) •
        (2 • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x)) x :=
    hg.comp_hasFDerivAt x (hasFDerivAt_dbarRSq x)
  have hfd : fderiv ℝ (dbarTestField ε hε : _ → _) x =
      dbarProfile ε (dbarRSq x) • dbarConjCLM +
        (deriv (dbarProfile ε) (dbarRSq x) •
          (2 • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x)).smulRight
          (dbarConjCLM x) :=
    (hcomp.smul dbarConjCLM.hasFDerivAt).fderiv
  have hinner0 : ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = x 0 := by
    simp [PiLp.inner_apply, PiLp.single_apply]
  have hinner1 : ⟪x, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = x 1 := by
    simp [PiLp.inner_apply, PiLp.single_apply]
  have h0_eval : fderiv ℝ (dbarTestField ε hε : _ → _) x (b 0) =
      (2 * deriv (dbarProfile ε) (dbarRSq x) * x 0) • dbarConjCLM x +
        dbarProfile ε (dbarRSq x) • dbarConjCLM (b 0) := by
    rw [hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, b, EuclideanSpace.basisFun_apply, hinner0, smul_eq_mul]
    module
  have h1_eval : fderiv ℝ (dbarTestField ε hε : _ → _) x (b 1) =
      (2 * deriv (dbarProfile ε) (dbarRSq x) * x 1) • dbarConjCLM x +
        dbarProfile ε (dbarRSq x) • dbarConjCLM (b 1) := by
    rw [hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, b, EuclideanSpace.basisFun_apply, hinner1, smul_eq_mul]
    module
  have hadd :
      dbarSymbol (b 0) (fderiv ℝ (dbarTestField ε hε : _ → _) x (b 0)) +
        dbarSymbol (b 1) (fderiv ℝ (dbarTestField ε hε : _ → _) x (b 1)) =
      !₂[(fderiv ℝ (dbarTestField ε hε : _ → _) x (b 0)) 0 -
            (fderiv ℝ (dbarTestField ε hε : _ → _) x (b 1)) 1,
          (fderiv ℝ (dbarTestField ε hε : _ → _) x (b 0)) 1 +
            (fderiv ℝ (dbarTestField ε hε : _ → _) x (b 1)) 0] := by
    ext i
    fin_cases i <;>
      simp [b, EuclideanSpace.basisFun_apply, dbarSymbol_apply, sub_eq_add_neg]
  rw [hadd, h0_eval, h1_eval]
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, dbarConjCLM_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, b, EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_one, mul_zero, add_zero,
      Fin.zero_eta]
    rw [show dbarRSq x = x 0 ^ 2 + x 1 ^ 2 from rfl]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, dbarConjCLM_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, b, EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, mul_one, add_zero,
      Fin.mk_one]
    ring

private theorem lintegral_comp_half_normSq (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), g (‖x‖ ^ 2 / 2) ∂volume =
      ENNReal.ofReal (2 * π) * ∫⁻ t in Set.Ici (0 : ℝ), g t ∂volume := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hsq (x : EuclideanSpace ℝ (Fin 2)) :
      ((e x).1 ^ 2 + (e x).2 ^ 2) / 2 = ‖x‖ ^ 2 / 2 := by
    simp [e, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  calc ∫⁻ x : EuclideanSpace ℝ (Fin 2), g (‖x‖ ^ 2 / 2) ∂volume
      = ∫⁻ x : EuclideanSpace ℝ (Fin 2), g (((e x).1 ^ 2 + (e x).2 ^ 2) / 2) ∂volume := by
        simp_rw [hsq]
    _ = ∫⁻ p : ℝ × ℝ, g ((p.1 ^ 2 + p.2 ^ 2) / 2) ∂volume :=
        he.lintegral_comp_emb e.measurableEmbedding
          (fun p : ℝ × ℝ ↦ g ((p.1 ^ 2 + p.2 ^ 2) / 2))
    _ = ∫⁻ t : ℝ, g t ∂((volume : Measure (ℝ × ℝ)).map fun p ↦ (p.1 ^ 2 + p.2 ^ 2) / 2) :=
        (lintegral_map hg (by fun_prop)).symm
    _ = ENNReal.ofReal (2 * π) * ∫⁻ t in Set.Ici (0 : ℝ), g t ∂volume := by
        rw [TauCeti.map_volume_half_sq_add_sq, lintegral_smul_measure, smul_eq_mul]

private theorem dbarTestField_enorm_le {Mχ : ℝ}
    (hMχ : Mχ ∈ upperBounds (Set.range fun t : ℝ ↦ ‖deriv (dbarBump : ℝ → ℝ) t‖))
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖firstOrderApply dbarSymbol (dbarTestField ε hε : _ → _) x‖ₑ ≤
      (if dbarRSq x < 1 then ENNReal.ofReal (2 * ε ^ 2 / (dbarRSq x + ε ^ 2) ^ 2) else 0) +
        ({x : EuclideanSpace ℝ (Fin 2) | 1 ≤ dbarRSq x ∧ dbarRSq x ≤ 2}).indicator
          (fun _ ↦ ENNReal.ofReal (2 * (1 + 2 * (Mχ + 1)))) x := by
  rw [firstOrderApply_dbarTestField]
  have hnorm_eq :
      ‖(!₂[2 * (dbarProfile ε (dbarRSq x) + dbarRSq x * deriv (dbarProfile ε) (dbarRSq x)), 0] :
        EuclideanSpace ℝ (Fin 2))‖ =
      |2 * (dbarProfile ε (dbarRSq x) + dbarRSq x * deriv (dbarProfile ε) (dbarRSq x))| := by
    refine sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _) |>.1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sq_abs]
  rw [← ofReal_norm, hnorm_eq]
  have hs0 : 0 ≤ dbarRSq x := by rw [dbarRSq_eq_norm_sq]; positivity
  have hsum_pos : 0 < dbarRSq x + ε ^ 2 := add_pos_of_nonneg_of_pos hs0 (sq_pos_of_pos hε)
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (s + ε ^ 2)⁻¹)
      (-1 / (dbarRSq x + ε ^ 2) ^ 2) (dbarRSq x) := by
    have h :=
      ((hasDerivAt_id (dbarRSq x)).fun_add (hasDerivAt_const _ (ε ^ 2))).fun_inv hsum_pos.ne'
    simpa using h
  by_cases hlt1 : dbarRSq x < 1
  · have hmem : dbarRSq x ∈ Metric.ball (0 : ℝ) 1 := by
      simpa [mem_ball_zero_iff, Real.norm_of_nonneg hs0] using hlt1
    have hbump_ev : (dbarBump : ℝ → ℝ) =ᶠ[𝓝 (dbarRSq x)] fun _ ↦ 1 :=
      dbarBump.eventuallyEq_one_of_mem_ball hmem
    have hbump1 : dbarBump (dbarRSq x) = 1 := hbump_ev.eq_of_nhds
    have hprof_ev : dbarProfile ε =ᶠ[𝓝 (dbarRSq x)] fun s ↦ (s + ε ^ 2)⁻¹ :=
      hbump_ev.mono fun s hs ↦ by simp [dbarProfile, hs]
    have hval : 2 * (dbarProfile ε (dbarRSq x) + dbarRSq x * deriv (dbarProfile ε) (dbarRSq x)) =
        2 * ε ^ 2 / (dbarRSq x + ε ^ 2) ^ 2 := by
      rw [hprof_ev.deriv_eq, hd_inv.deriv, dbarProfile, hbump1]
      field_simp; ring
    rw [hval, abs_of_pos (by positivity)]
    simp only [hlt1, ↓reduceIte]
    exact le_add_of_nonneg_right zero_le
  · push Not at hlt1
    by_cases hle2 : dbarRSq x ≤ 2
    · have hmem : x ∈ {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ dbarRSq x ∧ dbarRSq x ≤ 2} :=
        ⟨hlt1, hle2⟩
      have hinv_le : |(dbarRSq x + ε ^ 2)⁻¹| ≤ 1 := by
        rw [abs_of_pos (inv_pos.2 hsum_pos)]
        exact inv_le_one_of_one_le₀ (by nlinarith)
      have hderiv_prof : deriv (dbarProfile ε) (dbarRSq x) =
          deriv dbarBump (dbarRSq x) * (dbarRSq x + ε ^ 2)⁻¹ +
            dbarBump (dbarRSq x) * (-1 / (dbarRSq x + ε ^ 2) ^ 2) := by
        have hd1 : HasDerivAt dbarBump (deriv dbarBump (dbarRSq x)) (dbarRSq x) :=
          ((dbarBump.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt
        exact (hd1.mul hd_inv).deriv
      have hbd_prof : |dbarProfile ε (dbarRSq x)| ≤ 1 := by
        rw [dbarProfile, abs_mul, abs_of_nonneg dbarBump.nonneg]
        exact (mul_le_of_le_one_right dbarBump.nonneg hinv_le).trans dbarBump.le_one
      have hbd_deriv : |deriv (dbarProfile ε) (dbarRSq x)| ≤ Mχ + 1 := by
        rw [hderiv_prof]
        have hdB : |deriv dbarBump (dbarRSq x)| ≤ Mχ := by
          simpa [Real.norm_eq_abs] using hMχ ⟨dbarRSq x, rfl⟩
        have hterm1 : |deriv dbarBump (dbarRSq x) * (dbarRSq x + ε ^ 2)⁻¹| ≤ Mχ := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) hinv_le).trans hdB
        have hterm2 : |dbarBump (dbarRSq x) * (-1 / (dbarRSq x + ε ^ 2) ^ 2)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg dbarBump.nonneg, neg_div, abs_neg, one_div, ← inv_pow,
            abs_pow]
          exact (mul_le_of_le_one_right dbarBump.nonneg
            (pow_le_one₀ (abs_nonneg _) hinv_le)).trans dbarBump.le_one
        exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      have hbd_tot :
          |2 * (dbarProfile ε (dbarRSq x) + dbarRSq x * deriv (dbarProfile ε) (dbarRSq x))| ≤
            2 * (1 + 2 * (Mχ + 1)) := by
        rw [abs_mul, abs_of_pos two_pos]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        refine (abs_add_le _ _).trans (add_le_add hbd_prof ?_)
        rw [abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul hle2 hbd_deriv (abs_nonneg _) (by positivity)
      simp only [Set.indicator_of_mem hmem]
      exact (ENNReal.ofReal_le_ofReal hbd_tot).trans (le_add_of_nonneg_left zero_le)
    · push Not at hle2
      have hnot_tsupp : dbarRSq x ∉ tsupport dbarBump := by
        rw [dbarBump.tsupport_eq, mem_closedBall_zero_iff, Real.norm_of_nonneg hs0]
        exact not_le.mpr hle2
      have hbump_ev : (dbarBump : ℝ → ℝ) =ᶠ[𝓝 (dbarRSq x)] fun _ ↦ 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp
      have hprof_ev : dbarProfile ε =ᶠ[𝓝 (dbarRSq x)] fun _ ↦ 0 :=
        hbump_ev.mono fun s hs ↦ by simp [dbarProfile, hs]
      have hval0 : dbarProfile ε (dbarRSq x) = 0 := hprof_ev.eq_of_nhds
      have hder0 : deriv (dbarProfile ε) (dbarRSq x) = 0 := by
        rw [hprof_ev.deriv_eq, deriv_const]
      simp [hval0, hder0]

private theorem dbarTestField_inner_lintegral_le {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (if dbarRSq x < 1 then ENNReal.ofReal (2 * ε ^ 2 / (dbarRSq x + ε ^ 2) ^ 2) else 0)
        ∂volume ≤ ENNReal.ofReal (2 * π) := by
  let g1 : ℝ → ℝ≥0∞ := fun t ↦
    if t < 1 / 2 then ENNReal.ofReal (2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2) else 0
  have hf1_eq :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if dbarRSq x < 1 then ENNReal.ofReal (2 * ε ^ 2 / (dbarRSq x + ε ^ 2) ^ 2) else 0) =
        fun x ↦ g1 (‖x‖ ^ 2 / 2) := funext fun x ↦ by
    simp only [g1, ← dbarRSq_eq_norm_sq]
    congr 1
    · exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · ring_nf
  have hg1_meas : Measurable g1 :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (by fun_prop) measurable_const
  rw [hf1_eq, lintegral_comp_half_normSq g1 hg1_meas]
  have hset : ∫⁻ t in Set.Ici (0 : ℝ), g1 t ∂volume =
      ∫⁻ t in Set.Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2) ∂volume := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have heq_on : Set.EqOn g1
        ((Set.Ioo (0 : ℝ) (1 / 2)).indicator
          fun t ↦ ENNReal.ofReal (2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2))
        (Set.Ioi 0) := fun t ht ↦ by
      by_cases hlt : t < 1 / 2
      · have hmem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ht, hlt⟩
        simp only [g1, hlt, ↓reduceIte, Set.indicator_of_mem hmem]
      · have hnot : t ∉ Set.Ioo (0 : ℝ) (1 / 2) := fun h ↦ hlt h.2
        simp only [g1, hlt, ↓reduceIte, Set.indicator_of_notMem hnot]
    rw [setLIntegral_congr_fun measurableSet_Ioi heq_on,
      lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 Ioo_subset_Ioi_self]
  have hftc : ∫ t in (0 : ℝ)..(1 / 2), 2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2 ≤ 1 := by
    let F : ℝ → ℝ := fun t ↦ -ε ^ 2 / (2 * t + ε ^ 2)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt F (2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2) t := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      have hpos : 0 < 2 * t + ε ^ 2 := by nlinarith [ht.1, sq_pos_of_pos hε]
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s + ε ^ 2) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).add_const (ε ^ 2)
      have h2 := (hasDerivAt_const t (-ε ^ 2)).div h1 hpos.ne'
      convert h2 using 1
      ring
    have hcont_i :
        ContinuousOn (fun t : ℝ ↦ 2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2) (Set.uIcc 0 (1 / 2)) :=
      fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        have hpos : 0 < 2 * t + ε ^ 2 := by nlinarith [ht.1, sq_pos_of_pos hε]
        have hden : Continuous (fun s : ℝ ↦ (2 * s + ε ^ 2) ^ 2) := by fun_prop
        exact (continuousAt_const.div hden.continuousAt
          (pow_ne_zero 2 hpos.ne')).continuousWithinAt
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_i.intervalIntegrable
    rw [heq]
    dsimp only [F]
    have hpos1 : 0 < 2 * (1 / 2 : ℝ) + ε ^ 2 := by positivity
    have h1 : -ε ^ 2 / (2 * (1 / 2 : ℝ) + ε ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg ε)) hpos1.le
    have h0 : -ε ^ 2 / (2 * 0 + ε ^ 2) = -1 := by
      rw [mul_zero, zero_add, neg_div, div_self (pow_ne_zero 2 hε.ne')]
    linarith
  have hint_on :
      IntegrableOn (fun t : ℝ ↦ 2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2) (Ioo 0 (1 / 2)) :=
    (ContinuousOn.integrableOn_Icc (fun t ht ↦ by
      have hpos : 0 < 2 * t + ε ^ 2 := by nlinarith [ht.1, sq_pos_of_pos hε]
      have hden : Continuous (fun s : ℝ ↦ (2 * s + ε ^ 2) ^ 2) := by fun_prop
      exact (continuousAt_const.div hden.continuousAt
        (pow_ne_zero 2 hpos.ne')).continuousWithinAt)).mono_set Ioo_subset_Icc_self
  have hlint_eq :
      ∫⁻ t in Set.Ioo (0 : ℝ) (1 / 2),
          ENNReal.ofReal (2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2) ∂volume =
        ENNReal.ofReal (∫ t in (0 : ℝ)..(1 / 2), 2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on (.of_forall fun _ ↦ by positivity),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  rw [hset, hlint_eq]
  calc ENNReal.ofReal (2 * π) *
          ENNReal.ofReal (∫ t in (0 : ℝ)..(1 / 2), 2 * ε ^ 2 / (2 * t + ε ^ 2) ^ 2)
      ≤ ENNReal.ofReal (2 * π) * ENNReal.ofReal 1 := by gcongr
    _ = ENNReal.ofReal (2 * π) := by simp

private theorem exists_dbarTestField_eLpNorm_one_le :
    ∃ M : ℝ, 0 < M ∧ ∀ {ε : ℝ} (hε : 0 < ε),
      eLpNorm (firstOrderApply dbarSymbol (dbarTestField ε hε : _ → _)) 1 volume ≤
        ENNReal.ofReal M := by
  have hd_cont : Continuous (deriv (dbarBump : ℝ → ℝ)) :=
    (dbarBump.contDiff (n := (1 : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨Mχ, hMχ⟩ :=
    hd_cont.norm.bddAbove_range_of_hasCompactSupport dbarBump.hasCompactSupport.deriv.norm
  have hMχ_nonneg : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ ⟨0, rfl⟩)
  let Kann : ℝ := 2 * (1 + 2 * (Mχ + 1))
  let M : ℝ := 2 * π + Kann * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) + 1
  refine ⟨M, by positivity, fun {ε} hε ↦ ?_⟩
  have hcont : Continuous (firstOrderApply dbarSymbol (dbarTestField ε hε : _ → _)) :=
    (contDiff_firstOrderApply dbarSymbol (dbarTestField ε hε).contDiff).continuous
  rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable]
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    if dbarRSq x < 1 then ENNReal.ofReal (2 * ε ^ 2 / (dbarRSq x + ε ^ 2) ^ 2) else 0
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    ({x : EuclideanSpace ℝ (Fin 2) | 1 ≤ dbarRSq x ∧ dbarRSq x ≤ 2}).indicator
      (fun _ ↦ ENNReal.ofReal Kann)
  have hf2_int : ∫⁻ x, f2 x ∂volume ≤
      ENNReal.ofReal (Kann * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
    have hsub : {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ dbarRSq x ∧ dbarRSq x ≤ 2} ⊆
        closedBall 0 2 := fun x hx ↦ by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by rw [← dbarRSq_eq_norm_sq]; linarith [hx.2]
      exact le_of_sq_le_sq hsq zero_le_two
    have hm_set :
        MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ dbarRSq x ∧ dbarRSq x ≤ 2} :=
      (isClosed_le continuous_const contDiff_dbarRSq.continuous).measurableSet.inter
        (isClosed_le contDiff_dbarRSq.continuous continuous_const).measurableSet
    rw [lintegral_indicator hm_set, setLIntegral_const]
    refine (mul_le_mul_right (measure_mono hsub) _).trans_eq ?_
    have hvol_ne :
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    rw [← ENNReal.ofReal_toReal hvol_ne, ← ENNReal.ofReal_mul (by positivity)]
    rfl
  have hm1 : Measurable f1 := by
    have hr_meas : Measurable dbarRSq := contDiff_dbarRSq.continuous.measurable
    exact Measurable.ite (measurableSet_lt hr_meas measurable_const)
      (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.div ((hr_meas.add measurable_const).pow_const 2)))
      measurable_const
  calc ∫⁻ x, ‖firstOrderApply dbarSymbol (dbarTestField ε hε : _ → _) x‖ₑ ∂volume
      ≤ ∫⁻ x, (f1 x + f2 x) ∂volume :=
        lintegral_mono (dbarTestField_enorm_le hMχ hε)
    _ = ∫⁻ x, f1 x ∂volume + ∫⁻ x, f2 x ∂volume := lintegral_add_left hm1 _
    _ ≤ ENNReal.ofReal (2 * π) +
          ENNReal.ofReal (Kann * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
        add_le_add (dbarTestField_inner_lintegral_le hε) hf2_int
    _ ≤ ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)

/-- **Sharpness counterexample (under standard Lean axioms): cancellation cannot be dropped.**
On `E = EuclideanSpace ℝ (Fin 2)`, the Cauchy--Riemann symbol `OperatorBV.dbarSymbol` is
real-elliptic (`OperatorBV.isEllipticSymbol_dbarSymbol`) yet not cancelling
(`OperatorBV.not_isCancellingSymbol_dbarSymbol`), and fails the $L^1 \to L^2$ Sobolev inequality on
`𝓓(⊤, ℝ²)`. -/
theorem not_exists_eLpNorm_sobolev_le_dbarSymbol :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ u : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)),
        eLpNorm (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 volume ≤
          ENNReal.ofReal C *
            eLpNorm (firstOrderApply dbarSymbol
              (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) 1 volume := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨M, hM, hAu⟩ := exists_dbarTestField_eLpNorm_one_le
  let K : ℝ := (4 / π) * ((C * M) ^ 2 + 1)
  let ε : ℝ := min (1 / 2) (Real.exp (-K))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_exp : ε ≤ Real.exp (-K) := min_le_right _ _
  let u := dbarTestField ε hε_pos
  have hu_le : eLpNorm (u : _ → _) 2 volume ≤ ENNReal.ofReal (C * M) := by
    calc eLpNorm (u : _ → _) 2 volume
        ≤ ENNReal.ofReal C * eLpNorm (firstOrderApply dbarSymbol (u : _ → _)) 1 volume := hbd u
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal M := mul_le_mul_right (hAu hε_pos) _
      _ = ENNReal.ofReal (C * M) := (ENNReal.ofReal_mul hC.le).symm
  have hu_sq_le : (eLpNorm (u : _ → _) 2 volume) ^ (2 : ℝ) ≤ ENNReal.ofReal ((C * M) ^ 2) := by
    calc (eLpNorm (u : _ → _) 2 volume) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (C * M)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hu_le zero_le_two
      _ = ENNReal.ofReal ((C * M) ^ 2) := by
        rw [ENNReal.rpow_two, ENNReal.ofReal_pow (by positivity)]
  have hu_sq_eq : (eLpNorm (u : _ → _) 2 volume) ^ (2 : ℝ) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖(u : _ → _) x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      u.continuous.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
    norm_num
  let fLow : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    if (ε ^ 2 ≤ dbarRSq x ∧ dbarRSq x < 1) then ENNReal.ofReal (1 / (4 * dbarRSq x)) else 0
  have hpw_low : ∀ x : EuclideanSpace ℝ (Fin 2), fLow x ≤ ‖(u : _ → _) x‖ₑ ^ (2 : ℝ) := by
    intro x
    by_cases hx : ε ^ 2 ≤ dbarRSq x ∧ dbarRSq x < 1
    · have hbump : dbarBump (dbarRSq x) = 1 := dbarBump.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by rw [dbarRSq_eq_norm_sq]; positivity)]
        exact hx.2.le)
      have hnorm_u : ‖(u : _ → _) x‖ ^ 2 = dbarRSq x / (dbarRSq x + ε ^ 2) ^ 2 := by
        have hux : ‖(u : _ → _) x‖ = (dbarRSq x + ε ^ 2)⁻¹ * ‖x‖ := by
          change ‖dbarProfile ε (dbarRSq x) • dbarConjCLM x‖ = _
          rw [norm_smul, norm_dbarConjCLM, dbarProfile, hbump, one_mul,
            Real.norm_of_nonneg (inv_nonneg.2 (by rw [dbarRSq_eq_norm_sq]; positivity))]
        rw [hux, mul_pow, inv_pow, ← dbarRSq_eq_norm_sq]
        ring
      have hlow_real : 1 / (4 * dbarRSq x) ≤ ‖(u : _ → _) x‖ ^ 2 := by
        rw [hnorm_u]
        have hpos_r : 0 < dbarRSq x := lt_of_lt_of_le (sq_pos_of_pos hε_pos) hx.1
        have hsum_le : dbarRSq x + ε ^ 2 ≤ 2 * dbarRSq x := by linarith [hx.1]
        have hsq_le : (dbarRSq x + ε ^ 2) ^ 2 ≤ (2 * dbarRSq x) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_le 2
        calc 1 / (4 * dbarRSq x)
            = dbarRSq x / (2 * dbarRSq x) ^ 2 := by field_simp; ring
          _ ≤ dbarRSq x / (dbarRSq x + ε ^ 2) ^ 2 :=
              div_le_div_of_nonneg_left hpos_r.le (by positivity) hsq_le
      simp only [fLow, hx, and_self, ↓reduceIte]
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hlow_real
    · simp [fLow, hx]
  let g2 : ℝ → ℝ≥0∞ := fun t ↦
    if (ε ^ 2 / 2 ≤ t ∧ t < 1 / 2) then ENNReal.ofReal (1 / (8 * t)) else 0
  have hfLow_eq : fLow = fun x ↦ g2 (‖x‖ ^ 2 / 2) := funext fun x ↦ by
    simp only [fLow, g2, ← dbarRSq_eq_norm_sq]
    congr 1
    · exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · ring_nf
  have hg2_meas : Measurable g2 :=
    Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)) (by fun_prop) measurable_const
  have hlog_ge : K ≤ Real.log (1 / ε) := by
    have hinv : Real.exp K ≤ 1 / ε := by
      rw [one_div, le_inv_comm₀ (Real.exp_pos K) hε_pos, ← Real.exp_neg]
      exact hε_exp
    calc K = Real.log (Real.exp K) := (Real.log_exp K).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos K) hinv
  have hε_lt : ε ^ 2 / 2 < 1 / 2 := by nlinarith
  have hint_log : ∫ t in (ε ^ 2 / 2)..(1 / 2), 1 / (8 * t) = (1 / 4) * Real.log (1 / ε) := by
    have heq_fn : (fun t : ℝ ↦ 1 / (8 * t)) = fun t ↦ (1 / 8 : ℝ) * t⁻¹ := by
      ext t; ring
    rw [heq_fn, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by positivity) (by positivity)]
    have hdiv : (1 / 2 : ℝ) / (ε ^ 2 / 2) = (1 / ε) ^ 2 := by field_simp
    rw [hdiv, Real.log_pow]
    ring
  have hlow_int : ENNReal.ofReal ((π / 2) * Real.log (1 / ε)) ≤ ∫⁻ x, fLow x ∂volume := by
    rw [hfLow_eq, lintegral_comp_half_normSq g2 hg2_meas]
    have hsub_set : Ioo (ε ^ 2 / 2) (1 / 2) ⊆ Ici 0 := fun _ ht ↦
      le_trans (by positivity) ht.1.le
    have heq_on : Set.EqOn g2 (fun t ↦ ENNReal.ofReal (1 / (8 * t))) (Ioo (ε ^ 2 / 2) (1 / 2)) :=
      fun t ht ↦ by
        simp only [g2]
        exact ite_eq_left ⟨ht.1.le, ht.2⟩
    have hint_on : IntegrableOn (fun t : ℝ ↦ 1 / (8 * t)) (Ioo (ε ^ 2 / 2) (1 / 2)) :=
      (ContinuousOn.integrableOn_Icc (fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        exact (ContinuousAt.div continuousAt_const (continuousAt_const.mul continuousAt_id)
          (mul_pos (by norm_num) ht_pos).ne').continuousWithinAt)).mono_set
        Ioo_subset_Icc_self
    have hnn : ∀ᵐ t ∂volume.restrict (Ioo (ε ^ 2 / 2) (1 / 2)), 0 ≤ (1 : ℝ) / (8 * t) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht.1
        positivity
    have hlint_eq :
        ∫⁻ t in Ioo (ε ^ 2 / 2) (1 / 2), ENNReal.ofReal (1 / (8 * t)) ∂volume =
          ENNReal.ofReal ((1 / 4) * Real.log (1 / ε)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε_lt.le, hint_log]
    calc ENNReal.ofReal ((π / 2) * Real.log (1 / ε))
        = ENNReal.ofReal (2 * π) * ENNReal.ofReal ((1 / 4) * Real.log (1 / ε)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal (2 * π) * ∫⁻ t in Ioo (ε ^ 2 / 2) (1 / 2), g2 t ∂volume := by
          rw [setLIntegral_congr_fun measurableSet_Ioo heq_on, hlint_eq]
      _ ≤ ENNReal.ofReal (2 * π) * ∫⁻ t in Ici (0 : ℝ), g2 t ∂volume :=
          mul_le_mul_right (lintegral_mono_set hsub_set) _
  have hreal_ineq : (π / 2) * Real.log (1 / ε) ≤ (C * M) ^ 2 := by
    have hENN : ENNReal.ofReal ((π / 2) * Real.log (1 / ε)) ≤ ENNReal.ofReal ((C * M) ^ 2) :=
      hlow_int.trans ((lintegral_mono hpw_low).trans (hu_sq_eq ▸ hu_sq_le))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hENN
  have hpi_pos : 0 < π := Real.pi_pos
  have hcontra : (C * M) ^ 2 + 1 ≤ (C * M) ^ 2 := by
    calc (C * M) ^ 2 + 1
        ≤ (π / 2) * K := by dsimp [K]; field_simp; linarith
      _ ≤ (π / 2) * Real.log (1 / ε) := mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ ≤ (C * M) ^ 2 := hreal_ineq
  linarith

end SharpnessCounterexamples

end OperatorBV
