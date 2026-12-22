module

public import PaperLib.Dynamics.NonautonomousDichotomy.SectorDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Mild Carathéodory Flows for Globally Lipschitz Perturbations

This module constructs the unique mild Carathéodory flow $U$ associated to an invertible whole-line
linear evolution family $T$ satisfying $\|T(t, s)\| \le K e^{a |t - s|}$ and a globally Lipschitz
$C^0$-Carathéodory nonlinearity $g : \mathbb{R} \to E \to E$, and proves:

- uniqueness for mild Carathéodory solutions via two-sided Grönwall estimates;
- existence, cocycle property, continuity, and uniqueness of the global mild Carathéodory flow;
- agreement of mild flows on regions where two nonlinearities coincide;
- uniform exponential Lipschitz estimate
  $\|U(\tau, t) z_1 - U(\tau, t) z_2\| \le K e^{(a + K L) |\tau - t|} \|z_1 - z_2\|$
  and joint continuity $(t, z) \mapsto U(\tau, t) z$.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff Interval NNReal Pointwise Topology

namespace Dynamics

section FlowExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Two continuous curves on `uIcc s t` solving the mild equation for `(T, g)` from the same
initial condition at `s` agree on `uIcc s t` when `g` is globally `L`-Lipschitz a.e. -/
public theorem flatConj_eqOn_mild_of_lipschitz {T : ℝ → ℝ → E →L[ℝ] E}
    {K a : ℝ} (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {s t : ℝ} {u₁ u₂ : ℝ → E}
    (hu₁_cont : ContinuousOn u₁ (uIcc s t)) (hu₂_cont : ContinuousOn u₂ (uIcc s t))
    (hu₁_int : ∀ τ ∈ uIcc s t, IntervalIntegrable (fun r ↦ T τ r (g r (u₁ r))) volume s τ)
    (hu₂_int : ∀ τ ∈ uIcc s t, IntervalIntegrable (fun r ↦ T τ r (g r (u₂ r))) volume s τ)
    (hu₁_eq : ∀ τ ∈ uIcc s t, u₁ τ = T τ s (u₁ s) + ∫ r in s..τ, T τ r (g r (u₁ r)))
    (hu₂_eq : ∀ τ ∈ uIcc s t, u₂ τ = T τ s (u₂ s) + ∫ r in s..τ, T τ r (g r (u₂ r)))
    (hs_eq : u₁ s = u₂ s) : EqOn u₁ u₂ (uIcc s t) := by
  set c := min s t; set d := max s t
  have hKc : 0 ≤ max K 0 * Real.exp (max a 0 * (d - c)) := by positivity
  have hKL : 0 ≤ max K 0 * Real.exp (max a 0 * (d - c)) * L := by positivity
  have hineq : ∀ τ ∈ Icc c d, ‖u₁ τ - u₂ τ‖ ≤
      0 + |∫ r in s..τ, max K 0 * Real.exp (max a 0 * (d - c)) * L * ‖u₁ r - u₂ r‖| := by
    intro τ hτ
    rw [zero_add, hu₁_eq τ hτ, hu₂_eq τ hτ, hs_eq, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hu₁_int τ hτ) (hu₂_int τ hτ)]
    have hsub : uIcc s τ ⊆ Icc c d := uIcc_subset_uIcc left_mem_uIcc hτ
    have hmaj_int : IntervalIntegrable
        (fun r ↦ max K 0 * Real.exp (max a 0 * (d - c)) * L * ‖u₁ r - u₂ r‖) volume s τ :=
      (((hu₁_cont.sub hu₂_cont).norm.mono hsub).intervalIntegrable).const_mul _
    have hae : ∀ᵐ r ∂volume.restrict (Ι s τ),
        ‖T τ r (g r (u₁ r)) - T τ r (g r (u₂ r))‖ ≤
          max K 0 * Real.exp (max a 0 * (d - c)) * L * ‖u₁ r - u₂ r‖ := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hg_lip] with r hr hmem
      have hr_mem : r ∈ Icc c d := hsub (uIoc_subset_uIcc hmem)
      have hdist : |τ - r| ≤ d - c :=
        abs_sub_le_iff.mpr ⟨by linarith [hτ.2, hr_mem.1], by linarith [hτ.1, hr_mem.2]⟩
      have hexp_le : Real.exp (a * |τ - r|) ≤ Real.exp (max a 0 * (d - c)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : a * |τ - r| ≤ max a 0 * |τ - r| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        have h2 : max a 0 * |τ - r| ≤ max a 0 * (d - c) :=
          mul_le_mul_of_nonneg_left hdist (le_max_right _ _)
        exact h1.trans h2
      have hTr : ‖T τ r‖ ≤ max K 0 * Real.exp (max a 0 * (d - c)) :=
        (hbound τ r).trans (mul_le_mul (le_max_left _ _) hexp_le (Real.exp_pos _).le
          (le_max_right _ _))
      rw [← map_sub]
      calc ‖T τ r (g r (u₁ r) - g r (u₂ r))‖
          ≤ ‖T τ r‖ * ‖g r (u₁ r) - g r (u₂ r)‖ := (T τ r).le_opNorm _
        _ ≤ (max K 0 * Real.exp (max a 0 * (d - c))) * (L * ‖u₁ r - u₂ r‖) :=
            mul_le_mul hTr (hr (u₁ r) (u₂ r)) (norm_nonneg _) hKc
        _ = max K 0 * Real.exp (max a 0 * (d - c)) * L * ‖u₁ r - u₂ r‖ := by ring
    exact intervalIntegral.norm_integral_le_abs_of_norm_le hae hmaj_int
  intro τ hτ
  have hsub : uIcc s τ ⊆ Icc c d := uIcc_subset_uIcc left_mem_uIcc hτ
  have h0 := TauCeti.le_mul_exp_abs_integral_of_le_add_abs_integral_mul
    (u := fun r ↦ ‖u₁ r - u₂ r‖) (β := fun _ ↦ max K 0 * Real.exp (max a 0 * (d - c)) * L)
    (t₀ := s) (t := τ) (α := 0)
    integrableOn_const (Eventually.of_forall fun _ ↦ hKL)
    (((hu₁_cont.sub hu₂_cont).norm.mono hsub).integrableOn_Icc.const_mul _)
    (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ hineq r (hsub hr))
  rw [zero_mul] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

omit [FiniteDimensional ℝ E] in
/-- Sharp exponential Lipschitz estimate for two mild curves of `(T, g)` on `uIcc s t`:
`‖u₁ τ - u₂ τ‖ ≤ K * exp ((a + K * L) * |τ - s|) * ‖u₁ s - u₂ s‖` when `0 ≤ K` and `0 ≤ L`. -/
public theorem flatConj_norm_sub_le_exp_of_mild {T : ℝ → ℝ → E →L[ℝ] E}
    {K a : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {s t : ℝ} {u₁ u₂ : ℝ → E}
    (hu₁_cont : ContinuousOn u₁ (uIcc s t)) (hu₂_cont : ContinuousOn u₂ (uIcc s t))
    (hu₁_int : ∀ τ ∈ uIcc s t, IntervalIntegrable (fun r ↦ T τ r (g r (u₁ r))) volume s τ)
    (hu₂_int : ∀ τ ∈ uIcc s t, IntervalIntegrable (fun r ↦ T τ r (g r (u₂ r))) volume s τ)
    (hu₁_eq : ∀ τ ∈ uIcc s t, u₁ τ = T τ s (u₁ s) + ∫ r in s..τ, T τ r (g r (u₁ r)))
    (hu₂_eq : ∀ τ ∈ uIcc s t, u₂ τ = T τ s (u₂ s) + ∫ r in s..τ, T τ r (g r (u₂ r))) :
    ∀ τ ∈ uIcc s t, ‖u₁ τ - u₂ τ‖ ≤ K * Real.exp ((a + K * L) * |τ - s|) * ‖u₁ s - u₂ s‖ := by
  set c := min s t; set d := max s t
  set φ : ℝ → ℝ := fun τ ↦ Real.exp (-a * |τ - s|) * ‖u₁ τ - u₂ τ‖
  have hφ_cont : ContinuousOn φ (Icc c d) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const).abs)).continuousOn).mul
      (hu₁_cont.sub hu₂_cont).norm
  have hφ_nn : ∀ τ ∈ Icc c d, 0 ≤ φ τ := fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hineq : ∀ τ ∈ Icc c d, φ τ ≤ K * ‖u₁ s - u₂ s‖ + (K * L) * |∫ r in s..τ, φ r| := by
    intro τ hτ
    have hsub : uIcc s τ ⊆ Icc c d := uIcc_subset_uIcc left_mem_uIcc hτ
    have hdiff_eq : u₁ τ - u₂ τ =
        T τ s (u₁ s - u₂ s) + ∫ r in s..τ, (T τ r (g r (u₁ r)) - T τ r (g r (u₂ r))) := by
      rw [hu₁_eq τ hτ, hu₂_eq τ hτ, map_sub,
        intervalIntegral.integral_sub (hu₁_int τ hτ) (hu₂_int τ hτ)]
      abel
    have hmaj_int : IntervalIntegrable (fun r ↦ K * Real.exp (a * |τ - s|) * L * φ r) volume s τ :=
      (((hφ_cont.mono hsub).intervalIntegrable).const_mul _)
    have hae : ∀ᵐ r ∂volume.restrict (Ι s τ),
        ‖T τ r (g r (u₁ r)) - T τ r (g r (u₂ r))‖ ≤
          K * Real.exp (a * |τ - s|) * L * φ r := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hg_lip] with r hr hmem
      have htri : |τ - r| + |r - s| = |τ - s| := by
        rcases le_total s τ with hsτ | hτs
        · rw [uIoc_of_le hsτ] at hmem
          rw [abs_of_nonneg (sub_nonneg.mpr hmem.2), abs_of_nonneg (sub_nonneg.mpr hmem.1.le),
            abs_of_nonneg (sub_nonneg.mpr hsτ)]
          ring
        · rw [uIoc_comm, uIoc_of_le hτs] at hmem
          rw [abs_of_nonpos (sub_nonpos.mpr hmem.1.le), abs_of_nonpos (sub_nonpos.mpr hmem.2),
            abs_of_nonpos (sub_nonpos.mpr hτs)]
          ring
      rw [← map_sub]
      calc ‖T τ r (g r (u₁ r) - g r (u₂ r))‖
          ≤ ‖T τ r‖ * ‖g r (u₁ r) - g r (u₂ r)‖ := (T τ r).le_opNorm _
        _ ≤ (K * Real.exp (a * |τ - r|)) * (L * ‖u₁ r - u₂ r‖) :=
            mul_le_mul (hbound τ r) (hr (u₁ r) (u₂ r)) (norm_nonneg _) (by positivity)
        _ = K * Real.exp (a * |τ - r|) * L *
              (Real.exp (a * |r - s|) * (Real.exp (-a * |r - s|) * ‖u₁ r - u₂ r‖)) := by
            rw [← mul_assoc (Real.exp (a * |r - s|)), ← Real.exp_add,
              show a * |r - s| + -a * |r - s| = 0 by ring, Real.exp_zero, one_mul]
            ring
        _ = K * Real.exp (a * |τ - s|) * L * φ r := by
            have hadd : a * |τ - r| + a * |r - s| = a * |τ - s| := by
              rw [← mul_add, htri]
            calc K * Real.exp (a * |τ - r|) * L * (Real.exp (a * |r - s|) * φ r)
                = K * (Real.exp (a * |τ - r|) * Real.exp (a * |r - s|)) * L * φ r := by ring
              _ = K * Real.exp (a * |τ - s|) * L * φ r := by rw [← Real.exp_add, hadd]
    have hint_bd : ‖∫ r in s..τ, (T τ r (g r (u₁ r)) - T τ r (g r (u₂ r)))‖ ≤
        K * Real.exp (a * |τ - s|) * L * |∫ r in s..τ, φ r| := by
      refine (intervalIntegral.norm_integral_le_abs_of_norm_le hae hmaj_int).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ K * Real.exp (a * |τ - s|) * L)]
    have hnorm_bd : ‖u₁ τ - u₂ τ‖ ≤
        K * Real.exp (a * |τ - s|) * ‖u₁ s - u₂ s‖ +
          K * Real.exp (a * |τ - s|) * L * |∫ r in s..τ, φ r| := by
      rw [hdiff_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ hint_bd)
      exact ((T τ s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound τ s) (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hnorm_bd (Real.exp_pos (-a * |τ - s|)).le
    have hexp_cancel : Real.exp (-a * |τ - s|) * Real.exp (a * |τ - s|) = 1 := by
      rw [← Real.exp_add, show -a * |τ - s| + a * |τ - s| = 0 by ring, Real.exp_zero]
    calc φ τ = Real.exp (-a * |τ - s|) * ‖u₁ τ - u₂ τ‖ := rfl
      _ ≤ Real.exp (-a * |τ - s|) * (K * Real.exp (a * |τ - s|) * ‖u₁ s - u₂ s‖ +
            K * Real.exp (a * |τ - s|) * L * |∫ r in s..τ, φ r|) := hmul
      _ = K * ‖u₁ s - u₂ s‖ + (K * L) * |∫ r in s..τ, φ r| := by
          calc Real.exp (-a * |τ - s|) * (K * Real.exp (a * |τ - s|) * ‖u₁ s - u₂ s‖ +
                K * Real.exp (a * |τ - s|) * L * |∫ r in s..τ, φ r|)
              = K * (Real.exp (-a * |τ - s|) * Real.exp (a * |τ - s|)) * ‖u₁ s - u₂ s‖ +
                K * (Real.exp (-a * |τ - s|) * Real.exp (a * |τ - s|)) * L *
                  |∫ r in s..τ, φ r| := by ring
            _ = K * ‖u₁ s - u₂ s‖ + (K * L) * |∫ r in s..τ, φ r| := by
                simp only [hexp_cancel, mul_one]
  intro τ hτ
  have hsub : uIcc s τ ⊆ uIcc s t := uIcc_subset_uIcc left_mem_uIcc hτ
  have hgr : φ τ ≤ K * ‖u₁ s - u₂ s‖ * Real.exp (K * L * |τ - s|) := by
    have hgr0 := TauCeti.le_mul_exp_abs_integral_of_le_add_abs_integral_mul
      (u := φ) (β := fun _ ↦ K * L) (t₀ := s) (t := τ) (α := K * ‖u₁ s - u₂ s‖)
      integrableOn_const (Eventually.of_forall fun _ ↦ mul_nonneg hK hL)
      ((hφ_cont.mono hsub).integrableOn_Icc.const_mul _)
      (fun r hr ↦ hφ_nn r (hsub hr))
      (fun r hr ↦ by
        rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (mul_nonneg hK hL)]
        exact hineq r (hsub hr))
    simpa [intervalIntegral.integral_const, smul_eq_mul, abs_mul,
      abs_of_nonneg hK, abs_of_nonneg hL, mul_comm, mul_assoc] using hgr0
  have h1 := mul_le_mul_of_nonneg_left hgr (Real.exp_pos (a * |τ - s|)).le
  have hexp_c : Real.exp (a * |τ - s|) * Real.exp (-a * |τ - s|) = 1 := by
    rw [← Real.exp_add, show a * |τ - s| + -a * |τ - s| = 0 by ring, Real.exp_zero]
  have hexp_s : Real.exp (a * |τ - s|) * Real.exp (K * L * |τ - s|) =
      Real.exp ((a + K * L) * |τ - s|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖u₁ τ - u₂ τ‖ = Real.exp (a * |τ - s|) * φ τ := by
        dsimp only [φ]; rw [← mul_assoc, hexp_c, one_mul]
    _ ≤ Real.exp (a * |τ - s|) * (K * ‖u₁ s - u₂ s‖ * Real.exp (K * L * |τ - s|)) := h1
    _ = K * Real.exp ((a + K * L) * |τ - s|) * ‖u₁ s - u₂ s‖ := by
        rw [← hexp_s]; ring

/-- Integrability on `[c, d]` of `r ↦ T t r (g r (u r))` for a continuous curve `u` on `[c, d]`. -/
public lemma flatConj_integrableOn_evol_comp {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T)
    {g : ℝ → E → E} (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_cont : ∀ᵐ r ∂volume, Continuous (g r))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_bd : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    {c d : ℝ} (_hcd : c ≤ d) (t : ℝ) {u : ℝ → E} (hu : ContinuousOn u (Icc c d)) :
    IntegrableOn (fun r ↦ T t r (g r (u r))) (Icc c d) volume := by
  have hTt_cont : Continuous (fun r ↦ T t r) := flatConj_continuous_evol_snd hT t
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Icc c d)) :=
    hu.aestronglyMeasurable measurableSet_Icc
  have hcomp_meas : AEStronglyMeasurable (fun r ↦ g r (u r)) (volume.restrict (Icc c d)) :=
    AEStronglyMeasurable.apply_of_forall_of_continuousAt hu_meas
      (fun y ↦ (hg_meas y).restrict) ((ae_restrict_of_ae hg_cont).mono fun _ ht ↦ ht.continuousAt)
  have hmeas : AEStronglyMeasurable (fun r ↦ T t r (g r (u r))) (volume.restrict (Icc c d)) :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
      hTt_cont.aestronglyMeasurable.restrict hcomp_meas
  obtain ⟨CT, hCT⟩ := isCompact_Icc.exists_bound_of_continuousOn hTt_cont.continuousOn
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.norm
  have hdom : ∀ᵐ r ∂volume.restrict (Icc c d),
      ‖T t r (g r (u r))‖ ≤ max CT 0 * (max M₀ 0 + L * max Cu 0) := by
    filter_upwards [ae_restrict_of_ae hg_bd, ae_restrict_mem measurableSet_Icc] with r hr hmem
    have h1 : ‖T t r‖ ≤ max CT 0 := (hCT r hmem).trans (le_max_left _ _)
    have h2 : ‖u r‖ ≤ max Cu 0 := by
      have := hCu r hmem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    exact ((T t r).le_opNorm _).trans (mul_le_mul h1
      ((hr (u r)).trans (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left h2 hL)))
      (norm_nonneg _) (le_max_right _ _))
  exact (integrableOn_const (by simp : volume (Icc c d) ≠ ⊤)).mono' hmeas hdom

/-- Picard map for the anchored mild equation `v τ = x + ∫ r in s..τ, T s r (g r (T r s (v r)))`
on `[c, d]` (`s ∈ [c, d]`), returning a continuous map on `Icc c d`. -/
private noncomputable def anchoredPicardNext {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {g : ℝ → E → E}
    (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_cont : ∀ᵐ r ∂volume, Continuous (g r))
    {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_bd : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    {c d : ℝ} (hcd : c ≤ d) {s : ℝ} (hs : s ∈ Icc c d) (x : E)
    (v : C(Icc c d, E)) : C(Icc c d, E) where
  toFun τ := x + ∫ r in s..τ, T s r (g r (T r s (IccExtend hcd v r)))
  continuous_toFun := by
    have hTr_cont : Continuous (fun r ↦ T r s) := flatConj_continuous_evol_fst hT s
    have hu_cont : ContinuousOn (fun r ↦ T r s (IccExtend hcd v r)) (Icc c d) :=
      (hTr_cont.clm_apply v.continuous.Icc_extend').continuousOn
    have hI : IntegrableOn (fun r ↦ T s r (g r (T r s (IccExtend hcd v r)))) (uIcc c d) := by
      rw [uIcc_of_le hcd]
      exact flatConj_integrableOn_evol_comp hT hg_meas hg_cont hL hg_bd hcd s hu_cont
    have hprim := intervalIntegral.continuousOn_primitive_interval' hI.intervalIntegrable
      (by rwa [uIcc_of_le hcd])
    rw [uIcc_of_le hcd] at hprim
    exact (continuousOn_const.add hprim).comp_continuous continuous_subtypeVal Subtype.prop

private lemma anchoredPicardNext_apply {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {g : ℝ → E → E}
    (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_cont : ∀ᵐ r ∂volume, Continuous (g r))
    {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_bd : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    {c d : ℝ} (hcd : c ≤ d) {s : ℝ} (hs : s ∈ Icc c d) (x : E)
    (v : C(Icc c d, E)) (τ : Icc c d) :
    anchoredPicardNext hT hg_meas hg_cont hL hg_bd hcd hs x v τ =
      x + ∫ r in s..τ, T s r (g r (T r s (IccExtend hcd v r))) := rfl

private lemma dist_iterate_anchoredPicardNext_le {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_cont : ∀ᵐ r ∂volume, Continuous (g r))
    {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_bd : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {c d : ℝ} (hcd : c ≤ d) {s : ℝ} (hs : s ∈ Icc c d) (x : E)
    (n : ℕ) (v w : C(Icc c d, E)) (τ : Icc c d) :
    dist (((anchoredPicardNext hT hg_meas hg_cont hL hg_bd hcd hs x)^[n]) v τ)
         (((anchoredPicardNext hT hg_meas hg_cont hL hg_bd hcd hs x)^[n]) w τ) ≤
      ((K ^ 2 * Real.exp (2 * a * (d - c)) * L) * |τ.val - s|) ^ n /
        (Nat.factorial n : ℝ) * dist v w := by
  set Λ : ℝ := K ^ 2 * Real.exp (2 * a * (d - c)) * L
  have hΛ_nn : 0 ≤ Λ := by positivity
  induction n generalizing τ with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := v) (g := w) τ
  | succ n ih =>
    set V := ((anchoredPicardNext hT hg_meas hg_cont hL hg_bd hcd hs x)^[n]) v
    set W := ((anchoredPicardNext hT hg_meas hg_cont hL hg_bd hcd hs x)^[n]) w
    have hTr_cont : Continuous (fun r ↦ T r s) := flatConj_continuous_evol_fst hT s
    have hs_u : s ∈ uIcc c d := by rwa [uIcc_of_le hcd]
    have hτ_u : τ.val ∈ uIcc c d := by
      rw [uIcc_of_le hcd]
      exact τ.property
    have hsub : uIcc s τ.val ⊆ Icc c d := by
      simpa only [uIcc_of_le hcd] using uIcc_subset_uIcc hs_u hτ_u
    have hInt : ∀ U : C(Icc c d, E), IntervalIntegrable
        (fun r ↦ T s r (g r (T r s (IccExtend hcd U r)))) volume s τ := fun U ↦
      (flatConj_integrableOn_evol_comp hT hg_meas hg_cont hL hg_bd hcd s
        (hTr_cont.clm_apply U.continuous.Icc_extend').continuousOn).mono_set hsub
        |>.intervalIntegrable
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm,
      anchoredPicardNext_apply, anchoredPicardNext_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hInt V) (hInt W)]
    have hae : ∀ᵐ r ∂volume.restrict (Ι s τ.val),
        ‖T s r (g r (T r s (IccExtend hcd V r))) -
            T s r (g r (T r s (IccExtend hcd W r)))‖ ≤
          Λ * ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w) := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hg_lip] with r hr hmem
      have hr_mem : r ∈ Icc c d := hsub (uIoc_subset_uIcc hmem)
      have hsr : |s - r| ≤ d - c :=
        abs_sub_le_iff.mpr ⟨by linarith [hs.2, hr_mem.1], by linarith [hs.1, hr_mem.2]⟩
      have hrs : |r - s| ≤ d - c := by rwa [abs_sub_comm]
      have hTsr : ‖T s r‖ ≤ K * Real.exp (a * (d - c)) :=
        (hbound s r).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsr ha)) hK)
      have hTrs : ‖T r s‖ ≤ K * Real.exp (a * (d - c)) :=
        (hbound r s).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrs ha)) hK)
      rw [← map_sub]
      calc ‖T s r (g r (T r s (IccExtend hcd V r)) - g r (T r s (IccExtend hcd W r)))‖
          ≤ ‖T s r‖ * ‖g r (T r s (IccExtend hcd V r)) - g r (T r s (IccExtend hcd W r))‖ :=
              (T s r).le_opNorm _
        _ ≤ (K * Real.exp (a * (d - c))) *
              (L * ‖T r s (IccExtend hcd V r) - T r s (IccExtend hcd W r)‖) :=
              mul_le_mul hTsr (hr _ _) (norm_nonneg _) (by positivity)
        _ ≤ (K * Real.exp (a * (d - c))) * (L * (‖T r s‖ *
              ‖IccExtend hcd V r - IccExtend hcd W r‖)) := by
              rw [← map_sub]; gcongr; exact (T r s).le_opNorm _
        _ ≤ (K * Real.exp (a * (d - c))) * (L * ((K * Real.exp (a * (d - c))) *
              ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w))) := by
              gcongr
              rw [IccExtend_of_mem hcd V hr_mem, IccExtend_of_mem hcd W hr_mem, ← dist_eq_norm]
              exact ih ⟨r, hr_mem⟩
        _ = Λ * ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w) := by
              dsimp only [Λ]
              rw [show Real.exp (2 * a * (d - c)) =
                Real.exp (a * (d - c)) * Real.exp (a * (d - c)) by
                  rw [← Real.exp_add]; congr 1; ring]
              ring
    have hmaj_int : IntervalIntegrable
        (fun r ↦ Λ * ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w)) volume s τ.val :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le hae hmaj_int).trans ?_
    rcases le_total s τ.val with hsτ | hτs
    · have hnn : 0 ≤ ∫ r in s..τ.val,
          Λ * ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w) :=
        intervalIntegral.integral_nonneg hsτ fun r _ ↦ by positivity
      rw [abs_of_nonneg hnn]
      have hcongr : ∫ r in s..τ.val,
          Λ * ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w) =
          Λ ^ (n + 1) * dist v w / (Nat.factorial n : ℝ) * ∫ r in s..τ.val, (r - s) ^ n := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hsτ] at hr
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1), mul_pow, pow_succ]
        ring
      rw [hcongr, intervalIntegral.integral_comp_sub_right (fun r ↦ r ^ n), integral_pow,
        sub_self, zero_pow n.succ_ne_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr hsτ),
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      refine le_of_eq ?_
      rw [mul_pow Λ (τ.val - s) (n + 1)]
      field_simp
    · have hsym : ∫ r in s..τ.val,
          Λ * ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w) =
          - ∫ r in τ.val..s, Λ * ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w) :=
        intervalIntegral.integral_symm τ.val s
      have hnn : 0 ≤ ∫ r in τ.val..s,
          Λ * ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w) :=
        intervalIntegral.integral_nonneg hτs fun r _ ↦ by positivity
      rw [hsym, abs_neg, abs_of_nonneg hnn]
      have hcongr : ∫ r in τ.val..s,
          Λ * ((Λ * |r - s|) ^ n / (Nat.factorial n : ℝ) * dist v w) =
          Λ ^ (n + 1) * dist v w / (Nat.factorial n : ℝ) * ∫ r in τ.val..s, (s - r) ^ n := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hτs] at hr
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub, mul_pow, pow_succ]
        ring
      rw [hcongr, intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ n), integral_pow,
        sub_self, zero_pow n.succ_ne_zero, sub_zero, abs_of_nonpos (sub_nonpos.mpr hτs),
        neg_sub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      refine le_of_eq ?_
      rw [mul_pow Λ (s - τ.val) (n + 1)]
      field_simp

private lemma exists_contractingWith_iterate_anchoredPicardNext {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_cont : ∀ᵐ r ∂volume, Continuous (g r))
    {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_bd : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {c d : ℝ} (hcd : c ≤ d) {s : ℝ} (hs : s ∈ Icc c d) (x : E) :
    ∃ (n : ℕ) (C : ℝ≥0), ContractingWith C
      ((anchoredPicardNext hT hg_meas hg_cont hL hg_bd hcd hs x)^[n]) := by
  set Λ : ℝ := K ^ 2 * Real.exp (2 * a * (d - c)) * L
  have hΛ_nn : 0 ≤ Λ := by positivity
  obtain ⟨n, hn⟩ := FloorSemiring.tendsto_pow_div_factorial_atTop (Λ * (d - c))
    |>.eventually (gt_mem_nhds zero_lt_one) |>.exists
  have h0 : 0 ≤ (Λ * (d - c)) ^ n / (Nat.factorial n : ℝ) := by
    have : 0 ≤ d - c := sub_nonneg.2 hcd
    positivity
  refine ⟨n, ((Λ * (d - c)) ^ n / (Nat.factorial n : ℝ)).toNNReal, Real.toNNReal_lt_one.2 hn,
    LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [Real.coe_toNNReal _ h0, ContinuousMap.dist_le (by positivity)]
  intro τ
  refine (dist_iterate_anchoredPicardNext_le hT hK ha hbound hg_meas hg_cont hL hg_bd hg_lip
    hcd hs x n v w τ).trans ?_
  have hdist : |τ.val - s| ≤ d - c :=
    abs_sub_le_iff.mpr ⟨by linarith [τ.property.2, hs.1], by linarith [τ.property.1, hs.2]⟩
  gcongr

/-- Existence of a continuous solution on `[c, d]` to the mild equation
`u τ = T τ s x + ∫ r in s..τ, T τ r (g r (u r))` for any `s ∈ [c, d]`. -/
public theorem flatConj_exists_mild_on_Icc {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_cont : ∀ᵐ r ∂volume, Continuous (g r))
    {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_bd : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {c d : ℝ} (hcd : c ≤ d) {s : ℝ} (hs : s ∈ Icc c d) (x : E) :
    ∃ u : ℝ → E, ContinuousOn u (Icc c d) ∧
      (∀ τ ∈ Icc c d, IntervalIntegrable (fun r ↦ T τ r (g r (u r))) volume s τ) ∧
      (∀ τ ∈ Icc c d, u τ = T τ s x + ∫ r in s..τ, T τ r (g r (u r))) := by
  obtain ⟨n, C, hC⟩ := exists_contractingWith_iterate_anchoredPicardNext hT hK ha hbound
    hg_meas hg_cont hL hg_bd hg_lip hcd hs x
  obtain ⟨v, hv⟩ : ∃ v, IsFixedPt
      (anchoredPicardNext hT hg_meas hg_cont hL hg_bd hcd hs x) v :=
    ⟨_, hC.isFixedPt_fixedPoint_iterate⟩
  let u : ℝ → E := fun τ ↦ T τ s (IccExtend hcd v τ)
  have hTs_cont : Continuous (fun τ ↦ T τ s) := flatConj_continuous_evol_fst hT s
  have hu_cont : ContinuousOn u (Icc c d) :=
    (hTs_cont.clm_apply v.continuous.Icc_extend').continuousOn
  have hu_int_s : IntegrableOn (fun r ↦ T s r (g r (u r))) (Icc c d) volume :=
    flatConj_integrableOn_evol_comp hT hg_meas hg_cont hL hg_bd hcd s hu_cont
  refine ⟨u, hu_cont, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · exact (flatConj_integrableOn_evol_comp hT hg_meas hg_cont hL hg_bd hcd τ hu_cont).mono_set
      (by
        rw [← uIcc_of_le hcd]
        exact uIcc_subset_uIcc (by rwa [uIcc_of_le hcd]) (by rwa [uIcc_of_le hcd]))
      |>.intervalIntegrable
  · have hv_eq : v ⟨τ, hτ⟩ = x + ∫ r in s..τ, T s r (g r (u r)) := by
      conv_lhs => rw [← hv]
      rfl
    have hint_s : IntervalIntegrable (fun r ↦ T s r (g r (u r))) volume s τ :=
      (hu_int_s.mono_set (by
        rw [← uIcc_of_le hcd]
        exact uIcc_subset_uIcc
          (by rwa [uIcc_of_le hcd]) (by rwa [uIcc_of_le hcd]))).intervalIntegrable
    have hcomm : T τ s (∫ r in s..τ, T s r (g r (u r))) =
        ∫ r in s..τ, T τ s (T s r (g r (u r))) :=
      ((T τ s).intervalIntegral_comp_comm hint_s).symm
    have hing : (∫ r in s..τ, T τ s (T s r (g r (u r)))) =
        ∫ r in s..τ, T τ r (g r (u r)) :=
      intervalIntegral.integral_congr fun r _ ↦ hT.comp_apply τ s r (g r (u r))
    dsimp only [u]
    rw [IccExtend_of_mem hcd v hτ, hv_eq, map_add, hcomm, hing]

/-- Global mild Carathéodory flow associated to `(T, g)` for a globally Lipschitz $C^0$-Carathéodory
nonlinearity `g`. -/
@[expose] public noncomputable def flatConjMildFlow {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_cont : ∀ᵐ r ∂volume, Continuous (g r))
    {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_bd : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    (t s : ℝ) (x : E) : E :=
  Classical.choose (flatConj_exists_mild_on_Icc hT hK ha hbound hg_meas hg_cont hL hg_bd hg_lip
    (min_le_max : min s t ≤ max s t) left_mem_uIcc x) t

/-- Characterization of `flatConjMildFlow` on any interval `[c, d]` containing `s`: any local
solution on `[c, d]` agrees with `flatConjMildFlow` there. -/
public theorem flatConjMildFlow_eq_of_mild_on_Icc {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_cont : ∀ᵐ r ∂volume, Continuous (g r))
    {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_bd : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {c d s : ℝ} (hcd : c ≤ d) (hs : s ∈ Icc c d) (x : E) {u : ℝ → E}
    (hu_cont : ContinuousOn u (Icc c d))
    (hu_int : ∀ τ ∈ Icc c d, IntervalIntegrable (fun r ↦ T τ r (g r (u r))) volume s τ)
    (hu_eq : ∀ τ ∈ Icc c d, u τ = T τ s x + ∫ r in s..τ, T τ r (g r (u r))) :
    ∀ t ∈ Icc c d,
      flatConjMildFlow hT hK ha hbound hg_meas hg_cont hL hg_bd hg_lip t s x = u t := by
  intro t ht
  set w := Classical.choose (flatConj_exists_mild_on_Icc hT hK ha hbound hg_meas hg_cont
    hL hg_bd hg_lip (min_le_max : min s t ≤ max s t) left_mem_uIcc x)
  have hw := Classical.choose_spec (flatConj_exists_mild_on_Icc hT hK ha hbound hg_meas hg_cont
    hL hg_bd hg_lip (min_le_max : min s t ≤ max s t) left_mem_uIcc x)
  have hsub : uIcc s t ⊆ Icc c d := by
    rw [← uIcc_of_le hcd]
    exact uIcc_subset_uIcc (by rwa [uIcc_of_le hcd]) (by rwa [uIcc_of_le hcd])
  have hw_s : w s = x := by
    have := hw.2.2 s ⟨min_le_left s t, le_max_left s t⟩
    simpa [hT.diag s] using this
  have hu_s : u s = x := by
    have := hu_eq s hs
    simpa [hT.diag s] using this
  have hw_eq : ∀ τ ∈ uIcc s t, w τ = T τ s (w s) + ∫ r in s..τ, T τ r (g r (w r)) := by
    intro τ hτ
    have := hw.2.2 τ hτ
    rwa [hw_s]
  have hu_eq' : ∀ τ ∈ uIcc s t, u τ = T τ s (u s) + ∫ r in s..τ, T τ r (g r (u r)) := by
    intro τ hτ
    have := hu_eq τ (hsub hτ)
    rwa [hu_s]
  exact flatConj_eqOn_mild_of_lipschitz hbound hL hg_lip hw.1 (hu_cont.mono hsub)
    hw.2.1 (fun τ hτ ↦ hu_int τ (hsub hτ)) hw_eq hu_eq'
    (hw_s.trans hu_s.symm) right_mem_uIcc

/-- `flatConjMildFlow` is a global mild Carathéodory flow solving
`IsMildCaratheodoryFlow T g U`. -/
public theorem flatConj_isMildCaratheodoryFlow {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} (hg_meas : ∀ y : E, AEStronglyMeasurable (fun r ↦ g r y) volume)
    (hg_cont : ∀ᵐ r ∂volume, Continuous (g r))
    {M₀ L : ℝ} (hL : 0 ≤ L)
    (hg_bd : ∀ᵐ r ∂volume, ∀ y : E, ‖g r y‖ ≤ M₀ + L * ‖y‖)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖) :
    IsMildCaratheodoryFlow T g
      (flatConjMildFlow hT hK ha hbound hg_meas hg_cont hL hg_bd hg_lip) := by
  set U := flatConjMildFlow hT hK ha hbound hg_meas hg_cont hL hg_bd hg_lip
  have hdiag : ∀ t : ℝ, ∀ x : E, U t t x = x := fun t x ↦ by
    have hconst : ContinuousOn (fun _ : ℝ ↦ x) (Icc t t) := continuousOn_const
    refine (flatConjMildFlow_eq_of_mild_on_Icc hT hK ha hbound hg_meas hg_cont hL hg_bd hg_lip
      le_rfl (left_mem_Icc.mpr le_rfl) x hconst ?_ ?_ t (left_mem_Icc.mpr le_rfl))
    · intro τ hτ; rw [Icc_self, mem_singleton_iff] at hτ; subst hτ; simp [IntervalIntegrable.refl]
    · intro τ hτ; rw [Icc_self, mem_singleton_iff] at hτ; subst hτ; simp [hT.diag]
  have hloc : ∀ c d s : ℝ, c ≤ d → s ∈ Icc c d → ∀ x : E,
      ∃ u : ℝ → E, ContinuousOn u (Icc c d) ∧
        (∀ τ ∈ Icc c d, U τ s x = u τ) ∧
        (∀ τ ∈ Icc c d, IntervalIntegrable (fun r ↦ T τ r (g r (U r s x))) volume s τ) ∧
        (∀ τ ∈ Icc c d, U τ s x = T τ s x + ∫ r in s..τ, T τ r (g r (U r s x))) := by
    intro c d s hcd hs x
    obtain ⟨u, hu_cont, hu_int, hu_eq⟩ := flatConj_exists_mild_on_Icc hT hK ha hbound
      hg_meas hg_cont hL hg_bd hg_lip hcd hs x
    have hU_eq : ∀ τ ∈ Icc c d, U τ s x = u τ :=
      flatConjMildFlow_eq_of_mild_on_Icc hT hK ha hbound hg_meas hg_cont hL hg_bd hg_lip
        hcd hs x hu_cont hu_int hu_eq
    refine ⟨u, hu_cont, hU_eq, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · refine (hu_int τ hτ).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with r hr
      have hr_mem : r ∈ Icc c d := by
        rw [← uIcc_of_le hcd]
        exact uIcc_subset_uIcc (by rwa [uIcc_of_le hcd]) (by rwa [uIcc_of_le hcd])
          (uIoc_subset_uIcc hr)
      rw [hU_eq r hr_mem]
    · rw [hU_eq τ hτ, hu_eq τ hτ]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr_mem : r ∈ Icc c d := by
        rw [← uIcc_of_le hcd]
        exact uIcc_subset_uIcc (by rwa [uIcc_of_le hcd]) (by rwa [uIcc_of_le hcd]) hr
      rw [hU_eq r hr_mem]
  have hcont : ∀ s : ℝ, ∀ x : E, Continuous (fun t ↦ U t s x) := fun s x ↦ by
    rw [continuous_iff_continuousAt]
    intro t₀
    set c := min s t₀ - 1; set d := max s t₀ + 1
    have hcd : c ≤ d := by linarith [min_le_max (a := s) (b := t₀)]
    have hs : s ∈ Icc c d := ⟨by linarith [min_le_left s t₀], by linarith [le_max_left s t₀]⟩
    have ht₀ : t₀ ∈ Ioo c d := ⟨by linarith [min_le_right s t₀], by linarith [le_max_right s t₀]⟩
    obtain ⟨u, hu_cont, hU_eq, -, -⟩ := hloc c d s hcd hs x
    exact (hu_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)).congr
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun τ hτ ↦
        (hU_eq τ (Ioo_subset_Icc_self hτ)).symm)
  have hcocycle : ∀ t s r : ℝ, ∀ x : E, U t s (U s r x) = U t r x := fun t s r x ↦ by
    set c := min (min t s) r; set d := max (max t s) r
    have hcd : c ≤ d := (min_le_right _ _).trans (le_max_right _ _)
    have hr : r ∈ Icc c d := ⟨min_le_right _ _, le_max_right _ _⟩
    have hs : s ∈ Icc c d := ⟨(min_le_left _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩
    have ht : t ∈ Icc c d := ⟨(min_le_left _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_left _ _)⟩
    have hu_int : ∀ τ ∈ Icc c d,
        IntervalIntegrable (fun q ↦ T τ q (g q (U q r x))) volume s τ := fun τ hτ ↦
      (flatConj_integrableOn_evol_comp hT hg_meas hg_cont hL hg_bd hcd τ
        ((hcont r x).continuousOn)).mono_set
        (by
          rw [← uIcc_of_le hcd]
          exact uIcc_subset_uIcc (by rwa [uIcc_of_le hcd]) (by rwa [uIcc_of_le hcd]))
        |>.intervalIntegrable
    have hu_eq : ∀ τ ∈ Icc c d,
        U τ r x = T τ s (U s r x) + ∫ q in s..τ, T τ q (g q (U q r x)) := fun τ hτ ↦ by
      have h_all : ∀ τ' ∈ Icc c d,
          IntervalIntegrable (fun q ↦ T τ' q (g q (U q r x))) volume r τ' ∧
          U τ' r x = T τ' r x + ∫ q in r..τ', T τ' q (g q (U q r x)) := fun τ' hτ' ↦ by
        obtain ⟨-, -, -, hU_int, hU_eq'⟩ := hloc c d r hcd hr x
        exact ⟨hU_int τ' hτ', hU_eq' τ' hτ'⟩
      have h_int_rs : IntervalIntegrable (fun q ↦ T τ q (g q (U q r x))) volume r s :=
        (flatConj_integrableOn_evol_comp hT hg_meas hg_cont hL hg_bd hcd τ
          ((hcont r x).continuousOn)).mono_set
          (by
            rw [← uIcc_of_le hcd]
            exact uIcc_subset_uIcc (by rwa [uIcc_of_le hcd]) (by rwa [uIcc_of_le hcd]))
          |>.intervalIntegrable
      have h_split := intervalIntegral.integral_add_adjacent_intervals h_int_rs (hu_int τ hτ)
      have hTs : T τ s (U s r x) =
          T τ r x + ∫ q in r..s, T τ q (g q (U q r x)) := by
        rw [(h_all s hs).2, map_add, hT.comp_apply τ s r x,
          ← (T τ s).intervalIntegral_comp_comm (h_all s hs).1]
        congr 1
        exact intervalIntegral.integral_congr fun q _ ↦ hT.comp_apply τ s q _
      rw [(h_all τ hτ).2, ← h_split, hTs]
      abel
    exact flatConjMildFlow_eq_of_mild_on_Icc hT hK ha hbound hg_meas hg_cont hL hg_bd hg_lip
      hcd hs (U s r x) (hcont r x).continuousOn hu_int hu_eq t ht
  refine ⟨⟨hdiag, hcocycle, hcont⟩, fun t s x ↦ ?_⟩
  set c := min s t; set d := max s t
  obtain ⟨-, -, -, hint, heq⟩ := hloc c d s min_le_max left_mem_uIcc x
  exact ⟨hint t right_mem_uIcc, heq t right_mem_uIcc⟩

omit [FiniteDimensional ℝ E] in
/-- Any two mild Carathéodory flows of `(T, g)` coincide when `g` is globally `L`-Lipschitz a.e. -/
public theorem flatConj_eq_of_isMildCaratheodoryFlow {T : ℝ → ℝ → E →L[ℝ] E}
    {K a : ℝ} (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {U₁ U₂ : ℝ → ℝ → E → E} (hU₁ : IsMildCaratheodoryFlow T g U₁)
    (hU₂ : IsMildCaratheodoryFlow T g U₂) : U₁ = U₂ := by
  ext t s x
  refine flatConj_eqOn_mild_of_lipschitz hbound hL hg_lip
    (hU₁.isNonlinearWholeLineEvol.continuous s x).continuousOn
    (hU₂.isNonlinearWholeLineEvol.continuous s x).continuousOn
    (fun τ _ ↦ hU₁.intervalIntegrable τ s x)
    (fun τ _ ↦ hU₂.intervalIntegrable τ s x)
    (fun τ _ ↦ by
      rw [hU₁.isNonlinearWholeLineEvol.diag s x]
      exact hU₁.eq_add_intervalIntegral τ s x)
    (fun τ _ ↦ by
      rw [hU₂.isNonlinearWholeLineEvol.diag s x]
      exact hU₂.eq_add_intervalIntegral τ s x)
    (by rw [hU₁.isNonlinearWholeLineEvol.diag, hU₂.isNonlinearWholeLineEvol.diag])
    right_mem_uIcc

omit [FiniteDimensional ℝ E] in
/-- Agreement of two mild Carathéodory flows along a trajectory staying in the coincidence region
`g₁ = g₂`: if `g₁ r y = g₂ r y` on `ball 0 R` for a.e. `r` and `U₂ τ s x ∈ ball 0 R` on `uIcc s t`,
then `U₁ t s x = U₂ t s x` whenever `g₁` is globally `L`-Lipschitz a.e. -/
public theorem flatConj_eq_of_isMildCaratheodoryFlow_on_ball {T : ℝ → ℝ → E →L[ℝ] E}
    {K a : ℝ} (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g₁ g₂ : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hg₁_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g₁ r x - g₁ r y‖ ≤ L * ‖x - y‖)
    {R : ℝ} (hg_eq : ∀ᵐ r ∂volume, ∀ y ∈ Metric.ball (0 : E) R, g₁ r y = g₂ r y)
    {U₁ U₂ : ℝ → ℝ → E → E} (hU₁ : IsMildCaratheodoryFlow T g₁ U₁)
    (hU₂ : IsMildCaratheodoryFlow T g₂ U₂) {t s : ℝ} {x : E}
    (htube : ∀ τ ∈ uIcc s t, U₂ τ s x ∈ Metric.ball (0 : E) R) :
    U₁ t s x = U₂ t s x := by
  refine flatConj_eqOn_mild_of_lipschitz hbound hL hg₁_lip
    (hU₁.isNonlinearWholeLineEvol.continuous s x).continuousOn
    (hU₂.isNonlinearWholeLineEvol.continuous s x).continuousOn
    (fun τ _ ↦ hU₁.intervalIntegrable τ s x)
    (fun τ hτ ↦ by
      refine (hU₂.intervalIntegrable τ s x).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hg_eq] with r hr hmem
      have hr_sub : r ∈ uIcc s t := uIcc_subset_uIcc left_mem_uIcc hτ (uIoc_subset_uIcc hmem)
      rw [hr (U₂ r s x) (htube r hr_sub)])
    (fun τ _ ↦ by
      rw [hU₁.isNonlinearWholeLineEvol.diag s x]
      exact hU₁.eq_add_intervalIntegral τ s x)
    (fun τ hτ ↦ by
      rw [hU₂.isNonlinearWholeLineEvol.diag s x, hU₂.eq_add_intervalIntegral τ s x]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hg_eq] with r hr hmem
      have hr_sub : r ∈ uIcc s t := uIcc_subset_uIcc left_mem_uIcc hτ (uIoc_subset_uIcc hmem)
      rw [hr (U₂ r s x) (htube r hr_sub)])
    (by rw [hU₁.isNonlinearWholeLineEvol.diag, hU₂.isNonlinearWholeLineEvol.diag])
    right_mem_uIcc

omit [FiniteDimensional ℝ E] in
/-- Origin preservation for a mild Carathéodory flow `U` of `(T, g)` when `g r 0 = 0` a.e. -/
public theorem flatConjMildFlow_zero {T : ℝ → ℝ → E →L[ℝ] E}
    {K a : ℝ} (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L) (hg0 : ∀ᵐ r ∂volume, g r 0 = 0)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T g U) (t s : ℝ) : U t s 0 = 0 := by
  refine flatConj_eqOn_mild_of_lipschitz hbound hL hg_lip
    (hU.isNonlinearWholeLineEvol.continuous s 0).continuousOn continuousOn_const
    (fun τ _ ↦ hU.intervalIntegrable τ s 0)
    (fun τ _ ↦ (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (0 : E)) volume s τ).congr_ae
      (by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hg0] with r hr _
        rw [hr, map_zero]))
    (fun τ _ ↦ by rw [hU.isNonlinearWholeLineEvol.diag s 0]; exact hU.eq_add_intervalIntegral τ s 0)
    (fun τ _ ↦ by
      have h0 : (∫ r in s..τ, T τ r (g r 0)) = 0 := by
        calc (∫ r in s..τ, T τ r (g r 0))
            = ∫ _ in s..τ, (0 : E) := intervalIntegral.integral_congr_ae
                (hg0.mono fun r hr _ ↦ by rw [hr, map_zero])
          _ = 0 := intervalIntegral.integral_zero
      simp [h0])
    (hU.isNonlinearWholeLineEvol.diag s 0) right_mem_uIcc

omit [FiniteDimensional ℝ E] in
/-- Global exponential Lipschitz bound for a mild Carathéodory flow `U` of `(T, g)`:
`‖U τ t z₁ - U τ t z₂‖ ≤ K * exp ((a + K * L) * |τ - t|) * ‖z₁ - z₂‖`. -/
public theorem flatConjMildFlow_lipschitz {T : ℝ → ℝ → E →L[ℝ] E}
    {K a : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T g U) (τ t : ℝ) (z₁ z₂ : E) :
    ‖U τ t z₁ - U τ t z₂‖ ≤ K * Real.exp ((a + K * L) * |τ - t|) * ‖z₁ - z₂‖ := by
  have h := flatConj_norm_sub_le_exp_of_mild hK hbound hL hg_lip
    (hU.isNonlinearWholeLineEvol.continuous t z₁).continuousOn
    (hU.isNonlinearWholeLineEvol.continuous t z₂).continuousOn
    (fun σ _ ↦ hU.intervalIntegrable σ t z₁)
    (fun σ _ ↦ hU.intervalIntegrable σ t z₂)
    (fun σ _ ↦ by
      rw [hU.isNonlinearWholeLineEvol.diag t z₁]
      exact hU.eq_add_intervalIntegral σ t z₁)
    (fun σ _ ↦ by
      rw [hU.isNonlinearWholeLineEvol.diag t z₂]
      exact hU.eq_add_intervalIntegral σ t z₂)
    τ right_mem_uIcc
  rwa [hU.isNonlinearWholeLineEvol.diag, hU.isNonlinearWholeLineEvol.diag] at h

omit [FiniteDimensional ℝ E] in
/-- Joint continuity of `(t, z) ↦ U τ t z` for a fixed `τ : ℝ`. -/
public theorem flatConjMildFlow_continuous_uncurry_snd {T : ℝ → ℝ → E →L[ℝ] E}
    {K a : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {g : ℝ → E → E} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ r ∂volume, ∀ x y : E, ‖g r x - g r y‖ ≤ L * ‖x - y‖)
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T g U) (τ : ℝ) :
    Continuous (fun p : ℝ × E ↦ U τ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont_t : ContinuousAt (fun t ↦ U t t₀ z₀) t₀ :=
    (hU.isNonlinearWholeLineEvol.continuous t₀ z₀).continuousAt
  set C₀ : ℝ := max K 1 * Real.exp (|a + K * L| * (|τ - t₀| + 1))
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_t (ε / (2 * C₀)) (by positivity)
  refine ⟨min (min 1 (ε / (2 * C₀))) δ₁, by positivity, ?_⟩
  rintro ⟨t, z⟩ htz
  rw [Prod.dist_eq, max_lt_iff] at htz
  have ht1 : |t - t₀| < 1 := htz.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htδ : dist t t₀ < δ₁ := htz.1.trans_le (min_le_right _ _)
  have hz_dist : ‖z - z₀‖ < ε / (2 * C₀) := by
    simpa [dist_eq_norm] using htz.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htri : |τ - t| ≤ |τ - t₀| + 1 := by
    calc |τ - t| ≤ |τ - t₀| + |t₀ - t| := abs_sub_le _ _ _
      _ = |τ - t₀| + |t - t₀| := by rw [abs_sub_comm t₀ t]
      _ ≤ |τ - t₀| + 1 := by linarith
  have hC_le : K * Real.exp ((a + K * L) * |τ - t|) ≤ C₀ := by
    refine mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le (by positivity)
    refine Real.exp_le_exp.mpr ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left htri (abs_nonneg _))
  have heq : U τ t₀ z₀ = U τ t (U t t₀ z₀) :=
    (hU.isNonlinearWholeLineEvol.comp_apply τ t t₀ z₀).symm
  rw [dist_eq_norm, heq]
  have hlip := flatConjMildFlow_lipschitz hK hbound hL hg_lip hU τ t z (U t t₀ z₀)
  have hUt : ‖U t t₀ z₀ - z₀‖ < ε / (2 * C₀) := by
    simpa [dist_eq_norm, hU.isNonlinearWholeLineEvol.diag t₀ z₀] using hδ₁ htδ
  have hnorm_sub : ‖z - U t t₀ z₀‖ < ε / C₀ := by
    calc ‖z - U t t₀ z₀‖ ≤ ‖z - z₀‖ + ‖z₀ - U t t₀ z₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖z - z₀‖ + ‖U t t₀ z₀ - z₀‖ := by rw [norm_sub_rev z₀]
      _ < ε / (2 * C₀) + ε / (2 * C₀) := add_lt_add hz_dist hUt
      _ = ε / C₀ := by ring
  calc ‖U τ t z - U τ t (U t t₀ z₀)‖
      ≤ K * Real.exp ((a + K * L) * |τ - t|) * ‖z - U t t₀ z₀‖ := hlip
    _ ≤ C₀ * ‖z - U t t₀ z₀‖ := mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
    _ < C₀ * (ε / C₀) := mul_lt_mul_of_pos_left hnorm_sub hC₀_pos
    _ = ε := mul_div_cancel₀ ε hC₀_pos.ne'

end FlowExistence

end Dynamics
