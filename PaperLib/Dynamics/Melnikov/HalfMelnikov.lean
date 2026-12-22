module

public import PaperLib.Dynamics.Melnikov.AperiodicSection
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Dynamics.Melnikov.EnergyCoupling
import PaperLib.Dynamics.Melnikov.HyperbolicAnchor
import PaperLib.Dynamics.Melnikov.SaddleDecay
import PaperLib.Dynamics.Melnikov.StableSheet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Sharp `O(ε²)` Half-Melnikov Energy Expansion and Time-Reversal Synthesis

This module proves the sharp `O(ε²)` forward half-Melnikov expansion for both the primary stable
cross-section offset `d_s ε t₀` and its `t₀`-derivative, and combines the forward and time-reversed
expansions around the common whole-line hyperbolic saddle anchor `γ_ε` to establish the full
Malhotra–Wiggins aperiodic Melnikov splitting theorem with zero `|log ε|` loss and using only `C³`
regularity of `H` and `C²` regularity of `Function.uncurry g`.

## Main declarations

* `Dynamics.exists_forward_half_melnikov`: primary stable sheet together with sharp `O(ε²)`
  expansions of `N₀ * d_s ε t₀` and `N₀ * deriv (d_s ε) t₀` against the forward improper Melnikov
  integral on `Ici 0`.
* `Dynamics.time_reversed_perturbation_bounds`: preservation of `C²` smoothness and uniform norm
  bounds through second derivatives under time reversal `(t, x) ↦ -g (-t) x`.

## References

* N. Malhotra and S. Wiggins, *Geometric structures, lobe dynamics, and Lagrangian transport in
  flows with aperiodic time-dependence, with applications to Rossby wave flow*, J. Nonlinear Sci.
  8 (1998), 401–456, Theorem 2.1.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Dynamics

section ForwardMain

private lemma finite_integral_deriv_est
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    (hu_mem : ∀ t : ℝ, closedBall (u_h t) δ₀ ⊆ U)
    (hfd_p₀ : fderiv ℝ H p₀ = 0)
    (hu_cont : Continuous u_h)
    {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_d1 : ∀ x ∈ closure U, ‖fderiv ℝ H x‖ ≤ M_H)
    (hMH_d2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H)
    (hMH_lipH1 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ H x - fderiv ℝ H y‖ ≤ M_H * ‖x - y‖)
    (hMH_lipH2 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ (fderiv ℝ H) x - fderiv ℝ (fderiv ℝ H) y‖ ≤ M_H * ‖x - y‖)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {ε T C_γ C_s : ℝ} (hε : 0 < ε) (hT : 0 < T) (_hCγ : 0 < C_γ) (hCs : 0 < C_s)
    {γ : ℝ → ℝ × ℝ} {φ v_sh : ℝ → ℝ → ℝ × ℝ}
    (hγ_sol : ∀ t : ℝ,
      HasDerivAt γ (TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ t) + ε • g t (γ t)) t)
    (hγ_bd : ∀ t : ℝ, ‖γ t - p₀‖ ≤ C_γ * ε)
    (hγ_half : ∀ t : ℝ, ‖γ t - p₀‖ ≤ δ₀ / 2)
    (hγ_d1 : ∀ t : ℝ,
      ‖TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ t) + ε • g t (γ t)‖ ≤ C_γ * ε)
    (hγ_d2_cont : Continuous
      (fun t : ℝ ↦ TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ t) + ε • g t (γ t)))
    (hφ_cont : ∀ τ : ℝ, ContinuousOn (φ τ) (Icc 0 T))
    (hφ_bd : ∀ τ : ℝ, ∀ s ∈ Icc 0 T, ‖φ τ s - u_h s‖ ≤ C_s * ε ∧ ‖φ τ s - u_h s‖ ≤ δ₀ / 2)
    (hv_cont : ∀ τ : ℝ, Continuous (v_sh τ))
    (hv_deriv : ∀ τ : ℝ, ∀ s ∈ Icc 0 T, HasDerivAt (fun τ' ↦ φ τ' s) (v_sh τ s) τ)
    (hv_bd : ∀ τ : ℝ, ∀ s ∈ Icc 0 T, ‖v_sh τ s‖ ≤ C_s * ε)
    (t₀ : ℝ) :
    ∃ D_fin : ℝ,
      HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..T,
        ((melnikovCoupling H g (s + τ, φ τ s) - melnikovCoupling H g (s + τ, γ (s + τ))) -
          melnikovCoupling H g (s + τ, u_h s))) D_fin t₀ ∧
      |D_fin| ≤
        (6 * M_H * M_g * C_s + 3 * M_H * M_g * C_γ) * T * ε := by
  let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
  let v_γ : ℝ → ℝ × ℝ := fun t ↦ X_H (γ t) + ε • g t (γ t)
  let h_fin : ℝ → ℝ → ℝ := fun τ s ↦
    (melnikovCoupling H g (s + τ, φ τ s) - melnikovCoupling H g (s + τ, γ (s + τ))) -
      melnikovCoupling H g (s + τ, u_h s)
  let q_fin : ℝ → ℝ → ℝ := fun τ s ↦
    melnikovCouplingDeriv H g (s + τ, φ τ s) (1, v_sh τ s) -
      melnikovCouplingDeriv H g (s + τ, γ (s + τ)) (1, v_γ (s + τ)) -
      melnikovCouplingDeriv H g (s + τ, u_h s) (1, 0)
  have hγ_ball : ∀ t : ℝ, γ t ∈ closedBall p₀ δ₀ := fun t ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (hγ_half t).trans (by linarith)
  have hγ_V : ∀ t : ℝ, γ t ∈ V := fun t ↦ hUV (subset_closure (hp₀_mem (hγ_ball t)))
  have hφ_ball : ∀ τ : ℝ, ∀ s ∈ Icc 0 T, φ τ s ∈ closedBall (u_h s) δ₀ := fun τ s hs ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (hφ_bd τ s hs).2.trans (by linarith)
  have hφ_V : ∀ τ : ℝ, ∀ s ∈ Icc 0 T, φ τ s ∈ V :=
    fun τ s hs ↦ hUV (subset_closure (hu_mem s (hφ_ball τ s hs)))
  have huh_ball : ∀ s : ℝ, u_h s ∈ closedBall (u_h s) δ₀ := fun s ↦ mem_closedBall_self hδ₀.le
  have huh_V : ∀ s : ℝ, u_h s ∈ V := fun s ↦ hUV (subset_closure (hu_mem s (huh_ball s)))
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ_sol t).continuousAt
  have hF_c := continuousOn_melnikovCoupling hV_open hH hg_smooth
  have hDF_c := continuousOn_melnikovCouplingDeriv hV_open hH hg_smooth
  have hh_cont : ∀ τ : ℝ, ContinuousOn (h_fin τ) (Icc 0 T) := by
    intro τ
    have hc1 : ContinuousOn (fun s : ℝ ↦ melnikovCoupling H g (s + τ, φ τ s)) (Icc 0 T) :=
      hF_c.comp ((continuousOn_id.add continuousOn_const).prodMk (hφ_cont τ))
        (fun s hs ↦ ⟨trivial, hφ_V τ s hs⟩)
    have hc2 : ContinuousOn (fun s : ℝ ↦ melnikovCoupling H g (s + τ, γ (s + τ))) (Icc 0 T) :=
      (hF_c.comp_continuous ((continuous_id.add continuous_const).prodMk
        (hγ_cont.comp (continuous_id.add continuous_const)))
        (fun s ↦ ⟨trivial, hγ_V (s + τ)⟩)).continuousOn
    have hc3 : ContinuousOn (fun s : ℝ ↦ melnikovCoupling H g (s + τ, u_h s)) (Icc 0 T) :=
      (hF_c.comp_continuous ((continuous_id.add continuous_const).prodMk hu_cont)
        (fun s ↦ ⟨trivial, huh_V s⟩)).continuousOn
    exact (hc1.sub hc2).sub hc3
  have hq_cont : ContinuousOn (q_fin t₀) (Icc 0 T) := by
    have hd1 : ContinuousOn
        (fun s : ℝ ↦ melnikovCouplingDeriv H g (s + t₀, φ t₀ s)) (Icc 0 T) :=
      hDF_c.comp ((continuousOn_id.add continuousOn_const).prodMk (hφ_cont t₀))
        (fun s hs ↦ ⟨trivial, hφ_V t₀ s hs⟩)
    have hd2 : ContinuousOn
        (fun s : ℝ ↦ melnikovCouplingDeriv H g (s + t₀, γ (s + t₀))) (Icc 0 T) :=
      (hDF_c.comp_continuous ((continuous_id.add continuous_const).prodMk
        (hγ_cont.comp (continuous_id.add continuous_const)))
        (fun s ↦ ⟨trivial, hγ_V (s + t₀)⟩)).continuousOn
    have hd3 : ContinuousOn (fun s : ℝ ↦ melnikovCouplingDeriv H g (s + t₀, u_h s)) (Icc 0 T) :=
      (hDF_c.comp_continuous ((continuous_id.add continuous_const).prodMk hu_cont)
        (fun s ↦ ⟨trivial, huh_V s⟩)).continuousOn
    have hv1 : ContinuousOn (fun s : ℝ ↦ ((1 : ℝ), v_sh t₀ s)) (Icc 0 T) :=
      (continuous_const.prodMk (hv_cont t₀)).continuousOn
    have hv2 : ContinuousOn (fun s : ℝ ↦ ((1 : ℝ), v_γ (s + t₀))) (Icc 0 T) :=
      (continuous_const.prodMk (hγ_d2_cont.comp (continuous_id.add continuous_const))).continuousOn
    exact ((hd1.clm_apply hv1).sub (hd2.clm_apply hv2)).sub (hd3.clm_apply continuousOn_const)
  let K_fin : ℝ := 6 * M_H * M_g * C_s + 3 * M_H * M_g * C_γ
  have hq_bd : ∀ τ : ℝ, ∀ s ∈ Icc 0 T, |q_fin τ s| ≤ K_fin * ε := by
    intro τ s hs
    have hsp1 : ((1 : ℝ), v_sh τ s) = (1, 0) + (0, v_sh τ s) := Prod.ext (by simp) (by simp)
    have hsp2 : ((1 : ℝ), v_γ (s + τ)) = (1, 0) + (0, v_γ (s + τ)) := Prod.ext (by simp) (by simp)
    have hid : q_fin τ s =
        (melnikovCouplingDeriv H g (s + τ, φ τ s) -
          melnikovCouplingDeriv H g (s + τ, u_h s)) (1, 0) +
        melnikovCouplingDeriv H g (s + τ, φ τ s) (0, v_sh τ s) -
        melnikovCouplingDeriv H g (s + τ, γ (s + τ)) (1, 0) -
        melnikovCouplingDeriv H g (s + τ, γ (s + τ)) (0, v_γ (s + τ)) := by
      dsimp only [q_fin]
      rw [hsp1, hsp2, map_add, map_add, sub_apply]
      ring
    rw [hid]
    have h10 : ‖((1 : ℝ), (0 : ℝ × ℝ))‖ ≤ 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_one, norm_zero]
      exact max_le le_rfl zero_le_one
    have h0_norm : ∀ v : ℝ × ℝ, ‖((0 : ℝ), v)‖ = ‖v‖ := fun v ↦ by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_zero, max_eq_right (norm_nonneg v)]
    have hl1 := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos hMH_d1 hMH_d2
      hMH_lipH1 hMH_lipH2 hg_smooth hMg hg_bd hg_d1 hg_d2 (hu_mem s)
      (t₁ := s + τ) (t₂ := s + τ) (hφ_ball τ s hs) (huh_ball s)).2
    rw [sub_self, abs_zero, zero_add] at hl1
    have ht1 : |(melnikovCouplingDeriv H g (s + τ, φ τ s) -
        melnikovCouplingDeriv H g (s + τ, u_h s)) (1, 0)| ≤
        4 * M_H * M_g * C_s * ε := by
      rw [← Real.norm_eq_abs]
      have ha := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hl1.trans (mul_le_mul_of_nonneg_left (hφ_bd τ s hs).1 (by positivity)))
          h10 (norm_nonneg _) (by positivity))
      exact ha.trans_eq (by ring)
    have hDF_φ := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
      (s + τ) (hu_mem s (hφ_ball τ s hs))).2.2.1
    have ht2 : |melnikovCouplingDeriv H g (s + τ, φ τ s) (0, v_sh τ s)| ≤
        2 * M_H * M_g * C_s * ε := by
      rw [← Real.norm_eq_abs]
      have h0_v : ‖((0 : ℝ), v_sh τ s)‖ ≤ C_s * ε := by
        rw [h0_norm]
        exact hv_bd τ s hs
      exact ((melnikovCouplingDeriv H g (s + τ, φ τ s)).le_opNorm _).trans
        ((mul_le_mul hDF_φ h0_v (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hdH_γ : ‖fderiv ℝ H (γ (s + τ))‖ ≤ M_H * C_γ * ε := by
      have hl := hMH_lipH1 p₀ δ₀ hp₀_mem (γ (s + τ)) (hγ_ball (s + τ))
        p₀ (mem_closedBall_self hδ₀.le)
      rw [hfd_p₀, sub_zero] at hl
      exact (hl.trans (mul_le_mul_of_nonneg_left (hγ_bd (s + τ)) hMH_pos.le)).trans_eq (by ring)
    have ht3 : |melnikovCouplingDeriv H g (s + τ, γ (s + τ)) (1, 0)| ≤
        M_H * M_g * C_γ * ε := by
      have hb := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
        (s + τ) (hp₀_mem (hγ_ball (s + τ)))).2.2.2
      exact (hb.trans (mul_le_mul_of_nonneg_right hdH_γ hMg)).trans_eq (by ring)
    have hDF_γ := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
      (s + τ) (hp₀_mem (hγ_ball (s + τ)))).2.2.1
    have ht4 : |melnikovCouplingDeriv H g (s + τ, γ (s + τ)) (0, v_γ (s + τ))| ≤
        2 * M_H * M_g * C_γ * ε := by
      rw [← Real.norm_eq_abs]
      have h0_γ : ‖((0 : ℝ), v_γ (s + τ))‖ ≤ C_γ * ε := by
        rw [h0_norm]
        exact hγ_d1 (s + τ)
      exact ((melnikovCouplingDeriv H g (s + τ, γ (s + τ))).le_opNorm _).trans
        ((mul_le_mul hDF_γ h0_γ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    refine ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3))
      ht4)).trans_eq ?_
    dsimp only [K_fin]
    ring
  have huIoc_sub : uIoc (0 : ℝ) T ⊆ Icc 0 T := by
    rw [uIoc_of_le hT.le]
    exact Ioc_subset_Icc_self
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := h_fin) (F' := q_fin) (μ := volume) (a := 0) (b := T) (s := univ) univ_mem
    (Eventually.of_forall fun τ ↦
      ((hh_cont τ).mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    ((hh_cont t₀).intervalIntegrable_of_Icc hT.le)
    ((hq_cont.mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun s hs τ _ ↦ by
      rw [Real.norm_eq_abs]
      exact hq_bd τ s (huIoc_sub hs))
    intervalIntegrable_const
    (Eventually.of_forall fun s hs τ _ ↦ by
      have hs_icc := huIoc_sub hs
      have ht_d : HasDerivAt (fun τ' : ℝ ↦ s + τ') 1 τ := by
        simpa only [id_eq] using (hasDerivAt_id τ).const_add s
      have hγ_d : HasDerivAt (fun τ' : ℝ ↦ γ (s + τ')) (v_γ (s + τ)) τ := by
        simpa only [Function.comp_def, one_smul] using (hγ_sol (s + τ)).scomp τ ht_d
      have hd1 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
        (p := (s + τ, φ τ s))
        (hφ_V τ s hs_icc)).comp_hasDerivAt τ (ht_d.prodMk (hv_deriv τ s hs_icc))
      have hd2 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
        (p := (s + τ, γ (s + τ)))
        (hγ_V (s + τ))).comp_hasDerivAt τ (ht_d.prodMk hγ_d)
      have hd3 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
        (p := (s + τ, u_h s))
        (huh_V s)).comp_hasDerivAt τ (ht_d.prodMk (hasDerivAt_const τ (u_h s)))
      exact (hd1.sub hd2).sub hd3)
  refine ⟨∫ s in (0 : ℝ)..T, q_fin t₀ s, hparam.2, ?_⟩
  rw [← Real.norm_eq_abs]
  have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (C := K_fin * ε) fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hq_bd t₀ s (huIoc_sub hs)
  rw [sub_zero, abs_of_pos hT] at hbd_int
  refine hbd_int.trans_eq ?_
  dsimp only [K_fin]
  ring

/-- Forward sharp `O(ε²)` half-Melnikov expansion for the primary stable sheet around any valid
perturbed saddle anchor family `γ_ε`. -/
theorem exists_forward_half_melnikov
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU_bdd : Bornology.IsBounded U) (hV_open : IsOpen V)
    (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    (hu_mem : ∀ t : ℝ, closedBall (u_h t) δ₀ ⊆ U)
    (hsaddle : IsPlanarHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀)
    (hhom : IsHomoclinicOrbit (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀ u_h)
    (hne : TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0) ≠ 0)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {ε_anchor r₀ C_γ : ℝ} (hε_anchor : 0 < ε_anchor) (hr₀ : 0 < r₀)
    (hCγ : 0 < C_γ) {γ_ε : ℝ → ℝ → ℝ × ℝ}
    (hγ_sol : ∀ ε ∈ Ioo 0 ε_anchor, ∀ t : ℝ,
      HasDerivAt (γ_ε ε)
        (TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ_ε ε t) + ε • g t (γ_ε ε t)) t)
    (hγ_bd : ∀ ε ∈ Ioo 0 ε_anchor, ∀ t : ℝ, ‖γ_ε ε t - p₀‖ ≤ C_γ * ε)
    (hγ_d1 : ∀ ε ∈ Ioo 0 ε_anchor, ∀ t : ℝ,
      ‖TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ_ε ε t) + ε • g t (γ_ε ε t)‖ ≤
        C_γ * ε)
    (hγ_d2 : ∀ ε ∈ Ioo 0 ε_anchor, ∃ γ₂ : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s ↦ TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ_ε ε s) +
          ε • g s (γ_ε ε s))
        (γ₂ t) t) ∧
      (∀ t : ℝ, ‖γ₂ t‖ ≤ C_γ * ε)) :
    let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
    let n₀ := normalCrossSectionDir X_H u_h
    let N₀ := euclidNorm2D (X_H (u_h 0))
    let M_pos : ℝ → ℝ := fun τ ↦ ∫ s in Ici (0 : ℝ), fderiv ℝ H (u_h s) (g (s + τ) (u_h s))
    ∃ ε_f > 0, ∃ C_f > 0, ∃ C_dec > 0, ∃ α > 0, ∃ d_s : ℝ → ℝ → ℝ,
      ε_f ≤ ε_anchor ∧
      (∀ τ : ℝ, IntegrableOn (fun s ↦ fderiv ℝ H (u_h s) (g (s + τ) (u_h s))) (Ici 0)) ∧
      (∀ t₀ : ℝ, DifferentiableAt ℝ M_pos t₀) ∧
      ∀ ε ∈ Ioo 0 ε_f,
        (∀ t₀ : ℝ, IsPrimaryStableCrossing X_H g u_h n₀ (γ_ε ε) r₀ C_dec α ε t₀ (d_s ε t₀)) ∧
        (∀ t₀ : ℝ, DifferentiableAt ℝ (d_s ε) t₀) ∧
        (∀ t₀ : ℝ, |N₀ * d_s ε t₀ + ε * M_pos t₀| ≤ C_f * ε ^ 2) ∧
        (∀ t₀ : ℝ, |N₀ * deriv (d_s ε) t₀ + ε * deriv M_pos t₀| ≤ C_f * ε ^ 2) := by
  intro X_H n₀ N₀ M_pos
  obtain ⟨hX_p₀, _, e, lam₁, lam₂, hlam₁, hlam₂, hconj⟩ :=
    (isPlanarHyperbolicSaddle_iff _ _).1 hsaddle
  let α₀ : ℝ := min (-lam₁) lam₂
  have hα₀_pos : 0 < α₀ := lt_min (neg_pos.2 hlam₁) hlam₂
  obtain ⟨M_H, hMH_pos, hMH_bd, hMH_lip⟩ :=
    exists_compactClosure_hamiltonian_bounds hU_bdd hV_open hUV hH
  obtain ⟨hfd_p₀, hH_u_eq_p₀, C_hom, hChom_pos, hhom_dec⟩ :=
    exists_homoclinic_decay_and_energy hU_bdd hV_open hUV hH hδ₀ hp₀_mem hu_mem
      hX_p₀ hlam₁ hlam₂ hconj hhom
  obtain ⟨ε_s, hε_s_pos, C_s, hCs_pos, C_dec, hCdec_pos, α, hα_pos, T, hT_pos,
      d_s, φ_s, w_s, hε_s_le, hsheet⟩ :=
    exists_primary_stable_sheet hU_bdd hV_open hUV hH hδ₀ hp₀_mem hu_mem
      hsaddle hhom hne hg_smooth hMg hg_bd hg_d1 hg_d2
      hε_anchor hr₀ hCγ hγ_sol hγ_bd hγ_d1 hγ_d2
  -- Upgrade homoclinic decay to `α_eff := min (α₀ / 2) α` so both `M_pos` and `w_s` decay at rate
  -- `α_eff`.
  let α_eff : ℝ := min (α₀ / 2) α
  have hα_eff_pos : 0 < α_eff := lt_min (half_pos hα₀_pos) hα_pos
  have hhom_eff : ∀ t : ℝ,
      ‖X_H (u_h t)‖ ≤ C_hom * Real.exp (-α_eff * |t|) ∧
      ‖fderiv ℝ H (u_h t)‖ ≤ C_hom * Real.exp (-α_eff * |t|) := by
    intro t
    have hle : -(α₀ / 2) * |t| ≤ -α_eff * |t| :=
      mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg t)
    exact ⟨(hhom_dec t).2.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) hChom_pos.le),
      (hhom_dec t).2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) hChom_pos.le)⟩
  have hu_cont : Continuous u_h :=
    continuous_iff_continuousAt.2 fun t ↦ (hhom.hasDerivAt t).continuousAt
  obtain ⟨hM_int, hM_deriv⟩ := integrable_and_hasDerivAt_halfMelnikov_Ici
    hV_open hUV hH hδ₀ hu_mem hu_cont hMH_pos hChom_pos hα_eff_pos
    (fun x hx ↦ (hMH_bd x hx).2.1) (fun x hx ↦ (hMH_bd x hx).2.2.1)
    (fun t ↦ (hhom_eff t).2) hg_smooth hMg hg_bd hg_d1
  have hu0_V : u_h 0 ∈ V := hUV (subset_closure (hu_mem 0 (mem_closedBall_self hδ₀.le)))
  have hH_diff_V : ∀ x ∈ V, HasFDerivAt H (fderiv ℝ H x) x := fun x hx ↦
    ((hH.differentiableOn (by norm_num) x hx).differentiableAt (hV_open.mem_nhds hx)).hasFDerivAt
  have hfd_n₀ : fderiv ℝ H (u_h 0) n₀ = N₀ :=
    fderiv_hamiltonian_normalCrossSectionDir (hH_diff_V (u_h 0) hu0_V).differentiableAt hne
  let ε_f : ℝ := min ε_s (min 1 (δ₀ / (2 * C_γ)))
  have hε_f_pos : 0 < ε_f :=
    lt_min hε_s_pos (lt_min zero_lt_one (div_pos hδ₀ (mul_pos zero_lt_two hCγ)))
  let K_val_fin : ℝ := (2 * M_H * M_g * C_s + M_H * C_γ * M_g) * T
  let K_val_tl : ℝ := (4 * M_H * M_g * C_s * C_γ + 2 * M_H * M_g * C_s) / α_eff
  let K_lhs_val : ℝ := M_H * (C_s * ‖n₀‖) ^ 2 + M_H * C_γ ^ 2
  let K_der_fin : ℝ := (6 * M_H * M_g * C_s + 3 * M_H * M_g * C_γ) * T
  let K_der_tl : ℝ := (2 * M_H * M_g * C_s + M_H * C_γ * M_g) +
    (2 * M_H * M_g * C_s +
      2 * M_H * M_g * (M_H * C_s * C_γ + M_H * C_s + M_g * C_s) +
      4 * M_H * M_g * (C_γ + C_s) * C_hom) / α_eff
  let K_lhs_der : ℝ := M_H * C_s ^ 2 * ‖n₀‖ ^ 2 + M_H * C_γ * M_g
  let C_f : ℝ := max (K_lhs_val + K_val_fin + K_val_tl + 1)
    (K_lhs_der + K_der_fin + K_der_tl + 1)
  have hCf_pos : 0 < C_f := by
    have hk1 : 0 ≤ K_lhs_val :=
      add_nonneg (mul_nonneg hMH_pos.le (sq_nonneg _)) (mul_nonneg hMH_pos.le (sq_nonneg _))
    have hk2 : 0 ≤ K_val_fin :=
      mul_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg) hCs_pos.le)
        (mul_nonneg (mul_nonneg hMH_pos.le hCγ.le) hMg)) hT_pos.le
    have hk3 : 0 ≤ K_val_tl :=
      div_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hMH_pos.le) hMg) hCs_pos.le)
          hCγ.le)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg) hCs_pos.le))
        hα_eff_pos.le
    have h1 : 0 < K_lhs_val + K_val_fin + K_val_tl + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg hk1 hk2) hk3) zero_lt_one
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  refine ⟨ε_f, hε_f_pos, C_f, hCf_pos, C_dec, hCdec_pos, α_eff, hα_eff_pos, d_s,
    (min_le_left _ _).trans hε_s_le, hM_int, fun t₀ ↦ (hM_deriv t₀).differentiableAt,
    fun ε hε ↦ ?_⟩
  have hε_s : ε ∈ Ioo 0 ε_s := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε_anc : ε ∈ Ioo 0 ε_anchor := ⟨hε.1, hε_s.2.trans_le hε_s_le⟩
  have hε_le1 : ε ≤ 1 := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ_half : ∀ t : ℝ, ‖γ_ε ε t - p₀‖ ≤ δ₀ / 2 := by
    intro t
    have h1 : ε ≤ δ₀ / (2 * C_γ) :=
      hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (hγ_bd ε hε_anc t).trans
      ((mul_le_mul_of_nonneg_left h1 hCγ.le).trans_eq (by field_simp [hCγ.ne']))
  obtain ⟨hcross, hds_pr, hφ_pr, ⟨v_sh, hvsh_c, hvsh_d, hvsh_b⟩, hw_pr,
      ⟨v_tail, hvtl_c, hvtl_d, hvtl_b⟩⟩ := hsheet ε hε_s
  -- Upgrade crossing & tail bounds from `α` to `α_eff ≤ α`
  have hcross_eff : ∀ t₀ : ℝ,
      IsPrimaryStableCrossing X_H g u_h n₀ (γ_ε ε) r₀ C_dec α_eff ε t₀ (d_s ε t₀) := by
    intro t₀
    rw [isPrimaryStableCrossing_iff]
    obtain ⟨ψ, h1, h2, h3, h4⟩ := (isPrimaryStableCrossing_iff _ _ _ _ _ _ _ _ _ _ _).1 (hcross t₀)
    refine ⟨ψ, h1, h2, h3, fun t ht ↦ (h4 t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (sub_nonneg.2 ht))) hCdec_pos.le)⟩
  have hw_pr_eff : ∀ τ : ℝ, ∀ σ ≥ 0,
      ‖w_s ε τ σ‖ ≤ C_s * Real.exp (-α_eff * σ) ∧
      ‖w_s ε τ σ‖ ≤ δ₀ / 4 ∧
      ‖w_s ε τ σ - (u_h (T + σ) - p₀)‖ ≤ C_s * ε * Real.exp (-α_eff * σ) ∧
      ‖u_h (T + σ) - p₀‖ ≤ C_s * Real.exp (-α_eff * σ) ∧
      ‖u_h (T + σ) - p₀‖ ≤ δ₀ / 4 ∧
      HasDerivWithinAt (fun σ' ↦ γ_ε ε (T + τ + σ') + w_s ε τ σ')
        (X_H (γ_ε ε (T + τ + σ) + w_s ε τ σ) +
          ε • g (T + τ + σ) (γ_ε ε (T + τ + σ) + w_s ε τ σ))
        (Ici 0) σ := by
    intro τ σ hσ
    have hexp_up : Real.exp (-α * σ) ≤ Real.exp (-α_eff * σ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hσ)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hw_pr τ σ hσ
    exact ⟨b1.trans (mul_le_mul_of_nonneg_left hexp_up hCs_pos.le), b2,
      b3.trans (mul_le_mul_of_nonneg_left hexp_up (mul_nonneg hCs_pos.le hε.1.le)),
      b4.trans (mul_le_mul_of_nonneg_left hexp_up hCs_pos.le), b5, b6⟩
  have hvtl_b_eff : ∀ τ : ℝ, ∀ σ ≥ 0, ‖v_tail τ σ‖ ≤ C_s * ε * Real.exp (-α_eff * σ) := by
    intro τ σ hσ
    exact (hvtl_b τ σ hσ).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hσ))
      (mul_nonneg hCs_pos.le hε.1.le))
  -- Energy identity along `τ`
  let Δ_fin : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..T,
    ((melnikovCoupling H g (s + τ, φ_s ε τ s) - melnikovCoupling H g (s + τ, γ_ε ε (s + τ))) -
      melnikovCoupling H g (s + τ, u_h s))
  let Δ_tl : ℝ → ℝ := fun τ ↦ ∫ σ in Ici (0 : ℝ),
    ((melnikovCoupling H g (T + τ + σ, γ_ε ε (T + τ + σ) + w_s ε τ σ) -
      melnikovCoupling H g (T + τ + σ, γ_ε ε (T + τ + σ))) -
      melnikovCoupling H g (T + τ + σ, u_h (T + σ)))
  have hbal_diff : ∀ τ : ℝ,
      (H (u_h 0 + (d_s ε τ) • n₀) - H (γ_ε ε τ)) + ε * M_pos τ =
        -ε * (Δ_fin τ + Δ_tl τ) := by
    intro τ
    have hφ_U : ∀ s ∈ Icc 0 T, φ_s ε τ s ∈ U := fun s hs ↦
      hu_mem s (by
        rw [mem_closedBall, dist_eq_norm]
        exact ((hφ_pr τ).2.2.1 s hs).2.trans (by linarith))
    have hbal := forward_energy_balance hV_open hUV hH hMH_pos
      (fun x hx ↦ (hMH_bd x hx).2.1) (fun x hx ↦ (hMH_bd x hx).2.2.1)
      (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).1)
      (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.1)
      (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.1)
      hδ₀ hp₀_mem hg_smooth hMg hg_bd hg_d1 hg_d2 hε.1 hT_pos hα_eff_pos hCs_pos
      (hγ_sol ε hε_anc) hγ_half (hφ_pr τ).2.1 hφ_U (hφ_pr τ).2.2.2
      (fun σ hσ ↦ (hw_pr_eff τ σ hσ).1) (fun σ hσ ↦ (hw_pr_eff τ σ hσ).2.1)
      (fun σ hσ ↦ (hw_pr_eff τ σ hσ).2.2.2.2.2)
    rw [(hφ_pr τ).1] at hbal
    obtain ⟨hM_shift_int, hM_sp⟩ := setIntegral_Ici_split_at hT_pos.le (hM_int τ)
    have hM_sp' : M_pos τ = (∫ s in (0 : ℝ)..T, melnikovCoupling H g (s + τ, u_h s)) +
        ∫ σ in Ici (0 : ℝ), melnikovCoupling H g (T + τ + σ, u_h (T + σ)) := by
      dsimp only [M_pos] at hM_sp ⊢
      simp only [melnikovCoupling_apply] at hM_sp ⊢
      rw [hM_sp]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun σ _ ↦ ?_
      rw [show T + σ + τ = T + τ + σ by ring]
    have hγ_ball : ∀ t : ℝ, γ_ε ε t ∈ closedBall p₀ δ₀ := fun t ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact (hγ_half t).trans (by linarith)
    have hγ_V : ∀ t : ℝ, γ_ε ε t ∈ V := fun t ↦ hUV (subset_closure (hp₀_mem (hγ_ball t)))
    have hγw_ball : ∀ σ ≥ 0, γ_ε ε (T + τ + σ) + w_s ε τ σ ∈ closedBall p₀ δ₀ := fun σ hσ ↦ by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖γ_ε ε (T + τ + σ) + w_s ε τ σ - p₀‖ = ‖(γ_ε ε (T + τ + σ) - p₀) + w_s ε τ σ‖ := by
            congr 1
            abel
        _ ≤ ‖γ_ε ε (T + τ + σ) - p₀‖ + ‖w_s ε τ σ‖ := norm_add_le _ _
        _ ≤ δ₀ / 2 + δ₀ / 4 := add_le_add (hγ_half _) (hw_pr_eff τ σ hσ).2.1
        _ ≤ δ₀ := by linarith
    have hF_c := continuousOn_melnikovCoupling hV_open hH hg_smooth
    have hγ_c : Continuous (γ_ε ε) :=
      continuous_iff_continuousAt.2 fun t ↦ (hγ_sol ε hε_anc t).continuousAt
    have hφ_c : ContinuousOn (φ_s ε τ) (Icc 0 T) :=
      fun s hs ↦ ((hφ_pr τ).2.2.2 s hs).continuousWithinAt
    have hint_f1 : IntervalIntegrable
        (fun s : ℝ ↦ melnikovCoupling H g (s + τ, φ_s ε τ s) -
          melnikovCoupling H g (s + τ, γ_ε ε (s + τ))) volume 0 T := by
      have c1 : ContinuousOn (fun s : ℝ ↦ melnikovCoupling H g (s + τ, φ_s ε τ s)) (Icc 0 T) :=
        hF_c.comp ((continuousOn_id.add continuousOn_const).prodMk hφ_c)
          (fun s hs ↦ ⟨trivial, hUV (subset_closure (hφ_U s hs))⟩)
      have c2 : ContinuousOn
          (fun s : ℝ ↦ melnikovCoupling H g (s + τ, γ_ε ε (s + τ))) (Icc 0 T) :=
        (hF_c.comp_continuous ((continuous_id.add continuous_const).prodMk
          (hγ_c.comp (continuous_id.add continuous_const)))
          (fun s ↦ ⟨trivial, hγ_V (s + τ)⟩)).continuousOn
      exact (c1.sub c2).intervalIntegrable_of_Icc hT_pos.le
    have hint_f2 : IntervalIntegrable
        (fun s : ℝ ↦ melnikovCoupling H g (s + τ, u_h s)) volume 0 T := by
      have c3 : Continuous (fun s : ℝ ↦ melnikovCoupling H g (s + τ, u_h s)) :=
        hF_c.comp_continuous ((continuous_id.add continuous_const).prodMk hu_cont)
          (fun s ↦ ⟨trivial, hUV (subset_closure (hu_mem s (mem_closedBall_self hδ₀.le)))⟩)
      exact c3.intervalIntegrable 0 T
    have hint_t1 : IntegrableOn
        (fun σ : ℝ ↦ melnikovCoupling H g (T + τ + σ, γ_ε ε (T + τ + σ) + w_s ε τ σ) -
          melnikovCoupling H g (T + τ + σ, γ_ε ε (T + τ + σ))) (Ici 0) := by
      have hγw_c : ContinuousOn (fun σ : ℝ ↦ γ_ε ε (T + τ + σ) + w_s ε τ σ) (Ici 0) :=
        fun σ hσ ↦ (hw_pr_eff τ σ hσ).2.2.2.2.2.continuousWithinAt
      have c1 : ContinuousOn
          (fun σ : ℝ ↦ melnikovCoupling H g (T + τ + σ, γ_ε ε (T + τ + σ) + w_s ε τ σ))
          (Ici 0) :=
        hF_c.comp ((continuousOn_const.add continuousOn_id).prodMk hγw_c)
          (fun σ hσ ↦ ⟨trivial, hUV (subset_closure (hp₀_mem (hγw_ball σ hσ)))⟩)
      have c2 : ContinuousOn
          (fun σ : ℝ ↦ melnikovCoupling H g (T + τ + σ, γ_ε ε (T + τ + σ))) (Ici 0) :=
        (hF_c.comp_continuous ((continuous_const.add continuous_id).prodMk
          (hγ_c.comp (continuous_const.add continuous_id)))
          (fun σ ↦ ⟨trivial, hγ_V (T + τ + σ)⟩)).continuousOn
      refine (integrableOn_Ici_of_abs_le_exp hα_eff_pos
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg) hCs_pos.le)
        (c1.sub c2) fun σ hσ ↦ ?_).1
      have hl := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos
        (fun x hx ↦ (hMH_bd x hx).2.1) (fun x hx ↦ (hMH_bd x hx).2.2.1)
        (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.1)
        (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.1)
        hg_smooth hMg hg_bd hg_d1 hg_d2 hp₀_mem
        (t₁ := T + τ + σ) (t₂ := T + τ + σ) (hγw_ball σ hσ) (hγ_ball (T + τ + σ))).1
      rw [sub_self, abs_zero, zero_add, add_sub_cancel_left] at hl
      exact (hl.trans (mul_le_mul_of_nonneg_left (hw_pr_eff τ σ hσ).1
        (by positivity))).trans_eq (by ring)
    have hint_t2 : IntegrableOn
        (fun σ : ℝ ↦ melnikovCoupling H g (T + τ + σ, u_h (T + σ))) (Ici 0) := by
      refine hM_shift_int.congr_fun (fun σ _ ↦ ?_) measurableSet_Ici
      simp only [melnikovCoupling_apply]
      rw [show T + σ + τ = T + τ + σ by ring]
    have hfin_sub : Δ_fin τ =
        (∫ s in (0 : ℝ)..T,
          (melnikovCoupling H g (s + τ, φ_s ε τ s) - melnikovCoupling H g (s + τ, γ_ε ε (s + τ)))) -
        ∫ s in (0 : ℝ)..T, melnikovCoupling H g (s + τ, u_h s) :=
      intervalIntegral.integral_sub hint_f1 hint_f2
    have htl_sub : Δ_tl τ =
        (∫ σ in Ici (0 : ℝ),
          (melnikovCoupling H g (T + τ + σ, γ_ε ε (T + τ + σ) + w_s ε τ σ) -
            melnikovCoupling H g (T + τ + σ, γ_ε ε (T + τ + σ)))) -
        ∫ σ in Ici (0 : ℝ), melnikovCoupling H g (T + τ + σ, u_h (T + σ)) :=
      integral_sub hint_t1 hint_t2
    rw [hbal, hM_sp', hfin_sub, htl_sub]
    ring
  refine ⟨hcross_eff, fun t₀ ↦ (hds_pr t₀).2.2.1, fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
  · -- Value estimate at `t₀`
    have hγ_ball : ∀ t : ℝ, γ_ε ε t ∈ closedBall p₀ δ₀ := fun t ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact (hγ_half t).trans (by linarith)
    have hsec_ball : u_h 0 + (d_s ε t₀) • n₀ ∈ closedBall (u_h 0) δ₀ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (hds_pr t₀).2.1.trans (by linarith)
    have hH_sec_sq := norm_image_sub_fderiv_le_sq (f := H) (f' := fderiv ℝ H)
      (x₀ := u_h 0) (R := δ₀) (L := M_H) hMH_pos.le
      (fun z hz ↦ hH_diff_V z (hUV (subset_closure (hu_mem 0 hz))))
      (fun z hz ↦ (hMH_lip (u_h 0) δ₀ (hu_mem 0) z hz (u_h 0) (mem_closedBall_self hδ₀.le)).2.1)
      hsec_ball
    rw [add_sub_cancel_left, map_smul, hfd_n₀, smul_eq_mul, mul_comm _ N₀,
      Real.norm_eq_abs, hH_u_eq_p₀ 0] at hH_sec_sq
    have hsn_sq : ‖(d_s ε t₀) • n₀‖ ^ 2 ≤ (C_s * ‖n₀‖) ^ 2 * ε ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |d_s ε t₀| * ‖n₀‖ ≤ (C_s * ‖n₀‖) * ε :=
        (mul_le_mul_of_nonneg_right (hds_pr t₀).1 (norm_nonneg n₀)).trans_eq (by ring)
      exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h1 2).trans_eq (by ring)
    have hH_γ_sq := norm_image_sub_fderiv_le_sq (f := H) (f' := fderiv ℝ H)
      (x₀ := p₀) (R := δ₀) (L := M_H) hMH_pos.le
      (fun z hz ↦ hH_diff_V z (hUV (subset_closure (hp₀_mem hz))))
      (fun z hz ↦ (hMH_lip p₀ δ₀ hp₀_mem z hz p₀ (mem_closedBall_self hδ₀.le)).2.1)
      (hγ_ball t₀)
    rw [hfd_p₀, zero_apply, sub_zero, Real.norm_eq_abs] at hH_γ_sq
    have hγ_sq : ‖γ_ε ε t₀ - p₀‖ ^ 2 ≤ C_γ ^ 2 * ε ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hγ_bd ε hε_anc t₀) 2).trans_eq (by ring)
    have hlhs_err : |(H (u_h 0 + (d_s ε t₀) • n₀) - H (γ_ε ε t₀)) - N₀ * d_s ε t₀| ≤
        K_lhs_val * ε ^ 2 := by
      have hid : (H (u_h 0 + (d_s ε t₀) • n₀) - H (γ_ε ε t₀)) - N₀ * d_s ε t₀ =
          (H (u_h 0 + (d_s ε t₀) • n₀) - H p₀ - N₀ * d_s ε t₀) -
            (H (γ_ε ε t₀) - H p₀) := by ring
      rw [hid]
      exact ((abs_sub _ _).trans (add_le_add
        (hH_sec_sq.trans (mul_le_mul_of_nonneg_left hsn_sq hMH_pos.le))
        (hH_γ_sq.trans (mul_le_mul_of_nonneg_left hγ_sq hMH_pos.le)))).trans_eq
        (by
          dsimp only [K_lhs_val]
          ring)
    have hΔ_fin_bd : |Δ_fin t₀| ≤ K_val_fin * ε := by
      rw [← Real.norm_eq_abs]
      have huIoc_sub : uIoc (0 : ℝ) T ⊆ Icc 0 T := by
        rw [uIoc_of_le hT_pos.le]
        exact Ioc_subset_Icc_self
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ (melnikovCoupling H g (s + t₀, φ_s ε t₀ s) -
          melnikovCoupling H g (s + t₀, γ_ε ε (s + t₀))) -
          melnikovCoupling H g (s + t₀, u_h s))
        (a := 0) (b := T)
        (C := (2 * M_H * M_g * C_s + M_H * C_γ * M_g) * ε) fun s hs ↦ by
          have hs_icc := huIoc_sub hs
          rw [Real.norm_eq_abs, show (melnikovCoupling H g (s + t₀, φ_s ε t₀ s) -
            melnikovCoupling H g (s + t₀, γ_ε ε (s + t₀))) -
            melnikovCoupling H g (s + t₀, u_h s) =
            (melnikovCoupling H g (s + t₀, φ_s ε t₀ s) -
              melnikovCoupling H g (s + t₀, u_h s)) -
            melnikovCoupling H g (s + t₀, γ_ε ε (s + t₀)) by ring]
          have hφ_b : φ_s ε t₀ s ∈ closedBall (u_h s) δ₀ := by
            rw [mem_closedBall, dist_eq_norm]
            exact ((hφ_pr t₀).2.2.1 s hs_icc).2.trans (by linarith)
          have hl := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos
            (fun x hx ↦ (hMH_bd x hx).2.1) (fun x hx ↦ (hMH_bd x hx).2.2.1)
            (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.1)
            (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.1)
            hg_smooth hMg hg_bd hg_d1 hg_d2 (hu_mem s)
            (t₁ := s + t₀) (t₂ := s + t₀) hφ_b (mem_closedBall_self hδ₀.le)).1
          rw [sub_self, abs_zero, zero_add] at hl
          have ht1 : |melnikovCoupling H g (s + t₀, φ_s ε t₀ s) -
              melnikovCoupling H g (s + t₀, u_h s)| ≤ 2 * M_H * M_g * C_s * ε :=
            (hl.trans (mul_le_mul_of_nonneg_left ((hφ_pr t₀).2.2.1 s hs_icc).1
              (by positivity))).trans_eq (by ring)
          have hdH_γ : ‖fderiv ℝ H (γ_ε ε (s + t₀))‖ ≤ M_H * C_γ * ε := by
            have hl2 := (hMH_lip p₀ δ₀ hp₀_mem (γ_ε ε (s + t₀)) (hγ_ball (s + t₀))
              p₀ (mem_closedBall_self hδ₀.le)).2.1
            rw [hfd_p₀, sub_zero] at hl2
            exact (hl2.trans (mul_le_mul_of_nonneg_left (hγ_bd ε hε_anc (s + t₀))
              hMH_pos.le)).trans_eq (by ring)
          have ht2 : |melnikovCoupling H g (s + t₀, γ_ε ε (s + t₀))| ≤ M_H * C_γ * M_g * ε :=
            ((melnikovCoupling_pointwise_bounds hMH_pos (fun x hx ↦ (hMH_bd x hx).2.1)
              (fun x hx ↦ (hMH_bd x hx).2.2.1) hMg hg_bd hg_d1
              (s + t₀) (hp₀_mem (hγ_ball (s + t₀)))).1.trans
              (mul_le_mul_of_nonneg_right hdH_γ hMg)).trans_eq (by ring)
          exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
      rw [sub_zero, abs_of_pos hT_pos] at hbd
      refine hbd.trans_eq ?_
      dsimp only [K_val_fin]
      ring
    have hΔ_tl_bd : |Δ_tl t₀| ≤ K_val_tl * ε := by
      have hF_c := continuousOn_melnikovCoupling hV_open hH hg_smooth
      have hγ_c : Continuous (γ_ε ε) :=
        continuous_iff_continuousAt.2 fun t ↦ (hγ_sol ε hε_anc t).continuousAt
      have hγw_c : ContinuousOn (fun σ : ℝ ↦ γ_ε ε (T + t₀ + σ) + w_s ε t₀ σ) (Ici 0) :=
        fun σ hσ ↦ (hw_pr_eff t₀ σ hσ).2.2.2.2.2.continuousWithinAt
      have hγw_V : ∀ σ ≥ 0, γ_ε ε (T + t₀ + σ) + w_s ε t₀ σ ∈ V := fun σ hσ ↦ by
        refine hUV (subset_closure (hp₀_mem ?_))
        rw [mem_closedBall, dist_eq_norm]
        calc ‖γ_ε ε (T + t₀ + σ) + w_s ε t₀ σ - p₀‖
            ≤ ‖γ_ε ε (T + t₀ + σ) - p₀‖ + ‖w_s ε t₀ σ‖ := by
              rw [show γ_ε ε (T + t₀ + σ) + w_s ε t₀ σ - p₀ =
                (γ_ε ε (T + t₀ + σ) - p₀) + w_s ε t₀ σ by abel]
              exact norm_add_le _ _
          _ ≤ δ₀ / 2 + δ₀ / 4 := add_le_add (hγ_half _) (hw_pr_eff t₀ σ hσ).2.1
          _ ≤ δ₀ := by linarith
      have hc_tl : ContinuousOn
          (fun σ : ℝ ↦ (melnikovCoupling H g (T + t₀ + σ, γ_ε ε (T + t₀ + σ) + w_s ε t₀ σ) -
            melnikovCoupling H g (T + t₀ + σ, γ_ε ε (T + t₀ + σ))) -
            melnikovCoupling H g (T + t₀ + σ, u_h (T + σ))) (Ici 0) := by
        have c1 : ContinuousOn
            (fun σ : ℝ ↦ melnikovCoupling H g (T + t₀ + σ, γ_ε ε (T + t₀ + σ) + w_s ε t₀ σ))
            (Ici 0) :=
          hF_c.comp ((continuousOn_const.add continuousOn_id).prodMk hγw_c)
            (fun σ hσ ↦ ⟨trivial, hγw_V σ hσ⟩)
        have c2 : ContinuousOn
            (fun σ : ℝ ↦ melnikovCoupling H g (T + t₀ + σ, γ_ε ε (T + t₀ + σ))) (Ici 0) :=
          (hF_c.comp_continuous ((continuous_const.add continuous_id).prodMk
            (hγ_c.comp (continuous_const.add continuous_id)))
            (fun σ ↦ ⟨trivial,
              hUV (subset_closure (hp₀_mem (hγ_ball (T + t₀ + σ))))⟩)).continuousOn
        have c3 : ContinuousOn
            (fun σ : ℝ ↦ melnikovCoupling H g (T + t₀ + σ, u_h (T + σ))) (Ici 0) :=
          (hF_c.comp_continuous ((continuous_const.add continuous_id).prodMk
            (hu_cont.comp (continuous_const.add continuous_id)))
            (fun σ ↦ ⟨trivial,
              hUV (subset_closure (hu_mem (T + σ) (mem_closedBall_self hδ₀.le)))⟩)).continuousOn
        exact (c1.sub c2).sub c3
      have hb_int := (integrableOn_Ici_of_abs_le_exp hα_eff_pos
        (mul_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hMH_pos.le) hMg)
            hCs_pos.le) hCγ.le)
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg) hCs_pos.le)) hε.1.le)
        hc_tl fun σ hσ ↦ ?_).2
      · refine hb_int.trans_eq ?_
        dsimp only [K_val_tl]
        ring
      · have hdd := melnikovCoupling_double_diff_le hV_open hUV hH hδ₀ hp₀_mem hfd_p₀
          hMH_pos (fun x hx ↦ (hMH_bd x hx).2.1) (fun x hx ↦ (hMH_bd x hx).2.2.1)
          (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.1)
          (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.1)
          hg_smooth hMg hg_bd hg_d1 hg_d2 (T + t₀ + σ)
          (hγ_half (T + t₀ + σ)) (hw_pr_eff t₀ σ hσ).2.1 (hw_pr_eff t₀ σ hσ).2.2.2.2.1
        rw [add_sub_cancel p₀ (u_h (T + σ))] at hdd
        have ha1 : 4 * M_H * M_g * ‖w_s ε t₀ σ‖ * ‖γ_ε ε (T + t₀ + σ) - p₀‖ ≤
            4 * M_H * M_g * C_s * C_γ * ε * Real.exp (-α_eff * σ) := by
          calc 4 * M_H * M_g * ‖w_s ε t₀ σ‖ * ‖γ_ε ε (T + t₀ + σ) - p₀‖
              ≤ 4 * M_H * M_g * (C_s * Real.exp (-α_eff * σ)) * (C_γ * ε) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hw_pr_eff t₀ σ hσ).1 (by positivity))
                  (hγ_bd ε hε_anc _) (norm_nonneg _) (by positivity)
            _ = 4 * M_H * M_g * C_s * C_γ * ε * Real.exp (-α_eff * σ) := by ring
        have ha2 : 2 * M_H * M_g * ‖w_s ε t₀ σ - (u_h (T + σ) - p₀)‖ ≤
            2 * M_H * M_g * C_s * ε * Real.exp (-α_eff * σ) :=
          (mul_le_mul_of_nonneg_left (hw_pr_eff t₀ σ hσ).2.2.1 (by positivity)).trans_eq (by ring)
        exact (hdd.trans (add_le_add ha1 ha2)).trans_eq (by ring)
    have htot : |N₀ * d_s ε t₀ + ε * M_pos t₀| ≤
        (K_lhs_val + K_val_fin + K_val_tl) * ε ^ 2 := by
      have hid : N₀ * d_s ε t₀ + ε * M_pos t₀ =
          ((H (u_h 0 + (d_s ε t₀) • n₀) - H (γ_ε ε t₀)) + ε * M_pos t₀) -
            ((H (u_h 0 + (d_s ε t₀) • n₀) - H (γ_ε ε t₀)) - N₀ * d_s ε t₀) := by ring
      rw [hid, hbal_diff t₀]
      have hrhs : |-ε * (Δ_fin t₀ + Δ_tl t₀)| ≤ (K_val_fin + K_val_tl) * ε ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos hε.1]
        exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hΔ_fin_bd hΔ_tl_bd))
          hε.1.le).trans_eq (by ring)
      exact ((abs_sub _ _).trans (add_le_add hrhs hlhs_err)).trans_eq (by ring)
    have hle_cf : K_lhs_val + K_val_fin + K_val_tl ≤ C_f :=
      (by linarith : K_lhs_val + K_val_fin + K_val_tl ≤ K_lhs_val + K_val_fin + K_val_tl + 1).trans
        (le_max_left _ _)
    exact htot.trans (mul_le_mul_of_nonneg_right hle_cf (sq_nonneg ε))
  · -- Derivative estimate at `t₀`
    obtain ⟨γ₂, hγ₂_d, _⟩ := hγ_d2 ε hε_anc
    have hvγ_cont : Continuous (fun t : ℝ ↦ X_H (γ_ε ε t) + ε • g t (γ_ε ε t)) :=
      continuous_iff_continuousAt.2 fun t ↦ (hγ₂_d t).continuousAt
    obtain ⟨D_fin, hD_fin_d, hD_fin_bd⟩ := finite_integral_deriv_est
      hV_open hUV hH hδ₀ hp₀_mem hu_mem hfd_p₀ hu_cont hMH_pos
      (fun x hx ↦ (hMH_bd x hx).2.1) (fun x hx ↦ (hMH_bd x hx).2.2.1)
      (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.1)
      (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.1)
      hg_smooth hMg hg_bd hg_d1 hg_d2 hε.1 hT_pos hCγ hCs_pos
      (hγ_sol ε hε_anc) (hγ_bd ε hε_anc) hγ_half (hγ_d1 ε hε_anc) hvγ_cont
      (fun τ s hs ↦ ((hφ_pr τ).2.2.2 s hs).continuousWithinAt)
      (fun τ s hs ↦ (hφ_pr τ).2.2.1 s hs) hvsh_c hvsh_d hvsh_b t₀
    obtain ⟨D_tl, hD_tl_d, hD_tl_bd⟩ := tail_integral_deriv_est
      hV_open hUV hH hδ₀ hp₀_mem hX_p₀ hfd_p₀ hhom.hasDerivAt hMH_pos hChom_pos
      (fun x hx ↦ (hMH_bd x hx).2.1) (fun x hx ↦ (hMH_bd x hx).2.2.1)
      (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.1)
      (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.1)
      (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.2.1)
      (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.2.2)
      (fun t ↦ (hhom_eff t).1) (fun t ↦ (hhom_eff t).2)
      hg_smooth hMg hg_bd hg_d1 hg_d2 hε.1 hε_le1 hT_pos hα_eff_pos hCγ hCs_pos
      (hγ_sol ε hε_anc) (hγ_bd ε hε_anc) hγ_half (hγ_d1 ε hε_anc) hvγ_cont
      hw_pr_eff hvtl_c hvtl_d hvtl_b_eff t₀
    have hγ_ball : ∀ t : ℝ, γ_ε ε t ∈ closedBall p₀ δ₀ := fun t ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact (hγ_half t).trans (by linarith)
    have hsec_ball : u_h 0 + (d_s ε t₀) • n₀ ∈ closedBall (u_h 0) δ₀ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (hds_pr t₀).2.1.trans (by linarith)
    have hd_sec : HasDerivAt (fun τ ↦ H (u_h 0 + (d_s ε τ) • n₀))
        (deriv (d_s ε) t₀ * fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) n₀) t₀ := by
      have hp : HasDerivAt (fun τ ↦ u_h 0 + (d_s ε τ) • n₀) (deriv (d_s ε) t₀ • n₀) t₀ :=
        ((hds_pr t₀).2.2.1.hasDerivAt.smul_const n₀).const_add (u_h 0)
      exact ((hH_diff_V _ (hUV (subset_closure (hu_mem 0 hsec_ball)))).comp_hasDerivAt
        t₀ hp).congr_deriv (by rw [map_smul, smul_eq_mul])
    have hd_γH : HasDerivAt (fun τ ↦ H (γ_ε ε τ))
        (ε * melnikovCoupling H g (t₀, γ_ε ε t₀)) t₀ :=
      ((hH_diff_V _ (hUV (subset_closure (hp₀_mem (hγ_ball t₀))))).comp_hasDerivAt
        t₀ (hγ_sol ε hε_anc t₀)).congr_deriv (by
          rw [map_add, TauCeti.SymplecticForm.fderiv_apply_hamiltonianVectorField, zero_add,
            map_smul, smul_eq_mul, ← melnikovCoupling_apply])
    have hd_lhs : HasDerivAt
        (fun τ ↦ (H (u_h 0 + (d_s ε τ) • n₀) - H (γ_ε ε τ)) + ε * M_pos τ)
        ((deriv (d_s ε) t₀ * fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) n₀ -
          ε * melnikovCoupling H g (t₀, γ_ε ε t₀)) + ε * deriv M_pos t₀) t₀ :=
      (hd_sec.sub hd_γH).add ((hM_deriv t₀).differentiableAt.hasDerivAt.const_mul ε)
    have hd_rhs0 : HasDerivAt (fun τ ↦ -ε * (Δ_fin τ + Δ_tl τ)) (-ε * (D_fin + D_tl)) t₀ :=
      (hD_fin_d.add hD_tl_d).const_mul (-ε)
    have hd_rhs := hd_rhs0.congr_of_eventuallyEq (Eventually.of_forall hbal_diff)
    have hderiv_eq : (deriv (d_s ε) t₀ * fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) n₀ -
        ε * melnikovCoupling H g (t₀, γ_ε ε t₀)) + ε * deriv M_pos t₀ =
        -ε * (D_fin + D_tl) := hd_lhs.unique hd_rhs
    -- Bound LHS linearization error + `D_fin` + `D_tl`
    have hlhs_d_err : |(deriv (d_s ε) t₀ * fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) n₀ -
        ε * melnikovCoupling H g (t₀, γ_ε ε t₀)) - N₀ * deriv (d_s ε) t₀| ≤
        K_lhs_der * ε ^ 2 := by
      have hid : (deriv (d_s ε) t₀ * fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) n₀ -
          ε * melnikovCoupling H g (t₀, γ_ε ε t₀)) - N₀ * deriv (d_s ε) t₀ =
          deriv (d_s ε) t₀ * ((fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) - fderiv ℝ H (u_h 0)) n₀) -
            ε * melnikovCoupling H g (t₀, γ_ε ε t₀) := by
        rw [sub_apply, hfd_n₀]
        ring
      rw [hid]
      have ht1 : |deriv (d_s ε) t₀ *
          ((fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) - fderiv ℝ H (u_h 0)) n₀)| ≤
          M_H * C_s ^ 2 * ‖n₀‖ ^ 2 * ε ^ 2 := by
        rw [abs_mul]
        have hl := (hMH_lip (u_h 0) δ₀ (hu_mem 0) _ hsec_ball (u_h 0)
          (mem_closedBall_self hδ₀.le)).2.1
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hl
        have hn_app : |((fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) - fderiv ℝ H (u_h 0)) n₀)| ≤
            M_H * C_s * ‖n₀‖ ^ 2 * ε := by
          rw [← Real.norm_eq_abs]
          have h1 := (ContinuousLinearMap.le_opNorm _ n₀).trans
            (mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hds_pr t₀).1 (norm_nonneg n₀)) hMH_pos.le))
              (norm_nonneg n₀))
          exact h1.trans_eq (by ring)
        exact (mul_le_mul (hds_pr t₀).2.2.2 hn_app (abs_nonneg _)
          (mul_nonneg hCs_pos.le hε.1.le)).trans_eq (by ring)
      have hdH_γ : ‖fderiv ℝ H (γ_ε ε t₀)‖ ≤ M_H * C_γ * ε := by
        have hl2 := (hMH_lip p₀ δ₀ hp₀_mem (γ_ε ε t₀) (hγ_ball t₀)
          p₀ (mem_closedBall_self hδ₀.le)).2.1
        rw [hfd_p₀, sub_zero] at hl2
        exact (hl2.trans (mul_le_mul_of_nonneg_left (hγ_bd ε hε_anc t₀)
          hMH_pos.le)).trans_eq (by ring)
      have ht2 : |ε * melnikovCoupling H g (t₀, γ_ε ε t₀)| ≤ M_H * C_γ * M_g * ε ^ 2 := by
        rw [abs_mul, abs_of_pos hε.1]
        have hb := ((melnikovCoupling_pointwise_bounds hMH_pos (fun x hx ↦ (hMH_bd x hx).2.1)
          (fun x hx ↦ (hMH_bd x hx).2.2.1) hMg hg_bd hg_d1
          t₀ (hp₀_mem (hγ_ball t₀))).1.trans
          (mul_le_mul_of_nonneg_right hdH_γ hMg))
        exact (mul_le_mul_of_nonneg_left hb hε.1.le).trans_eq (by ring)
      refine ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans_eq ?_
      dsimp only [K_lhs_der]
      ring
    have hhtl0_bd : |(melnikovCoupling H g (T + t₀, γ_ε ε (T + t₀) + w_s ε t₀ 0) -
        melnikovCoupling H g (T + t₀, γ_ε ε (T + t₀))) -
        melnikovCoupling H g (T + t₀, u_h T)| ≤
        (2 * M_H * M_g * C_s + M_H * C_γ * M_g) * ε := by
      rw [← (hφ_pr t₀).2.1, show (melnikovCoupling H g (T + t₀, φ_s ε t₀ T) -
        melnikovCoupling H g (T + t₀, γ_ε ε (T + t₀))) - melnikovCoupling H g (T + t₀, u_h T) =
        (melnikovCoupling H g (T + t₀, φ_s ε t₀ T) - melnikovCoupling H g (T + t₀, u_h T)) -
          melnikovCoupling H g (T + t₀, γ_ε ε (T + t₀)) by ring]
      have hT_icc : T ∈ Icc 0 T := ⟨hT_pos.le, le_rfl⟩
      have hφT_b : φ_s ε t₀ T ∈ closedBall (u_h T) δ₀ := by
        rw [mem_closedBall, dist_eq_norm]
        exact ((hφ_pr t₀).2.2.1 T hT_icc).2.trans (by linarith)
      have hl := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos
        (fun x hx ↦ (hMH_bd x hx).2.1) (fun x hx ↦ (hMH_bd x hx).2.2.1)
        (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.1)
        (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.1)
        hg_smooth hMg hg_bd hg_d1 hg_d2 (hu_mem T)
        (t₁ := T + t₀) (t₂ := T + t₀) hφT_b (mem_closedBall_self hδ₀.le)).1
      rw [sub_self, abs_zero, zero_add] at hl
      have ht1 : |melnikovCoupling H g (T + t₀, φ_s ε t₀ T) -
          melnikovCoupling H g (T + t₀, u_h T)| ≤ 2 * M_H * M_g * C_s * ε :=
        (hl.trans (mul_le_mul_of_nonneg_left ((hφ_pr t₀).2.2.1 T hT_icc).1
          (by positivity))).trans_eq (by ring)
      have hdH_γ : ‖fderiv ℝ H (γ_ε ε (T + t₀))‖ ≤ M_H * C_γ * ε := by
        have hl2 := (hMH_lip p₀ δ₀ hp₀_mem (γ_ε ε (T + t₀)) (hγ_ball (T + t₀))
          p₀ (mem_closedBall_self hδ₀.le)).2.1
        rw [hfd_p₀, sub_zero] at hl2
        exact (hl2.trans (mul_le_mul_of_nonneg_left (hγ_bd ε hε_anc (T + t₀))
          hMH_pos.le)).trans_eq (by ring)
      have ht2 : |melnikovCoupling H g (T + t₀, γ_ε ε (T + t₀))| ≤ M_H * C_γ * M_g * ε :=
        ((melnikovCoupling_pointwise_bounds hMH_pos (fun x hx ↦ (hMH_bd x hx).2.1)
          (fun x hx ↦ (hMH_bd x hx).2.2.1) hMg hg_bd hg_d1
          (T + t₀) (hp₀_mem (hγ_ball (T + t₀)))).1.trans
          (mul_le_mul_of_nonneg_right hdH_γ hMg)).trans_eq (by ring)
      exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
    have hD_tl_bd' : |D_tl| ≤ K_der_tl * ε :=
      (hD_tl_bd.trans (add_le_add hhtl0_bd le_rfl)).trans_eq (by
        dsimp only [K_der_tl]
        ring)
    have htot : |N₀ * deriv (d_s ε) t₀ + ε * deriv M_pos t₀| ≤
        (K_lhs_der + K_der_fin + K_der_tl) * ε ^ 2 := by
      have hid : N₀ * deriv (d_s ε) t₀ + ε * deriv M_pos t₀ =
          ((deriv (d_s ε) t₀ * fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) n₀ -
            ε * melnikovCoupling H g (t₀, γ_ε ε t₀)) + ε * deriv M_pos t₀) -
          ((deriv (d_s ε) t₀ * fderiv ℝ H (u_h 0 + (d_s ε t₀) • n₀) n₀ -
            ε * melnikovCoupling H g (t₀, γ_ε ε t₀)) - N₀ * deriv (d_s ε) t₀) := by ring
      rw [hid, hderiv_eq]
      have hrhs : |-ε * (D_fin + D_tl)| ≤ (K_der_fin + K_der_tl) * ε ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos hε.1]
        exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
          (add_le_add hD_fin_bd hD_tl_bd'))
          hε.1.le).trans_eq (by ring)
      exact ((abs_sub _ _).trans (add_le_add hrhs hlhs_d_err)).trans_eq (by ring)
    have hle_cf : K_lhs_der + K_der_fin + K_der_tl ≤ C_f :=
      (by linarith : K_lhs_der + K_der_fin + K_der_tl ≤ K_lhs_der + K_der_fin + K_der_tl + 1).trans
        (le_max_right _ _)
    exact htot.trans (mul_le_mul_of_nonneg_right hle_cf (sq_nonneg ε))

end ForwardMain

/-! ### 4. Time-Reversal Regularity and Full Malhotra–Wiggins Splitting Synthesis -/

section TimeReversalSynthesis

/-- Preservation of `C²` smoothness and uniform first- and second-derivative bounds on `ℝ × U`
under time reversal `g_rev t x = -g (-t) x`. -/
theorem time_reversed_perturbation_bounds
    {U V : Set (ℝ × ℝ)} (hV_open : IsOpen V) (hUV : closure U ⊆ V)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g) :
    let g_rev : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun t x ↦ -g (-t) x
    ContDiffOn ℝ 2 (Function.uncurry g_rev) (Set.univ ×ˢ V) ∧
      (∀ t : ℝ, ∀ u ∈ U, ‖g_rev t u‖ ≤ M_g) ∧
      (∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g_rev) (t, u)‖ ≤ M_g) ∧
      (∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g_rev)) (t, u)‖ ≤ M_g) := by
  intro g_rev
  let S : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
    (-(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hS_norm : ‖S‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [one_mul, Prod.norm_def]
    simp only [S, ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', norm_neg]
    exact le_rfl
  have hS_maps : MapsTo S (Set.univ ×ˢ V) (Set.univ ×ˢ V) := fun _ hp ↦ ⟨trivial, hp.2⟩
  have hunc_eq : Function.uncurry g_rev = fun p ↦ -Function.uncurry g (S p) := by
    funext p
    rfl
  have hg_rev_smooth : ContDiffOn ℝ 2 (Function.uncurry g_rev) (Set.univ ×ˢ V) := by
    rw [hunc_eq]
    exact (hg_smooth.comp S.contDiff.contDiffOn hS_maps).neg
  have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
  have hdg_c1 : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry g)) (Set.univ ×ˢ V) :=
    hg_smooth.fderiv_of_isOpen hUV_open (by norm_num)
  have hfd1_eq : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ V,
      fderiv ℝ (Function.uncurry g_rev) p = -(fderiv ℝ (Function.uncurry g) (S p)).comp S := by
    intro p hp
    have hd_g : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (S p)) (S p) :=
      ((hg_smooth.differentiableOn (by norm_num) (S p) (hS_maps hp)).differentiableAt
        (hUV_open.mem_nhds (hS_maps hp))).hasFDerivAt
    have hd_comp : HasFDerivAt (Function.uncurry g_rev)
        (-(fderiv ℝ (Function.uncurry g) (S p)).comp S) p :=
      (hd_g.comp p S.hasFDerivAt).neg
    exact hd_comp.fderiv
  let postS : ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) :=
    -((ContinuousLinearMap.compSL (ℝ × (ℝ × ℝ)) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)
      (RingHom.id ℝ) (RingHom.id ℝ)).flip S)
  have hpostS_norm : ‖postS‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
    rw [one_mul]
    simp only [postS, neg_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compSL_apply,
      norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le L S).trans
      ((mul_le_mul_of_nonneg_left hS_norm (norm_nonneg L)).trans_eq (mul_one _))
  refine ⟨hg_rev_smooth, fun t u hu ↦ ?_, fun t u hu ↦ ?_, fun t u hu ↦ ?_⟩
  · dsimp only [g_rev]
    rw [norm_neg]
    exact hg_bd (-t) u hu
  · have hp_uv : (t, u) ∈ (Set.univ : Set ℝ) ×ˢ V := ⟨trivial, hUV (subset_closure hu)⟩
    rw [hfd1_eq (t, u) hp_uv, norm_neg]
    exact ((ContinuousLinearMap.opNorm_comp_le _ S).trans
      (mul_le_mul (hg_d1 (-t) u hu) hS_norm (norm_nonneg _) hMg)).trans_eq (mul_one M_g)
  · have hp_uv : (t, u) ∈ (Set.univ : Set ℝ) ×ˢ V := ⟨trivial, hUV (subset_closure hu)⟩
    have hev : fderiv ℝ (Function.uncurry g_rev) =ᶠ[𝓝 (t, u)]
        fun q ↦ postS (fderiv ℝ (Function.uncurry g) (S q)) := by
      filter_upwards [hUV_open.mem_nhds hp_uv] with q hq
      exact hfd1_eq q hq
    have hd_dg : HasFDerivAt (fderiv ℝ (Function.uncurry g))
        (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (S (t, u))) (S (t, u)) :=
      ((hdg_c1.differentiableOn (by norm_num) _ (hS_maps hp_uv)).differentiableAt
        (hUV_open.mem_nhds (hS_maps hp_uv))).hasFDerivAt
    have hd2 :=
      (postS.hasFDerivAt.comp (t, u) (hd_dg.comp (t, u) S.hasFDerivAt)).congr_of_eventuallyEq hev
    rw [hd2.fderiv]
    have h1 : ‖(fderiv ℝ (fderiv ℝ (Function.uncurry g)) (-t, u)).comp S‖ ≤ M_g :=
      ((ContinuousLinearMap.opNorm_comp_le _ S).trans
        (mul_le_mul (hg_d2 (-t) u hu) hS_norm (norm_nonneg _) hMg)).trans_eq (mul_one M_g)
    exact ((ContinuousLinearMap.opNorm_comp_le postS _).trans
      (mul_le_mul hpostS_norm h1 (norm_nonneg _) zero_le_one)).trans_eq (one_mul M_g)


end TimeReversalSynthesis

end Dynamics
