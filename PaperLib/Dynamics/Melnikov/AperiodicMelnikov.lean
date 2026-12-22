module

public import PaperLib.Dynamics.Melnikov.AperiodicSection

import PaperLib.Dynamics.Melnikov.EnergyCoupling
import PaperLib.Dynamics.Melnikov.HalfMelnikov
import PaperLib.Dynamics.Melnikov.HyperbolicAnchor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Aperiodic Planar Melnikov Theorem, Corollaries, and Sharpness

This module states the canonical Malhotra--Wiggins aperiodic planar Melnikov splitting theorem
for `C³` planar Hamiltonian systems under bounded `C²` nonautonomous perturbations, proves both
its simple-zero transversal homoclinic orbit corollary and its uniform-negativity manifold
separation corollary, and provides unmarked baseline and hypothesis-sharpness results under
standard Lean axioms.

## Main declarations

* `Dynamics.malhotraWiggins_aperiodic_melnikov_splitting`: canonical aperiodic Melnikov splitting
  theorem giving persistence of the hyperbolic saddle trajectory, primary unstable/stable
  cross-section sheets, and uniform `O(ε²)` estimates on both the splitting distance and its
  `t₀`-derivative.
* `Dynamics.aperiodic_melnikov_transversal_of_simpleZero`: corollary yielding a transversal zero
  `t_ε = t₀ + O(ε)` of the splitting distance and a global perturbed homoclinic orbit.
* `Dynamics.aperiodic_melnikov_separated_of_neg_sup`: corollary yielding uniform manifold
  separation `d_u ε t₀ < d_s ε t₀` when `aperiodicMelnikov u_h g t₀ ≤ -c < 0`.
* `Dynamics.aperiodicMelnikov_zero_perturbation`: vanishing of `aperiodicMelnikov` for `g = 0`.
* `Dynamics.isPlanarHyperbolicSaddle_quartic_saddle`: verification of
  `Dynamics.IsPlanarHyperbolicSaddle` for a quartic planar Hamiltonian.
* `Dynamics.melnikov_simple_zero_sharpness`: sharpness counterexamples for the simple-zero
  nondegeneracy condition and uniform negative supremum bound.

## References

* N. Malhotra and S. Wiggins, *Geometric structures, lobe dynamics, and Lagrangian transport in
  flows with aperiodic time-dependence, with applications to Rossby wave flow*, J. Nonlinear Sci.
  8 (1998), 401–456, Theorem 2.1.
* S. Wiggins, *Introduction to Applied Nonlinear Dynamical Systems and Chaos*, 2nd ed., Springer,
  2003, Ch. 28.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Dynamics

section AperiodicMelnikovSplitting

/-- **Aperiodic planar Melnikov splitting theorem**: for a `C³` planar Hamiltonian `H` on an open
neighborhood `V` of the closure of a bounded open set `U`, with a hyperbolic saddle `p₀` and a
nondegenerate homoclinic orbit `u_h` remaining with a `δ₀`-tube inside `U`, and a `C²`
time-dependent perturbation `g` uniformly bounded with its first two derivatives on `ℝ × U`, for
all sufficiently small `ε > 0` there exist a unique bounded perturbed hyperbolic saddle trajectory
`γ_ε ε` near `p₀` and signed normal cross-section splitting functions `d_u ε t₀` and `d_s ε t₀`
along `normalCrossSectionDir (TauCeti.stdSymplecticForm.hamiltonianVectorField H) u_h` whose
difference and `t₀`-derivative are uniformly `O(ε²)`-approximated by
`ε * aperiodicMelnikov u_h g t₀ / euclidNorm2D (X_H (u_h 0))` and its `t₀`-derivative. -/
theorem malhotraWiggins_aperiodic_melnikov_splitting
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : Metric.closedBall p₀ δ₀ ⊆ U)
    (hu_mem : ∀ t : ℝ, Metric.closedBall (u_h t) δ₀ ⊆ U)
    (hsaddle : IsPlanarHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀)
    (hhom : IsHomoclinicOrbit (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀ u_h)
    (hne : TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0) ≠ 0)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g) :
    ∃ ε₀ > 0, ∃ r₀ > 0, ∃ C > 0, ∃ C_dec > 0, ∃ α > 0,
      ∃ (γ_ε : ℝ → ℝ → ℝ × ℝ) (d_u d_s : ℝ → ℝ → ℝ), ∀ ε ∈ Set.Ioo 0 ε₀,
        IsPerturbedHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H) g
          p₀ r₀ C ε (γ_ε ε) ∧
        (∀ t₀ : ℝ, IsPrimaryUnstableCrossing
          (TauCeti.stdSymplecticForm.hamiltonianVectorField H) g u_h
          (normalCrossSectionDir (TauCeti.stdSymplecticForm.hamiltonianVectorField H) u_h)
          (γ_ε ε) r₀ C_dec α ε t₀ (d_u ε t₀)) ∧
        (∀ t₀ : ℝ, IsPrimaryStableCrossing
          (TauCeti.stdSymplecticForm.hamiltonianVectorField H) g u_h
          (normalCrossSectionDir (TauCeti.stdSymplecticForm.hamiltonianVectorField H) u_h)
          (γ_ε ε) r₀ C_dec α ε t₀ (d_s ε t₀)) ∧
        (∀ t₀ : ℝ,
          DifferentiableAt ℝ (fun τ ↦ d_u ε τ - d_s ε τ) t₀ ∧
          |d_u ε t₀ - d_s ε t₀ - ε * aperiodicMelnikov u_h g t₀ /
            euclidNorm2D (TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0))| ≤
            C * ε ^ 2 ∧
          |deriv (fun τ ↦ d_u ε τ - d_s ε τ) t₀ - ε * deriv (aperiodicMelnikov u_h g) t₀ /
            euclidNorm2D (TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0))| ≤
            C * ε ^ 2) := by
  let _ := hU_open
  let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
  let n₀ := normalCrossSectionDir X_H u_h
  let N₀ := euclidNorm2D (X_H (u_h 0))
  have hN₀ : 0 < N₀ := (euclidNorm2D_pos_iff (X_H (u_h 0))).2 hne
  obtain ⟨ε_anchor, hε_anchor, r₀_max, hr₀_max, C_γ, hCγ, γ_ε, _, hanchor⟩ :=
    exists_perturbedHyperbolicSaddle_anchor hU_bdd hV_open hUV hH hδ₀ hp₀_mem
      hsaddle hg_smooth hMg hg_bd hg_d1
  obtain ⟨ε_fwd, hε_fwd, C_fwd, hC_fwd, C_dec_fwd, hCdec_fwd, α_fwd, hα_fwd, d_s,
      _, hM_pos_int, hM_pos_diff, hfwd⟩ :=
    exists_forward_half_melnikov hU_bdd hV_open hUV hH hδ₀ hp₀_mem hu_mem
      hsaddle hhom hne hg_smooth hMg hg_bd hg_d1 hg_d2
      hε_anchor hr₀_max hCγ
      (fun ε hε ↦ (hanchor ε hε).1) (fun ε hε ↦ (hanchor ε hε).2.1)
      (fun ε hε ↦ (hanchor ε hε).2.2.2.1) (fun ε hε ↦ (hanchor ε hε).2.2.2.2.1)
  let H_rev : ℝ × ℝ → ℝ := fun x ↦ -H x
  let u_rev : ℝ → ℝ × ℝ := fun t ↦ u_h (-t)
  let g_rev : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun t x ↦ -g (-t) x
  let γ_rev : ℝ → ℝ → ℝ × ℝ := fun ε t ↦ γ_ε ε (-t)
  let X_rev := TauCeti.stdSymplecticForm.hamiltonianVectorField H_rev
  have hX_rev_eq : X_rev = fun x ↦ -X_H x := by
    funext x
    have hmul : H_rev = fun y ↦ (-1 : ℝ) * H y := by
      funext y
      dsimp only [H_rev]
      ring
    dsimp only [X_rev, X_H]
    rw [hmul, TauCeti.SymplecticForm.hamiltonianVectorField_const_mul, neg_one_smul]
  have hsaddle_rev : IsPlanarHyperbolicSaddle X_rev p₀ := by
    obtain ⟨hXp₀, hXdiff, e, lam₁, lam₂, hlam₁, hlam₂, hconj⟩ :=
      (isPlanarHyperbolicSaddle_iff _ _).1 hsaddle
    rw [isPlanarHyperbolicSaddle_iff]
    have hXrev_p₀ : X_rev p₀ = 0 := by
      rw [hX_rev_eq]
      dsimp only [X_H]
      rw [hXp₀, neg_zero]
    have hXrev_diff : DifferentiableAt ℝ X_rev p₀ := by
      rw [hX_rev_eq]
      exact hXdiff.neg
    refine ⟨hXrev_p₀, hXrev_diff, (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans e,
      -lam₂, -lam₁, neg_lt_zero.2 hlam₂, neg_pos.2 hlam₁, fun v ↦ ?_⟩
    have hfd_neg : fderiv ℝ X_rev p₀ = -fderiv ℝ X_H p₀ := by
      rw [hX_rev_eq]
      exact (hXdiff.hasFDerivAt.neg).fderiv
    rw [hfd_neg, neg_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodComm_apply, hconj (v.swap), Prod.fst_swap, Prod.snd_swap,
      ← map_neg e]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodComm_apply]
    congr 1
    ext
    · simp
    · simp
  have hhom_rev : IsHomoclinicOrbit X_rev p₀ u_rev := by
    rw [isHomoclinicOrbit_iff]
    refine ⟨fun t ↦ ?_, hhom.tendsto_atBot.comp tendsto_neg_atTop_atBot,
      hhom.tendsto_atTop.comp tendsto_neg_atBot_atTop, ?_⟩
    · have hd := (hhom.hasDerivAt (-t)).scomp t (hasDerivAt_id' t).neg
      refine hd.congr_deriv ?_
      rw [neg_one_smul, hX_rev_eq]
    · simpa only [u_rev, neg_zero] using hhom.at_zero_ne
  have hne_rev : X_rev (u_rev 0) ≠ 0 := by
    rw [hX_rev_eq]
    dsimp only [u_rev]
    rw [neg_zero]
    exact neg_ne_zero.2 hne
  obtain ⟨hg_rev_smooth, hg_rev_bd, hg_rev_d1, hg_rev_d2⟩ :=
    time_reversed_perturbation_bounds hV_open hUV hg_smooth hMg hg_bd hg_d1 hg_d2
  have hγ_rev_sol : ∀ ε ∈ Ioo 0 ε_anchor, ∀ t : ℝ,
      HasDerivAt (γ_rev ε) (X_rev (γ_rev ε t) + ε • g_rev t (γ_rev ε t)) t := by
    intro ε hε t
    have hd := ((hanchor ε hε).1 (-t)).scomp t (hasDerivAt_id' t).neg
    refine hd.congr_deriv ?_
    rw [neg_one_smul, hX_rev_eq]
    dsimp only [γ_rev, g_rev]
    rw [smul_neg, neg_add]
  have hγ_rev_bd : ∀ ε ∈ Ioo 0 ε_anchor, ∀ t : ℝ, ‖γ_rev ε t - p₀‖ ≤ C_γ * ε :=
    fun ε hε t ↦ (hanchor ε hε).2.1 (-t)
  have hγ_rev_d1 : ∀ ε ∈ Ioo 0 ε_anchor, ∀ t : ℝ,
      ‖X_rev (γ_rev ε t) + ε • g_rev t (γ_rev ε t)‖ ≤ C_γ * ε := by
    intro ε hε t
    rw [hX_rev_eq]
    dsimp only [γ_rev, g_rev]
    rw [smul_neg, ← neg_add, norm_neg]
    exact (hanchor ε hε).2.2.2.1 (-t)
  have hγ_rev_d2 : ∀ ε ∈ Ioo 0 ε_anchor, ∃ γ₂_r : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt (fun s ↦ X_rev (γ_rev ε s) + ε • g_rev s (γ_rev ε s)) (γ₂_r t) t) ∧
      (∀ t : ℝ, ‖γ₂_r t‖ ≤ C_γ * ε) := by
    intro ε hε
    obtain ⟨γ₂, hγ₂_d, hγ₂_b⟩ := (hanchor ε hε).2.2.2.2.1
    refine ⟨fun t ↦ γ₂ (-t), fun t ↦ ?_, fun t ↦ hγ₂_b (-t)⟩
    have hd := ((hγ₂_d (-t)).scomp t (hasDerivAt_id' t).neg).neg
    have hfun : (fun s : ℝ ↦ X_rev (γ_rev ε s) + ε • g_rev s (γ_rev ε s)) =
        fun s ↦ -(X_H (γ_ε ε (-s)) + ε • g (-s) (γ_ε ε (-s))) := by
      funext s
      rw [hX_rev_eq]
      dsimp only [γ_rev, g_rev]
      rw [smul_neg, neg_add]
    rw [hfun]
    exact hd.congr_deriv (by rw [neg_one_smul, neg_neg])
  obtain ⟨ε_rev, hε_rev, C_rev, hC_rev, C_dec_rev, hCdec_rev, α_rev, hα_rev, d_s_rev,
      _, hM_rev_int, hM_rev_diff, hrev⟩ :=
    exists_forward_half_melnikov hU_bdd hV_open hUV hH.neg hδ₀ hp₀_mem
      (fun t ↦ hu_mem (-t)) hsaddle_rev hhom_rev hne_rev
      hg_rev_smooth hMg hg_rev_bd hg_rev_d1 hg_rev_d2
      hε_anchor hr₀_max hCγ hγ_rev_sol hγ_rev_bd hγ_rev_d1 hγ_rev_d2
  let M_pos : ℝ → ℝ := fun τ ↦ ∫ s in Ici (0 : ℝ), fderiv ℝ H (u_h s) (g (s + τ) (u_h s))
  let M_rev : ℝ → ℝ := fun σ ↦
    ∫ s in Ici (0 : ℝ), fderiv ℝ H_rev (u_rev s) (g_rev (s + σ) (u_rev s))
  have hM_rev_integrand : ∀ τ s : ℝ,
      fderiv ℝ H_rev (u_rev s) (g_rev (s + (-τ)) (u_rev s)) =
        fderiv ℝ H (u_h (-s)) (g (-s + τ) (u_h (-s))) := by
    intro τ s
    have hH_neg_eq : H_rev = -H := rfl
    rw [hH_neg_eq, fderiv_neg]
    dsimp only [u_rev, g_rev]
    rw [neg_apply, map_neg, neg_neg, show -(s + -τ) = -s + τ by ring]
  have hM_full_eq : ∀ τ : ℝ, aperiodicMelnikov u_h g τ = M_rev (-τ) + M_pos τ := by
    intro τ
    have hH_diff_u : ∀ t : ℝ, DifferentiableAt ℝ H (u_h t) := fun t ↦
      (hH.differentiableOn (by norm_num) (u_h t)
        (hUV (subset_closure (hu_mem t (mem_closedBall_self hδ₀.le))))).differentiableAt
        (hV_open.mem_nhds (hUV (subset_closure (hu_mem t (mem_closedBall_self hδ₀.le)))))
    rw [aperiodicMelnikov_eq_fderiv_hamiltonian hhom.hasDerivAt hH_diff_u g τ]
    have h_neg_int : MeasureTheory.IntegrableOn
        (fun s ↦ fderiv ℝ H (u_h (-s)) (g (-s + τ) (u_h (-s)))) (Ici 0) :=
      (hM_rev_int (-τ)).congr_fun (fun s _ ↦ hM_rev_integrand τ s) measurableSet_Ici
    obtain ⟨_, hsp⟩ := integrable_and_integral_split_zero h_neg_int (hM_pos_int τ)
    rw [hsp]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
    exact (hM_rev_integrand τ s).symm
  have hM_full_deriv : ∀ t₀ : ℝ,
      deriv (aperiodicMelnikov u_h g) t₀ = -deriv M_rev (-t₀) + deriv M_pos t₀ := by
    intro t₀
    have hd1 : HasDerivAt (fun τ ↦ M_rev (-τ)) (-deriv M_rev (-t₀)) t₀ := by
      simpa only [Function.comp_def, neg_one_smul, smul_eq_mul, neg_one_mul] using
        ((hM_rev_diff (-t₀)).hasDerivAt.scomp t₀ (hasDerivAt_id' t₀).neg)
    have hd2 : HasDerivAt M_pos (deriv M_pos t₀) t₀ := (hM_pos_diff t₀).hasDerivAt
    have hd12 : HasDerivAt (fun τ ↦ M_rev (-τ) + M_pos τ)
        (-deriv M_rev (-t₀) + deriv M_pos t₀) t₀ := hd1.add hd2
    exact (hd12.congr_of_eventuallyEq (Eventually.of_forall hM_full_eq)).deriv
  have hN₀_rev : euclidNorm2D (X_rev (u_rev 0)) = N₀ := by
    rw [hX_rev_eq]
    dsimp only [u_rev, N₀]
    rw [neg_zero, euclidNorm2D_neg]
  have hn₀_rev : normalCrossSectionDir X_rev u_rev = -n₀ := by
    dsimp only [n₀]
    rw [normalCrossSectionDir_def, normalCrossSectionDir_def, hN₀_rev, hX_rev_eq]
    dsimp only [u_rev]
    rw [neg_zero]
    ext
    · simp only [Prod.smul_fst, Prod.fst_neg, Prod.snd_neg, smul_eq_mul, neg_neg]
      ring
    · simp only [Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
      ring
  let d_u : ℝ → ℝ → ℝ := fun ε t₀ ↦ -d_s_rev ε (-t₀)
  let C : ℝ := max C_γ ((C_fwd + C_rev) / N₀)
  have hC_pos : 0 < C := lt_of_lt_of_le hCγ (le_max_left _ _)
  let C_dec : ℝ := max C_dec_fwd C_dec_rev
  have hCdec_pos : 0 < C_dec := lt_of_lt_of_le hCdec_fwd (le_max_left _ _)
  let α : ℝ := min α_fwd α_rev
  have hα_pos : 0 < α := lt_min hα_fwd hα_rev
  let ε₀ : ℝ := min ε_anchor (min ε_fwd (min ε_rev (r₀_max / C_γ)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min hε_anchor (lt_min hε_fwd (lt_min hε_rev (div_pos hr₀_max hCγ)))
  refine ⟨ε₀, hε₀_pos, r₀_max, hr₀_max, C, hC_pos, C_dec, hCdec_pos, α, hα_pos,
    γ_ε, d_u, d_s, fun ε hε ↦ ?_⟩
  have hε_anc : ε ∈ Ioo 0 ε_anchor := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε_f : ε ∈ Ioo 0 ε_fwd :=
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_r : ε ∈ Ioo 0 ε_rev :=
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hCγ_r0 : C_γ * ε ≤ r₀_max := by
    have h1 : ε ≤ r₀_max / C_γ :=
      hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left h1 hCγ.le).trans_eq (mul_div_cancel₀ _ hCγ.ne')
  obtain ⟨hs_cross, hs_diff, hs_val, hs_der⟩ := hfwd ε hε_f
  obtain ⟨hr_cross, hr_diff, hr_val, hr_der⟩ := hrev ε hε_r
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsad_0 := (hanchor ε hε_anc).2.2.1 r₀_max le_rfl hCγ_r0
    rw [isPerturbedHyperbolicSaddle_iff] at hsad_0 ⊢
    exact ⟨hsad_0.1, fun t ↦ (hsad_0.2.1 t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le), hsad_0.2.2.1, hsad_0.2.2.2⟩
  · intro t₀
    rw [isPrimaryUnstableCrossing_iff]
    obtain ⟨ψ_r, hψr_ode, hψr_init, hψr_tube, hψr_dec⟩ :=
      (isPrimaryStableCrossing_iff _ _ _ _ _ _ _ _ _ _ _).1 (hr_cross (-t₀))
    refine ⟨fun t ↦ ψ_r (-t), fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht_r : -t ≥ -t₀ := neg_le_neg ht
      have hmaps : MapsTo (fun s : ℝ ↦ -s) (Iic t₀) (Ici (-t₀)) :=
        fun s hs ↦ neg_le_neg hs
      have hd := (hψr_ode (-t) ht_r).scomp t (hasDerivAt_id' t).neg.hasDerivWithinAt hmaps
      refine hd.congr_deriv ?_
      dsimp only
      have hx : TauCeti.stdSymplecticForm.hamiltonianVectorField H_rev (ψ_r (-t)) =
          -X_H (ψ_r (-t)) := congrFun hX_rev_eq (ψ_r (-t))
      dsimp only [H_rev, X_H] at hx
      simp only [hx, neg_one_smul, smul_neg, neg_add, neg_neg]
    · dsimp only
      have hn_eq : normalCrossSectionDir
          (TauCeti.stdSymplecticForm.hamiltonianVectorField H_rev) u_rev = -n₀ := hn₀_rev
      dsimp only [H_rev] at hn_eq
      rw [hψr_init, hn_eq]
      dsimp only [u_rev, d_u, n₀, X_H]
      rw [neg_zero, smul_neg, neg_smul]
    · have hb := hψr_tube (-t) (neg_le_neg ht)
      rwa [show -(-t - -t₀) = t - t₀ by ring] at hb
    · have hd := hψr_dec (-t) (neg_le_neg ht)
      dsimp only [γ_rev] at hd
      rw [neg_neg, show -α_rev * (-t - -t₀) = α_rev * (t - t₀) by ring] at hd
      have hexp_le : Real.exp (α_rev * (t - t₀)) ≤ Real.exp (α * (t - t₀)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right (min_le_right _ _) (sub_nonpos.2 ht))
      exact (hd.trans (mul_le_mul_of_nonneg_left hexp_le hCdec_rev.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · intro t₀
    rw [isPrimaryStableCrossing_iff]
    obtain ⟨ψ_s, h1, h2, h3, h4⟩ :=
      (isPrimaryStableCrossing_iff _ _ _ _ _ _ _ _ _ _ _).1 (hs_cross t₀)
    refine ⟨ψ_s, h1, h2, h3, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (-α_fwd * (t - t₀)) ≤ Real.exp (-α * (t - t₀)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (sub_nonneg.2 ht))
    exact ((h4 t ht).trans (mul_le_mul_of_nonneg_left hexp_le hCdec_fwd.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · intro t₀
    have hdu_has : HasDerivAt (d_u ε) (deriv (d_s_rev ε) (-t₀)) t₀ := by
      have hd := ((hr_diff (-t₀)).hasDerivAt.scomp t₀ (hasDerivAt_id' t₀).neg).neg
      exact hd.congr_deriv (by rw [neg_one_smul, neg_neg])
    have hdiff_has : HasDerivAt (fun τ ↦ d_u ε τ - d_s ε τ)
        (deriv (d_s_rev ε) (-t₀) - deriv (d_s ε) t₀) t₀ :=
      hdu_has.sub (hs_diff t₀).hasDerivAt
    refine ⟨hdiff_has.differentiableAt, ?_, ?_⟩
    · have hr_v := hr_val (-t₀)
      rw [hN₀_rev] at hr_v
      have hs_v := hs_val t₀
      have hnum : |N₀ * (d_u ε t₀ - d_s ε t₀) - ε * aperiodicMelnikov u_h g t₀| ≤
          (C_fwd + C_rev) * ε ^ 2 := by
        have hid : N₀ * (d_u ε t₀ - d_s ε t₀) - ε * aperiodicMelnikov u_h g t₀ =
            -(N₀ * d_s_rev ε (-t₀) + ε * M_rev (-t₀)) -
              (N₀ * d_s ε t₀ + ε * M_pos t₀) := by
          rw [hM_full_eq t₀]
          dsimp only [d_u]
          ring
        rw [hid]
        exact ((abs_sub _ _).trans (add_le_add ((abs_neg _).trans_le hr_v) hs_v)).trans_eq
          (by ring)
      have hdiv_eq : d_u ε t₀ - d_s ε t₀ - ε * aperiodicMelnikov u_h g t₀ / N₀ =
          (N₀ * (d_u ε t₀ - d_s ε t₀) - ε * aperiodicMelnikov u_h g t₀) / N₀ := by
        field_simp [hN₀.ne']
      rw [hdiv_eq, abs_div, abs_of_pos hN₀]
      calc |N₀ * (d_u ε t₀ - d_s ε t₀) - ε * aperiodicMelnikov u_h g t₀| / N₀
          ≤ ((C_fwd + C_rev) * ε ^ 2) / N₀ := div_le_div_of_nonneg_right hnum hN₀.le
        _ = ((C_fwd + C_rev) / N₀) * ε ^ 2 := by ring
        _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ε)
    · rw [hdiff_has.deriv, hM_full_deriv t₀]
      have hr_d := hr_der (-t₀)
      rw [hN₀_rev] at hr_d
      have hs_d := hs_der t₀
      have hnum : |N₀ * (deriv (d_s_rev ε) (-t₀) - deriv (d_s ε) t₀) -
          ε * (-deriv M_rev (-t₀) + deriv M_pos t₀)| ≤ (C_fwd + C_rev) * ε ^ 2 := by
        have hid : N₀ * (deriv (d_s_rev ε) (-t₀) - deriv (d_s ε) t₀) -
            ε * (-deriv M_rev (-t₀) + deriv M_pos t₀) =
            (N₀ * deriv (d_s_rev ε) (-t₀) + ε * deriv M_rev (-t₀)) -
              (N₀ * deriv (d_s ε) t₀ + ε * deriv M_pos t₀) := by ring
        rw [hid]
        exact ((abs_sub _ _).trans (add_le_add hr_d hs_d)).trans_eq (by ring)
      have hdiv_eq : deriv (d_s_rev ε) (-t₀) - deriv (d_s ε) t₀ -
          ε * (-deriv M_rev (-t₀) + deriv M_pos t₀) / N₀ =
          (N₀ * (deriv (d_s_rev ε) (-t₀) - deriv (d_s ε) t₀) -
            ε * (-deriv M_rev (-t₀) + deriv M_pos t₀)) / N₀ := by
        field_simp [hN₀.ne']
      rw [hdiv_eq, abs_div, abs_of_pos hN₀]
      calc |N₀ * (deriv (d_s_rev ε) (-t₀) - deriv (d_s ε) t₀) -
              ε * (-deriv M_rev (-t₀) + deriv M_pos t₀)| / N₀
          ≤ ((C_fwd + C_rev) * ε ^ 2) / N₀ := div_le_div_of_nonneg_right hnum hN₀.le
        _ = ((C_fwd + C_rev) / N₀) * ε ^ 2 := by ring
        _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ε)

/-- **Transversal homoclinic intersection from a simple zero of the aperiodic Melnikov function**:
if `aperiodicMelnikov u_h g` has a simple zero at `t₀` with continuous derivative at `t₀`, then
for all sufficiently small `ε > 0` there exists `t_ε` within `O(ε)` of `t₀` at which the primary
unstable and stable manifolds intersect transversely, yielding a global perturbed homoclinic orbit
asymptotic to `γ_ε ε` in both time directions. -/
theorem aperiodic_melnikov_transversal_of_simpleZero
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : Metric.closedBall p₀ δ₀ ⊆ U)
    (hu_mem : ∀ t : ℝ, Metric.closedBall (u_h t) δ₀ ⊆ U)
    (hsaddle : IsPlanarHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀)
    (hhom : IsHomoclinicOrbit (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀ u_h)
    (hne : TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0) ≠ 0)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {t₀ d : ℝ}
    (hM_zero : aperiodicMelnikov u_h g t₀ = 0)
    (hM_deriv : HasDerivAt (aperiodicMelnikov u_h g) d t₀) (hd : d ≠ 0)
    (hM_cont : ContinuousAt (deriv (aperiodicMelnikov u_h g)) t₀) :
    ∃ ε₁ > 0, ∃ r₀ > 0, ∃ C > 0, ∃ C_dec > 0, ∃ α > 0, ∃ C_t > 0,
      ∃ (γ_ε : ℝ → ℝ → ℝ × ℝ) (d_u d_s : ℝ → ℝ → ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
        IsPerturbedHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H) g
          p₀ r₀ C ε (γ_ε ε) ∧
        ∃ t_ε : ℝ, |t_ε - t₀| ≤ C_t * ε ∧
          d_u ε t_ε = d_s ε t_ε ∧
          deriv (fun τ ↦ d_u ε τ - d_s ε τ) t_ε ≠ 0 ∧
          ∃ ψ : ℝ → ℝ × ℝ,
            (∀ t : ℝ, HasDerivAt ψ
              (TauCeti.stdSymplecticForm.hamiltonianVectorField H (ψ t) + ε • g t (ψ t)) t) ∧
            ψ t_ε = u_h 0 + d_u ε t_ε •
              normalCrossSectionDir (TauCeti.stdSymplecticForm.hamiltonianVectorField H) u_h ∧
            (∀ t : ℝ, ‖ψ t - u_h (t - t_ε)‖ ≤ r₀) ∧
            (∀ t ≤ t_ε, ‖ψ t - γ_ε ε t‖ ≤ C_dec * Real.exp (α * (t - t_ε))) ∧
            (∀ t ≥ t_ε, ‖ψ t - γ_ε ε t‖ ≤ C_dec * Real.exp (-α * (t - t_ε))) := by
  let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
  let n₀ := normalCrossSectionDir X_H u_h
  let N₀ := euclidNorm2D (X_H (u_h 0))
  let M := aperiodicMelnikov u_h g
  have hN₀ : 0 < N₀ := (euclidNorm2D_pos_iff (X_H (u_h 0))).2 hne
  obtain ⟨ε₀, hε₀, r₀, hr₀, C, hC, C_dec, hC_dec, α, hα, γ_ε, d_u, d_s, hsplit⟩ :=
    malhotraWiggins_aperiodic_melnikov_splitting hU_open hU_bdd hV_open hUV hH hδ₀ hp₀_mem
      hu_mem hsaddle hhom hne hg_smooth hMg hg_bd hg_d1 hg_d2
  have h_slope := Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto_slope.1 hM_deriv) (|d| / 2)
    (half_pos (abs_pos.2 hd))
  obtain ⟨δ_d, hδ_d, hball_d⟩ := Metric.mem_nhdsWithin_iff.1 h_slope
  have hderiv_eq : deriv M t₀ = d := hM_deriv.deriv
  obtain ⟨δ_c, hδ_c, hball_c⟩ := Metric.continuousAt_iff.1 hM_cont (|d| / 2)
    (half_pos (abs_pos.2 hd))
  let δ : ℝ := min (δ_d / 2) (δ_c / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ_d) (half_pos hδ_c)
  have hM0 : M t₀ = 0 := hM_zero
  have h_lin_bd : ∀ u : ℝ, 0 < u → u ≤ δ →
      M (t₀ - u) * M (t₀ + u) < 0 ∧
      (|d| / 2) * u < min |M (t₀ - u)| |M (t₀ + u)| := by
    intro u hu hu_le
    have hplus : dist (slope M t₀ (t₀ + u)) d < |d| / 2 := by
      refine hball_d ⟨?_, by simp [hu.ne']⟩
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hu]
      exact hu_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_d))
    have hminus : dist (slope M t₀ (t₀ - u)) d < |d| / 2 := by
      refine hball_d ⟨?_, by simp [hu.ne']⟩
      rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu]
      exact hu_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_d))
    rw [slope_def_field, add_sub_cancel_left, hM0, sub_zero, Real.dist_eq, abs_lt] at hplus
    rw [slope_def_field, sub_sub_cancel_left, hM0, sub_zero, Real.dist_eq, abs_lt] at hminus
    rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
    · have hp_neg : M (t₀ + u) / u < d / 2 := by
        linarith only [hplus.2, abs_of_neg hd_neg]
      have hm_neg : M (t₀ - u) / (-u) < d / 2 := by
        linarith only [hminus.2, abs_of_neg hd_neg]
      have hp_lt : M (t₀ + u) < (d / 2) * u := (div_lt_iff₀ hu).1 hp_neg
      have hm_gt : (-d / 2) * u < M (t₀ - u) := by
        have h1 : -(d / 2) < M (t₀ - u) / u := by
          linarith only [hm_neg, show M (t₀ - u) / (-u) = -(M (t₀ - u) / u) by ring]
        exact ((lt_div_iff₀ hu).1 h1).trans_eq' (by ring)
      have hp_val_neg : M (t₀ + u) < 0 :=
        hp_lt.trans (mul_neg_of_neg_of_pos (by linarith only [hd_neg]) hu)
      have hm_val_pos : 0 < M (t₀ - u) :=
        (mul_pos (by linarith only [hd_neg]) hu).trans hm_gt
      have h_mag_p : (|d| / 2) * u < |M (t₀ + u)| := by
        rw [abs_of_neg hd_neg, abs_of_neg hp_val_neg]
        linarith only [hp_lt]
      have h_mag_m : (|d| / 2) * u < |M (t₀ - u)| := by
        rw [abs_of_neg hd_neg, abs_of_pos hm_val_pos]
        linarith only [hm_gt]
      exact ⟨mul_neg_of_pos_of_neg hm_val_pos hp_val_neg, lt_min h_mag_m h_mag_p⟩
    · have hp_pos : d / 2 < M (t₀ + u) / u := by
        linarith only [hplus.1, abs_of_pos hd_pos]
      have hm_pos : d / 2 < M (t₀ - u) / (-u) := by
        linarith only [hminus.1, abs_of_pos hd_pos]
      have hp_gt : (d / 2) * u < M (t₀ + u) := (lt_div_iff₀ hu).1 hp_pos
      have hm_lt : M (t₀ - u) < (-d / 2) * u := by
        have h1 : M (t₀ - u) / u < -(d / 2) := by
          linarith only [hm_pos, show M (t₀ - u) / (-u) = -(M (t₀ - u) / u) by ring]
        exact ((div_lt_iff₀ hu).1 h1).trans_eq (by ring)
      have hp_val_pos : 0 < M (t₀ + u) :=
        (mul_pos (by linarith only [hd_pos]) hu).trans hp_gt
      have hm_val_neg : M (t₀ - u) < 0 :=
        hm_lt.trans (mul_neg_of_neg_of_pos (by linarith only [hd_pos]) hu)
      have h_mag_p : (|d| / 2) * u < |M (t₀ + u)| := by
        rw [abs_of_pos hd_pos, abs_of_pos hp_val_pos]
        linarith only [hp_gt]
      have h_mag_m : (|d| / 2) * u < |M (t₀ - u)| := by
        rw [abs_of_pos hd_pos, abs_of_neg hm_val_neg]
        linarith only [hm_lt]
      exact ⟨mul_neg_of_neg_of_pos hm_val_neg hp_val_pos, lt_min h_mag_m h_mag_p⟩
  let C_t : ℝ := 4 * C * N₀ / |d| + 1
  have hC_t : 0 < C_t := by positivity
  let ε₁ : ℝ := min ε₀ (min (δ / C_t) (|d| / (4 * C * N₀ + 1)))
  have hε₁ : 0 < ε₁ :=
    lt_min hε₀ (lt_min (div_pos hδ hC_t) (div_pos (abs_pos.2 hd) (by positivity)))
  refine ⟨ε₁, hε₁, r₀, hr₀, C, hC, C_dec, hC_dec, α, hα, C_t, hC_t, γ_ε, d_u, d_s,
    fun ε hε ↦ ?_⟩
  have hε₀_mem : ε ∈ Set.Ioo 0 ε₀ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hsad, hu_cross, hs_cross, hdiff_bd⟩ := hsplit ε hε₀_mem
  refine ⟨hsad, ?_⟩
  let u : ℝ := C_t * ε
  have hu_pos : 0 < u := mul_pos hC_t hε.1
  have hu_le : u ≤ δ := by
    have h1 : ε < δ / C_t := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact ((mul_lt_mul_of_pos_left h1 hC_t).trans_eq (mul_div_cancel₀ _ hC_t.ne')).le
  obtain ⟨hM_opp, hM_mag⟩ := h_lin_bd u hu_pos hu_le
  have hstrict : C * ε ^ 2 < min |ε * M (t₀ - u) / N₀| |ε * M (t₀ + u) / N₀| := by
    have hlt : C < (|d| / (2 * N₀)) * C_t := by
      dsimp [C_t]
      rw [mul_add, show (|d| / (2 * N₀)) * (4 * C * N₀ / |d|) = 2 * C by
        field_simp [abs_pos.2 hd, hN₀.ne']
        ring]
      linarith only [div_pos (abs_pos.2 hd) (by positivity : 0 < 2 * N₀), hC]
    have h1 : C * ε ^ 2 < ε * ((|d| / 2) * u) / N₀ := by
      calc C * ε ^ 2 = (C * ε) * ε := by ring
        _ < (((|d| / (2 * N₀)) * C_t) * ε) * ε :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hε.1) hε.1
        _ = ε * ((|d| / 2) * u) / N₀ := by
            dsimp [u]
            ring
    have h2 : ε * ((|d| / 2) * u) / N₀ <
        min |ε * M (t₀ - u) / N₀| |ε * M (t₀ + u) / N₀| := by
      refine lt_min ?_ ?_
      · have hml := hM_mag.trans_le (min_le_left _ _)
        calc ε * ((|d| / 2) * u) / N₀
            < ε * |M (t₀ - u)| / N₀ :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hml hε.1) hN₀
          _ = |ε * M (t₀ - u) / N₀| := by
              rw [abs_div, abs_mul, abs_of_pos hε.1, abs_of_pos hN₀]
      · have hmr := hM_mag.trans_le (min_le_right _ _)
        calc ε * ((|d| / 2) * u) / N₀
            < ε * |M (t₀ + u)| / N₀ :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hmr hε.1) hN₀
          _ = |ε * M (t₀ + u) / N₀| := by
              rw [abs_div, abs_mul, abs_of_pos hε.1, abs_of_pos hN₀]
    exact h1.trans h2
  let Δ : ℝ → ℝ := fun τ ↦ d_u ε τ - d_s ε τ
  have hΔ_cont : ContinuousOn Δ (Icc (t₀ - u) (t₀ + u)) :=
    (continuous_iff_continuousAt.2 fun τ ↦ (hdiff_bd τ).1.continuousAt).continuousOn
  have hbd_m := (hdiff_bd (t₀ - u)).2.1
  have hbd_p := (hdiff_bd (t₀ + u)).2.1
  have h_opp_Δ : Δ (t₀ - u) * Δ (t₀ + u) < 0 := by
    have hm_lt := hstrict.trans_le (min_le_left _ _)
    have hp_lt := hstrict.trans_le (min_le_right _ _)
    rcases mul_neg_iff.1 hM_opp with ⟨hMa_pos, hMb_neg⟩ | ⟨hMa_neg, hMb_pos⟩
    · have ha_pos : 0 < ε * M (t₀ - u) / N₀ := div_pos (mul_pos hε.1 hMa_pos) hN₀
      have hb_neg : ε * M (t₀ + u) / N₀ < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε.1 hMb_neg) hN₀
      rw [abs_of_pos ha_pos] at hm_lt
      rw [abs_of_neg hb_neg] at hp_lt
      have hΔm : 0 < Δ (t₀ - u) := by linarith only [(abs_le.1 hbd_m).1, hm_lt]
      have hΔp : Δ (t₀ + u) < 0 := by linarith only [(abs_le.1 hbd_p).2, hp_lt]
      exact mul_neg_of_pos_of_neg hΔm hΔp
    · have ha_neg : ε * M (t₀ - u) / N₀ < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε.1 hMa_neg) hN₀
      have hb_pos : 0 < ε * M (t₀ + u) / N₀ := div_pos (mul_pos hε.1 hMb_pos) hN₀
      rw [abs_of_neg ha_neg] at hm_lt
      rw [abs_of_pos hb_pos] at hp_lt
      have hΔm : Δ (t₀ - u) < 0 := by linarith only [(abs_le.1 hbd_m).2, hm_lt]
      have hΔp : 0 < Δ (t₀ + u) := by linarith only [(abs_le.1 hbd_p).1, hp_lt]
      exact mul_neg_of_neg_of_pos hΔm hΔp
  obtain ⟨t_ε, ht_mem, ht_zero⟩ : ∃ t_ε ∈ Icc (t₀ - u) (t₀ + u), Δ t_ε = 0 := by
    rcases mul_neg_iff.1 h_opp_Δ with ⟨hm_pos, hp_neg⟩ | ⟨hm_neg, hp_pos⟩
    · exact intermediate_value_Icc' (by linarith only [hu_pos]) hΔ_cont ⟨hp_neg.le, hm_pos.le⟩
    · exact intermediate_value_Icc (by linarith only [hu_pos]) hΔ_cont ⟨hm_neg.le, hp_pos.le⟩
  have ht_dist : |t_ε - t₀| ≤ C_t * ε := by
    rw [abs_le]
    exact ⟨by linarith only [ht_mem.1], by linarith only [ht_mem.2]⟩
  have hdeq : d_u ε t_ε = d_s ε t_ε := sub_eq_zero.1 ht_zero
  have hderiv_ne : deriv Δ t_ε ≠ 0 := by
    have ht_ball : dist t_ε t₀ < δ_c := by
      rw [Real.dist_eq]
      have hle : |t_ε - t₀| ≤ δ_c / 2 := ht_dist.trans (hu_le.trans (min_le_right _ _))
      exact hle.trans_lt (half_lt_self hδ_c)
    have hM_near : |deriv M t_ε - d| < |d| / 2 := by
      have h1 : dist (deriv M t_ε) (deriv M t₀) < |d| / 2 := hball_c ht_ball
      rw [Real.dist_eq, hderiv_eq] at h1
      exact h1
    have hM_low : |d| / 2 < |deriv M t_ε| := by
      have htri := abs_sub_abs_le_abs_sub d (deriv M t_ε)
      rw [abs_sub_comm] at htri
      linarith only [hM_near, htri]
    have hder_bd := (hdiff_bd t_ε).2.2
    have hε_small : ε < |d| / (4 * C * N₀ + 1) :=
      hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hCε_lt : C * ε < |d| / (4 * N₀) := by
      have hden1 : 0 < 4 * C * N₀ + 1 := by positivity
      have hden2 : 0 < 4 * N₀ := by positivity
      have hd_pos : 0 < |d| := abs_pos.2 hd
      calc C * ε ≤ C * (|d| / (4 * C * N₀ + 1)) :=
            mul_le_mul_of_nonneg_left hε_small.le hC.le
        _ < |d| / (4 * N₀) := by
            rw [mul_div_assoc', div_lt_div_iff₀ hden1 hden2,
              show C * |d| * (4 * N₀) = |d| * (4 * C * N₀) by ring]
            exact mul_lt_mul_of_pos_left (lt_add_one (4 * C * N₀)) hd_pos
    have h_err_lt : C * ε ^ 2 < |ε * deriv M t_ε / N₀| := by
      have hd_pos : 0 < |d| := abs_pos.2 hd
      have h1 : C * ε ^ 2 < ε * (|d| / (4 * N₀)) := by
        calc C * ε ^ 2 = (C * ε) * ε := by ring
          _ < (|d| / (4 * N₀)) * ε := mul_lt_mul_of_pos_right hCε_lt hε.1
          _ = ε * (|d| / (4 * N₀)) := by ring
      have h2 : ε * (|d| / (4 * N₀)) < ε * (|d| / (2 * N₀)) := by
        refine mul_lt_mul_of_pos_left ?_ hε.1
        exact div_lt_div_of_pos_left hd_pos (by positivity) (by linarith only [hN₀])
      have h3 : ε * (|d| / (2 * N₀)) < |ε * deriv M t_ε / N₀| := by
        rw [abs_div, abs_mul, abs_of_pos hε.1, abs_of_pos hN₀]
        calc ε * (|d| / (2 * N₀)) = ε * (|d| / 2) / N₀ := by ring
          _ < ε * |deriv M t_ε| / N₀ :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hM_low hε.1) hN₀
      exact h1.trans (h2.trans h3)
    have h_tri := abs_sub_abs_le_abs_sub (ε * deriv M t_ε / N₀) (deriv Δ t_ε)
    rw [abs_sub_comm] at h_tri
    have hder_bd' : |deriv Δ t_ε - ε * deriv M t_ε / N₀| ≤ C * ε ^ 2 := hder_bd
    have hpos : 0 < |deriv Δ t_ε| := by linarith only [hder_bd', h_err_lt, h_tri]
    exact abs_pos.1 hpos
  obtain ⟨ψ, hψ_sol, hψ_sec, hψ_tube, hψ_dec_u, hψ_dec_s⟩ :=
    exists_perturbedHomoclinic_of_crossing_eq (hu_cross t_ε) (hdeq ▸ hs_cross t_ε)
  exact ⟨t_ε, ht_dist, hdeq, hderiv_ne, ψ, hψ_sol, hψ_sec, hψ_tube, hψ_dec_u, hψ_dec_s⟩

/-- **Uniform manifold separation from a uniform negative Melnikov bound**: if
`aperiodicMelnikov u_h g t₀ ≤ -c` uniformly in `t₀` for some `c > 0`, then for all sufficiently
small `ε > 0`, the primary unstable and stable manifold offsets satisfy `d_u ε t₀ < d_s ε t₀`
(and hence `d_u ε t₀ ≠ d_s ε t₀`) for every `t₀ ∈ ℝ`. -/
theorem aperiodic_melnikov_separated_of_neg_sup
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : Metric.closedBall p₀ δ₀ ⊆ U)
    (hu_mem : ∀ t : ℝ, Metric.closedBall (u_h t) δ₀ ⊆ U)
    (hsaddle : IsPlanarHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀)
    (hhom : IsHomoclinicOrbit (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀ u_h)
    (hne : TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0) ≠ 0)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    (hM_sup : ∃ c > 0, ∀ t₀ : ℝ, aperiodicMelnikov u_h g t₀ ≤ -c) :
    ∃ ε₁ > 0, ∃ r₀ > 0, ∃ C > 0, ∃ C_dec > 0, ∃ α > 0,
      ∃ (γ_ε : ℝ → ℝ → ℝ × ℝ) (d_u d_s : ℝ → ℝ → ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
        IsPerturbedHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H) g
          p₀ r₀ C ε (γ_ε ε) ∧
        (∀ t₀ : ℝ, IsPrimaryUnstableCrossing
          (TauCeti.stdSymplecticForm.hamiltonianVectorField H) g u_h
          (normalCrossSectionDir (TauCeti.stdSymplecticForm.hamiltonianVectorField H) u_h)
          (γ_ε ε) r₀ C_dec α ε t₀ (d_u ε t₀)) ∧
        (∀ t₀ : ℝ, IsPrimaryStableCrossing
          (TauCeti.stdSymplecticForm.hamiltonianVectorField H) g u_h
          (normalCrossSectionDir (TauCeti.stdSymplecticForm.hamiltonianVectorField H) u_h)
          (γ_ε ε) r₀ C_dec α ε t₀ (d_s ε t₀)) ∧
        (∀ t₀ : ℝ, d_u ε t₀ < d_s ε t₀ ∧ d_u ε t₀ ≠ d_s ε t₀) := by
  let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
  let N₀ := euclidNorm2D (X_H (u_h 0))
  have hN₀ : 0 < N₀ := (euclidNorm2D_pos_iff (X_H (u_h 0))).2 hne
  obtain ⟨ε₀, hε₀, r₀, hr₀, C, hC, C_dec, hC_dec, α, hα, γ_ε, d_u, d_s, hsplit⟩ :=
    malhotraWiggins_aperiodic_melnikov_splitting hU_open hU_bdd hV_open hUV hH hδ₀ hp₀_mem
      hu_mem hsaddle hhom hne hg_smooth hMg hg_bd hg_d1 hg_d2
  obtain ⟨c, hc, hM_neg⟩ := hM_sup
  let ε₁ : ℝ := min ε₀ (c / (2 * C * N₀))
  have hε₁ : 0 < ε₁ := lt_min hε₀ (div_pos hc (by positivity))
  refine ⟨ε₁, hε₁, r₀, hr₀, C, hC, C_dec, hC_dec, α, hα, γ_ε, d_u, d_s, fun ε hε ↦ ?_⟩
  obtain ⟨hsad, hu_cross, hs_cross, hdiff_bd⟩ :=
    hsplit ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  refine ⟨hsad, hu_cross, hs_cross, fun t₀ ↦ ?_⟩
  have hbd := (abs_le.1 (hdiff_bd t₀).2.1).2
  have hM_le : ε * aperiodicMelnikov u_h g t₀ / N₀ ≤ -(ε * c / N₀) := by
    have h1 : ε * aperiodicMelnikov u_h g t₀ ≤ ε * (-c) :=
      mul_le_mul_of_nonneg_left (hM_neg t₀) hε.1.le
    calc ε * aperiodicMelnikov u_h g t₀ / N₀
        ≤ ε * (-c) / N₀ := div_le_div_of_nonneg_right h1 hN₀.le
      _ = -(ε * c / N₀) := by ring
  have hCε_lt : C * ε ^ 2 < ε * c / (2 * N₀) := by
    have h1 : ε < c / (2 * C * N₀) := hε.2.trans_le (min_le_right _ _)
    have h2 : C * ε < c / (2 * N₀) := by
      calc C * ε < C * (c / (2 * C * N₀)) := mul_lt_mul_of_pos_left h1 hC
        _ = c / (2 * N₀) := by field_simp [hC.ne', hN₀.ne']
    calc C * ε ^ 2 = (C * ε) * ε := by ring
      _ < (c / (2 * N₀)) * ε := mul_lt_mul_of_pos_right h2 hε.1
      _ = ε * c / (2 * N₀) := by ring
  have hsub_lt : d_u ε t₀ - d_s ε t₀ < 0 := by
    have hε_pos : 0 < ε := hε.1
    have hpos : 0 < ε * c / (2 * N₀) := by positivity
    linarith [show -(ε * c / N₀) + ε * c / (2 * N₀) = -(ε * c / (2 * N₀)) by ring]
  exact ⟨sub_lt_zero.1 hsub_lt, (sub_lt_zero.1 hsub_lt).ne⟩

end AperiodicMelnikovSplitting

section UnmarkedStandardAxiomsResults

open scoped InnerProductSpace

/-- For a vanishing perturbation `g = 0`, the aperiodic Melnikov integral vanishes identically. -/
theorem aperiodicMelnikov_zero_perturbation (u_h : ℝ → ℝ × ℝ) (t₀ : ℝ) :
    aperiodicMelnikov u_h 0 t₀ = 0 := by
  rw [aperiodicMelnikov_def]
  simp

private lemma hasFDerivAt_quarticH (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) ^ 2 / 4 + w.1 * w.2)
      ((innerSL ℝ (z.1 * (z.1 ^ 2 + z.2 ^ 2) + z.2)).coprod
        (innerSL ℝ (z.2 * (z.1 ^ 2 + z.2 ^ 2) + z.1))) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hsq : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 ^ 2 + w.2 ^ 2)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert (h1.pow 2).add (h2.pow 2) using 1
    ext
    · simp [two_mul]
    · simp [two_mul]
  have hq : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) ^ 2 / 4)
      ((z.1 * (z.1 ^ 2 + z.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (z.2 * (z.1 ^ 2 + z.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert ((hsq.pow 2).const_mul (4⁻¹ : ℝ)) using 1
    · funext w
      ring
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
  have hprod : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 * w.2)
      (z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert h1.mul h2 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  convert hq.add hprod using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.coprod_apply, coe_innerSL_apply, RCLike.inner_apply,
    conj_trivial, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Concrete nonlinear planar Hamiltonian saddle witness: the quartic Hamiltonian
`H(x, y) = (x² + y²)² / 4 + x y` induces a hyperbolic saddle at `(0, 0)` with eigenvalues `-1`
and `1`. -/
theorem isPlanarHyperbolicSaddle_quartic_saddle :
    IsPlanarHyperbolicSaddle
      (TauCeti.stdSymplecticForm.hamiltonianVectorField
        (fun z : ℝ × ℝ ↦ (z.1 ^ 2 + z.2 ^ 2) ^ 2 / 4 + z.1 * z.2))
      (0, 0) := by
  let H : ℝ × ℝ → ℝ := fun z ↦ (z.1 ^ 2 + z.2 ^ 2) ^ 2 / 4 + z.1 * z.2
  let X := TauCeti.stdSymplecticForm.hamiltonianVectorField H
  have hX_eq : X = fun z : ℝ × ℝ ↦
      (z.2 * (z.1 ^ 2 + z.2 ^ 2) + z.1, -(z.1 * (z.1 ^ 2 + z.2 ^ 2) + z.2)) := by
    funext z
    exact TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_quarticH z)
  have h0 : X (0, 0) = 0 := by
    rw [hX_eq]
    simp
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasFDerivAt X L (0, 0) := by
    rw [hX_eq]
    have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    have hsq : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2)
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
      convert (h1.pow 2).add (h2.pow 2) using 1
      ext
      · simp
      · simp
    have hcub1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 * (z.1 ^ 2 + z.2 ^ 2) + z.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      convert (h2.mul hsq).add h1 using 1
      ext
      · simp
      · simp
    have hcub2 : HasFDerivAt (fun z : ℝ × ℝ ↦ -(z.1 * (z.1 ^ 2 + z.2 ^ 2) + z.2))
        (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      convert ((h1.mul hsq).add h2).neg using 1
      ext
      · simp
      · simp
    exact hcub1.prodMk hcub2
  rw [isPlanarHyperbolicSaddle_iff]
  refine ⟨h0, hL.differentiableAt, ContinuousLinearEquiv.prodComm ℝ ℝ ℝ, -1, 1,
    by norm_num, by norm_num, fun v ↦ ?_⟩
  rw [hL.fderiv]
  ext
  · simp [L]
  · simp [L]

/-- Sharpness of the nondegeneracy and uniform negativity hypotheses in Melnikov splitting:
(1) the smooth function `M₁(t₀) = t₀²` has a degenerate zero `M₁(0) = 0`, `M₁'(0) = 0`, yet
for every `ε > 0` the `O(ε²)`-shifted splitting `ε * M₁(t₀) + ε²` stays strictly positive for
all `t₀`.
(2) the smooth strictly negative function `M₂(t₀) = -exp(-t₀²)` satisfies `M₂(t₀) < 0` for all
`t₀`, yet for every `ε > 0` there exists `t₀` such that `ε * M₂(t₀) + ε² > 0`. -/
theorem melnikov_simple_zero_sharpness :
    let M₁ : ℝ → ℝ := fun t₀ ↦ t₀ ^ 2
    let M₂ : ℝ → ℝ := fun t₀ ↦ -Real.exp (-(t₀ ^ 2))
    ContDiff ℝ (⊤ : ℕ∞) M₁ ∧
    M₁ 0 = 0 ∧
    HasDerivAt M₁ 0 0 ∧
    (∀ ε : ℝ, 0 < ε → ∀ t₀ : ℝ, 0 < ε * M₁ t₀ + ε ^ 2) ∧
    ContDiff ℝ (⊤ : ℕ∞) M₂ ∧
    (∀ t₀ : ℝ, M₂ t₀ < 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < ε * M₂ t₀ + ε ^ 2) := by
  intro M₁ M₂
  refine ⟨contDiff_id.pow 2, by simp [M₁], ?_, ?_, ((contDiff_id.pow 2).neg.exp).neg, ?_, ?_⟩
  · simpa [M₁] using hasDerivAt_pow 2 (0 : ℝ)
  · intro ε hε t₀
    exact add_pos_of_nonneg_of_pos (mul_nonneg hε.le (sq_nonneg t₀)) (sq_pos_of_pos hε)
  · intro t₀
    exact neg_lt_zero.2 (Real.exp_pos _)
  · intro ε hε
    let t₀ : ℝ := Real.sqrt (max 0 (1 - Real.log ε))
    have h_sq : t₀ ^ 2 = max 0 (1 - Real.log ε) :=
      Real.sq_sqrt (le_max_left 0 (1 - Real.log ε))
    have h_lt : -(t₀ ^ 2) < Real.log ε := by
      have h1 : 1 - Real.log ε ≤ t₀ ^ 2 := h_sq ▸ le_max_right 0 (1 - Real.log ε)
      linarith only [h1]
    have hexp_lt : Real.exp (-(t₀ ^ 2)) < ε := by
      calc Real.exp (-(t₀ ^ 2)) < Real.exp (Real.log ε) := Real.exp_lt_exp.2 h_lt
        _ = ε := Real.exp_log hε
    refine ⟨t₀, ?_⟩
    dsimp [M₂]
    have h_mul : ε * Real.exp (-(t₀ ^ 2)) < ε ^ 2 :=
      calc ε * Real.exp (-(t₀ ^ 2)) < ε * ε := mul_lt_mul_of_pos_left hexp_lt hε
        _ = ε ^ 2 := (sq ε).symm
    linarith only [h_mul]

end UnmarkedStandardAxiomsResults

end Dynamics
