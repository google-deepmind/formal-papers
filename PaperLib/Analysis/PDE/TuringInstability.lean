module

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Two-Species Reaction-Diffusion Systems, Planar Repelling Instability, and Turing Instability

Domain-agnostic infrastructure for planar repelling ODE equilibria and two-species reaction-
diffusion systems on `EuclideanSpace ℝ (Fin N)`: planar repelling instability (`0 < M.trace` and
`0 < M.det`), `IsTwoSpeciesRDSol` and ODE-PDE bridges, Euclidean and zero-flux cosine eigenmodes,
branchless complex dispersion roots `csqrtReal` / `dispersionRootPlus` / `dispersionRootMinus`,
cosine-mode reduction of `IsLinearizedComplexRDSol`, and Turing's instability theorem
`isTuringUnstable_iff` with unstable wavenumber band `Set.Ioo (turingK1 M d) (turingK2 M d)`.

## Main declarations
* `ODE`: `not_isLyapunovStable_of_hasFDerivAt_trace_pos_det_pos`,
  `not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos`.
* `TauCeti.PDE` (PDE & eigenmodes): `IsTwoSpeciesRDSol`, `isTwoSpeciesRDSol_iff`,
  `IsTwoSpeciesRDSol.mono`, `laplacian_euclideanSpace_fin_one_eq_deriv_deriv`,
  `isTwoSpeciesRDSol_const_space_iff`, `isTwoSpeciesRDSol_const_iff`, `contDiff_cos_inner`,
  `laplacian_cos_inner`, `norm_sq_single_fin_one`, `norm_sq_fin_two`, `neumannCosMode`,
  `contDiff_neumannCosMode`, `deriv_neumannCosMode_zero`, `deriv_neumannCosMode_self`,
  `deriv_deriv_neumannCosMode`, `neumannCosMode_neumann_eigenpair`.
* `TauCeti.PDE` (dispersion & linearized PDE): `dispersionAlpha`, `dispersionBeta`,
  `IsDispersionRoot`, `isDispersionRoot_iff_charpoly`, `isDispersionRoot_iff_det_eq_zero`,
  `csqrtReal`, `csqrtReal_sq`, `dispersionDisc`, `dispersionRootPlus`, `dispersionRootMinus`,
  `isDispersionRoot_iff_eq_roots`, `dispersionRootMinus_re_le_dispersionRootPlus_re`,
  `exists_isDispersionRoot_re_pos_iff`, `IsLinearizedComplexRDSol`,
  `isLinearizedComplexRDSol_cos_mode_iff`, `exists_ne_zero_isLinearizedComplexRDSol_cos_mode_iff`.
* `TauCeti.PDE` (Turing instability & witnesses): `IsTuringUnstable`, `dispersionBeta_at_min`,
  `dispersionBeta_ge_min`, `isTuringUnstable_iff`, `turingK1Sq`, `turingK2Sq`, `turingK1`,
  `turingK2`, `turingK1_pos`, `turingK1_lt_turingK2`,
  `dispersionRootPlus_re_pos_iff_dispersionBeta_neg_of_isTuringUnstable`,
  `dispersionBeta_sq_neg_iff_mem_Ioo_turingK`, `dispersionRootPlus_re_pos_iff_mem_Ioo_turingK`,
  `dispersionRootPlus_im_eq_zero_of_mem_Ioo_turingK`, `not_isTuringUnstable_one`,
  `IsTuringUnstable.diag_mul_neg`, `IsTuringUnstable.offDiag_mul_neg`,
  `IsTuringUnstable.pos_and_one_lt_of_neg`, `IsTuringUnstable.exists_growing_cos_mode`,
  `IsTuringUnstable.exists_isLinearizedComplexRDSol_tendsto_atTop`, `activatorInhibitorMatrix`,
  `isTuringUnstable_activatorInhibitorMatrix_ten`,
  `not_isTuringUnstable_activatorInhibitorMatrix_one`, `not_isTuringUnstable_of_offDiag_eq_zero`,
  `repellingSpiralMatrix`, `not_isLyapunovStable_repellingSpiralMatrix`.
-/

@[expose] public section

open Filter Gradient InnerProductSpace Laplacian Matrix Metric Polynomial Set
open scoped ContDiff NNReal RealInnerProductSpace Topology

/-! ### 1. Planar Repelling Equilibrium Instability -/
namespace ODE
section PlanarRepelling
private def repellingQuadForm (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  M.det * (p.1 ^ 2 + p.2 ^ 2) + (M 1 1 * p.1 - M 0 1 * p.2) ^ 2 + (-M 1 0 * p.1 + M 0 0 * p.2) ^ 2

private lemma prod_norm_sq_bounds (p : ℝ × ℝ) :
    ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
    rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  · have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _; have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
    nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2, norm_nonneg p]

private lemma repellingQuadForm_bounds {M : Matrix (Fin 2) (Fin 2) ℝ} (p : ℝ × ℝ) :
    M.det * (p.1 ^ 2 + p.2 ^ 2) ≤ repellingQuadForm M p ∧ repellingQuadForm M p ≤
      (M.det + M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
  refine ⟨by dsimp [repellingQuadForm]; nlinarith [sq_nonneg (M 1 1 * p.1 - M 0 1 * p.2),
    sq_nonneg (-M 1 0 * p.1 + M 0 0 * p.2)], ?_⟩
  have hsq : (M 1 1 * p.1 - M 0 1 * p.2) ^ 2 + (-M 1 0 * p.1 + M 0 0 * p.2) ^ 2 +
      (M 0 1 * p.1 + M 1 1 * p.2) ^ 2 + (M 0 0 * p.1 + M 1 0 * p.2) ^ 2 =
      (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
  dsimp [repellingQuadForm]
  nlinarith [sq_nonneg (M 0 1 * p.1 + M 1 1 * p.2), sq_nonneg (M 0 0 * p.1 + M 1 0 * p.2)]

private lemma hasDerivWithinAt_repellingQuadForm (M : Matrix (Fin 2) (Fin 2) ℝ)
    {y : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hy : HasDerivWithinAt y v (Ici t) t) :
    let q₀₀ := M.det + M 1 1 ^ 2 + M 1 0 ^ 2; let q₀₁ := -(M 0 1 * M 1 1 + M 0 0 * M 1 0)
    let q₁₁ := M.det + M 0 1 ^ 2 + M 0 0 ^ 2
    HasDerivWithinAt (fun s ↦ repellingQuadForm M (y s))
      (2 * ((q₀₀ * (y t).1 + q₀₁ * (y t).2) * v.1 + (q₀₁ * (y t).1 + q₁₁ * (y t).2) * v.2))
      (Ici t) t := by
  intro q₀₀ q₀₁ q₁₁
  have h1 : HasDerivWithinAt (fun s ↦ (y s).1) v.1 (Ici t) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hy
  have h2 : HasDerivWithinAt (fun s ↦ (y s).2) v.2 (Ici t) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hy
  have heq : (fun s ↦ repellingQuadForm M (y s)) = fun s ↦
      q₀₀ * ((y s).1 * (y s).1) + 2 * q₀₁ * ((y s).1 * (y s).2) + q₁₁ * ((y s).2 * (y s).2) := by
    funext s; dsimp [repellingQuadForm, q₀₀, q₀₁, q₁₁]; ring
  rw [heq]; exact ((((h1.fun_mul h1).const_mul q₀₀).add ((h1.fun_mul h2).const_mul (2 * q₀₁))).add
    ((h2.fun_mul h2).const_mul q₁₁)).congr_deriv (by ring)

private lemma bilinear_remainder_lower (q₀₀ q₀₁ q₁₁ : ℝ) (p r : ℝ × ℝ) :
    -(2 * (|q₀₀| + 2 * |q₀₁| + |q₁₁| + 1) * ‖p‖ * ‖r‖) ≤
      2 * (q₀₀ * (p.1 * r.1) + q₀₁ * (p.2 * r.1) + q₀₁ * (p.1 * r.2) + q₁₁ * (p.2 * r.2)) := by
  have ht : ∀ a b c : ℝ, |a| ≤ ‖p‖ → |c| ≤ ‖r‖ → -(|b| * ‖p‖ * ‖r‖) ≤ b * (a * c) :=
    fun a b c ha hc ↦ by
      have habs : |b * (a * c)| ≤ |b| * ‖p‖ * ‖r‖ := by
        rw [abs_mul, abs_mul]; nlinarith [mul_le_mul ha hc (abs_nonneg c) (norm_nonneg p),
          abs_nonneg b]
      exact (abs_le.mp habs).1
  nlinarith [ht p.1 q₀₀ r.1 (le_max_left _ _) (le_max_left _ _),
    ht p.2 q₀₁ r.1 (le_max_right _ _) (le_max_left _ _),
    ht p.1 q₀₁ r.2 (le_max_left _ _) (le_max_right _ _),
    ht p.2 q₁₁ r.2 (le_max_right _ _) (le_max_right _ _), norm_nonneg p, norm_nonneg r]

/-- **Planar Repelling Equilibrium Instability (locally Lipschitz form)**: if `f x₀ = 0`,
`HasFDerivAt f (ODE.prodMatrixCLM M) x₀`, and `f` is locally Lipschitz near `x₀` with
`0 < M.trace` and `0 < M.det`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_hasFDerivAt_trace_pos_det_pos {f : ℝ × ℝ → ℝ × ℝ}
    {x₀ : ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ} (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (htr : 0 < M.trace) (hdet : 0 < M.det) : ¬ IsLyapunovStable f x₀ := by
  intro hstab; let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ f (p + x₀); have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg' : HasFDerivAt g (prodMatrixCLM M) 0 := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (show HasFDerivAt f (prodMatrixCLM M) ((0 : ℝ × ℝ) + x₀) by simpa using hf').comp
        (0 : ℝ × ℝ) ((hasFDerivAt_id (0 : ℝ × ℝ)).add_const x₀)
  obtain ⟨U, hU, K, hK⟩ := hlip
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp
    ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 ((0 : ℝ × ℝ) + x₀) by simpa using hU))
  have hg_lip : LipschitzOnWith K g (ball 0 R) := by
    simpa only [mul_one, Function.comp_def] using
      (hK.comp (isometry_add_right x₀).lipschitzWith.lipschitzOnWith
        (Set.mapsTo_preimage _ _)).mono hR_sub
  let C : ℝ := M.det + M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  let γ : ℝ := M.det * M.trace; have hγ : 0 < γ := mul_pos hdet htr
  let q₀₀ : ℝ := M.det + M 1 1 ^ 2 + M 1 0 ^ 2; let q₀₁ : ℝ := -(M 0 1 * M 1 1 + M 0 0 * M 1 0)
  let q₁₁ : ℝ := M.det + M 0 1 ^ 2 + M 0 0 ^ 2
  let B : ℝ := |q₀₀| + 2 * |q₀₁| + |q₁₁| + 1; have hB : 0 < B := by dsimp [B]; positivity
  let η : ℝ := γ / (2 * B)
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hg'.isLittleO) (by positivity : 0 < η))
  let ε : ℝ := min (ρ / 2) (R / 2); have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hδ_stab⟩ := (isLyapunovStable_iff.mp hstab).2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2); have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  have hy₀_norm : ‖((s, 0) : ℝ × ℝ)‖ = s := by
    change max |s| |(0 : ℝ)| = s; rw [abs_of_pos hs, abs_zero, max_eq_left hs.le]
  obtain ⟨y, hy_sol, hy_ball⟩ := exists_globalForwardODESol_of_compact_trap
    isOpen_ball (fun z hz ↦ ⟨K, ball 0 R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hg_lip⟩) (isCompact_closedBall 0 ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [mem_closedBall_zero_iff, hy₀_norm]; exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT z hz t ht ↦ by
      have hz_sh : IsLocalForwardODESol f univ (z 0 + x₀) T (fun r ↦ z r + x₀) :=
        isLocalForwardODESol_iff.mpr ⟨hT, rfl, fun _ _ ↦ mem_univ _,
          fun r hr ↦ ((isLocalForwardODESol_iff.mp hz).2.2.2 r hr).add_const x₀⟩
      have hlt := hδ_stab T hT (fun r ↦ z r + x₀) hz_sh (by
        rw [add_sub_cancel_right, hz.apply_zero, hy₀_norm]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [add_sub_cancel_right] at hlt; exact mem_closedBall_zero_iff.mpr hlt.le)
  let V : ℝ → ℝ := fun t ↦ repellingQuadForm M (y t)
  let μ : ℝ := γ / C; have hμ : 0 < μ := div_pos hγ hC
  have hV_cont : ContinuousOn (fun t ↦ -V t) (Ici 0) :=
    ((show Continuous fun p : ℝ × ℝ ↦ repellingQuadForm M p by
      simp only [repellingQuadForm]; fun_prop).comp_continuousOn hy_sol.continuousOn).neg
  have hV_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt (fun r ↦ -V r)
      (-(2 * ((q₀₀ * (y t).1 + q₀₁ * (y t).2) * (g (y t)).1 +
        (q₀₁ * (y t).1 + q₁₁ * (y t).2) * (g (y t)).2))) (Ici t) t :=
    fun t ht ↦ (hasDerivWithinAt_repellingQuadForm M (hy_sol.hasDerivWithinAt_Ici ht)).neg
  have hV_ineq : ∀ t ∈ Ici 0,
      -(2 * ((q₀₀ * (y t).1 + q₀₁ * (y t).2) * (g (y t)).1 +
        (q₀₁ * (y t).1 + q₁₁ * (y t).2) * (g (y t)).2)) ≤ -(-μ) * (-V t) := fun t ht ↦ by
    let r : ℝ × ℝ := g (y t) - prodMatrixCLM M (y t)
    have hr_le : ‖r‖ ≤ η * ‖y t‖ := by
      simpa only [hg0, sub_zero, r] using hρ_ball (y := y t) (by
        simpa [dist_eq_norm] using (mem_closedBall_zero_iff.mp (hy_ball t ht)).trans_lt hε_ρ)
    have hlin : 2 * ((q₀₀ * (y t).1 + q₀₁ * (y t).2) * (prodMatrixCLM M (y t)).1 +
        (q₀₁ * (y t).1 + q₁₁ * (y t).2) * (prodMatrixCLM M (y t)).2) =
        2 * γ * ((y t).1 ^ 2 + (y t).2 ^ 2) := by
      simp only [prodMatrixCLM_apply, q₀₀, q₀₁, q₁₁, γ, Matrix.det_fin_two, Matrix.trace_fin_two]
      ring
    have hsplit : 2 * ((q₀₀ * (y t).1 + q₀₁ * (y t).2) * (g (y t)).1 +
        (q₀₁ * (y t).1 + q₁₁ * (y t).2) * (g (y t)).2) = 2 * γ * ((y t).1 ^ 2 + (y t).2 ^ 2) +
          2 * (q₀₀ * ((y t).1 * r.1) + q₀₁ * ((y t).2 * r.1) +
            q₀₁ * ((y t).1 * r.2) + q₁₁ * ((y t).2 * r.2)) := by
      rw [← hlin, show (g (y t)).1 = (prodMatrixCLM M (y t)).1 + r.1 by dsimp [r]; ring,
        show (g (y t)).2 = (prodMatrixCLM M (y t)).2 + r.2 by dsimp [r]; ring]; ring
    have hη_eq : 2 * B * (η * ‖y t‖) * ‖y t‖ = γ * ‖y t‖ ^ 2 := by dsimp [η]; field_simp [hB.ne']
    have hrem2 : 2 * B * ‖y t‖ * ‖r‖ ≤ γ * ((y t).1 ^ 2 + (y t).2 ^ 2) := calc
      2 * B * ‖y t‖ * ‖r‖ ≤ 2 * B * ‖y t‖ * (η * ‖y t‖) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = γ * ‖y t‖ ^ 2 := by rw [← hη_eq]; ring
      _ ≤ γ * ((y t).1 ^ 2 + (y t).2 ^ 2) :=
        mul_le_mul_of_nonneg_left (prod_norm_sq_bounds (y t)).1 hγ.le
    have hV_up : μ * V t ≤ γ * ((y t).1 ^ 2 + (y t).2 ^ 2) := calc
      μ * V t ≤ (γ / C) * (C * ((y t).1 ^ 2 + (y t).2 ^ 2)) :=
        mul_le_mul_of_nonneg_left (repellingQuadForm_bounds (M := M) (y t)).2 (by positivity)
      _ = γ * ((y t).1 ^ 2 + (y t).2 ^ 2) := by field_simp [hC.ne']
    rw [hsplit]; linarith [bilinear_remainder_lower q₀₀ q₀₁ q₁₁ (y t) r]
  have hV0_pos : 0 < V 0 := by
    dsimp only [V]; rw [hy_sol.apply_zero]
    exact (by positivity : 0 < M.det * ((s, (0 : ℝ)).1 ^ 2 + (s, (0 : ℝ)).2 ^ 2)).trans_le
      (repellingQuadForm_bounds (M := M) (s, 0)).1
  let T : ℝ := (2 * C * ε ^ 2 / V 0) / μ; have hT : 0 ≤ T := by positivity
  have hgron := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_ineq hT
  have hVT_up : V T ≤ 2 * C * ε ^ 2 := by
    have hnorm : ‖y T‖ ≤ ε := mem_closedBall_zero_iff.mp (hy_ball T hT)
    calc V T ≤ C * ((y T).1 ^ 2 + (y T).2 ^ 2) := (repellingQuadForm_bounds (M := M) (y T)).2
      _ ≤ C * (2 * ‖y T‖ ^ 2) := mul_le_mul_of_nonneg_left (prod_norm_sq_bounds (y T)).2 hC.le
      _ ≤ C * (2 * ε ^ 2) := by gcongr
      _ = 2 * C * ε ^ 2 := by ring
  have hlow_exp : V 0 + 2 * C * ε ^ 2 ≤ V 0 * Real.exp (μ * T) := by
    rw [show V 0 + 2 * C * ε ^ 2 = V 0 * (1 + μ * T) by
      dsimp [T]; field_simp [hμ.ne', hV0_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (μ * T)]) hV0_pos.le
  rw [sub_zero, neg_mul μ, neg_neg] at hgron; linarith

/-- **Planar Repelling Equilibrium Instability (`C¹` form)**: `C¹` wrapper around
`ODE.not_isLyapunovStable_of_hasFDerivAt_trace_pos_det_pos`. -/
theorem not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos {f : ℝ × ℝ → ℝ × ℝ}
    {x₀ : ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ} (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (prodMatrixCLM M) x₀) (htr : 0 < M.trace) (hdet : 0 < M.det) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_hasFDerivAt_trace_pos_det_pos hf0 hf' ⟨U, hU, K, hK⟩ htr hdet

end PlanarRepelling
end ODE

/-! ### 2. Two-Species Reaction-Diffusion PDE on Euclidean Space -/

namespace TauCeti.PDE
section TwoSpeciesRD

/-- Classical solution predicate for `∂_t A = W(A, B) + Δ A`, `∂_t B = Z(A, B) + d * Δ B`. -/
def IsTwoSpeciesRDSol {N : ℕ} (W Z : ℝ × ℝ → ℝ) (d : ℝ) (I : Set ℝ)
    (A B : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin N),
    DifferentiableAt ℝ (fun s ↦ A s x) t ∧ DifferentiableAt ℝ (fun s ↦ B s x) t ∧
    ContDiffAt ℝ 2 (A t) x ∧ ContDiffAt ℝ 2 (B t) x ∧
    deriv (fun s ↦ A s x) t = W (A t x, B t x) + Δ (A t) x ∧
    deriv (fun s ↦ B s x) t = Z (A t x, B t x) + d * Δ (B t) x

theorem isTwoSpeciesRDSol_def {N : ℕ} (W Z : ℝ × ℝ → ℝ) (d : ℝ) (I : Set ℝ)
    (A B : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsTwoSpeciesRDSol W Z d I A B = (∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin N),
      DifferentiableAt ℝ (fun s ↦ A s x) t ∧ DifferentiableAt ℝ (fun s ↦ B s x) t ∧
      ContDiffAt ℝ 2 (A t) x ∧ ContDiffAt ℝ 2 (B t) x ∧
      deriv (fun s ↦ A s x) t = W (A t x, B t x) + Δ (A t) x ∧
      deriv (fun s ↦ B s x) t = Z (A t x, B t x) + d * Δ (B t) x) := rfl

@[simp, grind =] theorem isTwoSpeciesRDSol_iff {N : ℕ} {W Z : ℝ × ℝ → ℝ} {d : ℝ} {I : Set ℝ}
    {A B : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} :
    IsTwoSpeciesRDSol W Z d I A B ↔ ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin N),
      DifferentiableAt ℝ (fun s ↦ A s x) t ∧ DifferentiableAt ℝ (fun s ↦ B s x) t ∧
      ContDiffAt ℝ 2 (A t) x ∧ ContDiffAt ℝ 2 (B t) x ∧
      deriv (fun s ↦ A s x) t = W (A t x, B t x) + Δ (A t) x ∧
      deriv (fun s ↦ B s x) t = Z (A t x, B t x) + d * Δ (B t) x := Iff.rfl

/-- Restriction of `IsTwoSpeciesRDSol` to `I ⊆ J`. -/
theorem IsTwoSpeciesRDSol.mono {N : ℕ} {W Z : ℝ × ℝ → ℝ} {d : ℝ} {I J : Set ℝ}
    {A B : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsTwoSpeciesRDSol W Z d J A B) (hIJ : I ⊆ J) : IsTwoSpeciesRDSol W Z d I A B :=
  fun t ht x ↦ h t (hIJ ht) x

/-- On `EuclideanSpace ℝ (Fin 1)`, `Δ g x` equals the second scalar derivative of
`s ↦ g (EuclideanSpace.single 0 s)` at `x 0` whenever `ContDiffAt ℝ 2 g x`. -/
theorem laplacian_euclideanSpace_fin_one_eq_deriv_deriv {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hg : ContDiffAt ℝ 2 g x) :
    Δ g x = deriv (deriv (fun s : ℝ ↦ g (EuclideanSpace.single 0 s))) (x 0) := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have hx_eq : EuclideanSpace.single (0 : Fin 1) (x 0) = x := by ext i; fin_cases i; simp
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf2, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, show b 0 = EuclideanSpace.single 0 1 by simp [b]]
  have hsmul : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
      fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext r; ext i; fin_cases i; simp
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r)
      (EuclideanSpace.single 0 1) s := fun s ↦ by
    rw [hsmul]; simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcont_single : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
    rw [hsmul]; fun_prop
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hderiv1 : deriv (fun s : ℝ ↦ g (EuclideanSpace.single 0 s)) =ᶠ[𝓝 (x 0)]
      fun s : ℝ ↦ fderiv ℝ g (EuclideanSpace.single 0 s) (EuclideanSpace.single 0 1) := by
    filter_upwards [(hcont_single.tendsto (x 0)).eventually (hx_eq.symm ▸ hgd)] with s hs
    exact (hs.hasFDerivAt.comp s (hline s).hasFDerivAt).hasDerivAt.deriv.trans (by simp)
  rw [hderiv1.deriv_eq]
  have hdiff_eval : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single 0 1))
      (EuclideanSpace.single (0 : Fin 1) (x 0)) := by
    rw [hx_eq]; exact hdf2.clm_apply (differentiableAt_const _)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, hx_eq] using
      (hdiff_eval.hasFDerivAt.comp (x 0) (hline (x 0)).hasFDerivAt).hasDerivAt.deriv.symm

/-- Spatially homogeneous profiles `(u, v)` solve `IsTwoSpeciesRDSol` iff they solve the reaction
ODE system `u' = W(u, v)`, `v' = Z(u, v)` on `I`. -/
theorem isTwoSpeciesRDSol_const_space_iff {N : ℕ} {W Z : ℝ × ℝ → ℝ} {d : ℝ} {I : Set ℝ}
    {u v : ℝ → ℝ} :
    IsTwoSpeciesRDSol W Z d I (fun t (_ : EuclideanSpace ℝ (Fin N)) ↦ u t)
      (fun t (_ : EuclideanSpace ℝ (Fin N)) ↦ v t) ↔
      ∀ t ∈ I, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧
        deriv u t = W (u t, v t) ∧ deriv v t = Z (u t, v t) := by
  rw [isTwoSpeciesRDSol_iff]; refine ⟨fun h t ht ↦ ?_, fun h t ht _ ↦ ?_⟩
  · obtain ⟨hu, hv, _, _, hdu, hdv⟩ := h t ht 0
    simp only [laplacian_const, Pi.zero_apply, add_zero, mul_zero] at hdu hdv
    exact ⟨hu, hv, hdu, hdv⟩
  · obtain ⟨hu, hv, hdu, hdv⟩ := h t ht
    exact ⟨hu, hv, contDiffAt_const, contDiffAt_const,
      by simp [laplacian_const, hdu], by simp [laplacian_const, hdv]⟩

/-- On nonempty `I`, constant profiles `(A₀, B₀)` solve `IsTwoSpeciesRDSol` iff
`W (A₀, B₀) = 0 ∧ Z (A₀, B₀) = 0`. -/
theorem isTwoSpeciesRDSol_const_iff {N : ℕ} {W Z : ℝ × ℝ → ℝ} {d : ℝ} {I : Set ℝ}
    (hI : I.Nonempty) {A₀ B₀ : ℝ} :
    IsTwoSpeciesRDSol W Z d I (fun _ (_ : EuclideanSpace ℝ (Fin N)) ↦ A₀)
      (fun _ (_ : EuclideanSpace ℝ (Fin N)) ↦ B₀) ↔ W (A₀, B₀) = 0 ∧ Z (A₀, B₀) = 0 := by
  rw [isTwoSpeciesRDSol_const_space_iff]; obtain ⟨t₀, ht₀⟩ := hI
  refine ⟨fun h ↦ ?_, fun ⟨hW, hZ⟩ _ _ ↦ ⟨differentiableAt_const A₀, differentiableAt_const B₀,
    by simp [hW], by simp [hZ]⟩⟩
  obtain ⟨_, _, hdu, hdv⟩ := h t₀ ht₀; rw [deriv_const] at hdu hdv; exact ⟨hdu.symm, hdv.symm⟩
end TwoSpeciesRD

/-! ### 3. Spatial Eigenmodes, Linearized Reaction-Diffusion PDE, and Dispersion Relation -/

section EigenmodesAndDispersion
/-- Smoothness (`C^∞`) of the plane-wave cosine profile `y ↦ Real.cos ⟪ξ, y⟫_ℝ`. -/
theorem contDiff_cos_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ξ : E) :
    ContDiff ℝ ⊤ (fun y : E ↦ Real.cos ⟪ξ, y⟫_ℝ) := Real.contDiff_cos.comp (innerSL ℝ ξ).contDiff

/-- Laplacian eigenvalue identity for `y ↦ Real.cos ⟪ξ, y⟫_ℝ`: eigenvalue `-‖ξ‖ ^ 2`. -/
theorem laplacian_cos_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ξ x : E) :
    Δ (fun y : E ↦ Real.cos ⟪ξ, y⟫_ℝ) x = -‖ξ‖ ^ 2 * Real.cos ⟪ξ, x⟫_ℝ := by
  let q : E → ℝ := innerSL ℝ ξ
  have hcomp := (Real.contDiff_cos.of_le (m := 2) le_top).contDiffAt.laplacian_comp
    (q := q) (x := x) ((innerSL ℝ ξ).contDiff.of_le le_top).contDiffAt
  have hgrad : ∇ q x = ξ := ext_inner_right ℝ fun v ↦ by
    rw [inner_gradient_left, (innerSL ℝ ξ).fderiv, innerSL_apply_apply]
  have hfq : fderiv ℝ q = fun _ ↦ innerSL ℝ ξ := _root_.funext fun _ ↦ (innerSL ℝ ξ).fderiv
  have hlap_q : Δ q x = 0 := by rw [TauCeti.laplacian_eq_traceL, hfq, fderiv_const_apply, map_zero]
  have hd2 : deriv (deriv Real.cos) (q x) = -Real.cos (q x) := by
    rw [show deriv Real.cos = fun s ↦ -Real.sin s from _root_.funext fun _ ↦ Real.deriv_cos,
      deriv.fun_neg, Real.deriv_sin]
  change Δ (Real.cos ∘ q) x = -‖ξ‖ ^ 2 * Real.cos (q x); rw [hcomp, hgrad, hlap_q, hd2]; ring

private lemma norm_sq_euclideanSpace_single {N : ℕ} (i : Fin N) (k : ℝ) :
    ‖EuclideanSpace.single i k‖ ^ 2 = k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
  · simp [Real.norm_eq_abs, sq_abs]
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Squared norm of `EuclideanSpace.single (0 : Fin 1) k`. -/
theorem norm_sq_single_fin_one (k : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) k‖ ^ 2 = k ^ 2 :=
  norm_sq_euclideanSpace_single 0 k

/-- Squared norm of `(m, ℓ)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_fin_two (m ℓ : ℝ) :
    ‖(WithLp.toLp 2 ![m, ℓ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = m ^ 2 + ℓ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Zero-flux (Neumann) cosine eigenmode `cos ((n * π / L) * x)` on `[0, L]`. -/
noncomputable def neumannCosMode (L : ℝ) (n : ℕ) (x : ℝ) : ℝ := Real.cos ((n : ℝ) * Real.pi / L * x)

theorem neumannCosMode_def (L : ℝ) (n : ℕ) (x : ℝ) :
    neumannCosMode L n x = Real.cos ((n : ℝ) * Real.pi / L * x) := rfl

@[simp, grind =] theorem neumannCosMode_apply (L : ℝ) (n : ℕ) (x : ℝ) :
    neumannCosMode L n x = Real.cos ((n : ℝ) * Real.pi / L * x) := rfl

/-- Smoothness (`C^∞`) of `neumannCosMode L n`. -/
theorem contDiff_neumannCosMode (L : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (neumannCosMode L n) := by
  rw [show neumannCosMode L n = fun x ↦ Real.cos ((n : ℝ) * Real.pi / L * x) from rfl]; fun_prop

private lemma hasDerivAt_neumannCosMode (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (neumannCosMode L n)
      (-((n : ℝ) * Real.pi / L) * Real.sin ((n : ℝ) * Real.pi / L * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * Real.pi / L * y) ((n : ℝ) * Real.pi / L) x := by
    simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi / L)
  exact hlin.cos.congr_deriv (by ring)

/-- Left zero-flux boundary condition `deriv (neumannCosMode L n) 0 = 0`. -/
theorem deriv_neumannCosMode_zero (L : ℝ) (n : ℕ) : deriv (neumannCosMode L n) 0 = 0 := by
  rw [(hasDerivAt_neumannCosMode L n 0).deriv, mul_zero, Real.sin_zero, mul_zero]

/-- Right zero-flux boundary condition `deriv (neumannCosMode L n) L = 0` for `0 < L`. -/
theorem deriv_neumannCosMode_self {L : ℝ} (hL : 0 < L) (n : ℕ) :
    deriv (neumannCosMode L n) L = 0 := by
  rw [(hasDerivAt_neumannCosMode L n L).deriv, div_mul_cancel₀ _ hL.ne', Real.sin_nat_mul_pi,
    mul_zero]

/-- Second-derivative eigenvalue identity for `neumannCosMode L n`. -/
theorem deriv_deriv_neumannCosMode (L : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (neumannCosMode L n)) x = -((n : ℝ) * Real.pi / L) ^ 2 * neumannCosMode L n x := by
  have hd1 : deriv (neumannCosMode L n) =
      fun y ↦ -((n : ℝ) * Real.pi / L) * Real.sin ((n : ℝ) * Real.pi / L * y) :=
    _root_.funext fun y ↦ (hasDerivAt_neumannCosMode L n y).deriv
  have hlin : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * Real.pi / L * y) ((n : ℝ) * Real.pi / L) x := by
    simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi / L)
  have hd2 := (hlin.sin.const_mul (-((n : ℝ) * Real.pi / L))).congr_deriv
    (show -((n : ℝ) * Real.pi / L) * (Real.cos ((n : ℝ) * Real.pi / L * x) *
      ((n : ℝ) * Real.pi / L)) =
      -((n : ℝ) * Real.pi / L) ^ 2 * Real.cos ((n : ℝ) * Real.pi / L * x) by ring)
  rw [hd1, hd2.deriv, neumannCosMode_apply]

/-- Combined zero-flux Neumann boundary and eigenmode properties on `[0, L]` for `0 < L`. -/
theorem neumannCosMode_neumann_eigenpair {L : ℝ} (hL : 0 < L) (n : ℕ) :
    deriv (neumannCosMode L n) 0 = 0 ∧ deriv (neumannCosMode L n) L = 0 ∧
      ∀ x : ℝ, deriv (deriv (neumannCosMode L n)) x =
        -((n : ℝ) * Real.pi / L) ^ 2 * neumannCosMode L n x :=
  ⟨deriv_neumannCosMode_zero L n, deriv_neumannCosMode_self hL n, deriv_deriv_neumannCosMode L n⟩

/-- Dispersion trace coefficient `α(κ) = M.trace - κ * (1 + d)` at squared wavenumber `κ`. -/
def dispersionAlpha (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) : ℝ := M.trace - κ * (1 + d)

theorem dispersionAlpha_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    dispersionAlpha M d κ = M.trace - κ * (1 + d) := rfl

@[simp, grind =] theorem dispersionAlpha_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    dispersionAlpha M d κ = M.trace - κ * (1 + d) := rfl

/-- Dispersion determinant coefficient `β(κ) = d * κ ^ 2 - (d * M 0 0 + M 1 1) * κ + M.det`. -/
def dispersionBeta (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) : ℝ :=
  d * κ ^ 2 - (d * M 0 0 + M 1 1) * κ + M.det

theorem dispersionBeta_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    dispersionBeta M d κ = d * κ ^ 2 - (d * M 0 0 + M 1 1) * κ + M.det := rfl

@[simp, grind =] theorem dispersionBeta_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    dispersionBeta M d κ = d * κ ^ 2 - (d * M 0 0 + M 1 1) * κ + M.det := rfl

/-- Complex dispersion root predicate `μ ^ 2 - α(κ) * μ + β(κ) = 0`. -/
def IsDispersionRoot (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) (μ : ℂ) : Prop :=
  μ ^ 2 - ((dispersionAlpha M d κ : ℝ) : ℂ) * μ + ((dispersionBeta M d κ : ℝ) : ℂ) = 0

theorem isDispersionRoot_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) (μ : ℂ) :
    IsDispersionRoot M d κ μ =
      (μ ^ 2 - ((dispersionAlpha M d κ : ℝ) : ℂ) * μ + ((dispersionBeta M d κ : ℝ) : ℂ) = 0) := rfl

@[simp, grind =] theorem isDispersionRoot_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {d κ : ℝ} {μ : ℂ} :
    IsDispersionRoot M d κ μ ↔
      μ ^ 2 - ((dispersionAlpha M d κ : ℝ) : ℂ) * μ + ((dispersionBeta M d κ : ℝ) : ℂ) = 0 :=
  Iff.rfl

private lemma diffusiveMatrix_mulVec_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (c : ℂ)
    (w : Fin 2 → ℂ) :
    (((M.map Complex.ofReal) - c • Matrix.diagonal ![1, (d : ℂ)]).mulVec w 0 =
        ((M 0 0 : ℂ) - c) * w 0 + (M 0 1 : ℂ) * w 1) ∧
      (((M.map Complex.ofReal) - c • Matrix.diagonal ![1, (d : ℂ)]).mulVec w 1 =
        (M 1 0 : ℂ) * w 0 + ((M 1 1 : ℂ) - c * (d : ℂ)) * w 1) := by
  constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]

/-- `IsDispersionRoot M d κ μ` iff `μ` is a root of the diffusive matrix `charpoly`. -/
theorem isDispersionRoot_iff_charpoly (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) (μ : ℂ) :
    IsDispersionRoot M d κ μ ↔
      ((M.map Complex.ofReal) - (κ : ℂ) • Matrix.diagonal ![1, (d : ℂ)]).charpoly.eval μ = 0 := by
  rw [isDispersionRoot_iff, Matrix.charpoly_fin_two]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, Matrix.trace_fin_two,
    Matrix.det_fin_two, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, dispersionAlpha_apply,
    dispersionBeta_apply, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- `IsDispersionRoot M d κ μ` iff `det (M.map Complex.ofReal - μ • 1 - κ • diag(1, d)) = 0`. -/
theorem isDispersionRoot_iff_det_eq_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) (μ : ℂ) :
    IsDispersionRoot M d κ μ ↔ (M.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (κ : ℂ) • Matrix.diagonal ![1, (d : ℂ)]).det = 0 := by
  rw [isDispersionRoot_iff, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, dispersionAlpha_apply,
    dispersionBeta_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Branchless complex square root of `r : ℝ` (`√r` for `0 ≤ r`, `i * √(-r)` for `r ≤ 0`). -/
noncomputable def csqrtReal (r : ℝ) : ℂ := ⟨Real.sqrt (max r 0), Real.sqrt (max (-r) 0)⟩

theorem csqrtReal_def (r : ℝ) :
    csqrtReal r = ⟨Real.sqrt (max r 0), Real.sqrt (max (-r) 0)⟩ := rfl

@[simp, grind =] theorem csqrtReal_re (r : ℝ) : (csqrtReal r).re = Real.sqrt (max r 0) := rfl

@[simp, grind =] theorem csqrtReal_im (r : ℝ) : (csqrtReal r).im = Real.sqrt (max (-r) 0) := rfl

/-- Squaring `csqrtReal r` recovers `(r : ℂ)` for every `r : ℝ`. -/
theorem csqrtReal_sq (r : ℝ) : (csqrtReal r) ^ 2 = (r : ℂ) := by
  apply Complex.ext <;> simp only [sq, Complex.mul_re, Complex.mul_im, csqrtReal_re, csqrtReal_im,
    Complex.ofReal_re, Complex.ofReal_im] <;> rcases le_or_gt 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (by linarith : -r ≤ 0), Real.sqrt_zero, mul_zero, sub_zero,
      ← sq, Real.sq_sqrt hr]
  · rw [max_eq_right hr.le, max_eq_left (by linarith : 0 ≤ -r), Real.sqrt_zero, zero_mul,
      zero_sub, ← sq, Real.sq_sqrt (by linarith), neg_neg]
  · rw [max_eq_right (by linarith : -r ≤ 0), Real.sqrt_zero, mul_zero, zero_mul, add_zero]
  · rw [max_eq_right hr.le, Real.sqrt_zero, zero_mul, mul_zero, add_zero]

/-- Dispersion discriminant `Δ_disc(κ) = α(κ) ^ 2 - 4 * β(κ)`. -/
def dispersionDisc (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) : ℝ :=
  (dispersionAlpha M d κ) ^ 2 - 4 * dispersionBeta M d κ

theorem dispersionDisc_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    dispersionDisc M d κ = (dispersionAlpha M d κ) ^ 2 - 4 * dispersionBeta M d κ := rfl

@[simp, grind =] theorem dispersionDisc_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    dispersionDisc M d κ = (dispersionAlpha M d κ) ^ 2 - 4 * dispersionBeta M d κ := rfl

/-- Principal upper dispersion branch `μ_+(κ) = (α(κ) + csqrtReal (Δ_disc(κ))) / 2`. -/
noncomputable def dispersionRootPlus (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) : ℂ :=
  (((dispersionAlpha M d κ : ℝ) : ℂ) + csqrtReal (dispersionDisc M d κ)) / 2

theorem dispersionRootPlus_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    dispersionRootPlus M d κ =
      (((dispersionAlpha M d κ : ℝ) : ℂ) + csqrtReal (dispersionDisc M d κ)) / 2 := rfl

/-- Lower dispersion branch `μ_-(κ) = (α(κ) - csqrtReal (Δ_disc(κ))) / 2`. -/
noncomputable def dispersionRootMinus (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) : ℂ :=
  (((dispersionAlpha M d κ : ℝ) : ℂ) - csqrtReal (dispersionDisc M d κ)) / 2

theorem dispersionRootMinus_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    dispersionRootMinus M d κ =
      (((dispersionAlpha M d κ : ℝ) : ℂ) - csqrtReal (dispersionDisc M d κ)) / 2 := rfl

@[simp, grind =] theorem dispersionRootPlus_re (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    (dispersionRootPlus M d κ).re =
      (dispersionAlpha M d κ + Real.sqrt (max (dispersionDisc M d κ) 0)) / 2 := by
  simp [dispersionRootPlus_def, add_div]

@[simp, grind =] theorem dispersionRootPlus_im (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    (dispersionRootPlus M d κ).im = Real.sqrt (max (-dispersionDisc M d κ) 0) / 2 := by
  simp [dispersionRootPlus_def]

@[simp, grind =] theorem dispersionRootMinus_re (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    (dispersionRootMinus M d κ).re =
      (dispersionAlpha M d κ - Real.sqrt (max (dispersionDisc M d κ) 0)) / 2 := by
  simp [dispersionRootMinus_def, sub_div]

@[simp, grind =] theorem dispersionRootMinus_im (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    (dispersionRootMinus M d κ).im = -Real.sqrt (max (-dispersionDisc M d κ) 0) / 2 := by
  simp [dispersionRootMinus_def, neg_div]

/-- Factorization of `IsDispersionRoot` into `dispersionRootPlus` and `dispersionRootMinus`. -/
theorem isDispersionRoot_iff_eq_roots (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) (μ : ℂ) :
    IsDispersionRoot M d κ μ ↔ μ = dispersionRootPlus M d κ ∨ μ = dispersionRootMinus M d κ := by
  have hsq : csqrtReal (dispersionDisc M d κ) ^ 2 =
      ((dispersionAlpha M d κ : ℝ) : ℂ) ^ 2 - 4 * ((dispersionBeta M d κ : ℝ) : ℂ) := by
    rw [csqrtReal_sq, dispersionDisc_def]; push_cast; ring
  have hfac : μ ^ 2 - ((dispersionAlpha M d κ : ℝ) : ℂ) * μ + ((dispersionBeta M d κ : ℝ) : ℂ) =
      (μ - dispersionRootPlus M d κ) * (μ - dispersionRootMinus M d κ) := by
    rw [dispersionRootPlus_def, dispersionRootMinus_def]; linear_combination (1 / 4 : ℂ) * hsq
  rw [isDispersionRoot_def, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The upper dispersion branch dominates the lower dispersion branch in real part. -/
theorem dispersionRootMinus_re_le_dispersionRootPlus_re (M : Matrix (Fin 2) (Fin 2) ℝ)
    (d κ : ℝ) : (dispersionRootMinus M d κ).re ≤ (dispersionRootPlus M d κ).re := by
  rw [dispersionRootMinus_re, dispersionRootPlus_re]
  linarith [Real.sqrt_nonneg (max (dispersionDisc M d κ) 0)]

/-- A dispersion root with positive real part exists iff `0 < (dispersionRootPlus M d κ).re`. -/
theorem exists_isDispersionRoot_re_pos_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (d κ : ℝ) :
    (∃ μ : ℂ, IsDispersionRoot M d κ μ ∧ 0 < μ.re) ↔ 0 < (dispersionRootPlus M d κ).re := by
  refine ⟨fun ⟨μ, hμ, hre⟩ ↦ ?_, fun hre ↦
    ⟨dispersionRootPlus M d κ, (isDispersionRoot_iff_eq_roots M d κ _).mpr (Or.inl rfl), hre⟩⟩
  rcases (isDispersionRoot_iff_eq_roots M d κ μ).mp hμ with rfl | rfl
  · exact hre
  · exact hre.trans_le (dispersionRootMinus_re_le_dispersionRootPlus_re M d κ)

/-- Classical solution predicate for `∂_t Ψ₁ = M₀₀ Ψ₁ + M₀₁ Ψ₂ + Δ Ψ₁`,
`∂_t Ψ₂ = M₁₀ Ψ₁ + M₁₁ Ψ₂ + d Δ Ψ₂`. -/
def IsLinearizedComplexRDSol {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (I : Set ℝ)
    (Ψ₁ Ψ₂ : ℝ → EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin N),
    DifferentiableAt ℝ (fun s ↦ Ψ₁ s x) t ∧ DifferentiableAt ℝ (fun s ↦ Ψ₂ s x) t ∧
    ContDiffAt ℝ 2 (Ψ₁ t) x ∧ ContDiffAt ℝ 2 (Ψ₂ t) x ∧
    deriv (fun s ↦ Ψ₁ s x) t = (M 0 0 : ℂ) * Ψ₁ t x + (M 0 1 : ℂ) * Ψ₂ t x + Δ (Ψ₁ t) x ∧
    deriv (fun s ↦ Ψ₂ s x) t = (M 1 0 : ℂ) * Ψ₁ t x + (M 1 1 : ℂ) * Ψ₂ t x + (d : ℂ) * Δ (Ψ₂ t) x

theorem isLinearizedComplexRDSol_def {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (I : Set ℝ)
    (Ψ₁ Ψ₂ : ℝ → EuclideanSpace ℝ (Fin N) → ℂ) :
    IsLinearizedComplexRDSol M d I Ψ₁ Ψ₂ = (∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin N),
      DifferentiableAt ℝ (fun s ↦ Ψ₁ s x) t ∧ DifferentiableAt ℝ (fun s ↦ Ψ₂ s x) t ∧
      ContDiffAt ℝ 2 (Ψ₁ t) x ∧ ContDiffAt ℝ 2 (Ψ₂ t) x ∧
      deriv (fun s ↦ Ψ₁ s x) t = (M 0 0 : ℂ) * Ψ₁ t x + (M 0 1 : ℂ) * Ψ₂ t x + Δ (Ψ₁ t) x ∧
      deriv (fun s ↦ Ψ₂ s x) t =
        (M 1 0 : ℂ) * Ψ₁ t x + (M 1 1 : ℂ) * Ψ₂ t x + (d : ℂ) * Δ (Ψ₂ t) x) := rfl

@[simp, grind =] theorem isLinearizedComplexRDSol_iff {N : ℕ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {d : ℝ} {I : Set ℝ} {Ψ₁ Ψ₂ : ℝ → EuclideanSpace ℝ (Fin N) → ℂ} :
    IsLinearizedComplexRDSol M d I Ψ₁ Ψ₂ ↔ ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin N),
      DifferentiableAt ℝ (fun s ↦ Ψ₁ s x) t ∧ DifferentiableAt ℝ (fun s ↦ Ψ₂ s x) t ∧
      ContDiffAt ℝ 2 (Ψ₁ t) x ∧ ContDiffAt ℝ 2 (Ψ₂ t) x ∧
      deriv (fun s ↦ Ψ₁ s x) t = (M 0 0 : ℂ) * Ψ₁ t x + (M 0 1 : ℂ) * Ψ₂ t x + Δ (Ψ₁ t) x ∧
      deriv (fun s ↦ Ψ₂ s x) t =
        (M 1 0 : ℂ) * Ψ₁ t x + (M 1 1 : ℂ) * Ψ₂ t x + (d : ℂ) * Δ (Ψ₂ t) x := Iff.rfl

/-- Restriction of `IsLinearizedComplexRDSol` to `I ⊆ J`. -/
theorem IsLinearizedComplexRDSol.mono {N : ℕ} {M : Matrix (Fin 2) (Fin 2) ℝ} {d : ℝ}
    {I J : Set ℝ} {Ψ₁ Ψ₂ : ℝ → EuclideanSpace ℝ (Fin N) → ℂ}
    (h : IsLinearizedComplexRDSol M d J Ψ₁ Ψ₂) (hIJ : I ⊆ J) :
    IsLinearizedComplexRDSol M d I Ψ₁ Ψ₂ := fun t ht x ↦ h t (hIJ ht) x

private lemma hasDerivAt_cexp_cos_mode {N : ℕ} (ξ x : EuclideanSpace ℝ (Fin N)) (μ c : ℂ)
    (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ) * c)
      (Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ) * (μ * c)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul μ
  exact ((hlin.cexp.mul_const (Real.cos ⟪ξ, x⟫_ℝ : ℂ)).mul_const c).congr_deriv (by ring)

private lemma contDiff_and_laplacian_cexp_cos_mode {N : ℕ} (ξ x : EuclideanSpace ℝ (Fin N))
    (μ c : ℂ) (t : ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, y⟫_ℝ : ℂ) * c) x ∧
    Δ (fun y ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, y⟫_ℝ : ℂ) * c) x =
      Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ) * (-(‖ξ‖ ^ 2 : ℂ) * c) := by
  let g : EuclideanSpace ℝ (Fin N) → ℂ := Complex.ofRealCLM ∘ fun y ↦ Real.cos ⟪ξ, y⟫_ℝ
  have hg_c2 : ContDiffAt ℝ 2 g x :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_cos_inner ξ)).of_le le_top).contDiffAt
  let α : ℂ := Complex.exp (μ * (t : ℂ)) * c
  have heq : (fun y ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, y⟫_ℝ : ℂ) * c) = α • g := by
    funext y; simp [g, α, smul_eq_mul]; ring
  refine ⟨by rw [show (fun y ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, y⟫_ℝ : ℂ) * c) =
      fun y ↦ α • g y from heq]; exact hg_c2.const_smul α, ?_⟩
  rw [heq, InnerProductSpace.laplacian_smul α hg_c2]
  have hclm := ((contDiff_cos_inner ξ).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt
    (x := x).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  change α • Δ (Complex.ofRealCLM ∘ fun y ↦ Real.cos ⟪ξ, y⟫_ℝ) x = _
  rw [hclm, Function.comp_apply, laplacian_cos_inner, Complex.ofRealCLM_apply, smul_eq_mul]
  dsimp [α]; push_cast; ring

/-- Cosine modes `exp(μ * t) * cos ⟪ξ, x⟫ * w i` solve `IsLinearizedComplexRDSol M d Set.univ` iff
`(M_ℂ - ‖ξ‖² • diag(1, d)).mulVec w = μ • w`. -/
theorem isLinearizedComplexRDSol_cos_mode_iff {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (μ : ℂ) (w : Fin 2 → ℂ) :
    IsLinearizedComplexRDSol M d Set.univ
      (fun t x ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ) * w 0)
      (fun t x ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ) * w 1) ↔
      ((M.map Complex.ofReal) - (‖ξ‖ ^ 2 : ℂ) • Matrix.diagonal ![1, (d : ℂ)]).mulVec w =
        μ • w := by
  obtain ⟨hm0, hm1⟩ := diffusiveMatrix_mulVec_apply M d (‖ξ‖ ^ 2 : ℂ) w
  rw [isLinearizedComplexRDSol_iff, funext_iff, Fin.forall_fin_two, hm0, hm1]
  simp only [Pi.smul_apply, smul_eq_mul]; refine ⟨fun h ↦ ?_, fun ⟨hw0, hw1⟩ t _ x ↦ ?_⟩
  · obtain ⟨_, _, _, _, heq1, heq2⟩ := h 0 (mem_univ 0) 0
    rw [(hasDerivAt_cexp_cos_mode ξ 0 μ (w 0) 0).deriv,
      (contDiff_and_laplacian_cexp_cos_mode ξ 0 μ (w 0) 0).2] at heq1
    rw [(hasDerivAt_cexp_cos_mode ξ 0 μ (w 1) 0).deriv,
      (contDiff_and_laplacian_cexp_cos_mode ξ 0 μ (w 1) 0).2] at heq2
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, inner_zero_right, Real.cos_zero,
      Complex.ofReal_one, one_mul] at heq1 heq2
    exact ⟨by linear_combination -heq1, by linear_combination -heq2⟩
  · refine ⟨(hasDerivAt_cexp_cos_mode ξ x μ (w 0) t).differentiableAt,
      (hasDerivAt_cexp_cos_mode ξ x μ (w 1) t).differentiableAt,
      (contDiff_and_laplacian_cexp_cos_mode ξ x μ (w 0) t).1,
      (contDiff_and_laplacian_cexp_cos_mode ξ x μ (w 1) t).1, ?_, ?_⟩
    · rw [(hasDerivAt_cexp_cos_mode ξ x μ (w 0) t).deriv,
        (contDiff_and_laplacian_cexp_cos_mode ξ x μ (w 0) t).2]
      linear_combination -(Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ)) * hw0
    · rw [(hasDerivAt_cexp_cos_mode ξ x μ (w 1) t).deriv,
        (contDiff_and_laplacian_cexp_cos_mode ξ x μ (w 1) t).2]
      linear_combination -(Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ)) * hw1

private lemma exists_ne_zero_mulVec_eq_zero_fin_two (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ B.mulVec w = 0) ↔ B.det = 0 := by
  rw [Matrix.det_fin_two]; refine ⟨fun ⟨w, hw, hBw⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · have h0 := congrFun hBw 0; have h1 := congrFun hBw 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.zero_apply] at h0 h1
    have hd0 : (B 0 0 * B 1 1 - B 0 1 * B 1 0) * w 0 = 0 := by
      linear_combination B 1 1 * h0 - B 0 1 * h1
    have hd1 : (B 0 0 * B 1 1 - B 0 1 * B 1 0) * w 1 = 0 := by
      linear_combination B 0 0 * h1 - B 1 0 * h0
    by_contra hne; exact hw (_root_.funext (Fin.forall_fin_two.mpr
      ⟨(mul_eq_zero.mp hd0).resolve_left hne, (mul_eq_zero.mp hd1).resolve_left hne⟩))
  · by_cases hrow0 : B 0 0 = 0 ∧ B 0 1 = 0
    · by_cases hrow1 : B 1 0 = 0 ∧ B 1 1 = 0
      · exact ⟨![1, 0], fun hc ↦ one_ne_zero (congrFun hc 0), _root_.funext (Fin.forall_fin_two.mpr
          ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2],
           by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow1.1, hrow1.2]⟩)⟩
      · exact ⟨![-B 1 1, B 1 0], fun hc ↦ hrow1 ⟨congrFun hc 1, neg_eq_zero.mp (congrFun hc 0)⟩,
          _root_.funext (Fin.forall_fin_two.mpr
            ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2],
             by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩)⟩
    · refine ⟨![-B 0 1, B 0 0], fun hc ↦ hrow0 ⟨congrFun hc 1, neg_eq_zero.mp (congrFun hc 0)⟩,
        _root_.funext (Fin.forall_fin_two.mpr
          ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring, ?_⟩)⟩
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]; linear_combination hdet

/-- A nonzero amplitude `w` yields a cosine-mode solution of `IsLinearizedComplexRDSol M d Set.univ`
iff `IsDispersionRoot M d (‖ξ‖ ^ 2) μ`. -/
theorem exists_ne_zero_isLinearizedComplexRDSol_cos_mode_iff {N : ℕ}
    (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) (μ : ℂ) :
    (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ IsLinearizedComplexRDSol M d Set.univ
        (fun t x ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ) * w 0)
        (fun t x ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ) * w 1)) ↔
      IsDispersionRoot M d (‖ξ‖ ^ 2) μ := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (‖ξ‖ ^ 2 : ℂ) • Matrix.diagonal ![1, (d : ℂ)]
  have heig : ∀ w : Fin 2 → ℂ,
      (((M.map Complex.ofReal) - (‖ξ‖ ^ 2 : ℂ) • Matrix.diagonal ![1, (d : ℂ)]).mulVec w =
        μ • w) ↔ B.mulVec w = 0 := fun w ↦ by
    obtain ⟨hm0, hm1⟩ := diffusiveMatrix_mulVec_apply M d (‖ξ‖ ^ 2 : ℂ) w
    rw [funext_iff, funext_iff, Fin.forall_fin_two, Fin.forall_fin_two, hm0, hm1]
    simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Pi.smul_apply, Pi.zero_apply]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩
  simp_rw [isLinearizedComplexRDSol_cos_mode_iff, heig]
  rw [exists_ne_zero_mulVec_eq_zero_fin_two B, isDispersionRoot_iff_det_eq_zero]
  simp [B, Complex.ofReal_pow]
end EigenmodesAndDispersion

/-! ### 4. Turing Diffusion-Driven Instability Theorem, Wavenumber Band, and Sharpness -/

section TuringInstability
variable {M : Matrix (Fin 2) (Fin 2) ℝ} {d κ k : ℝ}
/-- `(M, d)` exhibits **Turing diffusion-driven instability** if `0 < d`, `M` is Hurwitz stable
(`M.trace < 0` and `0 < M.det`), and some `κ ≥ 0` admits a dispersion root with `0 < μ.re`. -/
def IsTuringUnstable (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) : Prop :=
  0 < d ∧ M.trace < 0 ∧ 0 < M.det ∧ ∃ κ ≥ 0, ∃ μ : ℂ, IsDispersionRoot M d κ μ ∧ 0 < μ.re

theorem isTuringUnstable_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) :
    IsTuringUnstable M d = (0 < d ∧ M.trace < 0 ∧ 0 < M.det ∧
      ∃ κ ≥ 0, ∃ μ : ℂ, IsDispersionRoot M d κ μ ∧ 0 < μ.re) := rfl

/-- Value of `dispersionBeta M d` at its vertex `κ_min = (d * M 0 0 + M 1 1) / (2 * d)`. -/
theorem dispersionBeta_at_min (hd : 0 < d) :
    dispersionBeta M d ((d * M 0 0 + M 1 1) / (2 * d)) =
      M.det - (d * M 0 0 + M 1 1) ^ 2 / (4 * d) := by
  rw [dispersionBeta_def]; field_simp [hd.ne']; ring

/-- Global quadratic minimum of `dispersionBeta M d` at `κ_min` for `0 < d`. -/
theorem dispersionBeta_ge_min (hd : 0 < d) (κ : ℝ) :
    dispersionBeta M d ((d * M 0 0 + M 1 1) / (2 * d)) ≤ dispersionBeta M d κ := by
  have hsq : dispersionBeta M d κ - dispersionBeta M d ((d * M 0 0 + M 1 1) / (2 * d)) =
      d * (κ - (d * M 0 0 + M 1 1) / (2 * d)) ^ 2 := by
    rw [dispersionBeta_def, dispersionBeta_at_min hd]; field_simp [hd.ne']; ring
  linarith [mul_nonneg hd.le (sq_nonneg (κ - (d * M 0 0 + M 1 1) / (2 * d)))]

private lemma dispersionAlpha_neg (hd : 0 < d) (htr : M.trace < 0) (hκ : 0 ≤ κ) :
    dispersionAlpha M d κ < 0 := by rw [dispersionAlpha_def]; nlinarith

private lemma dispersionRootPlus_re_pos_iff_dispersionBeta_neg (hα : dispersionAlpha M d κ < 0) :
    0 < (dispersionRootPlus M d κ).re ↔ dispersionBeta M d κ < 0 := by
  rw [dispersionRootPlus_re, dispersionDisc_def]
  set α := dispersionAlpha M d κ; set β := dispersionBeta M d κ
  refine ⟨fun hpos ↦ ?_, fun hβ ↦ ?_⟩
  · by_contra hβ_nn; push Not at hβ_nn
    have hsqrt : Real.sqrt (max (α ^ 2 - 4 * β) 0) ≤ -α :=
      (Real.sqrt_le_sqrt (max_le (by linarith) (sq_nonneg α))).trans_eq
        ((Real.sqrt_sq_eq_abs α).trans (abs_of_neg hα))
    linarith
  · have hdisc_pos : 0 < α ^ 2 - 4 * β := by nlinarith [sq_nonneg α]
    rw [max_eq_left hdisc_pos.le]
    have hgt : -α < Real.sqrt (α ^ 2 - 4 * β) :=
      ((abs_of_neg hα).symm.trans (Real.sqrt_sq_eq_abs α).symm).trans_lt
        (Real.sqrt_lt_sqrt (sq_nonneg α) (by linarith))
    linarith

/-- **Main Turing Equivalence Theorem**: `(M, d)` is Turing unstable iff `0 < d`, `M.trace < 0`,
`0 < M.det`, `0 < d * M 0 0 + M 1 1`, and `4 * d * M.det < (d * M 0 0 + M 1 1) ^ 2`. -/
theorem isTuringUnstable_iff :
    IsTuringUnstable M d ↔ 0 < d ∧ M.trace < 0 ∧ 0 < M.det ∧
      0 < d * M 0 0 + M 1 1 ∧ 4 * d * M.det < (d * M 0 0 + M 1 1) ^ 2 := by
  rw [isTuringUnstable_def]; refine ⟨fun ⟨hd, htr, hdet, κ, hκ, μ, hμ, hre⟩ ↦ ?_,
    fun ⟨hd, htr, hdet, hlin, hdisc⟩ ↦ ⟨hd, htr, hdet, ?_⟩⟩
  · have hβ : dispersionBeta M d κ < 0 :=
      (dispersionRootPlus_re_pos_iff_dispersionBeta_neg (dispersionAlpha_neg hd htr hκ)).mp
        ((exists_isDispersionRoot_re_pos_iff M d κ).mp ⟨μ, hμ, hre⟩)
    have hmul : 0 < (d * M 0 0 + M 1 1) * κ := by
      rw [dispersionBeta_def] at hβ; nlinarith [mul_nonneg hd.le (sq_nonneg κ)]
    have hmin_lt : M.det < (d * M 0 0 + M 1 1) ^ 2 / (4 * d) :=
      sub_neg.mp ((dispersionBeta_at_min hd).symm.trans_lt
        ((dispersionBeta_ge_min hd κ).trans_lt hβ))
    exact ⟨hd, htr, hdet, pos_of_mul_pos_left hmul hκ.le,
      by linarith [(lt_div_iff₀ (by positivity : 0 < 4 * d)).mp hmin_lt]⟩
  · let κ_min : ℝ := (d * M 0 0 + M 1 1) / (2 * d)
    have hκ_nn : 0 ≤ κ_min := div_nonneg hlin.le (by positivity)
    have hβ_neg : dispersionBeta M d κ_min < 0 := by
      rw [dispersionBeta_at_min hd, sub_neg, lt_div_iff₀ (by positivity : 0 < 4 * d)]; linarith
    obtain ⟨μ, hμ, hre⟩ := (exists_isDispersionRoot_re_pos_iff M d κ_min).mpr
      ((dispersionRootPlus_re_pos_iff_dispersionBeta_neg
        (dispersionAlpha_neg hd htr hκ_nn)).mpr hβ_neg)
    exact ⟨κ_min, hκ_nn, μ, hμ, hre⟩

/-- Lower critical squared wavenumber `κ₁` bounding the Turing unstable band. -/
noncomputable def turingK1Sq (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) : ℝ :=
  ((d * M 0 0 + M 1 1) - Real.sqrt ((d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det)) / (2 * d)

theorem turingK1Sq_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) :
    turingK1Sq M d =
      ((d * M 0 0 + M 1 1) - Real.sqrt ((d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det)) / (2 * d) := rfl

/-- Upper critical squared wavenumber `κ₂` bounding the Turing unstable band. -/
noncomputable def turingK2Sq (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) : ℝ :=
  ((d * M 0 0 + M 1 1) + Real.sqrt ((d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det)) / (2 * d)

theorem turingK2Sq_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) :
    turingK2Sq M d =
      ((d * M 0 0 + M 1 1) + Real.sqrt ((d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det)) / (2 * d) := rfl

/-- Lower critical wavenumber `k₁ = √(κ₁)` of the Turing unstable band. -/
noncomputable def turingK1 (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) : ℝ := Real.sqrt (turingK1Sq M d)

theorem turingK1_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) :
    turingK1 M d = Real.sqrt (turingK1Sq M d) := rfl

/-- Upper critical wavenumber `k₂ = √(κ₂)` of the Turing unstable band. -/
noncomputable def turingK2 (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) : ℝ := Real.sqrt (turingK2Sq M d)

theorem turingK2_def (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) :
    turingK2 M d = Real.sqrt (turingK2Sq M d) := rfl

private lemma turingK1Sq_pos_and_lt (hT : IsTuringUnstable M d) :
    0 < turingK1Sq M d ∧ turingK1Sq M d < turingK2Sq M d := by
  obtain ⟨hd, _, hdet, hlin, hdisc⟩ := isTuringUnstable_iff.mp hT
  have hsub_pos : 0 < (d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det := sub_pos.mpr hdisc
  have hsqrt_pos : 0 < Real.sqrt ((d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det) :=
    Real.sqrt_pos.mpr hsub_pos
  have hsqrt_lt : Real.sqrt ((d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det) < d * M 0 0 + M 1 1 :=
    (Real.sqrt_lt_sqrt hsub_pos.le (by nlinarith)).trans_eq
      ((Real.sqrt_sq_eq_abs _).trans (abs_of_pos hlin))
  rw [turingK1Sq_def, turingK2Sq_def]
  exact ⟨div_pos (sub_pos.mpr hsqrt_lt) (by positivity),
    (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * d)).mpr (by linarith)⟩

/-- Strict positivity `0 < turingK1 M d` under `IsTuringUnstable M d`. -/
theorem turingK1_pos (hT : IsTuringUnstable M d) : 0 < turingK1 M d :=
  Real.sqrt_pos.mpr (turingK1Sq_pos_and_lt hT).1

/-- Strict separation `turingK1 M d < turingK2 M d` under `IsTuringUnstable M d`. -/
theorem turingK1_lt_turingK2 (hT : IsTuringUnstable M d) : turingK1 M d < turingK2 M d :=
  let ⟨h1_pos, hlt⟩ := turingK1Sq_pos_and_lt hT; Real.sqrt_lt_sqrt h1_pos.le hlt

/-- Under `IsTuringUnstable M d`, `0 < (dispersionRootPlus M d (k ^ 2)).re` iff
`dispersionBeta M d (k ^ 2) < 0`. -/
theorem dispersionRootPlus_re_pos_iff_dispersionBeta_neg_of_isTuringUnstable
    (hT : IsTuringUnstable M d) (k : ℝ) :
    0 < (dispersionRootPlus M d (k ^ 2)).re ↔ dispersionBeta M d (k ^ 2) < 0 := by
  obtain ⟨hd, htr, _, _, _⟩ := isTuringUnstable_iff.mp hT
  exact dispersionRootPlus_re_pos_iff_dispersionBeta_neg (dispersionAlpha_neg hd htr (sq_nonneg k))

/-- Under `IsTuringUnstable M d`, for `0 ≤ k`, `dispersionBeta M d (k ^ 2) < 0` holds iff
`k ∈ Set.Ioo (turingK1 M d) (turingK2 M d)`. -/
theorem dispersionBeta_sq_neg_iff_mem_Ioo_turingK (hT : IsTuringUnstable M d) (hk : 0 ≤ k) :
    dispersionBeta M d (k ^ 2) < 0 ↔ k ∈ Set.Ioo (turingK1 M d) (turingK2 M d) := by
  obtain ⟨hd, _, _, _, hdisc⟩ := isTuringUnstable_iff.mp hT
  obtain ⟨hk1_pos, hk12_lt⟩ := turingK1Sq_pos_and_lt hT
  have hsum : turingK1Sq M d + turingK2Sq M d = (d * M 0 0 + M 1 1) / d := by
    rw [turingK1Sq_def, turingK2Sq_def]; field_simp [hd.ne']; ring
  have hprod : turingK1Sq M d * turingK2Sq M d = M.det / d := by
    rw [turingK1Sq_def, turingK2Sq_def, div_mul_div_comm,
      show ((d * M 0 0 + M 1 1) - Real.sqrt ((d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det)) *
          ((d * M 0 0 + M 1 1) + Real.sqrt ((d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det)) =
        (d * M 0 0 + M 1 1) ^ 2 - Real.sqrt ((d * M 0 0 + M 1 1) ^ 2 - 4 * d * M.det) ^ 2 by ring,
      Real.sq_sqrt (sub_pos.mpr hdisc).le]; field_simp [hd.ne']; ring
  have hfac : dispersionBeta M d (k ^ 2) =
      d * (k ^ 2 - turingK1Sq M d) * (k ^ 2 - turingK2Sq M d) := by
    rw [show d * (k ^ 2 - turingK1Sq M d) * (k ^ 2 - turingK2Sq M d) =
        d * (k ^ 2) ^ 2 - d * (turingK1Sq M d + turingK2Sq M d) * k ^ 2 +
          d * (turingK1Sq M d * turingK2Sq M d) by ring, hsum, hprod, dispersionBeta_def]
    field_simp [hd.ne']
  have hκ_iff : dispersionBeta M d (k ^ 2) < 0 ↔
      turingK1Sq M d < k ^ 2 ∧ k ^ 2 < turingK2Sq M d := by
    rw [hfac]; refine ⟨fun hneg ↦ ⟨?_, ?_⟩,
      fun ⟨h1, h2⟩ ↦ mul_neg_of_pos_of_neg (mul_pos hd (sub_pos.mpr h1)) (sub_neg.mpr h2)⟩
    · by_contra hle; push Not at hle
      nlinarith [mul_nonneg hd.le (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (hle.trans hk12_lt.le)))]
    · by_contra hge; push Not at hge
      nlinarith [mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr (hk12_lt.le.trans hge))
        (sub_nonneg.mpr hge))]
  have hk1_sq : turingK1 M d ^ 2 = turingK1Sq M d := Real.sq_sqrt hk1_pos.le
  have hk2_sq : turingK2 M d ^ 2 = turingK2Sq M d := Real.sq_sqrt (hk1_pos.trans hk12_lt).le
  have hk1_nn : 0 ≤ turingK1 M d := (turingK1_pos hT).le
  have hk2_nn : 0 ≤ turingK2 M d := hk1_nn.trans (turingK1_lt_turingK2 hT).le
  rw [hκ_iff, ← hk1_sq, ← hk2_sq, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨pow_lt_pow_left₀ h1 hk1_nn two_ne_zero, pow_lt_pow_left₀ h2 hk two_ne_zero⟩⟩

/-- Under `IsTuringUnstable M d`, for `0 ≤ k`, `0 < (dispersionRootPlus M d (k ^ 2)).re` holds iff
`k ∈ Set.Ioo (turingK1 M d) (turingK2 M d)`. -/
theorem dispersionRootPlus_re_pos_iff_mem_Ioo_turingK (hT : IsTuringUnstable M d) (hk : 0 ≤ k) :
    0 < (dispersionRootPlus M d (k ^ 2)).re ↔ k ∈ Set.Ioo (turingK1 M d) (turingK2 M d) :=
  (dispersionRootPlus_re_pos_iff_dispersionBeta_neg_of_isTuringUnstable hT k).trans
    (dispersionBeta_sq_neg_iff_mem_Ioo_turingK hT hk)

/-- On `Ioo (turingK1 M d) (turingK2 M d)`, `(dispersionRootPlus M d (k ^ 2)).im = 0`. -/
theorem dispersionRootPlus_im_eq_zero_of_mem_Ioo_turingK (hT : IsTuringUnstable M d)
    (hk : k ∈ Set.Ioo (turingK1 M d) (turingK2 M d)) :
    (dispersionRootPlus M d (k ^ 2)).im = 0 := by
  have hβ := (dispersionBeta_sq_neg_iff_mem_Ioo_turingK hT ((turingK1_pos hT).trans hk.1).le).mpr hk
  have hdisc_pos : 0 < dispersionDisc M d (k ^ 2) := by
    rw [dispersionDisc_def]; nlinarith [sq_nonneg (dispersionAlpha M d (k ^ 2))]
  rw [dispersionRootPlus_im, max_eq_right (by linarith : -dispersionDisc M d (k ^ 2) ≤ 0),
    Real.sqrt_zero, zero_div]

/-- Equal diffusivities (`d = 1`) never produce Turing diffusion-driven instability. -/
theorem not_isTuringUnstable_one (M : Matrix (Fin 2) (Fin 2) ℝ) : ¬ IsTuringUnstable M 1 := by
  intro hT; obtain ⟨_, htr, _, hlin, _⟩ := isTuringUnstable_iff.mp hT
  rw [Matrix.trace_fin_two] at htr; linarith

/-- Any Turing-unstable Jacobian `M` satisfies `M 0 0 * M 1 1 < 0`. -/
theorem IsTuringUnstable.diag_mul_neg (hT : IsTuringUnstable M d) : M 0 0 * M 1 1 < 0 := by
  obtain ⟨hd, htr, _, hlin, _⟩ := isTuringUnstable_iff.mp hT; rw [Matrix.trace_fin_two] at htr
  rcases lt_trichotomy (M 0 0) 0 with h00_neg | h00_zero | h00_pos
  · exact mul_neg_of_neg_of_pos h00_neg (by nlinarith)
  · simp [h00_zero] at htr hlin; linarith
  · exact mul_neg_of_pos_of_neg h00_pos (by linarith)

/-- Any Turing-unstable Jacobian `M` satisfies `M 0 1 * M 1 0 < 0`. -/
theorem IsTuringUnstable.offDiag_mul_neg (hT : IsTuringUnstable M d) : M 0 1 * M 1 0 < 0 := by
  have hdiag := hT.diag_mul_neg; have hdet := (isTuringUnstable_iff.mp hT).2.2.1
  rw [Matrix.det_fin_two] at hdet; linarith

/-- If `(M, d)` is Turing unstable and `M 1 1 < 0`, then `0 < M 0 0` and `1 < d`. -/
theorem IsTuringUnstable.pos_and_one_lt_of_neg (hT : IsTuringUnstable M d) (h11 : M 1 1 < 0) :
    0 < M 0 0 ∧ 1 < d := by
  obtain ⟨hd, htr, _, hlin, _⟩ := isTuringUnstable_iff.mp hT; rw [Matrix.trace_fin_two] at htr
  have h00 : 0 < M 0 0 := pos_of_mul_pos_right (by linarith : 0 < d * M 0 0) hd.le
  exact ⟨h00, by linarith [pos_of_mul_pos_left (by linarith : 0 < (d - 1) * M 0 0) h00.le]⟩

/-- For `N ≥ 1` (`[NeZero N]`), Turing instability yields an exponentially growing classical
cosine-mode solution of `IsLinearizedComplexRDSol M d Set.univ`. -/
theorem IsTuringUnstable.exists_growing_cos_mode {N : ℕ} [NeZero N] (hT : IsTuringUnstable M d) :
    ∃ (ξ : EuclideanSpace ℝ (Fin N)) (μ : ℂ) (w : Fin 2 → ℂ), 0 < μ.re ∧ w ≠ 0 ∧
      IsLinearizedComplexRDSol M d Set.univ
        (fun t x ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ) * w 0)
        (fun t x ↦ Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, x⟫_ℝ : ℂ) * w 1) ∧
      Tendsto (fun t : ℝ ↦
        ‖(Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, (0 : EuclideanSpace ℝ (Fin N))⟫_ℝ : ℂ) * w 0,
          Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, (0 : EuclideanSpace ℝ (Fin N))⟫_ℝ : ℂ) *
            w 1)‖) atTop atTop := by
  obtain ⟨_, _, _, κ, hκ, μ, hμ, hre⟩ := isTuringUnstable_def M d ▸ hT
  let ξ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (0 : Fin N) (Real.sqrt κ)
  have hξ : ‖ξ‖ ^ 2 = κ := (norm_sq_euclideanSpace_single 0 (Real.sqrt κ)).trans (Real.sq_sqrt hκ)
  obtain ⟨w, hw, hsol⟩ := (exists_ne_zero_isLinearizedComplexRDSol_cos_mode_iff M d ξ μ).mpr
    (hξ.symm ▸ hμ)
  refine ⟨ξ, μ, w, hre, hw, hsol, ?_⟩
  have hw_pos : 0 < ‖(w 0, w 1)‖ := norm_pos_iff.mpr fun hp ↦ hw
    (_root_.funext (Fin.forall_fin_two.mpr ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩))
  have hnorm_eq : ∀ t : ℝ,
      ‖(Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, (0 : EuclideanSpace ℝ (Fin N))⟫_ℝ : ℂ) * w 0,
        Complex.exp (μ * (t : ℂ)) * (Real.cos ⟪ξ, (0 : EuclideanSpace ℝ (Fin N))⟫_ℝ : ℂ) *
          w 1)‖ = Real.exp (μ.re * t) * ‖(w 0, w 1)‖ := fun t ↦ by
    simp only [inner_zero_right, Real.cos_zero, Complex.ofReal_one, mul_one]
    change max ‖Complex.exp (μ * (t : ℂ)) * w 0‖ ‖Complex.exp (μ * (t : ℂ)) * w 1‖ =
      Real.exp (μ.re * t) * max ‖w 0‖ ‖w 1‖
    rw [norm_mul, norm_mul, Complex.norm_exp, show (μ * (t : ℂ)).re = μ.re * t by simp,
      mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  simp_rw [hnorm_eq]
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hre)).atTop_mul_const hw_pos

/-- Corollary packaging the growing cosine mode as `(Ψ₁, Ψ₂)` solving
`IsLinearizedComplexRDSol M d Set.univ` with `‖(Ψ₁ t 0, Ψ₂ t 0)‖ → +∞` as `t → +∞`. -/
theorem IsTuringUnstable.exists_isLinearizedComplexRDSol_tendsto_atTop {N : ℕ} [NeZero N]
    (hT : IsTuringUnstable M d) :
    ∃ Ψ₁ Ψ₂ : ℝ → EuclideanSpace ℝ (Fin N) → ℂ, IsLinearizedComplexRDSol M d Set.univ Ψ₁ Ψ₂ ∧
      Tendsto (fun t ↦ ‖(Ψ₁ t 0, Ψ₂ t 0)‖) atTop atTop := by
  rcases hT.exists_growing_cos_mode (N := N) with ⟨_, _, _, _, _, hsol, htend⟩
  exact ⟨_, _, hsol, htend⟩
end TuringInstability

/-! ### 5. Concrete Activator-Inhibitor Witnesses and Hypothesis Sharpness -/

section Witnesses
/-- Canonical Hurwitz-stable activator-inhibitor Jacobian `[[1, -2], [1, -3 / 2]]`. -/
noncomputable def activatorInhibitorMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -2], ![1, -3 / 2]]

theorem activatorInhibitorMatrix_def :
    activatorInhibitorMatrix = Matrix.of ![![1, -2], ![1, -3 / 2]] := rfl

/-- Positive witness: `activatorInhibitorMatrix` with `d = 10` satisfies `IsTuringUnstable`. -/
theorem isTuringUnstable_activatorInhibitorMatrix_ten :
    IsTuringUnstable activatorInhibitorMatrix 10 := by
  rw [isTuringUnstable_iff, activatorInhibitorMatrix_def]
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Sharpness counterexample (`d = 1`): Hurwitz stable, yet not Turing unstable at `d = 1`. -/
theorem not_isTuringUnstable_activatorInhibitorMatrix_one :
    activatorInhibitorMatrix.trace < 0 ∧ 0 < activatorInhibitorMatrix.det ∧
      ¬ IsTuringUnstable activatorInhibitorMatrix 1 := by
  refine ⟨?_, ?_, not_isTuringUnstable_one activatorInhibitorMatrix⟩ <;>
    (rw [activatorInhibitorMatrix_def]; norm_num [Matrix.trace_fin_two, Matrix.det_fin_two])

/-- Sharpness counterexample (triangular coupling): `M 0 1 = 0` or `M 1 0 = 0` rules out Turing
instability for every `d : ℝ`. -/
theorem not_isTuringUnstable_of_offDiag_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} {d : ℝ}
    (h : M 0 1 = 0 ∨ M 1 0 = 0) : ¬ IsTuringUnstable M d := fun hT ↦ by
  have hneg := hT.offDiag_mul_neg
  rcases h with h01 | h10 <;> [rw [h01, zero_mul] at hneg; rw [h10, mul_zero] at hneg] <;>
    exact lt_irrefl 0 hneg

/-- Planar repelling spiral matrix `[[1, -2], [2, 1]]` (`trace = 2 > 0`, `det = 5 > 0`). -/
def repellingSpiralMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -2], ![2, 1]]

theorem repellingSpiralMatrix_def : repellingSpiralMatrix = Matrix.of ![![1, -2], ![2, 1]] := rfl

/-- Positive witness for planar repelling instability without real eigenvalues. -/
theorem not_isLyapunovStable_repellingSpiralMatrix :
    0 < repellingSpiralMatrix.trace ∧ 0 < repellingSpiralMatrix.det ∧
      (∀ r : ℝ, (repellingSpiralMatrix.map Complex.ofReal).charpoly.eval (r : ℂ) ≠ 0) ∧
      ¬ ODE.IsLyapunovStable (ODE.prodMatrixCLM repellingSpiralMatrix) 0 := by
  have htr : 0 < repellingSpiralMatrix.trace := by
    rw [repellingSpiralMatrix_def]; norm_num [Matrix.trace_fin_two]
  have hdet : 0 < repellingSpiralMatrix.det := by
    rw [repellingSpiralMatrix_def]; norm_num [Matrix.det_fin_two]
  refine ⟨htr, hdet, fun r hr ↦ ?_, ODE.not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos
    (map_zero _) (ODE.prodMatrixCLM repellingSpiralMatrix).contDiff.contDiffAt
    (ODE.prodMatrixCLM repellingSpiralMatrix).hasFDerivAt htr hdet⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, repellingSpiralMatrix_def] at hr
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue] at hr
  have hre : (r - 1) ^ 2 + 4 = 0 := by
    have h0 := congrArg Complex.re hr
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at h0; linarith
  nlinarith [sq_nonneg (r - 1)]
end Witnesses
end TauCeti.PDE
end
