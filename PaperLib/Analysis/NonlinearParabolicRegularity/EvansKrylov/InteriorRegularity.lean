module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderEstimate
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialExtension
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.SchauderBootstrap

/-!
# Complete Evans–Krylov Interior Parabolic Regularity Assembly

This module combines:
* `TauCeti.PDE.evansKrylov_positiveTime_holder` (`HolderEstimate.lean`),
* `TauCeti.PDE.schauder_iteratedFDeriv_bound_of_holderC2Beta` (`SchauderBootstrap.lean`), and
* `TauCeti.PDE.evansKrylov_initial_of_positiveTime` (`InitialExtension.lean`)

to prove both positive-time interior and initial-interior parabolic `C^{2,β}` and all-order
`iteratedFDeriv` regularity under standard Lean axioms.

## Main declarations

* `TauCeti.PDE.evansKrylov_positiveTime_regularity`: uniform positive-time interior parabolic
  `C^{2,β}` and all-order `iteratedFDeriv` bounds on `K × [t₀ + ε, T]` (uniform in `(t₀, T, u)`
  for all `t₀ + ε ≤ T`).
* `TauCeti.PDE.evansKrylov_nonlinear_interior_regularity_core`: combined positive-time interior
  and initial-interior parabolic `C^{2,β}` and all-order `iteratedFDeriv` regularity in unfolded
  predicate form.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Function Matrix Metric Set
open scoped ContDiff Matrix.Norms.Elementwise

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

private lemma natCast_le_infty_ir (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

private lemma exists_open_between_compact {U K : Set (Euc n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set (Euc n), IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U := by
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ closedBall x.val r ⊆ U := fun x ↦ by
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU x.val (hKU x.property)
    refine ⟨R / 2, half_pos hR_pos, fun w hw ↦ hR_sub ?_⟩
    rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hw) (by linarith)
  choose r hr_pos hr_sub using hrad
  have hcov : K ⊆ ⋃ x : K, ball x.val (r x) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (r x))
    (fun _ ↦ isOpen_ball) hcov
  let V : Set (Euc n) := ⋃ x ∈ S, ball x.val (r x)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hU_cpt : IsCompact (⋃ x ∈ S, closedBall x.val (r x)) :=
    S.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  have hcl_sub : closure V ⊆ ⋃ x ∈ S, closedBall x.val (r x) :=
    closure_minimal (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall) hU_cpt.isClosed
  have hcl_cpt : IsCompact (closure V) := hU_cpt.of_isClosed_subset isClosed_closure hcl_sub
  have hcl_U : closure V ⊆ U := hcl_sub.trans (iUnion₂_subset fun x _ ↦ hr_sub x)
  exact ⟨V, hV_open, hS_cov, hcl_cpt, hcl_U⟩

/-- **Uniform positive-time Evans–Krylov + Schauder interior regularity**: for `0 < n`, compact
`K ⊆ U` with `U` open, open `Ω_jet` with symmetric-matrix-fiber convex sections, compact
`K_jet ⊆ Ω_jet`, smooth Hessian-concave `F` on `Ω_jet`, `0 < lam₀ ≤ Lam₀`, `0 ≤ M₂`, and `0 < ε`,
there exist `β ∈ (0, 1)`, `C₂ ≥ 0`, and for every `m : ℕ` a bound `C_m ≥ 0` (all uniform in
`(t₀, T, u)` with `t₀ + ε ≤ T`) such that every smooth solution `u` on `U × (t₀, T]` of
`∂_t u = F(x, t, u, ∇ u, D² u)` with 2-jets in `K_jet`, `(lam₀, Lam₀)`-uniformly parabolic
matrix partial derivative, and `|u| + ‖∇ u‖ + |∂_t u| + ∑ i, ∑ j, |D²_{ij} u| ≤ M₂` satisfies
`MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u` and
`‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m` for all `z ∈ K ×ˢ Icc (t₀ + ε) T`. -/
theorem evansKrylov_positiveTime_regularity
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ M₂ ε : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Ω_jet → (x, t, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_conc : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * F x t z p R₁ + θ * F x t z p R₂ ≤ F x t z p ((1 - θ) • R₁ + θ • R₂))
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) :
    (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ t₀ T u, t₀ + ε ≤ T →
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
        (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
        F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
        |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u) ∧
    ∀ m, ∃ C_m ≥ 0, ∀ t₀ T u, t₀ + ε ≤ T →
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
        (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
        F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
        |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      ∀ z ∈ K ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  obtain ⟨V, hV_open, hKV, hV_cpt, hVU⟩ := exists_open_between_compact hU hK hKU
  obtain ⟨β, C₂, hβ0, hβ1, hC₂, hhold_V⟩ :=
    evansKrylov_positiveTime_holder hn hU hV_cpt hVU hΩ hΩ_conv hK_jet hK_sub hF_sm hF_conc
      hlam hLam hM₂ (half_pos hε)
  refine ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd ↦ ?_⟩,
    fun m ↦ ?_⟩
  · refine (hhold_V t₀ T u (by linarith) hu_sm hu_jet hu_pde hu_par hu_bd).mono ?_
    exact prod_mono (hKV.trans subset_closure) (Icc_subset_Icc (by linarith) le_rfl)
  · let K_p := parabolicJetSubset K_jet F lam₀ Lam₀
    have hKp_cpt : IsCompact K_p := isCompact_parabolicJetSubset hΩ hK_jet hK_sub hF_sm
    have hKp_sub : K_p ⊆ Ω_jet := (parabolicJetSubset_subset K_jet F lam₀ Lam₀).trans hK_sub
    have hparab : ∀ q ∈ K_p, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2) := fun q hq ↦
      (mem_parabolicJetSubset.mp hq).2.2
    obtain ⟨C_m, hCm_nn, hCm⟩ := schauder_iteratedFDeriv_bound_of_holderC2Beta hU hK hV_open hKV
      hV_cpt hVU hΩ hKp_cpt hKp_sub hF_sm hlam hparab hM₂ hβ0 hβ1 hC₂ hε m
    refine ⟨C_m, hCm_nn, fun t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd z hz ↦ ?_⟩
    refine hCm t₀ T u hT hu_sm (fun x hx t ht ↦ ?_) hu_pde (fun w hw ↦ ?_)
      (hhold_V t₀ T u (by linarith) hu_sm hu_jet hu_pde hu_par hu_bd) z hz
    · exact mem_parabolicJetSubset.mpr ⟨hu_jet x hx t ht,
        hessianMatrix_isSymm (((hu_sm (x, t) ⟨hx, ht⟩).comp x
          (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_ir 2)),
        hu_par x hx t ht⟩
    · have hb := hu_bd w.1 hw.1 w.2 hw.2
      have h1 : 0 ≤ |u w.1 w.2| := abs_nonneg _
      have h2 : 0 ≤ ‖gradient (fun y ↦ u y w.2) w.1‖ := norm_nonneg _
      have h3 : 0 ≤ |deriv (u w.1) w.2| := abs_nonneg _
      have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y w.2) w.1 i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      refine ⟨by linarith, by linarith, (Matrix.norm_le_iff hM₂).mpr fun i j ↦ ?_, by linarith⟩
      rw [Real.norm_eq_abs]
      have hij : |hessianMatrix (fun y ↦ u y w.2) w.1 i j| ≤
          ∑ a : Fin n, ∑ b : Fin n, |hessianMatrix (fun y ↦ u y w.2) w.1 a b| := by
        have ha : |hessianMatrix (fun y ↦ u y w.2) w.1 i j| ≤
            ∑ b : Fin n, |hessianMatrix (fun y ↦ u y w.2) w.1 i b| :=
          Finset.single_le_sum (f := fun b : Fin n ↦ |hessianMatrix (fun y ↦ u y w.2) w.1 i b|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        have hb' : ∑ b : Fin n, |hessianMatrix (fun y ↦ u y w.2) w.1 i b| ≤
            ∑ a : Fin n, ∑ b : Fin n, |hessianMatrix (fun y ↦ u y w.2) w.1 a b| :=
          Finset.single_le_sum
            (f := fun a : Fin n ↦ ∑ b : Fin n, |hessianMatrix (fun y ↦ u y w.2) w.1 a b|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        exact ha.trans hb'
      linarith

/-- **Complete Evans–Krylov interior parabolic regularity** in unfolded predicate form: for `0 < n`,
compact `K ⊆ U` with `U` open, open `Ω_jet` with symmetric-matrix-fiber convex sections, compact
`K_jet ⊆ Ω_jet`, smooth Hessian-concave `F` on `Ω_jet`, `0 < lam₀ ≤ Lam₀`, and `0 ≤ M₂`,
establishes both:
1. positive-time interior regularity: for every `t₀ < T` and `ε > 0` with `t₀ + ε ≤ T`, uniform
   (in `u`) parabolic `C^{2,β}` (`MemParabolicHolderC2Beta`) and all-order `iteratedFDeriv` bounds
   on `K ×ˢ Icc (t₀ + ε) T` for smooth solutions on `U × (t₀, T]` with 2-jets in `K_jet`,
   `(lam₀, Lam₀)`-uniformly parabolic matrix partial derivative, and `C^{2;1}` bound `M₂`;
2. initial-interior regularity: for every `u₀` smooth at every point of `U` and every `T_star > 0`,
   uniform (in `T ∈ Ioc 0 T_star` and `u`) parabolic `C^{2,β}` and all-order `iteratedFDeriv`
   bounds on `K ×ˢ Icc 0 T` for smooth solutions on `U × [0, T]` with `u · 0 = u₀`, 2-jets in
   `K_jet` on `U × [0, T]`, PDE on `U × (0, T]`, `(lam₀, Lam₀)`-uniform parabolicity on
   `U × [0, T]`, and `C^{2;1}` bound `M₂` on `U × [0, T]`. -/
theorem evansKrylov_nonlinear_interior_regularity_core
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} {lam₀ Lam₀ M₂ : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Ω_jet → (x, t, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      Ω_jet)
    (hF_conc : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * F x t z p R₁ + θ * F x t z p R₂ ≤ F x t z p ((1 - θ) • R₁ + θ • R₂))
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) :
    (∀ t₀ T ε, t₀ < T → 0 < ε → t₀ + ε ≤ T →
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ u,
        ((∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
            (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
            F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
              (hessianMatrix (fun y ↦ u y t) x))) ∧
          ∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ u,
        ((∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
            (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
            F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
              (hessianMatrix (fun y ↦ u y t) x))) ∧
          ∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        ∀ z ∈ K ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) ∧
    (∀ u₀, (∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) → ∀ T_star > 0,
      (∃ β C₂, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ T ∈ Ioc 0 T_star, ∀ u,
        ((∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
          (∀ x ∈ U, u x 0 = u₀ x) ∧
          (∀ x ∈ U, ∀ t ∈ Icc 0 T,
            (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (u x) t =
            F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
          (∀ x ∈ U, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
              (hessianMatrix (fun y ↦ u y t) x))) ∧
          ∀ x ∈ U, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc 0 T) u) ∧
      ∀ m, ∃ C_m ≥ 0, ∀ T ∈ Ioc 0 T_star, ∀ u,
        ((∀ z ∈ U ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) ∧
          (∀ x ∈ U, u x 0 = u₀ x) ∧
          (∀ x ∈ U, ∀ t ∈ Icc 0 T,
            (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
          (∀ x ∈ U, ∀ t ∈ Ioc 0 T, deriv (u x) t =
            F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
          (∀ x ∈ U, ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
              (hessianMatrix (fun y ↦ u y t) x))) ∧
          ∀ x ∈ U, ∀ t ∈ Icc 0 T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m) := by
  constructor
  · intro t₀ T ε _ hε hT
    obtain ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hder⟩ :=
      evansKrylov_positiveTime_regularity hn hU hK hKU hΩ hΩ_conv hK_jet hK_sub hF_sm hF_conc
        hlam hLam hM₂ hε
    refine ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun u ⟨h1, h2, h3, h4, h5⟩ ↦
      hhold t₀ T u hT h1 h2 h3 h4 h5⟩, fun m ↦ ?_⟩
    obtain ⟨C_m, hCm_nn, hCm⟩ := hder m
    exact ⟨C_m, hCm_nn, fun u ⟨h1, h2, h3, h4, h5⟩ z hz ↦ hCm t₀ T u hT h1 h2 h3 h4 h5 z hz⟩
  · intro u₀ hu₀ T_star hTstar
    obtain ⟨⟨β, C₂, hβ0, hβ1, hC₂, hhold⟩, hder⟩ :=
      evansKrylov_initial_of_positiveTime hn hU hK hKU hΩ hΩ_conv hK_jet hK_sub hF_sm hF_conc
        hlam hLam hM₂
        (fun U' K' Ω' K'jet F' lam' Lam' M₂' ε' hU' hK' hKU' hΩ' hΩ'_conv hK'jet hK'sub hF'_sm
            hF'_conc hlam' hLam' hM₂' hε' ↦
          evansKrylov_positiveTime_regularity hn hU' hK' hKU' hΩ' hΩ'_conv hK'jet hK'sub hF'_sm
            hF'_conc hlam' hLam' hM₂' hε')
        u₀ hu₀ T_star hTstar
    refine ⟨⟨β, C₂, hβ0, hβ1, hC₂, fun T hT u ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      hhold T hT u h1 h2 h3 h4 h5 h6⟩, fun m ↦ ?_⟩
    obtain ⟨C_m, hCm_nn, hCm⟩ := hder m
    exact ⟨C_m, hCm_nn, fun T hT u ⟨h1, h2, h3, h4, h5, h6⟩ z hz ↦
      hCm T hT u h1 h2 h3 h4 h5 h6 z hz⟩

end TauCeti.PDE
end
