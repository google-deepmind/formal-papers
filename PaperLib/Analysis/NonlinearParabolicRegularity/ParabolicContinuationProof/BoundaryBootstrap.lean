module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.BoundaryNormalDeriv
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.BoundaryPullback
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SeeleyCorner

import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryCharts

/-!
# Local Boundary `C^∞` Space-Time Extension Across `frontier Q × {0}`

Combines the boundary chart pullback (`BoundaryPullback`), the tangential-normal all-order
half-ball derivative bootstrap (`BoundaryNormalDeriv`), the `iteratedFDeriv` bridge
(`SpatialBootstrapCommon`), and the space-time corner Seeley extension (`SeeleyCorner`) to obtain
an open space-time cylinder `ball x₀ ε ×ˢ Ioo (-δ) δ` around any boundary point `x₀ ∈ frontier Q`
on which the `C^{2, 1/2}` parabolic hierarchy extends to a `C^∞` function agreeing with `w_seq 0`
on `(ball x₀ ε ∩ closure Q) ×ˢ Ico 0 δ`.

## Main declarations

* `TauCeti.PDE.exists_boundary_smooth_extension`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

/-! ### Section 1: Boundary `C^∞` space-time extension at `x₀ ∈ frontier Q` -/

section BoundaryExtension

variable {n : ℕ}

/-- Around any boundary point `x₀ ∈ frontier Q` of a smooth bounded domain `Q ⊂ ℝⁿ` (`0 < n`),
a smooth-in-time `C^{2, 1/2}` hierarchy `w_seq` solving the nonlinear parabolic Dirichlet problem on
`closure Q × [0, τ]` extends to a `C^∞` function `u_ext` on a space-time cylinder
`ball x₀ ε ×ˢ Ioo (-δ) δ` (`0 < ε`, `0 < δ < τ`) agreeing with `w_seq 0` on
`(ball x₀ ε ∩ closure Q) ×ˢ Ico 0 δ`. -/
theorem exists_boundary_smooth_extension (hn : 0 < n)
    {Q U_init V_init : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {Ω_jet K_tube : Set (BootJetSpace n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : BootJetSpace n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hV_open : IsOpen V_init) (hcl_V : closure Q ⊆ V_init)
    (hV_sub : V_init ⊆ U_init)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_fr : x₀ ∈ frontier Q)
    (hK_sub : K_tube ⊆ Ω_jet)
    {lam₀ Lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hLam₀ : lam₀ ≤ Lam₀)
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2))
    {τ : ℝ} (hτ : 0 < τ)
    (w_seq : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0_mem : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      (x, w_seq 0 (slabMk x t), gradient (fun y ↦ w_seq 0 (slabMk y t)) x,
        hessianMatrix (fun y ↦ w_seq 0 (slabMk y t)) x) ∈ K_tube)
    (hw0_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      timeDerivL (w_seq 0) (slabMk x t) =
        F x (w_seq 0 (slabMk x t)) (gradient (fun y ↦ w_seq 0 (slabMk y t)) x)
          (hessianMatrix (fun y ↦ w_seq 0 (slabMk y t)) x))
    (hw_succ : ∀ k : ℕ, ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      w_seq (k + 1) (slabMk x t) = timeDerivL (w_seq k) (slabMk x t))
    (hw_init_fn : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hinit_sm : ∀ k : ℕ, ∀ x ∈ V_init, ContDiffAt ℝ ∞ (hw_init_fn k) x)
    (hinit_eq : ∀ k : ℕ, ∀ x ∈ closure Q,
      w_seq k (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = hw_init_fn k x)
    (hw0_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w_seq 0 (slabMk x t) = g x)
    (hwk_bc : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ,
      w_seq k (slabMk x t) = 0) :
    ∃ ε > 0, ∃ δ > 0, δ < τ ∧
      ∃ u_ext : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        ContDiffOn ℝ ∞ u_ext (ball x₀ ε ×ˢ Ioo (-δ) δ) ∧
        ∀ x ∈ ball x₀ ε ∩ closure Q, ∀ t ∈ Ico (0 : ℝ) δ,
          u_ext (x, t) =
            w_seq 0 (slabMk x (projIcc 0 τ hτ.le t)) := by
  have hx₀_U : x₀ ∈ U_init ∩ frontier Q := ⟨hV_sub (hcl_V (frontier_subset_closure hx₀_fr)), hx₀_fr⟩
  obtain ⟨C⟩ := exists_boundaryChart hn hQ hU_init hx₀_U
  obtain ⟨r_ch, F_pb, K_pb, lam_pb, Lam_pb, δ_pb, w_pb, φ_init,
    hr_ch_pos, hr_ch_half, hF_cd, hF_cs, _, hlam_pb, hLam_pb, hδ_pb, hK_pb_par, hpb_thick,
    hw0_pb, _, hpb_mem, hpb_pde, hpb_succ, hpb_bdy, hφ_cd, hpb_init⟩ :=
    exists_chart_pullback_halfSpace_system hn hΩ hF_sm hV_open hcl_V hV_sub hg_sm C
      hx₀_fr hK_sub hlam₀ hLam₀ hK_par hτ w_seq hw0_mem hw0_pde hw_succ hw_init_fn hinit_sm
      hinit_eq hw0_bc hwk_bc
  obtain ⟨r_fin, τ_fin, hr_fin, hτ_fin, hτ_le, hr_fin_le, _, W_all, hW0, hW_cont, hW_dx, hW_dt⟩ :=
    boundary_all_partial_derivs_halfBall hn hF_cd hF_cs hlam_pb hLam_pb hδ_pb hK_pb_par hpb_thick
      hτ hr_ch_pos w_pb hpb_mem hpb_pde hpb_succ hpb_bdy φ_init hφ_cd hpb_init
  let S_hb : Set (EuclideanSpace ℝ (Fin n)) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}
  let U_int : Set (EuclideanSpace ℝ (Fin n)) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}
  have hU_open : IsOpen U_int :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
  have hUS : U_int ⊆ S_hb := fun y hy ↦ ⟨hy.1, show (0 : ℝ) ≤ y (lastIdx hn) from le_of_lt hy.2⟩
  let u_pb : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    w_pb 0 (slabMk y (projIcc 0 τ hτ.le t))
  have hW0' : ∀ y ∈ S_hb, ∀ t ∈ Ico (0 : ℝ) τ_fin, W_all [] 0 y t = u_pb y t := by
    intro y hy t ht
    dsimp only [u_pb]
    rw [projIcc_of_mem hτ.le ⟨ht.1, ht.2.le.trans hτ_le⟩]
    exact hW0 y hy.1 hy.2 ⟨t, ht⟩
  obtain ⟨D, hD_cont, hu_cd, hD_eq, hD0⟩ :=
    exists_contDiffOn_and_iteratedFDeriv_of_partialDerivs hU_open hUS hW0' hW_cont hW_dx
      hW_dt
  have hl_eq : lastIdx hn = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by simp [lastIdx_val])
  have hD_cont' : ∀ m, ContinuousOn (D m)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ico 0 τ_fin) := by
    simpa only [← hl_eq] using hD_cont
  have hu_cd' : ContDiffOn ℝ ∞ (uncurry u_pb)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩
        {x | 0 < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo 0 τ_fin) := by
    simpa only [← hl_eq] using hu_cd
  have hD_eq' : ∀ m, ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩
      {x | 0 < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo 0 τ_fin,
      D m z = iteratedFDeriv ℝ m (uncurry u_pb) z := by
    simpa only [← hl_eq] using hD_eq
  have hD0' : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩
      {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ico 0 τ_fin,
      D 0 z ![] = u_pb z.1 z.2 := by
    simpa only [← hl_eq] using hD0
  obtain ⟨δ, hδ_pos, hδ_lt, v_ext, hv_cd, hv_eq⟩ :=
    exists_contDiffAt_corner_seeley_extension hn hr_fin hτ_fin hD_cont' hu_cd' hD_eq' hD0'
  have hr_quarter_pos : 0 < r_fin / 4 := by linarith
  have hr_quarter_le : r_fin / 4 ≤ C.R := by linarith [C.hR]
  have hv_eq_pb : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r_fin / 4), 0 ≤ y (lastIdx hn) →
      ∀ t ∈ Ico (0 : ℝ) δ,
        v_ext (y, t) = w_seq 0 (slabMk (C.e.symm y) (projIcc 0 τ hτ.le t)) - g (C.e.symm y) := by
    intro y hy hy_l t ht
    have hy_l' : 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by rwa [← hl_eq]
    rw [hv_eq (y, t) ⟨⟨hy, hy_l'⟩, ht⟩]
    have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
      ball_subset_closedBall (ball_subset_ball hr_quarter_le hy)
    have ht_icc : t ∈ Icc (0 : ℝ) τ := ⟨ht.1, (ht.2.le.trans hδ_lt.le).trans hτ_le⟩
    dsimp only [u_pb]
    rw [projIcc_of_mem hτ.le ht_icc]
    exact hw0_pb y hy_cl ⟨t, ht_icc⟩
  obtain ⟨ε, hε_pos, u_ext, hu_ext_cd, hu_ext_eq⟩ :=
    exists_boundary_local_extension_of_pullback hn C hg_sm hr_quarter_pos hr_quarter_le
      (u := fun x t ↦ w_seq 0 (slabMk x (projIcc 0 τ hτ.le t))) hv_cd hv_eq_pb
  exact ⟨ε, hε_pos, δ, hδ_pos, lt_of_lt_of_le hδ_lt hτ_le, u_ext, hu_ext_cd, fun x hx t ht ↦
    hu_ext_eq (x, t) ⟨hx, ht⟩⟩

end BoundaryExtension

end TauCeti.PDE

end
