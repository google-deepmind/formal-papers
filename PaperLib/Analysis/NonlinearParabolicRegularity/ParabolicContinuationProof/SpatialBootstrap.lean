module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.BoundaryBootstrap
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.DomainDirichletSolver
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.IntSpBoot
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.MaximalContinuation
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.MaximalGlue
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.NonlinearShortTime
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SeeleyCorner
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.Symmetrization
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.TimeHierarchy

/-!
# Gerhardt–Lunardi Short-Time Smooth Existence and Maximal Parabolic Continuation

Assembles the complete proof `gerhardtLunardi_maximal_parabolic_continuation_proof` (in Lean with
standard axioms) of the Gerhardt–Lunardi maximal continuation theorem for autonomous smooth
uniformly parabolic nonlinear Dirichlet problems on smooth bounded domains `Q ⊂ ℝⁿ` (`0 < n`),
combining:

1. Matrix symmetrization (`Symmetrization`).
2. Frozen-coefficient linear Dirichlet solver (`DomainDirichletSolver`) and short-time
   `C^{2, 1/2}` Nemytskii contraction (`NonlinearShortTime`).
3. Infinite-order time-differentiated hierarchy (`TimeHierarchy`).
4. Interior and boundary all-order spatial-temporal regularity bootstraps and Seeley extensions
   (`IntSpBoot`, `BoundaryBootstrap`, `SeeleyCorner`).
5. Finite spatial `C^∞` partition-of-unity gluing (`MaximalGlue`) and maximal continuation
   assembly (`MaximalContinuation`).

## Main declarations

* `TauCeti.PDE.gerhardtLunardi_maximal_parabolic_continuation_proof`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
  PaperLib.Analysis.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

/-! ### Section 1: Open jet-pullback smoothness helpers -/

section SpatialAssemblyHelpers

variable {n : ℕ}

private lemma contDiffAt_jetOf_fn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y ↦ (y, f y, gradient f y, hessianMatrix f y)) x := by
  have hgrad : ContDiffAt ℝ ∞ (gradient f) x := by
    have heq : gradient f = fun y ↦ gradOfCLM (fderiv ℝ f y) := by
      ext y k; rw [← gradOfCLM_fderiv]
    rw [heq]
    exact gradOfCLM.contDiff.contDiffAt.comp x (hf.fderiv_right (m := ∞) (by simp))
  have hhess : ContDiffAt ℝ ∞ (hessianMatrix f) x := by
    have heq : hessianMatrix f = fun y ↦ hessOfCLM (fderiv ℝ (fderiv ℝ f) y) := by
      ext y i j; rw [hessianMatrix_apply, hessOfCLM_apply]
    rw [heq]
    exact hessOfCLM.contDiff.contDiffAt.comp x
      ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))
  exact contDiffAt_id.prodMk (hf.prodMk (hgrad.prodMk hhess))

private lemma hasDerivAt_const_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q e : E) : HasDerivAt (fun s : ℝ ↦ q + s • e) e 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q

private lemma matrixPartialDeriv_eq_fderiv_on_open
    {Ω_jet : Set (BootJetSpace n)} (hΩ : IsOpen Ω_jet)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : BootJetSpace n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {q : BootJetSpace n} (hq : q ∈ Ω_jet) (i j : Fin n) :
    matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2 i j =
      fderiv ℝ (fun q' : BootJetSpace n ↦ F q'.1 q'.2.1 q'.2.2.1 q'.2.2.2) q
        (0, 0, 0, Matrix.single i j (1 : ℝ)) := by
  rw [matrixPartialDeriv_apply]
  let e_ij : BootJetSpace n := (0, 0, 0, Matrix.single i j (1 : ℝ))
  have hγ := hasDerivAt_const_add_smul q e_ij
  have h0 : q + (0 : ℝ) • e_ij = q := by rw [zero_smul, add_zero]
  have hF_at : ContDiffAt ℝ ∞ (fun q' : BootJetSpace n ↦ F q'.1 q'.2.1 q'.2.2.1 q'.2.2.2) q :=
    hF_sm.contDiffAt (hΩ.mem_nhds hq)
  have hfd_F := (hF_at.differentiableAt (by simp)).hasFDerivAt
  rw [← h0] at hfd_F
  have hd := hfd_F.comp_hasDerivAt 0 hγ
  have heq : (fun s : ℝ ↦ F q.1 q.2.1 q.2.2.1 (q.2.2.2 + s • Matrix.single i j (1 : ℝ))) =
      fun s : ℝ ↦ (fun q' : BootJetSpace n ↦ F q'.1 q'.2.1 q'.2.2.1 q'.2.2.2) (q + s • e_ij) := by
    ext s; simp [e_ij]
  rw [heq]
  change deriv ((fun q' : BootJetSpace n ↦ F q'.1 q'.2.1 q'.2.2.1 q'.2.2.2) ∘
    fun s : ℝ ↦ q + s • e_ij) 0 = _
  rw [hd.deriv, h0]
  rfl

end SpatialAssemblyHelpers

/-! ### Section 2: Gerhardt–Lunardi maximal continuation theorem -/

section MaximalContinuationMain

variable {n : ℕ}

/-- **Gerhardt–Lunardi short-time existence and maximal continuation alternative** (Lunardi 1995,
Ch. 8; Gerhardt 2006, Ch. 2): short-time smooth existence and maximal continuation on
`closure Q × [0, T_max)` for autonomous smooth nonlinear parabolic IBVPs with smooth compatible
uniformly elliptic initial data. -/
theorem gerhardtLunardi_maximal_parabolic_continuation_proof
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x) (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀)
    (hpar_init : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x))) :
    HasMaximalParabolicContinuation ∞ Q
      {q | (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈ Ω_jet}
      (fun x _t z p r ↦ F x z p r) (fun x _t ↦ g x) u₀ := by
  classical
  refine hasMaximalParabolicContinuationFrom_of_symmJetOp hΩ hF_sm ?_
  let Ω_s := symmJetDomain Ω_jet
  let F_s := symmJetOp F
  have hΩ_s : IsOpen Ω_s := isOpen_symmJetDomain hΩ
  have hF_s_sm : ContDiffOn ℝ ∞
      (fun q : BootJetSpace n ↦ F_s q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_s :=
    contDiffOn_symmJetOp hF_sm
  have hF_s_symm : ∀ x z p (R : Matrix (Fin n) (Fin n) ℝ),
      (x, z, p, R) ∈ Ω_s → (matrixPartialDeriv (F_s x z p) R).IsSymm := fun x z p R _ ↦
    matrixPartialDeriv_symmJetOp_isSymm F x z p R
  have hcompat_s : SatisfiesNonlinearParabolicCompatibility Q U_init F_s g u₀ :=
    satisfiesNonlinearParabolicCompatibility_symmJetOp hcompat
  have hjet_init_s : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_s :=
    fun x hx ↦ mem_symmJetDomain_of_isSymm (hjet_init x hx)
      (hessianMatrix_isSymm ((hu₀_sm x (hcl_init hx)).of_le (by simp)))
  have hpar_init_s : ∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F_s x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x)) := by
    intro x hx
    have hpar := hpar_init x hx
    have hR : (hessianMatrix u₀ x).IsSymm :=
      hessianMatrix_isSymm ((hu₀_sm x (hcl_init hx)).of_le (by simp))
    have hP : (matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x)).IsSymm :=
      (isUniformlyParabolicMatrix_iff.mp hpar).2.2.1
    rw [matrixPartialDeriv_symmJetOp_eq_of_mem hΩ hF_sm (hjet_init x hx) hR hP]
    exact hpar
  refine hasMaximalParabolicContinuationFrom_of_shortTime hn hQ hΩ_s hF_s_sm hU_init hcl_init
    hg_sm hu₀_sm hcompat_s hjet_init_s hlam hLam hpar_init_s ?_
  intro U_cur u_cur lam_cur Lam_cur hU_cur hcl_cur hU_sub hu_cur_sm hcompat_cur hjet_cur
    hlam_cur hLam_cur hpar_cur
  let jetOfCur : EuclideanSpace ℝ (Fin n) → BootJetSpace n := fun x ↦
    (x, u_cur x, gradient u_cur x, hessianMatrix u_cur x)
  have hjet_cont_U : ContinuousOn jetOfCur U_cur := fun x hx ↦
    (contDiffAt_jetOf_fn (hu_cur_sm x hx)).continuousAt.continuousWithinAt
  let V_cur : Set (EuclideanSpace ℝ (Fin n)) := U_cur ∩ jetOfCur ⁻¹' Ω_s
  have hV_open : IsOpen V_cur :=
    ContinuousOn.isOpen_inter_preimage hjet_cont_U hU_cur hΩ_s
  have hV_sub_U : V_cur ⊆ U_cur := Set.inter_subset_left
  have hcl_V : closure Q ⊆ V_cur := fun x hx ↦ ⟨hcl_cur hx, hjet_cur x hx⟩
  let a₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    matrixPartialDeriv (F_s x (u_cur x) (gradient u_cur x)) (hessianMatrix u_cur x)
  have ha₀_sm : ∀ x ∈ V_cur, ∀ i j : Fin n, ContDiffAt ℝ 1 (fun y ↦ a₀ y i j) x := by
    intro x hx i j
    have hev : (fun y ↦ a₀ y i j) =ᶠ[𝓝 x] fun y ↦
        fderiv ℝ (fun q : BootJetSpace n ↦ F_s q.1 q.2.1 q.2.2.1 q.2.2.2) (jetOfCur y)
          (0, 0, 0, Matrix.single i j (1 : ℝ)) := by
      filter_upwards [hV_open.mem_nhds hx] with y hy
      exact matrixPartialDeriv_eq_fderiv_on_open hΩ_s hF_s_sm hy.2 i j
    have hF_fd : ContDiffAt ℝ ∞
        (fun q : BootJetSpace n ↦
          fderiv ℝ (fun q' : BootJetSpace n ↦ F_s q'.1 q'.2.1 q'.2.2.1 q'.2.2.2) q
            (0, 0, 0, Matrix.single i j (1 : ℝ)))
        (jetOfCur x) :=
      (((hF_s_sm.contDiffAt (hΩ_s.mem_nhds hx.2)).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const)
    have hcd_inf := hF_fd.comp x (contDiffAt_jetOf_fn (hu_cur_sm x (hV_sub_U hx)))
    exact (hcd_inf.of_le (by simp)).congr_of_eventuallyEq hev
  have hlin := exists_domain_dirichlet_solver_frozen hn hQ hV_open hcl_V a₀ ha₀_sm hlam_cur
    hLam_cur hpar_cur
  obtain ⟨τ₀, hτ₀, hτ₀_le, K_tube, hK_comp, hK_sub, u, hu_init, hu_bc, hu_mem, hu_pde, hu_par⟩ :=
    exists_shortTime_c2alpha_of_linear_solver hn hQ hΩ_s hF_s_sm hF_s_symm hU_cur hcl_cur
      hu_cur_sm hcompat_cur hjet_cur hlam_cur hLam_cur
      hpar_cur hlin one_pos
  obtain ⟨V_jet, F_ext, τ₁, hτ₁, _, K_u, δ_par, w, hV_jet_open, hKV_jet, _, hF_cd, hF_cs,
      hF_eq, _, hKu_sub, hδ_par, hKu_par, hKu_thick, _, hw_mem, hw_pde, hw_succ, hw_init,
      hw_kbc, hw_0bc⟩ :=
    exists_time_hierarchy_of_c2alpha hn hQ hΩ_s hF_s_sm hU_cur hcl_cur hu_cur_sm hcompat_cur
      hK_comp hK_sub hτ₀ hτ₀_le u hu_init hu_bc hu_mem hu_pde (half_pos hlam_cur)
      (by linarith) hu_par.1
  have hw_init_sm : ∀ k, ∀ x ∈ V_cur, ContDiffAt ℝ ∞ (uCoeff F_s u_cur k) x := fun k x hx ↦
    contDiffAt_uCoeff hΩ_s hF_s_sm (fun y hy ↦ hu_cur_sm y (hV_sub_U hy))
      (fun y hy ↦ hy.2) k hx
  have hKu_par_Fs : ∀ q ∈ K_u, IsUniformlyParabolicMatrix (lam_cur / 2) (2 * Lam_cur)
      (matrixPartialDeriv (F_s q.1 q.2.1 q.2.2.1) q.2.2.2) := by
    intro q hq
    have hqV : q ∈ V_jet := hKV_jet (hKu_sub hq)
    have hmat : matrixPartialDeriv (F_s q.1 q.2.1 q.2.2.1) q.2.2.2 =
        matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 := by
      ext i j
      rw [matrixPartialDeriv_apply, matrixPartialDeriv_apply]
      have hcont : Continuous (fun R : Matrix (Fin n) (Fin n) ℝ ↦
          ((q.1, q.2.1, q.2.2.1, R) : BootJetSpace n)) :=
        continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hmem_nhds : {R : Matrix (Fin n) (Fin n) ℝ | (q.1, q.2.1, q.2.2.1, R) ∈ V_jet} ∈
          𝓝 q.2.2.2 := (hV_jet_open.preimage hcont).mem_nhds hqV
      have hev_R : (fun R ↦ F_s q.1 q.2.1 q.2.2.1 R) =ᶠ[𝓝 q.2.2.2]
          fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R) := by
        filter_upwards [hmem_nhds] with R hR
        exact (hF_eq (q.1, q.2.1, q.2.2.1, R) hR).symm
      have hev_s : (fun s : ℝ ↦ F_s q.1 q.2.1 q.2.2.1
            (q.2.2.2 + s • Matrix.single i j (1 : ℝ))) =ᶠ[𝓝 0]
          fun s : ℝ ↦ F_ext (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j (1 : ℝ)) := by
        have htend : Filter.Tendsto (fun s : ℝ ↦ q.2.2.2 + s • Matrix.single i j (1 : ℝ))
            (𝓝 0) (𝓝 q.2.2.2) := by
          have hlin : Continuous (fun s : ℝ ↦ q.2.2.2 + s • Matrix.single i j (1 : ℝ)) :=
            continuous_const.add (continuous_id.smul continuous_const)
          simpa using hlin.tendsto 0
        exact htend.eventually hev_R
      exact hev_s.deriv_eq
    rw [hmat]
    exact hKu_par q hq
  by_cases hQ_emp : (closure Q).Nonempty
  · have hloc_ext : ∀ p : closure Q, ∃ r > 0, ∃ δ > 0, δ < τ₁ ∧
        ∃ u_ext : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
          ContDiffOn ℝ ∞ u_ext (ball p.val r ×ˢ Ioo (-δ) δ) ∧
          ∀ x ∈ ball p.val r ∩ closure Q, ∀ t ∈ Ico (0 : ℝ) δ,
            u_ext (x, t) = w 0 (slabMk x (projIcc 0 τ₁ hτ₁.le t)) := by
      rintro ⟨x₀, hx₀_cl⟩
      by_cases hx₀_Q : x₀ ∈ Q
      · obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hQ.isOpen x₀ hx₀_Q
        have hr₀_cl : ball x₀ r₀ ⊆ closure Q := hr₀_sub.trans subset_closure
        have hw_init_Q : ∀ k, ∀ y ∈ ball x₀ r₀,
            ContDiffAt ℝ ∞ (fun z ↦ w k (slabMk z ⟨0, left_mem_Icc.mpr hτ₁.le⟩)) y :=
          fun k y hy ↦ by
            have hev : (fun z ↦ w k (slabMk z ⟨0, left_mem_Icc.mpr hτ₁.le⟩)) =ᶠ[𝓝 y]
                uCoeff F_s u_cur k :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ hw_init k z (hr₀_cl hz)
            exact (hw_init_sm k y (hcl_V (hr₀_cl hy))).congr_of_eventuallyEq hev
        obtain ⟨D, hD_cont, hu_cd_int, hD_eq, hD0⟩ := interior_spatial_bootstrap hF_cd hF_cs
          (half_pos hlam_cur) (by linarith) hδ_par hKu_par hKu_thick hτ₁ w hr₀_pos
          (fun y hy t ↦ hw_mem y (hr₀_cl hy) t)
          (fun y hy t ↦ hw_pde y (hr₀_cl hy) t)
          (fun k y hy t ↦ hw_succ k y (hr₀_cl hy) t)
          hw_init_Q
        have hD_cont' : ∀ m, ContinuousOn (D m) (ball x₀ (r₀ / 2) ×ˢ Ico 0 τ₁) := fun m ↦
          (hD_cont m).mono (Set.prod_mono ball_subset_closedBall Subset.rfl)
        have hD0' : ∀ z ∈ ball x₀ (r₀ / 2) ×ˢ Ico 0 τ₁,
            D 0 z ![] = w 0 (slabMk z.1 (projIcc 0 τ₁ hτ₁.le z.2)) := fun z hz ↦ by
          rw [projIcc_of_mem hτ₁.le (Ico_subset_Icc_self hz.2)]
          exact hD0 z.1 (ball_subset_closedBall hz.1) ⟨z.2, hz.2⟩
        obtain ⟨r, hr_pos, δ, hδ_pos, hδ_lt, _, u_ext, hu_cd, hu_eq⟩ :=
          exists_contDiffAt_halfTime_seeley_extension isOpen_ball
            (mem_ball_self (half_pos hr₀_pos)) hτ₁ hD_cont' hu_cd_int hD_eq hD0'
        exact ⟨r, hr_pos, δ, hδ_pos, hδ_lt, u_ext, hu_cd, fun x hx t ht ↦ hu_eq (x, t) ⟨hx.1, ht⟩⟩
      · have hx₀_fr : x₀ ∈ frontier Q := ⟨hx₀_cl, by rwa [hQ.isOpen.interior_eq]⟩
        exact exists_boundary_smooth_extension hn hQ hΩ_s hF_s_sm hU_init hV_open hcl_V
          (hV_sub_U.trans hU_sub) hg_sm hx₀_fr (hKu_sub.trans hK_sub)
          (half_pos hlam_cur) (by linarith) hKu_par_Fs hτ₁ w hw_mem
          (fun x hx t ↦ by
            rw [hw_pde x hx t]
            exact hF_eq _ (hKV_jet (hKu_sub (hw_mem x hx t))))
          hw_succ (uCoeff F_s u_cur) hw_init_sm hw_init hw_0bc hw_kbc
    choose r_pt hr_pt δ_pt hδ_pt hδ_lt u_pt hu_cd hu_eq using hloc_ext
    obtain ⟨s, hs⟩ := hQ.isCompact_closure.elim_finite_subcover
      (fun p : closure Q ↦ ball p.val (r_pt p)) (fun _ ↦ isOpen_ball)
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pt ⟨x, hx⟩)⟩
    obtain ⟨x_any, hx_any⟩ := hQ_emp
    have hs_ne : s.Nonempty := by
      have hx_cov := hs hx_any
      simp only [mem_iUnion] at hx_cov
      rcases hx_cov with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
    let N : ℕ := s.card
    have hN_pos : 0 < N := hs_ne.card_pos
    let pts : Fin N → closure Q := fun i ↦ (s.equivFin.symm i).val
    let W : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ ball (pts i).val (r_pt (pts i))
    have hW_cov : closure Q ⊆ ⋃ i : Fin N, W i := fun x hx ↦ by
      have hx' := hs hx
      simp only [mem_iUnion] at hx'
      rcases hx' with ⟨p, hps, hxp⟩
      refine mem_iUnion.mpr ⟨s.equivFin ⟨p, hps⟩, ?_⟩
      simpa [W, pts] using hxp
    obtain ⟨U_star, α, hU_star, hcl_Ustar, _, hα_cd, hα_supp, hα_sum, _⟩ :=
      exists_spatial_pou_of_compact hQ.isCompact_closure hV_open hcl_V (fun _ ↦ isOpen_ball) hW_cov
    let i₀ : Fin N := ⟨0, hN_pos⟩
    let δ_min : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ δ_pt (pts i))
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pt (pts i)
    have hδ_min_le : ∀ i, δ_min ≤ δ_pt (pts i) := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
    have hδ_min_lt : δ_min < τ₁ := (hδ_min_le i₀).trans_lt (hδ_lt (pts i₀))
    let T : ℝ := δ_min / 2
    have hT_pos : 0 < T := half_pos hδ_min_pos
    have hT_lt_min : T < δ_min := half_lt_self hδ_min_pos
    have hT_lt_τ₁ : T < τ₁ := hT_lt_min.trans hδ_min_lt
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x t ↦ ∑ i : Fin N, α i x * u_pt (pts i) (x, t)
    have hv_cd : ∀ z ∈ closure Q ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z := by
      intro z hz
      have hfun : uncurry v = fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ∑ i : Fin N, α i p.1 * u_pt (pts i) p := rfl
      rw [hfun]
      refine ContDiffAt.sum fun i _ ↦ ?_
      by_cases hxW : z.1 ∈ W i
      · have hα_at : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ α i p.1) z :=
          ((hα_cd i).contDiffAt (hU_star.mem_nhds (hcl_Ustar hz.1))).comp z contDiffAt_fst
        have hz_dom : z ∈ W i ×ˢ Ioo (-(δ_pt (pts i))) (δ_pt (pts i)) :=
          ⟨hxW, ⟨by linarith [hz.2.1, hδ_pt (pts i)],
            hz.2.2.trans_lt (hT_lt_min.trans_le (hδ_min_le i))⟩⟩
        have hu_at : ContDiffAt ℝ ∞ (u_pt (pts i)) z :=
          (hu_cd (pts i)).contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hz_dom)
        exact hα_at.mul hu_at
      · have hx_nsupp : z.1 ∉ tsupport (α i) := fun hmem ↦ hxW (hα_supp i hmem)
        have hev0 : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ α i p.1 * u_pt (pts i) p) =ᶠ[𝓝 z]
            0 := by
          have hnb : (tsupport (α i))ᶜ ×ˢ (univ : Set ℝ) ∈ 𝓝 z :=
            ((isClosed_tsupport (α i)).isOpen_compl.prod isOpen_univ).mem_nhds ⟨hx_nsupp, trivial⟩
          filter_upwards [hnb] with p hp
          have h0 : α i p.1 = 0 := image_eq_zero_of_notMem_tsupport hp.1
          simp [h0]
        exact contDiffAt_const.congr_of_eventuallyEq hev0
    have hv_eq_w0 : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 δ_min,
        v x t = w 0 (slabMk x (projIcc 0 τ₁ hτ₁.le t)) := by
      intro x hx t ht
      have hterm : ∀ i : Fin N,
          α i x * u_pt (pts i) (x, t) = α i x * w 0 (slabMk x (projIcc 0 τ₁ hτ₁.le t)) :=
        fun i ↦ by
          by_cases hxW : x ∈ W i
          · rw [hu_eq (pts i) x ⟨hxW, hx⟩ t ⟨ht.1, ht.2.trans_le (hδ_min_le i)⟩]
          · have h0 : α i x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxW (hα_supp i hmem)
            simp [h0]
      dsimp only [v]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, hα_sum x (hcl_Ustar hx),
        one_mul]
    have hv_grad_hess : ∀ t ∈ Icc 0 T,
        (∀ x ∈ closure Q, gradient (fun y ↦ v y t) x =
          gradient (fun y ↦ w 0 (slabMk y (projIcc 0 τ₁ hτ₁.le t))) x) ∧
        (∀ x ∈ closure Q, hessianMatrix (fun y ↦ v y t) x =
          hessianMatrix (fun y ↦ w 0 (slabMk y (projIcc 0 τ₁ hτ₁.le t))) x) := by
      intro t ht
      have ht_icc : t ∈ Icc 0 τ₁ := ⟨ht.1, ht.2.trans hT_lt_τ₁.le⟩
      refine eqOn_grad_hess_of_eqOn_closure hQ.isOpen ?_ ?_ fun y hy ↦
        hv_eq_w0 y hy t ⟨ht.1, ht.2.trans_lt hT_lt_min⟩
      · intro x hx
        have hcomp : ContDiffAt ℝ ∞ (fun y ↦ uncurry v (y, t)) x :=
          (hv_cd (x, t) ⟨hx, ht⟩).comp (g := uncurry v) x (contDiffAt_id.prodMk contDiffAt_const)
        exact hcomp.of_le (by simp)
      · intro x _
        exact ((w 0).contDiff_spatialSlice (projIcc 0 τ₁ hτ₁.le t)).contDiffAt
    refine ⟨T, v, hT_pos, hv_cd, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx t ht
      have heq_v := hv_eq_w0 x hx t ⟨ht.1, ht.2.trans_lt hT_lt_min⟩
      have heq_g := (hv_grad_hess t ht).1 x hx
      have heq_h := (hv_grad_hess t ht).2 x hx
      rw [heq_v, heq_g, heq_h]
      exact hK_sub (hKu_sub (hw_mem x hx _))
    · intro x hx t ht
      have hx_cl : x ∈ closure Q := subset_closure hx
      have ht_icc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
      have ht_icc1 : t ∈ Icc 0 τ₁ := ⟨ht.1.le, (ht.2.trans_lt hT_lt_τ₁).le⟩
      have hev : (fun s ↦ v x s) =ᶠ[𝓝 t]
          fun s ↦ w 0 (slabMk x (projIcc 0 τ₁ hτ₁.le s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans_lt hT_lt_min⟩] with s hs
        exact hv_eq_w0 x hx_cl s ⟨hs.1.le, hs.2⟩
      have htd := ((w 0).hasTimeDerivWithinAt x ⟨t, ht_icc1⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_lt hT_lt_τ₁))
      have htd' : HasDerivAt (v x) (timeDerivL (w 0) (slabMk x ⟨t, ht_icc1⟩)) t :=
        htd.congr_of_eventuallyEq (by simpa [timeExtension_def] using hev)
      rw [htd'.deriv, hw_pde x hx_cl _, hF_eq _ (hKV_jet (hKu_sub (hw_mem x hx_cl _)))]
      have heq_v := hv_eq_w0 x hx_cl t ⟨ht.1.le, ht.2.trans_lt hT_lt_min⟩
      rw [projIcc_of_mem hτ₁.le ht_icc1] at heq_v
      have heq_g := (hv_grad_hess t ht_icc).1 x hx_cl
      have heq_h := (hv_grad_hess t ht_icc).2 x hx_cl
      rw [projIcc_of_mem hτ₁.le ht_icc1] at heq_g heq_h
      simp only [bootJetOf_apply, jet4Of_apply]
      rw [heq_v, heq_g, heq_h]
    · intro x hx
      rw [hv_eq_w0 x hx 0 ⟨le_rfl, hδ_min_pos⟩, projIcc_of_mem hτ₁.le (left_mem_Icc.mpr hτ₁.le)]
      simpa using hw_init 0 x hx
    · intro x hx t ht
      rw [hv_eq_w0 x (frontier_subset_closure hx) t ⟨ht.1, ht.2.trans_lt hT_lt_min⟩]
      exact hw_0bc x hx _
    · intro x hx t ht
      refine ⟨lam_cur / 2, 2 * Lam_cur, ?_⟩
      have heq_v := hv_eq_w0 x hx t ⟨ht.1, ht.2.trans_lt hT_lt_min⟩
      have heq_g := (hv_grad_hess t ht).1 x hx
      have heq_h := (hv_grad_hess t ht).2 x hx
      rw [heq_v, heq_g, heq_h]
      exact hKu_par_Fs _ (hw_mem x hx _)
  · refine ⟨1, fun _ _ ↦ 0, zero_lt_one, fun _ hx ↦ (hQ_emp ⟨_, hx.1⟩).elim,
      fun _ hx ↦ (hQ_emp ⟨_, hx⟩).elim, fun x hx ↦ (hQ_emp ⟨x, subset_closure hx⟩).elim,
      fun _ hx ↦ (hQ_emp ⟨_, hx⟩).elim, fun _ hx ↦ (hQ_emp ⟨_, frontier_subset_closure hx⟩).elim,
      fun _ hx ↦ (hQ_emp ⟨_, hx⟩).elim⟩

end MaximalContinuationMain

end TauCeti.PDE

end
