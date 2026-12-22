module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.DomainDirichletSolver
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.JetLocalization
public import
  PaperLib.Analysis.PDE.NonlinearParabolicRegularity.ParabolicContinuationProof.TimeLinearStep

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction

/-!
# All-Order Time-Derivative Hierarchy for `C^{2, 1/2}` Parabolic Solutions

Constructs the infinite sequence of time derivatives `w : ℕ → ParabolicC2HolderSpace (1 / 2)`
of a short-time `C^{2, 1/2}` solution `u` to an autonomous smooth uniformly parabolic Dirichlet
IBVP on a fixed short-time slab `closure Q × [0, τ₁]`, proving `w (k + 1) = timeDerivL (w k)`
via `TimeQuotient.timeDerivL_eq_of_nonlinear_step` (`k = 0`) and
`TimeLinearStep.timeDerivL_eq_of_linear_step` (`k ≥ 1`), with `w k (·, 0) = uCoeff F u₀ k` and
`w (k + 1)|_{frontier Q} = 0`.

## Main declarations

* `TauCeti.PDE.exists_time_hierarchy_of_c2alpha`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology Finset TauCeti ParabolicSpaceTime
open ParabolicC2HolderSpace PaperLib.Analysis.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

/-! ### Section 1: `ΦStep` Hölder lift and recursive state invariant -/

section TimeHierarchyHelpers

private lemma fderiv_lipschitz_of_bounds'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} (hH_cd : ContDiff ℝ ∞ H) {M₂ : ℝ}
    (hbd : ∀ q, ‖fderiv ℝ (fderiv ℝ H) q‖ ≤ M₂) (v q₁ q₂ : E) :
    |fderiv ℝ H q₁ v - fderiv ℝ H q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂ := by
  rw [← Real.norm_eq_abs, ← _root_.sub_apply, dist_eq_norm]
  have hmvt : ‖fderiv ℝ H q₁ - fderiv ℝ H q₂‖ ≤ M₂ * ‖q₁ - q₂‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ ((hH_cd.fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ ↦ hbd z) convex_univ (mem_univ q₂) (mem_univ q₁)
  exact ((fderiv ℝ H q₁ - fderiv ℝ H q₂).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right hmvt (norm_nonneg v)).trans_eq (by ring))

private lemma holderSpace_ΦStep_lift' {Q U_ok : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_ok) (hcl : closure Q ⊆ U_ok)
    {F_ext : BootJetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {τ : ℝ} (hτ : 0 < τ) (m : ℕ)
    (W : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ∃ fH : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
        fH (slabMk x t) = ΦStep F_ext (m + 1) (fun i : Fin (m + 1) ↦
          if i.val = 0 then bootJetOf (W 0) x t else δJet (W i.val) (slabMk x t)) := by
  obtain ⟨J₀, hJ₀⟩ := exists_bootJetCutH hQ hU hcl hτ (W 0)
  let J_i : Fin (m + 1) →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) (BootJetSpace n) :=
    fun i ↦ if i.val = 0 then J₀ else δJetHolder (W i.val)
  let M_i : ℝ := ∑ i : Fin (m + 1), ‖J_i i‖
  let fBCF : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ (Fin (m + 1) → BootJetSpace n) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p i ↦ J_i i p)
      (continuous_pi fun i ↦ (J_i i).continuous) M_i fun p ↦
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun i ↦ by
        rw [← HolderSpace.toBoundedContinuousFunction_apply]
        exact ((J_i i).toBoundedContinuousFunction.norm_coe_le_norm p).trans
          ((J_i i).norm_toBoundedContinuousFunction_le.trans
            (Finset.single_le_sum (fun j _ ↦ norm_nonneg (J_i j)) (Finset.mem_univ i)))
  have hhold : HolderWith (∑ i : Fin (m + 1), ‖J_i i‖₊) (1 / 2 : ℝ≥0) (fBCF : _ → _) := by
    intro p q
    rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_sum, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [coe_nnNorm]
    change ‖(fun i ↦ J_i i p - J_i i q)‖ ≤
      (∑ i : Fin (m + 1), ‖J_i i‖) * dist p q ^ (1 / 2 : ℝ)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Real.rpow_nonneg dist_nonneg _))]
    intro i
    have hi : ‖J_i i p - J_i i q‖ ≤ ‖J_i i‖ * dist p q ^ (1 / 2 : ℝ) := by
      have h' := (J_i i).holderWith_nnnorm p q
      rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
          (Real.rpow_nonneg dist_nonneg _))] at h'
      simpa only [coe_nnNorm] using h'
    have hle : ‖J_i i‖ ≤ ∑ j : Fin (m + 1), ‖J_i j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (J_i j)) (Finset.mem_univ i)
    exact hi.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg _))
  let J_vec : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (Fin (m + 1) → BootJetSpace n) :=
    HolderSpace.ofBoundedContinuousFunction fBCF hhold.memHolder
  obtain ⟨fH, hfH⟩ := holderSpace_comp_contDiff_of_finiteDimensional
    ((contDiff_ΦStep hF_cd (m + 1)).of_le (by simp)) J_vec
  refine ⟨fH, fun x hx t ↦ ?_⟩
  rw [hfH]
  congr 1; funext i
  rw [HolderSpace.ofBoundedContinuousFunction_apply]
  dsimp only [fBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup, J_i]
  split_ifs with h0
  · rw [hJ₀ x hx t]
  · rw [δJetHolder_apply]

private structure TimeSeqState
    {Q : Set (EuclideanSpace ℝ (Fin n))} {F_ext : BootJetSpace n → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {τ₁ : ℝ} {hτ₁ : 0 < τ₁}
    (w₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁) (m : ℕ) where
  seq : Fin (m + 1) → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁
  base : seq 0 = w₀
  init : ∀ j : Fin (m + 1), ∀ x ∈ closure Q,
    seq j (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) = uCoeff F u₀ j.val x
  succ : ∀ j : Fin m, ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
    seq j.succ (slabMk x t) = timeDerivL (seq j.castSucc) (slabMk x t)
  bc0 : ∀ j : Fin (m + 1), 1 ≤ j.val → ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁,
    seq j (slabMk x t) = 0
  pde : ∀ j : Fin (m + 1), 1 ≤ j.val → ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
    timeDerivL (seq j) (slabMk x t) -
      (∑ i : Fin n, ∑ j' : Fin n,
          fderiv ℝ F_ext (bootJetOf (seq 0) x t) (0, 0, 0, Matrix.single i j' 1) *
            spatialSecondFDerivL (seq j) (slabMk x t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j' 1) +
        ∑ i : Fin n,
          fderiv ℝ F_ext (bootJetOf (seq 0) x t) (0, 0, EuclideanSpace.single i 1, 0) *
            spatialFDerivL (seq j) (slabMk x t) (EuclideanSpace.single i 1) +
        fderiv ℝ F_ext (bootJetOf (seq 0) x t) (0, 1, 0, 0) * seq j (slabMk x t)) =
      ΦStep F_ext j.val (fun i : Fin j.val ↦
        if i.val = 0 then bootJetOf (seq 0) x t
        else δJet (seq ⟨i.val, by omega⟩) (slabMk x t))

end TimeHierarchyHelpers

/-! ### Section 2: All-order time-derivative bootstrap theorem -/

section TimeHierarchyMain

/-- **All-order time-derivative bootstrap**: given a short-time `C^{2, 1/2}` solution `u` to an
autonomous smooth uniformly parabolic Dirichlet IBVP on `closure Q × [0, τ₀]` (`τ₀ ≤ 1`),
produces an open jet neighborhood `V_jet ⊇ K_tube`, a smooth compactly supported extension `F_ext`
agreeing with `F` on `V_jet`, a possibly shorter time `0 < τ₁ ≤ τ₀`, and the infinite sequence
`w : ℕ → ParabolicC2HolderSpace (1 / 2)` on `[0, τ₁]` with `w 0 = u|_{[0, τ₁]}`,
`w (k + 1) = timeDerivL (w k)` on `closure Q × [0, τ₁]`, `w k (·, 0) = uCoeff F u₀ k`, and
`w (k + 1)|_{frontier Q} = 0`. -/
theorem exists_time_hierarchy_of_c2alpha (hn : 0 < n)
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {Ω_jet : Set (BootJetSpace n)} (hΩ : IsOpen Ω_jet)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    {K_tube : Set (BootJetSpace n)} (hK_comp : IsCompact K_tube) (hK_sub : K_tube ⊆ Ω_jet)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ₀_le : τ₀ ≤ 1)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₀)
    (hu_init : ∀ x ∈ closure Q, u (slabMk x ⟨0, left_mem_Icc.mpr hτ₀.le⟩) = u₀ x)
    (hu_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₀, u (slabMk x t) = g x)
    (hu_mem : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₀, bootJetOf u x t ∈ K_tube)
    (hu_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₀,
      timeDerivL u (slabMk x t) = F x (u (slabMk x t))
        (gradient (fun y ↦ u (slabMk y t)) x) (hessianMatrix (fun y ↦ u (slabMk y t)) x))
    {lam₁ Lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    (hu_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₀, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (F x (u (slabMk x t)) (gradient (fun y ↦ u (slabMk y t)) x))
        (hessianMatrix (fun y ↦ u (slabMk y t)) x))) :
    ∃ (V_jet : Set (BootJetSpace n)) (F_ext : BootJetSpace n → ℝ)
      (τ₁ : ℝ) (hτ₁ : 0 < τ₁) (hτ₁_le : τ₁ ≤ τ₀)
      (K_u : Set (BootJetSpace n)) (δ_par : ℝ)
      (w : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁),
      IsOpen V_jet ∧ K_tube ⊆ V_jet ∧ V_jet ⊆ Ω_jet ∧
      ContDiff ℝ ∞ F_ext ∧ HasCompactSupport F_ext ∧
      (∀ q ∈ V_jet, F_ext q = F q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      IsCompact K_u ∧ K_u ⊆ K_tube ∧ 0 < δ_par ∧
      (∀ q ∈ K_u, IsUniformlyParabolicMatrix lam₁ Lam₁
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2)) ∧
      (∀ q₀ ∈ K_u, ∀ q : BootJetSpace n, dist q q₀ ≤ δ_par → ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2) ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
        w 0 (slabMk x t) = u (slabMk x ⟨t.val, t.property.1, t.property.2.trans hτ₁_le⟩)) ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, bootJetOf (w 0) x t ∈ K_u) ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
        timeDerivL (w 0) (slabMk x t) = F_ext (bootJetOf (w 0) x t)) ∧
      (∀ k, ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
        w (k + 1) (slabMk x t) = timeDerivL (w k) (slabMk x t)) ∧
      (∀ k, ∀ x ∈ closure Q,
        w k (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) = uCoeff F u₀ k x) ∧
      (∀ k, 1 ≤ k → ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁, w k (slabMk x t) = 0) ∧
      (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁, w 0 (slabMk x t) = g x) := by
  classical
  obtain ⟨F_ext, hF_cd, hF_cs, _, _, hF_ev⟩ :=
    hF_sm.exists_contDiff_eventuallyEq_on_isCompact hK_comp hΩ hK_sub
  let V_jet : Set (BootJetSpace n) :=
    Ω_jet ∩ interior { q : BootJetSpace n | F_ext q = F q.1 q.2.1 q.2.2.1 q.2.2.2 }
  have hV_open_jet : IsOpen V_jet := hΩ.inter isOpen_interior
  have hKV_jet : K_tube ⊆ V_jet := fun q hq ↦
    ⟨hK_sub hq, mem_interior_iff_mem_nhds.mpr (hF_ev q hq)⟩
  have hV_sub_jet : V_jet ⊆ Ω_jet := Set.inter_subset_left
  have hF_eq : ∀ q ∈ V_jet, F_ext q = F q.1 q.2.1 q.2.2.1 q.2.2.2 := fun q hq ↦
    interior_subset hq.2
  have hu₀_cdOn : ContDiffOn ℝ ∞ u₀ U_init := fun x hx ↦ (hu₀_sm x hx).contDiffWithinAt
  have hjet₀_cont : ContinuousOn (fun x ↦ (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)) U_init := by
    have h1 : ContinuousOn u₀ U_init := hu₀_cdOn.continuousOn
    have h2 : ContinuousOn (gradient u₀) U_init := by
      have heq : gradient u₀ = fun x ↦ gradOfCLM (fderiv ℝ u₀ x) := funext fun x ↦ by
        rw [gradOfCLM_fderiv]
      rw [heq]
      exact gradOfCLM.continuous.comp_continuousOn (hu₀_cdOn.continuousOn_fderiv_of_isOpen hU_init
        (by simp))
    have h3 : ContinuousOn (hessianMatrix u₀) U_init := by
      have hfd : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ u₀) x) U_init :=
        (hu₀_cdOn.fderiv_of_isOpen hU_init (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
          hU_init le_rfl
      have heq : hessianMatrix u₀ = fun x ↦ hessOfCLM (fderiv ℝ (fderiv ℝ u₀) x) := by
        ext x i j
        rw [hessOfCLM_apply, hessianMatrix_apply]
      rw [heq]
      exact hessOfCLM.continuous.comp_continuousOn hfd
    exact continuousOn_id.prodMk (h1.prodMk (h2.prodMk h3))
  let V_init : Set (EuclideanSpace ℝ (Fin n)) :=
    U_init ∩ (fun x ↦ (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)) ⁻¹' V_jet
  have hV_open : IsOpen V_init :=
    ContinuousOn.isOpen_inter_preimage hjet₀_cont hU_init hV_open_jet
  have hV_sub_U : V_init ⊆ U_init := Set.inter_subset_left
  have hcl_V : closure Q ⊆ V_init := fun x hx ↦ by
    refine ⟨hcl_init hx, hKV_jet ?_⟩
    let t0_0 : Icc (0 : ℝ) τ₀ := ⟨0, left_mem_Icc.mpr hτ₀.le⟩
    have hgh := eqOn_grad_hess_of_eqOn_closure hQ.isOpen
      (fun y _ ↦ (u.contDiff_spatialSlice t0_0).contDiffAt.of_le (by simp))
      (fun y hy ↦ (hu₀_sm y (hcl_init hy)).of_le (by simp))
      (fun y hy ↦ hu_init y hy)
    have hJ : (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) = bootJetOf u x t0_0 := by
      rw [bootJetOf_apply, jet4Of_apply, hu_init x hx, hgh.1 x hx, hgh.2 x hx]
    dsimp only
    rw [hJ]
    exact hu_mem x hx t0_0
  have hu₀_V : ∀ x ∈ V_init, ContDiffAt ℝ ∞ u₀ x := fun x hx ↦ hu₀_sm x (hV_sub_U hx)
  have hmem₀ : ∀ x ∈ V_init, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ V_jet :=
    fun _ hx ↦ hx.2
  have hmem_Ω : ∀ x ∈ V_init, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet :=
    fun x hx ↦ hV_sub_jet (hmem₀ x hx)
  have hcompat_V : SatisfiesNonlinearParabolicCompatibility Q V_init F g u₀ := by
    obtain ⟨w_c, δ_c, hδ_c, hw_cd, hw_init, hw_bc, hw_pde⟩ :=
      satisfiesNonlinearParabolicCompatibility_iff.mp hcompat
    refine satisfiesNonlinearParabolicCompatibility_iff.mpr
      ⟨w_c, δ_c, hδ_c, fun x hx ↦ hw_cd x ⟨hV_sub_U hx.1, hx.2⟩,
        fun x hx ↦ hw_init x ⟨hV_sub_U hx.1, hx.2⟩,
        fun x hx ↦ hw_bc x ⟨hV_sub_U hx.1, hx.2⟩,
        fun x hx ↦ hw_pde x ⟨hV_sub_U hx.1, hx.2⟩⟩
  have hmp_eq : ∀ q ∈ V_jet, matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 =
      matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2 := fun q hq ↦ by
    ext i j
    rw [matrixPartialDeriv_apply, matrixPartialDeriv_apply]
    have hcont_line : Continuous (fun s : ℝ ↦ (q.1, q.2.1, q.2.2.1,
        q.2.2.2 + s • Matrix.single i j (1 : ℝ))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.add (continuous_id.smul continuous_const))))
    have hev : (fun s : ℝ ↦ F_ext (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j 1)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ F q.1 q.2.1 q.2.2.1 (q.2.2.2 + s • Matrix.single i j 1) := by
      have h0 : (q.1, q.2.1, q.2.2.1, q.2.2.2 + (0 : ℝ) • Matrix.single i j 1) = q := by
        simp
      have hnh : ∀ᶠ s : ℝ in 𝓝 0,
          (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j 1) ∈ V_jet :=
        hcont_line.continuousAt.preimage_mem_nhds (by rw [h0]; exact hV_open_jet.mem_nhds hq)
      exact hnh.mono fun s hs ↦ hF_eq _ hs
    exact hev.deriv_eq
  obtain ⟨a_u, b_u, c_u, ha_u, hb_u, hc_u⟩ :=
    exists_fixed_linear_coeffs hQ hV_open hcl_V hF_cd hτ₀ u
  have hpar_au : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₀, IsUniformlyParabolicMatrix lam₁ Lam₁
      (Matrix.of fun i j ↦ a_u i j (slabMk x t)) := fun x hx t ↦ by
    have hmat : (Matrix.of fun i j ↦ a_u i j (slabMk x t)) =
        matrixPartialDeriv (F x (u (slabMk x t)) (gradient (fun y ↦ u (slabMk y t)) x))
          (hessianMatrix (fun y ↦ u (slabMk y t)) x) := by
      ext i j
      rw [Matrix.of_apply, ha_u i j x hx t, ← matrixPartialDeriv_fderiv_eq' hF_cd]
      have heq := hmp_eq (bootJetOf u x t) (hKV_jet (hu_mem x hx t))
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) heq
    rw [hmat]
    exact hu_par x hx t
  obtain ⟨τ₁, hτ₁, hτ₁_le, _, _, hlin_sol⟩ := exists_domain_dirichlet_solver_var hn hQ hlam₁ hLam₁
    hτ₀ hτ₀_le a_u b_u c_u hpar_au
  let w₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁ :=
    ParabolicC2HolderSpace.restrictL (hab' := hτ₁) (ha := le_rfl) (hb := hτ₁_le) u
  have hw₀_eq : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      w₀ (slabMk x t) = u (slabMk x ⟨t.val, t.property.1, t.property.2.trans hτ₁_le⟩) :=
    fun x _ t ↦ by
      simp [w₀, ParabolicC2HolderSpace.restrictL_apply]
  have hw₀_jet : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      bootJetOf w₀ x t = bootJetOf u x ⟨t.val, t.property.1, t.property.2.trans hτ₁_le⟩ :=
    fun x hx t ↦ by
      let t' : Icc (0 : ℝ) τ₀ := ⟨t.val, t.property.1, t.property.2.trans hτ₁_le⟩
      have hgh := eqOn_grad_hess_of_eqOn_closure hQ.isOpen
        (fun y _ ↦ (w₀.contDiff_spatialSlice t).contDiffAt.of_le (by simp))
        (fun y _ ↦ (u.contDiff_spatialSlice t').contDiffAt.of_le (by simp))
        (fun y hy ↦ hw₀_eq y hy t)
      rw [bootJetOf_apply, bootJetOf_apply, jet4Of_apply, jet4Of_apply, hw₀_eq x hx t,
        hgh.1 x hx, hgh.2 x hx]
  have hw₀_mem : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, bootJetOf w₀ x t ∈ K_tube :=
    fun x hx t ↦ by rw [hw₀_jet x hx t]; exact hu_mem x hx _
  have hw₀_memV : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, bootJetOf w₀ x t ∈ V_jet :=
    fun x hx t ↦ hKV_jet (hw₀_mem x hx t)
  have hw₀_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      timeDerivL w₀ (slabMk x t) = F_ext (bootJetOf w₀ x t) := fun x hx t ↦ by
    let t' : Icc (0 : ℝ) τ₀ := ⟨t.val, t.property.1, t.property.2.trans hτ₁_le⟩
    have hdt : timeDerivL w₀ (slabMk x t) = timeDerivL u (slabMk x t') := by
      simp [w₀, ParabolicC2HolderSpace.timeDerivL_restrictL, t']
    have hFu : F x (u (slabMk x t')) (gradient (fun y ↦ u (slabMk y t')) x)
        (hessianMatrix (fun y ↦ u (slabMk y t')) x) = F_ext (bootJetOf u x t') :=
      (hF_eq (bootJetOf u x t') (hKV_jet (hu_mem x hx t'))).symm
    rw [hdt, hu_pde x hx t', hFu, ← hw₀_jet x hx t]
  have hw₀_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (x, w₀ (slabMk x t),
        gradient (fun y ↦ w₀ (slabMk y t)) x, R))
        (hessianMatrix (fun y ↦ w₀ (slabMk y t)) x)) := fun x hx t ↦ by
    have h1 := hmp_eq (bootJetOf w₀ x t) (hw₀_memV x hx t)
    have h2 : matrixPartialDeriv (fun R ↦ F_ext (x, w₀ (slabMk x t),
          gradient (fun y ↦ w₀ (slabMk y t)) x, R)) (hessianMatrix (fun y ↦ w₀ (slabMk y t)) x) =
        matrixPartialDeriv (fun R ↦ F_ext ((bootJetOf w₀ x t).1, (bootJetOf w₀ x t).2.1,
          (bootJetOf w₀ x t).2.2.1, R)) (bootJetOf w₀ x t).2.2.2 := rfl
    rw [h2, h1, hw₀_jet x hx t]
    exact hu_par x hx _
  let j_map : EuclideanSpace ℝ (Fin n) × ℝ → BootJetSpace n := fun p ↦
    (p.1, jet4Of w₀ p.1 (projIcc 0 τ₁ hτ₁.le p.2))
  let K_u : Set (BootJetSpace n) := j_map '' (closure Q ×ˢ Icc (0 : ℝ) τ₁)
  have hK_u_comp : IsCompact K_u :=
    (hQ.isCompact_closure.prod isCompact_Icc).image
      (continuous_fst.prodMk (continuous_jet4Of_projIcc hτ₁ w₀))
  have hK_u_sub : K_u ⊆ K_tube := by
    rintro q ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    have hpr : projIcc 0 τ₁ hτ₁.le s = ⟨s, hs⟩ := projIcc_of_mem hτ₁.le hs
    simpa only [j_map, hpr, bootJetOf_apply] using hw₀_mem x hx ⟨s, hs⟩
  have hK_u_par : ∀ q ∈ K_u, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2) := by
    rintro q ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    have hpr : projIcc 0 τ₁ hτ₁.le s = ⟨s, hs⟩ := projIcc_of_mem hτ₁.le hs
    simpa only [j_map, hpr, jet4Of_apply] using hw₀_par x hx ⟨s, hs⟩
  obtain ⟨_, _, M₂, _, _, hM₂, _, _, hF_bd2⟩ := exists_fderiv_global_bounds' hF_cd hF_cs
  let δ_par : ℝ := lam₁ / (2 * ((n : ℝ) ^ 2 * M₂ + 1))
  have hδ_par_pos : 0 < δ_par := by positivity
  have hpar_thick : ∀ q₀ ∈ K_u, ∀ q : BootJetSpace n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2 := fun q₀ hq₀ q hq ξ ↦ by
    have hq₀_par : (lam₁) * ‖ξ‖ ^ 2 ≤ (matrixPartialDeriv (fun R ↦ F_ext
        (q₀.1, q₀.2.1, q₀.2.2.1, R)) q₀.2.2.2).toQuadraticForm' ξ := by
      rw [toQuadraticForm'_eq_doubleSum]
      exact ((isUniformlyParabolicMatrix_iff).mp (hK_u_par q₀ hq₀)).2.2.2 ξ |>.1
    have hq₀_up : (matrixPartialDeriv (fun R ↦ F_ext
        (q₀.1, q₀.2.1, q₀.2.2.1, R)) q₀.2.2.2).toQuadraticForm' ξ ≤ Lam₁ * ‖ξ‖ ^ 2 := by
      rw [toQuadraticForm'_eq_doubleSum]
      exact ((isUniformlyParabolicMatrix_iff).mp (hK_u_par q₀ hq₀)).2.2.2 ξ |>.2
    have hdiff_sum : |(matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R))
          q.2.2.2).toQuadraticForm' ξ -
        (matrixPartialDeriv (fun R ↦ F_ext (q₀.1, q₀.2.1, q₀.2.2.1, R))
          q₀.2.2.2).toQuadraticForm' ξ| ≤ (n : ℝ) ^ 2 * M₂ * δ_par * ‖ξ‖ ^ 2 := by
      rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum, ← Finset.sum_sub_distrib]
      calc |∑ i : Fin n, (∑ j : Fin n, _ - ∑ j : Fin n, _)|
          ≤ ∑ i : Fin n, |∑ j : Fin n, _ - ∑ j : Fin n, _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              |(matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 i j -
                matrixPartialDeriv (fun R ↦ F_ext (q₀.1, q₀.2.1, q₀.2.2.1, R)) q₀.2.2.2 i j) *
                ξ i * ξ j| := Finset.sum_le_sum fun i _ ↦ by
              rw [← Finset.sum_sub_distrib]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
                le_of_eq (congrArg abs (by ring)))
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (M₂ * δ_par) * ‖ξ‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul]
              have hd : |matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 i j -
                  matrixPartialDeriv (fun R ↦ F_ext (q₀.1, q₀.2.1, q₀.2.2.1, R)) q₀.2.2.2 i j| ≤
                  M₂ * δ_par := by
                rw [matrixPartialDeriv_fderiv_eq' hF_cd, matrixPartialDeriv_fderiv_eq' hF_cd]
                have he_n : ‖((0, 0, 0, Matrix.single i j (1 : ℝ)) : BootJetSpace n)‖ ≤ 1 := by
                  simp only [Prod.norm_def, norm_zero, norm_nonneg, sup_of_le_right]
                  rw [Matrix.norm_le_iff zero_le_one]
                  intro i' j'
                  simp only [Matrix.single_apply]
                  split_ifs <;> norm_num
                calc |fderiv ℝ F_ext q (0, 0, 0, Matrix.single i j 1) -
                      fderiv ℝ F_ext q₀ (0, 0, 0, Matrix.single i j 1)|
                    ≤ M₂ * ‖((0, 0, 0, Matrix.single i j (1 : ℝ)) : BootJetSpace n)‖ *
                        dist q q₀ :=
                      fderiv_lipschitz_of_bounds'' hF_cd hF_bd2 _ q q₀
                  _ ≤ M₂ * 1 * δ_par := by gcongr
                  _ = M₂ * δ_par := by rw [mul_one]
              have hxi : |ξ i| ≤ ‖ξ‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
              have hxj : |ξ j| ≤ ‖ξ‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
              calc |matrixPartialDeriv _ _ i j - matrixPartialDeriv _ _ i j| * |ξ i| * |ξ j|
                  ≤ (M₂ * δ_par) * ‖ξ‖ * ‖ξ‖ := by gcongr
                _ = (M₂ * δ_par) * ‖ξ‖ ^ 2 := by ring
        _ = (n : ℝ) ^ 2 * M₂ * δ_par * ‖ξ‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hhalf : (n : ℝ) ^ 2 * M₂ * δ_par ≤ lam₁ / 2 := by
      dsimp only [δ_par]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [hlam₁]
    have h_abs := abs_sub_le_iff.mp hdiff_sum
    constructor
    · nlinarith [sq_nonneg ‖ξ‖]
    · nlinarith [sq_nonneg ‖ξ‖, hLam₁]
  obtain ⟨θ_Q, hθ_cd, _, hθ_one, hθ_cpt, hθ_tsupp⟩ :=
    hQ.isCompact_closure.exists_contDiff_cutoff hV_open hcl_V
  obtain ⟨a_w0, b_w0, c_w0, ha_w0, hb_w0, hc_w0⟩ :=
    exists_fixed_linear_coeffs hQ hV_open hcl_V hF_cd hτ₁ w₀
  have habc_eq : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      (∀ i j, a_w0 i j (slabMk x t) =
          a_u i j (slabMk x ⟨t.val, t.property.1, t.property.2.trans hτ₁_le⟩)) ∧
      (∀ i, b_w0 i (slabMk x t) =
          b_u i (slabMk x ⟨t.val, t.property.1, t.property.2.trans hτ₁_le⟩)) ∧
      c_w0 (slabMk x t) =
        c_u (slabMk x ⟨t.val, t.property.1, t.property.2.trans hτ₁_le⟩) := fun x hx t ↦ by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
    · rw [ha_w0 i j x hx t, ha_u i j x hx _, hw₀_jet x hx t]
    · rw [hb_w0 i x hx t, hb_u i x hx _, hw₀_jet x hx t]
    · rw [hc_w0 x hx t, hc_u x hx _, hw₀_jet x hx t]
  let baseState : TimeSeqState (Q := Q) (F_ext := F_ext) (F := F) (u₀ := u₀) w₀ 0 :=
    { seq := fun _ ↦ w₀
      base := rfl
      init := fun j x hx ↦ by
        rw [Fin.eq_zero j, hw₀_eq x hx _]
        simpa [uCoeff_zero] using hu_init x hx
      succ := fun j ↦ j.elim0
      bc0 := fun j hj ↦ by omega
      pde := fun j hj ↦ by omega }
  let stepState : ∀ m : ℕ, ∀ st : TimeSeqState (Q := Q) (F_ext := F_ext) (F := F) (u₀ := u₀) w₀ m,
      ∃ st' : TimeSeqState (Q := Q) (F_ext := F_ext) (F := F) (u₀ := u₀) w₀ (m + 1),
        ∀ j : Fin (m + 1), st'.seq j.castSucc = st.seq j := fun m st ↦ by
    let W_fun : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁ :=
      fun i ↦ if hi : i ≤ m then st.seq ⟨i, by omega⟩ else w₀
    have hW0 : W_fun 0 = w₀ := by simp [W_fun, st.base]
    let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := uCoeff F u₀ (m + 1)
    have hu₁_sm : ∀ x ∈ V_init, ContDiffAt ℝ ∞ u₁ x := fun x hx ↦
      contDiffAt_uCoeff hΩ hF_sm hu₀_V hmem_Ω (m + 1) hx
    obtain ⟨P, hP_val, hP_dt, hP_grad, hP_hess⟩ := parabolicC2_of_linear_time_cutoff hτ₁ hV_open
      hcl_V hθ_cd hθ_cpt hθ_one hθ_tsupp (u₂ := fun _ ↦ 0) hu₁_sm (fun _ _ ↦ contDiffAt_const)
    obtain ⟨LP, hLP⟩ := linearOp_holder_lift a_w0 b_w0 c_w0 P
    obtain ⟨f_Φ, hf_Φ⟩ := holderSpace_ΦStep_lift' hQ hV_open hcl_V hF_cd hτ₁ m W_fun
    let f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ₁) ℝ := f_Φ - LP
    let t0 : Icc (0 : ℝ) τ₁ := ⟨0, left_mem_Icc.mpr hτ₁.le⟩
    have hgrad_P : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, ∀ i : Fin n,
        spatialFDerivL P (slabMk x t) (EuclideanSpace.single i 1) = gradient u₁ x i :=
      fun x hx t i ↦ by
        have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x = 0 := by
          rw [← gradOfCLM_fderiv, fderiv_const_apply]; simp
        have hP_g : gradient (fun y ↦ P (slabMk y t)) x = gradient u₁ x := by
          simpa [hg0] using hP_grad x hx t
        rw [← gradOfCLM_apply, ← (P.hasSpatialFDerivAt t x).fderiv, gradOfCLM_fderiv, hP_g]
    have hhess_P : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, ∀ i j : Fin n,
        spatialSecondFDerivL P (slabMk x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) = hessianMatrix u₁ x i j := fun x hx t i j ↦ by
      have hh0 : hessianMatrix (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x = 0 := by
        have hfd0 : (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = fun _ ↦ 0 :=
          funext fun _ ↦ fderiv_const_apply (0 : ℝ)
        ext i' j'
        rw [hessianMatrix_apply, hfd0, fderiv_const_apply]
        rfl
      have hP_h : hessianMatrix (fun y ↦ P (slabMk y t)) x = hessianMatrix u₁ x := by
        simpa [hh0] using hP_hess x hx t
      have hij : hessianMatrix (fun y ↦ P (slabMk y t)) x i j = hessianMatrix u₁ x i j := by
        rw [hP_h]
      have hfd : fderiv ℝ (fun y ↦ P (slabMk y t)) = fun y ↦ spatialFDerivL P (slabMk y t) :=
        funext fun y ↦ (P.hasSpatialFDerivAt t y).fderiv
      rw [← hij, hessianMatrix_apply, hfd, (P.hasSpatialSecondFDerivAt t x).fderiv]
    have hf0 : ∀ x ∈ frontier Q, f (slabMk x t0) = 0 := fun x hx_fr ↦ by
      have hx_cl : x ∈ closure Q := frontier_subset_closure hx_fr
      have hx_V : x ∈ V_init := hcl_V hx_cl
      have hgrad_hess_j : ∀ j : Fin (m + 1),
          gradient (fun y ↦ st.seq j (slabMk y t0)) x = gradient (uCoeff F u₀ j.val) x ∧
          hessianMatrix (fun y ↦ st.seq j (slabMk y t0)) x =
            hessianMatrix (uCoeff F u₀ j.val) x :=
        fun j ↦ by
          have h1 := eqOn_grad_hess_of_eqOn_closure hQ.isOpen
            (fun y _ ↦ (st.seq j |>.contDiff_spatialSlice t0).contDiffAt.of_le (by simp))
            (fun y hy ↦
              (contDiffAt_uCoeff hΩ hF_sm hu₀_V hmem_Ω j.val (hcl_V hy)).of_le (by simp))
            (fun y hy ↦ st.init j y hy)
          exact ⟨h1.1 x hx_cl, h1.2 x hx_cl⟩
      have hFeq_x : F_ext =ᶠ[𝓝 (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)]
          fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
            Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2 :=
        Filter.eventually_of_mem (hV_open_jet.mem_nhds (hmem₀ x hx_V)) hF_eq
      have hu_phi := uCoeff_succ_eq_ΦStep hΩ hF_sm hF_cd hu₀_V hmem_Ω hx_V hFeq_x
        (Nat.succ_pos m)
      dsimp only at hu_phi
      have hJ0 : bootJetOf w₀ x t0 = (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) := by
        rw [← st.base, bootJetOf_apply, jet4Of_apply, st.init 0 x hx_cl,
          (hgrad_hess_j 0).1, (hgrad_hess_j 0).2]
        rfl
      have hvec_eq : (fun i : Fin (m + 1) ↦
          if i.val = 0 then bootJetOf (W_fun 0) x t0 else δJet (W_fun i.val) (slabMk x t0)) =
          fun i : Fin (m + 1) ↦ if i.val = 0 then (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)
            else (0, uCoeff F u₀ i.val x, gradient (uCoeff F u₀ i.val) x,
              hessianMatrix (uCoeff F u₀ i.val) x) := by
        funext i
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte, hW0, hJ0]
        · have hi_le : i.val ≤ m := by omega
          have hW_i : W_fun i.val = st.seq ⟨i.val, by omega⟩ := by
            simp only [W_fun, hi_le, ↓reduceDIte]
          simp only [hi0, ↓reduceIte, hW_i, δJet_slabMk]
          rw [st.init ⟨i.val, by omega⟩ x hx_cl, (hgrad_hess_j ⟨i.val, by omega⟩).1,
            (hgrad_hess_j ⟨i.val, by omega⟩).2]
      have hLP_val : LP (slabMk x t0) =
          - fderiv ℝ F_ext (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)
              (0, u₁ x, gradient u₁ x, hessianMatrix u₁ x) := by
        rw [hLP, hP_dt x hx_cl t0, zero_sub]
        congr 1
        rw [fderiv_bootJet_decomp _ _ rfl]
        simp_rw [ha_w0 _ _ x hx_cl t0, hb_w0 _ x hx_cl t0, hc_w0 x hx_cl t0, hJ0,
          hhess_P x hx_cl t0, hgrad_P x hx_cl t0]
        simp [hP_val x hx_cl t0]
      have hcompat_m2 : uCoeff F u₀ (m + 2) x = 0 :=
        uCoeff_succ_eq_zero_on_frontier hΩ hF_sm hcompat_V ⟨hx_V, hx_fr⟩
          (hu₀_V x hx_V) (hmem_Ω x hx_V) (m + 1)
      simp only [f, HolderSpace.sub_apply, hf_Φ x hx_cl t0, hvec_eq, hLP_val, sub_neg_eq_add]
      rw [← hcompat_m2, hu_phi]
      simp [u₁, add_comm]
    obtain ⟨z, hz0, hzb, hzpde, -⟩ := hlin_sol hτ₁ le_rfl f hf0
    let w_next : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁ := z + P
    have hwn_init : ∀ x ∈ closure Q, w_next (slabMk x t0) = uCoeff F u₀ (m + 1) x := fun x hx ↦ by
      simp [w_next, t0, hz0 x, hP_val x hx t0, u₁]
    have hwn_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁, w_next (slabMk x t) = 0 :=
      fun x hx t ↦ by
        have hx_cl : x ∈ closure Q := frontier_subset_closure hx
        have hx_V : x ∈ V_init := hcl_V hx_cl
        have hu1_0 : u₁ x = 0 := uCoeff_succ_eq_zero_on_frontier hΩ hF_sm hcompat_V ⟨hx_V, hx⟩
          (hu₀_V x hx_V) (hmem_Ω x hx_V) m
        simp [w_next, hzb x hx t, hP_val x hx_cl t, hu1_0]
    have hwn_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
        timeDerivL w_next (slabMk x t) -
          (∑ i : Fin n, ∑ j : Fin n,
              fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 0, 0, Matrix.single i j 1) *
                spatialSecondFDerivL w_next (slabMk x t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i : Fin n,
              fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 0, EuclideanSpace.single i 1, 0) *
                spatialFDerivL w_next (slabMk x t) (EuclideanSpace.single i 1) +
            fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 1, 0, 0) * w_next (slabMk x t)) =
          ΦStep F_ext (m + 1) (fun i : Fin (m + 1) ↦
            if i.val = 0 then bootJetOf w₀ x t
            else δJet (st.seq ⟨i.val, by omega⟩) (slabMk x t)) := fun x hx t ↦ by
      have hz_p := hzpde x hx t
      have hLP_p := hLP (slabMk x t)
      have ha_eq' := (habc_eq x hx t).1
      have hb_eq' := (habc_eq x hx t).2.1
      have hc_eq' := (habc_eq x hx t).2.2
      simp_rw [← ha_eq', ← hb_eq', ← hc_eq', ha_w0 _ _ x hx t, hb_w0 _ x hx t,
        hc_w0 x hx t] at hz_p
      simp_rw [ha_w0 _ _ x hx t, hb_w0 _ x hx t, hc_w0 x hx t] at hLP_p
      have hadd_p : timeDerivL w_next (slabMk x t) -
          (∑ i : Fin n, ∑ j : Fin n,
              fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 0, 0, Matrix.single i j 1) *
                spatialSecondFDerivL w_next (slabMk x t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i : Fin n,
              fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 0, EuclideanSpace.single i 1, 0) *
                spatialFDerivL w_next (slabMk x t) (EuclideanSpace.single i 1) +
            fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 1, 0, 0) * w_next (slabMk x t)) =
          f (slabMk x t) + LP (slabMk x t) := by
        rw [hz_p.symm, hLP_p]
        dsimp only [w_next]
        simp only [map_add, HolderSpace.add_apply, _root_.add_apply, mul_add,
          Finset.sum_add_distrib]
        ring
      rw [hadd_p]
      have hsub_add : f (slabMk x t) + LP (slabMk x t) = f_Φ (slabMk x t) := by
        simp only [f, HolderSpace.sub_apply]; ring
      rw [hsub_add, hf_Φ x hx t]
      congr 1; funext i
      by_cases hi0 : i.val = 0
      · simp [hi0, hW0]
      · have hi_le : i.val ≤ m := by omega
        simp [hi0, W_fun, hi_le]
    have hwn_dt : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
        w_next (slabMk x t) = timeDerivL (st.seq (Fin.last m)) (slabMk x t) := by
      cases m with
      | zero =>
        have hlast0 : st.seq (Fin.last 0) = w₀ := st.base
        rw [hlast0]
        refine timeDerivL_eq_of_nonlinear_step hQ hF_cd hF_cs hF_eq
          (fun y hy ↦ (hu₀_V y (hcl_V hy)).of_le (by simp)) hτ₁ hlam₁ w₀ w_next
          (fun x hx ↦ by rw [hw₀_eq x hx _]; exact hu_init x hx)
          (fun x hx t ↦ by rw [hw₀_eq x (frontier_subset_closure hx) t]; exact hu_bc x hx _)
          hw₀_memV hw₀_pde hw₀_par hwn_init hwn_bc (fun x hx t ↦ ?_)
        have h1 := hwn_pde x hx t
        change _ = (0 : ℝ) at h1
        exact h1
      | succ m' =>
        refine timeDerivL_eq_of_linear_step (by norm_num) (by norm_num)
          hQ hcl_V hΩ hF_sm hF_cd hF_cs hV_sub_jet
          hF_eq hV_open_jet hu₀_V hmem₀ hτ₁ hlam₁ (m' + 1) (Nat.succ_pos m') st.seq w_next
          (fun x hx t ↦ by rw [st.base]; exact hw₀_par x hx t)
          st.init st.succ
          (st.bc0 (Fin.last (m' + 1)) (by simp only [Fin.val_last]; omega))
          (fun x hx t ↦ by
            simpa only [st.base, Fin.val_last, δJet_slabMk, jet4Of_apply] using
              st.pde (Fin.last (m' + 1)) (by simp only [Fin.val_last]; omega) x hx t)
          hwn_init hwn_bc (fun x hx t ↦ by
            simpa only [st.base, δJet_slabMk, jet4Of_apply] using hwn_pde x hx t)
    let seq' := Fin.snoc
      (α := fun _ ↦ ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
      st.seq w_next
    have hbase' : seq' 0 = w₀ := by
      change seq' (Fin.castSucc (0 : Fin (m + 1))) = w₀
      dsimp only [seq']; rw [Fin.snoc_castSucc]; exact st.base
    refine ⟨{
      seq := seq'
      base := hbase'
      init := fun j x hx ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · dsimp only [seq']; rw [Fin.snoc_last]; exact hwn_init x hx
        · dsimp only [seq']; rw [Fin.snoc_castSucc]; exact st.init i x hx
      succ := fun j x hx t ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · have h1 : (Fin.last m).succ = Fin.last (m + 1) := rfl
          dsimp only [seq']
          rw [h1, Fin.snoc_last, Fin.snoc_castSucc]
          exact hwn_dt x hx t
        · have h1 : (i.castSucc).succ = i.succ.castSucc := rfl
          dsimp only [seq']
          rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact st.succ i x hx t
      bc0 := fun j hj x hx t ↦ by
        revert hj
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · intro _
          dsimp only [seq']; rw [Fin.snoc_last]; exact hwn_bc x hx t
        · intro hi_le
          dsimp only [seq']; rw [Fin.snoc_castSucc]; exact st.bc0 i hi_le x hx t
      pde := fun j hj x hx t ↦ by
        revert hj
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · intro _
          rw [hbase']
          dsimp only [seq']; rw [Fin.snoc_last]
          convert hwn_pde x hx t using 2
          · simp
          · funext k
            by_cases hk0 : k.val = 0
            · simp only [hk0, ↓reduceIte]
            · have hk_lt : k.val < m + 1 := by omega
              let k' : Fin (m + 1) := ⟨k.val, hk_lt⟩
              have hkc : k'.castSucc = ⟨k.val, by omega⟩ := rfl
              have hsn : seq' ⟨k.val, by omega⟩ = st.seq k' := by
                rw [← hkc]; dsimp only [seq']; rw [Fin.snoc_castSucc]
              dsimp only [seq'] at hsn
              simp only [hk0, ↓reduceIte]; rw [hsn]
        · intro hi_le
          have hi_pde := st.pde i hi_le x hx t
          rw [st.base] at hi_pde
          rw [hbase']
          dsimp only [seq']; rw [Fin.snoc_castSucc]
          convert hi_pde using 2
          · rfl
          · funext k
            by_cases hk0 : k.val = 0
            · simp only [hk0, ↓reduceIte]
            · have hk_lt : k.val < m + 1 := by omega
              let k' : Fin (m + 1) := ⟨k.val, hk_lt⟩
              have hkc : k'.castSucc = ⟨k.val, by omega⟩ := rfl
              have hsn : seq' ⟨k.val, by omega⟩ = st.seq k' := by
                rw [← hkc]; dsimp only [seq']; rw [Fin.snoc_castSucc]
              dsimp only [seq'] at hsn
              simp only [hk0, ↓reduceIte]; rw [hsn] }, fun j ↦ by simp [seq']⟩
  let recState : ∀ m : ℕ, TimeSeqState (Q := Q) (F_ext := F_ext) (F := F) (u₀ := u₀) w₀ m :=
    Nat.rec baseState fun m st ↦ Classical.choose (stepState m st)
  have hrec_step : ∀ m : ℕ, ∀ j : Fin (m + 1),
      (recState (m + 1)).seq j.castSucc = (recState m).seq j := fun m ↦
    Classical.choose_spec (stepState m (recState m))
  have hrec_compat : ∀ (m k : ℕ) (hmk : m ≤ k),
      (recState k).seq ⟨m, Nat.lt_succ_of_le hmk⟩ = (recState m).seq (Fin.last m) := by
    intro m k hmk
    induction k with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rfl
      · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
        have h1 := hrec_step k ⟨m, Nat.lt_succ_of_le hmk'⟩
        exact h1.trans (ih hmk')
  let w : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁ :=
    fun k ↦ (recState k).seq (Fin.last k)
  refine ⟨V_jet, F_ext, τ₁, hτ₁, hτ₁_le, K_u, δ_par, w, hV_open_jet, hKV_jet, hV_sub_jet,
    hF_cd, hF_cs, hF_eq, hK_u_comp, hK_u_sub, hδ_par_pos, hK_u_par, hpar_thick, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro x hx t
    have hw0 : w 0 = w₀ := (recState 0).base
    rw [hw0, hw₀_eq x hx t]
  · intro x hx t
    have hw0 : w 0 = w₀ := (recState 0).base
    rw [hw0]
    refine ⟨(x, t.val), ⟨hx, t.property⟩, ?_⟩
    have hpr : projIcc 0 τ₁ hτ₁.le t.val = t := projIcc_of_mem hτ₁.le t.property
    simp only [j_map, hpr, bootJetOf_apply]
  · intro x hx t
    have hw0 : w 0 = w₀ := (recState 0).base
    rw [hw0]
    exact hw₀_pde x hx t
  · intro k x hx t
    have hsucc := (recState (k + 1)).succ (Fin.last k) x hx t
    have h1 : (Fin.last k).succ = Fin.last (k + 1) := rfl
    have h2 : (recState (k + 1)).seq (Fin.last k).castSucc = w k := hrec_compat k (k + 1) (by omega)
    rw [h1] at hsucc
    dsimp only [w]
    rw [hsucc, h2]
  · intro k x hx
    exact (recState k).init (Fin.last k) x hx
  · intro k hk x hx t
    exact (recState k).bc0 (Fin.last k) (by simpa using hk) x hx t
  · intro x hx t
    have hw0 : w 0 = w₀ := (recState 0).base
    rw [hw0, hw₀_eq x (frontier_subset_closure hx) t]
    exact hu_bc x hx _

end TimeHierarchyMain

end TauCeti.PDE

end
