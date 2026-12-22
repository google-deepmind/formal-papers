module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.CompatPoly
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.Uniqueness
public import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Helpers for Time-Derivative Bootstrap of Parabolic `C^{2,1/2}` Solutions

Under standard Lean axioms, analytic helpers for bootstrapping all-order time regularity of
short-time
`ParabolicC2HolderSpace (1 / 2)` solutions to autonomous smooth uniformly parabolic Dirichlet
IBVPs:
* `holderSpace_comp_contDiff_of_finiteDimensional`: postcomposition of a `HolderSpace α` element
  with any `C¹` map out of a finite-dimensional normed space.
* `parabolicC2_of_linear_time_cutoff`: smooth spatial functions `u₁, u₂` on an open neighborhood of
  `closure Q` cut off into `ParabolicC2HolderSpace (1 / 2)` as `x, t ↦ u₁ x + t * u₂ x`.
* `gradOfCLM`, `δJet`, `δJetHolder`: extraction of gradients and 2-jets in `HolderSpace (1 / 2)`.
* `hasDerivWithinAt_jet_of_timeDerivL_eq`: spatial-derivative / time-derivative commutation on
  `closure Q × [0, τ]` for `w₁ = timeDerivL w` in `ParabolicC2HolderSpace (1 / 2)`.
* `uCoeff`, `ΦStep`, and `uCoeff_succ_eq_ΦStep`: recursive time-Taylor coefficients from
  `nlCompatPoly` and their differentiated PDE identity at `t = 0`.

## Main declarations

* `TauCeti.PDE.holderSpace_comp_contDiff_of_finiteDimensional`
* `TauCeti.PDE.parabolicC2_of_linear_time_cutoff`
* `TauCeti.PDE.gradOfCLM`, `TauCeti.PDE.δJet`, `TauCeti.PDE.δJetHolder`
* `TauCeti.PDE.hasDerivWithinAt_jet_of_timeDerivL_eq`
* `TauCeti.PDE.uCoeff`, `TauCeti.PDE.ΦStep`, `TauCeti.PDE.uCoeff_succ_eq_ΦStep`
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal BoundedContinuousFunction

variable {n : ℕ}

/-! ### Section 1: Smooth cutoffs, Hölder postcomposition, and 2-jet extraction -/

section HolderAndCutoffs

/-- Postcomposing a `HolderSpace α X E'` map with any `C¹` map `G : E' → Y` out of a
finite-dimensional normed space produces a `HolderSpace α X Y` element. -/
theorem holderSpace_comp_contDiff_of_finiteDimensional
    {E' Y X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MetricSpace X]
    {α : ℝ≥0} {G : E' → Y} (hG : ContDiff ℝ 1 G) (h : HolderSpace α X E') :
    ∃ g : HolderSpace α X Y, ∀ p, g p = G (h p) := by
  let R : ℝ := ‖h.toBoundedContinuousFunction‖ + 1
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, _⟩ :=
    (isCompact_closedBall (0 : E') R).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let G_cut : E' → Y := fun q ↦ χ q • G q
  have hG_cut_cd : ContDiff ℝ 1 G_cut := (hχ_cd.of_le (by simp)).smul hG
  have hG_cut_cpt : HasCompactSupport G_cut := hχ_cpt.smul_right
  obtain ⟨M, hM⟩ := hG_cut_cpt.exists_bound_of_continuous hG_cut_cd.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hG_cut_cpt hG_cut_cd one_ne_zero
  let gBCF : X →ᵇ Y := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ G_cut (h p)) (hG_cut_cd.continuous.comp h.continuous) M fun p ↦ hM _
  have hhold : HolderWith (L * ‖h‖₊) α (gBCF : X → Y) := by
    change HolderWith (L * ‖h‖₊) α (G_cut ∘ h)
    have hc := hL.holderWith.comp h.holderWith_nnnorm
    simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using hc
  refine ⟨HolderSpace.ofBoundedContinuousFunction gBCF hhold.memHolder, fun p ↦ ?_⟩
  rw [HolderSpace.ofBoundedContinuousFunction_apply]
  change χ (h p) • G (h p) = G (h p)
  have hp_mem : h p ∈ Metric.closedBall (0 : E') R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖h p‖ ≤ ‖h.toBoundedContinuousFunction‖ := by
      simpa using h.toBoundedContinuousFunction.norm_coe_le_norm p
    linarith
  have hχ_p : χ (h p) = 1 := interior_subset (hχ_one hp_mem)
  rw [hχ_p, one_smul]

/-- Continuous linear map extracting the Euclidean gradient vector from a spatial `fderiv`. -/
@[expose] def gradOfCLM : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap

/-- Definitional unfolding of `gradOfCLM`. -/
theorem gradOfCLM_def :
    (gradOfCLM (n := n)) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap := rfl

/-- Evaluation of `gradOfCLM` on `fderiv ℝ f x` equals `gradient f x`. -/
@[simp, grind =] theorem gradOfCLM_fderiv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradOfCLM (fderiv ℝ f x) = gradient f x := rfl

private lemma norm_matrix_of_clm_le
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖Matrix.of fun i j ↦ B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ ‖B‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg B)).mpr fun i j ↦ ?_
  rw [Matrix.of_apply]
  exact (B.le_opNorm₂ _ _).trans (by simp)

/-- Linearized 2-jet perturbation `(0, w(x, t), ∇w(x, t), D²w(x, t))` of `w` at slab point `p`. -/
@[expose] def δJet {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
  (0, w p,
    gradient (fun y ↦ w (slabMk y (slabTime p)))
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space,
    hessianMatrix (fun y ↦ w (slabMk y (slabTime p)))
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space)

/-- Definitional unfolding of `δJet`. -/
theorem δJet_def {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    δJet w p =
      (0, w p,
        gradient (fun y ↦ w (slabMk y (slabTime p)))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space,
        hessianMatrix (fun y ↦ w (slabMk y (slabTime p)))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space) := rfl

/-- Pointwise evaluation of `δJet` at `slabMk x t`. -/
@[simp, grind =] theorem δJet_slabMk {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    δJet w (slabMk x t) =
      (0, w (slabMk x t), gradient (fun y ↦ w (slabMk y t)) x,
        hessianMatrix (fun y ↦ w (slabMk y t)) x) := by
  simp only [δJet_def, space_slabMk, slabTime_slabMk]

private lemma holderSpace_sub_le_self {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) (p q : X) :
    ‖f p - f q‖ ≤ ‖f‖ * dist p q ^ (α : ℝ) := by
  have h := (f.holderWith_nnnorm) p q
  rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
      (Real.rpow_nonneg dist_nonneg _))] at h
  simpa only [coe_nnNorm] using h

/-- Packages `δJet w` as a `HolderSpace (1 / 2)` element on `slab 0 τ`. -/
@[expose] def δJetHolder {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :=
  let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let vH := valueHolderL hα w
  let gH := spatialFDerivHolderL hα w
  let hH := spatialSecondFDerivL w
  let M : ℝ := max (max ‖vH‖ ‖gH‖) ‖hH‖
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_grad_eq : ∀ p, gradient (fun y ↦ w (slabMk y (slabTime p)))
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space = gradOfCLM (gH p) := fun p ↦ by
    rw [← gradOfCLM_fderiv]; congr 1
    dsimp only [gH]; rw [spatialFDerivHolderL_apply]
    conv_rhs => rw [← slabMk_space_slabTime p]
    exact w.fderiv_eq (slabTime p) _
  have h_hess_eq : ∀ p, hessianMatrix (fun y ↦ w (slabMk y (slabTime p)))
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space =
      Matrix.of fun i j ↦ hH p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun p ↦ by
    ext i j
    simp only [Matrix.of_apply, hessianMatrix_apply, hH]
    conv_rhs => rw [← slabMk_space_slabTime p]
    simp only [w.fderiv_fderiv_eq, slabMk_space_slabTime]
  have hnorm_grad : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ‖gradOfCLM L‖ = ‖L‖ := fun L ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map L
  let hw : HolderWith M.toNNReal (1 / 2 : ℝ≥0) (δJet w) := fun p q ↦ by
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin n)) - 0‖ ≤ M * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      rw [sub_self, norm_zero]; exact mul_nonneg hM0 (Real.rpow_nonneg dist_nonneg _)
    have h1 : ‖w p - w q‖ ≤ M * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      have hv := holderSpace_sub_le_self vH p q
      simp only [vH, valueHolderL_apply] at hv; exact hv.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (Real.rpow_nonneg dist_nonneg _))
    have h2 : ‖gradient (fun y ↦ w (slabMk y (slabTime p)))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space -
          gradient (fun y ↦ w (slabMk y (slabTime q)))
          (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space‖ ≤
        M * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      rw [h_grad_eq p, h_grad_eq q, ← map_sub, hnorm_grad]
      exact (holderSpace_sub_le_self gH p q).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (Real.rpow_nonneg dist_nonneg _))
    have h3 : ‖hessianMatrix (fun y ↦ w (slabMk y (slabTime p)))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space -
          hessianMatrix (fun y ↦ w (slabMk y (slabTime q)))
          (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space‖ ≤
        M * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      rw [h_hess_eq p, h_hess_eq q]; exact (norm_matrix_of_clm_le (hH p - hH q)).trans
        ((holderSpace_sub_le_self hH p q).trans (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)))
    have hdiff : ‖δJet w p - δJet w q‖ ≤ M * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      simp only [δJet_def, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      exact max_le h0 (max_le h1 (max_le h2 h3))
    rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal M hM0, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul hM0]
    exact ENNReal.ofReal_le_ofReal hdiff
  have hbd : ∀ p, ‖δJet w p‖ ≤ M := fun p ↦ by
    have h1 : ‖w p‖ ≤ M := by
      have hv : ‖vH p‖ ≤ ‖vH‖ := vH.norm_apply_le p
      rw [valueHolderL_apply] at hv
      exact hv.trans ((le_max_left _ _).trans (le_max_left _ _))
    have h2 : ‖gradient (fun y ↦ w (slabMk y (slabTime p)))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space‖ ≤ M := by
      rw [h_grad_eq p, hnorm_grad]
      have hg : ‖gH p‖ ≤ ‖gH‖ := gH.norm_apply_le p
      exact hg.trans ((le_max_right _ _).trans (le_max_left _ _))
    have h3 : ‖hessianMatrix (fun y ↦ w (slabMk y (slabTime p)))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space‖ ≤ M := by
      rw [h_hess_eq p]
      have hh : ‖hH p‖ ≤ ‖hH‖ := hH.norm_apply_le p
      exact (norm_matrix_of_clm_le (hH p)).trans (hh.trans (le_max_right _ _))
    simp only [δJet_def, Prod.norm_def, norm_zero]; exact max_le hM0 (max_le h1 (max_le h2 h3))
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (δJet w) (hw.continuous (by norm_num)) M hbd)
    (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hw.memHolder)

/-- Pointwise evaluation of `δJetHolder` recovers `δJet`. -/
@[simp, grind =] theorem δJetHolder_apply {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    δJetHolder w p = δJet w p := by
  rw [δJetHolder, HolderSpace.ofBoundedContinuousFunction_apply]; rfl

/-- Embed a cutoff-linear-in-time initial ansatz `θ_Q x * η t * (u₁ x + t * u₂ x)` into
`ParabolicC2HolderSpace (1 / 2)`. -/
theorem parabolicC2_of_linear_time_cutoff
    {Q V_init : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (hV_open : IsOpen V_init) (hcl_V : closure Q ⊆ V_init)
    {θ_Q : EuclideanSpace ℝ (Fin n) → ℝ} (hθ_cd : ContDiff ℝ ∞ θ_Q)
    (hθ_cpt : HasCompactSupport θ_Q) (hθ_one : closure Q ⊆ interior (θ_Q ⁻¹' {1}))
    (hθ_tsupp : tsupport θ_Q ⊆ V_init)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : ∀ x ∈ V_init, ContDiffAt ℝ ∞ u₁ x)
    (hu₂ : ∀ x ∈ V_init, ContDiffAt ℝ ∞ u₂ x) :
    ∃ P : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, P (slabMk x t) = u₁ x + t.val * u₂ x) ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, timeDerivL P (slabMk x t) = u₂ x) ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
        gradient (fun y ↦ P (slabMk y t)) x = gradient u₁ x + t.val • gradient u₂ x) ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
        hessianMatrix (fun y ↦ P (slabMk y t)) x =
          hessianMatrix u₁ x + t.val • hessianMatrix u₂ x) := by
  obtain ⟨η, hη_cd, _, hη_one, hη_cpt, _⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let P_fn : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
    θ_Q z.1 * η z.2 * (u₁ z.1 + z.2 * u₂ z.1)
  have hP_cd : ContDiff ℝ ∞ P_fn := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1 ∈ V_init
    · exact ((hθ_cd.contDiffAt.comp z contDiffAt_fst).mul
        (hη_cd.contDiffAt.comp z contDiffAt_snd)).mul
        (((hu₁ z.1 hz).comp z contDiffAt_fst).add
          (contDiffAt_snd.mul ((hu₂ z.1 hz).comp z contDiffAt_fst)))
    · have hnot : z.1 ∉ tsupport θ_Q := fun hmem ↦ hz (hθ_tsupp hmem)
      have hopen : IsOpen ((tsupport θ_Q)ᶜ ×ˢ (Set.univ : Set ℝ)) :=
        (isClosed_tsupport (f := θ_Q)).isOpen_compl.prod isOpen_univ
      have hev : P_fn =ᶠ[𝓝 z] 0 := by
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨hnot, Set.mem_univ _⟩) fun w hw ↦ ?_
        have hθ0 : θ_Q w.1 = 0 := image_eq_zero_of_notMem_tsupport hw.1
        simp [P_fn, hθ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hP_cpt : HasCompactSupport P_fn := by
    refine HasCompactSupport.of_support_subset_isCompact (hθ_cpt.isCompact.prod hη_cpt.isCompact) ?_
    intro z hz
    simp only [Function.mem_support, ne_eq, P_fn] at hz
    have h1 : θ_Q z.1 ≠ 0 := fun h0 ↦ hz (by simp [h0])
    have h2 : η z.2 ≠ 0 := fun h0 ↦ hz (by simp [h0])
    exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩
  obtain ⟨_, _, hP⟩ := ParabolicC2HolderSpace.exists_norm_le_comp_coords
    (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (α := (1 / 2 : ℝ≥0))
    (by norm_num) (hP_cd.of_le (by simp)) hP_cpt
  obtain ⟨P, hP_eq, _⟩ := hP (0, 0) 0 τ hτ
  have hP_val : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      P p = P_fn ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space,
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).time) :=
    fun p ↦ by simpa only [sub_zero] using hP_eq p
  have hP_nhds : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      P_fn =ᶠ[𝓝 (x, t.val)] fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ u₁ w.1 + w.2 * u₂ w.1 :=
    fun x hx t ↦ by
      have hmem : (V_init ∩ interior (θ_Q ⁻¹' {1})) ×ˢ interior (η ⁻¹' {1}) ∈ 𝓝 (x, t.val) :=
        ((hV_open.inter isOpen_interior).prod isOpen_interior).mem_nhds
          ⟨⟨hcl_V hx, hθ_one hx⟩, hη_one t.property⟩
      refine Filter.eventually_of_mem hmem fun w hw ↦ ?_
      have hθ1 : θ_Q w.1 = 1 := interior_subset hw.1.2
      have hη1 : η w.2 = 1 := interior_subset hw.2
      simp [P_fn, hθ1, hη1]
  have hval_cl : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, P (slabMk x t) = u₁ x + t.val * u₂ x :=
    fun x hx t ↦ by
      rw [hP_val]; simpa [space_slabMk, time_slabMk] using (hP_nhds x hx t).self_of_nhds
  have hslice_ev : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      (fun y ↦ P (slabMk y t)) =ᶠ[𝓝 x] fun y ↦ u₁ y + t.val * u₂ y := fun x hx t ↦ by
    have hopen_x : V_init ∩ interior (θ_Q ⁻¹' {1}) ∈ 𝓝 x :=
      (hV_open.inter isOpen_interior).mem_nhds ⟨hcl_V hx, hθ_one hx⟩
    filter_upwards [hopen_x] with y hy
    have hθ1 : θ_Q y = 1 := interior_subset hy.2
    have hη1 : η t.val = 1 := interior_subset (hη_one t.property)
    rw [hP_val]
    simp [P_fn, hθ1, hη1]
  refine ⟨P, hval_cl, fun x hx t ↦ ?_, fun x hx t ↦ ?_, fun x hx t ↦ ?_⟩
  · have hev_t : timeExtension hτ.le P x =ᶠ[𝓝[Icc 0 τ] t.val] fun s ↦ u₁ x + s * u₂ x := by
      have hopen_t : interior (η ⁻¹' {1}) ∈ 𝓝[Icc 0 τ] t.val :=
        nhdsWithin_le_nhds (isOpen_interior.mem_nhds (hη_one t.property))
      filter_upwards [hopen_t, self_mem_nhdsWithin] with s hs_int hs_Icc
      have hθ1 : θ_Q x = 1 := interior_subset (hθ_one hx)
      have hη1 : η s = 1 := interior_subset hs_int
      rw [timeExtension_of_mem hτ.le P x ⟨s, hs_Icc⟩, hP_val]
      simp [P_fn, hθ1, hη1]
    have hd : HasDerivWithinAt (fun s : ℝ ↦ u₁ x + s * u₂ x) (u₂ x) (Icc 0 τ) t.val := by
      simpa using ((hasDerivWithinAt_id t.val (Icc 0 τ)).mul_const (u₂ x)).const_add (u₁ x)
    have hd' := hd.congr_of_eventuallyEq hev_t (by
      rw [timeExtension_of_mem hτ.le P x t, hval_cl x hx t])
    rw [← P.derivWithin_eq x t]; exact hd'.derivWithin (uniqueDiffOn_Icc hτ t.val t.property)
  · have hd1 := (hu₁ x (hcl_V hx)).differentiableAt (by simp)
    have hd2 := (hu₂ x (hcl_V hx)).differentiableAt (by simp)
    have hfun : (fun y ↦ u₁ y + t.val * u₂ y) = u₁ + t.val • u₂ := rfl
    rw [← gradOfCLM_fderiv, (hslice_ev x hx t).fderiv_eq, gradOfCLM_fderiv, hfun,
      TauCeti.gradient_add hd1 (hd2.const_smul t.val)]
    have hsm : gradient (t.val • u₂) x = t.val • gradient u₂ x := by
      rw [← gradOfCLM_fderiv]
      have hfd : fderiv ℝ (t.val • u₂) x = t.val • fderiv ℝ u₂ x :=
        fderiv_const_smul hd2 t.val
      rw [hfd, map_smul, gradOfCLM_fderiv]
    rw [hsm]
  · have hev_fd : fderiv ℝ (fun y ↦ P (slabMk y t)) =ᶠ[𝓝 x]
        fderiv ℝ (fun y ↦ u₁ y + t.val * u₂ y) := (hslice_ev x hx t).fderiv
    have hcd1 := (hu₁ x (hcl_V hx)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
    have hcd2 := (hu₂ x (hcl_V hx)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
    have hfun : (fun y ↦ u₁ y + t.val * u₂ y) = u₁ + t.val • u₂ := rfl
    have hev_fd_eq : fderiv ℝ (fderiv ℝ (fun y ↦ P (slabMk y t))) x =
        fderiv ℝ (fderiv ℝ (u₁ + t.val • u₂)) x := by
      rw [← hfun, hev_fd.fderiv_eq]
    have hsm_cd : ContDiffAt ℝ 2 (t.val • u₂) x := hcd2.const_smul t.val
    have hh : hessianMatrix (fun y ↦ P (slabMk y t)) x = hessianMatrix (u₁ + t.val • u₂) x := by
      ext i j
      rw [hessianMatrix_apply, hev_fd_eq, ← hessianMatrix_apply]
    rw [hh, hessianMatrix_add hcd1 hsm_cd, hessianMatrix_smul]

/-- Two `C²` functions on `closure Q` that agree on `closure Q` have identical gradients and
Hessians on `closure Q` when `Q` is open. -/
theorem eqOn_grad_hess_of_eqOn_closure {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_open : IsOpen Q)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : ∀ x ∈ closure Q, ContDiffAt ℝ 2 f₁ x)
    (hf₂ : ∀ x ∈ closure Q, ContDiffAt ℝ 2 f₂ x)
    (heq : EqOn f₁ f₂ (closure Q)) :
    (∀ x ∈ closure Q, gradient f₁ x = gradient f₂ x) ∧
    (∀ x ∈ closure Q, hessianMatrix f₁ x = hessianMatrix f₂ x) := by
  have hQ_eq : EqOn (fun x ↦ (gradient f₁ x, hessianMatrix f₁ x))
      (fun x ↦ (gradient f₂ x, hessianMatrix f₂ x)) Q := by
    intro x hx
    have hev : f₁ =ᶠ[𝓝 x] f₂ :=
      Filter.mem_of_superset (hQ_open.mem_nhds hx) fun y hy ↦ heq (subset_closure hy)
    have hfd_ev : fderiv ℝ f₁ =ᶠ[𝓝 x] fderiv ℝ f₂ := hev.fderiv
    refine Prod.ext ?_ ?_
    · change gradient f₁ x = gradient f₂ x
      rw [← gradOfCLM_fderiv, hev.fderiv_eq, gradOfCLM_fderiv]
    · ext i j
      change hessianMatrix f₁ x i j = hessianMatrix f₂ x i j
      rw [hessianMatrix_apply, hfd_ev.fderiv_eq, hessianMatrix_apply]
  have hcont : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ x ∈ closure Q, ContDiffAt ℝ 2 f x) →
      ContinuousOn (fun x ↦ (gradient f x, hessianMatrix f x)) (closure Q) := fun f hf x hx ↦ by
    have h1 : ContinuousAt (fderiv ℝ f) x :=
      ((hf x hx).fderiv_right (m := 1) (by decide)).continuousAt
    have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
      (((hf x hx).fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuousAt
    have hg : ContinuousAt (fun y ↦ gradient f y) x := by
      have : (fun y ↦ gradient f y) = fun y ↦ gradOfCLM (fderiv ℝ f y) := by
        ext y; simp [gradOfCLM_fderiv]
      rw [this]; exact gradOfCLM.continuous.continuousAt.comp h1
    have hh : ContinuousAt (fun y ↦ hessianMatrix f y) x := by
      change ContinuousAt (fun y i j ↦ hessianMatrix f y i j) x
      rw [continuousAt_pi]
      intro i
      rw [continuousAt_pi]
      intro j
      have hev_ij : (fun y ↦ hessianMatrix f y i j) =
          fun y ↦ fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) := by
        ext y; exact hessianMatrix_apply f y i j
      rw [hev_ij]
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single i 1)).continuous).continuousAt.comp h2
    exact (hg.prodMk hh).continuousWithinAt
  have hcl := hQ_eq.of_subset_closure (hcont f₁ hf₁) (hcont f₂ hf₂) subset_closure subset_rfl
  exact ⟨fun x hx ↦ congrArg Prod.fst (hcl hx), fun x hx ↦ congrArg Prod.snd (hcl hx)⟩

end HolderAndCutoffs

/-! ### Section 2: Spatial-derivative and time-derivative commutation in `ParabolicC2HolderSpace` -/

section TimeSpaceCommutation

private lemma hasFDerivAt_intervalIntegral_of_rpow_err
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : EuclideanSpace ℝ (Fin n) → ℝ → Y}
    {G' : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] Y)}
    {t₁ t₂ C p : ℝ} (ht : t₁ ≤ t₂) (hp : 1 < p)
    (hcont : ∀ y, ContinuousOn (G y) (Icc t₁ t₂))
    (hcont' : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ G' q.1 q.2)
      (Set.univ ×ˢ Icc t₁ t₂))
    (herr : ∀ y x, ∀ s ∈ Icc t₁ t₂, ‖G y s - G x s - G' x s (y - x)‖ ≤ C * ‖y - x‖ ^ p)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ ∫ s in t₁..t₂, G y s) (∫ s in t₁..t₂, G' x s) x := by
  have hint_G : ∀ y, IntervalIntegrable (G y) MeasureTheory.volume t₁ t₂ := fun y ↦
    ((hcont y).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hint_G' : IntervalIntegrable (G' x) MeasureTheory.volume t₁ t₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hcont'.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨Set.mem_univ _, hs⟩
  have hint_G'v : ∀ v, IntervalIntegrable (fun s ↦ G' x s v) MeasureTheory.volume t₁ t₂ := by
    intro v
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (ContinuousLinearMap.apply ℝ Y v).continuous.comp_continuousOn
      (hcont'.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
  have hint_err : ∀ y, IntervalIntegrable (fun s ↦ G y s - G x s - G' x s (y - x))
      MeasureTheory.volume t₁ t₂ := fun y ↦ ((hint_G y).sub (hint_G x)).sub (hint_G'v (y - x))
  have hdiff_eq : ∀ y, (∫ s in t₁..t₂, G y s) - (∫ s in t₁..t₂, G x s) -
      (∫ s in t₁..t₂, G' x s) (y - x) =
      ∫ s in t₁..t₂, (G y s - G x s - G' x s (y - x)) := fun y ↦ by
    rw [ContinuousLinearMap.intervalIntegral_apply hint_G' (y - x),
      ← intervalIntegral.integral_sub (hint_G y) (hint_G x),
      ← intervalIntegral.integral_sub ((hint_G y).sub (hint_G x)) (hint_G'v (y - x))]
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hle : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ‖(∫ s in t₁..t₂, G (x + h) s) - (∫ s in t₁..t₂, G x s) -
        (∫ s in t₁..t₂, G' x s) h‖ ≤ ((t₂ - t₁) * C) * ‖h‖ ^ p := by
    refine Filter.Eventually.of_forall fun h ↦ ?_
    have h' := hdiff_eq (x + h)
    simp only [add_sub_cancel_left] at h'
    rw [h']
    have hint_h : IntervalIntegrable (fun s ↦ ‖G (x + h) s - G x s - G' x s h‖)
        MeasureTheory.volume t₁ t₂ := by
      simpa only [add_sub_cancel_left] using (hint_err (x + h)).norm
    calc ‖∫ s in t₁..t₂, (G (x + h) s - G x s - G' x s h)‖
        ≤ ∫ s in t₁..t₂, ‖G (x + h) s - G x s - G' x s h‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ _s in t₁..t₂, C * ‖h‖ ^ p := by
          refine intervalIntegral.integral_mono_on ht hint_h intervalIntegrable_const fun s hs ↦ ?_
          simpa [add_sub_cancel_left] using herr (x + h) x s hs
      _ = ((t₂ - t₁) * C) * ‖h‖ ^ p := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hbigO : (fun h : EuclideanSpace ℝ (Fin n) ↦
      (∫ s in t₁..t₂, G (x + h) s) - (∫ s in t₁..t₂, G x s) - (∫ s in t₁..t₂, G' x s) h) =O[𝓝 0]
      fun h ↦ ‖h‖ ^ p := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(t₂ - t₁) * C, ?_⟩
    filter_upwards [hle] with h hh
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)] using hh
  have hlittle : (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ ^ p) =o[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
      (Real.rpow_pos_of_pos hc (p - 1)⁻¹)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hpow : ‖h‖ ^ p = ‖h‖ ^ (p - 1) * ‖h‖ := by
      by_cases h0 : ‖h‖ = 0
      · simp [h0, (zero_lt_one.trans hp).ne']
      · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        calc ‖h‖ ^ p = ‖h‖ ^ ((p - 1) + 1) := by ring_nf
          _ = ‖h‖ ^ (p - 1) * ‖h‖ ^ (1 : ℝ) := Real.rpow_add hpos (p - 1) 1
          _ = ‖h‖ ^ (p - 1) * ‖h‖ := by rw [Real.rpow_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), hpow]
    have hle_c : ‖h‖ ^ (p - 1) ≤ c := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hh.le hp1.le
      rwa [Real.rpow_inv_rpow hc.le hp1.ne'] at h1
    exact mul_le_mul_of_nonneg_right hle_c (norm_nonneg h)
  exact hbigO.trans_isLittleO hlittle

private lemma timeExtension_sub_eq_integral
    {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} {hτ : 0 < τ}
    {w w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw₁ : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, w₁ (slabMk x t) = timeDerivL w (slabMk x t))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ) :
    timeExtension hτ.le w x s - timeExtension hτ.le w x 0 =
      ∫ r in (0 : ℝ)..s, timeExtension hτ.le w₁ x r := by
  have hcont : ContinuousOn (timeExtension hτ.le w x) (Icc 0 s) :=
    ((continuous_timeExtension hτ.le (valueL w).continuous).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hderiv : ∀ r ∈ Ioo 0 s, HasDerivWithinAt (timeExtension hτ.le w x)
      (timeExtension hτ.le w₁ x r) (Ioi r) r := fun r hr ↦ by
    have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.le.trans hs.2⟩
    have hd : HasDerivWithinAt (timeExtension hτ.le w x)
        (timeDerivL w (slabMk x ⟨r, hr_Icc⟩)) (Ioi r) r :=
      ((w.hasTimeDerivWithinAt x ⟨r, hr_Icc⟩).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))).hasDerivWithinAt
    rwa [← hw₁ x hx ⟨r, hr_Icc⟩, ← timeExtension_of_mem hτ.le w₁ x ⟨r, hr_Icc⟩] at hd
  have hint_r : IntervalIntegrable (timeExtension hτ.le w₁ x) MeasureTheory.volume 0 s :=
    ((continuous_timeExtension hτ.le (valueL w₁).continuous).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 hcont hderiv hint_r).symm

private lemma spatialFDeriv_lip {τ : ℝ} {hτ : 0 < τ}
    (w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (rt : Icc (0 : ℝ) τ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖spatialFDerivL w₁ (slabMk y rt) - spatialFDerivL w₁ (slabMk x rt)‖ ≤
      ‖(spatialSecondFDerivL w₁).toBoundedContinuousFunction‖ * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ spatialFDerivL w₁ (slabMk z rt))
    (f' := fun z ↦ spatialSecondFDerivL w₁ (slabMk z rt))
    (s := Set.univ) (C := ‖(spatialSecondFDerivL w₁).toBoundedContinuousFunction‖)
    (fun z _ ↦ (w₁.hasSpatialSecondFDerivAt rt z).hasFDerivWithinAt)
    (fun z _ ↦ by
      rw [← HolderSpace.toBoundedContinuousFunction_apply]
      exact (spatialSecondFDerivL w₁).toBoundedContinuousFunction.norm_coe_le_norm _)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)

private lemma spatialFDeriv_taylor_err {τ : ℝ} {hτ : 0 < τ}
    (w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ) (y x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ∈ Icc 0 s) :
    ‖timeExtension hτ.le w₁ y r - timeExtension hτ.le w₁ x₀ r -
        timeExtension hτ.le (spatialFDerivL w₁) x₀ r (y - x₀)‖ ≤
      ‖(spatialSecondFDerivL w₁).toBoundedContinuousFunction‖ * ‖y - x₀‖ ^ (2 : ℝ) := by
  let M₂ : ℝ := ‖(spatialSecondFDerivL w₁).toBoundedContinuousFunction‖
  have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans hs.2⟩
  let rt : Icc (0 : ℝ) τ := ⟨r, hr_Icc⟩
  have hderiv_seg : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun θ ↦ timeExtension hτ.le w₁ (x₀ + θ • (y - x₀)) r)
        (timeExtension hτ.le (spatialFDerivL w₁) (x₀ + θ • (y - x₀)) r (y - x₀)) θ := fun θ _ ↦ by
    have hline : HasDerivAt (fun θ : ℝ ↦ x₀ + θ • (y - x₀)) (y - x₀) θ := by
      simpa using ((hasDerivAt_id θ).smul_const (y - x₀)).const_add x₀
    have hf := w₁.hasSpatialFDerivAt rt (x₀ + θ • (y - x₀))
    have hfn : (fun θ : ℝ ↦ timeExtension hτ.le w₁ (x₀ + θ • (y - x₀)) r) =
        fun θ ↦ w₁ (slabMk (x₀ + θ • (y - x₀)) rt) := by
      ext θ'; exact timeExtension_of_mem hτ.le w₁ (x₀ + θ' • (y - x₀)) rt
    rw [hfn, timeExtension_of_mem hτ.le (spatialFDerivL w₁) _ rt]
    exact hf.comp_hasDerivAt θ hline
  have hint_seg : IntervalIntegrable
      (fun θ ↦ timeExtension hτ.le (spatialFDerivL w₁) (x₀ + θ • (y - x₀)) r (y - x₀))
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (ContinuousLinearMap.apply ℝ ℝ (y - x₀)).continuous.comp
      ((continuous_timeExtension hτ.le (spatialFDerivL w₁).continuous).comp
        (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))))
  have hftc : timeExtension hτ.le w₁ y r - timeExtension hτ.le w₁ x₀ r =
      ∫ θ in (0 : ℝ)..1,
        timeExtension hτ.le (spatialFDerivL w₁) (x₀ + θ • (y - x₀)) r (y - x₀) := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hderiv_seg θ (by rw [uIcc_of_le zero_le_one] at hθ; exact hθ)) hint_seg
    simpa only [one_smul, add_sub_cancel, zero_smul, add_zero] using hi.symm
  have hconst_int : timeExtension hτ.le (spatialFDerivL w₁) x₀ r (y - x₀) =
      ∫ _θ in (0 : ℝ)..1, timeExtension hτ.le (spatialFDerivL w₁) x₀ r (y - x₀) := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hftc, hconst_int, ← intervalIntegral.integral_sub hint_seg intervalIntegrable_const]
  have hint_norm : IntervalIntegrable (fun θ ↦ ‖(timeExtension hτ.le (spatialFDerivL w₁)
      (x₀ + θ • (y - x₀)) r - timeExtension hτ.le (spatialFDerivL w₁) x₀ r) (y - x₀)‖)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((ContinuousLinearMap.apply ℝ ℝ (y - x₀)).continuous.comp
      (((continuous_timeExtension hτ.le (spatialFDerivL w₁).continuous).comp
        (continuous_const.prodMk (continuous_const.add
          (continuous_id.smul continuous_const)))).sub continuous_const)).norm
  have h1 := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
    (f := fun θ ↦ timeExtension hτ.le (spatialFDerivL w₁) (x₀ + θ • (y - x₀)) r (y - x₀) -
      timeExtension hτ.le (spatialFDerivL w₁) x₀ r (y - x₀)) zero_le_one
  have h2 : (∫ θ in (0 : ℝ)..1, ‖timeExtension hτ.le (spatialFDerivL w₁)
      (x₀ + θ • (y - x₀)) r (y - x₀) -
      timeExtension hτ.le (spatialFDerivL w₁) x₀ r (y - x₀)‖) ≤
      ∫ _θ in (0 : ℝ)..1, M₂ * ‖y - x₀‖ ^ (2 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_norm intervalIntegrable_const
      fun θ hθ ↦ ?_
    have hlip : ‖timeExtension hτ.le (spatialFDerivL w₁) (x₀ + θ • (y - x₀)) r -
        timeExtension hτ.le (spatialFDerivL w₁) x₀ r‖ ≤ M₂ * ‖y - x₀‖ := by
      rw [timeExtension_of_mem hτ.le (spatialFDerivL w₁) (x₀ + θ • (y - x₀)) rt,
        timeExtension_of_mem hτ.le (spatialFDerivL w₁) x₀ rt]
      have hmv := spatialFDeriv_lip w₁ rt x₀ (x₀ + θ • (y - x₀))
      rw [add_sub_cancel_left] at hmv
      have hθ_le : ‖θ • (y - x₀)‖ ≤ ‖y - x₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
      exact hmv.trans (mul_le_mul_of_nonneg_left hθ_le (norm_nonneg _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hlip (norm_nonneg _)).trans_eq (by norm_num; ring))
  exact h1.trans (h2.trans_eq (by rw [intervalIntegral.integral_const, sub_zero, one_smul]))

private lemma spatialSecondFDeriv_holder_step {τ : ℝ} {hτ : 0 < τ}
    (w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (r : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    ‖(timeExtension hτ.le (spatialSecondFDerivL w₁) (x₀ + θ • (y - x₀)) r -
        timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r) (y - x₀)‖ ≤
      ‖spatialSecondFDerivL w₁‖ * ‖y - x₀‖ ^ (3 / 2 : ℝ) := by
  have hhold := holderWith_timeExtension_holderSpace hτ.le
    (spatialSecondFDerivL w₁) r (x₀ + θ • (y - x₀)) x₀
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hhold
  have hhold' : ENNReal.ofReal ‖timeExtension hτ.le (spatialSecondFDerivL w₁)
      (x₀ + θ • (y - x₀)) r - timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r‖ ≤
      ENNReal.ofReal (‖spatialSecondFDerivL w₁‖ * ‖θ • (y - x₀)‖ ^ (1 / 2 : ℝ)) := by
    refine hhold.trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    simp
  have h1 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _))).mp hhold'
  have hθ_le : ‖θ • (y - x₀)‖ ≤ ‖y - x₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hle_norm : ‖timeExtension hτ.le (spatialSecondFDerivL w₁) (x₀ + θ • (y - x₀)) r -
      timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r‖ ≤
      ‖spatialSecondFDerivL w₁‖ * ‖y - x₀‖ ^ (1 / 2 : ℝ) :=
    h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hθ_le (by norm_num : (0 : ℝ) ≤ 1 / 2)) (norm_nonneg _))
  have hpow : ‖y - x₀‖ ^ (1 / 2 : ℝ) * ‖y - x₀‖ = ‖y - x₀‖ ^ (3 / 2 : ℝ) := by
    by_cases h0 : ‖y - x₀‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖y - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      conv_lhs => rhs; rw [← Real.rpow_one ‖y - x₀‖]
      rw [← Real.rpow_add hpos]; norm_num
  have h_op := ContinuousLinearMap.le_opNorm
    (timeExtension hτ.le (spatialSecondFDerivL w₁) (x₀ + θ • (y - x₀)) r -
      timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r) (y - x₀)
  exact h_op.trans ((mul_le_mul_of_nonneg_right hle_norm (norm_nonneg _)).trans_eq
    (by rw [mul_assoc, hpow]))

private lemma spatialSecondFDeriv_taylor_err {τ : ℝ} {hτ : 0 < τ}
    (w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ) (y x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ∈ Icc 0 s) :
    ‖timeExtension hτ.le (spatialFDerivL w₁) y r - timeExtension hτ.le (spatialFDerivL w₁) x₀ r -
        timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r (y - x₀)‖ ≤
      ‖spatialSecondFDerivL w₁‖ * ‖y - x₀‖ ^ (3 / 2 : ℝ) := by
  let H₂ : ℝ := ‖spatialSecondFDerivL w₁‖
  have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans hs.2⟩
  let rt : Icc (0 : ℝ) τ := ⟨r, hr_Icc⟩
  have hderiv_seg : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun θ ↦ timeExtension hτ.le (spatialFDerivL w₁) (x₀ + θ • (y - x₀)) r)
        (timeExtension hτ.le (spatialSecondFDerivL w₁) (x₀ + θ • (y - x₀)) r (y - x₀)) θ :=
    fun θ _ ↦ by
      have hline : HasDerivAt (fun θ : ℝ ↦ x₀ + θ • (y - x₀)) (y - x₀) θ := by
        simpa using ((hasDerivAt_id θ).smul_const (y - x₀)).const_add x₀
      have hf := w₁.hasSpatialSecondFDerivAt rt (x₀ + θ • (y - x₀))
      have hfn : (fun θ : ℝ ↦ timeExtension hτ.le (spatialFDerivL w₁) (x₀ + θ • (y - x₀)) r) =
          fun θ ↦ spatialFDerivL w₁ (slabMk (x₀ + θ • (y - x₀)) rt) := by
        ext θ' v
        exact congrArg (· v)
          (timeExtension_of_mem hτ.le (spatialFDerivL w₁) (x₀ + θ' • (y - x₀)) rt)
      rw [hfn, timeExtension_of_mem hτ.le (spatialSecondFDerivL w₁) _ rt]
      exact hf.comp_hasDerivAt θ hline
  have hint_seg : IntervalIntegrable
      (fun θ ↦ timeExtension hτ.le (spatialSecondFDerivL w₁) (x₀ + θ • (y - x₀)) r (y - x₀))
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (y - x₀)).continuous.comp
      ((continuous_timeExtension hτ.le (spatialSecondFDerivL w₁).continuous).comp
        (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))))
  have hftc : timeExtension hτ.le (spatialFDerivL w₁) y r -
        timeExtension hτ.le (spatialFDerivL w₁) x₀ r =
      ∫ θ in (0 : ℝ)..1,
        timeExtension hτ.le (spatialSecondFDerivL w₁) (x₀ + θ • (y - x₀)) r (y - x₀) := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hderiv_seg θ (by rw [uIcc_of_le zero_le_one] at hθ; exact hθ)) hint_seg
    simpa only [one_smul, add_sub_cancel, zero_smul, add_zero] using hi.symm
  have hconst_int : timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r (y - x₀) =
      ∫ _θ in (0 : ℝ)..1, timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r (y - x₀) := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hftc, hconst_int, ← intervalIntegral.integral_sub hint_seg intervalIntegrable_const]
  have hint_norm : IntervalIntegrable (fun θ ↦ ‖(timeExtension hτ.le (spatialSecondFDerivL w₁)
      (x₀ + θ • (y - x₀)) r - timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r) (y - x₀)‖)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (y - x₀)).continuous.comp (((continuous_timeExtension hτ.le
      (spatialSecondFDerivL w₁).continuous).comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))).sub continuous_const)).norm
  have h1 := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
    (f := fun θ ↦ timeExtension hτ.le (spatialSecondFDerivL w₁) (x₀ + θ • (y - x₀)) r (y - x₀) -
      timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r (y - x₀)) zero_le_one
  have h2 : (∫ θ in (0 : ℝ)..1, ‖timeExtension hτ.le (spatialSecondFDerivL w₁)
      (x₀ + θ • (y - x₀)) r (y - x₀) -
      timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r (y - x₀)‖) ≤
      ∫ _θ in (0 : ℝ)..1, H₂ * ‖y - x₀‖ ^ (3 / 2 : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one hint_norm intervalIntegrable_const
      fun θ hθ ↦ spatialSecondFDeriv_holder_step w₁ r hθ x₀ y
  exact h1.trans (h2.trans_eq (by rw [intervalIntegral.integral_const, sub_zero, one_smul]))

private lemma timeExtension_slice_sub_eq_integral
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_open : IsOpen Q) {τ : ℝ} (hτ : 0 < τ)
    {C p : ℝ} (hp : 1 < p) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ)
    (F F₁ : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → Y)
    (F' F₁' : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → (EuclideanSpace ℝ (Fin n) →L[ℝ] Y))
    (hF₁_c : Continuous F₁) (hF'_c : Continuous F') (hF₁'_c : Continuous F₁')
    (h_sub : ∀ x ∈ closure Q,
      timeExtension hτ.le F x s - timeExtension hτ.le F x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ x r)
    (h_fd : ∀ t : Icc (0 : ℝ) τ, ∀ x, HasFDerivAt (fun y ↦ F (slabMk y t)) (F' (slabMk x t)) x)
    (h_err : ∀ y x₀, ∀ r ∈ Icc 0 s,
      ‖timeExtension hτ.le F₁ y r - timeExtension hτ.le F₁ x₀ r -
          timeExtension hτ.le F₁' x₀ r (y - x₀)‖ ≤
        C * ‖y - x₀‖ ^ p) :
    ∀ x ∈ closure Q,
      timeExtension hτ.le F' x s - timeExtension hτ.le F' x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x r := by
  have h_diff_fd : ∀ x ∈ Q,
      HasFDerivAt (fun y ↦ ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ y r)
        (∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x r) x := fun x _ ↦
    hasFDerivAt_intervalIntegral_of_rpow_err (C := C) hs.1 hp
      (fun y ↦ ((continuous_timeExtension hτ.le hF₁_c).comp
        (continuous_id.prodMk continuous_const)).continuousOn)
      ((continuous_timeExtension hτ.le hF₁'_c).comp
        (continuous_snd.prodMk continuous_fst)).continuousOn h_err x
  have hQ_int : ∀ x ∈ Q,
      timeExtension hτ.le F' x s - timeExtension hτ.le F' x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x r := fun x hx ↦ by
    have hev : (fun y ↦ timeExtension hτ.le F y s - timeExtension hτ.le F y 0) =ᶠ[𝓝 x]
        fun y ↦ ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ y r :=
      Filter.mem_of_superset (hQ_open.mem_nhds hx) fun y hy ↦ h_sub y (subset_closure hy)
    have hfd_L : HasFDerivAt (fun y ↦ timeExtension hτ.le F y s - timeExtension hτ.le F y 0)
        (timeExtension hτ.le F' x s - timeExtension hτ.le F' x 0) x := by
      have hsub_fn : (fun y ↦ timeExtension hτ.le F y s - timeExtension hτ.le F y 0) =
          (fun y ↦ F (slabMk y ⟨s, hs⟩)) - (fun y ↦ F (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) := by
        ext y; simp [timeExtension_def, projIcc_of_mem hτ.le hs]
      rw [hsub_fn, timeExtension_of_mem hτ.le F' x ⟨s, hs⟩,
        timeExtension_of_mem hτ.le F' x ⟨0, left_mem_Icc.mpr hτ.le⟩]
      exact (h_fd ⟨s, hs⟩ x).sub (h_fd ⟨0, left_mem_Icc.mpr hτ.le⟩ x)
    exact (hfd_L.congr_of_eventuallyEq hev.symm).unique (h_diff_fd x hx)
  have hcL : ContinuousOn (fun x ↦ timeExtension hτ.le F' x s -
      timeExtension hτ.le F' x 0) (closure Q) :=
    ((continuous_timeExtension hτ.le hF'_c).comp
      (continuous_const.prodMk continuous_id)).continuousOn.sub
      ((continuous_timeExtension hτ.le hF'_c).comp
        (continuous_const.prodMk continuous_id)).continuousOn
  have hcR : ContinuousOn (fun x ↦ ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x r) (closure Q) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    change Continuous (fun x : closure Q ↦ ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x.val r)
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : closure Q) r ↦ timeExtension hτ.le F₁' x.val r) ?_ 0 s
    exact (continuous_timeExtension hτ.le hF₁'_c).comp
      (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))
  exact EqOn.of_subset_closure hQ_int hcL hcR subset_closure subset_rfl

private lemma timeExtension_spatialFDerivL_sub_eq_integral
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_open : IsOpen Q) {τ : ℝ} {hτ : 0 < τ}
    {w w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw₁ : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, w₁ (slabMk x t) = timeDerivL w (slabMk x t))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ) :
    ∀ x ∈ closure Q,
      timeExtension hτ.le (spatialFDerivL w) x s - timeExtension hτ.le (spatialFDerivL w) x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le (spatialFDerivL w₁) x r :=
  timeExtension_slice_sub_eq_integral hQ_open hτ one_lt_two hs
    w w₁ (spatialFDerivL w) (spatialFDerivL w₁)
    (valueL w₁).continuous (spatialFDerivL w).continuous (spatialFDerivL w₁).continuous
    (fun _ hx ↦ timeExtension_sub_eq_integral hw₁ hx hs)
    (fun t x ↦ w.hasSpatialFDerivAt t x)
    (fun y x₀ _ hr ↦ spatialFDeriv_taylor_err w₁ hs y x₀ hr)

private lemma timeExtension_spatialSecondFDerivL_sub_eq_integral
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_open : IsOpen Q) {τ : ℝ} {hτ : 0 < τ}
    {w w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw₁ : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, w₁ (slabMk x t) = timeDerivL w (slabMk x t))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ) :
    ∀ x ∈ closure Q,
      timeExtension hτ.le (spatialSecondFDerivL w) x s -
          timeExtension hτ.le (spatialSecondFDerivL w) x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le (spatialSecondFDerivL w₁) x r :=
  timeExtension_slice_sub_eq_integral hQ_open hτ (by norm_num : (1 : ℝ) < 3 / 2) hs
    (spatialFDerivL w) (spatialFDerivL w₁)
    (spatialSecondFDerivL w) (spatialSecondFDerivL w₁)
    (spatialFDerivL w₁).continuous (spatialSecondFDerivL w).continuous
    (spatialSecondFDerivL w₁).continuous
    (fun _ hx ↦ timeExtension_spatialFDerivL_sub_eq_integral hQ_open hw₁ hs _ hx)
    (fun t x ↦ w.hasSpatialSecondFDerivAt t x)
    (fun y x₀ _ hr ↦ spatialSecondFDeriv_taylor_err w₁ hs y x₀ hr)

private lemma hasDerivWithinAt_of_timeExtension_integral
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {τ : ℝ} (hτ : 0 < τ) (F F₁ : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → Y)
    (hF₁_c : Continuous F₁) (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ)
    (hsub : ∀ s ∈ Icc (0 : ℝ) τ,
      timeExtension hτ.le F x s - timeExtension hτ.le F x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ x r) :
    HasDerivWithinAt (timeExtension hτ.le F x) (F₁ (slabMk x t)) (Icc 0 τ) t.val := by
  have hcont := (continuous_timeExtension hτ.le hF₁_c).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x))
  have ht_fact : Fact (t.val ∈ Icc 0 τ) := ⟨t.property⟩
  have hd_int := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := t.val)
    (s := Icc 0 τ) (t := Icc 0 τ) (hcont.intervalIntegrable 0 t.val)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousWithinAt
  have hd_add := hd_int.const_add (timeExtension hτ.le F x 0)
  have hcongr : EqOn (fun s ↦ timeExtension hτ.le F x 0 +
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ x r)
      (timeExtension hτ.le F x) (Icc 0 τ) := by
    intro s hs; dsimp only; rw [← hsub s hs]; abel
  have hd' := hd_add.congr_of_eventuallyEq hcongr.symm.eventuallyEq_nhdsWithin
      (hcongr t.property).symm
  simpa only [Function.comp_apply, id_eq, timeExtension_of_mem hτ.le F₁ x t] using hd'

/-- Commutation of time and spatial derivatives on `closure Q × [0, τ]` for
`w₁ = timeDerivL w` in `ParabolicC2HolderSpace (1 / 2)`. -/
theorem hasDerivWithinAt_jet_of_timeDerivL_eq
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_open : IsOpen Q) {τ : ℝ} {hτ : 0 < τ}
    {w w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw₁ : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, w₁ (slabMk x t) = timeDerivL w (slabMk x t)) :
    ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      HasDerivWithinAt (timeExtension hτ.le w x) (w₁ (slabMk x t)) (Icc 0 τ) t.val ∧
      HasDerivWithinAt (timeExtension hτ.le (spatialFDerivL w) x)
        (spatialFDerivL w₁ (slabMk x t)) (Icc 0 τ) t.val ∧
      HasDerivWithinAt (timeExtension hτ.le (spatialSecondFDerivL w) x)
        (spatialSecondFDerivL w₁ (slabMk x t)) (Icc 0 τ) t.val := fun x hx t ↦
  ⟨by have hd := w.hasTimeDerivWithinAt x t; rwa [← hw₁ x hx t] at hd,
   hasDerivWithinAt_of_timeExtension_integral hτ (spatialFDerivL w) (spatialFDerivL w₁)
     (spatialFDerivL w₁).continuous x t
     (fun s hs ↦ timeExtension_spatialFDerivL_sub_eq_integral hQ_open hw₁ hs x hx),
   hasDerivWithinAt_of_timeExtension_integral hτ (spatialSecondFDerivL w) (spatialSecondFDerivL w₁)
     (spatialSecondFDerivL w₁).continuous x t
     (fun s hs ↦ timeExtension_spatialSecondFDerivL_sub_eq_integral hQ_open hw₁ hs x hx)⟩

end TimeSpaceCommutation

/-! ### Section 3: Compatibility time-Taylor coefficients and recursive `ΦStep` -/

section CompatRecursion

/-- Time-Taylor coefficients `uCoeff F u₀ j x = ∂_t^j (nlCompatPoly F u₀ j)(x, 0)`. -/
@[expose] def uCoeff
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) : ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => u₀
  | j + 1 => fun x ↦ qbPDeriv (List.replicate j none) (nlOp F (nlCompatPoly F u₀ j)) x 0

/-- Zeroth compatibility coefficient equals `u₀`. -/
@[simp] theorem uCoeff_zero
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    uCoeff F u₀ 0 = u₀ := rfl

/-- Successor compatibility coefficient formula. -/
theorem uCoeff_succ
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    uCoeff F u₀ (j + 1) x =
      qbPDeriv (List.replicate j none) (nlOp F (nlCompatPoly F u₀ j)) x 0 := rfl

/-- Every `uCoeff F u₀ j` is `C^∞` on `V_init`. -/
theorem contDiffAt_uCoeff
    {V_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hu₀ : ∀ x ∈ V_init, ContDiffAt ℝ ∞ u₀ x)
    (hmem : ∀ x ∈ V_init, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (j : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V_init) :
    ContDiffAt ℝ ∞ (uCoeff F u₀ j) x := by
  cases j with
  | zero => exact hu₀ x hx
  | succ j =>
    have hPj := contDiffAt_nlCompatPoly hΩ hF (hu₀ x hx) (hmem x hx) j 0
    have hmemj : parJet2 (nlCompatPoly F u₀ j) (x, 0) ∈ Ω_jet := by
      rw [parJet2_nlCompatPoly_at_zero]; exact hmem x hx
    exact (contDiffAt_parDeriv_top (contDiffAt_nlOp_top hΩ hF hPj hmemj)
      (List.replicate j none)).comp x (contDiffAt_id.prodMk contDiffAt_const)

private lemma iteratedDeriv_nlCompatPoly_tpow_zero (r m : ℕ) :
    iteratedDeriv r (fun t : ℝ ↦ t ^ m / (m.factorial : ℝ)) 0 = if r = m then 1 else 0 := by
  have hfn : (fun t : ℝ ↦ t ^ m / (m.factorial : ℝ)) =
      fun t : ℝ ↦ ((m.factorial : ℝ)⁻¹) * t ^ m := by ext t; rw [div_eq_inv_mul]
  rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rcases lt_trichotomy r m with hlt | rfl | hgt
  · have hne : m - r ≠ 0 := by omega
    simp [hlt.ne, hne]
  · simp only [↓reduceIte, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero r))
  · simp [hgt.ne', Nat.descFactorial_eq_zero_iff_lt.mpr hgt]

private lemma contDiff_nlCompatPoly_slice
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (nlCompatPoly F u₀ m x) := by
  induction m with
  | zero => exact contDiff_const
  | succ m' ih' =>
    have hadd : nlCompatPoly F u₀ (m' + 1) x = fun t ↦ nlCompatPoly F u₀ m' x t +
        (t ^ (m' + 1) / ((m' + 1).factorial : ℝ)) *
          qbPDeriv (List.replicate m' none) (nlOp F (nlCompatPoly F u₀ m')) x 0 := rfl
    rw [hadd]
    exact ih'.add (((contDiff_id.pow (m' + 1)).div_const _).mul contDiff_const)

/-- For `j ≤ K`, the `j`-th time derivative of `nlCompatPoly F u₀ K x` at `0` equals
`uCoeff F u₀ j x`. -/
theorem iteratedDeriv_nlCompatPoly_eq_uCoeff
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    {j K : ℕ} (hjk : j ≤ K) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedDeriv j (nlCompatPoly F u₀ K x) 0 = uCoeff F u₀ j x := by
  have hcontdiff := fun m ↦ contDiff_nlCompatPoly_slice F u₀ m x
  have hpoly : ∀ m r, m < r → iteratedDeriv r (nlCompatPoly F u₀ m x) 0 = 0 := by
    intro m
    induction m with
    | zero =>
      intro r hr
      rw [iteratedDeriv_eq_iteratedFDeriv]
      have h0 : nlCompatPoly F u₀ 0 x = fun _ ↦ u₀ x := rfl
      rw [h0, iteratedFDeriv_const_of_ne (by omega)]
      rfl
    | succ m ihm =>
      intro r hr
      have hcd2 : ContDiff ℝ ∞ (fun t : ℝ ↦ (t ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          uCoeff F u₀ (m + 1) x) :=
        ((contDiff_id.pow (m + 1)).div_const _).mul contDiff_const
      change iteratedDeriv r ((nlCompatPoly F u₀ m x) +
          (fun t : ℝ ↦ (t ^ (m + 1) / ((m + 1).factorial : ℝ)) * uCoeff F u₀ (m + 1) x)) 0 = 0
      rw [iteratedDeriv_add ((hcontdiff m).contDiffAt.of_le (by simp))
        (hcd2.contDiffAt.of_le (by simp)), ihm r (by omega), zero_add,
        iteratedDeriv_mul_const_field, iteratedDeriv_nlCompatPoly_tpow_zero]
      split_ifs with h
      · omega
      · simp
  induction K generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    rw [iteratedDeriv_zero]
    rfl
  | succ K ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · have hcd2 : ContDiff ℝ ∞ (fun t : ℝ ↦ (t ^ (K + 1) / ((K + 1).factorial : ℝ)) *
          uCoeff F u₀ (K + 1) x) := ((contDiff_id.pow (K + 1)).div_const _).mul contDiff_const
      rw [show nlCompatPoly F u₀ (K + 1) x = (nlCompatPoly F u₀ K x) + (fun t : ℝ ↦
          (t ^ (K + 1) / ((K + 1).factorial : ℝ)) * uCoeff F u₀ (K + 1) x) from rfl,
        iteratedDeriv_add ((hcontdiff K).contDiffAt.of_le (by simp))
          (hcd2.contDiffAt.of_le (by simp)), hpoly K (K + 1) (Nat.lt_succ_self K), zero_add,
        iteratedDeriv_mul_const_field, iteratedDeriv_nlCompatPoly_tpow_zero]
      simp
    · have hcd2 : ContDiff ℝ ∞ (fun t : ℝ ↦ (t ^ (K + 1) / ((K + 1).factorial : ℝ)) *
          uCoeff F u₀ (K + 1) x) := ((contDiff_id.pow (K + 1)).div_const _).mul contDiff_const
      rw [show nlCompatPoly F u₀ (K + 1) x = (nlCompatPoly F u₀ K x) + (fun t : ℝ ↦
          (t ^ (K + 1) / ((K + 1).factorial : ℝ)) * uCoeff F u₀ (K + 1) x) from rfl,
        iteratedDeriv_add ((hcontdiff K).contDiffAt.of_le (by simp))
          (hcd2.contDiffAt.of_le (by simp)), ih (Nat.lt_succ_iff.mp hlt),
        iteratedDeriv_mul_const_field, iteratedDeriv_nlCompatPoly_tpow_zero]
      split_ifs with h
      · exact (hlt.ne h).elim
      · simp

/-- Under infinite-order compatibility, `uCoeff F u₀ (j + 1) x = 0` on `U_init ∩ frontier Q`. -/
theorem uCoeff_succ_eq_zero_on_frontier
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U_init ∩ frontier Q) (hu₀ : ContDiffAt ℝ ∞ u₀ x)
    (hmem : (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet) (j : ℕ) :
    uCoeff F u₀ (j + 1) x = 0 := by
  rw [← iteratedDeriv_nlCompatPoly_eq_uCoeff F u₀ le_rfl x]
  have hconst : nlCompatPoly F u₀ (j + 1) x = fun _ ↦ g x :=
    funext fun t ↦ nlCompatPoly_eq_g_on_frontier hΩ hF hcompat hx hu₀ hmem (j + 1) t
  rw [hconst, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  simp

/-- Recursive lower-order forcing term `ΦStep F_ext k` for the `k`-th time-differentiated
linearized PDE. -/
@[expose] def ΦStep {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (F_ext : E' → ℝ) : (k : ℕ) → (Fin k → E') → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | k + 2, q =>
      fderiv ℝ (fderiv ℝ F_ext) (q 0) (q ⟨1, by omega⟩) (q ⟨k + 1, by omega⟩) +
      fderiv ℝ (ΦStep F_ext (k + 1)) (fun i : Fin (k + 1) ↦ q ⟨i.val, by omega⟩)
        (fun i : Fin (k + 1) ↦ q ⟨i.val + 1, by omega⟩)

/-- `ΦStep F_ext 1` vanishes identically. -/
@[simp] theorem ΦStep_one {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (F_ext : E' → ℝ) (q : Fin 1 → E') :
    ΦStep F_ext 1 q = 0 := rfl

/-- Unfolding recurrence for `ΦStep F_ext (k + 2)`. -/
@[simp] theorem ΦStep_add_two {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (F_ext : E' → ℝ) (k : ℕ) (q : Fin (k + 2) → E') :
    ΦStep F_ext (k + 2) q =
      fderiv ℝ (fderiv ℝ F_ext) (q 0) (q ⟨1, by omega⟩) (q ⟨k + 1, by omega⟩) +
      fderiv ℝ (ΦStep F_ext (k + 1)) (fun i : Fin (k + 1) ↦ q ⟨i.val, by omega⟩)
        (fun i : Fin (k + 1) ↦ q ⟨i.val + 1, by omega⟩) := rfl

/-- When `F_ext` is globally `C^∞`, `ΦStep F_ext k` is globally `C^∞` for every `k : ℕ`. -/
theorem contDiff_ΦStep {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F_ext : E' → ℝ} (hF : ContDiff ℝ ∞ F_ext) (k : ℕ) :
    ContDiff ℝ ∞ (ΦStep F_ext k) := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih =>
    cases k with
    | zero => exact contDiff_const
    | succ k =>
      have hfd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ F_ext)) :=
        ((hF.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))
      have h1 : ContDiff ℝ ∞ (fun q : Fin (k + 2) → E' ↦
          fderiv ℝ (fderiv ℝ F_ext) (q 0) (q ⟨1, by omega⟩) (q ⟨k + 1, by omega⟩)) :=
        ((hfd2.comp (contDiff_apply ℝ (fun _ : Fin (k + 2) ↦ E') (0 : Fin (k + 2)))).clm_apply
          (contDiff_apply ℝ (fun _ : Fin (k + 2) ↦ E') (⟨1, by omega⟩ : Fin (k + 2)))).clm_apply
          (contDiff_apply ℝ (fun _ : Fin (k + 2) ↦ E') (⟨k + 1, by omega⟩ : Fin (k + 2)))
      let hL₀ : (Fin (k + 2) → E') →L[ℝ] (Fin (k + 1) → E') :=
        ContinuousLinearMap.pi fun i ↦
          (ContinuousLinearMap.proj ⟨i.val, by omega⟩ : (Fin (k + 2) → E') →L[ℝ] E')
      let hL₁ : (Fin (k + 2) → E') →L[ℝ] (Fin (k + 1) → E') :=
        ContinuousLinearMap.pi fun i ↦
          (ContinuousLinearMap.proj ⟨i.val + 1, by omega⟩ : (Fin (k + 2) → E') →L[ℝ] E')
      have h2 : ContDiff ℝ ∞ (fun q : Fin (k + 2) → E' ↦
          fderiv ℝ (ΦStep F_ext (k + 1)) (hL₀ q) (hL₁ q)) :=
        ((ih.fderiv_right (m := ∞) (by simp)).comp hL₀.contDiff).clm_apply hL₁.contDiff
      have h_eq' : (fun q : Fin (k + 2) → E' ↦
          fderiv ℝ (fderiv ℝ F_ext) (q 0) (q ⟨1, by omega⟩) (q ⟨k + 1, by omega⟩) +
          fderiv ℝ (ΦStep F_ext (k + 1)) (fun i : Fin (k + 1) ↦ q ⟨i.val, by omega⟩)
            (fun i : Fin (k + 1) ↦ q ⟨i.val + 1, by omega⟩)) =
          fun q ↦ fderiv ℝ (fderiv ℝ F_ext) (q 0) (q ⟨1, by omega⟩) (q ⟨k + 1, by omega⟩) +
            fderiv ℝ (ΦStep F_ext (k + 1)) (hL₀ q) (hL₁ q) := by
        ext q
        have ha : (fun i : Fin (k + 1) ↦ q ⟨i.val, by omega⟩) = hL₀ q := by
          ext i; simp [hL₀]
        have hb : (fun i : Fin (k + 1) ↦ q ⟨i.val + 1, by omega⟩) = hL₁ q := by
          ext i; simp [hL₁]
        rw [ha, hb]
      change ContDiff ℝ ∞ fun q : Fin (k + 2) → E' ↦
        fderiv ℝ (fderiv ℝ F_ext) (q 0) (q ⟨1, by omega⟩) (q ⟨k + 1, by omega⟩) +
        fderiv ℝ (ΦStep F_ext (k + 1)) (fun i : Fin (k + 1) ↦ q ⟨i.val, by omega⟩)
          (fun i : Fin (k + 1) ↦ q ⟨i.val + 1, by omega⟩)
      rw [h_eq']
      exact h1.add h2

private lemma natCast_withTop_ne_infty (a : ℕ) : ((a : ℕ) : WithTop ℕ∞) ≠ ∞ := by
  rw [← WithTop.coe_natCast]
  exact mt WithTop.coe_eq_coe.mp (ENat.natCast_ne_top a)

private lemma iteratedDeriv_eq_qbPDeriv {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {m : ℕ} {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : ContDiffAt ℝ ((m : ℕ) : WithTop ℕ∞) (uncurry w) p) :
    iteratedDeriv m (w p.1) p.2 = qbPDeriv (List.replicate m none) w p.1 p.2 := by
  induction m generalizing p with
  | zero => simp [iteratedDeriv_zero, qbPDeriv_nil]
  | succ m ihm =>
    have hp' : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ((m : ℕ) : WithTop ℕ∞) (uncurry w) q :=
      (hp.of_le (by exact_mod_cast Nat.le_succ m)).eventually (natCast_withTop_ne_infty m)
    have hev_t : (fun τ ↦ iteratedDeriv m (w p.1) τ) =ᶠ[𝓝 p.2]
        fun τ ↦ qbPDeriv (List.replicate m none) w p.1 τ :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually hp').mono fun τ hτ ↦
        ihm hτ
    have hpd : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv (List.replicate m none) w)) p :=
      contDiffAt_parDeriv_nat (List.replicate m none) (by
        simpa [List.length_replicate, add_comm] using hp)
    rw [List.replicate_succ, parDeriv_cons,
      parDeriv1_none_eq_deriv (hpd.differentiableAt one_ne_zero),
      iteratedDeriv_succ, ← hev_t.deriv_eq]

private lemma fderiv_slice_eq_comp_inl {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : ContDiffAt ℝ (4 : ℕ) f (x, t)) :
    fderiv ℝ (fun y ↦ f (y, t)) =ᶠ[𝓝 x]
      fun y ↦ (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ _ ℝ)
          (fderiv ℝ f (y, t)) := by
  have hloc_y : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (4 : ℕ) f (y, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (hf.eventually (by simp))
  refine hloc_y.mono fun y hy ↦ ?_
  have hy_fd : HasFDerivAt f (fderiv ℝ f (y, t)) (y, t) :=
    (hy.differentiableAt (by decide)).hasFDerivAt
  have hline_y : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ (y', t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  exact (hy_fd.comp y hline_y).fderiv

private lemma iteratedDeriv_hessian_entry_hasDerivAt {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} {m : ℕ}
    (hcd4 : ContDiffAt ℝ (4 : ℕ)
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ iteratedDeriv m (w q.1) q.2) (x, s))
    (hcd1 : ContDiffAt ℝ (3 : ℕ)
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ iteratedDeriv (m + 1) (w q.1) q.2) (x, s))
    (i j' : Fin n) :
    HasDerivAt (fun t ↦ hessianMatrix (fun y ↦ iteratedDeriv m (w y) t) x i j')
      (hessianMatrix (fun y ↦ iteratedDeriv (m + 1) (w y) s) x i j') s := by
  let Euc := EuclideanSpace ℝ (Fin n)
  let f : Euc × ℝ → ℝ := fun q ↦ iteratedDeriv m (w q.1) q.2
  let g₁ : Euc × ℝ → ℝ := fun q ↦ iteratedDeriv (m + 1) (w q.1) q.2
  let inl : Euc →L[ℝ] Euc × ℝ := ContinuousLinearMap.inl ℝ Euc ℝ
  let ei : Euc × ℝ := (EuclideanSpace.single i 1, (0 : ℝ))
  let ej : Euc × ℝ := (EuclideanSpace.single j' 1, (0 : ℝ))
  let ev_ij : (Euc × ℝ →L[ℝ] Euc × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ej).comp (ContinuousLinearMap.apply ℝ (Euc × ℝ →L[ℝ] ℝ) ei)
  let H_ij : Euc × ℝ → ℝ := ev_ij ∘ fderiv ℝ (fderiv ℝ f)
  have hH_cd : ContDiffAt ℝ (2 : ℕ) H_ij (x, s) :=
    ev_ij.contDiff.contDiffAt.comp (x, s)
      ((hcd4.fderiv_right (m := 3) (by decide)).fderiv_right (m := 2) (by decide))
  have hev_t : (fun t ↦ hessianMatrix (fun y ↦ iteratedDeriv m (w y) t) x i j') =ᶠ[𝓝 s]
      fun t ↦ H_ij (x, t) := by
    have hloc : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ (4 : ℕ) f (x, t) :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hcd4.eventually (by simp))
    refine hloc.mono fun t ht ↦ ?_
    change hessianMatrix (fun y ↦ f (y, t)) x i j' = H_ij (x, t)
    rw [hessianMatrix_apply]
    have hev_y := fderiv_slice_eq_comp_inl ht
    have hfd2_f : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (x, t)) (x, t) :=
      ((ht.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_y : HasFDerivAt
        (fun y ↦ (ContinuousLinearMap.compL ℝ Euc (Euc × ℝ) ℝ).flip inl (fderiv ℝ f (y, t)))
        (((ContinuousLinearMap.compL ℝ Euc (Euc × ℝ) ℝ).flip inl).comp
          ((fderiv ℝ (fderiv ℝ f) (x, t)).comp inl)) x :=
      ((ContinuousLinearMap.compL ℝ Euc (Euc × ℝ) ℝ).flip inl).hasFDerivAt.comp x
        (hfd2_f.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))
    rw [hev_y.fderiv_eq, hcomp_y.fderiv]
    rfl
  have hfd_eq : fderiv ℝ H_ij (x, s) ((0 : Euc), (1 : ℝ)) =
      hessianMatrix (fun y ↦ iteratedDeriv (m + 1) (w y) s) x i j' := by
    have hfd_H : fderiv ℝ H_ij (x, s) ((0 : Euc), (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x, s) ((0 : Euc), (1 : ℝ)) ei ej := by
      have hcompH : HasFDerivAt H_ij
          (ev_ij.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x, s))) (x, s) :=
        ev_ij.hasFDerivAt.comp (x, s)
          (((hcd4.fderiv_right (m := 3) (by decide)).fderiv_right (m := 1)
            (by decide)).differentiableAt one_ne_zero).hasFDerivAt
      rw [hcompH.fderiv]; rfl
    have hsym1 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x, s) ((0 : Euc), (1 : ℝ)) ei =
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x, s) ei ((0 : Euc), (1 : ℝ)) :=
      ((hcd4.fderiv_right (m := 3) (by decide)).isSymmSndFDerivAt
        (by norm_num : minSmoothness ℝ 2 ≤ 3)).eq ((0 : Euc), (1 : ℝ)) ei
    let ev01j : (Euc × ℝ →L[ℝ] Euc × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ ej).comp
        (ContinuousLinearMap.apply ℝ (Euc × ℝ →L[ℝ] ℝ) ((0 : Euc), (1 : ℝ)))
    have hev_p : (ev01j ∘ fderiv ℝ (fderiv ℝ f)) =ᶠ[𝓝 (x, s)]
        fun p ↦ fderiv ℝ g₁ p ej := by
      refine (hcd4.eventually (by simp)).mono fun p hp ↦ ?_
      dsimp only [Function.comp_apply, ev01j, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply]
      have hsym_p := (hp.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 4)).eq
        ((0 : Euc), (1 : ℝ)) ej
      rw [hsym_p]
      have hev_q : (fun q ↦ fderiv ℝ f q ((0 : Euc), (1 : ℝ))) =ᶠ[𝓝 p] g₁ := by
        refine (hp.eventually (by simp)).mono fun q hq ↦ ?_
        have hline : HasDerivAt (fun τ : ℝ ↦ (q.1, τ)) ((0 : Euc), (1 : ℝ)) q.2 :=
          (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
        dsimp only [f, g₁]
        rw [iteratedDeriv_succ]
        exact ((hq.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q.2 hline).deriv.symm
      have hclm : HasFDerivAt (fun q ↦ fderiv ℝ f q ((0 : Euc), (1 : ℝ)))
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc), (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ f) p)) p :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : Euc), (1 : ℝ))).hasFDerivAt.comp p
          ((hp.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
      rw [← hev_q.fderiv_eq, hclm.fderiv]; rfl
    have hfd_lhs : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x, s) ei ((0 : Euc), (1 : ℝ)) ej =
        fderiv ℝ (ev01j ∘ fderiv ℝ (fderiv ℝ f)) (x, s) ei := by
      have hcomp : HasFDerivAt (ev01j ∘ fderiv ℝ (fderiv ℝ f))
          (ev01j.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x, s))) (x, s) :=
        ev01j.hasFDerivAt.comp (x, s)
          (((hcd4.fderiv_right (m := 3) (by decide)).fderiv_right (m := 1)
            (by decide)).differentiableAt one_ne_zero).hasFDerivAt
      rw [hcomp.fderiv]; rfl
    have hfd_rhs : hessianMatrix (fun y ↦ iteratedDeriv (m + 1) (w y) s) x i j' =
        fderiv ℝ (fun p ↦ fderiv ℝ g₁ p ej) (x, s) ei := by
      have hcomp_v : HasFDerivAt (fun p ↦ fderiv ℝ g₁ p ej)
          ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ g₁) (x, s))) (x, s) :=
        (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp (x, s)
          ((hcd1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
      have hev_y : fderiv ℝ (fun y ↦ iteratedDeriv (m + 1) (w y) s) =ᶠ[𝓝 x]
          fun y ↦ (ContinuousLinearMap.compL ℝ Euc (Euc × ℝ) ℝ).flip inl (fderiv ℝ g₁ (y, s)) := by
        have hloc_y : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (3 : ℕ) g₁ (y, s) :=
          (continuousAt_id.prodMk continuousAt_const).eventually (hcd1.eventually (by simp))
        refine hloc_y.mono fun y hy ↦ ?_
        have hy_fd : HasFDerivAt g₁ (fderiv ℝ g₁ (y, s)) (y, s) :=
          (hy.differentiableAt (by decide)).hasFDerivAt
        have hline_y : HasFDerivAt (fun y' : Euc ↦ (y', s)) inl y :=
          (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
        exact (hy_fd.comp y hline_y).fderiv
      have hcomp_y2 : HasFDerivAt
          (fun y ↦ (ContinuousLinearMap.compL ℝ Euc (Euc × ℝ) ℝ).flip inl (fderiv ℝ g₁ (y, s)))
          (((ContinuousLinearMap.compL ℝ Euc (Euc × ℝ) ℝ).flip inl).comp
            ((fderiv ℝ (fderiv ℝ g₁) (x, s)).comp inl)) x :=
        ((ContinuousLinearMap.compL ℝ Euc (Euc × ℝ) ℝ).flip inl).hasFDerivAt.comp x
          (((hcd1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt.comp
            x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)))
      rw [hessianMatrix_apply, hev_y.fderiv_eq, hcomp_y2.fderiv, hcomp_v.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.apply_apply]
      rfl
    rw [hfd_H, hsym1, hfd_lhs, hev_p.fderiv_eq, hfd_rhs]
  have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0 : Euc), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  have hH_dt := (hH_cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s hline
  rw [hfd_eq] at hH_dt
  exact hH_dt.congr_of_eventuallyEq hev_t

private lemma jetCurve_hasDerivAt_of_smooth {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} {j : ℕ}
    (hw : ContDiffAt ℝ ((j + 5 : ℕ) : WithTop ℕ∞) (uncurry w) (x, s)) :
    let Jet4 := EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ
    let jetJ : ℕ → ℝ → Jet4 := fun m t ↦
      if m = 0 then (x, w x t, gradient (fun y ↦ w y t) x, hessianMatrix (fun y ↦ w y t) x)
      else (0, iteratedDeriv m (w x) t, gradient (fun y ↦ iteratedDeriv m (w y) t) x,
        hessianMatrix (fun y ↦ iteratedDeriv m (w y) t) x)
    HasDerivAt (jetJ j) (jetJ (j + 1) s) s := by
  intro Jet4 jetJ
  let Euc := EuclideanSpace ℝ (Fin n)
  have hcd_m : ∀ (m k : ℕ), m + k ≤ j + 5 →
      ContDiffAt ℝ (k : ℕ) (fun p : Euc × ℝ ↦ iteratedDeriv m (w p.1) p.2) (x, s) := by
    intro m k hmk
    have hw_mk : ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) (uncurry w) (x, s) :=
      hw.of_le (by exact_mod_cast hmk)
    have hev : (fun p : Euc × ℝ ↦ iteratedDeriv m (w p.1) p.2) =ᶠ[𝓝 (x, s)]
        uncurry (qbPDeriv (List.replicate m none) w) := by
      have hloc : ∀ᶠ p in 𝓝 (x, s),
          ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) (uncurry w) p :=
        hw_mk.eventually (natCast_withTop_ne_infty (m + k))
      exact hloc.mono fun p hp ↦
        iteratedDeriv_eq_qbPDeriv (hp.of_le (by exact_mod_cast (Nat.le_add_right m k)))
    have hpd : ContDiffAt ℝ (k : ℕ) (uncurry (qbPDeriv (List.replicate m none) w)) (x, s) :=
      contDiffAt_parDeriv_nat (List.replicate m none) (by
        simpa [List.length_replicate, Nat.cast_add, add_comm] using hw_mk)
    exact hpd.congr_of_eventuallyEq hev
  have hval_d : ∀ m ≤ j, HasDerivAt (fun t ↦ iteratedDeriv m (w x) t)
      (iteratedDeriv (m + 1) (w x) s) s := fun m hm ↦ by
    have hd := ((hcd_m m 1 (by omega)).differentiableAt (by simp)).comp s
      ((differentiableAt_const x).prodMk differentiableAt_id)
    rw [iteratedDeriv_succ]
    exact hd.hasDerivAt
  have hgrad_d : ∀ m ≤ j, HasDerivAt (fun t ↦ gradient (fun y ↦ iteratedDeriv m (w y) t) x)
      (gradient (fun y ↦ iteratedDeriv (m + 1) (w y) s) x) s := fun m hm ↦ by
    let preInl : (Euc × ℝ →L[ℝ] ℝ) →L[ℝ] (Euc →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ Euc (Euc × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ Euc ℝ)
    let G : Euc × ℝ → Euc →L[ℝ] ℝ := fun p ↦
      preInl (fderiv ℝ (fun q : Euc × ℝ ↦ iteratedDeriv m (w q.1) q.2) p)
    have hcd3 : ContDiffAt ℝ (3 : ℕ) (fun p : Euc × ℝ ↦ iteratedDeriv m (w p.1) p.2) (x, s) :=
      hcd_m m 3 (by omega)
    have hG_cd : ContDiffAt ℝ (2 : ℕ) G (x, s) :=
      preInl.contDiff.contDiffAt.comp (x, s) (hcd3.fderiv_right (m := 2) (by decide))
    have hev_t : (fun t ↦ gradient (fun y ↦ iteratedDeriv m (w y) t) x) =ᶠ[𝓝 s]
        fun t ↦ gradOfCLM (G (x, t)) := by
      have hloc : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ (3 : ℕ)
          (fun q : Euc × ℝ ↦ iteratedDeriv m (w q.1) q.2) (x, t) :=
        (continuousAt_const.prodMk continuousAt_id).eventually (hcd3.eventually (by simp))
      refine hloc.mono fun t ht ↦ ?_
      change gradient (fun y ↦ iteratedDeriv m (w y) t) x = gradOfCLM (G (x, t))
      rw [← gradOfCLM_fderiv]
      congr 1
      have h1 : HasFDerivAt (fun y ↦ (y, t)) (ContinuousLinearMap.inl ℝ Euc ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp x h1).fderiv
    have hG_dt : HasDerivAt (fun t ↦ gradOfCLM (G (x, t)))
        (gradOfCLM (fderiv ℝ G (x, s) ((0 : Euc), (1 : ℝ)))) s := by
      have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0 : Euc), (1 : ℝ)) s :=
        (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
      exact gradOfCLM.hasFDerivAt.comp_hasDerivAt s
        ((hG_cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s hline)
    have hev_t_full : ∀ᶠ p in 𝓝 (x, s),
        iteratedDeriv (m + 1) (w p.1) p.2 =
          fderiv ℝ (fun q : Euc × ℝ ↦ iteratedDeriv m (w q.1) q.2) p ((0 : Euc), (1 : ℝ)) := by
      refine (hcd3.eventually (by simp)).mono fun p hp ↦ ?_
      have hline : HasDerivAt (fun τ : ℝ ↦ (p.1, τ)) ((0 : Euc), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      rw [iteratedDeriv_succ]
      exact ((hp.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
    have hfd_eq : fderiv ℝ G (x, s) ((0 : Euc), (1 : ℝ)) =
        fderiv ℝ (fun y ↦ iteratedDeriv (m + 1) (w y) s) x := by
      ext v
      have hsym := hcd3.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 3)
      have h1 : fderiv ℝ G (x, s) ((0 : Euc), (1 : ℝ)) v =
          fderiv ℝ (fderiv ℝ (fun q : Euc × ℝ ↦ iteratedDeriv m (w q.1) q.2)) (x, s)
            ((0 : Euc), (1 : ℝ)) (v, (0 : ℝ)) := by
        have hfdG : HasFDerivAt G
            (preInl.comp
              (fderiv ℝ (fderiv ℝ (fun q : Euc × ℝ ↦ iteratedDeriv m (w q.1) q.2)) (x, s)))
            (x, s) :=
          preInl.hasFDerivAt.comp (x, s)
            ((hcd3.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
        rw [hfdG.fderiv]; rfl
      have h2 : fderiv ℝ (fun y ↦ iteratedDeriv (m + 1) (w y) s) x v =
          fderiv ℝ (fderiv ℝ (fun q : Euc × ℝ ↦ iteratedDeriv m (w q.1) q.2)) (x, s)
            (v, (0 : ℝ)) ((0 : Euc), (1 : ℝ)) := by
        have hev_x : (fun y ↦ iteratedDeriv (m + 1) (w y) s) =ᶠ[𝓝 x]
            fun y ↦ fderiv ℝ (fun q : Euc × ℝ ↦ iteratedDeriv m (w q.1) q.2) (y, s)
              ((0 : Euc), (1 : ℝ)) :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hev_t_full
        rw [hev_x.fderiv_eq]
        have hcomp : HasFDerivAt
            (fun y ↦ fderiv ℝ (fun q : Euc × ℝ ↦ iteratedDeriv m (w q.1) q.2) (y, s)
              ((0 : Euc), (1 : ℝ)))
            ((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc), (1 : ℝ))).comp
              ((fderiv ℝ (fderiv ℝ (fun q : Euc × ℝ ↦ iteratedDeriv m (w q.1) q.2)) (x, s)).comp
                (ContinuousLinearMap.inl ℝ Euc ℝ))) x :=
          (ContinuousLinearMap.apply ℝ ℝ ((0 : Euc), (1 : ℝ))).hasFDerivAt.comp x
            (((hcd3.fderiv_right (m := 1) (by decide)).differentiableAt
              one_ne_zero).hasFDerivAt.comp x
              ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)))
        rw [hcomp.fderiv]; rfl
      rw [h1, h2, hsym.eq]
    rw [hfd_eq, gradOfCLM_fderiv] at hG_dt
    exact hG_dt.congr_of_eventuallyEq hev_t
  have hhess_d : ∀ m ≤ j, HasDerivAt (fun t ↦ hessianMatrix (fun y ↦ iteratedDeriv m (w y) t) x)
      (hessianMatrix (fun y ↦ iteratedDeriv (m + 1) (w y) s) x) s := fun m hm ↦ by
    let ofCLM : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        ({ toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
          (Fin n → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    have hcomp_pi : HasDerivAt
        (fun t i j' ↦ hessianMatrix (fun y ↦ iteratedDeriv m (w y) t) x i j')
        (fun i j' ↦ hessianMatrix (fun y ↦ iteratedDeriv (m + 1) (w y) s) x i j') s := by
      rw [hasDerivAt_pi]
      intro i
      rw [hasDerivAt_pi]
      intro j'
      exact iteratedDeriv_hessian_entry_hasDerivAt
        (hcd_m m 4 (by omega)) (hcd_m (m + 1) 3 (by omega)) i j'
    exact ofCLM.hasFDerivAt.comp_hasDerivAt s hcomp_pi
  cases j with
  | zero =>
    have h0 : jetJ 0 = fun t ↦ (x, iteratedDeriv 0 (w x) t,
        gradient (fun y ↦ iteratedDeriv 0 (w y) t) x,
        hessianMatrix (fun y ↦ iteratedDeriv 0 (w y) t) x) := by
      ext t <;> simp [jetJ, iteratedDeriv_zero]
    rw [h0]
    exact (hasDerivAt_const s x).prodMk
      ((hval_d 0 (le_refl 0)).prodMk ((hgrad_d 0 (le_refl 0)).prodMk (hhess_d 0 (le_refl 0))))
  | succ m =>
    have h1 : jetJ (m + 1) = fun t ↦ (0, iteratedDeriv (m + 1) (w x) t,
        gradient (fun y ↦ iteratedDeriv (m + 1) (w y) t) x,
        hessianMatrix (fun y ↦ iteratedDeriv (m + 1) (w y) t) x) := by
      ext t <;> simp [jetJ]
    rw [h1]
    exact (hasDerivAt_const s (0 : Euc)).prodMk
      ((hval_d (m + 1) le_rfl).prodMk ((hgrad_d (m + 1) le_rfl).prodMk (hhess_d (m + 1) le_rfl)))

/-- At `(x, 0)` with `x ∈ V_init`, the compatibility coefficients satisfy the `m`-times
time-differentiated linearized PDE identity `uCoeff (m + 1) x = fderiv F_ext q₀ q_m + ΦStep m q`. -/
theorem uCoeff_succ_eq_ΦStep
    {V_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {F_ext : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hF_ext : ContDiff ℝ ∞ F_ext)
    (hu₀ : ∀ x ∈ V_init, ContDiffAt ℝ ∞ u₀ x)
    (hmem : ∀ x ∈ V_init, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V_init)
    (hF_eq : F_ext =ᶠ[𝓝 (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)]
      fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
    {m : ℕ} (hm : 1 ≤ m) :
    let q_w : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ := fun j ↦
      if j = 0 then (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)
      else (0, uCoeff F u₀ j x, gradient (uCoeff F u₀ j) x, hessianMatrix (uCoeff F u₀ j) x)
    uCoeff F u₀ (m + 1) x =
      fderiv ℝ F_ext (q_w 0) (q_w m) + ΦStep F_ext m (fun i : Fin m ↦ q_w i.val) := by
  intro q_w
  let K := m + 1
  let P_K := nlCompatPoly F u₀ K
  have hPK : ContDiffAt ℝ ∞ (uncurry P_K) (x, 0) :=
    contDiffAt_nlCompatPoly hΩ hF (hu₀ x hx) (hmem x hx) K 0
  let Jet4 := EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ
  let jetJ : ℕ → ℝ → Jet4 := fun j t ↦
    if j = 0 then (x, P_K x t, gradient (fun y ↦ P_K y t) x, hessianMatrix (fun y ↦ P_K y t) x)
    else (0, iteratedDeriv j (P_K x) t, gradient (fun y ↦ iteratedDeriv j (P_K y) t) x,
      hessianMatrix (fun y ↦ iteratedDeriv j (P_K y) t) x)
  have hjet_eq_qw : ∀ j ≤ K, jetJ j 0 = q_w j := fun j hj ↦ by
    have hev_y : (fun y ↦ iteratedDeriv j (P_K y) 0) =ᶠ[𝓝 x] uCoeff F u₀ j :=
      Filter.Eventually.of_forall fun y ↦ iteratedDeriv_nlCompatPoly_eq_uCoeff F u₀ hj y
    have hval0 : iteratedDeriv j (P_K x) 0 = uCoeff F u₀ j x := hev_y.self_of_nhds
    have hgrad0 : gradient (fun y ↦ iteratedDeriv j (P_K y) 0) x = gradient (uCoeff F u₀ j) x := by
      rw [← gradOfCLM_fderiv, hev_y.fderiv_eq, gradOfCLM_fderiv]
    have hhess0 : hessianMatrix (fun y ↦ iteratedDeriv j (P_K y) 0) x =
        hessianMatrix (uCoeff F u₀ j) x := by
      ext i j'
      rw [hessianMatrix_apply, hev_y.fderiv.fderiv_eq, hessianMatrix_apply]
    cases j with
    | zero =>
      simp only [jetJ, q_w, ↓reduceIte]
      have hp0 : P_K x 0 = u₀ x := nlCompatPoly_at_zero F u₀ K x
      have hslice : (fun y ↦ P_K y 0) = u₀ := funext fun y ↦ nlCompatPoly_at_zero F u₀ K y
      rw [hp0, hslice]
    | succ j' =>
      simp only [jetJ, q_w, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact Prod.ext rfl (Prod.ext hval0 (Prod.ext hgrad0 hhess0))
  have hjet_deriv : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j ≤ K, HasDerivAt (jetJ j) (jetJ (j + 1) s) s := by
    have hloc : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ((K + 5 : ℕ) : WithTop ℕ∞) (uncurry P_K) (x, s) :=
      (continuousAt_const.prodMk continuousAt_id).eventually
        ((hPK.of_le (by simp)).eventually (natCast_withTop_ne_infty (K + 5)))
    refine hloc.mono fun s hs j hj ↦ ?_
    exact jetCurve_hasDerivAt_of_smooth (hs.of_le (by exact_mod_cast (by omega : j + 5 ≤ K + 5)))
  have hrec : ∀ r : ℕ, 1 ≤ r → r ≤ K → ∀ᶠ s in 𝓝 (0 : ℝ),
      iteratedDeriv r (fun t ↦ F_ext (jetJ 0 t)) s =
        fderiv ℝ F_ext (jetJ 0 s) (jetJ r s) + ΦStep F_ext r (fun i : Fin r ↦ jetJ i.val s) := by
    intro r hr hrK
    induction r with
    | zero => omega
    | succ r' ih =>
      cases r' with
      | zero =>
        filter_upwards [hjet_deriv] with s hs
        rw [iteratedDeriv_one, ΦStep_one, add_zero]
        exact ((hF_ext.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
          (hs 0 (Nat.zero_le K))).deriv
      | succ r'' =>
        have ih' := ih (by omega) (by omega)
        filter_upwards [ih'.eventually_nhds, hjet_deriv] with s hs_nhds hs_d
        have hderiv1 : HasDerivAt (fun t ↦ fderiv ℝ F_ext (jetJ 0 t) (jetJ (r'' + 1) t))
            (fderiv ℝ (fderiv ℝ F_ext) (jetJ 0 s) (jetJ 1 s) (jetJ (r'' + 1) s) +
              fderiv ℝ F_ext (jetJ 0 s) (jetJ (r'' + 2) s)) s := by
          have hfd_t : HasDerivAt (fun t ↦ fderiv ℝ F_ext (jetJ 0 t))
              (fderiv ℝ (fderiv ℝ F_ext) (jetJ 0 s) (jetJ 1 s)) s :=
            ((hF_ext.fderiv_right (m := ∞) (by simp)).differentiable
              (by simp) _).hasFDerivAt.comp_hasDerivAt s (hs_d 0 (Nat.zero_le K))
          exact hfd_t.clm_apply (hs_d (r'' + 1) (by omega))
        have hderiv2 : HasDerivAt
            (fun t ↦ ΦStep F_ext (r'' + 1) (fun i : Fin (r'' + 1) ↦ jetJ i.val t))
            (fderiv ℝ (ΦStep F_ext (r'' + 1)) (fun i : Fin (r'' + 1) ↦ jetJ i.val s)
              (fun i : Fin (r'' + 1) ↦ jetJ (i.val + 1) s)) s :=
          ((contDiff_ΦStep hF_ext (r'' + 1)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
            s (hasDerivAt_pi.2 fun i ↦ hs_d i.val (by omega))
        have hsum_d := (hderiv1.add hderiv2).deriv
        change deriv (fun t ↦ fderiv ℝ F_ext (jetJ 0 t) (jetJ (r'' + 1) t) +
            ΦStep F_ext (r'' + 1) (fun i : Fin (r'' + 1) ↦ jetJ i.val t)) s = _ at hsum_d
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hs_nhds, hsum_d,
          ΦStep_add_two F_ext r'']
        change _ = fderiv ℝ F_ext (jetJ 0 s) (jetJ (r'' + 2) s) +
          (fderiv ℝ (fderiv ℝ F_ext) (jetJ 0 s) (jetJ 1 s) (jetJ (r'' + 1) s) +
            fderiv ℝ (ΦStep F_ext (r'' + 1)) (fun i : Fin (r'' + 1) ↦ jetJ i.val s)
              (fun i : Fin (r'' + 1) ↦ jetJ (i.val + 1) s))
        ring
  have hres := (nlCompatPoly_residual_deriv_zero hΩ hF (fun y hy ↦ hu₀ y hy)
    (K := K) (by omega) hx (hmem x hx)).2.2 m (by omega)
  have hev_F : (fun t ↦ F_ext (jetJ 0 t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ nlOp F P_K x t := by
    have hmem0 : jetJ 0 0 = (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) := hjet_eq_qw 0 (by omega)
    rw [← hmem0] at hF_eq
    exact ((hjet_deriv.self_of_nhds 0 (Nat.zero_le K)).continuousAt.eventually hF_eq).mono
      fun t ht ↦ by simpa [jetJ, nlOp_apply] using ht
  have hev_eq_d : iteratedDeriv m (fun t ↦ F_ext (jetJ 0 t)) 0 =
      iteratedDeriv m (nlOp F P_K x) 0 := by
    simpa only [iteratedDeriv_eq_iteratedFDeriv] using
      congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ))) (hev_F.iteratedFDeriv ℝ m).eq_of_nhds
  have hnl_cd_t : ContDiffAt ℝ ∞ (nlOp F P_K x) 0 :=
    (contDiffAt_nlOp_top hΩ hF hPK (by
      change parJet2 P_K (x, 0) ∈ Ω_jet
      rw [parJet2_nlCompatPoly_at_zero]; exact hmem x hx)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have hsub_id : iteratedDeriv m (fun t ↦ deriv (P_K x) t - nlOp F P_K x t) 0 =
      iteratedDeriv m (deriv (P_K x)) 0 - iteratedDeriv m (nlOp F P_K x) 0 :=
    iteratedDeriv_sub ((contDiff_nlCompatPoly_slice F u₀ K x).of_le (by simp) :
      ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) _).deriv'.contDiffAt (hnl_cd_t.of_le (by simp))
  have hm_deriv : iteratedDeriv (m + 1) (P_K x) 0 = iteratedDeriv m (nlOp F P_K x) 0 := by
    rw [iteratedDeriv_succ']; linarith [hres, hsub_id]
  rw [← iteratedDeriv_nlCompatPoly_eq_uCoeff F u₀ (le_refl K) x, hm_deriv, ← hev_eq_d,
    (hrec m hm (by omega)).self_of_nhds,
    hjet_eq_qw 0 (by omega), hjet_eq_qw m (by omega),
    (funext fun i ↦ hjet_eq_qw i.val (by omega) :
      (fun i : Fin m ↦ jetJ i.val 0) = fun i : Fin m ↦ q_w i.val)]

end CompatRecursion

end TauCeti.PDE
end
