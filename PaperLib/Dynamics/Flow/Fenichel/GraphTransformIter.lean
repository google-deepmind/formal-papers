module

public import PaperLib.Dynamics.Flow.Fenichel.GraphTransform

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Fenichel Graph Transform: Derivative Bounds and Picard Fixed Point

This module establishes the uniform partial-derivative bounds for `basePush D` and
`unstableRem D` on the tubular domain `tubeClosed T U_M ρ`, verifies that `graphOp D` preserves
smoothness (`ContDiffExtOn K U r`), $C^0$ fiber radius, and $C^1$ slope bounds while contracting
in the uniform norm, and constructs the continuous fixed point `u_star` as the uniform limit of
smooth Picard iterates.

## Main declarations

* `PaperLib.Dynamics.fderiv_basePush_unstableRem_bounds`: uniform bounds on the partial Fréchet
  derivatives of `basePush D` and `unstableRem D`.
* `PaperLib.Dynamics.graphOp_step`: one step of `graphOp D` preserves `ContDiffExtOn K U r`,
  the $C^0$ fiber bound, the $C^1$ slope bound, unstable-projection invariance, and `projCS`
  invariance.
* `PaperLib.Dynamics.graphOp_contraction`: uniform contraction of `graphOp D` in $C^0$ norm.
* `PaperLib.Dynamics.exists_graphOp_fixedPoint`: construction of the continuous fixed point `u_star`
  and its smooth Picard iterates `u_seq`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98, §IV–V, Theorem 9.1.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, 2015, Chapter 3, Theorem 3.1.4.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap

private lemma mapsTo_closure_of_continuousOn {X : Type*} [TopologicalSpace X]
    {U : Set X} {ψ : X → X} (hψU : MapsTo ψ U U) (hψc : ContinuousOn ψ (closure U)) :
    MapsTo ψ (closure U) (closure U) := by
  intro y hy
  have hmem : ψ y ∈ closure (ψ '' U) := by
    rw [mem_closure_iff_nhds]
    intro s hs
    have hpre : ψ ⁻¹' s ∈ 𝓝[closure U] y := hψc y hy hs
    rw [mem_nhdsWithin] at hpre
    obtain ⟨t, ht_open, hyt, ht_sub⟩ := hpre
    obtain ⟨z, hzt, hzU⟩ := _root_.mem_closure_iff.mp hy t ht_open hyt
    exact ⟨ψ z, ht_sub ⟨hzt, subset_closure hzU⟩, z, hzU, rfl⟩
  exact closure_mono hψU.image_subset hmem

private lemma norm_le_on_closure {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {U : Set E} {f' : E → F} {C : ℝ} (hc : ContinuousOn f' (closure U))
    (hU : ∀ y ∈ U, ‖f' y‖ ≤ C) : ∀ y ∈ closure U, ‖f' y‖ ≤ C := by
  intro y hy
  have hcont_sub : Continuous (fun z : closure U ↦ ‖f' z.val‖) :=
    continuous_norm.comp (continuousOn_iff_continuous_domRestrict.mp hc)
  have hdense : Dense {z : closure U | z.val ∈ U} := by
    intro z
    rw [_root_.mem_closure_iff]
    intro o ho hzo
    rw [isOpen_induced_iff] at ho
    obtain ⟨V, hV, rfl⟩ := ho
    obtain ⟨w, hwV, hwU⟩ := _root_.mem_closure_iff.mp z.property V hV hzo
    exact ⟨⟨w, subset_closure hwU⟩, hwV, hwU⟩
  have hclosed_sub : IsClosed {z : closure U | ‖f' z.val‖ ≤ C} :=
    isClosed_le hcont_sub continuous_const
  have hsub : {z : closure U | z.val ∈ U} ⊆ {z : closure U | ‖f' z.val‖ ≤ C} :=
    fun z hz ↦ hU z.val hz
  have hcl_sub := closure_minimal hsub hclosed_sub
  rw [hdense.closure_eq] at hcl_sub
  exact hcl_sub (mem_univ ⟨y, hy⟩)

section GraphTransformDerivBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! #### Partial derivative bounds for `basePush D` and `unstableRem D` -/

theorem fderiv_basePush_unstableRem_bounds {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {y w : E} (hy : y ∈ tubeClosed T U_M ρ) (hw : ‖w‖ ≤ fiberRadius M ρ T_step) :
    let C_base := 16 * (M + 2) ^ 2 * (S.Kh + 2)
    let C_err := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
    ‖(fderiv ℝ (basePush D) (y, w)).comp (inl ℝ E E)‖ ≤ C_base / 8 ∧
    ‖(fderiv ℝ (basePush D) (y, w)).comp (inr ℝ E E)‖ ≤ C_err * δ_flow / 16 ∧
    ‖(fderiv ℝ (unstableRem D) (y, w)).comp (inl ℝ E E)‖ ≤ C_err * δ_flow / 8 ∧
    ‖(fderiv ℝ (unstableRem D) (y, w)).comp (inr ℝ E E)‖ ≤ C_err * δ_flow / 16 := by
  intro C_base C_err
  have hder := P.derived
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hxK : T.π y ∈ K₀ := D.hM₀_clUM ⟨(T.mapsTo_M₀ y hy.1).1, hy.2.1⟩
  have hxW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hy.1).2
  have hPc_bd : ‖S.Pc (T.π y)‖ ≤ M := (D.hK₀_bounds _ hxK).1
  have hPs_bd : ‖S.Ps (T.π y)‖ ≤ M := (D.hK₀_bounds _ hxK).2.1
  have hPu_bd : ‖S.Pu (T.π y)‖ ≤ M := (D.hK₀_bounds _ hxK).2.2.1
  have hA_bd : ‖S.A₀ (T.π y)‖ ≤ M := (D.hK₀_bounds _ hxK).2.2.2
  have hfr := mul_fiberRadius_le D.hM D.hρ D.hT_step
  have hw_le_2ρ : ‖w‖ ≤ 2 * ρ := by
    have h1 : fiberRadius M ρ T_step ≤ ρ := by
      have hM0 : 1 ≤ M := D.hM
      have h2 := hfr.1
      have hpos : 0 ≤ fiberRadius M ρ T_step := (fiberRadius_pos D.hM D.hρ).le
      nlinarith only [hM0, h2, hpos, D.hρ]
    linarith only [hw, h1, D.hρ]
  have hPuw_le : ‖S.Pu (T.π y) w‖ ≤ ρ := by
    have h1 : ‖S.Pu (T.π y) w‖ ≤ M * fiberRadius M ρ T_step :=
      (le_opNorm _ _).trans (mul_le_mul hPu_bd hw (norm_nonneg _) (by linarith [D.hM]))
    linarith only [h1, hfr.1, D.hρ]
  let z : E := projCS T y + S.Pu (T.π y) w
  have hz_ret := liftPt_retract D hy hPuw_le
  have hz_cl : z ∈ tubeClosed T U_M ρ := hz_ret.2.2.2.2
  let gz : E := liftFlow D (y, w)
  have hgz_cl : gz ∈ tubeClosed T U_M ρ := (liftFlow_mem_tube_and_unstableRem_le D P hy hw).1
  have ht_mem : T_step ∈ Icc (-T_step) T_step := ⟨by linarith [D.hT_step], le_rfl⟩
  have hE_ge : 1 ≤ Real.exp (T_step * M) :=
    Real.one_le_exp (by have := D.hM; have := D.hT_step; positivity)
  have hE2_ge : 1 ≤ Real.exp (2 * T_step * M) :=
    Real.one_le_exp (by have := D.hM; have := D.hT_step; positivity)
  have hE_le_E2 : Real.exp (T_step * M) ≤ Real.exp (2 * T_step * M) :=
    Real.exp_le_exp.mpr (by have := D.hM; have := D.hT_step; nlinarith)
  -- Derivatives of `liftPt`, `liftFlow`, `basePush`, `unstableRem`
  have hproj_d : DifferentiableAt ℝ (projCS T) y :=
    (((projCS_contDiffOn T).of_le hr1).contDiffAt (T.isOpen_V.mem_nhds hy.1)).differentiableAt
      one_ne_zero
  have hPu_cd : ContDiffOn ℝ 1 (fun u ↦ S.Pu (T.π u)) T.V :=
    ((S.contDiff_Pu.of_le hr_top).comp T.contDiff_π
      fun u hu ↦ T.V_subset_W (T.mapsTo_M₀ u hu).2).of_le hr1
  have hPu_d : DifferentiableAt ℝ (fun u ↦ S.Pu (T.π u)) y :=
    (hPu_cd.contDiffAt (T.isOpen_V.mem_nhds hy.1)).differentiableAt one_ne_zero
  let D1_pt : E →L[ℝ] E :=
    fderiv ℝ (projCS T) y + (fderiv ℝ (fun u ↦ S.Pu (T.π u)) y).flip w
  have hpt_fd : HasFDerivAt (fun p : E × E ↦ projCS T p.1 + S.Pu (T.π p.1) p.2)
      (D1_pt.comp (fst ℝ E E) + (S.Pu (T.π y)).comp (snd ℝ E E)) (y, w) := by
    have h1 := hproj_d.hasFDerivAt.comp (y, w) (hasFDerivAt_fst (𝕜 := ℝ))
    have h2 := (hPu_d.hasFDerivAt.comp (y, w) (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply
      (hasFDerivAt_snd (𝕜 := ℝ))
    have heq : (fderiv ℝ (projCS T) y).comp (fst ℝ E E) +
        ((S.Pu (T.π y)).comp (snd ℝ E E) +
          ((fderiv ℝ (fun u ↦ S.Pu (T.π u)) y).comp (fst ℝ E E)).flip w) =
        D1_pt.comp (fst ℝ E E) + (S.Pu (T.π y)).comp (snd ℝ E E) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp only [D1_pt, add_apply, comp_apply, flip_apply]
      abel
    rw [← heq]
    exact h1.add h2
  have hfl_d : DifferentiableAt ℝ (D.flow T_step) z :=
    (((D.contDiff_flow T_step).of_le hr1).differentiable one_ne_zero) z
  have hlf_eq_fn : liftFlow D = fun p : E × E ↦ D.flow T_step (projCS T p.1 + S.Pu (T.π p.1) p.2) :=
    funext fun p ↦ liftFlow_eq D p
  have hlf_fd : HasFDerivAt (liftFlow D)
      ((fderiv ℝ (D.flow T_step) z).comp
        (D1_pt.comp (fst ℝ E E) + (S.Pu (T.π y)).comp (snd ℝ E E))) (y, w) := by
    rw [hlf_eq_fn]
    exact hfl_d.hasFDerivAt.comp (y, w) hpt_fd
  have hproj_gz_d : DifferentiableAt ℝ (projCS T) gz :=
    (((projCS_contDiffOn T).of_le hr1).contDiffAt (T.isOpen_V.mem_nhds hgz_cl.1)).differentiableAt
      one_ne_zero
  have hcoordU_gz_d : DifferentiableAt ℝ (coordU T) gz :=
    (((coordU_contDiffOn T).of_le hr1).contDiffAt (T.isOpen_V.mem_nhds hgz_cl.1)).differentiableAt
      one_ne_zero
  have hbp_fd : HasFDerivAt (basePush D)
      ((fderiv ℝ (projCS T) gz).comp
        ((fderiv ℝ (D.flow T_step) z).comp
          (D1_pt.comp (fst ℝ E E) + (S.Pu (T.π y)).comp (snd ℝ E E)))) (y, w) := by
    rw [show basePush D = fun p : E × E ↦ projCS T (liftFlow D p) from
      funext fun p ↦ basePush_eq D p]
    exact hproj_gz_d.hasFDerivAt.comp (y, w) hlf_fd
  let expPu : E → (E →L[ℝ] E) :=
    fun u ↦ NormedSpace.exp (T_step • S.A₀ (T.π u)) ∘L S.Pu (T.π u)
  have hexpPu_cd : ContDiffOn ℝ 1 expPu T.V := by
    have hA : ContDiffOn ℝ 1 (fun u ↦ T_step • S.A₀ (T.π u)) T.V :=
      (((S.contDiff_A₀.of_le hr_top).comp T.contDiff_π
        fun u hu ↦ T.V_subset_W (T.mapsTo_M₀ u hu).2).const_smul T_step).of_le hr1
    have hexp : ContDiff ℝ 1 (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
      AnalyticOnNhd.contDiff (𝕜 := ℝ) (f := (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)))
        fun x _ ↦ NormedSpace.exp_analytic x
    exact (hexp.comp_contDiffOn hA).clm_comp hPu_cd
  have hexpPu_d : DifferentiableAt ℝ expPu y :=
    (hexpPu_cd.contDiffAt (T.isOpen_V.mem_nhds hy.1)).differentiableAt one_ne_zero
  have hrem_fd : HasFDerivAt (unstableRem D)
      ((fderiv ℝ (coordU T) gz).comp
        ((fderiv ℝ (D.flow T_step) z).comp
          (D1_pt.comp (fst ℝ E E) + (S.Pu (T.π y)).comp (snd ℝ E E))) -
        (((fderiv ℝ expPu y).flip w).comp (fst ℝ E E) + (expPu y).comp (snd ℝ E E))) (y, w) := by
    rw [show unstableRem D = fun p : E × E ↦
        coordU T (liftFlow D p) - expPu p.1 p.2 from
      funext fun p ↦ unstableRem_eq D p]
    have h1 := hcoordU_gz_d.hasFDerivAt.comp (y, w) hlf_fd
    have h2 := (hexpPu_d.hasFDerivAt.comp (y, w)
      (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply (hasFDerivAt_snd (𝕜 := ℝ))
    have heq : (fderiv ℝ (coordU T) gz).comp
          ((fderiv ℝ (D.flow T_step) z).comp
            (D1_pt.comp (fst ℝ E E) + (S.Pu (T.π y)).comp (snd ℝ E E))) -
        ((expPu y).comp (snd ℝ E E) + ((fderiv ℝ expPu y).comp (fst ℝ E E)).flip w) =
        (fderiv ℝ (coordU T) gz).comp
          ((fderiv ℝ (D.flow T_step) z).comp
            (D1_pt.comp (fst ℝ E E) + (S.Pu (T.π y)).comp (snd ℝ E E))) -
        (((fderiv ℝ expPu y).flip w).comp (fst ℝ E E) + (expPu y).comp (snd ℝ E E)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp only [sub_apply, add_apply, comp_apply, flip_apply]
      abel
    rw [← heq]
    exact h1.sub h2
  -- Explicit partial derivative formulas
  let D1_lf : E →L[ℝ] E := (fderiv ℝ (D.flow T_step) z).comp D1_pt
  let D2_lf : E →L[ℝ] E := (fderiv ℝ (D.flow T_step) z).comp (S.Pu (T.π y))
  have hD1_bp : (fderiv ℝ (basePush D) (y, w)).comp (inl ℝ E E) =
      (fderiv ℝ (projCS T) gz).comp D1_lf := by
    rw [hbp_fd.fderiv]; ext v; simp [D1_lf]
  have hD2_bp : (fderiv ℝ (basePush D) (y, w)).comp (inr ℝ E E) =
      (fderiv ℝ (projCS T) gz).comp D2_lf := by
    rw [hbp_fd.fderiv]; ext v; simp [D2_lf]
  have hD1_rem : (fderiv ℝ (unstableRem D) (y, w)).comp (inl ℝ E E) =
      (fderiv ℝ (coordU T) gz).comp D1_lf - (fderiv ℝ expPu y).flip w := by
    rw [hrem_fd.fderiv]; ext v; simp [D1_lf]
  have hD2_rem : (fderiv ℝ (unstableRem D) (y, w)).comp (inr ℝ E E) =
      (fderiv ℝ (coordU T) gz).comp D2_lf - expPu y := by
    rw [hrem_fd.fderiv]; ext v; simp [D2_lf]
  -- Bounds on `D1_pt`, `fderiv (D.flow T_step) z`, `D1_lf`, `D2_lf`
  have hD1_pt_err : ‖D1_pt - (S.Pc (T.π y) + S.Ps (T.π y))‖ ≤ (M + 3) * δ_flow := by
    have h1 := fderiv_projCS_sub_le D hy
    have h2 : ‖(fderiv ℝ (fun u ↦ S.Pu (T.π u)) y).flip w‖ ≤ δ_flow := by
      have hfl : ‖(fderiv ℝ (fun u ↦ S.Pu (T.π u)) y).flip w‖ ≤
          ‖fderiv ℝ (fun u ↦ S.Pu (T.π u)) y‖ * ‖w‖ := by
        simpa [opNorm_flip] using ((fderiv ℝ (fun u ↦ S.Pu (T.π u)) y).flip).le_opNorm w
      have hP := D.hP_deriv_bd y hy
      have hPu_le : ‖fderiv ℝ (fun u ↦ S.Pu (T.π u)) y‖ * (2 * ρ) ≤ δ_flow := by
        have hnn1 : 0 ≤ ‖fderiv ℝ (fun u ↦ S.Pc (T.π u)) y‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖fderiv ℝ (fun u ↦ S.Ps (T.π u)) y‖ := norm_nonneg _
        nlinarith only [hP, hnn1, hnn2, D.hρ]
      exact hfl.trans ((mul_le_mul_of_nonneg_left hw_le_2ρ (norm_nonneg _)).trans hPu_le)
    have hsp : D1_pt - (S.Pc (T.π y) + S.Ps (T.π y)) =
        (fderiv ℝ (projCS T) y - (S.Pc (T.π y) + S.Ps (T.π y))) +
          (fderiv ℝ (fun u ↦ S.Pu (T.π u)) y).flip w := by
      dsimp only [D1_pt]; abel
    rw [hsp]
    linarith only [norm_add_le (fderiv ℝ (projCS T) y - (S.Pc (T.π y) + S.Ps (T.π y)))
      ((fderiv ℝ (fun u ↦ S.Pu (T.π u)) y).flip w), h1, h2]
  have hD1_pt_norm : ‖D1_pt‖ ≤ 2 * M + 1 := by
    have h1 : ‖S.Pc (T.π y) + S.Ps (T.π y)‖ ≤ 2 * M := by
      linarith only [norm_add_le (S.Pc (T.π y)) (S.Ps (T.π y)), hPc_bd, hPs_bd]
    have htri := norm_sub_norm_le D1_pt (S.Pc (T.π y) + S.Ps (T.π y))
    linarith only [htri, h1, hD1_pt_err, hder.2.2.2.2.2.2.2.2.1]
  let L_mod : E →L[ℝ] E := linModelFlowDeriv S T_step (T.π y)
  have hfl_err : ‖fderiv ℝ (D.flow T_step) z - L_mod‖ ≤ δ_flow := by
    have h := D.hflow_deriv_close z hz_cl T_step ht_mem
    rw [hz_ret.2.1] at h
    have hfun : D.flow T_step = TauCeti.flowOfLipschitz D.modVF D.hLip T_step :=
      funext (CutoffFlowSpec.flow_eq D T_step)
    rw [hfun]
    exact h
  have hexp_norm : ‖NormedSpace.exp (T_step • S.A₀ (T.π y))‖ ≤ Real.exp (T_step * M) := by
    refine (norm_exp_clm_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos D.hT_step]
    exact mul_le_mul_of_nonneg_left hA_bd D.hT_step.le
  have hL_norm : ‖L_mod‖ ≤ 3 * M * Real.exp (T_step * M) := by
    rw [show L_mod = S.Pc (T.π y) +
        NormedSpace.exp (T_step • S.A₀ (T.π y)) ∘L (S.Ps (T.π y) + S.Pu (T.π y)) from
      linModelFlowDeriv_eq S T_step (T.π y)]
    have h1 : ‖NormedSpace.exp (T_step • S.A₀ (T.π y)) ∘L (S.Ps (T.π y) + S.Pu (T.π y))‖ ≤
        Real.exp (T_step * M) * (2 * M) := by
      refine (opNorm_comp_le _ _).trans
        (mul_le_mul hexp_norm ?_ (norm_nonneg _) (Real.exp_nonneg _))
      linarith only [norm_add_le (S.Ps (T.π y)) (S.Pu (T.π y)), hPs_bd, hPu_bd]
    have htri := norm_add_le (S.Pc (T.π y))
      (NormedSpace.exp (T_step • S.A₀ (T.π y)) ∘L (S.Ps (T.π y) + S.Pu (T.π y)))
    nlinarith only [htri, hPc_bd, h1, hE_ge, D.hM]
  -- Algebraic identities for `L_mod`
  let L_cs : E →L[ℝ] E := S.Pc (T.π y) + NormedSpace.exp (T_step • S.A₀ (T.π y)) ∘L S.Ps (T.π y)
  have hL_comp_cs : L_mod ∘L (S.Pc (T.π y) + S.Ps (T.π y)) = L_cs := by
    ext v
    have h1 := congrFun (congrArg DFunLike.coe (S.idem_Pc (T.π y) hxW)) v
    have h2 := congrFun (congrArg DFunLike.coe (S.mul_Pc_Ps (T.π y) hxW)) v
    have h3 := congrFun (congrArg DFunLike.coe (S.mul_Ps_Pc (T.π y) hxW)) v
    have h4 := congrFun (congrArg DFunLike.coe (S.idem_Ps (T.π y) hxW)) v
    have h5 := congrFun (congrArg DFunLike.coe (S.mul_Pu_Pc (T.π y) hxW)) v
    have h6 := congrFun (congrArg DFunLike.coe (S.mul_Pu_Ps (T.π y) hxW)) v
    simp only [L_mod, L_cs, linModelFlowDeriv_eq, comp_apply, add_apply, map_add]
    simp only [mul_def, comp_apply] at h1 h2 h3 h4 h5 h6
    simp [h1, h2, h3, h4, h5, h6]
  have hL_comp_u : L_mod ∘L S.Pu (T.π y) = expPu y := by
    ext v
    have h1 := congrFun (congrArg DFunLike.coe (S.mul_Pc_Pu (T.π y) hxW)) v
    have h2 := congrFun (congrArg DFunLike.coe (S.mul_Ps_Pu (T.π y) hxW)) v
    have h3 := congrFun (congrArg DFunLike.coe (S.idem_Pu (T.π y) hxW)) v
    simp only [L_mod, expPu, linModelFlowDeriv_eq, comp_apply, add_apply]
    simp only [mul_def, comp_apply] at h1 h2 h3
    simp [h1, h2, h3]
  have hL_cs_norm : ‖L_cs‖ ≤ M + 1 := by
    have hdec : ‖NormedSpace.exp (T_step • S.A₀ (T.π y)) ∘L S.Ps (T.π y)‖ ≤ 1 := by
      refine opNorm_le_bound _ zero_le_one fun v ↦ ?_
      have hs := S.decay_s (T.π y) hxW T_step D.hT_step.le (S.Ps (T.π y) v)
      have hid := congrFun (congrArg DFunLike.coe (S.idem_Ps (T.π y) hxW)) v
      simp only [mul_def, comp_apply] at hid
      rw [hid] at hs
      have hlamM : S.Kh * Real.exp (-S.α * T_step) * M ≤ 1 := by
        have hnn : 0 ≤ S.Kh * Real.exp (-S.α * T_step) := by have := S.Kh_pos; positivity
        have hMC : M ≤ C_base := by
          have := hder.2.2.1; have := D.hM; have := S.Kh_pos
          dsimp only [C_base]; nlinarith
        have := hder.2.2.2.2.1
        nlinarith only [this, hMC, hnn]
      calc ‖(NormedSpace.exp (T_step • S.A₀ (T.π y)) ∘L S.Ps (T.π y)) v‖
          ≤ S.Kh * Real.exp (-S.α * T_step) * ‖S.Ps (T.π y) v‖ := hs
        _ ≤ S.Kh * Real.exp (-S.α * T_step) * (M * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hPs_bd (norm_nonneg _)))
              (by have := S.Kh_pos; positivity)
        _ = (S.Kh * Real.exp (-S.α * T_step) * M) * ‖v‖ := by ring
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hlamM (norm_nonneg _)
    have htri := norm_add_le (S.Pc (T.π y))
      (NormedSpace.exp (T_step • S.A₀ (T.π y)) ∘L S.Ps (T.π y))
    linarith only [htri, hPc_bd, hdec]
  have hexpPu_norm : ‖expPu y‖ ≤ Real.exp (T_step * M) * M :=
    (opNorm_comp_le _ _).trans (mul_le_mul hexp_norm hPu_bd (norm_nonneg _) (Real.exp_nonneg _))
  -- Bounds on `D1_lf - L_cs` and `D2_lf - expPu y`
  have hD1_lf_err : ‖D1_lf - L_cs‖ ≤ 4 * (M + 2) ^ 2 * Real.exp (T_step * M) * δ_flow := by
    have hsp : D1_lf - L_cs =
        (fderiv ℝ (D.flow T_step) z - L_mod) ∘L D1_pt +
        L_mod ∘L (D1_pt - (S.Pc (T.π y) + S.Ps (T.π y))) := by
      rw [← hL_comp_cs]; dsimp only [D1_lf]
      ext v; simp only [sub_apply, add_apply, comp_apply, map_sub]; abel
    rw [hsp]
    have h1 : ‖(fderiv ℝ (D.flow T_step) z - L_mod) ∘L D1_pt‖ ≤ δ_flow * (2 * M + 1) :=
      (opNorm_comp_le _ _).trans (mul_le_mul hfl_err hD1_pt_norm (norm_nonneg _) D.hδ_flow.le)
    have h2 : ‖L_mod ∘L (D1_pt - (S.Pc (T.π y) + S.Ps (T.π y)))‖ ≤
        3 * M * Real.exp (T_step * M) * ((M + 3) * δ_flow) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul hL_norm hD1_pt_err (norm_nonneg _) (by have := D.hM; positivity))
    have htri := norm_add_le ((fderiv ℝ (D.flow T_step) z - L_mod) ∘L D1_pt)
      (L_mod ∘L (D1_pt - (S.Pc (T.π y) + S.Ps (T.π y))))
    have hpoly : 2 * M + 1 + 3 * M * (M + 3) ≤ 4 * (M + 2) ^ 2 := by nlinarith only [D.hM]
    have h1' : δ_flow * (2 * M + 1) ≤ (2 * M + 1) * Real.exp (T_step * M) * δ_flow := by
      have hnn : 0 ≤ (2 * M + 1) * δ_flow := by have := D.hM; have := D.hδ_flow; positivity
      nlinarith only [hE_ge, hnn]
    have hEδ : 0 ≤ Real.exp (T_step * M) * δ_flow := by have := D.hδ_flow; positivity
    nlinarith only [htri, h1, h1', h2, hpoly, hEδ]
  have hD2_lf_err : ‖D2_lf - expPu y‖ ≤ M * δ_flow := by
    have hsp : D2_lf - expPu y = (fderiv ℝ (D.flow T_step) z - L_mod) ∘L S.Pu (T.π y) := by
      rw [← hL_comp_u]; dsimp only [D2_lf]
      ext v; simp
    rw [hsp]
    have h1 := (opNorm_comp_le _ _).trans (mul_le_mul hfl_err hPu_bd (norm_nonneg _) D.hδ_flow.le)
    linarith only [h1]
  -- Bounds on `fderiv (projCS T) gz` and `fderiv (coordU T) gz` relative to base point `T.π y`
  have hgz_proj := D.hflow_proj_close z hz_cl T_step ht_mem
  have hgz_fl : TauCeti.flowOfLipschitz D.modVF D.hLip T_step z = gz :=
    (CutoffFlowSpec.flow_eq D T_step z).symm.trans (liftFlow_eq D (y, w)).symm
  rw [hz_ret.2.1, hgz_fl] at hgz_proj
  have hPcPs_diff : ‖(S.Pc (T.π gz) + S.Ps (T.π gz)) - (S.Pc (T.π y) + S.Ps (T.π y))‖ ≤ δ_flow := by
    have hsp : (S.Pc (T.π gz) + S.Ps (T.π gz)) - (S.Pc (T.π y) + S.Ps (T.π y)) =
        (S.Pc (T.π gz) - S.Pc (T.π y)) + (S.Ps (T.π gz) - S.Ps (T.π y)) := by abel
    rw [hsp]
    have htri := norm_add_le (S.Pc (T.π gz) - S.Pc (T.π y)) (S.Ps (T.π gz) - S.Ps (T.π y))
    have hnn : 0 ≤ ‖S.Pu (T.π gz) - S.Pu (T.π y)‖ := norm_nonneg _
    linarith only [htri, hgz_proj, hnn]
  have hPu_diff : ‖S.Pu (T.π gz) - S.Pu (T.π y)‖ ≤ δ_flow := by
    have h1 : 0 ≤ ‖S.Pc (T.π gz) - S.Pc (T.π y)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖S.Ps (T.π gz) - S.Ps (T.π y)‖ := norm_nonneg _
    linarith only [hgz_proj, h1, h2]
  have hproj_gz_err : ‖fderiv ℝ (projCS T) gz - (S.Pc (T.π y) + S.Ps (T.π y))‖ ≤
      (M + 3) * δ_flow := by
    have h1 := fderiv_projCS_sub_le D hgz_cl
    have hsp : fderiv ℝ (projCS T) gz - (S.Pc (T.π y) + S.Ps (T.π y)) =
        (fderiv ℝ (projCS T) gz - (S.Pc (T.π gz) + S.Ps (T.π gz))) +
          ((S.Pc (T.π gz) + S.Ps (T.π gz)) - (S.Pc (T.π y) + S.Ps (T.π y))) := by abel
    rw [hsp]
    linarith only [norm_add_le (fderiv ℝ (projCS T) gz - (S.Pc (T.π gz) + S.Ps (T.π gz)))
      ((S.Pc (T.π gz) + S.Ps (T.π gz)) - (S.Pc (T.π y) + S.Ps (T.π y))), h1, hPcPs_diff]
  have hproj_gz_norm : ‖fderiv ℝ (projCS T) gz‖ ≤ 2 * M + 1 := by
    have h1 : ‖S.Pc (T.π y) + S.Ps (T.π y)‖ ≤ 2 * M := by
      linarith only [norm_add_le (S.Pc (T.π y)) (S.Ps (T.π y)), hPc_bd, hPs_bd]
    have htri := norm_sub_norm_le (fderiv ℝ (projCS T) gz) (S.Pc (T.π y) + S.Ps (T.π y))
    linarith only [htri, h1, hproj_gz_err, hder.2.2.2.2.2.2.2.2.1]
  have hcoordU_gz_err : ‖fderiv ℝ (coordU T) gz - S.Pu (T.π y)‖ ≤ (M + 2) * δ_flow := by
    have h1 := fderiv_coordU_sub_le D hgz_cl
    have hsp : fderiv ℝ (coordU T) gz - S.Pu (T.π y) =
        (fderiv ℝ (coordU T) gz - S.Pu (T.π gz)) + (S.Pu (T.π gz) - S.Pu (T.π y)) := by abel
    rw [hsp]
    linarith only [norm_add_le (fderiv ℝ (coordU T) gz - S.Pu (T.π gz))
      (S.Pu (T.π gz) - S.Pu (T.π y)), h1, hPu_diff]
  have hcoordU_gz_norm : ‖fderiv ℝ (coordU T) gz‖ ≤ M + 1 := by
    have htri := norm_sub_norm_le (fderiv ℝ (coordU T) gz) (S.Pu (T.π y))
    linarith only [htri, hPu_bd, hcoordU_gz_err, hder.2.2.2.2.2.2.2.2.1, D.hδ_flow]
  -- Orthogonality cancellations for the cross-block derivatives
  have hcs_expPu : (S.Pc (T.π y) + S.Ps (T.π y)) ∘L expPu y = 0 := by
    have hcomm_Pc : Commute (S.A₀ (T.π y)) (S.Pc (T.π y)) := by
      have hPc_eq : S.Pc (T.π y) = 1 - S.Ps (T.π y) - S.Pu (T.π y) := by
        have h := S.sum_projs (T.π y) hxW
        rw [← h]; abel
      rw [hPc_eq]
      exact ((Commute.one_right _).sub_right (S.comm_A₀_Ps (T.π y) hxW)).sub_right
        (S.comm_A₀_Pu (T.π y) hxW)
    have hc1 : Commute (S.Pc (T.π y)) (NormedSpace.exp (T_step • S.A₀ (T.π y))) :=
      (hcomm_Pc.symm.smul_right T_step).exp_right
    have hc2 : Commute (S.Ps (T.π y)) (NormedSpace.exp (T_step • S.A₀ (T.π y))) :=
      ((S.comm_A₀_Ps (T.π y) hxW).symm.smul_right T_step).exp_right
    ext v
    have h1 : S.Pc (T.π y) (expPu y v) =
        (S.Pc (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) * S.Pu (T.π y)) v := rfl
    have h2 : S.Ps (T.π y) (expPu y v) =
        (S.Ps (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) * S.Pu (T.π y)) v := rfl
    simp only [comp_apply, add_apply, zero_apply]
    rw [h1, h2, hc1.eq, hc2.eq, mul_assoc, S.mul_Pc_Pu (T.π y) hxW, mul_assoc,
      S.mul_Ps_Pu (T.π y) hxW]
    simp
  have hu_Lcs : S.Pu (T.π y) ∘L L_cs = 0 := by
    have hc : Commute (S.Pu (T.π y)) (NormedSpace.exp (T_step • S.A₀ (T.π y))) :=
      ((S.comm_A₀_Pu (T.π y) hxW).symm.smul_right T_step).exp_right
    ext v
    have h1 := congrFun (congrArg DFunLike.coe (S.mul_Pu_Pc (T.π y) hxW)) v
    simp only [mul_def, comp_apply, zero_apply] at h1
    have h2 : S.Pu (T.π y) (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) v)) =
        (S.Pu (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) * S.Ps (T.π y)) v := rfl
    simp only [L_cs, comp_apply, add_apply, map_add, zero_apply]
    rw [h1, h2, hc.eq, mul_assoc, S.mul_Pu_Ps (T.π y) hxW]
    simp
  have hu_expPu : S.Pu (T.π y) ∘L expPu y = expPu y := by
    have hc : Commute (S.Pu (T.π y)) (NormedSpace.exp (T_step • S.A₀ (T.π y))) :=
      ((S.comm_A₀_Pu (T.π y) hxW).symm.smul_right T_step).exp_right
    ext v
    have h1 : S.Pu (T.π y) (expPu y v) =
        (S.Pu (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) * S.Pu (T.π y)) v := rfl
    simp only [comp_apply]
    rw [h1, hc.eq, mul_assoc, S.idem_Pu (T.π y) hxW]
    rfl
  -- Combine into the four final partial derivative bounds
  have hET_ge : Real.exp (T_step * M) ≤ (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := by
    nlinarith only [hE_le_E2, hE2_ge, D.hT_step]
  have hM2E_le : 4 * (M + 2) ^ 2 * Real.exp (T_step * M) ≤ C_err / 16 := by
    have h1 : 4 * (M + 2) ^ 2 ≤ 4 * (M + 2) ^ 3 := by nlinarith only [D.hM]
    have hnn : 0 ≤ (M + 2) ^ 3 := by have := D.hM; positivity
    have h2 : 4 * (M + 2) ^ 2 * Real.exp (T_step * M) ≤
        4 * (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) :=
      mul_le_mul h1 hET_ge (Real.exp_nonneg _) (by positivity)
    have h3 : C_err / 16 =
        4 * (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) := by
      dsimp only [C_err]; ring
    linarith only [h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `‖D₁ (basePush D)‖ ≤ C_base / 8`
    rw [hD1_bp]
    have hD1_lf_norm : ‖D1_lf‖ ≤ M + 2 := by
      have h1 : 4 * (M + 2) ^ 2 * Real.exp (T_step * M) * δ_flow ≤ 1 := by
        have h2 := mul_le_mul_of_nonneg_right hM2E_le D.hδ_flow.le
        have h3 := hder.2.2.2.2.2.2.1
        linarith only [h2, h3]
      have htri := norm_sub_norm_le D1_lf L_cs
      linarith only [htri, hL_cs_norm, hD1_lf_err, h1]
    have hcomp : ‖(fderiv ℝ (projCS T) gz).comp D1_lf‖ ≤ (2 * M + 1) * (M + 2) :=
      (opNorm_comp_le _ _).trans (mul_le_mul hproj_gz_norm hD1_lf_norm (norm_nonneg _)
        (by linarith [D.hM]))
    have hCb : (2 * M + 1) * (M + 2) ≤ C_base / 8 := by
      have h1 : (2 * M + 1) * (M + 2) ≤ 2 * (M + 2) ^ 2 := by nlinarith only [D.hM]
      have h2 : 2 * (M + 2) ^ 2 ≤ 2 * (M + 2) ^ 2 * (S.Kh + 2) := by
        have hnn : 0 ≤ (M + 2) ^ 2 := by positivity
        nlinarith only [S.Kh_pos, hnn]
      have h3 : C_base / 8 = 2 * (M + 2) ^ 2 * (S.Kh + 2) := by dsimp only [C_base]; ring
      linarith only [h1, h2, h3]
    exact hcomp.trans hCb
  · -- `‖D₂ (basePush D)‖ ≤ C_err * δ_flow / 16`
    rw [hD2_bp]
    have hsp : (fderiv ℝ (projCS T) gz).comp D2_lf =
        (fderiv ℝ (projCS T) gz - (S.Pc (T.π y) + S.Ps (T.π y))) ∘L expPu y +
        (fderiv ℝ (projCS T) gz) ∘L (D2_lf - expPu y) := by
      ext v
      have h0 := congrFun (congrArg DFunLike.coe hcs_expPu) v
      simp only [comp_apply, add_apply, zero_apply] at h0
      simp only [add_apply, comp_apply, sub_apply, map_sub]
      have h0' : S.Pc (T.π y) (expPu y v) + S.Ps (T.π y) (expPu y v) = 0 := h0
      rw [show (fderiv ℝ (projCS T) gz) (expPu y v) -
          (S.Pc (T.π y) (expPu y v) + S.Ps (T.π y) (expPu y v)) =
          (fderiv ℝ (projCS T) gz) (expPu y v) by rw [h0', sub_zero]]
      abel
    rw [hsp]
    have h1 : ‖(fderiv ℝ (projCS T) gz - (S.Pc (T.π y) + S.Ps (T.π y))) ∘L expPu y‖ ≤
        (M + 3) * δ_flow * (Real.exp (T_step * M) * M) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul hproj_gz_err hexpPu_norm (norm_nonneg _)
          (by have := D.hM; have := D.hδ_flow; positivity))
    have h2 : ‖(fderiv ℝ (projCS T) gz) ∘L (D2_lf - expPu y)‖ ≤ (2 * M + 1) * (M * δ_flow) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul hproj_gz_norm hD2_lf_err (norm_nonneg _) (by linarith [D.hM]))
    have htri := norm_add_le
      ((fderiv ℝ (projCS T) gz - (S.Pc (T.π y) + S.Ps (T.π y))) ∘L expPu y)
      ((fderiv ℝ (projCS T) gz) ∘L (D2_lf - expPu y))
    have hpoly : (M + 3) * M + (2 * M + 1) * M ≤ 4 * (M + 2) ^ 2 := by nlinarith only [D.hM]
    have h2' : (2 * M + 1) * (M * δ_flow) ≤
        (2 * M + 1) * M * Real.exp (T_step * M) * δ_flow := by
      have hnn : 0 ≤ (2 * M + 1) * M * δ_flow := by have := D.hM; have := D.hδ_flow; positivity
      nlinarith only [hE_ge, hnn]
    have hEδ : 0 ≤ Real.exp (T_step * M) * δ_flow := by have := D.hδ_flow; positivity
    have hsum : ‖(fderiv ℝ (projCS T) gz - (S.Pc (T.π y) + S.Ps (T.π y))) ∘L expPu y +
        (fderiv ℝ (projCS T) gz) ∘L (D2_lf - expPu y)‖ ≤
        4 * (M + 2) ^ 2 * Real.exp (T_step * M) * δ_flow := by
      nlinarith only [htri, h1, h2, h2', hpoly, hEδ]
    have hfin := mul_le_mul_of_nonneg_right hM2E_le D.hδ_flow.le
    linarith only [hsum, hfin]
  · -- `‖D₁ (unstableRem D)‖ ≤ C_err * δ_flow / 8`
    rw [hD1_rem]
    have hsp : (fderiv ℝ (coordU T) gz).comp D1_lf - (fderiv ℝ expPu y).flip w =
        (fderiv ℝ (coordU T) gz - S.Pu (T.π y)) ∘L L_cs +
        (fderiv ℝ (coordU T) gz) ∘L (D1_lf - L_cs) - (fderiv ℝ expPu y).flip w := by
      ext v
      have h0 := congrFun (congrArg DFunLike.coe hu_Lcs) v
      simp only [comp_apply, zero_apply] at h0
      simp only [sub_apply, add_apply, comp_apply, map_sub]
      rw [h0]; abel
    rw [hsp]
    have h1 : ‖(fderiv ℝ (coordU T) gz - S.Pu (T.π y)) ∘L L_cs‖ ≤
        (M + 2) * δ_flow * (M + 1) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul hcoordU_gz_err hL_cs_norm (norm_nonneg _)
          (by have := D.hM; have := D.hδ_flow; positivity))
    have h2 : ‖(fderiv ℝ (coordU T) gz) ∘L (D1_lf - L_cs)‖ ≤
        (M + 1) * (4 * (M + 2) ^ 2 * Real.exp (T_step * M) * δ_flow) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul hcoordU_gz_norm hD1_lf_err (norm_nonneg _) (by linarith [D.hM]))
    have h3 : ‖(fderiv ℝ expPu y).flip w‖ ≤
        Real.exp (2 * T_step * M) * (T_step * M + 1) * δ_flow := by
      have hfl : ‖(fderiv ℝ expPu y).flip w‖ ≤ ‖fderiv ℝ expPu y‖ * ‖w‖ := by
        simpa [opNorm_flip] using ((fderiv ℝ expPu y).flip).le_opNorm w
      have hbd := fderiv_exp_comp_Pu_mul_two_rho_le D (t := T_step)
        (by rw [abs_of_pos D.hT_step]) hy
      exact hfl.trans ((mul_le_mul_of_nonneg_left hw_le_2ρ (norm_nonneg _)).trans hbd)
    have htri1 := norm_sub_le ((fderiv ℝ (coordU T) gz - S.Pu (T.π y)) ∘L L_cs +
      (fderiv ℝ (coordU T) gz) ∘L (D1_lf - L_cs)) ((fderiv ℝ expPu y).flip w)
    have htri2 := norm_add_le ((fderiv ℝ (coordU T) gz - S.Pu (T.π y)) ∘L L_cs)
      ((fderiv ℝ (coordU T) gz) ∘L (D1_lf - L_cs))
    have hb1 : (M + 2) * (M + 1) ≤
        (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) := by
      have hsq : 1 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
      have ha : (M + 2) * (M + 1) ≤ (M + 2) ^ 3 := by nlinarith only [hsq, D.hM]
      have hb : 1 ≤ (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := by
        nlinarith only [hE2_ge, D.hT_step]
      have hnn : 0 ≤ (M + 2) ^ 3 := by have := D.hM; positivity
      nlinarith only [ha, hb, hnn]
    have hb2 : 4 * (M + 1) * (M + 2) ^ 2 * Real.exp (T_step * M) ≤
        4 * (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) := by
      have ha : 4 * (M + 1) * (M + 2) ^ 2 ≤ 4 * (M + 2) ^ 3 := by nlinarith only [D.hM]
      exact mul_le_mul ha hET_ge (Real.exp_nonneg _) (by have := D.hM; positivity)
    have hb3 : Real.exp (2 * T_step * M) * (T_step * M + 1) ≤
        (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) := by
      have ha : T_step * M + 1 ≤ (M + 2) * (T_step + 1) := by nlinarith only [D.hM, D.hT_step]
      have h1' : Real.exp (2 * T_step * M) * (T_step * M + 1) ≤
          Real.exp (2 * T_step * M) * ((M + 2) * (T_step + 1)) :=
        mul_le_mul_of_nonneg_left ha (Real.exp_nonneg _)
      have h2' : Real.exp (2 * T_step * M) * (M + 2) ≤
          (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) := by
        have hsq : 1 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
        have hM3 : M + 2 ≤ (M + 2) ^ 3 := by nlinarith only [hsq, D.hM]
        have hE : Real.exp (2 * T_step * M) ≤ Real.exp (2 * T_step * M) + 2 := by linarith
        have hnn : 0 ≤ M + 2 := by linarith [D.hM]
        exact mul_le_mul hE hM3 hnn (by positivity) |>.trans_eq (mul_comm _ _)
      have h3' := mul_le_mul_of_nonneg_right h2' (by linarith [D.hT_step] : 0 ≤ T_step + 1)
      nlinarith only [h1', h3']
    have hsum_c : (M + 2) * (M + 1) + 4 * (M + 1) * (M + 2) ^ 2 * Real.exp (T_step * M) +
        Real.exp (2 * T_step * M) * (T_step * M + 1) ≤ C_err / 8 := by
      have hce : C_err / 8 =
          8 * ((M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1))) := by
        dsimp only [C_err]; ring
      have hnn : 0 ≤ (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) := by
        have := D.hM; have := D.hT_step; positivity
      linarith only [hb1, hb2, hb3, hce, hnn]
    have hmul := mul_le_mul_of_nonneg_right hsum_c D.hδ_flow.le
    nlinarith only [htri1, htri2, h1, h2, h3, hmul]
  · -- `‖D₂ (unstableRem D)‖ ≤ C_err * δ_flow / 16`
    rw [hD2_rem]
    have hsp : (fderiv ℝ (coordU T) gz).comp D2_lf - expPu y =
        (fderiv ℝ (coordU T) gz - S.Pu (T.π y)) ∘L expPu y +
        (fderiv ℝ (coordU T) gz) ∘L (D2_lf - expPu y) := by
      ext v
      have h0 := congrFun (congrArg DFunLike.coe hu_expPu) v
      simp only [comp_apply] at h0
      simp only [sub_apply, add_apply, comp_apply, map_sub]
      rw [h0]; abel
    rw [hsp]
    have h1 : ‖(fderiv ℝ (coordU T) gz - S.Pu (T.π y)) ∘L expPu y‖ ≤
        (M + 2) * δ_flow * (Real.exp (T_step * M) * M) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul hcoordU_gz_err hexpPu_norm (norm_nonneg _)
          (by have := D.hM; have := D.hδ_flow; positivity))
    have h2 : ‖(fderiv ℝ (coordU T) gz) ∘L (D2_lf - expPu y)‖ ≤ (M + 1) * (M * δ_flow) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul hcoordU_gz_norm hD2_lf_err (norm_nonneg _) (by linarith [D.hM]))
    have htri := norm_add_le ((fderiv ℝ (coordU T) gz - S.Pu (T.π y)) ∘L expPu y)
      ((fderiv ℝ (coordU T) gz) ∘L (D2_lf - expPu y))
    have hpoly : (M + 2) * M + (M + 1) * M ≤ 4 * (M + 2) ^ 2 := by nlinarith only [D.hM]
    have h2' : (M + 1) * (M * δ_flow) ≤ (M + 1) * M * Real.exp (T_step * M) * δ_flow := by
      have hnn : 0 ≤ (M + 1) * M * δ_flow := by have := D.hM; have := D.hδ_flow; positivity
      nlinarith only [hE_ge, hnn]
    have hEδ : 0 ≤ Real.exp (T_step * M) * δ_flow := by have := D.hδ_flow; positivity
    have hsum : ‖(fderiv ℝ (coordU T) gz - S.Pu (T.π y)) ∘L expPu y +
        (fderiv ℝ (coordU T) gz) ∘L (D2_lf - expPu y)‖ ≤
        4 * (M + 2) ^ 2 * Real.exp (T_step * M) * δ_flow := by
      nlinarith only [htri, h1, h2, h2', hpoly, hEδ]
    have hfin := mul_le_mul_of_nonneg_right hM2E_le D.hδ_flow.le
    linarith only [hsum, hfin]

end GraphTransformDerivBounds

/-! ### Picard Iteration and Continuous Fixed Point -/

section GraphTransformFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One step of the Fenichel graph transform preserves `ContDiffExtOn K U r`, the $C^0$ fiber
radius `fiberRadius M ρ T_step`, the $C^1$ slope bound `min (1 / 8) ε_cs`, the unstable-subspace
projection invariance `Pu (π y) (u y) = u y`, and `projCS`-invariance `u (projCS T y) = u y`. -/
theorem graphOp_step {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u : E → E}
    (hu_cd : ContDiffExtOn (closure (tubeOpen T U_M ρ)) (tubeOpen T U_M ρ) r u)
    (hu_C0 : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u y‖ ≤ fiberRadius M ρ T_step)
    (hu_C1 : ∀ y ∈ tubeOpen T U_M ρ, ‖fderiv ℝ u y‖ ≤ min (1 / 8) ε_cs)
    (hu_proj : ∀ y ∈ closure (tubeOpen T U_M ρ), u (projCS T y) = u y) :
    ContDiffExtOn (closure (tubeOpen T U_M ρ)) (tubeOpen T U_M ρ) r (graphOp D u) ∧
    (∀ y ∈ closure (tubeOpen T U_M ρ), ‖graphOp D u y‖ ≤ fiberRadius M ρ T_step) ∧
    (∀ y ∈ tubeOpen T U_M ρ, ‖fderiv ℝ (graphOp D u) y‖ ≤ min (1 / 8) ε_cs) ∧
    (∀ y ∈ closure (tubeOpen T U_M ρ), S.Pu (T.π y) (graphOp D u y) = graphOp D u y) ∧
    (∀ y ∈ closure (tubeOpen T U_M ρ), graphOp D u (projCS T y) = graphOp D u y) := by
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  let r_w : ℝ := fiberRadius M ρ T_step
  let L₀ : ℝ := min (1 / 8) ε_cs
  have hder := P.derived
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hU_open : IsOpen U := isOpen_tubeOpen T D.hUM_open ρ
  have hUK : U ⊆ K := subset_closure
  have hpair_cd : ContDiffExtOn K U r (fun y ↦ (y, u y)) :=
    (contDiffExtOn_id hUK r).prodMk hu_cd
  have hpair_maps : MapsTo (fun y ↦ (y, u y)) K (gtDomain D) := fun y hy ↦
    tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hy, mem_closedBall_zero_iff.mpr (hu_C0 y hy)⟩
  let ψ : E → E := fun y ↦ basePush D (y, u y)
  let R : E → E := fun y ↦ unstableRem D (y, u y)
  have hψ_cd : ContDiffExtOn K U r ψ :=
    comp_contDiffExtOn (isOpen_gtDomain D) hpair_maps hUK (basePush_contDiffOn D) hpair_cd
  have hR_cd : ContDiffExtOn K U r R :=
    comp_contDiffExtOn (isOpen_gtDomain D) hpair_maps hUK (unstableRem_contDiffOn D) hpair_cd
  have hψU : MapsTo ψ U U := fun y hy ↦
    ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub (hUK hy)) (hu_C0 y (hUK hy))).2.2.1 hy).2
  have hψK : MapsTo ψ K K := mapsTo_closure_of_continuousOn hψU hψ_cd.continuousOn
  have huψ_cd : ContDiffExtOn K U r (u ∘ ψ) := hψ_cd.comp_self hψK hψU hu_cd
  have hlin_cd : ContDiffExtOn K U r (linUnstableInv T T_step) :=
    contDiffExtOn_of_contDiffOn T.isOpen_V (fun y hy ↦ (hK_sub hy).1) hUK
      (linUnstableInv_contDiffOn T T_step)
  have hgo_cd : ContDiffExtOn K U r (graphOp D u) :=
    (hlin_cd.clm_apply (huψ_cd.sub hR_cd)).congr hU_open hUK fun y _ ↦ (graphOp_eq D u y).symm
  have hgo_C0 : ∀ y ∈ K, ‖graphOp D u y‖ ≤ r_w := fun y hy ↦ by
    have h1 := linUnstableInv_norm_le D (hK_sub hy)
    have h2 := hu_C0 (ψ y) (hψK hy)
    have h3 := (liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hy) (hu_C0 y hy)).2.2.2
    have hrem : ‖R y‖ ≤ r_w / 4 := h3.trans hder.2.2.2.2.2.2.2.1
    have hdiff : ‖u (ψ y) - R y‖ ≤ r_w + r_w / 4 :=
      (norm_sub_le _ _).trans (add_le_add h2 hrem)
    have hrw_nn : 0 ≤ r_w := (fiberRadius_pos D.hM D.hρ).le
    rw [graphOp_eq]
    calc ‖linUnstableInv T T_step y (u (ψ y) - R y)‖
        ≤ ‖linUnstableInv T T_step y‖ * ‖u (ψ y) - R y‖ := le_opNorm _ _
      _ ≤ (1 / 64) * (r_w + r_w / 4) :=
          mul_le_mul (h1.trans hder.2.2.2.1) hdiff (norm_nonneg _) (by norm_num)
      _ ≤ r_w := by linarith only [hrw_nn]
  have hgo_C1 : ∀ y ∈ U, ‖fderiv ℝ (graphOp D u) y‖ ≤ L₀ := fun y hy ↦ by
    have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
    have hyK : y ∈ K := hUK hy
    have hlin_d : DifferentiableAt ℝ (linUnstableInv T T_step) y :=
      (((linUnstableInv_contDiffOn T T_step).of_le hr1).contDiffAt
        (T.isOpen_V.mem_nhds (hK_sub hyK).1)).differentiableAt one_ne_zero
    have hu_d : DifferentiableAt ℝ u y :=
      (((hu_cd.contDiffOn hU_open hUK).of_le hr1).contDiffAt
        (hU_open.mem_nhds hy)).differentiableAt one_ne_zero
    have huψ_d : DifferentiableAt ℝ u (ψ y) :=
      (((hu_cd.contDiffOn hU_open hUK).of_le hr1).contDiffAt
        (hU_open.mem_nhds (hψU hy))).differentiableAt one_ne_zero
    have hbp_d : DifferentiableAt ℝ (basePush D) (y, u y) :=
      (((basePush_contDiffOn D).of_le hr1).contDiffAt
        ((isOpen_gtDomain D).mem_nhds (hpair_maps hyK))).differentiableAt one_ne_zero
    have hR_d : DifferentiableAt ℝ (unstableRem D) (y, u y) :=
      (((unstableRem_contDiffOn D).of_le hr1).contDiffAt
        ((isOpen_gtDomain D).mem_nhds (hpair_maps hyK))).differentiableAt one_ne_zero
    have hpair_fd : HasFDerivAt (fun z ↦ (z, u z))
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u y)) y :=
      (hasFDerivAt_id y).prodMk hu_d.hasFDerivAt
    have hψ_fd : HasFDerivAt ψ
        ((fderiv ℝ (basePush D) (y, u y)).comp
          ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u y))) y :=
      hbp_d.hasFDerivAt.comp y hpair_fd
    have hRy_fd : HasFDerivAt R
        ((fderiv ℝ (unstableRem D) (y, u y)).comp
          ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u y))) y :=
      hR_d.hasFDerivAt.comp y hpair_fd
    have hgo_fd := hlin_d.hasFDerivAt.clm_apply
      ((huψ_d.hasFDerivAt.comp y hψ_fd).sub hRy_fd)
    have hgo_fderiv : fderiv ℝ (graphOp D u) y =
        (linUnstableInv T T_step y).comp
          ((fderiv ℝ u (ψ y)).comp
            ((fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E) +
              ((fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y)) -
            ((fderiv ℝ (unstableRem D) (y, u y)).comp (inl ℝ E E) +
              ((fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y))) +
        (fderiv ℝ (linUnstableInv T T_step) y).flip (u (ψ y) - R y) := by
      have hfun : graphOp D u = fun z ↦ linUnstableInv T T_step z (u (ψ z) - R z) :=
        funext (graphOp_eq D u)
      rw [hfun]
      exact hgo_fd.fderiv.trans (by ext v; simp [inl_apply, inr_apply, ← map_add])
    rw [hgo_fderiv]
    have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub hyK) (hu_C0 y hyK)
    set C_base : ℝ := 16 * (M + 2) ^ 2 * (S.Kh + 2)
    set C_err : ℝ := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
    have hDψ_bd : ‖(fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E) +
        ((fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y)‖ ≤ C_base / 4 := by
      have h1 : ‖((fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y)‖ ≤
          (C_err * δ_flow / 16) * L₀ :=
        (opNorm_comp_le _ _).trans (mul_le_mul hpb.2.1 (hu_C1 y hy) (norm_nonneg _)
          (by have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity))
      have htri := norm_add_le ((fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E))
        (((fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y))
      nlinarith only [htri, hpb.1, h1, hder.2.2.1, hder.2.2.2.2.2.2.1, hder.1, hder.2.1]
    have hDR_bd : ‖(fderiv ℝ (unstableRem D) (y, u y)).comp (inl ℝ E E) +
        ((fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y)‖ ≤
        L₀ / 128 := by
      have h1 : ‖((fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y)‖ ≤
          (C_err * δ_flow / 16) * L₀ :=
        (opNorm_comp_le _ _).trans (mul_le_mul hpb.2.2.2 (hu_C1 y hy) (norm_nonneg _)
          (by have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity))
      have htri := norm_add_le ((fderiv ℝ (unstableRem D) (y, u y)).comp (inl ℝ E E))
        (((fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y))
      nlinarith only [htri, hpb.2.2.1, h1, hder.2.2.2.2.2.1, hder.1, hder.2.1]
    have hterm1 : ‖(linUnstableInv T T_step y).comp
        ((fderiv ℝ u (ψ y)).comp
          ((fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E) +
            ((fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y)) -
          ((fderiv ℝ (unstableRem D) (y, u y)).comp (inl ℝ E E) +
            ((fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y)))‖ ≤
        L₀ / 4 := by
      let Dψ : E →L[ℝ] E := (fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E) +
        ((fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y)
      let DR : E →L[ℝ] E := (fderiv ℝ (unstableRem D) (y, u y)).comp (inl ℝ E E) +
        ((fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)).comp (fderiv ℝ u y)
      have hsub_le : ‖(fderiv ℝ u (ψ y)).comp Dψ - DR‖ ≤ L₀ * (C_base / 4) + L₀ / 128 := by
        have hcomp_u := (opNorm_comp_le (fderiv ℝ u (ψ y)) Dψ).trans
          (mul_le_mul (hu_C1 (ψ y) (hψU hy)) hDψ_bd (norm_nonneg _) hder.1.le)
        have htri := norm_sub_le ((fderiv ℝ u (ψ y)).comp Dψ) DR
        linarith only [htri, hcomp_u, hDR_bd]
      have hlin_bd := linUnstableInv_norm_le D (hK_sub hyK)
      have hcomp := (opNorm_comp_le _ _).trans
        (mul_le_mul hlin_bd hsub_le (norm_nonneg _) (by have := S.Kh_pos; positivity))
      have hlam_C := hder.2.2.2.2.1
      have hlam_1 := hder.2.2.2.1
      nlinarith only [hcomp, hlam_C, hlam_1, hder.1]
    have hterm2 : ‖(fderiv ℝ (linUnstableInv T T_step) y).flip (u (ψ y) - R y)‖ ≤ L₀ / 4 := by
      have hfl : ‖(fderiv ℝ (linUnstableInv T T_step) y).flip (u (ψ y) - R y)‖ ≤
          ‖fderiv ℝ (linUnstableInv T T_step) y‖ * ‖u (ψ y) - R y‖ := by
        simpa [opNorm_flip] using
          ((fderiv ℝ (linUnstableInv T T_step) y).flip).le_opNorm (u (ψ y) - R y)
      have hdiff_le : ‖u (ψ y) - R y‖ ≤ 2 * ρ := by
        have h2 := hu_C0 (ψ y) (hψK hyK)
        have h3 := (liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hyK) (hu_C0 y hyK)).2.2.2
        have hrem : ‖R y‖ ≤ r_w / 4 := h3.trans hder.2.2.2.2.2.2.2.1
        have hrw_le : r_w ≤ ρ := by
          have hfr := mul_fiberRadius_le D.hM D.hρ D.hT_step
          have hrw_nn : 0 ≤ r_w := (fiberRadius_pos D.hM D.hρ).le
          nlinarith only [D.hM, hfr.1, hrw_nn, D.hρ]
        linarith only [norm_sub_le (u (ψ y)) (R y), h2, hrem, hrw_le, D.hρ]
      have hfd_bd : ‖fderiv ℝ (linUnstableInv T T_step) y‖ * (2 * ρ) ≤
          Real.exp (2 * T_step * M) * (T_step * M + 1) * δ_flow := by
        have hfun : linUnstableInv T T_step =
            fun z ↦ NormedSpace.exp ((-T_step) • S.A₀ (T.π z)) ∘L S.Pu (T.π z) :=
          funext (linUnstableInv_eq T T_step)
        rw [hfun]
        exact fderiv_exp_comp_Pu_mul_two_rho_le D (t := -T_step)
          (by rw [abs_neg, abs_of_pos D.hT_step]) (hK_sub hyK)
      have hle_Cerr : Real.exp (2 * T_step * M) * (T_step * M + 1) ≤ C_err := by
        have h1 : T_step * M + 1 ≤ (M + 2) * (T_step + 1) := by nlinarith only [D.hM, D.hT_step]
        have h2 : Real.exp (2 * T_step * M) * (T_step * M + 1) ≤
            Real.exp (2 * T_step * M) * ((M + 2) * (T_step + 1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        have h3 : Real.exp (2 * T_step * M) * (M + 2) ≤
            64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) := by
          have hsq : 1 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
          have hM3 : M + 2 ≤ 64 * (M + 2) ^ 3 := by nlinarith only [hsq, D.hM]
          have hE : Real.exp (2 * T_step * M) ≤ Real.exp (2 * T_step * M) + 2 := by linarith
          exact (mul_le_mul hE hM3 (by linarith [D.hM]) (by positivity)).trans_eq (mul_comm _ _)
        have h4 := mul_le_mul_of_nonneg_right h3 (by linarith [D.hT_step] : 0 ≤ T_step + 1)
        have hce : C_err = 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := rfl
        nlinarith only [h2, h4, hce]
      have h4 := mul_le_mul_of_nonneg_right hle_Cerr D.hδ_flow.le
      have h5 : ‖(fderiv ℝ (linUnstableInv T T_step) y).flip (u (ψ y) - R y)‖ ≤
          Real.exp (2 * T_step * M) * (T_step * M + 1) * δ_flow :=
        hfl.trans ((mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)).trans hfd_bd)
      linarith only [h5, h4, hder.2.2.2.2.2.1, hder.1]
    exact (norm_add_le _ _).trans (by linarith only [hterm1, hterm2, hder.1])
  have hgo_Pu : ∀ y ∈ K, S.Pu (T.π y) (graphOp D u y) = graphOp D u y := fun y hy ↦ by
    rw [graphOp_eq]
    exact Pu_comp_linUnstableInv T T_step (hK_sub hy).1 _
  have hgo_proj : ∀ y ∈ K, graphOp D u (projCS T y) = graphOp D u y := fun y hy ↦ by
    have hid := projCS_idem_on_tubeClosed D (hK_sub hy)
    have hlf_eq : liftFlow D (projCS T y, u (projCS T y)) = liftFlow D (y, u y) := by
      rw [liftFlow_eq, liftFlow_eq, hid.2.2, hid.2.1, hu_proj y hy]
    rw [graphOp_eq, graphOp_eq, linUnstableInv_eq, linUnstableInv_eq, basePush_eq, basePush_eq,
      unstableRem_eq, unstableRem_eq, hid.2.1, hlf_eq, hu_proj y hy]
  exact ⟨hgo_cd, hgo_C0, hgo_C1, hgo_Pu, hgo_proj⟩

/-- $C^0$ contraction estimate for `graphOp D` on `K = closure (tubeOpen T U_M ρ)` via 1D curve
mean value theorem (requiring no convexity of `U` or `K`). -/
theorem graphOp_contraction {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs d : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u₁ u₂ : E → E} (hd : 0 ≤ d)
    (hu₁_cd : ContDiffExtOn (closure (tubeOpen T U_M ρ)) (tubeOpen T U_M ρ) 1 u₁)
    (hu₁_C0 : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u₁ y‖ ≤ fiberRadius M ρ T_step)
    (hu₁_C1 : ∀ y ∈ tubeOpen T U_M ρ, ‖fderiv ℝ u₁ y‖ ≤ min (1 / 8) ε_cs)
    (hu₂_cont : ContinuousOn u₂ (closure (tubeOpen T U_M ρ)))
    (hu₂_C0 : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u₂ y‖ ≤ fiberRadius M ρ T_step)
    (hdiff : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u₂ y - u₁ y‖ ≤ d) :
    ∀ y ∈ closure (tubeOpen T U_M ρ), ‖graphOp D u₂ y - graphOp D u₁ y‖ ≤ (1 / 4) * d := by
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  let r_w : ℝ := fiberRadius M ρ T_step
  let L₀ : ℝ := min (1 / 8) ε_cs
  have hder := P.derived
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hU_open : IsOpen U := isOpen_tubeOpen T D.hUM_open ρ
  have hUK : U ⊆ K := subset_closure
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
  -- First prove the contraction estimate on the open set `U` using 1D curve MVT on `[0, 1]`
  have hU_est : ∀ y ∈ U, ‖graphOp D u₂ y - graphOp D u₁ y‖ ≤ (1 / 4) * d := fun y hy ↦ by
    have hyK : y ∈ K := hUK hy
    let Δw : E := u₂ y - u₁ y
    let γ : ℝ → E := fun s ↦ u₁ y + s • Δw
    have hγ_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ ≤ r_w := fun s hs ↦ by
      have heq : γ s = (1 - s) • u₁ y + s • u₂ y := by
        simp only [γ, Δw, sub_smul, smul_sub, one_smul]; abel
      rw [heq]
      have htri := norm_add_le ((1 - s) • u₁ y) (s • u₂ y)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at htri
      have h1 := mul_le_mul_of_nonneg_left (hu₁_C0 y hyK) (by linarith [hs.2] : 0 ≤ 1 - s)
      have h2 := mul_le_mul_of_nonneg_left (hu₂_C0 y hyK) hs.1
      linarith only [htri, h1, h2]
    have hγ_d : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ (y, γ τ)) ((0 : E), Δw) s := fun s ↦ by
      have h1 : HasDerivAt γ Δw s := by
        simpa [γ, one_smul] using ((hasDerivAt_id s).smul_const Δw).const_add (u₁ y)
      exact (hasDerivAt_const s y).prodMk h1
    have hpair_mem : ∀ s ∈ Icc (0 : ℝ) 1, (y, γ s) ∈ gtDomain D := fun s hs ↦
      tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hyK, mem_closedBall_zero_iff.mpr (hγ_norm s hs)⟩
    have hbp_mem : ∀ s ∈ Icc (0 : ℝ) 1, basePush D (y, γ s) ∈ U := fun s hs ↦
      ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hyK) (hγ_norm s hs)).2.2.1 hy).2
    set C_err : ℝ := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
    have hu₁_bp : ‖u₁ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₁ y))‖ ≤
        L₀ * (C_err * δ_flow / 16) * ‖Δw‖ := by
      let φ : ℝ → E := fun s ↦ u₁ (basePush D (y, γ s))
      have hφ_d : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt φ
            (fderiv ℝ u₁ (basePush D (y, γ s))
              ((fderiv ℝ (basePush D) (y, γ s)).comp (inr ℝ E E) Δw))
            (Icc 0 1) s := fun s hs ↦ by
        have hu1d : DifferentiableAt ℝ u₁ (basePush D (y, γ s)) :=
          ((hu₁_cd.contDiffOn hU_open hUK).contDiffAt
            (hU_open.mem_nhds (hbp_mem s hs))).differentiableAt one_ne_zero
        have hbpd : DifferentiableAt ℝ (basePush D) (y, γ s) :=
          (((basePush_contDiffOn D).of_le hr1).contDiffAt
            ((isOpen_gtDomain D).mem_nhds (hpair_mem s hs))).differentiableAt one_ne_zero
        have hcomp := (hu1d.hasFDerivAt.comp (y, γ s) hbpd.hasFDerivAt).comp_hasDerivAt s (hγ_d s)
        exact hcomp.hasDerivWithinAt
      have hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1,
          ‖fderiv ℝ u₁ (basePush D (y, γ s))
            ((fderiv ℝ (basePush D) (y, γ s)).comp (inr ℝ E E) Δw)‖ ≤
            L₀ * (C_err * δ_flow / 16) * ‖Δw‖ := fun s hs ↦ by
        have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub hyK) (hγ_norm s hs)
        calc _ ≤ ‖fderiv ℝ u₁ (basePush D (y, γ s))‖ *
              ‖(fderiv ℝ (basePush D) (y, γ s)).comp (inr ℝ E E) Δw‖ := le_opNorm _ _
          _ ≤ L₀ * ((C_err * δ_flow / 16) * ‖Δw‖) :=
              mul_le_mul (hu₁_C1 _ (hbp_mem s hs))
                ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hpb.2.1 (norm_nonneg _)))
                (norm_nonneg _) hder.1.le
          _ = _ := by ring
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        hφ_d hφ_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hφ0 : φ 0 = u₁ (basePush D (y, u₁ y)) := by simp [φ, γ]
      have hφ1 : φ 1 = u₁ (basePush D (y, u₂ y)) := by simp [φ, γ, Δw]
      rw [hφ0, hφ1, sub_zero, norm_one, mul_one] at hmvt
      exact hmvt
    have hrem_diff : ‖unstableRem D (y, u₂ y) - unstableRem D (y, u₁ y)‖ ≤
        (C_err * δ_flow / 16) * ‖Δw‖ := by
      let φ : ℝ → E := fun s ↦ unstableRem D (y, γ s)
      have hφ_d : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt φ
            ((fderiv ℝ (unstableRem D) (y, γ s)).comp (inr ℝ E E) Δw) (Icc 0 1) s := fun s hs ↦ by
        have hRd : DifferentiableAt ℝ (unstableRem D) (y, γ s) :=
          (((unstableRem_contDiffOn D).of_le hr1).contDiffAt
            ((isOpen_gtDomain D).mem_nhds (hpair_mem s hs))).differentiableAt one_ne_zero
        exact (hRd.hasFDerivAt.comp_hasDerivAt s (hγ_d s)).hasDerivWithinAt
      have hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1,
          ‖(fderiv ℝ (unstableRem D) (y, γ s)).comp (inr ℝ E E) Δw‖ ≤
            (C_err * δ_flow / 16) * ‖Δw‖ := fun s hs ↦ by
        have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub hyK) (hγ_norm s hs)
        exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hpb.2.2.2 (norm_nonneg _))
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        hφ_d hφ_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hφ0 : φ 0 = unstableRem D (y, u₁ y) := by simp [φ, γ]
      have hφ1 : φ 1 = unstableRem D (y, u₂ y) := by simp [φ, γ, Δw]
      rw [hφ0, hφ1, sub_zero, norm_one, mul_one] at hmvt
      exact hmvt
    have hΔw_le : ‖Δw‖ ≤ d := hdiff y hyK
    have hbp2_K : basePush D (y, u₂ y) ∈ K :=
      hUK (by simpa [γ, Δw] using hbp_mem 1 (right_mem_Icc.mpr zero_le_one))
    have hterm_u : ‖u₂ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₂ y))‖ ≤ d :=
      hdiff _ hbp2_K
    have hsplit : graphOp D u₂ y - graphOp D u₁ y =
        linUnstableInv T T_step y
          ((u₂ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₂ y))) +
           (u₁ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₁ y))) -
           (unstableRem D (y, u₂ y) - unstableRem D (y, u₁ y))) := by
      rw [graphOp_eq, graphOp_eq, ← map_sub]
      congr 1; abel
    rw [hsplit]
    have hinner : ‖(u₂ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₂ y))) +
        (u₁ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₁ y))) -
        (unstableRem D (y, u₂ y) - unstableRem D (y, u₁ y))‖ ≤ 2 * d := by
      have ht1 := norm_sub_le
        ((u₂ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₂ y))) +
         (u₁ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₁ y))))
        (unstableRem D (y, u₂ y) - unstableRem D (y, u₁ y))
      have ht2 := norm_add_le
        (u₂ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₂ y)))
        (u₁ (basePush D (y, u₂ y)) - u₁ (basePush D (y, u₁ y)))
      have hCe_nn : 0 ≤ C_err * δ_flow / 16 := by
        have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity
      have h3 : (L₀ + 1) * (C_err * δ_flow / 16) * ‖Δw‖ ≤ d := by
        have h4 : (L₀ + 1) * (C_err * δ_flow / 16) ≤ 1 := by
          nlinarith only [hder.1, hder.2.1, hder.2.2.2.2.2.2.1, hCe_nn]
        nlinarith only [h4, hΔw_le, norm_nonneg Δw, hCe_nn, hder.1]
      nlinarith only [ht1, ht2, hterm_u, hu₁_bp, hrem_diff, h3]
    have hlin := (linUnstableInv_norm_le D (hK_sub hyK)).trans hder.2.2.2.1
    calc ‖linUnstableInv T T_step y _‖
        ≤ ‖linUnstableInv T T_step y‖ * ‖_‖ := le_opNorm _ _
      _ ≤ (1 / 64) * (2 * d) := mul_le_mul hlin hinner (norm_nonneg _) (by norm_num)
      _ ≤ (1 / 4) * d := by linarith only [hd]
  -- Extend from `U` to `K = closure U` by continuity of `graphOp D u₁` and `graphOp D u₂` on `K`
  have hcont_go : ∀ u : E → E, ContinuousOn u K → (∀ y ∈ K, ‖u y‖ ≤ r_w) →
      ContinuousOn (graphOp D u) K := fun u hu_c hu_b ↦ by
    have hpair_c : ContinuousOn (fun y ↦ (y, u y)) K := continuousOn_id.prodMk hu_c
    have hpair_m : MapsTo (fun y ↦ (y, u y)) K (gtDomain D) := fun y hy ↦
      tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hy, mem_closedBall_zero_iff.mpr (hu_b y hy)⟩
    have hψ_c : ContinuousOn (fun y ↦ basePush D (y, u y)) K :=
      (basePush_contDiffOn D).continuousOn.comp hpair_c hpair_m
    have hR_c : ContinuousOn (fun y ↦ unstableRem D (y, u y)) K :=
      (unstableRem_contDiffOn D).continuousOn.comp hpair_c hpair_m
    have hψ_U : MapsTo (fun y ↦ basePush D (y, u y)) U U := fun y hy ↦
      ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub (hUK hy)) (hu_b y (hUK hy))).2.2.1 hy).2
    have hψ_K : MapsTo (fun y ↦ basePush D (y, u y)) K K :=
      mapsTo_closure_of_continuousOn hψ_U hψ_c
    have hlin_c : ContinuousOn (linUnstableInv T T_step) K :=
      (linUnstableInv_contDiffOn T T_step).continuousOn.mono fun y hy ↦ (hK_sub hy).1
    exact (hlin_c.clm_apply ((hu_c.comp hψ_c hψ_K).sub hR_c)).congr fun y _ ↦ graphOp_eq D u y
  have hdiff_c : ContinuousOn (fun y ↦ graphOp D u₂ y - graphOp D u₁ y) K :=
    (hcont_go u₂ hu₂_cont hu₂_C0).sub (hcont_go u₁ hu₁_cd.continuousOn hu₁_C0)
  intro y hy
  exact norm_le_on_closure hdiff_c hU_est y hy

/-- Existence of the continuous Fenichel center-stable graph fixed point `u_star` as the uniform
limit of smooth Picard iterates `u_seq` on `K = closure (tubeOpen T U_M ρ)`. -/
theorem exists_graphOp_fixedPoint {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs) :
    let U := tubeOpen T U_M ρ
    let K := closure U
    let r_w := fiberRadius M ρ T_step
    let L₀ := min (1 / 8) ε_cs
    ∃ (u_star : E → E) (u_seq : ℕ → E → E),
      u_seq 0 = 0 ∧
      (∀ n, u_seq (n + 1) = graphOp D (u_seq n)) ∧
      (∀ n, ContDiffExtOn K U r (u_seq n)) ∧
      (∀ n, ∀ y ∈ K, ‖u_seq n y‖ ≤ r_w) ∧
      (∀ n, ∀ y ∈ U, ‖fderiv ℝ (u_seq n) y‖ ≤ L₀) ∧
      (∀ n, ∀ y ∈ K, S.Pu (T.π y) (u_seq n y) = u_seq n y) ∧
      (∀ n, ∀ y ∈ K, u_seq n (projCS T y) = u_seq n y) ∧
      TendstoUniformlyOn u_seq u_star atTop K ∧
      ContinuousOn u_star K ∧
      (∀ y ∈ K, ‖u_star y‖ ≤ r_w) ∧
      (∀ y ∈ K, u_star y = graphOp D u_star y) ∧
      (∀ y ∈ K, S.Pu (T.π y) (u_star y) = u_star y) ∧
      (∀ y ∈ K, u_star (projCS T y) = u_star y) := by
  intro U K r_w L₀
  have hder := P.derived
  have hrw_pos : 0 < r_w := fiberRadius_pos D.hM D.hρ
  let u_seq : ℕ → E → E := fun n ↦ Nat.rec (fun _ ↦ (0 : E)) (fun _ prev ↦ graphOp D prev) n
  have hu_inv : ∀ n,
      ContDiffExtOn K U r (u_seq n) ∧
      (∀ y ∈ K, ‖u_seq n y‖ ≤ r_w) ∧
      (∀ y ∈ U, ‖fderiv ℝ (u_seq n) y‖ ≤ L₀) ∧
      (∀ y ∈ K, S.Pu (T.π y) (u_seq n y) = u_seq n y) ∧
      (∀ y ∈ K, u_seq n (projCS T y) = u_seq n y) := by
    intro n
    induction n with
    | zero =>
      refine ⟨contDiffExtOn_const r 0, fun _ _ ↦ by dsimp [u_seq]; simp [hrw_pos.le],
        fun _ _ ↦ by
          dsimp [u_seq]
          simp only [fderiv_fun_const, norm_zero]
          exact hder.1.le,
        fun _ _ ↦ by dsimp [u_seq]; simp, fun _ _ ↦ rfl⟩
    | succ n ih =>
      exact graphOp_step D P ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.2
  have hstep_dist : ∀ n, ∀ y ∈ K, ‖u_seq (n + 1) y - u_seq n y‖ ≤ (1 / 4 : ℝ) ^ n * r_w := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simpa [u_seq] using (hu_inv 1).2.1 y hy
    | succ n ih =>
      have h := graphOp_contraction D P (d := (1 / 4 : ℝ) ^ n * r_w) (by positivity)
        ((hu_inv n).1.of_le D.hr) (hu_inv n).2.1 (hu_inv n).2.2.1
        (hu_inv (n + 1)).1.continuousOn (hu_inv (n + 1)).2.1 ih
      intro y hy
      calc ‖u_seq (n + 2) y - u_seq (n + 1) y‖
          ≤ (1 / 4) * ((1 / 4 : ℝ) ^ n * r_w) := h y hy
        _ = (1 / 4 : ℝ) ^ (n + 1) * r_w := by ring
  have hcauchy_pt : ∀ y ∈ K, CauchySeq (fun n ↦ u_seq n y) := fun y hy ↦
    cauchySeq_of_le_geometric (1 / 4 : ℝ) r_w (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev, mul_comm]; exact hstep_dist n y hy
  let u_star : E → E := fun y ↦ limUnder atTop (fun n ↦ u_seq n y)
  have htend_pt : ∀ y ∈ K, Tendsto (fun n ↦ u_seq n y) atTop (𝓝 (u_star y)) := fun y hy ↦
    (cauchySeq_tendsto_of_complete (hcauchy_pt y hy)).choose_spec |> fun h ↦
      tendsto_nhds_limUnder ⟨_, h⟩
  have htail_bd : ∀ n, ∀ y ∈ K, ‖u_seq n y - u_star y‖ ≤ (4 / 3) * (1 / 4 : ℝ) ^ n * r_w := by
    intro n y hy
    have hdist := dist_le_of_le_geometric_of_tendsto (1 / 4 : ℝ) r_w (by norm_num)
      (fun k ↦ by rw [dist_eq_norm, norm_sub_rev, mul_comm]; exact hstep_dist k y hy)
      (htend_pt y hy) n
    rw [dist_eq_norm] at hdist
    have heq : r_w * (1 / 4 : ℝ) ^ n / (1 - 1 / 4) = (4 / 3) * (1 / 4 : ℝ) ^ n * r_w := by ring
    rwa [heq] at hdist
  have htend_unif : TendstoUniformlyOn u_seq u_star atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun n : ℕ ↦ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ n * r_w) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)
      simpa using (hpow.const_mul (4 / 3 : ℝ)).mul_const r_w
    filter_upwards [(tendsto_order.mp h0).2 ε hε] with n hn y hy
    rw [dist_eq_norm, norm_sub_rev]
    exact (htail_bd n y hy).trans_lt hn
  have hu_cont : ContinuousOn u_star K :=
    htend_unif.continuousOn
      (Eventually.of_forall fun n ↦ (hu_inv n).1.continuousOn).frequently
  have hu_C0 : ∀ y ∈ K, ‖u_star y‖ ≤ r_w := fun y hy ↦
    le_of_tendsto (htend_pt y hy).norm (Eventually.of_forall fun n ↦ (hu_inv n).2.1 y hy)
  have hu_Pu : ∀ y ∈ K, S.Pu (T.π y) (u_star y) = u_star y := fun y hy ↦ by
    have h1 := ((S.Pu (T.π y)).continuous.continuousAt.tendsto).comp (htend_pt y hy)
    have h2 : (fun n ↦ S.Pu (T.π y) (u_seq n y)) = fun n ↦ u_seq n y :=
      funext fun n ↦ (hu_inv n).2.2.2.1 y hy
    rw [show S.Pu (T.π y) ∘ (fun n ↦ u_seq n y) = fun n ↦ u_seq n y from h2] at h1
    exact tendsto_nhds_unique h1 (htend_pt y hy)
  have hu_proj : ∀ y ∈ K, u_star (projCS T y) = u_star y := fun y hy ↦ by
    have hK_sub : K ⊆ tubeClosed T U_M ρ :=
      closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
    have hproj_K : projCS T y ∈ K := by
      have hproj_U : MapsTo (projCS T) U U := fun z hz ↦ by
        have hret := liftPt_retract D (hK_sub (subset_closure hz)) (w := 0) (by simp [D.hρ.le])
        simp only [map_zero, add_zero] at hret
        refine ⟨hret.1, ?_, ?_, ?_⟩
        · rw [hret.2.1]; exact hz.2.1
        · rw [hret.2.2.1]; exact hz.2.2.1
        · rw [hret.2.2.2.1, norm_zero]; exact D.hρ
      exact mapsTo_closure_of_continuousOn hproj_U
        ((projCS_contDiffOn T).continuousOn.mono fun z hz ↦ (hK_sub hz).1) hy
    have h1 := htend_pt (projCS T y) hproj_K
    have h2 : (fun n ↦ u_seq n (projCS T y)) = fun n ↦ u_seq n y :=
      funext fun n ↦ (hu_inv n).2.2.2.2 y hy
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (htend_pt y hy)
  have hu_fix : ∀ y ∈ K, u_star y = graphOp D u_star y := fun y hy ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have h0 : Tendsto (fun n : ℕ ↦ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ n * r_w) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)
      simpa using (hpow.const_mul (4 / 3 : ℝ)).mul_const r_w
    obtain ⟨n, hn⟩ := ((tendsto_order.mp h0).2 (ε / 2) (half_pos hε)).exists
    have hgo_d := graphOp_contraction D P (d := (4 / 3) * (1 / 4 : ℝ) ^ n * r_w) (by positivity)
      ((hu_inv n).1.of_le D.hr) (hu_inv n).2.1 (hu_inv n).2.2.1 hu_cont hu_C0
      (fun z hz ↦ by rw [norm_sub_rev]; exact htail_bd n z hz) y hy
    have h1 := htail_bd (n + 1) y hy
    have h1' : ‖u_seq (n + 1) y - u_star y‖ ≤ (4 / 3) * (1 / 4 : ℝ) ^ n * r_w := by
      have hpow : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
      nlinarith only [h1, hpow, hrw_pos]
    rw [dist_eq_norm]
    have hsp : u_star y - graphOp D u_star y =
        (u_star y - u_seq (n + 1) y) + (graphOp D (u_seq n) y - graphOp D u_star y) := by
      change u_star y - graphOp D u_star y = (u_star y - graphOp D (u_seq n) y) + _
      abel
    rw [hsp]
    have htri := norm_add_le (u_star y - u_seq (n + 1) y)
      (graphOp D (u_seq n) y - graphOp D u_star y)
    have hrev1 : ‖u_star y - u_seq (n + 1) y‖ = ‖u_seq (n + 1) y - u_star y‖ :=
      norm_sub_rev _ _
    have hrev2 : ‖graphOp D (u_seq n) y - graphOp D u_star y‖ =
        ‖graphOp D u_star y - graphOp D (u_seq n) y‖ := norm_sub_rev _ _
    rw [hrev1, hrev2] at htri
    linarith only [htri, h1', hgo_d, hn, hε]
  exact ⟨u_star, u_seq, rfl, fun _ ↦ rfl, fun n ↦ (hu_inv n).1, fun n ↦ (hu_inv n).2.1,
    fun n ↦ (hu_inv n).2.2.1, fun n ↦ (hu_inv n).2.2.2.1, fun n ↦ (hu_inv n).2.2.2.2,
    htend_unif, hu_cont, hu_C0, hu_fix, hu_Pu, hu_proj⟩

end GraphTransformFixedPoint

end PaperLib.Dynamics
