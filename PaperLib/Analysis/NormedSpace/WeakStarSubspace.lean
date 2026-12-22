module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Weak-Star Closed Subspaces of the Dual and Reflexivity

This module develops the characterization of reflexive Banach spaces over `𝕜 ∈ {ℝ, ℂ}` as
precisely those normed spaces in which every norm-closed linear subspace of the continuous dual
`StrongDual 𝕜 E` is weak-star closed in `WeakDual 𝕜 E`:

1. **Coarseness of the weak-star topology**: every weak-star closed (resp. weak-star open) subset
   of `WeakDual 𝕜 E` corresponds to a norm-closed (resp. norm-open) subset of `StrongDual 𝕜 E`
   (`NormedSpace.isClosed_of_isClosed_toWeakDual_image`,
   `NormedSpace.isOpen_of_isOpen_toWeakDual_image`).
2. **Reflexivity implies weak-star closedness**: when
   `Function.Surjective (inclusionInDoubleDual 𝕜 E)`, every norm-closed real-convex subset (in
   particular, every norm-closed `𝕜`-linear subspace) of `StrongDual 𝕜 E` has weak-star closed
   image in `WeakDual 𝕜 E`, proved via Hahn--Banach point-closed separation in `StrongDual 𝕜 E`
   (`NormedSpace.isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual`,
   `NormedSpace.isClosed_map_toWeakDual_of_surjective_inclusionInDoubleDual`).
3. **Hyperplane criterion for weak-star continuity**: if a continuous linear functional
   `Φ : StrongDual 𝕜 (StrongDual 𝕜 E)` has weak-star closed kernel in `WeakDual 𝕜 E`, then
   `Φ ∘ StrongDual.toWeakDual.symm` is weak-star continuous
   (`NormedSpace.continuous_toWeakDual_symm_of_isClosed_ker`).
4. **Characterization of reflexive Banach spaces**: combining the hyperplane criterion with the
   weak representation theorem `WeakDual.exists_forall_apply_eq_apply` yields the equivalence of
   `Function.Surjective (inclusionInDoubleDual 𝕜 E)` with weak-star closedness of all
   norm-closed dual subspaces
   (`NormedSpace.surjective_inclusionInDoubleDual_iff_forall_isClosed_toWeakDual`),
   and together with `TauCeti.completeSpace_of_surjective_inclusionInDoubleDual` yields
   `NormedSpace.reflexive_banach_iff_forall_isClosed_toWeakDual` without assuming completeness in
   advance.
5. **Concrete witnesses**: positive witnesses on `EuclideanSpace ℂ (Fin 2)` and
   `lp (fun _ : ℕ ↦ ℝ) 2`, and negative witnesses both on the complete non-reflexive space
   `lp (fun _ : ℕ ↦ ℝ) 1` and on the incomplete dense subspace
   `Submodule.span ℝ (Set.range (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)))` of `ℓ²(ℕ; ℝ)`.

## Main declarations

* `NormedSpace.isClosed_of_isClosed_toWeakDual_image`,
  `NormedSpace.isClosed_of_isClosed_map_toWeakDual`,
  `NormedSpace.isOpen_of_isOpen_toWeakDual_image`: weak-star closed (resp. open) sets are
  norm-closed (resp. norm-open).
* `NormedSpace.isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual_of_convex`:
  every norm-closed `ℝ`-convex set in `StrongDual 𝕜 E` is weak-star closed when `E` is reflexive.
* `NormedSpace.isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual`,
  `NormedSpace.isClosed_map_toWeakDual_of_surjective_inclusionInDoubleDual`,
  `NormedSpace.isClosed_toWeakDual_image_iff_of_surjective_inclusionInDoubleDual`,
  `NormedSpace.isClosed_map_toWeakDual_iff_of_surjective_inclusionInDoubleDual`: norm-closed and
  weak-star closed subspaces of `StrongDual 𝕜 E` coincide when `E` is reflexive.
* `NormedSpace.continuous_toWeakDual_symm_of_isClosed_ker`,
  `NormedSpace.continuous_toWeakDual_symm_of_isClosed_map_ker`: weak-star closedness of `ker Φ`
  implies weak-star continuity of `Φ ∘ StrongDual.toWeakDual.symm`.
* `NormedSpace.surjective_inclusionInDoubleDual_of_forall_isClosed_toWeakDual`,
  `NormedSpace.surjective_inclusionInDoubleDual_iff_forall_isClosed_toWeakDual`,
  `NormedSpace.surjective_inclusionInDoubleDual_iff_forall_isClosed_map_toWeakDual`,
  `NormedSpace.reflexive_banach_iff_forall_isClosed_toWeakDual`,
  `NormedSpace.reflexive_banach_iff_forall_isClosed_map_toWeakDual`: characterizations of
  reflexivity and reflexive Banach spaces by weak-star closedness of norm-closed dual subspaces.
* `NormedSpace.isClosed_toWeakDual_image_of_isClosed_euclidean_complex_fin_two`,
  `NormedSpace.isClosed_toWeakDual_image_of_isClosed_lp_two_nat`,
  `NormedSpace.exists_isClosed_not_isClosed_toWeakDual_lp_one_nat`,
  `NormedSpace.dense_span_lp_two_single`, `NormedSpace.ne_top_span_lp_two_single`,
  `NormedSpace.not_completeSpace_span_lp_two_single`,
  `NormedSpace.exists_isClosed_not_isClosed_toWeakDual_span_lp_two_single`: concrete positive and
  negative witnesses.

## References

* Zhen Rong, *Hypercyclic and mixing composition operators on $H^{p}$*, arXiv:2207.05274 (2022)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace NormedSpace

/-! ### 1. Coarseness of the weak-star topology -/

section Coarseness

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every weak-star closed subset of `WeakDual 𝕜 E` pulls back to a norm-closed subset of
`StrongDual 𝕜 E`. -/
theorem isClosed_of_isClosed_toWeakDual_image {s : Set (StrongDual 𝕜 E)}
    (hs : IsClosed (StrongDual.toWeakDual '' s)) : IsClosed s := by
  have hpre : StrongDual.toWeakDual ⁻¹' (StrongDual.toWeakDual '' s) = s :=
    Set.preimage_image_eq s StrongDual.toWeakDual.injective
  rw [← hpre]
  exact hs.preimage NormedSpace.Dual.toWeakDual_continuous

/-- Every weak-star open subset of `WeakDual 𝕜 E` pulls back to a norm-open subset of
`StrongDual 𝕜 E`. -/
theorem isOpen_of_isOpen_toWeakDual_image {s : Set (StrongDual 𝕜 E)}
    (hs : IsOpen (StrongDual.toWeakDual '' s)) : IsOpen s := by
  have hpre : StrongDual.toWeakDual ⁻¹' (StrongDual.toWeakDual '' s) = s :=
    Set.preimage_image_eq s StrongDual.toWeakDual.injective
  rw [← hpre]
  exact hs.preimage NormedSpace.Dual.toWeakDual_continuous

private lemma coe_map_toWeakDual (G : Submodule 𝕜 (StrongDual 𝕜 E)) :
    ((G.map StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) :
      Set (WeakDual 𝕜 E)) = StrongDual.toWeakDual '' (G : Set (StrongDual 𝕜 E)) := by
  rfl

/-- Every weak-star closed linear subspace of `WeakDual 𝕜 E` coming from a dual submodule
`G : Submodule 𝕜 (StrongDual 𝕜 E)` pulls back to a norm-closed submodule. -/
theorem isClosed_of_isClosed_map_toWeakDual (G : Submodule 𝕜 (StrongDual 𝕜 E))
    (hG : IsClosed ((G.map StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) :
      Set (WeakDual 𝕜 E))) :
    IsClosed (G : Set (StrongDual 𝕜 E)) :=
  isClosed_of_isClosed_toWeakDual_image (by simpa only [coe_map_toWeakDual] using hG)

end Coarseness

/-! ### 2. Reflexivity implies weak-star closedness -/

section ReflexiveToWeakStar

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a reflexive normed space over `ℝ` or `ℂ`, every norm-closed real-convex subset of
`StrongDual 𝕜 E` has weak-star closed image in `WeakDual 𝕜 E`. -/
theorem isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual_of_convex
    (hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    {s : Set (StrongDual 𝕜 E)} (hs_conv : Convex ℝ s) (hs_closed : IsClosed s) :
    IsClosed (StrongDual.toWeakDual '' s) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro φ hφ
  let f : StrongDual 𝕜 E := WeakDual.toStrongDual φ
  have hf : f ∉ s := fun hfs ↦ hφ ⟨f, hfs, WeakDual.toWeakDual_toStrongDual φ⟩
  let : LocallyConvexSpace ℝ (StrongDual 𝕜 E) := NormedSpace.toLocallyConvexSpace' 𝕜
  obtain ⟨Φ, u, hs_lt, hlt_f⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    hs_conv hs_closed hf
  obtain ⟨x, hx⟩ := hsurj Φ
  refine ⟨{ψ : WeakDual 𝕜 E | u < RCLike.re (ψ x)}, ?_, ?_, ?_⟩
  · rintro ψ hψ ⟨g, hgs, rfl⟩
    have hlt := hs_lt g hgs
    have hgx : Φ g = g x := by
      rw [← hx, inclusionInDoubleDual]
      rfl
    have hψ_lt : RCLike.re ((StrongDual.toWeakDual g) x) < u := by
      simpa only [StrongDual.toWeakDual_apply, hgx] using hlt
    exact (hψ_lt.trans hψ).false
  · exact isOpen_lt continuous_const
      (RCLike.continuous_re.comp (WeakDual.continuous_eval continuous_id x))
  · have hfx : Φ f = f x := by
      rw [← hx, inclusionInDoubleDual]
      rfl
    simpa only [Set.mem_ofPred_eq, hfx, f, WeakDual.toStrongDual_apply] using hlt_f

/-- On a reflexive normed space over `ℝ` or `ℂ`, every norm-closed linear subspace of
`StrongDual 𝕜 E` has weak-star closed image in `WeakDual 𝕜 E`. -/
theorem isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual
    (hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    (G : Submodule 𝕜 (StrongDual 𝕜 E)) (hG : IsClosed (G : Set (StrongDual 𝕜 E))) :
    IsClosed (StrongDual.toWeakDual '' (G : Set (StrongDual 𝕜 E))) :=
  isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual_of_convex hsurj
    (G.restrictScalars ℝ).convex hG

/-- Submodule-map formulation of
`NormedSpace.isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual`. -/
theorem isClosed_map_toWeakDual_of_surjective_inclusionInDoubleDual
    (hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    (G : Submodule 𝕜 (StrongDual 𝕜 E)) (hG : IsClosed (G : Set (StrongDual 𝕜 E))) :
    IsClosed ((G.map StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) :
      Set (WeakDual 𝕜 E)) := by
  simpa only [coe_map_toWeakDual] using
    isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual hsurj G hG

/-- On a reflexive normed space over `ℝ` or `ℂ`, a linear subspace of `StrongDual 𝕜 E` is
weak-star closed if and only if it is norm-closed. -/
theorem isClosed_toWeakDual_image_iff_of_surjective_inclusionInDoubleDual
    (hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    (G : Submodule 𝕜 (StrongDual 𝕜 E)) :
    IsClosed (StrongDual.toWeakDual '' (G : Set (StrongDual 𝕜 E))) ↔
      IsClosed (G : Set (StrongDual 𝕜 E)) :=
  ⟨isClosed_of_isClosed_toWeakDual_image,
    isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual hsurj G⟩

/-- Submodule-map formulation of
`NormedSpace.isClosed_toWeakDual_image_iff_of_surjective_inclusionInDoubleDual`. -/
theorem isClosed_map_toWeakDual_iff_of_surjective_inclusionInDoubleDual
    (hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    (G : Submodule 𝕜 (StrongDual 𝕜 E)) :
    IsClosed ((G.map StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) :
      Set (WeakDual 𝕜 E)) ↔ IsClosed (G : Set (StrongDual 𝕜 E)) := by
  simpa only [coe_map_toWeakDual] using
    isClosed_toWeakDual_image_iff_of_surjective_inclusionInDoubleDual hsurj G

end ReflexiveToWeakStar

/-! ### 3. Weak-star continuity from weak-star closedness of kernels -/

section KernelContinuity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If a continuous linear functional `Φ : StrongDual 𝕜 (StrongDual 𝕜 E)` has weak-star closed
kernel in `WeakDual 𝕜 E`, then `Φ ∘ StrongDual.toWeakDual.symm` is continuous on `WeakDual 𝕜 E`. -/
theorem continuous_toWeakDual_symm_of_isClosed_ker
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E))
    (hker : IsClosed (StrongDual.toWeakDual ''
      (LinearMap.ker (Φ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) : Set (StrongDual 𝕜 E)))) :
    Continuous (fun f : WeakDual 𝕜 E ↦ Φ (StrongDual.toWeakDual.symm f)) := by
  by_cases hΦ : Φ = 0
  · subst hΦ
    simpa only [zero_apply] using continuous_const
  · obtain ⟨f₁, hf₁⟩ : ∃ f₁ : StrongDual 𝕜 E, Φ f₁ ≠ 0 := by
      by_contra h
      push Not at h
      exact hΦ (ContinuousLinearMap.ext h)
    let f₀ : StrongDual 𝕜 E := (Φ f₁)⁻¹ • f₁
    have hf₀ : Φ f₀ = 1 := by
      simp only [f₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hf₁]
    have hmem_compl : StrongDual.toWeakDual f₀ ∈
        (StrongDual.toWeakDual ''
          (LinearMap.ker (Φ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) : Set (StrongDual 𝕜 E)))ᶜ := by
      rintro ⟨g, hg, hgf⟩
      have hgeq : g = f₀ := StrongDual.toWeakDual.injective hgf
      rw [hgeq, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hf₀] at hg
      exact one_ne_zero hg
    have hnhds : (StrongDual.toWeakDual ''
        (LinearMap.ker (Φ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) : Set (StrongDual 𝕜 E)))ᶜ ∈
        𝓝 (StrongDual.toWeakDual f₀) :=
      hker.isOpen_compl.mem_nhds hmem_compl
    obtain ⟨s, r, hr, hball⟩ := (WeakDual.withSeminorms 𝕜 E).mem_nhds_iff _ _ |>.mp hnhds
    let ψ : WeakDual 𝕜 E →ₗ[𝕜] 𝕜 :=
      Φ.toLinearMap.comp StrongDual.toWeakDual.symm.toLinearMap
    let p : Seminorm 𝕜 (WeakDual 𝕜 E) := s.sup (WeakDual.seminormFamily 𝕜 E)
    let C : ℝ≥0 := Real.toNNReal r⁻¹
    have hC : (C : ℝ) = r⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hr.le)
    have hbound : (normSeminorm 𝕜 𝕜).comp ψ ≤ C • p := by
      intro h
      change ‖ψ h‖ ≤ (C : ℝ) * p h
      rw [hC]
      by_cases hψh : ψ h = 0
      · rw [hψh, norm_zero]
        exact mul_nonneg (inv_nonneg.2 hr.le) (apply_nonneg p h)
      · let g : StrongDual 𝕜 E := f₀ - (ψ h)⁻¹ • StrongDual.toWeakDual.symm h
        have hg_ker : g ∈ LinearMap.ker (Φ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
          have hψ_eq : Φ (StrongDual.toWeakDual.symm h) = ψ h := rfl
          rw [map_sub, hf₀, map_smul, hψ_eq, smul_eq_mul, inv_mul_cancel₀ hψh, sub_self]
        have hg_not : StrongDual.toWeakDual g ∉ p.ball (StrongDual.toWeakDual f₀) r := fun hb ↦
          hball hb ⟨g, hg_ker, rfl⟩
        rw [Seminorm.mem_ball, not_lt] at hg_not
        have hdiff : StrongDual.toWeakDual g - StrongDual.toWeakDual f₀ = -((ψ h)⁻¹ • h) := by
          simp only [g, map_sub, map_smul, LinearEquiv.apply_symm_apply, sub_sub_cancel_left]
        rw [hdiff, map_neg_eq_map, map_smul_eq_mul, norm_inv] at hg_not
        have hnorm_pos : 0 < ‖ψ h‖ := norm_pos_iff.mpr hψh
        have hmul : r * ‖ψ h‖ ≤ p h := by
          calc
            r * ‖ψ h‖ ≤ (‖ψ h‖⁻¹ * p h) * ‖ψ h‖ := mul_le_mul_of_nonneg_right hg_not hnorm_pos.le
            _ = p h := by rw [mul_assoc, mul_comm (p h) ‖ψ h‖, ← mul_assoc,
              inv_mul_cancel₀ hnorm_pos.ne', one_mul]
        rw [le_inv_mul_iff₀ hr]
        exact hmul
    exact (WeakDual.withSeminorms 𝕜 E).continuous_normedSpace_rng 𝕜 ψ ⟨s, C, hbound⟩

/-- Submodule-map formulation of `NormedSpace.continuous_toWeakDual_symm_of_isClosed_ker`. -/
theorem continuous_toWeakDual_symm_of_isClosed_map_ker
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E))
    (hker : IsClosed (((LinearMap.ker (Φ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜)).map
      StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) :
      Set (WeakDual 𝕜 E))) :
    Continuous (fun f : WeakDual 𝕜 E ↦ Φ (StrongDual.toWeakDual.symm f)) :=
  continuous_toWeakDual_symm_of_isClosed_ker Φ (by simpa only [coe_map_toWeakDual] using hker)

end KernelContinuity

/-! ### 4. Weak-star closed dual subspaces characterize reflexive Banach spaces -/

section Characterization

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If every norm-closed linear subspace of `StrongDual 𝕜 E` has weak-star closed image in
`WeakDual 𝕜 E`, then `inclusionInDoubleDual 𝕜 E` is surjective. -/
theorem surjective_inclusionInDoubleDual_of_forall_isClosed_toWeakDual
    (hclosed : ∀ G : Submodule 𝕜 (StrongDual 𝕜 E),
      IsClosed (G : Set (StrongDual 𝕜 E)) →
      IsClosed (StrongDual.toWeakDual '' (G : Set (StrongDual 𝕜 E)))) :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  intro Φ
  have hker_closed : IsClosed
      (LinearMap.ker (Φ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) : Set (StrongDual 𝕜 E)) := by
    have hker_eq : (LinearMap.ker (Φ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) : Set (StrongDual 𝕜 E)) =
        Φ ⁻¹' {(0 : 𝕜)} := by
      ext f
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        Set.mem_preimage, Set.mem_singleton_iff]
    rw [hker_eq]
    exact isClosed_singleton.preimage Φ.continuous
  have hcont : Continuous (fun f : WeakDual 𝕜 E ↦ Φ (StrongDual.toWeakDual.symm f)) :=
    continuous_toWeakDual_symm_of_isClosed_ker Φ (hclosed _ hker_closed)
  let l : StrongDual 𝕜 (WeakDual 𝕜 E) :=
    { toLinearMap := Φ.toLinearMap.comp StrongDual.toWeakDual.symm.toLinearMap
      cont := hcont }
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply l
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfx := hx (StrongDual.toWeakDual f)
  simpa only [l, ContinuousLinearMap.coe_mk', LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_toLinearMap,
    StrongDual.symm_toWeakDual, StrongDual.toStrongDual_toWeakDual,
    StrongDual.toWeakDual_apply, dual_def] using hfx.symm

/-- A normed space `E` over `ℝ` or `ℂ` has surjective canonical bidual embedding
`inclusionInDoubleDual 𝕜 E` if and only if every norm-closed linear subspace of `StrongDual 𝕜 E`
has weak-star closed image in `WeakDual 𝕜 E`. -/
theorem surjective_inclusionInDoubleDual_iff_forall_isClosed_toWeakDual :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) ↔
      ∀ G : Submodule 𝕜 (StrongDual 𝕜 E),
        IsClosed (G : Set (StrongDual 𝕜 E)) →
        IsClosed (StrongDual.toWeakDual '' (G : Set (StrongDual 𝕜 E))) :=
  ⟨isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual,
    surjective_inclusionInDoubleDual_of_forall_isClosed_toWeakDual⟩

/-- Submodule-map formulation of
`NormedSpace.surjective_inclusionInDoubleDual_iff_forall_isClosed_toWeakDual`. -/
theorem surjective_inclusionInDoubleDual_iff_forall_isClosed_map_toWeakDual :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) ↔
      ∀ G : Submodule 𝕜 (StrongDual 𝕜 E),
        IsClosed (G : Set (StrongDual 𝕜 E)) →
        IsClosed ((G.map StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) :
          Set (WeakDual 𝕜 E)) := by
  simp only [coe_map_toWeakDual]
  exact surjective_inclusionInDoubleDual_iff_forall_isClosed_toWeakDual

/-- A normed space `E` over `ℝ` or `ℂ` is a reflexive Banach space (`CompleteSpace E` and
`Function.Surjective (inclusionInDoubleDual 𝕜 E)`) if and only if every norm-closed linear
subspace of `StrongDual 𝕜 E` has weak-star closed image in `WeakDual 𝕜 E`. -/
theorem reflexive_banach_iff_forall_isClosed_toWeakDual :
    (CompleteSpace E ∧ Function.Surjective (inclusionInDoubleDual 𝕜 E)) ↔
      ∀ G : Submodule 𝕜 (StrongDual 𝕜 E),
        IsClosed (G : Set (StrongDual 𝕜 E)) →
        IsClosed (StrongDual.toWeakDual '' (G : Set (StrongDual 𝕜 E))) := by
  constructor
  · rintro ⟨_, hsurj⟩
    exact isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual hsurj
  · intro hclosed
    have hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 E) :=
      surjective_inclusionInDoubleDual_of_forall_isClosed_toWeakDual hclosed
    exact ⟨TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hsurj, hsurj⟩

/-- Submodule-map formulation of `NormedSpace.reflexive_banach_iff_forall_isClosed_toWeakDual`. -/
theorem reflexive_banach_iff_forall_isClosed_map_toWeakDual :
    (CompleteSpace E ∧ Function.Surjective (inclusionInDoubleDual 𝕜 E)) ↔
      ∀ G : Submodule 𝕜 (StrongDual 𝕜 E),
        IsClosed (G : Set (StrongDual 𝕜 E)) →
        IsClosed ((G.map StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 E)) :
          Set (WeakDual 𝕜 E)) := by
  simp only [coe_map_toWeakDual]
  exact reflexive_banach_iff_forall_isClosed_toWeakDual

end Characterization

/-! ### 5. Concrete witnesses -/

section Witnesses

/-- Positive finite-dimensional complex witness: on `EuclideanSpace ℂ (Fin 2)`, every norm-closed
subspace of `StrongDual ℂ (EuclideanSpace ℂ (Fin 2))` is weak-star closed. -/
theorem isClosed_toWeakDual_image_of_isClosed_euclidean_complex_fin_two
    (G : Submodule ℂ (StrongDual ℂ (EuclideanSpace ℂ (Fin 2))))
    (hG : IsClosed (G : Set (StrongDual ℂ (EuclideanSpace ℂ (Fin 2))))) :
    IsClosed (StrongDual.toWeakDual ''
      (G : Set (StrongDual ℂ (EuclideanSpace ℂ (Fin 2))))) :=
  isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual
    (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
      (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2))) G hG

/-- Positive infinite-dimensional reflexive witness: on `ℓ²(ℕ; ℝ)`, every norm-closed subspace of
`StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` is weak-star closed. -/
theorem isClosed_toWeakDual_image_of_isClosed_lp_two_nat
    (G : Submodule ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))
    (hG : IsClosed (G : Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))) :
    IsClosed (StrongDual.toWeakDual ''
      (G : Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))) :=
  isClosed_toWeakDual_image_of_surjective_inclusionInDoubleDual
    (lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := ℕ) (p := 2)
      (by norm_num) (by norm_num)) G hG

/-- Negative complete non-reflexive witness: on `ℓ¹(ℕ; ℝ)`, there exists a norm-closed subspace
of `StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)` whose weak-star image is not closed. -/
theorem exists_isClosed_not_isClosed_toWeakDual_lp_one_nat :
    ∃ G : Submodule ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)),
      IsClosed (G : Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))) ∧
      ¬ IsClosed (StrongDual.toWeakDual ''
        (G : Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)))) := by
  have hnot := lp.not_surjective_inclusionInDoubleDual_one (𝕜 := ℝ) (ι := ℕ)
  rw [surjective_inclusionInDoubleDual_iff_forall_isClosed_toWeakDual] at hnot
  push Not at hnot
  exact hnot

/-- The finitely supported coordinate span in `ℓ²(ℕ; ℝ)` is dense in `ℓ²(ℕ; ℝ)`. -/
theorem dense_span_lp_two_single :
    Dense ((Submodule.span ℝ
      (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))) :
      Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  let S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    Submodule.span ℝ (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))
  intro y
  refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) y) ?_
  refine Eventually.of_forall fun s ↦ S.sum_mem fun n _ ↦ ?_
  have hsingle :
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (y n) =
        y n • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
    ext m
    by_cases hm : m = n
    · subst hm
      simp [lp.single_apply]
    · simp [hm]
  rw [hsingle]
  exact S.smul_mem _ (Submodule.subset_span ⟨n, rfl⟩)

/-- The finitely supported coordinate span in `ℓ²(ℕ; ℝ)` is a proper submodule. -/
theorem ne_top_span_lp_two_single :
    Submodule.span ℝ
      (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))) ≠ ⊤ := by
  intro htop
  let S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    Submodule.span ℝ (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))
  have hy_memℓp : Memℓp (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) 2 :=
    Memℓp.of_norm_le_geometric (C := 1) (r := 2⁻¹) (by norm_num) (by norm_num)
      (fun n ↦ by simp) (by norm_num)
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n, hy_memℓp⟩
  have hy_mem : y ∈ S := by
    rw [show S = ⊤ from htop]
    trivial
  have hfin : ∀ x ∈ S, ∃ N : ℕ, ∀ n ≥ N, x n = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      exact lp.single_apply_ne _ _ _ (by omega)
    · exact ⟨0, fun _ _ ↦ rfl⟩
    · rintro u v _ _ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      simp [hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]
    · rintro c u _ ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      simp [hN n hn]
  obtain ⟨N, hN⟩ := hfin y hy_mem
  have hzero : y N = 0 := hN N le_rfl
  have hpos : 0 < y N := by
    change 0 < (2⁻¹ : ℝ) ^ N
    positivity
  linarith

/-- The dense proper subspace of finitely supported sequences in `ℓ²(ℕ; ℝ)` is not complete. -/
theorem not_completeSpace_span_lp_two_single :
    ¬ CompleteSpace (Submodule.span ℝ
      (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))) := by
  intro hcomp
  let S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    Submodule.span ℝ (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))
  have hS_closed : IsClosed (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    (completeSpace_coe_iff_isComplete.mp hcomp).isClosed
  have hS_univ : (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = Set.univ := by
    rw [← hS_closed.closure_eq, dense_span_lp_two_single.closure_eq]
  exact ne_top_span_lp_two_single (SetLike.ext' (by simpa using hS_univ))

/-- Negative incomplete witness: on the incomplete dense subspace of finitely supported sequences
in `ℓ²(ℕ; ℝ)`, there exists a norm-closed subspace of its strong dual whose weak-star image is
not closed. -/
theorem exists_isClosed_not_isClosed_toWeakDual_span_lp_two_single :
    ∃ G : Submodule ℝ (StrongDual ℝ
      (Submodule.span ℝ
        (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))))),
      IsClosed (G : Set (StrongDual ℝ
        (Submodule.span ℝ
          (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))))) ∧
      ¬ IsClosed (StrongDual.toWeakDual '' (G : Set (StrongDual ℝ
        (Submodule.span ℝ
          (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))))))) := by
  have hnot : ¬ (CompleteSpace
      (Submodule.span ℝ
        (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))) ∧
      Function.Surjective (inclusionInDoubleDual ℝ
        (Submodule.span ℝ
          (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)))))) :=
    fun ⟨hcomp, _⟩ ↦ not_completeSpace_span_lp_two_single hcomp
  rw [reflexive_banach_iff_forall_isClosed_toWeakDual] at hnot
  push Not at hnot
  exact hnot

end Witnesses

end NormedSpace
