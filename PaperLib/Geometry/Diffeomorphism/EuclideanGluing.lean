/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph

import PaperLib.Analysis.Matrix.LinearPerturbation
import PaperLib.Topology.Covering.ProperHomeomorph
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Euclidean Diffeomorphism Gluing: Linearization, `GL(n)^+` Connection, and Point Rearrangement

This module develops three gluing and isotopy constructions on `EuclideanSpace ℝ (Fin n)`:

1. **Linearization and Inverse-Linearization of `C^k` Diffeomorphisms**:
   Using Neumann-series derivative stability (`PaperLib.Analysis.Matrix.LinearPerturbation`)
   and Munkres' ball/sphere criterion (`PaperLib.Topology.Covering.ProperHomeomorph`), any
   `C^k` (`1 ≤ k`) diffeomorphism `Φ` on open `U ⊆ ℝⁿ` glues on small balls `ball x₀ r ⋐ U` to
   its affine approximation (`EuclideanSpace.exists_linearization_and_inverse_linearization`).
2. **Connecting `GL(n)^+` Linear Automorphisms by `C^∞` Diffeomorphisms**:
   Factoring `A ∈ GL(n)^+` into small perturbations of `id` and composing with radial scaling
   flows yields `C^∞` diffeomorphisms matching `A` near `0` and `id` outside `ball 0 r`,
   and matching `A₁` on `ball 0 (θ * r)` and `A₂` outside `ball 0 r` when
   `closure (A₁ '' ball 0 (θ * r)) ⊆ A₂ '' ball 0 r`.
3. **Rearranging Finite Point Sets by Compactly Supported Translations**:
   For `n ≥ 2`, removing a finite set from open connected `Ω` preserves path-connectedness
   (`IsOpen.isPathConnected_sdiff_of_finite`); integrating compactly supported smooth vector fields
   along PL paths translates small balls around `p i` onto balls around `q i`, whereas
   swapping `-e₀` and `e₀` fails for `n = 1`.

## Main declarations

- `EuclideanSpace.isOpen_image_of_contDiffOn`, `EuclideanSpace.diffeomorphOfContDiffOn`: open
  image and bundled `C^k` open-submanifold diffeomorphism `U ≃ₘ^k (f '' U)`.
- `EuclideanSpace.exists_linearization_and_inverse_linearization`: `C^k` linearization (`H₁`)
  and inverse-linearization (`H₂`) gluing on `U`.
- `EuclideanSpace.exists_diffeomorph_eq_cle_ball_eq_id_of_det_pos`: `C^∞` diffeomorphism matching
  `A ∈ GL(n)^+` on `ball 0 ρ` and `id` outside `ball 0 r`.
- `EuclideanSpace.exists_diffeomorph_radial_smul`: smooth radial rescaling diffeomorphism.
- `EuclideanSpace.closure_image_ball_subset_image_ball_iff_opNorm_lt`,
  `EuclideanSpace.exists_diffeomorph_eq_cle_ball_eq_cle_of_det_pos`,
  `EuclideanSpace.exists_diffeomorph_eq_cle_ball_eq_cle_of_opNorm_lt`: `GL(n)^+` pair gluing.
- `IsOpen.isPathConnected_sdiff_of_finite`,
  `EuclideanSpace.exists_diffeomorph_translate_ball_of_isConnected`,
  `EuclideanSpace.exists_diffeomorph_rearrange_points`,
  `EuclideanSpace.not_exists_diffeomorph_rearrange_points_fin_one`: finite-set rearrangement and
  `n = 1` counterexample.

## References

* Paweł Goldstein, Zofia Grochulska, Piotr Hajłasz, *Constructing diffeomorphisms and
  homeomorphisms with prescribed derivative*, arXiv:2312.13078 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold NNReal

/-! ### 1. Open-Set `C^k` Diffeomorphisms and Linearization Gluing -/

namespace EuclideanSpace

section Linearization

/-- The image of an open subset `U ⊆ EuclideanSpace ℝ (Fin n)` under an injective `C^k` map is
open (by invariance of domain). -/
theorem isOpen_image_of_contDiffOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {k : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffOn ℝ k f U) (hinj : InjOn f U) :
    IsOpen (f '' U) :=
  _root_.IsOpen.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin n)) hU hf.continuousOn hinj rfl

private lemma isLocalHomeomorph_domRestrict_of_contDiffOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {k : ℕ∞} (hk : 1 ≤ k)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ k f U)
    (hinv : ∀ x ∈ U, (fderiv ℝ f x).IsInvertible) :
    IsLocalHomeomorph (U.domRestrict f) := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by
    intro h; have : (1 : WithTop ℕ∞) ≤ 0 := h ▸ (by exact_mod_cast hk); norm_num at this
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro ⟨x, hx⟩
  obtain ⟨e, he⟩ := hinv x hx
  have hfAt : ContDiffAt ℝ k f x := hf.contDiffAt (hU.mem_nhds hx)
  have hf' : HasFDerivAt f (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x :=
    he ▸ (hfAt.differentiableAt hk0).hasFDerivAt
  let φ := hfAt.toOpenPartialHomeomorph f hf' hk0
  let s : Set U := Subtype.val ⁻¹' (U ∩ φ.source)
  refine ⟨s, ((hU.inter φ.open_source).preimage continuous_subtypeVal).mem_nhds
    ⟨hx, hfAt.mem_toOpenPartialHomeomorph_source hf' hk0⟩, ?_⟩
  let e_sub : s ≃ₜ ↥(U ∩ φ.source) :=
    { toFun := fun a ↦ ⟨a.val.val, a.property⟩
      invFun := fun a ↦ ⟨⟨a.val, a.property.1⟩, a.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  exact (_root_.IsOpen.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
    (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n)) (hU.inter φ.open_source)
    (hf.continuousOn.mono inter_subset_left)
    (fun _ ha _ hb hab ↦ φ.injOn ha.2 hb.2 hab) rfl).comp e_sub.isOpenEmbedding

private lemma opNorm_smulRight_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (v : F) :
    ‖c.smulRight v‖ ≤ ‖c‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg v))
    fun x ↦ ?_
  calc ‖(c.smulRight v) x‖ = |c x| * ‖v‖ := by
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    _ ≤ (‖c‖ * ‖x‖) * ‖v‖ := by
        gcongr; simpa only [Real.norm_eq_abs] using c.le_opNorm x
    _ = (‖c‖ * ‖v‖) * ‖x‖ := by ring

/-- Every injective `C^k` map `f : E → E` on an open subset `U ⊆ EuclideanSpace ℝ (Fin n)`
with everywhere invertible derivative on `U` induces a bundled `C^k` diffeomorphism between the open
submanifolds `U` and `f '' U`. -/
def diffeomorphOfContDiffOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {k : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffOn ℝ k f U) (hinj : InjOn f U)
    (hinv : ∀ x ∈ U, (fderiv ℝ f x).IsInvertible) :
    ↥(⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ≃ₘ^k⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      ↥(⟨f '' U, isOpen_image_of_contDiffOn hU hf hinj⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) := by
  classical
  have hopen_img : IsOpen (f '' U) := isOpen_image_of_contDiffOn hU hf hinj
  have hloc : IsOpenEmbedding (U.domRestrict f) :=
    _root_.IsOpen.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n)) hU hf.continuousOn hinj rfl
  let e : ↥U ≃ₜ ↥(f '' U) :=
    hloc.toHomeomorph.trans (Homeomorph.setCongr (by rw [range_domRestrict]))
  let invFun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ if hy : y ∈ f '' U then (e.symm ⟨y, hy⟩ : EuclideanSpace ℝ (Fin n)) else 0
  let ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    { toFun := f, invFun := invFun, source := U, target := f '' U
      map_source' := fun x hx ↦ ⟨x, hx, rfl⟩
      map_target' := fun y hy ↦ by simp only [invFun, hy, ↓reduceDIte]; exact
          (e.symm ⟨y, hy⟩).property
      left_inv' := fun x hx ↦ by
        have hfx : f x ∈ f '' U := ⟨x, hx, rfl⟩
        simp only [invFun, hfx, ↓reduceDIte]; exact congrArg Subtype.val (e.left_inv ⟨x, hx⟩)
      right_inv' := fun y hy ↦ by
        simp only [invFun, hy, ↓reduceDIte]; exact congrArg Subtype.val (e.right_inv ⟨y, hy⟩)
      open_source := hU, open_target := hopen_img, continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        convert continuous_subtypeVal.comp e.symm.continuous using 1
        ext ⟨y, hy⟩; dsimp [invFun]; split_ifs; rfl }
  have hinv_smooth : ContDiffOn ℝ k ψ.symm (f '' U) :=
    ψ.contDiffOn_symm_of_isInvertible_fderiv hf hinv
  refine
    { toEquiv := ψ.toHomeomorphSourceTarget.toEquiv
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := (k : WithTop ℕ∞))
        (⟨f '' U, hopen_img⟩ : TopologicalSpace.Opens _) _).1
        (hf.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property)
      contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := (k : WithTop ℕ∞))
        (⟨U, hU⟩ : TopologicalSpace.Opens _) _).1
        (hinv_smooth.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun y ↦ y.property) }

@[simp]
theorem diffeomorphOfContDiffOn_apply_coe {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {k : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffOn ℝ k f U) (hinj : InjOn f U)
    (hinv : ∀ x ∈ U, (fderiv ℝ f x).IsInvertible)
    (x : ↥(⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))) :
    ((diffeomorphOfContDiffOn hU hf hinj hinv x : EuclideanSpace ℝ (Fin n))) = f x := by
  unfold diffeomorphOfContDiffOn; rfl

private lemma ball_image_eq_connectedComponentIn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ∞}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiffOn ℝ k Φ U)
    (hΦ_inj : InjOn Φ U) {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hcU : closedBall c r ⊆ U) :
    Φ '' ball c r = connectedComponentIn (Φ '' sphere c r)ᶜ (Φ c) := by
  classical
  have hbU : ball c r ⊆ U := ball_subset_closedBall.trans hcU
  have hsU : sphere c r ⊆ U := sphere_subset_closedBall.trans hcU
  have hD_open : IsOpen (Φ '' ball c r) :=
    isOpen_image_of_contDiffOn isOpen_ball (hΦ.mono hbU) (hΦ_inj.mono hbU)
  have hD_conn : IsPreconnected (Φ '' ball c r) :=
    (convex_ball c r).isPreconnected.image Φ (hΦ.continuousOn.mono hbU)
  have hcb_comp : IsCompact (Φ '' closedBall c r) :=
    (isCompact_closedBall c r).image_of_continuousOn (hΦ.continuousOn.mono hcU)
  have hD_disj : Disjoint (Φ '' ball c r) (Φ '' sphere c r) := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact sphere_disjoint_ball.notMem_of_mem_left hy ((hΦ_inj (hbU hx) (hsU hy) hxy.symm) ▸ hx)
  have hcl : closure (Φ '' ball c r) ∩ (Φ '' sphere c r)ᶜ = Φ '' ball c r := by
    refine Subset.antisymm (fun y ⟨hy_cl, hy_ns⟩ ↦ ?_)
      (subset_inter subset_closure fun y hyD hyS ↦ hD_disj.notMem_of_mem_left hyD hyS)
    obtain ⟨x, hx_cb, rfl⟩ :=
      (closure_minimal (image_mono ball_subset_closedBall) hcb_comp.isClosed) hy_cl
    by_cases hxb : x ∈ ball c r
    · exact ⟨x, hxb, rfl⟩
    · exact (hy_ns ⟨x, by rw [← closedBall_sdiff_ball]; exact ⟨hx_cb, hxb⟩, rfl⟩).elim
  refine Subset.antisymm (hD_conn.subset_connectedComponentIn ⟨c, mem_ball_self hr, rfl⟩
    (fun y hyD hyS ↦ hD_disj.notMem_of_mem_left hyD hyS)) ?_
  have hsub : connectedComponentIn (Φ '' sphere c r)ᶜ (Φ c) ⊆
      (Φ '' ball c r) ∪ (closure (Φ '' ball c r))ᶜ := fun z hz ↦
    if hzcl : z ∈ closure (Φ '' ball c r) then
      Or.inl (hcl ▸ ⟨hzcl, connectedComponentIn_subset _ _ hz⟩)
    else Or.inr hzcl
  exact (isPreconnected_connectedComponentIn.subset_left_of_subset_union hD_open
    isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.mpr subset_closure) hsub)
    ⟨Φ c, mem_connectedComponentIn fun hcS ↦
      hD_disj.notMem_of_mem_left ⟨c, mem_ball_self hr, rfl⟩ hcS, ⟨c, mem_ball_self hr, rfl⟩⟩

private lemma simplyConnected_filledHull_sphere_of_open_diffeo {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ∞}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiffOn ℝ k Φ U)
    (hΦ_inj : InjOn Φ U) {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hcU : closedBall c r ⊆ U) :
    Φ '' ball c r = TauCeti.filledHull (Φ '' sphere c r) \ Φ '' sphere c r ∧
      SimplyConnectedSpace ↥(TauCeti.filledHull (Φ '' sphere c r) \ Φ '' sphere c r) := by
  have hbU : ball c r ⊆ U := ball_subset_closedBall.trans hcU
  have hsU : sphere c r ⊆ U := sphere_subset_closedBall.trans hcU
  have hD_bdd : Bornology.IsBounded (Φ '' ball c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn
      (hΦ.continuousOn.mono hcU)).isBounded.subset (image_mono ball_subset_closedBall)
  have hD_comp := ball_image_eq_connectedComponentIn hΦ hΦ_inj hr hcU
  have hcont_sph : Continuous (fun x : sphere c r ↦ Φ x) :=
    (hΦ.continuousOn.mono hsU).comp_continuous continuous_subtypeVal fun x ↦ x.property
  have hinj_sph : Injective (fun x : sphere c r ↦ Φ x) := fun x y hxy ↦
    Subtype.ext (hΦ_inj (hsU x.property) (hsU y.property) hxy)
  have hrange_sph : range (fun x : sphere c r ↦ Φ x) = Φ '' sphere c r :=
    (image_eq_range Φ (sphere c r)).symm
  have hD_hull : Φ '' ball c r = TauCeti.filledHull (Φ '' sphere c r) \ Φ '' sphere c r := by
    rw [← hrange_sph]
    refine connectedComponentIn_compl_range_sphere_eq_filledHull_sdiff
      hr hcont_sph hinj_sph ?_ hD_bdd
    refine ⟨Φ c, ?_, hrange_sph ▸ hD_comp⟩
    rw [hrange_sph]; rintro ⟨x, hx, hxc⟩
    exact sphere_disjoint_ball.notMem_of_mem_left hx
      ((hΦ_inj (hsU hx) (hbU (mem_ball_self hr)) hxc) ▸ mem_ball_self hr)
  have hemb : IsOpenEmbedding ((ball c r).domRestrict Φ) :=
    _root_.IsOpen.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n)) isOpen_ball
      (hΦ.continuousOn.mono hbU) (hΦ_inj.mono hbU) rfl
  let e_ball : ball c r ≃ₜ ↥(Φ '' ball c r) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr (by rw [range_domRestrict]))
  have hsc_ball : SimplyConnectedSpace (ball c r) :=
    @SimplyConnectedSpace.ofContractible _ _
      ((convex_ball c r).contractibleSpace (nonempty_ball.2 hr))
  exact ⟨hD_hull, hD_hull ▸ @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ _ _ _ hsc_ball
    e_ball.symm.toHomotopyEquiv⟩

private lemma gluing_extension_of_closedBall_and_compl {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ∞} (hk : 1 ≤ k)
    {F H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : ContDiffOn ℝ k F U) (hF_inj : InjOn F U)
    (hH_cont : ContDiffOn ℝ k H U) (hH_inv : ∀ x ∈ U, (fderiv ℝ H x).IsInvertible)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hcU : closedBall c r ⊆ U)
    (hEq : EqOn H F (U \ ball c r)) :
    InjOn H U ∧ H '' U = F '' U := by
  have hbU : ball c r ⊆ U := ball_subset_closedBall.trans hcU
  have hsU : sphere c r ⊆ U := sphere_subset_closedBall.trans hcU
  have hs_sub : sphere c r ⊆ U \ ball c r := fun x hx ↦
    ⟨hsU hx, sphere_disjoint_ball.notMem_of_mem_left hx⟩
  obtain ⟨hF_hull, hSC⟩ := simplyConnected_filledHull_sphere_of_open_diffeo hF_cont hF_inj hr hcU
  have hs_eq : H '' sphere c r = F '' sphere c r := (hEq.mono hs_sub).image_eq
  have hSC_H : SimplyConnectedSpace ↥(TauCeti.filledHull (H '' sphere c r) \ H '' sphere c r) := by
    rw [hs_eq]; exact hSC
  have hH_loc : IsLocalHomeomorph ((ball c r).domRestrict H) :=
    isLocalHomeomorph_domRestrict_of_contDiffOn isOpen_ball hk (hH_cont.mono hbU)
      fun x hx ↦ hH_inv x (hbU hx)
  have hH_sph_inj : InjOn H (sphere c r) := (hF_inj.mono hsU).congr (hEq.mono hs_sub).symm
  have hH_ball_eq : H '' ball c r = F '' ball c r := by
    rw [image_ball_eq_filledHull_sdiff_of_isLocalHomeomorph_of_injOn_sphere hr
      (hH_cont.continuousOn.mono hcU) hH_sph_inj hH_loc, hs_eq, ← hF_hull]
  have hD_bdd : Bornology.IsBounded (F '' ball c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn
      (hF_cont.continuousOn.mono hcU)).isBounded.subset (image_mono ball_subset_closedBall)
  have hD_comp : ∃ y ∈ (H '' sphere c r)ᶜ,
      F '' ball c r = connectedComponentIn (H '' sphere c r)ᶜ y := by
    rw [hs_eq]; refine ⟨F c, ?_, ball_image_eq_connectedComponentIn hF_cont hF_inj hr hcU⟩
    rintro ⟨x, hx, hxc⟩
    exact sphere_disjoint_ball.notMem_of_mem_left hx
      ((hF_inj (hsU hx) (hbU (mem_ball_self hr)) hxc) ▸ mem_ball_self hr)
  have : SimplyConnectedSpace ↥(F '' ball c r) := by rw [hF_hull]; exact hSC
  have hH_cb_inj : InjOn H (closedBall c r) :=
    injOn_closedBall_of_isLocalHomeomorph_of_injOn_sphere hr (hH_cont.continuousOn.mono hcU)
      hH_sph_inj hH_loc hD_comp hD_bdd
  have hsplit : U = ball c r ∪ (U \ ball c r) := (union_sdiff_cancel hbU).symm
  refine ⟨?_, ?_⟩
  · rw [hsplit, injOn_union disjoint_sdiff_self_right]
    refine ⟨hH_cb_inj.mono ball_subset_closedBall, hF_inj.mono sdiff_subset |>.congr hEq.symm, ?_⟩
    rintro x hx y hy hxy
    have hHx : H x ∈ F '' ball c r := hH_ball_eq ▸ ⟨x, hx, rfl⟩
    have hHy : H y ∈ F '' (U \ ball c r) := by rw [hEq hy]; exact ⟨y, hy, rfl⟩
    obtain ⟨x', hx', hxx'⟩ := hHx; rw [hxy] at hxx'; obtain ⟨y', hy', hyy'⟩ := hHy
    exact hy'.2 ((hF_inj (hbU hx') hy'.1 (hxx'.trans hyy'.symm)) ▸ hx')
  · calc H '' U = H '' (ball c r ∪ (U \ ball c r)) := by rw [← hsplit]
      _ = H '' ball c r ∪ H '' (U \ ball c r) := image_union _ _ _
      _ = F '' ball c r ∪ F '' (U \ ball c r) := by rw [hH_ball_eq, hEq.image_eq]
      _ = F '' U := by rw [← image_union, ← hsplit]

private lemma gluing_blend_diffeo {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {k : ℕ∞} (hk : 1 ≤ k)
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ k F U) (hF_inj : InjOn F U) (hG : ContDiffOn ℝ k G U)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hF_inv_out : ∀ x ∈ U, (fderiv ℝ F x).IsInvertible)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r lam : ℝ} (hr_pos : 0 < r) (hlam : lam ∈ Set.Ioo 0 1)
    (hr_U : closedBall x₀ r ⊆ U) (hFG₀ : F x₀ = G x₀)
    {δ β : ℝ} (hδ_pos : 0 < δ) (hβ_pos : 0 < β)
    (hβ_eq : β = ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖⁻¹)
    (hδ_lt : 16 * δ ≤ (1 - lam) * β)
    (hF_fd : ∀ y ∈ closedBall x₀ r, ‖fderiv ℝ F y - (L : _ →L[ℝ] _)‖ ≤ δ)
    (hG_fd : ∀ y ∈ closedBall x₀ r, ‖fderiv ℝ G y - (L : _ →L[ℝ] _)‖ ≤ δ)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη_smooth : ContDiff ℝ ∞ η)
    (hη_range : range η ⊆ Set.Icc 0 1) (hη_one : EqOn η 1 (closedBall x₀ (lam * r)))
    (hη_supp : support η ⊆ ball x₀ r)
    (hη_lip : LipschitzWith (2 / (r * (1 - lam))).toNNReal η) :
    let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ F x + η x • (G x - F x)
    ContDiffOn ℝ k H U ∧ InjOn H U ∧ (∀ x ∈ U, (fderiv ℝ H x).IsInvertible) ∧
      H '' U = F '' U ∧ EqOn H G (closedBall x₀ (lam * r)) ∧ EqOn H F (U \ ball x₀ r) := by
  intro H
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by
    intro h; have : (1 : WithTop ℕ∞) ≤ 0 := h ▸ (by exact_mod_cast hk); norm_num at this
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hk_top : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : k ≤ ⊤)
  have hH_smooth : ContDiffOn ℝ k H U :=
    hF.add ((hη_smooth.of_le hk_top).contDiffOn.smul (hG.sub hF))
  have hrem_bound : ∀ x ∈ closedBall x₀ r, ‖G x - F x‖ ≤ 2 * δ * r := by
    intro x hx
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ G y - F y
    have hg_diff : ∀ y ∈ closedBall x₀ r, HasFDerivAt g (fderiv ℝ G y - fderiv ℝ F y) y :=
      fun y hy ↦ (((hG.differentiableOn hk0).differentiableAt
          (hU.mem_nhds (hr_U hy))).hasFDerivAt).sub
        (((hF.differentiableOn hk0).differentiableAt (hU.mem_nhds (hr_U hy))).hasFDerivAt)
    have hg_bound : ∀ y ∈ closedBall x₀ r, ‖fderiv ℝ G y - fderiv ℝ F y‖ ≤ 2 * δ := fun y hy ↦
      calc ‖fderiv ℝ G y - fderiv ℝ F y‖
          = ‖(fderiv ℝ G y - (L : _ →L[ℝ] _)) - (fderiv ℝ F y - (L : _ →L[ℝ] _))‖ := by
            congr 1; abel
        _ ≤ ‖fderiv ℝ G y - (L : _ →L[ℝ] _)‖ + ‖fderiv ℝ F y - (L : _ →L[ℝ] _)‖ := norm_sub_le _ _
        _ ≤ δ + δ := add_le_add (hG_fd y hy) (hF_fd y hy)
        _ = 2 * δ := by ring
    have hmv := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hg_diff y hy).hasFDerivWithinAt) hg_bound (mem_closedBall_self hr_pos.le) hx
    have hmv' : ‖G x - F x‖ ≤ (2 * δ) * ‖x - x₀‖ := by
      simpa [g, show g x₀ = 0 by simp [g, hFG₀], sub_zero] using hmv
    exact hmv'.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx) (by positivity))
  have hH_inv : ∀ x ∈ U, (fderiv ℝ H x).IsInvertible := by
    intro x hxU
    by_cases hx : x ∈ closedBall x₀ r
    · have hFx := ((hF.differentiableOn hk0).differentiableAt (hU.mem_nhds (hr_U hx))).hasFDerivAt
      have hGx := ((hG.differentiableOn hk0).differentiableAt (hU.mem_nhds (hr_U hx))).hasFDerivAt
      have hηx := (hη_smooth.differentiable (by simp) x).hasFDerivAt
      have hHx : HasFDerivAt H (fderiv ℝ F x + (η x • (fderiv ℝ G x - fderiv ℝ F x) +
          (fderiv ℝ η x).smulRight (G x - F x))) x := hFx.add (hηx.smul (hGx.sub hFx))
      have hη_abs : |η x| ≤ 1 := by
        have hm := hη_range (mem_range_self x); rw [abs_of_nonneg hm.1]; exact hm.2
      have hη_norm : ‖fderiv ℝ η x‖ ≤ 2 / (r * (1 - lam)) := by
        have hle := norm_fderiv_le_of_lipschitz ℝ hη_lip (x₀ := x)
        rwa [Real.coe_toNNReal _ (by positivity)] at hle
      have hterm_smul : ‖(fderiv ℝ η x).smulRight (G x - F x)‖ ≤ β / 4 := by
        calc ‖(fderiv ℝ η x).smulRight (G x - F x)‖
            ≤ ‖fderiv ℝ η x‖ * ‖G x - F x‖ := opNorm_smulRight_le _ _
          _ ≤ (2 / (r * (1 - lam))) * (2 * δ * r) :=
              mul_le_mul hη_norm (hrem_bound x hx) (norm_nonneg _) (by positivity)
          _ = 4 * δ / (1 - lam) := by field_simp [hr_pos.ne', h1lam_pos.ne']; ring
          _ ≤ β / 4 := (div_le_div_iff₀ h1lam_pos (by positivity : (0 : ℝ) < 4)).mpr (by linarith)
      have hδ_le : δ < β / 4 := by
        have : (1 - lam) * β < β := mul_lt_of_lt_one_left hβ_pos (by linarith [hlam.1]); linarith
      have hbound : ‖(L : _ →L[ℝ] _) - fderiv ℝ H x‖ <
          ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖⁻¹ := by
        rw [← hβ_eq, norm_sub_rev, hHx.fderiv]
        have heq : fderiv ℝ F x + (η x • (fderiv ℝ G x - fderiv ℝ F x) +
            (fderiv ℝ η x).smulRight (G x - F x)) - (L : _ →L[ℝ] _) =
            (fderiv ℝ F x - (L : _ →L[ℝ] _)) +
              η x • ((fderiv ℝ G x - (L : _ →L[ℝ] _)) - (fderiv ℝ F x - (L : _ →L[ℝ] _))) +
              (fderiv ℝ η x).smulRight (G x - F x) := by simp only [smul_sub]; abel
        rw [heq]
        calc ‖(fderiv ℝ F x - (L : _ →L[ℝ] _)) +
                η x • ((fderiv ℝ G x - (L : _ →L[ℝ] _)) - (fderiv ℝ F x - (L : _ →L[ℝ] _))) +
                (fderiv ℝ η x).smulRight (G x - F x)‖
            ≤ ‖fderiv ℝ F x - (L : _ →L[ℝ] _)‖ +
                |η x| * ‖(fderiv ℝ G x - (L : _ →L[ℝ] _)) - (fderiv ℝ F x - (L : _ →L[ℝ] _))‖ +
                ‖(fderiv ℝ η x).smulRight (G x - F x)‖ := by
              refine (norm_add_le _ _).trans (add_le_add
                ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) le_rfl)
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ δ + 1 * (δ + δ) + β / 4 := by
              gcongr
              · exact hF_fd x hx
              · exact (norm_sub_le _ _).trans (add_le_add (hG_fd x hx) (hF_fd x hx))
          _ < β := by linarith
      exact (ContinuousLinearMap.isInvertible_and_norm_inverse_le_of_norm_sub_lt L hbound).1
    · have hev : H =ᶠ[𝓝 x] F := Filter.eventually_of_mem
        ((hU.sdiff isClosed_closedBall).mem_nhds ⟨hxU, hx⟩) fun y hy ↦ by
        simp [H, notMem_support.mp fun h ↦ hy.2 (ball_subset_closedBall (hη_supp h))]
      rw [hev.fderiv_eq]; exact hF_inv_out x hxU
  have hH_eq_out : EqOn H F (U \ ball x₀ r) := fun x hx ↦ by
    simp [H, notMem_support.mp fun h ↦ hx.2 (hη_supp h)]
  obtain ⟨hH_inj, hH_img⟩ := gluing_extension_of_closedBall_and_compl hk hF hF_inj hH_smooth
    hH_inv hr_pos hr_U hH_eq_out
  exact ⟨hH_smooth, hH_inj, hH_inv, hH_img, fun x hx ↦ by simp [H, hη_one hx], hH_eq_out⟩

/-- **Linearization and inverse-linearization gluing (`C^k` diffeomorphism gluing)**:
given a `C^k` (`1 ≤ k`) diffeomorphism `Φ : E → E` on an open set
`U ⊆ E = EuclideanSpace ℝ (Fin n)`,
a point `x₀ ∈ U`, and a ratio `lam ∈ Set.Ioo 0 1`, there exists `r₀ > 0` with `closedBall x₀ r₀ ⊆ U`
such that for every `r ∈ Set.Ioc 0 r₀`, there exist `C^k` diffeomorphisms `H₁, H₂ : E → E` on `U`
onto `Φ '' U` and `(fun x ↦ Φ x₀ + fderiv ℝ Φ x₀ (x - x₀)) '' U` respectively such that:
- `H₁` equals `x ↦ Φ x₀ + fderiv ℝ Φ x₀ (x - x₀)` on `closedBall x₀ (lam * r)` and equals `Φ` on
  `U \ ball x₀ r`,
- `H₂` equals `Φ` on `closedBall x₀ (lam * r)` and equals `x ↦ Φ x₀ + fderiv ℝ Φ x₀ (x - x₀)` on
  `U \ ball x₀ r`. -/
theorem exists_linearization_and_inverse_linearization {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {k : ℕ∞} (hk : 1 ≤ k)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiffOn ℝ k Φ U)
    (hΦ_inj : InjOn Φ U) (hΦ_inv : ∀ x ∈ U, (fderiv ℝ Φ x).IsInvertible)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    ∃ r₀ > 0, closedBall x₀ r₀ ⊆ U ∧
      ∀ r ∈ Set.Ioc 0 r₀,
        ∃ H₁ H₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          (ContDiffOn ℝ k H₁ U ∧ InjOn H₁ U ∧ (∀ x ∈ U, (fderiv ℝ H₁ x).IsInvertible) ∧
            H₁ '' U = Φ '' U ∧
            EqOn H₁ (fun x ↦ Φ x₀ + fderiv ℝ Φ x₀ (x - x₀)) (closedBall x₀ (lam * r)) ∧
            EqOn H₁ Φ (U \ ball x₀ r)) ∧
          (ContDiffOn ℝ k H₂ U ∧ InjOn H₂ U ∧ (∀ x ∈ U, (fderiv ℝ H₂ x).IsInvertible) ∧
            H₂ '' U = (fun x ↦ Φ x₀ + fderiv ℝ Φ x₀ (x - x₀)) '' U ∧
            EqOn H₂ Φ (closedBall x₀ (lam * r)) ∧
            EqOn H₂ (fun x ↦ Φ x₀ + fderiv ℝ Φ x₀ (x - x₀)) (U \ ball x₀ r)) := by
  let S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Φ x₀ + fderiv ℝ Φ x₀ (x - x₀)
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnt
  · refine ⟨1, one_pos, fun x _ ↦ by rwa [Subsingleton.elim x x₀], fun r _ ↦ ?_⟩
    refine ⟨Φ, Φ, ⟨hΦ, hΦ_inj, hΦ_inv, rfl, fun x _ ↦ by simp [Subsingleton.elim x x₀],
      fun _ _ ↦ rfl⟩, ⟨hΦ, hΦ_inj, hΦ_inv, ?_, fun _ _ ↦ rfl, fun x _ ↦ by
        simp [Subsingleton.elim x x₀]⟩⟩
    ext y; rw [Subsingleton.elim y (Φ x₀)]
    exact ⟨fun _ ↦ ⟨x₀, hx₀, by simp⟩, fun _ ↦ ⟨x₀, hx₀, rfl⟩⟩
  · obtain ⟨L, hL⟩ := hΦ_inv x₀ hx₀
    have hLsymm_pos : 0 < ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n))‖ := by
      rw [norm_pos_iff]; obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
      intro h; exact hv (by simpa using congrArg (fun T : _ →L[ℝ] _ ↦ T (L v)) h)
    let β : ℝ := ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖⁻¹
    have hβ_pos : 0 < β := inv_pos.mpr hLsymm_pos
    have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
    let δ : ℝ := (1 - lam) * β / 16
    have hδ_pos : 0 < δ := by positivity
    have hcont_fderiv : ContinuousAt (fderiv ℝ Φ) x₀ :=
      (hΦ.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast hk)).continuousAt (hU.mem_nhds hx₀)
    obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
    obtain ⟨R₂, hR₂_pos, hR₂_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont_fderiv.tendsto.eventually (Metric.ball_mem_nhds (fderiv ℝ Φ x₀) hδ_pos))
    let R : ℝ := min R₁ R₂
    have hR_pos : 0 < R := lt_min hR₁_pos hR₂_pos
    let r₀ : ℝ := R / 2
    have hr₀_sub : closedBall x₀ r₀ ⊆ ball x₀ R := closedBall_subset_ball (half_lt_self hR_pos)
    have hr₀_U : closedBall x₀ r₀ ⊆ U :=
      hr₀_sub.trans ((ball_subset_ball (min_le_left _ _)).trans hR₁_sub)
    refine ⟨r₀, half_pos hR_pos, hr₀_U, fun r ⟨hr_pos, hr_le⟩ ↦ ?_⟩
    have hr_U : closedBall x₀ r ⊆ U := (closedBall_subset_closedBall hr_le).trans hr₀_U
    have hr_R : closedBall x₀ r ⊆ ball x₀ R := (closedBall_subset_closedBall hr_le).trans hr₀_sub
    have hK_lt : ((r - lam * r)⁻¹ : ℝ) < 2 / (r * (1 - lam)) := by
      rw [show r - lam * r = r * (1 - lam) by ring]
      have hpos : 0 < r * (1 - lam) := mul_pos hr_pos h1lam_pos
      exact (lt_div_iff₀ hpos).mpr (by rw [inv_mul_cancel₀ hpos.ne']; norm_num)
    let K_lip : ℝ≥0 := (2 / (r * (1 - lam))).toNNReal
    have hK_lip_coe : (K_lip : ℝ) = 2 / (r * (1 - lam)) := Real.coe_toNNReal _ (by positivity)
    obtain ⟨η, hη_smooth, hη_range, hη_one, hη_supp, hη_lip⟩ :=
      TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith x₀ (r := lam * r) (R := r)
        (mul_lt_of_lt_one_left hr_pos hlam.2) (hK_lip_coe ▸ hK_lt)
    have hS_smooth : ContDiff ℝ ∞ S :=
      contDiff_const.add ((fderiv ℝ Φ x₀).contDiff.comp (contDiff_id.sub contDiff_const))
    have hS_fderiv (x : EuclideanSpace ℝ (Fin n)) : HasFDerivAt S (fderiv ℝ Φ x₀) x := by
      rw [hasFDerivAt_iff_tendsto]
      have h0 : ∀ y, S y - S x - (fderiv ℝ Φ x₀) (y - x) = 0 := fun y ↦ by
        simp only [S, map_sub]; abel
      simp only [h0, norm_zero, mul_zero, tendsto_const_nhds]
    have hS_inj : Injective S := fun x y hxy ↦ by
      have h1 : L (x - x₀) = fderiv ℝ Φ x₀ (x - x₀) := congrArg (fun T : _ →L[ℝ] _ ↦ T (x - x₀)) hL
      have h2 : L (y - x₀) = fderiv ℝ Φ x₀ (y - x₀) := congrArg (fun T : _ →L[ℝ] _ ↦ T (y - x₀)) hL
      exact sub_left_inj.mp (L.injective (h1.trans ((add_left_cancel hxy).trans h2.symm)))
    have hS_inv (x : EuclideanSpace ℝ (Fin n)) : (fderiv ℝ S x).IsInvertible := by
      rw [(hS_fderiv x).fderiv]; exact hΦ_inv x₀ hx₀
    have hk_top : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : k ≤ ⊤)
    have hS_contDiffOn : ContDiffOn ℝ k S U := (hS_smooth.of_le hk_top).contDiffOn
    have hΦ_fd : ∀ y ∈ closedBall x₀ r, ‖fderiv ℝ Φ y - (L : _ →L[ℝ] _)‖ ≤ δ := fun y hy ↦ by
      rw [hL]
      exact (mem_ball_iff_norm.mp (hR₂_sub (ball_subset_ball (min_le_right _ _) (hr_R hy)))).le
    have hS_fd : ∀ y ∈ closedBall x₀ r, ‖fderiv ℝ S y - (L : _ →L[ℝ] _)‖ ≤ δ := fun y _ ↦ by
      rw [(hS_fderiv y).fderiv, hL, sub_self, norm_zero]; exact hδ_pos.le
    have hΦS₀ : Φ x₀ = S x₀ := by simp [S]
    exact ⟨_, _,
      gluing_blend_diffeo hU hk hΦ hΦ_inj hS_contDiffOn L hΦ_inv hr_pos hlam hr_U hΦS₀
        hδ_pos hβ_pos rfl (by simp only [δ]; linarith) hΦ_fd hS_fd hη_smooth hη_range hη_one
        hη_supp hη_lip,
      gluing_blend_diffeo hU hk hS_contDiffOn hS_inj.injOn hΦ L (fun x _ ↦ hS_inv x)
        hr_pos hlam hr_U hΦS₀.symm hδ_pos hβ_pos rfl (by simp only [δ]; linarith) hS_fd hΦ_fd
        hη_smooth hη_range hη_one hη_supp hη_lip⟩

end Linearization

/-! ### 2. Flows of Smooth Compactly Supported Vector Fields and `GL(n)^+` Connection -/

section GLPosConnection

private def flowOfLipschitzDiffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (hvs : ContDiff ℝ ∞ v)
    (t : ℝ) : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun := TauCeti.flowOfLipschitz v hv t
  invFun := TauCeti.flowOfLipschitz v hv (-t)
  left_inv x := by
    rw [← (TauCeti.flowOfLipschitz v hv).map_add, neg_add_cancel, Flow.map_zero_apply]
  right_inv x := by
    rw [← (TauCeti.flowOfLipschitz v hv).map_add, add_neg_cancel, Flow.map_zero_apply]
  contMDiff_toFun := contMDiff_iff_contDiff.2 <| contDiff_infty.2 fun m ↦
    (TauCeti.contDiff_flowOfLipschitz_apply m v hv
      (hvs.of_le (by exact_mod_cast le_top)) t).of_le (by exact_mod_cast Nat.le_succ m)
  contMDiff_invFun := contMDiff_iff_contDiff.2 <| contDiff_infty.2 fun m ↦
    (TauCeti.contDiff_flowOfLipschitz_apply m v hv
      (hvs.of_le (by exact_mod_cast le_top)) (-t)).of_le (by exact_mod_cast Nat.le_succ m)

private lemma exists_diffeomorph_eq_cle_ball_of_norm_sub_lt {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - 1‖ < 1 / 4)
    {r : ℝ} (hr : 0 < r) :
    ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
      (∀ x ∈ ball 0 (r / 2), H x = A x) ∧ (∀ x ∉ ball 0 r, H x = x) := by
  obtain ⟨η, hη_smooth, hη_range, hη_one, hη_supp, hη_lip⟩ :=
    TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith (0 : EuclideanSpace ℝ (Fin n))
      (r := 1 / 2) (R := 1) (K := 3) (by norm_num) (by norm_num)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ η (r⁻¹ • x) • L x
  have hu_out : ∀ x ∉ ball 0 r, η (r⁻¹ • x) = 0 := fun x hx ↦ notMem_support.mp fun h ↦ by
    have hmem := hη_supp h
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr] at hmem
    exact hx (mem_ball_zero_iff.mpr ((inv_mul_lt_one₀ hr).mp hmem))
  have hu_zero : ∀ x ∉ ball 0 r, u x = 0 := fun x hx ↦ by simp [u, hu_out x hx]
  have hu_dist : ∀ x y, ‖u x - u y‖ ≤ 4 * ‖L‖ * ‖x - y‖ := by
    have hstep : ∀ x y, x ∈ ball 0 r → ‖u x - u y‖ ≤ 4 * ‖L‖ * ‖x - y‖ := fun x y hx ↦ by
      have hsplit : u x - u y = (η (r⁻¹ • x) - η (r⁻¹ • y)) • L x + η (r⁻¹ • y) • L (x - y) := by
        simp only [u, map_sub]; module
      have hηy : |η (r⁻¹ • y)| ≤ 1 := by
        have hm := hη_range (mem_range_self (r⁻¹ • y)); rw [abs_of_nonneg hm.1]; exact hm.2
      have hdiff_η : |η (r⁻¹ • x) - η (r⁻¹ • y)| ≤ 3 * (r⁻¹ * ‖x - y‖) := by
        have hd := hη_lip.dist_le_mul (r⁻¹ • x) (r⁻¹ • y)
        rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hr] at hd
        exact_mod_cast hd
      have h1 : ‖(η (r⁻¹ • x) - η (r⁻¹ • y)) • L x‖ ≤ 3 * ‖L‖ * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |η (r⁻¹ • x) - η (r⁻¹ • y)| * ‖L x‖
            ≤ (3 * (r⁻¹ * ‖x - y‖)) * (‖L‖ * ‖x‖) :=
              mul_le_mul hdiff_η (L.le_opNorm x) (norm_nonneg _) (by positivity)
          _ ≤ (3 * (r⁻¹ * ‖x - y‖)) * (‖L‖ * r) := by gcongr; exact (mem_ball_zero_iff.mp hx).le
          _ = 3 * ‖L‖ * ‖x - y‖ := by field_simp [hr.ne']
      have h2 : ‖η (r⁻¹ • y) • L (x - y)‖ ≤ 1 * ‖L‖ * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |η (r⁻¹ • y)| * ‖L (x - y)‖ ≤ 1 * (‖L‖ * ‖x - y‖) :=
              mul_le_mul hηy (L.le_opNorm (x - y)) (norm_nonneg _) zero_le_one
          _ = 1 * ‖L‖ * ‖x - y‖ := by ring
      calc ‖u x - u y‖ ≤ ‖(η (r⁻¹ • x) - η (r⁻¹ • y)) • L x‖ + ‖η (r⁻¹ • y) • L (x - y)‖ :=
            hsplit ▸ norm_add_le _ _
        _ ≤ 3 * ‖L‖ * ‖x - y‖ + 1 * ‖L‖ * ‖x - y‖ := add_le_add h1 h2
        _ = 4 * ‖L‖ * ‖x - y‖ := by ring
    intro x y
    by_cases hx : x ∈ ball 0 r
    · exact hstep x y hx
    · by_cases hy : y ∈ ball 0 r
      · rw [norm_sub_rev (u x) (u y), norm_sub_rev x y]; exact hstep y x hy
      · rw [hu_zero x hx, hu_zero y hy, sub_zero, norm_zero]; positivity
  have hu_lip : LipschitzWith (4 * ‖L‖₊) u := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm] using hu_dist x y
  have hK_lt : 4 * ‖L‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, NNReal.coe_one]
    have hL : ‖L‖ < 1 / 4 := by simpa only [L, ContinuousLinearMap.one_def] using hA
    linarith
  have hu_cd : ContDiff ℝ ∞ u := (hη_smooth.comp (contDiff_id.const_smul r⁻¹)).smul L.contDiff
  let φ := hu_lip.idAddDiffeomorph hK_lt hu_cd (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have hφ : ∀ x, φ x = x + u x :=
    congrFun (hu_lip.coe_idAddDiffeomorph hK_lt hu_cd (by norm_num : (1 : WithTop ℕ∞) ≤ ∞))
  refine ⟨φ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_cb : r⁻¹ • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
        inv_mul_le_iff₀ hr]
      linarith [mem_ball_zero_iff.mp hx]
    rw [hφ]; simp [u, hη_one hx_cb, L]
  · rw [hφ, hu_zero x hx, add_zero]

/-- **Connecting `GL(n)^+` linear maps to the identity**:
for any orientation-preserving continuous linear automorphism `A : E ≃L[ℝ] E` of
`E = EuclideanSpace ℝ (Fin n)` (`0 < LinearMap.det (A : E →ₗ[ℝ] E)`) and any `r > 0`, there exist
`ρ ∈ Set.Ioo 0 r` and a `C^∞` diffeomorphism `H : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E` such that
`H x = A x` on `ball 0 ρ` and `H x = x` outside `ball 0 r`. -/
theorem exists_diffeomorph_eq_cle_ball_eq_id_of_det_pos {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : 0 < LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ ∈ Set.Ioo 0 r, ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
      (∀ x ∈ ball 0 ρ, H x = A x) ∧ (∀ x ∉ ball 0 r, H x = x) := by
  obtain ⟨M, F, hF_prop, hF_prod⟩ :=
    ContinuousLinearEquiv.exists_list_prod_eq_of_det_pos A hA (by norm_num : (0 : ℝ) < 1 / 4)
  have hlist : ∀ L : List (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ B ∈ L, ‖(B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - 1‖ < 1 / 4) →
      ∃ ρ ∈ Set.Ioo 0 r, ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∈ ball 0 ρ, H x = L.prod x) ∧ (∀ x ∉ ball 0 r, H x = x) := by
    intro L hL
    induction L with
    | nil => exact ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, 1, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    | cons B L ih =>
      obtain ⟨ρ', hρ', H', hH'_in, hH'_out⟩ := ih (fun C hC ↦ hL C (List.mem_cons_of_mem B hC))
      obtain ⟨φ, hφ_in, hφ_out⟩ :=
        exists_diffeomorph_eq_cle_ball_of_norm_sub_lt B (hL B List.mem_cons_self) hr
      have hpre : (fun x ↦ L.prod x) ⁻¹' ball 0 (r / 2) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
        L.prod.continuous.continuousAt.preimage_mem_nhds
          (by simpa using ball_mem_nhds 0 (half_pos hr))
      obtain ⟨ρ'', hρ''_pos, hρ''_sub⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨min ρ' ρ'', ⟨lt_min hρ'.1 hρ''_pos, (min_le_left _ _).trans_lt hρ'.2⟩, φ * H',
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx' := ball_subset_ball (min_le_left _ _) hx
        have hx'' := hρ''_sub (ball_subset_ball (min_le_right _ _) hx)
        simp only [Diffeomorph.coe_mul, comp_apply, hH'_in x hx', hφ_in (L.prod x) hx'']; rfl
      · simp only [Diffeomorph.coe_mul, comp_apply, hH'_out x hx, hφ_out x hx]
  obtain ⟨ρ, hρ, H, hHin, hHout⟩ := hlist (List.ofFn F) (fun B hB ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB; exact (hF_prop i).2)
  exact ⟨ρ, hρ, H, hF_prod ▸ hHin, hHout⟩

/-- **Smooth radial rescaling diffeomorphism**: for `0 < a`, `0 < b`, and `max a b < R`, there
exists a `C^∞` diffeomorphism `H` of `EuclideanSpace ℝ (Fin n)` matching `(b / a) • x` on
`ball 0 a` and fixing every point outside `ball 0 R`. -/
theorem exists_diffeomorph_radial_smul (n : ℕ) {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : max a b < R) :
    ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
      (∀ x ∈ ball 0 a, H x = (b / a) • x) ∧ (∀ x ∉ ball 0 R, H x = x) := by
  let m : ℝ := max a b
  obtain ⟨ψ, hψ_smooth, -, hψ_one, hψ_supp, -⟩ :=
    TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith (0 : EuclideanSpace ℝ (Fin n))
      hR (K := ((R - m)⁻¹ + 1).toNNReal) (by
        rw [Real.coe_toNNReal _ (by linarith [inv_pos.mpr (sub_pos.mpr hR)])]; linarith)
  let c : ℝ := Real.log (b / a)
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ (c * ψ x) • x
  have hv_smooth : ContDiff ℝ ∞ v := (contDiff_const.mul hψ_smooth).smul contDiff_id
  have hv_supp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦
      ball_subset_closedBall (hψ_supp fun h ↦ hx (by simp [v, h]))
  obtain ⟨K, hv_lip⟩ := hv_smooth.lipschitzWith_of_hasCompactSupport hv_supp (by simp)
  refine ⟨flowOfLipschitzDiffeomorph hv_lip hv_smooth 1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.exp (t * c) • x
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closedBall 0 m := fun t ht ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hx_lt : ‖x‖ < a := mem_ball_zero_iff.mp hx
      rcases le_or_gt a b with hab | hab
      · have hexp : Real.exp (t * c) ≤ b / a :=
          (Real.exp_le_exp.mpr (mul_le_of_le_one_left
            (Real.log_nonneg ((one_le_div ha).mpr hab)) ht.2)).trans_eq
            (Real.exp_log (div_pos hb ha))
        calc Real.exp (t * c) * ‖x‖ ≤ (b / a) * a :=
              mul_le_mul hexp hx_lt.le (norm_nonneg _) (div_pos hb ha).le
          _ = b := div_mul_cancel₀ b ha.ne'
          _ ≤ m := le_max_right a b
      · have hexp : Real.exp (t * c) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos ht.1
            (Real.log_nonpos (div_pos hb ha).le ((div_le_one ha).mpr hab.le)))
        calc Real.exp (t * c) * ‖x‖ ≤ 1 * a := mul_le_mul hexp hx_lt.le (norm_nonneg _) zero_le_one
          _ = a := one_mul a
          _ ≤ m := le_max_left a b
    have hγ_deriv : IsIntegralCurveOn γ (fun _ y ↦ v y) (uIcc 0 1) := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hvγ : (fun _ y ↦ v y) t (γ t) = (c * Real.exp (t * c)) • x := by
        simp only [v, hψ_one (hγ_mem t ht), Pi.one_apply, mul_one, γ, smul_smul]
      have hs : HasDerivAt (fun s : ℝ ↦ Real.exp (s * c)) (c * Real.exp (t * c)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).mul_const c).exp
      rw [hvγ]
      exact (by simpa using hs.smul_const x :
        HasDerivAt (fun s ↦ Real.exp (s * c) • x) ((c * Real.exp (t * c)) • x) t).hasDerivWithinAt
    have hflow := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv_lip hγ_deriv le_rfl
    change (TauCeti.flowOfLipschitz v hv_lip).toFun 1 x = (b / a) • x
    rw [← show γ 0 = x by simp [γ], ← hflow]; simp [γ, c, Real.exp_log (div_pos hb ha)]
  · have hψx : ψ x = 0 := notMem_support.mp fun h ↦ hx (hψ_supp h)
    exact (TauCeti.forall_flowOfLipschitz_eq_self_iff hv_lip x).mpr (by simp [v, hψx]) 1

/-- For `1 ≤ n`, `r > 0`, `θ > 0`, and `A₁, A₂ : E ≃L[ℝ] E` on `E = EuclideanSpace ℝ (Fin n)`,
`closure (A₁ '' ball 0 (θ * r)) ⊆ A₂ '' ball 0 r` is equivalent to `‖A₂.symm.comp A₁‖ < θ⁻¹`. -/
theorem closure_image_ball_subset_image_ball_iff_opNorm_lt {n : ℕ} (hn : 1 ≤ n)
    {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (A₁ A₂ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    closure (A₁ '' ball 0 (θ * r)) ⊆ A₂ '' ball 0 r ↔
      ‖(A₂.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        (A₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ < θ⁻¹ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := A₁.trans A₂.symm
  have hB_coe : (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (A₂.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        (A₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := rfl
  have hcl_eq : A₂.symm '' closure (A₁ '' ball 0 (θ * r)) = B '' closedBall 0 (θ * r) := by
    have h1 := A₁.toHomeomorph.image_closure (ball 0 (θ * r))
    change A₂.symm.toHomeomorph '' closure (A₁.toHomeomorph '' ball 0 (θ * r)) = _
    rw [← h1, closure_ball 0 (mul_pos hθ hr).ne', ← image_comp]; rfl
  have hsub_iff : closure (A₁ '' ball 0 (θ * r)) ⊆ A₂ '' ball 0 r ↔
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ * r), ‖B x‖ < r := by
    constructor
    · intro h x hx
      have hx' : B x ∈ A₂.symm '' closure (A₁ '' ball 0 (θ * r)) := by
        rw [hcl_eq]; exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ := hx'
      simpa [← hy_eq, A₂.symm_apply_apply] using mem_image_of_mem A₂.symm (h hy)
    · intro h y hy
      have hy' : A₂.symm y ∈ B '' closedBall 0 (θ * r) := by rw [← hcl_eq]; exact ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hy'
      refine ⟨B x, mem_ball_zero_iff.mpr (h x hx), ?_⟩
      rw [hxy, A₂.apply_symm_apply]
  rw [hsub_iff, ← hB_coe]
  constructor
  · intro h
    obtain ⟨u, hu, hu_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn
      ((NormedSpace.sphere_nonempty).mpr zero_le_one) (B.continuous.norm.continuousOn)
    have hnorm_eq : ‖(B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ = ‖B u‖ := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_) ?_
      · by_cases hx : x = 0
        · simp [hx]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hle : ‖B (‖x‖⁻¹ • x)‖ ≤ ‖B u‖ := hu_max (by simp [norm_smul, hx_pos.ne'])
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos] at hle
          rw [mul_comm]; exact (inv_mul_le_iff₀ hx_pos).mp hle
      · simpa [mem_sphere_zero_iff_norm.mp hu] using
          (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm u
    have hBu := h ((θ * r) • u) (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hθ hr),
        mem_sphere_zero_iff_norm.mp hu, mul_one])
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hθ hr), ← hnorm_eq] at hBu
    rw [inv_eq_one_div, lt_div_iff₀ hθ]; nlinarith
  · intro h x hx
    calc ‖B x‖ ≤ ‖(B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖x‖ :=
          (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm x
      _ ≤ ‖(B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * (θ * r) :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
      _ < θ⁻¹ * (θ * r) := mul_lt_mul_of_pos_right h (mul_pos hθ hr)
      _ = r := by field_simp [hθ.ne']

/-- **Connecting `GL(n)^+` linear maps on concentric balls**:
for `r > 0`, `θ ∈ (0, 1)`, and `A₁, A₂ : E ≃L[ℝ] E` with `0 < det A₁`, `0 < det A₂`, and
`closure (A₁ '' ball 0 (θ * r)) ⊆ A₂ '' ball 0 r`, there exists a `C^∞` diffeomorphism
`H : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E` matching `A₁` on `ball 0 (θ * r)` and `A₂` outside `ball 0 r`. -/
theorem exists_diffeomorph_eq_cle_ball_eq_cle_of_det_pos {n : ℕ}
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 1)
    (A₁ A₂ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA₁ : 0 < LinearMap.det (A₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hA₂ : 0 < LinearMap.det (A₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hsub : closure (A₁ '' ball 0 (θ * r)) ⊆ A₂ '' ball 0 r) :
    ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
      (∀ x ∈ ball 0 (θ * r), H x = A₁ x) ∧ (∀ x ∉ ball 0 r, H x = A₂ x) := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub_sp | hnt
  · exact ⟨1, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  · let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := A₁.trans A₂.symm
    have hB_det : 0 < LinearMap.det
        (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      have hmul := LinearMap.det_comp
        (A₂.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        (A₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      rw [show (A₂.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).comp
          (A₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = LinearMap.id by
        ext x; simp, LinearMap.det_id] at hmul
      have hA₂_inv : 0 < LinearMap.det
          (A₂.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
        pos_of_mul_pos_left (hmul.symm ▸ zero_lt_one) hA₂.le
      rw [show (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          (A₂.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).comp
            (A₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) from rfl,
        LinearMap.det_comp]
      exact mul_pos hA₂_inv hA₁
    have hB_ball : B '' closedBall 0 θ ⊆ ball 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      have hrx : r • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ * r) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        nlinarith [mem_closedBall_zero_iff.mp hx]
      have hmem : A₁ (r • x) ∈ closure (A₁ '' ball 0 (θ * r)) := by
        have him := A₁.toHomeomorph.image_closure (ball 0 (θ * r))
        rw [closure_ball 0 (mul_pos hθ.1 hr).ne'] at him
        change A₁.toHomeomorph (r • x) ∈ closure (A₁.toHomeomorph '' ball 0 (θ * r))
        rw [← him]; exact ⟨r • x, hrx, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ := hsub hmem
      have hy' : r • B x = y := by
        calc r • B x = A₂.symm (A₁ (r • x)) := by simp [B, map_smul]
          _ = y := by rw [← hy_eq, A₂.symm_apply_apply]
      have hnorm_lt : ‖r • B x‖ < r := by rw [hy']; exact mem_ball_zero_iff.mp hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hnorm_lt
      exact mem_ball_zero_iff.mpr
        (lt_of_mul_lt_mul_left (by simpa only [mul_one] using hnorm_lt) hr.le)
    obtain ⟨ρ, hρ, h₂, hh₂_in, hh₂_out⟩ :=
      exists_diffeomorph_eq_cle_ball_eq_id_of_det_pos B hB_det zero_lt_one
    have hH₀ : ∃ H₀ : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∈ ball 0 θ, H₀ x = B x) ∧ (∀ x ∉ ball 0 1, H₀ x = x) := by
      by_cases hθρ : θ ≤ ρ
      · exact ⟨h₂, fun x hx ↦ hh₂_in x (ball_subset_ball hθρ hx), hh₂_out⟩
      · have hρθ : ρ < θ := lt_of_not_ge hθρ
        obtain ⟨y₀, hy₀, hy₀_max⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) θ).image
          B.continuous).exists_isMaxOn ⟨0, 0, mem_closedBall_self hθ.1.le, map_zero B⟩
          continuous_norm.continuousOn
        have hy₀_lt : ‖y₀‖ < 1 := mem_ball_zero_iff.mp (hB_ball hy₀)
        let R₀ : ℝ := max (1 / 2) ((‖y₀‖ + 1) / 2)
        have hR₀_pos : 0 < R₀ := lt_max_of_lt_left (by norm_num)
        have hR₀_lt : R₀ < 1 := max_lt (by norm_num) (by linarith)
        have hB_sub_R₀ : ∀ x ∈ ball 0 θ, ‖B x‖ < R₀ := fun x hx ↦
          (hy₀_max ⟨x, ball_subset_closedBall hx, rfl⟩).trans_lt
            ((by linarith : ‖y₀‖ < (‖y₀‖ + 1) / 2).trans_le (le_max_right _ _))
        obtain ⟨h₁, hh₁_in, hh₁_out⟩ :=
          exists_diffeomorph_radial_smul n hθ.1 hρ.1 (max_lt hθ.2 hρ.2)
        let r₁ : ℝ := (ρ / θ) * R₀
        have hr₁_pos : 0 < r₁ := mul_pos (div_pos hρ.1 hθ.1) hR₀_pos
        have hr₁_lt : r₁ < R₀ := mul_lt_of_lt_one_left hR₀_pos ((div_lt_one hθ.1).mpr hρθ)
        obtain ⟨h₃, hh₃_in, hh₃_out⟩ := exists_diffeomorph_radial_smul n hr₁_pos hR₀_pos
          (max_lt (hr₁_lt.trans hR₀_lt) hR₀_lt)
        refine ⟨h₃ * h₂ * h₁, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have hx1 : h₁ x = (ρ / θ) • x := hh₁_in x hx
          have hx1_ball : h₁ x ∈ ball 0 ρ := by
            rw [hx1, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ.1 hθ.1)]
            calc (ρ / θ) * ‖x‖ < (ρ / θ) * θ :=
                  mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) (div_pos hρ.1 hθ.1)
              _ = ρ := div_mul_cancel₀ ρ hθ.1.ne'
          have hx2 : h₂ (h₁ x) = B (h₁ x) := hh₂_in _ hx1_ball
          have hx2_ball : h₂ (h₁ x) ∈ ball 0 r₁ := by
            rw [hx2, hx1, map_smul, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hρ.1 hθ.1)]
            exact mul_lt_mul_of_pos_left (hB_sub_R₀ x hx) (div_pos hρ.1 hθ.1)
          simp only [Diffeomorph.coe_mul, comp_apply]
          rw [hh₃_in _ hx2_ball, hx2, hx1, map_smul, smul_smul,
            show (R₀ / r₁) * (ρ / θ) = 1 by
              simp only [r₁]; field_simp [hθ.1.ne', hρ.1.ne', hR₀_pos.ne'], one_smul]
        · simp only [Diffeomorph.coe_mul, comp_apply, hh₁_out x hx, hh₂_out x hx, hh₃_out x hx]
    obtain ⟨H₀, hH₀_in, hH₀_out⟩ := hH₀
    let sc : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n) :=
      Diffeomorph.smulAdd ∞ r (0 : EuclideanSpace ℝ (Fin n)) hr.ne'
    refine ⟨(A₂.toContDiffDiffeomorph ∞) * sc * H₀ * sc.symm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hscx : sc.symm x ∈ ball 0 θ := by
        simp only [sc, Diffeomorph.smulAdd_symm_apply, sub_zero, mem_ball_zero_iff, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hr]
        exact (inv_mul_lt_iff₀ hr).mpr (by simpa [mul_comm] using mem_ball_zero_iff.mp hx)
      have h1 := hH₀_in _ hscx
      simp only [Diffeomorph.coe_mul, comp_apply, h1]
      simp only [sc, Diffeomorph.smulAdd_apply, Diffeomorph.smulAdd_symm_apply, sub_zero, add_zero,
        ContinuousLinearEquiv.coe_toContDiffDiffeomorph, B, ContinuousLinearEquiv.trans_apply,
        map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, A₂.apply_symm_apply]
    · have hscx : sc.symm x ∉ ball 0 1 := by
        simp only [sc, Diffeomorph.smulAdd_symm_apply, sub_zero, mem_ball_zero_iff, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hr, not_lt]
        exact (one_le_inv_mul₀ hr).mpr (not_lt.mp (by simpa [mem_ball_zero_iff] using hx))
      have h1 := hH₀_out _ hscx
      simp only [Diffeomorph.coe_mul, comp_apply, h1]
      simp only [sc, Diffeomorph.smulAdd_apply, Diffeomorph.smulAdd_symm_apply, sub_zero, add_zero,
        ContinuousLinearEquiv.coe_toContDiffDiffeomorph, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul]

/-- Operator-norm variant of `EuclideanSpace.exists_diffeomorph_eq_cle_ball_eq_cle_of_det_pos`
for `1 ≤ n`. -/
theorem exists_diffeomorph_eq_cle_ball_eq_cle_of_opNorm_lt {n : ℕ} (hn : 1 ≤ n)
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 1)
    (A₁ A₂ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA₁ : 0 < LinearMap.det (A₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hA₂ : 0 < LinearMap.det (A₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hnorm : ‖(A₂.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (A₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ < θ⁻¹) :
    ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
      (∀ x ∈ ball 0 (θ * r), H x = A₁ x) ∧ (∀ x ∉ ball 0 r, H x = A₂ x) :=
  exists_diffeomorph_eq_cle_ball_eq_cle_of_det_pos hr hθ A₁ A₂ hA₁ hA₂
    ((closure_image_ball_subset_image_ball_iff_opNorm_lt hn hr hθ.1 A₁ A₂).mpr hnorm)

end GLPosConnection

end EuclideanSpace

/-! ### 3. Rearranging Finite Point Sets by Compactly Supported Translations -/

section FiniteSetConnectedness

private lemma infinite_of_isOpen_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) : Ω.Infinite := by
  obtain ⟨y₀, hy₀⟩ := hΩ_ne
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hinj : Injective (fun m : ℕ ↦ y₀ + (r₀ / ((m : ℝ) + 2) / ‖v‖) • v) := fun a b hab ↦ by
    have h2 := smul_left_injective ℝ hv (add_left_cancel hab)
    have h3 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
      field_simp [hr₀.ne', norm_ne_zero_iff.mpr hv] at h2; linarith
    exact_mod_cast add_right_cancel h3
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨m, rfl⟩; refine hr₀_sub ?_
    simp only [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_pos hr₀, abs_norm, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    exact div_lt_self hr₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]))

private lemma sub_mem_span_of_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {y u v : E} (hy : y ∈ segment ℝ u v) (huy : u ≠ y) :
    v - y ∈ Submodule.span ℝ ({u - y} : Set E) := by
  obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hy
  by_cases hb0 : b = 0
  · have ha' : a = 1 := by linarith
    rw [ha', hb0, one_smul, zero_smul, add_zero] at hy_eq
    exact absurd hy_eq huy
  · have heq : a • (u - y) + b • (v - y) = 0 := by
      calc a • (u - y) + b • (v - y) = (a • u + b • v) - (a + b) • y := by module
        _ = y - (1 : ℝ) • y := by rw [hy_eq, hab]
        _ = 0 := by simp
    have h1 : b • (v - y) = (-a) • (u - y) := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right heq
    rw [← inv_smul_smul₀ hb0 (v - y), h1, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma joinedIn_ball_sdiff_of_notMem_segment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y : E} {r : ℝ} {u v : E} (hu : u ∈ ball y r \ {y})
    (hv : v ∈ ball y r \ {y}) (hseg : y ∉ segment ℝ u v) :
    JoinedIn (ball y r \ {y}) u v :=
  JoinedIn.of_segment_subset fun _z hz ↦
    ⟨(convex_ball y r).segment_subset hu.1 hv.1 hz, fun hmem ↦ hseg (hmem ▸ hz)⟩

private lemma isPathConnected_ball_sdiff_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 1 < Module.rank ℝ E) (y : E) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball y r \ {y}) := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hdim)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hpt : ∀ z : E, z ≠ 0 → y + (r / 2 / ‖z‖) • z ∈ ball y r \ {y} := fun z hz ↦ by
    refine ⟨?_, fun h ↦ ?_⟩
    · simp only [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_div, abs_of_pos (half_pos hr), abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
      exact half_lt_self hr
    · rcases smul_eq_zero.mp (by simpa using h : (r / 2 / ‖z‖) • z = 0) with h1 | h2
      · exact (div_pos (half_pos hr) (norm_pos_iff.mpr hz)).ne' h1
      · exact hz h2
  refine isPathConnected_iff.mpr ⟨⟨_, hpt v₀ hv₀⟩, fun u hu v hv ↦ ?_⟩
  by_cases hseg : y ∉ segment ℝ u v
  · exact joinedIn_ball_sdiff_of_notMem_segment hu hv hseg
  · rw [not_not] at hseg
    have hnot_span : ∃ w₀ : E, w₀ ∉ Submodule.span ℝ ({u - y} : Set E) := by
      by_contra h; push Not at h
      have htop : Submodule.span ℝ ({u - y} : Set E) = ⊤ := eq_top_iff.mpr fun w _ ↦ h w
      have hcard := rank_span_le (R := ℝ) ({u - y} : Set E)
      rw [htop, rank_top] at hcard
      exact not_le_of_gt hdim (by simpa using hcard)
    obtain ⟨w₀, hw₀⟩ := hnot_span
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ hw₀ (h ▸ Submodule.zero_mem _)
    let w : E := y + (r / 2 / ‖w₀‖) • w₀
    have hw_mem : w ∈ ball y r \ {y} := hpt w₀ hw₀_ne
    have hw_not_span : w - y ∉ Submodule.span ℝ ({u - y} : Set E) := fun hmem ↦ by
      have hpos : r / 2 / ‖w₀‖ ≠ 0 := (div_pos (half_pos hr) (norm_pos_iff.mpr hw₀_ne)).ne'
      have h1 : (r / 2 / ‖w₀‖)⁻¹ • (w - y) ∈ Submodule.span ℝ ({u - y} : Set E) :=
        Submodule.smul_mem _ _ hmem
      rw [show w - y = (r / 2 / ‖w₀‖) • w₀ by simp [w], smul_smul, inv_mul_cancel₀ hpos,
        one_smul] at h1
      exact hw₀ h1
    have hnot_uw : y ∉ segment ℝ u w := fun hy ↦ hw_not_span (sub_mem_span_of_mem_segment hy hu.2)
    have hnot_wv : y ∉ segment ℝ w v := fun hy ↦
      hw_not_span ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (sub_mem_span_of_mem_segment hseg hu.2)))
        (sub_mem_span_of_mem_segment (segment_symm ℝ w v ▸ hy) hv.2))
    exact (joinedIn_ball_sdiff_of_notMem_segment hu hw_mem hnot_uw).trans
      (joinedIn_ball_sdiff_of_notMem_segment hw_mem hv hnot_wv)

private lemma ball_sdiff_sub_ball_sdiff {E : Type*} [NormedAddCommGroup E] {y w : E} {r : ℝ}
    (hw : w ∈ ball y r) (hwy : w ≠ y) :
    ∃ r' > 0, ball w r' ⊆ ball y r ∧ ball w r' \ {w} ⊆ ball y r \ {y} := by
  let r' : ℝ := min (r - dist w y) (dist w y)
  refine ⟨r', lt_min (sub_pos.mpr (mem_ball.mp hw)) (dist_pos.mpr hwy), fun z hz ↦ ?_,
    fun z ⟨hz, _⟩ ↦ ⟨?_, fun hzy ↦ ?_⟩⟩
  · exact mem_ball.mpr ((dist_triangle z w y).trans_lt
      (by linarith [mem_ball.mp hz, min_le_left (r - dist w y) (dist w y)]))
  · exact mem_ball.mpr ((dist_triangle z w y).trans_lt
      (by linarith [mem_ball.mp hz, min_le_left (r - dist w y) (dist w y)]))
  · have h1 : dist z w < dist w y := (mem_ball.mp hz).trans_le (min_le_right _ _)
    rw [hzy, dist_comm] at h1; exact h1.false

/-- Removing a finite subset `S` from a connected open subset `Ω` of a real normed space `E` of
rank `> 1` yields a path-connected open set `Ω \ S`. -/
theorem _root_.IsOpen.isPathConnected_sdiff_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hdim : 1 < Module.rank ℝ E) {Ω S : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hS_fin : S.Finite) :
    IsPathConnected (Ω \ S) := by
  classical
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hdim)
  obtain ⟨x₀, hx₀⟩ := ((infinite_of_isOpen_nonempty hΩ_open hΩ_conn.nonempty).sdiff hS_fin).nonempty
  let A : Set E := {x ∈ Ω \ S | JoinedIn (Ω \ S) x₀ x}
  let U₁ : Set E := {y ∈ Ω | ∃ r > 0, ball y r ⊆ Ω ∧ ball y r \ {y} ⊆ A}
  let U₂ : Set E := {y ∈ Ω | ∃ r > 0, ball y r ⊆ Ω ∧ Disjoint (ball y r \ {y}) A}
  have hU₁_open : IsOpen U₁ := Metric.isOpen_iff.mpr fun y ⟨_, r, hr, hrΩ, hrA⟩ ↦
    ⟨r, hr, fun w hw ↦ ⟨hrΩ hw, if hwy : w = y then hwy ▸ ⟨r, hr, hrΩ, hrA⟩
      else let ⟨r', hr', hr'B, hr'S⟩ := ball_sdiff_sub_ball_sdiff hw hwy
        ⟨r', hr', hr'B.trans hrΩ, hr'S.trans hrA⟩⟩⟩
  have hU₂_open : IsOpen U₂ := Metric.isOpen_iff.mpr fun y ⟨_, r, hr, hrΩ, hrA⟩ ↦
    ⟨r, hr, fun w hw ↦ ⟨hrΩ hw, if hwy : w = y then hwy ▸ ⟨r, hr, hrΩ, hrA⟩
      else let ⟨r', hr', hr'B, hr'S⟩ := ball_sdiff_sub_ball_sdiff hw hwy
        ⟨r', hr', hr'B.trans hrΩ, hrA.mono_left hr'S⟩⟩⟩
  have hcover : Ω ⊆ U₁ ∪ U₂ := fun y hy ↦ by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp
      (hΩ_open.sdiff (hS_fin.subset sdiff_subset).isClosed) y ⟨hy, fun h ↦ h.2 (mem_singleton y)⟩
    have hrΩ : ball y r ⊆ Ω := hr_sub.trans sdiff_subset
    have hrS : ball y r \ {y} ⊆ Ω \ S := fun z ⟨hzB, hzy⟩ ↦
      ⟨(hr_sub hzB).1, fun hzS ↦ (hr_sub hzB).2 ⟨hzS, hzy⟩⟩
    by_cases hmeet : ∃ z ∈ ball y r \ {y}, z ∈ A
    · obtain ⟨z, hzB, hzA⟩ := hmeet
      exact Or.inl ⟨hy, r, hr, hrΩ, fun w hw ↦ ⟨hrS hw, hzA.2.trans
        (((isPathConnected_ball_sdiff_center hdim y hr).joinedIn z hzB w hw).mono hrS)⟩⟩
    · push Not at hmeet; exact Or.inr ⟨hy, r, hr, hrΩ, disjoint_left.mpr hmeet⟩
  have hdisj : Disjoint U₁ U₂ := disjoint_left.mpr fun y ⟨_, r₁, hr₁, _, h₁⟩ ⟨_, r₂, hr₂, _, h₂⟩ ↦
    let ⟨_z, hz⟩ := (isPathConnected_ball_sdiff_center hdim y (lt_min hr₁ hr₂)).nonempty
    h₂.notMem_of_mem_left ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
      (h₁ ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩)
  have hx₀_U₁ : x₀ ∈ U₁ := by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (hΩ_open.sdiff hS_fin.isClosed) x₀ hx₀
    exact ⟨hx₀.1, r, hr, hr_sub.trans sdiff_subset, fun z hz ↦ ⟨hr_sub hz.1,
      ((convex_ball x₀ r).isPathConnected (nonempty_ball.2 hr)).joinedIn x₀
        (mem_ball_self hr) z hz.1 |>.mono hr_sub⟩⟩
  have hΩ_sub_U₁ : Ω ⊆ U₁ := hΩ_conn.isPreconnected.subset_left_of_subset_union
    hU₁_open hU₂_open hdisj hcover ⟨x₀, hx₀.1, hx₀_U₁⟩
  refine isPathConnected_iff.mpr ⟨⟨x₀, hx₀⟩, fun a ha b hb ↦ ?_⟩
  have hmem_A : ∀ c, c ∈ Ω \ S → c ∈ A := fun c hc ↦ by
    obtain ⟨r, hr, _, hrA⟩ := (hΩ_sub_U₁ hc.1).2
    obtain ⟨r', hr', hr'_sub⟩ := Metric.isOpen_iff.mp (hΩ_open.sdiff hS_fin.isClosed) c hc
    obtain ⟨w, hw⟩ := (isPathConnected_ball_sdiff_center hdim c (lt_min hr hr')).nonempty
    exact ⟨hc, (hrA ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩).2.trans
      (((convex_ball c (min r r')).isPathConnected (nonempty_ball.2 (lt_min hr hr'))).joinedIn w
        hw.1 c (mem_ball_self (lt_min hr hr')) |>.mono
          ((ball_subset_ball (min_le_right _ _)).trans hr'_sub))⟩
  exact (hmem_A a ha).2.symm.trans (hmem_A b hb).2

end FiniteSetConnectedness

namespace EuclideanSpace

section PointRearrangement

private def SegJoined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Set E) :
    E → E → Prop :=
  Relation.ReflTransGen (fun u v ↦ u ∈ W ∧ v ∈ W ∧ segment ℝ u v ⊆ W)

private lemma segJoined_of_isOpen_isPreconnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    {a b : E} (ha : a ∈ W) (hb : b ∈ W) : SegJoined W a b := by
  classical
  let U₁ : Set E := {x ∈ W | SegJoined W a x}
  let U₂ : Set E := {x ∈ W | ¬ SegJoined W a x}
  have hU₁_open : IsOpen U₁ := Metric.isOpen_iff.mpr fun x ⟨hxW, hxJ⟩ ↦ by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hW_open x hxW
    exact ⟨r, hr, fun y hy ↦ ⟨hr_sub hy, hxJ.tail ⟨hxW, hr_sub hy,
      (convex_ball x r).segment_subset (mem_ball_self hr) hy |>.trans hr_sub⟩⟩⟩
  have hU₂_open : IsOpen U₂ := Metric.isOpen_iff.mpr fun x ⟨hxW, hnx⟩ ↦ by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hW_open x hxW
    exact ⟨r, hr, fun y hy ↦ ⟨hr_sub hy, fun hyJ ↦ hnx (hyJ.tail ⟨hr_sub hy, hxW,
      (convex_ball x r).segment_subset hy (mem_ball_self hr) |>.trans hr_sub⟩)⟩⟩
  exact ((hW_conn.subset_left_of_subset_union hU₁_open hU₂_open
    (disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2)
    (fun x hx ↦ if h : SegJoined W a x then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩)
    ⟨a, ha, ha, Relation.ReflTransGen.refl⟩) hb).2

private lemma exists_diffeomorph_translate_ball_small_step {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ) (huv : ‖v - u‖ < ρ / 2) :
    ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
      (∀ x ∉ closedBall u (2 * ρ), H x = x) ∧
      (∀ x ∈ ball u (ρ / 2), H x = x + (v - u)) := by
  obtain ⟨ψ, hψ_smooth, -, hψ_one, hψ_supp, -⟩ :=
    TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith u (r := ρ) (R := 2 * ρ)
      (by linarith) (K := (ρ⁻¹ + 1).toNNReal) (by
        rw [Real.coe_toNNReal _ (by linarith [inv_pos.mpr hρ])]
        rw [show 2 * ρ - ρ = ρ by ring]; linarith)
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ψ x • (v - u)
  have hV_smooth : ContDiff ℝ ∞ V := hψ_smooth.smul contDiff_const
  have hV_supp : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall u (2 * ρ)) fun x hx ↦
      ball_subset_closedBall (hψ_supp fun h ↦ hx (by simp [V, h]))
  obtain ⟨K, hV_lip⟩ := hV_smooth.lipschitzWith_of_hasCompactSupport hV_supp (by simp)
  refine ⟨flowOfLipschitzDiffeomorph hV_lip hV_smooth 1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hψx : ψ x = 0 := notMem_support.mp fun h ↦ hx (ball_subset_closedBall (hψ_supp h))
    exact (TauCeti.forall_flowOfLipschitz_eq_self_iff hV_lip x).mpr (by simp [V, hψx]) 1
  · let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (v - u)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closedBall u ρ := fun t ht ↦ by
      rw [mem_closedBall_iff_norm, show x + t • (v - u) - u = (x - u) + t • (v - u) by abel]
      calc ‖(x - u) + t • (v - u)‖ ≤ ‖x - u‖ + |t| * ‖v - u‖ := by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_); rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ρ / 2 + 1 * (ρ / 2) := add_le_add (mem_ball_iff_norm.mp hx).le
            (mul_le_mul (by rw [abs_of_nonneg ht.1]; exact ht.2) huv.le (norm_nonneg _) zero_le_one)
        _ = ρ := by ring
    have hγ_deriv : IsIntegralCurveOn γ (fun _ y ↦ V y) (uIcc 0 1) := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hVγ : (fun _ y ↦ V y) t (γ t) = v - u := by simp [V, hψ_one (hγ_mem t ht)]
      have hd : HasDerivAt γ (v - u) t := by
        convert (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (v - u)) using 1
        · funext s; rfl
        · simp
      rw [hVγ]; exact hd.hasDerivWithinAt
    have hflow := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hV_lip hγ_deriv le_rfl
    change (TauCeti.flowOfLipschitz V hV_lip).toFun 1 x = x + (v - u)
    rw [← show γ 0 = x by simp [γ], ← hflow]; simp [γ]

private lemma exists_diffeomorph_translate_ball_segment {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {a b : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ a b ⊆ W) :
    ∃ ε > 0, ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ W ∧
      ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, H x = x) ∧ (∀ x ∈ ball a ε, H x = x + (b - a)) := by
  have hseg_comp : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
  have h_nbd : ∀ z ∈ segment ℝ a b, ∃ r > 0, closedBall z r ⊆ W := fun z hz ↦ by
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW z (hseg hz)
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hrW⟩
  choose r_fn hr_pos hr_sub using h_nbd
  obtain ⟨t, ht⟩ := hseg_comp.elim_finite_subcover
    (fun z : segment ℝ a b ↦ ball z.val (r_fn z.val z.property / 2)) (fun _ ↦ isOpen_ball)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (half_pos (hr_pos z hz))⟩
  have ht_ne : t.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ht (left_mem_segment ℝ a b); simp [h] at this
  let r_min : ℝ := t.inf' ht_ne (fun z ↦ r_fn z.val z.property / 2)
  let ρ : ℝ := r_min / 2
  have hρ_pos : 0 < ρ :=
      half_pos ((Finset.lt_inf'_iff _).mpr fun z _ ↦ half_pos (hr_pos z.val z.property))
  have hseg_closed : ∀ z ∈ segment ℝ a b, closedBall z (2 * ρ) ⊆ W := fun z hz ↦ by
    obtain ⟨w, hwt, hzw⟩ := by simpa only [mem_iUnion, exists_prop] using ht hz
    refine Subset.trans (fun x hx ↦ ?_) (hr_sub w.val w.property)
    rw [mem_closedBall] at hx ⊢
    have hle : 2 * ρ ≤ r_fn w.val w.property / 2 :=
      (show 2 * ρ = r_min by ring).symm ▸ Finset.inf'_le _ hwt
    linarith [dist_triangle x z w.val, mem_ball.mp hzw]
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (‖b - a‖ / (ρ / 2))
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ AffineMap.lineMap a b ((j : ℝ) / M)
  have hstep_dist : ∀ j : ℕ, ‖p (j + 1) - p j‖ < ρ / 2 := fun j ↦ by
    have hdiff : p (j + 1) - p j = ((1 : ℝ) / M) • (b - a) := by
      simp only [p, AffineMap.lineMap_apply_module, Nat.cast_add, Nat.cast_one]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hM_pos),
      one_div_mul_eq_div, div_lt_iff₀ hM_pos]
    have h1 : ‖b - a‖ < M₀ * (ρ / 2) := (div_lt_iff₀ (half_pos hρ_pos)).mp hM₀
    have h2 : (M₀ : ℝ) * (ρ / 2) < M * (ρ / 2) := by gcongr; simp [M]
    linarith
  have hbuild : ∀ m ≤ M, ∃ K_m : Set (EuclideanSpace ℝ (Fin n)), IsCompact K_m ∧ K_m ⊆ W ∧
      ∃ H_m : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K_m, H_m x = x) ∧ (∀ x ∈ ball a (ρ / 2), H_m x = x + (p m - a)) := by
    intro m hm
    induction m with
    | zero => exact ⟨∅, isCompact_empty, empty_subset W, 1, fun _ _ ↦ rfl, fun _ _ ↦ by simp [p]⟩
    | succ m ih =>
      obtain ⟨K_m, hKm_comp, hKm_sub, H_m, hHm_out, hHm_in⟩ := ih (Nat.le_of_succ_le hm)
      have hpm_mem : p m ∈ segment ℝ a b := lineMap_mem_segment ℝ a b
        ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
         (div_le_one hM_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hm)⟩
      obtain ⟨φ, hφ_out, hφ_in⟩ :=
        exists_diffeomorph_translate_ball_small_step hρ_pos (hstep_dist m)
      refine ⟨K_m ∪ closedBall (p m) (2 * ρ), hKm_comp.union (isCompact_closedBall _ _),
        union_subset hKm_sub (hseg_closed (p m) hpm_mem), φ * H_m, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · simp only [mem_union, not_or] at hx
        simp only [Diffeomorph.coe_mul, comp_apply, hHm_out x hx.1, hφ_out x hx.2]
      · have hx_m := hHm_in x hx
        have hx_ball : H_m x ∈ ball (p m) (ρ / 2) := by
          rw [hx_m, mem_ball_iff_norm, show x + (p m - a) - p m = x - a by abel]
          exact mem_ball_iff_norm.mp hx
        simp only [Diffeomorph.coe_mul, comp_apply]; rw [hφ_in (H_m x) hx_ball, hx_m]; abel
  obtain ⟨K, hK_comp, hK_sub, H, hH_out, hH_in⟩ := hbuild M le_rfl
  rw [show p M = b by simp [p, hM_pos.ne']] at hH_in
  exact ⟨ρ / 2, half_pos hρ_pos, K, hK_comp, hK_sub, H, hH_out, hH_in⟩

/-- **Single-point compactly supported ball translation (`N = 1`)**: inside any open connected
subset `W ⊆ EuclideanSpace ℝ (Fin n)`, for any two points `a, b ∈ W`, there exist `ε > 0`, a
compact subset `K ⊆ W`, and a `C^∞` diffeomorphism `H` of `EuclideanSpace ℝ (Fin n)` equal to the
identity outside `K` and acting as the translation `x ↦ x + (b - a)` on `ball a ε`. -/
theorem exists_diffeomorph_translate_ball_of_isConnected {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ ε > 0, ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ W ∧
      ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, H x = x) ∧ (∀ x ∈ ball a ε, H x = x + (b - a)) := by
  have hJ : SegJoined W a b := segJoined_of_isOpen_isPreconnected hW_open hW_conn ha hb
  induction hJ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨1, one_pos, ∅, isCompact_empty, empty_subset W, 1, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  | @head u c huc hcb ih =>
    obtain ⟨ε₁, hε₁, K₁, hK₁_comp, hK₁_sub, H₁, hH₁_out, hH₁_in⟩ :=
      exists_diffeomorph_translate_ball_segment hW_open huc.2.2
    obtain ⟨ε₂, hε₂, K₂, hK₂_comp, hK₂_sub, H₂, hH₂_out, hH₂_in⟩ := ih huc.2.1
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, K₁ ∪ K₂, hK₁_comp.union hK₂_comp,
      union_subset hK₁_sub hK₂_sub, H₂ * H₁, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [mem_union, not_or] at hx
      simp only [Diffeomorph.coe_mul, comp_apply, hH₁_out x hx.1, hH₂_out x hx.2]
    · have h1 := hH₁_in x (ball_subset_ball (min_le_left _ _) hx)
      have hc_ball : H₁ x ∈ ball c ε₂ := by
        rw [h1, mem_ball_iff_norm, show x + (c - u) - c = x - u by abel]
        exact mem_ball_iff_norm.mp (ball_subset_ball (min_le_right _ _) hx)
      simp only [Diffeomorph.coe_mul, comp_apply]; rw [hH₂_in (H₁ x) hc_ball, h1]; abel

private def prefixDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H_fn : ℕ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) : ℕ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E
  | 0 => 1
  | k + 1 => H_fn k * prefixDiffeo H_fn k

private lemma exists_diffeomorph_rearrange_disjoint_fin {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {m : ℕ} (p q : Fin m → EuclideanSpace ℝ (Fin n))
    (hp_inj : Injective p) (hq_inj : Injective q)
    (hp_mem : Set.range p ⊆ Ω) (hq_mem : Set.range q ⊆ Ω)
    (hdisj : Disjoint (Set.range p) (Set.range q)) :
    ∃ ε > 0, ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ Ω ∧
      ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, H x = x) ∧ (∀ i, ∀ x ∈ ball (p i) ε, H x = x + (q i - p i)) := by
  classical
  cases m with
  | zero =>
    exact ⟨1, one_pos, ∅, isCompact_empty, empty_subset Ω, 1, fun _ _ ↦ rfl, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank ℝ, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n)
    have hΩ_ne : Ω.Nonempty := ⟨p 0, hp_mem (mem_range_self 0)⟩
    have hstep : ∀ i : Fin (m + 1), ∃ ε_i > 0,
        ∃ K_i : Set (EuclideanSpace ℝ (Fin n)), IsCompact K_i ∧ K_i ⊆ Ω ∧
          (∀ j ≠ i, p j ∉ K_i ∧ q j ∉ K_i) ∧
          ∃ H_i : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
            𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
            (∀ x ∉ K_i, H_i x = x) ∧ (∀ x ∈ ball (p i) ε_i, H_i x = x + (q i - p i)) := by
      intro i
      let S_i : Set (EuclideanSpace ℝ (Fin n)) :=
        ↑((Finset.univ.erase i).image p ∪ (Finset.univ.erase i).image q)
      have hS_mem : ∀ z, z ∈ S_i ↔ (∃ j ≠ i, p j = z) ∨ (∃ j ≠ i, q j = z) := fun z ↦ by
        simp [S_i]
      have hS_fin : S_i.Finite := Finset.finite_toSet _
      have hW_pc := hΩ_open.isPathConnected_sdiff_of_finite hrank ⟨hΩ_ne, hΩ_conn⟩ hS_fin
      have hp_in : p i ∈ Ω \ S_i := ⟨hp_mem (mem_range_self i), fun h ↦ by
        rcases (hS_mem _).mp h with ⟨j, hji, hpj⟩ | ⟨j, _, hqj⟩
        · exact hji (hp_inj hpj)
        · exact disjoint_left.mp hdisj (mem_range_self i) ⟨j, hqj⟩⟩
      have hq_in : q i ∈ Ω \ S_i := ⟨hq_mem (mem_range_self i), fun h ↦ by
        rcases (hS_mem _).mp h with ⟨j, _, hpj⟩ | ⟨j, hji, hqj⟩
        · exact disjoint_right.mp hdisj (mem_range_self i) ⟨j, hpj⟩
        · exact hji (hq_inj hqj)⟩
      obtain ⟨ε_i, hε_i, K_i, hK_i_comp, hK_i_sub, H_i, hH_i_out, hH_i_in⟩ :=
        exists_diffeomorph_translate_ball_of_isConnected (hΩ_open.sdiff hS_fin.isClosed)
          hW_pc.isConnected.isPreconnected hp_in hq_in
      refine ⟨ε_i, hε_i, K_i, hK_i_comp, hK_i_sub.trans sdiff_subset, fun j hji ↦
        ⟨fun hpj ↦ (hK_i_sub hpj).2 ((hS_mem _).mpr (Or.inl ⟨j, hji, rfl⟩)),
         fun hqj ↦ (hK_i_sub hqj).2 ((hS_mem _).mpr (Or.inr ⟨j, hji, rfl⟩))⟩,
        H_i, hH_i_out, hH_i_in⟩
    choose ε_fn hε_pos K_fn hK_comp hK_sub hK_avoid H_fn hH_out hH_in using hstep
    have hδ_pair : ∀ i j : Fin (m + 1), ∃ δ > 0,
        j ≠ i → Disjoint (ball (p j) δ) (K_fn i) ∧ Disjoint (ball (q j) δ) (K_fn i) := fun i j ↦ by
      by_cases hji : j = i
      · exact ⟨1, one_pos, fun h ↦ (h hji).elim⟩
      · obtain ⟨hp_nK, hq_nK⟩ := hK_avoid i j hji
        obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
          Metric.isOpen_iff.mp (hK_comp i).isClosed.isOpen_compl (p j) hp_nK
        obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ :=
          Metric.isOpen_iff.mp (hK_comp i).isClosed.isOpen_compl (q j) hq_nK
        exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun _ ↦
          ⟨disjoint_left.mpr fun x hx ↦ hδ₁_sub (ball_subset_ball (min_le_left _ _) hx),
           disjoint_left.mpr fun x hx ↦ hδ₂_sub (ball_subset_ball (min_le_right _ _) hx)⟩⟩
    choose δ_fn hδ_pos hδ_disj using hδ_pair
    let ε : ℝ := min (Finset.univ.inf' Finset.univ_nonempty ε_fn)
      (Finset.univ.inf' Finset.univ_nonempty (fun p : Fin (m + 1) × Fin (m + 1) ↦ δ_fn p.1 p.2))
    have hε_pos' : 0 < ε := lt_min ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hε_pos i)
      ((Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p.1 p.2)
    have hε_le_ε : ∀ i, ε ≤ ε_fn i := fun i ↦
      (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hε_le_δ : ∀ i j, ε ≤ δ_fn i j := fun i j ↦
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (i, j)))
    let K : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : Fin (m + 1), K_fn i
    let H_nat : ℕ → EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n) :=
      fun k ↦ if hk : k < m + 1 then H_fn ⟨k, hk⟩ else 1
    have hH_nat_out : ∀ k, k ≤ m + 1 → ∀ x ∉ K, prefixDiffeo H_nat k x = x := fun k hk x hx ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkm : k < m + 1 := hk
        have hxK : x ∉ K_fn ⟨k, hkm⟩ := fun h ↦ hx (mem_iUnion.mpr ⟨⟨k, hkm⟩, h⟩)
        simp only [prefixDiffeo, Diffeomorph.coe_mul, comp_apply, ih (Nat.le_of_succ_le hk),
          H_nat, hkm, ↓reduceDIte, hH_out ⟨k, hkm⟩ x hxK]
    have hH_nat_in : ∀ k, k ≤ m + 1 → ∀ (i : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin n)),
        x ∈ ball (p i) ε → prefixDiffeo H_nat k x = if i.val < k then x + (q i - p i) else x := by
      intro k hk i x hx
      induction k with
      | zero => simp [prefixDiffeo]
      | succ k ih =>
        have hkm : k < m + 1 := hk
        simp only [prefixDiffeo, Diffeomorph.coe_mul, comp_apply, ih (Nat.le_of_succ_le hk),
          H_nat, hkm, ↓reduceDIte]
        rcases lt_trichotomy i.val k with hik | hik | hik
        · have hik' : i.val < k + 1 := Nat.lt_succ_of_lt hik
          simp only [hik, hik', ↓reduceIte]
          have hx_q : x + (q i - p i) ∈ ball (q i) ε := by
            simpa only [mem_ball_iff_norm, show x + (q i - p i) - q i = x - p i by abel] using hx
          exact hH_out ⟨k, hkm⟩ _
            ((hδ_disj ⟨k, hkm⟩ i (Fin.ne_of_val_ne hik.ne)).2.notMem_of_mem_left
              (ball_subset_ball (hε_le_δ ⟨k, hkm⟩ i) hx_q))
        · have hik' : i.val < k + 1 := hik ▸ Nat.lt_succ_self k
          simp only [not_lt_of_ge hik.symm.le, hik', ↓reduceIte]
          have hieq : i = ⟨k, hkm⟩ := Fin.ext hik
          subst hieq; exact hH_in ⟨k, hkm⟩ x (ball_subset_ball (hε_le_ε ⟨k, hkm⟩) hx)
        · simp only [Nat.not_lt.mpr hik.le, Nat.not_lt.mpr hik, ↓reduceIte]
          exact hH_out ⟨k, hkm⟩ x
            ((hδ_disj ⟨k, hkm⟩ i (Fin.ne_of_val_ne hik.ne')).1.notMem_of_mem_left
              (ball_subset_ball (hε_le_δ ⟨k, hkm⟩ i) hx))
    exact ⟨ε, hε_pos', K, isCompact_iUnion hK_comp, iUnion_subset hK_sub,
      prefixDiffeo H_nat (m + 1), hH_nat_out (m + 1) le_rfl,
      fun i x hx ↦ by simpa [i.isLt] using hH_nat_in (m + 1) le_rfl i x hx⟩

/-- **Rearranging finite point sets by compactly supported translations**:
for `n ≥ 2`, an open connected subset `Ω ⊆ EuclideanSpace ℝ (Fin n)`, and injective tuples
`p, q : ι → EuclideanSpace ℝ (Fin n)` (`[Finite ι]`) with ranges contained in `Ω`, there exist
`ε > 0`, a compact subset `K ⊆ Ω`, and a `C^∞` diffeomorphism `H` of `EuclideanSpace ℝ (Fin n)`
fixing every point outside `K` such that `H x = x + (q i - p i)` on `ball (p i) ε` for every
`i : ι`. -/
theorem exists_diffeomorph_rearrange_points {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {ι : Type*} [Finite ι] (p q : ι → EuclideanSpace ℝ (Fin n))
    (hp_inj : Injective p) (hq_inj : Injective q)
    (hp_mem : Set.range p ⊆ Ω) (hq_mem : Set.range q ⊆ Ω) :
    ∃ ε > 0, ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ Ω ∧
      ∃ H : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, H x = x) ∧ (∀ i, ∀ x ∈ ball (p i) ε, H x = x + (q i - p i)) := by
  classical
  let instF := Fintype.ofFinite ι
  let m : ℕ := @Fintype.card ι instF
  let e : ι ≃ Fin m := @Fintype.equivFin ι instF
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · exact ⟨1, one_pos, ∅, isCompact_empty, empty_subset Ω, 1, fun _ _ ↦ rfl,
      fun i ↦ Fin.elim0 (Fin.cast hm0 (e i))⟩
  · let p' : Fin m → EuclideanSpace ℝ (Fin n) := p ∘ e.symm
    let q' : Fin m → EuclideanSpace ℝ (Fin n) := q ∘ e.symm
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
    have hΩ_inf : Ω.Infinite := @infinite_of_isOpen_nonempty _ _ _ hnt Ω hΩ_open
      ⟨p' ⟨0, hm_pos⟩,
        (range_comp_subset_range _ _).trans hp_mem (mem_range_self (⟨0, hm_pos⟩ : Fin m))⟩
    have hexists_fresh : ∀ k : ℕ, ∃ s : Fin k → EuclideanSpace ℝ (Fin n),
        Injective s ∧ Set.range s ⊆ Ω ∧ Disjoint (Set.range s) (Set.range p' ∪ Set.range q') := by
      intro k; induction k with
      | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp, by simp⟩
      | succ k ih =>
        obtain ⟨s, hs_inj, hs_mem, hs_disj⟩ := ih
        obtain ⟨x, hxΩ, hx_n⟩ := (hΩ_inf.sdiff
          ((Set.finite_range s).union ((Set.finite_range p').union (Set.finite_range q')))).nonempty
        refine ⟨Fin.snoc s x, fun i j hij ↦ ?_, ?_, ?_⟩
        · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
          · rfl
          · exact (hx_n (Or.inl ⟨_, hij.symm⟩)).elim
          · exact (hx_n (Or.inl ⟨_, hij⟩)).elim
          · exact congrArg Fin.castSucc (hs_inj hij)
        · rintro _ ⟨i, rfl⟩; induction i using Fin.lastCases
          · simpa using hxΩ
          · simpa using hs_mem (mem_range_self _)
        · rw [disjoint_left]; rintro _ ⟨i, rfl⟩ hmem; induction i using Fin.lastCases
          · exact hx_n (Or.inr (by simpa using hmem))
          · exact disjoint_left.mp hs_disj (mem_range_self _) (by simpa using hmem)
    obtain ⟨s, hs_inj, hs_mem, hs_disj⟩ := hexists_fresh m
    obtain ⟨ε₁, hε₁, K₁, hK₁_comp, hK₁_sub, H₁, hH₁_out, hH₁_in⟩ :=
      exists_diffeomorph_rearrange_disjoint_fin hn hΩ_open hΩ_conn p' s
        (hp_inj.comp e.symm.injective) hs_inj ((range_comp_subset_range _ _).trans hp_mem)
        hs_mem (hs_disj.symm.mono_left subset_union_left)
    obtain ⟨ε₂, hε₂, K₂, hK₂_comp, hK₂_sub, H₂, hH₂_out, hH₂_in⟩ :=
      exists_diffeomorph_rearrange_disjoint_fin hn hΩ_open hΩ_conn s q' hs_inj
        (hq_inj.comp e.symm.injective) hs_mem ((range_comp_subset_range _ _).trans hq_mem)
        (hs_disj.mono_right subset_union_right)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, K₁ ∪ K₂, hK₁_comp.union hK₂_comp,
      union_subset hK₁_sub hK₂_sub, H₂ * H₁, fun x hx ↦ ?_, fun i x hx ↦ ?_⟩
    · simp only [mem_union, not_or] at hx
      simp only [Diffeomorph.coe_mul, comp_apply, hH₁_out x hx.1, hH₂_out x hx.2]
    · have hp_eq : p i = p' (e i) := by simp [p']
      rw [hp_eq] at hx
      have h1 := hH₁_in (e i) x (ball_subset_ball (min_le_left _ _) hx)
      have hs_ball : H₁ x ∈ ball (s (e i)) ε₂ := by
        rw [h1, mem_ball_iff_norm, show x + (s (e i) - p' (e i)) - s (e i) = x - p' (e i) by abel]
        exact mem_ball_iff_norm.mp (ball_subset_ball (min_le_right _ _) hx)
      simp only [Diffeomorph.coe_mul, comp_apply]
      rw [hH₂_in (e i) (H₁ x) hs_ball, h1, hp_eq, show q i = q' (e i) by simp [q']]; abel

/-- **Sharpness counterexample for `n = 1`**: swapping `-e₀` and `+e₀` on
`EuclideanSpace ℝ (Fin 1)` is impossible via a compactly supported `C^∞` diffeomorphism of `ℝ¹`. -/
theorem not_exists_diffeomorph_rearrange_points_fin_one :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let p : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![(-e₀), e₀]
    let q : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, (-e₀)]
    ¬ ∃ ε > 0, ∃ K : Set (EuclideanSpace ℝ (Fin 1)), IsCompact K ∧ K ⊆ Set.univ ∧
      ∃ H : EuclideanSpace ℝ (Fin 1) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯ EuclideanSpace ℝ (Fin 1),
        (∀ x ∉ K, H x = x) ∧ (∀ i, ∀ x ∈ ball (p i) ε, H x = x + (q i - p i)) := by
  dsimp only; rintro ⟨ε, hε, K, hK, -, H, hH_out, hH_in⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![(-e₀), e₀]
  let q : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, (-e₀)]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let M : ℝ := max 2 (R + 1)
  have hM_gt_one : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_left 2 (R + 1))
  have hM_gt_R : R < M := lt_of_lt_of_le (lt_add_one R) (le_max_right 2 (R + 1))
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hneg_M_nK : (-M) • e₀ ∉ K := fun h ↦ by
    have hle := mem_closedBall_zero_iff.mp (hR h)
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_neg,
      abs_of_pos (by linarith : 0 < M)] at hle
    linarith
  let φ : ℝ → ℝ := fun t ↦ (H (t • e₀)) 0
  have hφ_cont : Continuous φ := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (H.continuous.comp (continuous_id.smul continuous_const))
  have hφ_inj : Injective φ := fun s t hst ↦ by
    have hH_eq : H (s • e₀) = H (t • e₀) := by ext i; rw [Fin.eq_zero i]; exact hst
    exact smul_left_injective ℝ (norm_ne_zero_iff.mp (by simp [he₀_norm])) (H.injective hH_eq)
  have hφ_neg_M : φ (-M) = -M := by dsimp only [φ]; rw [hH_out _ hneg_M_nK]; simp [e₀]
  have hφ_neg_one : φ (-1) = 1 := by
    have h0 := hH_in 0 (p 0) (mem_ball_self hε)
    have hp0 : p 0 = (-1 : ℝ) • e₀ := by simp [p]
    dsimp only [φ]; rw [← hp0, h0, add_sub_cancel]; simp
  have hφ_pos_one : φ 1 = -1 := by
    have h1 := hH_in 1 (p 1) (mem_ball_self hε)
    have hp1 : p 1 = (1 : ℝ) • e₀ := by simp [p]
    dsimp only [φ]; rw [← hp1, h1, add_sub_cancel]; simp
  obtain ⟨t₁, ht₁, hφt₁⟩ := intermediate_value_Icc (by linarith : -M ≤ -1) hφ_cont.continuousOn
    (by rw [hφ_neg_M, hφ_neg_one]; exact ⟨by linarith, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  obtain ⟨t₂, ht₂, hφt₂⟩ :=
    intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hφ_cont.continuousOn
      (by rw [hφ_pos_one, hφ_neg_one]; exact ⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have ht₁_lt : t₁ < -1 := lt_of_le_of_ne ht₁.2 fun h ↦ by
    rw [h, hφ_neg_one] at hφt₁; norm_num at hφt₁
  have ht₂_gt : -1 < t₂ := lt_of_le_of_ne ht₂.1 fun h ↦ by
    rw [← h, hφ_neg_one] at hφt₂; norm_num at hφt₂
  exact (ht₁_lt.trans ht₂_gt).ne (hφ_inj (hφt₁.trans hφt₂.symm))

end PointRearrangement

end EuclideanSpace

end
