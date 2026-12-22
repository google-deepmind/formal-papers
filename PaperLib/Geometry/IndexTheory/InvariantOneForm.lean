/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CompactLinearization
public import PaperLib.Geometry.IndexTheory.EquivariantModel
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.Calculus.DifferentialForm.Flow
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Invariant One-Form Adapted to Linearized Zero Neighborhoods

Constructs pairwise disjoint Bochner linearization charts around the finite zero locus of
`fundamentalVectorField I X` and an adapted global `expSubgroup IG X`-invariant smooth `1`-form.

## Main declarations

- `TauCeti.exists_linearization_and_invariant_oneForm`: existence of pairwise disjoint Bochner
  linearization charts around the zeros of `fundamentalVectorField I X` together with an adapted
  invariant smooth `1`-form.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

section AdaptedOneForm

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G] [CompactSpace G] [T2Space G] [BoundarylessManifold IG G]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [MulAction G M]
  [ContMDiffSMul IG I ∞ G M]

/-- **Pairwise disjoint linearization charts and global invariant `1`-form.**
Given the finite zero locus `s` of `fundamentalVectorField I X` on a compact boundaryless oriented
smooth manifold `(M, o)` of dimension `2(m' + 1)` and oriented bases `b p` of `T_p M` at each
`p ∈ s`, produces a uniform radius `r > 0`, pairwise disjoint orientation-preserving equivariant
linearization charts `e p` onto `{v | B p v v < r²}`, and a global smooth `1`-form `α` with
`L_{X_M} α = 0`, `α(X_M) > 0` on `M \ s`, and `α = (e p)^* (modelOneForm (B p) (T p))` on
`(e p).source` for every `p ∈ s`. -/
theorem exists_linearization_and_invariant_oneForm {m' : ℕ}
    (o : Manifold.Orientation I M (Fin (2 * (m' + 1)))) (X : GroupLieAlgebra IG G)
    (s : Finset M) (hs : ∀ p : M, p ∈ s ↔ fundamentalVectorField I X p = 0)
    (b : ∀ p ∈ s, Module.Basis (Fin (2 * (m' + 1))) ℝ E)
    (hb_or : ∀ p (hp : p ∈ s), (b p hp).orientation = o.orientationAt p) :
    let T : M → E →L[ℝ] E := fun p ↦ deriv (fun t : ℝ ↦
      (mfderiv I I (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • X) • y) p : E →L[ℝ] E)) 0
    ∃ (r : ℝ) (_ : 0 < r)
      (B : ∀ p ∈ s, E →L[ℝ] E →L[ℝ] ℝ)
      (b₁ : ∀ p ∈ s, Module.Basis (Fin (2 * (m' + 1))) ℝ E)
      (e : ∀ p ∈ s, OpenPartialHomeomorph M E)
      (α : SmoothForm I M ℝ 1),
      (∀ p (hp : p ∈ s), ∀ u v : E, B p hp u v = B p hp v u) ∧
      (∀ p (hp : p ∈ s), ∀ u : E, u ≠ 0 → 0 < B p hp u u) ∧
      (∀ p (hp : p ∈ s), ∀ u v : E, B p hp (T p u) v + B p hp u (T p v) = 0) ∧
      (∀ p (hp : p ∈ s), ∀ i j : Fin (2 * (m' + 1)),
        B p hp (b₁ p hp i) (b₁ p hp j) = if i = j then 1 else 0) ∧
      (∀ p (hp : p ∈ s), (b₁ p hp).orientation = (b p hp).orientation) ∧
      (∀ p (hp : p ∈ s), p ∈ (e p hp).source) ∧
      (∀ p (hp : p ∈ s), e p hp p = 0) ∧
      (∀ p (hp : p ∈ s), (e p hp).target = {v : E | B p hp v v < r ^ 2}) ∧
      (∀ p (hp : p ∈ s), ∀ q (hq : q ∈ s), p ≠ q →
        Disjoint (e p hp).source (e q hq).source) ∧
      (∀ p (hp : p ∈ s), ContMDiffOn I 𝓘(ℝ, E) ∞ (e p hp) (e p hp).source) ∧
      (∀ p (hp : p ∈ s), ContMDiffOn 𝓘(ℝ, E) I ∞ (e p hp).symm (e p hp).target) ∧
      (∀ p (hp : p ∈ s), ∀ y ∈ (e p hp).source,
        mfderiv I 𝓘(ℝ, E) (e p hp) y (fundamentalVectorField I X y) = T p (e p hp y)) ∧
      (∀ p (hp : p ∈ s), ∀ y ∈ (e p hp).source,
        Manifold.Orientation.IsOrientationPreservingAt o
          (Manifold.Orientation.model (I := 𝓘(ℝ, E)) (b₁ p hp).orientation
            (by simp [Module.finrank_eq_card_basis (b₁ p hp)])) (e p hp) y) ∧
      mlieDerivForm (fundamentalVectorField I X) α.val = 0 ∧
      (∀ y : M, y ∉ s → 0 < α.val y ![fundamentalVectorField I X y]) ∧
      (∀ p (hp : p ∈ s), ∀ y ∈ (e p hp).source,
        α.val y = mpullback I 𝓘(ℝ, E) (e p hp)
          (modelOneForm (B p hp) (T p) : RoughForm 𝓘(ℝ, E) E ℝ 1) y) := by
  classical
  intro T
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := I) ∞
  have : ContMDiffSMul IG I 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  let K := expSubgroup IG X
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_expSubgroup IG X).isCompact
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let V : (x : M) → TangentSpace I x := fundamentalVectorField I X
  let act (k : K) : M → M := fun y ↦ (k : G) • y
  have hact_md (k : K) (y : M) : MDifferentiableAt I I (act k) y :=
    (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := I) (n := 1) (k : G)).mdifferentiableAt
      one_ne_zero
  obtain ⟨U_disj, hU, hU_disj⟩ := s.finite_toSet.t2_separation
  choose B b₁ _ _ e₀ hBsymm hBpos hBinv hTskew hTcomm hb₁_orth hb₁_or
    hp_e₀ he₀_p _ he₀_smooth he₀_symm he₀_equiv he₀_vel he₀_or using
    fun p (hp : p ∈ s) ↦
      exists_bochner_linearization_chart IG I o X ((hs p).mp hp) (b p hp) (hb_or p hp)
  have hBnn (p : M) (hp : p ∈ s) (u : E) : 0 ≤ B p hp u u := by
    by_cases h : u = 0; · simp [h]
    · exact (hBpos p hp u h).le
  have hmd_e {p : M} (hp : p ∈ s) {y : M} (hy : y ∈ (e₀ p hp).source) :
      MDifferentiableAt I 𝓘(ℝ, E) (e₀ p hp) y :=
    ((he₀_smooth p hp y hy).contMDiffAt ((e₀ p hp).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  choose r₁ hr₁_pos hr₁_sub using fun p (hp : p ∈ s) ↦ by
    refine exists_bilinear_ball_subset (hBpos p hp)
      (((e₀ p hp).continuousOn_symm.isOpen_inter_preimage (e₀ p hp).open_target
        (hU p).2).mem_nhds ⟨he₀_p p hp ▸ (e₀ p hp).map_source (hp_e₀ p hp), ?_⟩)
    change (e₀ p hp).symm 0 ∈ U_disj p
    rw [← he₀_p p hp, (e₀ p hp).left_inv (hp_e₀ p hp)]; exact (hU p).1
  let r : ℝ := (insert 1 (s.attach.image fun p ↦ r₁ p.val p.property)).min'
      (Finset.insert_nonempty _ _)
  have hr_pos : 0 < r := (Finset.lt_min'_iff _ _).mpr fun _ hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    · rcases Finset.mem_image.mp hx with ⟨q, -, rfl⟩; exact hr₁_pos q.val q.property
  have hr_le (p : M) (hp : p ∈ s) : r ≤ r₁ p hp := Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩))
  let restr (p : M) (hp : p ∈ s) (R : ℝ) : OpenPartialHomeomorph M E :=
    ((e₀ p hp).symm.restrOpen {v : E | B p hp v v < R ^ 2}
      (isOpen_lt ((B p hp).continuous.clm_apply continuous_id) continuous_const)).symm
  have hball_sub {R : ℝ} (hR : 0 < R) (hRr : R ≤ r) (p : M) (hp : p ∈ s) :
      {v : E | B p hp v v < R ^ 2} ⊆ (e₀ p hp).target ∩ (e₀ p hp).symm ⁻¹' U_disj p := fun v hv ↦
    hr₁_sub p hp (hv.trans_le (sq_le_sq' (by linarith [hr₁_pos p hp]) (hRr.trans (hr_le p hp))))
  have hrestr_tgt {R : ℝ} (hR : 0 < R) (hRr : R ≤ r) (p : M) (hp : p ∈ s) :
      (restr p hp R).target = {v : E | B p hp v v < R ^ 2} :=
    inter_eq_right.mpr ((hball_sub hR hRr p hp).trans inter_subset_left)
  have hrestr_disj {R : ℝ} (hR : 0 < R) (hRr : R ≤ r) {p q : M} (hp : p ∈ s) (hq : q ∈ s)
      (hpq : p ≠ q) : Disjoint (restr p hp R).source (restr q hq R).source := by
    have hUsub (a : M) (ha : a ∈ s) : (restr a ha R).source ⊆ U_disj a := fun y hy ↦ by
      have h : (e₀ a ha).symm (e₀ a ha y) ∈ U_disj a := (hball_sub hR hRr a ha hy.2).2
      rwa [(e₀ a ha).left_inv hy.1] at h
    exact (hU_disj hp hq hpq).mono (hUsub p hp) (hUsub q hq)
  have hrestr_mem {R : ℝ} (hR : 0 < R) (p : M) (hp : p ∈ s) : p ∈ (restr p hp R).source :=
    ⟨hp_e₀ p hp, by change B p hp (e₀ p hp p) (e₀ p hp p) < R ^ 2
                    rw [he₀_p p hp, map_zero]; positivity⟩
  have hr8 : (r / 8) ^ 2 < (r / 4) ^ 2 := by nlinarith [sq_pos_of_pos hr_pos]
  have hr4 : (r / 4) ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_pos hr_pos]
  have hr2_pos : (0 : ℝ) < (r / 2) ^ 2 := by positivity
  obtain ⟨ρ, hρ_smooth, hρ_range, hρ1, hρ0⟩ := exists_smooth_radial_cutoff
  let χ (p : M) (hp : p ∈ s) (y : M) : ℝ :=
    if y ∈ (restr p hp r).source then ρ (B p hp (e₀ p hp y) (e₀ p hp y) / (r / 2) ^ 2) else 0
  have hχ_supp (p : M) (hp : p ∈ s) : tsupport (χ p hp) ⊆ (restr p hp r).source := by
    have hsub : {v : E | B p hp v v ≤ (3 / 4) * (r / 2) ^ 2} ⊆ (restr p hp r).target := fun _ hv ↦
      (hrestr_tgt hr_pos le_rfl p hp).symm ▸ lt_of_le_of_lt hv
        (show (3 / 4 : ℝ) * (r / 2) ^ 2 < r ^ 2 by nlinarith [sq_pos_of_pos hr_pos])
    refine (closure_minimal (fun y hy ↦ ?_)
      ((isCompact_closed_sublevel_bilinear (hBpos p hp) _).image_of_continuousOn
        ((restr p hp r).continuousOn_symm.mono hsub)).isClosed).trans
      (by rintro _ ⟨v, hv, rfl⟩; exact (restr p hp r).map_target (hsub hv))
    by_cases hys : y ∈ (restr p hp r).source
    · refine ⟨e₀ p hp y, ((div_lt_iff₀ hr2_pos).mp (lt_of_not_ge fun h ↦ hy ?_)).le,
        (e₀ p hp).left_inv hys.1⟩
      simp [χ, hys, hρ0 _ h]
    · exact absurd (by simp [χ, hys]) hy
  have hχ_smooth (p : M) (hp : p ∈ s) : ContMDiff I 𝓘(ℝ) ∞ (χ p hp) :=
    contMDiff_of_tsupport fun y hy ↦ by
      have hys := hχ_supp p hp hy
      exact ((hρ_smooth.comp (((B p hp).isBoundedBilinearMap.contDiff.comp
        (contDiff_id.prodMk contDiff_id)).div_const ((r / 2) ^ 2))).contMDiff.contMDiffAt.comp y
        ((he₀_smooth p hp y hys.1).contMDiffAt
          ((e₀ p hp).open_source.mem_nhds hys.1))).congr_of_eventuallyEq
        (eventually_of_mem ((restr p hp r).open_source.mem_nhds hys) fun z hz ↦ by simp [χ, hz])
  let η₀ (p : M) (hp : p ∈ s) : RoughForm 𝓘(ℝ, E) E ℝ 1 := modelOneForm (B p hp) (T p)
  let α_loc (p : M) (hp : p ∈ s) : SmoothForm I M ℝ 1 :=
    ⟨fun y ↦ χ p hp y • mpullback I 𝓘(ℝ, E) (e₀ p hp) (η₀ p hp) y,
      (by rw [isSmoothForm_def]
          exact (hχ_smooth p hp).contMDiffOn.smul_section_of_tsupport
            (restr p hp r).open_source (hχ_supp p hp) fun y hy ↦
              (((isSmoothForm_modelSpace_iff.mpr (contDiff_modelOneForm (B p hp) (T p))).contMDiff
                (e₀ p hp y)).mpullback_form ((he₀_smooth p hp y hy.1).contMDiffAt
                ((e₀ p hp).open_source.mem_nhds hy.1)) (by simp)).contMDiffWithinAt :
        IsSmoothForm I ∞ _).mem_smoothBundleForms⟩
  have hχ1 (p : M) (hp : p ∈ s) {y : M} (hy : y ∈ (restr p hp r).source)
      (hle : B p hp (e₀ p hp y) (e₀ p hp y) ≤ (r / 4) ^ 2) : χ p hp y = 1 := by
    simp only [χ, hy, ↓reduceIte]
    exact hρ1 _ ⟨by linarith [div_nonneg (hBnn p hp (e₀ p hp y)) hr2_pos.le],
      (div_le_iff₀ hr2_pos).mpr (by nlinarith)⟩
  have hα_loc_nn (p : M) (hp : p ∈ s) (y : M) : 0 ≤ (α_loc p hp).val y ![V y] := by
    by_cases hys : y ∈ (restr p hp r).source
    · change 0 ≤ χ p hp y * mpullback I 𝓘(ℝ, E) (e₀ p hp) (η₀ p hp) y ![V y]
      rw [mpullback_apply_one, he₀_vel p hp y hys.1]
      change 0 ≤ χ p hp y * modelOneForm (B p hp) (T p) (e₀ p hp y) ![T p (e₀ p hp y)]
      rw [modelOneForm_apply]
      exact mul_nonneg (by simp only [χ, hys, ↓reduceIte]; exact (hρ_range _).1) (hBnn p hp _)
    · change 0 ≤ χ p hp y * _; simp [χ, hys]
  let U_in : Set M := ⋃ p : s, (restr p.val p.property (r / 4)).source
  have hU_in_open : IsOpen U_in :=
      isOpen_iUnion fun p ↦ (restr p.val p.property (r / 4)).open_source
  let F_in : Set M :=
      ⋃ p : s, (e₀ p.val p.property).symm '' {v : E | B p.val p.property v v ≤ (r / 8) ^ 2}
  have hF_in_closed : IsClosed F_in := isClosed_iUnion_of_finite fun p ↦
    ((isCompact_closed_sublevel_bilinear (hBpos p.val p.property) _).image_of_continuousOn
      ((e₀ p.val p.property).continuousOn_symm.mono fun _ hv ↦
        (hball_sub hr_pos le_rfl p.val p.property (lt_of_le_of_lt hv (hr8.trans hr4))).1)).isClosed
  have hF_sub_U : F_in ⊆ U_in := fun _ hyF ↦ by
    obtain ⟨⟨p, hp⟩, v, hv, rfl⟩ := mem_iUnion.mp hyF
    have hvt := (hball_sub hr_pos le_rfl p hp (lt_of_le_of_lt hv (hr8.trans hr4))).1
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, (e₀ p hp).map_target hvt, ?_⟩
    change B p hp (e₀ p hp ((e₀ p hp).symm v)) (e₀ p hp ((e₀ p hp).symm v)) < (r / 4) ^ 2
    rw [(e₀ p hp).right_inv hvt]; exact lt_of_le_of_lt hv hr8
  have haway : ∀ x ∈ U_inᶜ, ∃ (β : SmoothForm I M ℝ 1) (N : Set M), IsOpen N ∧ x ∈ N ∧
      (∀ y : M, 0 ≤ β.val y ![V y]) ∧ (∀ y ∈ N, 0 < β.val y ![V y]) ∧
          (∀ y ∈ F_in, β.val y = 0) := by
    intro x hxC
    let vx : E := V x
    have hvx : vx ≠ 0 := fun h0 ↦
      hxC (mem_iUnion.mpr ⟨⟨x, (hs x).mpr h0⟩, hrestr_mem (by positivity) x ((hs x).mpr h0)⟩)
    obtain ⟨g, -, hgV⟩ := exists_dual_vector ℝ vx (norm_ne_zero_iff.mpr hvx)
    let η : RoughForm 𝓘(ℝ, E) E ℝ 1 :=
      fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) g
    let ψ (y : M) : ℝ := mpullback I 𝓘(ℝ, E) (extChartAt I x) η y ![V y]
    have hη_mod : IsSmoothForm 𝓘(ℝ, E) ∞ η := isSmoothForm_modelSpace_iff.mpr contDiff_const
    have hψ_x : 0 < ψ x := by
      change 0 < mpullback I 𝓘(ℝ, E) (extChartAt I x) η x ![V x]
      rw [mpullback_apply_one, mfderiv_extChartAt_self]
      change 0 < ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) g ![vx]
      simpa [ContinuousAlternatingMap.ofSubsingleton_apply_apply, hgV] using norm_pos_iff.mpr hvx
    have hψ_cont : ContinuousAt ψ x := by
      have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ mpullback I 𝓘(ℝ, E) (extChartAt I x) η y
          (fun _ : Fin 1 ↦ V y)) x := by
        simpa using ((mdifferentiableAt_totalSpace_iff _ _).mp
          ((((hη_mod.contMDiff (extChartAt I x x)).mpullback_form
            (contMDiffAt_extChartAt (I := I) (x := x) (n := ∞)) (by simp)).mdifferentiableAt
              (by simp)).continuousAlternatingMap_bundle_apply (b := id) fun _ : Fin 1 ↦
            (contMDiff_fundamentalVectorField (I := IG) (I' := I) (m := 1) (n := ∞)
              (by simp) X x).mdifferentiableAt one_ne_zero)).2
      exact (show (fun y ↦ mpullback I 𝓘(ℝ, E) (extChartAt I x) η y (fun _ : Fin 1 ↦ V y)) = ψ by
        funext y; dsimp only [ψ]; congr 1; funext i; fin_cases i; rfl) ▸ hmd.continuousAt
    obtain ⟨W, hW_sub, hW_open, hxW⟩ :=
      mem_nhds_iff.mp (hψ_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hψ_x))
    obtain ⟨ϕ, -, hϕ_supp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
      (((hW_open.inter (isOpen_extChartAt_source (I := I) x)).inter
        hF_in_closed.isOpen_compl).mem_nhds
          ⟨⟨hxW, mem_extChartAt_source (I := I) x⟩, fun h ↦ hxC (hF_sub_U h)⟩)
    refine ⟨⟨fun y ↦ ϕ y • mpullback I 𝓘(ℝ, E) (extChartAt I x) η y,
        (by rw [isSmoothForm_def]
            exact ϕ.contMDiff.contMDiffOn.smul_section_of_tsupport
              (isOpen_extChartAt_source (I := I) x) (hϕ_supp.trans fun _ hy ↦ hy.1.2) fun y hy ↦
                ((hη_mod.contMDiff (extChartAt I x y)).mpullback_form
                  (contMDiffAt_extChartAt' (I := I) (n := ∞)
                    (by simpa only [extChartAt_source] using hy)) (by simp)).contMDiffWithinAt :
          IsSmoothForm I ∞ _).mem_smoothBundleForms⟩,
      {y : M | 0 < ϕ y} ∩ W, (isOpen_lt continuous_const ϕ.continuous).inter hW_open,
      ⟨by change 0 < ϕ x; rw [ϕ.eq_one]; exact zero_lt_one, hxW⟩, fun y ↦ ?_,
      fun y hy ↦ mul_pos hy.1 (hW_sub hy.2), fun y hyF ↦ by
        change ϕ y • _ = 0
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ (hϕ_supp h).2 hyF), zero_smul]⟩
    by_cases hy : y ∈ tsupport ϕ
    · exact mul_nonneg ϕ.nonneg (hW_sub (hϕ_supp hy).1.1).le
    · change 0 ≤ ϕ y * ψ y; rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  choose β_pt N_pt hN_open hxN hβ_nn' hβ_pos' hβ_zero' using haway
  obtain ⟨t, ht_cov⟩ := hU_in_open.isClosed_compl.isCompact.elim_finite_subcover
    (fun x : {x // x ∈ U_inᶜ} ↦ N_pt x.val x.property) (fun x ↦ hN_open x.val x.property)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxN x hx⟩)
  let α₀ : SmoothForm I M ℝ 1 :=
      (∑ p ∈ s.attach, α_loc p.val p.property) + ∑ x ∈ t, β_pt x.val x.property
  have hα₀_ev (y : M) (v : Fin 1 → TangentSpace I y) :
      α₀.val y v = (∑ p ∈ s.attach, (α_loc p.val p.property).val y v) +
          ∑ x ∈ t, (β_pt x.val x.property).val y v := by
    dsimp only [α₀]
    rw [Submodule.coe_add, Pi.add_apply, add_apply, Submodule.coe_sum,
      Submodule.coe_sum]
    simp [Finset.sum_apply]
  have hα₀_nn (y : M) : 0 ≤ α₀.val y ![V y] := by
    rw [hα₀_ev]
    exact add_nonneg (Finset.sum_nonneg fun p _ ↦ hα_loc_nn p.val p.property y)
      (Finset.sum_nonneg fun x _ ↦ hβ_nn' x.val x.property y)
  have hα₀_pos (y : M) (hys : y ∉ s) : 0 < α₀.val y ![V y] := by
    rw [hα₀_ev]
    by_cases hyU : y ∈ U_in
    · obtain ⟨⟨p, hp⟩, hy_src, hy_lt⟩ := mem_iUnion.mp hyU
      have hTne : T p (e₀ p hp y) ≠ 0 := fun h0 ↦ hys <| (hs y).mpr <| by
        have hs' := ((he₀_symm p hp _ ((e₀ p hp).map_source hy_src)).contMDiffAt
          ((e₀ p hp).open_target.mem_nhds ((e₀ p hp).map_source hy_src))).mdifferentiableAt
            (by simp)
        have hev : ((e₀ p hp).symm ∘ e₀ p hp) =ᶠ[𝓝 y] id :=
          eventually_of_mem ((e₀ p hp).open_source.mem_nhds hy_src) fun _ hz ↦ (e₀ p hp).left_inv hz
        have h1 := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L (V y))
          ((hasMFDerivAt_id (I := I) (x := y)).mfderiv.symm.trans
            ((hs'.hasMFDerivAt.comp y (hmd_e hp hy_src).hasMFDerivAt).congr_of_eventuallyEq
              hev.symm).mfderiv)
        rw [ContinuousLinearMap.id_apply] at h1
        change V y = mfderiv 𝓘(ℝ, E) I (e₀ p hp).symm (e₀ p hp y)
          (mfderiv I 𝓘(ℝ, E) (e₀ p hp) y (V y)) at h1
        rw [he₀_vel p hp y hy_src, h0] at h1; exact h1.trans (map_zero _)
      have hterm : 0 < (α_loc p hp).val y ![V y] := by
        change 0 < χ p hp y * mpullback I 𝓘(ℝ, E) (e₀ p hp) (η₀ p hp) y ![V y]
        rw [hχ1 p hp ⟨hy_src, lt_trans hy_lt hr4⟩ (le_of_lt hy_lt), one_mul,
          mpullback_apply_one, he₀_vel p hp y hy_src]
        change 0 < modelOneForm (B p hp) (T p) (e₀ p hp y) ![T p (e₀ p hp y)]
        rw [modelOneForm_apply]; exact hBpos p hp _ hTne
      exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun q _ ↦ hα_loc_nn q.val q.property y)
        ⟨⟨p, hp⟩, Finset.mem_attach s ⟨p, hp⟩, hterm⟩)
        (Finset.sum_nonneg fun x _ ↦ hβ_nn' x.val x.property y)
    · obtain ⟨x, hxt, hyN⟩ := mem_iUnion₂.mp (ht_cov hyU)
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun q _ ↦ hα_loc_nn q.val q.property y)
        (Finset.sum_pos' (fun z _ ↦ hβ_nn' z.val z.property y) ⟨x, hxt, hβ_pos' x.val x.property y
            hyN⟩)
  have hchart_jets (x₀ : M) :
      let s₀ := (extChartAt I x₀).target
      let F : K → E → (E [⋀^Fin 1]→L[ℝ] ℝ) := fun k z ↦
        RoughForm.inChartAt (I := I) (mpullback I I (act k) α₀.val) x₀ z
      (∀ k : K, ContDiffOn ℝ ∞ (F k) s₀) ∧
      (∀ n : ℕ, ContinuousOn (fun p : K × E ↦ iteratedFDeriv ℝ n (F p.1) p.2) (univ ×ˢ s₀)) := by
    intro s₀ F
    have hs₀ := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
    have hfstK : Continuous fun p : K × E ↦ (p.1 : G) := continuous_subtypeVal.comp continuous_fst
    have hloc (k₀ : K) (z₀ : E) (hz₀ : z₀ ∈ s₀) :
        ∃ Ψ : EG × E → E [⋀^Fin 1]→L[ℝ] ℝ, ContDiffAt ℝ ∞ Ψ (extChartAt IG (k₀ : G) (k₀ : G), z₀) ∧
          ∃ U W, IsOpen U ∧ IsOpen W ∧ k₀ ∈ U ∧ z₀ ∈ W ∧
            ∀ k ∈ U, ∀ z ∈ W, F k z = Ψ (extChartAt IG (k₀ : G) (k : G), z) := by
      let w₀ : M := (k₀ : G) • (extChartAt I x₀).symm z₀
      let Φ (p : EG × E) : E :=
        extChartAt I w₀ ((extChartAt IG (k₀ : G)).symm p.1 • (extChartAt I x₀).symm p.2)
      let Ψ (p : EG × E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
        (RoughForm.inChartAt (I := I) α₀.val w₀ (Φ p)).compContinuousLinearMap
          (fderiv ℝ (fun z ↦ Φ (p.1, z)) p.2)
      have hΦ : ContDiffAt ℝ ∞ Φ (extChartAt IG (k₀ : G) (k₀ : G), z₀) :=
        contDiffAt_smul_in_charts (k₀ : G) x₀ hz₀
      have hΨ : ContDiffAt ℝ ∞ Ψ (extChartAt IG (k₀ : G) (k₀ : G), z₀) := by
        have hαw₀ : ContDiffAt ℝ ∞ (RoughForm.inChartAt (I := I) α₀.val w₀)
            (Φ (extChartAt IG (k₀ : G) (k₀ : G), z₀)) :=
          (show Φ (extChartAt IG (k₀ : G) (k₀ : G), z₀) = extChartAt I w₀ w₀ by simp [Φ, w₀]) ▸
            (α₀.isSmoothForm.contDiffWithinAt_inChartAt_self w₀).contDiffAt
              (mem_of_superset ((isOpen_extChartAt_target_of_boundaryless w₀).mem_nhds
                (mem_extChartAt_target w₀)) (extChartAt_target_subset_range w₀))
        exact ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
          (𝕜 := ℝ) (E := E) (F := E) (G := ℝ) (ι := Fin 1) ∞).contDiffAt.comp _
            (contDiffAt_fderiv_slice hΦ)).clm_apply (hαw₀.comp _ hΦ)
      have hS := ((hfstK.continuousOn.smul ((continuousOn_extChartAt_symm x₀).comp continuousOn_snd
        fun _ (h : _ ∈ (univ : Set K) ×ˢ s₀) ↦ h.2)).isOpen_inter_preimage
          (isOpen_univ.prod hs₀) (isOpen_extChartAt_source (I := I) w₀)).inter
        ((isOpen_extChartAt_source (I := IG) (k₀ : G)).preimage hfstK)
      obtain ⟨U, W, hU, hW, hk₀, hz₀', hsub⟩ := isOpen_prod_iff.mp hS k₀ z₀
        ⟨⟨⟨trivial, hz₀⟩, by simp [w₀]⟩, mem_extChartAt_source (k₀ : G)⟩
      refine ⟨Ψ, hΨ, U, W, hU, hW, hk₀, hz₀', fun k hk z hz ↦ ?_⟩
      obtain ⟨⟨⟨-, hzs⟩, hws⟩, hks⟩ := hsub (show (k, z) ∈ U ×ˢ W from ⟨hk, hz⟩)
      have hslice : (fun z' ↦ Φ (extChartAt IG (k₀ : G) (k : G), z')) =
          extChartAt I w₀ ∘ act k ∘ (extChartAt I x₀).symm := by
        funext z'; simp only [Φ, act, Function.comp_apply]
        rw [(extChartAt IG (k₀ : G)).left_inv (hks : (k : G) ∈ _)]
      dsimp only [F]
      rw [RoughForm.inChartAt_mpullback_eq_compContinuousLinearMap α₀.val x₀ w₀ hzs
          (hact_md k _) hws]
      simp only [Ψ, hslice, congrFun hslice z, fderivWithin_of_mem_nhds
        (mem_of_superset (hs₀.mem_nhds hzs) (extChartAt_target_subset_range x₀)),
        Function.comp_apply]
    refine ⟨fun k z₀ hz₀ ↦ ?_, fun n ⟨k₀, z₀⟩ ⟨_, hz₀⟩ ↦ ?_⟩
    · obtain ⟨Ψ, hΨ, _, W, _, hW, hk, hz, heq⟩ := hloc k z₀ hz₀
      exact ((hΨ.comp z₀ (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
        (eventually_of_mem (hW.mem_nhds hz) (heq k hk))).contDiffWithinAt
    · obtain ⟨Ψ, hΨ, U, W, hU, hW, hk, hz, heq⟩ := hloc k₀ z₀ hz₀
      refine ((ContinuousAt.comp (g := fun p : EG × E ↦ iteratedFDeriv ℝ n (fun z ↦ Ψ (p.1, z)) p.2)
        (f := fun q : K × E ↦ (extChartAt IG (k₀ : G) (q.1 : G), q.2))
        (continuousAt_iteratedFDeriv_slice hΨ n)
        ((ContinuousAt.comp (g := extChartAt IG (k₀ : G)) (f := fun q : K × E ↦ (q.1 : G))
          (continuousAt_extChartAt (I := IG) (k₀ : G)) hfstK.continuousAt).prodMk
          continuousAt_snd)).congr ?_).continuousWithinAt
      filter_upwards [(hU.prod hW).mem_nhds ⟨hk, hz⟩] with ⟨k, z⟩ ⟨hk', hz'⟩
      exact ((EventuallyEq.iteratedFDeriv (𝕜 := ℝ)
        (eventually_of_mem (hW.mem_nhds hz') (heq k hk')) n).self_of_nhds).symm
  let pullAt (y : M) (k : K) : E [⋀^Fin 1]→L[ℝ] ℝ := mpullback I I (act k) α₀.val y
  have hcont_k (y : M) : Continuous (pullAt y) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) (E [⋀^Fin 1]→L[ℝ] ℝ) 0).continuous.comp
      (((hchart_jets y).2 0).comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨trivial, mem_extChartAt_target y⟩)).congr fun k ↦ by
      simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
        iteratedFDeriv_zero_apply, pullAt]
      exact RoughForm.inChartAt_extChartAt_self _ y
  have hint_k (y : M) : Integrable (pullAt y) (haarProb K) :=
    integrable_continuousMap K ⟨pullAt y, hcont_k y⟩
  have hint_clm {y : M} (L : E →L[ℝ] E) :
      (∫ k : K, pullAt y k ∂haarProb K).compContinuousLinearMap L =
        ∫ k : K, (pullAt y k).compContinuousLinearMap L ∂haarProb K :=
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (E := E) (E' := E)
      (F := ℝ) (ι := Fin 1) L).integral_comp_comm (hint_k y)).symm
  let α_rough : RoughForm I M ℝ 1 := fun y ↦ (∫ k : K, pullAt y k ∂haarProb K : E [⋀^Fin 1]→L[ℝ] ℝ)
  have hα_smooth : IsSmoothForm I ∞ α_rough := by
    refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x₀ ↦ ?_
    have hs₀ := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
    have hnh := hs₀.mem_nhds (mem_extChartAt_target x₀)
    refine ((((contDiffOn_integral_of_continuous_jets (μ := haarProb K) hs₀
      (hchart_jets x₀).1 (hchart_jets x₀).2) _ (mem_extChartAt_target x₀)).contDiffAt
        hnh).congr_of_eventuallyEq (eventually_of_mem hnh fun z _ ↦ ?_)).contDiffWithinAt
    let L : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z
    rw [show α_rough.inChartAt x₀ z =
        (∫ k : K, pullAt ((extChartAt I x₀).symm z) k ∂haarProb K).compContinuousLinearMap L by
      ext v; rw [RoughForm.inChartAt_apply]; rfl, hint_clm L]
    exact integral_congr_ae (Eventually.of_forall fun k ↦ by
      ext v; rw [RoughForm.inChartAt_apply]; rfl)
  let α : SmoothForm I M ℝ 1 := ⟨α_rough, hα_smooth.mem_smoothBundleForms⟩
  have hα_Kinv (h : K) : mpullback I I (act h) α.val = α.val := by
    funext x
    let L : E →L[ℝ] E := mfderiv I I (act h) x
    rw [mpullback_apply_eq_compContinuousLinearMapCLM]
    change (∫ k : K, pullAt (act h x) k ∂haarProb K).compContinuousLinearMap L =
      ∫ k : K, pullAt x k ∂haarProb K
    rw [hint_clm L]
    have hshift (k : K) : (pullAt (act h x) k).compContinuousLinearMap L = pullAt x (k * h) := by
      have h1 := mpullback_apply_eq_compContinuousLinearMapCLM (I := I) (I' := I) (act h)
        (mpullback I I (act k) α₀.val) x
      change mpullback I I (act h) (mpullback I I (act k) α₀.val) x =
        (pullAt (act h x) k).compContinuousLinearMap L at h1
      rw [← h1, ← mpullback_comp_at (I := I) (I' := I) (I'' := I) (hact_md h x) (hact_md k _),
        show act k ∘ act h = act (k * h) from funext fun z ↦ by simp [act, mul_smul]]
    simp_rw [hshift]; exact integral_mul_right_eq_self (μ := haarProb K) (pullAt x) h
  have hr8_pos : 0 < r / 8 := by positivity
  have hr8_le : r / 8 ≤ r := by linarith
  let e (p : M) (hp : p ∈ s) := restr p hp (r / 8)
  have hα₀_on_e (p : M) (hp : p ∈ s) (y : M) (hy : y ∈ (e p hp).source) :
      α₀.val y = mpullback I 𝓘(ℝ, E) (e p hp) (η₀ p hp) y := by
    have hy1 : y ∈ (restr p hp r).source := ⟨hy.1, lt_trans hy.2 (hr8.trans hr4)⟩
    have hyle : B p hp (e₀ p hp y) (e₀ p hp y) ≤ (r / 8) ^ 2 := le_of_lt hy.2
    have hyF : y ∈ F_in := mem_iUnion.mpr ⟨⟨p, hp⟩, e₀ p hp y, hyle, (e₀ p hp).left_inv hy.1⟩
    ext v
    rw [hα₀_ev, Finset.sum_eq_zero (s :=
        t) fun x _ ↦ by rw [hβ_zero' x.val x.property y hyF]; rfl, add_zero,
      Finset.sum_eq_single ⟨p, hp⟩]
    · change (χ p hp y • mpullback I 𝓘(ℝ, E) (e₀ p hp) (η₀ p hp) y) v = _
      rw [hχ1 p hp hy1 (lt_trans hy.2 hr8).le, one_smul]; rfl
    · intro q _ hqp
      have hy_not := disjoint_right.mp
        (hrestr_disj hr_pos le_rfl q.property hp fun h ↦ hqp (Subtype.ext h)) hy1
      change (χ q.val q.property y • mpullback I 𝓘(ℝ, E) (e₀ q.val q.property)
          (η₀ q.val q.property) y) v = 0
      simp [χ, hy_not]
    · intro h; exact (h (Finset.mem_attach s ⟨p, hp⟩)).elim
  refine ⟨r / 8, hr8_pos, B, b₁, e, α, hBsymm, hBpos, hTskew, hb₁_orth, hb₁_or,
    fun p hp ↦ hrestr_mem hr8_pos p hp, he₀_p, fun p hp ↦ hrestr_tgt hr8_pos hr8_le p hp,
    fun p hp q hq hpq ↦ hrestr_disj hr8_pos hr8_le hp hq hpq,
    fun p hp ↦ (he₀_smooth p hp).mono fun _ hy ↦ hy.1,
    fun p hp ↦ (he₀_symm p hp).mono fun v hv ↦
      (hball_sub hr8_pos hr8_le p hp ((hrestr_tgt hr8_pos hr8_le p hp) ▸ hv)).1,
    fun p hp y hy ↦ he₀_vel p hp y hy.1, fun p hp y hy ↦ he₀_or p hp y hy.1, ?_, ?_, ?_⟩
  · funext y
    let γ (t : ℝ) : K := ⟨mulInvariantExp (I := IG) (G := G) (t • X), mem_expSubgroup_exp IG X t⟩
    let ψ (t : ℝ) (x : M) := act (γ t) x
    let F (p : ℝ × E) := extChartAt I y (ψ p.1 ((extChartAt I y).symm p.2))
    let W : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm V (range I)
    let z₀ := extChartAt I y y
    have hz₀ := (isOpen_extChartAt_target_of_boundaryless (I := I) y).mem_nhds
      (mem_extChartAt_target y)
    have hr : range I ∈ 𝓝 z₀ := mem_of_superset hz₀ (extChartAt_target_subset_range y)
    have hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) :=
      ((contMDiff_mulInvariantExp_smul (I := IG) (G := G) X).comp contMDiff_fst).smul contMDiff_snd
    have hF : ContDiffAt ℝ ∞ F (0, z₀) := by
      have hs' := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) y _
        (mem_extChartAt_target y)).contMDiffAt hz₀
      have hc := (contMDiffAt_extChartAt (I := I) (n := ∞) (x := y)).comp_of_eq
        ((hψ (0, y)).comp_of_eq (contMDiffAt_fst.prodMk (hs'.comp (0, z₀) contMDiffAt_snd))
          (Prod.ext rfl (extChartAt_to_inv y))) (by simp [ψ, act, γ, z₀])
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hc
    have hF0 : (fun z : E ↦ F (0, z)) =ᶠ[𝓝 z₀] id :=
      eventually_of_mem hz₀ fun z hz ↦ by simpa [F, ψ, act, γ] using (extChartAt I y).right_inv hz
    have hF0' : F (0, z₀) = z₀ := hF0.self_of_nhds
    have hvel : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun u ↦ F (u, z)) (W z) 0 := by
      filter_upwards [hz₀] with z hz
      have h0 : ψ 0 ((extChartAt I y).symm z) = (extChartAt I y).symm z := by simp [ψ, act, γ]
      have hsrc : ψ 0 ((extChartAt I y).symm z) ∈ (extChartAt I y).source :=
        h0.symm ▸ (extChartAt I y).map_target hz
      refine ((isMIntegralCurve_mulInvariantExp_smul_smul (I := IG) (I' := I) X
        ((extChartAt I y).symm z) 0).hasDerivAt_extChartAt_comp hsrc).congr_deriv ?_
      change tangentCoordChange I _ y _ (V _) =
        VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm V (range I) z
      conv_rhs => rw [← (extChartAt I y).right_inv hz, ← h0]
      rw [VectorField.mpullbackWithin_extChartAt_symm_apply V hsrc]; rfl
    have hflat := hasDerivAt_compContinuousLinearMap_fderiv
      («ω» := fun _ ↦ RoughForm.inChartAt (I := I) α.val y) (ψ := fun u z ↦ F (u, z))
      (X := fun _ ↦ W) (x := z₀) (t := 0)
      (by rw [hF0']
          exact (((α.isSmoothForm.contDiffWithinAt_inChartAt_self y).differentiableWithinAt
            (by simp)).differentiableAt hr).comp (0, z₀) differentiableAt_snd)
      (by rw [hF0']; exact hvel.self_of_nhds)
      (by rw [hF0', hF0.fderiv_eq, fderiv_id, ContinuousLinearMap.comp_id]
          exact ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
            (by simpa only [minSmoothness_of_isRCLikeNormedField] using hF.of_le (by simp)) hvel)
    let αy : E [⋀^Fin 1]→L[ℝ] ℝ := α.val y
    have hev : (fun u : ℝ ↦ (RoughForm.inChartAt (I :=
        I) α.val y (F (u, z₀))).compContinuousLinearMap
        (fderiv ℝ (fun z ↦ F (u, z)) z₀)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ αy := by
      have hmem : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u y ∈ (extChartAt I y).source :=
        (hψ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source (I := I) y).mem_nhds (by simp [ψ, act, γ]))
      filter_upwards [hmem] with u hu
      change (RoughForm.inChartAt (I := I) α.val y (F (u, z₀))).compContinuousLinearMap
        (fderiv ℝ (fun z ↦ F (u, z)) z₀) = α.val y
      rw [← congrFun (hα_Kinv (γ u)) y,
        RoughForm.mpullback_eq_compContinuousLinearMap α.val y (hact_md (γ u) y) hu,
        show F (u, z₀) = extChartAt I y (ψ u y) by simp [F, z₀], fderivWithin_of_mem_nhds hr]
      rfl
    have hu := hflat.unique ((hasDerivAt_const (0 : ℝ) αy).congr_of_eventuallyEq hev)
    rw [deriv_const, zero_add, hF0', hF0.fderiv_eq, fderiv_id] at hu
    change mlieDerivForm V α.val y = 0; rw [mlieDerivForm_def]
    change lieDerivFormWithin W (RoughForm.inChartAt (I := I) α.val y) (range I) z₀ = 0
    rw [lieDerivFormWithin_def, fderivWithin_of_mem_nhds hr, fderivWithin_of_mem_nhds hr,
      ← lieDerivForm_def]
    ext v; simpa using congrArg (fun η ↦ η v) hu
  · intro x hxs
    let ev : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ E ℝ ![V x]
    have hev (k : K) : ev (pullAt x k) = α₀.val ((k : G) • x) ![V ((k : G) • x)] := by
      change mpullback I I (act k) α₀.val x ![V x] = _
      rw [mpullback_apply_one, mfderiv_smul_fundamentalVectorField_expSubgroup IG X k x]
    change 0 < ev (∫ k : K, pullAt x k ∂haarProb K)
    rw [← ev.integral_comp_comm (hint_k x)]
    refine (ev.continuous.comp (hcont_k x)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := (1 : K)) (HasCompactSupport.of_compactSpace _)
      (fun k ↦ by change 0 ≤ ev (pullAt x k); rw [hev]; exact hα₀_nn _) ?_
    change ev (pullAt x 1) ≠ 0; rw [hev]
    change α₀.val ((1 : G) • x) ![V ((1 : G) • x)] ≠ 0; rw [one_smul]; exact (hα₀_pos x hxs).ne'
  · intro p hp y hy
    let α₀y : E [⋀^Fin 1]→L[ℝ] ℝ := α₀.val y
    have hinv (k : K) : pullAt y k = α₀y := by
      obtain ⟨hsrc, heq⟩ := he₀_equiv p hp k y hy.1
      have hky : (k : G) • y ∈ (e p hp).source := ⟨hsrc, by
        change B p hp (e₀ p hp ((k : G) • y)) (e₀ p hp ((k : G) • y)) < (r / 8) ^ 2
        rw [heq, hBinv p hp k]; exact hy.2⟩
      let σk : E →L[ℝ] E := expIsotropyRep IG I X ((hs p).mp hp) k
      have hcomp : (fun z : M ↦ e₀ p hp ((k : G) • z)) =ᶠ[𝓝 y] fun z : M ↦ σk (e₀ p hp z) :=
        eventually_of_mem ((e₀ p hp).open_source.mem_nhds hy.1) fun z hz ↦ (he₀_equiv p hp k z hz).2
      have hderiv := ((hmd_e hp hsrc).hasMFDerivAt.comp y
        (hact_md k y).hasMFDerivAt).mfderiv.symm.trans (hcomp.mfderiv_eq.trans
          (σk.hasFDerivAt.hasMFDerivAt.comp y (hmd_e hp hy.1).hasMFDerivAt).mfderiv)
      change mpullback I I (act k) α₀.val y = α₀.val y
      ext v
      let w : E := mfderiv I 𝓘(ℝ, E) (e₀ p hp) y (v 0)
      rw [show v = ![v 0] by funext i; fin_cases i; rfl, mpullback_apply_one,
        hα₀_on_e p hp _ hky, hα₀_on_e p hp y hy]
      change mpullback I 𝓘(ℝ, E) (e₀ p hp) (η₀ p hp) ((k : G) • y) ![_] =
        mpullback I 𝓘(ℝ, E) (e₀ p hp) (η₀ p hp) y ![v 0]
      rw [mpullback_apply_one, mpullback_apply_one,
        show mfderiv I 𝓘(ℝ, E) (e₀ p hp) ((k : G) • y) (mfderiv I I (act k) y (v 0)) = σk w from
          congrArg (fun L : E →L[ℝ] E ↦ L (v 0)) hderiv]
      change modelOneForm (B p hp) (T p) (e₀ p hp ((k : G) • y)) ![σk w] =
        modelOneForm (B p hp) (T p) (e₀ p hp y) ![w]
      rw [modelOneForm_apply, modelOneForm_apply, heq,
        show T p (σk (e₀ p hp y)) = σk (T p (e₀ p hp y)) from
          (congrArg (fun L : E →L[ℝ] E ↦ L (e₀ p hp y)) (hTcomm p hp k)).symm, hBinv p hp k]
    rw [← hα₀_on_e p hp y hy]; change ∫ k : K, pullAt y k ∂haarProb K = α₀y
    simp_rw [hinv]; rw [integral_const, probReal_univ, one_smul]

end AdaptedOneForm

end TauCeti
