module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly

import TauCeti.Analysis.Convex.Exposed

/-!
# Vertex Figures, Face Figures, Simplex Face-Count Lower Bounds, and Coface Bounds

Vertex figures of convex polytopes, their dimension-shifting face bijections, the simplex lower
bound on face counts $f_k(Q) \ge \binom{\dim Q + 1}{k + 1}$, and the coface lower bound
counting $(e + j)$-faces containing a given nonempty $e$-face via linear projection along the
direction subspace of the face.

## Main declarations

- `Convex.vertexFigure`, `Convex.vertexFigure_def`, `Convex.mem_vertexFigure_iff`,
  `Convex.vertexFigure_subset`, `Convex.isFace_vertexFigure_of_isFace`.
- `Convex.exists_separating_functional_vertex`, `Convex.isPolytope_vertexFigure`,
  `Convex.vertexFigure_nonempty`, `Convex.vertexFigure_face_nonempty`,
  `Convex.affineDim_vertexFigure_face_add_one`, `Convex.affineDim_vertexFigure_add_one`,
  `Convex.vertexFigure_face_bijOn`, `Convex.vertexFigure_isKFace_bijOn`,
  `Convex.card_isKFace_mem_eq_faceCount_vertexFigure`, `Convex.exists_vertexFigure`.
- `Convex.simplex_le_faceCount`.
- `Convex.isFace_preimage_inter_of_isFace_image`, `Convex.choose_le_card_coface`.
- Concrete non-vacuity and sharpness witnesses on `Fin 2 → ℝ`.
-/

@[expose] public section

open Set Filter Topology
open scoped Polynomial

namespace Convex

/-! ### Vertex figures and separating hyperplanes -/

section VertexFigureBasic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- The **hyperplane section** (in particular, **vertex figure**) of a subset `Q` by the
hyperplane `{x | f x = c}` cut out by a continuous linear functional `f : StrongDual ℝ E`. -/
def vertexFigure (Q : Set E) (f : StrongDual ℝ E) (c : ℝ) : Set E := Q ∩ {x | f x = c}

theorem vertexFigure_def (Q : Set E) (f : StrongDual ℝ E) (c : ℝ) :
    vertexFigure Q f c = Q ∩ {x | f x = c} := rfl

@[simp, grind =]
theorem mem_vertexFigure_iff {Q : Set E} {f : StrongDual ℝ E} {c : ℝ} {x : E} :
    x ∈ vertexFigure Q f c ↔ x ∈ Q ∧ f x = c := Iff.rfl

theorem vertexFigure_subset (Q : Set E) (f : StrongDual ℝ E) (c : ℝ) :
    vertexFigure Q f c ⊆ Q := inter_subset_left

end VertexFigureBasic

section VertexFigureNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intersecting a face `F` of `Q` with a hyperplane `{x | f x = c}` yields a face of the
hyperplane section `vertexFigure Q f c`. -/
theorem isFace_vertexFigure_of_isFace {Q F : Set E} (hF : IsFace Q F)
    (f : StrongDual ℝ E) (c : ℝ) :
    IsFace (vertexFigure Q f c) (vertexFigure F f c) := by
  have heq : vertexFigure F f c = F ∩ vertexFigure Q f c := by
    ext x; simp only [mem_vertexFigure_iff, mem_inter_iff]
    exact ⟨fun ⟨hxF, hfx⟩ ↦ ⟨hxF, hF.subset hxF, hfx⟩, fun ⟨hxF, _, hfx⟩ ↦ ⟨hxF, hfx⟩⟩
  rw [heq, isFace_iff]
  exact (isFace_iff.mp hF).inter_of_subset (vertexFigure_subset Q f c)

private lemma exists_extremePoint_ne {Q : Set E} (hQ : IsPolytope Q)
    {F : Set E} (hF : IsFace Q F) {v : E} (hvF : v ∈ F) (hFne : F ≠ {v}) :
    ∃ w ∈ Q.extremePoints ℝ ∩ F, w ≠ v := by
  by_contra hall
  push Not at hall
  have hsub : Q.extremePoints ℝ ∩ F ⊆ {v} := fun w hw ↦ mem_singleton_iff.mpr (hall w hw)
  have hFsub : F ⊆ {v} := by
    rw [hF.eq_convexHull_extremePoints hQ]
    exact (convexHull_mono hsub).trans (by rw [convexHull_singleton])
  exact hFne (Subset.antisymm hFsub (singleton_subset_iff.mpr hvF))

private lemma exists_convex_combo_eq {f : StrongDual ℝ E} {c : ℝ} {w v : E}
    (hfw : f w < c) (hfv : c < f v) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f ((1 - t) • w + t • v) = c := by
  have hden : 0 < f v - f w := by linarith
  refine ⟨(c - f w) / (f v - f w),
    ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp [hden.ne']
  ring

/-- For a separating hyperplane `(f, c)` around a vertex `v` of a polytope `Q`, every face `F`
properly containing `{v}` meets `{x | f x = c}`. -/
theorem vertexFigure_face_nonempty {Q F : Set E} (hQ : IsPolytope Q) (hF : IsFace Q F)
    {v : E} {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ Q.extremePoints ℝ, w ≠ v → f w < c)
    (hvF : v ∈ F) (hFne : F ≠ {v}) :
    (vertexFigure F f c).Nonempty := by
  obtain ⟨w, hw, hwne⟩ := exists_extremePoint_ne hQ hF hvF hFne
  obtain ⟨t, ht, hft⟩ := exists_convex_combo_eq (hfw w hw.1 hwne) hfv
  exact ⟨(1 - t) • w + t • v,
    (hF.convex hQ.convex) hw.2 hvF (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t), hft⟩

/-- The vertex figure of a polytope `Q` with `1 ≤ affineDim Q` at a vertex `v` is nonempty. -/
theorem vertexFigure_nonempty {Q : Set E} (hQ : IsPolytope Q) (hdim : 1 ≤ affineDim Q)
    {v : E} (hv : v ∈ Q.extremePoints ℝ) {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ Q.extremePoints ℝ, w ≠ v → f w < c) :
    (vertexFigure Q f c).Nonempty :=
  vertexFigure_face_nonempty hQ (isFace_self Q) hfv hfw (extremePoints_subset hv)
    (fun h ↦ by rw [h, affineDim_singleton] at hdim; omega)

end VertexFigureNormed

section VertexFigureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Given a convex polytope `Q` with `1 ≤ affineDim Q` and a vertex `v ∈ Q.extremePoints ℝ`,
there exist a continuous linear functional `f` and threshold `c` strictly separating `v` from all
other extreme points of `Q`. -/
theorem exists_separating_functional_vertex {Q : Set E} (hQ : IsPolytope Q)
    (hdim : 1 ≤ affineDim Q) {v : E} (hv : v ∈ Q.extremePoints ℝ) :
    ∃ (f : StrongDual ℝ E) (c : ℝ),
      c < f v ∧ ∀ w ∈ Q.extremePoints ℝ, w ≠ v → f w < c := by
  classical
  have hvface : IsFace Q {v} :=
    (hQ.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv)
  obtain ⟨f, hfv_eq⟩ := hvface (singleton_nonempty v)
  have hv_max : ∀ y ∈ Q, f y ≤ f v := by
    have : v ∈ {x ∈ Q | ∀ y ∈ Q, f y ≤ f x} := hfv_eq ▸ mem_singleton v
    exact this.2
  have hfv_strict : ∀ y ∈ Q, y ≠ v → f y < f v := fun y hy hne ↦
    lt_of_le_of_ne (hv_max y hy) fun heq ↦ hne <| by
      have : y ∈ ({v} : Set E) := hfv_eq.symm ▸ ⟨hy, fun z hz ↦ heq ▸ hv_max z hz⟩
      exact mem_singleton_iff.mp this
  have hQne_sing : Q ≠ {v} := fun h ↦ by rw [h, affineDim_singleton] at hdim; omega
  obtain ⟨w₀, hw₀, hw₀ne⟩ := exists_extremePoint_ne hQ (isFace_self Q) (extremePoints_subset hv)
    hQne_sing
  let V' : Finset E := hQ.extremePoints_finite.toFinset.erase v
  have hV'ne : V'.Nonempty := ⟨w₀, Finset.mem_erase.mpr
    ⟨hw₀ne, hQ.extremePoints_finite.mem_toFinset.mpr hw₀.1⟩⟩
  let M : ℝ := (V'.image f).max' (hV'ne.image f)
  have hM_lt : M < f v := by
    obtain ⟨w, hwV', hfwM⟩ := Finset.mem_image.mp (Finset.max'_mem (V'.image f) (hV'ne.image f))
    dsimp only [M]
    rw [← hfwM]
    exact hfv_strict w (extremePoints_subset (hQ.extremePoints_finite.mem_toFinset.mp
      (Finset.mem_erase.mp hwV').2)) (Finset.mem_erase.mp hwV').1
  refine ⟨f, (M + f v) / 2, by linarith, fun w hw hne ↦ ?_⟩
  have hle : f w ≤ M := Finset.le_max' (V'.image f) (f w) (Finset.mem_image.mpr
    ⟨w, Finset.mem_erase.mpr ⟨hne, hQ.extremePoints_finite.mem_toFinset.mpr hw⟩, rfl⟩)
  linarith

/-- Any hyperplane section `vertexFigure Q f c` of a convex polytope `Q` is again a convex
polytope. -/
theorem isPolytope_vertexFigure {Q : Set E} (hQ : IsPolytope Q) (f : StrongDual ℝ E) (c : ℝ) :
    IsPolytope (vertexFigure Q f c) := by
  rcases (vertexFigure Q f c).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; exact ⟨∅, by simp⟩
  have hQne : Q.Nonempty := hne.mono (vertexFigure_subset Q f c)
  have hQcp : IsCompactPolyhedron Q :=
    isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hQne, hQ⟩
  let g₁ : E →ᴬ[ℝ] ℝ :=
    { toFun := fun x ↦ f x - c
      linear := f.toLinearMap
      map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
      cont := f.continuous.sub continuous_const }
  let g₂ : E →ᴬ[ℝ] ℝ :=
    { toFun := fun x ↦ c - f x
      linear := (-f).toLinearMap
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply,
          ContinuousLinearMap.coe_coe, map_add]; ring
      cont := continuous_const.sub f.continuous }
  have hEq : vertexFigure Q f c = (Q ∩ {x | g₁ x ≤ 0}) ∩ {x | g₂ x ≤ 0} := by
    ext x
    change (x ∈ Q ∧ f x = c) ↔ (x ∈ Q ∧ f x - c ≤ 0) ∧ c - f x ≤ 0
    exact ⟨fun ⟨hxQ, hfx⟩ ↦ ⟨⟨hxQ, by linarith⟩, by linarith⟩,
      fun ⟨⟨hxQ, h1⟩, h2⟩ ↦ ⟨hxQ, by linarith⟩⟩
  have hpoly : TauCeti.IsConvexPolyhedron (vertexFigure Q f c) := by
    rw [hEq]
    exact (hQcp.isConvexPolyhedron.inter (TauCeti.isConvexPolyhedron_setOf_le g₁)).inter
      (TauCeti.isConvexPolyhedron_setOf_le g₂)
  have hcomp : IsCompact (vertexFigure Q f c) :=
    hQcp.isCompact.inter_right (isClosed_eq f.continuous continuous_const)
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2

private lemma exists_mem_vertexFigure_intrinsicInterior {Q F : Set E} (hQ : IsPolytope Q)
    (hF : IsFace Q F) {v : E} {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ Q.extremePoints ℝ, w ≠ v → f w < c)
    (hvF : v ∈ F) (hFne : F ≠ {v}) :
    ∃ p ∈ intrinsicInterior ℝ F, f p = c := by
  have hFconv : Convex ℝ F := hF.convex hQ.convex
  have hFnonempty : F.Nonempty := ⟨v, hvF⟩
  obtain ⟨q, hqint⟩ := hFnonempty.intrinsicInterior hFconv
  obtain ⟨w, hw, hwne⟩ := exists_extremePoint_ne hQ hF hvF hFne
  rcases lt_trichotomy (f q) c with hlt | heq | hgt
  · obtain ⟨t, ht, hft⟩ := exists_convex_combo_eq hlt hfv
    have hmem : (1 - t) • q + t • v ∈ intrinsicInterior ℝ F :=
      hFconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hqint
        (subset_intrinsicClosure hvF)
        ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
    exact ⟨(1 - t) • q + t • v, hmem, hft⟩
  · exact ⟨q, hqint, heq⟩
  · obtain ⟨t, ht, hft⟩ := exists_convex_combo_eq (hfw w hw.1 hwne) hgt
    have hmem : (1 - t) • w + t • q ∈ intrinsicInterior ℝ F :=
      hFconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hqint
        (subset_intrinsicClosure hw.2)
        ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, add_sub_cancel _ _, add_comm _ _⟩
    exact ⟨(1 - t) • w + t • q, hmem, hft⟩

/-- Cutting a face `F` containing `v` (with `F ≠ {v}`) by the vertex-separating hyperplane drops
its affine dimension by `1`. -/
theorem affineDim_vertexFigure_face_add_one {Q F : Set E} (hQ : IsPolytope Q) (hF : IsFace Q F)
    {v : E} {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ Q.extremePoints ℝ, w ≠ v → f w < c)
    (hvF : v ∈ F) (hFne : F ≠ {v}) :
    affineDim (vertexFigure F f c) + 1 = affineDim F := by
  obtain ⟨p, hpint, hfp⟩ := exists_mem_vertexFigure_intrinsicInterior hQ hF hfv hfw hvF hFne
  have hpF : p ∈ F := intrinsicInterior_subset hpint
  have hpVF : p ∈ vertexFigure F f c := ⟨hpF, hfp⟩
  let L : vectorSpan ℝ F →ₗ[ℝ] ℝ := f.toLinearMap.domRestrict (vectorSpan ℝ F)
  have hLne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 ⟨v - p, vsub_mem_vectorSpan ℝ hvF hpF⟩
    simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, map_sub,
      LinearMap.zero_apply] at hev
    linarith
  have hspan : vectorSpan ℝ (vertexFigure F f c) =
      (LinearMap.ker L).map (vectorSpan ℝ F).subtype := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ ha.1 hb.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change f (a - b) = 0
      rw [map_sub, ha.2, hb.2, sub_self]
    · rintro _ ⟨⟨u, huF⟩, huker, rfl⟩
      change f u = 0 at huker
      have hp_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hpint).2
      have hcont : Continuous (fun ε : ℝ ↦ p + ε • u) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have htend : Tendsto (fun ε : ℝ ↦ p + ε • u) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
        simpa [zero_smul, add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      obtain ⟨ε, hε_pos, hε_imp⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (htend.eventually hp_ev)).exists
      have hpe_span : p + ε • u ∈ affineSpan ℝ F := by
        rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (direction_affineSpan ℝ F ▸ huF)) (subset_affineSpan ℝ F hpF)
      have hpe_vf : p + ε • u ∈ vertexFigure F f c := ⟨hε_imp hpe_span, by
        change f (p + ε • u) = c
        rw [map_add, map_smul, hfp, huker, smul_zero, add_zero]⟩
      simpa [add_sub_cancel_left, inv_smul_smul₀ (mem_Ioi.mp hε_pos).ne'] using
        (vectorSpan ℝ (vertexFigure F f c)).smul_mem ε⁻¹ (vsub_mem_vectorSpan ℝ hpe_vf hpVF)
  rw [affineDim_def, affineDim_def, hspan,
    Submodule.finrank_map_subtype_eq (vectorSpan ℝ F) (LinearMap.ker L)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hLne

/-- The vertex figure of a polytope `Q` with `1 ≤ affineDim Q` has affine dimension
`affineDim Q - 1`. -/
theorem affineDim_vertexFigure_add_one {Q : Set E} (hQ : IsPolytope Q) (hdim : 1 ≤ affineDim Q)
    {v : E} (hv : v ∈ Q.extremePoints ℝ) {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ Q.extremePoints ℝ, w ≠ v → f w < c) :
    affineDim (vertexFigure Q f c) + 1 = affineDim Q :=
  affineDim_vertexFigure_face_add_one hQ (isFace_self Q) hfv hfw (extremePoints_subset hv)
    (fun h ↦ by rw [h, affineDim_singleton] at hdim; omega)

/-- **Vertex-figure face bijection**: intersecting with a vertex-separating hyperplane
`{x | f x = c}` maps `{F | IsFace Q F ∧ v ∈ F ∧ F ≠ {v}}` bijectively onto
`{G | IsFace (vertexFigure Q f c) G ∧ G.Nonempty}`. -/
theorem vertexFigure_face_bijOn {Q : Set E} (hQ : IsPolytope Q)
    {v : E} (hv : v ∈ Q.extremePoints ℝ) {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ Q.extremePoints ℝ, w ≠ v → f w < c) :
    Set.BijOn (fun F ↦ vertexFigure F f c)
      {F : Set E | IsFace Q F ∧ v ∈ F ∧ F ≠ {v}}
      {G : Set E | IsFace (vertexFigure Q f c) G ∧ G.Nonempty} := by
  refine ⟨fun F ⟨hF, hvF, hFne⟩ ↦ ⟨isFace_vertexFigure_of_isFace hF f c,
      vertexFigure_face_nonempty hQ hF hfv hfw hvF hFne⟩, ?_, ?_⟩
  · rintro F₁ ⟨hF₁, hvF₁, _⟩ F₂ ⟨hF₂, hvF₂, _⟩ heq
    have hsub : ∀ {A B : Set E}, IsFace Q A → IsFace Q B → v ∈ A → v ∈ B →
        vertexFigure A f c = vertexFigure B f c →
        Q.extremePoints ℝ ∩ A ⊆ Q.extremePoints ℝ ∩ B := by
      intro A B hA hB hvA hvB hAB w ⟨hwext, hwA⟩
      refine ⟨hwext, ?_⟩
      by_cases hwv : w = v
      · exact hwv ▸ hvB
      · obtain ⟨t, ht, hft⟩ := exists_convex_combo_eq (hfw w hwext hwv) hfv
        have hxA : (1 - t) • w + t • v ∈ vertexFigure A f c :=
          ⟨(hA.convex hQ.convex) hwA hvA (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t), hft⟩
        rw [hAB] at hxA
        exact hB.mem_left_of_open_combo (extremePoints_subset hwext) (extremePoints_subset hv)
          ht hxA.1
    rw [hF₁.eq_convexHull_extremePoints hQ, hF₂.eq_convexHull_extremePoints hQ]
    exact congrArg (convexHull ℝ) (Subset.antisymm (hsub hF₁ hF₂ hvF₁ hvF₂ heq)
      (hsub hF₂ hF₁ hvF₂ hvF₁ heq.symm))
  · rintro G ⟨hG, hGne⟩
    have hQ'conv : Convex ℝ (vertexFigure Q f c) := (isPolytope_vertexFigure hQ f c).convex
    obtain ⟨q, hqintG⟩ := hGne.intrinsicInterior (hG.convex hQ'conv)
    have hqG : q ∈ G := intrinsicInterior_subset hqintG
    have hqQ' : q ∈ vertexFigure Q f c := hG.subset hqG
    have hfq : f q = c := hqQ'.2
    set F : Set E := minimalFace Q q
    have hF : IsFace Q F := isFace_minimalFace hQ hqQ'.1
    have hqF : q ∈ F := mem_minimalFace Q q
    have hqintF : q ∈ intrinsicInterior ℝ F := mem_intrinsicInterior_minimalFace hQ hqQ'.1
    have hvF : v ∈ F := by
      by_contra hvnot
      have hconv_lt : Convex ℝ {x : E | f x < c} := (convex_Iio c).linear_preimage f.toLinearMap
      have hFsub : F ⊆ {x : E | f x < c} := by
        rw [hF.eq_convexHull_extremePoints hQ]
        exact convexHull_min (fun w ⟨hwext, hwF⟩ ↦ hfw w hwext (fun h ↦ hvnot (h ▸ hwF))) hconv_lt
      have hfq_lt : f q < c := hFsub hqF
      linarith
    have hFne : F ≠ {v} := fun h ↦ by
      have hqv : q = v := mem_singleton_iff.mp (h ▸ hqF)
      linarith [hqv ▸ hfv]
    have hqintVF : q ∈ intrinsicInterior ℝ (vertexFigure F f c) := by
      rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hqintF ⊢
      refine ⟨subset_affineSpan ℝ _ ⟨hqF, hfq⟩, ?_⟩
      filter_upwards [hqintF.2] with y hy hy_span
      have hfy : f y = c := by
        have hconst := AffineMap.eqOn_affineSpan (f := f.toAffineMap)
          (g := AffineMap.const ℝ E c) (s := vertexFigure F f c) (fun _ hz ↦ hz.2) hy_span
        simpa using hconst
      exact ⟨hy (affineSpan_mono ℝ (vertexFigure_subset F f c) hy_span), hfy⟩
    have hVF_eq : vertexFigure F f c = G := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_intrinsicInterior_of_isFace_ne
        (isFace_vertexFigure_of_isFace hF f c) hG hne) hqintVF hqintG
    exact ⟨F, ⟨hF, hvF, hFne⟩, hVF_eq⟩

/-- For every `k ≥ 1`, intersecting with a vertex-separating hyperplane maps `k`-faces containing
`v` bijectively onto `(k - 1)`-faces of the vertex figure. -/
theorem vertexFigure_isKFace_bijOn {Q : Set E} (hQ : IsPolytope Q)
    {v : E} (hv : v ∈ Q.extremePoints ℝ) {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ Q.extremePoints ℝ, w ≠ v → f w < c)
    {k : ℕ} (hk : 1 ≤ k) :
    Set.BijOn (fun F ↦ vertexFigure F f c)
      {F : Set E | IsKFace Q k F ∧ v ∈ F}
      {G : Set E | IsKFace (vertexFigure Q f c) (k - 1) G} := by
  have hbij := vertexFigure_face_bijOn hQ hv hfv hfw
  refine ⟨fun F ⟨hFk, hvF⟩ ↦ ?_, ?_, ?_⟩
  · have hFne : F ≠ {v} := fun h ↦ by
      have := hFk.2.2; rw [h, affineDim_singleton] at this; omega
    have hdim := affineDim_vertexFigure_face_add_one hQ hFk.1 hfv hfw hvF hFne
    dsimp only
    exact isKFace_iff.mpr ⟨isFace_vertexFigure_of_isFace hFk.1 f c,
      vertexFigure_face_nonempty hQ hFk.1 hfv hfw hvF hFne, by have := hFk.2.2; omega⟩
  · intro F₁ ⟨hF₁, hvF₁⟩ F₂ ⟨hF₂, hvF₂⟩ heq
    have h1 : F₁ ≠ {v} := fun h ↦ by have := hF₁.2.2; rw [h, affineDim_singleton] at this; omega
    have h2 : F₂ ≠ {v} := fun h ↦ by have := hF₂.2.2; rw [h, affineDim_singleton] at this; omega
    exact hbij.injOn ⟨hF₁.1, hvF₁, h1⟩ ⟨hF₂.1, hvF₂, h2⟩ heq
  · intro G hGk
    obtain ⟨F, ⟨hF, hvF, hFne⟩, hFeq⟩ := hbij.surjOn ⟨hGk.1, hGk.2.1⟩
    dsimp only at hFeq
    have hdim := affineDim_vertexFigure_face_add_one hQ hF hfv hfw hvF hFne
    rw [hFeq, hGk.2.2] at hdim
    exact ⟨F, ⟨isKFace_iff.mpr ⟨hF, ⟨v, hvF⟩, by omega⟩, hvF⟩, hFeq⟩

/-- For every `k ≥ 1`, the number of `k`-faces of `Q` containing a vertex `v` equals the number of
`(k - 1)`-faces of any vertex figure of `Q` at `v`. -/
theorem card_isKFace_mem_eq_faceCount_vertexFigure {Q : Set E} (hQ : IsPolytope Q)
    {v : E} (hv : v ∈ Q.extremePoints ℝ) {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ Q.extremePoints ℝ, w ≠ v → f w < c)
    {k : ℕ} (hk : 1 ≤ k) :
    Nat.card {F : Set E // IsKFace Q k F ∧ v ∈ F} = faceCount (vertexFigure Q f c) (k - 1) := by
  rw [faceCount_def]
  exact Nat.card_congr ((vertexFigure_isKFace_bijOn hQ hv hfv hfw hk).equiv _)

/-- **Existence of a vertex figure**: for any convex polytope `Q` with `1 ≤ affineDim Q` and any
vertex `v ∈ Q.extremePoints ℝ`, there exists a nonempty polytope `Q'` of affine dimension
`affineDim Q - 1` whose `(k - 1)`-faces are in bijection with the `k`-faces of `Q` containing `v`
for every `k ≥ 1`. -/
theorem exists_vertexFigure {Q : Set E} (hQ : IsPolytope Q)
    (hdim : 1 ≤ affineDim Q) {v : E} (hv : v ∈ Q.extremePoints ℝ) :
    ∃ Q' : Set E, IsPolytope Q' ∧ Q'.Nonempty ∧ affineDim Q' + 1 = affineDim Q ∧
      ∀ k : ℕ, 1 ≤ k →
        Nonempty ({F : Set E // IsKFace Q k F ∧ v ∈ F} ≃ {G : Set E // IsKFace Q' (k - 1) G}) := by
  obtain ⟨f, c, hfv, hfw⟩ := exists_separating_functional_vertex hQ hdim hv
  exact ⟨vertexFigure Q f c, isPolytope_vertexFigure hQ f c,
    vertexFigure_nonempty hQ hdim hv hfv hfw,
    affineDim_vertexFigure_add_one hQ hdim hv hfv hfw,
    fun k hk ↦ ⟨(vertexFigure_isKFace_bijOn hQ hv hfv hfw hk).equiv _⟩⟩

end VertexFigureTheory

/-! ### Simplex lower bound on face counts -/

section SimplexBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Simplex face-count lower bound**: every nonempty convex polytope `Q` has at least as many
`k`-faces as a simplex of the same affine dimension, i.e.
`Nat.choose (affineDim Q + 1) (k + 1) ≤ faceCount Q k` for all `k ≤ affineDim Q`. -/
theorem simplex_le_faceCount {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    {k : ℕ} (hk : k ≤ affineDim Q) :
    Nat.choose (affineDim Q + 1) (k + 1) ≤ faceCount Q k := by
  suffices h : ∀ d : ℕ, ∀ (Q : Set E), IsPolytope Q → Q.Nonempty → affineDim Q = d →
      ∀ k ≤ d, Nat.choose (d + 1) (k + 1) ≤ faceCount Q k from
    h (affineDim Q) Q hQ hQne rfl k hk
  intro d
  induction d with
  | zero =>
    intro Q hQ hQne hd k hk0
    have hk' : k = 0 := by omega
    subst hk'
    have hfc : faceCount Q 0 = 1 := by
      simpa [hd] using faceCount_affineDim_eq_one hQ.convex hQne
    simp [hfc]
  | succ d ih =>
    intro Q hQ hQne hd k hk_le
    have hex_ne : (Q.extremePoints ℝ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hQe : Q = ∅ := by rw [hQ.convexHull_extremePoints, h, convexHull_empty]
      exact hQne.ne_empty hQe
    obtain ⟨w, hw⟩ := hex_ne
    have hw_face : IsFace Q {w} :=
      (hQ.isFace_iff_isExtreme (convex_singleton w)).mpr (isExtreme_singleton.mpr hw)
    have hw_ne : ({w} : Set E) ≠ Q := fun h ↦ by
      rw [← h, affineDim_singleton] at hd; omega
    obtain ⟨D, hD, -⟩ := exists_isFacet_superset hQ hw_face (singleton_nonempty w) hw_ne
    have hDdim : affineDim D = d := by have := hD.2.2.2; omega
    obtain ⟨v, hv_ext, hv_notD⟩ : ∃ v ∈ Q.extremePoints ℝ, v ∉ D := by
      by_contra hall
      push Not at hall
      have hQsubD : Q ⊆ D := by
        rw [hQ.convexHull_extremePoints]
        exact convexHull_min hall (hD.1.convex hQ.convex)
      exact hD.2.2.1 (Subset.antisymm hD.1.subset hQsubD)
    have hfin_k : Finite {F : Set E // IsKFace Q k F} :=
      (hQ.finite_faces.subset (t := {F | IsKFace Q k F}) fun _ h ↦ h.1).to_subtype
    have hfin_D : Finite {F : Set E // IsKFace Q k F ∧ F ⊆ D} :=
      (hQ.finite_faces.subset (t := {F | IsKFace Q k F ∧ F ⊆ D}) fun _ h ↦ h.1.1).to_subtype
    have hfin_v : Finite {F : Set E // IsKFace Q k F ∧ v ∈ F} :=
      (hQ.finite_faces.subset (t := {F | IsKFace Q k F ∧ v ∈ F}) fun _ h ↦ h.1.1).to_subtype
    let ι : {F : Set E // IsKFace Q k F ∧ F ⊆ D} ⊕ {F : Set E // IsKFace Q k F ∧ v ∈ F} →
        {F : Set E // IsKFace Q k F} := fun s ↦ match s with
      | Sum.inl ⟨F, hF, _⟩ => ⟨F, hF⟩
      | Sum.inr ⟨F, hF, _⟩ => ⟨F, hF⟩
    have hι_inj : Function.Injective ι := by
      rintro (⟨F₁, _, hsub₁⟩ | ⟨F₁, _, hv₁⟩) (⟨F₂, _, hsub₂⟩ | ⟨F₂, _, hv₂⟩) h
      · dsimp only [ι] at h; injection h with hF
        exact congrArg Sum.inl (Subtype.ext hF)
      · dsimp only [ι] at h; injection h with hF
        exact False.elim (hv_notD (hsub₁ (hF ▸ hv₂)))
      · dsimp only [ι] at h; injection h with hF
        exact False.elim (hv_notD (hsub₂ (hF ▸ hv₁)))
      · dsimp only [ι] at h; injection h with hF
        exact congrArg Sum.inr (Subtype.ext hF)
    have hsum_le : Nat.card {F : Set E // IsKFace Q k F ∧ F ⊆ D} +
        Nat.card {F : Set E // IsKFace Q k F ∧ v ∈ F} ≤ faceCount Q k := by
      rw [faceCount_def, ← Nat.card_sum]
      exact Nat.card_le_card_of_injective ι hι_inj
    have hbound_D : Nat.choose (d + 1) (k + 1) ≤
        Nat.card {F : Set E // IsKFace Q k F ∧ F ⊆ D} := by
      by_cases hkd : k ≤ d
      · have hle_D : faceCount D k ≤ Nat.card {F : Set E // IsKFace Q k F ∧ F ⊆ D} := by
          rw [faceCount_def]
          refine Nat.card_le_card_of_injective
            (fun ⟨F, hF⟩ ↦ ⟨F, ⟨hD.1.trans hQ hF.1, hF.2.1, hF.2.2⟩, hF.1.subset⟩) ?_
          intro ⟨F₁, _⟩ ⟨F₂, _⟩ h
          dsimp only at h; injection h with hF
          exact Subtype.ext hF
        exact (ih D (hQ.of_isFace hD.1) hD.2.1 hDdim k hkd).trans hle_D
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact Nat.zero_le _
    have hbound_v : Nat.choose (d + 1) k ≤ Nat.card {F : Set E // IsKFace Q k F ∧ v ∈ F} := by
      cases k with
      | zero =>
        rw [Nat.choose_zero_right]
        have hsing : IsKFace Q 0 {v} ∧ v ∈ ({v} : Set E) :=
          ⟨⟨(hQ.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv_ext),
            singleton_nonempty v, affineDim_singleton v⟩, mem_singleton v⟩
        exact Nat.card_pos_iff.mpr ⟨⟨⟨{v}, hsing⟩⟩, hfin_v⟩
      | succ m =>
        obtain ⟨Q', hQ'poly, hQ'ne, hQ'dim, hbij⟩ := exists_vertexFigure hQ (by omega) hv_ext
        obtain ⟨e⟩ := hbij (m + 1) (Nat.succ_pos m)
        have hcard_eq : Nat.card {F : Set E // IsKFace Q (m + 1) F ∧ v ∈ F} = faceCount Q' m := by
          rw [faceCount_def]
          exact Nat.card_congr e
        rw [hcard_eq]
        exact ih Q' hQ'poly hQ'ne (by omega) m (by omega)
    rw [Nat.choose_succ_succ (d + 1) k, Nat.succ_eq_add_one]
    omega

end SimplexBound

/-! ### Linear projections and coface lower bound -/

section FaceProjection

/-- Pulling back a face `G` of the continuous linear image `π '' Q` along `π` yields a face
`Q ∩ π ⁻¹' G` of `Q`. -/
theorem isFace_preimage_inter_of_isFace_image {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    {Q : Set E} {G : Set E'} (π : E →L[ℝ] E') (hG : IsFace (π '' Q) G) :
    IsFace Q (Q ∩ π ⁻¹' G) := by
  rcases (Q ∩ π ⁻¹' G).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; exact isFace_empty Q
  have hGne : G.Nonempty := by
    obtain ⟨x, _, hxG⟩ := hne; exact ⟨π x, hxG⟩
  obtain ⟨g, hGeq⟩ := hG hGne
  intro _
  refine ⟨g.comp π, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ContinuousLinearMap.comp_apply]
  refine and_congr_right fun hxQ ↦ ?_
  rw [hGeq]
  simp only [mem_ofPred_eq, mem_image]
  exact ⟨fun ⟨_, hmax⟩ y hyQ ↦ hmax (π y) ⟨y, hyQ, rfl⟩,
    fun hmax ↦ ⟨⟨x, hxQ, rfl⟩, fun _ ⟨y, hyQ, hy_eq⟩ ↦ hy_eq ▸ hmax y hyQ⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma affineDim_eq_add_affineDim_image_of_ker {E' : Type*}
    [AddCommGroup E'] [Module ℝ E'] (π : E →ₗ[ℝ] E') {E₀ F : Set E}
    (hker : LinearMap.ker π = vectorSpan ℝ E₀) (hsub : E₀ ⊆ F) :
    affineDim F = affineDim E₀ + affineDim (π '' F) := by
  set V : Submodule ℝ E := vectorSpan ℝ F
  have hWleV : vectorSpan ℝ E₀ ≤ V := vectorSpan_mono ℝ hsub
  have hrange : LinearMap.range (π.domRestrict V) = vectorSpan ℝ (π '' F) := by
    rw [show vectorSpan ℝ (π '' F) = V.map π from by
      simpa using (π.toAffineMap.map_vectorSpan (s := F)).symm]
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map]
    exact ⟨fun ⟨⟨x, hx⟩, hy⟩ ↦ ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, hy⟩⟩
  have hker_map : (LinearMap.ker (π.domRestrict V)).map V.subtype = vectorSpan ℝ E₀ := by
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype]
    refine ⟨fun ⟨⟨x, _⟩, hx0, hxu⟩ ↦ hxu ▸ (hker ▸ LinearMap.mem_ker.mpr hx0), fun hu ↦ ?_⟩
    exact ⟨⟨u, hWleV hu⟩, LinearMap.mem_ker.mp (hker.symm ▸ hu), rfl⟩
  have hker_finrank : Module.finrank ℝ (LinearMap.ker (π.domRestrict V)) = affineDim E₀ := by
    rw [affineDim_def, ← hker_map, Submodule.finrank_map_subtype_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V)
  rw [hrange, hker_finrank] at hrn
  rw [affineDim_def, affineDim_def]
  change Module.finrank ℝ V = affineDim E₀ + Module.finrank ℝ (vectorSpan ℝ (π '' F))
  omega

/-- **Coface lower bound**: for any convex polytope `Q`, any nonempty face `E₀` of `Q`, and any
`j ≤ affineDim Q - affineDim E₀`, the face `E₀` is contained in at least
`Nat.choose (affineDim Q - affineDim E₀) j` distinct `(affineDim E₀ + j)`-faces of `Q`. -/
theorem choose_le_card_coface {Q E₀ : Set E} (hQ : IsPolytope Q)
    (hE₀ : IsFace Q E₀) (hE₀ne : E₀.Nonempty)
    {j : ℕ} (hj : j ≤ affineDim Q - affineDim E₀) :
    Nat.choose (affineDim Q - affineDim E₀) j ≤
      Nat.card {F : Set E // IsKFace Q (affineDim E₀ + j) F ∧ E₀ ⊆ F} := by
  have hfin_coface : Finite {F : Set E // IsKFace Q (affineDim E₀ + j) F ∧ E₀ ⊆ F} :=
    (hQ.finite_faces.subset (t := {F | IsKFace Q (affineDim E₀ + j) F ∧ E₀ ⊆ F})
      fun _ h ↦ h.1.1).to_subtype
  cases j with
  | zero =>
    rw [Nat.choose_zero_right]
    have hmem : IsKFace Q (affineDim E₀ + 0) E₀ ∧ E₀ ⊆ E₀ :=
      ⟨⟨hE₀, hE₀ne, by simp⟩, Subset.rfl⟩
    exact Nat.card_pos_iff.mpr ⟨⟨⟨E₀, hmem⟩⟩, hfin_coface⟩
  | succ m =>
    set W : Submodule ℝ E := vectorSpan ℝ E₀
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    have hcompl' : IsCompl W' W := hcompl.symm
    let πL : E →ₗ[ℝ] W' := W'.projectionOnto W hcompl'
    let π : E →L[ℝ] W' := πL.toContinuousLinearMap
    have hker : LinearMap.ker πL = W := Submodule.ker_projectionOnto hcompl'
    set Q' : Set W' := π '' Q
    have hQ'poly : IsPolytope Q' := hQ.image_linearMap πL
    have ⟨x₀, hx₀E₀⟩ := hE₀ne
    let v₀ : W' := π x₀
    have hπE₀ : ∀ x ∈ E₀, π x = v₀ := fun x hx ↦ by
      have hsub : x - x₀ ∈ LinearMap.ker πL := hker.symm ▸ vsub_mem_vectorSpan ℝ hx hx₀E₀
      have h0 : π x - π x₀ = 0 := by rw [← map_sub]; exact LinearMap.mem_ker.mp hsub
      exact sub_eq_zero.mp h0
    have hv₀_ext : v₀ ∈ Q'.extremePoints ℝ := by
      obtain ⟨l, hlE₀⟩ := hE₀ hE₀ne
      have hl_max : ∀ y ∈ Q, l y ≤ l x₀ := (hlE₀ ▸ hx₀E₀).2
      have hl_const : ∀ x ∈ E₀, l x = l x₀ := fun x hx ↦
        le_antisymm (hl_max x (hE₀.subset hx)) ((hlE₀ ▸ hx).2 x₀ (hE₀.subset hx₀E₀))
      have hl_vanish : ∀ w ∈ W, l w = 0 := by
        have hle : vectorSpan ℝ E₀ ≤ LinearMap.ker l.toLinearMap := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          change l (a - b) = 0
          rw [map_sub, hl_const a ha, hl_const b hb, sub_self]
        exact fun w hw ↦ LinearMap.mem_ker.mp (hle hw)
      let l' : StrongDual ℝ W' := (l.toLinearMap.comp W'.subtype).toContinuousLinearMap
      have hl'_comp : ∀ x : E, l' (π x) = l x := fun x ↦ by
        have hdecomp := Submodule.projection_add_projection_eq_self hcompl' x
        have hw_mem : W.projection W' hcompl x ∈ W := (W.projectionOnto W' hcompl x).property
        have hval : l ((W'.projection W hcompl' x : E) + (W.projection W' hcompl x : E)) = l x :=
          congrArg l hdecomp
        rw [map_add, hl_vanish _ hw_mem, add_zero] at hval
        exact hval
      have hexp : IsExposed ℝ Q' {v₀} := by
        intro _
        refine ⟨l', ?_⟩
        ext y
        simp only [mem_singleton_iff, mem_ofPred_eq]
        refine ⟨fun hy ↦ ?_, fun ⟨hyQ', hmax⟩ ↦ ?_⟩
        · subst hy
          refine ⟨⟨x₀, hE₀.subset hx₀E₀, rfl⟩, fun z ⟨w, hwQ, hwz⟩ ↦ ?_⟩
          rw [← hwz, hl'_comp w, hl'_comp x₀]
          exact hl_max w hwQ
        · obtain ⟨x, hxQ, rfl⟩ := hyQ'
          have hxE₀ : x ∈ E₀ := by
            rw [hlE₀]
            refine ⟨hxQ, fun z hzQ ↦ ?_⟩
            rw [← hl'_comp z, ← hl'_comp x]
            exact hmax (π z) ⟨z, hzQ, rfl⟩
          exact hπE₀ x hxE₀
      exact exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr hexp)
    have hQdim : affineDim Q = affineDim E₀ + affineDim Q' :=
      affineDim_eq_add_affineDim_image_of_ker πL hker hE₀.subset
    have hQ'dim : affineDim Q' = affineDim Q - affineDim E₀ := by omega
    obtain ⟨Q'', hQ''poly, hQ''ne, hQ''dim, hbij⟩ :=
      exists_vertexFigure hQ'poly (by omega) hv₀_ext
    obtain ⟨e⟩ := hbij (m + 1) (Nat.succ_pos m)
    have hcard_Q' : Nat.choose (affineDim Q - affineDim E₀) (m + 1) ≤
        Nat.card {G : Set W' // IsKFace Q' (m + 1) G ∧ v₀ ∈ G} := by
      have h1 : Nat.card {G : Set W' // IsKFace Q' (m + 1) G ∧ v₀ ∈ G} = faceCount Q'' m := by
        rw [faceCount_def]
        exact Nat.card_congr e
      rw [h1]
      have h2 := simplex_le_faceCount hQ''poly hQ''ne (k := m) (by omega)
      rwa [hQ''dim, hQ'dim] at h2
    let lift : {G : Set W' // IsKFace Q' (m + 1) G ∧ v₀ ∈ G} →
        {F : Set E // IsKFace Q (affineDim E₀ + (m + 1)) F ∧ E₀ ⊆ F} := fun ⟨G, hGk, hv₀G⟩ ↦
      ⟨Q ∩ π ⁻¹' G, by
        have hE₀sub : E₀ ⊆ Q ∩ π ⁻¹' G := fun x hx ↦ ⟨hE₀.subset hx, by
          rw [mem_preimage, hπE₀ x hx]; exact hv₀G⟩
        have himg : π '' (Q ∩ π ⁻¹' G) = G := by
          ext y
          simp only [mem_image, mem_inter_iff, mem_preimage]
          constructor
          · rintro ⟨x, ⟨_, hxG⟩, rfl⟩; exact hxG
          · intro hyG
            obtain ⟨x, hxQ, hxy⟩ := hGk.1.subset hyG
            exact ⟨x, ⟨hxQ, by rwa [hxy]⟩, hxy⟩
        have hdimF : affineDim (Q ∩ π ⁻¹' G) = affineDim E₀ + (m + 1) := by
          have hd := affineDim_eq_add_affineDim_image_of_ker πL hker hE₀sub
          change affineDim (Q ∩ π ⁻¹' G) = affineDim E₀ + affineDim (π '' (Q ∩ π ⁻¹' G)) at hd
          rw [himg, hGk.2.2] at hd
          exact hd
        exact ⟨⟨isFace_preimage_inter_of_isFace_image π hGk.1, hE₀ne.mono hE₀sub, hdimF⟩,
          hE₀sub⟩⟩
    have hlift_inj : Function.Injective lift := by
      intro ⟨G₁, hG₁, _⟩ ⟨G₂, hG₂, _⟩ heq
      have hset : Q ∩ π ⁻¹' G₁ = Q ∩ π ⁻¹' G₂ := congrArg Subtype.val heq
      apply Subtype.ext
      ext y
      constructor
      · intro hy
        obtain ⟨x, hxQ, rfl⟩ := hG₁.1.subset hy
        have hx : x ∈ Q ∩ π ⁻¹' G₁ := ⟨hxQ, hy⟩
        rw [hset] at hx
        exact hx.2
      · intro hy
        obtain ⟨x, hxQ, rfl⟩ := hG₂.1.subset hy
        have hx : x ∈ Q ∩ π ⁻¹' G₂ := ⟨hxQ, hy⟩
        rw [← hset] at hx
        exact hx.2
    exact hcard_Q'.trans (Nat.card_le_card_of_injective lift hlift_inj)

end FaceProjection

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma isPolytope_unitTriangle :
    IsPolytope (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) :=
  isPolytope_pyramid (isPolytope_pyramid ⟨{0}, by simp⟩ ![1, 0]) ![0, 1]

private lemma nonempty_unitTriangle :
    (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]).Nonempty :=
  ⟨0, subset_pyramid _ _ (subset_pyramid _ _ (mem_singleton _))⟩

private lemma affineDim_unitTriangle :
    affineDim (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) = 2 := by
  have hdeg := natDegree_facePoly_eq isPolytope_unitTriangle.convex nonempty_unitTriangle
  rw [facePoly_unitTriangle_fin_two] at hdeg
  have h2 : ((3 : ℤ[X]) + 3 * Polynomial.X + Polynomial.X ^ 2).natDegree = 2 := by
    compute_degree!
  omega

private lemma isFace_zero_unitTriangle :
    IsFace (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1])
      ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
  have hseg_ne : (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]).Nonempty :=
    ⟨0, subset_pyramid _ _ (mem_singleton _)⟩
  have hnot0 : (![1, 0] : Fin 2 → ℝ) ∉ affineSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    intro hmem
    have hle : affineSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) ≤
        (⊥ : Submodule ℝ (Fin 2 → ℝ)).toAffineSubspace :=
      affineSpan_le.mpr (singleton_subset_iff.mpr
        (show (0 : Fin 2 → ℝ) ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) from Submodule.zero_mem _))
    have h0 : (![1, 0] : Fin 2 → ℝ) = 0 := (Submodule.mem_bot ℝ).mp (hle hmem)
    have := congrFun h0 0; norm_num at this
  have hnot1 : (![0, 1] : Fin 2 → ℝ) ∉ affineSpan ℝ (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) := by
    intro hmem
    have hle : affineSpan ℝ (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ≤
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)).toAffineSubspace := by
      rw [pyramid_def, affineSpan_convexHull, affineSpan_le]
      rintro x (rfl | hx)
      · change (![1, 0] : Fin 2 → ℝ) 1 = 0; simp
      · rw [mem_singleton_iff] at hx; subst hx; change (0 : Fin 2 → ℝ) 1 = 0; simp
    have h0 : (![0, 1] : Fin 2 → ℝ) 1 = 0 := hle hmem; norm_num at h0
  exact isFace_of_isFace_base_pyramid (convex_pyramid _ _) hseg_ne hnot1
    (isFace_base_pyramid (convex_singleton 0) (singleton_nonempty 0) hnot0)

/-- Positive sharpness witness on `Fin 2 → ℝ`: the standard triangle achieves exact equality in
`simplex_le_faceCount` for every `k ≤ 2`. -/
theorem simplex_le_faceCount_unitTriangle_eq_fin_two (k : ℕ) (hk : k ≤ 2) :
    Nat.choose (affineDim (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) + 1) (k + 1) =
      faceCount (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) k := by
  have hfc (j : ℕ) :
      (faceCount (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) j : ℤ) =
        ((3 : ℤ[X]) + 3 * Polynomial.X + Polynomial.X ^ 2).coeff j := by
    rw [← facePoly_unitTriangle_fin_two, coeff_facePoly]
  rw [affineDim_unitTriangle]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have h := hfc 0; simp [Polynomial.coeff_X] at h; norm_num [Nat.choose]; omega
  · have h := hfc 1; simp [Polynomial.coeff_X] at h; norm_num [Nat.choose]; omega
  · have h := hfc 2; simp [Polynomial.coeff_X] at h; norm_num [Nat.choose]; omega

/-- Positive witness for `vertexFigure`: the standard triangle in `Fin 2 → ℝ` admits a
separating hyperplane at vertex `(0, 0)` producing a nonempty `1`-dimensional vertex figure. -/
theorem exists_vertexFigure_unitTriangle_fin_two :
    ∃ (f : StrongDual ℝ (Fin 2 → ℝ)) (c : ℝ),
      (vertexFigure (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) f c).Nonempty ∧
      IsPolytope (vertexFigure (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) f c) ∧
      affineDim (vertexFigure (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) f c) + 1 =
        affineDim (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) := by
  have hzero_ext :
      (0 : Fin 2 → ℝ) ∈ (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]).extremePoints ℝ :=
    exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.mpr isFace_zero_unitTriangle)
  have hdim : 1 ≤ affineDim (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) := by
    rw [affineDim_unitTriangle]; omega
  obtain ⟨f, c, hfv, hfw⟩ :=
    exists_separating_functional_vertex isPolytope_unitTriangle hdim hzero_ext
  exact ⟨f, c, vertexFigure_nonempty isPolytope_unitTriangle hdim hzero_ext hfv hfw,
    isPolytope_vertexFigure isPolytope_unitTriangle f c,
    affineDim_vertexFigure_add_one isPolytope_unitTriangle hdim hzero_ext hfv hfw⟩

/-- Positive witness for `choose_le_card_coface` on `Fin 2 → ℝ`: the vertex `{(0, 0)}` of the
standard triangle is contained in at least `2` edges (`1`-faces). -/
theorem exists_coface_witness_fin_two :
    ∃ (Q E₀ : Set (Fin 2 → ℝ)), IsPolytope Q ∧ IsFace Q E₀ ∧ E₀.Nonempty ∧
      affineDim Q = 2 ∧ affineDim E₀ = 0 ∧
      2 ≤ Nat.card {F : Set (Fin 2 → ℝ) // IsKFace Q 1 F ∧ E₀ ⊆ F} := by
  have hbound := choose_le_card_coface isPolytope_unitTriangle isFace_zero_unitTriangle
    (singleton_nonempty 0) (j := 1)
    (by rw [affineDim_unitTriangle, affineDim_singleton]; omega)
  rw [affineDim_unitTriangle, affineDim_singleton] at hbound
  exact ⟨pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1], {(0 : Fin 2 → ℝ)},
    isPolytope_unitTriangle, isFace_zero_unitTriangle, singleton_nonempty 0,
    affineDim_unitTriangle, affineDim_singleton 0, by simpa using hbound⟩

/-- Negative witness for `vertexFigure`: a hyperplane strictly outside a polytope yields an empty
section, confirming the separation hypothesis is nontrivial. -/
theorem exists_empty_vertexFigure_fin_two :
    ∃ (f : StrongDual ℝ (Fin 2 → ℝ)) (c : ℝ),
      vertexFigure (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) f c = ∅ := by
  let f : StrongDual ℝ (Fin 2 → ℝ) :=
    (ContinuousLinearMap.proj (0 : Fin 2) : StrongDual ℝ (Fin 2 → ℝ)) +
      ContinuousLinearMap.proj (1 : Fin 2)
  refine ⟨f, 2, eq_empty_iff_forall_notMem.mpr fun x ⟨hxT, hfx⟩ ↦ ?_⟩
  have hconv : Convex ℝ {y : Fin 2 → ℝ | f y ≤ 1} := (convex_Iic 1).linear_preimage f.toLinearMap
  have hseg : pyramid {(0 : Fin 2 → ℝ)} ![1, 0] ⊆ {y : Fin 2 → ℝ | f y ≤ 1} :=
    convexHull_min (by
      rintro z (rfl | hz)
      · change (![1, 0] : Fin 2 → ℝ) 0 + (![1, 0] : Fin 2 → ℝ) 1 ≤ 1; norm_num
      · rw [mem_singleton_iff] at hz; subst hz; simp [f]) hconv
  have htri : pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1] ⊆ {y : Fin 2 → ℝ | f y ≤ 1} :=
    convexHull_min (by
      rintro z (rfl | hz)
      · change (![0, 1] : Fin 2 → ℝ) 0 + (![0, 1] : Fin 2 → ℝ) 1 ≤ 1; norm_num
      · exact hseg hz) hconv
  have hle : f x ≤ 1 := htri hxT
  have hfx' : f x = 2 := hfx
  linarith

end Witnesses

end Convex
