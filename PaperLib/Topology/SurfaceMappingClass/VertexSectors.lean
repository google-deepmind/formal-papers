module

public import PaperLib.Topology.SurfaceMappingClass.EdgeTwoFaces

import TauCeti.Topology.JordanCurve.Separation

/-!
# Vertex Sector Decomposition and Degree-2 Face Boundaries

Proves that around every vertex `v ∈ G.verts` of degree `2` or `3` in a simple connected embedded
surface graph `G` with `CycleCover` and `FaceInDisks φ`, the local complementary sectors inside a
small Jordan neighborhood around `v` belong to pairwise distinct faces, so every face `F` with
`v ∈ frontier F` has exactly `2` boundary edges incident to `v`
(`card_faceEdges_inter_incEdges_eq_two`).
-/

@[expose] public section

open Set Filter Metric Topology TauCeti
open scoped unitInterval Real

namespace TopologicalSpace

section VertexSectors

private lemma unitMidpoint_mem_Ioo_vs : unitMidpoint ∈ Ioo (0 : I) 1 :=
  ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

private lemma isOpenEmbedding_shift_scale_fb {S : Type*} [TopologicalSpace S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (fun z : ℂ ↦ φ (z₀ + (r : ℂ) * z)) := by
  let e : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')).trans
      (Homeomorph.addLeft z₀)
  exact hφ.comp e.isOpenEmbedding

private lemma vertex_initial_arc {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) {v : S} {φ : ℂ → S} (hφ : IsOpenEmbedding φ)
    {z_v : ℂ} (hφz : φ z_v = v) {Γ : Set ℂ}
    {e : Fin G.numEdges} (he : e ∈ G.incEdges v) {m : I} (hm : m ∈ Ioo (0 : I) 1)
    (hm_Γ : G.orientFrom v e m ∈ φ '' Γ)
    (hm_in : ∀ t : I, t < m → G.orientFrom v e t ∈ φ '' jordanInside Γ) :
    ∃ (p : ℂ) (α : Path z_v p),
      p ∈ Γ ∧ Function.Injective α ∧
      (∀ t : I, φ (α t) = G.orientFrom v e (segParam 0 m t)) ∧
      α '' Ico (0 : I) 1 ⊆ jordanInside Γ ∧
      φ '' range α = G.orientFrom v e '' Icc 0 m ∧
      φ '' (α '' Ioo (0 : I) 1) = G.orientFrom v e '' Ioo 0 m := by
  have hin_rng : ∀ t : I, G.orientFrom v e (segParam 0 m t) ∈ range φ := fun t ↦ by
    by_cases ht1 : t = 1
    · rw [ht1, segParam_one]; obtain ⟨w, -, hw⟩ := hm_Γ; exact ⟨w, hw⟩
    · have hlt : segParam 0 m t < m := by
        rcases eq_or_lt_of_le t.property.1 with h0 | ht0
        · have ht0' : t = 0 := Subtype.ext h0.symm
          rw [ht0']; simpa using hm.1
        · exact (segParam_mem_Ioo hm.1 ⟨ht0, lt_of_le_of_ne t.property.2 ht1⟩).2
      obtain ⟨w, -, hw⟩ := hm_in _ hlt; exact ⟨w, hw⟩
  let φH : ℂ ≃ₜ range φ := hφ.isEmbedding.toHomeomorph
  let αC : C(I, ℂ) :=
    ⟨fun t ↦ φH.symm ⟨G.orientFrom v e (segParam 0 m t), hin_rng t⟩,
      φH.symm.continuous.comp
        (((G.orientFrom v e).continuous.comp (segParam 0 m).continuous).subtype_mk _)⟩
  have hφα : ∀ t : I, φ (αC t) = G.orientFrom v e (segParam 0 m t) := fun t ↦
    congrArg Subtype.val (φH.apply_symm_apply _)
  have hα0 : αC 0 = z_v := hφ.injective ((hφα 0).trans (by
    rw [segParam_zero, G.orientFrom_zero he, hφz]))
  let α : Path z_v (αC 1) := ⟨αC, hα0, rfl⟩
  have hp_Γ : αC 1 ∈ Γ := by
    obtain ⟨w, hwΓ, hweq⟩ := hm_Γ
    have heq : φ (αC 1) = φ w :=
      (hφα 1).trans ((congrArg _ (segParam_one 0 m)).trans hweq.symm)
    exact hφ.injective heq ▸ hwΓ
  have hα_inj : Function.Injective α := fun _ _ h ↦
    segParam_injective hm.1.ne
      (G.orientFrom_injective v e (by rw [← hφα, ← hφα]; exact congrArg φ h))
  refine ⟨αC 1, α, hp_Γ, hα_inj, hφα, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hlt : segParam 0 m t < m := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hm.1
      · exact (segParam_mem_Ioo hm.1 ⟨ht0, ht.2⟩).2
    obtain ⟨w, hw_in, hweq⟩ := hm_in _ hlt
    exact hφ.injective ((hφα t).trans hweq.symm) ▸ hw_in
  · rw [← segParam_range hm.1]; ext y; simp only [mem_image, mem_range]; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨segParam 0 m t, ⟨t, rfl⟩, (hφα t).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨α t, ⟨t, rfl⟩, hφα t⟩
  · rw [← segParam_image_Ioo hm.1]; ext y; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨segParam 0 m t, ⟨t, ht, rfl⟩, (hφα t).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨α t, ⟨t, ht, rfl⟩, hφα t⟩

private lemma exists_vertex_two_sectors
    {S : Type*} [TopologicalSpace S] [T2Space S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) {v : S} (hv : v ∈ G.verts)
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) {z_v : ℂ} (hφz : φ z_v = v)
    {e₁ e₂ : Fin G.numEdges} (he12 : e₁ ≠ e₂) (hinc : G.incEdges v = {e₁, e₂}) :
    ∃ (Γ : Set ℂ) (D₁ D₂ : Set ℂ) (m₁ m₂ : I),
      IsJordanCurve Γ ∧ z_v ∈ jordanInside Γ ∧
      IsOpen D₁ ∧ IsOpen D₂ ∧ IsConnected D₁ ∧ IsConnected D₂ ∧
      Disjoint D₁ D₂ ∧ m₁ ∈ Ioo (0 : I) 1 ∧ m₂ ∈ Ioo (0 : I) 1 ∧
      (φ '' jordanInside Γ) ∩ G.carrier =
        (G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂) ∧
      (φ '' jordanInside Γ) \ G.carrier = (φ '' D₁) ∪ (φ '' D₂) ∧
      G.orientFrom v e₁ '' Ioo 0 m₁ ⊆ closure (φ '' D₁) ∩ closure (φ '' D₂) ∧
      G.orientFrom v e₂ '' Ioo 0 m₂ ⊆ closure (φ '' D₁) ∩ closure (φ '' D₂) := by
  classical
  let ψ : ℂ → S := fun z ↦ φ (z_v + z)
  have hψ : IsOpenEmbedding ψ := by
    simpa [ψ] using isOpenEmbedding_shift_scale_fb hφ z_v zero_lt_one
  have hψ0 : ψ 0 = v := by simp [ψ, hφz]
  obtain ⟨δ, hδ_pos, -, Γ₀, m, hΓ₀_J, hΓ₀_ball, h0_in, hv_avoid, he_avoid,
    hm_cross⟩ := exists_vertex_crossing_curve G hv hψ hψ0
  let A : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ (δ : ℂ) (Complex.ofReal_ne_zero.mpr hδ_pos.ne')).trans
      (Homeomorph.addLeft z_v)
  have hφA : ∀ z : ℂ, φ (A z) = ψ ((δ : ℂ) * z) := fun _ ↦ rfl
  let Γ : Set ℂ := A '' Γ₀
  have hΓ_J : IsJordanCurve Γ := hΓ₀_J.image_homeomorph A
  have hΓ_in : jordanInside Γ = A '' jordanInside Γ₀ :=
    (image_jordanInside_homeomorph A Γ₀).symm
  have hΓ₀_fill_cb : filledHull Γ₀ ⊆ closedBall (0 : ℂ) 1 := by
    have henc : JordanStrictlyEncloses Γ₀ (sphere (0 : ℂ) (1 / 2)) := by
      rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (by norm_num)]; exact hΓ₀_ball
    have hsub := henc.filledHull_subset_jordanInside hΓ₀_J (isJordanCurve_sphere 0 (by norm_num))
    rw [jordanInside_sphere 0 (by norm_num)] at hsub
    exact hsub.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hzv_in : z_v ∈ jordanInside Γ := by
    rw [hΓ_in]; exact ⟨0, h0_in, by simp [A]⟩
  have he₁_inc : e₁ ∈ G.incEdges v := hinc ▸ Finset.mem_insert_self _ _
  have he₂_inc : e₂ ∈ G.incEdges v :=
    hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let m₁ : I := m ⟨e₁, he₁_inc⟩
  let m₂ : I := m ⟨e₂, he₂_inc⟩
  have hm₁ := hm_cross ⟨e₁, he₁_inc⟩
  have hm₂ := hm_cross ⟨e₂, he₂_inc⟩
  have htr_Γ : ∀ {x : S}, x ∈ (fun z ↦ ψ ((δ : ℂ) * z)) '' Γ₀ → x ∈ φ '' Γ := by
    rintro x ⟨z, hz, rfl⟩; exact ⟨A z, ⟨z, hz, rfl⟩, rfl⟩
  have htr_in : ∀ {x : S}, x ∈ (fun z ↦ ψ ((δ : ℂ) * z)) '' jordanInside Γ₀ →
      x ∈ φ '' jordanInside Γ := by
    rintro x ⟨z, hz, rfl⟩; exact ⟨A z, hΓ_in ▸ ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨p₁, α₁, hp₁_Γ, hα₁_inj, hφα₁, hα₁_in, -, hα₁_Ioo⟩ :=
    vertex_initial_arc G hφ hφz he₁_inc hm₁.1 (htr_Γ hm₁.2.1)
      (fun t ht ↦ htr_in (hm₁.2.2.1 t ht))
  obtain ⟨p₂, α₂, hp₂_Γ, hα₂_inj, hφα₂, hα₂_in, -, hα₂_Ioo⟩ :=
    vertex_initial_arc G hφ hφz he₂_inc hm₂.1 (htr_Γ hm₂.2.1)
      (fun t ht ↦ htr_in (hm₂.2.2.1 t ht))
  have hα_inter : range α₁ ∩ range α₂ ⊆ {z_v} := by
    rintro z ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
    by_cases h1 : t₁ = 0
    · exact h1 ▸ α₁.source
    · obtain ⟨s₁, hs₁, hse₁⟩ := G.orientFrom_mem_Ioo_iff v e₁
        (show segParam 0 m₁ t₁ ∈ Ioo (0 : I) 1 from by
          have hgt : (0 : I) < segParam 0 m₁ t₁ := by
            rcases eq_or_lt_of_le t₁.property.2 with h1' | ht1
            · have ht1' : t₁ = 1 := Subtype.ext h1'
              rw [ht1']; simpa using hm₁.1.1
            · exact (segParam_mem_Ioo hm₁.1.1 ⟨lt_of_le_of_ne t₁.property.1 (Ne.symm h1), ht1⟩).1
          exact ⟨hgt, (segParam_range hm₁.1.1 ▸ mem_range_self t₁).2.trans_lt hm₁.1.2⟩)
      obtain ⟨s₂, hs₂⟩ :=
        (G.range_orientFrom v e₂).subset (mem_range_self (segParam 0 m₂ t₂))
      exact (G.edge_open_disjoint_edge e₁ e₂ he12 s₁ hs₁ s₂
        (hse₁.symm.trans ((hφα₁ t₁).symm.trans ((congrArg φ ht₂.symm).trans
          ((hφα₂ t₂).trans hs₂.symm))))).elim
  have hp12 : p₁ ≠ p₂ := fun heq ↦
    (mem_jordanInside_iff.mp hzv_in).2
      ((mem_singleton_iff.mp
        (hα_inter ⟨⟨1, α₁.target⟩, ⟨1, α₂.target.trans heq.symm⟩⟩)) ▸ hp₁_Γ)
  let γ : Path p₁ p₂ := α₁.symm.trans α₂
  have hγ_inj : Function.Injective γ :=
    injective_path_trans (hα₁_inj.comp unitInterval.symm_involutive.injective) hα₂_inj
      (by simpa [Path.symm_range] using hα_inter)
  have hγ_Ioo : γ '' Ioo (0 : I) 1 ⊆ filledHull Γ \ Γ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← jordanInside_def]
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    dsimp only [γ]; rw [Path.trans_apply]; split_ifs with hle
    · refine hα₁_in ⟨unitInterval.symm ⟨2 * (t : ℝ), ⟨by linarith, by linarith⟩⟩,
        ⟨(unitInterval.symm _).property.1, ?_⟩, rfl⟩
      change 1 - 2 * (t : ℝ) < 1; linarith
    · refine hα₂_in ⟨⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith⟩⟩,
        ⟨by change (0 : ℝ) ≤ 2 * (t : ℝ) - 1; linarith, ?_⟩, rfl⟩
      change 2 * (t : ℝ) - 1 < 1; linarith
  have hγ_inter_Γ : range γ ∩ Γ = {p₁, p₂} := by
    ext w; constructor
    · rintro ⟨⟨t, rfl⟩, hwΓ⟩
      by_cases ht0 : t = 0
      · exact Or.inl (ht0 ▸ γ.source)
      · by_cases ht1 : t = 1
        · exact Or.inr (ht1 ▸ γ.target)
        · exact (hγ_Ioo ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
            lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩).2 hwΓ |>.elim
    · rintro (rfl | rfl)
      · exact ⟨⟨0, γ.source⟩, hp₁_Γ⟩
      · exact ⟨⟨1, γ.target⟩, hp₂_Γ⟩
  obtain ⟨Γ₁, Γ₂, hΓ₁_inj, hΓ₂_inj, hΓ_U, hΓ_I⟩ :=
    exists_two_arcs_of_isJordanCurve hΓ_J hp₁_Γ hp₂_Γ hp12
  have htriad : IsThetaTriad Γ₁ γ Γ₂ := by
    rw [isThetaTriad_def]
    refine ⟨hΓ₁_inj, hγ_inj, hΓ₂_inj, ?_, ?_, hΓ_I⟩
    · ext w; constructor
      · rintro ⟨h1, hγ⟩; exact hγ_inter_Γ ▸ ⟨hγ, hΓ_U ▸ Or.inl h1⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, Γ₁.source⟩, ⟨0, γ.source⟩⟩
        · exact ⟨⟨1, Γ₁.target⟩, ⟨1, γ.target⟩⟩
    · ext w; constructor
      · rintro ⟨hγ, h2⟩; exact hγ_inter_Γ ▸ ⟨hγ, hΓ_U ▸ Or.inr h2⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, γ.source⟩, ⟨0, Γ₂.source⟩⟩
        · exact ⟨⟨1, γ.target⟩, ⟨1, Γ₂.target⟩⟩
  have hcross : γ '' Ioo (0 : I) 1 ⊆
      filledHull (range Γ₁ ∪ range Γ₂) \ (range Γ₁ ∪ range Γ₂) :=
    hΓ_U.symm ▸ hγ_Ioo
  let D₁ : Set ℂ := jordanInside (range Γ₁ ∪ range γ)
  let D₂ : Set ℂ := jordanInside (range Γ₂ ∪ range γ)
  have hJ₁ : IsJordanCurve (range Γ₁ ∪ range γ) := htriad.isJordanCurve_union_left
  have hJ₂ : IsJordanCurve (range Γ₂ ∪ range γ) := htriad.symm₂₃.isJordanCurve_union_mid
  have hsplit := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
  rw [hΓ_U, ← jordanInside_def, ← jordanInside_def, ← jordanInside_def] at hsplit
  have hdisj := htriad.disjoint_inside_of_crosscut hcross
  rw [← jordanInside_def, ← jordanInside_def] at hdisj
  have hcar_in : (φ '' jordanInside Γ) ∩ G.carrier =
      (G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂) := by
    ext x; constructor
    · rintro ⟨⟨z, hz_in, rfl⟩, hxG⟩
      obtain ⟨w, hw_in, rfl⟩ := hΓ_in ▸ hz_in
      have hw_cb : φ (A w) ∈ (fun u ↦ ψ ((δ : ℂ) * u)) '' closedBall (0 : ℂ) 1 :=
        ⟨w, hΓ₀_fill_cb (jordanInside_subset_filledHull Γ₀ hw_in), rfl⟩
      rcases (G.mem_carrier_iff _).mp hxG with hxV | ⟨e, t, ht⟩
      · by_cases hxv : φ (A w) = v
        · exact Or.inl ⟨0, ⟨le_rfl, hm₁.1.1⟩,
            (G.orientFrom_zero he₁_inc).trans hxv.symm⟩
        · exact (hv_avoid _ (Finset.mem_erase.mpr ⟨hxv, hxV⟩) hw_cb).elim
      · by_cases he_inc : e ∈ G.incEdges v
        · obtain ⟨s, hs⟩ := (G.range_orientFrom v e).symm.subset ⟨t, ht⟩
          have hs_lt : s < m ⟨e, he_inc⟩ := by
            rcases lt_trichotomy s (m ⟨e, he_inc⟩) with hlt | rfl | hgt
            · exact hlt
            · obtain ⟨u, huΓ, hueq⟩ := (hm_cross ⟨e, he_inc⟩).2.1
              have hwu : w = u := A.injective
                (hφ.injective ((hφA w).trans (hs.symm.trans (hueq.symm.trans (hφA u).symm))))
              exact ((mem_jordanInside_iff.mp hw_in).2 (hwu ▸ huΓ)).elim
            · exact ((hm_cross ⟨e, he_inc⟩).2.2.2 s hgt
                ⟨w, jordanInside_subset_filledHull Γ₀ hw_in,
                  (hφA w).symm.trans hs.symm⟩).elim
          rw [hinc] at he_inc
          rcases Finset.mem_insert.mp he_inc with rfl | he2
          · exact Or.inl ⟨s, ⟨s.property.1, hs_lt⟩, hs⟩
          · rcases Finset.mem_singleton.mp he2 with rfl
            exact Or.inr ⟨s, ⟨s.property.1, hs_lt⟩, hs⟩
        · exact (Set.disjoint_left.mp (he_avoid e he_inc) ⟨t, ht⟩ hw_cb).elim
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨htr_in (hm₁.2.2.1 t ht.2),
          (G.mem_carrier_iff _).mpr
            (Or.inr ⟨e₁, G.range_orientFrom v e₁ ▸ mem_range_self t⟩)⟩
      · exact ⟨htr_in (hm₂.2.2.1 t ht.2),
          (G.mem_carrier_iff _).mpr
            (Or.inr ⟨e₂, G.range_orientFrom v e₂ ▸ mem_range_self t⟩)⟩
  have hγ_inter_in : jordanInside Γ ∩ range γ =
      (α₁ '' Ico (0 : I) 1) ∪ (α₂ '' Ico (0 : I) 1) := by
    ext z; constructor
    · rintro ⟨hz_in, hzγ⟩
      have hz_notΓ : z ∉ Γ := (mem_jordanInside_iff.mp hz_in).2
      rw [Path.trans_range, Path.symm_range] at hzγ
      rcases hzγ with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inl ⟨t, ⟨t.property.1, lt_of_le_of_ne t.property.2 fun h1 ↦
          hz_notΓ (h1 ▸ α₁.target.symm ▸ hp₁_Γ)⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨t.property.1, lt_of_le_of_ne t.property.2 fun h1 ↦
          hz_notΓ (h1 ▸ α₂.target.symm ▸ hp₂_Γ)⟩, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨hα₁_in ⟨t, ht, rfl⟩,
          (Path.trans_range α₁.symm α₂).symm.subset
            (Or.inl ((Path.symm_range α₁).symm.subset (mem_range_self t)))⟩
      · exact ⟨hα₂_in ⟨t, ht, rfl⟩,
          (Path.trans_range α₁.symm α₂).symm.subset (Or.inr (mem_range_self t))⟩
  have hIco_eq : ∀ {ea : Fin G.numEdges} {ma : I} {pa : ℂ} {αa : Path z_v pa},
      ma ∈ Ioo (0 : I) 1 → (∀ t : I, φ (αa t) = G.orientFrom v ea (segParam 0 ma t)) →
      φ '' (αa '' Ico (0 : I) 1) = G.orientFrom v ea '' Ico 0 ma := by
    intro ea ma pa αa hma hfa; ext y; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨segParam 0 ma t, ⟨(segParam 0 ma t).property.1, ?_⟩, (hfa t).symm⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hma.1
      · exact (segParam_mem_Ioo hma.1 ⟨ht0, ht.2⟩).2
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, ht⟩ := (segParam_range hma.1).symm.subset ⟨hs.1, hs.2.le⟩
      have ht_lt : t < 1 := lt_of_le_of_ne t.property.2 fun h1 ↦
        hs.2.ne (by rw [← ht, h1, segParam_one])
      exact ⟨_, ⟨t, ⟨t.property.1, ht_lt⟩, rfl⟩, (hfa t).trans (congrArg _ ht)⟩
  have hφ_γ_in : φ '' (jordanInside Γ ∩ range γ) =
      (G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂) := by
    rw [hγ_inter_in, image_union, hIco_eq hm₁.1 hφα₁, hIco_eq hm₂.1 hφα₂]
  have hdiff : (φ '' jordanInside Γ) \ G.carrier = (φ '' D₁) ∪ (φ '' D₂) := by
    have h1 : (φ '' jordanInside Γ) \ G.carrier =
        (φ '' jordanInside Γ) \ ((φ '' jordanInside Γ) ∩ G.carrier) := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [h1, hcar_in, ← hφ_γ_in, ← image_sdiff hφ.injective, ← image_union, ← hsplit]
    congr 1; ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  have hcl_sub : ∀ {s : Set ℂ} {D : Set ℂ},
      s ⊆ frontier D → φ '' s ⊆ closure (φ '' D) := by
    intro s D hs
    exact (image_mono (hs.trans frontier_subset_closure)).trans
      (image_closure_subset_closure_image hφ.continuous)
  have hfr₁ : frontier D₁ = range Γ₁ ∪ range γ := hJ₁.frontier_jordanInside
  have hfr₂ : frontier D₂ = range Γ₂ ∪ range γ := hJ₂.frontier_jordanInside
  refine ⟨Γ, D₁, D₂, m₁, m₂, hΓ_J, hzv_in,
    hJ₁.isOpen_jordanInside, hJ₂.isOpen_jordanInside,
    hJ₁.isConnected_jordanInside, hJ₂.isConnected_jordanInside,
    hdisj, hm₁.1, hm₂.1, hcar_in, hdiff, ?_, ?_⟩
  · rw [← hα₁_Ioo]
    have hsub : α₁ '' Ioo (0 : I) 1 ⊆ range γ :=
      (image_subset_range _ _).trans
        (((Path.symm_range α₁).symm.subset.trans subset_union_left).trans
          (Path.trans_range α₁.symm α₂).symm.subset)
    exact subset_inter (hcl_sub (hfr₁.symm ▸ hsub.trans subset_union_right))
      (hcl_sub (hfr₂.symm ▸ hsub.trans subset_union_right))
  · rw [← hα₂_Ioo]
    have hsub : α₂ '' Ioo (0 : I) 1 ⊆ range γ :=
      (image_subset_range _ _).trans
        (subset_union_right.trans (Path.trans_range α₁.symm α₂).symm.subset)
    exact subset_inter (hcl_sub (hfr₁.symm ▸ hsub.trans subset_union_right))
      (hcl_sub (hfr₂.symm ▸ hsub.trans subset_union_right))

private lemma exists_vertex_three_sectors
    {S : Type*} [TopologicalSpace S] [T2Space S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) {v : S} (hv : v ∈ G.verts)
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) {z_v : ℂ} (hφz : φ z_v = v)
    {e₁ e₂ e₃ : Fin G.numEdges}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hinc : G.incEdges v = {e₁, e₂, e₃}) :
    ∃ (Γ : Set ℂ) (D₁ D₂ D₂₁ D₂₂ : Set ℂ) (m₁ m₂ m₃ : I),
      IsJordanCurve Γ ∧ z_v ∈ jordanInside Γ ∧
      IsOpen D₁ ∧ IsOpen D₂ ∧ IsOpen D₂₁ ∧ IsOpen D₂₂ ∧
      IsConnected D₁ ∧ IsConnected D₂ ∧ IsConnected D₂₁ ∧ IsConnected D₂₂ ∧
      Disjoint D₁ D₂ ∧ Disjoint D₂₁ D₂₂ ∧ D₂₁ ⊆ D₂ ∧ D₂₂ ⊆ D₂ ∧
      m₁ ∈ Ioo (0 : I) 1 ∧ m₂ ∈ Ioo (0 : I) 1 ∧ m₃ ∈ Ioo (0 : I) 1 ∧
      (φ '' jordanInside Γ) ∩ G.carrier =
        (G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂) ∪
          (G.orientFrom v e₃ '' Ico 0 m₃) ∧
      (φ '' jordanInside Γ) \
          ((G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂)) =
        (φ '' D₁) ∪ (φ '' D₂) ∧
      G.orientFrom v e₃ '' Ioo 0 m₃ ⊆ φ '' D₂ ∧
      (φ '' jordanInside Γ) \ G.carrier = (φ '' D₁) ∪ (φ '' D₂₁) ∪ (φ '' D₂₂) ∧
      (G.orientFrom v e₁ '' Ioo 0 m₁ ⊆ closure (φ '' D₁) ∩ closure (φ '' D₂₁) ∧
        Disjoint (G.orientFrom v e₁ '' Ioo 0 m₁) (φ '' closure D₂₂)) ∧
      (G.orientFrom v e₂ '' Ioo 0 m₂ ⊆ closure (φ '' D₁) ∩ closure (φ '' D₂₂) ∧
        Disjoint (G.orientFrom v e₂ '' Ioo 0 m₂) (φ '' closure D₂₁)) ∧
      (G.orientFrom v e₃ '' Ioo 0 m₃ ⊆ closure (φ '' D₂₁) ∩ closure (φ '' D₂₂) ∧
        Disjoint (G.orientFrom v e₃ '' Ioo 0 m₃) (φ '' closure D₁)) := by
  classical
  let ψ : ℂ → S := fun z ↦ φ (z_v + z)
  have hψ : IsOpenEmbedding ψ := by
    simpa [ψ] using isOpenEmbedding_shift_scale_fb hφ z_v zero_lt_one
  have hψ0 : ψ 0 = v := by simp [ψ, hφz]
  obtain ⟨δ, hδ_pos, -, Γ₀, m, hΓ₀_J, hΓ₀_ball, h0_in, hv_avoid, he_avoid,
    hm_cross⟩ := exists_vertex_crossing_curve G hv hψ hψ0
  let A : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ (δ : ℂ) (Complex.ofReal_ne_zero.mpr hδ_pos.ne')).trans
      (Homeomorph.addLeft z_v)
  have hφA : ∀ z : ℂ, φ (A z) = ψ ((δ : ℂ) * z) := fun _ ↦ rfl
  let Γ : Set ℂ := A '' Γ₀
  have hΓ_J : IsJordanCurve Γ := hΓ₀_J.image_homeomorph A
  have hΓ_in : jordanInside Γ = A '' jordanInside Γ₀ :=
    (image_jordanInside_homeomorph A Γ₀).symm
  have hΓ₀_fill_cb : filledHull Γ₀ ⊆ closedBall (0 : ℂ) 1 := by
    have henc : JordanStrictlyEncloses Γ₀ (sphere (0 : ℂ) (1 / 2)) := by
      rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (by norm_num)]; exact hΓ₀_ball
    have hsub := henc.filledHull_subset_jordanInside hΓ₀_J (isJordanCurve_sphere 0 (by norm_num))
    rw [jordanInside_sphere 0 (by norm_num)] at hsub
    exact hsub.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hzv_in : z_v ∈ jordanInside Γ := by rw [hΓ_in]; exact ⟨0, h0_in, by simp [A]⟩
  have he₁_inc : e₁ ∈ G.incEdges v := hinc ▸ Finset.mem_insert_self _ _
  have he₂_inc : e₂ ∈ G.incEdges v :=
    hinc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have he₃_inc : e₃ ∈ G.incEdges v :=
    hinc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let m₁ : I := m ⟨e₁, he₁_inc⟩
  let m₂ : I := m ⟨e₂, he₂_inc⟩
  let m₃ : I := m ⟨e₃, he₃_inc⟩
  have hm₁ := hm_cross ⟨e₁, he₁_inc⟩
  have hm₂ := hm_cross ⟨e₂, he₂_inc⟩
  have hm₃ := hm_cross ⟨e₃, he₃_inc⟩
  have htr_Γ : ∀ {x : S}, x ∈ (fun z ↦ ψ ((δ : ℂ) * z)) '' Γ₀ → x ∈ φ '' Γ := by
    rintro x ⟨z, hz, rfl⟩; exact ⟨A z, ⟨z, hz, rfl⟩, rfl⟩
  have htr_in : ∀ {x : S}, x ∈ (fun z ↦ ψ ((δ : ℂ) * z)) '' jordanInside Γ₀ →
      x ∈ φ '' jordanInside Γ := by
    rintro x ⟨z, hz, rfl⟩; exact ⟨A z, hΓ_in ▸ ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨p₁, α₁, hp₁_Γ, hα₁_inj, hφα₁, hα₁_in, -, hα₁_Ioo⟩ :=
    vertex_initial_arc G hφ hφz he₁_inc hm₁.1 (htr_Γ hm₁.2.1)
      (fun t ht ↦ htr_in (hm₁.2.2.1 t ht))
  obtain ⟨p₂, α₂, hp₂_Γ, hα₂_inj, hφα₂, hα₂_in, -, hα₂_Ioo⟩ :=
    vertex_initial_arc G hφ hφz he₂_inc hm₂.1 (htr_Γ hm₂.2.1)
      (fun t ht ↦ htr_in (hm₂.2.2.1 t ht))
  obtain ⟨p₃, α₃, hp₃_Γ, hα₃_inj, hφα₃, hα₃_in, -, hα₃_Ioo⟩ :=
    vertex_initial_arc G hφ hφz he₃_inc hm₃.1 (htr_Γ hm₃.2.1)
      (fun t ht ↦ htr_in (hm₃.2.2.1 t ht))
  have hα_pair : ∀ {ea eb : Fin G.numEdges} {ma mb : I} {pa pb : ℂ}
      {αa : Path z_v pa} {αb : Path z_v pb},
      ea ≠ eb → ma ∈ Ioo (0 : I) 1 → mb ∈ Ioo (0 : I) 1 →
      (∀ t : I, φ (αa t) = G.orientFrom v ea (segParam 0 ma t)) →
      (∀ t : I, φ (αb t) = G.orientFrom v eb (segParam 0 mb t)) →
      range αa ∩ range αb ⊆ {z_v} := by
    intro ea eb ma mb pa pb αa αb hne hma hmb hfa hfb
    rintro z ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
    by_cases h1 : t₁ = 0
    · exact h1 ▸ αa.source
    · obtain ⟨s₁, hs₁, hse₁⟩ := G.orientFrom_mem_Ioo_iff v ea
        (show segParam 0 ma t₁ ∈ Ioo (0 : I) 1 from by
          have hgt : (0 : I) < segParam 0 ma t₁ := by
            rcases eq_or_lt_of_le t₁.property.2 with h1' | ht1
            · have ht1' : t₁ = 1 := Subtype.ext h1'
              rw [ht1']; simpa using hma.1
            · exact (segParam_mem_Ioo hma.1 ⟨lt_of_le_of_ne t₁.property.1 (Ne.symm h1), ht1⟩).1
          exact ⟨hgt, (segParam_range hma.1 ▸ mem_range_self t₁).2.trans_lt hma.2⟩)
      obtain ⟨s₂, hs₂⟩ :=
        (G.range_orientFrom v eb).subset (mem_range_self (segParam 0 mb t₂))
      exact (G.edge_open_disjoint_edge ea eb hne s₁ hs₁ s₂
        (hse₁.symm.trans ((hfa t₁).symm.trans ((congrArg φ ht₂.symm).trans
          ((hfb t₂).trans hs₂.symm))))).elim
  have hα12 := hα_pair h12 hm₁.1 hm₂.1 hφα₁ hφα₂
  have hα13 := hα_pair h13 hm₁.1 hm₃.1 hφα₁ hφα₃
  have hα23 := hα_pair h23 hm₂.1 hm₃.1 hφα₂ hφα₃
  have hp12 : p₁ ≠ p₂ := fun heq ↦
    (mem_jordanInside_iff.mp hzv_in).2
      ((mem_singleton_iff.mp
        (hα12 ⟨⟨1, α₁.target⟩, ⟨1, α₂.target.trans heq.symm⟩⟩)) ▸ hp₁_Γ)
  have hp13 : p₁ ≠ p₃ := fun heq ↦
    (mem_jordanInside_iff.mp hzv_in).2
      ((mem_singleton_iff.mp
        (hα13 ⟨⟨1, α₁.target⟩, ⟨1, α₃.target.trans heq.symm⟩⟩)) ▸ hp₁_Γ)
  have hp23 : p₂ ≠ p₃ := fun heq ↦
    (mem_jordanInside_iff.mp hzv_in).2
      ((mem_singleton_iff.mp
        (hα23 ⟨⟨1, α₂.target⟩, ⟨1, α₃.target.trans heq.symm⟩⟩)) ▸ hp₂_Γ)
  -- First crosscut: `γ₁₂ = α₁.symm.trans α₂` splits `jordanInside Γ` into two halves.
  let γ₁₂ : Path p₁ p₂ := α₁.symm.trans α₂
  have hγ₁₂_inj : Function.Injective γ₁₂ :=
    injective_path_trans (hα₁_inj.comp unitInterval.symm_involutive.injective) hα₂_inj
      (by simpa [Path.symm_range] using hα12)
  have hγ₁₂_Ioo : γ₁₂ '' Ioo (0 : I) 1 ⊆ filledHull Γ \ Γ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← jordanInside_def]
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    dsimp only [γ₁₂]; rw [Path.trans_apply]; split_ifs with hle
    · refine hα₁_in ⟨unitInterval.symm ⟨2 * (t : ℝ), ⟨by linarith, by linarith⟩⟩,
        ⟨(unitInterval.symm _).property.1, ?_⟩, rfl⟩
      change 1 - 2 * (t : ℝ) < 1; linarith
    · refine hα₂_in ⟨⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith⟩⟩,
        ⟨by change (0 : ℝ) ≤ 2 * (t : ℝ) - 1; linarith, ?_⟩, rfl⟩
      change 2 * (t : ℝ) - 1 < 1; linarith
  have hγ₁₂_inter_Γ : range γ₁₂ ∩ Γ = {p₁, p₂} := by
    ext w; constructor
    · rintro ⟨⟨t, rfl⟩, hwΓ⟩
      by_cases ht0 : t = 0
      · exact Or.inl (ht0 ▸ γ₁₂.source)
      · by_cases ht1 : t = 1
        · exact Or.inr (ht1 ▸ γ₁₂.target)
        · exact (hγ₁₂_Ioo ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
            lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩).2 hwΓ |>.elim
    · rintro (rfl | rfl)
      · exact ⟨⟨0, γ₁₂.source⟩, hp₁_Γ⟩
      · exact ⟨⟨1, γ₁₂.target⟩, hp₂_Γ⟩
  obtain ⟨Γa, Γb, hΓa_inj, hΓb_inj, hΓ_U0, hΓ_I0⟩ :=
    exists_two_arcs_of_isJordanCurve hΓ_J hp₁_Γ hp₂_Γ hp12
  have htriad₀ : IsThetaTriad Γa γ₁₂ Γb := by
    rw [isThetaTriad_def]
    refine ⟨hΓa_inj, hγ₁₂_inj, hΓb_inj, ?_, ?_, hΓ_I0⟩
    · ext w; constructor
      · rintro ⟨h1, hγ⟩; exact hγ₁₂_inter_Γ ▸ ⟨hγ, hΓ_U0 ▸ Or.inl h1⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, Γa.source⟩, ⟨0, γ₁₂.source⟩⟩
        · exact ⟨⟨1, Γa.target⟩, ⟨1, γ₁₂.target⟩⟩
    · ext w; constructor
      · rintro ⟨hγ, h2⟩; exact hγ₁₂_inter_Γ ▸ ⟨hγ, hΓ_U0 ▸ Or.inr h2⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, γ₁₂.source⟩, ⟨0, Γb.source⟩⟩
        · exact ⟨⟨1, γ₁₂.target⟩, ⟨1, Γb.target⟩⟩
  have hcross₀ : γ₁₂ '' Ioo (0 : I) 1 ⊆
      filledHull (range Γa ∪ range Γb) \ (range Γa ∪ range Γb) :=
    hΓ_U0.symm ▸ hγ₁₂_Ioo
  have hα₃_Ioo_sub : α₃ '' Ioo (0 : I) 1 ⊆ jordanInside Γ \ range γ₁₂ := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hα₃_in ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, fun hmem ↦ ?_⟩
    rw [Path.trans_range, Path.symm_range] at hmem
    have hzv : α₃ t = z_v := by
      rcases hmem with h1 | h2
      · exact mem_singleton_iff.mp (hα13 ⟨h1, mem_range_self t⟩)
      · exact mem_singleton_iff.mp (hα23 ⟨h2, mem_range_self t⟩)
    exact ht.1.ne' (hα₃_inj (hzv.trans α₃.source.symm))
  have hα₃_conn : IsConnected (α₃ '' Ioo (0 : I) 1) :=
    IsConnected.image ⟨⟨unitMidpoint, unitMidpoint_mem_Ioo_vs⟩, isPreconnected_Ioo⟩
      α₃ α₃.continuous.continuousOn
  have hsplit₀ := htriad₀.inside_sdiff_range_eq_union_of_crosscut hcross₀
  rw [hΓ_U0, ← jordanInside_def, ← jordanInside_def, ← jordanInside_def] at hsplit₀
  have hdisj₀ := htriad₀.disjoint_inside_of_crosscut hcross₀
  rw [← jordanInside_def, ← jordanInside_def] at hdisj₀
  -- Pick `Γ₁, Γ₂` so `α₃ '' Ioo 0 1 ⊆ jordanInside (range Γ₂ ∪ range γ₁₂)`.
  have hpick : ∃ (Γ₁ Γ₂ : Path p₁ p₂),
      IsThetaTriad Γ₁ γ₁₂ Γ₂ ∧ range Γ₁ ∪ range Γ₂ = Γ ∧
      α₃ '' Ioo (0 : I) 1 ⊆ jordanInside (range Γ₂ ∪ range γ₁₂) := by
    have hcov : α₃ '' Ioo (0 : I) 1 ⊆
        jordanInside (range Γa ∪ range γ₁₂) ∪
          jordanInside (range Γb ∪ range γ₁₂) :=
      hsplit₀ ▸ hα₃_Ioo_sub
    have hOa := htriad₀.isJordanCurve_union_left.isOpen_jordanInside
    have hOb := htriad₀.symm₂₃.isJordanCurve_union_mid.isOpen_jordanInside
    by_cases hA : (α₃ '' Ioo (0 : I) 1 ∩ jordanInside (range Γa ∪ range γ₁₂)).Nonempty
    · have hB_emp :
          ¬ (α₃ '' Ioo (0 : I) 1 ∩ jordanInside (range Γb ∪ range γ₁₂)).Nonempty :=
        fun hB ↦ by
          obtain ⟨z, -, hzA, hzB⟩ := hα₃_conn.isPreconnected _ _ hOa hOb hcov hA hB
          exact Set.disjoint_left.mp hdisj₀ hzA hzB
      refine ⟨Γb, Γa, htriad₀.symm₁₃, union_comm _ _ ▸ hΓ_U0, fun z hz ↦ ?_⟩
      rcases hcov hz with hza | hzb
      · exact hza
      · exact (hB_emp ⟨z, hz, hzb⟩).elim
    · refine ⟨Γa, Γb, htriad₀, hΓ_U0, fun z hz ↦ ?_⟩
      rcases hcov hz with hza | hzb
      · exact (hA ⟨z, hz, hza⟩).elim
      · exact hzb
  obtain ⟨Γ₁, Γ₂, htriad₁, hΓ_U, hα₃_in_D₂⟩ := hpick
  have hcross₁ : γ₁₂ '' Ioo (0 : I) 1 ⊆
      filledHull (range Γ₁ ∪ range Γ₂) \ (range Γ₁ ∪ range Γ₂) :=
    hΓ_U.symm ▸ hγ₁₂_Ioo
  let D₁ : Set ℂ := jordanInside (range Γ₁ ∪ range γ₁₂)
  let D₂ : Set ℂ := jordanInside (range Γ₂ ∪ range γ₁₂)
  have hJ₁ : IsJordanCurve (range Γ₁ ∪ range γ₁₂) := htriad₁.isJordanCurve_union_left
  have hJ₂ : IsJordanCurve (range Γ₂ ∪ range γ₁₂) :=
    htriad₁.symm₂₃.isJordanCurve_union_mid
  have hsplit₁ := htriad₁.inside_sdiff_range_eq_union_of_crosscut hcross₁
  rw [hΓ_U, ← jordanInside_def, ← jordanInside_def, ← jordanInside_def] at hsplit₁
  have hdisj₁ := htriad₁.disjoint_inside_of_crosscut hcross₁
  rw [← jordanInside_def, ← jordanInside_def] at hdisj₁
  -- Split `Γ₂` at `p₃ ∈ range Γ₂ \ {p₁, p₂}` to form `(A₁, α₃, A₂)`.
  have hp₃_mem_Γ₂ : p₃ ∈ range Γ₂ := by
    have hp₃_cl : p₃ ∈ closure D₂ := by
      have h1_cl : (1 : I) ∈ closure (Ioo (0 : I) 1) := by
        rw [Metric.mem_closure_iff]; intro ε hε
        let s : I := ⟨max (1 / 2) (1 - ε / 2), le_max_of_le_left (by norm_num),
          max_le (by norm_num) (by linarith)⟩
        refine ⟨s, ⟨show (0 : ℝ) < max _ _ from lt_max_of_lt_left (by norm_num),
          show max _ _ < 1 from max_lt (by norm_num) (by linarith)⟩, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hs_val : (s : ℝ) = max (1 / 2 : ℝ) (1 - ε / 2) := rfl
        have h1_val : ((1 : I) : ℝ) = 1 := rfl
        have h1 : (1 - ε / 2 : ℝ) ≤ (s : ℝ) := hs_val ▸ le_max_right _ _
        have h2 : (s : ℝ) < 1 := hs_val ▸ max_lt (by norm_num) (by linarith)
        constructor <;> linarith
      exact (closure_mono hα₃_in_D₂)
        (image_closure_subset_closure_image α₃.continuous ⟨1, h1_cl, α₃.target⟩)
    rw [hJ₂.closure_jordanInside] at hp₃_cl
    have hp₃_notD₂ : p₃ ∉ D₂ := fun h ↦ by
      have hsub : D₂ ⊆ jordanInside Γ :=
        (subset_union_right.trans hsplit₁.symm.subset).trans Set.sdiff_subset
      exact (mem_jordanInside_iff.mp (hsub h)).2 hp₃_Γ
    have hp₃_on : p₃ ∈ range Γ₂ ∪ range γ₁₂ := by
      by_contra hnot; exact hp₃_notD₂ (mem_jordanInside_iff.mpr ⟨hp₃_cl, hnot⟩)
    refine hp₃_on.resolve_right fun hγ ↦ ?_
    rcases (hγ₁₂_inter_Γ.subset ⟨hγ, hp₃_Γ⟩ : p₃ ∈ ({p₁, p₂} : Set ℂ)) with
      h1 | h2
    · exact hp13 h1.symm
    · exact hp23 h2.symm
  obtain ⟨s₃, hs₃_eq⟩ := hp₃_mem_Γ₂
  have hs₃_Ioo : s₃ ∈ Ioo (0 : I) 1 :=
    ⟨lt_of_le_of_ne s₃.property.1
        (Ne.symm fun h0 ↦ hp13 (Γ₂.source.symm.trans (h0 ▸ hs₃_eq))),
     lt_of_le_of_ne s₃.property.2 fun h1 ↦ hp23 (Γ₂.target.symm.trans (h1 ▸ hs₃_eq))⟩
  let Γ₂a : Path p₁ p₃ :=
    ⟨Γ₂.toContinuousMap.comp (segParam 0 s₃), by simp [Γ₂.source], by simp [hs₃_eq]⟩
  let Γ₂b : Path p₃ p₂ :=
    ⟨Γ₂.toContinuousMap.comp (segParam s₃ 1), by simp [hs₃_eq], by simp [Γ₂.target]⟩
  have hΓ₂_inj : Function.Injective Γ₂ := (isThetaTriad_def _ _ _ |>.mp htriad₁).2.2.1
  have hΓ₂a_inj : Function.Injective Γ₂a :=
    hΓ₂_inj.comp (segParam_injective hs₃_Ioo.1.ne)
  have hΓ₂b_inj : Function.Injective Γ₂b :=
    hΓ₂_inj.comp (segParam_injective hs₃_Ioo.2.ne)
  have hΓ₂_split : range Γ₂a ∪ range Γ₂b = range Γ₂ := by
    ext w; simp only [mem_union, mem_range]; constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      rcases le_total t s₃ with hle | hge
      · obtain ⟨u, hu⟩ := (segParam_range hs₃_Ioo.1).symm.subset ⟨t.property.1, hle⟩
        exact Or.inl ⟨u, congrArg Γ₂ hu⟩
      · obtain ⟨u, hu⟩ := (segParam_range hs₃_Ioo.2).symm.subset ⟨hge, t.property.2⟩
        exact Or.inr ⟨u, congrArg Γ₂ hu⟩
  have hΓ₂ab_inter : range Γ₂a ∩ range Γ₂b = {p₃} := by
    ext w; constructor
    · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
      have heq := hΓ₂_inj ht₂
      have h1 : segParam 0 s₃ t₁ ≤ s₃ :=
        (segParam_range hs₃_Ioo.1 ▸ mem_range_self t₁).2
      have h2 : s₃ ≤ segParam s₃ 1 t₂ :=
        (segParam_range hs₃_Ioo.2 ▸ mem_range_self t₂).1
      have hs : segParam 0 s₃ t₁ = s₃ := le_antisymm h1 (heq ▸ h2)
      exact (congrArg Γ₂ hs).trans hs₃_eq
    · rintro rfl; exact ⟨⟨1, Γ₂a.target⟩, ⟨0, Γ₂b.source⟩⟩
  have hα₁_Γ₂ : range α₁ ∩ range Γ₂ = {p₁} := by
    ext w; constructor
    · rintro ⟨h1, h2⟩
      have h12 : w ∈ range γ₁₂ ∩ range Γ₂ :=
        ⟨(Path.trans_range α₁.symm α₂).symm.subset
          (Or.inl ((Path.symm_range α₁).symm.subset h1)), h2⟩
      have hpair := (isThetaTriad_def _ _ _ |>.mp htriad₁).2.2.2.2.1 ▸ h12
      rcases hpair with rfl | rfl
      · rfl
      · exact ((mem_jordanInside_iff.mp hzv_in).2
          ((mem_singleton_iff.mp (hα12 ⟨h1, ⟨1, α₂.target⟩⟩)) ▸ hp₂_Γ)).elim
    · rintro rfl; exact ⟨⟨1, α₁.target⟩, ⟨0, Γ₂.source⟩⟩
  have hα₂_Γ₂ : range α₂ ∩ range Γ₂ = {p₂} := by
    ext w; constructor
    · rintro ⟨h1, h2⟩
      have h12 : w ∈ range γ₁₂ ∩ range Γ₂ :=
        ⟨(Path.trans_range α₁.symm α₂).symm.subset (Or.inr h1), h2⟩
      have hpair := (isThetaTriad_def _ _ _ |>.mp htriad₁).2.2.2.2.1 ▸ h12
      rcases hpair with rfl | rfl
      · exact ((mem_jordanInside_iff.mp hzv_in).2
          ((mem_singleton_iff.mp (hα12 ⟨⟨1, α₁.target⟩, h1⟩)) ▸ hp₁_Γ)).elim
      · rfl
    · rintro rfl; exact ⟨⟨1, α₂.target⟩, ⟨1, Γ₂.target⟩⟩
  let A₁ : Path z_v p₃ := α₁.trans Γ₂a
  let A₂ : Path z_v p₃ := α₂.trans Γ₂b.symm
  have hA₁_inj : Function.Injective A₁ := injective_path_trans hα₁_inj hΓ₂a_inj
    ((inter_subset_inter_right _ (hΓ₂_split ▸ subset_union_left)).trans hα₁_Γ₂.subset)
  have hA₂_inj : Function.Injective A₂ := injective_path_trans hα₂_inj
    (hΓ₂b_inj.comp unitInterval.symm_involutive.injective)
    (by rw [Path.symm_range]
        exact (inter_subset_inter_right _ (hΓ₂_split ▸ subset_union_right)).trans
          hα₂_Γ₂.subset)
  have hA₁₂_union : range A₁ ∪ range A₂ = range Γ₂ ∪ range γ₁₂ := by
    rw [Path.trans_range, Path.trans_range, Path.symm_range, Path.trans_range, Path.symm_range,
      ← hΓ₂_split]
    ext z; simp only [mem_union]; tauto
  have hp₁_not_Γ₂b : p₁ ∉ range Γ₂b := by
    rintro ⟨t, ht⟩
    have h0 : (0 : I) = segParam s₃ 1 t := hΓ₂_inj (Γ₂.source.trans ht.symm)
    exact not_le_of_gt hs₃_Ioo.1 (h0 ▸ (segParam_range hs₃_Ioo.2 ▸ mem_range_self t).1)
  have hp₂_not_Γ₂a : p₂ ∉ range Γ₂a := by
    rintro ⟨t, ht⟩
    have h1 : (1 : I) = segParam 0 s₃ t := hΓ₂_inj (Γ₂.target.trans ht.symm)
    exact not_le_of_gt hs₃_Ioo.2 (h1 ▸ (segParam_range hs₃_Ioo.1 ▸ mem_range_self t).2)
  have hA₁₂_inter : range A₁ ∩ range A₂ = {z_v, p₃} := by
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      rw [Path.trans_range] at hz1 hz2; rw [Path.symm_range] at hz2
      rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
      · exact Or.inl (mem_singleton_iff.mp (hα12 ⟨h1, h2⟩))
      · have hp1 : z = p₁ :=
          mem_singleton_iff.mp (hα₁_Γ₂ ▸ ⟨h1, hΓ₂_split ▸ Or.inr h2⟩)
        exact (hp₁_not_Γ₂b (hp1 ▸ h2)).elim
      · have hp2 : z = p₂ :=
          mem_singleton_iff.mp (hα₂_Γ₂ ▸ ⟨h2, hΓ₂_split ▸ Or.inl h1⟩)
        exact (hp₂_not_Γ₂a (hp2 ▸ h1)).elim
      · exact Or.inr (mem_singleton_iff.mp (hΓ₂ab_inter ▸ ⟨h1, h2⟩))
    · rintro (rfl | rfl)
      · exact ⟨⟨0, A₁.source⟩, ⟨0, A₂.source⟩⟩
      · exact ⟨⟨1, A₁.target⟩, ⟨1, A₂.target⟩⟩
  have hα₃_inter_C₂ : range α₃ ∩ (range A₁ ∪ range A₂) = {z_v, p₃} := by
    ext z; constructor
    · rintro ⟨⟨t, rfl⟩, hzC⟩
      by_cases ht0 : t = 0
      · exact Or.inl (ht0 ▸ α₃.source)
      · by_cases ht1 : t = 1
        · exact Or.inr (ht1 ▸ α₃.target)
        · have hzD₂ : α₃ t ∈ D₂ := hα₃_in_D₂
            ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩
          exact ((mem_jordanInside_iff.mp hzD₂).2 (hA₁₂_union ▸ hzC)).elim
    · rintro (rfl | rfl)
      · exact ⟨⟨0, α₃.source⟩, Or.inl ⟨0, A₁.source⟩⟩
      · exact ⟨⟨1, α₃.target⟩, Or.inl ⟨1, A₁.target⟩⟩
  have htriad₂ : IsThetaTriad A₁ α₃ A₂ := by
    rw [isThetaTriad_def]
    refine ⟨hA₁_inj, hα₃_inj, hA₂_inj, ?_, ?_, hA₁₂_inter⟩
    · ext z; constructor
      · rintro ⟨h1, h3⟩; exact hα₃_inter_C₂ ▸ ⟨h3, Or.inl h1⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, A₁.source⟩, ⟨0, α₃.source⟩⟩
        · exact ⟨⟨1, A₁.target⟩, ⟨1, α₃.target⟩⟩
    · ext z; constructor
      · rintro ⟨h3, h2⟩; exact hα₃_inter_C₂ ▸ ⟨h3, Or.inr h2⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, α₃.source⟩, ⟨0, A₂.source⟩⟩
        · exact ⟨⟨1, α₃.target⟩, ⟨1, A₂.target⟩⟩
  have hcross₂ : α₃ '' Ioo (0 : I) 1 ⊆
      filledHull (range A₁ ∪ range A₂) \ (range A₁ ∪ range A₂) := by
    rw [hA₁₂_union, ← jordanInside_def]; exact hα₃_in_D₂
  let D₂₁ : Set ℂ := jordanInside (range A₁ ∪ range α₃)
  let D₂₂ : Set ℂ := jordanInside (range A₂ ∪ range α₃)
  have hJ₂₁ : IsJordanCurve (range A₁ ∪ range α₃) := htriad₂.isJordanCurve_union_left
  have hJ₂₂ : IsJordanCurve (range A₂ ∪ range α₃) :=
    htriad₂.symm₂₃.isJordanCurve_union_mid
  have hsplit₂ := htriad₂.inside_sdiff_range_eq_union_of_crosscut hcross₂
  rw [hA₁₂_union, ← jordanInside_def, ← jordanInside_def, ← jordanInside_def] at hsplit₂
  have hdisj₂ := htriad₂.disjoint_inside_of_crosscut hcross₂
  rw [← jordanInside_def, ← jordanInside_def] at hdisj₂
  have hD₂₁_sub : D₂₁ ⊆ D₂ :=
    (subset_union_left.trans hsplit₂.symm.subset).trans Set.sdiff_subset
  have hD₂₂_sub : D₂₂ ⊆ D₂ :=
    (subset_union_right.trans hsplit₂.symm.subset).trans Set.sdiff_subset
  -- Match `(φ '' jordanInside Γ) ∩ G.carrier` with the three initial edge segments.
  have hcar_in : (φ '' jordanInside Γ) ∩ G.carrier =
      (G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂) ∪
        (G.orientFrom v e₃ '' Ico 0 m₃) := by
    ext x; constructor
    · rintro ⟨⟨z, hz_in, rfl⟩, hxG⟩
      obtain ⟨w, hw_in, rfl⟩ := hΓ_in ▸ hz_in
      have hw_cb : φ (A w) ∈ (fun u ↦ ψ ((δ : ℂ) * u)) '' closedBall (0 : ℂ) 1 :=
        ⟨w, hΓ₀_fill_cb (jordanInside_subset_filledHull Γ₀ hw_in), rfl⟩
      rcases (G.mem_carrier_iff _).mp hxG with hxV | ⟨e, t, ht⟩
      · by_cases hxv : φ (A w) = v
        · exact Or.inl (Or.inl ⟨0, ⟨le_rfl, hm₁.1.1⟩,
            (G.orientFrom_zero he₁_inc).trans hxv.symm⟩)
        · exact (hv_avoid _ (Finset.mem_erase.mpr ⟨hxv, hxV⟩) hw_cb).elim
      · by_cases he_inc : e ∈ G.incEdges v
        · obtain ⟨s, hs⟩ := (G.range_orientFrom v e).symm.subset ⟨t, ht⟩
          have hs_lt : s < m ⟨e, he_inc⟩ := by
            rcases lt_trichotomy s (m ⟨e, he_inc⟩) with hlt | rfl | hgt
            · exact hlt
            · obtain ⟨u, huΓ, hueq⟩ := (hm_cross ⟨e, he_inc⟩).2.1
              have hwu : w = u := A.injective
                (hφ.injective ((hφA w).trans (hs.symm.trans (hueq.symm.trans (hφA u).symm))))
              exact ((mem_jordanInside_iff.mp hw_in).2 (hwu ▸ huΓ)).elim
            · exact ((hm_cross ⟨e, he_inc⟩).2.2.2 s hgt
                ⟨w, jordanInside_subset_filledHull Γ₀ hw_in,
                  (hφA w).symm.trans hs.symm⟩).elim
          rw [hinc] at he_inc
          rcases Finset.mem_insert.mp he_inc with rfl | he23
          · exact Or.inl (Or.inl ⟨s, ⟨s.property.1, hs_lt⟩, hs⟩)
          · rcases Finset.mem_insert.mp he23 with rfl | he3
            · exact Or.inl (Or.inr ⟨s, ⟨s.property.1, hs_lt⟩, hs⟩)
            · rcases Finset.mem_singleton.mp he3 with rfl
              exact Or.inr ⟨s, ⟨s.property.1, hs_lt⟩, hs⟩
        · exact (Set.disjoint_left.mp (he_avoid e he_inc) ⟨t, ht⟩ hw_cb).elim
    · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact ⟨htr_in (hm₁.2.2.1 t ht.2),
          (G.mem_carrier_iff _).mpr
            (Or.inr ⟨e₁, G.range_orientFrom v e₁ ▸ mem_range_self t⟩)⟩
      · exact ⟨htr_in (hm₂.2.2.1 t ht.2),
          (G.mem_carrier_iff _).mpr
            (Or.inr ⟨e₂, G.range_orientFrom v e₂ ▸ mem_range_self t⟩)⟩
      · exact ⟨htr_in (hm₃.2.2.1 t ht.2),
          (G.mem_carrier_iff _).mpr
            (Or.inr ⟨e₃, G.range_orientFrom v e₃ ▸ mem_range_self t⟩)⟩
  have hIco_eq : ∀ {ea : Fin G.numEdges} {ma : I} {pa : ℂ} {αa : Path z_v pa},
      ma ∈ Ioo (0 : I) 1 → (∀ t : I, φ (αa t) = G.orientFrom v ea (segParam 0 ma t)) →
      φ '' (αa '' Ico (0 : I) 1) = G.orientFrom v ea '' Ico 0 ma := by
    intro ea ma pa αa hma hfa; ext y; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨segParam 0 ma t, ⟨(segParam 0 ma t).property.1, ?_⟩, (hfa t).symm⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hma.1
      · exact (segParam_mem_Ioo hma.1 ⟨ht0, ht.2⟩).2
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, ht⟩ := (segParam_range hma.1).symm.subset ⟨hs.1, hs.2.le⟩
      have ht_lt : t < 1 := lt_of_le_of_ne t.property.2 fun h1 ↦
        hs.2.ne (by rw [← ht, h1, segParam_one])
      exact ⟨_, ⟨t, ⟨t.property.1, ht_lt⟩, rfl⟩, (hfa t).trans (congrArg _ ht)⟩
  have hφ_γ₁₂_in : φ '' (jordanInside Γ ∩ range γ₁₂) =
      (G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂) := by
    have hset : jordanInside Γ ∩ range γ₁₂ =
        (α₁ '' Ico (0 : I) 1) ∪ (α₂ '' Ico (0 : I) 1) := by
      ext z; constructor
      · rintro ⟨hz_in, hzγ⟩
        have hz_notΓ : z ∉ Γ := (mem_jordanInside_iff.mp hz_in).2
        rw [Path.trans_range, Path.symm_range] at hzγ
        rcases hzγ with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Or.inl ⟨t, ⟨t.property.1, lt_of_le_of_ne t.property.2 fun h1 ↦
            hz_notΓ (h1 ▸ α₁.target.symm ▸ hp₁_Γ)⟩, rfl⟩
        · exact Or.inr ⟨t, ⟨t.property.1, lt_of_le_of_ne t.property.2 fun h1 ↦
            hz_notΓ (h1 ▸ α₂.target.symm ▸ hp₂_Γ)⟩, rfl⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨hα₁_in ⟨t, ht, rfl⟩,
            (Path.trans_range α₁.symm α₂).symm.subset
              (Or.inl ((Path.symm_range α₁).symm.subset (mem_range_self t)))⟩
        · exact ⟨hα₂_in ⟨t, ht, rfl⟩,
            (Path.trans_range α₁.symm α₂).symm.subset (Or.inr (mem_range_self t))⟩
    rw [hset, image_union, hIco_eq hm₁.1 hφα₁, hIco_eq hm₂.1 hφα₂]
  have hdiff₁₂ : (φ '' jordanInside Γ) \
      ((G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂)) =
      (φ '' D₁) ∪ (φ '' D₂) := by
    rw [← hφ_γ₁₂_in, ← image_sdiff hφ.injective, ← image_union, ← hsplit₁]
    congr 1; ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  have hdiff_all : (φ '' jordanInside Γ) \ G.carrier =
      (φ '' D₁) ∪ (φ '' D₂₁) ∪ (φ '' D₂₂) := by
    have h1 : (φ '' jordanInside Γ) \ G.carrier =
        (φ '' jordanInside Γ) \ ((φ '' jordanInside Γ) ∩ G.carrier) := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    have hφ_α₃_in : φ '' (jordanInside Γ ∩ range α₃) =
        G.orientFrom v e₃ '' Ico 0 m₃ := by
      rw [← hIco_eq hm₃.1 hφα₃]; congr 1; ext z; constructor
      · rintro ⟨hz_in, ⟨t, rfl⟩⟩
        exact ⟨t, ⟨t.property.1, lt_of_le_of_ne t.property.2 fun h1 ↦
          (mem_jordanInside_iff.mp hz_in).2 (h1 ▸ α₃.target.symm ▸ hp₃_Γ)⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨hα₃_in ⟨t, ht, rfl⟩, mem_range_self t⟩
    rw [h1, hcar_in, ← hφ_γ₁₂_in, ← hφ_α₃_in, ← image_union,
      ← image_sdiff hφ.injective, ← image_union, ← image_union]
    congr 1
    have hset :
        jordanInside Γ \ (jordanInside Γ ∩ range γ₁₂ ∪ jordanInside Γ ∩ range α₃) =
        (jordanInside Γ \ range γ₁₂) \ range α₃ := by
      ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
    rw [hset, hsplit₁, Set.union_sdiff_distrib, hsplit₂]
    have hD₁_disj_α₃ : Disjoint D₁ (range α₃) := by
      rw [Set.disjoint_left]; rintro z hzD₁ ⟨t, rfl⟩
      by_cases ht0 : t = 0
      · exact (mem_jordanInside_iff.mp hzD₁).2
          (Or.inr ((Path.trans_range α₁.symm α₂).symm.subset
            (Or.inr ⟨0, α₂.source.trans (ht0 ▸ α₃.source).symm⟩)))
      · by_cases ht1 : t = 1
        · exact (mem_jordanInside_iff.mp (hsplit₁.symm.subset (Or.inl hzD₁)).1).2
            (ht1 ▸ α₃.target.symm ▸ hp₃_Γ)
        · exact Set.disjoint_left.mp hdisj₁ hzD₁ (hα₃_in_D₂
            ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩)
    rw [hD₁_disj_α₃.sdiff_eq_left, union_assoc]
  have hcl_sub : ∀ {s : Set ℂ} {D : Set ℂ},
      s ⊆ frontier D → φ '' s ⊆ closure (φ '' D) := by
    intro s D hs
    exact (image_mono (hs.trans frontier_subset_closure)).trans
      (image_closure_subset_closure_image hφ.continuous)
  refine ⟨Γ, D₁, D₂, D₂₁, D₂₂, m₁, m₂, m₃, hΓ_J, hzv_in,
    hJ₁.isOpen_jordanInside, hJ₂.isOpen_jordanInside,
    hJ₂₁.isOpen_jordanInside, hJ₂₂.isOpen_jordanInside,
    hJ₁.isConnected_jordanInside, hJ₂.isConnected_jordanInside,
    hJ₂₁.isConnected_jordanInside, hJ₂₂.isConnected_jordanInside,
    hdisj₁, hdisj₂, hD₂₁_sub, hD₂₂_sub, hm₁.1, hm₂.1, hm₃.1, hcar_in, hdiff₁₂,
    hα₃_Ioo ▸ image_mono hα₃_in_D₂, hdiff_all, ?_, ?_, ?_⟩
  · -- Edge `e₁`: adjacent to `D₁` and `D₂₁`, disjoint from `φ '' closure D₂₂`.
    rw [← hα₁_Ioo]
    have hα₁_γ : α₁ '' Ioo (0 : I) 1 ⊆ range γ₁₂ :=
      (image_subset_range _ _).trans
        (((Path.symm_range α₁).symm.subset.trans subset_union_left).trans
          (Path.trans_range α₁.symm α₂).symm.subset)
    have hα₁_A₁ : α₁ '' Ioo (0 : I) 1 ⊆ range A₁ :=
      (image_subset_range _ _).trans
        (subset_union_left.trans (Path.trans_range α₁ Γ₂a).symm.subset)
    refine ⟨subset_inter
      (hcl_sub (hJ₁.frontier_jordanInside.symm ▸ hα₁_γ.trans subset_union_right))
      (hcl_sub (hJ₂₁.frontier_jordanInside.symm ▸ hα₁_A₁.trans subset_union_left)), ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨w, hwcl, hweq⟩
    have hw : α₁ t ∈ closure D₂₂ := hφ.injective hweq ▸ hwcl
    rw [hJ₂₂.closure_jordanInside] at hw
    have hnot_D₂₂ : α₁ t ∉ D₂₂ := fun hd ↦
      (mem_jordanInside_iff.mp (hD₂₂_sub hd)).2
        (Or.inr ((Path.trans_range α₁.symm α₂).symm.subset
          (Or.inl ((Path.symm_range α₁).symm.subset (mem_range_self t)))))
    have hon : α₁ t ∈ range A₂ ∪ range α₃ := by
      by_contra hnot; exact hnot_D₂₂ (mem_jordanInside_iff.mpr ⟨hw, hnot⟩)
    rcases hon with hA₂ | h3
    · rw [Path.trans_range, Path.symm_range] at hA₂
      rcases hA₂ with h2 | hΓb
      · exact ht.1.ne' (hα₁_inj
          ((mem_singleton_iff.mp (hα12 ⟨mem_range_self t, h2⟩)).trans α₁.source.symm))
      · exact (mem_jordanInside_iff.mp (hα₁_in ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)).2
          (hΓ_U ▸ Or.inr (hΓ₂_split ▸ Or.inr hΓb))
    · exact ht.1.ne' (hα₁_inj
        ((mem_singleton_iff.mp (hα13 ⟨mem_range_self t, h3⟩)).trans α₁.source.symm))
  · -- Edge `e₂`: adjacent to `D₁` and `D₂₂`, disjoint from `φ '' closure D₂₁`.
    rw [← hα₂_Ioo]
    have hα₂_γ : α₂ '' Ioo (0 : I) 1 ⊆ range γ₁₂ :=
      (image_subset_range _ _).trans
        (subset_union_right.trans (Path.trans_range α₁.symm α₂).symm.subset)
    have hα₂_A₂ : α₂ '' Ioo (0 : I) 1 ⊆ range A₂ :=
      (image_subset_range _ _).trans
        (subset_union_left.trans (Path.trans_range α₂ Γ₂b.symm).symm.subset)
    refine ⟨subset_inter
      (hcl_sub (hJ₁.frontier_jordanInside.symm ▸ hα₂_γ.trans subset_union_right))
      (hcl_sub (hJ₂₂.frontier_jordanInside.symm ▸ hα₂_A₂.trans subset_union_left)), ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨w, hwcl, hweq⟩
    have hw : α₂ t ∈ closure D₂₁ := hφ.injective hweq ▸ hwcl
    rw [hJ₂₁.closure_jordanInside] at hw
    have hnot_D₂₁ : α₂ t ∉ D₂₁ := fun hd ↦
      (mem_jordanInside_iff.mp (hD₂₁_sub hd)).2
        (Or.inr ((Path.trans_range α₁.symm α₂).symm.subset (Or.inr (mem_range_self t))))
    have hon : α₂ t ∈ range A₁ ∪ range α₃ := by
      by_contra hnot; exact hnot_D₂₁ (mem_jordanInside_iff.mpr ⟨hw, hnot⟩)
    rcases hon with hA₁ | h3
    · rw [Path.trans_range] at hA₁
      rcases hA₁ with h1 | hΓa
      · exact ht.1.ne' (hα₂_inj
          ((mem_singleton_iff.mp (hα12 ⟨h1, mem_range_self t⟩)).trans α₂.source.symm))
      · exact (mem_jordanInside_iff.mp (hα₂_in ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)).2
          (hΓ_U ▸ Or.inr (hΓ₂_split ▸ Or.inl hΓa))
    · exact ht.1.ne' (hα₂_inj
        ((mem_singleton_iff.mp (hα23 ⟨mem_range_self t, h3⟩)).trans α₂.source.symm))
  · -- Edge `e₃`: adjacent to `D₂₁` and `D₂₂`, disjoint from `φ '' closure D₁`.
    rw [← hα₃_Ioo]
    refine ⟨subset_inter
      (hcl_sub (hJ₂₁.frontier_jordanInside.symm ▸
        (image_subset_range _ _).trans subset_union_right))
      (hcl_sub (hJ₂₂.frontier_jordanInside.symm ▸
        (image_subset_range _ _).trans subset_union_right)), ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨w, hwcl, hweq⟩
    have hw : α₃ t ∈ closure D₁ := hφ.injective hweq ▸ hwcl
    exact Set.disjoint_left.mp (hdisj₁.symm.closure_right hJ₂.isOpen_jordanInside)
      (hα₃_in_D₂ ⟨t, ht, rfl⟩) hw

private lemma finset_card_two_eq_pair {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 2) : ∃ a b, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  exact ⟨a, b, hab, rfl⟩

private lemma finset_card_three_eq_triple {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 3) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  exact ⟨a, b, c, hab, hac, hbc, rfl⟩

/-- **Degree-2 face boundary at every vertex**: for any face
`F = connectedComponentIn G.carrierᶜ x₀` and any vertex `v ∈ G.verts ∩ frontier F`
(where `2 ≤ (G.incEdges v).card ≤ 3`), exactly `2` edges incident to `v` belong to
`faceEdges G F`. -/
theorem card_faceEdges_inter_incEdges_eq_two
    {S : Type*} [TopologicalSpace S] [T2Space S] [DecidableEq S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover) (hfid : G.FaceInDisks φ)
    (hdeg : ∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3)
    {x₀ : S} (hx₀ : x₀ ∈ G.carrierᶜ) {v : S} (hv : v ∈ G.verts)
    (hv_fr : v ∈ frontier (connectedComponentIn G.carrierᶜ x₀))
    [DecidablePred fun e : Fin G.numEdges ↦
      G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x₀)] :
    (faceEdges G (connectedComponentIn G.carrierᶜ x₀) ∩ G.incEdges v).card = 2 := by
  classical
  let F := connectedComponentIn G.carrierᶜ x₀
  have hF_open : IsOpen F := isOpen_face_of_atlas hφ_open hφ_cov G x₀
  have hv_cl : v ∈ closure F := frontier_subset_closure hv_fr
  obtain ⟨i, z_v, -, hφz⟩ := mem_iUnion.mp (hφ_cov.symm ▸ mem_univ v)
  have hmem_fe : ∀ e : Fin G.numEdges,
      e ∈ faceEdges G F ↔ ∃ t ∈ Ioo (0 : I) 1, G.edge e t ∈ closure F := by
    intro e
    obtain ⟨y₁, y₂, hy₁, hy₂, -, hiff, hfr⟩ :=
      exists_unique_two_faces_of_edge hφ_open hφ_cov G hcc hfid e
    rw [mem_faceEdges_iff]
    constructor
    · intro hmid; exact ⟨unitMidpoint, unitMidpoint_mem_Ioo_vs, frontier_subset_closure hmid⟩
    · rintro ⟨t, ht, hcl⟩
      rcases (hiff t ht x₀ hx₀).mp hcl with h1 | h2
      · change G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x₀)
        rw [h1]; exact (hfr (mem_range_self unitMidpoint)).1
      · change G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x₀)
        rw [h2]; exact (hfr (mem_range_self unitMidpoint)).2
  have hdeg_v := hdeg v hv
  have hdeg_cases : (G.incEdges v).card = 2 ∨ (G.incEdges v).card = 3 := by omega
  rcases hdeg_cases with h2 | h3
  · obtain ⟨e₁, e₂, h12, hinc⟩ := finset_card_two_eq_pair h2
    obtain ⟨Γ, D₁, D₂, m₁, m₂, hΓ_J, hzv_in, -, -, hD₁_conn, hD₂_conn, -,
      hm₁, hm₂, -, hdiff, hcl₁, hcl₂⟩ :=
      exists_vertex_two_sectors G hv (hφ_open i) hφz h12 hinc
    obtain ⟨p, hpW, hpF⟩ := mem_closure_iff.mp hv_cl _
      ((hφ_open i).isOpenMap _ hΓ_J.isOpen_jordanInside) ⟨z_v, hzv_in, hφz⟩
    have hp_diff : p ∈ (φ i '' jordanInside Γ) \ G.carrier :=
      ⟨hpW, connectedComponentIn_subset G.carrierᶜ x₀ hpF⟩
    rw [hdiff] at hp_diff
    have hD_in_F : ∀ D : Set ℂ, IsConnected D →
        φ i '' D ⊆ (φ i '' jordanInside Γ) \ G.carrier →
        p ∈ φ i '' D → φ i '' D ⊆ F := fun D hDc hDs hpD ↦ by
      rw [show F = connectedComponentIn G.carrierᶜ p from connectedComponentIn_eq hpF]
      exact (hDc.image _ (hφ_open i).continuous.continuousOn).isPreconnected
        |>.subset_connectedComponentIn hpD (fun q hq ↦ (hDs hq).2)
    have hsub_both : ∀ e ∈ ({e₁, e₂} : Finset (Fin G.numEdges)), e ∈ faceEdges G F := by
      intro e he
      have hmid_e : ∃ t ∈ Ioo (0 : I) 1,
          G.edge e t ∈ closure (φ i '' D₁) ∩ closure (φ i '' D₂) := by
        rcases Finset.mem_insert.mp he with rfl | he2
        · let s : I := segParam 0 m₁ unitMidpoint
          have hs : s ∈ Ioo (0 : I) m₁ := segParam_mem_Ioo hm₁.1 unitMidpoint_mem_Ioo_vs
          obtain ⟨t, ht, hteq⟩ := G.orientFrom_mem_Ioo_iff v e ⟨hs.1, hs.2.trans hm₁.2⟩
          exact ⟨t, ht, hteq ▸ hcl₁ ⟨s, hs, rfl⟩⟩
        · rcases Finset.mem_singleton.mp he2 with rfl
          let s : I := segParam 0 m₂ unitMidpoint
          have hs : s ∈ Ioo (0 : I) m₂ := segParam_mem_Ioo hm₂.1 unitMidpoint_mem_Ioo_vs
          obtain ⟨t, ht, hteq⟩ := G.orientFrom_mem_Ioo_iff v e ⟨hs.1, hs.2.trans hm₂.2⟩
          exact ⟨t, ht, hteq ▸ hcl₂ ⟨s, hs, rfl⟩⟩
      obtain ⟨t, ht, hcl_pair⟩ := hmid_e
      rw [hmem_fe]
      rcases hp_diff with hp1 | hp2
      · exact ⟨t, ht, closure_mono
          (hD_in_F D₁ hD₁_conn (hdiff.symm ▸ subset_union_left) hp1) hcl_pair.1⟩
      · exact ⟨t, ht, closure_mono
          (hD_in_F D₂ hD₂_conn (hdiff.symm ▸ subset_union_right) hp2) hcl_pair.2⟩
    have heq : faceEdges G F ∩ G.incEdges v = G.incEdges v :=
      Finset.inter_eq_right.mpr (fun e he ↦ hsub_both e (hinc ▸ he))
    rw [heq, h2]
  · obtain ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩ := finset_card_three_eq_triple h3
    obtain ⟨Γ, D₁, -, D₂₁, D₂₂, m₁, m₂, m₃, hΓ_J, hzv_in, -, -, -, -,
      hD₁_conn, -, hD₂₁_conn, hD₂₂_conn, -, -, -, -, hm₁, hm₂, hm₃, hcar_in, -, -,
      hdiff, ⟨hcl₁, hdisj₁⟩, ⟨hcl₂, hdisj₂⟩, ⟨hcl₃, hdisj₃⟩⟩ :=
      exists_vertex_three_sectors G hv (hφ_open i) hφz h12 h13 h23 hinc
    -- Each of the 3 sectors lies in a unique face `F₁₂, F₁₃, F₂₃`.
    have hD_compl : ∀ D : Set ℂ,
        φ i '' D ⊆ (φ i '' D₁) ∪ (φ i '' D₂₁) ∪ (φ i '' D₂₂) →
        IsConnected D →
        ∃ y ∈ G.carrierᶜ, φ i '' D ⊆ connectedComponentIn G.carrierᶜ y := by
      intro D hsub hDc
      obtain ⟨z, hz⟩ := hDc.nonempty
      have hyC : φ i z ∈ G.carrierᶜ :=
        (hdiff.symm ▸ hsub ⟨z, hz, rfl⟩ : φ i z ∈ _ \ G.carrier).2
      exact ⟨φ i z, hyC, (hDc.image _ (hφ_open i).continuous.continuousOn).isPreconnected
        |>.subset_connectedComponentIn ⟨z, hz, rfl⟩ (fun q hq ↦ (hdiff.symm ▸ hsub hq).2)⟩
    obtain ⟨y₁₂, hy₁₂, hsub₁₂⟩ :=
      hD_compl D₁ (subset_union_left.trans subset_union_left) hD₁_conn
    obtain ⟨y₁₃, hy₁₃, hsub₁₃⟩ :=
      hD_compl D₂₁ (subset_union_right.trans subset_union_left) hD₂₁_conn
    obtain ⟨y₂₃, hy₂₃, hsub₂₃⟩ := hD_compl D₂₂ subset_union_right hD₂₂_conn
    let F₁₂ := connectedComponentIn G.carrierᶜ y₁₂
    let F₁₃ := connectedComponentIn G.carrierᶜ y₁₃
    let F₂₃ := connectedComponentIn G.carrierᶜ y₂₃
    -- For each edge `e`, the two adjacent sectors determine its exact 2 distinct faces.
    have hedge_pair : ∀ (e : Fin G.numEdges) (me : I) (Da Db Dc : Set ℂ) (ya yb : S),
        me ∈ Ioo (0 : I) 1 → ya ∈ G.carrierᶜ → yb ∈ G.carrierᶜ →
        φ i '' Da ⊆ connectedComponentIn G.carrierᶜ ya →
        φ i '' Db ⊆ connectedComponentIn G.carrierᶜ yb →
        (φ i '' jordanInside Γ) \ G.carrier ⊆ (φ i '' Da) ∪ (φ i '' Db) ∪ (φ i '' Dc) →
        G.orientFrom v e '' Ioo 0 me ⊆ φ i '' jordanInside Γ →
        G.orientFrom v e '' Ioo 0 me ⊆ closure (φ i '' Da) ∩ closure (φ i '' Db) →
        Disjoint (G.orientFrom v e '' Ioo 0 me) (φ i '' closure Dc) →
        connectedComponentIn G.carrierᶜ ya ≠ connectedComponentIn G.carrierᶜ yb ∧
        ∀ x ∈ G.carrierᶜ,
          G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x) ↔
            connectedComponentIn G.carrierᶜ x = connectedComponentIn G.carrierᶜ ya ∨
            connectedComponentIn G.carrierᶜ x = connectedComponentIn G.carrierᶜ yb := by
      intro e me Da Db Dc ya yb hme hya hyb hDa hDb hcov hsub_in hcl hdisj
      let s : I := segParam 0 me unitMidpoint
      have hs : s ∈ Ioo (0 : I) me := segParam_mem_Ioo hme.1 unitMidpoint_mem_Ioo_vs
      obtain ⟨t, ht, hteq⟩ := G.orientFrom_mem_Ioo_iff v e ⟨hs.1, hs.2.trans hme.2⟩
      obtain ⟨z_s, hzs_in, hzs_eq⟩ := hsub_in ⟨s, hs, rfl⟩
      have hzs_notcl : z_s ∉ closure Dc := fun hclDc ↦
        Set.disjoint_left.mp hdisj ⟨s, hs, rfl⟩ ⟨z_s, hclDc, hzs_eq⟩
      let U : Set S := φ i '' (jordanInside Γ \ closure Dc)
      have hU_open : IsOpen U :=
        (hφ_open i).isOpenMap _ (hΓ_J.isOpen_jordanInside.sdiff isClosed_closure)
      have hqt_U : G.edge e t ∈ U := hteq ▸ ⟨z_s, ⟨hzs_in, hzs_notcl⟩, hzs_eq⟩
      have hU_diff : U \ G.carrier ⊆ (φ i '' Da) ∪ (φ i '' Db) := by
        rintro q ⟨⟨w, ⟨hw_in, hw_ncl⟩, rfl⟩, hqC⟩
        have h3 := hcov ⟨⟨w, hw_in, rfl⟩, hqC⟩
        rcases h3 with h12' | ⟨w', hw', hweq⟩
        · exact h12'
        · exact (hw_ncl (subset_closure ((hφ_open i).injective hweq ▸ hw'))).elim
      obtain ⟨z₁, z₂, hz₁, hz₂, hz_ne, hiff, hfr⟩ :=
        exists_unique_two_faces_of_edge hφ_open hφ_cov G hcc hfid e
      have hcl_imp : ∀ x ∈ G.carrierᶜ,
          G.edge e t ∈ closure (connectedComponentIn G.carrierᶜ x) →
          connectedComponentIn G.carrierᶜ x = connectedComponentIn G.carrierᶜ ya ∨
          connectedComponentIn G.carrierᶜ x = connectedComponentIn G.carrierᶜ yb := by
        intro x hxC hx_cl
        obtain ⟨p, hpU, hpF⟩ := mem_closure_iff.mp hx_cl U hU_open hqt_U
        have hp_ab : p ∈ (φ i '' Da) ∪ (φ i '' Db) :=
          hU_diff ⟨hpU, connectedComponentIn_subset G.carrierᶜ x hpF⟩
        rcases hp_ab with hpa | hpb
        · left
          exact (connectedComponentIn_eq hpF).trans (connectedComponentIn_eq (hDa hpa)).symm
        · right
          exact (connectedComponentIn_eq hpF).trans (connectedComponentIn_eq (hDb hpb)).symm
      have hya_cl : G.edge e t ∈ closure (connectedComponentIn G.carrierᶜ ya) :=
        hteq ▸ closure_mono hDa (hcl ⟨s, hs, rfl⟩).1
      have hyb_cl : G.edge e t ∈ closure (connectedComponentIn G.carrierᶜ yb) :=
        hteq ▸ closure_mono hDb (hcl ⟨s, hs, rfl⟩).2
      have hz₁_cl : G.edge e t ∈ closure (connectedComponentIn G.carrierᶜ z₁) :=
        (hiff t ht z₁ hz₁).mpr (Or.inl rfl)
      have hz₂_cl : G.edge e t ∈ closure (connectedComponentIn G.carrierᶜ z₂) :=
        (hiff t ht z₂ hz₂).mpr (Or.inr rfl)
      have hz₁_in := hcl_imp z₁ hz₁ hz₁_cl
      have hz₂_in := hcl_imp z₂ hz₂ hz₂_cl
      have hyab_ne :
          connectedComponentIn G.carrierᶜ ya ≠ connectedComponentIn G.carrierᶜ yb := by
        intro heq
        rcases hz₁_in with h1 | h1 <;> rcases hz₂_in with h2 | h2 <;>
          exact hz_ne (h1.trans (by rw [heq] at *; exact h2.symm))
      refine ⟨hyab_ne, fun x hxC ↦ ?_⟩
      constructor
      · intro hmid
        have h12' := (hiff unitMidpoint unitMidpoint_mem_Ioo_vs x hxC).mp
          (frontier_subset_closure hmid)
        rcases h12' with hx1 | hx2
        · exact hx1.symm ▸ hz₁_in
        · exact hx2.symm ▸ hz₂_in
      · rintro (hxa | hxb)
        · have h12' := (hiff t ht ya hya).mp hya_cl
          rw [hxa]
          rcases h12' with h1 | h2
          · rw [h1]; exact (hfr (mem_range_self unitMidpoint)).1
          · rw [h2]; exact (hfr (mem_range_self unitMidpoint)).2
        · have h12' := (hiff t ht yb hyb).mp hyb_cl
          rw [hxb]
          rcases h12' with h1 | h2
          · rw [h1]; exact (hfr (mem_range_self unitMidpoint)).1
          · rw [h2]; exact (hfr (mem_range_self unitMidpoint)).2
    have hsub_e1 : G.orientFrom v e₁ '' Ioo 0 m₁ ⊆ φ i '' jordanInside Γ := by
      rintro _ ⟨s, hs, rfl⟩
      exact (hcar_in.symm.subset (Or.inl (Or.inl ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩))).1
    have hsub_e2 : G.orientFrom v e₂ '' Ioo 0 m₂ ⊆ φ i '' jordanInside Γ := by
      rintro _ ⟨s, hs, rfl⟩
      exact (hcar_in.symm.subset (Or.inl (Or.inr ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩))).1
    have hsub_e3 : G.orientFrom v e₃ '' Ioo 0 m₃ ⊆ φ i '' jordanInside Γ := by
      rintro _ ⟨s, hs, rfl⟩
      exact (hcar_in.symm.subset (Or.inr ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩)).1
    have ⟨hne_12_13, he1_iff⟩ :=
      hedge_pair e₁ m₁ D₁ D₂₁ D₂₂ y₁₂ y₁₃ hm₁ hy₁₂ hy₁₃
        hsub₁₂ hsub₁₃ hdiff.subset hsub_e1 hcl₁ hdisj₁
    have ⟨hne_12_23, he2_iff⟩ :=
      hedge_pair e₂ m₂ D₁ D₂₂ D₂₁ y₁₂ y₂₃ hm₂ hy₁₂ hy₂₃
        hsub₁₂ hsub₂₃
        (by rw [hdiff]; rintro q ((h1 | h2) | h3); exacts [Or.inl (Or.inl h1), Or.inr h2,
          Or.inl (Or.inr h3)])
        hsub_e2 hcl₂ hdisj₂
    have ⟨hne_13_23, he3_iff⟩ :=
      hedge_pair e₃ m₃ D₂₁ D₂₂ D₁ y₁₃ y₂₃ hm₃ hy₁₃ hy₂₃
        hsub₁₃ hsub₂₃
        (by rw [hdiff]; rintro q ((h1 | h2) | h3); exacts [Or.inr h1, Or.inl (Or.inl h2),
          Or.inl (Or.inr h3)])
        hsub_e3 hcl₃ hdisj₃
    obtain ⟨p, hpW, hpF⟩ := mem_closure_iff.mp hv_cl _
      ((hφ_open i).isOpenMap _ hΓ_J.isOpen_jordanInside) ⟨z_v, hzv_in, hφz⟩
    have hp_diff : p ∈ (φ i '' jordanInside Γ) \ G.carrier :=
      ⟨hpW, connectedComponentIn_subset G.carrierᶜ x₀ hpF⟩
    rw [hdiff] at hp_diff
    have hF_cases : F = F₁₂ ∨ F = F₁₃ ∨ F = F₂₃ := by
      rcases hp_diff with (hp1 | hp2) | hp3
      · exact Or.inl ((connectedComponentIn_eq hpF).trans
          (connectedComponentIn_eq (hsub₁₂ hp1)).symm)
      · exact Or.inr (Or.inl ((connectedComponentIn_eq hpF).trans
          (connectedComponentIn_eq (hsub₁₃ hp2)).symm))
      · exact Or.inr (Or.inr ((connectedComponentIn_eq hpF).trans
          (connectedComponentIn_eq (hsub₂₃ hp3)).symm))
    rcases hF_cases with hF_eq | hF_eq | hF_eq
    · have hset : faceEdges G F ∩ G.incEdges v = {e₁, e₂} := by
        ext e; rw [Finset.mem_inter, mem_faceEdges_iff, hinc]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨heF, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso
            rcases (he3_iff x₀ hx₀).mp heF with h1 | h2
            · exact hne_12_13 (hF_eq.symm.trans h1)
            · exact hne_12_23 (hF_eq.symm.trans h2)
        · rintro (rfl | rfl)
          · exact ⟨(he1_iff x₀ hx₀).mpr (Or.inl hF_eq), Or.inl rfl⟩
          · exact ⟨(he2_iff x₀ hx₀).mpr (Or.inl hF_eq), Or.inr (Or.inl rfl)⟩
      rw [hset, Finset.card_pair h12]
    · have hset : faceEdges G F ∩ G.incEdges v = {e₁, e₃} := by
        ext e; rw [Finset.mem_inter, mem_faceEdges_iff, hinc]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨heF, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exfalso
            rcases (he2_iff x₀ hx₀).mp heF with h1 | h2
            · exact hne_12_13 (h1.symm.trans hF_eq)
            · exact hne_13_23 (hF_eq.symm.trans h2)
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨(he1_iff x₀ hx₀).mpr (Or.inr hF_eq), Or.inl rfl⟩
          · exact ⟨(he3_iff x₀ hx₀).mpr (Or.inl hF_eq), Or.inr (Or.inr rfl)⟩
      rw [hset, Finset.card_pair h13]
    · have hset : faceEdges G F ∩ G.incEdges v = {e₂, e₃} := by
        ext e; rw [Finset.mem_inter, mem_faceEdges_iff, hinc]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨heF, rfl | rfl | rfl⟩
          · exfalso
            rcases (he1_iff x₀ hx₀).mp heF with h1 | h2
            · exact hne_12_23 (h1.symm.trans hF_eq)
            · exact hne_13_23 (h2.symm.trans hF_eq)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨(he2_iff x₀ hx₀).mpr (Or.inr hF_eq), Or.inr (Or.inl rfl)⟩
          · exact ⟨(he3_iff x₀ hx₀).mpr (Or.inr hF_eq), Or.inr (Or.inr rfl)⟩
      rw [hset, Finset.card_pair h23]

/-- **Local one-sidedness of `G.carrier` at a vertex of a face-boundary cycle**:
let `F = connectedComponentIn G.carrierᶜ x₀` be a face whose preimage in chart `φ i` lies in
a complementary domain `Ω` of a Jordan curve `Γ_C ⊆ ℂ` (`Ω = jordanInside Γ_C` or
`Ω = jordanOutside Γ_C`) with `φ i '' Γ_C ⊆ G.carrier`. If `v = φ i z_v ∈ G.verts ∩ frontier F`
has every incident edge in `faceEdges G F` contained in `φ i '' Γ_C` and every incident edge
outside `faceEdges G F` disjoint on `Ioo 0 1` from `φ i '' Γ_C`, then there is an open
neighborhood `N` of `z_v` in `ℂ` such that `N ∩ Ω` is disjoint from `φ i ⁻¹' G.carrier`. -/
theorem exists_vertex_face_side_nhd
    {S : Type*} [TopologicalSpace S] [T2Space S] [DecidableEq S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ j, IsOpenEmbedding (φ j)) (hφ_cov : ⋃ j, φ j '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover) (hfid : G.FaceInDisks φ)
    (hdeg : ∀ w ∈ G.verts, 2 ≤ (G.incEdges w).card ∧ (G.incEdges w).card ≤ 3)
    {x₀ : S} (hx₀ : x₀ ∈ G.carrierᶜ) {i : Fin N}
    {Γ_C Ω : Set ℂ} (hΓ_C : IsJordanCurve Γ_C)
    (hΩ : Ω = jordanInside Γ_C ∨ Ω = jordanOutside Γ_C)
    (hUF_sub : φ i ⁻¹' connectedComponentIn G.carrierᶜ x₀ ⊆ Ω)
    {v : S} (hv : v ∈ G.verts) {z_v : ℂ} (hφz : φ i z_v = v)
    (hv_fr : v ∈ frontier (connectedComponentIn G.carrierᶜ x₀))
    (hΓ_car : φ i '' Γ_C ⊆ G.carrier)
    (hΓ_edges : ∀ e ∈ G.incEdges v,
      G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x₀) →
      range (G.edge e) ⊆ φ i '' Γ_C)
    (hΓ_sub : ∀ e ∈ G.incEdges v,
      G.edge e unitMidpoint ∉ frontier (connectedComponentIn G.carrierᶜ x₀) →
      Disjoint (G.edge e '' Ioo (0 : I) 1) (φ i '' Γ_C)) :
    ∃ U : Set ℂ, IsOpen U ∧ z_v ∈ U ∧ Disjoint (U ∩ Ω) (φ i ⁻¹' G.carrier) := by
  classical
  let F := connectedComponentIn G.carrierᶜ x₀
  have hdisj_out : Disjoint (jordanOutside Γ_C) Γ_C :=
    Set.disjoint_left.mpr fun _ hz hΓ ↦ (mem_jordanOutside_iff.mp hz) (subset_filledHull hΓ)
  have hΩ_disj : Disjoint Ω Γ_C := by
    rcases hΩ with rfl | rfl
    · exact disjoint_jordanInside_self Γ_C
    · exact hdisj_out
  have hcard2 : (faceEdges G F ∩ G.incEdges v).card = 2 :=
    card_faceEdges_inter_incEdges_eq_two hφ_open hφ_cov G hcc hfid hdeg hx₀ hv hv_fr
  have hdeg_v := hdeg v hv
  have hdeg_cases : (G.incEdges v).card = 2 ∨ (G.incEdges v).card = 3 := by omega
  rcases hdeg_cases with h2 | h3
  · obtain ⟨e₁, e₂, h12, hinc⟩ := finset_card_two_eq_pair h2
    have hsub_all : G.incEdges v ⊆ faceEdges G F := by
      have heq : faceEdges G F ∩ G.incEdges v = G.incEdges v :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro e he; exact (Finset.mem_inter.mp (heq ▸ he)).1
    have he₁_inc : e₁ ∈ G.incEdges v := hinc ▸ Finset.mem_insert_self _ _
    have he₂_inc : e₂ ∈ G.incEdges v :=
      hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have he₁_Γ : range (G.edge e₁) ⊆ φ i '' Γ_C :=
      hΓ_edges e₁ he₁_inc ((mem_faceEdges_iff G F e₁).mp (hsub_all he₁_inc))
    have he₂_Γ : range (G.edge e₂) ⊆ φ i '' Γ_C :=
      hΓ_edges e₂ he₂_inc ((mem_faceEdges_iff G F e₂).mp (hsub_all he₂_inc))
    obtain ⟨Γ, -, -, m₁, m₂, hΓ_J, hzv_in, -, -, -, -, -, -, -, hcar_in, -, -, -⟩ :=
      exists_vertex_two_sectors G hv (hφ_open i) hφz h12 hinc
    refine ⟨jordanInside Γ, hΓ_J.isOpen_jordanInside, hzv_in, ?_⟩
    rw [Set.disjoint_left]; rintro z ⟨hz_in, hz_Ω⟩ hzG
    have hmem : φ i z ∈ (φ i '' jordanInside Γ) ∩ G.carrier := ⟨⟨z, hz_in, rfl⟩, hzG⟩
    rw [hcar_in] at hmem
    have hz_Γ : φ i z ∈ φ i '' Γ_C := by
      rcases hmem with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
      · exact he₁_Γ (G.range_orientFrom v e₁ ▸ ⟨t, ht⟩)
      · exact he₂_Γ (G.range_orientFrom v e₂ ▸ ⟨t, ht⟩)
    obtain ⟨w, hwΓ, hweq⟩ := hz_Γ
    exact Set.disjoint_left.mp hΩ_disj hz_Ω ((hφ_open i).injective hweq ▸ hwΓ)
  · obtain ⟨e₁, e₂, h12, hfe_pair⟩ := finset_card_two_eq_pair hcard2
    have hrem_card : (G.incEdges v \ (faceEdges G F ∩ G.incEdges v)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, h3, hcard2]
    obtain ⟨e₃, he₃_eq⟩ := Finset.card_eq_one.mp hrem_card
    have he₁_fe : e₁ ∈ faceEdges G F ∩ G.incEdges v := hfe_pair ▸ Finset.mem_insert_self _ _
    have he₂_fe : e₂ ∈ faceEdges G F ∩ G.incEdges v :=
      hfe_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have he₃_sd : e₃ ∈ G.incEdges v \ (faceEdges G F ∩ G.incEdges v) :=
      he₃_eq ▸ Finset.mem_singleton_self _
    have he₁_inc : e₁ ∈ G.incEdges v := (Finset.mem_inter.mp he₁_fe).2
    have he₂_inc : e₂ ∈ G.incEdges v := (Finset.mem_inter.mp he₂_fe).2
    have he₃_inc : e₃ ∈ G.incEdges v := (Finset.mem_sdiff.mp he₃_sd).1
    have he₃_notF : G.edge e₃ unitMidpoint ∉ frontier F := fun hfr3 ↦
      (Finset.mem_sdiff.mp he₃_sd).2
        (Finset.mem_inter.mpr ⟨(mem_faceEdges_iff G F e₃).mpr hfr3, he₃_inc⟩)
    have h13 : e₁ ≠ e₃ := fun h ↦ he₃_notF
      (h ▸ (mem_faceEdges_iff G F e₁).mp (Finset.mem_inter.mp he₁_fe).1)
    have h23 : e₂ ≠ e₃ := fun h ↦ he₃_notF
      (h ▸ (mem_faceEdges_iff G F e₂).mp (Finset.mem_inter.mp he₂_fe).1)
    have hinc : G.incEdges v = {e₁, e₂, e₃} := by
      ext e
      have h1 : e ∈ G.incEdges v ↔ e ∈ faceEdges G F ∩ G.incEdges v ∨
          e ∈ G.incEdges v \ (faceEdges G F ∩ G.incEdges v) := by
        simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [h1, he₃_eq, hfe_pair]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have he₁_Γ : range (G.edge e₁) ⊆ φ i '' Γ_C :=
      hΓ_edges e₁ he₁_inc ((mem_faceEdges_iff G F e₁).mp (Finset.mem_inter.mp he₁_fe).1)
    have he₂_Γ : range (G.edge e₂) ⊆ φ i '' Γ_C :=
      hΓ_edges e₂ he₂_inc ((mem_faceEdges_iff G F e₂).mp (Finset.mem_inter.mp he₂_fe).1)
    have he₃_disj : Disjoint (G.edge e₃ '' Ioo (0 : I) 1) (φ i '' Γ_C) :=
      hΓ_sub e₃ he₃_inc he₃_notF
    obtain ⟨Γ, D₁, D₂, D₂₁, D₂₂, m₁, m₂, m₃, hΓ_J, hzv_in, -, -, -, -,
      hD₁_conn, hD₂_conn, hD₂₁_conn, hD₂₂_conn, -, -, -, -, hm₁, hm₂, hm₃, hcar_in,
      hdiff₁₂, -, hdiff_all, -, -, ⟨hcl₃, -⟩⟩ :=
      exists_vertex_three_sectors G hv (hφ_open i) hφz h12 h13 h23 hinc
    -- Show `φ i '' D₁ ⊆ F` (hence `D₁ ⊆ Ω`).
    have hD_compl : ∀ D : Set ℂ,
        φ i '' D ⊆ (φ i '' D₁) ∪ (φ i '' D₂₁) ∪ (φ i '' D₂₂) → IsConnected D →
        ∃ y ∈ G.carrierᶜ, φ i '' D ⊆ connectedComponentIn G.carrierᶜ y := by
      intro D hsub hDc
      obtain ⟨z, hz⟩ := hDc.nonempty
      have hyC : φ i z ∈ G.carrierᶜ :=
        (hdiff_all.symm ▸ hsub ⟨z, hz, rfl⟩ : φ i z ∈ _ \ G.carrier).2
      exact ⟨φ i z, hyC, (hDc.image _ (hφ_open i).continuous.continuousOn).isPreconnected
        |>.subset_connectedComponentIn ⟨z, hz, rfl⟩ (fun q hq ↦ (hdiff_all.symm ▸ hsub hq).2)⟩
    obtain ⟨y₁₂, -, hsub₁₂⟩ :=
      hD_compl D₁ (subset_union_left.trans subset_union_left) hD₁_conn
    obtain ⟨y₁₃, -, hsub₁₃⟩ :=
      hD_compl D₂₁ (subset_union_right.trans subset_union_left) hD₂₁_conn
    obtain ⟨y₂₃, -, hsub₂₃⟩ := hD_compl D₂₂ subset_union_right hD₂₂_conn
    obtain ⟨p, hpW, hpF⟩ := mem_closure_iff.mp (frontier_subset_closure hv_fr) _
      ((hφ_open i).isOpenMap _ hΓ_J.isOpen_jordanInside) ⟨z_v, hzv_in, hφz⟩
    have hp_diff : p ∈ (φ i '' jordanInside Γ) \ G.carrier :=
      ⟨hpW, connectedComponentIn_subset G.carrierᶜ x₀ hpF⟩
    rw [hdiff_all] at hp_diff
    have he3_cl_absurd : ∀ D : Set ℂ, φ i '' D ⊆ F →
        G.orientFrom v e₃ '' Ioo 0 m₃ ⊆ closure (φ i '' D) → False := by
      intro D hDF hclD
      let s₃ : I := segParam 0 m₃ unitMidpoint
      have hs₃ : s₃ ∈ Ioo (0 : I) m₃ := segParam_mem_Ioo hm₃.1 unitMidpoint_mem_Ioo_vs
      obtain ⟨t₃, ht₃, hteq₃⟩ := G.orientFrom_mem_Ioo_iff v e₃ ⟨hs₃.1, hs₃.2.trans hm₃.2⟩
      have ht₃_cl : G.edge e₃ t₃ ∈ closure F :=
        hteq₃ ▸ closure_mono hDF (hclD ⟨s₃, hs₃, rfl⟩)
      obtain ⟨z₁, z₂, -, -, -, hiff, hfr⟩ :=
        exists_unique_two_faces_of_edge hφ_open hφ_cov G hcc hfid e₃
      rcases (hiff t₃ ht₃ x₀ hx₀).mp ht₃_cl with h1 | h2
      · exact he₃_notF (by
          have hF1 : F = connectedComponentIn G.carrierᶜ z₁ := h1
          rw [hF1]; exact (hfr (mem_range_self _)).1)
      · exact he₃_notF (by
          have hF2 : F = connectedComponentIn G.carrierᶜ z₂ := h2
          rw [hF2]; exact (hfr (mem_range_self _)).2)
    have hD₁_F : φ i '' D₁ ⊆ F := by
      rcases hp_diff with (hp1 | hp2) | hp3
      · have hEq : F = connectedComponentIn G.carrierᶜ y₁₂ :=
          (connectedComponentIn_eq hpF).trans (connectedComponentIn_eq (hsub₁₂ hp1)).symm
        exact hEq.symm ▸ hsub₁₂
      · exfalso
        have hEq : F = connectedComponentIn G.carrierᶜ y₁₃ :=
          (connectedComponentIn_eq hpF).trans (connectedComponentIn_eq (hsub₁₃ hp2)).symm
        exact he3_cl_absurd D₂₁ (hEq.symm ▸ hsub₁₃) (hcl₃.trans Set.inter_subset_left)
      · exfalso
        have hEq : F = connectedComponentIn G.carrierᶜ y₂₃ :=
          (connectedComponentIn_eq hpF).trans (connectedComponentIn_eq (hsub₂₃ hp3)).symm
        exact he3_cl_absurd D₂₂ (hEq.symm ▸ hsub₂₃) (hcl₃.trans Set.inter_subset_right)
    have hD₁_Ω : D₁ ⊆ Ω := fun z hz ↦ hUF_sub (hD₁_F ⟨z, hz, rfl⟩)
    -- Package the opposite complementary domain `Ω_other` uniformly across both cases of `hΩ`.
    have hΩ_other_ex : ∃ Ω_other : Set ℂ, Disjoint Ω Ω_other ∧ Disjoint Ω_other Γ_C ∧
        Γ_C ⊆ closure Ω_other ∧
        (∀ D : Set ℂ, IsConnected D → Disjoint D Γ_C → (D ∩ Ω_other).Nonempty →
          D ⊆ Ω_other) := by
      rcases hΩ with rfl | rfl
      · refine ⟨jordanOutside Γ_C, disjoint_jordanInside_jordanOutside Γ_C, hdisj_out,
          hΓ_C.frontier_jordanOutside.symm.subset.trans frontier_subset_closure,
          fun D hDc hDd ⟨q, hqD, hqO⟩ ↦ ?_⟩
        rcases hΓ_C.subset_jordanInside_or_jordanOutside hDc.isPreconnected hDd with hI | hO
        · exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside Γ_C)
            (hI hqD) hqO).elim
        · exact hO
      · refine ⟨jordanInside Γ_C, (disjoint_jordanInside_jordanOutside Γ_C).symm,
          disjoint_jordanInside_self Γ_C,
          hΓ_C.frontier_jordanInside.symm.subset.trans frontier_subset_closure,
          fun D hDc hDd ⟨q, hqD, hqO⟩ ↦ ?_⟩
        rcases hΓ_C.subset_jordanInside_or_jordanOutside hDc.isPreconnected hDd with hI | hO
        · exact hI
        · exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside Γ_C)
            hqO (hO hqD)).elim
    obtain ⟨Ω_other, hΩ_disj_other, hother_disj_Γ, hΓ_cl_other, hconn_other⟩ := hΩ_other_ex
    have hD₂_disj_Γ : Disjoint D₂ Γ_C := by
      rw [Set.disjoint_left]; intro w hwD₂ hwΓ
      have hdiff_w : φ i w ∈ (φ i '' jordanInside Γ) \
          ((G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂)) :=
        hdiff₁₂.symm ▸ Or.inr ⟨w, hwD₂, rfl⟩
      have hcar_w : φ i w ∈ (φ i '' jordanInside Γ) ∩ G.carrier :=
        ⟨hdiff_w.1, hΓ_car ⟨w, hwΓ, rfl⟩⟩
      rw [hcar_in] at hcar_w
      rcases hcar_w with h12' | ⟨s, hs, hseq⟩
      · exact hdiff_w.2 h12'
      · have hs_pos : (0 : I) < s := lt_of_le_of_ne hs.1 (Ne.symm fun hs0 ↦
          hdiff_w.2 (Or.inl ⟨0, ⟨le_rfl, hm₁.1⟩,
            (G.orientFrom_zero he₁_inc).trans
              ((G.orientFrom_zero he₃_inc).symm.trans (hs0 ▸ hseq))⟩))
        obtain ⟨t, ht, hteq⟩ := G.orientFrom_mem_Ioo_iff v e₃ ⟨hs_pos, hs.2.trans hm₃.2⟩
        exact Set.disjoint_left.mp he₃_disj ⟨t, ht, hteq.symm.trans hseq⟩ ⟨w, hwΓ, rfl⟩
    have hnot12_of_notΓ : ∀ q : ℂ, q ∉ Γ_C →
        φ i q ∉ (G.orientFrom v e₁ '' Ico 0 m₁) ∪ (G.orientFrom v e₂ '' Ico 0 m₂) := by
      intro q hq_notΓ hmem
      rcases hmem with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
      · obtain ⟨u, huΓ, hueq⟩ := he₁_Γ ((G.range_orientFrom v e₁).subset ⟨t, ht⟩)
        exact hq_notΓ ((hφ_open i).injective hueq ▸ huΓ)
      · obtain ⟨u, huΓ, hueq⟩ := he₂_Γ ((G.range_orientFrom v e₂).subset ⟨t, ht⟩)
        exact hq_notΓ ((hφ_open i).injective hueq ▸ huΓ)
    have hD₂_other : D₂ ⊆ Ω_other := by
      apply hconn_other D₂ hD₂_conn hD₂_disj_Γ
      let s₁ : I := segParam 0 m₁ unitMidpoint
      have hs₁ : s₁ ∈ Ioo (0 : I) m₁ := segParam_mem_Ioo hm₁.1 unitMidpoint_mem_Ioo_vs
      have hmem1 : G.orientFrom v e₁ s₁ ∈ (φ i '' jordanInside Γ) ∩ G.carrier :=
        hcar_in.symm ▸ Or.inl (Or.inl ⟨s₁, ⟨hs₁.1.le, hs₁.2⟩, rfl⟩)
      obtain ⟨w₁, hw₁_in, hw₁_eq⟩ := hmem1.1
      have hw₁_Γ : w₁ ∈ Γ_C := by
        obtain ⟨u, huΓ, hueq⟩ := he₁_Γ (G.range_orientFrom v e₁ ▸ mem_range_self s₁)
        exact (hφ_open i).injective (hueq.trans hw₁_eq.symm) ▸ huΓ
      obtain ⟨q, hq_in, hq_other⟩ := mem_closure_iff.mp (hΓ_cl_other hw₁_Γ)
        (jordanInside Γ) hΓ_J.isOpen_jordanInside hw₁_in
      have hq_12 : φ i q ∈ (φ i '' D₁) ∪ (φ i '' D₂) :=
        hdiff₁₂ ▸ ⟨⟨q, hq_in, rfl⟩,
          hnot12_of_notΓ q (Set.disjoint_left.mp hother_disj_Γ hq_other)⟩
      rcases hq_12 with ⟨u, hu1, hueq⟩ | ⟨u, hu2, hueq⟩
      · exact (Set.disjoint_left.mp hΩ_disj_other
          (hD₁_Ω ((hφ_open i).injective hueq ▸ hu1)) hq_other).elim
      · exact ⟨q, (hφ_open i).injective hueq ▸ hu2, hq_other⟩
    refine ⟨jordanInside Γ, hΓ_J.isOpen_jordanInside, hzv_in, ?_⟩
    rw [Set.disjoint_left]; rintro z ⟨hz_in, hz_Ω⟩ hzG
    have hz_12 : φ i z ∈ (φ i '' D₁) ∪ (φ i '' D₂) :=
      hdiff₁₂ ▸ ⟨⟨z, hz_in, rfl⟩, hnot12_of_notΓ z (Set.disjoint_left.mp hΩ_disj hz_Ω)⟩
    rcases hz_12 with ⟨u, hu1, hueq⟩ | ⟨u, hu2, hueq⟩
    · exact connectedComponentIn_subset G.carrierᶜ x₀
        (hD₁_F ((hφ_open i).injective hueq ▸ ⟨u, hu1, rfl⟩)) hzG
    · exact Set.disjoint_left.mp hΩ_disj_other hz_Ω
        (hD₂_other ((hφ_open i).injective hueq ▸ hu2))

end VertexSectors

end TopologicalSpace
