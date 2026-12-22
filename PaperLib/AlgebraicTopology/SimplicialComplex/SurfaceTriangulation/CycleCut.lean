module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.LinkCycle

/-!
# Cutting Closed Surface Triangulations Along Nonfacial Triangles

Purely combinatorial cutting of closed surface triangulations along nonfacial $3$-cycles:
the cut dual graph `cutDualGraph`, the two-component dichotomy (separating vs.\ non-separating),
the separating decomposition `exists_separating_decomp` with its Euler characteristic identity
$\chi(K_A) + \chi(K_B) = \chi(K) + 2$ and cable inheritance, and the non-separating dichotomy
`exists_cap2_or_pinch_of_connected` yielding either $\chi(K) \le 0$ ($2$-sided) or a closed
pinched surface triangulation with $\chi(S) = \chi(K) + 1$ ($1$-sided).

## Main declarations

- `AbstractSimplicialComplex.cutDualGraph`,
  `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.exists_separating_decomp`,
  `AbstractSimplicialComplex.pinchProj`,
  `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.exists_cap2_or_pinch_of_connected`.
-/

public section

namespace AbstractSimplicialComplex
section CutInfrastructure
open PreAbstractSimplicialComplex
  (cycNext cycPrev cycNext_val cycPrev_val cycAdj_iff cycAdj_iff_eq_next_or_prev cycNext_cycPrev)

variable {ι : Type*}

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma triple_perm_bac [DecidableEq ι] (a b c : ι) : ({b, a, c} : Finset ι) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triple_perm_cab [DecidableEq ι] (a b c : ι) : ({c, a, b} : Finset ι) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma bool_eq_of_ne {x y z : Bool} (h1 : x ≠ y) (h2 : z ≠ y) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

private lemma bool_flip_inj {f : Bool → Bool} (hf : f true = !f false) : Function.Injective f :=
  fun x y h ↦ by cases x <;> cases y <;> cases h0 : f false <;> simp_all

private lemma bool_flip_not {f : Bool → Bool} (hf : f true = !f false) (s : Bool) :
    f (!s) = !f s := by cases s <;> simp [hf]

private lemma side_flip_of_pair [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {u v : ι} {s0 s1 r0 r1 : {t : Finset ι // t ∈ K ∧ t.card = 3}}
    {side : {t : Finset ι // t ∈ K ∧ t.card = 3} → Bool}
    (h0 : ({u, v} : Finset ι) ⊆ s0.val) (h1 : ({u, v} : Finset ι) ⊆ s1.val) (hne : s0 ≠ s1)
    (hr0 : side r0 = false) (hr1 : side r1 = true)
    (hall : ∀ t : {t : Finset ι // t ∈ K ∧ t.card = 3},
      ({v, u} : Finset ι) ⊆ t.val → t = r0 ∨ t = r1) : side s1 = !side s0 := by
  rcases hall s0 (by simpa [Finset.pair_comm] using h0) with rfl | rfl <;>
    rcases hall s1 (by simpa [Finset.pair_comm] using h1) with h | h <;>
    first | exact absurd h.symm hne | (rw [h, hr0, hr1]; rfl)

private lemma exists_third_of_card_three [DecidableEq ι] {a b : ι} {σ : Finset ι}
    (hab : a ≠ b) (hsub : ({a, b} : Finset ι) ⊆ σ) (hcard : σ.card = 3) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset ι) = σ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab] : (σ \ {a, b}).card = 1)
  obtain ⟨hcσ, hcnot⟩ := Finset.mem_sdiff.mp (hc.symm ▸ Finset.mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hcnot (by simp [h])
  have hcb : c ≠ b := fun h ↦ hcnot (by simp [h])
  refine ⟨c, hca, hcb, Finset.eq_of_subset_of_card_le ?_
    (by rw [hcard, card_triple hab hca.symm hcb.symm])⟩
  rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub; exact ⟨hsub.1, hsub.2, hcσ⟩

private lemma interior_link_of_map {α : Type*} [DecidableEq α]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) {v : ι}
    {F : Finset (Finset α)} (hcov : ∀ u : α, ∃ s ∈ F, u ∈ s) (h3F : ∀ s ∈ F, s.card = 3)
    (σ : ι → α)
    (hσ_inj : ∀ x y, (x = v ∨ x ∈ (K.vertexLink v).vertices) →
      (y = v ∨ y ∈ (K.vertexLink v).vertices) → σ x = σ y → x = y)
    (hinc : ∀ s : Finset α, (s ∈ F ∧ σ v ∈ s) ↔
      ∃ t : {t : Finset ι // t ∈ K ∧ t.card = 3}, v ∈ t.val ∧ s = t.val.image σ) :
    ((ofTriangles F hcov).vertexLink (σ v)).IsLinkCycle := by
  classical
  have hcyc := isInteriorVertex_iff.mp (hK.isInteriorVertex v)
  obtain ⟨e, he_inj, he_verts, he_adj⟩ := hcyc.exists_cyclic_enum
  have h3v : 3 ≤ (K.vertexLink v).vertices.ncard := hcyc.three_le_ncard_vertices
  have hm0 : 0 < (K.vertexLink v).vertices.ncard := by omega
  have he_lk : ∀ i, e i ∈ (K.vertexLink v).vertices := fun i ↦ he_verts ▸ Set.mem_range_self i
  have he_ne : ∀ i, e i ≠ v := fun i ↦ (mem_vertices_vertexLink_iff.mp (he_lk i)).ne.symm
  refine ofTriangles_vertexLink_isLinkCycle_of_wheel hcov h3F h3v (fun i ↦ σ (e i))
    (fun i j h ↦ he_inj (hσ_inj _ _ (Or.inr (he_lk i)) (Or.inr (he_lk j)) h))
    (fun i h ↦ he_ne i (hσ_inj _ _ (Or.inr (he_lk i)) (Or.inl rfl) h)) fun s ↦ ?_
  rw [hinc]; constructor
  · rintro ⟨t, hvt, rfl⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hvt, t.property.2]; omega : 0 < (t.val.erase v).card)
    obtain ⟨w, hwa, hwu, hteq⟩ := exists_third_of_card_three (Finset.ne_of_mem_erase hu).symm
      (by simp [Finset.insert_subset_iff, hvt, Finset.mem_of_mem_erase hu]) t.property.2
    have hadj : (K.vertexLink v).oneSkeleton.Adj u w := oneSkeleton_vertexLink_adj_iff.mpr
      ⟨hwu.symm, (Finset.ne_of_mem_erase hu).symm, hwa.symm, hteq ▸ t.property.1⟩
    obtain ⟨i, rfl⟩ := he_verts ▸
      PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hadj.symm
    obtain ⟨j, rfl⟩ := he_verts ▸ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hadj
    rw [← hteq]
    rcases (cycAdj_iff_eq_next_or_prev hm0 i j).mp ((he_adj i j).mp hadj) with rfl | rfl
    · exact ⟨i, by simp [Finset.image_insert]⟩
    · exact ⟨cycPrev hm0 i, by
        rw [cycNext_cycPrev, Finset.pair_comm (e i)]; simp [Finset.image_insert]⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨h1, h2, h3', hm⟩ := oneSkeleton_vertexLink_adj_iff.mp
      ((he_adj i _).mpr (cycAdj_iff.mpr (Or.inl (cycNext_val hm0 i))))
    exact ⟨⟨{v, e i, e (cycNext hm0 i)}, hm, card_triple h2 h3' h1⟩,
      by simp, by simp [Finset.image_insert]⟩

private lemma overlap_reflTransGen_symm {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y : Finset α}
    (h : Relation.ReflTransGen (fun s₁ s₂ : Finset α ↦ s₁ ∈ F ∧ s₂ ∈ F ∧ (s₁ ∩ s₂).Nonempty) x y) :
    Relation.ReflTransGen (fun s₁ s₂ : Finset α ↦ s₁ ∈ F ∧ s₂ ∈ F ∧ (s₁ ∩ s₂).Nonempty) y x :=
  h.rec .refl fun _ hs ih ↦
    (Relation.ReflTransGen.single ⟨hs.2.1, hs.1, by rw [Finset.inter_comm]; exact hs.2.2⟩).trans ih

/-- The cut dual graph on $2$-simplices of `K`, obtained by deleting the three ridges of
`{a, b, c}`. -/
def cutDualGraph [DecidableEq ι] (K : AbstractSimplicialComplex ι) (a b c : ι) :
    SimpleGraph {t : Finset ι // t ∈ K ∧ t.card = 3} where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ (t₁.val ∩ t₂.val).card = 2 ∧ ¬ (t₁.val ∩ t₂.val ⊆ ({a, b, c} : Finset ι))
  symm := ⟨fun t₁ t₂ ⟨hne, hc, hns⟩ ↦
    ⟨hne.symm, Finset.inter_comm t₁.val t₂.val ▸ hc, Finset.inter_comm t₁.val t₂.val ▸ hns⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem cutDualGraph_def [DecidableEq ι] (K : AbstractSimplicialComplex ι) (a b c : ι) :
    (cutDualGraph K a b c).Adj = fun (t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}) ↦
      t₁ ≠ t₂ ∧ (t₁.val ∩ t₂.val).card = 2 ∧ ¬ (t₁.val ∩ t₂.val ⊆ ({a, b, c} : Finset ι)) := by rfl

@[simp, grind =]
theorem cutDualGraph_adj [DecidableEq ι] {K : AbstractSimplicialComplex ι} {a b c : ι}
    {t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}} :
    (cutDualGraph K a b c).Adj t₁ t₂ ↔
      t₁ ≠ t₂ ∧ (t₁.val ∩ t₂.val).card = 2 ∧ ¬ (t₁.val ∩ t₂.val ⊆ ({a, b, c} : Finset ι)) := by rfl

/-- Positive and negative witnesses for `cutDualGraph` on `sphereTetrahedron`. -/
theorem exists_cutDualGraph_adj_and_not_fin_four :
    (∃ t₁ t₂, (cutDualGraph sphereTetrahedron 0 1 2).Adj t₁ t₂) ∧
      (∃ t₁ t₂, t₁ ≠ t₂ ∧ ¬ (cutDualGraph sphereTetrahedron 0 1 2).Adj t₁ t₂) := by
  have hm : ∀ s : Finset (Fin 4), s.card = 3 → s ∈ sphereTetrahedron ∧ s.card = 3 := fun s hc ↦
    ⟨by rw [sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]
        exact ⟨Finset.card_pos.mp (by omega), Finset.ssubset_univ_iff.mpr fun hu ↦ by
          rw [hu, Finset.card_univ, Fintype.card_fin] at hc; omega⟩, hc⟩
  exact ⟨⟨⟨{0, 1, 3}, hm _ (by decide)⟩, ⟨{0, 2, 3}, hm _ (by decide)⟩, by
      rw [cutDualGraph_adj]; simp only [ne_eq, Subtype.mk.injEq]; decide⟩,
    ⟨⟨{0, 1, 3}, hm _ (by decide)⟩, ⟨{0, 1, 2}, hm _ (by decide)⟩,
      by simp only [ne_eq, Subtype.mk.injEq]; decide, by
      rw [cutDualGraph_adj]; simp only [ne_eq, Subtype.mk.injEq]; decide⟩⟩

private lemma cutDual_step [DecidableEq ι] {K : AbstractSimplicialComplex ι} {a b c u v : ι}
    (huv : u ≠ v) (hnot : ¬ ({u, v} : Finset ι) ⊆ {a, b, c})
    {t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}}
    (h1 : ({u, v} : Finset ι) ⊆ t₁.val) (h2 : ({u, v} : Finset ι) ⊆ t₂.val) :
    (cutDualGraph K a b c).Reachable t₁ t₂ := by
  by_cases heq : t₁ = t₂
  · exact heq ▸ SimpleGraph.Reachable.refl t₁
  · refine SimpleGraph.Adj.reachable (cutDualGraph_adj.mpr ⟨heq, ?_,
      fun hsub ↦ hnot ((Finset.subset_inter h1 h2).trans hsub)⟩)
    have hlt3 : (t₁.val ∩ t₂.val).card < 3 := by_contra fun hge ↦ heq (Subtype.ext
      ((Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := t₁.val) (s₂ := t₂.val))
        (by rw [t₁.property.2]; omega)).symm.trans
      (Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := t₁.val) (s₂ := t₂.val))
        (by rw [t₂.property.2]; omega))))
    have hge2 : 2 ≤ (t₁.val ∩ t₂.val).card := by
      simpa [Finset.card_pair huv] using Finset.card_le_card (Finset.subset_inter h1 h2)
    omega

/-- Any two triangles of a closed surface triangulation sharing a vertex `v ∉ {a, b, c}` lie in
the same connected component of `cutDualGraph K a b c`. -/
theorem IsClosedSurfaceTriangulation.cutDualGraph_reachable_of_not_mem [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) {a b c v : ι}
    (hv : v ∉ ({a, b, c} : Finset ι))
    {t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}} (hv₁ : v ∈ t₁.val) (hv₂ : v ∈ t₂.val) :
    (cutDualGraph K a b c).Reachable t₁ t₂ := by
  have hconn := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
    (isInteriorVertex_iff.mp (hK.isInteriorVertex v))).2.2.2.1
  have hex : ∀ t : {t : Finset ι // t ∈ K ∧ t.card = 3}, v ∈ t.val →
      ∃ u ∈ t.val, u ≠ v ∧ u ∈ (K.vertexLink v).vertices := fun t hvt ↦ by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hvt, t.property.2]; omega : 0 < (t.val.erase v).card)
    exact ⟨u, Finset.mem_of_mem_erase hu, Finset.ne_of_mem_erase hu,
      mem_vertices_vertexLink_iff.mpr (oneSkeleton_adj.mpr ⟨(Finset.ne_of_mem_erase hu).symm,
        (K.isRelLowerSet_faces t.property.1).2 (Finset.insert_subset_iff.mpr
          ⟨hvt, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hu)⟩)
          (Finset.insert_nonempty v {u})⟩)⟩
  obtain ⟨u₁, hu₁, -, hu₁_lk⟩ := hex t₁ hv₁
  obtain ⟨u₂, hu₂, hu₂v, hu₂_lk⟩ := hex t₂ hv₂
  suffices ∀ x, Relation.ReflTransGen (K.vertexLink v).oneSkeleton.Adj u₁ x →
      ∃ τ : {t : Finset ι // t ∈ K ∧ t.card = 3},
        v ∈ τ.val ∧ x ∈ τ.val ∧ (cutDualGraph K a b c).Reachable t₁ τ by
    obtain ⟨τ, hvτ, hu₂τ, hτ⟩ := this u₂
      ((SimpleGraph.reachable_iff_reflTransGen u₁ u₂).mp (hconn u₁ hu₁_lk u₂ hu₂_lk))
    exact hτ.trans (cutDual_step hu₂v.symm (fun hs ↦ hv (hs (by simp)))
      (by simp [Finset.insert_subset_iff, hvτ, hu₂τ])
      (by simp [Finset.insert_subset_iff, hv₂, hu₂]))
  refine fun _ hx ↦ hx.rec ⟨t₁, hv₁, hu₁, SimpleGraph.Reachable.refl t₁⟩
    fun _ hs ⟨τ, hvτ, haτ, hτ⟩ ↦ ?_
  obtain ⟨hab, hva, hvb, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hs
  let τ' : {t : Finset ι // t ∈ K ∧ t.card = 3} := ⟨{v, _, _}, hmem, card_triple hva hvb hab⟩
  exact ⟨τ', by simp [τ'], by simp [τ'], hτ.trans (cutDual_step hva (fun hs' ↦ hv (hs' (by simp)))
    (by simp [Finset.insert_subset_iff, hvτ, haτ]) (by simp [τ', Finset.insert_subset_iff]))⟩

private lemma chain_to_cutDual_reachable [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {a b c : ι} {t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}}
    (h : Relation.ReflTransGen
      (fun s₁ s₂ : {t : Finset ι // t ∈ K ∧ t.card = 3} ↦
        ∃ u, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧
          ({a, u} : Finset ι) ⊆ s₁.val ∧ ({a, u} : Finset ι) ⊆ s₂.val) t₁ t₂) :
    (cutDualGraph K a b c).Reachable t₁ t₂ :=
  h.rec (SimpleGraph.Reachable.refl t₁) fun _ ⟨u, hua, hub, huc, h1, h2⟩ ih ↦
    ih.trans (cutDual_step hua.symm
      (fun hs ↦ by have := hs (by simp : u ∈ ({a, u} : Finset ι)); simp [hua, hub, huc] at this)
      h1 h2)

private lemma isNonfacialTriangle_perm_bac {K : AbstractSimplicialComplex ι} {a b c : ι}
    (h : K.IsNonfacialTriangle a b c) : K.IsNonfacialTriangle b a c := by
  classical
  obtain ⟨hab, hbc, hac, ha1, ha2, ha3, hnot⟩ := isNonfacialTriangle_iff_not_mem.mp h
  exact isNonfacialTriangle_iff_not_mem.mpr ⟨hab.symm, hac, hbc, ha1.symm, ha3, ha2,
    fun hm ↦ hnot (by rw [← triple_perm_bac]; exact hm)⟩

private lemma isNonfacialTriangle_perm_cab {K : AbstractSimplicialComplex ι} {a b c : ι}
    (h : K.IsNonfacialTriangle a b c) : K.IsNonfacialTriangle c a b := by
  classical
  obtain ⟨hab, hbc, hac, ha1, ha2, ha3, hnot⟩ := isNonfacialTriangle_iff_not_mem.mp h
  exact isNonfacialTriangle_iff_not_mem.mpr ⟨hac.symm, hab, hbc.symm, ha3.symm, ha1, ha2.symm,
    fun hm ↦ hnot (by rw [← triple_perm_cab]; exact hm)⟩

private lemma cutDualGraph_perm_eq [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {a b c a' b' c' : ι} (hset : ({a, b, c} : Finset ι) = {a', b', c'}) :
    cutDualGraph K a b c = cutDualGraph K a' b' c' := by
  ext t₁ t₂; simp only [cutDualGraph_adj, hset]

private lemma cutDual_at_most_two_components [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {a b c : ι} (hnf : K.IsNonfacialTriangle a b c)
    {t₀ t₁ : {t : Finset ι // t ∈ K ∧ t.card = 3}}
    (ht₀ : ({a, b} : Finset ι) ⊆ t₀.val) (ht₁ : ({a, b} : Finset ι) ⊆ t₁.val) (hne : t₀ ≠ t₁)
    (t : {t : Finset ι // t ∈ K ∧ t.card = 3}) :
    (cutDualGraph K a b c).Reachable t₀ t ∨ (cutDualGraph K a b c).Reachable t₁ t := by
  obtain ⟨sa, ha_ch, -, ⟨ta0, ta1, ha0_sub, ha1_sub, -, ha0_s, ha1_s, ha_all⟩, -, -⟩ :=
    hK.exists_nonfacialTriangle_halfStar hnf
  obtain ⟨sb, hb_ch, -, ⟨tb0, tb1, hb0_sub, hb1_sub, -, hb0_s, hb1_s, -⟩, -, -⟩ :=
    hK.exists_nonfacialTriangle_halfStar (isNonfacialTriangle_perm_bac hnf)
  have hab_pair : ∀ s : {t : Finset ι // t ∈ K ∧ t.card = 3},
      ({a, b} : Finset ι) ⊆ s.val → s = t₀ ∨ s = t₁ := fun s hs ↦ by
    rcases ha_all t₀ ht₀ with rfl | rfl <;> rcases ha_all t₁ ht₁ with h | h <;>
      rcases ha_all s hs with rfl | rfl <;> simp_all
  have hreach_corner : ∀ {x y z : ι} (side : {t : Finset ι // t ∈ K ∧ t.card = 3} → Bool)
      (r0 r1 : {t : Finset ι // t ∈ K ∧ t.card = 3})
      (hch : ∀ s₁ s₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}, x ∈ s₁.val → x ∈ s₂.val →
        side s₁ = side s₂ → Relation.ReflTransGen
          (fun u₁ u₂ : {t : Finset ι // t ∈ K ∧ t.card = 3} ↦ ∃ u, u ≠ x ∧ u ≠ y ∧ u ≠ z ∧
            ({x, u} : Finset ι) ⊆ u₁.val ∧ ({x, u} : Finset ι) ⊆ u₂.val) s₁ s₂),
      ({x, y, z} : Finset ι) = {a, b, c} → ({a, b} : Finset ι) ⊆ r0.val →
      ({a, b} : Finset ι) ⊆ r1.val → x ∈ r0.val → x ∈ r1.val →
      side r0 = false → side r1 = true →
      ∀ s : {t : Finset ι // t ∈ K ∧ t.card = 3}, x ∈ s.val →
        (cutDualGraph K a b c).Reachable t₀ s ∨ (cutDualGraph K a b c).Reachable t₁ s := by
    intro x y z side r0 r1 hch hperm h0ab h1ab h0x h1x hs0 hs1 s hs
    have hr : (cutDualGraph K x y z).Reachable r0 s ∨ (cutDualGraph K x y z).Reachable r1 s := by
      cases hst : side s
      · exact Or.inl (chain_to_cutDual_reachable (hch r0 s h0x hs (hs0.trans hst.symm)))
      · exact Or.inr (chain_to_cutDual_reachable (hch r1 s h1x hs (hs1.trans hst.symm)))
    rw [cutDualGraph_perm_eq hperm] at hr
    rcases hr with h | h
    · rcases hab_pair r0 h0ab with h' | h' <;> [exact Or.inl (h' ▸ h); exact Or.inr (h' ▸ h)]
    · rcases hab_pair r1 h1ab with h' | h' <;> [exact Or.inl (h' ▸ h); exact Or.inr (h' ▸ h)]
  have hreach_a := hreach_corner sa ta0 ta1 ha_ch rfl ha0_sub ha1_sub
    (ha0_sub (by simp)) (ha1_sub (by simp)) ha0_s ha1_s
  have hreach_b := hreach_corner sb tb0 tb1 hb_ch (triple_perm_bac a b c)
    (by simpa [Finset.pair_comm] using hb0_sub) (by simpa [Finset.pair_comm] using hb1_sub)
    (hb0_sub (by simp)) (hb1_sub (by simp)) hb0_s hb1_s
  have hrt := (PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
    (isPseudomanifold_iff.mp hK.isSurfaceTriangulation.isPseudomanifold_two)).2 t₀ t
  induction hrt with
  | refl => exact Or.inl (SimpleGraph.Reachable.refl t₀)
  | @tail s₁ s₂ _ hridge ih =>
    obtain ⟨hne12, hcard⟩ := PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hridge
    by_cases hsub : s₁.val ∩ s₂.val ⊆ ({a, b, c} : Finset ι)
    · obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hcard
      have hu_in : u ∈ s₁.val ∩ s₂.val := huv_eq.symm ▸ by simp
      have hv_in : v ∈ s₁.val ∩ s₂.val := huv_eq.symm ▸ by simp
      have hu : u ∈ ({a, b, c} : Finset ι) := hsub hu_in
      have hv : v ∈ ({a, b, c} : Finset ι) := hsub hv_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl
      · exact hreach_a s₂ (Finset.mem_inter.mp hu_in).2
      · exact hreach_b s₂ (Finset.mem_inter.mp hu_in).2
      · rcases hv with rfl | rfl | rfl
        · exact hreach_a s₂ (Finset.mem_inter.mp hv_in).2
        · exact hreach_b s₂ (Finset.mem_inter.mp hv_in).2
        · exact (huv rfl).elim
    · have hadj : (cutDualGraph K a b c).Adj s₁ s₂ :=
        cutDualGraph_adj.mpr ⟨fun h ↦ hne12 (congrArg Subtype.val h), hcard, hsub⟩
      exact ih.imp (·.trans hadj.reachable) (·.trans hadj.reachable)

/-! ### 2. Separating $3$-cycle decomposition -/

/-- Build one closed half-complex from a connected component `A` of `cutDualGraph K a b c` when
`{a, b, c}` is separating. -/
private lemma build_separating_half [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {a b c : ι} (hnf : K.IsNonfacialTriangle a b c)
    (t₀ : {t : Finset ι // t ∈ K ∧ t.card = 3}) (ht₀ : ({a, b} : Finset ι) ⊆ t₀.val)
    (hsep : ∀ s : {t : Finset ι // t ∈ K ∧ t.card = 3}, ({a, b} : Finset ι) ⊆ s.val → s ≠ t₀ →
      ¬ (cutDualGraph K a b c).Reachable t₀ s) :
    let A : Set {t : Finset ι // t ∈ K ∧ t.card = 3} := {t | (cutDualGraph K a b c).Reachable t₀ t}
    let V : Set ι := {v | ∃ t, t ∈ A ∧ v ∈ t.val}
    ∃ (KA : AbstractSimplicialComplex V),
      KA.IsClosedSurfaceTriangulation ∧
      a ∈ V ∧ b ∈ V ∧ c ∈ V ∧
      (∀ t : {t : Finset ι // t ∈ K ∧ t.card = 3}, t ∈ A → ∀ v ∈ t.val, v ∈ V) ∧
      (∀ σ : Finset V, σ ∈ KA ↔ σ.Nonempty ∧
        (σ.image Subtype.val ⊆ {a, b, c} ∨ ∃ t, t ∈ A ∧ σ.image Subtype.val ⊆ t.val)) ∧
      (KA.faceCount 2 = A.ncard + 1) := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  let Tri := {t : Finset ι // t ∈ K ∧ t.card = 3}
  have _ : Finite Tri := (hK.isSurfaceTriangulation.finite_faces.subset
    (t := {t | t ∈ K ∧ t.card = 3}) fun _ h ↦ h.1).to_subtype
  let _ := Fintype.ofFinite Tri
  obtain ⟨hab, hbc, hac, -, -, -, hnot_abc⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
  obtain ⟨sa, ha_ch, -, ⟨ta0, ta1, ha0_sub, ha1_sub, ha_ne, ha0_s, ha1_s, ha_all⟩,
    ⟨tac0, tac1, hac0_sub, hac1_sub, -, hac0_s, hac1_s, -⟩, ha_wh⟩ :=
    hK.exists_nonfacialTriangle_halfStar hnf
  obtain ⟨sb, hb_ch, -, ⟨tb0, tb1, -, -, -, hb0_s, hb1_s, hb_all⟩, -, hb_wh⟩ :=
    hK.exists_nonfacialTriangle_halfStar (isNonfacialTriangle_perm_bac hnf)
  obtain ⟨sc, hc_ch, -, ⟨tc0, tc1, -, -, -, hc0_s, hc1_s, hc_all⟩, -, hc_wh⟩ :=
    hK.exists_nonfacialTriangle_halfStar (isNonfacialTriangle_perm_cab hnf)
  let A : Set Tri := {t | (cutDualGraph K a b c).Reachable t₀ t}
  let V : Set ι := {v | ∃ t, t ∈ A ∧ v ∈ t.val}
  let _ : DecidablePred (· ∈ A) := Classical.decPred _
  have _ : Finite V := inferInstance; let _ := Fintype.ofFinite V
  have ht₀A : t₀ ∈ A := SimpleGraph.Reachable.refl t₀
  have haV : a ∈ V := ⟨t₀, ht₀A, ht₀ (by simp)⟩; have hbV : b ∈ V := ⟨t₀, ht₀A, ht₀ (by simp)⟩
  have hcorner : ∀ {x y z : ι} (side : Tri → Bool)
      (hch : ∀ t₁ t₂ : Tri, x ∈ t₁.val → x ∈ t₂.val → side t₁ = side t₂ →
        Relation.ReflTransGen
          (fun s₁ s₂ : Tri ↦ ∃ u, u ≠ x ∧ u ≠ y ∧ u ≠ z ∧
            ({x, u} : Finset ι) ⊆ s₁.val ∧ ({x, u} : Finset ι) ⊆ s₂.val) t₁ t₂)
      (hperm : ({x, y, z} : Finset ι) = {a, b, c}) (s₀ : Tri), s₀ ∈ A → x ∈ s₀.val →
      (∃ s₁ : Tri, s₁ ∉ A ∧ x ∈ s₁.val ∧ side s₁ ≠ side s₀) →
      ∀ t : Tri, x ∈ t.val → (t ∈ A ↔ side t = side s₀) := by
    intro x y z side hch hperm s₀ hs₀A hxs₀ ⟨s₁, hs₁A, hxs₁, hne_s⟩ t hxt
    have hcg : cutDualGraph K x y z = cutDualGraph K a b c := cutDualGraph_perm_eq hperm
    exact ⟨fun htA ↦ by_contra fun hne ↦
        hs₁A (htA.trans (hcg ▸ chain_to_cutDual_reachable
          (hch t s₁ hxt hxs₁ (bool_eq_of_ne hne hne_s)))),
      fun hsame ↦ hs₀A.trans (hcg ▸ chain_to_cutDual_reachable (hch s₀ t hxs₀ hxt hsame.symm))⟩
  obtain ⟨t₁, ht₁_sub, ht₁_ne, ht₁_side⟩ : ∃ t₁ : Tri, ({a, b} : Finset ι) ⊆ t₁.val ∧ t₁ ≠ t₀ ∧
      sa t₁ ≠ sa t₀ := by
    rcases ha_all t₀ ht₀ with rfl | rfl
    · exact ⟨ta1, ha1_sub, ha_ne.symm, by rw [ha0_s, ha1_s]; decide⟩
    · exact ⟨ta0, ha0_sub, ha_ne, by rw [ha0_s, ha1_s]; decide⟩
  have ht₁A : t₁ ∉ A := hsep t₁ ht₁_sub ht₁_ne
  have hA_a : ∀ t : Tri, a ∈ t.val → (t ∈ A ↔ sa t = sa t₀) :=
    hcorner sa ha_ch rfl t₀ ht₀A (ht₀ (by simp)) ⟨t₁, ht₁A, ht₁_sub (by simp), ht₁_side⟩
  have hA_b : ∀ t : Tri, b ∈ t.val → (t ∈ A ↔ sb t = sb t₀) :=
    hcorner sb hb_ch (triple_perm_bac a b c) t₀ ht₀A (ht₀ (by simp))
      ⟨t₁, ht₁A, ht₁_sub (by simp), by
        rw [side_flip_of_pair ht₀ ht₁_sub ht₁_ne.symm hb0_s hb1_s hb_all]; simp⟩
  obtain ⟨tc₀, tc₁, htc₀_sub, htc₁_sub, htc₀A, htc₁A⟩ :
      ∃ tc₀ tc₁ : Tri, ({a, c} : Finset ι) ⊆ tc₀.val ∧ ({a, c} : Finset ι) ⊆ tc₁.val ∧
        tc₀ ∈ A ∧ tc₁ ∉ A := by
    cases hst : sa t₀
    · exact ⟨tac0, tac1, hac0_sub, hac1_sub,
        (hA_a _ (hac0_sub (by simp))).mpr (hac0_s.trans hst.symm), fun hm ↦ by
          have := (hA_a _ (hac1_sub (by simp))).mp hm; rw [hac1_s, hst] at this; cases this⟩
    · exact ⟨tac1, tac0, hac1_sub, hac0_sub,
        (hA_a _ (hac1_sub (by simp))).mpr (hac1_s.trans hst.symm), fun hm ↦ by
          have := (hA_a _ (hac0_sub (by simp))).mp hm; rw [hac0_s, hst] at this; cases this⟩
  have hcV : c ∈ V := ⟨tc₀, htc₀A, htc₀_sub (by simp)⟩
  have hA_c : ∀ t : Tri, c ∈ t.val → (t ∈ A ↔ sc t = sc tc₀) :=
    hcorner sc hc_ch (triple_perm_cab a b c) tc₀ htc₀A (htc₀_sub (by simp))
      ⟨tc₁, htc₁A, htc₁_sub (by simp), by
        rw [side_flip_of_pair htc₀_sub htc₁_sub (fun h ↦ htc₁A (h ▸ htc₀A)) hc0_s hc1_s hc_all]
        simp⟩
  let aV : V := ⟨a, haV⟩; let bV : V := ⟨b, hbV⟩; let cV : V := ⟨c, hcV⟩
  let Afin : Finset Tri := Finset.univ.filter (· ∈ A)
  let liftT : Tri → Finset V := fun t ↦ Finset.univ.filter fun v : V ↦ v.val ∈ t.val
  have hlift_img : ∀ t ∈ A, (liftT t).image Subtype.val = t.val := fun t htA ↦ by
    ext x; simp only [Finset.mem_image, liftT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv, fun hx ↦ ⟨⟨x, t, htA, hx⟩, hx, rfl⟩⟩
  have hlift_card : ∀ t ∈ A, (liftT t).card = 3 := fun t htA ↦ by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, hlift_img t htA, t.property.2]
  have hlift_inj : Set.InjOn liftT (↑Afin : Set Tri) := fun t₁ ht₁ t₂ ht₂ heq ↦
    Subtype.ext ((hlift_img t₁ (Finset.mem_filter.mp ht₁).2).symm.trans
      ((congrArg (Finset.image Subtype.val) heq).trans
        (hlift_img t₂ (Finset.mem_filter.mp ht₂).2)))
  let abcV : Finset V := {aV, bV, cV}
  have habc_img : abcV.image Subtype.val = {a, b, c} := by ext x; simp [abcV, aV, bV, cV]
  have habc_card : abcV.card = 3 :=
    card_triple (fun h ↦ hab (congrArg Subtype.val h)) (fun h ↦ hac (congrArg Subtype.val h))
      (fun h ↦ hbc (congrArg Subtype.val h))
  have habc_not : abcV ∉ Afin.image liftT := fun hm ↦ by
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hm
    exact hnot_abc (((hlift_img t (Finset.mem_filter.mp ht).2).symm.trans
      ((congrArg (Finset.image Subtype.val) heq).trans habc_img)) ▸ t.property.1)
  let FA : Finset (Finset V) := insert abcV (Afin.image liftT)
  have h3 : ∀ s ∈ FA, s.card = 3 := fun s hs ↦ (Finset.mem_insert.mp hs).elim (· ▸ habc_card)
    fun hs' ↦ by obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs'
                 exact hlift_card t (Finset.mem_filter.mp ht).2
  have hcover : ∀ v : V, ∃ s ∈ FA, v ∈ s := fun ⟨v, t, htA, hvt⟩ ↦
    ⟨liftT t, Finset.mem_insert_of_mem (Finset.mem_image_of_mem liftT
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htA⟩)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvt⟩⟩
  let KA := ofTriangles FA hcover
  have hconn : KA.oneSkeleton.Connected := by
    refine ofTriangles_connected_of_overlap hcover ⟨aV⟩ ?_
    let R := fun s₁ s₂ : Finset V ↦ s₁ ∈ FA ∧ s₂ ∈ FA ∧ (s₁ ∩ s₂).Nonempty
    have hbase : ∀ t ∈ A, Relation.ReflTransGen R (liftT t₀) (liftT t) := fun t htA ↦ by
      have hrt := (SimpleGraph.reachable_iff_reflTransGen t₀ t).mp htA; clear htA
      induction hrt with
      | refl => exact .refl
      | @tail s₁ s₂ hr hs ih =>
        have hs₁A : s₁ ∈ A := (SimpleGraph.reachable_iff_reflTransGen t₀ s₁).mpr hr
        have hs₂A : s₂ ∈ A := hs₁A.trans hs.reachable
        obtain ⟨-, hcard, -⟩ := cutDualGraph_adj.mp hs
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (s₁.val ∩ s₂.val).card)
        obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
        exact ih.tail ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem liftT
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁A⟩)),
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem liftT
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂A⟩)),
          ⟨⟨w, s₁, hs₁A, hw1⟩, Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩⟩⟩⟩
    have hfrom : ∀ s ∈ FA, Relation.ReflTransGen R (liftT t₀) s := fun s hs ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact Relation.ReflTransGen.single ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem liftT
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀A⟩)), Finset.mem_insert_self _ _,
          ⟨aV, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀ (by simp [aV])⟩,
            by simp [abcV]⟩⟩⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs'; exact hbase t (Finset.mem_filter.mp ht).2
    exact fun s₁ hs₁ s₂ hs₂ ↦ (overlap_reflTransGen_symm (hfrom s₁ hs₁)).trans (hfrom s₂ hs₂)
  have hlinks : ∀ v : V, (KA.vertexLink v).IsLinkCycle := by
    intro ⟨v, hv⟩
    have himg_iff : ∀ σ₁ σ₂ : Finset V,
        σ₁ = σ₂ ↔ σ₁.image Subtype.val = σ₂.image Subtype.val := fun _ _ ↦
      (Finset.image_injective Subtype.val_injective).eq_iff.symm
    have hcorner_lk : ∀ {x y z : ι} (side : Tri → Bool) (s : Bool)
        (hwh : ∃ (r : ℕ) (hr : 3 ≤ r) (φ : Fin r → ι),
          Function.Injective φ ∧ (∀ i, φ i ≠ x) ∧
          ({φ ⟨0, by omega⟩, φ ⟨r - 1, by omega⟩} : Finset ι) = {y, z} ∧
          ∀ t : Finset ι,
            ((∃ tc : Tri, t = tc.val ∧ x ∈ tc.val ∧ side tc = s) ∨ t = {x, y, z}) ↔
            ∃ i : Fin r, t = {x, φ i, φ (cycNext (by omega) i)})
        (hperm : ({x, y, z} : Finset ι) = {a, b, c}) (hvx : v = x)
        (hside : ∀ t : Tri, x ∈ t.val → (t ∈ A ↔ side t = s)),
        (KA.vertexLink ⟨v, hv⟩).IsLinkCycle := by
      rintro x y z side s ⟨r, hr, φ, hφ_inj, hφ_ne, -, hwheel⟩ hperm hvx hside; subst hvx
      have hφV : ∀ i : Fin r, φ i ∈ V := fun i ↦ by
        rcases ((hwheel _).mpr ⟨i, rfl⟩) with ⟨tc, htc, hx, hs⟩ | habc
        · exact ⟨tc, (hside tc hx).mpr hs, htc ▸ by simp⟩
        · have hmem : φ i ∈ ({a, b, c} : Finset ι) := by rw [← hperm, ← habc]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h <;> rw [h] <;> assumption
      let φV : Fin r → V := fun i ↦ ⟨φ i, hφV i⟩
      refine ofTriangles_vertexLink_isLinkCycle_of_wheel hcover h3 hr φV
        (fun i j hij ↦ hφ_inj (congrArg Subtype.val hij))
        (fun i h ↦ hφ_ne i (congrArg Subtype.val h)) fun σ ↦ ⟨?_, ?_⟩
      · rintro ⟨hσFA, hvσ⟩
        have hmem_l : (∃ tc : Tri, σ.image Subtype.val = tc.val ∧ v ∈ tc.val ∧ side tc = s) ∨
            σ.image Subtype.val = {v, y, z} :=
          (Finset.mem_insert.mp hσFA).elim (fun h ↦ Or.inr (h ▸ habc_img.trans hperm.symm))
            fun hs' ↦ by
              obtain ⟨tc, htc, rfl⟩ := Finset.mem_image.mp hs'
              have htcA := (Finset.mem_filter.mp htc).2
              have hvtc := (Finset.mem_filter.mp hvσ).2
              exact Or.inl ⟨tc, hlift_img tc htcA, hvtc, (hside tc hvtc).mp htcA⟩
        obtain ⟨i, hi⟩ := (hwheel _).mp hmem_l
        exact ⟨i, (himg_iff _ _).mpr (hi.trans (by ext w; simp [φV]))⟩
      · rintro ⟨i, rfl⟩
        have himg_step : ({⟨v, hv⟩, φV i, φV (cycNext (by omega) i)} :
            Finset V).image Subtype.val = {v, φ i, φ (cycNext (by omega) i)} := by
          ext w; simp [φV]
        refine ⟨?_, by simp⟩
        rcases (hwheel _).mpr ⟨i, rfl⟩ with ⟨tc, htc, hvtc, hts⟩ | habc
        · have htcA : tc ∈ A := (hside tc hvtc).mpr hts
          rw [(himg_iff _ _).mpr (himg_step.trans (htc.trans (hlift_img tc htcA).symm))]
          exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem liftT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htcA⟩))
        · rw [(himg_iff _ _).mpr (himg_step.trans (habc.trans (hperm.trans habc_img.symm)))]
          exact Finset.mem_insert_self _ _
    by_cases hva : v = a
    · exact hcorner_lk sa (sa t₀) (ha_wh (sa t₀)) rfl hva hA_a
    · by_cases hvb : v = b
      · exact hcorner_lk sb (sb t₀) (hb_wh (sb t₀)) (triple_perm_bac a b c) hvb hA_b
      · by_cases hvc : v = c
        · exact hcorner_lk sc (sc tc₀) (hc_wh (sc tc₀)) (triple_perm_cab a b c) hvc hA_c
        · have hvnot : v ∉ ({a, b, c} : Finset ι) := by simp [hva, hvb, hvc]
          have hv' : v ∈ V := hv; obtain ⟨t_v, ht_vA, hvt_v⟩ := hv'
          have hall_v : ∀ t : Tri, v ∈ t.val → t ∈ A := fun t hvt ↦
            ht_vA.trans (hK.cutDualGraph_reachable_of_not_mem hvnot hvt_v hvt)
          let _ : DecidablePred (· ∈ V) := Classical.decPred _
          let emb : ι → V := fun w ↦ if hw : w ∈ V then ⟨w, hw⟩ else aV
          have hlkV : ∀ w, w = v ∨ w ∈ (K.vertexLink v).vertices → w ∈ V := fun w hw ↦
            hw.elim (· ▸ hv) fun hlk ↦ by
              obtain ⟨t, htK, hsub, htc⟩ := hK.isSurfaceTriangulation.isPure_two.exists_coface
                (oneSkeleton_adj.mp (mem_vertices_vertexLink_iff.mp hlk)).2
              exact ⟨⟨t, htK, htc⟩, hall_v ⟨t, htK, htc⟩ (hsub (by simp)), hsub (by simp)⟩
          have hemb_v : emb v = ⟨v, hv⟩ := by simp [emb, hv]
          have hlift_emb : ∀ t : Tri, v ∈ t.val → liftT t = t.val.image emb := fun t hvt ↦
            (himg_iff _ _).mpr ((hlift_img t (hall_v t hvt)).trans (by
              ext x; simp only [Finset.mem_image]
              exact ⟨fun hx ↦ ⟨⟨x, ⟨t, hall_v t hvt, hx⟩⟩, ⟨x, hx, by
                    simp only [emb, show x ∈ V from ⟨t, hall_v t hvt, hx⟩, ↓reduceDIte]⟩, rfl⟩,
                fun ⟨u, ⟨w, hwt, hw⟩, hu⟩ ↦ by
                  have hwV : w ∈ V := ⟨t, hall_v t hvt, hwt⟩
                  simp only [emb, hwV, ↓reduceDIte] at hw; subst hw; exact hu ▸ hwt⟩))
          rw [← hemb_v]
          refine interior_link_of_map hK hcover h3 emb
            (fun x y hx hy h ↦ by
              have hxV := hlkV x hx; have hyV := hlkV y hy
              simp only [emb, hxV, hyV, ↓reduceDIte, Subtype.mk.injEq] at h; exact h)
            fun σ ↦ ⟨?_, ?_⟩
          · rintro ⟨hσFA, hvσ⟩; rw [hemb_v] at hvσ
            rcases Finset.mem_insert.mp hσFA with rfl | hs'
            · exact (hvnot (by
                have := Finset.mem_image_of_mem Subtype.val hvσ; rwa [habc_img] at this)).elim
            · obtain ⟨tc, -, rfl⟩ := Finset.mem_image.mp hs'
              exact ⟨tc, (Finset.mem_filter.mp hvσ).2, hlift_emb tc (Finset.mem_filter.mp hvσ).2⟩
          · rintro ⟨tc, hvtc, rfl⟩; rw [← hlift_emb tc hvtc, hemb_v]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem liftT
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_v tc hvtc⟩)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvtc⟩⟩
  refine ⟨KA, isClosedSurfaceTriangulation_iff.mpr
      ⟨isSurfaceTriangulation_iff.mpr ⟨inferInstance, hconn, fun v ↦ Or.inl (hlinks v)⟩,
       fun v ↦ isInteriorVertex_iff.mpr (hlinks v)⟩,
    haV, hbV, hcV, fun t htA v hvt ↦ ⟨t, htA, hvt⟩, fun σ ↦ ?_, ?_⟩
  · rw [mem_ofTriangles_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨s, hsFA, hsub⟩ ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hsFA with rfl | hs'
      · exact Or.inl ((Finset.image_subset_image hsub).trans habc_img.le)
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs'
        have htA := (Finset.mem_filter.mp ht).2
        exact Or.inr ⟨t, htA, (Finset.image_subset_image hsub).trans (hlift_img t htA).le⟩
    · rintro (hsub | ⟨t, htA, hsub⟩)
      · refine ⟨abcV, Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
        have hx' : x.val ∈ ({a, b, c} : Finset ι) := hsub (Finset.mem_image_of_mem Subtype.val hx)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with h | h | h
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
        · exact Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h)))
      · exact ⟨liftT t, Finset.mem_insert_of_mem (Finset.mem_image_of_mem liftT
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htA⟩)), fun x hx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_image_of_mem Subtype.val hx)⟩⟩
  · rw [ofTriangles_faceCount_two hcover h3, Finset.card_insert_of_notMem habc_not,
      Finset.card_image_of_injOn hlift_inj, ← Set.ncard_coe_finset]
    congr 2; ext t
    simp only [Afin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-- Cutting a closed surface triangulation along a separating nonfacial triangle `{a, b, c}`
splits it into two strictly smaller closed surface triangulations `KA` and `KB` on subsets
`VA, VB ⊆ ι` meeting along `{a, b, c}`, satisfying `KA.eulerChar + KB.eulerChar = K.eulerChar + 2`
and inheriting nonfacial-triangle-free edges from `VA \ {a, b, c}` and `VB \ {a, b, c}`. -/
theorem IsClosedSurfaceTriangulation.exists_separating_decomp [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) {a b c : ι}
    (hnf : K.IsNonfacialTriangle a b c) (hdisc : ¬ (cutDualGraph K a b c).Connected) :
    ∃ (VA VB : Set ι) (KA : AbstractSimplicialComplex VA) (KB : AbstractSimplicialComplex VB),
      KA.IsClosedSurfaceTriangulation ∧ KB.IsClosedSurfaceTriangulation ∧
      a ∈ VA ∧ b ∈ VA ∧ c ∈ VA ∧ a ∈ VB ∧ b ∈ VB ∧ c ∈ VB ∧
      VA ∪ VB = Set.univ ∧ VA ∩ VB = {a, b, c} ∧
      Nat.card VA < Nat.card ι ∧ Nat.card VB < Nat.card ι ∧
      KA.eulerChar + KB.eulerChar = K.eulerChar + 2 ∧
      (∀ t : Finset ι, t ∈ K → t.card = 3 → (∀ v ∈ t, v ∈ VA) ∨ (∀ v ∈ t, v ∈ VB)) ∧
      (∀ σ : Finset VA, σ ∈ KA ↔ σ.Nonempty ∧
        (σ.image Subtype.val ⊆ {a, b, c} ∨
          ∃ t : Finset ι, t ∈ K ∧ t.card = 3 ∧ σ.image Subtype.val ⊆ t ∧ ∀ v ∈ t, v ∈ VA)) ∧
      (∀ σ : Finset VB, σ ∈ KB ↔ σ.Nonempty ∧
        (σ.image Subtype.val ⊆ {a, b, c} ∨
          ∃ t : Finset ι, t ∈ K ∧ t.card = 3 ∧ σ.image Subtype.val ⊆ t ∧ ∀ v ∈ t, v ∈ VB)) ∧
      (∀ (x y : VA), x.val ∉ ({a, b, c} : Finset ι) → KA.oneSkeleton.Adj x y →
        ¬ KA.InNonfacialTriangle x y →
          K.oneSkeleton.Adj x.val y.val ∧ ¬ K.InNonfacialTriangle x.val y.val) ∧
      (∀ (x y : VB), x.val ∉ ({a, b, c} : Finset ι) → KB.oneSkeleton.Adj x y →
        ¬ KB.InNonfacialTriangle x y →
          K.oneSkeleton.Adj x.val y.val ∧ ¬ K.InNonfacialTriangle x.val y.val) := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  have hfinK : K.faces.Finite := hK.isSurfaceTriangulation.finite_faces
  let Tri := {t : Finset ι // t ∈ K ∧ t.card = 3}
  have _ : Finite Tri := (hfinK.subset (t := {t | t ∈ K ∧ t.card = 3}) fun _ h ↦ h.1).to_subtype
  obtain ⟨hab, hbc, hac, -, -, -, hnot_abc⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
  obtain ⟨-, -, -, ⟨t₀, t₁, ht₀_sub, ht₁_sub, hne01, -, -, hab_all⟩, -, -⟩ :=
    hK.exists_nonfacialTriangle_halfStar hnf
  have hnot_reach : ¬ (cutDualGraph K a b c).Reachable t₀ t₁ := fun hr ↦
    hdisc (@SimpleGraph.Connected.mk _ _ (fun s₁ s₂ ↦ by
      rcases cutDual_at_most_two_components hK hnf ht₀_sub ht₁_sub hne01 s₁ with h1 | h1 <;>
      rcases cutDual_at_most_two_components hK hnf ht₀_sub ht₁_sub hne01 s₂ with h2 | h2 <;>
      first | exact h1.symm.trans h2 | exact h1.symm.trans (hr.trans h2) |
        exact h1.symm.trans (hr.symm.trans h2)) ⟨t₀⟩)
  have hsep0 : ∀ s : Tri, ({a, b} : Finset ι) ⊆ s.val → s ≠ t₀ →
      ¬ (cutDualGraph K a b c).Reachable t₀ s := fun s hs hne ↦ by
    rcases hab_all s hs with rfl | rfl; · exact (hne rfl).elim
    · exact hnot_reach
  have hsep1 : ∀ s : Tri, ({a, b} : Finset ι) ⊆ s.val → s ≠ t₁ →
      ¬ (cutDualGraph K a b c).Reachable t₁ s := fun s hs hne ↦ by
    rcases hab_all s hs with rfl | rfl; · exact fun hr ↦ hnot_reach hr.symm
    · exact (hne rfl).elim
  obtain ⟨KA, hKA, haA, hbA, hcA, hsubA, hmemA, hf2A⟩ :=
    build_separating_half hK hnf t₀ ht₀_sub hsep0
  obtain ⟨KB, hKB, haB, hbB, hcB, hsubB, hmemB, hf2B⟩ :=
    build_separating_half hK hnf t₁ ht₁_sub hsep1
  let A : Set Tri := {t | (cutDualGraph K a b c).Reachable t₀ t}
  let B : Set Tri := {t | (cutDualGraph K a b c).Reachable t₁ t}
  let VA : Set ι := {v | ∃ t, t ∈ A ∧ v ∈ t.val}
  let VB : Set ι := {v | ∃ t, t ∈ B ∧ v ∈ t.val}
  have hAB_univ : A ∪ B = Set.univ := Set.eq_univ_of_forall fun t ↦
    cutDual_at_most_two_components hK hnf ht₀_sub ht₁_sub hne01 t
  have hV_univ : VA ∪ VB = Set.univ := Set.eq_univ_of_forall fun v ↦ by
    obtain ⟨t, htK, hvt, htc⟩ :=
      hK.isSurfaceTriangulation.isPure_two.exists_coface (K.singleton_mem v)
    exact (cutDual_at_most_two_components hK hnf ht₀_sub ht₁_sub hne01 ⟨t, htK, htc⟩).imp
      (fun h ↦ ⟨⟨t, htK, htc⟩, h, hvt (by simp)⟩) (fun h ↦ ⟨⟨t, htK, htc⟩, h, hvt (by simp)⟩)
  have hV_inter : VA ∩ VB = {a, b, c} := Set.Subset.antisymm
    (fun v ⟨⟨s₁, hs₁, hv1⟩, ⟨s₂, hs₂, hv2⟩⟩ ↦ by_contra fun hnot ↦ hnot_reach
      (hs₁.trans ((hK.cutDualGraph_reachable_of_not_mem (by simpa using hnot) hv1 hv2).trans
        hs₂.symm)))
    (fun v hv ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
  have hcard_lt : ∀ (s_other : Tri) (VS VO : Set ι), ({a, b} : Finset ι) ⊆ s_other.val →
      (∀ v ∈ s_other.val, v ∈ VO) → VS ∩ VO = {a, b, c} → Nat.card VS < Nat.card ι := by
    intro s_other VS VO hsub hall hinter
    obtain ⟨w, hwa, hwb, hseq⟩ := exists_third_of_card_three hab hsub s_other.property.2
    have hwc : w ≠ c := fun h ↦ hnot_abc (by rw [← h, hseq]; exact s_other.property.1)
    have hwnot : w ∉ VS := fun hm ↦ by
      have : w ∈ ({a, b, c} : Set ι) := hinter ▸ ⟨hm, hall w (hseq ▸ by simp)⟩
      simp [hwa, hwb, hwc] at this
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦ hwnot (h ▸ Set.mem_univ w))
      Set.finite_univ
  have hf0_sum : Nat.card VA + Nat.card VB = Nat.card ι + 3 := by
    have hu := Set.ncard_union_add_ncard_inter VA VB (Set.toFinite VA) (Set.toFinite VB)
    rw [hV_univ, hV_inter, Set.ncard_univ, Set.ncard_insert_of_notMem (by simp [hab, hac]),
      Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton] at hu
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact hu.symm
  have hf2_sum : KA.faceCount 2 + KB.faceCount 2 = K.faceCount 2 + 2 := by
    have hu := Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1 h2 ↦
        hnot_reach (SimpleGraph.Reachable.trans h1 (SimpleGraph.Reachable.symm h2)))
      (Set.toFinite A) (Set.toFinite B)
    rw [hAB_univ, Set.ncard_univ] at hu
    have hK2 : K.faceCount 2 = Nat.card Tri := by
      rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, Set.ncard_ofPred]; rfl
    change KA.faceCount 2 = A.ncard + 1 at hf2A; change KB.faceCount 2 = B.ncard + 1 at hf2B; omega
  have heuler : KA.eulerChar + KB.eulerChar = K.eulerChar + 2 := by
    have eA := hKA.faceCount_two_eq; rw [faceCount_zero_eq_natCard KA] at eA
    have eB := hKB.faceCount_two_eq; rw [faceCount_zero_eq_natCard KB] at eB
    have eK := hK.faceCount_two_eq; rw [faceCount_zero_eq_natCard K] at eK
    change (KA.faceCount 2 : ℤ) = 2 * (Nat.card VA : ℤ) - 2 * KA.eulerChar at eA
    change (KB.faceCount 2 : ℤ) = 2 * (Nat.card VB : ℤ) - 2 * KB.eulerChar at eB; omega
  have htri_in_side : ∀ (S₁ S₂ : Set Tri) (V₁ : Set ι), S₁ ∪ S₂ = Set.univ →
      (∀ t ∈ S₂, ∀ v ∈ t.val, v ∈ V₁ → v ∈ ({a, b, c} : Set ι)) →
      ∀ t : Tri, (∀ v ∈ t.val, v ∈ V₁) → t ∈ S₁ := fun S₁ S₂ V₁ hunion hinter t hall ↦ by
    by_contra hnot
    have ht2 : t ∈ S₂ := (Set.mem_union _ _ _).mp (hunion ▸ Set.mem_univ t) |>.resolve_left hnot
    have hsub_abc : t.val ⊆ ({a, b, c} : Finset ι) := fun v hv ↦ by
      simpa using hinter t ht2 v hv (hall v hv)
    exact hnot_abc ((Finset.eq_of_subset_of_card_le hsub_abc
      (by rw [t.property.2, card_triple hab hac hbc])) ▸ t.property.1)
  have htri_in_A := htri_in_side A B VA hAB_univ fun t htB v hv hvA ↦ hV_inter ▸ ⟨hvA, ⟨t, htB, hv⟩⟩
  have htri_in_B := htri_in_side B A VB (Set.union_comm A B ▸ hAB_univ)
    fun t htA v hv hvB ↦ hV_inter ▸ ⟨⟨t, htA, hv⟩, hvB⟩
  have hcable_inh : ∀ (t_root : Tri) (C : Set Tri) (VC : Set ι)
      (KC : AbstractSimplicialComplex VC),
      C = {t | (cutDualGraph K a b c).Reachable t_root t} → VC = {v | ∃ t, t ∈ C ∧ v ∈ t.val} →
      (∀ σ : Finset VC, σ ∈ KC ↔ σ.Nonempty ∧
        (σ.image Subtype.val ⊆ {a, b, c} ∨ ∃ t, t ∈ C ∧ σ.image Subtype.val ⊆ t.val)) →
      ∀ (x y : VC), x.val ∉ ({a, b, c} : Finset ι) → KC.oneSkeleton.Adj x y →
        ¬ KC.InNonfacialTriangle x y →
          K.oneSkeleton.Adj x.val y.val ∧ ¬ K.InNonfacialTriangle x.val y.val := by
    intro t_root C VC KC hC hVC hmemC x y hxnot hxy hnot_nfC; subst hC hVC
    obtain ⟨hxy_ne, hxy_mem⟩ := oneSkeleton_adj.mp hxy
    have hxy_K : K.oneSkeleton.Adj x.val y.val :=
      (((hmemC {x, y}).mp hxy_mem).2).elim (fun hsub ↦ (hxnot (hsub (by simp))).elim)
        fun ⟨t, _, hsub⟩ ↦ oneSkeleton_adj.mpr ⟨Subtype.val_injective.ne hxy_ne,
          (K.isRelLowerSet_faces t.property.1).2 (by simpa [Finset.image_insert] using hsub)
            (Finset.insert_nonempty _ _)⟩
    refine ⟨hxy_K, fun hnfK ↦ hnot_nfC ?_⟩
    obtain ⟨z, hnf_xyz⟩ := inNonfacialTriangle_iff.mp hnfK
    obtain ⟨-, hyz, hxz, -, hyzK, hxzK, hnotK⟩ := isNonfacialTriangle_iff_not_mem.mp hnf_xyz
    have hx_all : ∀ t : Tri, x.val ∈ t.val → (cutDualGraph K a b c).Reachable t_root t := by
      obtain ⟨tx, htxC, hxtx⟩ := x.property
      exact fun t hxt ↦ htxC.trans (hK.cutDualGraph_reachable_of_not_mem hxnot hxtx hxt)
    obtain ⟨txz, htxzK, htxz_sub, htxz_c⟩ :=
      hK.isSurfaceTriangulation.isPure_two.exists_coface (oneSkeleton_adj.mp hxzK).2
    have htxzC := hx_all ⟨txz, htxzK, htxz_c⟩ (htxz_sub (by simp))
    let zV : {v | ∃ t, (cutDualGraph K a b c).Reachable t_root t ∧ v ∈ t.val} :=
      ⟨z, ⟨⟨txz, htxzK, htxz_c⟩, htxzC, htxz_sub (by simp)⟩⟩
    have hxzC : KC.oneSkeleton.Adj x zV := oneSkeleton_adj.mpr
      ⟨fun h ↦ hxz (congrArg Subtype.val h), (hmemC {x, zV}).mpr
        ⟨Finset.insert_nonempty _ _, Or.inr ⟨⟨txz, htxzK, htxz_c⟩, htxzC,
          by simpa [Finset.image_insert] using htxz_sub⟩⟩⟩
    have hyzC : KC.oneSkeleton.Adj y zV := by
      refine oneSkeleton_adj.mpr ⟨fun h ↦ hyz (congrArg Subtype.val h), (hmemC {y, zV}).mpr
        ⟨Finset.insert_nonempty _ _, ?_⟩⟩
      by_cases hyz_abc : y.val ∈ ({a, b, c} : Finset ι) ∧ z ∈ ({a, b, c} : Finset ι)
      · exact Or.inl (by
          simp [Finset.image_insert, Finset.insert_subset_iff, zV, hyz_abc.1, hyz_abc.2])
      · obtain ⟨tyz, htyzK, htyz_sub, htyz_c⟩ :=
          hK.isSurfaceTriangulation.isPure_two.exists_coface (oneSkeleton_adj.mp hyzK).2
        have htyzC : (cutDualGraph K a b c).Reachable t_root ⟨tyz, htyzK, htyz_c⟩ := by
          by_cases hy_not : y.val ∉ ({a, b, c} : Finset ι)
          · obtain ⟨ty, htyC, hyty⟩ := y.property
            exact htyC.trans (hK.cutDualGraph_reachable_of_not_mem hy_not hyty (htyz_sub (by simp)))
          · exact htxzC.trans (hK.cutDualGraph_reachable_of_not_mem
              (fun hz ↦ hyz_abc ⟨not_not.mp hy_not, hz⟩) (htxz_sub (by simp)) (htyz_sub (by simp)))
        exact Or.inr ⟨⟨tyz, htyzK, htyz_c⟩, htyzC, by simpa [Finset.image_insert] using htyz_sub⟩
    refine inNonfacialTriangle_iff.mpr ⟨zV, isNonfacialTriangle_iff_not_mem.mpr
      ⟨hxy_ne, fun h ↦ hyz (congrArg Subtype.val h), fun h ↦ hxz (congrArg Subtype.val h),
        hxy, hyzC, hxzC, fun hmem ↦ (((hmemC {x, y, zV}).mp hmem).2).elim
          (fun hsub ↦ hxnot (hsub (by simp))) fun ⟨t, _, hsub⟩ ↦
            hnotK ((K.isRelLowerSet_faces t.property.1).2
                (by simpa [Finset.image_insert] using hsub)
              (Finset.insert_nonempty _ _))⟩⟩
  refine ⟨VA, VB, KA, KB, hKA, hKB, haA, hbA, hcA, haB, hbB, hcB, hV_univ, hV_inter,
    hcard_lt t₁ VA VB ht₁_sub (hsubB t₁ (SimpleGraph.Reachable.refl t₁)) hV_inter,
    hcard_lt t₀ VB VA ht₀_sub (hsubA t₀ (SimpleGraph.Reachable.refl t₀))
      (Set.inter_comm VB VA ▸ hV_inter), heuler,
    fun t htK htc ↦ (cutDual_at_most_two_components hK hnf ht₀_sub ht₁_sub hne01
      ⟨t, htK, htc⟩).imp (hsubA _) (hsubB _),
    fun σ ↦ (hmemA σ).trans (and_congr_right fun _ ↦ or_congr_right
      ⟨fun ⟨t, htA, hsub⟩ ↦ ⟨t.val, t.property.1, t.property.2, hsub, hsubA t htA⟩,
       fun ⟨t, htK, htc, hsub, hall⟩ ↦ ⟨⟨t, htK, htc⟩, htri_in_A ⟨t, htK, htc⟩ hall, hsub⟩⟩),
    fun σ ↦ (hmemB σ).trans (and_congr_right fun _ ↦ or_congr_right
      ⟨fun ⟨t, htB, hsub⟩ ↦ ⟨t.val, t.property.1, t.property.2, hsub, hsubB t htB⟩,
       fun ⟨t, htK, htc, hsub, hall⟩ ↦ ⟨⟨t, htK, htc⟩, htri_in_B ⟨t, htK, htc⟩ hall, hsub⟩⟩),
    hcable_inh t₀ A VA KA rfl rfl hmemA, hcable_inh t₁ B VB KB rfl rfl hmemB⟩

/-! ### 3. Non-separating $3$-cycle dichotomy (double cap vs.\ coned pinch) -/

/-- Projection from the pinched vertex type `ι ⊕ Fin 4` to `Option ι`, sending `Sum.inl v` to
`some v`, the three split copies `Sum.inr 0, 1, 2` to `some a, some b, some c`, and the cone apex
`Sum.inr 3` to `none`. -/
@[expose] def pinchProj (a b c : ι) : ι ⊕ Fin 4 → Option ι
  | Sum.inl v => some v
  | Sum.inr 0 => some a
  | Sum.inr 1 => some b
  | Sum.inr 2 => some c
  | Sum.inr 3 => none

theorem pinchProj_def (a b c : ι) (x : ι ⊕ Fin 4) :
    pinchProj a b c x = match x with
      | Sum.inl v => some v
      | Sum.inr 0 => some a
      | Sum.inr 1 => some b
      | Sum.inr 2 => some c
      | Sum.inr 3 => none := rfl

@[simp, grind =] theorem pinchProj_inl (a b c v : ι) : pinchProj a b c (Sum.inl v) = some v := rfl

@[simp, grind =] theorem pinchProj_inr_zero (a b c : ι) :
    pinchProj a b c (Sum.inr 0) = some a := rfl

@[simp, grind =] theorem pinchProj_inr_one (a b c : ι) : pinchProj a b c (Sum.inr 1) = some b := rfl

@[simp, grind =] theorem pinchProj_inr_two (a b c : ι) : pinchProj a b c (Sum.inr 2) = some c := rfl

@[simp, grind =] theorem pinchProj_inr_three (a b c : ι) : pinchProj a b c (Sum.inr 3) = none := rfl

/-- Cutting a closed surface triangulation along a non-separating nonfacial triangle `{a, b, c}`
yields either $\chi(K) \le 0$ (when the cut collar is $2$-sided, admitting two triangular caps) or
a closed surface triangulation `S` on `ι ⊕ Fin 4` with `S.eulerChar = K.eulerChar + 1` (when the
cut collar is $1$-sided, obtained by coning off the boundary $6$-cycle at `Sum.inr 3`), together
with a triangle lift preserving `pinchProj a b c` and non-cut shared edges. -/
theorem IsClosedSurfaceTriangulation.exists_cap2_or_pinch_of_connected [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) {a b c : ι}
    (hnf : K.IsNonfacialTriangle a b c) (hconn : (cutDualGraph K a b c).Connected) :
    K.eulerChar ≤ 0 ∨
      ∃ (S : AbstractSimplicialComplex (ι ⊕ Fin 4))
        (lift : {t : Finset ι // t ∈ K ∧ t.card = 3} →
          {s : Finset (ι ⊕ Fin 4) // s ∈ S ∧ s.card = 3}),
        S.IsClosedSurfaceTriangulation ∧
        S.eulerChar = K.eulerChar + 1 ∧
        (∀ t, (lift t).val.image (pinchProj a b c) = t.val.image some) ∧
        (∀ t v, v ∈ t.val → v ∉ ({a, b, c} : Finset ι) → Sum.inl v ∈ (lift t).val) ∧
        (∀ s : {s : Finset (ι ⊕ Fin 4) // s ∈ S ∧ s.card = 3},
          Sum.inr 3 ∈ s.val ∨ ∃ t, s = lift t) ∧
        (∀ u : ι ⊕ Fin 4,
          pinchProj a b c u ∈ ({some a, some b, some c} : Finset (Option ι)) →
          ∃ s : {s : Finset (ι ⊕ Fin 4) // s ∈ S ∧ s.card = 3}, Sum.inr 3 ∈ s.val ∧ u ∈ s.val) ∧
        (∀ s : {s : Finset (ι ⊕ Fin 4) // s ∈ S ∧ s.card = 3}, Sum.inr 3 ∈ s.val →
          ∀ v : ι, v ∉ ({a, b, c} : Finset ι) → Sum.inl v ∉ s.val) ∧
        (∀ t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3},
          (t₁.val ∩ t₂.val).card = 2 → ¬ (t₁.val ∩ t₂.val ⊆ ({a, b, c} : Finset ι)) →
          ((lift t₁).val ∩ (lift t₂).val).card = 2 ∧
            ((lift t₁).val ∩ (lift t₂).val).image (pinchProj a b c) =
              (t₁.val ∩ t₂.val).image some) := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  have hfinK : K.faces.Finite := hK.isSurfaceTriangulation.finite_faces
  let Tri := {t : Finset ι // t ∈ K ∧ t.card = 3}
  have _ : Finite Tri := (hfinK.subset (t := {t | t ∈ K ∧ t.card = 3}) fun _ h ↦ h.1).to_subtype
  let _ := Fintype.ofFinite Tri
  obtain ⟨hab, hbc, hac, -, -, -, hnot_abc⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
  obtain ⟨sa, -, ha_sh, ⟨tab0, tab1, hab0, hab1, hab_ne, hab0_s, hab1_s, hab_all⟩,
    ⟨tac0, tac1, hac0, hac1, hac_ne, hac0_s, hac1_s, hac_all⟩, ha_wh⟩ :=
    hK.exists_nonfacialTriangle_halfStar hnf
  obtain ⟨sb, -, hb_sh, ⟨tba0, tba1, hba0, hba1, -, hba0_s, hba1_s, hba_all⟩,
    ⟨tbc0, tbc1, hbc0, hbc1, hbc_ne, hbc0_s, hbc1_s, hbc_all⟩, hb_wh⟩ :=
    hK.exists_nonfacialTriangle_halfStar (isNonfacialTriangle_perm_bac hnf)
  obtain ⟨sc, -, hc_sh, ⟨tca0, tca1, hca0, hca1, -, hca0_s, hca1_s, hca_all⟩,
    ⟨tcb0, tcb1, hcb0, hcb1, -, hcb0_s, hcb1_s, hcb_all⟩, hc_wh⟩ :=
    hK.exists_nonfacialTriangle_halfStar (isNonfacialTriangle_perm_cab hnf)
  let tab : Bool → Tri := fun s ↦ if s then tab1 else tab0
  let tac : Bool → Tri := fun s ↦ if s then tac1 else tac0
  let tbc : Bool → Tri := fun s ↦ if s then tbc1 else tbc0
  let fb : Bool → Bool := fun s ↦ sb (tab s)
  let fc : Bool → Bool := fun s ↦ sc (tac s)
  let fbc : Bool → Bool := fun s ↦ sc (tbc s)
  have hfb_flip : fb true = !fb false := side_flip_of_pair hab0 hab1 hab_ne hba0_s hba1_s hba_all
  have hfc_flip : fc true = !fc false := side_flip_of_pair hac0 hac1 hac_ne hca0_s hca1_s hca_all
  have hfbc_flip : fbc true = !fbc false := side_flip_of_pair hbc0 hbc1 hbc_ne hcb0_s hcb1_s hcb_all
  have hfb_inj := bool_flip_inj hfb_flip; have hfc_inj := bool_flip_inj hfc_flip
  have hfbc_inj := bool_flip_inj hfbc_flip
  have hfb_eq : ∀ t : Tri, a ∈ t.val → b ∈ t.val → sb t = fb (sa t) := fun t ha hb ↦ by
    rcases hab_all t (by simp [Finset.insert_subset_iff, ha, hb]) with rfl | rfl <;>
      simp [fb, tab, hab0_s, hab1_s]
  have hfc_eq : ∀ t : Tri, a ∈ t.val → c ∈ t.val → sc t = fc (sa t) := fun t ha hc ↦ by
    rcases hac_all t (by simp [Finset.insert_subset_iff, ha, hc]) with rfl | rfl <;>
      simp [fc, tac, hac0_s, hac1_s]
  have hfbc_eq : ∀ t : Tri, b ∈ t.val → c ∈ t.val → sc t = fbc (sb t) := fun t hb hc ↦ by
    rcases hbc_all t (by simp [Finset.insert_subset_iff, hb, hc]) with rfl | rfl <;>
      simp [fbc, tbc, hbc0_s, hbc1_s]
  let aCopy : Bool → ι ⊕ Fin 4 := fun s ↦ if s then Sum.inr 0 else Sum.inl a
  let bCopy : Bool → ι ⊕ Fin 4 := fun s ↦ if s then Sum.inr 1 else Sum.inl b
  let cCopy : Bool → ι ⊕ Fin 4 := fun s ↦ if s then Sum.inr 2 else Sum.inl c
  let apex : ι ⊕ Fin 4 := Sum.inr 3
  let liftV : Tri → ι → ι ⊕ Fin 4 := fun t v ↦
    if v = a then aCopy (sa t) else if v = b then bCopy (sb t)
    else if v = c then cCopy (sc t) else Sum.inl v
  let liftT : Tri → Finset (ι ⊕ Fin 4) := fun t ↦ t.val.image (liftV t)
  have hproj_a : ∀ s, pinchProj a b c (aCopy s) = some a := fun s ↦ by cases s <;> rfl
  have hproj_b : ∀ s, pinchProj a b c (bCopy s) = some b := fun s ↦ by cases s <;> rfl
  have hproj_c : ∀ s, pinchProj a b c (cCopy s) = some c := fun s ↦ by cases s <;> rfl
  have hproj_liftV : ∀ t v, pinchProj a b c (liftV t v) = some v := fun t v ↦ by
    simp only [liftV]; split_ifs with h1 h2 h3 <;>
      [rw [h1, hproj_a]; rw [h2, hproj_b]; rw [h3, hproj_c]; rfl]
  have hliftV_inj : ∀ t, Function.Injective (liftV t) := fun t u v h ↦
    Option.some_injective ι ((hproj_liftV t u).symm.trans ((congrArg (pinchProj a b c) h).trans
      (hproj_liftV t v)))
  have hproj_liftT : ∀ t, (liftT t).image (pinchProj a b c) = t.val.image some := fun t ↦ by
    rw [Finset.image_image]; exact Finset.image_congr fun v _ ↦ hproj_liftV t v
  have hliftT_card : ∀ t, (liftT t).card = 3 := fun t ↦ by
    rw [Finset.card_image_of_injective _ (hliftV_inj t), t.property.2]
  have hliftT_inj : Function.Injective liftT := fun t₁ t₂ h ↦ Subtype.ext
    (Finset.image_injective (Option.some_injective ι)
      ((hproj_liftT t₁).symm.trans ((congrArg (Finset.image (pinchProj a b c)) h).trans
        (hproj_liftT t₂))))
  have hapex_not : ∀ t, apex ∉ liftT t := fun t hm ↦ by
    have h1 := Finset.mem_image_of_mem (pinchProj a b c) hm
    rw [hproj_liftT] at h1; obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h1; simp [apex] at hv
  have hliftT_ne_abc : ∀ (t : Tri) (x y z : ι ⊕ Fin 4),
      pinchProj a b c x = some a → pinchProj a b c y = some b → pinchProj a b c z = some c →
      liftT t ≠ {x, y, z} := fun t x y z hx hy hz heq ↦ by
    have h1 := congrArg (Finset.image (pinchProj a b c)) heq
    rw [hproj_liftT] at h1
    simp only [Finset.image_insert, Finset.image_singleton, hx, hy, hz] at h1
    exact hnot_abc ((show t.val = {a, b, c} from Finset.image_injective (Option.some_injective ι)
      (by simpa [Finset.image_insert] using h1)) ▸ t.property.1)
  have hliftT_inl : ∀ t v, v ∈ t.val → v ∉ ({a, b, c} : Finset ι) → Sum.inl v ∈ liftT t :=
    fun t v hv hnot ↦ Finset.mem_image.mpr ⟨v, hv, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [liftV, hnot.1, hnot.2.1, hnot.2.2]⟩
  have hcopy_mem : ∀ {x : ι} {copy : Bool → ι ⊕ Fin 4} (side : Tri → Bool),
      (∀ s, pinchProj a b c (copy s) = some x) → Function.Injective copy →
      (∀ t : Tri, liftV t x = copy (side t)) →
      ∀ s (t : Tri), copy s ∈ liftT t ↔ x ∈ t.val ∧ side t = s := by
    intro x copy side hproj hcinj hlv s t
    refine ⟨fun hm ↦ ?_, fun ⟨hx, hs⟩ ↦ hs ▸ Finset.mem_image.mpr ⟨x, hx, hlv t⟩⟩
    obtain ⟨v, hvt, hv⟩ := Finset.mem_image.mp hm
    have hvx : v = x := Option.some_injective ι
      ((hproj_liftV t v).symm.trans ((congrArg (pinchProj a b c) hv).trans (hproj s)))
    subst hvx; rw [hlv t] at hv; exact ⟨hvt, hcinj hv⟩
  have ha_mem := hcopy_mem sa hproj_a
    (fun s₁ s₂ h ↦ by cases s₁ <;> cases s₂ <;> simp [aCopy] at h ⊢) (fun t ↦ by simp [liftV])
  have hb_mem := hcopy_mem sb hproj_b
    (fun s₁ s₂ h ↦ by cases s₁ <;> cases s₂ <;> simp [bCopy] at h ⊢)
    (fun t ↦ by simp [liftV, hab.symm])
  have hc_mem := hcopy_mem sc hproj_c
    (fun s₁ s₂ h ↦ by cases s₁ <;> cases s₂ <;> simp [cCopy] at h ⊢)
    (fun t ↦ by simp [liftV, hac.symm, hbc.symm])
  have hcov_of_apex : ∀ (extra : Finset (Finset (ι ⊕ Fin 4))), (∃ s ∈ extra, apex ∈ s) →
      ∀ u : ι ⊕ Fin 4, ∃ s ∈ Finset.univ.image liftT ∪ extra, u ∈ s :=
    fun extra ⟨s0, hs0, ha0⟩ u ↦ by
      by_cases hu : u = apex
      · exact ⟨s0, Finset.mem_union_right _ hs0, hu ▸ ha0⟩
      · have hex : ∃ t : Tri, u ∈ liftT t := by
          rcases u with v | i
          · by_cases hnot : v ∉ ({a, b, c} : Finset ι)
            · obtain ⟨t, htK, hvt, htc⟩ :=
                hK.isSurfaceTriangulation.isPure_two.exists_coface (K.singleton_mem v)
              exact ⟨⟨t, htK, htc⟩, hliftT_inl ⟨t, htK, htc⟩ v (hvt (by simp)) hnot⟩
            · rcases (show v = a ∨ v = b ∨ v = c by
                  simpa [Finset.mem_insert, Finset.mem_singleton] using not_not.mp hnot) with
                rfl | rfl | rfl
              · exact ⟨tab0, (ha_mem false tab0).mpr ⟨hab0 (by simp), hab0_s⟩⟩
              · exact ⟨tba0, (hb_mem false tba0).mpr ⟨hba0 (by simp), hba0_s⟩⟩
              · exact ⟨tca0, (hc_mem false tca0).mpr ⟨hca0 (by simp), hca0_s⟩⟩
          · fin_cases i
            · exact ⟨tab1, (ha_mem true tab1).mpr ⟨hab1 (by simp), hab1_s⟩⟩
            · exact ⟨tba1, (hb_mem true tba1).mpr ⟨hba1 (by simp), hba1_s⟩⟩
            · exact ⟨tca1, (hc_mem true tca1).mpr ⟨hca1 (by simp), hca1_s⟩⟩
            · exact (hu rfl).elim
        obtain ⟨t, ht⟩ := hex
        exact ⟨liftT t, Finset.mem_union_left _
          (Finset.mem_image_of_mem liftT (Finset.mem_univ t)), ht⟩
  have hliftV_shared : ∀ t₁ t₂ u v, u ∈ t₁.val → u ∈ t₂.val → v ∈ t₁.val → v ∈ t₂.val →
      u ∉ ({a, b, c} : Finset ι) → liftV t₁ v = liftV t₂ v :=
    fun t₁ t₂ u v hu1 hu2 hv1 hv2 hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp only [liftV]; split_ifs with h1 h2 h3
      · subst h1; exact congrArg aCopy (ha_sh t₁ t₂ u hv1 hv2 hu1 hu2 hnot.1 hnot.2.1 hnot.2.2)
      · subst h2; exact congrArg bCopy (hb_sh t₁ t₂ u hv1 hv2 hu1 hu2 hnot.2.1 hnot.1 hnot.2.2)
      · subst h3; exact congrArg cCopy (hc_sh t₁ t₂ u hv1 hv2 hu1 hu2 hnot.2.2 hnot.1 hnot.2.1)
      · rfl
  have hliftT_inter : ∀ t₁ t₂ : Tri, (t₁.val ∩ t₂.val).card = 2 →
      ¬ (t₁.val ∩ t₂.val ⊆ ({a, b, c} : Finset ι)) →
      (liftT t₁ ∩ liftT t₂).card = 2 ∧
        (liftT t₁ ∩ liftT t₂).image (pinchProj a b c) = (t₁.val ∩ t₂.val).image some := by
    intro t₁ t₂ hc hnot
    obtain ⟨u, hu_int, hu_not⟩ := Finset.not_subset.mp hnot
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu_int
    have heq : liftT t₁ ∩ liftT t₂ = (t₁.val ∩ t₂.val).image (liftV t₁) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_image, liftT]
      exact ⟨fun ⟨⟨v₁, hv₁, h1⟩, ⟨v₂, hv₂, h2⟩⟩ ↦
          ⟨v₁, ⟨hv₁, (Option.some_injective ι ((hproj_liftV t₁ v₁).symm.trans
            ((congrArg (pinchProj a b c) (h1.trans h2.symm)).trans (hproj_liftV t₂ v₂)))) ▸ hv₂⟩,
            h1⟩,
        fun ⟨v, ⟨hv1, hv2⟩, h1⟩ ↦ ⟨⟨v, hv1, h1⟩,
          ⟨v, hv2, (hliftV_shared t₁ t₂ u v hu1 hu2 hv1 hv2 hu_not).symm.trans h1⟩⟩⟩
    rw [heq, Finset.card_image_of_injective _ (hliftV_inj t₁), hc, Finset.image_image]
    exact ⟨rfl, Finset.image_congr fun v _ ↦ hproj_liftV t₁ v⟩
  have hoverlap_of_extra : ∀ (extra : Finset (Finset (ι ⊕ Fin 4))),
      (∀ e ∈ extra, ∃ t : Tri, (liftT t ∩ e).Nonempty) →
      ∀ s₁ ∈ (Finset.univ.image liftT ∪ extra), ∀ s₂ ∈ (Finset.univ.image liftT ∪ extra),
        Relation.ReflTransGen (fun x y : Finset (ι ⊕ Fin 4) ↦
          x ∈ (Finset.univ.image liftT ∪ extra) ∧ y ∈ (Finset.univ.image liftT ∪ extra) ∧
            (x ∩ y).Nonempty) s₁ s₂ := by
    intro extra hextra
    let F := Finset.univ.image liftT ∪ extra
    let R := fun x y : Finset (ι ⊕ Fin 4) ↦ x ∈ F ∧ y ∈ F ∧ (x ∩ y).Nonempty
    have hlift_R : ∀ t₁ t₂ : Tri, Relation.ReflTransGen R (liftT t₁) (liftT t₂) := fun t₁ t₂ ↦
      ((SimpleGraph.reachable_iff_reflTransGen t₁ t₂).mp (hconn t₁ t₂)).rec .refl
        fun _ hs ih ↦ by
          obtain ⟨u, hu_int, hu_not⟩ := Finset.not_subset.mp (cutDualGraph_adj.mp hs).2.2
          obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu_int
          have hmemF : ∀ t : Tri, liftT t ∈ F := fun t ↦
            Finset.mem_union_left _ (Finset.mem_image_of_mem liftT (Finset.mem_univ t))
          exact ih.tail ⟨hmemF _, hmemF _, ⟨Sum.inl u,
            Finset.mem_inter.mpr ⟨hliftT_inl _ u hu1 hu_not, hliftT_inl _ u hu2 hu_not⟩⟩⟩
    have hfrom : ∀ s ∈ F, Relation.ReflTransGen R (liftT tab0) s := fun s hs ↦
      (Finset.mem_union.mp hs).elim
        (fun hs' ↦ by obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs'; exact hlift_R tab0 t)
        fun hs' ↦ by
          obtain ⟨t, hne⟩ := hextra s hs'
          exact (hlift_R tab0 t).tail ⟨Finset.mem_union_left _
            (Finset.mem_image_of_mem liftT (Finset.mem_univ t)), Finset.mem_union_right _ hs', hne⟩
    exact fun s₁ hs₁ s₂ hs₂ ↦ (overlap_reflTransGen_symm (hfrom s₁ hs₁)).trans (hfrom s₂ hs₂)
  have hint_lk : ∀ (extra : Finset (Finset (ι ⊕ Fin 4)))
      (hcov : ∀ u : ι ⊕ Fin 4, ∃ s ∈ Finset.univ.image liftT ∪ extra, u ∈ s)
      (h3F : ∀ s ∈ Finset.univ.image liftT ∪ extra, s.card = 3)
      (v : ι) (hv : v ∉ ({a, b, c} : Finset ι)), (∀ s ∈ extra, Sum.inl v ∉ s) →
      ((ofTriangles (Finset.univ.image liftT ∪ extra) hcov).vertexLink
        (Sum.inl v)).IsLinkCycle := by
    intro extra hcov h3F v hv hne_ex
    let _ : DecidablePred (fun w : ι ↦ ∃ t : Tri, v ∈ t.val ∧ w ∈ t.val) := Classical.decPred _
    let σv : ι → ι ⊕ Fin 4 := fun w ↦
      if h : ∃ t : Tri, v ∈ t.val ∧ w ∈ t.val then liftV h.choose w else Sum.inl w
    have hproj_σv : ∀ w, pinchProj a b c (σv w) = some w := fun w ↦ by
      simp only [σv]; split_ifs <;> [exact hproj_liftV _ w; rfl]
    have hσv_v : σv v = Sum.inl v := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp only [σv]; split_ifs <;> simp [liftV, hv.1, hv.2.1, hv.2.2]
    have hlift_σv : ∀ t : Tri, v ∈ t.val → liftT t = t.val.image σv := fun t hvt ↦
      Finset.image_congr fun w hwt ↦ by
        have hex : ∃ t' : Tri, v ∈ t'.val ∧ w ∈ t'.val := ⟨t, hvt, hwt⟩
        simp only [σv, hex, ↓reduceDIte]
        exact hliftV_shared t hex.choose v w hvt hex.choose_spec.1 hwt hex.choose_spec.2 hv
    rw [← hσv_v]
    refine interior_link_of_map hK hcov h3F σv
      (fun w₁ w₂ _ _ h ↦ Option.some_injective ι
        ((hproj_σv w₁).symm.trans ((congrArg (pinchProj a b c) h).trans (hproj_σv w₂))))
      fun s ↦ ⟨fun ⟨hsF, hvin⟩ ↦ (Finset.mem_union.mp hsF).elim (fun hs' ↦ by
        rw [hσv_v] at hvin; obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs'
        have hm := Finset.mem_image_of_mem (pinchProj a b c) hvin; rw [hproj_liftT] at hm
        obtain ⟨w, hwt, hw⟩ := Finset.mem_image.mp hm
        have hvt : v ∈ t.val := (Option.some_injective ι hw) ▸ hwt
        exact ⟨t, hvt, hlift_σv t hvt⟩)
        (fun hs' ↦ (hne_ex s hs' (hσv_v ▸ hvin)).elim),
      fun ⟨t, hvt, hs⟩ ↦ hs ▸ hlift_σv t hvt ▸ ⟨Finset.mem_union_left _
        (Finset.mem_image_of_mem liftT (Finset.mem_univ t)), hσv_v ▸ hliftT_inl t v hvt hv⟩⟩
  have hcorner_lift : ∀ {x y z : ι} (side : Tri → Bool) (s : Bool)
      (hwh : ∃ (r : ℕ) (hr : 3 ≤ r) (φ : Fin r → ι),
        Function.Injective φ ∧ (∀ i, φ i ≠ x) ∧
        ({φ ⟨0, by omega⟩, φ ⟨r - 1, by omega⟩} : Finset ι) = {y, z} ∧
        ∀ t : Finset ι,
          ((∃ tc : Tri, t = tc.val ∧ x ∈ tc.val ∧ side tc = s) ∨ t = {x, y, z}) ↔
          ∃ i : Fin r, t = {x, φ i, φ (cycNext (by omega) i)})
      (hperm : ({x, y, z} : Finset ι) = {a, b, c}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (xC yC zC : ι ⊕ Fin 4),
      (∀ t : Tri, x ∈ t.val → side t = s → liftV t x = xC) →
      (∀ t : Tri, x ∈ t.val → y ∈ t.val → side t = s → liftV t y = yC) →
      (∀ t : Tri, x ∈ t.val → z ∈ t.val → side t = s → liftV t z = zC) →
      pinchProj a b c xC = some x → pinchProj a b c yC = some y → pinchProj a b c zC = some z →
      (∀ t : Tri, xC ∈ liftT t ↔ x ∈ t.val ∧ side t = s) →
      ∃ (r : ℕ) (hr : 3 ≤ r) (φ : Fin r → ι ⊕ Fin 4),
        Function.Injective φ ∧ (∀ i, φ i ≠ xC) ∧ (∀ i, φ i ≠ apex) ∧
        ({φ ⟨0, by omega⟩, φ ⟨r - 1, by omega⟩} : Finset (ι ⊕ Fin 4)) = {yC, zC} ∧
        (∀ σ : Finset (ι ⊕ Fin 4),
          ((∃ t : Tri, σ = liftT t ∧ xC ∈ σ) ∨ σ = {xC, yC, zC}) ↔
          ∃ i : Fin r, σ = {xC, φ i, φ (cycNext (by omega) i)}) := by
    intro x y z side s ⟨r, hr, φ₀, hφ₀_inj, hφ₀_ne, hends, hwheel⟩ hperm hxy hxz hyz
      xC yC zC hxL hyL hzL hpx hpy hpz hmemx
    let ψ : ι → ι ⊕ Fin 4 := fun w ↦
      if w = x then xC else if w = y then yC else if w = z then zC else Sum.inl w
    have hproj_ψ : ∀ w, pinchProj a b c (ψ w) = some w := fun w ↦ by
      simp only [ψ]; split_ifs with h1 h2 h3 <;> [rw [h1, hpx]; rw [h2, hpy]; rw [h3, hpz]; rfl]
    have hψ_inj : Function.Injective ψ := fun w₁ w₂ h ↦ Option.some_injective ι
      ((hproj_ψ w₁).symm.trans ((congrArg (pinchProj a b c) h).trans (hproj_ψ w₂)))
    have hlift_ψ : ∀ t : Tri, x ∈ t.val → side t = s → liftT t = t.val.image ψ := fun t hxt hs ↦
      Finset.image_congr fun w hwt ↦ by
        simp only [ψ]; split_ifs with h1 h2 h3
        · subst h1; exact hxL t hxt hs
        · subst h2; exact hyL t hxt hwt hs
        · subst h3; exact hzL t hxt hwt hs
        · have hnot : w ∉ ({a, b, c} : Finset ι) := by rw [← hperm]; simp [h1, h2, h3]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [liftV, hnot.1, hnot.2.1, hnot.2.2]
    refine ⟨r, hr, fun i ↦ ψ (φ₀ i), hψ_inj.comp hφ₀_inj,
      fun i h ↦ hφ₀_ne i (hψ_inj (h.trans (by simp [ψ]))),
      fun i h ↦ by dsimp only at h; have := hproj_ψ (φ₀ i); rw [h] at this; simp [apex] at this,
      by simpa [Finset.image_insert, ψ, hxy.symm, hxz.symm, hyz.symm] using
        congrArg (Finset.image ψ) hends, fun σ ↦ ⟨?_, ?_⟩⟩
    · rintro (⟨t, rfl, hxin⟩ | rfl)
      · obtain ⟨hxt, hs⟩ := (hmemx t).mp hxin
        obtain ⟨i, hi⟩ := (hwheel t.val).mp (Or.inl ⟨t, rfl, hxt, hs⟩)
        exact ⟨i, (hlift_ψ t hxt hs).trans (by rw [hi]; simp [Finset.image_insert, ψ])⟩
      · obtain ⟨i, hi⟩ := (hwheel {x, y, z}).mp (Or.inr rfl)
        exact ⟨i, by
          simpa [Finset.image_insert, ψ, hxy.symm, hxz.symm, hyz.symm] using
            congrArg (Finset.image ψ) hi⟩
    · rintro ⟨i, rfl⟩
      rcases (hwheel _).mpr ⟨i, rfl⟩ with ⟨tc, htc, hxtc, hs⟩ | habc
      · exact Or.inl ⟨tc, by rw [hlift_ψ tc hxtc hs, ← htc]; simp [Finset.image_insert, ψ], by simp⟩
      · exact Or.inr (by
          simpa [Finset.image_insert, ψ, hxy.symm, hxz.symm, hyz.symm] using
            congrArg (Finset.image ψ) habc)
  have hwa : ∀ s : Bool, _ := fun s ↦ hcorner_lift sa s (ha_wh s) rfl hab hac hbc
    (aCopy s) (bCopy (fb s)) (cCopy (fc s)) (fun t _ hs ↦ by simp [liftV, hs])
    (fun t ha hb hs ↦ by simp [liftV, hab.symm, hfb_eq t ha hb, hs])
    (fun t ha hc hs ↦ by simp [liftV, hac.symm, hbc.symm, hfc_eq t ha hc, hs])
    (hproj_a s) (hproj_b _) (hproj_c _) (ha_mem s)
  have hwb : ∀ s : Bool, _ := fun s ↦ hcorner_lift sb (fb s) (hb_wh (fb s))
    (triple_perm_bac a b c) hab.symm hbc hac (bCopy (fb s)) (aCopy s) (cCopy (fbc (fb s)))
    (fun t _ hs ↦ by simp [liftV, hab.symm, hs])
    (fun t hb ha hs ↦ by simp [liftV, hfb_inj ((hfb_eq t ha hb).symm.trans hs)])
    (fun t hb hc hs ↦ by simp [liftV, hac.symm, hbc.symm, hfbc_eq t hb hc, hs])
    (hproj_b _) (hproj_a s) (hproj_c _) (hb_mem _)
  have hwc : ∀ (s sb_c : Bool), fbc sb_c = fc s → _ := fun s sb_c hbc_eq ↦
    hcorner_lift sc (fc s) (hc_wh (fc s)) (triple_perm_cab a b c) hac.symm hbc.symm hab
      (cCopy (fc s)) (aCopy s) (bCopy sb_c)
      (fun t _ hs ↦ by simp [liftV, hac.symm, hbc.symm, hs])
      (fun t hc ha hs ↦ by simp [liftV, hfc_inj ((hfc_eq t ha hc).symm.trans hs)])
      (fun t hc hb hs ↦ by
        simp [liftV, hab.symm, hfbc_inj ((hfbc_eq t hb hc).symm.trans (hs.trans hbc_eq.symm))])
      (hproj_c _) (hproj_a s) (hproj_b _) (hc_mem _)
  have hcone_lk : ∀ {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ι ⊕ Fin 4)
      (hp_inj : Function.Injective p) (hp_na : ∀ i, p i ≠ apex)
      (extra : Finset (Finset (ι ⊕ Fin 4)))
      (hcov : ∀ u : ι ⊕ Fin 4, ∃ s ∈ Finset.univ.image liftT ∪ extra, u ∈ s)
      (h3F : ∀ s ∈ Finset.univ.image liftT ∪ extra, s.card = 3) (k : Fin n) (y z : ι ⊕ Fin 4),
      (∀ σ : Finset (ι ⊕ Fin 4), (σ ∈ extra ∧ p k ∈ σ) ↔
        (σ ∈ Finset.univ.image (fun i : Fin n ↦
          ({apex, p i, p (cycNext (by omega) i)} : Finset (ι ⊕ Fin 4))) ∧ p k ∈ σ)) →
      (∀ t : Tri, liftT t ≠ {p k, y, z}) →
      ({p (cycPrev (by omega) k), p (cycNext (by omega) k)} : Finset (ι ⊕ Fin 4)) = {y, z} →
      (∃ (r : ℕ) (hr : 3 ≤ r) (φ : Fin r → ι ⊕ Fin 4),
        Function.Injective φ ∧ (∀ i, φ i ≠ p k) ∧ (∀ i, φ i ≠ apex) ∧
        ({φ ⟨0, by omega⟩, φ ⟨r - 1, by omega⟩} : Finset (ι ⊕ Fin 4)) = {y, z} ∧
        ∀ σ : Finset (ι ⊕ Fin 4), ((∃ t : Tri, σ = liftT t ∧ p k ∈ σ) ∨ σ = {p k, y, z}) ↔
          ∃ i : Fin r, σ = {p k, φ i, φ (cycNext (by omega) i)}) →
      ((ofTriangles (Finset.univ.image liftT ∪ extra) hcov).vertexLink (p k)).IsLinkCycle := by
    intro n hn p hp_inj hp_na extra hcov h3F k y z hex_iff hnlift hnb
      ⟨r, hr, φ, hφ_inj, hφ_ne, hφ_na, hends, hwh⟩
    refine ofTriangles_vertexLink_isLinkCycle_of_cone_cap hcov h3F hr φ hφ_inj hφ_ne hφ_na
      (hp_na k) hends (fun ⟨t, ht, _⟩ ↦ hnlift t ht.symm) hwh fun σ ↦ ?_
    have hcone_iff := ofTriangles_mem_coneFin_iff hn apex p hp_inj hp_na k σ
    have hnb_or : (σ = {apex, p k, p (cycPrev (by omega) k)} ∨
        σ = {apex, p k, p (cycNext (by omega) k)}) ↔
        (σ = {apex, p k, y} ∨ σ = {apex, p k, z}) := by
      have h1 : p (cycPrev (by omega) k) ≠ p (cycNext (by omega) k) := fun h ↦ by
        have e := congrArg Fin.val (hp_inj h); rw [cycPrev_val, cycNext_val] at e
        have hk := k.isLt; by_cases hk0 : k.val = 0 <;> by_cases hkl : k.val + 1 < n
        · rw [hk0, Nat.add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
          omega
        · omega
        · rw [Nat.mod_eq_of_lt hkl, show k.val + n - 1 = n + (k.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at e; omega
        · rw [show k.val + 1 = n by omega, Nat.mod_self,
            show k.val + n - 1 = n + (k.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at e; omega
      have hm1 : p (cycPrev (by omega) k) ∈ ({y, z} : Finset _) := hnb ▸ by simp
      have hm2 : p (cycNext (by omega) k) ∈ ({y, z} : Finset _) := hnb ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h | h <;> rcases hm2 with h' | h' <;>
        [exact absurd (h.trans h'.symm) h1; rw [h, h']; rw [h, h', or_comm];
          exact absurd (h.trans h'.symm) h1]
    exact ⟨fun ⟨hσ, hk⟩ ↦ (Finset.mem_union.mp hσ).elim
        (fun hs' ↦ by obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs'; exact Or.inl ⟨t, rfl, hk⟩)
        (fun hs' ↦ Or.inr (hnb_or.mp (hcone_iff.mp ((hex_iff σ).mp ⟨hs', hk⟩)))),
      fun h ↦ h.elim (fun ⟨t, ht, hk⟩ ↦ ⟨ht ▸ Finset.mem_union_left _
          (Finset.mem_image_of_mem liftT (Finset.mem_univ t)), hk⟩)
        (fun hσ ↦ by
          obtain ⟨hc, hk⟩ := (hex_iff σ).mpr (hcone_iff.mpr (hnb_or.mpr hσ))
          exact ⟨Finset.mem_union_right _ hc, hk⟩)⟩
  have hap_lk : ∀ {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ι ⊕ Fin 4)
      (hp_inj : Function.Injective p) (hp_na : ∀ i, p i ≠ apex)
      (extra : Finset (Finset (ι ⊕ Fin 4)))
      (hcov : ∀ u : ι ⊕ Fin 4, ∃ s ∈ Finset.univ.image liftT ∪ extra, u ∈ s)
      (h3F : ∀ s ∈ Finset.univ.image liftT ∪ extra, s.card = 3),
      (∀ σ : Finset (ι ⊕ Fin 4), (σ ∈ extra ∧ apex ∈ σ) ↔
        ∃ i : Fin n, σ = {apex, p i, p (cycNext (by omega) i)}) →
      ((ofTriangles (Finset.univ.image liftT ∪ extra) hcov).vertexLink apex).IsLinkCycle :=
    fun hn p hp_inj hp_na extra hcov h3F hap_ex ↦
      ofTriangles_vertexLink_isLinkCycle_of_wheel hcov h3F hn p hp_inj hp_na fun σ ↦
        ⟨fun ⟨hσ, ha⟩ ↦ (Finset.mem_union.mp hσ).elim
          (fun hs' ↦ by obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs'; exact (hapex_not t ha).elim)
          (fun hs' ↦ (hap_ex σ).mp ⟨hs', ha⟩),
        fun h ↦ by obtain ⟨he, ha⟩ := (hap_ex σ).mpr h; exact ⟨Finset.mem_union_right _ he, ha⟩⟩
  have heuler_of_extra : ∀ (extra : Finset (Finset (ι ⊕ Fin 4)))
      (hcov : ∀ u : ι ⊕ Fin 4, ∃ s ∈ Finset.univ.image liftT ∪ extra, u ∈ s)
      (h3F : ∀ s ∈ Finset.univ.image liftT ∪ extra, s.card = 3)
      (hM : (ofTriangles (Finset.univ.image liftT ∪ extra) hcov).IsClosedSurfaceTriangulation)
      (hdisj : Disjoint (Finset.univ.image liftT) extra),
      2 * (ofTriangles (Finset.univ.image liftT ∪ extra) hcov).eulerChar =
        2 * K.eulerChar + (8 - (extra.card : ℤ)) := by
    intro extra hcov h3F hM hdisj
    have hf2 : (ofTriangles (Finset.univ.image liftT ∪ extra) hcov).faceCount 2 =
        K.faceCount 2 + extra.card := by
      rw [ofTriangles_faceCount_two hcov h3F, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hliftT_inj, Finset.card_univ]
      have hK2 : K.faceCount 2 = Fintype.card Tri := by
        rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, Set.ncard_ofPred,
          ← Nat.card_eq_fintype_card]; rfl
      omega
    have eM := hM.faceCount_two_eq
    rw [faceCount_zero_eq_natCard _, Nat.card_sum, Nat.card_fin] at eM
    have eK := hK.faceCount_two_eq; rw [faceCount_zero_eq_natCard K] at eK; omega
  have hne_proj : ∀ {x y : ι ⊕ Fin 4} {u v : ι}, u ≠ v →
      pinchProj a b c x = some u → pinchProj a b c y = some v → x ≠ y :=
    fun huv hx hy h ↦ huv (Option.some_injective ι (hx.symm.trans ((congrArg _ h).trans hy)))
  have hnlA : ∀ (s1 s2 s3 : Bool) (t : Tri), liftT t ≠ {aCopy s1, bCopy s2, cCopy s3} :=
    fun _ _ _ t ↦ hliftT_ne_abc t _ _ _ (hproj_a _) (hproj_b _) (hproj_c _)
  have hnlB : ∀ (s1 s2 s3 : Bool) (t : Tri), liftT t ≠ {bCopy s2, aCopy s1, cCopy s3} :=
    fun s1 s2 s3 t h ↦ hnlA s1 s2 s3 t (h.trans (triple_perm_bac _ _ _))
  have hnlC : ∀ (s1 s2 s3 : Bool) (t : Tri), liftT t ≠ {cCopy s3, aCopy s1, bCopy s2} :=
    fun s1 s2 s3 t h ↦ hnlA s1 s2 s3 t (h.trans (triple_perm_cab _ _ _))
  have hne_ab : ∀ s1 s2, aCopy s1 ≠ bCopy s2 := fun _ _ ↦ hne_proj hab (hproj_a _) (hproj_b _)
  have hne_ac : ∀ s1 s2, aCopy s1 ≠ cCopy s2 := fun _ _ ↦ hne_proj hac (hproj_a _) (hproj_c _)
  have hne_bc : ∀ s1 s2, bCopy s1 ≠ cCopy s2 := fun _ _ ↦ hne_proj hbc (hproj_b _) (hproj_c _)
  have hne_a_flip : aCopy true ≠ aCopy false := by simp [aCopy]
  have hne_b_flip : bCopy (fb true) ≠ bCopy (fb false) := by
    cases hb : fb false <;> simp [bCopy, hfb_flip, hb]
  have hne_c_flip : cCopy (fc true) ≠ cCopy (fc false) := by
    cases hc : fc false <;> simp [cCopy, hfc_flip, hc]
  have hpa : ∀ s, aCopy s ∈ liftT (tab s) := fun s ↦ (ha_mem s (tab s)).mpr
    (by cases s <;> [exact ⟨hab0 (by simp), hab0_s⟩; exact ⟨hab1 (by simp), hab1_s⟩])
  have hpb : ∀ s, bCopy (fb s) ∈ liftT (tab s) := fun s ↦ (hb_mem _ (tab s)).mpr
    ⟨by cases s <;> [exact hab0 (by simp); exact hab1 (by simp)], rfl⟩
  have hpc : ∀ s, cCopy (fc s) ∈ liftT (tac s) := fun s ↦ (hc_mem _ (tac s)).mpr
    ⟨by cases s <;> [exact hac0 (by simp); exact hac1 (by simp)], rfl⟩
  have hcyc_nb : ∀ {n : ℕ} (hn : 0 < n) (p : Fin n → ι ⊕ Fin 4) (k a' b' : Fin n),
      (k.val + n - 1) % n = a'.val → (k.val + 1) % n = b'.val →
      ({p (cycPrev hn k), p (cycNext hn k)} : Finset _) = {p a', p b'} :=
    fun hn p k a' b' h1 h2 ↦ by
      rw [Fin.ext ((cycPrev_val hn k).trans h1), Fin.ext ((cycNext_val hn k).trans h2)]
  -- Case split on orientability of the collar along {a, b, c}
  by_cases htw : fbc (fb false) = fc false
  · -- Case 1 (2-sided): cap `false`-side with 1 triangle and cone `true`-side at `apex`
    left
    have htw_all : ∀ s, fbc (fb s) = fc s := fun s ↦ by
      cases s; · exact htw
      · rw [hfb_flip, hfc_flip, bool_flip_not hfbc_flip, htw]
    let cap0 : Finset (ι ⊕ Fin 4) := {aCopy false, bCopy (fb false), cCopy (fc false)}
    let p3 : Fin 3 → ι ⊕ Fin 4 := fun i ↦ match i.val with
      | 0 => aCopy true | 1 => bCopy (fb true) | _ => cCopy (fc true)
    have hp3_proj : ∀ i : Fin 3, pinchProj a b c (p3 i) =
        match i.val with | 0 => some a | 1 => some b | _ => some c := fun i ↦ by
      fin_cases i <;> simp [p3, hproj_a, hproj_b, hproj_c]
    have hp3_inj : Function.Injective p3 := fun i j hij ↦ by
      have h := (hp3_proj i).symm.trans ((congrArg (pinchProj a b c) hij).trans (hp3_proj j))
      fin_cases i <;> fin_cases j <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at h ⊢
    have hp3_na : ∀ i : Fin 3, p3 i ≠ apex := fun i h ↦ by
      have := hp3_proj i; rw [h] at this; fin_cases i <;> simp [apex] at this
    let cone3 : Finset (Finset (ι ⊕ Fin 4)) := Finset.univ.image fun i : Fin 3 ↦
      {apex, p3 i, p3 (cycNext (by omega) i)}
    let extra : Finset (Finset (ι ⊕ Fin 4)) := insert cap0 cone3
    let FM : Finset (Finset (ι ⊕ Fin 4)) := Finset.univ.image liftT ∪ extra
    have h3FM : ∀ s ∈ FM, s.card = 3 := fun s hs ↦ by
      rcases Finset.mem_union.mp hs with hs' | hs'
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs'; exact hliftT_card t
      · rcases Finset.mem_insert.mp hs' with rfl | hs''
        · exact card_triple (hne_ab _ _) (hne_ac _ _) (hne_bc _ _)
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs''
          refine card_triple (hp3_na i).symm (hp3_na _).symm fun h ↦ ?_
          have := congrArg Fin.val (hp3_inj h); fin_cases i <;> simp at this
    have hcap0_na : apex ∉ cap0 := fun hm ↦ by
      have := Finset.mem_image_of_mem (pinchProj a b c) hm
      simp [cap0, apex, hproj_a, hproj_b, hproj_c] at this
    have hcovM : ∀ u : ι ⊕ Fin 4, ∃ s ∈ FM, u ∈ s := hcov_of_apex extra
      ⟨{apex, p3 0, p3 (cycNext (by omega) 0)},
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩), by simp⟩
    let M := ofTriangles FM hcovM
    have hconnM : M.oneSkeleton.Connected := by
      refine ofTriangles_connected_of_overlap hcovM ⟨apex⟩ (hoverlap_of_extra extra fun e he ↦ ?_)
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact ⟨tab false, aCopy false, Finset.mem_inter.mpr ⟨hpa false, by simp [cap0]⟩⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he'; fin_cases i
        · exact ⟨tab true, aCopy true, Finset.mem_inter.mpr ⟨hpa true, by simp [p3]⟩⟩
        · exact ⟨tab true, bCopy (fb true), Finset.mem_inter.mpr ⟨hpb true, by simp [p3]⟩⟩
        · exact ⟨tac true, cCopy (fc true), Finset.mem_inter.mpr ⟨hpc true, by simp [p3]⟩⟩
    have hcap0_disj_p3 : ∀ k : Fin 3, p3 k ∉ cap0 := fun k hm ↦ by
      simp only [cap0, Finset.mem_insert, Finset.mem_singleton] at hm
      fin_cases k <;> dsimp only [p3] at hm <;> rcases hm with h | h | h <;> first
        | exact hne_a_flip h | exact hne_b_flip h | exact hne_c_flip h
        | exact hne_ab _ _ h | exact (hne_ab _ _).symm h | exact hne_ac _ _ h
        | exact (hne_ac _ _).symm h | exact hne_bc _ _ h | exact (hne_bc _ _).symm h
    have hlinksM : ∀ u : ι ⊕ Fin 4, (M.vertexLink u).IsLinkCycle := by
      intro u
      have hcap0_lk : ∀ (w y z : ι ⊕ Fin 4), w ≠ apex → (∀ i : Fin 3, w ≠ p3 i) →
          ({w, y, z} : Finset (ι ⊕ Fin 4)) = cap0 →
          (∃ (r : ℕ) (hr : 3 ≤ r) (φ : Fin r → ι ⊕ Fin 4),
            Function.Injective φ ∧ (∀ i, φ i ≠ w) ∧ (∀ i, φ i ≠ apex) ∧
            ({φ ⟨0, by omega⟩, φ ⟨r - 1, by omega⟩} : Finset (ι ⊕ Fin 4)) = {y, z} ∧
            ∀ σ : Finset (ι ⊕ Fin 4), ((∃ t : Tri, σ = liftT t ∧ w ∈ σ) ∨ σ = {w, y, z}) ↔
              ∃ i : Fin r, σ = {w, φ i, φ (cycNext (by omega) i)}) →
          (M.vertexLink w).IsLinkCycle := by
        rintro w y z hwa hwp hcap ⟨r, hr, φ, hφ_inj, hφ_ne, -, -, hwh⟩
        refine ofTriangles_vertexLink_isLinkCycle_of_wheel hcovM h3FM hr φ hφ_inj hφ_ne fun σ ↦ ?_
        rw [← hwh]
        refine ⟨fun ⟨hσ, hw⟩ ↦ (Finset.mem_union.mp hσ).elim
          (fun hs' ↦ by obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs'; exact Or.inl ⟨t, rfl, hw⟩)
          (fun hs' ↦ (Finset.mem_insert.mp hs').elim (fun h ↦ Or.inr (h.trans hcap.symm))
            fun hs'' ↦ by
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs''
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> [exact (hwa rfl).elim; exact (hwp i rfl).elim;
                exact (hwp _ rfl).elim]), fun h ↦ h.elim
          (fun ⟨t, ht, hw⟩ ↦ ⟨ht ▸ Finset.mem_union_left _
            (Finset.mem_image_of_mem liftT (Finset.mem_univ t)), hw⟩)
          (fun h ↦ ⟨h ▸ hcap ▸ Finset.mem_union_right _
            (Finset.mem_insert_self _ _), by simp [h]⟩)⟩
      have hex_p3 : ∀ k : Fin 3, ∀ σ : Finset (ι ⊕ Fin 4),
          (σ ∈ extra ∧ p3 k ∈ σ) ↔ (σ ∈ cone3 ∧ p3 k ∈ σ) := fun k σ ↦
        ⟨fun ⟨hs, hk⟩ ↦ ⟨(Finset.mem_insert.mp hs).resolve_left fun h ↦ hcap0_disj_p3 k (h ▸ hk),
          hk⟩, fun ⟨hs, hk⟩ ↦ ⟨Finset.mem_insert_of_mem hs, hk⟩⟩
      by_cases hu : u = apex
      · subst hu
        refine hap_lk (by omega) p3 hp3_inj hp3_na extra hcovM h3FM fun σ ↦
          ⟨fun ⟨hσ, ha⟩ ↦ by
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp
              ((Finset.mem_insert.mp hσ).resolve_left fun h ↦ hcap0_na (h ▸ ha))
            exact ⟨i, hi.symm⟩,
          fun ⟨i, hi⟩ ↦ ⟨Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩), hi ▸ by simp⟩⟩
      · by_cases h0 : u = aCopy false
        · exact h0 ▸ hcap0_lk _ _ _ (by simp [aCopy, apex])
            (fun i h ↦ hcap0_disj_p3 i (h ▸ by simp [cap0])) rfl (hwa false)
        · by_cases h1 : u = bCopy (fb false)
          · exact h1 ▸ hcap0_lk _ _ _ (by cases fb false <;> simp [bCopy, apex])
              (fun i h ↦ hcap0_disj_p3 i (h ▸ by simp [cap0])) (triple_perm_bac _ _ _)
              (by simpa [htw_all false] using hwb false)
          · by_cases h2 : u = cCopy (fc false)
            · exact h2 ▸ hcap0_lk _ _ _ (by cases fc false <;> simp [cCopy, apex])
                (fun i h ↦ hcap0_disj_p3 i (h ▸ by simp [cap0])) (triple_perm_cab _ _ _)
                (hwc false _ (htw_all false))
            · by_cases hp3 : ∃ k : Fin 3, u = p3 k
              · obtain ⟨k, rfl⟩ := hp3
                let mkM := hcone_lk (by omega) p3 hp3_inj hp3_na extra hcovM h3FM
                fin_cases k
                · exact mkM 0 (bCopy (fb true)) (cCopy (fc true)) (hex_p3 0) (hnlA _ _ _)
                    ((hcyc_nb (by omega) p3 0 2 1 rfl rfl).trans (Finset.pair_comm _ _)) (hwa true)
                · exact mkM 1 (aCopy true) (cCopy (fc true)) (hex_p3 1) (hnlB _ _ _)
                    (hcyc_nb (by omega) p3 1 0 2 rfl rfl) (htw_all true ▸ hwb true)
                · exact mkM 2 (aCopy true) (bCopy (fb true)) (hex_p3 2) (hnlC _ _ _)
                    ((hcyc_nb (by omega) p3 2 1 0 rfl rfl).trans (Finset.pair_comm _ _))
                    (hwc true _ (htw_all true))
              · rcases u with v | i
                · have hvnot : v ∉ ({a, b, c} : Finset ι) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    refine ⟨fun hv ↦ h0 (by subst hv; simp [aCopy]), fun hv ↦ by
                        subst hv; cases hb : fb false <;>
                          [exact h1 (by simp [bCopy, hb]);
                           exact hp3 ⟨1, by simp [p3, bCopy, hfb_flip, hb]⟩],
                      fun hv ↦ by
                        subst hv; cases hc : fc false <;>
                          [exact h2 (by simp [cCopy, hc]);
                           exact hp3 ⟨2, by simp [p3, cCopy, hfc_flip, hc]⟩]⟩
                  refine hint_lk extra hcovM h3FM v hvnot fun s hs hvin ↦ ?_
                  rcases Finset.mem_insert.mp hs with rfl | hs''
                  · simp [cap0, h0, h1, h2] at hvin
                  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs''
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hvin
                    rcases hvin with h | h | h <;> [exact hu h; exact hp3 ⟨i, h⟩; exact hp3 ⟨_, h⟩]
                · exfalso; fin_cases i
                  · exact hp3 ⟨0, by simp [p3, aCopy]⟩
                  · cases hb : fb false <;>
                      [exact hp3 ⟨1, by simp [p3, bCopy, hfb_flip, hb]⟩;
                       exact h1 (by simp [bCopy, hb])]
                  · cases hc : fc false <;>
                      [exact hp3 ⟨2, by simp [p3, cCopy, hfc_flip, hc]⟩;
                       exact h2 (by simp [cCopy, hc])]
                  · exact hu rfl
    have hM : M.IsClosedSurfaceTriangulation := isClosedSurfaceTriangulation_iff.mpr
      ⟨isSurfaceTriangulation_iff.mpr ⟨inferInstance, hconnM, fun v ↦ Or.inl (hlinksM v)⟩,
       fun v ↦ isInteriorVertex_iff.mpr (hlinksM v)⟩
    have hdisj : Disjoint (Finset.univ.image liftT) extra :=
      Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs1
        rcases Finset.mem_insert.mp hs2 with hcap | hcone
        · exact hnlA _ _ _ t hcap
        · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hcone; exact hapex_not t (hi ▸ by simp)
    have hcard_ex : extra.card = 4 := by
      rw [Finset.card_insert_of_notMem fun hm ↦ by
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm; exact hcap0_na (hi ▸ by simp),
        ofTriangles_coneFin_card (by omega) apex p3 hp3_inj hp3_na]
    have he : 2 * M.eulerChar = 2 * K.eulerChar + (8 - (extra.card : ℤ)) :=
      heuler_of_extra extra hcovM h3FM hM hdisj
    have hle := hM.eulerChar_le_two; omega
  · -- Case 2 (1-sided): cone off the boundary 6-cycle at `apex = Sum.inr 3`
    right
    have htw_flip : ∀ s, fbc (fb s) = fc (!s) := fun s ↦ by
      cases s
      · exact bool_eq_of_ne htw (by
          change fc true ≠ fc false; rw [hfc_flip]; cases fc false <;> decide)
      · have h1 : fbc (fb true) ≠ fc true := by
          rw [hfb_flip, bool_flip_not hfbc_flip, hfc_flip]; exact fun h ↦ htw (Bool.not_inj h)
        have h2 : fc false ≠ fc true := by rw [hfc_flip]; cases fc false <;> decide
        exact bool_eq_of_ne h1 h2
    let cyc : Fin 6 → ι ⊕ Fin 4 := fun i ↦ match i.val with
      | 0 => aCopy false | 1 => bCopy (fb false) | 2 => cCopy (fc true)
      | 3 => aCopy true | 4 => bCopy (fb true) | _ => cCopy (fc false)
    have hcyc_proj : ∀ i : Fin 6, pinchProj a b c (cyc i) = match i.val with
      | 0 => some a | 1 => some b | 2 => some c | 3 => some a | 4 => some b | _ => some c := fun i ↦
      by fin_cases i <;> simp [cyc, hproj_a, hproj_b, hproj_c]
    have hcyc_inj : Function.Injective cyc := fun i j hij ↦ by
      have hp := (hcyc_proj i).symm.trans ((congrArg (pinchProj a b c) hij).trans (hcyc_proj j))
      fin_cases i <;> fin_cases j <;>
        simp [cyc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm,
          hne_a_flip, hne_a_flip.symm, hne_b_flip, hne_b_flip.symm,
          hne_c_flip, hne_c_flip.symm] at hp hij ⊢
    have hcyc_na : ∀ i : Fin 6, cyc i ≠ apex := fun i h ↦ by
      have := hcyc_proj i; rw [h] at this; fin_cases i <;> simp [apex] at this
    let cone6 : Finset (Finset (ι ⊕ Fin 4)) := Finset.univ.image fun i : Fin 6 ↦
      {apex, cyc i, cyc (cycNext (by omega) i)}
    let FS : Finset (Finset (ι ⊕ Fin 4)) := Finset.univ.image liftT ∪ cone6
    have h3FS : ∀ s ∈ FS, s.card = 3 := fun s hs ↦ by
      rcases Finset.mem_union.mp hs with hs' | hs'
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs'; exact hliftT_card t
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs'
        refine card_triple (hcyc_na i).symm (hcyc_na _).symm fun h ↦ ?_
        have := congrArg Fin.val (hcyc_inj h); fin_cases i <;> simp at this
    have hcyc_surj : ∀ u : ι ⊕ Fin 4,
        pinchProj a b c u ∈ ({some a, some b, some c} : Finset (Option ι)) →
        ∃ k : Fin 6, cyc k = u := fun u hu ↦ by
      rcases u with v | i
      · simp only [pinchProj_inl, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · cases hb : fb false <;>
            [exact ⟨1, by simp [cyc, bCopy, hb]⟩; exact ⟨4, by simp [cyc, bCopy, hfb_flip, hb]⟩]
        · cases hc : fc false <;>
            [exact ⟨5, by simp [cyc, cCopy, hc]⟩; exact ⟨2, by simp [cyc, cCopy, hfc_flip, hc]⟩]
      · fin_cases i
        · exact ⟨3, rfl⟩
        · cases hb : fb false <;>
            [exact ⟨4, by simp [cyc, bCopy, hfb_flip, hb]⟩; exact ⟨1, by simp [cyc, bCopy, hb]⟩]
        · cases hc : fc false <;>
            [exact ⟨2, by simp [cyc, cCopy, hfc_flip, hc]⟩; exact ⟨5, by simp [cyc, cCopy, hc]⟩]
        · simp at hu
    have hcovS : ∀ u : ι ⊕ Fin 4, ∃ s ∈ FS, u ∈ s := hcov_of_apex cone6
      ⟨{apex, cyc 0, cyc (cycNext (by omega) 0)},
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, by simp⟩
    let S := ofTriangles FS hcovS
    have hconnS : S.oneSkeleton.Connected := by
      refine ofTriangles_connected_of_overlap hcovS ⟨apex⟩ (hoverlap_of_extra cone6 fun e he ↦ ?_)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he; fin_cases i
      · exact ⟨tab false, aCopy false, Finset.mem_inter.mpr ⟨hpa false, by simp [cyc]⟩⟩
      · exact ⟨tab false, bCopy (fb false), Finset.mem_inter.mpr ⟨hpb false, by simp [cyc]⟩⟩
      · exact ⟨tac true, cCopy (fc true), Finset.mem_inter.mpr ⟨hpc true, by simp [cyc]⟩⟩
      · exact ⟨tab true, aCopy true, Finset.mem_inter.mpr ⟨hpa true, by simp [cyc]⟩⟩
      · exact ⟨tab true, bCopy (fb true), Finset.mem_inter.mpr ⟨hpb true, by simp [cyc]⟩⟩
      · exact ⟨tac false, cCopy (fc false), Finset.mem_inter.mpr ⟨hpc false, by simp [cyc]⟩⟩
    have hcone6_no_int : ∀ s ∈ cone6, ∀ v : ι, v ∉ ({a, b, c} : Finset ι) → Sum.inl v ∉ s := by
      intro s hs v hv hmem; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      have h1 := Finset.mem_image_of_mem (pinchProj a b c) hmem
      simp only [Finset.image_insert, Finset.image_singleton, pinchProj_inl, pinchProj_inr_three,
        apex, Finset.mem_insert, Finset.mem_singleton] at h1
      have hmem_abc : ∀ k : Fin 6, some v = pinchProj a b c (cyc k) → False := fun k hk ↦ by
        rw [hcyc_proj] at hk
        fin_cases k <;> simp only [Option.some.injEq] at hk <;> exact hv (by simp [hk])
      exact h1.elim (Option.some_ne_none v) (fun h ↦ h.elim (hmem_abc i) (hmem_abc _))
    have hlinksS : ∀ u : ι ⊕ Fin 4, (S.vertexLink u).IsLinkCycle := by
      intro u
      by_cases hu : u = apex
      · subst hu
        refine hap_lk (by omega) cyc hcyc_inj hcyc_na cone6 hcovS h3FS fun σ ↦
          ⟨fun ⟨hσ, _⟩ ↦ by obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hσ; exact ⟨i, hi.symm⟩,
          fun ⟨i, hi⟩ ↦ ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩, hi ▸ by simp⟩⟩
      · by_cases hp : pinchProj a b c u ∈ ({some a, some b, some c} : Finset (Option ι))
        · obtain ⟨k, rfl⟩ := hcyc_surj u hp
          let mkS := hcone_lk (by omega) cyc hcyc_inj hcyc_na cone6 hcovS h3FS
          fin_cases k
          · exact mkS 0 (bCopy (fb false)) (cCopy (fc false)) (fun _ ↦ Iff.rfl) (hnlA _ _ _)
              ((hcyc_nb (by omega) cyc 0 5 1 rfl rfl).trans (Finset.pair_comm _ _)) (hwa false)
          · exact mkS 1 (aCopy false) (cCopy (fc true)) (fun _ ↦ Iff.rfl) (hnlB _ _ _)
              (hcyc_nb (by omega) cyc 1 0 2 rfl rfl) (htw_flip false ▸ hwb false)
          · exact mkS 2 (aCopy true) (bCopy (fb false)) (fun _ ↦ Iff.rfl) (hnlC _ _ _)
              ((hcyc_nb (by omega) cyc 2 1 3 rfl rfl).trans (Finset.pair_comm _ _))
              (hwc true _ (htw_flip false))
          · exact mkS 3 (bCopy (fb true)) (cCopy (fc true)) (fun _ ↦ Iff.rfl) (hnlA _ _ _)
              ((hcyc_nb (by omega) cyc 3 2 4 rfl rfl).trans (Finset.pair_comm _ _)) (hwa true)
          · exact mkS 4 (aCopy true) (cCopy (fc false)) (fun _ ↦ Iff.rfl) (hnlB _ _ _)
              (hcyc_nb (by omega) cyc 4 3 5 rfl rfl) (htw_flip true ▸ hwb true)
          · exact mkS 5 (aCopy false) (bCopy (fb true)) (fun _ ↦ Iff.rfl) (hnlC _ _ _)
              ((hcyc_nb (by omega) cyc 5 4 0 rfl rfl).trans (Finset.pair_comm _ _))
              (hwc false _ (htw_flip true))
        · rcases u with v | i
          · have hvnot : v ∉ ({a, b, c} : Finset ι) := by simpa using hp
            exact hint_lk cone6 hcovS h3FS v hvnot (fun s hs ↦ hcone6_no_int s hs v hvnot)
          · exfalso; fin_cases i <;> simp at hp; exact hu rfl
    have hS : S.IsClosedSurfaceTriangulation := isClosedSurfaceTriangulation_iff.mpr
      ⟨isSurfaceTriangulation_iff.mpr ⟨inferInstance, hconnS, fun v ↦ Or.inl (hlinksS v)⟩,
       fun v ↦ isInteriorVertex_iff.mpr (hlinksS v)⟩
    have hdisj : Disjoint (Finset.univ.image liftT) cone6 :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h2; exact hapex_not t (hi ▸ by simp)
    have heulerS : S.eulerChar = K.eulerChar + 1 := by
      have hcard_c6 : cone6.card = 6 :=
        ofTriangles_coneFin_card (by omega) apex cyc hcyc_inj hcyc_na
      have he : 2 * S.eulerChar = 2 * K.eulerChar + (8 - (cone6.card : ℤ)) :=
        heuler_of_extra cone6 hcovS h3FS hS hdisj
      omega
    have hS_tri_iff : ∀ s : Finset (ι ⊕ Fin 4), (s ∈ S ∧ s.card = 3) ↔ s ∈ FS := fun s ↦
      ⟨fun ⟨hs, hsc⟩ ↦ by obtain ⟨-, t, ht, hsub⟩ := mem_ofTriangles_iff.mp hs
                          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hsc, h3FS t ht])) ▸ ht,
       fun hs ↦ ⟨mem_ofTriangles_iff.mpr
         ⟨Finset.card_pos.mp (by rw [h3FS s hs]; omega), s, hs, Finset.Subset.rfl⟩, h3FS s hs⟩⟩
    let lift : Tri → {s : Finset (ι ⊕ Fin 4) // s ∈ S ∧ s.card = 3} := fun t ↦
      ⟨liftT t, (hS_tri_iff _).mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem liftT (by simp)))⟩
    refine ⟨S, lift, hS, heulerS, hproj_liftT, hliftT_inl, fun s ↦ (Finset.mem_union.mp
        ((hS_tri_iff s.val).mp s.property)).elim
        (fun h ↦ by
          obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h
          exact Or.inr ⟨t, Subtype.ext ht.symm⟩)
        (fun h ↦ by obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h; exact Or.inl (hi ▸ by simp [apex])),
      fun u hu ↦ by
        obtain ⟨k, rfl⟩ := hcyc_surj u hu
        exact ⟨⟨{apex, cyc k, cyc (cycNext (by omega) k)}, (hS_tri_iff _).mpr
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))⟩,
          by simp [apex], by simp⟩,
      fun s hs v hv ↦ (Finset.mem_union.mp ((hS_tri_iff s.val).mp s.property)).elim
        (fun h ↦ by obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h; exact (hapex_not t (ht ▸ hs)).elim)
        (fun h ↦ hcone6_no_int s.val h v hv), hliftT_inter⟩

end CutInfrastructure
end AbstractSimplicialComplex
