/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Whitney's Isomorphism Theorem for Line Graphs

This module proves **Whitney's Isomorphism Theorem** for connected simple graphs (finite or
infinite, across arbitrary universes) and derives connected and disconnected vertex-count rigidity
bounds as well as subgraph containment from induced line-graph embeddings:

1. **Odd triangles and canonical Krausz reconstruction (`≥ 5` vertices)**: intrinsic
   odd-triangle characterization of star triangles, the canonical Krausz partition, and the
   canonical lifting `ψ : G₁ ≃g G₂` with `ψ.lineGraph = φ`.
2. **Small connected graphs (`|V| ≤ 4`) and Whitney's theorem**: order-four barrier, small-graph
   classification, finite and infinite forms of Whitney's theorem, the `{K_3, K_{1,3}}` dichotomy,
   and subgraph containment from induced line-graph containment.
3. **Disconnected extension and `[Nontrivial]` witnesses**: componentwise vertex-count rigidity
   without isolated vertices, the `{K_3, K_{1,3}}` exception, and a `5`-vertex rigidity witness.

## Main declarations

- `PaperLib.SimpleGraph.IsOddTriangle`, `PaperLib.SimpleGraph.oddTriangleMaxCliques`,
  `PaperLib.SimpleGraph.canonicalKrauszPartition`,
  `PaperLib.SimpleGraph.isOddTriangle_lineGraph_iff_of_five_distinct`,
  `PaperLib.SimpleGraph.isOddTriangle_lineGraph_iff`,
  `PaperLib.SimpleGraph.canonicalKrauszPartition_lineGraph_eq`,
  `PaperLib.SimpleGraph.exists_iso_with_lineGraph_eq_of_five_le`,
  `PaperLib.SimpleGraph.exists_iso_of_lineGraph_iso_of_five_le`.
- `PaperLib.SimpleGraph.Connected.finite_of_finite_edgeSet`,
  `PaperLib.SimpleGraph.exists_five_distinct_of_lineGraph_iso`,
  `PaperLib.SimpleGraph.card_le_four_of_lineGraph_iso`,
  `PaperLib.SimpleGraph.lineGraph_iso_iff_of_connected`,
  `PaperLib.SimpleGraph.lineGraph_iso_iff_of_preconnected`,
  `PaperLib.SimpleGraph.lineGraph_iso_iff`, `PaperLib.SimpleGraph.iso_of_lineGraph_iso`,
  `PaperLib.SimpleGraph.isContained_of_isIndContained_lineGraph`,
  `PaperLib.SimpleGraph.card_le_of_lineGraph_iso`,
  `PaperLib.SimpleGraph.card_le_of_lineGraph_iso_of_not_isIsolated`.
- `PaperLib.SimpleGraph.lineGraph_completeGraph_fin_three_iso_starGraph_fin_four`,
  `PaperLib.SimpleGraph.fiveVertexRigidityGraph`,
  `PaperLib.SimpleGraph.connected_fiveVertexRigidityGraph`,
  `PaperLib.SimpleGraph.fiveVertexRigidityGraph_rigidity`,
  `PaperLib.SimpleGraph.isEmpty_fiveVertexRigidityGraph_lineGraph_iso_pathGraph_five`.

## References

* Hassler Whitney, *Congruent Graphs and the Connectivity of Graphs*, American Journal of
  Mathematics (1932), DOI `10.2307/2371086`.
* Frank Harary and C. St. J. A. Nash-Williams, *On Eulerian and Hamiltonian Graphs and Line
  Graphs*, Canadian Mathematical Bulletin (1965), DOI `10.4153/cmb-1965-051-3`.
* Michael Doob, *An interrelation between line graphs, eigenvalues, and matroids*, Journal of
  Combinatorial Theory, Series B (1973), DOI `10.1016/0095-8956(73)90030-0`.
* Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer New York
  (1998), DOI `10.1007/978-1-4612-0619-4`.
* Lowell W. Beineke and Jay S. Bagga, *Line Graphs and Line Digraphs*, Developments in
  Mathematics, Springer International Publishing (2021), DOI `10.1007/978-3-030-81386-4`.
* Haochen Liu, *Finite deletion-induced saturation for every non-complete graph*,
  arXiv:2609.21388 (2026) (CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

/-! ### 1. Odd Triangles and Canonical Krausz Reconstruction (`|V| ≥ 5`) -/

section OddTriangles

variable {α β V V₁ V₂ : Type*}

/-- A `3`-clique `T` in a simple graph `K` is an *odd triangle* if some vertex `x ∉ T` has an odd
number (`1` or `3`) of neighbors in `T`. -/
@[expose] def IsOddTriangle (K : SimpleGraph α) (T : Finset α) : Prop :=
  K.IsNClique 3 T ∧ ∃ x : α, x ∉ T ∧ Odd ({y : α | y ∈ T ∧ K.Adj x y}.ncard)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOddTriangle`. -/
lemma isOddTriangle_def (K : SimpleGraph α) (T : Finset α) :
    IsOddTriangle K T =
      (K.IsNClique 3 T ∧ ∃ x : α, x ∉ T ∧ Odd ({y : α | y ∈ T ∧ K.Adj x y}.ncard)) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsOddTriangle`. -/
@[grind =]
theorem isOddTriangle_iff {K : SimpleGraph α} {T : Finset α} :
    IsOddTriangle K T ↔
      K.IsNClique 3 T ∧ ∃ x : α, x ∉ T ∧ Odd ({y : α | y ∈ T ∧ K.Adj x y}.ncard) :=
  Iff.rfl

/-- Graph isomorphisms preserve odd triangles. -/
theorem Iso.isOddTriangle_map_iff {K₁ : SimpleGraph α} {K₂ : SimpleGraph β}
    (φ : K₁ ≃g K₂) {T : Finset α} :
    IsOddTriangle K₂ (T.map φ.toEquiv.toEmbedding) ↔ IsOddTriangle K₁ T := by
  let T' := T.map φ.toEquiv.toEmbedding
  have himg : ∀ x : α,
      {z : β | z ∈ T' ∧ K₂.Adj (φ x) z} = φ '' {y : α | y ∈ T ∧ K₁.Adj x y} :=
    fun x ↦ Set.ext fun z ↦ by
      simp only [T', Set.mem_ofPred_eq, Finset.mem_map, Equiv.toEmbedding_apply,
        RelIso.coe_fn_toEquiv, Set.mem_image]
      constructor
      · rintro ⟨⟨y, hy, hyz⟩, h⟩
        exact ⟨y, ⟨hy, φ.map_adj_iff.mp (hyz ▸ h)⟩, hyz⟩
      · rintro ⟨y, ⟨hy, h⟩, hyz⟩
        exact ⟨⟨y, hy, hyz⟩, hyz ▸ φ.map_adj_iff.mpr h⟩
  have hcl : K₂.IsNClique 3 T' ↔ K₁.IsNClique 3 T := by
    refine ⟨fun h ↦ ⟨fun a ha b hb hab ↦ ?_,
        by simpa [T', Finset.card_map] using h.card_eq⟩,
      fun h ↦ ⟨?_, by simp [T', h.card_eq]⟩⟩
    · exact φ.map_adj_iff.mp (h.isClique (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (φ.injective.ne hab))
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact φ.map_adj_iff.mpr (h.isClique ha' hb' (ne_of_apply_ne φ hab))
  refine ⟨fun ⟨hT, z, hz, hodd⟩ ↦ ⟨hcl.mp hT, φ.symm z,
      fun hm ↦ hz (Finset.mem_map.mpr ⟨φ.symm z, hm, by simp⟩), ?_⟩,
    fun ⟨hT, x, hx, hodd⟩ ↦ ⟨hcl.mpr hT, φ x, fun hm ↦ ?_, ?_⟩⟩
  · have hnc := congrArg Set.ncard (himg (φ.symm z))
    rw [Set.ncard_image_of_injective _ φ.injective, φ.apply_symm_apply] at hnc
    rwa [← hnc]
  · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hm
    exact hx (φ.injective hyx ▸ hy)
  · rwa [himg x, Set.ncard_image_of_injective _ φ.injective]

/-- The set of all maximal cliques of `K` that contain at least one odd triangle. -/
@[expose] def oddTriangleMaxCliques (K : SimpleGraph α) : Set (Set α) :=
  {C : Set α | Maximal K.IsClique C ∧
    ∃ T : Finset α, IsOddTriangle K T ∧ (T : Set α) ⊆ C}

/-- Definitional expansion of `PaperLib.SimpleGraph.oddTriangleMaxCliques`. -/
lemma oddTriangleMaxCliques_def (K : SimpleGraph α) :
    oddTriangleMaxCliques K =
      {C : Set α | Maximal K.IsClique C ∧
        ∃ T : Finset α, IsOddTriangle K T ∧ (T : Set α) ⊆ C} :=
  rfl

private lemma Iso.isClique_image_iff {K₁ : SimpleGraph α} {K₂ : SimpleGraph β}
    (φ : K₁ ≃g K₂) {C : Set α} : K₂.IsClique (φ '' C) ↔ K₁.IsClique C :=
  ⟨fun h x hx y hy hne ↦
      φ.map_adj_iff.mp (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (φ.injective.ne hne)),
   fun h _ ⟨x, hx, hxu⟩ _ ⟨y, hy, hyu⟩ hne ↦ by
     rw [← hxu, ← hyu, φ.map_adj_iff]
     exact h hx hy fun heq ↦ hne (hxu.symm.trans ((congrArg φ heq).trans hyu))⟩

/-- Graph isomorphisms push `PaperLib.SimpleGraph.oddTriangleMaxCliques` forward by image. -/
theorem Iso.oddTriangleMaxCliques_image {K₁ : SimpleGraph α} {K₂ : SimpleGraph β}
    (φ : K₁ ≃g K₂) :
    oddTriangleMaxCliques K₂ = (fun C ↦ φ '' C) '' oddTriangleMaxCliques K₁ := by
  have hmax : ∀ C : Set α, Maximal K₂.IsClique (φ '' C) ↔ Maximal K₁.IsClique C :=
    fun C ↦ by
      refine ⟨fun ⟨hC, hm⟩ ↦ ⟨(Iso.isClique_image_iff φ).mp hC, fun D hD hCD x hx ↦ ?_⟩,
        fun ⟨hC, hm⟩ ↦ ⟨(Iso.isClique_image_iff φ).mpr hC, fun D hD hCD x hx ↦ ?_⟩⟩
      · obtain ⟨y, hy, hyx⟩ := hm ((Iso.isClique_image_iff φ).mpr hD) (Set.image_mono hCD)
          ⟨x, hx, rfl⟩
        exact (φ.injective hyx) ▸ hy
      · have hD' : K₁.IsClique (φ.symm '' D) := (Iso.isClique_image_iff φ.symm).mpr hD
        have hCD' : C ⊆ φ.symm '' D := fun u hu ↦ ⟨φ u, hCD ⟨u, hu, rfl⟩, φ.left_inv u⟩
        exact ⟨φ.symm x, hm hD' hCD' ⟨x, hx, rfl⟩, φ.right_inv x⟩
  ext D
  simp only [oddTriangleMaxCliques, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hmaxD, T, hT, hTD⟩
    have hD_eq : φ '' (φ.symm '' D) = D := by ext z; simp
    refine ⟨φ.symm '' D, ⟨(hmax _).mp (hD_eq.symm ▸ hmaxD),
      T.map φ.symm.toEquiv.toEmbedding, ?_, ?_⟩, hD_eq⟩
    · have hmap : (T.map φ.symm.toEquiv.toEmbedding).map φ.toEquiv.toEmbedding = T := by
        ext z; simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
        exact ⟨by rintro ⟨a, ⟨b, hb, hab⟩, ha⟩; rw [← ha, ← hab, φ.apply_symm_apply]; exact hb,
          fun hz ↦ ⟨φ.symm z, ⟨z, hz, rfl⟩, φ.apply_symm_apply z⟩⟩
      rw [← hmap] at hT; exact (Iso.isOddTriangle_map_iff φ).mp hT
    · intro x hx; obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx; exact ⟨y, hTD hy, hyx⟩
  · rintro ⟨C, ⟨hmaxC, T, hT, hTC⟩, rfl⟩
    refine ⟨(hmax C).mpr hmaxC, T.map φ.toEquiv.toEmbedding,
      (Iso.isOddTriangle_map_iff φ).mpr hT, fun z hz ↦ ?_⟩
    obtain ⟨x, hx, hxz⟩ := Finset.mem_map.mp hz; exact ⟨x, hTC hx, hxz⟩

/-- The canonical Krausz partition `𝒦(K)` of a simple graph `K`, consisting of all maximal
cliques containing an odd triangle together with all edges of `K` not covered by any such clique. -/
@[expose] def canonicalKrauszPartition (K : SimpleGraph α) : Set (Set α) :=
  oddTriangleMaxCliques K ∪
    {C : Set α | ∃ x y : α, K.Adj x y ∧
      (¬ ∃ M ∈ oddTriangleMaxCliques K, x ∈ M ∧ y ∈ M) ∧ C = {x, y}}

/-- Definitional expansion of `PaperLib.SimpleGraph.canonicalKrauszPartition`. -/
lemma canonicalKrauszPartition_def (K : SimpleGraph α) :
    canonicalKrauszPartition K =
      (oddTriangleMaxCliques K ∪
        {C : Set α | ∃ x y : α, K.Adj x y ∧
          (¬ ∃ M ∈ oddTriangleMaxCliques K, x ∈ M ∧ y ∈ M) ∧ C = {x, y}}) :=
  rfl

/-- Graph isomorphisms push `PaperLib.SimpleGraph.canonicalKrauszPartition` forward by image. -/
theorem Iso.canonicalKrauszPartition_image {K₁ : SimpleGraph α} {K₂ : SimpleGraph β}
    (φ : K₁ ≃g K₂) :
    canonicalKrauszPartition K₂ = (fun C ↦ φ '' C) '' canonicalKrauszPartition K₁ := by
  have himg_max := Iso.oddTriangleMaxCliques_image φ
  ext D
  simp only [canonicalKrauszPartition, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro (hM | ⟨x, y, hadj, hno, rfl⟩)
    · rw [himg_max] at hM; obtain ⟨M, hM₁, rfl⟩ := hM; exact ⟨M, Or.inl hM₁, rfl⟩
    · refine ⟨{φ.symm x, φ.symm y}, Or.inr ⟨φ.symm x, φ.symm y,
        φ.symm.map_adj_iff.mpr hadj, ?_, rfl⟩, by ext z; simp [eq_comm]⟩
      rintro ⟨M, hM₁, hx, hy⟩
      exact hno ⟨φ '' M, himg_max ▸ ⟨M, hM₁, rfl⟩,
        ⟨φ.symm x, hx, by simp⟩, ⟨φ.symm y, hy, by simp⟩⟩
  · rintro ⟨C, hC | ⟨x, y, hadj, hno, rfl⟩, rfl⟩
    · left; rw [himg_max]; exact ⟨C, hC, rfl⟩
    · right
      refine ⟨φ x, φ y, φ.map_adj_iff.mpr hadj, ?_, by ext z; simp⟩
      rintro ⟨M', hM', hx, hy⟩; rw [himg_max] at hM'
      obtain ⟨M, hM₁, rfl⟩ := hM'
      obtain ⟨x', hx', hx_eq⟩ := hx; obtain ⟨y', hy', hy_eq⟩ := hy
      exact hno ⟨M, hM₁, (φ.injective hx_eq) ▸ hx', (φ.injective hy_eq) ▸ hy'⟩

private lemma Connected.exists_adj_mem_notMem {G : SimpleGraph V} (hG : G.Connected)
    {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  obtain ⟨p⟩ := hG u v
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons a b c hab p' ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

private lemma exists_notMem_of_five_distinct
    (h5 : ∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (S : Finset V) (hS : S.card ≤ 4) : ∃ u : V, u ∉ S := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, v₅, hpw⟩ := h5
  by_contra hnone; push Not at hnone
  have hsub : [v₁, v₂, v₃, v₄, v₅].toFinset ⊆ S := fun z _ ↦ hnone z
  have h5c : [v₁, v₂, v₃, v₄, v₅].toFinset.card = 5 := by
    rw [List.toFinset_card_of_nodup hpw]; rfl
  have := Finset.card_le_card hsub; omega

private lemma exists_five_distinct_iff_of_fintype [Fintype V] :
    (∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) ↔
      5 ≤ Fintype.card V := by
  classical
  constructor
  · rintro ⟨v₁, v₂, v₃, v₄, v₅, hpw⟩
    have hTcard : [v₁, v₂, v₃, v₄, v₅].toFinset.card = 5 := by
      rw [List.toFinset_card_of_nodup hpw]; rfl
    exact hTcard ▸ Finset.card_le_univ _
  · intro h5
    obtain ⟨e⟩ := Fintype.truncEquivFin V
    refine ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, e.symm ⟨2, by omega⟩,
      e.symm ⟨3, by omega⟩, e.symm ⟨4, by omega⟩, ?_⟩
    simp [List.pairwise_cons, Fin.ext_iff]

/-- In a connected simple graph (finite or infinite) with at least `5` distinct vertices, a
triangle in `G.lineGraph` is an odd triangle if and only if it is a star triangle. -/
theorem isOddTriangle_lineGraph_iff_of_five_distinct {G : SimpleGraph V}
    (hG : G.Connected)
    (h5 : ∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    {T : Finset G.edgeSet} :
    IsOddTriangle G.lineGraph T ↔
      G.lineGraph.IsNClique 3 T ∧ ∃ v : V, (T : Set G.edgeSet) ⊆ starEdges G v := by
  classical
  constructor
  · rintro ⟨hT, e, heT, hodd⟩
    refine ⟨hT, ?_⟩
    rcases triangle_lineGraph_cases hT with
      hstar | ⟨a, b, c, hab, hac, hbc, ha1, ha2, ha3, hT_eq⟩
    · exact hstar
    · exfalso
      have he_not : ∀ {u v : V}, G.Adj u v → (s(u, v) : Sym2 V) = s(a, b) ∨
          (s(u, v) : Sym2 V) = s(a, c) ∨ (s(u, v) : Sym2 V) = s(b, c) →
          ¬ (u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)) := fun huv hmem ⟨hu, hv⟩ ↦
        heT ((hT_eq e).mpr (by
          rcases hmem with h | h | h
          · exact Or.inl (h ▸ (Sym2.mem_and_mem_iff huv.ne).mp ⟨hu, hv⟩)
          · exact Or.inr (Or.inl (h ▸ (Sym2.mem_and_mem_iff huv.ne).mp ⟨hu, hv⟩))
          · exact Or.inr (Or.inr (h ▸ (Sym2.mem_and_mem_iff huv.ne).mp ⟨hu, hv⟩))))
      have hsingle : ∀ {u v w : V} {huv : G.Adj u v} {huw : G.Adj u w},
          u ∈ (e : Sym2 V) → v ∉ (e : Sym2 V) → w ∉ (e : Sym2 V) →
          v ≠ w → u ≠ w → (∀ y : G.edgeSet, y ∈ T ↔
            (y : Sym2 V) = s(u, v) ∨ (y : Sym2 V) = s(u, w) ∨ (y : Sym2 V) = s(v, w)) →
          Even ({y : G.edgeSet | y ∈ T ∧ G.lineGraph.Adj e y}.ncard) := by
        intro u v w huv huw hu hv hw hvw huw' hTy
        have hne : (⟨s(u, v), huv⟩ : G.edgeSet) ≠ ⟨s(u, w), huw⟩ := fun heq ↦ by
          have := congrArg Subtype.val heq; simp only [Sym2.eq_iff] at this
          rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw h; exact huw' h]
        have hset : {y : G.edgeSet | y ∈ T ∧ G.lineGraph.Adj e y} =
            {⟨s(u, v), huv⟩, ⟨s(u, w), huw⟩} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            lineGraph_adj_iff_exists, hTy]
          refine ⟨?_, ?_⟩
          · rintro ⟨h1 | h2 | h3, -, x, hxe, hxy⟩
            · exact Or.inl (Subtype.ext h1)
            · exact Or.inr (Subtype.ext h2)
            · rw [h3, Sym2.mem_iff] at hxy
              exact hxy.elim (fun h ↦ (hv (h ▸ hxe)).elim) (fun h ↦ (hw (h ▸ hxe)).elim)
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, fun h ↦ heT (h ▸ (hTy _).mpr (Or.inl rfl)),
                u, hu, Sym2.mem_mk_left u v⟩
            · exact ⟨Or.inr (Or.inl rfl),
                fun h ↦ heT (h ▸ (hTy _).mpr (Or.inr (Or.inl rfl))),
                u, hu, Sym2.mem_mk_left u w⟩
        rw [hset, Set.ncard_pair hne]; exact even_two
      have heven : Even ({y : G.edgeSet | y ∈ T ∧ G.lineGraph.Adj e y}.ncard) := by
        by_cases ha : a ∈ (e : Sym2 V)
        · exact hsingle (huv := ha1) (huw := ha2) ha
            (fun hb ↦ he_not ha1 (Or.inl rfl) ⟨ha, hb⟩)
            (fun hc ↦ he_not ha2 (Or.inr (Or.inl rfl)) ⟨ha, hc⟩) hbc hac hT_eq
        · by_cases hb : b ∈ (e : Sym2 V)
          · refine hsingle (huv := ha1.symm) (huw := ha3) hb ha
              (fun hc ↦ he_not ha3 (Or.inr (Or.inr rfl)) ⟨hb, hc⟩) hac hbc fun y ↦ ?_
            rw [hT_eq y, Sym2.eq_swap (a := a) (b := b), Sym2.eq_swap (a := a) (b := c)]; tauto
          · by_cases hc : c ∈ (e : Sym2 V)
            · refine hsingle (huv := ha2.symm) (huw := ha3.symm) hc ha hb hab hbc.symm fun y ↦ ?_
              rw [hT_eq y, Sym2.eq_swap (a := a) (b := c), Sym2.eq_swap (a := b) (b := c)]; tauto
            · have hset : {y : G.edgeSet | y ∈ T ∧ G.lineGraph.Adj e y} = ∅ := by
                ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                intro hy hadj; obtain ⟨-, x, hxe, hxy⟩ := lineGraph_adj_iff_exists.mp hadj
                rw [hT_eq] at hy
                rcases hy with hy1 | hy2 | hy3
                · rw [hy1, Sym2.mem_iff] at hxy
                  exact hxy.elim (fun h ↦ ha (h ▸ hxe)) (fun h ↦ hb (h ▸ hxe))
                · rw [hy2, Sym2.mem_iff] at hxy
                  exact hxy.elim (fun h ↦ ha (h ▸ hxe)) (fun h ↦ hc (h ▸ hxe))
                · rw [hy3, Sym2.mem_iff] at hxy
                  exact hxy.elim (fun h ↦ hb (h ▸ hxe)) (fun h ↦ hc (h ▸ hxe))
              rw [hset, Set.ncard_empty]; exact ⟨0, rfl⟩
      exact Nat.not_even_iff_odd.mpr hodd heven
  · rintro ⟨hT, v, hv⟩
    refine ⟨hT, ?_⟩
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := is3Clique_iff.mp hT
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hv (by simp) : e₁ ∈ starEdges G v)
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp (hv (by simp) : e₂ ∈ starEdges G v)
    obtain ⟨w₃, hw₃⟩ := Sym2.mem_iff_exists.mp (hv (by simp) : e₃ ∈ starEdges G v)
    let S : Finset V := {v, w₁, w₂, w₃}
    have hScard : S.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_insert_le _ _ |>.trans (by simp)))))
    obtain ⟨u, huS⟩ := exists_notMem_of_five_distinct h5 S hScard
    obtain ⟨x, hxS, y, hyS, hxy⟩ :=
      Connected.exists_adj_mem_notMem hG (show v ∈ (S : Set V) by simp [S]) huS
    let e : G.edgeSet := ⟨s(x, y), hxy⟩
    have heT : e ∉ ({e₁, e₂, e₃} : Finset G.edgeSet) := fun hmem ↦ hyS (by
      simp only [e, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        hw₁, hw₂, hw₃] at hmem
      rcases hmem with h | h | h <;> have hy_s := h ▸ Sym2.mem_mk_right x y <;>
        simp only [Sym2.mem_iff] at hy_s <;> rcases hy_s with rfl | rfl <;> simp [S])
    refine ⟨e, heT, ?_⟩
    have hmem_e : ∀ z ∈ S, z ∈ (e : Sym2 V) ↔ z = x := fun z hzS ↦
      ⟨fun hz ↦ (Sym2.mem_iff.mp hz).elim id (fun hzy ↦ False.elim (hyS (hzy ▸ hzS))),
       fun hzx ↦ hzx ▸ Sym2.mem_mk_left x y⟩
    have hadj_w : ∀ {ek : G.edgeSet} {wk : V}, (ek : Sym2 V) = s(v, wk) → wk ∈ S →
        ek ≠ e → (G.lineGraph.Adj e ek ↔ v = x ∨ wk = x) := by
      intro ek wk hek hwk hne
      rw [lineGraph_adj_iff_exists]
      refine ⟨fun ⟨_, t, hte, htek⟩ ↦ ?_, fun h ↦ ⟨hne.symm, ?_⟩⟩
      · rw [hek, Sym2.mem_iff] at htek
        rcases htek with rfl | rfl
        · exact Or.inl ((hmem_e t (by simp [S])).mp hte)
        · exact Or.inr ((hmem_e t hwk).mp hte)
      · rcases h with rfl | rfl
        · exact ⟨v, Sym2.mem_mk_left v y, by rw [hek]; exact Sym2.mem_mk_left v wk⟩
        · exact ⟨wk, Sym2.mem_mk_left wk y, by rw [hek]; exact Sym2.mem_mk_right v wk⟩
    have hw₁S : w₁ ∈ S := by simp [S]
    have hw₂S : w₂ ∈ S := by simp [S]
    have hw₃S : w₃ ∈ S := by simp [S]
    have hne1 : e₁ ≠ e := fun h ↦ heT (by simp [h])
    have hne2 : e₂ ≠ e := fun h ↦ heT (by simp [h])
    have hne3 : e₃ ≠ e := fun h ↦ heT (by simp [h])
    have hvw₁ : v ≠ w₁ := (by simpa [hw₁] using e₁.property : G.Adj v w₁).ne
    have hvw₂ : v ≠ w₂ := (by simpa [hw₂] using e₂.property : G.Adj v w₂).ne
    have hvw₃ : v ≠ w₃ := (by simpa [hw₃] using e₃.property : G.Adj v w₃).ne
    have h12' : w₁ ≠ w₂ := fun h ↦ h12.ne (Subtype.ext (by rw [hw₁, hw₂, h]))
    have h13' : w₁ ≠ w₃ := fun h ↦ h13.ne (Subtype.ext (by rw [hw₁, hw₃, h]))
    have h23' : w₂ ≠ w₃ := fun h ↦ h23.ne (Subtype.ext (by rw [hw₂, hw₃, h]))
    have hleaf : ∀ {ea eb ec : G.edgeSet} {wa wb wc : V},
        x = wa → wa ∈ S → v ≠ wa → wa ≠ wb → wa ≠ wc → wb ∈ S → wc ∈ S →
        (ea : Sym2 V) = s(v, wa) → (eb : Sym2 V) = s(v, wb) → (ec : Sym2 V) = s(v, wc) →
        ea ≠ e → eb ≠ e → ec ≠ e →
        ({e₁, e₂, e₃} : Finset G.edgeSet) = {ea, eb, ec} →
        Odd ({z : G.edgeSet |
          z ∈ ({e₁, e₂, e₃} : Finset G.edgeSet) ∧ G.lineGraph.Adj e z}.ncard) := by
      intro ea eb ec wa wb wc hxa hwaS hva hab hac hwb hwc hea heb hec hnea hneb hnec hperm
      subst hxa
      have hset : {z : G.edgeSet |
          z ∈ ({e₁, e₂, e₃} : Finset G.edgeSet) ∧ G.lineGraph.Adj e z} = {ea} := by
        ext z; rw [hperm]
        simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, fun h ↦ ⟨Or.inl h, h ▸ (hadj_w hea hwaS hnea).mpr (Or.inr rfl)⟩⟩
        rintro ⟨rfl | rfl | rfl, h⟩
        · rfl
        · exfalso; exact absurd ((hadj_w heb hwb hneb).mp h) (by simp [hva, hab.symm])
        · exfalso; exact absurd ((hadj_w hec hwc hnec).mp h) (by simp [hva, hac.symm])
      rw [hset, Set.ncard_singleton]; exact odd_one
    rcases (by simpa [S] using hxS : x = v ∨ x = w₁ ∨ x = w₂ ∨ x = w₃) with
      rfl | rfl | rfl | rfl
    · have hset : {z : G.edgeSet |
          z ∈ ({e₁, e₂, e₃} : Finset G.edgeSet) ∧ G.lineGraph.Adj e z} =
          ({e₁, e₂, e₃} : Finset G.edgeSet) := by
        ext z; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl | rfl)
        · exact (hadj_w hw₁ hw₁S hne1).mpr (Or.inl rfl)
        · exact (hadj_w hw₂ hw₂S hne2).mpr (Or.inl rfl)
        · exact (hadj_w hw₃ hw₃S hne3).mpr (Or.inl rfl)
      rw [hset, Set.ncard_coe_finset, hT.card_eq]; exact ⟨1, rfl⟩
    · exact hleaf rfl hw₁S hvw₁ h12' h13' hw₂S hw₃S hw₁ hw₂ hw₃ hne1 hne2 hne3 rfl
    · exact hleaf rfl hw₂S hvw₂ h12'.symm h23' hw₁S hw₃S hw₂ hw₁ hw₃ hne2 hne1 hne3
        (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact hleaf rfl hw₃S hvw₃ h13'.symm h23'.symm hw₁S hw₂S hw₃ hw₁ hw₂ hne3 hne1 hne2
        (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

/-- In a finite connected graph of order at least `5`, a triangle in `G.lineGraph` is an odd
triangle if and only if it is a star triangle. -/
theorem isOddTriangle_lineGraph_iff [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) {T : Finset G.edgeSet} :
    IsOddTriangle G.lineGraph T ↔
      G.lineGraph.IsNClique 3 T ∧ ∃ v : V, (T : Set G.edgeSet) ⊆ starEdges G v :=
  isOddTriangle_lineGraph_iff_of_five_distinct hG (exists_five_distinct_iff_of_fintype.mpr hcard)

private lemma exists_three_distinct_of_three_le_ncard {α : Type*} {s : Set α}
    (hs : s.Finite) (hcard : 3 ≤ s.ncard) :
    ∃ a b c : α, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have hs' : 3 ≤ hs.toFinset.card := by
    simpa [Set.ncard_eq_toFinset_card s hs] using hcard
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hs'
  obtain ⟨a, b, c, hab, hac, hbc, heqt⟩ := Finset.card_eq_three.mp ht
  rw [heqt] at hts
  exact ⟨a, b, c, hs.mem_toFinset.mp (hts (by simp)), hs.mem_toFinset.mp (hts (by simp)),
    hs.mem_toFinset.mp (hts (by simp)), hab, hac, hbc⟩

/-- In a finite connected graph of order at least `5`, the maximal cliques of `G.lineGraph`
containing an odd triangle are precisely the star cliques `starEdges G v` with
`3 ≤ (G.neighborSet v).ncard`. -/
theorem oddTriangleMaxCliques_lineGraph_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) {C : Set G.edgeSet} :
    C ∈ oddTriangleMaxCliques G.lineGraph ↔
      ∃ v : V, 3 ≤ (G.neighborSet v).ncard ∧ C = starEdges G v := by
  classical
  constructor
  · rintro ⟨⟨hC, hmax⟩, T, hT, hTC⟩
    obtain ⟨hT3, v, hv⟩ := (isOddTriangle_lineGraph_iff hG hcard).mp hT
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := is3Clique_iff.mp hT3
    have hsub : C ⊆ starEdges G v :=
      clique_lineGraph_subset_starEdges_of_star_triangle hC
        (hTC (by simp)) (hTC (by simp)) (hTC (by simp)) h12.ne h13.ne h23.ne
        (hv (by simp)) (hv (by simp)) (hv (by simp))
    have hCeq : C = starEdges G v :=
      Set.Subset.antisymm hsub (hmax (isClique_starEdges G v) hsub)
    refine ⟨v, ?_, hCeq⟩
    rw [← ncard_starEdges, ← hCeq]
    have h3 : (({e₁, e₂, e₃} : Finset G.edgeSet) : Set G.edgeSet).ncard ≤ C.ncard :=
      Set.ncard_le_ncard (by simpa using hTC) (Set.toFinite C)
    rw [Set.ncard_coe_finset, hT3.card_eq] at h3; exact h3
  · rintro ⟨v, hdeg, rfl⟩
    have h3 : 3 ≤ (starEdges G v).ncard := by rwa [ncard_starEdges]
    obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩ :=
      exists_three_distinct_of_three_le_ncard (Set.toFinite _) h3
    let T : Finset G.edgeSet := {e₁, e₂, e₃}
    have hT3 : G.lineGraph.IsNClique 3 T := by
      rw [is3Clique_triple_iff]; have hcl := isClique_starEdges G v
      exact ⟨hcl he₁ he₂ h12, hcl he₁ he₃ h13, hcl he₂ he₃ h23⟩
    have hT_sub : (T : Set G.edgeSet) ⊆ starEdges G v := fun e he ↦ by
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he; rcases he with rfl | rfl | rfl <;> assumption
    exact ⟨⟨isClique_starEdges G v, fun D hD hsub ↦
      clique_lineGraph_subset_starEdges_of_star_triangle hD
        (hsub he₁) (hsub he₂) (hsub he₃) h12 h13 h23 he₁ he₂ he₃⟩,
      T, (isOddTriangle_lineGraph_iff hG hcard).mpr ⟨hT3, v, hT_sub⟩, hT_sub⟩

/-- In a finite connected graph of order at least `5`, the canonical Krausz partition
`canonicalKrauszPartition G.lineGraph` consists precisely of the star cliques `starEdges G v`
for vertices `v` of degree at least `2`. -/
theorem canonicalKrauszPartition_lineGraph_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) {C : Set G.edgeSet} :
    C ∈ canonicalKrauszPartition G.lineGraph ↔
      ∃ v : V, 2 ≤ (G.neighborSet v).ncard ∧ C = starEdges G v := by
  classical
  constructor
  · rintro (hM | ⟨e₁, e₂, hadj, hno, rfl⟩)
    · obtain ⟨v, h3, rfl⟩ := (oddTriangleMaxCliques_lineGraph_eq hG hcard).mp hM
      exact ⟨v, by omega, rfl⟩
    · obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
      have hsub : {e₁, e₂} ⊆ starEdges G v := fun e he ↦ by
        rcases he with rfl | rfl <;> assumption
      have h2 : 2 ≤ (G.neighborSet v).ncard := by
        rw [← ncard_starEdges]
        exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
      have hlt3 : (G.neighborSet v).ncard < 3 := by
        by_contra! h3
        exact hno ⟨starEdges G v,
          (oddTriangleMaxCliques_lineGraph_eq hG hcard).mpr ⟨v, h3, rfl⟩, hv₁, hv₂⟩
      have hcard2 : (starEdges G v).ncard = 2 := by rw [ncard_starEdges]; omega
      exact ⟨v, h2, Set.eq_of_subset_of_ncard_le hsub (by rw [hcard2, Set.ncard_pair hne])
        (Set.toFinite _)⟩
  · rintro ⟨v, h2, rfl⟩
    by_cases h3 : 3 ≤ (G.neighborSet v).ncard
    · exact Or.inl ((oddTriangleMaxCliques_lineGraph_eq hG hcard).mpr ⟨v, h3, rfl⟩)
    · right
      have hcard2 : (starEdges G v).ncard = 2 := by rw [ncard_starEdges]; omega
      have hfin : (starEdges G v).Finite := Set.toFinite _
      have hfin2 : hfin.toFinset.card = 2 := by
        simpa [Set.ncard_eq_toFinset_card _ hfin] using hcard2
      obtain ⟨e₁, e₂, hne, hset⟩ := Finset.card_eq_two.mp hfin2
      have hstar_eq : starEdges G v = {e₁, e₂} := by
        ext e; have := Finset.ext_iff.mp hset e; simpa [hfin.mem_toFinset] using this
      have he₁ : e₁ ∈ starEdges G v := by rw [hstar_eq]; simp
      have he₂ : e₂ ∈ starEdges G v := by rw [hstar_eq]; simp
      refine ⟨e₁, e₂, isClique_starEdges G v he₁ he₂ hne, ?_, hstar_eq⟩
      rintro ⟨M, hM, hm₁, hm₂⟩
      obtain ⟨u, h3u, rfl⟩ := (oddTriangleMaxCliques_lineGraph_eq hG hcard).mp hM
      have huv : u ≠ v := fun heq ↦ h3 (heq ▸ h3u)
      have hsub := starEdges_inter_subset (G := G) huv
      exact hne (Subtype.ext ((hsub ⟨hm₁, he₁⟩).trans (hsub ⟨hm₂, he₂⟩).symm))

/-- In a finite connected graph of order at least `5`, `canonicalKrauszPartition G.lineGraph` is a
Krausz partition of `G.lineGraph`. -/
theorem canonicalKrauszPartition_lineGraph_isKrauszPartition [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) :
    IsKrauszPartition G.lineGraph (canonicalKrauszPartition G.lineGraph) := by
  rw [isKrauszPartition_iff_triple]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ hC; obtain ⟨v, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp hC
    exact isClique_starEdges G v
  · intro e₁ e₂ hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
    have hsub : {e₁, e₂} ⊆ starEdges G v := fun e he ↦ by
      rcases he with rfl | rfl <;> assumption
    have h2 : 2 ≤ (G.neighborSet v).ncard := by
      rw [← ncard_starEdges]
      exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
    refine ⟨starEdges G v, ⟨(canonicalKrauszPartition_lineGraph_eq hG hcard).mpr ⟨v, h2, rfl⟩,
        hv₁, hv₂⟩, ?_⟩
    rintro C ⟨hC, hc₁, hc₂⟩
    obtain ⟨u, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp hC
    by_cases huv : u = v
    · rw [huv]
    · have hsub' := starEdges_inter_subset (G := G) huv
      exact False.elim (hne (Subtype.ext
        ((hsub' ⟨hc₁, hv₁⟩).trans (hsub' ⟨hc₂, hv₂⟩).symm)))
  · rintro e C₁ h₁ C₂ h₂ C₃ h₃ he₁ he₂ he₃
    obtain ⟨v₁, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp h₁
    obtain ⟨v₂, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp h₂
    obtain ⟨v₃, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp h₃
    rcases e with ⟨e_val, _⟩
    induction e_val using Sym2.ind with
    | _ a b =>
      simp only [mem_starEdges_iff, Sym2.mem_iff] at he₁ he₂ he₃
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
        rcases he₃ with rfl | rfl <;> simp

private lemma nontrivial_of_five_distinct
    (h5 : ∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) :
    Nontrivial V := by
  obtain ⟨v₁, v₂, _, _, _, hpw⟩ := h5
  exact ⟨⟨v₁, v₂, (List.pairwise_cons.mp hpw).1 v₂ (by simp)⟩⟩

private lemma Connected.exists_edge_mem_starEdges {G : SimpleGraph V}
    (hG : G.Connected) [Nontrivial V] (x : V) : ∃ e : G.edgeSet, e ∈ starEdges G x := by
  obtain ⟨y, hy⟩ := hG.preconnected.exists_adj_of_nontrivial x
  exact ⟨⟨s(x, y), hy⟩, Sym2.mem_mk_left x y⟩

private lemma exists_other_mem_starEdges_of_singleton {G : SimpleGraph V}
    (hG : G.Connected)
    (h5 : ∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    {x u : V} {e : G.edgeSet} (he_eq : (e : Sym2 V) = s(x, u)) (huniq : starEdges G x = {e}) :
    ∃ e' ∈ starEdges G u, e' ≠ e := by
  classical
  let S : Finset V := {x, u}
  obtain ⟨z, hzS⟩ := exists_notMem_of_five_distinct h5 S (Finset.card_le_two.trans (by omega))
  obtain ⟨s, hs, w, hw, hadj⟩ :=
    Connected.exists_adj_mem_notMem hG (show x ∈ (S : Set V) by simp [S]) hzS
  have hs_ne_x : s ≠ x := by
    intro hsx; subst hsx
    have hmem : (⟨s(s, w), hadj⟩ : G.edgeSet) ∈ starEdges G s := Sym2.mem_mk_left s w
    rw [huniq, Set.mem_singleton_iff] at hmem
    have hw_mem : w ∈ s(s, u) := he_eq ▸ ((congrArg Subtype.val hmem) ▸ Sym2.mem_mk_right s w)
    exact hw (by rcases Sym2.mem_iff.mp hw_mem with rfl | rfl <;> simp [S])
  have hsu : s = u := (by simpa [S] using hs : s = x ∨ s = u).resolve_left hs_ne_x
  rw [hsu] at hadj
  refine ⟨⟨s(u, w), hadj⟩, Sym2.mem_mk_left u w, fun h ↦ hw ?_⟩
  have hw_mem : w ∈ s(x, u) := he_eq ▸ ((congrArg Subtype.val h) ▸ Sym2.mem_mk_right u w)
  rcases Sym2.mem_iff.mp hw_mem with rfl | rfl <;> simp [S]

private lemma image_starEdges_subset_of_five_distinct
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (h5₂ : ∃ v₁ v₂ v₃ v₄ v₅ : V₂, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (φ : G₁.lineGraph ≃g G₂.lineGraph) {x : V₁} {e₁ e₂ : G₁.edgeSet}
    (he₁ : e₁ ∈ starEdges G₁ x) (he₂ : e₂ ∈ starEdges G₁ x) (hne : e₁ ≠ e₂) :
    ∃ y : V₂, φ e₁ ∈ starEdges G₂ y ∧ φ e₂ ∈ starEdges G₂ y ∧
      φ '' starEdges G₁ x ⊆ starEdges G₂ y := by
  classical
  have hadj12 : G₁.lineGraph.Adj e₁ e₂ := isClique_starEdges G₁ x he₁ he₂ hne
  obtain ⟨-, y, hy₁, hy₂⟩ := lineGraph_adj_iff_exists.mp (φ.map_adj_iff.mpr hadj12)
  refine ⟨y, hy₁, hy₂, ?_⟩
  rintro f ⟨e, he, rfl⟩
  by_cases h1 : e = e₁
  · exact h1 ▸ hy₁
  · by_cases h2 : e = e₂
    · exact h2 ▸ hy₂
    · let T : Finset G₁.edgeSet := {e₁, e₂, e}
      have hT3 : G₁.lineGraph.IsNClique 3 T := by
        rw [is3Clique_iff]
        exact ⟨e₁, e₂, e, hadj12, isClique_starEdges G₁ x he₁ he (Ne.symm h1),
          isClique_starEdges G₁ x he₂ he (Ne.symm h2), rfl⟩
      have hT_sub : (T : Set G₁.edgeSet) ⊆ starEdges G₁ x := fun z hz ↦ by
        simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hodd₁ : IsOddTriangle G₁.lineGraph T :=
        (isOddTriangle_lineGraph_iff_of_five_distinct hG₁ h5₁).mpr ⟨hT3, x, hT_sub⟩
      have hodd₂ : IsOddTriangle G₂.lineGraph (T.map φ.toEquiv.toEmbedding) :=
        (Iso.isOddTriangle_map_iff φ).mpr hodd₁
      obtain ⟨_, y', hy'⟩ :=
        (isOddTriangle_lineGraph_iff_of_five_distinct hG₂ h5₂).mp hodd₂
      have hy'₁ : φ e₁ ∈ starEdges G₂ y' := hy' (Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨e₁, by simp [T], rfl⟩))
      have hy'₂ : φ e₂ ∈ starEdges G₂ y' := hy' (Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨e₂, by simp [T], rfl⟩))
      have hy_eq : y = y' := by
        by_contra hne_yy'
        have hsub := starEdges_inter_subset (G := G₂) hne_yy'
        exact φ.injective.ne hne (Subtype.ext
          ((hsub ⟨hy₁, hy'₁⟩).trans (hsub ⟨hy₂, hy'₂⟩).symm))
      exact hy_eq ▸ hy' (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e, by simp [T], rfl⟩))

private lemma exists_unique_starEdges_eq_of_both_five_distinct
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (h5₂ : ∃ v₁ v₂ v₃ v₄ v₅ : V₂, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (φ : G₁.lineGraph ≃g G₂.lineGraph) (x : V₁) :
    ∃! y : V₂, φ '' starEdges G₁ x = starEdges G₂ y := by
  have : Nontrivial V₁ := nontrivial_of_five_distinct h5₁
  have deg_ge_two : ∀ (x₀ : V₁) (e₁ e₂ : G₁.edgeSet),
      e₁ ∈ starEdges G₁ x₀ → e₂ ∈ starEdges G₁ x₀ → e₁ ≠ e₂ →
      ∃! y : V₂, φ '' starEdges G₁ x₀ = starEdges G₂ y := by
    intro x₀ e₁ e₂ he1 he2 hne
    obtain ⟨y, hy1, hy2, hsub⟩ :=
      image_starEdges_subset_of_five_distinct hG₁ hG₂ h5₁ h5₂ φ he1 he2 hne
    obtain ⟨x', hx1', hx2', hsub'⟩ := image_starEdges_subset_of_five_distinct
      hG₂ hG₁ h5₂ h5₁ φ.symm hy1 hy2 (φ.injective.ne hne)
    have hxx' : x₀ = x' := by
      by_contra hne_xx'
      have hx1 : e₁ ∈ starEdges G₁ x' := by simpa using hx1'
      have hx2 : e₂ ∈ starEdges G₁ x' := by simpa using hx2'
      have hsub_x := starEdges_inter_subset (G := G₁) hne_xx'
      exact hne (Subtype.ext ((hsub_x ⟨he1, hx1⟩).trans (hsub_x ⟨he2, hx2⟩).symm))
    subst hxx'
    have heq : φ '' starEdges G₁ x₀ = starEdges G₂ y :=
      Set.Subset.antisymm hsub fun f hf ↦
        ⟨φ.symm f, hsub' ⟨f, hf, rfl⟩, φ.apply_symm_apply f⟩
    refine ⟨y, heq, fun y' heq' ↦ ?_⟩
    dsimp only at heq'
    by_contra hyy'
    have hy1' : φ e₁ ∈ starEdges G₂ y' := by rw [← heq']; exact ⟨e₁, he1, rfl⟩
    have hy2' : φ e₂ ∈ starEdges G₂ y' := by rw [← heq']; exact ⟨e₂, he2, rfl⟩
    have hsub_y := starEdges_inter_subset (G := G₂) hyy'
    exact φ.injective.ne hne (Subtype.ext
      ((hsub_y ⟨hy1', hy1⟩).trans (hsub_y ⟨hy2', hy2⟩).symm))
  by_cases hnt : ∃ e₁ e₂ : G₁.edgeSet,
      e₁ ∈ starEdges G₁ x ∧ e₂ ∈ starEdges G₁ x ∧ e₁ ≠ e₂
  · obtain ⟨e₁, e₂, he1, he2, hne⟩ := hnt; exact deg_ge_two x e₁ e₂ he1 he2 hne
  · push Not at hnt
    obtain ⟨e, he⟩ := Connected.exists_edge_mem_starEdges hG₁ x
    have huniq_x : starEdges G₁ x = {e} :=
      Set.ext fun e' ↦ ⟨fun he' ↦ hnt e' e he' he, fun h ↦ h ▸ he⟩
    let u := Sym2.Mem.other (he : x ∈ (e : Sym2 V₁))
    have hxu : s(x, u) = e.val := Sym2.other_spec (he : x ∈ (e : Sym2 V₁))
    obtain ⟨e', he'u, he'ne⟩ :=
      exists_other_mem_starEdges_of_singleton hG₁ h5₁ hxu.symm huniq_x
    have he_u : e ∈ starEdges G₁ u := by
      change u ∈ (e.val : Sym2 V₁); rw [← hxu]; exact Sym2.mem_mk_right x u
    obtain ⟨yu, hyu_eq, -⟩ := deg_ge_two u e e' he_u he'u he'ne.symm
    have hyu_mem : yu ∈ ((φ e).val : Sym2 V₂) := by
      change φ e ∈ starEdges G₂ yu; rw [← hyu_eq]; exact ⟨e, he_u, rfl⟩
    let y := Sym2.Mem.other hyu_mem
    have hy_eq_pair : s(yu, y) = (φ e).val := Sym2.other_spec hyu_mem
    have hy_ne_yu : y ≠ yu := Sym2.other_ne (G₂.not_isDiag_of_mem_edgeSet (φ e).property) hyu_mem
    have hfy : φ e ∈ starEdges G₂ y := by
      change y ∈ ((φ e).val : Sym2 V₂); rw [← hy_eq_pair]; exact Sym2.mem_mk_right yu y
    have hy_uniq : starEdges G₂ y = {φ e} := by
      ext f
      refine ⟨fun hf ↦ ?_, fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hfy⟩
      by_contra hnot_mem
      obtain ⟨x', hx1', hx2', _⟩ := image_starEdges_subset_of_five_distinct
        hG₂ hG₁ h5₂ h5₁ φ.symm hfy hf (Ne.symm hnot_mem)
      have hx'mem : x' ∈ (e.val : Sym2 V₁) := by simpa using hx1'
      rw [← hxu, Sym2.mem_iff] at hx'mem
      rcases hx'mem with hx'eq | hx'eq
      · have hf' : φ.symm f ∈ starEdges G₁ x := by simpa [hx'eq] using hx2'
        rw [huniq_x, Set.mem_singleton_iff] at hf'
        exact hnot_mem (by simpa using congrArg φ hf')
      · have hf' : φ.symm f ∈ starEdges G₁ u := by simpa [hx'eq] using hx2'
        have hsub_y := starEdges_inter_subset (G := G₂) hy_ne_yu
        exact hnot_mem (Subtype.ext ((hsub_y ⟨hf, hyu_eq ▸
          ⟨φ.symm f, hf', by simp⟩⟩).trans (hsub_y ⟨hfy, hyu_mem⟩).symm))
    refine ⟨y, ?_, fun y' hy' ↦ ?_⟩
    · dsimp only; rw [huniq_x, Set.image_singleton, hy_uniq]
    · dsimp only at hy'
      have hmem' : y' ∈ ((φ e).val : Sym2 V₂) := by
        change φ e ∈ starEdges G₂ y'; rw [← hy']; exact ⟨e, he, rfl⟩
      rw [← hy_eq_pair, Sym2.mem_iff] at hmem'
      rcases hmem' with rfl | rfl
      · exfalso
        have hmem_x : φ e' ∈ φ '' starEdges G₁ x :=
          hy'.symm ▸ (hyu_eq ▸ ⟨e', he'u, rfl⟩)
        rw [huniq_x, Set.image_singleton, Set.mem_singleton_iff] at hmem_x
        exact he'ne (φ.injective hmem_x)
      · rfl

private lemma exists_iso_with_lineGraph_eq_of_both_five_distinct
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (h5₂ : ∃ v₁ v₂ v₃ v₄ v₅ : V₂, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (φ : G₁.lineGraph ≃g G₂.lineGraph) :
    ∃ ψ : G₁ ≃g G₂, ψ.lineGraph = φ := by
  have hex₁ := exists_unique_starEdges_eq_of_both_five_distinct hG₁ hG₂ h5₁ h5₂ φ
  have hex₂ := exists_unique_starEdges_eq_of_both_five_distinct hG₂ hG₁ h5₂ h5₁ φ.symm
  let f : V₁ → V₂ := fun x ↦ (hex₁ x).choose
  let g : V₂ → V₁ := fun y ↦ (hex₂ y).choose
  have hf_spec : ∀ x, φ '' starEdges G₁ x = starEdges G₂ (f x) :=
    fun x ↦ (hex₁ x).choose_spec.1
  have hg_spec : ∀ y, φ.symm '' starEdges G₂ y = starEdges G₁ (g y) :=
    fun y ↦ (hex₂ y).choose_spec.1
  let eV : V₁ ≃ V₂ :=
    { toFun := f, invFun := g
      left_inv := fun x ↦ (hex₂ (f x)).unique (hg_spec (f x))
        (by rw [← hf_spec x, Set.image_image]; simp)
      right_inv := fun y ↦ (hex₁ (g y)).unique (hf_spec (g y))
        (by rw [← hg_spec y, Set.image_image]; simp) }
  let ψ : G₁ ≃g G₂ :=
    { toEquiv := eV
      map_rel_iff' := fun {x₁ x₂} ↦ by
        by_cases h12 : x₁ = x₂
        · subst h12; simp
        · rw [← starEdges_inter_nonempty_iff (eV.injective.ne h12),
            ← starEdges_inter_nonempty_iff h12]
          change (starEdges G₂ (f x₁) ∩ starEdges G₂ (f x₂)).Nonempty ↔
            (starEdges G₁ x₁ ∩ starEdges G₁ x₂).Nonempty
          rw [← hf_spec x₁, ← hf_spec x₂,
            ← Set.image_inter φ.injective, Set.image_nonempty] }
  refine ⟨ψ, RelIso.ext fun e ↦ Subtype.ext ?_⟩
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ x₁ x₂ =>
  have hinter : φ ⟨s(x₁, x₂), he⟩ ∈ starEdges G₂ (ψ x₁) ∩ starEdges G₂ (ψ x₂) :=
    ⟨(hf_spec x₁) ▸ ⟨_, Sym2.mem_mk_left x₁ x₂, rfl⟩,
     (hf_spec x₂) ▸ ⟨_, Sym2.mem_mk_right x₁ x₂, rfl⟩⟩
  have hsub := starEdges_inter_subset (ψ.injective.ne he.ne) hinter
  exact (show (ψ.lineGraph ⟨s(x₁, x₂), he⟩ : Sym2 V₂) =
    s(ψ x₁, ψ x₂) from rfl).trans hsub.symm

/-- **Whitney reconstruction for graphs of order at least `5`**: if finite connected simple graphs
`G` and `H` both have at least `5` vertices and isomorphic line graphs, then `G ≃g H`. -/
theorem exists_iso_of_lineGraph_iso_of_five_le [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (h1 : 5 ≤ Fintype.card V₁) (h2 : 5 ≤ Fintype.card V₂)
    (φ : G.lineGraph ≃g H.lineGraph) : Nonempty (G ≃g H) :=
  let ⟨ψ, _⟩ := exists_iso_with_lineGraph_eq_of_both_five_distinct hG hH
    (exists_five_distinct_iff_of_fintype.mpr h1) (exists_five_distinct_iff_of_fintype.mpr h2) φ
  ⟨ψ⟩

end OddTriangles

/-! ### 2. Small Connected Graphs (`|V| ≤ 4`) and Whitney's Isomorphism Theorem -/

section WhitneyTheorem

variable {V V₁ V₂ : Type*}

private def eqGraph4 (G₁ G₂ : SimpleGraph (Fin 4))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : Bool :=
  (decide (G₁.Adj 0 1) == decide (G₂.Adj 0 1)) &&
  (decide (G₁.Adj 0 2) == decide (G₂.Adj 0 2)) &&
  (decide (G₁.Adj 0 3) == decide (G₂.Adj 0 3)) &&
  (decide (G₁.Adj 1 2) == decide (G₂.Adj 1 2)) &&
  (decide (G₁.Adj 1 3) == decide (G₂.Adj 1 3)) &&
  (decide (G₁.Adj 2 3) == decide (G₂.Adj 2 3))

private lemma eq_of_eqGraph4 {G₁ G₂ : SimpleGraph (Fin 4)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : eqGraph4 G₁ G₂ = true) :
    G₁ = G₂ := by
  simp only [eqGraph4, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | (simp [h01, h02, h03, h12, h13, h23]; done)
    | (rw [G₁.adj_comm, G₂.adj_comm]; simp [h01, h02, h03, h12, h13, h23])

private def graphOfBool4 (b0 b1 b2 b3 b4 b5 : Bool) : SimpleGraph (Fin 4) :=
  _root_.SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1 ∧ b0) ∨ (i = 0 ∧ j = 2 ∧ b1) ∨ (i = 0 ∧ j = 3 ∧ b2) ∨
    (i = 1 ∧ j = 2 ∧ b3) ∨ (i = 1 ∧ j = 3 ∧ b4) ∨ (i = 2 ∧ j = 3 ∧ b5)

private local instance instDecidableAdjBool4 (b0 b1 b2 b3 b4 b5 : Bool) :
    DecidableRel (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj :=
  fun _ _ ↦ by unfold graphOfBool4; infer_instance

private def pawGraph : SimpleGraph (Fin 4) := graphOfBool4 true true true true false false
private def diamondGraph : SimpleGraph (Fin 4) := graphOfBool4 true true true true true false

private local instance instDecidableAdjPaw : DecidableRel pawGraph.Adj :=
  fun _ _ ↦ by unfold pawGraph graphOfBool4; infer_instance

private local instance instDecidableAdjDiamond : DecidableRel diamondGraph.Adj :=
  fun _ _ ↦ by unfold diamondGraph graphOfBool4; infer_instance

private local instance instDecidableRelLineGraph {α : Type*} [Fintype α] [DecidableEq α]
    (K : SimpleGraph α) : DecidableRel K.lineGraph.Adj :=
  fun e₁ e₂ ↦ decidable_of_iff
    (e₁ ≠ e₂ ∧ ∃ v : α, v ∈ (e₁.val : Sym2 α) ∧ v ∈ (e₂.val : Sym2 α))
    lineGraph_adj_iff_exists.symm

private def deg4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (v : Fin 4) : ℕ :=
  (if G.Adj v 0 then 1 else 0) + (if G.Adj v 1 then 1 else 0) +
  (if G.Adj v 2 then 1 else 0) + (if G.Adj v 3 then 1 else 0)

private def cswap4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (i j : Fin 4)
    (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
  if deg4 G (σ i) < deg4 G (σ j) then (Equiv.swap i j).trans σ else σ

private def canon4 (b0 b1 b2 b3 b4 b5 : Bool) : Equiv.Perm (Fin 4) :=
  let G := graphOfBool4 b0 b1 b2 b3 b4 b5
  if deg4 G 0 = 2 ∧ deg4 G 1 = 2 ∧ deg4 G 2 = 2 ∧ deg4 G 3 = 2 then
    if !G.Adj 0 1 then Equiv.swap 1 2 else if !G.Adj 0 3 then Equiv.swap 3 2 else 1
  else
    let σ₀ := cswap4 G 1 2 (cswap4 G 1 3 (cswap4 G 0 2 (cswap4 G 2 3 (cswap4 G 0 1 1))))
    if deg4 G (σ₀ 0) = 2 ∧ deg4 G (σ₀ 2) = 1 ∧ !G.Adj (σ₀ 0) (σ₀ 2) then
      (Equiv.swap 2 3).trans σ₀
    else σ₀

private def path4Rep : SimpleGraph (Fin 4) := graphOfBool4 true true false false true false

private local instance instDecidableAdjPath4Rep : DecidableRel path4Rep.Adj := by
  intro i j; unfold path4Rep graphOfBool4; infer_instance

private lemma path4Rep_iso_pathGraph4 : Nonempty (path4Rep ≃g pathGraph 4) :=
  ⟨⟨⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
    fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide⟩⟩

private lemma classify_fin4 (b0 b1 b2 b3 b4 b5 : Bool)
    (hreach : ∀ j : Fin 4, j = 0 ∨ (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj 0 j ∨
      (∃ k : Fin 4, (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj 0 k ∧
        (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj k j) ∨
      (∃ k l : Fin 4, (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj 0 k ∧
        (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj k l ∧
        (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj l j)) :
    let G := graphOfBool4 b0 b1 b2 b3 b4 b5; let σ := canon4 b0 b1 b2 b3 b4 b5
    eqGraph4 (G.comap σ) path4Rep = true ∨ eqGraph4 (G.comap σ) (starGraph 0) = true ∨
    eqGraph4 (G.comap σ) (cycleGraph 4) = true ∨ eqGraph4 (G.comap σ) pawGraph = true ∨
    eqGraph4 (G.comap σ) diamondGraph = true ∨ eqGraph4 (G.comap σ) ⊤ = true := by
  revert b0 b1 b2 b3 b4 b5; decide

private lemma small_connected_classify [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (h4 : Fintype.card V ≤ 4) :
    (Nat.card G.edgeSet = 1 ∧ Nonempty (G ≃g completeGraph (Fin 2))) ∨
    (Nat.card G.edgeSet = 2 ∧ Nonempty (G ≃g starGraph (0 : Fin 3))) ∨
    (Nat.card G.edgeSet = 3 ∧ Nat.card G.lineGraph.edgeSet = 3 ∧
      (Nonempty (G ≃g completeGraph (Fin 3)) ∨ Nonempty (G ≃g starGraph (0 : Fin 4)))) ∨
    (Nat.card G.edgeSet = 3 ∧ Nat.card G.lineGraph.edgeSet = 2 ∧ Nonempty (G ≃g pathGraph 4)) ∨
    (Nat.card G.edgeSet = 4 ∧ Nat.card G.lineGraph.edgeSet = 4 ∧ Nonempty (G ≃g cycleGraph 4)) ∨
    (Nat.card G.edgeSet = 4 ∧ Nat.card G.lineGraph.edgeSet = 5 ∧ Nonempty (G ≃g pawGraph)) ∨
    (Nat.card G.edgeSet = 5 ∧ Nonempty (G ≃g diamondGraph)) ∨
    (Nat.card G.edgeSet = 6 ∧ Nonempty (G ≃g completeGraph (Fin 4))) := by
  classical
  let m := Nat.card G.edgeSet
  have hm_lb : Fintype.card V ≤ m + 1 := by
    simpa [m, Nat.card_eq_fintype_card] using hG.card_vert_le_card_edgeSet_add_one
  have hm_ub : m ≤ (Fintype.card V).choose 2 := card_edgeSet_le_choose_two G
  have hG_line : 2 * Nat.card G.lineGraph.edgeSet = ∑ v : V, G.degree v * (G.degree v - 1) := by
    rw [two_mul_natCard_edgeSet_lineGraph]; simp_rw [G.ncard_neighborSet]
  rcases (show Fintype.card V = 2 ∨ Fintype.card V = 3 ∨ Fintype.card V = 4 by omega) with
    hV | hV | hV
  · have hm1 : m = 1 := by rw [hV] at hm_ub hm_lb; change m ≤ 1 at hm_ub; omega
    have htop : G = ⊤ := eq_top_of_card_edgeFinset_eq_choose_two (by
      rw [← card_edgeSet, ← Nat.card_eq_fintype_card, hV]; exact hm1)
    exact Or.inl ⟨hm1,
      ⟨htop ▸ _root_.SimpleGraph.Iso.completeGraph (Fintype.equivFinOfCardEq hV)⟩⟩
  · have hm23 : m = 2 ∨ m = 3 := by rw [hV] at hm_ub hm_lb; change m ≤ 3 at hm_ub; omega
    rcases hm23 with hm2 | hm3
    · obtain ⟨a, b, hab, _, hne_adj⟩ := exists_unique_nonedge_of_card_edgeFinset (G := G) (by
        rw [← card_edgeSet, ← Nat.card_eq_fintype_card, hV]; change m + 1 = 3; omega)
      have hc_pos : 0 < ({a, b} : Finset V)ᶜ.card := by
        rw [Finset.card_compl, Finset.card_pair hab, hV]; decide
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hc_pos
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hc
      refine Or.inr (Or.inl ⟨hm2, nonempty_iso_of_fin_adj hV ![c, a, b]
        (fin3_vec_inj hc.1 hc.2 hab) ?_⟩)
      intro i j; fin_cases i <;> fin_cases j <;> simp [starGraph_adj, hne_adj,
        hc.1, hc.2, hc.1.symm, hc.2.symm, hab, hab.symm, Sym2.eq_swap]
    · have htop : G = ⊤ := eq_top_of_card_edgeFinset_eq_choose_two (by
        rw [← card_edgeSet, ← Nat.card_eq_fintype_card, hV]; exact hm3)
      have hdeg2 : ∀ v : V, G.degree v = 2 := fun v ↦ by
        have hs : G.neighborFinset v = ({v} : Finset V)ᶜ := by ext w; simp [htop, ne_comm]
        rw [← card_neighborFinset_eq_degree, hs, Finset.card_compl, Finset.card_singleton, hV]
      have hl3 : Nat.card G.lineGraph.edgeSet = 3 := by
        have h2 : 2 * Nat.card G.lineGraph.edgeSet = 6 := by
          rw [hG_line]; simp_rw [hdeg2]; simp [hV]
        omega
      exact Or.inr (Or.inr (Or.inl ⟨hm3, hl3, Or.inl
        ⟨htop ▸ _root_.SimpleGraph.Iso.completeGraph (Fintype.equivFinOfCardEq hV)⟩⟩))
  · let eqv : Fin 4 ≃ V := (Fintype.equivOfCardEq (by simp [hV])).symm
    let G' : SimpleGraph (Fin 4) := G.comap eqv
    have isoG' : G' ≃g G := ⟨eqv, Iff.rfl⟩
    have hG' : G'.Connected := isoG'.connected_iff.mpr hG
    let b0 := decide (G'.Adj 0 1); let b1 := decide (G'.Adj 0 2); let b2 := decide (G'.Adj 0 3)
    let b3 := decide (G'.Adj 1 2); let b4 := decide (G'.Adj 1 3); let b5 := decide (G'.Adj 2 3)
    let B := graphOfBool4 b0 b1 b2 b3 b4 b5
    have hGb : G' = B := by
      ext i j; fin_cases i <;> fin_cases j <;>
        first
        | (simp [b0, b1, b2, b3, b4, b5, B, graphOfBool4, fromRel_adj]; done)
        | (rw [G'.adj_comm]; simp [b0, b1, b2, b3, b4, b5, B, graphOfBool4, fromRel_adj])
    have hreach : ∀ j : Fin 4, j = 0 ∨ B.Adj 0 j ∨ (∃ k : Fin 4, B.Adj 0 k ∧ B.Adj k j) ∨
        (∃ k l : Fin 4, B.Adj 0 k ∧ B.Adj k l ∧ B.Adj l j) := by
      rw [← hGb]; intro j; obtain ⟨p, hp⟩ := hG'.exists_isPath 0 j
      have hlen : p.length < 4 := by simpa using hp.length_lt
      rcases p with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨_, _⟩⟩⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl ⟨_, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, _, h1, h2, h3⟩))
      · simp at hlen; omega
    have mkIso : ∀ {R : SimpleGraph (Fin 4)} [DecidableRel R.Adj],
        eqGraph4 (B.comap (canon4 b0 b1 b2 b3 b4 b5)) R = true → G ≃g R := fun {R} _ hR ↦
      (isoG'.symm.trans ⟨Equiv.refl _, by rw [hGb]; exact fun {_ _} ↦ Iff.rfl⟩).trans
        ((⟨canon4 b0 b1 b2 b3 b4 b5, Iff.rfl⟩ : B.comap _ ≃g B).symm.trans
          ⟨Equiv.refl _, by rw [eq_of_eqGraph4 hR]; exact fun {_ _} ↦ Iff.rfl⟩)
    have card_eq_fin : ∀ {R : SimpleGraph (Fin 4)} [DecidableRel R.Adj], G ≃g R →
        m = R.edgeFinset.card ∧ Nat.card G.lineGraph.edgeSet = R.lineGraph.edgeFinset.card :=
      fun ψ ↦ ⟨by rw [show m = Nat.card G.edgeSet from rfl, Nat.card_congr ψ.lineGraph.toEquiv,
        Nat.card_eq_fintype_card, card_edgeSet],
        by rw [Nat.card_congr ψ.lineGraph.mapEdgeSet, Nat.card_eq_fintype_card, card_edgeSet]⟩
    rcases classify_fin4 b0 b1 b2 b3 b4 b5 hreach with hR | hR | hR | hR | hR | hR
    · obtain ⟨h1, h2⟩ := card_eq_fin (mkIso hR); obtain ⟨ψp⟩ := path4Rep_iso_pathGraph4
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.trans (by decide), h2.trans (by decide),
        ⟨(mkIso hR).trans ψp⟩⟩)))
    · obtain ⟨h1, h2⟩ := card_eq_fin (mkIso hR)
      exact Or.inr (Or.inr (Or.inl ⟨h1.trans (by decide), h2.trans (by decide), Or.inr ⟨mkIso hR⟩⟩))
    · obtain ⟨h1, h2⟩ := card_eq_fin (mkIso hR); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h1.trans (by decide), h2.trans (by decide), ⟨mkIso hR⟩⟩))))
    · obtain ⟨h1, h2⟩ := card_eq_fin (mkIso hR); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h1.trans (by decide), h2.trans (by decide), ⟨mkIso hR⟩⟩)))))
    · obtain ⟨h1, _⟩ := card_eq_fin (mkIso hR); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨h1.trans (by decide), ⟨mkIso hR⟩⟩))))))
    · obtain ⟨h1, _⟩ := card_eq_fin (mkIso hR); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨h1.trans (by decide), ⟨mkIso hR⟩⟩))))))

private lemma card_le_four_of_lineGraph_iso_aux [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (h4 : Fintype.card V₁ ≤ 4) (hL : Nonempty (G.lineGraph ≃g H.lineGraph)) :
    Fintype.card V₂ ≤ 4 := by
  classical
  obtain ⟨φ⟩ := hL
  have hG_deg : ∀ v : V₁, (G.neighborSet v).encard ≤ 3 := fun v ↦ by
    have hsub : G.neighborSet v ⊆ ((({v} : Finset V₁)ᶜ : Finset V₁) : Set V₁) :=
      fun w hw ↦ by simp [((G.mem_neighborSet v w).mp hw).ne']
    have hle : ((({v} : Finset V₁)ᶜ : Finset V₁) : Set V₁).encard ≤ 3 := by
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_compl, Finset.card_singleton]
      exact_mod_cast (by omega : Fintype.card V₁ - 1 ≤ 3)
    exact (Set.encard_le_encard hsub).trans hle
  have hH_cf4 : H.lineGraph.CliqueFree 4 :=
    (cliqueFree_lineGraph_four_of_forall_encard_le_three hG_deg).comap
      φ.symm.toEmbedding.isContained
  have hH_deg3 : ∀ w : V₂, H.degree w ≤ 3 :=
    fun w ↦ Nat.le_of_lt_succ (degree_le_of_cliqueFree_lineGraph_succ hH_cf4 w)
  let m := Nat.card G.edgeSet
  have hm_eq : m = Nat.card H.edgeSet := Nat.card_congr φ.toEquiv
  have hl_eq : Nat.card G.lineGraph.edgeSet = Nat.card H.lineGraph.edgeSet :=
    Nat.card_congr φ.mapEdgeSet
  have hV2_le : Fintype.card V₂ ≤ m + 1 := by
    simpa [hm_eq, Nat.card_eq_fintype_card] using hH.card_vert_le_card_edgeSet_add_one
  by_contra! h5
  have hnt2 : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hH_deg1 : ∀ w : V₂, 1 ≤ H.degree w :=
    fun w ↦ H.degree_pos_iff_nonempty.mpr (hH.preconnected.exists_adj_of_nontrivial w)
  have hm4 : 4 ≤ m := by omega
  have hm_le := card_edgeSet_le_choose_two G
  have hG2 : 2 ≤ Fintype.card V₁ := by
    by_contra h1
    have h0 : (Fintype.card V₁).choose 2 = 0 := by
      rcases (show Fintype.card V₁ = 0 ∨ Fintype.card V₁ = 1 by omega) with h | h <;> simp [h]
    omega
  have hsum_H : ∑ w : V₂, H.degree w = 2 * m := by
    rw [H.sum_degrees_eq_twice_card_edges, ← card_edgeSet,
      ← Nat.card_eq_fintype_card, ← hm_eq]
  have hH_bound := sum_degree_mul_pred_le hH_deg3 hH_deg1
  rw [hsum_H] at hH_bound
  rcases small_connected_classify G hG hG2 h4 with
    ⟨hm1, _⟩ | ⟨hm2, _⟩ | ⟨hm3, _, _⟩ | ⟨hm3, _, _⟩ |
    ⟨hm4', hl4, ⟨g5⟩⟩ | ⟨hm4', hl5, _⟩ | ⟨hm5, ⟨g7⟩⟩ | ⟨hm6, ⟨g8⟩⟩
  all_goals try omega
  · have hcf4 : (cycleGraph 4).CliqueFree 3 := fun t ht ↦ by
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
      have hbad : ∀ x y z : Fin 4, (cycleGraph 4).Adj x y →
          (cycleGraph 4).Adj x z → (cycleGraph 4).Adj y z → False := by decide
      exact hbad a b c hab hac hbc
    have hG_cf3 : G.CliqueFree 3 := hcf4.comap g5.toEmbedding.isContained
    have hdeg4 : ∀ x : Fin 4, ((cycleGraph 4).neighborSet x).encard ≤ 2 := fun x ↦ by
      rw [SimpleGraph.encard_neighborSet]
      have hd : ∀ y : Fin 4, (cycleGraph 4).degree y ≤ 2 := by decide
      exact_mod_cast hd x
    have hG_deg2 : ∀ v : V₁, (G.neighborSet v).encard ≤ 2 := fun v ↦ by
      have himg : g5 '' G.neighborSet v = (cycleGraph 4).neighborSet (g5 v) := by
        ext w; simp only [Set.mem_image, mem_neighborSet]
        exact ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ g5.map_adj_iff.mpr hu, fun hw ↦
          ⟨g5.symm w, g5.map_adj_iff.mp (by simpa using hw), g5.apply_symm_apply w⟩⟩
      rw [← g5.injective.encard_image (G.neighborSet v), himg]; exact hdeg4 (g5 v)
    have hH_cfL3 : H.lineGraph.CliqueFree 3 :=
      (cliqueFree_lineGraph_three_of_cliqueFree_of_encard_le_two hG_cf3 hG_deg2).comap
        φ.symm.toEmbedding.isContained
    have hH_line6 := sum_degree_mul_pred_le
      (fun w ↦ Nat.le_of_lt_succ (degree_le_of_cliqueFree_lineGraph_succ hH_cfL3 w)) hH_deg1
    rw [hsum_H] at hH_line6; omega
  · have h8 : Nat.card G.lineGraph.edgeSet = 8 := by
      rw [Nat.card_congr g7.lineGraph.mapEdgeSet, Nat.card_eq_fintype_card, card_edgeSet]; decide
    omega
  · have h12 : Nat.card G.lineGraph.edgeSet = 12 := by
      rw [Nat.card_congr g8.lineGraph.mapEdgeSet, Nat.card_eq_fintype_card, card_edgeSet]; decide
    omega

/-- If `G` and `H` are finite connected graphs without isolated vertices and
`Fintype.card V₁ ≤ 4`, then `G.lineGraph ≃g H.lineGraph` forces `Fintype.card V₂ ≤ 4`. -/
theorem card_le_four_of_lineGraph_iso [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected) (_hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty)
    (h4 : Fintype.card V₁ ≤ 4) (hL : Nonempty (G.lineGraph ≃g H.lineGraph)) :
    Fintype.card V₂ ≤ 4 :=
  card_le_four_of_lineGraph_iso_aux hG hH h4 hL

/-- A connected simple graph with finitely many edges has finitely many vertices. -/
theorem Connected.finite_of_finite_edgeSet {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) [Finite G.edgeSet] : Finite V := by
  by_cases hsub : Subsingleton V
  · exact Finite.of_subsingleton
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have huniv : (Set.univ : Set V) ⊆ ⋃ e : G.edgeSet, {v : V | v ∈ (e.val : Sym2 V)} := by
      intro v _
      obtain ⟨w, hvw⟩ := (hG.preconnected.support_eq_univ ▸ Set.mem_univ v : v ∈ G.support)
      exact Set.mem_iUnion.mpr ⟨⟨s(v, w), hvw⟩, Sym2.mem_mk_left v w⟩
    have hfin_edge : ∀ e : G.edgeSet, ({v : V | v ∈ (e.val : Sym2 V)}).Finite := by
      rintro ⟨e, _⟩; induction e using Sym2.ind with | _ a b =>
      exact ((Set.finite_singleton b).insert a).subset fun z hz ↦ by
        simpa [Sym2.mem_iff] using hz
    exact Set.finite_univ_iff.mp ((Set.finite_iUnion hfin_edge).subset huniv)

private lemma finite_of_not_five_distinct {α : Type*}
    (h : ¬ ∃ v₁ v₂ v₃ v₄ v₅ : α, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) :
    Finite α := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let f := Infinite.natEmbedding α
  exact h ⟨f 0, f 1, f 2, f 3, f 4, by simp [List.pairwise_cons]⟩

/-- If `G₁` and `G₂` are connected simple graphs with isomorphic line graphs and `G₁` has at
least `5` distinct vertices, then `G₂` also has at least `5` distinct vertices. -/
theorem exists_five_distinct_of_lineGraph_iso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) :
    ∃ v₁ v₂ v₃ v₄ v₅ : V₂, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·) := by
  classical
  by_contra h5₂
  have := finite_of_not_five_distinct h5₂; have := Fintype.ofFinite V₂
  have : Finite G₁.edgeSet := Finite.of_equiv _ φ.symm.toEquiv
  have : Finite V₁ := Connected.finite_of_finite_edgeSet hG₁; have := Fintype.ofFinite V₁
  have hcard5₁ : 5 ≤ Fintype.card V₁ := exists_five_distinct_iff_of_fintype.mp h5₁
  have hcard4₂ : Fintype.card V₂ ≤ 4 := by
    by_contra hgt; exact h5₂ (exists_five_distinct_iff_of_fintype.mpr (by omega))
  exact absurd (card_le_four_of_lineGraph_iso_aux hG₂ hG₁ hcard4₂ ⟨φ.symm⟩) (by omega)

/-- **Strong Whitney Reconstruction (`≥ 5` vertices)**: if `G₁` and `G₂` are connected simple
graphs (finite or infinite, in arbitrary universes) and `G₁` has at least `5` distinct vertices,
then any line-graph isomorphism `φ : G₁.lineGraph ≃g G₂.lineGraph` is induced by a graph
isomorphism `ψ : G₁ ≃g G₂` with `ψ.lineGraph = φ`. -/
theorem exists_iso_with_lineGraph_eq_of_five_le {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) :
    ∃ ψ : G₁ ≃g G₂, ψ.lineGraph = φ :=
  exists_iso_with_lineGraph_eq_of_both_five_distinct hG₁ hG₂ h5₁
    (exists_five_distinct_of_lineGraph_iso hG₁ hG₂ φ h5₁) φ

private lemma nonempty_iso_of_lineGraph_iso_of_card_le_four [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (hG2 : 2 ≤ Fintype.card V₁) (hH2 : 2 ≤ Fintype.card V₂)
    (hG4 : Fintype.card V₁ ≤ 4) (hH4 : Fintype.card V₂ ≤ 4)
    (φ : G.lineGraph ≃g H.lineGraph) :
    Nonempty (G ≃g H) ∨
      (Nonempty (G ≃g completeGraph (Fin 3)) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
      (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g completeGraph (Fin 3))) := by
  have hm : Nat.card G.edgeSet = Nat.card H.edgeSet := Nat.card_congr φ.toEquiv
  have hl : Nat.card G.lineGraph.edgeSet = Nat.card H.lineGraph.edgeSet :=
    Nat.card_congr φ.mapEdgeSet
  rcases small_connected_classify G hG hG2 hG4 with ⟨hm1, ⟨g1⟩⟩ | ⟨hm2, ⟨g2⟩⟩ |
    ⟨hm3, hl3, g3⟩ | ⟨hm3, hl2, ⟨g4⟩⟩ | ⟨hm4, hl4, ⟨g5⟩⟩ | ⟨hm4, hl5, ⟨g6⟩⟩ |
    ⟨hm5, ⟨g7⟩⟩ | ⟨hm6, ⟨g8⟩⟩ <;>
  rcases small_connected_classify H hH hH2 hH4 with ⟨hm1', ⟨h1⟩⟩ | ⟨hm2', ⟨h2⟩⟩ |
    ⟨hm3', hl3', h3⟩ | ⟨hm3', hl2', ⟨h4⟩⟩ | ⟨hm4', hl4', ⟨h5⟩⟩ | ⟨hm4', hl5', ⟨h6⟩⟩ |
    ⟨hm5', ⟨h7⟩⟩ | ⟨hm6', ⟨h8⟩⟩
  all_goals try exact False.elim (by omega)
  · exact Or.inl ⟨g1.trans h1.symm⟩
  · exact Or.inl ⟨g2.trans h2.symm⟩
  · rcases g3 with hG3 | hG3 <;> rcases h3 with hH3 | hH3
    · obtain ⟨g⟩ := hG3; obtain ⟨h⟩ := hH3; exact Or.inl ⟨g.trans h.symm⟩
    · exact Or.inr (Or.inl ⟨hG3, hH3⟩)
    · exact Or.inr (Or.inr ⟨hG3, hH3⟩)
    · obtain ⟨g⟩ := hG3; obtain ⟨h⟩ := hH3; exact Or.inl ⟨g.trans h.symm⟩
  · exact Or.inl ⟨g4.trans h4.symm⟩
  · exact Or.inl ⟨g5.trans h5.symm⟩
  · exact Or.inl ⟨g6.trans h6.symm⟩
  · exact Or.inl ⟨g7.trans h7.symm⟩
  · exact Or.inl ⟨g8.trans h8.symm⟩

private noncomputable def lineGraph_k3_iso_star4 :
    (completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph :=
  completeGraphFinThreeIsoLineGraph.symm.trans completeGraphFinThreeIsoLineGraphStarGraphFinFour

private lemma edgeSet_false_of_card_eq_one {U : Type*} [Fintype U] {K : SimpleGraph U}
    (hc : Fintype.card U = 1) (e : K.edgeSet) : False := by
  rcases e with ⟨q, hq⟩; induction q using Sym2.ind with | _ a b =>
  exact hq.ne (((@Fintype.card_le_one_iff_subsingleton U _).mp (by omega)).elim a b)

/-- **Whitney's isomorphism theorem (connected form, finite or infinite)**: for connected simple
graphs `G` and `H` (finite or infinite, across arbitrary universes), `G.lineGraph ≃g H.lineGraph`
if and only if `G ≃g H` or `{G, H} = {K_3, K_{1,3}}`. -/
theorem lineGraph_iso_iff_of_connected {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected) :
    Nonempty (G.lineGraph ≃g H.lineGraph) ↔
      Nonempty (G ≃g H) ∨
        (Nonempty (G ≃g completeGraph (Fin 3)) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
        (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g completeGraph (Fin 3))) := by
  constructor
  · rintro ⟨φ⟩
    by_cases h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)
    · obtain ⟨ψ, -⟩ := exists_iso_with_lineGraph_eq_of_five_le hG hH φ h5₁; exact Or.inl ⟨ψ⟩
    · have h5₂ : ¬ ∃ v₁ v₂ v₃ v₄ v₅ : V₂, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·) :=
        fun h ↦ h5₁ (exists_five_distinct_of_lineGraph_iso hH hG φ.symm h)
      have := finite_of_not_five_distinct h5₁; have := finite_of_not_five_distinct h5₂
      classical
      have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
      have hG4 : Fintype.card V₁ ≤ 4 := by
        by_contra hgt; exact h5₁ (exists_five_distinct_iff_of_fintype.mpr (by omega))
      have hH4 : Fintype.card V₂ ≤ 4 := by
        by_contra hgt; exact h5₂ (exists_five_distinct_iff_of_fintype.mpr (by omega))
      have h1_pos : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr hG.nonempty
      have h2_pos : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr hH.nonempty
      by_cases c1 : Fintype.card V₁ = 1
      · by_cases c2 : Fintype.card V₂ = 1
        · exact Or.inl ⟨{
            toEquiv := Fintype.equivOfCardEq (c1.trans c2.symm)
            map_rel_iff' := fun {a b} ↦ by
              have ha : a = b :=
                ((@Fintype.card_le_one_iff_subsingleton V₁ _).mp (by omega)).elim a b
              subst ha; simp }⟩
        · have : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨w, hw⟩ := hH.preconnected.exists_adj_of_nontrivial (Classical.arbitrary V₂)
          exact False.elim (edgeSet_false_of_card_eq_one c1 (φ.symm ⟨s(_, w), hw⟩))
      · by_cases c2 : Fintype.card V₂ = 1
        · have : Nontrivial V₁ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨v, hv⟩ := hG.preconnected.exists_adj_of_nontrivial (Classical.arbitrary V₁)
          exact False.elim (edgeSet_false_of_card_eq_one c2 (φ ⟨s(_, v), hv⟩))
        · exact nonempty_iso_of_lineGraph_iso_of_card_le_four hG hH (by omega) (by omega)
            hG4 hH4 φ
  · rintro (he | ⟨⟨eG⟩, ⟨eH⟩⟩ | ⟨⟨eG⟩, ⟨eH⟩⟩)
    · obtain ⟨e⟩ := he; exact ⟨e.lineGraph⟩
    · exact ⟨(eG.lineGraph.trans lineGraph_k3_iso_star4).trans eH.lineGraph.symm⟩
    · exact ⟨(eG.lineGraph.trans lineGraph_k3_iso_star4.symm).trans eH.lineGraph.symm⟩

/-- **Whitney's isomorphism theorem (preconnected form)**: for finite preconnected simple graphs
`G` and `H` with no isolated vertices, `G.lineGraph ≃g H.lineGraph` if and only if `G ≃g H` or
`{G, H} = {K_3, K_{1,3}}`. -/
theorem lineGraph_iso_iff_of_preconnected [Finite V₁] [Finite V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Preconnected) (hH : H.Preconnected)
    (hG_iso : ∀ v : V₁, (G.neighborSet v).Nonempty)
    (hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty) :
    Nonempty (G.lineGraph ≃g H.lineGraph) ↔
      Nonempty (G ≃g H) ∨
        (Nonempty (G ≃g completeGraph (Fin 3)) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
        (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g completeGraph (Fin 3))) := by
  by_cases hE₁ : IsEmpty V₁
  · constructor
    · rintro ⟨φ⟩
      have hE_edge : IsEmpty H.edgeSet := Equiv.isEmpty φ.symm.toEquiv
      have hE₂ : IsEmpty V₂ := ⟨fun w ↦ by
        obtain ⟨w', hw'⟩ := hH_iso w; exact hE_edge.false ⟨s(w, w'), hw'⟩⟩
      exact Or.inl ⟨⟨Equiv.equivOfIsEmpty V₁ V₂, fun {a} ↦ isEmptyElim a⟩⟩
    · rintro (he | ⟨⟨eG⟩, _⟩ | ⟨⟨eG⟩, _⟩)
      · obtain ⟨e⟩ := he; exact ⟨e.lineGraph⟩
      · exact False.elim (hE₁.false (eG.symm 0))
      · exact False.elim (hE₁.false (eG.symm 0))
  · rw [not_isEmpty_iff] at hE₁
    by_cases hE₂ : IsEmpty V₂
    · constructor
      · rintro ⟨φ⟩
        obtain ⟨v⟩ := hE₁; obtain ⟨v', hv'⟩ := hG_iso v
        have hE_edge : IsEmpty G.edgeSet := Equiv.isEmpty φ.toEquiv
        exact False.elim (hE_edge.false ⟨s(v, v'), hv'⟩)
      · rintro (he | ⟨_, ⟨eH⟩⟩ | ⟨_, ⟨eH⟩⟩)
        · obtain ⟨e⟩ := he; exact ⟨e.lineGraph⟩
        · exact False.elim (hE₂.false (eH.symm 0))
        · exact False.elim (hE₂.false (eH.symm 0))
    · rw [not_isEmpty_iff] at hE₂
      obtain ⟨_, _⟩ := ‹Finite V₁›; obtain ⟨_, _⟩ := ‹Finite V₂›
      exact lineGraph_iso_iff_of_connected ⟨hG⟩ ⟨hH⟩

/-- **Whitney's isomorphism theorem**: for finite connected simple graphs `G` and `H` with no
isolated vertices, `G.lineGraph ≃g H.lineGraph` if and only if `G ≃g H` or
`{G, H} = {K_3, K_{1,3}}`. -/
theorem lineGraph_iso_iff [Finite V₁] [Finite V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (hG_iso : ∀ v : V₁, (G.neighborSet v).Nonempty)
    (hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty) :
    Nonempty (G.lineGraph ≃g H.lineGraph) ↔
      Nonempty (G ≃g H) ∨
        (Nonempty (G ≃g completeGraph (Fin 3)) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
        (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g completeGraph (Fin 3))) :=
  lineGraph_iso_iff_of_preconnected hG.preconnected hH.preconnected hG_iso hH_iso

/-- **Whitney's isomorphism theorem (`cycleGraph 3` form, finite or infinite)**: if `G₁`
and `G₂` are connected simple graphs (finite or infinite, across arbitrary universes) with
isomorphic line graphs and `{G₁, G₂}` is not `{cycleGraph 3, starGraph (0 : Fin 4)}`, then
`G₁ ≃g G₂`. -/
theorem iso_of_lineGraph_iso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (hnot₁ :
      ¬ (Nonempty (G₁ ≃g cycleGraph 3) ∧ Nonempty (G₂ ≃g starGraph (0 : Fin 4))))
    (hnot₂ :
      ¬ (Nonempty (G₁ ≃g starGraph (0 : Fin 4)) ∧ Nonempty (G₂ ≃g cycleGraph 3))) :
    Nonempty (G₁ ≃g G₂) := by
  have hcyc : cycleGraph 3 = completeGraph (Fin 3) := cycleGraph_three_eq_top
  rcases (lineGraph_iso_iff_of_connected hG₁ hG₂).mp ⟨φ⟩ with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · exact False.elim (hnot₁ ⟨hcyc ▸ h1, h2⟩)
  · exact False.elim (hnot₂ ⟨h1, hcyc ▸ h2⟩)

private lemma reachable_of_mem_same_edge {U : Type*} {K : SimpleGraph U}
    {e : K.edgeSet} {x y : U} (hx : x ∈ (e.val : Sym2 U)) (hy : y ∈ (e.val : Sym2 U)) :
    K.Reachable x y := by
  rcases e with ⟨q, hq⟩; induction q using Sym2.ind with | _ a b =>
  have hab : K.Adj a b := K.mem_edgeSet.mp hq
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
    first | exact Reachable.refl _ | exact hab.reachable | exact hab.symm.reachable

private lemma reachable_of_lineGraph_walk {U : Type*} {K : SimpleGraph U}
    {e₁ e₂ : K.edgeSet} (P : K.lineGraph.Walk e₁ e₂) :
    ∀ {x y : U}, x ∈ (e₁.val : Sym2 U) → y ∈ (e₂.val : Sym2 U) → K.Reachable x y := by
  induction P with
  | nil => exact fun hx hy ↦ reachable_of_mem_same_edge hx hy
  | cons hd _ ih =>
    intro x y hx hy; obtain ⟨_, z, hz₁, hz₂⟩ := lineGraph_adj_iff_exists.mp hd
    exact (reachable_of_mem_same_edge hx hz₁).trans (ih hz₂ hy)

private lemma connected_of_lineGraph_connected {U : Type*} {K : SimpleGraph U}
    (hcov : ∀ u : U, ∃ e : K.edgeSet, u ∈ (e.val : Sym2 U))
    (hL : K.lineGraph.Connected) : K.Connected := by
  obtain ⟨⟨q₀, _⟩⟩ := hL.nonempty
  have hne_U : Nonempty U := by induction q₀ using Sym2.ind with | _ a _ => exact ⟨a⟩
  refine K.connected_iff.mpr ⟨fun x y ↦ ?_, hne_U⟩
  obtain ⟨e₁, hx₁⟩ := hcov x; obtain ⟨e₂, hy₂⟩ := hcov y
  obtain ⟨P⟩ := hL e₁ e₂; exact reachable_of_lineGraph_walk P hx₁ hy₂

/-- **Subgraph containment from induced line-graph containment**: if `G` and `H` are connected
simple graphs (finite or infinite), `H.lineGraph ≇ (cycleGraph 3).lineGraph`, and
`H.lineGraph ⊴ G.lineGraph`, then `H ⊑ G`. -/
theorem isContained_of_isIndContained_lineGraph {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected)
    (hnotH : ¬ Nonempty (H.lineGraph ≃g (cycleGraph 3).lineGraph))
    (hind : H.lineGraph ⊴ G.lineGraph) :
    H ⊑ G := by
  obtain ⟨emb⟩ := hind
  by_cases heH : H.edgeSet.Nonempty
  · let U := {v : V // ∃ d : H.edgeSet, v ∈ ((emb d).val : Sym2 V)}
    let G₀ : SimpleGraph U := {
      Adj := fun u₁ u₂ ↦ ∃ d : H.edgeSet, (emb d).val = s(u₁.val, u₂.val)
      symm := ⟨fun _ _ ⟨d, hd⟩ ↦ ⟨d, hd.trans Sym2.eq_swap⟩⟩
      loopless := ⟨fun u ⟨d, hd⟩ ↦ G.not_isDiag_of_mem_edgeSet (emb d).property
        (hd ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩ }
    let c₀ : _root_.SimpleGraph.Copy G₀ G :=
      ⟨⟨Subtype.val, fun {_ _} ⟨d, hd⟩ ↦ G.mem_edgeSet.mp (hd ▸ (emb d).property)⟩,
        Subtype.val_injective⟩
    have hmem_G₀ : ∀ q : Sym2 U,
        q ∈ G₀.edgeSet ↔ ∃ d : H.edgeSet, (emb d).val = q.map Subtype.val := by
      intro q; induction q using Sym2.ind with | _ u₁ u₂ => simp [mem_edgeSet, G₀]
    let ψ_fun : H.edgeSet → G₀.edgeSet := fun d ↦
      ⟨(emb d).val.attachWith (fun v hv ↦ ⟨d, hv⟩),
        (hmem_G₀ _).mpr ⟨d, (Sym2.attachWith_map_subtypeVal _).symm⟩⟩
    have hψ_map : ∀ d : H.edgeSet, ((ψ_fun d).val).map Subtype.val = (emb d).val :=
      fun _ ↦ Sym2.attachWith_map_subtypeVal _
    have hψ_inj : Function.Injective ψ_fun := fun d₁ d₂ h ↦ emb.injective (by
      ext1; rw [← hψ_map d₁, ← hψ_map d₂, congrArg Subtype.val h])
    have hψ_surj : Function.Surjective ψ_fun := by
      rintro ⟨q, hq⟩; obtain ⟨d, hd⟩ := (hmem_G₀ q).mp hq
      exact ⟨d, Subtype.ext (Sym2.map.injective Subtype.val_injective ((hψ_map d).trans hd))⟩
    let ψ : H.lineGraph ≃g G₀.lineGraph := {
      toEquiv := Equiv.ofBijective ψ_fun ⟨hψ_inj, hψ_surj⟩
      map_rel_iff' := fun {d₁ d₂} ↦ by
        change G₀.lineGraph.Adj (ψ_fun d₁) (ψ_fun d₂) ↔ H.lineGraph.Adj d₁ d₂
        rw [← emb.map_rel_iff, lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
        refine ⟨fun ⟨hne, u, hu₁, hu₂⟩ ↦
            ⟨fun h ↦ hne (congrArg ψ_fun (emb.injective h)), u.val,
              by rw [← hψ_map d₁]; exact Sym2.mem_map.mpr ⟨_, hu₁, rfl⟩,
              by rw [← hψ_map d₂]; exact Sym2.mem_map.mpr ⟨_, hu₂, rfl⟩⟩,
          fun ⟨hne, v, hv₁, hv₂⟩ ↦ ?_⟩
        refine ⟨fun h ↦ hne (congrArg emb (hψ_inj h)), ⟨v, d₁, hv₁⟩, ?_, ?_⟩
        · obtain ⟨u, hu, hval⟩ := Sym2.mem_map.mp ((hψ_map d₁).symm ▸ hv₁)
          exact (Subtype.ext hval : u = ⟨v, d₁, hv₁⟩) ▸ hu
        · obtain ⟨u, hu, hval⟩ := Sym2.mem_map.mp ((hψ_map d₂).symm ▸ hv₂)
          exact (Subtype.ext hval : u = ⟨v, d₁, hv₁⟩) ▸ hu }
    have hG₀_conn : G₀.Connected := connected_of_lineGraph_connected (by
      rintro ⟨v, d, hv⟩; obtain ⟨u, hu, hval⟩ := Sym2.mem_map.mp ((hψ_map d).symm ▸ hv)
      exact ⟨ψ_fun d, (Subtype.ext hval : u = ⟨v, d, hv⟩) ▸ hu⟩)
      (ψ.connected_iff.mp (Connected.lineGraph hH heH))
    have hnot_tri : ¬ Nonempty (H ≃g cycleGraph 3) := fun ⟨e⟩ ↦ hnotH ⟨e.lineGraph⟩
    have hnot_star : ¬ Nonempty (H ≃g starGraph (0 : Fin 4)) := fun ⟨e⟩ ↦ by
      have hcyc : cycleGraph 3 = completeGraph (Fin 3) := cycleGraph_three_eq_top
      exact hnotH ⟨e.lineGraph.trans (hcyc ▸ lineGraph_k3_iso_star4.symm)⟩
    obtain ⟨α⟩ := iso_of_lineGraph_iso hG₀_conn hH ψ.symm
      (fun ⟨_, h2⟩ ↦ hnot_star h2) (fun ⟨_, h2⟩ ↦ hnot_tri h2)
    exact ⟨c₀.comp α.symm.toCopy⟩
  · rw [Set.not_nonempty_iff_eq_empty] at heH
    have hsub : Subsingleton W := ⟨fun w₁ w₂ ↦ by
      by_contra hne; obtain ⟨p⟩ := hH w₁ w₂
      cases p with
      | nil => exact hne rfl
      | @cons _ u _ hadj _ =>
        have hm := H.mem_edgeSet.mpr hadj; rw [heH] at hm; exact hm⟩
    obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨⟨⟨fun _ ↦ v₀, fun {a b} hadj ↦ False.elim (by
      have hm := H.mem_edgeSet.mpr hadj; rw [heH] at hm; exact hm)⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- **Connected vertex-count bound**: if finite connected graphs `G` and `H` have no isolated
vertices, `G.lineGraph ≃g H.lineGraph`, and `G ≇ starGraph (0 : Fin 4)`, then
`Fintype.card V₁ ≤ Fintype.card V₂`. -/
theorem card_le_of_lineGraph_iso [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (hG_iso : ∀ v : V₁, (G.neighborSet v).Nonempty)
    (hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty)
    (hL : Nonempty (G.lineGraph ≃g H.lineGraph))
    (hno : IsEmpty (G ≃g starGraph (0 : Fin 4))) :
    Fintype.card V₁ ≤ Fintype.card V₂ := by
  rcases (lineGraph_iso_iff hG hH hG_iso hH_iso).mp hL with he | ⟨hG3, hH3⟩ | ⟨hG3, -⟩
  · obtain ⟨e⟩ := he; exact le_of_eq e.card_eq
  · obtain ⟨eG⟩ := hG3; obtain ⟨eH⟩ := hH3
    have h1 : Fintype.card V₁ = 3 := by simpa using eG.card_eq
    have h2 : Fintype.card V₂ = 4 := by simpa using eH.card_eq
    omega
  · obtain ⟨eG⟩ := hG3; exact False.elim (hno.false eG)

end WhitneyTheorem

/-! ### 3. Disconnected Vertex-Count Rigidity -/

section DisconnectedExtension

variable {V₁ V₂ : Type*}

/-- **Disconnected vertex-count bound**: if finite simple graphs `G` and `H` have no isolated
vertices, `G.lineGraph ≃g H.lineGraph`, and no connected component of `G` is isomorphic to
`starGraph (0 : Fin 4)`, then `Fintype.card V₁ ≤ Fintype.card V₂`. -/
theorem card_le_of_lineGraph_iso_of_not_isIsolated [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG_iso : ∀ v : V₁, (G.neighborSet v).Nonempty)
    (hH_iso : ∀ w : V₂, (H.neighborSet w).Nonempty)
    (hL : Nonempty (G.lineGraph ≃g H.lineGraph))
    (hno : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g starGraph (0 : Fin 4))) :
    Fintype.card V₁ ≤ Fintype.card V₂ := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ c : G.ConnectedComponent, Fintype c := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ d : H.ConnectedComponent, Fintype d := fun _ ↦ Fintype.ofFinite _
  obtain ⟨φ⟩ := hL
  let eG := ConnectedComponent.lineGraphEquiv G hG_iso
  let eH := ConnectedComponent.lineGraphEquiv H hH_iso
  let ψ : G.ConnectedComponent ≃ H.ConnectedComponent :=
    (eG.trans φ.connectedComponentEquiv).trans eH.symm
  have hcomp_iso : ∀ c : G.ConnectedComponent,
      Nonempty ((c.toSimpleGraph).lineGraph ≃g ((ψ c).toSimpleGraph).lineGraph) := fun c ↦ by
    let d₁ := eG c; let d₂ := φ.connectedComponentEquiv d₁
    have hd₂ : eH (ψ c) = d₂ := eH.apply_symm_apply _
    let mid : d₁.toSimpleGraph ≃g d₂.toSimpleGraph :=
      { toEquiv := _root_.SimpleGraph.ConnectedComponent.isoEquivSupp φ d₁
        map_rel_iff' := fun {a b} ↦ φ.map_rel_iff }
    exact ⟨((ConnectedComponent.lineGraphIso G hG_iso c).trans mid).trans
      (hd₂ ▸ (ConnectedComponent.lineGraphIso H hH_iso (ψ c)).symm)⟩
  have hcard_le : ∀ c : G.ConnectedComponent, Fintype.card c ≤ Fintype.card (ψ c) := fun c ↦
    card_le_of_lineGraph_iso c.connected_toSimpleGraph (ψ c).connected_toSimpleGraph
      (fun ⟨v, hv⟩ ↦ by
        obtain ⟨u, hu⟩ := hG_iso v; exact ⟨⟨u, (c.mem_supp_congr_adj hu).mp hv⟩, hu⟩)
      (fun ⟨w, hw⟩ ↦ by
        obtain ⟨u, hu⟩ := hH_iso w
        exact ⟨⟨u, ((ψ c).mem_supp_congr_adj hu).mp hw⟩, hu⟩)
      (hcomp_iso c) (hno c)
  calc Fintype.card V₁ = Fintype.card (Σ c : G.ConnectedComponent, c) :=
        Fintype.card_congr G.verticesEquivSigmaConnectedComponent
    _ = ∑ c : G.ConnectedComponent, Fintype.card c := Fintype.card_sigma
    _ ≤ ∑ c : G.ConnectedComponent, Fintype.card (ψ c) :=
        Finset.sum_le_sum fun c _ ↦ hcard_le c
    _ = ∑ d : H.ConnectedComponent, Fintype.card d := Fintype.sum_equiv ψ _ _ (fun _ ↦ rfl)
    _ = Fintype.card (Σ d : H.ConnectedComponent, d) := (Fintype.card_sigma).symm
    _ = Fintype.card V₂ := (Fintype.card_congr H.verticesEquivSigmaConnectedComponent).symm

end DisconnectedExtension

section Witnesses

/-- Positive `[Nontrivial]` exception witness: `(completeGraph (Fin 3)).lineGraph` and
`(starGraph (0 : Fin 4)).lineGraph` are isomorphic while `completeGraph (Fin 3)` and
`starGraph (0 : Fin 4)` are non-isomorphic. -/
theorem lineGraph_completeGraph_fin_three_iso_starGraph_fin_four :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 4) ∧
      Nonempty ((completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph) ∧
      IsEmpty (completeGraph (Fin 3) ≃g starGraph (0 : Fin 4)) :=
  ⟨inferInstance, inferInstance,
    ⟨completeGraphFinThreeIsoLineGraph.symm.trans
      completeGraphFinThreeIsoLineGraphStarGraphFinFour⟩,
    ⟨fun e ↦ by have := e.card_eq; simp at this⟩⟩

/-- A `5`-vertex non-regular connected graph (`K_{1,4}` plus one edge between two leaves)
witnessing Whitney rigidity on `5` vertices. -/
@[expose] def fiveVertexRigidityGraph : SimpleGraph (Fin 5) :=
  _root_.SimpleGraph.mk (fun x y ↦ x ≠ y ∧ ((x = 0 ∨ y = 0) ∨ s(x, y) = s(1, 2)))

/-- Decidable adjacency on `PaperLib.SimpleGraph.fiveVertexRigidityGraph`. -/
instance instDecidableRelFiveVertexRigidityGraphAdj : DecidableRel fiveVertexRigidityGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ((x = 0 ∨ y = 0) ∨ s(x, y) = s(1, 2))))

/-- `fiveVertexRigidityGraph` is connected with no isolated vertices. -/
theorem connected_fiveVertexRigidityGraph :
    fiveVertexRigidityGraph.Connected ∧
      ∀ v : Fin 5, (fiveVertexRigidityGraph.neighborSet v).Nonempty := by
  have hle : starGraph (0 : Fin 5) ≤ fiveVertexRigidityGraph := fun _ _ ⟨hne, hor⟩ ↦
    ⟨hne, Or.inl hor⟩
  have hconn : fiveVertexRigidityGraph.Connected := (connected_starGraph (0 : Fin 5)).mono hle
  have hnt : Nontrivial (Fin 5) := inferInstance
  exact ⟨hconn, fun v ↦ hconn.preconnected.exists_adj_of_nontrivial v⟩

/-- Positive `[Nontrivial]` rigidity witness on `5` vertices: any finite connected graph `H`
without isolated vertices whose line graph is isomorphic to `fiveVertexRigidityGraph.lineGraph`
is isomorphic to `fiveVertexRigidityGraph`. -/
theorem fiveVertexRigidityGraph_rigidity {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.Connected) (hH_iso : ∀ w : W, (H.neighborSet w).Nonempty)
    (hL : Nonempty (fiveVertexRigidityGraph.lineGraph ≃g H.lineGraph)) :
    Nontrivial (Fin 5) ∧ Nonempty (fiveVertexRigidityGraph ≃g H) := by
  refine ⟨inferInstance, ?_⟩
  rcases (lineGraph_iso_iff connected_fiveVertexRigidityGraph.1 hH
      connected_fiveVertexRigidityGraph.2 hH_iso).mp hL with
    he | ⟨⟨eG⟩, -⟩ | ⟨⟨eG⟩, -⟩
  · exact he
  · have := eG.card_eq; simp at this
  · have := eG.card_eq; simp at this

/-- Negative `[Nontrivial]` separation witness: `fiveVertexRigidityGraph.lineGraph` is not
isomorphic to `(pathGraph 5).lineGraph`. -/
theorem isEmpty_fiveVertexRigidityGraph_lineGraph_iso_pathGraph_five :
    Nontrivial (Fin 5) ∧
      IsEmpty (fiveVertexRigidityGraph.lineGraph ≃g (pathGraph 5).lineGraph) := by
  refine ⟨inferInstance, ⟨fun φ ↦ ?_⟩⟩
  have h1 : fiveVertexRigidityGraph.edgeFinset.card = 5 := by decide
  have h2 : (pathGraph 5).edgeFinset.card = 4 := by decide
  rw [← card_edgeSet] at h1 h2
  have heq := Fintype.card_congr φ.toEquiv
  omega

end Witnesses

end PaperLib.SimpleGraph
