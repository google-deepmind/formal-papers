module

public import PaperLib.Combinatorics.EdgeColoring.TotalColoring

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring

/-!
# Adjacent-Vertex-Distinguishing Total Colorings

This module develops *adjacent-vertex-distinguishing (AVD) total colorings* of simple graphs on
Mathlib's `SimpleGraph.Coloring` and `SimpleGraph.totalGraph`. For a total coloring
`c : G.totalGraph.Coloring α` and vertex `v : V`,
`G.totalColorSet c v := c '' G.totalGraphStarClique v` collects the colors of `v` and all incident
edges, while `G.edgeColorSet c v` collects the incident edge colors. A total coloring `c` is
*adjacent-vertex-distinguishing* (`G.IsAvdTotalColoring c`) if
`G.totalColorSet c u ≠ G.totalColorSet c v` whenever `G.Adj u v`.

We define AVD `k`-total-colorability (`G.AvdTotalColorable k`) and the AVD total chromatic number
(`G.avdTotalChromaticNumber : ℕ∞`), establish the lower bounds `χ''(G) ≤ χ''_a(G)`,
`Δ(G) + 1 ≤ χ''_a(G)`, and `Δ(G) + 2 ≤ χ''_a(G)` for adjacent maximum-degree vertices, formalize
`IsClassOne`, `IsClassTwo`, `IsTotalType`, `IsAvdTotalType`, `TotalColoringConjecture`, and
`AvdTotalColoringConjecture`, prove the Tian–Wang (2015) theorem `χ''_a(G) ≤ Δ(G) + 2` for finite
bipartite graphs via Kőnig's theorem (`KernelListColoring`), and exhibit exact witnesses on $K_2$,
$P_3$, and $K_3$.

## Main declarations

- **Color sets**: `SimpleGraph.totalColorSet`, `SimpleGraph.edgeColorSet`,
  `mem_totalColorSet_iff`, `mem_edgeColorSet_iff`, `totalColorSet_eq_insert_edgeColorSet`,
  `inl_notMem_edgeColorSet`, `totalColorSet_recolorOfEmbedding`, `edgeColorSet_recolorOfEmbedding`,
  `finite_totalColorSet`, `finite_edgeColorSet`, `ncard_totalColorSet`, `ncard_edgeColorSet`,
  `Iso.image_totalColorSet`, `Iso.image_edgeColorSet`.
- **AVD colorings & chromatic number**: `SimpleGraph.IsAvdTotalColoring`,
  `SimpleGraph.AvdTotalColorable`, `SimpleGraph.avdTotalChromaticNumber`,
  `IsAvdTotalColoring.recolorOfEmbedding`, `Iso.isAvdTotalColoring_comap_iff`,
  `AvdTotalColorable.exists_coloring_card_eq`, `AvdTotalColorable.exists_coloring_le_card`,
  `Iso.avdTotalColorable_iff`, `chromaticNumber_totalGraph_le_avdTotalChromaticNumber`,
  `maxDegree_add_one_le_avdTotalChromaticNumber`,
  `maxDegree_add_two_le_avdTotalChromaticNumber_of_adj_maxDegree`, `avdTotalChromaticNumber_bot`,
  `Iso.avdTotalChromaticNumber_eq`.
- **Classifications & conjectures**: `SimpleGraph.IsClassOne`, `isClassOne_iff_colorable`,
  `SimpleGraph.IsClassTwo`, `SimpleGraph.IsTotalType`, `isTotalType_one_iff_colorable`,
  `SimpleGraph.IsAvdTotalType`, `isAvdTotalType_one_iff_avdTotalColorable`,
  `isAvdTotalType_two_iff_avdTotalColorable_of_adj_maxDegree`,
  `SimpleGraph.SatisfiesTotalColoringConjecture`,
  `SimpleGraph.SatisfiesAvdTotalColoringConjecture`, `SimpleGraph.TotalColoringConjecture`,
  `totalColoringConjecture_iff`, `SimpleGraph.AvdTotalColoringConjecture`,
  `avdTotalColoringConjecture_iff`.
- **Tian–Wang bipartite theorem & witnesses**: `IsBipartite.avdTotalColorable_maxDegree_add_two`,
  `IsBipartite.avdTotalChromaticNumber_le_maxDegree_add_two`,
  `IsBipartite.satisfiesAvdTotalColoringConjecture`, `avdTotalChromaticNumber_top_fin_two`,
  `isAvdTotalType_top_fin_two_two`, `avdTotalChromaticNumber_pathGraph_three`,
  `isAvdTotalType_pathGraph_three_one`, `not_avdTotalColorable_top_fin_three_four`,
  `avdTotalChromaticNumber_top_fin_three`, `isAvdTotalType_top_fin_three_three`.

## References

* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram, *Adjacent vertex
  distinguishing total chromatic number of graph products*, arXiv:2609.03411 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Total and edge color sets at a vertex -/

section ColorSets

variable {V W α β : Type*}

/-- The set of colors on `v` and all edges incident to `v` under `c : G.totalGraph.Coloring α`. -/
def totalColorSet (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (v : V) : Set α :=
  c '' G.totalGraphStarClique v

lemma totalColorSet_def (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (v : V) :
    G.totalColorSet c v = c '' G.totalGraphStarClique v := rfl

/-- The set of colors on edges incident to `v` under `c : G.totalGraph.Coloring α`. -/
def edgeColorSet (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (v : V) : Set α :=
  (fun e : G.edgeSet ↦ c (Sum.inr e)) '' {e : G.edgeSet | v ∈ (e : Sym2 V)}

lemma edgeColorSet_def (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (v : V) :
    G.edgeColorSet c v =
      (fun e : G.edgeSet ↦ c (Sum.inr e)) '' {e : G.edgeSet | v ∈ (e : Sym2 V)} := rfl

@[simp, grind =] theorem mem_edgeColorSet_iff {G : SimpleGraph V} {c : G.totalGraph.Coloring α}
    {v : V} {a : α} :
    a ∈ G.edgeColorSet c v ↔ ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ c (Sum.inr e) = a := Iff.rfl

@[simp, grind =] theorem mem_totalColorSet_iff {G : SimpleGraph V} {c : G.totalGraph.Coloring α}
    {v : V} {a : α} :
    a ∈ G.totalColorSet c v ↔
      c (Sum.inl v) = a ∨ ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ c (Sum.inr e) = a := by
  rw [totalColorSet_def, totalGraphStarClique_def]
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨x, rfl | ⟨e, he, rfl⟩, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨e, he, rfl⟩],
    by rintro (rfl | ⟨e, he, rfl⟩); exacts [⟨Sum.inl v, Or.inl rfl, rfl⟩,
      ⟨Sum.inr e, Or.inr ⟨e, he, rfl⟩, rfl⟩]⟩

/-- Decomposition of `G.totalColorSet c v` into `c (Sum.inl v)` and `G.edgeColorSet c v`. -/
theorem totalColorSet_eq_insert_edgeColorSet (G : SimpleGraph V) (c : G.totalGraph.Coloring α)
    (v : V) : G.totalColorSet c v = insert (c (Sum.inl v)) (G.edgeColorSet c v) := by
  ext a; rw [mem_totalColorSet_iff, Set.mem_insert_iff, mem_edgeColorSet_iff, eq_comm]

/-- The color assigned to vertex `v` never lies in `G.edgeColorSet c v`. -/
theorem inl_notMem_edgeColorSet (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (v : V) :
    c (Sum.inl v) ∉ G.edgeColorSet c v := by
  rintro ⟨e, he, hcol⟩; exact c.valid (totalGraph_adj_inl_inr.mpr he) hcol.symm

/-- Recoloring along an embedding maps `totalColorSet` by image. -/
theorem totalColorSet_recolorOfEmbedding (G : SimpleGraph V) (c : G.totalGraph.Coloring α)
    (f : α ↪ β) (v : V) :
    G.totalColorSet (G.totalGraph.recolorOfEmbedding f c) v = f '' G.totalColorSet c v := by
  ext b; simp only [mem_totalColorSet_iff, coe_recolorOfEmbedding, RelHom.comp_apply,
    RelEmbedding.coe_toRelHom, Embedding.coe_completeGraph, Set.mem_image]
  exact ⟨by rintro (rfl | ⟨e, he, rfl⟩); exacts [⟨c (Sum.inl v), Or.inl rfl, rfl⟩,
      ⟨c (Sum.inr e), Or.inr ⟨e, he, rfl⟩, rfl⟩],
    by rintro ⟨_, rfl | ⟨e, he, rfl⟩, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨e, he, rfl⟩]⟩

/-- Recoloring along an embedding maps `edgeColorSet` by image. -/
theorem edgeColorSet_recolorOfEmbedding (G : SimpleGraph V) (c : G.totalGraph.Coloring α)
    (f : α ↪ β) (v : V) :
    G.edgeColorSet (G.totalGraph.recolorOfEmbedding f c) v = f '' G.edgeColorSet c v := by
  ext b; simp only [mem_edgeColorSet_iff, coe_recolorOfEmbedding, RelHom.comp_apply,
    RelEmbedding.coe_toRelHom, Embedding.coe_completeGraph, Set.mem_image]
  exact ⟨fun ⟨e, he, h⟩ ↦ ⟨c (Sum.inr e), ⟨e, he, rfl⟩, h⟩,
    fun ⟨_, ⟨e, he, rfl⟩, h⟩ ↦ ⟨e, he, h⟩⟩

/-- At a locally finite vertex `v`, `G.edgeColorSet c v` is finite. -/
theorem finite_edgeColorSet (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (v : V)
    [Finite (G.neighborSet v)] : (G.edgeColorSet c v).Finite := by
  have _ : Fintype (G.neighborSet v) := Fintype.ofFinite _
  have hsub : {e : G.edgeSet | v ∈ (e : Sym2 V)} ⊆ Subtype.val ⁻¹' G.incidenceSet v :=
    fun e he ↦ ⟨e.property, he⟩
  exact (((G.incidenceSet v).toFinite.preimage Subtype.val_injective.injOn).subset hsub).image _

/-- At a locally finite vertex `v`, `G.totalColorSet c v` is finite. -/
theorem finite_totalColorSet (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (v : V)
    [Finite (G.neighborSet v)] : (G.totalColorSet c v).Finite := by
  rw [totalColorSet_eq_insert_edgeColorSet]; exact (G.finite_edgeColorSet c v).insert _

/-- At a locally finite vertex `v`, `G.totalColorSet c v` has cardinality `G.degree v + 1`. -/
theorem ncard_totalColorSet (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (v : V)
    [Fintype (G.neighborSet v)] : (G.totalColorSet c v).ncard = G.degree v + 1 := by
  have hinj : Set.InjOn c (G.totalGraphStarClique v) := fun x hx y hy hxy ↦ by
    by_contra hne; exact c.valid (G.isClique_totalGraphStarClique v hx hy hne) hxy
  rw [totalColorSet_def, hinj.ncard_image, G.ncard_totalGraphStarClique v]

/-- At a locally finite vertex `v`, `G.edgeColorSet c v` has cardinality `G.degree v`. -/
theorem ncard_edgeColorSet (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (v : V)
    [Fintype (G.neighborSet v)] : (G.edgeColorSet c v).ncard = G.degree v := by
  have h := G.ncard_totalColorSet c v
  rw [totalColorSet_eq_insert_edgeColorSet,
    Set.ncard_insert_of_notMem (G.inl_notMem_edgeColorSet c v) (G.finite_edgeColorSet c v)] at h
  omega

/-- Graph isomorphisms preserve `edgeColorSet` under total-graph pullback. -/
theorem Iso.image_edgeColorSet {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (c : G'.totalGraph.Coloring α) (v : V) :
    G.edgeColorSet (c.comap f.totalGraph.toHom) v = G'.edgeColorSet c (f v) := by
  ext a; simp only [mem_edgeColorSet_iff]; constructor
  · rintro ⟨e, he, hcol⟩
    refine ⟨f.lineGraph e, ?_, ?_⟩
    · change f v ∈ Sym2.map f e.val; exact Sym2.mem_map.mpr ⟨v, he, rfl⟩
    · simpa only [RelHom.comp_apply, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding,
        Iso.totalGraph_apply_inr] using hcol
  · rintro ⟨e', he', hcol⟩
    refine ⟨f.lineGraph.symm e', ?_, ?_⟩
    · have hmem : f v ∈ (f.lineGraph (f.lineGraph.symm e') : Sym2 W) := by simpa using he'
      change f v ∈ Sym2.map f (f.lineGraph.symm e').val at hmem
      obtain ⟨w, hw, hfw⟩ := Sym2.mem_map.mp hmem; exact f.injective hfw ▸ hw
    · change c (f.totalGraph (Sum.inr (f.lineGraph.symm e'))) = a
      simp only [Iso.totalGraph_apply_inr, RelIso.apply_symm_apply]; exact hcol

/-- Graph isomorphisms preserve `totalColorSet` under total-graph pullback. -/
theorem Iso.image_totalColorSet {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (c : G'.totalGraph.Coloring α) (v : V) :
    G.totalColorSet (c.comap f.totalGraph.toHom) v = G'.totalColorSet c (f v) := by
  rw [totalColorSet_eq_insert_edgeColorSet, totalColorSet_eq_insert_edgeColorSet,
    f.image_edgeColorSet]
  change insert (c (f.totalGraph (Sum.inl v))) (G'.edgeColorSet c (f v)) =
    insert (c (Sum.inl (f v))) (G'.edgeColorSet c (f v))
  rw [Iso.totalGraph_apply_inl]

end ColorSets

/-! ### Adjacent-vertex-distinguishing total colorings -/

section AvdColoring

variable {V W α β : Type*}

/-- A total coloring `c` is *adjacent-vertex-distinguishing* (AVD) if adjacent vertices in `G`
receive distinct total color sets. -/
def IsAvdTotalColoring (G : SimpleGraph V) (c : G.totalGraph.Coloring α) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → G.totalColorSet c u ≠ G.totalColorSet c v

lemma isAvdTotalColoring_def (G : SimpleGraph V) (c : G.totalGraph.Coloring α) :
    G.IsAvdTotalColoring c =
      ∀ ⦃u v : V⦄, G.Adj u v → G.totalColorSet c u ≠ G.totalColorSet c v := rfl

@[simp, grind =]
theorem isAvdTotalColoring_iff {G : SimpleGraph V} {c : G.totalGraph.Coloring α} :
    G.IsAvdTotalColoring c ↔
      ∀ ⦃u v : V⦄, G.Adj u v → G.totalColorSet c u ≠ G.totalColorSet c v := Iff.rfl

/-- Adjacent vertices under an AVD total coloring have distinct total color sets. -/
theorem IsAvdTotalColoring.ne_of_adj {G : SimpleGraph V} {c : G.totalGraph.Coloring α}
    (hc : G.IsAvdTotalColoring c) {u v : V} (h : G.Adj u v) :
    G.totalColorSet c u ≠ G.totalColorSet c v := hc h

/-- Locally finite vertices of distinct degrees have distinct total color sets. -/
theorem totalColorSet_ne_of_degree_ne {G : SimpleGraph V} (c : G.totalGraph.Coloring α)
    {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (hdeg : G.degree u ≠ G.degree v) : G.totalColorSet c u ≠ G.totalColorSet c v := fun heq ↦ by
  have hcard := congrArg Set.ncard heq
  rw [G.ncard_totalColorSet c u, G.ncard_totalColorSet c v] at hcard; omega

/-- Recoloring along an embedding preserves and reflects `IsAvdTotalColoring`. -/
theorem isAvdTotalColoring_recolorOfEmbedding_iff {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (f : α ↪ β) :
    G.IsAvdTotalColoring (G.totalGraph.recolorOfEmbedding f c) ↔ G.IsAvdTotalColoring c := by
  simp only [isAvdTotalColoring_iff, totalColorSet_recolorOfEmbedding]
  exact forall₃_congr fun _ _ _ ↦ (Set.image_injective.mpr f.injective).ne_iff

/-- Post-composing an AVD total coloring with an embedding yields an AVD total coloring. -/
theorem IsAvdTotalColoring.recolorOfEmbedding {G : SimpleGraph V} {c : G.totalGraph.Coloring α}
    (hc : G.IsAvdTotalColoring c) (f : α ↪ β) :
    G.IsAvdTotalColoring (G.totalGraph.recolorOfEmbedding f c) :=
  (isAvdTotalColoring_recolorOfEmbedding_iff f).mpr hc

theorem isAvdTotalColoring_recolorOfEquiv_iff {G : SimpleGraph V} {c : G.totalGraph.Coloring α}
    (f : α ≃ β) :
    G.IsAvdTotalColoring (G.totalGraph.recolorOfEquiv f c) ↔ G.IsAvdTotalColoring c :=
  isAvdTotalColoring_recolorOfEmbedding_iff f.toEmbedding

/-- Graph isomorphisms preserve and reflect `IsAvdTotalColoring` under total-graph pullback. -/
theorem Iso.isAvdTotalColoring_comap_iff {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (c : G'.totalGraph.Coloring α) :
    G.IsAvdTotalColoring (c.comap f.totalGraph.toHom) ↔ G'.IsAvdTotalColoring c := by
  rw [isAvdTotalColoring_iff, isAvdTotalColoring_iff]
  refine ⟨fun h u' v' hadj' ↦ ?_, fun h u v hadj ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := f.surjective u'; obtain ⟨v, rfl⟩ := f.surjective v'
    rw [← f.image_totalColorSet c u, ← f.image_totalColorSet c v]; exact h (f.map_adj_iff.mp hadj')
  · rw [f.image_totalColorSet c u, f.image_totalColorSet c v]; exact h (f.map_adj_iff.mpr hadj)

theorem isAvdTotalColoring_bot (c : (⊥ : SimpleGraph V).totalGraph.Coloring α) :
    (⊥ : SimpleGraph V).IsAvdTotalColoring c := fun {_ _} hadj ↦ by simp at hadj

end AvdColoring

/-! ### AVD total colorability and AVD total chromatic number -/

section AvdColorable

variable {V W α : Type*}

/-- `G` is *AVD `k`-total-colorable* if it admits an AVD total coloring with `Fin k`. -/
def AvdTotalColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.totalGraph.Coloring (Fin k), G.IsAvdTotalColoring c

lemma avdTotalColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.AvdTotalColorable k = ∃ c : G.totalGraph.Coloring (Fin k), G.IsAvdTotalColoring c := rfl

theorem avdTotalColorable_iff {G : SimpleGraph V} {k : ℕ} :
    G.AvdTotalColorable k ↔ ∃ c : G.totalGraph.Coloring (Fin k), G.IsAvdTotalColoring c := Iff.rfl

/-- Every AVD `k`-total-colorable graph has a `k`-colorable total graph. -/
theorem AvdTotalColorable.colorable {G : SimpleGraph V} {k : ℕ} (h : G.AvdTotalColorable k) :
    G.totalGraph.Colorable k := let ⟨c, _⟩ := h; ⟨c⟩

/-- Monotonicity of `SimpleGraph.AvdTotalColorable` in the palette size. -/
theorem AvdTotalColorable.mono {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (h : G.AvdTotalColorable k) : G.AvdTotalColorable m :=
  let ⟨c, hc⟩ := h
  ⟨G.totalGraph.recolorOfEmbedding (Fin.castLEEmb hkm) c, hc.recolorOfEmbedding _⟩

private lemma isEmpty_totalGraph_verts (G : SimpleGraph V) [IsEmpty V] :
    IsEmpty (V ⊕ G.edgeSet) :=
  ⟨fun | Sum.inl v => isEmptyElim v | Sum.inr ⟨e, _⟩ => Sym2.ind (fun a _ ↦ isEmptyElim a) e⟩

/-- Any graph on an empty vertex type is AVD `k`-total-colorable for every `k : ℕ`. -/
theorem AvdTotalColorable.of_isEmpty (G : SimpleGraph V) [IsEmpty V] (k : ℕ) :
    G.AvdTotalColorable k :=
  let _ : IsEmpty (V ⊕ G.edgeSet) := isEmpty_totalGraph_verts G
  ⟨Coloring.ofIsEmpty, fun {u} _ ↦ isEmptyElim u⟩

@[simp]
theorem avdTotalColorable_zero_iff {G : SimpleGraph V} : G.AvdTotalColorable 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ ⟨fun v ↦ Fin.elim0 (c (Sum.inl v))⟩, fun _ ↦ AvdTotalColorable.of_isEmpty G 0⟩

@[simp]
theorem avdTotalColorable_one_iff {G : SimpleGraph V} : G.AvdTotalColorable 1 ↔ G = ⊥ := by
  refine ⟨fun h ↦ colorable_one_iff.mp h.colorable.of_totalGraph, fun h ↦ ?_⟩
  subst h; obtain ⟨c⟩ := (by simp : (⊥ : SimpleGraph V).totalGraph.Colorable 1)
  exact ⟨c, isAvdTotalColoring_bot c⟩

/-- Transport AVD `k`-total-colorability to any finite palette `α` with `k ≤ card α`. -/
theorem AvdTotalColorable.exists_coloring_le_card [Fintype α] {G : SimpleGraph V} {k : ℕ}
    (h : G.AvdTotalColorable k) (hk : k ≤ Fintype.card α) :
    ∃ c : G.totalGraph.Coloring α, G.IsAvdTotalColoring c := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hk : Fintype.card (Fin k) ≤ _)
  exact ⟨G.totalGraph.recolorOfEmbedding f c, hc.recolorOfEmbedding f⟩

/-- Transport AVD `k`-total-colorability to any finite palette `α` with `card α = k`. -/
theorem AvdTotalColorable.exists_coloring_card_eq [Fintype α] {G : SimpleGraph V} {k : ℕ}
    (h : G.AvdTotalColorable k) (hk : Fintype.card α = k) :
    ∃ c : G.totalGraph.Coloring α, G.IsAvdTotalColoring c :=
  h.exists_coloring_le_card hk.symm.le

/-- Any AVD total coloring over a finite palette `α` witnesses `AvdTotalColorable (card α)`. -/
theorem IsAvdTotalColoring.avdTotalColorable [Fintype α] {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : G.IsAvdTotalColoring c) :
    G.AvdTotalColorable (Fintype.card α) :=
  ⟨G.totalGraph.recolorOfEquiv (Fintype.equivFin α) c,
    (isAvdTotalColoring_recolorOfEquiv_iff _).mpr hc⟩

/-- Graph isomorphisms preserve and reflect AVD `k`-total-colorability. -/
theorem Iso.avdTotalColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    {k : ℕ} : G.AvdTotalColorable k ↔ G'.AvdTotalColorable k :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.comap f.symm.totalGraph.toHom, (f.symm.isAvdTotalColoring_comap_iff c).mpr hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c.comap f.totalGraph.toHom, (f.isAvdTotalColoring_comap_iff c).mpr hc⟩⟩

end AvdColorable

section AvdChromaticNumber

variable {V W : Type*}

/-- The *AVD total chromatic number* `G.avdTotalChromaticNumber` in `ℕ∞`. -/
noncomputable def avdTotalChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.AvdTotalColorable, (n : ℕ∞)

lemma avdTotalChromaticNumber_def (G : SimpleGraph V) :
    G.avdTotalChromaticNumber = ⨅ n ∈ Set.ofPred G.AvdTotalColorable, (n : ℕ∞) := rfl

theorem le_avdTotalChromaticNumber_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ G.avdTotalChromaticNumber ↔ ∀ m, G.AvdTotalColorable m → k ≤ m := by
  simp [avdTotalChromaticNumber]

/-- When `G` is AVD `k`-total-colorable, `G.avdTotalChromaticNumber` is the `ℕ`-infimum. -/
theorem AvdTotalColorable.avdTotalChromaticNumber_eq_sInf {G : SimpleGraph V} {k : ℕ}
    (h : G.AvdTotalColorable k) :
    G.avdTotalChromaticNumber = sInf {n' : ℕ | G.AvdTotalColorable n'} := by
  rw [ENat.natCast_sInf, avdTotalChromaticNumber]; exact ⟨_, h⟩

/-- AVD `k`-total-colorability gives `G.avdTotalChromaticNumber ≤ k`. -/
theorem AvdTotalColorable.avdTotalChromaticNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : G.AvdTotalColorable k) : G.avdTotalChromaticNumber ≤ k := by
  rw [h.avdTotalChromaticNumber_eq_sInf]; norm_cast; exact Nat.sInf_le h

theorem avdTotalChromaticNumber_le_iff_avdTotalColorable {G : SimpleGraph V} {k : ℕ} :
    G.avdTotalChromaticNumber ≤ k ↔ G.AvdTotalColorable k := by
  refine ⟨fun h ↦ ?_, AvdTotalColorable.avdTotalChromaticNumber_le⟩
  have hne : G.avdTotalChromaticNumber ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ : ∃ n, G.AvdTotalColorable n := by
    by_contra! hall; exact hne (by rw [avdTotalChromaticNumber]; simp [hall])
  rw [hm.avdTotalChromaticNumber_eq_sInf, Nat.cast_le] at h
  have hmem := Nat.sInf_mem (⟨m, hm⟩ : {n' | G.AvdTotalColorable n'}.Nonempty)
  rw [Set.mem_ofPred_eq] at hmem; exact hmem.mono h

theorem avdTotalChromaticNumber_eq_iff {G : SimpleGraph V} {k : ℕ} :
    G.avdTotalChromaticNumber = k + 1 ↔
      G.AvdTotalColorable (k + 1) ∧ ¬ G.AvdTotalColorable k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    avdTotalChromaticNumber_le_iff_avdTotalColorable, ← Nat.cast_add_one,
    avdTotalChromaticNumber_le_iff_avdTotalColorable]

/-- The total chromatic number is at most the AVD total chromatic number: `χ''(G) ≤ χ''_a(G)`. -/
theorem chromaticNumber_totalGraph_le_avdTotalChromaticNumber (G : SimpleGraph V) :
    G.totalGraph.chromaticNumber ≤ G.avdTotalChromaticNumber := by
  rw [avdTotalChromaticNumber_def]; exact le_iInf₂ fun _ hn ↦ hn.colorable.chromaticNumber_le

/-- On a nonempty finite graph, `Δ(G) + 1 ≤ χ''_a(G)`. -/
theorem maxDegree_add_one_le_avdTotalChromaticNumber (G : SimpleGraph V) [Fintype V] [Nonempty V]
    [DecidableRel G.Adj] : (G.maxDegree : ℕ∞) + 1 ≤ G.avdTotalChromaticNumber :=
  G.maxDegree_add_one_le_chromaticNumber_totalGraph.trans
    G.chromaticNumber_totalGraph_le_avdTotalChromaticNumber

/-- Adjacent equal-degree locally finite vertices force `G.degree u + 2 ≤ k` in AVD colorings. -/
theorem IsAvdTotalColoring.degree_add_two_le_of_adj {G : SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)] (hadj : G.Adj u v)
    (hdeg : G.degree u = G.degree v) {k : ℕ} {c : G.totalGraph.Coloring (Fin k)}
    (hc : G.IsAvdTotalColoring c) : G.degree u + 2 ≤ k := by
  have hle : G.degree u + 1 ≤ k := G.degree_add_one_le_of_totalGraph_coloring u c
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hfull : ∀ w : V, [Fintype (G.neighborSet w)] → G.degree w + 1 = k →
        G.totalColorSet c w = Set.univ := fun w _ hw ↦ by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
      rw [G.ncard_totalColorSet c w, hw, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    exact hc.ne_of_adj hadj ((hfull u heq).trans (hfull v (hdeg ▸ heq)).symm)
  · omega

/-- If two adjacent vertices both attain `G.maxDegree`, then `Δ(G) + 2 ≤ χ''_a(G)`. -/
theorem maxDegree_add_two_le_avdTotalChromaticNumber_of_adj_maxDegree (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) (hu : G.degree u = G.maxDegree)
    (hv : G.degree v = G.maxDegree) :
    (G.maxDegree : ℕ∞) + 2 ≤ G.avdTotalChromaticNumber := by
  rw [show (G.maxDegree : ℕ∞) + 2 = ((G.maxDegree + 2 : ℕ) : ℕ∞) by norm_cast,
    le_avdTotalChromaticNumber_iff]
  rintro m ⟨c, hc⟩; exact hu ▸ hc.degree_add_two_le_of_adj hadj (hu.trans hv.symm)

@[simp]
theorem avdTotalChromaticNumber_eq_zero_iff {G : SimpleGraph V} :
    G.avdTotalChromaticNumber = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, avdTotalChromaticNumber_le_iff_avdTotalColorable,
    avdTotalColorable_zero_iff]

@[simp]
theorem avdTotalChromaticNumber_bot [Nonempty V] :
    (⊥ : SimpleGraph V).avdTotalChromaticNumber = 1 :=
  le_antisymm (by rw [← Nat.cast_one, avdTotalChromaticNumber_le_iff_avdTotalColorable,
    avdTotalColorable_one_iff]) (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr
    (mt avdTotalChromaticNumber_eq_zero_iff.mp (not_isEmpty_iff.mpr ‹_›))))

/-- Isomorphic graphs have equal AVD total chromatic numbers. -/
theorem Iso.avdTotalChromaticNumber_eq {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') :
    G.avdTotalChromaticNumber = G'.avdTotalChromaticNumber := by
  refine le_antisymm ?_ ?_
  · rw [avdTotalChromaticNumber_def]
    exact le_iInf₂ fun _ hn ↦ ((f.avdTotalColorable_iff).mpr hn).avdTotalChromaticNumber_le
  · rw [avdTotalChromaticNumber_def]
    exact le_iInf₂ fun _ hn ↦ ((f.avdTotalColorable_iff).mp hn).avdTotalChromaticNumber_le

end AvdChromaticNumber

/-! ### Chromatic classifications and open conjectures -/

section ClassificationAndConjectures

variable {V W : Type*}

/-- A finite simple graph `G` is *Class 1* if `χ'(G) = Δ(G)`. -/
def IsClassOne (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.lineGraph.chromaticNumber = G.maxDegree

lemma isClassOne_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsClassOne = (G.lineGraph.chromaticNumber = G.maxDegree) := rfl

theorem isClassOne_iff_colorable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.IsClassOne ↔ G.lineGraph.Colorable G.maxDegree :=
  ⟨fun h ↦ chromaticNumber_le_iff_colorable.mp h.le, fun h ↦
    le_antisymm (by simpa using h.chromaticNumber_le) G.maxDegree_le_chromaticNumber_lineGraph⟩

theorem Iso.isClassOne_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (f : G ≃g G') : G.IsClassOne ↔ G'.IsClassOne := by
  rw [isClassOne_def, isClassOne_def, chromaticNumber_congr f.lineGraph, f.maxDegree_eq]

/-- A finite simple graph `G` is *Class 2* if `χ'(G) = Δ(G) + 1`. -/
def IsClassTwo (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.lineGraph.chromaticNumber = G.maxDegree + 1

lemma isClassTwo_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsClassTwo = (G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) + 1) := rfl

theorem isClassTwo_iff_not_colorable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.IsClassTwo ↔ ¬ G.lineGraph.Colorable G.maxDegree := by
  rw [isClassTwo_def, chromaticNumber_eq_iff_colorable_not_colorable, and_iff_right_iff_imp]
  exact fun _ ↦ G.colorable_lineGraph_maxDegree_add_one

/-- Vizing's dichotomy: every finite simple graph is either Class 1 or Class 2. -/
theorem isClassOne_or_isClassTwo (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsClassOne ∨ G.IsClassTwo := by
  classical
  by_cases hc : G.lineGraph.Colorable G.maxDegree
  · exact Or.inl (isClassOne_iff_colorable.mpr hc)
  · exact Or.inr (isClassTwo_iff_not_colorable.mpr hc)

/-- A finite simple graph `G` is *total type `j`* if `χ''(G) = Δ(G) + j`. -/
def IsTotalType (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (j : ℕ) : Prop :=
  G.totalGraph.chromaticNumber = G.maxDegree + j

lemma isTotalType_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (j : ℕ) :
    G.IsTotalType j = (G.totalGraph.chromaticNumber = (G.maxDegree : ℕ∞) + j) := rfl

theorem isTotalType_one_iff_colorable [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : G.IsTotalType 1 ↔ G.totalGraph.Colorable (G.maxDegree + 1) := by
  rw [isTotalType_def, ← chromaticNumber_le_iff_colorable]
  exact ⟨fun h ↦ by simpa using h.le,
    fun h ↦ le_antisymm (by simpa using h) G.maxDegree_add_one_le_chromaticNumber_totalGraph⟩

theorem Iso.isTotalType_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (f : G ≃g G') (j : ℕ) :
    G.IsTotalType j ↔ G'.IsTotalType j := by
  rw [isTotalType_def, isTotalType_def, f.chromaticNumber_totalGraph_eq, f.maxDegree_eq]

/-- A finite simple graph `G` is *AVD total type `k`* if `χ''_a(G) = Δ(G) + k`. -/
def IsAvdTotalType (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) : Prop :=
  G.avdTotalChromaticNumber = G.maxDegree + k

lemma isAvdTotalType_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    G.IsAvdTotalType k = (G.avdTotalChromaticNumber = (G.maxDegree : ℕ∞) + k) := rfl

theorem isAvdTotalType_one_iff_avdTotalColorable [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : G.IsAvdTotalType 1 ↔ G.AvdTotalColorable (G.maxDegree + 1) := by
  rw [isAvdTotalType_def, ← avdTotalChromaticNumber_le_iff_avdTotalColorable]
  exact ⟨fun h ↦ by simpa using h.le,
    fun h ↦ le_antisymm (by simpa using h) G.maxDegree_add_one_le_avdTotalChromaticNumber⟩

theorem isAvdTotalType_two_iff_avdTotalColorable_of_adj_maxDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v)
    (hu : G.degree u = G.maxDegree) (hv : G.degree v = G.maxDegree) :
    G.IsAvdTotalType 2 ↔ G.AvdTotalColorable (G.maxDegree + 2) := by
  rw [isAvdTotalType_def, ← avdTotalChromaticNumber_le_iff_avdTotalColorable]
  exact ⟨fun h ↦ by simpa using h.le, fun h ↦ le_antisymm (by simpa using h)
    (G.maxDegree_add_two_le_avdTotalChromaticNumber_of_adj_maxDegree hadj hu hv)⟩

theorem Iso.isAvdTotalType_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (f : G ≃g G') (k : ℕ) :
    G.IsAvdTotalType k ↔ G'.IsAvdTotalType k := by
  rw [isAvdTotalType_def, isAvdTotalType_def, f.avdTotalChromaticNumber_eq, f.maxDegree_eq]

/-- A finite simple graph `G` satisfies the *Total Coloring Conjecture* bound
`χ''(G) ≤ Δ(G) + 2`. -/
def SatisfiesTotalColoringConjecture (G : SimpleGraph V) [Finite V] : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  G.totalGraph.chromaticNumber ≤ G.maxDegree + 2

lemma satisfiesTotalColoringConjecture_def (G : SimpleGraph V) [Finite V] :
    G.SatisfiesTotalColoringConjecture =
      (let _ : Fintype V := Fintype.ofFinite V
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        G.totalGraph.chromaticNumber ≤ G.maxDegree + 2) := rfl

private lemma totalColoringBound_congr_inst (G : SimpleGraph V) (f₁ f₂ : Fintype V)
    (d₁ d₂ : DecidableRel G.Adj) :
    (@totalGraph _ G).chromaticNumber ≤ (@maxDegree V G f₁ d₁ : ℕ∞) + 2 ↔
      (@totalGraph _ G).chromaticNumber ≤ (@maxDegree V G f₂ d₂ : ℕ∞) + 2 := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

theorem satisfiesTotalColoringConjecture_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.SatisfiesTotalColoringConjecture ↔ G.totalGraph.chromaticNumber ≤ G.maxDegree + 2 :=
  totalColoringBound_congr_inst G _ _ _ _

theorem satisfiesTotalColoringConjecture_iff_colorable [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.SatisfiesTotalColoringConjecture ↔ G.totalGraph.Colorable (G.maxDegree + 2) := by
  rw [satisfiesTotalColoringConjecture_iff, show (G.maxDegree : ℕ∞) + 2 = ((G.maxDegree + 2 : ℕ) :
    ℕ∞) by norm_cast, chromaticNumber_le_iff_colorable]

theorem Iso.satisfiesTotalColoringConjecture_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ≃g G') :
    G.SatisfiesTotalColoringConjecture ↔ G'.SatisfiesTotalColoringConjecture := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  rw [SimpleGraph.satisfiesTotalColoringConjecture_iff,
    SimpleGraph.satisfiesTotalColoringConjecture_iff, f.chromaticNumber_totalGraph_eq,
    f.maxDegree_eq]

/-- Every finite tree satisfies the Total Coloring Conjecture. -/
theorem IsTree.satisfiesTotalColoringConjecture [Finite V] {G : SimpleGraph V} (hT : G.IsTree) :
    G.SatisfiesTotalColoringConjecture := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  exact satisfiesTotalColoringConjecture_iff.mpr hT.chromaticNumber_totalGraph_le_maxDegree_add_two

/-- A finite simple graph `G` satisfies the *AVD Total Coloring Conjecture* bound
`χ''_a(G) ≤ Δ(G) + 3`. -/
def SatisfiesAvdTotalColoringConjecture (G : SimpleGraph V) [Finite V] : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  G.avdTotalChromaticNumber ≤ G.maxDegree + 3

lemma satisfiesAvdTotalColoringConjecture_def (G : SimpleGraph V) [Finite V] :
    G.SatisfiesAvdTotalColoringConjecture =
      (let _ : Fintype V := Fintype.ofFinite V
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        G.avdTotalChromaticNumber ≤ G.maxDegree + 3) := rfl

private lemma avdTotalColoringBound_congr_inst (G : SimpleGraph V) (f₁ f₂ : Fintype V)
    (d₁ d₂ : DecidableRel G.Adj) :
    G.avdTotalChromaticNumber ≤ (@maxDegree V G f₁ d₁ : ℕ∞) + 3 ↔
      G.avdTotalChromaticNumber ≤ (@maxDegree V G f₂ d₂ : ℕ∞) + 3 := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

theorem satisfiesAvdTotalColoringConjecture_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.SatisfiesAvdTotalColoringConjecture ↔ G.avdTotalChromaticNumber ≤ G.maxDegree + 3 :=
  avdTotalColoringBound_congr_inst G _ _ _ _

theorem satisfiesAvdTotalColoringConjecture_iff_avdTotalColorable [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.SatisfiesAvdTotalColoringConjecture ↔ G.AvdTotalColorable (G.maxDegree + 3) := by
  rw [satisfiesAvdTotalColoringConjecture_iff, show (G.maxDegree : ℕ∞) + 3 =
    ((G.maxDegree + 3 : ℕ) : ℕ∞) by norm_cast, avdTotalChromaticNumber_le_iff_avdTotalColorable]

theorem Iso.satisfiesAvdTotalColoringConjecture_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ≃g G') :
    G.SatisfiesAvdTotalColoringConjecture ↔ G'.SatisfiesAvdTotalColoringConjecture := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  rw [SimpleGraph.satisfiesAvdTotalColoringConjecture_iff,
    SimpleGraph.satisfiesAvdTotalColoringConjecture_iff, f.avdTotalChromaticNumber_eq,
    f.maxDegree_eq]

/-- **Total Coloring Conjecture (Behzad 1965 / Vizing 1968)** (open): every finite simple graph
satisfies `χ''(G) ≤ Δ(G) + 2`. -/
def TotalColoringConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.SatisfiesTotalColoringConjecture

lemma totalColoringConjecture_def :
    TotalColoringConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.SatisfiesTotalColoringConjecture := rfl

/-- Universe-polymorphic characterization of `SimpleGraph.TotalColoringConjecture`. -/
theorem totalColoringConjecture_iff.{u} : TotalColoringConjecture ↔
    ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.SatisfiesTotalColoringConjecture := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦
    (Iso.comap Equiv.ulift.{u} G).satisfiesTotalColoringConjecture_iff.mp
      (h (ULift.{u} (Fin n)) _)⟩
  let _ : Fintype V := Fintype.ofFinite V
  exact (Iso.comap (Fintype.equivFin V).symm G).satisfiesTotalColoringConjecture_iff.mp
    (h (Fintype.card V) _)

/-- **Adjacent-Vertex-Distinguishing Total Coloring Conjecture (Zhang–Chen–Li–Yao–Wang–Xu 2005)**
(open): every finite simple graph satisfies `χ''_a(G) ≤ Δ(G) + 3`. -/
def AvdTotalColoringConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.SatisfiesAvdTotalColoringConjecture

lemma avdTotalColoringConjecture_def : AvdTotalColoringConjecture =
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.SatisfiesAvdTotalColoringConjecture := rfl

/-- Universe-polymorphic characterization of `SimpleGraph.AvdTotalColoringConjecture`. -/
theorem avdTotalColoringConjecture_iff.{u} : AvdTotalColoringConjecture ↔
    ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.SatisfiesAvdTotalColoringConjecture := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦
    (Iso.comap Equiv.ulift.{u} G).satisfiesAvdTotalColoringConjecture_iff.mp
      (h (ULift.{u} (Fin n)) _)⟩
  let _ : Fintype V := Fintype.ofFinite V
  exact (Iso.comap (Fintype.equivFin V).symm G).satisfiesAvdTotalColoringConjecture_iff.mp
    (h (Fintype.card V) _)

end ClassificationAndConjectures

/-! ### Tian–Wang (2015) bipartite theorem -/

section TianWangBipartite

variable {V : Type*}

/-- **Tian–Wang (2015) Bipartite AVD Total Coloring Theorem**: every finite bipartite simple graph
`G` admits an adjacent-vertex-distinguishing total coloring using `G.maxDegree + 2` colors. -/
theorem IsBipartite.avdTotalColorable_maxDegree_add_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : G.IsBipartite) : G.AvdTotalColorable (G.maxDegree + 2) := by
  obtain ⟨cE⟩ := hB.colorable_lineGraph_maxDegree
  obtain ⟨cV⟩ := hB
  let c := totalGraphScheduleColoringOfLineGraph cE cV
  refine ⟨c, fun {u v} hadj heq ↦ ?_⟩
  have hmem : c (Sum.inl u) ∈ G.totalColorSet c u := by rw [mem_totalColorSet_iff]; exact Or.inl rfl
  rw [heq, mem_totalColorSet_iff] at hmem
  rcases hmem with hvu | ⟨e, _, heu⟩
  · exact cV.valid hadj (Fin.natAdd_injective 2 G.maxDegree hvu.symm)
  · have hval := congrArg Fin.val heu
    simp only [c, totalGraphScheduleColoringOfLineGraph_inr,
      totalGraphScheduleColoringOfLineGraph_inl, Fin.val_castAdd, Fin.val_natAdd] at hval
    have hlt := (cE e).isLt; omega

/-- **Tian–Wang (2015) Bipartite AVD Chromatic Bound**: every finite bipartite simple graph `G`
satisfies `χ''_a(G) ≤ Δ(G) + 2`. -/
theorem IsBipartite.avdTotalChromaticNumber_le_maxDegree_add_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : G.IsBipartite) : G.avdTotalChromaticNumber ≤ G.maxDegree + 2 := by
  simpa [Nat.cast_add] using hB.avdTotalColorable_maxDegree_add_two.avdTotalChromaticNumber_le

theorem IsBipartite.satisfiesAvdTotalColoringConjecture [Finite V] {G : SimpleGraph V}
    (hB : G.IsBipartite) : G.SatisfiesAvdTotalColoringConjecture := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [satisfiesAvdTotalColoringConjecture_iff]
  exact hB.avdTotalChromaticNumber_le_maxDegree_add_two.trans
    (by exact_mod_cast (by omega : G.maxDegree + 2 ≤ G.maxDegree + 3))

end TianWangBipartite

/-! ### Concrete `[Nontrivial]` witnesses on $K_2$, $P_3$, and $K_3$ -/

section Witnesses

/-- Exact AVD total chromatic number of $K_2$: `χ''_a(K_2) = 3`. -/
theorem avdTotalChromaticNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).avdTotalChromaticNumber = 3 :=
  le_antisymm
    ((IsBipartite.avdTotalChromaticNumber_le_maxDegree_add_two
        ⟨Coloring.mk id (fun {_ _} h ↦ h)⟩).trans_eq
      (by rw [maxDegree_top]; norm_cast))
    ((by rw [maxDegree_top]; norm_cast :
        (3 : ℕ∞) = ((⊤ : SimpleGraph (Fin 2)).maxDegree : ℕ∞) + 2)
      ▸ (⊤ : SimpleGraph (Fin 2)).maxDegree_add_two_le_avdTotalChromaticNumber_of_adj_maxDegree
        (u := (0 : Fin 2)) (v := 1) (by decide) (by simp) (by simp))

/-- The complete graph $K_2$ is AVD total type `2` (`χ''_a(K_2) = Δ(K_2) + 2`). -/
theorem isAvdTotalType_top_fin_two_two : (⊤ : SimpleGraph (Fin 2)).IsAvdTotalType 2 := by
  rw [isAvdTotalType_def, avdTotalChromaticNumber_top_fin_two, maxDegree_top]; norm_cast

/-- The explicit `3`-total-coloring `pathGraphTotalColoring 3` of $P_3$ is AVD. -/
theorem isAvdTotalColoring_pathGraphTotalColoring_three :
    (pathGraph 3).IsAvdTotalColoring (pathGraphTotalColoring 3) := fun u v hadj ↦ by
  apply totalColorSet_ne_of_degree_ne
  fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide

/-- Exact AVD total chromatic number of $P_3$: `χ''_a(P_3) = 3`. -/
theorem avdTotalChromaticNumber_pathGraph_three :
    (pathGraph 3).avdTotalChromaticNumber = 3 := by
  refine le_antisymm (AvdTotalColorable.avdTotalChromaticNumber_le
    ⟨pathGraphTotalColoring 3, isAvdTotalColoring_pathGraphTotalColoring_three⟩) ?_
  have h := (pathGraph 3).maxDegree_add_one_le_avdTotalChromaticNumber
  rw [maxDegree_pathGraph_three] at h; exact le_of_eq_of_le (by norm_cast) h

/-- The path graph $P_3$ is AVD total type `1` (`χ''_a(P_3) = Δ(P_3) + 1`). -/
theorem isAvdTotalType_pathGraph_three_one : (pathGraph 3).IsAvdTotalType 1 := by
  rw [isAvdTotalType_def, avdTotalChromaticNumber_pathGraph_three, maxDegree_pathGraph_three]
  norm_cast

private lemma topFinThreeEdge_ne_endpoint {u a b : Fin 3} (hab : a ≠ b) (hu : u = a ∨ u = b) :
    (⟨u.val, by omega⟩ : Fin 5) ≠
      if a.val + b.val = 1 then 2 else if a.val + b.val = 2 then 4 else 3 := by
  revert hab hu; fin_cases u <;> fin_cases a <;> fin_cases b <;> decide

private lemma topFinThreeEdge_inj {a₁ b₁ a₂ b₂ : Fin 3} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (hcol : (if a₁.val + b₁.val = 1 then (2 : Fin 5) else if a₁.val + b₁.val = 2 then 4 else 3) =
      (if a₂.val + b₂.val = 1 then 2 else if a₂.val + b₂.val = 2 then 4 else 3)) :
    s(a₁, b₁) = s(a₂, b₂) := by
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | exact absurd hcol (by decide) |
      rfl | exact Sym2.eq_swap

/-- Explicit AVD `5`-total-coloring of $K_3$: `v ↦ v`, `s(0,1) ↦ 2`, `s(0,2) ↦ 4`,
`s(1,2) ↦ 3`. -/
def topFinThreeAvdColoring : (⊤ : SimpleGraph (Fin 3)).totalGraph.Coloring (Fin 5) :=
  Coloring.mk
    (fun
      | Sum.inl v => ⟨v.val, by omega⟩
      | Sum.inr e => Sym2.lift
        ⟨fun i j : Fin 3 ↦ if i.val + j.val = 1 then 2 else if i.val + j.val = 2 then 4 else 3,
          fun i j ↦ by dsimp only; rw [add_comm i.val j.val]⟩ e.val)
    (by
      rintro (u | ⟨e₁, he₁⟩) (v | ⟨e₂, he₂⟩) hadj hcol
      · simp only [totalGraph_adj_inl_inl, top_adj] at hadj
        exact hadj (Fin.ext (by simpa using congrArg Fin.val hcol))
      · induction e₂ using Sym2.ind with | _ a b =>
        exact topFinThreeEdge_ne_endpoint he₂ (Sym2.mem_iff.mp hadj) hcol
      · induction e₁ using Sym2.ind with | _ a b =>
        exact topFinThreeEdge_ne_endpoint he₁ (Sym2.mem_iff.mp hadj) hcol.symm
      · obtain ⟨hne, -⟩ := totalGraph_adj_inr_inr.mp hadj
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        exact hne (Subtype.ext (topFinThreeEdge_inj he₁ he₂ hcol)))

@[simp, grind =]
theorem topFinThreeAvdColoring_inl (v : Fin 3) :
    topFinThreeAvdColoring (Sum.inl v) = ⟨v.val, by omega⟩ := rfl

@[simp, grind =]
theorem topFinThreeAvdColoring_inr (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    topFinThreeAvdColoring (Sum.inr e) = Sym2.lift
      ⟨fun i j : Fin 3 ↦ if i.val + j.val = 1 then 2 else if i.val + j.val = 2 then 4 else 3,
        fun i j ↦ by dsimp only; rw [add_comm i.val j.val]⟩ e.val := rfl

private lemma topFinThreeAvdColoring_notMem_of_lt_two {u v : Fin 3} (hu : u.val < 2)
    (huv : v ≠ u) :
    (⟨u.val, by omega⟩ : Fin 5) ∉
      (⊤ : SimpleGraph (Fin 3)).totalColorSet topFinThreeAvdColoring v := by
  rw [mem_totalColorSet_iff]
  rintro (hvu | ⟨⟨e, he⟩, hmem_v, heu⟩)
  · rw [topFinThreeAvdColoring_inl] at hvu
    exact huv (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) hvu))
  · clear hmem_v huv v; induction e using Sym2.ind with | _ a b =>
    rw [topFinThreeAvdColoring_inr, Sym2.lift_mk] at heu
    simp only [mem_edgeSet, top_adj] at he
    revert hu he heu; fin_cases u <;> fin_cases a <;> fin_cases b <;> decide

/-- `topFinThreeAvdColoring` is an AVD `5`-total-coloring of $K_3$. -/
theorem isAvdTotalColoring_topFinThreeAvdColoring :
    (⊤ : SimpleGraph (Fin 3)).IsAvdTotalColoring topFinThreeAvdColoring := by
  intro u v hadj heq
  have hmem : ∀ x : Fin 3, topFinThreeAvdColoring (Sum.inl x) ∈
      (⊤ : SimpleGraph (Fin 3)).totalColorSet topFinThreeAvdColoring x := fun _ ↦
    mem_totalColorSet_iff.mpr (Or.inl rfl)
  fin_cases u <;> fin_cases v <;>
    first
      | exact hadj rfl
      | exact topFinThreeAvdColoring_notMem_of_lt_two (by decide) (by decide) (heq ▸ hmem _)
      | exact topFinThreeAvdColoring_notMem_of_lt_two (by decide) (by decide) (heq.symm ▸ hmem _)

private lemma topFinThree_edge_mem_of_notMem {v w : Fin 3} (hvw : w ≠ v)
    {e : (⊤ : SimpleGraph (Fin 3)).edgeSet} (hve : v ∉ (e : Sym2 (Fin 3))) :
    w ∈ (e : Sym2 (Fin 3)) := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
  simp only [mem_edgeSet, top_adj] at he; simp only [Sym2.mem_iff, not_or] at hve ⊢
  revert hvw he hve; fin_cases v <;> fin_cases w <;> fin_cases a <;> fin_cases b <;> decide

private lemma topFinThree_edge_inter_nonempty (e₁ e₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    ∃ x : Fin 3, x ∈ (e₁ : Sym2 (Fin 3)) ∧ x ∈ (e₂ : Sym2 (Fin 3)) := by
  rcases e₁ with ⟨e₁, h₁⟩; rcases e₂ with ⟨e₂, h₂⟩
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  simp only [mem_edgeSet, top_adj] at h₁ h₂; simp only [Sym2.mem_iff]
  revert h₁ h₂; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide

/-- $K_3$ admits no AVD `4`-total-coloring (`χ''_a(K_3) > 4`). -/
theorem not_avdTotalColorable_top_fin_three_four :
    ¬ (⊤ : SimpleGraph (Fin 3)).AvdTotalColorable 4 := by
  classical
  rintro ⟨c, hc⟩
  let G : SimpleGraph (Fin 3) := ⊤
  have hmiss : ∀ v : Fin 3, ∃ a : Fin 4, a ∉ G.totalColorSet c v := fun v ↦ by
    by_contra! hall
    have hnc := congrArg Set.ncard (Set.eq_univ_iff_forall.mpr hall)
    rw [G.ncard_totalColorSet c v, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    have hdeg : G.degree v = 2 := by simp [G]
    omega
  let m : Fin 3 → Fin 4 := fun v ↦ (hmiss v).choose
  have hm_not : ∀ v : Fin 3, m v ∉ G.totalColorSet c v := fun v ↦ (hmiss v).choose_spec
  have hm_inj : Function.Injective m := fun u v huv ↦ by_contra fun hne ↦
    have hset : ∀ w : Fin 3, G.totalColorSet c w = ({m w} : Set (Fin 4))ᶜ := fun w ↦ by
      refine Set.eq_of_subset_of_ncard_le (fun _ hx hxeq ↦ hm_not w (hxeq ▸ hx)) ?_
        (Set.toFinite _)
      rw [G.ncard_totalColorSet c w, show G.degree w = 2 by simp [G], Set.ncard_compl,
        Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
    hc.ne_of_adj hne (by rw [hset u, hset v, huv])
  let fib (a : Fin 4) : Finset (Fin 3 ⊕ G.edgeSet) := Finset.univ.filter fun x ↦ c x = a
  have hfib_le_two : ∀ a : Fin 4, (fib a).card ≤ 2 := fun a ↦ by
    by_contra! hgt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hgt
    have hc_eq : ∀ {p q}, p ∈ fib a → q ∈ fib a → c p = c q := fun hp hq ↦
      (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    have hV : ∀ {u₁ u₂ : Fin 3}, (Sum.inl u₁ : Fin 3 ⊕ G.edgeSet) ≠ Sum.inl u₂ →
        c (Sum.inl u₁) = c (Sum.inl u₂) → False := fun hne heq ↦
      c.valid (totalGraph_adj_inl_inl.mpr (fun h ↦ hne (congrArg Sum.inl h))) heq
    have hE : ∀ {e₁ e₂ : G.edgeSet}, (Sum.inr e₁ : Fin 3 ⊕ G.edgeSet) ≠ Sum.inr e₂ →
        c (Sum.inr e₁) = c (Sum.inr e₂) → False := fun hne heq ↦
      c.valid (totalGraph_adj_inr_inr.mpr ⟨fun h ↦ hne (congrArg Sum.inr h),
        topFinThree_edge_inter_nonempty _ _⟩) heq
    rcases x with u₁ | e₁ <;> rcases y with u₂ | e₂ <;> rcases z with u₃ | e₃ <;>
      first | exact hV hxy (hc_eq hx hy) | exact hV hxz (hc_eq hx hz) |
        exact hV hyz (hc_eq hy hz) | exact hE hxy (hc_eq hx hy) |
        exact hE hxz (hc_eq hx hz) | exact hE hyz (hc_eq hy hz)
  have hfib_miss : ∀ v : Fin 3, (fib (m v)).card ≤ 1 := fun v ↦
    Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hne ↦ by
      have hcx := (Finset.mem_filter.mp hx).2; have hcy := (Finset.mem_filter.mp hy).2
      have hnot_inl : ∀ z, c z = m v → z ≠ Sum.inl v := fun z hcz h ↦
        hm_not v (by rw [← hcz, h, mem_totalColorSet_iff]; exact Or.inl rfl)
      have hnot_inr : ∀ e : G.edgeSet, c (Sum.inr e) = m v → v ∉ (e : Sym2 (Fin 3)) :=
        fun e hce hve ↦ hm_not v (by rw [← hce, mem_totalColorSet_iff]; exact Or.inr ⟨e, hve, rfl⟩)
      rcases x with u₁ | e₁ <;> rcases y with u₂ | e₂
      · exact c.valid (totalGraph_adj_inl_inl.mpr fun h ↦ hne (congrArg Sum.inl h))
          (hcx.trans hcy.symm)
      · exact c.valid (totalGraph_adj_inl_inr.mpr (topFinThree_edge_mem_of_notMem
          (fun h ↦ hnot_inl _ hcx (congrArg Sum.inl h)) (hnot_inr e₂ hcy))) (hcx.trans hcy.symm)
      · exact c.valid (totalGraph_adj_inr_inl.mpr (topFinThree_edge_mem_of_notMem
          (fun h ↦ hnot_inl _ hcy (congrArg Sum.inl h)) (hnot_inr e₁ hcx))) (hcx.trans hcy.symm)
      · exact c.valid (totalGraph_adj_inr_inr.mpr ⟨fun h ↦ hne (congrArg Sum.inr h),
          topFinThree_edge_inter_nonempty e₁ e₂⟩) (hcx.trans hcy.symm)
  have hsum : 6 = ∑ a : Fin 4, (fib a).card := by
    rw [← show Fintype.card (Fin 3 ⊕ G.edgeSet) = 6 by
        rw [Fintype.card_sum, Fintype.card_fin, card_edgeSet,
          card_edgeFinset_top_eq_card_choose_two]
        decide, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := c)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  let img : Finset (Fin 4) := Finset.univ.image m
  have himg : img.card = 3 := by
    rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_fin]
  have hcompl : imgᶜ.card = 1 := by rw [Finset.card_compl, himg, Fintype.card_fin]
  have hsum_le : ∑ a : Fin 4, (fib a).card ≤ 5 := by
    rw [← Finset.sum_add_sum_compl img (fun a ↦ (fib a).card)]
    have h1 : ∑ a ∈ img, (fib a).card ≤ ∑ _a ∈ img, 1 := Finset.sum_le_sum fun a ha ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha; exact hfib_miss v
    have h2 : ∑ a ∈ imgᶜ, (fib a).card ≤ ∑ _a ∈ imgᶜ, 2 := Finset.sum_le_sum fun a _ ↦ hfib_le_two a
    simp only [Finset.sum_const, smul_eq_mul, mul_one, himg, hcompl] at h1 h2; omega
  omega

/-- Exact AVD total chromatic number of $K_3$: `χ''_a(K_3) = 5`. -/
theorem avdTotalChromaticNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).avdTotalChromaticNumber = 5 := by
  rw [show (5 : ℕ∞) = ((4 : ℕ) : ℕ∞) + 1 by norm_cast, avdTotalChromaticNumber_eq_iff]
  exact ⟨⟨topFinThreeAvdColoring, isAvdTotalColoring_topFinThreeAvdColoring⟩,
    not_avdTotalColorable_top_fin_three_four⟩

/-- $K_3$ is AVD total type `3` (`χ''_a(K_3) = Δ(K_3) + 3`), witnessing sharpness of `Δ + 3`. -/
theorem isAvdTotalType_top_fin_three_three : (⊤ : SimpleGraph (Fin 3)).IsAvdTotalType 3 := by
  rw [isAvdTotalType_def, avdTotalChromaticNumber_top_fin_three, maxDegree_top]; norm_cast

end Witnesses

end SimpleGraph
