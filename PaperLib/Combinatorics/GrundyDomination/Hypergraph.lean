module

public import PaperLib.Combinatorics.Hypergraph.BergePath

/-!
# Edge-Covering Hypergraphs, Grundy Covering Sequences, and Direct Products

Reusable Layer-3 foundations for edge-covering hypergraphs, Grundy edge-covering sequences and
Grundy covering numbers, hypergraph direct products, supermultiplicativity, the active-core
reduction to covering hypergraphs with nonempty edges, and the canonical open hypergraph Grundy
product conjecture.

## Main declarations

- **Edge-covering hypergraphs**: `Hypergraph.IsEdgeCovering`,
  `Hypergraph.isEdgeCovering_iff_forall_mem`, `Hypergraph.isEdgeCovering_bot`,
  `Hypergraph.Iso.finite_vertexSet_iff`, `Hypergraph.Iso.hasNonemptyEdges_iff`,
  `Hypergraph.Iso.isEdgeCovering_iff`, and `[Nontrivial]` witnesses on `Fin 2`.
- **Grundy edge sequences & covering number**: `Hypergraph.grundyEdgeFootprint`,
  `Hypergraph.IsGrundyEdgeSeq`, `Hypergraph.isGrundyEdgeSeq_iff_not_subset_iUnion`,
  `Hypergraph.isGrundyEdgeSeq_nil`, `Hypergraph.isGrundyEdgeSeq_singleton_iff`,
  `Hypergraph.isGrundyEdgeSeq_concat_iff`, `Hypergraph.IsGrundyEdgeSeq.nodup`,
  `Hypergraph.IsGrundyEdgeSeq.length_le_ncard`, `Hypergraph.grundyCoveringNumber`,
  `Hypergraph.bddAbove_grundyEdgeSeq_lengths`,
  `Hypergraph.IsGrundyEdgeSeq.length_le_grundyCoveringNumber`,
  `Hypergraph.grundyCoveringNumber_le_iff`, `Hypergraph.exists_isGrundyEdgeSeq_length_eq`,
  `Hypergraph.grundyCoveringNumber_le_order`, `Hypergraph.grundyCoveringNumber_bot`,
  `Hypergraph.Iso.grundyCoveringNumber_eq`, and `[Nontrivial]` witnesses on `Fin 2`.
- **Hypergraph direct product & supermultiplicativity**: `Hypergraph.prod`,
  `Hypergraph.prod_vertexSet`, `Hypergraph.prod_edgeSet`, `Hypergraph.mem_prod_edgeSet_iff`,
  `Hypergraph.prod_finite_vertexSet`, `Hypergraph.HasNonemptyEdges.prod`,
  `Hypergraph.IsEdgeCovering.prod`, `Hypergraph.prodCommIso`, `Hypergraph.prodCongrIso`,
  `Hypergraph.IsGrundyEdgeSeq.prod_flatMap`, `Hypergraph.grundyCoveringNumber_mul_le_prod`.
- **Active core reduction**: `Hypergraph.activeCore`, `Hypergraph.activeCore_vertexSet`,
  `Hypergraph.activeCore_edgeSet`, `Hypergraph.activeCore_finite_vertexSet`,
  `Hypergraph.hasNonemptyEdges_activeCore`, `Hypergraph.isEdgeCovering_activeCore`,
  `Hypergraph.isGrundyEdgeSeq_activeCore_iff`, `Hypergraph.grundyCoveringNumber_activeCore`,
  `Hypergraph.activeCore_prod`, `Hypergraph.grundyCoveringNumber_prod_eq_mul_of_activeCore`.
- **Open hypergraph Grundy product conjecture**: `Hypergraph.GrundyProductConjecture`,
  `Hypergraph.GrundyProductConjectureCovering`,
  `Hypergraph.GrundyProductConjecture.grundyCoveringNumber_prod`,
  `Hypergraph.GrundyProductConjectureCovering.grundyCoveringNumber_prod`,
  `Hypergraph.grundyProductConjecture_iff_covering`,
  `Hypergraph.grundyProductConjecture_iff_le_mul`.
-/

@[expose] public section

namespace Hypergraph

/-! ### 1. Edge-Covering Hypergraphs and Grundy Covering Sequences -/

section EdgeCoveringAndGrundy

variable {V W : Type*}

/-- A hypergraph `H` is **edge-covering** (has no isolated vertices) if the union of its hyperedges
equals its vertex set: `⋃₀ E(H) = V(H)`. -/
def IsEdgeCovering (H : Hypergraph V) : Prop := ⋃₀ E(H) = V(H)

lemma isEdgeCovering_def (H : Hypergraph V) : H.IsEdgeCovering = (⋃₀ E(H) = V(H)) := rfl

@[simp, grind =]
lemma isEdgeCovering_iff (H : Hypergraph V) : H.IsEdgeCovering ↔ ⋃₀ E(H) = V(H) := Iff.rfl

/-- A hypergraph `H` is edge-covering if and only if every vertex `v ∈ V(H)` belongs to some
hyperedge `e ∈ E(H)`. -/
theorem isEdgeCovering_iff_forall_mem (H : Hypergraph V) :
    H.IsEdgeCovering ↔ ∀ v ∈ V(H), ∃ e ∈ E(H), v ∈ e := by
  rw [isEdgeCovering_iff, Set.Subset.antisymm_iff]
  exact ⟨fun h v hv ↦ Set.mem_sUnion.mp (h.2 hv),
    fun h ↦ ⟨H.sUnion_edgeSet_subset_vertexSet, fun v hv ↦ Set.mem_sUnion.mpr (h v hv)⟩⟩

/-- The empty hypergraph `⊥` is vacuously edge-covering. -/
theorem isEdgeCovering_bot : (⊥ : Hypergraph V).IsEdgeCovering := by simp

private def pairCoverFinTwo : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {{0}, {1}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Positive non-vacuity witness on the nontrivial carrier `Fin 2` for
`Hypergraph.IsEdgeCovering`. -/
theorem exists_isEdgeCovering_fin_two :
    ∃ H : Hypergraph (Fin 2), V(H) = Set.univ ∧ E(H).Nonempty ∧ H.IsEdgeCovering := by
  refine ⟨pairCoverFinTwo, rfl, ⟨{0}, Or.inl rfl⟩,
    (isEdgeCovering_iff_forall_mem _).mpr fun v _ ↦ ?_⟩
  fin_cases v
  · exact ⟨{0}, Or.inl rfl, rfl⟩
  · exact ⟨{1}, Or.inr rfl, rfl⟩

/-- Negative non-vacuity witness on the nontrivial carrier `Fin 2` for
`Hypergraph.IsEdgeCovering`. -/
theorem exists_not_isEdgeCovering_fin_two :
    ∃ H : Hypergraph (Fin 2), V(H) = Set.univ ∧ ¬ H.IsEdgeCovering := by
  refine ⟨trivialOn Set.univ, rfl, fun h ↦ ?_⟩
  obtain ⟨_, he, -⟩ := (isEdgeCovering_iff_forall_mem _).mp h 0 (Set.mem_univ 0)
  exact he

/-- A hypergraph isomorphism preserves finiteness of vertex sets. -/
theorem Iso.finite_vertexSet_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    V(G).Finite ↔ V(H).Finite := by
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]; exact Equiv.finite_iff φ.toEquiv

/-- A hypergraph isomorphism preserves nonemptiness of hyperedges. -/
theorem Iso.hasNonemptyEdges {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : G.HasNonemptyEdges) : H.HasNonemptyEdges := by
  intro f hf; rw [← φ.map_edgeSet] at hf; obtain ⟨e, he, rfl⟩ := hf; obtain ⟨x, hx⟩ := hG e he
  exact ⟨(φ.toEquiv ⟨x, G.mem_vertexSet_of_mem_edgeSet he hx⟩).val,
    (val_mem_mapSet_iff φ.toEquiv ⟨x, G.mem_vertexSet_of_mem_edgeSet he hx⟩).mpr hx⟩

/-- A hypergraph isomorphism preserves `Hypergraph.HasNonemptyEdges` in both directions. -/
theorem Iso.hasNonemptyEdges_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.HasNonemptyEdges ↔ H.HasNonemptyEdges := ⟨φ.hasNonemptyEdges, φ.symm.hasNonemptyEdges⟩

/-- A hypergraph isomorphism preserves the edge-covering property. -/
theorem Iso.isEdgeCovering {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : G.IsEdgeCovering) : H.IsEdgeCovering := by
  rw [isEdgeCovering_iff_forall_mem] at hG ⊢; intro y hy
  let x := φ.toEquiv.symm ⟨y, hy⟩; obtain ⟨e, he, hxe⟩ := hG x.val x.property
  refine ⟨mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he, ?_⟩
  have hy' : (φ.toEquiv x).val = y := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨y, hy⟩)
  exact hy' ▸ (val_mem_mapSet_iff φ.toEquiv x).mpr hxe

/-- A hypergraph isomorphism preserves `Hypergraph.IsEdgeCovering` in both directions. -/
theorem Iso.isEdgeCovering_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.IsEdgeCovering ↔ H.IsEdgeCovering := ⟨φ.isEdgeCovering, φ.symm.isEdgeCovering⟩

/-- The **Grundy edge footprint** of the `i`-th entry `S[i]` in a hyperedge list `S` with respect
to `H`: the vertices of `S[i] ∩ V(H)` not belonging to any strictly earlier entry `S[j]`
(`j < i`). -/
def grundyEdgeFootprint (H : Hypergraph V) (S : List (Set V)) (i : Fin S.length) : Set V :=
  (S[i] ∩ V(H)) \ ⋃ (j : Fin S.length) (_ : j < i), S[j]

lemma grundyEdgeFootprint_def (H : Hypergraph V) (S : List (Set V)) (i : Fin S.length) :
    H.grundyEdgeFootprint S i = (S[i] ∩ V(H)) \ ⋃ (j : Fin S.length) (_ : j < i), S[j] := rfl

@[simp, grind =]
lemma mem_grundyEdgeFootprint_iff (H : Hypergraph V) (S : List (Set V)) (i : Fin S.length)
    (v : V) : v ∈ H.grundyEdgeFootprint S i ↔
      v ∈ S[i] ∧ v ∈ V(H) ∧ ∀ j : Fin S.length, j < i → v ∉ S[j] := by
  simp [grundyEdgeFootprint_def, and_assoc]

lemma grundyEdgeFootprint_subset (H : Hypergraph V) (S : List (Set V)) (i : Fin S.length) :
    H.grundyEdgeFootprint S i ⊆ S[i] := Set.sdiff_subset.trans Set.inter_subset_left

lemma grundyEdgeFootprint_subset_vertexSet (H : Hypergraph V) (S : List (Set V))
    (i : Fin S.length) : H.grundyEdgeFootprint S i ⊆ V(H) :=
  Set.sdiff_subset.trans Set.inter_subset_right

lemma grundyEdgeFootprint_eq_sdiff_of_subset {H : Hypergraph V} {S : List (Set V)}
    {i : Fin S.length} (hi : S[i] ⊆ V(H)) :
    H.grundyEdgeFootprint S i = S[i] \ ⋃ (j : Fin S.length) (_ : j < i), S[j] := by
  rw [grundyEdgeFootprint_def, Set.inter_eq_left.mpr hi]

/-- A list `S` of vertex subsets is a **Grundy edge-covering sequence** of `H` if every entry of `S`
is a hyperedge of `H` and every entry `S[i]` covers at least one vertex not covered by any strictly
earlier entry `S[j]` (`j < i`). -/
def IsGrundyEdgeSeq (H : Hypergraph V) (S : List (Set V)) : Prop :=
  (∀ e ∈ S, e ∈ E(H)) ∧ ∀ i : Fin S.length, (H.grundyEdgeFootprint S i).Nonempty

lemma isGrundyEdgeSeq_def (H : Hypergraph V) (S : List (Set V)) :
    H.IsGrundyEdgeSeq S =
      ((∀ e ∈ S, e ∈ E(H)) ∧ ∀ i : Fin S.length, (H.grundyEdgeFootprint S i).Nonempty) := rfl

@[simp, grind =]
lemma isGrundyEdgeSeq_iff (H : Hypergraph V) (S : List (Set V)) :
    H.IsGrundyEdgeSeq S ↔
      (∀ e ∈ S, e ∈ E(H)) ∧ ∀ i : Fin S.length, (H.grundyEdgeFootprint S i).Nonempty := Iff.rfl

/-- A list `S` of hyperedges of `H` is a Grundy edge-covering sequence iff no entry `S[i]` is
contained in the union of the strictly earlier entries `S[j]` (`j < i`). -/
theorem isGrundyEdgeSeq_iff_not_subset_iUnion (H : Hypergraph V) (S : List (Set V)) :
    H.IsGrundyEdgeSeq S ↔
      (∀ e ∈ S, e ∈ E(H)) ∧
        ∀ i : Fin S.length, ¬ S[i] ⊆ ⋃ (j : Fin S.length) (_ : j < i), S[j] := by
  rw [isGrundyEdgeSeq_iff]
  refine and_congr_right fun hE ↦ forall_congr' fun i ↦ ?_
  rw [grundyEdgeFootprint_eq_sdiff_of_subset
    (H.subset_vertexSet_of_mem_edgeSet (hE S[i] (List.getElem_mem i.isLt))), Set.sdiff_nonempty]

/-- The empty list `[]` is a Grundy edge-covering sequence of any hypergraph `H`. -/
theorem isGrundyEdgeSeq_nil (H : Hypergraph V) : H.IsGrundyEdgeSeq [] := by simp

theorem isGrundyEdgeSeq_singleton_iff (H : Hypergraph V) (e : Set V) :
    H.IsGrundyEdgeSeq [e] ↔ e ∈ E(H) ∧ e.Nonempty := by
  rw [isGrundyEdgeSeq_iff]
  refine ⟨fun ⟨hE, hF⟩ ↦ ⟨hE e (by simp), (hF 0).mono (H.grundyEdgeFootprint_subset [e] 0)⟩,
    fun ⟨he, ⟨v, hv⟩⟩ ↦ ⟨by simpa using he, fun i ↦ ?_⟩⟩
  fin_cases i
  exact ⟨v, (H.mem_grundyEdgeFootprint_iff [e] 0 v).mpr
    ⟨hv, H.mem_vertexSet_of_mem_edgeSet he hv, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩⟩

/-- Appending a hyperedge `e` to `S` yields a Grundy edge-covering sequence iff `S` is a Grundy
edge-covering sequence, `e ∈ E(H)`, and `e` is not covered by the union of the hyperedges in `S`. -/
theorem isGrundyEdgeSeq_concat_iff (H : Hypergraph V) (S : List (Set V)) (e : Set V) :
    H.IsGrundyEdgeSeq (S ++ [e]) ↔ H.IsGrundyEdgeSeq S ∧ e ∈ E(H) ∧ ¬ e ⊆ ⋃ f ∈ S, f := by
  have hfoot_lt : ∀ (i : Fin S.length) (v : V),
      v ∈ H.grundyEdgeFootprint (S ++ [e]) ⟨i.val, by simp [Nat.lt_succ_of_lt i.isLt]⟩ ↔
        v ∈ H.grundyEdgeFootprint S i := by
    intro i v
    simp only [mem_grundyEdgeFootprint_iff, Fin.getElem_fin, List.getElem_append_left i.isLt]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · simpa [List.getElem_append_left j.isLt] using
        h ⟨j.val, by simp [Nat.lt_succ_of_lt j.isLt]⟩ (Fin.mk_lt_mk.mpr hj)
    · have hjS : j.val < S.length := lt_trans hj i.isLt
      simpa [List.getElem_append_left hjS] using h ⟨j.val, hjS⟩ (Fin.mk_lt_mk.mpr hj)
  have hfoot_end : ∀ (v : V), v ∈ H.grundyEdgeFootprint (S ++ [e]) ⟨S.length, by simp⟩ ↔
      v ∈ e ∧ v ∈ V(H) ∧ v ∉ ⋃ f ∈ S, f := by
    intro v
    simp only [mem_grundyEdgeFootprint_iff, Fin.getElem_fin, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_cons_zero, Set.mem_iUnion, exists_prop, not_exists, not_and]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h f hfS ↦ ?_, fun h j hj ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfS
      simpa [List.getElem_append_left hj] using
        h ⟨j, by simp [Nat.lt_succ_of_lt hj]⟩ (Fin.mk_lt_mk.mpr hj)
    · have hjS : j.val < S.length := hj
      simpa [List.getElem_append_left hjS] using h S[j.val] (List.getElem_mem hjS)
  rw [isGrundyEdgeSeq_iff, isGrundyEdgeSeq_iff,
    show (∀ f ∈ S ++ [e], f ∈ E(H)) ↔ (∀ f ∈ S, f ∈ E(H)) ∧ e ∈ E(H) by simp [or_imp, forall_and]]
  constructor
  · rintro ⟨⟨hES, heE⟩, hF⟩
    refine ⟨⟨hES, fun i ↦ let ⟨v, hv⟩ := hF ⟨i.val, by simp [Nat.lt_succ_of_lt i.isLt]⟩;
      ⟨v, (hfoot_lt i v).mp hv⟩⟩, heE, fun hsub ↦ ?_⟩
    obtain ⟨v, hv⟩ := hF ⟨S.length, by simp⟩
    obtain ⟨hve, -, hvnot⟩ := (hfoot_end v).mp hv; exact hvnot (hsub hve)
  · rintro ⟨⟨hES, hS⟩, heE, henot⟩
    refine ⟨⟨hES, heE⟩, fun i ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using i.isLt)) with hlt | heq
    · obtain ⟨v, hv⟩ := hS ⟨i.val, hlt⟩; exact ⟨v, (hfoot_lt ⟨i.val, hlt⟩ v).mpr hv⟩
    · obtain ⟨v, hve, hvnot⟩ := Set.not_subset.mp henot
      have hi_eq : i = ⟨S.length, by simp⟩ := Fin.ext heq
      exact ⟨v, hi_eq ▸ (hfoot_end v).mpr ⟨hve, H.mem_vertexSet_of_mem_edgeSet heE hve, hvnot⟩⟩

/-- Every Grundy edge-covering sequence has pairwise distinct hyperedges. -/
theorem IsGrundyEdgeSeq.nodup {H : Hypergraph V} {S : List (Set V)} (hS : H.IsGrundyEdgeSeq S) :
    S.Nodup := by
  refine List.nodup_iff_injective_getElem.mpr fun i j hij ↦ ?_
  dsimp only at hij; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · obtain ⟨v, hv⟩ := hS.2 j
    obtain ⟨hvj, -, hall⟩ := (H.mem_grundyEdgeFootprint_iff S j v).mp hv
    exact hall i hlt (hij ▸ hvj)
  · obtain ⟨v, hv⟩ := hS.2 i
    obtain ⟨hvi, -, hall⟩ := (H.mem_grundyEdgeFootprint_iff S i v).mp hv
    exact hall j hlt (hij.symm ▸ hvi)

/-- In a hypergraph with finite vertex set, every Grundy edge-covering sequence has length at most
`V(H).ncard`. -/
theorem IsGrundyEdgeSeq.length_le_ncard {H : Hypergraph V} {S : List (Set V)}
    (hS : H.IsGrundyEdgeSeq S) (hV : V(H).Finite) : S.length ≤ V(H).ncard := by
  classical
  let f : Fin S.length → V := fun i ↦ (hS.2 i).choose
  have hf_mem : ∀ i : Fin S.length, f i ∈ H.grundyEdgeFootprint S i := fun i ↦ (hS.2 i).choose_spec
  have hf_inj : Function.Injective f := by
    intro i j hij; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · obtain ⟨hvi, -, -⟩ := (H.mem_grundyEdgeFootprint_iff S i (f i)).mp (hf_mem i)
      obtain ⟨-, -, hall⟩ := (H.mem_grundyEdgeFootprint_iff S j (f j)).mp (hf_mem j)
      exact hall i hlt (hij ▸ hvi)
    · obtain ⟨hvj, -, -⟩ := (H.mem_grundyEdgeFootprint_iff S j (f j)).mp (hf_mem j)
      obtain ⟨-, -, hall⟩ := (H.mem_grundyEdgeFootprint_iff S i (f i)).mp (hf_mem i)
      exact hall j hlt (hij.symm ▸ hvj)
  have hsub : Finset.univ.image f ⊆ hV.toFinset := fun v hv ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact hV.mem_toFinset.mpr (H.grundyEdgeFootprint_subset_vertexSet S i (hf_mem i))
  calc S.length = (Finset.univ : Finset (Fin S.length)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ hV.toFinset.card := Finset.card_le_card hsub
    _ = V(H).ncard := (Set.ncard_eq_toFinset_card V(H) hV).symm

/-- Pushing a Grundy edge-covering sequence forward along a hypergraph isomorphism yields a Grundy
edge-covering sequence. -/
theorem Iso.isGrundyEdgeSeq_map {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {S : List (Set V)} (hS : G.IsGrundyEdgeSeq S) :
    H.IsGrundyEdgeSeq (S.map (mapSet φ.toEquiv)) := by
  refine ⟨fun f hf ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    exact φ.map_edgeSet ▸ Set.mem_image_of_mem _ (hS.1 e he)
  · have hi : i.val < S.length := by simpa using i.isLt
    obtain ⟨v, hv⟩ := hS.2 ⟨i.val, hi⟩
    obtain ⟨hvi, hvV, hall⟩ := (G.mem_grundyEdgeFootprint_iff S ⟨i.val, hi⟩ v).mp hv
    refine ⟨(φ.toEquiv ⟨v, hvV⟩).val, (H.mem_grundyEdgeFootprint_iff _ i _).mpr
      ⟨by simpa [Fin.getElem_fin, List.getElem_map] using
          (val_mem_mapSet_iff φ.toEquiv ⟨v, hvV⟩).mpr hvi,
        (φ.toEquiv ⟨v, hvV⟩).property, fun j hj ↦ ?_⟩⟩
    have hj' : j.val < S.length := by simpa using j.isLt
    simpa [Fin.getElem_fin, List.getElem_map, val_mem_mapSet_iff] using hall ⟨j.val, hj'⟩ hj

/-- Positive non-vacuity witness on the nontrivial carrier `Fin 2` for
`Hypergraph.IsGrundyEdgeSeq`. -/
theorem exists_isGrundyEdgeSeq_fin_two :
    ∃ (H : Hypergraph (Fin 2)) (S : List (Set (Fin 2))),
      V(H) = Set.univ ∧ S.length = 2 ∧ H.IsGrundyEdgeSeq S := by
  refine ⟨pairCoverFinTwo, [{0}, {1}], rfl, rfl, ?_⟩
  have h1 : pairCoverFinTwo.IsGrundyEdgeSeq [{0}] :=
    (pairCoverFinTwo.isGrundyEdgeSeq_singleton_iff {0}).mpr ⟨Or.inl rfl, ⟨0, rfl⟩⟩
  exact (pairCoverFinTwo.isGrundyEdgeSeq_concat_iff [{0}] {1}).mpr
    ⟨h1, Or.inr rfl, fun hsub ↦ by simpa using hsub (Set.mem_singleton (1 : Fin 2))⟩

/-- Negative non-vacuity witness on the nontrivial carrier `Fin 2` for
`Hypergraph.IsGrundyEdgeSeq`: repeating a valid hyperedge violates the footprint condition. -/
theorem exists_not_isGrundyEdgeSeq_fin_two :
    ∃ (H : Hypergraph (Fin 2)) (S : List (Set (Fin 2))),
      V(H) = Set.univ ∧ (∀ e ∈ S, e ∈ E(H)) ∧ ¬ H.IsGrundyEdgeSeq S := by
  refine ⟨pairCoverFinTwo, [{0}, {0}], rfl, ?_, fun hS ↦ by simpa using hS.nodup⟩
  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact Or.inl rfl

/-- The **Grundy covering number** of a hypergraph `H`: the maximum length of a Grundy
edge-covering sequence of `H` (meaningful when `V(H).Finite`, where sequence lengths are bounded
above by `V(H).ncard`). -/
noncomputable def grundyCoveringNumber (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : List (Set V), H.IsGrundyEdgeSeq S ∧ S.length = k}

lemma grundyCoveringNumber_def (H : Hypergraph V) :
    H.grundyCoveringNumber =
      sSup {k : ℕ | ∃ S : List (Set V), H.IsGrundyEdgeSeq S ∧ S.length = k} := rfl

/-- When `V(H)` is finite, the lengths of Grundy edge-covering sequences of `H` are bounded
above by `V(H).ncard`. -/
theorem bddAbove_grundyEdgeSeq_lengths {H : Hypergraph V} (hV : V(H).Finite) :
    BddAbove {k : ℕ | ∃ S : List (Set V), H.IsGrundyEdgeSeq S ∧ S.length = k} :=
  ⟨V(H).ncard, fun _ ⟨_, hS, hk⟩ ↦ hk ▸ hS.length_le_ncard hV⟩

/-- In a hypergraph with finite vertex set, every Grundy edge-covering sequence has length at most
`H.grundyCoveringNumber`. -/
theorem IsGrundyEdgeSeq.length_le_grundyCoveringNumber {H : Hypergraph V} {S : List (Set V)}
    (hV : V(H).Finite) (hS : H.IsGrundyEdgeSeq S) : S.length ≤ H.grundyCoveringNumber :=
  le_csSup (H.bddAbove_grundyEdgeSeq_lengths hV) ⟨S, hS, rfl⟩

/-- When `V(H)` is finite, `H.grundyCoveringNumber ≤ k` iff every Grundy edge-covering sequence
of `H` has length at most `k`. -/
theorem grundyCoveringNumber_le_iff {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ} :
    H.grundyCoveringNumber ≤ k ↔ ∀ S : List (Set V), H.IsGrundyEdgeSeq S → S.length ≤ k :=
  ⟨fun hk _ hS ↦ (hS.length_le_grundyCoveringNumber hV).trans hk,
    fun h ↦ csSup_le ⟨0, [], H.isGrundyEdgeSeq_nil, rfl⟩ fun _ ⟨S, hS, hm⟩ ↦ hm ▸ h S hS⟩

/-- Every hypergraph with finite vertex set admits a Grundy edge-covering sequence attaining
`H.grundyCoveringNumber`. -/
theorem exists_isGrundyEdgeSeq_length_eq {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ S : List (Set V), H.IsGrundyEdgeSeq S ∧ S.length = H.grundyCoveringNumber := by
  have hne : {k : ℕ | ∃ S : List (Set V), H.IsGrundyEdgeSeq S ∧ S.length = k}.Nonempty :=
    ⟨0, [], H.isGrundyEdgeSeq_nil, rfl⟩
  exact Nat.sSup_mem hne (H.bddAbove_grundyEdgeSeq_lengths hV)

/-- When `V(H)` is finite, `H.grundyCoveringNumber ≤ H.order`. -/
theorem grundyCoveringNumber_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    H.grundyCoveringNumber ≤ H.order :=
  (H.grundyCoveringNumber_le_iff hV).mpr fun _ hS ↦ hS.length_le_ncard hV

@[simp]
theorem grundyCoveringNumber_bot : (⊥ : Hypergraph V).grundyCoveringNumber = 0 :=
  Nat.eq_zero_of_le_zero ((grundyCoveringNumber_le_order Set.finite_empty).trans_eq bot_order)

/-- Isomorphic hypergraphs have equal Grundy covering numbers. -/
theorem Iso.grundyCoveringNumber_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.grundyCoveringNumber = H.grundyCoveringNumber := by
  rw [grundyCoveringNumber_def, grundyCoveringNumber_def]; congr 1; ext k
  exact ⟨fun ⟨S, hS, hk⟩ ↦ ⟨S.map (mapSet φ.toEquiv), φ.isGrundyEdgeSeq_map hS, by simpa using hk⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨T.map (mapSet φ.symm.toEquiv), φ.symm.isGrundyEdgeSeq_map hT,
      by simpa using hk⟩⟩

end EdgeCoveringAndGrundy

/-! ### 2. Hypergraph Direct Product and Supermultiplicativity -/

section DirectProduct

variable {V₁ V₂ W₁ W₂ : Type*}

/-- The **direct product** `H₁.prod H₂` ($H_1 \times H_2$) of hypergraphs `H₁` and `H₂`: vertex
set `V(H₁) ×ˢ V(H₂)` and hyperedges `e₁ ×ˢ e₂` for `e₁ ∈ E(H₁)` and `e₂ ∈ E(H₂)`. -/
def prod (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂) : Hypergraph (V₁ × V₂) where
  vertexSet := V(H₁) ×ˢ V(H₂)
  edgeSet := {e | ∃ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂), e₁ ×ˢ e₂ = e}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e₁, he₁, e₂, he₂, rfl⟩
    exact Set.prod_mono (H₁.subset_vertexSet_of_mem_edgeSet he₁)
      (H₂.subset_vertexSet_of_mem_edgeSet he₂)

@[simp] theorem prod_vertexSet (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂) :
    V(H₁.prod H₂) = V(H₁) ×ˢ V(H₂) := rfl

theorem prod_edgeSet (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂) :
    E(H₁.prod H₂) = {e | ∃ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂), e₁ ×ˢ e₂ = e} := rfl

@[simp, grind =] theorem mem_prod_edgeSet_iff {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {e : Set (V₁ × V₂)} : e ∈ E(H₁.prod H₂) ↔ ∃ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂), e₁ ×ˢ e₂ = e := Iff.rfl

/-- If `V(H₁)` and `V(H₂)` are finite, then `V(H₁.prod H₂)` is finite. -/
theorem prod_finite_vertexSet {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (h₁ : V(H₁).Finite) (h₂ : V(H₂).Finite) : V(H₁.prod H₂).Finite := h₁.prod h₂

/-- The direct product of hypergraphs with nonempty hyperedges has nonempty hyperedges. -/
theorem HasNonemptyEdges.prod {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (h₁ : H₁.HasNonemptyEdges) (h₂ : H₂.HasNonemptyEdges) : (H₁.prod H₂).HasNonemptyEdges := by
  rintro _ ⟨e₁, he₁, e₂, he₂, rfl⟩; exact (h₁ e₁ he₁).prod (h₂ e₂ he₂)

/-- The direct product of edge-covering hypergraphs is edge-covering. -/
theorem IsEdgeCovering.prod {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (h₁ : H₁.IsEdgeCovering) (h₂ : H₂.IsEdgeCovering) : (H₁.prod H₂).IsEdgeCovering := by
  rw [isEdgeCovering_iff_forall_mem] at h₁ h₂ ⊢
  rintro ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
  obtain ⟨e₁, he₁, hv₁e⟩ := h₁ v₁ hv₁; obtain ⟨e₂, he₂, hv₂e⟩ := h₂ v₂ hv₂
  exact ⟨e₁ ×ˢ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, ⟨hv₁e, hv₂e⟩⟩

/-- Canonical commutativity isomorphism `(H₁.prod H₂).Iso (H₂.prod H₁)`. -/
def prodCommIso (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂) : (H₁.prod H₂).Iso (H₂.prod H₁) :=
  let e : V(H₁.prod H₂) ≃ V(H₂.prod H₁) :=
    { toFun := fun x ↦ ⟨(x.val.2, x.val.1), x.property.2, x.property.1⟩
      invFun := fun y ↦ ⟨(y.val.2, y.val.1), y.property.2, y.property.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  { toEquiv := e
    map_edgeSet' := by
      have hmap : ∀ {e₁ : Set V₁} {e₂ : Set V₂}, e₁ ⊆ V(H₁) → e₂ ⊆ V(H₂) →
          mapSet e (e₁ ×ˢ e₂) = e₂ ×ˢ e₁ := by
        intro e₁ e₂ he₁ he₂; ext ⟨v₂, v₁⟩
        rw [mem_mapSet_iff]; simp only [e, Equiv.coe_fn_mk, Set.mem_prod]
        exact ⟨fun ⟨⟨⟨_, _⟩, _⟩, ⟨hu₁, hu₂⟩, h⟩ ↦ by cases h; exact ⟨hu₂, hu₁⟩,
          fun ⟨hv₂, hv₁⟩ ↦ ⟨⟨(v₁, v₂), he₁ hv₁, he₂ hv₂⟩, ⟨hv₁, hv₂⟩, rfl⟩⟩
      ext f; simp only [Set.mem_image, mem_prod_edgeSet_iff]
      constructor
      · rintro ⟨_, ⟨e₁, he₁, e₂, he₂, rfl⟩, rfl⟩
        exact ⟨e₂, he₂, e₁, he₁, (hmap (H₁.subset_vertexSet_of_mem_edgeSet he₁)
          (H₂.subset_vertexSet_of_mem_edgeSet he₂)).symm⟩
      · rintro ⟨e₂, he₂, e₁, he₁, rfl⟩
        exact ⟨e₁ ×ˢ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩,
          hmap (H₁.subset_vertexSet_of_mem_edgeSet he₁) (H₂.subset_vertexSet_of_mem_edgeSet he₂)⟩ }

/-- Evaluating `prodCommIso` swaps the two vertex coordinates. -/
theorem prodCommIso_toEquiv_apply (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂)
    (x : V(H₁.prod H₂)) : ((prodCommIso H₁ H₂).toEquiv x).val = (x.val.2, x.val.1) := rfl

/-- Functoriality of `Hypergraph.prod` on hypergraph isomorphisms. -/
def prodCongrIso {H₁ : Hypergraph V₁} {H₁' : Hypergraph W₁}
    {H₂ : Hypergraph V₂} {H₂' : Hypergraph W₂}
    (φ₁ : H₁.Iso H₁') (φ₂ : H₂.Iso H₂') : (H₁.prod H₂).Iso (H₁'.prod H₂') :=
  let e : V(H₁.prod H₂) ≃ V(H₁'.prod H₂') :=
    { toFun := fun x ↦
        ⟨((φ₁.toEquiv ⟨x.val.1, x.property.1⟩).val, (φ₂.toEquiv ⟨x.val.2, x.property.2⟩).val),
          (φ₁.toEquiv ⟨x.val.1, x.property.1⟩).property,
              (φ₂.toEquiv ⟨x.val.2, x.property.2⟩).property⟩
      invFun := fun y ↦
        ⟨((φ₁.toEquiv.symm ⟨y.val.1, y.property.1⟩).val,
            (φ₂.toEquiv.symm ⟨y.val.2, y.property.2⟩).val),
          (φ₁.toEquiv.symm ⟨y.val.1, y.property.1⟩).property,
              (φ₂.toEquiv.symm ⟨y.val.2, y.property.2⟩).property⟩
      left_inv := fun ⟨⟨x₁, x₂⟩, hx₁, hx₂⟩ ↦ Subtype.ext <| Prod.ext
        (congrArg Subtype.val (φ₁.toEquiv.symm_apply_apply ⟨x₁, hx₁⟩))
        (congrArg Subtype.val (φ₂.toEquiv.symm_apply_apply ⟨x₂, hx₂⟩))
      right_inv := fun ⟨⟨y₁, y₂⟩, hy₁, hy₂⟩ ↦ Subtype.ext <| Prod.ext
        (congrArg Subtype.val (φ₁.toEquiv.apply_symm_apply ⟨y₁, hy₁⟩))
        (congrArg Subtype.val (φ₂.toEquiv.apply_symm_apply ⟨y₂, hy₂⟩)) }
  { toEquiv := e
    map_edgeSet' := by
      have hmap : ∀ (e₁ : Set V₁) (e₂ : Set V₂),
          mapSet e (e₁ ×ˢ e₂) = mapSet φ₁.toEquiv e₁ ×ˢ mapSet φ₂.toEquiv e₂ := by
        intro e₁ e₂; ext ⟨y₁, y₂⟩
        simp only [mem_mapSet_iff, Set.mem_prod, e, Equiv.coe_fn_mk, Prod.mk.injEq]
        exact ⟨fun ⟨⟨⟨x₁, x₂⟩, hx₁, hx₂⟩, ⟨hxe₁, hxe₂⟩, hy₁, hy₂⟩ ↦
            ⟨⟨⟨x₁, hx₁⟩, hxe₁, hy₁⟩, ⟨⟨x₂, hx₂⟩, hxe₂, hy₂⟩⟩,
          fun ⟨⟨⟨x₁, hx₁⟩, hxe₁, hy₁⟩, ⟨⟨x₂, hx₂⟩, hxe₂, hy₂⟩⟩ ↦
            ⟨⟨(x₁, x₂), hx₁, hx₂⟩, ⟨hxe₁, hxe₂⟩, hy₁, hy₂⟩⟩
      ext f; simp only [Set.mem_image, mem_prod_edgeSet_iff]
      constructor
      · rintro ⟨_, ⟨e₁, he₁, e₂, he₂, rfl⟩, rfl⟩
        exact ⟨mapSet φ₁.toEquiv e₁, φ₁.map_edgeSet ▸ Set.mem_image_of_mem _ he₁,
          mapSet φ₂.toEquiv e₂, φ₂.map_edgeSet ▸ Set.mem_image_of_mem _ he₂, (hmap e₁ e₂).symm⟩
      · rintro ⟨f₁, hf₁, f₂, hf₂, rfl⟩
        rw [← φ₁.map_edgeSet] at hf₁; rw [← φ₂.map_edgeSet] at hf₂
        obtain ⟨e₁, he₁, rfl⟩ := hf₁; obtain ⟨e₂, he₂, rfl⟩ := hf₂
        exact ⟨e₁ ×ˢ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, hmap e₁ e₂⟩ }

/-- Evaluating `prodCongrIso` applies `φ₁` and `φ₂` coordinatewise. -/
theorem prodCongrIso_toEquiv_apply {H₁ : Hypergraph V₁} {H₁' : Hypergraph W₁}
    {H₂ : Hypergraph V₂} {H₂' : Hypergraph W₂} (φ₁ : H₁.Iso H₁') (φ₂ : H₂.Iso H₂')
    (x : V(H₁.prod H₂)) :
    ((prodCongrIso φ₁ φ₂).toEquiv x).val =
      ((φ₁.toEquiv ⟨x.val.1, x.property.1⟩).val, (φ₂.toEquiv ⟨x.val.2, x.property.2⟩).val) := rfl

private lemma length_flatMap_map {α β γ : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → γ) :
    (l₁.flatMap fun a ↦ l₂.map (f a)).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_mul, Nat.add_comm]

private lemma getElem_flatMap_map {α β γ : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → γ)
    (k : ℕ) (hk : k < (l₁.flatMap fun a ↦ l₂.map (f a)).length)
    (hq : k / l₂.length < l₁.length) (hr : k % l₂.length < l₂.length) :
    (l₁.flatMap fun a ↦ l₂.map (f a))[k] = f l₁[k / l₂.length] l₂[k % l₂.length] := by
  induction l₁ generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    have hpos : 0 < l₂.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
    by_cases hkl : k < l₂.length
    · simp [List.flatMap_cons, List.getElem_append_left, hkl, Nat.div_eq_of_lt hkl,
        Nat.mod_eq_of_lt hkl]
    · have hle : l₂.length ≤ k := Nat.le_of_not_lt hkl
      have hk_eq : k - l₂.length + l₂.length = k := Nat.sub_add_cancel hle
      have hdiv : k / l₂.length = (k - l₂.length) / l₂.length + 1 := by
        conv_lhs => rw [← hk_eq]; exact Nat.add_div_right (k - l₂.length) hpos
      have hmod : k % l₂.length = (k - l₂.length) % l₂.length := by
        conv_lhs => rw [← hk_eq]; exact Nat.add_mod_right (k - l₂.length) l₂.length
      have hk' : k - l₂.length < (as.flatMap fun x ↦ l₂.map (f x)).length := by
        rw [List.flatMap_cons, List.length_append, List.length_map] at hk; omega
      have hq' : (k - l₂.length) / l₂.length < as.length := by
        simp only [List.length_cons] at hq; omega
      have hget := ih (k - l₂.length) hk' hq' (hmod ▸ hr)
      simp only [List.flatMap_cons]
      rw [List.getElem_append_right (by simpa using hle)]
      simp only [List.length_map, hget, hdiv, hmod, List.getElem_cons_succ]

/-- The lexicographic product of two Grundy edge-covering sequences `S₁` in `H₁` and `S₂` in `H₂`
is a Grundy edge-covering sequence in `H₁.prod H₂`. -/
theorem IsGrundyEdgeSeq.prod_flatMap {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {S₁ : List (Set V₁)} {S₂ : List (Set V₂)}
    (hS₁ : H₁.IsGrundyEdgeSeq S₁) (hS₂ : H₂.IsGrundyEdgeSeq S₂) :
    (H₁.prod H₂).IsGrundyEdgeSeq (S₁.flatMap fun e₁ ↦ S₂.map fun e₂ ↦ e₁ ×ˢ e₂) := by
  let S := S₁.flatMap fun e₁ ↦ S₂.map fun e₂ ↦ e₁ ×ˢ e₂
  have hlen : S.length = S₁.length * S₂.length := length_flatMap_map S₁ S₂ (· ×ˢ ·)
  refine ⟨fun e he ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨e₁, he₁, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he'
    exact ⟨e₁, hS₁.1 e₁ he₁, e₂, hS₂.1 e₂ he₂, rfl⟩
  · have hi_mul : i.val < S₁.length * S₂.length := hlen ▸ i.isLt
    have hpos : 0 < S₂.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi_mul
    have hq : i.val / S₂.length < S₁.length :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm S₁.length S₂.length ▸ hi_mul)
    have hr : i.val % S₂.length < S₂.length := Nat.mod_lt _ hpos
    obtain ⟨v₁, hv₁⟩ := hS₁.2 ⟨i.val / S₂.length, hq⟩
    obtain ⟨v₂, hv₂⟩ := hS₂.2 ⟨i.val % S₂.length, hr⟩
    obtain ⟨hv₁e, hv₁V, hv₁all⟩ :=
      (H₁.mem_grundyEdgeFootprint_iff S₁ ⟨i.val / S₂.length, hq⟩ v₁).mp hv₁
    obtain ⟨hv₂e, hv₂V, hv₂all⟩ :=
      (H₂.mem_grundyEdgeFootprint_iff S₂ ⟨i.val % S₂.length, hr⟩ v₂).mp hv₂
    refine ⟨(v₁, v₂), ((H₁.prod H₂).mem_grundyEdgeFootprint_iff S i (v₁, v₂)).mpr
      ⟨?_, ⟨hv₁V, hv₂V⟩, fun j hj ↦ ?_⟩⟩
    · rw [Fin.getElem_fin, getElem_flatMap_map S₁ S₂
        (· ×ˢ ·) i.val i.isLt hq hr]; exact ⟨hv₁e, hv₂e⟩
    · have hj_mul : j.val < S₁.length * S₂.length := hlen ▸ j.isLt
      have hqj : j.val / S₂.length < S₁.length :=
        Nat.div_lt_of_lt_mul (Nat.mul_comm S₁.length S₂.length ▸ hj_mul)
      have hrj : j.val % S₂.length < S₂.length := Nat.mod_lt _ hpos
      rw [Fin.getElem_fin, getElem_flatMap_map S₁ S₂ (· ×ˢ ·) j.val j.isLt hqj hrj]
      rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le (Nat.div_le_div_right (le_of_lt hj)) with hdiv_lt | hdiv_eq
      · exact hv₁all ⟨j.val / S₂.length, hqj⟩ (Fin.mk_lt_mk.mpr hdiv_lt) h1
      · have hmod_lt : j.val % S₂.length < i.val % S₂.length := by
          have hj_eq := Nat.div_add_mod j.val S₂.length
          have hi_eq := Nat.div_add_mod i.val S₂.length
          rw [hdiv_eq] at hj_eq; have : j.val < i.val := hj; omega
        exact hv₂all ⟨j.val % S₂.length, hrj⟩ (Fin.mk_lt_mk.mpr hmod_lt) h2

/-- **Supermultiplicativity of the Grundy covering number under hypergraph direct products.** -/
theorem grundyCoveringNumber_mul_le_prod {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (h₁ : V(H₁).Finite) (h₂ : V(H₂).Finite) :
    H₁.grundyCoveringNumber * H₂.grundyCoveringNumber ≤ (H₁.prod H₂).grundyCoveringNumber := by
  obtain ⟨S₁, hS₁, hlen₁⟩ := H₁.exists_isGrundyEdgeSeq_length_eq h₁
  obtain ⟨S₂, hS₂, hlen₂⟩ := H₂.exists_isGrundyEdgeSeq_length_eq h₂
  rw [← hlen₁, ← hlen₂, ← length_flatMap_map S₁ S₂ (· ×ˢ ·)]
  exact (hS₁.prod_flatMap hS₂).length_le_grundyCoveringNumber (h₁.prod h₂)

end DirectProduct

/-! ### 3. Active Core Reduction -/

section ActiveCore

variable {V V₁ V₂ : Type*}

/-- The **active core** of a hypergraph `H`: obtained by discarding isolated vertices and the empty
hyperedge, with vertex set `⋃₀ E(H)` and hyperedge set `E(H) \ {∅}`. -/
def activeCore (H : Hypergraph V) : Hypergraph V where
  vertexSet := ⋃₀ E(H)
  edgeSet := E(H) \ {∅}
  subset_vertexSet_of_mem_edgeSet' _ he := Set.subset_sUnion_of_mem he.1

@[simp] theorem activeCore_vertexSet (H : Hypergraph V) : V(H.activeCore) = ⋃₀ E(H) := rfl

@[simp] theorem activeCore_edgeSet (H : Hypergraph V) : E(H.activeCore) = E(H) \ {∅} := rfl

/-- If `V(H)` is finite, then `V(H.activeCore)` is finite. -/
theorem activeCore_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) :
    V(H.activeCore).Finite := hV.subset H.sUnion_edgeSet_subset_vertexSet

/-- The active core of any hypergraph has nonempty hyperedges. -/
theorem hasNonemptyEdges_activeCore (H : Hypergraph V) : H.activeCore.HasNonemptyEdges :=
  hasNonemptyEdges_iff_empty_notMem.mpr fun h ↦ h.2 rfl

/-- The active core of any hypergraph is edge-covering. -/
theorem isEdgeCovering_activeCore (H : Hypergraph V) : H.activeCore.IsEdgeCovering := by
  rw [isEdgeCovering_iff, activeCore_vertexSet, activeCore_edgeSet]
  ext v; simp only [Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨e, ⟨he, _⟩, hv⟩ ↦ ⟨e, he, hv⟩,
    fun ⟨e, he, hv⟩ ↦ ⟨e, ⟨he, fun h0 ↦ Set.notMem_empty v (h0 ▸ hv)⟩, hv⟩⟩

/-- Passing to the active core leaves Grundy edge-covering sequences unchanged. -/
theorem isGrundyEdgeSeq_activeCore_iff (H : Hypergraph V) (S : List (Set V)) :
    H.activeCore.IsGrundyEdgeSeq S ↔ H.IsGrundyEdgeSeq S := by
  rw [isGrundyEdgeSeq_iff, isGrundyEdgeSeq_iff]
  constructor
  · rintro ⟨hE, hF⟩
    refine ⟨fun e he ↦ (hE e he).1, fun i ↦ ?_⟩
    obtain ⟨v, hv⟩ := hF i
    obtain ⟨hvi, hvV, hall⟩ := (H.activeCore.mem_grundyEdgeFootprint_iff S i v).mp hv
    exact ⟨v, (H.mem_grundyEdgeFootprint_iff S i v).mpr
      ⟨hvi, H.sUnion_edgeSet_subset_vertexSet hvV, hall⟩⟩
  · rintro ⟨hE, hF⟩
    refine ⟨fun e he ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; obtain ⟨v, hv⟩ := hF ⟨i, hi⟩
      have hvi : v ∈ S[i] := H.grundyEdgeFootprint_subset S ⟨i, hi⟩ hv
      exact ⟨hE S[i] he, fun h0 ↦ Set.notMem_empty v (Set.mem_singleton_iff.mp h0 ▸ hvi)⟩
    · obtain ⟨v, hv⟩ := hF i; obtain ⟨hvi, -, hall⟩ := (H.mem_grundyEdgeFootprint_iff S i v).mp hv
      exact ⟨v, (H.activeCore.mem_grundyEdgeFootprint_iff S i v).mpr
        ⟨hvi, Set.mem_sUnion.mpr ⟨S[i], hE S[i] (List.getElem_mem i.isLt), hvi⟩, hall⟩⟩

/-- Passing to the active core preserves the Grundy covering number. -/
@[simp] theorem grundyCoveringNumber_activeCore (H : Hypergraph V) :
    H.activeCore.grundyCoveringNumber = H.grundyCoveringNumber := by
  simp only [grundyCoveringNumber_def, isGrundyEdgeSeq_activeCore_iff]

/-- Taking the active core commutes with the hypergraph direct product. -/
theorem activeCore_prod (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂) :
    (H₁.prod H₂).activeCore = H₁.activeCore.prod H₂.activeCore := by
  ext x
  · rcases x with ⟨v₁, v₂⟩
    simp only [activeCore_vertexSet, prod_vertexSet, Set.mem_sUnion, Set.mem_prod,
      mem_prod_edgeSet_iff]
    constructor
    · rintro ⟨_, ⟨e₁, he₁, e₂, he₂, rfl⟩, hv₁, hv₂⟩; exact ⟨⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩
    · rintro ⟨⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩; exact ⟨e₁ ×ˢ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, hv₁, hv₂⟩
  · simp only [activeCore_edgeSet, Set.mem_sdiff, Set.mem_singleton_iff, mem_prod_edgeSet_iff]
    constructor
    · rintro ⟨⟨e₁, he₁, e₂, he₂, rfl⟩, hne⟩
      exact ⟨e₁, ⟨he₁, fun h1 ↦ hne (by simp [h1])⟩,
        e₂, ⟨he₂, fun h2 ↦ hne (by simp [h2])⟩, rfl⟩
    · rintro ⟨e₁, ⟨he₁, hne₁⟩, e₂, ⟨he₂, hne₂⟩, rfl⟩
      exact ⟨⟨e₁, he₁, e₂, he₂, rfl⟩,
        ((Set.ne_empty_iff_nonempty.mp hne₁).prod
          (Set.ne_empty_iff_nonempty.mp hne₂)).ne_empty⟩

/-- Multiplicativity of the Grundy covering number for `H₁.prod H₂` reduces to multiplicativity
for `H₁.activeCore.prod H₂.activeCore`. -/
theorem grundyCoveringNumber_prod_eq_mul_of_activeCore
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (h : (H₁.activeCore.prod H₂.activeCore).grundyCoveringNumber =
      H₁.activeCore.grundyCoveringNumber * H₂.activeCore.grundyCoveringNumber) :
    (H₁.prod H₂).grundyCoveringNumber = H₁.grundyCoveringNumber * H₂.grundyCoveringNumber := by
  rw [← grundyCoveringNumber_activeCore (H₁.prod H₂), activeCore_prod, h,
    grundyCoveringNumber_activeCore, grundyCoveringNumber_activeCore]

end ActiveCore

/-! ### 4. Open Hypergraph Grundy Product Conjecture -/

section OpenConjecture

variable {V₁ V₂ : Type*}

/-- **Hypergraph Grundy Product Conjecture** (open problem): for any two hypergraphs `H₁` and `H₂`
with finite vertex sets, the Grundy covering number is multiplicative under the direct product
`H₁.prod H₂`. -/
def GrundyProductConjecture : Prop :=
  ∀ (V₁ V₂ : Type) (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂), V(H₁).Finite → V(H₂).Finite →
    (H₁.prod H₂).grundyCoveringNumber = H₁.grundyCoveringNumber * H₂.grundyCoveringNumber

lemma grundyProductConjecture_def :
    GrundyProductConjecture =
      ∀ (V₁ V₂ : Type) (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂), V(H₁).Finite → V(H₂).Finite →
        (H₁.prod H₂).grundyCoveringNumber = H₁.grundyCoveringNumber * H₂.grundyCoveringNumber := rfl

@[simp, grind =] lemma grundyProductConjecture_iff :
    GrundyProductConjecture ↔
      ∀ (V₁ V₂ : Type) (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂), V(H₁).Finite → V(H₂).Finite →
        (H₁.prod H₂).grundyCoveringNumber = H₁.grundyCoveringNumber * H₂.grundyCoveringNumber :=
  Iff.rfl

/-- **Hypergraph Grundy Product Conjecture (edge-covering nonempty-edge formulation)** (open
problem): multiplicativity of the Grundy covering number restricted to finite-vertex edge-covering
hypergraphs with nonempty hyperedges. -/
def GrundyProductConjectureCovering : Prop :=
  ∀ (V₁ V₂ : Type) (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂), V(H₁).Finite → V(H₂).Finite →
    H₁.HasNonemptyEdges → H₂.HasNonemptyEdges → H₁.IsEdgeCovering → H₂.IsEdgeCovering →
    (H₁.prod H₂).grundyCoveringNumber = H₁.grundyCoveringNumber * H₂.grundyCoveringNumber

lemma grundyProductConjectureCovering_def :
    GrundyProductConjectureCovering =
      ∀ (V₁ V₂ : Type) (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂), V(H₁).Finite → V(H₂).Finite →
        H₁.HasNonemptyEdges → H₂.HasNonemptyEdges → H₁.IsEdgeCovering → H₂.IsEdgeCovering →
        (H₁.prod H₂).grundyCoveringNumber = H₁.grundyCoveringNumber * H₂.grundyCoveringNumber := rfl

@[simp, grind =] lemma grundyProductConjectureCovering_iff :
    GrundyProductConjectureCovering ↔
      ∀ (V₁ V₂ : Type) (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂), V(H₁).Finite → V(H₂).Finite →
        H₁.HasNonemptyEdges → H₂.HasNonemptyEdges → H₁.IsEdgeCovering → H₂.IsEdgeCovering →
        (H₁.prod H₂).grundyCoveringNumber = H₁.grundyCoveringNumber * H₂.grundyCoveringNumber :=
  Iff.rfl

/-- Universe-polymorphic elimination of `Hypergraph.GrundyProductConjecture`: assuming the
conjecture on `Type`, multiplicativity holds for finite-vertex hypergraphs in arbitrary
universes. -/
theorem GrundyProductConjecture.grundyCoveringNumber_prod
    (h : GrundyProductConjecture) {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (h₁ : V(H₁).Finite) (h₂ : V(H₂).Finite) :
    (H₁.prod H₂).grundyCoveringNumber = H₁.grundyCoveringNumber * H₂.grundyCoveringNumber := by
  obtain ⟨n₁, ⟨e₁⟩⟩ := @Finite.exists_equiv_fin V(H₁) h₁.to_subtype
  obtain ⟨n₂, ⟨e₂⟩⟩ := @Finite.exists_equiv_fin V(H₂) h₂.to_subtype
  let φ₁ := H₁.transportToUnivIso e₁
  let φ₂ := H₂.transportToUnivIso e₂
  have hmul := h (Fin n₁) (Fin n₂) (H₁.transportToUniv e₁) (H₂.transportToUniv e₂)
    Set.finite_univ Set.finite_univ
  rw [(prodCongrIso φ₁ φ₂).grundyCoveringNumber_eq, hmul,
    ← φ₁.grundyCoveringNumber_eq, ← φ₂.grundyCoveringNumber_eq]

/-- The unrestricted hypergraph Grundy product conjecture is equivalent to its restriction to
edge-covering hypergraphs with nonempty hyperedges. -/
theorem grundyProductConjecture_iff_covering :
    GrundyProductConjecture ↔ GrundyProductConjectureCovering := by
  refine ⟨fun h V₁ V₂ H₁ H₂ h₁ h₂ _ _ _ _ ↦ h V₁ V₂ H₁ H₂ h₁ h₂, fun h V₁ V₂ H₁ H₂ h₁ h₂ ↦ ?_⟩
  exact grundyCoveringNumber_prod_eq_mul_of_activeCore
    (h V₁ V₂ H₁.activeCore H₂.activeCore (activeCore_finite_vertexSet h₁)
      (activeCore_finite_vertexSet h₂) H₁.hasNonemptyEdges_activeCore
      H₂.hasNonemptyEdges_activeCore H₁.isEdgeCovering_activeCore H₂.isEdgeCovering_activeCore)

/-- Universe-polymorphic elimination of `Hypergraph.GrundyProductConjectureCovering`. -/
theorem GrundyProductConjectureCovering.grundyCoveringNumber_prod
    (h : GrundyProductConjectureCovering) {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (h₁ : V(H₁).Finite) (h₂ : V(H₂).Finite) :
    (H₁.prod H₂).grundyCoveringNumber = H₁.grundyCoveringNumber * H₂.grundyCoveringNumber :=
  (grundyProductConjecture_iff_covering.mpr h).grundyCoveringNumber_prod h₁ h₂

/-- Because the Grundy covering number is always supermultiplicative on finite-vertex hypergraphs,
`Hypergraph.GrundyProductConjecture` is equivalent to the reverse submultiplicativity bound. -/
theorem grundyProductConjecture_iff_le_mul :
    GrundyProductConjecture ↔
      ∀ (V₁ V₂ : Type) (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂), V(H₁).Finite → V(H₂).Finite →
        (H₁.prod H₂).grundyCoveringNumber ≤ H₁.grundyCoveringNumber * H₂.grundyCoveringNumber :=
  ⟨fun h V₁ V₂ H₁ H₂ h₁ h₂ ↦ (h V₁ V₂ H₁ H₂ h₁ h₂).le,
    fun h V₁ V₂ H₁ H₂ h₁ h₂ ↦
      le_antisymm (h V₁ V₂ H₁ H₂ h₁ h₂) (grundyCoveringNumber_mul_le_prod h₁ h₂)⟩

end OpenConjecture

end Hypergraph
