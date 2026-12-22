module

public import PaperLib.Combinatorics.Hypergraph.Wiener
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Edge-Induced Subhypergraphs, Berge Girth, and Just Non-`2`-Colorable Hypergraphs

This module develops edge-induced subhypergraphs `Hypergraph.edgeInduce`, the extended Berge
girth `Hypergraph.egirth : ℕ∞`, hypergraph `2`-colorability `Hypergraph.IsTwoColorable`, and
edge-minimal non-`2`-colorable (just non-`2`-colorable) hypergraphs
`Hypergraph.IsJustNonTwoColorable`, including their connectedness and trivial zero-sum kernel.

## Main declarations

- `Hypergraph.edgeInduce`, `Hypergraph.edgeInduce_vertexSet`, `Hypergraph.edgeInduce_edgeSet`,
  `Hypergraph.edgeInduce_eq_of_subset`, `Hypergraph.isSubhypergraph_edgeInduce`,
  `Hypergraph.sUnion_edgeSet_edgeInduce`, `Hypergraph.IsUniform.edgeInduce`,
  `Hypergraph.finite_vertexSet_edgeInduce`, `Hypergraph.edgeInduce_edgeInduce`,
  `Hypergraph.edgeInduce_edgeSet_self`: edge-induced subhypergraphs and their basic laws.
- `Hypergraph.egirth`, `Hypergraph.egirth_def`, `Hypergraph.le_egirth`, `Hypergraph.lt_egirth`,
  `Hypergraph.two_le_egirth`, `Hypergraph.egirth_eq_top_iff_isAcyclic`,
  `Hypergraph.Walk.IsCycle.ofSubhypergraph`, `Hypergraph.egirth_anti_of_isSubhypergraph`,
  `Hypergraph.Iso.egirth_eq`, `Hypergraph.three_le_egirth_iff_isLinear`,
  `Hypergraph.isLinear_of_four_le_egirth`,
  `Hypergraph.mem_edgeSet_of_pairwise_adj_of_four_le_egirth`:
  extended Berge girth, linearity criterion `3 ≤ H.egirth ↔ H.IsLinear`, and the girth-four
  triple-adjacency characterization for `3`-uniform hypergraphs.
- `Hypergraph.IsTwoColorable`, `Hypergraph.isTwoColorable_iff_fin_two`,
  `Hypergraph.IsTwoColorable.of_isSubhypergraph`, `Hypergraph.Iso.isTwoColorable_iff`,
  `Hypergraph.isTwoColorable_of_empty_edges`: hypergraph `2`-colorability.
- `Hypergraph.IsJustNonTwoColorable`, `Hypergraph.IsJustNonTwoColorable.edgeSet_nonempty`,
  `Hypergraph.IsJustNonTwoColorable.hasNonemptyEdges`,
  `Hypergraph.IsJustNonTwoColorable.isConnected`,
  `Hypergraph.IsJustNonTwoColorable.eq_zero_of_sum_eq_zero`: edge-minimal non-`2`-colorable
  hypergraphs, connectedness, and trivial zero-sum kernel.
- `Hypergraph.exists_egirth_and_isTwoColorable_witnesses`: `[Nontrivial]` separation witnesses on
  `Fin 4` and `Fin 5`.

## References

* Jozsef Solymosi, *Wickets in 3-uniform Hypergraphs*, arXiv:2305.01193 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section EdgeInduce

variable {V : Type*}

/-- The *edge-induced subhypergraph* `H.edgeInduce F` determined by a hyperedge family `F`:
hyperedge set `F ∩ E(H)` and vertex set `⋃₀ (F ∩ E(H))` (discarding all vertices incident to no
hyperedge in `F ∩ E(H)`). -/
def edgeInduce (H : Hypergraph V) (F : Set (Set V)) : Hypergraph V where
  vertexSet := ⋃₀ (F ∩ E(H))
  edgeSet := F ∩ E(H)
  subset_vertexSet_of_mem_edgeSet' _ he := Set.subset_sUnion_of_mem he

/-- The vertex set of `H.edgeInduce F` equals `⋃₀ (F ∩ E(H))`. -/
@[simp, grind =]
theorem edgeInduce_vertexSet (H : Hypergraph V) (F : Set (Set V)) :
    V(H.edgeInduce F) = ⋃₀ (F ∩ E(H)) := rfl

/-- The hyperedge set of `H.edgeInduce F` equals `F ∩ E(H)`. -/
@[simp, grind =]
theorem edgeInduce_edgeSet (H : Hypergraph V) (F : Set (Set V)) :
    E(H.edgeInduce F) = F ∩ E(H) := rfl

/-- When `F ⊆ E(H)`, the hyperedge set of `H.edgeInduce F` is `F` and its vertex set is `⋃₀ F`. -/
theorem edgeInduce_eq_of_subset {H : Hypergraph V} {F : Set (Set V)} (hF : F ⊆ E(H)) :
    V(H.edgeInduce F) = ⋃₀ F ∧ E(H.edgeInduce F) = F := by
  have h : F ∩ E(H) = F := Set.inter_eq_self_of_subset_left hF
  exact ⟨by rw [edgeInduce_vertexSet, h], by rw [edgeInduce_edgeSet, h]⟩

/-- Every edge-induced subhypergraph `H.edgeInduce F` is a subhypergraph of `H`. -/
theorem isSubhypergraph_edgeInduce (H : Hypergraph V) (F : Set (Set V)) :
    (H.edgeInduce F).IsSubhypergraph H := by
  refine ⟨?_, Set.inter_subset_right⟩
  rintro v ⟨e, he, hv⟩
  exact H.mem_vertexSet_of_mem_edgeSet he.2 hv

/-- An edge-induced subhypergraph has no isolated vertices:
`⋃₀ E(H.edgeInduce F) = V(H.edgeInduce F)`. -/
@[simp]
theorem sUnion_edgeSet_edgeInduce (H : Hypergraph V) (F : Set (Set V)) :
    ⋃₀ E(H.edgeInduce F) = V(H.edgeInduce F) := rfl

/-- If `H` is `r`-uniform, then every edge-induced subhypergraph `H.edgeInduce F` is `r`-uniform. -/
theorem IsUniform.edgeInduce {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (F : Set (Set V)) :
    (H.edgeInduce F).IsUniform r :=
  fun e he ↦ hu e he.2

/-- If `V(H)` is finite, then `V(H.edgeInduce F)` is finite. -/
theorem finite_vertexSet_edgeInduce {H : Hypergraph V} (hV : V(H).Finite) (F : Set (Set V)) :
    V(H.edgeInduce F).Finite :=
  hV.subset (H.isSubhypergraph_edgeInduce F).1

/-- Taking an edge-induced subhypergraph of `H.edgeInduce F` by `F'` equals
`H.edgeInduce (F' ∩ F)`. -/
theorem edgeInduce_edgeInduce (H : Hypergraph V) (F F' : Set (Set V)) :
    (H.edgeInduce F).edgeInduce F' = H.edgeInduce (F' ∩ F) := by
  ext <;> simp [Set.inter_assoc]

/-- If `H` has no isolated vertices (`⋃₀ E(H) = V(H)`), then `H.edgeInduce E(H) = H`. -/
theorem edgeInduce_edgeSet_self {H : Hypergraph V} (hiso : ⋃₀ E(H) = V(H)) :
    H.edgeInduce E(H) = H := by
  ext <;> simp [hiso]

end EdgeInduce

section BergeGirth

variable {V W : Type*}

/-- The *extended Berge girth* `H.egirth : ℕ∞` of a hypergraph `H`: the infimum of lengths of all
Berge cycles in `H`, equal to `⊤` if and only if `H` is Berge acyclic. -/
noncomputable def egirth (H : Hypergraph V) : ℕ∞ :=
  ⨅ (u : V) (w : H.Walk u u) (_ : w.IsCycle), (w.length : ℕ∞)

/-- Definitional unfolding of `Hypergraph.egirth`. -/
lemma egirth_def (H : Hypergraph V) :
    H.egirth = ⨅ (u : V) (w : H.Walk u u) (_ : w.IsCycle), (w.length : ℕ∞) := rfl

/-- Lower-bound characterization of `Hypergraph.egirth`: `k ≤ H.egirth` iff every Berge cycle in
`H` has length at least `k`. -/
theorem le_egirth {H : Hypergraph V} {k : ℕ} :
    (k : ℕ∞) ≤ H.egirth ↔ ∀ (u : V) (w : H.Walk u u), w.IsCycle → k ≤ w.length := by
  simp [egirth_def]

/-- Strict lower-bound characterization of `Hypergraph.egirth`: `k < H.egirth` iff every Berge cycle
in `H` has length strictly greater than `k`. -/
theorem lt_egirth {H : Hypergraph V} {k : ℕ} :
    (k : ℕ∞) < H.egirth ↔ ∀ (u : V) (w : H.Walk u u), w.IsCycle → k < w.length := by
  have hiff : (k : ℕ∞) < H.egirth ↔ ((k + 1 : ℕ) : ℕ∞) ≤ H.egirth := by
    cases h : H.egirth with
    | top => simp
    | coe n => norm_cast
  rw [hiff, le_egirth]
  exact forall₃_congr fun _ _ _ ↦ Nat.succ_le_iff

/-- Every hypergraph has extended Berge girth at least `2`. -/
theorem two_le_egirth (H : Hypergraph V) : (2 : ℕ∞) ≤ H.egirth := by
  change ((2 : ℕ) : ℕ∞) ≤ H.egirth
  exact le_egirth.mpr fun _ _ hw ↦ hw.1

/-- A hypergraph has infinite extended Berge girth (`H.egirth = ⊤`) if and only if it is Berge
acyclic. -/
theorem egirth_eq_top_iff_isAcyclic {H : Hypergraph V} : H.egirth = ⊤ ↔ H.IsAcyclic := by
  rw [egirth_def, isAcyclic_def]
  simp only [iInf_eq_top, ENat.natCast_ne_top, imp_false]

/-- Any Berge cycle in a subhypergraph transports to a Berge cycle of the same length. -/
theorem Walk.IsCycle.ofSubhypergraph {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂)
    {u : V} {w : H₁.Walk u u} (hw : w.IsCycle) : (w.ofSubhypergraph hsub).IsCycle := by
  rw [Walk.isCycle_iff, Walk.length_ofSubhypergraph, Walk.vertices_ofSubhypergraph,
    Walk.edges_ofSubhypergraph]
  exact hw

/-- Extended Berge girth is antitone under subhypergraph inclusion: if `H₁.IsSubhypergraph H₂`,
then `H₂.egirth ≤ H₁.egirth`. -/
theorem egirth_anti_of_isSubhypergraph {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂) :
    H₂.egirth ≤ H₁.egirth := by
  rw [egirth_def, egirth_def]
  refine le_iInf fun u ↦ le_iInf fun w ↦ le_iInf fun hw ↦ ?_
  calc (⨅ (u : V) (w : H₂.Walk u u) (_ : w.IsCycle), (w.length : ℕ∞))
      ≤ ((w.ofSubhypergraph hsub).length : ℕ∞) :=
        iInf_le_of_le u (iInf_le_of_le (w.ofSubhypergraph hsub)
          (iInf_le_of_le (hw.ofSubhypergraph hsub) le_rfl))
    _ = (w.length : ℕ∞) := by simp

private def isoWalkMap {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    ∀ {u v : V} (w : G.Walk u v),
      H.Walk (φ.toEquiv ⟨u, w.start_mem⟩).val (φ.toEquiv ⟨v, w.end_mem⟩).val
  | _, _, .nil hu => .nil (φ.toEquiv ⟨_, hu⟩).property
  | u, _, .cons e he ha hb hne p =>
    .cons (mapSet φ.toEquiv e) (φ.map_edgeSet ▸ Set.mem_image_of_mem _ he)
      ((val_mem_mapSet_iff φ.toEquiv ⟨u, G.mem_vertexSet_of_mem_edgeSet he ha⟩).mpr ha)
      ((val_mem_mapSet_iff φ.toEquiv ⟨_, p.start_mem⟩).mpr hb)
      (fun h ↦ hne (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h))))
      (isoWalkMap φ p)

private lemma length_isoWalkMap {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {u v : V} (w : G.Walk u v) : (isoWalkMap φ w).length = w.length := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ _ _ ih => simp [isoWalkMap, ih]

private lemma val_mem_vertices_isoWalkMap {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {u v : V} (w : G.Walk u v) (x : V(G)) :
    (φ.toEquiv x).val ∈ (isoWalkMap φ w).vertices ↔ x.val ∈ w.vertices := by
  have heq : ∀ y : V(G), (φ.toEquiv x).val = (φ.toEquiv y).val ↔ x.val = y.val := fun y ↦
    ⟨fun h ↦ congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h)),
      fun h ↦ congrArg (fun z : V(G) ↦ (φ.toEquiv z).val) (Subtype.ext h)⟩
  induction w with
  | nil hu => simpa [isoWalkMap] using heq ⟨_, hu⟩
  | cons _ he ha _ _ _ ih =>
    simpa [isoWalkMap] using or_congr (heq ⟨_, G.mem_vertexSet_of_mem_edgeSet he ha⟩) ih

private lemma mapSet_mem_edges_isoWalkMap {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {u v : V} (w : G.Walk u v) {f : Set V} (hf : f ⊆ V(G)) :
    mapSet φ.toEquiv f ∈ (isoWalkMap φ w).edges ↔ f ∈ w.edges := by
  induction w with
  | nil _ => simp [isoWalkMap]
  | cons f' hf' _ _ _ _ ih =>
    simp only [isoWalkMap, Walk.edges_cons, List.mem_cons, ih]
    refine or_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩ Iff.rfl
    rw [← mapSet_symm_mapSet φ.toEquiv hf, h,
      mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet hf')]

private lemma isPath_isoWalkMap {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {u v : V} {w : G.Walk u v} (hw : w.IsPath) : (isoWalkMap φ w).IsPath := by
  induction w with
  | nil _ => simp [isoWalkMap]
  | cons e he ha _ _ p ih =>
    obtain ⟨hvt, hed⟩ := hw
    rw [Walk.vertices_cons, List.nodup_cons] at hvt
    rw [Walk.edges_cons, List.nodup_cons] at hed
    have hp := ih ⟨hvt.2, hed.2⟩
    refine ⟨?_, ?_⟩
    · rw [isoWalkMap, Walk.vertices_cons, List.nodup_cons]
      exact ⟨fun h ↦ hvt.1 ((val_mem_vertices_isoWalkMap φ p
        ⟨_, G.mem_vertexSet_of_mem_edgeSet he ha⟩).mp h), hp.1⟩
    · rw [isoWalkMap, Walk.edges_cons, List.nodup_cons]
      exact ⟨fun h ↦ hed.1 ((mapSet_mem_edges_isoWalkMap φ p
        (G.subset_vertexSet_of_mem_edgeSet he)).mp h), hp.2⟩

private lemma Walk.isCycle_isoWalkMap {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {u : V} {w : G.Walk u u} (hw : w.IsCycle) : (isoWalkMap φ w).IsCycle := by
  cases w with
  | nil _ => simp at hw
  | @cons a b _ e he ha hb hne p =>
    obtain ⟨hlen, hvt, hed⟩ := hw
    have hp_path : p.IsPath := ⟨by simpa using hvt, (List.nodup_cons.mp hed).2⟩
    have hmap_path : (isoWalkMap φ p).IsPath := isPath_isoWalkMap φ hp_path
    refine ⟨by simpa [isoWalkMap, length_isoWalkMap] using hlen,
      by simpa [isoWalkMap] using hmap_path.1, ?_⟩
    rw [isoWalkMap, Walk.edges_cons, List.nodup_cons]
    exact ⟨fun hmem ↦ (List.nodup_cons.mp hed).1
      ((mapSet_mem_edges_isoWalkMap φ p (G.subset_vertexSet_of_mem_edgeSet he)).mp hmem),
      hmap_path.2⟩

private lemma Iso.egirth_le {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    H.egirth ≤ G.egirth := by
  rw [egirth_def, egirth_def]
  refine le_iInf fun u ↦ le_iInf fun w ↦ le_iInf fun hw ↦ ?_
  calc (⨅ (x : W) (q : H.Walk x x) (_ : q.IsCycle), (q.length : ℕ∞))
      ≤ ((isoWalkMap φ w).length : ℕ∞) :=
        iInf_le_of_le (φ.toEquiv ⟨u, w.start_mem⟩).val
          (iInf_le_of_le (isoWalkMap φ w) (iInf_le_of_le (Walk.isCycle_isoWalkMap φ hw) le_rfl))
    _ = (w.length : ℕ∞) := by rw [length_isoWalkMap]

/-- Hypergraph isomorphisms preserve extended Berge girth. -/
theorem Iso.egirth_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.egirth = H.egirth :=
  le_antisymm φ.symm.egirth_le φ.egirth_le

/-- **Linearity criterion via Berge girth.** A hypergraph `H` satisfies `3 ≤ H.egirth` if and only
if `H` is linear (any two distinct hyperedges intersect in at most one vertex). -/
theorem three_le_egirth_iff_isLinear {H : Hypergraph V} :
    (3 : ℕ∞) ≤ H.egirth ↔ H.IsLinear := by
  change ((3 : ℕ) : ℕ∞) ≤ H.egirth ↔ H.IsLinear
  rw [le_egirth, isLinear_def]
  constructor
  · intro hg e₁ he₁ e₂ he₂ hne u hu v hv
    by_contra huv
    let w : H.Walk u u :=
      .cons e₁ he₁ hu.1 hv.1 huv
        (.cons e₂ he₂ hv.2 hu.2 (Ne.symm huv) (.nil (H.mem_vertexSet_of_mem_edgeSet he₁ hu.1)))
    have hcyc : w.IsCycle := ⟨le_rfl, by simp [w, Ne.symm huv], by simp [w, hne]⟩
    have h3 := hg u w hcyc
    simp [w] at h3
  · intro hlin u w hw
    have h2 := hw.1
    by_contra hlt
    have hlen : w.length = 2 := by omega
    rcases w with _ | ⟨e₁, he₁, hu₁, hv₁, huv₁, _ | ⟨e₂, he₂, hv₂, hu₂, huv₂, _ | _⟩⟩ <;>
      simp at hlen
    have hne : e₁ ≠ e₂ := by
      have hed := hw.2.2
      simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_singleton] at hed
      exact hed.1
    exact huv₁ (hlin he₁ he₂ hne ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩)

/-- Every hypergraph with `4 ≤ H.egirth` is linear. -/
theorem isLinear_of_four_le_egirth {H : Hypergraph V} (hg : (4 : ℕ∞) ≤ H.egirth) :
    H.IsLinear :=
  three_le_egirth_iff_isLinear.mp (le_trans (by decide) hg)

/-- **Girth-four triple-adjacency characterization.** In a `3`-uniform hypergraph `H` with
`4 ≤ H.egirth`, three pairwise distinct vertices `u, v, w` form a hyperedge `{u, v, w} ∈ E(H)` if
and only if they are pairwise adjacent in `H`. -/
theorem mem_edgeSet_of_pairwise_adj_of_four_le_egirth {H : Hypergraph V} (hu3 : H.IsUniform 3)
    (hg : (4 : ℕ∞) ≤ H.egirth) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ({u, v, w} : Set V) ∈ E(H) ↔ H.Adj u v ∧ H.Adj v w ∧ H.Adj u w := by
  constructor
  · intro he
    exact ⟨⟨huv, _, he, by simp, by simp⟩, ⟨hvw, _, he, by simp, by simp⟩,
      ⟨huw, _, he, by simp, by simp⟩⟩
  · rintro ⟨⟨_, e₁, he₁, hu₁, hv₁⟩, ⟨_, e₂, he₂, hv₂, hw₂⟩, ⟨_, e₃, he₃, hu₃, hw₃⟩⟩
    have hcard_uvw : ({u, v, w} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [huv, huw]), Set.ncard_pair hvw]
    have heq_of_subset : ∀ {e : Set V}, e ∈ E(H) → ({u, v, w} : Set V) ⊆ e →
        ({u, v, w} : Set V) ∈ E(H) := by
      intro e he hsub
      have hEq : ({u, v, w} : Set V) = e :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hu3.ncard_eq he, hcard_uvw])
          (hu3.finite_of_mem he)
      rwa [hEq]
    by_cases h12 : e₁ = e₂
    · exact heq_of_subset he₁ (by
        rintro x (rfl | rfl | rfl)
        · exact hu₁
        · exact hv₁
        · exact h12 ▸ hw₂)
    · by_cases h23 : e₂ = e₃
      · exact heq_of_subset he₂ (by
          rintro x (rfl | rfl | rfl)
          · exact h23 ▸ hu₃
          · exact hv₂
          · exact hw₂)
      · by_cases h13 : e₁ = e₃
        · exact heq_of_subset he₁ (by
            rintro x (rfl | rfl | rfl)
            · exact hu₁
            · exact hv₁
            · exact h13 ▸ hw₃)
        · exfalso
          let c : H.Walk u u :=
            .cons e₁ he₁ hu₁ hv₁ huv
              (.cons e₂ he₂ hv₂ hw₂ hvw
                (.cons e₃ he₃ hw₃ hu₃ huw.symm (.nil (H.mem_vertexSet_of_mem_edgeSet he₁ hu₁))))
          have hc : c.IsCycle := by
            refine ⟨by simp [c], ?_, ?_⟩
            · simp [c, hvw, huv.symm, huw.symm]
            · simp [c, h12, h13, h23]
          have h4 := le_egirth.mp (show ((4 : ℕ) : ℕ∞) ≤ H.egirth from hg) u c hc
          simp [c] at h4

end BergeGirth

section TwoColorability

variable {V W : Type*}

/-- A hypergraph `H` is *`2`-colorable* if it admits a proper `Bool`-valued vertex coloring. -/
def IsTwoColorable (H : Hypergraph V) : Prop :=
  ∃ c : V → Bool, H.IsProperColoring c

/-- Definitional unfolding of `Hypergraph.IsTwoColorable`. -/
lemma isTwoColorable_def (H : Hypergraph V) :
    H.IsTwoColorable ↔ ∃ c : V → Bool, H.IsProperColoring c := Iff.rfl

/-- Characterization of `Hypergraph.IsTwoColorable` via proper `Bool`-colorings. -/
@[grind =]
theorem isTwoColorable_iff {H : Hypergraph V} :
    H.IsTwoColorable ↔ ∃ c : V → Bool, H.IsProperColoring c := Iff.rfl

/-- A hypergraph `H` is `2`-colorable if and only if it admits a proper `Fin 2`-valued coloring. -/
theorem isTwoColorable_iff_fin_two {H : Hypergraph V} :
    H.IsTwoColorable ↔ ∃ c : V → Fin 2, H.IsProperColoring c := by
  let e : Bool ≃ Fin 2 :=
    ⟨fun b ↦ if b then 1 else 0, fun i ↦ i = 1,
      fun b ↦ by cases b <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ e (c v), fun f hf ↦ ?_⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hc f hf
    exact ⟨u, hu, v, hv, fun h ↦ huv (e.injective h)⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ e.symm (c v), fun f hf ↦ ?_⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hc f hf
    exact ⟨u, hu, v, hv, fun h ↦ huv (e.symm.injective h)⟩

/-- Any subhypergraph of a `2`-colorable hypergraph is `2`-colorable. -/
theorem IsTwoColorable.of_isSubhypergraph {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂)
    (h₂ : H₂.IsTwoColorable) : H₁.IsTwoColorable := by
  obtain ⟨c, hc⟩ := h₂
  exact ⟨c, fun e he ↦ hc e (hsub.2 he)⟩

/-- Every hypergraph with empty hyperedge set is `2`-colorable. -/
theorem isTwoColorable_of_empty_edges {H : Hypergraph V} (hE : E(H) = ∅) : H.IsTwoColorable :=
  ⟨fun _ ↦ false, fun _ he ↦ (hE ▸ he).elim⟩

private lemma Iso.isTwoColorable_mp {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : G.IsTwoColorable) : H.IsTwoColorable := by
  classical
  obtain ⟨c, hc⟩ := hG
  refine ⟨fun y ↦ if hy : y ∈ V(H) then c (φ.toEquiv.symm ⟨y, hy⟩).val else false, fun f hf ↦ ?_⟩
  rw [← φ.map_edgeSet] at hf
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨u, hu, v, hv, huv⟩ := hc e he
  have huV : u ∈ V(G) := G.mem_vertexSet_of_mem_edgeSet he hu
  have hvV : v ∈ V(G) := G.mem_vertexSet_of_mem_edgeSet he hv
  let u' := φ.toEquiv ⟨u, huV⟩
  let v' := φ.toEquiv ⟨v, hvV⟩
  refine ⟨u'.val, (val_mem_mapSet_iff φ.toEquiv ⟨u, huV⟩).mpr hu,
    v'.val, (val_mem_mapSet_iff φ.toEquiv ⟨v, hvV⟩).mpr hv, ?_⟩
  dsimp only
  rw [dite_eq_left u'.property, dite_eq_left v'.property]
  change c (φ.toEquiv.symm u').val ≠ c (φ.toEquiv.symm v').val
  simpa [u', v'] using huv

/-- Hypergraph isomorphisms preserve `2`-colorability. -/
theorem Iso.isTwoColorable_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.IsTwoColorable ↔ H.IsTwoColorable :=
  ⟨φ.isTwoColorable_mp, φ.symm.isTwoColorable_mp⟩

/-- A hypergraph `H` is *just non-`2`-colorable* if it is not `2`-colorable, yet every proper
nonempty edge-induced subhypergraph `H.edgeInduce F` (`F.Nonempty`, `F ⊂ E(H)`) is `2`-colorable.
-/
def IsJustNonTwoColorable (H : Hypergraph V) : Prop :=
  ¬ H.IsTwoColorable ∧ ∀ F : Set (Set V), F.Nonempty → F ⊂ E(H) → (H.edgeInduce F).IsTwoColorable

/-- Definitional unfolding of `Hypergraph.IsJustNonTwoColorable`. -/
lemma isJustNonTwoColorable_def (H : Hypergraph V) :
    H.IsJustNonTwoColorable ↔
      ¬ H.IsTwoColorable ∧
        ∀ F : Set (Set V), F.Nonempty → F ⊂ E(H) → (H.edgeInduce F).IsTwoColorable := Iff.rfl

/-- Characterization of `Hypergraph.IsJustNonTwoColorable`. -/
@[grind =]
theorem isJustNonTwoColorable_iff {H : Hypergraph V} :
    H.IsJustNonTwoColorable ↔
      ¬ H.IsTwoColorable ∧
        ∀ F : Set (Set V), F.Nonempty → F ⊂ E(H) → (H.edgeInduce F).IsTwoColorable := Iff.rfl

/-- Every just non-`2`-colorable hypergraph has at least one hyperedge. -/
theorem IsJustNonTwoColorable.edgeSet_nonempty {H : Hypergraph V}
    (h : H.IsJustNonTwoColorable) : E(H).Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun hE ↦ h.1 (isTwoColorable_of_empty_edges hE)

/-- A just non-`2`-colorable hypergraph with nonempty vertex set and no isolated vertices has
nonempty hyperedges (`∅ ∉ E(H)`). -/
theorem IsJustNonTwoColorable.hasNonemptyEdges {H : Hypergraph V}
    (h : H.IsJustNonTwoColorable) (hVne : V(H).Nonempty) (hiso : ⋃₀ E(H) = V(H)) :
    H.HasNonemptyEdges := by
  rw [hasNonemptyEdges_iff_empty_notMem]
  intro hemp
  obtain ⟨v, hv⟩ := hVne
  rw [← hiso] at hv
  obtain ⟨e, he, hve⟩ := hv
  have hne : e ≠ ∅ := fun h0 ↦ by rw [h0] at hve; exact hve
  have hss : ({∅} : Set (Set V)) ⊂ E(H) :=
    ⟨Set.singleton_subset_iff.mpr hemp, fun hsub ↦ hne (Set.mem_singleton_iff.mp (hsub he))⟩
  obtain ⟨c, hc⟩ := h.2 {∅} (Set.singleton_nonempty ∅) hss
  obtain ⟨u, hu, _⟩ := hc ∅ ⟨Set.mem_singleton ∅, hemp⟩
  exact hu

/-- **Connectedness of just non-`2`-colorable hypergraphs.** Any just non-`2`-colorable hypergraph
with nonempty vertex set and no isolated vertices (`⋃₀ E(H) = V(H)`) is connected. -/
theorem IsJustNonTwoColorable.isConnected {H : Hypergraph V} (h : H.IsJustNonTwoColorable)
    (hVne : V(H).Nonempty) (hiso : ⋃₀ E(H) = V(H)) : H.IsConnected := by
  classical
  have hneE : H.HasNonemptyEdges := h.hasNonemptyEdges hVne hiso
  by_contra hnotconn
  have hcomp_ss : ∀ C ∈ H.components,
      ({e ∈ E(H) | e ⊆ C} : Set (Set V)).Nonempty ∧ ({e ∈ E(H) | e ⊆ C} : Set (Set V)) ⊂ E(H) := by
    intro C hC
    obtain ⟨u, huV, rfl⟩ := mem_components_iff.mp hC
    have huU : u ∈ ⋃₀ E(H) := hiso ▸ huV
    obtain ⟨e₀, he₀, hu₀⟩ := huU
    have hFne : ({e ∈ E(H) | e ⊆ H.componentOf u} : Set (Set V)).Nonempty :=
      ⟨e₀, he₀, H.subset_componentOf_of_mem_edgeSet he₀ hu₀⟩
    have hex_out : ∃ w ∈ V(H), w ∉ H.componentOf u := by
      by_contra hall
      push Not at hall
      apply hnotconn
      rw [isConnected_def]
      refine ⟨hVne, fun x hx y hy ↦ ?_⟩
      exact (mem_componentOf_iff.mp (hall x hx)).symm.trans (mem_componentOf_iff.mp (hall y hy))
    obtain ⟨w, hwV, hwC⟩ := hex_out
    obtain ⟨e₁, he₁, hw₁⟩ := (hiso ▸ hwV : w ∈ ⋃₀ E(H))
    refine ⟨hFne, fun _ he ↦ he.1, fun hsub ↦ hwC ((hsub he₁).2 hw₁)⟩
  let colOf : Set V → (V → Bool) := fun C ↦
    if hC : C ∈ H.components then
      let ⟨hne, hss⟩ := hcomp_ss C hC
      (h.2 _ hne hss).choose
    else fun _ ↦ false
  have hcolOf_spec : ∀ {C : Set V} (hC : C ∈ H.components),
      (H.edgeInduce {e ∈ E(H) | e ⊆ C}).IsProperColoring (colOf C) := by
    intro C hC
    simp only [colOf, hC, ↓reduceDIte]
    exact (h.2 _ (hcomp_ss C hC).1 (hcomp_ss C hC).2).choose_spec
  let c : V → Bool := fun v ↦ colOf (H.componentOf v) v
  apply h.1
  refine ⟨c, fun e he ↦ ?_⟩
  obtain ⟨x, hx⟩ := hneE e he
  have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hx
  have heC : e ⊆ H.componentOf x := H.subset_componentOf_of_mem_edgeSet he hx
  have hCmem : H.componentOf x ∈ H.components := H.componentOf_mem_components hxV
  obtain ⟨u, hu, v, hv, huv⟩ := hcolOf_spec hCmem e ⟨⟨he, heC⟩, he⟩
  have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hu
  have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hv
  have hcu : H.componentOf u = H.componentOf x :=
    (H.componentOf_eq_componentOf_iff huV).mpr (mem_componentOf_iff.mp (heC hu)).symm
  have hcv : H.componentOf v = H.componentOf x :=
    (H.componentOf_eq_componentOf_iff hvV).mpr (mem_componentOf_iff.mp (heC hv)).symm
  refine ⟨u, hu, v, hv, ?_⟩
  dsimp only [c]
  rw [hcu, hcv]
  exact huv

/-- **Zero-sum kernel theorem for just non-`2`-colorable hypergraphs.** In a finite just
non-`2`-colorable hypergraph without isolated vertices (`⋃₀ E(H) = V(H)`), any real weight
function `q : V → ℝ` whose sum over every hyperedge `e ∈ E(H)` vanishes must vanish identically
on `V(H)`. -/
theorem IsJustNonTwoColorable.eq_zero_of_sum_eq_zero {H : Hypergraph V}
    (h : H.IsJustNonTwoColorable) (hV : V(H).Finite) (hiso : ⋃₀ E(H) = V(H))
    {q : V → ℝ}
    (hsum : ∀ e (he : e ∈ E(H)), ∑ v ∈ (H.finite_of_mem_edgeSet hV he).toFinset, q v = 0) :
    ∀ v ∈ V(H), q v = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨v₀, hv₀V, hv₀ne⟩ := hnot
  let Z : Set V := {v ∈ V(H) | q v = 0}
  let FZ : Set (Set V) := {e ∈ E(H) | e ⊆ Z}
  have hFZ_ss : FZ ⊂ E(H) := by
    obtain ⟨e₀, he₀, hv₀e⟩ := (hiso ▸ hv₀V : v₀ ∈ ⋃₀ E(H))
    exact ⟨fun _ he ↦ he.1, fun hsub ↦ hv₀ne ((hsub he₀).2 hv₀e).2⟩
  have hψ : ∃ ψ : V → Bool, ∀ e ∈ FZ, ∃ u ∈ e, ∃ v ∈ e, ψ u ≠ ψ v := by
    by_cases hne : FZ.Nonempty
    · obtain ⟨ψ, hψ⟩ := h.2 FZ hne hFZ_ss
      exact ⟨ψ, fun e he ↦ hψ e ⟨he, he.1⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨fun _ ↦ false, fun _ he ↦ (hne ▸ he).elim⟩
  obtain ⟨ψ, hψ⟩ := hψ
  let c : V → Bool := fun v ↦ if 0 < q v then true else if q v < 0 then false else ψ v
  apply h.1
  refine ⟨c, fun e he ↦ ?_⟩
  by_cases heZ : e ⊆ Z
  · obtain ⟨u, hu, v, hv, huv⟩ := hψ e ⟨he, heZ⟩
    have hqu : q u = 0 := (heZ hu).2
    have hqv : q v = 0 := (heZ hv).2
    refine ⟨u, hu, v, hv, ?_⟩
    simp [c, hqu, hqv, huv]
  · rw [Set.not_subset] at heZ
    obtain ⟨w, hwe, hwZ⟩ := heZ
    have hqw : q w ≠ 0 := fun h0 ↦ hwZ ⟨H.mem_vertexSet_of_mem_edgeSet he hwe, h0⟩
    set ef := (H.finite_of_mem_edgeSet hV he).toFinset
    have hwef : w ∈ ef := (H.finite_of_mem_edgeSet hV he).mem_toFinset.mpr hwe
    have hsum0 : ∑ v ∈ ef, q v = 0 := hsum e he
    have hex_pos : ∃ u ∈ ef, 0 < q u := by
      by_contra hle
      push Not at hle
      have hneg : q w < 0 := lt_of_le_of_ne (hle w hwef) hqw
      have hlt : ∑ v ∈ ef, q v < 0 := by
        calc ∑ v ∈ ef, q v
            < ∑ v ∈ ef, (0 : ℝ) := Finset.sum_lt_sum hle ⟨w, hwef, hneg⟩
          _ = 0 := by simp
      linarith
    have hex_neg : ∃ v ∈ ef, q v < 0 := by
      by_contra hge
      push Not at hge
      have hpos : 0 < q w := lt_of_le_of_ne (hge w hwef) hqw.symm
      have hgt : 0 < ∑ v ∈ ef, q v := by
        calc (0 : ℝ) = ∑ v ∈ ef, (0 : ℝ) := by simp
          _ < ∑ v ∈ ef, q v := Finset.sum_lt_sum hge ⟨w, hwef, hpos⟩
      linarith
    obtain ⟨u, huef, hu_pos⟩ := hex_pos
    obtain ⟨v, hvef, hv_neg⟩ := hex_neg
    refine ⟨u, (H.finite_of_mem_edgeSet hV he).mem_toFinset.mp huef,
      v, (H.finite_of_mem_edgeSet hV he).mem_toFinset.mp hvef, ?_⟩
    have hv_not_pos : ¬ 0 < q v := not_lt.mpr hv_neg.le
    simp [c, hu_pos, hv_not_pos, hv_neg]

end TwoColorability

section NonVacuityWitnesses

/-- `[Nontrivial]` separation witnesses for `egirth` and `IsTwoColorable`:
- the complete `3`-uniform hypergraph on `Fin 4` is `2`-colorable with `egirth = 2`;
- the complete `3`-uniform hypergraph on `Fin 5` is not `2`-colorable. -/
theorem exists_egirth_and_isTwoColorable_witnesses :
    (∃ H : Hypergraph (Fin 4), H.IsUniform 3 ∧ H.IsTwoColorable ∧ H.egirth = 2) ∧
    (∃ H : Hypergraph (Fin 5), H.IsUniform 3 ∧ ¬ H.IsTwoColorable) := by
  constructor
  · let H4 : Hypergraph (Fin 4) :=
      { vertexSet := Set.univ
        edgeSet := {e | e.ncard = 3}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H4, fun e he ↦ ⟨Set.toFinite e, he⟩, ?_, ?_⟩
    · refine ⟨fun i ↦ i.val < 2, fun e he ↦ ?_⟩
      by_contra hmono
      push Not at hmono
      have hcard3 : (Set.toFinite e).toFinset.card = 3 := by
        rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e)]; exact he
      have hsub : (Set.toFinite e).toFinset ⊆ ({0, 1} : Finset (Fin 4)) ∨
          (Set.toFinite e).toFinset ⊆ ({2, 3} : Finset (Fin 4)) := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Set.toFinite e).toFinset.card)
        have hxe : x ∈ e := (Set.toFinite e).mem_toFinset.mp hx
        by_cases hx2 : x.val < 2
        · left; intro y hy
          have hye := (Set.toFinite e).mem_toFinset.mp hy
          have hy2 : y.val < 2 := by simpa [hx2] using hmono x hxe y hye
          fin_cases y <;> simp_all
        · right; intro y hy
          have hye := (Set.toFinite e).mem_toFinset.mp hy
          have hy2 : ¬ y.val < 2 := by simpa [hx2] using hmono x hxe y hye
          fin_cases y <;> simp_all
      rcases hsub with h | h <;> have hle := Finset.card_le_card h <;> simp [hcard3] at hle
    · refine le_antisymm ?_ (two_le_egirth H4)
      have he1 : ({0, 1, 2} : Set (Fin 4)) ∈ E(H4) := by
        change ({0, 1, 2} : Set (Fin 4)).ncard = 3
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
      have he2 : ({0, 1, 3} : Set (Fin 4)) ∈ E(H4) := by
        change ({0, 1, 3} : Set (Fin 4)).ncard = 3
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
      have hne : ({0, 1, 2} : Set (Fin 4)) ≠ {0, 1, 3} := fun h ↦ by
        have h2 : (2 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)) := h ▸ by simp
        simp at h2
      let w : H4.Walk 0 0 :=
        .cons (v := (1 : Fin 4)) {0, 1, 2} he1 (by simp) (by simp) (by decide)
          (.cons (v := (0 : Fin 4)) {0, 1, 3} he2 (by simp) (by simp) (by decide)
            (.nil (Set.mem_univ 0)))
      have hw : w.IsCycle := ⟨le_rfl, by simp [w], by simp [w, hne]⟩
      rw [egirth_def]
      exact iInf_le_of_le 0 (iInf_le_of_le w (iInf_le_of_le hw (by simp [w])))
  · let H5 : Hypergraph (Fin 5) :=
      { vertexSet := Set.univ
        edgeSet := {e | e.ncard = 3}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H5, fun e he ↦ ⟨Set.toFinite e, he⟩, ?_⟩
    rintro ⟨c, hc⟩
    set S₁ := Finset.univ.filter (fun x : Fin 5 ↦ c x = true)
    set S₀ := Finset.univ.filter (fun x : Fin 5 ↦ c x = false)
    have hsum : S₁.card + S₀.card = 5 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun x ↦ c x = true)
      have hS0 : Finset.univ.filter (fun x : Fin 5 ↦ ¬ c x = true) = S₀ := by
        ext x; simp [S₀]
      rw [hS0] at hpart
      simpa using hpart
    have hex : ∃ S : Finset (Fin 5), S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, c u = c v := by
      by_cases h1 : 3 ≤ S₁.card
      · obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq h1
        exact ⟨T, hT3, fun u hu v hv ↦ by
          rw [(Finset.mem_filter.mp (hTS hu)).2, (Finset.mem_filter.mp (hTS hv)).2]⟩
      · obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S₀.card)
        exact ⟨T, hT3, fun u hu v hv ↦ by
          rw [(Finset.mem_filter.mp (hTS hu)).2, (Finset.mem_filter.mp (hTS hv)).2]⟩
    obtain ⟨T, hT3, hTmono⟩ := hex
    have hTe : (T : Set (Fin 5)) ∈ E(H5) := by
      change (T : Set (Fin 5)).ncard = 3
      rw [Set.ncard_coe_finset, hT3]
    obtain ⟨u, hu, v, hv, huv⟩ := hc (T : Set (Fin 5)) hTe
    exact huv (hTmono u hu v hv)

end NonVacuityWitnesses

end Hypergraph
