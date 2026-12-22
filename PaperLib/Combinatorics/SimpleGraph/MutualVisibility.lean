module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.ImproperColoring

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Mutual Visibility, Mutual-Visibility Colorings, and Diameter-Two Bounds

This module develops mutual-visibility sets, mutual-visibility colorings, the mutual-visibility
chromatic number $\chi_\mu(G)$, the $d$-defective chromatic number $\chi_d(G)$, and the
diameter-two reformulation and chromatic upper bounds (Di Stefano 2022; Klavžar–Kuziak–Valenzuela
Tripodoro–Yero 2025; Brešar–Peterin–Samadi–Yero 2026).

## Main declarations

- `SimpleGraph.Walk.internalVertices`, `SimpleGraph.Walk.internalVertices_length_two`,
  `SimpleGraph.Walk.isPath_of_length_eq_edist`
- `SimpleGraph.IsMutualVisible`, `SimpleGraph.isMutualVisible_iff_exists_isPath`,
  `SimpleGraph.IsMutualVisibilitySet`, `SimpleGraph.isMutualVisibilitySet_univ_iff`
- `SimpleGraph.IsMutualVisibilityColoring`, `SimpleGraph.MVColorable`,
  `SimpleGraph.mvColorable_iff_exists_disjoint_cover`,
  `SimpleGraph.mvColorable_iff_exists_isPartition`,
  `SimpleGraph.mutualVisibilityChromaticNumber`
- `SimpleGraph.ImproperColorable`, `SimpleGraph.improperChromaticNumber`
- `SimpleGraph.ediam_le_two_iff`, `SimpleGraph.ediam_eq_two_iff`,
  `SimpleGraph.diam_eq_two_iff_ediam_eq_two`,
  `SimpleGraph.isMutualVisibilitySet_iff_of_ediam_le_two`,
  `SimpleGraph.IsDiamTwoMVTwoColoring`,
  `SimpleGraph.mvColorable_two_iff_exists_isDiamTwoMVTwoColoring`
- `SimpleGraph.mutualVisibilityChromaticNumber_le_chromaticNumber_of_ediam_le_two`,
  `SimpleGraph.mutualVisibilityChromaticNumber_completeBipartiteGraph`,
  `SimpleGraph.mutualVisibilityChromaticNumber_le_improperChromaticNumber_one_of_ediam_le_two`
- `SimpleGraph.ediam_cycleGraph_five`, `SimpleGraph.chromaticNumber_cycleGraph_five`,
  `SimpleGraph.mutualVisibilityChromaticNumber_cycleGraph_five`,
  `SimpleGraph.improperChromaticNumber_one_cycleGraph_five`

## References

* Zhiwei Guo, Haixing Zhao, Hong-Jian Lai, Yaping Mao, *On the regular k-independence number of
  graphs*, arXiv:1505.04867 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Function

namespace SimpleGraph

/-! ### Internal vertices of a walk and shortest paths -/

section InternalVertices

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The list of *internal vertices* of a walk `p : G.Walk u v`, obtained by dropping the start and
end vertices from `p.support`. -/
def Walk.internalVertices {u v : V} (p : G.Walk u v) : List V :=
  p.support.tail.dropLast

/-- Definitional expansion of `SimpleGraph.Walk.internalVertices`. -/
lemma Walk.internalVertices_def {u v : V} (p : G.Walk u v) :
    p.internalVertices = p.support.tail.dropLast := rfl

@[simp, grind =] theorem Walk.internalVertices_nil {u : V} :
    (Walk.nil : G.Walk u u).internalVertices = [] := rfl

@[simp, grind =] theorem Walk.internalVertices_cons_nil {u v : V} (h : G.Adj u v) :
    (Walk.cons h Walk.nil).internalVertices = [] := rfl

@[simp, grind =] theorem Adj.internalVertices_toWalk {u v : V} (h : G.Adj u v) :
    h.toWalk.internalVertices = [] := rfl

@[simp, grind =] theorem Walk.internalVertices_cons_cons_nil {u v w : V}
    (h₁ : G.Adj u v) (h₂ : G.Adj v w) :
    (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).internalVertices = [v] := rfl

private lemma list_reverse_tail_dropLast {α : Type*} (l : List α) :
    l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
  cases l with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t =>
      rw [List.tail_reverse, List.dropLast_reverse,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.tail_cons, List.tail_cons]

/-- Reversing a walk reverses its list of internal vertices. -/
@[simp] theorem Walk.internalVertices_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.internalVertices = p.internalVertices.reverse := by
  rw [Walk.internalVertices_def, Walk.internalVertices_def, Walk.support_reverse,
    list_reverse_tail_dropLast]

/-- Mapping a walk along a graph homomorphism maps its internal vertices accordingly. -/
@[simp] theorem Walk.internalVertices_map (f : G →g H) {u v : V} (p : G.Walk u v) :
    (p.map f).internalVertices = p.internalVertices.map f := by
  rw [Walk.internalVertices_def, Walk.internalVertices_def, Walk.support_map, ← List.map_tail,
    ← List.map_dropLast]

/-- A walk of length `2` has `[p.getVert 1]` as its internal vertices, and `p.getVert 1` is a
common neighbor of its endpoints. -/
theorem Walk.internalVertices_length_two {u v : V} {p : G.Walk u v} (hp : p.length = 2) :
    p.internalVertices = [p.getVert 1] ∧ p.getVert 1 ∈ G.commonNeighbors u v := by
  cases p with
  | nil => simp at hp
  | cons h₁ q =>
    cases q with
    | nil => simp at hp
    | cons h₂ r =>
      cases r with
      | nil => exact ⟨rfl, ⟨h₁, h₂.symm⟩⟩
      | cons _ _ => simp at hp

private lemma Walk.adj_of_internalVertices_eq_nil {u v : V} {p : G.Walk u v}
    (hne : u ≠ v) (h : p.internalVertices = []) : G.Adj u v := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h₁ q =>
    cases q with
    | nil => exact h₁
    | cons _ _ =>
      exfalso
      simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons] at h
      rw [List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)] at h
      exact List.cons_ne_nil _ _ h

/-- Every shortest walk (one whose length equals `G.edist u v`) is a simple path. -/
theorem Walk.isPath_of_length_eq_edist {u v : V} (p : G.Walk u v)
    (hp : (p.length : ℕ∞) = G.edist u v) : p.IsPath :=
  p.isPath_of_length_eq_dist (by rw [dist, ← hp, ENat.toNat_natCast])

end InternalVertices

/-! ### Mutual-visibility sets -/

section MutualVisibilitySet

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two vertices `u` and `v` are *`S`-mutually visible* in `G` if there is a shortest `u,v`-walk
whose internal vertices all avoid `S`. -/
def IsMutualVisible (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v ∧ ∀ x ∈ p.internalVertices, x ∉ S

/-- Definitional expansion of `SimpleGraph.IsMutualVisible`. -/
lemma isMutualVisible_def (G : SimpleGraph V) (S : Set V) (u v : V) :
    G.IsMutualVisible S u v ↔
      ∃ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v ∧ ∀ x ∈ p.internalVertices, x ∉ S :=
  Iff.rfl

@[simp, grind =] theorem isMutualVisible_iff {S : Set V} {u v : V} :
    G.IsMutualVisible S u v ↔
      ∃ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v ∧ ∀ x ∈ p.internalVertices, x ∉ S :=
  Iff.rfl

/-- Mutual visibility along shortest walks is equivalent to mutual visibility along shortest simple
paths. -/
theorem isMutualVisible_iff_exists_isPath {S : Set V} {u v : V} :
    G.IsMutualVisible S u v ↔
      ∃ p : G.Walk u v, p.IsPath ∧ (p.length : ℕ∞) = G.edist u v ∧
        ∀ x ∈ p.internalVertices, x ∉ S :=
  ⟨fun ⟨p, hlen, hint⟩ ↦ ⟨p, p.isPath_of_length_eq_edist hlen, hlen, hint⟩,
    fun ⟨p, _, hlen, hint⟩ ↦ ⟨p, hlen, hint⟩⟩

/-- Mutual visibility is symmetric in the two endpoints. -/
theorem IsMutualVisible.symm {S : Set V} {u v : V} (h : G.IsMutualVisible S u v) :
    G.IsMutualVisible S v u := by
  obtain ⟨p, hlen, hint⟩ := h
  exact ⟨p.reverse, by rw [Walk.length_reverse, hlen, edist_comm],
    fun x hx ↦ hint x (by simpa using hx)⟩

/-- Every vertex is mutually visible to itself with respect to any set `S`. -/
theorem isMutualVisible_self (G : SimpleGraph V) (S : Set V) (u : V) :
    G.IsMutualVisible S u u :=
  ⟨Walk.nil, by simp, by simp⟩

/-- Adjacent vertices are mutually visible with respect to any set `S`. -/
theorem Adj.isMutualVisible {u v : V} (h : G.Adj u v) (S : Set V) :
    G.IsMutualVisible S u v :=
  ⟨h.toWalk, by simp [edist_eq_one_iff_adj.mpr h], by simp⟩

/-- Shrinking the obstacle set `S' ⊆ S` preserves mutual visibility. -/
theorem IsMutualVisible.anti {S S' : Set V} {u v : V} (hsub : S' ⊆ S)
    (h : G.IsMutualVisible S u v) : G.IsMutualVisible S' u v :=
  let ⟨p, hlen, hint⟩ := h; ⟨p, hlen, fun x hx hmem ↦ hint x hx (hsub hmem)⟩

/-- Graph isomorphisms preserve and reflect mutual visibility. -/
theorem Iso.isMutualVisible_image_iff (e : G ≃g H) {S : Set V} {u v : V} :
    H.IsMutualVisible (e '' S) (e u) (e v) ↔ G.IsMutualVisible S u v := by
  refine ⟨fun ⟨p, hlen, hint⟩ ↦ ?_, fun ⟨p, hlen, hint⟩ ↦ ?_⟩
  · refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v),
      by rw [Walk.length_copy, Walk.length_map, hlen, e.edist_eq], fun x hx hxS ↦ ?_⟩
    have hx' : x ∈ (p.map e.symm.toHom).internalVertices := by
      simpa [Walk.internalVertices_def] using hx
    rw [Walk.internalVertices_map, List.mem_map] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact hint y hy ⟨e.symm y, hxS, e.apply_symm_apply y⟩
  · refine ⟨p.map e.toHom, by rw [Walk.length_map, hlen, e.edist_eq], fun y hy hyS ↦ ?_⟩
    rw [Walk.internalVertices_map, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x', hx', hxx'⟩ := hyS
    exact hint x hx (e.injective hxx' ▸ hx')

/-- A subset `S ⊆ V` is a *mutual-visibility set* (MV set) of `G` if every two vertices in `S` are
`S`-mutually visible in `G`. -/
def IsMutualVisibilitySet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.IsMutualVisible S u v

/-- Definitional expansion of `SimpleGraph.IsMutualVisibilitySet`. -/
lemma isMutualVisibilitySet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMutualVisibilitySet S ↔ ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.IsMutualVisible S u v := Iff.rfl

@[simp, grind =] theorem isMutualVisibilitySet_iff {S : Set V} :
    G.IsMutualVisibilitySet S ↔ ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.IsMutualVisible S u v := Iff.rfl

/-- Mutual-visibility sets are downward closed under subset inclusion. -/
theorem IsMutualVisibilitySet.subset {S S' : Set V} (hsub : S' ⊆ S)
    (hS : G.IsMutualVisibilitySet S) : G.IsMutualVisibilitySet S' :=
  fun _ _ hu hv ↦ (hS (hsub hu) (hsub hv)).anti hsub

/-- The empty set is a mutual-visibility set in every graph. -/
theorem isMutualVisibilitySet_empty (G : SimpleGraph V) : G.IsMutualVisibilitySet ∅ :=
  fun _ _ hu _ ↦ hu.elim

/-- Every singleton set is a mutual-visibility set in every graph. -/
theorem isMutualVisibilitySet_singleton (G : SimpleGraph V) (v : V) :
    G.IsMutualVisibilitySet {v} := fun _ _ hu hw ↦ by
  rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hw]
  exact G.isMutualVisible_self {v} v

/-- Every clique is a mutual-visibility set. -/
theorem IsClique.isMutualVisibilitySet {S : Set V} (hS : G.IsClique S) :
    G.IsMutualVisibilitySet S := fun u v hu hv ↦ by
  by_cases huv : u = v
  · exact huv ▸ G.isMutualVisible_self S u
  · exact (hS hu hv huv).isMutualVisible S

/-- In the complete graph `⊤`, every subset of vertices is a mutual-visibility set. -/
theorem isMutualVisibilitySet_top (S : Set V) :
    (⊤ : SimpleGraph V).IsMutualVisibilitySet S :=
  IsClique.isMutualVisibilitySet (G := ⊤) fun _ _ _ _ hne ↦ hne

/-- The full vertex set `Set.univ` is a mutual-visibility set of `G` if and only if `G = ⊤`. -/
theorem isMutualVisibilitySet_univ_iff : G.IsMutualVisibilitySet Set.univ ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isMutualVisibilitySet_top Set.univ⟩
  ext u v
  simp only [top_adj]
  refine ⟨G.ne_of_adj, fun hne ↦ ?_⟩
  obtain ⟨p, _, hint⟩ := h (Set.mem_univ u) (Set.mem_univ v)
  exact p.adj_of_internalVertices_eq_nil hne
    (List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ hint x hx (Set.mem_univ x))

/-- Graph isomorphisms preserve and reflect mutual-visibility sets under direct image. -/
theorem Iso.isMutualVisibilitySet_image_iff (e : G ≃g H) {S : Set V} :
    H.IsMutualVisibilitySet (e '' S) ↔ G.IsMutualVisibilitySet S := by
  refine ⟨fun h u v hu hv ↦ e.isMutualVisible_image_iff.mp (h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩),
    fun h _ _ hx hy ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact e.isMutualVisible_image_iff.mpr (h hu hv)

/-- Graph isomorphisms preserve and reflect mutual-visibility sets under preimage. -/
theorem Iso.isMutualVisibilitySet_preimage_iff (e : G ≃g H) {T : Set W} :
    G.IsMutualVisibilitySet (e ⁻¹' T) ↔ H.IsMutualVisibilitySet T := by
  simpa [Set.image_preimage_eq T e.surjective] using
    (e.isMutualVisibilitySet_image_iff (S := e ⁻¹' T)).symm

end MutualVisibilitySet

/-! ### Helper lemmas for `ℕ∞`-valued chromatic infima -/

section ChromaticInfHelper

private lemma enat_biInf_le_iff {P : ℕ → Prop} (hmono : ∀ {m n : ℕ}, m ≤ n → P m → P n)
    {k : ℕ} : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) ≤ (k : ℕ∞) ↔ P k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ iInf₂_le k hk⟩
  have hne : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top k)).ne
  have hex : ∃ m, P m := by
    by_contra! hall; exact hne (by simp [hall])
  have hcast : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) = ((sInf {n : ℕ | P n} : ℕ) : ℕ∞) :=
    (ENat.natCast_sInf hex).symm
  rw [hcast, Nat.cast_le] at h
  exact hmono h (Nat.sInf_mem hex)

private lemma enat_biInf_eq_succ_iff {P : ℕ → Prop} (hmono : ∀ {m n : ℕ}, m ≤ n → P m → P n)
    {k : ℕ} : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) = (k : ℕ∞) + 1 ↔ P (k + 1) ∧ ¬ P k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    enat_biInf_le_iff hmono, ← Nat.cast_add_one, enat_biInf_le_iff hmono]

end ChromaticInfHelper

/-! ### Mutual-visibility colorings and chromatic number -/

section MVColoring

variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex coloring `c : V → α` is a *mutual-visibility coloring* of `G` if every color class
`{v : V | c v = a}` is a mutual-visibility set of `G`. -/
def IsMutualVisibilityColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ a : α, G.IsMutualVisibilitySet {v : V | c v = a}

/-- Definitional expansion of `SimpleGraph.IsMutualVisibilityColoring`. -/
lemma isMutualVisibilityColoring_def (G : SimpleGraph V) (c : V → α) :
    G.IsMutualVisibilityColoring c ↔ ∀ a : α, G.IsMutualVisibilitySet {v : V | c v = a} := Iff.rfl

@[simp, grind =] theorem isMutualVisibilityColoring_iff {c : V → α} :
    G.IsMutualVisibilityColoring c ↔ ∀ a : α, G.IsMutualVisibilitySet {v : V | c v = a} := Iff.rfl

/-- Post-composing a mutual-visibility coloring with an injective map preserves it. -/
theorem IsMutualVisibilityColoring.comp_of_injective {c : V → α}
    (hc : G.IsMutualVisibilityColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsMutualVisibilityColoring (f ∘ c) := fun b ↦ by
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    have hset : {v : V | (f ∘ c) v = f a} = {v : V | c v = a} := by ext v; exact hf.eq_iff
    rw [hset]; exact hc a
  · have hset : {v : V | (f ∘ c) v = b} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hb ⟨c v, hv⟩
    rw [hset]; exact G.isMutualVisibilitySet_empty

/-- For injective `f`, `f ∘ c` is a mutual-visibility coloring iff `c` is. -/
theorem isMutualVisibilityColoring_comp_iff_of_injective {c : V → α}
    {f : α → β} (hf : Function.Injective f) :
    G.IsMutualVisibilityColoring (f ∘ c) ↔ G.IsMutualVisibilityColoring c := by
  refine ⟨fun h a ↦ ?_, fun h ↦ h.comp_of_injective hf⟩
  have hset : {v : V | c v = a} = {v : V | (f ∘ c) v = f a} := by ext v; exact hf.eq_iff.symm
  rw [hset]; exact h (f a)

/-- Graph isomorphisms preserve and reflect mutual-visibility colorings under precomposition. -/
theorem Iso.isMutualVisibilityColoring_comp_iff (e : G ≃g H) {c : W → α} :
    G.IsMutualVisibilityColoring (c ∘ e) ↔ H.IsMutualVisibilityColoring c :=
  forall_congr' fun a ↦ e.isMutualVisibilitySet_preimage_iff (T := {w : W | c w = a})

/-- `G` is *`n`-mutual-visibility colorable* (`MVColorable n`) if it admits a mutual-visibility
coloring with `Fin n`. -/
def MVColorable (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, G.IsMutualVisibilityColoring c

/-- Definitional expansion of `SimpleGraph.MVColorable`. -/
lemma mvColorable_def (G : SimpleGraph V) (n : ℕ) :
    G.MVColorable n ↔ ∃ c : V → Fin n, G.IsMutualVisibilityColoring c := Iff.rfl

@[grind =] theorem mvColorable_iff {n : ℕ} :
    G.MVColorable n ↔ ∃ c : V → Fin n, G.IsMutualVisibilityColoring c := Iff.rfl

/-- A graph is `0`-MV-colorable if and only if its vertex set is empty. -/
@[simp] theorem mvColorable_zero_iff : G.MVColorable 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ Function.isEmpty c, fun _ ↦ ⟨isEmptyElim, fun i ↦ i.elim0⟩⟩

/-- A graph is `1`-MV-colorable if and only if it is complete. -/
theorem mvColorable_one_iff : G.MVColorable 1 ↔ G = ⊤ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨fun _ ↦ 0, fun _ ↦ h ▸ isMutualVisibilitySet_top _⟩⟩
  have huniv : {v : V | c v = 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun v ↦ Subsingleton.elim (c v) 0
  exact isMutualVisibilitySet_univ_iff.mp (huniv ▸ hc 0)

/-- Monotonicity of `MVColorable` in the number of colors. -/
theorem MVColorable.mono {n m : ℕ} (h : n ≤ m) (hc : G.MVColorable n) : G.MVColorable m :=
  let ⟨c, hc⟩ := hc; ⟨Fin.castLE h ∘ c, hc.comp_of_injective (Fin.castLE_injective h)⟩

/-- Graph isomorphisms preserve `MVColorable`. -/
theorem Iso.mvColorable_iff (e : G ≃g H) {n : ℕ} : G.MVColorable n ↔ H.MVColorable n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, e.symm.isMutualVisibilityColoring_comp_iff.mpr hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, e.isMutualVisibilityColoring_comp_iff.mpr hc⟩⟩

/-- Every finite graph is MV-colorable with `Fintype.card V` colors. -/
theorem mvColorable_of_fintype (G : SimpleGraph V) [Fintype V] :
    G.MVColorable (Fintype.card V) := by
  let e := Fintype.equivFin V
  refine ⟨e, fun i ↦ ?_⟩
  have hset : {v : V | e v = i} = {e.symm i} := by ext v; simp [Equiv.eq_symm_apply]
  rw [hset]; exact G.isMutualVisibilitySet_singleton (e.symm i)

/-- `G.MVColorable n` holds iff `Set.univ` is covered by `n` pairwise disjoint MV sets. -/
theorem mvColorable_iff_exists_disjoint_cover {n : ℕ} :
    G.MVColorable n ↔
      ∃ P : Fin n → Set V, (⋃ i, P i) = Set.univ ∧ Pairwise (Disjoint on P) ∧
        ∀ i, G.IsMutualVisibilitySet (P i) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ {v : V | c v = i}, by ext v; simp,
      fun i j hij ↦ Set.disjoint_left.mpr fun v hi hj ↦ hij (hi.symm.trans hj), hc⟩,
    fun ⟨P, hcov, hdisj, hmv⟩ ↦ ?_⟩
  choose c hc using fun v : V ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
  refine ⟨c, fun i ↦ ?_⟩
  have hset : {v : V | c v = i} = P i := by
    ext v
    exact ⟨fun hv ↦ hv ▸ hc v, fun hv ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (hc v) hv⟩
  rw [hset]; exact hmv i

/-- `G.MVColorable n` holds iff `V` admits a partition `C` into at most `n` nonempty
mutual-visibility sets (matching the set-partition definition of mutual-visibility colorings). -/
theorem mvColorable_iff_exists_isPartition {n : ℕ} :
    G.MVColorable n ↔
      ∃ C : Set (Set V), Setoid.IsPartition C ∧ C.Finite ∧ C.ncard ≤ n ∧
        ∀ S ∈ C, G.IsMutualVisibilitySet S := by
  classical
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨C, hpart, hfin, hcard, hmv⟩ ↦ ?_⟩
  · refine ⟨(Setoid.ker c).classes, Setoid.isPartition_classes _, Setoid.finite_classes_ker c,
      ?_, fun S ⟨y, hy⟩ ↦ hy ▸ hc (c y)⟩
    calc
      ((Setoid.ker c).classes).ncard
          ≤ (Set.range (fun i : Fin n ↦ {v : V | c v = i})).ncard :=
        Set.ncard_le_ncard (Setoid.classes_ker_subset_fiber_set c) (Set.finite_range _)
      _ ≤ (Set.univ : Set (Fin n)).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le (Set.toFinite _)
      _ = n := by rw [Set.ncard_univ, Nat.card_fin]
  · have hcard' : #hfin.toFinset ≤ n := by rwa [← Set.ncard_eq_toFinset_card _ hfin]
    let e : {S : Set V // S ∈ C} ↪ Fin n :=
      ⟨fun S ↦ Fin.castLE hcard' (hfin.toFinset.equivFin ⟨S.val, hfin.mem_toFinset.mpr S.property⟩),
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj
          (hfin.toFinset.equivFin.injective (Fin.castLE_injective hcard' h)))⟩
    choose cls hcls using fun v : V ↦ (hpart.2 v).exists
    refine ⟨fun v ↦ e ⟨cls v, (hcls v).1⟩, fun i ↦ ?_⟩
    by_cases hi : ∃ S : {S : Set V // S ∈ C}, e S = i
    · obtain ⟨⟨S, hS⟩, rfl⟩ := hi
      have hset : {v : V | e ⟨cls v, (hcls v).1⟩ = e ⟨S, hS⟩} = S := by
        ext v; simp only [Set.mem_ofPred_eq, e.injective.eq_iff, Subtype.mk.injEq]
        exact ⟨fun hv ↦ hv ▸ (hcls v).2, fun hv ↦ (hpart.2 v).unique (hcls v) ⟨hS, hv⟩⟩
      rw [hset]; exact hmv S hS
    · have hset : {v : V | e ⟨cls v, (hcls v).1⟩ = i} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hi ⟨⟨cls v, (hcls v).1⟩, hv⟩
      rw [hset]; exact G.isMutualVisibilitySet_empty

/-- The *mutual-visibility chromatic number* `G.mutualVisibilityChromaticNumber` ($\chi_\mu(G)$) is
the minimum number of mutual-visibility sets partitioning `V`, or `⊤` if no finite MV coloring
exists. -/
noncomputable def mutualVisibilityChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.MVColorable, (n : ℕ∞)

/-- Definitional expansion of `SimpleGraph.mutualVisibilityChromaticNumber`. -/
lemma mutualVisibilityChromaticNumber_def (G : SimpleGraph V) :
    G.mutualVisibilityChromaticNumber = ⨅ n ∈ Set.ofPred G.MVColorable, (n : ℕ∞) := rfl

/-- `G.mutualVisibilityChromaticNumber ≤ n` if and only if `G.MVColorable n`. -/
theorem mutualVisibilityChromaticNumber_le_iff_mvColorable {n : ℕ} :
    G.mutualVisibilityChromaticNumber ≤ n ↔ G.MVColorable n :=
  enat_biInf_le_iff fun h hc ↦ hc.mono h

/-- Lower-bound characterization of `mutualVisibilityChromaticNumber`. -/
theorem le_mutualVisibilityChromaticNumber_iff {n : ℕ} :
    (n : ℕ∞) ≤ G.mutualVisibilityChromaticNumber ↔ ∀ m, G.MVColorable m → n ≤ m := by
  simp [mutualVisibilityChromaticNumber_def]

/-- `G.mutualVisibilityChromaticNumber = n + 1` iff `G` is `(n + 1)`-MV-colorable and not
`n`-MV-colorable. -/
theorem mutualVisibilityChromaticNumber_eq_iff_mvColorable_not_mvColorable {n : ℕ} :
    G.mutualVisibilityChromaticNumber = n + 1 ↔ G.MVColorable (n + 1) ∧ ¬ G.MVColorable n :=
  enat_biInf_eq_succ_iff fun h hc ↦ hc.mono h

/-- `G.mutualVisibilityChromaticNumber = 0` if and only if `V` is empty. -/
@[simp] theorem mutualVisibilityChromaticNumber_eq_zero_iff :
    G.mutualVisibilityChromaticNumber = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, mutualVisibilityChromaticNumber_le_iff_mvColorable,
    mvColorable_zero_iff]

/-- `G.mutualVisibilityChromaticNumber = 1` if and only if `G = ⊤` and `V` is nonempty. -/
theorem mutualVisibilityChromaticNumber_eq_one_iff :
    G.mutualVisibilityChromaticNumber = 1 ↔ G = ⊤ ∧ Nonempty V := by
  rw [show (1 : ℕ∞) = (0 : ℕ) + 1 by simp,
    mutualVisibilityChromaticNumber_eq_iff_mvColorable_not_mvColorable, mvColorable_one_iff,
    mvColorable_zero_iff, not_isEmpty_iff]

/-- `2 ≤ G.mutualVisibilityChromaticNumber` if and only if `G ≠ ⊤`. -/
theorem two_le_mutualVisibilityChromaticNumber_iff_ne_top :
    2 ≤ G.mutualVisibilityChromaticNumber ↔ G ≠ ⊤ := by
  rw [show (2 : ℕ∞) = (1 : ℕ) + 1 by norm_cast,
    ENat.add_one_le_iff (ENat.natCast_ne_top 1), ← not_le,
    mutualVisibilityChromaticNumber_le_iff_mvColorable, mvColorable_one_iff]

/-- Graph isomorphisms preserve `mutualVisibilityChromaticNumber`. -/
theorem Iso.mutualVisibilityChromaticNumber_eq (e : G ≃g H) :
    G.mutualVisibilityChromaticNumber = H.mutualVisibilityChromaticNumber := by
  simp only [mutualVisibilityChromaticNumber_def]
  exact iInf_congr fun n ↦ iInf_congr_Prop e.mvColorable_iff fun _ ↦ rfl

/-- On finite `V`, `G.mutualVisibilityChromaticNumber ≤ Fintype.card V`. -/
theorem mutualVisibilityChromaticNumber_le_card [Fintype V] :
    G.mutualVisibilityChromaticNumber ≤ Fintype.card V :=
  mutualVisibilityChromaticNumber_le_iff_mvColorable.mpr G.mvColorable_of_fintype

/-- On nonempty `V`, `(⊤ : SimpleGraph V).mutualVisibilityChromaticNumber = 1`. -/
@[simp] theorem mutualVisibilityChromaticNumber_top [Nonempty V] :
    (⊤ : SimpleGraph V).mutualVisibilityChromaticNumber = 1 :=
  mutualVisibilityChromaticNumber_eq_one_iff.mpr ⟨rfl, inferInstance⟩

end MVColoring

/-! ### Defective chromatic number $\chi_d(G)$ -/

section DefectiveChromaticNumber

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `G` is *`n`-colorable with defect `d`* if it admits a `d`-improper `Fin n`-coloring. -/
def ImproperColorable (G : SimpleGraph V) (d n : ℕ) : Prop :=
  ∃ c : V → Fin n, G.IsImproperColoring d c

lemma improperColorable_def (G : SimpleGraph V) (d n : ℕ) :
    G.ImproperColorable d n ↔ ∃ c : V → Fin n, G.IsImproperColoring d c := Iff.rfl

@[simp, grind =] theorem improperColorable_iff {d n : ℕ} :
    G.ImproperColorable d n ↔ ∃ c : V → Fin n, G.IsImproperColoring d c := Iff.rfl

/-- Increasing the number of colors preserves `ImproperColorable`. -/
theorem ImproperColorable.mono_colors {d n m : ℕ} (h : n ≤ m) (hc : G.ImproperColorable d n) :
    G.ImproperColorable d m :=
  let ⟨c, hc⟩ := hc; ⟨Fin.castLE h ∘ c, hc.comp_of_injective (Fin.castLE_injective h)⟩

/-- Relaxing the defect bound (`d₁ ≤ d₂`) preserves `ImproperColorable`. -/
theorem ImproperColorable.mono_defect {d₁ d₂ n : ℕ} (h : d₁ ≤ d₂)
    (hc : G.ImproperColorable d₁ n) : G.ImproperColorable d₂ n :=
  let ⟨c, hc⟩ := hc; ⟨c, hc.mono_defect h⟩

/-- `0`-defective `n`-colorability coincides with proper `n`-colorability. -/
theorem improperColorable_zero_iff_colorable {n : ℕ} :
    G.ImproperColorable 0 n ↔ G.Colorable n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨G.improperColoringZeroEquivColoring (Fin n) ⟨c, hc⟩⟩,
    fun ⟨c⟩ ↦ ⟨_, ((G.improperColoringZeroEquivColoring (Fin n)).symm c).property⟩⟩

/-- Graph isomorphisms preserve `ImproperColorable`. -/
theorem Iso.improperColorable_iff (e : G ≃g H) {d n : ℕ} :
    G.ImproperColorable d n ↔ H.ImproperColorable d n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, e.symm.isImproperColoring_comp_iff.mpr hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, e.isImproperColoring_comp_iff.mpr hc⟩⟩

/-- The *`d`-defective chromatic number* $\chi_d(G)$: least `n` with `G.ImproperColorable d n`. -/
noncomputable def improperChromaticNumber (G : SimpleGraph V) (d : ℕ) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (G.ImproperColorable d), (n : ℕ∞)

lemma improperChromaticNumber_def (G : SimpleGraph V) (d : ℕ) :
    G.improperChromaticNumber d = ⨅ n ∈ Set.ofPred (G.ImproperColorable d), (n : ℕ∞) := rfl

/-- `G.improperChromaticNumber d ≤ n` if and only if `G.ImproperColorable d n`. -/
theorem improperChromaticNumber_le_iff_improperColorable {d n : ℕ} :
    G.improperChromaticNumber d ≤ n ↔ G.ImproperColorable d n :=
  enat_biInf_le_iff fun h hc ↦ hc.mono_colors h

/-- At defect `0`, the defective chromatic number equals the usual chromatic number. -/
@[simp] theorem improperChromaticNumber_zero_eq_chromaticNumber (G : SimpleGraph V) :
    G.improperChromaticNumber 0 = G.chromaticNumber := by
  rw [improperChromaticNumber_def, chromaticNumber_eq_biInf]
  exact iInf_congr fun n ↦ iInf_congr_Prop improperColorable_zero_iff_colorable fun _ ↦ rfl

/-- The defective chromatic number is antitone in the defect bound (`d₁ ≤ d₂`). -/
theorem improperChromaticNumber_anti_defect {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    G.improperChromaticNumber d₂ ≤ G.improperChromaticNumber d₁ :=
  le_iInf₂ fun _ hn ↦ improperChromaticNumber_le_iff_improperColorable.mpr (hn.mono_defect h)

/-- Every defective chromatic number is bounded above by the proper chromatic number. -/
theorem improperChromaticNumber_le_chromaticNumber (G : SimpleGraph V) (d : ℕ) :
    G.improperChromaticNumber d ≤ G.chromaticNumber :=
  G.improperChromaticNumber_zero_eq_chromaticNumber ▸
    G.improperChromaticNumber_anti_defect (Nat.zero_le d)

/-- Graph isomorphisms preserve `improperChromaticNumber`. -/
theorem Iso.improperChromaticNumber_eq (e : G ≃g H) (d : ℕ) :
    G.improperChromaticNumber d = H.improperChromaticNumber d :=
  iInf_congr fun _ ↦ iInf_congr_Prop e.improperColorable_iff fun _ ↦ rfl

end DefectiveChromaticNumber

/-! ### Diameter-two characterization and chromatic upper bounds -/

section DiameterTwo

variable {V W α : Type*} {G : SimpleGraph V}

/-- `G.ediam ≤ 2` iff every pair of distinct non-adjacent vertices has a common neighbor. -/
theorem ediam_le_two_iff :
    G.ediam ≤ 2 ↔ ∀ u v : V, u ≠ v → ¬ G.Adj u v → (G.commonNeighbors u v).Nonempty := by
  rw [ediam_le_iff]
  simp only [← not_lt, two_lt_edist_iff, ← Set.ne_empty_iff_nonempty]
  exact forall₂_congr fun _ _ ↦ by tauto

private lemma ediam_le_one_iff_eq_top : G.ediam ≤ 1 ↔ G = ⊤ := by
  rw [ediam_le_iff]; simp only [edist_le_one_iff_adj_or_eq]
  refine ⟨fun h ↦ ?_, fun h u v ↦ by rw [h, top_adj]; exact ne_or_eq u v⟩
  ext u v; simp only [top_adj]
  exact ⟨G.ne_of_adj, fun hne ↦ (h u v).resolve_right hne⟩

/-- `G.ediam = 2` iff `G ≠ ⊤` and every distinct non-adjacent pair has a common neighbor. -/
theorem ediam_eq_two_iff :
    G.ediam = 2 ↔ G ≠ ⊤ ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → (G.commonNeighbors u v).Nonempty := by
  have h2 : (2 : ℕ∞) = (1 : ℕ∞) + 1 := rfl
  rw [eq_iff_le_not_lt, h2, ENat.lt_add_one_iff ENat.one_ne_top, ← h2, ediam_le_two_iff,
    ediam_le_one_iff_eq_top, and_comm]

/-- Since `2 ≠ 0`, `G.diam = 2` is unconditionally equivalent to `G.ediam = 2`. -/
theorem diam_eq_two_iff_ediam_eq_two : G.diam = 2 ↔ G.ediam = 2 := by
  rw [diam, ENat.toNat_eq_iff (by decide), Nat.cast_ofNat]

/-- **Diameter-two MV-set reformulation.** When `G.ediam ≤ 2`, a set `S` is a mutual-visibility
set iff every pair of distinct non-adjacent vertices in `S` has a common neighbor outside `S`. -/
theorem isMutualVisibilitySet_iff_of_ediam_le_two (hdiam : G.ediam ≤ 2) {S : Set V} :
    G.IsMutualVisibilitySet S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → u ≠ v → ¬ G.Adj u v →
        ∃ x ∈ G.commonNeighbors u v, x ∉ S := by
  refine ⟨fun hS u v hu hv hne hnadj ↦ ?_, fun h u v hu hv ↦ ?_⟩
  · have hdist : G.edist u v = 2 :=
      edist_eq_two_iff.mpr ⟨hne, hnadj, ediam_le_two_iff.mp hdiam u v hne hnadj⟩
    obtain ⟨p, hlen, hint⟩ := hS hu hv
    obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two (Nat.cast_injective (hlen.trans hdist))
    exact ⟨p.getVert 1, hmem, hint _ (hlist ▸ List.mem_singleton_self _)⟩
  · by_cases huv : u = v
    · exact huv ▸ G.isMutualVisible_self S u
    · by_cases hadj : G.Adj u v
      · exact hadj.isMutualVisible S
      · obtain ⟨x, hx, hxS⟩ := h hu hv huv hadj
        have hdist : G.edist u v = 2 := edist_eq_two_iff.mpr ⟨huv, hadj, ⟨x, hx⟩⟩
        rcases G.mem_commonNeighbors.mp hx with ⟨hux, hvx⟩
        refine ⟨Walk.cons hux (Walk.cons hvx.symm Walk.nil), by rw [hdist]; rfl, ?_⟩
        simpa using hxS

/-- **Property (V)** for `2`-colorings of diameter-two graphs: every pair of distinct non-adjacent
monochromatic vertices has a common neighbor of the opposite color. -/
def IsDiamTwoMVTwoColoring (G : SimpleGraph V) (φ : V → Bool) : Prop :=
  ∀ ⦃u w : V⦄, u ≠ w → ¬ G.Adj u w → φ u = φ w → ∃ x ∈ G.commonNeighbors u w, φ x ≠ φ u

lemma isDiamTwoMVTwoColoring_def (G : SimpleGraph V) (φ : V → Bool) :
    G.IsDiamTwoMVTwoColoring φ ↔
      ∀ ⦃u w : V⦄, u ≠ w → ¬ G.Adj u w → φ u = φ w →
        ∃ x ∈ G.commonNeighbors u w, φ x ≠ φ u := Iff.rfl

@[simp, grind =] theorem isDiamTwoMVTwoColoring_iff {φ : V → Bool} :
    G.IsDiamTwoMVTwoColoring φ ↔
      ∀ ⦃u w : V⦄, u ≠ w → ¬ G.Adj u w → φ u = φ w →
        ∃ x ∈ G.commonNeighbors u w, φ x ≠ φ u := Iff.rfl

/-- Property (V) is invariant under exchanging the two colors. -/
theorem IsDiamTwoMVTwoColoring.not_comp {φ : V → Bool} (hφ : G.IsDiamTwoMVTwoColoring φ) :
    G.IsDiamTwoMVTwoColoring ((! ·) ∘ φ) := fun u w hne hnadj heq ↦ by
  obtain ⟨x, hx, hxne⟩ := hφ hne hnadj (by simpa using heq)
  exact ⟨x, hx, by simpa using hxne⟩

/-- Contrapositive rule for Property (V): if `u ≠ w`, `¬ G.Adj u w`, `φ u = γ`, and every common
neighbor of `u` and `w` has color `γ`, then `φ w ≠ γ`. -/
theorem IsDiamTwoMVTwoColoring.ne_of_commonNeighbors_eq {φ : V → Bool}
    (hφ : G.IsDiamTwoMVTwoColoring φ) {u w : V} {γ : Bool} (hne : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hu : φ u = γ) (hcn : ∀ x ∈ G.commonNeighbors u w, φ x = γ) : φ w ≠ γ := fun hw ↦ by
  obtain ⟨x, hx, hxne⟩ := hφ hne hnadj (hu.trans hw.symm)
  exact hxne ((hcn x hx).trans hu.symm)

/-- When `G.ediam ≤ 2`, `G.MVColorable 2` iff some `Bool`-coloring satisfies Property (V). -/
theorem mvColorable_two_iff_exists_isDiamTwoMVTwoColoring (hdiam : G.ediam ≤ 2) :
    G.MVColorable 2 ↔ ∃ φ : V → Bool, G.IsDiamTwoMVTwoColoring φ := by
  have hbool : ∀ φ : V → Bool, G.IsMutualVisibilityColoring φ ↔ G.IsDiamTwoMVTwoColoring φ := by
    intro φ
    simp only [isMutualVisibilityColoring_iff, isMutualVisibilitySet_iff_of_ediam_le_two hdiam,
      isDiamTwoMVTwoColoring_iff, Set.mem_ofPred_eq]
    refine ⟨fun h u w hne hnadj heq ↦ h (φ u) rfl heq.symm hne hnadj,
      fun h γ u w hu hw hne hnadj ↦ ?_⟩
    obtain ⟨x, hx, hxne⟩ := h hne hnadj (hu.trans hw.symm)
    exact ⟨x, hx, hu ▸ hxne⟩
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨finTwoEquiv ∘ c, (hbool _).mp (hc.comp_of_injective finTwoEquiv.injective)⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨finTwoEquiv.symm ∘ φ,
      ((hbool φ).mpr hφ).comp_of_injective finTwoEquiv.symm.injective⟩⟩

/-- When `G.ediam ≤ 2`, every independent set is a mutual-visibility set. -/
theorem IsIndepSet.isMutualVisibilitySet_of_ediam_le_two (hdiam : G.ediam ≤ 2) {S : Set V}
    (hS : G.IsIndepSet S) : G.IsMutualVisibilitySet S := by
  rw [isMutualVisibilitySet_iff_of_ediam_le_two hdiam]
  intro u v hu _ hne hnadj
  obtain ⟨x, hx⟩ := ediam_le_two_iff.mp hdiam u v hne hnadj
  exact ⟨x, hx, fun hxS ↦ hS hu hxS (G.ne_of_adj hx.1) hx.1⟩

/-- When `G.ediam ≤ 2`, every proper coloring is a mutual-visibility coloring. -/
theorem Coloring.isMutualVisibilityColoring_of_ediam_le_two (hdiam : G.ediam ≤ 2)
    (c : G.Coloring α) : G.IsMutualVisibilityColoring c :=
  fun a ↦ (c.isIndepSet_colorClass a).isMutualVisibilitySet_of_ediam_le_two hdiam

/-- When `G.ediam ≤ 2`, proper `n`-colorability implies `n`-MV-colorability. -/
theorem Colorable.mvColorable_of_ediam_le_two (hdiam : G.ediam ≤ 2) {n : ℕ}
    (hc : G.Colorable n) : G.MVColorable n :=
  let ⟨c⟩ := hc; ⟨c, c.isMutualVisibilityColoring_of_ediam_le_two hdiam⟩

/-- **KKVY upper bound (diameter $\le 2$).** `G.ediam ≤ 2` implies
`G.mutualVisibilityChromaticNumber ≤ G.chromaticNumber`. -/
theorem mutualVisibilityChromaticNumber_le_chromaticNumber_of_ediam_le_two (hdiam : G.ediam ≤ 2) :
    G.mutualVisibilityChromaticNumber ≤ G.chromaticNumber := by
  rw [chromaticNumber_eq_biInf]
  exact le_iInf₂ fun _ hn ↦
    mutualVisibilityChromaticNumber_le_iff_mvColorable.mpr (hn.mvColorable_of_ediam_le_two hdiam)

/-- If `G.ediam = 2`, then `G.mutualVisibilityChromaticNumber ≤ G.chromaticNumber`. -/
theorem mutualVisibilityChromaticNumber_le_chromaticNumber_of_ediam_eq_two (hdiam : G.ediam = 2) :
    G.mutualVisibilityChromaticNumber ≤ G.chromaticNumber :=
  mutualVisibilityChromaticNumber_le_chromaticNumber_of_ediam_le_two hdiam.le

/-- If `G.diam = 2`, then `G.mutualVisibilityChromaticNumber ≤ G.chromaticNumber`. -/
theorem mutualVisibilityChromaticNumber_le_chromaticNumber_of_diam_eq_two (hdiam : G.diam = 2) :
    G.mutualVisibilityChromaticNumber ≤ G.chromaticNumber :=
  mutualVisibilityChromaticNumber_le_chromaticNumber_of_ediam_eq_two
    (diam_eq_two_iff_ediam_eq_two.mp hdiam)

/-- `K_{V, W}` with nonempty parts and at least one nontrivial part has extended diameter `2`. -/
theorem ediam_completeBipartiteGraph_eq_two [Nonempty V] [Nonempty W]
    (h : Nontrivial V ∨ Nontrivial W) : (completeBipartiteGraph V W).ediam = 2 := by
  rw [ediam_eq_two_iff]
  refine ⟨fun htop ↦ ?_, fun x y _ hnadj ↦ ?_⟩
  · rcases h with _ | _
    · obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne V
      have hadj : (completeBipartiteGraph V W).Adj (Sum.inl v₁) (Sum.inl v₂) := by
        rw [htop, top_adj]; exact Sum.inl_injective.ne hne
      simp at hadj
    · obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne W
      have hadj : (completeBipartiteGraph V W).Adj (Sum.inr w₁) (Sum.inr w₂) := by
        rw [htop, top_adj]; exact Sum.inr_injective.ne hne
      simp at hadj
  · cases x <;> cases y
    · exact ⟨Sum.inr (Classical.arbitrary W), by simp, by simp⟩
    · exact absurd (by simp) hnadj
    · exact absurd (by simp) hnadj
    · exact ⟨Sum.inl (Classical.arbitrary V), by simp, by simp⟩

/-- `K_{V, W}` with nonempty parts and at least one nontrivial part has diameter `2`. -/
theorem diam_completeBipartiteGraph_eq_two [Nonempty V] [Nonempty W]
    (h : Nontrivial V ∨ Nontrivial W) : (completeBipartiteGraph V W).diam = 2 :=
  diam_eq_two_iff_ediam_eq_two.mpr (ediam_completeBipartiteGraph_eq_two h)

/-- `K_{V, W}` with nonempty parts and at least one nontrivial part has $\chi_\mu = 2$. -/
theorem mutualVisibilityChromaticNumber_completeBipartiteGraph [Nonempty V] [Nonempty W]
    (h : Nontrivial V ∨ Nontrivial W) :
    (completeBipartiteGraph V W).mutualVisibilityChromaticNumber = 2 := by
  have hdiam := ediam_completeBipartiteGraph_eq_two h
  refine le_antisymm ?_
    (two_le_mutualVisibilityChromaticNumber_iff_ne_top.mpr (ediam_eq_two_iff.mp hdiam).1)
  calc
    (completeBipartiteGraph V W).mutualVisibilityChromaticNumber
        ≤ (completeBipartiteGraph V W).chromaticNumber :=
      mutualVisibilityChromaticNumber_le_chromaticNumber_of_ediam_eq_two hdiam
    _ = 2 := CompleteBipartiteGraph.chromaticNumber

/-- For `K_{V, W}` with nonempty parts and a nontrivial part, $\chi_\mu = \chi$. -/
theorem mutualVisibilityChromaticNumber_completeBipartiteGraph_eq_chromaticNumber
    [Nonempty V] [Nonempty W] (h : Nontrivial V ∨ Nontrivial W) :
    (completeBipartiteGraph V W).mutualVisibilityChromaticNumber =
      (completeBipartiteGraph V W).chromaticNumber := by
  rw [mutualVisibilityChromaticNumber_completeBipartiteGraph h,
    CompleteBipartiteGraph.chromaticNumber]

/-- Every finite `K_{r, s}` with `0 < r`, `0 < s`, `(r, s) ≠ (1, 1)` has $\chi_\mu = 2$. -/
theorem mutualVisibilityChromaticNumber_completeBipartiteGraph_fin {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hne : (r, s) ≠ (1, 1)) :
    (completeBipartiteGraph (Fin r) (Fin s)).mutualVisibilityChromaticNumber = 2 := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hnt : Nontrivial (Fin r) ∨ Nontrivial (Fin s) := by
    by_cases hr1 : r = 1
    · right; have hs1 : s ≠ 1 := fun h ↦ hne (Prod.ext hr1 h)
      exact Fin.nontrivial_iff_two_le.mpr (by omega)
    · left; exact Fin.nontrivial_iff_two_le.mpr (by omega)
  exact mutualVisibilityChromaticNumber_completeBipartiteGraph hnt

/-- Every finite `K_{r, s}` with `0 < r`, `0 < s`, `(r, s) ≠ (1, 1)` has $\chi_\mu = \chi$. -/
theorem mutualVisibilityChromaticNumber_completeBipartiteGraph_fin_eq_chromaticNumber {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hne : (r, s) ≠ (1, 1)) :
    (completeBipartiteGraph (Fin r) (Fin s)).mutualVisibilityChromaticNumber =
      (completeBipartiteGraph (Fin r) (Fin s)).chromaticNumber := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  rw [mutualVisibilityChromaticNumber_completeBipartiteGraph_fin hr hs hne,
    CompleteBipartiteGraph.chromaticNumber]

/-- Sharpness at `(1, 1)`: `K_{1, 1} = ⊤` has $\chi_\mu = 1$, $\chi = 2$, and `ediam = 1`. -/
theorem mutualVisibilityChromaticNumber_completeBipartiteGraph_fin_one_one :
    (completeBipartiteGraph (Fin 1) (Fin 1)).mutualVisibilityChromaticNumber = 1 ∧
      (completeBipartiteGraph (Fin 1) (Fin 1)).chromaticNumber = 2 ∧
      (completeBipartiteGraph (Fin 1) (Fin 1)).ediam = 1 := by
  have htop : completeBipartiteGraph (Fin 1) (Fin 1) = ⊤ := by
    ext x y
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp <;> omega
  have : Nontrivial (Fin 1 ⊕ Fin 1) := ⟨Sum.inl 0, Sum.inr 0, by simp⟩
  exact ⟨htop ▸ mutualVisibilityChromaticNumber_top,
    CompleteBipartiteGraph.chromaticNumber, htop ▸ ediam_top⟩

/-- **BPSY theorem (colorings).** When `G.ediam ≤ 2`, every `1`-improper coloring is a
mutual-visibility coloring. -/
theorem IsImproperColoring.isMutualVisibilityColoring_of_ediam_le_two (hdiam : G.ediam ≤ 2)
    {c : V → α} (hc : G.IsImproperColoring 1 c) : G.IsMutualVisibilityColoring c := fun a ↦ by
  rw [isMutualVisibilitySet_iff_of_ediam_le_two hdiam]
  intro u v hu hv hne hnadj
  obtain ⟨x, hx⟩ := ediam_le_two_iff.mp hdiam u v hne hnadj
  refine ⟨x, hx, fun hcx ↦ ?_⟩
  have hsub : ({u, v} : Set V) ⊆ G.monoNeighborSet c x := by
    rintro y (rfl | rfl)
    · exact mem_monoNeighborSet_iff.mpr ⟨hx.1.symm, hu.trans hcx.symm⟩
    · exact mem_monoNeighborSet_iff.mpr ⟨hx.2.symm, hv.trans hcx.symm⟩
  have hcard : 2 ≤ (G.monoNeighborSet c x).ncard := by
    rw [← Set.ncard_pair hne]; exact Set.ncard_le_ncard hsub (hc x).1
  have hle : (G.monoNeighborSet c x).ncard ≤ 1 := (hc x).2
  omega

/-- When `G.ediam ≤ 2`, `1`-improper `n`-colorability implies `n`-MV-colorability. -/
theorem ImproperColorable.mvColorable_of_ediam_le_two (hdiam : G.ediam ≤ 2) {n : ℕ}
    (hc : G.ImproperColorable 1 n) : G.MVColorable n :=
  let ⟨c, hc⟩ := hc; ⟨c, hc.isMutualVisibilityColoring_of_ediam_le_two hdiam⟩

/-- **BPSY upper bound (diameter $\le 2$).** `G.ediam ≤ 2` implies
`G.mutualVisibilityChromaticNumber ≤ G.improperChromaticNumber 1`. -/
theorem mutualVisibilityChromaticNumber_le_improperChromaticNumber_one_of_ediam_le_two
    (hdiam : G.ediam ≤ 2) :
    G.mutualVisibilityChromaticNumber ≤ G.improperChromaticNumber 1 :=
  le_iInf₂ fun _ hn ↦
    mutualVisibilityChromaticNumber_le_iff_mvColorable.mpr (hn.mvColorable_of_ediam_le_two hdiam)

/-- If `G.diam = 2`, then `G.mutualVisibilityChromaticNumber ≤ G.improperChromaticNumber 1`. -/
theorem mutualVisibilityChromaticNumber_le_improperChromaticNumber_one_of_diam_eq_two
    (hdiam : G.diam = 2) :
    G.mutualVisibilityChromaticNumber ≤ G.improperChromaticNumber 1 :=
  mutualVisibilityChromaticNumber_le_improperChromaticNumber_one_of_ediam_le_two
    (diam_eq_two_iff_ediam_eq_two.mp hdiam).le

/-- When `G.ediam ≤ 2` and $\chi_\mu(G) = \chi(G)$, we also have $\chi_1(G) = \chi(G)$. -/
theorem improperChromaticNumber_one_eq_of_mutualVisibilityChromaticNumber_eq
    (hdiam : G.ediam ≤ 2) (heq : G.mutualVisibilityChromaticNumber = G.chromaticNumber) :
    G.improperChromaticNumber 1 = G.chromaticNumber :=
  le_antisymm (G.improperChromaticNumber_le_chromaticNumber 1)
    (heq ▸ mutualVisibilityChromaticNumber_le_improperChromaticNumber_one_of_ediam_le_two hdiam)

end DiameterTwo

/-! ### Concrete `[Nontrivial]` witnesses and strict inequality on $C_5$ -/

section CycleFiveWitnesses

private lemma cycleGraph_five_ne_top : cycleGraph 5 ≠ ⊤ := by
  intro h
  have hadj : (cycleGraph 5).Adj (0 : Fin 5) 2 := by rw [h, top_adj]; decide
  revert hadj; decide

/-- The $5$-cycle `cycleGraph 5` has extended diameter `2`. -/
theorem ediam_cycleGraph_five : (cycleGraph 5).ediam = 2 := by
  rw [ediam_eq_two_iff]
  refine ⟨cycleGraph_five_ne_top, fun u v hne hnadj ↦ ?_⟩
  have h : ∀ u v : Fin 5, u ≠ v → ¬ (cycleGraph 5).Adj u v →
      ∃ x : Fin 5, (cycleGraph 5).Adj u x ∧ (cycleGraph 5).Adj v x := by decide
  obtain ⟨x, hux, hvx⟩ := h u v hne hnadj
  exact ⟨x, hux, hvx⟩

/-- The $5$-cycle `cycleGraph 5` has diameter `2`. -/
theorem diam_cycleGraph_five : (cycleGraph 5).diam = 2 :=
  diam_eq_two_iff_ediam_eq_two.mpr ediam_cycleGraph_five

private def cycleFiveColoring : Fin 5 → Fin 2 :=
  fun i ↦ if i = 0 ∨ i = 2 then 0 else 1

private lemma cycleFiveColoring_isImproper :
    (cycleGraph 5).IsImproperColoring 1 cycleFiveColoring := by
  rw [isImproperColoring_iff_ncard_le]
  intro v
  have hset : (cycleGraph 5).monoNeighborSet cycleFiveColoring v =
      ((Finset.univ.filter fun w : Fin 5 ↦
        (cycleGraph 5).Adj v w ∧ cycleFiveColoring w = cycleFiveColoring v : Finset (Fin 5)) :
        Set (Fin 5)) := by ext w; simp
  rw [hset, Set.ncard_coe_finset]
  clear hset; revert v; decide

/-- The $5$-cycle `cycleGraph 5` has mutual-visibility chromatic number `2` (strictly below
`chromaticNumber = 3`). -/
theorem mutualVisibilityChromaticNumber_cycleGraph_five :
    (cycleGraph 5).mutualVisibilityChromaticNumber = 2 :=
  le_antisymm
    (mutualVisibilityChromaticNumber_le_iff_mvColorable.mpr
      ⟨cycleFiveColoring,
        cycleFiveColoring_isImproper.isMutualVisibilityColoring_of_ediam_le_two
          ediam_cycleGraph_five.le⟩)
    (two_le_mutualVisibilityChromaticNumber_iff_ne_top.mpr cycleGraph_five_ne_top)

/-- The $5$-cycle `cycleGraph 5` has `1`-defective chromatic number `2`. -/
theorem improperChromaticNumber_one_cycleGraph_five :
    (cycleGraph 5).improperChromaticNumber 1 = 2 := by
  refine le_antisymm
    (improperChromaticNumber_le_iff_improperColorable.mpr
      ⟨cycleFiveColoring, cycleFiveColoring_isImproper⟩) ?_
  rw [← mutualVisibilityChromaticNumber_cycleGraph_five]
  exact mutualVisibilityChromaticNumber_le_improperChromaticNumber_one_of_ediam_le_two
    ediam_cycleGraph_five.le

/-- Positive `[Nontrivial]` witness: `{0, 2}` is a mutual-visibility set in `cycleGraph 5`. -/
theorem isMutualVisibilitySet_cycleGraph_five_pos :
    (cycleGraph 5).IsMutualVisibilitySet ({0, 2} : Set (Fin 5)) := by
  have hind : (cycleGraph 5).IsIndepSet ({0, 2} : Set (Fin 5)) := by
    intro u hu v hv hne
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact absurd rfl hne | decide
  exact hind.isMutualVisibilitySet_of_ediam_le_two ediam_cycleGraph_five.le

/-- Negative `[Nontrivial]` witness: `{0, 1, 2}` is not a mutual-visibility set in
`cycleGraph 5`. -/
theorem not_isMutualVisibilitySet_cycleGraph_five_neg :
    ¬ (cycleGraph 5).IsMutualVisibilitySet ({0, 1, 2} : Set (Fin 5)) := by
  rw [isMutualVisibilitySet_iff_of_ediam_le_two ediam_cycleGraph_five.le]
  intro h
  obtain ⟨x, hx, hxnot⟩ := h (u := 0) (v := 2) (by simp) (by simp) (by decide) (by decide)
  have huniq : ∀ y : Fin 5, (cycleGraph 5).Adj 0 y → (cycleGraph 5).Adj 2 y → y = 1 := by decide
  exact hxnot (by simp [huniq x hx.1 hx.2])

/-- Positive and negative `[Nontrivial]` witnesses for `IsDiamTwoMVTwoColoring` on
`cycleGraph 5`. -/
theorem exists_isDiamTwoMVTwoColoring_and_not_cycleGraph_five :
    (∃ φ : Fin 5 → Bool, (cycleGraph 5).IsDiamTwoMVTwoColoring φ) ∧
      ∃ φ : Fin 5 → Bool, ¬ (cycleGraph 5).IsDiamTwoMVTwoColoring φ := by
  refine ⟨(mvColorable_two_iff_exists_isDiamTwoMVTwoColoring ediam_cycleGraph_five.le).mp
      (mutualVisibilityChromaticNumber_le_iff_mvColorable.mp
        mutualVisibilityChromaticNumber_cycleGraph_five.le),
    fun _ ↦ false, fun h ↦ ?_⟩
  obtain ⟨_, _, hne⟩ := h (u := 0) (w := 2) (by decide) (by decide) rfl
  exact hne rfl

end CycleFiveWitnesses

end SimpleGraph
