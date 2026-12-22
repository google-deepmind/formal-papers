/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Cover.Basic

/-!
# Good Subsets of a Nice Graph

For a graph given by its finite edge set `E` and a set `J` of vertices we study the neighbourhoods
of vertices inside and outside `J` and the subsets `J` that are good for the covering argument.

In the last condition of `IsGood` we ask for a neighbour in `J` of every end of an isolated edge of
`G - J`, and we ask that `J` meets an edge ([Zhu2022] asks `J ≠ ∅` for a graph without isolated
vertices). The existence proof follows [Zhu2022, Lemma 3]: take a maximum independent set `J₀` with
the fewest isolated edges between `J₀` and its complement, then add a maximal independent set of the
union of the private neighbourhoods of size at least two.

## Main definitions

* `nJ E J v`, `nOut E J v`: the neighbours of `v` in `J` and outside `J`.
* `privN E J j`: the private neighbours of `j`, the vertices `i ∉ J` whose only neighbour in `J`
  is `j`.
* `bigOut E J j`: the neighbours outside `J` of `j` with at least two neighbours in `J`.
* `IsIndep E J`: `J` is an independent set.
* `Nice E`: the graph has no loops and no isolated edges.
* `IsGood E J`: `J` is a good subset.

## Main results

* `exists_isGood`: every nice graph with an edge has a good subset.
* `card_edgesJ1_lt`: removing the edges that meet a good subset leaves fewer edges.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Section 3
  (Definitions 7 and 8 and Lemma 3).
-/

public section

open Finset

namespace PaperLib.ZhuOneFive

variable {V : Type*} [DecidableEq V]

/-! ### 1. Neighbourhoods -/

/-- The neighbours in `J` of `v`. -/
@[expose] def nJ (E : Finset (Sym2 V)) (J : Finset V) (v : V) : Finset V :=
  J.filter fun j ↦ s(v, j) ∈ E

/-- The neighbours outside `J` of `v`. -/
@[expose] def nOut (E : Finset (Sym2 V)) (J : Finset V) (v : V) : Finset V :=
  (E.biUnion Sym2.toFinset).filter fun i ↦ i ∉ J ∧ s(v, i) ∈ E

/-- The private neighbours of `j`: neighbours `i ∉ J` of `j` whose only neighbour in `J` is `j`. -/
@[expose] def privN (E : Finset (Sym2 V)) (J : Finset V) (j : V) : Finset V :=
  (nOut E J j).filter fun i ↦ nJ E J i = {j}

/-- The neighbours outside `J` of `j` with at least two neighbours in `J`. -/
def bigOut (E : Finset (Sym2 V)) (J : Finset V) (j : V) : Finset V :=
  (nOut E J j).filter fun o ↦ 2 ≤ (nJ E J o).card

/-- `J` is an independent set. -/
@[expose] def IsIndep (E : Finset (Sym2 V)) (J : Finset V) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, s(a, b) ∉ E

/-- A graph is nice: it has no loops and no isolated edges. -/
@[expose] def Nice (E : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E, ¬ e.IsDiag) ∧ ∀ e ∈ E, ¬ IsIsolatedIn E e

/-- [Zhu2022, Definition 8]: `J` is a good subset. -/
structure IsGood (E : Finset (Sym2 V)) (J : Finset V) : Prop where
  /-- `J` meets an edge of `E`. -/
  touch : ∃ e ∈ E, ∃ w ∈ e, w ∈ J
  /-- (J1): the edges inside `J` form a matching. -/
  matching : ∀ e ∈ edgesJ4 E J, ∀ f ∈ edgesJ4 E J, e ≠ f → ∀ w ∈ e, w ∉ f
  /-- (J2): `G_{J,3}` has no isolated edge. -/
  no_iso : ∀ j ∈ J, ∀ i ∉ J, s(i, j) ∈ E → 2 ≤ (nJ E J i).card ∨ 2 ≤ (nOut E J j).card
  /-- (J3): every vertex of `J` has at most one private neighbour. -/
  priv : ∀ j ∈ J, (privN E J j).card ≤ 1
  /-- (J4): every edge inside `J` lies in a triangle through a vertex `i_e ∉ J`, its ends have no
  private neighbours, and `e ↦ i_e` is injective. -/
  tri : ∃ ie : Sym2 V → V, Set.InjOn ie (edgesJ4 E J) ∧ ∀ e ∈ edgesJ4 E J, ie e ∉ J ∧
    ∀ w ∈ e, s(ie e, w) ∈ E ∧ privN E J w = ∅
  /-- (J5): both ends of an isolated edge of `G - J` have a neighbour in `J`. -/
  cover₂ : ∀ e ∈ edgesJ2 E J, ∀ w ∈ e, (nJ E J w).Nonempty

variable {E : Finset (Sym2 V)} {J : Finset V}

theorem mem_nJ {v j : V} : j ∈ nJ E J v ↔ j ∈ J ∧ s(v, j) ∈ E := by simp [nJ]

theorem mem_nOut {v i : V} : i ∈ nOut E J v ↔ i ∉ J ∧ s(v, i) ∈ E := by
  simp only [nOut, mem_filter, mem_biUnion, Sym2.mem_toFinset, and_iff_right_iff_imp]
  exact fun h ↦ ⟨_, h.right, Sym2.mem_mk_right v i⟩

theorem mem_privN {j i : V} : i ∈ privN E J j ↔ i ∉ J ∧ s(j, i) ∈ E ∧ nJ E J i = {j} := by
  simp [privN, mem_nOut, and_assoc]

/-- The definition of `bigOut`, for files that do not see its body. -/
theorem bigOut_def (j : V) : bigOut E J j = (nOut E J j).filter fun o ↦ 2 ≤ (nJ E J o).card := by
  rfl

theorem mem_bigOut {j o : V} : o ∈ bigOut E J j ↔ o ∈ nOut E J j ∧ 2 ≤ (nJ E J o).card := by
  simp [bigOut]

omit [DecidableEq V] in
/-- If no edge of `E` is a loop, the ends of an edge `s(a, b)` are distinct. -/
theorem ne_of_forall_not_isDiag {a b : V} (hE : ∀ e ∈ E, ¬ e.IsDiag) (h : s(a, b) ∈ E) :
    a ≠ b := fun hab ↦
  hE _ h (by simp [hab])

omit [DecidableEq V] in
theorem Nice.ne {a b : V} (hE : Nice E) (h : s(a, b) ∈ E) : a ≠ b :=
  ne_of_forall_not_isDiag hE.left h

omit [DecidableEq V] in
/-- In a nice graph, every edge `s(a, b)` meets another edge at `a` or at `b`. -/
theorem Nice.exists_adj {a b : V} (hE : Nice E) (h : s(a, b) ∈ E) :
    (∃ z ≠ b, s(a, z) ∈ E) ∨ ∃ z ≠ a, s(b, z) ∈ E := by
  have h₂ := hE.right _ h
  simp only [IsIsolatedIn, not_forall, not_not] at h₂
  obtain ⟨f, hf, hfe, w, hw, hwf⟩ := h₂
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hwf
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact Or.inl ⟨z, fun hz ↦ hfe (by rw [hz]), hf⟩
  · exact Or.inr ⟨z, fun hz ↦ hfe (by rw [hz, Sym2.eq_swap]), hf⟩

/-! ### 2. Isolated Edges of `G_{J,3}` and the Swap -/

/-- The outer ends of the isolated edges of `G_{J,3}`. -/
private noncomputable def isoSet (E : Finset (Sym2 V)) (J : Finset V) : Finset V := by
  classical exact
    (E.biUnion Sym2.toFinset).filter fun i ↦ i ∉ J ∧ ∃ j, nJ E J i = {j} ∧ nOut E J j = {i}

private theorem mem_isoSet {i : V} :
    i ∈ isoSet E J ↔ i ∉ J ∧ ∃ j, nJ E J i = {j} ∧ nOut E J j = {i} := by
  simp only [isoSet, mem_filter, mem_biUnion, Sym2.mem_toFinset, and_iff_right_iff_imp]
  rintro ⟨-, j, hj, -⟩
  have hji : j ∈ nJ E J i := hj ▸ mem_singleton_self j
  exact ⟨_, (mem_nJ.mp hji).right, Sym2.mem_mk_left i j⟩

private theorem isoSet_subset : isoSet E J ⊆ E.biUnion Sym2.toFinset := by
  classical
  unfold isoSet
  exact filter_subset _ _

/-- Adding a vertex with no neighbour in an independent set keeps it independent. -/
private theorem isIndep_insert (hE : Nice E) (hJ : IsIndep E J) {x : V}
    (hx : ∀ y ∈ J, s(x, y) ∉ E) : IsIndep E (insert x J) := by
  intro a ha b hb h
  rw [mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact hE.ne h rfl
  · exact hx b hb h
  · exact hx a ha (by rwa [Sym2.eq_swap])
  · exact hJ a ha b hb h

private theorem isIndep_erase (hJ : IsIndep E J) (j : V) : IsIndep E (J.erase j) :=
  fun a ha b hb ↦ hJ a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)

private theorem isIndep_swap (hE : Nice E) (hJ : IsIndep E J) {i j : V} (hij : nJ E J i = {j}) :
    IsIndep E (insert i (J.erase j)) :=
  isIndep_insert hE (isIndep_erase hJ j) fun b hb h ↦ by
    have : b ∈ nJ E J i := mem_nJ.mpr ⟨(mem_erase.mp hb).right, h⟩
    rw [hij, mem_singleton] at this
    exact (mem_erase.mp hb).left this

/-- Swapping the ends of an isolated edge of `G_{J,3}` removes it and creates no new one. -/
private theorem isoSet_swap_subset (hE : Nice E) (hJ : IsIndep E J) {i j : V} (hi : i ∉ J)
    (hj : j ∈ J) (hij : nJ E J i = {j}) (hji : nOut E J j = {i}) :
    isoSet E (insert i (J.erase j)) ⊆ (isoSet E J).erase i := by
  have hsij : s(i, j) ∈ E := (mem_nJ.mp (hij ▸ mem_singleton_self j)).right
  have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
  intro x hx
  obtain ⟨hxJ', y, hy, hyx⟩ := mem_isoSet.mp hx
  have hxi : x ≠ i := fun h ↦ hxJ' (h ▸ mem_insert_self _ _)
  refine mem_erase.mpr ⟨hxi, ?_⟩
  have hyJ' : y ∈ insert i (J.erase j) := (mem_nJ.mp (hy ▸ mem_singleton_self y)).left
  have hxy : s(x, y) ∈ E := (mem_nJ.mp (hy ▸ mem_singleton_self y)).right
  by_cases hxj : x = j
  · subst hxj
    -- the edge `s(i, x)` would be an isolated edge of `G`
    have hyi : y = i := by
      have : i ∈ nJ E (insert i (J.erase x)) x :=
        mem_nJ.mpr ⟨mem_insert_self _ _, by rwa [Sym2.eq_swap]⟩
      rw [hy, mem_singleton] at this; exact this.symm
    subst hyi
    rcases hE.exists_adj hsij with ⟨z, hz, hiz⟩ | ⟨z, hz, hxz⟩
    · by_cases hzJ : z ∈ J
      · have : z ∈ nJ E J y := mem_nJ.mpr ⟨hzJ, hiz⟩
        rw [hij, mem_singleton] at this; exact absurd this hz
      · have hzy : z ≠ y := hE.ne hiz ∘ Eq.symm
        have : z ∈ nOut E (insert y (J.erase x)) y := mem_nOut.mpr
          ⟨by simp [hzy, hzJ], hiz⟩
        rw [hyx, mem_singleton] at this; exact absurd this hz
    · by_cases hzJ : z ∈ J
      · exact (hJ x hj z hzJ hxz).elim
      · have : z ∈ nOut E J x := mem_nOut.mpr ⟨hzJ, hxz⟩
        rw [hji, mem_singleton] at this; exact absurd this hz
  have hxJ : x ∉ J := fun h ↦ hxJ' (mem_insert_of_mem (mem_erase.mpr ⟨hxj, h⟩))
  have hyi : y ≠ i := by
    rintro rfl
    have : j ∈ nOut E (insert y (J.erase j)) y :=
      mem_nOut.mpr ⟨by simp [hne.symm], hsij⟩
    rw [hyx, mem_singleton] at this; exact hxj this.symm
  have hyJ : y ∈ J := by
    rcases mem_insert.mp hyJ' with h | h
    · exact absurd h hyi
    · exact (mem_erase.mp h).right
  have hyj : y ≠ j := by
    rintro rfl
    have : x ∈ nOut E J y := mem_nOut.mpr ⟨hxJ, by rwa [Sym2.eq_swap]⟩
    rw [hji, mem_singleton] at this; exact hxi this
  refine mem_isoSet.mpr ⟨hxJ, y, ?_, ?_⟩
  · ext z
    simp only [mem_nJ, mem_singleton]
    constructor
    · rintro ⟨hzJ, hxz⟩
      by_cases hzj : z = j
      · subst hzj
        have : x ∈ nOut E J z := mem_nOut.mpr ⟨hxJ, by rwa [Sym2.eq_swap]⟩
        rw [hji, mem_singleton] at this; exact absurd this hxi
      · have : z ∈ nJ E (insert i (J.erase j)) x :=
          mem_nJ.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hzj, hzJ⟩), hxz⟩
        rwa [hy, mem_singleton] at this
    · rintro rfl; exact ⟨hyJ, hxy⟩
  · ext z
    simp only [mem_nOut, mem_singleton]
    constructor
    · rintro ⟨hzJ, hyz⟩
      have hzi : z ≠ i := by
        rintro rfl
        have : y ∈ nJ E J z := mem_nJ.mpr ⟨hyJ, by rwa [Sym2.eq_swap]⟩
        rw [hij, mem_singleton] at this; exact hyj this
      have : z ∈ nOut E (insert i (J.erase j)) y :=
        mem_nOut.mpr ⟨by simp [hzi, hzJ], hyz⟩
      rwa [hyx, mem_singleton] at this
    · rintro rfl; exact ⟨hxJ, by rwa [Sym2.eq_swap]⟩

private theorem mem_isoSet_of {i j : V} (hi : i ∉ J) (hij : nJ E J i = {j})
    (hji : nOut E J j = {i}) :
    i ∈ isoSet E J := mem_isoSet.mpr ⟨hi, j, hij, hji⟩

@[gcongr]
theorem nJ_mono {J₀ : Finset V} (h : J₀ ⊆ J) (v : V) : nJ E J₀ v ⊆ nJ E J v :=
  fun _ hj ↦ mem_nJ.mpr ⟨h (mem_nJ.mp hj).left, (mem_nJ.mp hj).right⟩

/-! ### 3. A Maximum Independent Set with Fewest Isolated Edges -/

private theorem exists_maxIndep_minIso (E : Finset (Sym2 V)) :
    ∃ J₀ ⊆ E.biUnion Sym2.toFinset, IsIndep E J₀ ∧
      (∀ J ⊆ E.biUnion Sym2.toFinset, IsIndep E J → J.card ≤ J₀.card) ∧
      ∀ J ⊆ E.biUnion Sym2.toFinset, IsIndep E J → J.card = J₀.card →
        (isoSet E J₀).card ≤ (isoSet E J).card := by
  classical
  set Ind := (E.biUnion Sym2.toFinset).powerset.filter (IsIndep E)
  have hne : Ind.Nonempty := ⟨∅, by simp [Ind, IsIndep]⟩
  obtain ⟨J₁, hJ₁, hmax⟩ := Ind.exists_max_image card hne
  set Ind' := Ind.filter fun J ↦ J.card = J₁.card
  obtain ⟨J₀, hJ₀, hmin⟩ :=
    Ind'.exists_min_image (fun J ↦ (isoSet E J).card) ⟨J₁, by simp [Ind', hJ₁]⟩
  simp only [Ind', Ind, mem_filter, mem_powerset] at hJ₀ hmin hmax hJ₁
  exact ⟨J₀, hJ₀.left.left, hJ₀.left.right, fun J hJW hJ ↦ hJ₀.right ▸ hmax J ⟨hJW, hJ⟩,
    fun J hJW hJ hc ↦ hmin J ⟨⟨hJW, hJ⟩, hc.trans hJ₀.right⟩⟩

/-- Both ends of an edge are vertices of the graph. -/
private theorem ends_mem_vertices {a b : V} (h : s(a, b) ∈ E) :
    a ∈ E.biUnion Sym2.toFinset ∧ b ∈ E.biUnion Sym2.toFinset :=
  ⟨mem_biUnion.mpr ⟨_, h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩,
    mem_biUnion.mpr ⟨_, h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩⟩

/-- (P1) in the proof of [Zhu2022, Lemma 3]: for a maximum independent set `J₀`, every vertex
outside `J₀` has a neighbour in `J₀`. -/
private theorem nJ_nonempty_of_maxIndep (hE : Nice E) {J₀ : Finset V}
    (hJ₀W : J₀ ⊆ E.biUnion Sym2.toFinset) (hJ₀ : IsIndep E J₀)
    (hmax : ∀ J ⊆ E.biUnion Sym2.toFinset, IsIndep E J → J.card ≤ J₀.card) :
    ∀ v ∈ E.biUnion Sym2.toFinset, v ∉ J₀ → (nJ E J₀ v).Nonempty := by
  intro v hvW hv
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hind : IsIndep E (insert v J₀) := isIndep_insert hE hJ₀ fun b hb hab ↦ by
    have : b ∈ nJ E J₀ v := mem_nJ.mpr ⟨hb, hab⟩
    rw [h] at this; simp at this
  have := hmax _ (insert_subset hvW hJ₀W) hind
  rw [card_insert_of_notMem hv] at this; omega

/-- (P2) in the proof of [Zhu2022, Lemma 3]: a maximum independent set `J₀` with fewest
isolated edges in `G_{J₀,3}` has none. -/
private theorem isoSet_eq_empty_of_minIso (hE : Nice E) {J₀ : Finset V}
    (hJ₀W : J₀ ⊆ E.biUnion Sym2.toFinset) (hJ₀ : IsIndep E J₀)
    (hmin : ∀ J ⊆ E.biUnion Sym2.toFinset, IsIndep E J → J.card = J₀.card →
      (isoSet E J₀).card ≤ (isoSet E J).card) :
    isoSet E J₀ = ∅ := by
  by_contra h
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp h
  obtain ⟨hiJ, j, hij, hji⟩ := mem_isoSet.mp hi
  have hj : j ∈ J₀ := (mem_nJ.mp (hij ▸ mem_singleton_self j)).left
  have hind := isIndep_swap hE hJ₀ hij
  have hcard : (insert i (J₀.erase j)).card = J₀.card := by
    rw [card_insert_of_notMem (fun h ↦ hiJ (mem_erase.mp h).right), card_erase_of_mem hj]
    have := card_pos.mpr ⟨j, hj⟩; omega
  have h₁ := hmin _
    (insert_subset (isoSet_subset hi) ((erase_subset _ _).trans hJ₀W)) hind hcard
  have h₂ := card_le_card (isoSet_swap_subset hE hJ₀ hiJ hj hij hji)
  rw [card_erase_of_mem hi] at h₂
  have := card_pos.mpr ⟨i, hi⟩; omega

/-- (P3) in the proof of [Zhu2022, Lemma 3]: for a maximum independent set `J₀`, the private
neighbourhoods are cliques. -/
private theorem privN_clique_of_maxIndep (hE : Nice E) {J₀ : Finset V}
    (hJ₀W : J₀ ⊆ E.biUnion Sym2.toFinset) (hJ₀ : IsIndep E J₀)
    (hmax : ∀ J ⊆ E.biUnion Sym2.toFinset, IsIndep E J → J.card ≤ J₀.card) :
    ∀ j ∈ J₀, ∀ a ∈ privN E J₀ j, ∀ b ∈ privN E J₀ j, a ≠ b → s(a, b) ∈ E := by
  have hW : ∀ {a b : V}, s(a, b) ∈ E →
      a ∈ E.biUnion Sym2.toFinset ∧ b ∈ E.biUnion Sym2.toFinset := ends_mem_vertices
  intro j hj a ha b hb hab
  by_contra h
  obtain ⟨haJ, -, haj⟩ := mem_privN.mp ha
  obtain ⟨hbJ, -, hbj⟩ := mem_privN.mp hb
  have key : ∀ x, nJ E J₀ x = {j} → ∀ y ∈ J₀.erase j, s(x, y) ∉ E := fun x hx y hy hxy ↦ by
    have : y ∈ nJ E J₀ x := mem_nJ.mpr ⟨(mem_erase.mp hy).right, hxy⟩
    rw [hx, mem_singleton] at this; exact (mem_erase.mp hy).left this
  have hind : IsIndep E (insert a (insert b (J₀.erase j))) :=
    isIndep_insert hE (isIndep_insert hE (isIndep_erase hJ₀ j) (key _ hbj)) fun y hy hxy ↦ by
      rcases mem_insert.mp hy with rfl | hy
      · exact h hxy
      · exact key _ haj y hy hxy
  have := hmax _ (insert_subset (hW (mem_privN.mp ha).right.left).right
    (insert_subset (hW (mem_privN.mp hb).right.left).right ((erase_subset _ _).trans hJ₀W))) hind
  rw [card_insert_of_notMem (by simp [hab, haJ]), card_insert_of_notMem (by simp [hbJ]),
    card_erase_of_mem hj] at this
  have := card_pos.mpr ⟨j, hj⟩; omega

/-- (J2) in the proof of [Zhu2022, Lemma 3]: adding a maximal independent set `S` of the large
private neighbourhoods to `J₀` leaves `G_{J,3}` without isolated edges. -/
private theorem no_iso_union {J₀ S D : Finset V}
    (hP1 : ∀ v ∈ E.biUnion Sym2.toFinset, v ∉ J₀ → (nJ E J₀ v).Nonempty) (hP2 : isoSet E J₀ = ∅)
    (mem_D : ∀ {i}, i ∈ D ↔ ∃ j ∈ J₀, i ∈ privN E J₀ j ∧ 2 ≤ (privN E J₀ j).card)
    (hSD : S ⊆ D) (hSmax' : ∀ d ∈ D, d ∉ S → ∃ t ∈ S, s(d, t) ∈ E)
    (hSJ₀ : ∀ i ∈ S, i ∉ J₀)
    (hDown : ∀ i ∈ D, ∀ j ∈ J₀, s(i, j) ∈ E → i ∈ privN E J₀ j ∧ 2 ≤ (privN E J₀ j).card) :
    ∀ j ∈ J₀ ∪ S, ∀ i ∉ J₀ ∪ S, s(i, j) ∈ E →
      2 ≤ (nJ E (J₀ ∪ S) i).card ∨ 2 ≤ (nOut E (J₀ ∪ S) j).card := by
  have hW : ∀ {a b : V}, s(a, b) ∈ E →
      a ∈ E.biUnion Sym2.toFinset ∧ b ∈ E.biUnion Sym2.toFinset := ends_mem_vertices
  have hJ₀J : J₀ ⊆ J₀ ∪ S := subset_union_left
  set J := J₀ ∪ S
  intro j hj i hi hij
  have hiJ₀ : i ∉ J₀ := fun h ↦ hi (hJ₀J h)
  have two : ∀ {T : Finset V} {a b : V}, a ∈ T → b ∈ T → a ≠ b → 2 ≤ T.card :=
    fun ha hb hab ↦ one_lt_card.mpr ⟨_, ha, _, hb, hab⟩
  rcases mem_union.mp hj with hj | hj
  · by_contra hc
    push Not at hc
    obtain ⟨hc₁, hc₂⟩ := hc
    have hiprv : nJ E J₀ i = {j} := by
      refine Subset.antisymm (fun k hk ↦ ?_) (singleton_subset_iff.mpr (mem_nJ.mpr ⟨hj, hij⟩))
      by_contra hkj
      exact absurd (two (nJ_mono hJ₀J i hk) (mem_nJ.mpr ⟨hJ₀J hj, hij⟩)
        (by simpa using hkj)) (by omega)
    have hiout : i ∈ nOut E J₀ j := mem_nOut.mpr ⟨hiJ₀, by rwa [Sym2.eq_swap]⟩
    have hneq : nOut E J₀ j ≠ {i} := fun h ↦ by
      have := mem_isoSet_of hiJ₀ hiprv h; rw [hP2] at this; simp at this
    obtain ⟨i₂, hi₂, hi₂i⟩ : ∃ i₂ ∈ nOut E J₀ j, i₂ ≠ i := by
      by_contra h; push Not at h
      exact hneq (eq_singleton_iff_unique_mem.mpr ⟨hiout, h⟩)
    obtain ⟨hi₂J₀, hji₂⟩ := mem_nOut.mp hi₂
    by_cases hi₂S : i₂ ∈ S
    · have hc2 := (hDown i₂ (hSD hi₂S) j hj (by rwa [Sym2.eq_swap])).right
      have hiD : i ∈ D := mem_D.mpr ⟨j, hj, mem_privN.mpr ⟨hiJ₀, by rwa [Sym2.eq_swap],
        hiprv⟩, hc2⟩
      obtain ⟨t, ht, hit⟩ := hSmax' i hiD fun h ↦ hi (subset_union_right h)
      exact absurd (two (T := nJ E J i) (mem_nJ.mpr ⟨subset_union_right ht, hit⟩)
        (mem_nJ.mpr ⟨hJ₀J hj, hij⟩)
        fun h ↦ hSJ₀ t ht (h ▸ hj)) (by omega)
    · have : i₂ ∈ nOut E J j := mem_nOut.mpr ⟨by simp [hi₂J₀, hi₂S, J], hji₂⟩
      exact absurd (two this (mem_nOut.mpr ⟨hi, by rwa [Sym2.eq_swap]⟩) hi₂i) (by omega)
  · left
    obtain ⟨k, hk⟩ := hP1 i (hW hij).left hiJ₀
    exact two (nJ_mono hJ₀J i hk) (mem_nJ.mpr ⟨subset_union_right hj, hij⟩)
      fun h ↦ hSJ₀ j hj (h ▸ (mem_nJ.mp hk).left)

/-- (J4) in the proof of [Zhu2022, Lemma 3]: each edge `s(t, j)` inside `J = J₀ ∪ S` gets a
second private neighbour of `j` as its triangle vertex. -/
private theorem tri_union {J₀ S : Finset V} (hne : E.Nonempty) (hSJ₀ : ∀ i ∈ S, i ∉ J₀)
    (hP3 : ∀ j ∈ J₀, ∀ a ∈ privN E J₀ j, ∀ b ∈ privN E J₀ j, a ≠ b → s(a, b) ∈ E)
    (hS1 : ∀ j ∈ J₀, ∀ a ∈ S, ∀ b ∈ S, a ∈ privN E J₀ j → b ∈ privN E J₀ j → a = b)
    (hH : ∀ j i, i ∈ privN E (J₀ ∪ S) j →
      j ∈ J₀ ∧ i ∈ privN E J₀ j ∧ (privN E J₀ j).card ≤ 1)
    (hE4 : ∀ e ∈ edgesJ4 E (J₀ ∪ S), ∃ t ∈ S, ∃ j ∈ J₀, t ∈ privN E J₀ j ∧
      2 ≤ (privN E J₀ j).card ∧ e = s(t, j))
    (hmatch : ∀ e ∈ edgesJ4 E (J₀ ∪ S), ∀ f ∈ edgesJ4 E (J₀ ∪ S), e ≠ f → ∀ w ∈ e, w ∉ f) :
    ∃ ie : Sym2 V → V, Set.InjOn ie (edgesJ4 E (J₀ ∪ S)) ∧ ∀ e ∈ edgesJ4 E (J₀ ∪ S),
      ie e ∉ J₀ ∪ S ∧ ∀ w ∈ e, s(ie e, w) ∈ E ∧ privN E (J₀ ∪ S) w = ∅ := by
  set J := J₀ ∪ S
  have hex : ∀ e ∈ edgesJ4 E J, ∃ t, t ∉ J ∧ (∀ w ∈ e, s(t, w) ∈ E) ∧
      ∃ w ∈ e, w ∈ J₀ ∧ nJ E J₀ t = {w} := by
    intro e he
    obtain ⟨s₀, hs₀, j, hj, hs₀j, hc, rfl⟩ := hE4 e he
    obtain ⟨t, ht, hts⟩ := exists_mem_ne (by omega : 1 < (privN E J₀ j).card) s₀
    obtain ⟨htJ₀, hjt, htj⟩ := mem_privN.mp ht
    refine ⟨t, ?_, ?_, j, Sym2.mem_mk_right _ _, hj, htj⟩
    · rw [mem_union, not_or]
      exact ⟨htJ₀, fun htS ↦ hts (hS1 j hj t htS s₀ hs₀ ht hs₀j)⟩
    · intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hP3 j hj t ht w hs₀j hts
      · rwa [Sym2.eq_swap]
  have : Nonempty V := ⟨(Quot.out hne.choose).fst⟩
  choose! ie hie using hex
  refine ⟨ie, fun e he f hf hef ↦ ?_, fun e he ↦ ⟨(hie e he).left, fun w hw ↦
    ⟨(hie e he).right.left w hw, ?_⟩⟩⟩
  · obtain ⟨-, -, w, hw, -, hwt⟩ := hie e he
    obtain ⟨-, -, w', hw', -, hwt'⟩ := hie f hf
    rw [hef, hwt'] at hwt
    have hww : w' = w := singleton_injective hwt
    subst hww
    by_contra hne'
    exact hmatch e he f hf hne' w' hw hw'
  · obtain ⟨s₀, hs₀, j, hj, -, hc, rfl⟩ := hE4 e he
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨hwJ₀, -, hc'⟩ := hH w i hi
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hSJ₀ w hs₀ hwJ₀
    · omega

/-- (H) in the proof of [Zhu2022, Lemma 3]: a private neighbour for `J = J₀ ∪ S` is a private
neighbour for `J₀`, of a vertex whose private neighbourhood for `J₀` has at most one element. -/
private theorem privN_union_sub {J₀ S D : Finset V}
    (hP1 : ∀ v ∈ E.biUnion Sym2.toFinset, v ∉ J₀ → (nJ E J₀ v).Nonempty)
    (mem_D : ∀ {i}, i ∈ D ↔ ∃ j ∈ J₀, i ∈ privN E J₀ j ∧ 2 ≤ (privN E J₀ j).card)
    (hSmax' : ∀ d ∈ D, d ∉ S → ∃ t ∈ S, s(d, t) ∈ E) (hSJ₀ : ∀ i ∈ S, i ∉ J₀) :
    ∀ j i, i ∈ privN E (J₀ ∪ S) j →
      j ∈ J₀ ∧ i ∈ privN E J₀ j ∧ (privN E J₀ j).card ≤ 1 := by
  have hW : ∀ {a b : V}, s(a, b) ∈ E →
      a ∈ E.biUnion Sym2.toFinset ∧ b ∈ E.biUnion Sym2.toFinset := ends_mem_vertices
  have hJ₀J : J₀ ⊆ J₀ ∪ S := subset_union_left
  set J := J₀ ∪ S
  intro j i hi
  obtain ⟨hiJ, hji, hij⟩ := mem_privN.mp hi
  have hiJ₀ : i ∉ J₀ := fun h ↦ hiJ (hJ₀J h)
  obtain ⟨k, hk⟩ := hP1 i (hW hji).right hiJ₀
  have hkj : k = j := by
    have := nJ_mono hJ₀J i hk; rwa [hij, mem_singleton] at this
  subst hkj
  have hkJ₀ := (mem_nJ.mp hk).left
  have hij₀ : nJ E J₀ i = {k} :=
    Subset.antisymm (hij ▸ nJ_mono hJ₀J i) (singleton_subset_iff.mpr hk)
  have hpriv : i ∈ privN E J₀ k := mem_privN.mpr ⟨hiJ₀, hji, hij₀⟩
  refine ⟨hkJ₀, hpriv, ?_⟩
  by_contra hc
  push Not at hc
  have hiD : i ∈ D := mem_D.mpr ⟨k, hkJ₀, hpriv, hc⟩
  obtain ⟨t, ht, hit⟩ := hSmax' i hiD fun h ↦ hiJ (subset_union_right h)
  have : t ∈ nJ E J i := mem_nJ.mpr ⟨subset_union_right ht, hit⟩
  rw [hij, mem_singleton] at this
  exact hSJ₀ t ht (this ▸ hkJ₀)

/-- [Zhu2022, Lemma 3]: a nice graph with an edge has a good subset. -/
theorem exists_isGood (hE : Nice E) (hne : E.Nonempty) : ∃ J, IsGood E J := by
  classical
  obtain ⟨J₀, hJ₀W, hJ₀, hmax, hmin⟩ := exists_maxIndep_minIso E
  have hW : ∀ {a b : V}, s(a, b) ∈ E →
      a ∈ E.biUnion Sym2.toFinset ∧ b ∈ E.biUnion Sym2.toFinset := ends_mem_vertices
  have hP1 := nJ_nonempty_of_maxIndep hE hJ₀W hJ₀ hmax
  have hP2 := isoSet_eq_empty_of_minIso hE hJ₀W hJ₀ hmin
  have hP3 := privN_clique_of_maxIndep hE hJ₀W hJ₀ hmax
  -- the union `D` of the private neighbourhoods of size at least two
  set D : Finset V := (E.biUnion Sym2.toFinset).filter fun i ↦
    ∃ j ∈ J₀, i ∈ privN E J₀ j ∧ 2 ≤ (privN E J₀ j).card
  have mem_D : ∀ {i}, i ∈ D ↔ ∃ j ∈ J₀, i ∈ privN E J₀ j ∧ 2 ≤ (privN E J₀ j).card := by
    intro i
    simp only [D, mem_filter, and_iff_right_iff_imp]
    rintro ⟨j, -, hi, -⟩
    exact (hW (mem_privN.mp hi).right.left).right
  -- a maximal independent subset `S` of `D`
  obtain ⟨S, hS, hSmax⟩ := ((D.powerset).filter (IsIndep E)).exists_max_image card
    ⟨∅, by simp [IsIndep]⟩
  simp only [mem_filter, mem_powerset] at hS hSmax
  obtain ⟨hSD, hSi⟩ := hS
  have hSmax' : ∀ d ∈ D, d ∉ S → ∃ t ∈ S, s(d, t) ∈ E := by
    intro d hd hdS
    by_contra h
    push Not at h
    have hind : IsIndep E (insert d S) := isIndep_insert hE hSi h
    have := hSmax _ ⟨insert_subset hd hSD, hind⟩
    rw [card_insert_of_notMem hdS] at this; omega
  have hDJ₀ : ∀ i ∈ D, i ∉ J₀ := fun i hi ↦ by
    obtain ⟨j, -, hij, -⟩ := mem_D.mp hi; exact (mem_privN.mp hij).left
  have hSJ₀ : ∀ i ∈ S, i ∉ J₀ := fun i hi ↦ hDJ₀ i (hSD hi)
  -- (S1) at most one vertex of `S` in each private neighbourhood
  have hS1 : ∀ j ∈ J₀, ∀ a ∈ S, ∀ b ∈ S, a ∈ privN E J₀ j → b ∈ privN E J₀ j → a = b := by
    intro j hj a ha b hb haj hbj
    by_contra hab
    exact hSi a ha b hb (hP3 j hj a haj b hbj hab)
  -- the private owner of a vertex of `D` is its only neighbour in `J₀`
  have hDown : ∀ i ∈ D, ∀ j ∈ J₀, s(i, j) ∈ E →
      i ∈ privN E J₀ j ∧ 2 ≤ (privN E J₀ j).card := by
    intro i hi j hj hij
    obtain ⟨j', hj', hij', hc⟩ := mem_D.mp hi
    obtain ⟨-, -, h'⟩ := mem_privN.mp hij'
    have : j ∈ nJ E J₀ i := mem_nJ.mpr ⟨hj, hij⟩
    rw [h', mem_singleton] at this
    exact this ▸ ⟨hij', hc⟩
  set J := J₀ ∪ S with hJdef
  have hJ₀J : J₀ ⊆ J := subset_union_left
  have hnJ : ∀ v ∈ E.biUnion Sym2.toFinset, v ∉ J → (nJ E J v).Nonempty := fun v hvW hv ↦
    (hP1 v hvW fun h ↦ hv (hJ₀J h)).mono (nJ_mono hJ₀J v)
  -- (H) private neighbours for `J` are private for `J₀`, with a small owner set
  have hH := privN_union_sub hP1 mem_D hSmax' hSJ₀
  -- the edges inside `J`
  have hE4 : ∀ e ∈ edgesJ4 E J, ∃ t ∈ S, ∃ j ∈ J₀, t ∈ privN E J₀ j ∧
      2 ≤ (privN E J₀ j).card ∧ e = s(t, j) := by
    intro e he
    obtain ⟨heE, hin⟩ := mem_edgesJ4.mp he
    induction e using Sym2.ind with
    | mk a b =>
    have ha := hin a (Sym2.mem_mk_left a b)
    have hb := hin b (Sym2.mem_mk_right a b)
    rw [mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hJ₀ a ha b hb heE).elim
    · obtain ⟨h₁, h₂⟩ := hDown b (hSD hb) a ha (by rwa [Sym2.eq_swap])
      exact ⟨b, hb, a, ha, h₁, h₂, Sym2.eq_swap⟩
    · obtain ⟨h₁, h₂⟩ := hDown a (hSD ha) b hb heE
      exact ⟨a, ha, b, hb, h₁, h₂, rfl⟩
    · exact (hSi a ha b hb heE).elim
  have hmatch : ∀ e ∈ edgesJ4 E J, ∀ f ∈ edgesJ4 E J, e ≠ f → ∀ w ∈ e, w ∉ f := by
    intro e he f hf hef w hwe hwf
    obtain ⟨t, ht, j, hj, htj, -, rfl⟩ := hE4 e he
    obtain ⟨t', ht', j', hj', htj', -, rfl⟩ := hE4 f hf
    apply hef
    rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> rcases Sym2.mem_iff.mp hwf with h | h
    · rw [h]
      have : j = j' := by
        have h₁ := (mem_privN.mp htj).right.right
        have h₂ : j' ∈ nJ E J₀ w := mem_nJ.mpr ⟨hj', h ▸ by
          rw [Sym2.eq_swap]; exact (mem_privN.mp htj').right.left⟩
        rw [h₁, mem_singleton] at h₂; exact h₂.symm
      rw [this]
    · exact (hSJ₀ w ht (h ▸ hj')).elim
    · exact (hSJ₀ t' ht' (h ▸ hj)).elim
    · subst h
      rw [hS1 w hj t ht t' ht' htj htj']
  refine ⟨J, ?_, hmatch, ?_, ?_, ?_, ?_⟩
  · -- `J` meets an edge
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | mk a b =>
    by_cases ha : a ∈ J₀
    · exact ⟨_, he, a, Sym2.mem_mk_left a b, hJ₀J ha⟩
    · obtain ⟨k, hk⟩ := hP1 a (hW he).left ha
      exact ⟨_, (mem_nJ.mp hk).right, k, Sym2.mem_mk_right a k, hJ₀J (mem_nJ.mp hk).left⟩
  · exact no_iso_union hP1 hP2 mem_D hSD hSmax' hSJ₀ hDown
  · -- (J3)
    intro j _
    by_cases h : privN E J j = ∅
    · simp [h]
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp h
    obtain ⟨-, -, hc⟩ := hH j i hi
    exact (card_le_card fun x hx ↦ (hH j x hx).right.left).trans hc
  · exact tri_union hne hSJ₀ hP3 hS1 hH hE4 hmatch
  · -- (J5)
    intro e he w hw
    exact hnJ w (mem_biUnion.mpr ⟨e, (mem_outEdges.mp (mem_edgesJ2.mp he).left).left,
      Sym2.mem_toFinset.mpr hw⟩) ((mem_outEdges.mp (mem_edgesJ2.mp he).left).right w hw)

/-! ### 4. Removing the Edges Outside a Good Subset -/

omit [DecidableEq V] in
/-- Removing the edges outside a subset `J` keeps a nice graph nice. -/
theorem Nice.edgesJ1 (hE : Nice E) (J : Finset V) : Nice (edgesJ1 E J) := by
  refine ⟨fun e he ↦ hE.left e (edgesJ1_subset he), fun e he hiso ↦ ?_⟩
  obtain ⟨heo, hni⟩ := mem_edgesJ1.mp he
  simp only [IsIsolatedIn, not_forall, not_not] at hni
  obtain ⟨f, hf, hfe, w, hw, hwf⟩ := hni
  refine hiso f (mem_edgesJ1.mpr ⟨hf, fun hfi ↦ hfi e heo (Ne.symm hfe) w hwf hw⟩) hfe w hw hwf

/-- Removing the edges that meet a good subset strictly decreases the number of edges. -/
theorem card_edgesJ1_lt (hJ : IsGood E J) : (edgesJ1 E J).card < E.card := by
  obtain ⟨e, he, w, hw, hwJ⟩ := hJ.touch
  refine card_lt_card ⟨edgesJ1_subset, fun h ↦ ?_⟩
  exact (mem_outEdges.mp (mem_edgesJ1.mp (h he)).left).right w hw hwJ

end PaperLib.ZhuOneFive
