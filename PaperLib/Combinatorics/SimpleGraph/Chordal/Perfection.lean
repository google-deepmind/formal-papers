module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Berge Perfection of Chordal Graphs and Concrete Separation Witnesses

This module proves the simplicial degree bound, the finite chromatic-clique equality, and
unconditional Berge perfection of chordal simple graphs on arbitrary vertex types, together with
concrete separation witnesses (`diamondGraph`, `cycleGraph 4`, and `cycleGraph 5`):

1. **Berge perfection & simplicial degree bound (`thm:sg_chordal_perfection`)**:
   - Simplicial clique-number degree bounds
     `SimpleGraph.IsChordal.exists_isSimplicial_degree_add_one_le_cliqueNum` and
     `SimpleGraph.IsChordal.exists_isSimplicial_degree_le_cliqueNum_sub_one`, finite
     chromatic-clique identity `SimpleGraph.IsChordal.chromaticNumber_eq_cliqueNum`, and
     unconditional Berge perfection `SimpleGraph.IsChordal.isPerfect` on arbitrary vertex types
     `V : Type*`.
2. **Concrete separation witnesses (`rem:sg_witnesses_and_sharpness`)**:
   - `SimpleGraph.diamondGraph` on `Fin 4` (cyclic, non-complete, chordal, minimal separator
     `{1, 2}`, perfect elimination ordering, two non-adjacent simplicial vertices,
     `chromaticNumber = 3`, `cliqueNum = 3`), `cycleGraph 4` (perfect yet not chordal, no
     simplicial vertices, no perfect elimination ordering, non-clique minimal separator `{1, 3}`),
     and `cycleGraph 5` (neither chordal nor perfect, `cliqueNum = 2`, `chromaticNumber = 3`).

## Main declarations

- `SimpleGraph.IsChordal.exists_isSimplicial_degree_add_one_le_cliqueNum`,
  `SimpleGraph.IsChordal.exists_isSimplicial_degree_le_cliqueNum_sub_one`,
  `SimpleGraph.IsChordal.chromaticNumber_eq_cliqueNum`, `SimpleGraph.IsChordal.isPerfect`
- `SimpleGraph.diamondGraph`, `SimpleGraph.isChordal_diamondGraph`,
  `SimpleGraph.isPerfect_cycleGraph_four`, `SimpleGraph.not_isChordal_cycleGraph_four`,
  `SimpleGraph.not_isPerfect_cycleGraph_five`

## References

* Rafael Villarroel-Flores, *On the clique behavior of graphs of low degree*, arXiv:2111.02483
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section Perfection

variable {V : Type*} {G : SimpleGraph V}

/-! ### Simplicial degree bound and Berge perfection -/

/-- Every nonempty finite chordal graph possesses a simplicial vertex `v` satisfying
`G.degree v + 1 ≤ G.cliqueNum`. -/
theorem IsChordal.exists_isSimplicial_degree_add_one_le_cliqueNum [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] (hG : G.IsChordal) :
    ∃ v : V, G.IsSimplicial v ∧ G.degree v + 1 ≤ G.cliqueNum := by
  classical
  obtain ⟨v, hv⟩ := hG.exists_isSimplicial
  let t : Finset V := insert v (G.neighborFinset v)
  have ht : G.IsClique (t : Set V) := by
    rw [Finset.coe_insert, coe_neighborFinset, isClique_insert]; exact ⟨hv, fun _ hw _ ↦ hw⟩
  refine ⟨v, hv, ?_⟩
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)]
  exact ht.card_le_cliqueNum

/-- Every nonempty finite chordal graph possesses a simplicial vertex `v` satisfying
`G.degree v ≤ G.cliqueNum - 1`. -/
theorem IsChordal.exists_isSimplicial_degree_le_cliqueNum_sub_one [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] (hG : G.IsChordal) :
    ∃ v : V, G.IsSimplicial v ∧ G.degree v ≤ G.cliqueNum - 1 :=
  let ⟨v, hv, hle⟩ := hG.exists_isSimplicial_degree_add_one_le_cliqueNum
  ⟨v, hv, by omega⟩

private lemma colorable_cliqueNum_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsChordal → H.Colorable H.cliqueNum
  | 0, W, _, _, hn, _ =>
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    (colorable_zero_iff.mpr this).mono (Nat.zero_le _)
  | m + 1, W, _, H, hn, hH => by
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv, hdeg⟩ := hH.exists_isSimplicial_degree_add_one_le_cliqueNum
    let U : Set W := {v}ᶜ
    have hcardU : Fintype.card U = m := by
      have h1 : Fintype.card U = Fintype.card W - 1 := by
        simpa [U] using Fintype.card_compl_set ({v} : Set W)
      omega
    obtain ⟨c'⟩ := (colorable_cliqueNum_aux m (H.induce U) hcardU (hH.induce U)).mono
      (H.cliqueNum_induce_le U)
    let used : Finset (Fin H.cliqueNum) := (H.neighborFinset v).attach.image fun w ↦
      c' ⟨w.val, fun h ↦
        (H.ne_of_adj ((mem_neighborFinset H v w.val).mp w.property))
            (Set.mem_singleton_iff.mp h).symm⟩
    have hlt : used.card < Fintype.card (Fin H.cliqueNum) := by
      rw [Fintype.card_fin]
      have hle1 : used.card ≤ (H.neighborFinset v).attach.card := Finset.card_image_le
      rw [Finset.card_attach, card_neighborFinset_eq_degree] at hle1; omega
    obtain ⟨a, -, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Coloring.mk (fun x ↦ if hx : x = v then a else c' ⟨x, hx⟩) ?_⟩
    intro x y hxy
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · exact (hxy.ne (hxv.trans hyv.symm)).elim
    · subst hxv; simp only [↓reduceDIte, hyv]
      exact fun heq ↦ ha_not (Finset.mem_image.mpr
        ⟨⟨y, (mem_neighborFinset H x y).mpr hxy⟩, Finset.mem_attach _ _, heq.symm⟩)
    · subst hyv; simp only [hxv, ↓reduceDIte]
      exact fun heq ↦ ha_not (Finset.mem_image.mpr
        ⟨⟨x, (mem_neighborFinset H y x).mpr hxy.symm⟩, Finset.mem_attach _ _, heq⟩)
    · simp only [hxv, hyv, ↓reduceDIte]; exact c'.valid hxy

/-- On a finite vertex type, the chromatic number of any chordal graph equals its clique number. -/
theorem IsChordal.chromaticNumber_eq_cliqueNum [Finite V] (hG : G.IsChordal) :
    G.chromaticNumber = G.cliqueNum := by
  let _ : Fintype V := Fintype.ofFinite V
  exact le_antisymm (colorable_cliqueNum_aux (Fintype.card V) G rfl hG).chromaticNumber_le
    G.cliqueNum_le_chromaticNumber

/-- **Berge Perfection of Chordal Graphs**: every chordal simple graph `G` on an arbitrary
(possibly infinite) vertex type `V` is perfect. -/
theorem IsChordal.isPerfect (hG : G.IsChordal) : G.IsPerfect := fun S hS ↦ by
  have : Finite S := hS.to_subtype
  exact (hG.induce S).chromaticNumber_eq_cliqueNum

end Perfection

section Witnesses

/-! ### Concrete separation witnesses -/

/-- The `4`-vertex diamond graph obtained from `K₄` by deleting the edge `{0, 3}`. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ (u = 0 ∧ v = 3 ∨ u = 3 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.diamondGraph`. -/
instance instDecidableRelDiamondGraph : DecidableRel diamondGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ (u = 0 ∧ v = 3 ∨ u = 3 ∧ v = 0)))

/-- Definitional expansion of `SimpleGraph.diamondGraph`. -/
lemma diamondGraph_def :
    diamondGraph =
      { Adj := fun (u v : Fin 4) ↦ u ≠ v ∧ ¬ (u = 0 ∧ v = 3 ∨ u = 3 ∧ v = 0)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.diamondGraph`. -/
@[simp, grind =]
theorem diamondGraph_adj {u v : Fin 4} :
    diamondGraph.Adj u v ↔ u ≠ v ∧ ¬ (u = 0 ∧ v = 3 ∨ u = 3 ∧ v = 0) := Iff.rfl

/-- `diamondGraph` equals `⊤ \ SimpleGraph.edge 0 3` on `Fin 4`. -/
theorem diamondGraph_eq_top_sdiff_edge : diamondGraph = ⊤ \ SimpleGraph.edge 0 3 := by
  ext u v; simp only [diamondGraph_adj, sdiff_adj, top_adj, edge_adj]; tauto

/-- Vertices `0` and `3` are non-adjacent in `diamondGraph`. -/
theorem not_adj_diamondGraph_zero_three : ¬ diamondGraph.Adj 0 3 := by decide

/-- `diamondGraph` is not complete. -/
theorem diamondGraph_ne_top : diamondGraph ≠ ⊤ :=
  ne_top_iff_exists_not_adj.mpr ⟨0, 3, by decide, not_adj_diamondGraph_zero_three⟩

/-- `diamondGraph` contains triangles and is therefore not acyclic. -/
theorem not_isAcyclic_diamondGraph : ¬ diamondGraph.IsAcyclic := fun h ↦ by
  let c : diamondGraph.Walk 0 0 := .cons (by decide : diamondGraph.Adj 0 1)
    (.cons (by decide : diamondGraph.Adj 1 2) (.cons (by decide : diamondGraph.Adj 2 0) .nil))
  exact h c ((Walk.isCycle_def c).mpr ⟨⟨by simp [c]⟩, by simp [c], by simp [c]⟩)

/-- The identity ordering `Equiv.refl (Fin 4)` is a perfect elimination ordering of
`diamondGraph`. -/
theorem isPerfectElimination_diamondGraph :
    diamondGraph.IsPerfectElimination (Equiv.refl (Fin 4)) := by
  intro i j k hij hik hjk hadj1 hadj2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- `diamondGraph` is chordal. -/
theorem isChordal_diamondGraph : diamondGraph.IsChordal :=
  isChordal_iff_exists_isPerfectElimination.mpr
    ⟨Equiv.refl (Fin 4), isPerfectElimination_diamondGraph⟩

/-- Vertex `0` is simplicial in `diamondGraph`. -/
theorem isSimplicial_diamondGraph_zero : diamondGraph.IsSimplicial 0 := by
  intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [mem_neighborSet]

/-- Vertex `3` is simplicial in `diamondGraph`. -/
theorem isSimplicial_diamondGraph_three : diamondGraph.IsSimplicial 3 := by
  intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [mem_neighborSet]

private lemma eq_pair_of_two_step_walks {V : Type*} {G : SimpleGraph V} {u v a b : V}
    {T : Set V} (hT : G.IsVertexSep u v T) (hTS : T ⊆ ({a, b} : Set V))
    (hua : G.Adj u a) (hav : G.Adj a v) (hub : G.Adj u b) (hbv : G.Adj b v) :
    T = ({a, b} : Set V) := by
  have check {m : V} (hum : G.Adj u m) (hmv : G.Adj m v) : m ∈ T := by
    obtain ⟨w, hw, hwT⟩ := hT.2.2 (.cons hum (.cons hmv .nil))
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | hnil
    · exact (hT.1 hwT).elim
    · exact hwT
    · exact (hT.2.1 hwT).elim
    · exact (List.not_mem_nil hnil).elim
  exact Set.Subset.antisymm hTS fun x hx ↦ hx.elim (· ▸ check hua hav) (· ▸ check hub hbv)

/-- `{1, 2}` is an inclusion-minimal `0`–`3` vertex separator in `diamondGraph`. -/
theorem isMinVertexSep_diamondGraph : diamondGraph.IsMinVertexSep 0 3 ({1, 2} : Set (Fin 4)) := by
  refine ⟨⟨by decide, by decide, fun p ↦ ?_⟩, fun T hTS hT ↦
    eq_pair_of_two_step_walks hT hTS (by decide) (by decide) (by decide) (by decide)⟩
  cases p with
  | @cons _ v _ hadj q =>
    cases q with
    | nil => exact (not_adj_diamondGraph_zero_three hadj).elim
    | cons _ _ => refine ⟨v, by simp, ?_⟩; fin_cases v <;> simp_all

/-- The clique number of `diamondGraph` is `3`. -/
theorem cliqueNum_diamondGraph : diamondGraph.cliqueNum = 3 := by
  apply le_antisymm
  · have hle := diamondGraph.cliqueNum_le_natCard
    have hne := mt diamondGraph.cliqueNum_eq_natCard.mp diamondGraph_ne_top
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle hne; omega
  · have hcl : diamondGraph.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all
    simpa using hcl.card_le_cliqueNum

/-- The chromatic number of `diamondGraph` is `3`. -/
theorem chromaticNumber_diamondGraph : diamondGraph.chromaticNumber = 3 := by
  rw [isChordal_diamondGraph.chromaticNumber_eq_cliqueNum, cliqueNum_diamondGraph]; rfl

private lemma cliqueNum_cycleGraph_eq_two {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).cliqueNum = 2 := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph n).exists_isNClique_cliqueNum
    rw [← hs.card_eq]; by_contra! hgt
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have h1n : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hval {x y : Fin n} (h : (cycleGraph n).Adj x y) :
        y.val = (x.val + 1) % n ∨ x.val = (y.val + 1) % n :=
      (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h).imp
        (fun h' ↦ by rw [h', Fin.val_add, h1n]) (fun h' ↦ by rw [h', Fin.val_add, h1n])
    have step_mod {x y : Fin n} (h : y.val = (x.val + 1) % n) :
        y.val = x.val + 1 ∨ (x.val = n - 1 ∧ y.val = 0) := by
      by_cases hlast : x.val + 1 = n
      · exact .inr ⟨by omega, by rwa [hlast, Nat.mod_self] at h⟩
      · exact .inl (by rwa [Nat.mod_eq_of_lt (by omega)] at h)
    have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbc
    have := a.isLt; have := b.isLt; have := c.isLt
    have hab' := (hval (hs.isClique (hts (by simp)) (hts (by simp)) hab)).imp step_mod step_mod
    have hac' := (hval (hs.isClique (hts (by simp)) (hts (by simp)) hac)).imp step_mod step_mod
    have hbc' := (hval (hs.isClique (hts (by simp)) (hts (by simp)) hbc)).imp step_mod step_mod
    rcases hab' with _ | _ <;> rcases hac' with _ | _ <;> rcases hbc' with _ | _ <;> omega
  · have hadj : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      have h := TauCeti.cycleGraph_adj_add_one (m := n) (by omega) ⟨0, by omega⟩
      have heq : (⟨0, by omega⟩ : Fin n) + 1 = ⟨1, by omega⟩ := by
        ext; rw [Fin.val_add, Fin.val_one', zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rwa [heq] at h
    let t : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hcl : (cycleGraph n).IsClique (t : Set (Fin n)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
      exact ⟨isClique_singleton _, fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ hadj⟩
    have hcard : t.card = 2 := Finset.card_pair (by simp)
    simpa [hcard] using hcl.card_le_cliqueNum

/-- The `4`-cycle `cycleGraph 4` is not chordal. -/
theorem not_isChordal_cycleGraph_four : ¬ (cycleGraph 4).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  exact fun h ↦ (h 4 le_rfl).false Embedding.refl

/-- No vertex of `cycleGraph 4` is simplicial. -/
theorem not_isSimplicial_cycleGraph_four (v : Fin 4) : ¬ (cycleGraph 4).IsSimplicial v :=
  fun hv ↦ by
  have hadj := hv (x := v - 1) (by simp [cycleGraph_neighborSet])
    (y := v + 1) (by simp [cycleGraph_neighborSet]) (by fin_cases v <;> decide)
  fin_cases v <;> exact absurd hadj (by decide)

/-- `cycleGraph 4` admits no perfect elimination ordering. -/
theorem not_isPerfectElimination_cycleGraph_four (σ : Fin 4 ≃ Fin 4) :
    ¬ (cycleGraph 4).IsPerfectElimination σ := fun hσ ↦
  not_isChordal_cycleGraph_four (isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, hσ⟩)

/-- `{1, 3}` is an inclusion-minimal `0`–`2` vertex separator in `cycleGraph 4` that is not a
clique. -/
theorem isMinVertexSep_cycleGraph_four :
    (cycleGraph 4).IsMinVertexSep 0 2 ({1, 3} : Set (Fin 4)) ∧
      ¬ (cycleGraph 4).IsClique ({1, 3} : Set (Fin 4)) := by
  refine ⟨⟨⟨by decide, by decide, fun p ↦ ?_⟩, fun T hTS hT ↦
    eq_pair_of_two_step_walks hT hTS (by decide) (by decide) (by decide) (by decide)⟩,
    fun hcl ↦ absurd (hcl (x := 1) (by simp) (y := 3) (by simp) (by decide)) (by decide)⟩
  cases p with
  | @cons _ v _ hadj q =>
    cases q with
    | nil => exact absurd hadj (by decide)
    | cons _ _ =>
      refine ⟨v, by simp, ?_⟩; fin_cases v
      · exact absurd hadj (by decide)
      · simp
      · exact absurd hadj (by decide)
      · simp

private def cycleGraphFourSubEmbedding (S : Set (Fin 4)) {x : Fin 4} (hx : x ∉ S) :
    (cycleGraph 4).induce S ↪g pathGraph 3 :=
  let toPath (y : S) : Fin 3 := ⟨(y.val - x - 1).val, by
    have hyx : y.val ≠ x := fun h ↦ hx (h ▸ y.property)
    revert hyx; generalize y.val = z; fin_cases x <;> fin_cases z <;> decide⟩
  { toFun := toPath
    inj' := by
      rintro ⟨y1, hy1⟩ ⟨y2, hy2⟩ heq
      have h1 : y1 ≠ x := fun h ↦ hx (h ▸ hy1); have h2 : y2 ≠ x := fun h ↦ hx (h ▸ hy2)
      have hval : (y1 - x - 1).val = (y2 - x - 1).val := Fin.mk.inj heq
      suffices y1 = y2 from Subtype.ext this
      clear hx S hy1 hy2 toPath heq; revert h1 h2 hval
      fin_cases x <;> fin_cases y1 <;> fin_cases y2 <;> decide
    map_rel_iff' := by
      rintro ⟨y1, hy1⟩ ⟨y2, hy2⟩
      have h1 : y1 ≠ x := fun h ↦ hx (h ▸ hy1); have h2 : y2 ≠ x := fun h ↦ hx (h ▸ hy2)
      simp only [induce_adj, pathGraph_adj]
      change ((y1 - x - 1).val + 1 = (y2 - x - 1).val ∨
          (y2 - x - 1).val + 1 = (y1 - x - 1).val) ↔ (cycleGraph 4).Adj y1 y2
      clear hx S hy1 hy2 toPath; revert h1 h2
      fin_cases x <;> fin_cases y1 <;> fin_cases y2 <;> decide }

/-- The `4`-cycle `cycleGraph 4` is perfect (separating `IsPerfect` from `IsChordal`). -/
theorem isPerfect_cycleGraph_four : (cycleGraph 4).IsPerfect := by
  rw [isPerfect_iff_forall_set]; intro S
  by_cases hS : S = Set.univ
  · subst hS
    rw [chromaticNumber_congr (induceUnivIso _), cliqueNum_congr (induceUnivIso _),
      chromaticNumber_cycleGraph_of_even 4 (by omega) (by decide),
      cliqueNum_cycleGraph_eq_two (by omega)]; rfl
  · obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ S := by
      by_contra! hall; exact hS (Set.eq_univ_of_forall hall)
    exact ((cycleGraphFourSubEmbedding S hx).isChordal
      (isAcyclic_pathGraph 3).isChordal).chromaticNumber_eq_cliqueNum

/-- The `5`-cycle `cycleGraph 5` is not chordal. -/
theorem not_isChordal_cycleGraph_five : ¬ (cycleGraph 5).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  exact fun h ↦ (h 5 (by omega)).false Embedding.refl

/-- The clique number of `cycleGraph 5` is `2`. -/
theorem cliqueNum_cycleGraph_five : (cycleGraph 5).cliqueNum = 2 :=
  cliqueNum_cycleGraph_eq_two (by omega)

/-- The chromatic number of `cycleGraph 5` is `3`. -/
theorem chromaticNumber_cycleGraph_five : (cycleGraph 5).chromaticNumber = 3 :=
  chromaticNumber_cycleGraph_of_odd 5 (by omega) (by decide)

/-- The `5`-cycle `cycleGraph 5` is not perfect (`cliqueNum = 2 < 3 = chromaticNumber`). -/
theorem not_isPerfect_cycleGraph_five : ¬ (cycleGraph 5).IsPerfect := by
  rw [isPerfect_iff_forall_set]; intro h; have huniv := h Set.univ
  rw [chromaticNumber_congr (induceUnivIso _), cliqueNum_congr (induceUnivIso _),
    chromaticNumber_cycleGraph_five, cliqueNum_cycleGraph_five] at huniv
  exact absurd (congrArg ENat.toNat huniv) (by decide)

end Witnesses

end SimpleGraph
