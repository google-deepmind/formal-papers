/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Replicating a vertex and deleting one edge

Let `K` be perfect and let `u` and `v` be adjacent with no common neighbour. This file shows that if
`v` is replicated by a twin `v'` and the edge `uv'` is then deleted, the result is still perfect.
The twin is added with `SimpleGraph.addTrueTwin`, where the old vertices are `some x` and the twin
`v'` is `none`. The result is used in the proof that a minimum imperfect graph has no proper
homogeneous pair.

## Main results

* `isPerfect_addTrueTwin_deleteEdges`: the new graph is perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Any edge gives a clique of size two. -/
private lemma edrp_two_le_cliqueNum {α : Type*} [Finite α]
    (G : SimpleGraph α) {a b : α} (hab : G.Adj a b) : 2 ≤ G.cliqueNum := by
  classical
  have hclique : G.IsClique (↑({a, b} : Finset α) : Set α) := by
    rw [Finset.coe_insert, Finset.coe_singleton]
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hab.symm
    · exact absurd rfl hxy
  have h := SimpleGraph.IsClique.card_le_cliqueNum (tc := hclique)
  rwa [Finset.card_pair hab.ne] at h

/-- A graph with clique number at most one is edgeless, hence 1-colourable. -/
private lemma edrp_colorable_one {α : Type*} [Finite α]
    (G : SimpleGraph α) (h : G.cliqueNum ≤ 1) : G.Colorable 1 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
  intro a b hab
  exact absurd (edrp_two_le_cliqueNum G hab) (by omega)

/-- Any clique of `(K.addTrueTwin v)|X` containing `u` and `v'` lies inside `{u, v, v'}` when
`u` and `v` share no common neighbour in `K`. -/
private lemma addTrueTwin_clique_subset_triple {W : Type*}
    {K : SimpleGraph W} {u v : W}
    (hnocommon : ∀ x : W, K.Adj x u → ¬ K.Adj x v)
    {X : Set (Option W)} (hu : (some u : Option W) ∈ X) (hw : (none : Option W) ∈ X)
    {C : Finset ↥X} (hCclique : ((K.addTrueTwin v).induce X).IsClique (↑C : Set ↥X))
    (huC : (⟨some u, hu⟩ : ↥X) ∈ C) (hwC : (⟨none, hw⟩ : ↥X) ∈ C) :
    (∀ z ∈ C, (z : Option W) = some u ∨ (z : Option W) = some v ∨
      (z : Option W) = none) ∧ C.card ≤ 3 := by
  classical
  set u'' : ↥X := ⟨some u, hu⟩
  set w'' : ↥X := ⟨none, hw⟩
  have hCsub : ∀ z ∈ C, (z : Option W) = some u ∨ (z : Option W) = some v ∨
      (z : Option W) = none := by
    intro z hz
    by_cases hzu : z = u''
    · exact Or.inl (by rw [hzu])
    by_cases hzw : z = w''
    · exact Or.inr (Or.inr (by rw [hzw]))
    have h1' : (K.addTrueTwin v).Adj (z : Option W) (some u) :=
      hCclique (by simpa using hz) (by simpa using huC) hzu
    have h2' : (K.addTrueTwin v).Adj (z : Option W) none :=
      hCclique (by simpa using hz) (by simpa using hwC) hzw
    rcases hzc : (z : Option W) with _ | y
    · rw [hzc] at h2'; exact ((K.addTrueTwin v).irrefl h2').elim
    · rw [hzc] at h1' h2'
      rcases h2' with rfl | hvy
      · exact Or.inr (Or.inl rfl)
      · exact absurd hvy.symm (hnocommon y h1')
  refine ⟨hCsub, ?_⟩
  have himg : C.image Subtype.val ⊆ ({some u, some v, none} : Finset (Option W)) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rcases hCsub z hz with h | h | h <;> simp [h]
  have h1 : (C.image Subtype.val).card = C.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have h2 := Finset.card_le_card himg
  have h3 : ({some u, some v, none} : Finset (Option W)).card ≤ 3 := by
    calc ({some u, some v, none} : Finset (Option W)).card
        ≤ ({some v, none} : Finset (Option W)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({none} : Finset (Option W)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  omega

/-- In the minimal counterexample induced on `X` containing `u` and the twin `v'`, the clique
number of `L|X` is `2` and `v` also lies in `X`. -/
private lemma cliqueNum_eq_two_and_v_mem {W : Type*} [Finite W]
    {K : SimpleGraph W} {u v : W}
    (hnocommon : ∀ x : W, K.Adj x u → ¬ K.Adj x v)
    (hRperf : (K.addTrueTwin v).IsPerfect)
    {X : Set (Option W)} (hu : (some u : Option W) ∈ X) (hw : (none : Option W) ∈ X)
    (hne : (((K.addTrueTwin v).deleteEdges {s(some u, none)}).induce X).chromaticNumber
      ≠ (((K.addTrueTwin v).deleteEdges {s(some u, none)}).induce X).cliqueNum) :
    (((K.addTrueTwin v).deleteEdges {s(some u, none)}).induce X).cliqueNum = 2 ∧
      (some v : Option W) ∈ X := by
  classical
  let R := K.addTrueTwin v
  let L := R.deleteEdges {s((some u : Option W), none)}
  have hLadj : ∀ a b : Option W,
      L.Adj a b ↔ (R.Adj a b ∧ s(a, b) ≠ s((some u : Option W), none)) := fun a b => by
    simp [L, SimpleGraph.deleteEdges_adj]
  have hle : L.induce X ≤ R.induce X := fun _ _ h => ((hLadj _ _).mp h).1
  have hlt : ((L.induce X).cliqueNum : ℕ∞) < (L.induce X).chromaticNumber :=
    lt_of_le_of_ne SimpleGraph.cliqueNum_le_chromaticNumber (fun h => hne h.symm)
  have hRXcol : (R.induce X).Colorable (R.induce X).cliqueNum :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq (hRperf (Set.toFinite X)))
  have hLXcol : (L.induce X).Colorable (R.induce X).cliqueNum := by
    obtain ⟨cR⟩ := hRXcol
    exact ⟨SimpleGraph.Coloring.mk cR (fun {a b} hab => cR.valid (hle hab))⟩
  have hchile : (L.induce X).chromaticNumber ≤ (((R.induce X).cliqueNum : ℕ) : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr hLXcol
  have hwlt : (L.induce X).cliqueNum < (R.induce X).cliqueNum := by
    exact_mod_cast lt_of_lt_of_le hlt hchile
  obtain ⟨C, hCclique, hCcard⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := R.induce X)
  have hCnotL : ¬ (L.induce X).IsClique (↑C : Set ↥X) := fun h => by
    have := SimpleGraph.IsClique.card_le_cliqueNum (tc := h); omega
  obtain ⟨a, haC, b, hbC, hab, hnadj⟩ : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬ (L.induce X).Adj a b := by
    by_contra hcon; push Not at hcon
    exact hCnotL fun a ha b hb hab => hcon a (by simpa using ha) b (by simpa using hb) hab
  have hRab : (R.induce X).Adj a b := hCclique (by simpa using haC) (by simpa using hbC) hab
  have hseq : s((a : Option W), (b : Option W)) = s((some u : Option W), none) := by
    by_contra hcon; exact hnadj ((hLadj _ _).mpr ⟨hRab, hcon⟩)
  set u'' : ↥X := ⟨some u, hu⟩
  set w'' : ↥X := ⟨none, hw⟩
  have huC : u'' ∈ C ∧ w'' ∈ C := by
    rcases Sym2.eq_iff.mp hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(Subtype.ext h1 : a = u'') ▸ haC, (Subtype.ext h2 : b = w'') ▸ hbC⟩
    · exact ⟨(Subtype.ext h2 : b = u'') ▸ hbC, (Subtype.ext h1 : a = w'') ▸ haC⟩
  obtain ⟨hCsub, hCcard3⟩ :=
    addTrueTwin_clique_subset_triple hnocommon hu hw hCclique huC.1 huC.2
  have hw1 : 1 ≤ (L.induce X).cliqueNum := by
    simpa using card_le_cliqueNum_induce L (X := X) (K := {(some u : Option W)})
      (by simpa using hu) (by rw [Finset.coe_singleton]; exact Set.pairwise_singleton _ _)
  have hwne1 : (L.induce X).cliqueNum ≠ 1 := by
    intro h1
    have hle1 : (L.induce X).chromaticNumber ≤ ((1 : ℕ) : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr
        (edrp_colorable_one (L.induce X) (le_of_eq h1))
    rw [h1] at hlt
    exact absurd (lt_of_lt_of_le hlt hle1) (by simp)
  have hw2 : (L.induce X).cliqueNum = 2 := by omega
  have hthird : ∃ z ∈ C, z ≠ u'' ∧ z ≠ w'' := by
    by_contra hcon; push Not at hcon
    have hsub : C ⊆ ({u'', w''} : Finset ↥X) := fun z hz => by
      rcases eq_or_ne z u'' with h | h
      · simp [h]
      · simp [hcon z hz h]
    have h1 := Finset.card_le_card hsub
    have h2 : ({u'', w''} : Finset ↥X).card ≤ 2 := by
      calc ({u'', w''} : Finset ↥X).card ≤ ({w''} : Finset ↥X).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    omega
  obtain ⟨z, hzC, hzu, hzw⟩ := hthird
  refine ⟨hw2, ?_⟩
  rcases hCsub z hzC with h | h | h
  · exact absurd (Subtype.ext h : z = u'') hzu
  · exact h ▸ z.property
  · exact absurd (Subtype.ext h : z = w'') hzw

/-- When `L|X` has clique number `2` and contains `v` and `v'`, the only neighbour of `v'` in `L|X`
is `v`. -/
private lemma eq_v_of_adj_none {W : Type*} [Finite W]
    {K : SimpleGraph W} {u v : W} (huv : K.Adj u v)
    {X : Set (Option W)} (hvX : (some v : Option W) ∈ X) (hw : (none : Option W) ∈ X)
    (hw2 : (((K.addTrueTwin v).deleteEdges {s(some u, none)}).induce X).cliqueNum = 2)
    {y : W} (hyX : (some y : Option W) ∈ X)
    (hadj : ((K.addTrueTwin v).deleteEdges {s(some u, none)}).Adj
      (some y) none) : y = v := by
  classical
  let L := (K.addTrueTwin v).deleteEdges {s((some u : Option W), none)}
  by_contra hyv
  have hLadj : ∀ a b : Option W,
      L.Adj a b ↔ ((K.addTrueTwin v).Adj a b ∧
        s(a, b) ≠ s((some u : Option W), none)) := fun a b => by
    simp [L, SimpleGraph.deleteEdges_adj]
  have hKyv : K.Adj y v := (((hLadj _ _).mp hadj).1.resolve_left hyv).symm
  have e1 : L.Adj (some y) (some v) := (hLadj _ _).mpr ⟨hKyv, by simp⟩
  have e3 : L.Adj (some v) none :=
    (hLadj _ _).mpr ⟨Or.inl rfl, by simp [huv.ne']⟩
  have hclq : L.IsClique
      (↑({some y, some v, none} : Finset (Option W)) : Set (Option W)) := by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    intro p hp q hq hpq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact absurd rfl hpq | exact e1 | exact e1.symm | exact hadj | exact hadj.symm
            | exact e3 | exact e3.symm
  have hsubX :
      (↑({some y, some v, none} : Finset (Option W)) : Set (Option W)) ⊆ X := by
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hyX
    · exact hvX
    · exact hw
  have hcard : ({some y, some v, none} : Finset (Option W)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hyv]),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have h := card_le_cliqueNum_induce L hsubX hclq
  rw [hcard, hw2] at h
  omega

/-- A `2`-colouring of `L|(X \ {v'})` extends to `L|X` when `v'` has only `v` as a neighbour in `X`.
-/
private lemma colorable_two_of_unique_neighbor {W : Type*}
    {L : SimpleGraph (Option W)} {v : W} {X : Set (Option W)}
    (hvX : (some v : Option W) ∈ X)
    (honly : ∀ y : W, (some y : Option W) ∈ X → L.Adj (some y) none → y = v)
    (hX'col : (L.induce (X \ {(none : Option W)})).Colorable 2) :
    (L.induce X).Colorable 2 := by
  classical
  obtain ⟨c'⟩ := hX'col
  have hvX' : (some v : Option W) ∈ X \ {(none : Option W)} := ⟨hvX, by simp⟩
  have hfin : ∀ x : Fin 2, x + 1 ≠ x := by decide
  set vv : ↥(X \ {(none : Option W)}) := ⟨some v, hvX'⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun a => if h : (a : Option W) = none then c' vv + 1
      else c' ⟨(a : Option W), ⟨a.property, h⟩⟩) ?_⟩
  intro p q hpq
  have hpq' : L.Adj (p : Option W) (q : Option W) := hpq
  by_cases hp : (p : Option W) = none
  · by_cases hq : (q : Option W) = none
    · exact absurd (hp.trans hq.symm ▸ hpq' : L.Adj (q : Option W) (q : Option W)) L.irrefl
    · have hqadj : L.Adj (q : Option W) none := by rw [← hp]; exact hpq'.symm
      have hqv : (q : Option W) = some v := by
        rcases hqc : (q : Option W) with _ | y
        · exact absurd hqc hq
        · rw [hqc] at hqadj
          rw [honly y (hqc ▸ q.property) hqadj]
      simp only [dite_eq_left hp, dite_eq_right hq]
      have : (⟨(q : Option W), ⟨q.property, hq⟩⟩ : ↥(X \ {(none : Option W)})) = vv :=
        Subtype.ext hqv
      rw [this]
      exact hfin _
  · by_cases hq : (q : Option W) = none
    · have hpadj : L.Adj (p : Option W) none := by rw [← hq]; exact hpq'
      have hpv : (p : Option W) = some v := by
        rcases hpc : (p : Option W) with _ | y
        · exact absurd hpc hp
        · rw [hpc] at hpadj
          rw [honly y (hpc ▸ p.property) hpadj]
      simp only [dite_eq_left hq, dite_eq_right hp]
      have : (⟨(p : Option W), ⟨p.property, hp⟩⟩ : ↥(X \ {(none : Option W)})) = vv :=
        Subtype.ext hpv
      rw [this]
      exact fun h => hfin _ h.symm
    · simp only [dite_eq_right hp, dite_eq_right hq]
      exact c'.valid hpq'

/-- Let `K` be perfect, and let `u` and `v` be adjacent vertices with no common neighbour. Replace
`v` by two adjacent twins `v` and `v'`, and delete the edge between `u` and `v'`. Then the resulting
graph is perfect. -/
theorem isPerfect_addTrueTwin_deleteEdges
    {W : Type*} [Finite W]
    (K : SimpleGraph W) (u v : W)
    (huv : K.Adj u v)
    (hnocommon : ∀ x : W, K.Adj x u → ¬ K.Adj x v)
    (hK : K.IsPerfect) :
    ((K.addTrueTwin v).deleteEdges {s(some u, none)}).IsPerfect := by
  classical
  let R := K.addTrueTwin v
  let L := R.deleteEdges {s((some u : Option W), none)}
  have hRperf : R.IsPerfect := hK.addTrueTwin v
  have hLadj : ∀ a b : Option W,
      L.Adj a b ↔ (R.Adj a b ∧ s(a, b) ≠ s((some u : Option W), none)) := fun a b => by
    simp [L, SimpleGraph.deleteEdges_adj]
  have hmiss : ∀ X : Set (Option W),
      ((some u : Option W) ∉ X ∨ (none : Option W) ∉ X) →
      L.induce X = R.induce X := by
    intro X hX
    ext a b
    constructor
    · exact fun h => ((hLadj _ _).mp h).1
    · intro h
      refine (hLadj _ _).mpr ⟨h, fun heq => ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hX with hx | hx
        · exact hx (h1 ▸ a.property)
        · exact hx (h2 ▸ b.property)
      · rcases hX with hx | hx
        · exact hx (h2 ▸ b.property)
        · exact hx (h1 ▸ a.property)
  intro X _
  by_cases hu : (some u : Option W) ∈ X
  · by_cases hw : (none : Option W) ∈ X
    · by_contra hne
      obtain ⟨hw2, hvX⟩ := cliqueNum_eq_two_and_v_mem hnocommon hRperf hu hw hne
      have honly : ∀ y : W, (some y : Option W) ∈ X → L.Adj (some y) none → y = v :=
        fun _ hyX hadj => eq_v_of_adj_none huv hvX hw hw2 hyX hadj
      have hX'perf : (L.induce (X \ {(none : Option W)})).chromaticNumber
          = (((L.induce (X \ {(none : Option W)})).cliqueNum : ℕ) : ℕ∞) := by
        rw [hmiss _ (Or.inr (by simp))]; exact hRperf (Set.toFinite _)
      have hX'w : (L.induce (X \ {(none : Option W)})).cliqueNum ≤ 2 := by
        have h := cliqueNum_induce_mono L (X := X \ {(none : Option W)}) (Y := X)
          Set.sdiff_subset
        exact h.trans_eq hw2
      have hX'col : (L.induce (X \ {(none : Option W)})).Colorable 2 := by
        apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
        rw [hX'perf]
        exact_mod_cast hX'w
      have hcolor := colorable_two_of_unique_neighbor hvX honly hX'col
      have hlt : ((L.induce X).cliqueNum : ℕ∞) < (L.induce X).chromaticNumber :=
        lt_of_le_of_ne SimpleGraph.cliqueNum_le_chromaticNumber (fun h => hne h.symm)
      have hchi2 : (L.induce X).chromaticNumber ≤ ((2 : ℕ) : ℕ∞) :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcolor
      rw [hw2] at hlt
      exact absurd (lt_of_lt_of_le hlt hchi2) (by simp)
    · rw [hmiss X (Or.inr hw)]; exact hRperf (Set.toFinite X)
  · rw [hmiss X (Or.inl hu)]; exact hRperf (Set.toFinite X)

end PaperLib.PerfectGraph
