/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HereditaryGraph.P5Kite
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.P5KiteObstructions

/-!
# Elimination of 3-Vertex `C_4`-Attachments in Prime `(P_5, kite)`-Free Graphs

This module eliminates any vertex attaching to three vertices of an induced `C_4` in the
complement of a prime, non-dominated `(P_5, kite)`-free graph (Brause–Geißer 2021; Fouquet 1993).

## Main results

- `PaperLib.SimpleGraph.c4_all_bool_avoid_compl`: boolean encoding of
  `PaperLib.SimpleGraph.c4_classify_attach_compl`.
- `PaperLib.SimpleGraph.c4_no_three_adj_compl`: in a co-prime, non-dominated `(P_5, kite)`-free
  graph, no vertex is adjacent in `Gᶜ` to `f 0, f 1, f 2` and non-adjacent to `f 3` of an induced
  `C_4`.

## References

- C. Brause and M. Geißer, *On graphs without an induced path on 5 vertices and without an
  induced dart or kite*, Extended Abstracts of EUROCOMB 2021, *Trends in Mathematics* **14**,
  Birkhäuser (2021), 311–317, doi:10.1007/978-3-030-83823-2_49.
- J. L. Fouquet, *A strengthening of Ben Rebea's lemma*, J. Combin. Theory Ser. B **59** (1993),
  35–40, doi:10.1006/jctb.1993.1051.
* Shenwei Huang, Yiao Ju, T. Karthick, *Coloring ($P_5$, kite)-free graphs*, arXiv:2204.08631
  (2022) (source licensed under CC BY 4.0).

## Tags

simple graph, hereditary graph class, P5-free, kite-free, modular decomposition
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ThreeAdjElimination

private lemma not_house_of_mat {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    {k : ℕ} (v : Fin k → V)
    (adj : Fin k → Fin k → Bool) (hadj : ∀ i j, adj i j = true ↔ Gᶜ.Adj (v i) (v j))
    {a b c d e : Fin k}
    (hab : adj a b = false) (hbc : adj b c = false)
    (hcd : adj c d = false) (hde : adj d e = false)
    (hac : adj a c = true) (had : adj a d = true) (hae : adj a e = true)
    (hbd : adj b d = true) (hbe : adj b e = true) (hce : adj c e = true) : False :=
  not_house_compl_of_pathGraphFive hP5
    (fun h ↦ Bool.false_ne_true (hab.symm.trans ((hadj a b).mpr h)))
    (fun h ↦ Bool.false_ne_true (hbc.symm.trans ((hadj b c).mpr h)))
    (fun h ↦ Bool.false_ne_true (hcd.symm.trans ((hadj c d).mpr h)))
    (fun h ↦ Bool.false_ne_true (hde.symm.trans ((hadj d e).mpr h)))
    ((hadj a c).mp hac) ((hadj a d).mp had) ((hadj a e).mp hae)
    ((hadj b d).mp hbd) ((hadj b e).mp hbe) ((hadj c e).mp hce)

private lemma not_chair_of_mat {V : Type*} {G : _root_.SimpleGraph V}
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {k : ℕ} (v : Fin k → V) (hinj : Function.Injective v)
    (adj : Fin k → Fin k → Bool) (hadj : ∀ i j, adj i j = true ↔ Gᶜ.Adj (v i) (v j))
    {a b c d e : Fin k} (hne : b ≠ e)
    (hab : adj a b = false) (hbc : adj b c = false) (hcd : adj c d = false)
    (hae : adj a e = false) (hbe : adj b e = false) (hce : adj c e = false)
    (hac : adj a c = true) (had : adj a d = true)
    (hbd : adj b d = true) (hde : adj d e = true) : False :=
  not_chair_compl_of_kiteGraphP4 hKite (hinj.ne hne)
    (fun h ↦ Bool.false_ne_true (hab.symm.trans ((hadj a b).mpr h)))
    (fun h ↦ Bool.false_ne_true (hbc.symm.trans ((hadj b c).mpr h)))
    (fun h ↦ Bool.false_ne_true (hcd.symm.trans ((hadj c d).mpr h)))
    (fun h ↦ Bool.false_ne_true (hae.symm.trans ((hadj a e).mpr h)))
    (fun h ↦ Bool.false_ne_true (hbe.symm.trans ((hadj b e).mpr h)))
    (fun h ↦ Bool.false_ne_true (hce.symm.trans ((hadj c e).mpr h)))
    ((hadj a c).mp hac) ((hadj a d).mp had) ((hadj b d).mp hbd) ((hadj d e).mp hde)

private def isHouse5 {k : ℕ} (adj : Fin k → Fin k → Bool) (a b c d e : Fin k) : Bool :=
  !adj a b && !adj b c && !adj c d && !adj d e &&
  adj a c && adj a d && adj a e && adj b d && adj b e && adj c e

private def isChair5 {k : ℕ} (adj : Fin k → Fin k → Bool) (a b c d e : Fin k) : Bool :=
  decide (b ≠ e) && !adj a b && !adj b c && !adj c d && !adj a e && !adj b e && !adj c e &&
  adj a c && adj a d && adj b d && adj d e

private def hasObs {k : ℕ} (adj : Fin k → Fin k → Bool) :
    List (Bool × Fin k × Fin k × Fin k × Fin k × Fin k) → Bool
  | [] => false
  | (isH, a, b, c, d, e) :: rest =>
    (if isH then isHouse5 adj a b c d e else isChair5 adj a b c d e) || hasObs adj rest

private lemma false_of_hasObs {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {k : ℕ} (v : Fin k → V) (hinj : Function.Injective v)
    (adj : Fin k → Fin k → Bool) (hadj : ∀ i j, adj i j = true ↔ Gᶜ.Adj (v i) (v j))
    (l : List (Bool × Fin k × Fin k × Fin k × Fin k × Fin k)) (hl : hasObs adj l = true) :
    False := by
  induction l with
  | nil => simp [hasObs] at hl
  | cons hd tl ih =>
    rcases hd with ⟨isH, a, b, c, d, e⟩
    simp only [hasObs, Bool.or_eq_true] at hl
    rcases hl with hnow | hrest
    · cases isH
      · change isChair5 adj a b c d e = true at hnow
        simp only [isChair5, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnow
        rcases hnow with
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hab⟩, hbc⟩, hcd⟩, hae⟩, hbe⟩, hce⟩, hac⟩, had⟩, hbd⟩, hde⟩
        exact not_chair_of_mat hKite v hinj adj hadj hne hab hbc hcd hae hbe hce hac had hbd hde
      · change isHouse5 adj a b c d e = true at hnow
        simp only [isHouse5, Bool.and_eq_true, Bool.not_eq_true'] at hnow
        rcases hnow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hac⟩, had⟩, hae⟩, hbd⟩, hbe⟩, hce⟩
        exact not_house_of_mat hP5 v adj hadj hab hbc hcd hde hac had hae hbd hbe hce
    · exact ih hrest

private lemma false_of_hasObs_skip7 {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (skip : Fin 7) (v : Fin 7 → V) (hinj : Function.Injective v)
    (adj : Fin 7 → Fin 7 → Bool)
    (hadj : ∀ i j : Fin 7, i ≠ skip → j ≠ skip → (adj i j = true ↔ Gᶜ.Adj (v i) (v j)))
    (l : List (Bool × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7))
    (hl : hasObs adj l = true)
    (hl_bound : l.all (fun t ↦ t.2.1 != skip && t.2.2.1 != skip && t.2.2.2.1 != skip &&
      t.2.2.2.2.1 != skip && t.2.2.2.2.2 != skip) = true) : False := by
  induction l with
  | nil => simp [hasObs] at hl
  | cons hd tl ih =>
    rcases hd with ⟨isH, a, b, c, d, e⟩
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hl_bound
    rcases hl_bound with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd'⟩, he⟩, htl⟩
    simp only [hasObs, Bool.or_eq_true] at hl
    rcases hl with hnow | hrest
    · cases isH
      · change isChair5 adj a b c d e = true at hnow
        simp only [isChair5, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnow
        rcases hnow with
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hab⟩, hbc⟩, hcd⟩, hae⟩, hbe⟩, hce⟩, hac⟩, had⟩, hbd⟩, hde⟩
        exact not_chair_compl_of_kiteGraphP4 hKite (hinj.ne hne)
          (fun h ↦ Bool.false_ne_true (hab.symm.trans ((hadj a b ha hb).mpr h)))
          (fun h ↦ Bool.false_ne_true (hbc.symm.trans ((hadj b c hb hc).mpr h)))
          (fun h ↦ Bool.false_ne_true (hcd.symm.trans ((hadj c d hc hd').mpr h)))
          (fun h ↦ Bool.false_ne_true (hae.symm.trans ((hadj a e ha he).mpr h)))
          (fun h ↦ Bool.false_ne_true (hbe.symm.trans ((hadj b e hb he).mpr h)))
          (fun h ↦ Bool.false_ne_true (hce.symm.trans ((hadj c e hc he).mpr h)))
          ((hadj a c ha hc).mp hac) ((hadj a d ha hd').mp had)
          ((hadj b d hb hd').mp hbd) ((hadj d e hd' he).mp hde)
      · change isHouse5 adj a b c d e = true at hnow
        simp only [isHouse5, Bool.and_eq_true, Bool.not_eq_true'] at hnow
        rcases hnow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hac⟩, had⟩, hae⟩, hbd⟩, hbe⟩, hce⟩
        exact not_house_compl_of_pathGraphFive hP5
          (fun h ↦ Bool.false_ne_true (hab.symm.trans ((hadj a b ha hb).mpr h)))
          (fun h ↦ Bool.false_ne_true (hbc.symm.trans ((hadj b c hb hc).mpr h)))
          (fun h ↦ Bool.false_ne_true (hcd.symm.trans ((hadj c d hc hd').mpr h)))
          (fun h ↦ Bool.false_ne_true (hde.symm.trans ((hadj d e hd' he).mpr h)))
          ((hadj a c ha hc).mp hac) ((hadj a d ha hd').mp had)
          ((hadj a e ha he).mp hae) ((hadj b d hb hd').mp hbd)
          ((hadj b e hb he).mp hbe) ((hadj c e hc he).mp hce)
    · exact ih hrest htl

private def symMat {k : ℕ} (m : Fin k → Fin k → Bool) : Fin k → Fin k → Bool :=
  fun i j ↦ if i == j then false else m i j || m j i

private lemma symMat_eq_iff' {V : Type*} {G : _root_.SimpleGraph V}
    {k : ℕ} (v : Fin k → V) (m : Fin k → Fin k → Bool)
    (hm : ∀ i j : Fin k, m i j = true → Gᶜ.Adj (v i) (v j))
    (hrev : ∀ i j : Fin k, i ≠ j → m i j ≠ true → m j i ≠ true → ¬ Gᶜ.Adj (v i) (v j)) :
    ∀ i j : Fin k, symMat m i j = true ↔ Gᶜ.Adj (v i) (v j) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [symMat]
  · simp only [symMat, beq_iff_eq, hij, ↓reduceIte, Bool.or_eq_true]
    constructor
    · rintro (h | h)
      · exact hm i j h
      · exact (hm j i h).symm
    · intro hadj
      by_cases h1 : m i j = true
      · exact Or.inl h1
      · by_cases h2 : m j i = true
        · exact Or.inr h2
        · exact absurd hadj (hrev i j hij h1 h2)

private lemma false_of_hasObs_symMat {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {k : ℕ} (v : Fin k → V) (hinj : Function.Injective v) (m : Fin k → Fin k → Bool)
    (l : List (Bool × Fin k × Fin k × Fin k × Fin k × Fin k))
    (hl : hasObs (symMat m) l = true)
    (hm : ∀ i j : Fin k, m i j = true → Gᶜ.Adj (v i) (v j))
    (hrev : ∀ i j : Fin k, i ≠ j → m i j ≠ true → m j i ≠ true → ¬ Gᶜ.Adj (v i) (v j)) :
    False :=
  false_of_hasObs hP5 hKite v hinj _ (symMat_eq_iff' v m hm hrev) l hl

private lemma symMat_eq_iff_skip7' {V : Type*} {G : _root_.SimpleGraph V}
    (skip : Fin 7) (v : Fin 7 → V) (m : Fin 7 → Fin 7 → Bool)
    (hm : ∀ i j : Fin 7, i ≠ skip → j ≠ skip → m i j = true → Gᶜ.Adj (v i) (v j))
    (hrev : ∀ i j : Fin 7, i ≠ skip → j ≠ skip → i ≠ j →
      m i j ≠ true → m j i ≠ true → ¬ Gᶜ.Adj (v i) (v j)) :
    ∀ i j : Fin 7, i ≠ skip → j ≠ skip → (symMat m i j = true ↔ Gᶜ.Adj (v i) (v j)) := by
  intro i j hi hj
  by_cases hij : i = j
  · subst hij
    simp [symMat]
  · simp only [symMat, beq_iff_eq, hij, ↓reduceIte, Bool.or_eq_true]
    constructor
    · rintro (h | h)
      · exact hm i j hi hj h
      · exact (hm j i hj hi h).symm
    · intro hadj
      by_cases h1 : m i j = true
      · exact Or.inl h1
      · by_cases h2 : m j i = true
        · exact Or.inr h2
        · exact absurd hadj (hrev i j hi hj hij h1 h2)

private lemma false_of_hasObs_symMat_skip7 {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (skip : Fin 7) (v : Fin 7 → V) (hinj : Function.Injective v) (m : Fin 7 → Fin 7 → Bool)
    (l : List (Bool × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7))
    (hl : hasObs (symMat m) l = true)
    (hl_bound : l.all (fun t ↦ t.2.1 != skip && t.2.2.1 != skip && t.2.2.2.1 != skip &&
      t.2.2.2.2.1 != skip && t.2.2.2.2.2 != skip) = true)
    (hm : ∀ i j : Fin 7, i ≠ skip → j ≠ skip → m i j = true → Gᶜ.Adj (v i) (v j))
    (hrev : ∀ i j : Fin 7, i ≠ skip → j ≠ skip → i ≠ j →
      m i j ≠ true → m j i ≠ true → ¬ Gᶜ.Adj (v i) (v j)) : False :=
  false_of_hasObs_skip7 hP5 hKite skip v hinj _
    (symMat_eq_iff_skip7' skip v m hm hrev) l hl hl_bound

private lemma exists_sep_compl_M {V : Type*} {G : _root_.SimpleGraph V}
    (hP : Gᶜ.IsPrimeGraph) (M : Set V) {g0 g1 g2 : V}
    (hg0M : g0 ∈ M) (hg2M : g2 ∈ M) (hg1_notM : g1 ∉ M)
    (hg0g2_ne : g0 ≠ g2) (hg0g2_na : ¬ Gᶜ.Adj g0 g2) :
    ∃ x u v : V, x ∉ M ∧ u ∈ M ∧ v ∈ M ∧ u ≠ v ∧ ¬ Gᶜ.Adj u v ∧
      Gᶜ.Adj x u ∧ ¬ Gᶜ.Adj x v := by
  classical
  let c₀ : (Gᶜᶜ.induce M).ConnectedComponent := (Gᶜᶜ.induce M).connectedComponentMk ⟨g0, hg0M⟩
  let C : Set V := {v : V | ∃ hv : v ∈ M, (Gᶜᶜ.induce M).connectedComponentMk ⟨v, hv⟩ = c₀}
  have hg0C : g0 ∈ C := ⟨hg0M, rfl⟩
  have hg2C : g2 ∈ C := ⟨hg2M, ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable (show (Gᶜᶜ.induce M).Adj ⟨g2, hg2M⟩ ⟨g0, hg0M⟩ from
      ⟨hg0g2_ne.symm, fun h ↦ hg0g2_na h.symm⟩))⟩
  have hC_sub_M : C ⊆ M := fun _ hv ↦ hv.1
  have hCn : C.Nontrivial := ⟨g0, hg0C, g2, hg2C, hg0g2_ne⟩
  have hCu : C ≠ Set.univ := fun hu ↦ hg1_notM (hC_sub_M (hu ▸ Set.mem_univ g1))
  have hCconn : (Gᶜᶜ.induce C).Connected := connected_induce_connectedComponentMk Gᶜᶜ hg0M
  obtain ⟨x, hxC, u, huC, v, hvC, huv, hxu, hnxv⟩ :=
    exists_walk_sep_compl_of_isPrimeGraph hP hCn hCu hCconn
  have huM := hC_sub_M huC
  have hvM := hC_sub_M hvC
  have hx_notM : x ∉ M := fun hxM ↦ hxC ⟨hxM, by
    exact absurd (Classical.byContradiction fun hna : ¬ Gᶜ.Adj x v ↦ by
      have hxvC : (Gᶜᶜ.induce M).Adj ⟨x, hxM⟩ ⟨v, hvM⟩ :=
        ⟨fun h ↦ hxC ((by simpa using h : x = v) ▸ hvC), hna⟩
      have hcomp := (ConnectedComponent.eq.mpr hxvC.reachable).trans hvC.2
      exact hxC ⟨hxM, hcomp⟩) hnxv⟩
  exact ⟨x, u, v, hx_notM, huM, hvM, huv.1, huv.2, hxu, hnxv⟩

private lemma inj8_c4_zw {V : Type*} {f : Fin 4 → V} (hinj_f : Function.Injective f)
    {z v5 v6 w : V}
    (hzf : ∀ i : Fin 4, z ≠ f i) (hv5f : ∀ i : Fin 4, v5 ≠ f i) (hv6f : ∀ i : Fin 4, v6 ≠ f i)
    (hv5_ne_z : v5 ≠ z) (hv6_ne_z : v6 ≠ z) (hv5_ne_v6 : v5 ≠ v6)
    (hwf0 : w ≠ f 0) (hwf1 : w ≠ f 1) (hwf2 : w ≠ f 2) (hwf3 : w ≠ f 3)
    (hwz : w ≠ z) (hw5 : w ≠ v5) (hw6 : w ≠ v6) :
    Function.Injective ![f 0, f 1, f 2, f 3, z, v5, v6, w] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | dsimp at hij
      first
      | exact absurd hij (hinj_f.ne (by decide))
      | exact absurd hij (hzf _).symm | exact absurd hij (hzf _)
      | exact absurd hij (hv5f _).symm | exact absurd hij (hv5f _)
      | exact absurd hij (hv6f _).symm | exact absurd hij (hv6f _)
      | exact absurd hij hv5_ne_z.symm | exact absurd hij hv5_ne_z
      | exact absurd hij hv6_ne_z.symm | exact absurd hij hv6_ne_z
      | exact absurd hij hv5_ne_v6 | exact absurd hij hv5_ne_v6.symm
      | exact absurd hij hwf0 | exact absurd hij hwf0.symm
      | exact absurd hij hwf1 | exact absurd hij hwf1.symm
      | exact absurd hij hwf2 | exact absurd hij hwf2.symm
      | exact absurd hij hwf3 | exact absurd hij hwf3.symm
      | exact absurd hij hwz | exact absurd hij hwz.symm
      | exact absurd hij hw5 | exact absurd hij hw5.symm
      | exact absurd hij hw6 | exact absurd hij hw6.symm

private lemma inj8_S5 {V : Type*} {g1 g3 z4 v5 v6 u v x : V}
    (h13 : g1 ≠ g3) (h14 : g1 ≠ z4) (h15 : g1 ≠ v5) (h16 : g1 ≠ v6)
    (h34 : g3 ≠ z4) (h35 : g3 ≠ v5) (h36 : g3 ≠ v6)
    (h45 : z4 ≠ v5) (h46 : z4 ≠ v6) (h56 : v5 ≠ v6)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v)
    (huS : u ∉ ({g1, g3, z4, v5, v6} : Set V))
    (hvS : v ∉ ({g1, g3, z4, v5, v6} : Set V))
    (hxS : x ∉ ({g1, g3, z4, v5, v6} : Set V)) :
    Function.Injective ![g1, g3, z4, v5, v6, u, v, x] := by
  have hu : u ≠ g1 ∧ u ≠ g3 ∧ u ≠ z4 ∧ u ≠ v5 ∧ u ≠ v6 := by simpa [not_or] using huS
  have hv : v ≠ g1 ∧ v ≠ g3 ∧ v ≠ z4 ∧ v ≠ v5 ∧ v ≠ v6 := by simpa [not_or] using hvS
  have hx : x ≠ g1 ∧ x ≠ g3 ∧ x ≠ z4 ∧ x ≠ v5 ∧ x ≠ v6 := by simpa [not_or] using hxS
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | dsimp at hij
      first
      | exact absurd hij h13 | exact absurd hij h13.symm
      | exact absurd hij h14 | exact absurd hij h14.symm
      | exact absurd hij h15 | exact absurd hij h15.symm
      | exact absurd hij h16 | exact absurd hij h16.symm
      | exact absurd hij h34 | exact absurd hij h34.symm
      | exact absurd hij h35 | exact absurd hij h35.symm
      | exact absurd hij h36 | exact absurd hij h36.symm
      | exact absurd hij h45 | exact absurd hij h45.symm
      | exact absurd hij h46 | exact absurd hij h46.symm
      | exact absurd hij h56 | exact absurd hij h56.symm
      | exact absurd hij huv | exact absurd hij huv.symm
      | exact absurd hij hxu.symm | exact absurd hij hxu
      | exact absurd hij hxv.symm | exact absurd hij hxv
      | exact absurd hij hu.1 | exact absurd hij hu.1.symm
      | exact absurd hij hu.2.1 | exact absurd hij hu.2.1.symm
      | exact absurd hij hu.2.2.1 | exact absurd hij hu.2.2.1.symm
      | exact absurd hij hu.2.2.2.1 | exact absurd hij hu.2.2.2.1.symm
      | exact absurd hij hu.2.2.2.2 | exact absurd hij hu.2.2.2.2.symm
      | exact absurd hij hv.1 | exact absurd hij hv.1.symm
      | exact absurd hij hv.2.1 | exact absurd hij hv.2.1.symm
      | exact absurd hij hv.2.2.1 | exact absurd hij hv.2.2.1.symm
      | exact absurd hij hv.2.2.2.1 | exact absurd hij hv.2.2.2.1.symm
      | exact absurd hij hv.2.2.2.2 | exact absurd hij hv.2.2.2.2.symm
      | exact absurd hij hx.1 | exact absurd hij hx.1.symm
      | exact absurd hij hx.2.1 | exact absurd hij hx.2.1.symm
      | exact absurd hij hx.2.2.1 | exact absurd hij hx.2.2.1.symm
      | exact absurd hij hx.2.2.2.1 | exact absurd hij hx.2.2.2.1.symm
      | exact absurd hij hx.2.2.2.2 | exact absurd hij hx.2.2.2.2.symm

private lemma bool_subcaseC_v5 (b0 b2 b3 : Bool) :
    hasObs (symMat fun i j : Fin 7 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 => true
      | 5, 0 => b0 | 5, 2 => b2 | 5, 3 => b3 | 5, 4 => true
      | _, _ => false)
      [(true, 0, 5, 1, 3, 4), (true, 0, 2, 5, 1, 3),
       (true, 0, 2, 5, 3, 4), (true, 2, 0, 5, 3, 4)] = true ∨
    (b0 = false ∧ b2 = false ∧ b3 = false) ∨
    (b0 = true ∧ b2 = true) := by
  revert b0 b2 b3; decide

private lemma bool_subcaseC_v6 (b0 b2 b3 : Bool) :
    hasObs (symMat fun i j : Fin 7 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 => true
      | 6, 0 => b0 | 6, 1 => true | 6, 2 => b2 | 6, 3 => b3
      | _, _ => false)
      [(true, 0, 6, 4, 3, 1), (true, 0, 2, 6, 3, 1),
       (true, 0, 2, 6, 4, 3), (true, 1, 3, 6, 0, 2)] = true ∨
    (b0 = false ∧ b2 = false ∧ b3 = false) ∨
    (b0 = true ∧ b2 = true) := by
  revert b0 b2 b3; decide

private lemma bool_subcaseC_56 (b50 b52 b53 b60 b62 b63 e56 : Bool)
    (h5 : (!b50 && !b52 && !b53) || (b50 && b52) = true)
    (h6 : (!b60 && !b62 && !b63) || (b60 && b62) = true) :
    hasObs (symMat fun i j : Fin 7 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 => true
      | 5, 0 => b50 | 5, 2 => b52 | 5, 3 => b53 | 5, 4 => true
      | 6, 0 => b60 | 6, 1 => true | 6, 2 => b62 | 6, 3 => b63
      | 5, 6 => e56
      | _, _ => false)
      [(true, 0, 5, 3, 4, 6), (true, 0, 6, 3, 1, 5), (false, 1, 3, 6, 0, 5),
       (true, 1, 5, 0, 6, 4), (false, 4, 3, 5, 0, 6), (true, 5, 1, 3, 4, 6)] = true ∨
    (!b50 && !b52 && !b53 && b60 && b62 && b63 && !e56) = true ∨
    (b50 && b52 && b53 && !b60 && !b62 && !b63 && !e56) = true ∨
    (!b50 && !b52 && !b53 && !b60 && !b62 && !b63 && !e56) = true ∨
    (!b50 && !b52 && !b53 && b60 && b62 && !b63 && e56) = true ∨
    (b50 && b52 && !b53 && !b60 && !b62 && !b63 && e56) = true ∨
    (b50 && b52 && b60 && b62 && !(b53 && b63 && e56)) = true := by
  revert b50 b52 b53 b60 b62 b63 e56 h5 h6; decide

private lemma bool_subcaseC_w54 (w0 w1 w2 w3 w6 : Bool)
    (hc4 : !((w0 && w1 && !w2 && !w3) || (!w0 && w1 && w2 && !w3) ||
      (!w0 && !w1 && w2 && w3) || (w0 && !w1 && !w2 && w3)) = true) :
    hasObs (symMat fun i j : Fin 8 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 => true
      | 5, 4 => true
      | 6, 0 | 6, 1 | 6, 2 | 6, 3 => true
      | 7, 0 => w0 | 7, 1 => w1 | 7, 2 => w2 | 7, 3 => w3 | 7, 5 => true | 7, 6 => w6
      | _, _ => false)
      [(false, 5, 0, 7, 4, 2), (true, 0, 5, 1, 7, 4), (true, 0, 5, 3, 4, 7),
       (true, 2, 5, 6, 4, 7), (true, 0, 7, 4, 3, 1), (true, 2, 5, 1, 7, 4),
       (false, 6, 4, 3, 1, 7)] = true := by
  revert w0 w1 w2 w3 w6 hc4; decide

private lemma bool_subcaseC_both0_false (u5 u6 x0 x1 x2 x3 x4 : Bool)
    (hcfg : !(u5 && u6) = true)
    (hx_ne : !((x0 == true) && (x1 == true) && (x2 == true) && (x3 == u5) && (x4 == u6)) = true) :
    hasObs (symMat fun i j : Fin 8 ↦ match i, j with
      | 0, 2 | 0, 4 | 2, 3 => true
      | 3, 4 => u5 || u6
      | 5, 0 | 5, 1 | 5, 2 | 6, 0 | 6, 1 | 6, 2 => true
      | 5, 3 | 6, 3 => u5 | 5, 4 | 6, 4 => u6
      | 7, 5 => true
      | 7, 0 => x0 | 7, 1 => x1 | 7, 2 => x2 | 7, 3 => x3 | 7, 4 => x4
      | _, _ => false)
      [(true, 2, 1, 7, 6, 5), (true, 1, 2, 7, 6, 5), (true, 2, 1, 0, 7, 6), (true, 0, 1, 7, 6, 5),
       (false, 5, 6, 7, 2, 3), (false, 7, 0, 3, 5, 1), (true, 7, 6, 4, 1, 0),
       (true, 2, 1, 3, 6, 7), (true, 2, 4, 7, 3, 0), (false, 0, 1, 4, 5, 7),
       (false, 7, 2, 4, 5, 1)] = true := by
  revert u5 u6 x0 x1 x2 x3 x4 hcfg hx_ne; decide

private lemma bool_subcaseC_both0_true (e53 e63 e56 x1 x3 x4 x5 x6 : Bool)
    (hcfg : !(e53 && e63 && e56) = true)
    (hx_ne :
      !((x1 == true) && (x3 == true) && (x4 == true) && (x5 == true) && (x6 == true)) = true)
    (hx_nemp : (x1 || x3 || x4 || x5 || x6) = true) :
    hasObs (symMat fun i j : Fin 8 ↦ match i, j with
      | 0, 1 | 0, 3 | 0, 4 | 0, 5 | 0, 6 => true
      | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 => true
      | 1, 4 | 1, 6 | 4, 5 => true
      | 5, 6 => e56 | 5, 3 => e53 | 6, 3 => e63
      | 7, 0 => true | 7, 1 => x1 | 7, 3 => x3 | 7, 4 => x4 | 7, 5 => x5 | 7, 6 => x6
      | _, _ => false)
      [(true, 6, 4, 7, 2, 0), (true, 4, 6, 7, 2, 0), (true, 0, 2, 7, 1, 5),
       (true, 0, 2, 7, 5, 1), (true, 4, 3, 7, 2, 0), (true, 0, 2, 7, 4, 3),
       (true, 2, 7, 1, 3, 4), (true, 0, 2, 7, 3, 1)] = true := by
  revert e53 e63 e56 x1 x3 x4 x5 x6 hcfg hx_ne hx_nemp; decide

private lemma bool_subcaseC_w61_full (w0 w2 w3 w4 w5 : Bool)
    (hc4 : !((!w0 && w2 && w3) || (w0 && !w2 && w3)) = true) :
    hasObs (symMat fun i j : Fin 8 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 => true
      | 5, 0 | 5, 2 | 5, 3 | 5, 4 => true
      | 6, 1 => true
      | 7, 0 => w0 | 7, 2 => w2 | 7, 3 => w3 | 7, 4 => w4 | 7, 5 => w5 | 7, 6 => true
      | _, _ => false)
      [(false, 6, 0, 7, 1, 2), (true, 2, 6, 4, 7, 1), (true, 4, 6, 5, 1, 7),
       (false, 5, 7, 3, 4, 1), (false, 7, 3, 6, 0, 4), (true, 7, 1, 3, 6, 2)] = true := by
  revert w0 w2 w3 w4 w5 hc4; decide

/-- Boolean formulation forbidding attachment to exactly two adjacent vertices of an induced
`C_4`. -/
theorem c4_all_bool_avoid_compl {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    {f : Fin 4 → V}
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3))
    (x : V) (b0 b1 b2 b3 : Bool)
    (hb0 : b0 = true ↔ Gᶜ.Adj x (f 0)) (hb1 : b1 = true ↔ Gᶜ.Adj x (f 1))
    (hb2 : b2 = true ↔ Gᶜ.Adj x (f 2)) (hb3 : b3 = true ↔ Gᶜ.Adj x (f 3)) :
    !((b0 && b1 && !b2 && !b3) || (!b0 && b1 && b2 && !b3) ||
      (!b0 && !b1 && b2 && b3) || (b0 && !b1 && !b2 && b3)) = true := by
  have hc := c4_classify_attach_compl hP5 h01 h12 h23 h30 hn02 hn13 x
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals first
    | decide
    | exact absurd ⟨hb0.mp rfl, hb1.mp rfl,
        fun h ↦ Bool.false_ne_true (hb2.mpr h), fun h ↦ Bool.false_ne_true (hb3.mpr h)⟩ hc.1
    | exact absurd ⟨hb1.mp rfl, hb2.mp rfl,
        fun h ↦ Bool.false_ne_true (hb3.mpr h), fun h ↦ Bool.false_ne_true (hb0.mpr h)⟩ hc.2.1
    | exact absurd ⟨hb2.mp rfl, hb3.mp rfl,
        fun h ↦ Bool.false_ne_true (hb0.mpr h), fun h ↦ Bool.false_ne_true (hb1.mpr h)⟩ hc.2.2.1
    | exact absurd ⟨hb3.mp rfl, hb0.mp rfl,
        fun h ↦ Bool.false_ne_true (hb1.mpr h), fun h ↦ Bool.false_ne_true (hb2.mpr h)⟩ hc.2.2.2

private lemma c4_subcaseC_kill_w54 {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hndom : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G.neighborSet u ⊆ G.neighborSet v))
    {f : Fin 4 → V} (hinj_f : Function.Injective f)
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3))
    {z v5 v6 : V}
    (hzf : ∀ i : Fin 4, z ≠ f i) (hv5f : ∀ i : Fin 4, v5 ≠ f i) (hv6f : ∀ i : Fin 4, v6 ≠ f i)
    (hv5z : Gᶜ.Adj v5 z) (hz6 : Gᶜ.Adj v6 (f 0)) (hv6_ne_z : v6 ≠ z) (hv5_ne_v6 : v5 ≠ v6)
    (hz0 : Gᶜ.Adj z (f 0)) (hz1 : Gᶜ.Adj z (f 1)) (hz2 : Gᶜ.Adj z (f 2)) (hnz3 : ¬ Gᶜ.Adj z (f 3))
    (hnv50 : ¬ Gᶜ.Adj v5 (f 0)) (hnv51 : ¬ Gᶜ.Adj v5 (f 1))
    (hnv52 : ¬ Gᶜ.Adj v5 (f 2)) (hnv53 : ¬ Gᶜ.Adj v5 (f 3))
    (hv61 : Gᶜ.Adj v6 (f 1)) (hv62 : Gᶜ.Adj v6 (f 2)) (hv63 : Gᶜ.Adj v6 (f 3))
    (hn56 : ¬ Gᶜ.Adj v5 v6) (hnz6 : ¬ Gᶜ.Adj z v6) : False := by
  classical
  obtain ⟨w, hwz, hw5, hnw4⟩ := exists_adj_compl_of_not_neighborSet_subset hndom hv5z
  have hwf0 : w ≠ f 0 := fun h ↦ hnw4 (h ▸ hz0)
  have hwf1 : w ≠ f 1 := fun h ↦ hnw4 (h ▸ hz1)
  have hwf2 : w ≠ f 2 := fun h ↦ hnw4 (h ▸ hz2)
  by_cases hwf3 : w = f 3
  · subst hwf3; exact hnv53 hw5
  · have hv8_inj : Function.Injective ![f 0, f 1, f 2, f 3, z, v5, v6, w] :=
      inj8_c4_zw hinj_f hzf hv5f hv6f (Gᶜ.ne_of_adj hv5z) hv6_ne_z hv5_ne_v6
        hwf0 hwf1 hwf2 hwf3 hwz (Gᶜ.ne_of_adj hw5).symm (fun h ↦ hn56 (h ▸ hw5))
    let w0 := decide (Gᶜ.Adj w (f 0))
    let w1 := decide (Gᶜ.Adj w (f 1))
    let w2 := decide (Gᶜ.Adj w (f 2))
    let w3 := decide (Gᶜ.Adj w (f 3))
    let w6 := decide (Gᶜ.Adj w v6)
    have hnw4' : ¬ Gᶜ.Adj w z := fun h ↦ hnw4 h.symm
    have hcw := c4_all_bool_avoid_compl hP5 h01 h12 h23 h30 hn02 hn13 w w0 w1 w2 w3
      (by simp [w0]) (by simp [w1]) (by simp [w2]) (by simp [w3])
    let m8 : Fin 8 → Fin 8 → Bool := fun a b ↦ match a, b with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 => true
      | 5, 4 => true
      | 6, 0 | 6, 1 | 6, 2 | 6, 3 => true
      | 7, 0 => w0 | 7, 1 => w1 | 7, 2 => w2 | 7, 3 => w3 | 7, 5 => true | 7, 6 => w6
      | _, _ => false
    refine false_of_hasObs_symMat hP5 hKite ![f 0, f 1, f 2, f 3, z, v5, v6, w] hv8_inj m8 _
      (bool_subcaseC_w54 w0 w1 w2 w3 w6 hcw) (fun i j h ↦ ?_) (fun i j hij h1 h2 hadj ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [m8] at h <;> dsimp at h ⊢
      all_goals first
        | exact False.elim (Bool.false_ne_true h)
        | exact h01 | exact h12 | exact h23 | exact h30
        | exact hz0 | exact hz1 | exact hz2 | exact hv5z
        | exact hz6 | exact hv61 | exact hv62 | exact hv63 | exact hw5.symm
        | exact of_decide_eq_true h
    · fin_cases i <;> fin_cases j <;> dsimp only [m8] at h1 h2 <;> dsimp at hadj hij
      all_goals first
        | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
        | exact hn02 hadj | exact hn02 hadj.symm
        | exact hn13 hadj | exact hn13 hadj.symm
        | exact hnz3 hadj | exact hnz3 hadj.symm
        | exact hnv50 hadj | exact hnv50 hadj.symm
        | exact hnv51 hadj | exact hnv51 hadj.symm
        | exact hnv52 hadj | exact hnv52 hadj.symm
        | exact hnv53 hadj | exact hnv53 hadj.symm
        | exact hn56 hadj | exact hn56 hadj.symm
        | exact hnz6 hadj | exact hnz6 hadj.symm
        | exact hnw4' hadj | exact hnw4' hadj.symm
        | exact h1 (decide_eq_true hadj)
        | exact h2 (decide_eq_true hadj.symm)

private lemma c4_subcaseC_kill_w61 {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hndom : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G.neighborSet u ⊆ G.neighborSet v))
    {f : Fin 4 → V} (hinj_f : Function.Injective f)
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3))
    {z v5 v6 : V}
    (hzf : ∀ i : Fin 4, z ≠ f i) (hv5f : ∀ i : Fin 4, v5 ≠ f i) (hv6f : ∀ i : Fin 4, v6 ≠ f i)
    (hv5z : Gᶜ.Adj v5 z) (hv6_ne_z : v6 ≠ z) (hv5_ne_v6 : v5 ≠ v6)
    (hz0 : Gᶜ.Adj z (f 0)) (hz1 : Gᶜ.Adj z (f 1)) (hz2 : Gᶜ.Adj z (f 2)) (hnz3 : ¬ Gᶜ.Adj z (f 3))
    (hv50 : Gᶜ.Adj v5 (f 0)) (hnv51 : ¬ Gᶜ.Adj v5 (f 1))
    (hv52 : Gᶜ.Adj v5 (f 2)) (hv53 : Gᶜ.Adj v5 (f 3))
    (hnv60 : ¬ Gᶜ.Adj v6 (f 0)) (hv61 : Gᶜ.Adj v6 (f 1))
    (hnv62 : ¬ Gᶜ.Adj v6 (f 2)) (hnv63 : ¬ Gᶜ.Adj v6 (f 3))
    (hn56 : ¬ Gᶜ.Adj v5 v6) (hn6z : ¬ Gᶜ.Adj v6 z) : False := by
  classical
  obtain ⟨w, hwf1, hw6, hnw1⟩ := exists_adj_compl_of_not_neighborSet_subset hndom hv61
  have hwf0 : w ≠ f 0 := fun h ↦ hnw1 (h ▸ h01.symm)
  have hwf2 : w ≠ f 2 := fun h ↦ hnw1 (h ▸ h12)
  by_cases hwf3 : w = f 3
  · subst hwf3; exact hnv63 hw6
  · have hv8_inj : Function.Injective ![f 0, f 1, f 2, f 3, z, v5, v6, w] :=
      inj8_c4_zw hinj_f hzf hv5f hv6f (Gᶜ.ne_of_adj hv5z) hv6_ne_z hv5_ne_v6
        hwf0 hwf1 hwf2 hwf3 (fun h ↦ hnw1 (h ▸ hz1.symm))
        (fun h ↦ hn56 (h ▸ hw6.symm)) (Gᶜ.ne_of_adj hw6).symm
    let w0 := decide (Gᶜ.Adj w (f 0))
    let w2 := decide (Gᶜ.Adj w (f 2))
    let w3 := decide (Gᶜ.Adj w (f 3))
    let w4 := decide (Gᶜ.Adj w z)
    let w5 := decide (Gᶜ.Adj w v5)
    have hnw1' : ¬ Gᶜ.Adj w (f 1) := fun h ↦ hnw1 h.symm
    have hc4_w := c4_all_bool_avoid_compl hP5 h01 h12 h23 h30 hn02 hn13 w w0 false w2 w3
      (by simp [w0]) (by simp [hnw1']) (by simp [w2]) (by simp [w3])
    have hc4_w' : !((!w0 && w2 && w3) || (w0 && !w2 && w3)) = true := by
      simpa using hc4_w
    let m8 : Fin 8 → Fin 8 → Bool := fun a b ↦ match a, b with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 => true
      | 5, 0 | 5, 2 | 5, 3 | 5, 4 => true
      | 6, 1 => true
      | 7, 0 => w0 | 7, 2 => w2 | 7, 3 => w3 | 7, 4 => w4 | 7, 5 => w5 | 7, 6 => true
      | _, _ => false
    refine false_of_hasObs_symMat hP5 hKite ![f 0, f 1, f 2, f 3, z, v5, v6, w] hv8_inj m8 _
      (bool_subcaseC_w61_full w0 w2 w3 w4 w5 hc4_w') (fun i j h ↦ ?_)
      (fun i j hij h1 h2 hadj ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [m8] at h <;> dsimp at h ⊢
      all_goals first
        | exact False.elim (Bool.false_ne_true h)
        | exact h01 | exact h12 | exact h23 | exact h30
        | exact hz0 | exact hz1 | exact hz2
        | exact hv50 | exact hv52 | exact hv53 | exact hv5z | exact hv61 | exact hw6.symm
        | exact of_decide_eq_true h
    · fin_cases i <;> fin_cases j <;> dsimp only [m8] at h1 h2 <;> dsimp at hadj hij
      all_goals first
        | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
        | exact hn02 hadj | exact hn02 hadj.symm
        | exact hn13 hadj | exact hn13 hadj.symm
        | exact hnz3 hadj | exact hnz3 hadj.symm
        | exact hnv51 hadj | exact hnv51 hadj.symm
        | exact hnv60 hadj | exact hnv60 hadj.symm
        | exact hnv62 hadj | exact hnv62 hadj.symm
        | exact hnv63 hadj | exact hnv63 hadj.symm
        | exact hn56 hadj | exact hn56 hadj.symm
        | exact hn6z hadj | exact hn6z hadj.symm
        | exact hnw1' hadj | exact hnw1' hadj.symm
        | exact h1 (decide_eq_true hadj)
        | exact h2 (decide_eq_true hadj.symm)

private lemma c4_subcaseC_both0_false {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hP : Gᶜ.IsPrimeGraph)
    {g1 g3 z4 v5 v6 : V}
    (hg1_ne_g3 : g1 ≠ g3) (hg1_ne_v5 : g1 ≠ v5) (hg3_ne_z4 : g3 ≠ z4) (hg3_ne_v5 : g3 ≠ v5)
    (hg3_ne_v6 : g3 ≠ v6) (hz4_ne_v6 : z4 ≠ v6) (hv5_ne_v6 : v5 ≠ v6)
    (hg1z4 : Gᶜ.Adj g1 z4) (hg1v6 : Gᶜ.Adj g1 v6) (hz4v5 : Gᶜ.Adj z4 v5)
    (hng1g3 : ¬ Gᶜ.Adj g1 g3) (hng1v5 : ¬ Gᶜ.Adj g1 v5)
    (hng3z4 : ¬ Gᶜ.Adj g3 z4) (hnz4v6 : ¬ Gᶜ.Adj z4 v6)
    (hng3v5 : ¬ Gᶜ.Adj v5 g3) (hng3v6 : ¬ Gᶜ.Adj v6 g3)
    (u5 u6 : Bool) (hcfg : !(u5 && u6) = true)
    (he56_adj : (u5 || u6) = true ↔ Gᶜ.Adj v5 v6)
    {g0 g2 : V} (hg0g2_ne : g0 ≠ g2) (hg0g2_na : ¬ Gᶜ.Adj g0 g2)
    (hg0_S : Gᶜ.Adj g0 g1 ∧ Gᶜ.Adj g0 g3 ∧ Gᶜ.Adj g0 z4 ∧
      (u5 = true ↔ Gᶜ.Adj g0 v5) ∧ (u6 = true ↔ Gᶜ.Adj g0 v6))
    (hg2_S : Gᶜ.Adj g2 g1 ∧ Gᶜ.Adj g2 g3 ∧ Gᶜ.Adj g2 z4 ∧
      (u5 = true ↔ Gᶜ.Adj g2 v5) ∧ (u6 = true ↔ Gᶜ.Adj g2 v6)) : False := by
  classical
  let S : Set V := {g1, g3, z4, v5, v6}
  let M : Set V := {m : V | Gᶜ.Adj m g1 ∧ Gᶜ.Adj m g3 ∧ Gᶜ.Adj m z4 ∧
    (u5 = true ↔ Gᶜ.Adj m v5) ∧ (u6 = true ↔ Gᶜ.Adj m v6)}
  have hM_not_S : ∀ m ∈ M, m ∉ S := fun m hm hms ↦ by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hms
    rcases hms with rfl | rfl | rfl | rfl | rfl
    · exact Gᶜ.loopless.irrefl _ hm.1
    · exact Gᶜ.loopless.irrefl _ hm.2.1
    · exact Gᶜ.loopless.irrefl _ hm.2.2.1
    · exact hng1v5 hm.1.symm
    · exact hng3v6 hm.2.1
  have hg1_notM : g1 ∉ M := fun h ↦ hM_not_S g1 h (by simp [S])
  obtain ⟨x, u, v, hx_notM, huM, hvM, huv_ne, huv_na, hxu, hnxv⟩ :=
    exists_sep_compl_M hP M hg0_S hg2_S hg1_notM hg0g2_ne hg0g2_na
  have hx_notS : x ∉ S := fun hxS ↦ by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
    rcases hxS with rfl | rfl | rfl | rfl | rfl
    · exact hnxv hvM.1.symm
    · exact hnxv hvM.2.1.symm
    · exact hnxv hvM.2.2.1.symm
    · exact hnxv (hvM.2.2.2.1.mp (huM.2.2.2.1.mpr hxu.symm)).symm
    · exact hnxv (hvM.2.2.2.2.mp (huM.2.2.2.2.mpr hxu.symm)).symm
  let v8 : Fin 8 → V := ![g1, g3, z4, v5, v6, u, v, x]
  have hS_inj : Function.Injective v8 :=
    inj8_S5 hg1_ne_g3 (Gᶜ.ne_of_adj hg1z4) hg1_ne_v5 (Gᶜ.ne_of_adj hg1v6)
      hg3_ne_z4 hg3_ne_v5 hg3_ne_v6 (Gᶜ.ne_of_adj hz4v5) hz4_ne_v6 hv5_ne_v6
      huv_ne (Gᶜ.ne_of_adj hxu) (fun h ↦ hx_notM (h ▸ hvM))
      (hM_not_S u huM) (hM_not_S v hvM) hx_notS
  let x0 := decide (Gᶜ.Adj x g1)
  let x1 := decide (Gᶜ.Adj x g3)
  let x2 := decide (Gᶜ.Adj x z4)
  let x3 := decide (Gᶜ.Adj x v5)
  let x4 := decide (Gᶜ.Adj x v6)
  have hx_ne_bool :
      !((x0 == true) && (x1 == true) && (x2 == true) && (x3 == u5) && (x4 == u6)) = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hno
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hno
    rcases hno with ⟨⟨⟨⟨hx0t, hx1t⟩, hx2t⟩, hx3u⟩, hx4u⟩
    exact hx_notM ⟨of_decide_eq_true hx0t, of_decide_eq_true hx1t, of_decide_eq_true hx2t,
      ⟨fun h ↦ of_decide_eq_true (hx3u.trans h), fun h ↦ hx3u.symm.trans (decide_eq_true h)⟩,
      ⟨fun h ↦ of_decide_eq_true (hx4u.trans h), fun h ↦ hx4u.symm.trans (decide_eq_true h)⟩⟩
  have hu_v5 : u5 = true ↔ Gᶜ.Adj u v5 := huM.2.2.2.1
  have hu_v6 : u6 = true ↔ Gᶜ.Adj u v6 := huM.2.2.2.2
  have hv_v5 : u5 = true ↔ Gᶜ.Adj v v5 := hvM.2.2.2.1
  have hv_v6 : u6 = true ↔ Gᶜ.Adj v v6 := hvM.2.2.2.2
  let m8 : Fin 8 → Fin 8 → Bool := fun a b ↦ match a, b with
    | 0, 2 | 0, 4 | 2, 3 => true
    | 3, 4 => u5 || u6
    | 5, 0 | 5, 1 | 5, 2 | 6, 0 | 6, 1 | 6, 2 => true
    | 5, 3 | 6, 3 => u5 | 5, 4 | 6, 4 => u6
    | 7, 5 => true
    | 7, 0 => x0 | 7, 1 => x1 | 7, 2 => x2 | 7, 3 => x3 | 7, 4 => x4
    | _, _ => false
  refine false_of_hasObs_symMat hP5 hKite v8 hS_inj m8 _
    (bool_subcaseC_both0_false u5 u6 x0 x1 x2 x3 x4 hcfg hx_ne_bool)
    (fun i j h ↦ ?_) (fun i j hij h1 h2 hadj ↦ ?_)
  · fin_cases i <;> fin_cases j <;> dsimp only [m8, v8] at h ⊢
    all_goals first
      | exact False.elim (Bool.false_ne_true h)
      | exact hg1z4 | exact hg1v6 | exact hz4v5
      | exact he56_adj.mp h
      | exact huM.1 | exact huM.2.1 | exact huM.2.2.1 | exact hu_v5.mp h | exact hu_v6.mp h
      | exact hvM.1 | exact hvM.2.1 | exact hvM.2.2.1 | exact hv_v5.mp h | exact hv_v6.mp h
      | exact hxu
      | exact of_decide_eq_true h
  · fin_cases i <;> fin_cases j <;> dsimp only [m8] at h1 h2 <;> dsimp only [v8] at hadj hij
    all_goals first
      | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
      | exact hng1g3 hadj | exact hng1g3 hadj.symm
      | exact hng1v5 hadj | exact hng1v5 hadj.symm
      | exact hng3z4 hadj | exact hng3z4 hadj.symm
      | exact hnz4v6 hadj | exact hnz4v6 hadj.symm
      | exact hng3v5 hadj | exact hng3v5 hadj.symm
      | exact hng3v6 hadj | exact hng3v6 hadj.symm
      | exact huv_na hadj | exact huv_na hadj.symm
      | exact hnxv hadj | exact hnxv hadj.symm
      | exact h1 (he56_adj.mpr hadj) | exact h2 (he56_adj.mpr hadj.symm)
      | exact h1 (hu_v5.mpr hadj) | exact h2 (hu_v5.mpr hadj.symm)
      | exact h1 (hu_v6.mpr hadj) | exact h2 (hu_v6.mpr hadj.symm)
      | exact h1 (hv_v5.mpr hadj) | exact h2 (hv_v5.mpr hadj.symm)
      | exact h1 (hv_v6.mpr hadj) | exact h2 (hv_v6.mpr hadj.symm)
      | exact h1 (decide_eq_true hadj)
      | exact h2 (decide_eq_true hadj.symm)

private lemma c4_subcaseC_both0_true {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hP : Gᶜ.IsPrimeGraph)
    {g1 g3 z4 v5 v6 : V}
    (hg1_ne_g3 : g1 ≠ g3) (hg1_ne_v5 : g1 ≠ v5) (hg3_ne_z4 : g3 ≠ z4) (hg3_ne_v5 : g3 ≠ v5)
    (hg3_ne_v6 : g3 ≠ v6) (hz4_ne_v6 : z4 ≠ v6) (hv5_ne_v6 : v5 ≠ v6)
    (hg1z4 : Gᶜ.Adj g1 z4) (hg1v6 : Gᶜ.Adj g1 v6) (hz4v5 : Gᶜ.Adj z4 v5)
    (hng1g3 : ¬ Gᶜ.Adj g1 g3) (hng1v5 : ¬ Gᶜ.Adj g1 v5)
    (hng3z4 : ¬ Gᶜ.Adj g3 z4) (hnz4v6 : ¬ Gᶜ.Adj z4 v6)
    (e53 e63 e56 : Bool) (hcfg : !(e53 && e63 && e56) = true)
    (he53 : e53 = true ↔ Gᶜ.Adj v5 g3) (he63 : e63 = true ↔ Gᶜ.Adj v6 g3)
    (he56 : e56 = true ↔ Gᶜ.Adj v5 v6)
    {g0 g2 : V} (hg0g2_ne : g0 ≠ g2) (hg0g2_na : ¬ Gᶜ.Adj g0 g2)
    (hg0_S : Gᶜ.Adj g0 g1 ∧ Gᶜ.Adj g0 g3 ∧ Gᶜ.Adj g0 z4 ∧ Gᶜ.Adj g0 v5 ∧ Gᶜ.Adj g0 v6)
    (hg2_S : Gᶜ.Adj g2 g1 ∧ Gᶜ.Adj g2 g3 ∧ Gᶜ.Adj g2 z4 ∧ Gᶜ.Adj g2 v5 ∧ Gᶜ.Adj g2 v6) :
    False := by
  classical
  let S : Set V := {g1, g3, z4, v5, v6}
  let M : Set V :=
    {m : V | Gᶜ.Adj m g1 ∧ Gᶜ.Adj m g3 ∧ Gᶜ.Adj m z4 ∧ Gᶜ.Adj m v5 ∧ Gᶜ.Adj m v6}
  have hM_not_S : ∀ m ∈ M, m ∉ S := fun m hm hms ↦ by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hms
    rcases hms with rfl | rfl | rfl | rfl | rfl
    · exact Gᶜ.loopless.irrefl _ hm.1
    · exact Gᶜ.loopless.irrefl _ hm.2.1
    · exact Gᶜ.loopless.irrefl _ hm.2.2.1
    · exact Gᶜ.loopless.irrefl _ hm.2.2.2.1
    · exact Gᶜ.loopless.irrefl _ hm.2.2.2.2
  have hg1_notM : g1 ∉ M := fun h ↦ hM_not_S g1 h (by simp [S])
  obtain ⟨x, u, v, hx_notM, huM, hvM, huv_ne, huv_na, hxu, hnxv⟩ :=
    exists_sep_compl_M hP M hg0_S hg2_S hg1_notM hg0g2_ne hg0g2_na
  have hx_notS : x ∉ S := fun hxS ↦ by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
    rcases hxS with rfl | rfl | rfl | rfl | rfl
    · exact hnxv hvM.1.symm
    · exact hnxv hvM.2.1.symm
    · exact hnxv hvM.2.2.1.symm
    · exact hnxv hvM.2.2.2.1.symm
    · exact hnxv hvM.2.2.2.2.symm
  let v8 : Fin 8 → V := ![u, g1, v, g3, z4, v5, v6, x]
  have hS_inj : Function.Injective v8 := by
    have hbase : Function.Injective ![g1, g3, z4, v5, v6, u, v, x] :=
      inj8_S5 hg1_ne_g3 (Gᶜ.ne_of_adj hg1z4) hg1_ne_v5 (Gᶜ.ne_of_adj hg1v6)
        hg3_ne_z4 hg3_ne_v5 hg3_ne_v6 (Gᶜ.ne_of_adj hz4v5) hz4_ne_v6 hv5_ne_v6
        huv_ne (Gᶜ.ne_of_adj hxu) (fun h ↦ hx_notM (h ▸ hvM))
        (hM_not_S u huM) (hM_not_S v hvM) hx_notS
    have hperm : Function.Injective (![5, 0, 6, 1, 2, 3, 4, 7] : Fin 8 → Fin 8) := by decide
    have hv8_eq : v8 = ![g1, g3, z4, v5, v6, u, v, x] ∘ ![5, 0, 6, 1, 2, 3, 4, 7] := by
      ext i; fin_cases i <;> rfl
    exact hv8_eq ▸ hbase.comp hperm
  have hx_empty : ¬ Gᶜ.Adj x g1 ∧ ¬ Gᶜ.Adj x g3 ∧ ¬ Gᶜ.Adj x z4 ∧ ¬ Gᶜ.Adj x v5 ∧
      ¬ Gᶜ.Adj x v6 := by
    let x1 := decide (Gᶜ.Adj x g1)
    let x3 := decide (Gᶜ.Adj x g3)
    let x4 := decide (Gᶜ.Adj x z4)
    let x5 := decide (Gᶜ.Adj x v5)
    let x6 := decide (Gᶜ.Adj x v6)
    have hx_ne_bool :
        !((x1 == true) && (x3 == true) && (x4 == true) && (x5 == true) && (x6 == true)) = true := by
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hno
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hno
      rcases hno with ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩
      exact hx_notM ⟨of_decide_eq_true h1, of_decide_eq_true h3, of_decide_eq_true h4,
        of_decide_eq_true h5, of_decide_eq_true h6⟩
    by_contra hne
    have hx_nemp : (x1 || x3 || x4 || x5 || x6) = true := by
      by_contra h0
      simp only [Bool.or_eq_false_iff, Bool.not_eq_true] at h0
      rcases h0 with ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩
      exact hne ⟨of_decide_eq_false h1, of_decide_eq_false h3, of_decide_eq_false h4,
        of_decide_eq_false h5, of_decide_eq_false h6⟩
    let m8 : Fin 8 → Fin 8 → Bool := fun a b ↦ match a, b with
      | 0, 1 | 0, 3 | 0, 4 | 0, 5 | 0, 6 => true
      | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 => true
      | 1, 4 | 1, 6 | 4, 5 => true
      | 5, 6 => e56 | 5, 3 => e53 | 6, 3 => e63
      | 7, 0 => true | 7, 1 => x1 | 7, 3 => x3 | 7, 4 => x4 | 7, 5 => x5 | 7, 6 => x6
      | _, _ => false
    refine false_of_hasObs_symMat hP5 hKite v8 hS_inj m8 _
      (bool_subcaseC_both0_true e53 e63 e56 x1 x3 x4 x5 x6 hcfg hx_ne_bool hx_nemp)
      (fun i j h ↦ ?_) (fun i j hij h1 h2 hadj ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [m8, v8] at h ⊢
      all_goals first
        | exact False.elim (Bool.false_ne_true h)
        | exact huM.1 | exact huM.2.1 | exact huM.2.2.1 | exact huM.2.2.2.1 | exact huM.2.2.2.2
        | exact hvM.1 | exact hvM.2.1 | exact hvM.2.2.1 | exact hvM.2.2.2.1 | exact hvM.2.2.2.2
        | exact hg1z4 | exact hg1v6 | exact hz4v5
        | exact he56.mp h | exact he53.mp h | exact he63.mp h
        | exact hxu
        | exact of_decide_eq_true h
    · fin_cases i <;> fin_cases j <;> dsimp only [m8] at h1 h2 <;> dsimp only [v8] at hadj hij
      all_goals first
        | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
        | exact huv_na hadj | exact huv_na hadj.symm
        | exact hng1g3 hadj | exact hng1g3 hadj.symm
        | exact hng1v5 hadj | exact hng1v5 hadj.symm
        | exact hng3z4 hadj | exact hng3z4 hadj.symm
        | exact hnz4v6 hadj | exact hnz4v6 hadj.symm
        | exact hnxv hadj | exact hnxv hadj.symm
        | exact h1 (he56.mpr hadj) | exact h2 (he56.mpr hadj.symm)
        | exact h1 (he53.mpr hadj) | exact h2 (he53.mpr hadj.symm)
        | exact h1 (he63.mpr hadj) | exact h2 (he63.mpr hadj.symm)
        | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm)
  exact c4_no_T_edge_and_nonedge_compl hP5 hKite hP huv_ne huv_na hxu hnxv
    ⟨huM.1.symm, hvM.1.symm, fun h ↦ hx_empty.1 h.symm⟩
    ⟨huM.2.2.1.symm, hvM.2.2.1.symm, fun h ↦ hx_empty.2.2.1 h.symm⟩
    hg1z4
    ⟨huM.1.symm, hvM.1.symm, fun h ↦ hx_empty.1 h.symm⟩
    ⟨huM.2.1.symm, hvM.2.1.symm, fun h ↦ hx_empty.2.1 h.symm⟩
    hg1_ne_g3 hng1g3

/-- In a co-prime, non-dominated `(P_5, kite)`-free graph, no vertex attaches in `Gᶜ` to
`f 0, f 1, f 2` without attaching to `f 3`. -/
theorem c4_no_three_adj_compl {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hP : Gᶜ.IsPrimeGraph)
    (hndom : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G.neighborSet u ⊆ G.neighborSet v))
    {f : Fin 4 → V} (hinj_f : Function.Injective f)
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3))
    {z : V} (hz0 : Gᶜ.Adj z (f 0)) (hz1 : Gᶜ.Adj z (f 1))
    (hz2 : Gᶜ.Adj z (f 2)) (hnz3 : ¬ Gᶜ.Adj z (f 3)) : False := by
  classical
  have hzf : ∀ i : Fin 4, z ≠ f i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact Gᶜ.loopless.irrefl _ (h ▸ hz0)
    · exact Gᶜ.loopless.irrefl _ (h ▸ hz1)
    · exact Gᶜ.loopless.irrefl _ (h ▸ hz2)
    · exact hn13 (h ▸ hz1).symm
  obtain ⟨v5, hv5_ne_f1, hv5z, hv5f1⟩ := exists_adj_compl_of_not_neighborSet_subset hndom hz1
  obtain ⟨v6, hv6_ne_z, hv6f1, hv6z⟩ := exists_adj_compl_of_not_neighborSet_subset hndom hz1.symm
  have hv5f : ∀ i : Fin 4, v5 ≠ f i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact hv5f1 (h ▸ h01.symm)
    · exact hv5_ne_f1 h
    · exact hv5f1 (h ▸ h12)
    · exact hnz3 (h ▸ hv5z)
  have hv6f : ∀ i : Fin 4, v6 ≠ f i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact hv6z (h ▸ hz0)
    · exact Gᶜ.loopless.irrefl _ (h ▸ hv6f1.symm)
    · exact hv6z (h ▸ hz2)
    · exact hn13 (h ▸ hv6f1)
  have hv5_ne_v6 : v5 ≠ v6 := fun h ↦ hv6z (h ▸ hv5z)
  let v7 : Fin 7 → V := ![f 0, f 1, f 2, f 3, z, v5, v6]
  have hv7_inj : Function.Injective v7 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | dsimp [v7] at hij
        first
        | exact absurd hij (hinj_f.ne (by decide))
        | exact absurd hij (hzf _).symm | exact absurd hij (hzf _)
        | exact absurd hij (hv5f _).symm | exact absurd hij (hv5f _)
        | exact absurd hij (hv6f _).symm | exact absurd hij (hv6f _)
        | exact absurd hij (Gᶜ.ne_of_adj hv5z).symm | exact absurd hij (Gᶜ.ne_of_adj hv5z)
        | exact absurd hij hv6_ne_z.symm | exact absurd hij hv6_ne_z
        | exact absurd hij hv5_ne_v6 | exact absurd hij hv5_ne_v6.symm
  let b50 := decide (Gᶜ.Adj v5 (f 0))
  let b52 := decide (Gᶜ.Adj v5 (f 2))
  let b53 := decide (Gᶜ.Adj v5 (f 3))
  let b60 := decide (Gᶜ.Adj v6 (f 0))
  let b62 := decide (Gᶜ.Adj v6 (f 2))
  let b63 := decide (Gᶜ.Adj v6 (f 3))
  let e56 := decide (Gᶜ.Adj v5 v6)
  have hb5 : (!b50 && !b52 && !b53) || (b50 && b52) = true := by
    let m5 : Fin 7 → Fin 7 → Bool := fun a b ↦ match a, b with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 | 4, 0 | 4, 1 | 4, 2 | 5, 4 => true
      | 5, 0 => b50 | 5, 2 => b52 | 5, 3 => b53
      | _, _ => false
    rcases bool_subcaseC_v5 b50 b52 b53 with hobs | ⟨h0, h2, h3⟩ | ⟨h0, h2⟩
    · refine (false_of_hasObs_symMat_skip7 hP5 hKite 6 v7 hv7_inj m5
        [(true, 0, 5, 1, 3, 4), (true, 0, 2, 5, 1, 3),
         (true, 0, 2, 5, 3, 4), (true, 2, 0, 5, 3, 4)]
        hobs (by decide)
        (fun i j hi hj h ↦ ?_) (fun i j hi hj hij h1 h2 hadj ↦ ?_)).elim
      · fin_cases i <;> fin_cases j <;> dsimp only [m5, v7] at h ⊢
        all_goals first
          | exact absurd rfl hi | exact absurd rfl hj
          | exact False.elim (Bool.false_ne_true h)
          | exact h01 | exact h12 | exact h23 | exact h30 | exact hz0 | exact hz1 | exact hz2
          | exact hv5z.symm
          | exact of_decide_eq_true h
      · fin_cases i <;> fin_cases j <;> dsimp only [m5] at h1 h2 <;>
          dsimp only [v7] at hadj hij hi hj
        all_goals first
          | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij
          | exact h1 rfl | exact h2 rfl
          | exact hn02 hadj | exact hn02 hadj.symm
          | exact hn13 hadj | exact hn13 hadj.symm
          | exact hnz3 hadj | exact hnz3 hadj.symm
          | exact hv5f1 hadj | exact hv5f1 hadj.symm
          | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm)
    · simp [h0, h2, h3]
    · simp [h0, h2]
  have hb6 : (!b60 && !b62 && !b63) || (b60 && b62) = true := by
    let m6 : Fin 7 → Fin 7 → Bool := fun a b ↦ match a, b with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 | 4, 0 | 4, 1 | 4, 2 | 6, 1 => true
      | 6, 0 => b60 | 6, 2 => b62 | 6, 3 => b63
      | _, _ => false
    rcases bool_subcaseC_v6 b60 b62 b63 with hobs | ⟨h0, h2, h3⟩ | ⟨h0, h2⟩
    · refine (false_of_hasObs_symMat_skip7 hP5 hKite 5 v7 hv7_inj m6
        [(true, 0, 6, 4, 3, 1), (true, 0, 2, 6, 3, 1),
         (true, 0, 2, 6, 4, 3), (true, 1, 3, 6, 0, 2)]
        hobs (by decide)
        (fun i j hi hj h ↦ ?_) (fun i j hi hj hij h1 h2 hadj ↦ ?_)).elim
      · fin_cases i <;> fin_cases j <;> dsimp only [m6, v7] at h ⊢
        all_goals first
          | exact absurd rfl hi | exact absurd rfl hj
          | exact False.elim (Bool.false_ne_true h)
          | exact h01 | exact h12 | exact h23 | exact h30 | exact hz0 | exact hz1 | exact hz2
          | exact hv6f1.symm
          | exact of_decide_eq_true h
      · fin_cases i <;> fin_cases j <;> dsimp only [m6] at h1 h2 <;>
          dsimp only [v7] at hadj hij hi hj
        all_goals first
          | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij
          | exact h1 rfl | exact h2 rfl
          | exact hn02 hadj | exact hn02 hadj.symm
          | exact hn13 hadj | exact hn13 hadj.symm
          | exact hnz3 hadj | exact hnz3 hadj.symm
          | exact hv6z hadj | exact hv6z hadj.symm
          | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm)
    · simp [h0, h2, h3]
    · simp [h0, h2]
  let m56 : Fin 7 → Fin 7 → Bool := fun a b ↦ match a, b with
    | 0, 1 | 1, 2 | 2, 3 | 3, 0 | 4, 0 | 4, 1 | 4, 2 => true
    | 5, 0 => b50 | 5, 2 => b52 | 5, 3 => b53 | 5, 4 => true
    | 6, 0 => b60 | 6, 1 => true | 6, 2 => b62 | 6, 3 => b63
    | 5, 6 => e56
    | _, _ => false
  have hg02_ne : f 0 ≠ f 2 := hinj_f.ne (by decide)
  have hg1_ne_g3 : f 1 ≠ f 3 := hinj_f.ne (by decide)
  have kill_both0 : ∀ (u5 u6 : Bool), !(u5 && u6) = true →
      ((u5 || u6) = true ↔ Gᶜ.Adj v5 v6) →
      ¬ Gᶜ.Adj v5 (f 3) → ¬ Gᶜ.Adj v6 (f 3) →
      (u5 = true ↔ Gᶜ.Adj (f 0) v5) → (u6 = true ↔ Gᶜ.Adj (f 0) v6) →
      (u5 = true ↔ Gᶜ.Adj (f 2) v5) → (u6 = true ↔ Gᶜ.Adj (f 2) v6) → False :=
    fun u5 u6 hcfg he56' h53' h63' h05 h06 h25 h26 ↦
      c4_subcaseC_both0_false hP5 hKite hP hg1_ne_g3 (hv5f 1).symm (hzf 3).symm
        (hv5f 3).symm (hv6f 3).symm hv6_ne_z.symm hv5_ne_v6
        hz1.symm hv6f1 hv5z hn13 hv5f1 (fun h ↦ hnz3 h.symm) hv6z
        h53' h63' u5 u6 hcfg he56' hg02_ne hn02
        ⟨h01, h30.symm, hz0.symm, h05, h06⟩ ⟨h12.symm, h23, hz2.symm, h25, h26⟩
  rcases bool_subcaseC_56 b50 b52 b53 b60 b62 b63 e56 hb5 hb6 with
      hobs | hc1 | hc2 | hc3 | hc4 | hc5 | hc6
  · refine false_of_hasObs_symMat hP5 hKite v7 hv7_inj m56 _ hobs
      (fun i j h ↦ ?_) (fun i j hij h1 h2 hadj ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [m56, v7] at h ⊢
      all_goals first
        | exact False.elim (Bool.false_ne_true h)
        | exact h01 | exact h12 | exact h23 | exact h30 | exact hz0 | exact hz1 | exact hz2
        | exact hv5z.symm | exact hv6f1.symm
        | exact of_decide_eq_true h
    · fin_cases i <;> fin_cases j <;> dsimp only [m56] at h1 h2 <;> dsimp only [v7] at hadj hij
      all_goals first
        | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
        | exact hn02 hadj | exact hn02 hadj.symm
        | exact hn13 hadj | exact hn13 hadj.symm
        | exact hnz3 hadj | exact hnz3 hadj.symm
        | exact hv5f1 hadj | exact hv5f1 hadj.symm
        | exact hv6z hadj | exact hv6z hadj.symm
        | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc1
    rcases hc1 with ⟨⟨⟨⟨⟨⟨h50, h52⟩, h53⟩, h60⟩, h62⟩, h63⟩, h56⟩
    exact c4_subcaseC_kill_w54 hP5 hKite hndom hinj_f h01 h12 h23 h30 hn02 hn13 hzf hv5f hv6f
      hv5z.symm (of_decide_eq_true h60) hv6_ne_z hv5_ne_v6 hz0 hz1 hz2 hnz3
      (of_decide_eq_false h50) (fun h ↦ hv5f1 h.symm) (of_decide_eq_false h52)
      (of_decide_eq_false h53) hv6f1.symm
      (of_decide_eq_true h62) (of_decide_eq_true h63) (of_decide_eq_false h56) hv6z
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc2
    rcases hc2 with ⟨⟨⟨⟨⟨⟨h50, h52⟩, h53⟩, h60⟩, h62⟩, h63⟩, h56⟩
    exact c4_subcaseC_kill_w61 hP5 hKite hndom hinj_f h01 h12 h23 h30 hn02 hn13 hzf hv5f hv6f
      hv5z.symm hv6_ne_z hv5_ne_v6 hz0 hz1 hz2 hnz3
      (of_decide_eq_true h50) (fun h ↦ hv5f1 h.symm) (of_decide_eq_true h52)
      (of_decide_eq_true h53) (of_decide_eq_false h60) hv6f1.symm (of_decide_eq_false h62)
      (of_decide_eq_false h63) (of_decide_eq_false h56) (fun h ↦ hv6z h.symm)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc3
    rcases hc3 with ⟨⟨⟨⟨⟨⟨h50, h52⟩, h53⟩, h60⟩, h62⟩, h63⟩, h56⟩
    exact kill_both0 false false (by decide)
      ⟨fun h ↦ Bool.false_ne_true.elim (by simp at h), fun h ↦ absurd h (of_decide_eq_false h56)⟩
      (of_decide_eq_false h53) (of_decide_eq_false h63)
      ⟨fun h ↦ Bool.false_ne_true.elim h, fun h ↦ absurd h.symm (of_decide_eq_false h50)⟩
      ⟨fun h ↦ Bool.false_ne_true.elim h, fun h ↦ absurd h.symm (of_decide_eq_false h60)⟩
      ⟨fun h ↦ Bool.false_ne_true.elim h, fun h ↦ absurd h.symm (of_decide_eq_false h52)⟩
      ⟨fun h ↦ Bool.false_ne_true.elim h, fun h ↦ absurd h.symm (of_decide_eq_false h62)⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc4
    rcases hc4 with ⟨⟨⟨⟨⟨⟨h50, h52⟩, h53⟩, h60⟩, h62⟩, h63⟩, h56⟩
    exact kill_both0 false true (by decide)
      ⟨fun _ ↦ of_decide_eq_true h56, fun _ ↦ rfl⟩
      (of_decide_eq_false h53) (of_decide_eq_false h63)
      ⟨fun h ↦ Bool.false_ne_true.elim h, fun h ↦ absurd h.symm (of_decide_eq_false h50)⟩
      ⟨fun _ ↦ (of_decide_eq_true h60).symm, fun _ ↦ rfl⟩
      ⟨fun h ↦ Bool.false_ne_true.elim h, fun h ↦ absurd h.symm (of_decide_eq_false h52)⟩
      ⟨fun _ ↦ (of_decide_eq_true h62).symm, fun _ ↦ rfl⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc5
    rcases hc5 with ⟨⟨⟨⟨⟨⟨h50, h52⟩, h53⟩, h60⟩, h62⟩, h63⟩, h56⟩
    exact kill_both0 true false (by decide)
      ⟨fun _ ↦ of_decide_eq_true h56, fun _ ↦ rfl⟩
      (of_decide_eq_false h53) (of_decide_eq_false h63)
      ⟨fun _ ↦ (of_decide_eq_true h50).symm, fun _ ↦ rfl⟩
      ⟨fun h ↦ Bool.false_ne_true.elim h, fun h ↦ absurd h.symm (of_decide_eq_false h60)⟩
      ⟨fun _ ↦ (of_decide_eq_true h52).symm, fun _ ↦ rfl⟩
      ⟨fun h ↦ Bool.false_ne_true.elim h, fun h ↦ absurd h.symm (of_decide_eq_false h62)⟩
  · simp only [Bool.and_eq_true] at hc6
    rcases hc6 with ⟨⟨⟨⟨h50, h52⟩, h60⟩, h62⟩, h7⟩
    exact c4_subcaseC_both0_true hP5 hKite hP hg1_ne_g3 (hv5f 1).symm (hzf 3).symm
      (hv5f 3).symm (hv6f 3).symm hv6_ne_z.symm hv5_ne_v6
      hz1.symm hv6f1 hv5z hn13 hv5f1 (fun h ↦ hnz3 h.symm) hv6z
      b53 b63 e56 h7
      ⟨of_decide_eq_true, decide_eq_true⟩
      ⟨of_decide_eq_true, decide_eq_true⟩
      ⟨of_decide_eq_true, decide_eq_true⟩
      hg02_ne hn02
      ⟨h01, h30.symm, hz0.symm, (of_decide_eq_true h50).symm, (of_decide_eq_true h60).symm⟩
      ⟨h12.symm, h23, hz2.symm, (of_decide_eq_true h52).symm, (of_decide_eq_true h62).symm⟩

end ThreeAdjElimination

end PaperLib.SimpleGraph
