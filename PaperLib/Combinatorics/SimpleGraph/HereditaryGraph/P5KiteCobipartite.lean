/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.HereditaryGraph.P5Kite
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

import PaperLib.Combinatorics.StructuralDecomposition.ModularDecomposition
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.P5KiteObstructions
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.P5KiteElimination

/-!
# Co-Bipartiteness of Prime `(P_5, kite)`-Free Graphs Containing `2K_2`

This module proves that every prime, non-dominated `(P_5, kite)`-free finite simple graph
containing an induced `2K_2` has bipartite complement (Fouquet 1993; Brause–Geißer 2021).

Building on `PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.P5KiteObstructions` and
`PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.P5KiteElimination`, it rules out
`4`-vertex attachments in `Gᶜ` to the induced `C_4`, eliminates unattached components, and
partitions the vertices into two independent sets in `Gᶜ`.

## Main results

- `PaperLib.SimpleGraph.isBipartite_compl_of_twoK2_of_p5Kite`: every prime, `(P_5, kite)`-free
  finite simple graph with no dominated pair of non-adjacent vertices that contains an induced
  `2K_2` has bipartite complement.

## References

- C. Brause and M. Geißer, *On graphs without an induced path on 5 vertices and without an
  induced dart or kite*, Extended Abstracts of EUROCOMB 2021, *Trends in Mathematics* **14**,
  Birkhäuser (2021), 311–317, doi:10.1007/978-3-030-83823-2_49.
- J. L. Fouquet, *A strengthening of Ben Rebea's lemma*, J. Combin. Theory Ser. B **59** (1993),
  35–40, doi:10.1006/jctb.1993.1051.
* Shenwei Huang, Yiao Ju, T. Karthick, *Coloring ($P_5$, kite)-free graphs*, arXiv:2204.08631
  (2022) (source licensed under CC BY 4.0).

## Tags

simple graph, hereditary graph class, P5-free, kite-free, co-bipartite, modular decomposition
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CobipartiteHelpers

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
        rcases hnow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hab⟩, hbc⟩, hcd⟩, hae⟩, hbe⟩, hce⟩, hac⟩, had⟩, hbd⟩, hde⟩
        exact not_chair_of_mat hKite v hinj adj hadj hne hab hbc hcd hae hbe hce hac had hbd hde
      · change isHouse5 adj a b c d e = true at hnow
        simp only [isHouse5, Bool.and_eq_true, Bool.not_eq_true'] at hnow
        rcases hnow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hac⟩, had⟩, hae⟩, hbd⟩, hbe⟩, hce⟩
        exact not_house_of_mat hP5 v adj hadj hab hbc hcd hde hac had hae hbd hbe hce
    · exact ih hrest


private def symMat {k : ℕ} (m : Fin k → Fin k → Bool) : Fin k → Fin k → Bool :=
  fun i j ↦ if i == j then false else m i j || m j i

private lemma symMat_eq_iff {V : Type*} {G : _root_.SimpleGraph V}
    {k : ℕ} (v : Fin k → V) (m : Fin k → Fin k → Bool)
    (hm : ∀ i j : Fin k, m i j = true → Gᶜ.Adj (v i) (v j))
    (hrev : ∀ i j : Fin k, i ≠ j → Gᶜ.Adj (v i) (v j) → m i j = true ∨ m j i = true) :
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
    · exact hrev i j hij

private lemma symMat_eq_iff' {V : Type*} {G : _root_.SimpleGraph V}
    {k : ℕ} (v : Fin k → V) (m : Fin k → Fin k → Bool)
    (hm : ∀ i j : Fin k, m i j = true → Gᶜ.Adj (v i) (v j))
    (hrev : ∀ i j : Fin k, i ≠ j → m i j ≠ true → m j i ≠ true → ¬ Gᶜ.Adj (v i) (v j)) :
    ∀ i j : Fin k, symMat m i j = true ↔ Gᶜ.Adj (v i) (v j) := by
  refine symMat_eq_iff v m hm fun i j hij hadj ↦ ?_
  by_cases h1 : m i j = true
  · exact Or.inl h1
  · by_cases h2 : m j i = true
    · exact Or.inr h2
    · exact (hrev i j hij h1 h2 hadj).elim

private lemma false_of_hasObs_symMat {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {k : ℕ} (v : Fin k → V) (hinj : Function.Injective v) (m : Fin k → Fin k → Bool)
    (hm : ∀ i j : Fin k, m i j = true → Gᶜ.Adj (v i) (v j))
    (hrev : ∀ i j : Fin k, i ≠ j → m i j ≠ true → m j i ≠ true → ¬ Gᶜ.Adj (v i) (v j))
    (l : List (Bool × Fin k × Fin k × Fin k × Fin k × Fin k)) (hl : hasObs (symMat m) l = true) :
    False :=
  false_of_hasObs hP5 hKite v hinj (symMat m) (symMat_eq_iff' v m hm hrev) l hl

private lemma false_of_hasObs_c4_fin7 {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (v : Fin 7 → V) (hinj : Function.Injective v)
    (h01 : Gᶜ.Adj (v 0) (v 1)) (h12 : Gᶜ.Adj (v 1) (v 2))
    (h23 : Gᶜ.Adj (v 2) (v 3)) (h30 : Gᶜ.Adj (v 3) (v 0))
    (hn02 : ¬ Gᶜ.Adj (v 0) (v 2)) (hn13 : ¬ Gᶜ.Adj (v 1) (v 3))
    (m : Fin 7 → Fin 7 → Bool)
    (hm0 : ∀ i j : Fin 4, m ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = ((i.val + 1) % 4 == j.val))
    (hm : ∀ i j : Fin 7, 4 ≤ i.val ∨ 4 ≤ j.val → m i j = true → Gᶜ.Adj (v i) (v j))
    (hrev : ∀ i j : Fin 7, i ≠ j → 4 ≤ i.val ∨ 4 ≤ j.val →
      m i j ≠ true → m j i ≠ true → ¬ Gᶜ.Adj (v i) (v j))
    (l : List (Bool × Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7)) (hl : hasObs (symMat m) l = true) :
    False := by
  have hm0' : ∀ i j : Fin 7, i.val < 4 → j.val < 4 → m i j = ((i.val + 1) % 4 == j.val) :=
    fun i j hi hj ↦ hm0 ⟨i.val, hi⟩ ⟨j.val, hj⟩
  refine false_of_hasObs_symMat hP5 hKite v hinj m
    (fun i j h ↦ ?_) (fun i j hij h1 h2 hadj ↦ ?_) l hl
  · by_cases hij4 : 4 ≤ i.val ∨ 4 ≤ j.val
    · exact hm i j hij4 h
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd hij4 (by decide)
        | exact h01 | exact h12 | exact h23 | exact h30
        | exact False.elim (Bool.false_ne_true
            ((hm0' _ _ (by decide) (by decide)).symm.trans h))
  · by_cases hij4 : 4 ≤ i.val ∨ 4 ≤ j.val
    · exact hrev i j hij hij4 h1 h2 hadj
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact absurd hij4 (by decide)
        | exact h1 (hm0' _ _ (by decide) (by decide))
        | exact h2 (hm0' _ _ (by decide) (by decide))
        | exact hn02 hadj | exact hn02 hadj.symm
        | exact hn13 hadj | exact hn13 hadj.symm


private lemma bool_subcaseA_x (a52 a63 e56 : Bool) :
    hasObs (symMat fun i j : Fin 7 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 => true
      | 5, 0 => true | 5, 2 => a52
      | 6, 1 => true | 6, 3 => a63
      | 5, 6 => e56
      | _, _ => false)
      [(false, 0, 2, 5, 1, 6), (false, 1, 3, 6, 0, 5), (true, 0, 6, 4, 5, 1)] = true ∨
    (a52 = true ∧ a63 = true ∧ e56 = false) := by
  revert a52 a63 e56; decide

private lemma bool_subcaseA_w (w2 w4 w5 w6 : Bool) (hw02 : w2 = false) :
    hasObs (symMat fun i j : Fin 8 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 => true
      | 5, 0 | 5, 2 | 6, 1 | 6, 3 => true
      | 7, 0 => true | 7, 2 => w2 | 7, 4 => w4 | 7, 5 => w5 | 7, 6 => w6
      | _, _ => false)
      [(true, 0, 2, 7, 1, 5), (false, 0, 2, 7, 1, 6), (true, 0, 2, 7, 5, 4),
       (true, 0, 6, 4, 7, 1), (true, 1, 7, 0, 6, 4)] = true := by
  revert w2 w4 w5 w6 hw02; decide


private lemma bool_S_comp (b2 x0 x1 x2 x3 : Bool)
    (hx_b : !((x0 && x1 && !x2 && !x3) || (!x0 && x1 && x2 && !x3) ||
      (!x0 && !x1 && x2 && x3) || (x0 && !x1 && !x2 && x3) ||
      (x0 && x1 && x2) || (x0 && x1 && x3) || (x0 && x2 && x3) || (x1 && x2 && x3)) = true)
    (hx_notS : !((x0 == true) && (x1 == false) && (x2 == b2) && (x3 == false)) = true) :
    hasObs (symMat fun i j : Fin 7 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 | 4, 0 | 5, 0 | 4, 5 | 6, 4 => true
      | 4, 2 | 5, 2 => b2
      | 6, 0 => x0 | 6, 1 => x1 | 6, 2 => x2 | 6, 3 => x3
      | _, _ => false)
      (if b2 then
        [(false, 4, 3, 6, 0, 1), (true, 2, 6, 5, 1, 4),
         (true, 0, 2, 6, 1, 4), (true, 4, 3, 5, 6, 0)]
       else
        [(false, 4, 3, 6, 0, 1), (false, 0, 2, 5, 1, 6),
         (true, 4, 3, 5, 6, 0), (false, 6, 1, 4, 2, 3)]) = true := by
  revert b2 x0 x1 x2 x3 hx_b hx_notS; decide


private lemma bool_S_empty_adj (w0 w1 w2 w3 : Bool)
    (hw_ne : (w0 || w1 || w2 || w3) = true)
    (hw_b : !((w0 && w1 && !w2 && !w3) || (!w0 && w1 && w2 && !w3) ||
      (!w0 && !w1 && w2 && w3) || (w0 && !w1 && !w2 && w3) ||
      (w0 && w1 && w2) || (w0 && w1 && w3) || (w0 && w2 && w3) || (w1 && w2 && w3)) = true) :
    hasObs (symMat fun i j : Fin 6 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 | 4, 5 => true
      | 5, 0 => w0 | 5, 1 => w1 | 5, 2 => w2 | 5, 3 => w3
      | _, _ => false)
      [(false, 5, 1, 4, 0, 3), (false, 5, 0, 4, 1, 2), (false, 5, 1, 4, 2, 3),
       (false, 5, 2, 4, 3, 0)] = true := by
  revert w0 w1 w2 w3 hw_ne hw_b; decide

private lemma bool_M4_sep (y0 y1 y2 y3 : Bool)
    (hy_notM : !(y0 && y1 && y2 && y3) = true) :
    hasObs (symMat fun i j : Fin 7 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 5, 0 | 5, 1 | 5, 2 | 5, 3 => true
      | 6, 4 => true | 6, 0 => y0 | 6, 1 => y1 | 6, 2 => y2 | 6, 3 => y3
      | _, _ => false)
      [(true, 0, 2, 6, 5, 4), (true, 4, 5, 6, 0, 2),
       (true, 4, 5, 6, 3, 1), (true, 3, 1, 6, 5, 4)] = true ∨
    (!y0 && !y1 && !y2 && !y3) = true ∨
    (y0 && !y1 && y2 && !y3) = true ∨
    (!y0 && y1 && !y2 && y3) = true := by
  revert y0 y1 y2 y3 hy_notM; decide

private lemma bool_M4_ym101_w (wu wv wy : Bool) :
    hasObs (symMat fun i j : Fin 8 ↦ match i, j with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 5, 0 | 5, 1 | 5, 2 | 5, 3 => true
      | 6, 0 | 6, 2 | 6, 4 => true
      | 7, 1 => true | 7, 4 => wu | 7, 5 => wv | 7, 6 => wy
      | _, _ => false)
      [(false, 1, 6, 7, 0, 3), (true, 1, 6, 5, 7, 0), (true, 2, 7, 3, 6, 5)] = true := by
  revert wu wv wy; decide

end CobipartiteHelpers

section MainTheorem

private lemma c4_M4_ym101_elim {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hP : Gᶜ.IsPrimeGraph)
    {f : Fin 4 → V} (hinj_f : Function.Injective f)
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3))
    (hno3 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ ¬ Gᶜ.Adj x (f 3)) ∧
      ¬ (Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ ¬ Gᶜ.Adj x (f 0)) ∧
      ¬ (Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ ¬ Gᶜ.Adj x (f 1)) ∧
      ¬ (Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ ¬ Gᶜ.Adj x (f 2)))
    {u v y : V} (huv_ne : u ≠ v) (hnuv : ¬ Gᶜ.Adj u v) (hyu : Gᶜ.Adj y u) (hnyv : ¬ Gᶜ.Adj y v)
    (huM : Gᶜ.Adj u (f 0) ∧ Gᶜ.Adj u (f 1) ∧ Gᶜ.Adj u (f 2) ∧ Gᶜ.Adj u (f 3))
    (hvM : Gᶜ.Adj v (f 0) ∧ Gᶜ.Adj v (f 1) ∧ Gᶜ.Adj v (f 2) ∧ Gᶜ.Adj v (f 3))
    (hy0 : Gᶜ.Adj y (f 0)) (hny1 : ¬ Gᶜ.Adj y (f 1))
    (hy2 : Gᶜ.Adj y (f 2)) (hny3 : ¬ Gᶜ.Adj y (f 3)) : False := by
  classical
  have hy_ne_v : y ≠ v := fun h ↦ hny1 (h ▸ hvM.2.1)
  obtain ⟨w, _hwM, a, haM, b, hbM, hsep⟩ := exists_sep_compl_of_isPrimeGraph hP
    (show ({f 1, f 3} : Set V).Nontrivial from ⟨f 1, by simp, f 3, by simp, hinj_f.ne (by decide)⟩)
    (fun hu ↦ by
      have hf0 : f 0 ∈ ({f 1, f 3} : Set V) := hu ▸ Set.mem_univ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf0
      exact hf0.elim (hinj_f.ne (by decide)) (hinj_f.ne (by decide)))
  have hsep' : ¬ (Gᶜ.Adj w (f 1) ↔ Gᶜ.Adj w (f 3)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haM hbM
    rcases haM with rfl | rfl <;> rcases hbM with rfl | rfl
    · exact (hsep Iff.rfl).elim
    · exact hsep
    · exact fun h ↦ hsep h.symm
    · exact (hsep Iff.rfl).elim
  have hw_pair : ∀ {f' : Fin 4 → V}, Function.Injective f' →
      Gᶜ.Adj (f' 0) (f' 1) → Gᶜ.Adj (f' 1) (f' 2) →
      Gᶜ.Adj (f' 2) (f' 3) → Gᶜ.Adj (f' 3) (f' 0) →
      ¬ Gᶜ.Adj (f' 0) (f' 2) → ¬ Gᶜ.Adj (f' 1) (f' 3) →
      (∀ x : V,
        ¬ (Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ ¬ Gᶜ.Adj x (f' 3)) ∧
        ¬ (Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3) ∧ ¬ Gᶜ.Adj x (f' 0)) ∧
        ¬ (Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3) ∧ Gᶜ.Adj x (f' 0) ∧ ¬ Gᶜ.Adj x (f' 1)) ∧
        ¬ (Gᶜ.Adj x (f' 3) ∧ Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ ¬ Gᶜ.Adj x (f' 2))) →
      (Gᶜ.Adj u (f' 0) ∧ Gᶜ.Adj u (f' 1) ∧ Gᶜ.Adj u (f' 2) ∧ Gᶜ.Adj u (f' 3)) →
      (Gᶜ.Adj v (f' 0) ∧ Gᶜ.Adj v (f' 1) ∧ Gᶜ.Adj v (f' 2) ∧ Gᶜ.Adj v (f' 3)) →
      Gᶜ.Adj y (f' 0) → ¬ Gᶜ.Adj y (f' 1) →
      Gᶜ.Adj y (f' 2) → ¬ Gᶜ.Adj y (f' 3) → Gᶜ.Adj w (f' 1) →
      ¬ Gᶜ.Adj w (f' 3) → False := by
    intro f' hinj' h01' h12' h23' h30' hn02' hn13' hno3' huM' hvM' hy0' hny1' hy2' hny3'
      hw1' hnw3'
    have hu_ne' : ∀ i : Fin 4, u ≠ f' i := fun i h ↦ by
      fin_cases i <;> first
        | exact Gᶜ.loopless.irrefl _ (h ▸ huM'.1)
        | exact Gᶜ.loopless.irrefl _ (h ▸ huM'.2.1)
        | exact Gᶜ.loopless.irrefl _ (h ▸ huM'.2.2.1)
        | exact Gᶜ.loopless.irrefl _ (h ▸ huM'.2.2.2)
    have hv_ne' : ∀ i : Fin 4, v ≠ f' i := fun i h ↦ by
      fin_cases i <;> first
        | exact Gᶜ.loopless.irrefl _ (h ▸ hvM'.1)
        | exact Gᶜ.loopless.irrefl _ (h ▸ hvM'.2.1)
        | exact Gᶜ.loopless.irrefl _ (h ▸ hvM'.2.2.1)
        | exact Gᶜ.loopless.irrefl _ (h ▸ hvM'.2.2.2)
    have hy_ne' : ∀ i : Fin 4, y ≠ f' i := fun i h ↦ hnyv (h ▸ by
      fin_cases i <;>
        [exact hvM'.1.symm; exact hvM'.2.1.symm; exact hvM'.2.2.1.symm; exact hvM'.2.2.2.symm])
    have hwf' : ∀ i : Fin 4, w ≠ f' i := fun i h ↦ by
      fin_cases i <;> dsimp only at h
      · exact hnw3' (h ▸ h30'.symm)
      · exact Gᶜ.loopless.irrefl _ (h ▸ hw1')
      · exact hnw3' (h ▸ h23')
      · exact hn13' (h ▸ hw1').symm
    have hw_not02 : ¬ Gᶜ.Adj w (f' 0) ∧ ¬ Gᶜ.Adj w (f' 2) := by
      have hc := c4_classify_attach_compl hP5 h01' h12' h23' h30' hn02' hn13' w
      have hn3 := hno3' w
      by_cases h0 : Gᶜ.Adj w (f' 0) <;> by_cases h2 : Gᶜ.Adj w (f' 2)
      · exact (hn3.1 ⟨h0, hw1', h2, hnw3'⟩).elim
      · exact (hc.1 ⟨h0, hw1', h2, hnw3'⟩).elim
      · exact (hc.2.1 ⟨hw1', h2, hnw3', h0⟩).elim
      · exact ⟨h0, h2⟩
    by_cases hwu : w = u
    · exact hw_not02.1 (hwu ▸ huM'.1)
    · by_cases hwv : w = v
      · exact hw_not02.1 (hwv ▸ hvM'.1)
      · have hwy : w ≠ y := fun h ↦ hw_not02.1 (h ▸ hy0')
        let v8 : Fin 8 → V := ![f' 0, f' 1, f' 2, f' 3, u, v, y, w]
        have hv8_inj : Function.Injective v8 := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first
            | rfl
            | dsimp [v8] at hij
              first
            | exact absurd hij (hinj'.ne (by decide))
            | exact absurd hij (hu_ne' _).symm | exact absurd hij (hu_ne' _)
            | exact absurd hij (hv_ne' _).symm | exact absurd hij (hv_ne' _)
            | exact absurd hij (hy_ne' _).symm | exact absurd hij (hy_ne' _)
            | exact absurd hij (hwf' _).symm | exact absurd hij (hwf' _)
            | exact absurd hij huv_ne | exact absurd hij huv_ne.symm
            | exact absurd hij (Gᶜ.ne_of_adj hyu) | exact absurd hij (Gᶜ.ne_of_adj hyu).symm
            | exact absurd hij hy_ne_v.symm | exact absurd hij hy_ne_v
            | exact absurd hij (Ne.symm hwu) | exact absurd hij hwu
            | exact absurd hij (Ne.symm hwv) | exact absurd hij hwv
            | exact absurd hij hwy.symm | exact absurd hij hwy
        let wu := decide (Gᶜ.Adj w u)
        let wv := decide (Gᶜ.Adj w v)
        let wy := decide (Gᶜ.Adj w y)
        let m8 : Fin 8 → Fin 8 → Bool := fun a b ↦ match a, b with
          | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
          | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 5, 0 | 5, 1 | 5, 2 | 5, 3 => true
          | 6, 0 | 6, 2 | 6, 4 => true
          | 7, 1 => true | 7, 4 => wu | 7, 5 => wv | 7, 6 => wy
          | _, _ => false
        exact false_of_hasObs_symMat hP5 hKite v8 hv8_inj m8
          (fun i j h ↦ by
            fin_cases i <;> fin_cases j <;> dsimp only [m8] at h
            all_goals first
              | exact False.elim (Bool.false_ne_true h)
              | exact h01' | exact h12' | exact h23' | exact h30'
              | exact huM'.1 | exact huM'.2.1 | exact huM'.2.2.1 | exact huM'.2.2.2
              | exact hvM'.1 | exact hvM'.2.1 | exact hvM'.2.2.1 | exact hvM'.2.2.2
              | exact hy0' | exact hy2' | exact hyu | exact hw1' | exact of_decide_eq_true h)
          (fun i j hij h1 h2 hadj ↦ by
            fin_cases i <;> fin_cases j <;> dsimp only [m8] at h1 h2 <;>
              dsimp only [v8] at hadj hij
            all_goals first
              | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
              | exact hn02' hadj | exact hn02' hadj.symm | exact hn13' hadj | exact hn13' hadj.symm
              | exact hnuv hadj | exact hnuv hadj.symm
              | exact hny1' hadj | exact hny1' hadj.symm | exact hny3' hadj | exact hny3' hadj.symm
              | exact hnyv hadj | exact hnyv hadj.symm
              | exact hw_not02.1 hadj | exact hw_not02.1 hadj.symm
              | exact hw_not02.2 hadj | exact hw_not02.2 hadj.symm
              | exact hnw3' hadj | exact hnw3' hadj.symm
              | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm))
          _ (bool_M4_ym101_w wu wv wy)
  by_cases hw1 : Gᶜ.Adj w (f 1) <;> by_cases hw3 : Gᶜ.Adj w (f 3)
  · exact (hsep' ⟨fun _ ↦ hw3, fun _ ↦ hw1⟩).elim
  · exact hw_pair hinj_f h01 h12 h23 h30 hn02 hn13 hno3 huM hvM hy0 hny1 hy2 hny3 hw1 hw3
  · let f' : Fin 4 → V := ![f 2, f 3, f 0, f 1]
    have hinj' : Function.Injective f' := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (dsimp [f'] at hij; exact absurd hij (hinj_f.ne (by decide)))
    exact hw_pair hinj' h23 h30 h01 h12 (fun h ↦ hn02 h.symm) (fun h ↦ hn13 h.symm)
      (fun x ↦ ⟨(hno3 x).2.2.1, (hno3 x).2.2.2, (hno3 x).1, (hno3 x).2.1⟩)
      ⟨huM.2.2.1, huM.2.2.2, huM.1, huM.2.1⟩ ⟨hvM.2.2.1, hvM.2.2.2, hvM.1, hvM.2.1⟩
      hy2 hny3 hy0 hny1 hw3 hw1
  · exact (hsep' ⟨fun h ↦ (hw1 h).elim, fun h ↦ (hw3 h).elim⟩).elim

private lemma c4_classify_7_compl {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    {f : Fin 4 → V}
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3))
    (hno3 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ ¬ Gᶜ.Adj x (f 3)) ∧
      ¬ (Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ ¬ Gᶜ.Adj x (f 0)) ∧
      ¬ (Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ ¬ Gᶜ.Adj x (f 1)) ∧
      ¬ (Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ ¬ Gᶜ.Adj x (f 2)))
    (hno4 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3)))
    (v : V) :
    (¬ Gᶜ.Adj v (f 0) ∧ ¬ Gᶜ.Adj v (f 1) ∧ ¬ Gᶜ.Adj v (f 2) ∧ ¬ Gᶜ.Adj v (f 3)) ∨
    (Gᶜ.Adj v (f 0) ∧ ¬ Gᶜ.Adj v (f 1) ∧ ¬ Gᶜ.Adj v (f 2) ∧ ¬ Gᶜ.Adj v (f 3)) ∨
    (¬ Gᶜ.Adj v (f 0) ∧ Gᶜ.Adj v (f 1) ∧ ¬ Gᶜ.Adj v (f 2) ∧ ¬ Gᶜ.Adj v (f 3)) ∨
    (¬ Gᶜ.Adj v (f 0) ∧ ¬ Gᶜ.Adj v (f 1) ∧ Gᶜ.Adj v (f 2) ∧ ¬ Gᶜ.Adj v (f 3)) ∨
    (¬ Gᶜ.Adj v (f 0) ∧ ¬ Gᶜ.Adj v (f 1) ∧ ¬ Gᶜ.Adj v (f 2) ∧ Gᶜ.Adj v (f 3)) ∨
    (Gᶜ.Adj v (f 0) ∧ ¬ Gᶜ.Adj v (f 1) ∧ Gᶜ.Adj v (f 2) ∧ ¬ Gᶜ.Adj v (f 3)) ∨
    (¬ Gᶜ.Adj v (f 0) ∧ Gᶜ.Adj v (f 1) ∧ ¬ Gᶜ.Adj v (f 2) ∧ Gᶜ.Adj v (f 3)) := by
  have hc := c4_classify_attach_compl hP5 h01 h12 h23 h30 hn02 hn13 v
  have hn3 := hno3 v
  have hn4 := hno4 v
  by_cases h0 : Gᶜ.Adj v (f 0) <;> by_cases h1 : Gᶜ.Adj v (f 1) <;>
    by_cases h2 : Gᶜ.Adj v (f 2) <;> by_cases h3 : Gᶜ.Adj v (f 3)
  · exact (hn4 ⟨h0, h1, h2, h3⟩).elim
  · exact (hn3.1 ⟨h0, h1, h2, h3⟩).elim
  · exact (hn3.2.2.2 ⟨h3, h0, h1, h2⟩).elim
  · exact (hc.1 ⟨h0, h1, h2, h3⟩).elim
  · exact (hn3.2.2.1 ⟨h2, h3, h0, h1⟩).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))
  · exact (hc.2.2.2 ⟨h3, h0, h1, h2⟩).elim
  · exact Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)
  · exact (hn3.2.1 ⟨h1, h2, h3, h0⟩).elim
  · exact (hc.2.1 ⟨h1, h2, h3, h0⟩).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3⟩)))))
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))
  · exact (hc.2.2.1 ⟨h2, h3, h0, h1⟩).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))
  · exact Or.inl ⟨h0, h1, h2, h3⟩

private lemma c4_M4_w_elim {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {f' : Fin 4 → V} (hinj' : Function.Injective f')
    (h01' : Gᶜ.Adj (f' 0) (f' 1)) (h12' : Gᶜ.Adj (f' 1) (f' 2))
    (h23' : Gᶜ.Adj (f' 2) (f' 3)) (h30' : Gᶜ.Adj (f' 3) (f' 0))
    (hn02' : ¬ Gᶜ.Adj (f' 0) (f' 2)) (hn13' : ¬ Gᶜ.Adj (f' 1) (f' 3))
    {z x0 x1 w : V}
    (hz0' : Gᶜ.Adj z (f' 0)) (hz1' : Gᶜ.Adj z (f' 1))
    (hz2' : Gᶜ.Adj z (f' 2)) (hz3' : Gᶜ.Adj z (f' 3))
    (hx0z : ¬ Gᶜ.Adj z x0) (hx1z : ¬ Gᶜ.Adj z x1) (hnx0x1 : ¬ Gᶜ.Adj x0 x1)
    (hx0_ne_z : x0 ≠ z) (hx1_ne_z : x1 ≠ z) (hx0_ne_x1 : x0 ≠ x1)
    (hx00' : Gᶜ.Adj x0 (f' 0)) (hx02' : Gᶜ.Adj x0 (f' 2))
    (hnx01' : ¬ Gᶜ.Adj x0 (f' 1)) (hnx03' : ¬ Gᶜ.Adj x0 (f' 3))
    (hx11' : Gᶜ.Adj x1 (f' 1)) (hx13' : Gᶜ.Adj x1 (f' 3))
    (hnx10' : ¬ Gᶜ.Adj x1 (f' 0)) (hnx12' : ¬ Gᶜ.Adj x1 (f' 2))
    (hw0' : Gᶜ.Adj w (f' 0)) (hnw2' : ¬ Gᶜ.Adj w (f' 2))
    (hnw1' : ¬ Gᶜ.Adj w (f' 1)) (hnw3' : ¬ Gᶜ.Adj w (f' 3)) : False := by
  classical
  have hzf' : ∀ i : Fin 4, z ≠ f' i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact Gᶜ.loopless.irrefl _ (h ▸ hz0')
    · exact Gᶜ.loopless.irrefl _ (h ▸ hz1')
    · exact Gᶜ.loopless.irrefl _ (h ▸ hz2')
    · exact Gᶜ.loopless.irrefl _ (h ▸ hz3')
  have hx0f' : ∀ i : Fin 4, x0 ≠ f' i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact Gᶜ.loopless.irrefl _ (h ▸ hx00')
    · exact hx0z (h ▸ hz1')
    · exact Gᶜ.loopless.irrefl _ (h ▸ hx02')
    · exact hx0z (h ▸ hz3')
  have hx1f' : ∀ i : Fin 4, x1 ≠ f' i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact hx1z (h ▸ hz0')
    · exact Gᶜ.loopless.irrefl _ (h ▸ hx11')
    · exact hx1z (h ▸ hz2')
    · exact Gᶜ.loopless.irrefl _ (h ▸ hx13')
  have hwf' : ∀ i : Fin 4, w ≠ f' i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact Gᶜ.loopless.irrefl _ (h ▸ hw0')
    · exact hnw2' (h ▸ h12')
    · exact hn02' (h ▸ hw0'.symm)
    · exact hnw2' (h ▸ h23'.symm)
  by_cases hwz : w = z
  · exact hnw2' (hwz ▸ hz2')
  · by_cases hwx0 : w = x0
    · exact hnw2' (hwx0 ▸ hx02')
    · by_cases hwx1 : w = x1
      · exact hnx10' (hwx1 ▸ hw0')
      · let v8 : Fin 8 → V := ![f' 0, f' 1, f' 2, f' 3, z, x0, x1, w]
        have hv8_inj : Function.Injective v8 := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first
            | rfl
            | dsimp [v8] at hij
              first
            | exact absurd hij (hinj'.ne (by decide))
            | exact absurd hij (hzf' _) | exact absurd hij (hzf' _).symm
            | exact absurd hij (hx0f' _) | exact absurd hij (hx0f' _).symm
            | exact absurd hij (hx1f' _) | exact absurd hij (hx1f' _).symm
            | exact absurd hij (hwf' _) | exact absurd hij (hwf' _).symm
            | exact absurd hij hx0_ne_z | exact absurd hij hx0_ne_z.symm
            | exact absurd hij hx1_ne_z | exact absurd hij hx1_ne_z.symm
            | exact absurd hij hx0_ne_x1 | exact absurd hij hx0_ne_x1.symm
            | exact absurd hij hwz | exact absurd hij (Ne.symm hwz)
            | exact absurd hij hwx0 | exact absurd hij (Ne.symm hwx0)
            | exact absurd hij hwx1 | exact absurd hij (Ne.symm hwx1)
        let w2 : Bool := false
        let w4 := decide (Gᶜ.Adj w z)
        let w5 := decide (Gᶜ.Adj w x0)
        let w6 := decide (Gᶜ.Adj w x1)
        let m8 : Fin 8 → Fin 8 → Bool := fun a b ↦ match a, b with
          | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
          | 4, 0 | 4, 1 | 4, 2 | 4, 3 => true
          | 5, 0 | 5, 2 | 6, 1 | 6, 3 => true
          | 7, 0 => true | 7, 2 => w2 | 7, 4 => w4 | 7, 5 => w5 | 7, 6 => w6
          | _, _ => false
        exact false_of_hasObs_symMat hP5 hKite v8 hv8_inj m8
          (fun i j h ↦ by
            fin_cases i <;> fin_cases j <;> dsimp only [m8, v8] at h ⊢
            all_goals first
              | exact False.elim (Bool.false_ne_true h)
              | exact h01' | exact h12' | exact h23' | exact h30'
              | exact hz0' | exact hz1' | exact hz2' | exact hz3'
              | exact hx00' | exact hx02' | exact hx11' | exact hx13' | exact hw0'
              | exact of_decide_eq_true h)
          (fun i j hij h1 h2 hadj ↦ by
            fin_cases i <;> fin_cases j <;> dsimp only [m8] at h1 h2 <;>
              dsimp only [v8] at hadj hij
            all_goals first
              | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
              | exact hn02' hadj | exact hn02' hadj.symm | exact hn13' hadj | exact hn13' hadj.symm
              | exact hx0z hadj.symm | exact hx0z hadj | exact hx1z hadj.symm | exact hx1z hadj
              | exact hnx01' hadj | exact hnx01' hadj.symm
              | exact hnx03' hadj | exact hnx03' hadj.symm
              | exact hnx10' hadj | exact hnx10' hadj.symm
              | exact hnx12' hadj | exact hnx12' hadj.symm
              | exact hnx0x1 hadj | exact hnx0x1 hadj.symm
              | exact hnw1' hadj | exact hnw1' hadj.symm | exact hnw2' hadj | exact hnw2' hadj.symm
              | exact hnw3' hadj | exact hnw3' hadj.symm
              | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm))
          _ (bool_subcaseA_w w2 w4 w5 w6 rfl)

private lemma c4_no_four_adj {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hP : Gᶜ.IsPrimeGraph)
    (hndom : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G.neighborSet u ⊆ G.neighborSet v))
    {f : Fin 4 → V} (hinj_f : Function.Injective f)
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3))
    {z : V} (hz0 : Gᶜ.Adj z (f 0)) (hz1 : Gᶜ.Adj z (f 1))
    (hz2 : Gᶜ.Adj z (f 2)) (hz3 : Gᶜ.Adj z (f 3)) : False := by
  classical
  have hno3 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ ¬ Gᶜ.Adj x (f 3)) ∧
      ¬ (Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ ¬ Gᶜ.Adj x (f 0)) ∧
      ¬ (Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ ¬ Gᶜ.Adj x (f 1)) ∧
      ¬ (Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ ¬ Gᶜ.Adj x (f 2)) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩
      exact c4_no_three_adj_compl hP5 hKite hP hndom hinj_f h01 h12 h23 h30 hn02 hn13 a b c d
    · rintro ⟨a, b, c, d⟩
      let f' : Fin 4 → V := ![f 1, f 2, f 3, f 0]
      have hinj' : Function.Injective f' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (dsimp [f'] at hij; exact absurd hij (hinj_f.ne (by decide)))
      exact c4_no_three_adj_compl hP5 hKite hP hndom hinj' h12 h23 h30 h01 hn13
        (fun h ↦ hn02 h.symm) a b c d
    · rintro ⟨a, b, c, d⟩
      let f' : Fin 4 → V := ![f 2, f 3, f 0, f 1]
      have hinj' : Function.Injective f' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (dsimp [f'] at hij; exact absurd hij (hinj_f.ne (by decide)))
      exact c4_no_three_adj_compl hP5 hKite hP hndom hinj' h23 h30 h01 h12
        (fun h ↦ hn02 h.symm) (fun h ↦ hn13 h.symm) a b c d
    · rintro ⟨a, b, c, d⟩
      let f' : Fin 4 → V := ![f 3, f 0, f 1, f 2]
      have hinj' : Function.Injective f' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (dsimp [f'] at hij; exact absurd hij (hinj_f.ne (by decide)))
      exact c4_no_three_adj_compl hP5 hKite hP hndom hinj' h30 h01 h12 h23
        (fun h ↦ hn13 h.symm) hn02 a b c d
  let M4 : Set V := {m : V | Gᶜ.Adj m (f 0) ∧ Gᶜ.Adj m (f 1) ∧ Gᶜ.Adj m (f 2) ∧ Gᶜ.Adj m (f 3)}
  have hM4_not_f : ∀ m ∈ M4, ∀ i : Fin 4, m ≠ f i := fun m hm i h ↦ by
    fin_cases i <;> first
      | exact Gᶜ.loopless.irrefl _ (h ▸ hm.1)
      | exact Gᶜ.loopless.irrefl _ (h ▸ hm.2.1)
      | exact Gᶜ.loopless.irrefl _ (h ▸ hm.2.2.1)
      | exact Gᶜ.loopless.irrefl _ (h ▸ hm.2.2.2)
  have hzM : z ∈ M4 := ⟨hz0, hz1, hz2, hz3⟩
  let c₀ : (Gᶜᶜ.induce M4).ConnectedComponent := (Gᶜᶜ.induce M4).connectedComponentMk ⟨z, hzM⟩
  let C : Set V := {v : V | ∃ hv : v ∈ M4, (Gᶜᶜ.induce M4).connectedComponentMk ⟨v, hv⟩ = c₀}
  have hC_sub : C ⊆ M4 := fun _ h ↦ h.1
  have hzC : z ∈ C := ⟨hzM, rfl⟩
  have hC_subsing : ¬ C.Nontrivial := by
    intro hCn
    have hCu : C ≠ Set.univ := fun hu ↦ hM4_not_f (f 0) (hC_sub (hu ▸ Set.mem_univ (f 0))) 0 rfl
    have hCconn : (Gᶜᶜ.induce C).Connected := connected_induce_connectedComponentMk Gᶜᶜ hzM
    obtain ⟨y, hyC, u, huC, v, hvC, huv, hyu, hnyv⟩ :=
      exists_walk_sep_compl_of_isPrimeGraph hP hCn hCu hCconn
    have huM := hC_sub huC
    have hvM := hC_sub hvC
    have hy_notM4 : y ∉ M4 := fun hyM ↦ hyC ⟨hyM, by
      exact absurd (Classical.byContradiction fun hna : ¬ Gᶜ.Adj y v ↦ by
        have hyvC : (Gᶜᶜ.induce M4).Adj ⟨y, hyM⟩ ⟨v, hvM⟩ :=
          ⟨fun h ↦ hyC ((by simpa using h : y = v) ▸ hvC), hna⟩
        exact hyC ⟨hyM, (ConnectedComponent.eq.mpr hyvC.reachable).trans hvC.2⟩) hnyv⟩
    have hy_ne_f : ∀ i : Fin 4, y ≠ f i := fun i h ↦ hnyv (h ▸ by
      fin_cases i <;>
        [exact hvM.1.symm; exact hvM.2.1.symm; exact hvM.2.2.1.symm; exact hvM.2.2.2.symm])
    have hy_ne_v : y ≠ v := fun h ↦ hyC (h ▸ hvC)
    let v7 : Fin 7 → V := ![f 0, f 1, f 2, f 3, u, v, y]
    have hv7_inj : Function.Injective v7 := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | dsimp [v7] at hij
          first
        | exact absurd hij (hinj_f.ne (by decide))
        | exact absurd hij (hM4_not_f u huM _) | exact absurd hij (hM4_not_f u huM _).symm
        | exact absurd hij (hM4_not_f v hvM _) | exact absurd hij (hM4_not_f v hvM _).symm
        | exact absurd hij (hy_ne_f _) | exact absurd hij (hy_ne_f _).symm
        | exact absurd hij huv.1 | exact absurd hij huv.1.symm
        | exact absurd hij (Gᶜ.ne_of_adj hyu).symm | exact absurd hij (Gᶜ.ne_of_adj hyu)
        | exact absurd hij hy_ne_v.symm | exact absurd hij hy_ne_v
    let y0 := decide (Gᶜ.Adj y (f 0))
    let y1 := decide (Gᶜ.Adj y (f 1))
    let y2 := decide (Gᶜ.Adj y (f 2))
    let y3 := decide (Gᶜ.Adj y (f 3))
    have hy_notM' : !(y0 && y1 && y2 && y3) = true := by
      rw [Bool.not_eq_true']
      by_contra hno
      have hno' : (y0 && y1 && y2 && y3) = true := by
        cases h : (y0 && y1 && y2 && y3) <;> simp_all
      simp only [Bool.and_eq_true] at hno'
      rcases hno' with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      exact hy_notM4 ⟨of_decide_eq_true h0, of_decide_eq_true h1,
        of_decide_eq_true h2, of_decide_eq_true h3⟩
    let m7 : Fin 7 → Fin 7 → Bool := fun a b ↦ match a, b with
      | 0, 1 | 1, 2 | 2, 3 | 3, 0 => true
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 5, 0 | 5, 1 | 5, 2 | 5, 3 => true
      | 6, 4 => true | 6, 0 => y0 | 6, 1 => y1 | 6, 2 => y2 | 6, 3 => y3
      | _, _ => false
    have huv_na : ¬ Gᶜ.Adj u v := huv.2
    have hmat : ∀ i j : Fin 7, symMat m7 i j = true ↔ Gᶜ.Adj (v7 i) (v7 j) := by
      refine symMat_eq_iff' v7 m7 (fun i j h ↦ ?_) (fun i j hij h1 h2 hadj ↦ ?_)
      · fin_cases i <;> fin_cases j <;> dsimp only [m7] at h
        all_goals first
          | exact False.elim (Bool.false_ne_true h)
          | exact h01 | exact h12 | exact h23 | exact h30
          | exact huM.1 | exact huM.2.1 | exact huM.2.2.1 | exact huM.2.2.2
          | exact hvM.1 | exact hvM.2.1 | exact hvM.2.2.1 | exact hvM.2.2.2
          | exact hyu
          | exact of_decide_eq_true h
      · fin_cases i <;> fin_cases j <;> dsimp only [m7] at h1 h2 <;>
          dsimp only [v7] at hadj hij
        all_goals first
          | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
          | exact hn02 hadj | exact hn02 hadj.symm
          | exact hn13 hadj | exact hn13 hadj.symm
          | exact huv_na hadj | exact huv_na hadj.symm
          | exact hnyv hadj | exact hnyv hadj.symm
          | exact h1 (decide_eq_true hadj)
          | exact h2 (decide_eq_true hadj.symm)
    rcases bool_M4_sep y0 y1 y2 y3 hy_notM' with hobs | h000 | h101 | h010
    · exact false_of_hasObs hP5 hKite v7 hv7_inj _ hmat _ hobs
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h000
      rcases h000 with ⟨⟨⟨h0, h1⟩, h2⟩, _h3⟩
      exact c4_no_T_edge_and_nonedge_compl hP5 hKite hP huv.1 huv.2 hyu hnyv
        ⟨huM.1.symm, hvM.1.symm, fun h ↦ of_decide_eq_false h0 h.symm⟩
        ⟨huM.2.1.symm, hvM.2.1.symm, fun h ↦ of_decide_eq_false h1 h.symm⟩ h01
        ⟨huM.1.symm, hvM.1.symm, fun h ↦ of_decide_eq_false h0 h.symm⟩
        ⟨huM.2.2.1.symm, hvM.2.2.1.symm, fun h ↦ of_decide_eq_false h2 h.symm⟩
        (hinj_f.ne (by decide)) hn02
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h101
      rcases h101 with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      exact c4_M4_ym101_elim hP5 hKite hP hinj_f h01 h12 h23 h30 hn02 hn13 hno3
        huv.1 huv.2 hyu hnyv huM hvM
        (of_decide_eq_true h0) (of_decide_eq_false h1) (of_decide_eq_true h2)
          (of_decide_eq_false h3)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h010
      rcases h010 with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      let f' : Fin 4 → V := ![f 1, f 2, f 3, f 0]
      have hinj' : Function.Injective f' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (dsimp [f'] at hij; exact absurd hij (hinj_f.ne (by decide)))
      exact c4_M4_ym101_elim hP5 hKite hP hinj' h12 h23 h30 h01 hn13
        (fun h ↦ hn02 h.symm)
        (fun x ↦ ⟨(hno3 x).2.1, (hno3 x).2.2.1, (hno3 x).2.2.2, (hno3 x).1⟩)
        huv.1 huv.2 hyu hnyv
        ⟨huM.2.1, huM.2.2.1, huM.2.2.2, huM.1⟩ ⟨hvM.2.1, hvM.2.2.1, hvM.2.2.2, hvM.1⟩
        (of_decide_eq_true h1) (of_decide_eq_false h2) (of_decide_eq_true h3)
          (of_decide_eq_false h0)
  have hM4_adj_z : ∀ x ∈ M4, x ≠ z → Gᶜ.Adj x z := fun x hx hxz ↦ by
    by_contra hna
    have hxC : x ∈ C := ⟨hx, ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show (Gᶜᶜ.induce M4).Adj ⟨x, hx⟩ ⟨z, hzM⟩ from ⟨hxz, hna⟩))⟩
    exact hC_subsing ⟨x, hxC, z, hzC, hxz⟩
  obtain ⟨x0, hx0_ne_z, hf0x0, hx0z⟩ := exists_adj_compl_of_not_neighborSet_subset hndom hz0.symm
  obtain ⟨x1, hx1_ne_z, hf1x1, hx1z⟩ := exists_adj_compl_of_not_neighborSet_subset hndom hz1.symm
  have hx0f0 : Gᶜ.Adj x0 (f 0) := hf0x0.symm
  have hx1f1 : Gᶜ.Adj x1 (f 1) := hf1x1.symm
  have hx0f : ∀ i : Fin 4, x0 ≠ f i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact Gᶜ.loopless.irrefl _ (h ▸ hx0f0)
    · exact hx0z (h ▸ hz1)
    · exact hx0z (h ▸ hz2)
    · exact hx0z (h ▸ hz3)
  have hx1f : ∀ i : Fin 4, x1 ≠ f i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact hx1z (h ▸ hz0)
    · exact Gᶜ.loopless.irrefl _ (h ▸ hx1f1)
    · exact hx1z (h ▸ hz2)
    · exact hx1z (h ▸ hz3)
  have hx0_23 : ¬ Gᶜ.Adj x0 (f 1) ∧ ¬ Gᶜ.Adj x0 (f 3) := by
    have hc := c4_classify_attach_compl hP5 h01 h12 h23 h30 hn02 hn13 x0
    have hn3 := hno3 x0
    by_cases h1 : Gᶜ.Adj x0 (f 1) <;> by_cases h2 : Gᶜ.Adj x0 (f 2) <;>
      by_cases h3 : Gᶜ.Adj x0 (f 3)
    · exact (hx0z (hM4_adj_z x0 ⟨hx0f0, h1, h2, h3⟩ hx0_ne_z).symm).elim
    · exact (hn3.1 ⟨hx0f0, h1, h2, h3⟩).elim
    · exact (hn3.2.2.2 ⟨h3, hx0f0, h1, h2⟩).elim
    · exact (hc.1 ⟨hx0f0, h1, h2, h3⟩).elim
    · exact (hn3.2.2.1 ⟨h2, h3, hx0f0, h1⟩).elim
    · exact ⟨h1, h3⟩
    · exact (hc.2.2.2 ⟨h3, hx0f0, h1, h2⟩).elim
    · exact ⟨h1, h3⟩
  have hx1_23 : ¬ Gᶜ.Adj x1 (f 0) ∧ ¬ Gᶜ.Adj x1 (f 2) := by
    have hc := c4_classify_attach_compl hP5 h01 h12 h23 h30 hn02 hn13 x1
    have hn3 := hno3 x1
    by_cases h0 : Gᶜ.Adj x1 (f 0) <;> by_cases h2 : Gᶜ.Adj x1 (f 2) <;>
      by_cases h3 : Gᶜ.Adj x1 (f 3)
    · exact (hx1z (hM4_adj_z x1 ⟨h0, hx1f1, h2, h3⟩ hx1_ne_z).symm).elim
    · exact (hn3.1 ⟨h0, hx1f1, h2, h3⟩).elim
    · exact (hn3.2.2.2 ⟨h3, h0, hx1f1, h2⟩).elim
    · exact (hc.1 ⟨h0, hx1f1, h2, h3⟩).elim
    · exact (hn3.2.1 ⟨hx1f1, h2, h3, h0⟩).elim
    · exact (hc.2.1 ⟨hx1f1, h2, h3, h0⟩).elim
    · exact ⟨h0, h2⟩
    · exact ⟨h0, h2⟩
  have hx0_ne_x1 : x0 ≠ x1 := fun h ↦ hx1_23.1 (h ▸ hx0f0)
  let v7 : Fin 7 → V := ![f 0, f 1, f 2, f 3, z, x0, x1]
  have hv7_inj : Function.Injective v7 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | dsimp [v7] at hij
        first
      | exact absurd hij (hinj_f.ne (by decide))
      | exact absurd hij (hM4_not_f z hzM _) | exact absurd hij (hM4_not_f z hzM _).symm
      | exact absurd hij (hx0f _) | exact absurd hij (hx0f _).symm
      | exact absurd hij (hx1f _) | exact absurd hij (hx1f _).symm
      | exact absurd hij hx0_ne_z | exact absurd hij hx0_ne_z.symm
      | exact absurd hij hx1_ne_z | exact absurd hij hx1_ne_z.symm
      | exact absurd hij hx0_ne_x1 | exact absurd hij hx0_ne_x1.symm
  let a52 := decide (Gᶜ.Adj x0 (f 2))
  let a63 := decide (Gᶜ.Adj x1 (f 3))
  let e56 := decide (Gᶜ.Adj x0 x1)
  let m7 : Fin 7 → Fin 7 → Bool := fun a b ↦ match a, b with
    | 0, 1 | 1, 2 | 2, 3 | 3, 0 | 4, 0 | 4, 1 | 4, 2 | 4, 3 => true
    | 5, 0 => true | 5, 2 => a52 | 6, 1 => true | 6, 3 => a63 | 5, 6 => e56
    | _, _ => false
  rcases bool_subcaseA_x a52 a63 e56 with hobs | ⟨ha52, ha63, he56⟩
  · exact false_of_hasObs_c4_fin7 hP5 hKite v7 hv7_inj h01 h12 h23 h30 hn02 hn13 m7
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i j hij h ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only [m7, v7] at hij h ⊢ <;> first
          | exact absurd hij (by decide) | exact False.elim (Bool.false_ne_true h)
          | exact hz0 | exact hz1 | exact hz2 | exact hz3
          | exact hx0f0 | exact hx1f1 | exact of_decide_eq_true h)
      (fun i j hne hij h1 h2 hadj ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only [m7] at h1 h2 <;>
          dsimp only [v7] at hadj hne hij <;> first
          | exact absurd rfl hne | exact absurd hij (by decide) | exact h1 rfl | exact h2 rfl
          | exact hx0z hadj.symm | exact hx0z hadj | exact hx1z hadj.symm | exact hx1z hadj
          | exact hx0_23.1 hadj | exact hx0_23.1 hadj.symm
          | exact hx0_23.2 hadj | exact hx0_23.2 hadj.symm
          | exact hx1_23.1 hadj | exact hx1_23.1 hadj.symm
          | exact hx1_23.2 hadj | exact hx1_23.2 hadj.symm
          | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm))
      _ hobs
  · have hx0f2 : Gᶜ.Adj x0 (f 2) := of_decide_eq_true ha52
    have hx1f3 : Gᶜ.Adj x1 (f 3) := of_decide_eq_true ha63
    have hnx0x1 : ¬ Gᶜ.Adj x0 x1 := of_decide_eq_false he56
    obtain ⟨w, _hwM, a, haM, b, hbM, hsep⟩ := exists_sep_compl_of_isPrimeGraph hP
      (show ({f 0, f 2} : Set V).Nontrivial from ⟨f 0, by simp, f 2, by simp,
        hinj_f.ne (by decide)⟩)
      (fun hu ↦ by
        have h1 : f 1 ∈ ({f 0, f 2} : Set V) := hu ▸ Set.mem_univ _
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        exact h1.elim (hinj_f.ne (by decide)) (hinj_f.ne (by decide)))
    have hsep' : ¬ (Gᶜ.Adj w (f 0) ↔ Gᶜ.Adj w (f 2)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haM hbM
      rcases haM with rfl | rfl <;> rcases hbM with rfl | rfl
      · exact (hsep Iff.rfl).elim
      · exact hsep
      · exact fun h ↦ hsep h.symm
      · exact (hsep Iff.rfl).elim
    by_cases hw0 : Gᶜ.Adj w (f 0) <;> by_cases hw2 : Gᶜ.Adj w (f 2)
    · exact (hsep' ⟨fun _ ↦ hw2, fun _ ↦ hw0⟩).elim
    · have hw_13 : ¬ Gᶜ.Adj w (f 1) ∧ ¬ Gᶜ.Adj w (f 3) := by
        have hc := c4_classify_attach_compl hP5 h01 h12 h23 h30 hn02 hn13 w
        have hn3 := hno3 w
        by_cases hw1 : Gᶜ.Adj w (f 1) <;> by_cases hw3 : Gᶜ.Adj w (f 3)
        · exact (hn3.2.2.2 ⟨hw3, hw0, hw1, hw2⟩).elim
        · exact (hc.1 ⟨hw0, hw1, hw2, hw3⟩).elim
        · exact (hc.2.2.2 ⟨hw3, hw0, hw1, hw2⟩).elim
        · exact ⟨hw1, hw3⟩
      exact c4_M4_w_elim hP5 hKite hinj_f h01 h12 h23 h30 hn02 hn13 hz0 hz1 hz2 hz3
        hx0z hx1z hnx0x1 hx0_ne_z hx1_ne_z hx0_ne_x1
        hx0f0 hx0f2 hx0_23.1 hx0_23.2 hx1f1 hx1f3 hx1_23.1 hx1_23.2 hw0 hw2
        hw_13.1 hw_13.2
    · have hw_13 : ¬ Gᶜ.Adj w (f 1) ∧ ¬ Gᶜ.Adj w (f 3) := by
        have hc := c4_classify_attach_compl hP5 h01 h12 h23 h30 hn02 hn13 w
        have hn3 := hno3 w
        by_cases hw1 : Gᶜ.Adj w (f 1) <;> by_cases hw3 : Gᶜ.Adj w (f 3)
        · exact (hn3.2.1 ⟨hw1, hw2, hw3, hw0⟩).elim
        · exact (hc.2.1 ⟨hw1, hw2, hw3, hw0⟩).elim
        · exact (hc.2.2.1 ⟨hw2, hw3, hw0, hw1⟩).elim
        · exact ⟨hw1, hw3⟩
      let f' : Fin 4 → V := ![f 2, f 3, f 0, f 1]
      have hinj' : Function.Injective f' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (dsimp [f'] at hij; exact absurd hij (hinj_f.ne (by decide)))
      exact c4_M4_w_elim hP5 hKite hinj' h23 h30 h01 h12 (fun h ↦ hn02 h.symm)
        (fun h ↦ hn13 h.symm) hz2 hz3 hz0 hz1 hx0z hx1z hnx0x1 hx0_ne_z hx1_ne_z hx0_ne_x1
        hx0f2 hx0f0 hx0_23.2 hx0_23.1 hx1f3 hx1f1 hx1_23.2 hx1_23.1 hw2 hw0
        hw_13.2 hw_13.1
    · exact (hsep' ⟨fun h ↦ (hw0 h).elim, fun h ↦ (hw2 h).elim⟩).elim

private lemma c4_subcaseB_no_empty {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hConnC : Gᶜ.Connected)
    {f : Fin 4 → V} (hinj_f : Function.Injective f)
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3))
    (hno3 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ ¬ Gᶜ.Adj x (f 3)) ∧
      ¬ (Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ ¬ Gᶜ.Adj x (f 0)) ∧
      ¬ (Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ ¬ Gᶜ.Adj x (f 1)) ∧
      ¬ (Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ ¬ Gᶜ.Adj x (f 2)))
    (hno4 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3)))
    {u : V} (h0 : ¬ Gᶜ.Adj u (f 0)) (h1 : ¬ Gᶜ.Adj u (f 1))
    (h2 : ¬ Gᶜ.Adj u (f 2)) (h3 : ¬ Gᶜ.Adj u (f 3)) : False := by
  classical
  have hv_class := c4_classify_7_compl hP5 h01 h12 h23 h30 hn02 hn13 hno3 hno4
  let S0 : Set V :=
    {x : V | ¬ Gᶜ.Adj x (f 0) ∧ ¬ Gᶜ.Adj x (f 1) ∧ ¬ Gᶜ.Adj x (f 2) ∧ ¬ Gᶜ.Adj x (f 3)}
  have huC : u ∈ S0 := ⟨h0, h1, h2, h3⟩
  obtain ⟨wk⟩ := hConnC u (f 0)
  have hstep : ∀ {s t : V}, Gᶜ.Walk s t →
      (¬ Gᶜ.Adj s (f 0) ∧ ¬ Gᶜ.Adj s (f 1) ∧ ¬ Gᶜ.Adj s (f 2) ∧ ¬ Gᶜ.Adj s (f 3)) →
      (Gᶜ.Adj t (f 0) ∨ Gᶜ.Adj t (f 1) ∨ Gᶜ.Adj t (f 2) ∨ Gᶜ.Adj t (f 3)) →
      ∃ a b : V, (¬ Gᶜ.Adj a (f 0) ∧ ¬ Gᶜ.Adj a (f 1) ∧ ¬ Gᶜ.Adj a (f 2) ∧ ¬ Gᶜ.Adj a (f 3)) ∧
        (Gᶜ.Adj b (f 0) ∨ Gᶜ.Adj b (f 1) ∨ Gᶜ.Adj b (f 2) ∨ Gᶜ.Adj b (f 3)) ∧ Gᶜ.Adj a b := by
    intro s t w hs ht
    induction w with
    | nil =>
      rcases ht with h | h | h | h <;> first
        | exact (hs.1 h).elim | exact (hs.2.1 h).elim
        | exact (hs.2.2.1 h).elim | exact (hs.2.2.2 h).elim
    | @cons p q _ hpq _rest ih =>
      by_cases hq : Gᶜ.Adj q (f 0) ∨ Gᶜ.Adj q (f 1) ∨ Gᶜ.Adj q (f 2) ∨ Gᶜ.Adj q (f 3)
      · exact ⟨p, q, hs, hq, hpq⟩
      · push Not at hq
        exact ih hq ht
  obtain ⟨a, b, ha, hb, hab⟩ := hstep wk huC (Or.inr (Or.inl h01))
  have haf : ∀ i : Fin 4, a ≠ f i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact ha.2.1 (h ▸ h01)
    · exact ha.1 (h ▸ h01.symm)
    · exact ha.2.1 (h ▸ h12.symm)
    · exact ha.2.2.1 (h ▸ h23.symm)
  have hbf : ∀ i : Fin 4, b ≠ f i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact ha.1 (h ▸ hab)
    · exact ha.2.1 (h ▸ hab)
    · exact ha.2.2.1 (h ▸ hab)
    · exact ha.2.2.2 (h ▸ hab)
  let v6 : Fin 6 → V := ![f 0, f 1, f 2, f 3, a, b]
  have hv6_inj : Function.Injective v6 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | dsimp [v6] at hij
        first
      | exact absurd hij (hinj_f.ne (by decide))
      | exact absurd hij (haf _).symm | exact absurd hij (haf _)
      | exact absurd hij (hbf _).symm | exact absurd hij (hbf _)
      | exact absurd hij (Gᶜ.ne_of_adj hab) | exact absurd hij (Gᶜ.ne_of_adj hab).symm
  let w0 := decide (Gᶜ.Adj b (f 0))
  let w1 := decide (Gᶜ.Adj b (f 1))
  let w2 := decide (Gᶜ.Adj b (f 2))
  let w3 := decide (Gᶜ.Adj b (f 3))
  have hw_ne' : (w0 || w1 || w2 || w3) = true := by
    rcases hb with h | h | h | h <;> simp [w0, w1, w2, w3, h]
  have hw_b : !((w0 && w1 && !w2 && !w3) || (!w0 && w1 && w2 && !w3) ||
      (!w0 && !w1 && w2 && w3) || (w0 && !w1 && !w2 && w3) ||
      (w0 && w1 && w2) || (w0 && w1 && w3) || (w0 && w2 && w3) || (w1 && w2 && w3)) = true := by
    rcases hv_class b with h | h | h | h | h | h | h <;>
      simp [w0, w1, w2, w3, h.1, h.2.1, h.2.2.1, h.2.2.2]
  let m6 : Fin 6 → Fin 6 → Bool := fun i j ↦ match i, j with
    | 0, 1 | 1, 2 | 2, 3 | 3, 0 | 4, 5 => true
    | 5, 0 => w0 | 5, 1 => w1 | 5, 2 => w2 | 5, 3 => w3
    | _, _ => false
  exact false_of_hasObs_symMat hP5 hKite v6 hv6_inj m6
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only [m6, v6] at h ⊢
      all_goals first
        | exact False.elim (Bool.false_ne_true h)
        | exact h01 | exact h12 | exact h23 | exact h30 | exact hab | exact of_decide_eq_true h)
    (fun i j hij h1 h2 hadj ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only [m6] at h1 h2 <;>
        dsimp only [v6] at hadj hij
      all_goals first
        | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
        | exact hn02 hadj | exact hn02 hadj.symm | exact hn13 hadj | exact hn13 hadj.symm
        | exact ha.1 hadj | exact ha.1 hadj.symm | exact ha.2.1 hadj | exact ha.2.1 hadj.symm
        | exact ha.2.2.1 hadj | exact ha.2.2.1 hadj.symm
        | exact ha.2.2.2 hadj | exact ha.2.2.2 hadj.symm
        | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm))
    _ (bool_S_empty_adj w0 w1 w2 w3 hw_ne' hw_b)

private lemma c4_subcaseB_S_indep {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hP : Gᶜ.IsPrimeGraph)
    {f' : Fin 4 → V} (hinj' : Function.Injective f')
    (h01' : Gᶜ.Adj (f' 0) (f' 1)) (h12' : Gᶜ.Adj (f' 1) (f' 2))
    (h23' : Gᶜ.Adj (f' 2) (f' 3)) (h30' : Gᶜ.Adj (f' 3) (f' 0))
    (hn02' : ¬ Gᶜ.Adj (f' 0) (f' 2)) (hn13' : ¬ Gᶜ.Adj (f' 1) (f' 3))
    (hno3' : ∀ x : V,
      ¬ (Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ ¬ Gᶜ.Adj x (f' 3)) ∧
      ¬ (Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3) ∧ ¬ Gᶜ.Adj x (f' 0)) ∧
      ¬ (Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3) ∧ Gᶜ.Adj x (f' 0) ∧ ¬ Gᶜ.Adj x (f' 1)) ∧
      ¬ (Gᶜ.Adj x (f' 3) ∧ Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ ¬ Gᶜ.Adj x (f' 2)))
    (hno4' : ∀ x : V,
      ¬ (Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3)))
    (b2 : Bool) {u v : V}
    (hu : Gᶜ.Adj u (f' 0) ∧ ¬ Gᶜ.Adj u (f' 1) ∧ (Gᶜ.Adj u (f' 2) ↔ b2 = true) ∧
      ¬ Gᶜ.Adj u (f' 3))
    (hv : Gᶜ.Adj v (f' 0) ∧ ¬ Gᶜ.Adj v (f' 1) ∧ (Gᶜ.Adj v (f' 2) ↔ b2 = true) ∧
      ¬ Gᶜ.Adj v (f' 3)) :
    ¬ Gᶜ.Adj u v := by
  classical
  intro huv
  by_cases hu1 : u = f' 1
  · exact hv.2.1 (hu1 ▸ huv.symm)
  by_cases hu3 : u = f' 3
  · exact hv.2.2.2 (hu3 ▸ huv.symm)
  by_cases hv1 : v = f' 1
  · exact hu.2.1 (hv1 ▸ huv)
  by_cases hv3 : v = f' 3
  · exact hu.2.2.2 (hv3 ▸ huv)
  let S : Set V := {m : V | Gᶜ.Adj m (f' 0) ∧ ¬ Gᶜ.Adj m (f' 1) ∧
    (Gᶜ.Adj m (f' 2) ↔ b2 = true) ∧ ¬ Gᶜ.Adj m (f' 3) ∧ m ≠ f' 1 ∧ m ≠ f' 3}
  have huS : u ∈ S := ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, hu1, hu3⟩
  have hvS : v ∈ S := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hv1, hv3⟩
  let c₀ : (Gᶜ.induce S).ConnectedComponent := (Gᶜ.induce S).connectedComponentMk ⟨u, huS⟩
  let C : Set V := {w : V | ∃ hw : w ∈ S, (Gᶜ.induce S).connectedComponentMk ⟨w, hw⟩ = c₀}
  have hC_sub : C ⊆ S := fun _ h ↦ h.1
  have huC : u ∈ C := ⟨huS, rfl⟩
  have hvC : v ∈ C := ⟨hvS, ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable (show (Gᶜ.induce S).Adj ⟨v, hvS⟩ ⟨u, huS⟩ from huv.symm))⟩
  have hCn : C.Nontrivial := ⟨u, huC, v, hvC, Gᶜ.ne_of_adj huv⟩
  have hS_not_f : ∀ m ∈ S, ∀ i : Fin 4, m ≠ f' i := fun m hm i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact Gᶜ.loopless.irrefl _ (h ▸ hm.1)
    · exact hm.2.2.2.2.1 h
    · exact hn02' (h ▸ hm.1).symm
    · exact hm.2.2.2.2.2 h
  have hCu : C ≠ Set.univ := fun hun ↦ hS_not_f (f' 0) (hC_sub (hun ▸ Set.mem_univ _)) 0 rfl
  have hCconn : (Gᶜ.induce C).Connected := connected_induce_connectedComponentMk Gᶜ huS
  obtain ⟨x, hxC, a, haC, b, hbC, hab, hxa, hnxb⟩ :=
    exists_walk_sep_compl_of_isPrimeGraph hP hCn hCu hCconn
  have haS := hC_sub haC
  have hbS := hC_sub hbC
  have hx_notS : x ∉ S := fun hxS ↦ hxC ⟨hxS, (ConnectedComponent.eq.mpr
    (show (Gᶜ.induce S).Adj ⟨x, hxS⟩ ⟨a, haS⟩ from hxa).reachable).trans haC.2⟩
  have hxf' : ∀ i : Fin 4, x ≠ f' i := fun i h ↦ by
    fin_cases i <;> dsimp only at h
    · exact hnxb (h ▸ hbS.1.symm)
    · exact haS.2.1 (h ▸ hxa.symm)
    · cases hb2 : b2
      · exact Bool.false_ne_true ((hb2 ▸ haS.2.2.1).mp (h ▸ hxa.symm))
      · exact hnxb (h ▸ (hbS.2.2.1.mpr hb2).symm)
    · exact haS.2.2.2.1 (h ▸ hxa.symm)
  let v7 : Fin 7 → V := ![f' 0, f' 1, f' 2, f' 3, a, b, x]
  have hv7_inj : Function.Injective v7 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | dsimp [v7] at hij
        first
      | exact absurd hij (hinj'.ne (by decide))
      | exact absurd hij (hS_not_f a haS _).symm | exact absurd hij (hS_not_f a haS _)
      | exact absurd hij (hS_not_f b hbS _).symm | exact absurd hij (hS_not_f b hbS _)
      | exact absurd hij (hxf' _).symm | exact absurd hij (hxf' _)
      | exact absurd hij (Gᶜ.ne_of_adj hab) | exact absurd hij (Gᶜ.ne_of_adj hab).symm
      | exact absurd hij (Gᶜ.ne_of_adj hxa).symm | exact absurd hij (Gᶜ.ne_of_adj hxa)
      | exact absurd hij (fun h ↦ hxC (h ▸ hbC))
  let x0 := decide (Gᶜ.Adj x (f' 0))
  let x1 := decide (Gᶜ.Adj x (f' 1))
  let x2 := decide (Gᶜ.Adj x (f' 2))
  let x3 := decide (Gᶜ.Adj x (f' 3))
  have hx_b : !((x0 && x1 && !x2 && !x3) || (!x0 && x1 && x2 && !x3) ||
      (!x0 && !x1 && x2 && x3) || (x0 && !x1 && !x2 && x3) ||
      (x0 && x1 && x2) || (x0 && x1 && x3) || (x0 && x2 && x3) || (x1 && x2 && x3)) = true := by
    rcases c4_classify_7_compl hP5 h01' h12' h23' h30' hn02' hn13' hno3' hno4' x with
      h | h | h | h | h | h | h <;> simp [x0, x1, x2, x3, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hx_notS_b : !((x0 == true) && (x1 == false) && (x2 == b2) && (x3 == false)) =
    true := by
    rw [Bool.not_eq_true']
    by_contra hno
    have hno' : ((x0 == true) && (x1 == false) && (x2 == b2) && (x3 == false)) = true := by
      cases h : ((x0 == true) && (x1 == false) && (x2 == b2) && (x3 == false)) <;> simp_all
    simp only [Bool.and_eq_true, beq_iff_eq] at hno'
    exact hx_notS ⟨of_decide_eq_true hno'.1.1.1, of_decide_eq_false hno'.1.1.2,
      ⟨fun hx ↦ hno'.1.2.symm.trans (decide_eq_true hx),
       fun hb ↦ of_decide_eq_true (hno'.1.2.trans hb)⟩,
      of_decide_eq_false hno'.2, hxf' 1, hxf' 3⟩
  let m7 : Fin 7 → Fin 7 → Bool := fun i j ↦ match i, j with
    | 0, 1 | 1, 2 | 2, 3 | 3, 0 | 4, 0 | 5, 0 | 4, 5 | 6, 4 => true
    | 4, 2 | 5, 2 => b2
    | 6, 0 => x0 | 6, 1 => x1 | 6, 2 => x2 | 6, 3 => x3
    | _, _ => false
  exact false_of_hasObs_c4_fin7 hP5 hKite v7 hv7_inj h01' h12' h23' h30' hn02' hn13' m7
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j hij h ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only [m7, v7] at hij h ⊢ <;> first
        | exact absurd hij (by decide) | exact False.elim (Bool.false_ne_true h)
        | exact haS.1 | exact hbS.1 | exact hab | exact hxa
        | exact haS.2.2.1.mpr h | exact hbS.2.2.1.mpr h | exact of_decide_eq_true h)
    (fun i j hne hij h1 h2 hadj ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only [m7] at h1 h2 <;>
        dsimp only [v7] at hadj hne hij <;> first
        | exact absurd rfl hne | exact absurd hij (by decide) | exact h1 rfl | exact h2 rfl
        | exact haS.2.1 hadj | exact haS.2.1 hadj.symm
        | exact h1 (haS.2.2.1.mp hadj) | exact h2 (haS.2.2.1.mp hadj.symm)
        | exact haS.2.2.2.1 hadj | exact haS.2.2.2.1 hadj.symm
        | exact hbS.2.1 hadj | exact hbS.2.1 hadj.symm
        | exact h1 (hbS.2.2.1.mp hadj) | exact h2 (hbS.2.2.1.mp hadj.symm)
        | exact hbS.2.2.2.1 hadj | exact hbS.2.2.2.1 hadj.symm
        | exact hnxb hadj | exact hnxb hadj.symm
        | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm))
    _ (bool_S_comp b2 x0 x1 x2 x3 hx_b hx_notS_b)

private lemma c4_subcaseB_bipartite {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hP : Gᶜ.IsPrimeGraph)
    (hConnC : Gᶜ.Connected)
    {f : Fin 4 → V} (hinj_f : Function.Injective f)
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3))
    (hno3 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ ¬ Gᶜ.Adj x (f 3)) ∧
      ¬ (Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ ¬ Gᶜ.Adj x (f 0)) ∧
      ¬ (Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ ¬ Gᶜ.Adj x (f 1)) ∧
      ¬ (Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ ¬ Gᶜ.Adj x (f 2)))
    (hno4 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3))) :
    Gᶜ.IsBipartite := by
  classical
  have hv_class := c4_classify_7_compl hP5 h01 h12 h23 h30 hn02 hn13 hno3 hno4
  have hno_empty : ∀ u : V, ¬ Gᶜ.Adj u (f 0) → ¬ Gᶜ.Adj u (f 1) →
      ¬ Gᶜ.Adj u (f 2) → ¬ Gᶜ.Adj u (f 3) → False := fun u h0 h1 h2 h3 ↦
    c4_subcaseB_no_empty hP5 hKite hConnC hinj_f h01 h12 h23 h30 hn02 hn13 hno3 hno4 h0 h1 h2 h3
  have hS0_indep : ∀ {f' : Fin 4 → V}, Function.Injective f' →
      Gᶜ.Adj (f' 0) (f' 1) → Gᶜ.Adj (f' 1) (f' 2) →
      Gᶜ.Adj (f' 2) (f' 3) → Gᶜ.Adj (f' 3) (f' 0) →
      ¬ Gᶜ.Adj (f' 0) (f' 2) → ¬ Gᶜ.Adj (f' 1) (f' 3) →
      (∀ x : V,
        ¬ (Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ ¬ Gᶜ.Adj x (f' 3)) ∧
        ¬ (Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3) ∧ ¬ Gᶜ.Adj x (f' 0)) ∧
        ¬ (Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3) ∧ Gᶜ.Adj x (f' 0) ∧ ¬ Gᶜ.Adj x (f' 1)) ∧
        ¬ (Gᶜ.Adj x (f' 3) ∧ Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ ¬ Gᶜ.Adj x (f' 2))) →
      (∀ x : V,
        ¬ (Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3))) →
      ∀ {u v : V},
      (Gᶜ.Adj u (f' 0) ∧ ¬ Gᶜ.Adj u (f' 1) ∧ ¬ Gᶜ.Adj u (f' 2) ∧ ¬ Gᶜ.Adj u (f' 3)) →
      (Gᶜ.Adj v (f' 0) ∧ ¬ Gᶜ.Adj v (f' 1) ∧ ¬ Gᶜ.Adj v (f' 2) ∧ ¬ Gᶜ.Adj v (f' 3)) →
      ¬ Gᶜ.Adj u v :=
    fun {f'} hinj' h01' h12' h23' h30' hn02' hn13' hno3' hno4' {u v} hu hv ↦
      c4_subcaseB_S_indep hP5 hKite hP hinj' h01' h12' h23' h30' hn02' hn13' hno3' hno4' false
        ⟨hu.1, hu.2.1, iff_of_false hu.2.2.1 Bool.false_ne_true, hu.2.2.2⟩
        ⟨hv.1, hv.2.1, iff_of_false hv.2.2.1 Bool.false_ne_true, hv.2.2.2⟩
  have hS02_indep : ∀ {f' : Fin 4 → V}, Function.Injective f' →
      Gᶜ.Adj (f' 0) (f' 1) → Gᶜ.Adj (f' 1) (f' 2) →
      Gᶜ.Adj (f' 2) (f' 3) → Gᶜ.Adj (f' 3) (f' 0) →
      ¬ Gᶜ.Adj (f' 0) (f' 2) → ¬ Gᶜ.Adj (f' 1) (f' 3) →
      (∀ x : V,
        ¬ (Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ ¬ Gᶜ.Adj x (f' 3)) ∧
        ¬ (Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3) ∧ ¬ Gᶜ.Adj x (f' 0)) ∧
        ¬ (Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3) ∧ Gᶜ.Adj x (f' 0) ∧ ¬ Gᶜ.Adj x (f' 1)) ∧
        ¬ (Gᶜ.Adj x (f' 3) ∧ Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ ¬ Gᶜ.Adj x (f' 2))) →
      (∀ x : V,
        ¬ (Gᶜ.Adj x (f' 0) ∧ Gᶜ.Adj x (f' 1) ∧ Gᶜ.Adj x (f' 2) ∧ Gᶜ.Adj x (f' 3))) →
      ∀ {u v : V},
      (Gᶜ.Adj u (f' 0) ∧ ¬ Gᶜ.Adj u (f' 1) ∧ Gᶜ.Adj u (f' 2) ∧ ¬ Gᶜ.Adj u (f' 3)) →
      (Gᶜ.Adj v (f' 0) ∧ ¬ Gᶜ.Adj v (f' 1) ∧ Gᶜ.Adj v (f' 2) ∧ ¬ Gᶜ.Adj v (f' 3)) →
      ¬ Gᶜ.Adj u v :=
    fun {f'} hinj' h01' h12' h23' h30' hn02' hn13' hno3' hno4' {u v} hu hv ↦
      c4_subcaseB_S_indep hP5 hKite hP hinj' h01' h12' h23' h30' hn02' hn13' hno3' hno4' true
        ⟨hu.1, hu.2.1, iff_of_true hu.2.2.1 rfl, hu.2.2.2⟩
        ⟨hv.1, hv.2.1, iff_of_true hv.2.2.1 rfl, hv.2.2.2⟩
  have hS02_opp : ∀ {f' : Fin 4 → V},
      Gᶜ.Adj (f' 0) (f' 1) → Gᶜ.Adj (f' 1) (f' 2) →
      Gᶜ.Adj (f' 2) (f' 3) → Gᶜ.Adj (f' 3) (f' 0) →
      ¬ Gᶜ.Adj (f' 0) (f' 2) → ¬ Gᶜ.Adj (f' 1) (f' 3) →
      ∀ {a b : V},
      (Gᶜ.Adj a (f' 0) ∧ ¬ Gᶜ.Adj a (f' 1) ∧ ¬ Gᶜ.Adj a (f' 2) ∧ ¬ Gᶜ.Adj a (f' 3)) →
      (Gᶜ.Adj b (f' 0) ∧ ¬ Gᶜ.Adj b (f' 1) ∧ Gᶜ.Adj b (f' 2) ∧ ¬ Gᶜ.Adj b (f' 3)) →
      ¬ Gᶜ.Adj a b := fun {f'} h01' h12' _ _ hn02' _ {a b} ha hb hab ↦
    not_house_compl_of_pathGraphFive hP5 hn02' (fun h ↦ ha.2.2.1 h.symm) ha.2.1
      (fun h ↦ hb.2.1 h.symm)
      ha.1.symm h01' hb.1.symm h12'.symm hb.2.2.1.symm hab
  have hS0_opp_adj' : ∀ {f' : Fin 4 → V}, Function.Injective f' →
      Gᶜ.Adj (f' 0) (f' 1) → Gᶜ.Adj (f' 3) (f' 0) →
      ¬ Gᶜ.Adj (f' 1) (f' 3) →
      ∀ {a b : V},
      (Gᶜ.Adj a (f' 0) ∧ ¬ Gᶜ.Adj a (f' 1) ∧ ¬ Gᶜ.Adj a (f' 2) ∧ ¬ Gᶜ.Adj a (f' 3)) →
      (¬ Gᶜ.Adj b (f' 0) ∧ ¬ Gᶜ.Adj b (f' 1) ∧ Gᶜ.Adj b (f' 2) ∧ ¬ Gᶜ.Adj b (f' 3)) →
      ¬ Gᶜ.Adj a b := fun {f'} hinj' h01' h30' hn13' {a b} ha hb hab ↦
    not_chair_compl_of_kiteGraphP4 hKite (hinj'.ne (by decide)) ha.2.1 (fun h ↦ hb.2.1 h.symm)
      hb.1 ha.2.2.2 hn13' hb.2.2.2 hab ha.1 h01'.symm h30'.symm
  let rot1 : Fin 4 → V := ![f 1, f 2, f 3, f 0]
  have hrot1_inj : Function.Injective rot1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (dsimp [rot1] at hij; exact absurd hij (hinj_f.ne (by decide)))
  let rot2 : Fin 4 → V := ![f 2, f 3, f 0, f 1]
  have hrot2_inj : Function.Injective rot2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (dsimp [rot2] at hij; exact absurd hij (hinj_f.ne (by decide)))
  let rot3 : Fin 4 → V := ![f 3, f 0, f 1, f 2]
  have hrot3_inj : Function.Injective rot3 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (dsimp [rot3] at hij; exact absurd hij (hinj_f.ne (by decide)))
  have hno3_1 : ∀ x : V,
      ¬ (Gᶜ.Adj x (rot1 0) ∧ Gᶜ.Adj x (rot1 1) ∧ Gᶜ.Adj x (rot1 2) ∧ ¬ Gᶜ.Adj x (rot1 3)) ∧
      ¬ (Gᶜ.Adj x (rot1 1) ∧ Gᶜ.Adj x (rot1 2) ∧ Gᶜ.Adj x (rot1 3) ∧ ¬ Gᶜ.Adj x (rot1 0)) ∧
      ¬ (Gᶜ.Adj x (rot1 2) ∧ Gᶜ.Adj x (rot1 3) ∧ Gᶜ.Adj x (rot1 0) ∧ ¬ Gᶜ.Adj x (rot1 1)) ∧
      ¬ (Gᶜ.Adj x (rot1 3) ∧ Gᶜ.Adj x (rot1 0) ∧ Gᶜ.Adj x (rot1 1) ∧ ¬ Gᶜ.Adj x (rot1 2)) :=
    fun x ↦ ⟨(hno3 x).2.1, (hno3 x).2.2.1, (hno3 x).2.2.2, (hno3 x).1⟩
  have hno3_2 : ∀ x : V,
      ¬ (Gᶜ.Adj x (rot2 0) ∧ Gᶜ.Adj x (rot2 1) ∧ Gᶜ.Adj x (rot2 2) ∧ ¬ Gᶜ.Adj x (rot2 3)) ∧
      ¬ (Gᶜ.Adj x (rot2 1) ∧ Gᶜ.Adj x (rot2 2) ∧ Gᶜ.Adj x (rot2 3) ∧ ¬ Gᶜ.Adj x (rot2 0)) ∧
      ¬ (Gᶜ.Adj x (rot2 2) ∧ Gᶜ.Adj x (rot2 3) ∧ Gᶜ.Adj x (rot2 0) ∧ ¬ Gᶜ.Adj x (rot2 1)) ∧
      ¬ (Gᶜ.Adj x (rot2 3) ∧ Gᶜ.Adj x (rot2 0) ∧ Gᶜ.Adj x (rot2 1) ∧ ¬ Gᶜ.Adj x (rot2 2)) :=
    fun x ↦ ⟨(hno3 x).2.2.1, (hno3 x).2.2.2, (hno3 x).1, (hno3 x).2.1⟩
  have hno3_3 : ∀ x : V,
      ¬ (Gᶜ.Adj x (rot3 0) ∧ Gᶜ.Adj x (rot3 1) ∧ Gᶜ.Adj x (rot3 2) ∧ ¬ Gᶜ.Adj x (rot3 3)) ∧
      ¬ (Gᶜ.Adj x (rot3 1) ∧ Gᶜ.Adj x (rot3 2) ∧ Gᶜ.Adj x (rot3 3) ∧ ¬ Gᶜ.Adj x (rot3 0)) ∧
      ¬ (Gᶜ.Adj x (rot3 2) ∧ Gᶜ.Adj x (rot3 3) ∧ Gᶜ.Adj x (rot3 0) ∧ ¬ Gᶜ.Adj x (rot3 1)) ∧
      ¬ (Gᶜ.Adj x (rot3 3) ∧ Gᶜ.Adj x (rot3 0) ∧ Gᶜ.Adj x (rot3 1) ∧ ¬ Gᶜ.Adj x (rot3 2)) :=
    fun x ↦ ⟨(hno3 x).2.2.2, (hno3 x).1, (hno3 x).2.1, (hno3 x).2.2.1⟩
  let inX : V → Prop := fun v ↦
    v = f 0 ∨ v = f 2 ∨
    (¬ Gᶜ.Adj v (f 0) ∧ Gᶜ.Adj v (f 1) ∧ ¬ Gᶜ.Adj v (f 2) ∧ ¬ Gᶜ.Adj v (f 3)) ∨
    (¬ Gᶜ.Adj v (f 0) ∧ ¬ Gᶜ.Adj v (f 1) ∧ ¬ Gᶜ.Adj v (f 2) ∧ Gᶜ.Adj v (f 3)) ∨
    (¬ Gᶜ.Adj v (f 0) ∧ Gᶜ.Adj v (f 1) ∧ ¬ Gᶜ.Adj v (f 2) ∧ Gᶜ.Adj v (f 3))
  let inY : V → Prop := fun v ↦
    v = f 1 ∨ v = f 3 ∨
    (Gᶜ.Adj v (f 0) ∧ ¬ Gᶜ.Adj v (f 1) ∧ ¬ Gᶜ.Adj v (f 2) ∧ ¬ Gᶜ.Adj v (f 3)) ∨
    (¬ Gᶜ.Adj v (f 0) ∧ ¬ Gᶜ.Adj v (f 1) ∧ Gᶜ.Adj v (f 2) ∧ ¬ Gᶜ.Adj v (f 3)) ∨
    (Gᶜ.Adj v (f 0) ∧ ¬ Gᶜ.Adj v (f 1) ∧ Gᶜ.Adj v (f 2) ∧ ¬ Gᶜ.Adj v (f 3))
  have hcover : ∀ v : V, inX v ∨ inY v := by
    intro v
    by_cases hf0 : v = f 0
    · exact Or.inl (Or.inl hf0)
    by_cases hf1 : v = f 1
    · exact Or.inr (Or.inl hf1)
    by_cases hf2 : v = f 2
    · exact Or.inl (Or.inr (Or.inl hf2))
    by_cases hf3 : v = f 3
    · exact Or.inr (Or.inr (Or.inl hf3))
    rcases hv_class v with hE | h0 | h1 | h2 | h3 | h02 | h13
    · exact (hno_empty v hE.1 hE.2.1 hE.2.2.1 hE.2.2.2).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h02))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h13))))
  have hX_indep : ∀ {u v : V}, inX u → inX v → ¬ Gᶜ.Adj u v := by
    intro u v hu hv huv
    rcases hu with rfl | rfl | hu | hu | hu <;> rcases hv with rfl | rfl | hv | hv | hv
    · exact Gᶜ.loopless.irrefl _ huv
    · exact hn02 huv
    · exact hv.1 huv.symm
    · exact hv.1 huv.symm
    · exact hv.1 huv.symm
    · exact hn02 huv.symm
    · exact Gᶜ.loopless.irrefl _ huv
    · exact hv.2.2.1 huv.symm
    · exact hv.2.2.1 huv.symm
    · exact hv.2.2.1 huv.symm
    · exact hu.1 huv
    · exact hu.2.2.1 huv
    · exact hS0_indep hrot1_inj h12 h23 h30 h01 hn13 (fun h ↦ hn02 h.symm) hno3_1
        (fun x h ↦ hno4 x ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩)
        ⟨hu.2.1, hu.2.2.1, hu.2.2.2, hu.1⟩ ⟨hv.2.1, hv.2.2.1, hv.2.2.2, hv.1⟩ huv
    · exact hS0_opp_adj' hrot1_inj h12 h01 (fun h ↦ hn02 h.symm)
        ⟨hu.2.1, hu.2.2.1, hu.2.2.2, hu.1⟩ ⟨hv.2.1, hv.2.2.1, hv.2.2.2, hv.1⟩ huv
    · exact hS02_opp (f' := rot1) h12 h23 h30 h01 hn13 (fun h ↦ hn02 h.symm)
        ⟨hu.2.1, hu.2.2.1, hu.2.2.2, hu.1⟩ ⟨hv.2.1, hv.2.2.1, hv.2.2.2, hv.1⟩ huv
    · exact hu.1 huv
    · exact hu.2.2.1 huv
    · exact hS0_opp_adj' hrot1_inj h12 h01 (fun h ↦ hn02 h.symm)
        ⟨hv.2.1, hv.2.2.1, hv.2.2.2, hv.1⟩ ⟨hu.2.1, hu.2.2.1, hu.2.2.2, hu.1⟩ huv.symm
    · exact hS0_indep hrot3_inj h30 h01 h12 h23 (fun h ↦ hn13 h.symm) hn02 hno3_3
        (fun x h ↦ hno4 x ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩)
        ⟨hu.2.2.2, hu.1, hu.2.1, hu.2.2.1⟩ ⟨hv.2.2.2, hv.1, hv.2.1, hv.2.2.1⟩ huv
    · exact hS02_opp (f' := rot3) h30 h01 h12 h23 (fun h ↦ hn13 h.symm) hn02
        ⟨hu.2.2.2, hu.1, hu.2.1, hu.2.2.1⟩ ⟨hv.2.2.2, hv.1, hv.2.1, hv.2.2.1⟩ huv
    · exact hu.1 huv
    · exact hu.2.2.1 huv
    · exact hS02_opp (f' := rot1) h12 h23 h30 h01 hn13 (fun h ↦ hn02 h.symm)
        ⟨hv.2.1, hv.2.2.1, hv.2.2.2, hv.1⟩ ⟨hu.2.1, hu.2.2.1, hu.2.2.2, hu.1⟩ huv.symm
    · exact hS02_opp (f' := rot3) h30 h01 h12 h23 (fun h ↦ hn13 h.symm) hn02
        ⟨hv.2.2.2, hv.1, hv.2.1, hv.2.2.1⟩ ⟨hu.2.2.2, hu.1, hu.2.1, hu.2.2.1⟩ huv.symm
    · exact hS02_indep hrot1_inj h12 h23 h30 h01 hn13 (fun h ↦ hn02 h.symm) hno3_1
        (fun x h ↦ hno4 x ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩)
        ⟨hu.2.1, hu.2.2.1, hu.2.2.2, hu.1⟩ ⟨hv.2.1, hv.2.2.1, hv.2.2.2, hv.1⟩ huv
  have hY_indep : ∀ {u v : V}, inY u → inY v → ¬ Gᶜ.Adj u v := by
    intro u v hu hv huv
    rcases hu with rfl | rfl | hu | hu | hu <;> rcases hv with rfl | rfl | hv | hv | hv
    · exact Gᶜ.loopless.irrefl _ huv
    · exact hn13 huv
    · exact hv.2.1 huv.symm
    · exact hv.2.1 huv.symm
    · exact hv.2.1 huv.symm
    · exact hn13 huv.symm
    · exact Gᶜ.loopless.irrefl _ huv
    · exact hv.2.2.2 huv.symm
    · exact hv.2.2.2 huv.symm
    · exact hv.2.2.2 huv.symm
    · exact hu.2.1 huv
    · exact hu.2.2.2 huv
    · exact hS0_indep hinj_f h01 h12 h23 h30 hn02 hn13 hno3 hno4 hu hv huv
    · exact hS0_opp_adj' hinj_f h01 h30 hn13 hu hv huv
    · exact hS02_opp (f' := f) h01 h12 h23 h30 hn02 hn13 hu hv huv
    · exact hu.2.1 huv
    · exact hu.2.2.2 huv
    · exact hS0_opp_adj' hinj_f h01 h30 hn13 hv hu huv.symm
    · exact hS0_indep hrot2_inj h23 h30 h01 h12 (fun h ↦ hn02 h.symm) (fun h ↦ hn13 h.symm)
        hno3_2 (fun x h ↦ hno4 x ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩)
        ⟨hu.2.2.1, hu.2.2.2, hu.1, hu.2.1⟩ ⟨hv.2.2.1, hv.2.2.2, hv.1, hv.2.1⟩ huv
    · exact hS02_opp (f' := rot2) h23 h30 h01 h12 (fun h ↦ hn02 h.symm) (fun h ↦ hn13 h.symm)
        ⟨hu.2.2.1, hu.2.2.2, hu.1, hu.2.1⟩ ⟨hv.2.2.1, hv.2.2.2, hv.1, hv.2.1⟩ huv
    · exact hu.2.1 huv
    · exact hu.2.2.2 huv
    · exact hS02_opp (f' := f) h01 h12 h23 h30 hn02 hn13 hv hu huv.symm
    · exact hS02_opp (f' := rot2) h23 h30 h01 h12 (fun h ↦ hn02 h.symm) (fun h ↦ hn13 h.symm)
        ⟨hv.2.2.1, hv.2.2.2, hv.1, hv.2.1⟩ ⟨hu.2.2.1, hu.2.2.2, hu.1, hu.2.1⟩ huv.symm
    · exact hS02_indep hinj_f h01 h12 h23 h30 hn02 hn13 hno3 hno4 hu hv huv
  refine ⟨Coloring.mk (fun v ↦ if inX v then (0 : Fin 2) else 1) fun {u v} huv heq ↦ ?_⟩
  by_cases hu : inX u <;> by_cases hv : inX v
  · exact hX_indep hu hv huv
  · simp [hu, hv] at heq
  · simp [hu, hv] at heq
  · exact hY_indep ((hcover u).resolve_left hu) ((hcover v).resolve_left hv) huv

/-- Every prime `(P_5, kite)`-free finite graph with no dominated pair of non-adjacent vertices
and containing an induced `2K_2` has bipartite complement. -/
theorem isBipartite_compl_of_twoK2_of_p5Kite {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hP : G.IsPrimeGraph)
    (hndom : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G.neighborSet u ⊆ G.neighborSet v))
    (e2K2 : twoK2Graph ↪g G) :
    Gᶜ.IsBipartite := by
  have hPc : Gᶜ.IsPrimeGraph := isPrimeGraph_compl.mpr hP
  have h4 : 4 ≤ Nat.card V := by
    let _ : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective e2K2 e2K2.injective
  have hConnC : Gᶜ.Connected := IsPrimeGraph.connected_compl_of_three_le (by omega) hP
  let f : Fin 4 → V := ![e2K2 (.inl 0), e2K2 (.inr 0), e2K2 (.inl 1), e2K2 (.inr 1)]
  have hinj_f : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (dsimp [f] at hij; exact absurd (e2K2.injective hij) (by decide))
  have h01 : Gᶜ.Adj (f 0) (f 1) :=
    ⟨hinj_f.ne (by decide), fun h ↦ absurd (e2K2.map_rel_iff.mp h) (by decide)⟩
  have h12 : Gᶜ.Adj (f 1) (f 2) :=
    ⟨hinj_f.ne (by decide), fun h ↦ absurd (e2K2.map_rel_iff.mp h) (by decide)⟩
  have h23 : Gᶜ.Adj (f 2) (f 3) :=
    ⟨hinj_f.ne (by decide), fun h ↦ absurd (e2K2.map_rel_iff.mp h) (by decide)⟩
  have h30 : Gᶜ.Adj (f 3) (f 0) :=
    ⟨hinj_f.ne (by decide), fun h ↦ absurd (e2K2.map_rel_iff.mp h) (by decide)⟩
  have hn02 : ¬ Gᶜ.Adj (f 0) (f 2) := fun h ↦ h.2 (e2K2.map_rel_iff.mpr (by decide))
  have hn13 : ¬ Gᶜ.Adj (f 1) (f 3) := fun h ↦ h.2 (e2K2.map_rel_iff.mpr (by decide))
  have hno3 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ ¬ Gᶜ.Adj x (f 3)) ∧
      ¬ (Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ ¬ Gᶜ.Adj x (f 0)) ∧
      ¬ (Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ ¬ Gᶜ.Adj x (f 1)) ∧
      ¬ (Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ ¬ Gᶜ.Adj x (f 2)) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩
      exact c4_no_three_adj_compl hP5 hKite hPc hndom hinj_f h01 h12 h23 h30 hn02 hn13 a b c d
    · rintro ⟨a, b, c, d⟩
      let f' : Fin 4 → V := ![f 1, f 2, f 3, f 0]
      have hinj' : Function.Injective f' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (dsimp [f'] at hij; exact absurd hij (hinj_f.ne (by decide)))
      exact c4_no_three_adj_compl hP5 hKite hPc hndom hinj' h12 h23 h30 h01 hn13
        (fun h ↦ hn02 h.symm) a b c d
    · rintro ⟨a, b, c, d⟩
      let f' : Fin 4 → V := ![f 2, f 3, f 0, f 1]
      have hinj' : Function.Injective f' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (dsimp [f'] at hij; exact absurd hij (hinj_f.ne (by decide)))
      exact c4_no_three_adj_compl hP5 hKite hPc hndom hinj' h23 h30 h01 h12
        (fun h ↦ hn02 h.symm) (fun h ↦ hn13 h.symm) a b c d
    · rintro ⟨a, b, c, d⟩
      let f' : Fin 4 → V := ![f 3, f 0, f 1, f 2]
      have hinj' : Function.Injective f' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (dsimp [f'] at hij; exact absurd hij (hinj_f.ne (by decide)))
      exact c4_no_three_adj_compl hP5 hKite hPc hndom hinj' h30 h01 h12 h23
        (fun h ↦ hn13 h.symm) hn02 a b c d
  have hno4 : ∀ x : V,
      ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3)) := by
    intro x ⟨h0, h1, h2, h3⟩
    exact c4_no_four_adj hP5 hKite hPc hndom hinj_f h01 h12 h23 h30 hn02 hn13 h0 h1 h2 h3
  exact c4_subcaseB_bipartite hP5 hKite hPc hConnC hinj_f h01 h12 h23 h30 hn02 hn13 hno3 hno4

end MainTheorem

end PaperLib.SimpleGraph
