/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompletePair.PathsOrAntipaths
import Mathlib.Tactic.TypeStar

/-!
# Even paths with complete ends

For graphs in the class `F₅`, let `X` and `Y` be disjoint nonempty anticonnected sets complete to
each other, and let an even path have its first vertex as the only `X`-complete vertex and its last
vertex as the only `Y`-complete vertex. Then the path has length two, and there are two antipaths
through `X` and `Y`, exactly one of which is odd.

## Main results

* `length_two_and_antipaths_of_even_path`: the path has length two with two antipaths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.7)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Extending `p.tail` at both ends by vertices `x₁, x₂ ∈ X` gives a path of odd length disjoint
from `Y ∪ {p₁}` whose endpoints are both complete to `Y ∪ {p₁}`. -/
private theorem extended_path_props
    {W : Type*} (G : SimpleGraph W) {X Y : Set W}
    (hcompl : G.IsCompleteBetween X Y)
    {p : List W} {p₁ : W} (hp : IsPathList G p) (heven : Even (pathLength p))
    (hhead : p.head? = some p₁) (hXuniq : ∀ u ∈ p, (VertexComplete G u X ↔ u = p₁))
    (hpX : ∀ w ∈ p, w ∉ X) (hpY : ∀ w ∈ p, w ∉ Y) (h4 : 4 ≤ pathLength p)
    {x₁ x₂ : W} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    Odd (pathLength (x₁ :: (p.tail ++ [x₂]))) ∧
      (x₁ :: (p.tail ++ [x₂])).getLast? = some x₂ ∧
      (Y ∪ {p₁}) ⊆ {v : W | v ∈ x₁ :: (p.tail ++ [x₂])}ᶜ ∧
      VertexComplete G x₁ (Y ∪ {p₁}) ∧ VertexComplete G x₂ (Y ∪ {p₁}) := by
  have hplen : pathLength p = p.length - 1 := pathLength.eq_1 p
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hp₁X : VertexComplete G p₁ X := (hXuniq p₁ hp₁mem).mpr rfl
  have hpcons : p = p₁ :: p.tail := by
    cases hpl : p with
    | nil =>
      rw [hpl] at hhead
      simp only [List.head?_nil, reduceCtorEq] at hhead
    | cons a t =>
      rw [hpl] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [hhead]
      rfl
  have hp₁tail : p₁ ∉ p.tail := (List.nodup_cons.mp (hpcons ▸ path_nodup hp)).1
  have hlenP : (x₁ :: (p.tail ++ [x₂])).length = p.length + 1 := by
    simp only [List.length_cons, List.length_append, List.length_tail, List.length_nil]
    omega
  have hoddP : Odd (pathLength (x₁ :: (p.tail ++ [x₂]))) := by
    rw [pathLength.eq_1, hlenP, Nat.odd_iff]
    have h := Nat.even_iff.mp heven
    omega
  have hlastP : (x₁ :: (p.tail ++ [x₂])).getLast? = some x₂ := by
    rw [← List.cons_append]
    exact List.getLast?_concat
  have hxnotX' : ∀ x ∈ X, x ∉ Y ∪ {p₁} := by
    rintro x hx (h | rfl)
    · exact G.irrefl (hcompl hx h)
    · exact hpX x hp₁mem hx
  have hX'P : (Y ∪ {p₁}) ⊆ {v : W | v ∈ x₁ :: (p.tail ++ [x₂])}ᶜ := by
    intro z hz hzP
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hzP
    rcases hzP with rfl | h | rfl
    · exact hxnotX' z hx₁ hz
    · rcases hz with hzY | rfl
      · exact hpY z (List.mem_of_mem_tail h) hzY
      · exact hp₁tail h
    · exact hxnotX' z hx₂ hz
  have hcx : ∀ x ∈ X, VertexComplete G x (Y ∪ {p₁}) := by
    rintro x hx w (hwY | rfl)
    · exact hcompl hx hwY
    · exact (hp₁X x hx).symm
  exact ⟨hoddP, hlastP, hX'P, hcx x₁ hx₁, hcx x₂ hx₂⟩

/-- Rules out the first alternative in the complete-pair dichotomy; the second follows by reversing
the path and swapping `X` and `Y`. -/
private theorem alt_absurd {W : Type*} [Finite W]
    (G : SimpleGraph W) (hG : InF5 G) (X Y : Set W)
    (hcompl : G.IsCompleteBetween X Y) (hYa : AnticonnectedSet G Y)
    (p : List W) (p₁ pn : W) (hp : IsPathList G p)
    (heven : Even (pathLength p))
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ u ∈ p, (VertexComplete G u X ↔ u = p₁))
    (hYuniq : ∀ u ∈ p, (VertexComplete G u Y ↔ u = pn))
    (hpX : ∀ w ∈ p, w ∉ X) (hpY : ∀ w ∈ p, w ∉ Y)
    (h4 : 4 ≤ pathLength p)
    (x₁ x₂ : W) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hnadj : ¬ G.Adj x₁ x₂)
    (hP' : IsPathList G (x₁ :: (p.tail ++ [x₂]))) : False := by
  have hplen : pathLength p = p.length - 1 := pathLength.eq_1 p
  have h0lt : 0 < p.length := by omega
  have hnlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpe : p[p.length - 1]'hnlt = pn := getElem_last_of_getLast? hlast h0lt
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hnotadj : ¬ G.Adj p₁ pn := by
    rw [← hp0, ← hpe]; exact path_ends_not_adj hp (by omega)
  have hp₁ne : p₁ ≠ pn := by
    rw [← hp0, ← hpe]; exact path_ne_of_ne_index hp h0lt hnlt (by omega)
  have hp₁notY : ¬ VertexComplete G p₁ Y := fun h => hp₁ne ((hYuniq p₁ hp₁mem).mp h)
  obtain ⟨hoddP, hlastP, hX'P, hcx₁, hcx₂⟩ :=
    extended_path_props G hcompl hp heven hhead hXuniq hpX hpY h4 hx₁ hx₂
  have hplP : pathLength (x₁ :: (p.tail ++ [x₂])) = p.length := by
    rw [pathLength.eq_1]
    simp only [List.length_cons, List.length_append, List.length_tail, List.length_nil]
    omega
  obtain ⟨y₀, hy₀Y, hy₀⟩ : ∃ y ∈ Y, ¬ G.Adj p₁ y := by
    by_contra hcon
    push Not at hcon
    exact hp₁notY hcon
  have hX'anti : AnticonnectedSet G (Y ∪ {p₁}) :=
    connectedSet_union_singleton (G := Gᶜ) hYa
      ⟨y₀, hy₀Y, ⟨fun h => hpY p₁ hp₁mem (h ▸ hy₀Y), hy₀⟩⟩
  rcases complete_edge_or_short_of_odd_path G hG (x₁ :: (p.tail ++ [x₂])) x₁ x₂
      ⟨hP', rfl, hlastP⟩ hoddP (Y ∪ {p₁}) hX'P hX'anti hcx₁ hcx₂ with hedge | hthree
  · obtain ⟨u, hu, v, hv, hadjuv, hcu, hcv⟩ := hedge
    have hin : ∀ z ∈ x₁ :: (p.tail ++ [x₂]), VertexComplete G z (Y ∪ {p₁}) →
        z = x₁ ∨ z = x₂ := by
      intro z hz hcz
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h
      · exact Or.inl h
      · exfalso
        have hzn : z = pn := (hYuniq z (List.mem_of_mem_tail h)).mp (fun y hy => hcz y (Or.inl hy))
        exact hnotadj (hzn ▸ hcz p₁ (Or.inr rfl)).symm
      · exact Or.inr h
    rcases hin u hu hcu with rfl | rfl <;> rcases hin v hv hcv with rfl | rfl
    · exact hadjuv.ne rfl
    · exact hnadj hadjuv
    · exact hnadj hadjuv.symm
    · exact hadjuv.ne rfl
  · omega

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₅`, let `X, Y` be disjoint anticonnected sets complete to each other,
and let `p` be an induced path of even positive length whose only `X`-complete vertex is its first
vertex `p₁` and whose only `Y`-complete vertex is its last vertex `pn`. Then `p = [p₁, c, pn]`,
there is an antipath from `c` to `pn` with interior in `X` and an antipath from `p₁` to `c` with
interior in `Y`, and exactly one of them has odd length. This is statement 13.7 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem length_two_and_antipaths_of_even_path [Finite V] (G : SimpleGraph V) (hG : InF5 G) (X Y :
    Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pn : V) (hp : IsPathList G p)
    (heven : Even (pathLength p)) (hpos : 0 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ u ∈ p, (VertexComplete G u X ↔ u = p₁))
    (hYuniq : ∀ u ∈ p, (VertexComplete G u Y ↔ u = pn)) :
    pathLength p = 2 ∧ ∃ c : V, p = [p₁, c, pn] ∧
      ∃ Q R : List V,
        (IsAntipathFrom G Q c pn ∧ ∀ u ∈ interior Q, u ∈ X) ∧
        (IsAntipathFrom G R p₁ c ∧ ∀ u ∈ interior R, u ∈ Y) ∧
        Xor (Odd (pathLength Q)) (Odd (pathLength R)) := by
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hG
  have hplen : pathLength p = p.length - 1 := pathLength.eq_1 p
  have h2 : 2 ≤ pathLength p := by obtain ⟨k, hk⟩ := heven; omega
  have hlen : 3 ≤ p.length := by omega
  have h0lt : 0 < p.length := by omega
  have hnlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpe : p[p.length - 1]'hnlt = pn := getElem_last_of_getLast? hlast h0lt
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpnmem : pn ∈ p := mem_of_getLast?_eq_some hlast
  have hnotadj : ¬ G.Adj p₁ pn := by
    rw [← hp0, ← hpe]; exact path_ends_not_adj hp hlen
  have hp₁X : VertexComplete G p₁ X := (hXuniq p₁ hp₁mem).mpr rfl
  have hpnY : VertexComplete G pn Y := (hYuniq pn hpnmem).mpr rfl
  -- The path `p` is disjoint from both `X` and `Y`.
  have hpX : ∀ w ∈ p, w ∉ X := by
    intro w hw hwX
    have hwY : VertexComplete G w Y := hcompl hwX
    have hwn : w = pn := (hYuniq w hw).mp hwY
    exact hnotadj (hp₁X pn (hwn ▸ hwX))
  have hpY : ∀ w ∈ p, w ∉ Y := by
    intro w hw hwY
    have hwX : VertexComplete G w X := fun x hx => (hcompl hx hwY).symm
    have hw1 : w = p₁ := (hXuniq w hw).mp hwX
    exact hnotadj (hpnY p₁ (hw1 ▸ hwY)).symm
  have hpXY : ∀ w ∈ p, w ∉ X ∪ Y := fun w hw hmem => hmem.elim (hpX w hw) (hpY w hw)
  -- Apply the complete-pair dichotomy for paths and antipaths.
  rcases (paths_or_antipaths_of_complete_pair G hBerge X Y hXY hXa hYa
      hcompl p p₁ pn hp hpXY heven hpos hhead hlast hXuniq hYuniq).1 with h1 | h2 | h3
  · exfalso
    obtain ⟨h4, x₁, hx₁, x₂, hx₂, hnadj, hpath⟩ := h1
    exact alt_absurd G hG X Y hcompl hYa p p₁ pn hp heven hhead hlast hXuniq hYuniq
      hpX hpY h4 x₁ x₂ hx₁ hx₂ hnadj hpath
  · exfalso
    obtain ⟨h4, y₁, hy₁, y₂, hy₂, hnadj, hpath⟩ := h2
    have hrev : (y₁ :: (p.dropLast ++ [y₂])).reverse = y₂ :: (p.reverse.tail ++ [y₁]) := by
      simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
        List.cons_append, List.tail_reverse]
    have hpath' : IsPathList G (y₂ :: (p.reverse.tail ++ [y₁])) := by
      rw [← hrev]; exact isPathList_reverse hpath
    have hrp : IsPathFrom G p.reverse pn p₁ :=
      isPathFrom_reverse ⟨hp, hhead, hlast⟩
    exact alt_absurd G hG Y X (fun y hy x hx => (hcompl hx hy).symm) hXa
      p.reverse pn p₁ hrp.1
      (by rw [pathLength_reverse]; exact heven)
      hrp.2.1 hrp.2.2
      (fun u hu => hYuniq u (List.mem_reverse.mp hu))
      (fun u hu => hXuniq u (List.mem_reverse.mp hu))
      (fun w hw => hpY w (List.mem_reverse.mp hw))
      (fun w hw => hpX w (List.mem_reverse.mp hw))
      (by rw [pathLength_reverse]; exact h4)
      y₂ y₁ hy₂ hy₁ (fun hc => hnadj hc.symm) hpath'
  · exact h3

end PaperLib.PerfectGraph
