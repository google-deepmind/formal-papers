/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.PenultimateVertex.AntipathNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.SingleVertex
import Mathlib.Tactic.TypeStar

/-!
# Two uses of the penultimate vertex result

Two uses of the odd edge count theorem in the single vertex step need much less than its full
conclusion. In both, the result on the vertex before the end of a path already rules out a complete
penultimate vertex. This file records these two reductions.

## Main results

* `exists_antipath_to_Y_with_interior_in_X`: the antipath through `X`
* `penultimate_not_complete`: the penultimate vertex is not complete
* `penultimate_not_adj_of_two_edge_antipath`: the penultimate vertex misses `v`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Equal indices select equal entries of a list. -/
private theorem getElem_eq_of_index_eq' {W : Type*} (L : List W) {i j : ℕ}
    (hij : i = j) (hi : i < L.length) (hj : j < L.length) :
    L[i]'hi = L[j]'hj := by
  subst j
  rfl

/-- Let `X ∪ Y` be anticonnected and `Y` nonempty. If `u` is outside `X ∪ Y`, complete to `Y` but
not to `X`, then there is an antipath from `u` to a vertex of `Y` whose interior lies in `X`. -/
theorem exists_antipath_to_Y_with_interior_in_X
    (G : SimpleGraph V) (X Y : Set V)
    (hXYa : AnticonnectedSet G (X ∪ Y)) (hYne : Y.Nonempty)
    (u : V) (huXY : u ∉ X ∪ Y)
    (huY : VertexComplete G u Y) (huX : ¬ VertexComplete G u X) :
    ∃ y ∈ Y, ∃ q : List V,
      IsAntipathFrom G q u y ∧ (∀ w ∈ interior q, w ∈ X) ∧
        interior q ≠ [] := by
  classical
  obtain ⟨x, hxX, hux⟩ : ∃ x ∈ X, ¬ G.Adj u x := by
    by_contra hnone
    push Not at hnone
    exact huX hnone
  let S : Set V := (X ∪ Y) ∪ {u}
  have hSanti : AnticonnectedSet G S := by
    dsimp [S]
    exact connectedSet_union_singleton (G := Gᶜ) hXYa
      ⟨x, Or.inl hxX, ⟨fun he => huXY (he ▸ Or.inl hxX), hux⟩⟩
  obtain ⟨y₀, hy₀Y⟩ := hYne
  have huS : u ∈ S := Or.inr rfl
  have hy₀S : y₀ ∈ S := Or.inl (Or.inr hy₀Y)
  obtain ⟨r, hr, hrS⟩ :=
    exists_isAntipathFrom_of_anticonnected hSanti huS hy₀S
  let HitsY : ℕ → Prop := fun i => ∃ hi : i < r.length, r[i]'hi ∈ Y
  have hHit : ∃ i, HitsY i := by
    have hy₀r : y₀ ∈ r := List.mem_of_mem_getLast? hr.2.2
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hy₀r
    exact ⟨i, hi, hieq ▸ hy₀Y⟩
  let k : ℕ := Nat.find hHit
  obtain ⟨hk, hky⟩ := Nat.find_spec hHit
  let y : V := r[k]'hk
  have hyY : y ∈ Y := hky
  have hposr : 0 < r.length := path_length_pos hr.1
  have hr0 : r[0]'hposr = u := getElem_zero_of_head? hr.2.1 hposr
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    have hyval : y = r[0]'hposr := by
      dsimp [y]
      exact getElem_eq_of_index_eq' r hk0 hk hposr
    have hy0 : r[0]'hposr ∈ Y := hyval ▸ hyY
    apply huXY
    apply Or.inr
    simpa [hr0] using hy0
  let q : List V := r.take (k + 1)
  have hq0 := isPathFrom_slice hr.1 hkpos hk
  have hq : IsAntipathFrom G q u y := by
    simpa [q, y, hr0, IsAntipathFrom] using hq0
  have hqint : ∀ w ∈ interior q, w ∈ X := by
    intro w hw
    obtain ⟨i, hi, hi0, hik, hiw⟩ :=
      (mem_interior_slice_iff _ (le_of_lt hkpos) hk).mp (by simpa [q] using hw)
    have hnotY : r[i]'hi ∉ Y := by
      intro hiY
      exact (Nat.find_min hHit hik) ⟨hi, hiY⟩
    have hiS : r[i]'hi ∈ S := hrS _ (List.getElem_mem hi)
    rcases hiS with hiXY | hiu
    · rcases hiXY with hiX | hiY
      · simpa [hiw] using hiX
      · exact False.elim (hnotY hiY)
    · rw [Set.mem_singleton_iff] at hiu
      have hieq0 : i = 0 := by
        have heq : r[i]'hi = r[0]'hposr := hiu.trans hr0.symm
        exact (hr.1.nodup).getElem_inj_iff.mp heq
      omega
  have hqintne : interior q ≠ [] := by
    intro he
    have hqlen : q.length = 2 := by
      have hqpos : 0 < q.length := path_length_pos hq.1
      have hintlen : (interior q).length = q.length - 2 := length_interior q
      rw [he] at hintlen
      simp only [List.length_nil] at hintlen
      have hendsne : u ≠ y := by
        intro heq
        apply huXY
        exact Or.inr (by simpa [heq] using hyY)
      have hnotone : q.length ≠ 1 := by
        intro hqone
        obtain ⟨a, hqa⟩ := List.length_eq_one_iff.mp hqone
        have hau : a = u := by simpa [hqa] using hq.2.1
        have hay : a = y := by simpa [hqa] using hq.2.2
        exact hendsne (hau.symm.trans hay)
      omega
    have hqLenOne : pathLength q = 1 := by
      rw [pathLength.eq_1, hqlen]
    have hadjCompl := isPathFrom_ends_adj_of_length_one hq hqLenOne
    rw [SimpleGraph.compl_adj] at hadjCompl
    exact hadjCompl.2 (huY y hyY)
  exact ⟨y, hyY, q, hq, hqint, hqintne⟩

/-- A path with distinct endpoints has positive length. -/
private theorem positive_pathLength_of_distinct_ends {G : SimpleGraph V}
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (hab : a ≠ b) :
    0 < pathLength p := by
  rw [pathLength.eq_1]
  have hpos : 0 < p.length := path_length_pos hp.1
  by_contra h
  have hlen : p.length = 1 := by omega
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have ha : x = a := by simpa using Option.some_injective _ hp.2.1
  have hb : x = b := by simpa using Option.some_injective _ hp.2.2
  exact hab (ha.symm.trans hb)

/-- Let `G` be in `F₇` and let `p` be a path of length more than one from `p₁` to `pₙ`, with `pₙ₋₁`
the vertex before `pₙ`. Let `X` and `Y` be anticonnected, `p₁` `X`-complete, `pₙ` the only
`Y`-complete vertex, and `z` complete to `X ∪ Y` with no neighbour on `p`. If `pₙ` is adjacent to
some `y ∈ Y \ X` that also misses a vertex of `X`, then `pₙ₋₁` is not `X`-complete. -/
theorem penultimate_not_complete [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (p : List V) (p₁ pn1 pₙ : V) (hp : IsPathList G p)
    (hlen : 1 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hlast1 : p.dropLast.getLast? = some pn1)
    (X Y : Set V) (hXP : ∀ w ∈ p, w ∉ X) (hYP : ∀ w ∈ p, w ∉ Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hp₁X : VertexComplete G p₁ X)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (z : V) (hz : z ∉ X ∪ Y) (hzP : z ∉ p)
    (hzXY : VertexComplete G z (X ∪ Y))
    (hznb : VertexAnticomplete G z {w : V | w ∈ p})
    (y : V) (hy : y ∈ Y) (hyX : y ∉ X)
    (hpₙmiss : ∃ x ∈ X, ¬ G.Adj pₙ x)
    (hymiss : ∃ x ∈ X, ¬ G.Adj y x)
    (hpₙy : G.Adj pₙ y) :
    ¬ VertexComplete G pn1 X := by
  obtain ⟨q, hq, hqint⟩ :=
    exists_antipath_interior_in hXa (hXP pₙ
      (List.mem_of_mem_getLast? hlast)) hyX hpₙmiss hymiss
  have hends : pₙ ≠ y := hpₙy.ne
  have hqpos : 0 < pathLength q :=
    positive_pathLength_of_distinct_ends hq hends
  have hqne1 : pathLength q ≠ 1 := by
    intro hq1
    have hadj := isPathFrom_ends_adj_of_length_one hq hq1
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 hpₙy
  have hq3 : 3 ≤ q.length := by
    rw [pathLength.eq_1] at hqpos hqne1
    omega
  have hintne : interior q ≠ [] := interior_ne_nil hq.1 hq3
  let x₁ : V := (interior q).head hintne
  have hx₁ : (interior q).head? = some x₁ :=
    List.head?_eq_some_head hintne
  have hx₁int : x₁ ∈ interior q := List.head_mem hintne
  have hnotadj := not_adj_penultimate_first_interior G hG p p₁ pn1 pₙ hp
    hlen hhead hlast hlast1 X Y hXP hYP hYa hp₁X hYuniq
    z hz hzP hzXY hznb y x₁ hy q hq hqint hx₁
  intro hpn1X
  exact hnotadj (hpn1X x₁ (hqint x₁ hx₁int))

/-- In the same setting, where now only `Y` needs to be anticonnected, let `y ∈ Y` and `v ∈ X`
with `pₙ` adjacent to `y`, and `v` adjacent to neither `pₙ` nor `y`. Then `pₙ₋₁` is not adjacent
to `v`, because `pₙ-v-y` is an antipath. -/
theorem penultimate_not_adj_of_two_edge_antipath [Finite V]
    (G : SimpleGraph V) (hG : InF7 G)
    (p : List V) (p₁ pn1 pₙ : V) (hp : IsPathList G p)
    (hlen : 1 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hlast1 : p.dropLast.getLast? = some pn1)
    (X Y : Set V) (hXP : ∀ w ∈ p, w ∉ X) (hYP : ∀ w ∈ p, w ∉ Y)
    (hYa : AnticonnectedSet G Y)
    (hp₁X : VertexComplete G p₁ X)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (z : V) (hz : z ∉ X ∪ Y) (hzP : z ∉ p)
    (hzXY : VertexComplete G z (X ∪ Y))
    (hznb : VertexAnticomplete G z {w : V | w ∈ p})
    (hpₙX : ¬ VertexComplete G pₙ X)
    (y v : V) (hy : y ∈ Y) (hvX : v ∈ X)
    (hpₙv : ¬ G.Adj pₙ v) (hvy : ¬ G.Adj v y)
    (hpₙy : G.Adj pₙ y) :
    ¬ G.Adj pn1 v := by
  have hpₙneV : pₙ ≠ v := by
    intro h
    subst pₙ
    exact hvy hpₙy
  have hvneY : v ≠ y := by
    intro h
    subst y
    exact hpₙv hpₙy
  have hpₙneY : pₙ ≠ y := hpₙy.ne
  have h₁ : Gᶜ.Adj pₙ v := (SimpleGraph.compl_adj _ _ _).mpr ⟨hpₙneV, hpₙv⟩
  have h₂ : Gᶜ.Adj v y := (SimpleGraph.compl_adj _ _ _).mpr ⟨hvneY, hvy⟩
  have h₃ : ¬ Gᶜ.Adj pₙ y := fun h => ((SimpleGraph.compl_adj _ _ _).mp h).2 hpₙy
  have hqList : IsPathList Gᶜ [pₙ, v, y] := isPathList_three h₁ h₂ h₃ hpₙneY
  have hq : IsAntipathFrom G [pₙ, v, y] pₙ y := ⟨hqList, rfl, by simp⟩
  have hqint : ∀ w ∈ interior [pₙ, v, y], w ∈ X := fun w hw => by
    have hwv : w = v := by simpa [interior] using hw
    exact hwv ▸ hvX
  exact not_adj_penultimate_first_interior G hG p p₁ pn1 pₙ hp
    hlen hhead hlast hlast1 X Y hXP hYP hYa hp₁X hYuniq
    z hz hzP hzXY hznb y v hy [pₙ, v, y] hq hqint rfl

end PaperLib.PerfectGraph
