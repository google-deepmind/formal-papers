/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.NonCutVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import Mathlib.Tactic.TypeStar

/-!
# Building the antipath from its two parts

Work in the complement. An anticonnected set with at least two vertices has at least two vertices
whose removal keeps it anticonnected. Together with the result on two deletable vertices, this gives
an antipath through `X` ending at the only vertex of `X` with a nonneighbour in `Y`. Two such
antipaths join into one.

## Main results

* `exists_block_antipath`: the antipath through one set
* `isAntipathFrom_append_reverse_blocks`: joining the two antipaths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- If a connected set `S` has only `a` and `b` as non-cut vertices, then an induced path from `a`
to `b` covers all of `S`. -/
private theorem path_of_two_noncut [Finite V] (H : SimpleGraph V) (S : Set V)
    (hS : ConnectedSet H S) (a b : V) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b)
    (honly : ∀ v ∈ S, ConnectedSet H (S \ {v}) → v = a ∨ v = b) :
    ∃ p : List V, IsPathFrom H p a b ∧ 1 < p.length ∧
      ∀ v, v ∈ p ↔ v ∈ S := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨p, hp, hsub⟩ :=
    exists_isPathFrom_of_connected hS ha hb
  have haP : a ∈ p := mem_of_head?_eq_some hp.head?_eq
  have hbP : b ∈ p := mem_of_getLast?_eq_some hp.getLast?_eq
  have hcover : {v | v ∈ p} = S := by
    by_contra hne
    obtain ⟨v, hv, hdel⟩ := exists_noncut_outside hS
      (connectedSet_setOf_mem_of_isPathList hp.isPathList)
      hsub hne ⟨a, haP⟩
    rcases honly v hv.1 hdel with rfl | rfl
    · exact hv.2 haP
    · exact hv.2 hbP
  have hlong : 1 < p.length := by
    have hpos := path_length_pos hp.isPathList
    by_contra hn
    have hlen : p.length = 1 := by omega
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen
    simp only [List.mem_singleton] at haP hbP
    exact hab (haP.trans hbP.symm)
  exact ⟨p, hp, hlong, fun v => Set.ext_iff.mp hcover v⟩

/-- Let `X` be anticonnected with at least two vertices. Suppose that for any two distinct `a, b ∈
X` with `X \ {a}` and `X \ {b}` anticonnected, `X` and `Y` are disjoint and one of `a, b` is the
only vertex of `X` with a nonneighbour in `Y`. Then there is an antipath with more than one vertex
whose vertices are exactly `X`, ending at the only vertex of `X` with a nonneighbour in `Y`, and `X`
and `Y` are disjoint. -/
theorem exists_block_antipath [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (hX : AnticonnectedSet G X) (hsize : ¬ X.Subsingleton)
    (hc : ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      AnticonnectedSet G (X \ {a}) → AnticonnectedSet G (X \ {b}) →
      Disjoint X Y ∧
        ((∀ v ∈ X, ((∃ y ∈ Y, ¬ G.Adj v y) ↔ v = a)) ∨
         (∀ v ∈ X, ((∃ y ∈ Y, ¬ G.Adj v y) ↔ v = b)))) :
    ∃ p : List V, ∃ a b : V, IsAntipathFrom G p a b ∧ 1 < p.length ∧
      (∀ v, v ∈ p ↔ v ∈ X) ∧ Disjoint X Y ∧
      (∀ v ∈ X, ((∃ y ∈ Y, ¬ G.Adj v y) ↔ v = b)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, ha, b, hb, hab, hda, hdb⟩ :=
    exists_two_nonanticut hX hsize
  obtain ⟨hd, hu⟩ := hc a ha b hb hab hda hdb
  have finish (a b : V) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
      (hda : AnticonnectedSet G (X \ {a}))
      (huniq : ∀ v ∈ X, ((∃ y ∈ Y, ¬ G.Adj v y) ↔ v = b)) :
      ∃ p : List V, ∃ a b : V, IsAntipathFrom G p a b ∧ 1 < p.length ∧
        (∀ v, v ∈ p ↔ v ∈ X) ∧ Disjoint X Y ∧
        (∀ v ∈ X, ((∃ y ∈ Y, ¬ G.Adj v y) ↔ v = b)) := by
    have honly : ∀ v ∈ X, AnticonnectedSet G (X \ {v}) → v = a ∨ v = b := by
      intro v hv hdv
      by_cases hva : v = a
      · exact Or.inl hva
      obtain ⟨_, hu'⟩ := hc v hv a ha hva hdv hda
      have hbmiss := (huniq b hb).mpr rfl
      rcases hu' with h | h
      · exact Or.inr ((h b hb).mp hbmiss).symm
      · exact (hab ((h b hb).mp hbmiss).symm).elim
    obtain ⟨p, hp, hl, hverts⟩ := path_of_two_noncut Gᶜ X hX a b ha hb hab honly
    exact ⟨p, a, b, hp, hl, hverts, hd, huniq⟩
  rcases hu with hu | hu
  · exact finish b a hb ha hab.symm hdb hu
  · exact finish a b ha hb hab hda hu

/-- Let `p` be an antipath from `a` to `x` with vertex set `X`, and `q` an antipath from `b` to `y`
with vertex set `Y`, with `X` and `Y` disjoint. If `x` is the only vertex of `X` with a nonneighbour
in `Y`, and `y` is the only vertex of `Y` with a nonneighbour in `X`, then `p ++ q.reverse` is an
antipath from `a` to `b`. -/
theorem isAntipathFrom_append_reverse_blocks (G : SimpleGraph V) (X Y : Set V)
    (p q : List V) (a x b y : V)
    (hp : IsAntipathFrom G p a x) (hq : IsAntipathFrom G q b y)
    (hpX : ∀ v, v ∈ p ↔ v ∈ X) (hqY : ∀ v, v ∈ q ↔ v ∈ Y)
    (hd : Disjoint X Y)
    (hx : ∀ v ∈ X, ((∃ w ∈ Y, ¬ G.Adj v w) ↔ v = x))
    (hy : ∀ v ∈ Y, ((∃ w ∈ X, ¬ G.Adj v w) ↔ v = y)) :
    IsAntipathFrom G (p ++ q.reverse) a b := by
  have hxX : x ∈ X := (hpX x).mp (mem_of_getLast?_eq_some hp.getLast?_eq)
  obtain ⟨w, hwY, hxw⟩ := (hx x hxX).mpr rfl
  have hwy : w = y := (hy w hwY).mp ⟨x, hxX, fun h => hxw h.symm⟩
  have hxy : ¬ G.Adj x y := hwy ▸ hxw
  apply glue_path hp (isPathFrom_reverse hq)
  · intro v hv hvq
    exact Set.disjoint_left.mp hd ((hpX v).mp hv)
      ((hqY v).mp (List.mem_reverse.mp hvq))
  · intro v hv w hw
    have hvX := (hpX v).mp hv
    have hwY := (hqY w).mp (List.mem_reverse.mp hw)
    rw [SimpleGraph.compl_adj]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨(hx v hvX).mp ⟨w, hwY, h⟩,
        (hy w hwY).mp ⟨v, hvX, fun h' => h h'.symm⟩⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun he => Set.disjoint_left.mp hd hvX (he ▸ hwY), hxy⟩

end PaperLib.PerfectGraph
