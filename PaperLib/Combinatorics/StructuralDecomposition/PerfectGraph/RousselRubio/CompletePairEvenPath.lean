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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AdjoinVertexAnticonnected
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An even path seen twice by one set

Let `X` and `Y` be disjoint nonempty anticonnected sets complete to each other, and let `P` be an
even path of length at least four. Suppose `p₁` is the only `X`-complete vertex of `P`, and `p₁` and
`pₙ` are the only `Y`-complete vertices. Then some vertex of `X` misses `p₂, …, pₙ`, or two
nonadjacent vertices of `X` extend `p₂-⋯-pₙ` to a path.

## Main results

* `anticomplete_or_path_of_complete_pair`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.11)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

section Aux

variable {V : Type*}

private def auxW (p : List V) (X : Set V) : Set V := {w | w ∈ p} ∪ X

/-- The neighbour set of the new vertex `y`: `X ∪ {p₁, pₙ}`. -/
private def auxS (X : Set V) (p₁ pn : V) : Set V := X ∪ {p₁, pn}

/-- `G \ Y`, realised by isolating rather than deleting. -/
private def auxG (G : SimpleGraph V) (p : List V) (X : Set V) : SimpleGraph V :=
  restrictTo G (auxW p X)

/-- `G₀`: `G \ Y` with the new vertex `y` attached to `X ∪ {p₁, pₙ}`. -/
private def auxG0 (G : SimpleGraph V) (p : List V) (X : Set V)
    (p₁ pn : V) : SimpleGraph (V ⊕ Unit) :=
  adjoinVertex (auxG G p X) (auxS X p₁ pn)

private theorem mem_auxW {p : List V} {X : Set V} {a : V} : a ∈ auxW p X ↔ (a ∈ p ∨ a ∈ X) :=
    Iff.rfl

private theorem mem_auxS {X : Set V} {p₁ pn a : V} : a ∈ auxS X p₁ pn ↔ (a ∈ X ∨ a = p₁ ∨ a = pn) :=
    by
  simp only [auxS, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem auxG0_adj_inl {G : SimpleGraph V} {p : List V} {X : Set V} {p₁ pn : V} (a b : V) :
    (auxG0 G p X p₁ pn).Adj (Sum.inl a) (Sum.inl b) ↔
      (G.Adj a b ∧ (a ∈ p ∨ a ∈ X) ∧ (b ∈ p ∨ b ∈ X)) := by
  rw [auxG0, adjoinVertex_adj_inl_inl]
  exact Iff.rfl

private theorem auxG0_adj_inr {G : SimpleGraph V} {p : List V} {X : Set V} {p₁ pn : V} (a : V)
    (t : Unit) :
    (auxG0 G p X p₁ pn).Adj (Sum.inl a) (Sum.inr t) ↔ (a ∈ X ∨ a = p₁ ∨ a = pn) := by
  rw [auxG0, adjoinVertex_adj_inl_inr]
  exact mem_auxS

private theorem auxG0_adj_inr' {G : SimpleGraph V} {p : List V} {X : Set V} {p₁ pn : V} (a : V)
    (t : Unit) :
    (auxG0 G p X p₁ pn).Adj (Sum.inr t) (Sum.inl a) ↔ (a ∈ X ∨ a = p₁ ∨ a = pn) := by
  rw [auxG0, adjoinVertex_adj_inr_inl]
  exact mem_auxS

end Aux

section Branch1

variable {V : Type*}

/-- If rotating a nodup list puts `l[k]` at the head, then the rotation equals `l.rotate k`. -/
private theorem rotate_head_eq {α : Type*} {l : List α} (hnd : l.Nodup) {i k : ℕ}
    (hk : k < l.length) (h : (l.rotate i).head? = some (l[k]'hk)) :
    l.rotate i = l.rotate k := by
  have hpos : 0 < l.length := by omega
  have hposr : 0 < (l.rotate i).length := by rw [List.length_rotate]; omega
  have h0 : ((l.rotate i)[0]'hposr) = (l[k]'hk) := getElem_zero_of_head? h hposr
  have hmodlt : i % l.length < l.length := Nat.mod_lt _ hpos
  have hget : ((l.rotate i)[0]'hposr) = (l[i % l.length]'hmodlt) := by
    simp only [List.getElem_rotate, Nat.zero_add]
  rw [hget] at h0
  have hik : i % l.length = k := hnd.getElem_inj_iff.mp h0
  rw [← List.rotate_mod l i, hik]

/-- A list whose `head?` is `some a` equals `a :: l.tail`. -/
private theorem eq_cons_tail_of_head? {α : Type*} {l : List α} {a : α} (h : l.head? = some a) :
    l = a :: l.tail := by
  cases l with
  | nil => simp at h
  | cons z t => simp only [List.head?_cons, Option.some.injEq] at h; simp [h]

/-- Constructs the hole `Sum.inr () :: p.map Sum.inl` in `auxG0` and applies the hat-or-leap
lemma to its `Sum.inl '' X`-complete edge `(Sum.inr (), Sum.inl p₁)`. -/
private theorem auxG0_hole_hat_or_leap [Finite V] {G : SimpleGraph V} {X : Set V}
    (hXa : AnticonnectedSet G X) {p : List V} {p₁ pn : V}
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X) (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ w ∈ p, VertexComplete G w X ↔ w = p₁)
    (hBerge : IsBerge (auxG0 G p X p₁ pn)) :
    IsHoleList (auxG0 G p X p₁ pn) (Sum.inr () :: p.map Sum.inl) ∧
    ((∃ v ∈ Sum.inl '' X,
        IsHatForHole (auxG0 G p X p₁ pn) (Sum.inr () :: p.map Sum.inl)
          (Sum.inr ()) (Sum.inl p₁) v) ∨
      (∃ a ∈ Sum.inl '' X, ∃ b ∈ Sum.inl '' X,
        IsLeapForHole (auxG0 G p X p₁ pn) (Sum.inr () :: p.map Sum.inl)
          (Sum.inr ()) (Sum.inl p₁) a b ∨
        IsLeapForHole (auxG0 G p X p₁ pn) (Sum.inr () :: p.map Sum.inl)
          (Sum.inl p₁) (Sum.inr ()) a b)) := by
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hPF : IsPathFrom G p p₁ pn := ⟨hp, hhead, hlast⟩
  have hpmap : IsPathFrom (auxG0 G p X p₁ pn) (p.map Sum.inl) (Sum.inl p₁) (Sum.inl pn) :=
    (isPathFrom_map_inl (auxG G p X) (auxS X p₁ pn) p p₁ pn).mp
      ((isPathFrom_iff_of_subset (fun z hz => Or.inl hz)).mpr hPF)
  have hylen : (p.map (Sum.inl : V → V ⊕ Unit)).length = p.length := List.length_map ..
  have hyp1 : (auxG0 G p X p₁ pn).Adj (Sum.inr ()) (Sum.inl p₁) :=
    (auxG0_adj_inr' p₁ ()).mpr (Or.inr (Or.inl rfl))
  have hypn : (auxG0 G p X p₁ pn).Adj (Sum.inr ()) (Sum.inl pn) :=
    (auxG0_adj_inr' pn ()).mpr (Or.inr (Or.inr rfl))
  have hyint : ∀ z ∈ interior (p.map (Sum.inl : V → V ⊕ Unit)),
      ¬ (auxG0 G p X p₁ pn).Adj (Sum.inr ()) z := by
    intro z hz; rw [interior_map] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    have hw' := (mem_interior_iff_of_pathFrom hPF).mp hw
    rw [auxG0_adj_inr']
    rintro (hc | hc | hc)
    · exact hpX w hw'.1 hc
    · exact hw'.2.1 hc
    · exact hw'.2.2 hc
  have hhole : IsHoleList (auxG0 G p X p₁ pn) (Sum.inr () :: p.map Sum.inl) :=
    isHoleList_of_path_add_vertex hpmap (by simp only [pathLength, hylen]; omega) hyp1 hypn
      (fun h => by obtain ⟨_, -, hz⟩ := List.mem_map.mp h; exact absurd hz (by simp)) hyint
  have hmemC : ∀ z : V ⊕ Unit, z ∈ Sum.inr () :: p.map Sum.inl ↔
      z = Sum.inr () ∨ ∃ w ∈ p, z = Sum.inl w := fun z => by
    rw [List.mem_cons, List.mem_map]
    exact ⟨fun h => h.imp id (fun ⟨w, hw, he⟩ => ⟨w, hw, he.symm⟩),
      fun h => h.imp id (fun ⟨w, hw, he⟩ => ⟨w, hw, he.symm⟩)⟩
  have hcX : ∀ z ∈ Sum.inr () :: p.map Sum.inl, z ∉ Sum.inl '' X := fun z hz => by
    rcases (hmemC z).mp hz with rfl | ⟨w, hw, rfl⟩
    · exact inr_notMem_image_inl
    · rintro ⟨x, hx, hxe⟩; exact hpX w hw (Sum.inl_injective hxe ▸ hx)
  have honly : ∀ z ∈ Sum.inr () :: p.map Sum.inl,
      VertexComplete (auxG0 G p X p₁ pn) z (Sum.inl '' X) → z = Sum.inr () ∨ z = Sum.inl p₁ := by
    intro z hz hzc
    rcases (hmemC z).mp hz with rfl | ⟨w, hw, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [(hXuniq w hw).mp fun x hx => ((auxG0_adj_inl w x).mp (hzc (Sum.inl x) ⟨x, hx, rfl⟩)).1]
  refine ⟨hhole, hat_or_leap_of_complete_edge (auxG0 G p X p₁ pn) hBerge (Sum.inl '' X)
    (anticonnectedSet_adjoinVertex_restrictTo (fun _ hz => Or.inr hz) hXa)
    (Sum.inr () :: p.map Sum.inl) hhole hcX
    (by simp only [holeLength, List.length_cons, hylen]; omega)
    (Sum.inr ()) (Sum.inl p₁) (by simp) ((hmemC _).mpr (Or.inr ⟨p₁, hp₁mem, rfl⟩)) hyp1
    (by rintro z ⟨x, hx, rfl⟩; exact (auxG0_adj_inr' x ()).mpr (Or.inl hx))
    (by
      rintro z ⟨x, hx, rfl⟩
      exact (auxG0_adj_inl p₁ x).mpr ⟨(hXuniq p₁ hp₁mem).mpr rfl x hx, Or.inl hp₁mem, Or.inr hx⟩)
    honly⟩

/-- Converts a leap in `Sum.inl '' X` for `Sum.inr () :: p.map Sum.inl` in `auxG0` into
nonadjacent `x₁, x₂ ∈ X` extending `p.tail` to an induced path `x₁ :: (p.tail ++ [x₂])`. -/
private theorem pathList_of_auxG0_leap {G : SimpleGraph V} {X : Set V}
    {p : List V} {p₁ pn a₀ b₀ : V}
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X) (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hhole : IsHoleList (auxG0 G p X p₁ pn) (Sum.inr () :: p.map Sum.inl))
    (ha₀X : a₀ ∈ X) (hb₀X : b₀ ∈ X)
    (hleap : IsLeapForHole (auxG0 G p X p₁ pn) (Sum.inr () :: p.map Sum.inl)
        (Sum.inr ()) (Sum.inl p₁) (Sum.inl a₀) (Sum.inl b₀) ∨
      IsLeapForHole (auxG0 G p X p₁ pn) (Sum.inr () :: p.map Sum.inl)
        (Sum.inl p₁) (Sum.inr ()) (Sum.inl a₀) (Sum.inl b₀)) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧ IsPathList G (x₁ :: (p.tail ++ [x₂])) := by
  have hp0 : p[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
  have hplast : p[p.length - 1]'(by omega) = pn := getElem_last_of_getLast? hlast (by omega)
  have hne1n : p₁ ≠ pn :=
    isPathFrom_ends_ne ⟨hp, hhead, hlast⟩ (by simp only [pathLength]; omega)
  have hp₁notmem : p₁ ∉ p.tail := (List.nodup_cons.mp (eq_cons_tail_of_head? hhead ▸ hp.nodup)).1
  have htailidx : ∀ w ∈ p.tail, ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ p[k]'hk = w := by
    intro w hw
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (List.tail_subset p hw)
    refine ⟨k, hk, ?_, hkeq⟩
    by_contra hc
    have hk0 : k = 0 := by omega
    subst hk0
    rw [hp0] at hkeq; exact hp₁notmem (hkeq ▸ hw)
  have hCnd : (Sum.inr () :: p.map (Sum.inl : V → V ⊕ Unit)).Nodup := hhole.nodup
  have hC1 : (Sum.inr () :: p.map (Sum.inl : V → V ⊕ Unit))[1]'(by
      simp only [List.length_cons, List.length_map]; omega) = Sum.inl p₁ := by
    rw [List.getElem_cons_succ, List.getElem_map, hp0]
  have hClast : (Sum.inr () :: p.map (Sum.inl : V → V ⊕ Unit)).getLast? = some (Sum.inl pn) := by
    rw [List.getLast?_cons_of_ne_nil (by simpa using hp.ne_nil), List.getLast?_map, hlast]; rfl
  rcases hleap with ⟨-, i, hhd, hlst, hlp⟩ | ⟨-, i, hhd, hlst, hlp⟩
  · have hreq : (Sum.inr () :: p.map (Sum.inl : V → V ⊕ Unit)).rotate i =
        p.map Sum.inl ++ [Sum.inr ()] := by
      rw [rotate_head_eq hCnd (k := 1) (by simp only [List.length_cons, List.length_map]; omega)
        (by rw [hC1]; exact hhd)]
      simp only [List.rotate_cons_succ, List.rotate_zero]
    rw [hreq] at hlp
    obtain ⟨-, -, hab, hnab, hlpa, hlpb⟩ := hlp
    have hHinl : ∀ x y : V,
        ((auxG0 G p X p₁ pn).deleteEdges {s(Sum.inr (), Sum.inl p₁)}).Adj (Sum.inl x) (Sum.inl y) ↔
          G.Adj x y ∧ (x ∈ p ∨ x ∈ X) ∧ (y ∈ p ∨ y ∈ X) := fun x y => by
      rw [SimpleGraph.deleteEdges_adj, auxG0_adj_inl]
      exact ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
    have hRlen : (p.map (Sum.inl : V → V ⊕ Unit) ++ [Sum.inr ()]).length = p.length + 1 := by simp
    have hAdj : ∀ x ∈ X, ∀ (k : ℕ) (hk : k < p.length),
        ((auxG0 G p X p₁ pn).deleteEdges {s(Sum.inr (), Sum.inl p₁)}).Adj (Sum.inl x)
          ((p.map Sum.inl ++ [Sum.inr ()])[k]'(by omega)) ↔ G.Adj x (p[k]'hk) := by
      intro x hx k hk
      have hklt : k < (p.map (Sum.inl : V → V ⊕ Unit)).length := by simpa using hk
      rw [List.getElem_append_left hklt, List.getElem_map, hHinl]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inr hx, Or.inl (List.getElem_mem hk)⟩⟩
    have hA : ∀ w ∈ p.tail, G.Adj a₀ w ↔ w = p[1]'(by omega) := by
      intro w hw; obtain ⟨k, hk, hk1, rfl⟩ := htailidx w hw
      rw [← hAdj a₀ ha₀X k hk, hlpa k (by omega)]
      exact ⟨fun h => hp.nodup.getElem_inj_iff.mpr (by omega),
        fun h => by have := hp.nodup.getElem_inj_iff.mp h; omega⟩
    have hB : ∀ w ∈ p.tail, G.Adj b₀ w ↔ w = pn := by
      intro w hw; obtain ⟨k, hk, hk1, rfl⟩ := htailidx w hw
      rw [← hAdj b₀ hb₀X k hk, hlpb k (by omega)]
      exact ⟨fun h => by rw [← hplast]; exact hp.nodup.getElem_inj_iff.mpr (by omega),
        fun h => by rw [← hplast] at h; have := hp.nodup.getElem_inj_iff.mp h; omega⟩
    have hnadj : ¬ G.Adj a₀ b₀ := fun hadj =>
      hnab ((hHinl a₀ b₀).mpr ⟨hadj, Or.inr ha₀X, Or.inr hb₀X⟩)
    have htailpath : IsPathFrom G p.tail (p[1]'(by omega)) pn :=
      ⟨by rw [← List.drop_one]; exact isPathList_drop hp (by omega),
        by rw [← List.drop_one, List.head?_drop, List.getElem?_eq_getElem (by omega)],
        by rw [← List.drop_one, List.getLast?_drop, ite_eq_right (by omega)]; exact hlast⟩
    have hmemtail : ∀ (k : ℕ) (hk : k < p.length), 1 ≤ k → p[k]'hk ∈ p.tail := by
      intro k hk hk1; rw [← List.drop_one]
      have hlt : k - 1 < (p.drop 1).length := by simp only [List.length_drop]; omega
      have heq : (p.drop 1)[k - 1]'hlt = p[k]'hk := by
        rw [List.getElem_drop]; exact hp.nodup.getElem_inj_iff.mpr (by omega)
      rw [← heq]; exact List.getElem_mem hlt
    refine ⟨a₀, ha₀X, b₀, hb₀X, hnadj, (isPathFrom_cons_concat htailpath
      ((hA _ (hmemtail 1 (by omega) (by omega))).mpr rfl)
      ((hB pn (by rw [← hplast]; exact hmemtail (p.length - 1) (by omega) (by omega))).mpr rfl)
      hnadj (fun hc => hab (by rw [hc]))
      (fun h => hpX a₀ (List.tail_subset p h) ha₀X)
      (fun h => hpX b₀ (List.tail_subset p h) hb₀X)
      (fun z hz hzne hadj => hzne ((hA z hz).mp hadj))
      (fun z hz hzne hadj => hzne ((hB z hz).mp hadj))).isPathList⟩
  · exfalso
    rw [rotate_head_eq hCnd (k := 0) (by simp) hhd, List.rotate_zero, hClast] at hlst
    exact hne1n (Sum.inl_injective (Option.some_injective _ hlst)).symm

/-- If the auxiliary graph `auxG0` is Berge, then either some vertex of `X` is anticomplete to
`p.tail`, or two nonadjacent vertices of `X` extend `p.tail` to a path. -/
private theorem branch_berge [Finite V] {G : SimpleGraph V} {X : Set V}
    (hXa : AnticonnectedSet G X) {p : List V} {p₁ pn : V}
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X)
    (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hBerge : IsBerge (auxG0 G p X p₁ pn)) :
    (∃ x ∈ X, ∀ w ∈ p.tail, ¬ G.Adj x w) ∨
    (∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧ IsPathList G (x₁ :: (p.tail ++ [x₂]))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hhole, h210⟩ := auxG0_hole_hat_or_leap hXa hp hpX hn5 hhead hlast hXuniq hBerge
  have hpcons : p = p₁ :: p.tail := by
    cases hpe : p with
    | nil => rw [hpe] at hhead; simp at hhead
    | cons z t =>
      rw [hpe] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; simp [hhead]
  have hp₁notmem : p₁ ∉ p.tail := (List.nodup_cons.mp (hpcons ▸ hp.nodup)).1
  rcases h210 with ⟨_, ⟨x₀, hx₀X, rfl⟩, hhat⟩ | ⟨_, ⟨a₀, ha₀X, rfl⟩, _, ⟨b₀, hb₀X, rfl⟩, hleap⟩
  · obtain ⟨_, _, _, _, _, _, hhat_none⟩ := hhat
    refine Or.inl ⟨x₀, hx₀X, fun w hw hadj => ?_⟩
    have hwp : w ∈ p := List.tail_subset p hw
    have hwne : w ≠ p₁ := fun h => hp₁notmem (h ▸ hw)
    exact hhat_none (Sum.inl w) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hwp, rfl⟩))
      (by simp) (by simp [hwne]) ((auxG0_adj_inl x₀ w).mpr ⟨hadj, Or.inr hx₀X, Or.inl hwp⟩)
  · exact Or.inr (pathList_of_auxG0_leap hp hpX hn5 hhead hlast hhole ha₀X hb₀X hleap)

end Branch1

section Branch3

variable {V : Type*}

/-- Equal list indices yield equal elements. -/
private theorem getElem_congr_idx {α : Type*} (l : List α) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : (l[a]'ha) = (l[b]'hb) := by subst h; rfl

/-- Rotates a hole `d` containing `Sum.inr ()` so that `Sum.inr ()` sits at index `0`. -/
private theorem rotate_hole_to_inr {H : SimpleGraph (V ⊕ Unit)} {d : List (V ⊕ Unit)}
    (hd : IsHoleList H d) (hy : (Sum.inr () : V ⊕ Unit) ∈ d) :
    ∃ e : List (V ⊕ Unit), IsHoleList H e ∧ e.length = d.length ∧
      (∀ h : 0 < e.length, e[0]'h = Sum.inr ()) ∧ (∀ z, z ∈ e ↔ z ∈ d) := by
  obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
  refine ⟨d.rotate j, isHoleList_rotate hd j, List.length_rotate .., fun h => ?_,
    fun _ => List.mem_rotate⟩
  have hjlt : (0 + j) % d.length < d.length := Nat.mod_lt _ (by omega)
  rw [List.getElem_rotate]
  exact (getElem_congr_idx d hjlt hj (by rw [Nat.zero_add, Nat.mod_eq_of_lt hj])).trans hjy

/-- Two antipaths `Q₀` and `R` between `u₀` and `v₀` with `G`-complete interiors glue to an
antihole, so when `Q₀` is odd, `R` is odd as well. -/
private theorem odd_antipath_of_glue_complete {G : SimpleGraph V} (hG : IsBerge G)
    {Y : Set V} {u₀ v₀ : V} {Q₀ R : List V}
    (hu₀nY : u₀ ∉ Y) (hv₀nY : v₀ ∉ Y) (huvne : u₀ ≠ v₀)
    (hQ₀ : IsPathFrom Gᶜ Q₀ u₀ v₀) (hQ₀len4 : 4 ≤ Q₀.length) (hQ₀odd : pathLength Q₀ % 2 = 1)
    (hR : IsAntipathFrom G R u₀ v₀) (hR3 : 3 ≤ R.length) (hRint : ∀ w ∈ interior R, w ∈ Y)
    (hintQY : ∀ x ∈ interior Q₀, ∀ z ∈ Y, G.Adj x z) :
    pathLength R % 2 = 1 := by
  have hRl := hR.isPathList
  have hRlen1 : R.length = pathLength R + 1 := length_eq_pathLength_add_one hRl
  have hR0 : R[0]'(by omega) = u₀ := getElem_zero_of_head? hR.head?_eq (by omega)
  have hRn : R[R.length - 1]'(by omega) = v₀ := getElem_last_of_getLast? hR.getLast?_eq (by omega)
  have hRrev : IsPathFrom Gᶜ (interior R).reverse (R[R.length - 2]'(by omega))
      (R[1]'(by omega)) := isPathFrom_reverse (isPathFrom_interior hRl hR3)
  have hQsplit : ∀ x ∈ Q₀, x = u₀ ∨ x = v₀ ∨ x ∈ interior Q₀ := fun x hx => by
    by_cases h1 : x = u₀
    · exact Or.inl h1
    by_cases h2 : x = v₀
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hQ₀).mpr ⟨hx, h1, h2⟩))
  have hdisj : ∀ x ∈ Q₀, x ∉ (interior R).reverse := fun x hx hxR => by
    have hxY : x ∈ Y := hRint x (List.mem_reverse.mp hxR)
    rcases hQsplit x hx with h | h | hxi
    · exact hu₀nY (h ▸ hxY)
    · exact hv₀nY (h ▸ hxY)
    · exact G.irrefl (hintQY x hxi x hxY)
  have hcross : ∀ x ∈ Q₀, ∀ z ∈ (interior R).reverse,
      Gᶜ.Adj x z ↔ (x = v₀ ∧ z = R[R.length - 2]'(by omega)) ∨ (x = u₀ ∧ z = R[1]'(by omega)) := by
    intro x hx z hz
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hRl (List.mem_reverse.mp hz)
    have hA_u : Gᶜ.Adj u₀ (R[k]'hk) ↔ k = 1 := by
      rw [← hR0, hR.adj_iff 0 k (by omega) hk]; omega
    have hA_v : Gᶜ.Adj v₀ (R[k]'hk) ↔ k = R.length - 2 := by
      rw [← hRn, hR.adj_iff (R.length - 1) k (by omega) hk]; omega
    have hE1 : R[k]'hk = R[1]'(by omega) ↔ k = 1 := hR.nodup.getElem_inj_iff
    have hE2 : R[k]'hk = R[R.length - 2]'(by omega) ↔ k = R.length - 2 := hR.nodup.getElem_inj_iff
    rcases hQsplit x hx with hxu | hxv | hxi
    · rw [hxu]
      exact ⟨fun h => Or.inr ⟨rfl, hE1.mpr (hA_u.mp h)⟩,
        fun h => h.elim (fun ⟨hc, _⟩ => absurd hc huvne) (fun ⟨_, hc⟩ => hA_u.mpr (hE1.mp hc))⟩
    · rw [hxv]
      exact ⟨fun h => Or.inl ⟨rfl, hE2.mpr (hA_v.mp h)⟩,
        fun h => h.elim (fun ⟨_, hc⟩ => hA_v.mpr (hE2.mp hc)) (fun ⟨hc, _⟩ => absurd hc.symm huvne)⟩
    · have hne := (mem_interior_iff_of_pathFrom hQ₀).mp hxi
      refine iff_of_false (fun hcc => hcc.2 (hintQY x hxi _ (hRint _ (List.mem_reverse.mp hz)))) ?_
      rintro (⟨hcc, -⟩ | ⟨hcc, -⟩)
      · exact hne.2.2 hcc
      · exact hne.2.1 hcc
  have heven2 := hG.even_of_isHoleList_compl (glue_hole hQ₀ hRrev hdisj hcross (by omega))
  have hlenhole : holeLength (Q₀ ++ (interior R).reverse) = Q₀.length + (R.length - 2) := by
    simp only [holeLength, List.length_append, List.length_reverse, length_interior]
  rw [hlenhole, Nat.even_iff] at heven2
  have := length_eq_pathLength_add_one hQ₀.isPathList
  omega

/-- Closing step of `branch_antihole`: extract an antipath in `Y` and close it via `p₁` or `pn`. -/
private theorem branch_antihole_finish [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X Y : Set V}
    (hYa : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pn : V}
    (hp : IsPathList G p) (hpY : ∀ w ∈ p, w ∉ Y)
    (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ (w = p₁ ∨ w = pn)))
    {u₀ v₀ : V} (hu₀p : u₀ ∈ p) (hu₀1 : u₀ ≠ p₁) (hu₀n : u₀ ≠ pn)
    (hv₀p : v₀ ∈ p) (hv₀1 : v₀ ≠ p₁) (hv₀n : v₀ ≠ pn)
    (huvne : u₀ ≠ v₀) (huvadj : G.Adj u₀ v₀)
    {Q₀ : List V} (hQ₀ : IsPathFrom Gᶜ Q₀ u₀ v₀)
    (hQ₀len4 : 4 ≤ Q₀.length) (hQ₀odd : pathLength Q₀ % 2 = 1)
    (hQ₀int : ∀ w ∈ interior Q₀, (w ∈ X ∨ w = p₁ ∨ w = pn)) :
    False := by
  have := Fintype.ofFinite V
  classical
  have hp0 : p[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
  have hplast : p[p.length - 1]'(by omega) = pn := getElem_last_of_getLast? hlast (by omega)
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpnmem : pn ∈ p := mem_of_getLast?_eq_some hlast
  have hncY : ∀ w ∈ p, w ≠ p₁ → w ≠ pn → ∃ z ∈ Y, ¬ G.Adj w z := fun w hw h1 hn => by
    by_contra hcon; push Not at hcon; exact ((hYuniq w hw).mp hcon).elim h1 hn
  obtain ⟨R, hR, hRint⟩ := exists_antipath_interior_in hYa
    (hpY u₀ hu₀p) (hpY v₀ hv₀p) (hncY u₀ hu₀p hu₀1 hu₀n) (hncY v₀ hv₀p hv₀1 hv₀n)
  have hRlen1 : R.length = pathLength R + 1 := length_eq_pathLength_add_one hR.isPathList
  have hR3 : 3 ≤ R.length := by
    have hRpos := path_length_pos hR.isPathList
    rcases (by omega : R.length = 1 ∨ R.length = 2 ∨ 3 ≤ R.length) with h1 | h2 | h3
    · exfalso; obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      exact huvne ((by simpa using hR.head?_eq : a = u₀).symm.trans (by simpa using hR.getLast?_eq))
    · exfalso; exact (isPathFrom_ends_adj_of_length_one hR (by omega)).2 huvadj
    · exact h3
  have hintQY : ∀ x ∈ interior Q₀, ∀ z ∈ Y, G.Adj x z := fun x hx z hz => by
    rcases hQ₀int x hx with h | h | h
    · exact hcompl h hz
    · rw [h]; exact ((hYuniq p₁ hp₁mem).mpr (Or.inl rfl)) z hz
    · rw [h]; exact ((hYuniq pn hpnmem).mpr (Or.inr rfl)) z hz
  have hRodd := odd_antipath_of_glue_complete hG (hpY u₀ hu₀p) (hpY v₀ hv₀p) huvne
    hQ₀ hQ₀len4 hQ₀odd hR hR3 hRint hintQY
  have hidx_int : ∀ w ∈ p, w ≠ p₁ → w ≠ pn →
      ∃ (i : ℕ) (hi : i < p.length), 1 ≤ i ∧ i + 2 ≤ p.length ∧ p[i]'hi = w := by
    intro w hw h1 hn; obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hw
    refine ⟨i, hi, ?_, ?_, hieq⟩
    · by_contra hc; exact h1 (by rw [← hieq, ← hp0]; exact hp.nodup.getElem_inj_iff.mpr (by omega))
    · by_contra hc
      exact hn (by rw [← hieq, ← hplast]; exact hp.nodup.getElem_inj_iff.mpr (by omega))
  obtain ⟨iu, hiu, hiu1, hiu2, hiueq⟩ := hidx_int u₀ hu₀p hu₀1 hu₀n
  obtain ⟨iv, hiv, hiv1, hiv2, hiveq⟩ := hidx_int v₀ hv₀p hv₀1 hv₀n
  have hadjidx : iu + 1 = iv ∨ iv + 1 = iu :=
    (hp.adj_iff iu iv hiu hiv).mp (by rw [hiueq, hiveq]; exact huvadj)
  have hp₁adj : ∀ (k : ℕ) (hk : k < p.length), G.Adj p₁ (p[k]'hk) ↔ k = 1 := fun k hk => by
    rw [← hp0, hp.adj_iff 0 k (by omega) hk]; omega
  have hpnadj : ∀ (k : ℕ) (hk : k < p.length), G.Adj pn (p[k]'hk) ↔ k = p.length - 2 :=
    fun k hk => by rw [← hplast, hp.adj_iff (p.length - 1) k (by omega) hk]; omega
  have hclose : ∀ x, x = p₁ ∨ x = pn → ¬ G.Adj x u₀ → ¬ G.Adj x v₀ → False := by
    intro x hxe hxu hxv
    have hxp : x ∈ p := hxe.elim (· ▸ hp₁mem) (· ▸ hpnmem)
    have hxu' : x ≠ u₀ := hxe.elim (· ▸ hu₀1.symm) (· ▸ hu₀n.symm)
    have hxv' : x ≠ v₀ := hxe.elim (· ▸ hv₀1.symm) (· ▸ hv₀n.symm)
    have hxR : x ∉ R := fun hmem =>
      hpY x hxp (hRint x ((mem_interior_iff_of_pathFrom hR).mpr ⟨hmem, hxu', hxv'⟩))
    have heven3 := even_length_of_antipath_closed_by_vertex hG hR (by omega) hxR hxu' hxv'
      hxu hxv (fun z hz => ((hYuniq x hxp).mpr hxe) z (hRint z hz))
    rw [Nat.even_iff] at heven3; omega
  rcases (by omega : ¬ (iu = 1 ∨ iv = 1) ∨ ¬ (iu = p.length - 2 ∨ iv = p.length - 2)) with
    hcase | hcase
  · exact hclose p₁ (Or.inl rfl)
      (by rw [← hiueq, hp₁adj iu hiu]; tauto) (by rw [← hiveq, hp₁adj iv hiv]; tauto)
  · exact hclose pn (Or.inr rfl)
      (by rw [← hiueq, hpnadj iu hiu]; tauto) (by rw [← hiveq, hpnadj iv hiv]; tauto)

/-- Every old vertex on a complement hole of `auxG0` lies in `V(P) ∪ X`. -/
private theorem mem_kept_of_compl_hole {G : SimpleGraph V} {X : Set V} {p : List V} {p₁ pn : V}
    (hp₁mem : p₁ ∈ p) (hpnmem : pn ∈ p)
    {c : List (V ⊕ Unit)} (hc : IsHoleList (auxG0 G p X p₁ pn)ᶜ c) :
    ∀ z ∈ c, z = Sum.inr () ∨ ∃ w : V, (w ∈ p ∨ w ∈ X) ∧ z = Sum.inl w := by
  intro z hz
  cases z with
  | inr t => cases t; exact Or.inl rfl
  | inl w =>
    refine Or.inr ⟨w, ?_, rfl⟩
    by_contra hw
    refine notMem_compl_hole_of_isolated hc (z := Sum.inl w) ?_ hz
    rintro (u' | t) hadj
    · exact hw ((auxG0_adj_inl w u').mp hadj).2.1
    · rcases (auxG0_adj_inr w t).mp hadj with h | rfl | rfl
      · exact hw (Or.inr h)
      · exact hw (Or.inl hp₁mem)
      · exact hw (Or.inl hpnmem)

/-- Every antihole of `auxG0` has even length. -/
private theorem branch_antihole [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X Y : Set V}
    (hYa : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pn : V}
    (hp : IsPathList G p) (hpY : ∀ w ∈ p, w ∉ Y)
    (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ (w = p₁ ∨ w = pn)))
    (d : List (V ⊕ Unit)) (hd : IsHoleList ((auxG0 G p X p₁ pn)ᶜ) d) :
    Even (holeLength d) := by
  have := Fintype.ofFinite V
  classical
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpnmem : pn ∈ p := mem_of_getLast?_eq_some hlast
  by_contra hnoteven
  rw [Nat.not_even_iff_odd, Nat.odd_iff] at hnoteven
  simp only [holeLength] at hnoteven
  have h4 : 4 ≤ d.length := hd.four_le_length
  by_cases hy : (Sum.inr () : V ⊕ Unit) ∈ d
  case neg =>
    obtain ⟨d₀, hd₀eq, hd₀len⟩ := exists_eq_map_inl (fun x hx heq => hy (heq ▸ hx))
    have h1 : IsHoleList (auxG G p X)ᶜ d₀ :=
      (isHoleList_compl_map_inl (auxG G p X) (auxS X p₁ pn) d₀).mpr (hd₀eq ▸ hd)
    have h3 := hG.even_of_isHoleList_compl (isHoleList_compl_of_restrict h1)
    rw [Nat.even_iff] at h3; simp only [holeLength] at h3; omega
  obtain ⟨e, hc, hclen, hc0, _⟩ := rotate_hole_to_inr hd hy
  have hc5 : 5 ≤ e.length := by omega
  have hcy : e[0]'(by omega) = Sum.inr () := hc0 (by omega)
  have hcvert := mem_kept_of_compl_hole hp₁mem hpnmem hc
  have hnbr : ∀ (i : ℕ) (hi : i < e.length), i = 1 ∨ i = e.length - 1 →
      ∃ w : V, w ∈ p ∧ w ≠ p₁ ∧ w ≠ pn ∧ e[i]'hi = Sum.inl w := by
    intro i hi hor
    have hadj := (hole_adj_head_iff hc hc5 hi).mpr hor
    have hne : e[i]'hi ≠ Sum.inr () := fun h => by
      have := hc.nodup.getElem_inj_iff.mp (h.trans hcy.symm); omega
    rcases hcvert _ (List.getElem_mem hi) with h | ⟨w, hw, hweq⟩
    · exact absurd h hne
    have hnadj : ¬ (auxG0 G p X p₁ pn).Adj (Sum.inr ()) (Sum.inl w) := by
      rw [← hcy, ← hweq]; exact hadj.2
    rw [auxG0_adj_inr'] at hnadj; push Not at hnadj
    exact ⟨w, hw.resolve_right hnadj.1, hnadj.2.1, hnadj.2.2, hweq⟩
  obtain ⟨u₀, hu₀p, hu₀1, hu₀n, hu₀eq⟩ := hnbr 1 (by omega) (Or.inl rfl)
  obtain ⟨v₀, hv₀p, hv₀1, hv₀n, hv₀eq⟩ := hnbr (e.length - 1) (by omega) (Or.inr rfl)
  have huvne : u₀ ≠ v₀ := fun h => hole_getElem_one_ne_last hc hc5 (by rw [hu₀eq, hv₀eq, h])
  have huvadj : G.Adj u₀ v₀ := by
    have h1 := hole_not_adj_getElem_one_last hc hc5; rw [hu₀eq, hv₀eq] at h1
    by_contra hcon
    exact h1 ⟨fun hq => huvne (Sum.inl_injective hq),
      fun hq => hcon ((auxG0_adj_inl u₀ v₀).mp hq).1⟩
  have hQ : IsPathFrom (auxG0 G p X p₁ pn)ᶜ e.tail (Sum.inl u₀) (Sum.inl v₀) := by
    have h := isPathFrom_tail_of_isHoleList hc hc5; rwa [hu₀eq, hv₀eq] at h
  obtain ⟨Q₀, hQ₀eq, hQ₀len⟩ := exists_eq_map_inl fun z hz => by
    rw [hole_mem_tail_iff hc hc5] at hz; rw [← hcy]; exact hz.2
  have hQ₀W : ∀ w ∈ Q₀, w ∈ auxW p X := fun w hw => by
    rcases hcvert _ (List.mem_of_mem_tail (hQ₀eq ▸ List.mem_map.mpr ⟨w, hw, rfl⟩)) with
      h | ⟨w', hw', hw'eq⟩
    · exact absurd h (by simp)
    · exact Sum.inl_injective hw'eq ▸ hw'
  have hQ₀ : IsPathFrom Gᶜ Q₀ u₀ v₀ :=
    (isAntipathFrom_iff_of_subset hQ₀W).mp
      ((isPathFrom_compl_map_inl (auxG G p X) (auxS X p₁ pn) Q₀ u₀ v₀).mpr (hQ₀eq ▸ hQ))
  have hQ₀int : ∀ w ∈ interior Q₀, w ∈ X ∨ w = p₁ ∨ w = pn := by
    intro w hw
    have hmi : (Sum.inl w : V ⊕ Unit) ∈ interior e.tail := by
      rw [hQ₀eq, interior_map]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨hmem, hn0, hn1, hnl⟩ := (hole_mem_interior_tail_iff hc hc5 _).mp hmi
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hmem
    have hi0 : i ≠ 0 := fun h => hn0 (h ▸ hieq.symm)
    have hi1 : i ≠ 1 := fun h => hn1 (h ▸ hieq.symm)
    have hil : i ≠ e.length - 1 := fun h => hnl (h ▸ hieq.symm)
    have hnotadj : ¬ (auxG0 G p X p₁ pn)ᶜ.Adj (Sum.inr ()) (Sum.inl w) := by
      rw [← hcy, ← hieq]; intro hadj; have := (hole_adj_head_iff hc hc5 hi).mp hadj; omega
    exact (auxG0_adj_inr' w ()).mp (by_contra fun hcon => hnotadj ⟨by simp, hcon⟩)
  have hQlen : e.tail.length = e.length - 1 := List.length_tail
  exact branch_antihole_finish hG hYa hcompl hp hpY hn5 hhead hlast hYuniq
    hu₀p hu₀1 hu₀n hv₀p hv₀1 hv₀n huvne huvadj hQ₀ (by omega)
    (by simp only [pathLength, hQ₀len, hQlen]; omega) hQ₀int

end Branch3

section Branch2

variable {V : Type*}

/-- Every old vertex on a hole of `auxG0` lies in `V(P) ∪ X`. -/
private theorem mem_kept_of_hole {G : SimpleGraph V} {X : Set V} {p : List V} {p₁ pn : V}
    (hp₁mem : p₁ ∈ p) (hpnmem : pn ∈ p)
    {e : List (V ⊕ Unit)} (hc : IsHoleList (auxG0 G p X p₁ pn) e) :
    ∀ z ∈ e, z = Sum.inr () ∨ ∃ w : V, (w ∈ p ∨ w ∈ X) ∧ z = Sum.inl w := by
  intro z hz
  cases z with
  | inr t => cases t; exact Or.inl rfl
  | inl w =>
    refine Or.inr ⟨w, ?_, rfl⟩
    by_contra hw
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hz
    have h4 := hc.four_le_length
    have hsucc : (i + 1) % e.length < e.length := Nat.mod_lt _ (by omega)
    have hadj := (hc.adj_iff i ((i + 1) % e.length) hi hsucc).mpr (Or.inl rfl)
    rw [hieq] at hadj
    cases hz2 : e[(i + 1) % e.length]'hsucc with
    | inl u' => rw [hz2] at hadj; exact hw ((auxG0_adj_inl w u').mp hadj).2.1
    | inr t =>
      rw [hz2] at hadj; cases t
      rcases (auxG0_adj_inr w ()).mp hadj with hcc | rfl | rfl
      · exact hw (Or.inr hcc)
      · exact hw (Or.inl hp₁mem)
      · exact hw (Or.inl hpnmem)

/-- From an odd hole `d` of length at least seven in `auxG0`, extracts an odd path `Q₀` of length
at least five in `G` with vertices in `V(P) ∪ X`, ends in `X ∪ {p₁, pₙ}`, and interior in `P*`. -/
private theorem odd_path_of_auxG0_hole {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    {p : List V} {p₁ pn : V} (hp₁mem : p₁ ∈ p) (hpnmem : pn ∈ p)
    {d : List (V ⊕ Unit)} (hd : IsHoleList (auxG0 G p X p₁ pn) d)
    (hdodd : d.length % 2 = 1) (hd7 : 7 ≤ d.length) :
    ∃ (Q₀ : List V) (qa qb : V),
      IsPathFrom G Q₀ qa qb ∧ pathLength Q₀ % 2 = 1 ∧ 5 ≤ pathLength Q₀ ∧
      (qa ∈ X ∨ qa = p₁ ∨ qa = pn) ∧ (qb ∈ X ∨ qb = p₁ ∨ qb = pn) ∧
      (∀ w ∈ Q₀, w ∈ auxW p X) ∧ (∀ w ∈ interior Q₀, w ∈ p ∧ w ≠ p₁ ∧ w ≠ pn) := by
  have hy : (Sum.inr () : V ⊕ Unit) ∈ d := by
    by_contra hy
    obtain ⟨d₀, hd₀eq, hd₀len⟩ := exists_eq_map_inl fun x hx heq => hy (heq ▸ hx)
    have h1 : IsHoleList (auxG G p X) d₀ :=
      (isHoleList_map_inl (auxG G p X) (auxS X p₁ pn) d₀).mpr (hd₀eq ▸ hd)
    have h3 := hG.even_of_isHoleList (isHoleList_of_restrict h1)
    rw [Nat.even_iff] at h3; simp only [holeLength] at h3; omega
  obtain ⟨e, hc, hclen, hc0, _⟩ := rotate_hole_to_inr hd hy
  have hc5 : 5 ≤ e.length := by omega
  have hcy : e[0]'(by omega) = Sum.inr () := hc0 (by omega)
  have hcvert := mem_kept_of_hole hp₁mem hpnmem hc
  have hnbr : ∀ (i : ℕ) (hi : i < e.length), i = 1 ∨ i = e.length - 1 →
      ∃ w : V, (w ∈ X ∨ w = p₁ ∨ w = pn) ∧ e[i]'hi = Sum.inl w := by
    intro i hi hor
    have hadj := (hole_adj_head_iff hc hc5 hi).mpr hor
    have hne : e[i]'hi ≠ Sum.inr () := fun h => by
      have := hc.nodup.getElem_inj_iff.mp (h.trans hcy.symm); omega
    rcases hcvert _ (List.getElem_mem hi) with h | ⟨w, _, hweq⟩
    · exact absurd h hne
    exact ⟨w, (auxG0_adj_inr' w ()).mp (hcy ▸ hweq ▸ hadj), hweq⟩
  have hQ := isPathFrom_tail_of_isHoleList hc hc5
  obtain ⟨Q₀, hQ₀eq, hQ₀len⟩ := exists_eq_map_inl fun z hz => by
    rw [hole_mem_tail_iff hc hc5] at hz; rw [← hcy]; exact hz.2
  have hQ₀W : ∀ w ∈ Q₀, w ∈ auxW p X := fun w hw => by
    rcases hcvert _ (List.mem_of_mem_tail (hQ₀eq ▸ List.mem_map.mpr ⟨w, hw, rfl⟩)) with
      h | ⟨w', hw', hw'eq⟩
    · exact absurd h (by simp)
    · exact Sum.inl_injective hw'eq ▸ hw'
  have hQ₀l : IsPathList G Q₀ :=
    (isPathList_iff_of_subset hQ₀W).mp
      ((isPathList_map_inl (auxG G p X) (auxS X p₁ pn) Q₀).mpr (hQ₀eq ▸ hQ.isPathList))
  obtain ⟨qa, hqa, hqaeq⟩ := hnbr 1 (by omega) (Or.inl rfl)
  obtain ⟨qb, hqb, hqbeq⟩ := hnbr (e.length - 1) (by omega) (Or.inr rfl)
  have hQ₀head : Q₀.head? = some qa := by
    have h : (Q₀.map (Sum.inl : V → V ⊕ Unit)).head? = some (Sum.inl qa) := by
      rw [← hQ₀eq, ← hqaeq]; exact hQ.head?_eq
    rw [List.head?_map] at h
    cases hL : Q₀.head? with
    | none => rw [hL] at h; simp at h
    | some a =>
      rw [hL] at h; simp only [Option.map_some, Option.some.injEq] at h
      exact congrArg some (Sum.inl_injective h)
  have hQ₀last : Q₀.getLast? = some qb := by
    have h : (Q₀.map (Sum.inl : V → V ⊕ Unit)).getLast? = some (Sum.inl qb) := by
      rw [← hQ₀eq, ← hqbeq]; exact hQ.getLast?_eq
    rw [List.getLast?_map] at h
    cases hL : Q₀.getLast? with
    | none => rw [hL] at h; simp at h
    | some a =>
      rw [hL] at h; simp only [Option.map_some, Option.some.injEq] at h
      exact congrArg some (Sum.inl_injective h)
  have hQ₀int : ∀ w ∈ interior Q₀, w ∈ p ∧ w ≠ p₁ ∧ w ≠ pn := by
    intro w hw
    have hmi : (Sum.inl w : V ⊕ Unit) ∈ interior e.tail := by
      rw [hQ₀eq, interior_map]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨hmem, hn0, hn1, hnl⟩ := (hole_mem_interior_tail_iff hc hc5 _).mp hmi
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hmem
    have hi0 : i ≠ 0 := fun h => hn0 (h ▸ hieq.symm)
    have hi1 : i ≠ 1 := fun h => hn1 (h ▸ hieq.symm)
    have hil : i ≠ e.length - 1 := fun h => hnl (h ▸ hieq.symm)
    have hnotadj : ¬ (auxG0 G p X p₁ pn).Adj (Sum.inr ()) (Sum.inl w) := by
      rw [← hcy, ← hieq]; intro hadj; have := (hole_adj_head_iff hc hc5 hi).mp hadj; omega
    rw [auxG0_adj_inr'] at hnotadj; push Not at hnotadj
    exact ⟨(hQ₀W w (interior_subset hw)).resolve_right hnotadj.1, hnotadj.2.1, hnotadj.2.2⟩
  have hQlen : e.tail.length = e.length - 1 := List.length_tail
  exact ⟨Q₀, qa, qb, ⟨hQ₀l, hQ₀head, hQ₀last⟩,
    by simp only [pathLength, hQ₀len, hQlen]; omega,
    by simp only [pathLength, hQ₀len, hQlen]; omega, hqa, hqb, hQ₀W, hQ₀int⟩

/-- A leap `(ya, yb)` in `Y` for an odd path `Q₀` of length at least five with interior in `P*`
contradicts Berge-ness: `R = ya :: (interior Q₀ ++ [yb])` must contain both `p[1]` and
`p[p.length - 2]` (otherwise `p₁` or `pn` closes `R` to an odd hole), forcing `interior Q₀` to
have even length `p.length - 2`. -/
private theorem false_of_leap_in_interior [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {Y : Set V} {p Q₀ : List V} {p₁ pn ya yb : V}
    (hp : IsPathList G p) (hpY : ∀ w ∈ p, w ∉ Y)
    (heven : Even (pathLength p)) (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hYuniq : ∀ w ∈ p, VertexComplete G w Y ↔ w = p₁ ∨ w = pn)
    (hQ₀l : IsPathList G Q₀) (hQ₀Y : ∀ w ∈ Q₀, w ∉ Y)
    (hQ₀odd : pathLength Q₀ % 2 = 1) (hQ₀5 : 5 ≤ pathLength Q₀)
    (hQ₀int : ∀ w ∈ interior Q₀, w ∈ p ∧ w ≠ p₁ ∧ w ≠ pn)
    (hyaY : ya ∈ Y) (hybY : yb ∈ Y) (hleap : IsLeapForPath G Q₀ ya yb) : False := by
  have := Fintype.ofFinite V
  classical
  have hp0 : p[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
  have hplast : p[p.length - 1]'(by omega) = pn := getElem_last_of_getLast? hlast (by omega)
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpnmem : pn ∈ p := mem_of_getLast?_eq_some hlast
  have hQ₀len := length_eq_pathLength_add_one hQ₀l
  obtain ⟨-, -, hyab, hnyab, hAd, hBd⟩ := hleap
  have hIQ : IsPathFrom G (interior Q₀) (Q₀[1]'(by omega)) (Q₀[Q₀.length - 2]'(by omega)) :=
    isPathFrom_interior hQ₀l (by omega)
  have hsother : ∀ x ∈ interior Q₀, x ≠ Q₀[1]'(by omega) → ¬ G.Adj ya x := by
    intro x hx hxne hadj; obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hQ₀l hx
    have := (hAd k hk).mp hadj; exact hxne (by congr 1; omega)
  have htother : ∀ x ∈ interior Q₀, x ≠ Q₀[Q₀.length - 2]'(by omega) → ¬ G.Adj yb x := by
    intro x hx hxne hadj; obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hQ₀l hx
    have := (hBd k hk).mp hadj; exact hxne (by congr 1; omega)
  have hR : IsPathFrom G (ya :: (interior Q₀ ++ [yb])) ya yb :=
    isPathFrom_cons_concat hIQ ((hAd 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
      ((hBd (Q₀.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl))) hnyab hyab
      (fun h => hQ₀Y ya (interior_subset h) hyaY) (fun h => hQ₀Y yb (interior_subset h) hybY)
      hsother htother
  have hIQlen : (interior Q₀).length = pathLength Q₀ - 1 := by simp only [length_interior]; omega
  have hfinish : ∀ x ∈ p, VertexComplete G x Y → x ∉ interior Q₀ →
      (∀ z ∈ interior Q₀, ¬ G.Adj x z) → False := by
    intro x hxp hxY hxnint hxint
    have hxR : x ∉ ya :: (interior Q₀ ++ [yb]) := by
      rw [mem_cons_append_singleton]; rintro (h | h | h)
      · exact hpY x hxp (h ▸ hyaY)
      · exact hxnint h
      · exact hpY x hxp (h ▸ hybY)
    have hRint : interior (ya :: (interior Q₀ ++ [yb])) = interior Q₀ := by simp [interior]
    have hev := even_of_path_closed_by_vertex hG hR
      (by rw [length_cons_append_singleton]; omega) hxR (hxY ya hyaY) (hxY yb hybY)
      (by rw [hRint]; exact hxint)
    rw [length_cons_append_singleton, Nat.even_iff] at hev; omega
  have hpeven : pathLength p % 2 = 0 := Nat.even_iff.mp heven
  by_cases hb1 : p[1]'(by omega) ∈ interior Q₀
  · by_cases hb2 : p[p.length - 2]'(by omega) ∈ interior Q₀
    · obtain ⟨f, hf1, hf2, hf3, hf4⟩ :=
        exists_pos_of_subpath hp hIQ.isPathList (fun z hz => (hQ₀int z hz).1)
      have hfrange : ∀ t, t < (interior Q₀).length → 1 ≤ f t ∧ f t ≤ p.length - 2 := by
        intro t ht
        obtain ⟨_, hz1, hzn⟩ := hQ₀int _ (List.getElem_mem ht)
        have heq := hf2 t ht (hf1 t ht); have hlt := hf1 t ht
        refine ⟨?_, ?_⟩
        · by_contra hc
          exact hz1 (by rw [← heq, ← hp0]; exact hp.nodup.getElem_inj_iff.mpr (by omega))
        · by_contra hc
          exact hzn (by rw [← heq, ← hplast]; exact hp.nodup.getElem_inj_iff.mpr (by omega))
      obtain ⟨s, hs, hseq⟩ := List.getElem_of_mem hb1
      obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hb2
      have hfs : f s = 1 := hp.nodup.getElem_inj_iff.mp ((hf2 s hs (hf1 s hs)).trans hseq)
      have hft : f t = p.length - 2 :=
        hp.nodup.getElem_inj_iff.mp ((hf2 t ht (hf1 t ht)).trans hteq)
      have hlow : p.length - 2 ≤ (interior Q₀).length := by
        rcases le_total s t with hst | hst
        · obtain ⟨_, hb⟩ := hf4 s t hst ht; omega
        · obtain ⟨_, hb⟩ := hf4 t s hst hs; omega
      have hhigh : (interior Q₀).length ≤ p.length - 2 := by
        have hcard := Finset.card_le_card_of_injOn f
          (fun a ha => Finset.mem_Icc.mpr (hfrange a (Finset.mem_range.mp ha)))
          (fun a ha b hb hab => hf3 a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab)
        simpa [Nat.card_Icc] using hcard
      have := pathLength.eq_1 p; omega
    · refine hfinish pn hpnmem ((hYuniq pn hpnmem).mpr (Or.inr rfl))
        (fun h => (hQ₀int pn h).2.2 rfl) fun z hz hadj => ?_
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (hQ₀int z hz).1
      have hk2 : k = p.length - 2 := by
        have := (hp.adj_iff (p.length - 1) k (by omega) hk).mp (by rw [hplast, hkeq]; exact hadj)
        omega
      exact hb2 (by rw [getElem_congr_idx p (by omega) hk (by omega), hkeq]; exact hz)
  · refine hfinish p₁ hp₁mem ((hYuniq p₁ hp₁mem).mpr (Or.inl rfl))
      (fun h => (hQ₀int p₁ h).2.1 rfl) fun z hz hadj => ?_
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (hQ₀int z hz).1
    have hk1 : k = 1 := by
      have := (hp.adj_iff 0 k (by omega) hk).mp (by rw [hp0, hkeq]; exact hadj); omega
    exact hb1 (by rw [getElem_congr_idx p (by omega) hk (by omega), hkeq]; exact hz)

/-- Every hole of `auxG0` has even length. -/
private theorem branch_hole [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X Y : Set V}
    (hXY : Disjoint X Y) (hYa : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pn : V}
    (hp : IsPathList G p) (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (heven : Even (pathLength p)) (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ (w = p₁ ∨ w = pn)))
    (hanti : ∀ dd : List (V ⊕ Unit), IsHoleList ((auxG0 G p X p₁ pn)ᶜ) dd →
      Even (holeLength dd))
    (d : List (V ⊕ Unit)) (hd : IsHoleList (auxG0 G p X p₁ pn) d) :
    Even (holeLength d) := by
  have := Fintype.ofFinite V
  classical
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpnmem : pn ∈ p := mem_of_getLast?_eq_some hlast
  have hpY : ∀ w ∈ p, w ∉ Y := fun w hw hcc => hpXY w hw (Or.inr hcc)
  by_contra hnoteven
  rw [Nat.not_even_iff_odd, Nat.odd_iff] at hnoteven
  simp only [holeLength] at hnoteven
  have h4 : 4 ≤ d.length := hd.four_le_length
  have h7 : 7 ≤ d.length := by
    rcases (by omega : d.length = 5 ∨ 7 ≤ d.length) with h5 | h7
    · exfalso
      have := hanti _ (isHoleList_compl_of_length_five hd h5)
      rw [Nat.even_iff] at this
      simp only [holeLength, List.length_cons, List.length_nil] at this; omega
    · exact h7
  obtain ⟨Q₀, qa, qb, hQ₀from, hQ₀odd, hQ₀5, hqa, hqb, hQ₀W, hQ₀int⟩ :=
    odd_path_of_auxG0_hole hG hp₁mem hpnmem hd hnoteven h7
  have hQ₀Y : ∀ w ∈ Q₀, w ∉ Y := fun w hw =>
    (hQ₀W w hw).elim (hpY w) (fun h hc => (Set.disjoint_left.mp hXY) h hc)
  have hYcompl : ∀ z, z ∈ X ∨ z = p₁ ∨ z = pn → VertexComplete G z Y := by
    rintro z (h | h | h)
    · exact hcompl h
    · rw [h]; exact (hYuniq p₁ hp₁mem).mpr (Or.inl rfl)
    · rw [h]; exact (hYuniq pn hpnmem).mpr (Or.inr rfl)
  rcases completeEdge_or_leap_or_short_antipath G hG Y hYa Q₀ qa qb hQ₀from hQ₀Y
      (Nat.odd_iff.mpr hQ₀odd) (hYcompl qa hqa) (hYcompl qb hqb) with
    hcc1 | ⟨-, ya, hyaY, yb, hybY, hleap⟩ | ⟨hcc3, -⟩
  · obtain ⟨u, hu, v, hv, hadj, huc, hvc⟩ := hcc1
    have hends : ∀ w ∈ Q₀, VertexComplete G w Y → w = qa ∨ w = qb := fun w hw hwc => by
      by_contra hcon; push Not at hcon
      obtain ⟨hwp, hw1, hwn⟩ :=
        hQ₀int w ((mem_interior_iff_of_pathFrom hQ₀from).mpr ⟨hw, hcon.1, hcon.2⟩)
      exact ((hYuniq w hwp).mp hwc).elim hw1 hwn
    have hQ₀len := length_eq_pathLength_add_one hQ₀from.isPathList
    have hqab : ¬ G.Adj qa qb := by
      rw [← getElem_zero_of_head? hQ₀from.head?_eq (by omega),
        ← getElem_last_of_getLast? hQ₀from.getLast?_eq (by omega)]
      exact path_ends_not_adj hQ₀from.isPathList (by omega)
    rcases hends u hu huc with rfl | rfl <;> rcases hends v hv hvc with rfl | rfl
    · exact G.irrefl hadj
    · exact hqab hadj
    · exact hqab hadj.symm
    · exact G.irrefl hadj
  · exact false_of_leap_in_interior hG hp hpY heven hn5 hhead hlast hYuniq
      hQ₀from.isPathList hQ₀Y hQ₀odd hQ₀5 hQ₀int hyaY hybY hleap
  · omega

end Branch2

section Main

variable {V : Type*}

/-- Let `G` be Berge, let `X` and `Y` be disjoint anticonnected sets complete to each other, and
let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` with even length at least four. Suppose `p₁` is
the only `X`-complete vertex of `P`, and `p₁` and `pₙ` are the only `Y`-complete vertices of `P`.
Then some `x ∈ X` is adjacent to none of `p₂, …, pₙ`, or there are nonadjacent `x₁, x₂ ∈ X` such
that `x₁-p₂-⋯-pₙ-x₂` is a path. This is statement 2.11 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem anticomplete_or_path_of_complete_pair [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (X Y : Set V) (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pn : V) (hp : IsPathList G p) (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (heven : Even (pathLength p)) (hlen : 4 ≤ pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ (w = p₁ ∨ w = pn))) :
    (∃ x ∈ X, ∀ w ∈ p.tail, ¬ G.Adj x w) ∨
    (∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧ IsPathList G (x₁ :: (p.tail ++ [x₂]))) := by
  classical
  have := Fintype.ofFinite V
  have hn5 : 5 ≤ p.length := by have := length_eq_pathLength_add_one hp; omega
  have hpX : ∀ w ∈ p, w ∉ X := fun w hw hcc => hpXY w hw (Or.inl hcc)
  have hpY : ∀ w ∈ p, w ∉ Y := fun w hw hcc => hpXY w hw (Or.inr hcc)
  have hanti : ∀ dd : List (V ⊕ Unit), IsHoleList ((auxG0 G p X p₁ pn)ᶜ) dd →
      Even (holeLength dd) :=
    fun dd hdd => branch_antihole hG hYa hcompl hp hpY hn5 hhead hlast hYuniq dd hdd
  have hB : IsBerge (auxG0 G p X p₁ pn) :=
    .of_forall_isHoleList (fun cc hcc =>
      branch_hole hG hXY hYa hcompl hp hpXY heven hn5 hhead hlast hYuniq hanti cc hcc) hanti
  exact branch_berge hXa hp hpX hn5 hhead hlast hXuniq hB

end Main

end PaperLib.PerfectGraph
