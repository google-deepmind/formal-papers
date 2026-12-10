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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# Adding a path as a new branch

This file shows that a path attached to the edge stars of two vertices of an appearance adds one new
branch to the host graph. It is used to build the enlargement that appears in the complement in the
odd antipath case of the major attachment theorem.

## Main results

* `exists_appearance_add_path_branch`: a path becomes a new branch of an appearance

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The model branch path `p₀` has length `ℓ + 1`. -/
private theorem thetaP_length (m ℓ : ℕ) (z z' : Fin m) (hℓ : 0 < ℓ) :
    (Sum.inl z :: (List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) ++ [Sum.inl z']) :
      List (Fin m ⊕ Fin (ℓ - 1))).length = ℓ + 1 := by
  simp only [List.length_cons, List.length_append, List.length_ofFn, List.length_nil, zero_add,
      Nat.add_right_cancel_iff]
  omega

/-- Index `0` of the model branch path `p₀` is `Sum.inl z`. -/
private theorem thetaP_get_zero (m ℓ : ℕ) (z z' : Fin m) :
    (Sum.inl z :: (List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) ++ [Sum.inl z']) :
      List (Fin m ⊕ Fin (ℓ - 1)))[0]'(by simp) = Sum.inl z := by
  simp

/-- Index `ℓ` of the model branch path `p₀` is `Sum.inl z'`. -/
private theorem thetaP_get_last (m ℓ : ℕ) (z z' : Fin m) (hℓ : 0 < ℓ) :
    (Sum.inl z :: (List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) ++ [Sum.inl z']) :
      List (Fin m ⊕ Fin (ℓ - 1)))[ℓ]'(by rw [thetaP_length m ℓ z z' hℓ]; omega) =
      Sum.inl z' := by
  simp only [List.getElem_cons, show ℓ ≠ 0 by omega]
  apply List.getElem_concat_length
  simp

/-- Internal index `i` of the model branch path `p₀` is `Sum.inr ⟨i - 1, _⟩`. -/
private theorem thetaP_get_internal (m ℓ : ℕ) (z z' : Fin m) (i : ℕ)
    (hi0 : 0 < i) (hiℓ : i < ℓ) :
    (Sum.inl z :: (List.ofFn (fun j : Fin (ℓ - 1) => Sum.inr j) ++ [Sum.inl z']) :
      List (Fin m ⊕ Fin (ℓ - 1)))[i]'(by rw [thetaP_length m ℓ z z' (by omega)]; omega) =
      Sum.inr (⟨i - 1, by omega⟩ : Fin (ℓ - 1)) := by
  rw [List.getElem_cons]
  split
  · omega
  · rw [List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
    simp only [List.getElem_ofFn]

/-- An old vertex `Sum.inl c` lies on edge `i` of `p₀` iff `i = 0` and `c = z`, or `i + 1 = ℓ` and
`c = z'`. -/
private theorem thetaP_old_mem_edge_iff (m ℓ : ℕ) (z z' c : Fin m) (hℓ : 0 < ℓ)
    (i : ℕ) (hi : i + 1 < ℓ + 1) :
    Sum.inl c ∈ s(
      (Sum.inl z :: (List.ofFn (fun j : Fin (ℓ - 1) => Sum.inr j) ++ [Sum.inl z']) :
        List (Fin m ⊕ Fin (ℓ - 1)))[i]'(by rw [thetaP_length m ℓ z z' hℓ]; omega),
      (Sum.inl z :: (List.ofFn (fun j : Fin (ℓ - 1) => Sum.inr j) ++ [Sum.inl z']) :
        List (Fin m ⊕ Fin (ℓ - 1)))[i + 1]'(by rw [thetaP_length m ℓ z z' hℓ]; omega)) ↔
      (i = 0 ∧ c = z) ∨ (i + 1 = ℓ ∧ c = z') := by
  rw [Sym2.mem_iff]
  by_cases hi0 : i = 0
  · subst i
    rw [thetaP_get_zero m ℓ z z']
    by_cases hℓ1 : ℓ = 1
    · subst ℓ
      rw [thetaP_get_last m 1 z z' (by omega)]
      simp
    · rw [thetaP_get_internal m ℓ z z' 1 (by omega) (by omega)]
      simp only [Sum.inl.injEq, tsub_self, reduceCtorEq, or_false, true_and, zero_add, iff_self_or,
          and_imp]
      omega
  · have hii : 0 < i := by omega
    rw [thetaP_get_internal m ℓ z z' i hii (by omega)]
    by_cases hilast : i + 1 = ℓ
    · have hv := thetaP_get_last m ℓ z z' hℓ
      have hv' :
          (Sum.inl z :: (List.ofFn (fun j : Fin (ℓ - 1) => Sum.inr j) ++ [Sum.inl z']) :
            List (Fin m ⊕ Fin (ℓ - 1)))[i + 1]'(by rw [thetaP_length m ℓ z z' hℓ]; omega) =
            Sum.inl z' := by
        subst ℓ
        exact hv
      rw [hv']
      simp [hi0, hilast]
    · rw [thetaP_get_internal m ℓ z z' (i + 1) (by omega) (by omega)]
      simp [hi0, hilast]

/-- The model branch path `p₀` has no duplicate vertices when `z ≠ z'`. -/
private theorem thetaP_nodup (m ℓ : ℕ) (z z' : Fin m) (hzz' : z ≠ z') :
    (Sum.inl z :: (List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) ++ [Sum.inl z']) :
      List (Fin m ⊕ Fin (ℓ - 1))).Nodup := by
  rw [List.nodup_cons]
  constructor
  · simp only [List.mem_append, List.mem_ofFn, List.mem_singleton]
    rintro (⟨i, hi⟩ | h)
    · simp at hi
    · exact hzz' (Sum.inl_injective h)
  · rw [List.nodup_append]
    refine ⟨List.nodup_ofFn.mpr Sum.inr_injective, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have hy' : y = Sum.inl z' := List.mem_singleton.mp hy
    subst y
    exact Sum.inr_ne_inl

/-- The interior of the model branch path `p₀` is the list of newly added vertices. -/
private theorem thetaP_interior (m ℓ : ℕ) (z z' : Fin m) :
    trackInterior
      (Sum.inl z :: (List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) ++ [Sum.inl z']) :
        List (Fin m ⊕ Fin (ℓ - 1))) =
      List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) := by
  simp [trackInterior]

/-- Every vertex of `Fin m ⊕ Fin (ℓ - 1)` is either an old vertex or in the interior of `p₀`. -/
private theorem thetaP_cover (m ℓ : ℕ) (z z' : Fin m) (v : Fin m ⊕ Fin (ℓ - 1)) :
    v ∈ Set.range (@Sum.inl (Fin m) (Fin (ℓ - 1))) ∨
      v ∈ trackInterior
        (Sum.inl z :: (List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) ++ [Sum.inl z']) :
          List (Fin m ⊕ Fin (ℓ - 1))) := by
  cases v with
  | inl c => exact Or.inl ⟨c, rfl⟩
  | inr i =>
      right
      rw [thetaP_interior]
      simp

/-- The `i`-th consecutive edge along a vertex list `q`. -/
private def thetaEdgeAt {W : Type*} (q : List W) (i : Fin (q.length - 1)) : Sym2 W :=
  s(q[i.val]'(by have := i.isLt; omega), q[i.val + 1]'(by have := i.isLt; omega))

/-- For a duplicate-free list `q`, the map sending `i` to its `i`-th edge is injective. -/
private theorem thetaEdgeAt_injective {W : Type*} (q : List W) (hnd : q.Nodup) :
    Function.Injective (thetaEdgeAt q) := by
  intro i j hij
  dsimp [thetaEdgeAt] at hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Fin.val_injective (hnd.getElem_inj_iff.mp h1)
  · have e1 := hnd.getElem_inj_iff.mp h1
    have e2 := hnd.getElem_inj_iff.mp h2
    exact Fin.val_injective (by omega)

/-- The set `trackEdges q` is the range of `thetaEdgeAt q`. -/
private theorem thetaTrackEdges_eq_range {W : Type*} (q : List W) :
    trackEdges q = Set.range (thetaEdgeAt q) := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by have := i.isLt; omega, rfl⟩

/-- A duplicate-free list has no loop edges in `trackEdges q`. -/
private theorem thetaTrackEdges_disjoint_diag {W : Type*} (q : List W) (hnd : q.Nodup) :
    Disjoint (trackEdges q) (@Sym2.diagSet W) := by
  rw [Set.disjoint_left]
  intro e he hdiag
  obtain ⟨i, hi, rfl⟩ := he
  rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
  exact (by omega : i ≠ i + 1) (hnd.getElem_inj_iff.mp hdiag)

/-- Mapping a vertex list transforms `trackEdges` by `Sym2.map`. -/
private theorem thetaTrackEdges_map {A B : Type*} (g : A → B) (q : List A) :
    trackEdges (q.map g) = Sym2.map g '' trackEdges q := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨s(q[i]'(by simpa using Nat.lt_of_succ_lt hi), q[i + 1]'(by simpa using hi)),
      ⟨i, by simpa using hi, rfl⟩, ?_⟩
    simp [Sym2.map_mk]
  · rintro ⟨e, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨i, by simpa using hi, ?_⟩
    simp [Sym2.map_mk]

/-- When `z` and `z'` are nonadjacent in `Θ`, no old edge equals a new track edge of `p₀`. -/
private theorem thetaOld_ne_edgeAt (m ℓ : ℕ) (Theta : SimpleGraph (Fin m)) (z z' : Fin m)
    (hℓ : 0 < ℓ) (hznadj : ¬ Theta.Adj z z') (e : Theta.edgeSet)
    (i : Fin ℓ) :
    Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) (e : Sym2 (Fin m)) ≠
      thetaEdgeAt
        (Sum.inl z :: (List.ofFn (fun j : Fin (ℓ - 1) => Sum.inr j) ++ [Sum.inl z']) :
          List (Fin m ⊕ Fin (ℓ - 1)))
        (Fin.cast (by rw [thetaP_length m ℓ z z' hℓ]; omega) i) := by
  rcases e with ⟨e, he⟩
  intro heq
  revert heq
  induction e using Sym2.ind with
  | _ x y =>
    intro heq
    have hxy : Theta.Adj x y := he
    have hxmem : Sum.inl x ∈
        thetaEdgeAt
          (Sum.inl z :: (List.ofFn (fun j : Fin (ℓ - 1) => Sum.inr j) ++ [Sum.inl z']) :
            List (Fin m ⊕ Fin (ℓ - 1)))
          (Fin.cast (by rw [thetaP_length m ℓ z z' hℓ]; omega) i) := by
      rw [← heq]
      exact Sym2.mem_map.mpr ⟨x, Sym2.mem_mk_left _ _, rfl⟩
    have hymem : Sum.inl y ∈
        thetaEdgeAt
          (Sum.inl z :: (List.ofFn (fun j : Fin (ℓ - 1) => Sum.inr j) ++ [Sum.inl z']) :
            List (Fin m ⊕ Fin (ℓ - 1)))
          (Fin.cast (by rw [thetaP_length m ℓ z z' hℓ]; omega) i) := by
      rw [← heq]
      exact Sym2.mem_map.mpr ⟨y, Sym2.mem_mk_right _ _, rfl⟩
    have hx := thetaP_old_mem_edge_iff m ℓ z z' x hℓ i.val (by omega) |>.mp hxmem
    have hy := thetaP_old_mem_edge_iff m ℓ z z' y hℓ i.val (by omega) |>.mp hymem
    rcases hx with ⟨hi0, hxz⟩ | ⟨hil, hxz'⟩ <;>
      rcases hy with ⟨hj0, hyz⟩ | ⟨hjl, hyz'⟩
    · exact hxy.ne (hxz.trans hyz.symm)
    · subst x; subst y; exact hznadj hxy
    · subst x; subst y; exact hznadj hxy.symm
    · exact hxy.ne (hxz'.trans hyz'.symm)

/-- Two edges along a duplicate-free list `q` are adjacent in `D.lineGraph` iff their indices are
consecutive. -/
private theorem thetaLineGraph_edgeAt_adj_iff {W : Type*} (D : SimpleGraph W) (q : List W)
    (hnd : q.Nodup) (hedge : ∀ i : Fin (q.length - 1), thetaEdgeAt q i ∈ D.edgeSet)
    (i j : Fin (q.length - 1)) :
    D.lineGraph.Adj ⟨thetaEdgeAt q i, hedge i⟩ ⟨thetaEdgeAt q j, hedge j⟩ ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hvi, hvj⟩
    dsimp [thetaEdgeAt] at hvi hvj
    rcases Sym2.mem_iff.mp hvi with hvi | hvi <;>
      rcases Sym2.mem_iff.mp hvj with hvj | hvj
    · have hidx := hnd.getElem_inj_iff.mp (hvi.symm.trans hvj)
      have hij : i = j := Fin.val_injective hidx
      subst j
      exact (hne rfl).elim
    · right
      exact hnd.getElem_inj_iff.mp (hvj.symm.trans hvi)
    · left
      exact hnd.getElem_inj_iff.mp (hvi.symm.trans hvj)
    · have hidx := hnd.getElem_inj_iff.mp (hvi.symm.trans hvj)
      have hijv : i.val = j.val := by omega
      have hij : i = j := Fin.val_injective hijv
      subst j
      exact (hne rfl).elim
  · intro hij
    have hne : (⟨thetaEdgeAt q i, hedge i⟩ : D.edgeSet) ≠
        ⟨thetaEdgeAt q j, hedge j⟩ := by
      intro h
      have hv : thetaEdgeAt q i = thetaEdgeAt q j := congrArg Subtype.val h
      have heq := thetaEdgeAt_injective q hnd hv
      have : i.val = j.val := congrArg Fin.val heq
      omega
    rcases hij with hij | hij
    · refine ⟨hne, q[i.val + 1]'(by have := i.isLt; omega), Sym2.mem_mk_right _ _, ?_⟩
      dsimp [thetaEdgeAt]
      apply Sym2.mem_iff.mpr
      left
      exact hnd.getElem_inj_iff.mpr hij
    · refine ⟨hne, q[j.val + 1]'(by have := j.isLt; omega), ?_, Sym2.mem_mk_right _ _⟩
      dsimp [thetaEdgeAt]
      apply Sym2.mem_iff.mpr
      left
      exact hnd.getElem_inj_iff.mpr hij

/-- An injective vertex map preserves and reflects line-graph adjacency on mapped edges. -/
private theorem thetaLineGraph_map_adj_iff {A W : Type*} (Theta : SimpleGraph A)
    (D : SimpleGraph W) (r : A → W) (hr : Function.Injective r)
    (hedge : ∀ e : Theta.edgeSet, Sym2.map r (e : Sym2 A) ∈ D.edgeSet)
    (e f : Theta.edgeSet) :
    D.lineGraph.Adj ⟨Sym2.map r (e : Sym2 A), hedge e⟩
        ⟨Sym2.map r (f : Sym2 A), hedge f⟩ ↔
      Theta.lineGraph.Adj e f := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hve, hvf⟩
    refine ⟨?_, ?_⟩
    · intro hef
      apply hne
      apply Subtype.ext
      rw [hef]
    · obtain ⟨a, hae, hav⟩ := Sym2.mem_map.mp hve
      obtain ⟨b, hbf, hbv⟩ := Sym2.mem_map.mp hvf
      have hab : a = b := hr (hav.trans hbv.symm)
      subst b
      exact ⟨a, hae, hbf⟩
  · rintro ⟨hne, a, hae, haf⟩
    refine ⟨?_, r a, Sym2.mem_map.mpr ⟨a, hae, rfl⟩,
      Sym2.mem_map.mpr ⟨a, haf, rfl⟩⟩
    intro hef
    apply hne
    apply Subtype.ext
    exact Sym2.map.injective hr (congrArg Subtype.val hef)

/-- An old edge `e` and a new track edge `i` are adjacent in `D.lineGraph` iff `i = 0` with `z ∈ e`,
or `i + 1 = ℓ` with `z' ∈ e`. -/
private theorem thetaLineGraph_old_new_adj_iff (m ℓ : ℕ) (Theta : SimpleGraph (Fin m))
    (z z' : Fin m) (hℓ : 0 < ℓ) (hznadj : ¬ Theta.Adj z z')
    (D : SimpleGraph (Fin m ⊕ Fin (ℓ - 1)))
    (p : List (Fin m ⊕ Fin (ℓ - 1)))
    (hp : p = Sum.inl z ::
      (List.ofFn (fun j : Fin (ℓ - 1) => Sum.inr j) ++ [Sum.inl z']))
    (hold : ∀ e : Theta.edgeSet,
      Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) (e : Sym2 (Fin m)) ∈ D.edgeSet)
    (hnew : ∀ i : Fin ℓ,
      thetaEdgeAt p (Fin.cast (by rw [hp, thetaP_length m ℓ z z' hℓ]; omega) i) ∈ D.edgeSet)
    (e : Theta.edgeSet) (i : Fin ℓ) :
    D.lineGraph.Adj
        ⟨Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) (e : Sym2 (Fin m)), hold e⟩
        ⟨thetaEdgeAt p (Fin.cast (by rw [hp, thetaP_length m ℓ z z' hℓ]; omega) i), hnew i⟩ ↔
      (i.val = 0 ∧ z ∈ (e : Sym2 (Fin m))) ∨
        (i.val + 1 = ℓ ∧ z' ∈ (e : Sym2 (Fin m))) := by
  subst p
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨-, v, hvold, hvnew⟩
    obtain ⟨c, hce, hcv⟩ := Sym2.mem_map.mp hvold
    have hcnew : Sum.inl c ∈ thetaEdgeAt
        (Sum.inl z :: (List.ofFn (fun j : Fin (ℓ - 1) => Sum.inr j) ++ [Sum.inl z']) :
          List (Fin m ⊕ Fin (ℓ - 1)))
        (Fin.cast (by rw [thetaP_length m ℓ z z' hℓ]; omega) i) := by
      rwa [hcv]
    rcases (thetaP_old_mem_edge_iff m ℓ z z' c hℓ i.val (by omega)).mp hcnew with
      ⟨hi, hc⟩ | ⟨hi, hc⟩
    · exact Or.inl ⟨hi, by rwa [← hc]⟩
    · exact Or.inr ⟨hi, by rwa [← hc]⟩
  · intro h
    have hne := thetaOld_ne_edgeAt m ℓ Theta z z' hℓ hznadj e i
    refine ⟨fun heq => hne (congrArg Subtype.val heq), ?_⟩
    rcases h with ⟨hi, hze⟩ | ⟨hi, hz'e⟩
    · refine ⟨Sum.inl z, Sym2.mem_map.mpr ⟨z, hze, rfl⟩, ?_⟩
      apply (thetaP_old_mem_edge_iff m ℓ z z' z hℓ i.val (by omega)).mpr
      exact Or.inl ⟨hi, rfl⟩
    · refine ⟨Sum.inl z', Sym2.mem_map.mpr ⟨z', hz'e, rfl⟩, ?_⟩
      apply (thetaP_old_mem_edge_iff m ℓ z z' z' hℓ i.val (by omega)).mpr
      exact Or.inr ⟨hi, rfl⟩

/-- The edges of `Θ`, together with the new edges `0, …, ℓ - 1` of the track `p₀`, correspond
bijectively to the edges of `D`, when `D` has exactly these edges. -/
private theorem bijective_thetaEdgeEmb (m ℓ : ℕ) (Θ : SimpleGraph (Fin m)) (z z' : Fin m)
    (hℓ : 0 < ℓ) (hznadj : ¬ Θ.Adj z z') (D : SimpleGraph (Fin m ⊕ Fin (ℓ - 1)))
    (p₀ : List (Fin m ⊕ Fin (ℓ - 1)))
    (hp₀def : p₀ = Sum.inl z :: (List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) ++ [Sum.inl z']))
    (hp₀edgeLen : p₀.length - 1 = ℓ) (hp₀nd : p₀.Nodup)
    (hDedges : D.edgeSet =
      Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) '' Θ.edgeSet ∪ trackEdges p₀)
    (hold : ∀ e : Θ.edgeSet,
      Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) (e : Sym2 (Fin m)) ∈ D.edgeSet)
    (hnew : ∀ i : Fin ℓ, thetaEdgeAt p₀ (Fin.cast hp₀edgeLen.symm i) ∈ D.edgeSet) :
    Function.Bijective (Sum.elim
      (fun e : Θ.edgeSet =>
        (⟨Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) (e : Sym2 (Fin m)), hold e⟩ : D.edgeSet))
      (fun i : Fin ℓ => ⟨thetaEdgeAt p₀ (Fin.cast hp₀edgeLen.symm i), hnew i⟩)) := by
  constructor
  · intro a b hab
    cases a with
    | inl e =>
      cases b with
      | inl e' =>
        have hval := congrArg Subtype.val hab
        have hee : e = e' := Subtype.ext
          (Sym2.map.injective Sum.inl_injective hval)
        simp [hee]
      | inr i =>
        have hval := congrArg Subtype.val hab
        exact (thetaOld_ne_edgeAt m ℓ Θ z z' hℓ hznadj e i
          (by subst hp₀def; exact hval)).elim
    | inr i =>
      cases b with
      | inl e =>
        have hval := congrArg Subtype.val hab
        exact (thetaOld_ne_edgeAt m ℓ Θ z z' hℓ hznadj e i
          (by subst hp₀def; exact hval.symm)).elim
      | inr j =>
        have hval := congrArg Subtype.val hab
        have hc : Fin.cast hp₀edgeLen.symm i = Fin.cast hp₀edgeLen.symm j :=
          thetaEdgeAt_injective p₀ hp₀nd (by simpa using hval)
        have hij : i = j := by
          apply Fin.ext
          exact congrArg (fun k : Fin (p₀.length - 1) => k.val) hc
        simp [hij]
  · intro e
    have he : (e : Sym2 (Fin m ⊕ Fin (ℓ - 1))) ∈
        Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) '' Θ.edgeSet ∪
          trackEdges p₀ := by
      rw [← hDedges]
      exact e.property
    rcases he with ⟨e₀, he₀, hval⟩ | he
    · let a : Θ.edgeSet := ⟨e₀, he₀⟩
      refine ⟨Sum.inl a, ?_⟩
      apply Subtype.ext
      simpa [a] using hval
    · rw [thetaTrackEdges_eq_range] at he
      obtain ⟨j, hj⟩ := he
      let i : Fin ℓ := Fin.cast hp₀edgeLen j
      refine ⟨Sum.inr i, ?_⟩
      apply Subtype.ext
      have hji : Fin.cast hp₀edgeLen.symm i = j := by
        apply Fin.ext
        rfl
      simpa [i, hji] using hj

/-- Send an edge `e` of `Θ` to `φ e` and a position `i` of `f` to `f[i]`. When `f` has no repeated
vertex and lies outside `K`, this is a bijection onto `K ∪ f`. -/
private theorem bijective_vertexEmb {V : Type*} {G : SimpleGraph V} {K : Set V} {m : ℕ}
    {Θ : SimpleGraph (Fin m)} (φ : Θ.lineGraph ≃g G.induce K) {f : List V} (hfnd : f.Nodup)
    (hfK : ∀ x ∈ f, x ∈ Kᶜ) :
    Function.Bijective (Sum.elim
      (fun e : Θ.edgeSet =>
        (⟨(↑(φ e) : V), Or.inl (φ e).property⟩ : ↥(K ∪ {x : V | x ∈ f})))
      (fun i : Fin f.length => ⟨f[i.val], Or.inr (List.getElem_mem _)⟩)) := by
  constructor
  · intro a b hab
    cases a with
    | inl e =>
      cases b with
      | inl e' =>
        have hv : (↑(φ e) : V) = (↑(φ e') : V) := by
          simpa using congrArg Subtype.val hab
        have heq : φ e = φ e' := Subtype.ext hv
        have : e = e' := φ.injective heq
        simp [this]
      | inr i =>
        have hv : (↑(φ e) : V) = f[i.val] := by
          simpa using congrArg Subtype.val hab
        have hnot := hfK f[i.val] (List.getElem_mem i.isLt)
        have hmem : f[i.val] ∈ K := by
          rw [← hv]
          exact (φ e).property
        exact (hnot hmem).elim
    | inr i =>
      cases b with
      | inl e =>
        have hv : f[i.val] = (↑(φ e) : V) := by
          simpa using congrArg Subtype.val hab
        have hnot := hfK f[i.val] (List.getElem_mem i.isLt)
        have hmem : f[i.val] ∈ K := by
          rw [hv]
          exact (φ e).property
        exact (hnot hmem).elim
      | inr j =>
        have hv : f[i.val] = f[j.val] := by
          simpa using congrArg Subtype.val hab
        have hij : i.val = j.val := hfnd.getElem_inj_iff.mp hv
        have : i = j := Fin.val_injective hij
        simp [this]
  · intro x
    rcases x with ⟨x, hx⟩
    rcases hx with hxK | hxf
    · obtain ⟨e, he⟩ := φ.surjective ⟨x, hxK⟩
      refine ⟨Sum.inl e, ?_⟩
      apply Subtype.ext
      simpa using congrArg Subtype.val he
    · obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxf
      refine ⟨Sum.inr ⟨i, hi⟩, ?_⟩
      apply Subtype.ext
      exact hix


/-- Constructs the line-graph isomorphism `D.lineGraph ≃g G.induce (K ∪ f)` on the sum host graph
`D`. -/
private noncomputable def lineGraph_iso_add_path_branch {V : Type*} {G : SimpleGraph V}
    {K : Set V} {m : ℕ} {Θ : SimpleGraph (Fin m)} (φ : Θ.lineGraph ≃g G.induce K)
    {z z' : Fin m} (hznadj : ¬ Θ.Adj z z') {f : List V} {f₁ fn : V}
    (hf : IsPathFrom G f f₁ fn) (hfK : ∀ x ∈ f, x ∈ Kᶜ)
    (hattach : ∀ (i : Fin f.length) (e : Θ.edgeSet),
      G.Adj f[i.val] (↑(φ e) : V) ↔
        (i.val = 0 ∧ z ∈ (e : Sym2 (Fin m))) ∨
        (i.val + 1 = f.length ∧ z' ∈ (e : Sym2 (Fin m))))
    (D : SimpleGraph (Fin m ⊕ Fin (f.length - 1)))
    (p₀ : List (Fin m ⊕ Fin (f.length - 1)))
    (hp₀def : p₀ = Sum.inl z ::
      (List.ofFn (fun i : Fin (f.length - 1) => Sum.inr i) ++ [Sum.inl z']))
    (hp₀edgeLen : p₀.length - 1 = f.length) (hp₀nd : p₀.Nodup)
    (hDedges : D.edgeSet =
      Sym2.map (@Sum.inl (Fin m) (Fin (f.length - 1))) '' Θ.edgeSet ∪ trackEdges p₀) :
    D.lineGraph ≃g G.induce (K ∪ {x : V | x ∈ f}) := by
  classical
  have hflen : 0 < f.length := List.length_pos_of_ne_nil hf.ne_nil
  have hold : ∀ e : Θ.edgeSet,
      Sym2.map (@Sum.inl (Fin m) (Fin (f.length - 1))) (e : Sym2 (Fin m)) ∈ D.edgeSet :=
    fun e => hDedges.symm.subset (Or.inl ⟨e, e.property, rfl⟩)
  have hnew : ∀ i : Fin f.length, thetaEdgeAt p₀ (Fin.cast hp₀edgeLen.symm i) ∈ D.edgeSet :=
    fun i => hDedges.symm.subset (Or.inr ((thetaTrackEdges_eq_range p₀).symm.subset ⟨_, rfl⟩))
  let edgeEmb : Θ.edgeSet ⊕ Fin f.length → D.edgeSet := Sum.elim
    (fun e => ⟨Sym2.map (@Sum.inl (Fin m) (Fin (f.length - 1))) (e : Sym2 (Fin m)), hold e⟩)
    (fun i => ⟨thetaEdgeAt p₀ (Fin.cast hp₀edgeLen.symm i), hnew i⟩)
  let edgeEquiv : (Θ.edgeSet ⊕ Fin f.length) ≃ D.edgeSet := Equiv.ofBijective edgeEmb
    (bijective_thetaEdgeEmb m f.length Θ z z' hflen hznadj D p₀ hp₀def hp₀edgeLen hp₀nd hDedges
      hold hnew)
  let vertexEmb : Θ.edgeSet ⊕ Fin f.length → ↥(K ∪ {x : V | x ∈ f}) := Sum.elim
    (fun e => ⟨(↑(φ e) : V), Or.inl (φ e).property⟩)
    (fun i => ⟨f[i.val], Or.inr (List.getElem_mem _)⟩)
  let vertexEquiv : (Θ.edgeSet ⊕ Fin f.length) ≃ ↥(K ∪ {x : V | x ∈ f}) :=
    Equiv.ofBijective vertexEmb (bijective_vertexEmb φ hf.nodup hfK)
  have hrel : ∀ a b : Θ.edgeSet ⊕ Fin f.length,
      D.lineGraph.Adj (edgeEmb a) (edgeEmb b) ↔
        (G.induce (K ∪ {x : V | x ∈ f})).Adj (vertexEmb a) (vertexEmb b) := by
    rintro (e | i) (e' | j)
    · exact (thetaLineGraph_map_adj_iff Θ D _ Sum.inl_injective hold e e').trans
        φ.map_adj_iff.symm
    · rw [SimpleGraph.adj_comm (G := G.induce _)]
      exact (thetaLineGraph_old_new_adj_iff m f.length Θ z z' hflen hznadj D p₀
        hp₀def hold hnew e j).trans (hattach j e).symm
    · rw [D.lineGraph.adj_comm]
      exact (thetaLineGraph_old_new_adj_iff m f.length Θ z z' hflen hznadj D p₀
        hp₀def hold hnew e' i).trans (hattach i e').symm
    · have htrack := thetaLineGraph_edgeAt_adj_iff D p₀ hp₀nd
        (fun k => hDedges.symm.subset (Or.inr ((thetaTrackEdges_eq_range p₀).symm.subset ⟨k, rfl⟩)))
        (Fin.cast hp₀edgeLen.symm i) (Fin.cast hp₀edgeLen.symm j)
      exact htrack.trans (hf.adj_iff i.val j.val i.isLt j.isLt).symm
  exact
    { toEquiv := edgeEquiv.symm.trans vertexEquiv
      map_rel_iff' := fun {e e'} => by
        have hr := (hrel (edgeEquiv.symm e) (edgeEquiv.symm e')).symm
        have he : edgeEmb (edgeEquiv.symm e) = e := edgeEquiv.apply_symm_apply e
        have he' : edgeEmb (edgeEquiv.symm e') = e' := edgeEquiv.apply_symm_apply e'
        simpa only [Equiv.trans_apply, vertexEquiv, Equiv.ofBijective_apply, he, he'] using hr }

/-- Transporting the sum host graph `D` along `finSumFinEquiv` gives a branch extension of `Θ`. -/
private theorem isBranchExtension_add_path_branch {m ℓ : ℕ} {Θ : SimpleGraph (Fin m)}
    {z z' : Fin m} (hℓ : 0 < ℓ) (D : SimpleGraph (Fin m ⊕ Fin (ℓ - 1)))
    (p₀ : List (Fin m ⊕ Fin (ℓ - 1)))
    (hp₀def : p₀ = Sum.inl z ::
      (List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) ++ [Sum.inl z']))
    (hp₀len : p₀.length = ℓ + 1) (hp₀nd : p₀.Nodup)
    (hDedges : D.edgeSet =
      Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) '' Θ.edgeSet ∪ trackEdges p₀) :
    let finEquiv : (Fin m ⊕ Fin (ℓ - 1)) ≃ Fin (m + (ℓ - 1)) := finSumFinEquiv
    IsBranchExtension Θ z z' (D.map finEquiv.toEmbedding)
      (fun c => finEquiv (Sum.inl c)) (p₀.map finEquiv) := by
  intro finEquiv
  let rho : Fin m → Fin (m + (ℓ - 1)) := fun c => finEquiv (Sum.inl c)
  let p : List (Fin (m + (ℓ - 1))) := p₀.map finEquiv
  refine ⟨finEquiv.injective.comp Sum.inl_injective, ?_, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro c d hcd
    apply SimpleGraph.map_adj_apply.mpr
    exact (SimpleGraph.mem_edgeSet D).mp (hDedges.symm.subset (Or.inl ⟨s(c, d), hcd, by simp⟩))
  · simp [hp₀def]
  · exact hp₀nd.map finEquiv.injective
  · intro i hi
    simp only [List.getElem_map]
    apply SimpleGraph.map_adj_apply.mpr
    exact (SimpleGraph.mem_edgeSet D).mp
      (hDedges.symm.subset (Or.inr ⟨i, by simpa [p] using hi, rfl⟩))
  · simp [hp₀def]
  · rw [List.getLast?_map]
    have hp₀last : p₀.getLast? = some (Sum.inl z') := by
      rw [hp₀def, ← List.cons_append]; exact List.getLast?_concat
    rw [hp₀last]; rfl
  · simp only [List.length_map, hp₀len, Nat.reduceLeDiff]; omega
  · intro v hv
    have hinter : trackInterior p = (trackInterior p₀).map finEquiv := by simp [p, trackInterior]
    rw [hinter] at hv
    obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hv
    rw [hp₀def, thetaP_interior] at hx
    simp only [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    rintro ⟨c, hc⟩
    exact Sum.inr_ne_inl (finEquiv.injective (hxv.trans hc.symm))
  · intro v
    rcases thetaP_cover m ℓ z z' (finEquiv.symm v) with ⟨c, hc⟩ | hx
    · exact Or.inl ⟨c, by simpa using congrArg finEquiv hc⟩
    · refine Or.inr ?_
      rw [← hp₀def] at hx
      have hinter : trackInterior p = (trackInterior p₀).map finEquiv := by simp [p, trackInterior]
      rw [hinter]
      exact List.mem_map.mpr ⟨finEquiv.symm v, hx, finEquiv.apply_symm_apply v⟩
  · rw [SimpleGraph.edgeSet_map, hDedges, Set.image_union]
    have holdMap : Sym2.map (⇑finEquiv) ''
        (Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) '' Θ.edgeSet) =
        Sym2.map rho '' Θ.edgeSet := by
      ext e; constructor
      · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
        refine ⟨e₀, he₀, ?_⟩
        induction e₀ using Sym2.ind with | _ a b => simp [rho, Sym2.map_mk]
      · rintro ⟨e₀, he₀, rfl⟩
        refine ⟨Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
        induction e₀ using Sym2.ind with | _ a b => simp [rho, Sym2.map_mk]
    have hsym2 : (⇑finEquiv.toEmbedding.sym2Map : Sym2 (Fin m ⊕ Fin (ℓ - 1)) →
        Sym2 (Fin (m + (ℓ - 1)))) = Sym2.map (⇑finEquiv) := rfl
    rw [hsym2, holdMap]
    exact congrArg (fun s => Sym2.map rho '' Θ.edgeSet ∪ s) (thetaTrackEdges_map finEquiv p₀).symm

/-- Let `L(Θ)` appear in `G` on `K`, and let `f` be a path outside `K` whose first vertex sees
exactly the edges at `z` and whose last vertex sees exactly the edges at `z'`. Then `L(H)` appears
on `K` together with `f`, where `H` is `Θ` with a new track between `z` and `z'`. -/
theorem exists_appearance_add_path_branch {V : Type*} [Finite V]
    (G : SimpleGraph V) (K : Set V) (m : ℕ) (Θ : SimpleGraph (Fin m))
    (φ : Θ.lineGraph ≃g G.induce K)
    (z z' : Fin m) (hzz' : z ≠ z') (hznadj : ¬ Θ.Adj z z')
    (f : List V) (f₁ fn : V) (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ x ∈ f, x ∈ Kᶜ)
    (hattach : ∀ (i : Fin f.length) (e : Θ.edgeSet),
      G.Adj f[i.val] (↑(φ e) : V) ↔
        (i.val = 0 ∧ z ∈ (e : Sym2 (Fin m))) ∨
        (i.val + 1 = f.length ∧ z' ∈ (e : Sym2 (Fin m)))) :
    ∃ (H : SimpleGraph (Fin (m + (f.length - 1))))
      (ρ : Fin m → Fin (m + (f.length - 1)))
      (p : List (Fin (m + (f.length - 1))))
      (_ψ : H.lineGraph ≃g G.induce (K ∪ {x : V | x ∈ f})),
      IsBranchExtension Θ z z' H ρ p ∧ p.length = f.length + 1 := by
  have := Fintype.ofFinite V
  classical
  have hflen : 0 < f.length := List.length_pos_of_ne_nil hf.ne_nil
  let p₀ : List (Fin m ⊕ Fin (f.length - 1)) :=
    Sum.inl z :: (List.ofFn (fun i : Fin (f.length - 1) => Sum.inr i) ++ [Sum.inl z'])
  have hp₀def : p₀ = Sum.inl z ::
      (List.ofFn (fun i : Fin (f.length - 1) => Sum.inr i) ++ [Sum.inl z']) := rfl
  have hp₀len : p₀.length = f.length + 1 := thetaP_length m f.length z z' hflen
  have hp₀edgeLen : p₀.length - 1 = f.length := by omega
  have hp₀nd : p₀.Nodup := thetaP_nodup m f.length z z' hzz'
  let oldEmb : Fin m ↪ (Fin m ⊕ Fin (f.length - 1)) := Function.Embedding.inl
  let D : SimpleGraph (Fin m ⊕ Fin (f.length - 1)) :=
    Θ.map oldEmb ⊔ SimpleGraph.fromEdgeSet (trackEdges p₀)
  have htrackEdgeSet : (SimpleGraph.fromEdgeSet (trackEdges p₀)).edgeSet = trackEdges p₀ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (thetaTrackEdges_disjoint_diag p₀ hp₀nd)
  have hDedges : D.edgeSet =
      Sym2.map (@Sum.inl (Fin m) (Fin (f.length - 1))) '' Θ.edgeSet ∪ trackEdges p₀ := by
    simp only [D, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_map, htrackEdgeSet]
    rfl
  let psiD := lineGraph_iso_add_path_branch φ hznadj hf hfK hattach D p₀ hp₀def hp₀edgeLen
    hp₀nd hDedges
  let finEquiv : (Fin m ⊕ Fin (f.length - 1)) ≃ Fin (m + (f.length - 1)) := finSumFinEquiv
  let mapIso : D ≃g D.map finEquiv.toEmbedding := SimpleGraph.Iso.map finEquiv D
  exact ⟨D.map finEquiv.toEmbedding, fun c => finEquiv (Sum.inl c), p₀.map finEquiv,
    mapIso.lineGraph.symm.trans psiD,
    isBranchExtension_add_path_branch hflen D p₀ hp₀def hp₀len hp₀nd hDedges,
    by simp [hp₀len]⟩

end PaperLib.PerfectGraph
