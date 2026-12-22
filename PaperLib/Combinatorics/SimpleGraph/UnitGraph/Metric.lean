/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.UnitGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Data.ZMod.LocalStructure
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.QuotientRing

/-!
# Unit Graphs of Rings: Girth, Diameter, and Connectivity

This module builds on `PaperLib.Combinatorics.SimpleGraph.UnitGraph` to establish the girth
classification of unit graphs of arbitrary rings (Su–Zhou 2014) together with Chinese Remainder
connectivity and diameter bounds for `unitGraph (ZMod n)`:

1. **Girth classification**: for any ring `R`, `3 ≤ ENat.card Rˣ` (in particular
   `3 ≤ Nat.card Rˣ`) implies `¬ (unitGraph R).IsAcyclic` and
   `(unitGraph R).girth ∈ ({3, 4} : Set ℕ)`; `Nat.card Rˣ = 2` together with
   `¬ (unitGraph R).IsAcyclic` implies `(unitGraph R).girth ∈ ({4, 6} : Set ℕ)`. Includes the
   acyclic witness `unitGraph (ZMod 3)` (`Nat.card (ZMod 3)ˣ = 2`, `egirth = ⊤`, `girth = 0`)
   and exact girth formulas on `ZMod n`.
2. **Diameter and connectivity on `ZMod n` (`n ≥ 1`)**:
   `unitGraph (ZMod n)` is connected with `ediam ≤ 2` (`diam ≤ 2`) when `Odd n` and
   `ediam ≤ 3` (`diam ≤ 3`) when `Even n`, together with exact witnesses for `ZMod 6`
   (`ediam = 3`, `girth = 6`) and `ZMod 5` (`ediam = 2`, `girth = 3`).

## Main declarations

* `SimpleGraph.not_isAcyclic_unitGraph_of_three_le_encard_units`,
  `SimpleGraph.girth_unitGraph_mem_of_three_le_encard_units`,
  `SimpleGraph.not_isAcyclic_unitGraph_of_three_le_card_units`,
  `SimpleGraph.girth_unitGraph_mem_of_three_le_card_units`,
  `SimpleGraph.girth_unitGraph_mem_of_card_units_eq_two`, `SimpleGraph.card_units_zmod_three`,
  `SimpleGraph.isAcyclic_unitGraph_zmod_three`, `SimpleGraph.egirth_unitGraph_zmod_three`,
  `SimpleGraph.girth_unitGraph_zmod_three`, `SimpleGraph.girth_unitGraph_zmod_six_eq_six`,
  `SimpleGraph.girth_unitGraph_zmod_eq_four_of_even_of_four_le_totient`,
  `SimpleGraph.girth_unitGraph_zmod_eq_three_of_odd_of_three_lt`.
* `SimpleGraph.ediam_unitGraph_zmod_le_two_of_odd`,
  `SimpleGraph.connected_unitGraph_zmod_of_odd`, `SimpleGraph.diam_unitGraph_zmod_le_two_of_odd`,
  `SimpleGraph.ediam_unitGraph_zmod_le_three_of_even`,
  `SimpleGraph.connected_unitGraph_zmod_of_even`,
  `SimpleGraph.diam_unitGraph_zmod_le_three_of_even`, `SimpleGraph.ediam_unitGraph_zmod_six`,
  `SimpleGraph.ediam_unitGraph_zmod_five`, `SimpleGraph.girth_unitGraph_zmod_five`.

## References

* Rupali S. Jain, B. Surendranath Reddy, Wajid M. Shaikh, *Construction of Linear Codes from the
  Unit Graph $G(\mathbb{Z}_{n})$*, arXiv:2307.05169 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Girth Classification -/

section GirthClassification

private lemma isCycle_four_of_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    ∃ w : G.Walk a a, w.IsCycle ∧ w.length = 4 := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : d ≠ a := hda.ne
  refine ⟨w, { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }, rfl⟩
  · simp [w, hac, hac.symm, h2, hbd, h3, h4, h1.symm, h4.symm]
  · simp [w]
  · simp [w, hac.symm, h2, hbd, h3, h4, h1.symm]

private lemma isCycle_six_of_adj {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) :
    ∃ w : G.Walk a a, w.IsCycle ∧ w.length = 6 := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : d ≠ e := hde.ne
  have h5 : e ≠ f := hef.ne
  have h6 : f ≠ a := hfa.ne
  refine ⟨w, { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }, rfl⟩
  · simp [w, hac, had, hae, hae.symm, h2, hbd, hbe, hbf, h3, hce, hcf, h4, hdf, h5, h6, h1.symm,
      h6.symm]
  · simp [w]
  · simp [w, hac.symm, had.symm, hae.symm, h2, hbd, hbe, hbf, h3, hce, hcf, h4, hdf, h5, h6,
      h1.symm]

private lemma exists_mem_diff_pair_of_three_le_encard {α : Type*} (h3 : 3 ≤ ENat.card α)
    (a b : α) : ∃ u : α, u ≠ a ∧ u ≠ b := by
  classical
  by_contra hnone
  push Not at hnone
  have hinj : Function.Injective (fun u : α ↦ if u = a then false else true) := by
    intro x y hxy
    rcases eq_or_ne x a with hx | hx <;> rcases eq_or_ne y a with hy | hy
    · exact hx.trans hy.symm
    · dsimp only at hxy
      simp only [hx, hy, ↓reduceIte, Bool.false_eq_true] at hxy
    · dsimp only at hxy
      simp only [hx, hy, ↓reduceIte, Bool.true_eq_false] at hxy
    · exact (hnone x hx).trans (hnone y hy).symm
  have hle : ENat.card α ≤ ENat.card Bool := ENat.card_le_card_of_injective hinj
  have hbool : ENat.card Bool = 2 := by simp
  rw [hbool] at hle
  exact absurd (h3.trans hle) (by decide)

private lemma exists_cycle_le_four_of_three_le_encard_units {R : Type*} [Ring R]
    (h3 : 3 ≤ ENat.card Rˣ) :
    ∃ (a : R) (w : (unitGraph R).Walk a a), w.IsCycle ∧ w.length ≤ 4 := by
  have : Nontrivial R := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h1 : ENat.card Rˣ = 1 := by simp
    rw [h1] at h3
    exact absurd h3 (by decide)
  by_cases hchar2 : (1 : R) = -1
  · obtain ⟨u, hu1, -⟩ := exists_mem_diff_pair_of_three_le_encard h3 (1 : Rˣ) (1 : Rˣ)
    have hu_ne_zero : (u : R) ≠ 0 := fun h0 ↦
      zero_ne_one (α := R) (by simpa [h0] using u.mul_inv)
    have h2_eq0 : (2 : R) = 0 := by
      calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + -1 := by rw [← hchar2]
        _ = 0 := add_neg_cancel 1
    have h0_1u : (0 : R) ≠ 1 + (u : R) := fun h ↦ by
      have : (u : R) = -1 := eq_neg_of_add_eq_zero_right h.symm
      exact hu1 (Units.ext (this.trans hchar2.symm))
    have h1_u : (1 : R) ≠ (u : R) := fun h ↦ hu1 (Units.ext h.symm)
    have hadj01 : (unitGraph R).Adj 0 1 := ⟨zero_ne_one, by simp⟩
    have hadj12 : (unitGraph R).Adj 1 (1 + (u : R)) := by
      refine ⟨fun h ↦ hu_ne_zero (by simpa using h.symm), ?_⟩
      have heq : (1 : R) + (1 + (u : R)) = u := by
        calc (1 : R) + (1 + (u : R)) = (1 + 1) + u := by rw [add_assoc]
          _ = 2 + u := by rw [one_add_one_eq_two]
          _ = u := by rw [h2_eq0, zero_add]
      rw [heq]
      exact u.isUnit
    have hadj23 : (unitGraph R).Adj (1 + (u : R)) (u : R) := by
      refine ⟨fun h ↦ one_ne_zero (α := R) (by simp at h), ?_⟩
      have heq : (1 + (u : R)) + (u : R) = 1 := by
        calc (1 + (u : R)) + (u : R) = 1 + ((u : R) + (u : R)) := add_assoc _ _ _
          _ = 1 + 2 * (u : R) := by rw [← two_mul]
          _ = 1 := by rw [h2_eq0, zero_mul, add_zero]
      rw [heq]
      exact isUnit_one
    have hadj30 : (unitGraph R).Adj (u : R) 0 := ⟨hu_ne_zero, by simp⟩
    obtain ⟨w, hw, hlen⟩ := isCycle_four_of_adj h0_1u h1_u hadj01 hadj12 hadj23 hadj30
    exact ⟨0, w, hw, hlen.le⟩
  · obtain ⟨u, hu1, hun1⟩ := exists_mem_diff_pair_of_three_le_encard h3 (1 : Rˣ) (-1 : Rˣ)
    have hu_ne_zero : (u : R) ≠ 0 := fun h0 ↦
      zero_ne_one (α := R) (by simpa [h0] using u.mul_inv)
    have h1u_ne : (1 : R) ≠ (u : R) := fun h ↦ hu1 (Units.ext h.symm)
    by_cases h1u : IsUnit (1 + (u : R))
    · have hadj01 : (unitGraph R).Adj 0 1 := ⟨zero_ne_one, by simp⟩
      have hadj1u : (unitGraph R).Adj 1 (u : R) := ⟨h1u_ne, h1u⟩
      have hadju0 : (unitGraph R).Adj (u : R) 0 := ⟨hu_ne_zero, by simp⟩
      obtain ⟨w, hw, hlen⟩ := isCycle_three_of_adj hadj01 hadj1u hadju0
      exact ⟨0, w, hw, by omega⟩
    · have h0_m1u : (0 : R) ≠ -1 - (u : R) := fun h ↦ by
        have hu_eq : (u : R) = -1 := by
          calc (u : R) = 0 + (u : R) := (zero_add _).symm
            _ = (-1 - (u : R)) + (u : R) := by rw [h]
            _ = -1 := sub_add_cancel _ _
        exact hun1 (Units.ext hu_eq)
      have h1_m1u : (1 : R) ≠ -1 - (u : R) := fun h ↦ by
        have heq : 1 + (u : R) = -1 := by
          calc 1 + (u : R) = (-1 - (u : R)) + (u : R) := by rw [← h]
            _ = -1 := sub_add_cancel _ _
        exact h1u (heq ▸ isUnit_one.neg)
      have hm1u_u : (-1 - (u : R)) ≠ (u : R) := fun h ↦ by
        have h0 : 1 + (u : R) + (u : R) = 0 := by
          calc 1 + (u : R) + (u : R) = 1 + (-1 - (u : R)) + (u : R) := by rw [h]
            _ = 0 := by abel
        have heq : 1 + (u : R) = -(u : R) := eq_neg_of_add_eq_zero_left h0
        exact h1u (heq ▸ u.isUnit.neg)
      have hadj01 : (unitGraph R).Adj 0 1 := ⟨zero_ne_one, by simp⟩
      have hadj12 : (unitGraph R).Adj 1 (-1 - (u : R)) := by
        refine ⟨h1_m1u, ?_⟩
        rw [show (1 : R) + (-1 - (u : R)) = -(u : R) by abel]
        exact u.isUnit.neg
      have hadj23 : (unitGraph R).Adj (-1 - (u : R)) (u : R) := by
        refine ⟨hm1u_u, ?_⟩
        rw [sub_add_cancel]
        exact isUnit_one.neg
      have hadj30 : (unitGraph R).Adj (u : R) 0 := ⟨hu_ne_zero, by simp⟩
      obtain ⟨w, hw, hlen⟩ := isCycle_four_of_adj h0_m1u h1u_ne hadj01 hadj12 hadj23 hadj30
      exact ⟨0, w, hw, hlen.le⟩

/-- Any ring `R` with at least three units (`3 ≤ ENat.card Rˣ`) has a cycle in `unitGraph R`. -/
theorem not_isAcyclic_unitGraph_of_three_le_encard_units {R : Type*} [Ring R]
    (h3 : 3 ≤ ENat.card Rˣ) : ¬ (unitGraph R).IsAcyclic := by
  obtain ⟨a, w, hw, -⟩ := exists_cycle_le_four_of_three_le_encard_units h3
  exact fun hacyc ↦ hacyc w hw

/-- Any ring `R` with at least three units (`3 ≤ ENat.card Rˣ`) satisfies
`(unitGraph R).girth ∈ ({3, 4} : Set ℕ)`. -/
theorem girth_unitGraph_mem_of_three_le_encard_units {R : Type*} [Ring R]
    (h3 : 3 ≤ ENat.card Rˣ) : (unitGraph R).girth ∈ ({3, 4} : Set ℕ) := by
  obtain ⟨a, w, hw, hlen⟩ := exists_cycle_le_four_of_three_le_encard_units h3
  have hge3 : 3 ≤ (unitGraph R).girth :=
    three_le_girth (not_isAcyclic_unitGraph_of_three_le_encard_units h3)
  have hle4 : (unitGraph R).girth ≤ 4 := hw.girth_le_length.trans hlen
  have hcases : (unitGraph R).girth = 3 ∨ (unitGraph R).girth = 4 := by omega
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcases

/-- Any ring `R` with finite unit group of cardinality at least `3` (`3 ≤ Nat.card Rˣ`) has a
cycle in `unitGraph R`. -/
theorem not_isAcyclic_unitGraph_of_three_le_card_units {R : Type*} [Ring R]
    (h3 : 3 ≤ Nat.card Rˣ) : ¬ (unitGraph R).IsAcyclic := by
  have hfin : Finite Rˣ := Nat.finite_of_card_ne_zero (by omega)
  have he : (3 : ℕ∞) ≤ ENat.card Rˣ := by
    rw [ENat.card_eq_coe_natCard Rˣ]
    exact Nat.cast_le.mpr h3
  exact not_isAcyclic_unitGraph_of_three_le_encard_units he

/-- Any ring `R` with finite unit group of cardinality at least `3` (`3 ≤ Nat.card Rˣ`) satisfies
`(unitGraph R).girth ∈ ({3, 4} : Set ℕ)`. -/
theorem girth_unitGraph_mem_of_three_le_card_units {R : Type*} [Ring R]
    (h3 : 3 ≤ Nat.card Rˣ) : (unitGraph R).girth ∈ ({3, 4} : Set ℕ) := by
  have hfin : Finite Rˣ := Nat.finite_of_card_ne_zero (by omega)
  have he : (3 : ℕ∞) ≤ ENat.card Rˣ := by
    rw [ENat.card_eq_coe_natCard Rˣ]
    exact Nat.cast_le.mpr h3
  exact girth_unitGraph_mem_of_three_le_encard_units he

private lemma isUnit_val_eq_or_of_card_units_eq_two {R : Type*} [Ring R]
    (h2 : Nat.card Rˣ = 2) {a b : Rˣ} (hab : a ≠ b) (x : R) (hx : IsUnit x) :
    x = a ∨ x = b := by
  classical
  have hfin : Finite Rˣ := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype Rˣ := Fintype.ofFinite Rˣ
  have hcard : Fintype.card Rˣ = 2 := by simpa [Nat.card_eq_fintype_card] using h2
  have huniv : ({a, b} : Finset Rˣ) = Finset.univ :=
    Finset.eq_univ_of_card {a, b} (by rw [Finset.card_pair hab, hcard])
  have hxmem : hx.unit ∈ ({a, b} : Finset Rˣ) := by rw [huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
  rcases hxmem with h | h
  · left; exact congrArg Units.val h
  · right; exact congrArg Units.val h

private lemma cycle_length_ne_three_of_card_units_eq_two {R : Type*} [Ring R]
    (h2 : Nat.card Rˣ = 2) {a : R} (w : (unitGraph R).Walk a a) :
    w.length ≠ 3 := by
  intro hlen3
  let v₀ := w.getVert 0
  let v₁ := w.getVert 1
  let v₂ := w.getVert 2
  have h01 : (unitGraph R).Adj v₀ v₁ := w.adj_getVert_succ (by omega)
  have h12 : (unitGraph R).Adj v₁ v₂ := w.adj_getVert_succ (by omega)
  have h20 : (unitGraph R).Adj v₂ v₀ := by
    have h23 := w.adj_getVert_succ (by omega : 2 < w.length)
    have h3 : w.getVert (2 + 1) = v₀ := by
      calc w.getVert (2 + 1) = w.getVert w.length := by rw [hlen3]
        _ = a := Walk.getVert_length w
        _ = w.getVert 0 := (Walk.getVert_zero w).symm
    rwa [h3] at h23
  have hv02 : v₀ ≠ v₂ := h20.ne.symm
  have hv10 : v₁ ≠ v₀ := h01.ne.symm
  have hv21 : v₂ ≠ v₁ := h12.ne.symm
  have hne01 : v₀ + v₁ ≠ v₁ + v₂ := fun h ↦ by
    have heq : v₀ + v₁ = v₂ + v₁ := by simpa [add_comm v₁ v₂] using h
    exact hv02 (add_right_cancel heq)
  have hu01 : IsUnit (v₀ + v₁) := h01.2
  have hu12 : IsUnit (v₁ + v₂) := h12.2
  have hu20 : IsUnit (v₂ + v₀) := h20.2
  have hunit_ne : hu01.unit ≠ hu12.unit := fun h ↦ hne01 (congrArg Units.val h)
  rcases isUnit_val_eq_or_of_card_units_eq_two h2 hunit_ne (v₂ + v₀) hu20 with h | h
  · have heq : v₂ + v₀ = v₁ + v₀ := by simpa [add_comm v₀ v₁] using h
    exact hv21 (add_right_cancel heq)
  · have heq' : v₀ + v₂ = v₁ + v₂ := by simpa [add_comm v₂ v₀] using h
    exact hv10 (add_right_cancel heq').symm

private lemma cycle_even_length_of_card_units_eq_two_of_one_ne_neg_one {R : Type*} [Ring R]
    (h2 : Nat.card Rˣ = 2) (h1n1 : (1 : R) ≠ -1) {a : R} {w : (unitGraph R).Walk a a}
    (hw : w.IsCycle) : Even w.length := by
  have hun : (1 : Rˣ) ≠ -1 := fun h ↦ h1n1 (congrArg Units.val h)
  have hstep : ∀ i, i < w.length →
      w.getVert i + w.getVert (i + 1) = 1 ∨ w.getVert i + w.getVert (i + 1) = -1 := fun i hi ↦
    isUnit_val_eq_or_of_card_units_eq_two h2 hun _ (w.adj_getVert_succ hi).2
  have hdiff : ∀ i, i + 1 < w.length →
      w.getVert i + w.getVert (i + 1) ≠ w.getVert (i + 1) + w.getVert (i + 2) := by
    intro i hi h
    have hne : w.getVert i ≠ w.getVert (i + 2) := by
      simpa using hw.getVert_sub_one_ne_getVert_add_one (by omega : i + 1 ≤ w.length)
    have heq : w.getVert i + w.getVert (i + 1) = w.getVert (i + 2) + w.getVert (i + 1) := by
      simpa [add_comm (w.getVert (i + 1)) (w.getVert (i + 2))] using h
    exact hne (add_right_cancel heq)
  have hparity : ∀ i, i < w.length →
      (Even i → w.getVert i + w.getVert (i + 1) = w.getVert 0 + w.getVert 1) ∧
      (Odd i → w.getVert i + w.getVert (i + 1) = -(w.getVert 0 + w.getVert 1)) := by
    intro i hi
    induction i with
    | zero => refine ⟨fun _ ↦ rfl, fun hodd ↦ absurd hodd (by decide)⟩
    | succ k ih =>
      obtain ⟨ihe, iho⟩ := ih (by omega)
      have hne := hdiff k hi
      have hk1 := hstep (k + 1) hi
      have h0 := hstep 0 (lt_of_lt_of_le (by decide) hw.three_le_length)
      constructor
      · intro hev
        have hodd : Odd k := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hev
        have ihk := iho hodd
        rcases h0 with h01 | h01 <;> rcases hk1 with hk1_1 | hk1_1
        · rw [hk1_1, h01]
        · exfalso; rw [h01] at ihk; rw [ihk, hk1_1] at hne; exact hne rfl
        · exfalso; rw [h01, neg_neg] at ihk; rw [ihk, hk1_1] at hne; exact hne rfl
        · rw [hk1_1, h01]
      · intro hodd
        have hev : Even k := by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at hodd
        have ihk := ihe hev
        rcases h0 with h01 | h01 <;> rcases hk1 with hk1_1 | hk1_1
        · exfalso; rw [h01] at ihk; rw [ihk, hk1_1] at hne; exact hne rfl
        · rw [hk1_1, h01]
        · rw [hk1_1, h01, neg_neg]
        · exfalso; rw [h01] at ihk; rw [ihk, hk1_1] at hne; exact hne rfl
  by_contra hnot_even
  have hodd : Odd w.length := Nat.not_even_iff_odd.mp hnot_even
  have hlen3 := hw.three_le_length
  have heven_pred : Even (w.length - 1) := by
    obtain ⟨m, hm⟩ := hodd
    have hlen_sub : w.length - 1 = 2 * m := by rw [hm]; omega
    exact ⟨m, by rw [hlen_sub, two_mul]⟩
  have hlast := (hparity (w.length - 1) (by omega)).1 heven_pred
  have hw0 : w.getVert (w.length - 1 + 1) = w.getVert 0 := by
    rw [show w.length - 1 + 1 = w.length by omega, Walk.getVert_length, Walk.getVert_zero]
  have hne_end : w.getVert (w.length - 1) ≠ w.getVert 1 := by
    intro h
    have := hw.getVert_injOn' (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h
    omega
  rw [hw0] at hlast
  have heq : w.getVert (w.length - 1) + w.getVert 0 = w.getVert 1 + w.getVert 0 := by
    calc w.getVert (w.length - 1) + w.getVert 0 = w.getVert 0 + w.getVert 1 := hlast
      _ = w.getVert 1 + w.getVert 0 := add_comm _ _
  exact hne_end (add_right_cancel heq)

private lemma three_le_totient_of_five_or_seven_le {k : ℕ} (hk : k = 5 ∨ 7 ≤ k) :
    3 ≤ k.totient := by
  have hk_gt : 3 ≤ k := by omega
  have hc1 : k.Coprime 1 := Nat.coprime_one_right k
  have hckm1 : k.Coprime (k - 1) := by
    rw [Nat.coprime_comm, ← Nat.coprime_sub_self_right (by omega : k - 1 ≤ k),
      show k - (k - 1) = 1 by omega]
    exact Nat.coprime_one_right _
  have exists_three : ∃ a b c : ℕ, a < k ∧ b < k ∧ c < k ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ k.Coprime a ∧ k.Coprime b ∧ k.Coprime c := by
    rcases hk with rfl | hk7
    · exact ⟨1, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide⟩
    · by_cases hodd : Odd k
      · have hc2 : k.Coprime 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr
            (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hodd))).symm
        exact ⟨1, 2, k - 1, by omega, by omega, by omega, by omega, by omega, by omega,
          hc1, hc2, hckm1⟩
      · have hev : Even k := by by_contra hne; exact hodd (Nat.not_even_iff_odd.mp hne)
        obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hev
        by_cases h2m : Even m
        · have hm2 : 2 ≤ m := by omega
          have hm1_odd : Odd (m - 1) := by obtain ⟨t, ht⟩ := h2m; exact ⟨t - 1, by omega⟩
          have hc_mid : (2 * m).Coprime (m - 1) := by
            have hc2 : (2 : ℕ).Coprime (m - 1) :=
              Nat.prime_two.coprime_iff_not_dvd.mpr
                (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hm1_odd))
            have hcm : m.Coprime (m - 1) := by
              rw [Nat.coprime_comm, ← Nat.coprime_sub_self_right (by omega : m - 1 ≤ m),
                show m - (m - 1) = 1 by omega]
              exact Nat.coprime_one_right _
            exact hc2.mul_left hcm
          exact ⟨1, m - 1, 2 * m - 1, by omega, by omega, by omega, by omega, by omega, by omega,
            hc1, hc_mid, hckm1⟩
        · have hm_odd : Odd m := Nat.not_even_iff_odd.mp h2m
          have hm5 : 5 ≤ m := by obtain ⟨t, ht⟩ := hm_odd; omega
          have hodd2 : Odd (m - 2) := by obtain ⟨t, ht⟩ := hm_odd; exact ⟨t - 1, by omega⟩
          have hc2 : (2 : ℕ).Coprime (m - 2) :=
            Nat.prime_two.coprime_iff_not_dvd.mpr
              (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hodd2))
          have hcm : m.Coprime (m - 2) := by
            rw [Nat.coprime_comm, ← Nat.coprime_sub_self_right (by omega : m - 2 ≤ m),
              show m - (m - 2) = 2 by omega, Nat.coprime_comm]
            exact hc2
          exact ⟨1, m - 2, 2 * m - 1, by omega, by omega, by omega, by omega, by omega, by omega,
            hc1, hc2.mul_left hcm, hckm1⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hca, hcb, hcc⟩ := exists_three
  have hsub : ({a, b, c} : Finset ℕ) ⊆ (Finset.range k).filter k.Coprime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hca⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hcb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcc⟩
  calc
    3 = ({a, b, c} : Finset ℕ).card := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    _ ≤ ((Finset.range k).filter k.Coprime).card := Finset.card_le_card hsub
    _ = k.totient := (Nat.totient_eq_card_coprime k).symm

private lemma totient_le_card_units_of_ringChar {R : Type*} [Ring R] [Nontrivial R]
    (hc_pos : 0 < ringChar R) (hfin : Finite Rˣ) :
    (ringChar R).totient ≤ Nat.card Rˣ := by
  classical
  have : Fintype Rˣ := Fintype.ofFinite Rˣ
  let c := ringChar R
  have hc0 : c ≠ 0 := hc_pos.ne'
  have : NeZero c := ⟨hc0⟩
  have hinj : ∀ a b : ℕ, a < c → b < c → (a : R) = (b : R) → a = b := by
    intro a b ha hb heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub0 : ((b - a : ℕ) : R) = 0 := by rw [Nat.cast_sub hlt.le, heq, sub_self]
      have hdvd : c ∣ b - a := (ringChar.spec R (b - a)).mp hsub0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hsub0 : ((a - b : ℕ) : R) = 0 := by rw [Nat.cast_sub hlt.le, heq, sub_self]
      have hdvd : c ∣ a - b := (ringChar.spec R (a - b)).mp hsub0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hc1 : c ≠ 1 := by
    intro h1
    have hchar1 : ((1 : ℕ) : R) = 0 := (ringChar.spec R 1).mpr (by rw [← h1])
    rw [Nat.cast_one] at hchar1
    exact one_ne_zero hchar1
  have hc2 : 2 ≤ c := by omega
  have hunit : ∀ a : ℕ, c.Coprime a → IsUnit (a : R) := by
    intro a hca
    have hu : IsUnit ((a : ZMod c)) := (ZMod.isUnit_iff_coprime a c).mpr hca.symm
    let b := ((hu.unit⁻¹ : (ZMod c)ˣ) : ZMod c).val
    have hmul : ((a * b : ℕ) : ZMod c) = 1 := by
      have hmul' : (a : ZMod c) * ((hu.unit⁻¹ : (ZMod c)ˣ) : ZMod c) = 1 := hu.unit.mul_inv
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hmul'
    have h1_mod : a * b ≡ 1 [MOD c] := by
      have h := ZMod.natCast_eq_natCast_iff (a * b) 1 c
      exact h.mp (by simpa using hmul)
    have h1_mod' : 1 ≡ a * b [MOD c] := h1_mod.symm
    have h1_le_ab : 1 ≤ a * b := by
      by_contra hlt
      have hab0 : a * b = 0 := by omega
      rw [hab0] at h1_mod
      have hc_dvd : c ∣ 1 := Nat.modEq_zero_iff_dvd.mp h1_mod.symm
      have := Nat.le_of_dvd (by decide) hc_dvd
      omega
    have hdvd1 : c ∣ a * b - 1 := (Nat.modEq_iff_dvd' h1_le_ab).mp h1_mod'
    obtain ⟨q, hq⟩ := hdvd1
    have hq_eq : (a : R) * (b : R) = 1 := by
      have hnat : a * b = 1 + c * q := by omega
      have := congrArg (Nat.cast : ℕ → R) hnat
      push_cast at this
      have hc_zero : (c : R) = 0 := (ringChar.spec R c).mpr dvd_rfl
      rw [hc_zero, zero_mul, add_zero] at this
      exact this
    have hq_eq' : (b : R) * (a : R) = 1 := by
      rwa [show (b : R) * (a : R) = (a : R) * (b : R) by
        rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm]]
    exact ⟨⟨(a : R), (b : R), hq_eq, hq_eq'⟩, rfl⟩
  let s := (Finset.range c).filter c.Coprime
  let f : s → Rˣ := fun x ↦ (hunit x.val (Finset.mem_filter.mp x.property).2).unit
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (hinj x.val y.val
      (Finset.mem_range.mp (Finset.mem_filter.mp x.property).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp y.property).1) (congrArg Units.val hxy))
  calc
    c.totient = s.card := Nat.totient_eq_card_coprime c
    _ = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card Rˣ := Fintype.card_le_of_injective f hf_inj
    _ = Nat.card Rˣ := (Nat.card_eq_fintype_card).symm

private lemma girth_unitGraph_eq_four_of_card_units_eq_two_of_char_two {R : Type*} [Ring R]
    (h2 : Nat.card Rˣ = 2) (hchar2 : (1 : R) = -1) {a : R} {w : (unitGraph R).Walk a a}
    (hw : w.IsCycle) (hlen4 : 4 ≤ w.length) (hcyc : ¬ (unitGraph R).IsAcyclic) :
    (unitGraph R).girth = 4 := by
  have h2_eq0 : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + -1 := by rw [← hchar2]
      _ = 0 := add_neg_cancel 1
  let v₀ := w.getVert 0
  let v₁ := w.getVert 1
  let v₂ := w.getVert 2
  let v₃ := w.getVert 3
  have hv02 : v₀ ≠ v₂ := fun h ↦ by
    have := hw.getVert_injOn' (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h
    omega
  have hv13 : v₁ ≠ v₃ := fun h ↦ by
    have := hw.getVert_injOn' (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h
    omega
  have hv30 : v₃ ≠ v₀ := fun h ↦ by
    have := hw.getVert_injOn' (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h
    omega
  have h01 : (unitGraph R).Adj v₀ v₁ := w.adj_getVert_succ (by omega)
  have h12 : (unitGraph R).Adj v₁ v₂ := w.adj_getVert_succ (by omega)
  have h23 : (unitGraph R).Adj v₂ v₃ := w.adj_getVert_succ (by omega)
  have hs01 : v₀ + v₁ ≠ v₁ + v₂ := fun h ↦ by
    have heq : v₀ + v₁ = v₂ + v₁ := by simpa [add_comm v₁ v₂] using h
    exact hv02 (add_right_cancel heq)
  have hs12 : v₁ + v₂ ≠ v₂ + v₃ := fun h ↦ by
    have heq : v₁ + v₂ = v₃ + v₂ := by simpa [add_comm v₂ v₃] using h
    exact hv13 (add_right_cancel heq)
  have hs02_eq : v₀ + v₁ = v₂ + v₃ := by
    have hne_u : h01.2.unit ≠ h12.2.unit := fun h ↦ hs01 (congrArg Units.val h)
    rcases isUnit_val_eq_or_of_card_units_eq_two h2 hne_u (v₂ + v₃) h23.2 with h | h
    · exact h.symm
    · exact absurd h.symm hs12
  have h30_sum : v₃ + v₀ = v₁ + v₂ := by
    have hsum_all : (v₀ + v₁) + (v₁ + v₂) + (v₂ + v₃) =
        (v₃ + v₀) + (2 * v₁ + 2 * v₂) := by rw [two_mul, two_mul]; abel
    have h2v : ∀ z : R, 2 * z = 0 := fun z ↦ by rw [h2_eq0, zero_mul]
    rw [h2v v₁, h2v v₂, add_zero, add_zero, ← hs02_eq] at hsum_all
    have hadd2 : (v₀ + v₁) + (v₁ + v₂) + (v₀ + v₁) = (v₁ + v₂) + 2 * (v₀ + v₁) := by
      rw [two_mul]; abel
    rw [hadd2, h2v (v₀ + v₁), add_zero] at hsum_all
    exact hsum_all.symm
  have h30 : (unitGraph R).Adj v₃ v₀ := ⟨hv30, h30_sum ▸ h12.2⟩
  obtain ⟨c, hc, hclen⟩ := isCycle_four_of_adj hv02 hv13 h01 h12 h23 h30
  have hgirth4 : (unitGraph R).girth ≤ 4 := hc.girth_le_length.trans hclen.le
  have hgirth_ne3 : (unitGraph R).girth ≠ 3 := fun hg3 ↦ by
    obtain ⟨b, wb, hwb, hwblen⟩ := exists_girth_eq_length.mpr hcyc
    exact cycle_length_ne_three_of_card_units_eq_two h2 wb (hwblen.symm.trans hg3)
  have hgirth_ge3 : 3 ≤ (unitGraph R).girth := three_le_girth hcyc
  omega

private lemma cycle_vert_formula_of_card_units_eq_two {R : Type*} [Ring R]
    (h2 : Nat.card Rˣ = 2) (hchar2 : (1 : R) ≠ -1) {a : R} {w : (unitGraph R).Walk a a}
    (hw : w.IsCycle) :
    let ε := w.getVert 0 + w.getVert 1
    (∀ k, k ≤ w.length →
      (Even k → w.getVert k = w.getVert 0 - (k : R) * ε) ∧
      (Odd k → w.getVert k = (k : R) * ε - w.getVert 0)) := by
  intro ε
  have hlen4 : 4 ≤ w.length := by
    have := hw.three_le_length
    have := cycle_length_ne_three_of_card_units_eq_two h2 w
    omega
  have hun : (1 : Rˣ) ≠ -1 := fun h ↦ hchar2 (congrArg Units.val h)
  have hstep : ∀ i, i < w.length →
      w.getVert i + w.getVert (i + 1) = 1 ∨ w.getVert i + w.getVert (i + 1) = -1 := fun i hi ↦
    isUnit_val_eq_or_of_card_units_eq_two h2 hun _ (w.adj_getVert_succ hi).2
  have hε_cases : ε = 1 ∨ ε = -1 := hstep 0 (by omega)
  have hdiff : ∀ i, i + 1 < w.length →
      w.getVert i + w.getVert (i + 1) ≠ w.getVert (i + 1) + w.getVert (i + 2) := by
    intro i hi h
    have hne : w.getVert i ≠ w.getVert (i + 2) := by
      simpa using hw.getVert_sub_one_ne_getVert_add_one (by omega : i + 1 ≤ w.length)
    have heq : w.getVert i + w.getVert (i + 1) = w.getVert (i + 2) + w.getVert (i + 1) := by
      simpa [add_comm (w.getVert (i + 1)) (w.getVert (i + 2))] using h
    exact hne (add_right_cancel heq)
  have hsum_alt : ∀ i, i < w.length →
      w.getVert i + w.getVert (i + 1) = if Even i then ε else -ε := by
    intro i hi
    induction i with
    | zero => simp [ε]
    | succ k ih =>
      have hne := hdiff k hi
      have hk1 := hstep (k + 1) hi
      rw [ih (by omega)] at hne
      by_cases hev : Even k
      · have hodd_s : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
        simp only [hev, ↓reduceIte] at hne
        simp only [hodd_s, ↓reduceIte]
        rcases hε_cases with hε1 | hε1 <;> rcases hk1 with hk1_1 | hk1_1
        · exact absurd (hε1.trans hk1_1.symm) hne
        · rw [hk1_1, hε1]
        · rw [hk1_1, hε1, neg_neg]
        · exact absurd (hε1.trans hk1_1.symm) hne
      · have hev_s : Even (k + 1) := Nat.even_add_one.mpr hev
        simp only [hev, ↓reduceIte] at hne
        simp only [hev_s, ↓reduceIte]
        rcases hε_cases with hε1 | hε1 <;> rcases hk1 with hk1_1 | hk1_1
        · rw [hk1_1, hε1]
        · exact absurd (by rw [hε1, hk1_1]) hne
        · exact absurd (by rw [hε1, neg_neg, hk1_1]) hne
        · rw [hk1_1, hε1]
  intro k hk
  induction k with
  | zero => refine ⟨fun _ ↦ by simp, fun hodd ↦ absurd hodd (by decide)⟩
  | succ m ih =>
    obtain ⟨ihe, iho⟩ := ih (by omega)
    have hsm := hsum_alt m (by omega)
    constructor
    · intro hev_s
      have hodd_m : Odd m := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hev_s
      have hev_m : ¬ Even m := Nat.not_even_iff_odd.mpr hodd_m
      simp only [hev_m, ↓reduceIte] at hsm
      have hvm := iho hodd_m
      have hadd : w.getVert (m + 1) = -ε - w.getVert m := eq_sub_of_add_eq' hsm
      rw [hadd, hvm]; push_cast; rw [add_mul, one_mul]; abel
    · intro hodd_s
      have hev_m : Even m := by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at hodd_s
      simp only [hev_m, ↓reduceIte] at hsm
      have hvm := ihe hev_m
      have hadd : w.getVert (m + 1) = ε - w.getVert m := eq_sub_of_add_eq' hsm
      rw [hadd, hvm]; push_cast; rw [add_mul, one_mul]; abel

private lemma girth_le_six_of_walk_ringChar {R : Type*} [Ring R]
    {a : R} {w : (unitGraph R).Walk a a} (hw : w.IsCycle)
    (hvert : ∀ k, k ≤ w.length →
      Odd k → w.getVert k = (k : R) * (w.getVert 0 + w.getVert 1) - w.getVert 0)
    (hc_dvd : ringChar R ∣ w.length) (hc_cases : ringChar R = 3 ∨ ringChar R = 4 ∨ ringChar R = 6)
    (heven_len : Even w.length) :
    (unitGraph R).girth ≤ 6 := by
  let ε := w.getVert 0 + w.getVert 1
  have hlen_pos : 0 < w.length := by have := hw.three_le_length; omega
  have hε_unit : IsUnit ε := (w.adj_getVert_succ hlen_pos).2
  rcases hc_cases with hc3 | hc4 | hc6
  · have h6_dvd : 6 ∣ w.length := by
      obtain ⟨t, ht⟩ := heven_len
      have h3_dvd : 3 ∣ 2 * t := by rw [← hc3]; simpa [ht, two_mul] using hc_dvd
      have h3t : 3 ∣ t := (Nat.prime_three.dvd_mul.mp h3_dvd).resolve_left (by decide)
      obtain ⟨q, hq⟩ := h3t
      exact ⟨q, by omega⟩
    have hw6 : 6 ≤ w.length := Nat.le_of_dvd hlen_pos h6_dvd
    have hv5 := hvert 5 (by omega) (by decide)
    have h30 : ((3 : ℕ) : R) = 0 := (ringChar.spec R 3).mpr (by rw [← hc3])
    have h5_eq : ((5 : ℕ) : R) = -1 := by
      have h30' : (3 : R) = 0 := by simpa using h30
      push_cast
      calc (5 : R) = (3 : R) + (3 : R) - 1 := by norm_num
        _ = -1 := by rw [h30', add_zero, zero_sub]
    have h50_sum : w.getVert 5 + w.getVert 0 = -ε := by
      rw [hv5, h5_eq, neg_one_mul, sub_add_cancel]
    have h_inj := hw.getVert_injOn'
    have hne : ∀ i j, i < 6 → j < 6 → i ≠ j → w.getVert i ≠ w.getVert j :=
      fun i j hi hj hij heq ↦
        hij (h_inj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) heq)
    obtain ⟨c6, hc6, hc6_len⟩ := isCycle_six_of_adj
      (hne 0 2 (by omega) (by omega) (by decide))
      (hne 0 3 (by omega) (by omega) (by decide))
      (hne 0 4 (by omega) (by omega) (by decide))
      (hne 1 3 (by omega) (by omega) (by decide))
      (hne 1 4 (by omega) (by omega) (by decide))
      (hne 1 5 (by omega) (by omega) (by decide))
      (hne 2 4 (by omega) (by omega) (by decide))
      (hne 2 5 (by omega) (by omega) (by decide))
      (hne 3 5 (by omega) (by omega) (by decide))
      (w.adj_getVert_succ (by omega)) (w.adj_getVert_succ (by omega))
      (w.adj_getVert_succ (by omega)) (w.adj_getVert_succ (by omega))
      (w.adj_getVert_succ (by omega))
      ⟨hne 5 0 (by omega) (by omega) (by decide), h50_sum ▸ hε_unit.neg⟩
    exact hc6.girth_le_length.trans hc6_len.le
  · have hw4 : 4 ≤ w.length := Nat.le_of_dvd hlen_pos (hc4 ▸ hc_dvd)
    have h40 : ((4 : ℕ) : R) = 0 := (ringChar.spec R 4).mpr (by rw [← hc4])
    have hv3 := hvert 3 (by omega) (by decide)
    have h3_eq : ((3 : ℕ) : R) = -1 := by
      have h40' : (4 : R) = 0 := by simpa using h40
      push_cast
      calc (3 : R) = (4 : R) - 1 := by norm_num
        _ = -1 := by rw [h40', zero_sub]
    have h30_sum : w.getVert 3 + w.getVert 0 = -ε := by
      rw [hv3, h3_eq, neg_one_mul, sub_add_cancel]
    have h_inj := hw.getVert_injOn'
    have hne : ∀ i j, i < 4 → j < 4 → i ≠ j → w.getVert i ≠ w.getVert j :=
      fun i j hi hj hij heq ↦
        hij (h_inj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) heq)
    obtain ⟨c4, hc4', hc4_len⟩ := isCycle_four_of_adj
      (hne 0 2 (by omega) (by omega) (by decide))
      (hne 1 3 (by omega) (by omega) (by decide))
      (w.adj_getVert_succ (by omega)) (w.adj_getVert_succ (by omega))
      (w.adj_getVert_succ (by omega))
      ⟨hne 3 0 (by omega) (by omega) (by decide), h30_sum ▸ hε_unit.neg⟩
    exact (hc4'.girth_le_length.trans hc4_len.le).trans (by omega)
  · have hw6 : 6 ≤ w.length := Nat.le_of_dvd hlen_pos (hc6 ▸ hc_dvd)
    have h60 : ((6 : ℕ) : R) = 0 := (ringChar.spec R 6).mpr (by rw [← hc6])
    have hv5 := hvert 5 (by omega) (by decide)
    have h5_eq : ((5 : ℕ) : R) = -1 := by
      have h60' : (6 : R) = 0 := by simpa using h60
      push_cast
      calc (5 : R) = (6 : R) - 1 := by norm_num
        _ = -1 := by rw [h60', zero_sub]
    have h50_sum : w.getVert 5 + w.getVert 0 = -ε := by
      rw [hv5, h5_eq, neg_one_mul, sub_add_cancel]
    have h_inj := hw.getVert_injOn'
    have hne : ∀ i j, i < 6 → j < 6 → i ≠ j → w.getVert i ≠ w.getVert j :=
      fun i j hi hj hij heq ↦
        hij (h_inj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) heq)
    obtain ⟨c6, hc6', hc6_len⟩ := isCycle_six_of_adj
      (hne 0 2 (by omega) (by omega) (by decide))
      (hne 0 3 (by omega) (by omega) (by decide))
      (hne 0 4 (by omega) (by omega) (by decide))
      (hne 1 3 (by omega) (by omega) (by decide))
      (hne 1 4 (by omega) (by omega) (by decide))
      (hne 1 5 (by omega) (by omega) (by decide))
      (hne 2 4 (by omega) (by omega) (by decide))
      (hne 2 5 (by omega) (by omega) (by decide))
      (hne 3 5 (by omega) (by omega) (by decide))
      (w.adj_getVert_succ (by omega)) (w.adj_getVert_succ (by omega))
      (w.adj_getVert_succ (by omega)) (w.adj_getVert_succ (by omega))
      (w.adj_getVert_succ (by omega))
      ⟨hne 5 0 (by omega) (by omega) (by decide), h50_sum ▸ hε_unit.neg⟩
    exact hc6'.girth_le_length.trans hc6_len.le

/-- For any ring `R` with `Nat.card Rˣ = 2` such that `unitGraph R` is not acyclic,
`(unitGraph R).girth ∈ ({4, 6} : Set ℕ)`. -/
theorem girth_unitGraph_mem_of_card_units_eq_two {R : Type*} [Ring R]
    (h2 : Nat.card Rˣ = 2) (hcyc : ¬ (unitGraph R).IsAcyclic) :
    (unitGraph R).girth ∈ ({4, 6} : Set ℕ) := by
  have hfin : Finite Rˣ := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial R := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h1 : Nat.card Rˣ = 1 := Nat.card_unique
    omega
  obtain ⟨a, w, hw⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc
  have hlen3_ne : w.length ≠ 3 := cycle_length_ne_three_of_card_units_eq_two h2 w
  have hlen4 : 4 ≤ w.length := by have := hw.three_le_length; omega
  by_cases hchar2 : (1 : R) = -1
  · simp [girth_unitGraph_eq_four_of_card_units_eq_two_of_char_two h2 hchar2 hw hlen4 hcyc]
  · have hε_unit : IsUnit (w.getVert 0 + w.getVert 1) :=
      (w.adj_getVert_succ (by omega : 0 < w.length)).2
    have hvert := cycle_vert_formula_of_card_units_eq_two h2 hchar2 hw
    have heven_len : Even w.length :=
      cycle_even_length_of_card_units_eq_two_of_one_ne_neg_one h2 hchar2 hw
    have hw_end := (hvert w.length le_rfl).1 heven_len
    rw [Walk.getVert_length, Walk.getVert_zero] at hw_end
    have hlen_mul_ε : (w.length : R) * (w.getVert 0 + w.getVert 1) = 0 := by
      have := congrArg (w.getVert 0 - ·) hw_end
      simpa using this.symm
    have hlen_zero : (w.length : R) = 0 := by
      have := congrArg (· * (hε_unit.unit⁻¹ : Rˣ).val) hlen_mul_ε
      simpa [mul_assoc, hε_unit.unit.mul_inv] using this
    let c := ringChar R
    have hc_dvd : c ∣ w.length := (ringChar.spec R w.length).mp hlen_zero
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, zero_dvd_iff] at hc_dvd
      omega
    have hctot : c.totient ≤ 2 := h2 ▸ totient_le_card_units_of_ringChar hc_pos hfin
    have hc_ne1 : c ≠ 1 := fun h1 ↦ by
      have hchar1 : ((1 : ℕ) : R) = 0 := (ringChar.spec R 1).mpr (by rw [← h1])
      rw [Nat.cast_one] at hchar1
      exact one_ne_zero hchar1
    have hc_ne2 : c ≠ 2 := fun h2' ↦ by
      have h20 : ((2 : ℕ) : R) = 0 := (ringChar.spec R 2).mpr (by rw [← h2'])
      have h20' : (2 : R) = 0 := by simpa using h20
      have : (1 : R) = -1 := eq_neg_of_add_eq_zero_left (by simpa [one_add_one_eq_two] using h20')
      exact hchar2 this
    have hc_cases : c = 3 ∨ c = 4 ∨ c = 6 := by
      by_contra hnot
      have hk : c = 5 ∨ 7 ≤ c := by omega
      have := three_le_totient_of_five_or_seven_le hk
      omega
    have hgirth_le_six : (unitGraph R).girth ≤ 6 :=
      girth_le_six_of_walk_ringChar hw (fun k hk hodd ↦ (hvert k hk).2 hodd)
        hc_dvd hc_cases heven_len
    obtain ⟨b, wb, hwb, hwblen⟩ := exists_girth_eq_length.mpr hcyc
    have hge3 : 3 ≤ (unitGraph R).girth := three_le_girth hcyc
    have hne3 : (unitGraph R).girth ≠ 3 :=
      fun hg3 ↦ cycle_length_ne_three_of_card_units_eq_two h2 wb (hwblen.symm.trans hg3)
    have heven_girth : Even (unitGraph R).girth :=
      hwblen ▸ cycle_even_length_of_card_units_eq_two_of_one_ne_neg_one h2 hchar2 hwb
    have hcases : (unitGraph R).girth = 4 ∨ (unitGraph R).girth = 6 := by
      rcases heven_girth with ⟨m, hm⟩; omega
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcases

/-- The unit group of `ZMod 3` has cardinality `2`. -/
theorem card_units_zmod_three : Nat.card (ZMod 3)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

/-- `unitGraph (ZMod 3)` is acyclic (`P₃`), even though `Nat.card (ZMod 3)ˣ = 2`. -/
theorem isAcyclic_unitGraph_zmod_three : (unitGraph (ZMod 3)).IsAcyclic := by
  intro v w hw
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  have hcard : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  have hle3 : w.length ≤ 3 := by simpa [hcard] using hw.support_nodup.length_le_card
  exact cycle_length_ne_three_of_card_units_eq_two card_units_zmod_three w (by omega)

/-- `unitGraph (ZMod 3)` has extended girth `⊤`. -/
theorem egirth_unitGraph_zmod_three : (unitGraph (ZMod 3)).egirth = ⊤ :=
  isAcyclic_unitGraph_zmod_three.egirth_eq_top

/-- `unitGraph (ZMod 3)` has girth `0` (as it is acyclic). -/
theorem girth_unitGraph_zmod_three : (unitGraph (ZMod 3)).girth = 0 :=
  isAcyclic_unitGraph_zmod_three.girth_eq_zero

/-- `unitGraph (ZMod 6)` has girth `6`. -/
theorem girth_unitGraph_zmod_six_eq_six : (unitGraph (ZMod 6)).girth = 6 := by
  obtain ⟨w6, hw6, hw6_len⟩ := isCycle_six_of_adj (G := unitGraph (ZMod 6))
    (a := (0 : ZMod 6)) (b := 1) (c := 4) (d := 3) (e := 2) (f := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have hna : ¬ (unitGraph (ZMod 6)).IsAcyclic := fun ha ↦ ha w6 hw6
  have hcard : Nat.card (ZMod 6)ˣ = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  have hmem := girth_unitGraph_mem_of_card_units_eq_two hcard hna
  have hne4 : (unitGraph (ZMod 6)).girth ≠ 4 := fun hg4 ↦ by
    obtain ⟨a, w, hw, hlen⟩ := exists_girth_eq_length.mpr hna
    have hlen4 : w.length = 4 := hlen.symm.trans hg4
    let v₀ := w.getVert 0
    let v₁ := w.getVert 1
    let v₂ := w.getVert 2
    let v₃ := w.getVert 3
    have h01 : (unitGraph (ZMod 6)).Adj v₀ v₁ := w.adj_getVert_succ (by omega)
    have h12 : (unitGraph (ZMod 6)).Adj v₁ v₂ := w.adj_getVert_succ (by omega)
    have h23 : (unitGraph (ZMod 6)).Adj v₂ v₃ := w.adj_getVert_succ (by omega)
    have h30 : (unitGraph (ZMod 6)).Adj v₃ v₀ := by
      have h34 := w.adj_getVert_succ (by omega : 3 < w.length)
      have h4 : w.getVert (3 + 1) = v₀ := by
        calc w.getVert (3 + 1) = w.getVert w.length := by rw [hlen4]
          _ = a := Walk.getVert_length w
          _ = w.getVert 0 := (Walk.getVert_zero w).symm
      rwa [h4] at h34
    have hu6 : ∀ z : ZMod 6, IsUnit z → z = 1 ∨ z = 5 := by
      intro z hz
      have hcop : z.val.Coprime 6 := (ZMod.isUnit_iff_coprime z.val 6).mp (by simpa using hz)
      fin_cases z
      · exact absurd hcop (by decide)
      · exact Or.inl rfl
      · exact absurd hcop (by decide)
      · exact absurd hcop (by decide)
      · exact absurd hcop (by decide)
      · exact Or.inr rfl
    have hv02 : v₀ ≠ v₂ := fun h ↦ by
      have := hw.getVert_injOn' (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h
      omega
    have hv13 : v₁ ≠ v₃ := fun h ↦ by
      have := hw.getVert_injOn' (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h
      omega
    have hs01 : v₀ + v₁ ≠ v₁ + v₂ := fun h ↦ by
      have heq : v₀ + v₁ = v₂ + v₁ := by simpa [add_comm v₁ v₂] using h
      exact hv02 (add_right_cancel heq)
    have hs12 : v₁ + v₂ ≠ v₂ + v₃ := fun h ↦ by
      have heq : v₁ + v₂ = v₃ + v₂ := by simpa [add_comm v₂ v₃] using h
      exact hv13 (add_right_cancel heq)
    have hs23 : v₂ + v₃ ≠ v₃ + v₀ := fun h ↦ by
      have heq : v₂ + v₃ = v₀ + v₃ := by simpa [add_comm v₃ v₀] using h
      exact hv02 (add_right_cancel heq).symm
    rcases hu6 (v₀ + v₁) h01.2 with h01' | h01' <;>
      rcases hu6 (v₁ + v₂) h12.2 with h12' | h12' <;>
      rcases hu6 (v₂ + v₃) h23.2 with h23' | h23' <;>
      rcases hu6 (v₃ + v₀) h30.2 with h30' | h30'
    all_goals
      try exact absurd (h01'.trans h12'.symm) hs01
      try exact absurd (h12'.trans h23'.symm) hs12
      try exact absurd (h23'.trans h30'.symm) hs23
    · have hbal : (v₀ + v₁) + (v₂ + v₃) = (v₁ + v₂) + (v₃ + v₀) := by abel
      rw [h01', h12', h23', h30'] at hbal
      exact absurd hbal (by decide)
    · have hbal : (v₀ + v₁) + (v₂ + v₃) = (v₁ + v₂) + (v₃ + v₀) := by abel
      rw [h01', h12', h23', h30'] at hbal
      exact absurd hbal (by decide)
  rcases hmem with h4 | h6
  · exact absurd h4 hne4
  · exact h6

/-- For any even `n` with `4 ≤ n.totient`, `unitGraph (ZMod n)` has girth `4`. -/
theorem girth_unitGraph_zmod_eq_four_of_even_of_four_le_totient {n : ℕ}
    (hn : Even n) (ht : 4 ≤ n.totient) : (unitGraph (ZMod n)).girth = 4 := by
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at ht
  have : NeZero n := ⟨hn0⟩
  have hcard : 3 ≤ Nat.card (ZMod n)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; omega
  have hmem := girth_unitGraph_mem_of_three_le_card_units hcard
  have hbip : (unitGraph (ZMod n)).IsBipartite := isBipartite_unitGraph_zmod_of_even hn
  have hne3 : (unitGraph (ZMod n)).girth ≠ 3 := fun hg3 ↦ by
    have hna : ¬ (unitGraph (ZMod n)).IsAcyclic := fun ha ↦ by
      rw [ha.girth_eq_zero] at hg3; omega
    obtain ⟨a, w, hw, hlen⟩ := exists_girth_eq_length.mpr hna
    have hodd : Odd w.length := by rw [← hlen, hg3]; decide
    exact (isBipartite_iff_not_exists_odd_isCycle.mp hbip) ⟨a, w, hw, hodd⟩
  rcases hmem with h3 | h4
  · exact absurd h3 hne3
  · exact h4

/-- For any odd `n > 3`, `unitGraph (ZMod n)` has girth `3`. -/
theorem girth_unitGraph_zmod_eq_three_of_odd_of_three_lt {n : ℕ}
    (hodd : Odd n) (hn : 3 < n) : (unitGraph (ZMod n)).girth = 3 := by
  obtain ⟨a, w, hw, hlen⟩ := exists_cycle_three_unitGraph_zmod_of_odd_of_three_lt hodd hn
  have hna : ¬ (unitGraph (ZMod n)).IsAcyclic := fun ha ↦ ha w hw
  exact le_antisymm (hw.girth_le_length.trans hlen.le) (three_le_girth hna)

end GirthClassification

/-! ### 2. Diameter and Connectivity on `ZMod n` -/

section DiameterAndConnectivity

private lemma isUnit_pi_iff_forall {n : ℕ} (hn : n ≠ 0) (z : ZMod n) :
    IsUnit z ↔ ∀ p : n.primeFactors, IsUnit (ZMod.equivPi n hn z p) := by
  constructor
  · intro hz p
    exact hz.map ((Pi.evalRingHom _ p).comp (ZMod.equivPi n hn).toRingHom)
  · intro hz
    have hpi : IsUnit (ZMod.equivPi n hn z) :=
      ⟨⟨ZMod.equivPi n hn z, fun p ↦ ((hz p).unit⁻¹ : _),
        funext fun p ↦ (hz p).unit.mul_inv, funext fun p ↦ (hz p).unit.inv_mul⟩, rfl⟩
    simpa using hpi.map (ZMod.equivPi n hn).symm

private lemma exists_zmod_avoid_two_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (a b : ZMod p) : ∃ c : ZMod p, c ≠ a ∧ c ≠ b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : 3 ≤ (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]; exact hp3
  have hsdiff : 0 < (Finset.univ \ ({a, b} : Finset (ZMod p))).card := by
    have hle := Finset.card_sdiff_add_card_inter Finset.univ ({a, b} : Finset (ZMod p))
    have h2 : (Finset.univ ∩ ({a, b} : Finset (ZMod p))).card ≤ 2 := by
      simpa using Finset.card_le_two (a := a) (b := b)
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hsdiff
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hc
  exact ⟨c, hc.1, hc.2⟩

private lemma isUnit_zmod_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (z : ZMod (p ^ k)) :
    IsUnit z ↔ ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) z ≠ 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_of_two_le hp.two_le
  let π := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  refine ⟨fun hu h0 ↦ not_isUnit_zero (h0 ▸ hu.map π), fun hne ↦ ?_⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
  have hndvd : ¬ p ∣ z.val := fun hdvd ↦ by
    apply hne
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact hdvd
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k

private lemma exists_isUnit_add_pair_of_odd {m : ℕ} [NeZero m] (hodd : Odd m)
    (x y : ZMod m) : ∃ z : ZMod m, IsUnit (x + z) ∧ IsUnit (y + z) := by
  have hm0 : m ≠ 0 := NeZero.ne m
  let e := ZMod.equivPi m hm0
  have hchoose : ∀ p : m.primeFactors,
      ∃ zₚ : ZMod (p.val ^ (m.factorization p.val)),
        IsUnit (e x p + zₚ) ∧ IsUnit (e y p + zₚ) := by
    intro p
    have hp : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
    have hk : 1 ≤ m.factorization p.val :=
      hp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors p.property)
    have hp3 : 3 ≤ p.val := by
      have hp2 := hp.two_le
      have hndvd2 : p.val ≠ 2 := fun h2 ↦
        (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (h2 ▸ Nat.dvd_of_mem_primeFactors p.property))
      omega
    let π := ZMod.castHom (dvd_pow_self p.val (by omega : m.factorization p.val ≠ 0)) (ZMod p.val)
    obtain ⟨c, hca, hcb⟩ := exists_zmod_avoid_two_prime hp hp3 (-π (e x p)) (-π (e y p))
    have : NeZero (p.val ^ (m.factorization p.val)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let zₚ : ZMod (p.val ^ (m.factorization p.val)) :=
        (c.val : ZMod (p.val ^ (m.factorization p.val)))
    have hπz : π zₚ = c := by
      have : NeZero p.val := ⟨hp.ne_zero⟩
      simp [zₚ, π]
    refine ⟨zₚ, ?_, ?_⟩
    · rw [isUnit_zmod_prime_pow_iff hp hk, map_add, hπz]
      exact fun h0 ↦ hca (eq_neg_of_add_eq_zero_right h0)
    · rw [isUnit_zmod_prime_pow_iff hp hk, map_add, hπz]
      exact fun h0 ↦ hcb (eq_neg_of_add_eq_zero_right h0)
  choose z_fun hz_x hz_y using hchoose
  refine ⟨e.symm z_fun, ?_, ?_⟩
  · exact (isUnit_pi_iff_forall hm0 _).mpr fun p ↦ by
      simpa [e, map_add, e.apply_symm_apply] using hz_x p
  · exact (isUnit_pi_iff_forall hm0 _).mpr fun p ↦ by
      simpa [e, map_add, e.apply_symm_apply] using hz_y p

/-- For every odd `n ≥ 1`, `unitGraph (ZMod n)` has extended diameter at most `2`. -/
theorem ediam_unitGraph_zmod_le_two_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    (unitGraph (ZMod n)).ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  obtain ⟨z, hux, huy⟩ := exists_isUnit_add_pair_of_odd hodd x y
  by_cases hzx : x = z
  · subst hzx
    have hadj : (unitGraph (ZMod n)).Adj x y := ⟨hxy, by simpa [add_comm] using huy⟩
    exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
  by_cases hzy : y = z
  · subst hzy
    have hadj : (unitGraph (ZMod n)).Adj x y := ⟨hxy, hux⟩
    exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
  have hadj1 : (unitGraph (ZMod n)).Adj x z := ⟨hzx, hux⟩
  have hadj2 : (unitGraph (ZMod n)).Adj z y := ⟨Ne.symm hzy, by simpa [add_comm] using huy⟩
  exact (edist_le (.cons hadj1 (.cons hadj2 .nil))).trans (by simp)

/-- For every odd `n ≥ 1`, `unitGraph (ZMod n)` is connected. -/
theorem connected_unitGraph_zmod_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    (unitGraph (ZMod n)).Connected :=
  connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_unitGraph_zmod_le_two_of_odd hodd))

/-- For every odd `n ≥ 1`, `unitGraph (ZMod n)` has diameter at most `2`. -/
theorem diam_unitGraph_zmod_le_two_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    (unitGraph (ZMod n)).diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (ediam_unitGraph_zmod_le_two_of_odd hodd)

private lemma edist_unitGraph_zmod_le_two_of_same_parity {n : ℕ} [NeZero n] (hev : Even n)
    {x y : ZMod n} (hpar : ZMod.castHom (even_iff_two_dvd.mp hev) (ZMod 2) x =
      ZMod.castHom (even_iff_two_dvd.mp hev) (ZMod 2) y) :
    (unitGraph (ZMod n)).edist x y ≤ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hn0 : n ≠ 0 := NeZero.ne n
  let k := n.factorization 2
  have hk1 : 1 ≤ k := Nat.prime_two.factorization_pos_of_dvd hn0 (even_iff_two_dvd.mp hev)
  have hk0 : k ≠ 0 := by omega
  set a := ordProj[2] n
  set m := ordCompl[2] n
  have ham : a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop : a.Coprime m := (Nat.coprime_ordCompl Nat.prime_two hn0).pow_left _
  have hm_pos : 0 < m := Nat.ordCompl_pos 2 hn0
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp fun hevm ↦
    Nat.not_dvd_ordCompl Nat.prime_two hn0 (even_iff_two_dvd.mp hevm)
  let e : ZMod n ≃+* ZMod a × ZMod m :=
    (ZMod.ringEquivCongr ham.symm).trans (ZMod.chineseRemainder hcop)
  let x₁ := (e x).1
  let y₁ := (e y).1
  let x₂ := (e x).2
  let y₂ := (e y).2
  let z₁ : ZMod a := 1 - x₁
  obtain ⟨z₂, hz₂x, hz₂y⟩ := exists_isUnit_add_pair_of_odd hm_odd x₂ y₂
  let z : ZMod n := e.symm (z₁, z₂)
  let π₂a := ZMod.castHom (dvd_pow_self 2 hk0 : 2 ∣ a) (ZMod 2)
  have hπ_comp : ∀ u : ZMod n, π₂a (e u).1 =
      ZMod.castHom (even_iff_two_dvd.mp hev) (ZMod 2) u := by
    intro u
    let f1 : ZMod n →+* ZMod 2 := π₂a.comp ((RingHom.fst (ZMod a) (ZMod m)).comp e.toRingHom)
    let f2 : ZMod n →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.mp hev) (ZMod 2)
    have hsub : f1 = f2 := Subsingleton.elim f1 f2
    exact congrArg (· u) hsub
  have hpar₁ : π₂a x₁ = π₂a y₁ := by rw [hπ_comp x, hπ_comp y]; exact hpar
  have huz₁x : IsUnit (x₁ + z₁) := by simp only [z₁, add_sub_cancel]; exact isUnit_one
  have huz₁y : IsUnit (y₁ + z₁) := by
    have hne0 : π₂a (y₁ + z₁) ≠ 0 := by
      have h1 : π₂a z₁ = 1 - π₂a x₁ := by simp [z₁, map_sub, map_one]
      rw [map_add, h1, hpar₁, add_sub_cancel]
      exact one_ne_zero
    exact (isUnit_zmod_prime_pow_iff Nat.prime_two hk1 (y₁ + z₁)).mpr hne0
  have hux : IsUnit (x + z) := by
    have hpair : IsUnit (e (x + z)) := by
      rw [map_add, e.apply_symm_apply, Prod.isUnit_iff]; exact ⟨huz₁x, hz₂x⟩
    simpa using hpair.map e.symm
  have huy : IsUnit (y + z) := by
    have hpair : IsUnit (e (y + z)) := by
      rw [map_add, e.apply_symm_apply, Prod.isUnit_iff]; exact ⟨huz₁y, hz₂y⟩
    simpa using hpair.map e.symm
  have hzx : x ≠ z := fun h ↦ by
    have := congrArg (π₂a ∘ Prod.fst ∘ e) h
    simp only [Function.comp_apply, e.apply_symm_apply, z, z₁, map_sub, map_one] at this
    have h2 : π₂a x₁ + π₂a x₁ = 1 := by
      have h2' := congrArg (· + π₂a x₁) this
      simpa [x₁, sub_add_cancel] using h2'
    have h20 : π₂a x₁ + π₂a x₁ = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 from by decide, zero_mul]
    exact zero_ne_one (h20.symm.trans h2)
  have hzy : y ≠ z := fun h ↦ by
    have := congrArg (π₂a ∘ Prod.fst ∘ e) h
    simp only [Function.comp_apply, e.apply_symm_apply, z, z₁, map_sub, map_one] at this
    have heq : π₂a y₁ = 1 - π₂a y₁ := by simpa [y₁, hpar₁] using this
    have h2 : π₂a y₁ + π₂a y₁ = 1 := by
      have h2' := congrArg (· + π₂a y₁) heq
      simpa [sub_add_cancel] using h2'
    have h20 : π₂a y₁ + π₂a y₁ = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 from by decide, zero_mul]
    exact zero_ne_one (h20.symm.trans h2)
  have hadj1 : (unitGraph (ZMod n)).Adj x z := ⟨hzx, hux⟩
  have hadj2 : (unitGraph (ZMod n)).Adj z y := ⟨Ne.symm hzy, by simpa [add_comm] using huy⟩
  exact (edist_le (.cons hadj1 (.cons hadj2 .nil))).trans (by simp)

/-- For every even `n ≥ 1`, `unitGraph (ZMod n)` has extended diameter at most `3`. -/
theorem ediam_unitGraph_zmod_le_three_of_even {n : ℕ} [NeZero n] (hev : Even n) :
    (unitGraph (ZMod n)).ediam ≤ 3 := by
  refine ediam_le_of_edist_le fun x y ↦ ?_
  let π₂ := ZMod.castHom (even_iff_two_dvd.mp hev) (ZMod 2)
  by_cases hpar : π₂ x = π₂ y
  · exact (edist_unitGraph_zmod_le_two_of_same_parity hev hpar).trans (by decide)
  · let y' : ZMod n := 1 - y
    have hy_ne : y ≠ y' := fun h ↦ by
      have h2y : (2 : ZMod n) * y = 1 := by
        have := congrArg (· + y) h
        simpa [y', two_mul] using this
      exact ZMod.not_isUnit_two_of_even hev ⟨⟨2, y, h2y, by rw [mul_comm, h2y]⟩, rfl⟩
    have hadj_yy' : (unitGraph (ZMod n)).Adj y y' := ⟨hy_ne, by simp [y']⟩
    have hpar' : π₂ x = π₂ y' := by
      have h1 : π₂ y' = 1 - π₂ y := by simp [y', map_sub, map_one]
      rw [h1]
      have hx_cases : π₂ x = 0 ∨ π₂ x = 1 := by
        have hxlt : (π₂ x).val < 2 := ZMod.val_lt _
        have h01 : (π₂ x).val = 0 ∨ (π₂ x).val = 1 := by omega
        rcases h01 with h | h
        · exact Or.inl (by rw [← ZMod.natCast_zmod_val (π₂ x), h]; rfl)
        · exact Or.inr (by rw [← ZMod.natCast_zmod_val (π₂ x), h]; rfl)
      have hy_cases : π₂ y = 0 ∨ π₂ y = 1 := by
        have hylt : (π₂ y).val < 2 := ZMod.val_lt _
        have h01 : (π₂ y).val = 0 ∨ (π₂ y).val = 1 := by omega
        rcases h01 with h | h
        · exact Or.inl (by rw [← ZMod.natCast_zmod_val (π₂ y), h]; rfl)
        · exact Or.inr (by rw [← ZMod.natCast_zmod_val (π₂ y), h]; rfl)
      rcases hx_cases with hx0 | hx1 <;> rcases hy_cases with hy0 | hy1
      · exact absurd (hx0.trans hy0.symm) hpar
      · rw [hx0, hy1]; decide
      · rw [hx1, hy0]; decide
      · exact absurd (hx1.trans hy1.symm) hpar
    calc
      (unitGraph (ZMod n)).edist x y
        ≤ (unitGraph (ZMod n)).edist x y' + (unitGraph (ZMod n)).edist y' y :=
          (unitGraph (ZMod n)).edist_triangle
      _ ≤ 2 + 1 := add_le_add (edist_unitGraph_zmod_le_two_of_same_parity hev hpar')
          (edist_eq_one_iff_adj.mpr hadj_yy'.symm).le
      _ = 3 := by decide

/-- For every even `n ≥ 1`, `unitGraph (ZMod n)` is connected. -/
theorem connected_unitGraph_zmod_of_even {n : ℕ} [NeZero n] (hev : Even n) :
    (unitGraph (ZMod n)).Connected :=
  connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_unitGraph_zmod_le_three_of_even hev))

/-- For every even `n ≥ 1`, `unitGraph (ZMod n)` has diameter at most `3`. -/
theorem diam_unitGraph_zmod_le_three_of_even {n : ℕ} [NeZero n] (hev : Even n) :
    (unitGraph (ZMod n)).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (ediam_unitGraph_zmod_le_three_of_even hev)

/-- Concrete witness: `unitGraph (ZMod 6)` has extended diameter `3`. -/
theorem ediam_unitGraph_zmod_six : (unitGraph (ZMod 6)).ediam = 3 := by
  refine le_antisymm (ediam_unitGraph_zmod_le_three_of_even (by decide)) ?_
  have h2lt : (2 : ℕ∞) < (unitGraph (ZMod 6)).edist 0 3 := by
    rw [two_lt_edist_iff]
    refine ⟨by decide, by decide, ?_⟩
    ext z
    simp only [mem_commonNeighbors, unitGraph_adj, Set.mem_empty_iff_false, iff_false]
    intro ⟨⟨_, hu0⟩, ⟨_, hu3⟩⟩
    fin_cases z
    · exact absurd hu0 (by decide)
    · exact absurd hu3 (by decide)
    · exact absurd hu0 (by decide)
    · exact absurd hu3 (by decide)
    · exact absurd hu0 (by decide)
    · exact absurd hu3 (by decide)
  have h3le : (3 : ℕ∞) ≤ (unitGraph (ZMod 6)).edist 0 3 := Order.add_one_le_of_lt h2lt
  exact h3le.trans edist_le_ediam

/-- Concrete witness: `unitGraph (ZMod 5)` has extended diameter `2`. -/
theorem ediam_unitGraph_zmod_five : (unitGraph (ZMod 5)).ediam = 2 := by
  refine le_antisymm (ediam_unitGraph_zmod_le_two_of_odd (by decide)) ?_
  have h1lt : (1 : ℕ∞) < (unitGraph (ZMod 5)).edist 1 4 := by
    have hne : (1 : ZMod 5) ≠ 4 := by decide
    have hnadj : ¬ (unitGraph (ZMod 5)).Adj 1 4 := by decide
    have hpos : 0 < (unitGraph (ZMod 5)).edist 1 4 := edist_pos_of_ne hne
    have hne1 : (unitGraph (ZMod 5)).edist 1 4 ≠ 1 := by rwa [ne_eq, edist_eq_one_iff_adj]
    exact lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos) hne1.symm
  have h2le : (2 : ℕ∞) ≤ (unitGraph (ZMod 5)).edist 1 4 := Order.add_one_le_of_lt h1lt
  exact h2le.trans edist_le_ediam

/-- Concrete witness: `unitGraph (ZMod 5)` has girth `3`. -/
theorem girth_unitGraph_zmod_five : (unitGraph (ZMod 5)).girth = 3 :=
  girth_unitGraph_zmod_eq_three_of_odd_of_three_lt (by decide) (by omega)

end DiameterAndConnectivity

end SimpleGraph
