/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Powerset

/-!
# Mader's Lemma and Lovász's Even-Degree Splitting-Off

This module develops the symmetric integer weight reduction underlying Nash–Williams's strong
orientation theorem (1960):
1. Exact submodularity, posimodularity, and cut-parity identities for `TauCeti.pairCutCapacity` on
   weights `w : Sym2 V → ℕ`.
2. **Mader's lemma** (`Sym2.exists_pairCutCapacity_singleton_eq_of_minimal`): in a minimal
   `m`-cut-connected weight function on at least two vertices (`m ≥ 1`), some vertex has singleton
   cut capacity equal to `m`.
3. **Minimal-weight reduction** (`Sym2.exists_minimal_pairCutCapacity`): every `m`-cut-connected
   weight bounds a minimal `m`-cut-connected weight with zero diagonal.
4. **Edge splitting-off** (`Sym2.pairSplitOff`) and **Lovász's even-degree splitting-off lemma**
   (`Sym2.exists_pairSplitOff_le_pairCutCapacity`): at a vertex `s` of even total weight at
   least `2`, preserving internal cut lower bounds `2 * k` (`1 ≤ k`), any neighbor `u₀` of `s`
   can be paired with some `v ≠ s` (possibly `v = u₀`) so that splitting off `(s, u₀)` and `(s, v)`
   preserves all internal cut lower bounds `2 * k` while dropping `pairCutCapacity w {s}` by `2`.

## Main declarations

* `Sym2.pairCutCapacity_singleton_eq`: singleton cut capacity as a sum over `{s}ᶜ`.
* `Sym2.pairCutCapacity_inter_add_union_eq`: exact submodularity identity for `pairCutCapacity`.
* `Sym2.pairCutCapacity_sdiff_add_sdiff_eq`: exact posimodularity identity for `pairCutCapacity`.
* `Sym2.even_pairCutCapacity_iff_even_sum_singleton`: parity of a cut equals parity of the sum of
  its singleton cut capacities.
* `Sym2.exists_pairCutCapacity_singleton_eq_of_minimal`: **Mader's lemma**.
* `Sym2.exists_minimal_pairCutCapacity`: minimal `m`-cut-connected subweight extraction.
* `Sym2.pairSplitOff`, `Sym2.pairSplitOff_def`, `Sym2.pairSplitOff_apply_mk_self`,
  `Sym2.pairSplitOff_pointwise_same`, `Sym2.pairSplitOff_pointwise_ne`,
  `Sym2.pairCutCapacity_pairSplitOff`, `Sym2.pairCutCapacity_singleton_pairSplitOff`: splitting off
  two edges incident with `s`.
* `Sym2.exists_pairSplitOff_le_pairCutCapacity`: **Lovász's even-degree splitting-off lemma**.

## References

* János Barát, Zoltán L. Blázsik, *Improved upper bound on the Frank number of
  $3$-edge-connected graphs*, arXiv:2305.19050 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset TauCeti

namespace Sym2

section PairCutAlgebra

variable {V : Type*}

/-- Sum of weights of pairs between `A` and `B`. -/
private def crossSum (w : Sym2 V → ℕ) (A B : Finset V) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ B, w s(u, v)

private theorem crossSum_comm (w : Sym2 V → ℕ) (A B : Finset V) :
    crossSum w A B = crossSum w B A := by
  rw [crossSum, crossSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Sym2.eq_swap]

private theorem crossSum_union_left [DecidableEq V] (w : Sym2 V → ℕ)
    {A₁ A₂ : Finset V} (hA : Disjoint A₁ A₂) (B : Finset V) :
    crossSum w (A₁ ∪ A₂) B = crossSum w A₁ B + crossSum w A₂ B := by
  simp [crossSum, Finset.sum_union hA]

private theorem crossSum_union_right [DecidableEq V] (w : Sym2 V → ℕ)
    (A : Finset V) {B₁ B₂ : Finset V} (hB : Disjoint B₁ B₂) :
    crossSum w A (B₁ ∪ B₂) = crossSum w A B₁ + crossSum w A B₂ := by
  rw [crossSum_comm, crossSum_union_left w hB, crossSum_comm w B₁ A, crossSum_comm w B₂ A]

private theorem pairCutCapacity_eq_crossSum [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℕ) (S : Finset V) :
    pairCutCapacity w S = crossSum w S Sᶜ := by
  classical
  rw [pairCutCapacity_def, crossSum]
  let f : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hf : Set.InjOn f ↑(S ×ˢ Sᶜ) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_compl] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1 h₂.2
  have him : (S ×ˢ Sᶜ).image f = Finset.univ.filter (fun p : Sym2 V ↦ p.Crosses (S : Set V)) := by
    ext p
    induction p using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_compl, Prod.exists, f,
        Sym2.eq_iff, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.crosses_mk_iff,
        Finset.mem_coe]
      constructor
      · rintro ⟨a, b, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
      · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
        · exact ⟨x, y, ⟨hx, hy⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨y, x, ⟨hy, hx⟩, Or.inr ⟨rfl, rfl⟩⟩
  rw [← Finset.sum_product']
  rw [← Finset.sum_image (f := w) (g := f) fun x hx y hy hxy ↦ hf hx hy hxy]
  rw [him, Finset.sum_filter]

/-- Cut capacity of a singleton equals the sum of weights of pairs to all other vertices. -/
theorem pairCutCapacity_singleton_eq [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℕ) (s : V) :
    pairCutCapacity w {s} = ∑ v ∈ ({s}ᶜ : Finset V), w s(s, v) := by
  rw [pairCutCapacity_eq_crossSum, crossSum, Finset.sum_singleton]

/-- Exact submodularity identity for `pairCutCapacity` on nonnegative integer weights. -/
theorem pairCutCapacity_inter_add_union_eq [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℕ) (A B : Finset V) :
    pairCutCapacity w (A ∩ B) + pairCutCapacity w (A ∪ B) +
        2 * (∑ u ∈ A \ B, ∑ v ∈ B \ A, w s(u, v)) =
      pairCutCapacity w A + pairCutCapacity w B := by
  let X := A ∩ B
  let Y := A \ B
  let Z := B \ A
  let W := (A ∪ B)ᶜ
  have hXY : Disjoint X Y := disjoint_inf_sdiff
  have hXZ : Disjoint X Z := disjoint_sdiff_self_right.mono_left Finset.inter_subset_left
  have hYZ : Disjoint Y Z := disjoint_sdiff_sdiff
  have hXW : Disjoint X W :=
    (disjoint_compl_right (a := A ∪ B)).mono_left
      (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hYW : Disjoint Y W :=
    (disjoint_compl_right (a := A ∪ B)).mono_left
      (Finset.sdiff_subset.trans Finset.subset_union_left)
  have hZW : Disjoint Z W :=
    (disjoint_compl_right (a := A ∪ B)).mono_left
      (Finset.sdiff_subset.trans Finset.subset_union_right)
  have hA : A = X ∪ Y := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, X, Y]; tauto
  have hB : B = X ∪ Z := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, X, Z]; tauto
  have hAc : Aᶜ = Z ∪ W := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Z, W]; tauto
  have hBc : Bᶜ = Y ∪ W := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Y, W]; tauto
  have hIc : (A ∩ B)ᶜ = Y ∪ (Z ∪ W) := by
    ext x; simp only [Finset.mem_compl, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
      Y, Z, W]; tauto
  have hU : A ∪ B = X ∪ (Y ∪ Z) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, X, Y, Z]; tauto
  rw [pairCutCapacity_eq_crossSum w (A ∩ B), pairCutCapacity_eq_crossSum w (A ∪ B),
    pairCutCapacity_eq_crossSum w A, pairCutCapacity_eq_crossSum w B]
  change crossSum w X (A ∩ B)ᶜ + crossSum w (A ∪ B) W + 2 * crossSum w Y Z =
    crossSum w A Aᶜ + crossSum w B Bᶜ
  rw [hIc, hU, hAc, hBc, hA, hB]
  rw [crossSum_union_right w X (Finset.disjoint_union_right.mpr ⟨hYZ, hYW⟩),
    crossSum_union_right w X hZW]
  rw [crossSum_union_left w (Finset.disjoint_union_right.mpr ⟨hXY, hXZ⟩) W,
    crossSum_union_left w hYZ W]
  rw [crossSum_union_left w hXY (Z ∪ W), crossSum_union_right w X hZW,
    crossSum_union_right w Y hZW]
  rw [crossSum_union_left w hXZ (Y ∪ W), crossSum_union_right w X hYW,
    crossSum_union_right w Z hYW]
  rw [crossSum_comm w Z Y]
  omega

/-- Exact posimodularity identity for `pairCutCapacity` on nonnegative integer weights. -/
theorem pairCutCapacity_sdiff_add_sdiff_eq [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℕ) (A B : Finset V) :
    pairCutCapacity w (A \ B) + pairCutCapacity w (B \ A) +
        2 * (∑ u ∈ A ∩ B, ∑ v ∈ (A ∪ B)ᶜ, w s(u, v)) =
      pairCutCapacity w A + pairCutCapacity w B := by
  let X := A ∩ B
  let Y := A \ B
  let Z := B \ A
  let W := (A ∪ B)ᶜ
  have hXY : Disjoint X Y := disjoint_inf_sdiff
  have hXZ : Disjoint X Z := disjoint_sdiff_self_right.mono_left Finset.inter_subset_left
  have hYZ : Disjoint Y Z := disjoint_sdiff_sdiff
  have hXW : Disjoint X W :=
    (disjoint_compl_right (a := A ∪ B)).mono_left
      (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hYW : Disjoint Y W :=
    (disjoint_compl_right (a := A ∪ B)).mono_left
      (Finset.sdiff_subset.trans Finset.subset_union_left)
  have hZW : Disjoint Z W :=
    (disjoint_compl_right (a := A ∪ B)).mono_left
      (Finset.sdiff_subset.trans Finset.subset_union_right)
  have hA : A = X ∪ Y := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, X, Y]; tauto
  have hB : B = X ∪ Z := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, X, Z]; tauto
  have hAc : Aᶜ = Z ∪ W := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Z, W]; tauto
  have hBc : Bᶜ = Y ∪ W := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Y, W]; tauto
  have hYc : (A \ B)ᶜ = X ∪ (Z ∪ W) := by
    ext x; simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      X, Z, W]; tauto
  have hZc : (B \ A)ᶜ = X ∪ (Y ∪ W) := by
    ext x; simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      X, Y, W]; tauto
  rw [pairCutCapacity_eq_crossSum w (A \ B), pairCutCapacity_eq_crossSum w (B \ A),
    pairCutCapacity_eq_crossSum w A, pairCutCapacity_eq_crossSum w B]
  change crossSum w Y (A \ B)ᶜ + crossSum w Z (B \ A)ᶜ + 2 * crossSum w X W =
    crossSum w A Aᶜ + crossSum w B Bᶜ
  rw [hYc, hZc, hAc, hBc, hA, hB]
  rw [crossSum_union_right w Y (Finset.disjoint_union_right.mpr ⟨hXZ, hXW⟩),
    crossSum_union_right w Y hZW]
  rw [crossSum_union_right w Z (Finset.disjoint_union_right.mpr ⟨hXY, hXW⟩),
    crossSum_union_right w Z hYW]
  rw [crossSum_union_left w hXY (Z ∪ W), crossSum_union_right w X hZW,
    crossSum_union_right w Y hZW]
  rw [crossSum_union_left w hXZ (Y ∪ W), crossSum_union_right w X hYW,
    crossSum_union_right w Z hYW]
  rw [crossSum_comm w Y X, crossSum_comm w Z X, crossSum_comm w Z Y]
  omega

private theorem even_sum_symm_offDiag [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V) :
    Even (∑ u ∈ S, ∑ v ∈ S, if u = v then 0 else w s(u, v)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 : ∀ u ∈ insert a S, (∑ v ∈ insert a S, if u = v then 0 else w s(u, v)) =
        (if u = a then 0 else w s(u, a)) + ∑ v ∈ S, if u = v then 0 else w s(u, v) :=
      fun u _ ↦ Finset.sum_insert ha
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_insert ha,
      Finset.sum_insert ha]
    have hdiag : (if a = a then 0 else w s(a, a)) = 0 := by simp
    have hswap : (∑ x ∈ S, if x = a then 0 else w s(x, a)) =
        ∑ x ∈ S, if a = x then 0 else w s(a, x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      simp [hxa, hxa.symm, Sym2.eq_swap]
    rw [hdiag, zero_add, hswap]
    have hsum : (∑ x ∈ S, if a = x then 0 else w s(a, x)) +
        ((∑ x ∈ S, if a = x then 0 else w s(a, x)) +
          ∑ x ∈ S, ∑ v ∈ S, if x = v then 0 else w s(x, v)) =
        2 * (∑ x ∈ S, if a = x then 0 else w s(a, x)) +
          ∑ x ∈ S, ∑ v ∈ S, if x = v then 0 else w s(x, v) := by omega
    rw [hsum]
    exact (even_two_mul _).add ih

/-- The parity of `pairCutCapacity w S` equals the parity of the sum of singleton cut capacities
over `S`. -/
theorem even_pairCutCapacity_iff_even_sum_singleton [Fintype V]
    (w : Sym2 V → ℕ) (S : Finset V) :
    Even (pairCutCapacity w S) ↔ Even (∑ x ∈ S, pairCutCapacity w {x}) := by
  classical
  have hid : ∑ x ∈ S, pairCutCapacity w {x} =
      pairCutCapacity w S + ∑ u ∈ S, ∑ v ∈ S, if u = v then 0 else w s(u, v) := by
    rw [pairCutCapacity_eq_crossSum, crossSum]
    simp_rw [pairCutCapacity_singleton_eq]
    have hstep : ∀ u ∈ S, ∑ v ∈ ({u}ᶜ : Finset V), w s(u, v) =
        (∑ v ∈ Sᶜ, w s(u, v)) + ∑ v ∈ S, if u = v then 0 else w s(u, v) := by
      intro u hu
      have h1 : ∑ v ∈ ({u}ᶜ : Finset V), w s(u, v) =
          ∑ v : V, if u = v then 0 else w s(u, v) := by
        rw [← Finset.sum_add_sum_compl ({u} : Finset V) (fun v ↦ if u = v then 0 else w s(u, v))]
        have hsing : (∑ v ∈ ({u} : Finset V), if u = v then 0 else w s(u, v)) = 0 := by simp
        rw [hsing, zero_add]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have huv : u ≠ v := by rintro rfl; simp at hv
        simp [huv]
      rw [h1, ← Finset.sum_add_sum_compl S (fun v ↦ if u = v then 0 else w s(u, v)), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have huv : u ≠ v := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hu)
      simp [huv]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  rw [hid, Nat.even_add]
  have hev := even_sum_symm_offDiag w S
  simp [hev]

private theorem even_pairCutCapacity_union_of_disjoint [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℕ) {S T : Finset V} (hST : Disjoint S T) :
    Even (pairCutCapacity w (S ∪ T)) ↔
      (Even (pairCutCapacity w S) ↔ Even (pairCutCapacity w T)) := by
  rw [even_pairCutCapacity_iff_even_sum_singleton, Finset.sum_union hST, Nat.even_add,
    ← even_pairCutCapacity_iff_even_sum_singleton, ← even_pairCutCapacity_iff_even_sum_singleton]

end PairCutAlgebra

/-! ### Mader's lemma and minimal-weight reduction -/

section MaderLemma

variable {V : Type*}

/-- **Mader's lemma** for symmetric integer weights: in a minimal `m`-cut-connected weight
function on at least two vertices with `m ≥ 1`, some vertex has singleton cut capacity equal to
`m`. -/
theorem exists_pairCutCapacity_singleton_eq_of_minimal [Fintype V] [DecidableEq V]
    {w : Sym2 V → ℕ} {m : ℕ} (hm : 1 ≤ m) (hV : 2 ≤ Fintype.card V)
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → m ≤ pairCutCapacity w S)
    (hmin : ∀ u v : V, u ≠ v → 1 ≤ w s(u, v) →
      ∃ S : Finset V, u ∈ S ∧ v ∉ S ∧ pairCutCapacity w S = m) :
    ∃ s : V, pairCutCapacity w {s} = m := by
  let tightCuts : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ S.Nonempty ∧ Sᶜ.Nonempty ∧ pairCutCapacity w S = m
  have htight_nonempty : tightCuts.Nonempty := by
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have huc : ({u}ᶜ : Finset V).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
      omega
    have hdeg : m ≤ pairCutCapacity w {u} := hcut {u} (Finset.singleton_nonempty u) huc
    rw [pairCutCapacity_singleton_eq] at hdeg
    have hpos : ∃ v ∈ ({u}ᶜ : Finset V), 1 ≤ w s(u, v) := by
      by_contra! hall
      have hzero : ∑ v ∈ ({u}ᶜ : Finset V), w s(u, v) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Nat.lt_one_iff.mp (hall v hv)
      omega
    obtain ⟨v, hv, huv_pos⟩ := hpos
    have huv : u ≠ v := by rintro rfl; simp at hv
    obtain ⟨S, huS, hvS, hSm⟩ := hmin u v huv huv_pos
    exact ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨u, huS⟩, ⟨v, Finset.mem_compl.mpr hvS⟩, hSm⟩⟩
  obtain ⟨A, hA_mem, hA_min⟩ := tightCuts.exists_min_image Finset.card htight_nonempty
  obtain ⟨-, hA_ne, hAc_ne, hAm⟩ := Finset.mem_filter.mp hA_mem
  rcases Nat.lt_trichotomy #A 1 with hlt1 | heq1 | _
  · exfalso
    have := Finset.card_pos.mpr hA_ne
    omega
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp heq1
    exact ⟨s, hAm⟩
  · exfalso
    obtain ⟨u, huA⟩ := hA_ne
    have h_inner_pos : ∃ v ∈ A, v ≠ u ∧ 1 ≤ w s(u, v) := by
      by_contra! hno
      have hsplit : pairCutCapacity w A =
          pairCutCapacity w (A.erase u) + pairCutCapacity w {u} := by
        rw [pairCutCapacity_eq_crossSum, pairCutCapacity_eq_crossSum,
          pairCutCapacity_eq_crossSum]
        have hAu_disj : Disjoint {u} (A.erase u) :=
          Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u A)
        have hA_union : A = {u} ∪ A.erase u := by
          rw [Finset.singleton_union, Finset.insert_erase huA]
        have h_erase_compl : (A.erase u)ᶜ = {u} ∪ Aᶜ := by
          ext x
          simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
          by_cases hxu : x = u
          · subst hxu; simp [huA]
          · simp [hxu]
        have h_u_compl : ({u} : Finset V)ᶜ = A.erase u ∪ Aᶜ := by
          ext x
          simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
          by_cases hxu : x = u
          · subst hxu; simp [huA]
          · simp [hxu]; tauto
        have hdisj_ec : Disjoint {u} Aᶜ := Finset.disjoint_singleton_left.mpr (by simpa using huA)
        have hdisj_uc : Disjoint (A.erase u) Aᶜ :=
          (disjoint_compl_right (a := A)).mono_left (Finset.erase_subset u A)
        have hzero1 : crossSum w {u} (A.erase u) = 0 := by
          rw [crossSum, Finset.sum_singleton]
          exact Finset.sum_eq_zero fun v hv ↦ by
            have hv' := Finset.mem_erase.mp hv
            exact Nat.lt_one_iff.mp (hno v hv'.2 hv'.1)
        have hzero2 : crossSum w (A.erase u) {u} = 0 := by rw [crossSum_comm, hzero1]
        have hsplit_cross : crossSum w A Aᶜ =
            crossSum w (A.erase u) (A.erase u)ᶜ + crossSum w {u} {u}ᶜ := by
          conv_lhs => arg 2; rw [hA_union]
          rw [crossSum_union_left w hAu_disj Aᶜ, h_erase_compl,
            crossSum_union_right w (A.erase u) hdisj_ec, h_u_compl,
            crossSum_union_right w {u} hdisj_uc, hzero1, hzero2]
          omega
        exact hsplit_cross
      have h_erase_ne : (A.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem huA]
        omega
      have h_erase_c_ne : (A.erase u)ᶜ.Nonempty := by
        obtain ⟨z, hz⟩ := hAc_ne
        exact ⟨z, Finset.mem_compl.mpr fun h ↦ (Finset.mem_compl.mp hz) (Finset.erase_subset u A h)⟩
      have huc : ({u}ᶜ : Finset V).Nonempty := by
        obtain ⟨z, hz⟩ := hAc_ne
        exact ⟨z, Finset.mem_compl.mpr fun h ↦
          (Finset.mem_compl.mp hz) ((Finset.mem_singleton.mp h) ▸ huA)⟩
      have h1 := hcut (A.erase u) h_erase_ne h_erase_c_ne
      have h2 := hcut {u} ⟨u, Finset.mem_singleton_self u⟩ huc
      omega
    obtain ⟨v, hvA, hvu, huv_pos⟩ := h_inner_pos
    obtain ⟨B, huB, hvB, hBm⟩ := hmin u v hvu.symm huv_pos
    by_cases hUnion : (A ∪ B)ᶜ.Nonempty
    · have hI_ne : (A ∩ B).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨huA, huB⟩⟩
      have hIc_ne : (A ∩ B)ᶜ.Nonempty :=
        ⟨v, Finset.mem_compl.mpr fun h ↦ hvB (Finset.mem_inter.mp h).2⟩
      have hU_ne : (A ∪ B).Nonempty := ⟨u, Finset.mem_union_left B huA⟩
      have hI_cut : m ≤ pairCutCapacity w (A ∩ B) := hcut (A ∩ B) hI_ne hIc_ne
      have hU_cut : m ≤ pairCutCapacity w (A ∪ B) := hcut (A ∪ B) hU_ne hUnion
      have hsub := pairCutCapacity_inter_add_union_eq w A B
      have hI_eq : pairCutCapacity w (A ∩ B) = m := by omega
      have hI_mem : A ∩ B ∈ tightCuts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_ne, hIc_ne, hI_eq⟩
      have hI_lt : #(A ∩ B) < #A := by
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
        intro hEq
        have hvI : v ∈ A ∩ B := hEq.symm ▸ hvA
        exact hvB (Finset.mem_inter.mp hvI).2
      exact absurd (hA_min (A ∩ B) hI_mem) (Nat.not_le_of_gt hI_lt)
    · have hAB_univ : A ∪ B = Finset.univ := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hUnion
        exact hUnion
      have hAB_ne : (A \ B).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvA, hvB⟩⟩
      have hABc_ne : (A \ B)ᶜ.Nonempty :=
        ⟨u, Finset.mem_compl.mpr fun h ↦ (Finset.mem_sdiff.mp h).2 huB⟩
      have hBA_ne : (B \ A).Nonempty := by
        obtain ⟨z, hz⟩ := hAc_ne
        have hzAc : z ∉ A := Finset.mem_compl.mp hz
        have hzB : z ∈ B :=
          (Finset.mem_union.mp (hAB_univ ▸ Finset.mem_univ z)).resolve_left hzAc
        exact ⟨z, Finset.mem_sdiff.mpr ⟨hzB, hzAc⟩⟩
      have hBAc_ne : (B \ A)ᶜ.Nonempty :=
        ⟨u, Finset.mem_compl.mpr fun h ↦ (Finset.mem_sdiff.mp h).2 huA⟩
      have hAB_cut : m ≤ pairCutCapacity w (A \ B) := hcut (A \ B) hAB_ne hABc_ne
      have hBA_cut : m ≤ pairCutCapacity w (B \ A) := hcut (B \ A) hBA_ne hBAc_ne
      have hpos := pairCutCapacity_sdiff_add_sdiff_eq w A B
      have hAB_eq : pairCutCapacity w (A \ B) = m := by omega
      have hAB_mem : A \ B ∈ tightCuts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB_ne, hABc_ne, hAB_eq⟩
      have hAB_lt : #(A \ B) < #A := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
        intro hEq
        have hu_sdiff : u ∈ A \ B := hEq.symm ▸ huA
        exact (Finset.mem_sdiff.mp hu_sdiff).2 huB
      exact absurd (hA_min (A \ B) hAB_mem) (Nat.not_le_of_gt hAB_lt)

private theorem sum_crosses_ite_eq [Fintype V] [DecidableEq V] (S : Finset V) (q : Sym2 V) (c : ℕ)
    [DecidablePred fun p : Sym2 V ↦ p.Crosses (S : Set V)] :
    (∑ p : Sym2 V, if p.Crosses (S : Set V) then (if p = q then c else 0) else 0) =
      if q.Crosses (S : Set V) then c else 0 := by
  classical
  have h : (∑ p : Sym2 V, if p.Crosses (S : Set V) then (if p = q then c else 0) else 0) =
      ∑ p : Sym2 V, if p = q then (if q.Crosses (S : Set V) then c else 0) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  rw [h, Finset.sum_ite_eq']
  simp

/-- Extract a minimal `m`-cut-connected weight `w' ≤ w` with zero diagonal. -/
theorem exists_minimal_pairCutCapacity [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℕ) (m : ℕ)
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → m ≤ pairCutCapacity w S) :
    ∃ w' : Sym2 V → ℕ, (∀ p, w' p ≤ w p) ∧ (∀ x, w' s(x, x) = 0) ∧
      (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → m ≤ pairCutCapacity w' S) ∧
      (∀ u v : V, u ≠ v → 1 ≤ w' s(u, v) →
        ∃ S : Finset V, u ∈ S ∧ v ∉ S ∧ pairCutCapacity w' S = m) := by
  classical
  let IsGood (w' : Sym2 V → ℕ) : Prop :=
    (∀ p, w' p ≤ w p) ∧ (∀ x, w' s(x, x) = 0) ∧
      ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → m ≤ pairCutCapacity w' S
  let w₀ : Sym2 V → ℕ := fun p ↦ if p.IsDiag then 0 else w p
  have hw₀ : IsGood w₀ := by
    refine ⟨fun p ↦ by dsimp [w₀]; split_ifs <;> omega,
      fun x ↦ by simp [w₀], fun S hS hSc ↦ ?_⟩
    have hcap : pairCutCapacity w₀ = pairCutCapacity w :=
      pairCutCapacity_eq_of_offDiagonal_eq w₀ w fun x y hxy ↦ by simp [w₀, hxy]
    rw [hcap]
    exact hcut S hS hSc
  let totalWeight (w' : Sym2 V → ℕ) : ℕ := ∑ p : Sym2 V, w' p
  obtain ⟨w', ⟨hw'le, hw'diag, hw'cut⟩, hw'min⟩ :=
    (WellFounded.has_min (InvImage.wf totalWeight Nat.lt_wfRel.wf)
      {w' | IsGood w'} ⟨w₀, hw₀⟩)
  refine ⟨w', hw'le, hw'diag, hw'cut, fun u v huv huv_pos ↦ ?_⟩
  let w'' : Sym2 V → ℕ := fun p ↦ if p = s(u, v) then w' p - 1 else w' p
  have hw''le : ∀ p, w'' p ≤ w p := fun p ↦ by
    dsimp [w'']
    split_ifs
    · exact (Nat.sub_le _ _).trans (hw'le p)
    · exact hw'le p
  have hw''diag : ∀ x, w'' s(x, x) = 0 := fun x ↦ by
    have hne : s(x, x) ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
    simp [w'', hne, hw'diag x]
  have hlt_tot : totalWeight w'' < totalWeight w' := by
    have hsum : totalWeight w'' + 1 = totalWeight w' := by
      have hadd : ∀ p : Sym2 V, w'' p + (if p = s(u, v) then 1 else 0) = w' p := by
        intro p
        by_cases hp : p = s(u, v)
        · subst hp; simp only [w'', ↓reduceIte]; omega
        · simp [w'', hp]
      dsimp only [totalWeight]
      rw [← Finset.sum_congr rfl fun p _ ↦ hadd p, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    omega
  have hnot_good : ¬ IsGood w'' := fun hgood ↦ hw'min w'' hgood hlt_tot
  have hfail : ¬ ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → m ≤ pairCutCapacity w'' S :=
    fun hcut'' ↦ hnot_good ⟨hw''le, hw''diag, hcut''⟩
  push Not at hfail
  obtain ⟨S, hS, hSc, hSlt⟩ := hfail
  have hScut : m ≤ pairCutCapacity w' S := hw'cut S hS hSc
  have hdiff : pairCutCapacity w'' S + (if s(u, v).Crosses (S : Set V) then 1 else 0) =
      pairCutCapacity w' S := by
    rw [pairCutCapacity_def, pairCutCapacity_def, ← sum_crosses_ite_eq S s(u, v) 1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.Crosses (S : Set V)
    · by_cases hpuv : p = s(u, v)
      · subst hpuv; simp only [hp, w'', ↓reduceIte]; omega
      · dsimp only [w'']; simp [hp, hpuv]
    · simp [hp]
  have hcross : s(u, v).Crosses (S : Set V) := by
    by_contra hnc
    simp only [hnc, ↓reduceIte, add_zero] at hdiff
    omega
  simp only [hcross, ↓reduceIte] at hdiff
  have heq : pairCutCapacity w' S = m := by omega
  simp only [Sym2.crosses_mk_iff, Finset.mem_coe] at hcross
  rcases hcross with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
  · exact ⟨S, huS, hvS, heq⟩
  · refine ⟨Sᶜ, Finset.mem_compl.mpr huS, by simpa using hvS, ?_⟩
    rwa [pairCutCapacity_compl]

end MaderLemma

/-! ### Lovász's even-degree splitting-off lemma -/

section SplittingOff

variable {V : Type*}

/-- Split off one unit each from the pairs `s(s, u)` and `s(s, v)` into `s(u, v)` (or simply
remove two units from `s(s, u)` when `u = v`). -/
@[expose]
def pairSplitOff [DecidableEq V] (w : Sym2 V → ℕ) (s u v : V) : Sym2 V → ℕ :=
  if u = v then fun p ↦ if p = s(s, u) then w p - 2 else w p
  else fun p ↦
    (if p = s(u, v) then w p + 1 else w p) -
      (if p = s(s, u) then 1 else 0) - (if p = s(s, v) then 1 else 0)

/-- Definitional unfolding of `Sym2.pairSplitOff`. -/
theorem pairSplitOff_def [DecidableEq V] (w : Sym2 V → ℕ) (s u v : V) :
    pairSplitOff w s u v =
      if u = v then fun p ↦ if p = s(s, u) then w p - 2 else w p
      else fun p ↦
        (if p = s(u, v) then w p + 1 else w p) -
          (if p = s(s, u) then 1 else 0) - (if p = s(s, v) then 1 else 0) :=
  rfl

/-- Splitting off two edges at `s` with `u ≠ s` and `v ≠ s` preserves all diagonal weights. -/
@[simp]
theorem pairSplitOff_apply_mk_self [DecidableEq V] (w : Sym2 V → ℕ) {s u v : V}
    (hus : u ≠ s) (hvs : v ≠ s) (x : V) :
    pairSplitOff w s u v s(x, x) = w s(x, x) := by
  by_cases huv : u = v
  · subst huv
    have hne : s(x, x) ≠ s(s, u) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hus rfl
    simp [pairSplitOff_def, hne]
  · have h1 : s(x, x) ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
    have h2 : s(x, x) ≠ s(s, u) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hus rfl
    have h3 : s(x, x) ≠ s(s, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hvs rfl
    simp [pairSplitOff_def, huv, h1, h2, h3]

/-- Pointwise conservation identity when splitting off two copies of `s(s, u)`. -/
theorem pairSplitOff_pointwise_same [DecidableEq V] (w : Sym2 V → ℕ) {s u : V}
    (hu : 2 ≤ w s(s, u)) (p : Sym2 V) :
    pairSplitOff w s u u p + (if p = s(s, u) then 2 else 0) = w p := by
  by_cases hp : p = s(s, u)
  · subst hp; simp only [pairSplitOff_def, ↓reduceIte]; omega
  · simp [pairSplitOff_def, hp]

/-- Pointwise conservation identity when splitting off distinct neighbors `u ≠ v` of `s`. -/
theorem pairSplitOff_pointwise_ne [DecidableEq V] (w : Sym2 V → ℕ) {s u v : V}
    (hus : u ≠ s) (hvs : v ≠ s) (huv : u ≠ v) (hu : 1 ≤ w s(s, u)) (hv : 1 ≤ w s(s, v))
    (p : Sym2 V) :
    pairSplitOff w s u v p + (if p = s(s, u) then 1 else 0) + (if p = s(s, v) then 1 else 0) =
      w p + (if p = s(u, v) then 1 else 0) := by
  have hsu_uv : s(s, u) ≠ s(u, v) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hus h1.symm
    · exact hvs h1.symm
  have hsv_uv : s(s, v) ≠ s(u, v) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hus h1.symm
    · exact hvs h1.symm
  have hsu_sv : s(s, u) ≠ s(s, v) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact huv h2
    · exact hvs h1.symm
  by_cases h1 : p = s(s, u)
  · subst h1
    simp only [pairSplitOff_def, huv, ↓reduceIte, hsu_uv, hsu_sv]
    omega
  · by_cases h2 : p = s(s, v)
    · subst h2
      simp only [pairSplitOff_def, huv, ↓reduceIte, hsv_uv, hsu_sv.symm]
      omega
    · by_cases h3 : p = s(u, v)
      · subst h3
        simp only [pairSplitOff_def, huv, ↓reduceIte, hsu_uv.symm, hsv_uv.symm]
        omega
      · simp [pairSplitOff_def, huv, h1, h2, h3]

/-- Cut capacity after splitting off `(s, u)` and `(s, v)` on any set `X` avoiding `s`. -/
theorem pairCutCapacity_pairSplitOff [Fintype V] [DecidableEq V] (w : Sym2 V → ℕ)
    {s u v : V} (hus : u ≠ s) (hvs : v ≠ s)
    (hvalid : if u = v then 2 ≤ w s(s, u) else 1 ≤ w s(s, u) ∧ 1 ≤ w s(s, v))
    {X : Finset V} (hsX : s ∉ X) :
    pairCutCapacity (pairSplitOff w s u v) X =
      if u ∈ X ∧ v ∈ X then pairCutCapacity w X - 2 else pairCutCapacity w X := by
  classical
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte] at hvalid
    have hsum : pairCutCapacity (pairSplitOff w s u u) X +
        (if s(s, u).Crosses (X : Set V) then 2 else 0) = pairCutCapacity w X := by
      rw [pairCutCapacity_def, pairCutCapacity_def, ← sum_crosses_ite_eq X s(s, u) 2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.Crosses (X : Set V)
      · simp only [hp, ↓reduceIte]
        exact pairSplitOff_pointwise_same w hvalid p
      · simp [hp]
    have hcr : s(s, u).Crosses (X : Set V) ↔ u ∈ X := by
      simp [Sym2.crosses_mk_iff, hsX]
    by_cases huX : u ∈ X <;> simp only [hcr, huX, and_self, ↓reduceIte] at hsum ⊢ <;> omega
  · simp only [huv, ↓reduceIte] at hvalid
    have hsum : pairCutCapacity (pairSplitOff w s u v) X +
        (if s(s, u).Crosses (X : Set V) then 1 else 0) +
        (if s(s, v).Crosses (X : Set V) then 1 else 0) =
        pairCutCapacity w X + (if s(u, v).Crosses (X : Set V) then 1 else 0) := by
      rw [pairCutCapacity_def, pairCutCapacity_def,
        ← sum_crosses_ite_eq X s(s, u) 1, ← sum_crosses_ite_eq X s(s, v) 1,
        ← sum_crosses_ite_eq X s(u, v) 1, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.Crosses (X : Set V)
      · simp only [hp, ↓reduceIte]
        exact pairSplitOff_pointwise_ne w hus hvs huv hvalid.1 hvalid.2 p
      · simp [hp]
    have hcru : s(s, u).Crosses (X : Set V) ↔ u ∈ X := by simp [Sym2.crosses_mk_iff, hsX]
    have hcrv : s(s, v).Crosses (X : Set V) ↔ v ∈ X := by simp [Sym2.crosses_mk_iff, hsX]
    have hcruv : s(u, v).Crosses (X : Set V) ↔ (u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X) := by
      simp [Sym2.crosses_mk_iff]
    by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X <;>
      simp only [hcru, hcrv, hcruv, huX, hvX, and_true, and_false, not_true_eq_false,
        not_false_eq_true, or_self, or_true, or_false, ↓reduceIte] at hsum ⊢ <;>
      omega

/-- Splitting off two edges at `s` reduces `pairCutCapacity w {s}` by `2`. -/
theorem pairCutCapacity_singleton_pairSplitOff [Fintype V] [DecidableEq V] (w : Sym2 V → ℕ)
    {s u v : V} (hus : u ≠ s) (hvs : v ≠ s)
    (hvalid : if u = v then 2 ≤ w s(s, u) else 1 ≤ w s(s, u) ∧ 1 ≤ w s(s, v)) :
    pairCutCapacity (pairSplitOff w s u v) {s} = pairCutCapacity w {s} - 2 := by
  have hc := pairCutCapacity_pairSplitOff w hus hvs hvalid (X := ({s}ᶜ : Finset V))
    (Finset.notMem_compl.mpr (Finset.mem_singleton_self s))
  rw [pairCutCapacity_compl, pairCutCapacity_compl] at hc
  simpa [hus, hvs] using hc

private lemma exists_valid_pairSplitOff_not_mem [Fintype V] [DecidableEq V]
    {w : Sym2 V → ℕ} {k : ℕ} {s u₀ : V} (hu₀_ne : u₀ ≠ s)
    (hdeg : 2 ≤ pairCutCapacity w {s})
    (hcut : ∀ X : Finset V, s ∉ X → X.Nonempty → (Xᶜ.erase s).Nonempty →
      2 * k ≤ pairCutCapacity w X)
    {A : Finset V} (hsA : s ∉ A) (hAce : (Aᶜ.erase s).Nonempty) (hu₀A : u₀ ∈ A)
    (hA_le : pairCutCapacity w A ≤ 2 * k + 1) :
    ∃ v : V, (v ≠ s ∧ if v = u₀ then 2 ≤ w s(s, u₀) else 1 ≤ w s(s, v)) ∧ v ∉ A := by
  by_contra! hall_in
  let R := Aᶜ.erase s
  have hsR : s ∉ R := Finset.notMem_erase s Aᶜ
  have hRce : (Rᶜ.erase s).Nonempty := by
    refine ⟨u₀, Finset.mem_erase.mpr ⟨hu₀_ne, Finset.mem_compl.mpr ?_⟩⟩
    intro huR
    exact (Finset.mem_compl.mp (Finset.erase_subset s Aᶜ huR)) hu₀A
  have hRcut : 2 * k ≤ pairCutCapacity w R := hcut R hsR hAce hRce
  have hzero : crossSum w {s} R = 0 := by
    rw [crossSum, Finset.sum_singleton]
    refine Finset.sum_eq_zero fun v hvR ↦ ?_
    have hv_ne_s : v ≠ s := (Finset.mem_erase.mp hvR).1
    have hv_not_A : v ∉ A := Finset.mem_compl.mp (Finset.erase_subset s Aᶜ hvR)
    have hv_ne_u₀ : v ≠ u₀ := fun h ↦ hv_not_A (h ▸ hu₀A)
    by_contra hnz
    have hv_pos : 1 ≤ w s(s, v) := Nat.pos_of_ne_zero hnz
    exact hv_not_A (hall_in v ⟨hv_ne_s, by simp [hv_ne_u₀, hv_pos]⟩)
  have hAR : pairCutCapacity w A = pairCutCapacity w {s} + pairCutCapacity w R := by
    rw [pairCutCapacity_eq_crossSum, pairCutCapacity_singleton_eq, pairCutCapacity_eq_crossSum]
    have hAc_eq : Aᶜ = insert s R := (Finset.insert_erase (Finset.mem_compl.mpr hsA)).symm
    have hRc_eq : Rᶜ = insert s A := by
      ext x
      by_cases hxs : x = s
      · subst hxs; simp [R]
      · simp [R, hxs]
    have hsc_eq : ({s}ᶜ : Finset V) = A ∪ R := by
      ext x
      simp only [R, Finset.mem_compl, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
      by_cases hxs : x = s
      · subst hxs; simp [hsA]
      · by_cases hxA : x ∈ A <;> simp [hxs, hxA]
    have hdisj_sR : Disjoint {s} R := Finset.disjoint_singleton_left.mpr hsR
    have hdisj_sA : Disjoint {s} A := Finset.disjoint_singleton_left.mpr hsA
    have hdisj_AR : Disjoint A R :=
      (disjoint_compl_right (a := A)).mono_right (Finset.erase_subset s Aᶜ)
    have hAc_union : Aᶜ = {s} ∪ R := by rw [Finset.singleton_union, hAc_eq]
    have hRc_union : Rᶜ = {s} ∪ A := by rw [Finset.singleton_union, hRc_eq]
    have hsA_sum : ∑ v ∈ A, w s(s, v) = crossSum w A {s} := by
      rw [crossSum_comm, crossSum, Finset.sum_singleton]
    have hR_sum : crossSum w R {s} = 0 := by rw [crossSum_comm, hzero]
    rw [hAc_union, crossSum_union_right w A hdisj_sR,
      hRc_union, crossSum_union_right w R hdisj_sA,
      hsc_eq, Finset.sum_union hdisj_AR, hsA_sum]
    have hzero' : ∑ v ∈ R, w s(s, v) = 0 := by simpa [crossSum] using hzero
    rw [hzero', hR_sum, zero_add, crossSum_comm w A R]
    omega
  omega

private lemma even_pairCutCapacity_inter_of_max_dangerous [Fintype V] [DecidableEq V]
    {w : Sym2 V → ℕ} {k : ℕ} {s u₀ v : V} (hvs : v ≠ s)
    (heven : Even (pairCutCapacity w {s}))
    (hcut : ∀ X : Finset V, s ∉ X → X.Nonempty → (Xᶜ.erase s).Nonempty →
      2 * k ≤ pairCutCapacity w X)
    {A B : Finset V} (hsA : s ∉ A) (hsB : s ∉ B) (hu₀A : u₀ ∈ A)
    (hv_not_A : v ∉ A) (hvB : v ∈ B) (hu₀_in_AB : u₀ ∈ A ∩ B)
    (hAB_eq : pairCutCapacity w (A \ B) = 2 * k) (hBA_eq : pairCutCapacity w (B \ A) = 2 * k)
    (hA_eq : pairCutCapacity w A = 2 * k + 1) (hB_le : pairCutCapacity w B ≤ 2 * k + 1)
    (hA_max : ∀ X : Finset V, (s ∉ X ∧ X.Nonempty ∧ (Xᶜ.erase s).Nonempty ∧ u₀ ∈ X ∧
      pairCutCapacity w X ≤ 2 * k + 1) → #X ≤ #A) :
    Even (pairCutCapacity w (A ∩ B)) := by
  by_cases hUc : ((A ∪ B)ᶜ.erase s).Nonempty
  · have hU_gt : 2 * k + 2 ≤ pairCutCapacity w (A ∪ B) := by
      by_contra! hU_le
      have hU_danger : s ∉ A ∪ B ∧ (A ∪ B).Nonempty ∧ ((A ∪ B)ᶜ.erase s).Nonempty ∧
          u₀ ∈ A ∪ B ∧ pairCutCapacity w (A ∪ B) ≤ 2 * k + 1 :=
        ⟨Finset.notMem_union.mpr ⟨hsA, hsB⟩, ⟨u₀, Finset.mem_union_left B hu₀A⟩, hUc,
          Finset.mem_union_left B hu₀A, by omega⟩
      have hlt : #A < #(A ∪ B) := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_left, fun hEq ↦ hv_not_A (hEq ▸ Finset.mem_union_right A hvB)⟩)
      exact absurd (hA_max (A ∪ B) hU_danger) (Nat.not_le_of_gt hlt)
    have hsI : s ∉ A ∩ B := fun h ↦ hsA (Finset.inter_subset_left h)
    have hIc : ((A ∩ B)ᶜ.erase s).Nonempty :=
      ⟨v, Finset.mem_erase.mpr
        ⟨hvs, Finset.mem_compl.mpr fun h ↦ hv_not_A (Finset.inter_subset_left h)⟩⟩
    have hI_cut : 2 * k ≤ pairCutCapacity w (A ∩ B) := hcut (A ∩ B) hsI ⟨u₀, hu₀_in_AB⟩ hIc
    have hsub := pairCutCapacity_inter_add_union_eq w A B
    have hI_eq : pairCutCapacity w (A ∩ B) = 2 * k := by omega
    rw [hI_eq]
    exact even_two_mul k
  · have hU_eq : A ∪ B = ({s}ᶜ : Finset V) := by
      rw [Finset.not_nonempty_iff_eq_empty] at hUc
      ext x
      simp only [Finset.mem_compl, Finset.mem_singleton]
      constructor
      · intro hx hxs; subst hxs; exact (Finset.notMem_union.mpr ⟨hsA, hsB⟩) hx
      · intro hxs
        by_contra hxU
        have hx_in : x ∈ (A ∪ B)ᶜ.erase s :=
          Finset.mem_erase.mpr ⟨hxs, Finset.mem_compl.mpr hxU⟩
        rw [hUc] at hx_in
        simp at hx_in
    have hU_even : Even (pairCutCapacity w (A ∪ B)) := by
      rw [hU_eq, pairCutCapacity_compl]
      exact heven
    have h_disj1 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    have h_disj2 : Disjoint (A \ B ∪ B \ A) (A ∩ B) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx1 hx2
      rcases hx1 with ⟨_, hxB⟩ | ⟨_, hxA⟩
      · exact hxB hx2.2
      · exact hxA hx2.1
    have hU_parts : A ∪ B = (A \ B ∪ B \ A) ∪ (A ∩ B) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hU_parts, even_pairCutCapacity_union_of_disjoint w h_disj2,
      even_pairCutCapacity_union_of_disjoint w h_disj1, hAB_eq, hBA_eq] at hU_even
    have hk_even : Even (2 * k) := even_two_mul k
    exact hU_even.mp (iff_of_true hk_even hk_even)

/-- **Lovász's even-degree splitting-off lemma**: at a vertex `s` of even total weight at least
`2`, if every internal cut `X` (`s ∉ X`, `X.Nonempty`, `(Xᶜ.erase s).Nonempty`) has capacity at
least `2 * k` (`1 ≤ k`), then any neighbor `u₀` of `s` can be paired with some `v ≠ s` (possibly
`v = u₀`) so that splitting off `(s, u₀)` and `(s, v)` preserves the internal cut bound `2 * k`
while lowering `pairCutCapacity w {s}` by `2`. -/
theorem exists_pairSplitOff_le_pairCutCapacity [Fintype V] [DecidableEq V]
    {w : Sym2 V → ℕ} {k : ℕ} (hk : 1 ≤ k) {s u₀ : V} (hu₀_ne : u₀ ≠ s)
    (hu₀_pos : 1 ≤ w s(s, u₀)) (heven : Even (pairCutCapacity w {s}))
    (hdeg : 2 ≤ pairCutCapacity w {s})
    (hcut : ∀ X : Finset V, s ∉ X → X.Nonempty → (Xᶜ.erase s).Nonempty →
      2 * k ≤ pairCutCapacity w X) :
    ∃ v : V, v ≠ s ∧
      (if v = u₀ then 2 ≤ w s(s, u₀) else 1 ≤ w s(s, v)) ∧
      ∀ X : Finset V, s ∉ X → X.Nonempty → (Xᶜ.erase s).Nonempty →
        2 * k ≤ pairCutCapacity (pairSplitOff w s u₀ v) X := by
  let IsValid (v : V) : Prop := v ≠ s ∧ if v = u₀ then 2 ≤ w s(s, u₀) else 1 ≤ w s(s, v)
  have hex_valid : ∃ v : V, IsValid v := by
    by_cases hu2 : 2 ≤ w s(s, u₀)
    · exact ⟨u₀, hu₀_ne, by simp [hu2]⟩
    · have hsum : pairCutCapacity w {s} =
          w s(s, u₀) + ∑ v ∈ (({s} : Finset V)ᶜ.erase u₀), w s(s, v) := by
        rw [pairCutCapacity_singleton_eq, ← Finset.add_sum_erase ({s}ᶜ : Finset V)
          (fun v ↦ w s(s, v)) (Finset.mem_compl.mpr (by simpa using hu₀_ne))]
      have hrem : 1 ≤ ∑ v ∈ (({s} : Finset V)ᶜ.erase u₀), w s(s, v) := by omega
      have hpos : ∃ v ∈ (({s} : Finset V)ᶜ.erase u₀), 1 ≤ w s(s, v) := by
        by_contra! hall
        have hz : ∑ v ∈ (({s} : Finset V)ᶜ.erase u₀), w s(s, v) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ Nat.lt_one_iff.mp (hall v hv)
        omega
      obtain ⟨v, hv, hv_pos⟩ := hpos
      have hv_ne_u₀ : v ≠ u₀ := (Finset.mem_erase.mp hv).1
      have hv_ne_s : v ≠ s := by
        have := (Finset.mem_erase.mp hv).2
        simpa using this
      exact ⟨v, hv_ne_s, by simp [hv_ne_u₀, hv_pos]⟩
  by_contra! hfail
  let IsDangerous (X : Finset V) : Prop :=
    s ∉ X ∧ X.Nonempty ∧ (Xᶜ.erase s).Nonempty ∧ u₀ ∈ X ∧ pairCutCapacity w X ≤ 2 * k + 1
  have hbad_of_valid : ∀ v : V, IsValid v → ∃ X : Finset V, IsDangerous X ∧ v ∈ X := by
    intro v ⟨hvs, hval⟩
    obtain ⟨X, hsX, hXne, hXce, hlt⟩ := hfail v hvs hval
    have hval' : if u₀ = v then 2 ≤ w s(s, u₀) else 1 ≤ w s(s, u₀) ∧ 1 ≤ w s(s, v) := by
      by_cases huv : u₀ = v
      · subst huv; simpa using hval
      · simp [huv, hu₀_pos]
        simpa [Ne.symm huv] using hval
    rw [pairCutCapacity_pairSplitOff w hu₀_ne hvs hval' hsX] at hlt
    have hXcut : 2 * k ≤ pairCutCapacity w X := hcut X hsX hXne hXce
    by_cases huv_in : u₀ ∈ X ∧ v ∈ X
    · simp only [huv_in.1, huv_in.2, and_self, ↓reduceIte] at hlt
      exact ⟨X, ⟨hsX, hXne, hXce, huv_in.1, by omega⟩, huv_in.2⟩
    · simp only [huv_in, ↓reduceIte] at hlt
      omega
  let dangerousCuts : Finset (Finset V) := Finset.univ.filter IsDangerous
  have hdanger_ne : dangerousCuts.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hex_valid
    obtain ⟨X₀, hX₀, -⟩ := hbad_of_valid v₀ hv₀
    exact ⟨X₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX₀⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := dangerousCuts.exists_max_image Finset.card hdanger_ne
  obtain ⟨hsA, _, hAce, hu₀A, hA_le⟩ := (Finset.mem_filter.mp hA_mem).2
  have hex_valid_outside : ∃ v : V, IsValid v ∧ v ∉ A :=
    exists_valid_pairSplitOff_not_mem hu₀_ne hdeg hcut hsA hAce hu₀A hA_le
  obtain ⟨v, hv_valid, hv_not_A⟩ := hex_valid_outside
  obtain ⟨B, ⟨hsB, hBne, hBce, hu₀B, hB_le⟩, hvB⟩ := hbad_of_valid v hv_valid
  have hu₀_in_AB : u₀ ∈ A ∩ B := Finset.mem_inter.mpr ⟨hu₀A, hu₀B⟩
  have hv_in_BA : v ∈ B \ A := Finset.mem_sdiff.mpr ⟨hvB, hv_not_A⟩
  have hAB_ne : (A \ B).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
    have hlt : #A < #B := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨h_empty, fun hEq ↦ hv_not_A (hEq ▸ hvB)⟩)
    have hB_mem : B ∈ dangerousCuts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsB, hBne, hBce, hu₀B, hB_le⟩
    exact absurd (hA_max B hB_mem) (Nat.not_le_of_gt hlt)
  have hABc_ne : ((A \ B)ᶜ.erase s).Nonempty :=
    ⟨u₀, Finset.mem_erase.mpr
      ⟨hu₀_ne, Finset.mem_compl.mpr fun h ↦ (Finset.mem_sdiff.mp h).2 hu₀B⟩⟩
  have hBAc_ne : ((B \ A)ᶜ.erase s).Nonempty :=
    ⟨u₀, Finset.mem_erase.mpr
      ⟨hu₀_ne, Finset.mem_compl.mpr fun h ↦ (Finset.mem_sdiff.mp h).2 hu₀A⟩⟩
  have hsAB : s ∉ A \ B := fun h ↦ hsA (Finset.sdiff_subset h)
  have hsBA : s ∉ B \ A := fun h ↦ hsB (Finset.sdiff_subset h)
  have hAB_cut : 2 * k ≤ pairCutCapacity w (A \ B) := hcut (A \ B) hsAB hAB_ne hABc_ne
  have hBA_cut : 2 * k ≤ pairCutCapacity w (B \ A) := hcut (B \ A) hsBA ⟨v, hv_in_BA⟩ hBAc_ne
  have hs_in_Uc : s ∈ (A ∪ B)ᶜ := Finset.mem_compl.mpr (Finset.notMem_union.mpr ⟨hsA, hsB⟩)
  have hcross_pos : 1 ≤ ∑ x ∈ A ∩ B, ∑ y ∈ (A ∪ B)ᶜ, w s(x, y) := by
    have hterm : w s(u₀, s) ≤ ∑ y ∈ (A ∪ B)ᶜ, w s(u₀, y) :=
      Finset.single_le_sum (f := fun y ↦ w s(u₀, y)) (fun _ _ ↦ Nat.zero_le _) hs_in_Uc
    have hterm2 : (∑ y ∈ (A ∪ B)ᶜ, w s(u₀, y)) ≤ ∑ x ∈ A ∩ B, ∑ y ∈ (A ∪ B)ᶜ, w s(x, y) :=
      Finset.single_le_sum (f := fun x ↦ ∑ y ∈ (A ∪ B)ᶜ, w s(x, y))
        (fun _ _ ↦ Nat.zero_le _) hu₀_in_AB
    rw [Sym2.eq_swap] at hterm
    omega
  have hpos := pairCutCapacity_sdiff_add_sdiff_eq w A B
  have hAB_eq : pairCutCapacity w (A \ B) = 2 * k := by omega
  have hBA_eq : pairCutCapacity w (B \ A) = 2 * k := by omega
  have hA_eq : pairCutCapacity w A = 2 * k + 1 := by omega
  have hI_even : Even (pairCutCapacity w (A ∩ B)) :=
    even_pairCutCapacity_inter_of_max_dangerous hv_valid.1 heven hcut hsA hsB hu₀A hv_not_A
      hvB hu₀_in_AB hAB_eq hBA_eq hA_eq hB_le fun X hX ↦
        hA_max X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)
  have hA_parts : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hdisj_AB_I : Disjoint (A \ B) (A ∩ B) :=
    disjoint_sdiff_self_left.mono_right Finset.inter_subset_right
  have hA_even : Even (pairCutCapacity w A) := by
    rw [hA_parts, even_pairCutCapacity_union_of_disjoint w hdisj_AB_I, hAB_eq]
    exact iff_of_true (even_two_mul k) hI_even
  rw [hA_eq] at hA_even
  exact Nat.not_even_bit1 k hA_even

end SplittingOff

end Sym2
