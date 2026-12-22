/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker

import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Tensor Products of Specht Modules with $S^{(d - 1, 1)}$ and $S^{(d - 2, 2)}$

This module develops hook and Schreyer (near-hook) partition families together with exact Specht
module dimensions and Kronecker multiplicity formulas for tensoring rational Specht modules with
the standard representation $S^{(d - 1, 1)}$ and the two-row representation $S^{(d - 2, 2)}$ over
$S_d = \mathrm{Equiv.Perm}(\mathrm{Fin}\, d)$. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Nat.Partition.hookPartition`: the hook partition $(d - i, 1^i)$ of $d$ (`i < d`).
* `PaperLib.Nat.Partition.schreyerPartition`: the Schreyer (near-hook) partition
  $(d - k, 2, 1^{k - 2})$ of $d$ (`2 ≤ k`, `k + 2 ≤ d`), specializing to `(d)` at `k = 0`,
  `(d - 1, 1)` at `k = 1`, and `(1^d)` outside the range.
* `PaperLib.RepresentationTheory.Symmetric.oneBoxMoveCount`,
  `PaperLib.RepresentationTheory.Symmetric.twoBoxSeqCount`,
  `PaperLib.RepresentationTheory.Symmetric.twoBoxSameOrientCount`,
  `PaperLib.RepresentationTheory.Symmetric.twoBoxOppOrientCount`: one-box and two-box Young diagram
  move counts.

## Main results

* `PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition`:
  $\dim_{\mathbb{Q}} S^{(d - i, 1^i)} = \binom{d - 1}{i}$ for $i < d$.
* `PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_schreyerPartition`:
  $\dim_{\mathbb{Q}} S^{(d - k, 2, 1^{k - 2})} = \frac{d (d - k - 1)}{k} \binom{d - 2}{k - 2}$
  for $2 \le k$ and $k + 2 \le d$.
* `PaperLib.RepresentationTheory.Symmetric.spechtKroneckerCoeff_hookPartition_one`,
  `PaperLib.RepresentationTheory.Symmetric.spechtKroneckerCoeff_hookPartition_one_cases`:
  Kronecker multiplicity formula for tensoring $S^\lambda$ with the standard representation
  $S^{(d - 1, 1)}$ via one-box moves.
* `PaperLib.RepresentationTheory.Symmetric.two_mul_spechtKroneckerCoeff_schreyerPartition_two`,
  `PaperLib.RepresentationTheory.Symmetric.spechtKroneckerCoeff_schreyerPartition_two`:
  Kronecker multiplicity formula for tensoring $S^\lambda$ with $S^{(d - 2, 2)}$ via two-box
  moves, together with explicit specializations to hook and Schreyer partitions.

## References

* Ian G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Mathematical
  Monographs, Oxford University Press, 1995. DOI: `10.1093/oso/9780198534891.001.0001`.
* William Fulton and Joe Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics 129, Springer-Verlag, 2004. DOI: `10.1007/978-1-4612-0979-9`.
* Bruce E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics 203, Springer-Verlag, 2001.
  DOI: `10.1007/978-1-4757-6804-6`.
* Francis D. Murnaghan, "The Analysis of the Kronecker Product of Irreducible Representations of the
  Symmetric Group," *American Journal of Mathematics* 60 (1938), 761–784.
  DOI: `10.2307/2371610`.
* Frank-Olaf Schreyer, "A standard basis approach to syzygies of canonical curves," *Journal für
  die reine und angewandte Mathematik* 421 (1991), 83–121. DOI: `10.1515/crll.1991.421.83`.
* Darij Grinberg, *Petrie symmetric functions*, arXiv:2004.11194 (2020) (source licensed under
  CC0 1.0).
-/

public section

open CategoryTheory Module YoungDiagram
open scoped BigOperators Nat

/-! ### Hook and Schreyer Partition Families -/

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition

private theorem sort_replicate_one (k : ℕ) :
    (Multiset.replicate k (1 : ℕ)).sort (· ≥ ·) = List.replicate k 1 :=
  List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ by
    rw [Multiset.mem_sort, Multiset.mem_replicate] at hx; exact hx.2⟩

private theorem filter_ne_zero_replicate_one (k : ℕ) :
    (Multiset.replicate k (1 : ℕ)).filter (· ≠ 0) = Multiset.replicate k 1 :=
  Multiset.filter_eq_self.mpr fun a ha ↦ by rw [Multiset.mem_replicate] at ha; omega

/-- The hook partition `(d - i, 1^i)` of `d` for `i < d`, falling back to `(1^d)` when
`d ≤ i`. -/
def hookPartition (d i : ℕ) : d.Partition :=
  if h : i < d then ofSums d ((d - i) ::ₘ Multiset.replicate i 1) (by simp; omega)
  else TauCeti.Nat.Partition.ones d

/-- Defining equation for `PaperLib.Nat.Partition.hookPartition`. -/
theorem hookPartition_def (d i : ℕ) :
    hookPartition d i =
      if h : i < d then ofSums d ((d - i) ::ₘ Multiset.replicate i 1) (by simp; omega)
      else TauCeti.Nat.Partition.ones d := (rfl)

/-- For `i < d`, the parts multiset of `hookPartition d i` is `(d - i) ::ₘ Multiset.replicate i 1`.
-/
@[simp, grind =]
theorem hookPartition_parts {d i : ℕ} (hi : i < d) :
    (hookPartition d i).parts = (d - i) ::ₘ Multiset.replicate i 1 := by
  rw [hookPartition_def, dite_eq_left hi, ofSums_parts, Multiset.filter_cons,
    ite_eq_left (by omega : d - i ≠ 0), filter_ne_zero_replicate_one, Multiset.singleton_add]

/-- `hookPartition d 0` is the coarsest partition `(d)` for `1 ≤ d`. -/
@[simp]
theorem hookPartition_zero {d : ℕ} (hd : 1 ≤ d) : hookPartition d 0 = indiscrete d := by
  apply _root_.Nat.Partition.ext
  rw [hookPartition_parts hd, Nat.sub_zero, Multiset.replicate_zero, indiscrete_parts (by omega)]
  rfl

/-- `hookPartition d 1` equals `TauCeti.Nat.Partition.singletonSecondRow (d - 2)` for `2 ≤ d`. -/
theorem hookPartition_one {d : ℕ} (hd : 2 ≤ d) :
    hookPartition d 1 =
      Equiv.cast (congrArg _root_.Nat.Partition (by omega : d - 2 + 2 = d))
        (TauCeti.Nat.Partition.singletonSecondRow (d - 2)) := by
  apply _root_.Nat.Partition.ext
  rw [hookPartition_parts (by omega), TauCeti.parts_equivCast (by omega : d - 2 + 2 = d),
    TauCeti.Nat.Partition.singletonSecondRow_parts]
  simp only [Multiset.replicate_one, Multiset.insert_eq_cons]; congr 1; omega

/-- `hookPartition d (d - 1)` is the all-ones partition `(1^d)` for `1 ≤ d`. -/
@[simp]
theorem hookPartition_sub_one {d : ℕ} (hd : 1 ≤ d) :
    hookPartition d (d - 1) = TauCeti.Nat.Partition.ones d := by
  apply _root_.Nat.Partition.ext
  rw [hookPartition_parts (by omega), show d - (d - 1) = 1 by omega,
    TauCeti.Nat.Partition.ones_parts, ← Multiset.replicate_succ]; congr 1; omega

/-- Sorted parts list of `hookPartition d i` for `i < d`. -/
theorem sort_parts_hookPartition {d i : ℕ} (hi : i < d) :
    (hookPartition d i).parts.sort (· ≥ ·) = (d - i) :: List.replicate i 1 := by
  rw [hookPartition_parts hi, Multiset.sort_cons, sort_replicate_one]
  intro b hb; rw [Multiset.mem_replicate] at hb; omega

/-- Row `0` of `ofPartition (hookPartition d i)` has length `d - i` for `i < d`. -/
theorem rowLen_ofPartition_hookPartition_zero {d i : ℕ} (hi : i < d) :
    (ofPartition (hookPartition d i)).rowLen 0 = d - i := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_hookPartition hi]; rfl

/-- Row `r ≥ 1` of `ofPartition (hookPartition d i)` has length `1` for `r ≤ i` and `0` otherwise.
-/
theorem rowLen_ofPartition_hookPartition_of_pos {d i r : ℕ} (hi : i < d) (hr : 1 ≤ r) :
    (ofPartition (hookPartition d i)).rowLen r = if r ≤ i then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_hookPartition hi]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hr
  simp only [List.getD_cons_succ, Nat.add_one_le_iff]
  split_ifs with hk
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- Column `0` of `ofPartition (hookPartition d i)` has length `i + 1` for `i < d`. -/
theorem colLen_zero_ofPartition_hookPartition {d i : ℕ} (hi : i < d) :
    (ofPartition (hookPartition d i)).colLen 0 = i + 1 := by
  rw [YoungDiagram.colLen_zero_ofPartition, hookPartition_parts hi, Multiset.card_cons,
    Multiset.card_replicate]

/-- Conjugating `hookPartition d i` gives `hookPartition d (d - 1 - i)` for `i < d`. -/
theorem conjugate_hookPartition {d i : ℕ} (hi : i < d) :
    (hookPartition d i).conjugate = hookPartition d (d - 1 - i) := by
  apply YoungDiagram.ofPartition_injective; ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.ofPartition_conjugate]
  rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  have hdi : d - 1 - i < d := by omega
  rcases Nat.eq_zero_or_pos r with rfl | hr <;> rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [rowLen_ofPartition_hookPartition_zero hi, rowLen_ofPartition_hookPartition_zero hdi]; omega
  · rw [rowLen_ofPartition_hookPartition_of_pos hi hc, rowLen_ofPartition_hookPartition_zero hdi]
    split_ifs <;> omega
  · rw [rowLen_ofPartition_hookPartition_zero hi, rowLen_ofPartition_hookPartition_of_pos hdi hr]
    split_ifs <;> omega
  · rw [rowLen_ofPartition_hookPartition_of_pos hi hc,
      rowLen_ofPartition_hookPartition_of_pos hdi hr]; split_ifs <;> omega

/-- The Schreyer (near-hook) partition `λ_k` of `d` (`(d)` for `k = 0`, `(d - 1, 1)` for
`k = 1` when `2 ≤ d`, `(d - k, 2, 1^{k - 2})` for `2 ≤ k ≤ d - 2`, and `(1^d)` otherwise). -/
def schreyerPartition (d k : ℕ) : d.Partition :=
  if k = 0 then indiscrete d
  else if k = 1 then hookPartition d 1
  else if h : 2 ≤ k ∧ k + 2 ≤ d then
    ofSums d ((d - k) ::ₘ 2 ::ₘ Multiset.replicate (k - 2) 1) (by simp; omega)
  else TauCeti.Nat.Partition.ones d

/-- Defining equation for `PaperLib.Nat.Partition.schreyerPartition`. -/
theorem schreyerPartition_def (d k : ℕ) :
    schreyerPartition d k =
      if k = 0 then indiscrete d
      else if k = 1 then hookPartition d 1
      else if h : 2 ≤ k ∧ k + 2 ≤ d then
        ofSums d ((d - k) ::ₘ 2 ::ₘ Multiset.replicate (k - 2) 1) (by simp; omega)
      else TauCeti.Nat.Partition.ones d := (rfl)

/-- `schreyerPartition d 0 = indiscrete d`. -/
@[simp]
theorem schreyerPartition_zero (d : ℕ) : schreyerPartition d 0 = indiscrete d := by
  rw [schreyerPartition_def, ite_eq_left rfl]

/-- `schreyerPartition d 1 = hookPartition d 1`. -/
@[simp]
theorem schreyerPartition_one (d : ℕ) :
    schreyerPartition d 1 = hookPartition d 1 := by
  rw [schreyerPartition_def, ite_eq_right (by omega), ite_eq_left rfl]

/-- `schreyerPartition d d = (1^d)` for `3 ≤ d`. -/
@[simp]
theorem schreyerPartition_self {d : ℕ} (hd : 3 ≤ d) :
    schreyerPartition d d = TauCeti.Nat.Partition.ones d := by
  rw [schreyerPartition_def, ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega)]

/-- Parts multiset of `schreyerPartition d k` in the middle range `2 ≤ k` and `k + 2 ≤ d`. -/
@[simp, grind =]
theorem schreyerPartition_parts {d k : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    (schreyerPartition d k).parts = (d - k) ::ₘ 2 ::ₘ Multiset.replicate (k - 2) 1 := by
  rw [schreyerPartition_def, ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left ⟨hk, hkd⟩, ofSums_parts, Multiset.filter_cons, ite_eq_left (by omega : d - k ≠ 0),
    Multiset.filter_cons, ite_eq_left (by omega : 2 ≠ 0), filter_ne_zero_replicate_one,
    Multiset.singleton_add, Multiset.singleton_add]

/-- Sorted parts list of `schreyerPartition d k` for `2 ≤ k` and `k + 2 ≤ d`. -/
theorem sort_parts_schreyerPartition {d k : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    (schreyerPartition d k).parts.sort (· ≥ ·) = (d - k) :: 2 :: List.replicate (k - 2) 1 := by
  rw [schreyerPartition_parts hk hkd, Multiset.sort_cons, Multiset.sort_cons, sort_replicate_one]
  · intro b hb; rw [Multiset.mem_replicate] at hb; omega
  · intro b hb; rcases Multiset.mem_cons.mp hb with rfl | hb'
    · omega
    · rw [Multiset.mem_replicate] at hb'; omega

/-- Row `0` of `ofPartition (schreyerPartition d k)` has length `d - k`. -/
theorem rowLen_ofPartition_schreyerPartition_zero {d k : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    (ofPartition (schreyerPartition d k)).rowLen 0 = d - k := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_schreyerPartition hk hkd]; rfl

/-- Row `1` of `ofPartition (schreyerPartition d k)` has length `2`. -/
theorem rowLen_ofPartition_schreyerPartition_one {d k : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    (ofPartition (schreyerPartition d k)).rowLen 1 = 2 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_schreyerPartition hk hkd]; rfl

/-- Row `r ≥ 2` of `ofPartition (schreyerPartition d k)` has length `1` for `r < k` and `0` for
`k ≤ r`. -/
theorem rowLen_ofPartition_schreyerPartition_of_two_le {d k r : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d)
    (hr : 2 ≤ r) :
    (ofPartition (schreyerPartition d k)).rowLen r = if r < k then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_schreyerPartition hk hkd]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  simp only [List.getD_cons_succ]
  split_ifs with hm
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- Column `0` of `ofPartition (schreyerPartition d k)` has length `k`. -/
theorem colLen_zero_ofPartition_schreyerPartition {d k : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    (ofPartition (schreyerPartition d k)).colLen 0 = k := by
  rw [YoungDiagram.colLen_zero_ofPartition, schreyerPartition_parts hk hkd, Multiset.card_cons,
    Multiset.card_cons, Multiset.card_replicate]; omega

/-- Conjugating `schreyerPartition d k` gives `schreyerPartition d (d - k)` for `2 ≤ k` and
`k + 2 ≤ d`. -/
theorem conjugate_schreyerPartition {d k : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    (schreyerPartition d k).conjugate = schreyerPartition d (d - k) := by
  have hrow : ∀ {m r : ℕ}, 2 ≤ m → m + 2 ≤ d → (ofPartition (schreyerPartition d m)).rowLen r =
      if r = 0 then d - m else if r = 1 then 2 else if r < m then 1 else 0 := by
    intro m r hm hmd
    rcases r with _ | _ | r
    · simp [rowLen_ofPartition_schreyerPartition_zero hm hmd]
    · simp [rowLen_ofPartition_schreyerPartition_one hm hmd]
    · rw [rowLen_ofPartition_schreyerPartition_of_two_le hm hmd (by omega)]; simp
  apply YoungDiagram.ofPartition_injective; ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.ofPartition_conjugate]
  rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, hrow hk hkd, hrow (by omega) (by omega)]
  split_ifs <;> omega

end PaperLib.Nat.Partition

/-! ### Specht Module Dimensions and Tensoring with $S^{(d - 1, 1)}$ and $S^{(d - 2, 2)}$ -/

namespace PaperLib.RepresentationTheory.Symmetric

open TauCeti PaperLib.Nat.Partition

private theorem prod_Ico_sub_eq_factorial {a b : ℕ} (hab : a ≤ b) :
    ∏ x ∈ Finset.Ico a b, (b - x) = (b - a)! := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hr : ∀ n : ℕ, ∏ x ∈ Finset.range n, (n - x) = n ! := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm, ← ih]
      exact congrArg ((n + 1) * ·) (Finset.prod_congr rfl fun x hx ↦ by simp)
  have h := Finset.prod_Ico_add' (fun x ↦ a + k - x) 0 k a
  rw [zero_add, add_comm k a, ← Finset.range_eq_Ico] at h
  rw [Nat.add_sub_cancel_left, ← h, ← hr k]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [Finset.mem_range] at hx; omega

private theorem hookLength_ofPartition {d : ℕ} (lam : d.Partition) (r c : ℕ) :
    (ofPartition lam).hookLength (r, c) =
      ((ofPartition lam).rowLen r - c - 1) +
        ((ofPartition lam.conjugate).rowLen c - r - 1) + 1 := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]

/-- Dimension of the Specht module for `hookPartition d i`:
$\dim_{\mathbb{Q}} S^{(d - i, 1^i)} = \binom{d - 1}{i}$ for `i < d`. -/
theorem finrank_spechtModule_hookPartition {d i : ℕ} (hi : i < d) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (hookPartition d i)) =
      Nat.choose (d - 1) i := by
  have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength (hookPartition d i)
  have hconj := conjugate_hookPartition hi; have hdi : d - 1 - i < d := by omega
  have hcells : (ofPartition (hookPartition d i)).cells =
      insert (0, 0) (((Finset.Ico 1 (d - i)).image (0, ·)) ∪
        ((Finset.Ico 1 (i + 1)).image (·, 0))) := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [rowLen_ofPartition_hookPartition_zero hi]; omega
    · by_cases hri : r ≤ i <;> simp [rowLen_ofPartition_hookPartition_of_pos hi hr, hri] <;> omega
  have hprod : ∏ c ∈ (ofPartition (hookPartition d i)).cells,
      (ofPartition (hookPartition d i)).hookLength c = d * (d - 1 - i)! * i ! := by
    rw [hcells, Finset.prod_insert (by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      rintro (⟨_, ⟨_, _⟩, _, _⟩ | ⟨_, ⟨_, _⟩, _, _⟩) <;> omega),
      Finset.prod_union (Finset.disjoint_left.mpr fun ⟨r, c⟩ hx hy ↦ by
        simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at hx hy; omega),
      Finset.prod_image (fun _ _ _ _ h ↦ by simpa using h),
      Finset.prod_image (fun _ _ _ _ h ↦ by simpa using h),
      show (ofPartition (hookPartition d i)).hookLength (0, 0) = d by
        rw [hookLength_ofPartition, rowLen_ofPartition_hookPartition_zero hi, hconj,
          rowLen_ofPartition_hookPartition_zero hdi]; omega,
      Finset.prod_congr rfl (fun c hc ↦ show (ofPartition (hookPartition d i)).hookLength (0, c) =
        d - i - c by
        rw [Finset.mem_Ico] at hc; rw [hookLength_ofPartition,
          rowLen_ofPartition_hookPartition_zero hi, hconj,
          rowLen_ofPartition_hookPartition_of_pos hdi hc.1]; split_ifs <;> omega),
      Finset.prod_congr rfl (fun r hr ↦ show (ofPartition (hookPartition d i)).hookLength (r, 0) =
        i + 1 - r by
        rw [Finset.mem_Ico] at hr; rw [hookLength_ofPartition,
          rowLen_ofPartition_hookPartition_of_pos hi hr.1, hconj,
          rowLen_ofPartition_hookPartition_zero hdi, ite_eq_left (Nat.lt_succ_iff.mp hr.2)]; omega),
      prod_Ico_sub_eq_factorial (by omega), prod_Ico_sub_eq_factorial (by omega),
      congrArg Nat.factorial (by omega : d - i - 1 = d - 1 - i),
      congrArg Nat.factorial (by omega : i + 1 - 1 = i)]; ring
  have hdf : d ! = d * (d - 1)! := (Nat.mul_factorial_pred (by omega)).symm
  rw [hprod, hdf] at hmul
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ d - 1)
  have hpos : 0 < d * (d - 1 - i)! * i ! :=
    mul_pos (mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  exact Nat.eq_of_mul_eq_mul_right hpos (by
    calc _ = d * (d - 1)! := hmul
      _ = d * (Nat.choose (d - 1) i * i ! * (d - 1 - i)!) := by rw [← hch]
      _ = Nat.choose (d - 1) i * (d * (d - 1 - i)! * i !) := by ring)

/-- Multiplicative form of `finrank_spechtModule_schreyerPartition`:
$k \dim_{\mathbb{Q}} S^{\lambda_k} = d (d - k - 1) \binom{d - 2}{k - 2}$ for `2 ≤ k` and
`k + 2 ≤ d`. -/
theorem mul_finrank_spechtModule_schreyerPartition {d k : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    k * Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (schreyerPartition d k)) =
      d * (d - k - 1) * Nat.choose (d - 2) (k - 2) := by
  have h1 : 2 ≤ d - k := by omega
  have h2 : (d - k) + 2 ≤ d := by omega
  have hconj := conjugate_schreyerPartition hk hkd
  have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength (schreyerPartition d k)
  have hcells : (ofPartition (schreyerPartition d k)).cells =
      {(0, 0), (0, 1), (1, 0), (1, 1)} ∪
        (((Finset.Ico 2 (d - k)).image (0, ·)) ∪ ((Finset.Ico 2 k).image (·, 0))) := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    rcases r with _ | _ | r
    · simp [rowLen_ofPartition_schreyerPartition_zero hk hkd]; omega
    · rw [rowLen_ofPartition_schreyerPartition_one hk hkd]; omega
    · rw [rowLen_ofPartition_schreyerPartition_of_two_le hk hkd (by omega)]
      split_ifs <;> simp <;> omega
  have hprod : ∏ c ∈ (ofPartition (schreyerPartition d k)).cells,
      (ofPartition (schreyerPartition d k)).hookLength c =
      (d - 1) * (d - k) * (d - k - 2)! * k * (k - 2)! := by
    rw [hcells, Finset.prod_union (Finset.disjoint_left.mpr fun ⟨r, c⟩ hx hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image,
        Finset.mem_Ico, Prod.mk.injEq] at hx hy
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hy with ⟨_, ⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩, _⟩ <;> omega),
      Finset.prod_union (Finset.disjoint_left.mpr fun ⟨r, c⟩ hx hy ↦ by
        simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at hx hy; omega),
      Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_singleton,
      show (ofPartition (schreyerPartition d k)).hookLength (0, 0) = d - 1 by
        rw [hookLength_ofPartition, rowLen_ofPartition_schreyerPartition_zero hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_zero h1 h2]; omega,
      show (ofPartition (schreyerPartition d k)).hookLength (0, 1) = d - k by
        rw [hookLength_ofPartition, rowLen_ofPartition_schreyerPartition_zero hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_one h1 h2]; omega,
      show (ofPartition (schreyerPartition d k)).hookLength (1, 0) = k by
        rw [hookLength_ofPartition, rowLen_ofPartition_schreyerPartition_one hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_zero h1 h2]; omega,
      show (ofPartition (schreyerPartition d k)).hookLength (1, 1) = 1 by
        rw [hookLength_ofPartition, rowLen_ofPartition_schreyerPartition_one hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_one h1 h2],
      mul_one, Finset.prod_image (fun _ _ _ _ h ↦ by simpa using h),
      Finset.prod_image (fun _ _ _ _ h ↦ by simpa using h),
      Finset.prod_congr rfl (fun c hc ↦ show (ofPartition (schreyerPartition d k)).hookLength
        (0, c) = d - k - c by
        rw [Finset.mem_Ico] at hc; rw [hookLength_ofPartition,
          rowLen_ofPartition_schreyerPartition_zero hk hkd, hconj,
          rowLen_ofPartition_schreyerPartition_of_two_le h1 h2 hc.1, ite_eq_left hc.2]; omega),
      Finset.prod_congr rfl (fun r hr ↦ show (ofPartition (schreyerPartition d k)).hookLength
        (r, 0) = k - r by
        rw [Finset.mem_Ico] at hr; rw [hookLength_ofPartition,
          rowLen_ofPartition_schreyerPartition_of_two_le hk hkd hr.1, hconj,
          rowLen_ofPartition_schreyerPartition_zero h1 h2, ite_eq_left hr.2]; omega),
      prod_Ico_sub_eq_factorial h1, prod_Ico_sub_eq_factorial hk]; ring
  rw [hprod] at hmul
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k - 2 ≤ d - 2)
  have hdk_fac : (d - k)! = (d - k) * (d - k - 1) * (d - k - 2)! := by
    rw [← Nat.mul_factorial_pred (by omega), ← Nat.mul_factorial_pred (by omega),
      show d - k - 1 - 1 = d - k - 2 by omega]; ring
  have hd_fac : d ! = d * (d - 1) * (d - 2)! := by
    rw [← Nat.mul_factorial_pred (by omega), ← Nat.mul_factorial_pred (by omega),
      show d - 1 - 1 = d - 2 by omega]; ring
  have hpos : 0 < (d - 1) * (d - k) * (d - k - 2)! * (k - 2)! :=
    mul_pos (mul_pos (mul_pos (by omega) (by omega)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc _ = Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (schreyerPartition d k)) *
          ((d - 1) * (d - k) * (d - k - 2)! * k * (k - 2)!) := by ring
    _ = d ! := hmul
    _ = d * (d - 1) * (Nat.choose (d - 2) (k - 2) * (k - 2)! * (d - 2 - (k - 2))!) := by
        rw [hd_fac, hch]
    _ = d * (d - k - 1) * Nat.choose (d - 2) (k - 2) *
          ((d - 1) * (d - k) * (d - k - 2)! * (k - 2)!) := by
        rw [congrArg Nat.factorial (by omega : d - 2 - (k - 2) = d - k), hdk_fac]
        ring

/-- Dimension of the Specht module for `schreyerPartition d k`:
$\dim_{\mathbb{Q}} S^{\lambda_k} = \frac{d (d - k - 1)}{k} \binom{d - 2}{k - 2}$ for
`2 ≤ k` and `k + 2 ≤ d`. -/
theorem finrank_spechtModule_schreyerPartition {d k : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (schreyerPartition d k)) =
      d * (d - k - 1) * Nat.choose (d - 2) (k - 2) / k :=
  Nat.eq_div_of_mul_eq_right (by omega : k ≠ 0)
    (mul_finrank_spechtModule_schreyerPartition hk hkd)

private theorem spechtChar_inv {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar μ σ⁻¹ = spechtChar μ σ :=
  spechtChar_eq_of_isConj μ (Equiv.Perm.isConj_iff_cycleType_eq.mpr (by simp))

private theorem spechtChar_equivCast {a b : ℕ} (h : a = b) (p : a.Partition)
    (σ : Equiv.Perm (Fin b)) :
    spechtChar (Equiv.cast (congrArg Nat.Partition h) p) σ =
      spechtChar p (Equiv.cast (congrArg (fun n ↦ Equiv.Perm (Fin n)) h.symm) σ) := by
  subst h; rfl

private theorem sum_spechtChar_mul_spechtChar_eq_ite {n : ℕ} (x y : n.Partition) :
    ∑ σ : Equiv.Perm (Fin n), (spechtChar x σ : ℚ) * (spechtChar y σ : ℚ) =
      if x = y then (n.factorial : ℚ) else 0 := by
  have h := congrArg (Int.cast (R := ℚ))
    (factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar (Nat.Partition.indiscrete n) x y)
  rw [spechtKroneckerCoeff_indiscrete_left] at h
  simp_rw [spechtChar_indiscrete, one_mul] at h
  push_cast at h
  rw [← h]; split_ifs <;> simp

private theorem eq_of_sum_spechtChar_eq {n : ℕ} (f g : n.Partition → ℚ)
    (h : ∀ σ : Equiv.Perm (Fin n),
      ∑ p : n.Partition, f p * (spechtChar p σ : ℚ) =
        ∑ p : n.Partition, g p * (spechtChar p σ : ℚ)) : f = g := by
  funext q
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  apply mul_right_cancel₀ hfac
  have hsum : ∑ σ : Equiv.Perm (Fin n),
      (∑ p : n.Partition, f p * (spechtChar p σ : ℚ)) * (spechtChar q σ : ℚ) =
      ∑ σ : Equiv.Perm (Fin n),
      (∑ p : n.Partition, g p * (spechtChar p σ : ℚ)) * (spechtChar q σ : ℚ) :=
    Finset.sum_congr rfl fun σ _ ↦ congrArg (· * _) (h σ)
  have heval : ∀ u : n.Partition → ℚ,
      ∑ σ : Equiv.Perm (Fin n), (∑ p : n.Partition, u p * (spechtChar p σ : ℚ)) *
        (spechtChar q σ : ℚ) = u q * (n.factorial : ℚ) := fun u ↦ by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_spechtChar_mul_spechtChar_eq_ite]
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hne; simp [hne]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [heval f, heval g] at hsum; exact hsum

private theorem finrank_hom_eq_of_character_eq {G : Type*} [Group G] [Finite G]
    (A B C : FDRep ℚ G) (hchar : B.character = C.character) :
    Module.finrank ℚ (A ⟶ B) = Module.finrank ℚ (A ⟶ C) := by
  let _ := Fintype.ofFinite G
  have h1 := ClassFunction.characterPairing_ofFDRep_eq_finrank B A
  have h2 := ClassFunction.characterPairing_ofFDRep_eq_finrank C A
  have heq : ClassFunction.ofFDRep B = ClassFunction.ofFDRep C := by
    ext g; simp only [ClassFunction.ofFDRep_apply]; exact congrFun hchar g
  rw [heq] at h1; exact_mod_cast h1.symm.trans h2

private theorem finrank_hom_fdrep_comm {G : Type*} [Group G] [Finite G]
    (A B : FDRep ℚ G) :
    Module.finrank ℚ (A ⟶ B) = Module.finrank ℚ (B ⟶ A) := by
  let _ := Fintype.ofFinite G
  have h1 := ClassFunction.characterPairing_ofFDRep_eq_finrank B A
  have h2 := ClassFunction.characterPairing_ofFDRep_eq_finrank A B
  rw [ClassFunction.characterPairing_ofFDRep] at h1 h2
  have hsum : ∑ g : G, B.character g * A.character g⁻¹ =
      ∑ g : G, A.character g * B.character g⁻¹ :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by simp [mul_comm]
  rw [hsum] at h1; exact_mod_cast h1.symm.trans h2

private theorem finrank_hom_spechtModule_tprod_indTrivial {d : ℕ}
    (H : Subgroup (Equiv.Perm (Fin d))) (lam mu : d.Partition) :
    Module.finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) mu).ρ
      (Representation.tprod (spechtModule (R := ℚ) lam).ρ
        (indFDRep (FDRep.of (Representation.trivial ℚ H ℚ))).ρ)) =
      Module.finrank ℚ (H.resFDRep (spechtModule (R := ℚ) mu) ⟶
        H.resFDRep (spechtModule (R := ℚ) lam)) := by
  let Vlam := spechtModule (R := ℚ) lam
  let Vmu := spechtModule (R := ℚ) mu
  let I := indFDRep (FDRep.of (Representation.trivial ℚ H ℚ))
  let T : FDRep ℚ (Equiv.Perm (Fin d)) := FDRep.of (Representation.tprod Vlam.ρ I.ρ)
  have hchar : T.character = (indFDRep (H.resFDRep Vlam)).character := by
    funext σ
    have hL : T.character σ = Vlam.character σ *
        H.indClassFun (Representation.trivial ℚ H ℚ).character σ := by
      rw [FDRep.character_of, Representation.char_tensor, Pi.mul_apply, FDRep.character_ρ,
        FDRep.character_ρ, ← Subgroup.indClassFun_ofFDRep_character]
      rfl
    rw [hL, ← Subgroup.indClassFun_ofFDRep_character]
    have hproj := congrFun (Subgroup.indClassFun_comp_subtype_mul H
      (ClassFunction.ofFDRep Vlam).property (Representation.trivial ℚ H ℚ).character) σ
    rw [Pi.mul_apply, mul_comm, ClassFunction.ofFDRep_apply] at hproj
    rw [← hproj]; congr 1; funext s
    simp [Representation.char_trivial, ClassFunction.ofFDRep_apply, Subgroup.resFDRep,
      FDRep.character_actionRes]
  have hinter' : Module.finrank ℚ (Representation.IntertwiningMap Vmu.ρ
        (Representation.tprod Vlam.ρ I.ρ)) = Module.finrank ℚ (Vmu ⟶ T) := by
    have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    apply Nat.cast_injective (R := ℚ); apply mul_left_cancel₀ hfac
    rw [factorial_mul_finrank_intertwiningMap_spechtModule]
    have hp := ClassFunction.characterPairing_ofFDRep_eq_finrank T Vmu
    rw [ClassFunction.characterPairing_ofFDRep, Nat.card_perm, Nat.card_fin] at hp
    have hm := congrArg ((d.factorial : ℚ) * ·) hp
    rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul] at hm
    rw [← hm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [FDRep.character_of, ← spechtChar_cast, spechtChar_inv, mul_comm]
  rw [hinter', finrank_hom_eq_of_character_eq Vmu T (indFDRep (H.resFDRep Vlam)) hchar,
    ← FDRep.finrank_hom_resFDRep]

private theorem finrank_hom_spechtModule_tprod_of_character {d : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (ρ : Representation ℚ (Equiv.Perm (Fin d)) M) (c : d.Partition → ℕ)
    (hc : ∀ σ : Equiv.Perm (Fin d),
      ρ.character σ = ∑ κ : d.Partition, (c κ : ℚ) * (spechtChar κ σ : ℚ))
    (lam mu : d.Partition) :
    Module.finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) mu).ρ
      (Representation.tprod (spechtModule (R := ℚ) lam).ρ ρ)) =
      ∑ κ : d.Partition, c κ * spechtKroneckerCoeff lam κ mu := by
  have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  apply Nat.cast_injective (R := ℚ); apply mul_left_cancel₀ hfac
  rw [factorial_mul_finrank_intertwiningMap_spechtModule, Nat.cast_sum, Finset.mul_sum]
  have hL : ∀ σ : Equiv.Perm (Fin d),
      (spechtChar mu σ : ℚ) * (Representation.tprod (spechtModule (R := ℚ) lam).ρ ρ).character σ =
        ∑ κ : d.Partition,
          (c κ : ℚ) * ((spechtChar lam σ : ℚ) * (spechtChar κ σ : ℚ) * (spechtChar mu σ : ℚ)) := by
    intro σ
    rw [Representation.char_tensor, Pi.mul_apply, FDRep.character_ρ, ← spechtChar_cast, hc σ,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ _ ↦ by ring
  simp_rw [hL]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  have hk := congrArg (Int.cast (R := ℚ))
    (factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar lam κ mu)
  push_cast at hk
  rw [Nat.cast_mul, mul_left_comm, hk, Finset.mul_sum]

/-- Number of intermediate partitions `ν ⊢ d - 1` lying below both `lam` and `mu` (`c_{μλ}`),
guarded by `0` when `d = 0`. -/
noncomputable def oneBoxMoveCount {d : ℕ} (lam mu : d.Partition) : ℕ :=
  if 0 < d then
    (Finset.univ.filter fun nu : (d - 1).Partition ↦
      ofPartition nu ≤ ofPartition lam ∧ ofPartition nu ≤ ofPartition mu).card
  else 0

/-- Defining equation for `PaperLib.RepresentationTheory.Symmetric.oneBoxMoveCount`. -/
theorem oneBoxMoveCount_def {d : ℕ} (lam mu : d.Partition) :
    oneBoxMoveCount lam mu =
      if 0 < d then
        (Finset.univ.filter fun nu : (d - 1).Partition ↦
          ofPartition nu ≤ ofPartition lam ∧ ofPartition nu ≤ ofPartition mu).card
      else 0 := (rfl)

private theorem character_indFDRep_trivial_finLastStabilizer {m : ℕ}
    (σ : Equiv.Perm (Fin (m + 2))) :
    (indFDRep (FDRep.of (Representation.trivial ℚ
      (Equiv.Perm.finLastStabilizer (m + 1)) ℚ))).character σ =
      1 + (spechtChar (hookPartition (m + 2) 1) σ : ℚ) := by
  have hsub : Equiv.Perm.finLastStabilizer (m + 1) =
      MulAction.stabilizer (Equiv.Perm (Fin (m + 2))) (Fin.last (m + 1)) := by
    ext τ
    rw [Equiv.Perm.mem_finLastStabilizer_iff, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  rw [character_indFDRep, FDRep.of_ρ', hsub,
    char_ind_trivial_stabilizer_eq_one_add_char_standardRepresentation,
    ← char_permutationModule_singletonSecondRow_eq_one_add_char_standardRepresentation,
    char_permutationModule_singletonSecondRow]
  have heq : spechtChar (hookPartition (m + 2) 1) σ =
      spechtChar (Nat.Partition.singletonSecondRow m) σ := by
    rw [hookPartition_one (d := m + 2) (by omega),
      spechtChar_equivCast (by omega)]; rfl
  rw [heq, spechtChar_singletonSecondRow, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, add_sub_cancel]

private theorem finrank_hom_res_finLastStabilizer_spechtModule {m : ℕ}
    (lam mu : (m + 1).Partition) :
    Module.finrank ℚ
      ((Equiv.Perm.finLastStabilizer m).resFDRep (spechtModule (R := ℚ) mu) ⟶
        (Equiv.Perm.finLastStabilizer m).resFDRep (spechtModule (R := ℚ) lam)) =
      oneBoxMoveCount lam mu := by
  have hres_eq : ∀ ν : (m + 1).Partition,
      (Equiv.Perm.finLastStabilizer m).resFDRep (spechtModule (R := ℚ) ν) =
        (Action.res (FGModuleCat ℚ) (Equiv.Perm.finCastSuccRangeEquiv m).symm.toMonoidHom).obj
          ((Action.res (FGModuleCat ℚ) (Equiv.Perm.finCastSuccHom m)).obj
            (spechtModule (R := ℚ) ν)) := fun ν ↦ by
    change (Action.res (FGModuleCat ℚ) (Equiv.Perm.finLastStabilizer m).subtype).obj _ = _
    rw [← Equiv.Perm.finCastSuccHom_comp_finCastSuccRangeEquiv_symm m,
      ← MulEquiv.toMonoidHom_eq_coe, MonoidHom.actionRes_comp]; rfl
  rw [hres_eq mu, hres_eq lam,
    MonoidHom.finrank_hom_actionRes_of_surjective _
      (Equiv.Perm.finCastSuccRangeEquiv m).symm.surjective]
  let Rlam : FDRep ℚ (Equiv.Perm (Fin m)) :=
    (Action.res (FGModuleCat ℚ) (Equiv.Perm.finCastSuccHom m)).obj (spechtModule (R := ℚ) lam)
  let Rmu : FDRep ℚ (Equiv.Perm (Fin m)) :=
    (Action.res (FGModuleCat ℚ) (Equiv.Perm.finCastSuccHom m)).obj (spechtModule (R := ℚ) mu)
  have hchar : Rlam.character = ∑ nu : m.Partition,
      (if ofPartition nu ≤ ofPartition lam then 1 else 0) •
        (spechtModule (R := ℚ) nu).character := by
    funext σ
    rw [character_res_spechtModule_finCastSuccHom, Finset.sum_filter, Finset.sum_apply]
    exact Finset.sum_congr rfl fun nu _ ↦ by split_ifs <;> simp
  rw [FDRep.finrank_hom_eq_sum_of_character_eq Rmu hchar]
  have h1 : ∀ nu : m.Partition,
      Module.finrank ℚ (Rmu ⟶ spechtModule (R := ℚ) nu) =
        if ofPartition nu ≤ ofPartition mu then 1 else 0 := fun nu ↦ by
    rw [finrank_hom_fdrep_comm]; exact finrank_hom_res_spechtModule_finCastSuccHom nu mu
  rw [oneBoxMoveCount_def, ite_eq_left (Nat.succ_pos m), Nat.succ_sub_one,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  rw [h1 nu]
  by_cases h1' : ofPartition nu ≤ ofPartition lam <;>
    by_cases h2' : ofPartition nu ≤ ofPartition mu <;> simp [h1', h2']

/-- For `2 ≤ d`, the multiplicity of $S^\mu$ in $S^\lambda \otimes S^{(d - 1, 1)}$ equals
`oneBoxMoveCount lam mu - (if lam = mu then 1 else 0)`. -/
theorem spechtKroneckerCoeff_hookPartition_one {d : ℕ} (hd : 2 ≤ d)
    (lam mu : d.Partition) :
    spechtKroneckerCoeff lam (hookPartition d 1) mu =
      oneBoxMoveCount lam mu - if lam = mu then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have htot := finrank_hom_spechtModule_tprod_indTrivial
    (Equiv.Perm.finLastStabilizer (m + 1)) lam mu
  rw [finrank_hom_res_finLastStabilizer_spechtModule] at htot
  have hsum := finrank_hom_spechtModule_tprod_of_character
    (indFDRep (FDRep.of (Representation.trivial ℚ (Equiv.Perm.finLastStabilizer (m + 1)) ℚ))).ρ
    (fun κ ↦ (if κ = Nat.Partition.indiscrete (m + 2) then 1 else 0) +
      (if κ = hookPartition (m + 2) 1 then 1 else 0))
    (fun σ ↦ by
      rw [FDRep.character_ρ, character_indFDRep_trivial_finLastStabilizer]
      simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        spechtChar_indiscrete, Int.cast_one])
    lam mu
  rw [htot] at hsum
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, spechtKroneckerCoeff_comm_left lam (Nat.Partition.indiscrete _),
    spechtKroneckerCoeff_indiscrete_left] at hsum
  omega

/-- For `1 ≤ d` and `lam : d.Partition`, `oneBoxMoveCount lam lam` equals the number of distinct
parts of `lam`. -/
theorem oneBoxMoveCount_self {d : ℕ} (hd : 1 ≤ d) (lam : d.Partition) :
    oneBoxMoveCount lam lam = lam.parts.toFinset.card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h1 : oneBoxMoveCount lam lam = (ofPartition lam).corners.card := by
    rw [oneBoxMoveCount_def, ite_eq_left (Nat.succ_pos m), Nat.succ_sub_one]
    refine (Finset.card_bij (fun c hc ↦ (YoungDiagram.mem_corners.mp hc).erasePartition)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hle := YoungDiagram.ofPartition_erasePartition (YoungDiagram.mem_corners.mp hc) ▸
          YoungDiagram.erase_le (ofPartition lam) c
        exact ⟨hle, hle⟩⟩)
      (fun c₁ hc₁ c₂ hc₂ heq ↦ by
        have h1 := YoungDiagram.mem_corners.mp hc₁; have h2 := YoungDiagram.mem_corners.mp hc₂
        have he : (ofPartition lam).erase c₁ = (ofPartition lam).erase c₂ := by
          rw [← YoungDiagram.ofPartition_erasePartition h1,
            ← YoungDiagram.ofPartition_erasePartition h2, heq]
        by_contra hne
        exact YoungDiagram.notMem_erase (he ▸ h1.mem_erase_iff.mpr ⟨h2.mem, Ne.symm hne⟩))
      (fun nu hnu ↦ by
        have hle : ofPartition nu ≤ ofPartition lam := (Finset.mem_filter.mp hnu).2.1
        obtain ⟨c, hc, _⟩ := (YoungDiagram.le_iff_existsUnique_corner_erase
          (by simp [YoungDiagram.card_ofPartition])).mp hle
        exact ⟨c, hc.1, YoungDiagram.ofPartition_injective
          (by rw [YoungDiagram.ofPartition_erasePartition (YoungDiagram.mem_corners.mp hc.1),
            ← hc.2])⟩)).symm
  rw [h1]
  refine Finset.card_bij (fun c _ ↦ (ofPartition lam).rowLen c.1) ?_ ?_ ?_
  · intro c hc
    have hmem := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_corners.mp hc).mem
    have hlt : c.1 < (lam.parts.sort (· ≥ ·)).length := by
      by_contra hge
      rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_default _ _ (not_lt.mp hge)] at hmem
      omega
    exact Multiset.mem_toFinset.mpr ((Multiset.mem_sort _).mp (by
      rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt))
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [YoungDiagram.mem_corners] at hc₁ hc₂
    have h1r : c₁.2 + 1 = (ofPartition lam).rowLen c₁.1 := by
      have hm := YoungDiagram.mem_iff_lt_rowLen.mp hc₁.mem
      have hr := mt YoungDiagram.mem_iff_lt_rowLen.mpr hc₁.right_notMem; omega
    have h2r : c₂.2 + 1 = (ofPartition lam).rowLen c₂.1 := by
      have hm := YoungDiagram.mem_iff_lt_rowLen.mp hc₂.mem
      have hr := mt YoungDiagram.mem_iff_lt_rowLen.mpr hc₂.right_notMem; omega
    have hr_eq : c₁.1 = c₂.1 := by
      rcases lt_trichotomy c₁.1 c₂.1 with hlt | heqr | hlt
      · have := (ofPartition lam).rowLen_anti (c₁.1 + 1) c₂.1 hlt
        have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hc₁.below_notMem; omega
      · exact heqr
      · have := (ofPartition lam).rowLen_anti (c₂.1 + 1) c₁.1 hlt
        have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hc₂.below_notMem; omega
    exact Prod.ext hr_eq (by omega)
  · intro k hk
    have hk_mem : k ∈ lam.parts := Multiset.mem_toFinset.mp hk
    have hk_pos : 0 < k := lam.parts_pos hk_mem
    set S := (Finset.range ((ofPartition lam).colLen 0)).filter
      fun r ↦ (ofPartition lam).rowLen r = k
    have hS_ne : S.Nonempty := by
      obtain ⟨r, hr, hrk⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hk_mem)
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        rw [YoungDiagram.colLen_zero_ofPartition, ← Multiset.length_sort (· ≥ ·)]; exact hr), by
        rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hr, hrk]⟩⟩
    set r := S.max' hS_ne
    have hr_mem : (ofPartition lam).rowLen r = k := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have hr_succ : (ofPartition lam).rowLen (r + 1) < k := by
      rcases eq_or_lt_of_le (hr_mem ▸ (ofPartition lam).rowLen_anti r (r + 1) (Nat.le_succ r)) with
        heq | hlt
      · exfalso
        have hr1 : r + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega), heq⟩
        have := S.le_max' (r + 1) hr1; omega
      · exact hlt
    refine ⟨(r, k - 1), YoungDiagram.mem_corners.mpr ((YoungDiagram.isCorner_def _ _).mpr
      ⟨by rw [YoungDiagram.mem_iff_lt_rowLen]; omega,
       by rw [YoungDiagram.mem_iff_lt_rowLen]; dsimp only; omega,
       by rw [YoungDiagram.mem_iff_lt_rowLen]; dsimp only; omega⟩), hr_mem⟩

/-- For `1 ≤ d` and distinct `lam ≠ mu`, `oneBoxMoveCount lam mu = 1` iff `mu` differs from `lam`
by moving one box (`((ofPartition lam).cells \ (ofPartition mu).cells).card = 1`), and `0`
otherwise. -/
theorem oneBoxMoveCount_of_ne {d : ℕ} (hd : 1 ≤ d) {lam mu : d.Partition} (hne : lam ≠ mu) :
    oneBoxMoveCount lam mu =
      if ((ofPartition lam).cells \ (ofPartition mu).cells).card = 1 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [oneBoxMoveCount_def, ite_eq_left (Nat.succ_pos m), Nat.succ_sub_one]
  set I := ofPartition lam ⊓ ofPartition mu
  have hI_lt : I.card < m + 1 := by
    by_contra hge
    have hl : (ofPartition lam).cells.card = m + 1 := YoungDiagram.card_ofPartition lam
    have hm : (ofPartition mu).cells.card = m + 1 := YoungDiagram.card_ofPartition mu
    have hIc : I.cells.card = I.card := rfl
    have heq_l : I.cells = (ofPartition lam).cells :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq_r : I.cells = (ofPartition mu).cells :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (YoungDiagram.ofPartition_injective (YoungDiagram.ext (heq_l.symm.trans heq_r)))
  have hsub_iff : ∀ nu : m.Partition,
      (ofPartition nu ≤ ofPartition lam ∧ ofPartition nu ≤ ofPartition mu) ↔
        (ofPartition nu).cells = I.cells := fun nu ↦ by
    rw [← le_inf_iff]
    exact ⟨fun hle ↦ Finset.eq_of_subset_of_card_le hle
        (by change I.card ≤ (ofPartition nu).card; rw [YoungDiagram.card_ofPartition]; omega),
      fun heq x hx ↦ by rw [← YoungDiagram.mem_cells, heq, YoungDiagram.mem_cells] at hx; exact hx⟩
  have hdiff_card : ((ofPartition lam).cells \ (ofPartition mu).cells).card + I.card = m + 1 := by
    have h := Finset.card_sdiff_add_card_inter (ofPartition lam).cells (ofPartition mu).cells
    have hl : (ofPartition lam).cells.card = m + 1 := YoungDiagram.card_ofPartition lam
    exact h.trans hl
  split_ifs with hdiff
  · have hIc : I.card = m := by omega
    let nu : m.Partition := I.toPartition hIc
    have hnu : (ofPartition nu).cells = I.cells := by rw [YoungDiagram.ofPartition_toPartition]
    rw [Finset.card_eq_one]; refine ⟨nu, ?_⟩
    ext x; rw [Finset.mem_filter, Finset.mem_singleton, hsub_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ YoungDiagram.ofPartition_injective (YoungDiagram.ext (hx.trans hnu.symm)),
      fun hx ↦ ⟨Finset.mem_univ _, hx ▸ hnu⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro nu _ hmem
    have hIc : I.card = m := by
      simpa [YoungDiagram.card_ofPartition] using
        (congrArg Finset.card ((hsub_iff nu).mp hmem)).symm
    omega

/-- Explicit 3-case multiplicity formula for $S^\mu$ in $S^\lambda \otimes S^{(d - 1, 1)}$ for
`2 ≤ d`. -/
theorem spechtKroneckerCoeff_hookPartition_one_cases {d : ℕ} (hd : 2 ≤ d)
    (lam mu : d.Partition) :
    spechtKroneckerCoeff lam (hookPartition d 1) mu =
      if lam = mu then lam.parts.toFinset.card - 1
      else if ((ofPartition lam).cells \ (ofPartition mu).cells).card = 1 then 1
      else 0 := by
  rw [spechtKroneckerCoeff_hookPartition_one hd]
  by_cases h : lam = mu
  · subst h; simp [oneBoxMoveCount_self (by omega) lam]
  · simp [h, oneBoxMoveCount_of_ne (by omega) h]

/-- For `2 ≤ i` and `i + 3 ≤ d`, the Schreyer Specht module $S^{\lambda_{i + 1}}$ occurs with
multiplicity `1` in $S^{\lambda_i} \otimes S^{(d - 1, 1)}$. -/
theorem spechtKroneckerCoeff_schreyerPartition_hookPartition_one_succ {d i : ℕ} (hi : 2 ≤ i)
    (hid : i + 3 ≤ d) :
    spechtKroneckerCoeff (schreyerPartition d i)
      (hookPartition d 1) (schreyerPartition d (i + 1)) = 1 := by
  have hne : schreyerPartition d i ≠ schreyerPartition d (i + 1) := by
    intro h
    have h0 := congrArg (fun p : d.Partition ↦ (ofPartition p).rowLen 0) h
    rw [rowLen_ofPartition_schreyerPartition_zero hi (by omega),
      rowLen_ofPartition_schreyerPartition_zero (by omega) (by omega)] at h0; omega
  have hsdiff :
      (ofPartition (schreyerPartition d i)).cells \
        (ofPartition (schreyerPartition d (i + 1))).cells = {(0, d - i - 1)} := by
    ext ⟨r, c⟩
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      Finset.mem_singleton, Prod.mk.injEq]
    rcases r with _ | _ | r
    · rw [rowLen_ofPartition_schreyerPartition_zero hi (by omega),
        rowLen_ofPartition_schreyerPartition_zero (by omega) (by omega)]; omega
    · rw [rowLen_ofPartition_schreyerPartition_one hi (by omega),
        rowLen_ofPartition_schreyerPartition_one (by omega) (by omega)]; omega
    · rw [rowLen_ofPartition_schreyerPartition_of_two_le hi (by omega) (by omega),
        rowLen_ofPartition_schreyerPartition_of_two_le (by omega) (by omega)
          (by omega)]
      split_ifs <;> simp; omega
  rw [spechtKroneckerCoeff_hookPartition_one_cases (by omega), ite_eq_right hne, hsdiff,
    Finset.card_singleton, ite_eq_left rfl]

/-- For `2 ≤ i` and `i + 2 ≤ d`, characterization of all partitions `mu` occurring with positive
multiplicity in $S^{\lambda_i} \otimes S^{(d - 1, 1)}$. -/
theorem spechtKroneckerCoeff_schreyerPartition_hookPartition_one_pos_iff {d i : ℕ} (hi : 2 ≤ i)
    (hid : i + 2 ≤ d) (mu : d.Partition) :
    0 < spechtKroneckerCoeff (schreyerPartition d i)
        (hookPartition d 1) mu ↔
      (mu = schreyerPartition d i ∧ ¬ (d = 4 ∧ i = 2)) ∨
      (mu ≠ schreyerPartition d i ∧
        ((ofPartition (schreyerPartition d i)).cells \
          (ofPartition mu).cells).card = 1) := by
  rw [spechtKroneckerCoeff_hookPartition_one_cases (by omega)]
  by_cases h : schreyerPartition d i = mu
  · subst h
    have hcard : 1 < (schreyerPartition d i).parts.toFinset.card ↔
        ¬ (d = 4 ∧ i = 2) := by
      rw [schreyerPartition_parts hi hid]
      by_cases hi2 : i = 2
      · subst hi2
        have hfs : ((d - 2) ::ₘ 2 ::ₘ Multiset.replicate (2 - 2) 1).toFinset = {d - 2, 2} := by
          ext x; simp
        rw [hfs]
        by_cases hd4 : d = 4
        · subst hd4; decide
        · rw [Finset.card_pair (by omega : d - 2 ≠ 2)]; simp [hd4]
      · have h1lt : 1 < ((d - i) ::ₘ 2 ::ₘ Multiset.replicate (i - 2) 1).toFinset.card :=
          Finset.one_lt_card.mpr ⟨1, by
            rw [Multiset.mem_toFinset]; right; right
            exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩,
            2, by simp, by decide⟩
        exact ⟨fun _ ↦ by omega, fun _ ↦ h1lt⟩
    simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false, true_and]; omega
  · have hne : mu ≠ schreyerPartition d i := Ne.symm h
    simp only [h, hne, ↓reduceIte, ne_eq, not_false_eq_true, true_and, false_and, false_or]
    split_ifs with hc <;> simp [hc]

/-- For `4 ≤ d`, $S^{(d - 2, 2)}$ occurs with multiplicity `1` in
$S^{(d - 1, 1)} \otimes S^{(d - 1, 1)}$. -/
theorem spechtKroneckerCoeff_hookPartition_one_self_schreyerPartition_two {d : ℕ} (hd : 4 ≤ d) :
    spechtKroneckerCoeff (hookPartition d 1) (hookPartition d 1)
      (schreyerPartition d 2) = 1 := by
  have hne : hookPartition d 1 ≠ schreyerPartition d 2 := by
    intro h
    have h1 := congrArg (fun p : d.Partition ↦ (ofPartition p).rowLen 1) h
    rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl,
      rowLen_ofPartition_schreyerPartition_one le_rfl (by omega)] at h1; simp at h1
  have hsdiff :
      (ofPartition (hookPartition d 1)).cells \
        (ofPartition (schreyerPartition d 2)).cells = {(0, d - 2)} := by
    ext ⟨r, c⟩
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      Finset.mem_singleton, Prod.mk.injEq]
    rcases r with _ | _ | r
    · rw [rowLen_ofPartition_hookPartition_zero (by omega),
        rowLen_ofPartition_schreyerPartition_zero le_rfl (by omega)]; omega
    · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl,
        rowLen_ofPartition_schreyerPartition_one le_rfl (by omega)]; simp; omega
    · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) (by omega),
        rowLen_ofPartition_schreyerPartition_of_two_le le_rfl (by omega) (by omega)]
      simp [show ¬ r + 2 ≤ 1 by omega, show ¬ r + 2 < 2 by omega]
  rw [spechtKroneckerCoeff_hookPartition_one_cases (by omega), ite_eq_right hne, hsdiff,
    Finset.card_singleton, ite_eq_left rfl]

private theorem rowLen_indiscrete (n r : ℕ) :
    (ofPartition (Nat.Partition.indiscrete n)).rowLen r = if r = 0 then n else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [YoungDiagram.rowLen_ofPartition]
  · rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by omega),
      Multiset.sort_singleton]
    rcases r with _ | r <;> simp

private theorem twoRow_partition_ext {d : ℕ} {κ ν : d.Partition}
    (hcolκ : (ofPartition κ).colLen 0 ≤ 2) (hcolν : (ofPartition ν).colLen 0 ≤ 2)
    (h1 : (ofPartition κ).rowLen 1 = (ofPartition ν).rowLen 1) : κ = ν := by
  have hsκ := YoungDiagram.card_eq_sum_range_rowLen (ofPartition κ) hcolκ
  have hsν := YoungDiagram.card_eq_sum_range_rowLen (ofPartition ν) hcolν
  rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hsκ hsν
  apply YoungDiagram.ofPartition_injective; ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  rcases r with _ | _ | r
  · omega
  · rw [h1]
  · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hcolκ.trans (by omega)),
      YoungDiagram.rowLen_eq_zero_iff.mpr (hcolν.trans (by omega))]

private theorem interlacedBy_indiscrete_iff {a b : ℕ} (κ : (a + b).Partition) :
    (ofPartition κ).InterlacedBy (ofPartition (Nat.Partition.indiscrete a)) ↔
      (ofPartition κ).colLen 0 ≤ 2 ∧ (ofPartition κ).rowLen 1 ≤ a ∧
        a ≤ (ofPartition κ).rowLen 0 := by
  rw [YoungDiagram.interlacedBy_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [rowLen_indiscrete, ↓reduceIte, Nat.one_ne_zero] at h0 h1
    have h2 : (ofPartition κ).rowLen 2 = 0 := by simpa using h1.1
    have hcol : (ofPartition κ).colLen 0 ≤ 2 := by
      by_contra hgt
      have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hgt)); omega
    exact ⟨hcol, h0.1, h0.2⟩
  · rintro ⟨hcol, h1, h0⟩ i
    simp only [rowLen_indiscrete]
    rcases i with _ | i
    · exact ⟨h1, h0⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact ⟨by rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hcol.trans (by omega))],
        Nat.zero_le _⟩

private theorem interlace_indiscrete_two_iff {m : ℕ} (κ : (m + 4).Partition) :
    (ofPartition κ).InterlacedBy (ofPartition (Nat.Partition.indiscrete (m + 2))) ↔
      κ = Nat.Partition.indiscrete (m + 4) ∨ κ = hookPartition (m + 4) 1 ∨
        κ = schreyerPartition (m + 4) 2 := by
  have hcol_ind : (ofPartition (Nat.Partition.indiscrete (m + 4))).colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.indiscrete_parts (by omega)]; simp
  have hcol_h1 : (ofPartition (hookPartition (m + 4) 1)).colLen 0 ≤ 2 := by
    rw [colLen_zero_ofPartition_hookPartition (by omega)]
  have hcol_s2 : (ofPartition (schreyerPartition (m + 4) 2)).colLen 0 ≤ 2 := by
    rw [colLen_zero_ofPartition_schreyerPartition le_rfl (by omega)]
  rw [interlacedBy_indiscrete_iff (a := m + 2) (b := 2) κ]
  constructor
  · rintro ⟨hcol, _, h0⟩
    have hs := YoungDiagram.card_eq_sum_range_rowLen (ofPartition κ) hcol
    rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hs
    rcases (by omega : (ofPartition κ).rowLen 1 = 0 ∨ (ofPartition κ).rowLen 1 = 1 ∨
        (ofPartition κ).rowLen 1 = 2) with hr1 | hr1 | hr1
    · exact .inl (twoRow_partition_ext hcol hcol_ind (by rw [hr1, rowLen_indiscrete]; rfl))
    · exact .inr (.inl (twoRow_partition_ext hcol hcol_h1 (by
        rw [hr1, rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; rfl)))
    · exact .inr (.inr (twoRow_partition_ext hcol hcol_s2 (by
        rw [hr1, rowLen_ofPartition_schreyerPartition_one le_rfl (by omega)])))
  · rintro (rfl | rfl | rfl)
    · exact ⟨hcol_ind, by simp, by simp⟩
    · exact ⟨hcol_h1,
        (by rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]; simp),
        (by rw [rowLen_ofPartition_hookPartition_zero (by omega)]; omega)⟩
    · exact ⟨hcol_s2,
        (by rw [rowLen_ofPartition_schreyerPartition_one le_rfl (by omega)]; omega),
        (by rw [rowLen_ofPartition_schreyerPartition_zero le_rfl (by omega)]; omega)⟩

private theorem character_finSumPermHom_res_spechtModule {a b : ℕ}
    (ν : (a + b).Partition) (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    (spechtModule (R := ℚ) ν).character (Equiv.Perm.finSumPermHom a b (σ, τ)) =
      ∑ α : a.Partition, ∑ β : b.Partition,
        (littlewoodRichardsonCoeff α β ν : ℚ) * (spechtChar α σ : ℚ) * (spechtChar β τ : ℚ) := by
  let Rν : FDRep ℚ (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) :=
    (Action.res (FGModuleCat ℚ) (Equiv.Perm.finSumPermHom a b)).obj (spechtModule (R := ℚ) ν)
  have hres : Rν.character (σ, τ) =
      (spechtModule (R := ℚ) ν).character (Equiv.Perm.finSumPermHom a b (σ, τ)) :=
    FDRep.character_actionRes _ _ _
  rw [← hres]
  let c : b.Partition → Equiv.Perm (Fin a) → ℚ := fun β σ₀ ↦
    (b.factorial : ℚ)⁻¹ * ∑ τ' : Equiv.Perm (Fin b), Rν.character (σ₀, τ') * spechtChar β τ'
  have hconjR : ∀ (x₁ y₁ : Equiv.Perm (Fin a)) (x₂ y₂ : Equiv.Perm (Fin b)),
      Rν.character (y₁ * x₁ * y₁⁻¹, y₂ * x₂ * y₂⁻¹) = Rν.character (x₁, x₂) := by
    intro x₁ y₁ x₂ y₂
    simpa only [ClassFunction.ofFDRep_apply, Prod.mk_mul_mk, Prod.inv_mk] using
      ClassFunction.mem_iff.mp (ClassFunction.ofFDRep Rν).property (x₁, x₂) (y₁, y₂)
  have h1 : ∀ σ₀ τ₀, Rν.character (σ₀, τ₀) = ∑ β : b.Partition, c β σ₀ * spechtChar β τ₀ := by
    intro σ₀ τ₀
    let f : ClassFunction ℚ (Equiv.Perm (Fin b)) :=
      ⟨fun τ' ↦ Rν.character (σ₀, τ'), ClassFunction.mem_iff.mpr fun x y ↦ by
        simpa using hconjR σ₀ 1 x y⟩
    simpa [f, c] using eq_sum_spechtChar f τ₀
  have h2 : ∀ β σ₀, c β σ₀ = ∑ α : a.Partition,
      ((a.factorial : ℚ)⁻¹ * ∑ σ' : Equiv.Perm (Fin a), c β σ' * spechtChar α σ') *
        spechtChar α σ₀ := by
    intro β σ₀
    let g : ClassFunction ℚ (Equiv.Perm (Fin a)) :=
      ⟨c β, ClassFunction.mem_iff.mpr fun x y ↦ by
        simp only [c]; congr 1
        exact Finset.sum_congr rfl fun τ' _ ↦ congrArg (· * _) (by simpa using hconjR x y τ' 1)⟩
    simpa [g] using eq_sum_spechtChar g σ₀
  rw [h1 σ τ]; simp_rw [h2 _ σ, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hpair := ClassFunction.characterPairing_ofFDRep_eq_finrank Rν
    (FDRep.of (Representation.externalTensor (spechtModule (R := ℚ) α).ρ
      (spechtModule (R := ℚ) β).ρ))
  rw [finrank_hom_externalTensor_spechtModule_res_finSumPermHom,
    ClassFunction.characterPairing_ofFDRep, Nat.card_prod, Nat.card_perm, Nat.card_perm,
    Nat.card_fin, Nat.card_fin, Nat.cast_mul, Fintype.sum_prod_type] at hpair
  have hcoeff : (a.factorial : ℚ)⁻¹ * ∑ σ' : Equiv.Perm (Fin a), c β σ' * spechtChar α σ' =
      littlewoodRichardsonCoeff α β ν := by
    rw [← hpair]; simp only [c, Finset.mul_sum, mul_inv_rev]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    rw [Prod.inv_mk, FDRep.character_of, Representation.char_externalTensor, FDRep.character_ρ,
      FDRep.character_ρ, ← spechtChar_cast, ← spechtChar_cast, spechtChar_inv, spechtChar_inv]; ring
  rw [hcoeff]

private theorem finrank_hom_res_finSumPermHom_spechtModule {a b : ℕ}
    (lam mu : (a + b).Partition) :
    Module.finrank ℚ
      ((Action.res (FGModuleCat ℚ) (Equiv.Perm.finSumPermHom a b)).obj
          (spechtModule (R := ℚ) mu) ⟶
        (Action.res (FGModuleCat ℚ) (Equiv.Perm.finSumPermHom a b)).obj
          (spechtModule (R := ℚ) lam)) =
      ∑ α : a.Partition, ∑ β : b.Partition,
        littlewoodRichardsonCoeff α β lam * littlewoodRichardsonCoeff α β mu := by
  let Rlam : FDRep ℚ (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) :=
    (Action.res (FGModuleCat ℚ) (Equiv.Perm.finSumPermHom a b)).obj (spechtModule (R := ℚ) lam)
  let Rmu : FDRep ℚ (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) :=
    (Action.res (FGModuleCat ℚ) (Equiv.Perm.finSumPermHom a b)).obj (spechtModule (R := ℚ) mu)
  let E : a.Partition × b.Partition → FDRep ℚ (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) :=
    fun p ↦ FDRep.of (Representation.externalTensor (spechtModule (R := ℚ) p.1).ρ
      (spechtModule (R := ℚ) p.2).ρ)
  have hchar : Rlam.character =
      ∑ p : a.Partition × b.Partition, littlewoodRichardsonCoeff p.1 p.2 lam • (E p).character := by
    funext ⟨σ, τ⟩
    rw [FDRep.character_actionRes, character_finSumPermHom_res_spechtModule,
      Finset.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [E, Pi.smul_apply, nsmul_eq_mul, FDRep.character_of,
      Representation.char_externalTensor, mul_assoc]
    rw [FDRep.character_ρ, FDRep.character_ρ, ← spechtChar_cast, ← spechtChar_cast]
  rw [FDRep.finrank_hom_eq_sum_of_character_eq Rmu hchar, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [finrank_hom_fdrep_comm, finrank_hom_externalTensor_spechtModule_res_finSumPermHom]

private theorem sum_partition_two {M : Type*} [AddCommMonoid M] (f : (2 : ℕ).Partition → M) :
    ∑ β : (2 : ℕ).Partition, f β =
      f (Nat.Partition.indiscrete 2) + f (TauCeti.Nat.Partition.ones 2) := by
  have hne : Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := fun h ↦ by
    have hc := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  refine Fintype.sum_eq_add _ _ hne fun β hβ ↦ ?_; exfalso
  have hcol : (ofPartition β).colLen 0 ≤ 2 := by
    by_contra hgt
    have hsub : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × ℕ)) ⊆ (ofPartition β).cells := fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have hc : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × ℕ)).card ≤ (ofPartition β).card :=
      Finset.card_le_card hsub
    rw [YoungDiagram.card_ofPartition] at hc; simp at hc
  have hs := YoungDiagram.card_eq_sum_range_rowLen (ofPartition β) hcol
  rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hs
  have hr := (ofPartition β).rowLen_anti 0 1 (by omega)
  rcases (by omega : (ofPartition β).rowLen 1 = 0 ∨ (ofPartition β).rowLen 1 = 1) with h0 | h1
  · exact hβ.1 (twoRow_partition_ext hcol (by
      rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.indiscrete_parts (by decide)]; simp)
      (by rw [h0, rowLen_indiscrete]; rfl))
  · exact hβ.2 (twoRow_partition_ext hcol (by
      rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts]; simp) (by
      rw [h1, ← hookPartition_sub_one (by decide : 1 ≤ 2),
        rowLen_ofPartition_hookPartition_of_pos (by decide) le_rfl]; rfl))

private theorem finrank_hom_res_finBlockSubgroup_two {m : ℕ} (lam mu : (m + 2).Partition) :
    Module.finrank ℚ
      ((Equiv.Perm.finBlockSubgroup m 2).resFDRep (spechtModule (R := ℚ) mu) ⟶
        (Equiv.Perm.finBlockSubgroup m 2).resFDRep (spechtModule (R := ℚ) lam)) =
      ∑ alpha : m.Partition,
        ((if (ofPartition lam).InterlacedBy (ofPartition alpha) then 1 else 0) *
          (if (ofPartition mu).InterlacedBy (ofPartition alpha) then 1 else 0) +
         (if (ofPartition lam).IsVerticalStrip (ofPartition alpha) then 1 else 0) *
          (if (ofPartition mu).IsVerticalStrip (ofPartition alpha) then 1 else 0)) := by
  let H := Equiv.Perm.finBlockSubgroup m 2
  let e := (Equiv.Perm.finSumPermRangeEquiv m 2).toMonoidHom
  have hsub : H.subtype.comp e = Equiv.Perm.finSumPermHom m 2 := by ext p i; simp [e]
  have hact : ∀ ν : (m + 2).Partition,
      (Action.res (FGModuleCat ℚ) e).obj (H.resFDRep (spechtModule (R := ℚ) ν)) =
        (Action.res (FGModuleCat ℚ) (Equiv.Perm.finSumPermHom m 2)).obj
          (spechtModule (R := ℚ) ν) := fun ν ↦ by
    change ((Action.res (FGModuleCat ℚ) e).obj
      ((Action.res (FGModuleCat ℚ) H.subtype).obj (spechtModule (R := ℚ) ν))) = _
    rw [← Functor.comp_obj, ← MonoidHom.actionRes_comp, hsub]
  rw [← MonoidHom.finrank_hom_actionRes_of_surjective e
    (Equiv.Perm.finSumPermRangeEquiv m 2).surjective, hact mu, hact lam,
    finrank_hom_res_finSumPermHom_spechtModule]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [sum_partition_two]
  simp_rw [← finrank_hom_spechtModule_outerTensorInd,
    finrank_hom_spechtModule_outerTensorInd_indiscrete,
    finrank_hom_spechtModule_outerTensorInd_ones]

private theorem card_two_step_eq_sum_interlaced_add_vertical {m : ℕ}
    (lam : (m + 2).Partition) (alpha : m.Partition) :
    ((Finset.univ.filter fun nu : (m + 1).Partition ↦
        ofPartition alpha ≤ ofPartition nu ∧ ofPartition nu ≤ ofPartition lam).card) =
      (if (ofPartition lam).InterlacedBy (ofPartition alpha) then 1 else 0) +
        (if (ofPartition lam).IsVerticalStrip (ofPartition alpha) then 1 else 0) := by
  have hfin : ∀ σ : Equiv.Perm (Fin m), Equiv.Perm.finSumPermHom m 2 (σ, 1) =
      Equiv.Perm.finCastSuccHom (m + 1) (Equiv.Perm.finCastSuccHom m σ) := fun σ ↦ by
    ext i; cases i using Fin.addCases with
    | left a =>
      have ha : Fin.castAdd 2 a = a.castSucc.castSucc := Fin.ext rfl
      rw [Equiv.Perm.finSumPermHom_apply, Equiv.Perm.finSumPerm_apply_castAdd, ha,
        Equiv.Perm.finCastSuccHom_apply_castSucc, Equiv.Perm.finCastSuccHom_apply_castSucc]; rfl
    | right b =>
      fin_cases b
      · have h0 : Fin.natAdd m (0 : Fin 2) = (Fin.last m).castSucc := Fin.ext (by simp)
        rw [Equiv.Perm.finSumPermHom_apply, Equiv.Perm.finSumPerm_apply_natAdd]
        exact congrArg Fin.val (by
          change Fin.natAdd m (0 : Fin 2) =
            (Equiv.Perm.finCastSuccHom (m + 1) (Equiv.Perm.finCastSuccHom m σ))
              (Fin.natAdd m (0 : Fin 2))
          rw [h0, Equiv.Perm.finCastSuccHom_apply_castSucc, Equiv.Perm.finCastSuccHom_apply_last])
      · have h1 : Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) := Fin.ext (by simp)
        rw [Equiv.Perm.finSumPermHom_apply, Equiv.Perm.finSumPerm_apply_natAdd]
        exact congrArg Fin.val (by
          change Fin.natAdd m (1 : Fin 2) =
            (Equiv.Perm.finCastSuccHom (m + 1) (Equiv.Perm.finCastSuccHom m σ))
              (Fin.natAdd m (1 : Fin 2))
          rw [h1, Equiv.Perm.finCastSuccHom_apply_last])
  have hfun := congrFun (eq_of_sum_spechtChar_eq
    (fun kap ↦ ((Finset.univ.filter fun nu : (m + 1).Partition ↦
      ofPartition kap ≤ ofPartition nu ∧ ofPartition nu ≤ ofPartition lam).card : ℚ))
    (fun kap ↦ (((if (ofPartition lam).InterlacedBy (ofPartition kap) then 1 else 0) +
      (if (ofPartition lam).IsVerticalStrip (ofPartition kap) then 1 else 0) : ℕ) : ℚ))
    (fun σ ↦ by
      have hL : (spechtModule (R := ℚ) lam).character (Equiv.Perm.finSumPermHom m 2 (σ, 1)) =
          ∑ kap : m.Partition, ((Finset.univ.filter fun nu : (m + 1).Partition ↦
            ofPartition kap ≤ ofPartition nu ∧ ofPartition nu ≤ ofPartition lam).card : ℚ) *
            (spechtChar kap σ : ℚ) := by
        rw [hfin σ]
        have h1 := character_res_spechtModule_finCastSuccHom lam (Equiv.Perm.finCastSuccHom m σ)
        rw [FDRep.character_actionRes] at h1; rw [h1, Finset.sum_filter]
        have hpush : ∑ nu : (m + 1).Partition,
              (if ofPartition nu ≤ ofPartition lam then
                (spechtModule (R := ℚ) nu).character (Equiv.Perm.finCastSuccHom m σ) else 0) =
            ∑ nu : (m + 1).Partition, ∑ kap : m.Partition,
              if ofPartition kap ≤ ofPartition nu ∧ ofPartition nu ≤ ofPartition lam then
                (spechtChar kap σ : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun nu _ ↦ ?_
          have h2 := character_res_spechtModule_finCastSuccHom nu σ
          rw [FDRep.character_actionRes] at h2
          rw [h2, Finset.sum_filter]; simp_rw [← spechtChar_cast]
          by_cases h1' : ofPartition nu ≤ ofPartition lam <;> simp [h1']
        rw [hpush, Finset.sum_comm]
        refine Finset.sum_congr rfl fun kap _ ↦ ?_
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul]
        exact Finset.sum_congr rfl fun nu _ ↦ by split_ifs <;> simp
      rw [← hL, character_finSumPermHom_res_spechtModule]
      refine Finset.sum_congr rfl fun kap _ ↦ ?_
      rw [sum_partition_two]
      simp_rw [← finrank_hom_spechtModule_outerTensorInd,
        finrank_hom_spechtModule_outerTensorInd_indiscrete,
        finrank_hom_spechtModule_outerTensorInd_ones, spechtChar_indiscrete, spechtChar_ones,
        Equiv.Perm.sign_one]; simp [add_mul])) alpha
  exact_mod_cast hfun

/-- Number of sequential two-box paths `μ → ν → α → ν' → λ` (`d_{μλ}`), guarded by `0` when
`d < 2`. -/
noncomputable def twoBoxSeqCount {d : ℕ} (lam mu : d.Partition) : ℕ :=
  if 2 ≤ d then ∑ alpha : (d - 2).Partition,
    (Finset.univ.filter fun nu : (d - 1).Partition ↦
      ofPartition alpha ≤ ofPartition nu ∧ ofPartition nu ≤ ofPartition lam).card *
    (Finset.univ.filter fun nu' : (d - 1).Partition ↦
      ofPartition alpha ≤ ofPartition nu' ∧ ofPartition nu' ≤ ofPartition mu).card
  else 0

/-- Defining equation for `PaperLib.RepresentationTheory.Symmetric.twoBoxSeqCount`. -/
theorem twoBoxSeqCount_def {d : ℕ} (lam mu : d.Partition) :
    twoBoxSeqCount lam mu = if 2 ≤ d then ∑ alpha : (d - 2).Partition,
      (Finset.univ.filter fun nu : (d - 1).Partition ↦
        ofPartition alpha ≤ ofPartition nu ∧ ofPartition nu ≤ ofPartition lam).card *
      (Finset.univ.filter fun nu' : (d - 1).Partition ↦
        ofPartition alpha ≤ ofPartition nu' ∧ ofPartition nu' ≤ ofPartition mu).card
    else 0 := (rfl)

/-- Number of partitions `α ⊢ d - 2` where `lam / α` and `mu / α` are 2-box dominoes of the same
orientation (`e_{μλ}`), guarded by `0` when `d < 2`. -/
noncomputable def twoBoxSameOrientCount {d : ℕ} (lam mu : d.Partition) : ℕ :=
  if 2 ≤ d then (Finset.univ.filter fun α : (d - 2).Partition ↦
    ((ofPartition lam).InterlacedBy (ofPartition α) ∧ ¬ (ofPartition lam).IsVerticalStrip
        (ofPartition α) ∧ (ofPartition mu).InterlacedBy (ofPartition α) ∧
        ¬ (ofPartition mu).IsVerticalStrip (ofPartition α)) ∨
    ((ofPartition lam).IsVerticalStrip (ofPartition α) ∧ ¬ (ofPartition lam).InterlacedBy
        (ofPartition α) ∧ (ofPartition mu).IsVerticalStrip (ofPartition α) ∧
        ¬ (ofPartition mu).InterlacedBy (ofPartition α))).card else 0

/-- Defining equation for `PaperLib.RepresentationTheory.Symmetric.twoBoxSameOrientCount`. -/
theorem twoBoxSameOrientCount_def {d : ℕ} (lam mu : d.Partition) :
    twoBoxSameOrientCount lam mu = if 2 ≤ d then (Finset.univ.filter fun α : (d - 2).Partition ↦
      ((ofPartition lam).InterlacedBy (ofPartition α) ∧ ¬ (ofPartition lam).IsVerticalStrip
          (ofPartition α) ∧ (ofPartition mu).InterlacedBy (ofPartition α) ∧
          ¬ (ofPartition mu).IsVerticalStrip (ofPartition α)) ∨
      ((ofPartition lam).IsVerticalStrip (ofPartition α) ∧ ¬ (ofPartition lam).InterlacedBy
          (ofPartition α) ∧ (ofPartition mu).IsVerticalStrip (ofPartition α) ∧
          ¬ (ofPartition mu).InterlacedBy (ofPartition α))).card else 0 := (rfl)

/-- Number of partitions `α ⊢ d - 2` where `lam / α` and `mu / α` are 2-box dominoes of opposite
orientations (`e'_{μλ}`), guarded by `0` when `d < 2`. -/
noncomputable def twoBoxOppOrientCount {d : ℕ} (lam mu : d.Partition) : ℕ :=
  if 2 ≤ d then (Finset.univ.filter fun α : (d - 2).Partition ↦
    ((ofPartition lam).InterlacedBy (ofPartition α) ∧ ¬ (ofPartition lam).IsVerticalStrip
        (ofPartition α) ∧ (ofPartition mu).IsVerticalStrip (ofPartition α) ∧
        ¬ (ofPartition mu).InterlacedBy (ofPartition α)) ∨
    ((ofPartition lam).IsVerticalStrip (ofPartition α) ∧ ¬ (ofPartition lam).InterlacedBy
        (ofPartition α) ∧ (ofPartition mu).InterlacedBy (ofPartition α) ∧
        ¬ (ofPartition mu).IsVerticalStrip (ofPartition α))).card else 0

/-- Defining equation for `PaperLib.RepresentationTheory.Symmetric.twoBoxOppOrientCount`. -/
theorem twoBoxOppOrientCount_def {d : ℕ} (lam mu : d.Partition) :
    twoBoxOppOrientCount lam mu = if 2 ≤ d then (Finset.univ.filter fun α : (d - 2).Partition ↦
      ((ofPartition lam).InterlacedBy (ofPartition α) ∧ ¬ (ofPartition lam).IsVerticalStrip
          (ofPartition α) ∧ (ofPartition mu).IsVerticalStrip (ofPartition α) ∧
          ¬ (ofPartition mu).InterlacedBy (ofPartition α)) ∨
      ((ofPartition lam).IsVerticalStrip (ofPartition α) ∧ ¬ (ofPartition lam).InterlacedBy
          (ofPartition α) ∧ (ofPartition mu).InterlacedBy (ofPartition α) ∧
          ¬ (ofPartition mu).IsVerticalStrip (ofPartition α))).card else 0 := (rfl)

private theorem character_indFDRep_trivial_finBlockSubgroup_two {m : ℕ}
    (σ : Equiv.Perm (Fin (m + 4))) :
    (indFDRep (FDRep.of (Representation.trivial ℚ
      (Equiv.Perm.finBlockSubgroup (m + 2) 2) ℚ))).character σ =
      (spechtChar (Nat.Partition.indiscrete (m + 4)) σ : ℚ) +
        (spechtChar (hookPartition (m + 4) 1) σ : ℚ) +
        (spechtChar (schreyerPartition (m + 4) 2) σ : ℚ) := by
  have houter : (indFDRep (FDRep.of (Representation.trivial ℚ
      (Equiv.Perm.finBlockSubgroup (m + 2) 2) ℚ))).character σ =
      (FDRep.outerTensorInd (spechtModule (R := ℚ) (Nat.Partition.indiscrete (m + 2)))
        (spechtModule (R := ℚ) (Nat.Partition.indiscrete 2))).character σ := by
    rw [FDRep.character_outerTensorInd, ClassFunction.outerIndProd_apply,
      ← Subgroup.indClassFun_ofFDRep_character, FDRep.character_of]
    congr 1; funext s
    rw [ClassFunction.comap_apply, ClassFunction.externalProd_apply, ClassFunction.ofFDRep_apply,
      ClassFunction.ofFDRep_apply, ← spechtChar_cast, ← spechtChar_cast, spechtChar_indiscrete,
      spechtChar_indiscrete, Representation.char_trivial]; simp
  rw [houter, FDRep.character_outerTensorInd,
    congrArg (fun f : ClassFunction ℚ _ ↦ f.val σ)
      (outerIndProd_spechtModule_indiscrete_eq_sum (a := m + 2) (b := 2)
        (Nat.Partition.indiscrete (m + 2)))]
  simp_rw [Submodule.coe_sum, Finset.sum_apply, ClassFunction.ofFDRep_apply, ← spechtChar_cast]
  have hne : ∀ {p q : (m + 4).Partition}, (ofPartition p).rowLen 1 ≠ (ofPartition q).rowLen 1 →
      p ≠ q := fun h heq ↦ h (congrArg (fun x : (m + 4).Partition ↦ (ofPartition x).rowLen 1) heq)
  have hne1 : Nat.Partition.indiscrete (m + 4) ≠ hookPartition (m + 4) 1 :=
    hne (by
      rw [rowLen_indiscrete,
        rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl]
      simp)
  have hne2 : Nat.Partition.indiscrete (m + 4) ≠ schreyerPartition (m + 4) 2 :=
    hne (by
      rw [rowLen_indiscrete,
        rowLen_ofPartition_schreyerPartition_one le_rfl (by omega)]
      simp)
  have hne3 : hookPartition (m + 4) 1 ≠
      schreyerPartition (m + 4) 2 :=
    hne (by
      rw [rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl,
        rowLen_ofPartition_schreyerPartition_one le_rfl (by omega)]
      simp)
  have hsub : Finset.univ =
      ({⟨Nat.Partition.indiscrete (m + 4), (interlace_indiscrete_two_iff _).mpr (.inl rfl)⟩,
        ⟨hookPartition (m + 4) 1,
          (interlace_indiscrete_two_iff _).mpr (.inr (.inl rfl))⟩,
        ⟨schreyerPartition (m + 4) 2,
          (interlace_indiscrete_two_iff _).mpr (.inr (.inr rfl))⟩} :
        Finset {κ : (m + 4).Partition //
          (ofPartition κ).InterlacedBy (ofPartition (Nat.Partition.indiscrete (m + 2)))}) := by
    ext ⟨κ, hκ⟩; simp [(interlace_indiscrete_two_iff κ).mp hκ]
  rw [hsub, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton]; ring

/-- For `4 ≤ d`, twice the multiplicity of $S^\mu$ in $S^\lambda \otimes S^{(d - 2, 2)}$ equals
$-2 c_{\mu\lambda} + d_{\mu\lambda} + e_{\mu\lambda} - e'_{\mu\lambda}$. -/
theorem two_mul_spechtKroneckerCoeff_schreyerPartition_two {d : ℕ} (hd : 4 ≤ d)
    (lam mu : d.Partition) :
    2 * (spechtKroneckerCoeff lam (schreyerPartition d 2) mu : ℤ) =
      -2 * (oneBoxMoveCount lam mu : ℤ) +
        ((twoBoxSeqCount lam mu : ℤ) + (twoBoxSameOrientCount lam mu : ℤ) -
          (twoBoxOppOrientCount lam mu : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let H := Equiv.Perm.finBlockSubgroup (m + 2) 2
  have hsum := finrank_hom_spechtModule_tprod_of_character
    (indFDRep (FDRep.of (Representation.trivial ℚ H ℚ))).ρ
    (fun κ ↦ (if κ = Nat.Partition.indiscrete (m + 4) then 1 else 0) +
      (if κ = hookPartition (m + 4) 1 then 1 else 0) +
      (if κ = schreyerPartition (m + 4) 2 then 1 else 0))
    (fun σ ↦ by
      rw [FDRep.character_ρ, character_indFDRep_trivial_finBlockSubgroup_two σ]
      simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])
    lam mu
  rw [finrank_hom_spechtModule_tprod_indTrivial H lam mu,
    finrank_hom_res_finBlockSubgroup_two] at hsum
  let S : ℕ := ∑ alpha : (m + 2).Partition,
    ((if (ofPartition lam).InterlacedBy (ofPartition alpha) then 1 else 0) *
      (if (ofPartition mu).InterlacedBy (ofPartition alpha) then 1 else 0) +
     (if (ofPartition lam).IsVerticalStrip (ofPartition alpha) then 1 else 0) *
      (if (ofPartition mu).IsVerticalStrip (ofPartition alpha) then 1 else 0))
  change S = _ at hsum
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, spechtKroneckerCoeff_comm_left lam (Nat.Partition.indiscrete _),
    spechtKroneckerCoeff_indiscrete_left] at hsum
  have h1 := spechtKroneckerCoeff_hookPartition_one (by omega : 2 ≤ m + 4) lam mu
  have h1_le : (if lam = mu then 1 else 0) ≤ oneBoxMoveCount lam mu := by
    split_ifs with h
    · subst h; rw [oneBoxMoveCount_self (by omega)]
      have hne_parts : lam.parts ≠ 0 := fun hz ↦ by
        have := lam.parts_sum; rw [hz, Multiset.sum_zero] at this; omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne_parts
      exact Finset.card_pos.mpr ⟨x, Multiset.mem_toFinset.mpr hx⟩
    · exact Nat.zero_le _
  have hSZ : (S : ℤ) = (oneBoxMoveCount lam mu : ℤ) +
      (spechtKroneckerCoeff lam (schreyerPartition (m + 4) 2) mu : ℤ) := by
    exact_mod_cast (by omega : S = oneBoxMoveCount lam mu +
      spechtKroneckerCoeff lam (schreyerPartition (m + 4) 2) mu)
  have hZ : (twoBoxSeqCount lam mu : ℤ) + (twoBoxSameOrientCount lam mu : ℤ) -
      (twoBoxOppOrientCount lam mu : ℤ) = 2 * (S : ℤ) := by
    dsimp only [S]
    rw [twoBoxSeqCount_def, twoBoxSameOrientCount_def, twoBoxOppOrientCount_def,
      ite_eq_left (by omega : 2 ≤ m + 4), ite_eq_left (by omega : 2 ≤ m + 4),
      ite_eq_left (by omega : 2 ≤ m + 4)]
    have hstep : ∀ (p : (m + 4).Partition) (α : (m + 4 - 2).Partition),
        (Finset.univ.filter fun nu : (m + 4 - 1).Partition ↦
          ofPartition α ≤ ofPartition nu ∧ ofPartition nu ≤ ofPartition p).card =
        (if (ofPartition p).InterlacedBy (ofPartition α) then 1 else 0) +
          (if (ofPartition p).IsVerticalStrip (ofPartition α) then 1 else 0) :=
      fun p α ↦ card_two_step_eq_sum_interlaced_add_vertical (m := m + 2) p α
    simp only [hstep, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases h1' : (ofPartition lam).InterlacedBy (ofPartition α) <;>
      by_cases h2' : (ofPartition lam).IsVerticalStrip (ofPartition α) <;>
      by_cases h3' : (ofPartition mu).InterlacedBy (ofPartition α) <;>
      by_cases h4' : (ofPartition mu).IsVerticalStrip (ofPartition α) <;>
      simp only [h1', h2', h3', h4', and_true, and_false, or_true, or_false,
        not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
  omega

/-- For `4 ≤ d`, the multiplicity of $S^\mu$ in $S^\lambda \otimes S^{(d - 2, 2)}$ equals
$-c_{\mu\lambda} + \frac{1}{2}(d_{\mu\lambda} + e_{\mu\lambda} - e'_{\mu\lambda})$. -/
theorem spechtKroneckerCoeff_schreyerPartition_two {d : ℕ} (hd : 4 ≤ d)
    (lam mu : d.Partition) :
    (spechtKroneckerCoeff lam (schreyerPartition d 2) mu : ℤ) =
      -(oneBoxMoveCount lam mu : ℤ) +
        ((twoBoxSeqCount lam mu : ℤ) + (twoBoxSameOrientCount lam mu : ℤ) -
          (twoBoxOppOrientCount lam mu : ℤ)) / 2 := by
  have h := two_mul_spechtKroneckerCoeff_schreyerPartition_two hd lam mu; omega

/-- Negative witness for `spechtKroneckerCoeff_schreyerPartition_hookPartition_one_pos_iff` at
`d = 4, i = 2`: $S^{(2, 2)}$ has multiplicity `0` in $S^{(2, 2)} \otimes S^{(3, 1)}$. -/
theorem spechtKroneckerCoeff_schreyerPartition_four_two_hookPartition_one_self :
    spechtKroneckerCoeff (schreyerPartition 4 2)
      (hookPartition 4 1) (schreyerPartition 4 2) = 0 := by
  have h := (spechtKroneckerCoeff_schreyerPartition_hookPartition_one_pos_iff
    (d := 4) (i := 2) le_rfl le_rfl (schreyerPartition 4 2)).not.mpr (by simp)
  omega

/-- Positive witness for `spechtKroneckerCoeff` with `(d - 2, 2)` at `d = 4`: $S^{(2, 2)}$
occurs with multiplicity `1` in $S^{(4)} \otimes S^{(2, 2)}$. -/
theorem spechtKroneckerCoeff_indiscrete_four_schreyerPartition_two_self :
    spechtKroneckerCoeff (Nat.Partition.indiscrete 4)
      (schreyerPartition 4 2) (schreyerPartition 4 2) = 1 := by
  simp [spechtKroneckerCoeff_indiscrete_left]

/-- Negative witness for `spechtKroneckerCoeff` with `(d - 2, 2)` at `d = 4`: $S^{(3, 1)}$
has multiplicity `0` in $S^{(4)} \otimes S^{(2, 2)}$. -/
theorem spechtKroneckerCoeff_indiscrete_four_schreyerPartition_two_hookPartition_one :
    spechtKroneckerCoeff (Nat.Partition.indiscrete 4)
      (schreyerPartition 4 2) (hookPartition 4 1) = 0 := by
  have hne : schreyerPartition 4 2 ≠ hookPartition 4 1 := by
    intro h
    have h1 := congrArg (fun p : (4 : ℕ).Partition ↦ (ofPartition p).rowLen 1) h
    rw [rowLen_ofPartition_schreyerPartition_one le_rfl (by omega),
      rowLen_ofPartition_hookPartition_of_pos (by omega) le_rfl] at h1
    simp at h1
  simp [spechtKroneckerCoeff_indiscrete_left, hne]

end PaperLib.RepresentationTheory.Symmetric
