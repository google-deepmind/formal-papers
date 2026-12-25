/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChipFiring.CriticalGroup
public import PaperLib.Combinatorics.SimpleGraph.WheelCriticalGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generators of Odd Wheel Critical Groups (Biggs's Theorem)

This module connects `SimpleGraph.wheelCriticalGroup n` (defined as the integer cokernel of
`wheelReducedLaplacian n` in `PaperLib.Combinatorics.SimpleGraph.WheelCriticalGroup`) with the
graph critical group `(wheelGraph n).criticalGroup` from
`PaperLib.Combinatorics.ChipFiring.CriticalGroup`, and proves Biggs's generator theorem (1999)
for odd wheel graphs `W_{2r+1}` (`r ≥ 1`): the cyclic rim configuration `g(v) = 1` at `v = ±r`
and `g(v) = 2` elsewhere, together with its one-step cyclic shift `v ↦ g(v - 1)`, generates the
entire critical group `wheelCriticalGroup (2 * r + 1) ≃+ (wheelGraph (2 * r + 1)).criticalGroup`.

Reference: N. L. Biggs, *Chip-firing and the critical group of a graph*, J. Algebraic Combin.
**9** (1999), no. 1, 25–45.

## Main declarations

- `SimpleGraph.wheelLiftDegZero`: zero-sum extension
  `(Fin n → ℤ) →+ degZeroDivisors (Option (Fin n))`
  setting the hub coordinate to `-∑ i, v i`.
- `SimpleGraph.wheelCriticalGroupEquivCriticalGroup`: canonical additive isomorphism
  `wheelCriticalGroup n ≃+ (wheelGraph n).criticalGroup`.
- `SimpleGraph.adjacentPairWheelGen`, `SimpleGraph.biggsWheelGen`: Biggs's cyclic rim
  configurations (`1` at two adjacent rim vertices, `2` elsewhere).
- `SimpleGraph.addSubgroup_closure_adjacentPairWheelGen_eq_top`,
  `SimpleGraph.addSubgroup_closure_biggsWheelGen_eq_top`,
  `SimpleGraph.addSubgroup_closure_biggsWheelGen_criticalGroup_eq_top`: generation of the full
  critical group for every odd `n = 2 * r + 1 ≥ 3`.
- `SimpleGraph.addSubgroup_closure_biggsWheelGen_fin3_witness`,
  `SimpleGraph.not_addSubgroup_closure_adjacentPairWheelGen_eq_top_fin4`: concrete positive
  witness on `W₃` and sharpness obstruction on even `W₄` (order `45`, index-`5` subgroup).

## References

* Krisztián Dsupin, Szabolcs Tengely, *Discrete logarithm problem in some families of sandpile
  groups*, arXiv:2011.08296 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Matrix

/-! ### 1. Bridge between `wheelCriticalGroup` and `PaperLib.Combinatorics.ChipFiring.criticalGroup`
-/

section CriticalGroupBridge

/-- Extend a rim divisor `v : Fin n → ℤ` to a degree-zero divisor on `Option (Fin n)` by placing
`- ∑ i, v i` at the hub vertex `none`. -/
def wheelLiftDegZero (n : ℕ) : (Fin n → ℤ) →+ degZeroDivisors (Option (Fin n)) where
  toFun v := ⟨Option.elim' (-∑ i : Fin n, v i) v, by
    rw [mem_degZeroDivisors_iff, divisorDeg_def, Fintype.sum_option]
    simp⟩
  map_zero' := Subtype.ext <| funext fun x ↦ by cases x <;> simp
  map_add' u v := Subtype.ext <| funext fun x ↦ by
    cases x <;> simp [Finset.sum_add_distrib]; ring

theorem wheelLiftDegZero_def (n : ℕ) (v : Fin n → ℤ) :
    (wheelLiftDegZero n v).val = Option.elim' (-∑ i : Fin n, v i) v := by rfl

@[simp, grind =]
theorem wheelLiftDegZero_apply_none (n : ℕ) (v : Fin n → ℤ) :
    (wheelLiftDegZero n v).val none = -∑ i : Fin n, v i := by rfl

@[simp, grind =]
theorem wheelLiftDegZero_apply_some (n : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    (wheelLiftDegZero n v).val (some i) = v i := by rfl

private lemma lapMatrix_wheelGraph_elim_zero {n : ℕ} (u : Fin n → ℤ) :
    (wheelGraph n).lapMatrix ℤ *ᵥ Option.elim' 0 u =
      (wheelLiftDegZero n (wheelReducedLaplacian n *ᵥ u)).val := by
  have hs : ∀ i : Fin n,
      ((wheelGraph n).lapMatrix ℤ *ᵥ Option.elim' 0 u) (some i) =
        (wheelReducedLaplacian n *ᵥ u) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Option.elim'_none, mul_zero,
      zero_add, Option.elim'_some, wheelReducedLaplacian_def, Matrix.submatrix_apply]
  ext x; cases x with
  | some i => exact hs i
  | none =>
    have h0 := (wheelGraph n).sum_lapMatrix_mulVec_eq_zero (Option.elim' 0 u)
    rw [Fintype.sum_option] at h0
    simp_rw [hs] at h0
    rw [wheelLiftDegZero_apply_none]
    linarith

private lemma wheelReducedLaplacian_mulVec_of_lapMatrix {n : ℕ} (w : Option (Fin n) → ℤ) :
    wheelReducedLaplacian n *ᵥ (fun i ↦ w (some i) - w none) =
      fun i ↦ ((wheelGraph n).lapMatrix ℤ *ᵥ w) (some i) := by
  have hL : (wheelGraph n).lapMatrix ℤ *ᵥ (w - fun _ ↦ w none) =
      (wheelGraph n).lapMatrix ℤ *ᵥ w := by
    rw [Matrix.mulVec_sub, (wheelGraph n).lapMatrix_mulVec_const_eq_zero, sub_zero]
  ext i
  calc (wheelReducedLaplacian n *ᵥ fun i ↦ w (some i) - w none) i
      = ((wheelGraph n).lapMatrix ℤ *ᵥ Option.elim' 0 (fun i ↦ w (some i) - w none)) (some i) := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Option.elim'_none, mul_zero,
            zero_add, Option.elim'_some, wheelReducedLaplacian_def, Matrix.submatrix_apply]
    _ = ((wheelGraph n).lapMatrix ℤ *ᵥ (w - fun _ ↦ w none)) (some i) := by
          congr 2; ext x; cases x <;> simp
    _ = ((wheelGraph n).lapMatrix ℤ *ᵥ w) (some i) := by rw [hL]

/-- Canonical additive equivalence between `wheelCriticalGroup n` (the cokernel of
`wheelReducedLaplacian n`) and `(wheelGraph n).criticalGroup`. -/
noncomputable def wheelCriticalGroupEquivCriticalGroup (n : ℕ) :
    wheelCriticalGroup n ≃+ (PaperLib.Combinatorics.ChipFiring.criticalGroup (wheelGraph n)) := by
  let hconn := wheelGraph_connected n
  let base : (Fin n → ℤ) →+ (PaperLib.Combinatorics.ChipFiring.criticalGroup (wheelGraph n)) :=
    hconn.toCriticalGroup.comp (wheelLiftDegZero n)
  let fwd : wheelCriticalGroup n →+ (PaperLib.Combinatorics.ChipFiring.criticalGroup (wheelGraph n))
    :=
    QuotientAddGroup.lift (LinearMap.range (wheelReducedLaplacian n).mulVecLin).toAddSubgroup
      base fun v hv ↦ by
      rcases hv with ⟨u, hu⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, hconn.toCriticalGroup_eq_zero_iff,
        (wheelGraph n).divisorEquiv_zero_iff_mem_range_lapMatrix]
      refine ⟨Option.elim' 0 u, ?_⟩
      rw [Matrix.mulVecLin_apply] at hu ⊢
      rw [lapMatrix_wheelGraph_elim_zero, hu]
  have hinj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change base v = 0 at hq
      rw [AddMonoidHom.comp_apply, hconn.toCriticalGroup_eq_zero_iff,
        (wheelGraph n).divisorEquiv_zero_iff_mem_range_lapMatrix] at hq
      rcases hq with ⟨w, hw⟩
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
      refine ⟨fun i ↦ w (some i) - w none, ?_⟩
      rw [Matrix.mulVecLin_apply] at hw ⊢
      rw [wheelReducedLaplacian_mulVec_of_lapMatrix, hw]
      ext i; rfl
  have hsurj : Function.Surjective fwd := fun y ↦ by
    obtain ⟨D, rfl⟩ := hconn.toCriticalGroup_surjective y
    refine ⟨Submodule.Quotient.mk (fun i ↦ D.val (some i)), ?_⟩
    change hconn.toCriticalGroup (wheelLiftDegZero n (fun i ↦ D.val (some i))) =
      hconn.toCriticalGroup D
    congr 1
    apply Subtype.ext
    ext x
    cases x with
    | some i => rfl
    | none =>
      have hdeg := D.property
      rw [mem_degZeroDivisors_iff, divisorDeg_def, Fintype.sum_option] at hdeg
      rw [wheelLiftDegZero_apply_none]
      linarith
  exact AddEquiv.ofBijective fwd ⟨hinj, hsurj⟩

@[simp, grind =]
theorem wheelCriticalGroupEquivCriticalGroup_mk (n : ℕ) (v : Fin n → ℤ) :
    wheelCriticalGroupEquivCriticalGroup n (Submodule.Quotient.mk v) =
      (wheelGraph_connected n).toCriticalGroup (wheelLiftDegZero n v) := by rfl

@[simp, grind =]
theorem wheelCriticalGroupEquivCriticalGroup_symm_toCriticalGroup (n : ℕ)
    (D : degZeroDivisors (Option (Fin n))) :
    (wheelCriticalGroupEquivCriticalGroup n).symm ((wheelGraph_connected n).toCriticalGroup D) =
      Submodule.Quotient.mk (fun i ↦ D.val (some i)) := by
  apply (wheelCriticalGroupEquivCriticalGroup n).injective
  rw [AddEquiv.apply_symm_apply, wheelCriticalGroupEquivCriticalGroup_mk]
  congr 1; apply Subtype.ext; ext x
  cases x with
  | some i => rfl
  | none =>
    have hdeg := D.property
    rw [mem_degZeroDivisors_iff, divisorDeg_def, Fintype.sum_option] at hdeg
    rw [wheelLiftDegZero_apply_none]; linarith

end CriticalGroupBridge

/-! ### 2. Biggs's generators for odd wheel graphs -/

section BiggsGenerators

/-- Rim divisor having `1` at the adjacent pair `k` and `k + 1` in `Fin n` and `2` at all
other rim vertices. -/
def adjacentPairWheelGen (n : ℕ) [NeZero n] (k : Fin n) : Fin n → ℤ :=
  fun j ↦ if j = k ∨ j = k + 1 then 1 else 2

theorem adjacentPairWheelGen_def (n : ℕ) [NeZero n] (k : Fin n) :
    adjacentPairWheelGen n k = fun j ↦ if j = k ∨ j = k + 1 then 1 else 2 := by rfl

@[simp, grind =]
theorem adjacentPairWheelGen_apply (n : ℕ) [NeZero n] (k j : Fin n) :
    adjacentPairWheelGen n k j = if j = k ∨ j = k + 1 then 1 else 2 := by rfl

/-- Biggs's generator `g(v)` on the odd wheel `W_{2r+1}` (`v = ±r` receives `1`, all other
rim vertices receive `2`). In `Fin (2 * r + 1)`, `-r = r + 1`, so `biggsWheelGen r` equals
`adjacentPairWheelGen (2 * r + 1) ⟨r, _⟩`. -/
def biggsWheelGen (r : ℕ) : Fin (2 * r + 1) → ℤ :=
  adjacentPairWheelGen (2 * r + 1) ⟨r, by omega⟩

theorem biggsWheelGen_def (r : ℕ) :
    biggsWheelGen r = adjacentPairWheelGen (2 * r + 1) ⟨r, by omega⟩ := by rfl

@[simp, grind =]
theorem biggsWheelGen_apply (r : ℕ) (j : Fin (2 * r + 1)) :
    biggsWheelGen r j =
      if j = ⟨r, by omega⟩ ∨ j = -(⟨r, by omega⟩ : Fin (2 * r + 1)) then 1 else 2 := by
  have hneg : -(⟨r, by omega⟩ : Fin (2 * r + 1)) = ⟨r, by omega⟩ + 1 := by
    rw [neg_eq_iff_add_eq_zero]
    rcases r with _ | r
    · simp
    · apply Fin.ext
      simp only [Fin.val_add, Fin.val_one, Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : r + 1 + 1 < 2 * (r + 1) + 1)]
      rw [show r + 1 + (r + 1 + 1) = 2 * (r + 1) + 1 by omega, Nat.mod_self]
  rw [biggsWheelGen_def, adjacentPairWheelGen_apply, hneg]

theorem biggsWheelGen_shift_eq (r : ℕ) :
    (fun j : Fin (2 * r + 1) ↦ biggsWheelGen r (j - 1)) =
      adjacentPairWheelGen (2 * r + 1) (⟨r, by omega⟩ + 1) := by
  ext j
  have h1 : j - 1 = ⟨r, by omega⟩ ↔ j = ⟨r, by omega⟩ + 1 := sub_eq_iff_eq_add
  have h2 : j - 1 = ⟨r, by omega⟩ + 1 ↔ j = ⟨r, by omega⟩ + 1 + 1 := sub_eq_iff_eq_add
  simp only [biggsWheelGen_def, adjacentPairWheelGen_apply, h1, h2]

private lemma wheelReducedLaplacian_mulVec_one_succ3 (m : ℕ) :
    wheelReducedLaplacian (m + 3) *ᵥ (1 : Fin (m + 3) → ℤ) = 1 := by
  have h1 : (1 : Fin (m + 3)) ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
  have h2 : (2 : Fin (m + 3)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_two] at this; omega
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hne1 : i - 1 ≠ i := fun h ↦ h1 (by simpa [sub_sub_cancel] using congrArg (i - ·) h)
  have hne2 : i + 1 ≠ i := fun h ↦ h1 (by simpa using congrArg (· - i) h)
  have hne12 : i - 1 ≠ i + 1 := fun h ↦ h2 <|
    (show (1 : Fin (m + 3)) + 1 = 2 from rfl) ▸
      (show (i + 1) - (i - 1) = 1 + 1 by abel) ▸ sub_eq_zero.mpr h.symm
  have hf : ∑ j : Fin (m + 3), wheelReducedLaplacian (m + 3) i j * (1 : Fin (m + 3) → ℤ) j =
      wheelReducedLaplacian (m + 3) i i + wheelReducedLaplacian (m + 3) i (i - 1) +
        wheelReducedLaplacian (m + 3) i (i + 1) +
        ∑ j ∈ ((Finset.univ.erase i).erase (i - 1)).erase (i + 1),
          wheelReducedLaplacian (m + 3) i j := by
    simp only [Pi.one_apply, mul_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨hne12.symm, Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ _⟩⟩)]
    ring
  have hadj1 : (cycleGraph (m + 3)).Adj i (i - 1) := by
    rw [cycleGraph_adj]; left; abel
  have hadj2 : (cycleGraph (m + 3)).Adj i (i + 1) := by
    rw [cycleGraph_adj]; right; abel
  have hrest : ∑ j ∈ ((Finset.univ.erase i).erase (i - 1)).erase (i + 1),
      wheelReducedLaplacian (m + 3) i j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj3 := Finset.ne_of_mem_erase hj
    have hj2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    have hj1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
    have hnot : ¬ (cycleGraph (m + 3)).Adj i j := by
      rw [cycleGraph_adj]; rintro (h | h)
      · exact hj2 (by rw [← h]; abel)
      · exact hj3 (by rw [← h]; abel)
    exact wheelReducedLaplacian_apply_of_ne_of_not_adj hj1.symm hnot
  rw [hf, hrest, add_zero, wheelReducedLaplacian_apply_diag (by omega) i,
    wheelReducedLaplacian_apply_of_adj hadj1, wheelReducedLaplacian_apply_of_adj hadj2]
  simp

private lemma wheelReducedLaplacian_mulVec_one {n : ℕ} (hn : 3 ≤ n) :
    wheelReducedLaplacian n *ᵥ (1 : Fin n → ℤ) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact wheelReducedLaplacian_mulVec_one_succ3 m

private lemma wheelReducedLaplacian_mulVec_single_succ3 (m : ℕ) (j : Fin (m + 3)) :
    wheelReducedLaplacian (m + 3) *ᵥ Pi.single j 1 =
      (3 : ℤ) • Pi.single j 1 - Pi.single (j - 1) 1 - Pi.single (j + 1) 1 := by
  have h1 : (1 : Fin (m + 3)) ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
  have h2 : (2 : Fin (m + 3)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_two] at this; omega
  have hne1 : j - 1 ≠ j := fun h ↦ h1 (by simpa [sub_sub_cancel] using congrArg (j - ·) h)
  have hne2 : j + 1 ≠ j := fun h ↦ h1 (by simpa using congrArg (· - j) h)
  have hne12 : j - 1 ≠ j + 1 := fun h ↦ h2 <|
    (show (1 : Fin (m + 3)) + 1 = 2 from rfl) ▸
      (show (j + 1) - (j - 1) = 1 + 1 by abel) ▸ sub_eq_zero.mpr h.symm
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, col_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [wheelReducedLaplacian_apply_diag (by omega) i, Pi.single_eq_same,
      Pi.single_eq_of_ne hne1.symm, Pi.single_eq_of_ne hne2.symm]
    norm_num
  · by_cases hi1 : i = j - 1
    · subst hi1
      have hadj : (cycleGraph (m + 3)).Adj (j - 1) j := by
        rw [cycleGraph_adj]; right; abel
      rw [wheelReducedLaplacian_apply_of_adj hadj, Pi.single_eq_of_ne hne1,
        Pi.single_eq_same, Pi.single_eq_of_ne hne12]
      norm_num
    · by_cases hi2 : i = j + 1
      · subst hi2
        have hadj : (cycleGraph (m + 3)).Adj (j + 1) j := by
          rw [cycleGraph_adj]; left; abel
        rw [wheelReducedLaplacian_apply_of_adj hadj, Pi.single_eq_of_ne hne2,
          Pi.single_eq_of_ne hne12.symm, Pi.single_eq_same]
        norm_num
      · have hnot : ¬ (cycleGraph (m + 3)).Adj i j := by
          rw [cycleGraph_adj]; rintro (h | h)
          · exact hi2 (by rw [← h]; abel)
          · exact hi1 (by rw [← h]; abel)
        rw [wheelReducedLaplacian_apply_of_ne_of_not_adj hij hnot, Pi.single_eq_of_ne hij,
          Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
        norm_num

private lemma wheelReducedLaplacian_mulVec_single_general {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (j : Fin n) :
    wheelReducedLaplacian n *ᵥ Pi.single j 1 =
      (3 : ℤ) • Pi.single j 1 - Pi.single (j - 1) 1 - Pi.single (j + 1) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  convert wheelReducedLaplacian_mulVec_single_succ3 m j

private lemma coprime_five_lucas (n : ℕ) : Nat.Coprime 5 (Nat.lucas n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hd5 : Nat.gcd 5 (Nat.lucas n) ∣ 5 := Nat.gcd_dvd_left 5 (Nat.lucas n)
  have hdL : Nat.gcd 5 (Nat.lucas n) ∣ Nat.lucas n := Nat.gcd_dvd_right 5 (Nat.lucas n)
  have hd_eq : Nat.gcd 5 (Nat.lucas n) = 5 :=
    (Nat.dvd_prime Nat.prime_five).mp hd5 |>.resolve_left hne
  rw [hd_eq] at hdL
  have h5L : (5 : ℤ) ∣ (Nat.lucas n : ℤ) := Int.natCast_dvd_natCast.mpr hdL
  have hid := Nat.lucas_sq_sub_five_mul_fib_sq n
  have h5_4 : (5 : ℤ) ∣ 4 * (-1 : ℤ) ^ n := by
    rw [← hid]
    exact dvd_sub (dvd_pow h5L (by decide)) (dvd_mul_right 5 _)
  have h5_abs : ((5 : ℤ)).natAbs ∣ (4 * (-1 : ℤ) ^ n).natAbs := Int.natAbs_dvd_natAbs.mpr h5_4
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one] at h5_abs
  norm_num at h5_abs

/-- For any odd `n ≥ 3` and any rim index `k : Fin n`, the classes of `adjacentPairWheelGen n k`
and `adjacentPairWheelGen n (k + 1)` generate `wheelCriticalGroup n`. -/
theorem addSubgroup_closure_adjacentPairWheelGen_eq_top {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) (k : Fin n) :
    AddSubgroup.closure
      ({Submodule.Quotient.mk (adjacentPairWheelGen n k),
        Submodule.Quotient.mk (adjacentPairWheelGen n (k + 1))} :
        Set (wheelCriticalGroup n)) = ⊤ := by
  let q : (Fin n → ℤ) →+ wheelCriticalGroup n :=
    (LinearMap.range (wheelReducedLaplacian n).mulVecLin).mkQ.toAddMonoidHom
  let e : Fin n → wheelCriticalGroup n := fun j ↦ q (Pi.single j 1)
  let g1 : wheelCriticalGroup n := q (adjacentPairWheelGen n k)
  let g2 : wheelCriticalGroup n := q (adjacentPairWheelGen n (k + 1))
  let H : AddSubgroup (wheelCriticalGroup n) := AddSubgroup.closure {g1, g2}
  change H = ⊤
  have h1_zero : q 1 = 0 := by
    change Submodule.Quotient.mk (1 : Fin n → ℤ) = 0
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact ⟨1, wheelReducedLaplacian_mulVec_one hn⟩
  have hrel : ∀ j : Fin n, (3 : ℤ) • e j - e (j - 1) - e (j + 1) = 0 := fun j ↦ by
    have h0 : q (wheelReducedLaplacian n *ᵥ Pi.single j 1) = 0 := by
      change Submodule.Quotient.mk (wheelReducedLaplacian n *ᵥ Pi.single j 1) = 0
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
      exact ⟨Pi.single j 1, rfl⟩
    rw [wheelReducedLaplacian_mulVec_single_general hn j, map_sub, map_sub, map_zsmul] at h0
    exact h0
  have h10 : (1 : Fin n) ≠ 0 := fun h0 ↦ by
    have hv := congrArg Fin.val h0
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    omega
  have hne_k : k ≠ k + 1 := fun h ↦
    h10 (by rw [← add_sub_cancel_left k (1 : Fin n), ← h, sub_self])
  have hne_k1 : k + 1 ≠ k + 1 + 1 := fun h ↦
    h10 (by rw [← add_sub_cancel_left (k + 1) (1 : Fin n), ← h, sub_self])
  have hap : ∀ m : Fin n, m ≠ m + 1 →
      adjacentPairWheelGen n m = (2 : ℤ) • (1 : Fin n → ℤ) - Pi.single m 1 - Pi.single (m + 1) 1 :=
    fun m hm ↦ funext fun j ↦ by
      simp only [adjacentPairWheelGen_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one, Pi.single_apply]
      by_cases hjm : j = m
      · subst hjm; simp [hm]
      · by_cases hj1 : j = m + 1
        · subst hj1; simp [hm.symm]
        · simp [hjm, hj1]
  have hg1_eq : g1 = -(e k + e (k + 1)) := by
    dsimp only [g1, e]
    rw [hap k hne_k, map_sub, map_sub, map_zsmul, h1_zero, smul_zero, zero_sub]
    abel
  have hg2_eq : g2 = -(e (k + 1) + e (k + 1 + 1)) := by
    dsimp only [g2, e]
    rw [hap (k + 1) hne_k1, map_sub, map_sub, map_zsmul, h1_zero, smul_zero, zero_sub]
    abel
  have hstep_sum : e k + e (k + 1 + 1) = (3 : ℤ) • e (k + 1) := by
    have hr := hrel (k + 1)
    rw [add_sub_cancel_right] at hr
    calc e k + e (k + 1 + 1)
        = (3 : ℤ) • e (k + 1) - ((3 : ℤ) • e (k + 1) - e k - e (k + 1 + 1)) := by
          abel
      _ = (3 : ℤ) • e (k + 1) := by rw [hr, sub_zero]
  have h5_ek1 : (5 : ℤ) • e (k + 1) ∈ H := by
    have heq : (5 : ℤ) • e (k + 1) = -(g1 + g2) := by
      rw [hg1_eq, hg2_eq]
      calc (5 : ℤ) • e (k + 1) = ((3 : ℤ) + 2) • e (k + 1) := by norm_num
        _ = (3 : ℤ) • e (k + 1) + (2 : ℤ) • e (k + 1) := add_zsmul _ _ _
        _ = (e k + e (k + 1 + 1)) + (2 : ℤ) • e (k + 1) := by rw [hstep_sum]
        _ = -(-(e k + e (k + 1)) + -(e (k + 1) + e (k + 1 + 1))) := by
            rw [two_zsmul]; abel
    rw [heq]
    exact H.neg_mem (H.add_mem (AddSubgroup.subset_closure (by simp))
      (AddSubgroup.subset_closure (by simp)))
  have h5_ek2 : (5 : ℤ) • e (k + 1 + 1) ∈ H := by
    have hg2_mem : g2 ∈ H := AddSubgroup.subset_closure (by simp)
    have hsum : (5 : ℤ) • e (k + 1 + 1) = (-5 : ℤ) • g2 - (5 : ℤ) • e (k + 1) := by
      rw [hg2_eq]; simp [smul_add]
    rw [hsum]
    exact H.sub_mem (H.zsmul_mem hg2_mem _) h5_ek1
  have hL_kill : ∀ x : wheelCriticalGroup n, (Nat.lucas n : ℤ) • x = 0 := fun x ↦ by
    let φ := wheelCriticalGroupEquivOdd hn hodd
    apply φ.injective
    rw [map_zsmul, map_zero, natCast_zsmul]
    ext
    · simp [nsmul_eq_mul]
    · simp [nsmul_eq_mul]
  have hbezout : ∀ x : wheelCriticalGroup n, (5 : ℤ) • x ∈ H → x ∈ H := fun x hx ↦ by
    have hcop : Nat.gcd 5 (Nat.lucas n) = 1 := coprime_five_lucas n
    have hbez := Nat.gcd_eq_gcd_ab 5 (Nat.lucas n)
    rw [hcop] at hbez
    have hbez' : (5 : ℤ) * Nat.gcdA 5 (Nat.lucas n) +
        (Nat.lucas n : ℤ) * Nat.gcdB 5 (Nat.lucas n) = 1 := by
      simpa using hbez.symm
    have h1 : x = (Nat.gcdA 5 (Nat.lucas n)) • ((5 : ℤ) • x) +
        (Nat.gcdB 5 (Nat.lucas n)) • ((Nat.lucas n : ℤ) • x) := by
      rw [smul_smul, smul_smul, ← add_smul, mul_comm _ (5 : ℤ),
        mul_comm _ (Nat.lucas n : ℤ), hbez', one_smul]
    rw [h1, hL_kill x, smul_zero, add_zero]
    exact H.zsmul_mem hx _
  have hek1 : e (k + 1) ∈ H := hbezout _ h5_ek1
  have hek2 : e (k + 1 + 1) ∈ H := hbezout _ h5_ek2
  have hchain : ∀ m : ℕ, e (k + 1 + ⟨m % n, Nat.mod_lt _ (by omega)⟩) ∈ H := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · simpa using hek1
      · rcases m with _ | m
        · have h1m : (⟨1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = 1 :=
            Fin.ext (by rw [Fin.val_one'])
          simpa [h1m] using hek2
        · let j : Fin n := ⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩
          have hj_prev : j - 1 = ⟨m % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext <| by
            have heq : (⟨m % n, Nat.mod_lt _ (by omega)⟩ : Fin n) + 1 = j := Fin.ext <| by
              simp [j, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
            rw [← heq, add_sub_cancel_right]
          have hj_next : j + 1 = ⟨(m + 2) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext <| by
            simp [j, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
          have hstep := hrel (k + 1 + j)
          have hadd1 : k + 1 + j - 1 = k + 1 + ⟨m % n, Nat.mod_lt _ (by omega)⟩ := by
            rw [← hj_prev]; abel
          have hadd2 : k + 1 + j + 1 = k + 1 + ⟨(m + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
            rw [← hj_next]; abel
          have hexpr : e (k + 1 + ⟨(m + 2) % n, Nat.mod_lt _ (by omega)⟩) =
              (3 : ℤ) • e (k + 1 + j) - e (k + 1 + ⟨m % n, Nat.mod_lt _ (by omega)⟩) := by
            rw [← hadd2, ← hadd1]
            calc e (k + 1 + j + 1) = (3 : ℤ) • e (k + 1 + j) - e (k + 1 + j - 1) -
                  ((3 : ℤ) • e (k + 1 + j) - e (k + 1 + j - 1) - e (k + 1 + j + 1)) := by abel
              _ = (3 : ℤ) • e (k + 1 + j) - e (k + 1 + j - 1) := by rw [hstep, sub_zero]
          rw [hexpr]
          exact H.sub_mem (H.zsmul_mem (ih (m + 1) (by omega)) 3) (ih m (by omega))
  have he_all : ∀ j : Fin n, e j ∈ H := fun j ↦ by
    have hj : j = k + 1 + ⟨(j - (k + 1)).val % n, Nat.mod_lt _ (by omega)⟩ := by
      have hm : (j - (k + 1)).val % n = (j - (k + 1)).val := Nat.mod_eq_of_lt (j - (k + 1)).isLt
      simp [hm]
    rw [hj]
    exact hchain (j - (k + 1)).val
  rw [eq_top_iff]
  intro x _
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℤ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    change q v ∈ H
    rw [hv, map_sum]
    exact H.sum_mem fun j _ ↦ by
      rw [map_zsmul]
      exact H.zsmul_mem (he_all j) (v j)

/-- **Biggs's generator theorem (`wheelCriticalGroup`)**: for every `r ≥ 1`, `biggsWheelGen r` and
its cyclic shift `fun j ↦ biggsWheelGen r (j - 1)` generate `wheelCriticalGroup (2 * r + 1)`. -/
theorem addSubgroup_closure_biggsWheelGen_eq_top {r : ℕ} (hr : 1 ≤ r) :
    AddSubgroup.closure
      ({Submodule.Quotient.mk (biggsWheelGen r),
        Submodule.Quotient.mk (fun j : Fin (2 * r + 1) ↦ biggsWheelGen r (j - 1))} :
        Set (wheelCriticalGroup (2 * r + 1))) = ⊤ := by
  rw [biggsWheelGen_shift_eq, biggsWheelGen_def]
  exact addSubgroup_closure_adjacentPairWheelGen_eq_top (by omega) ⟨r, rfl⟩ ⟨r, by omega⟩

/-- **Biggs's generator theorem (`PaperLib.Combinatorics.ChipFiring.criticalGroup`)**: for every `r
≥ 1`, the
degree-zero extensions of `biggsWheelGen r` and its shift generate
`(wheelGraph (2 * r + 1)).criticalGroup`. -/
theorem addSubgroup_closure_biggsWheelGen_criticalGroup_eq_top {r : ℕ} (hr : 1 ≤ r) :
    AddSubgroup.closure
      ({(wheelGraph_connected (2 * r + 1)).toCriticalGroup (wheelLiftDegZero _ (biggsWheelGen r)),
        (wheelGraph_connected (2 * r + 1)).toCriticalGroup
          (wheelLiftDegZero _ (fun j ↦ biggsWheelGen r (j - 1)))} :
        Set (PaperLib.Combinatorics.ChipFiring.criticalGroup (wheelGraph (2 * r + 1)))) = ⊤ := by
  let φ := wheelCriticalGroupEquivCriticalGroup (2 * r + 1)
  let c₁ : (PaperLib.Combinatorics.ChipFiring.criticalGroup (wheelGraph (2 * r + 1))) :=
    (wheelGraph_connected (2 * r + 1)).toCriticalGroup (wheelLiftDegZero _ (biggsWheelGen r))
  let c₂ : (PaperLib.Combinatorics.ChipFiring.criticalGroup (wheelGraph (2 * r + 1))) :=
    (wheelGraph_connected (2 * r + 1)).toCriticalGroup
      (wheelLiftDegZero _ (fun j ↦ biggsWheelGen r (j - 1)))
  have himg : ({c₁, c₂} : Set (PaperLib.Combinatorics.ChipFiring.criticalGroup (wheelGraph (2 * r
    + 1)))) =
      φ.toAddMonoidHom '' ({Submodule.Quotient.mk (biggsWheelGen r),
        Submodule.Quotient.mk (fun j : Fin (2 * r + 1) ↦ biggsWheelGen r (j - 1))} :
        Set (wheelCriticalGroup (2 * r + 1))) := by
    ext y; simp [φ, c₁, c₂]
  change AddSubgroup.closure ({c₁, c₂} : Set (PaperLib.Combinatorics.ChipFiring.criticalGroup
    (wheelGraph (2 * r + 1)))) = ⊤
  rw [himg, ← AddMonoidHom.map_closure, addSubgroup_closure_biggsWheelGen_eq_top hr,
    AddSubgroup.map_top_of_surjective φ.toAddMonoidHom φ.surjective]

end BiggsGenerators

/-! ### 3. Concrete positive and sharpness witnesses -/

section Witnesses

/-- Positive witness on `W₃`: Biggs's pair generates `wheelCriticalGroup 3`. -/
theorem addSubgroup_closure_biggsWheelGen_fin3_witness :
    AddSubgroup.closure
      ({Submodule.Quotient.mk (biggsWheelGen 1),
        Submodule.Quotient.mk (fun j : Fin 3 ↦ biggsWheelGen 1 (j - 1))} :
        Set (wheelCriticalGroup 3)) = ⊤ :=
  addSubgroup_closure_biggsWheelGen_eq_top (r := 1) le_rfl

/-- Sharpness witness for odd `n` in Biggs's theorem: on the even wheel `W₄`, the adjacent-pair
rim configurations generate only a proper subgroup (kernel of the alternating `ZMod 5` character).
-/
theorem not_addSubgroup_closure_adjacentPairWheelGen_eq_top_fin4 :
    AddSubgroup.closure
      ({Submodule.Quotient.mk (adjacentPairWheelGen 4 0),
        Submodule.Quotient.mk (adjacentPairWheelGen 4 1)} :
        Set (wheelCriticalGroup 4)) ≠ ⊤ := by
  let alt : Fin 4 → ℤ := ![1, -1, 1, -1]
  let χ₀ : (Fin 4 → ℤ) →+ ZMod 5 :=
    { toFun := fun v ↦ ((v ⬝ᵥ alt : ℤ) : ZMod 5)
      map_zero' := by simp
      map_add' := fun u v ↦ by simp [add_dotProduct] }
  have hcol : ∀ u : Fin 4 → ℤ, χ₀ (wheelReducedLaplacian 4 *ᵥ u) = 0 := fun u ↦ by
    have hL : wheelReducedLaplacian 4 =
        Matrix.of ![![3, -1, 0, -1], ![-1, 3, -1, 0], ![0, -1, 3, -1], ![-1, 0, -1, 3]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        first
        | exact wheelReducedLaplacian_apply_diag (by omega) _
        | exact wheelReducedLaplacian_apply_of_adj (by decide)
        | exact wheelReducedLaplacian_apply_of_ne_of_not_adj (by decide) (by decide)
    have hvec : Matrix.of
        ![![3, -1, 0, -1], ![-1, 3, -1, 0], ![0, -1, 3, -1], ![-1, 0, -1, 3]] *ᵥ alt =
        5 • alt := by ext i; fin_cases i <;> decide
    have hval : (wheelReducedLaplacian 4 *ᵥ u) ⬝ᵥ alt = 5 * (u ⬝ᵥ alt) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (wheelReducedLaplacian_isSymm 4).eq, hL, hvec, smul_dotProduct, dotProduct_comm,
        nsmul_eq_mul, Nat.cast_ofNat]
    change (((wheelReducedLaplacian 4 *ᵥ u) ⬝ᵥ alt : ℤ) : ZMod 5) = 0
    rw [hval, Int.cast_mul]
    have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
    rw [h5, zero_mul]
  let χ : wheelCriticalGroup 4 →+ ZMod 5 :=
    QuotientAddGroup.lift (LinearMap.range (wheelReducedLaplacian 4).mulVecLin).toAddSubgroup χ₀
      fun _ ⟨u, hu⟩ ↦ hu ▸ hcol u
  have hg1 : χ (Submodule.Quotient.mk (adjacentPairWheelGen 4 0)) = 0 := by
    change (((adjacentPairWheelGen 4 0 ⬝ᵥ alt : ℤ)) : ZMod 5) = 0
    have h0 : adjacentPairWheelGen 4 0 ⬝ᵥ alt = 0 := by decide
    simp [h0]
  have hg2 : χ (Submodule.Quotient.mk (adjacentPairWheelGen 4 1)) = 0 := by
    change (((adjacentPairWheelGen 4 1 ⬝ᵥ alt : ℤ)) : ZMod 5) = 0
    have h0 : adjacentPairWheelGen 4 1 ⬝ᵥ alt = 0 := by decide
    simp [h0]
  have hle : AddSubgroup.closure
      ({Submodule.Quotient.mk (adjacentPairWheelGen 4 0),
        Submodule.Quotient.mk (adjacentPairWheelGen 4 1)} :
        Set (wheelCriticalGroup 4)) ≤ χ.ker := by
    rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hg1
    · exact hg2
  intro htop
  rw [htop, top_le_iff] at hle
  have he0 : χ (Submodule.Quotient.mk (Pi.single 0 (1 : ℤ))) = 1 := by
    change (((Pi.single 0 (1 : ℤ) ⬝ᵥ alt : ℤ)) : ZMod 5) = 1
    have h1 : Pi.single 0 (1 : ℤ) ⬝ᵥ alt = 1 := by decide
    simp [h1]
  have hmem : Submodule.Quotient.mk (Pi.single 0 (1 : ℤ)) ∈ χ.ker := hle ▸ trivial
  rw [AddMonoidHom.mem_ker, he0] at hmem
  exact (by decide : (1 : ZMod 5) ≠ 0) hmem

end Witnesses

end SimpleGraph
