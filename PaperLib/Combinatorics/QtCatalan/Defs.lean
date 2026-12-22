/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Grid Dyck Paths, Area, Bounce, and Classical $q$- and $q,t$-Catalan Polynomials

Foundational theory of north-east lattice Dyck paths in `ℤ × ℤ` from `(0, 0)` to `(n, n)` staying
weakly above the main diagonal `y = x`, their canonical bijection with `DyckWord`, Haglund's
geometric `area` and diagonal `bounce` statistics, the Carlitz–Riordan and characteristic-free
MacMahon $q$-Catalan specializations, and the Garsia–Haglund combinatorial $q,t$-Catalan
polynomials.

## Main declarations

- `Combinatorics.GridDyckPath`, `Combinatorics.GridDyckPath.equivDyckWord`,
  `Combinatorics.card_gridDyckPath`: north-east lattice Dyck paths in `ℤ × ℤ` of semilength `n`,
  equivalence with semilength-`n` Dyck words, `DecidableEq` and `Fintype` instances, and Catalan
  cardinality `Fintype.card (GridDyckPath n) = catalan n`.
- `Combinatorics.GridDyckPath.northX`, `Combinatorics.GridDyckPath.eastY`,
  `Combinatorics.GridDyckPath.northX_le`, `Combinatorics.GridDyckPath.lt_eastY`,
  `Combinatorics.GridDyckPath.eastY_le`, `Combinatorics.GridDyckPath.northX_le_iff_lt_eastY`:
  abscissas of unit north steps and ordinates of unit east steps, uniqueness characterizations,
  diagonal bounds, monotonicity, and Galois duality.
- `Combinatorics.GridDyckPath.areaCells`, `Combinatorics.GridDyckPath.area`,
  `Combinatorics.GridDyckPath.area_eq_sum_rank`: unit grid squares strictly above `y = x` and
  weakly right of `D`, area statistic, and row-rank sum formula.
- `Combinatorics.GridDyckPath.bouncePoints`, `Combinatorics.GridDyckPath.bounce`,
  `Combinatorics.GridDyckPath.bounce_eq_sum_bouncePoints`,
  `Combinatorics.GridDyckPath.bounce_eq_sum_idx_mul_sub`: Haglund's strictly increasing diagonal
  bounce sequence `0 = j_0 < j_1 < ... < j_b = n` and diagonal bounce statistic.
- `Combinatorics.carlitzRiordanCatalan`, `Combinatorics.macMahonCatalan`,
  `Combinatorics.qInt_mul_macMahonCatalan`, `Combinatorics.macMahonCatalan_one_right`:
  Carlitz–Riordan $q$-Catalan recurrence and characteristic-free MacMahon $q$-Catalan elements
  satisfying `[n + 1]_q * D_n(q) = qBinom q (2 * n) n`.
- `Combinatorics.qtCatalan`, `Combinatorics.qtCatalanPoly`,
  `Combinatorics.eval₂_qtCatalanPoly`, `Combinatorics.coeff_qtCatalanPoly`: Garsia–Haglund
  combinatorial $q,t$-Catalan sums and universal polynomials in `MvPolynomial (Fin 2) ℤ`.
- `Combinatorics.qtCatalan_one_one`, `Combinatorics.qtCatalan_zero`,
  `Combinatorics.qtCatalan_one`, `Combinatorics.qtCatalan_two`, `Combinatorics.qtCatalan_three`,
  `Combinatorics.qtCatalan_symm_of_le_three`, `Combinatorics.qtCatalanPoly_symm_of_le_three`:
  Catalan specialization at `(1, 1)`, closed evaluations for `0 ≤ n ≤ 3`, and unconditional
  $q,t$-symmetry for `n ≤ 3`.

## References

* Matthias Beck, Mitsuki Hanada, Max Hlavacek, John Lentfer, Andrés R. Vindas-Meléndez, et al.,
  *Polyhedral geometry of refined $q,t$-Catalan numbers*, arXiv:2407.21226 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Grid Dyck paths and coordinate monotonicity -/

/-- A north-east lattice Dyck path in `ℤ × ℤ` of semilength `n`: a sequence of `2 * n + 1`
lattice points from `(0, 0)` to `(n, n)` taking unit north steps `(0, 1)` and unit east steps
`(1, 0)` while staying weakly above the main diagonal `y = x`. -/
@[ext]
structure GridDyckPath (n : ℕ) where
  /-- Sequence of `2 * n + 1` lattice points in `ℤ × ℤ` visited by the path. -/
  pts : Fin (2 * n + 1) → ℤ × ℤ
  /-- The path starts at `(0, 0)`. -/
  pts_zero : pts 0 = (0, 0)
  /-- The path ends at `(n, n)`. -/
  pts_last : pts (Fin.last (2 * n)) = ((n : ℤ), (n : ℤ))
  /-- Every step is either a unit north step `(0, 1)` or a unit east step `(1, 0)`. -/
  step_mem : ∀ i : Fin (2 * n),
    pts i.succ - pts i.castSucc = (0, 1) ∨ pts i.succ - pts i.castSucc = (1, 0)
  /-- Every visited lattice point `(x, y)` lies weakly above the diagonal (`x ≤ y`). -/
  above_diag : ∀ i : Fin (2 * n + 1), (pts i).1 ≤ (pts i).2

attribute [simp, grind =] GridDyckPath.pts_zero GridDyckPath.pts_last

namespace GridDyckPath

/-- Computable equality decision procedure for `GridDyckPath n` via `pts`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (GridDyckPath n) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.pts = D₂.pts) GridDyckPath.ext_iff.symm

section Coordinates

variable {n : ℕ} (D : GridDyckPath n)

private lemma step_coords (i : Fin (2 * n)) :
    ((D.pts i.succ).1 = (D.pts i.castSucc).1 ∧ (D.pts i.succ).2 = (D.pts i.castSucc).2 + 1) ∨
      ((D.pts i.succ).1 = (D.pts i.castSucc).1 + 1 ∧ (D.pts i.succ).2 = (D.pts i.castSucc).2) := by
  rcases D.step_mem i with h | h
  · left
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    exact ⟨by omega, by omega⟩
  · right
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    exact ⟨by omega, by omega⟩

/-- At step index `i`, the coordinate sum `x_i + y_i` equals `i`. -/
theorem fst_add_snd_pts (i : Fin (2 * n + 1)) : (D.pts i).1 + (D.pts i).2 = i.val := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [Fin.val_castSucc] at ih
    rcases D.step_coords j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Fin.val_succ, h1, h2, Nat.cast_add, Nat.cast_one]; omega
    · rw [Fin.val_succ, h1, h2, Nat.cast_add, Nat.cast_one]; omega

/-- The abscissa `(D.pts i).1` is nondecreasing along the path. -/
theorem monotone_fst_pts : Monotone fun i : Fin (2 * n + 1) ↦ (D.pts i).1 := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  rcases D.step_coords i with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- The ordinate `(D.pts i).2` is nondecreasing along the path. -/
theorem monotone_snd_pts : Monotone fun i : Fin (2 * n + 1) ↦ (D.pts i).2 := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  rcases D.step_coords i with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- Every abscissa along `D` is nonnegative. -/
theorem fst_pts_nonneg (i : Fin (2 * n + 1)) : 0 ≤ (D.pts i).1 := by
  have h := D.monotone_fst_pts (Fin.zero_le i)
  simpa using h

/-- Every ordinate along `D` is nonnegative. -/
theorem snd_pts_nonneg (i : Fin (2 * n + 1)) : 0 ≤ (D.pts i).2 := by
  have h := D.monotone_snd_pts (Fin.zero_le i)
  simpa using h

/-- Every abscissa along `D` is bounded above by `n`. -/
theorem fst_pts_le (i : Fin (2 * n + 1)) : (D.pts i).1 ≤ n := by
  have h := D.monotone_fst_pts (Fin.le_last i)
  simpa using h

/-- Every ordinate along `D` is bounded above by `n`. -/
theorem snd_pts_le (i : Fin (2 * n + 1)) : (D.pts i).2 ≤ n := by
  have h := D.monotone_snd_pts (Fin.le_last i)
  simpa using h

end Coordinates

/-! ### Bijection with `DyckWord` and Catalan cardinality -/

section DyckWordBijection

/-- Convert the `i`-th step of a `GridDyckPath n` to a `DyckStep`, sending north `(0, 1)` to
`DyckStep.U` and east `(1, 0)` to `DyckStep.D`. -/
def toDyckStep {n : ℕ} (D : GridDyckPath n) (i : Fin (2 * n)) : DyckStep :=
  if D.pts i.succ - D.pts i.castSucc = (0, 1) then DyckStep.U else DyckStep.D

theorem toDyckStep_def {n : ℕ} (D : GridDyckPath n) (i : Fin (2 * n)) :
    D.toDyckStep i =
      if D.pts i.succ - D.pts i.castSucc = (0, 1) then DyckStep.U else DyckStep.D := rfl

@[simp, grind =]
theorem toDyckStep_eq_U_iff {n : ℕ} (D : GridDyckPath n) (i : Fin (2 * n)) :
    D.toDyckStep i = DyckStep.U ↔ D.pts i.succ - D.pts i.castSucc = (0, 1) := by
  simp [toDyckStep_def]

@[simp, grind =]
theorem toDyckStep_eq_D_iff {n : ℕ} (D : GridDyckPath n) (i : Fin (2 * n)) :
    D.toDyckStep i = DyckStep.D ↔ D.pts i.succ - D.pts i.castSucc = (1, 0) := by
  rw [toDyckStep_def]
  rcases D.step_mem i with h | h
  · simp [h]
  · have hne : ((1 : ℤ), (0 : ℤ)) ≠ (0, 1) := by decide
    simp [h, hne]

private lemma count_take_ofFn_toDyckStep {n : ℕ} (D : GridDyckPath n) (k : ℕ) (hk : k ≤ 2 * n) :
    (((List.ofFn D.toDyckStep).take k).count DyckStep.D : ℤ) = (D.pts ⟨k, by omega⟩).1 ∧
      (((List.ofFn D.toDyckStep).take k).count DyckStep.U : ℤ) = (D.pts ⟨k, by omega⟩).2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < 2 * n := by omega
    obtain ⟨ihD, ihU⟩ := ih (by omega)
    have hlen : m < (List.ofFn D.toDyckStep).length := by simp [hm]
    rw [List.take_succ_eq_append_getElem hlen]
    simp only [List.getElem_ofFn, List.count_append, Nat.cast_add]
    let idx : Fin (2 * n) := ⟨m, hm⟩
    have hcast : (⟨m, by omega⟩ : Fin (2 * n + 1)) = idx.castSucc := rfl
    have hsucc : (⟨m + 1, by omega⟩ : Fin (2 * n + 1)) = idx.succ := rfl
    rw [hcast] at ihD ihU
    rw [hsucc, ihD, ihU]
    rcases D.step_mem idx with hstep | hstep
    · have hU : D.toDyckStep idx = DyckStep.U := (D.toDyckStep_eq_U_iff idx).mpr hstep
      have h1 := congrArg Prod.fst hstep
      have h2 := congrArg Prod.snd hstep
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
      have hcD : [DyckStep.U].count DyckStep.D = 0 := rfl
      have hcU : [DyckStep.U].count DyckStep.U = 1 := rfl
      rw [hU, hcD, hcU, Nat.cast_zero, Nat.cast_one]
      exact ⟨by omega, by omega⟩
    · have hD : D.toDyckStep idx = DyckStep.D := (D.toDyckStep_eq_D_iff idx).mpr hstep
      have h1 := congrArg Prod.fst hstep
      have h2 := congrArg Prod.snd hstep
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
      have hcD : [DyckStep.D].count DyckStep.D = 1 := rfl
      have hcU : [DyckStep.D].count DyckStep.U = 0 := rfl
      rw [hD, hcD, hcU, Nat.cast_zero, Nat.cast_one]
      exact ⟨by omega, by omega⟩

/-- Canonical equivalence between `GridDyckPath n` and Dyck words of semilength `n`, identifying
north steps `(0, 1)` with `DyckStep.U` and east steps `(1, 0)` with `DyckStep.D`. -/
def equivDyckWord (n : ℕ) : GridDyckPath n ≃ {w : DyckWord // w.semilength = n} where
  toFun D :=
    ⟨{ toList := List.ofFn D.toDyckStep
       count_U_eq_count_D := by
         obtain ⟨hD, hU⟩ := count_take_ofFn_toDyckStep D (2 * n) le_rfl
         have htake : (List.ofFn D.toDyckStep).take (2 * n) = List.ofFn D.toDyckStep := by simp
         have hlast : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) := rfl
         rw [htake, hlast, D.pts_last] at hD hU
         exact Int.ofNat.inj (hU.trans hD.symm)
       count_D_le_count_U := fun i ↦ by
         let k := min i (2 * n)
         have hk : k ≤ 2 * n := min_le_right _ _
         have htake : (List.ofFn D.toDyckStep).take i = (List.ofFn D.toDyckStep).take k := by
           simp [k, List.take_eq_take_min]
         rw [htake]
         obtain ⟨hD, hU⟩ := count_take_ofFn_toDyckStep D k hk
         exact Int.ofNat_le.mp (by rw [hD, hU]; exact D.above_diag ⟨k, by omega⟩) },
     by
       change (List.ofFn D.toDyckStep).count DyckStep.U = n
       obtain ⟨_, hU⟩ := count_take_ofFn_toDyckStep D (2 * n) le_rfl
       have htake : (List.ofFn D.toDyckStep).take (2 * n) = List.ofFn D.toDyckStep := by simp
       have hlast : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) := rfl
       rw [htake, hlast, D.pts_last] at hU
       exact Int.ofNat.inj hU⟩
  invFun w :=
    { pts := fun i ↦ (((w.val.toList.take i.val).count DyckStep.D : ℤ),
        ((w.val.toList.take i.val).count DyckStep.U : ℤ))
      pts_zero := by simp
      pts_last := by
        have hlen : w.val.toList.length = 2 * n := by
          rw [← w.val.two_mul_semilength_eq_length, w.property]
        have hU : w.val.toList.count DyckStep.U = n := w.property
        have hD : w.val.toList.count DyckStep.D = n := w.val.count_U_eq_count_D.symm.trans hU
        simp [Fin.last, ← hlen, hD, hU]
      step_mem := fun i ↦ by
        have hlen : i.val < w.val.toList.length := by
          rw [← w.val.two_mul_semilength_eq_length, w.property]; exact i.isLt
        simp only [Fin.val_succ, Fin.val_castSucc, List.take_succ_eq_append_getElem hlen,
          List.count_append, Nat.cast_add]
        rcases DyckStep.dichotomy w.val.toList[i.val] with h | h
        · left
          apply Prod.ext <;> simp [h]
        · right
          apply Prod.ext <;> simp [h]
      above_diag := fun i ↦ Int.ofNat_le.mpr (w.val.count_D_le_count_U i.val) }
  left_inv D := by
    ext i : 2
    obtain ⟨hD, hU⟩ := count_take_ofFn_toDyckStep D i.val (Nat.le_of_lt_succ i.isLt)
    exact Prod.ext hD hU
  right_inv w := by
    apply Subtype.ext
    apply DyckWord.ext
    have hlen : w.val.toList.length = 2 * n := by
      rw [← w.val.two_mul_semilength_eq_length, w.property]
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
    simp only [List.getElem_ofFn]
    let idx : Fin (2 * n) := ⟨k, by simpa using hk1⟩
    rw [toDyckStep_def]
    simp only [Fin.val_succ, Fin.val_castSucc, List.take_succ_eq_append_getElem hk2,
      List.count_append, Nat.cast_add]
    rcases DyckStep.dichotomy w.val.toList[k] with h | h
    · have hstep : (((w.val.toList.take k).count DyckStep.D +
      [w.val.toList[k]].count DyckStep.D : ℤ),
          ((w.val.toList.take k).count DyckStep.U + [w.val.toList[k]].count DyckStep.U : ℤ)) -
          (((w.val.toList.take k).count DyckStep.D : ℤ),
            ((w.val.toList.take k).count DyckStep.U : ℤ)) = (0, 1) := by
        apply Prod.ext <;> simp [h]
      rw [hstep]
      simp [h]
    · have hstep : (((w.val.toList.take k).count DyckStep.D +
      [w.val.toList[k]].count DyckStep.D : ℤ),
          ((w.val.toList.take k).count DyckStep.U + [w.val.toList[k]].count DyckStep.U : ℤ)) -
          (((w.val.toList.take k).count DyckStep.D : ℤ),
            ((w.val.toList.take k).count DyckStep.U : ℤ)) = (1, 0) := by
        apply Prod.ext <;> simp [h]
      have hne : ((1 : ℤ), (0 : ℤ)) ≠ (0, 1) := by decide
      rw [hstep]
      simp [hne, h]

@[simp, grind =]
theorem toList_equivDyckWord {n : ℕ} (D : GridDyckPath n) :
    ((equivDyckWord n D).val).toList = List.ofFn D.toDyckStep := rfl

@[simp, grind =]
theorem pts_equivDyckWord_symm {n : ℕ} (w : {w : DyckWord // w.semilength = n})
    (i : Fin (2 * n + 1)) :
    ((equivDyckWord n).symm w).pts i =
      (((w.val.toList.take i.val).count DyckStep.D : ℤ),
        ((w.val.toList.take i.val).count DyckStep.U : ℤ)) := rfl

/-- Finite enumeration instance on `GridDyckPath n` transported from `DyckWord`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (GridDyckPath n) :=
  Fintype.ofEquiv {w : DyckWord // w.semilength = n} (equivDyckWord n).symm

end DyckWordBijection

end GridDyckPath

/-- The number of grid Dyck paths from `(0, 0)` to `(n, n)` equals the `n`-th Catalan number
`catalan n`. -/
theorem card_gridDyckPath (n : ℕ) : Fintype.card (GridDyckPath n) = catalan n := by
  rw [Fintype.card_congr (GridDyckPath.equivDyckWord n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

namespace GridDyckPath

/-! ### Step coordinates `northX` and `eastY` -/

section StepCoordinates

variable {n : ℕ} (D : GridDyckPath n)

private lemma filter_lt_succ {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (j : Fin m) :
    (Finset.univ.filter fun i : Fin m ↦ i.val < j.succ.val ∧ p i) =
      if p j then insert j (Finset.univ.filter fun i : Fin m ↦ i.val < j.val ∧ p i)
      else Finset.univ.filter fun i : Fin m ↦ i.val < j.val ∧ p i := by
  refine Finset.ext fun i ↦ ?_
  split_ifs with hj
  · rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Fin.val_succ, Fin.ext_iff]
    exact ⟨fun ⟨hlt, hi⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h ↦ Or.inr ⟨h, hi⟩) Or.inl,
      fun h ↦ h.elim (fun heq ↦ Fin.ext heq.symm ▸ ⟨Nat.lt_succ_self _, hj⟩)
        fun ⟨hlt, hi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hi⟩⟩
  · rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Fin.val_succ]
    exact ⟨fun ⟨hlt, hi⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h ↦ ⟨h, hi⟩)
      fun heq ↦ absurd (Fin.ext heq ▸ hi) hj, fun ⟨hlt, hi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hi⟩⟩

private lemma coord_pts_eq_card_step_lt (f : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (hf0 : f (0, 0) = 0)
    (hstep_f : ∀ j : Fin (2 * n), f (D.pts j.succ) =
      f (D.pts j.castSucc) + if D.pts j.succ - D.pts j.castSucc = v then 1 else 0)
    (k : Fin (2 * n + 1)) :
    f (D.pts k) =
      ((Finset.univ.filter fun i : Fin (2 * n) ↦
        i.val < k.val ∧ D.pts i.succ - D.pts i.castSucc = v).card : ℤ) := by
  induction k using Fin.induction with
  | zero => simp [hf0]
  | succ j ih =>
    rw [filter_lt_succ (fun i : Fin (2 * n) ↦ D.pts i.succ - D.pts i.castSucc = v) j, hstep_f j]
    split_ifs with hj
    · have hnotmem : j ∉ Finset.univ.filter (fun i : Fin (2 * n) ↦
          i.val < j.val ∧ D.pts i.succ - D.pts i.castSucc = v) := by rw [Finset.mem_filter]; simp
      rw [Finset.card_insert_of_notMem hnotmem, Nat.cast_add, Nat.cast_one, ih]
      rfl
    · rw [add_zero, ih]
      rfl

private lemma fst_pts_eq_card_east_lt (k : Fin (2 * n + 1)) :
    (D.pts k).1 =
      ((Finset.univ.filter fun i : Fin (2 * n) ↦
        i.val < k.val ∧ D.pts i.succ - D.pts i.castSucc = (1, 0)).card : ℤ) := by
  refine coord_pts_eq_card_step_lt D Prod.fst (1, 0) rfl (fun j ↦ ?_) k
  rcases D.step_mem j with hj | hj
  · have hne : D.pts j.succ - D.pts j.castSucc ≠ (1, 0) := by rw [hj]; decide
    have h1 := congrArg Prod.fst hj; simp only [Prod.fst_sub] at h1
    simp only [hne, ↓reduceIte]; omega
  · have h1 := congrArg Prod.fst hj; simp only [Prod.fst_sub] at h1
    simp only [hj, ↓reduceIte]; omega

private lemma snd_pts_eq_card_north_lt (k : Fin (2 * n + 1)) :
    (D.pts k).2 =
      ((Finset.univ.filter fun i : Fin (2 * n) ↦
        i.val < k.val ∧ D.pts i.succ - D.pts i.castSucc = (0, 1)).card : ℤ) := by
  refine coord_pts_eq_card_step_lt D Prod.snd (0, 1) rfl (fun j ↦ ?_) k
  rcases D.step_mem j with hj | hj
  · have h2 := congrArg Prod.snd hj; simp only [Prod.snd_sub] at h2
    simp only [hj, ↓reduceIte]; omega
  · have hne : D.pts j.succ - D.pts j.castSucc ≠ (0, 1) := by rw [hj]; decide
    have h2 := congrArg Prod.snd hj; simp only [Prod.snd_sub] at h2
    simp only [hne, ↓reduceIte]; omega

private lemma existsUnique_step_of_coord (f : ℤ × ℤ → ℤ) (v : ℤ × ℤ)
    (hf0 : f (0, 0) = 0) (hflast : f (n, n) = n)
    (hmono : Monotone fun i : Fin (2 * n + 1) ↦ f (D.pts i))
    (hstep_f : ∀ j : Fin (2 * n),
      (D.pts j.succ - D.pts j.castSucc = v ∧ f (D.pts j.succ) = f (D.pts j.castSucc) + 1) ∨
        (D.pts j.succ - D.pts j.castSucc ≠ v ∧ f (D.pts j.succ) = f (D.pts j.castSucc)))
    (t : Fin n) :
    ∃! i : Fin (2 * n), D.pts i.succ - D.pts i.castSucc = v ∧ f (D.pts i.castSucc) = t.val := by
  have hex : ∀ k : Fin (2 * n + 1), ∀ m : ℕ, (m : ℤ) < f (D.pts k) →
      ∃ i : Fin (2 * n), i.val < k.val ∧
        D.pts i.succ - D.pts i.castSucc = v ∧ f (D.pts i.castSucc) = m := by
    intro k
    induction k using Fin.induction with
    | zero => intro m hm; rw [D.pts_zero, hf0] at hm; exact absurd hm (by omega)
    | succ j ih =>
      intro m hm
      rcases hstep_f j with ⟨hjv, hjf⟩ | ⟨_, hjf⟩
      · rcases lt_or_eq_of_le (show (m : ℤ) ≤ f (D.pts j.castSucc) by omega) with hlt | heq
        · obtain ⟨i, hik, hi⟩ := ih m hlt; exact ⟨i, Nat.lt_succ_of_lt hik, hi⟩
        · exact ⟨j, Nat.lt_succ_self _, hjv, heq.symm⟩
      · obtain ⟨i, hik, hi⟩ := ih m (by omega); exact ⟨i, Nat.lt_succ_of_lt hik, hi⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    hex (Fin.last (2 * n)) t.val (by rw [D.pts_last, hflast]; exact_mod_cast t.isLt)
  refine ⟨i₀, hi₀, fun i₁ ⟨hstep₁, ht₁⟩ ↦ ?_⟩
  rcases lt_trichotomy i₁ i₀ with hlt | rfl | hgt
  · have hm := hmono (Fin.succ_le_castSucc_iff.mpr hlt); dsimp only at hm
    rcases hstep_f i₁ with ⟨_, hf₁⟩ | ⟨hne, _⟩
    · omega
    · exact absurd hstep₁ hne
  · rfl
  · have hm := hmono (Fin.succ_le_castSucc_iff.mpr hgt); dsimp only at hm
    rcases hstep_f i₀ with ⟨_, hf₀⟩ | ⟨hne, _⟩
    · omega
    · exact absurd hi₀.1 hne

/-- For each ordinate `y : Fin n`, there is a unique step `i : Fin (2 * n)` at which `D` takes a
unit north step `(0, 1)` from ordinate `y` to `y + 1`. -/
theorem existsUnique_northStep (y : Fin n) :
    ∃! i : Fin (2 * n),
      D.pts i.succ - D.pts i.castSucc = (0, 1) ∧ (D.pts i.castSucc).2 = y.val := by
  refine existsUnique_step_of_coord D Prod.snd (0, 1) rfl rfl D.monotone_snd_pts (fun j ↦ ?_) y
  rcases D.step_mem j with hj | hj
  · have h2 := congrArg Prod.snd hj; simp only [Prod.snd_sub] at h2
    exact Or.inl ⟨hj, by omega⟩
  · have hne : D.pts j.succ - D.pts j.castSucc ≠ (0, 1) := by rw [hj]; decide
    have h2 := congrArg Prod.snd hj; simp only [Prod.snd_sub] at h2
    exact Or.inr ⟨hne, by omega⟩

/-- For each abscissa `x : Fin n`, there is a unique step `i : Fin (2 * n)` at which `D` takes a
unit east step `(1, 0)` from abscissa `x` to `x + 1`. -/
theorem existsUnique_eastStep (x : Fin n) :
    ∃! i : Fin (2 * n),
      D.pts i.succ - D.pts i.castSucc = (1, 0) ∧ (D.pts i.castSucc).1 = x.val := by
  refine existsUnique_step_of_coord D Prod.fst (1, 0) rfl rfl D.monotone_fst_pts (fun j ↦ ?_) x
  rcases D.step_mem j with hj | hj
  · have hne : D.pts j.succ - D.pts j.castSucc ≠ (1, 0) := by rw [hj]; decide
    have h1 := congrArg Prod.fst hj; simp only [Prod.fst_sub] at h1
    exact Or.inr ⟨hne, by omega⟩
  · have h1 := congrArg Prod.fst hj; simp only [Prod.fst_sub] at h1
    exact Or.inl ⟨hj, by omega⟩

/-- The abscissa `x ≤ y` where `D` takes its unique unit north step from height `y` to `y + 1`,
computed as the number of east steps occurring at ordinate at most `y`. -/
def northX (y : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦
    D.pts i.succ - D.pts i.castSucc = (1, 0) ∧ (D.pts i.castSucc).2 ≤ y.val).card

theorem northX_def (y : Fin n) :
    D.northX y = (Finset.univ.filter fun i : Fin (2 * n) ↦
      D.pts i.succ - D.pts i.castSucc = (1, 0) ∧ (D.pts i.castSucc).2 ≤ y.val).card := rfl

/-- The ordinate `y` (`x + 1 ≤ y ≤ n`) where `D` takes its unique unit east step from abscissa `x`
to `x + 1`, computed as the number of north steps occurring at abscissa at most `x`. -/
def eastY (x : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦
    D.pts i.succ - D.pts i.castSucc = (0, 1) ∧ (D.pts i.castSucc).1 ≤ x.val).card

theorem eastY_def (x : Fin n) :
    D.eastY x = (Finset.univ.filter fun i : Fin (2 * n) ↦
      D.pts i.succ - D.pts i.castSucc = (0, 1) ∧ (D.pts i.castSucc).1 ≤ x.val).card := rfl

private lemma filter_lt_eq_filter_le_of_step (f : ℤ × ℤ → ℤ) (v w : ℤ × ℤ) (hvw : v ≠ w)
    (hmono : Monotone fun i : Fin (2 * n + 1) ↦ f (D.pts i))
    {t : ℕ} {i₀ : Fin (2 * n)} (hstep : D.pts i₀.succ - D.pts i₀.castSucc = v)
    (hsucc : f (D.pts i₀.succ) = f (D.pts i₀.castSucc) + 1)
    (ht : f (D.pts i₀.castSucc) = t) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦
        i.val < i₀.castSucc.val ∧ D.pts i.succ - D.pts i.castSucc = w) =
      Finset.univ.filter fun i : Fin (2 * n) ↦
        D.pts i.succ - D.pts i.castSucc = w ∧ f (D.pts i.castSucc) ≤ t := by
  refine Finset.ext fun i ↦ ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Fin.val_castSucc, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hlt, hw⟩ ↦ ⟨hw, (hmono (Fin.castSucc_le_castSucc_iff.mpr (Nat.le_of_lt hlt))).trans
    ht.le⟩, fun ⟨hw, hle⟩ ↦ ⟨?_, hw⟩⟩
  by_contra! hge
  rcases eq_or_lt_of_le hge with heq | hgt
  · exact hvw (hstep.symm.trans (Fin.ext heq.symm ▸ hw))
  · have hm := hmono (Fin.succ_le_castSucc_iff.mpr hgt); dsimp only at hm; omega

private lemma pts_castSucc_of_northStep {y : Fin n} {i₀ : Fin (2 * n)}
    (hstep : D.pts i₀.succ - D.pts i₀.castSucc = (0, 1))
    (hy : (D.pts i₀.castSucc).2 = y.val) :
    D.pts i₀.castSucc = ((D.northX y : ℤ), (y.val : ℤ)) := by
  have h2 := congrArg Prod.snd hstep; simp only [Prod.snd_sub] at h2
  refine Prod.ext ?_ hy
  rw [D.fst_pts_eq_card_east_lt i₀.castSucc, northX_def,
    filter_lt_eq_filter_le_of_step D Prod.snd (0, 1) (1, 0) (by decide) D.monotone_snd_pts
      hstep (by omega) hy]

private lemma pts_castSucc_of_eastStep {x : Fin n} {i₀ : Fin (2 * n)}
    (hstep : D.pts i₀.succ - D.pts i₀.castSucc = (1, 0))
    (hx : (D.pts i₀.castSucc).1 = x.val) :
    D.pts i₀.castSucc = ((x.val : ℤ), (D.eastY x : ℤ)) := by
  have h1 := congrArg Prod.fst hstep; simp only [Prod.fst_sub] at h1
  refine Prod.ext hx ?_
  rw [D.snd_pts_eq_card_north_lt i₀.castSucc, eastY_def,
    filter_lt_eq_filter_le_of_step D Prod.fst (1, 0) (0, 1) (by decide) D.monotone_fst_pts
      hstep (by omega) hx]

/-- Characterization of `D.northX y`: `D.northX y = x` iff `D` takes a unit north step starting at
`(x, y)`. -/
theorem northX_eq_iff (y : Fin n) (x : ℕ) :
    D.northX y = x ↔
      ∃ i : Fin (2 * n), D.pts i.succ - D.pts i.castSucc = (0, 1) ∧
        D.pts i.castSucc = ((x : ℤ), (y.val : ℤ)) := by
  constructor
  · rintro rfl
    obtain ⟨i₀, ⟨hstep, hy⟩, _⟩ := D.existsUnique_northStep y
    exact ⟨i₀, hstep, D.pts_castSucc_of_northStep hstep hy⟩
  · rintro ⟨i, hstep, hpts⟩
    have hy : (D.pts i.castSucc).2 = y.val := congrArg Prod.snd hpts
    have h := (D.pts_castSucc_of_northStep hstep hy).symm.trans hpts
    exact Int.ofNat.inj (congrArg Prod.fst h)

/-- Characterization of `D.eastY x`: `D.eastY x = y` iff `D` takes a unit east step starting at
`(x, y)`. -/
theorem eastY_eq_iff (x : Fin n) (y : ℕ) :
    D.eastY x = y ↔
      ∃ i : Fin (2 * n), D.pts i.succ - D.pts i.castSucc = (1, 0) ∧
        D.pts i.castSucc = ((x.val : ℤ), (y : ℤ)) := by
  constructor
  · rintro rfl
    obtain ⟨i₀, ⟨hstep, hx⟩, _⟩ := D.existsUnique_eastStep x
    exact ⟨i₀, hstep, D.pts_castSucc_of_eastStep hstep hx⟩
  · rintro ⟨i, hstep, hpts⟩
    have hx : (D.pts i.castSucc).1 = x.val := congrArg Prod.fst hpts
    have h := (D.pts_castSucc_of_eastStep hstep hx).symm.trans hpts
    exact Int.ofNat.inj (congrArg Prod.snd h)

/-- Diagonal bound on north steps: for every `y : Fin n`, `D.northX y ≤ y`. -/
theorem northX_le (y : Fin n) : D.northX y ≤ y.val := by
  obtain ⟨i, _, hpts⟩ := (D.northX_eq_iff y (D.northX y)).mp rfl
  have hdiag := D.above_diag i.castSucc
  rw [hpts] at hdiag
  exact Int.ofNat_le.mp hdiag

/-- The initial north step from height `0` to `1` always lies on the `y`-axis (`northX 0 = 0`). -/
@[simp, grind =]
theorem northX_zero (hn : 0 < n) : D.northX ⟨0, hn⟩ = 0 :=
  Nat.eq_zero_of_le_zero (D.northX_le ⟨0, hn⟩)

/-- Monotonicity of north-step abscissas: `y₁ ≤ y₂ → D.northX y₁ ≤ D.northX y₂`. -/
theorem monotone_northX : Monotone D.northX := by
  intro y₁ y₂ hy
  simp only [northX_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hi.2.trans (Int.ofNat_le.mpr hy)⟩

/-- Strict diagonal bound on east steps: for every `x : Fin n`, `x < D.eastY x`. -/
theorem lt_eastY (x : Fin n) : x.val < D.eastY x := by
  obtain ⟨i, hstep, hpts⟩ := (D.eastY_eq_iff x (D.eastY x)).mp rfl
  have hdiag := D.above_diag i.succ
  have h1 := congrArg Prod.fst hstep
  have h2 := congrArg Prod.snd hstep
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  rw [hpts] at h1 h2
  dsimp only at h1 h2
  omega

/-- Equivalent bound `x + 1 ≤ D.eastY x` for every `x : Fin n`. -/
theorem add_one_le_eastY (x : Fin n) : x.val + 1 ≤ D.eastY x :=
  Nat.succ_le_of_lt (D.lt_eastY x)

/-- Upper bound on east steps: for every `x : Fin n`, `D.eastY x ≤ n`. -/
theorem eastY_le (x : Fin n) : D.eastY x ≤ n := by
  obtain ⟨i, _, hpts⟩ := (D.eastY_eq_iff x (D.eastY x)).mp rfl
  have hle := D.snd_pts_le i.castSucc
  rw [hpts] at hle
  exact Int.ofNat_le.mp hle

/-- Monotonicity of east-step ordinates: `x₁ ≤ x₂ → D.eastY x₁ ≤ D.eastY x₂`. -/
theorem monotone_eastY : Monotone D.eastY := by
  intro x₁ x₂ hx
  simp only [eastY_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hi.2.trans (Int.ofNat_le.mpr hx)⟩

/-- Discrete Galois connection between `northX` and `eastY`: for all `x y : Fin n`,
`D.northX y ≤ x ↔ y < D.eastY x`. -/
theorem northX_le_iff_lt_eastY (x y : Fin n) : D.northX y ≤ x.val ↔ y.val < D.eastY x := by
  obtain ⟨iN, hN, hptsN⟩ := (D.northX_eq_iff y (D.northX y)).mp rfl
  obtain ⟨iE, hE, hptsE⟩ := (D.eastY_eq_iff x (D.eastY x)).mp rfl
  rcases lt_trichotomy iN iE with hlt | heq | hgt
  · have hle : iN.succ ≤ iE.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have hf := D.monotone_fst_pts hle
    have hs := D.monotone_snd_pts hle
    dsimp only at hf hs
    have hN1 := congrArg Prod.fst hN
    have hN2 := congrArg Prod.snd hN
    simp only [Prod.fst_sub, Prod.snd_sub] at hN1 hN2
    rw [hptsN] at hN1 hN2
    rw [hptsE] at hf hs
    dsimp only at hN1 hN2 hf hs
    exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  · subst heq
    rw [hN] at hE
    exact absurd hE (by decide)
  · have hle : iE.succ ≤ iN.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have hf := D.monotone_fst_pts hle
    have hs := D.monotone_snd_pts hle
    dsimp only at hf hs
    have hE1 := congrArg Prod.fst hE
    have hE2 := congrArg Prod.snd hE
    simp only [Prod.fst_sub, Prod.snd_sub] at hE1 hE2
    rw [hptsE] at hE1 hE2
    rw [hptsN] at hf hs
    dsimp only at hE1 hE2 hf hs
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

end StepCoordinates

/-! ### Geometric area cells and row-rank sum formula -/

section Area

variable {n : ℕ} (D : GridDyckPath n)

/-- Lower-left corners `c = (x, y)` of complete unit grid squares `[x, x + 1] × [y, y + 1]`
strictly above the main diagonal `y = x` (`x < y < n`) and weakly to the right of `D`
(`D.northX ⟨y, _⟩ ≤ x`). -/
def areaCells : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun c ↦
    ∃ hy : c.2 < n, D.northX ⟨c.2, hy⟩ ≤ c.1 ∧ c.1 < c.2

theorem areaCells_def :
    D.areaCells = (Finset.range n ×ˢ Finset.range n).filter fun c ↦
      ∃ hy : c.2 < n, D.northX ⟨c.2, hy⟩ ≤ c.1 ∧ c.1 < c.2 := rfl

theorem mem_areaCells {c : ℕ × ℕ} :
    c ∈ D.areaCells ↔ ∃ hy : c.2 < n, D.northX ⟨c.2, hy⟩ ≤ c.1 ∧ c.1 < c.2 := by
  rw [areaCells_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨hy, hle, hlt⟩
    exact ⟨⟨lt_trans hlt hy, hy⟩, ⟨hy, hle, hlt⟩⟩

/-- The area statistic of a grid Dyck path `D`, defined as the number of complete unit grid cells
between `D` and the main diagonal `y = x`. -/
def area : ℕ := D.areaCells.card

theorem area_def : D.area = D.areaCells.card := rfl

/-- Row-rank sum formula for the area of `D`: `D.area = ∑ y : Fin n, (y - D.northX y)`. -/
theorem area_eq_sum_rank : D.area = ∑ y : Fin n, (y.val - D.northX y) := by
  have hmaps : ∀ c ∈ D.areaCells, c.2 ∈ Finset.range n := fun c hc ↦
    Finset.mem_range.mpr (D.mem_areaCells.mp hc).1
  rw [area_def, Finset.card_eq_sum_card_fiberwise hmaps, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hfib : D.areaCells.filter (fun c ↦ c.2 = y.val) =
      (Finset.Ico (D.northX y) y.val).image (fun x ↦ (x, y.val)) := by
    ext ⟨cx, cy⟩
    simp only [Finset.mem_filter, mem_areaCells, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, hle, hlt⟩, rfl⟩
      exact ⟨cx, ⟨hle, hlt⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨hle, hlt⟩, rfl, rfl⟩
      exact ⟨⟨y.isLt, hle, hlt⟩, rfl⟩
  rw [hfib, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Ico]

/-- Coarse upper bound `D.area ≤ n * n`. -/
theorem area_le_mul_self : D.area ≤ n * n := by
  rw [area_eq_sum_rank]
  calc
    ∑ y : Fin n, (y.val - D.northX y) ≤ ∑ _y : Fin n, n :=
      Finset.sum_le_sum fun y _ ↦ (Nat.sub_le _ _).trans (Nat.le_of_lt y.isLt)
    _ = n * n := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]

end Area

/-! ### Haglund's diagonal bounce path and bounce statistic -/

section Bounce

variable {n : ℕ}

/-- Fuel-bounded diagonal bounce recursion from ordinate `j`, stepping `j ↦ D.eastY ⟨j, hj⟩` while
`j < n` and terminating at `[n]`. -/
def bouncePointsGo (D : GridDyckPath n) : ℕ → ℕ → List ℕ
  | 0, _ => [n]
  | fuel + 1, j =>
    if hj : j < n then
      j :: bouncePointsGo D fuel (D.eastY ⟨j, hj⟩)
    else
      [n]

private lemma bouncePointsGo_ne_nil (D : GridDyckPath n) :
    ∀ (fuel j : ℕ), bouncePointsGo D fuel j ≠ []
  | 0, _ => by simp [bouncePointsGo]
  | f + 1, j => by
    by_cases hj : j < n <;> simp [bouncePointsGo, hj]

private lemma head_bouncePointsGo (D : GridDyckPath n) :
    ∀ (fuel j : ℕ), j ≤ n → n - j ≤ fuel →
      (bouncePointsGo D fuel j).head (bouncePointsGo_ne_nil D fuel j) = j
  | 0, j, hjn, hfuel => by
    obtain rfl : j = n := by omega
    simp [bouncePointsGo]
  | f + 1, j, hjn, _ => by
    rcases lt_or_eq_of_le hjn with hj | rfl
    · simp [bouncePointsGo, hj]
    · simp [bouncePointsGo]

private lemma getLast_bouncePointsGo (D : GridDyckPath n) :
    ∀ (fuel j : ℕ), (bouncePointsGo D fuel j).getLast (bouncePointsGo_ne_nil D fuel j) = n
  | 0, _ => by simp [bouncePointsGo]
  | f + 1, j => by
    by_cases hj : j < n
    · simp only [bouncePointsGo, hj, ↓reduceDIte,
        List.getLast_cons (bouncePointsGo_ne_nil D f _)]
      exact getLast_bouncePointsGo D f (D.eastY ⟨j, hj⟩)
    · simp [bouncePointsGo, hj]

private lemma mem_bouncePointsGo_bounds (D : GridDyckPath n) :
    ∀ (fuel j x : ℕ), j ≤ n → x ∈ bouncePointsGo D fuel j → j ≤ x ∧ x ≤ n
  | 0, j, x, hjn, hx => by
    simp only [bouncePointsGo, List.mem_singleton] at hx
    subst hx
    exact ⟨hjn, le_rfl⟩
  | f + 1, j, x, hjn, hx => by
    by_cases hj : j < n
    · simp only [bouncePointsGo, hj, ↓reduceDIte, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨le_rfl, Nat.le_of_lt hj⟩
      · have hlt := D.lt_eastY ⟨j, hj⟩
        have hle := D.eastY_le ⟨j, hj⟩
        obtain ⟨h1, h2⟩ := mem_bouncePointsGo_bounds D f (D.eastY ⟨j, hj⟩) x hle hx'
        exact ⟨(Nat.le_of_lt hlt).trans h1, h2⟩
    · simp only [bouncePointsGo, hj, ↓reduceDIte, List.mem_singleton] at hx
      subst hx
      exact ⟨hjn, le_rfl⟩

private lemma pairwise_lt_bouncePointsGo (D : GridDyckPath n) :
    ∀ (fuel j : ℕ), j ≤ n → n - j ≤ fuel → (bouncePointsGo D fuel j).Pairwise (· < ·)
  | 0, _, _, _ => by simp [bouncePointsGo]
  | f + 1, j, _, hfuel => by
    by_cases hj : j < n
    · simp only [bouncePointsGo, hj, ↓reduceDIte, List.pairwise_cons]
      have hlt : j < D.eastY ⟨j, hj⟩ := D.lt_eastY ⟨j, hj⟩
      have hle := D.eastY_le ⟨j, hj⟩
      refine ⟨fun a ha ↦ lt_of_lt_of_le hlt (mem_bouncePointsGo_bounds D f _ a hle ha).1, ?_⟩
      exact pairwise_lt_bouncePointsGo D f (D.eastY ⟨j, hj⟩) hle (by omega)
    · simp [bouncePointsGo, hj]

private lemma bouncePointsGo_succ_eq_eastY (D : GridDyckPath n) :
    ∀ (fuel j i : ℕ), j ≤ n → n - j ≤ fuel →
      (hi : i + 1 < (bouncePointsGo D fuel j).length) →
      ∃ hlt : (bouncePointsGo D fuel j)[i]'(Nat.lt_of_succ_lt hi) < n,
        (bouncePointsGo D fuel j)[i + 1]'hi =
          D.eastY ⟨(bouncePointsGo D fuel j)[i]'(Nat.lt_of_succ_lt hi), hlt⟩
  | 0, _, i, _, _, hi => by simp [bouncePointsGo] at hi
  | f + 1, j, i, _, hfuel, hi => by
    by_cases hj : j < n
    · have hlt : j < D.eastY ⟨j, hj⟩ := D.lt_eastY ⟨j, hj⟩
      have hle := D.eastY_le ⟨j, hj⟩
      have hf' : n - D.eastY ⟨j, hj⟩ ≤ f := by omega
      cases i with
      | zero =>
        refine ⟨by simp [bouncePointsGo, hj], ?_⟩
        have hhead := head_bouncePointsGo D f (D.eastY ⟨j, hj⟩) hle hf'
        rw [List.head_eq_getElem_zero] at hhead
        simpa [bouncePointsGo, hj] using hhead
      | succ k =>
        have hi' : k + 1 < (bouncePointsGo D f (D.eastY ⟨j, hj⟩)).length := by
          simpa [bouncePointsGo, hj] using hi
        obtain ⟨hk, heq⟩ := bouncePointsGo_succ_eq_eastY D f (D.eastY ⟨j, hj⟩) k hle hf' hi'
        exact ⟨by simpa [bouncePointsGo, hj] using hk, by simpa [bouncePointsGo, hj] using heq⟩
    · exfalso
      simp [bouncePointsGo, hj] at hi

/-- Haglund's diagonal bounce points `0 = j_0 < j_1 < ... < j_b = n` of a grid Dyck path `D`,
generated from `0` by repeatedly stepping `j ↦ D.eastY ⟨j, hj⟩` until `n` is reached. -/
def bouncePoints (D : GridDyckPath n) : List ℕ :=
  bouncePointsGo D n 0

theorem bouncePoints_def (D : GridDyckPath n) : D.bouncePoints = bouncePointsGo D n 0 := rfl

/-- `D.bouncePoints` is always nonempty. -/
theorem bouncePoints_ne_nil (D : GridDyckPath n) : D.bouncePoints ≠ [] :=
  bouncePointsGo_ne_nil D n 0

/-- The initial bounce point of `D` is `0`. -/
@[simp, grind =]
theorem head_bouncePoints (D : GridDyckPath n) :
    D.bouncePoints.head D.bouncePoints_ne_nil = 0 :=
  head_bouncePointsGo D n 0 (Nat.zero_le n) (by simp)

/-- The terminal bounce point of `D` is `n`. -/
@[simp, grind =]
theorem getLast_bouncePoints (D : GridDyckPath n) :
    D.bouncePoints.getLast D.bouncePoints_ne_nil = n :=
  getLast_bouncePointsGo D n 0

/-- The diagonal bounce points of `D` form a strictly increasing list `j_0 < j_1 < ... < j_b`. -/
theorem pairwise_lt_bouncePoints (D : GridDyckPath n) : D.bouncePoints.Pairwise (· < ·) :=
  pairwise_lt_bouncePointsGo D n 0 (Nat.zero_le n) (by simp)

/-- Every bounce point of `D` is at most `n`. -/
theorem le_of_mem_bouncePoints (D : GridDyckPath n) {x : ℕ} (hx : x ∈ D.bouncePoints) : x ≤ n :=
  (mem_bouncePointsGo_bounds D n 0 x (Nat.zero_le n) hx).2

/-- Step recurrence along `D.bouncePoints`: each consecutive entry is given by `D.eastY` at the
preceding bounce point. -/
theorem bouncePoints_succ_eq_eastY (D : GridDyckPath n) (i : ℕ)
    (hi : i + 1 < D.bouncePoints.length) :
    ∃ hlt : D.bouncePoints[i]'(Nat.lt_of_succ_lt hi) < n,
      D.bouncePoints[i + 1]'hi = D.eastY ⟨D.bouncePoints[i]'(Nat.lt_of_succ_lt hi), hlt⟩ :=
  bouncePointsGo_succ_eq_eastY D n 0 i (Nat.zero_le n) (by simp) hi

/-- Haglund's diagonal bounce statistic `bounce(D) = ∑_{i=1}^{b-1} (n - j_i)` on a grid Dyck path
`D : GridDyckPath n`. -/
def bounce (D : GridDyckPath n) : ℕ :=
  ((D.bouncePoints.dropLast.drop 1).map fun j ↦ n - j).sum

theorem bounce_def (D : GridDyckPath n) :
    D.bounce = ((D.bouncePoints.dropLast.drop 1).map fun j ↦ n - j).sum := rfl

/-- Explicit interior-bounce-point sum representation of `D.bounce`. -/
theorem bounce_eq_sum_bouncePoints (D : GridDyckPath n) :
    D.bounce = ((D.bouncePoints.dropLast.drop 1).map fun j ↦ n - j).sum := rfl

private lemma list_getD_eq_getElem :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l.getD k 0 = l[k]'hk
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => list_getD_eq_getElem xs k (Nat.lt_of_succ_lt_succ hk)

private lemma telescoping_getD_sub :
    ∀ (b : ℕ) (rest : List ℕ), (hne : b :: rest ≠ []) →
      (b :: rest).Pairwise (· ≤ ·) → (b :: rest).getLast hne = n →
      ∑ i ∈ Finset.range rest.length,
        ((b :: rest).getD (i + 1) 0 - (b :: rest).getD i 0) = n - b
  | b, [], _, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    simp
  | b, c :: rs, _, hpair, hlast => by
    have hne_rs : c :: rs ≠ [] := List.cons_ne_nil c rs
    have hbc : b ≤ c := (List.pairwise_cons.mp hpair).1 c List.mem_cons_self
    have hpair_rs : (c :: rs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hlast_rs : (c :: rs).getLast hne_rs = n := by simpa using hlast
    have hcn : c ≤ n := by
      have hmem := List.getLast_mem hne_rs
      rw [List.mem_cons] at hmem
      rcases hmem with h | h
      · rw [← h, hlast_rs]
      · rw [← hlast_rs]
        exact (List.pairwise_cons.mp hpair_rs).1 _ h
    have ih := telescoping_getD_sub c rs hne_rs hpair_rs hlast_rs
    rw [List.length_cons, Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range rs.length,
          ((b :: c :: rs).getD (k + 1 + 1) 0 - (b :: c :: rs).getD (k + 1) 0) =
        ∑ k ∈ Finset.range rs.length,
          ((c :: rs).getD (k + 1) 0 - (c :: rs).getD k 0) := rfl
    have hzero : (b :: c :: rs).getD 1 0 - (b :: c :: rs).getD 0 0 = c - b := rfl
    rw [hshift, hzero, ih]
    omega

private lemma sum_interior_eq_sum_range_getD :
    ∀ (l : List ℕ) (hl : l ≠ []), l.Pairwise (· ≤ ·) → l.getLast hl = n →
      ((l.dropLast.drop 1).map fun j ↦ n - j).sum =
        ∑ i ∈ Finset.range (l.length - 1), i * (l.getD (i + 1) 0 - l.getD i 0)
  | [], hl, _, _ => absurd rfl hl
  | [_], _, _, _ => by simp
  | a :: b :: rest, _, hpair, hlast => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have hpair' : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hlast' : (b :: rest).getLast hne = n := by simpa using hlast
    have ih := sum_interior_eq_sum_range_getD (b :: rest) hne hpair' hlast'
    cases rest with
    | nil =>
      simp
    | cons c rs =>
      have htel := telescoping_getD_sub b (c :: rs) hne hpair' hlast'
      have hdrop : ((a :: b :: c :: rs).dropLast.drop 1) =
          b :: ((b :: c :: rs).dropLast.drop 1) := rfl
      rw [hdrop, List.map_cons, List.sum_cons, ih]
      have hlen : (a :: b :: c :: rs).length - 1 = (c :: rs).length + 1 := rfl
      have hlen2 : (b :: c :: rs).length - 1 = (c :: rs).length := rfl
      rw [hlen, hlen2, Finset.sum_range_succ']
      have hshift : ∑ k ∈ Finset.range (c :: rs).length,
            (k + 1) * ((a :: b :: c :: rs).getD (k + 1 + 1) 0 -
              (a :: b :: c :: rs).getD (k + 1) 0) =
          ∑ k ∈ Finset.range (c :: rs).length,
            ((b :: c :: rs).getD (k + 1) 0 - (b :: c :: rs).getD k 0) +
          ∑ k ∈ Finset.range (c :: rs).length,
            k * ((b :: c :: rs).getD (k + 1) 0 - (b :: c :: rs).getD k 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (k + 1) * ((b :: c :: rs).getD (k + 1) 0 - (b :: c :: rs).getD k 0) = _
        ring
      have hzero : 0 * ((a :: b :: c :: rs).getD 1 0 - (a :: b :: c :: rs).getD 0 0) = 0 :=
        Nat.zero_mul _
      rw [hzero, add_zero, hshift, htel]

/-- Abel summation identity expressing `D.bounce` as `∑ i, i * (j_{i+1} - j_i)` along
`D.bouncePoints`. -/
theorem bounce_eq_sum_idx_mul_sub (D : GridDyckPath n) :
    D.bounce = ∑ i : Fin (D.bouncePoints.length - 1),
      i.val * (D.bouncePoints[i.val + 1]'(by omega) - D.bouncePoints[i.val]'(by omega)) := by
  rw [bounce_def, sum_interior_eq_sum_range_getD D.bouncePoints D.bouncePoints_ne_nil
    (D.pairwise_lt_bouncePoints.imp le_of_lt) D.getLast_bouncePoints,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]

private lemma list_sum_le_length_mul :
    ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) → l.sum ≤ l.length * B
  | [], _, _ => by simp
  | x :: xs, B, h => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx : x ≤ B := h x List.mem_cons_self
    have hxs : xs.sum ≤ xs.length * B :=
      list_sum_le_length_mul xs B fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

/-- Coarse upper bound `D.bounce ≤ n * n`. -/
theorem bounce_le_mul_self (D : GridDyckPath n) : D.bounce ≤ n * n := by
  have hlen : (D.bouncePoints.dropLast.drop 1).length ≤ n := by
    have hsub : D.bouncePoints ⊆ List.range (n + 1) := fun x hx ↦
      List.mem_range.mpr (Nat.lt_succ_of_le (D.le_of_mem_bouncePoints hx))
    have h1 : D.bouncePoints.length ≤ n + 1 := by
      simpa using D.pairwise_lt_bouncePoints.nodup.length_le_of_subset hsub
    simp only [List.length_drop, List.length_dropLast]
    omega
  rw [bounce_def]
  have hbound : ∀ x ∈ (D.bouncePoints.dropLast.drop 1).map (fun j ↦ n - j), x ≤ n := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.sub_le n j
  calc
    ((D.bouncePoints.dropLast.drop 1).map fun j ↦ n - j).sum
      ≤ ((D.bouncePoints.dropLast.drop 1).map fun j ↦ n - j).length * n :=
        list_sum_le_length_mul _ n hbound
    _ ≤ n * n := by rw [List.length_map]; exact Nat.mul_le_mul_right n hlen

end Bounce

end GridDyckPath

/-! ### Carlitz–Riordan and MacMahon $q$-Catalan polynomials -/

section QCatalan

/-- The Carlitz–Riordan $q$-Catalan sequence `C_n(q)` over a semiring `R`, defined recursively by
`C_0(q) = 1` and `C_{n+1}(q) = ∑ i : Fin (n + 1), q ^ i * C_i(q) * C_{n - i}(q)`. -/
def carlitzRiordanCatalan {R : Type*} [Semiring R] : ℕ → R → R
  | 0, _ => 1
  | n + 1, q =>
    ∑ i : Fin (n + 1),
      q ^ (i : ℕ) * carlitzRiordanCatalan i q * carlitzRiordanCatalan (n - i) q
termination_by n _ => n
decreasing_by
  · exact i.isLt
  · omega

@[simp, grind =]
theorem carlitzRiordanCatalan_zero {R : Type*} [Semiring R] (q : R) :
    carlitzRiordanCatalan 0 q = 1 := by
  rw [carlitzRiordanCatalan]

/-- Convolution recurrence for `carlitzRiordanCatalan (n + 1) q`. -/
theorem carlitzRiordanCatalan_succ {R : Type*} [Semiring R] (n : ℕ) (q : R) :
    carlitzRiordanCatalan (n + 1) q =
      ∑ i : Fin (n + 1),
        q ^ (i : ℕ) * carlitzRiordanCatalan i q * carlitzRiordanCatalan (n - i) q := by
  rw [carlitzRiordanCatalan]

/-- Ring homomorphisms preserve `carlitzRiordanCatalan`. -/
theorem map_carlitzRiordanCatalan {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n : ℕ) (q : R) :
    f (carlitzRiordanCatalan n q) = carlitzRiordanCatalan n (f q) := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [carlitzRiordanCatalan_succ, carlitzRiordanCatalan_succ, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ih i.val i.isLt, ih (k - i.val) (by omega)]

/-- Specializing `carlitzRiordanCatalan` at `q = 1` recovers `(catalan n : R)`. -/
@[simp, grind =]
theorem carlitzRiordanCatalan_one_right {R : Type*} [Semiring R] (n : ℕ) :
    carlitzRiordanCatalan n (1 : R) = (catalan n : R) := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [carlitzRiordanCatalan_succ, catalan_succ, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ih i.val i.isLt, ih (k - i.val) (by omega)]

/-- The characteristic-free MacMahon $q$-Catalan sequence `D_n(q)` over a ring `R`, defined by
`D_0(q) = 1` and `D_{n+1}(q) = qBinom q (2 * (n + 1)) (n + 1) - q * qBinom q (2 * (n + 1)) n`. -/
def macMahonCatalan {R : Type*} [Ring R] : ℕ → R → R
  | 0, _ => 1
  | n + 1, q =>
    QAnalogue.qBinom q (2 * (n + 1)) (n + 1) - q * QAnalogue.qBinom q (2 * (n + 1)) n

theorem macMahonCatalan_def {R : Type*} [Ring R] (n : ℕ) (q : R) :
    macMahonCatalan n q =
      match n with
      | 0 => 1
      | m + 1 =>
        QAnalogue.qBinom q (2 * (m + 1)) (m + 1) - q * QAnalogue.qBinom q (2 * (m + 1)) m := by
  cases n <;> rfl

@[simp, grind =]
theorem macMahonCatalan_zero {R : Type*} [Ring R] (q : R) :
    macMahonCatalan 0 q = 1 := rfl

@[simp, grind =]
theorem macMahonCatalan_succ {R : Type*} [Ring R] (n : ℕ) (q : R) :
    macMahonCatalan (n + 1) q =
      QAnalogue.qBinom q (2 * (n + 1)) (n + 1) - q * QAnalogue.qBinom q (2 * (n + 1)) n := rfl

/-- Ring homomorphisms preserve `macMahonCatalan`. -/
theorem map_macMahonCatalan {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) (q : R) :
    f (macMahonCatalan n q) = macMahonCatalan n (f q) := by
  cases n with
  | zero => simp
  | succ m => simp [QAnalogue.map_qBinom]

private lemma qInt_mul_macMahonCatalan_commRing {A : Type*} [CommRing A] (n : ℕ) (q : A) :
    QAnalogue.qInt q (n + 1) * macMahonCatalan n q = QAnalogue.qBinom q (2 * n) n := by
  cases n with
  | zero => simp
  | succ m =>
    have habs₁ := QAnalogue.qBinom_succ_mul_qInt q (2 * m + 1) m
    have habs₂ := QAnalogue.qBinom_mul_qInt_sub q (2 * m + 1) m
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have hsub : 2 * m + 1 + 1 - m = m + 2 := by omega
    rw [hsub] at habs₂
    have heq : QAnalogue.qBinom q (2 * (m + 1)) (m + 1) * QAnalogue.qInt q (m + 1) =
        QAnalogue.qBinom q (2 * (m + 1)) m * QAnalogue.qInt q (m + 2) := by
      rw [h2m]
      exact habs₁.trans habs₂.symm
    rw [macMahonCatalan_succ]
    calc
      QAnalogue.qInt q (m + 2) *
          (QAnalogue.qBinom q (2 * (m + 1)) (m + 1) - q * QAnalogue.qBinom q (2 * (m + 1)) m)
        = (1 + q * QAnalogue.qInt q (m + 1)) * QAnalogue.qBinom q (2 * (m + 1)) (m + 1) -
            q * (QAnalogue.qBinom q (2 * (m + 1)) m * QAnalogue.qInt q (m + 2)) := by
            rw [← QAnalogue.qInt_succ' q (m + 1)]
            ring
      _ = QAnalogue.qBinom q (2 * (m + 1)) (m + 1) +
            q * (QAnalogue.qBinom q (2 * (m + 1)) (m + 1) * QAnalogue.qInt q (m + 1) -
              QAnalogue.qBinom q (2 * (m + 1)) m * QAnalogue.qInt q (m + 2)) := by
            ring
      _ = QAnalogue.qBinom q (2 * (m + 1)) (m + 1) := by
            rw [heq, sub_self, mul_zero, add_zero]

/-- Characteristic-free MacMahon $q$-Catalan identity over any ring `R`:
`[n + 1]_q * macMahonCatalan n q = qBinom q (2 * n) n`. -/
theorem qInt_mul_macMahonCatalan {R : Type*} [Ring R] (n : ℕ) (q : R) :
    QAnalogue.qInt q (n + 1) * macMahonCatalan n q = QAnalogue.qBinom q (2 * n) n := by
  let ev : Polynomial ℤ →+* R :=
    Polynomial.eval₂RingHom' (Int.castRingHom R) q fun c ↦ Int.cast_commute c q
  have hpoly := qInt_mul_macMahonCatalan_commRing n (Polynomial.X : Polynomial ℤ)
  have hmap := congrArg ev hpoly
  have hX : ev Polynomial.X = q := Polynomial.eval₂_X _ q
  simpa only [map_mul, QAnalogue.map_qInt, map_macMahonCatalan, QAnalogue.map_qBinom, hX] using hmap

/-- Specializing `macMahonCatalan` at `q = 1` recovers `(catalan n : R)` over any ring `R`. -/
@[simp, grind =]
theorem macMahonCatalan_one_right {R : Type*} [Ring R] (n : ℕ) :
    macMahonCatalan n (1 : R) = (catalan n : R) := by
  have hint : macMahonCatalan n (1 : ℤ) = (catalan n : ℤ) := by
    have hmul := qInt_mul_macMahonCatalan n (1 : ℤ)
    rw [QAnalogue.qInt_one_left, QAnalogue.qBinom_one_left] at hmul
    have hcat : ((n + 1 : ℕ) : ℤ) * (catalan n : ℤ) = (Nat.choose (2 * n) n : ℤ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom n
    exact mul_left_cancel₀ (by positivity : ((n + 1 : ℕ) : ℤ) ≠ 0) (hmul.trans hcat.symm)
  have hcast := map_macMahonCatalan (Int.castRingHom R) n 1
  rw [hint] at hcast
  simpa using hcast.symm

end QCatalan

/-! ### Garsia–Haglund $q,t$-Catalan polynomials and universal properties -/

section QtCatalan

/-- Garsia–Haglund combinatorial $q,t$-Catalan sum
`∑ D : GridDyckPath n, q ^ D.area * t ^ D.bounce` over a semiring `R`. -/
noncomputable def qtCatalan {R : Type*} [Semiring R] (n : ℕ) (q t : R) : R :=
  ∑ D : GridDyckPath n, q ^ D.area * t ^ D.bounce

theorem qtCatalan_def {R : Type*} [Semiring R] (n : ℕ) (q t : R) :
    qtCatalan n q t = ∑ D : GridDyckPath n, q ^ D.area * t ^ D.bounce := rfl

/-- Ring homomorphisms preserve `qtCatalan`. -/
theorem map_qtCatalan {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) (q t : R) :
    f (qtCatalan n q t) = qtCatalan n (f q) (f t) := by
  simp [qtCatalan_def]

/-- Joint `(area, bounce)` fiber decomposition of `qtCatalan n q t` over
`Finset.range (n * n + 1)`. -/
theorem qtCatalan_eq_sum_fiber {R : Type*} [Semiring R] (n : ℕ) (q t : R) :
    qtCatalan n q t =
      ∑ a ∈ Finset.range (n * n + 1), ∑ b ∈ Finset.range (n * n + 1),
        (Finset.univ.filter fun D : GridDyckPath n ↦ D.area = a ∧ D.bounce = b).card •
          (q ^ a * t ^ b) := by
  rw [qtCatalan_def]
  let box : Finset (ℕ × ℕ) := Finset.range (n * n + 1) ×ˢ Finset.range (n * n + 1)
  have hmem : ∀ D : GridDyckPath n, D ∈ (Finset.univ : Finset (GridDyckPath n)) →
      (D.area, D.bounce) ∈ box := fun D _ ↦ by
    simp only [box, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le D.area_le_mul_self, Nat.lt_succ_of_le D.bounce_le_mul_self⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  simp only [box, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hcongr : ∑ D ∈ Finset.univ.filter (fun D : GridDyckPath n ↦ (D.area, D.bounce) = (a, b)),
        q ^ D.area * t ^ D.bounce =
      ∑ _D ∈ Finset.univ.filter (fun D : GridDyckPath n ↦ D.area = a ∧ D.bounce = b),
        q ^ a * t ^ b := by
    refine Finset.sum_congr ?_ fun D hD ↦ ?_
    · ext D; simp [Prod.ext_iff]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
      rw [hD.1, hD.2]
  rw [hcongr, Finset.sum_const]

/-- Universal combinatorial $q,t$-Catalan polynomial `C_n(X_0, X_1) ∈ MvPolynomial (Fin 2) ℤ`,
where `X 0` tracks `area` and `X 1` tracks `bounce`. -/
noncomputable def qtCatalanPoly (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  qtCatalan n (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem qtCatalanPoly_def (n : ℕ) :
    qtCatalanPoly n = qtCatalan n (MvPolynomial.X 0) (MvPolynomial.X 1) := rfl

/-- Evaluating `qtCatalanPoly n` via `MvPolynomial.eval₂ f g` into any commutative semiring `R`
recovers `qtCatalan n (g 0) (g 1)`. -/
@[simp, grind =]
theorem eval₂_qtCatalanPoly {R : Type*} [CommSemiring R] (f : ℤ →+* R) (g : Fin 2 → R) (n : ℕ) :
    MvPolynomial.eval₂ f g (qtCatalanPoly n) = qtCatalan n (g 0) (g 1) := by
  simpa [qtCatalanPoly_def] using map_qtCatalan (MvPolynomial.eval₂Hom f g) n
    (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Evaluating `qtCatalanPoly n` in `ℤ` at `g : Fin 2 → ℤ` gives `qtCatalan n (g 0) (g 1)`. -/
@[simp, grind =]
theorem eval_qtCatalanPoly (g : Fin 2 → ℤ) (n : ℕ) :
    MvPolynomial.eval g (qtCatalanPoly n) = qtCatalan n (g 0) (g 1) :=
  eval₂_qtCatalanPoly (RingHom.id ℤ) g n

/-- Algebra evaluation of `qtCatalanPoly n` into a commutative ring `R` at `g : Fin 2 → R` gives
`qtCatalan n (g 0) (g 1)`. -/
@[simp, grind =]
theorem aeval_qtCatalanPoly {R : Type*} [CommRing R] (g : Fin 2 → R) (n : ℕ) :
    MvPolynomial.aeval g (qtCatalanPoly n) = qtCatalan n (g 0) (g 1) :=
  eval₂_qtCatalanPoly (algebraMap ℤ R) g n

/-- Coefficient extraction on `qtCatalanPoly n`: the coefficient of `X_0^{d 0} X_1^{d 1}` equals
the integer cardinality of grid Dyck paths of semilength `n` with `area = d 0` and
`bounce = d 1`. -/
theorem coeff_qtCatalanPoly (n : ℕ) (d : Fin 2 →₀ ℕ) :
    (qtCatalanPoly n).coeff d =
      ((Finset.univ.filter fun D : GridDyckPath n ↦ D.area = d 0 ∧ D.bounce = d 1).card : ℤ) := by
  rw [qtCatalanPoly_def, qtCatalan_def, MvPolynomial.coeff_sum]
  have hmon : ∀ D : GridDyckPath n,
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ D.area *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ D.bounce =
        MvPolynomial.monomial (Finsupp.single 0 D.area + Finsupp.single 1 D.bounce) 1 := by
    intro D
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hiff : ∀ D : GridDyckPath n,
      d = Finsupp.single (0 : Fin 2) D.area + Finsupp.single (1 : Fin 2) D.bounce ↔
        D.area = d 0 ∧ D.bounce = d 1 := by
    intro D
    rw [eq_comm, Finsupp.ext_iff, Fin.forall_fin_two]
    simp
  calc
    ∑ D : GridDyckPath n,
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ D.area * MvPolynomial.X 1 ^ D.bounce).coeff d
      = ∑ D : GridDyckPath n, (if D.area = d 0 ∧ D.bounce = d 1 then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun D _ ↦ ?_
          rw [hmon D, MvPolynomial.coeff_monomial]
          simp only [hiff D]
    _ = ((Finset.univ.filter fun D : GridDyckPath n ↦ D.area = d 0 ∧ D.bounce = d 1).card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Specializing `qtCatalan n q t` at `q = 1, t = 1` recovers `(catalan n : R)`. -/
@[simp, grind =]
theorem qtCatalan_one_one {R : Type*} [Semiring R] (n : ℕ) :
    qtCatalan n (1 : R) 1 = (catalan n : R) := by
  simp [qtCatalan_def, card_gridDyckPath]

end QtCatalan

/-! ### Explicit evaluations and unconditional $q,t$-symmetry for $n \le 3$ -/

section SmallEvaluations

private def gridDyckZero : GridDyckPath 0 :=
  ⟨![(0, 0)], rfl, rfl, fun i ↦ Fin.elim0 i, by decide⟩

private def gridDyckOne : GridDyckPath 1 :=
  ⟨![(0, 0), (0, 1), (1, 1)], rfl, rfl, by decide, by decide⟩

private def gridDyckTwo0 : GridDyckPath 2 :=
  ⟨![(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)], rfl, rfl, by decide, by decide⟩

private def gridDyckTwo1 : GridDyckPath 2 :=
  ⟨![(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)], rfl, rfl, by decide, by decide⟩

private def gridDyckThree0 : GridDyckPath 3 :=
  ⟨![(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (3, 3)], rfl, rfl, by decide, by decide⟩

private def gridDyckThree1 : GridDyckPath 3 :=
  ⟨![(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 3)], rfl, rfl, by decide, by decide⟩

private def gridDyckThree2 : GridDyckPath 3 :=
  ⟨![(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 3), (3, 3)], rfl, rfl, by decide, by decide⟩

private def gridDyckThree3 : GridDyckPath 3 :=
  ⟨![(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 3), (3, 3)], rfl, rfl, by decide, by decide⟩

private def gridDyckThree4 : GridDyckPath 3 :=
  ⟨![(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)], rfl, rfl, by decide, by decide⟩

private lemma univ_eq_of_nodup_length_eq_card {α : Type*} [Fintype α] [DecidableEq α] (l : List α)
    (hnodup : l.Nodup) (hlen : l.length = Fintype.card α) :
    (Finset.univ : Finset α) = l.toFinset := by
  symm
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_univ, List.toFinset_card_of_nodup hnodup, hlen]

/-- Base evaluation `qtCatalan 0 q t = 1` over any semiring `R`. -/
@[simp, grind =]
theorem qtCatalan_zero {R : Type*} [Semiring R] (q t : R) :
    qtCatalan 0 q t = 1 := by
  let l : List (GridDyckPath 0) := [gridDyckZero]
  have hnodup : l.Nodup := by decide
  have huniv : (Finset.univ : Finset (GridDyckPath 0)) = l.toFinset :=
    univ_eq_of_nodup_length_eq_card l hnodup (by rw [card_gridDyckPath, catalan_zero]; rfl)
  have hstat : gridDyckZero.area = 0 ∧ gridDyckZero.bounce = 0 := by decide
  rw [qtCatalan_def, huniv, List.sum_toFinset _ hnodup]
  simp [l, hstat.1, hstat.2]

/-- Evaluation `qtCatalan 1 q t = 1` over any semiring `R`. -/
@[simp, grind =]
theorem qtCatalan_one {R : Type*} [Semiring R] (q t : R) :
    qtCatalan 1 q t = 1 := by
  let l : List (GridDyckPath 1) := [gridDyckOne]
  have hnodup : l.Nodup := by decide
  have huniv : (Finset.univ : Finset (GridDyckPath 1)) = l.toFinset :=
    univ_eq_of_nodup_length_eq_card l hnodup (by rw [card_gridDyckPath, catalan_one]; rfl)
  have hstat : gridDyckOne.area = 0 ∧ gridDyckOne.bounce = 0 := by decide
  rw [qtCatalan_def, huniv, List.sum_toFinset _ hnodup]
  simp [l, hstat.1, hstat.2]

/-- Evaluation `qtCatalan 2 q t = q + t` over any semiring `R`. -/
theorem qtCatalan_two {R : Type*} [Semiring R] (q t : R) :
    qtCatalan 2 q t = q + t := by
  let l : List (GridDyckPath 2) := [gridDyckTwo0, gridDyckTwo1]
  have hnodup : l.Nodup := by decide
  have huniv : (Finset.univ : Finset (GridDyckPath 2)) = l.toFinset :=
    univ_eq_of_nodup_length_eq_card l hnodup (by rw [card_gridDyckPath, catalan_two]; rfl)
  have hs0 : gridDyckTwo0.area = 1 ∧ gridDyckTwo0.bounce = 0 := by decide
  have hs1 : gridDyckTwo1.area = 0 ∧ gridDyckTwo1.bounce = 1 := by decide
  rw [qtCatalan_def, huniv, List.sum_toFinset _ hnodup]
  simp [l, hs0.1, hs0.2, hs1.1, hs1.2]

/-- Evaluation `qtCatalan 3 q t = q ^ 3 + q ^ 2 * t + q * t + q * t ^ 2 + t ^ 3` over any
semiring `R`. -/
theorem qtCatalan_three {R : Type*} [Semiring R] (q t : R) :
    qtCatalan 3 q t = q ^ 3 + q ^ 2 * t + q * t + q * t ^ 2 + t ^ 3 := by
  let l : List (GridDyckPath 3) :=
    [gridDyckThree0, gridDyckThree1, gridDyckThree2, gridDyckThree3, gridDyckThree4]
  have hnodup : l.Nodup := by decide
  have huniv : (Finset.univ : Finset (GridDyckPath 3)) = l.toFinset :=
    univ_eq_of_nodup_length_eq_card l hnodup (by rw [card_gridDyckPath, catalan_three]; rfl)
  have hs0 : gridDyckThree0.area = 3 ∧ gridDyckThree0.bounce = 0 := by decide
  have hs1 : gridDyckThree1.area = 2 ∧ gridDyckThree1.bounce = 1 := by decide
  have hs2 : gridDyckThree2.area = 1 ∧ gridDyckThree2.bounce = 1 := by decide
  have hs3 : gridDyckThree3.area = 1 ∧ gridDyckThree3.bounce = 2 := by decide
  have hs4 : gridDyckThree4.area = 0 ∧ gridDyckThree4.bounce = 3 := by decide
  rw [qtCatalan_def, huniv, List.sum_toFinset _ hnodup]
  simp only [l, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    hs0.1, hs0.2, hs1.1, hs1.2, hs2.1, hs2.2, hs3.1, hs3.2, hs4.1, hs4.2,
    pow_zero, pow_one, mul_one, one_mul]
  ac_rfl

/-- Unconditional $q,t$-symmetry of `qtCatalan n q t` for all `n ≤ 3` over any commutative semiring,
proved directly in Lean with standard axioms. -/
theorem qtCatalan_symm_of_le_three {R : Type*} [CommSemiring R] {n : ℕ} (hn : n ≤ 3) (q t : R) :
    qtCatalan n q t = qtCatalan n t q := by
  interval_cases n
  · simp
  · simp
  · rw [qtCatalan_two, qtCatalan_two, add_comm]
  · rw [qtCatalan_three, qtCatalan_three]; ring

/-- Unconditional $q,t$-symmetry of the universal polynomial `qtCatalanPoly n` for all `n ≤ 3`
in Lean with standard axioms. -/
theorem qtCatalanPoly_symm_of_le_three {n : ℕ} (hn : n ≤ 3) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (qtCatalanPoly n) = qtCatalanPoly n := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let f : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    (MvPolynomial.rename (R := ℤ) σ).toRingHom
  have hmap := map_qtCatalan f n (MvPolynomial.X 0) (MvPolynomial.X 1)
  have hf : ∀ p, f p = MvPolynomial.rename σ p := fun _ ↦ rfl
  rw [hf, hf, hf, MvPolynomial.rename_X, MvPolynomial.rename_X] at hmap
  simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hmap
  rw [qtCatalanPoly_def, hmap]
  exact qtCatalan_symm_of_le_three hn (MvPolynomial.X 1) (MvPolynomial.X 0)

end SmallEvaluations

end Combinatorics
