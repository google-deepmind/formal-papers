module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Toroidal (Modular) $N$-Queens Placements and Pólya's Characterization

This module develops the combinatorial theory of non-attacking queen placements on the doubly
periodic (toroidal) $n \times n$ chessboard $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$,
classically known as the *modular $n$-queens problem*. Assigning one queen in each row
$k \in \mathbb{Z}/n\mathbb{Z}$ at column $c(k) \in \mathbb{Z}/n\mathbb{Z}$ yields a non-attacking
toroidal configuration if and only if the column map $k \mapsto c(k)$, the modular anti-diagonal
map $k \mapsto c(k) + k$, and the modular main-diagonal map $k \mapsto c(k) - k$ are all injective.

We construct the explicit linear placement $c(k) = 2k$ when $\gcd(n, 6) = 1$, and prove Pólya's
characterization (1918): for every positive integer $n$, a modular $n$-queens placement exists if
and only if $\gcd(n, 6) = 1$, all under standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.IsModularQueensPlacement`: predicate that `c : ZMod n → ZMod n` has
  injective column, sum-diagonal, and difference-diagonal maps.
- `PaperLib.Combinatorics.linearModularQueens`: the linear toroidal placement `k ↦ 2 * k` on
  `ZMod n`.
- `PaperLib.Combinatorics.IsFinModularQueensPlacement`: `Fin n → Fin n` formulation of modular
  `n`-queens placements via modular residues.

## Main results

- `PaperLib.Combinatorics.isModularQueensPlacement_iff_pairwise`: pairwise distinctness
  characterization across rows `k ≠ j`.
- `PaperLib.Combinatorics.IsModularQueensPlacement.bijective`,
  `PaperLib.Combinatorics.IsModularQueensPlacement.bijective_add`,
  `PaperLib.Combinatorics.IsModularQueensPlacement.bijective_sub`: bijectivity of the column and
  both modular diagonal maps for positive `n`.
- `PaperLib.Combinatorics.isModularQueensPlacement_linearModularQueens`: `linearModularQueens n`
  is a valid modular `n`-queens placement whenever `Nat.Coprime n 6`.
- `PaperLib.Combinatorics.IsModularQueensPlacement.coprime_six`: every modular `n`-queens
  placement on a nonempty board (`[NeZero n]`) forces `Nat.Coprime n 6`.
- `PaperLib.Combinatorics.exists_isModularQueensPlacement_iff_coprime_six`: **Pólya's toroidal
  $n$-queens theorem** (`(∃ c, IsModularQueensPlacement c) ↔ Nat.Coprime n 6`).
- `PaperLib.Combinatorics.exists_isFinModularQueensPlacement_iff_coprime_six`: `Fin n → Fin n`
  version of Pólya's theorem.

## References

* G. Pólya, *Über die "doppelt-periodischen" Lösungen des $n$-Damen-Problems*, in W. Ahrens,
  *Mathematische Unterhaltungen und Spiele*, Bd. II, 2nd ed., Teubner, Leipzig (1918), 364–374.
* I. Rivin, I. Vardi, and P. Zimmermann, *The $n$-queens problem*, Amer. Math. Monthly 101
  (1994), 629–639, doi:10.2307/2974691.
* J. Bell and B. Stevens, *A survey of known results and research areas for $n$-queens*,
  Discrete Math. 309 (2009), 1–31, doi:10.1016/j.disc.2007.12.043.
* Natalia G. Berloff, *Complex matter field universal models with optimal scaling for solving
  combinatorial optimization problems*, arXiv:2201.10595 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Toroidal Queen Placements on `ZMod n` -/

/-- A row-indexed placement `c : ZMod n → ZMod n` is a *modular `n`-queens placement* if no two
distinct rows share the same column (`c`), modular anti-diagonal (`k ↦ c k + k`), or modular main
diagonal (`k ↦ c k - k`). -/
def IsModularQueensPlacement {n : ℕ} (c : ZMod n → ZMod n) : Prop :=
  Function.Injective c ∧
    Function.Injective (fun k ↦ c k + k) ∧
    Function.Injective (fun k ↦ c k - k)

/-- Column map injectivity of a modular `n`-queens placement. -/
theorem IsModularQueensPlacement.injective {n : ℕ} {c : ZMod n → ZMod n}
    (hc : IsModularQueensPlacement c) : Function.Injective c :=
  hc.1

/-- Modular anti-diagonal map injectivity of a modular `n`-queens placement. -/
theorem IsModularQueensPlacement.injective_add {n : ℕ} {c : ZMod n → ZMod n}
    (hc : IsModularQueensPlacement c) : Function.Injective (fun k ↦ c k + k) :=
  hc.2.1

/-- Modular main-diagonal map injectivity of a modular `n`-queens placement. -/
theorem IsModularQueensPlacement.injective_sub {n : ℕ} {c : ZMod n → ZMod n}
    (hc : IsModularQueensPlacement c) : Function.Injective (fun k ↦ c k - k) :=
  hc.2.2

/-- Pairwise non-attacking characterization of modular `n`-queens placements across distinct rows
`k ≠ j`. -/
theorem isModularQueensPlacement_iff_pairwise {n : ℕ} {c : ZMod n → ZMod n} :
    IsModularQueensPlacement c ↔
      ∀ k j : ZMod n, k ≠ j → c k ≠ c j ∧ c k + k ≠ c j + j ∧ c k - k ≠ c j - j := by
  refine ⟨fun hc k j hkj ↦ ⟨fun h ↦ hkj (hc.injective h), fun h ↦ hkj (hc.injective_add h),
    fun h ↦ hkj (hc.injective_sub h)⟩, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · intro k j hkj
    by_contra hne
    exact (h k j hne).1 hkj
  · intro k j hkj
    by_contra hne
    exact (h k j hne).2.1 hkj
  · intro k j hkj
    by_contra hne
    exact (h k j hne).2.2 hkj

/-- On a finite board (`[NeZero n]`), the column assignment of a modular `n`-queens placement is
bijective. -/
theorem IsModularQueensPlacement.bijective {n : ℕ} [NeZero n] {c : ZMod n → ZMod n}
    (hc : IsModularQueensPlacement c) : Function.Bijective c :=
  Finite.injective_iff_bijective.mp hc.injective

/-- On a finite board (`[NeZero n]`), the modular anti-diagonal assignment `k ↦ c k + k` is
bijective. -/
theorem IsModularQueensPlacement.bijective_add {n : ℕ} [NeZero n] {c : ZMod n → ZMod n}
    (hc : IsModularQueensPlacement c) : Function.Bijective (fun k ↦ c k + k) :=
  Finite.injective_iff_bijective.mp hc.injective_add

/-- On a finite board (`[NeZero n]`), the modular main-diagonal assignment `k ↦ c k - k` is
bijective. -/
theorem IsModularQueensPlacement.bijective_sub {n : ℕ} [NeZero n] {c : ZMod n → ZMod n}
    (hc : IsModularQueensPlacement c) : Function.Bijective (fun k ↦ c k - k) :=
  Finite.injective_iff_bijective.mp hc.injective_sub

/-! ### 2. Linear Construction When $\gcd(n, 6) = 1$ -/

/-- The canonical linear toroidal queen placement `k ↦ 2 * k` on `ZMod n`. -/
def linearModularQueens (n : ℕ) (k : ZMod n) : ZMod n :=
  2 * k

/-- Evaluation of `linearModularQueens n` at row `k`. -/
theorem linearModularQueens_apply (n : ℕ) (k : ZMod n) :
    linearModularQueens n k = 2 * k := by
  rfl

/-- At row `0`, `linearModularQueens n 0 = 0`. -/
@[simp]
theorem linearModularQueens_zero (n : ℕ) :
    linearModularQueens n 0 = 0 := by
  simp [linearModularQueens]

/-- Additivity of `linearModularQueens n` on `ZMod n`. -/
@[simp]
theorem linearModularQueens_add (n : ℕ) (k j : ZMod n) :
    linearModularQueens n (k + j) = linearModularQueens n k + linearModularQueens n j := by
  simp [linearModularQueens, mul_add]

private lemma mul_natCast_injective_of_coprime {n m : ℕ} (h : m.Coprime n) :
    Function.Injective (fun k : ZMod n ↦ (m : ZMod n) * k) := by
  intro k j hkj
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime m h
  have hu : (u : ZMod n) = (m : ZMod n) := ZMod.coe_unitOfCoprime m h
  have hmul : (u : ZMod n) * k = (u : ZMod n) * j := by simpa only [hu] using hkj
  exact Units.mul_right_inj u |>.mp hmul

/-- Whenever `n` is coprime to `6`, `linearModularQueens n` (`k ↦ 2 * k`) is a valid modular
`n`-queens placement. -/
theorem isModularQueensPlacement_linearModularQueens {n : ℕ} (hn : n.Coprime 6) :
    IsModularQueensPlacement (linearModularQueens n) := by
  have h2 : (2 : ℕ).Coprime n :=
    (hn.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 : (3 : ℕ).Coprime n :=
    (hn.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  refine ⟨?_, ?_, ?_⟩
  · unfold linearModularQueens
    simpa only [Nat.cast_ofNat] using mul_natCast_injective_of_coprime h2
  · have hfun : (fun k : ZMod n ↦ linearModularQueens n k + k) = fun k ↦ (3 : ZMod n) * k := by
      ext k
      simp only [linearModularQueens]
      ring
    rw [hfun]
    exact mul_natCast_injective_of_coprime h3
  · have hfun : (fun k : ZMod n ↦ linearModularQueens n k - k) = id := by
      ext k
      simp only [linearModularQueens, id_eq]
      ring
    rw [hfun]
    exact Function.injective_id

/-! ### 3. Moment Obstructions and Pólya's Theorem -/

private lemma natCast_fin_bijective (n : ℕ) [NeZero n] :
    Function.Bijective (fun i : Fin n ↦ (i.val : ZMod n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, by simp only [Fintype.card_fin, ZMod.card]⟩
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
  exact Fin.ext hval

private lemma sum_zmod_id_eq_natCast_range (n : ℕ) [NeZero n] :
    (∑ k : ZMod n, k) = ((∑ i ∈ Finset.range n, i : ℕ) : ZMod n) := by
  have hbij := natCast_fin_bijective n
  rw [← Fintype.sum_bijective _ hbij (fun i : Fin n ↦ (i.val : ZMod n)) (fun k ↦ k) (fun _ ↦ rfl)]
  rw [Fin.sum_univ_eq_sum_range]
  exact (map_sum (Nat.castRingHom (ZMod n)) (fun i ↦ i) (Finset.range n)).symm

private lemma sum_zmod_sq_eq_natCast_range (n : ℕ) [NeZero n] :
    (∑ k : ZMod n, k ^ 2) = ((∑ i ∈ Finset.range n, i ^ 2 : ℕ) : ZMod n) := by
  have hbij := natCast_fin_bijective n
  rw [← Fintype.sum_bijective _ hbij (fun i : Fin n ↦ ((i.val : ZMod n) ^ 2))
    (fun k ↦ k ^ 2) (fun _ ↦ rfl)]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ZMod n) ^ 2) n]
  rw [Finset.sum_congr rfl fun i _ ↦ (Nat.cast_pow i 2).symm]
  exact (map_sum (Nat.castRingHom (ZMod n)) (fun i ↦ i ^ 2) (Finset.range n)).symm

private lemma sum_range_two_mul_add (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), i) + m = (2 * m) * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

private lemma two_mul_sum_range_three_mul_sq_add (m : ℕ) :
    2 * (∑ i ∈ Finset.range (3 * m), i ^ 2) + (3 * m) * (3 * m) =
      (3 * m) * (6 * m ^ 2) + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    nlinarith

/-- First- and second-moment conservation in `ZMod n` forces `Nat.Coprime n 6` whenever a modular
`n`-queens placement exists on a nonempty board. -/
theorem IsModularQueensPlacement.coprime_six {n : ℕ} [NeZero n] {c : ZMod n → ZMod n}
    (hc : IsModularQueensPlacement c) : n.Coprime 6 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  -- Step 1: First moment vanishes, ruling out `2 ∣ n`.
  have hS1_c : (∑ k : ZMod n, c k) = ∑ k : ZMod n, k :=
    Fintype.sum_bijective c hc.bijective c id (fun _ ↦ rfl)
  have hS1_add : (∑ k : ZMod n, (c k + k)) = ∑ k : ZMod n, k :=
    Fintype.sum_bijective _ hc.bijective_add (fun k ↦ c k + k) id (fun _ ↦ rfl)
  have hS1_zero : (∑ k : ZMod n, k) = 0 := by
    have hlin : (∑ k : ZMod n, k) + ∑ k : ZMod n, k = ∑ k : ZMod n, k := by
      calc
        (∑ k : ZMod n, k) + ∑ k : ZMod n, k
            = (∑ k : ZMod n, c k) + ∑ k : ZMod n, k := by rw [hS1_c]
        _ = ∑ k : ZMod n, (c k + k) := (Finset.sum_add_distrib).symm
        _ = ∑ k : ZMod n, k := hS1_add
    have hsub := congrArg (fun x ↦ x - ∑ k : ZMod n, k) hlin
    simpa only [add_sub_cancel_right, sub_self] using hsub
  have hnot2 : ¬ 2 ∣ n := by
    rintro ⟨m, rfl⟩
    have hm0 : 0 < m := by omega
    have hcast : (((∑ i ∈ Finset.range (2 * m), i) + m : ℕ) : ZMod (2 * m)) =
        (((2 * m) * m : ℕ) : ZMod (2 * m)) :=
      congrArg Nat.cast (sum_range_two_mul_add m)
    rw [Nat.cast_add, ← sum_zmod_id_eq_natCast_range (2 * m), hS1_zero, zero_add,
      Nat.cast_mul, ZMod.natCast_self, zero_mul] at hcast
    have hdvd : 2 * m ∣ m := (ZMod.natCast_eq_zero_iff m (2 * m)).mp hcast
    have hle : 2 * m ≤ m := Nat.le_of_dvd hm0 hdvd
    omega
  -- Step 2: Twice the second moment vanishes, ruling out `3 ∣ n`.
  have hS2_c : (∑ k : ZMod n, c k ^ 2) = ∑ k : ZMod n, k ^ 2 :=
    Fintype.sum_bijective c hc.bijective (fun k ↦ c k ^ 2) (fun k ↦ k ^ 2) (fun _ ↦ rfl)
  have hS2_add : (∑ k : ZMod n, (c k + k) ^ 2) = ∑ k : ZMod n, k ^ 2 :=
    Fintype.sum_bijective _ hc.bijective_add (fun k ↦ (c k + k) ^ 2) (fun k ↦ k ^ 2)
      (fun _ ↦ rfl)
  have hS2_sub : (∑ k : ZMod n, (c k - k) ^ 2) = ∑ k : ZMod n, k ^ 2 :=
    Fintype.sum_bijective _ hc.bijective_sub (fun k ↦ (c k - k) ^ 2) (fun k ↦ k ^ 2)
      (fun _ ↦ rfl)
  have htwo_S2 : 2 * (∑ k : ZMod n, k ^ 2) = 0 := by
    set S₂ : ZMod n := ∑ k : ZMod n, k ^ 2
    have hquad : S₂ + S₂ = 2 * S₂ + 2 * S₂ := by
      calc
        S₂ + S₂ = (∑ k : ZMod n, (c k + k) ^ 2) + ∑ k : ZMod n, (c k - k) ^ 2 := by
          rw [hS2_add, hS2_sub]
        _ = ∑ k : ZMod n, ((c k + k) ^ 2 + (c k - k) ^ 2) := (Finset.sum_add_distrib).symm
        _ = ∑ k : ZMod n, (2 * c k ^ 2 + 2 * k ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        _ = 2 * (∑ k : ZMod n, c k ^ 2) + 2 * S₂ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * S₂ + 2 * S₂ := by rw [hS2_c]
    have hsub := congrArg (fun x ↦ x - (S₂ + S₂)) hquad
    have hring : 2 * S₂ + 2 * S₂ - (S₂ + S₂) = 2 * S₂ := by ring
    rw [sub_self, hring] at hsub
    exact hsub.symm
  have hnot3 : ¬ 3 ∣ n := by
    rintro ⟨m, rfl⟩
    have hm0 : 0 < m := by omega
    have hcast :
        (((2 * (∑ i ∈ Finset.range (3 * m), i ^ 2) + (3 * m) * (3 * m) : ℕ)) : ZMod (3 * m)) =
          ((((3 * m) * (6 * m ^ 2) + m : ℕ)) : ZMod (3 * m)) :=
      congrArg Nat.cast (two_mul_sum_range_three_mul_sq_add m)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← sum_zmod_sq_eq_natCast_range (3 * m),
      htwo_S2, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, zero_add] at hcast
    have hdvd : 3 * m ∣ m := (ZMod.natCast_eq_zero_iff m (3 * m)).mp hcast.symm
    have hle : 3 * m ≤ m := Nat.le_of_dvd hm0 hdvd
    omega
  -- Step 3: Combine `¬ 2 ∣ n` and `¬ 3 ∣ n` into `n.Coprime 6`.
  have hcop2 : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
  have hcop3 : n.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
  simpa only [show (2 * 3 : ℕ) = 6 by decide] using hcop2.mul_right hcop3

/-- **Pólya's Toroidal $N$-Queens Theorem** (1918): on a nonempty $n \times n$ toroidal board
(`[NeZero n]`), a modular $n$-queens placement exists if and only if $\gcd(n, 6) = 1$. -/
theorem exists_isModularQueensPlacement_iff_coprime_six (n : ℕ) [NeZero n] :
    (∃ c : ZMod n → ZMod n, IsModularQueensPlacement c) ↔ n.Coprime 6 :=
  ⟨fun ⟨_, hc⟩ ↦ hc.coprime_six, fun hn ↦ ⟨linearModularQueens n,
    isModularQueensPlacement_linearModularQueens hn⟩⟩

/-! ### 4. `Fin n → Fin n` Coordinate Formulation -/

/-- A row-to-column assignment `c : Fin n → Fin n` is a *modular `n`-queens placement* in `Fin n`
coordinates if distinct rows `k ≠ j` have distinct columns and distinct modular sum and difference
diagonals in `ZMod n`. -/
def IsFinModularQueensPlacement {n : ℕ} (c : Fin n → Fin n) : Prop :=
  ∀ k j : Fin n, k ≠ j →
    c k ≠ c j ∧
      ((c k : ℕ) + (k : ℕ) : ZMod n) ≠ ((c j : ℕ) + (j : ℕ) : ZMod n) ∧
      ((c k : ℕ) - (k : ℕ) : ZMod n) ≠ ((c j : ℕ) - (j : ℕ) : ZMod n)

/-- Pairwise coordinate characterization of `IsFinModularQueensPlacement`. -/
theorem isFinModularQueensPlacement_iff {n : ℕ} {c : Fin n → Fin n} :
    IsFinModularQueensPlacement c ↔
      ∀ k j : Fin n, k ≠ j →
        c k ≠ c j ∧
          ((c k : ℕ) + (k : ℕ) : ZMod n) ≠ ((c j : ℕ) + (j : ℕ) : ZMod n) ∧
          ((c k : ℕ) - (k : ℕ) : ZMod n) ≠ ((c j : ℕ) - (j : ℕ) : ZMod n) := by
  rfl

/-- Equivalence between `IsFinModularQueensPlacement` on `Fin n` and `IsModularQueensPlacement` on
`ZMod n` for positive `n`. -/
theorem exists_isFinModularQueensPlacement_iff_exists_zmod (n : ℕ) [NeZero n] :
    (∃ c : Fin n → Fin n, IsFinModularQueensPlacement c) ↔
      ∃ c : ZMod n → ZMod n, IsModularQueensPlacement c := by
  let e : Fin n ≃ ZMod n := Equiv.ofBijective _ (natCast_fin_bijective n)
  have he_apply (i : Fin n) : e i = (i.val : ZMod n) := rfl
  have he_symm_val (z : ZMod n) : ((e.symm z : Fin n).val : ZMod n) = z := e.apply_symm_apply z
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun z ↦ e (c (e.symm z)), ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun i ↦ e.symm (c (e i)), ?_⟩⟩
  · rw [isModularQueensPlacement_iff_pairwise]
    intro z w hzw
    have hij : e.symm z ≠ e.symm w := fun h ↦ hzw (e.symm.injective h)
    obtain ⟨hcol, hadd, hsub⟩ := hc (e.symm z) (e.symm w) hij
    refine ⟨fun h ↦ hcol (e.injective h), ?_, ?_⟩
    · simpa only [he_apply, he_symm_val] using hadd
    · simpa only [he_apply, he_symm_val] using hsub
  · intro i j hij
    have hzw : e i ≠ e j := fun h ↦ hij (e.injective h)
    obtain ⟨hcol, hadd, hsub⟩ := (isModularQueensPlacement_iff_pairwise.mp hc) (e i) (e j) hzw
    refine ⟨fun h ↦ hcol (e.symm.injective h), ?_, ?_⟩
    · simpa only [he_symm_val, he_apply] using hadd
    · simpa only [he_symm_val, he_apply] using hsub

/-- **Pólya's Toroidal $N$-Queens Theorem (`Fin n` coordinates)**: for `n ≥ 1`, a modular
`n`-queens placement `Fin n → Fin n` exists if and only if `Nat.Coprime n 6`. -/
theorem exists_isFinModularQueensPlacement_iff_coprime_six (n : ℕ) [NeZero n] :
    (∃ c : Fin n → Fin n, IsFinModularQueensPlacement c) ↔ n.Coprime 6 :=
  (exists_isFinModularQueensPlacement_iff_exists_zmod n).trans
    (exists_isModularQueensPlacement_iff_coprime_six n)

-- Private non-vacuity and sharpness sanity checks (`n = 5` solvable, `n = 4` unsolvable).
example : ∃ c : Fin 5 → Fin 5, IsFinModularQueensPlacement c :=
  (exists_isFinModularQueensPlacement_iff_coprime_six 5).mpr (by decide)

example : ¬ ∃ c : Fin 4 → Fin 4, IsFinModularQueensPlacement c :=
  fun h ↦ absurd ((exists_isFinModularQueensPlacement_iff_coprime_six 4).mp h) (by decide)

end PaperLib.Combinatorics
