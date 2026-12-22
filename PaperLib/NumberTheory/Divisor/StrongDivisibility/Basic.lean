module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.DvdSequence
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong Divisibility Sequences, Rank of Apparition, and Generalized Binomial Coefficients

This module develops the reusable arithmetic theory of integer strong divisibility sequences,
ranks of apparition, Knuth--Wilf divisibility characterizations, Legendre-type $p$-adic valuation
formulas for $C$-orials, and integrality and $p$-adic valuations of $C$-nomial and $C$-multinomial
coefficients:

1. **Strong divisibility sequences**: `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq` for
   sequences `C : ℕ → ℤ` non-vanishing on $n \ge 1$ with $\gcd(C_m, C_n) = |C_{\gcd(m, n)}|$ for
   $m, n \ge 1$, together with divisibility monotonicity `IsStrongDivisibilitySeq.dvd_of_dvd` and
   bridges `IsStrongDivisibilitySeq.of_nat_isStrongDvdSequence` and
   `IsStrongDivisibilitySeq.nat_isStrongDvdSequence` to `Nat.IsStrongDvdSequence`.
2. **Rank of apparition and Knuth--Wilf characterization**:
   `PaperLib.StrongDivisibility.apparition` defined as $r(m) = \inf \{j > 0 \mid m \mid C_j\}$
   (taking value $0$ when no positive index is divisible by $m$), basic boundary and divisibility
   properties, and the Knuth--Wilf characterizations
   `IsStrongDivisibilitySeq.dvd_iff_apparition_dvd` and
   `IsStrongDivisibilitySeq.not_dvd_of_apparition_eq_zero`.
3. **$C$-orials and Legendre-type valuation formulas**: `PaperLib.StrongDivisibility.corial`
   ($[n]_C! = \prod_{j=1}^n C_j$), multiple counting `PaperLib.StrongDivisibility.countMultiples`
   with `IsStrongDivisibilitySeq.countMultiples_eq_div_apparition`, and the finite and infinite
   Legendre-type $p$-adic valuation formulas `IsStrongDivisibilitySeq.padicValInt_corial_finset`
   and `IsStrongDivisibilitySeq.padicValInt_corial_tsum`.
4. **$C$-nomial and $C$-multinomial coefficients**: `PaperLib.StrongDivisibility.cnomial` and
   `PaperLib.StrongDivisibility.cmultinomial`, exact divisibility of $C$-orials by products of
   smaller $C$-orials (`IsStrongDivisibilitySeq.corial_mul_corial_dvd_corial` and
   `IsStrongDivisibilitySeq.prod_corial_dvd_corial`), non-vanishing, $p$-adic valuation formulas
   (`IsStrongDivisibilitySeq.padicValInt_cnomial` and
   `IsStrongDivisibilitySeq.padicValInt_cmultinomial`), two-variable identification
   `PaperLib.StrongDivisibility.cmultinomial_finTwo_eq_cnomial`, and concrete Fibonacci witnesses.

## Main declarations

* `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq`,
  `PaperLib.StrongDivisibility.isStrongDivisibilitySeq_def`,
  `PaperLib.StrongDivisibility.isStrongDivisibilitySeq_iff`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.ne_zero`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.gcd_eq`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.dvd_of_dvd`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.of_nat_isStrongDvdSequence`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.nat_isStrongDvdSequence`.
* `PaperLib.StrongDivisibility.apparition`, `PaperLib.StrongDivisibility.apparition_def`,
  `PaperLib.StrongDivisibility.apparition_eq_zero_iff`,
  `PaperLib.StrongDivisibility.apparition_pos_iff`,
  `PaperLib.StrongDivisibility.dvd_apply_apparition`, `PaperLib.StrongDivisibility.apparition_le`,
  `PaperLib.StrongDivisibility.not_dvd_of_lt_apparition`,
  `PaperLib.StrongDivisibility.apparition_one`,
  `PaperLib.StrongDivisibility.apparition_dvd_of_dvd`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.dvd_iff_apparition_dvd`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.not_dvd_of_apparition_eq_zero`.
* `PaperLib.StrongDivisibility.corial`, `PaperLib.StrongDivisibility.corial_def`,
  `PaperLib.StrongDivisibility.corial_zero`, `PaperLib.StrongDivisibility.corial_succ`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.corial_ne_zero`,
  `PaperLib.StrongDivisibility.countMultiples`, `PaperLib.StrongDivisibility.countMultiples_def`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.countMultiples_eq_div_apparition`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.padicValInt_corial_finset`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.padicValInt_corial_tsum`.
* `PaperLib.StrongDivisibility.cnomial`, `PaperLib.StrongDivisibility.cnomial_def`,
  `PaperLib.StrongDivisibility.cnomial_of_le`, `PaperLib.StrongDivisibility.cnomial_of_gt`,
  `PaperLib.StrongDivisibility.cnomial_zero_right`, `PaperLib.StrongDivisibility.cnomial_self`,
  `PaperLib.StrongDivisibility.cnomial_symm`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.corial_mul_corial_dvd_corial`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.cnomial_mul_denom`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.cnomial_ne_zero`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.padicValInt_cnomial`,
  `PaperLib.StrongDivisibility.cmultinomial`, `PaperLib.StrongDivisibility.cmultinomial_def`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.prod_corial_dvd_corial`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.cmultinomial_mul_denom`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.cmultinomial_ne_zero`,
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq.padicValInt_cmultinomial`,
  `PaperLib.StrongDivisibility.cmultinomial_finTwo_eq_cnomial`,
  `PaperLib.StrongDivisibility.isStrongDivisibilitySeq_fib`,
  `PaperLib.StrongDivisibility.apparition_fib_two`,
  `PaperLib.StrongDivisibility.cnomial_fib_five_two`.

## References

* D. E. Knuth and H. S. Wilf, *The power of a prime that divides a generalized binomial
  coefficient*, J. Reine Angew. Math. **396** (1989), 212--219.
* M. Ward, *A note on divisibility sequences*, Bull. Amer. Math. Soc. **42** (1936), 843--845.
* Arav Chand, *Universal Matrices for Counting Fibonomial and $C$-nomial Coefficients by their
  $p$-adic Valuations*, arXiv:2508.18461 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.StrongDivisibility

/-! ### Strong divisibility sequences -/

/-- An integer sequence `C : ℕ → ℤ` is a *strong divisibility sequence* if $C_n \ne 0$ for all
$n \ge 1$ and $\gcd(C_m, C_n) = |C_{\gcd(m, n)}|$ for all $m, n \ge 1$. -/
@[expose]
def IsStrongDivisibilitySeq (C : ℕ → ℤ) : Prop :=
  (∀ n, 1 ≤ n → C n ≠ 0) ∧
    (∀ m n, 1 ≤ m → 1 ≤ n → Int.gcd (C m) (C n) = (C (Nat.gcd m n)).natAbs)

/-- Unfolding characterization of `IsStrongDivisibilitySeq`. -/
theorem isStrongDivisibilitySeq_def (C : ℕ → ℤ) :
    IsStrongDivisibilitySeq C ↔
      (∀ n, 1 ≤ n → C n ≠ 0) ∧
        (∀ m n, 1 ≤ m → 1 ≤ n → Int.gcd (C m) (C n) = (C (Nat.gcd m n)).natAbs) :=
  Iff.rfl

/-- `grind` characterization of `IsStrongDivisibilitySeq`. -/
@[grind =]
theorem isStrongDivisibilitySeq_iff {C : ℕ → ℤ} :
    IsStrongDivisibilitySeq C ↔
      (∀ n, 1 ≤ n → C n ≠ 0) ∧
        (∀ m n, 1 ≤ m → 1 ≤ n → Int.gcd (C m) (C n) = (C (Nat.gcd m n)).natAbs) :=
  Iff.rfl

namespace IsStrongDivisibilitySeq

/-- Every term $C_n$ with $n \ge 1$ of a strong divisibility sequence is nonzero. -/
theorem ne_zero {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C) {n : ℕ} (hn : 1 ≤ n) : C n ≠ 0 :=
  hC.1 n hn

/-- Greatest common divisor identity $\gcd(C_m, C_n) = |C_{\gcd(m, n)}|$ for $m, n \ge 1$. -/
theorem gcd_eq {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Int.gcd (C m) (C n) = (C (Nat.gcd m n)).natAbs :=
  hC.2 m n hm hn

/-- Every strong divisibility sequence is a divisibility sequence on positive indices:
$m \mid n \implies C_m \mid C_n$ for $m, n \ge 1$. -/
theorem dvd_of_dvd {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ∣ n) : C m ∣ C n := by
  have hg : ((Int.gcd (C m) (C n) : ℕ) : ℤ) ∣ C n := Int.gcd_dvd_right (C m) (C n)
  rw [hC.gcd_eq hm hn, Nat.gcd_eq_left hmn] at hg
  exact Int.natAbs_dvd.mp hg

/-- Any natural-number strong divisibility sequence non-vanishing on $n \ge 1$ casts to an integer
strong divisibility sequence. -/
theorem of_nat_isStrongDvdSequence {f : ℕ → ℕ} (hf : Nat.IsStrongDvdSequence f)
    (hne : ∀ n, 1 ≤ n → f n ≠ 0) : IsStrongDivisibilitySeq (fun n ↦ (f n : ℤ)) := by
  refine ⟨fun n hn ↦ Int.natCast_ne_zero.mpr (hne n hn), fun m n _ _ ↦ ?_⟩
  rw [Int.gcd_natCast_natCast, Int.natAbs_natCast]
  exact hf m n

/-- Taking absolute values of a strong divisibility sequence with $C_0 = 0$ yields a
natural-number strong divisibility sequence. -/
theorem nat_isStrongDvdSequence {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C) (h0 : C 0 = 0) :
    Nat.IsStrongDvdSequence (fun n ↦ (C n).natAbs) := by
  intro a b
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [h0]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [h0]
  rw [← Int.gcd_eq_natAbs_gcd_natAbs]
  exact hC.gcd_eq ha hb

end IsStrongDivisibilitySeq

/-! ### Rank of apparition and Knuth--Wilf characterization -/

/-- The *rank of apparition* (or *entry point*) of $m \in \mathbb{N}$ in
$C : \mathbb{N} \to \mathbb{Z}$, defined as the least positive index $j > 0$ such that
$(m : \mathbb{Z}) \mid C_j$, or $0$ if no such positive index exists. -/
@[expose]
noncomputable def apparition (C : ℕ → ℤ) (m : ℕ) : ℕ :=
  sInf {j : ℕ | 0 < j ∧ (m : ℤ) ∣ C j}

/-- Definitional unfolding of `apparition`. -/
theorem apparition_def (C : ℕ → ℤ) (m : ℕ) :
    apparition C m = sInf {j : ℕ | 0 < j ∧ (m : ℤ) ∣ C j} :=
  rfl

/-- `apparition C m = 0` if and only if $(m : \mathbb{Z})$ divides no term $C_j$ with $j > 0$. -/
theorem apparition_eq_zero_iff (C : ℕ → ℤ) (m : ℕ) :
    apparition C m = 0 ↔ ∀ j, 0 < j → ¬ (m : ℤ) ∣ C j := by
  constructor
  · intro h0 j hj hdvd
    have hne : ({j : ℕ | 0 < j ∧ (m : ℤ) ∣ C j}).Nonempty := ⟨j, hj, hdvd⟩
    have hmem := Nat.sInf_mem hne
    rw [← apparition_def, h0] at hmem
    exact Nat.lt_irrefl 0 hmem.1
  · intro hnone
    have hemp : ({j : ℕ | 0 < j ∧ (m : ℤ) ∣ C j}) = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact hnone j
    rw [apparition_def, hemp, Nat.sInf_empty]

/-- `0 < apparition C m` if and only if $(m : \mathbb{Z}) \mid C_j$ for some $j > 0$. -/
theorem apparition_pos_iff (C : ℕ → ℤ) (m : ℕ) :
    0 < apparition C m ↔ ∃ j, 0 < j ∧ (m : ℤ) ∣ C j := by
  rw [Nat.pos_iff_ne_zero, ne_eq, apparition_eq_zero_iff]
  push Not
  rfl

/-- When the rank of apparition $r = \mathrm{apparition}\ C\ m$ is positive, $(m : \mathbb{Z})$
divides $C_r$. -/
theorem dvd_apply_apparition {C : ℕ → ℤ} {m : ℕ} (hm : 0 < apparition C m) :
    (m : ℤ) ∣ C (apparition C m) := by
  have hne : ({j : ℕ | 0 < j ∧ (m : ℤ) ∣ C j}).Nonempty := (apparition_pos_iff C m).mp hm
  exact (Nat.sInf_mem hne).2

/-- Minimality of the rank of apparition: if $j > 0$ and $(m : \mathbb{Z}) \mid C_j$, then
$\mathrm{apparition}\ C\ m \le j$. -/
theorem apparition_le {C : ℕ → ℤ} {m j : ℕ} (hj : 0 < j) (hdvd : (m : ℤ) ∣ C j) :
    apparition C m ≤ j :=
  Nat.sInf_le ⟨hj, hdvd⟩

/-- No positive index strictly below $\mathrm{apparition}\ C\ m$ has $C_j$ divisible by $m$. -/
theorem not_dvd_of_lt_apparition {C : ℕ → ℤ} {m j : ℕ} (hj : 0 < j)
    (hlt : j < apparition C m) : ¬ (m : ℤ) ∣ C j :=
  fun hdvd ↦ not_le_of_gt hlt (apparition_le hj hdvd)

/-- The rank of apparition of $1$ in any strong divisibility sequence is $1$. -/
@[simp]
theorem apparition_one {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C) : apparition C 1 = 1 := by
  have _ := hC
  have hle : apparition C 1 ≤ 1 := apparition_le zero_lt_one (one_dvd _)
  have hpos : 0 < apparition C 1 := (apparition_pos_iff C 1).mpr ⟨1, zero_lt_one, one_dvd _⟩
  omega

/-- **Knuth--Wilf divisibility characterization**: when $r = \mathrm{apparition}\ C\ m > 0$,
$(m : \mathbb{Z}) \mid C_j$ if and only if $r \mid j$ (for $j > 0$). -/
theorem IsStrongDivisibilitySeq.dvd_iff_apparition_dvd {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {m j : ℕ} (hm : 0 < apparition C m) (hj : 0 < j) :
    (m : ℤ) ∣ C j ↔ apparition C m ∣ j := by
  constructor
  · intro hdvd_j
    set r := apparition C m
    have hdvd_r : (m : ℤ) ∣ C r := dvd_apply_apparition hm
    have hdvd_gcd : m ∣ Int.gcd (C r) (C j) := Int.dvd_gcd hdvd_r hdvd_j
    rw [hC.gcd_eq hm hj] at hdvd_gcd
    have hdvd_C_gcd : (m : ℤ) ∣ C (Nat.gcd r j) := Int.ofNat_dvd_left.mpr hdvd_gcd
    have hg_pos : 0 < Nat.gcd r j := Nat.gcd_pos_of_pos_left j hm
    have hle : r ≤ Nat.gcd r j := apparition_le hg_pos hdvd_C_gcd
    have hge : Nat.gcd r j ≤ r := Nat.gcd_le_left j hm
    exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm hge hle)
  · intro hdiv
    exact dvd_trans (dvd_apply_apparition hm) (hC.dvd_of_dvd hm hj hdiv)

/-- If $\mathrm{apparition}\ C\ m = 0$, then $(m : \mathbb{Z})$ divides no positive-index term
$C_j$. -/
theorem IsStrongDivisibilitySeq.not_dvd_of_apparition_eq_zero {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {m j : ℕ} (hm : apparition C m = 0) (hj : 0 < j) :
    ¬ (m : ℤ) ∣ C j := by
  have _ := hC
  exact (apparition_eq_zero_iff C m).mp hm j hj

/-- Monotonicity of the rank of apparition under divisibility: if $d \mid m$ and
$\mathrm{apparition}\ C\ m > 0$, then $\mathrm{apparition}\ C\ d \mid \mathrm{apparition}\ C\ m$. -/
theorem apparition_dvd_of_dvd {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C) {d m : ℕ}
    (hdm : d ∣ m) (hm : 0 < apparition C m) : apparition C d ∣ apparition C m := by
  have hd_dvd : (d : ℤ) ∣ C (apparition C m) :=
    dvd_trans (Int.ofNat_dvd.mpr hdm) (dvd_apply_apparition hm)
  have hd_pos : 0 < apparition C d :=
    (apparition_pos_iff C d).mpr ⟨apparition C m, hm, hd_dvd⟩
  exact (hC.dvd_iff_apparition_dvd hd_pos hm).mp hd_dvd

/-! ### $C$-orials and Legendre-type $p$-adic valuation formulas -/

/-- The *$C$-orial* (generalized factorial) $[n]_C! = \prod_{j=1}^n C_j$. -/
@[expose]
def corial (C : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∏ j ∈ Finset.range n, C (j + 1)

/-- Definitional unfolding of `corial`. -/
theorem corial_def (C : ℕ → ℤ) (n : ℕ) :
    corial C n = ∏ j ∈ Finset.range n, C (j + 1) :=
  rfl

/-- Base evaluation $[0]_C! = 1$. -/
@[simp]
theorem corial_zero (C : ℕ → ℤ) : corial C 0 = 1 :=
  Finset.prod_range_zero _

/-- Recurrence $[n + 1]_C! = [n]_C! \cdot C_{n + 1}$. -/
@[simp]
theorem corial_succ (C : ℕ → ℤ) (n : ℕ) : corial C (n + 1) = corial C n * C (n + 1) :=
  Finset.prod_range_succ _ n

private theorem corial_eq_prod_Icc (C : ℕ → ℤ) (n : ℕ) :
    corial C n = ∏ j ∈ Finset.Icc 1 n, C j := by
  rw [corial_def]
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ hab
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Every $C$-orial of a strong divisibility sequence is nonzero. -/
theorem IsStrongDivisibilitySeq.corial_ne_zero {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C)
    (n : ℕ) : corial C n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ hC.ne_zero (by omega)

/-- The number of indices $j \in \{1, \dots, n\}$ such that $(m : \mathbb{Z}) \mid C_j$. -/
@[expose]
def countMultiples (C : ℕ → ℤ) (m n : ℕ) : ℕ :=
  #{j ∈ Finset.Icc 1 n | (m : ℤ) ∣ C j}

/-- Definitional unfolding of `countMultiples`. -/
theorem countMultiples_def (C : ℕ → ℤ) (m n : ℕ) :
    countMultiples C m n = #{j ∈ Finset.Icc 1 n | (m : ℤ) ∣ C j} :=
  rfl

private lemma card_Icc_filter_dvd (r n : ℕ) (hr : 0 < r) :
    #{j ∈ Finset.Icc 1 n | r ∣ j} = n / r := by
  have himg : (Finset.Icc 1 (n / r)).image (fun k ↦ r * k) =
      {j ∈ Finset.Icc 1 n | r ∣ j} := by
    ext j
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right r k⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hr.ne' (by omega))
      · exact le_trans (Nat.mul_le_mul_left r hkn) (Nat.mul_div_le n r)
    · rintro ⟨⟨hj1, hjn⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        simp only [not_le, Nat.lt_one_iff] at hk0
        subst hk0
        omega
      · exact (Nat.le_div_iff_mul_le hr).mpr (by linarith)
  rw [← himg, Finset.card_image_of_injective _ (mul_right_injective₀ hr.ne'), Nat.card_Icc,
    Nat.add_sub_cancel]

/-- Counting indices $1 \le j \le n$ with $(m : \mathbb{Z}) \mid C_j$ reduces to integer division
by the rank of apparition: $\mathrm{countMultiples}\ C\ m\ n = \lfloor n / \mathrm{apparition}\ C\ m
\rfloor$ (valid even when $\mathrm{apparition}\ C\ m = 0$, where both sides are $0$). -/
theorem IsStrongDivisibilitySeq.countMultiples_eq_div_apparition {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) (m n : ℕ) :
    countMultiples C m n = n / apparition C m := by
  rcases Nat.eq_zero_or_pos (apparition C m) with h0 | hpos
  · rw [h0, Nat.div_zero, countMultiples_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact hC.not_dvd_of_apparition_eq_zero h0 (by omega)
  · have hfilt : {j ∈ Finset.Icc 1 n | (m : ℤ) ∣ C j} =
        {j ∈ Finset.Icc 1 n | apparition C m ∣ j} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
      intro hj
      exact hC.dvd_iff_apparition_dvd hpos (by omega)
    rw [countMultiples_def, hfilt, card_Icc_filter_dvd (apparition C m) n hpos]

private lemma padicValInt_prod {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValInt p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValInt.mul ha0 hprod0, ih hs0]

private lemma padicValInt_eq_card_Icc_dvd {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) {K : ℕ}
    (hK : padicValInt p z ≤ K) :
    padicValInt p z = #{k ∈ Finset.Icc 1 K | ((p ^ k : ℕ) : ℤ) ∣ z} := by
  have hfilt : {k ∈ Finset.Icc 1 K | ((p ^ k : ℕ) : ℤ) ∣ z} =
      Finset.Icc 1 (padicValInt p z) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Int.natCast_pow, padicValInt_dvd_iff, hz,
      false_or]
    omega
  rw [hfilt, Nat.card_Icc]
  omega

/-- **Finite Legendre-type $p$-adic valuation formula for $C$-orials**: if every prime power $p^k$
with $k > K$ either has rank of apparition $> n$ or never divides any positive-index term of $C$,
then $v_p([n]_C!) = \sum_{k=1}^K \lfloor n / \mathrm{apparition}\ C\ (p^k) \rfloor$. -/
theorem IsStrongDivisibilitySeq.padicValInt_corial_finset {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {p : ℕ} [Fact p.Prime] (n K : ℕ)
    (hK : ∀ k, K < k → n < apparition C (p ^ k) ∨ apparition C (p ^ k) = 0) :
    padicValInt p (corial C n) = ∑ k ∈ Finset.Icc 1 K, n / apparition C (p ^ k) := by
  have hbound : ∀ j ∈ Finset.Icc 1 n, padicValInt p (C j) ≤ K := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_contra hgt
    push Not at hgt
    set k := padicValInt p (C j)
    have hdvd : ((p ^ k : ℕ) : ℤ) ∣ C j := by
      rw [Int.natCast_pow]
      exact padicValInt_dvd (C j)
    have hpos : 0 < apparition C (p ^ k) :=
      (apparition_pos_iff C (p ^ k)).mpr ⟨j, by omega, hdvd⟩
    have hle : apparition C (p ^ k) ≤ j := apparition_le (by omega) hdvd
    rcases hK k hgt with hlt | h0 <;> omega
  calc
    padicValInt p (corial C n)
      = padicValInt p (∏ j ∈ Finset.Icc 1 n, C j) := by rw [corial_eq_prod_Icc]
    _ = ∑ j ∈ Finset.Icc 1 n, padicValInt p (C j) :=
        padicValInt_prod (Finset.Icc 1 n) C fun j hj ↦
          hC.ne_zero (Finset.mem_Icc.mp hj).1
    _ = ∑ j ∈ Finset.Icc 1 n,
          #{k ∈ Finset.Icc 1 K | ((p ^ k : ℕ) : ℤ) ∣ C j} := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact padicValInt_eq_card_Icc_dvd
          (hC.ne_zero (Finset.mem_Icc.mp hj).1) (hbound j hj)
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 K,
          if ((p ^ k : ℕ) : ℤ) ∣ C j then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_filter]
    _ = ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 n,
          if ((p ^ k : ℕ) : ℤ) ∣ C j then 1 else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 K, countMultiples C (p ^ k) n := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [countMultiples_def, Finset.card_filter]
    _ = ∑ k ∈ Finset.Icc 1 K, n / apparition C (p ^ k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact hC.countMultiples_eq_div_apparition (p ^ k) n

private lemma exists_apparition_bound {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C) (p n : ℕ)
    [Fact p.Prime] :
    ∃ K : ℕ, ∀ k, K < k → n < apparition C (p ^ k) ∨ apparition C (p ^ k) = 0 := by
  refine ⟨(Finset.Icc 1 n).sup (fun j ↦ padicValInt p (C j)), fun k hk ↦ ?_⟩
  by_cases h0 : apparition C (p ^ k) = 0
  · exact Or.inr h0
  · refine Or.inl ?_
    by_contra hle
    push Not at hle
    set j := apparition C (p ^ k)
    have hj_pos : 0 < j := Nat.pos_of_ne_zero h0
    have hj_mem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj_pos, hle⟩
    have hdvd : (p : ℤ) ^ k ∣ C j := by
      simpa only [Int.natCast_pow] using dvd_apply_apparition hj_pos
    have hk_le : k ≤ padicValInt p (C j) :=
      ((padicValInt_dvd_iff k (C j)).mp hdvd).resolve_left (hC.ne_zero hj_pos)
    have hsup_le : padicValInt p (C j) ≤
        (Finset.Icc 1 n).sup (fun i ↦ padicValInt p (C i)) :=
      Finset.le_sup (f := fun i ↦ padicValInt p (C i)) hj_mem
    omega

/-- **Infinite Legendre-type $p$-adic valuation formula for $C$-orials**:
$v_p([n]_C!) = \sum_{k=0}^{\infty} \lfloor n / \mathrm{apparition}\ C\ (p^{k+1}) \rfloor$. -/
theorem IsStrongDivisibilitySeq.padicValInt_corial_tsum {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValInt p (corial C n) = ∑' k : ℕ, n / apparition C (p ^ (k + 1)) := by
  obtain ⟨K, hK⟩ := exists_apparition_bound hC p n
  have hsupp : ∀ k ∉ Finset.range K, n / apparition C (p ^ (k + 1)) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rcases hK (k + 1) (by omega) with hlt | h0
    · exact Nat.div_eq_of_lt hlt
    · rw [h0, Nat.div_zero]
  have himg : (Finset.range K).image (fun k ↦ k + 1) = Finset.Icc 1 K := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      omega
    · rintro ⟨hk1, hkK⟩
      exact ⟨k - 1, by omega, by omega⟩
  rw [tsum_eq_sum hsupp, hC.padicValInt_corial_finset n K hK, ← himg,
    Finset.sum_image (by simp)]

/-! ### $C$-nomial and $C$-multinomial coefficients -/

/-- The *$C$-nomial* (generalized binomial) coefficient $\binom{n}{m}_C$, defined as
$[n]_C! / ([m]_C! [n - m]_C!)$ for $m \le n$ and $0$ for $m > n$. -/
@[expose]
def cnomial (C : ℕ → ℤ) (n m : ℕ) : ℤ :=
  if m ≤ n then corial C n / (corial C m * corial C (n - m)) else 0

/-- Definitional unfolding of `cnomial`. -/
theorem cnomial_def (C : ℕ → ℤ) (n m : ℕ) :
    cnomial C n m = if m ≤ n then corial C n / (corial C m * corial C (n - m)) else 0 :=
  rfl

/-- Evaluation of `cnomial` when $m \le n$. -/
theorem cnomial_of_le {C : ℕ → ℤ} {n m : ℕ} (hmn : m ≤ n) :
    cnomial C n m = corial C n / (corial C m * corial C (n - m)) := by
  simp only [cnomial_def, hmn, ↓reduceIte]

/-- Evaluation of `cnomial` when $n < m$. -/
theorem cnomial_of_gt {C : ℕ → ℤ} {n m : ℕ} (hmn : n < m) :
    cnomial C n m = 0 := by
  simp only [cnomial_def, not_le.mpr hmn, ↓reduceIte]

/-- Symmetry $\binom{n}{n - m}_C = \binom{n}{m}_C$ for $m \le n$. -/
theorem cnomial_symm {C : ℕ → ℤ} {n m : ℕ} (hmn : m ≤ n) :
    cnomial C n (n - m) = cnomial C n m := by
  rw [cnomial_of_le (Nat.sub_le n m), cnomial_of_le hmn, Nat.sub_sub_self hmn, mul_comm]

/-- Lower-zero evaluation $\binom{n}{0}_C = 1$ for any strong divisibility sequence. -/
@[simp]
theorem cnomial_zero_right {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C) (n : ℕ) :
    cnomial C n 0 = 1 := by
  rw [cnomial_of_le (Nat.zero_le n), corial_zero, one_mul, Nat.sub_zero,
    Int.ediv_self (hC.corial_ne_zero n)]

/-- Diagonal evaluation $\binom{n}{n}_C = 1$ for any strong divisibility sequence. -/
@[simp]
theorem cnomial_self {C : ℕ → ℤ} (hC : IsStrongDivisibilitySeq C) (n : ℕ) :
    cnomial C n n = 1 := by
  rw [cnomial_of_le (le_refl n), Nat.sub_self, corial_zero, mul_one,
    Int.ediv_self (hC.corial_ne_zero n)]

/-- The *$C$-multinomial* coefficient $\binom{m_0 + \dots + m_{k-1}}{m_0, \dots, m_{k-1}}_C =
[\sum_i m_i]_C! / \prod_i [m_i]_C!$. -/
@[expose]
def cmultinomial (C : ℕ → ℤ) {k : ℕ} (m : Fin k → ℕ) : ℤ :=
  corial C (∑ i, m i) / ∏ i, corial C (m i)

/-- Definitional unfolding of `cmultinomial`. -/
theorem cmultinomial_def (C : ℕ → ℤ) {k : ℕ} (m : Fin k → ℕ) :
    cmultinomial C m = corial C (∑ i, m i) / ∏ i, corial C (m i) :=
  rfl

private lemma sum_div_le_div_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (r : ℕ) :
    ∑ i ∈ s, f i / r ≤ (∑ i ∈ s, f i) / r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih (f a / r)) Nat.div_add_div_le_add_div

/-- **Integrality of $C$-multinomial coefficients**: $\prod_{i=0}^{k-1} [m_i]_C!$ divides
$[\sum_{i=0}^{k-1} m_i]_C!$ in $\mathbb{Z}$. -/
theorem IsStrongDivisibilitySeq.prod_corial_dvd_corial {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {k : ℕ} (m : Fin k → ℕ) :
    (∏ i : Fin k, corial C (m i)) ∣ corial C (∑ i, m i) := by
  rw [← Int.natAbs_dvd, Int.ofNat_dvd_left]
  set A : ℤ := ∏ i : Fin k, corial C (m i)
  set B : ℤ := corial C (∑ i, m i)
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hC.corial_ne_zero (m i)
  have hB0 : B ≠ 0 := hC.corial_ne_zero (∑ i, m i)
  rw [← Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hA0) (Int.natAbs_ne_zero.mpr hB0)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    change padicValInt p A ≤ padicValInt p B
    rw [padicValInt_prod Finset.univ (fun i ↦ corial C (m i))
      (fun i _ ↦ hC.corial_ne_zero (m i))]
    obtain ⟨K₀, hK₀⟩ := exists_apparition_bound hC p (∑ i, m i)
    have hK_all : ∀ i : Fin k, ∀ j, K₀ < j →
        m i < apparition C (p ^ j) ∨ apparition C (p ^ j) = 0 := by
      intro i j hj
      rcases hK₀ j hj with hlt | h0
      · exact Or.inl (lt_of_le_of_lt
          (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hlt)
      · exact Or.inr h0
    rw [hC.padicValInt_corial_finset (∑ i, m i) K₀ hK₀]
    calc
      ∑ i : Fin k, padicValInt p (corial C (m i))
        = ∑ i : Fin k, ∑ j ∈ Finset.Icc 1 K₀, m i / apparition C (p ^ j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact hC.padicValInt_corial_finset (m i) K₀ (hK_all i)
      _ = ∑ j ∈ Finset.Icc 1 K₀, ∑ i : Fin k, m i / apparition C (p ^ j) := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.Icc 1 K₀, (∑ i : Fin k, m i) / apparition C (p ^ j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact sum_div_le_div_sum Finset.univ m (apparition C (p ^ j))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Integrality of $C$-nomial coefficients**: $[m]_C! [n - m]_C!$ divides $[n]_C!$ in $\mathbb{Z}$
whenever $m \le n$. -/
theorem IsStrongDivisibilitySeq.corial_mul_corial_dvd_corial {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {n m : ℕ} (hmn : m ≤ n) :
    corial C m * corial C (n - m) ∣ corial C n := by
  have h := hC.prod_corial_dvd_corial (![m, n - m])
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.sum_univ_two, Nat.add_sub_of_le hmn] using h

/-- Clearing the denominator of a $C$-nomial coefficient for $m \le n$. -/
theorem IsStrongDivisibilitySeq.cnomial_mul_denom {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {n m : ℕ} (hmn : m ≤ n) :
    cnomial C n m * (corial C m * corial C (n - m)) = corial C n := by
  rw [cnomial_of_le hmn, Int.ediv_mul_cancel (hC.corial_mul_corial_dvd_corial hmn)]

/-- Every $C$-nomial coefficient $\binom{n}{m}_C$ with $m \le n$ is nonzero. -/
theorem IsStrongDivisibilitySeq.cnomial_ne_zero {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {n m : ℕ} (hmn : m ≤ n) :
    cnomial C n m ≠ 0 := by
  intro h0
  have hmul := hC.cnomial_mul_denom hmn
  rw [h0, zero_mul] at hmul
  exact hC.corial_ne_zero n hmul.symm

/-- $p$-adic valuation of a $C$-nomial coefficient:
$v_p\bigl(\binom{n}{m}_C\bigr) = v_p([n]_C!) - v_p([m]_C!) - v_p([n - m]_C!)$ for $m \le n$. -/
theorem IsStrongDivisibilitySeq.padicValInt_cnomial {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {p : ℕ} [Fact p.Prime] {n m : ℕ} (hmn : m ≤ n) :
    padicValInt p (cnomial C n m) =
      padicValInt p (corial C n) - padicValInt p (corial C m) -
        padicValInt p (corial C (n - m)) := by
  have hmul := hC.cnomial_mul_denom hmn
  have hval := congrArg (padicValInt p) hmul
  rw [padicValInt.mul (hC.cnomial_ne_zero hmn)
    (mul_ne_zero (hC.corial_ne_zero m) (hC.corial_ne_zero (n - m))),
    padicValInt.mul (hC.corial_ne_zero m) (hC.corial_ne_zero (n - m))] at hval
  omega

/-- Clearing the denominator of a $C$-multinomial coefficient. -/
theorem IsStrongDivisibilitySeq.cmultinomial_mul_denom {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {k : ℕ} (m : Fin k → ℕ) :
    cmultinomial C m * ∏ i : Fin k, corial C (m i) = corial C (∑ i, m i) := by
  rw [cmultinomial_def, Int.ediv_mul_cancel (hC.prod_corial_dvd_corial m)]

/-- Every $C$-multinomial coefficient of a strong divisibility sequence is nonzero. -/
theorem IsStrongDivisibilitySeq.cmultinomial_ne_zero {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {k : ℕ} (m : Fin k → ℕ) :
    cmultinomial C m ≠ 0 := by
  intro h0
  have hmul := hC.cmultinomial_mul_denom m
  rw [h0, zero_mul] at hmul
  exact hC.corial_ne_zero (∑ i, m i) hmul.symm

/-- $p$-adic valuation of a $C$-multinomial coefficient:
$v_p\bigl(\binom{\sum_i m_i}{m_0, \dots, m_{k-1}}_C\bigr) =
v_p([\sum_i m_i]_C!) - \sum_i v_p([m_i]_C!)$. -/
theorem IsStrongDivisibilitySeq.padicValInt_cmultinomial {C : ℕ → ℤ}
    (hC : IsStrongDivisibilitySeq C) {p : ℕ} [Fact p.Prime] {k : ℕ} (m : Fin k → ℕ) :
    padicValInt p (cmultinomial C m) =
      padicValInt p (corial C (∑ i, m i)) - ∑ i, padicValInt p (corial C (m i)) := by
  have hmul := hC.cmultinomial_mul_denom m
  have hval := congrArg (padicValInt p) hmul
  rw [padicValInt.mul (hC.cmultinomial_ne_zero m)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hC.corial_ne_zero (m i)),
    padicValInt_prod Finset.univ (fun i ↦ corial C (m i))
      (fun i _ ↦ hC.corial_ne_zero (m i))] at hval
  omega

/-- Two-part $C$-multinomial coefficients agree with $C$-nomial coefficients:
$\binom{m_1 + m_2}{m_1, m_2}_C = \binom{m_1 + m_2}{m_1}_C$. -/
theorem cmultinomial_finTwo_eq_cnomial (C : ℕ → ℤ) (m₁ m₂ : ℕ) :
    cmultinomial C ![m₁, m₂] = cnomial C (m₁ + m₂) m₁ := by
  rw [cmultinomial_def, cnomial_of_le (Nat.le_add_right m₁ m₂), Fin.sum_univ_two,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.add_sub_cancel_left]

/-! ### Non-vacuity witness on Fibonacci numbers -/

/-- The integer-cast Fibonacci sequence $n \mapsto (F_n : \mathbb{Z})$ is a strong divisibility
sequence. -/
theorem isStrongDivisibilitySeq_fib : IsStrongDivisibilitySeq (fun n ↦ (Nat.fib n : ℤ)) :=
  IsStrongDivisibilitySeq.of_nat_isStrongDvdSequence Nat.isStrongDvdSequence_fib
    fun _ hn ↦ (Nat.fib_pos.mpr (by omega)).ne'

/-- The rank of apparition of $2$ in the Fibonacci sequence is $3$ ($F_1 = F_2 = 1$, $F_3 = 2$). -/
theorem apparition_fib_two : apparition (fun n ↦ (Nat.fib n : ℤ)) 2 = 3 := by
  have hfib1 : Nat.fib 1 = 1 := rfl
  have hfib2 : Nat.fib 2 = 1 := rfl
  have hfib3 : Nat.fib 3 = 2 := rfl
  have hdvd3 : (2 : ℤ) ∣ (Nat.fib 3 : ℤ) := by
    rw [hfib3]
    exact dvd_refl _
  have hle : apparition (fun n ↦ (Nat.fib n : ℤ)) 2 ≤ 3 :=
    apparition_le (by omega) hdvd3
  have hpos : 0 < apparition (fun n ↦ (Nat.fib n : ℤ)) 2 :=
    (apparition_pos_iff _ 2).mpr ⟨3, by omega, hdvd3⟩
  have hdvd_app : (2 : ℤ) ∣ (Nat.fib (apparition (fun n ↦ (Nat.fib n : ℤ)) 2) : ℤ) :=
    dvd_apply_apparition hpos
  set r := apparition (fun n ↦ (Nat.fib n : ℤ)) 2
  interval_cases r
  · rw [hfib1] at hdvd_app
    omega
  · rw [hfib2] at hdvd_app
    omega
  · rfl

/-- The Fibonomial coefficient $\binom{5}{2}_F = \frac{F_1 F_2 F_3 F_4 F_5}{(F_1 F_2)(F_1 F_2 F_3)}
= \frac{1 \cdot 1 \cdot 2 \cdot 3 \cdot 5}{(1 \cdot 1)(1 \cdot 1 \cdot 2)} = 15$. -/
theorem cnomial_fib_five_two : cnomial (fun n ↦ (Nat.fib n : ℤ)) 5 2 = 15 := by
  have hfib1 : Nat.fib 1 = 1 := rfl
  have hfib2 : Nat.fib 2 = 1 := rfl
  have hfib3 : Nat.fib 3 = 2 := rfl
  have hfib4 : Nat.fib 4 = 3 := rfl
  have hfib5 : Nat.fib 5 = 5 := rfl
  rw [cnomial_of_le (by omega : 2 ≤ 5)]
  have hc2 : corial (fun n ↦ (Nat.fib n : ℤ)) 2 = 1 := by
    simp [corial_succ, corial_zero, hfib1, hfib2]
  have hc3 : corial (fun n ↦ (Nat.fib n : ℤ)) 3 = 2 := by
    simp [corial_succ, corial_zero, hfib1, hfib2, hfib3]
  have hc5 : corial (fun n ↦ (Nat.fib n : ℤ)) 5 = 30 := by
    simp [corial_succ, corial_zero, hfib1, hfib2, hfib3, hfib4, hfib5]
  rw [hc5, hc2, hc3]
  rfl

end PaperLib.StrongDivisibility
