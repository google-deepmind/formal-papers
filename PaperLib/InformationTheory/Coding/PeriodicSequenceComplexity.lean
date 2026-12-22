module

public import PaperLib.InformationTheory.Coding.LinearComplexity
public import PaperLib.InformationTheory.Coding.ShiftRegister.Basic
public import PaperLib.InformationTheory.Coding.ShiftRegister.Periodic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Linear Complexity and Two-Adic Complexity of Periodic Sequences

This module develops the intrinsic algebraic theory of linear feedback shift registers (LFSRs),
linear complexity, and $2$-adic complexity of periodic sequences `s : ℕ → R` under standard Lean
axioms, bridging `Coding` directly to the canonical finite-word carriers in
`PaperLib.InformationTheory.Coding.ShiftRegister.Basic`,
`PaperLib.InformationTheory.Coding.ShiftRegister.Periodic`, and
`PaperLib.InformationTheory.Coding.LinearComplexity`:

1. **Intrinsic LFSR generation and linear complexity**:
   `Coding.GeneratesLFSR`, `Coding.AdmitsLFSR`, and `Coding.linearComplexity` for sequences
   $s : \mathbb{N} \to R$ over an arbitrary semiring or ring $R$, together with minimization,
   zero-complexity, periodic upper-bound properties, and the prefix-recurrence bridge
   `Coding.nthLinearComplexity_le_linearComplexity` to `Coding.nthLinearComplexity`.
2. **Periodic generating polynomials, `Coding.ShiftRegister.Periodic` bridges, and
   the exact GCD formula**:
   `Coding.periodPoly` and explicit bridges equating `Coding.GeneratesLFSR`,
   `Coding.linearComplexity`, and `Coding.periodPoly` with
   `PaperLib.InformationTheory.IsPeriodicLFSR`,
   `PaperLib.InformationTheory.periodicLinearComplexity`, and
   `PaperLib.InformationTheory.seqPoly`, deriving $L(s) = T - \deg\gcd(X^T - 1, S(X))$ directly
   from `PaperLib.InformationTheory.periodicLinearComplexity_eq_sub_natDegree_gcd`.
3. **Cyclotomic and multiplicative-order lower bounds for odd-period binary sequences**:
   `Coding.linearComplexity_eq_of_odd_periodic`, `Coding.le_linearComplexity_of_odd_periodic`,
   and prime-period specializations when $2 \bmod T$ is a primitive root.
4. **Intrinsic $2$-adic complexity and `Coding.ShiftRegister` bridges**:
   `Coding.periodNatEval`, period-invariance of the reduced $2$-adic denominator across all
   positive periods, `Coding.twoAdicComplexity`, explicit bridges to
   `PaperLib.InformationTheory.dyadicEval`, `PaperLib.InformationTheory.periodicRationalDenom`,
   `PaperLib.InformationTheory.periodicTwoAdicComplexityFloor`,
   `PaperLib.InformationTheory.periodicTwoAdicComplexity`, and stabilized
   `PaperLib.InformationTheory.twoAdicComplexity`, logarithmic characterizations in $\mathbb{N}$
   and $\mathbb{R}$, the prime-divisor lower bound `Coding.le_twoAdicComplexity_of_periodic`,
   the Mersenne-prime formula `Coding.twoAdicComplexity_eq_of_mersennePrime`, and concrete
   impulse sequence witnesses `Coding.impulseSeq`.

## Main declarations

* `Coding.GeneratesLFSR`, `Coding.AdmitsLFSR`, `Coding.linearComplexity`,
  `Coding.exists_generatesLFSR_natDegree_eq`, `Coding.linearComplexity_eq_zero_iff`,
  `Coding.linearComplexity_le_of_periodic`,
  `Coding.isLinearRecurrenceOfLength_of_generatesLFSR`,
  `Coding.nthLinearComplexity_le_linearComplexity`.
* `Coding.periodPoly`, `Coding.periodicExtend_restriction_eq`,
  `Coding.generatesLFSR_periodicExtend_iff`, `Coding.generatesLFSR_iff_isPeriodicLFSR`,
  `Coding.linearComplexity_periodicExtend_eq`,
  `Coding.linearComplexity_eq_periodicLinearComplexity`, `Coding.periodPoly_eq_seqPoly`,
  `Coding.linearComplexity_eq_sub_natDegree_gcd`,
  `Coding.linearComplexity_eq_sub_natDegree_euclideanGcd`.
* `Coding.linearComplexity_eq_of_odd_periodic`, `Coding.le_linearComplexity_of_odd_periodic`,
  `Coding.linearComplexity_eq_of_prime_periodic_sum_eq_one`,
  `Coding.sub_one_le_linearComplexity_of_prime_periodic`.
* `Coding.periodNatEval`, `Coding.div_gcd_periodNatEval_eq_of_periodic`,
  `Coding.twoAdicComplexity`, `Coding.natCast_periodNatEval_eq_dyadicEval`,
  `Coding.div_gcd_periodNatEval_eq_periodicRationalDenom`,
  `Coding.twoAdicComplexity_eq_periodicTwoAdicComplexityFloor`,
  `Coding.twoAdicComplexity_eq_natFloor_periodicTwoAdicComplexity`,
  `Coding.twoAdicComplexity_eq_natFloor_shiftRegister_twoAdicComplexity`,
  `Coding.twoAdicComplexity_eq_natLog`,
  `Coding.twoAdicComplexity_eq_natFloor_logb`, `Coding.twoAdicComplexity_eq_floor_logb`,
  `Coding.le_twoAdicComplexity_of_periodic`,
  `Coding.floor_logb_minFac_le_twoAdicComplexity_of_periodic`,
  `Coding.natLog_le_twoAdicComplexity_of_le_minFac`,
  `Coding.twoAdicComplexity_eq_of_mersennePrime`,
  `Coding.impulseSeq`, `Coding.linearComplexity_impulseSeq`,
  `Coding.twoAdicComplexity_impulseSeq`.

## References

* Arne Winterhof, Zibi Xiao, *Binary Sequences Derived from Differences of Consecutive Primitive
  Roots*, arXiv:2105.08003 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace Coding

/-! ### 1. Intrinsic LFSR generation and linear complexity -/

section LFSR

/-- A polynomial $f \in R[X]$ of degree $L$ generates a sequence $s : \mathbb{N} \to R$ as a
linear feedback shift register (LFSR) characteristic polynomial if $f$ is monic and
$\sum_{j=0}^{L} f_j s_{n+j} = 0$ for all $n \in \mathbb{N}$. -/
def GeneratesLFSR {R : Type*} [Semiring R] (f : R[X]) (s : ℕ → R) : Prop :=
  f.Monic ∧ ∀ n : ℕ, ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * s (n + j) = 0

theorem generatesLFSR_def {R : Type*} [Semiring R] (f : R[X]) (s : ℕ → R) :
    GeneratesLFSR f s =
      (f.Monic ∧ ∀ n : ℕ, ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * s (n + j) = 0) :=
  (rfl)

@[simp, grind =]
theorem generatesLFSR_iff {R : Type*} [Semiring R] (f : R[X]) (s : ℕ → R) :
    GeneratesLFSR f s ↔
      f.Monic ∧ ∀ n : ℕ, ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * s (n + j) = 0 :=
  Iff.rfl

/-- The constant polynomial $1$ generates $s$ if and only if $s$ is identically zero. -/
theorem generatesLFSR_one_iff {R : Type*} [Semiring R] (s : ℕ → R) :
    GeneratesLFSR 1 s ↔ ∀ n : ℕ, s n = 0 := by
  simp [generatesLFSR_iff, monic_one]

/-- Every $T$-periodic sequence over a ring ($T > 0$) is generated by $X^T - 1$. -/
theorem generatesLFSR_X_pow_sub_one_of_periodic {R : Type*} [Ring R] {s : ℕ → R} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) :
    GeneratesLFSR (X ^ T - 1) s := by
  rw [generatesLFSR_iff]
  have hmon : (X ^ T - 1 : R[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : R) hT.ne'
  refine ⟨hmon, fun n ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hdeg : (X ^ T - 1 : R[X]).natDegree = T := by
      simpa using natDegree_X_pow_sub_C (n := T) (a := (1 : R))
    rw [hdeg, Finset.sum_range_succ]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    rw [Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range m,
        (X ^ (m + 1) - 1 : R[X]).coeff (k + 1) * s (n + (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hne : k ≠ m := Nat.ne_of_lt hk
      have hc : (X ^ (m + 1) - 1 : R[X]).coeff (k + 1) = 0 := by
        rw [coeff_sub, coeff_X_pow, coeff_one]
        simp [hne]
      rw [hc, zero_mul]
    have hc0 : (X ^ (m + 1) - 1 : R[X]).coeff 0 = -1 := by
      rw [coeff_sub, coeff_X_pow, coeff_one]
      simp
    have hcm : (X ^ (m + 1) - 1 : R[X]).coeff (m + 1) = 1 := by
      rw [coeff_sub, coeff_X_pow, coeff_one]
      simp
    rw [hmid, zero_add, hc0, hcm, Nat.add_zero, hs n]
    simp

/-- A sequence $s : \mathbb{N} \to R$ admits an LFSR if some monic polynomial generates $s$. -/
def AdmitsLFSR {R : Type*} [Semiring R] (s : ℕ → R) : Prop :=
  ∃ f : R[X], GeneratesLFSR f s

theorem admitsLFSR_def {R : Type*} [Semiring R] (s : ℕ → R) :
    AdmitsLFSR s = ∃ f : R[X], GeneratesLFSR f s :=
  (rfl)

@[simp, grind =]
theorem admitsLFSR_iff {R : Type*} [Semiring R] (s : ℕ → R) :
    AdmitsLFSR s ↔ ∃ f : R[X], GeneratesLFSR f s :=
  Iff.rfl

theorem GeneratesLFSR.admitsLFSR {R : Type*} [Semiring R] {f : R[X]} {s : ℕ → R}
    (hf : GeneratesLFSR f s) : AdmitsLFSR s :=
  ⟨f, hf⟩

/-- Every periodic sequence of positive period over a ring admits an LFSR. -/
theorem admitsLFSR_of_periodic {R : Type*} [Ring R] {s : ℕ → R} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) : AdmitsLFSR s :=
  ⟨X ^ T - 1, generatesLFSR_X_pow_sub_one_of_periodic hT hs⟩

/-- The linear complexity $L(s)$ of $s : \mathbb{N} \to R$, defined as the minimum degree of a
monic LFSR characteristic polynomial generating $s$ (or $0$ if none exists). -/
noncomputable def linearComplexity {R : Type*} [Semiring R] (s : ℕ → R) : ℕ :=
  sInf {L : ℕ | ∃ f : R[X], f.natDegree = L ∧ GeneratesLFSR f s}

theorem linearComplexity_def {R : Type*} [Semiring R] (s : ℕ → R) :
    linearComplexity s = sInf {L : ℕ | ∃ f : R[X], f.natDegree = L ∧ GeneratesLFSR f s} :=
  (rfl)

/-- Every sequence admitting an LFSR possesses a minimal-degree generating polynomial of degree
`linearComplexity s`. -/
theorem exists_generatesLFSR_natDegree_eq {R : Type*} [Semiring R] {s : ℕ → R}
    (hs : AdmitsLFSR s) :
    ∃ f : R[X], f.natDegree = linearComplexity s ∧ GeneratesLFSR f s := by
  rw [admitsLFSR_iff] at hs
  obtain ⟨f, hf⟩ := hs
  rw [linearComplexity_def]
  exact Nat.sInf_mem (s := {L : ℕ | ∃ g : R[X], g.natDegree = L ∧ GeneratesLFSR g s})
    ⟨f.natDegree, f, rfl, hf⟩

/-- Any LFSR characteristic polynomial generating $s$ has degree at least `linearComplexity s`. -/
theorem linearComplexity_le_of_generatesLFSR {R : Type*} [Semiring R] {f : R[X]} {s : ℕ → R}
    (hf : GeneratesLFSR f s) :
    linearComplexity s ≤ f.natDegree := by
  rw [linearComplexity_def]
  exact Nat.sInf_le ⟨f, rfl, hf⟩

/-- Lower-bound characterization of `linearComplexity` for sequences admitting an LFSR. -/
theorem le_linearComplexity_iff {R : Type*} [Semiring R] {s : ℕ → R} (hs : AdmitsLFSR s)
    {k : ℕ} :
    k ≤ linearComplexity s ↔ ∀ f : R[X], GeneratesLFSR f s → k ≤ f.natDegree := by
  constructor
  · intro hk f hf
    exact hk.trans (linearComplexity_le_of_generatesLFSR hf)
  · intro hk
    obtain ⟨f, hdeg, hf⟩ := exists_generatesLFSR_natDegree_eq hs
    exact hdeg ▸ hk f hf

/-- For a sequence admitting an LFSR, `linearComplexity s = 0` if and only if $s$ is identically
zero. -/
theorem linearComplexity_eq_zero_iff {R : Type*} [Semiring R] {s : ℕ → R}
    (hs : AdmitsLFSR s) :
    linearComplexity s = 0 ↔ ∀ n : ℕ, s n = 0 := by
  constructor
  · intro h0
    obtain ⟨f, hdeg, hf⟩ := exists_generatesLFSR_natDegree_eq hs
    rw [h0] at hdeg
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf.1 hdeg
    subst hf1
    exact (generatesLFSR_one_iff s).mp hf
  · intro hzero
    have hf1 : GeneratesLFSR (1 : R[X]) s := (generatesLFSR_one_iff s).mpr hzero
    have hle := linearComplexity_le_of_generatesLFSR hf1
    simpa using hle

/-- Every $T$-periodic sequence ($T > 0$) over a ring has linear complexity at most $T$. -/
theorem linearComplexity_le_of_periodic {R : Type*} [Ring R] {s : ℕ → R} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) :
    linearComplexity s ≤ T := by
  refine (linearComplexity_le_of_generatesLFSR
    (generatesLFSR_X_pow_sub_one_of_periodic hT hs)).trans ?_
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · simp [Subsingleton.elim (X ^ T - 1 : R[X]) 0]
  · have hdeg : (X ^ T - 1 : R[X]).natDegree = T := by
      simpa using natDegree_X_pow_sub_C (n := T) (a := (1 : R))
    exact hdeg.le

section PrefixBridge

open scoped PowerSeries

private lemma coeff_finset_sum_monomial {K : Type*} [Field K] (g : ℕ → K) (L n : ℕ) :
    (∑ i ∈ Finset.range L, Polynomial.monomial i (g i)).coeff n =
      if n < L then g n else 0 := by
  rw [finsetSum_coeff]
  by_cases hn : n < L
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · simp
    · intro i _ hne
      rw [Polynomial.coeff_monomial_apply, ite_eq_right hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i ≠ n := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.not_lt.mp hn))
    rw [Polynomial.coeff_monomial_apply, ite_eq_right hin.symm]

/-- Any monic LFSR polynomial `f` generating a sequence `s : ℕ → K` over a field `K` witnesses
a finite prefix linear recurrence `Coding.IsLinearRecurrenceOfLength s N f.natDegree` of length
`f.natDegree` on every prefix `N : ℕ`. -/
theorem isLinearRecurrenceOfLength_of_generatesLFSR {K : Type*} [Field K]
    {f : K[X]} {s : ℕ → K} (hf : GeneratesLFSR f s) (N : ℕ) :
    IsLinearRecurrenceOfLength s N f.natDegree := by
  let L : ℕ := f.natDegree
  let F : PowerSeries K := PowerSeries.mk s
  let P : K[X] := ∑ i ∈ Finset.range L,
    Polynomial.monomial i (((f.reverse : PowerSeries K) * F).coeff i)
  refine ⟨P, f.reverse, ?_, Polynomial.reverse_natDegree_le f, fun hL ↦ ?_, fun hL ↦ ?_,
    fun n _ ↦ ?_⟩
  · rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact hf.1.leadingCoeff
  · simp [P, L, hL]
  · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hL, fun i hi ↦ ?_⟩
    rw [Finset.mem_range] at hi
    exact (Polynomial.natDegree_monomial_le _).trans_lt hi
  · rw [coeff_finset_sum_monomial]
    by_cases hn : n < L
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn]
      have hLn : L ≤ n := Nat.not_lt.mp hn
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (f.reverse : PowerSeries K).coeff i * F.coeff j)]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hLn))]
      · have hrew :
            ∑ i ∈ Finset.range (L + 1),
                (f.reverse : PowerSeries K).coeff i * F.coeff (n - i) =
              ∑ i ∈ Finset.range (L + 1),
                f.coeff (L + 1 - 1 - i) * s (n - L + (L + 1 - 1 - i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Polynomial.coeff_coe, Polynomial.coeff_reverse, Polynomial.revAt_le hiL,
            PowerSeries.coeff_mk]
          have hidx1 : L + 1 - 1 - i = L - i := by omega
          have hidx2 : n - i = n - L + (L - i) := by omega
          rw [hidx1, hidx2]
        rw [hrew, Finset.sum_range_reflect (fun j ↦ f.coeff j * s (n - L + j)) (L + 1)]
        exact hf.2 (n - L)
      · intro i _ hi
        have hgt : f.reverse.natDegree < i := by
          have hi_gt : L < i := Nat.lt_of_not_ge fun hle ↦
            hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          exact lt_of_le_of_lt (Polynomial.reverse_natDegree_le f) hi_gt
        rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

/-- The `N`-th linear complexity `Coding.nthLinearComplexity s N` is bounded above by the global
periodic/LFSR linear complexity `Coding.linearComplexity s` whenever `s` admits an LFSR. -/
theorem nthLinearComplexity_le_linearComplexity {K : Type*} [Field K]
    {s : ℕ → K} (hs : AdmitsLFSR s) (N : ℕ) :
    nthLinearComplexity s N ≤ linearComplexity s := by
  obtain ⟨f, hdeg, hf⟩ := exists_generatesLFSR_natDegree_eq hs
  exact hdeg ▸ nthLinearComplexity_le_of_isLinearRecurrenceOfLength
    (isLinearRecurrenceOfLength_of_generatesLFSR hf N)

end PrefixBridge

end LFSR

/-! ### 2. Periodic generating polynomial and exact GCD formula -/

section PeriodicPoly

/-- The $T$-period generating polynomial $S(X) = \sum_{n=0}^{T-1} s_n X^n \in R[X]$ of a
sequence $s : \mathbb{N} \to R$. -/
noncomputable def periodPoly {R : Type*} [Semiring R] (s : ℕ → R) (T : ℕ) : R[X] :=
  ∑ n ∈ Finset.range T, C (s n) * X ^ n

theorem periodPoly_def {R : Type*} [Semiring R] (s : ℕ → R) (T : ℕ) :
    periodPoly s T = ∑ n ∈ Finset.range T, C (s n) * X ^ n :=
  (rfl)

private lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (a : ℕ → R) (N m : ℕ) :
    (∑ n ∈ Finset.range N, C (a n) * X ^ n).coeff m = if m < N then a m else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < N
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      exact ite_eq_right (Ne.symm hbm)
    · intro hnot
      exact absurd (Finset.mem_range.mpr hm) hnot
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    exact ite_eq_right (fun h : m = b ↦ hm (h ▸ Finset.mem_range.mp hb))

@[simp, grind =]
theorem coeff_periodPoly {R : Type*} [Semiring R] (s : ℕ → R) (T n : ℕ) :
    (periodPoly s T).coeff n = if n < T then s n else 0 :=
  coeff_sum_C_mul_X_pow s T n

private lemma eval_finsetSum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, eval_add, ih]

/-- Evaluating `periodPoly s T` at $1$ sums the first $T$ terms of $s$. -/
theorem eval_one_periodPoly {R : Type*} [Semiring R] (s : ℕ → R) (T : ℕ) :
    (periodPoly s T).eval 1 = ∑ n ∈ Finset.range T, s n := by
  rw [periodPoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

/-- The $T$-period polynomial either vanishes or has degree strictly less than $T$. -/
theorem periodPoly_eq_zero_or_natDegree_lt {R : Type*} [Semiring R] (s : ℕ → R) (T : ℕ) :
    periodPoly s T = 0 ∨ (periodPoly s T).natDegree < T := by
  by_cases h0 : periodPoly s T = 0
  · exact Or.inl h0
  · right
    by_contra hle
    push Not at hle
    have hlc : (periodPoly s T).coeff (periodPoly s T).natDegree = 0 := by
      rw [coeff_periodPoly, ite_eq_right (Nat.not_lt.mpr hle)]
    exact h0 (leadingCoeff_eq_zero.mp hlc)

private lemma natDegree_periodPoly_le {R : Type*} [Semiring R] (s : ℕ → R) {T : ℕ}
    (hT : 0 < T) :
    (periodPoly s T).natDegree ≤ T - 1 := by
  rcases periodPoly_eq_zero_or_natDegree_lt s T with h0 | hlt
  · simp [h0]
  · omega

private lemma natDegree_eq_of_associated {F : Type*} [Field F] {p q : F[X]}
    (h : Associated p q) :
    p.natDegree = q.natDegree := by
  obtain ⟨u, rfl⟩ := h
  have hu : (u : F[X]) ≠ 0 := Units.ne_zero u
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [natDegree_mul hp hu, natDegree_eq_zero_of_isUnit u.isUnit, add_zero]

/-- Restricting a `T`-periodic sequence `s : ℕ → α` to `Fin T` and extending periodically via
`PaperLib.InformationTheory.periodicExtend` recovers `s`. -/
theorem periodicExtend_restriction_eq {α : Type*} {s : ℕ → α} {T : ℕ} [NeZero T]
    (hs : Function.Periodic s T) :
    PaperLib.InformationTheory.periodicExtend (fun i : Fin T ↦ s i) = s := by
  funext n
  rw [PaperLib.InformationTheory.periodicExtend_def]
  exact hs.map_mod_nat n

/-- A polynomial `f : F[X]` generates `PaperLib.InformationTheory.periodicExtend s` in the sense of
`Coding.GeneratesLFSR` if and only if `PaperLib.InformationTheory.IsPeriodicLFSR s f`. -/
theorem generatesLFSR_periodicExtend_iff {F : Type*} [Field F] {T : ℕ} [NeZero T]
    (s : Fin T → F) (f : F[X]) :
    GeneratesLFSR f (PaperLib.InformationTheory.periodicExtend s) ↔
      PaperLib.InformationTheory.IsPeriodicLFSR s f := by
  rw [generatesLFSR_iff, PaperLib.InformationTheory.isPeriodicLFSR_iff]
  refine and_congr_right fun hf ↦ forall_congr' fun n ↦ ?_
  rw [Finset.sum_range_succ, hf.coeff_natDegree, one_mul]
  simp only [neg_mul, Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero, add_comm]

/-- For a `T`-periodic sequence `s : ℕ → F`, `Coding.GeneratesLFSR f s` holds if and only if
`PaperLib.InformationTheory.IsPeriodicLFSR (fun i : Fin T ↦ s i) f`. -/
theorem generatesLFSR_iff_isPeriodicLFSR {F : Type*} [Field F] {s : ℕ → F} {T : ℕ} [NeZero T]
    (hs : Function.Periodic s T) (f : F[X]) :
    GeneratesLFSR f s ↔ PaperLib.InformationTheory.IsPeriodicLFSR (fun i : Fin T ↦ s i) f := by
  rw [← generatesLFSR_periodicExtend_iff, periodicExtend_restriction_eq hs]

/-- `Coding.linearComplexity` on `PaperLib.InformationTheory.periodicExtend s` equals
`PaperLib.InformationTheory.periodicLinearComplexity s`. -/
theorem linearComplexity_periodicExtend_eq {F : Type*} [Field F] {T : ℕ} [NeZero T]
    (s : Fin T → F) :
    linearComplexity (PaperLib.InformationTheory.periodicExtend s) =
      PaperLib.InformationTheory.periodicLinearComplexity s := by
  rw [linearComplexity_def, PaperLib.InformationTheory.periodicLinearComplexity_def]
  simp_rw [generatesLFSR_periodicExtend_iff]

/-- For a `T`-periodic sequence `s : ℕ → F`, `Coding.linearComplexity s` equals
`PaperLib.InformationTheory.periodicLinearComplexity (fun i : Fin T ↦ s i)`. -/
theorem linearComplexity_eq_periodicLinearComplexity {F : Type*} [Field F] {s : ℕ → F} {T : ℕ}
    [NeZero T] (hs : Function.Periodic s T) :
    linearComplexity s =
      PaperLib.InformationTheory.periodicLinearComplexity (fun i : Fin T ↦ s i) := by
  rw [← linearComplexity_periodicExtend_eq, periodicExtend_restriction_eq hs]

/-- `Coding.periodPoly s T` coincides with
`PaperLib.InformationTheory.seqPoly (fun i : Fin T ↦ s i)`. -/
theorem periodPoly_eq_seqPoly {R : Type*} [Semiring R] (s : ℕ → R) (T : ℕ) :
    periodPoly s T = PaperLib.InformationTheory.seqPoly (fun i : Fin T ↦ s i) := by
  ext n
  rw [coeff_periodPoly, PaperLib.InformationTheory.coeff_seqPoly]
  split_ifs <;> rfl

/-- Exact GCD formula for the linear complexity of a $T$-periodic sequence over a field $F$
using `EuclideanDomain.gcd`: $L(s) = T - \deg\gcd(X^T - 1, S(X))$, deduced directly from
`PaperLib.InformationTheory.periodicLinearComplexity_eq_sub_natDegree_gcd`. -/
theorem linearComplexity_eq_sub_natDegree_euclideanGcd {F : Type*} [Field F] [DecidableEq F]
    {s : ℕ → F} {T : ℕ} (hT : 0 < T) (hs : Function.Periodic s T) :
    linearComplexity s =
      T - (EuclideanDomain.gcd (X ^ T - 1 : F[X]) (periodPoly s T)).natDegree := by
  have : NeZero T := ⟨hT.ne'⟩
  rw [linearComplexity_eq_periodicLinearComplexity hs,
    PaperLib.InformationTheory.periodicLinearComplexity_eq_sub_natDegree_gcd,
    periodPoly_eq_seqPoly]

/-- Exact GCD formula for the linear complexity of a $T$-periodic sequence over a field $F$
using `GCDMonoid.gcd`: $L(s) = T - \deg\gcd(X^T - 1, S(X))$. -/
theorem linearComplexity_eq_sub_natDegree_gcd {F : Type*} [Field F] [GCDMonoid F[X]]
    {s : ℕ → F} {T : ℕ} (hT : 0 < T) (hs : Function.Periodic s T) :
    linearComplexity s = T - (GCDMonoid.gcd (X ^ T - 1 : F[X]) (periodPoly s T)).natDegree := by
  classical
  rw [linearComplexity_eq_sub_natDegree_euclideanGcd hT hs]
  have hassoc : Associated (GCDMonoid.gcd (X ^ T - 1 : F[X]) (periodPoly s T))
      (EuclideanDomain.gcd (X ^ T - 1 : F[X]) (periodPoly s T)) :=
    associated_of_dvd_dvd
      (EuclideanDomain.dvd_gcd (GCDMonoid.gcd_dvd_left _ _) (GCDMonoid.gcd_dvd_right _ _))
      (GCDMonoid.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  rw [natDegree_eq_of_associated hassoc]

end PeriodicPoly

/-! ### 3. Odd-period binary cyclotomic and multiplicative-order lower bounds -/

section OddBinary

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

private lemma natDegree_gcd_mul_of_isCoprime {F : Type*} [Field F] [GCDMonoid F[X]]
    {a b c : F[X]} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (GCDMonoid.gcd (a * b) c).natDegree =
      (GCDMonoid.gcd a c).natDegree + (GCDMonoid.gcd b c).natDegree := by
  have hd1 : GCDMonoid.gcd a c ∣ GCDMonoid.gcd (a * b) c :=
    GCDMonoid.dvd_gcd (dvd_mul_of_dvd_left (GCDMonoid.gcd_dvd_left a c) b)
      (GCDMonoid.gcd_dvd_right a c)
  have hd2 : GCDMonoid.gcd b c ∣ GCDMonoid.gcd (a * b) c :=
    GCDMonoid.dvd_gcd (dvd_mul_of_dvd_right (GCDMonoid.gcd_dvd_left b c) a)
      (GCDMonoid.gcd_dvd_right b c)
  have hcop : IsCoprime (GCDMonoid.gcd a c) (GCDMonoid.gcd b c) :=
    IsCoprime.of_isCoprime_of_dvd_right
      (IsCoprime.of_isCoprime_of_dvd_left hab (GCDMonoid.gcd_dvd_left a c))
      (GCDMonoid.gcd_dvd_left b c)
  have hmul_dvd : GCDMonoid.gcd a c * GCDMonoid.gcd b c ∣ GCDMonoid.gcd (a * b) c :=
    hcop.mul_dvd hd1 hd2
  have hdvd_mul : GCDMonoid.gcd (a * b) c ∣ GCDMonoid.gcd a c * GCDMonoid.gcd b c := by
    classical
    have h1 : GCDMonoid.gcd (a * b) c ∣ a * b := GCDMonoid.gcd_dvd_left _ _
    have h2 : GCDMonoid.gcd (a * b) c ∣ c := GCDMonoid.gcd_dvd_right _ _
    have heb : EuclideanDomain.gcd b c ∣ GCDMonoid.gcd b c :=
      GCDMonoid.dvd_gcd (EuclideanDomain.gcd_dvd_left b c) (EuclideanDomain.gcd_dvd_right b c)
    have hea : EuclideanDomain.gcd a c ∣ GCDMonoid.gcd a c :=
      GCDMonoid.dvd_gcd (EuclideanDomain.gcd_dvd_left a c) (EuclideanDomain.gcd_dvd_right a c)
    have hd_aeb : GCDMonoid.gcd (a * b) c ∣ a * EuclideanDomain.gcd b c := by
      have hab_eq : a * EuclideanDomain.gcd b c =
          (a * b) * EuclideanDomain.gcdA b c + c * (a * EuclideanDomain.gcdB b c) := by
        rw [EuclideanDomain.gcd_eq_gcd_ab b c]
        ring
      rw [hab_eq]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
    have hd_agb : GCDMonoid.gcd (a * b) c ∣ a * GCDMonoid.gcd b c :=
      hd_aeb.trans (mul_dvd_mul_left a heb)
    have hd_eagb : GCDMonoid.gcd (a * b) c ∣ EuclideanDomain.gcd a c * GCDMonoid.gcd b c := by
      have hac_eq : EuclideanDomain.gcd a c * GCDMonoid.gcd b c =
          (a * GCDMonoid.gcd b c) * EuclideanDomain.gcdA a c +
            c * (GCDMonoid.gcd b c * EuclideanDomain.gcdB a c) := by
        rw [EuclideanDomain.gcd_eq_gcd_ab a c]
        ring
      rw [hac_eq]
      exact dvd_add (dvd_mul_of_dvd_left hd_agb _) (dvd_mul_of_dvd_left h2 _)
    exact hd_eagb.trans (mul_dvd_mul_right hea _)
  have hassoc : Associated (GCDMonoid.gcd (a * b) c) (GCDMonoid.gcd a c * GCDMonoid.gcd b c) :=
    associated_of_dvd_dvd hdvd_mul hmul_dvd
  have hga_ne : GCDMonoid.gcd a c ≠ 0 :=
    fun h0 ↦ ha (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_left a c))
  have hgb_ne : GCDMonoid.gcd b c ≠ 0 :=
    fun h0 ↦ hb (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_left b c))
  rw [natDegree_eq_of_associated hassoc, natDegree_mul hga_ne hgb_ne]

/-- Exact odd-period decomposition of the linear complexity of a $T$-periodic binary sequence:
$L(s) = ((T - 1) - \deg\gcd(\sum_{i=0}^{T-1} X^i, S(X))) + \mathrm{val}(\sum_{n=0}^{T-1} s_n)$. -/
theorem linearComplexity_eq_of_odd_periodic {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hOdd : Odd T) (hs : Function.Periodic s T) :
    linearComplexity s =
      ((T - 1) - (GCDMonoid.gcd (∑ i ∈ Finset.range T, (X : (ZMod 2)[X]) ^ i)
        (periodPoly s T)).natDegree) + (∑ n ∈ Finset.range T, s n).val := by
  let Q : (ZMod 2)[X] := ∑ i ∈ Finset.range T, X ^ i
  have hfac : (X ^ T - 1 : (ZMod 2)[X]) = (X - 1) * Q := by
    rw [mul_comm, geom_sum_mul]
  have hQeval : Q.eval 1 = 1 := by
    simp only [Q, eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    obtain ⟨k, rfl⟩ := hOdd
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hcop : IsCoprime (X - 1 : (ZMod 2)[X]) Q := by
    have hirr : Irreducible (X - 1 : (ZMod 2)[X]) := by
      simpa using irreducible_X_sub_C (1 : ZMod 2)
    have hndvd : ¬ (X - 1 : (ZMod 2)[X]) ∣ Q := by
      intro hdvd
      have hroot : Q.IsRoot 1 := by
        rw [← dvd_iff_isRoot]
        simpa using hdvd
      rw [IsRoot.def, hQeval] at hroot
      exact one_ne_zero hroot
    exact hirr.coprime_iff_not_dvd.mpr hndvd
  have hX1ne : (X - 1 : (ZMod 2)[X]) ≠ 0 := by
    simpa using X_sub_C_ne_zero (1 : ZMod 2)
  have hQne : Q ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hQeval, h0, eval_zero])
  have hgcd_add :
      (GCDMonoid.gcd (X ^ T - 1 : (ZMod 2)[X]) (periodPoly s T)).natDegree =
        (GCDMonoid.gcd (X - 1 : (ZMod 2)[X]) (periodPoly s T)).natDegree +
          (GCDMonoid.gcd Q (periodPoly s T)).natDegree := by
    rw [hfac]
    exact natDegree_gcd_mul_of_isCoprime hcop hX1ne hQne
  have hQdeg : Q.natDegree = T - 1 := by
    have h1 : (X ^ T - 1 : (ZMod 2)[X]).natDegree = T := by
      simpa using natDegree_X_pow_sub_C (n := T) (a := (1 : ZMod 2))
    have h2 : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1 : ZMod 2)
    rw [hfac, natDegree_mul hX1ne hQne, h2] at h1
    omega
  have hgcdQ_le : (GCDMonoid.gcd Q (periodPoly s T)).natDegree ≤ T - 1 := by
    rw [← hQdeg]
    exact natDegree_le_of_dvd (GCDMonoid.gcd_dvd_left Q (periodPoly s T)) hQne
  have hgcdX1 :
      (GCDMonoid.gcd (X - 1 : (ZMod 2)[X]) (periodPoly s T)).natDegree =
        1 - (∑ n ∈ Finset.range T, s n).val := by
    have hirr : Irreducible (X - 1 : (ZMod 2)[X]) := by
      simpa using irreducible_X_sub_C (1 : ZMod 2)
    have hdeg1 : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1 : ZMod 2)
    by_cases hsum : ∑ n ∈ Finset.range T, s n = 0
    · have hdvd : (X - 1 : (ZMod 2)[X]) ∣ periodPoly s T := by
        have hroot : (periodPoly s T).IsRoot 1 := by
          rw [IsRoot.def, eval_one_periodPoly, hsum]
        simpa using dvd_iff_isRoot.mpr hroot
      have hassoc : Associated (GCDMonoid.gcd (X - 1 : (ZMod 2)[X]) (periodPoly s T)) (X - 1) :=
        associated_of_dvd_dvd (GCDMonoid.gcd_dvd_left _ _) (GCDMonoid.dvd_gcd dvd_rfl hdvd)
      rw [natDegree_eq_of_associated hassoc, hdeg1, hsum]
      rfl
    · have hndvd : ¬ (X - 1 : (ZMod 2)[X]) ∣ periodPoly s T := by
        intro hdvd
        have hroot : (periodPoly s T).IsRoot 1 := by
          rw [← dvd_iff_isRoot]; simpa using hdvd
        rw [IsRoot.def, eval_one_periodPoly] at hroot
        exact hsum hroot
      have hunit : IsUnit (GCDMonoid.gcd (X - 1 : (ZMod 2)[X]) (periodPoly s T)) := by
        obtain ⟨u, v, huv⟩ := hirr.coprime_iff_not_dvd.mpr hndvd
        have hdvd1 : GCDMonoid.gcd (X - 1 : (ZMod 2)[X]) (periodPoly s T) ∣
            u * (X - 1) + v * periodPoly s T :=
          dvd_add (dvd_mul_of_dvd_right (GCDMonoid.gcd_dvd_left _ _) u)
            (dvd_mul_of_dvd_right (GCDMonoid.gcd_dvd_right _ _) v)
        rw [huv] at hdvd1
        exact isUnit_of_dvd_one hdvd1
      have hsum1 : ∑ n ∈ Finset.range T, s n = 1 :=
        (zmod_two_cases _).resolve_left hsum
      rw [natDegree_eq_zero_of_isUnit hunit, hsum1]
      rfl
  rw [linearComplexity_eq_sub_natDegree_gcd hT hs, hgcd_add, hgcdX1]
  have hval_le : (∑ n ∈ Finset.range T, s n).val ≤ 1 := by
    have hlt := ZMod.val_lt (∑ n ∈ Finset.range T, s n)
    omega
  dsimp only [Q] at hgcdQ_le ⊢
  omega

/-- Cyclotomic / multiplicative-order lower bound for non-constant binary sequences of odd period
$T \ge 3$:
$\min_{q \mid T,\; q\text{ prime}} \mathrm{ord}_q(2) + \mathrm{val}(\sum_{n=0}^{T-1} s_n)
\le L(s)$. -/
theorem le_linearComplexity_of_odd_periodic {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 3 ≤ T) (hOdd : Odd T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n) :
    T.primeFactors.inf' (Nat.nonempty_primeFactors.mpr (by omega))
        (fun q ↦ orderOf (2 : ZMod q)) + (∑ n ∈ Finset.range T, s n).val ≤
      linearComplexity s := by
  have hTpos : 0 < T := by omega
  rw [linearComplexity_eq_of_odd_periodic hTpos hOdd hs]
  refine Nat.add_le_add_right ?_ _
  let Q : (ZMod 2)[X] := ∑ i ∈ Finset.range T, X ^ i
  let S : (ZMod 2)[X] := periodPoly s T
  have hfac : (X ^ T - 1 : (ZMod 2)[X]) = (X - 1) * Q := by
    rw [mul_comm, geom_sum_mul]
  have hX1ne : (X - 1 : (ZMod 2)[X]) ≠ 0 := by
    simpa using X_sub_C_ne_zero (1 : ZMod 2)
  have hQeval : Q.eval 1 = 1 := by
    simp only [Q, eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    obtain ⟨k, rfl⟩ := hOdd
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hQne : Q ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hQeval, h0, eval_zero])
  have hQdeg : Q.natDegree = T - 1 := by
    have h1 : (X ^ T - 1 : (ZMod 2)[X]).natDegree = T := by
      simpa using natDegree_X_pow_sub_C (n := T) (a := (1 : ZMod 2))
    have h2 : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1 : ZMod 2)
    rw [hfac, natDegree_mul hX1ne hQne, h2] at h1
    omega
  have hS_ne_zero : S ≠ 0 := by
    intro hS0
    obtain ⟨m, n, hmn⟩ := hnc
    have hm : s m = 0 := by
      have hm' := hs.map_mod_nat m
      have hlt : m % T < T := Nat.mod_lt m hTpos
      have hc : S.coeff (m % T) = 0 := by rw [hS0, coeff_zero]
      rw [show S = periodPoly s T from rfl, coeff_periodPoly, ite_eq_left hlt, hm'] at hc
      exact hc
    have hn : s n = 0 := by
      have hn' := hs.map_mod_nat n
      have hlt : n % T < T := Nat.mod_lt n hTpos
      have hc : S.coeff (n % T) = 0 := by rw [hS0, coeff_zero]
      rw [show S = periodPoly s T from rfl, coeff_periodPoly, ite_eq_left hlt, hn'] at hc
      exact hc
    exact hmn (hm.trans hn.symm)
  have hS_ne_Q : S ≠ Q := by
    intro hSQ
    obtain ⟨m, n, hmn⟩ := hnc
    have hQcoeff : ∀ r < T, Q.coeff r = 1 := by
      intro r hr
      have hc := coeff_sum_C_mul_X_pow (fun _ ↦ (1 : ZMod 2)) T r
      simp only [map_one, one_mul] at hc
      rw [show Q = ∑ i ∈ Finset.range T, (X : (ZMod 2)[X]) ^ i from rfl, hc, ite_eq_left hr]
    have hm : s m = 1 := by
      have hm' := hs.map_mod_nat m
      have hlt : m % T < T := Nat.mod_lt m hTpos
      have hc : S.coeff (m % T) = 1 := by rw [hSQ, hQcoeff _ hlt]
      rw [show S = periodPoly s T from rfl, coeff_periodPoly, ite_eq_left hlt, hm'] at hc
      exact hc
    have hn : s n = 1 := by
      have hn' := hs.map_mod_nat n
      have hlt : n % T < T := Nat.mod_lt n hTpos
      have hc : S.coeff (n % T) = 1 := by rw [hSQ, hQcoeff _ hlt]
      rw [show S = periodPoly s T from rfl, coeff_periodPoly, ite_eq_left hlt, hn'] at hc
      exact hc
    exact hmn (hm.trans hn.symm)
  have hnot_dvd : ¬ Q ∣ S := by
    rintro ⟨u, hu⟩
    have hune : u ≠ 0 := fun h0 ↦ hS_ne_zero (by rw [hu, h0, mul_zero])
    have hSdeg : S.natDegree ≤ T - 1 := natDegree_periodPoly_le s hTpos
    have hu0 : u.natDegree = 0 := by
      have hmul : S.natDegree = Q.natDegree + u.natDegree := by
        rw [hu, natDegree_mul hQne hune]
      omega
    have hu_eq : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hu0
    have hu0_ne : u.coeff 0 ≠ 0 := by
      intro hc0
      apply hune
      rw [hu_eq, hc0, map_zero]
    have hu0_one : u.coeff 0 = 1 := (zmod_two_cases _).resolve_left hu0_ne
    have hu1 : u = 1 := by rw [hu_eq, hu0_one, map_one]
    exact hS_ne_Q (by rw [hu, hu1, mul_one])
  obtain ⟨R, hQR⟩ := GCDMonoid.gcd_dvd_left Q S
  have hRne : R ≠ 0 := fun h0 ↦ hQne (by rw [hQR, h0, mul_zero])
  have hgne : GCDMonoid.gcd Q S ≠ 0 := fun h0 ↦ hQne (by rw [hQR, h0, zero_mul])
  have hRdeg : R.natDegree = (T - 1) - (GCDMonoid.gcd Q S).natDegree := by
    have hmul : Q.natDegree = (GCDMonoid.gcd Q S * R).natDegree := congrArg natDegree hQR
    rw [natDegree_mul hgne hRne] at hmul
    omega
  have hRnotUnit : ¬ IsUnit R := by
    intro hRu
    obtain ⟨u, rfl⟩ := hRu
    have hQdvd : Q ∣ GCDMonoid.gcd Q S := ⟨(u⁻¹ : (ZMod 2)[X]ˣ), by
      calc GCDMonoid.gcd Q S = (GCDMonoid.gcd Q S * u) * (u⁻¹ : (ZMod 2)[X]ˣ) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = Q * (u⁻¹ : (ZMod 2)[X]ˣ) := by rw [← hQR]⟩
    exact hnot_dvd (hQdvd.trans (GCDMonoid.gcd_dvd_right Q S))
  obtain ⟨P, hPirr, hPR⟩ := WfDvdMonoid.exists_irreducible_factor hRnotUnit hRne
  have hPdeg_le : P.natDegree ≤ (T - 1) - (GCDMonoid.gcd Q S).natDegree := by
    rw [← hRdeg]
    exact natDegree_le_of_dvd hPR hRne
  have hPQ : P ∣ Q := hPR.trans ⟨GCDMonoid.gcd Q S, hQR.trans (mul_comm _ _)⟩
  have hQprod : Q = ∏ d ∈ T.divisors \ (1 : ℕ).divisors, cyclotomic d (ZMod 2) := by
    have hcyc := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd (ZMod 2)
      (one_dvd T) hTpos.ne'
    rw [pow_one, hfac] at hcyc
    exact (mul_left_cancel₀ hX1ne hcyc).symm
  have hPprime : Prime P := hPirr.prime
  rw [hQprod] at hPQ
  obtain ⟨d, hdmem, hPd⟩ := hPprime.exists_mem_finset_dvd hPQ
  rw [Finset.mem_sdiff, Nat.mem_divisors] at hdmem
  have hdT : d ∣ T := hdmem.1.1
  have hdne1 : d ≠ 1 := by
    intro h1
    apply hdmem.2
    rw [h1]
    simp
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdT hTpos
  have h2cop : Nat.Coprime 2 d := by
    have h2T : Nat.Coprime 2 T := by
      rw [Nat.coprime_two_left]
      exact hOdd
    exact h2T.coprime_dvd_right hdT
  have hcard : Fintype.card (ZMod 2) = 2 ^ 1 := by simp
  have hPdeg_eq : P.natDegree = orderOf (ZMod.unitOfCoprime (2 ^ 1) (h2cop.pow_left 1)) :=
    natDegree_of_dvd_cyclotomic_of_irreducible hcard h2cop hPd hPirr
  have hd_ge2 : 2 ≤ d := by omega
  obtain ⟨q, hqmem⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < d)
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hqmem
  have hqT : q ∈ T.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, hqd.trans hdT, hTpos.ne'⟩
  have hqOdd : Odd q := hOdd.of_dvd_nat (hqd.trans hdT)
  have _h2q : Nat.Coprime 2 q := (Nat.coprime_two_left).mpr hqOdd
  have : NeZero q := ⟨hqprime.ne_zero⟩
  have hord_dvd : orderOf (2 : ZMod q) ∣ P.natDegree := by
    rw [hPdeg_eq]
    let φ : (ZMod d)ˣ →* (ZMod q)ˣ := Units.map (ZMod.castHom hqd (ZMod q)).toMonoidHom
    have hφ : (φ (ZMod.unitOfCoprime (2 ^ 1) (h2cop.pow_left 1)) : ZMod q) = (2 : ZMod q) := by
      change ZMod.castHom hqd (ZMod q) (ZMod.unitOfCoprime (2 ^ 1) (h2cop.pow_left 1) : ZMod d) = 2
      rw [ZMod.coe_unitOfCoprime, pow_one, Nat.cast_ofNat, map_ofNat]
    have hdvd1 := orderOf_map_dvd φ (ZMod.unitOfCoprime (2 ^ 1) (h2cop.pow_left 1))
    rw [← orderOf_units, hφ] at hdvd1
    exact hdvd1
  have hPpos : 0 < P.natDegree := by
    have hPnotUnit : ¬ IsUnit P := hPirr.not_isUnit
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    have hPne : P ≠ 0 := hPirr.ne_zero
    have hPeq : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hPne (by rw [hPeq, hc, map_zero])
    exact hPnotUnit (by rw [hPeq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hord_le : orderOf (2 : ZMod q) ≤ P.natDegree := Nat.le_of_dvd hPpos hord_dvd
  have hinf_le : T.primeFactors.inf' (Nat.nonempty_primeFactors.mpr (by omega))
      (fun r ↦ orderOf (2 : ZMod r)) ≤ orderOf (2 : ZMod q) :=
    Finset.inf'_le _ hqT
  exact (hinf_le.trans hord_le).trans hPdeg_le

/-- Prime-period specialization: if $T$ is an odd prime and $2$ is a primitive root modulo $T$,
then any non-constant $T$-periodic binary sequence with odd Hamming weight has linear complexity
equal to $T$. -/
theorem linearComplexity_eq_of_prime_periodic_sum_eq_one {s : ℕ → ZMod 2} {T : ℕ}
    (hPrime : T.Prime) (hOdd : Odd T) (hprim : IsPrimitiveRoot (2 : ZMod T) (T - 1))
    (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n)
    (hsum : ∑ n ∈ Finset.range T, s n = 1) :
    linearComplexity s = T := by
  have hT3 : 3 ≤ T := by
    have h2 := hPrime.two_le
    obtain ⟨k, hk⟩ := hOdd
    omega
  have hle := linearComplexity_le_of_periodic (by omega) hs
  have hge := le_linearComplexity_of_odd_periodic hT3 hOdd hs hnc
  have hpf : T.primeFactors = {T} := Nat.Prime.primeFactors hPrime
  have hinf : T.primeFactors.inf' (Nat.nonempty_primeFactors.mpr (by omega))
      (fun q ↦ orderOf (2 : ZMod q)) = orderOf (2 : ZMod T) := by
    simp [hpf]
  rw [hinf, ← hprim.eq_orderOf, hsum] at hge
  change (T - 1) + 1 ≤ linearComplexity s at hge
  omega

/-- Prime-period specialization: if $T$ is an odd prime and $2$ is a primitive root modulo $T$,
then any non-constant $T$-periodic binary sequence has linear complexity at least $T - 1$. -/
theorem sub_one_le_linearComplexity_of_prime_periodic {s : ℕ → ZMod 2} {T : ℕ}
    (hPrime : T.Prime) (hOdd : Odd T) (hprim : IsPrimitiveRoot (2 : ZMod T) (T - 1))
    (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n) :
    T - 1 ≤ linearComplexity s := by
  have hT3 : 3 ≤ T := by
    have h2 := hPrime.two_le
    obtain ⟨k, hk⟩ := hOdd
    omega
  have hge := le_linearComplexity_of_odd_periodic hT3 hOdd hs hnc
  have hpf : T.primeFactors = {T} := Nat.Prime.primeFactors hPrime
  have hinf : T.primeFactors.inf' (Nat.nonempty_primeFactors.mpr (by omega))
      (fun q ↦ orderOf (2 : ZMod q)) = orderOf (2 : ZMod T) := by
    simp [hpf]
  rw [hinf, ← hprim.eq_orderOf] at hge
  omega

end OddBinary

/-! ### 4. Intrinsic $2$-adic complexity of periodic binary sequences -/

section TwoAdic

/-- The $T$-period integer evaluation
$S_T(2) = \sum_{n=0}^{T-1} \mathrm{val}(s_n) 2^n \in \mathbb{N}$ of a binary sequence
$s : \mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$. -/
def periodNatEval (s : ℕ → ZMod 2) (T : ℕ) : ℕ :=
  ∑ n ∈ Finset.range T, (s n).val * 2 ^ n

theorem periodNatEval_def (s : ℕ → ZMod 2) (T : ℕ) :
    periodNatEval s T = ∑ n ∈ Finset.range T, (s n).val * 2 ^ n :=
  (rfl)

@[simp, grind =]
theorem periodNatEval_zero (s : ℕ → ZMod 2) : periodNatEval s 0 = 0 := by
  simp [periodNatEval_def]

@[simp, grind =]
theorem periodNatEval_succ (s : ℕ → ZMod 2) (T : ℕ) :
    periodNatEval s (T + 1) = periodNatEval s T + (s T).val * 2 ^ T := by
  simp [periodNatEval_def, Finset.sum_range_succ]

private lemma sum_two_pow_eq (T : ℕ) : ∑ n ∈ Finset.range T, 2 ^ n = 2 ^ T - 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    have _h2 : 2 ^ (T + 1) = 2 ^ T + 2 ^ T := by ring
    omega

/-- The integer evaluation over $T$ bits lies in $[0, 2^T - 1]$. -/
theorem periodNatEval_le (s : ℕ → ZMod 2) (T : ℕ) :
    periodNatEval s T ≤ 2 ^ T - 1 := by
  rw [periodNatEval_def, ← sum_two_pow_eq]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hv : (s n).val ≤ 1 := by
    have hlt := ZMod.val_lt (s n)
    omega
  simpa using Nat.mul_le_mul_right (2 ^ n) hv

/-- `periodNatEval s T = 0` if and only if $s_n = 0$ for all $n < T$. -/
theorem periodNatEval_eq_zero_iff (s : ℕ → ZMod 2) (T : ℕ) :
    periodNatEval s T = 0 ↔ ∀ n < T, s n = 0 := by
  rw [periodNatEval_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h n hn
    have hmul := h n (Finset.mem_range.mpr hn)
    have h2 : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
    have hv : (s n).val = 0 := (Nat.mul_eq_zero.mp hmul).resolve_right h2
    exact (ZMod.val_eq_zero (s n)).mp hv
  · intro h n hn
    rw [h n (Finset.mem_range.mp hn)]
    simp

/-- `periodNatEval s T = 2 ^ T - 1` if and only if $s_n = 1$ for all $n < T$. -/
theorem periodNatEval_eq_two_pow_sub_one_iff (s : ℕ → ZMod 2) (T : ℕ) :
    periodNatEval s T = 2 ^ T - 1 ↔ ∀ n < T, s n = 1 := by
  constructor
  · intro heq n hn
    by_contra hne
    have h0 : s n = 0 :=
      ((by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (s n)).resolve_right hne
    have hle : ∀ i ∈ Finset.range T, (s i).val * 2 ^ i ≤ 2 ^ i := fun i _ ↦ by
      have hv : (s i).val ≤ 1 := by have := ZMod.val_lt (s i); omega
      simpa using Nat.mul_le_mul_right (2 ^ i) hv
    have hlt : (s n).val * 2 ^ n < 2 ^ n := by
      rw [h0]; simp [Nat.two_pow_pos n]
    have hsum_lt : periodNatEval s T < ∑ i ∈ Finset.range T, 2 ^ i :=
      Finset.sum_lt_sum hle ⟨n, Finset.mem_range.mpr hn, hlt⟩
    rw [sum_two_pow_eq] at hsum_lt
    omega
  · intro h
    rw [periodNatEval_def, ← sum_two_pow_eq]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [h n (Finset.mem_range.mp hn)]
    change 1 * 2 ^ n = 2 ^ n
    exact one_mul _

private lemma periodNatEval_mul_eq {s : ℕ → ZMod 2} {T : ℕ}
    (hs : Function.Periodic s T) (k : ℕ) :
    periodNatEval s (k * T) = (∑ j ∈ Finset.range k, (2 ^ T) ^ j) * periodNatEval s T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, periodNatEval_def, Finset.sum_range_add, Finset.sum_range_succ, add_mul,
      ← periodNatEval_def, ih]
    congr 1
    rw [periodNatEval_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hper : s (k * T + n) = s n := by
      simpa [Nat.add_comm] using (hs.nat_mul k) n
    rw [hper, ← pow_mul, mul_comm k T, pow_add]
    ring

private lemma geom_sum_two_pow_mul (T k : ℕ) :
    (2 ^ T - 1) * (∑ j ∈ Finset.range k, (2 ^ T) ^ j) = 2 ^ (k * T) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.succ_mul]
    have h1 : 1 ≤ 2 ^ (k * T) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    zify [h1, h2, Nat.one_le_two_pow (n := k * T + T)]
    rw [pow_add, mul_comm k T, pow_mul]
    ring

private lemma div_gcd_periodNatEval_mul {s : ℕ → ZMod 2} {T k : ℕ}
    (hk : 0 < k) (hs : Function.Periodic s T) :
    (2 ^ (k * T) - 1) / Nat.gcd (2 ^ (k * T) - 1) (periodNatEval s (k * T)) =
      (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T) := by
  let M : ℕ := ∑ j ∈ Finset.range k, (2 ^ T) ^ j
  have hMpos : 0 < M := by
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
    have hle : (2 ^ T) ^ 0 ≤ M :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
    exact Nat.lt_of_lt_of_le (by simp) hle
  have hpow : 2 ^ (k * T) - 1 = M * (2 ^ T - 1) := by
    rw [mul_comm M, geom_sum_two_pow_mul]
  have heval : periodNatEval s (k * T) = M * periodNatEval s T :=
    periodNatEval_mul_eq hs k
  rw [hpow, heval, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hMpos]

/-- Period-invariance of the reduced $2$-adic denominator
$(2^T - 1) / \gcd(2^T - 1, S_T(2))$ across all positive periods $T$ of a periodic binary
sequence. -/
theorem div_gcd_periodNatEval_eq_of_periodic {s : ℕ → ZMod 2} {T₁ T₂ : ℕ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hs₁ : Function.Periodic s T₁) (hs₂ : Function.Periodic s T₂) :
    (2 ^ T₁ - 1) / Nat.gcd (2 ^ T₁ - 1) (periodNatEval s T₁) =
      (2 ^ T₂ - 1) / Nat.gcd (2 ^ T₂ - 1) (periodNatEval s T₂) := by
  have h1 := div_gcd_periodNatEval_mul hT₂ hs₁
  have h2 := div_gcd_periodNatEval_mul hT₁ hs₂
  rw [mul_comm T₂ T₁] at h1
  exact h1.symm.trans h2

/-- The intrinsic $2$-adic complexity $C(s)$ of a binary sequence
$s : \mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$, defined via the least positive period
$T_0 = \inf\{T > 0 : s \text{ is } T\text{-periodic}\}$ as
$\lfloor \log_2 ((2^{T_0} - 1) / \gcd(2^{T_0} - 1, S_{T_0}(2))) \rfloor$ (evaluating to $0$ when
$s$ has no positive period since $\inf \emptyset = 0$). -/
noncomputable def twoAdicComplexity (s : ℕ → ZMod 2) : ℕ :=
  let T := sInf {T : ℕ | 0 < T ∧ Function.Periodic s T}
  Nat.log 2 ((2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T))

theorem twoAdicComplexity_def (s : ℕ → ZMod 2) :
    twoAdicComplexity s =
      let T := sInf {T : ℕ | 0 < T ∧ Function.Periodic s T}
      Nat.log 2 ((2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T)) :=
  (rfl)

/-- Exact `Nat.log 2` formula for `twoAdicComplexity s` at any positive period $T$. -/
theorem twoAdicComplexity_eq_natLog {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) :
    twoAdicComplexity s =
      Nat.log 2 ((2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T)) := by
  rw [twoAdicComplexity_def]
  dsimp only
  have hmem : sInf {T' : ℕ | 0 < T' ∧ Function.Periodic s T'} ∈
      {T' : ℕ | 0 < T' ∧ Function.Periodic s T'} :=
    Nat.sInf_mem ⟨T, hT, hs⟩
  rw [div_gcd_periodNatEval_eq_of_periodic hmem.1 hT hmem.2 hs]

/-- Real `Nat.floor` base-$2$ logarithm formula for `twoAdicComplexity s` at any positive period
$T$. -/
theorem twoAdicComplexity_eq_natFloor_logb {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) :
    twoAdicComplexity s =
      ⌊Real.logb 2 (((2 : ℝ) ^ T - 1) /
        (Nat.gcd (2 ^ T - 1) (periodNatEval s T) : ℝ))⌋₊ := by
  rw [twoAdicComplexity_eq_natLog hT hs]
  have hdvd : Nat.gcd (2 ^ T - 1) (periodNatEval s T) ∣ 2 ^ T - 1 :=
    Nat.gcd_dvd_left _ _
  have hcast :
      (((2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T) : ℕ) : ℝ) =
        ((2 : ℝ) ^ T - 1) / (Nat.gcd (2 ^ T - 1) (periodNatEval s T) : ℝ) := by
    rw [Nat.cast_div hdvd (by
      have hpos : 0 < 2 ^ T - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hT.ne')
      exact Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ hpos).ne')]
    rw [Nat.cast_sub (Nat.one_le_two_pow (n := T))]
    simp
  rw [← hcast]
  simpa using (Real.natFloor_logb_natCast 2
    ((2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T))).symm

/-- Real `Int.floor` base-$2$ logarithm formula for `twoAdicComplexity s` at any positive period
$T$. -/
theorem twoAdicComplexity_eq_floor_logb {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) :
    (twoAdicComplexity s : ℤ) =
      ⌊Real.logb 2 (((2 : ℝ) ^ T - 1) /
        (Nat.gcd (2 ^ T - 1) (periodNatEval s T) : ℝ))⌋ := by
  rw [twoAdicComplexity_eq_natFloor_logb hT hs]
  have hpos : 0 < 2 ^ T - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hT.ne')
  have hgcd_pos : 0 < Nat.gcd (2 ^ T - 1) (periodNatEval s T) :=
    Nat.gcd_pos_of_pos_left _ hpos
  have hgcd_le : Nat.gcd (2 ^ T - 1) (periodNatEval s T) ≤ 2 ^ T - 1 :=
    Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)
  have h1le : (1 : ℝ) ≤ ((2 : ℝ) ^ T - 1) /
      (Nat.gcd (2 ^ T - 1) (periodNatEval s T) : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hgcd_pos)]
    have hcast : ((2 ^ T - 1 : ℕ) : ℝ) = (2 : ℝ) ^ T - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow (n := T))]
      simp
    rw [← hcast]
    exact Nat.cast_le.mpr hgcd_le
  have hlog_nonneg : 0 ≤ Real.logb 2 (((2 : ℝ) ^ T - 1) /
      (Nat.gcd (2 ^ T - 1) (periodNatEval s T) : ℝ)) :=
    Real.logb_nonneg (by norm_num) h1le
  exact Int.natCast_floor_eq_floor hlog_nonneg

/-- Casting `Coding.periodNatEval s T` to `ℤ` recovers `PaperLib.InformationTheory.dyadicEval`
on the length-`T` binary word `fun i : Fin T ↦ ⟨(s i).val, ZMod.val_lt (s i)⟩`. -/
theorem natCast_periodNatEval_eq_dyadicEval (s : ℕ → ZMod 2) (T : ℕ) :
    (periodNatEval s T : ℤ) =
      PaperLib.InformationTheory.dyadicEval
        (fun i : Fin T ↦ (⟨(s i).val, ZMod.val_lt (s i)⟩ : Fin 2)) := by
  rw [periodNatEval_def, PaperLib.InformationTheory.dyadicEval_def, Nat.cast_sum,
    Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  simp [hn]

/-- The reduced periodic `2`-adic denominator `(2 ^ T - 1) / Nat.gcd (2 ^ T - 1)`
`(periodNatEval s T)` equals `PaperLib.InformationTheory.periodicRationalDenom` on the
length-`T` binary word. -/
theorem div_gcd_periodNatEval_eq_periodicRationalDenom (s : ℕ → ZMod 2) (T : ℕ) :
    (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T) =
      PaperLib.InformationTheory.periodicRationalDenom
        (fun i : Fin T ↦ (⟨(s i).val, ZMod.val_lt (s i)⟩ : Fin 2)) := by
  rw [PaperLib.InformationTheory.periodicRationalDenom_def, ← natCast_periodNatEval_eq_dyadicEval,
    Int.natAbs_natCast, Nat.gcd_comm]

/-- For a `T`-periodic binary sequence (`0 < T`), `Coding.twoAdicComplexity s` equals
`PaperLib.InformationTheory.periodicTwoAdicComplexityFloor` on the length-`T` word. -/
theorem twoAdicComplexity_eq_periodicTwoAdicComplexityFloor {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) :
    twoAdicComplexity s =
      PaperLib.InformationTheory.periodicTwoAdicComplexityFloor
        (fun i : Fin T ↦ (⟨(s i).val, ZMod.val_lt (s i)⟩ : Fin 2)) := by
  rw [twoAdicComplexity_eq_natLog hT hs,
    PaperLib.InformationTheory.periodicTwoAdicComplexityFloor_def,
    div_gcd_periodNatEval_eq_periodicRationalDenom]

/-- For a `T`-periodic binary sequence (`0 < T`), `Coding.twoAdicComplexity s` equals
`⌊PaperLib.InformationTheory.periodicTwoAdicComplexity w⌋₊`. -/
theorem twoAdicComplexity_eq_natFloor_periodicTwoAdicComplexity {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) :
    twoAdicComplexity s =
      ⌊PaperLib.InformationTheory.periodicTwoAdicComplexity
        (fun i : Fin T ↦ (⟨(s i).val, ZMod.val_lt (s i)⟩ : Fin 2))⌋₊ := by
  rw [twoAdicComplexity_eq_periodicTwoAdicComplexityFloor hT hs,
    PaperLib.InformationTheory.periodicTwoAdicComplexityFloor_eq_natFloor]

/-- For a `T`-periodic binary sequence (`0 < T`) and any prefix length `M ≥ 2 * T + 1`,
`Coding.twoAdicComplexity s` equals the natural floor of the finite-prefix `2`-adic complexity
`PaperLib.InformationTheory.twoAdicComplexity`
(`PaperLib.InformationTheory.Coding.ShiftRegister.Basic`). -/
theorem twoAdicComplexity_eq_natFloor_shiftRegister_twoAdicComplexity {s : ℕ → ZMod 2}
    {T M : ℕ} (hT : 0 < T) (hs : Function.Periodic s T) (hM : 2 * T + 1 ≤ M) :
    twoAdicComplexity s =
      ⌊PaperLib.InformationTheory.twoAdicComplexity
        (PaperLib.InformationTheory.prefixSeq
          (fun n : ℕ ↦ (⟨(s n).val, ZMod.val_lt (s n)⟩ : Fin 2)) M)⌋₊ := by
  have : NeZero T := ⟨hT.ne'⟩
  let w : Fin T → Fin 2 := fun i ↦ ⟨(s i).val, ZMod.val_lt (s i)⟩
  have hseq : (fun n : ℕ ↦ (⟨(s n).val, ZMod.val_lt (s n)⟩ : Fin 2)) =
      PaperLib.InformationTheory.periodicExtend w := by
    funext n
    simp only [w, PaperLib.InformationTheory.periodicExtend_def]
    ext
    simp [hs.map_mod_nat n]
  rw [hseq, PaperLib.InformationTheory.twoAdicComplexity_prefixSeq_periodicExtend_eq hT w hM,
    twoAdicComplexity_eq_natFloor_periodicTwoAdicComplexity hT hs]

private lemma one_lt_div_gcd_of_nonconstant {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n) :
    1 < (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T) := by
  have hS0 : periodNatEval s T ≠ 0 := by
    intro h0
    have hall := (periodNatEval_eq_zero_iff s T).mp h0
    obtain ⟨m, n, hmn⟩ := hnc
    have hm : s m = 0 := by rw [← hs.map_mod_nat m]; exact hall _ (Nat.mod_lt m hT)
    have hn : s n = 0 := by rw [← hs.map_mod_nat n]; exact hall _ (Nat.mod_lt n hT)
    exact hmn (hm.trans hn.symm)
  have hSfull : periodNatEval s T ≠ 2 ^ T - 1 := by
    intro h1
    have hall := (periodNatEval_eq_two_pow_sub_one_iff s T).mp h1
    obtain ⟨m, n, hmn⟩ := hnc
    have hm : s m = 1 := by rw [← hs.map_mod_nat m]; exact hall _ (Nat.mod_lt m hT)
    have hn : s n = 1 := by rw [← hs.map_mod_nat n]; exact hall _ (Nat.mod_lt n hT)
    exact hmn (hm.trans hn.symm)
  have hSlt : periodNatEval s T < 2 ^ T - 1 :=
    lt_of_le_of_ne (periodNatEval_le s T) hSfull
  have hgcd_le : Nat.gcd (2 ^ T - 1) (periodNatEval s T) ≤ periodNatEval s T :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hS0) (Nat.gcd_dvd_right _ _)
  have hgcd_lt : Nat.gcd (2 ^ T - 1) (periodNatEval s T) < 2 ^ T - 1 :=
    lt_of_le_of_lt hgcd_le hSlt
  have hdvd : Nat.gcd (2 ^ T - 1) (periodNatEval s T) ∣ 2 ^ T - 1 :=
    Nat.gcd_dvd_left _ _
  have hmul := Nat.div_mul_cancel hdvd
  by_contra hle
  push Not at hle
  have hle' : (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T) *
      Nat.gcd (2 ^ T - 1) (periodNatEval s T) ≤
      Nat.gcd (2 ^ T - 1) (periodNatEval s T) := by
    simpa using Nat.mul_le_mul_right _ hle
  rw [hmul] at hle'
  exact absurd hle' (not_le.mpr hgcd_lt)

/-- Minimal prime-divisor lower bound on the $2$-adic complexity of any non-constant $T$-periodic
binary sequence: $\lfloor \log_2 \mathrm{minFac}(2^T - 1) \rfloor \le C(s)$. -/
theorem le_twoAdicComplexity_of_periodic {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n) :
    Nat.log 2 (2 ^ T - 1).minFac ≤ twoAdicComplexity s := by
  rw [twoAdicComplexity_eq_natLog hT hs]
  have hqgt1 : 1 < (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T) :=
    one_lt_div_gcd_of_nonconstant hT hs hnc
  have hqdvd : (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T) ∣ 2 ^ T - 1 :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hmin_le : (2 ^ T - 1).minFac ≤ (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T) :=
    Nat.minFac_le_of_dvd hqgt1 hqdvd
  exact Nat.log_mono_right hmin_le

/-- Real-logarithm form of the minimal prime-divisor lower bound on $2$-adic complexity. -/
theorem floor_logb_minFac_le_twoAdicComplexity_of_periodic {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n) :
    ⌊Real.logb 2 ((2 ^ T - 1).minFac : ℝ)⌋ ≤ (twoAdicComplexity s : ℤ) := by
  have hnat := le_twoAdicComplexity_of_periodic hT hs hnc
  have hqgt1 : 1 < (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (periodNatEval s T) :=
    one_lt_div_gcd_of_nonconstant hT hs hnc
  have h2T_ne1 : 2 ^ T - 1 ≠ 1 := by
    intro h1
    rw [h1] at hqgt1
    exact absurd (hqgt1.trans_le (Nat.div_le_self 1 _)) (lt_irrefl 1)
  have hmin_ge1 : 1 ≤ (2 ^ T - 1).minFac := (Nat.minFac_prime h2T_ne1).one_le
  have hlog_nonneg : 0 ≤ Real.logb 2 ((2 ^ T - 1).minFac : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hmin_ge1)
  have hfloor : (Nat.log 2 (2 ^ T - 1).minFac : ℤ) =
      ⌊Real.logb 2 ((2 ^ T - 1).minFac : ℝ)⌋ := by
    rw [← Real.natFloor_logb_natCast 2, Int.natCast_floor_eq_floor (by simpa using hlog_nonneg)]
    simp
  rw [← hfloor]
  exact Int.ofNat_le.mpr hnat

/-- Universal prime-divisor lower bound: if $q$ divides every divisor $> 1$ of $2^T - 1$ — in
particular, if $q \le \mathrm{minFac}(2^T - 1)$ — then $\lfloor \log_2 q \rfloor \le C(s)$. -/
theorem natLog_le_twoAdicComplexity_of_le_minFac {s : ℕ → ZMod 2} {T q : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n)
    (hq : q ≤ (2 ^ T - 1).minFac) :
    Nat.log 2 q ≤ twoAdicComplexity s :=
  (Nat.log_mono_right hq).trans (le_twoAdicComplexity_of_periodic hT hs hnc)

/-- When $2^T - 1$ is a Mersenne prime, every non-constant $T$-periodic binary sequence achieves
the maximal $2$-adic complexity $\lfloor \log_2(2^T - 1) \rfloor$. -/
theorem twoAdicComplexity_eq_of_mersennePrime {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n)
    (hM : (2 ^ T - 1).Prime) :
    twoAdicComplexity s = Nat.log 2 (2 ^ T - 1) := by
  apply le_antisymm
  · rw [twoAdicComplexity_eq_natLog hT hs]
    exact Nat.log_mono_right (Nat.div_le_self _ _)
  · have hge := le_twoAdicComplexity_of_periodic hT hs hnc
    rwa [hM.minFac_eq] at hge

/-! ### 5. Concrete non-degenerate impulse sequence witness -/

/-- The binary $T$-periodic impulse sequence: $1$ at multiples of $T$ and $0$ elsewhere. -/
def impulseSeq (T : ℕ) (n : ℕ) : ZMod 2 :=
  if n % T = 0 then 1 else 0

theorem impulseSeq_def (T n : ℕ) :
    impulseSeq T n = if n % T = 0 then 1 else 0 :=
  (rfl)

@[simp, grind =]
theorem impulseSeq_apply (T n : ℕ) :
    impulseSeq T n = if n % T = 0 then 1 else 0 :=
  (rfl)

/-- The impulse sequence `impulseSeq T` is $T$-periodic. -/
theorem periodic_impulseSeq (T : ℕ) : Function.Periodic (impulseSeq T) T := by
  intro n
  simp [impulseSeq_apply, Nat.add_mod_right]

/-- For $T \ge 2$, the impulse sequence `impulseSeq T` has full linear complexity $T$. -/
theorem linearComplexity_impulseSeq {T : ℕ} (hT : 2 ≤ T) :
    linearComplexity (impulseSeq T) = T := by
  have hTpos : 0 < T := by omega
  have hpoly : periodPoly (impulseSeq T) T = 1 := by
    ext n
    rw [coeff_periodPoly, coeff_one]
    by_cases hn0 : n = 0
    · subst hn0
      rw [ite_eq_left hTpos, ite_eq_left rfl, impulseSeq_apply, Nat.zero_mod, ite_eq_left rfl]
    · rw [ite_eq_right hn0]
      split_ifs with hlt
      · rw [impulseSeq_apply, Nat.mod_eq_of_lt hlt, ite_eq_right hn0]
      · rfl
  rw [linearComplexity_eq_sub_natDegree_gcd hTpos (periodic_impulseSeq T), hpoly]
  have hunit : IsUnit (GCDMonoid.gcd (X ^ T - 1 : (ZMod 2)[X]) 1) :=
    isUnit_of_dvd_one (GCDMonoid.gcd_dvd_right _ _)
  rw [natDegree_eq_zero_of_isUnit hunit, Nat.sub_zero]

/-- For $T \ge 2$, the impulse sequence `impulseSeq T` achieves maximal $2$-adic complexity
$\lfloor \log_2 (2^T - 1) \rfloor$. -/
theorem twoAdicComplexity_impulseSeq {T : ℕ} (hT : 2 ≤ T) :
    twoAdicComplexity (impulseSeq T) = Nat.log 2 (2 ^ T - 1) := by
  have hTpos : 0 < T := by omega
  have heval : periodNatEval (impulseSeq T) T = 1 := by
    rw [periodNatEval_def]
    rw [Finset.sum_eq_single 0]
    · simp [impulseSeq_apply]
      rfl
    · intro b hb hb0
      have hblt : b < T := Finset.mem_range.mp hb
      rw [impulseSeq_apply, Nat.mod_eq_of_lt hblt, ite_eq_right hb0]
      simp
    · intro h0
      exact absurd (Finset.mem_range.mpr hTpos) h0
  rw [twoAdicComplexity_eq_natLog hTpos (periodic_impulseSeq T), heval, Nat.gcd_one_right,
    Nat.div_one]

end TwoAdic

end Coding
