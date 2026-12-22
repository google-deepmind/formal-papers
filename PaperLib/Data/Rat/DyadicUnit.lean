module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Data.Dyadic.Basic
public import TauCeti.Data.Rat.ZMultiples

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Rat.AbcTriple

/-!
# Dyadic Rational Unit Intervals, Denominator Divisibility, and Sequential Evaluation

This module develops the arithmetic, order-theoretic, and combinatorial foundations of dyadic
rational numbers in the open unit interval $\mathbb{Q}_2 = \{k / 2^n \mid 0 < k < 2^n\}$
(`Rat.dyadicUnitOpen`) and half-open unit interval $\mathbb{Q}_2^1 = \mathbb{Q}_2 \cup \{1\}$
(`Rat.dyadicUnitIoc`):

1. **Unit-interval characterizations and Layer-2 bridges**: identification with integer
   dyadic-grid rationals $m \cdot 2^{-p}$ ($m, p \in \mathbb{Z}$) in $(0, 1)$ and $(0, 1]$ and with
   `Dyadic.toRat` images of `Set.Ioo (0 : Dyadic) 1` and `Set.Ioc (0 : Dyadic) 1`, and four-way
   equivalence (`Rat.dyadicUnitOpen_tfae`) linking membership in `Rat.dyadicUnitOpen` to
   `2^n`-denominator divisibility (`TauCeti.Data.Rat.NumDenDvd`), cyclic dyadic grid subgroups
   `AddSubgroup.zmultiples` (`TauCeti.Data.Rat.ZMultiples`), and exact positive prime-power
   denominators `q.den = 2 ^ m`.
2. **Restricted arithmetic closure and complementation**: closure of `Rat.dyadicUnitOpen` under
   addition when `q + r < 1`, positive subtraction, multiplication, dyadic halving, and unit
   complementation `1 - r` (with reduced numerator and denominator formulas given by
   `Rat.num_one_sub` in `TauCeti.Data.Rat.AbcTriple` and `Rat.ofNat_sub_den` in
   `Mathlib.Data.Rat.Lemmas`).
3. **Archimedean dyadic step bounds and density**: reciprocal power estimates
   `Archimedean.exists_one_div_two_pow_lt` over any Archimedean linearly ordered semifield,
   rational step specialization `Rat.exists_add_one_div_two_pow_lt`, and order density of
   `Rat.dyadicUnitOpen` in `[0, 1]` over any Archimedean linearly ordered field.
4. **Sequential dyadic exponent lists and rational evaluation**: the `Prop`-valued mixin class
   `Rat.IsDyadicSeq` of nonempty, positive, strictly increasing exponent lists, recursive evaluation
   `Rat.dyadicSeqEval`, geometric tail bounds, injectivity on strictly increasing lists, and range
   in `Rat.dyadicUnitOpen`.

## Main declarations

- `Rat.dyadicUnitOpen`, `Rat.dyadicUnitIoc`,
  `Rat.dyadicUnitOpen_eq_setOf_exists_int_mul_two_zpow`,
  `Rat.dyadicUnitIoc_eq_setOf_exists_int_mul_two_zpow`, `Rat.dyadicUnitOpen_eq_image_toRat_Ioo`,
  `Rat.dyadicUnitIoc_eq_image_toRat_Ioc`: dyadic rational subsets of `(0, 1)` and `(0, 1]` and
  their integer dyadic-grid and `Dyadic.toRat` interval characterizations.
- `Rat.mem_dyadicUnitOpen_iff_den_dvd_two_pow`, `Rat.mem_dyadicUnitOpen_iff_mem_zmultiples`,
  `Rat.mem_dyadicUnitOpen_iff_exists_den_eq_two_pow`, `Rat.dyadicUnitOpen_tfae`: denominator
  divisibility, dyadic `AddSubgroup.zmultiples` grid, and prime-power denominator equivalences.
- `Rat.add_mem_dyadicUnitOpen`, `Rat.sub_mem_dyadicUnitOpen`, `Rat.div_two_mem_dyadicUnitOpen`,
  `Rat.mul_mem_dyadicUnitOpen`, `Rat.one_sub_mem_dyadicUnitOpen`,
  `Rat.one_sub_mem_dyadicUnitOpen_iff`: restricted arithmetic closure and unit complementation.
- `Archimedean.exists_one_div_two_pow_lt`, `Rat.exists_add_one_div_two_pow_lt`,
  `Rat.exists_mem_dyadicUnitOpen_btwn`: Archimedean dyadic step bounds and order density in
  `[0, 1]`.
- `Rat.IsDyadicSeq`, `Rat.dyadicSeqEval`, `Rat.dyadicSeqEval_lt_one_div_two_pow`,
  `Rat.dyadicSeqEval_injective_of_pairwise`, `Rat.IsDyadicSeq.dyadicSeqEval_mem_dyadicUnitOpen`:
  dyadic exponent sequences, rational evaluation, geometric tail bound, injectivity, and unit-open
  range.
-/

public section

section DyadicUnitIntervals

namespace Rat

/-- The set $\{k / 2^n \in \mathbb{Q} \mid k, n \in \mathbb{N},\ 0 < k < 2^n\}$ of dyadic rational
numbers in the open unit interval $(0, 1)$. -/
@[expose] def dyadicUnitOpen : Set ℚ :=
  {q : ℚ | ∃ k n : ℕ, 0 < k ∧ k < 2 ^ n ∧ q = (k : ℚ) / (2 : ℚ) ^ n}

/-- Explicit set-builder definition of `Rat.dyadicUnitOpen`. -/
lemma dyadicUnitOpen_def :
    dyadicUnitOpen = {q : ℚ | ∃ k n : ℕ, 0 < k ∧ k < 2 ^ n ∧ q = (k : ℚ) / (2 : ℚ) ^ n} :=
  rfl

/-- Membership in `Rat.dyadicUnitOpen` as a fraction $k / 2^n$ with $0 < k < 2^n$. -/
@[simp, grind =]
lemma mem_dyadicUnitOpen {q : ℚ} :
    q ∈ dyadicUnitOpen ↔
      ∃ k n : ℕ, 0 < k ∧ k < 2 ^ n ∧ q = (k : ℚ) / (2 : ℚ) ^ n :=
  Iff.rfl

/-- The set `Rat.dyadicUnitOpen` $\cup\ \{1\}$ of dyadic rational numbers in the half-open unit
interval $(0, 1]$. -/
@[expose] def dyadicUnitIoc : Set ℚ :=
  dyadicUnitOpen ∪ {1}

/-- Explicit union definition of `Rat.dyadicUnitIoc`. -/
lemma dyadicUnitIoc_def :
    dyadicUnitIoc = dyadicUnitOpen ∪ {1} :=
  rfl

/-- Membership in `Rat.dyadicUnitIoc` holds iff $q \in$ `Rat.dyadicUnitOpen` or $q = 1$. -/
@[simp, grind =]
lemma mem_dyadicUnitIoc {q : ℚ} :
    q ∈ dyadicUnitIoc ↔ q ∈ dyadicUnitOpen ∨ q = 1 :=
  Iff.rfl

/-- Every dyadic rational in `Rat.dyadicUnitOpen` belongs to `Rat.dyadicUnitIoc`. -/
theorem mem_dyadicUnitIoc_of_mem_dyadicUnitOpen {q : ℚ} (hq : q ∈ dyadicUnitOpen) :
    q ∈ dyadicUnitIoc :=
  Or.inl hq

/-- The open dyadic unit interval `Rat.dyadicUnitOpen` is a subset of `Rat.dyadicUnitIoc`. -/
theorem dyadicUnitOpen_subset_dyadicUnitIoc :
    dyadicUnitOpen ⊆ dyadicUnitIoc :=
  fun _ hq ↦ mem_dyadicUnitIoc_of_mem_dyadicUnitOpen hq

/-- The rational number $1$ belongs to `Rat.dyadicUnitIoc`. -/
theorem one_mem_dyadicUnitIoc :
    (1 : ℚ) ∈ dyadicUnitIoc :=
  Or.inr rfl

/-- Every dyadic rational $q$ in `Rat.dyadicUnitOpen` satisfies $0 < q$. -/
theorem pos_of_mem_dyadicUnitOpen {q : ℚ} (hq : q ∈ dyadicUnitOpen) :
    0 < q := by
  rcases mem_dyadicUnitOpen.mp hq with ⟨k, n, hk, _, rfl⟩
  have hk' : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  positivity

/-- Every dyadic rational $q$ in `Rat.dyadicUnitOpen` satisfies $q < 1$. -/
theorem lt_one_of_mem_dyadicUnitOpen {q : ℚ} (hq : q ∈ dyadicUnitOpen) :
    q < 1 := by
  rcases mem_dyadicUnitOpen.mp hq with ⟨k, n, _, hkn, rfl⟩
  have hpow : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_lt_one hpow]
  exact_mod_cast hkn

/-- The rational number $0$ does not belong to `Rat.dyadicUnitOpen`. -/
theorem notMem_dyadicUnitOpen_zero :
    (0 : ℚ) ∉ dyadicUnitOpen :=
  fun h ↦ lt_irrefl (0 : ℚ) (pos_of_mem_dyadicUnitOpen h)

/-- The rational number $1$ does not belong to `Rat.dyadicUnitOpen`. -/
theorem notMem_dyadicUnitOpen_one :
    (1 : ℚ) ∉ dyadicUnitOpen :=
  fun h ↦ lt_irrefl (1 : ℚ) (lt_one_of_mem_dyadicUnitOpen h)

/-- Every dyadic rational $q$ in `Rat.dyadicUnitIoc` satisfies $0 < q$. -/
theorem pos_of_mem_dyadicUnitIoc {q : ℚ} (hq : q ∈ dyadicUnitIoc) :
    0 < q := by
  rcases mem_dyadicUnitIoc.mp hq with hq | rfl
  · exact pos_of_mem_dyadicUnitOpen hq
  · exact zero_lt_one

/-- Every dyadic rational $q$ in `Rat.dyadicUnitIoc` satisfies $q \le 1$. -/
theorem le_one_of_mem_dyadicUnitIoc {q : ℚ} (hq : q ∈ dyadicUnitIoc) :
    q ≤ 1 := by
  rcases mem_dyadicUnitIoc.mp hq with hq | rfl
  · exact (lt_one_of_mem_dyadicUnitOpen hq).le
  · exact le_rfl

/-- Every dyadic rational $r$ in `Rat.dyadicUnitIoc` satisfying $r < 1$ belongs to
`Rat.dyadicUnitOpen`. -/
theorem mem_dyadicUnitOpen_of_mem_dyadicUnitIoc_of_lt_one {r : ℚ} (hr : r ∈ dyadicUnitIoc)
    (hlt : r < 1) :
    r ∈ dyadicUnitOpen := by
  rcases mem_dyadicUnitIoc.mp hr with hr_open | rfl
  · exact hr_open
  · exact absurd hlt (lt_irrefl 1)

/-- For every positive integer $n$, the reciprocal power $1 / 2^n$ belongs to
`Rat.dyadicUnitOpen`. -/
theorem one_div_two_pow_mem_dyadicUnitOpen {n : ℕ} (hn : 0 < n) :
    (1 : ℚ) / (2 : ℚ) ^ n ∈ dyadicUnitOpen := by
  refine ⟨1, n, Nat.one_pos, ?_, by simp⟩
  calc
    1 < 2 ^ 1 := by decide
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn

/-- The subtype `Rat.dyadicUnitOpen` contains at least two distinct dyadic rationals. -/
instance instNontrivialDyadicUnitOpen : Nontrivial dyadicUnitOpen :=
  ⟨⟨(1 : ℚ) / (2 : ℚ) ^ 1, one_div_two_pow_mem_dyadicUnitOpen Nat.one_pos⟩,
    ⟨(1 : ℚ) / (2 : ℚ) ^ 2, one_div_two_pow_mem_dyadicUnitOpen (by decide)⟩,
    fun h ↦ by
      have hval : (1 : ℚ) / (2 : ℚ) ^ 1 = (1 : ℚ) / (2 : ℚ) ^ 2 := congr_arg Subtype.val h
      norm_num at hval⟩

/-- The subtype `Rat.dyadicUnitIoc` contains at least two distinct dyadic rationals. -/
instance instNontrivialDyadicUnitIoc : Nontrivial dyadicUnitIoc :=
  ⟨⟨(1 : ℚ) / (2 : ℚ) ^ 1,
      mem_dyadicUnitIoc_of_mem_dyadicUnitOpen (one_div_two_pow_mem_dyadicUnitOpen Nat.one_pos)⟩,
    ⟨1, one_mem_dyadicUnitIoc⟩,
    fun h ↦ by
      have hval : (1 : ℚ) / (2 : ℚ) ^ 1 = 1 := congr_arg Subtype.val h
      norm_num at hval⟩

/-- The set `Rat.dyadicUnitOpen` coincides with the set of rational numbers of the form
$m \cdot 2^{-p}$ ($m, p \in \mathbb{Z}$) satisfying $0 < q < 1$. -/
theorem dyadicUnitOpen_eq_setOf_exists_int_mul_two_zpow :
    dyadicUnitOpen = {q : ℚ | 0 < q ∧ q < 1 ∧ ∃ m p : ℤ, q = (m : ℚ) * (2 : ℚ) ^ (-p)} := by
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hq
    refine ⟨pos_of_mem_dyadicUnitOpen hq, lt_one_of_mem_dyadicUnitOpen hq, ?_⟩
    rcases mem_dyadicUnitOpen.mp hq with ⟨k, n, _, _, rfl⟩
    refine ⟨k, n, ?_⟩
    rw [zpow_neg, zpow_natCast, Int.cast_natCast, div_eq_mul_inv]
  · rintro ⟨hq0, hq1, m, p, rfl⟩
    have hm_q : (0 : ℚ) < (m : ℚ) := pos_of_mul_pos_left hq0 (zpow_nonneg (by norm_num) _)
    have hm_pos : 0 < m := Int.cast_pos.mp hm_q
    lift m to ℕ using hm_pos.le
    have hk_pos : 0 < m := Nat.cast_pos.mp hm_pos
    rcases le_or_gt p 0 with hp | hp
    · have hnp : 0 ≤ -p := neg_nonneg.mpr hp
      lift -p to ℕ using hnp with r hr
      rw [zpow_natCast, Int.cast_natCast] at hq1
      have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hk_pos
      have hp1 : (1 : ℚ) ≤ (2 : ℚ) ^ r := one_le_pow₀ (by norm_num)
      linarith [one_le_mul_of_one_le_of_one_le hm1 hp1]
    · lift p to ℕ using hp.le
      rw [zpow_neg, zpow_natCast, Int.cast_natCast, ← div_eq_mul_inv] at hq1 ⊢
      have hpow : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
      have hmp : (m : ℚ) < (2 : ℚ) ^ p := (div_lt_one hpow).mp hq1
      exact ⟨m, p, hk_pos, by exact_mod_cast hmp, rfl⟩

/-- The set `Rat.dyadicUnitIoc` coincides with the set of rational numbers of the form
$m \cdot 2^{-p}$ ($m, p \in \mathbb{Z}$) satisfying $0 < q \le 1$. -/
theorem dyadicUnitIoc_eq_setOf_exists_int_mul_two_zpow :
    dyadicUnitIoc = {q : ℚ | 0 < q ∧ q ≤ 1 ∧ ∃ m p : ℤ, q = (m : ℚ) * (2 : ℚ) ^ (-p)} := by
  ext q
  rw [mem_dyadicUnitIoc, dyadicUnitOpen_eq_setOf_exists_int_mul_two_zpow]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hq0, hq1, hmp⟩ | rfl)
    · exact ⟨hq0, hq1.le, hmp⟩
    · exact ⟨zero_lt_one, le_rfl, 1, 0, by simp⟩
  · rintro ⟨hq0, hq1, hmp⟩
    rcases lt_or_eq_of_le hq1 with hlt | rfl
    · exact Or.inl ⟨hq0, hlt, hmp⟩
    · exact Or.inr rfl

private lemma dyadic_toRat_one : (1 : Dyadic).toRat = 1 := by
  rw [show (1 : Dyadic) = ((1 : ℕ) : Dyadic) from rfl, Dyadic.toRat_natCast, Nat.cast_one]

/-- The set `Rat.dyadicUnitOpen` coincides with the image under `Dyadic.toRat` of the open unit
interval `Set.Ioo (0 : Dyadic) 1`. -/
theorem dyadicUnitOpen_eq_image_toRat_Ioo :
    dyadicUnitOpen = Dyadic.toRat '' Set.Ioo (0 : Dyadic) 1 := by
  ext q
  constructor
  · rintro ⟨k, n, hk, hkn, rfl⟩
    refine ⟨Dyadic.ofIntWithPrec k n, ⟨?_, ?_⟩, ?_⟩
    · rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero,
        Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
      have hk' : (0 : ℚ) < ((k : ℤ) : ℚ) := by exact_mod_cast hk
      exact mul_pos hk' (zpow_pos (by norm_num) _)
    · rw [← Dyadic.toRat_lt_toRat_iff, dyadic_toRat_one,
        Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, zpow_neg, zpow_natCast, Int.cast_natCast,
        ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact_mod_cast hkn
    · rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, zpow_neg, zpow_natCast, Int.cast_natCast,
        div_eq_mul_inv]
  · rintro ⟨d, ⟨hd0, hd1⟩, rfl⟩
    cases d with
    | zero => exact absurd hd0 (lt_irrefl 0)
    | ofOdd m p hm =>
      rw [dyadicUnitOpen_eq_setOf_exists_int_mul_two_zpow]
      refine ⟨?_, ?_, m, p, Dyadic.toRat_ofOdd_eq_mul_two_pow⟩
      · rwa [← Dyadic.toRat_zero, Dyadic.toRat_lt_toRat_iff]
      · rwa [← dyadic_toRat_one, Dyadic.toRat_lt_toRat_iff]

/-- The set `Rat.dyadicUnitIoc` coincides with the image under `Dyadic.toRat` of the half-open unit
interval `Set.Ioc (0 : Dyadic) 1`. -/
theorem dyadicUnitIoc_eq_image_toRat_Ioc :
    dyadicUnitIoc = Dyadic.toRat '' Set.Ioc (0 : Dyadic) 1 := by
  have h01 : (0 : Dyadic) < 1 := by
    rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_zero, dyadic_toRat_one]
    exact zero_lt_one
  rw [dyadicUnitIoc_def, dyadicUnitOpen_eq_image_toRat_Ioo, (Set.Ioo_union_right h01).symm,
    Set.image_union, Set.image_singleton, dyadic_toRat_one]

/-! ### Denominator Divisibility, Cyclic Dyadic Grids, and Prime-Power Denominators -/

/-- A rational $q$ belongs to `Rat.dyadicUnitOpen` if and only if $0 < q < 1$ and `q.den` divides
some power $2^n$. -/
theorem mem_dyadicUnitOpen_iff_den_dvd_two_pow {q : ℚ} :
    q ∈ dyadicUnitOpen ↔ 0 < q ∧ q < 1 ∧ ∃ n : ℕ, q.den ∣ 2 ^ n := by
  constructor
  · intro hq
    refine ⟨pos_of_mem_dyadicUnitOpen hq, lt_one_of_mem_dyadicUnitOpen hq, ?_⟩
    rcases mem_dyadicUnitOpen.mp hq with ⟨k, n, _, _, rfl⟩
    refine ⟨n, (den_dvd_iff_exists_eq_intCast_div (by positivity : 2 ^ n ≠ 0)).mpr ?_⟩
    exact ⟨k, by push_cast; rfl⟩
  · rintro ⟨hq0, hq1, n, hdvd⟩
    obtain ⟨z, hz⟩ := (den_dvd_iff_exists_eq_intCast_div (by positivity : 2 ^ n ≠ 0)).mp hdvd
    rw [Nat.cast_pow, Nat.cast_ofNat] at hz
    have hpow : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    have hz_q : (0 : ℚ) < (z : ℚ) := by
      have hdiv : 0 < (z : ℚ) / (2 : ℚ) ^ n := hz ▸ hq0
      exact (div_pos_iff_of_pos_right hpow).mp hdiv
    have hz_pos : 0 < z := Int.cast_pos.mp hz_q
    lift z to ℕ using hz_pos.le
    have hk_pos : 0 < z := Nat.cast_pos.mp hz_pos
    have hk_lt_q : (z : ℚ) < (2 : ℚ) ^ n := by
      have hdiv1 : (z : ℚ) / (2 : ℚ) ^ n < 1 := by simpa [hz] using hq1
      exact (div_lt_one hpow).mp hdiv1
    exact ⟨z, n, hk_pos, by exact_mod_cast hk_lt_q, by simpa using hz⟩

/-- A rational $q$ belongs to `Rat.dyadicUnitOpen` if and only if $0 < q < 1$ and $q$ lies in
`AddSubgroup.zmultiples ((2 ^ n : ℕ) : ℚ)⁻¹` for some $n \in \mathbb{N}$. -/
theorem mem_dyadicUnitOpen_iff_mem_zmultiples {q : ℚ} :
    q ∈ dyadicUnitOpen ↔
      0 < q ∧ q < 1 ∧ ∃ n : ℕ, q ∈ AddSubgroup.zmultiples (((2 ^ n : ℕ) : ℚ)⁻¹) := by
  rw [mem_dyadicUnitOpen_iff_den_dvd_two_pow]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun n ↦ ?_
  exact (mem_zmultiples_inv_natCast_iff (by positivity : 2 ^ n ≠ 0)).symm

/-- A rational $q$ belongs to `Rat.dyadicUnitOpen` if and only if $0 < q < 1$ and `q.den = 2 ^ m`
for some positive natural number $m$. -/
theorem mem_dyadicUnitOpen_iff_exists_den_eq_two_pow {q : ℚ} :
    q ∈ dyadicUnitOpen ↔ 0 < q ∧ q < 1 ∧ ∃ m : ℕ, 0 < m ∧ q.den = 2 ^ m := by
  rw [mem_dyadicUnitOpen_iff_den_dvd_two_pow]
  refine and_congr_right fun hq0 ↦ and_congr_right fun hq1 ↦ ⟨?_, ?_⟩
  · rintro ⟨n, hdvd⟩
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exfalso
      have hq_eq : (q.num : ℚ) = q := by
        rw [← q.mul_den_eq_num, hm, pow_zero, Nat.cast_one, mul_one]
      have hnum_pos : 0 < q.num := Int.cast_pos.mp (hq_eq.symm ▸ hq0)
      have hnum_lt : q.num < 1 := by
        have hlt_q : (q.num : ℚ) < ((1 : ℤ) : ℚ) := by
          rw [Int.cast_one, hq_eq]
          exact hq1
        exact Int.cast_lt.mp hlt_q
      omega
    · exact ⟨m, hm_pos, hm⟩
  · rintro ⟨m, _, hm⟩
    exact ⟨m, hm ▸ dvd_rfl⟩

/-- Every dyadic rational $q$ in `Rat.dyadicUnitOpen` has reduced denominator `q.den = 2 ^ m` for
some positive natural number $m$. -/
theorem exists_den_eq_two_pow_of_mem_dyadicUnitOpen {q : ℚ} (hq : q ∈ dyadicUnitOpen) :
    ∃ m : ℕ, 0 < m ∧ q.den = 2 ^ m :=
  (mem_dyadicUnitOpen_iff_exists_den_eq_two_pow.mp hq).2.2

/-- Four-way equivalence (`List.TFAE`) characterizing membership in `Rat.dyadicUnitOpen` via
dyadic fractions, $2^n$-denominator divisibility, cyclic dyadic grids, and exact positive
prime-power denominators. -/
theorem dyadicUnitOpen_tfae (q : ℚ) :
    List.TFAE
      [q ∈ dyadicUnitOpen,
       0 < q ∧ q < 1 ∧ ∃ n : ℕ, q.den ∣ 2 ^ n,
       0 < q ∧ q < 1 ∧ ∃ n : ℕ, q ∈ AddSubgroup.zmultiples (((2 ^ n : ℕ) : ℚ)⁻¹),
       0 < q ∧ q < 1 ∧ ∃ m : ℕ, 0 < m ∧ q.den = 2 ^ m] := by
  refine List.tfae_of_forall (b := q ∈ dyadicUnitOpen) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact mem_dyadicUnitOpen_iff_den_dvd_two_pow.symm
  · exact mem_dyadicUnitOpen_iff_mem_zmultiples.symm
  · exact mem_dyadicUnitOpen_iff_exists_den_eq_two_pow.symm

/-- A rational $q$ belongs to `Rat.dyadicUnitIoc` if and only if $0 < q \le 1$ and `q.den` divides
some power $2^n$. -/
theorem mem_dyadicUnitIoc_iff_den_dvd_two_pow {q : ℚ} :
    q ∈ dyadicUnitIoc ↔ 0 < q ∧ q ≤ 1 ∧ ∃ n : ℕ, q.den ∣ 2 ^ n := by
  rw [mem_dyadicUnitIoc, mem_dyadicUnitOpen_iff_den_dvd_two_pow]
  constructor
  · rintro (⟨hq0, hq1, hn⟩ | rfl)
    · exact ⟨hq0, hq1.le, hn⟩
    · exact ⟨zero_lt_one, le_rfl, 0, by simp⟩
  · rintro ⟨hq0, hq1, hn⟩
    rcases lt_or_eq_of_le hq1 with hlt | rfl
    · exact Or.inl ⟨hq0, hlt, hn⟩
    · exact Or.inr rfl

/-! ### Restricted Arithmetic Closure and Unit Complementation -/

/-- If dyadic rationals $q$ and $r$ in `Rat.dyadicUnitOpen` satisfy $q + r < 1$, then $q + r$
belongs to `Rat.dyadicUnitOpen`. -/
theorem add_mem_dyadicUnitOpen {q r : ℚ} (hq : q ∈ dyadicUnitOpen) (hr : r ∈ dyadicUnitOpen)
    (hqr : q + r < 1) :
    q + r ∈ dyadicUnitOpen := by
  rcases mem_dyadicUnitOpen_iff_den_dvd_two_pow.mp hq with ⟨hq0, _, n₁, hd₁⟩
  rcases mem_dyadicUnitOpen_iff_den_dvd_two_pow.mp hr with ⟨hr0, _, n₂, hd₂⟩
  refine mem_dyadicUnitOpen_iff_den_dvd_two_pow.mpr ⟨add_pos hq0 hr0, hqr, n₁ + n₂, ?_⟩
  exact (Rat.add_den_dvd q r).trans (pow_add 2 n₁ n₂ ▸ Nat.mul_dvd_mul hd₁ hd₂)

/-- If dyadic rationals $r$ and $q$ in `Rat.dyadicUnitOpen` satisfy $r < q$, then $q - r$ belongs
to `Rat.dyadicUnitOpen`. -/
theorem sub_mem_dyadicUnitOpen {r q : ℚ} (hr : r ∈ dyadicUnitOpen) (hq : q ∈ dyadicUnitOpen)
    (hrq : r < q) :
    q - r ∈ dyadicUnitOpen := by
  rcases mem_dyadicUnitOpen_iff_den_dvd_two_pow.mp hr with ⟨hr0, _, n₁, hd₁⟩
  rcases mem_dyadicUnitOpen_iff_den_dvd_two_pow.mp hq with ⟨_, hq1, n₂, hd₂⟩
  refine mem_dyadicUnitOpen_iff_den_dvd_two_pow.mpr
    ⟨sub_pos.mpr hrq, (sub_lt_self q hr0).trans hq1, n₂ + n₁, ?_⟩
  exact (Rat.sub_den_dvd q r).trans (pow_add 2 n₂ n₁ ▸ Nat.mul_dvd_mul hd₂ hd₁)

/-- If $r$ belongs to `Rat.dyadicUnitOpen`, then $r / 2$ belongs to `Rat.dyadicUnitOpen`. -/
theorem div_two_mem_dyadicUnitOpen {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    r / 2 ∈ dyadicUnitOpen := by
  rcases hr with ⟨k, n, hk, hkn, rfl⟩
  refine ⟨k, n + 1, hk, ?_, ?_⟩
  · calc
      k < 2 ^ n := hkn
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
  · rw [pow_succ]
    ring

/-- `Rat.dyadicUnitOpen` is closed under multiplication. -/
theorem mul_mem_dyadicUnitOpen {q r : ℚ} (hq : q ∈ dyadicUnitOpen) (hr : r ∈ dyadicUnitOpen) :
    q * r ∈ dyadicUnitOpen := by
  rcases mem_dyadicUnitOpen_iff_den_dvd_two_pow.mp hq with ⟨hq0, hq1, n₁, hd₁⟩
  rcases mem_dyadicUnitOpen_iff_den_dvd_two_pow.mp hr with ⟨hr0, hr1, n₂, hd₂⟩
  refine mem_dyadicUnitOpen_iff_den_dvd_two_pow.mpr
    ⟨mul_pos hq0 hr0, (mul_lt_of_lt_one_right hq0 hr1).trans hq1, n₁ + n₂, ?_⟩
  exact (Rat.mul_den_dvd q r).trans (pow_add 2 n₁ n₂ ▸ Nat.mul_dvd_mul hd₁ hd₂)

/-- Unit complementation preserves `Rat.dyadicUnitOpen`: if $r$ belongs to `Rat.dyadicUnitOpen`,
then $1 - r$ belongs to `Rat.dyadicUnitOpen`. -/
theorem one_sub_mem_dyadicUnitOpen {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    1 - r ∈ dyadicUnitOpen := by
  rcases mem_dyadicUnitOpen_iff_den_dvd_two_pow.mp hr with ⟨hr0, hr1, n, hdvd⟩
  refine mem_dyadicUnitOpen_iff_den_dvd_two_pow.mpr ⟨sub_pos.mpr hr1, sub_lt_self 1 hr0, n, ?_⟩
  simpa using hdvd

/-- A rational $r$ satisfies $1 - r \in$ `Rat.dyadicUnitOpen` if and only if
$r \in$ `Rat.dyadicUnitOpen`. -/
theorem one_sub_mem_dyadicUnitOpen_iff {r : ℚ} :
    1 - r ∈ dyadicUnitOpen ↔ r ∈ dyadicUnitOpen :=
  ⟨fun h ↦ by simpa using one_sub_mem_dyadicUnitOpen h, one_sub_mem_dyadicUnitOpen⟩

/-- For $r \in$ `Rat.dyadicUnitOpen`, the positive reduced numerator of $1 - r$ as a natural
number equals `r.den - r.num.toNat` (via `Rat.num_one_sub` in `TauCeti.Data.Rat.AbcTriple`). -/
theorem num_toNat_one_sub_of_mem_dyadicUnitOpen {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    (1 - r).num.toNat = r.den - r.num.toNat := by
  have hr_num_pos : 0 < r.num := Rat.num_pos.mpr (pos_of_mem_dyadicUnitOpen hr)
  have h1r_num_pos : 0 < (1 - r).num :=
    Rat.num_pos.mpr (pos_of_mem_dyadicUnitOpen (one_sub_mem_dyadicUnitOpen hr))
  have hsub := Rat.num_one_sub r
  omega

end Rat

end DyadicUnitIntervals

/-! ### Archimedean Dyadic Step Estimates and Order Density -/

section DyadicArchimedean

namespace Archimedean

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- In any Archimedean linearly ordered semifield `K`, for every `ε > 0` there exists a positive
natural number `n` such that `1 / 2 ^ n < ε`. -/
theorem exists_one_div_two_pow_lt {ε : K} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ (1 : K) / (2 : K) ^ n < ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m + 1, Nat.succ_pos m, lt_trans ?_ hm⟩
  have hlt : ((m : K) + 1) < (2 : K) ^ (m + 1) := by
    exact_mod_cast Nat.lt_two_pow_self (n := m + 1)
  exact one_div_lt_one_div_of_lt m.cast_add_one_pos hlt

end Archimedean

end DyadicArchimedean

section DyadicDensity

namespace Rat

/-- For any rational numbers $r < q$, there exists a positive integer $n$ such that
$r + 1 / 2^n < q$. -/
theorem exists_add_one_div_two_pow_lt {r q : ℚ} (hrq : r < q) :
    ∃ n : ℕ, 0 < n ∧ r + (1 : ℚ) / (2 : ℚ) ^ n < q := by
  obtain ⟨n, hn, hlt⟩ := Archimedean.exists_one_div_two_pow_lt (sub_pos.mpr hrq)
  exact ⟨n, hn, by linarith⟩

/-- Order density of `Rat.dyadicUnitOpen` in $[0, 1]$: in any Archimedean linearly ordered field
`K`, for any $0 \le a < b \le 1$ in `K`, there exists a dyadic rational $q$ in `Rat.dyadicUnitOpen`
such that $a < q < b$. -/
theorem exists_mem_dyadicUnitOpen_btwn {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {a b : K} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ q ∈ dyadicUnitOpen, a < (q : K) ∧ (q : K) < b := by
  obtain ⟨m, _, hm⟩ := Archimedean.exists_one_div_two_pow_lt (sub_pos.mpr hab)
  have hpow_pos : (0 : K) < (2 : K) ^ m := by positivity
  have hinv : (b - a)⁻¹ < ((2 ^ m : ℕ) : K) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_lt_comm₀ (sub_pos.mpr hab) hpow_pos, ← one_div]
    exact hm
  obtain ⟨z, haz, hzb⟩ := exists_div_btwn hab hinv
  rw [Nat.cast_pow, Nat.cast_ofNat] at haz hzb
  have hz_pos : 0 < z := Int.cast_pos.mp ((div_pos_iff_of_pos_right hpow_pos).mp (ha.trans_lt haz))
  lift z to ℕ using hz_pos.le
  rw [Int.cast_natCast] at haz hzb
  have hk_pos : 0 < z := Nat.cast_pos.mp hz_pos
  have hk_lt : z < 2 ^ m := by
    have hlt_K : (z : K) < ((2 ^ m : ℕ) : K) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (div_lt_one hpow_pos).mp (hzb.trans_le hb)
    exact Nat.cast_lt.mp hlt_K
  refine ⟨(z : ℚ) / (2 : ℚ) ^ m, ⟨z, m, hk_pos, hk_lt, rfl⟩, ?_, ?_⟩
  · push_cast
    exact haz
  · push_cast
    exact hzb

end Rat

end DyadicDensity

/-! ### Dyadic Exponent Sequences and Sequential Evaluation -/

section SequentialDyadicEval

namespace Rat

/-- A list $s = (n_1, \dots, n_\ell)$ of natural numbers is a dyadic exponent sequence
(`Rat.IsDyadicSeq`) if it is nonempty, consists of positive integers, and is strictly increasing
($n_1 < n_2 < \dots < n_\ell$). -/
class IsDyadicSeq (s : List ℕ) : Prop where
  /-- A dyadic exponent sequence is nonempty. -/
  ne_nil : s ≠ []
  /-- Every entry of a dyadic exponent sequence is positive. -/
  pos {n : ℕ} : n ∈ s → 0 < n
  /-- The entries of a dyadic exponent sequence are strictly increasing. -/
  pairwise_lt : s.Pairwise (· < ·)

/-- Explicit characterization of `Rat.IsDyadicSeq` as nonemptiness, entrywise positivity, and
strictly increasing order. -/
@[grind =]
lemma isDyadicSeq_iff {s : List ℕ} :
    IsDyadicSeq s ↔ s ≠ [] ∧ (∀ n ∈ s, 0 < n) ∧ s.Pairwise (· < ·) :=
  ⟨fun h ↦ ⟨h.ne_nil, fun _ hn ↦ h.pos hn, h.pairwise_lt⟩,
    fun ⟨hne, hpos, hpair⟩ ↦ ⟨hne, fun hn ↦ hpos _ hn, hpair⟩⟩

/-- Every singleton list $[n]$ of a nonzero natural number $n$ is a dyadic exponent sequence. -/
instance instIsDyadicSeqSingleton (n : ℕ) [NeZero n] : IsDyadicSeq [n] where
  ne_nil := List.cons_ne_nil n []
  pos := by
    intro m hm
    rcases List.mem_singleton.mp hm with rfl
    exact Nat.pos_of_ne_zero (NeZero.ne m)
  pairwise_lt := List.pairwise_singleton _ n

/-- Every singleton list $[n]$ with $0 < n$ satisfies `Rat.IsDyadicSeq`. -/
theorem isDyadicSeq_singleton {n : ℕ} (hn : 0 < n) :
    IsDyadicSeq [n] :=
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  inferInstance

/-- A singleton list $[n]$ satisfies `Rat.IsDyadicSeq` if and only if $0 < n$. -/
@[simp, grind =]
theorem isDyadicSeq_singleton_iff {n : ℕ} :
    IsDyadicSeq [n] ↔ 0 < n :=
  ⟨fun h ↦ h.pos List.mem_cons_self, isDyadicSeq_singleton⟩

/-- There exists a list of natural numbers satisfying `Rat.IsDyadicSeq`. -/
theorem exists_isDyadicSeq :
    ∃ s : List ℕ, IsDyadicSeq s :=
  ⟨[1], inferInstance⟩

/-- The empty list does not satisfy `Rat.IsDyadicSeq`. -/
@[simp, grind .]
theorem not_isDyadicSeq_nil :
    ¬ IsDyadicSeq [] :=
  fun h ↦ h.ne_nil rfl

/-- The non-increasing two-element list $[2, 1]$ does not satisfy `Rat.IsDyadicSeq`. -/
theorem not_isDyadicSeq_pair_two_one :
    ¬ IsDyadicSeq [2, 1] := by
  intro h
  have hp := h.pairwise_lt
  simp at hp

/-- There exists a list of natural numbers that does not satisfy `Rat.IsDyadicSeq`. -/
theorem exists_not_isDyadicSeq :
    ∃ s : List ℕ, ¬ IsDyadicSeq s :=
  ⟨[2, 1], not_isDyadicSeq_pair_two_one⟩

/-- The subtype of dyadic exponent sequences (`Rat.IsDyadicSeq`) is nontrivial. -/
instance instNontrivialSubtypeIsDyadicSeq :
    Nontrivial {s : List ℕ // IsDyadicSeq s} :=
  ⟨⟨[1], inferInstance⟩,
    ⟨[1, 3], ⟨by simp, by decide, by decide⟩⟩,
    fun h ↦ by
      have hlen := congr_arg (fun x : {s : List ℕ // IsDyadicSeq s} ↦ x.val.length) h
      simp at hlen⟩

/-- Every nonempty tail $s$ of a dyadic exponent sequence $n :: s$ satisfies `Rat.IsDyadicSeq`. -/
lemma IsDyadicSeq.of_cons {n : ℕ} {s : List ℕ} (hs_ne : s ≠ [])
    (h : IsDyadicSeq (n :: s)) :
    IsDyadicSeq s :=
  ⟨hs_ne, fun hk ↦ h.pos (List.mem_cons_of_mem n hk),
    (List.pairwise_cons.mp h.pairwise_lt).2⟩

/-- Prepending a positive natural number $n$ strictly below every entry of a dyadic exponent
sequence $s$ preserves `Rat.IsDyadicSeq`. -/
theorem IsDyadicSeq.cons {n : ℕ} {s : List ℕ} (hn : 0 < n) (hs : IsDyadicSeq s)
    (hlt : ∀ m ∈ s, n < m) :
    IsDyadicSeq (n :: s) where
  ne_nil := List.cons_ne_nil n s
  pos := by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hn
    · exact hs.pos hm'
  pairwise_lt := List.pairwise_cons.mpr ⟨hlt, hs.pairwise_lt⟩

/-- Every dyadic exponent sequence is duplicate-free (`List.Nodup`). -/
theorem IsDyadicSeq.nodup {s : List ℕ} (hs : IsDyadicSeq s) :
    s.Nodup :=
  hs.pairwise_lt.nodup

/-- Incrementing every exponent in a dyadic exponent sequence by $1$ preserves
`Rat.IsDyadicSeq`. -/
instance instIsDyadicSeqMapSucc (s : List ℕ) [hs : IsDyadicSeq s] :
    IsDyadicSeq (s.map (· + 1)) where
  ne_nil h := hs.ne_nil (List.map_eq_nil_iff.mp h)
  pos hm := by
    rcases List.mem_map.mp hm with ⟨k, _, rfl⟩
    exact Nat.succ_pos k
  pairwise_lt :=
    List.Pairwise.map (· + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1) hs.pairwise_lt

/-- Incrementing every exponent in a list satisfying `Rat.IsDyadicSeq` by $1$ yields a list
satisfying `Rat.IsDyadicSeq`. -/
theorem IsDyadicSeq.map_succ {s : List ℕ} (hs : IsDyadicSeq s) :
    IsDyadicSeq (s.map (· + 1)) :=
  have : IsDyadicSeq s := hs
  inferInstance

/-- Rational evaluation $\sum_{i=1}^\ell 1 / 2^{n_i} \in \mathbb{Q}$ of a finite list $s$ of
dyadic exponents. -/
@[expose] def dyadicSeqEval : List ℕ → ℚ
  | [] => 0
  | n :: ns => (1 : ℚ) / (2 : ℚ) ^ n + dyadicSeqEval ns

/-- Explicit pattern-matching equation for `Rat.dyadicSeqEval`. -/
lemma dyadicSeqEval_def (s : List ℕ) :
    dyadicSeqEval s =
      match s with
      | [] => 0
      | n :: ns => (1 : ℚ) / (2 : ℚ) ^ n + dyadicSeqEval ns := by
  cases s <;> rfl

/-- Evaluating `Rat.dyadicSeqEval` on `List.nil` yields $0$. -/
@[simp, grind =]
lemma dyadicSeqEval_nil :
    dyadicSeqEval [] = 0 :=
  rfl

/-- Evaluating `Rat.dyadicSeqEval` on $n :: ns$ equals $1 / 2^n$ plus `Rat.dyadicSeqEval` of
$ns$. -/
@[simp, grind =]
lemma dyadicSeqEval_cons (n : ℕ) (ns : List ℕ) :
    dyadicSeqEval (n :: ns) = (1 : ℚ) / (2 : ℚ) ^ n + dyadicSeqEval ns :=
  rfl

/-- Additivity of `Rat.dyadicSeqEval` under list concatenation: evaluating the concatenation of
$s_1$ and $s_2$ equals the sum of the evaluations of $s_1$ and $s_2$. -/
@[simp, grind =]
theorem dyadicSeqEval_append (s₁ s₂ : List ℕ) :
    dyadicSeqEval (s₁ ++ s₂) = dyadicSeqEval s₁ + dyadicSeqEval s₂ := by
  induction s₁ with
  | nil => simp
  | cons n s₁ ih =>
    rw [List.cons_append, dyadicSeqEval_cons, dyadicSeqEval_cons, ih, add_assoc]

/-- The rational evaluation `Rat.dyadicSeqEval` agrees with the sum $\sum_{i=1}^\ell 2^{-n_i}$
written via negative integer powers of $2$. -/
theorem dyadicSeqEval_eq_sum_zpow (s : List ℕ) :
    dyadicSeqEval s = (s.map fun n : ℕ ↦ (2 : ℚ) ^ (-(n : ℤ))).sum := by
  induction s with
  | nil => simp
  | cons n ns ih =>
    rw [dyadicSeqEval_cons, List.map_cons, List.sum_cons, ih, zpow_neg, zpow_natCast, one_div]

/-- Incrementing every exponent in a list $s$ by $1$ halves its evaluation under
`Rat.dyadicSeqEval`. -/
theorem dyadicSeqEval_map_succ (s : List ℕ) :
    dyadicSeqEval (s.map (· + 1)) = dyadicSeqEval s / 2 := by
  induction s with
  | nil => simp
  | cons n ns ih =>
    rw [List.map_cons, dyadicSeqEval_cons, dyadicSeqEval_cons, ih, pow_succ]
    ring

/-- For every finite list $s$ of natural numbers, `Rat.dyadicSeqEval` of $s$ is non-negative. -/
theorem dyadicSeqEval_nonneg (s : List ℕ) :
    0 ≤ dyadicSeqEval s := by
  induction s with
  | nil => exact le_rfl
  | cons n ns ih =>
    rw [dyadicSeqEval_cons]
    exact add_nonneg (by positivity) ih

/-- Geometric tail bound: if a list $s$ of natural numbers is strictly increasing and every entry
$m$ of $s$ satisfies $n < m$, then `Rat.dyadicSeqEval` of $s$ is strictly less than $1 / 2^n$. -/
theorem dyadicSeqEval_lt_one_div_two_pow {s : List ℕ} (hpair : s.Pairwise (· < ·)) {n : ℕ}
    (hgt : ∀ m ∈ s, n < m) :
    dyadicSeqEval s < (1 : ℚ) / (2 : ℚ) ^ n := by
  induction s generalizing n with
  | nil =>
    rw [dyadicSeqEval_nil]
    positivity
  | cons m ms ih =>
    rw [List.pairwise_cons] at hpair
    have hnm : n + 1 ≤ m := hgt m List.mem_cons_self
    have htail : dyadicSeqEval ms < (1 : ℚ) / (2 : ℚ) ^ m :=
      ih hpair.2 (fun k hk ↦ hpair.1 k hk)
    have hm_le : (2 : ℚ) / (2 : ℚ) ^ m ≤ (1 : ℚ) / (2 : ℚ) ^ n := by
      have hpow : (2 : ℚ) ^ (n + 1) ≤ (2 : ℚ) ^ m := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hnm
      have hdiv : (1 : ℚ) / (2 : ℚ) ^ m ≤ (1 : ℚ) / (2 : ℚ) ^ (n + 1) :=
        one_div_le_one_div_of_le (by positivity) hpow
      have h2 : (2 : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) = (1 : ℚ) / (2 : ℚ) ^ n := by
        rw [pow_succ]
        ring
      calc
        (2 : ℚ) / (2 : ℚ) ^ m = 2 * ((1 : ℚ) / (2 : ℚ) ^ m) := by ring
        _ ≤ 2 * ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) := by linarith
        _ = (1 : ℚ) / (2 : ℚ) ^ n := h2
    have h11 : (1 : ℚ) / (2 : ℚ) ^ m + (1 : ℚ) / (2 : ℚ) ^ m = (2 : ℚ) / (2 : ℚ) ^ m := by
      ring
    rw [dyadicSeqEval_cons]
    linarith

private lemma dyadicSeqEval_cons_gt_of_lt {n₁ n₂ : ℕ} {ns₁ ns₂ : List ℕ}
    (hlt : n₁ < n₂) (hs₂ : (n₂ :: ns₂).Pairwise (· < ·)) :
    dyadicSeqEval (n₂ :: ns₂) < dyadicSeqEval (n₁ :: ns₁) := by
  have hub : dyadicSeqEval (n₂ :: ns₂) < (1 : ℚ) / (2 : ℚ) ^ n₁ := by
    refine dyadicSeqEval_lt_one_div_two_pow hs₂ fun m hm ↦ ?_
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hlt
    · exact lt_trans hlt ((List.pairwise_cons.mp hs₂).1 m hm')
  rw [dyadicSeqEval_cons n₁ ns₁]
  linarith [dyadicSeqEval_nonneg ns₁]

/-- Strictly increasing exponent lists are uniquely determined by their dyadic sum
`Rat.dyadicSeqEval`. -/
theorem dyadicSeqEval_injective_of_pairwise {s₁ s₂ : List ℕ}
    (hs₁ : s₁.Pairwise (· < ·)) (hs₂ : s₂.Pairwise (· < ·))
    (heq : dyadicSeqEval s₁ = dyadicSeqEval s₂) :
    s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons m ms =>
      rw [dyadicSeqEval_nil, dyadicSeqEval_cons] at heq
      have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ m := by positivity
      linarith [dyadicSeqEval_nonneg ms]
  | cons n₁ ns₁ ih =>
    cases s₂ with
    | nil =>
      rw [dyadicSeqEval_cons, dyadicSeqEval_nil] at heq
      have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ n₁ := by positivity
      linarith [dyadicSeqEval_nonneg ns₁]
    | cons n₂ ns₂ =>
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · exact absurd heq.symm (ne_of_lt (dyadicSeqEval_cons_gt_of_lt hlt hs₂))
      · rw [dyadicSeqEval_cons, dyadicSeqEval_cons, add_right_inj] at heq
        rw [ih (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2 heq]
      · exact absurd heq (ne_of_lt (dyadicSeqEval_cons_gt_of_lt hgt hs₁))

/-- Every dyadic exponent sequence evaluates under `Rat.dyadicSeqEval` to an element of
`Rat.dyadicUnitOpen`. -/
theorem IsDyadicSeq.dyadicSeqEval_mem_dyadicUnitOpen {s : List ℕ}
    (hs : IsDyadicSeq s) :
    dyadicSeqEval s ∈ dyadicUnitOpen := by
  rcases hs with ⟨hne, hpos, hpair⟩
  induction s with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    have hn : 0 < n := hpos List.mem_cons_self
    rcases ns with _ | ⟨m, ms⟩
    · rw [dyadicSeqEval_cons, dyadicSeqEval_nil, add_zero]
      exact one_div_two_pow_mem_dyadicUnitOpen hn
    · rw [List.pairwise_cons] at hpair
      have htail_mem : dyadicSeqEval (m :: ms) ∈ dyadicUnitOpen :=
        ih (List.cons_ne_nil m ms) (fun hk ↦ hpos (List.mem_cons_of_mem n hk)) hpair.2
      have hlt1 : dyadicSeqEval (n :: m :: ms) < 1 := by
        simpa using dyadicSeqEval_lt_one_div_two_pow (List.pairwise_cons.mpr hpair)
          (n := 0) (fun k hk ↦ hpos hk)
      rw [dyadicSeqEval_cons] at hlt1 ⊢
      exact add_mem_dyadicUnitOpen (one_div_two_pow_mem_dyadicUnitOpen hn) htail_mem hlt1

end Rat

end SequentialDyadicEval

end
