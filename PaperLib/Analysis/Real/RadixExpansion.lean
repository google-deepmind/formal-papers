module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.Real.OfDigits

/-!
# Radix Expansions, Bernoulli Shifts, and the Euler–Lagrange Periodicity Theorem

This module bridges and extends `TauCeti.Analysis.Real.OfDigits` and
`Mathlib.Analysis.Real.OfDigits` with the canonical properness theory of base-`b` radix expansions
on `[0, 1)`, the conjugacy between the symbolic shift and `x ↦ Int.fract (b * x)`, the complete
characterization of dual radix expansions and `b`-adic rationals, the Euler–Lagrange
eventual-periodicity criterion for rationality, and explicit binary and arbitrary-base separation
witnesses.

## Main declarations

* `Real.IsProperDigits`, `Real.IsTerminatingDigits`, `Real.IsEventuallyPeriodicDigits`: proper,
  terminating, and eventually periodic base-`b` digit sequence predicates.
* `Real.ofDigits_eq_zero_iff`, `Real.ofDigits_eq_one_iff`, `Real.ofDigits_lt_one_iff`: boundary
  characterizations of `Real.ofDigits`.
* `Real.isProperDigits_digits`, `Real.digits_ofDigits_of_isProperDigits`,
  `Real.digits_ofDigits_eq_self_iff`, `Real.properDigitsEquivIco`: canonical bijection between
  proper base-`b` digit sequences and `Set.Ico (0 : ℝ) 1`.
* `Real.mul_ofDigits_eq_add_ofDigits_shift`, `Real.ofDigits_shift`, `Real.mul_pow_ofDigits_eq`,
  `Real.fract_pow_mul_ofDigits`, `Real.digits_add`: Bernoulli shift dynamics and fractional-part
  conjugacy.
* `Real.ofDigits_eq_ofDigits_iff`, `Real.isTerminatingDigits_digits_iff`,
  `Real.existsUnique_ofDigits_eq_iff`, `Real.natCard_ofDigits_eq_two`: complete two-representation
  theorem and `b`-adic rational preimage dichotomy.
* `Real.pow_sub_one_mul_ofDigits_of_periodic`, `Real.ofDigits_eq_div_of_periodic`,
  `Real.ofDigits_mem_range_ratCast_iff`, `Real.isEventuallyPeriodicDigits_digits_iff_rat`,
  `Real.irrational_iff_not_isEventuallyPeriodicDigits_digits`: Euler–Lagrange radix periodicity
  theorem.
* `Real.halfProperDigits`, `Real.halfImproperDigits`, `Real.thirdBinaryDigits`,
  `Real.powTwoDigits`, `Real.summable_inv_pow_two_pow_add_one`,
  `Real.ofDigits_powTwoDigits_eq_tsum`, `Real.irrational_ofDigits_powTwoDigits`,
  `Real.irrational_tsum_inv_pow_two_pow_add_one`: concrete non-vacuity and separation witnesses
  across binary and arbitrary bases `b > 1`.
-/

@[expose] public section

namespace Real

/-! ### Proper, terminating, and eventually periodic digit predicates -/

section Predicates

variable {b : ℕ}

/-- A base-`b` digit sequence `a : ℕ → Fin b` is *proper* if infinitely many digits are strictly
smaller than `b - 1`, equivalently `(a n : ℕ) + 1 < b` for arbitrarily large indices `n`. -/
def IsProperDigits (a : ℕ → Fin b) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, (a n : ℕ) + 1 < b

/-- Definitional equality for `Real.IsProperDigits`. -/
theorem isProperDigits_def (a : ℕ → Fin b) :
    IsProperDigits a = ∀ N : ℕ, ∃ n ≥ N, (a n : ℕ) + 1 < b :=
  rfl

/-- Characterization of `Real.IsProperDigits a` by infinitely many digits strictly below `b - 1`. -/
@[simp, grind =]
theorem isProperDigits_iff {a : ℕ → Fin b} :
    IsProperDigits a ↔ ∀ N : ℕ, ∃ n ≥ N, (a n : ℕ) + 1 < b :=
  Iff.rfl

/-- Negation of `IsProperDigits`: a base-`b` digit sequence is improper if and only if its digits
are eventually equal to `b - 1`. -/
theorem not_isProperDigits_iff {a : ℕ → Fin b} :
    ¬ IsProperDigits a ↔ ∃ N : ℕ, ∀ n ≥ N, (a n : ℕ) + 1 = b := by
  simp only [isProperDigits_iff, not_forall, not_exists, not_and, not_lt]
  refine exists_congr fun N ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  have hlt : (a n : ℕ) < b := (a n).isLt
  omega

/-- Properness of a digit sequence is invariant under arbitrary shifts of the index. -/
theorem isProperDigits_shift_iff {a : ℕ → Fin b} {k : ℕ} :
    IsProperDigits (fun i ↦ a (i + k)) ↔ IsProperDigits a := by
  simp only [isProperDigits_iff]
  refine ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨n, hn, hlt⟩ := h N
    exact ⟨n + k, by omega, hlt⟩
  · obtain ⟨m, hm, hlt⟩ := h (N + k)
    exact ⟨m - k, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- A base-`b` digit sequence `a : ℕ → Fin b` is *terminating* if its digits are eventually `0`. -/
def IsTerminatingDigits (a : ℕ → Fin b) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, (a n : ℕ) = 0

/-- Definitional equality for `Real.IsTerminatingDigits`. -/
theorem isTerminatingDigits_def (a : ℕ → Fin b) :
    IsTerminatingDigits a = ∃ N : ℕ, ∀ n ≥ N, (a n : ℕ) = 0 :=
  rfl

/-- Characterization of `Real.IsTerminatingDigits a` by eventual vanishing of digits. -/
@[simp, grind =]
theorem isTerminatingDigits_iff {a : ℕ → Fin b} :
    IsTerminatingDigits a ↔ ∃ N : ℕ, ∀ n ≥ N, (a n : ℕ) = 0 :=
  Iff.rfl

/-- Termination of a digit sequence is invariant under arbitrary shifts of the index. -/
theorem isTerminatingDigits_shift_iff {a : ℕ → Fin b} {k : ℕ} :
    IsTerminatingDigits (fun i ↦ a (i + k)) ↔ IsTerminatingDigits a := by
  simp only [isTerminatingDigits_iff]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + k, fun n hn ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ hN (n + k) (by omega)⟩⟩
  simpa [Nat.sub_add_cancel (show k ≤ n by omega)] using hN (n - k) (by omega)

/-- In any base `b > 1`, every terminating digit sequence is proper. -/
theorem IsTerminatingDigits.isProperDigits (hb : 1 < b) {a : ℕ → Fin b}
    (ha : IsTerminatingDigits a) : IsProperDigits a := by
  obtain ⟨N, hN⟩ := ha
  intro M
  refine ⟨max M N, le_max_left M N, ?_⟩
  rw [hN (max M N) (le_max_right M N)]
  omega

/-- A base-`b` digit sequence `a : ℕ → Fin b` is *eventually periodic* if there exist a preperiod
threshold `N` and a positive period `p > 0` such that `a (n + p) = a n` for all `n ≥ N`. -/
def IsEventuallyPeriodicDigits (a : ℕ → Fin b) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, a (n + p) = a n

/-- Definitional equality for `Real.IsEventuallyPeriodicDigits`. -/
theorem isEventuallyPeriodicDigits_def (a : ℕ → Fin b) :
    IsEventuallyPeriodicDigits a = ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, a (n + p) = a n :=
  rfl

/-- Characterization of `Real.IsEventuallyPeriodicDigits a` by a preperiod and positive period. -/
@[simp, grind =]
theorem isEventuallyPeriodicDigits_iff {a : ℕ → Fin b} :
    IsEventuallyPeriodicDigits a ↔ ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, a (n + p) = a n :=
  Iff.rfl

/-- Eventual periodicity of a digit sequence is invariant under arbitrary shifts of the index. -/
theorem isEventuallyPeriodicDigits_shift_iff {a : ℕ → Fin b} {k : ℕ} :
    IsEventuallyPeriodicDigits (fun i ↦ a (i + k)) ↔ IsEventuallyPeriodicDigits a := by
  simp only [isEventuallyPeriodicDigits_iff]
  constructor
  · rintro ⟨N, p, hp, hN⟩
    refine ⟨N + k, p, hp, fun n hn ↦ ?_⟩
    have h := hN (n - k) (by omega)
    rwa [show n - k + p + k = n + p by omega, show n - k + k = n by omega] at h
  · rintro ⟨N, p, hp, hN⟩
    exact ⟨N, p, hp, fun n hn ↦ by simpa [Nat.add_right_comm n p k] using hN (n + k) (by omega)⟩

/-- Every terminating digit sequence is eventually periodic (with period `1`). -/
theorem IsTerminatingDigits.isEventuallyPeriodicDigits {a : ℕ → Fin b}
    (ha : IsTerminatingDigits a) : IsEventuallyPeriodicDigits a := by
  obtain ⟨N, hN⟩ := ha
  exact ⟨N, 1, Nat.zero_lt_one, fun n hn ↦ Fin.ext (by rw [hN (n + 1) (by omega), hN n hn])⟩

/-- Any purely periodic digit sequence with positive period `p` is eventually periodic. -/
theorem isEventuallyPeriodicDigits_of_periodic {a : ℕ → Fin b} {p : ℕ} (hp : 0 < p)
    (ha : Function.Periodic a p) : IsEventuallyPeriodicDigits a :=
  ⟨0, p, hp, fun n _ ↦ ha n⟩

end Predicates

/-! ### Boundary characterizations and the canonical radix bijection -/

section ProperBijection

/-- A base-`b` digit sequence evaluates to `0` under `Real.ofDigits` if and only if every digit
has value `0`. -/
theorem ofDigits_eq_zero_iff {b : ℕ} {a : ℕ → Fin b} :
    ofDigits a = 0 ↔ ∀ n, (a n : ℕ) = 0 := by
  have hb0 : 0 < b := Fin.pos (a 0)
  have : NeZero b := ⟨hb0.ne'⟩
  constructor
  · intro h0 n
    have hle := sum_ofDigitsTerm_le_ofDigits a (n + 1)
    rw [h0, Finset.sum_range_succ] at hle
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, ofDigitsTerm a i :=
      Finset.sum_nonneg fun _ _ ↦ ofDigitsTerm_nonneg
    have hterm_zero : ofDigitsTerm a n = 0 := by
      linarith [ofDigitsTerm_nonneg (digits := a) (n := n)]
    simp only [ofDigitsTerm, mul_eq_zero] at hterm_zero
    have hpow_ne : (((b : ℝ) ^ (n + 1))⁻¹) ≠ 0 := by positivity
    exact Nat.cast_eq_zero.mp (hterm_zero.resolve_right hpow_ne)
  · intro h
    rw [show a = fun _ ↦ (0 : Fin b) from funext fun n ↦ Fin.ext (h n), ofDigits_const_zero]

private lemma ofDigits_lt_one_of_exists_add_one_lt {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b}
    (h : ∃ n, (a n : ℕ) + 1 < b) : ofDigits a < 1 := by
  obtain ⟨n, hn⟩ := h
  let lastSeq : ℕ → Fin b := fun _ ↦ ⟨b - 1, Nat.sub_one_lt_of_lt hb⟩
  have hlast : ofDigits lastSeq = 1 := ofDigits_const_last_eq_one' hb
  have h1 : 1 = (∑ i ∈ Finset.range n, ofDigitsTerm lastSeq i) + ofDigitsTerm lastSeq n +
      ((b : ℝ) ^ (n + 1))⁻¹ := by
    have heq := ofDigits_eq_sum_add_ofDigits lastSeq (n + 1)
    rwa [hlast, mul_one, Finset.sum_range_succ] at heq
  have hsum_le : ∑ i ∈ Finset.range n, ofDigitsTerm a i ≤
      ∑ i ∈ Finset.range n, ofDigitsTerm lastSeq i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [ofDigitsTerm, lastSeq]
    gcongr
    have hi : (a i : ℕ) < b := (a i).isLt
    exact_mod_cast (show (a i : ℕ) ≤ b - 1 by omega)
  have hterm_lt : ofDigitsTerm a n < ofDigitsTerm lastSeq n := by
    simp only [ofDigitsTerm, lastSeq]
    exact mul_lt_mul_of_pos_right
      (by exact_mod_cast (show (a n : ℕ) < b - 1 by omega)) (by positivity)
  have ha_le := ofDigits_le_sum_ofDigitsTerm_add a (n + 1)
  rw [Finset.sum_range_succ] at ha_le
  linarith

/-- In any base `b > 1`, `Real.ofDigits a = 1` if and only if every digit equals `b - 1`. -/
theorem ofDigits_eq_one_iff {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b} :
    ofDigits a = 1 ↔ ∀ n, (a n : ℕ) + 1 = b := by
  constructor
  · intro h1 n
    by_contra hne
    have hlt : (a n : ℕ) + 1 < b := by have := (a n).isLt; omega
    exact (ofDigits_lt_one_of_exists_add_one_lt hb ⟨n, hlt⟩).ne h1
  · intro h
    have ha : a = fun _ ↦ (⟨b - 1, Nat.sub_one_lt_of_lt hb⟩ : Fin b) :=
      funext fun n ↦ Fin.ext (by have := h n; dsimp; omega)
    rw [ha, ofDigits_const_last_eq_one' hb]

/-- In any base `b > 1`, `Real.ofDigits a < 1` if and only if at least one digit is strictly
smaller than `b - 1`. -/
theorem ofDigits_lt_one_iff {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b} :
    ofDigits a < 1 ↔ ∃ n, (a n : ℕ) + 1 < b := by
  refine ⟨fun hlt ↦ ?_, ofDigits_lt_one_of_exists_add_one_lt hb⟩
  by_contra hno
  push Not at hno
  have hall : ∀ n, (a n : ℕ) + 1 = b := fun n ↦ by have := (a n).isLt; have := hno n; omega
  exact hlt.ne ((ofDigits_eq_one_iff hb).mpr hall)

/-- Every proper base-`b` digit sequence (`b > 1`) evaluates to a real number in `[0, 1)`. -/
theorem IsProperDigits.ofDigits_mem_Ico {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b}
    (ha : IsProperDigits a) : ofDigits a ∈ Set.Ico 0 1 := by
  obtain ⟨n, _, hn⟩ := ha 0
  exact ⟨ofDigits_nonneg a, (ofDigits_lt_one_iff hb).mpr ⟨n, hn⟩⟩

/-- Strict lexicographic monotonicity for proper digit sequences: if `a` is proper, `a` and `a'`
agree before index `n`, and `a n < a' n`, then `ofDigits a < ofDigits a'`. -/
theorem IsProperDigits.ofDigits_lt_ofDigits_of_lt {b : ℕ} (hb : 1 < b) {a a' : ℕ → Fin b}
    (ha : IsProperDigits a) {n : ℕ} (h : ∀ i < n, a i = a' i) (hn : a n < a' n) :
    ofDigits a < ofDigits a' := by
  have hsum : ∑ i ∈ Finset.range n, ofDigitsTerm a i =
      ∑ i ∈ Finset.range n, ofDigitsTerm a' i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [ofDigitsTerm, h i (Finset.mem_range.mp hi)]
  have htail_lt : ofDigits (fun i ↦ a (i + (n + 1))) < 1 :=
    ((isProperDigits_shift_iff.mpr ha).ofDigits_mem_Ico hb).2
  have hpow_pos : 0 < ((b : ℝ) ^ (n + 1))⁻¹ := by positivity
  have hn_le : (a n : ℝ) + 1 ≤ (a' n : ℝ) := by exact_mod_cast Fin.lt_def.mp hn
  have heq₁ := ofDigits_eq_sum_add_ofDigits a (n + 1)
  have heq₂ := ofDigits_eq_sum_add_ofDigits a' (n + 1)
  rw [Finset.sum_range_succ, hsum, ofDigitsTerm] at heq₁
  rw [Finset.sum_range_succ, ofDigitsTerm] at heq₂
  have hmul₁ : ((b : ℝ) ^ (n + 1))⁻¹ * ofDigits (fun i ↦ a (i + (n + 1))) <
      ((b : ℝ) ^ (n + 1))⁻¹ := by simpa using mul_lt_mul_of_pos_left htail_lt hpow_pos
  have hmul₂ : 0 ≤ ((b : ℝ) ^ (n + 1))⁻¹ * ofDigits (fun i ↦ a' (i + (n + 1))) :=
    mul_nonneg hpow_pos.le (ofDigits_nonneg _)
  have hstep : ((a n : ℝ) + 1) * ((b : ℝ) ^ (n + 1))⁻¹ ≤
      (a' n : ℝ) * ((b : ℝ) ^ (n + 1))⁻¹ := mul_le_mul_of_nonneg_right hn_le hpow_pos.le
  linarith

/-- Two proper base-`b` digit sequences (`b > 1`) with the same `Real.ofDigits` value are equal. -/
theorem IsProperDigits.eq_of_ofDigits_eq {b : ℕ} (hb : 1 < b) {a a' : ℕ → Fin b}
    (ha : IsProperDigits a) (ha' : IsProperDigits a') (heq : ofDigits a = ofDigits a') :
    a = a' := by
  classical
  by_contra hne
  have hne' : ∃ i, a i ≠ a' i := Function.ne_iff.mp hne
  let n := Nat.find hne'
  have hmin : ∀ i < n, a i = a' i := fun i hi ↦ not_ne_iff.mp (Nat.find_min hne' hi)
  rcases lt_or_gt_of_ne (Nat.find_spec hne') with hlt | hgt
  · exact (ha.ofDigits_lt_ofDigits_of_lt hb hmin hlt).ne heq
  · exact (ha'.ofDigits_lt_ofDigits_of_lt hb (fun i hi ↦ (hmin i hi).symm) hgt).ne heq.symm

/-- For every `x ∈ [0, 1)` and base `b > 1`, the greedy digit sequence `Real.digits x b` is
proper. -/
theorem isProperDigits_digits {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ}
    (hx : x ∈ Set.Ico 0 1) : IsProperDigits (digits x b) := by
  by_contra himp
  obtain ⟨N, hN⟩ := not_isProperDigits_iff.mp himp
  have htail : ofDigits (fun i ↦ digits x b (i + N)) = 1 :=
    (ofDigits_eq_one_iff hb).mpr fun i ↦ hN (i + N) (by omega)
  have hx_eq := ofDigits_digits hb hx
  rw [ofDigits_eq_sum_add_ofDigits (digits x b) N, htail, mul_one] at hx_eq
  have hpow_ne : (b : ℝ) ^ N ≠ 0 := by positivity
  have hmul : (b : ℝ) ^ N * x = ⌊(b : ℝ) ^ N * x⌋₊ + 1 := by
    calc
      (b : ℝ) ^ N * x =
          (b : ℝ) ^ N * ((∑ i ∈ Finset.range N, ofDigitsTerm (digits x b) i) + ((b : ℝ) ^ N)⁻¹) :=
        congrArg ((b : ℝ) ^ N * ·) hx_eq.symm
      _ = ⌊(b : ℝ) ^ N * x⌋₊ + 1 := by
        rw [mul_add, ofDigits_digits_sum_eq hx N, mul_inv_cancel₀ hpow_ne]
  exact (Nat.lt_floor_add_one ((b : ℝ) ^ N * x)).ne hmul

/-- `Real.digits` is a left inverse to `Real.ofDigits` on proper base-`b` digit sequences
(`b > 1`). -/
theorem digits_ofDigits_of_isProperDigits {b : ℕ} [NeZero b] (hb : 1 < b) {a : ℕ → Fin b}
    (ha : IsProperDigits a) : digits (ofDigits a) b = a := by
  have hx : ofDigits a ∈ Set.Ico 0 1 := ha.ofDigits_mem_Ico hb
  exact (isProperDigits_digits hb hx).eq_of_ofDigits_eq hb ha (ofDigits_digits hb hx)

/-- In any base `b > 1`, `Real.digits (Real.ofDigits a) b = a` holds if and only if `a` is
proper. -/
theorem digits_ofDigits_eq_self_iff {b : ℕ} [NeZero b] (hb : 1 < b) {a : ℕ → Fin b} :
    digits (ofDigits a) b = a ↔ IsProperDigits a := by
  refine ⟨fun h ↦ ?_, digits_ofDigits_of_isProperDigits hb⟩
  rcases lt_or_eq_of_le (ofDigits_le_one a) with hlt | h1
  · exact h ▸ isProperDigits_digits hb ⟨ofDigits_nonneg a, hlt⟩
  · exfalso
    have ha0 : (a 0 : ℕ) + 1 = b := (ofDigits_eq_one_iff hb).mp h1 0
    have hd0 : (digits (1 : ℝ) b 0 : ℕ) = 0 := by simp [digits]
    rw [h1] at h
    have hcongr : (digits (1 : ℝ) b 0 : ℕ) = (a 0 : ℕ) :=
      congrArg (fun f : ℕ → Fin b ↦ (f 0 : ℕ)) h
    omega

/-- Canonical equivalence between proper base-`b` digit sequences and the half-open interval
`[0, 1)` for `b > 1`. -/
noncomputable def properDigitsEquivIco {b : ℕ} [NeZero b] (hb : 1 < b) :
    {a : ℕ → Fin b // IsProperDigits a} ≃ Set.Ico (0 : ℝ) 1 where
  toFun a := ⟨ofDigits a.val, a.property.ofDigits_mem_Ico hb⟩
  invFun x := ⟨digits x.val b, isProperDigits_digits hb x.property⟩
  left_inv a := Subtype.ext (digits_ofDigits_of_isProperDigits hb a.property)
  right_inv x := Subtype.ext (ofDigits_digits hb x.property)

/-- Definitional expansion of `Real.properDigitsEquivIco`. -/
theorem properDigitsEquivIco_def {b : ℕ} [NeZero b] (hb : 1 < b) :
    properDigitsEquivIco hb =
      { toFun := fun a ↦ ⟨ofDigits a.val, a.property.ofDigits_mem_Ico hb⟩
        invFun := fun x ↦ ⟨digits x.val b, isProperDigits_digits hb x.property⟩
        left_inv := fun a ↦ Subtype.ext (digits_ofDigits_of_isProperDigits hb a.property)
        right_inv := fun x ↦ Subtype.ext (ofDigits_digits hb x.property) } :=
  rfl

/-- Forward application of `Real.properDigitsEquivIco` evaluates to `Real.ofDigits a.1`. -/
@[simp, grind =]
theorem properDigitsEquivIco_apply {b : ℕ} [NeZero b] (hb : 1 < b)
    (a : {a : ℕ → Fin b // IsProperDigits a}) :
    (properDigitsEquivIco hb a : ℝ) = ofDigits a.val :=
  rfl

/-- Inverse application of `Real.properDigitsEquivIco` returns the greedy digits
`Real.digits x.1 b`. -/
@[simp, grind =]
theorem properDigitsEquivIco_symm_apply {b : ℕ} [NeZero b] (hb : 1 < b)
    (x : Set.Ico (0 : ℝ) 1) :
    ((properDigitsEquivIco hb).symm x : ℕ → Fin b) = digits x.val b :=
  rfl

end ProperBijection

/-! ### Bernoulli shift dynamics and fractional-part conjugacy -/

section BernoulliShift

/-- One-step radix shift identity: multiplying `Real.ofDigits a` by `b` splits off the leading
digit `a 0` and shifts the remaining digit sequence by one place. -/
theorem mul_ofDigits_eq_add_ofDigits_shift {b : ℕ} (a : ℕ → Fin b) :
    (b : ℝ) * ofDigits a = a 0 + ofDigits (fun i ↦ a (i + 1)) := by
  have hb0 : 0 < b := Fin.pos (a 0)
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have h := ofDigits_eq_sum_add_ofDigits a 1
  rw [Finset.sum_range_one, ofDigitsTerm, pow_one] at h
  calc
    (b : ℝ) * ofDigits a =
        (b : ℝ) * ((a 0 : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * ofDigits (fun i ↦ a (i + 1))) := by
      rw [← h]
    _ = a 0 + ofDigits (fun i ↦ a (i + 1)) := by
      rw [mul_add, mul_left_comm (b : ℝ) (a 0 : ℝ) (b : ℝ)⁻¹, mul_inv_cancel₀ hb_ne, mul_one,
        ← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul]

/-- Value of the one-step shifted digit sequence in terms of `Real.ofDigits a` and `a 0`. -/
theorem ofDigits_shift {b : ℕ} (a : ℕ → Fin b) :
    ofDigits (fun i ↦ a (i + 1)) = (b : ℝ) * ofDigits a - a 0 := by
  linarith [mul_ofDigits_eq_add_ofDigits_shift a]

/-- Iterated `k`-step radix shift identity: multiplying `Real.ofDigits a` by `b ^ k` separates the
big-endian integer value of the first `k` digits from `Real.ofDigits` of the `k`-shifted tail. -/
theorem mul_pow_ofDigits_eq {b : ℕ} (a : ℕ → Fin b) (k : ℕ) :
    (b : ℝ) ^ k * ofDigits a =
      (∑ i ∈ Finset.range k, (a i : ℝ) * (b : ℝ) ^ (k - 1 - i)) +
        ofDigits (fun i ↦ a (i + k)) := by
  have hb0 : 0 < b := Fin.pos (a 0)
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  rw [ofDigits_eq_sum_add_ofDigits a k, mul_add, Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero k hb_ne), one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hexp : (k - 1 - i) + (i + 1) = k := by omega
  calc
    (b : ℝ) ^ k * ofDigitsTerm a i =
        (a i : ℝ) * (((b : ℝ) ^ (k - 1 - i) * (b : ℝ) ^ (i + 1)) * ((b : ℝ) ^ (i + 1))⁻¹) := by
      rw [ofDigitsTerm, ← pow_add, hexp]
      ring
    _ = (a i : ℝ) * (b : ℝ) ^ (k - 1 - i) := by
      rw [mul_assoc ((b : ℝ) ^ (k - 1 - i)), mul_inv_cancel₀ (pow_ne_zero _ hb_ne), mul_one]

/-- For a proper base-`b` digit sequence (`b > 1`), the fractional part of `b ^ k * ofDigits a` is
the `Real.ofDigits` value of the `k`-shifted sequence. -/
theorem fract_pow_mul_ofDigits {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b} (ha : IsProperDigits a)
    (k : ℕ) :
    Int.fract ((b : ℝ) ^ k * ofDigits a) = ofDigits (fun i ↦ a (i + k)) := by
  have hmem : ofDigits (fun i ↦ a (i + k)) ∈ Set.Ico 0 1 :=
    (isProperDigits_shift_iff.mpr ha).ofDigits_mem_Ico hb
  let m : ℤ := ∑ i ∈ Finset.range k, (a i : ℤ) * (b : ℤ) ^ (k - 1 - i)
  have hm : (m : ℝ) = ∑ i ∈ Finset.range k, (a i : ℝ) * (b : ℝ) ^ (k - 1 - i) := by
    dsimp [m]; push_cast; rfl
  rw [mul_pow_ofDigits_eq a k, ← hm, add_comm, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨hmem.1, hmem.2⟩]

/-- Fractional-part conjugacy for the one-step Bernoulli shift on proper digit sequences. -/
theorem fract_mul_ofDigits {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b} (ha : IsProperDigits a) :
    Int.fract ((b : ℝ) * ofDigits a) = ofDigits (fun i ↦ a (i + 1)) := by
  simpa using fract_pow_mul_ofDigits hb ha 1

/-- Conjugacy between index shift on `Real.digits x b` and iteration of `x ↦ Int.fract (b ^ k * x)`
for `x ∈ [0, 1)` and `b > 1`. -/
theorem digits_add {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n k : ℕ) :
    digits x b (n + k) = digits (Int.fract ((b : ℝ) ^ k * x)) b n := by
  have ha : IsProperDigits (digits x b) := isProperDigits_digits hb hx
  have ha_shift : IsProperDigits (fun i ↦ digits x b (i + k)) := isProperDigits_shift_iff.mpr ha
  have hfract : Int.fract ((b : ℝ) ^ k * x) = ofDigits (fun i ↦ digits x b (i + k)) := by
    conv_lhs => rw [← ofDigits_digits hb hx]
    exact fract_pow_mul_ofDigits hb ha k
  rw [hfract, digits_ofDigits_of_isProperDigits hb ha_shift]

end BernoulliShift

/-! ### Complete two-representation theorem and `b`-adic rational dichotomy -/

section RadixAmbiguity

private lemma ofDigits_eq_ofDigits_of_split {b : ℕ} (hb : 1 < b) {a a' : ℕ → Fin b} {n : ℕ}
    (hpre : ∀ i < n, a i = a' i) (hn : (a' n : ℕ) = (a n : ℕ) + 1)
    (ha : ∀ i > n, (a i : ℕ) + 1 = b) (ha' : ∀ i > n, (a' i : ℕ) = 0) :
    ofDigits a = ofDigits a' := by
  have hsum : ∑ i ∈ Finset.range n, ofDigitsTerm a i =
      ∑ i ∈ Finset.range n, ofDigitsTerm a' i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [ofDigitsTerm, hpre i (Finset.mem_range.mp hi)]
  have htail_a : ofDigits (fun i ↦ a (i + (n + 1))) = 1 :=
    (ofDigits_eq_one_iff hb).mpr fun i ↦ ha (i + (n + 1)) (by omega)
  have htail_a' : ofDigits (fun i ↦ a' (i + (n + 1))) = 0 :=
    ofDigits_eq_zero_iff.mpr fun i ↦ ha' (i + (n + 1)) (by omega)
  rw [ofDigits_eq_sum_add_ofDigits a (n + 1), ofDigits_eq_sum_add_ofDigits a' (n + 1),
    Finset.sum_range_succ, Finset.sum_range_succ, hsum, htail_a, htail_a', ofDigitsTerm,
    ofDigitsTerm, hn]
  push_cast
  ring

private lemma split_of_ofDigits_eq_of_lt {b : ℕ} (hb : 1 < b) {a a' : ℕ → Fin b} {n : ℕ}
    (heq : ofDigits a = ofDigits a') (hpre : ∀ i < n, a i = a' i) (hlt : a n < a' n) :
    (a' n : ℕ) = (a n : ℕ) + 1 ∧ (∀ i > n, (a i : ℕ) + 1 = b) ∧
      (∀ i > n, (a' i : ℕ) = 0) := by
  have hn_succ : (a' n : ℕ) = (a n : ℕ) + 1 := by
    by_contra hne
    have hlt2 : (a n : ℕ) + 1 < (a' n : ℕ) := by have := Fin.lt_def.mp hlt; omega
    exact (ofDigits_lt_ofDigits_of_add_one_lt (fun i hi ↦ (hpre i hi).le) hlt2).ne heq
  have hsum : ∑ i ∈ Finset.range n, ofDigitsTerm a i =
      ∑ i ∈ Finset.range n, ofDigitsTerm a' i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [ofDigitsTerm, hpre i (Finset.mem_range.mp hi)]
  have heq' := heq
  rw [ofDigits_eq_sum_add_ofDigits a (n + 1), ofDigits_eq_sum_add_ofDigits a' (n + 1),
    Finset.sum_range_succ, Finset.sum_range_succ, hsum, ofDigitsTerm, ofDigitsTerm,
    hn_succ] at heq'
  push_cast at heq'
  have hpow_ne : (((b : ℝ) ^ (n + 1))⁻¹) ≠ 0 := by positivity
  have hrel : ofDigits (fun i ↦ a (i + (n + 1))) =
      1 + ofDigits (fun i ↦ a' (i + (n + 1))) := by
    have hmul : ((b : ℝ) ^ (n + 1))⁻¹ *
        (ofDigits (fun i ↦ a (i + (n + 1))) - (1 + ofDigits (fun i ↦ a' (i + (n + 1))))) = 0 := by
      linarith
    linarith [ (mul_eq_zero.mp hmul).resolve_left hpow_ne ]
  have ha_le : ofDigits (fun i ↦ a (i + (n + 1))) ≤ 1 := ofDigits_le_one _
  have ha'_nonneg : 0 ≤ ofDigits (fun i ↦ a' (i + (n + 1))) := ofDigits_nonneg _
  have hall_a := (ofDigits_eq_one_iff hb (a := fun i ↦ a (i + (n + 1)))).mp (by linarith)
  have hall_a' := (ofDigits_eq_zero_iff (a := fun i ↦ a' (i + (n + 1)))).mp (by linarith)
  refine ⟨hn_succ, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simpa [show i - (n + 1) + (n + 1) = i by omega] using hall_a (i - (n + 1))
  · simpa [show i - (n + 1) + (n + 1) = i by omega] using hall_a' (i - (n + 1))

/-- **Two-representation theorem for base-`b` radix expansions (`b > 1`)**: two digit sequences
have equal `Real.ofDigits` value if and only if they are identical or agree up to some index `n`,
differ by `1` at `n`, and continue with all `(b - 1)`s in the smaller-digit sequence and all `0`s
in the larger-digit sequence. -/
theorem ofDigits_eq_ofDigits_iff {b : ℕ} (hb : 1 < b) {a a' : ℕ → Fin b} :
    ofDigits a = ofDigits a' ↔
      a = a' ∨ ∃ n : ℕ, (∀ i < n, a i = a' i) ∧
        (((a' n : ℕ) = (a n : ℕ) + 1 ∧ (∀ i > n, (a i : ℕ) + 1 = b) ∧
            (∀ i > n, (a' i : ℕ) = 0)) ∨
          ((a n : ℕ) = (a' n : ℕ) + 1 ∧ (∀ i > n, (a' i : ℕ) + 1 = b) ∧
            (∀ i > n, (a i : ℕ) = 0))) := by
  constructor
  · intro heq
    by_cases hfn : a = a'
    · exact Or.inl hfn
    · classical
      right
      have hne : ∃ i, a i ≠ a' i := Function.ne_iff.mp hfn
      let n := Nat.find hne
      have hpre : ∀ i < n, a i = a' i := fun i hi ↦ not_ne_iff.mp (Nat.find_min hne hi)
      rcases lt_or_gt_of_ne (Nat.find_spec hne) with hlt | hgt
      · exact ⟨n, hpre, Or.inl (split_of_ofDigits_eq_of_lt hb heq hpre hlt)⟩
      · exact ⟨n, hpre, Or.inr (split_of_ofDigits_eq_of_lt hb heq.symm
          (fun i hi ↦ (hpre i hi).symm) hgt)⟩
  · rintro (rfl | ⟨n, hpre, ⟨hn, ha, ha'⟩ | ⟨hn, ha', ha⟩⟩)
    · rfl
    · exact ofDigits_eq_ofDigits_of_split hb hpre hn ha ha'
    · exact (ofDigits_eq_ofDigits_of_split hb (fun i hi ↦ (hpre i hi).symm) hn ha' ha).symm

/-- For `x ∈ [0, 1)` and `b > 1`, `Real.digits x b` terminates if and only if `x` is a `b`-adic
rational `m / b ^ N` with `m, N : ℕ`. -/
theorem isTerminatingDigits_digits_iff {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ}
    (hx : x ∈ Set.Ico 0 1) :
    IsTerminatingDigits (digits x b) ↔ ∃ m N : ℕ, x = m / (b : ℝ) ^ N := by
  constructor
  · rintro ⟨N, hN⟩
    have htail : ofDigits (fun i ↦ digits x b (i + N)) = 0 :=
      ofDigits_eq_zero_iff.mpr fun i ↦ hN (i + N) (by omega)
    have hx_eq := ofDigits_digits hb hx
    rw [ofDigits_eq_sum_add_ofDigits (digits x b) N, htail, mul_zero, add_zero] at hx_eq
    have hpow_ne : (b : ℝ) ^ N ≠ 0 := by positivity
    refine ⟨⌊(b : ℝ) ^ N * x⌋₊, N, ?_⟩
    rw [eq_div_iff hpow_ne, mul_comm, ← ofDigits_digits_sum_eq hx N, hx_eq]
  · rintro ⟨m, N, rfl⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hb_ne : (b : ℝ) ≠ 0 := mod_cast NeZero.ne b
    have hmul : ((m : ℝ) / (b : ℝ) ^ N) * (b : ℝ) ^ (n + 1) =
        ((m * b ^ (n - N + 1) : ℕ) : ℝ) := by
      have hexp : n + 1 = N + (n - N + 1) := by omega
      rw [hexp, pow_add, div_mul_eq_mul_div, mul_left_comm,
        mul_div_cancel_left₀ _ (pow_ne_zero N hb_ne)]
      push_cast
      ring
    simp only [digits, hmul, Nat.floor_natCast, Fin.val_ofNat]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) m)

private lemma exists_dual_expansion_of_terminating {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) (hterm : IsTerminatingDigits (digits x b)) :
    ∃ a₁ : ℕ → Fin b, a₁ ≠ digits x b ∧
      ∀ a : ℕ → Fin b, ofDigits a = x ↔ a = digits x b ∨ a = a₁ := by
  classical
  have hxIco : x ∈ Set.Ico 0 1 := ⟨hx.1.le, hx.2⟩
  have hprop : IsProperDigits (digits x b) := isProperDigits_digits hb hxIco
  have hdig : ofDigits (digits x b) = x := ofDigits_digits hb hxIco
  obtain ⟨N, hN⟩ := hterm
  have hex_nz : ∃ i, (digits x b i : ℕ) ≠ 0 := by
    by_contra hall
    push Not at hall
    linarith [hx.1, hdig ▸ ofDigits_eq_zero_iff.mpr hall]
  let S : Finset ℕ := (Finset.range N).filter fun i ↦ (digits x b i : ℕ) ≠ 0
  have hS_nonempty : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex_nz
    have hiN : i < N := by by_contra hge; exact hi (hN i (by omega))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, hi⟩⟩
  let n : ℕ := S.max' hS_nonempty
  have hn_nz : (digits x b n : ℕ) ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_nonempty)).2
  have hn_zero_after : ∀ i > n, (digits x b i : ℕ) = 0 := fun i hi ↦ by
    by_cases hiN : i < N
    · by_contra hiz
      have hle : i ≤ n := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, hiz⟩)
      omega
    · exact hN i (by omega)
  let a₁ : ℕ → Fin b := fun i ↦
    if i < n then digits x b i
    else if i = n then ⟨(digits x b n : ℕ) - 1, by have := (digits x b n).isLt; omega⟩
    else ⟨b - 1, Nat.sub_one_lt_of_lt hb⟩
  have ha₁_lt {i : ℕ} (hi : i < n) : a₁ i = digits x b i := by simp [a₁, hi]
  have ha₁_eq : (a₁ n : ℕ) = (digits x b n : ℕ) - 1 := by simp [a₁]
  have ha₁_gt {i : ℕ} (hi : n < i) : (a₁ i : ℕ) = b - 1 := by
    simp [a₁, show ¬ i < n by omega, show i ≠ n by omega]
  have ha₁_ofDigits : ofDigits a₁ = x := by
    rw [← hdig]
    exact ofDigits_eq_ofDigits_of_split hb (fun _ hi ↦ ha₁_lt hi) (by omega)
      (fun i hi ↦ by have := ha₁_gt hi; omega) hn_zero_after
  have ha₁_ne : a₁ ≠ digits x b := fun h ↦ by
    have hcongr : (a₁ n : ℕ) = (digits x b n : ℕ) := congrArg (fun f : ℕ → Fin b ↦ (f n : ℕ)) h
    omega
  refine ⟨a₁, ha₁_ne, fun a ↦ ⟨fun ha_eq ↦ ?_, ?_⟩⟩
  · rw [← hdig, ofDigits_eq_ofDigits_iff hb] at ha_eq
    rcases ha_eq with rfl | ⟨m, hpre, ⟨hm_eq, ha_m, hdig_m⟩ | ⟨_, hdig_m, _⟩⟩
    · exact Or.inl rfl
    · right
      have hmn : m = n := by
        have hle1 : m ≤ n := by by_contra hgt; have := hn_zero_after m (by omega); omega
        have hle2 : n ≤ m := by by_contra hgt; exact hn_nz (hdig_m n (by omega))
        omega
      rw [hmn] at hpre hm_eq ha_m
      funext i
      rcases lt_trichotomy i n with hlt | rfl | hgt
      · exact (hpre i hlt).trans (ha₁_lt hlt).symm
      · exact Fin.ext (by omega)
      · exact Fin.ext (by have := ha_m i hgt; have := ha₁_gt hgt; omega)
    · exfalso
      obtain ⟨k, hk_ge, hk_lt⟩ := hprop (m + 1)
      have := hdig_m k (by omega)
      omega
  · rintro (rfl | rfl)
    · exact hdig
    · exact ha₁_ofDigits

/-- On the open interval `(0, 1)` in base `b > 1`, a real number has a unique base-`b` digit
representation if and only if it is not a `b`-adic rational `m / b ^ N`. -/
theorem existsUnique_ofDigits_eq_iff {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (∃! a : ℕ → Fin b, ofDigits a = x) ↔ ¬ ∃ m N : ℕ, x = m / (b : ℝ) ^ N := by
  have : NeZero b := ⟨by omega⟩
  have hxIco : x ∈ Set.Ico 0 1 := ⟨hx.1.le, hx.2⟩
  rw [← isTerminatingDigits_digits_iff hb hxIco]
  constructor
  · intro ⟨a, _, ha_uniq⟩ hterm
    obtain ⟨a₁, ha₁_ne, ha₁_iff⟩ := exists_dual_expansion_of_terminating hb hx hterm
    have h0 : digits x b = a := ha_uniq (digits x b) ((ha₁_iff (digits x b)).mpr (Or.inl rfl))
    have h1 : a₁ = a := ha_uniq a₁ ((ha₁_iff a₁).mpr (Or.inr rfl))
    exact ha₁_ne (h1.trans h0.symm)
  · intro hnot
    refine ⟨digits x b, ofDigits_digits hb hxIco, fun a ha_eq ↦ ?_⟩
    rw [← ofDigits_digits hb hxIco, ofDigits_eq_ofDigits_iff hb] at ha_eq
    rcases ha_eq with rfl | ⟨n, _, ⟨_, _, hzero⟩ | ⟨_, hfull, _⟩⟩
    · rfl
    · exact absurd ⟨n + 1, fun i hi ↦ hzero i (by omega)⟩ hnot
    · obtain ⟨k, hk_ge, hk_lt⟩ := isProperDigits_digits hb hxIco (n + 1)
      have := hfull k (by omega)
      omega

/-- Every `b`-adic rational `x ∈ (0, 1)` (`b > 1`) has exactly `2` base-`b` digit expansions. -/
theorem natCard_ofDigits_eq_two {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (h : ∃ m N : ℕ, x = m / (b : ℝ) ^ N) :
    Nat.card {a : ℕ → Fin b // ofDigits a = x} = 2 := by
  have : NeZero b := ⟨by omega⟩
  have hxIco : x ∈ Set.Ico 0 1 := ⟨hx.1.le, hx.2⟩
  have hterm : IsTerminatingDigits (digits x b) :=
    (isTerminatingDigits_digits_iff hb hxIco).mpr h
  obtain ⟨a₁, ha₁_ne, ha₁_iff⟩ := exists_dual_expansion_of_terminating hb hx hterm
  have ha₀ : ofDigits (digits x b) = x := (ha₁_iff (digits x b)).mpr (Or.inl rfl)
  have ha₁ : ofDigits a₁ = x := (ha₁_iff a₁).mpr (Or.inr rfl)
  let f : Bool → {a : ℕ → Fin b // ofDigits a = x} :=
    fun c ↦ if c then ⟨a₁, ha₁⟩ else ⟨digits x b, ha₀⟩
  have hf : Function.Bijective f := by
    refine ⟨fun c₁ c₂ hc ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · cases c₁ <;> cases c₂ <;>
        simp only [f, Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at hc ⊢
      · exact absurd hc.symm ha₁_ne
      · exact absurd hc ha₁_ne
    · rcases (ha₁_iff a).mp ha with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  simpa using (Nat.card_congr (Equiv.ofBijective f hf)).symm

end RadixAmbiguity

/-! ### Euler–Lagrange radix periodicity theorem -/

section Periodicity

/-- Pure-periodic geometric identity: if `a : ℕ → Fin b` has period `p`, then
`(b ^ p - 1) * ofDigits a` equals the big-endian polynomial sum of its first `p` digits. -/
theorem pow_sub_one_mul_ofDigits_of_periodic {b : ℕ} {a : ℕ → Fin b} {p : ℕ}
    (ha : Function.Periodic a p) :
    ((b : ℝ) ^ p - 1) * ofDigits a =
      ∑ i ∈ Finset.range p, (a i : ℝ) * (b : ℝ) ^ (p - 1 - i) := by
  have hshift : (fun i ↦ a (i + p)) = a := funext fun i ↦ ha i
  have h := mul_pow_ofDigits_eq a p
  rw [hshift] at h
  linarith

/-- Explicit rational quotient formula for `Real.ofDigits a` when `a : ℕ → Fin b` (`b > 1`) is
periodic with positive period `p > 0`. -/
theorem ofDigits_eq_div_of_periodic {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b} {p : ℕ} (hp : 0 < p)
    (ha : Function.Periodic a p) :
    ofDigits a = (∑ i ∈ Finset.range p, (a i : ℝ) * (b : ℝ) ^ (p - 1 - i)) / ((b : ℝ) ^ p - 1) := by
  have hgt : (1 : ℝ) < (b : ℝ) ^ p := one_lt_pow₀ (by exact_mod_cast hb) hp.ne'
  have hne : (b : ℝ) ^ p - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
  rw [eq_div_iff hne, mul_comm, pow_sub_one_mul_ofDigits_of_periodic ha]

/-- **Euler–Lagrange radix periodicity theorem** (`Real.ofDigits` form): in any base `b > 1`,
`Real.ofDigits a` is rational if and only if `a` is eventually periodic. -/
theorem ofDigits_mem_range_ratCast_iff {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b} :
    (∃ q : ℚ, (q : ℝ) = ofDigits a) ↔ IsEventuallyPeriodicDigits a := by
  constructor
  · rintro ⟨q, hq⟩
    by_cases ha : IsProperDigits a
    · have hq_nonneg : 0 ≤ q := by exact_mod_cast hq ▸ ofDigits_nonneg a
      let m : ℕ := q.num.toNat
      let d : ℕ := q.den
      have hd : 0 < d := q.pos
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hq_eq : ofDigits a = (m : ℝ) / (d : ℝ) := by
        rw [← hq, Rat.cast_def]
        have hnum : (q.num : ℝ) = (m : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq_nonneg)).symm
        rw [hnum]
      have hfract_mod : ∀ k : ℕ, Int.fract ((b : ℝ) ^ k * ofDigits a) =
          (((b ^ k * m) % d : ℕ) : ℝ) / (d : ℝ) := fun k ↦ by
        have hdiv : ((b ^ k * m : ℕ) : ℝ) / (d : ℝ) =
            (((b ^ k * m) / d : ℕ) : ℝ) + (((b ^ k * m) % d : ℕ) : ℝ) / (d : ℝ) := by
          have hnat : ((b ^ k * m : ℕ) : ℝ) =
              (d : ℝ) * (((b ^ k * m) / d : ℕ) : ℝ) + (((b ^ k * m) % d : ℕ) : ℝ) := by
            exact_mod_cast (Nat.div_add_mod (b ^ k * m) d).symm
          rw [hnat, add_div, mul_div_cancel_left₀ _ hd_ne]
        have hmul : (b : ℝ) ^ k * ofDigits a = ((b ^ k * m : ℕ) : ℝ) / (d : ℝ) := by
          rw [hq_eq, ← mul_div_assoc]; push_cast; rfl
        have hrem_nonneg : 0 ≤ (((b ^ k * m) % d : ℕ) : ℝ) / (d : ℝ) := by positivity
        have hrem_lt : (((b ^ k * m) % d : ℕ) : ℝ) / (d : ℝ) < 1 :=
          (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt _ hd)
        rw [hmul, hdiv, add_comm, ← Int.cast_natCast ((b ^ k * m) / d), Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨hrem_nonneg, hrem_lt⟩]
      let f : ℕ → Fin d := fun k ↦ ⟨(b ^ k * m) % d, Nat.mod_lt _ hd⟩
      obtain ⟨k₁, k₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
      have hmod_pair : ∃ N p : ℕ, 0 < p ∧ (b ^ (N + p) * m) % d = (b ^ N * m) % d := by
        have hval : (b ^ k₁ * m) % d = (b ^ k₂ * m) % d := congrArg Fin.val hfeq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨k₁, k₂ - k₁, by omega, by rw [Nat.add_sub_cancel' hlt.le, hval]⟩
        · exact ⟨k₂, k₁ - k₂, by omega, by rw [Nat.add_sub_cancel' hgt.le, hval]⟩
      obtain ⟨N, p, hp, hNP⟩ := hmod_pair
      refine ⟨N, p, hp, fun n hn ↦ ?_⟩
      have hmod_n : (b ^ (n + p) * m) % d = (b ^ n * m) % d := by
        calc
          (b ^ (n + p) * m) % d = (b ^ (n - N) * (b ^ (N + p) * m)) % d := by
            congr 1; rw [← mul_assoc, ← pow_add, show n - N + (N + p) = n + p by omega]
          _ = (b ^ (n - N) * (b ^ N * m)) % d := by rw [Nat.mul_mod, hNP, ← Nat.mul_mod]
          _ = (b ^ n * m) % d := by
            congr 1; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
      have hof_eq : ofDigits (fun i ↦ a (i + (n + p))) = ofDigits (fun i ↦ a (i + n)) := by
        rw [← fract_pow_mul_ofDigits hb ha (n + p), ← fract_pow_mul_ofDigits hb ha n,
          hfract_mod, hfract_mod, hmod_n]
      have hseq_eq : (fun i ↦ a (i + (n + p))) = (fun i ↦ a (i + n)) :=
        (isProperDigits_shift_iff.mpr ha).eq_of_ofDigits_eq hb
          (isProperDigits_shift_iff.mpr ha) hof_eq
      simpa using congrFun hseq_eq 0
    · obtain ⟨N, hN⟩ := not_isProperDigits_iff.mp ha
      refine ⟨N, 1, Nat.zero_lt_one, fun n hn ↦ Fin.ext ?_⟩
      have := hN (n + 1) (by omega)
      have := hN n hn
      omega
  · rintro ⟨N, p, hp, hN⟩
    let a' : ℕ → Fin b := fun i ↦ a (i + N)
    have ha' : Function.Periodic a' p := fun i ↦ by
      dsimp [a']; rw [Nat.add_right_comm i p N]; exact hN (i + N) (by omega)
    let q' : ℚ :=
      (∑ i ∈ Finset.range p, (a' i : ℚ) * (b : ℚ) ^ (p - 1 - i)) / ((b : ℚ) ^ p - 1)
    let q : ℚ :=
      (∑ i ∈ Finset.range N, (a i : ℚ) * ((b : ℚ) ^ (i + 1))⁻¹) + ((b : ℚ) ^ N)⁻¹ * q'
    refine ⟨q, ?_⟩
    rw [ofDigits_eq_sum_add_ofDigits a N, ofDigits_eq_div_of_periodic hb hp ha']
    dsimp [q, q', ofDigitsTerm]
    push_cast
    rfl

/-- **Euler–Lagrange radix periodicity theorem** (`Real.digits` form): for `x ∈ [0, 1)` and base
`b > 1`, `Real.digits x b` is eventually periodic if and only if `x` is rational. -/
theorem isEventuallyPeriodicDigits_digits_iff_rat {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ}
    (hx : x ∈ Set.Ico 0 1) :
    IsEventuallyPeriodicDigits (digits x b) ↔ ∃ q : ℚ, (q : ℝ) = x := by
  rw [← ofDigits_mem_range_ratCast_iff hb, ofDigits_digits hb hx]

/-- For `x ∈ [0, 1)` and base `b > 1`, `x` is irrational if and only if its greedy base-`b` digit
sequence `Real.digits x b` is not eventually periodic. -/
theorem irrational_iff_not_isEventuallyPeriodicDigits_digits {b : ℕ} [NeZero b] (hb : 1 < b)
    {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    Irrational x ↔ ¬ IsEventuallyPeriodicDigits (digits x b) := by
  rw [Irrational, Set.mem_range, isEventuallyPeriodicDigits_digits_iff_rat hb hx]

end Periodicity

/-! ### Concrete non-vacuity and separation witnesses -/

section Witnesses

/-- Canonical proper terminating binary expansion `(1, 0, 0, …)` of `1 / 2 : ℝ`. -/
def halfProperDigits (n : ℕ) : Fin 2 :=
  if n = 0 then 1 else 0

/-- Definitional expansion of `Real.halfProperDigits`. -/
theorem halfProperDigits_def :
    halfProperDigits = fun n : ℕ ↦ if n = 0 then (1 : Fin 2) else 0 :=
  rfl

/-- Pointwise formula for `Real.halfProperDigits`. -/
@[simp, grind =]
theorem halfProperDigits_apply (n : ℕ) :
    halfProperDigits n = if n = 0 then (1 : Fin 2) else 0 :=
  rfl

/-- Improper repeating binary expansion `(0, 1, 1, …)` of `1 / 2 : ℝ`. -/
def halfImproperDigits (n : ℕ) : Fin 2 :=
  if n = 0 then 0 else 1

/-- Definitional expansion of `Real.halfImproperDigits`. -/
theorem halfImproperDigits_def :
    halfImproperDigits = fun n : ℕ ↦ if n = 0 then (0 : Fin 2) else 1 :=
  rfl

/-- Pointwise formula for `Real.halfImproperDigits`. -/
@[simp, grind =]
theorem halfImproperDigits_apply (n : ℕ) :
    halfImproperDigits n = if n = 0 then (0 : Fin 2) else 1 :=
  rfl

/-- `halfProperDigits` is a terminating binary digit sequence. -/
theorem isTerminatingDigits_halfProperDigits : IsTerminatingDigits halfProperDigits :=
  ⟨1, fun n hn ↦ by simp [halfProperDigits, show n ≠ 0 by omega]⟩

/-- `halfProperDigits` is a proper binary digit sequence. -/
theorem isProperDigits_halfProperDigits : IsProperDigits halfProperDigits :=
  isTerminatingDigits_halfProperDigits.isProperDigits one_lt_two

/-- `halfImproperDigits` is improper, separating proper and improper expansions of `1 / 2`. -/
theorem not_isProperDigits_halfImproperDigits : ¬ IsProperDigits halfImproperDigits :=
  not_isProperDigits_iff.mpr ⟨1, fun n hn ↦ by simp [halfImproperDigits, show n ≠ 0 by omega]⟩

/-- `halfProperDigits = (1, 0, 0, …)` evaluates to `1 / 2`. -/
theorem ofDigits_halfProperDigits : ofDigits halfProperDigits = 1 / 2 := by
  have h := mul_ofDigits_eq_add_ofDigits_shift halfProperDigits
  have hshift : (fun i ↦ halfProperDigits (i + 1)) = fun _ ↦ (0 : Fin 2) := by
    ext i; simp [halfProperDigits]
  rw [hshift, ofDigits_const_zero] at h
  simp only [Nat.cast_ofNat, halfProperDigits_apply, ↓reduceIte, Fin.val_one, Nat.cast_one,
    add_zero] at h
  linarith

/-- `halfImproperDigits = (0, 1, 1, …)` also evaluates to `1 / 2`. -/
theorem ofDigits_halfImproperDigits : ofDigits halfImproperDigits = 1 / 2 := by
  have h := mul_ofDigits_eq_add_ofDigits_shift halfImproperDigits
  have hshift : (fun i ↦ halfImproperDigits (i + 1)) = fun _ ↦ (1 : Fin 2) := by
    ext i; simp [halfImproperDigits]
  have hone : ofDigits (fun _ ↦ (1 : Fin 2)) = 1 :=
    (ofDigits_eq_one_iff one_lt_two).mpr fun _ ↦ rfl
  rw [hshift, hone] at h
  simp only [Nat.cast_ofNat, halfImproperDigits_apply, ↓reduceIte, Fin.val_zero, Nat.cast_zero,
    zero_add] at h
  linarith

/-- Alternating pure-periodic binary digit sequence `(0, 1, 0, 1, …)` representing `1 / 3 : ℝ`. -/
def thirdBinaryDigits (n : ℕ) : Fin 2 :=
  if n % 2 = 1 then 1 else 0

/-- Definitional expansion of `Real.thirdBinaryDigits`. -/
theorem thirdBinaryDigits_def :
    thirdBinaryDigits = fun n : ℕ ↦ if n % 2 = 1 then (1 : Fin 2) else 0 :=
  rfl

/-- Pointwise formula for `Real.thirdBinaryDigits`. -/
@[simp, grind =]
theorem thirdBinaryDigits_apply (n : ℕ) :
    thirdBinaryDigits n = if n % 2 = 1 then (1 : Fin 2) else 0 :=
  rfl

/-- `thirdBinaryDigits` is periodic with period `2`. -/
theorem periodic_thirdBinaryDigits : Function.Periodic thirdBinaryDigits 2 := fun n ↦ by
  simp [thirdBinaryDigits]

/-- `thirdBinaryDigits` is a proper binary digit sequence. -/
theorem isProperDigits_thirdBinaryDigits : IsProperDigits thirdBinaryDigits := fun N ↦
  ⟨2 * N, by omega, by simp [thirdBinaryDigits]⟩

/-- `thirdBinaryDigits` is eventually periodic. -/
theorem isEventuallyPeriodicDigits_thirdBinaryDigits :
    IsEventuallyPeriodicDigits thirdBinaryDigits :=
  isEventuallyPeriodicDigits_of_periodic two_pos periodic_thirdBinaryDigits

/-- `thirdBinaryDigits` is non-terminating, separating `IsEventuallyPeriodicDigits` from
`IsTerminatingDigits`. -/
theorem not_isTerminatingDigits_thirdBinaryDigits : ¬ IsTerminatingDigits thirdBinaryDigits := by
  rintro ⟨N, hN⟩
  have h := hN (2 * N + 1) (by omega)
  simp [thirdBinaryDigits] at h

/-- `thirdBinaryDigits = (0, 1, 0, 1, …)` evaluates to `1 / 3`. -/
theorem ofDigits_thirdBinaryDigits : ofDigits thirdBinaryDigits = 1 / 3 := by
  have h := pow_sub_one_mul_ofDigits_of_periodic periodic_thirdBinaryDigits
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [thirdBinaryDigits] at h
  linarith

/-- Sparse power-of-two digit sequence in base `b`: digit `1` at indices `n = 2 ^ k` (`k : ℕ`),
and digit `0` at all other indices. -/
def powTwoDigits (b : ℕ) [NeZero b] (n : ℕ) : Fin b :=
  if ∃ k ≤ n, n = 2 ^ k then 1 else 0

/-- Definitional expansion of `Real.powTwoDigits b`. -/
theorem powTwoDigits_def (b : ℕ) [NeZero b] :
    powTwoDigits b = fun n : ℕ ↦ if ∃ k ≤ n, n = 2 ^ k then (1 : Fin b) else 0 :=
  rfl

/-- Pointwise formula for `Real.powTwoDigits b`. -/
@[grind =]
theorem powTwoDigits_apply (b : ℕ) [NeZero b] (n : ℕ) :
    powTwoDigits b n = if ∃ k ≤ n, n = 2 ^ k then 1 else 0 :=
  rfl

/-- At every power-of-two index `2 ^ k`, `Real.powTwoDigits b` takes digit `1`. -/
@[simp]
theorem powTwoDigits_two_pow (b : ℕ) [NeZero b] (k : ℕ) :
    powTwoDigits b (2 ^ k) = 1 := by
  have hex : ∃ m ≤ 2 ^ k, 2 ^ k = 2 ^ m := ⟨k, Nat.lt_two_pow_self.le, rfl⟩
  simp only [powTwoDigits_apply, hex, ↓reduceIte]

/-- `powTwoDigits b n = 0` whenever `n` is not a power of `2`. -/
theorem powTwoDigits_of_forall_ne_two_pow (b : ℕ) [NeZero b] {n : ℕ}
    (hn : ∀ k : ℕ, n ≠ 2 ^ k) : powTwoDigits b n = 0 := by
  have hno : ¬ ∃ k ≤ n, n = 2 ^ k := fun ⟨k, _, hk⟩ ↦ hn k hk
  simp only [powTwoDigits_apply, hno, ↓reduceIte]

/-- For `b > 1`, `powTwoDigits b n = 1` if and only if `n` is a power of `2`. -/
theorem powTwoDigits_eq_one_iff {b : ℕ} [NeZero b] (hb : 1 < b) {n : ℕ} :
    powTwoDigits b n = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ powTwoDigits_two_pow b k⟩
  by_contra hno
  push Not at hno
  have hz : powTwoDigits b n = 0 := powTwoDigits_of_forall_ne_two_pow b hno
  have hval1 : ((1 : Fin b) : ℕ) = 1 % b := Fin.val_one' b
  rw [← h, hz, Fin.val_zero, Nat.mod_eq_of_lt hb] at hval1
  omega

/-- For `b > 1`, `powTwoDigits b n = 0` if and only if `n` is not a power of `2`. -/
theorem powTwoDigits_eq_zero_iff {b : ℕ} [NeZero b] (hb : 1 < b) {n : ℕ} :
    powTwoDigits b n = 0 ↔ ∀ k : ℕ, n ≠ 2 ^ k := by
  refine ⟨fun h k hk ↦ ?_, powTwoDigits_of_forall_ne_two_pow b⟩
  have hone : powTwoDigits b n = 1 := hk ▸ powTwoDigits_two_pow b k
  have hval1 : ((1 : Fin b) : ℕ) = 1 % b := Fin.val_one' b
  rw [← hone, h, Fin.val_zero, Nat.mod_eq_of_lt hb] at hval1
  omega

/-- For every base `b > 1`, `powTwoDigits b` is a proper digit sequence. -/
theorem isProperDigits_powTwoDigits {b : ℕ} [NeZero b] (hb : 1 < b) :
    IsProperDigits (powTwoDigits b) := fun N ↦ by
  refine ⟨2 * N + 3, by omega, ?_⟩
  have hzero : powTwoDigits b (2 * N + 3) = 0 := by
    refine powTwoDigits_of_forall_ne_two_pow b fun k hk ↦ ?_
    rcases k with _ | k
    · omega
    · rw [pow_succ'] at hk; omega
  rw [hzero, Fin.val_zero]
  omega

/-- For every base `b > 1`, the sparse sequence `powTwoDigits b` is not eventually periodic. -/
theorem not_isEventuallyPeriodicDigits_powTwoDigits {b : ℕ} [NeZero b] (hb : 1 < b) :
    ¬ IsEventuallyPeriodicDigits (powTwoDigits b) := by
  rintro ⟨N, p, hp, hper⟩
  let k : ℕ := N + p + 1
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have hval : powTwoDigits b (2 ^ k + p) = 1 := by
    rw [hper (2 ^ k) (by omega), powTwoDigits_two_pow]
  have hone_ne_zero : (1 : Fin b) ≠ 0 := by
    intro h10
    have hval1 : ((1 : Fin b) : ℕ) = 1 % b := Fin.val_one' b
    rw [h10, Fin.val_zero, Nat.mod_eq_of_lt hb] at hval1
    omega
  have hex : ∃ m ≤ 2 ^ k + p, 2 ^ k + p = 2 ^ m := by
    by_contra hno
    exact hone_ne_zero (hval.symm.trans (by simp only [powTwoDigits_apply, hno, ↓reduceIte]))
  obtain ⟨m, _, hm⟩ := hex
  have hkm : k + 1 ≤ m := by
    by_contra hle
    have hpow_le : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpow_ge : 2 * 2 ^ k ≤ 2 ^ m := by
    calc
      2 * 2 ^ k = 2 ^ (k + 1) := (pow_succ' 2 k).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hkm
  omega

/-- For every base `b > 1`, the lacunary series `k ↦ ((b : ℝ) ^ (2 ^ k + 1))⁻¹` is summable. -/
theorem summable_inv_pow_two_pow_add_one {b : ℕ} (hb : 1 < b) :
    Summable (fun k : ℕ ↦ ((b : ℝ) ^ (2 ^ k + 1))⁻¹) := by
  have : NeZero b := ⟨by omega⟩
  have hcomp : (fun k : ℕ ↦ ((b : ℝ) ^ (2 ^ k + 1))⁻¹) =
      ofDigitsTerm (powTwoDigits b) ∘ (fun k : ℕ ↦ 2 ^ k) := by
    ext k; simp [ofDigitsTerm, Nat.mod_eq_of_lt hb]
  exact hcomp ▸ summable_ofDigitsTerm.comp_injective (Nat.pow_right_injective le_rfl)

/-- For every base `b > 1`, `Real.ofDigits (powTwoDigits b)` equals the lacunary series
`∑' k : ℕ, ((b : ℝ) ^ (2 ^ k + 1))⁻¹`. -/
theorem ofDigits_powTwoDigits_eq_tsum {b : ℕ} [NeZero b] (hb : 1 < b) :
    ofDigits (powTwoDigits b) = ∑' k : ℕ, ((b : ℝ) ^ (2 ^ k + 1))⁻¹ := by
  have hsupp : Function.support (ofDigitsTerm (powTwoDigits b)) ⊆
      Set.range (fun k : ℕ ↦ 2 ^ k) := fun n hn ↦ by
    by_contra hmem
    exact hn (by
      simp [ofDigitsTerm, powTwoDigits_of_forall_ne_two_pow b fun k hk ↦ hmem ⟨k, hk.symm⟩])
  rw [ofDigits, ← (Nat.pow_right_injective le_rfl).tsum_eq hsupp]
  congr 1; ext k; simp [ofDigitsTerm, Nat.mod_eq_of_lt hb]

/-- For every base `b > 1`, `Real.ofDigits (powTwoDigits b)` is irrational. -/
theorem irrational_ofDigits_powTwoDigits {b : ℕ} [NeZero b] (hb : 1 < b) :
    Irrational (ofDigits (powTwoDigits b)) := by
  rw [Irrational, Set.mem_range, ofDigits_mem_range_ratCast_iff hb]
  exact not_isEventuallyPeriodicDigits_powTwoDigits hb

/-- For every base `b > 1`, the lacunary series `∑' k : ℕ, ((b : ℝ) ^ (2 ^ k + 1))⁻¹` is
irrational. -/
theorem irrational_tsum_inv_pow_two_pow_add_one {b : ℕ} (hb : 1 < b) :
    Irrational (∑' k : ℕ, ((b : ℝ) ^ (2 ^ k + 1))⁻¹) := by
  have : NeZero b := ⟨by omega⟩
  rw [← ofDigits_powTwoDigits_eq_tsum hb]
  exact irrational_ofDigits_powTwoDigits hb

end Witnesses

end Real
