module

public import PaperLib.Analysis.Real.RadixExpansion

/-!
# Canonical Non-Terminating Base-`b` Radix Expansions on `(0, 1]`

This module complements `PaperLib.Analysis.Real.RadixExpansion` (which establishes the greedy
proper radix bijection between proper base-`b` digit sequences and `Set.Ico (0 : ℝ) 1`) by
developing the dual canonical theory of non-terminating (not eventually zero) base-`b` digit
expansions on `Set.Ioc (0 : ℝ) 1` for every base `b > 1`. All results are proved under standard
Lean axioms.

## Main declarations

* `Real.sum_ofDigitsTerm_eq_iff`: injectivity of finite base-`b` radix partial sums (`b > 1`).
* `Real.ofDigits_rev_add_ofDigits`, `Real.isTerminatingDigits_rev_iff`,
  `Real.not_isTerminatingDigits_iff_isProperDigits_rev`: digit-complement duality via `Fin.rev`
  exchanging proper sequences on `[0, 1)` with non-terminating sequences on `(0, 1]`.
* `Real.nonterminatingDigits`, `Real.nonterminatingDigits_def`, `Real.nonterminatingDigits_apply`:
  canonical non-terminating base-`b` digit expansion `i ↦ Fin.rev (Real.digits (1 - r) b i)`.
* `Real.ofDigits_mem_Ioc_of_not_isTerminatingDigits`,
  `Real.not_isTerminatingDigits_nonterminatingDigits`, `Real.ofDigits_nonterminatingDigits`,
  `Real.nonterminatingDigits_ofDigits`, `Real.eq_of_ofDigits_eq_of_not_isTerminatingDigits`,
  `Real.existsUnique_ofDigits_not_isTerminatingDigits`, `Real.nonterminatingDigitsEquivIoc`:
  existence, uniqueness, and canonical bijection between non-terminating base-`b` digit sequences
  and `Set.Ioc (0 : ℝ) 1`.
* `Real.terminating_base_nonunique`: non-uniqueness witness `(0.1000…)_b = (0.0(b-1)(b-1)…)_b`
  showing why termination fails to yield unique expansions.
* `Real.nonterminatingTrunc`, `Real.nonterminatingTrunc_def`, `Real.nonterminatingTrunc_apply`:
  finite partial-sum truncations of canonical non-terminating expansions.
* `Real.nonterminatingDigits_one`, `Real.nonterminatingDigits_half_two`: explicit binary
  non-vacuity witnesses at `r = 1` and `r = 1 / 2`.

## References

* Saeed Salehi, *Cantor's Non-Equinumerosity Theorems, Inductively*, arXiv:2510.15321 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### Private radix partial-sum and tail helpers -/

private lemma ofDigitsTerm_eq {b : ℕ} (a : ℕ → Fin b) (i : ℕ) :
    ofDigitsTerm a i = (a i : ℝ) * ((b : ℝ) ^ (i + 1))⁻¹ :=
  rfl

private lemma nat_add_one_le_pow {b : ℕ} (hb : 1 < b) (n : ℕ) :
    (n : ℝ) + 1 ≤ (b : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hpow_ge_one : (1 : ℝ) ≤ (b : ℝ) ^ n := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    calc
      ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
      _ ≤ (b : ℝ) ^ n + 1 := by linarith
      _ ≤ 2 * (b : ℝ) ^ n := by linarith
      _ ≤ (b : ℝ) * (b : ℝ) ^ n := mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ = (b : ℝ) ^ (n + 1) := (pow_succ' (b : ℝ) n).symm

private lemma eq_of_forall_abs_sub_le_two_mul_inv_pow {b : ℕ} (hb : 1 < b) {x y : ℝ}
    (h : ∀ n : ℕ, |x - y| ≤ 2 * ((b : ℝ) ^ n)⁻¹) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / |x - y|)
  have hpow_ge : (n : ℝ) + 1 ≤ (b : ℝ) ^ n := nat_add_one_le_pow hb n
  have hpow_pos : 0 < (b : ℝ) ^ n := by positivity
  have hmul_gt : 2 < |x - y| * (b : ℝ) ^ n := by
    have h1 : 2 < (n : ℝ) * |x - y| := (div_lt_iff₀ hpos).mp hn
    have h2 : (n : ℝ) * |x - y| < (b : ℝ) ^ n * |x - y| :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    linarith
  have hmul_le : |x - y| * (b : ℝ) ^ n ≤ 2 := by
    calc
      |x - y| * (b : ℝ) ^ n ≤ (2 * ((b : ℝ) ^ n)⁻¹) * (b : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (h n) hpow_pos.le
      _ = 2 := by rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one]
  linarith

/-! ### Finite prefix agreement and digit-complement duality -/

/-- Two base-`b` digit sequences (`b > 1`) have equal `m`-term radix partial sums if and only if
their first `m` digits agree pointwise. -/
theorem sum_ofDigitsTerm_eq_iff {b : ℕ} (hb : 1 < b) {u v : ℕ → Fin b} {m : ℕ} :
    ∑ i ∈ Finset.range m, ofDigitsTerm u i = ∑ i ∈ Finset.range m, ofDigitsTerm v i ↔
      ∀ i < m, u i = v i := by
  have : NeZero b := ⟨by omega⟩
  constructor
  · intro hsum i hi
    let u' : ℕ → Fin b := fun j ↦ if j < m then u j else 0
    let v' : ℕ → Fin b := fun j ↦ if j < m then v j else 0
    have hu'_term : IsTerminatingDigits u' :=
      isTerminatingDigits_iff.mpr ⟨m, fun j hj ↦ by simp [u', show ¬ j < m by omega]⟩
    have hv'_term : IsTerminatingDigits v' :=
      isTerminatingDigits_iff.mpr ⟨m, fun j hj ↦ by simp [v', show ¬ j < m by omega]⟩
    have hu'_tail : ofDigits (fun j ↦ u' (j + m)) = 0 :=
      ofDigits_eq_zero_iff.mpr fun j ↦ by simp [u', show ¬ j + m < m by omega]
    have hv'_tail : ofDigits (fun j ↦ v' (j + m)) = 0 :=
      ofDigits_eq_zero_iff.mpr fun j ↦ by simp [v', show ¬ j + m < m by omega]
    have hu'_sum : ∑ j ∈ Finset.range m, ofDigitsTerm u' j =
        ∑ j ∈ Finset.range m, ofDigitsTerm u j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [ofDigitsTerm_eq, ofDigitsTerm_eq]; simp [u', Finset.mem_range.mp hj]
    have hv'_sum : ∑ j ∈ Finset.range m, ofDigitsTerm v' j =
        ∑ j ∈ Finset.range m, ofDigitsTerm v j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [ofDigitsTerm_eq, ofDigitsTerm_eq]; simp [v', Finset.mem_range.mp hj]
    have hof : ofDigits u' = ofDigits v' := by
      rw [ofDigits_eq_sum_add_ofDigits u' m, ofDigits_eq_sum_add_ofDigits v' m,
        hu'_tail, hv'_tail, mul_zero, add_zero, add_zero, hu'_sum, hv'_sum, hsum]
    have heq := (hu'_term.isProperDigits hb).eq_of_ofDigits_eq hb (hv'_term.isProperDigits hb) hof
    simpa [u', v', hi] using congrFun heq i
  · intro h
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ofDigitsTerm_eq, ofDigitsTerm_eq, h i (Finset.mem_range.mp hi)]

/-- Digit-complement identity for base-`b` expansions (`b > 1`): reversing every digit via
`Fin.rev` maps `Real.ofDigits a` to `1 - Real.ofDigits a`. -/
theorem ofDigits_rev_add_ofDigits {b : ℕ} (hb : 1 < b) (a : ℕ → Fin b) :
    ofDigits (fun i ↦ Fin.rev (a i)) + ofDigits a = 1 := by
  let lastSeq : ℕ → Fin b := fun _ ↦ ⟨b - 1, Nat.sub_one_lt_of_lt hb⟩
  have hlast : ofDigits lastSeq = 1 := ofDigits_const_last_eq_one' hb
  refine eq_of_forall_abs_sub_le_two_mul_inv_pow hb fun n ↦ ?_
  have hsum_eq : (∑ i ∈ Finset.range n, ofDigitsTerm (fun j ↦ Fin.rev (a j)) i) +
      (∑ i ∈ Finset.range n, ofDigitsTerm a i) =
      ∑ i ∈ Finset.range n, ofDigitsTerm lastSeq i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofDigitsTerm_eq, ofDigitsTerm_eq, ofDigitsTerm_eq, ← add_mul]
    congr 1
    have hlt : (a i : ℕ) < b := (a i).isLt
    have hnat : (Fin.rev (a i) : ℕ) + (a i : ℕ) = (lastSeq i : ℕ) := by
      simp [lastSeq, Fin.val_rev]; omega
    exact_mod_cast hnat
  have hle1 := sum_ofDigitsTerm_le_ofDigits (fun i ↦ Fin.rev (a i)) n
  have hle2 := sum_ofDigitsTerm_le_ofDigits a n
  have hhi1 := ofDigits_le_sum_ofDigitsTerm_add (fun i ↦ Fin.rev (a i)) n
  have hhi2 := ofDigits_le_sum_ofDigitsTerm_add a n
  have hlast_lo := sum_ofDigitsTerm_le_ofDigits lastSeq n
  have hlast_hi := ofDigits_le_sum_ofDigitsTerm_add lastSeq n
  have hpow_nonneg : 0 ≤ ((b : ℝ) ^ n)⁻¹ := by positivity
  rw [hlast] at hlast_lo hlast_hi
  rw [abs_le]
  constructor <;> linarith

/-- Reversing digits swaps terminating expansions with improper expansions. -/
theorem isTerminatingDigits_rev_iff {b : ℕ} {a : ℕ → Fin b} :
    IsTerminatingDigits (fun i ↦ Fin.rev (a i)) ↔ ¬ IsProperDigits a := by
  rw [isTerminatingDigits_iff, not_isProperDigits_iff]
  refine exists_congr fun N ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  have hlt : (a n : ℕ) < b := (a n).isLt
  simp only [Fin.val_rev]
  omega

/-- A base-`b` digit sequence is non-terminating if and only if its `Fin.rev` complement is
proper. -/
theorem not_isTerminatingDigits_iff_isProperDigits_rev {b : ℕ} {d : ℕ → Fin b} :
    ¬ IsTerminatingDigits d ↔ IsProperDigits (fun i ↦ Fin.rev (d i)) := by
  have h := isTerminatingDigits_rev_iff (a := fun i ↦ Fin.rev (d i))
  simp only [Fin.rev_rev] at h
  exact h.not_left

/-! ### Canonical non-terminating expansion and bijection onto `(0, 1]` -/

/-- Canonical non-terminating (not ultimately `0`) base-`b` digit expansion of a real number
`r ∈ (0, 1]`, defined via `Fin.rev` duality with `Real.digits (1 - r) b`. -/
noncomputable def nonterminatingDigits (b : ℕ) [NeZero b] (r : ℝ) (i : ℕ) : Fin b :=
  Fin.rev (digits (1 - r) b i)

/-- Definitional expansion of `Real.nonterminatingDigits`. -/
theorem nonterminatingDigits_def (b : ℕ) [NeZero b] (r : ℝ) :
    nonterminatingDigits b r = fun i ↦ Fin.rev (digits (1 - r) b i) :=
  rfl

/-- Pointwise formula for `Real.nonterminatingDigits`. -/
@[simp, grind =]
theorem nonterminatingDigits_apply (b : ℕ) [NeZero b] (r : ℝ) (i : ℕ) :
    nonterminatingDigits b r i = Fin.rev (digits (1 - r) b i) :=
  rfl

/-- Every non-terminating base-`b` digit sequence (`b > 1`) evaluates to a real number in
`(0, 1]`. -/
theorem ofDigits_mem_Ioc_of_not_isTerminatingDigits {b : ℕ} (hb : 1 < b) {d : ℕ → Fin b}
    (hd : ¬ IsTerminatingDigits d) : ofDigits d ∈ Set.Ioc (0 : ℝ) 1 := by
  have hprop : IsProperDigits (fun i ↦ Fin.rev (d i)) :=
    not_isTerminatingDigits_iff_isProperDigits_rev.mp hd
  have hmem : ofDigits (fun i ↦ Fin.rev (d i)) ∈ Set.Ico 0 1 := hprop.ofDigits_mem_Ico hb
  have hsum := ofDigits_rev_add_ofDigits hb d
  exact ⟨by linarith [hmem.2], ofDigits_le_one d⟩

/-- For any `r ∈ (0, 1]` and base `b > 1`, `Real.nonterminatingDigits b r` is non-terminating. -/
theorem not_isTerminatingDigits_nonterminatingDigits {b : ℕ} [NeZero b] (hb : 1 < b) {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) : ¬ IsTerminatingDigits (nonterminatingDigits b r) := by
  rw [nonterminatingDigits_def, isTerminatingDigits_rev_iff, not_not]
  exact isProperDigits_digits hb ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- For any `r ∈ (0, 1]` and base `b > 1`, `Real.ofDigits (nonterminatingDigits b r) = r`. -/
theorem ofDigits_nonterminatingDigits {b : ℕ} [NeZero b] (hb : 1 < b) {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) : ofDigits (nonterminatingDigits b r) = r := by
  have hsum := ofDigits_rev_add_ofDigits hb (digits (1 - r) b)
  have hdig := ofDigits_digits hb (b := b) (x := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [← nonterminatingDigits_def, hdig] at hsum
  linarith

/-- `Real.nonterminatingDigits b` is a left inverse to `Real.ofDigits` on non-terminating base-`b`
digit sequences (`b > 1`). -/
theorem nonterminatingDigits_ofDigits {b : ℕ} [NeZero b] (hb : 1 < b) {d : ℕ → Fin b}
    (hd : ¬ IsTerminatingDigits d) : nonterminatingDigits b (ofDigits d) = d := by
  have hprop : IsProperDigits (fun i ↦ Fin.rev (d i)) :=
    not_isTerminatingDigits_iff_isProperDigits_rev.mp hd
  have hsub : 1 - ofDigits d = ofDigits (fun i ↦ Fin.rev (d i)) := by
    linarith [ofDigits_rev_add_ofDigits hb d]
  ext i
  rw [nonterminatingDigits_apply, hsub, digits_ofDigits_of_isProperDigits hb hprop, Fin.rev_rev]

/-- Two non-terminating base-`b` digit sequences (`b > 1`) with equal `Real.ofDigits` value are
equal. -/
theorem eq_of_ofDigits_eq_of_not_isTerminatingDigits {b : ℕ} (hb : 1 < b) {d d' : ℕ → Fin b}
    (hd : ¬ IsTerminatingDigits d) (hd' : ¬ IsTerminatingDigits d')
    (heq : ofDigits d = ofDigits d') : d = d' := by
  have : NeZero b := ⟨by omega⟩
  rw [← nonterminatingDigits_ofDigits hb hd, ← nonterminatingDigits_ofDigits hb hd', heq]

/-- Every real number `r ∈ (0, 1]` has a unique non-terminating (not ultimately `0`) expansion in
any base `b > 1`. -/
theorem existsUnique_ofDigits_not_isTerminatingDigits {b : ℕ} (hb : 1 < b) {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∃! d : ℕ → Fin b, ¬ IsTerminatingDigits d ∧ ofDigits d = r := by
  have : NeZero b := ⟨by omega⟩
  refine ⟨nonterminatingDigits b r,
    ⟨not_isTerminatingDigits_nonterminatingDigits hb hr, ofDigits_nonterminatingDigits hb hr⟩,
    fun d ⟨hd, heq⟩ ↦ ?_⟩
  rw [← heq, nonterminatingDigits_ofDigits hb hd]

/-- Canonical equivalence between non-terminating base-`b` digit sequences and `Set.Ioc (0 : ℝ) 1`
for `b > 1`. -/
noncomputable def nonterminatingDigitsEquivIoc {b : ℕ} [NeZero b] (hb : 1 < b) :
    {d : ℕ → Fin b // ¬ IsTerminatingDigits d} ≃ Set.Ioc (0 : ℝ) 1 where
  toFun d := ⟨ofDigits d.val, ofDigits_mem_Ioc_of_not_isTerminatingDigits hb d.property⟩
  invFun r :=
    ⟨nonterminatingDigits b r.val, not_isTerminatingDigits_nonterminatingDigits hb r.property⟩
  left_inv d := Subtype.ext (nonterminatingDigits_ofDigits hb d.property)
  right_inv r := Subtype.ext (ofDigits_nonterminatingDigits hb r.property)

/-- Definitional expansion of `Real.nonterminatingDigitsEquivIoc`. -/
theorem nonterminatingDigitsEquivIoc_def {b : ℕ} [NeZero b] (hb : 1 < b) :
    nonterminatingDigitsEquivIoc hb =
      { toFun := fun d ↦
          ⟨ofDigits d.val, ofDigits_mem_Ioc_of_not_isTerminatingDigits hb d.property⟩
        invFun := fun r ↦
          ⟨nonterminatingDigits b r.val,
            not_isTerminatingDigits_nonterminatingDigits hb r.property⟩
        left_inv := fun d ↦ Subtype.ext (nonterminatingDigits_ofDigits hb d.property)
        right_inv := fun r ↦ Subtype.ext (ofDigits_nonterminatingDigits hb r.property) } :=
  rfl

/-- Forward application of `Real.nonterminatingDigitsEquivIoc` evaluates to
`Real.ofDigits d.val`. -/
@[simp, grind =]
theorem nonterminatingDigitsEquivIoc_apply {b : ℕ} [NeZero b] (hb : 1 < b)
    (d : {d : ℕ → Fin b // ¬ IsTerminatingDigits d}) :
    (nonterminatingDigitsEquivIoc hb d : ℝ) = ofDigits d.val :=
  rfl

/-- Inverse application of `Real.nonterminatingDigitsEquivIoc` returns
`Real.nonterminatingDigits b r.val`. -/
@[simp, grind =]
theorem nonterminatingDigitsEquivIoc_symm_apply {b : ℕ} [NeZero b] (hb : 1 < b)
    (r : Set.Ioc (0 : ℝ) 1) :
    ((nonterminatingDigitsEquivIoc hb).symm r : ℕ → Fin b) = nonterminatingDigits b r.val :=
  rfl

/-- Non-uniqueness of terminating base-`b` expansions (`b > 1`):
`(0.1000…)_b = (0.0(b-1)(b-1)(b-1)…)_b`. -/
theorem terminating_base_nonunique {b : ℕ} [NeZero b] (hb : 1 < b) :
    ofDigits (fun i ↦ if i = 0 then (⟨1, hb⟩ : Fin b) else 0) =
      ofDigits (fun i ↦ if i = 0 then 0 else (⟨b - 1, Nat.sub_one_lt_of_lt hb⟩ : Fin b)) := by
  refine (ofDigits_eq_ofDigits_iff hb).mpr (Or.inr ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
    Or.inr ⟨by simp, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩)
  · simp only [hi.ne', ↓reduceIte]
    omega
  · simp only [hi.ne', ↓reduceIte, Fin.val_zero]

/-! ### Finite truncations and binary non-vacuity witnesses -/

/-- Finite partial-sum truncation of the canonical non-terminating base-`b` expansion of `x` to
its first `n` summands. -/
noncomputable def nonterminatingTrunc (b : ℕ) [NeZero b] (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ofDigitsTerm (nonterminatingDigits b x) j

/-- Definitional expansion of `Real.nonterminatingTrunc`. -/
theorem nonterminatingTrunc_def (b : ℕ) [NeZero b] (x : ℝ) :
    nonterminatingTrunc b x =
      fun n ↦ ∑ j ∈ Finset.range n, ofDigitsTerm (nonterminatingDigits b x) j :=
  rfl

/-- Pointwise formula for `Real.nonterminatingTrunc`. -/
@[simp, grind =]
theorem nonterminatingTrunc_apply (b : ℕ) [NeZero b] (x : ℝ) (n : ℕ) :
    nonterminatingTrunc b x n = ∑ j ∈ Finset.range n, ofDigitsTerm (nonterminatingDigits b x) j :=
  rfl

/-- In base `2`, the canonical non-terminating digit sequence of `1 : ℝ` is the constant
all-ones sequence `(1, 1, 1, …)`. -/
theorem nonterminatingDigits_one : nonterminatingDigits 2 1 = fun _ ↦ 1 := by
  let d : ℕ → Fin 2 := fun _ ↦ 1
  have hd : ¬ IsTerminatingDigits d := by
    rintro ⟨N, hN⟩
    have h0 := hN N le_rfl
    simp [d] at h0
  have hval : ofDigits d = 1 := (ofDigits_eq_one_iff one_lt_two).mpr fun _ ↦ rfl
  simpa [hval] using nonterminatingDigits_ofDigits one_lt_two hd

/-- In base `2`, the canonical non-terminating digit sequence of `1 / 2 : ℝ` is
`(0, 1, 1, 1, …)`. -/
theorem nonterminatingDigits_half_two :
    nonterminatingDigits 2 (1 / 2) = fun i ↦ if i = 0 then 0 else 1 := by
  have hd : ¬ IsTerminatingDigits halfImproperDigits := by
    rintro ⟨N, hN⟩
    have h0 := hN (N + 1) (by omega)
    rw [halfImproperDigits_apply] at h0
    simp at h0
  have heq := nonterminatingDigits_ofDigits one_lt_two hd
  rw [ofDigits_halfImproperDigits] at heq
  exact heq.trans halfImproperDigits_def

end Real
