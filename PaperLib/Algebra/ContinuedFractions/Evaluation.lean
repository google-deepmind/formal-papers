module

public import PaperLib.Algebra.ContinuedFractions.MetricBounds

import Mathlib.Analysis.Real.Sqrt

/-!
# Continued-Fraction Evaluation, Galois Reversal, and Gauss Digits

Bridges Euler continuants (`continuant`), `0`-indexed sequence continuants (`cfDen`, `cfNum`),
and the Gauss map (`gaussMap`, `gaussDigit`, `gaussBranch`) to finite and infinite continued-
fraction evaluation over `ℝ`:
1. `1`-indexed continuants (`cfDenSeq`, `cfNumSeq`, `cfNumSeqInt`), Khintchine/Wu bounds,
   Cassini's determinant law, coprimality, and one- and two-step convergent differences.
2. Finite evaluation (`finEvalTail`, `finEvalReal`, `finEvalList`, `finEvalInt`, `finEval`),
   unified Möbius fold for `List.foldr gaussBranch`, `ofSimpList` bridge, trailing collapse
   `[a₀; …, c, 1] = [a₀; …, c + 1]`, right-tail substitution, and Galois reversal.
3. Infinite evaluation (`infEvalInt`, `infEval`), even/odd monotonicity and bracketing, shift
   recurrence, sharp unit-interval bounds (`1 / 2 < infEvalInt 0 a < 1` for `a 1 = 1`), Möbius
   tail/complete-quotient formulas, and irrationality.
4. Canonical partial quotients (`cfDigit`), bridges to `Dynamics.cfPartQuotNat`,
   `Dynamics.convDen`, and `GenContFract.of`, Gauss-map remainder identity and signed error,
   and `Irrational x ↔ ∀ n ≥ 1, 1 ≤ cfDigit x n` on `[0, 1)`.

## Main declarations

- **Continuants**: `cfDenSeq`, `cfNumSeq`, `cfNumSeqInt`, `cfDenSeq_congr`,
  `cfDenSeq_eq_continuant`, `one_le_cfDenSeq`, `cfDenSeq_pos`, `le_cfDenSeq`, `cfDenSeq_mono`,
  `cfDenSeq_strictMono_of_pos`, `two_pow_div_two_le_cfDenSeq`, `mul_cfDenSeq_delete_le`,
  `cfDenSeq_le_mul_cfDenSeq_delete`, `cfDenSeq_mul_le`, `cfDenSeq_add_le_two_mul`,
  `cfNumSeqInt_mul_cfDenSeq_sub`, `isCoprime_cfNumSeqInt_cfDenSeq`,
  `cfNumSeqInt_mul_cfDenSeq_sub_add_two`, `cfNumSeqInt_div_sub_succ`, `cfNumSeqInt_div_pred_sub`,
  `cfNumSeqInt_div_sub_add_two`, `cfNumSeqInt_div_sub_two_sub`.
- **Finite evaluation & Galois reversal**: `finEvalTail`, `finEvalReal`, `finEvalList`,
  `finEvalInt`, `finEval`, `continuant_pos_of_pos`, `foldr_gaussBranch_eq_div`,
  `add_finEvalTail_eq_div_continuant`, `finEvalTail_append_collapse`,
  `finEvalList_eq_convs_ofSimpList`, `finEvalList_append_collapse`, `finEvalInt_eq_div`,
  `finEval_eq_div`, `add_foldr_gaussBranch_eq_mobius`, `add_finEvalTail_append_real_eq_mobius`,
  `cfDenSeq_div_prev_eq_finEvalList`, `cfNumSeq_div_prev_eq_finEvalList_of_ne_zero`,
  `cfNumSeq_div_prev_eq_finEvalList_of_zero`, `cfNumSeq_div_prev_eq_finEvalList`.
- **Infinite evaluation**: `infEvalInt`, `infEval`, `strictMono_finEvalInt_even`,
  `strictAnti_finEvalInt_odd`, `finEvalInt_even_lt_odd`, `tendsto_finEvalInt`, `tendsto_finEval`,
  `infEvalInt_eq_add`, `finEvalInt_even_lt_infEvalInt`, `infEvalInt_lt_finEvalInt_odd`,
  `abs_infEvalInt_sub_finEvalInt_lt`, `inv_add_one_lt_infEvalInt_zero`, `infEvalInt_zero_lt_inv`,
  `one_half_lt_infEvalInt_zero_of_one`, `infEvalInt_eq_add_inv`, `infEvalInt_zero_eq_gaussBranch`,
  `iterate_gaussMap_infEvalInt_zero`, `infEvalInt_eq_mobius_tail`, `infEvalInt_eq_mobius`,
  `irrational_infEvalInt`, `irrational_infEval`.
- **Digits & witnesses**: `cfDigit`, `one_le_cfDigit_succ_iff`, `cfDigit_infEvalInt_zero`,
  `cfDigit_eq_cfPartQuotNat`, `cfDenSeq_cfDigit_eq_convDen`, `of_partDens_get?_eq_cfDigit`,
  `eq_foldr_gaussBranch_cfDigit`, `eq_mobius_gaussMap`, `sub_cfNumSeq_div_cfDenSeq_eq_gaussMap`,
  `eq_infEvalInt_of_one_le_cfDigit`, `irrational_of_one_le_cfDigit`,
  `irrational_iff_forall_one_le_cfDigit`, `finEvalList_witness`, `galois_reversal_witness`,
  `golden_ratio_infEval_witness`, `cfDigit_witness`.

## References

* Dmitry Gayfulin, *On the derivative of the Minkowski question-mark function*, arXiv:2107.00461
  (2021) (source licensed under CC0 1.0).
-/

public section

open Filter Set Topology

namespace GenContFract

private lemma cast_continuant_nat {R : Type*} [CommSemiring R] (l : List ℕ) :
    ((continuant l : ℕ) : R) = continuant (l.map (Nat.cast : ℕ → R)) := by
  simpa [Function.comp_def] using map_continuant (Nat.castRingHom R) l

private lemma cast_continuant_int {R : Type*} [CommRing R] (l : List ℤ) :
    ((continuant l : ℤ) : R) = continuant (l.map (Int.cast : ℤ → R)) := by
  simpa [Function.comp_def] using map_continuant (Int.castRingHom R) l

private lemma range_map_cons {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.range (k + 1)).map f = f 0 :: (List.range k).map fun i ↦ f (i + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

private lemma range_map_append_last {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.range (k + 1)).map f = (List.range k).map f ++ [f k] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

private lemma range_map_reverse_eq (a : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map fun i ↦ a (i + 1)).reverse = (List.range m).map fun i ↦ a (m - i) :=
  List.ext_getElem (by simp) fun i h1 _ ↦ by
    have : i < m := by simpa using h1
    simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range]; congr 1; omega

/-! ### 1-Indexed Continuant Sequences and Determinant Identities -/

section ContinuantSeqOneIndexed
/-- `1`-indexed continuant denominator `qₙ(a) = cfDen (fun i ↦ a (i + 1)) n`. -/
def cfDenSeq (a : ℕ → ℕ) (n : ℕ) : ℕ := cfDen (fun i ↦ a (i + 1)) n

theorem cfDenSeq_def (a : ℕ → ℕ) (n : ℕ) : cfDenSeq a n = cfDen (fun i ↦ a (i + 1)) n := by rfl

@[simp, grind =] theorem cfDenSeq_zero (a : ℕ → ℕ) : cfDenSeq a 0 = 1 := by rfl

@[simp, grind =] theorem cfDenSeq_one (a : ℕ → ℕ) : cfDenSeq a 1 = a 1 := by rfl

@[simp, grind =] theorem cfDenSeq_add_two (a : ℕ → ℕ) (n : ℕ) :
    cfDenSeq a (n + 2) = a (n + 2) * cfDenSeq a (n + 1) + cfDenSeq a n := by rfl

/-- `cfDenSeq a n` depends only on `a 1, …, a n`. -/
theorem cfDenSeq_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    cfDenSeq a n = cfDenSeq b n := cfDen_congr fun i hi ↦ h (i + 1) (by omega) (by omega)

/-- Exact continuant expression `cfDenSeq a n = continuant ((List.range n).map (a ∘ (· + 1)))`. -/
theorem cfDenSeq_eq_continuant (a : ℕ → ℕ) (n : ℕ) :
    cfDenSeq a n = continuant ((List.range n).map fun i ↦ a (i + 1)) :=
  cfDen_shift_eq_continuant a n

/-- Cast of `cfDenSeq a n` into any commutative semiring `R`. -/
theorem cfDenSeq_natCast_eq_continuant {R : Type*} [CommSemiring R] (a : ℕ → ℕ) (n : ℕ) :
    (cfDenSeq a n : R) = continuant ((List.range n).map fun i ↦ (a (i + 1) : R)) := by
  rw [cfDenSeq_eq_continuant, cast_continuant_nat, List.map_map]; rfl

private lemma cfDen_delete_congr (a : ℕ → ℕ) {k n : ℕ} (hk1 : 1 ≤ k) :
    cfDen (fun j ↦ if j < k - 1 then a (j + 1) else a (j + 1 + 1)) (n - 1) =
      cfDenSeq (fun j ↦ if j < k then a j else a (j + 1)) (n - 1) := by
  rw [cfDenSeq_def]; refine cfDen_congr fun j _ ↦ ?_; split_ifs <;> first | rfl | omega

section DenBounds
variable {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
include ha
/-- Lower bound `1 ≤ cfDenSeq a n` when `1 ≤ a j` for `1 ≤ j ≤ n`. -/
theorem one_le_cfDenSeq : 1 ≤ cfDenSeq a n :=
  one_le_cfDen_of_one_le fun i hi ↦ ha (i + 1) (by omega) (by omega)

/-- Positivity `0 < cfDenSeq a n` when `1 ≤ a j` for `1 ≤ j ≤ n`. -/
theorem cfDenSeq_pos : 0 < cfDenSeq a n := one_le_cfDenSeq ha

/-- Linear lower bound `n ≤ cfDenSeq a n` when `1 ≤ a j` for `1 ≤ j ≤ n`. -/
theorem le_cfDenSeq : n ≤ cfDenSeq a n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simpa using ha 1 le_rfl le_rfl
    · have := ih (k + 1) (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have := one_le_cfDenSeq (a := a) (n := k) fun j h1 h2 ↦ ha j h1 (by omega)
      have := Nat.le_mul_of_pos_left (cfDenSeq a (k + 1)) (ha (k + 2) (by omega) le_rfl)
      rw [cfDenSeq_add_two]; omega

/-- Monotonicity of `cfDenSeq a` on `m ≤ n`. -/
theorem cfDenSeq_mono {m : ℕ} (hmn : m ≤ n) : cfDenSeq a m ≤ cfDenSeq a n :=
  cfDen_mono (fun i hi ↦ ha (i + 1) (by omega) (by omega)) hmn

/-- Strict monotonicity of `cfDenSeq a` on `1 ≤ m < n`. -/
theorem cfDenSeq_strictMono_of_pos {m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    cfDenSeq a m < cfDenSeq a n :=
  cfDen_strictMono_of_pos (fun i hi ↦ ha (i + 1) (by omega) (by omega)) hm hmn

/-- Khintchine exponential lower bound `2 ^ ((n - 1) / 2) ≤ cfDenSeq a n`. -/
theorem two_pow_div_two_le_cfDenSeq : 2 ^ ((n - 1) / 2) ≤ cfDenSeq a n :=
  two_pow_div_two_le_cfDen fun i hi ↦ ha (i + 1) (by omega) (by omega)

/-- Wu's single-digit deletion lower bound for `cfDenSeq` (`1 ≤ k ≤ n`). -/
theorem mul_cfDenSeq_delete_le {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (a k + 1) * cfDenSeq (fun j ↦ if j < k then a j else a (j + 1)) (n - 1) ≤
      2 * cfDenSeq a n := by
  have h := mul_cfDen_delete_le (b := fun i ↦ a (i + 1)) (k := k - 1) (n := n)
    (fun i hi ↦ ha (i + 1) (by omega) (by omega)) (by omega)
  rwa [show k - 1 + 1 = k by omega, cfDen_delete_congr a hk1, ← cfDenSeq_def] at h

/-- Wu's single-digit deletion upper bound for `cfDenSeq` (`1 ≤ k ≤ n`). -/
theorem cfDenSeq_le_mul_cfDenSeq_delete {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    cfDenSeq a n ≤ (a k + 1) * cfDenSeq (fun j ↦ if j < k then a j else a (j + 1)) (n - 1) := by
  have h := cfDen_le_mul_cfDen_delete (b := fun i ↦ a (i + 1)) (k := k - 1) (n := n)
    (fun i hi ↦ ha (i + 1) (by omega) (by omega)) (by omega)
  rwa [show k - 1 + 1 = k by omega, cfDen_delete_congr a hk1, ← cfDenSeq_def] at h
end DenBounds

/-- Khintchine concatenation lower bound for `cfDenSeq`. -/
theorem cfDenSeq_mul_le (a : ℕ → ℕ) (m n : ℕ) :
    cfDenSeq a m * cfDenSeq (fun i ↦ a (m + i)) n ≤ cfDenSeq a (m + n) := by
  simpa only [cfDenSeq_def, Nat.add_assoc] using
    cfDen_shift_mul_le (a := a) (m := m) (n := n) fun _ _ _ ↦ Nat.zero_le _

/-- Khintchine concatenation upper bound for `cfDenSeq`. -/
theorem cfDenSeq_add_le_two_mul {a : ℕ → ℕ} {m n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ m + n → 1 ≤ a j) :
    cfDenSeq a (m + n) ≤ 2 * (cfDenSeq a m * cfDenSeq (fun i ↦ a (m + i)) n) := by
  simpa only [cfDenSeq_def, Nat.add_assoc] using cfDen_shift_add_le_two_mul ha

/-- `1`-indexed natural continuant numerator `pₙ(a) = a 0 * qₙ(a) + cfNum (a ∘ (· + 1)) n`. -/
def cfNumSeq (a : ℕ → ℕ) (n : ℕ) : ℕ := a 0 * cfDenSeq a n + cfNum (fun i ↦ a (i + 1)) n

theorem cfNumSeq_def (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeq a n = a 0 * cfDenSeq a n + cfNum (fun i ↦ a (i + 1)) n := by rfl

@[simp, grind =] theorem cfNumSeq_zero (a : ℕ → ℕ) : cfNumSeq a 0 = a 0 := by simp [cfNumSeq_def]

@[simp, grind =] theorem cfNumSeq_one (a : ℕ → ℕ) : cfNumSeq a 1 = a 0 * a 1 + 1 := by
  simp [cfNumSeq_def]

@[simp, grind =] theorem cfNumSeq_add_two (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeq a (n + 2) = a (n + 2) * cfNumSeq a (n + 1) + cfNumSeq a n := by
  rw [cfNumSeq_def, cfNumSeq_def, cfNumSeq_def, cfDenSeq_add_two, cfNum_add_two]; ring

/-- When `a 0 = 0`, `cfNumSeq a (n + 1) = cfDenSeq (fun i ↦ a (i + 1)) n`. -/
theorem cfNumSeq_zero_head_succ {a : ℕ → ℕ} (h0 : a 0 = 0) (n : ℕ) :
    cfNumSeq a (n + 1) = cfDenSeq (fun i ↦ a (i + 1)) n := by
  rw [cfNumSeq_def, h0, zero_mul, zero_add, cfNum_succ_eq_cfDen_shift, cfDenSeq_def]

/-- Exact continuant expression `cfNumSeq a n = continuant (a 0 :: map (a ∘ (· + 1)) (range n))`. -/
theorem cfNumSeq_eq_continuant (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeq a n = continuant (a 0 :: (List.range n).map fun i ↦ a (i + 1)) := by
  cases n with | zero => simp | succ _ =>
    rw [cfNumSeq_def, cfDenSeq_eq_continuant, cfNum_succ_eq_continuant,
      range_map_cons (fun i ↦ a (i + 1)), continuant_cons_cons]

/-- `1`-indexed integer-headed continuant numerator `pₙ(a₀, a) ∈ ℤ`. -/
def cfNumSeqInt (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  a₀ * (cfDenSeq a n : ℤ) + ((cfNum (fun i ↦ a (i + 1)) n : ℕ) : ℤ)

theorem cfNumSeqInt_def (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeqInt a₀ a n = a₀ * (cfDenSeq a n : ℤ) + ((cfNum (fun i ↦ a (i + 1)) n : ℕ) : ℤ) := by
  rfl

@[simp, grind =] theorem cfNumSeqInt_zero (a₀ : ℤ) (a : ℕ → ℕ) : cfNumSeqInt a₀ a 0 = a₀ := by
  simp [cfNumSeqInt_def]

@[simp, grind =] theorem cfNumSeqInt_one (a₀ : ℤ) (a : ℕ → ℕ) :
    cfNumSeqInt a₀ a 1 = a₀ * (a 1 : ℤ) + 1 := by simp [cfNumSeqInt_def]

@[simp, grind =] theorem cfNumSeqInt_add_two (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeqInt a₀ a (n + 2) =
      (a (n + 2) : ℤ) * cfNumSeqInt a₀ a (n + 1) + cfNumSeqInt a₀ a n := by
  rw [cfNumSeqInt_def, cfNumSeqInt_def, cfNumSeqInt_def, cfDenSeq_add_two, cfNum_add_two]
  push_cast; ring

/-- Compatibility `cfNumSeqInt (a 0 : ℤ) a n = (cfNumSeq a n : ℤ)`. -/
theorem cfNumSeqInt_natCast (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeqInt (a 0 : ℤ) a n = (cfNumSeq a n : ℤ) := by simp [cfNumSeqInt_def, cfNumSeq_def]

/-- Exact continuant expression for `cfNumSeqInt` over `ℤ`. -/
theorem cfNumSeqInt_eq_continuant (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeqInt a₀ a n = continuant (a₀ :: (List.range n).map fun i ↦ (a (i + 1) : ℤ)) := by
  cases n with | zero => simp | succ k =>
    have hnum : ((cfNum (fun i ↦ a (i + 1)) (k + 1) : ℕ) : ℤ) =
        continuant ((List.range k).map fun i ↦ (a (i + 2) : ℤ)) := by
      rw [cfNum_succ_eq_continuant, cast_continuant_nat, List.map_map]; rfl
    rw [cfNumSeqInt_def, cfDenSeq_natCast_eq_continuant (R := ℤ), hnum,
      range_map_cons (fun i ↦ (a (i + 1) : ℤ)), continuant_cons_cons]

/-- **Cassini determinant identity**: `pₙ qₙ₊₁ - pₙ₊₁ qₙ = (-1) ^ (n + 1)`. -/
theorem cfNumSeqInt_mul_cfDenSeq_sub (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeqInt a₀ a n * (cfDenSeq a (n + 1) : ℤ) -
      cfNumSeqInt a₀ a (n + 1) * (cfDenSeq a n : ℤ) = (-1 : ℤ) ^ (n + 1) := by
  set l : List ℤ := (List.range n).map fun i ↦ (a (i + 1) : ℤ)
  have hcas := continuant_mul_sub_mul a₀ l (a (n + 1) : ℤ)
  rw [show l.length = n by simp [l], List.cons_append] at hcas
  rw [cfNumSeqInt_eq_continuant, cfNumSeqInt_eq_continuant, cfDenSeq_natCast_eq_continuant (R := ℤ),
    cfDenSeq_natCast_eq_continuant (R := ℤ), range_map_append_last (fun i ↦ (a (i + 1) : ℤ)) n,
    pow_succ]; linear_combination -hcas

/-- Universal coprimality of adjacent continuant numerators and denominators in `ℤ`. -/
theorem isCoprime_cfNumSeqInt_cfDenSeq (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    IsCoprime (cfNumSeqInt a₀ a n) (cfDenSeq a n : ℤ) := by
  rw [cfNumSeqInt_eq_continuant, cfDenSeq_natCast_eq_continuant (R := ℤ)]
  exact isCoprime_continuant_cons a₀ _

/-- **Two-step determinant identity**: `pₙ qₙ₊₂ - pₙ₊₂ qₙ = (-1) ^ (n + 1) * a (n + 2)`. -/
theorem cfNumSeqInt_mul_cfDenSeq_sub_add_two (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeqInt a₀ a n * (cfDenSeq a (n + 2) : ℤ) -
      cfNumSeqInt a₀ a (n + 2) * (cfDenSeq a n : ℤ) = (-1 : ℤ) ^ (n + 1) * (a (n + 2) : ℤ) := by
  rw [cfDenSeq_add_two, cfNumSeqInt_add_two]; push_cast
  linear_combination (a (n + 2) : ℤ) * cfNumSeqInt_mul_cfDenSeq_sub a₀ a n

private lemma cfDiv_sub_of_det {p₁ q₁ p₂ q₂ d : ℝ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (h : p₁ * q₂ - p₂ * q₁ = d) : p₁ / q₁ - p₂ / q₂ = d / (q₂ * q₁) := by
  field_simp [hq₁, hq₂]; linear_combination h

/-- One-step convergent difference `pₙ / qₙ - pₙ₊₁ / qₙ₊₁ = (-1) ^ (n + 1) / (qₙ₊₁ * qₙ)`. -/
theorem cfNumSeqInt_div_sub_succ (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) :
    (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n - (cfNumSeqInt a₀ a (n + 1) : ℝ) / cfDenSeq a (n + 1) =
      (-1 : ℝ) ^ (n + 1) / ((cfDenSeq a (n + 1) : ℝ) * cfDenSeq a n) :=
  cfDiv_sub_of_det (by exact_mod_cast (cfDenSeq_pos fun j h1 h2 ↦ ha j h1 (by omega)).ne')
    (by exact_mod_cast (cfDenSeq_pos ha).ne')
    (by exact_mod_cast cfNumSeqInt_mul_cfDenSeq_sub a₀ a n)

/-- One-step difference (`1 ≤ n`): `p_{n-1} / q_{n-1} - pₙ / qₙ = (-1)^n / (qₙ * q_{n-1})`. -/
theorem cfNumSeqInt_div_pred_sub (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    (cfNumSeqInt a₀ a (n - 1) : ℝ) / cfDenSeq a (n - 1) - (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n =
      (-1 : ℝ) ^ n / ((cfDenSeq a n : ℝ) * cfDenSeq a (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using cfNumSeqInt_div_sub_succ a₀ (n := k) ha

/-- Two-step difference `pₙ / qₙ - pₙ₊₂ / qₙ₊₂ = (-1)^(n+1) * a (n+2) / (qₙ₊₂ * qₙ)`. -/
theorem cfNumSeqInt_div_sub_add_two (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 2 → 1 ≤ a j) :
    (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n - (cfNumSeqInt a₀ a (n + 2) : ℝ) / cfDenSeq a (n + 2) =
      (-1 : ℝ) ^ (n + 1) * a (n + 2) / ((cfDenSeq a (n + 2) : ℝ) * cfDenSeq a n) :=
  cfDiv_sub_of_det (by exact_mod_cast (cfDenSeq_pos fun j h1 h2 ↦ ha j h1 (by omega)).ne')
    (by exact_mod_cast (cfDenSeq_pos ha).ne')
    (by exact_mod_cast cfNumSeqInt_mul_cfDenSeq_sub_add_two a₀ a n)

/-- Two-step difference (`2 ≤ n`):
`p_{n-2} / q_{n-2} - pₙ / qₙ = (-1) ^ (n - 1) * a n / (qₙ * q_{n-2})`. -/
theorem cfNumSeqInt_div_sub_two_sub (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    (cfNumSeqInt a₀ a (n - 2) : ℝ) / cfDenSeq a (n - 2) - (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n =
      (-1 : ℝ) ^ (n - 1) * a n / ((cfDenSeq a n : ℝ) * cfDenSeq a (n - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using cfNumSeqInt_div_sub_add_two a₀ (n := k) ha
end ContinuantSeqOneIndexed

/-! ### Finite Continued-Fraction Evaluation, Möbius Folding, and Galois Reversal -/

section FinEvalDivisionRing
variable {K : Type*} [DivisionRing K]
/-- Tail evaluation `[0; b₁, …, bₙ]` over a division ring `K`. -/
def finEvalTail : List K → K
  | [] => 0
  | b :: rest => gaussBranch b (finEvalTail rest)

theorem finEvalTail_def (l : List K) :
    finEvalTail l = match l with | [] => 0 | b :: rest => gaussBranch b (finEvalTail rest) := by
  cases l <;> rfl

@[simp, grind =] theorem finEvalTail_nil : finEvalTail ([] : List K) = 0 := by rfl

@[simp, grind =] theorem finEvalTail_cons (b : K) (rest : List K) :
    finEvalTail (b :: rest) = gaussBranch b (finEvalTail rest) := by rfl

/-- `finEvalTail l` coincides with the right fold `l.foldr gaussBranch 0`. -/
theorem finEvalTail_eq_foldr : ∀ l : List K, finEvalTail l = l.foldr gaussBranch 0
  | [] => by rfl
  | b :: rest => by rw [finEvalTail_cons, List.foldr_cons, finEvalTail_eq_foldr rest]

/-- Concatenation compatibility `finEvalTail (u ++ v) = u.foldr gaussBranch (finEvalTail v)`. -/
theorem finEvalTail_append (u v : List K) :
    finEvalTail (u ++ v) = u.foldr gaussBranch (finEvalTail v) := by
  rw [finEvalTail_eq_foldr, List.foldr_append, ← finEvalTail_eq_foldr]

/-- Unconditional trailing collapse identity `[0; l, c, 1] = [0; l, c + 1]`. -/
theorem finEvalTail_append_collapse (l : List K) (c : K) :
    finEvalTail (l ++ [c, 1]) = finEvalTail (l ++ [c + 1]) := by
  rw [finEvalTail_append, finEvalTail_append]; congr 1; simp [gaussBranch_eq_inv]
end FinEvalDivisionRing

section MobiusFold
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- Strictly positive entries yield `0 < continuant l` over a strictly ordered field. -/
theorem continuant_pos_of_pos : ∀ {l : List K}, (∀ b ∈ l, 0 < b) → 0 < continuant l
  | [], _ => by simp
  | [b], hb => by simpa using hb b List.mem_cons_self
  | a :: b :: rest, h => by
    have hbr : ∀ x ∈ b :: rest, 0 < x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    rw [continuant_cons_cons]
    exact add_pos (mul_pos (h a List.mem_cons_self) (continuant_pos_of_pos hbr))
      (continuant_pos_of_pos fun x hx ↦ hbr x (List.mem_cons_of_mem b hx))

/-- **Unified Möbius fold identity**: for strictly positive `l` and `t ≥ 0`,
`l.foldr gaussBranch t = (M(l)₁,₀ + M(l)₁,₁ * t) / (M(l)₀,₀ + M(l)₀,₁ * t)`. -/
theorem foldr_gaussBranch_eq_div :
    ∀ {l : List K} {t : K}, (∀ b ∈ l, 0 < b) → 0 ≤ t →
      l.foldr gaussBranch t =
        (continuantMatrix l 1 0 + continuantMatrix l 1 1 * t) /
          (continuantMatrix l 0 0 + continuantMatrix l 0 1 * t)
  | [], _, _, _ => by simp
  | a :: rest, t, h, ht => by
    have hr : ∀ x ∈ rest, 0 < x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    set M := continuantMatrix rest
    have hd : 0 < M 0 0 + M 0 1 * t := add_pos_of_pos_of_nonneg
      (by simpa [M] using continuant_pos_of_pos hr)
      (mul_nonneg (continuantMatrix_nonneg (fun x hx ↦ (hr x hx).le) 0 1) ht)
    have hcomb : a + (M 1 0 + M 1 1 * t) / (M 0 0 + M 0 1 * t) =
        (a * (M 0 0 + M 0 1 * t) + (M 1 0 + M 1 1 * t)) / (M 0 0 + M 0 1 * t) := by
      symm; rw [add_div, mul_div_cancel_right₀ a hd.ne']
    rw [List.foldr_cons, foldr_gaussBranch_eq_div hr ht, gaussBranch_eq_inv, hcomb, inv_div]
    simp only [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero,
      simpStepMatrix_zero_one, simpStepMatrix_one_zero, simpStepMatrix_one_one, one_mul, zero_mul,
      add_zero, M]
    congr 1; ring

/-- Exact continuant ratio `h + finEvalTail l = continuant (h :: l) / continuant l`. -/
theorem add_finEvalTail_eq_div_continuant (h : K) {l : List K} (hl : ∀ b ∈ l, 0 < b) :
    h + finEvalTail l = continuant (h :: l) / continuant l := by
  have htail : finEvalTail l = continuantMatrix l 1 0 / continuant l := by
    rw [finEvalTail_eq_foldr, foldr_gaussBranch_eq_div hl le_rfl]; simp
  have hnum : h * continuant l + continuantMatrix l 1 0 = continuant (h :: l) := by
    cases l with | nil => simp | cons _ _ => rw [continuantMatrix_one_zero, continuant_cons_cons]
  rw [htail, ← hnum, add_div, mul_div_cancel_right₀ _ (continuant_pos_of_pos hl).ne']
end MobiusFold

section FinEvalRealAndList
/-- Finite real continued-fraction evaluation `[x₀; x₁, …, xₙ]` on `List ℝ`. -/
noncomputable def finEvalReal : List ℝ → ℝ
  | [] => 0
  | x :: rest => x + finEvalTail rest

theorem finEvalReal_def (l : List ℝ) :
    finEvalReal l = match l with | [] => 0 | x :: rest => x + finEvalTail rest := by
  cases l <;> rfl

@[simp, grind =] theorem finEvalReal_nil : finEvalReal [] = 0 := by rfl

@[simp, grind =] theorem finEvalReal_cons (x : ℝ) (rest : List ℝ) :
    finEvalReal (x :: rest) = x + finEvalTail rest := by rfl

/-- Top-down recurrence `finEvalReal (x :: y :: rest) = x + (finEvalReal (y :: rest))⁻¹`. -/
theorem finEvalReal_cons_cons (x y : ℝ) (rest : List ℝ) :
    finEvalReal (x :: y :: rest) = x + (finEvalReal (y :: rest))⁻¹ := by simp [gaussBranch_eq_inv]

/-- Exact continuant ratio `finEvalReal (x :: rest) = continuant (x :: rest) / continuant rest`. -/
theorem finEvalReal_eq_div_continuant (x : ℝ) {rest : List ℝ} (h : ∀ b ∈ rest, 0 < b) :
    finEvalReal (x :: rest) = continuant (x :: rest) / continuant rest :=
  add_finEvalTail_eq_div_continuant x h

/-- Finite integer-headed simple continued fraction `[a₀; b₁, …, bₙ] ∈ ℝ`. -/
noncomputable def finEvalList (a₀ : ℤ) (l : List ℕ) : ℝ := (a₀ : ℝ) + finEvalTail (l.map Nat.cast)

theorem finEvalList_def (a₀ : ℤ) (l : List ℕ) :
    finEvalList a₀ l = (a₀ : ℝ) + finEvalTail (l.map Nat.cast) := by rfl

@[simp, grind =] theorem finEvalList_nil (a₀ : ℤ) : finEvalList a₀ [] = (a₀ : ℝ) := by
  simp [finEvalList_def]

@[simp, grind =] theorem finEvalList_cons (a₀ : ℤ) (b : ℕ) (rest : List ℕ) :
    finEvalList a₀ (b :: rest) = (a₀ : ℝ) + (finEvalList (b : ℤ) rest)⁻¹ := by
  simp [finEvalList_def, gaussBranch_eq_inv]

/-- Additive head splitting `finEvalList a₀ l = (a₀ : ℝ) + finEvalList 0 l`. -/
theorem finEvalList_eq_add (a₀ : ℤ) (l : List ℕ) :
    finEvalList a₀ l = (a₀ : ℝ) + finEvalList 0 l := by simp [finEvalList_def]

private lemma mem_map_cast_pos {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    ∀ x ∈ l.map (Nat.cast : ℕ → ℝ), (0 : ℝ) < x := fun _ hx ↦ by
  rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact Nat.cast_pos.mpr (hl b hb)

/-- Exact continuant ratio for `finEvalList` when all tail digits satisfy `1 ≤ b`. -/
theorem finEvalList_eq_div_continuant (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    finEvalList a₀ l = continuant ((a₀ : ℝ) :: l.map Nat.cast) / continuant (l.map Nat.cast) :=
  add_finEvalTail_eq_div_continuant (a₀ : ℝ) (mem_map_cast_pos hl)

/-- Bridge from `finEvalList` to `GenContFract.ofSimpList`. -/
theorem finEvalList_eq_convs_ofSimpList (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    finEvalList a₀ l = (ofSimpList (a₀ : ℝ) (l.map Nat.cast)).convs l.length := by
  rw [finEvalList_eq_div_continuant a₀ hl, conv_eq_num_div_den,
    ← List.length_map (f := (Nat.cast : ℕ → ℝ)), nums_ofSimpList_length, dens_ofSimpList_length]

/-- Unconditional trailing collapse identity `[a₀; l, c, 1] = [a₀; l, c + 1]`. -/
theorem finEvalList_append_collapse (a₀ : ℤ) (l : List ℕ) (c : ℕ) :
    finEvalList a₀ (l ++ [c, 1]) = finEvalList a₀ (l ++ [c + 1]) := by
  simp only [finEvalList_def, List.map_append, List.map_cons, List.map_nil, Nat.cast_one,
    Nat.cast_add]
  exact congrArg ((a₀ : ℝ) + ·) (finEvalTail_append_collapse (l.map Nat.cast) (c : ℝ))

/-- `n`-th finite convergent `[a₀; a 1, …, a n] ∈ ℝ` for integer head `a₀ : ℤ`. -/
noncomputable def finEvalInt (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  finEvalList a₀ ((List.range n).map fun i ↦ a (i + 1))

theorem finEvalInt_def (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    finEvalInt a₀ a n = finEvalList a₀ ((List.range n).map fun i ↦ a (i + 1)) := by rfl

@[simp, grind =] theorem finEvalInt_zero (a₀ : ℤ) (a : ℕ → ℕ) : finEvalInt a₀ a 0 = (a₀ : ℝ) := by
  simp [finEvalInt_def]

/-- Additive head splitting `finEvalInt a₀ a n = (a₀ : ℝ) + finEvalInt 0 a n`. -/
theorem finEvalInt_eq_add (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    finEvalInt a₀ a n = (a₀ : ℝ) + finEvalInt 0 a n := finEvalList_eq_add a₀ _

/-- Top-down shift recurrence `finEvalInt a₀ a (n + 1) = a₀ + (finEvalInt (a 1) (shift a) n)⁻¹`. -/
theorem finEvalInt_succ_eq (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    finEvalInt a₀ a (n + 1) = (a₀ : ℝ) + (finEvalInt (a 1 : ℤ) (fun i ↦ a (i + 1)) n)⁻¹ := by
  rw [finEvalInt_def, finEvalInt_def, range_map_cons (fun i ↦ a (i + 1)), finEvalList_cons]

private lemma mem_range_map_one_le {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    ∀ b ∈ (List.range n).map fun i ↦ a (i + 1), 1 ≤ b := fun _ hb ↦ by
  rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
  exact ha (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)

/-- Exact rational evaluation `finEvalInt a₀ a n = pₙ(a₀, a) / qₙ(a)`. -/
theorem finEvalInt_eq_div (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    finEvalInt a₀ a n = (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n := by
  have hnum : (cfNumSeqInt a₀ a n : ℝ) =
      continuant ((a₀ : ℝ) :: (List.range n).map fun i ↦ (a (i + 1) : ℝ)) := by
    rw [cfNumSeqInt_eq_continuant, cast_continuant_int, List.map_cons, List.map_map]
    simp [Function.comp_def]
  rw [finEvalInt_def, finEvalList_eq_div_continuant a₀ (mem_range_map_one_le ha), hnum,
    cfDenSeq_natCast_eq_continuant (R := ℝ), List.map_map]; rfl

/-- `n`-th finite convergent `[a 0; a 1, …, a n] ∈ ℝ` with natural head `a 0`. -/
noncomputable def finEval (a : ℕ → ℕ) (n : ℕ) : ℝ := finEvalInt (a 0 : ℤ) a n

theorem finEval_def (a : ℕ → ℕ) (n : ℕ) : finEval a n = finEvalInt (a 0 : ℤ) a n := by rfl

@[simp, grind =] theorem finEval_zero (a : ℕ → ℕ) : finEval a 0 = (a 0 : ℝ) := by
  simp [finEval_def]

/-- Exact rational evaluation `finEval a n = pₙ(a) / qₙ(a)`. -/
theorem finEval_eq_div {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    finEval a n = (cfNumSeq a n : ℝ) / cfDenSeq a n := by
  rw [finEval_def, finEvalInt_eq_div _ ha, cfNumSeqInt_natCast, Int.cast_natCast]

private lemma continuantMatrix_range_entries (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let l : List ℝ := (List.range n).map fun i ↦ (a (i + 1) : ℝ)
    continuantMatrix l 0 0 = cfDenSeq a n ∧ continuantMatrix l 0 1 = cfDenSeq a (n - 1) ∧
    continuantMatrix l 1 0 = ((cfNum (fun i ↦ a (i + 1)) n : ℕ) : ℝ) ∧
    continuantMatrix l 1 1 = ((cfNum (fun i ↦ a (i + 1)) (n - 1) : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only; rw [Nat.add_sub_cancel]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [continuantMatrix_zero_zero, cfDenSeq_natCast_eq_continuant]
  · rw [range_map_append_last (fun i ↦ (a (i + 1) : ℝ)), continuantMatrix_zero_one,
      cfDenSeq_natCast_eq_continuant]
  · rw [range_map_cons (fun i ↦ (a (i + 1) : ℝ)), continuantMatrix_one_zero,
      cfNum_succ_eq_continuant, cast_continuant_nat, List.map_map]; rfl
  · cases k with | zero => simp | succ m =>
      rw [range_map_append_last (fun i ↦ (a (i + 1) : ℝ)),
        range_map_cons (fun i ↦ (a (i + 1) : ℝ)), continuantMatrix_one_one,
        cfNum_succ_eq_continuant, cast_continuant_nat, List.map_map]; rfl

/-- **Möbius fold formula**: for `1 ≤ n`, `1 ≤ a j` (`1 ≤ j ≤ n`), and `t ≥ 0`,
`a₀ + [a 1, …, a n].foldr gaussBranch t = (pₙ + t * pₙ₋₁) / (qₙ + t * qₙ₋₁)`. -/
theorem add_foldr_gaussBranch_eq_mobius (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    (a₀ : ℝ) + ((List.range n).map fun i ↦ (a (i + 1) : ℝ)).foldr gaussBranch t =
      ((cfNumSeqInt a₀ a n : ℝ) + t * cfNumSeqInt a₀ a (n - 1)) /
        ((cfDenSeq a n : ℝ) + t * cfDenSeq a (n - 1)) := by
  have hpos : ∀ b ∈ (List.range n).map (fun i ↦ (a (i + 1) : ℝ)), 0 < b := fun _ hb ↦ by
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    exact Nat.cast_pos.mpr (ha (i + 1) (by omega) (by have := List.mem_range.mp hi; omega))
  obtain ⟨h00, h01, h10, h11⟩ := continuantMatrix_range_entries a hn
  have hqn : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  rw [foldr_gaussBranch_eq_div hpos ht, h00, h01, h10, h11, cfNumSeqInt_def, cfNumSeqInt_def]
  push_cast
  field_simp [show (cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ) * t ≠ 0 by positivity,
    show (cfDenSeq a n : ℝ) + t * cfDenSeq a (n - 1) ≠ 0 by positivity]; ring

/-- **Right-tail substitution**: for `2 ≤ n`, `1 ≤ a j` (`1 ≤ j ≤ n - 1`), and `0 < y`,
`a₀ + [0; a 1, …, a (n - 1), y] = (y * p_{n-1} + p_{n-2}) / (y * q_{n-1} + q_{n-2})`. -/
theorem add_finEvalTail_append_real_eq_mobius (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n - 1 → 1 ≤ a j) {y : ℝ} (hy : 0 < y) :
    (a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [y]) =
      (y * cfNumSeqInt a₀ a (n - 1) + cfNumSeqInt a₀ a (n - 2)) /
        (y * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) := by
  rw [finEvalTail_append, finEvalTail_cons, finEvalTail_nil, gaussBranch_zero_right]
  have hfold := add_foldr_gaussBranch_eq_mobius a₀ (a := a) (n := n - 1) (by omega) ha
    (inv_nonneg.mpr hy.le)
  rw [show n - 1 - 1 = n - 2 by omega] at hfold; rw [hfold]
  have hq : (0 : ℝ) < cfDenSeq a (n - 1) := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  field_simp [hy.ne', show (cfDenSeq a (n - 1) : ℝ) + y⁻¹ * cfDenSeq a (n - 2) ≠ 0 by positivity,
    show y * cfDenSeq a (n - 1) + cfDenSeq a (n - 2) ≠ 0 by positivity]

/-! ### Galois Reversal Formulas -/

private lemma continuant_div_eq_finEvalList_reverse {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) (c : ℕ) :
    ((continuant (l ++ [c]) : ℕ) : ℝ) / ((continuant l : ℕ) : ℝ) =
      finEvalList (c : ℤ) l.reverse := by
  rw [finEvalList_eq_div_continuant (c : ℤ) fun b hb ↦ hl b (List.mem_reverse.mp hb),
    Int.cast_natCast, List.map_reverse, cast_continuant_nat, cast_continuant_nat,
    show (c : ℝ) :: (l.map (Nat.cast : ℕ → ℝ)).reverse = ((l ++ [c]).map Nat.cast).reverse by
      rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append], continuant_reverse, continuant_reverse]

/-- **Galois reversal for denominators**: `qₙ / qₙ₋₁ = [aₙ; aₙ₋₁, …, a₁]` (`1 ≤ n`). -/
theorem cfDenSeq_div_prev_eq_finEvalList {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) :
    (cfDenSeq a n : ℝ) / cfDenSeq a (n - 1) =
      finEvalList (a n : ℤ) ((List.range (n - 1)).map fun i ↦ a (n - 1 - i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, cfDenSeq_eq_continuant, cfDenSeq_eq_continuant,
    range_map_append_last (fun i ↦ a (i + 1)), ← range_map_reverse_eq a m]
  exact continuant_div_eq_finEvalList_reverse
    (mem_range_map_one_le fun j h1 h2 ↦ ha j h1 (by omega)) (a (m + 1))

/-- **Galois reversal for numerators (`a 0 ≠ 0`)**: `pₙ / pₙ₋₁ = [aₙ; aₙ₋₁, …, a₁, a₀]`. -/
theorem cfNumSeq_div_prev_eq_finEvalList_of_ne_zero {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (h0 : a 0 ≠ 0) (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) :
    (cfNumSeq a n : ℝ) / cfNumSeq a (n - 1) =
      finEvalList (a n : ℤ) ((List.range n).map fun i ↦ a (n - 1 - i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, cfNumSeq_eq_continuant, cfNumSeq_eq_continuant,
    range_map_append_last (fun i ↦ a (i + 1)), ← List.cons_append,
    show (List.range (m + 1)).map (fun i ↦ a (m - i)) =
        (a 0 :: (List.range m).map fun i ↦ a (i + 1)).reverse by
      rw [List.reverse_cons, range_map_reverse_eq, range_map_append_last (fun i ↦ a (m - i)),
        Nat.sub_self]]
  refine continuant_div_eq_finEvalList_reverse (fun b hb ↦ ?_) (a (m + 1))
  rcases List.mem_cons.mp hb with rfl | hm
  · omega
  · exact mem_range_map_one_le (fun j h1 h2 ↦ ha j h1 (by omega)) _ hm

/-- **Galois reversal for numerators (`a 0 = 0`)**: `pₙ / pₙ₋₁ = [aₙ; aₙ₋₁, …, a₂]`. -/
theorem cfNumSeq_div_prev_eq_finEvalList_of_zero {a : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (h0 : a 0 = 0) (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) :
    (cfNumSeq a n : ℝ) / cfNumSeq a (n - 1) =
      finEvalList (a n : ℤ) ((List.range (n - 2)).map fun i ↦ a (n - 1 - i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    cfNumSeq_zero_head_succ h0 (m + 1), cfNumSeq_zero_head_succ h0 m]
  have hgal := cfDenSeq_div_prev_eq_finEvalList (a := fun i ↦ a (i + 1)) (n := m + 1) (by omega)
    fun i hi1 hi2 ↦ ha (i + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hgal; rw [hgal]; congr 1
  exact List.map_congr_left fun i hi ↦ by have := List.mem_range.mp hi; congr 1; omega

/-- Combined **Galois reversal for numerators** under `1 ≤ n` and `n + a 0 ≠ 1`. -/
theorem cfNumSeq_div_prev_eq_finEvalList {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hne : n + a 0 ≠ 1) (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) :
    (cfNumSeq a n : ℝ) / cfNumSeq a (n - 1) =
      if a 0 = 0 then finEvalList (a n : ℤ) ((List.range (n - 2)).map fun i ↦ a (n - 1 - i))
      else finEvalList (a n : ℤ) ((List.range n).map fun i ↦ a (n - 1 - i)) := by
  by_cases h0 : a 0 = 0
  · simp [h0, cfNumSeq_div_prev_eq_finEvalList_of_zero (by omega) h0 ha]
  · simp [h0, cfNumSeq_div_prev_eq_finEvalList_of_ne_zero hn h0 ha]
end FinEvalRealAndList

/-! ### Infinite Continued-Fraction Evaluation, Convergence, and Irrationality -/

section InfEval
/-- Infinite simple continued-fraction evaluation `[a₀; a 1, a 2, …] ∈ ℝ` via `Filter.limUnder`. -/
noncomputable def infEvalInt (a₀ : ℤ) (a : ℕ → ℕ) : ℝ := limUnder atTop (finEvalInt a₀ a)

theorem infEvalInt_def (a₀ : ℤ) (a : ℕ → ℕ) :
    infEvalInt a₀ a = limUnder atTop (finEvalInt a₀ a) := by rfl

/-- Infinite simple continued-fraction evaluation `[a 0; a 1, a 2, …] ∈ ℝ`. -/
noncomputable def infEval (a : ℕ → ℕ) : ℝ := infEvalInt (a 0 : ℤ) a

theorem infEval_def (a : ℕ → ℕ) : infEval a = infEvalInt (a 0 : ℤ) a := by rfl

/-- Absolute one-step gap `|finEvalInt a₀ a (n + 1) - finEvalInt a₀ a n| = 1 / (qₙ * qₙ₊₁)`. -/
theorem abs_finEvalInt_succ_sub (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) :
    |finEvalInt a₀ a (n + 1) - finEvalInt a₀ a n| =
      1 / ((cfDenSeq a n : ℝ) * cfDenSeq a (n + 1)) := by
  rw [abs_sub_comm, finEvalInt_eq_div a₀ fun j h1 h2 ↦ ha j h1 (by omega), finEvalInt_eq_div a₀ ha,
    cfNumSeqInt_div_sub_succ a₀ ha, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos (Nat.cast_pos.mpr (cfDenSeq_pos ha))
      (Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 h2 ↦ ha j h1 (by omega)))), mul_comm]

private lemma cfDenSeq_real_pos {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    (0 : ℝ) < cfDenSeq a k := Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ ha j hj)

section RegularParam
variable (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
include ha
/-- Even convergents `k ↦ finEvalInt a₀ a (2 * k)` are strictly increasing. -/
theorem strictMono_finEvalInt_even : StrictMono fun k ↦ finEvalInt a₀ a (2 * k) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h : finEvalInt a₀ a (2 * k) - finEvalInt a₀ a (2 * k + 2) =
        -(a (2 * k + 2) : ℝ) / ((cfDenSeq a (2 * k + 2) : ℝ) * cfDenSeq a (2 * k)) := by
      rw [finEvalInt_eq_div a₀ fun j hj _ ↦ ha j hj, finEvalInt_eq_div a₀ fun j hj _ ↦ ha j hj,
        cfNumSeqInt_div_sub_add_two a₀ fun j hj _ ↦ ha j hj,
        show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add], neg_one_mul]
    have hpos := div_pos (Nat.cast_pos (α := ℝ).mpr (ha (2 * k + 2) (by omega)))
      (mul_pos (cfDenSeq_real_pos ha (2 * k + 2)) (cfDenSeq_real_pos ha (2 * k)))
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]; rw [neg_div] at h; linarith

/-- Odd convergents `k ↦ finEvalInt a₀ a (2 * k + 1)` are strictly decreasing. -/
theorem strictAnti_finEvalInt_odd : StrictAnti fun k ↦ finEvalInt a₀ a (2 * k + 1) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    have h : finEvalInt a₀ a (2 * k + 1) - finEvalInt a₀ a (2 * k + 3) =
        (a (2 * k + 3) : ℝ) / ((cfDenSeq a (2 * k + 3) : ℝ) * cfDenSeq a (2 * k + 1)) := by
      rw [finEvalInt_eq_div a₀ fun j hj _ ↦ ha j hj, finEvalInt_eq_div a₀ fun j hj _ ↦ ha j hj,
        show 2 * k + 3 = (2 * k + 1) + 2 by omega,
        cfNumSeqInt_div_sub_add_two a₀ fun j hj _ ↦ ha j hj,
        show (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 by rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; simp,
        one_mul]
    have hpos := div_pos (Nat.cast_pos (α := ℝ).mpr (ha (2 * k + 3) (by omega)))
      (mul_pos (cfDenSeq_real_pos ha (2 * k + 3)) (cfDenSeq_real_pos ha (2 * k + 1)))
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]; linarith

/-- Every even convergent is strictly smaller than every odd convergent. -/
theorem finEvalInt_even_lt_odd (j k : ℕ) :
    finEvalInt a₀ a (2 * j) < finEvalInt a₀ a (2 * k + 1) := by
  set m := max j k
  have hstep : finEvalInt a₀ a (2 * m) - finEvalInt a₀ a (2 * m + 1) =
      -(1 / ((cfDenSeq a (2 * m + 1) : ℝ) * cfDenSeq a (2 * m))) := by
    rw [finEvalInt_eq_div a₀ fun i hi _ ↦ ha i hi, finEvalInt_eq_div a₀ fun i hi _ ↦ ha i hi,
      cfNumSeqInt_div_sub_succ a₀ fun i hi _ ↦ ha i hi,
      show (-1 : ℝ) ^ (2 * m + 1) = -1 by simp [pow_add], neg_div]
  have hpos := div_pos one_pos
    (mul_pos (cfDenSeq_real_pos ha (2 * m + 1)) (cfDenSeq_real_pos ha (2 * m)))
  exact lt_of_le_of_lt ((strictMono_finEvalInt_even a₀ ha).monotone (le_max_left j k))
    (lt_of_lt_of_le (by linarith) ((strictAnti_finEvalInt_odd a₀ ha).antitone (le_max_right j k)))

private lemma exists_tendsto_finEvalInt :
    ∃ L : ℝ, Tendsto (finEvalInt a₀ a) atTop (𝓝 L) ∧
      (∀ k, finEvalInt a₀ a (2 * k) < L) ∧ (∀ k, L < finEvalInt a₀ a (2 * k + 1)) := by
  have he := strictMono_finEvalInt_even a₀ ha; have ho := strictAnti_finEvalInt_odd a₀ ha
  have he_bdd : BddAbove (range fun k ↦ finEvalInt a₀ a (2 * k)) :=
    ⟨finEvalInt a₀ a 1, by rintro _ ⟨k, rfl⟩; exact (finEvalInt_even_lt_odd a₀ ha k 0).le⟩
  have ho_bdd : BddBelow (range fun k ↦ finEvalInt a₀ a (2 * k + 1)) :=
    ⟨finEvalInt a₀ a 0, by rintro _ ⟨k, rfl⟩; exact (finEvalInt_even_lt_odd a₀ ha 0 k).le⟩
  have hte := tendsto_atTop_ciSup he.monotone he_bdd
  have hto := tendsto_atTop_ciInf ho.antitone ho_bdd
  have hdiff : Tendsto (fun k ↦ finEvalInt a₀ a (2 * k + 1) - finEvalInt a₀ a (2 * k))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sub_nonneg.mpr (finEvalInt_even_lt_odd a₀ ha k k).le) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hgap := abs_finEvalInt_succ_sub a₀ (a := a) (n := 2 * k) fun j hj _ ↦ ha j hj
    rw [abs_of_nonneg (sub_nonneg.mpr (finEvalInt_even_lt_odd a₀ ha k k).le)] at hgap; rw [hgap]
    have h1 : (1 : ℝ) ≤ cfDenSeq a (2 * k) := by
      exact_mod_cast one_le_cfDenSeq (a := a) (n := 2 * k) fun j hj _ ↦ ha j hj
    have h2 : ((k : ℝ) + 1) ≤ cfDenSeq a (2 * k + 1) := by
      have := le_cfDenSeq (a := a) (n := 2 * k + 1) fun j hj _ ↦ ha j hj
      exact_mod_cast (by omega : k + 1 ≤ cfDenSeq a (2 * k + 1))
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hLeq : (⨆ k, finEvalInt a₀ a (2 * k)) = ⨅ k, finEvalInt a₀ a (2 * k + 1) := by
    linarith [tendsto_nhds_unique (hto.sub hte) hdiff]
  refine ⟨_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    fun k ↦ lt_of_lt_of_le (he (Nat.lt_succ_self k)) (le_ciSup he_bdd (k + 1)),
    fun k ↦ hLeq ▸ lt_of_le_of_lt (ciInf_le ho_bdd (k + 1)) (ho (Nat.lt_succ_self k))⟩
  obtain ⟨Ne, hNe⟩ := Metric.tendsto_atTop.mp hte ε hε
  obtain ⟨No, hNo⟩ := Metric.tendsto_atTop.mp hto ε hε
  refine ⟨2 * max Ne No + 1, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hNe k (by omega)
  · rw [hLeq]; exact hNo k (by omega)

/-- **Convergence of finite convergents**: `finEvalInt a₀ a n → infEvalInt a₀ a`. -/
theorem tendsto_finEvalInt : Tendsto (finEvalInt a₀ a) atTop (𝓝 (infEvalInt a₀ a)) := by
  obtain ⟨_, hL, -, -⟩ := exists_tendsto_finEvalInt a₀ ha
  rw [infEvalInt_def, hL.limUnder_eq]; exact hL

/-- Additive head splitting `infEvalInt a₀ a = (a₀ : ℝ) + infEvalInt 0 a`. -/
theorem infEvalInt_eq_add : infEvalInt a₀ a = (a₀ : ℝ) + infEvalInt 0 a :=
  tendsto_nhds_unique (tendsto_finEvalInt a₀ ha) <| by
    convert (tendsto_finEvalInt 0 ha).const_add (a₀ : ℝ) using 1
    ext n; exact finEvalInt_eq_add a₀ a n

/-- Strict lower bracketing `finEvalInt a₀ a (2 * k) < infEvalInt a₀ a`. -/
theorem finEvalInt_even_lt_infEvalInt (k : ℕ) : finEvalInt a₀ a (2 * k) < infEvalInt a₀ a := by
  obtain ⟨_, hL, he, -⟩ := exists_tendsto_finEvalInt a₀ ha
  rw [infEvalInt_def, hL.limUnder_eq]; exact he k

/-- Strict upper bracketing `infEvalInt a₀ a < finEvalInt a₀ a (2 * k + 1)`. -/
theorem infEvalInt_lt_finEvalInt_odd (k : ℕ) : infEvalInt a₀ a < finEvalInt a₀ a (2 * k + 1) := by
  obtain ⟨_, hL, -, ho⟩ := exists_tendsto_finEvalInt a₀ ha
  rw [infEvalInt_def, hL.limUnder_eq]; exact ho k

/-- Strict approximation bound `|infEvalInt a₀ a - finEvalInt a₀ a n| < 1 / (qₙ * qₙ₊₁)`. -/
theorem abs_infEvalInt_sub_finEvalInt_lt (n : ℕ) :
    |infEvalInt a₀ a - finEvalInt a₀ a n| < 1 / ((cfDenSeq a n : ℝ) * cfDenSeq a (n + 1)) := by
  rw [← abs_finEvalInt_succ_sub a₀ (n := n) fun j hj _ ↦ ha j hj]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 := finEvalInt_even_lt_infEvalInt a₀ ha k
    have h2 := infEvalInt_lt_finEvalInt_odd a₀ ha k
    rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr (h1.trans h2))]; linarith
  · have h1 := infEvalInt_lt_finEvalInt_odd a₀ ha k
    have h2 := finEvalInt_even_lt_infEvalInt a₀ ha (k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, abs_of_neg (sub_neg.mpr h1),
      abs_of_neg (sub_neg.mpr (h2.trans h1))]; linarith
end RegularParam

section RegularZero
variable {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
include ha
/-- Convergence of natural-headed finite convergents `finEval a n → infEval a`. -/
theorem tendsto_finEval : Tendsto (finEval a) atTop (𝓝 (infEval a)) :=
  tendsto_finEvalInt (a 0 : ℤ) ha

/-- Sharp lower bound `((a 1 : ℝ) + 1)⁻¹ < infEvalInt 0 a`. -/
theorem inv_add_one_lt_infEvalInt_zero : ((a 1 : ℝ) + 1)⁻¹ < infEvalInt 0 a := by
  have h2 : ((a 1 : ℝ) + (a 2 : ℝ)⁻¹)⁻¹ < infEvalInt 0 a := by
    simpa [finEvalInt_def, List.range_succ] using finEvalInt_even_lt_infEvalInt 0 ha 1
  have : (0 : ℝ) < a 1 := Nat.cast_pos.mpr (ha 1 le_rfl)
  have : (a 2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast ha 2 (by omega))
  exact lt_of_le_of_lt (inv_anti₀ (by positivity) (by linarith)) h2

/-- Sharp upper bound `infEvalInt 0 a < (a 1 : ℝ)⁻¹`. -/
theorem infEvalInt_zero_lt_inv : infEvalInt 0 a < (a 1 : ℝ)⁻¹ := by
  simpa [finEvalInt_def, List.range_succ] using infEvalInt_lt_finEvalInt_odd 0 ha 0

/-- Positivity `0 < infEvalInt 0 a`. -/
theorem infEvalInt_zero_pos : 0 < infEvalInt 0 a := by
  simpa using finEvalInt_even_lt_infEvalInt 0 ha 0

/-- Upper unit bound `infEvalInt 0 a < 1`. -/
theorem infEvalInt_zero_lt_one : infEvalInt 0 a < 1 :=
  (infEvalInt_zero_lt_inv ha).trans_le (inv_le_one_of_one_le₀ (by exact_mod_cast ha 1 le_rfl))

/-- Sharp interval enclosure when `a 1 = 1`: `1 / 2 < infEvalInt 0 a ∧ infEvalInt 0 a < 1`. -/
theorem one_half_lt_infEvalInt_zero_of_one (h1 : a 1 = 1) :
    1 / 2 < infEvalInt 0 a ∧ infEvalInt 0 a < 1 :=
  ⟨by have hlo := inv_add_one_lt_infEvalInt_zero ha; rw [h1] at hlo; norm_num at hlo; exact hlo,
    infEvalInt_zero_lt_one ha⟩
end RegularZero

/-- Shift recurrence `infEvalInt a₀ a = a₀ + (infEvalInt (a 1) (shift a))⁻¹`. -/
theorem infEvalInt_eq_add_inv (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    infEvalInt a₀ a = (a₀ : ℝ) + (infEvalInt (a 1 : ℤ) (fun i ↦ a (i + 1)))⁻¹ := by
  have ha' : ∀ i, 1 ≤ i → 1 ≤ a (i + 1) := fun i hi ↦ ha (i + 1) (by omega)
  have htail : 0 < infEvalInt (a 1 : ℤ) (fun i ↦ a (i + 1)) := by
    rw [infEvalInt_eq_add (a 1 : ℤ) ha', Int.cast_natCast]
    linarith [Nat.cast_pos (α := ℝ).mpr (ha 1 le_rfl), infEvalInt_zero_pos ha']
  refine tendsto_nhds_unique ((tendsto_finEvalInt a₀ ha).comp (tendsto_add_atTop_nat 1)) ?_
  convert (((tendsto_finEvalInt (a 1 : ℤ) ha').inv₀ htail.ne').const_add (a₀ : ℝ)) using 1
  ext n; exact finEvalInt_succ_eq a₀ a n

/-- Gauss-branch shift recurrence `infEvalInt 0 a = gaussBranch (a 1) (infEvalInt 0 (shift a))`. -/
theorem infEvalInt_zero_eq_gaussBranch {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    infEvalInt 0 a = gaussBranch (a 1 : ℝ) (infEvalInt 0 (fun i ↦ a (i + 1))) := by
  rw [infEvalInt_eq_add_inv 0 ha, infEvalInt_eq_add (a 1 : ℤ) fun i hi ↦ ha (i + 1) (by omega),
    gaussBranch_eq_inv]; simp

/-- Gauss map shifts a zero-headed infinite continued fraction. -/
theorem gaussMap_infEvalInt_zero {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    gaussMap (infEvalInt 0 a) = infEvalInt 0 (fun i ↦ a (i + 1)) := by
  have ha' : ∀ i, 1 ≤ i → 1 ≤ a (i + 1) := fun i hi ↦ ha (i + 1) (by omega)
  rw [infEvalInt_zero_eq_gaussBranch ha, ← Int.cast_natCast (a 1)]
  exact gaussMap_gaussBranch (a 1 : ℤ) (infEvalInt_zero_pos ha').le (infEvalInt_zero_lt_one ha')

/-- Gauss digit extracts `a 1` from `infEvalInt 0 a`. -/
theorem gaussDigit_infEvalInt_zero {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    gaussDigit (infEvalInt 0 a) = (a 1 : ℤ) := by
  have ha' : ∀ i, 1 ≤ i → 1 ≤ a (i + 1) := fun i hi ↦ ha (i + 1) (by omega)
  rw [infEvalInt_zero_eq_gaussBranch ha, ← Int.cast_natCast (a 1)]
  exact gaussDigit_gaussBranch (a 1 : ℤ) (infEvalInt_zero_pos ha').le (infEvalInt_zero_lt_one ha')

/-- Iterated Gauss map shift `gaussMap^[k] (infEvalInt 0 a) = infEvalInt 0 (fun i ↦ a (k + i))`. -/
theorem iterate_gaussMap_infEvalInt_zero {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    gaussMap^[k] (infEvalInt 0 a) = infEvalInt 0 (fun i ↦ a (k + i)) := by
  induction k generalizing a with | zero => simp | succ k ih =>
    rw [Function.iterate_succ_apply, gaussMap_infEvalInt_zero ha,
      ih fun i hi ↦ ha (i + 1) (by omega)]
    congr 1; ext i; congr 1; omega

/-- Folding expansion of `infEvalInt 0 a` against its `n`-th tail. -/
theorem infEvalInt_zero_eq_foldr {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    infEvalInt 0 a = ((List.range n).map fun i ↦ (a (i + 1) : ℝ)).foldr gaussBranch
      (infEvalInt 0 (fun i ↦ a (n + i))) := by
  induction n generalizing a with | zero => simp | succ n ih =>
    rw [range_map_cons (fun i ↦ (a (i + 1) : ℝ)), List.foldr_cons,
      infEvalInt_zero_eq_gaussBranch ha,
      show (fun i ↦ a (n + 1 + i)) = fun i ↦ a (n + i + 1) by ext i; congr 1; omega,
      ← ih fun i hi ↦ ha (i + 1) (by omega)]

/-- **Möbius tail formula** (`1 ≤ n`) in terms of `tₙ = infEvalInt 0 (fun i ↦ a (n + i))`. -/
theorem infEvalInt_eq_mobius_tail (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {n : ℕ}
    (hn : 1 ≤ n) :
    infEvalInt a₀ a =
      ((cfNumSeqInt a₀ a n : ℝ) + infEvalInt 0 (fun i ↦ a (n + i)) * cfNumSeqInt a₀ a (n - 1)) /
        ((cfDenSeq a n : ℝ) + infEvalInt 0 (fun i ↦ a (n + i)) * cfDenSeq a (n - 1)) := by
  rw [infEvalInt_eq_add a₀ ha, infEvalInt_zero_eq_foldr ha n]
  exact add_foldr_gaussBranch_eq_mobius a₀ hn (fun j hj _ ↦ ha j hj)
    (infEvalInt_zero_pos fun i hi ↦ ha (n + i) (by omega)).le

/-- **Möbius complete-quotient formula** (`2 ≤ n`) for `αₙ = infEvalInt (a n) (shift^n a)`. -/
theorem infEvalInt_eq_mobius (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {n : ℕ}
    (hn : 2 ≤ n) :
    let α := infEvalInt (a n : ℤ) (fun i ↦ a (n + i))
    infEvalInt a₀ a = (α * cfNumSeqInt a₀ a (n - 1) + cfNumSeqInt a₀ a (n - 2)) /
      (α * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) := by
  dsimp only; set α := infEvalInt (a n : ℤ) (fun i ↦ a (n + i))
  have ha_cur : ∀ i, 1 ≤ i → 1 ≤ a (n + i) := fun i hi ↦ ha (n + i) (by omega)
  have hshift : infEvalInt 0 (fun i ↦ a (n - 1 + i)) = α⁻¹ := by
    simpa [show n - 1 + 1 = n by omega, show ∀ i, n - 1 + (i + 1) = n + i by omega] using
      infEvalInt_eq_add_inv 0 fun i hi ↦ ha (n - 1 + i) (by omega)
  have hα : 0 < α := by
    have := infEvalInt_eq_add (a n : ℤ) ha_cur; rw [Int.cast_natCast] at this
    linarith [Nat.cast_pos (α := ℝ).mpr (ha n (by omega)), infEvalInt_zero_pos ha_cur]
  have hmob := infEvalInt_eq_mobius_tail a₀ ha (n := n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, hshift] at hmob; rw [hmob]
  have hq := cfDenSeq_real_pos ha (n - 1)
  field_simp [hα.ne', show (cfDenSeq a (n - 1) : ℝ) + α⁻¹ * cfDenSeq a (n - 2) ≠ 0 by positivity,
    show α * cfDenSeq a (n - 1) + cfDenSeq a (n - 2) ≠ 0 by positivity]

/-- **Irrationality of infinite regular continued fractions**. -/
theorem irrational_infEvalInt (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    Irrational (infEvalInt a₀ a) := by
  rintro ⟨r, hr⟩; set n := r.den
  have hden : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hqn := cfDenSeq_real_pos ha n; have hqn1 := cfDenSeq_real_pos ha (n + 1)
  have hne : infEvalInt a₀ a ≠ finEvalInt a₀ a n := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · rw [hk]; exact (finEvalInt_even_lt_infEvalInt a₀ ha k).ne'
    · rw [hk]; exact (infEvalInt_lt_finEvalInt_odd a₀ ha k).ne
  set m : ℤ := r.num * (cfDenSeq a n : ℤ) - cfNumSeqInt a₀ a n * (r.den : ℤ)
  have hm_real : (m : ℝ) = ((r.den : ℝ) * cfDenSeq a n) *
      (infEvalInt a₀ a - finEvalInt a₀ a n) := by
    rw [← hr, finEvalInt_eq_div a₀ fun j hj _ ↦ ha j hj,
      show (r : ℝ) = (r.num : ℝ) / r.den by exact_mod_cast (Rat.num_div_den r).symm]
    push_cast [m]; field_simp [hden.ne', hqn.ne']
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
    refine mod_cast Int.one_le_abs fun hm0 ↦ ?_
    have h0 : (m : ℝ) = 0 := by exact_mod_cast hm0
    rw [hm_real, mul_eq_zero] at h0
    exact h0.elim (fun h ↦ (mul_pos hden hqn).ne' h) (sub_ne_zero.mpr hne)
  have hlt : |(m : ℝ)| < (r.den : ℝ) / cfDenSeq a (n + 1) := by
    rw [hm_real, abs_mul, abs_of_pos (mul_pos hden hqn)]
    calc _ < ((r.den : ℝ) * cfDenSeq a n) * (1 / ((cfDenSeq a n : ℝ) * cfDenSeq a (n + 1))) :=
          mul_lt_mul_of_pos_left (abs_infEvalInt_sub_finEvalInt_lt a₀ ha n) (mul_pos hden hqn)
      _ = (r.den : ℝ) / cfDenSeq a (n + 1) := by field_simp [hqn.ne', hqn1.ne']
  have hle : (r.den : ℝ) < cfDenSeq a (n + 1) := by
    have := le_cfDenSeq (a := a) (n := n + 1) fun j hj _ ↦ ha j hj
    exact_mod_cast (by omega : r.den < cfDenSeq a (n + 1))
  linarith [(div_lt_one hqn1).mpr hle]

/-- Every natural-headed infinite regular continued fraction `infEval a` is irrational. -/
theorem irrational_infEval {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) : Irrational (infEval a) :=
  irrational_infEvalInt (a 0 : ℤ) ha
end InfEval

/-! ### Canonical Partial Quotients, Gauss-Map Remainder Identity, and Bridges -/

section CanonicalDigits
/-- Canonical `1`-indexed continued-fraction partial quotients of `x ∈ [0, 1)` via
`GenContFract.gaussMap` and `GenContFract.gaussDigit`. -/
noncomputable def cfDigit (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (gaussDigit (gaussMap^[k] x)).toNat

theorem cfDigit_def (x : ℝ) (n : ℕ) :
    cfDigit x n = match n with | 0 => 0 | k + 1 => (gaussDigit (gaussMap^[k] x)).toNat := by
  cases n <;> rfl

@[simp, grind =] theorem cfDigit_zero (x : ℝ) : cfDigit x 0 = 0 := by rfl

@[simp, grind =] theorem cfDigit_succ (x : ℝ) (k : ℕ) :
    cfDigit x (k + 1) = (gaussDigit (gaussMap^[k] x)).toNat := by rfl

/-- Shift compatibility `cfDigit (gaussMap x) (k + 1) = cfDigit x (k + 2)`. -/
theorem cfDigit_gaussMap (x : ℝ) (k : ℕ) : cfDigit (gaussMap x) (k + 1) = cfDigit x (k + 2) := by
  simp [Function.iterate_succ_apply]

/-- Left-inverse law: `cfDigit (infEvalInt 0 a) n = a n` for `n ≥ 1`. -/
theorem cfDigit_infEvalInt_zero {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {n : ℕ} (hn : 1 ≤ n) :
    cfDigit (infEvalInt 0 a) n = a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cfDigit_succ, iterate_gaussMap_infEvalInt_zero ha k,
    gaussDigit_infEvalInt_zero fun i hi ↦ ha (k + i) (by omega)]; simp

private lemma cfNumSeqInt_zero_cfDigit (x : ℝ) (m : ℕ) :
    cfNumSeqInt 0 (cfDigit x) m = (cfNumSeq (cfDigit x) m : ℤ) := by
  rw [show (0 : ℤ) = (cfDigit x 0 : ℤ) by simp, cfNumSeqInt_natCast]

section UnitInterval
variable {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
include hx
/-- Iterates of `gaussMap` preserve `[0, 1)`. -/
theorem iterate_gaussMap_mem_Ico (k : ℕ) : gaussMap^[k] x ∈ Ico (0 : ℝ) 1 := by
  cases k with
  | zero => exact hx
  | succ _ => rw [Function.iterate_succ_apply']; exact gaussMap_mem_Ico _

/-- Casting `cfDigit x (k + 1)` to `ℤ` recovers `gaussDigit (gaussMap^[k] x)` on `[0, 1)`. -/
theorem cfDigit_succ_cast_int (k : ℕ) : (cfDigit x (k + 1) : ℤ) = gaussDigit (gaussMap^[k] x) := by
  rw [cfDigit_succ]; refine Int.toNat_of_nonneg ?_; rw [gaussDigit_eq_floor_inv]
  exact Int.floor_nonneg.mpr (inv_nonneg.mpr (iterate_gaussMap_mem_Ico hx k).1)

/-- Casting `cfDigit x (k + 1)` to `ℝ` recovers `gaussDigit (gaussMap^[k] x)` on `[0, 1)`. -/
theorem cfDigit_succ_cast_real (k : ℕ) :
    (cfDigit x (k + 1) : ℝ) = (gaussDigit (gaussMap^[k] x) : ℝ) := by
  rw [← Int.cast_natCast, cfDigit_succ_cast_int hx k]

/-- Positivity characterization on `[0, 1)`: `1 ≤ cfDigit x (k + 1) ↔ 0 < gaussMap^[k] x`. -/
theorem one_le_cfDigit_succ_iff (k : ℕ) : 1 ≤ cfDigit x (k + 1) ↔ 0 < gaussMap^[k] x := by
  have hy := iterate_gaussMap_mem_Ico hx k
  refine ⟨fun h ↦ lt_of_le_of_ne hy.1 fun h0 ↦ by
      rw [cfDigit_succ, ← h0, gaussDigit_zero] at h; omega, fun hpos ↦ ?_⟩
  have hfl : (1 : ℤ) ≤ gaussDigit (gaussMap^[k] x) := by
    rw [gaussDigit_eq_floor_inv, Int.le_floor]
    exact_mod_cast ((one_lt_inv₀ hpos).mpr hy.2).le
  rw [cfDigit_succ]; omega

/-- Positivity of `gaussMap^[k] x` extracted from `1 ≤ cfDigit x (k + 1)`. -/
theorem gaussMap_pos_of_mem_Ico {k : ℕ} (h : 1 ≤ cfDigit x (k + 1)) : 0 < gaussMap^[k] x :=
  (one_le_cfDigit_succ_iff hx k).mp h

/-- Bridge to `Dynamics.cfPartQuotNat` (`Ostrowski.lean`). -/
theorem cfDigit_eq_cfPartQuotNat (k : ℕ) :
    cfDigit x (k + 1) = Dynamics.cfPartQuotNat x (k + 1) := by
  rw [Dynamics.cfPartQuotNat_succ, Int.fract_eq_self.mpr hx, cfDigit_succ]

/-- Bridge to `Dynamics.convDen` (`Ostrowski.lean`). -/
theorem cfDenSeq_cfDigit_eq_convDen (n : ℕ) : cfDenSeq (cfDigit x) n = Dynamics.convDen x n := by
  rw [cfDenSeq_def, Dynamics.convDen_def]; exact cfDen_congr fun j _ ↦ cfDigit_eq_cfPartQuotNat hx j

/-- Bridge to `GenContFract.of` before termination at `k`. -/
theorem of_partDens_get?_eq_cfDigit {k : ℕ} (h : ¬ (GenContFract.of x).TerminatedAt k) :
    (GenContFract.of x).partDens.get? k = some (cfDigit x (k + 1) : ℝ) := by
  rw [of_partDens_get?_eq_gaussDigit_iterate h, Int.fract_eq_self.mpr hx, cfDigit_succ_cast_real hx]

/-- Unconditional Gauss-branch fold identity on `[0, 1)`. -/
theorem eq_foldr_gaussBranch_cfDigit (n : ℕ) :
    x = ((List.range n).map fun i ↦ (cfDigit x (i + 1) : ℝ)).foldr gaussBranch
      (gaussMap^[n] x) := by
  induction n generalizing x with | zero => simp | succ n ih =>
    rw [range_map_cons (fun i ↦ (cfDigit x (i + 1) : ℝ)), List.foldr_cons,
      show ((List.range n).map fun i ↦ (cfDigit x (i + 1 + 1) : ℝ)) =
        (List.range n).map fun i ↦ (cfDigit (gaussMap x) (i + 1) : ℝ) from
        List.map_congr_left fun i _ ↦ by rw [cfDigit_gaussMap],
      Function.iterate_succ_apply, ← ih (gaussMap_mem_Ico x), cfDigit_succ_cast_real hx 0,
      Function.iterate_zero_apply, gaussBranch_gaussDigit_gaussMap]

/-- **Gauss-map remainder identity** on `[0, 1)`:
`x = (pₙ + Tⁿ(x) * pₙ₋₁) / (qₙ + Tⁿ(x) * qₙ₋₁)`. -/
theorem eq_mobius_gaussMap {n : ℕ} (hn : 1 ≤ n) (hd : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ cfDigit x k) :
    x = ((cfNumSeq (cfDigit x) n : ℝ) + gaussMap^[n] x * cfNumSeq (cfDigit x) (n - 1)) /
      ((cfDenSeq (cfDigit x) n : ℝ) + gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1)) := by
  have hmob := add_foldr_gaussBranch_eq_mobius 0 (a := cfDigit x) hn hd
    (iterate_gaussMap_mem_Ico hx n).1
  rw [Int.cast_zero, zero_add, cfNumSeqInt_zero_cfDigit, cfNumSeqInt_zero_cfDigit,
    Int.cast_natCast, Int.cast_natCast] at hmob
  exact (eq_foldr_gaussBranch_cfDigit hx n).trans hmob

/-- **Signed Gauss-map error formula** on `[0, 1)`:
`x - pₙ / qₙ = (-1) ^ n * Tⁿ(x) / (qₙ * (qₙ + Tⁿ(x) * qₙ₋₁))`. -/
theorem sub_cfNumSeq_div_cfDenSeq_eq_gaussMap {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ cfDigit x k) :
    x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n =
      (-1 : ℝ) ^ n * gaussMap^[n] x / ((cfDenSeq (cfDigit x) n : ℝ) *
        ((cfDenSeq (cfDigit x) n : ℝ) + gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1))) := by
  have hmob := eq_mobius_gaussMap hx hn hd
  have hq : (0 : ℝ) < cfDenSeq (cfDigit x) n := Nat.cast_pos.mpr (cfDenSeq_pos hd)
  have hden : 0 < (cfDenSeq (cfDigit x) n : ℝ) + gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1) :=
    add_pos_of_pos_of_nonneg hq (mul_nonneg (iterate_gaussMap_mem_Ico hx n).1 (Nat.cast_nonneg _))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at hmob hden ⊢
  have hcas : (cfNumSeq (cfDigit x) m : ℝ) * cfDenSeq (cfDigit x) (m + 1) -
      (cfNumSeq (cfDigit x) (m + 1) : ℝ) * cfDenSeq (cfDigit x) m = (-1 : ℝ) ^ (m + 1) := by
    have h0 := cfNumSeqInt_mul_cfDenSeq_sub 0 (cfDigit x) m
    rw [cfNumSeqInt_zero_cfDigit, cfNumSeqInt_zero_cfDigit] at h0; exact_mod_cast h0
  rw [congrArg (· - _) hmob]; field_simp [hq.ne', hden.ne']
  linear_combination gaussMap^[m + 1] x * hcas

/-- If `x ∈ [0, 1)` has `1 ≤ cfDigit x n` for all `n ≥ 1`, then `x = infEvalInt 0 (cfDigit x)`. -/
theorem eq_infEvalInt_of_one_le_cfDigit (hd : ∀ n, 1 ≤ n → 1 ≤ cfDigit x n) :
    x = infEvalInt 0 (cfDigit x) := by
  have ht2 : Tendsto (fun n ↦ |x - finEvalInt 0 (cfDigit x) n|) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 : ℝ) / n) ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_abs, finEvalInt_eq_div 0 fun j hj _ ↦ hd j hj,
      cfNumSeqInt_zero_cfDigit, Int.cast_natCast,
      sub_cfNumSeq_div_cfDenSeq_eq_gaussMap hx hn fun k hk _ ↦ hd k hk]
    have ht := iterate_gaussMap_mem_Ico hx n; have hq := cfDenSeq_real_pos hd n
    have hqn : (n : ℝ) ≤ cfDenSeq (cfDigit x) n := mod_cast le_cfDenSeq fun j hj _ ↦ hd j hj
    have hq1 : (1 : ℝ) ≤ cfDenSeq (cfDigit x) n := mod_cast one_le_cfDenSeq fun j hj _ ↦ hd j hj
    set D : ℝ := (cfDenSeq (cfDigit x) n : ℝ) + gaussMap^[n] x * cfDenSeq (cfDigit x) (n - 1)
    have hD : (cfDenSeq (cfDigit x) n : ℝ) ≤ D :=
      le_add_of_nonneg_right (mul_nonneg ht.1 (Nat.cast_nonneg _))
    have hdp : 0 < (cfDenSeq (cfDigit x) n : ℝ) * D := mul_pos hq (lt_of_lt_of_le hq hD)
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg ht.1,
      abs_of_pos hdp]
    exact (div_le_div_of_nonneg_right ht.2.le hdp.le).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by nlinarith))
  exact tendsto_nhds_unique ((tendsto_iff_norm_sub_tendsto_zero).mpr <| by
    simpa [Real.norm_eq_abs, abs_sub_comm] using ht2) (tendsto_finEvalInt 0 hd)

/-- If `x ∈ [0, 1)` has `1 ≤ cfDigit x n` for all `n ≥ 1`, then `x` is irrational. -/
theorem irrational_of_one_le_cfDigit (hd : ∀ n, 1 ≤ n → 1 ≤ cfDigit x n) : Irrational x :=
  (eq_infEvalInt_of_one_le_cfDigit hx hd).symm ▸ irrational_infEvalInt 0 hd

/-- Characterization of irrationality on `[0, 1)`: `Irrational x ↔ ∀ n ≥ 1, 1 ≤ cfDigit x n`. -/
theorem irrational_iff_forall_one_le_cfDigit : Irrational x ↔ ∀ n, 1 ≤ n → 1 ≤ cfDigit x n := by
  refine ⟨fun hirr n hn ↦ ?_, irrational_of_one_le_cfDigit hx⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [one_le_cfDigit_succ_iff hx k]
  exact lt_of_le_of_ne (iterate_gaussMap_mem_Ico hx k).1 <| Ne.symm <| by
    simpa [Int.fract_eq_self.mpr hx] using Irrational.iterate_gaussMap_fract_ne_zero hirr k
end UnitInterval
end CanonicalDigits

/-! ### Domain-Authentic Witnesses -/

section Witnesses
/-- Rational evaluations and collapse witness: `[0; 1, 2] = 2 / 3`, `[1; 2, 3, 4] = 43 / 30`,
and `[0; 1, 1, 1] = [0; 1, 2]`. -/
theorem finEvalList_witness :
    finEvalList 0 [1, 2] = 2 / 3 ∧ finEvalList 1 [2, 3, 4] = 43 / 30 ∧
      finEvalList 0 [1, 1, 1] = finEvalList 0 [1, 2] :=
  ⟨by norm_num [finEvalList_cons, finEvalList_nil],
    by norm_num [finEvalList_cons, finEvalList_nil], finEvalList_append_collapse 0 [1] 1⟩

/-- Concrete Galois reversal witness (`a 0 = 1`, `a 0 = 0`, and sharpness boundary `p₀ = 0`). -/
theorem galois_reversal_witness :
    let a : ℕ → ℕ := fun i ↦ i + 1
    let b : ℕ → ℕ := fun | 0 => 0 | i => i + 1
    (cfDenSeq a 3 : ℝ) / cfDenSeq a 2 = finEvalList 4 [3, 2] ∧
      (cfNumSeq a 3 : ℝ) / cfNumSeq a 2 = finEvalList 4 [3, 2, 1] ∧
      (cfNumSeq b 3 : ℝ) / cfNumSeq b 2 = finEvalList 4 [3] ∧ cfNumSeq b 0 = 0 :=
  ⟨by simpa [List.range_succ] using cfDenSeq_div_prev_eq_finEvalList (a := fun i ↦ i + 1) (n := 3)
        (by omega) fun _ _ _ ↦ by omega,
    by simpa [List.range_succ] using cfNumSeq_div_prev_eq_finEvalList_of_ne_zero
        (a := fun i ↦ i + 1) (n := 3) (by omega) (by decide) fun _ _ _ ↦ by omega,
    by simpa [List.range_succ] using cfNumSeq_div_prev_eq_finEvalList_of_zero
        (a := fun | 0 => 0 | i => i + 1) (n := 3) (by omega) rfl fun i hi _ ↦ by
          cases i with | zero => omega | succ _ => simp,
    by simp⟩

/-- Golden ratio witness: `[0; 1, 1, …] = (√5 - 1) / 2`, `[1; 1, 1, …] = (1 + √5) / 2`,
lies in `(1 / 2, 1)`, is irrational, and satisfies `cfDigit ((√5 - 1) / 2) n = 1`. -/
theorem golden_ratio_infEval_witness :
    infEvalInt 0 (fun _ ↦ 1) = (√5 - 1) / 2 ∧ infEval (fun _ ↦ 1) = (1 + √5) / 2 ∧
      1 / 2 < infEvalInt 0 (fun _ ↦ 1) ∧ infEvalInt 0 (fun _ ↦ 1) < 1 ∧
      Irrational (infEvalInt 0 (fun _ ↦ 1)) ∧ ∀ n, 1 ≤ n → cfDigit ((√5 - 1) / 2) n = 1 := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ 1) i := fun _ _ ↦ le_rfl
  set x := infEvalInt 0 (fun _ ↦ 1)
  have hx_pos : 0 < x := infEvalInt_zero_pos ha
  have hx_rec : x = (1 + x)⁻¹ := by
    simpa [x, gaussBranch_eq_inv] using infEvalInt_zero_eq_gaussBranch ha
  have hquad : (2 * x + 1) ^ 2 = 5 := by
    have : x * (1 + x) = 1 :=
      (congrArg (· * (1 + x)) hx_rec).trans (inv_mul_cancel₀ (by linarith))
    nlinarith
  have hsqrt : 2 * x + 1 = √5 := by rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * x + 1), hquad]
  have hx_eq : x = (√5 - 1) / 2 := by linarith
  obtain ⟨hlo, hhi⟩ := one_half_lt_infEvalInt_zero_of_one ha rfl
  exact ⟨hx_eq, by rw [infEval_def, show ((1 : ℕ) : ℤ) = 1 from rfl, infEvalInt_eq_add 1 ha,
    Int.cast_one]; linarith, hlo, hhi, irrational_infEvalInt 0 ha,
    fun n hn ↦ by rw [← hx_eq]; exact cfDigit_infEvalInt_zero ha hn⟩

/-- Non-vacuity witness for `cfDigit`: `0` has vanishing first digit, while `2 / 3 = [0; 1, 2]`
has digits `1`, `2`, `0`. -/
theorem cfDigit_witness :
    cfDigit 0 1 = 0 ∧ cfDigit (2 / 3) 1 = 1 ∧ cfDigit (2 / 3) 2 = 2 ∧ cfDigit (2 / 3) 3 = 0 := by
  have h1 : gaussMap (2 / 3 : ℝ) = (2 : ℝ)⁻¹ := by
    rw [gaussMap_eq_fract_inv, Int.fract,
      show ⌊(2 / 3 : ℝ)⁻¹⌋ = 1 by rw [Int.floor_eq_iff]; norm_num]; norm_num
  have h2 : gaussMap ((2 : ℝ)⁻¹) = 0 := by rw [gaussMap_eq_fract_inv]; norm_num
  have hd1 : gaussDigit (2 / 3 : ℝ) = 1 := by
    rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]; norm_num
  have hd2 : gaussDigit ((2 : ℝ)⁻¹) = 2 := by
    rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]; norm_num
  exact ⟨by simp, by rw [cfDigit_succ, Function.iterate_zero_apply, hd1]; rfl,
    by rw [cfDigit_succ, Function.iterate_one, h1, hd2]; rfl,
    by rw [cfDigit_succ, Function.iterate_succ_apply, Function.iterate_one, h1, h2,
      gaussDigit_zero]; rfl⟩
end Witnesses

end GenContFract
