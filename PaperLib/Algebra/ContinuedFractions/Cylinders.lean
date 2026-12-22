module

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fundamental Continued-Fraction Cylinders, Measure, Diameter, and Digit Characterization

Metric, order-theoretic, and symbolic geometry of fundamental continued-fraction cylinders over
`ℝ`, built on `cfDenSeq`, `cfNumSeqInt`, `infEvalInt`, and `cfDigit` from
`PaperLib.Algebra.ContinuedFractions.Evaluation`:

1. **Extended predecessors (`cfDenPrev`, `cfNumZeroPrev`)**: `0`-safe predecessors `q_{-1} = 0`,
   `p_{-1} = 1` unifying Cassini's law `p_{n-1} q_n - p_n q_{n-1} = (-1)^n` across all `n : ℕ`.
2. **Möbius parametrization (`cylinderParamEval`)**: `t ↦ (p_n + t p_{n-1}) / (q_n + t q_{n-1})`,
   `List.foldr gaussBranch` bridge, step law, difference identity, parity-determined strict
   monotonicity on `[0, ∞)`, and explicit algebraic inversion.
3. **Fundamental cylinders (`cylinder`, `closedCylinder`, `openCylinder`)**: half-open parity-aware
   cylinders `[p_n/q_n, (p_n+p_{n-1})/(q_n+q_{n-1}))` (even `n`) and
   `((p_n+p_{n-1})/(q_n+q_{n-1}), p_n/q_n]` (odd `n`), closed/open companions, image formulas,
   closure/interior/measurability, congruence, and `cylinder a n ⊆ [0, 1) ↔ n ≠ 1 ∨ 2 ≤ a 1`.
4. **Measure, diameter, ratios, and tail unions**: exact `volume`, `Metric.ediam`, `Metric.diam`
   equal to `1 / (q_n (q_n + q_{n-1}))`, Khintchine bounds `1 / (2 q_n^2) ≤ diam ≤ 1 / q_n^2`,
   child ratios in `[1/(a_{n+1}+1)^2, 2/(a_{n+1}+1)^2]`, and tail unions
   `cylinderTailUnion a n M = ⋃_{m ≥ M} I_{n+1}(a_1, …, a_n, m)` with exact measure
   `(q_n + q_{n-1}) / (M q_n + q_{n-1}) * |I_n|` and sharp bounds `[1/M, 2/(M+1)]`.
5. **Nesting, disjointness, and sibling ordering**: unconditional nesting for `closedCylinder` and
   `openCylinder`, sharp nesting for `cylinder` under `2 ≤ a (n+1)`, unconditional pairwise
   disjointness of `cylinder` for distinct length-`n` words, disjointness of `closedCylinder` when
   words differ strictly before `n`, and alternating sibling order.
6. **Symbolic digits, nested intersections, and Erratum 1**: `infEvalInt 0 a ∈ openCylinder a n`,
   `⋂ n, closedCylinder a n = {infEvalInt 0 a}`, sharp digit characterizations under `2 ≤ a n`,
   `x ≠ p_n / q_n`, or `Irrational x`, plus compiling boundary counterexamples.

## Main declarations

- `cfDenPrev`, `cfNumZeroPrev`, `cfDenSeq_succ_eq_mul_add_prev`,
  `cfNumSeqInt_zero_succ_eq_mul_add_prev`, `cfNumZeroPrev_mul_cfDenSeq_sub`, `cfDenPrev_le_cfDenSeq`
- `cylinderParamEval`, `cylinderParamEval_eq_foldr`, `cylinderParamEval_succ`,
  `cylinderParamEval_sub`, `strictMonoOn_cylinderParamEval_of_even`,
  `strictAntiOn_cylinderParamEval_of_odd`, `injOn_cylinderParamEval`,
  `continuousOn_cylinderParamEval`
- `cylinderLeft`, `cylinderRight`, `cylinder`, `closedCylinder`, `openCylinder`,
  `cylinderRight_sub_cylinderLeft`, `cylinderLeft_lt_cylinderRight`, `closedCylinder_eq_image`,
  `cylinder_eq_image`, `openCylinder_eq_image`, `closure_cylinder`, `interior_closedCylinder`,
  `cylinder_congr`, `closedCylinder_subset_Icc_zero_one`, `cylinder_subset_Ico_zero_one_iff`
- `volume_cylinder`, `volume_closedCylinder`, `toReal_volume_cylinder`, `ediam_cylinder`,
  `ediam_closedCylinder`, `diam_cylinder`, `diam_closedCylinder`,
  `one_div_two_mul_sq_le_diam_cylinder`, `diam_cylinder_le_one_div_sq`, `diam_cylinder_succ_div`,
  `one_div_add_one_sq_le_diam_cylinder_succ_div`, `diam_cylinder_succ_div_le_two_div_add_one_sq`,
  `cylinderTailUnion`, `cylinderTailUnion_eq_image`, `volume_cylinderTailUnion`,
  `toReal_volume_cylinderTailUnion_eq_mul`, `tail_ratio_bounds`
- `closedCylinder_succ_subset`, `openCylinder_succ_subset`, `cylinder_succ_subset`,
  `cylinder_succ_diff_endpoint_subset`, `closedCylinder_mono_subset`,
  `disjoint_cylinder_of_exists_ne`, `disjoint_closedCylinder_of_exists_lt_ne`,
  `pairwise_disjoint_cylinder_update`, `cylinderRight_update_le_cylinderLeft_update_of_even`,
  `cylinderRight_update_le_cylinderLeft_update_of_odd`
- `infEvalInt_zero_mem_openCylinder`, `mem_cylinder_of_cfDigit_eq`,
  `cfDigit_eq_of_mem_openCylinder`, `mem_cylinder_iff_of_two_le`,
  `mem_cylinder_iff_of_ne_endpoint`, `mem_cylinder_iff_of_irrational`,
  `mem_closedCylinder_iff_of_irrational`, `iInter_closedCylinder_eq_singleton`,
  `iInter_cylinder_eq_singleton`, `erratum_cylinder_endpoint_counterexample`,
  `erratum_cylinder_one_endpoint_counterexample`, `cylinder_unit_witness`,
  `golden_ratio_cylinder_witness`

## Implementation notes

Using `0`-safe predecessors `cfDenPrev` (`q_{-1} = 0`) and `cfNumZeroPrev` (`p_{-1} = 1`) keeps
every identity uniform across `n = 0` and `n ≥ 1`; `*_of_pos` corollaries rewrite directly to
`cfDenSeq a (n - 1)` when `1 ≤ n`. Image formulas are derived algebraically via the Möbius inverse
`t = (x * q_n - p_n) / (p_{n-1} - x * q_{n-1})` and set-difference injectivity.

## References

* Hiroki Takahasi, *Hausdorff dimension of sets with restricted, slowly growing partial
  quotients*, arXiv:2111.02694 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology

namespace GenContFract

/-! ### Extended Previous Continuants (`n = 0`-Safe) -/

section ExtendedPrev
/-- `0`-safe previous denominator continuant `q_{n-1}(a)` with `q_{-1} = 0`. -/
def cfDenPrev (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cfDenSeq a k
theorem cfDenPrev_def (a : ℕ → ℕ) (n : ℕ) :
    cfDenPrev a n = match n with | 0 => 0 | k + 1 => cfDenSeq a k := by cases n <;> rfl
@[simp, grind =] theorem cfDenPrev_zero (a : ℕ → ℕ) : cfDenPrev a 0 = 0 := by rfl
@[grind =] theorem cfDenPrev_one (a : ℕ → ℕ) : cfDenPrev a 1 = 1 := cfDenSeq_zero a
@[simp, grind =] theorem cfDenPrev_succ (a : ℕ → ℕ) (k : ℕ) :
    cfDenPrev a (k + 1) = cfDenSeq a k := by rfl
/-- For `1 ≤ n`, `cfDenPrev a n = cfDenSeq a (n - 1)`. -/
theorem cfDenPrev_eq_sub_one (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cfDenPrev a n = cfDenSeq a (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp
theorem cfDenPrev_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j < n → a j = b j) :
    cfDenPrev a n = cfDenPrev b n := by
  cases n with | zero => rfl | succ k => exact cfDenSeq_congr fun j h1 h2 ↦ h j h1 (by omega)
/-- Uniform one-step denominator recurrence `q_{n+1} = a (n+1) * q_n + q_{n-1}`. -/
theorem cfDenSeq_succ_eq_mul_add_prev (a : ℕ → ℕ) (n : ℕ) :
    cfDenSeq a (n + 1) = a (n + 1) * cfDenSeq a n + cfDenPrev a n := by
  cases n with | zero => simp | succ k => exact cfDenSeq_add_two a k
/-- For all `n : ℕ` with `1 ≤ a j` (`1 ≤ j ≤ n`), `q_{n-1}(a) ≤ q_n(a)`. -/
theorem cfDenPrev_le_cfDenSeq {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cfDenPrev a n ≤ cfDenSeq a n := by
  cases n with | zero => simp | succ k => exact cfDenSeq_mono ha (Nat.le_succ k)

/-- `0`-safe previous zero-headed numerator continuant `p_{n-1}(0, a)` with `p_{-1} = 1`. -/
def cfNumZeroPrev (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => cfNumSeqInt 0 a k
theorem cfNumZeroPrev_def (a : ℕ → ℕ) (n : ℕ) :
    cfNumZeroPrev a n = match n with | 0 => 1 | k + 1 => cfNumSeqInt 0 a k := by cases n <;> rfl
@[simp, grind =] theorem cfNumZeroPrev_zero (a : ℕ → ℕ) : cfNumZeroPrev a 0 = 1 := by rfl
@[grind =] theorem cfNumZeroPrev_one (a : ℕ → ℕ) : cfNumZeroPrev a 1 = 0 :=
  cfNumSeqInt_zero 0 a
@[simp, grind =] theorem cfNumZeroPrev_succ (a : ℕ → ℕ) (k : ℕ) :
    cfNumZeroPrev a (k + 1) = cfNumSeqInt 0 a k := by rfl
/-- For `1 ≤ n`, `cfNumZeroPrev a n = cfNumSeqInt 0 a (n - 1)`. -/
theorem cfNumZeroPrev_eq_sub_one (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cfNumZeroPrev a n = cfNumSeqInt 0 a (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp
theorem cfNumSeqInt_zero_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    cfNumSeqInt 0 a n = cfNumSeqInt 0 b n := by
  rw [cfNumSeqInt_eq_continuant, cfNumSeqInt_eq_continuant]; congr 2
  exact List.map_congr_left fun i hi ↦ by
    have := List.mem_range.mp hi; rw [h (i + 1) (by omega) (by omega)]
theorem cfNumZeroPrev_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j < n → a j = b j) :
    cfNumZeroPrev a n = cfNumZeroPrev b n := by
  cases n with
  | zero => rfl
  | succ k => exact cfNumSeqInt_zero_congr fun j h1 h2 ↦ h j h1 (by omega)
theorem cfNumSeqInt_zero_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ cfNumSeqInt 0 a n := by
  rw [cfNumSeqInt_def]; simp
theorem cfNumZeroPrev_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ cfNumZeroPrev a n := by
  cases n with | zero => simp | succ k => exact cfNumSeqInt_zero_nonneg a k
/-- Uniform one-step zero-headed numerator recurrence `p_{n+1} = a (n+1) * p_n + p_{n-1}`. -/
theorem cfNumSeqInt_zero_succ_eq_mul_add_prev (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeqInt 0 a (n + 1) = (a (n + 1) : ℤ) * cfNumSeqInt 0 a n + cfNumZeroPrev a n := by
  cases n with | zero => simp | succ k => exact cfNumSeqInt_add_two 0 a k
/-- Uniform Cassini law `p_{n-1} * q_n - p_n * q_{n-1} = (-1)^n` for all `n : ℕ`. -/
theorem cfNumZeroPrev_mul_cfDenSeq_sub (a : ℕ → ℕ) (n : ℕ) :
    cfNumZeroPrev a n * (cfDenSeq a n : ℤ) - cfNumSeqInt 0 a n * (cfDenPrev a n : ℤ) =
      (-1 : ℤ) ^ n := by
  cases n with | zero => simp | succ k => exact cfNumSeqInt_mul_cfDenSeq_sub 0 a k
private lemma cassini_real (a : ℕ → ℕ) (n : ℕ) :
    (cfNumZeroPrev a n : ℝ) * (cfDenSeq a n : ℝ) -
      (cfNumSeqInt 0 a n : ℝ) * (cfDenPrev a n : ℝ) = (-1 : ℝ) ^ n := by
  exact_mod_cast cfNumZeroPrev_mul_cfDenSeq_sub a n
end ExtendedPrev

/-! ### Möbius Cylinder Parametrization -/

section Parametrization
/-- Möbius parametrization `(p_n + t * p_{n-1}) / (q_n + t * q_{n-1})` of the `n`-th cylinder. -/
noncomputable def cylinderParamEval (a : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  ((cfNumSeqInt 0 a n : ℝ) + t * (cfNumZeroPrev a n : ℝ)) /
    ((cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ))
theorem cylinderParamEval_def (a : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    cylinderParamEval a n t = ((cfNumSeqInt 0 a n : ℝ) + t * (cfNumZeroPrev a n : ℝ)) /
      ((cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ)) := by rfl
@[simp, grind =] theorem cylinderParamEval_zero (a : ℕ → ℕ) (t : ℝ) :
    cylinderParamEval a 0 t = t := by simp [cylinderParamEval_def]
theorem cylinderParamEval_one (a : ℕ → ℕ) (t : ℝ) :
    cylinderParamEval a 1 t = gaussBranch (a 1 : ℝ) t := by
  rw [cylinderParamEval_def, gaussBranch_eq_inv]; simp [one_div]
theorem cylinderParamEval_at_zero (a : ℕ → ℕ) (n : ℕ) :
    cylinderParamEval a n 0 = (cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n := by
  simp [cylinderParamEval_def]
theorem cylinderParamEval_at_one (a : ℕ → ℕ) (n : ℕ) :
    cylinderParamEval a n 1 = ((cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
      ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := by simp [cylinderParamEval_def]
theorem cylinderParamEval_congr {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) (t : ℝ) :
    cylinderParamEval a n t = cylinderParamEval b n t := by
  rw [cylinderParamEval_def, cylinderParamEval_def, cfNumSeqInt_zero_congr h,
    cfNumZeroPrev_congr fun j h1 h2 ↦ h j h1 (by omega), cfDenSeq_congr h,
    cfDenPrev_congr fun j h1 h2 ↦ h j h1 (by omega)]
/-- Composition step law `φ_{n+1}(t) = φ_n(gaussBranch (a (n+1)) t)`. -/
theorem cylinderParamEval_succ (a : ℕ → ℕ) (n : ℕ) {t : ℝ} (ht : 0 < (a (n + 1) : ℝ) + t) :
    cylinderParamEval a (n + 1) t =
      cylinderParamEval a n (gaussBranch (a (n + 1) : ℝ) t) := by
  rw [cylinderParamEval_def, cylinderParamEval_def, gaussBranch_eq_inv,
    cfNumSeqInt_zero_succ_eq_mul_add_prev, cfDenSeq_succ_eq_mul_add_prev,
    cfNumZeroPrev_succ, cfDenPrev_succ]
  push_cast; have hne : (a (n + 1) : ℝ) + t ≠ 0 := ht.ne'
  have hnum : ((a (n + 1) : ℝ) + t) *
      ((cfNumSeqInt 0 a n : ℝ) + ((a (n + 1) : ℝ) + t)⁻¹ * (cfNumZeroPrev a n : ℝ)) =
      (a (n + 1) : ℝ) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ) +
        t * (cfNumSeqInt 0 a n : ℝ) := by field_simp [hne]; ring
  have hden : ((a (n + 1) : ℝ) + t) *
      ((cfDenSeq a n : ℝ) + ((a (n + 1) : ℝ) + t)⁻¹ * (cfDenPrev a n : ℝ)) =
      (a (n + 1) : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ) +
        t * (cfDenSeq a n : ℝ) := by field_simp [hne]; ring
  rw [← hnum, ← hden, mul_div_mul_left _ _ hne]

section PosParam
variable {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
include ha
theorem cylinderParamEval_den_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < (cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ) :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (cfDenSeq_pos ha)) (mul_nonneg ht (Nat.cast_nonneg _))
/-- Exact right-fold bridge to `List.foldr gaussBranch`. -/
theorem cylinderParamEval_eq_foldr {t : ℝ} (ht : 0 ≤ t) :
    cylinderParamEval a n t = ((List.range n).map fun i ↦ (a (i + 1) : ℝ)).foldr gaussBranch t := by
  cases n with
  | zero => simp
  | succ k =>
    have hmob := add_foldr_gaussBranch_eq_mobius 0 (a := a) (n := k + 1) (Nat.succ_pos k) ha ht
    rw [Int.cast_zero, zero_add] at hmob
    rw [hmob, cylinderParamEval_def, cfNumZeroPrev_succ, cfDenPrev_succ, Nat.add_sub_cancel]
/-- Exact algebraic difference identity via Cassini's law. -/
theorem cylinderParamEval_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cylinderParamEval a n t - cylinderParamEval a n s = (-1 : ℝ) ^ n * (t - s) /
      (((cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ)) *
        ((cfDenSeq a n : ℝ) + s * (cfDenPrev a n : ℝ))) := by
  rw [cylinderParamEval_def, cylinderParamEval_def,
    div_sub_div _ _ (cylinderParamEval_den_pos ha ht).ne' (cylinderParamEval_den_pos ha hs).ne']
  congr 1; linear_combination (t - s) * cassini_real a n
/-- For even `n`, `cylinderParamEval a n` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cylinderParamEval_of_even (he : Even n) :
    StrictMonoOn (cylinderParamEval a n) (Ici (0 : ℝ)) := fun s hs t ht hst ↦ by
  have hsub := cylinderParamEval_sub ha hs ht
  rw [he.neg_one_pow, one_mul] at hsub
  have hpos := div_pos (sub_pos.mpr hst)
    (mul_pos (cylinderParamEval_den_pos ha ht) (cylinderParamEval_den_pos ha hs))
  linarith
/-- For odd `n`, `cylinderParamEval a n` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_cylinderParamEval_of_odd (ho : Odd n) :
    StrictAntiOn (cylinderParamEval a n) (Ici (0 : ℝ)) := fun s hs t ht hst ↦ by
  have hsub := cylinderParamEval_sub ha hs ht
  rw [ho.neg_one_pow, neg_one_mul, neg_div] at hsub
  have hpos := div_pos (sub_pos.mpr hst)
    (mul_pos (cylinderParamEval_den_pos ha ht) (cylinderParamEval_den_pos ha hs))
  linarith
theorem injOn_cylinderParamEval : InjOn (cylinderParamEval a n) (Ici (0 : ℝ)) := by
  rcases Nat.even_or_odd n with he | ho
  · exact (strictMonoOn_cylinderParamEval_of_even ha he).injOn
  · exact (strictAntiOn_cylinderParamEval_of_odd ha ho).injOn
theorem continuousOn_cylinderParamEval : ContinuousOn (cylinderParamEval a n) (Ici (0 : ℝ)) := by
  rw [funext (cylinderParamEval_def a n)]
  exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).div
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    fun t ht ↦ (cylinderParamEval_den_pos ha ht).ne'
private lemma exists_param_of_between {x : ℝ}
    (h : (Even n ∧ cylinderParamEval a n 0 ≤ x ∧ x ≤ cylinderParamEval a n 1) ∨
      (Odd n ∧ cylinderParamEval a n 1 ≤ x ∧ x ≤ cylinderParamEval a n 0)) :
    ∃ t ∈ Icc (0 : ℝ) 1, cylinderParamEval a n t = x := by
  let p : ℝ := (cfNumSeqInt 0 a n : ℝ); let p' : ℝ := (cfNumZeroPrev a n : ℝ)
  let q : ℝ := (cfDenSeq a n : ℝ); let q' : ℝ := (cfDenPrev a n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hqsum : 0 < q + q' := add_pos_of_pos_of_nonneg hq hq'
  have hcas : p' * q - p * q' = (-1 : ℝ) ^ n := cassini_real a n
  let t : ℝ := (x * q - p) / (p' - x * q')
  have hden_ne : p' - x * q' ≠ 0 ∧ 0 ≤ t ∧ t ≤ 1 := by
    rcases h with ⟨he, hlo, hhi⟩ | ⟨ho, hlo, hhi⟩
    · rw [cylinderParamEval_at_zero] at hlo; rw [cylinderParamEval_at_one] at hhi
      have hcas1 : p' * q - p * q' = 1 := by rw [hcas, he.neg_one_pow]
      have hnum : 0 ≤ x * q - p := by linarith [(div_le_iff₀ hq).mp hlo]
      have hsum : x * (q + q') ≤ p + p' := (le_div_iff₀ hqsum).mp hhi
      have hdp : 0 < p' - x * q' := by
        have : 1 ≤ (p' - x * q') * (q + q') := by nlinarith
        nlinarith
      exact ⟨hdp.ne', div_nonneg hnum hdp.le, (div_le_one hdp).mpr (by linarith)⟩
    · rw [cylinderParamEval_at_one] at hlo; rw [cylinderParamEval_at_zero] at hhi
      have hcas1 : p' * q - p * q' = -1 := by rw [hcas, ho.neg_one_pow]
      have hnum : x * q - p ≤ 0 := by linarith [(le_div_iff₀ hq).mp hhi]
      have hsum : p + p' ≤ x * (q + q') := (div_le_iff₀ hqsum).mp hlo
      have hdn : p' - x * q' < 0 := by
        have : 1 ≤ (x * q' - p') * (q + q') := by nlinarith
        nlinarith
      exact ⟨hdn.ne, div_nonneg_of_nonpos hnum hdn.le, (div_le_iff_of_neg hdn).mpr (by linarith)⟩
  refine ⟨t, ⟨hden_ne.2.1, hden_ne.2.2⟩, ?_⟩
  rw [cylinderParamEval_def, div_eq_iff (cylinderParamEval_den_pos ha hden_ne.2.1).ne']
  have ht_mul : t * (p' - x * q') = x * q - p := div_mul_cancel₀ _ hden_ne.1; linarith
end PosParam
end Parametrization

/-! ### Endpoints and Fundamental Cylinders -/

section CylinderDefs
/-- Left endpoint of the `n`-th cylinder (`p_n / q_n` even, `(p_n+p_{n-1})/(q_n+q_{n-1})` odd). -/
noncomputable def cylinderLeft (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  if Even n then cylinderParamEval a n 0 else cylinderParamEval a n 1
theorem cylinderLeft_def (a : ℕ → ℕ) (n : ℕ) :
    cylinderLeft a n = if Even n then cylinderParamEval a n 0 else cylinderParamEval a n 1 := by rfl
/-- Right endpoint of the `n`-th cylinder (`(p_n+p_{n-1})/(q_n+q_{n-1})` even, `p_n / q_n` odd). -/
noncomputable def cylinderRight (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  if Even n then cylinderParamEval a n 1 else cylinderParamEval a n 0
theorem cylinderRight_def (a : ℕ → ℕ) (n : ℕ) :
    cylinderRight a n = if Even n then cylinderParamEval a n 1 else cylinderParamEval a n 0 := by
  rfl
/-- Half-open fundamental cylinder of order `n`: `[p_n/q_n, (p_n+p_{n-1})/(q_n+q_{n-1}))` (even)
and `((p_n+p_{n-1})/(q_n+q_{n-1}), p_n/q_n]` (odd). -/
noncomputable def cylinder (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  if Even n then Ico (cylinderLeft a n) (cylinderRight a n)
  else Ioc (cylinderLeft a n) (cylinderRight a n)
theorem cylinder_def (a : ℕ → ℕ) (n : ℕ) :
    cylinder a n = if Even n then Ico (cylinderLeft a n) (cylinderRight a n)
      else Ioc (cylinderLeft a n) (cylinderRight a n) := by rfl
/-- Closed fundamental cylinder `Icc (cylinderLeft a n) (cylinderRight a n)`. -/
noncomputable def closedCylinder (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  Icc (cylinderLeft a n) (cylinderRight a n)
theorem closedCylinder_def (a : ℕ → ℕ) (n : ℕ) :
    closedCylinder a n = Icc (cylinderLeft a n) (cylinderRight a n) := by rfl
/-- Open fundamental cylinder `Ioo (cylinderLeft a n) (cylinderRight a n)`. -/
noncomputable def openCylinder (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  Ioo (cylinderLeft a n) (cylinderRight a n)
theorem openCylinder_def (a : ℕ → ℕ) (n : ℕ) :
    openCylinder a n = Ioo (cylinderLeft a n) (cylinderRight a n) := by rfl

theorem cylinderLeft_of_even (a : ℕ → ℕ) {n : ℕ} (he : Even n) :
    cylinderLeft a n = (cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n := by
  simp only [cylinderLeft_def, he, ↓reduceIte, cylinderParamEval_at_zero]
theorem cylinderLeft_of_odd (a : ℕ → ℕ) {n : ℕ} (ho : Odd n) :
    cylinderLeft a n = ((cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
      ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := by
  simp only [cylinderLeft_def, Nat.not_even_iff_odd.mpr ho, ↓reduceIte, cylinderParamEval_at_one]
theorem cylinderRight_of_even (a : ℕ → ℕ) {n : ℕ} (he : Even n) :
    cylinderRight a n = ((cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
      ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := by
  simp only [cylinderRight_def, he, ↓reduceIte, cylinderParamEval_at_one]
theorem cylinderRight_of_odd (a : ℕ → ℕ) {n : ℕ} (ho : Odd n) :
    cylinderRight a n = (cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n := by
  simp only [cylinderRight_def, Nat.not_even_iff_odd.mpr ho, ↓reduceIte, cylinderParamEval_at_zero]
theorem cylinder_of_even (a : ℕ → ℕ) {n : ℕ} (he : Even n) :
    cylinder a n = Ico ((cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n)
      (((cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
        ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  simp only [cylinder_def, he, ↓reduceIte, cylinderLeft_of_even a he, cylinderRight_of_even a he]
theorem cylinder_of_even_pos (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    cylinder a n = Ico ((cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n)
      (((cfNumSeqInt 0 a n : ℝ) + (cfNumSeqInt 0 a (n - 1) : ℝ)) /
        ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ))) := by
  rw [cylinder_of_even a he, cfNumZeroPrev_eq_sub_one a hn, cfDenPrev_eq_sub_one a hn]
theorem cylinder_of_odd (a : ℕ → ℕ) {n : ℕ} (ho : Odd n) :
    cylinder a n = Ioc (((cfNumSeqInt 0 a n : ℝ) + (cfNumSeqInt 0 a (n - 1) : ℝ)) /
          ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ)))
      ((cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n) := by
  have hn : 1 ≤ n := by obtain ⟨k, rfl⟩ := ho; omega
  simp only [cylinder_def, Nat.not_even_iff_odd.mpr ho, ↓reduceIte, cylinderLeft_of_odd a ho,
    cylinderRight_of_odd a ho, cfNumZeroPrev_eq_sub_one a hn, cfDenPrev_eq_sub_one a hn]

@[simp, grind =] theorem cylinderLeft_zero (a : ℕ → ℕ) : cylinderLeft a 0 = 0 := by
  simp [cylinderLeft_def]
@[simp, grind =] theorem cylinderRight_zero (a : ℕ → ℕ) : cylinderRight a 0 = 1 := by
  simp [cylinderRight_def]
@[simp, grind =] theorem cylinder_zero (a : ℕ → ℕ) : cylinder a 0 = Ico (0 : ℝ) 1 := by
  simp [cylinder_def]
@[simp, grind =] theorem closedCylinder_zero (a : ℕ → ℕ) : closedCylinder a 0 = Icc (0 : ℝ) 1 := by
  simp [closedCylinder_def]
@[simp, grind =] theorem openCylinder_zero (a : ℕ → ℕ) : openCylinder a 0 = Ioo (0 : ℝ) 1 := by
  simp [openCylinder_def]
theorem cylinder_one (a : ℕ → ℕ) : cylinder a 1 = Ioc (1 / ((a 1 : ℝ) + 1)) (1 / (a 1 : ℝ)) := by
  rw [cylinder_of_odd a odd_one]; simp
theorem closedCylinder_one (a : ℕ → ℕ) :
    closedCylinder a 1 = Icc (1 / ((a 1 : ℝ) + 1)) (1 / (a 1 : ℝ)) := by
  rw [closedCylinder_def, cylinderLeft_of_odd a odd_one, cylinderRight_of_odd a odd_one]
  simp [cfNumZeroPrev_one, cfDenPrev_one]

theorem cylinderLeft_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    cylinderLeft a n = cylinderLeft b n := by
  simp only [cylinderLeft_def, cylinderParamEval_congr h]
theorem cylinderRight_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    cylinderRight a n = cylinderRight b n := by
  simp only [cylinderRight_def, cylinderParamEval_congr h]
theorem cylinder_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    cylinder a n = cylinder b n := by
  simp only [cylinder_def, cylinderLeft_congr h, cylinderRight_congr h]
theorem closedCylinder_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    closedCylinder a n = closedCylinder b n := by
  simp only [closedCylinder_def, cylinderLeft_congr h, cylinderRight_congr h]
theorem openCylinder_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    openCylinder a n = openCylinder b n := by
  simp only [openCylinder_def, cylinderLeft_congr h, cylinderRight_congr h]

theorem openCylinder_subset_cylinder (a : ℕ → ℕ) (n : ℕ) : openCylinder a n ⊆ cylinder a n := by
  rw [openCylinder_def, cylinder_def]
  split_ifs <;> [exact Ioo_subset_Ico_self; exact Ioo_subset_Ioc_self]
theorem cylinder_subset_closedCylinder (a : ℕ → ℕ) (n : ℕ) :
    cylinder a n ⊆ closedCylinder a n := by
  rw [cylinder_def, closedCylinder_def]
  split_ifs <;> [exact Ico_subset_Icc_self; exact Ioc_subset_Icc_self]
theorem openCylinder_subset_closedCylinder (a : ℕ → ℕ) (n : ℕ) :
    openCylinder a n ⊆ closedCylinder a n := Ioo_subset_Icc_self
theorem interior_closedCylinder (a : ℕ → ℕ) (n : ℕ) :
    interior (closedCylinder a n) = openCylinder a n := interior_Icc
theorem interior_cylinder (a : ℕ → ℕ) (n : ℕ) : interior (cylinder a n) = openCylinder a n := by
  rw [cylinder_def, openCylinder_def]; split_ifs <;> [exact interior_Ico; exact interior_Ioc]
theorem isClosed_closedCylinder (a : ℕ → ℕ) (n : ℕ) : IsClosed (closedCylinder a n) := isClosed_Icc
theorem isCompact_closedCylinder (a : ℕ → ℕ) (n : ℕ) : IsCompact (closedCylinder a n) :=
  isCompact_Icc
theorem isOpen_openCylinder (a : ℕ → ℕ) (n : ℕ) : IsOpen (openCylinder a n) := isOpen_Ioo
theorem measurableSet_cylinder (a : ℕ → ℕ) (n : ℕ) : MeasurableSet (cylinder a n) := by
  rw [cylinder_def]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Ioc]
theorem measurableSet_closedCylinder (a : ℕ → ℕ) (n : ℕ) : MeasurableSet (closedCylinder a n) :=
  measurableSet_Icc
theorem measurableSet_openCylinder (a : ℕ → ℕ) (n : ℕ) : MeasurableSet (openCylinder a n) :=
  measurableSet_Ioo

private lemma mem_openCylinder_of_mem_cylinder_ne {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (hx : x ∈ cylinder a n) (hne : x ≠ (cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n) :
    x ∈ openCylinder a n := by
  rw [cylinder_def] at hx; rw [openCylinder_def]
  rcases Nat.even_or_odd n with he | ho
  · simp only [he, ↓reduceIte] at hx
    exact ⟨lt_of_le_of_ne hx.1 (by rwa [cylinderLeft_of_even a he, ne_comm]), hx.2⟩
  · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hx
    exact ⟨hx.1, lt_of_le_of_ne hx.2 (by rwa [cylinderRight_of_odd a ho])⟩

section PosCyl
variable {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
include ha
/-- Exact length formula `cylinderRight a n - cylinderLeft a n = 1 / (q_n * (q_n + q_{n-1}))`. -/
theorem cylinderRight_sub_cylinderLeft : cylinderRight a n - cylinderLeft a n =
    1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  have hsub := cylinderParamEval_sub ha le_rfl (zero_le_one (α := ℝ))
  rcases Nat.even_or_odd n with he | ho
  · simp only [cylinderRight_def, cylinderLeft_def, he, ↓reduceIte]
    rw [he.neg_one_pow] at hsub; rw [hsub]; ring
  · simp only [cylinderRight_def, cylinderLeft_def, Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
    rw [ho.neg_one_pow] at hsub
    have hflip : cylinderParamEval a n 0 - cylinderParamEval a n 1 =
        -(cylinderParamEval a n 1 - cylinderParamEval a n 0) := by ring
    rw [hflip, hsub]; ring
theorem cylinderRight_sub_cylinderLeft_of_pos (hn : 1 ≤ n) :
    cylinderRight a n - cylinderLeft a n =
      1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ))) := by
  rw [cylinderRight_sub_cylinderLeft ha, cfDenPrev_eq_sub_one a hn]
theorem cylinderLeft_lt_cylinderRight : cylinderLeft a n < cylinderRight a n := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hlen : 0 < cylinderRight a n - cylinderLeft a n := by
    rw [cylinderRight_sub_cylinderLeft ha]; positivity
  linarith
theorem cylinderLeft_le_cylinderRight : cylinderLeft a n ≤ cylinderRight a n :=
  (cylinderLeft_lt_cylinderRight ha).le
/-- Image characterization: `closedCylinder a n = cylinderParamEval a n '' [0, 1]`. -/
theorem closedCylinder_eq_image :
    closedCylinder a n = cylinderParamEval a n '' Icc (0 : ℝ) 1 := by
  ext x; constructor
  · intro hx; rw [closedCylinder_def, mem_Icc] at hx
    rcases Nat.even_or_odd n with he | ho
    · simp only [cylinderLeft_def, cylinderRight_def, he, ↓reduceIte] at hx
      exact exists_param_of_between ha (Or.inl ⟨he, hx.1, hx.2⟩)
    · simp only [cylinderLeft_def, cylinderRight_def, Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hx
      exact exists_param_of_between ha (Or.inr ⟨ho, hx.1, hx.2⟩)
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; rw [closedCylinder_def, mem_Icc]
    rcases Nat.even_or_odd n with he | ho
    · simp only [cylinderLeft_def, cylinderRight_def, he, ↓reduceIte]
      have hm := (strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
      exact ⟨hm le_rfl ht0 ht0, hm ht0 (by norm_num) ht1⟩
    · simp only [cylinderLeft_def, cylinderRight_def, Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
      have hm := (strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
      exact ⟨hm ht0 (by norm_num) ht1, hm le_rfl ht0 ht0⟩
/-- Image characterization: `cylinder a n = cylinderParamEval a n '' [0, 1)`. -/
theorem cylinder_eq_image : cylinder a n = cylinderParamEval a n '' Ico (0 : ℝ) 1 := by
  have hinj : InjOn (cylinderParamEval a n) (Icc (0 : ℝ) 1) :=
    (injOn_cylinderParamEval ha).mono fun _ h ↦ h.1
  have hdiff : Ico (0 : ℝ) 1 = Icc (0 : ℝ) 1 \ {1} := by
    ext x; simp only [mem_Ico, mem_sdiff_singleton, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩⟩
  have hinter : Icc (0 : ℝ) 1 ∩ {1} = {1} := inter_eq_right.mpr
    (singleton_subset_iff.mpr ⟨by norm_num, le_rfl⟩)
  rw [hdiff, hinj.image_sdiff, hinter, image_singleton, ← closedCylinder_eq_image ha]
  rcases Nat.even_or_odd n with he | ho
  · simp only [cylinder_def, closedCylinder_def, cylinderRight_def, he, ↓reduceIte]
    ext x; simp only [mem_Ico, mem_sdiff_singleton, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩⟩
  · simp only [cylinder_def, closedCylinder_def, cylinderLeft_def,
      Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
    exact (Icc_sdiff_left (a := cylinderParamEval a n 1) (b := cylinderRight a n)).symm
/-- Image characterization: `openCylinder a n = cylinderParamEval a n '' (0, 1)`. -/
theorem openCylinder_eq_image : openCylinder a n = cylinderParamEval a n '' Ioo (0 : ℝ) 1 := by
  have hinj : InjOn (cylinderParamEval a n) (Ico (0 : ℝ) 1) :=
    (injOn_cylinderParamEval ha).mono fun _ h ↦ h.1
  have hdiff : Ioo (0 : ℝ) 1 = Ico (0 : ℝ) 1 \ {0} := (Ico_sdiff_left (a := (0 : ℝ)) (b := 1)).symm
  have hinter : Ico (0 : ℝ) 1 ∩ {0} = {0} := inter_eq_right.mpr
    (singleton_subset_iff.mpr ⟨le_rfl, zero_lt_one⟩)
  rw [hdiff, hinj.image_sdiff, hinter, image_singleton, ← cylinder_eq_image ha]
  rcases Nat.even_or_odd n with he | ho
  · simp only [openCylinder_def, cylinder_def, cylinderLeft_def, he, ↓reduceIte]
    exact (Ico_sdiff_left (a := cylinderParamEval a n 0) (b := cylinderRight a n)).symm
  · simp only [openCylinder_def, cylinder_def, cylinderRight_def,
      Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
    ext x; simp only [mem_Ioo, mem_sdiff_singleton, mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩⟩
theorem openCylinder_nonempty : (openCylinder a n).Nonempty :=
  nonempty_Ioo.mpr (cylinderLeft_lt_cylinderRight ha)
theorem cylinder_nonempty : (cylinder a n).Nonempty :=
  (openCylinder_nonempty ha).mono (openCylinder_subset_cylinder a n)
theorem closedCylinder_nonempty : (closedCylinder a n).Nonempty :=
  nonempty_Icc.mpr (cylinderLeft_le_cylinderRight ha)
theorem closure_cylinder : closure (cylinder a n) = closedCylinder a n := by
  have hne := (cylinderLeft_lt_cylinderRight ha).ne
  rw [cylinder_def, closedCylinder_def]
  split_ifs <;> [exact closure_Ico hne; exact closure_Ioc hne]
theorem closure_openCylinder : closure (openCylinder a n) = closedCylinder a n :=
  closure_Ioo (cylinderLeft_lt_cylinderRight ha).ne
end PosCyl
end CylinderDefs

/-! ### Nesting, Unit-Interval Inclusion, Disjointness, and Sibling Ordering -/

section NestingAndDisjointness
/-- Unconditional one-step nesting of closed cylinders. -/
theorem closedCylinder_succ_subset {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) : closedCylinder a (n + 1) ⊆ closedCylinder a n := by
  rw [closedCylinder_eq_image ha, closedCylinder_eq_image fun j h1 h2 ↦ ha j h1 (by omega)]
  rintro _ ⟨t, ⟨ht0, _⟩, rfl⟩
  have ha1 : (1 : ℝ) ≤ a (n + 1) := by exact_mod_cast ha (n + 1) (by omega) le_rfl
  have hpos : 0 < (a (n + 1) : ℝ) + t := by linarith
  refine ⟨gaussBranch (a (n + 1) : ℝ) t, ?_, (cylinderParamEval_succ a n hpos).symm⟩
  rw [gaussBranch_eq_inv]; exact ⟨(inv_pos.mpr hpos).le, inv_le_one_of_one_le₀ (by linarith)⟩
/-- Unconditional one-step nesting of open cylinders. -/
theorem openCylinder_succ_subset {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) : openCylinder a (n + 1) ⊆ openCylinder a n := by
  rw [openCylinder_eq_image ha, openCylinder_eq_image fun j h1 h2 ↦ ha j h1 (by omega)]
  rintro _ ⟨t, ⟨ht0, _⟩, rfl⟩
  have ha1 : (1 : ℝ) ≤ a (n + 1) := by exact_mod_cast ha (n + 1) (by omega) le_rfl
  have hpos : 0 < (a (n + 1) : ℝ) + t := by linarith
  refine ⟨gaussBranch (a (n + 1) : ℝ) t, ?_, (cylinderParamEval_succ a n hpos).symm⟩
  rw [gaussBranch_eq_inv]; exact ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ (by linarith)⟩
theorem cylinder_succ_subset_closedCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) : cylinder a (n + 1) ⊆ closedCylinder a n :=
  (cylinder_subset_closedCylinder a (n + 1)).trans (closedCylinder_succ_subset ha)
/-- Sharp one-step nesting for half-open cylinders under `2 ≤ a (n + 1)`. -/
theorem cylinder_succ_subset {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) (h2 : 2 ≤ a (n + 1)) :
    cylinder a (n + 1) ⊆ cylinder a n := by
  rw [cylinder_eq_image ha, cylinder_eq_image fun j h1 h2 ↦ ha j h1 (by omega)]
  rintro _ ⟨t, ⟨ht0, _⟩, rfl⟩
  have ha2 : (2 : ℝ) ≤ a (n + 1) := by exact_mod_cast h2
  have hpos : 0 < (a (n + 1) : ℝ) + t := by linarith
  refine ⟨gaussBranch (a (n + 1) : ℝ) t, ?_, (cylinderParamEval_succ a n hpos).symm⟩
  rw [gaussBranch_eq_inv]; exact ⟨(inv_pos.mpr hpos).le, inv_lt_one_of_one_lt₀ (by linarith)⟩
/-- Unconditional one-step nesting of `cylinder a (n + 1)` away from `p_{n+1} / q_{n+1}`. -/
theorem cylinder_succ_diff_endpoint_subset {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) :
    cylinder a (n + 1) \ {(cfNumSeqInt 0 a (n + 1) : ℝ) / cfDenSeq a (n + 1)} ⊆ cylinder a n :=
  fun _ ⟨hx, hne⟩ ↦ openCylinder_subset_cylinder a n
    (openCylinder_succ_subset ha (mem_openCylinder_of_mem_cylinder_ne hx hne))

theorem closedCylinder_mono_subset {a : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : closedCylinder a n ⊆ closedCylinder a m := by
  induction n with
  | zero => rw [Nat.le_zero.mp hmn]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Subset.rfl
    · exact (closedCylinder_succ_subset ha).trans
        (ih (Nat.lt_succ_iff.mp hlt) fun j h1 h2 ↦ ha j h1 (by omega))
theorem openCylinder_mono_subset {a : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : openCylinder a n ⊆ openCylinder a m := by
  induction n with
  | zero => rw [Nat.le_zero.mp hmn]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Subset.rfl
    · exact (openCylinder_succ_subset ha).trans
        (ih (Nat.lt_succ_iff.mp hlt) fun j h1 h2 ↦ ha j h1 (by omega))
theorem cylinder_mono_subset_closedCylinder {a : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : cylinder a n ⊆ closedCylinder a m :=
  (cylinder_subset_closedCylinder a n).trans (closedCylinder_mono_subset hmn ha)
theorem cylinder_mono_subset {a : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (h2 : ∀ k, m < k → k ≤ n → 2 ≤ a k) :
    cylinder a n ⊆ cylinder a m := by
  induction n with
  | zero => rw [Nat.le_zero.mp hmn]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Subset.rfl
    · exact (cylinder_succ_subset ha (h2 (k + 1) hlt le_rfl)).trans
        (ih (Nat.lt_succ_iff.mp hlt) (fun j h1 _ ↦ ha j h1 (by omega))
          (fun j h1 _ ↦ h2 j h1 (by omega)))

theorem closedCylinder_subset_Icc_zero_one {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : closedCylinder a n ⊆ Icc (0 : ℝ) 1 := by
  simpa only [closedCylinder_zero] using closedCylinder_mono_subset (Nat.zero_le n) ha
theorem cylinder_subset_Icc_zero_one {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : cylinder a n ⊆ Icc (0 : ℝ) 1 :=
  (cylinder_subset_closedCylinder a n).trans (closedCylinder_subset_Icc_zero_one ha)
theorem openCylinder_subset_Ioo_zero_one {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : openCylinder a n ⊆ Ioo (0 : ℝ) 1 := by
  simpa only [openCylinder_zero] using openCylinder_mono_subset (Nat.zero_le n) ha
/-- For `2 ≤ n`, `closedCylinder a n ⊆ (0, 1)`. -/
theorem closedCylinder_subset_Ioo_zero_one_of_two_le {a : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : closedCylinder a n ⊆ Ioo (0 : ℝ) 1 := by
  refine (closedCylinder_mono_subset hn ha).trans fun x hx ↦ ?_
  have ha1 : (1 : ℝ) ≤ a 1 := by exact_mod_cast ha 1 le_rfl (by omega)
  have ha2 : (1 : ℝ) ≤ a 2 := by exact_mod_cast ha 2 (by omega) hn
  have hp2 : cfNumSeqInt 0 a 2 = (a 2 : ℤ) := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, cfNumSeqInt_add_two, cfNumSeqInt_one, cfNumSeqInt_zero]
    simp
  have hq2 : cfDenSeq a 2 = a 2 * a 1 + 1 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, cfDenSeq_add_two, cfDenSeq_one, cfDenSeq_zero]
  have hL : 0 < cylinderLeft a 2 := by
    rw [cylinderLeft_of_even a even_two, hp2, hq2]; push_cast
    exact div_pos (by linarith) (by nlinarith)
  have hR : cylinderRight a 2 < 1 := by
    rw [cylinderRight_of_even a even_two, hp2, hq2,
      show cfNumZeroPrev a 2 = cfNumSeqInt 0 a 1 from rfl,
      show cfDenPrev a 2 = cfDenSeq a 1 from rfl,
      cfNumSeqInt_one, cfDenSeq_one]
    push_cast; rw [div_lt_one (by nlinarith)]; nlinarith
  exact ⟨lt_of_lt_of_le hL hx.1, lt_of_le_of_lt hx.2 hR⟩
/-- Exact criterion: `cylinder a n ⊆ Ico 0 1 ↔ n ≠ 1 ∨ 2 ≤ a 1`. -/
theorem cylinder_subset_Ico_zero_one_iff {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cylinder a n ⊆ Ico (0 : ℝ) 1 ↔ n ≠ 1 ∨ 2 ≤ a 1 := by
  refine ⟨fun hsub ↦ ?_, fun h ↦ ?_⟩
  · by_cases hn : n = 1
    · right; subst hn; by_contra hlt
      have ha1 : a 1 = 1 := by have := ha 1 le_rfl le_rfl; omega
      exact lt_irrefl (1 : ℝ) (hsub (by rw [cylinder_one, ha1]; norm_num)).2
    · exact Or.inl hn
  · rcases n with _ | _ | k
    · simp
    · have ha1 : (2 : ℝ) ≤ a 1 := by exact_mod_cast h.resolve_left (by simp)
      rw [cylinder_one]; intro x hx
      have hpos : (0 : ℝ) < 1 / ((a 1 : ℝ) + 1) := by positivity
      have hlt : 1 / (a 1 : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact (cylinder_subset_closedCylinder a (k + 2)).trans
        ((closedCylinder_subset_Ioo_zero_one_of_two_le (by omega) ha).trans Ioo_subset_Ico_self)

private lemma cylinderParamEval_image_Ioc_child {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ a j) :
    cylinder a (k + 1) =
      cylinderParamEval a k '' Ioc (1 / ((a (k + 1) : ℝ) + 1)) (1 / (a (k + 1) : ℝ)) := by
  have h1 : (1 : ℝ) ≤ a (k + 1) := by exact_mod_cast ha (k + 1) (by omega) le_rfl
  rw [cylinder_eq_image ha]; ext x; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hpos : 0 < (a (k + 1) : ℝ) + t := by linarith
    refine ⟨gaussBranch (a (k + 1) : ℝ) t, ?_, (cylinderParamEval_succ a k hpos).symm⟩
    rw [gaussBranch_eq_inv]
    exact ⟨by rw [one_div, inv_lt_inv₀ (by linarith) hpos]; linarith,
      by rw [one_div, inv_le_inv₀ hpos (by linarith)]; linarith⟩
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    have hu_pos : 0 < u := lt_trans (by positivity) hu1
    let t : ℝ := u⁻¹ - (a (k + 1) : ℝ)
    have hge : (a (k + 1) : ℝ) ≤ u⁻¹ := by rwa [le_inv_comm₀ (by linarith) hu_pos, ← one_div]
    have hlt : u⁻¹ < (a (k + 1) : ℝ) + 1 := by rwa [inv_lt_comm₀ hu_pos (by linarith), ← one_div]
    have hpos : 0 < (a (k + 1) : ℝ) + t := by
      dsimp only [t]; rw [add_sub_cancel]; exact inv_pos.mpr hu_pos
    refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [cylinderParamEval_succ a k hpos, gaussBranch_eq_inv]
    dsimp only [t]; rw [add_sub_cancel, inv_inv]

private lemma exists_least_diff {a b : ℕ → ℕ} {n : ℕ}
    (hne : ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j ≠ b j) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k ≠ b k ∧ ∀ j, 1 ≤ j → j < k → a j = b j := by
  classical
  have hk := Nat.find_spec hne
  refine ⟨Nat.find hne, hk.1, hk.2.1, hk.2.2, fun j hj1 hjk ↦ ?_⟩
  by_contra hjb; exact Nat.find_min hne hjk ⟨hj1, by omega, hjb⟩

/-- Disjointness of **closed** cylinders when prefixes differ strictly before index `n`. -/
theorem disjoint_closedCylinder_of_exists_lt_ne {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j)
    (hne : ∃ j, 1 ≤ j ∧ j < n ∧ a j ≠ b j) :
    Disjoint (closedCylinder a n) (closedCylinder b n) := by
  obtain ⟨k, hk1, hkn, hab, hpre⟩ := exists_least_diff (by
    rcases hne with ⟨j, h1, h2, h3⟩; exact ⟨j, h1, h2.le, h3⟩)
  have hklt : k < n := by
    rcases hne with ⟨j, h1, h2, h3⟩; by_contra hge; exact h3 (hpre j h1 (by omega))
  have hsym : ∀ (c d : ℕ → ℕ),
      (∀ j, 1 ≤ j → j ≤ n → 1 ≤ c j) → (∀ j, 1 ≤ j → j ≤ n → 1 ≤ d j) →
      (∀ j, 1 ≤ j → j < k → c j = d j) → c k < d k →
      Disjoint (closedCylinder c n) (closedCylinder d n) := by
    intro c d hc hd hcd hlt
    rw [disjoint_left]; intro x hxc hxd
    have hxc' := closedCylinder_mono_subset hkn hc hxc
    have hxd' := closedCylinder_mono_subset (Nat.succ_le_of_lt hklt) hd hxd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [closedCylinder_eq_image fun j h1 h2 ↦ hc j h1 (by omega)] at hxc'
    rw [closedCylinder_eq_image fun j h1 h2 ↦ hd j h1 (by omega)] at hxd'
    obtain ⟨tc, ⟨htc0, htc1⟩, rfl⟩ := hxc'; obtain ⟨td, ⟨htd0, _⟩, heq⟩ := hxd'
    have hck1 : (1 : ℝ) ≤ c (m + 1) := by exact_mod_cast hc (m + 1) (by omega) (by omega)
    have hdk1 : (1 : ℝ) ≤ d (m + 1) := by exact_mod_cast hd (m + 1) (by omega) (by omega)
    have hdk2 : (1 : ℝ) ≤ d (m + 2) := by exact_mod_cast hd (m + 2) (by omega) (by omega)
    have hpc : 0 < (c (m + 1) : ℝ) + tc := by linarith
    have hpd2 : 0 < (d (m + 2) : ℝ) + td := by linarith
    have hs_pos : 0 < ((d (m + 2) : ℝ) + td)⁻¹ := inv_pos.mpr hpd2
    have hpd1 : 0 < (d (m + 1) : ℝ) + gaussBranch (d (m + 2) : ℝ) td := by
      rw [gaussBranch_eq_inv]; linarith
    have hcongr : cylinderParamEval d m (gaussBranch (d (m + 1) : ℝ)
        (gaussBranch (d (m + 2) : ℝ) td)) =
        cylinderParamEval c m (gaussBranch (d (m + 1) : ℝ) (gaussBranch (d (m + 2) : ℝ) td)) :=
      cylinderParamEval_congr (fun j h1 h2 ↦ (hcd j h1 (by omega)).symm) _
    rw [cylinderParamEval_succ c m hpc, cylinderParamEval_succ d (m + 1) hpd2,
      cylinderParamEval_succ d m hpd1, hcongr] at heq
    have harg := injOn_cylinderParamEval (fun j h1 h2 ↦ hc j h1 (by omega))
      (by rw [gaussBranch_eq_inv]; exact (inv_pos.mpr hpd1).le)
      (by rw [gaussBranch_eq_inv]; exact (inv_pos.mpr hpc).le) heq
    simp only [gaussBranch_eq_inv] at harg
    rw [inv_inj] at harg
    have hlt_real : (c (m + 1) : ℝ) + 1 ≤ (d (m + 1) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · exact hsym a b ha hb hpre hlt
  · exact (hsym b a hb ha (fun j h1 h2 ↦ (hpre j h1 h2).symm) hgt).symm

/-- **Unconditional pairwise disjointness** of half-open cylinders for distinct length-`n` words. -/
theorem disjoint_cylinder_of_exists_ne {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j)
    (hne : ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j ≠ b j) : Disjoint (cylinder a n) (cylinder b n) := by
  obtain ⟨k, hk1, hkn, hab, hpre⟩ := exists_least_diff hne
  rcases hkn.lt_or_eq with hklt | rfl
  · exact (disjoint_closedCylinder_of_exists_lt_ne ha hb ⟨k, hk1, hklt, hab⟩).mono
      (cylinder_subset_closedCylinder a n) (cylinder_subset_closedCylinder b n)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [cylinderParamEval_image_Ioc_child ha, cylinderParamEval_image_Ioc_child hb]
    have hcongr : cylinderParamEval b m = cylinderParamEval a m :=
      funext fun t ↦ cylinderParamEval_congr (fun j h1 h2 ↦ (hpre j h1 (by omega)).symm) t
    rw [hcongr, disjoint_left]
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ ⟨v, ⟨hv1, hv2⟩, heq⟩
    have huv := injOn_cylinderParamEval (fun j h1 h2 ↦ ha j h1 (by omega))
      (lt_trans (by positivity) hv1).le (lt_trans (by positivity) hu1).le heq
    subst huv
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have : 1 / (b (m + 1) : ℝ) ≤ 1 / ((a (m + 1) : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hlt)
      linarith
    · have : 1 / (a (m + 1) : ℝ) ≤ 1 / ((b (m + 1) : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hgt)
      linarith

theorem disjoint_openCylinder_of_exists_ne {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j)
    (hne : ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j ≠ b j) : Disjoint (openCylinder a n) (openCylinder b n) :=
  (disjoint_cylinder_of_exists_ne ha hb hne).mono
    (openCylinder_subset_cylinder a n) (openCylinder_subset_cylinder b n)

private lemma update_pos_of_pos {a : ℕ → ℕ} {n m : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hm : 1 ≤ m) :
    ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) m j := fun j h1 h2 ↦ by
  by_cases hj : j = n + 1
  · subst hj; simpa using hm
  · simpa [hj] using ha j h1 (by omega)

theorem pairwise_disjoint_cylinder_update {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : Set.Pairwise (Ici (1 : ℕ))
      (Disjoint on fun m ↦ cylinder (Function.update a (n + 1) m) (n + 1)) := fun _ hm₁ _ hm₂ hne ↦
  disjoint_cylinder_of_exists_ne (update_pos_of_pos ha hm₁) (update_pos_of_pos ha hm₂)
    ⟨n + 1, by omega, le_rfl, by simp only [Function.update_self]; exact hne⟩

private lemma cylinderParamEval_update_succ (a : ℕ → ℕ) (n m : ℕ) {t : ℝ}
    (ht : 0 < (m : ℝ) + t) :
    cylinderParamEval (Function.update a (n + 1) m) (n + 1) t =
      cylinderParamEval a n (gaussBranch (m : ℝ) t) := by
  rw [cylinderParamEval_succ _ n (by simpa using ht)]
  simp only [Function.update_self]
  exact cylinderParamEval_congr (fun j _ h2 ↦ by simp [show j ≠ n + 1 by omega]) _

/-- Sibling child ordering for even `n` (decreasing in `m`). -/
theorem cylinderRight_update_le_cylinderLeft_update_of_even {a : ℕ → ℕ} {n m₁ m₂ : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (he : Even n) (hm₁ : 1 ≤ m₁) (hmlt : m₁ < m₂) :
    cylinderRight (Function.update a (n + 1) m₂) (n + 1) ≤
      cylinderLeft (Function.update a (n + 1) m₁) (n + 1) := by
  have ho : Odd (n + 1) := he.add_odd odd_one
  have hm2 : (0 : ℝ) < (m₂ : ℝ) + 0 := by rw [add_zero]; exact Nat.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
  simp only [cylinderRight_def, cylinderLeft_def, Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
  rw [cylinderParamEval_update_succ a n m₂ hm2, cylinderParamEval_update_succ a n m₁ hm1]
  refine (strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
    (by rw [gaussBranch_eq_inv]; exact (inv_pos.mpr hm2).le)
    (by rw [gaussBranch_eq_inv]; exact (inv_pos.mpr hm1).le) ?_
  rw [gaussBranch_eq_inv, gaussBranch_eq_inv, add_zero]
  exact inv_anti₀ hm1 (by exact_mod_cast Nat.succ_le_of_lt hmlt)

/-- Sibling child ordering for odd `n` (increasing in `m`). -/
theorem cylinderRight_update_le_cylinderLeft_update_of_odd {a : ℕ → ℕ} {n m₁ m₂ : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (ho : Odd n) (hm₁ : 1 ≤ m₁) (hmlt : m₁ < m₂) :
    cylinderRight (Function.update a (n + 1) m₁) (n + 1) ≤
      cylinderLeft (Function.update a (n + 1) m₂) (n + 1) := by
  have he : Even (n + 1) := ho.add_odd odd_one
  have hm2 : (0 : ℝ) < (m₂ : ℝ) + 0 := by rw [add_zero]; exact Nat.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
  simp only [cylinderRight_def, cylinderLeft_def, he, ↓reduceIte]
  rw [cylinderParamEval_update_succ a n m₁ hm1, cylinderParamEval_update_succ a n m₂ hm2]
  refine (strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
    (by rw [gaussBranch_eq_inv]; exact (inv_pos.mpr hm2).le)
    (by rw [gaussBranch_eq_inv]; exact (inv_pos.mpr hm1).le) ?_
  rw [gaussBranch_eq_inv, gaussBranch_eq_inv, add_zero]
  exact inv_anti₀ hm1 (by exact_mod_cast Nat.succ_le_of_lt hmlt)

theorem lt_of_mem_cylinder_update_of_even {a : ℕ → ℕ} {n m₁ m₂ : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (he : Even n) (hm₁ : 1 ≤ m₁) (hmlt : m₁ < m₂)
    {x y : ℝ} (hx : x ∈ cylinder (Function.update a (n + 1) m₂) (n + 1))
    (hy : y ∈ cylinder (Function.update a (n + 1) m₁) (n + 1)) : x < y := by
  have hle := cylinderRight_update_le_cylinderLeft_update_of_even ha he hm₁ hmlt
  simp only [cylinder_def, Nat.not_even_iff_odd.mpr (he.add_odd odd_one), ↓reduceIte] at hy
  exact lt_of_le_of_lt ((cylinder_subset_closedCylinder _ _ hx).2.trans hle) hy.1

theorem lt_of_mem_cylinder_update_of_odd {a : ℕ → ℕ} {n m₁ m₂ : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (ho : Odd n) (hm₁ : 1 ≤ m₁) (hmlt : m₁ < m₂)
    {x y : ℝ} (hx : x ∈ cylinder (Function.update a (n + 1) m₁) (n + 1))
    (hy : y ∈ cylinder (Function.update a (n + 1) m₂) (n + 1)) : x < y := by
  have hle := cylinderRight_update_le_cylinderLeft_update_of_odd ha ho hm₁ hmlt
  simp only [cylinder_def, ho.add_odd odd_one, ↓reduceIte] at hx
  exact lt_of_lt_of_le hx.2 (hle.trans (cylinder_subset_closedCylinder _ _ hy).1)
end NestingAndDisjointness

/-! ### Lebesgue Measure, Metric Diameter, Ratios, and Tail Unions -/

section MeasureAndDiameter
section BasicMeasures
variable {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
include ha
/-- Exact Lebesgue measure of `cylinder a n`. -/
theorem volume_cylinder : volume (cylinder a n) =
    ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [cylinder_def]; split_ifs
  · rw [Real.volume_Ico, cylinderRight_sub_cylinderLeft ha]
  · rw [Real.volume_Ioc, cylinderRight_sub_cylinderLeft ha]
theorem volume_cylinder_of_pos (hn : 1 ≤ n) : volume (cylinder a n) = ENNReal.ofReal
    (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ)))) := by
  rw [volume_cylinder ha, cfDenPrev_eq_sub_one a hn]
theorem volume_closedCylinder : volume (closedCylinder a n) =
    ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [closedCylinder_def, Real.volume_Icc, cylinderRight_sub_cylinderLeft ha]
theorem volume_openCylinder : volume (openCylinder a n) =
    ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [openCylinder_def, Real.volume_Ioo, cylinderRight_sub_cylinderLeft ha]
theorem toReal_volume_cylinder : (volume (cylinder a n)).toReal =
    1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  rw [volume_cylinder ha, ENNReal.toReal_ofReal (by positivity)]
theorem toReal_volume_cylinder_of_pos (hn : 1 ≤ n) : (volume (cylinder a n)).toReal =
    1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ))) := by
  rw [toReal_volume_cylinder ha, cfDenPrev_eq_sub_one a hn]
theorem toReal_volume_closedCylinder : (volume (closedCylinder a n)).toReal =
    1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  rw [volume_closedCylinder ha, ENNReal.toReal_ofReal (by positivity)]
theorem ediam_cylinder : Metric.ediam (cylinder a n) =
    ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [cylinder_def]; split_ifs
  · rw [Real.ediam_Ico, cylinderRight_sub_cylinderLeft ha]
  · rw [Real.ediam_Ioc, cylinderRight_sub_cylinderLeft ha]
theorem ediam_closedCylinder : Metric.ediam (closedCylinder a n) =
    ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [closedCylinder_def, Real.ediam_Icc, cylinderRight_sub_cylinderLeft ha]
theorem ediam_openCylinder : Metric.ediam (openCylinder a n) =
    ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [openCylinder_def, Real.ediam_Ioo, cylinderRight_sub_cylinderLeft ha]
/-- Metric diameter `Metric.diam (cylinder a n) = 1 / (q_n * (q_n + q_{n-1}))`. -/
theorem diam_cylinder : Metric.diam (cylinder a n) =
    1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  rw [Metric.diam, ediam_cylinder ha, ENNReal.toReal_ofReal (by positivity)]
theorem diam_cylinder_of_pos (hn : 1 ≤ n) : Metric.diam (cylinder a n) =
    1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ))) := by
  rw [diam_cylinder ha, cfDenPrev_eq_sub_one a hn]
theorem diam_closedCylinder : Metric.diam (closedCylinder a n) =
    1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  rw [Metric.diam, ediam_closedCylinder ha, ENNReal.toReal_ofReal (by positivity)]
theorem diam_openCylinder : Metric.diam (openCylinder a n) =
    1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  rw [Metric.diam, ediam_openCylinder ha, ENNReal.toReal_ofReal (by positivity)]
/-- Lower comparison bound: `1 / (2 * q_n^2) ≤ Metric.diam (cylinder a n)`. -/
theorem one_div_two_mul_sq_le_diam_cylinder :
    1 / (2 * (cfDenSeq a n : ℝ) ^ 2) ≤ Metric.diam (cylinder a n) := by
  rw [diam_cylinder ha]
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hle : (cfDenPrev a n : ℝ) ≤ cfDenSeq a n := by exact_mod_cast cfDenPrev_le_cfDenSeq ha
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
/-- Upper comparison bound: `Metric.diam (cylinder a n) ≤ 1 / q_n^2`. -/
theorem diam_cylinder_le_one_div_sq :
    Metric.diam (cylinder a n) ≤ 1 / (cfDenSeq a n : ℝ) ^ 2 := by
  rw [diam_cylinder ha]
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
theorem one_div_two_mul_sq_le_diam_closedCylinder :
    1 / (2 * (cfDenSeq a n : ℝ) ^ 2) ≤ Metric.diam (closedCylinder a n) := by
  rw [diam_closedCylinder ha, ← diam_cylinder ha]; exact one_div_two_mul_sq_le_diam_cylinder ha
theorem diam_closedCylinder_le_one_div_sq :
    Metric.diam (closedCylinder a n) ≤ 1 / (cfDenSeq a n : ℝ) ^ 2 := by
  rw [diam_closedCylinder ha, ← diam_cylinder ha]; exact diam_cylinder_le_one_div_sq ha
end BasicMeasures

/-- Exact child-to-parent ratio formula. -/
theorem diam_cylinder_succ_div {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) :
    Metric.diam (cylinder a (n + 1)) / Metric.diam (cylinder a n) =
      ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) /
        (((a (n + 1) : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
          (((a (n + 1) : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  have han : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
  rw [diam_cylinder ha, diam_cylinder han, cfDenPrev_succ, cfDenSeq_succ_eq_mul_add_prev]
  push_cast
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos han)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hm : (1 : ℝ) ≤ a (n + 1) := by exact_mod_cast ha (n + 1) (by omega) le_rfl
  field_simp [hq.ne', (by nlinarith : (cfDenSeq a n : ℝ) + cfDenPrev a n ≠ 0),
    (by nlinarith : (a (n + 1) : ℝ) * cfDenSeq a n + cfDenPrev a n ≠ 0),
    (by nlinarith : ((a (n + 1) : ℝ) + 1) * cfDenSeq a n + cfDenPrev a n ≠ 0)]
  ring

theorem toReal_volume_cylinder_succ_div {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) :
    (volume (cylinder a (n + 1))).toReal / (volume (cylinder a n)).toReal =
      ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) /
        (((a (n + 1) : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
          (((a (n + 1) : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  have han : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
  rw [toReal_volume_cylinder ha, toReal_volume_cylinder han,
    ← diam_cylinder ha, ← diam_cylinder han]
  exact diam_cylinder_succ_div ha

private lemma child_ratio_bounds_aux {q q' m : ℝ} (hq : 0 < q) (hqp : 0 ≤ q')
    (hqle : q' ≤ q) (hm : 1 ≤ m) :
    1 / (m + 1) ^ 2 ≤ (q * (q + q')) / ((m * q + q') * ((m + 1) * q + q')) ∧
      (q * (q + q')) / ((m * q + q') * ((m + 1) * q + q')) ≤ 2 / (m + 1) ^ 2 ∧
      (q * (q + q')) / ((m * q + q') * ((m + 1) * q + q')) ≤ 2 / (m * (m + 1)) := by
  have hm0 : 0 < m := by linarith
  have hden : 0 < (m * q + q') * ((m + 1) * q + q') := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hden]
    have hm2 : 1 ≤ m ^ 2 := by nlinarith
    have hq_le_m2q : q' ≤ m ^ 2 * q := hqle.trans (by nlinarith)
    have hid : q * (q + q') * (m + 1) ^ 2 - (m * q + q') * ((m + 1) * q + q') =
        (m + 1) * q ^ 2 + q' * (m ^ 2 * q - q') := by ring
    linarith [add_nonneg (by positivity : 0 ≤ (m + 1) * q ^ 2)
      (mul_nonneg hqp (sub_nonneg.mpr hq_le_m2q))]
  · rw [div_le_div_iff₀ hden (by positivity)]
    have hid : 2 * ((m * q + q') * ((m + 1) * q + q')) - q * (q + q') * (m + 1) ^ 2 =
        (q - q') * q * (m ^ 2 - 1) + 2 * m * q * q' + 2 * q' ^ 2 := by ring
    have ht1 : 0 ≤ (q - q') * q * (m ^ 2 - 1) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hqle) hq.le) (by nlinarith)
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * m * q) hqp, sq_nonneg q']
  · rw [div_le_div_iff₀ hden (by positivity)]
    have h1 : q * (q + q') ≤ 2 * q ^ 2 := by nlinarith
    have h2 : m * (m + 1) * q ^ 2 ≤ (m * q + q') * ((m + 1) * q + q') := by
      have : (m * q + q') * ((m + 1) * q + q') - m * (m + 1) * q ^ 2 =
          (2 * m + 1) * q * q' + q' ^ 2 := by ring
      nlinarith [mul_nonneg (by positivity : 0 ≤ (2 * m + 1) * q) hqp, sq_nonneg q']
    calc q * (q + q') * (m * (m + 1)) ≤ 2 * q ^ 2 * (m * (m + 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * (m * (m + 1) * q ^ 2) := by ring
      _ ≤ 2 * ((m * q + q') * ((m + 1) * q + q')) := mul_le_mul_of_nonneg_left h2 (by norm_num)

private lemma diam_cylinder_succ_ratio_bounds {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) :
    1 / ((a (n + 1) : ℝ) + 1) ^ 2 ≤
        Metric.diam (cylinder a (n + 1)) / Metric.diam (cylinder a n) ∧
      Metric.diam (cylinder a (n + 1)) / Metric.diam (cylinder a n) ≤
        2 / ((a (n + 1) : ℝ) + 1) ^ 2 ∧
      Metric.diam (cylinder a (n + 1)) / Metric.diam (cylinder a n) ≤
        2 / ((a (n + 1) : ℝ) * ((a (n + 1) : ℝ) + 1)) := by
  have han : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
  rw [diam_cylinder_succ_div ha]
  exact child_ratio_bounds_aux (Nat.cast_pos.mpr (cfDenSeq_pos han)) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq han))
    (Nat.one_le_cast.mpr (ha (n + 1) (by omega) le_rfl))

theorem one_div_add_one_sq_le_diam_cylinder_succ_div {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) :
    1 / ((a (n + 1) : ℝ) + 1) ^ 2 ≤
      Metric.diam (cylinder a (n + 1)) / Metric.diam (cylinder a n) :=
  (diam_cylinder_succ_ratio_bounds ha).1
theorem diam_cylinder_succ_div_le_two_div_add_one_sq {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) :
    Metric.diam (cylinder a (n + 1)) / Metric.diam (cylinder a n) ≤
      2 / ((a (n + 1) : ℝ) + 1) ^ 2 :=
  (diam_cylinder_succ_ratio_bounds ha).2.1
theorem diam_cylinder_succ_div_le_two_div_mul_add_one {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j) :
    Metric.diam (cylinder a (n + 1)) / Metric.diam (cylinder a n) ≤
      2 / ((a (n + 1) : ℝ) * ((a (n + 1) : ℝ) + 1)) :=
  (diam_cylinder_succ_ratio_bounds ha).2.2

/-- Tail union of child cylinders `⋃_{m ≥ M} I_{n+1}(a_1, …, a_n, m)`. -/
noncomputable def cylinderTailUnion (a : ℕ → ℕ) (n M : ℕ) : Set ℝ :=
  ⋃ (m : ℕ) (_ : M ≤ m), cylinder (Function.update a (n + 1) m) (n + 1)
theorem cylinderTailUnion_def (a : ℕ → ℕ) (n M : ℕ) :
    cylinderTailUnion a n M =
      ⋃ (m : ℕ) (_ : M ≤ m), cylinder (Function.update a (n + 1) m) (n + 1) := by rfl

private lemma iUnion_Ioc_inv_eq (M : ℕ) (hM : 1 ≤ M) :
    (⋃ (m : ℕ) (_ : M ≤ m), Ioc (1 / ((m : ℝ) + 1)) (1 / (m : ℝ))) = Ioc (0 : ℝ) (1 / (M : ℝ)) := by
  ext u; simp only [mem_iUnion, mem_Ioc, exists_prop]; constructor
  · rintro ⟨m, hm, h1, h2⟩
    exact ⟨lt_trans (by positivity) h1,
      h2.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hm))⟩
  · rintro ⟨hu0, huM⟩
    have hinv_ge : (M : ℝ) ≤ u⁻¹ := by rwa [le_inv_comm₀ (Nat.cast_pos.mpr hM) hu0, ← one_div]
    let m : ℕ := Nat.floor u⁻¹; have hm_ge : M ≤ m := Nat.le_floor hinv_ge
    exact ⟨m, hm_ge,
      by rw [one_div, inv_lt_comm₀ (by positivity) hu0]; exact Nat.lt_floor_add_one u⁻¹,
      by rw [one_div, le_inv_comm₀ hu0 (Nat.cast_pos.mpr (hM.trans hm_ge))]
         exact Nat.floor_le (inv_nonneg.mpr hu0.le)⟩

/-- Exact image formula: `cylinderTailUnion a n M = cylinderParamEval a n '' (0, 1 / M]`. -/
theorem cylinderTailUnion_eq_image {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    cylinderTailUnion a n M = cylinderParamEval a n '' Ioc (0 : ℝ) (1 / (M : ℝ)) := by
  rw [cylinderTailUnion_def, ← iUnion_Ioc_inv_eq M hM, image_iUnion₂]
  refine iUnion₂_congr fun m hm ↦ ?_
  rw [cylinderParamEval_image_Ioc_child (update_pos_of_pos ha (hM.trans hm))]
  simp only [Function.update_self]; congr 1; ext t
  exact cylinderParamEval_congr (fun j _ h2 ↦ by simp [show j ≠ n + 1 by omega]) t

theorem cylinderTailUnion_of_even {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (he : Even n) (hM : 1 ≤ M) :
    cylinderTailUnion a n M =
      Ioc (cylinderParamEval a n 0) (cylinderParamEval a n (1 / (M : ℝ))) := by
  rw [cylinderTailUnion_eq_image ha hM]
  have hM1 : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one (Nat.cast_pos.mpr hM)]; exact_mod_cast hM
  have hMpos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hm := strictMonoOn_cylinderParamEval_of_even ha he
  ext x; constructor
  · rintro ⟨t, ⟨ht0, htM⟩, rfl⟩; exact ⟨hm le_rfl ht0.le ht0, hm.monotoneOn ht0.le hMpos.le htM⟩
  · rintro ⟨h1, h2⟩
    have hsub : x ∈ closedCylinder a n := by
      simp only [closedCylinder_def, cylinderLeft_def, cylinderRight_def, he, ↓reduceIte, mem_Icc]
      exact ⟨h1.le, h2.trans (hm.monotoneOn hMpos.le (by norm_num) hM1)⟩
    rw [closedCylinder_eq_image ha] at hsub; obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hsub
    refine ⟨t, ⟨lt_of_le_of_ne ht0 fun h0 ↦ ?_, le_of_not_gt fun hgt ↦ ?_⟩, rfl⟩
    · subst h0; exact lt_irrefl _ h1
    · exact not_le_of_gt (hm hMpos.le ht0 hgt) h2

theorem cylinderTailUnion_of_odd {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (ho : Odd n) (hM : 1 ≤ M) :
    cylinderTailUnion a n M =
      Ico (cylinderParamEval a n (1 / (M : ℝ))) (cylinderParamEval a n 0) := by
  rw [cylinderTailUnion_eq_image ha hM]
  have hM1 : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one (Nat.cast_pos.mpr hM)]; exact_mod_cast hM
  have hMpos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hm := strictAntiOn_cylinderParamEval_of_odd ha ho
  ext x; constructor
  · rintro ⟨t, ⟨ht0, htM⟩, rfl⟩; exact ⟨hm.antitoneOn ht0.le hMpos.le htM, hm le_rfl ht0.le ht0⟩
  · rintro ⟨h1, h2⟩
    have hsub : x ∈ closedCylinder a n := by
      simp only [closedCylinder_def, cylinderLeft_def, cylinderRight_def,
        Nat.not_even_iff_odd.mpr ho, ↓reduceIte, mem_Icc]
      exact ⟨(hm.antitoneOn hMpos.le (by norm_num) hM1).trans h1, h2.le⟩
    rw [closedCylinder_eq_image ha] at hsub; obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hsub
    refine ⟨t, ⟨lt_of_le_of_ne ht0 fun h0 ↦ ?_, le_of_not_gt fun hgt ↦ ?_⟩, rfl⟩
    · subst h0; exact lt_irrefl _ h2
    · exact not_le_of_gt (hm hMpos.le ht0 hgt) h1

theorem measurableSet_cylinderTailUnion (a : ℕ → ℕ) (n M : ℕ) :
    MeasurableSet (cylinderTailUnion a n M) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_cylinder _ _
theorem cylinderTailUnion_subset_closedCylinder {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    cylinderTailUnion a n M ⊆ closedCylinder a n := by
  rw [cylinderTailUnion_eq_image ha hM, closedCylinder_eq_image ha]
  refine image_mono fun u ⟨hu0, huM⟩ ↦ ⟨hu0.le, huM.trans ?_⟩
  rw [div_le_one (Nat.cast_pos.mpr hM)]; exact_mod_cast hM
theorem cylinderTailUnion_subset_cylinder {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 2 ≤ M) :
    cylinderTailUnion a n M ⊆ cylinder a n := by
  rw [cylinderTailUnion_eq_image ha (by omega), cylinder_eq_image ha]
  refine image_mono fun u ⟨hu0, huM⟩ ↦ ⟨hu0.le, lt_of_le_of_lt huM ?_⟩
  rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < M)

/-- Exact Lebesgue measure of the tail union `⋃_{m ≥ M} I_{n+1}(a_1, …, a_n, m)`. -/
theorem volume_cylinderTailUnion {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    volume (cylinderTailUnion a n M) = ENNReal.ofReal
      (1 / ((cfDenSeq a n : ℝ) * ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hgap : (1 / (M : ℝ)) /
      (((cfDenSeq a n : ℝ) + (1 / (M : ℝ)) * (cfDenPrev a n : ℝ)) * (cfDenSeq a n : ℝ)) =
      1 / ((cfDenSeq a n : ℝ) * ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
    field_simp [hMpos.ne', hq.ne',
      (by nlinarith : (M : ℝ) * cfDenSeq a n + cfDenPrev a n ≠ 0),
      (by positivity : (cfDenSeq a n : ℝ) + 1 / (M : ℝ) * cfDenPrev a n ≠ 0)]
  have hsub := cylinderParamEval_sub ha le_rfl (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
  rw [sub_zero, zero_mul, add_zero] at hsub
  rcases Nat.even_or_odd n with he | ho
  · rw [cylinderTailUnion_of_even ha he hM, Real.volume_Ioc]
    rw [he.neg_one_pow, one_mul] at hsub; rw [hsub, hgap]
  · rw [cylinderTailUnion_of_odd ha ho hM, Real.volume_Ico]
    rw [ho.neg_one_pow, neg_one_mul] at hsub
    have hneg : cylinderParamEval a n 0 - cylinderParamEval a n (1 / (M : ℝ)) =
        -(cylinderParamEval a n (1 / (M : ℝ)) - cylinderParamEval a n 0) := by ring
    rw [hneg, hsub, neg_div, neg_neg, hgap]
theorem volume_cylinderTailUnion_of_pos {a : ℕ → ℕ} {n M : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    volume (cylinderTailUnion a n M) = ENNReal.ofReal
      (1 / ((cfDenSeq a n : ℝ) * ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ)))) := by
  rw [volume_cylinderTailUnion ha hM, cfDenPrev_eq_sub_one a hn]
/-- Exact ratio: `|⋃_{m ≥ M} I_{n+1}(a, m)| = ((q_n + q_{n-1}) / (M q_n + q_{n-1})) * |I_n|`. -/
theorem toReal_volume_cylinderTailUnion_eq_mul {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    (volume (cylinderTailUnion a n M)).toReal =
      (((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) /
        ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) *
        (volume (cylinder a n)).toReal := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  rw [volume_cylinderTailUnion ha hM, ENNReal.toReal_ofReal (by positivity),
    toReal_volume_cylinder ha]
  field_simp [hq.ne', (by nlinarith : (cfDenSeq a n : ℝ) + cfDenPrev a n ≠ 0),
    (by nlinarith : (M : ℝ) * cfDenSeq a n + cfDenPrev a n ≠ 0)]
theorem volume_cylinderTailUnion_one {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    volume (cylinderTailUnion a n 1) = volume (cylinder a n) := by
  rw [volume_cylinderTailUnion ha le_rfl, volume_cylinder ha]; simp
/-- Sharp tail-ratio bounds `1 / M ≤ (q_n + q_{n-1}) / (M q_n + q_{n-1}) ≤ 2 / (M + 1)`. -/
theorem tail_ratio_bounds {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    1 / (M : ℝ) ≤ ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) /
        ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ∧
      ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) /
        ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ≤ 2 / ((M : ℝ) + 1) := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hqle : (cfDenPrev a n : ℝ) ≤ cfDenSeq a n := by exact_mod_cast cfDenPrev_le_cfDenSeq ha
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  exact ⟨by rw [div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith,
    by rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith⟩
end MeasureAndDiameter

/-! ### Relationship to `cfDigit`, `gaussMap`, and `infEvalInt` -/

section SymbolicBridge
theorem infEvalInt_zero_mem_openCylinder {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    infEvalInt 0 a ∈ openCylinder a n := by
  have han : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j hj _ ↦ ha j hj
  have ha' : ∀ i, 1 ≤ i → 1 ≤ a (n + i) := fun i hi ↦ ha (n + i) (by omega)
  rw [openCylinder_eq_image han]
  refine ⟨infEvalInt 0 (fun i ↦ a (n + i)),
    ⟨infEvalInt_zero_pos ha', infEvalInt_zero_lt_one ha'⟩, ?_⟩
  rw [cylinderParamEval_eq_foldr han (infEvalInt_zero_pos ha').le, ← infEvalInt_zero_eq_foldr ha n]
theorem infEvalInt_zero_mem_cylinder {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    infEvalInt 0 a ∈ cylinder a n :=
  openCylinder_subset_cylinder a n (infEvalInt_zero_mem_openCylinder ha n)
theorem infEvalInt_zero_mem_closedCylinder {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    infEvalInt 0 a ∈ closedCylinder a n :=
  openCylinder_subset_closedCylinder a n (infEvalInt_zero_mem_openCylinder ha n)

/-- Forward direction: `x ∈ [0, 1)` matching digits `a 1, …, a n` lies in `cylinder a n`. -/
theorem mem_cylinder_of_cfDigit_eq {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    (hd : ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k) : x ∈ cylinder a n := by
  rw [cylinder_eq_image ha]
  refine ⟨gaussMap^[n] x, iterate_gaussMap_mem_Ico hx n, ?_⟩
  rw [cylinderParamEval_eq_foldr ha (iterate_gaussMap_mem_Ico hx n).1]
  have hmap : (List.range n).map (fun i ↦ (a (i + 1) : ℝ)) =
      (List.range n).map (fun i ↦ (cfDigit x (i + 1) : ℝ)) :=
    List.map_congr_left fun i hi ↦ by
      have := List.mem_range.mp hi; rw [hd (i + 1) (by omega) (by omega)]
  rw [hmap, ← eq_foldr_gaussBranch_cfDigit hx n]

private lemma foldr_gaussBranch_mem_Ioo {l : List ℕ} {t : ℝ}
    (hl : ∀ b ∈ l, 1 ≤ b) (ht0 : 0 ≤ t) (hne : l ≠ [])
    (hstrict : 0 < t ∨ 2 ≤ l.getLast hne) :
    0 < (l.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch t ∧
      (l.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch t < 1 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    simp only [List.map_cons, List.foldr_cons, gaussBranch_eq_inv]
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast hl b List.mem_cons_self
    cases rest with
    | nil =>
      simp only [List.map_nil, List.foldr_nil]
      refine ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ ?_⟩
      rcases hstrict with h0 | h2
      · linarith
      · simp only [List.getLast_singleton] at h2; have : (2 : ℝ) ≤ b := by exact_mod_cast h2
        linarith
    | cons c rest' =>
      have hne' : c :: rest' ≠ [] := List.cons_ne_nil c rest'
      have hsub := ih (fun d hd ↦ hl d (List.mem_cons_of_mem b hd)) hne'
        (by simpa [List.getLast_cons hne'] using hstrict)
      exact ⟨inv_pos.mpr (by linarith [hsub.1]), inv_lt_one_of_one_lt₀ (by linarith [hsub.1])⟩

private lemma cfDigit_and_gaussMap_foldr :
    ∀ (n : ℕ) (a : ℕ → ℕ) (t : ℝ),
      (∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) → 0 ≤ t → t < 1 →
      (n ≤ 1 ∨ 0 < t ∨ 2 ≤ a n) →
      let x := ((List.range n).map fun i ↦ (a (i + 1) : ℝ)).foldr gaussBranch t
      gaussMap^[n] x = t ∧ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k
  | 0, _, _, _, _, _, _ => ⟨by simp, fun _ h1 h2 ↦ by omega⟩
  | 1, a, t, _, ht0, ht1, _ => by
    have hgm := gaussMap_gaussBranch (a 1 : ℤ) ht0 ht1
    have hgd := gaussDigit_gaussBranch (a 1 : ℤ) ht0 ht1
    rw [Int.cast_natCast] at hgm hgd
    dsimp only; rw [List.range_one, List.map_singleton, List.foldr_cons, List.foldr_nil]
    refine ⟨by simpa using hgm, fun k hk1 hk2 ↦ ?_⟩
    have : k = 1 := by omega
    subst this; rw [cfDigit_succ, Function.iterate_zero_apply]; simpa using congrArg Int.toNat hgd
  | m + 2, a, t, ha, ht0, ht1, hcond => by
    let a' : ℕ → ℕ := fun i ↦ a (i + 1)
    have ha' : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ a' j := fun j _ _ ↦ ha (j + 1) (by omega) (by omega)
    have hcond' : m + 1 ≤ 1 ∨ 0 < t ∨ 2 ≤ a' (m + 1) := by
      rcases hcond with h | h | h <;> [omega; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
    have hlist_eq : ((List.range (m + 2)).map fun i ↦ (a (i + 1) : ℝ)) =
        (a 1 : ℝ) :: (List.range (m + 1)).map fun i ↦ (a' (i + 1) : ℝ) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    set y : ℝ := ((List.range (m + 1)).map fun i ↦ (a' (i + 1) : ℝ)).foldr gaussBranch t
    have hy_in : 0 < y ∧ y < 1 := by
      let l : List ℕ := (List.range (m + 1)).map fun i ↦ a' (i + 1)
      have hlne : l ≠ [] := by simp [l]
      have hlast : l.getLast hlne = a (m + 2) := by simp [l, List.range_succ, a']
      have hy_eq : y = (l.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch t := by
        simp [y, l, List.map_map, comp_def]
      rw [hy_eq]; refine foldr_gaussBranch_mem_Ioo ?_ ht0 hlne ?_
      · intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
        exact ha' (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)
      · rw [hlast]; rcases hcond with h | h | h <;> [omega; exact Or.inl h; exact Or.inr h]
    have hx_eq : ((List.range (m + 2)).map fun i ↦ (a (i + 1) : ℝ)).foldr gaussBranch t =
        gaussBranch ((a 1 : ℤ) : ℝ) y := by rw [hlist_eq, List.foldr_cons, Int.cast_natCast]
    have hgm1 := gaussMap_gaussBranch (a 1 : ℤ) hy_in.1.le hy_in.2
    have hgd1 := gaussDigit_gaussBranch (a 1 : ℤ) hy_in.1.le hy_in.2
    obtain ⟨ih_gm, ih_dig⟩ := cfDigit_and_gaussMap_foldr (m + 1) a' t ha' ht0 ht1 hcond'
    dsimp only; rw [hx_eq]; refine ⟨?_, fun k hk1 hk2 ↦ ?_⟩
    · rw [Function.iterate_succ_apply, hgm1]; exact ih_gm
    · rcases k with _ | _ | s
      · omega
      · rw [cfDigit_succ, Function.iterate_zero_apply, hgd1]; simp
      · rw [← cfDigit_gaussMap, hgm1]; exact ih_dig (s + 1) (by omega) (by omega)

/-- Sharp inversion of `cylinderParamEval` for `t ∈ [0, 1)` under `n ≤ 1 ∨ 0 < t ∨ 2 ≤ a n`. -/
theorem cfDigit_eq_of_cylinderParamEval {a : ℕ → ℕ} {n : ℕ} {t : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hcond : n ≤ 1 ∨ 0 < t ∨ 2 ≤ a n) :
    gaussMap^[n] (cylinderParamEval a n t) = t ∧
      ∀ k, 1 ≤ k → k ≤ n → cfDigit (cylinderParamEval a n t) k = a k := by
  rw [cylinderParamEval_eq_foldr ha ht0]; exact cfDigit_and_gaussMap_foldr n a t ha ht0 ht1 hcond

theorem cfDigit_eq_of_mem_openCylinder {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    x ∈ Ico (0 : ℝ) 1 ∧ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k := by
  have hx01 := Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one ha hx)
  rw [openCylinder_eq_image ha] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  exact ⟨hx01, (cfDigit_eq_of_cylinderParamEval ha ht0.le ht1 (Or.inr (Or.inl ht0))).2⟩

theorem cfDigit_eq_of_mem_cylinder_of_ne_endpoint {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ cylinder a n)
    (hne : x ≠ (cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n) :
    x ∈ Ico (0 : ℝ) 1 ∧ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k :=
  cfDigit_eq_of_mem_openCylinder ha (mem_openCylinder_of_mem_cylinder_ne hx hne)

theorem cfDigit_eq_of_mem_cylinder_of_two_le {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (h2 : 2 ≤ a n) (hx : x ∈ cylinder a n) :
    x ∈ Ico (0 : ℝ) 1 ∧ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k := by
  have hx01 : x ∈ Ico (0 : ℝ) 1 := (cylinder_subset_Ico_zero_one_iff ha).mpr
    (by by_cases h1 : n = 1
        · right; subst h1; exact h2
        · exact Or.inl h1) hx
  rw [cylinder_eq_image ha] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  exact ⟨hx01, (cfDigit_eq_of_cylinderParamEval ha ht0 ht1 (Or.inr (Or.inr h2))).2⟩

/-- **Sharp cylinder-digit equivalence under `2 ≤ a n`**. -/
theorem mem_cylinder_iff_of_two_le {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (h2 : 2 ≤ a n) :
    x ∈ cylinder a n ↔ x ∈ Ico (0 : ℝ) 1 ∧ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k :=
  ⟨cfDigit_eq_of_mem_cylinder_of_two_le hn ha h2,
    fun ⟨hx, hd⟩ ↦ mem_cylinder_of_cfDigit_eq hx ha hd⟩

/-- **Sharp cylinder-digit equivalence away from `p_n / q_n`**. -/
theorem mem_cylinder_iff_of_ne_endpoint {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hne : x ≠ (cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n) :
    x ∈ cylinder a n ↔ x ∈ Ico (0 : ℝ) 1 ∧ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k :=
  ⟨fun hx ↦ cfDigit_eq_of_mem_cylinder_of_ne_endpoint ha hx hne,
    fun ⟨hx, hd⟩ ↦ mem_cylinder_of_cfDigit_eq hx ha hd⟩

private lemma irrational_ne_int_div_nat {x : ℝ} (hirr : Irrational x) (p : ℤ) (q : ℕ) :
    x ≠ (p : ℝ) / (q : ℝ) := fun h ↦ hirr ⟨(p : ℚ) / (q : ℚ), by push_cast; exact h.symm⟩

theorem mem_openCylinder_iff_of_irrational {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hirr : Irrational x) (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    x ∈ openCylinder a n ↔ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k :=
  ⟨fun h ↦ (cfDigit_eq_of_mem_openCylinder ha h).2, fun hd ↦
    mem_openCylinder_of_mem_cylinder_ne (mem_cylinder_of_cfDigit_eq hx ha hd)
      (irrational_ne_int_div_nat hirr _ _)⟩

theorem mem_cylinder_iff_of_irrational {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hirr : Irrational x) (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    x ∈ cylinder a n ↔ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k := by
  rw [mem_cylinder_iff_of_ne_endpoint ha (irrational_ne_int_div_nat hirr _ _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

theorem mem_closedCylinder_iff_of_irrational {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hirr : Irrational x) (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    x ∈ closedCylinder a n ↔ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k := by
  rw [← mem_openCylinder_iff_of_irrational hx hirr ha]
  refine ⟨fun hcl ↦ ?_, fun h ↦ openCylinder_subset_closedCylinder a n h⟩
  have hne_sum : x ≠ ((cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
      ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := by
    have h := irrational_ne_int_div_nat hirr
      (cfNumSeqInt 0 a n + cfNumZeroPrev a n) (cfDenSeq a n + cfDenPrev a n)
    push_cast at h; exact h
  have hneL : x ≠ cylinderLeft a n := by
    rcases Nat.even_or_odd n with he | ho
    · rw [cylinderLeft_of_even a he]; exact irrational_ne_int_div_nat hirr _ _
    · rw [cylinderLeft_of_odd a ho]; exact hne_sum
  have hneR : x ≠ cylinderRight a n := by
    rcases Nat.even_or_odd n with he | ho
    · rw [cylinderRight_of_even a he]; exact hne_sum
    · rw [cylinderRight_of_odd a ho]; exact irrational_ne_int_div_nat hirr _ _
  exact ⟨lt_of_le_of_ne hcl.1 hneL.symm, lt_of_le_of_ne hcl.2 hneR⟩

/-- Exact nested intersection of closed cylinders: `⋂ n, closedCylinder a n = {infEvalInt 0 a}`. -/
theorem iInter_closedCylinder_eq_singleton {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    (⋂ n : ℕ, closedCylinder a n) = {infEvalInt 0 a} := by
  ext x; simp only [mem_iInter, mem_singleton_iff]; constructor
  · intro hx
    have hdist : ∀ n : ℕ, 1 ≤ n → |x - infEvalInt 0 a| ≤ 1 / (n : ℝ) := fun n hn ↦ by
      have han : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j hj _ ↦ ha j hj
      have h1 : |x - infEvalInt 0 a| ≤ Metric.diam (closedCylinder a n) := by
        simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem
          (isCompact_closedCylinder a n).isBounded (hx n) (infEvalInt_zero_mem_closedCylinder ha n)
      have hqn : (n : ℝ) ≤ cfDenSeq a n := by exact_mod_cast le_cfDenSeq han
      have hq1 : (1 : ℝ) ≤ cfDenSeq a n := by exact_mod_cast one_le_cfDenSeq han
      exact h1.trans ((diam_closedCylinder_le_one_div_sq han).trans
        (one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by nlinarith)))
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hle := hdist (n + 1) (Nat.succ_pos n); rw [Nat.cast_add, Nat.cast_one] at hle; linarith
  · rintro rfl n; exact infEvalInt_zero_mem_closedCylinder ha n

theorem iInter_cylinder_eq_singleton {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    (⋂ n : ℕ, cylinder a n) = {infEvalInt 0 a} :=
  Subset.antisymm ((iInter_mono fun n ↦ cylinder_subset_closedCylinder a n).trans
      (iInter_closedCylinder_eq_singleton ha).subset)
    (fun _ hx ↦ by
      rw [mem_singleton_iff.mp hx]; exact mem_iInter.mpr (infEvalInt_zero_mem_cylinder ha))

theorem iInter_openCylinder_eq_singleton {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    (⋂ n : ℕ, openCylinder a n) = {infEvalInt 0 a} :=
  Subset.antisymm ((iInter_mono fun n ↦ openCylinder_subset_closedCylinder a n).trans
      (iInter_closedCylinder_eq_singleton ha).subset)
    (fun _ hx ↦ by
      rw [mem_singleton_iff.mp hx]; exact mem_iInter.mpr (infEvalInt_zero_mem_openCylinder ha))
end SymbolicBridge

/-! ### Erratum Counterexamples and Concrete Witnesses -/

section Witnesses
private lemma all_ones_eval_two :
    cfNumSeqInt 0 (fun _ : ℕ ↦ 1) 2 = 1 ∧ cfDenSeq (fun _ : ℕ ↦ 1) 2 = 2 ∧
      cfNumZeroPrev (fun _ : ℕ ↦ 1) 2 = 1 ∧ cfDenPrev (fun _ : ℕ ↦ 1) 2 = 1 := by
  refine ⟨?_, ?_, cfNumSeqInt_one 0 _, cfDenSeq_one _⟩
  · rw [show (2 : ℕ) = 0 + 2 from rfl, cfNumSeqInt_add_two, cfNumSeqInt_one, cfNumSeqInt_zero]
    norm_num
  · rw [show (2 : ℕ) = 0 + 2 from rfl, cfDenSeq_add_two, cfDenSeq_one, cfDenSeq_zero]

/-- **Boundary counterexample for half-open cylinder digit equality**:
for `a = (1, 1, …)` and `n = 2`, `I(1, 1) = [1 / 2, 2 / 3)` contains `1 / 2 = p_2 / q_2 ∈ [0, 1)`,
yet `cfDigit (1 / 2) 1 = 2 ≠ 1 = a 1` and `1 / 2 ∉ cylinder a 1 = (1 / 2, 1]`. -/
theorem erratum_cylinder_endpoint_counterexample :
    let a : ℕ → ℕ := fun _ ↦ 1
    (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 ∧ cylinder a 2 = Ico (1 / 2 : ℝ) (2 / 3) ∧
      (1 / 2 : ℝ) ∈ cylinder a 2 ∧ (1 / 2 : ℝ) ∈ closedCylinder a 2 ∧
      (1 / 2 : ℝ) = (cfNumSeqInt 0 a 2 : ℝ) / cfDenSeq a 2 ∧
      cfDigit (1 / 2 : ℝ) 1 = 2 ∧ cfDigit (1 / 2 : ℝ) 1 ≠ a 1 ∧ (1 / 2 : ℝ) ∉ cylinder a 1 := by
  dsimp only; obtain ⟨hp2, hq2, hpp2, hqp2⟩ := all_ones_eval_two
  have hcyl2 : cylinder (fun _ : ℕ ↦ 1) 2 = Ico (1 / 2 : ℝ) (2 / 3) := by
    rw [cylinder_of_even _ even_two, hp2, hq2, hpp2, hqp2]; norm_num
  have hcyl1 : cylinder (fun _ : ℕ ↦ 1) 1 = Ioc (1 / 2 : ℝ) 1 := by rw [cylinder_one]; norm_num
  have hdig : cfDigit (1 / 2 : ℝ) 1 = 2 := by
    have hd : gaussDigit (1 / 2 : ℝ) = 2 := by
      rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]; norm_num
    rw [cfDigit_succ, Function.iterate_zero_apply, hd]; rfl
  refine ⟨by norm_num, hcyl2, by rw [hcyl2]; norm_num,
    cylinder_subset_closedCylinder _ 2 (by rw [hcyl2]; norm_num),
    by rw [hp2, hq2]; norm_num, hdig, by omega, by rw [hcyl1]; norm_num⟩

/-- **Order-1 unit-interval boundary counterexample**: `I(1) = (1 / 2, 1]` contains `1 ∉ [0, 1)`. -/
theorem erratum_cylinder_one_endpoint_counterexample :
    let a : ℕ → ℕ := fun _ ↦ 1
    cylinder a 1 = Ioc (1 / 2 : ℝ) 1 ∧ (1 : ℝ) ∈ cylinder a 1 ∧ (1 : ℝ) ∉ Ico (0 : ℝ) 1 := by
  dsimp only; have hcyl1 : cylinder (fun _ : ℕ ↦ 1) 1 = Ioc (1 / 2 : ℝ) 1 := by
    rw [cylinder_one]; norm_num
  exact ⟨hcyl1, by rw [hcyl1]; norm_num, by norm_num⟩

/-- Concrete witnesses for `cylinder`, `volume`, and `Metric.diam` at orders `1` and `2`. -/
theorem cylinder_unit_witness :
    let a : ℕ → ℕ := fun _ ↦ 1
    cylinder a 1 = Ioc (1 / 2 : ℝ) 1 ∧ volume (cylinder a 1) = ENNReal.ofReal (1 / 2) ∧
      Metric.diam (cylinder a 1) = 1 / 2 ∧ cylinder a 2 = Ico (1 / 2 : ℝ) (2 / 3) ∧
      volume (cylinder a 2) = ENNReal.ofReal (1 / 6) ∧ Metric.diam (cylinder a 2) = 1 / 6 := by
  dsimp only; obtain ⟨_, hq2, _, hqp2⟩ := all_ones_eval_two
  have ha : ∀ j, 1 ≤ j → j ≤ 2 → 1 ≤ (fun _ : ℕ ↦ 1) j := fun _ _ _ ↦ le_rfl
  have ha1 : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ (fun _ : ℕ ↦ 1) j := fun _ _ _ ↦ le_rfl
  refine ⟨by rw [cylinder_one]; norm_num, by rw [volume_cylinder ha1]; simp; norm_num,
    by rw [diam_cylinder ha1]; simp; norm_num, erratum_cylinder_endpoint_counterexample.2.1,
    by rw [volume_cylinder ha, hq2, hqp2]; norm_num, by rw [diam_cylinder ha, hq2, hqp2]; norm_num⟩

/-- Golden-ratio cylinder witness: `(√5 - 1) / 2` lies in every all-ones cylinder and is the unique
point of their nested intersection. -/
theorem golden_ratio_cylinder_witness :
    (∀ n : ℕ, (√5 - 1) / 2 ∈ openCylinder (fun _ ↦ 1) n) ∧
      (∀ n : ℕ, (√5 - 1) / 2 ∈ cylinder (fun _ ↦ 1) n) ∧
      (⋂ n : ℕ, closedCylinder (fun _ ↦ 1) n) = {(√5 - 1) / 2} := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ 1) i := fun _ _ ↦ le_rfl
  have hgr : infEvalInt 0 (fun _ ↦ 1) = (√5 - 1) / 2 := golden_ratio_infEval_witness.1
  exact ⟨fun n ↦ hgr ▸ infEvalInt_zero_mem_openCylinder ha n,
    fun n ↦ hgr ▸ infEvalInt_zero_mem_cylinder ha n,
    hgr ▸ iInter_closedCylinder_eq_singleton ha⟩
end Witnesses

end GenContFract
