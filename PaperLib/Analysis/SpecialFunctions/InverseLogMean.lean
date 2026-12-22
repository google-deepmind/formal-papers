module

public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean

import Mathlib.Tactic.Linarith

/-!
# Inverse Logarithmic Mean Identities, Comparison Chain, and Upwind Flux Bounds

This module develops the algebraic and inequality theory of the inverse logarithmic mean
`(Real.logMean a⁻¹ b⁻¹)⁻¹ = a * b / Real.logMean a b` on `(0, ∞)^2`, together with the
equivalence bridge `Real.logMean_eq_logarithmicMean_of_pos` linking `Real.logMean` to
`Real.logarithmicMean` on the positive quadrant. It establishes the classical
harmonic–inverse-logarithmic–geometric–antiharmonic comparison chain and proves the `[min a b,
max a b]` enclosure for upwind-perturbed inverse logarithmic interface fluxes.

## Main declarations

* `Real.logMean_eq_logarithmicMean_of_pos`: agreement of `Real.logMean` and
  `Real.logarithmicMean` on `(0, ∞)^2`.
* `Real.logMean_inv_inv`, `Real.inv_logMean_inv`, `Real.inv_logMean_inv_self`,
  `Real.inv_logMean_inv_comm`, `Real.inv_logMean_inv_pos`, `Real.inv_logMean_inv_mul_sub_inv`,
  `Real.sub_inv_eq_neg_div_mul`: reciprocal logarithmic mean identities,
  diagonal/symmetry/positivity API, and clearing-denominators reciprocal difference formulas.
* `Real.harmonicMean_lt_inv_logMean_inv`, `Real.harmonicMean_le_inv_logMean_inv`,
  `Real.inv_logMean_inv_lt_sqrt_mul`, `Real.inv_logMean_inv_le_sqrt_mul`,
  `Real.sqrt_mul_le_sq_add_sq_div_add`, `Real.inv_logMean_inv_mem_Icc_of_upwind`: the
  Harmonic–InverseLog–Geometric–Antiharmonic chain and upwind-flux `[min a b, max a b]` enclosure
  for all weights `s ∈ [-1, 1]`.
* `Real.inv_logMean_inv_one_exp`, `Real.harmonicMean_lt_inv_logMean_inv_lt_sqrt_mul_one_four`,
  `Real.inv_logMean_inv_upwind_strict_Ioo_witness`: concrete evaluation, strict chain separation,
  and strict interior upwind-enclosure witnesses.

## References

* Marco Artiano, Kieran Ricardo, Oswald Knoth, Peter Spichtinger, Hendrik Ranocha,
  *Entropy-Stable and Well-Balanced Discontinuous Galerkin Methods for the Compressible Euler
  Equations in Vector-Invariant Form*, arXiv:2610.05820 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace Real

/-! ### Bridge and inverse logarithmic mean algebraic API -/

/-- On the positive quadrant `(0, ∞)^2`, `Real.logMean` agrees with `Real.logarithmicMean`. -/
theorem logMean_eq_logarithmicMean_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b = logarithmicMean a b := by
  simp only [logMean_def, logarithmicMean_def, ha, hb, and_self, ↓reduceIte]

/-- Reciprocal identity for the logarithmic mean: for `0 < a` and `0 < b`,
`Real.logMean a⁻¹ b⁻¹ = Real.logMean a b / (a * b)`. -/
theorem logMean_inv_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a⁻¹ b⁻¹ = logMean a b / (a * b) := by
  have hab : 0 < (a * b)⁻¹ := inv_pos.mpr (mul_pos ha hb)
  have hmul : (a * b)⁻¹ * b = a⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
  have hmul' : (a * b)⁻¹ * a = b⁻¹ := by
    rw [mul_inv, mul_comm a⁻¹ b⁻¹, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  calc
    logMean a⁻¹ b⁻¹ = logMean ((a * b)⁻¹ * b) ((a * b)⁻¹ * a) := by rw [hmul, hmul']
    _ = (a * b)⁻¹ * logMean b a := logMean_mul_left hab hb ha
    _ = logMean a b / (a * b) := by rw [logMean_comm, inv_mul_eq_div]

/-- Inverse logarithmic mean identity: for `0 < a` and `0 < b`,
`(Real.logMean a⁻¹ b⁻¹)⁻¹ = a * b / Real.logMean a b`. -/
theorem inv_logMean_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (logMean a⁻¹ b⁻¹)⁻¹ = a * b / logMean a b := by
  rw [logMean_inv_inv ha hb, inv_div]

/-- Diagonal reduction for the inverse logarithmic mean: `(Real.logMean a⁻¹ a⁻¹)⁻¹ = a` for any
`a : ℝ`. -/
@[grind =]
theorem inv_logMean_inv_self (a : ℝ) : (logMean a⁻¹ a⁻¹)⁻¹ = a := by
  rw [logMean_self, inv_inv]

/-- Symmetry of the inverse logarithmic mean:
`(Real.logMean a⁻¹ b⁻¹)⁻¹ = (Real.logMean b⁻¹ a⁻¹)⁻¹` for all `a b : ℝ`. -/
theorem inv_logMean_inv_comm (a b : ℝ) : (logMean a⁻¹ b⁻¹)⁻¹ = (logMean b⁻¹ a⁻¹)⁻¹ := by
  rw [logMean_comm]

/-- Positivity of the inverse logarithmic mean on `(0, ∞)^2`. -/
theorem inv_logMean_inv_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (logMean a⁻¹ b⁻¹)⁻¹ :=
  inv_pos.mpr (logMean_pos (inv_pos.mpr ha) (inv_pos.mpr hb))

/-- Clearing-denominators identity for the inverse logarithmic mean:
`(Real.logMean a⁻¹ b⁻¹)⁻¹ * (a⁻¹ - b⁻¹) = -(Real.log a - Real.log b)` for `0 < a` and `0 < b`. -/
theorem inv_logMean_inv_mul_sub_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (logMean a⁻¹ b⁻¹)⁻¹ * (a⁻¹ - b⁻¹) = -(log a - log b) := by
  have hlog := sub_log_mul_logMean (inv_pos.mpr ha) (inv_pos.mpr hb)
  have hne : logMean a⁻¹ b⁻¹ ≠ 0 := logMean_ne_zero (inv_pos.mpr ha) (inv_pos.mpr hb)
  rw [log_inv, log_inv] at hlog
  calc
    (logMean a⁻¹ b⁻¹)⁻¹ * (a⁻¹ - b⁻¹)
        = (logMean a⁻¹ b⁻¹)⁻¹ * ((-log a - -log b) * logMean a⁻¹ b⁻¹) := by rw [hlog]
    _ = (-log a - -log b) * ((logMean a⁻¹ b⁻¹)⁻¹ * logMean a⁻¹ b⁻¹) := by ring
    _ = -(log a - log b) := by rw [inv_mul_cancel₀ hne, mul_one]; ring

/-- Algebraic identity for the difference of reciprocals:
`a⁻¹ - b⁻¹ = -(a - b) / (a * b)` whenever `a ≠ 0` and `b ≠ 0`. -/
theorem sub_inv_eq_neg_div_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ - b⁻¹ = -(a - b) / (a * b) := by
  field_simp
  ring

/-! ### Harmonic–InverseLog–Geometric–Antiharmonic chain and upwind flux bound -/

/-- Strict harmonic–inverse-logarithmic mean inequality
`2 * a * b / (a + b) < (Real.logMean a⁻¹ b⁻¹)⁻¹` for `0 < a`, `0 < b`, and `a ≠ b`. -/
theorem harmonicMean_lt_inv_logMean_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    2 * a * b / (a + b) < (logMean a⁻¹ b⁻¹)⁻¹ := by
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  have hne_inv : a⁻¹ ≠ b⁻¹ := inv_inj.ne.mpr hne
  have hlt := logMean_lt_arithMean hai hbi hne_inv
  have hinv := inv_strictAnti₀ (logMean_pos hai hbi) hlt
  have ham : ((a⁻¹ + b⁻¹) / 2)⁻¹ = 2 * a * b / (a + b) := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    field_simp
    ring
  rwa [ham] at hinv

/-- Harmonic–inverse-logarithmic mean inequality `2 * a * b / (a + b) ≤ (Real.logMean a⁻¹ b⁻¹)⁻¹`
for `0 < a` and `0 < b`. -/
theorem harmonicMean_le_inv_logMean_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * a * b / (a + b) ≤ (logMean a⁻¹ b⁻¹)⁻¹ := by
  rcases eq_or_ne a b with rfl | hne
  · rw [inv_logMean_inv_self]
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
    ring_nf
    rfl
  · exact (harmonicMean_lt_inv_logMean_inv ha hb hne).le

/-- Strict inverse-logarithmic–geometric mean inequality `(Real.logMean a⁻¹ b⁻¹)⁻¹ < √(a * b)`
for `0 < a`, `0 < b`, and `a ≠ b`. -/
theorem inv_logMean_inv_lt_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (logMean a⁻¹ b⁻¹)⁻¹ < √(a * b) := by
  have hlt := sqrt_mul_lt_logMean ha hb hne
  have hsqrt_pos : 0 < √(a * b) := sqrt_pos.mpr (mul_pos ha hb)
  rw [inv_logMean_inv ha hb, div_lt_iff₀ (logMean_pos ha hb)]
  calc
    a * b = √(a * b) * √(a * b) := (mul_self_sqrt (mul_pos ha hb).le).symm
    _ < √(a * b) * logMean a b := mul_lt_mul_of_pos_left hlt hsqrt_pos

/-- Inverse-logarithmic–geometric mean inequality `(Real.logMean a⁻¹ b⁻¹)⁻¹ ≤ √(a * b)`
for `0 < a` and `0 < b`. -/
theorem inv_logMean_inv_le_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (logMean a⁻¹ b⁻¹)⁻¹ ≤ √(a * b) := by
  rcases eq_or_ne a b with rfl | hne
  · rw [inv_logMean_inv_self, ← sq, sqrt_sq ha.le]
  · exact (inv_logMean_inv_lt_sqrt_mul ha hb hne).le

/-- Geometric–antiharmonic mean inequality `√(a * b) ≤ (a ^ 2 + b ^ 2) / (a + b)` for `0 < a`
and `0 < b`. -/
theorem sqrt_mul_le_sq_add_sq_div_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a * b) ≤ (a ^ 2 + b ^ 2) / (a + b) := by
  have hgm_am : √(a * b) ≤ (a + b) / 2 := by
    have hsq : (√a - √b) ^ 2 ≥ 0 := sq_nonneg _
    have hmul : √(a * b) = √a * √b := sqrt_mul ha.le b
    have ha2 : √a ^ 2 = a := sq_sqrt ha.le
    have hb2 : √b ^ 2 = b := sq_sqrt hb.le
    nlinarith
  have ham_ahm : (a + b) / 2 ≤ (a ^ 2 + b ^ 2) / (a + b) := by
    rw [le_div_iff₀ (add_pos ha hb)]
    have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    linarith
  exact hgm_am.trans ham_ahm

/-- Upwind-flux enclosure for the inverse logarithmic mean: for `0 < a`, `0 < b`, and any
`s ∈ Set.Icc (-1 : ℝ) 1`, the perturbed flux
`(Real.logMean a⁻¹ b⁻¹)⁻¹ - (min a b / (a + b)) * (b - a) * s` lies in `[min a b, max a b]`. -/
theorem inv_logMean_inv_mem_Icc_of_upwind {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (logMean a⁻¹ b⁻¹)⁻¹ - (min a b / (a + b)) * (b - a) * s ∈ Set.Icc (min a b) (max a b) := by
  wlog hab : a ≤ b generalizing a b s
  · have hba : b ≤ a := le_of_not_ge hab
    have hs' : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hres := this hb ha hs' hba
    have hshift : (min b a / (b + a)) * (a - b) * (-s) = (min a b / (a + b)) * (b - a) * s := by
      rw [min_comm, add_comm]
      ring
    rwa [hshift, min_comm, max_comm, logMean_comm b⁻¹ a⁻¹] at hres
  have hsum_pos : 0 < a + b := add_pos ha hb
  have hstep_nn : 0 ≤ (a / (a + b)) * (b - a) :=
    mul_nonneg (div_nonneg ha.le hsum_pos.le) (sub_nonneg.mpr hab)
  have hS_lo : -((a / (a + b)) * (b - a)) ≤ (a / (a + b)) * (b - a) * s := by
    calc
      -((a / (a + b)) * (b - a)) = (a / (a + b)) * (b - a) * (-1) := by ring
      _ ≤ (a / (a + b)) * (b - a) * s := mul_le_mul_of_nonneg_left hs.1 hstep_nn
  have hS_hi : (a / (a + b)) * (b - a) * s ≤ (a / (a + b)) * (b - a) := by
    calc
      (a / (a + b)) * (b - a) * s ≤ (a / (a + b)) * (b - a) * 1 :=
        mul_le_mul_of_nonneg_left hs.2 hstep_nn
      _ = (a / (a + b)) * (b - a) := by ring
  have h_hm : a + (a / (a + b)) * (b - a) = 2 * a * b / (a + b) := by
    have hne : a + b ≠ 0 := hsum_pos.ne'
    field_simp
    ring
  have h_ahm : b - (a / (a + b)) * (b - a) = (a ^ 2 + b ^ 2) / (a + b) := by
    have hne : a + b ≠ 0 := hsum_pos.ne'
    field_simp
    ring
  have h_lo_chain : 2 * a * b / (a + b) ≤ (logMean a⁻¹ b⁻¹)⁻¹ :=
    harmonicMean_le_inv_logMean_inv ha hb
  have h_hi_chain : (logMean a⁻¹ b⁻¹)⁻¹ ≤ (a ^ 2 + b ^ 2) / (a + b) :=
    (inv_logMean_inv_le_sqrt_mul ha hb).trans (sqrt_mul_le_sq_add_sq_div_add ha hb)
  rw [min_eq_left hab, max_eq_right hab]
  refine ⟨by linarith, by linarith⟩

/-! ### Concrete evaluation, separation, and interior-enclosure witnesses -/

/-- Concrete evaluation witness at `(1, exp 1)`:
`(Real.logMean 1⁻¹ (Real.exp 1)⁻¹)⁻¹ = Real.exp 1 / (Real.exp 1 - 1)`. -/
theorem inv_logMean_inv_one_exp :
    (logMean (1 : ℝ)⁻¹ (exp 1)⁻¹)⁻¹ = exp 1 / (exp 1 - 1) := by
  rw [inv_logMean_inv zero_lt_one (exp_pos 1), one_mul, logMean_one_exp]

/-- Concrete strict separation witness on `(1, 4)`:
`2 * 1 * 4 / (1 + 4) < (Real.logMean 1⁻¹ 4⁻¹)⁻¹ < √(1 * 4)`. -/
theorem harmonicMean_lt_inv_logMean_inv_lt_sqrt_mul_one_four :
    2 * (1 : ℝ) * 4 / (1 + 4) < (logMean (1 : ℝ)⁻¹ 4⁻¹)⁻¹ ∧
      (logMean (1 : ℝ)⁻¹ 4⁻¹)⁻¹ < √((1 : ℝ) * 4) :=
  ⟨harmonicMean_lt_inv_logMean_inv zero_lt_one (by norm_num) (by norm_num),
    inv_logMean_inv_lt_sqrt_mul zero_lt_one (by norm_num) (by norm_num)⟩

/-- Strict interior upwind-enclosure witness on `(1, 4)` at `s = 1` and `s = -1`: both endpoint
perturbations stay strictly inside `(1, 4)`. -/
theorem inv_logMean_inv_upwind_strict_Ioo_witness :
    (1 : ℝ) < (logMean (1 : ℝ)⁻¹ 4⁻¹)⁻¹ - (min (1 : ℝ) 4 / (1 + 4)) * (4 - 1) * 1 ∧
      (logMean (1 : ℝ)⁻¹ 4⁻¹)⁻¹ - (min (1 : ℝ) 4 / (1 + 4)) * (4 - 1) * (-1) < 4 := by
  obtain ⟨hlo, hhi⟩ := harmonicMean_lt_inv_logMean_inv_lt_sqrt_mul_one_four
  have hsqrt : √((1 : ℝ) * 4) = 2 := by
    rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hmin : min (1 : ℝ) 4 = 1 := by norm_num
  rw [hmin]
  rw [hsqrt] at hhi
  constructor <;> linarith

end Real
