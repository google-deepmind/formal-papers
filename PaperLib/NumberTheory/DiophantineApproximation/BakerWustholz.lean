module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.DiophantineApproximation.Matveev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.UnitEquation.ExponentBound

/-!
# Baker–Wüstholz Quantitative Linear Forms in Logarithms

This module derives the Baker–Wüstholz (1993) quantitative lower bound for nonvanishing
$\mathbb{Z}$-linear forms in principal complex logarithms of nonzero algebraic numbers as a
`@[megatheorem_corollary]` consequence of Matveev's reduced-degree theorem
`PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev 2000, Corollary 2.3),
develops its (under standard Lean axioms) height and structural-constant API, proves unconditional
base cases under standard Lean axioms (including the exact rank-$1$ Baker–Wüstholz inequality over
every number field and a concrete $n = 2$ numerical witness) and hypothesis-sharpness
counterexamples (multiplicative dependence and a Liouville transcendental obstruction), and deduces
`@[megatheorem_corollary]` consequences including exponential/power-law forms, real positive
logarithm forms, the multiplicative lower bound on $|\prod_i \sigma(\alpha_i)^{b_i} - 1|$, and
the effective Baker–Wüstholz exponent bound and finiteness theorem for number-field unit equations
$\alpha x + \beta y = 1$ in $(\mathcal{O}_K)^\times$.

## Main declarations

- `NumberField.bakerWustholzConst`, `NumberField.bakerModifiedHeight`,
  `NumberField.bakerCoeffBound`, `NumberField.linearFormLog`,
  `NumberField.bakerWustholzMultConst`, `NumberField.unitEquationBakerConst`,
  `NumberField.Units.unitLogCoordNorm`, `NumberField.Units.unitLogCoordNorm_def`: proved under
  standard Lean axioms, definitions of the Baker–Wüstholz structural
  constant $C(n, d) = 18(n+1)!\,n^{n+1}(32d)^{n+2}\log(2nd)$, modified height
  $h'(\alpha) = \max(h(\alpha), |\log \sigma(\alpha)|/d, 1/d)$, coefficient bound
  $B(b) = \max(e, \max_i |b_i|)$, linear form $\Lambda = \sum_i b_i \log \sigma(\alpha_i)$,
  derived multiplicative and unit-equation constants, and unit log-space coordinate norm, together
  with positivity and field-extension monotonicity
  (`NumberField.bakerWustholzConst_mul_prod_le_of_algebra`).
- `NumberField.bakerWustholz_linearForm_log`: `@[megatheorem_corollary]` proof of the
  Baker–Wüstholz lower bound
  $\log \|\Lambda\| \ge -C(n, d) \bigl(\prod_i h'(\alpha_i)\bigr) \log B(b)$ whenever $n \ge 1$,
  $\alpha_i \ne 0$, and $\Lambda \ne 0$.
- `NumberField.bakerWustholz_linearForm_log_fin_one`,
  `NumberField.bakerWustholz_linearForm_log_two_three`: proved under standard Lean axioms,
  unconditional base-case proofs
  establishing the exact $n = 1$ Baker–Wüstholz inequality over every number field via the
  fundamental inequality for heights, and the concrete $n = 2$ witness $(\alpha, b) = ((2, 3),
  (1, -1))$ over $\mathbb{Q}$.
- `NumberField.exists_linearFormLog_eq_zero_of_ne_zero`,
  `NumberField.exists_small_linearForm_log_liouville`: proved under standard Lean axioms,
  hypothesis-sharpness
  counterexamples showing that neither the nonvanishing hypothesis $\Lambda \ne 0$ nor the
  algebraicity (`NumberField`) hypothesis can be omitted.
- `NumberField.exp_neg_bakerWustholz_le_norm_linearFormLog`,
  `NumberField.bakerCoeffBound_rpow_neg_le_norm_linearFormLog`,
  `NumberField.bakerWustholz_norm_prod_zpow_sub_one`,
  `Real.bakerWustholz_linearForm_log`,
  `NumberField.Units.bakerWustholz_max_abs_le_of_mul_add_mul_eq_one`,
  `NumberField.Units.finite_unitEquation_solutions`: `@[megatheorem_corollary]` consequences for
  exponential/power-law forms, real positive algebraic logarithms, multiplicative forms, and
  effective exponent bounds and finiteness for number-field unit equations.
-/

public section

open scoped NumberField

namespace NumberField

/-! ### standard Lean axioms Definitions and Basic API -/

/-- The Baker–Wüstholz structural constant
$C(n, d) = 18 (n + 1)!\, n^{n + 1} (32 d)^{n + 2} \log(2 n d)$ for $n$ logarithms over a number
field of degree $d$. -/
noncomputable def bakerWustholzConst (n d : ℕ) : ℝ :=
  18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) *
    (32 * (d : ℝ)) ^ (n + 2) * Real.log (2 * (n : ℝ) * (d : ℝ))

/-- Defining formula for `NumberField.bakerWustholzConst`. -/
theorem bakerWustholzConst_def (n d : ℕ) :
    bakerWustholzConst n d =
      18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) *
        (32 * (d : ℝ)) ^ (n + 2) * Real.log (2 * (n : ℝ) * (d : ℝ)) :=
  (rfl)

/-- For $n = 0$ logarithms, `NumberField.bakerWustholzConst 0 d` equals `0`. -/
@[simp]
theorem bakerWustholzConst_zero_left (d : ℕ) : bakerWustholzConst 0 d = 0 := by
  simp [bakerWustholzConst_def]

/-- At degree $d = 0$, `NumberField.bakerWustholzConst n 0` equals `0`. -/
@[simp]
theorem bakerWustholzConst_zero_right (n : ℕ) : bakerWustholzConst n 0 = 0 := by
  simp [bakerWustholzConst_def]

/-- The Baker–Wüstholz structural constant is strictly positive for $n \ge 1$ and $d \ge 1$. -/
theorem bakerWustholzConst_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    0 < bakerWustholzConst n d := by
  rw [bakerWustholzConst_def]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 < Real.log (2 * (n : ℝ) * (d : ℝ)) := by
    apply Real.log_pos
    nlinarith
  have hfac : (0 : ℝ) < Nat.factorial (n + 1) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  have hpow1 : (0 : ℝ) < (n : ℝ) ^ (n + 1) := pow_pos (by linarith) _
  have hpow2 : (0 : ℝ) < (32 * (d : ℝ)) ^ (n + 2) := pow_pos (by linarith) _
  positivity

/-- The Baker–Wüstholz structural constant is nonnegative for all natural numbers `n` and `d`. -/
theorem bakerWustholzConst_nonneg (n d : ℕ) : 0 ≤ bakerWustholzConst n d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (bakerWustholzConst_pos hn hd).le

/-- The Baker–Wüstholz modified height
$h'(\alpha) = \max\bigl(h(\alpha), \|\log(\sigma \alpha)\| / d, 1 / d\bigr)$ of an element
$\alpha$ of a number field $K$ of degree $d = [K : \mathbb{Q}]$ with respect to a complex
embedding $\sigma : K \to \mathbb{C}$. -/
noncomputable def bakerModifiedHeight {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) : ℝ :=
  max (absLogHeight₁ α)
    (max (‖Complex.log (σ α)‖ / (Module.finrank ℚ K : ℝ))
      (1 / (Module.finrank ℚ K : ℝ)))

/-- Defining formula for `NumberField.bakerModifiedHeight`. -/
theorem bakerModifiedHeight_def {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) :
    bakerModifiedHeight σ α =
      max (absLogHeight₁ α)
        (max (‖Complex.log (σ α)‖ / (Module.finrank ℚ K : ℝ))
          (1 / (Module.finrank ℚ K : ℝ))) :=
  (rfl)

/-- At $\alpha = 1$, `NumberField.bakerModifiedHeight σ 1` simplifies to
`(Module.finrank ℚ K : ℝ)⁻¹`. -/
@[simp]
theorem bakerModifiedHeight_one {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) :
    bakerModifiedHeight σ 1 = (Module.finrank ℚ K : ℝ)⁻¹ := by
  simp [bakerModifiedHeight_def]

/-- At $\alpha = 0$, `NumberField.bakerModifiedHeight σ 0` simplifies to
`(Module.finrank ℚ K : ℝ)⁻¹`. -/
@[simp]
theorem bakerModifiedHeight_zero {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) :
    bakerModifiedHeight σ 0 = (Module.finrank ℚ K : ℝ)⁻¹ := by
  simp [bakerModifiedHeight_def]

/-- The absolute logarithmic Weil height is bounded above by `NumberField.bakerModifiedHeight`. -/
theorem absLogHeight₁_le_bakerModifiedHeight {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) :
    absLogHeight₁ α ≤ bakerModifiedHeight σ α :=
  le_max_left _ _

/-- The normalized principal-logarithm norm $\|\log(\sigma \alpha)\| / [K : \mathbb{Q}]$ is bounded
above by `NumberField.bakerModifiedHeight`. -/
theorem norm_log_div_finrank_le_bakerModifiedHeight {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) :
    ‖Complex.log (σ α)‖ / (Module.finrank ℚ K : ℝ) ≤ bakerModifiedHeight σ α :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The reciprocal field degree $1 / [K : \mathbb{Q}]$ is bounded above by
`NumberField.bakerModifiedHeight`. -/
theorem one_div_finrank_le_bakerModifiedHeight {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) :
    1 / (Module.finrank ℚ K : ℝ) ≤ bakerModifiedHeight σ α :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- The Baker–Wüstholz modified height is strictly positive for every element of a number field. -/
theorem bakerModifiedHeight_pos {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) :
    0 < bakerModifiedHeight σ α := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  exact lt_of_lt_of_le (one_div_pos.mpr hd) (one_div_finrank_le_bakerModifiedHeight σ α)

/-- Nonnegativity of `NumberField.bakerModifiedHeight`. -/
theorem bakerModifiedHeight_nonneg {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) :
    0 ≤ bakerModifiedHeight σ α :=
  (bakerModifiedHeight_pos σ α).le

/-- Monotonicity of the Baker–Wüstholz product $C(n, d) \prod_{i=1}^n h'(\alpha_i)$ under an
extension of number fields $L / K$: passing to a larger number field only increases the product,
because $d_L^n \prod_i h'_L(\alpha_i) \ge d_K^n \prod_i h'_K(\alpha_i)$ while $C(n, d) / d^n$ is
increasing in $d$. -/
theorem bakerWustholzConst_mul_prod_le_of_algebra
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (τ : L →+* ℂ) {n : ℕ} (hn : 1 ≤ n) (α : Fin n → K) :
    bakerWustholzConst n (Module.finrank ℚ K) *
        (∏ i, bakerModifiedHeight (τ.comp (algebraMap K L)) (α i)) ≤
      bakerWustholzConst n (Module.finrank ℚ L) *
        (∏ i, bakerModifiedHeight τ (algebraMap K L (α i))) := by
  set dK : ℝ := (Module.finrank ℚ K : ℝ)
  set dL : ℝ := (Module.finrank ℚ L : ℝ)
  have hdK_pos : 0 < dK := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hdL_pos : 0 < dL := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have hdKL : dK ≤ dL := by
    have hmul : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
      Module.finrank_mul_finrank ℚ K L
    have h1 : 1 ≤ Module.finrank K L := Module.finrank_pos
    have hnat : Module.finrank ℚ K ≤ Module.finrank ℚ L := by
      calc Module.finrank ℚ K = Module.finrank ℚ K * 1 := (mul_one _).symm
        _ ≤ Module.finrank ℚ K * Module.finrank K L := Nat.mul_le_mul_left _ h1
        _ = Module.finrank ℚ L := hmul
    exact Nat.cast_le.mpr hnat
  have hfactor : ∀ i : Fin n,
      dK * bakerModifiedHeight (τ.comp (algebraMap K L)) (α i) ≤
        dL * bakerModifiedHeight τ (algebraMap K L (α i)) := by
    intro i
    rw [bakerModifiedHeight_def, bakerModifiedHeight_def,
      mul_max_of_nonneg _ _ hdK_pos.le, mul_max_of_nonneg _ _ hdK_pos.le,
      mul_max_of_nonneg _ _ hdL_pos.le, mul_max_of_nonneg _ _ hdL_pos.le,
      mul_div_cancel₀ _ hdK_pos.ne', mul_div_cancel₀ _ hdK_pos.ne',
      mul_div_cancel₀ _ hdL_pos.ne', mul_div_cancel₀ _ hdL_pos.ne',
      absLogHeight₁_map]
    simp only [RingHom.comp_apply]
    refine max_le_max ?_ le_rfl
    have habs_nonneg : 0 ≤ absLogHeight₁ (α i) := by
      rw [absLogHeight₁_eq_div, Height.logHeight₁_eq_log_mulHeight₁]
      exact div_nonneg (Real.log_nonneg (Height.one_le_mulHeight₁ _)) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hdKL habs_nonneg
  have hprod :
      dK ^ n * ∏ i, bakerModifiedHeight (τ.comp (algebraMap K L)) (α i) ≤
        dL ^ n * ∏ i, bakerModifiedHeight τ (algebraMap K L (α i)) := by
    have h1 : ∏ i : Fin n, (dK * bakerModifiedHeight (τ.comp (algebraMap K L)) (α i)) ≤
        ∏ i : Fin n, (dL * bakerModifiedHeight τ (algebraMap K L (α i))) :=
      Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg hdK_pos.le (bakerModifiedHeight_nonneg _ _))
        (fun i _ ↦ hfactor i)
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using h1
  have hsplit : ∀ d : ℝ,
      18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) *
          (32 * d) ^ (n + 2) * Real.log (2 * (n : ℝ) * d) =
        (18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2) *
          (d ^ 2 * Real.log (2 * (n : ℝ) * d))) * d ^ n := by
    intro d
    rw [mul_pow, pow_add d n 2]
    ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogK_nonneg : 0 ≤ Real.log (2 * (n : ℝ) * dK) := by
    apply Real.log_nonneg
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1d : (1 : ℝ) ≤ dK := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
    nlinarith
  have hlog_le : Real.log (2 * (n : ℝ) * dK) ≤ Real.log (2 * (n : ℝ) * dL) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hpref :
      18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2) *
          (dK ^ 2 * Real.log (2 * (n : ℝ) * dK)) ≤
        18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2) *
          (dL ^ 2 * Real.log (2 * (n : ℝ) * dL)) := by
    gcongr
  have hlogL_nonneg : 0 ≤ Real.log (2 * (n : ℝ) * dL) := hlogK_nonneg.trans hlog_le
  calc bakerWustholzConst n (Module.finrank ℚ K) *
          (∏ i, bakerModifiedHeight (τ.comp (algebraMap K L)) (α i))
    _ = (18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2) *
          (dK ^ 2 * Real.log (2 * (n : ℝ) * dK))) *
          (dK ^ n * ∏ i, bakerModifiedHeight (τ.comp (algebraMap K L)) (α i)) := by
        rw [bakerWustholzConst_def]
        change (18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) *
            (32 * dK) ^ (n + 2) * Real.log (2 * (n : ℝ) * dK)) * _ = _
        rw [hsplit dK]
        ring
    _ ≤ (18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2) *
          (dL ^ 2 * Real.log (2 * (n : ℝ) * dL))) *
          (dL ^ n * ∏ i, bakerModifiedHeight τ (algebraMap K L (α i))) := by
        refine mul_le_mul hpref hprod ?_ (by positivity)
        exact mul_nonneg (pow_nonneg hdK_pos.le n)
          (Finset.prod_nonneg fun i _ ↦ bakerModifiedHeight_nonneg _ _)
    _ = bakerWustholzConst n (Module.finrank ℚ L) *
          (∏ i, bakerModifiedHeight τ (algebraMap K L (α i))) := by
        rw [bakerWustholzConst_def]
        change _ = (18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) *
            (32 * dL) ^ (n + 2) * Real.log (2 * (n : ℝ) * dL)) * _
        rw [hsplit dL]
        ring

/-- The Baker–Wüstholz coefficient height $B(b) = \max\bigl(e, \max_i |b_i|\bigr)$ for an integer
tuple `b : Fin n → ℤ`. -/
noncomputable def bakerCoeffBound {n : ℕ} (b : Fin n → ℤ) : ℝ :=
  max (Real.exp 1) ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ)

/-- Defining formula for `NumberField.bakerCoeffBound`. -/
theorem bakerCoeffBound_def {n : ℕ} (b : Fin n → ℤ) :
    bakerCoeffBound b =
      max (Real.exp 1) ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) :=
  (rfl)

/-- For the zero exponent tuple, `NumberField.bakerCoeffBound 0` equals `Real.exp 1`. -/
@[simp]
theorem bakerCoeffBound_zero {n : ℕ} : bakerCoeffBound (0 : Fin n → ℤ) = Real.exp 1 := by
  rw [bakerCoeffBound_def]
  have hsup : (Finset.univ.sup fun i : Fin n ↦ ((0 : Fin n → ℤ) i).natAbs) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)
  rw [hsup, Nat.cast_zero]
  exact max_eq_left (Real.exp_pos 1).le

/-- Negating the exponent tuple leaves `NumberField.bakerCoeffBound` unchanged. -/
@[simp]
theorem bakerCoeffBound_neg {n : ℕ} (b : Fin n → ℤ) :
    bakerCoeffBound (-b) = bakerCoeffBound b := by
  simp [bakerCoeffBound_def]

/-- `NumberField.bakerCoeffBound b` is bounded below by `Real.exp 1`. -/
theorem exp_one_le_bakerCoeffBound {n : ℕ} (b : Fin n → ℤ) :
    Real.exp 1 ≤ bakerCoeffBound b :=
  le_max_left _ _

/-- Strict positivity of `NumberField.bakerCoeffBound`. -/
theorem bakerCoeffBound_pos {n : ℕ} (b : Fin n → ℤ) :
    0 < bakerCoeffBound b :=
  (Real.exp_pos 1).trans_le (exp_one_le_bakerCoeffBound b)

/-- The natural logarithm of `NumberField.bakerCoeffBound b` is at least `1`. -/
theorem one_le_log_bakerCoeffBound {n : ℕ} (b : Fin n → ℤ) :
    1 ≤ Real.log (bakerCoeffBound b) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (exp_one_le_bakerCoeffBound b)

/-- Every entry magnitude `|(b i)|` is bounded above by `NumberField.bakerCoeffBound b`. -/
theorem natAbs_le_bakerCoeffBound {n : ℕ} (b : Fin n → ℤ) (i : Fin n) :
    ((b i).natAbs : ℝ) ≤ bakerCoeffBound b := by
  refine le_trans ?_ (le_max_right _ _)
  exact_mod_cast Finset.le_sup (f := fun j ↦ (b j).natAbs) (Finset.mem_univ i)

/-- Upper bound `bakerCoeffBound b ≤ exp 1 * max 1 (sup_i |b i|)`. -/
theorem bakerCoeffBound_le_exp_one_mul_max_one {n : ℕ} (b : Fin n → ℤ) :
    bakerCoeffBound b ≤
      Real.exp 1 * max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) := by
  rw [bakerCoeffBound_def]
  set S : ℝ := ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ)
  have h1 : (1 : ℝ) ≤ max 1 S := le_max_left _ _
  have hS : S ≤ max 1 S := le_max_right _ _
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine max_le ?_ ?_
  · exact le_mul_of_one_le_right (Real.exp_pos 1).le h1
  · exact hS.trans (le_mul_of_one_le_left (zero_le_one.trans h1) he)

/-- Linear form in principal complex logarithms $\Lambda = \sum_{i} b_i \log(\sigma \alpha_i)$. -/
noncomputable def linearFormLog {K : Type*} [Field K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ) : ℂ :=
  ∑ i, (b i : ℂ) * Complex.log (σ (α i))

/-- Defining formula for `NumberField.linearFormLog`. -/
theorem linearFormLog_def {K : Type*} [Field K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ) :
    linearFormLog σ α b = ∑ i, (b i : ℂ) * Complex.log (σ (α i)) :=
  (rfl)

/-- For the zero exponent tuple, `NumberField.linearFormLog σ α 0` vanishes. -/
@[simp]
theorem linearFormLog_zero_right {K : Type*} [Field K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) :
    linearFormLog σ α 0 = 0 := by
  simp [linearFormLog_def]

/-- When all base arguments equal `1`, `NumberField.linearFormLog σ 1 b` vanishes. -/
@[simp]
theorem linearFormLog_one_left {K : Type*} [Field K]
    (σ : K →+* ℂ) {n : ℕ} (b : Fin n → ℤ) :
    linearFormLog σ 1 b = 0 := by
  simp [linearFormLog_def]

/-- Negating the exponent tuple negates `NumberField.linearFormLog`. -/
@[simp]
theorem linearFormLog_neg_right {K : Type*} [Field K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ) :
    linearFormLog σ α (-b) = -linearFormLog σ α b := by
  simp [linearFormLog_def, Finset.sum_neg_distrib]

/-- `NumberField.linearFormLog` is additive in the integer exponent tuple `b`. -/
@[simp]
theorem linearFormLog_add_right {K : Type*} [Field K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) (b c : Fin n → ℤ) :
    linearFormLog σ α (b + c) = linearFormLog σ α b + linearFormLog σ α c := by
  simp [linearFormLog_def, add_mul, Finset.sum_add_distrib]

/-- `NumberField.linearFormLog` is subtractive in the integer exponent tuple `b`. -/
@[simp]
theorem linearFormLog_sub_right {K : Type*} [Field K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) (b c : Fin n → ℤ) :
    linearFormLog σ α (b - c) = linearFormLog σ α b - linearFormLog σ α c := by
  simp [linearFormLog_def, sub_mul, Finset.sum_sub_distrib]

/-- The complex exponential of `linearFormLog σ α b` equals the multiplicative product
$\prod_i \sigma(\alpha_i)^{b_i}$ when every $\alpha_i$ is nonzero. -/
theorem exp_linearFormLog {K : Type*} [Field K]
    (σ : K →+* ℂ) {n : ℕ} {α : Fin n → K} (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ) :
    Complex.exp (linearFormLog σ α b) = ∏ i, σ (α i) ^ b i := by
  rw [linearFormLog_def, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.exp_intCast_mul, Complex.exp_log ((map_ne_zero σ).mpr (hα i))]

/-- The Baker–Wüstholz multiplicative-form exponent constant associated to an embedding `σ` and a
tuple `α : Fin n → K`, incorporating the auxiliary `-1` factor used to adjust the imaginary part
of $\sum_i b_i \log(\sigma \alpha_i)$ to $(-\pi, \pi]$. -/
noncomputable def bakerWustholzMultConst {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) : ℝ :=
  1 + bakerWustholzConst (n + 1) (Module.finrank ℚ K) *
    (bakerModifiedHeight σ (-1) * ∏ i, bakerModifiedHeight σ (α i)) *
    (Real.log (n + 1 : ℝ) + 1)

/-- Defining formula for `NumberField.bakerWustholzMultConst`. -/
theorem bakerWustholzMultConst_def {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) :
    bakerWustholzMultConst σ α =
      1 + bakerWustholzConst (n + 1) (Module.finrank ℚ K) *
        (bakerModifiedHeight σ (-1) * ∏ i, bakerModifiedHeight σ (α i)) *
        (Real.log (n + 1 : ℝ) + 1) :=
  (rfl)

/-- `NumberField.bakerWustholzMultConst` is at least `1`. -/
theorem one_le_bakerWustholzMultConst {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) :
    1 ≤ bakerWustholzMultConst σ α := by
  rw [bakerWustholzMultConst_def]
  have hC : 0 ≤ bakerWustholzConst (n + 1) (Module.finrank ℚ K) := bakerWustholzConst_nonneg _ _
  have hH : 0 ≤ bakerModifiedHeight σ (-1) * ∏ i, bakerModifiedHeight σ (α i) :=
    mul_nonneg (bakerModifiedHeight_nonneg _ _)
      (Finset.prod_nonneg fun i _ ↦ bakerModifiedHeight_nonneg _ _)
  have hL : 0 ≤ Real.log (n + 1 : ℝ) + 1 := by
    have : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg (by norm_cast; omega)
    linarith
  linarith [mul_nonneg (mul_nonneg hC hH) hL]

/-- Strict positivity of `NumberField.bakerWustholzMultConst`. -/
theorem bakerWustholzMultConst_pos {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) :
    0 < bakerWustholzMultConst σ α :=
  zero_lt_one.trans_le (one_le_bakerWustholzMultConst σ α)

/-- Uniform Baker–Wüstholz multiplicative constant over all complex embeddings $\sigma : K \to
\mathbb{C}$, coefficients $\gamma \in \{\alpha, \beta\}$, and roots of unity $\zeta \in \mu(K)$
for the unit equation $\alpha x + \beta y = 1$ with respect to a family of units `u`. -/
noncomputable def unitEquationBakerConst {K : Type*} [Field K] [NumberField K]
    (u : Fin (Units.rank K) → (𝓞 K)ˣ) (α β : K) : ℝ :=
  ⨆ p : (K →+* ℂ) × Bool × Units.torsion K,
    bakerWustholzMultConst p.1
      (Fin.cons (cond p.2.1 α β * ((p.2.2 : (𝓞 K)ˣ) : K)) (fun j ↦ (u j : K)))

/-- Defining formula for `NumberField.unitEquationBakerConst`. -/
theorem unitEquationBakerConst_def {K : Type*} [Field K] [NumberField K]
    (u : Fin (Units.rank K) → (𝓞 K)ˣ) (α β : K) :
    unitEquationBakerConst u α β =
      ⨆ p : (K →+* ℂ) × Bool × Units.torsion K,
        bakerWustholzMultConst p.1
          (Fin.cons (cond p.2.1 α β * ((p.2.2 : (𝓞 K)ˣ) : K)) (fun j ↦ (u j : K))) :=
  (rfl)

private theorem bakerWustholzMultConst_le_unitEquationBakerConst
    {K : Type*} [Field K] [NumberField K]
    (u : Fin (Units.rank K) → (𝓞 K)ˣ) (α β : K)
    (σ : K →+* ℂ) (c : Bool) (ζ : Units.torsion K) :
    bakerWustholzMultConst σ
        (Fin.cons (cond c α β * ((ζ : (𝓞 K)ˣ) : K)) (fun j ↦ (u j : K))) ≤
      unitEquationBakerConst u α β := by
  rw [unitEquationBakerConst_def]
  let f : (K →+* ℂ) × Bool × Units.torsion K → ℝ := fun p ↦
    bakerWustholzMultConst p.1
      (Fin.cons (cond p.2.1 α β * ((p.2.2 : (𝓞 K)ˣ) : K)) (fun j ↦ (u j : K)))
  exact le_ciSup (f := f) (Set.finite_range f).bddAbove (σ, c, ζ)

/-- `NumberField.unitEquationBakerConst` is at least `1`. -/
theorem one_le_unitEquationBakerConst {K : Type*} [Field K] [NumberField K]
    (u : Fin (Units.rank K) → (𝓞 K)ˣ) (α β : K) :
    1 ≤ unitEquationBakerConst u α β := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact (one_le_bakerWustholzMultConst v.embedding _).trans
    (bakerWustholzMultConst_le_unitEquationBakerConst u α β v.embedding true ⟨1, one_mem _⟩)

/-- Nonnegativity of `NumberField.unitEquationBakerConst`. -/
theorem unitEquationBakerConst_nonneg {K : Type*} [Field K] [NumberField K]
    (u : Fin (Units.rank K) → (𝓞 K)ˣ) (α β : K) :
    0 ≤ unitEquationBakerConst u α β :=
  zero_le_one.trans (one_le_unitEquationBakerConst u α β)

/-! ### Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

/-- **Under standard Lean axioms, rank-$1$ Baker–Wüstholz theorem**: for every number field $K$,
complex embedding
$\sigma : K \to \mathbb{C}$, nonzero $\alpha_0 \in K^\times$, and integer $b_0 \in \mathbb{Z}$
with $b_0 \log(\sigma \alpha_0) \ne 0$, the exact Baker–Wüstholz lower bound holds unconditionally
under standard Lean axioms via the fundamental inequality for heights. -/
theorem bakerWustholz_linearForm_log_fin_one
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (α : Fin 1 → K) (hα : ∀ i, α i ≠ 0) (b : Fin 1 → ℤ)
    (hΛ : linearFormLog σ α b ≠ 0) :
    -(bakerWustholzConst 1 (Module.finrank ℚ K) *
        (∏ i, bakerModifiedHeight σ (α i)) *
        Real.log (bakerCoeffBound b)) ≤
      Real.log ‖linearFormLog σ α b‖ := by
  set a : K := α 0
  set m : ℤ := b 0
  set w : ℂ := Complex.log (σ a)
  set d : ℕ := Module.finrank ℚ K
  have hΛ_eq : linearFormLog σ α b = (m : ℂ) * w := by
    simp [linearFormLog_def, a, m, w]
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hΛ
    rw [hΛ_eq, hm0, Int.cast_zero, zero_mul]
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hΛ
    rw [hΛ_eq, hw0, mul_zero]
  have ha_ne1 : a ≠ 1 := by
    intro ha1
    apply hw_ne
    simp [w, ha1]
  have hm_ge : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast this
  have hnorm_ge : ‖w‖ ≤ ‖linearFormLog σ α b‖ := by
    rw [hΛ_eq, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg w) hm_ge
  have hprod_eq : ∏ i, bakerModifiedHeight σ (α i) = bakerModifiedHeight σ a := by
    simp [a]
  rw [hprod_eq]
  have hC_pos : 0 < bakerWustholzConst 1 d :=
    bakerWustholzConst_pos le_rfl (Module.finrank_pos (R := ℚ) (M := K))
  have hH_pos : 0 < bakerModifiedHeight σ a := bakerModifiedHeight_pos σ a
  have hB_ge : 1 ≤ Real.log (bakerCoeffBound b) := one_le_log_bakerCoeffBound b
  rcases le_or_gt 1 ‖w‖ with hw1 | hw1
  · have hlog_nonneg : 0 ≤ Real.log ‖linearFormLog σ α b‖ :=
      Real.log_nonneg (hw1.trans hnorm_ge)
    have hRHS_nonneg :
        0 ≤ bakerWustholzConst 1 d * bakerModifiedHeight σ a * Real.log (bakerCoeffBound b) := by
      positivity
    linarith
  · have hexp_sub : ‖σ (a - 1)‖ ≤ 2 * ‖w‖ := by
      have hexp_w : Complex.exp w = σ a := Complex.exp_log ((map_ne_zero σ).mpr (hα 0))
      rw [map_sub, map_one, ← hexp_w]
      exact Complex.norm_exp_sub_one_le hw1.le
    have hsub_ne : a - 1 ≠ 0 := sub_ne_zero.mpr ha_ne1
    let v : InfinitePlace K := InfinitePlace.mk σ
    have hv_eq : v (a - 1) = ‖σ (a - 1)‖ := rfl
    have hfund : (Height.mulHeight₁ (a - 1))⁻¹ ≤ ‖σ (a - 1)‖ := by
      rw [← hv_eq]
      exact (v.inv_mulHeight₁_le_min_one_apply hsub_ne).trans (min_le_right _ _)
    have hσ_pos : 0 < ‖σ (a - 1)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hsub_ne)
    have hlog_sub : -Height.logHeight₁ (a - 1) ≤ Real.log ‖σ (a - 1)‖ := by
      have h1 := Real.log_le_log (inv_pos.mpr (Height.mulHeight₁_pos (a - 1))) hfund
      rwa [Real.log_inv, ← Height.logHeight₁_eq_log_mulHeight₁] at h1
    have hht_le : Height.logHeight₁ (a - 1) ≤ (d : ℝ) * Real.log 2 + (d : ℝ) * absLogHeight₁ a := by
      have h1 := Height.logHeight₁_sub_le a (1 : K)
      rw [totalWeight_eq_finrank K, Height.logHeight₁_one, add_zero] at h1
      have hda : Height.logHeight₁ a = (d : ℝ) * absLogHeight₁ a := by
        rw [absLogHeight₁_eq_div]
        have hd0 : (Module.finrank ℚ K : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
        change Height.logHeight₁ a = (Module.finrank ℚ K : ℝ) * (Height.logHeight₁ a / _)
        field_simp [hd0]
      linarith
    have hlog_w : Real.log ‖σ (a - 1)‖ - Real.log 2 ≤ Real.log ‖w‖ := by
      have hdiv : ‖σ (a - 1)‖ / 2 ≤ ‖w‖ := by linarith
      have h := Real.log_le_log (by positivity) hdiv
      rwa [Real.log_div hσ_pos.ne' two_ne_zero] at h
    have hlog_Λ :
        -((d : ℝ) * absLogHeight₁ a + ((d : ℝ) + 1) * Real.log 2) ≤
          Real.log ‖linearFormLog σ α b‖ := by
      have hmono : Real.log ‖w‖ ≤ Real.log ‖linearFormLog σ α b‖ :=
        Real.log_le_log (norm_pos_iff.mpr hw_ne) hnorm_ge
      linarith
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2d : Real.log 2 ≤ Real.log (2 * (1 : ℝ) * (d : ℝ)) :=
      Real.log_le_log (by norm_num) (by nlinarith)
    have hC_lower :
        1000 * (d : ℝ) ^ 3 * Real.log 2 ≤ bakerWustholzConst 1 d := by
      rw [bakerWustholzConst_def]
      have h1 : (18 * (Nat.factorial 2 : ℝ) * (1 : ℝ) ^ 2 * (32 * (d : ℝ)) ^ 3) =
          1179648 * (d : ℝ) ^ 3 := by
        norm_num [Nat.factorial]
        ring
      have hcast : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
      rw [hcast, h1]
      nlinarith [pow_pos (zero_lt_one.trans_le hd1) 3]
    have hterm1 : (d : ℝ) * absLogHeight₁ a ≤
        100 * (d : ℝ) ^ 3 * Real.log 2 * bakerModifiedHeight σ a := by
      have hd_le : (d : ℝ) ≤ 100 * (d : ℝ) ^ 3 * Real.log 2 := by
        have hd3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := le_self_pow₀ hd1 (by norm_num)
        nlinarith
      calc (d : ℝ) * absLogHeight₁ a
        _ ≤ (d : ℝ) * bakerModifiedHeight σ a :=
            mul_le_mul_of_nonneg_left (absLogHeight₁_le_bakerModifiedHeight σ a) (by positivity)
        _ ≤ (100 * (d : ℝ) ^ 3 * Real.log 2) * bakerModifiedHeight σ a :=
            mul_le_mul_of_nonneg_right hd_le hH_pos.le
    have hterm2 : ((d : ℝ) + 1) * Real.log 2 ≤
        100 * (d : ℝ) ^ 3 * Real.log 2 * bakerModifiedHeight σ a := by
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hinv : (1 : ℝ) / (d : ℝ) ≤ bakerModifiedHeight σ a :=
        one_div_finrank_le_bakerModifiedHeight σ a
      have h2d : ((d : ℝ) + 1) * Real.log 2 ≤ (100 * (d : ℝ) ^ 3 * Real.log 2) * (1 / (d : ℝ)) := by
        have heq : (100 * (d : ℝ) ^ 3 * Real.log 2) * (1 / (d : ℝ)) =
            100 * (d : ℝ) ^ 2 * Real.log 2 := by
          field_simp [hd0]
        rw [heq]
        have hsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
        have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := le_self_pow₀ hd1 (by norm_num)
        nlinarith
      exact h2d.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    have hcomp :
        (d : ℝ) * absLogHeight₁ a + ((d : ℝ) + 1) * Real.log 2 ≤
          bakerWustholzConst 1 d * bakerModifiedHeight σ a * Real.log (bakerCoeffBound b) := by
      have h1 : (d : ℝ) * absLogHeight₁ a + ((d : ℝ) + 1) * Real.log 2 ≤
          bakerWustholzConst 1 d * bakerModifiedHeight σ a := by
        have : 200 * (d : ℝ) ^ 3 * Real.log 2 * bakerModifiedHeight σ a ≤
            bakerWustholzConst 1 d * bakerModifiedHeight σ a := by
          have h200 : 200 * (d : ℝ) ^ 3 * Real.log 2 ≤ 1000 * (d : ℝ) ^ 3 * Real.log 2 := by
            nlinarith [pow_pos (zero_lt_one.trans_le hd1) 3]
          exact mul_le_mul_of_nonneg_right (h200.trans hC_lower) hH_pos.le
        linarith
      exact h1.trans (le_mul_of_one_le_right (mul_nonneg hC_pos.le hH_pos.le) hB_ge)
    linarith

/-- **Under standard Lean axioms, concrete $n = 2$ Baker–Wüstholz witness**: over $\mathbb{Q}$,
the linear form
$\log 2 - \log 3 = -\log(3/2)$ satisfies the exact Baker–Wüstholz lower bound unconditionally. -/
theorem bakerWustholz_linearForm_log_two_three :
    -(bakerWustholzConst 2 (Module.finrank ℚ ℚ) *
        (∏ i, bakerModifiedHeight (Rat.castHom ℂ) (![(2 : ℚ), 3] i)) *
        Real.log (bakerCoeffBound ![(1 : ℤ), -1])) ≤
      Real.log ‖linearFormLog (Rat.castHom ℂ) ![(2 : ℚ), 3] ![(1 : ℤ), -1]‖ := by
  have hΛ : linearFormLog (Rat.castHom ℂ) ![(2 : ℚ), 3] ![(1 : ℤ), -1] =
      ((-Real.log (3 / 2 : ℝ) : ℝ) : ℂ) := by
    simp only [linearFormLog_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_ofNat, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_ofNat 3,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3),
      Real.log_div (by norm_num) (by norm_num)]
    push_cast
    ring
  rw [hΛ, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have h32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  rw [abs_of_pos h32_pos]
  have hlog32_ge : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have hlog_ge : -2 ≤ Real.log (Real.log (3 / 2 : ℝ)) := by
    have h1 : Real.log (1 / 3 : ℝ) ≤ Real.log (Real.log (3 / 2 : ℝ)) :=
      Real.log_le_log (by norm_num) hlog32_ge
    rw [one_div, Real.log_inv] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    linarith
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hH : ∀ i : Fin 2, 1 ≤ bakerModifiedHeight (Rat.castHom ℂ) (![(2 : ℚ), 3] i) := by
    intro i
    have h := one_div_finrank_le_bakerModifiedHeight (Rat.castHom ℂ) (![(2 : ℚ), 3] i)
    rwa [hfin, Nat.cast_one, div_one] at h
  have hprod_ge : 1 ≤ ∏ i : Fin 2, bakerModifiedHeight (Rat.castHom ℂ) (![(2 : ℚ), 3] i) := by
    rw [Fin.prod_univ_two]
    exact one_le_mul_of_one_le_of_one_le (hH 0) (hH 1)
  have hB_ge : 1 ≤ Real.log (bakerCoeffBound ![(1 : ℤ), -1]) := one_le_log_bakerCoeffBound _
  have hC_ge : 2 ≤ bakerWustholzConst 2 (Module.finrank ℚ ℚ) := by
    rw [hfin, bakerWustholzConst_def]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog4 : (1 / 2 : ℝ) < Real.log 4 :=
      hlog2.trans_le (Real.log_le_log (by norm_num) (by norm_num))
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
    have hcast1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [hcast2, hcast1, hfac]
    have hnum : (18 * 6 * (2 : ℝ) ^ (2 + 1) * (32 * 1) ^ (2 + 2)) = 905969664 := by norm_num
    have hfour : (2 : ℝ) * 2 * 1 = 4 := by norm_num
    rw [hnum, hfour]
    linarith
  have hRHS_ge :
      2 ≤ bakerWustholzConst 2 (Module.finrank ℚ ℚ) *
        (∏ i, bakerModifiedHeight (Rat.castHom ℂ) (![(2 : ℚ), 3] i)) *
        Real.log (bakerCoeffBound ![(1 : ℤ), -1]) := by
    have h1 : 2 ≤ bakerWustholzConst 2 (Module.finrank ℚ ℚ) *
        (∏ i, bakerModifiedHeight (Rat.castHom ℂ) (![(2 : ℚ), 3] i)) :=
      hC_ge.trans (le_mul_of_one_le_right (by linarith) hprod_ge)
    exact h1.trans (le_mul_of_one_le_right (by linarith) hB_ge)
  linarith

/-- **Sharpness (under standard Lean axioms) counterexample (nonvanishing hypothesis $\Lambda \ne
0$)**: the hypothesis
`linearFormLog σ α b ≠ 0` cannot be weakened to `b ≠ 0` and `∀ i, α i ≠ 1`, witnessed over
$\mathbb{Q}$ by $\alpha = (2, 4)$ and $b = (2, -1)$, for which $2 \log 2 - \log 4 = 0$. -/
theorem exists_linearFormLog_eq_zero_of_ne_zero :
    ∃ (α : Fin 2 → ℚ) (b : Fin 2 → ℤ),
      (∀ i, α i ≠ 0) ∧ (∀ i, α i ≠ 1) ∧ b ≠ 0 ∧
        linearFormLog (Rat.castHom ℂ) α b = 0 := by
  refine ⟨![(2 : ℚ), 4], ![(2 : ℤ), -1], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro h0
    have := congrFun h0 0
    norm_num at this
  · simp only [linearFormLog_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_ofNat, Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_ofNat 4,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring

/-- **Sharpness (under standard Lean axioms) counterexample (algebraicity / `NumberField`
hypothesis)**: for the
transcendental pair $(e, e^L)$ with $L = \mathrm{liouvilleNumber}(2)$, no Baker–Wüstholz lower
bound $\log \|\Lambda\| \ge -C \log B(b)$ can hold for any real constant $C$. -/
theorem exists_small_linearForm_log_liouville (C : ℝ) :
    ∃ b : Fin 2 → ℤ,
      (∑ i : Fin 2,
          (b i : ℂ) * Complex.log (![(Real.exp 1 : ℂ), (Real.exp (liouvilleNumber 2) : ℂ)] i)) ≠
        0 ∧
      Real.log ‖∑ i : Fin 2,
          (b i : ℂ) * Complex.log (![(Real.exp 1 : ℂ), (Real.exp (liouvilleNumber 2) : ℂ)] i)‖ <
        -(C * Real.log (bakerCoeffBound b)) := by
  set L : ℝ := liouvilleNumber 2
  have hL : Liouville L := liouville_liouvilleNumber (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (|L| + 1)
  have hK : ∃ K₀ : ℕ, (Real.exp 1 ≤ (2 : ℝ) ^ K₀) ∧ (|L| + 1 ≤ (2 : ℝ) ^ K₀) := by
    refine ⟨max M 2, ?_, ?_⟩
    · have h2 : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ max M 2 :=
        pow_le_pow_right₀ (by norm_num) (le_max_right M 2)
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      linarith
    · have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
      have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ max M 2 :=
        pow_le_pow_right₀ (by norm_num) (le_max_left M 2)
      linarith
  obtain ⟨K₀, hK_exp, hK_L⟩ := hK
  set C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  obtain ⟨N, hN⟩ := exists_nat_gt ((K₀ + 1 : ℝ) * C' + 1)
  obtain ⟨p, q, hq1, hne, hlt⟩ := hL (max N 1)
  have hq2 : (2 : ℤ) ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  let b : Fin 2 → ℤ := ![-p, q]
  have hlog_e : Complex.log (Real.exp 1 : ℂ) = 1 := by
    rw [← Complex.ofReal_log (Real.exp_pos 1).le, Real.log_exp]
    simp
  have hlog_eL : Complex.log (Real.exp L : ℂ) = (L : ℂ) := by
    rw [← Complex.ofReal_log (Real.exp_pos L).le, Real.log_exp]
  have hsum :
      (∑ i : Fin 2,
          (b i : ℂ) * Complex.log (![(Real.exp 1 : ℂ), (Real.exp L : ℂ)] i)) =
        ((q * L - p : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hlog_e, hlog_eL, Int.cast_neg]
    push_cast
    ring
  have hqlp_ne : (q : ℝ) * L - (p : ℝ) ≠ 0 := by
    intro h0
    apply hne
    rw [eq_div_iff hq_pos.ne']
    linarith
  refine ⟨b, ?_, ?_⟩
  · rw [hsum]
    exact Complex.ofReal_ne_zero.mpr hqlp_ne
  · rw [hsum, Complex.norm_real, Real.norm_eq_abs]
    have hN1 : (1 : ℕ) ≤ max N 1 := le_max_right N 1
    have hqpow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ max N 1 := one_le_pow₀ (by linarith)
    have hdist_lt1 : |L - (p : ℝ) / (q : ℝ)| < 1 := by
      have : 1 / (q : ℝ) ^ max N 1 ≤ 1 := div_le_one_of_le₀ hqpow_ge1 (by positivity)
      exact hlt.trans_le this
    have hp_bound : |(p : ℝ)| ≤ (|L| + 1) * (q : ℝ) := by
      have htri : |(p : ℝ) / (q : ℝ)| ≤ |L| + 1 := by
        have h1 : |(p : ℝ) / (q : ℝ)| - |L| ≤ |(p : ℝ) / (q : ℝ) - L| := abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm] at h1
        linarith
      rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at htri
      exact htri
    have hB_le : bakerCoeffBound b ≤ (q : ℝ) ^ (K₀ + 1) := by
      rw [bakerCoeffBound_def]
      have h2q : (2 : ℝ) ^ K₀ ≤ (q : ℝ) ^ K₀ := pow_le_pow_left₀ (by norm_num) hq_ge2 K₀
      refine max_le ?_ ?_
      · calc Real.exp 1 ≤ (2 : ℝ) ^ K₀ := hK_exp
          _ ≤ (q : ℝ) ^ K₀ := h2q
          _ ≤ (q : ℝ) ^ (K₀ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ K₀)
      · have hsup : ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤ (q : ℝ) ^ (K₀ + 1) := by
          have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
          have : Finset.univ.sup (fun i ↦ (b i).natAbs) = max p.natAbs q.natAbs := by
            rw [huniv, Finset.sup_insert, Finset.sup_singleton]
            simp [b]
          rw [this, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
          refine max_le ?_ ?_
          · calc |(p : ℝ)| ≤ (|L| + 1) * (q : ℝ) := hp_bound
              _ ≤ (2 : ℝ) ^ K₀ * (q : ℝ) := mul_le_mul_of_nonneg_right hK_L hq_pos.le
              _ ≤ (q : ℝ) ^ K₀ * (q : ℝ) := mul_le_mul_of_nonneg_right h2q hq_pos.le
              _ = (q : ℝ) ^ (K₀ + 1) := (pow_succ (q : ℝ) K₀).symm
          · rw [abs_of_pos hq_pos]
            calc (q : ℝ) = (q : ℝ) ^ (1 : ℕ) := (pow_one _).symm
              _ ≤ (q : ℝ) ^ (K₀ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        exact hsup
    have hqlp_lt : |(q : ℝ) * L - (p : ℝ)| < 1 / (q : ℝ) ^ (max N 1 - 1) := by
      have hmul := mul_lt_mul_of_pos_left hlt hq_pos
      have hL_eq : (q : ℝ) * |L - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * L - (p : ℝ)| := by
        calc (q : ℝ) * |L - (p : ℝ) / (q : ℝ)|
          _ = |(q : ℝ)| * |L - (p : ℝ) / (q : ℝ)| := by rw [abs_of_pos hq_pos]
          _ = |(q : ℝ) * (L - (p : ℝ) / (q : ℝ))| := (abs_mul _ _).symm
          _ = |(q : ℝ) * L - (p : ℝ)| := by rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne']
      rw [hL_eq] at hmul
      have hpow_eq : (q : ℝ) ^ max N 1 = (q : ℝ) * (q : ℝ) ^ (max N 1 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']
      rw [hpow_eq] at hmul
      have hsimp : (q : ℝ) * (1 / ((q : ℝ) * (q : ℝ) ^ (max N 1 - 1))) =
          1 / (q : ℝ) ^ (max N 1 - 1) := by
        field_simp [hq_pos.ne']
      rwa [hsimp] at hmul
    have hlog_lhs :
        Real.log |(q : ℝ) * L - (p : ℝ)| < -((max N 1 - 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
      have h1 := Real.log_lt_log (abs_pos.mpr hqlp_ne) hqlp_lt
      rw [one_div, Real.log_inv, Real.log_pow] at h1
      linarith
    have hlog_B : Real.log (bakerCoeffBound b) ≤ (K₀ + 1 : ℝ) * Real.log (q : ℝ) := by
      have h1 := Real.log_le_log (bakerCoeffBound_pos b) hB_le
      rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
    have hN_cast : ((K₀ + 1 : ℝ) * C') < ((max N 1 - 1 : ℕ) : ℝ) := by
      have h1 : (N : ℝ) ≤ (max N 1 : ℕ) := by exact_mod_cast le_max_left N 1
      rw [Nat.cast_sub hN1, Nat.cast_one]
      linarith
    have hC_le : C * Real.log (bakerCoeffBound b) ≤ C' * Real.log (bakerCoeffBound b) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0)
        (zero_le_one.trans (one_le_log_bakerCoeffBound b))
    have h1 : C' * Real.log (bakerCoeffBound b) ≤ (K₀ + 1 : ℝ) * C' * Real.log (q : ℝ) := by
      calc C' * Real.log (bakerCoeffBound b)
        _ ≤ C' * ((K₀ + 1 : ℝ) * Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_B hC'_nonneg
        _ = (K₀ + 1 : ℝ) * C' * Real.log (q : ℝ) := by ring
    have h2 :
        (K₀ + 1 : ℝ) * C' * Real.log (q : ℝ) < ((max N 1 - 1 : ℕ) : ℝ) * Real.log (q : ℝ) :=
      mul_lt_mul_of_pos_right hN_cast hlogq_pos
    linarith

/-! ### Baker–Wüstholz Theorem (Corollary of Reduced-Degree Matveev 2000, Corollary 2.3) -/

/-- **Baker–Wüstholz theorem on linear forms in logarithms**: for any number field $K$ of degree
$d = [K : \mathbb{Q}]$, any complex embedding $\sigma : K \to \mathbb{C}$, any $n \ge 1$ nonzero
elements $\alpha_1, \dots, \alpha_n \in K^\times$, and any integer tuple $(b_1, \dots, b_n) \in
\mathbb{Z}^n$ whose principal-value logarithmic linear form $\Lambda = \sum_{i=1}^n b_i
\log(\sigma \alpha_i)$ is nonzero,
\[
  \log \|\Lambda\| \ge -C(n, d) \Bigl(\prod_{i=1}^n h'(\alpha_i)\Bigr) \log B(b),
\]
where $C(n, d) = 18(n+1)!\, n^{n+1} (32d)^{n+2} \log(2nd)$, $h'(\alpha_i) = \max(h(\alpha_i),
\|\log(\sigma \alpha_i)\|/d, 1/d)$, and $B(b) = \max(e, \max_i |b_i|)$.

Deduced as a `@[megatheorem_corollary]` from Matveev's reduced-degree theorem
`PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev 2000, Corollary 2.3) via
`PaperLib.NumberField.matveev_bakerWustholzShape_linearForm_log` for $n \ge 2$ and
`bakerWustholz_linearForm_log_fin_one` for $n = 1$.

Reference: Alan Baker and Gisbert Wüstholz (1993), *Logarithmic forms and group varieties*,
J. Reine Angew. Math. 442, 19–62, Theorem (p. 20). -/
@[megatheorem_corollary]
theorem bakerWustholz_linearForm_log
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (hΛ : linearFormLog σ α b ≠ 0) :
    -(bakerWustholzConst n (Module.finrank ℚ K) *
        (∏ i, bakerModifiedHeight σ (α i)) *
        Real.log (bakerCoeffBound b)) ≤
      Real.log ‖linearFormLog σ α b‖ := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact bakerWustholz_linearForm_log_fin_one σ α hα b hΛ
  set D : ℝ := (Module.finrank ℚ K : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr Module.finrank_pos
  have hB : ∀ i, |(b i : ℝ)| ≤ bakerCoeffBound b := fun i ↦ by
    have hsup : ((b i).natAbs : ℝ) ≤ ((Finset.univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun j ↦ (b j).natAbs) (Finset.mem_univ i)
    rw [Nat.cast_natAbs, Int.cast_abs] at hsup
    exact hsup.trans (le_max_right _ _)
  have hA : ∀ i, max (D * absLogHeight₁ (α i)) (max ‖Complex.log (σ (α i))‖ 1) ≤
      D * bakerModifiedHeight σ (α i) := fun i ↦ by
    rw [bakerModifiedHeight_def]
    refine max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hD_pos.le) (max_le ?_ ?_)
    · calc ‖Complex.log (σ (α i))‖ = D * (‖Complex.log (σ (α i))‖ / D) :=
              (mul_div_cancel₀ _ hD_pos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hD_pos.le
    · calc (1 : ℝ) = D * (1 / D) := (mul_div_cancel₀ _ hD_pos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hD_pos.le
  have hmat := PaperLib.NumberField.matveev_bakerWustholzShape_linearForm_log σ
    (Nat.succ_le_of_lt hn2) α hα b hΛ (bakerCoeffBound b) (le_max_left _ _) hB
    (fun i ↦ D * bakerModifiedHeight σ (α i)) hA
  have hbw_eq : bakerWustholzConst n (Module.finrank ℚ K) *
        (∏ i, bakerModifiedHeight σ (α i)) * Real.log (bakerCoeffBound b) =
      18 * (Nat.factorial (n + 1) : ℝ) * (n : ℝ) ^ (n + 1) * 32 ^ (n + 2) *
        D ^ 2 * Real.log (2 * (n : ℝ) * D) *
        (∏ i, (D * bakerModifiedHeight σ (α i))) * Real.log (bakerCoeffBound b) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      bakerWustholzConst_def, mul_pow, pow_add D n 2]; ring
  rw [hbw_eq]
  exact hmat

/-! ### Exponential, Power-Law, and Multiplicative Corollaries -/

/-- Exponential form of the Baker–Wüstholz lower bound on `‖linearFormLog σ α b‖`. -/
@[megatheorem_corollary]
theorem exp_neg_bakerWustholz_le_norm_linearFormLog
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (hΛ : linearFormLog σ α b ≠ 0) :
    Real.exp (-(bakerWustholzConst n (Module.finrank ℚ K) *
        (∏ i, bakerModifiedHeight σ (α i)) *
        Real.log (bakerCoeffBound b))) ≤
      ‖linearFormLog σ α b‖ := by
  rw [← Real.exp_log (norm_pos_iff.mpr hΛ)]
  exact Real.exp_le_exp.mpr (bakerWustholz_linearForm_log σ hn α hα b hΛ)

/-- Power-law form of the Baker–Wüstholz lower bound:
$B(b)^{-C(n, d) \prod_i h'(\alpha_i)} \le \|\Lambda\|$. -/
@[megatheorem_corollary]
theorem bakerCoeffBound_rpow_neg_le_norm_linearFormLog
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (hΛ : linearFormLog σ α b ≠ 0) :
    bakerCoeffBound b ^ (-(bakerWustholzConst n (Module.finrank ℚ K) *
        ∏ i, bakerModifiedHeight σ (α i))) ≤
      ‖linearFormLog σ α b‖ := by
  rw [Real.rpow_def_of_pos (bakerCoeffBound_pos b)]
  have hmul :
      Real.log (bakerCoeffBound b) *
          -(bakerWustholzConst n (Module.finrank ℚ K) * ∏ i, bakerModifiedHeight σ (α i)) =
        -(bakerWustholzConst n (Module.finrank ℚ K) * (∏ i, bakerModifiedHeight σ (α i)) *
          Real.log (bakerCoeffBound b)) := by
    ring
  rw [hmul]
  exact exp_neg_bakerWustholz_le_norm_linearFormLog σ hn α hα b hΛ

private lemma log_bakerCoeffBound_cons_two_mul_le
    {K : Type*} [Field K] (σ : K →+* ℂ)
    {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ) {P : ℂ} {k : ℤ}
    (hk : Complex.log P = linearFormLog σ α b + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) :
    Real.log (bakerCoeffBound (Fin.cons (2 * k) b)) ≤
      (Real.log (n + 1 : ℝ) + 1) *
        Real.log (Real.exp 1 * max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ)) := by
  set S : ℕ := Finset.univ.sup fun i ↦ (b i).natAbs
  set M : ℝ := max 1 (S : ℝ)
  set Λ₀ : ℂ := linearFormLog σ α b
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hEM_ge_e : Real.exp 1 ≤ Real.exp 1 * M := le_mul_of_one_le_right (Real.exp_pos 1).le hM_ge1
  have hEM_pos : 0 < Real.exp 1 * M := (Real.exp_pos 1).trans_le hEM_ge_e
  have hlogEM_ge1 : 1 ≤ Real.log (Real.exp 1 * M) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * M) := Real.log_le_log (Real.exp_pos 1) hEM_ge_e
  have him_eq : (Complex.log P).im = Λ₀.im + (2 * k : ℝ) * Real.pi := by
    have h := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat] at h
    linarith
  have hlogP_im : |(Complex.log P).im| ≤ Real.pi := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi P
  have hΛ₀_im : |Λ₀.im| ≤ (n : ℝ) * (S : ℝ) * Real.pi := by
    have him_sum : Λ₀.im = ∑ i : Fin n, (b i : ℝ) * (Complex.log (σ (α i))).im := by
      simp [Λ₀, linearFormLog_def, Complex.im_sum]
    rw [him_sum]
    calc |∑ i : Fin n, (b i : ℝ) * (Complex.log (σ (α i))).im|
      _ ≤ ∑ i : Fin n, |(b i : ℝ) * (Complex.log (σ (α i))).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (S : ℝ) * Real.pi := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, Complex.log_im]
          have hbi : |(b i : ℝ)| ≤ (S : ℝ) := by
            rw [← Int.cast_abs, ← Nat.cast_natAbs]
            exact_mod_cast Finset.le_sup (f := fun j ↦ (b j).natAbs) (Finset.mem_univ i)
          exact mul_le_mul hbi (Complex.abs_arg_le_pi _) (abs_nonneg _) (Nat.cast_nonneg S)
      _ = (n : ℝ) * (S : ℝ) * Real.pi := by simp [mul_assoc]
  have h2k_bound : |(2 * k : ℝ)| ≤ ((n : ℝ) + 1) * M := by
    have h1 : |(2 * k : ℝ)| * Real.pi ≤ (1 + (n : ℝ) * (S : ℝ)) * Real.pi := by
      have hdiff : (2 * k : ℝ) * Real.pi = (Complex.log P).im - Λ₀.im := by linarith
      calc |(2 * k : ℝ)| * Real.pi
        _ = |(2 * k : ℝ)| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
        _ = |(2 * k : ℝ) * Real.pi| := (abs_mul _ _).symm
        _ = |(Complex.log P).im - Λ₀.im| := by rw [hdiff]
        _ ≤ |(Complex.log P).im| + |Λ₀.im| := abs_sub _ _
        _ ≤ Real.pi + (n : ℝ) * (S : ℝ) * Real.pi := add_le_add hlogP_im hΛ₀_im
        _ = (1 + (n : ℝ) * (S : ℝ)) * Real.pi := by ring
    have h2 : |(2 * k : ℝ)| ≤ 1 + (n : ℝ) * (S : ℝ) := le_of_mul_le_mul_right h1 Real.pi_pos
    have hS_le : (S : ℝ) ≤ M := le_max_right _ _
    nlinarith
  have hB'_le : bakerCoeffBound (Fin.cons (2 * k) b) ≤ ((n : ℝ) + 1) * (Real.exp 1 * M) := by
    rw [bakerCoeffBound_def]
    have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine max_le (hEM_ge_e.trans (le_mul_of_one_le_left hEM_pos.le hn1_ge1)) ?_
    have hfin : ∀ i : Fin (n + 1),
        (((Fin.cons (2 * k) b : Fin (n + 1) → ℤ) i).natAbs : ℝ) ≤ ((n : ℝ) + 1) * M := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_ofNat]
        exact h2k_bound
      · intro j
        simp only [Fin.cons_succ]
        have hj : ((b j).natAbs : ℝ) ≤ (S : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun l ↦ (b l).natAbs) (Finset.mem_univ j)
        exact hj.trans ((le_max_right 1 (S : ℝ)).trans
          (le_mul_of_one_le_left (zero_le_one.trans hM_ge1) hn1_ge1))
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i : Fin (n + 1) ↦ ((Fin.cons (2 * k) b : Fin (n + 1) → ℤ) i).natAbs)
    have hsup_le :
        ((Finset.univ.sup fun i : Fin (n + 1) ↦
            ((Fin.cons (2 * k) b : Fin (n + 1) → ℤ) i).natAbs : ℕ) : ℝ) ≤
          ((n : ℝ) + 1) * M := by
      rw [hi₀]
      exact hfin i₀
    calc ((Finset.univ.sup fun i : Fin (n + 1) ↦
            ((Fin.cons (2 * k) b : Fin (n + 1) → ℤ) i).natAbs : ℕ) : ℝ)
      _ ≤ ((n : ℝ) + 1) * M := hsup_le
      _ ≤ ((n : ℝ) + 1) * (Real.exp 1 * M) := by
          gcongr
          exact le_mul_of_one_le_left (zero_le_one.trans hM_ge1) (Real.one_le_exp zero_le_one)
  have h1 := Real.log_le_log (bakerCoeffBound_pos _) hB'_le
  rw [Real.log_mul (by positivity) hEM_pos.ne'] at h1
  have hlogn : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg (by norm_cast; omega)
  nlinarith

/-- **Multiplicative Baker–Wüstholz lower bound**: for any nonzero $\alpha_1, \dots, \alpha_n \in
K^\times$ and integers $b_1, \dots, b_n \in \mathbb{Z}$ with $\prod_i \sigma(\alpha_i)^{b_i} \ne 1$,
\[
  \bigl(e \cdot \max(1, \max_i |b_i|)\bigr)^{-C_{\mathrm{mult}}(\sigma, \alpha)}
    \le \Bigl\|\prod_{i=1}^n \sigma(\alpha_i)^{b_i} - 1\Bigr\|.
\] -/
@[megatheorem_corollary]
theorem bakerWustholz_norm_prod_zpow_sub_one
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {n : ℕ} (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (hprod : (∏ i, σ (α i) ^ b i) ≠ 1) :
    (Real.exp 1 * max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ)) ^
        (-bakerWustholzMultConst σ α) ≤
      ‖(∏ i, σ (α i) ^ b i) - 1‖ := by
  set P : ℂ := ∏ i, σ (α i) ^ b i
  set S : ℕ := Finset.univ.sup fun i ↦ (b i).natAbs
  set M : ℝ := max 1 (S : ℝ)
  set C : ℝ := bakerWustholzMultConst σ α
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hEM_ge_e : Real.exp 1 ≤ Real.exp 1 * M := le_mul_of_one_le_right (Real.exp_pos 1).le hM_ge1
  have hEM_pos : 0 < Real.exp 1 * M := (Real.exp_pos 1).trans_le hEM_ge_e
  have hlogEM_ge1 : 1 ≤ Real.log (Real.exp 1 * M) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * M) := Real.log_le_log (Real.exp_pos 1) hEM_ge_e
  have hC_ge1 : 1 ≤ C := one_le_bakerWustholzMultConst σ α
  rcases lt_or_ge (1 / 2 : ℝ) ‖P - 1‖ with hbig | hsmall
  · have h1 : (Real.exp 1 * M) ^ (-C) ≤ (Real.exp 1) ^ (-C) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos 1) hEM_ge_e (by linarith)
    have h2 : (Real.exp 1) ^ (-C) ≤ (Real.exp 1) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one) (by linarith)
    have h3 : (Real.exp 1) ^ (-1 : ℝ) < 1 / 2 := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_lt_inv₀ (Real.exp_pos 1) two_pos |>.mpr (by linarith [Real.exp_one_gt_d9])
    linarith
  · have hP_ne0 : P ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ ((map_ne_zero σ).mpr (hα i))
    have hlogP_le : ‖Complex.log P‖ ≤ (3 / 2 : ℝ) * ‖P - 1‖ := by
      have h := Complex.norm_log_one_add_half_le_self hsmall
      rwa [add_sub_cancel] at h
    have hlogP_ne0 : Complex.log P ≠ 0 := by
      intro h0
      apply hprod
      rw [← Complex.exp_log hP_ne0, h0, Complex.exp_zero]
    have hexp_eq : Complex.exp (Complex.log P) = Complex.exp (linearFormLog σ α b) := by
      rw [Complex.exp_log hP_ne0, exp_linearFormLog σ hα b]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    let α' : Fin (n + 1) → K := Fin.cons (-1 : K) α
    let b' : Fin (n + 1) → ℤ := Fin.cons (2 * k) b
    have hα' : ∀ i, α' i ≠ 0 := Fin.cases (neg_ne_zero.mpr one_ne_zero) hα
    have hΛ'_eq : linearFormLog σ α' b' = Complex.log P := by
      rw [linearFormLog_def, Fin.sum_univ_succ]
      simp only [α', b', Fin.cons_zero, Fin.cons_succ, map_neg, map_one, Complex.log_neg_one]
      have hsum_eq : ∑ i : Fin n, (b i : ℂ) * Complex.log (σ (α i)) = linearFormLog σ α b := rfl
      rw [hsum_eq, hk]
      push_cast
      ring
    have hBW := bakerWustholz_linearForm_log σ (Nat.succ_pos n) α' hα' b' (hΛ'_eq ▸ hlogP_ne0)
    rw [hΛ'_eq, Fin.prod_univ_succ] at hBW
    simp only [α', Fin.cons_zero, Fin.cons_succ] at hBW
    have hlogB' : Real.log (bakerCoeffBound b') ≤
        (Real.log (n + 1 : ℝ) + 1) * Real.log (Real.exp 1 * M) :=
      log_bakerCoeffBound_cons_two_mul_le σ α b hk
    have hPsub_pos : 0 < ‖P - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hprod)
    have hlog_Psub : Real.log (2 / 3 : ℝ) + Real.log ‖Complex.log P‖ ≤ Real.log ‖P - 1‖ := by
      have hmul : (2 / 3 : ℝ) * ‖Complex.log P‖ ≤ ‖P - 1‖ := by linarith
      have h1 := Real.log_le_log (mul_pos (by norm_num) (norm_pos_iff.mpr hlogP_ne0)) hmul
      rwa [Real.log_mul (by norm_num) (norm_pos_iff.mpr hlogP_ne0).ne'] at h1
    have hlog23 : -1 ≤ Real.log (2 / 3 : ℝ) := by
      rw [← Real.log_exp (-1)]
      apply Real.log_le_log (Real.exp_pos _)
      rw [Real.exp_neg]
      have : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) this
      norm_num at this
      exact this
    have hC1_nonneg :
        0 ≤ bakerWustholzConst (n + 1) (Module.finrank ℚ K) *
          (bakerModifiedHeight σ (-1) * ∏ i, bakerModifiedHeight σ (α i)) :=
      mul_nonneg (bakerWustholzConst_nonneg _ _)
        (mul_nonneg (bakerModifiedHeight_nonneg _ _)
          (Finset.prod_nonneg fun i _ ↦ bakerModifiedHeight_nonneg _ _))
    have hlog_final : -C * Real.log (Real.exp 1 * M) ≤ Real.log ‖P - 1‖ := by
      have hstep := mul_le_mul_of_nonneg_left hlogB' hC1_nonneg
      simp only [C, bakerWustholzMultConst_def]
      linarith
    rw [Real.rpow_def_of_pos hEM_pos, ← Real.exp_log hPsub_pos]
    apply Real.exp_le_exp.mpr
    linarith

end NumberField

/-! ### Real Positive Algebraic Logarithms -/

namespace Real

/-- **Real Baker–Wüstholz lower bound**: for a real embedding $\sigma : K \to \mathbb{R}$ of a
number field $K$, $n \ge 1$ elements $\alpha_i \in K$ positive at $\sigma$
($\sigma(\alpha_i) > 0$), and integers $b_i \in \mathbb{Z}$ with
$\sum_i b_i \log(\sigma \alpha_i) \ne 0$, the exact Baker–Wüstholz lower bound holds for
$\log \bigl|\sum_i b_i \log(\sigma \alpha_i)\bigr|$. -/
@[megatheorem_corollary]
theorem bakerWustholz_linearForm_log
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → K) (hα : ∀ i, 0 < σ (α i)) (b : Fin n → ℤ)
    (hΛ : (∑ i, (b i : ℝ) * Real.log (σ (α i))) ≠ 0) :
    -(NumberField.bakerWustholzConst n (Module.finrank ℚ K) *
        (∏ i, NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σ) (α i)) *
        Real.log (NumberField.bakerCoeffBound b)) ≤
      Real.log |∑ i, (b i : ℝ) * Real.log (σ (α i))| := by
  have hα_ne : ∀ i, α i ≠ 0 := fun i h0 ↦ (hα i).ne' (by rw [h0, map_zero])
  have hΛ_eq :
      NumberField.linearFormLog (Complex.ofRealHom.comp σ) α b =
        ((∑ i, (b i : ℝ) * Real.log (σ (α i)) : ℝ) : ℂ) := by
    rw [NumberField.linearFormLog_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_log (hα i).le]
  have hΛC_ne : NumberField.linearFormLog (Complex.ofRealHom.comp σ) α b ≠ 0 := by
    rw [hΛ_eq]
    exact Complex.ofReal_ne_zero.mpr hΛ
  have hBW := NumberField.bakerWustholz_linearForm_log
    (Complex.ofRealHom.comp σ) hn α hα_ne b hΛC_ne
  rwa [hΛ_eq, Complex.norm_real, Real.norm_eq_abs] at hBW

end Real

/-! ### Effective Baker–Wüstholz Unit-Equation Bounds and Finiteness -/

namespace NumberField.Units

/-- The operator norm of the coordinate map from the logarithmic space of a number field $K$ to
$\mathbb{R}^{r}$ with respect to the basis `basisOfIsMaxRank hu` associated to a maximal-rank
family of units `u`. -/
noncomputable def unitLogCoordNorm {K : Type*} [Field K] [NumberField K]
    {u : Fin (rank K) → (𝓞 K)ˣ} (hu : IsMaxRank u) : ℝ := by
  classical
  exact ‖((basisOfIsMaxRank hu).equivFunL :
    dirichletUnitTheorem.logSpace K →L[ℝ] Fin (rank K) → ℝ)‖

/-- Explicit defining formula for `NumberField.Units.unitLogCoordNorm` with respect to any
`DecidableEq (InfinitePlace K)` instance. -/
theorem unitLogCoordNorm_def {K : Type*} [Field K] [NumberField K]
    [DecidableEq (InfinitePlace K)] {u : Fin (rank K) → (𝓞 K)ˣ} (hu : IsMaxRank u) :
    unitLogCoordNorm hu =
      ‖((basisOfIsMaxRank hu).equivFunL :
        dirichletUnitTheorem.logSpace K →L[ℝ] Fin (rank K) → ℝ)‖ := by
  dsimp only [unitLogCoordNorm]
  congr!

/-- The coordinate-map operator norm `unitLogCoordNorm hu` is nonnegative. -/
theorem unitLogCoordNorm_nonneg {K : Type*} [Field K] [NumberField K]
    {u : Fin (rank K) → (𝓞 K)ˣ} (hu : IsMaxRank u) :
    0 ≤ unitLogCoordNorm hu := by
  classical
  exact norm_nonneg _

/-- Operator-norm application bound: for every vector `v` in `logSpace K`, its coordinate vector
with respect to `basisOfIsMaxRank hu` has norm at most `unitLogCoordNorm hu * ‖v‖`. -/
theorem norm_basisOfIsMaxRank_equivFun_le {K : Type*} [Field K] [NumberField K]
    [DecidableEq (InfinitePlace K)] {u : Fin (rank K) → (𝓞 K)ˣ} (hu : IsMaxRank u)
    (v : dirichletUnitTheorem.logSpace K) :
    ‖(basisOfIsMaxRank hu).equivFun v‖ ≤ unitLogCoordNorm hu * ‖v‖ := by
  rw [unitLogCoordNorm_def hu]
  exact ((basisOfIsMaxRank hu).equivFunL :
    dirichletUnitTheorem.logSpace K →L[ℝ] Fin (rank K) → ℝ).le_opNorm v

/-- Upper-bound characterization of `unitLogCoordNorm hu`: if `0 ≤ C` and
`‖(basisOfIsMaxRank hu).equivFun v‖ ≤ C * ‖v‖` for every `v` in `logSpace K`, then
`unitLogCoordNorm hu ≤ C`. -/
theorem unitLogCoordNorm_le_of_forall {K : Type*} [Field K] [NumberField K]
    [DecidableEq (InfinitePlace K)] {u : Fin (rank K) → (𝓞 K)ˣ} (hu : IsMaxRank u)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : dirichletUnitTheorem.logSpace K, ‖(basisOfIsMaxRank hu).equivFun v‖ ≤ C * ‖v‖) :
    unitLogCoordNorm hu ≤ C := by
  rw [unitLogCoordNorm_def hu]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

/-- **Effective Baker–Wüstholz exponent bound for the number-field unit equation**: given any
maximal-rank family of units `u : Fin (rank K) → (𝓞 K)ˣ` and nonzero $\alpha, \beta \in K^\times$,
every solution $x = \zeta_x \prod_j u_j^{e_j}$, $y = \zeta_y \prod_j u_j^{f_j}$ of
$\alpha x + \beta y = 1$ in $(\mathcal{O}_K)^\times$ satisfies the unconditional explicit exponent
bound obtained by plugging Baker–Wüstholz into
`TauCeti.NumberField.Units.max_abs_le_of_mul_add_mul_eq_one`. -/
@[megatheorem_corollary]
theorem bakerWustholz_max_abs_le_of_mul_add_mul_eq_one
    {K : Type*} [Field K] [NumberField K]
    {u : Fin (rank K) → (𝓞 K)ˣ} (hu : IsMaxRank u)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    {x y ζx ζy : (𝓞 K)ˣ} (hxy : α * (x : K) + β * (y : K) = 1)
    (hζx : ζx ∈ torsion K) (hζy : ζy ∈ torsion K)
    {ex ey : Fin (rank K) → ℤ} (hx : x = ζx * ∏ j, u j ^ ex j)
    (hy : y = ζy * ∏ j, u j ^ ey j) (j : Fin (rank K)) :
    let C : ℝ := NumberField.unitEquationBakerConst u α β
    let κ : ℝ := 2 * (Module.finrank ℚ K - 1) * unitLogCoordNorm hu
    let A : ℝ := κ * (Module.finrank ℚ K - 1) *
      (Real.log (max (house α) (house β)) + C)
    let B₀ : ℝ := κ * (Module.finrank ℚ K - 1) * C
    max |(ex j : ℝ)| |(ey j : ℝ)| ≤
      max 1 (2 * A + 2 * B₀ * (Real.log (2 * B₀) - 1)) := by
  classical
  refine TauCeti.NumberField.Units.max_abs_le_of_mul_add_mul_eq_one hu hα hβ
    (NumberField.unitEquationBakerConst_nonneg u α β) ?_ hxy hζx hζy hx hy j
  intro σ γ hγ ζ hζ e hne
  let a : Fin (rank K + 1) → K := Fin.cons (γ * (ζ : K)) (fun i ↦ (u i : K))
  let b : Fin (rank K + 1) → ℤ := Fin.cons (1 : ℤ) e
  have hγ_cases : γ = α ∨ γ = β := by simpa using hγ
  have hγ_ne : γ ≠ 0 := by
    rcases hγ_cases with hγα | hγβ
    · exact hγα ▸ hα
    · exact hγβ ▸ hβ
  have ha_ne : ∀ i, a i ≠ 0 :=
    Fin.cases (mul_ne_zero hγ_ne (coe_ne_zero ζ)) (fun i ↦ coe_ne_zero (u i))
  have hprod_eq : (∏ i, σ (a i) ^ b i) = σ (γ * (ζ : K) * ∏ i, (u i : K) ^ e i) := by
    rw [Fin.prod_univ_succ]
    simp only [a, b, Fin.cons_zero, Fin.cons_succ, zpow_one, map_mul, map_prod, map_zpow₀]
  have hprod_ne : (∏ i, σ (a i) ^ b i) ≠ 1 := hprod_eq.symm ▸ hne
  have hsup_eq :
      max 1 ((Finset.univ.sup fun i : Fin (rank K + 1) ↦ (b i).natAbs : ℕ) : ℝ) =
        max 1 ((Finset.univ.sup fun i : Fin (rank K) ↦ (e i).natAbs : ℕ) : ℝ) := by
    have hsup_nat : (Finset.univ.sup fun i : Fin (rank K + 1) ↦ (b i).natAbs) =
        max 1 (Finset.univ.sup fun i : Fin (rank K) ↦ (e i).natAbs) := by
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
      rfl
    rw [hsup_nat, Nat.cast_max, Nat.cast_one, ← max_assoc, max_self]
  have hC_le :
      NumberField.bakerWustholzMultConst σ a ≤ NumberField.unitEquationBakerConst u α β := by
    rcases hγ_cases with hγα | hγβ
    · simpa only [a, hγα, Bool.cond_true] using
        NumberField.bakerWustholzMultConst_le_unitEquationBakerConst u α β σ true ⟨ζ, hζ⟩
    · simpa only [a, hγβ, Bool.cond_false] using
        NumberField.bakerWustholzMultConst_le_unitEquationBakerConst u α β σ false ⟨ζ, hζ⟩
  have hBW := NumberField.bakerWustholz_norm_prod_zpow_sub_one σ a ha_ne b hprod_ne
  rw [hprod_eq, hsup_eq] at hBW
  have hbase : (1 : ℝ) ≤
      Real.exp 1 * max 1 ((Finset.univ.sup fun i : Fin (rank K) ↦ (e i).natAbs : ℕ) : ℝ) :=
    (Real.one_le_exp zero_le_one).trans
      (le_mul_of_one_le_right (Real.exp_pos 1).le (le_max_left _ _))
  exact (Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg hC_le)).trans hBW

/-- **Effective finiteness of solutions to the number-field unit equation**: for any number field
$K$ and any nonzero $\alpha, \beta \in K^\times$, the equation $\alpha x + \beta y = 1$ has only
finitely many solutions $(x, y) \in (\mathcal{O}_K)^\times \times (\mathcal{O}_K)^\times$. -/
@[megatheorem_corollary]
theorem finite_unitEquation_solutions
    {K : Type*} [Field K] [NumberField K]
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    {p : (𝓞 K)ˣ × (𝓞 K)ˣ | α * (p.1 : K) + β * (p.2 : K) = 1}.Finite := by
  classical
  let u : Fin (rank K) → (𝓞 K)ˣ := fundSystem K
  have hu : IsMaxRank u := by
    rw [isMaxRank_iff_closure_finiteIndex, finiteIndex_iff_sup_torsion_finiteIndex,
      closure_fundSystem_sup_torsion_eq_top]
    infer_instance
  let C : ℝ := NumberField.unitEquationBakerConst u α β
  let κ : ℝ := 2 * (Module.finrank ℚ K - 1) * unitLogCoordNorm hu
  let A : ℝ := κ * (Module.finrank ℚ K - 1) * (Real.log (max (house α) (house β)) + C)
  let B₀ : ℝ := κ * (Module.finrank ℚ K - 1) * C
  let B : ℝ := max 1 (2 * A + 2 * B₀ * (Real.log (2 * B₀) - 1))
  let N : ℕ := Nat.ceil B
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let F : Set ((torsion K × (Fin (rank K) → I)) × (torsion K × (Fin (rank K) → I))) := Set.univ
  have hF_fin : F.Finite := Set.toFinite F
  let φ : ((torsion K × (Fin (rank K) → I)) × (torsion K × (Fin (rank K) → I))) →
      (𝓞 K)ˣ × (𝓞 K)ˣ :=
    fun q ↦ (q.1.1.val * ∏ j, u j ^ (q.1.2 j : ℤ), q.2.1.val * ∏ j, u j ^ (q.2.2 j : ℤ))
  refine (hF_fin.image φ).subset ?_
  rintro ⟨x, y⟩ hxy
  obtain ⟨⟨ζx, ex⟩, hx, -⟩ := exist_unique_eq_mul_prod K x
  obtain ⟨⟨ζy, ey⟩, hy, -⟩ := exist_unique_eq_mul_prod K y
  have hbound : ∀ j : Fin (rank K), ex j ∈ I ∧ ey j ∈ I := by
    intro j
    have hle := bakerWustholz_max_abs_le_of_mul_add_mul_eq_one hu hα hβ hxy ζx.property
        ζy.property hx hy j
    have hN : B ≤ (N : ℝ) := Nat.le_ceil B
    have hex_le : |(ex j : ℝ)| ≤ (N : ℝ) := (le_max_left _ _).trans (hle.trans hN)
    have hey_le : |(ey j : ℝ)| ≤ (N : ℝ) := (le_max_right _ _).trans (hle.trans hN)
    constructor <;> rw [Finset.mem_Icc]
    · rw [abs_le] at hex_le
      exact ⟨by exact_mod_cast hex_le.1, by exact_mod_cast hex_le.2⟩
    · rw [abs_le] at hey_le
      exact ⟨by exact_mod_cast hey_le.1, by exact_mod_cast hey_le.2⟩
  refine ⟨((ζx, fun j ↦ ⟨ex j, (hbound j).1⟩), (ζy, fun j ↦ ⟨ey j, (hbound j).2⟩)), trivial, ?_⟩
  exact Prod.ext hx.symm hy.symm

end NumberField.Units
