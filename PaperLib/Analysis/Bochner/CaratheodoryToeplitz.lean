module

public import TauCeti.Analysis.Bochner.Herglotz
public import TauCeti.Analysis.Complex.Herglotz.Basic
public import TauCeti.Analysis.Complex.Herglotz.WeakConvergence

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.Poisson.Series

/-!
# Canonical Herglotz Measures, Toeplitz Positivity, and the Carathéodory–Toeplitz Theorem

This module develops the operational and matrix-analytic theory of positive-definite sequences on
`ℤ` and holomorphic functions with nonnegative real part on the open unit disk `Metric.ball 0 1`,
building on Layer 2's Herglotz moment theorem (`TauCeti.Analysis.Bochner.Herglotz`) and Herglotz
representation theorem (`TauCeti.Analysis.Complex.Herglotz`):

1. **Principal Toeplitz matrices and Carathéodory Hermitian extensions**:
   `TauCeti.principalToeplitz φ N` is the `N × N` matrix with entries `φ (j - k)`;
   `TauCeti.caratheodoryExtension c : ℤ → ℂ` sends `0` to `2 * (c 0).re`, `-n` to `c n`, and `n`
   to `conj (c n)` for `n ≥ 1`.
2. **Canonical Herglotz measures and operational calculus**:
   upgrading Herglotz's theorem to `∃!` via
   `MeasureTheory.Measure.ext_of_forall_integral_circle_zpow_eq` and yielding
   `TauCeti.herglotzMeasure φ` with its full operational calculus.
3. **Finite principal Toeplitz characterization of positive definiteness on `ℤ`**:
   `TauCeti.IsPositiveDefiniteSub φ` holds iff every `principalToeplitz φ N` is positive
   semidefinite.
4. **Schwarz–Herglotz power series, Poisson real-part formula, and imaginary-shift uniqueness**:
   power-series `HasSum` for `((z : ℂ) + w) / ((z : ℂ) - w)` and `μ.herglotzTransform`, Poisson
   real-part formula, and joint uniqueness of imaginary shift and representing measure.
5. **The four-way Carathéodory–Toeplitz theorem**:
   `List.TFAE` and pairwise `iff`s connecting Toeplitz positivity, positive definiteness of
   `caratheodoryExtension c`, circle measure representation (with uniqueness formula
   `ENNReal.ofReal (1 / 2) • herglotzMeasure (caratheodoryExtension c)`), and convergence with
   nonnegative real part of `∑' n : ℕ, c n * w ^ n` on `Metric.ball 0 1`.
6. **Domain-authentic witnesses on `ℤ`**:
   `n ↦ r ^ n.natAbs` (`r ∈ Set.Ico 0 1`) is positive definite on `ℤ`, whereas `n ↦ 2 ^ n.natAbs`
   is Hermitian symmetric with `ψ 0 = 1` yet fails `PosSemidef` at `N = 2`.

## Main declarations

* `TauCeti.principalToeplitz`, `TauCeti.caratheodoryExtension`, `TauCeti.herglotzMeasure`:
  finite `N × N` principal Toeplitz matrices, Carathéodory Hermitian extensions, and canonical
  Herglotz representing measures on `Circle`.
* `TauCeti.herglotz_existsUnique`, `TauCeti.herglotz_probabilityMeasure`: `∃!` Herglotz theorems.
* `TauCeti.isPositiveDefiniteSub_iff_forall_posSemidef_principalToeplitz`,
  `TauCeti.isPositiveDefiniteSub_iff_forall_toeplitz_sum_nonneg`: finite Toeplitz positivity.
* `TauCeti.hasSum_schwarzHerglotzKernel`, `MeasureTheory.Measure.hasSum_herglotzTransform`,
  `MeasureTheory.Measure.re_herglotzTransform_eq_integral_poisson`,
  `MeasureTheory.Measure.eq_zero_and_eq_of_herglotzTransform_eq`: Schwarz–Herglotz series and
  imaginary-shift uniqueness.
* `TauCeti.caratheodory_toeplitz_tfae`,
  `TauCeti.forall_posSemidef_caratheodoryExtension_iff_summable_re_nonneg`,
  `TauCeti.isPositiveDefiniteSub_caratheodoryExtension_iff_exists_measure`,
  `TauCeti.isPositiveDefiniteSub_caratheodoryExtension_iff_existsUnique_measure`,
  `TauCeti.eq_half_smul_herglotzMeasure_caratheodoryExtension`,
  `TauCeti.isPositiveDefiniteSub_caratheodoryExtension_iff_summable_re_nonneg`:
  four-way Carathéodory–Toeplitz theorem and representing measure uniqueness.
* `TauCeti.isPositiveDefiniteSub_pow_natAbs`, `TauCeti.posSemidef_principalToeplitz_pow_natAbs`,
  `TauCeti.exists_isPositiveDefiniteSub_int_nontrivial`,
  `TauCeti.not_posSemidef_principalToeplitz_two_pow_natAbs`,
  `TauCeti.not_isPositiveDefiniteSub_two_pow_natAbs`,
  `TauCeti.exists_hermitian_pos_at_zero_not_isPositiveDefiniteSub_int`: witnesses on `ℤ`.

## References

* Giorgio Picci, Bin Zhu, *Approximation of stationary processes and Toeplitz Spectra*,
  arXiv:2009.05758 (2020) (source licensed under CC0 1.0).
-/

public section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Set
open scoped ComplexOrder ENNReal Matrix NNReal Topology

namespace TauCeti

/-! ### Principal Toeplitz Matrices and Carathéodory Hermitian Extensions -/

section Defs

/-- The `N × N` principal Toeplitz matrix associated to a two-sided complex sequence `φ : ℤ → ℂ`,
with `(j, k)`-entry `φ ((j : ℤ) - (k : ℤ))` for `j, k : Fin N`. -/
def principalToeplitz (φ : ℤ → ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k : Fin N ↦ φ ((j : ℤ) - (k : ℤ))

/-- Explicit matrix formula for `principalToeplitz`. -/
theorem principalToeplitz_def (φ : ℤ → ℂ) (N : ℕ) :
    principalToeplitz φ N = Matrix.of fun j k : Fin N ↦ φ ((j : ℤ) - (k : ℤ)) := by
  rw [principalToeplitz]

/-- Entry evaluation of `principalToeplitz`. -/
@[simp, grind =]
theorem principalToeplitz_apply (φ : ℤ → ℂ) {N : ℕ} (j k : Fin N) :
    principalToeplitz φ N j k = φ ((j : ℤ) - (k : ℤ)) := by
  rw [principalToeplitz, Matrix.of_apply]

/-- Diagonal entries of `principalToeplitz φ N` equal `φ 0`. -/
@[grind =]
theorem principalToeplitz_diag (φ : ℤ → ℂ) {N : ℕ} (j : Fin N) :
    principalToeplitz φ N j j = φ 0 := by simp [principalToeplitz]

/-- The principal Toeplitz matrix of the zero sequence is zero. -/
@[simp]
theorem principalToeplitz_zero (N : ℕ) :
    principalToeplitz (0 : ℤ → ℂ) N = 0 := by ext j k; simp [principalToeplitz]

/-- Principal Toeplitz matrix formation is additive in the symbol sequence. -/
theorem principalToeplitz_add (φ ψ : ℤ → ℂ) (N : ℕ) :
    principalToeplitz (φ + ψ) N = principalToeplitz φ N + principalToeplitz ψ N := by
  ext j k; simp [principalToeplitz]

/-- Principal Toeplitz matrix formation commutes with scalar multiplication. -/
theorem principalToeplitz_smul {R : Type*} [SMul R ℂ] (r : R) (φ : ℤ → ℂ) (N : ℕ) :
    principalToeplitz (r • φ) N = r • principalToeplitz φ N := by
  ext j k; simp [principalToeplitz]

/-- Conjugate transpose of `principalToeplitz φ N` reflects and conjugates `φ`. -/
theorem principalToeplitz_conjTranspose (φ : ℤ → ℂ) (N : ℕ) :
    (principalToeplitz φ N)ᴴ = principalToeplitz (fun n ↦ conj (φ (-n))) N := by
  ext j k; simp [principalToeplitz, neg_sub]

/-- The Carathéodory Hermitian extension of a one-sided sequence `c : ℕ → ℂ` to `ℤ`, sending `0`
to `2 * ((c 0).re : ℂ)`, negative integers `-n` (`n ≥ 1`) to `c n`, and positive integers `n`
(`n ≥ 1`) to `conj (c n)`. -/
def caratheodoryExtension (c : ℕ → ℂ) (k : ℤ) : ℂ :=
  if k = 0 then 2 * ((c 0).re : ℂ)
  else if 0 < k then conj (c k.natAbs)
  else c k.natAbs

/-- Defining piecewise formula for `caratheodoryExtension`. -/
theorem caratheodoryExtension_def (c : ℕ → ℂ) (k : ℤ) :
    caratheodoryExtension c k =
      if k = 0 then 2 * ((c 0).re : ℂ)
      else if 0 < k then conj (c k.natAbs)
      else c k.natAbs := by
  rw [caratheodoryExtension]

/-- Value of `caratheodoryExtension` at `0`. -/
@[simp, grind =]
theorem caratheodoryExtension_zero (c : ℕ → ℂ) :
    caratheodoryExtension c 0 = 2 * ((c 0).re : ℂ) := by simp [caratheodoryExtension]

/-- Value of `caratheodoryExtension` at strictly positive integers `(n : ℤ) + 1`. -/
@[simp, grind =]
theorem caratheodoryExtension_natCast_succ (c : ℕ → ℂ) (n : ℕ) :
    caratheodoryExtension c ((n : ℤ) + 1) = conj (c (n + 1)) := by
  have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast]
  have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [caratheodoryExtension_def, ite_eq_right hne, ite_eq_left hpos, Int.natAbs_natCast]

/-- Value of `caratheodoryExtension` at strictly negative integers `-(n + 1)`. -/
@[grind =]
theorem caratheodoryExtension_neg_natCast_succ (c : ℕ → ℂ) (n : ℕ) :
    caratheodoryExtension c (-((n + 1 : ℕ) : ℤ)) = c (n + 1) := by
  rw [caratheodoryExtension_def]
  have hne : -((n + 1 : ℕ) : ℤ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hnotpos : ¬ (0 : ℤ) < -((n + 1 : ℕ) : ℤ) := by omega
  rw [ite_eq_right hne, ite_eq_right hnotpos, Int.natAbs_neg, Int.natAbs_natCast]

/-- Value of `caratheodoryExtension c` at `(n : ℤ)` for `n ≠ 0`. -/
theorem caratheodoryExtension_natCast_of_ne_zero (c : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    caratheodoryExtension c (n : ℤ) = conj (c n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.cast_succ, caratheodoryExtension_natCast_succ]

/-- Value of `caratheodoryExtension c` at `-(n : ℤ)` for `n ≠ 0`. -/
theorem caratheodoryExtension_neg_natCast_of_ne_zero (c : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    caratheodoryExtension c (-(n : ℤ)) = c n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact caratheodoryExtension_neg_natCast_succ c m

/-- The Carathéodory extension is Hermitian symmetric on `ℤ`:
`caratheodoryExtension c (-k) = conj (caratheodoryExtension c k)`. -/
@[simp, grind =]
theorem caratheodoryExtension_neg (c : ℕ → ℂ) (k : ℤ) :
    caratheodoryExtension c (-k) = conj (caratheodoryExtension c k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hpos : 0 < -k := neg_pos.mpr hk
    rw [caratheodoryExtension_def c (-k), ite_eq_right hpos.ne', ite_eq_left hpos,
      caratheodoryExtension_def c k, ite_eq_right hk.ne, ite_eq_right (not_lt.mpr hk.le),
      Int.natAbs_neg]
  · rw [neg_zero, caratheodoryExtension_zero, map_mul, conj_ofNat, conj_ofReal]
  · rw [caratheodoryExtension_def c (-k), ite_eq_right (neg_ne_zero.mpr hk.ne'),
      ite_eq_right (by omega), caratheodoryExtension_def c k, ite_eq_right hk.ne',
      ite_eq_left hk, Int.natAbs_neg, conj_conj]

end Defs

/-! ### Canonical Herglotz Measure and Operational Calculus -/

section HerglotzMeasure

private lemma continuous_circle_zpow (n : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ n :=
  (continuous_subtypeVal.comp (continuous_zpow (G := Circle) n)).congr
    fun z ↦ Circle.coe_zpow z n

/-- **Herglotz's theorem with uniqueness.** A sequence `φ : ℤ → ℂ` is positive definite on `ℤ`
if and only if there exists a unique finite Borel measure `μ` on `Circle` whose integer moments
equal `φ`. -/
theorem herglotz_existsUnique (φ : ℤ → ℂ) :
    IsPositiveDefiniteSub φ ↔
      ∃! μ : Measure Circle, IsFiniteMeasure μ ∧ ∀ n : ℤ, φ n = ∫ z : Circle, (z : ℂ) ^ n ∂μ := by
  refine ⟨fun hφ ↦ ?_, fun ⟨μ, ⟨hμ, hrep⟩, _⟩ ↦
    (isPositiveDefiniteSub_iff_exists_isFiniteMeasure_integral_zpow_eq φ).mpr ⟨μ, hμ, hrep⟩⟩
  obtain ⟨μ, hμ, hrep⟩ := exists_isFiniteMeasure_integral_zpow_eq φ hφ
  refine ⟨μ, ⟨hμ, hrep⟩, fun ν ⟨hν, hνrep⟩ ↦ ?_⟩
  exact @Measure.ext_of_forall_integral_circle_zpow_eq ν μ hν hμ fun n ↦
    (hνrep n).symm.trans (hrep n)

/-- **Normalized Herglotz theorem with uniqueness.** A sequence `φ : ℤ → ℂ` is positive definite
with `φ 0 = 1` if and only if there exists a unique Borel probability measure `μ` on `Circle`
whose integer moments equal `φ`. -/
theorem herglotz_probabilityMeasure (φ : ℤ → ℂ) :
    (IsPositiveDefiniteSub φ ∧ φ 0 = 1) ↔
      ∃! μ : Measure Circle,
        IsProbabilityMeasure μ ∧ ∀ n : ℤ, φ n = ∫ z : Circle, (z : ℂ) ^ n ∂μ := by
  constructor
  · rintro ⟨hφ, h0⟩
    obtain ⟨μ, ⟨hμ, hrep⟩, huniq⟩ := (herglotz_existsUnique φ).mp hφ
    have hprob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      have hm0 := hrep 0
      rw [h0] at hm0
      simp only [_root_.zpow_zero, integral_const, Complex.real_smul, mul_one] at hm0
      have hreal : μ.real univ = 1 := by exact_mod_cast hm0.symm
      rw [measureReal_def] at hreal
      exact (ENNReal.toReal_eq_one_iff (μ univ)).mp hreal
    refine ⟨μ, ⟨hprob, hrep⟩, fun ν ⟨hνprob, hνrep⟩ ↦ ?_⟩
    have : IsProbabilityMeasure ν := hνprob
    exact huniq ν ⟨inferInstance, hνrep⟩
  · rintro ⟨μ, ⟨hprob, hrep⟩, _⟩
    have : IsProbabilityMeasure μ := hprob
    refine ⟨(isPositiveDefiniteSub_iff_exists_isFiniteMeasure_integral_zpow_eq φ).mpr
      ⟨μ, inferInstance, hrep⟩, ?_⟩
    simpa [probReal_univ] using hrep 0

/-- The canonical Herglotz measure on `Circle` representing a positive-definite sequence
`φ : ℤ → ℂ`, extended to `0` when `φ` is not positive definite. -/
noncomputable def herglotzMeasure (φ : ℤ → ℂ) : Measure Circle := by
  classical exact
    if h : IsPositiveDefiniteSub φ then
      (exists_isFiniteMeasure_integral_zpow_eq φ h).choose
    else 0

/-- Explicit definition of `herglotzMeasure`. -/
theorem herglotzMeasure_def (φ : ℤ → ℂ) :
    herglotzMeasure φ = by
      classical exact
        if h : IsPositiveDefiniteSub φ then
          (exists_isFiniteMeasure_integral_zpow_eq φ h).choose
        else 0 := by
  rw [herglotzMeasure]

/-- For every `φ : ℤ → ℂ`, `herglotzMeasure φ` is a finite Borel measure on `Circle`. -/
instance isFiniteMeasure_herglotzMeasure (φ : ℤ → ℂ) : IsFiniteMeasure (herglotzMeasure φ) := by
  classical
  rw [herglotzMeasure_def]
  split_ifs with h
  · exact (exists_isFiniteMeasure_integral_zpow_eq φ h).choose_spec.1
  · infer_instance

/-- Outside the cone of positive-definite sequences, `herglotzMeasure φ` is `0`. -/
theorem herglotzMeasure_eq_zero_of_not {φ : ℤ → ℂ} (hφ : ¬ IsPositiveDefiniteSub φ) :
    herglotzMeasure φ = 0 := by
  classical
  rw [herglotzMeasure_def, dite_eq_right_iff]
  exact fun h ↦ (hφ h).elim

/-- For positive-definite `φ : ℤ → ℂ`, the `n`-th moment of `herglotzMeasure φ` equals `φ n`. -/
theorem integral_zpow_herglotzMeasure {φ : ℤ → ℂ} (hφ : IsPositiveDefiniteSub φ) (n : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂herglotzMeasure φ = φ n := by
  classical
  rw [herglotzMeasure_def, dite_eq_left_of_eq_true (eq_true hφ)]
  exact ((exists_isFiniteMeasure_integral_zpow_eq φ hφ).choose_spec.2 n).symm

/-- Uniqueness of the canonical Herglotz measure: any finite measure `μ` on `Circle` whose integer
moments equal `φ` coincides with `herglotzMeasure φ`. -/
theorem eq_herglotzMeasure {φ : ℤ → ℂ} {μ : Measure Circle} [IsFiniteMeasure μ]
    (hrep : ∀ n : ℤ, φ n = ∫ z : Circle, (z : ℂ) ^ n ∂μ) :
    μ = herglotzMeasure φ := by
  have hφ : IsPositiveDefiniteSub φ :=
    (isPositiveDefiniteSub_iff_exists_isFiniteMeasure_integral_zpow_eq φ).mpr
      ⟨μ, inferInstance, hrep⟩
  apply Measure.ext_of_forall_integral_circle_zpow_eq
  intro n
  rw [← hrep n, integral_zpow_herglotzMeasure hφ n]

/-- Total real mass of `herglotzMeasure φ` for positive-definite `φ`. -/
@[simp]
theorem herglotzMeasure_real_univ {φ : ℤ → ℂ} (hφ : IsPositiveDefiniteSub φ) :
    (herglotzMeasure φ).real univ = (φ 0).re := by
  have h0 := integral_zpow_herglotzMeasure hφ 0
  simp only [_root_.zpow_zero, integral_const, Complex.real_smul, mul_one] at h0
  exact congrArg Complex.re h0

/-- Total `ℝ≥0∞`-valued mass of `herglotzMeasure φ` for positive-definite `φ`. -/
theorem herglotzMeasure_univ {φ : ℤ → ℂ} (hφ : IsPositiveDefiniteSub φ) :
    herglotzMeasure φ univ = ENNReal.ofReal (φ 0).re := by
  rw [← herglotzMeasure_real_univ hφ, ofReal_measureReal (measure_ne_top _ _)]

/-- When `φ` is positive definite with `φ 0 = 1`, `herglotzMeasure φ` is a probability measure. -/
theorem isProbabilityMeasure_herglotzMeasure {φ : ℤ → ℂ}
    (hφ : IsPositiveDefiniteSub φ) (h0 : φ 0 = 1) :
    IsProbabilityMeasure (herglotzMeasure φ) where
  measure_univ := by simp [herglotzMeasure_univ hφ, h0]

/-- The canonical Herglotz measure of the zero sequence is `0`. -/
@[simp]
theorem herglotzMeasure_zero : herglotzMeasure (0 : ℤ → ℂ) = 0 := by
  symm; apply eq_herglotzMeasure; intro n; simp

/-- Operational calculus: `herglotzMeasure` is additive on positive-definite sequences. -/
theorem herglotzMeasure_add {φ ψ : ℤ → ℂ}
    (hφ : IsPositiveDefiniteSub φ) (hψ : IsPositiveDefiniteSub ψ) :
    herglotzMeasure (φ + ψ) = herglotzMeasure φ + herglotzMeasure ψ := by
  symm
  apply eq_herglotzMeasure
  intro n
  have hint1 : Integrable (fun z : Circle ↦ (z : ℂ) ^ n) (herglotzMeasure φ) :=
    (continuous_circle_zpow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun z : Circle ↦ (z : ℂ) ^ n) (herglotzMeasure ψ) :=
    (continuous_circle_zpow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure hint1 hint2, integral_zpow_herglotzMeasure hφ n,
    integral_zpow_herglotzMeasure hψ n, Pi.add_apply]

/-- Operational calculus: `herglotzMeasure` commutes with nonnegative real scalar multiplication. -/
theorem herglotzMeasure_const_mul {φ : ℤ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hφ : IsPositiveDefiniteSub φ) :
    herglotzMeasure (fun n ↦ (r : ℂ) * φ n) = ENNReal.ofReal r • herglotzMeasure φ := by
  have : IsFiniteMeasure (ENNReal.ofReal r • herglotzMeasure φ) :=
    Measure.smul_finite (herglotzMeasure φ) ENNReal.ofReal_ne_top
  symm
  apply eq_herglotzMeasure
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal hr, Complex.real_smul,
    integral_zpow_herglotzMeasure hφ n]

/-- Operational calculus: the character `n ↦ (ζ : ℂ) ^ n` (`ζ : Circle`) has canonical Herglotz
measure `Measure.dirac ζ`. -/
@[simp]
theorem herglotzMeasure_zpow (ζ : Circle) :
    herglotzMeasure (fun n : ℤ ↦ (ζ : ℂ) ^ n) = Measure.dirac ζ := by
  symm; apply eq_herglotzMeasure; intro n; rw [integral_dirac]

/-- Operational calculus: the constant sequence `1` on `ℤ` has canonical Herglotz measure
`Measure.dirac 1`. -/
@[simp]
theorem herglotzMeasure_one :
    herglotzMeasure (1 : ℤ → ℂ) = Measure.dirac (1 : Circle) := by
  have h1 : (1 : ℤ → ℂ) = fun n : ℤ ↦ ((1 : Circle) : ℂ) ^ n := by ext n; simp
  rw [h1, herglotzMeasure_zpow]

/-- Operational calculus: index reflection `n ↦ φ (-n)` pushes `herglotzMeasure φ` forward along
group inversion `z ↦ z⁻¹` on `Circle`. -/
@[simp]
theorem herglotzMeasure_comp_neg {φ : ℤ → ℂ} (hφ : IsPositiveDefiniteSub φ) :
    herglotzMeasure (fun n : ℤ ↦ φ (-n)) = (herglotzMeasure φ).map Inv.inv := by
  have : IsFiniteMeasure ((herglotzMeasure φ).map Inv.inv) :=
    Measure.isFiniteMeasure_map (herglotzMeasure φ) Inv.inv
  symm
  apply eq_herglotzMeasure
  intro n
  rw [integral_map continuous_inv.aemeasurable (continuous_circle_zpow n).aestronglyMeasurable]
  have heq : (fun z : Circle ↦ ((z⁻¹ : Circle) : ℂ) ^ n) = fun z : Circle ↦ (z : ℂ) ^ (-n) := by
    ext z; rw [Circle.coe_inv, inv_zpow, _root_.zpow_neg]
  rw [heq, integral_zpow_herglotzMeasure hφ (-n)]

/-- Operational calculus: pointwise conjugation `n ↦ conj (φ n)` pushes `herglotzMeasure φ`
forward along group inversion `z ↦ z⁻¹` on `Circle`. -/
@[simp]
theorem herglotzMeasure_conj {φ : ℤ → ℂ} (hφ : IsPositiveDefiniteSub φ) :
    herglotzMeasure (fun n : ℤ ↦ conj (φ n)) = (herglotzMeasure φ).map Inv.inv := by
  have heq : (fun n : ℤ ↦ conj (φ n)) = fun n : ℤ ↦ φ (-n) := funext fun n ↦ (hφ.map_neg n).symm
  rw [heq, herglotzMeasure_comp_neg hφ]

end HerglotzMeasure

/-! ### Finite Principal Toeplitz Characterization of Positive Definiteness on `ℤ` -/

section ToeplitzPosSemidef

/-- Quadratic-form principal Toeplitz characterization of positive definiteness on `ℤ`:
`φ : ℤ → ℂ` is positive definite if and only if for all `N : ℕ` and `v : Fin N → ℂ`,
`0 ≤ ∑ j, ∑ k, conj (v j) * φ (j - k) * v k`. -/
theorem isPositiveDefiniteSub_iff_forall_toeplitz_sum_nonneg (φ : ℤ → ℂ) :
    IsPositiveDefiniteSub φ ↔
      ∀ (N : ℕ) (v : Fin N → ℂ),
        0 ≤ ∑ j : Fin N, ∑ k : Fin N, conj (v j) * φ ((j : ℤ) - (k : ℤ)) * v k := by
  constructor
  · intro hφ N v
    have h := isPositiveDefiniteSub_iff_forall_sum_nonneg.mp hφ N (fun j ↦ conj (v j))
      (fun j : Fin N ↦ ((j : ℕ) : ℤ))
    refine h.trans_eq (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [conj_conj]; ring
  · intro h
    rw [isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro m c g
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        let : NeZero m := ⟨hm.ne'⟩; Finset.univ_nonempty
      let M : ℤ := Finset.univ.inf' hne g
      let N : ℕ := 1 + Finset.univ.sup' hne (fun r ↦ (g r - M).toNat)
      let p : Fin m → Fin N := fun r ↦
        ⟨(g r - M).toNat, Nat.lt_one_add_iff.mpr (Finset.le_sup' (fun s ↦ (g s - M).toNat)
          (Finset.mem_univ r))⟩
      have hp (r : Fin m) : ((p r : ℕ) : ℤ) = g r - M :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le g (Finset.mem_univ r)))
      let v : Fin N → ℂ := fun j ↦ ∑ r ∈ Finset.univ.filter (p · = j), conj (c r)
      refine (h N v).trans_eq ?_
      symm
      calc ∑ r : Fin m, ∑ s : Fin m, c r * conj (c s) * φ (g r - g s)
          = ∑ j : Fin N, ∑ r ∈ Finset.univ.filter (p · = j),
              ∑ k : Fin N, ∑ s ∈ Finset.univ.filter (p · = k),
                c r * φ ((j : ℤ) - (k : ℤ)) * conj (c s) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := p) (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
            rw [← Finset.sum_fiberwise_of_maps_to (g := p) (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
            rw [← (Finset.mem_filter.mp hr).2, ← (Finset.mem_filter.mp hs).2]
            have hsub : g r - g s = ((p r : ℕ) : ℤ) - ((p s : ℕ) : ℤ) := by linarith [hp r, hp s]
            rw [hsub]; ring
        _ = ∑ j : Fin N, ∑ k : Fin N, conj (v j) * φ ((j : ℤ) - (k : ℤ)) * v k := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [v, map_sum, conj_conj, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm

/-- **Finite principal Toeplitz characterization of positive definiteness on `ℤ`.** A function
`φ : ℤ → ℂ` is positive definite on `ℤ` if and only if its `N × N` principal Toeplitz matrix
`principalToeplitz φ N` is positive semidefinite for every `N : ℕ`. -/
theorem isPositiveDefiniteSub_iff_forall_posSemidef_principalToeplitz (φ : ℤ → ℂ) :
    IsPositiveDefiniteSub φ ↔ ∀ N : ℕ, (principalToeplitz φ N).PosSemidef := by
  constructor
  · intro hφ N
    have hsub := hφ.posSemidef.submatrix (fun j : Fin N ↦ ((j : ℕ) : ℤ))
    have heq : Matrix.submatrix (Matrix.of fun a b : ℤ ↦ φ (a - b))
        (fun j : Fin N ↦ ((j : ℕ) : ℤ)) (fun j : Fin N ↦ ((j : ℕ) : ℤ)) =
        principalToeplitz φ N := by ext j k; simp [principalToeplitz]
    exact heq ▸ hsub
  · intro hpos
    rw [isPositiveDefiniteSub_iff_forall_toeplitz_sum_nonneg]
    intro N v
    refine ((hpos N).dotProduct_mulVec_nonneg v).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, principalToeplitz_apply, Pi.star_apply,
      RCLike.star_def, Finset.mul_sum, mul_assoc]

end ToeplitzPosSemidef

/-! ### Schwarz–Herglotz Power-Series Expansion and Uniqueness of Herglotz Transforms -/

section HerglotzSeries

private lemma eball_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  have h : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h, Metric.eball_coe]; rfl

private lemma one_le_radius_of_summable_ball (c : ℕ → ℂ)
    (hs : ∀ w ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ c n * w ^ n)) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  let s : ℝ := ((r : ℝ) + 1) / 2
  have hrs : (r : ℝ) < s := by dsimp [s]; linarith
  have hs0 : 0 < s := lt_of_le_of_lt r.coe_nonneg hrs
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hmem : (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hs0.le]; exact hs1
  have hlim : Tendsto (fun n : ℕ ↦ ‖c n * (s : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using (hs (s : ℂ) hmem).tendsto_atTop_zero.norm
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ ((r : ℝ) / s) ^ n)
    (summable_geometric_of_lt_one (div_nonneg r.coe_nonneg hs0.le) ((div_lt_one hs0).mpr hrs)) ?_
  filter_upwards [hlim.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg n)),
    FormalMultilinearSeries.ofScalars_norm]
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs0.le] at hn
  rw [div_pow, le_div_iff₀ (pow_pos hs0 n)]
  calc ‖c n‖ * (r : ℝ) ^ n * s ^ n = ‖c n‖ * s ^ n * (r : ℝ) ^ n := by ring
    _ ≤ 1 * (r : ℝ) ^ n := mul_le_mul_of_nonneg_right hn (pow_nonneg r.coe_nonneg n)
    _ = (r : ℝ) ^ n := one_mul _

private lemma hasFPowerSeriesOnBall_of_summable_ball (c : ℕ → ℂ)
    (hs : ∀ w ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ c n * w ^ n)) :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ ∑' n : ℕ, c n * w ^ n)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  have hrad := one_le_radius_of_summable_ball c hs
  have hp := ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one hrad)).mono zero_lt_one hrad
  refine hp.congr fun w _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum c w = _
  simpa [smul_eq_mul] using FormalMultilinearSeries.ofScalars_sum_eq c w

private lemma differentiableOn_tsum_of_summable_ball (c : ℕ → ℂ)
    (hs : ∀ w ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ c n * w ^ n)) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, c n * w ^ n) (Metric.ball 0 1) := by
  have h := (hasFPowerSeriesOnBall_of_summable_ball c hs).analyticOnNhd.differentiableOn
  rwa [eball_one_eq_ball] at h

private lemma eq_of_forall_ball_hasSum {a b : ℕ → ℂ} {F : ℂ → ℂ}
    (ha : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * w ^ n) (F w))
    (hb : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b n * w ^ n) (F w)) :
    a = b := by
  have hmem : ∀ {w : ℂ}, w ∈ Metric.eball (0 : ℂ) 1 → w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [eball_one_eq_ball]; exact fun hw ↦ hw
  have hpa : HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    (hasFPowerSeriesOnBall_of_summable_ball a fun w hw ↦ (ha w hw).summable).congr
      fun w hw ↦ (ha w (hmem (by simpa using hw))).tsum_eq
  have hpb : HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ b) 0 1 :=
    (hasFPowerSeriesOnBall_of_summable_ball b fun w hw ↦ (hb w hw).summable).congr
      fun w hw ↦ (hb w (hmem (by simpa using hw))).tsum_eq
  have heq := hpa.hasFPowerSeriesAt.eq_formalMultilinearSeries hpb.hasFPowerSeriesAt
  exact (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ a b).mp heq

/-- **Schwarz–Herglotz geometric series expansion.** For `z : Circle` and `w ∈ Metric.ball 0 1`,
`((z : ℂ) + w) / ((z : ℂ) - w) = 1 + ∑_{n ≥ 1} (2 * z ^ (-n)) * w ^ n`. -/
theorem hasSum_schwarzHerglotzKernel (z : Circle) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 2 * (z : ℂ) ^ (-(n : ℤ))) * w ^ n)
      (((z : ℂ) + w) / ((z : ℂ) - w)) := by
  have hlt : ‖w - 0‖ < ‖(z : ℂ) - 0‖ := by simpa [Circle.norm_coe] using mem_ball_zero_iff.mp hw
  have hsum := hasSum_herglotzRieszKernel hlt
  rw [herglotzRieszKernel_def, sub_zero, sub_zero] at hsum
  refine (hasSum_nat_add_iff' 1).mp ?_
  rw [Finset.sum_range_one, ite_eq_left rfl, pow_zero, mul_one]
  refine hsum.congr_fun fun n ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rw [div_pow, div_eq_mul_inv, ← zpow_natCast (z : ℂ) (n + 1), ← _root_.zpow_neg]; ring

/-- **Power-series expansion of the Herglotz transform.** For any finite Borel measure `μ` on
`Circle` and `w ∈ Metric.ball 0 1`, `μ.herglotzTransform w` expands as the convergent power series
with constant term `μ.real univ` and `n`-th coefficient `2 * ∫ z : Circle, (z : ℂ) ^ (-n) ∂μ` for
`n ≥ 1`. -/
theorem _root_.MeasureTheory.Measure.hasSum_herglotzTransform
    (μ : Measure Circle) [IsFiniteMeasure μ] {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then ((μ.real univ : ℝ) : ℂ)
         else 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ) * w ^ n)
      (μ.herglotzTransform w) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun z : Circle ↦ (if n = 0 then (1 : ℂ) else 2 * (z : ℂ) ^ (-(n : ℤ))) * w ^ n) μ := by
    refine Continuous.aestronglyMeasurable ?_
    rcases n with _ | n
    · simpa using continuous_const
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (continuous_const.mul (continuous_circle_zpow _)).mul continuous_const
  have hbd (n : ℕ) : ∀ᵐ z : Circle ∂μ,
      ‖(if n = 0 then (1 : ℂ) else 2 * (z : ℂ) ^ (-(n : ℤ))) * w ^ n‖ ≤ 2 * ‖w‖ ^ n := by
    refine Eventually.of_forall fun z ↦ ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_mul,
        Complex.norm_ofNat, norm_zpow, Circle.norm_coe, _root_.one_zpow, mul_one, norm_pow, le_rfl]
  have hsum_bd : Summable (fun n : ℕ ↦ 2 * ‖w‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left 2
  have hInt := hasSum_integral_of_dominated_convergence (fun n (_ : Circle) ↦ 2 * ‖w‖ ^ n)
    hmeas hbd (Eventually.of_forall fun _ ↦ hsum_bd)
    (integrable_const (∑' n : ℕ, 2 * ‖w‖ ^ n))
    (Eventually.of_forall fun z ↦ hasSum_schwarzHerglotzKernel z hw)
  rw [μ.herglotzTransform_def]
  refine hInt.congr_fun fun n ↦ ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      integral_mul_const, integral_const_mul]

/-- **Poisson integral formula for the real part of the Herglotz transform.** For a finite Borel
measure `μ` on `Circle` and `w ∈ Metric.ball 0 1`,
`(μ.herglotzTransform w).re = ∫ z : Circle, (1 - ‖w‖ ^ 2) / ‖(z : ℂ) - w‖ ^ 2 ∂μ`. -/
theorem _root_.MeasureTheory.Measure.re_herglotzTransform_eq_integral_poisson
    (μ : Measure Circle) [IsFiniteMeasure μ] {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (μ.herglotzTransform w).re = ∫ z : Circle, (1 - ‖w‖ ^ 2) / ‖(z : ℂ) - w‖ ^ 2 ∂μ := by
  have hsub : ∀ z : Circle, (z : ℂ) - w ≠ 0 := fun z hz ↦
    (mem_ball_zero_iff.mp hw).ne' (by rw [← sub_eq_zero.mp hz, Circle.norm_coe])
  have hcont : Continuous fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w) :=
    (continuous_subtypeVal.add continuous_const).div
      (continuous_subtypeVal.sub continuous_const) hsub
  have hint : Integrable (fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w)) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [μ.herglotzTransform_def, ← reCLM_apply, ← reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w)) (z : ℂ)
  rw [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def,
    sub_zero, sub_zero, Circle.norm_coe, one_pow] at hp
  exact hp.symm

/-- **Uniqueness of Herglotz transform measures up to imaginary shifts.** If two finite Borel
measures `μ, ν` on `Circle` and `β : ℝ` satisfy
`μ.herglotzTransform w = β * I + ν.herglotzTransform w` for all `w ∈ Metric.ball 0 1`, then
`β = 0` and `μ = ν`. -/
theorem _root_.MeasureTheory.Measure.eq_zero_and_eq_of_herglotzTransform_eq
    {μ ν : Measure Circle} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {β : ℝ}
    (h : ∀ w ∈ Metric.ball (0 : ℂ) 1, μ.herglotzTransform w = β * I + ν.herglotzTransform w) :
    β = 0 ∧ μ = ν := by
  have h0 := h 0 (mem_ball_self zero_lt_one)
  rw [μ.herglotzTransform_zero, ν.herglotzTransform_zero] at h0
  have hβ : β = 0 := by simpa using (congrArg Complex.im h0).symm
  refine ⟨hβ, Measure.ext_of_re_herglotzTransform_eq fun w hw ↦ ?_⟩
  simpa [hβ] using congrArg Complex.re (h w hw)

end HerglotzSeries

/-! ### The Four-Way Carathéodory–Toeplitz Theorem -/

section CaratheodoryToeplitz

private lemma moments_eq_of_caratheodory_measure {c : ℕ → ℂ} {μ : Measure Circle}
    (hmass : μ.real univ = (c 0).re)
    (hmom : ∀ n : ℕ, n ≠ 0 → c n = 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ) (k : ℤ) :
    caratheodoryExtension c k = 2 * ∫ z : Circle, (z : ℂ) ^ k ∂μ := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨k.natAbs, by omega⟩
    have hn : n ≠ 0 := by omega
    rw [caratheodoryExtension_neg_natCast_of_ne_zero c hn, hmom n hn]
  · simp [caratheodoryExtension_zero, hmass]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.natAbs, by omega⟩
    have hn : n ≠ 0 := by omega
    rw [caratheodoryExtension_natCast_of_ne_zero c hn, hmom n hn, map_mul, conj_ofNat,
      ← integral_conj]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z : Circle ↦ by
      dsimp only
      rw [← Circle.coe_zpow, ← Circle.coe_inv_eq_conj, ← zpow_neg, neg_neg, Circle.coe_zpow])

/-- Any finite measure `μ` on `Circle` representing a one-sided sequence `c : ℕ → ℂ` via
`μ.real univ = (c 0).re` and `c n = 2 * ∫ z : Circle, (z : ℂ) ^ (-n) ∂μ` (`n ≠ 0`) equals
`ENNReal.ofReal (1 / 2) • herglotzMeasure (caratheodoryExtension c)`. -/
theorem eq_half_smul_herglotzMeasure_caratheodoryExtension {c : ℕ → ℂ} {μ : Measure Circle}
    [IsFiniteMeasure μ] (hmass : μ.real univ = (c 0).re)
    (hmom : ∀ n : ℕ, n ≠ 0 → c n = 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ) :
    μ = ENNReal.ofReal (1 / 2) • herglotzMeasure (caratheodoryExtension c) := by
  have : IsFiniteMeasure ((2 : ℝ≥0∞) • μ) := Measure.smul_finite μ (by simp)
  have h2μ : (2 : ℝ≥0∞) • μ = herglotzMeasure (caratheodoryExtension c) := by
    apply eq_herglotzMeasure
    intro k
    rw [integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul]
    exact moments_eq_of_caratheodory_measure hmass hmom k
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) * (2 : ℝ≥0∞) = 1 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [← h2μ, smul_smul, hhalf, one_smul]

/-- **The Carathéodory–Toeplitz theorem (four-way `List.TFAE`).**
For any complex sequence `c : ℕ → ℂ` with Carathéodory Hermitian extension
`caratheodoryExtension c : ℤ → ℂ`, the following four conditions are equivalent:
1. Every finite principal Toeplitz matrix `principalToeplitz (caratheodoryExtension c) N` (`N : ℕ`)
   is positive semidefinite.
2. `caratheodoryExtension c` is positive definite on `ℤ` (`IsPositiveDefiniteSub`).
3. There exists a finite Borel measure `μ` on `Circle` with `μ.real Set.univ = (c 0).re` and
   `c n = 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ` for all `n ≠ 0`.
4. For every `w ∈ Metric.ball (0 : ℂ) 1`, the power series `∑' n : ℕ, c n * w ^ n` is summable and
   satisfies `0 ≤ (∑' n : ℕ, c n * w ^ n).re`. -/
theorem caratheodory_toeplitz_tfae (c : ℕ → ℂ) :
    List.TFAE
      [∀ N : ℕ, (principalToeplitz (caratheodoryExtension c) N).PosSemidef,
       IsPositiveDefiniteSub (caratheodoryExtension c),
       ∃ μ : Measure Circle, IsFiniteMeasure μ ∧ μ.real univ = (c 0).re ∧
         ∀ n : ℕ, n ≠ 0 → c n = 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ,
       ∀ w ∈ Metric.ball (0 : ℂ) 1,
         Summable (fun n : ℕ ↦ c n * w ^ n) ∧ 0 ≤ (∑' n : ℕ, c n * w ^ n).re] := by
  tfae_have 1 ↔ 2 :=
    (isPositiveDefiniteSub_iff_forall_posSemidef_principalToeplitz (caratheodoryExtension c)).symm
  tfae_have 2 → 3 := by
    intro hpd
    let ν : Measure Circle := herglotzMeasure (caratheodoryExtension c)
    let μ : Measure Circle := ENNReal.ofReal (1 / 2 : ℝ) • ν
    have hμfin : IsFiniteMeasure μ := Measure.smul_finite ν ENNReal.ofReal_ne_top
    refine ⟨μ, hμfin, ?_, fun n hn ↦ ?_⟩
    · rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
        herglotzMeasure_real_univ hpd, caratheodoryExtension_zero]
      simp
    · rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
        integral_zpow_herglotzMeasure hpd (-(n : ℤ)),
        caratheodoryExtension_neg_natCast_of_ne_zero c hn, ← mul_assoc]
      norm_num
  tfae_have 3 → 4 := by
    rintro ⟨μ, hμfin, hmass, hmom⟩ w hw
    let d : ℕ → ℂ := fun n ↦
      if n = 0 then ((μ.real univ : ℝ) : ℂ)
      else 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ
    have hd_sum : HasSum (fun n : ℕ ↦ d n * w ^ n) (μ.herglotzTransform w) :=
      @Measure.hasSum_herglotzTransform μ hμfin w hw
    let shift : ℕ → ℂ := fun n ↦ if n = 0 then ((c 0).im : ℂ) * I else 0
    have hshift : HasSum (fun n : ℕ ↦ shift n * w ^ n) (((c 0).im : ℂ) * I) := by
      have hs0 := hasSum_single (f := fun n : ℕ ↦ shift n * w ^ n) 0 fun n hn ↦ by simp [shift, hn]
      simpa [shift] using hs0
    have hc_sum : HasSum (fun n : ℕ ↦ c n * w ^ n)
        (μ.herglotzTransform w + ((c 0).im : ℂ) * I) := by
      refine (hd_sum.add hshift).congr_fun fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [d, shift, ↓reduceIte, pow_zero, mul_one, hmass]
        exact (re_add_im (c 0)).symm
      · simp only [d, shift, hn, ↓reduceIte, zero_mul, add_zero, ← hmom n hn]
    refine ⟨hc_sum.summable, ?_⟩
    rw [hc_sum.tsum_eq, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero]
    exact μ.re_herglotzTransform_nonneg hw
  tfae_have 4 → 2 := by
    intro hball
    let F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, c n * w ^ n
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
      differentiableOn_tsum_of_summable_ball c fun w hw ↦ (hball w hw).1
    have hF_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (F w).re := fun w hw ↦ (hball w hw).2
    obtain ⟨μ, hμfin, hrep⟩ := exists_isFiniteMeasure_eq_herglotzTransform_add hF_diff hF_re
    have hF0 : F 0 = c 0 := by
      dsimp [F]
      rw [tsum_eq_single 0 fun n hn ↦ by rw [zero_pow hn, mul_zero], pow_zero, mul_one]
    let d : ℕ → ℂ := fun n ↦
      if n = 0 then ((μ.real univ : ℝ) : ℂ) + ((c 0).im : ℂ) * I
      else 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ
    have hd_hasSum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ d n * w ^ n) (F w) := by
      intro w hw
      have hherg := @Measure.hasSum_herglotzTransform μ hμfin w hw
      let shift : ℕ → ℂ := fun n ↦ if n = 0 then ((c 0).im : ℂ) * I else 0
      have hshift : HasSum (fun n : ℕ ↦ shift n * w ^ n) (((c 0).im : ℂ) * I) := by
        have hs0 := hasSum_single (f := fun n : ℕ ↦ shift n * w ^ n) 0 fun n hn ↦ by
          simp [shift, hn]
        simpa [shift] using hs0
      rw [hrep w hw, hF0]
      refine (hherg.add hshift).congr_fun fun n ↦ ?_
      by_cases hn : n = 0
      · simp [d, shift, hn]
      · simp [d, shift, hn]
    have hc_eq_d : c = d :=
      eq_of_forall_ball_hasSum (fun w hw ↦ (hball w hw).1.hasSum) hd_hasSum
    have hmass : μ.real univ = (c 0).re := by
      have h0 := congrArg Complex.re (congrFun hc_eq_d 0)
      simpa [d] using h0.symm
    have hmom : ∀ n : ℕ, n ≠ 0 → c n = 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ := by
      intro n hn
      simpa [d, hn] using congrFun hc_eq_d n
    have : IsFiniteMeasure ((2 : ℝ≥0∞) • μ) := @Measure.smul_finite _ _ μ hμfin 2 (by simp)
    refine (isPositiveDefiniteSub_iff_exists_isFiniteMeasure_integral_zpow_eq
      (caratheodoryExtension c)).mpr ⟨(2 : ℝ≥0∞) • μ, inferInstance, fun k ↦ ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul]
    exact moments_eq_of_caratheodory_measure hmass hmom k
  tfae_finish

/-- Pairwise equivalence of Toeplitz positivity of `caratheodoryExtension c` and convergence with
nonnegative real part of `∑' n : ℕ, c n * w ^ n` on `Metric.ball 0 1`. -/
theorem forall_posSemidef_caratheodoryExtension_iff_summable_re_nonneg (c : ℕ → ℂ) :
    (∀ N : ℕ, (principalToeplitz (caratheodoryExtension c) N).PosSemidef) ↔
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        Summable (fun n : ℕ ↦ c n * w ^ n) ∧ 0 ≤ (∑' n : ℕ, c n * w ^ n).re :=
  (caratheodory_toeplitz_tfae c).out 1 4 rfl rfl

/-- Pairwise equivalence of positive definiteness of `caratheodoryExtension c` and existence of a
representing finite Borel measure on `Circle`. -/
theorem isPositiveDefiniteSub_caratheodoryExtension_iff_exists_measure (c : ℕ → ℂ) :
    IsPositiveDefiniteSub (caratheodoryExtension c) ↔
      ∃ μ : Measure Circle, IsFiniteMeasure μ ∧ μ.real univ = (c 0).re ∧
        ∀ n : ℕ, n ≠ 0 → c n = 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ :=
  (caratheodory_toeplitz_tfae c).out 2 3 rfl rfl

/-- Strengthened `∃!` measure characterization in the Carathéodory–Toeplitz theorem. -/
theorem isPositiveDefiniteSub_caratheodoryExtension_iff_existsUnique_measure (c : ℕ → ℂ) :
    IsPositiveDefiniteSub (caratheodoryExtension c) ↔
      ∃! μ : Measure Circle, IsFiniteMeasure μ ∧ μ.real univ = (c 0).re ∧
        ∀ n : ℕ, n ≠ 0 → c n = 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ := by
  rw [isPositiveDefiniteSub_caratheodoryExtension_iff_exists_measure]
  constructor
  · rintro ⟨μ, hμ, hmass, hmom⟩
    refine ⟨μ, ⟨hμ, hmass, hmom⟩, fun ν ⟨hν, hνmass, hνmom⟩ ↦ ?_⟩
    have h1 := @eq_half_smul_herglotzMeasure_caratheodoryExtension c μ hμ hmass hmom
    have h2 := @eq_half_smul_herglotzMeasure_caratheodoryExtension c ν hν hνmass hνmom
    exact h2.trans h1.symm
  · rintro ⟨μ, hμ, _⟩
    exact ⟨μ, hμ⟩

/-- Pairwise equivalence of positive definiteness of `caratheodoryExtension c` and convergence with
nonnegative real part of `∑' n : ℕ, c n * w ^ n` on `Metric.ball 0 1`. -/
theorem isPositiveDefiniteSub_caratheodoryExtension_iff_summable_re_nonneg (c : ℕ → ℂ) :
    IsPositiveDefiniteSub (caratheodoryExtension c) ↔
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        Summable (fun n : ℕ ↦ c n * w ^ n) ∧ 0 ≤ (∑' n : ℕ, c n * w ^ n).re :=
  (caratheodory_toeplitz_tfae c).out 2 4 rfl rfl

end CaratheodoryToeplitz

/-! ### Non-Vacuity and Sharpness Witnesses on `ℤ` -/

section Witnesses

/-- **Positive witness (Poisson kernel moment sequence).** For `r ∈ Set.Ico (0 : ℝ) 1`, the
symmetric geometric sequence `n ↦ ((r ^ n.natAbs : ℝ) : ℂ)` on `ℤ` is positive definite. -/
theorem isPositiveDefiniteSub_pow_natAbs {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    IsPositiveDefiniteSub (fun n : ℤ ↦ ((r ^ n.natAbs : ℝ) : ℂ)) := by
  rcases hr with ⟨hr0, hr1⟩
  let c : ℕ → ℂ := fun n ↦ if n = 0 then (1 / 2 : ℂ) else ((r ^ n : ℝ) : ℂ)
  have hext : caratheodoryExtension c = fun n : ℤ ↦ ((r ^ n.natAbs : ℝ) : ℂ) := by
    ext k
    by_cases hk0 : k = 0
    · subst hk0; simp [c]
    · have hkn : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
      by_cases hkpos : 0 < k
      · rw [caratheodoryExtension_def, ite_eq_right hk0, ite_eq_left hkpos]; simp [c, hkn]
      · rw [caratheodoryExtension_def, ite_eq_right hk0, ite_eq_right hkpos]; simp [c, hkn]
  rw [← hext, isPositiveDefiniteSub_caratheodoryExtension_iff_summable_re_nonneg]
  intro w hw
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr0]; nlinarith [norm_nonneg w]
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ ((r : ℂ) * w) ^ n) 1).mpr
    (hasSum_geometric_of_norm_lt_one hu)
  rw [Finset.sum_range_one, pow_zero] at h1
  have hden : 1 - (r : ℂ) * w ≠ 0 := fun h0 ↦ hu.ne' (by rw [← sub_eq_zero.mp h0, norm_one])
  have htarget : (1 - (r : ℂ) * w)⁻¹ - 1 =
      ((1 + (r : ℂ) * w) / (1 - (r : ℂ) * w)) / 2 - 1 / 2 := by field_simp [hden]; ring
  rw [htarget] at h1
  have h2 : HasSum (fun n : ℕ ↦ c (n + 1) * w ^ (n + 1))
      (((1 + (r : ℂ) * w) / (1 - (r : ℂ) * w)) / 2 - 1 / 2) :=
    h1.congr_fun fun n ↦ by simp [c, mul_pow]
  have hcsum : HasSum (fun n : ℕ ↦ c n * w ^ n)
      (((1 + (r : ℂ) * w) / (1 - (r : ℂ) * w)) / 2) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa [c, Finset.sum_range_one] using h2
  refine ⟨hcsum.summable, ?_⟩
  rw [hcsum.tsum_eq]
  have hu_ball : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hu
  have hp := le_re_herglotzRieszKernel (c := 0) (R := 1) (z := 1) (by simp) hu_ball
  simp only [sub_zero] at hp
  have hpos : 0 ≤ (1 - ‖(r : ℂ) * w‖) / (1 + ‖(r : ℂ) * w‖) :=
    div_nonneg (sub_nonneg.mpr hu.le) (by positivity)
  have hre : 0 ≤ ((1 + (r : ℂ) * w) / (1 - (r : ℂ) * w)).re := hpos.trans hp
  simpa [div_eq_mul_inv] using mul_nonneg hre (half_pos zero_lt_one).le

/-- Every principal Toeplitz matrix of `n ↦ ((r ^ n.natAbs : ℝ) : ℂ)` (`r ∈ Set.Ico 0 1`) is
positive semidefinite. -/
theorem posSemidef_principalToeplitz_pow_natAbs {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    (principalToeplitz (fun n : ℤ ↦ ((r ^ n.natAbs : ℝ) : ℂ)) N).PosSemidef :=
  (isPositiveDefiniteSub_iff_forall_posSemidef_principalToeplitz _).mp
    (isPositiveDefiniteSub_pow_natAbs hr) N

/-- Non-vacuity witness on `ℤ`: there exists a normalized positive-definite sequence on `ℤ` with
nonzero off-origin moments (`r = 1 / 2`). -/
theorem exists_isPositiveDefiniteSub_int_nontrivial :
    ∃ φ : ℤ → ℂ, IsPositiveDefiniteSub φ ∧ φ 0 = 1 ∧ φ 1 ≠ 0 := by
  refine ⟨fun n : ℤ ↦ (((1 / 2 : ℝ) ^ n.natAbs : ℝ) : ℂ),
    isPositiveDefiniteSub_pow_natAbs ⟨by norm_num, by norm_num⟩, by simp, ?_⟩
  norm_num

/-- **Negative witness (`N = 2` Toeplitz obstruction).** For the unbounded symmetric geometric
sequence `n ↦ (((2 : ℝ) ^ n.natAbs : ℝ) : ℂ)`, the `2 × 2` principal Toeplitz matrix
`[1, 2; 2, 1]` is not positive semidefinite. -/
theorem not_posSemidef_principalToeplitz_two_pow_natAbs :
    ¬ (principalToeplitz (fun n : ℤ ↦ (((2 : ℝ) ^ n.natAbs : ℝ) : ℂ)) 2).PosSemidef := by
  intro hpos
  have h := hpos.dotProduct_mulVec_nonneg ![1, -1]
  have hre := (Complex.nonneg_iff.mp h).1
  simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, principalToeplitz] at hre

/-- The sequence `n ↦ (((2 : ℝ) ^ n.natAbs : ℝ) : ℂ)` is not positive definite on `ℤ`. -/
theorem not_isPositiveDefiniteSub_two_pow_natAbs :
    ¬ IsPositiveDefiniteSub (fun n : ℤ ↦ (((2 : ℝ) ^ n.natAbs : ℝ) : ℂ)) := fun hpd ↦
  not_posSemidef_principalToeplitz_two_pow_natAbs
    ((isPositiveDefiniteSub_iff_forall_posSemidef_principalToeplitz _).mp hpd 2)

/-- Non-tautology witness on `ℤ`: Hermitian symmetry `φ (-n) = conj (φ n)` and strict positivity
`0 < (φ 0).re` at the origin do not imply `IsPositiveDefiniteSub φ`. -/
theorem exists_hermitian_pos_at_zero_not_isPositiveDefiniteSub_int :
    ∃ φ : ℤ → ℂ,
      (∀ n : ℤ, φ (-n) = conj (φ n)) ∧ 0 < (φ 0).re ∧ ¬ IsPositiveDefiniteSub φ := by
  refine ⟨fun n : ℤ ↦ (((2 : ℝ) ^ n.natAbs : ℝ) : ℂ), fun n ↦ ?_, by simp,
    not_isPositiveDefiniteSub_two_pow_natAbs⟩
  dsimp only
  rw [Int.natAbs_neg, conj_ofReal]

end Witnesses

end TauCeti

end
