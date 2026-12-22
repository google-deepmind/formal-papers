module

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Classical Indicator-Truncation Characteristics and Truncated Moments

Develops the classical indicator-truncation characteristics $(a, b, \nu)$ on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), their exact bijection with the smooth-truncation
`ProbabilityTheory.LevyTriplet`, and the radius-$h$ truncated characteristics $(a^{(h)}, b^{(h)})$:

1. **Indicator-truncation characteristics** (`ProbabilityTheory.InfDivCharacteristics`,
   `ProbabilityTheory.infDivExponent`, `ProbabilityTheory.infDivMeasure`): exact bijection with
   `ProbabilityTheory.LevyTriplet`, equality of characteristic exponents and infinitely divisible
   laws, and uniqueness of representation for `ProbabilityTheory.IsInfinitelyDivisible`.
2. **Truncated characteristics** (`ProbabilityTheory.modifiedCov`,
   `ProbabilityTheory.modifiedDrift`): radius-$h$ truncated covariance $a^{(h)}$ and adjusted drift
   $b^{(h)}$ with positive semidefiniteness, one-sided shift formulas across $h = 1$, and exact
   characteristic-exponent splitting at any truncation radius $h > 0$.

## Main declarations

* `ProbabilityTheory.InfDivCharacteristics`, `ProbabilityTheory.infDivExponent`,
  `ProbabilityTheory.InfDivCharacteristics.toLevyTriplet`,
  `ProbabilityTheory.LevyTriplet.toInfDivCharacteristics`,
  `ProbabilityTheory.levyKhintchineExponent_toLevyTriplet`,
  `ProbabilityTheory.infDivExponent_toInfDivCharacteristics`,
  `ProbabilityTheory.continuous_infDivExponent`, `ProbabilityTheory.infDivExponent_neg`,
  `ProbabilityTheory.infDivCharacteristics_eq_of_infDivExponent_eq`.
* `ProbabilityTheory.infDivMeasure`, `ProbabilityTheory.isProbabilityMeasure_infDivMeasure`,
  `ProbabilityTheory.isInfinitelyDivisible_infDivMeasure`,
  `ProbabilityTheory.charFun_infDivMeasure`, `ProbabilityTheory.infDivMeasure_eq_of_charFun`,
  `ProbabilityTheory.existsUnique_infDivCharacteristics_of_isInfinitelyDivisible`.
* `ProbabilityTheory.modifiedCov`, `ProbabilityTheory.modifiedCov_def`,
  `ProbabilityTheory.quadratic_modifiedCov`, `ProbabilityTheory.modifiedCov_posSemidef`.
* `ProbabilityTheory.modifiedDrift`, `ProbabilityTheory.modifiedDrift_def`,
  `ProbabilityTheory.modifiedDrift_eq_sub_of_le_one`,
  `ProbabilityTheory.modifiedDrift_eq_sub_lt_of_le_one`,
  `ProbabilityTheory.modifiedDrift_eq_add_of_one_lt`,
  `ProbabilityTheory.modifiedDrift_eq_add_le_of_one_lt`,
  `ProbabilityTheory.modifiedDrift_eq_self_of_one`,
  `ProbabilityTheory.infDivExponent_eq_truncated`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Classical indicator-truncation characteristics and `LevyTriplet` bijection -/

section Characteristics

variable {d : ℕ}

/-- Classical Lévy–Khintchine characteristics $(a, b, \nu)$ on $\mathbb{R}^d$ relative to the
unit-ball indicator truncation function $x \mapsto \mathbf{1}_{\{\|x\| \le 1\}}$. -/
@[ext]
structure InfDivCharacteristics (d : ℕ) where
  /-- The Gaussian covariance matrix $a \in \mathbb{R}^{d \times d}$. -/
  cov : Matrix (Fin d) (Fin d) ℝ
  /-- Positive semidefiniteness of the Gaussian covariance matrix $a$. -/
  cov_posSemidef : cov.PosSemidef
  /-- The drift vector $b \in \mathbb{R}^d$ under unit-ball indicator truncation. -/
  drift : EuclideanSpace ℝ (Fin d)
  /-- The Lévy jump intensity measure $\nu$ on $\mathbb{R}^d$. -/
  levyMeasure : Measure (EuclideanSpace ℝ (Fin d))
  /-- Proof that `levyMeasure` is a Lévy measure. -/
  isLevyMeasure : IsLevyMeasure levyMeasure

/-- The classical Lévy–Khintchine characteristic exponent $\psi_c(u)$ of
`c : InfDivCharacteristics d` using unit-ball indicator truncation
$\mathbf{1}_{\{\|x\| \le 1\}}$. -/
def infDivExponent (c : InfDivCharacteristics d) (u : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.I * (⟪u, c.drift⟫ : ℂ) -
    (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ c.cov.mulVec u.ofLp : ℝ) : ℂ) +
    ∫ x, (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
      Complex.I * (⟪u, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)) ∂c.levyMeasure

/-- Defining equation for `ProbabilityTheory.infDivExponent`. -/
theorem infDivExponent_def (c : InfDivCharacteristics d) (u : EuclideanSpace ℝ (Fin d)) :
    infDivExponent c u =
      Complex.I * (⟪u, c.drift⟫ : ℂ) -
        (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ c.cov.mulVec u.ofLp : ℝ) : ℂ) +
        ∫ x, (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
          Complex.I * (⟪u, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)) ∂c.levyMeasure := by rfl

@[simp, grind =]
theorem infDivExponent_zero (c : InfDivCharacteristics d) : infDivExponent c 0 = 0 := by
  simp [infDivExponent_def]

private lemma integrable_truncDiff {ν : Measure (Euc d)} (hν : IsLevyMeasure ν) :
    Integrable (fun x : Euc d ↦
      ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) • x) ν := by
  have h1 : Measurable fun x : Euc d ↦ if ‖x‖ ≤ 1 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const measurable_const
  have h2 : Measurable fun x : Euc d ↦ 1 / (1 + ‖x‖ ^ 2) :=
    (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun x ↦ (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne').measurable
  have hm : Measurable fun x : Euc d ↦
      ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) • x :=
    (h1.sub h2).smul measurable_id
  refine hν.integrable_min_one_norm_sq.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hden : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hx : ‖x‖ ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), min_eq_right (by nlinarith [norm_nonneg x]),
      show 1 - 1 / (1 + ‖x‖ ^ 2) = ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) by field_simp [hden.ne']; ring,
      abs_of_nonneg (by positivity)]
    exact (mul_le_mul (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖x‖]))
      hx (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
  · have hlt : 1 < ‖x‖ := not_le.mp hx
    rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim), zero_sub, abs_neg,
      abs_of_pos (by positivity), min_eq_left (by nlinarith), one_div, inv_mul_eq_div,
      div_le_one hden]
    nlinarith [sq_nonneg (‖x‖ - 1)]

private lemma integrable_truncDiff_inner {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    (u : Euc d) :
    Integrable (fun x : Euc d ↦
      ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) * ⟪u, x⟫) ν := by
  simpa [innerSL_apply_apply, real_inner_smul_right] using
    (innerSL ℝ (E := Euc d) u).integrable_comp (integrable_truncDiff hν)

private lemma inner_integral_truncDiff {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    (u : Euc d) :
    ⟪u, ∫ x, ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) • x ∂ν⟫ =
      ∫ x, ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) * ⟪u, x⟫ ∂ν := by
  simpa [innerSL_apply_apply, real_inner_smul_right] using
    ((innerSL ℝ (E := Euc d) u).integral_comp_comm (integrable_truncDiff hν)).symm

private lemma integrable_infDivKernel {ν : Measure (Euc d)} (hν : IsLevyMeasure ν) (u : Euc d) :
    Integrable (fun x : Euc d ↦
      Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
        Complex.I * (⟪u, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)) ν := by
  have h1 := integrable_levyKhintchineKernel hν u
  have h2 : Integrable (fun x : Euc d ↦
      Complex.I * (((((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) *
        ⟪u, x⟫ : ℝ) : ℂ))) ν :=
    (integrable_truncDiff_inner hν u).ofReal.const_mul Complex.I
  convert h1.sub h2 using 1
  ext x
  dsimp only [Pi.sub_apply]
  rw [levyKhintchineKernel_def, real_inner_comm x u]
  split_ifs <;> push_cast <;> ring

/-- Convert classical indicator-truncation characteristics `c : InfDivCharacteristics d` to the
canonical smooth-truncation `LevyTriplet d`. -/
def InfDivCharacteristics.toLevyTriplet (c : InfDivCharacteristics d) : LevyTriplet d where
  drift := c.drift -
    ∫ x, ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) • x ∂c.levyMeasure
  cov := c.cov
  cov_posSemidef := c.cov_posSemidef
  levyMeasure := c.levyMeasure
  isLevyMeasure := c.isLevyMeasure

@[simp, grind =]
theorem InfDivCharacteristics.toLevyTriplet_drift (c : InfDivCharacteristics d) :
    c.toLevyTriplet.drift = c.drift -
      ∫ x, ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) • x ∂c.levyMeasure := by rfl

@[simp, grind =]
theorem InfDivCharacteristics.toLevyTriplet_cov (c : InfDivCharacteristics d) :
    c.toLevyTriplet.cov = c.cov := by rfl

@[simp, grind =]
theorem InfDivCharacteristics.toLevyTriplet_levyMeasure (c : InfDivCharacteristics d) :
    c.toLevyTriplet.levyMeasure = c.levyMeasure := by rfl

/-- Convert a smooth-truncation `LevyTriplet d` to classical indicator-truncation
`InfDivCharacteristics d`. -/
def LevyTriplet.toInfDivCharacteristics (τ : LevyTriplet d) : InfDivCharacteristics d where
  cov := τ.cov
  cov_posSemidef := τ.cov_posSemidef
  drift := τ.drift +
    ∫ x, ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) • x ∂τ.levyMeasure
  levyMeasure := τ.levyMeasure
  isLevyMeasure := τ.isLevyMeasure

@[simp, grind =]
theorem LevyTriplet.toInfDivCharacteristics_cov (τ : LevyTriplet d) :
    τ.toInfDivCharacteristics.cov = τ.cov := by rfl

@[simp, grind =]
theorem LevyTriplet.toInfDivCharacteristics_drift (τ : LevyTriplet d) :
    τ.toInfDivCharacteristics.drift = τ.drift +
      ∫ x, ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) • x ∂τ.levyMeasure := by rfl

@[simp, grind =]
theorem LevyTriplet.toInfDivCharacteristics_levyMeasure (τ : LevyTriplet d) :
    τ.toInfDivCharacteristics.levyMeasure = τ.levyMeasure := by rfl

@[simp, grind =]
theorem InfDivCharacteristics.toInfDivCharacteristics_toLevyTriplet
    (c : InfDivCharacteristics d) :
    c.toLevyTriplet.toInfDivCharacteristics = c := by ext : 1 <;> simp

@[simp, grind =]
theorem LevyTriplet.toLevyTriplet_toInfDivCharacteristics (τ : LevyTriplet d) :
    τ.toInfDivCharacteristics.toLevyTriplet = τ := by ext : 1 <;> simp

/-- Exact equality between `levyKhintchineExponent c.toLevyTriplet` and `infDivExponent c`. -/
theorem levyKhintchineExponent_toLevyTriplet (c : InfDivCharacteristics d) :
    levyKhintchineExponent c.toLevyTriplet = infDivExponent c := by
  funext u
  have hid_in : ⟪∫ x, ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) • x
      ∂c.levyMeasure, u⟫ =
      ∫ x, ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) * ⟪u, x⟫ ∂c.levyMeasure := by
    rw [real_inner_comm]
    exact inner_integral_truncDiff c.isLevyMeasure u
  rw [levyKhintchineExponent_def, infDivExponent_def, InfDivCharacteristics.toLevyTriplet_drift,
    InfDivCharacteristics.toLevyTriplet_cov, InfDivCharacteristics.toLevyTriplet_levyMeasure,
    inner_sub_left, real_inner_comm c.drift u, hid_in]
  have h1 := integrable_levyKhintchineKernel c.isLevyMeasure u
  have h2 : Integrable (fun x : Euc d ↦
      Complex.I * (((((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) *
        ⟪u, x⟫ : ℝ) : ℂ))) c.levyMeasure :=
    (integrable_truncDiff_inner c.isLevyMeasure u).ofReal.const_mul Complex.I
  have hsub : (∫ x, levyKhintchineKernel u x ∂c.levyMeasure) -
      Complex.I * ((∫ x, ((if ‖x‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖x‖ ^ 2)) *
        ⟪u, x⟫ ∂c.levyMeasure : ℝ) : ℂ) =
      ∫ x, (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
        Complex.I * (⟪u, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)) ∂c.levyMeasure := by
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [levyKhintchineKernel_def, real_inner_comm x u]
    split_ifs <;> push_cast <;> ring
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  linear_combination hsub

/-- Exact equality between `infDivExponent τ.toInfDivCharacteristics` and
`levyKhintchineExponent τ`. -/
theorem infDivExponent_toInfDivCharacteristics (τ : LevyTriplet d) :
    infDivExponent τ.toInfDivCharacteristics = levyKhintchineExponent τ := by
  rw [← levyKhintchineExponent_toLevyTriplet, LevyTriplet.toLevyTriplet_toInfDivCharacteristics]

/-- Continuity of `infDivExponent c`. -/
@[fun_prop]
theorem continuous_infDivExponent (c : InfDivCharacteristics d) :
    Continuous (infDivExponent c) := by
  rw [← levyKhintchineExponent_toLevyTriplet]
  exact continuous_levyKhintchineExponent c.toLevyTriplet

/-- Hermitian symmetry of `infDivExponent c`. -/
theorem infDivExponent_neg (c : InfDivCharacteristics d) (u : EuclideanSpace ℝ (Fin d)) :
    infDivExponent c (-u) = star (infDivExponent c u) := by
  rw [← levyKhintchineExponent_toLevyTriplet]
  have h1 := levyKhintchineExponent_ofInfinitelyDivisible
    (isInfinitelyDivisible_levyKhintchineSemigroup c.toLevyTriplet 1)
  rw [ofInfinitelyDivisible_levyKhintchineSemigroup_one] at h1
  rw [h1]
  exact (isInfinitelyDivisible_levyKhintchineSemigroup c.toLevyTriplet 1).logCharFun_neg u

/-- Injectivity of `infDivExponent` on `InfDivCharacteristics d`. -/
theorem infDivCharacteristics_eq_of_infDivExponent_eq {c₁ c₂ : InfDivCharacteristics d}
    (h : infDivExponent c₁ = infDivExponent c₂) : c₁ = c₂ := by
  have hτ : c₁.toLevyTriplet = c₂.toLevyTriplet :=
    levyTriplet_eq_of_levyKhintchineExponent_eq <| by
      rw [levyKhintchineExponent_toLevyTriplet, levyKhintchineExponent_toLevyTriplet, h]
  simpa using congrArg LevyTriplet.toInfDivCharacteristics hτ

/-- The infinitely divisible probability measure on $\mathbb{R}^d$ associated with classical
characteristics `c : InfDivCharacteristics d`. -/
def infDivMeasure (c : InfDivCharacteristics d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  levyKhintchineSemigroup c.toLevyTriplet 1

/-- Defining equation for `ProbabilityTheory.infDivMeasure`. -/
theorem infDivMeasure_def (c : InfDivCharacteristics d) :
    infDivMeasure c = levyKhintchineSemigroup c.toLevyTriplet 1 := by rfl

instance isProbabilityMeasure_infDivMeasure (c : InfDivCharacteristics d) :
    IsProbabilityMeasure (infDivMeasure c) :=
  isProbabilityMeasure_levyKhintchineSemigroup c.toLevyTriplet 1

/-- Every `infDivMeasure c` is infinitely divisible. -/
theorem isInfinitelyDivisible_infDivMeasure (c : InfDivCharacteristics d) :
    IsInfinitelyDivisible (infDivMeasure c) :=
  isInfinitelyDivisible_levyKhintchineSemigroup c.toLevyTriplet 1

/-- Characteristic function formula for `infDivMeasure c`. -/
theorem charFun_infDivMeasure (c : InfDivCharacteristics d)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (infDivMeasure c) u = Complex.exp (infDivExponent c u) := by
  rw [infDivMeasure_def, charFun_levyKhintchineSemigroup, levyKhintchineExponent_toLevyTriplet]
  simp

/-- Uniqueness characterization of `infDivMeasure c` via characteristic functions. -/
theorem infDivMeasure_eq_of_charFun {c : InfDivCharacteristics d}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (h : ∀ u, charFun μ u = Complex.exp (infDivExponent c u)) :
    μ = infDivMeasure c :=
  Measure.ext_of_charFun <| funext fun u ↦ (h u).trans (charFun_infDivMeasure c u).symm

/-- Every infinitely divisible probability measure on $\mathbb{R}^d$ has unique classical
indicator-truncation characteristics `c : InfDivCharacteristics d`. -/
theorem existsUnique_infDivCharacteristics_of_isInfinitelyDivisible
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) :
    ∃! c : InfDivCharacteristics d, μ = infDivMeasure c := by
  obtain ⟨τ, hτ, huniq⟩ := existsUnique_levyTriplet_of_isInfinitelyDivisible hμ
  refine ⟨τ.toInfDivCharacteristics, ?_, fun c hc ↦ ?_⟩
  · simpa [infDivMeasure_def] using hτ
  · simpa using congrArg LevyTriplet.toInfDivCharacteristics (huniq c.toLevyTriplet hc)

end Characteristics

/-! ### Truncated characteristics $a^{(h)}$ and $b^{(h)}$ -/

section TruncatedCharacteristics

variable {d : ℕ}

private lemma integrableOn_norm_sq_ball {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    (h : ℝ) : IntegrableOn (fun x : Euc d ↦ ‖x‖ ^ 2) {x | ‖x‖ < h} ν := by
  have hm : MeasurableSet {x : Euc d | ‖x‖ < h} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  refine ((hν.integrable_min_one_norm_sq.const_mul (max 1 (h ^ 2))).restrict).mono'
    (continuous_norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg x])]
    exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
  · have hlt : 1 < ‖x‖ := not_le.mp hx1
    rw [min_eq_left (by nlinarith), mul_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx.le 2).trans (le_max_right _ _)

private lemma integrableOn_coord_mul {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    (h : ℝ) (i j : Fin d) :
    IntegrableOn (fun x : Euc d ↦ x i * x j) {x | ‖x‖ < h} ν := by
  refine (integrableOn_norm_sq_ball hν h).mono'
    ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm

private lemma integrable_modifiedDrift_shift {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    {h : ℝ} (hh : 0 < h) :
    Integrable (fun x : Euc d ↦
      ((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) • x) ν := by
  let m : ℝ := min h 1
  let M : ℝ := max h 1
  have hm : 0 < m := lt_min hh zero_lt_one
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h1 : Measurable fun x : Euc d ↦ if ‖x‖ < h then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
      measurable_const measurable_const
  have h2 : Measurable fun x : Euc d ↦ if ‖x‖ ≤ 1 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const measurable_const
  have hmeas : Measurable fun x : Euc d ↦
      ((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) • x :=
    (h1.sub h2).smul measurable_id
  refine (hν.integrable_min_one_norm_sq.const_mul (M / m ^ 2)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hlt : ‖x‖ < m
  · simp only [hlt.trans_le (min_le_left _ _), ↓reduceIte, hlt.le.trans (min_le_right _ _),
      sub_self, abs_zero, zero_mul]
    positivity
  · have hge : m ≤ ‖x‖ := not_lt.mp hlt
    by_cases hgt : M < ‖x‖
    · simp only [not_lt.mpr ((le_max_left h 1).trans hgt.le), ↓reduceIte,
        not_le.mpr ((le_max_right h 1).trans_lt hgt), sub_self, abs_zero, zero_mul]
      positivity
    · have hle : ‖x‖ ≤ M := not_lt.mp hgt
      have habs : |(if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have hmin : m ^ 2 ≤ min (1 : ℝ) (‖x‖ ^ 2) :=
        le_min (by nlinarith [min_le_right h 1]) (pow_le_pow_left₀ hm.le hge 2)
      calc |(if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)| * ‖x‖
          ≤ 1 * M := mul_le_mul habs hle (norm_nonneg _) zero_le_one
        _ = (M / m ^ 2) * m ^ 2 := by field_simp [hm.ne']
        _ ≤ (M / m ^ 2) * min (1 : ℝ) (‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hmin (div_nonneg hM.le (sq_nonneg _))

private lemma integrable_modifiedDrift_shift_inner {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    {h : ℝ} (hh : 0 < h) (u : Euc d) :
    Integrable (fun x : Euc d ↦
      ((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) * ⟪u, x⟫) ν := by
  simpa [innerSL_apply_apply, real_inner_smul_right] using
    (innerSL ℝ (E := Euc d) u).integrable_comp (integrable_modifiedDrift_shift hν hh)

private lemma inner_integral_modifiedDrift_shift {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    {h : ℝ} (hh : 0 < h) (u : Euc d) :
    ⟪u, ∫ x, ((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) • x ∂ν⟫ =
      ∫ x, ((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) * ⟪u, x⟫ ∂ν := by
  simpa [innerSL_apply_apply, real_inner_smul_right] using
    ((innerSL ℝ (E := Euc d) u).integral_comp_comm
      (integrable_modifiedDrift_shift hν hh)).symm

/-- The truncated covariance matrix $a^{(h)}$ at radius $h > 0$:
$a^{(h)}_{ij} = a_{ij} + \int_{\|x\| < h} x_i x_j \, \nu(\mathrm{d}x)$. -/
def modifiedCov (c : InfDivCharacteristics d) (h : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  c.cov + Matrix.of fun i j ↦ ∫ x in {x | ‖x‖ < h}, x i * x j ∂c.levyMeasure

/-- Defining equation for `ProbabilityTheory.modifiedCov`. -/
theorem modifiedCov_def (c : InfDivCharacteristics d) (h : ℝ) :
    modifiedCov c h =
      c.cov + Matrix.of fun i j ↦ ∫ x in {x | ‖x‖ < h}, x i * x j ∂c.levyMeasure := by rfl

/-- Quadratic form evaluation of `modifiedCov c h` for any $h \in \mathbb{R}$. -/
theorem quadratic_modifiedCov (c : InfDivCharacteristics d) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ (modifiedCov c h).mulVec u.ofLp =
      u.ofLp ⬝ᵥ c.cov.mulVec u.ofLp +
        ∫ x in {x | ‖x‖ < h}, ⟪u, x⟫ ^ 2 ∂c.levyMeasure := by
  rw [modifiedCov_def, Matrix.add_mulVec, dotProduct_add]
  congr 1
  have hint := integrableOn_coord_mul c.isLevyMeasure h
  have hsum :
      u.ofLp ⬝ᵥ (Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂c.levyMeasure).mulVec u.ofLp =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x in {x | ‖x‖ < h}, (u i * u j) * (x i * x j) ∂c.levyMeasure := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_mul_const, ← integral_const_mul]
    exact setIntegral_congr_fun
      (isOpen_lt continuous_norm continuous_const).measurableSet fun x _ ↦ by ring
  rw [hsum]
  simp_rw [← integral_finsetSum _ fun j _ ↦ (hint _ j).const_mul _]
  rw [← integral_finsetSum _ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (u i * u j)]
  refine setIntegral_congr_fun
    (isOpen_lt continuous_norm continuous_const).measurableSet fun x _ ↦ ?_
  rw [PiLp.inner_apply, sq]
  simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of the truncated covariance matrix `modifiedCov c h`. -/
theorem modifiedCov_posSemidef (c : InfDivCharacteristics d) (h : ℝ) :
    (modifiedCov c h).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, modifiedCov_def, Matrix.add_apply,
      Matrix.of_apply]
    have hsym : c.cov j i = c.cov i j := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun c.cov_posSemidef.isHermitian.eq i) j
    rw [hsym]
    congr 1
    exact setIntegral_congr_fun
      (isOpen_lt continuous_norm continuous_const).measurableSet fun x _ ↦ mul_comm _ _
  · have hq := quadratic_modifiedCov c h (WithLp.toLp 2 u)
    simp only [star_trivial] at hq ⊢
    rw [hq]
    have hcov : 0 ≤ u ⬝ᵥ c.cov.mulVec u := by
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp c.cov_posSemidef).2 u
    exact add_nonneg hcov (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The adjusted drift vector $b^{(h)}$ at truncation radius $h > 0$:
$b^{(h)} = b + \int (\mathbf{1}_{\{\|x\| < h\}} - \mathbf{1}_{\{\|x\| \le 1\}}) x \,
\nu(\mathrm{d}x)$. -/
def modifiedDrift (c : InfDivCharacteristics d) (h : ℝ) : EuclideanSpace ℝ (Fin d) :=
  c.drift + ∫ x, ((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) • x
    ∂c.levyMeasure

/-- Defining equation for `ProbabilityTheory.modifiedDrift`. -/
theorem modifiedDrift_def (c : InfDivCharacteristics d) (h : ℝ) :
    modifiedDrift c h =
      c.drift + ∫ x, ((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) • x
        ∂c.levyMeasure := by rfl

/-- For $h \le 1$, `modifiedDrift c h` equals
$b - \int_{h \le \|x\| \le 1} x\,\nu(\mathrm{d}x)$. -/
theorem modifiedDrift_eq_sub_of_le_one (c : InfDivCharacteristics d) {h : ℝ} (hh1 : h ≤ 1) :
    modifiedDrift c h = c.drift - ∫ x in {x | h ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂c.levyMeasure := by
  rw [modifiedDrift_def, sub_eq_add_neg]
  congr 1
  have hm : MeasurableSet {x : Euc d | h ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  rw [← integral_neg, ← integral_indicator hm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx1 : x ∈ {x : Euc d | h ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  · rw [Set.indicator_of_mem hx1]
    simp only [Set.mem_ofPred_eq] at hx1
    simp [not_lt.mpr hx1.1, hx1.2]
  · rw [Set.indicator_of_notMem hx1]
    by_cases hlt : ‖x‖ < h
    · simp [hlt, hlt.le.trans hh1]
    · simp [hlt, show ¬ ‖x‖ ≤ 1 from fun h1 ↦ hx1 ⟨not_lt.mp hlt, h1⟩]

/-- For $h \le 1$ with $\nu(\{\|x\| = h\}) = 0$, `modifiedDrift c h` equals
$b - \int_{h < \|x\| \le 1} x\,\nu(\mathrm{d}x)$. -/
theorem modifiedDrift_eq_sub_lt_of_le_one (c : InfDivCharacteristics d) {h : ℝ} (hh1 : h ≤ 1)
    (h_cont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    modifiedDrift c h = c.drift - ∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂c.levyMeasure := by
  rw [modifiedDrift_eq_sub_of_le_one c hh1]
  congr 1
  refine setIntegral_congr_set (ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) h_cont))
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra hne
  exact hx ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩

/-- For $1 < h$, `modifiedDrift c h` equals $b + \int_{1 < \|x\| < h} x\,\nu(\mathrm{d}x)$. -/
theorem modifiedDrift_eq_add_of_one_lt (c : InfDivCharacteristics d) {h : ℝ} (hh1 : 1 < h) :
    modifiedDrift c h = c.drift + ∫ x in {x | 1 < ‖x‖ ∧ ‖x‖ < h}, x ∂c.levyMeasure := by
  rw [modifiedDrift_def]
  congr 1
  have hm : MeasurableSet {x : Euc d | 1 < ‖x‖ ∧ ‖x‖ < h} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  rw [← integral_indicator hm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ {x : Euc d | 1 < ‖x‖ ∧ ‖x‖ < h}
  · rw [Set.indicator_of_mem hx]
    simp only [Set.mem_ofPred_eq] at hx
    simp [hx.2, not_le.mpr hx.1]
  · rw [Set.indicator_of_notMem hx]
    by_cases hlt : ‖x‖ < h
    · simp [hlt, not_lt.mp fun h1 ↦ hx ⟨h1, hlt⟩]
    · simp [hlt, not_le.mpr (hh1.trans_le (not_lt.mp hlt))]

/-- For $1 < h$ with $\nu(\{\|x\| = h\}) = 0$, `modifiedDrift c h` equals
$b + \int_{1 < \|x\| \le h} x\,\nu(\mathrm{d}x)$. -/
theorem modifiedDrift_eq_add_le_of_one_lt (c : InfDivCharacteristics d) {h : ℝ} (hh1 : 1 < h)
    (h_cont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    modifiedDrift c h = c.drift + ∫ x in {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂c.levyMeasure := by
  rw [modifiedDrift_eq_add_of_one_lt c hh1]
  congr 1
  refine setIntegral_congr_set (ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) h_cont))
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra hne
  exact hx ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩⟩

/-- At $h = 1$ with $\nu(\{\|x\| = 1\}) = 0$, `modifiedDrift c 1 = c.drift`. -/
theorem modifiedDrift_eq_self_of_one (c : InfDivCharacteristics d)
    (h_cont : c.levyMeasure {x | ‖x‖ = 1} = 0) :
    modifiedDrift c 1 = c.drift := by
  rw [modifiedDrift_eq_sub_lt_of_le_one c le_rfl h_cont]
  have hemp : {x : Euc d | (1 : ℝ) < ‖x‖ ∧ ‖x‖ ≤ 1} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    exact id
  simp [hemp]

private lemma norm_cexp_I_mul_sub_one_sub_linear_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by
  wlog hθ : 0 ≤ θ generalizing θ
  · have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) - 1 -
        Complex.I * ((-θ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) := by
      simp [← Complex.exp_conj]; ring
    rw [← hconj, RCLike.norm_conj, ← neg_sq θ]
    exact this (-θ) (by linarith)
  let f : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ)
  let f' : ℝ → ℂ := fun y ↦ Complex.I * (Complex.exp (Complex.I * (y : ℂ)) - 1)
  have hf : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
        (Complex.exp (Complex.I * (x : ℂ)) * Complex.I) x :=
      ((hasDerivAt_const x Complex.I).mul Complex.ofRealCLM.hasDerivAt).congr_deriv
        (by simp) |>.cexp
    have h2 : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x :=
      (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).congr_deriv (by simp)
    exact ((h1.sub_const 1).sub h2).congr_deriv (by dsimp only [f']; ring)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (B := fun y : ℝ ↦ y ^ 2 / 2)
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
    (by simp [f]) (fun x ↦ by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
    (fun x hx ↦ by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)).trans_eq
        (by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]))
    ⟨hθ, le_rfl⟩

private lemma integrableOn_smallJumpKernel {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    (h : ℝ) (u : Euc d) :
    IntegrableOn (fun x : Euc d ↦
      Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 - Complex.I * (⟪u, x⟫ : ℂ))
      {x | ‖x‖ < h} ν := by
  refine ((integrableOn_norm_sq_ball hν h).const_mul (‖u‖ ^ 2 / 2)).mono'
    (by fun_prop : Continuous fun x : Euc d ↦
      Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 - Complex.I * (⟪u, x⟫ : ℂ)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hcs : ⟪u, x⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← sq_abs ⟪u, x⟫, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) 2
  exact (norm_cexp_I_mul_sub_one_sub_linear_le ⟪u, x⟫).trans
    (by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖x‖])

private lemma integrableOn_bigJumpKernel {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    {h : ℝ} (hh : 0 < h) (u : Euc d) :
    IntegrableOn (fun x : Euc d ↦ Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1)
      {x | h ≤ ‖x‖} ν := by
  have := hν.isFiniteMeasure_restrict_norm_ge hh
  refine Integrable.of_bound
    (by fun_prop : Continuous fun x : Euc d ↦
      Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1).aestronglyMeasurable
    2 (ae_of_all _ fun x ↦ ?_)
  calc ‖Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1‖
      ≤ ‖Complex.exp (Complex.I * (⟪u, x⟫ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num

/-- Exact splitting of `infDivExponent c u` at any truncation radius $h > 0$:
$\psi_c(u) = i \langle u, b^{(h)} \rangle - \frac{1}{2} \langle u, a u \rangle +
\int_{\|x\| < h} (e^{i\langle u, x\rangle} - 1 - i\langle u, x\rangle)\,\nu(\mathrm{d}x) +
\int_{\|x\| \ge h} (e^{i\langle u, x\rangle} - 1)\,\nu(\mathrm{d}x)$. -/
theorem infDivExponent_eq_truncated (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (u : EuclideanSpace ℝ (Fin d)) :
    infDivExponent c u =
      Complex.I * (⟪u, modifiedDrift c h⟫ : ℂ) -
        (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ c.cov.mulVec u.ofLp : ℝ) : ℂ) +
        ∫ x in {x | ‖x‖ < h},
          (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 - Complex.I * (⟪u, x⟫ : ℂ))
          ∂c.levyMeasure +
        ∫ x in {x | h ≤ ‖x‖},
          (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) ∂c.levyMeasure := by
  have hm : MeasurableSet {x : Euc d | ‖x‖ < h} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hcompl : {x : Euc d | h ≤ ‖x‖} = {x : Euc d | ‖x‖ < h}ᶜ := by
    ext x; simp [not_lt]
  have hker := integrable_infDivKernel c.isLevyMeasure u
  have hshift := integrable_modifiedDrift_shift_inner c.isLevyMeasure hh u
  have hshiftC : Integrable (fun x : Euc d ↦
      Complex.I * (((((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) *
        ⟪u, x⟫ : ℝ) : ℂ))) c.levyMeasure :=
    hshift.ofReal.const_mul Complex.I
  have hsplit := integral_add_compl hm (Integrable.sub hker hshiftC)
  have hlt : ∫ x in {x | ‖x‖ < h},
      ((Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
        Complex.I * (⟪u, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)) -
      Complex.I * (((((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) *
        ⟪u, x⟫ : ℝ) : ℂ))) ∂c.levyMeasure =
      ∫ x in {x | ‖x‖ < h},
        (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 - Complex.I * (⟪u, x⟫ : ℂ))
        ∂c.levyMeasure := by
    refine setIntegral_congr_fun hm fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hx).elim)]
    split_ifs <;> push_cast <;> ring
  have hge : ∫ x in {x | ‖x‖ < h}ᶜ,
      ((Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
        Complex.I * (⟪u, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)) -
      Complex.I * (((((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) *
        ⟪u, x⟫ : ℝ) : ℂ))) ∂c.levyMeasure =
      ∫ x in {x | h ≤ ‖x‖},
        (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) ∂c.levyMeasure := by
    rw [← hcompl]
    refine setIntegral_congr_fun (hcompl ▸ hm.compl) fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [ite_eq_right_iff.mpr (fun h' ↦ (not_le.mpr h' hx).elim)]
    split_ifs <;> push_cast <;> ring
  have hid : (∫ x,
      (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
        Complex.I * (⟪u, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)) ∂c.levyMeasure) -
      Complex.I * ((∫ x,
        ((if ‖x‖ < h then (1 : ℝ) else 0) - (if ‖x‖ ≤ 1 then 1 else 0)) * ⟪u, x⟫
        ∂c.levyMeasure : ℝ) : ℂ) =
      (∫ x in {x | ‖x‖ < h},
        (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 - Complex.I * (⟪u, x⟫ : ℂ))
        ∂c.levyMeasure) +
      ∫ x in {x | h ≤ ‖x‖},
        (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) ∂c.levyMeasure := by
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub hker hshiftC]
    exact hsplit.symm.trans (congrArg₂ (· + ·) hlt hge)
  rw [infDivExponent_def, modifiedDrift_def, inner_add_right,
    inner_integral_modifiedDrift_shift c.isLevyMeasure hh u]
  simp only [Complex.ofReal_add]
  linear_combination hid

end TruncatedCharacteristics

end ProbabilityTheory
