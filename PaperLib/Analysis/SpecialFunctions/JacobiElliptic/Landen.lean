module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition.Basic

/-!
# Landen's Transformation for Real Jacobi Elliptic Functions

For a real elliptic modulus `k` with `k ^ 2 < 1`, this module develops the complementary modulus
`k' = √(1 - k ^ 2)`, the elliptic nome `q(k) = exp(-π K(k') / K(k))`, the descending and ascending
Landen modulus maps

* `landenDescModulus k₁ = (1 - k'₁) / (1 + k'₁)` with `k'₁ = √(1 - k₁ ^ 2)`,
* `landenAscModulus k = 2 * √k / (1 + k)`,

and Landen's quadratic transformation for Legendre's complete integral `K`, the elliptic nome `q`,
the Jacobi elliptic functions `sn`, `cn`, `dn`, and the Jacobi amplitude `am`.

## Main declarations

* `JacobiElliptic.complementaryModulus`: the complementary modulus `√(1 - k ^ 2)`.
* `JacobiElliptic.ellipticNome`: the elliptic nome `exp(-π K(k') / K(k))`.
* `JacobiElliptic.landenDescModulus`, `JacobiElliptic.landenAscModulus`: the descending
  and ascending Landen modulus transformations, mutually inverse on `[0, 1]`.
* `JacobiElliptic.legendreK_landenDescModulus`,
  `JacobiElliptic.legendreK_complementaryModulus_landenDescModulus`,
  `JacobiElliptic.legendreK_landenAscModulus`,
  `JacobiElliptic.legendreK_complementaryModulus_landenAscModulus`: Landen's quarter-period
  transformation formulas in descending and ascending forms.
* `JacobiElliptic.ellipticNome_landenDescModulus`,
  `JacobiElliptic.ellipticNome_complementaryModulus_eq_sq`: squaring of the elliptic nome under
  Landen's transformation.
* `JacobiElliptic.jacobiSn_sub_legendreK`, `JacobiElliptic.jacobiCn_sub_legendreK`,
  `JacobiElliptic.jacobiDn_sub_legendreK`, `JacobiElliptic.jacobiSn_add_legendreK`,
  `JacobiElliptic.jacobiCn_add_legendreK`, `JacobiElliptic.jacobiDn_add_legendreK`: quarter-period
  shift identities for `sn`, `cn`, and `dn`.
* `JacobiElliptic.jacobiSn_landenDescModulus`, `JacobiElliptic.jacobiCn_landenDescModulus`,
  `JacobiElliptic.jacobiDn_landenDescModulus`: Landen's transformation for `sn`, `cn`, and `dn`.
* `JacobiElliptic.jacobiAm_landenDescModulus`,
  `JacobiElliptic.arcsin_landenDescModulus_mul_jacobiSn`,
  `JacobiElliptic.jacobiAm_eq_half_add_arcsin`: Landen's amplitude sum identity, oscillatory
  amplitude difference identity, and two-term amplitude recurrence.

## References

* Luc Haine, *On a generalization of Jacobi's elegantissima*, arXiv:2305.06717 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Real

namespace JacobiElliptic

open Real Set TauCeti.Real

/-! ### Complementary modulus, elliptic nome, and Landen moduli -/

section Moduli

/-- The **complementary elliptic modulus** `k' = √(1 - k ^ 2)` of a real modulus `k`. For
`k ^ 2 ≤ 1` it satisfies `k ^ 2 + k' ^ 2 = 1`; for `k ^ 2 > 1` it takes the real square-root
value `0`. -/
@[expose] def complementaryModulus (k : ℝ) : ℝ := √(1 - k ^ 2)

/-- Defining formula for `complementaryModulus`. -/
theorem complementaryModulus_def (k : ℝ) : complementaryModulus k = √(1 - k ^ 2) := rfl

@[simp, grind =]
theorem complementaryModulus_zero : complementaryModulus 0 = 1 := by simp [complementaryModulus_def]

@[simp, grind =]
theorem complementaryModulus_one : complementaryModulus 1 = 0 := by simp [complementaryModulus_def]

/-- Complementary modulus at `-1` is `0`. -/
theorem complementaryModulus_neg_one : complementaryModulus (-1) = 0 := by
  simp [complementaryModulus_def]

@[simp, grind =]
theorem complementaryModulus_neg (k : ℝ) : complementaryModulus (-k) = complementaryModulus k := by
  simp [complementaryModulus_def]

@[simp, grind =]
theorem complementaryModulus_abs (k : ℝ) : complementaryModulus |k| = complementaryModulus k := by
  simp [complementaryModulus_def]

/-- The complementary modulus is nonnegative for every real `k`. -/
theorem complementaryModulus_nonneg (k : ℝ) : 0 ≤ complementaryModulus k := sqrt_nonneg _

/-- The complementary modulus is at most `1` for every real `k`. -/
theorem complementaryModulus_le_one (k : ℝ) : complementaryModulus k ≤ 1 :=
  sqrt_le_one.2 (by nlinarith [sq_nonneg k])

/-- For `k ^ 2 < 1`, the complementary modulus `√(1 - k ^ 2)` is strictly positive. -/
theorem complementaryModulus_pos {k : ℝ} (hk : k ^ 2 < 1) : 0 < complementaryModulus k :=
  sqrt_pos.2 (by linarith)

/-- For `k ≠ 0`, the square of `complementaryModulus k` is strictly less than `1`. -/
theorem complementaryModulus_sq_lt_one {k : ℝ} (hk : k ≠ 0) :
    complementaryModulus k ^ 2 < 1 :=
  sq_sqrt_one_sub_sq_lt_one hk

/-- For `k ≠ 0`, the complementary modulus is strictly less than `1`. -/
theorem complementaryModulus_lt_one {k : ℝ} (hk : k ≠ 0) : complementaryModulus k < 1 := by
  nlinarith [complementaryModulus_nonneg k, complementaryModulus_sq_lt_one hk]

/-- For `k ^ 2 ≤ 1`, squaring `complementaryModulus k` gives `1 - k ^ 2`. -/
theorem complementaryModulus_sq {k : ℝ} (hk : k ^ 2 ≤ 1) :
    complementaryModulus k ^ 2 = 1 - k ^ 2 :=
  sq_sqrt (by linarith)

/-- For `k ^ 2 ≤ 1`, a modulus and its complementary modulus satisfy `k ^ 2 + k' ^ 2 = 1`. -/
theorem sq_add_complementaryModulus_sq {k : ℝ} (hk : k ^ 2 ≤ 1) :
    k ^ 2 + complementaryModulus k ^ 2 = 1 := by
  rw [complementaryModulus_sq hk]; ring

/-- On `[0, 1]`, taking the complementary modulus is an involution. -/
theorem complementaryModulus_complementaryModulus {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) :
    complementaryModulus (complementaryModulus k) = k := by
  rw [complementaryModulus_def, complementaryModulus_sq (by nlinarith), sub_sub_cancel, sqrt_sq hk₀]

/-- The **elliptic nome** `q(k) = exp(-π K(k') / K(k))` associated with a real modulus `k`, where
`k' = complementaryModulus k` and `K = legendreK` is Legendre's complete elliptic integral of the
first kind. -/
@[expose] def ellipticNome (k : ℝ) : ℝ :=
  exp (-π * legendreK (complementaryModulus k) / legendreK k)

/-- Defining formula for `ellipticNome`. -/
theorem ellipticNome_def (k : ℝ) :
    ellipticNome k = exp (-π * legendreK (complementaryModulus k) / legendreK k) := rfl

@[simp, grind =]
theorem ellipticNome_neg (k : ℝ) : ellipticNome (-k) = ellipticNome k := by simp [ellipticNome_def]

@[simp, grind =]
theorem ellipticNome_abs (k : ℝ) : ellipticNome |k| = ellipticNome k := by
  rcases abs_choice k with h | h <;> simp [h]

/-- The elliptic nome is strictly positive for every real input. -/
theorem ellipticNome_pos (k : ℝ) : 0 < ellipticNome k := exp_pos _

/-- For `0 < k < 1`, the elliptic nome satisfies `ellipticNome k < 1`. -/
theorem ellipticNome_lt_one {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) : ellipticNome k < 1 := by
  have hK : 0 < legendreK k := legendreK_pos (by nlinarith)
  have hK' : 0 < legendreK (complementaryModulus k) :=
    legendreK_pos (complementaryModulus_sq_lt_one hk₀.ne')
  rw [ellipticNome_def, exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by nlinarith [pi_pos]) hK

/-- The **descending Landen modulus** `(1 - k'₁) / (1 + k'₁)`, where
`k'₁ = complementaryModulus k₁ = √(1 - k₁ ^ 2)`. -/
@[expose] def landenDescModulus (k₁ : ℝ) : ℝ :=
  (1 - complementaryModulus k₁) / (1 + complementaryModulus k₁)

/-- Defining formula for `landenDescModulus`. -/
theorem landenDescModulus_def (k₁ : ℝ) :
    landenDescModulus k₁ = (1 - complementaryModulus k₁) / (1 + complementaryModulus k₁) := rfl

/-- The **ascending Landen modulus** `2 * √k / (1 + k)`. -/
@[expose] def landenAscModulus (k : ℝ) : ℝ := 2 * √k / (1 + k)

/-- Defining formula for `landenAscModulus`. -/
theorem landenAscModulus_def (k : ℝ) : landenAscModulus k = 2 * √k / (1 + k) := rfl

@[simp, grind =]
theorem landenDescModulus_zero : landenDescModulus 0 = 0 := by simp [landenDescModulus_def]

@[simp, grind =]
theorem landenDescModulus_one : landenDescModulus 1 = 1 := by simp [landenDescModulus_def]

/-- Descending Landen modulus at `-1` is `1`. -/
theorem landenDescModulus_neg_one : landenDescModulus (-1) = 1 := by simp [landenDescModulus_def]

@[simp, grind =]
theorem landenDescModulus_neg (k₁ : ℝ) : landenDescModulus (-k₁) = landenDescModulus k₁ := by
  simp [landenDescModulus_def]

@[simp, grind =]
theorem landenDescModulus_abs (k₁ : ℝ) : landenDescModulus |k₁| = landenDescModulus k₁ := by
  simp [landenDescModulus_def]

@[simp, grind =]
theorem landenAscModulus_zero : landenAscModulus 0 = 0 := by simp [landenAscModulus_def]

@[simp, grind =]
theorem landenAscModulus_one : landenAscModulus 1 = 1 := by norm_num [landenAscModulus_def]

/-- The descending Landen modulus is nonnegative for every real `k₁`. -/
theorem landenDescModulus_nonneg (k₁ : ℝ) : 0 ≤ landenDescModulus k₁ := by
  have hc₀ := complementaryModulus_nonneg k₁
  have hc₁ := complementaryModulus_le_one k₁
  rw [landenDescModulus_def]
  exact div_nonneg (by linarith) (by linarith)

/-- The descending Landen modulus is at most `1` for every real `k₁`. -/
theorem landenDescModulus_le_one (k₁ : ℝ) : landenDescModulus k₁ ≤ 1 := by
  have hc₀ := complementaryModulus_nonneg k₁
  rw [landenDescModulus_def]
  exact (div_le_one (by linarith)).2 (by linarith)

/-- For `k₁ ≠ 0`, the descending Landen modulus is strictly positive. -/
theorem landenDescModulus_pos {k₁ : ℝ} (hk₁ : k₁ ≠ 0) : 0 < landenDescModulus k₁ := by
  have hc₀ := complementaryModulus_nonneg k₁
  have hc₁ := complementaryModulus_lt_one hk₁
  rw [landenDescModulus_def]
  exact div_pos (by linarith) (by linarith)

/-- For `k₁ ^ 2 < 1`, the descending Landen modulus is strictly less than `1`. -/
theorem landenDescModulus_lt_one {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) : landenDescModulus k₁ < 1 := by
  have hc := complementaryModulus_pos hk₁
  rw [landenDescModulus_def]
  exact (div_lt_one (by linarith)).2 (by linarith)

/-- For `k₁ ^ 2 < 1`, the square of `landenDescModulus k₁` is strictly less than `1`. -/
theorem landenDescModulus_sq_lt_one {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) :
    landenDescModulus k₁ ^ 2 < 1 := by
  nlinarith [landenDescModulus_nonneg k₁, landenDescModulus_lt_one hk₁]

/-- The descending Landen transformation maps `(0, 1)` into `(0, 1)`. -/
theorem landenDescModulus_mem_Ioo {k₁ : ℝ} (hk₀ : 0 < k₁) (hk₁ : k₁ < 1) :
    landenDescModulus k₁ ∈ Ioo 0 1 :=
  ⟨landenDescModulus_pos hk₀.ne', landenDescModulus_lt_one (by nlinarith)⟩

/-- For `0 ≤ k`, the ascending Landen modulus is nonnegative. -/
theorem landenAscModulus_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ landenAscModulus k := by
  rw [landenAscModulus_def]; positivity

/-- For `0 < k`, the ascending Landen modulus is strictly positive. -/
theorem landenAscModulus_pos {k : ℝ} (hk : 0 < k) : 0 < landenAscModulus k := by
  rw [landenAscModulus_def]; positivity

/-- For `k ≠ 1`, the square of `landenAscModulus k` is strictly less than `1`. -/
theorem landenAscModulus_sq_lt_one {k : ℝ} (hk : k ≠ 1) : landenAscModulus k ^ 2 < 1 :=
  sq_two_mul_sqrt_div_one_add_lt_one hk

/-- For `k ≠ 1`, the ascending Landen modulus is strictly less than `1`. -/
theorem landenAscModulus_lt_one {k : ℝ} (hk : k ≠ 1) : landenAscModulus k < 1 := by
  nlinarith [landenAscModulus_sq_lt_one hk, sq_nonneg (landenAscModulus k - 1)]

/-- The ascending Landen transformation maps `(0, 1)` into `(0, 1)`. -/
theorem landenAscModulus_mem_Ioo {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    landenAscModulus k ∈ Ioo 0 1 :=
  ⟨landenAscModulus_pos hk₀, landenAscModulus_lt_one hk₁.ne⟩

/-- Bilinear Landen factor identity `(1 + k) * (1 + k'₁) = 2` for `k = landenDescModulus k₁` and
`k'₁ = complementaryModulus k₁`. -/
theorem one_add_landenDescModulus_mul_one_add_complementaryModulus (k₁ : ℝ) :
    (1 + landenDescModulus k₁) * (1 + complementaryModulus k₁) = 2 := by
  have hp : 0 < 1 + complementaryModulus k₁ := by linarith [complementaryModulus_nonneg k₁]
  rw [landenDescModulus_def]; field_simp [hp.ne']; ring

/-- Rationalized square form of the descending Landen modulus: for `k₁ ^ 2 ≤ 1`,
`landenDescModulus k₁ = (k₁ / (1 + complementaryModulus k₁)) ^ 2`. -/
theorem landenDescModulus_eq_sq_div {k₁ : ℝ} (hk₁ : k₁ ^ 2 ≤ 1) :
    landenDescModulus k₁ = (k₁ / (1 + complementaryModulus k₁)) ^ 2 := by
  have hp : 0 < 1 + complementaryModulus k₁ := by linarith [complementaryModulus_nonneg k₁]
  have hsq := complementaryModulus_sq hk₁
  rw [landenDescModulus_def]; field_simp [hp.ne']; linear_combination -hsq

/-- Complementary modulus of the descending Landen modulus:
`complementaryModulus (landenDescModulus k₁) = 2 * √k'₁ / (1 + k'₁)` for every real `k₁`, where
`k'₁ = complementaryModulus k₁`. -/
theorem complementaryModulus_landenDescModulus (k₁ : ℝ) :
    complementaryModulus (landenDescModulus k₁) =
      2 * √(complementaryModulus k₁) / (1 + complementaryModulus k₁) := by
  set c := complementaryModulus k₁
  have hc₀ : 0 ≤ c := complementaryModulus_nonneg k₁
  have hp : 0 < 1 + c := by linarith
  have hnn : 0 ≤ 2 * √c / (1 + c) := by positivity
  rw [complementaryModulus_def, landenDescModulus_def]
  have hrad : 1 - ((1 - c) / (1 + c)) ^ 2 = (2 * √c / (1 + c)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, sq_sqrt hc₀]
    field_simp [hp.ne']
    ring
  rw [hrad, sqrt_sq hnn]

/-- Duality between `complementaryModulus`, `landenDescModulus`, and `landenAscModulus`:
`complementaryModulus (landenDescModulus k₁) = landenAscModulus (complementaryModulus k₁)`. -/
theorem complementaryModulus_landenDescModulus_eq_landenAscModulus (k₁ : ℝ) :
    complementaryModulus (landenDescModulus k₁) =
      landenAscModulus (complementaryModulus k₁) :=
  complementaryModulus_landenDescModulus k₁

/-- Complementary modulus of the ascending Landen modulus on `[0, 1]`: for `0 ≤ k ≤ 1`,
`complementaryModulus (landenAscModulus k) = (1 - k) / (1 + k)`. -/
theorem complementaryModulus_landenAscModulus {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) :
    complementaryModulus (landenAscModulus k) = (1 - k) / (1 + k) := by
  have hnn : 0 ≤ (1 - k) / (1 + k) := div_nonneg (by linarith) (by linarith)
  rw [complementaryModulus_def, landenAscModulus_def,
    one_sub_sq_two_mul_sqrt_div_one_add hk₀, sqrt_sq hnn]

/-- For `k₁ ^ 2 ≤ 1`, applying the ascending Landen map to `landenDescModulus k₁` yields `|k₁|`. -/
theorem landenAscModulus_landenDescModulus_eq_abs {k₁ : ℝ} (hk₁ : k₁ ^ 2 ≤ 1) :
    landenAscModulus (landenDescModulus k₁) = |k₁| :=
  two_mul_sqrt_div_one_add_eq_abs hk₁

/-- On `[0, 1]`, `landenAscModulus` is a left inverse of `landenDescModulus`. -/
theorem landenAscModulus_landenDescModulus {k₁ : ℝ} (hk₀ : 0 ≤ k₁) (hk₁ : k₁ ≤ 1) :
    landenAscModulus (landenDescModulus k₁) = k₁ := by
  rw [landenAscModulus_landenDescModulus_eq_abs (by nlinarith), abs_of_nonneg hk₀]

/-- On `[0, 1]`, `landenDescModulus` is a left inverse of `landenAscModulus`. -/
theorem landenDescModulus_landenAscModulus {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) :
    landenDescModulus (landenAscModulus k) = k := by
  have hp : 0 < 1 + k := by linarith
  rw [landenDescModulus_def, complementaryModulus_landenAscModulus hk₀ hk₁]
  field_simp [hp.ne']; ring

end Moduli

/-! ### Quarter-period and nome Landen identities -/

section PeriodsAndNome

/-- **Landen's quarter-period identity**, descending form: for `k₁ ^ 2 < 1`,
`K(landenDescModulus k₁) = (1 + complementaryModulus k₁) * K(k₁) / 2`. -/
theorem legendreK_landenDescModulus {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) :
    legendreK (landenDescModulus k₁) =
      (1 + complementaryModulus k₁) * legendreK k₁ / 2 := by
  have hK := legendreK_two_mul_sqrt_div_one_add
    (landenDescModulus_nonneg k₁) (landenDescModulus_lt_one hk₁)
  rw [← landenAscModulus_def, landenAscModulus_landenDescModulus_eq_abs hk₁.le,
    legendreK_abs] at hK
  have hmul := one_add_landenDescModulus_mul_one_add_complementaryModulus k₁
  have hp : 1 + landenDescModulus k₁ ≠ 0 := by linarith [landenDescModulus_nonneg k₁]
  apply mul_left_cancel₀ hp
  calc (1 + landenDescModulus k₁) * legendreK (landenDescModulus k₁)
      = legendreK k₁ := hK.symm
    _ = (1 + landenDescModulus k₁) * ((1 + complementaryModulus k₁) * legendreK k₁ / 2) := by
      linear_combination -legendreK k₁ / 2 * hmul

/-- **Landen's complementary quarter-period identity**, descending form: for `k₁ ≠ 0`,
`K(complementaryModulus (landenDescModulus k₁)) = (1 + k'₁) * K(k'₁)` where
`k'₁ = complementaryModulus k₁`. -/
theorem legendreK_complementaryModulus_landenDescModulus {k₁ : ℝ} (hk₁ : k₁ ≠ 0) :
    legendreK (complementaryModulus (landenDescModulus k₁)) =
      (1 + complementaryModulus k₁) * legendreK (complementaryModulus k₁) := by
  rw [complementaryModulus_landenDescModulus]
  exact legendreK_two_mul_sqrt_div_one_add
    (complementaryModulus_nonneg k₁) (complementaryModulus_lt_one hk₁)

/-- **Landen's quarter-period identity**, ascending form: for `0 ≤ k < 1`,
`K(landenAscModulus k) = (1 + k) * K(k)`. -/
theorem legendreK_landenAscModulus {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) :
    legendreK (landenAscModulus k) = (1 + k) * legendreK k :=
  legendreK_two_mul_sqrt_div_one_add hk₀ hk₁

/-- **Landen's complementary quarter-period identity**, ascending form: for `0 < k ≤ 1`,
`K(complementaryModulus (landenAscModulus k)) = (1 + k) * K(complementaryModulus k) / 2`. -/
theorem legendreK_complementaryModulus_landenAscModulus {k : ℝ} (hk₀ : 0 < k) (hk₁ : k ≤ 1) :
    legendreK (complementaryModulus (landenAscModulus k)) =
      (1 + k) * legendreK (complementaryModulus k) / 2 := by
  have hc_lt : complementaryModulus k ^ 2 < 1 := complementaryModulus_sq_lt_one hk₀.ne'
  have hdesc : complementaryModulus (landenAscModulus k) =
      landenDescModulus (complementaryModulus k) := by
    rw [complementaryModulus_landenAscModulus hk₀.le hk₁, landenDescModulus_def,
      complementaryModulus_complementaryModulus hk₀.le hk₁]
  rw [hdesc, legendreK_landenDescModulus hc_lt,
    complementaryModulus_complementaryModulus hk₀.le hk₁]

/-- **Nome squaring under descending Landen transformation**: for `0 < k₁ < 1`,
`ellipticNome (landenDescModulus k₁) = ellipticNome k₁ ^ 2`. -/
theorem ellipticNome_landenDescModulus {k₁ : ℝ} (hk₀ : 0 < k₁) (hk₁ : k₁ < 1) :
    ellipticNome (landenDescModulus k₁) = ellipticNome k₁ ^ 2 := by
  have hk₁_sq : k₁ ^ 2 < 1 := by nlinarith
  have hp : 1 + complementaryModulus k₁ ≠ 0 := by linarith [complementaryModulus_nonneg k₁]
  have hK : legendreK k₁ ≠ 0 := (legendreK_pos hk₁_sq).ne'
  rw [ellipticNome_def, ellipticNome_def, legendreK_landenDescModulus hk₁_sq,
    legendreK_complementaryModulus_landenDescModulus hk₀.ne', sq, ← exp_add]
  congr 1; field_simp [hp, hK]; ring

/-- **Complementary nome squaring under Landen transformation**: for `0 < k₁ < 1`,
`ellipticNome (complementaryModulus k₁) =
  ellipticNome (complementaryModulus (landenDescModulus k₁)) ^ 2`. -/
theorem ellipticNome_complementaryModulus_eq_sq {k₁ : ℝ} (hk₀ : 0 < k₁) (hk₁ : k₁ < 1) :
    ellipticNome (complementaryModulus k₁) =
      ellipticNome (complementaryModulus (landenDescModulus k₁)) ^ 2 := by
  set c := complementaryModulus k₁
  have hc₀ : 0 < c := complementaryModulus_pos (by nlinarith)
  have hc₁ : c < 1 := complementaryModulus_lt_one hk₀.ne'
  have hmem := landenAscModulus_mem_Ioo hc₀ hc₁
  have h := ellipticNome_landenDescModulus hmem.1 hmem.2
  rwa [landenDescModulus_landenAscModulus hc₀.le hc₁.le,
    ← complementaryModulus_landenDescModulus_eq_landenAscModulus] at h

/-- **Nome squaring under ascending Landen transformation**: for `0 < k < 1`,
`ellipticNome k = ellipticNome (landenAscModulus k) ^ 2`. -/
theorem ellipticNome_eq_sq_landenAscModulus {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    ellipticNome k = ellipticNome (landenAscModulus k) ^ 2 := by
  have hmem := landenAscModulus_mem_Ioo hk₀ hk₁
  have h := ellipticNome_landenDescModulus hmem.1 hmem.2
  rwa [landenDescModulus_landenAscModulus hk₀.le hk₁.le] at h

end PeriodsAndNome

/-! ### Quarter-period shifts of Jacobi elliptic functions -/

section QuarterPeriodShift

/-- Quarter-period shift of `sn` by `+K`: for `k ^ 2 < 1`,
`sn(u + K, k) = cn(u, k) / dn(u, k)`. -/
theorem jacobiSn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (u + legendreK k) = jacobiCn k u / jacobiDn k u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiSn_add hk u (legendreK k), jacobiSn_legendreK hk, jacobiCn_legendreK hk,
    mul_zero, zero_mul, zero_add, one_pow, mul_one, one_mul, ← jacobiDn_sq hk.le u]
  field_simp [hd]

/-- Quarter-period shift of `cn` by `+K`: for `k ^ 2 < 1`,
`cn(u + K, k) = -k' * sn(u, k) / dn(u, k)`. -/
theorem jacobiCn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (u + legendreK k) =
      -complementaryModulus k * jacobiSn k u / jacobiDn k u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  simp only [jacobiCn_add hk u (legendreK k), jacobiSn_legendreK hk, jacobiCn_legendreK hk,
    jacobiDn_legendreK hk, ← complementaryModulus_def, mul_zero, zero_sub, one_pow, mul_one,
    ← jacobiDn_sq hk.le u]
  field_simp [hd]

/-- Quarter-period shift of `dn` by `+K`: for `k ^ 2 < 1`,
`dn(u + K, k) = k' / dn(u, k)`. -/
theorem jacobiDn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (u + legendreK k) = complementaryModulus k / jacobiDn k u := by
  have hd : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiDn_add hk u (legendreK k), jacobiSn_legendreK hk, jacobiCn_legendreK hk,
    jacobiDn_legendreK hk, ← complementaryModulus_def, mul_zero, sub_zero, one_pow, mul_one,
    ← jacobiDn_sq hk.le u]
  field_simp [hd]

/-- Quarter-period shift of `sn` by `-K`: for `k ^ 2 < 1`,
`sn(u - K, k) = -cn(u, k) / dn(u, k)`. -/
theorem jacobiSn_sub_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (u - legendreK k) = -jacobiCn k u / jacobiDn k u := by
  rw [show u - legendreK k = -(-u + legendreK k) by ring, jacobiSn_neg,
    jacobiSn_add_legendreK hk (-u), jacobiCn_neg, jacobiDn_neg, neg_div]

/-- Quarter-period shift of `cn` by `-K`: for `k ^ 2 < 1`,
`cn(u - K, k) = k' * sn(u, k) / dn(u, k)`. -/
theorem jacobiCn_sub_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (u - legendreK k) =
      complementaryModulus k * jacobiSn k u / jacobiDn k u := by
  rw [show u - legendreK k = -(-u + legendreK k) by ring, jacobiCn_neg,
    jacobiCn_add_legendreK hk (-u), jacobiSn_neg, jacobiDn_neg]; ring

/-- Quarter-period shift of `dn` by `-K`: for `k ^ 2 < 1`,
`dn(u - K, k) = k' / dn(u, k)`. -/
theorem jacobiDn_sub_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (u - legendreK k) = complementaryModulus k / jacobiDn k u := by
  rw [show u - legendreK k = -(-u + legendreK k) by ring, jacobiDn_neg,
    jacobiDn_add_legendreK hk (-u), jacobiDn_neg]

end QuarterPeriodShift

/-! ### Landen's transformation for amplitude and Jacobi elliptic functions -/

section LandenTransform

private def landenSumAmp (k₁ u : ℝ) : ℝ :=
  jacobiAm k₁ u + jacobiAm k₁ (u - legendreK k₁) + π / 2

private theorem landenSumAmp_zero {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) :
    landenSumAmp k₁ 0 = 0 := by
  simp [landenSumAmp, jacobiAm_legendreK hk₁]

private theorem sin_landenSumAmp {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    sin (landenSumAmp k₁ u) =
      (1 + complementaryModulus k₁) * jacobiSn k₁ u * jacobiCn k₁ u / jacobiDn k₁ u := by
  have hd : jacobiDn k₁ u ≠ 0 := (jacobiDn_pos hk₁ u).ne'
  rw [landenSumAmp, sin_add_pi_div_two, cos_add, ← jacobiCn_def, ← jacobiCn_def,
    ← jacobiSn_def, ← jacobiSn_def, jacobiCn_sub_legendreK hk₁ u, jacobiSn_sub_legendreK hk₁ u]
  field_simp [hd]; ring

private theorem cos_landenSumAmp {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    cos (landenSumAmp k₁ u) =
      (1 - (1 + complementaryModulus k₁) * jacobiSn k₁ u ^ 2) / jacobiDn k₁ u := by
  have hd : jacobiDn k₁ u ≠ 0 := (jacobiDn_pos hk₁ u).ne'
  have hsc := jacobiSn_sq_add_jacobiCn_sq k₁ u
  rw [landenSumAmp, cos_add_pi_div_two, sin_add, ← jacobiCn_def, ← jacobiCn_def,
    ← jacobiSn_def, ← jacobiSn_def, jacobiCn_sub_legendreK hk₁ u, jacobiSn_sub_legendreK hk₁ u]
  field_simp [hd]; linear_combination hsc

private theorem landenDnExpr_pos {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    0 < (1 - (1 - complementaryModulus k₁) * jacobiSn k₁ u ^ 2) / jacobiDn k₁ u := by
  have hd : 0 < jacobiDn k₁ u := jacobiDn_pos hk₁ u
  have hc : 0 < complementaryModulus k₁ := complementaryModulus_pos hk₁
  have hp : 0 < 1 + complementaryModulus k₁ := by linarith
  have hdsq := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk₁.le u
  have hcsq := complementaryModulus_sq hk₁.le
  have hident : (1 + complementaryModulus k₁) *
      ((1 - (1 - complementaryModulus k₁) * jacobiSn k₁ u ^ 2) / jacobiDn k₁ u) =
      jacobiDn k₁ u + complementaryModulus k₁ / jacobiDn k₁ u := by
    field_simp [hd.ne']; linear_combination -hdsq + jacobiSn k₁ u ^ 2 * hcsq
  have hpos_rhs : 0 < jacobiDn k₁ u + complementaryModulus k₁ / jacobiDn k₁ u := by positivity
  nlinarith

private theorem hasDerivAt_landenSumAmp {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    HasDerivAt (landenSumAmp k₁)
      ((1 + complementaryModulus k₁) *
        ((1 - (1 - complementaryModulus k₁) * jacobiSn k₁ u ^ 2) / jacobiDn k₁ u)) u := by
  have hd : jacobiDn k₁ u ≠ 0 := (jacobiDn_pos hk₁ u).ne'
  have h₁ := hasDerivAt_jacobiAm hk₁ u
  have h₂ := (hasDerivAt_jacobiAm hk₁ (u - legendreK k₁)).comp_sub_const u (legendreK k₁)
  have hsum : HasDerivAt (landenSumAmp k₁)
      (jacobiDn k₁ u + jacobiDn k₁ (u - legendreK k₁)) u :=
    (h₁.fun_add h₂).add_const (π / 2)
  refine hsum.congr_deriv ?_
  rw [jacobiDn_sub_legendreK hk₁ u]
  have hdsq := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk₁.le u
  have hcsq := complementaryModulus_sq hk₁.le
  field_simp [hd]; linear_combination hdsq - jacobiSn k₁ u ^ 2 * hcsq

private theorem landenDnExpr_sq {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    ((1 - (1 - complementaryModulus k₁) * jacobiSn k₁ u ^ 2) / jacobiDn k₁ u) ^ 2 =
      1 - landenDescModulus k₁ ^ 2 * sin (landenSumAmp k₁ u) ^ 2 := by
  have hd : jacobiDn k₁ u ≠ 0 := (jacobiDn_pos hk₁ u).ne'
  have hp : 1 + complementaryModulus k₁ ≠ 0 := by linarith [complementaryModulus_nonneg k₁]
  have hprod : landenDescModulus k₁ * sin (landenSumAmp k₁ u) =
      (1 - complementaryModulus k₁) * jacobiSn k₁ u * jacobiCn k₁ u / jacobiDn k₁ u := by
    rw [landenDescModulus_def, sin_landenSumAmp hk₁ u]; field_simp [hd, hp]
  rw [← mul_pow, hprod]
  have hsc := jacobiSn_sq_add_jacobiCn_sq k₁ u
  have hdsq := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk₁.le u
  have hcsq := complementaryModulus_sq hk₁.le
  field_simp [hd]
  linear_combination
    (1 - complementaryModulus k₁) ^ 2 * jacobiSn k₁ u ^ 2 * hsc - hdsq +
      jacobiSn k₁ u ^ 2 * hcsq

/-- **Landen's amplitude sum transformation**: for `k₁ ^ 2 < 1` and `u : ℝ`, with
`k'₁ = complementaryModulus k₁` and `k = landenDescModulus k₁`,
`am((1 + k'₁) * u, k) = am(u, k₁) + am(u - K(k₁), k₁) + π / 2`. -/
theorem jacobiAm_landenDescModulus {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    jacobiAm (landenDescModulus k₁) ((1 + complementaryModulus k₁) * u) =
      jacobiAm k₁ u + jacobiAm k₁ (u - legendreK k₁) + π / 2 := by
  have hk : landenDescModulus k₁ ^ 2 < 1 := landenDescModulus_sq_lt_one hk₁
  rw [jacobiAm_eq_iff hk]
  change legendreF (landenSumAmp k₁ u) (landenDescModulus k₁) =
    (1 + complementaryModulus k₁) * u
  have hderiv : ∀ v, HasDerivAt
      (fun t ↦ legendreF (landenSumAmp k₁ t) (landenDescModulus k₁) -
        (1 + complementaryModulus k₁) * t) 0 v := fun v ↦ by
    set D := (1 - (1 - complementaryModulus k₁) * jacobiSn k₁ v ^ 2) / jacobiDn k₁ v
    have hD_pos : 0 < D := landenDnExpr_pos hk₁ v
    have hsqrt : √(1 - landenDescModulus k₁ ^ 2 * sin (landenSumAmp k₁ v) ^ 2) = D := by
      rw [← landenDnExpr_sq hk₁ v, sqrt_sq hD_pos.le]
    have hF := hasDerivAt_legendreF hk (landenSumAmp k₁ v)
    rw [legendreF_integrand_eq_inv_sqrt, hsqrt] at hF
    have hcomp := hF.comp v (hasDerivAt_landenSumAmp hk₁ v)
    have hlin : HasDerivAt (fun t ↦ (1 + complementaryModulus k₁) * t)
        (1 + complementaryModulus k₁) v := by
      simpa using (hasDerivAt_id v).const_mul (1 + complementaryModulus k₁)
    refine (hcomp.fun_sub hlin).congr_deriv ?_
    rw [mul_left_comm, inv_mul_cancel₀ hD_pos.ne', mul_one, sub_self]
  have hconst := is_const_of_deriv_eq_zero
    (fun v ↦ (hderiv v).differentiableAt) (fun v ↦ (hderiv v).deriv) u 0
  rw [landenSumAmp_zero hk₁, legendreF_zero, mul_zero, sub_zero, sub_eq_zero] at hconst
  exact hconst

/-- **Landen's transformation for `sn`**: for `k₁ ^ 2 < 1` and `u : ℝ`, with
`k'₁ = complementaryModulus k₁` and `k = landenDescModulus k₁`,
`sn((1 + k'₁) * u, k) = (1 + k'₁) * sn(u, k₁) * cn(u, k₁) / dn(u, k₁)`. -/
theorem jacobiSn_landenDescModulus {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    jacobiSn (landenDescModulus k₁) ((1 + complementaryModulus k₁) * u) =
      (1 + complementaryModulus k₁) * jacobiSn k₁ u * jacobiCn k₁ u / jacobiDn k₁ u := by
  rw [jacobiSn_def, jacobiAm_landenDescModulus hk₁ u]
  exact sin_landenSumAmp hk₁ u

/-- **Landen's transformation for `cn`**: for `k₁ ^ 2 < 1` and `u : ℝ`, with
`k'₁ = complementaryModulus k₁` and `k = landenDescModulus k₁`,
`cn((1 + k'₁) * u, k) = (1 - (1 + k'₁) * sn(u, k₁) ^ 2) / dn(u, k₁)`. -/
theorem jacobiCn_landenDescModulus {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    jacobiCn (landenDescModulus k₁) ((1 + complementaryModulus k₁) * u) =
      (1 - (1 + complementaryModulus k₁) * jacobiSn k₁ u ^ 2) / jacobiDn k₁ u := by
  rw [jacobiCn_def, jacobiAm_landenDescModulus hk₁ u]
  exact cos_landenSumAmp hk₁ u

/-- **Landen's transformation for `dn`**: for `k₁ ^ 2 < 1` and `u : ℝ`, with
`k'₁ = complementaryModulus k₁` and `k = landenDescModulus k₁`,
`dn((1 + k'₁) * u, k) = (1 - (1 - k'₁) * sn(u, k₁) ^ 2) / dn(u, k₁)`. -/
theorem jacobiDn_landenDescModulus {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    jacobiDn (landenDescModulus k₁) ((1 + complementaryModulus k₁) * u) =
      (1 - (1 - complementaryModulus k₁) * jacobiSn k₁ u ^ 2) / jacobiDn k₁ u := by
  rw [jacobiDn_def, jacobiSn_def, jacobiAm_landenDescModulus hk₁ u]
  change √(1 - landenDescModulus k₁ ^ 2 * sin (landenSumAmp k₁ u) ^ 2) = _
  rw [← landenDnExpr_sq hk₁ u, sqrt_sq (landenDnExpr_pos hk₁ u).le]

/-! ### Oscillatory difference amplitude identity -/

private def landenDiffAmp (k₁ u : ℝ) : ℝ :=
  jacobiAm k₁ u - jacobiAm k₁ (u - legendreK k₁) - π / 2

private theorem landenDiffAmp_zero {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) :
    landenDiffAmp k₁ 0 = 0 := by
  simp [landenDiffAmp, jacobiAm_legendreK hk₁]

/-- Sine of the oscillatory Landen amplitude difference
`am(u, k₁) - am(u - K(k₁), k₁) - π / 2`. -/
theorem sin_jacobiAm_sub_jacobiAm_sub_legendreK_sub_pi_div_two
    {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    sin (jacobiAm k₁ u - jacobiAm k₁ (u - legendreK k₁) - π / 2) =
      landenDescModulus k₁ *
        jacobiSn (landenDescModulus k₁) ((1 + complementaryModulus k₁) * u) := by
  have hd : jacobiDn k₁ u ≠ 0 := (jacobiDn_pos hk₁ u).ne'
  have hp : 1 + complementaryModulus k₁ ≠ 0 := by linarith [complementaryModulus_nonneg k₁]
  rw [jacobiSn_landenDescModulus hk₁ u, landenDescModulus_def]
  simp only [sub_eq_add_neg (_ - _), sin_add, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two,
    mul_zero, zero_add, mul_neg, mul_one, cos_sub, ← jacobiCn_def, ← jacobiSn_def,
    jacobiCn_sub_legendreK hk₁ u, jacobiSn_sub_legendreK hk₁ u]
  field_simp [hd, hp]; ring

/-- Cosine of the oscillatory Landen amplitude difference
`am(u, k₁) - am(u - K(k₁), k₁) - π / 2`. -/
theorem cos_jacobiAm_sub_jacobiAm_sub_legendreK_sub_pi_div_two
    {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    cos (jacobiAm k₁ u - jacobiAm k₁ (u - legendreK k₁) - π / 2) =
      jacobiDn (landenDescModulus k₁) ((1 + complementaryModulus k₁) * u) := by
  have hd : jacobiDn k₁ u ≠ 0 := (jacobiDn_pos hk₁ u).ne'
  have hsc := jacobiSn_sq_add_jacobiCn_sq k₁ u
  simp only [sub_eq_add_neg (_ - _), cos_add, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two,
    mul_zero, zero_sub, mul_neg, mul_one, neg_neg, sin_sub, ← jacobiCn_def, ← jacobiSn_def,
    jacobiCn_sub_legendreK hk₁ u, jacobiSn_sub_legendreK hk₁ u,
    jacobiDn_landenDescModulus hk₁ u]
  field_simp [hd]; linear_combination hsc

/-- **Landen's oscillatory amplitude difference identity**: for `k₁ ^ 2 < 1` and `u : ℝ`, with
`k'₁ = complementaryModulus k₁` and `k = landenDescModulus k₁`,
`arcsin(k * sn((1 + k'₁) * u, k)) = am(u, k₁) - am(u - K(k₁), k₁) - π / 2`. -/
theorem arcsin_landenDescModulus_mul_jacobiSn {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    arcsin (landenDescModulus k₁ *
        jacobiSn (landenDescModulus k₁) ((1 + complementaryModulus k₁) * u)) =
      jacobiAm k₁ u - jacobiAm k₁ (u - legendreK k₁) - π / 2 := by
  have hk : landenDescModulus k₁ ^ 2 < 1 := landenDescModulus_sq_lt_one hk₁
  have hcont : Continuous (fun v ↦ |landenDiffAmp k₁ v|) := by
    refine continuous_abs.comp ?_
    unfold landenDiffAmp
    exact ((continuous_jacobiAm k₁).sub
      ((continuous_jacobiAm k₁).comp (continuous_id.sub continuous_const))).sub continuous_const
  have habs_lt : |landenDiffAmp k₁ u| < π / 2 := by
    by_contra hge
    have hle : π / 2 ≤ |landenDiffAmp k₁ u| := not_lt.1 hge
    have hmem : π / 2 ∈ uIcc (|landenDiffAmp k₁ 0|) (|landenDiffAmp k₁ u|) := by
      rw [landenDiffAmp_zero hk₁, abs_zero, uIcc_of_le (abs_nonneg _)]
      exact ⟨by positivity, hle⟩
    obtain ⟨v, -, hv⟩ := intermediate_value_uIcc hcont.continuousOn hmem
    have hcos_pos : 0 < cos (landenDiffAmp k₁ v) := by
      change 0 < cos (jacobiAm k₁ v - jacobiAm k₁ (v - legendreK k₁) - π / 2)
      rw [cos_jacobiAm_sub_jacobiAm_sub_legendreK_sub_pi_div_two hk₁ v]
      exact jacobiDn_pos hk _
    have hcos_zero : cos (landenDiffAmp k₁ v) = 0 := by
      rcases abs_eq (by positivity : (0 : ℝ) ≤ π / 2) |>.1 hv with h | h <;>
        simp [h, cos_pi_div_two]
    linarith
  have hbounds := abs_lt.1 habs_lt
  rw [← sin_jacobiAm_sub_jacobiAm_sub_legendreK_sub_pi_div_two hk₁ u]
  exact arcsin_sin hbounds.1.le hbounds.2.le

/-- **Gauss–Landen amplitude recurrence** (DLMF 22.16.13): for `k₁ ^ 2 < 1` and `u : ℝ`,
`am(u, k₁)` is half the sum of `am((1 + k'₁) * u, k)` and `arcsin(k * sn((1 + k'₁) * u, k))`. -/
theorem jacobiAm_eq_half_add_arcsin {k₁ : ℝ} (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    jacobiAm k₁ u =
      (jacobiAm (landenDescModulus k₁) ((1 + complementaryModulus k₁) * u) +
        arcsin (landenDescModulus k₁ *
          jacobiSn (landenDescModulus k₁) ((1 + complementaryModulus k₁) * u))) / 2 := by
  rw [jacobiAm_landenDescModulus hk₁ u, arcsin_landenDescModulus_mul_jacobiSn hk₁ u]; ring

end LandenTransform

/-! ### Concrete rational-modulus witnesses -/

section Witnesses

/-- At modulus `k₁ = 4 / 5`, the complementary modulus is `3 / 5`. -/
theorem complementaryModulus_four_fifths : complementaryModulus (4 / 5) = 3 / 5 := by
  rw [complementaryModulus_def, show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num,
    sqrt_sq (by norm_num)]

/-- At modulus `k₁ = 4 / 5`, the descending Landen modulus is `1 / 4`. -/
theorem landenDescModulus_four_fifths : landenDescModulus (4 / 5) = 1 / 4 := by
  rw [landenDescModulus_def, complementaryModulus_four_fifths]; norm_num

/-- At modulus `k = 1 / 4`, the ascending Landen modulus recovers `4 / 5`. -/
theorem landenAscModulus_one_fourth : landenAscModulus (1 / 4) = 4 / 5 := by
  have h := landenAscModulus_landenDescModulus (k₁ := 4 / 5) (by norm_num) (by norm_num)
  rwa [landenDescModulus_four_fifths] at h

/-- Quarter-period Landen relation at `k₁ = 4 / 5` and `k = 1 / 4`:
`K(1 / 4) = (4 / 5) * K(4 / 5)`. -/
theorem legendreK_one_fourth_eq_four_fifths_mul :
    legendreK (1 / 4) = 4 / 5 * legendreK (4 / 5) := by
  have h := legendreK_landenDescModulus (k₁ := 4 / 5) (by norm_num)
  rw [landenDescModulus_four_fifths, complementaryModulus_four_fifths] at h
  linarith

/-- Nome squaring witness at `k₁ = 4 / 5` and `k = 1 / 4`:
`ellipticNome (1 / 4) = ellipticNome (4 / 5) ^ 2`. -/
theorem ellipticNome_one_fourth_eq_sq :
    ellipticNome (1 / 4) = ellipticNome (4 / 5) ^ 2 := by
  have h := ellipticNome_landenDescModulus (k₁ := 4 / 5) (by norm_num) (by norm_num)
  rwa [landenDescModulus_four_fifths] at h

/-- Non-degenerate interior range witness `ellipticNome (4 / 5) ∈ (0, 1)`. -/
theorem ellipticNome_four_fifths_mem_Ioo : ellipticNome (4 / 5) ∈ Ioo 0 1 :=
  ⟨ellipticNome_pos (4 / 5), ellipticNome_lt_one (by norm_num) (by norm_num)⟩

/-- Landen `sn` specialization at `k₁ = 4 / 5`, `k'₁ = 3 / 5`, and `k = 1 / 4`. -/
theorem jacobiSn_one_fourth_eight_fifths_mul (u : ℝ) :
    jacobiSn (1 / 4) (8 / 5 * u) =
      8 / 5 * jacobiSn (4 / 5) u * jacobiCn (4 / 5) u / jacobiDn (4 / 5) u := by
  have h := jacobiSn_landenDescModulus (k₁ := 4 / 5) (by norm_num) u
  rw [landenDescModulus_four_fifths, complementaryModulus_four_fifths] at h
  rw [show (8 : ℝ) / 5 * u = (1 + 3 / 5) * u by ring, h]; ring

/-- Landen amplitude sum specialization at `k₁ = 4 / 5`, `k'₁ = 3 / 5`, and `k = 1 / 4`. -/
theorem jacobiAm_one_fourth_eight_fifths_mul (u : ℝ) :
    jacobiAm (1 / 4) (8 / 5 * u) =
      jacobiAm (4 / 5) u + jacobiAm (4 / 5) (u - legendreK (4 / 5)) + π / 2 := by
  have h := jacobiAm_landenDescModulus (k₁ := 4 / 5) (by norm_num) u
  rw [landenDescModulus_four_fifths, complementaryModulus_four_fifths] at h
  rwa [show (8 : ℝ) / 5 * u = (1 + 3 / 5) * u by ring]

/-- Landen amplitude difference specialization at `k₁ = 4 / 5`, `k'₁ = 3 / 5`, and `k = 1 / 4`. -/
theorem arcsin_one_fourth_mul_jacobiSn_eight_fifths_mul (u : ℝ) :
    arcsin (1 / 4 * jacobiSn (1 / 4) (8 / 5 * u)) =
      jacobiAm (4 / 5) u - jacobiAm (4 / 5) (u - legendreK (4 / 5)) - π / 2 := by
  have h := arcsin_landenDescModulus_mul_jacobiSn (k₁ := 4 / 5) (by norm_num) u
  rw [landenDescModulus_four_fifths, complementaryModulus_four_fifths] at h
  rwa [show (8 : ℝ) / 5 * u = (1 + 3 / 5) * u by ring]

end Witnesses

end JacobiElliptic

end
