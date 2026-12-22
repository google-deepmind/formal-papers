module

public import TauCeti.NumberTheory.LFunctions.Data.AnalyticConductor.Basic
public import TauCeti.NumberTheory.LFunctions.Data.Normalization
public import TauCeti.NumberTheory.LFunctions.GammaFactor.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

/-!
# Direct Products, Legendre Splitting, and Same-Weight Arithmetic Products of L-Functions

This module develops the multiplicative algebra of completed $L$-function records in both the
analytic normalization (`TauCeti.LFunctions.AnalyticLFunctionData`) and the arithmetic
normalization (`TauCeti.LFunctions.ArithmeticLFunctionData`), together with Legendre duplication
splitting of archimedean factors and same-weight products of normalization translations
(`TauCeti.LFunctions.NormalizationTranslation`):

1. **Unit record, direct product, and Legendre splitting**: the degree-zero unit record
   `1 : AnalyticLFunctionData` (coefficients `Pi.single 1 1`, conductor `1`, empty gamma shift
   multisets, root number `1`, completed function `1`, polar divisor `0`), the direct product
   `d₁ * d₂` (Dirichlet convolution of coefficients, product of conductors, root numbers, and
   completed functions, sum of gamma shift multisets and polar divisors), and
   `AnalyticLFunctionData.legendreSplit` replacing each complex shift `ν` by `ν, ν + 1`.
2. **Semigroup/monoid structure, off-zero upgrading, and duality**: `AnalyticLFunctionData` is a
   `CommSemigroup` on the nose with `(1 * d).EqOffZero d`, `1 * d = d ↔ d.coeff 0 = 0`, and strict
   upgrading `EqOffZero.mul_eq : d₁.EqOffZero e₁ → d₂.EqOffZero e₂ → d₁ * d₂ = e₁ * e₂`; fixing
   `coeff 0 = 0` makes `ArithmeticLFunctionData` a `CommMonoid` commuting with `dual`.
3. **Multiplicativity of analytic invariants and basic predicates**: additivity of `degree` and
   multiplicativity of `gammaFactor`, `invGammaFactor`, `analyticConductorAt`, and
   `centralAnalyticConductor`, plus closure of `HasAverageCoefficientGrowth`,
   `HasDirichletAgreement`, and `HasFunctionalEquation`.
4. **Zero-pole cancellation, entire completions, and finite order**: bidirectional characterization
   `AnalyticLFunctionData.hasMeromorphicContinuation_mul_iff` of exact-pole preservation,
   unconditional multiplicativity of `polarPolynomial` and `entireCompletion` (even across
   zero-pole cancellations), closure of `IsFiniteOrder`, and positive/negative witnesses.
5. **Legendre duplication splitting**: idempotence, multiplicativity, commutation with `dual`, and
   invariance of `degree`, `gammaFactor`, `invGammaFactor`, `analyticConductorAt`,
   `centralAnalyticConductor`, `polarPolynomial`, `entireCompletion`, `IsFiniteOrder`, and all four
   card predicates via `Complex.Gammaℝ_mul_Gammaℝ_add_one`.
6. **Same-weight arithmetic products**: `NormalizationTranslation.one` and
   `NormalizationTranslation.mulSameWeight` lift the monoid structure to common-weight translations,
   yielding `(NormalizationTranslation.of (a₁ * a₂) w).analytic =
   (NormalizationTranslation.of a₁ w).analytic * (NormalizationTranslation.of a₂ w).analytic`.

## Main declarations

- `TauCeti.LFunctions.AnalyticLFunctionData.instOne`, `instMul`, `instCommSemigroup`,
  `TauCeti.LFunctions.ArithmeticLFunctionData.instCommMonoid`: direct-product semigroup and monoid.
- `TauCeti.LFunctions.AnalyticLFunctionData.legendreSplit`: archimedean Legendre duplication split.
- `TauCeti.LFunctions.AnalyticLFunctionData.EqOffZero.mul_eq`: strict record equality on products.
- `TauCeti.LFunctions.AnalyticLFunctionData.HasAverageCoefficientGrowth.mul`,
  `HasDirichletAgreement.mul`, `HasFunctionalEquation.mul`: closure of card predicates.
- `TauCeti.LFunctions.AnalyticLFunctionData.hasMeromorphicContinuation_mul_iff`,
  `entireCompletion_mul`, `IsFiniteOrder.mul`: zero-pole criterion and entire completions.
- `TauCeti.LFunctions.exists_mul_hasDirichletAgreement_and_double_poles`,
  `TauCeti.LFunctions.exists_hasMeromorphicContinuation_and_not_mul`: concrete witnesses.
- `TauCeti.LFunctions.NormalizationTranslation.mulSameWeight`, `of_mul_analytic`: same-weight
  products of arithmetic-to-analytic normalization translations.
-/

public section

open Complex ComplexConjugate Filter Polynomial Topology

namespace TauCeti.LFunctions

namespace AnalyticLFunctionData

/-! ### Trivial unit record, direct product, and Legendre splitting -/

/-- The trivial (degree-zero unit) completed $L$-function record: Dirichlet unit coefficients
`Pi.single 1 1`, conductor `1`, empty real and complex gamma shift multisets, root number `1`,
constant completed function `1`, and zero polar divisor. -/
noncomputable instance instOne : One AnalyticLFunctionData where
  one :=
    { coeff := Pi.single 1 1, conductor := 1, gammaR := 0, gammaC := 0,
      rootNumber := 1, completed := 1, polarOrder := 0 }

/-- Explicit field presentation of `1 : AnalyticLFunctionData`. -/
theorem one_def :
    (1 : AnalyticLFunctionData) =
      { coeff := Pi.single 1 1, conductor := 1, gammaR := 0, gammaC := 0,
        rootNumber := 1, completed := 1, polarOrder := 0 } := (rfl)

/-- The coefficient sequence of the unit record is `Pi.single 1 1`. -/
@[simp, grind =] theorem one_coeff : (1 : AnalyticLFunctionData).coeff = Pi.single 1 1 := (rfl)

/-- The conductor of the unit record is `1`. -/
@[simp, grind =] theorem one_conductor : (1 : AnalyticLFunctionData).conductor = 1 := (rfl)

/-- The real gamma shift multiset of the unit record is empty. -/
@[simp, grind =] theorem one_gammaR : (1 : AnalyticLFunctionData).gammaR = 0 := (rfl)

/-- The complex gamma shift multiset of the unit record is empty. -/
@[simp, grind =] theorem one_gammaC : (1 : AnalyticLFunctionData).gammaC = 0 := (rfl)

/-- The root number of the unit record is `1`. -/
@[simp, grind =] theorem one_rootNumber : (1 : AnalyticLFunctionData).rootNumber = 1 := (rfl)

/-- The completed function of the unit record is the constant function `1`. -/
@[simp, grind =] theorem one_completed : (1 : AnalyticLFunctionData).completed = 1 := (rfl)

/-- Pointwise evaluation of the completed function of the unit record yields `1`. -/
theorem one_completed_apply (s : ℂ) : (1 : AnalyticLFunctionData).completed s = 1 := (rfl)

/-- The polar divisor of the unit record is `0`. -/
@[simp, grind =] theorem one_polarOrder : (1 : AnalyticLFunctionData).polarOrder = 0 := (rfl)

/-- The Dirichlet series of the unit record is identically `1` on the entire complex plane. -/
theorem LSeries_one_coeff (s : ℂ) : LSeries (1 : AnalyticLFunctionData).coeff s = 1 := by
  rw [LSeries, tsum_eq_single 1]
  · simp
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [LSeries.term_of_ne_zero hn0, Pi.single_eq_of_ne hn]

/-- The unit record has degree `0`. -/
@[simp] theorem degree_one : (1 : AnalyticLFunctionData).degree = 0 := by simp [degree_def]

/-- The archimedean gamma factor of the unit record is identically `1`. -/
@[simp] theorem gammaFactor_one (s : ℂ) : (1 : AnalyticLFunctionData).gammaFactor s = 1 := by
  simp [gammaFactor_def]

/-- The reciprocal archimedean gamma factor of the unit record is identically `1`. -/
@[simp] theorem invGammaFactor_one (s : ℂ) : (1 : AnalyticLFunctionData).invGammaFactor s = 1 := by
  simp [invGammaFactor_def]

/-- The analytic conductor of the unit record is `1` at every point. -/
@[simp] theorem analyticConductorAt_one (s : ℂ) :
    (1 : AnalyticLFunctionData).analyticConductorAt s = 1 := by simp [analyticConductorAt_def]

/-- The central analytic conductor of the unit record is `1`. -/
@[simp] theorem centralAnalyticConductor_one :
    (1 : AnalyticLFunctionData).centralAnalyticConductor = 1 := by
  simp [centralAnalyticConductor_def]

/-- The polar polynomial of the unit record is `1`. -/
@[simp] theorem polarPolynomial_one : (1 : AnalyticLFunctionData).polarPolynomial = 1 := by
  simp [polarPolynomial_def]

/-- The unit record is self-dual. -/
@[simp]
theorem dual_one : (1 : AnalyticLFunctionData).dual = 1 :=
  AnalyticLFunctionData.ext
    (funext fun n ↦ by by_cases hn : n = 1 <;> simp [hn])
    (by simp) (by simp) (by simp) (by simp) (funext fun _ ↦ by simp) (by ext s; simp)

/-- The unit record is meromorphically continued with no poles (constant completion `1`). -/
@[simp]
theorem hasMeromorphicContinuation_one :
    (1 : AnalyticLFunctionData).HasMeromorphicContinuation where
  meromorphic := fun _ ↦ analyticAt_const.meromorphicAt
  meromorphicOrderAt_eq p hp := by simp at hp
  analyticAt _ _ := analyticAt_const

/-- The repaired entire completion of the unit record is identically `1`. -/
@[simp]
theorem entireCompletion_one : (1 : AnalyticLFunctionData).entireCompletion = 1 :=
  (hasMeromorphicContinuation_one.entireCompletion_unique (F := 1) continuous_const fun s _ ↦ by
    simp only [polarPolynomial_one, one_completed, Polynomial.eval_one, Pi.one_apply,
      one_mul]).symm

/-- The unit record satisfies the functional equation with root number `1`. -/
@[simp]
theorem hasFunctionalEquation_one : (1 : AnalyticLFunctionData).HasFunctionalEquation where
  norm_rootNumber := by simp
  polarOrder_one_sub_conj _ := by simp
  completed_eq _ _ _ := by simp

/-- The unit record has bounded positive-index coefficients, hence average coefficient growth. -/
@[simp]
theorem hasAverageCoefficientGrowth_one :
    (1 : AnalyticLFunctionData).HasAverageCoefficientGrowth :=
  hasAverageCoefficientGrowth_of_norm_coeff_le
    ⟨1, fun n _ ↦ by by_cases hn1 : n = 1 <;> simp [hn1]⟩

/-- The unit record has finite order because its entire completion is constant `1`. -/
theorem isFiniteOrder_one : (1 : AnalyticLFunctionData).IsFiniteOrder := by
  change TauCeti.IsFiniteOrder (1 : AnalyticLFunctionData).entireCompletion
  rw [entireCompletion_one]
  exact TauCeti.isFiniteOrder_const 1

/-- The unit record has degree `0`, so it does not satisfy `HasDirichletAgreement`. -/
@[simp]
theorem not_hasDirichletAgreement_one :
    ¬ (1 : AnalyticLFunctionData).HasDirichletAgreement := by
  intro h; have hdeg := h.degree_pos; simp at hdeg

/-- The direct product of two completed $L$-function records: Dirichlet convolution of
coefficients, product of conductors and root numbers, sum of real and complex gamma shift
multisets, pointwise product of completed functions, and sum of polar divisors. -/
noncomputable instance instMul : Mul AnalyticLFunctionData where
  mul d₁ d₂ :=
    { coeff := LSeries.convolution d₁.coeff d₂.coeff, conductor := d₁.conductor * d₂.conductor,
      gammaR := d₁.gammaR + d₂.gammaR, gammaC := d₁.gammaC + d₂.gammaC,
      rootNumber := d₁.rootNumber * d₂.rootNumber, completed := d₁.completed * d₂.completed,
      polarOrder := d₁.polarOrder + d₂.polarOrder }

/-- Explicit field presentation of the direct product `d₁ * d₂`. -/
theorem mul_def (d₁ d₂ : AnalyticLFunctionData) :
    d₁ * d₂ =
      { coeff := LSeries.convolution d₁.coeff d₂.coeff, conductor := d₁.conductor * d₂.conductor,
        gammaR := d₁.gammaR + d₂.gammaR, gammaC := d₁.gammaC + d₂.gammaC,
        rootNumber := d₁.rootNumber * d₂.rootNumber, completed := d₁.completed * d₂.completed,
        polarOrder := d₁.polarOrder + d₂.polarOrder } := (rfl)

/-- The coefficient sequence of a direct product is the Dirichlet convolution of the factors. -/
@[simp, grind =] theorem mul_coeff (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).coeff = LSeries.convolution d₁.coeff d₂.coeff := (rfl)

/-- The conductor of a direct product is the product of the conductors. -/
@[simp, grind =] theorem mul_conductor (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).conductor = d₁.conductor * d₂.conductor := (rfl)

/-- The real gamma shift multiset of a direct product is the sum of the real shift multisets. -/
@[simp, grind =] theorem mul_gammaR (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).gammaR = d₁.gammaR + d₂.gammaR := (rfl)

/-- The complex gamma shift multiset of a direct product is the sum of the complex shift multisets.
-/
@[simp, grind =] theorem mul_gammaC (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).gammaC = d₁.gammaC + d₂.gammaC := (rfl)

/-- The root number of a direct product is the product of the root numbers. -/
@[simp, grind =] theorem mul_rootNumber (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).rootNumber = d₁.rootNumber * d₂.rootNumber := (rfl)

/-- The completed function of a direct product is the pointwise product of completed functions. -/
@[simp, grind =] theorem mul_completed (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).completed = d₁.completed * d₂.completed := (rfl)

/-- Pointwise evaluation of the completed function of a direct product. -/
theorem mul_completed_apply (d₁ d₂ : AnalyticLFunctionData) (s : ℂ) :
    (d₁ * d₂).completed s = d₁.completed s * d₂.completed s := (rfl)

/-- The polar divisor of a direct product is the sum of the polar divisors. -/
@[simp, grind =] theorem mul_polarOrder (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).polarOrder = d₁.polarOrder + d₂.polarOrder := (rfl)

/-- Pointwise evaluation of the polar divisor of a direct product. -/
theorem mul_polarOrder_apply (d₁ d₂ : AnalyticLFunctionData) (s : ℂ) :
    (d₁ * d₂).polarOrder s = d₁.polarOrder s + d₂.polarOrder s := (rfl)

/-- Pointwise evaluation of the coefficient sequence of a direct product as a divisor sum. -/
theorem mul_coeff_apply (d₁ d₂ : AnalyticLFunctionData) (n : ℕ) :
    (d₁ * d₂).coeff n = ∑ p ∈ n.divisorsAntidiagonal, d₁.coeff p.1 * d₂.coeff p.2 :=
  congr_fun (LSeries.convolution_def d₁.coeff d₂.coeff) n

/-- The zeroth coefficient of any direct product vanishes. -/
theorem mul_coeff_zero (d₁ d₂ : AnalyticLFunctionData) : (d₁ * d₂).coeff 0 = 0 := by simp

/-- The first coefficient of a direct product is the product of the first coefficients. -/
theorem mul_coeff_one (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).coeff 1 = d₁.coeff 1 * d₂.coeff 1 := by simp [mul_coeff_apply]

/-- Replace every complex archimedean shift `ν` in `d.gammaC` by the real shift pair `ν` and
`ν + 1` via Legendre's duplication formula `Γ_ℂ(s) = Γ_ℝ(s) Γ_ℝ(s + 1)`, clearing `gammaC` to `0`
while keeping all other fields unchanged. -/
def legendreSplit (d : AnalyticLFunctionData) : AnalyticLFunctionData :=
  { d with gammaR := d.gammaR + d.gammaC + d.gammaC.map (· + 1), gammaC := 0 }

/-- Explicit field presentation of `legendreSplit`. -/
theorem legendreSplit_def (d : AnalyticLFunctionData) :
    d.legendreSplit =
      { d with gammaR := d.gammaR + d.gammaC + d.gammaC.map (· + 1), gammaC := 0 } := (rfl)

/-- Legendre splitting leaves the coefficient sequence unchanged. -/
@[simp, grind =] theorem legendreSplit_coeff (d : AnalyticLFunctionData) :
    d.legendreSplit.coeff = d.coeff := (rfl)

/-- Legendre splitting leaves the conductor unchanged. -/
@[simp, grind =] theorem legendreSplit_conductor (d : AnalyticLFunctionData) :
    d.legendreSplit.conductor = d.conductor := (rfl)

/-- Legendre splitting appends each complex shift `ν` and `ν + 1` to the real gamma shifts. -/
@[simp, grind =] theorem legendreSplit_gammaR (d : AnalyticLFunctionData) :
    d.legendreSplit.gammaR = d.gammaR + d.gammaC + d.gammaC.map (· + 1) := (rfl)

/-- Legendre splitting clears the complex gamma shift multiset to `0`. -/
@[simp, grind =] theorem legendreSplit_gammaC (d : AnalyticLFunctionData) :
    d.legendreSplit.gammaC = 0 := (rfl)

/-- Legendre splitting leaves the root number unchanged. -/
@[simp, grind =] theorem legendreSplit_rootNumber (d : AnalyticLFunctionData) :
    d.legendreSplit.rootNumber = d.rootNumber := (rfl)

/-- Legendre splitting leaves the completed function unchanged. -/
@[simp, grind =] theorem legendreSplit_completed (d : AnalyticLFunctionData) :
    d.legendreSplit.completed = d.completed := (rfl)

/-- Legendre splitting leaves the polar divisor unchanged. -/
@[simp, grind =] theorem legendreSplit_polarOrder (d : AnalyticLFunctionData) :
    d.legendreSplit.polarOrder = d.polarOrder := (rfl)

/-- Legendre splitting fixes the degree-zero unit record `1`. -/
@[simp]
theorem legendreSplit_one : (1 : AnalyticLFunctionData).legendreSplit = 1 := by
  apply AnalyticLFunctionData.ext <;> simp

/-! ### Commutative semigroup structure, duality, and off-zero equivalence -/

/-- Direct multiplication of analytic $L$-function records is associative and commutative on the
nose. -/
noncomputable instance instCommSemigroup : CommSemigroup AnalyticLFunctionData where
  mul_assoc d₁ d₂ d₃ := AnalyticLFunctionData.ext
    (by simp only [mul_coeff, LSeries.convolution, ArithmeticFunction.toArithmeticFunction_eq_self,
      mul_assoc])
    (mul_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (mul_assoc _ _ _) (mul_assoc _ _ _) (add_assoc _ _ _)
  mul_comm d₁ d₂ := AnalyticLFunctionData.ext
    (by simp only [mul_coeff, LSeries.convolution, mul_comm])
    (mul_comm _ _) (add_comm _ _) (add_comm _ _)
    (mul_comm _ _) (mul_comm _ _) (add_comm _ _)

/-- Multiplying on the left by `1` replaces only the unused zeroth coefficient with `0`. -/
theorem one_mul_eq_update (d : AnalyticLFunctionData) :
    1 * d = { d with coeff := Function.update d.coeff 0 0 } :=
  AnalyticLFunctionData.ext
    (by
      have h1 : toArithmeticFunction (Pi.single 1 (1 : ℂ)) = 1 := by
        ext n
        by_cases hn : n = 1 <;> simp [toArithmeticFunction, hn]
      funext n
      rw [mul_coeff, one_coeff, LSeries.convolution, h1, one_mul]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [toArithmeticFunction]
      · simp [toArithmeticFunction, hn])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Left multiplication by `1` agrees off index zero with `d`. -/
theorem eqOffZero_one_mul (d : AnalyticLFunctionData) : (1 * d).EqOffZero d := by
  rw [one_mul_eq_update]; exact (eqOffZero_update_coeff_zero d 0).symm

/-- Right multiplication by `1` agrees off index zero with `d`. -/
theorem eqOffZero_mul_one (d : AnalyticLFunctionData) : (d * 1).EqOffZero d := by
  rw [mul_comm]; exact eqOffZero_one_mul d

/-- Left multiplication by `1` fixes `d` as a record if and only if `d.coeff 0 = 0`. -/
@[simp]
theorem one_mul_eq_self_iff (d : AnalyticLFunctionData) : 1 * d = d ↔ d.coeff 0 = 0 := by
  rw [eq_iff_eqOffZero_and_coeff_zero]; simp [eqOffZero_one_mul d, eq_comm]

/-- Right multiplication by `1` fixes `d` as a record if and only if `d.coeff 0 = 0`. -/
@[simp]
theorem mul_one_eq_self_iff (d : AnalyticLFunctionData) : d * 1 = d ↔ d.coeff 0 = 0 := by
  rw [mul_comm, one_mul_eq_self_iff]

/-- Off-zero comparison upgrades to strict equality of direct products, because Dirichlet
convolution ignores the zeroth coefficients of both factors and sets the product's zeroth
coefficient to `0`. -/
theorem EqOffZero.mul_eq {d₁ e₁ d₂ e₂ : AnalyticLFunctionData}
    (h₁ : d₁.EqOffZero e₁) (h₂ : d₂.EqOffZero e₂) : d₁ * d₂ = e₁ * e₂ :=
  AnalyticLFunctionData.ext
    (LSeries.convolution_congr (fun hn ↦ h₁.coeff_eq _ hn) (fun hn ↦ h₂.coeff_eq _ hn))
    (by simp [h₁.conductor_eq, h₂.conductor_eq]) (by simp [h₁.gammaR_eq, h₂.gammaR_eq])
    (by simp [h₁.gammaC_eq, h₂.gammaC_eq]) (by simp [h₁.rootNumber_eq, h₂.rootNumber_eq])
    (by simp [h₁.completed_eq, h₂.completed_eq]) (by simp [h₁.polarOrder_eq, h₂.polarOrder_eq])

/-- Off-zero comparison is compatible with direct products. -/
theorem EqOffZero.mul {d₁ e₁ d₂ e₂ : AnalyticLFunctionData}
    (h₁ : d₁.EqOffZero e₁) (h₂ : d₂.EqOffZero e₂) : (d₁ * d₂).EqOffZero (e₁ * e₂) :=
  h₁.mul_eq h₂ ▸ EqOffZero.refl _

/-- Duality distributes strictly over direct products. -/
@[simp]
theorem dual_mul (d₁ d₂ : AnalyticLFunctionData) : (d₁ * d₂).dual = d₁.dual * d₂.dual :=
  AnalyticLFunctionData.ext (funext fun _ ↦ by simp [mul_coeff_apply]) (by simp)
    (by simp [Multiset.map_add]) (by simp [Multiset.map_add]) (by simp)
    (funext fun _ ↦ by simp [Function.comp_def]) (by ext s; simp)

/-- The degree of a direct product is the sum of the degrees. -/
@[simp]
theorem degree_mul (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).degree = d₁.degree + d₂.degree := by
  simp only [degree_def, mul_gammaR, mul_gammaC, Multiset.card_add]; omega

/-- The archimedean gamma factor of a direct product is the product of the gamma factors. -/
@[simp]
theorem gammaFactor_mul (d₁ d₂ : AnalyticLFunctionData) (s : ℂ) :
    (d₁ * d₂).gammaFactor s = d₁.gammaFactor s * d₂.gammaFactor s := by
  simp only [gammaFactor_def, mul_gammaR, mul_gammaC, Multiset.map_add, Multiset.prod_add]; ring

/-- The entire reciprocal gamma factor of a direct product is the product of the reciprocals,
including at archimedean poles where both sides vanish. -/
@[simp]
theorem invGammaFactor_mul (d₁ d₂ : AnalyticLFunctionData) (s : ℂ) :
    (d₁ * d₂).invGammaFactor s = d₁.invGammaFactor s * d₂.invGammaFactor s := by
  simp only [invGammaFactor_def, gammaFactor_mul, mul_inv]

end AnalyticLFunctionData

namespace ArithmeticLFunctionData

/-- The trivial unit arithmetic $L$-function record, whose underlying analytic record is `1`. -/
noncomputable instance instOne : One ArithmeticLFunctionData where
  one := { toAnalyticLFunctionData := 1, coeff_zero := by simp }

/-- Explicit field presentation of `1 : ArithmeticLFunctionData`. -/
theorem one_def :
    (1 : ArithmeticLFunctionData) =
      { toAnalyticLFunctionData := 1, coeff_zero := by simp } := (rfl)

/-- Coercing the unit arithmetic record recovers `1 : AnalyticLFunctionData`. -/
@[simp, grind =] theorem toAnalyticLFunctionData_one :
    (1 : ArithmeticLFunctionData).toAnalyticLFunctionData = 1 := (rfl)

/-- Direct product of arithmetic $L$-function records; Dirichlet convolution automatically preserves
`coeff 0 = 0`. -/
noncomputable instance instMul : Mul ArithmeticLFunctionData where
  mul a₁ a₂ :=
    { toAnalyticLFunctionData := a₁.toAnalyticLFunctionData * a₂.toAnalyticLFunctionData
      coeff_zero := by simp }

/-- Explicit field presentation of the direct product `a₁ * a₂` on `ArithmeticLFunctionData`. -/
theorem mul_def (a₁ a₂ : ArithmeticLFunctionData) :
    a₁ * a₂ =
      { toAnalyticLFunctionData := a₁.toAnalyticLFunctionData * a₂.toAnalyticLFunctionData
        coeff_zero := AnalyticLFunctionData.mul_coeff_zero _ _ } := (rfl)

/-- Coercing a product of arithmetic records recovers the analytic product. -/
@[simp, grind =] theorem toAnalyticLFunctionData_mul (a₁ a₂ : ArithmeticLFunctionData) :
    (a₁ * a₂).toAnalyticLFunctionData =
      a₁.toAnalyticLFunctionData * a₂.toAnalyticLFunctionData := (rfl)

/-- Because arithmetic $L$-function records fix `coeff 0 = 0`, direct multiplication endows
`ArithmeticLFunctionData` with a genuine commutative monoid structure. -/
noncomputable instance instCommMonoid : CommMonoid ArithmeticLFunctionData where
  mul_assoc a₁ a₂ a₃ := ext (mul_assoc _ _ _)
  one_mul a := ext ((AnalyticLFunctionData.one_mul_eq_self_iff _).mpr a.coeff_zero)
  mul_one a := ext ((AnalyticLFunctionData.mul_one_eq_self_iff _).mpr a.coeff_zero)
  mul_comm a₁ a₂ := ext (mul_comm _ _)

/-- The unit arithmetic $L$-function record is self-dual. -/
@[simp] theorem dual_one : (1 : ArithmeticLFunctionData).dual = 1 := by ext1; simp

/-- Duality on arithmetic $L$-function records distributes over direct products. -/
@[simp]
theorem dual_mul (a₁ a₂ : ArithmeticLFunctionData) : (a₁ * a₂).dual = a₁.dual * a₂.dual := by
  ext1; simp

end ArithmeticLFunctionData

namespace AnalyticLFunctionData

/-! ### Analytic conductors, coefficient growth, Dirichlet agreement, and functional equations -/

/-- The analytic conductor at `s` is strictly multiplicative under direct products. -/
@[simp]
theorem analyticConductorAt_mul (d₁ d₂ : AnalyticLFunctionData) (s : ℂ) :
    (d₁ * d₂).analyticConductorAt s = d₁.analyticConductorAt s * d₂.analyticConductorAt s := by
  simp only [analyticConductorAt_def, mul_conductor, PNat.mul_coe, Nat.cast_mul, mul_gammaR,
    mul_gammaC, Multiset.map_add, Multiset.prod_add]; ring

/-- The central analytic conductor at `1 / 2` is strictly multiplicative under direct products. -/
@[simp]
theorem centralAnalyticConductor_mul (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).centralAnalyticConductor =
      d₁.centralAnalyticConductor * d₂.centralAnalyticConductor := by
  simp only [centralAnalyticConductor_def, analyticConductorAt_mul]

/-- Average absolute coefficient growth is preserved under direct products, as the abscissa of
absolute convergence of a Dirichlet convolution is bounded by the maximum of the two abscissas. -/
theorem HasAverageCoefficientGrowth.mul {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasAverageCoefficientGrowth) (h₂ : d₂.HasAverageCoefficientGrowth) :
    (d₁ * d₂).HasAverageCoefficientGrowth := by
  rw [hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le] at h₁ h₂ ⊢
  exact (LSeries.abscissaOfAbsConv_convolution_le d₁.coeff d₂.coeff).trans (max_le h₁ h₂)

/-- Direct product closure of `HasDirichletAgreement` assuming absolute convergence of both
Dirichlet series on the open half-plane `Re s > 1`. -/
theorem HasDirichletAgreement.mul_of_LSeriesSummable {d₁ d₂ : AnalyticLFunctionData}
    (hd₁ : d₁.HasDirichletAgreement) (hd₂ : d₂.HasDirichletAgreement)
    (hs₁ : ∀ s : ℂ, 1 < s.re → LSeriesSummable d₁.coeff s)
    (hs₂ : ∀ s : ℂ, 1 < s.re → LSeriesSummable d₂.coeff s) :
    (d₁ * d₂).HasDirichletAgreement where
  coeff_one := by rw [mul_coeff_one, hd₁.coeff_one, hd₂.coeff_one, mul_one]
  degree_pos := by rw [degree_mul]; exact add_pos hd₁.degree_pos hd₂.degree_pos
  completed_eq s hs := by
    rw [mul_completed_apply, hd₁.completed_eq s hs, hd₂.completed_eq s hs, mul_conductor,
      PNat.mul_coe, Nat.cast_mul, Complex.natCast_mul_cpow, gammaFactor_mul,
      mul_coeff, LSeries_convolution' (hs₁ s hs) (hs₂ s hs)]; ring

/-- Direct product closure of `HasDirichletAgreement` for records with average coefficient
growth. -/
theorem HasDirichletAgreement.mul {d₁ d₂ : AnalyticLFunctionData}
    (hd₁ : d₁.HasDirichletAgreement) (hd₂ : d₂.HasDirichletAgreement)
    (hg₁ : d₁.HasAverageCoefficientGrowth) (hg₂ : d₂.HasAverageCoefficientGrowth) :
    (d₁ * d₂).HasDirichletAgreement :=
  hd₁.mul_of_LSeriesSummable hd₂ (fun _ ↦ hg₁.LSeriesSummable) (fun _ ↦ hg₂.LSeriesSummable)

/-- Direct product closure of `HasFunctionalEquation`. No non-cancellation hypothesis is needed
because `polarOrder` is `ℕ`-valued, so `(d₁ * d₂).polarOrder s = 0` forces both factors to be
regular at `s`. -/
theorem HasFunctionalEquation.mul {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasFunctionalEquation) (h₂ : d₂.HasFunctionalEquation) :
    (d₁ * d₂).HasFunctionalEquation where
  norm_rootNumber := by
    rw [mul_rootNumber, norm_mul, h₁.norm_rootNumber, h₂.norm_rootNumber, mul_one]
  polarOrder_one_sub_conj s := by simp [h₁.polarOrder_one_sub_conj s, h₂.polarOrder_one_sub_conj s]
  completed_eq s hs hs' := by
    simp only [mul_polarOrder, add_apply, Nat.add_eq_zero_iff] at hs hs'
    rw [mul_completed_apply, h₁.completed_eq s hs.1 hs'.1, h₂.completed_eq s hs.2 hs'.2,
      mul_rootNumber, dual_mul, mul_completed_apply]; ring

/-! ### Zero-pole cancellation criterion, entire completions, and finite order -/

private theorem noncancellation_left_of_hasMeromorphicContinuation_mul
    {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hmul : (d₁ * d₂).HasMeromorphicContinuation) :
    ∀ p : ℂ, d₁.polarOrder p = 0 → d₂.polarOrder p ≠ 0 → d₁.completed p ≠ 0 := by
  intro p hp₁ hp₂
  have hp : (d₁ * d₂).polarOrder p ≠ 0 := by simp [hp₁, hp₂]
  have hord := hmul.meromorphicOrderAt_eq p hp
  rw [mul_completed, meromorphicOrderAt_mul (h₁.meromorphic p) (h₂.meromorphic p),
    h₂.meromorphicOrderAt_eq p hp₂, mul_polarOrder, add_apply, hp₁, zero_add] at hord
  have hord0 : meromorphicOrderAt d₁.completed p = 0 := by
    simpa [add_assoc] using congrArg (· + (d₂.polarOrder p : WithTop ℤ)) hord
  exact (h₁.analyticAt p hp₁).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hord0

/-- **Zero-pole cancellation criterion for direct products.** Given two meromorphically continued
records `d₁` and `d₂`, their direct product `d₁ * d₂` has meromorphic continuation with exact
recorded polar divisor `d₁.polarOrder + d₂.polarOrder` if and only if neither factor vanishes at a
regular point where the other factor has a pole. -/
theorem hasMeromorphicContinuation_mul_iff {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation) :
    (d₁ * d₂).HasMeromorphicContinuation ↔
      (∀ p : ℂ, d₁.polarOrder p = 0 → d₂.polarOrder p ≠ 0 → d₁.completed p ≠ 0) ∧
      (∀ p : ℂ, d₂.polarOrder p = 0 → d₁.polarOrder p ≠ 0 → d₂.completed p ≠ 0) := by
  constructor
  · exact fun hmul ↦ ⟨noncancellation_left_of_hasMeromorphicContinuation_mul h₁ h₂ hmul,
      noncancellation_left_of_hasMeromorphicContinuation_mul h₂ h₁ (mul_comm d₁ d₂ ▸ hmul)⟩
  · rintro ⟨hc₁, hc₂⟩
    refine
      { meromorphic := fun p ↦ (h₁.meromorphic p).mul (h₂.meromorphic p)
        meromorphicOrderAt_eq := fun p hp ↦ ?_
        analyticAt := fun p hp ↦ ?_ }
    · rw [mul_completed, meromorphicOrderAt_mul (h₁.meromorphic p) (h₂.meromorphic p),
        mul_polarOrder, add_apply]
      by_cases hp₁ : d₁.polarOrder p = 0
      · have hp₂ : d₂.polarOrder p ≠ 0 := by simpa [hp₁] using hp
        have ho₁ : meromorphicOrderAt d₁.completed p = 0 :=
          (h₁.analyticAt p hp₁).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hc₁ p hp₁ hp₂)
        rw [ho₁, h₂.meromorphicOrderAt_eq p hp₂, hp₁, zero_add, zero_add]
      · by_cases hp₂ : d₂.polarOrder p = 0
        · have ho₂ : meromorphicOrderAt d₂.completed p = 0 :=
            (h₂.analyticAt p hp₂).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
              (hc₂ p hp₂ hp₁)
          rw [h₁.meromorphicOrderAt_eq p hp₁, ho₂, hp₂, add_zero, add_zero]
        · rw [h₁.meromorphicOrderAt_eq p hp₁, h₂.meromorphicOrderAt_eq p hp₂]
          norm_cast
          omega
    · simp only [mul_polarOrder, add_apply, Nat.add_eq_zero_iff] at hp
      exact (h₁.analyticAt p hp.1).mul (h₂.analyticAt p hp.2)

/-- When `d₂` is entire (`d₂.polarOrder = 0`), `d₁ * d₂` has meromorphic continuation with exact
poles if and only if `d₂.completed` never vanishes at a pole of `d₁`. -/
theorem hasMeromorphicContinuation_mul_of_polarOrder_right_eq_zero
    {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hp₂ : d₂.polarOrder = 0) :
    (d₁ * d₂).HasMeromorphicContinuation ↔
      ∀ p : ℂ, d₁.polarOrder p ≠ 0 → d₂.completed p ≠ 0 := by
  rw [hasMeromorphicContinuation_mul_iff h₁ h₂]; simp [hp₂]

/-- When `d₁` is entire (`d₁.polarOrder = 0`), `d₁ * d₂` has meromorphic continuation with exact
poles if and only if `d₁.completed` never vanishes at a pole of `d₂`. -/
theorem hasMeromorphicContinuation_mul_of_polarOrder_left_eq_zero
    {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hp₁ : d₁.polarOrder = 0) :
    (d₁ * d₂).HasMeromorphicContinuation ↔
      ∀ p : ℂ, d₂.polarOrder p ≠ 0 → d₁.completed p ≠ 0 := by
  rw [mul_comm]; exact hasMeromorphicContinuation_mul_of_polarOrder_right_eq_zero h₂ h₁ hp₁

/-- Two meromorphically continued records with identical polar support have an exact-pole product
without any nonvanishing side condition. -/
theorem HasMeromorphicContinuation.mul_of_polarOrder_support_eq
    {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hsupp : d₁.polarOrder.support = d₂.polarOrder.support) :
    (d₁ * d₂).HasMeromorphicContinuation := by
  rw [hasMeromorphicContinuation_mul_iff h₁ h₂]
  have hiff (p : ℂ) : d₁.polarOrder p = 0 ↔ d₂.polarOrder p = 0 := by
    simpa [Finsupp.mem_support_iff] using (Finset.ext_iff.mp hsupp p).not
  exact ⟨fun p hp₁ hp₂ ↦ absurd ((hiff p).mp hp₁) hp₂,
    fun p hp₂ hp₁ ↦ absurd ((hiff p).mpr hp₂) hp₁⟩

/-- Squaring a meromorphically continued record always preserves `HasMeromorphicContinuation`, as
its polar locus coincides with itself so zero-pole cancellation cannot occur. -/
theorem HasMeromorphicContinuation.mul_self {d : AnalyticLFunctionData}
    (h : d.HasMeromorphicContinuation) : (d * d).HasMeromorphicContinuation :=
  h.mul_of_polarOrder_support_eq h rfl

/-- The monic polar polynomial is strictly multiplicative under direct products. -/
@[simp]
theorem polarPolynomial_mul (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).polarPolynomial = d₁.polarPolynomial * d₂.polarPolynomial := by
  simp only [polarPolynomial_def, mul_polarOrder]
  exact Finsupp.prod_add_index' (fun _ ↦ by simp) (fun p m n ↦ pow_add (X - C p) m n)

/-- **Multiplicativity of the repaired entire completion.** For any two meromorphically continued
records `d₁` and `d₂`, `(d₁ * d₂).entireCompletion = d₁.entireCompletion * d₂.entireCompletion`
pointwise on all of `ℂ`, even when zero-pole cancellation prevents `d₁ * d₂` from satisfying
`HasMeromorphicContinuation`. -/
theorem entireCompletion_mul {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation) :
    (d₁ * d₂).entireCompletion = d₁.entireCompletion * d₂.entireCompletion := by
  let g : ℂ → ℂ := fun s ↦ (d₁ * d₂).polarPolynomial.eval s * (d₁ * d₂).completed s
  have hg_mero : Meromorphic g := fun s ↦
    ((AnalyticOnNhd.eval_polynomial (d₁ * d₂).polarPolynomial s trivial).meromorphicAt).mul
      ((h₁.meromorphic s).mul (h₂.meromorphic s))
  have hnf₁ : MeromorphicNFOn (d₁ * d₂).entireCompletion Set.univ := by
    rw [entireCompletion_def]; exact meromorphicNFOn_toMeromorphicNFOn g Set.univ
  have hnf₂ : MeromorphicNFOn (d₁.entireCompletion * d₂.entireCompletion) Set.univ :=
    AnalyticOnNhd.meromorphicNFOn fun s _ ↦
      (h₁.analyticAt_entireCompletion s).mul (h₂.analyticAt_entireCompletion s)
  have hev₁ : (d₁ * d₂).entireCompletion =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    rw [entireCompletion_def]
    exact hg_mero.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ 0)
  have hev₂ : d₁.entireCompletion * d₂.entireCompletion =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    filter_upwards [h₁.entireCompletion_eventuallyEq 0,
      h₂.entireCompletion_eventuallyEq 0] with z hz₁ hz₂
    simp only [Pi.mul_apply, hz₁, hz₂, g, polarPolynomial_mul, Polynomial.eval_mul, mul_completed]
    ring
  funext z
  exact hnf₁.eqOn_of_isPreconnected hnf₂ isPreconnected_univ (Set.mem_univ 0)
    (hev₁.trans hev₂.symm) (Set.mem_univ z)

/-- Pointwise multiplicativity of `entireCompletion` for two meromorphically continued records. -/
@[grind =]
theorem entireCompletion_mul_apply {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation) (s : ℂ) :
    (d₁ * d₂).entireCompletion s = d₁.entireCompletion s * d₂.entireCompletion s := by
  rw [entireCompletion_mul h₁ h₂, Pi.mul_apply]

/-- Finite order of the repaired entire completion is closed under direct products of
meromorphically continued records. -/
theorem IsFiniteOrder.mul {d₁ d₂ : AnalyticLFunctionData}
    (h₁ : d₁.HasMeromorphicContinuation) (h₂ : d₂.HasMeromorphicContinuation)
    (hf₁ : d₁.IsFiniteOrder) (hf₂ : d₂.IsFiniteOrder) :
    (d₁ * d₂).IsFiniteOrder := by
  change TauCeti.IsFiniteOrder (d₁ * d₂).entireCompletion
  rw [entireCompletion_mul h₁ h₂]
  exact TauCeti.IsFiniteOrder.mul hf₁ hf₂

end AnalyticLFunctionData

/-! ### Concrete positive and zero-pole-cancelling negative witnesses -/

/-- The entire completion of `riemannZetaData * riemannZetaData` is `zetaEntireCompletion ^ 2`
written as a pointwise product. -/
@[simp]
theorem riemannZetaData_mul_self_entireCompletion :
    (riemannZetaData * riemannZetaData).entireCompletion =
      zetaEntireCompletion * zetaEntireCompletion := by
  rw [AnalyticLFunctionData.entireCompletion_mul riemannZetaData_hasMeromorphicContinuation
    riemannZetaData_hasMeromorphicContinuation, riemannZetaData_entireCompletion]

/-- Concrete positive witness: `riemannZetaData * riemannZetaData` has degree `2`, satisfies
`HasDirichletAgreement`, `HasMeromorphicContinuation`, and `HasFunctionalEquation`, and has double
poles at `0` and `1`. -/
theorem exists_mul_hasDirichletAgreement_and_double_poles :
    ∃ d : AnalyticLFunctionData,
      d = riemannZetaData * riemannZetaData ∧ d.degree = 2 ∧ d.HasDirichletAgreement ∧
      d.HasMeromorphicContinuation ∧ d.HasFunctionalEquation ∧
      d.polarOrder 0 = 2 ∧ d.polarOrder 1 = 2 :=
  ⟨riemannZetaData * riemannZetaData, rfl, by simp,
    riemannZetaData_hasDirichletAgreement.mul riemannZetaData_hasDirichletAgreement
      riemannZetaData_hasAverageCoefficientGrowth riemannZetaData_hasAverageCoefficientGrowth,
    riemannZetaData_hasMeromorphicContinuation.mul_self,
    riemannZetaData_hasFunctionalEquation.mul riemannZetaData_hasFunctionalEquation,
    by simp, by simp⟩

/-- Concrete negative witness illustrating zero-pole cancellation: `riemannZetaData` (which has a
simple pole at `0`) and the entire record `{ 1 with completed := id }` (which has a simple zero at
`0`) each satisfy `HasMeromorphicContinuation`, whereas their product has a removable singularity
at `0` rather than the recorded pole order `1`, violating `HasMeromorphicContinuation`. -/
theorem exists_hasMeromorphicContinuation_and_not_mul :
    ∃ d₁ d₂ : AnalyticLFunctionData,
      d₁.HasMeromorphicContinuation ∧ d₂.HasMeromorphicContinuation ∧
      ¬ (d₁ * d₂).HasMeromorphicContinuation := by
  let d₂ : AnalyticLFunctionData := { (1 : AnalyticLFunctionData) with completed := id }
  have hd₂ : d₂.HasMeromorphicContinuation :=
    { meromorphic := fun _ ↦ analyticAt_id.meromorphicAt
      meromorphicOrderAt_eq := fun p hp ↦ by simp [d₂] at hp
      analyticAt := fun _ _ ↦ analyticAt_id }
  refine ⟨riemannZetaData, d₂, riemannZetaData_hasMeromorphicContinuation, hd₂, ?_⟩
  rw [AnalyticLFunctionData.hasMeromorphicContinuation_mul_of_polarOrder_right_eq_zero
    riemannZetaData_hasMeromorphicContinuation hd₂ rfl]
  exact fun hno ↦ hno 0 (by simp) rfl

namespace AnalyticLFunctionData

/-! ### Legendre duplication splitting -/

/-- Legendre splitting is idempotent because `gammaC` is cleared to `0` on the first application. -/
@[simp]
theorem legendreSplit_legendreSplit (d : AnalyticLFunctionData) :
    d.legendreSplit.legendreSplit = d.legendreSplit := by
  apply AnalyticLFunctionData.ext <;> simp

/-- Legendre splitting fixes a record if and only if it has no complex gamma shifts. -/
@[simp]
theorem legendreSplit_eq_self_iff (d : AnalyticLFunctionData) :
    d.legendreSplit = d ↔ d.gammaC = 0 := by
  refine ⟨fun h ↦ by simpa using (congrArg gammaC h).symm, fun hC ↦ ?_⟩
  apply AnalyticLFunctionData.ext <;> simp [hC]

/-- Off-zero comparison is preserved by `legendreSplit`. -/
theorem EqOffZero.legendreSplit {d e : AnalyticLFunctionData} (h : d.EqOffZero e) :
    d.legendreSplit.EqOffZero e.legendreSplit where
  coeff_eq n hn := h.coeff_eq n hn
  conductor_eq := h.conductor_eq
  gammaR_eq := by simp [h.gammaR_eq, h.gammaC_eq]
  gammaC_eq := rfl
  rootNumber_eq := h.rootNumber_eq
  completed_eq := h.completed_eq
  polarOrder_eq := h.polarOrder_eq

/-- Legendre splitting preserves the degree `#μ + 2 #ν`. -/
@[simp]
theorem degree_legendreSplit (d : AnalyticLFunctionData) :
    d.legendreSplit.degree = d.degree := by
  simp only [degree_def, legendreSplit_gammaR, legendreSplit_gammaC, Multiset.card_add,
    Multiset.card_map, Multiset.card_zero]; omega

/-- Legendre splitting preserves the archimedean gamma factor at every `s : ℂ` (poles included),
by `Complex.Gammaℝ_mul_Gammaℝ_add_one`. -/
@[simp]
theorem gammaFactor_legendreSplit (d : AnalyticLFunctionData) (s : ℂ) :
    d.legendreSplit.gammaFactor s = d.gammaFactor s := by
  simp only [gammaFactor_def, legendreSplit_gammaR, legendreSplit_gammaC, Multiset.map_add,
    Multiset.prod_add, Multiset.map_map, Function.comp_def, Multiset.map_zero, Multiset.prod_zero,
    mul_one, mul_assoc]
  congr 1; rw [← Multiset.prod_map_mul]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun ν _ ↦ by
    rw [← add_assoc, Complex.Gammaℝ_mul_Gammaℝ_add_one])

/-- Legendre splitting preserves the entire reciprocal gamma factor everywhere on `ℂ`. -/
@[simp]
theorem invGammaFactor_legendreSplit (d : AnalyticLFunctionData) (s : ℂ) :
    d.legendreSplit.invGammaFactor s = d.invGammaFactor s := by
  simp only [invGammaFactor_def, gammaFactor_legendreSplit]

/-- Legendre splitting preserves the analytic conductor at every `s : ℂ`. -/
@[simp]
theorem analyticConductorAt_legendreSplit (d : AnalyticLFunctionData) (s : ℂ) :
    d.legendreSplit.analyticConductorAt s = d.analyticConductorAt s := by
  simp only [analyticConductorAt_def, legendreSplit_conductor, legendreSplit_gammaR,
    legendreSplit_gammaC, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
    Function.comp_def, Multiset.map_zero, Multiset.prod_zero, mul_one, ← Multiset.prod_map_mul,
    ← add_assoc, mul_assoc]

/-- Legendre splitting preserves the central analytic conductor. -/
@[simp]
theorem centralAnalyticConductor_legendreSplit (d : AnalyticLFunctionData) :
    d.legendreSplit.centralAnalyticConductor = d.centralAnalyticConductor := by
  simp only [centralAnalyticConductor_def, analyticConductorAt_legendreSplit]

/-- Legendre splitting commutes strictly with card duality. -/
@[simp]
theorem dual_legendreSplit (d : AnalyticLFunctionData) :
    d.legendreSplit.dual = d.dual.legendreSplit :=
  AnalyticLFunctionData.ext (funext fun _ ↦ by simp) (by simp)
    (by simp [Multiset.map_add, Multiset.map_map]) (by simp) (by simp) (by simp) (by ext s; simp)

/-- Legendre splitting preserves `HasDirichletAgreement` in both directions. -/
@[simp]
theorem hasDirichletAgreement_legendreSplit_iff (d : AnalyticLFunctionData) :
    d.legendreSplit.HasDirichletAgreement ↔ d.HasDirichletAgreement := by
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨h1, by simpa using h2, fun s hs ↦ by simpa using h3 s hs⟩
  · exact ⟨h1, by simpa using h2, fun s hs ↦ by simpa using h3 s hs⟩

/-- Legendre splitting preserves `HasMeromorphicContinuation` in both directions. -/
@[simp]
theorem hasMeromorphicContinuation_legendreSplit_iff (d : AnalyticLFunctionData) :
    d.legendreSplit.HasMeromorphicContinuation ↔ d.HasMeromorphicContinuation := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, h3⟩

/-- Legendre splitting preserves `HasFunctionalEquation` in both directions. -/
@[simp]
theorem hasFunctionalEquation_legendreSplit_iff (d : AnalyticLFunctionData) :
    d.legendreSplit.HasFunctionalEquation ↔ d.HasFunctionalEquation := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨h1, h2, fun s hs hs' ↦ by simpa using h3 s hs hs'⟩

/-- Legendre splitting preserves `HasAverageCoefficientGrowth` in both directions. -/
@[simp]
theorem hasAverageCoefficientGrowth_legendreSplit_iff (d : AnalyticLFunctionData) :
    d.legendreSplit.HasAverageCoefficientGrowth ↔ d.HasAverageCoefficientGrowth := by
  simp only [hasAverageCoefficientGrowth_def, legendreSplit_coeff]

/-- Legendre splitting leaves the polar polynomial unchanged. -/
@[simp]
theorem polarPolynomial_legendreSplit (d : AnalyticLFunctionData) :
    d.legendreSplit.polarPolynomial = d.polarPolynomial := by
  simp only [polarPolynomial_def, legendreSplit_polarOrder]

/-- Legendre splitting leaves the entire completion unchanged on all of `ℂ`. -/
@[simp]
theorem entireCompletion_legendreSplit (d : AnalyticLFunctionData) :
    d.legendreSplit.entireCompletion = d.entireCompletion := by
  simp only [entireCompletion_def, polarPolynomial_legendreSplit, legendreSplit_completed]

/-- Legendre splitting preserves finite order of the entire completion in both directions. -/
theorem isFiniteOrder_legendreSplit_iff (d : AnalyticLFunctionData) :
    d.legendreSplit.IsFiniteOrder ↔ d.IsFiniteOrder :=
  isFiniteOrder_iff_of_entireCompletion_eq (entireCompletion_legendreSplit d)

/-- Legendre splitting is a multiplicative endomorphism of `AnalyticLFunctionData`. -/
@[simp]
theorem legendreSplit_mul (d₁ d₂ : AnalyticLFunctionData) :
    (d₁ * d₂).legendreSplit = d₁.legendreSplit * d₂.legendreSplit :=
  AnalyticLFunctionData.ext rfl rfl
    (by simp only [legendreSplit_gammaR, mul_gammaR, mul_gammaC, Multiset.map_add]; abel)
    (by simp) rfl rfl rfl

end AnalyticLFunctionData

namespace NormalizationTranslation

/-! ### Same-weight arithmetic products -/

/-- The trivial unit normalization translation of weight `w`, pairing `1 : ArithmeticLFunctionData`
with `1 : AnalyticLFunctionData` at any integer weight `w`. -/
noncomputable def one (w : ℤ) : NormalizationTranslation where
  arithmetic := 1
  analytic := 1
  weight := w
  coeff_eq n _ := by by_cases hn1 : n = 1 <;> simp [hn1]
  analytic_coeff_zero := by simp
  conductor_eq := rfl
  gammaR_eq := by simp
  gammaC_eq := by simp
  rootNumber_eq := rfl
  completed_eq _ := by simp
  polarOrder_eq _ := by simp

/-- Field characterization of the trivial unit normalization translation `one w`. -/
theorem one_def (w : ℤ) :
    (one w).arithmetic = 1 ∧ (one w).analytic = 1 ∧ (one w).weight = w := ⟨rfl, rfl, rfl⟩

/-- The arithmetic card of `one w` is `1`. -/
@[simp, grind =] theorem one_arithmetic (w : ℤ) : (one w).arithmetic = 1 := (rfl)

/-- The analytic card of `one w` is `1`. -/
@[simp, grind =] theorem one_analytic (w : ℤ) : (one w).analytic = 1 := (rfl)

/-- The weight of `one w` is `w`. -/
@[simp, grind =] theorem one_weight (w : ℤ) : (one w).weight = w := (rfl)

/-- The canonical translation of the unit arithmetic record at any weight `w` is `one w`. -/
@[simp] theorem of_one (w : ℤ) : of 1 w = one w := ext (by simp) (by simp)

/-- Translating `1 : ArithmeticLFunctionData` at any weight `w` yields `1 : AnalyticLFunctionData`.
-/
theorem of_one_analytic (w : ℤ) : (of 1 w).analytic = 1 := by rw [of_one, one_analytic]

/-- **Same-weight product of normalization translations.** Multiplying two arithmetic cards of the
same weight `w` multiplies their analytic normalizations directly: for every factorization
`p.1 * p.2 = n`, `(p.1 : ℂ) ^ (w / 2) * (p.2 : ℂ) ^ (w / 2) = (n : ℂ) ^ (w / 2)`, while the
conductor prefactors `N₁ ^ (-w / 4)` and `N₂ ^ (-w / 4)` multiply to `(N₁ * N₂) ^ (-w / 4)`. -/
noncomputable def mulSameWeight (T₁ T₂ : NormalizationTranslation)
    (hw : T₁.weight = T₂.weight) : NormalizationTranslation where
  arithmetic := T₁.arithmetic * T₂.arithmetic
  analytic := T₁.analytic * T₂.analytic
  weight := T₁.weight
  coeff_eq n _ := by
    rw [AnalyticLFunctionData.mul_coeff_apply, ArithmeticLFunctionData.toAnalyticLFunctionData_mul,
      AnalyticLFunctionData.mul_coeff_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have ⟨hp₁, hp₂⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    rw [T₁.coeff_eq p.1 hp₁, T₂.coeff_eq p.2 hp₂, ← hw, div_mul_div_comm,
      ← Complex.natCast_mul_cpow, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
  analytic_coeff_zero := by simp
  conductor_eq := by simp
  gammaR_eq := by simp [hw, Multiset.map_add]
  gammaC_eq := by simp [hw, Multiset.map_add]
  rootNumber_eq := by simp
  completed_eq s := by
    rw [AnalyticLFunctionData.mul_completed_apply, T₁.completed_eq, T₂.completed_eq, ← hw,
      ArithmeticLFunctionData.toAnalyticLFunctionData_mul, AnalyticLFunctionData.mul_conductor,
      PNat.mul_coe, Nat.cast_mul, Complex.natCast_mul_cpow,
      AnalyticLFunctionData.mul_completed_apply]; ring
  polarOrder_eq p := by simp [hw]

/-- Field characterization of the same-weight product `T₁.mulSameWeight T₂ hw`. -/
theorem mulSameWeight_def (T₁ T₂ : NormalizationTranslation) (hw : T₁.weight = T₂.weight) :
    (T₁.mulSameWeight T₂ hw).arithmetic = T₁.arithmetic * T₂.arithmetic ∧
      (T₁.mulSameWeight T₂ hw).analytic = T₁.analytic * T₂.analytic ∧
      (T₁.mulSameWeight T₂ hw).weight = T₁.weight := ⟨rfl, rfl, rfl⟩

/-- The arithmetic card of `mulSameWeight` is the product of the arithmetic cards. -/
@[simp, grind =]
theorem mulSameWeight_arithmetic (T₁ T₂ : NormalizationTranslation) (hw : T₁.weight = T₂.weight) :
    (T₁.mulSameWeight T₂ hw).arithmetic = T₁.arithmetic * T₂.arithmetic := (rfl)

/-- The analytic card of `mulSameWeight` is the product of the analytic cards. -/
@[simp, grind =]
theorem mulSameWeight_analytic (T₁ T₂ : NormalizationTranslation) (hw : T₁.weight = T₂.weight) :
    (T₁.mulSameWeight T₂ hw).analytic = T₁.analytic * T₂.analytic := (rfl)

/-- The weight of `mulSameWeight` is the common weight `T₁.weight`. -/
@[simp, grind =]
theorem mulSameWeight_weight (T₁ T₂ : NormalizationTranslation) (hw : T₁.weight = T₂.weight) :
    (T₁.mulSameWeight T₂ hw).weight = T₁.weight := (rfl)

/-- Same-weight translation multiplication is commutative. -/
theorem mulSameWeight_comm (T₁ T₂ : NormalizationTranslation) (hw : T₁.weight = T₂.weight) :
    T₁.mulSameWeight T₂ hw = T₂.mulSameWeight T₁ hw.symm :=
  ext (mul_comm _ _) hw

/-- Duality commutes with same-weight products of normalization translations. -/
@[simp]
theorem dual_mulSameWeight (T₁ T₂ : NormalizationTranslation) (hw : T₁.weight = T₂.weight) :
    (T₁.mulSameWeight T₂ hw).dual = T₁.dual.mulSameWeight T₂.dual (by simpa using hw) :=
  ext (by simp) (by simp)

/-- The canonical weight-`w` translation of a product of arithmetic cards is the same-weight
product of their individual translations. -/
theorem of_mul (a₁ a₂ : ArithmeticLFunctionData) (w : ℤ) :
    of (a₁ * a₂) w = (of a₁ w).mulSameWeight (of a₂ w) (by simp) :=
  ext (by simp) (by simp)

/-- Translating a product of arithmetic cards at a common weight `w` multiplies their analytic
normalizations. -/
@[simp]
theorem of_mul_analytic (a₁ a₂ : ArithmeticLFunctionData) (w : ℤ) :
    (of (a₁ * a₂) w).analytic = (of a₁ w).analytic * (of a₂ w).analytic := by
  rw [of_mul, mulSameWeight_analytic]

end NormalizationTranslation

end TauCeti.LFunctions
