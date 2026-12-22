module

public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Discrete and Continuous Darboux Polynomials, Cofactor Ansatzes, and Inverse-Density Measures

Foundational definitions and `@[simp]` / `grind` API for discrete and continuous Darboux
polynomials and functions on `ι → ℝ`, rational cofactor ansatzes, finite-degree discrete Darboux
submodules, polynomial Lie derivatives, integer-power and real-power Darboux products,
inverse-density Lebesgue measures, and coordinate vector-field divergence (verified under standard
Lean axioms).

## Main declarations

- `ODE.IsDiscreteDarbouxFunOn`, `ODE.IsDiscreteDarbouxOn`, `ODE.IsRationalFunOn`,
  `ODE.ansatzCofactor`, `ODE.ansatzExponents`, `ODE.discreteDarbouxLinearMap`,
  `ODE.discreteDarbouxSubmodule`: discrete Darboux predicates, rational cofactor ansatzes,
  exponent search sets, and finite-degree kernel submodules.
- `ODE.polyLieDeriv`, `ODE.IsContinuousDarbouxPoly`, `ODE.IsContinuousDarbouxOn`,
  `ODE.darbouxZPowProd`, `ODE.darbouxZPowCofactor`, `ODE.darbouxRPowProd`,
  `ODE.darbouxRPowCofactor`: polynomial and analytic Lie-derivative Darboux predicates and
  integer-power and real-power Darboux products and cofactors.
- `ODE.invDensityMeasure`, `ODE.vectorFieldDiv`: inverse-density Lebesgue measure `|p(x)|⁻¹ dx`
  and coordinate divergence `tr(J_f(x))`.

## References

* G. R. W. Quispel, D. I. McLaren, C. Evripidou, *Deducing properties of ODEs from their
  discretization*, arXiv:2104.05951 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

open MeasureTheory
open scoped BigOperators Matrix

/-! ## 1. Discrete Darboux Predicates, Rational Cofactor Ansatzes, and Degree Submodules -/

/-- Discrete Darboux property for a function `p : (ι → ℝ) → ℝ` along `ϕ` on `U` with cofactor
`C : (ι → ℝ) → ℝ`: `p (ϕ x) = C x * p x` for all `x ∈ U`. -/
def IsDiscreteDarbouxFunOn {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (p C : (ι → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, p (ϕ x) = C x * p x

theorem isDiscreteDarbouxFunOn_def {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (p C : (ι → ℝ) → ℝ) :
    IsDiscreteDarbouxFunOn ϕ U p C = ∀ x ∈ U, p (ϕ x) = C x * p x := by rfl

@[simp, grind =] theorem isDiscreteDarbouxFunOn_iff {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} {p C : (ι → ℝ) → ℝ} :
    IsDiscreteDarbouxFunOn ϕ U p C ↔ ∀ x ∈ U, p (ϕ x) = C x * p x := by rfl

/-- Discrete Darboux property for a multivariate polynomial `P : MvPolynomial ι ℝ` along `ϕ`
on `U` with cofactor `C : (ι → ℝ) → ℝ`: `MvPolynomial.eval (ϕ x) P = C x * MvPolynomial.eval x P`
for all `x ∈ U`. -/
def IsDiscreteDarbouxOn {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (P : MvPolynomial ι ℝ) (C : (ι → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, MvPolynomial.eval (ϕ x) P = C x * MvPolynomial.eval x P

theorem isDiscreteDarbouxOn_def {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (P : MvPolynomial ι ℝ) (C : (ι → ℝ) → ℝ) :
    IsDiscreteDarbouxOn ϕ U P C =
      ∀ x ∈ U, MvPolynomial.eval (ϕ x) P = C x * MvPolynomial.eval x P := by rfl

@[simp, grind =] theorem isDiscreteDarbouxOn_iff {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} {P : MvPolynomial ι ℝ} {C : (ι → ℝ) → ℝ} :
    IsDiscreteDarbouxOn ϕ U P C ↔
      ∀ x ∈ U, MvPolynomial.eval (ϕ x) P = C x * MvPolynomial.eval x P := by rfl

/-- A real-valued function `C : (ι → ℝ) → ℝ` is rational on `U` if there exist polynomials
`N, D : MvPolynomial ι ℝ` such that `D` is nonvanishing on `U` and `C x = N(x) / D(x)` on `U`. -/
def IsRationalFunOn {ι : Type*} (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) : Prop :=
  ∃ N D : MvPolynomial ι ℝ,
    (∀ x ∈ U, MvPolynomial.eval x D ≠ 0) ∧
      ∀ x ∈ U, C x = MvPolynomial.eval x N / MvPolynomial.eval x D

theorem isRationalFunOn_def {ι : Type*} (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) :
    IsRationalFunOn U C =
      (∃ N D : MvPolynomial ι ℝ,
        (∀ x ∈ U, MvPolynomial.eval x D ≠ 0) ∧
          ∀ x ∈ U, C x = MvPolynomial.eval x N / MvPolynomial.eval x D) := by rfl

@[simp, grind =] theorem isRationalFunOn_iff {ι : Type*} {U : Set (ι → ℝ)}
    {C : (ι → ℝ) → ℝ} :
    IsRationalFunOn U C ↔
      ∃ N D : MvPolynomial ι ℝ,
        (∀ x ∈ U, MvPolynomial.eval x D ≠ 0) ∧
          ∀ x ∈ U, C x = MvPolynomial.eval x N / MvPolynomial.eval x D := by rfl

/-- Rational cofactor ansatz built from numerator factors `K : Fin l → MvPolynomial ι ℝ`,
denominator factors `D : Fin m → MvPolynomial ι ℝ`, sign `ε : Bool`, and exponent tuples
`f : Fin l → ℕ`, `g : Fin m → ℕ`. -/
noncomputable def ansatzCofactor {ι : Type*} {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ)
    (x : ι → ℝ) : ℝ :=
  (if ε then 1 else -1) *
    (∏ i, MvPolynomial.eval x (K i) ^ f i) / (∏ j, MvPolynomial.eval x (D j) ^ g j)

theorem ansatzCofactor_def {ι : Type*} {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ) :
    ansatzCofactor K D ε f g = fun x ↦
      (if ε then 1 else -1) *
        (∏ i, MvPolynomial.eval x (K i) ^ f i) / (∏ j, MvPolynomial.eval x (D j) ^ g j) := by rfl

@[simp, grind =] theorem ansatzCofactor_apply {ι : Type*} {l m : ℕ}
    (K : Fin l → MvPolynomial ι ℝ) (D : Fin m → MvPolynomial ι ℝ) (ε : Bool)
    (f : Fin l → ℕ) (g : Fin m → ℕ) (x : ι → ℝ) :
    ansatzCofactor K D ε f g x =
      (if ε then 1 else -1) *
        (∏ i, MvPolynomial.eval x (K i) ^ f i) / (∏ j, MvPolynomial.eval x (D j) ^ g j) := by rfl

/-- Finite-degree exponent search set `ansatzExponents K D d` of triples `(ε, f, g)` whose
weighted numerator and denominator degrees are both bounded by `d`. -/
def ansatzExponents {ι : Type*} {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (d : ℕ) :
    Set (Bool × (Fin l → ℕ) × (Fin m → ℕ)) :=
  { q | (∑ i, q.2.1 i * (K i).totalDegree) ≤ d ∧
    (∑ j, q.2.2 j * (D j).totalDegree) ≤ d }

theorem ansatzExponents_def {ι : Type*} {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (d : ℕ) :
    ansatzExponents K D d =
      { q | (∑ i, q.2.1 i * (K i).totalDegree) ≤ d ∧
        (∑ j, q.2.2 j * (D j).totalDegree) ≤ d } := by rfl

@[simp, grind =] theorem mem_ansatzExponents_iff {ι : Type*} {l m : ℕ}
    {K : Fin l → MvPolynomial ι ℝ} {D : Fin m → MvPolynomial ι ℝ} {d : ℕ}
    {q : Bool × (Fin l → ℕ) × (Fin m → ℕ)} :
    q ∈ ansatzExponents K D d ↔
      (∑ i, q.2.1 i * (K i).totalDegree) ≤ d ∧
        (∑ j, q.2.2 j * (D j).totalDegree) ≤ d := by rfl

/-- The `ℝ`-linear evaluation defect map `P ↦ (x ↦ P(ϕ x) - C(x) P(x))` on polynomials of
total degree at most `d` over `U`. -/
noncomputable def discreteDarbouxLinearMap {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) (d : ℕ) :
    MvPolynomial.restrictTotalDegree ι ℝ d →ₗ[ℝ] (U → ℝ) where
  toFun P x := MvPolynomial.eval (ϕ x.val) P.val - C x.val * MvPolynomial.eval x.val P.val
  map_add' P Q := by
    ext x
    simp only [Submodule.coe_add, MvPolynomial.eval_add, Pi.add_apply]
    ring
  map_smul' r P := by
    ext x
    simp only [SetLike.val_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem discreteDarbouxLinearMap_def {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) (d : ℕ) :
    DFunLike.coe (discreteDarbouxLinearMap ϕ U C d) =
      fun P (x : U) ↦ MvPolynomial.eval (ϕ x.val) P.val -
          C x.val * MvPolynomial.eval x.val P.val := by
  rfl

@[simp, grind =] theorem discreteDarbouxLinearMap_apply {ι : Type*}
    (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) (d : ℕ)
    (P : MvPolynomial.restrictTotalDegree ι ℝ d) (x : U) :
    discreteDarbouxLinearMap ϕ U C d P x =
      MvPolynomial.eval (ϕ x.val) P.val - C x.val * MvPolynomial.eval x.val P.val := by rfl

/-- The `ℝ`-submodule of polynomials of total degree at most `d` that are discrete Darboux
polynomials along `ϕ` on `U` with cofactor `C`. -/
noncomputable def discreteDarbouxSubmodule {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) (d : ℕ) :
    Submodule ℝ (MvPolynomial.restrictTotalDegree ι ℝ d) :=
  LinearMap.ker (discreteDarbouxLinearMap ϕ U C d)

theorem discreteDarbouxSubmodule_def {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) (d : ℕ) :
    discreteDarbouxSubmodule ϕ U C d =
      LinearMap.ker (discreteDarbouxLinearMap ϕ U C d) := by rfl

/-- Membership in `ODE.discreteDarbouxSubmodule` characterizes discrete Darboux polynomials. -/
@[simp, grind =] theorem mem_discreteDarbouxSubmodule_iff {ι : Type*}
    {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {C : (ι → ℝ) → ℝ} {d : ℕ}
    {P : MvPolynomial.restrictTotalDegree ι ℝ d} :
    P ∈ discreteDarbouxSubmodule ϕ U C d ↔
      ∀ x ∈ U, MvPolynomial.eval (ϕ x) P.val = C x * MvPolynomial.eval x P.val := by
  rw [discreteDarbouxSubmodule_def, LinearMap.mem_ker, funext_iff, Subtype.forall]
  simp only [discreteDarbouxLinearMap_apply, Pi.zero_apply, sub_eq_zero]

/-! ## 2. Continuous Darboux Polynomials, Functions, and Power Products -/

/-- Algebraic Lie derivative `∑ i, F i * ∂_i P` of a multivariate polynomial `P` along a
polynomial vector field `F : ι → MvPolynomial ι ℝ`. -/
noncomputable def polyLieDeriv {ι : Type*} [Fintype ι] (F : ι → MvPolynomial ι ℝ)
    (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i, F i * MvPolynomial.pderiv i P

theorem polyLieDeriv_def {ι : Type*} [Fintype ι] (F : ι → MvPolynomial ι ℝ)
    (P : MvPolynomial ι ℝ) :
    polyLieDeriv F P = ∑ i, F i * MvPolynomial.pderiv i P := by rfl

@[simp, grind =] theorem polyLieDeriv_apply {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial ι ℝ) (P : MvPolynomial ι ℝ) :
    polyLieDeriv F P = ∑ i, F i * MvPolynomial.pderiv i P := by rfl

/-- Algebraic continuous Darboux property for a polynomial `P : MvPolynomial ι ℝ` along a
polynomial vector field `F` with polynomial cofactor `Cbar`: `polyLieDeriv F P = Cbar * P`. -/
def IsContinuousDarbouxPoly {ι : Type*} [Fintype ι] (F : ι → MvPolynomial ι ℝ)
    (P Cbar : MvPolynomial ι ℝ) : Prop :=
  polyLieDeriv F P = Cbar * P

theorem isContinuousDarbouxPoly_def {ι : Type*} [Fintype ι] (F : ι → MvPolynomial ι ℝ)
    (P Cbar : MvPolynomial ι ℝ) :
    IsContinuousDarbouxPoly F P Cbar = (polyLieDeriv F P = Cbar * P) := by rfl

@[simp, grind =] theorem isContinuousDarbouxPoly_iff {ι : Type*} [Fintype ι]
    {F : ι → MvPolynomial ι ℝ} {P Cbar : MvPolynomial ι ℝ} :
    IsContinuousDarbouxPoly F P Cbar ↔ polyLieDeriv F P = Cbar * P := by rfl

/-- Analytic continuous Darboux property for a function `p : (ι → ℝ) → ℝ` along a vector field
`f : (ι → ℝ) → (ι → ℝ)` on `U` with cofactor `cbar : (ι → ℝ) → ℝ`: `p` is differentiable on
`U` and `ODE.lieDeriv f p x = cbar x * p x` for all `x ∈ U`. -/
def IsContinuousDarbouxOn {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (p cbar : (ι → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, DifferentiableAt ℝ p x ∧ ODE.lieDeriv f p x = cbar x * p x

theorem isContinuousDarbouxOn_def {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (p cbar : (ι → ℝ) → ℝ) :
    IsContinuousDarbouxOn f U p cbar =
      ∀ x ∈ U, DifferentiableAt ℝ p x ∧ ODE.lieDeriv f p x = cbar x * p x := by rfl

@[simp, grind =] theorem isContinuousDarbouxOn_iff {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ} :
    IsContinuousDarbouxOn f U p cbar ↔
      ∀ x ∈ U, DifferentiableAt ℝ p x ∧ ODE.lieDeriv f p x = cbar x * p x := by rfl

/-- Integer-power Darboux product `∏ r, p r x ^ α r` for a finite family of functions
`p : k → (ι → ℝ) → ℝ` and integer exponents `α : k → ℤ`. -/
noncomputable def darbouxZPowProd {ι k : Type*} [Fintype k] (p : k → (ι → ℝ) → ℝ)
    (α : k → ℤ) (x : ι → ℝ) : ℝ :=
  ∏ r, p r x ^ α r

theorem darbouxZPowProd_def {ι k : Type*} [Fintype k] (p : k → (ι → ℝ) → ℝ)
    (α : k → ℤ) :
    darbouxZPowProd p α = fun x ↦ ∏ r, p r x ^ α r := by rfl

@[simp, grind =] theorem darbouxZPowProd_apply {ι k : Type*} [Fintype k]
    (p : k → (ι → ℝ) → ℝ) (α : k → ℤ) (x : ι → ℝ) :
    darbouxZPowProd p α x = ∏ r, p r x ^ α r := by rfl

/-- Combined cofactor `∑ r, (α r : ℝ) * cbar r x` for an integer-power Darboux product. -/
noncomputable def darbouxZPowCofactor {ι k : Type*} [Fintype k] (cbar : k → (ι → ℝ) → ℝ)
    (α : k → ℤ) (x : ι → ℝ) : ℝ :=
  ∑ r, (α r : ℝ) * cbar r x

theorem darbouxZPowCofactor_def {ι k : Type*} [Fintype k] (cbar : k → (ι → ℝ) → ℝ)
    (α : k → ℤ) :
    darbouxZPowCofactor cbar α = fun x ↦ ∑ r, (α r : ℝ) * cbar r x := by rfl

@[simp, grind =] theorem darbouxZPowCofactor_apply {ι k : Type*} [Fintype k]
    (cbar : k → (ι → ℝ) → ℝ) (α : k → ℤ) (x : ι → ℝ) :
    darbouxZPowCofactor cbar α x = ∑ r, (α r : ℝ) * cbar r x := by rfl

/-- Real-power Darboux product `∏ r, Real.rpow (p r x) (α r)` for a finite family of functions
`p : k → (ι → ℝ) → ℝ` and real exponents `α : k → ℝ`. -/
noncomputable def darbouxRPowProd {ι k : Type*} [Fintype k] (p : k → (ι → ℝ) → ℝ)
    (α : k → ℝ) (x : ι → ℝ) : ℝ :=
  ∏ r, Real.rpow (p r x) (α r)

theorem darbouxRPowProd_def {ι k : Type*} [Fintype k] (p : k → (ι → ℝ) → ℝ)
    (α : k → ℝ) :
    darbouxRPowProd p α = fun x ↦ ∏ r, Real.rpow (p r x) (α r) := by rfl

@[simp, grind =] theorem darbouxRPowProd_apply {ι k : Type*} [Fintype k]
    (p : k → (ι → ℝ) → ℝ) (α : k → ℝ) (x : ι → ℝ) :
    darbouxRPowProd p α x = ∏ r, Real.rpow (p r x) (α r) := by rfl

/-- Combined cofactor `∑ r, α r * cbar r x` for a real-power Darboux product. -/
noncomputable def darbouxRPowCofactor {ι k : Type*} [Fintype k] (cbar : k → (ι → ℝ) → ℝ)
    (α : k → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ r, α r * cbar r x

theorem darbouxRPowCofactor_def {ι k : Type*} [Fintype k] (cbar : k → (ι → ℝ) → ℝ)
    (α : k → ℝ) :
    darbouxRPowCofactor cbar α = fun x ↦ ∑ r, α r * cbar r x := by rfl

@[simp, grind =] theorem darbouxRPowCofactor_apply {ι k : Type*} [Fintype k]
    (cbar : k → (ι → ℝ) → ℝ) (α : k → ℝ) (x : ι → ℝ) :
    darbouxRPowCofactor cbar α x = ∑ r, α r * cbar r x := by rfl

/-! ## 3. Inverse-Density Measure and Vector-Field Divergence -/

/-- Inverse-density measure `|p(x)|⁻¹ dx` on `ι → ℝ` defined as Lebesgue `volume` weighted by
`ENNReal.ofReal (|p x|)⁻¹`. -/
noncomputable def invDensityMeasure {ι : Type*} [Fintype ι] (p : (ι → ℝ) → ℝ) :
    Measure (ι → ℝ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (|p x|)⁻¹)

theorem invDensityMeasure_def {ι : Type*} [Fintype ι] (p : (ι → ℝ) → ℝ) :
    invDensityMeasure p = volume.withDensity (fun x ↦ ENNReal.ofReal (|p x|)⁻¹) := by rfl

@[simp, grind =] theorem invDensityMeasure_apply {ι : Type*} [Fintype ι]
    (p : (ι → ℝ) → ℝ) {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    invDensityMeasure p s = ∫⁻ x in s, ENNReal.ofReal (|p x|)⁻¹ ∂volume := by
  exact withDensity_apply _ hs

/-- Coordinate divergence `div f(x) = tr(J_f(x))` of a vector field `f : (ι → ℝ) → (ι → ℝ)`,
defined via `NumericalAnalysis.jacobianMatrix`. -/
noncomputable def vectorFieldDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  (NumericalAnalysis.jacobianMatrix f x).trace

theorem vectorFieldDiv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    vectorFieldDiv f x = (NumericalAnalysis.jacobianMatrix f x).trace := by rfl

@[simp, grind =] theorem vectorFieldDiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    vectorFieldDiv f x = (NumericalAnalysis.jacobianMatrix f x).trace := by rfl

end ODE

end
