module

public import PaperLib.AlgebraicGeometry.Toric.InvariantDivisor
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Cox Homogeneous Coordinate Rings, Irrelevant Ideals, and Chart Localizations

For a finite fan `Φ` in an integral lattice `i : N →+ V` and a commutative semiring or ring `R`,
David Cox's homogeneous coordinate ring is `MvPolynomial Φ.Ray R`, graded by `Φ.ToricClassGroup` via
`Φ.coxDivisorHom` and `Φ.coxDegreeHom`, with cone-complement monomials `Φ.coxConeMonomial R σ` and
monomial irrelevant ideal `Φ.coxIrrelevantIdeal R`. We establish the `DirectSum.Decomposition` and
`GradedAlgebra` instances, monomial and coordinate-transversal characterizations, radicality over
reduced rings, the unit/top criterion, simplicial face complexes and Alexander duality, the Laurent
chart localization `IsLocalization.Away (Φ.coxConeMonomial R σ)` and degree-zero `R[S_σ]`
isomorphism under `Φ.HasSpanningRays`, and concrete witnesses on `ℙ¹` and `𝔸¹`.

## Main declarations

- `TauCeti.Toric.Fan.CoxRing`, `TauCeti.Toric.Fan.coxDivisorHom`, `TauCeti.Toric.Fan.coxDegreeHom`,
  `TauCeti.Toric.Fan.coxHomogeneousSubmodule`, `TauCeti.Toric.Fan.complRayFinset`,
  `TauCeti.Toric.Fan.coxConeMonomial`, `TauCeti.Toric.Fan.coxIrrelevantIdeal`: Cox coordinate
  algebra, `ToricClassGroup` grading, cone-complement monomials, and irrelevant ideal.
- `TauCeti.Toric.Fan.mem_coxIrrelevantIdeal_iff`, `TauCeti.Toric.Fan.IsCoxTransversal`,
  `TauCeti.Toric.Fan.coxIrrelevantIdeal_eq_iInf_span_X`,
  `TauCeti.Toric.Fan.isRadical_coxIrrelevantIdeal`,
  `TauCeti.Toric.Fan.coxIrrelevantIdeal_eq_top_iff`: monomial, radicality, and top criteria.
- `TauCeti.Toric.Fan.coneRayFinset`, `TauCeti.Toric.Fan.rayLowerSet`,
  `TauCeti.Toric.Fan.raySimplicialComplex`,
  `TauCeti.Toric.Fan.exists_complRayFinset_subset_iff_sdiff_mem`: simplicial ray complex and
  Alexander duality.
- `TauCeti.Toric.Fan.coxChartSubmonoid`, `TauCeti.Toric.Fan.toCoxChartAlgHom`,
  `TauCeti.Toric.Fan.isLocalization_away_coxChart`,
  `TauCeti.Toric.Fan.localizationAwayCoxConeMonomialAlgEquiv`,
  `TauCeti.Toric.Fan.coxChartDegreeZeroSubalgebra`,
  `TauCeti.Toric.Fan.dualSemigroupCoxChartAlgEquiv`,
  `TauCeti.Toric.Fan.dualSemigroupLocalizationCoxChartAlgEquiv`: chart localization and `R[S_σ]`
  degree-zero isomorphism.
- `TauCeti.Toric.coxIrrelevantIdeal_projectiveLineFan`,
  `TauCeti.Toric.coxIrrelevantIdeal_projectiveLineFan_int_ne_top`,
  `TauCeti.Toric.coxIrrelevantIdeal_affineRayFan_int_eq_top`: concrete `ℙ¹` and `𝔸¹` witnesses.
-/

public section

namespace TauCeti.Toric.Fan

/-! ### 1. Cox Coordinate Algebra, Class-Group Grading, and Irrelevant Ideal -/

section CoxRingAndGrading

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The Cox homogeneous coordinate ring `R[x_ρ : ρ ∈ Φ.Ray]` of a finite fan `Φ` over `R`. -/
abbrev CoxRing (Φ : Fan i) (R : Type*) [CommSemiring R] : Type _ := MvPolynomial Φ.Ray R

/-- Effective Weil divisor homomorphism `(Φ.Ray →₀ ℕ) →+ (Φ.Ray →₀ ℤ)` (`a ↦ ∑_ρ a(ρ) D_ρ`). -/
noncomputable def coxDivisorHom (Φ : Fan i) : (Φ.Ray →₀ ℕ) →+ (Φ.Ray →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

/-- Definitional unfolding of `Φ.coxDivisorHom`. -/
theorem coxDivisorHom_def (Φ : Fan i) :
    Φ.coxDivisorHom = Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) := (rfl)

/-- Evaluation of `Φ.coxDivisorHom a` at a ray `ρ`. -/
@[simp, grind =] theorem coxDivisorHom_apply (Φ : Fan i) (a : Φ.Ray →₀ ℕ) (ρ : Φ.Ray) :
    Φ.coxDivisorHom a ρ = (a ρ : ℤ) := by simp [coxDivisorHom_def]

/-- Action of `Φ.coxDivisorHom` on a single-ray exponent `Finsupp.single ρ n`. -/
@[simp, grind =] theorem coxDivisorHom_single (Φ : Fan i) (ρ : Φ.Ray) (n : ℕ) :
    Φ.coxDivisorHom (Finsupp.single ρ n) = Finsupp.single ρ (n : ℤ) := by
  simp [coxDivisorHom_def, Finsupp.mapRange_single]

/-- `Φ.coxDivisorHom` is injective because `ℕ → ℤ` is injective. -/
theorem coxDivisorHom_injective (Φ : Fan i) : Function.Injective Φ.coxDivisorHom :=
  fun _ _ hab ↦ Finsupp.ext fun ρ ↦ by simpa using DFunLike.congr_fun hab ρ

/-- Every divisor in the image of `Φ.coxDivisorHom` is effective. -/
theorem isEffectiveDivisor_coxDivisorHom (Φ : Fan i) (a : Φ.Ray →₀ ℕ) :
    IsEffectiveDivisor (Φ.coxDivisorHom a) := by rw [isEffectiveDivisor_iff]; intro ρ; simp

/-- Class-group degree homomorphism `deg_Φ : (Φ.Ray →₀ ℕ) →+ Φ.ToricClassGroup` (`a ↦ [D(a)]`). -/
noncomputable def coxDegreeHom (Φ : Fan i) : (Φ.Ray →₀ ℕ) →+ Φ.ToricClassGroup :=
  Φ.toToricClassGroup.comp Φ.coxDivisorHom

/-- Definitional unfolding of `Φ.coxDegreeHom`. -/
theorem coxDegreeHom_def (Φ : Fan i) :
    Φ.coxDegreeHom = Φ.toToricClassGroup.comp Φ.coxDivisorHom := (rfl)

/-- Evaluation of `Φ.coxDegreeHom` on an exponent vector `a`. -/
@[simp, grind =] theorem coxDegreeHom_apply (Φ : Fan i) (a : Φ.Ray →₀ ℕ) :
    Φ.coxDegreeHom a = Φ.toToricClassGroup (Φ.coxDivisorHom a) := (rfl)

/-- Evaluation of `Φ.coxDegreeHom` on a single-ray exponent `Finsupp.single ρ n`. -/
@[grind =] theorem coxDegreeHom_single (Φ : Fan i) (ρ : Φ.Ray) (n : ℕ) :
    Φ.coxDegreeHom (Finsupp.single ρ n) = n • Φ.toToricClassGroup (Φ.primeDivisor ρ) := by
  rw [coxDegreeHom_apply, coxDivisorHom_single, primeDivisor_def]
  have hsingle : Finsupp.single ρ (n : ℤ) = n • Finsupp.single ρ (1 : ℤ) := by simp
  rw [hsingle, map_nsmul]

/-- Class-group weight `ρ ↦ [D_ρ]` assigning each variable `X ρ` its prime divisor class. -/
noncomputable def coxRayWeight (Φ : Fan i) (ρ : Φ.Ray) : Φ.ToricClassGroup :=
  Φ.toToricClassGroup (Φ.primeDivisor ρ)

/-- Evaluation of `Φ.coxRayWeight` at a ray `ρ`. -/
@[simp, grind =] theorem coxRayWeight_apply (Φ : Fan i) (ρ : Φ.Ray) :
    Φ.coxRayWeight ρ = Φ.toToricClassGroup (Φ.primeDivisor ρ) := (rfl)

/-- `Finsupp.weight Φ.coxRayWeight` coincides with `Φ.coxDegreeHom`. -/
@[simp] theorem weight_coxRayWeight_eq_coxDegreeHom (Φ : Fan i) :
    Finsupp.weight Φ.coxRayWeight = Φ.coxDegreeHom := by
  ext ρ; simp [Finsupp.weight_apply, primeDivisor_def]

/-- Pointwise equality `Finsupp.weight Φ.coxRayWeight a = Φ.coxDegreeHom a`. -/
@[grind =] theorem weight_coxRayWeight_apply (Φ : Fan i) (a : Φ.Ray →₀ ℕ) :
    Finsupp.weight Φ.coxRayWeight a = Φ.coxDegreeHom a :=
  DFunLike.congr_fun Φ.weight_coxRayWeight_eq_coxDegreeHom a

/-- The `α`-homogeneous `R`-submodule `Cox_R(Φ)_α ⊆ MvPolynomial Φ.Ray R` (`α : Cl(Φ)`). -/
@[expose] noncomputable def coxHomogeneousSubmodule (Φ : Fan i) (R : Type*) [CommSemiring R]
    (α : Φ.ToricClassGroup) : Submodule R (MvPolynomial Φ.Ray R) :=
  MvPolynomial.weightedHomogeneousSubmodule R Φ.coxRayWeight α

/-- Definitional unfolding of `Φ.coxHomogeneousSubmodule R α`. -/
theorem coxHomogeneousSubmodule_def (Φ : Fan i) (R : Type*) [CommSemiring R]
    (α : Φ.ToricClassGroup) :
    Φ.coxHomogeneousSubmodule R α = MvPolynomial.weightedHomogeneousSubmodule R Φ.coxRayWeight α :=
  (rfl)

/-- Membership in `Φ.coxHomogeneousSubmodule R α` holds iff every exponent in `f.support` has
`Φ.coxDegreeHom`-degree `α`. -/
@[grind =] theorem mem_coxHomogeneousSubmodule_iff (Φ : Fan i) {R : Type*} [CommSemiring R]
    {α : Φ.ToricClassGroup} {f : MvPolynomial Φ.Ray R} :
    f ∈ Φ.coxHomogeneousSubmodule R α ↔ ∀ a ∈ f.support, Φ.coxDegreeHom a = α := by
  rw [coxHomogeneousSubmodule_def, MvPolynomial.mem_weightedHomogeneousSubmodule,
    MvPolynomial.IsWeightedHomogeneous]
  exact forall_congr' fun a ↦ by rw [MvPolynomial.mem_support_iff, Φ.weight_coxRayWeight_apply]

/-- Every monomial `monomial a r` belongs to `Φ.coxHomogeneousSubmodule R (Φ.coxDegreeHom a)`. -/
theorem monomial_mem_coxHomogeneousSubmodule (Φ : Fan i) (R : Type*) [CommSemiring R]
    (a : Φ.Ray →₀ ℕ) (r : R) :
    MvPolynomial.monomial a r ∈ Φ.coxHomogeneousSubmodule R (Φ.coxDegreeHom a) := by
  rw [coxHomogeneousSubmodule_def, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_monomial Φ.coxRayWeight a r
    (Φ.weight_coxRayWeight_apply a)

/-- Each coordinate variable `X ρ` has `ToricClassGroup`-degree `[D_ρ]`. -/
theorem X_mem_coxHomogeneousSubmodule (Φ : Fan i) (R : Type*) [CommSemiring R] (ρ : Φ.Ray) :
    MvPolynomial.X ρ ∈ Φ.coxHomogeneousSubmodule R (Φ.toToricClassGroup (Φ.primeDivisor ρ)) := by
  rw [coxHomogeneousSubmodule_def, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_X R Φ.coxRayWeight ρ

/-- Multiplicative `SetLike.GradedMonoid` structure on `Φ.coxHomogeneousSubmodule R`. -/
instance instGradedMonoidCoxHomogeneousSubmodule (Φ : Fan i) (R : Type*) [CommSemiring R] :
    SetLike.GradedMonoid (Φ.coxHomogeneousSubmodule R) :=
  MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid

/-- Internal direct-sum decomposition of `MvPolynomial Φ.Ray R` by `Φ.coxHomogeneousSubmodule R`. -/
noncomputable instance instDecompositionCoxHomogeneousSubmodule (Φ : Fan i) (R : Type*)
    [CommSemiring R] [DecidableEq Φ.ToricClassGroup] :
    DirectSum.Decomposition (Φ.coxHomogeneousSubmodule R) :=
  MvPolynomial.weightedDecomposition R Φ.coxRayWeight

/-- Internal `Φ.ToricClassGroup`-graded `R`-algebra structure on `MvPolynomial Φ.Ray R`. -/
noncomputable instance instGradedAlgebraCoxHomogeneousSubmodule (Φ : Fan i) (R : Type*)
    [CommSemiring R] [DecidableEq Φ.ToricClassGroup] :
    GradedAlgebra (Φ.coxHomogeneousSubmodule R) :=
  MvPolynomial.weightedGradedAlgebra R Φ.coxRayWeight

/-- The finset `{ρ ∈ Φ.Ray | ¬ ρ.toCone ≤ σ}` of rays of `Φ` not contained in `σ`. -/
noncomputable def complRayFinset (Φ : Fan i) (σ : Φ.cones) : Finset Φ.Ray :=
  let _ := Fintype.ofFinite Φ.Ray
  have _ := Classical.decPred (fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ σ)
  Finset.univ.filter (fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ σ)

/-- Definitional unfolding of `Φ.complRayFinset σ`. -/
theorem complRayFinset_def (Φ : Fan i) (σ : Φ.cones) :
    Φ.complRayFinset σ =
      @Finset.filter Φ.Ray (fun ρ ↦ ¬ ρ.toCone ≤ σ)
        (Classical.decPred _) (@Finset.univ Φ.Ray (Fintype.ofFinite Φ.Ray)) := (rfl)

/-- A ray `ρ` belongs to `Φ.complRayFinset σ` iff `ρ.toCone` is not contained in `σ`. -/
@[simp, grind =] theorem mem_complRayFinset (Φ : Fan i) (σ : Φ.cones) (ρ : Φ.Ray) :
    ρ ∈ Φ.complRayFinset σ ↔ ¬ ρ.toCone ≤ σ := by simp [complRayFinset_def]

/-- Characteristic `{0, 1}`-exponent `∑_{ρ ∉ σ(1)} e_ρ : Φ.Ray →₀ ℕ` of `Φ.complRayFinset σ`. -/
noncomputable def complRayExponent (Φ : Fan i) (σ : Φ.cones) : Φ.Ray →₀ ℕ :=
  (Φ.complRayFinset σ).sum fun ρ ↦ Finsupp.single ρ 1

/-- Definitional unfolding of `Φ.complRayExponent σ`. -/
theorem complRayExponent_def (Φ : Fan i) (σ : Φ.cones) :
    Φ.complRayExponent σ = (Φ.complRayFinset σ).sum fun ρ ↦ Finsupp.single ρ 1 := (rfl)

/-- `Φ.complRayExponent σ` vanishes at every ray `ρ` contained in `σ`. -/
theorem complRayExponent_apply_of_le (Φ : Fan i) {σ : Φ.cones} {ρ : Φ.Ray} (hρ : ρ.toCone ≤ σ) :
    Φ.complRayExponent σ ρ = 0 := by
  rw [complRayExponent_def, sum_apply]
  refine Finset.sum_eq_zero fun ν hν ↦ Finsupp.single_eq_of_ne ?_
  rintro rfl; exact (Φ.mem_complRayFinset σ ρ).1 hν hρ

/-- `Φ.complRayExponent σ` equals `1` at every ray `ρ` not contained in `σ`. -/
theorem complRayExponent_apply_of_not_le (Φ : Fan i) {σ : Φ.cones} {ρ : Φ.Ray}
    (hρ : ¬ ρ.toCone ≤ σ) : Φ.complRayExponent σ ρ = 1 := by
  rw [complRayExponent_def, sum_apply, Finset.sum_eq_single ρ]
  · simp
  · exact fun _ _ hν ↦ Finsupp.single_eq_of_ne hν.symm
  · exact fun hnot ↦ (hnot ((Φ.mem_complRayFinset σ ρ).2 hρ)).elim

/-- The support of `Φ.complRayExponent σ` is `Φ.complRayFinset σ`. -/
@[simp] theorem support_complRayExponent (Φ : Fan i) (σ : Φ.cones) :
    (Φ.complRayExponent σ).support = Φ.complRayFinset σ := by
  ext ρ
  by_cases hρ : ρ.toCone ≤ σ
  · simp [Φ.complRayExponent_apply_of_le hρ, hρ]
  · simp [Φ.complRayExponent_apply_of_not_le hρ, hρ]

/-- `Φ.complRayExponent σ ≤ a` iff `1 ≤ a ρ` for every ray `ρ` not contained in `σ`. -/
theorem complRayExponent_le_iff (Φ : Fan i) (σ : Φ.cones) (a : Φ.Ray →₀ ℕ) :
    Φ.complRayExponent σ ≤ a ↔ ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → 1 ≤ a ρ := by
  rw [Finsupp.le_def]
  refine ⟨fun h ρ hρ ↦ by simpa [Φ.complRayExponent_apply_of_not_le hρ] using h ρ, fun h ρ ↦ ?_⟩
  by_cases hρ : ρ.toCone ≤ σ
  · simp [Φ.complRayExponent_apply_of_le hρ]
  · simpa [Φ.complRayExponent_apply_of_not_le hρ] using h ρ hρ

/-- The squarefree cone-complement monomial `x̂_σ = ∏_{ρ ∉ σ(1)} x_ρ` in `MvPolynomial Φ.Ray R`. -/
noncomputable def coxConeMonomial (Φ : Fan i) (R : Type*) [CommSemiring R] (σ : Φ.cones) :
    MvPolynomial Φ.Ray R := ∏ ρ ∈ Φ.complRayFinset σ, MvPolynomial.X ρ

/-- Definitional unfolding of `Φ.coxConeMonomial R σ`. -/
theorem coxConeMonomial_def (Φ : Fan i) (R : Type*) [CommSemiring R] (σ : Φ.cones) :
    Φ.coxConeMonomial R σ = ∏ ρ ∈ Φ.complRayFinset σ, MvPolynomial.X ρ := (rfl)

/-- Monomial presentation `Φ.coxConeMonomial R σ = monomial (Φ.complRayExponent σ) 1`. -/
theorem coxConeMonomial_eq_monomial (Φ : Fan i) (R : Type*) [CommSemiring R] (σ : Φ.cones) :
    Φ.coxConeMonomial R σ = MvPolynomial.monomial (Φ.complRayExponent σ) 1 := by
  classical
  rw [coxConeMonomial_def, complRayExponent_def]
  induction Φ.complRayFinset σ using Finset.induction with
  | empty => simp
  | insert ρ s hρ ih =>
    rw [Finset.prod_insert hρ, Finset.sum_insert hρ, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Powers of `Φ.coxConeMonomial R σ` have exponent `n • Φ.complRayExponent σ`. -/
theorem coxConeMonomial_pow (Φ : Fan i) (R : Type*) [CommSemiring R] (σ : Φ.cones) (n : ℕ) :
    Φ.coxConeMonomial R σ ^ n = MvPolynomial.monomial (n • Φ.complRayExponent σ) 1 := by
  rw [Φ.coxConeMonomial_eq_monomial R σ]
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, succ_nsmul, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Coefficient of `Φ.coxConeMonomial R σ` at an exponent `a`. -/
@[simp] theorem coeff_coxConeMonomial (Φ : Fan i) (R : Type*) [CommSemiring R]
    [DecidableEq (Φ.Ray →₀ ℕ)] (σ : Φ.cones) (a : Φ.Ray →₀ ℕ) :
    (Φ.coxConeMonomial R σ).coeff a = if Φ.complRayExponent σ = a then 1 else 0 := by
  rw [Φ.coxConeMonomial_eq_monomial R σ, MvPolynomial.coeff_monomial]
  congr 1; exact propext eq_comm

/-- Over `[Nontrivial R]`, the support of `Φ.coxConeMonomial R σ` is `{Φ.complRayExponent σ}`. -/
@[simp] theorem support_coxConeMonomial (Φ : Fan i) (R : Type*) [CommSemiring R] [Nontrivial R]
    (σ : Φ.cones) : (Φ.coxConeMonomial R σ).support = {Φ.complRayExponent σ} := by
  classical
  rw [Φ.coxConeMonomial_eq_monomial R σ, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]

/-- Base change of coefficients preserves `Φ.coxConeMonomial`. -/
@[simp] theorem map_coxConeMonomial (Φ : Fan i) {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (σ : Φ.cones) :
    MvPolynomial.map φ (Φ.coxConeMonomial R σ) = Φ.coxConeMonomial S σ := by
  simp [coxConeMonomial_def]

/-- `Φ.coxConeMonomial R σ` lies in `Φ.coxHomogeneousSubmodule R` of its exponent's degree. -/
theorem coxConeMonomial_mem_coxHomogeneousSubmodule (Φ : Fan i) (R : Type*) [CommSemiring R]
    (σ : Φ.cones) :
    Φ.coxConeMonomial R σ ∈
      Φ.coxHomogeneousSubmodule R (Φ.coxDegreeHom (Φ.complRayExponent σ)) := by
  rw [Φ.coxConeMonomial_eq_monomial R σ]
  exact Φ.monomial_mem_coxHomogeneousSubmodule R (Φ.complRayExponent σ) 1

/-- The monomial irrelevant ideal `B_R(Φ) = ⟨x̂_σ : σ ∈ Φ⟩` in `MvPolynomial Φ.Ray R`. -/
noncomputable def coxIrrelevantIdeal (Φ : Fan i) (R : Type*) [CommSemiring R] :
    Ideal (MvPolynomial Φ.Ray R) := Ideal.span (Set.range (Φ.coxConeMonomial R))

/-- Definitional unfolding of `Φ.coxIrrelevantIdeal R`. -/
theorem coxIrrelevantIdeal_def (Φ : Fan i) (R : Type*) [CommSemiring R] :
    Φ.coxIrrelevantIdeal R = Ideal.span (Set.range (Φ.coxConeMonomial R)) := (rfl)

/-- Every cone-complement monomial `Φ.coxConeMonomial R σ` belongs to `Φ.coxIrrelevantIdeal R`. -/
theorem coxConeMonomial_mem_coxIrrelevantIdeal (Φ : Fan i) (R : Type*) [CommSemiring R]
    (σ : Φ.cones) : Φ.coxConeMonomial R σ ∈ Φ.coxIrrelevantIdeal R := Ideal.subset_span ⟨σ, rfl⟩

/-- `Φ.coxIrrelevantIdeal R` is homogeneous with respect to the `Φ.ToricClassGroup`-grading. -/
theorem isHomogeneous_coxIrrelevantIdeal (Φ : Fan i) (R : Type*) [CommSemiring R]
    [DecidableEq Φ.ToricClassGroup] :
    (Φ.coxIrrelevantIdeal R).IsHomogeneous (Φ.coxHomogeneousSubmodule R) := by
  rw [coxIrrelevantIdeal_def]; apply Ideal.homogeneous_span
  rintro _ ⟨σ, rfl⟩
  exact ⟨Φ.coxDegreeHom (Φ.complRayExponent σ), Φ.coxConeMonomial_mem_coxHomogeneousSubmodule R σ⟩

end CoxRingAndGrading

/-! ### 2. Monomial Criterion, Coordinate-Ideal Intersection, Radicality, and Unit Criterion -/

section IrrelevantIdealStructure

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- `f ∈ Φ.coxIrrelevantIdeal R` iff every `a ∈ f.support` dominates some `Φ.complRayFinset σ`. -/
theorem mem_coxIrrelevantIdeal_iff (Φ : Fan i) {R : Type*} [CommSemiring R]
    {f : MvPolynomial Φ.Ray R} :
    f ∈ Φ.coxIrrelevantIdeal R ↔
      ∀ a ∈ f.support, ∃ σ : Φ.cones, ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → 1 ≤ a ρ := by
  have hrange : Set.range (Φ.coxConeMonomial R) =
      (fun d ↦ MvPolynomial.monomial d (1 : R)) '' Set.range Φ.complRayExponent := by
    ext p; simp [Set.mem_range, Φ.coxConeMonomial_eq_monomial R]
  rw [coxIrrelevantIdeal_def, hrange, MvPolynomial.mem_ideal_span_monomial_image]
  refine forall₂_congr fun a _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨σ, rfl⟩, hle⟩; exact ⟨σ, (Φ.complRayExponent_le_iff σ a).1 hle⟩
  · rintro ⟨σ, hσ⟩; exact ⟨Φ.complRayExponent σ, ⟨σ, rfl⟩, (Φ.complRayExponent_le_iff σ a).2 hσ⟩

/-- Monomial membership criterion for `Φ.coxIrrelevantIdeal R`. -/
@[grind =] theorem monomial_mem_coxIrrelevantIdeal_iff (Φ : Fan i) {R : Type*}
    [CommSemiring R] {a : Φ.Ray →₀ ℕ} {r : R} :
    MvPolynomial.monomial a r ∈ Φ.coxIrrelevantIdeal R ↔
      r = 0 ∨ ∃ σ : Φ.cones, ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → 1 ≤ a ρ := by
  classical
  by_cases hr : r = 0
  · simp [hr]
  · rw [Φ.mem_coxIrrelevantIdeal_iff, MvPolynomial.support_monomial, ite_eq_right hr]; simp [hr]

/-- `T : Set Φ.Ray` is a *Cox transversal* if `T` meets `Φ.complRayFinset σ` for every `σ`. -/
def IsCoxTransversal (Φ : Fan i) (T : Set Φ.Ray) : Prop :=
  ∀ σ : Φ.cones, ∃ ρ ∈ T, ¬ ρ.toCone ≤ σ

/-- Characterization of `Φ.IsCoxTransversal T` by meeting the complement of every cone's rays. -/
@[grind =] theorem isCoxTransversal_iff (Φ : Fan i) {T : Set Φ.Ray} :
    Φ.IsCoxTransversal T ↔ ∀ σ : Φ.cones, ∃ ρ ∈ T, ¬ ρ.toCone ≤ σ := Iff.rfl

/-- `Φ.coxIrrelevantIdeal R` equals `⨅ (T) (_ : Φ.IsCoxTransversal T), Ideal.span (X '' T)`. -/
theorem coxIrrelevantIdeal_eq_iInf_span_X (Φ : Fan i) (R : Type*) [CommSemiring R] :
    Φ.coxIrrelevantIdeal R =
      ⨅ (T : Set Φ.Ray) (_ : Φ.IsCoxTransversal T),
        Ideal.span (MvPolynomial.X '' T : Set (MvPolynomial Φ.Ray R)) := by
  ext f
  simp only [Φ.mem_coxIrrelevantIdeal_iff, Ideal.mem_iInf, MvPolynomial.mem_ideal_span_X_image]
  refine ⟨fun hf T hT a ha ↦ ?_, fun hf a ha ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := hf a ha; obtain ⟨ρ, hρT, hρσ⟩ := hT σ
    exact ⟨ρ, hρT, Nat.one_le_iff_ne_zero.1 (hσ ρ hρσ)⟩
  · by_contra! hall
    obtain ⟨ρ, hρT, hρa⟩ := hf {ν : Φ.Ray | a ν = 0}
      (fun σ ↦ let ⟨ρ, hρσ, hlt⟩ := hall σ; ⟨ρ, Nat.lt_one_iff.1 hlt, hρσ⟩) a ha
    exact hρa hρT

/-- Over a reduced commutative ring `R`, `Φ.coxIrrelevantIdeal R` is a radical ideal. -/
theorem isRadical_coxIrrelevantIdeal (Φ : Fan i) (R : Type*) [CommRing R] [IsReduced R] :
    (Φ.coxIrrelevantIdeal R).IsRadical := by
  rintro f ⟨n, hfn⟩; rw [Φ.mem_coxIrrelevantIdeal_iff]; intro a ha
  by_contra! hall
  apply Finsupp.mem_support_iff.1 ha
  rw [← Ideal.mem_bot, ← nilradical_eq_bot_iff.2 ‹IsReduced R›, nilradical_eq_sInf, Ideal.mem_sInf]
  intro p hp
  have : p.IsPrime := hp; have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have hmap_pow : (MvPolynomial.map (Ideal.Quotient.mk p) f) ^ n ∈
      Φ.coxIrrelevantIdeal (R ⧸ p) := by
    rw [← map_pow, Φ.mem_coxIrrelevantIdeal_iff]
    exact fun d hd ↦ (Φ.mem_coxIrrelevantIdeal_iff.1 hfn) d
      (MvPolynomial.support_map_subset _ _ hd)
  have hrad_dom : (Φ.coxIrrelevantIdeal (R ⧸ p)).IsRadical := by
    rw [Φ.coxIrrelevantIdeal_eq_iInf_span_X (R ⧸ p)]
    exact Ideal.isRadical_iInf _ fun T ↦
      Ideal.isRadical_iInf _ fun _ ↦ (MvPolynomial.span_X_image_isPrime T).isRadical
  have hmap_mem := hrad_dom ⟨n, hmap_pow⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← MvPolynomial.coeff_map,
    ← MvPolynomial.notMem_support_iff]
  intro ha_quot
  obtain ⟨σ, hσ⟩ := Φ.mem_coxIrrelevantIdeal_iff.1 hmap_mem a ha_quot
  obtain ⟨ρ, hρσ, hlt⟩ := hall σ
  exact absurd (hσ ρ hρσ) (not_le_of_gt hlt)

/-- Over a reduced commutative ring `R`, `(Φ.coxIrrelevantIdeal R).radical` equals itself. -/
@[simp] theorem radical_coxIrrelevantIdeal (Φ : Fan i) (R : Type*) [CommRing R] [IsReduced R] :
    (Φ.coxIrrelevantIdeal R).radical = Φ.coxIrrelevantIdeal R :=
  (Φ.isRadical_coxIrrelevantIdeal R).radical

/-- A cone `σ : Φ.cones` contains all rays of `Φ` iff every cone `τ : Φ.cones` satisfies `τ ≤ σ`. -/
theorem forall_ray_le_iff_forall_le (Φ : Fan i) (σ : Φ.cones) :
    (∀ ρ : Φ.Ray, ρ.toCone ≤ σ) ↔ ∀ τ : Φ.cones, τ ≤ σ :=
  ⟨fun h _ ↦ (Φ.le_iff_forall_ray_le).2 fun ρ _ ↦ h ρ, fun h ρ ↦ h ρ.toCone⟩

/-- Over `[Nontrivial R]`, `Φ.coxConeMonomial R σ = 1` iff `σ` contains every ray of `Φ`. -/
@[grind =]
theorem coxConeMonomial_eq_one_iff (Φ : Fan i) (R : Type*) [CommSemiring R] [Nontrivial R]
    (σ : Φ.cones) : Φ.coxConeMonomial R σ = 1 ↔ ∀ ρ : Φ.Ray, ρ.toCone ≤ σ := by
  rw [Φ.coxConeMonomial_eq_monomial R σ, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero',
    MvPolynomial.monomial_eq_monomial_iff]
  simp only [one_ne_zero, and_false, or_false, and_true, DFunLike.ext_iff, FunLike.coe_zero,
    Pi.zero_apply]
  refine forall_congr' fun ρ ↦ ?_
  by_cases hρ : ρ.toCone ≤ σ
  · simp [Φ.complRayExponent_apply_of_le hρ, hρ]
  · simp [Φ.complRayExponent_apply_of_not_le hρ, hρ]

/-- `Φ.coxIrrelevantIdeal R = ⊤` iff `Subsingleton R` or some cone `σ` contains all rays of `Φ`. -/
theorem coxIrrelevantIdeal_eq_top_iff (Φ : Fan i) (R : Type*) [CommSemiring R] :
    Φ.coxIrrelevantIdeal R = ⊤ ↔ Subsingleton R ∨ ∃ σ : Φ.cones, ∀ ρ : Φ.Ray, ρ.toCone ≤ σ := by
  by_cases hR : Subsingleton R
  · exact ⟨fun _ ↦ Or.inl hR, fun _ ↦ Subsingleton.elim _ _⟩
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.1 hR
    rw [Ideal.eq_top_iff_one, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero',
      Φ.monomial_mem_coxIrrelevantIdeal_iff]
    simp [hR]

end IrrelevantIdealStructure

/-! ### 3. Simplicial Ray Complex and Alexander Duality -/

section SimplicialComplexAndAlexanderDuality

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The finset `σ(1) = {ρ ∈ Φ.Ray | ρ.toCone ≤ σ}` of fan rays contained in `σ`. -/
noncomputable def coneRayFinset (Φ : Fan i) (σ : Φ.cones) : Finset Φ.Ray :=
  let _ := Fintype.ofFinite Φ.Ray
  have _ := Classical.decPred (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)
  Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)

/-- Definitional unfolding of `Φ.coneRayFinset σ`. -/
theorem coneRayFinset_def (Φ : Fan i) (σ : Φ.cones) :
    Φ.coneRayFinset σ =
      @Finset.filter Φ.Ray (fun ρ ↦ ρ.toCone ≤ σ)
        (Classical.decPred _) (@Finset.univ Φ.Ray (Fintype.ofFinite Φ.Ray)) := (rfl)

/-- A ray `ρ` belongs to `Φ.coneRayFinset σ` iff `ρ.toCone ≤ σ`. -/
@[simp, grind =] theorem mem_coneRayFinset (Φ : Fan i) (σ : Φ.cones) (ρ : Φ.Ray) :
    ρ ∈ Φ.coneRayFinset σ ↔ ρ.toCone ≤ σ := by simp [coneRayFinset_def]

/-- `Φ.coneRayFinset` reflects and preserves cone inclusion (`σ ≤ τ`). -/
@[simp] theorem coneRayFinset_subset_iff (Φ : Fan i) {σ τ : Φ.cones} :
    Φ.coneRayFinset σ ⊆ Φ.coneRayFinset τ ↔ σ ≤ τ := by
  rw [Finset.subset_iff, Φ.le_iff_forall_ray_le]; simp

/-- Two cones of `Φ` are equal iff they contain the same fan rays. -/
theorem coneRayFinset_injective (Φ : Fan i) : Function.Injective Φ.coneRayFinset :=
  fun _ _ h ↦ le_antisymm ((Φ.coneRayFinset_subset_iff).1 h.le)
    ((Φ.coneRayFinset_subset_iff).1 h.ge)

/-- Every ray `ρ : Φ.Ray` spans the singleton ray set `{ρ}` as `Φ.coneRayFinset ρ.toCone`. -/
@[simp] theorem coneRayFinset_toCone (Φ : Fan i) (ρ : Φ.Ray) :
    Φ.coneRayFinset ρ.toCone = {ρ} := by
  ext ν; simp only [mem_coneRayFinset, Finset.mem_singleton]
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hface : ν.toCone.val.IsFaceOf ρ.toCone.val :=
      Φ.isFaceOf_of_le ρ.toCone.property ν.toCone.property hle
  rw [Φ.toCone_eq_hull_rayGenerator ρ] at hface
  rcases hface.eq_bot_or_eq_of_hull_singleton (i (Φ.rayGenerator ρ)) with hbot | heq
  · exact (Ray.toCone_ne_bot Φ ν hbot).elim
  · exact Subtype.ext (Subtype.ext (heq.trans (Φ.toCone_eq_hull_rayGenerator ρ).symm))

/-- On a nonempty fan `Φ`, the empty ray finset `∅` is `Φ.coneRayFinset ⟨⊥, ...⟩`. -/
theorem empty_mem_range_coneRayFinset (Φ : Fan i) [Nonempty Φ.cones] :
    (∅ : Finset Φ.Ray) ∈ Set.range Φ.coneRayFinset := by
  obtain ⟨σ₀⟩ := ‹Nonempty Φ.cones›
  refine ⟨⟨⊥, Φ.bot_mem σ₀.property⟩, Finset.ext fun ρ ↦ ?_⟩
  simp only [mem_coneRayFinset, Finset.notMem_empty, iff_false]
  exact fun hle ↦ Ray.toCone_ne_bot Φ ρ (le_bot_iff.1 (Subtype.coe_le_coe.2 hle))

/-- For simplicial `σ`, any `J ⊆ Φ.coneRayFinset σ` equals `Φ.coneRayFinset τ` for some `τ ≤ σ`. -/
theorem exists_cone_coneRayFinset_eq_of_subset {Φ : Fan i} {σ : Φ.cones}
    (hσ : σ.val.IsSimplicial) {J : Finset Φ.Ray} (hJ : J ⊆ Φ.coneRayFinset σ) :
    ∃ τ : Φ.cones, τ ≤ σ ∧ Φ.coneRayFinset τ = J := by
  obtain ⟨τ, hτσ, hray⟩ := Φ.exists_cone_rays_eq (S := (J : Set Φ.Ray)) hσ
    fun ρ hρ ↦ (Φ.mem_coneRayFinset σ ρ).1 (hJ hρ)
  exact ⟨τ, hτσ, Finset.ext fun ρ ↦ by simpa [mem_coneRayFinset] using hray ρ⟩

/-- Downward-closed `LowerSet (Finset Φ.Ray)` of cone ray sets `σ(1)` for a simplicial fan. -/
noncomputable def rayLowerSet (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    LowerSet (Finset Φ.Ray) where
  carrier := Set.range Φ.coneRayFinset
  lower' := fun _ _ hJK ⟨σ, hσ⟩ ↦ by
    subst hσ; obtain ⟨τ, _, rfl⟩ :=
        exists_cone_coneRayFinset_eq_of_subset (hsim σ.val σ.property) hJK
    exact ⟨τ, rfl⟩

/-- Membership in `Φ.rayLowerSet hsim` holds iff `J` is the ray set of some cone of `Φ`. -/
@[simp, grind =] theorem mem_rayLowerSet_iff (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {J : Finset Φ.Ray} : J ∈ Φ.rayLowerSet hsim ↔ J ∈ Set.range Φ.coneRayFinset := Iff.rfl

/-- `AbstractSimplicialComplex Φ.Ray` of nonempty cone ray sets `σ(1)` on a simplicial fan `Φ`. -/
noncomputable def raySimplicialComplex (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    AbstractSimplicialComplex Φ.Ray where
  faces := {J : Finset Φ.Ray | J.Nonempty ∧ J ∈ Set.range Φ.coneRayFinset}
  isRelLowerSet_faces := by
    rintro J ⟨hJne, σ, rfl⟩
    refine ⟨hJne, fun K hKJ hKne ↦ ⟨hKne, ?_⟩⟩
    obtain ⟨τ, _, rfl⟩ :=
        exists_cone_coneRayFinset_eq_of_subset (hsim σ.val σ.property) hKJ; exact ⟨τ, rfl⟩
  singleton_mem ρ := ⟨Finset.singleton_nonempty ρ, ρ.toCone, Φ.coneRayFinset_toCone ρ⟩

/-- Membership in `Φ.raySimplicialComplex hsim` holds iff `J` is nonempty and equals `σ(1)` for
some cone `σ` of `Φ`. -/
@[simp, grind =] theorem mem_raySimplicialComplex_iff (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) {J : Finset Φ.Ray} :
    J ∈ Φ.raySimplicialComplex hsim ↔ J.Nonempty ∧ J ∈ Set.range Φ.coneRayFinset := Iff.rfl

/-- Alexander duality on a simplicial fan `Φ`: for `J : Finset Φ.Ray`, `J` contains
`Φ.complRayFinset σ` for some `σ : Φ.cones` iff `Finset.univ \ J ∈ Set.range Φ.coneRayFinset`. -/
theorem exists_complRayFinset_subset_iff_sdiff_mem {Φ : Fan i}
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) [Fintype Φ.Ray] [DecidableEq Φ.Ray]
    (J : Finset Φ.Ray) :
    (∃ σ : Φ.cones, Φ.complRayFinset σ ⊆ J) ↔ Finset.univ \ J ∈ Set.range Φ.coneRayFinset := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hsub : Finset.univ \ J ⊆ Φ.coneRayFinset σ := fun ρ hρ ↦ by
      rw [Finset.mem_sdiff] at hρ; rw [mem_coneRayFinset]
      by_contra hnot; exact hρ.2 (hσ ((Φ.mem_complRayFinset σ ρ).2 hnot))
    obtain ⟨τ, _, hτ⟩ :=
        exists_cone_coneRayFinset_eq_of_subset (hsim σ.val σ.property) hsub; exact ⟨τ, hτ⟩
  · rintro ⟨σ, hσ⟩; refine ⟨σ, fun ρ hρ ↦ ?_⟩; by_contra hnotJ
    have hmem : ρ ∈ Φ.coneRayFinset σ := hσ ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ ρ, hnotJ⟩
    exact (Φ.mem_complRayFinset σ ρ).1 hρ ((Φ.mem_coneRayFinset σ ρ).1 hmem)

/-- On a simplicial fan, `Φ.coxIrrelevantIdeal R` is spanned by `∏ ρ ∈ J, X ρ` over all `J` with
`Finset.univ \ J ∈ Set.range Φ.coneRayFinset` (Alexander-dual Stanley–Reisner generators). -/
theorem coxIrrelevantIdeal_eq_span_sdiff_notMem {Φ : Fan i}
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) [Fintype Φ.Ray] [DecidableEq Φ.Ray]
    (R : Type*) [CommSemiring R] :
    Φ.coxIrrelevantIdeal R =
      Ideal.span ((fun J : Finset Φ.Ray ↦ ∏ ρ ∈ J, (MvPolynomial.X ρ : MvPolynomial Φ.Ray R)) ''
        {J : Finset Φ.Ray | Finset.univ \ J ∈ Set.range Φ.coneRayFinset}) := by
  refine le_antisymm ?_ ?_
  · rw [coxIrrelevantIdeal_def, Ideal.span_le]; rintro _ ⟨σ, rfl⟩
    exact Ideal.subset_span ⟨Φ.complRayFinset σ,
      (exists_complRayFinset_subset_iff_sdiff_mem hsim (Φ.complRayFinset σ)).1
        ⟨σ, Finset.Subset.rfl⟩, rfl⟩
  · rw [Ideal.span_le]; rintro _ ⟨J, hJ, rfl⟩
    obtain ⟨σ, hσ⟩ := (exists_complRayFinset_subset_iff_sdiff_mem hsim J).2 hJ
    change (∏ ρ ∈ J, (MvPolynomial.X ρ : MvPolynomial Φ.Ray R)) ∈ Φ.coxIrrelevantIdeal R
    have hmul : (∏ ρ ∈ J, (MvPolynomial.X ρ : MvPolynomial Φ.Ray R)) =
        Φ.coxConeMonomial R σ * ∏ ρ ∈ J \ Φ.complRayFinset σ, MvPolynomial.X ρ := by
      rw [coxConeMonomial_def, ← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hσ]
    rw [hmul]; exact Ideal.mul_mem_right _ _ (Φ.coxConeMonomial_mem_coxIrrelevantIdeal R σ)

end SimplicialComplexAndAlexanderDuality

/-! ### 4. Chart Localization and Degree-Zero Dual-Semigroup Isomorphism -/

section ChartLocalization

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Submonoid of Laurent exponents `u : Φ.Ray →₀ ℤ` with `0 ≤ u ρ` for all `ρ.toCone ≤ σ`. -/
def coxChartSubmonoid (Φ : Fan i) (σ : Φ.cones) : AddSubmonoid (Φ.Ray →₀ ℤ) where
  carrier := {u | ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → 0 ≤ u ρ}
  zero_mem' _ _ := le_rfl
  add_mem' ha hb ρ hρ := add_nonneg (ha ρ hρ) (hb ρ hρ)

/-- Definitional unfolding of the carrier of `Φ.coxChartSubmonoid σ`. -/
theorem coxChartSubmonoid_def (Φ : Fan i) (σ : Φ.cones) :
    (Φ.coxChartSubmonoid σ : Set (Φ.Ray →₀ ℤ)) = {u | ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → 0 ≤ u ρ} :=
  (rfl)

/-- Membership in `Φ.coxChartSubmonoid σ` holds iff `0 ≤ u ρ` on every ray `ρ` of `σ`. -/
@[grind =] theorem mem_coxChartSubmonoid_iff (Φ : Fan i) (σ : Φ.cones) {u : Φ.Ray →₀ ℤ} :
    u ∈ Φ.coxChartSubmonoid σ ↔ ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → 0 ≤ u ρ := Iff.rfl

/-- Inclusion homomorphism `(Φ.Ray →₀ ℕ) →+ Φ.coxChartSubmonoid σ` induced by `Φ.coxDivisorHom`. -/
noncomputable def toCoxChartSubmonoid (Φ : Fan i) (σ : Φ.cones) :
    (Φ.Ray →₀ ℕ) →+ Φ.coxChartSubmonoid σ where
  toFun a := ⟨Φ.coxDivisorHom a, fun ρ _ ↦ (Φ.isEffectiveDivisor_iff.1
    (Φ.isEffectiveDivisor_coxDivisorHom a)) ρ⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Underlying divisor of `Φ.toCoxChartSubmonoid σ a` is `Φ.coxDivisorHom a`. -/
@[simp, grind =] theorem coe_toCoxChartSubmonoid (Φ : Fan i) (σ : Φ.cones) (a : Φ.Ray →₀ ℕ) :
    (Φ.toCoxChartSubmonoid σ a : Φ.Ray →₀ ℤ) = Φ.coxDivisorHom a := (rfl)

/-- `Φ.toCoxChartSubmonoid σ` is injective. -/
theorem toCoxChartSubmonoid_injective (Φ : Fan i) (σ : Φ.cones) :
    Function.Injective (Φ.toCoxChartSubmonoid σ) := fun _ _ hab ↦
  Φ.coxDivisorHom_injective (congrArg Subtype.val hab)

/-- Canonical `R`-algebra map embedding `MvPolynomial Φ.Ray R` into the chart Laurent algebra. -/
noncomputable def toCoxChartAlgHom (Φ : Fan i) (R : Type*) [CommSemiring R] (σ : Φ.cones) :
    MvPolynomial Φ.Ray R →ₐ[R] AddMonoidAlgebra R (Φ.coxChartSubmonoid σ) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (Φ.toCoxChartSubmonoid σ)

/-- Definitional unfolding of `Φ.toCoxChartAlgHom R σ`. -/
theorem toCoxChartAlgHom_def (Φ : Fan i) (R : Type*) [CommSemiring R] (σ : Φ.cones) :
    Φ.toCoxChartAlgHom R σ = AddMonoidAlgebra.mapDomainAlgHom R R (Φ.toCoxChartSubmonoid σ) :=
  (rfl)

/-- Action of `Φ.toCoxChartAlgHom R σ` on a single monomial `MvPolynomial.monomial a r`. -/
@[simp, grind =] theorem toCoxChartAlgHom_monomial (Φ : Fan i) (R : Type*) [CommSemiring R]
    (σ : Φ.cones) (a : Φ.Ray →₀ ℕ) (r : R) :
    Φ.toCoxChartAlgHom R σ (MvPolynomial.monomial a r) =
      AddMonoidAlgebra.single (Φ.toCoxChartSubmonoid σ a) r := by
  rw [toCoxChartAlgHom_def, MvPolynomial.monomial, AddMonoidAlgebra.lsingle_apply,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]

/-- Action of `Φ.toCoxChartAlgHom R σ` on a coordinate variable `MvPolynomial.X ρ`. -/
@[simp, grind =] theorem toCoxChartAlgHom_X (Φ : Fan i) (R : Type*) [CommSemiring R]
    (σ : Φ.cones) (ρ : Φ.Ray) :
    Φ.toCoxChartAlgHom R σ (MvPolynomial.X ρ) =
      AddMonoidAlgebra.single (Φ.toCoxChartSubmonoid σ (Finsupp.single ρ 1)) 1 :=
  Φ.toCoxChartAlgHom_monomial R σ (Finsupp.single ρ 1) 1

/-- `AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)` (via `Φ.toCoxChartAlgHom R σ`) is a localization
away from `Φ.coxConeMonomial R σ`. -/
theorem isLocalization_away_coxChart (Φ : Fan i) (R : Type*) [CommSemiring R] (σ : Φ.cones) :
    let _ := (Φ.toCoxChartAlgHom R σ).toRingHom.toAlgebra
    IsLocalization.Away (Φ.coxConeMonomial R σ) (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) := by
  let := (Φ.toCoxChartAlgHom R σ).toRingHom.toAlgebra
  have halg (p : MvPolynomial Φ.Ray R) :
      algebraMap (MvPolynomial Φ.Ray R) (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) p =
        Φ.toCoxChartAlgHom R σ p := rfl
  refine IsLocalization.Away.mk _ ?_ (fun s ↦ ?_) fun a b hab ↦ ?_
  · let uneg : Φ.coxChartSubmonoid σ :=
      ⟨-Φ.coxDivisorHom (Φ.complRayExponent σ), fun ρ hρ ↦ by
        simp [Φ.complRayExponent_apply_of_le hρ]⟩
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single uneg 1) ?_
    rw [halg, Φ.coxConeMonomial_eq_monomial R σ, Φ.toCoxChartAlgHom_monomial,
      AddMonoidAlgebra.single_mul_single, one_mul]
    have hzero : Φ.toCoxChartSubmonoid σ (Φ.complRayExponent σ) + uneg = 0 :=
      Subtype.ext (by simp [uneg])
    rw [hzero, AddMonoidAlgebra.one_def]
  · induction s using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨n, p, hp⟩ := hx; obtain ⟨k, q, hq⟩ := hy
      refine ⟨n + k, p * Φ.coxConeMonomial R σ ^ k + q * Φ.coxConeMonomial R σ ^ n, ?_⟩
      simp only [map_add, map_mul, map_pow, ← hp, ← hq]; ring
    | single u r =>
      classical
      let F := Fintype.ofFinite Φ.Ray
      let n : ℕ := Finset.univ.sup fun ρ : Φ.Ray ↦ (-u.val ρ).toNat
      let a : Φ.Ray →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun ρ ↦ (u.val ρ + n * (Φ.complRayExponent σ ρ : ℤ)).toNat
      refine ⟨n, MvPolynomial.monomial a r, ?_⟩
      rw [← map_pow, halg, halg, Φ.coxConeMonomial_pow R σ n, Φ.toCoxChartAlgHom_monomial,
        Φ.toCoxChartAlgHom_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; apply Subtype.ext; ext ρ
      simp only [AddSubmonoid.coe_add, coe_toCoxChartSubmonoid, coxDivisorHom_apply,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      have ha : (a ρ : ℤ) = u.val ρ + n * (Φ.complRayExponent σ ρ : ℤ) := by
        have happ : a ρ = (u.val ρ + n * (Φ.complRayExponent σ ρ : ℤ)).toNat := by simp [a]
        rw [happ]; apply Int.toNat_of_nonneg
        by_cases hρ : ρ.toCone ≤ σ
        · have h0 := u.property ρ hρ; positivity
        · have h1 : Φ.complRayExponent σ ρ = 1 := Φ.complRayExponent_apply_of_not_le hρ
          have hle : (-u.val ρ).toNat ≤ n :=
            Finset.le_sup (f := fun ν : Φ.Ray ↦ (-u.val ν).toNat) (Finset.mem_univ ρ)
          rw [h1]; push_cast; omega
      push_cast; exact ha.symm
  · rw [halg, halg, toCoxChartAlgHom_def, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomainAlgHom_apply] at hab
    have heq := AddMonoidAlgebra.mapDomain_injective (Φ.toCoxChartSubmonoid_injective σ) hab
    exact ⟨0, by simp [heq]⟩

/-- `R`-algebra isomorphism `Localization.Away (Φ.coxConeMonomial R σ)` with the chart algebra. -/
noncomputable def localizationAwayCoxConeMonomialAlgEquiv (Φ : Fan i) (R : Type*)
    [CommSemiring R] (σ : Φ.cones) :
    Localization.Away (Φ.coxConeMonomial R σ) ≃ₐ[R]
      AddMonoidAlgebra R (Φ.coxChartSubmonoid σ) := by
  let _ : Algebra (MvPolynomial Φ.Ray R) (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) :=
    (Φ.toCoxChartAlgHom R σ).toRingHom.toAlgebra
  have _ : IsScalarTower R (MvPolynomial Φ.Ray R) (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((Φ.toCoxChartAlgHom R σ).commutes r).symm
  have _ : IsLocalization.Away (Φ.coxConeMonomial R σ)
      (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) :=
    Φ.isLocalization_away_coxChart R σ
  exact (IsLocalization.algEquiv (Submonoid.powers (Φ.coxConeMonomial R σ))
    (Localization.Away (Φ.coxConeMonomial R σ))
    (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ))).restrictScalars R

/-- `Φ.localizationAwayCoxConeMonomialAlgEquiv R σ` intertwines `algebraMap` with
`Φ.toCoxChartAlgHom R σ`. -/
@[simp] theorem localizationAwayCoxConeMonomialAlgEquiv_algebraMap (Φ : Fan i) (R : Type*)
    [CommSemiring R] (σ : Φ.cones) (f : MvPolynomial Φ.Ray R) :
    Φ.localizationAwayCoxConeMonomialAlgEquiv R σ
        (algebraMap (MvPolynomial Φ.Ray R) (Localization.Away (Φ.coxConeMonomial R σ)) f) =
      Φ.toCoxChartAlgHom R σ f := by
  let : Algebra (MvPolynomial Φ.Ray R) (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) :=
    (Φ.toCoxChartAlgHom R σ).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial Φ.Ray R) (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((Φ.toCoxChartAlgHom R σ).commutes r).symm
  have : IsLocalization.Away (Φ.coxConeMonomial R σ)
      (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) :=
    Φ.isLocalization_away_coxChart R σ
  exact (IsLocalization.algEquiv (Submonoid.powers (Φ.coxConeMonomial R σ))
    (Localization.Away (Φ.coxConeMonomial R σ))
    (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ))).commutes f

/-- Extended `Φ.ToricClassGroup` degree map `u ↦ [∑_ρ u_ρ D_ρ]` on `Φ.coxChartSubmonoid σ`. -/
noncomputable def coxChartDegreeHom (Φ : Fan i) (σ : Φ.cones) :
    Φ.coxChartSubmonoid σ →+ Φ.ToricClassGroup :=
  Φ.toToricClassGroup.comp (Φ.coxChartSubmonoid σ).subtype

/-- Definitional unfolding of `Φ.coxChartDegreeHom σ`. -/
theorem coxChartDegreeHom_def (Φ : Fan i) (σ : Φ.cones) :
    Φ.coxChartDegreeHom σ = Φ.toToricClassGroup.comp (Φ.coxChartSubmonoid σ).subtype := (rfl)

/-- Evaluation of `Φ.coxChartDegreeHom σ` on an element `u : Φ.coxChartSubmonoid σ`. -/
@[simp, grind =] theorem coxChartDegreeHom_apply (Φ : Fan i) (σ : Φ.cones)
    (u : Φ.coxChartSubmonoid σ) : Φ.coxChartDegreeHom σ u = Φ.toToricClassGroup u.val := (rfl)

/-- `Φ.coxChartDegreeHom σ` extends `Φ.coxDegreeHom` along `Φ.toCoxChartSubmonoid σ`. -/
theorem coxChartDegreeHom_toCoxChartSubmonoid (Φ : Fan i) (σ : Φ.cones)
    (a : Φ.Ray →₀ ℕ) : Φ.coxChartDegreeHom σ (Φ.toCoxChartSubmonoid σ a) = Φ.coxDegreeHom a := (rfl)

/-- Degree-zero `R`-subalgebra of `AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)`. -/
noncomputable def coxChartDegreeZeroSubalgebra (Φ : Fan i) (R : Type*) [CommSemiring R]
    (σ : Φ.cones) : Subalgebra R (AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) :=
  SetLike.GradeZero.subalgebra (AddMonoidAlgebra.gradeBy R (Φ.coxChartDegreeHom σ))

/-- Definitional unfolding of `Φ.coxChartDegreeZeroSubalgebra R σ`. -/
theorem coxChartDegreeZeroSubalgebra_def (Φ : Fan i) (R : Type*) [CommSemiring R] (σ : Φ.cones) :
    Φ.coxChartDegreeZeroSubalgebra R σ =
      SetLike.GradeZero.subalgebra (AddMonoidAlgebra.gradeBy R (Φ.coxChartDegreeHom σ)) := (rfl)

/-- Membership in `Φ.coxChartDegreeZeroSubalgebra R σ` holds iff every exponent in `x.coeff.support`
lies in `Φ.principalDivisorHom.range`. -/
@[grind =] theorem mem_coxChartDegreeZeroSubalgebra_iff (Φ : Fan i) {R : Type*}
    [CommSemiring R] {σ : Φ.cones} {x : AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)} :
    x ∈ Φ.coxChartDegreeZeroSubalgebra R σ ↔
      ∀ u ∈ x.coeff.support, u.val ∈ Φ.principalDivisorHom.range := by
  change (∀ u ∈ x.coeff.support, Φ.coxChartDegreeHom σ u = 0) ↔ _
  exact forall₂_congr fun u _ ↦ by rw [coxChartDegreeHom_apply, Φ.toToricClassGroup_eq_zero_iff]

/-- Principal divisor embedding `dualSemigroup Φ.lattice σ.1 →+ Φ.coxChartSubmonoid σ`. -/
noncomputable def dualSemigroupToCoxChartHom (Φ : Fan i) (σ : Φ.cones) :
    dualSemigroup Φ.lattice σ.val →+ Φ.coxChartSubmonoid σ where
  toFun m := ⟨Φ.principalDivisorHom m.val, fun ρ hρ ↦ by
    rw [Φ.principalDivisorHom_apply]
    exact (Φ.mem_dualSemigroup_iff_rayGenerator σ m.val).1 m.property ρ hρ⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' m₁ m₂ := Subtype.ext (map_add _ m₁.val m₂.val)

/-- Underlying divisor of `Φ.dualSemigroupToCoxChartHom σ m` is `Φ.principalDivisorHom m.1`. -/
@[simp, grind =] theorem coe_dualSemigroupToCoxChartHom (Φ : Fan i) (σ : Φ.cones)
    (m : dualSemigroup Φ.lattice σ.val) :
    (Φ.dualSemigroupToCoxChartHom σ m : Φ.Ray →₀ ℤ) = Φ.principalDivisorHom m.val := (rfl)

/-- Principal character divisors in `Φ.coxChartSubmonoid σ` have class-group degree zero. -/
theorem coxChartDegreeHom_dualSemigroupToCoxChartHom (Φ : Fan i) (σ : Φ.cones)
    (m : dualSemigroup Φ.lattice σ.val) :
    Φ.coxChartDegreeHom σ (Φ.dualSemigroupToCoxChartHom σ m) = 0 := by simp

/-- Every character monomial `single (dualSemigroupToCoxChartHom σ m) r` has degree zero. -/
theorem single_dualSemigroupToCoxChartHom_mem (Φ : Fan i) (R : Type*) [CommSemiring R]
    (σ : Φ.cones) (m : dualSemigroup Φ.lattice σ.val) (r : R) :
    AddMonoidAlgebra.single (Φ.dualSemigroupToCoxChartHom σ m) r ∈
      Φ.coxChartDegreeZeroSubalgebra R σ := by
  change AddMonoidAlgebra.single (Φ.dualSemigroupToCoxChartHom σ m) r ∈
    AddMonoidAlgebra.gradeBy R (Φ.coxChartDegreeHom σ) 0
  rw [← Φ.coxChartDegreeHom_dualSemigroupToCoxChartHom σ m]
  exact AddMonoidAlgebra.single_mem_gradeBy (Φ.coxChartDegreeHom σ) _ r

/-- Canonical `R`-algebra map `R[S_σ] →ₐ[R] Φ.coxChartDegreeZeroSubalgebra R σ`. -/
noncomputable def dualSemigroupToCoxChartAlgHom (Φ : Fan i) (R : Type*) [CommSemiring R]
    (σ : Φ.cones) :
    AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.val) →ₐ[R]
      Φ.coxChartDegreeZeroSubalgebra R σ :=
  (AddMonoidAlgebra.mapDomainAlgHom R R (Φ.dualSemigroupToCoxChartHom σ)).codRestrict
    (Φ.coxChartDegreeZeroSubalgebra R σ) fun x ↦ by
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | single m r =>
        rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
        exact Φ.single_dualSemigroupToCoxChartHom_mem R σ m r

/-- Underlying Laurent-algebra element of `Φ.dualSemigroupToCoxChartAlgHom R σ x`. -/
theorem dualSemigroupToCoxChartAlgHom_def (Φ : Fan i) (R : Type*) [CommSemiring R] (σ : Φ.cones)
    (x : AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.val)) :
    (Φ.dualSemigroupToCoxChartAlgHom R σ x : AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) =
      AddMonoidAlgebra.mapDomain (Φ.dualSemigroupToCoxChartHom σ) x := (rfl)

/-- Action of `Φ.dualSemigroupToCoxChartAlgHom R σ` on a single monomial `single m r`. -/
@[simp, grind =] theorem coe_dualSemigroupToCoxChartAlgHom_single (Φ : Fan i) (R : Type*)
    [CommSemiring R] (σ : Φ.cones) (m : dualSemigroup Φ.lattice σ.val) (r : R) :
    (Φ.dualSemigroupToCoxChartAlgHom R σ (AddMonoidAlgebra.single m r) :
        AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) =
      AddMonoidAlgebra.single (Φ.dualSemigroupToCoxChartHom σ m) r :=
  AddMonoidAlgebra.mapDomain_single

private noncomputable def invDualChar (Φ : Fan i) (σ : Φ.cones) (u : Φ.coxChartSubmonoid σ) :
    dualSemigroup Φ.lattice σ.val := by
  classical
  exact if h : u.val ∈ Φ.principalDivisorHom.range then
    ⟨h.choose, (Φ.mem_dualSemigroup_iff_rayGenerator σ h.choose).2 fun ρ hρ ↦ by
      have hm := h.choose_spec; have hρ' := u.property ρ hρ
      rwa [← hm, Φ.principalDivisorHom_apply] at hρ'⟩
  else 0

private theorem dualSemigroupToCoxChartHom_invDualChar (Φ : Fan i) (σ : Φ.cones)
    {u : Φ.coxChartSubmonoid σ} (hu : u.val ∈ Φ.principalDivisorHom.range) :
    Φ.dualSemigroupToCoxChartHom σ (Φ.invDualChar σ u) = u := by
  classical rw [invDualChar, dite_eq_left hu]; exact Subtype.ext hu.choose_spec

private theorem invDualChar_dualSemigroupToCoxChartHom {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) (m : dualSemigroup Φ.lattice σ.val) :
    Φ.invDualChar σ (Φ.dualSemigroupToCoxChartHom σ m) = m :=
  Subtype.ext <| ((Φ.principalDivisorHom_injective_iff).2 hspan) <| congrArg Subtype.val <|
    Φ.dualSemigroupToCoxChartHom_invDualChar σ (u := Φ.dualSemigroupToCoxChartHom σ m) ⟨m.val, rfl⟩

/-- When `Φ.HasSpanningRays`, `R[S_σ]` is `R`-isomorphic to `Φ.coxChartDegreeZeroSubalgebra R σ`. -/
noncomputable def dualSemigroupCoxChartAlgEquiv {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (R : Type*) [CommSemiring R] (σ : Φ.cones) :
    AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.val) ≃ₐ[R]
      Φ.coxChartDegreeZeroSubalgebra R σ :=
  let fwd := Φ.dualSemigroupToCoxChartAlgHom R σ
  { toFun := fwd
    invFun := fun y ↦ AddMonoidAlgebra.mapDomain (Φ.invDualChar σ) y.val
    left_inv := fun x ↦ by
      let g := AddMonoidAlgebra.mapDomainLinearMap R R (Φ.invDualChar σ)
      change g (AddMonoidAlgebra.mapDomainAlgHom R R (Φ.dualSemigroupToCoxChartHom σ) x) = x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | single m r =>
        change AddMonoidAlgebra.mapDomain (Φ.invDualChar σ)
          (AddMonoidAlgebra.mapDomain (Φ.dualSemigroupToCoxChartHom σ)
            (AddMonoidAlgebra.single m r)) = AddMonoidAlgebra.single m r
        rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
          invDualChar_dualSemigroupToCoxChartHom hspan σ m]
    right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
      have hy' := Φ.mem_coxChartDegreeZeroSubalgebra_iff.1 hy
      let g := (AddMonoidAlgebra.mapDomainAlgHom R R (Φ.dualSemigroupToCoxChartHom σ)).toLinearMap
      let h := AddMonoidAlgebra.mapDomainLinearMap R R (Φ.invDualChar σ)
      change g (h y) = y
      conv_lhs => rw [← y.sum_coeff_single]
      conv_rhs => rw [← y.sum_coeff_single]
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      change AddMonoidAlgebra.mapDomain (Φ.dualSemigroupToCoxChartHom σ)
        (AddMonoidAlgebra.mapDomain (Φ.invDualChar σ) (AddMonoidAlgebra.single u (y.coeff u))) =
        AddMonoidAlgebra.single u (y.coeff u)
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
        Φ.dualSemigroupToCoxChartHom_invDualChar σ (hy' u hu)]
    map_mul' := fwd.map_mul'
    map_add' := fwd.map_add'
    map_smul' := map_smul fwd }

/-- Forward action of `dualSemigroupCoxChartAlgEquiv` on a single character monomial. -/
@[simp, grind =] theorem coe_dualSemigroupCoxChartAlgEquiv_single {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) (R : Type*) [CommSemiring R] (σ : Φ.cones)
    (m : dualSemigroup Φ.lattice σ.val) (r : R) :
    (dualSemigroupCoxChartAlgEquiv hspan R σ (AddMonoidAlgebra.single m r) :
        AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) =
      AddMonoidAlgebra.single (Φ.dualSemigroupToCoxChartHom σ m) r :=
  AddMonoidAlgebra.mapDomain_single

/-- Inverse action of `dualSemigroupCoxChartAlgEquiv` on a single character monomial. -/
@[simp, grind =] theorem dualSemigroupCoxChartAlgEquiv_symm_single {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) (R : Type*) [CommSemiring R] (σ : Φ.cones)
    (m : dualSemigroup Φ.lattice σ.val) (r : R) :
    (dualSemigroupCoxChartAlgEquiv hspan R σ).symm
        ⟨AddMonoidAlgebra.single (Φ.dualSemigroupToCoxChartHom σ m) r,
          Φ.single_dualSemigroupToCoxChartHom_mem R σ m r⟩ =
      AddMonoidAlgebra.single m r := by
  have heq : (⟨AddMonoidAlgebra.single (Φ.dualSemigroupToCoxChartHom σ m) r,
      Φ.single_dualSemigroupToCoxChartHom_mem R σ m r⟩ :
        Φ.coxChartDegreeZeroSubalgebra R σ) =
      dualSemigroupCoxChartAlgEquiv hspan R σ (AddMonoidAlgebra.single m r) :=
    Subtype.ext (coe_dualSemigroupCoxChartAlgEquiv_single hspan R σ m r).symm
  rw [heq, (dualSemigroupCoxChartAlgEquiv hspan R σ).symm_apply_apply]

/-- Degree-zero subalgebra inside `Localization.Away (Φ.coxConeMonomial R σ)`. -/
noncomputable def localizationCoxChartDegreeZeroSubalgebra (Φ : Fan i) (R : Type*)
    [CommSemiring R] (σ : Φ.cones) :
    Subalgebra R (Localization.Away (Φ.coxConeMonomial R σ)) :=
  (Φ.coxChartDegreeZeroSubalgebra R σ).comap
    (Φ.localizationAwayCoxConeMonomialAlgEquiv R σ).toAlgHom

/-- Membership in `Φ.localizationCoxChartDegreeZeroSubalgebra R σ` is detected via
`Φ.localizationAwayCoxConeMonomialAlgEquiv R σ`. -/
@[simp, grind =] theorem mem_localizationCoxChartDegreeZeroSubalgebra_iff (Φ : Fan i) {R : Type*}
    [CommSemiring R] {σ : Φ.cones} {z : Localization.Away (Φ.coxConeMonomial R σ)} :
    z ∈ Φ.localizationCoxChartDegreeZeroSubalgebra R σ ↔
      Φ.localizationAwayCoxConeMonomialAlgEquiv R σ z ∈ Φ.coxChartDegreeZeroSubalgebra R σ :=
  Iff.rfl

/-- When `Φ.HasSpanningRays`, `R[S_σ]` is `R`-isomorphic to the degree-zero subalgebra of
`Localization.Away (Φ.coxConeMonomial R σ)`. -/
noncomputable def dualSemigroupLocalizationCoxChartAlgEquiv {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) (R : Type*) [CommSemiring R] (σ : Φ.cones) :
    AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.val) ≃ₐ[R]
      Φ.localizationCoxChartDegreeZeroSubalgebra R σ :=
  let e := Φ.localizationAwayCoxConeMonomialAlgEquiv R σ
  let f : Φ.coxChartDegreeZeroSubalgebra R σ →ₐ[R]
      Φ.localizationCoxChartDegreeZeroSubalgebra R σ :=
    (e.symm.toAlgHom.comp (Φ.coxChartDegreeZeroSubalgebra R σ).val).codRestrict
      (Φ.localizationCoxChartDegreeZeroSubalgebra R σ) fun y ↦ by
        change e (e.symm y.val) ∈ Φ.coxChartDegreeZeroSubalgebra R σ
        rw [e.apply_symm_apply]; exact y.property
  (dualSemigroupCoxChartAlgEquiv hspan R σ).trans
    { toFun := f
      invFun := fun z ↦ ⟨e z.val, z.property⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      right_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.val)
      map_mul' := f.map_mul'
      map_add' := f.map_add'
      map_smul' := map_smul f }

/-- Compatibility of `dualSemigroupLocalizationCoxChartAlgEquiv` with
`localizationAwayCoxConeMonomialAlgEquiv` and `dualSemigroupCoxChartAlgEquiv`. -/
@[simp] theorem localizationAwayCoxConeMonomialAlgEquiv_dualSemigroupLocalizationCoxChartAlgEquiv
    {Φ : Fan i} (hspan : Φ.HasSpanningRays) (R : Type*) [CommSemiring R] (σ : Φ.cones)
    (x : AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.val)) :
    Φ.localizationAwayCoxConeMonomialAlgEquiv R σ
        (dualSemigroupLocalizationCoxChartAlgEquiv hspan R σ x :
          Localization.Away (Φ.coxConeMonomial R σ)) =
      (dualSemigroupCoxChartAlgEquiv hspan R σ x :
        AddMonoidAlgebra R (Φ.coxChartSubmonoid σ)) :=
  (Φ.localizationAwayCoxConeMonomialAlgEquiv R σ).apply_symm_apply _

end ChartLocalization

end TauCeti.Toric.Fan

/-! ### 5. Concrete Non-Vacuity Witnesses on `ℙ¹` and `𝔸¹` -/

namespace TauCeti.Toric

section ConcreteWitnesses
private theorem one_notMem_negativeRayCone : (1 : Fin 1 → ℝ) ∉ negativeRayCone := by
  rw [mem_negativeRayCone_iff]; norm_num

private theorem neg_one_notMem_affineRayCone : -(1 : Fin 1 → ℝ) ∉ affineRayCone := by
  rw [mem_affineRayCone_iff]; norm_num

private theorem one_mem_projectiveLinePosRay :
    (1 : Fin 1 → ℝ) ∈ projectiveLinePosRay.toCone.val := by
  rw [← intCast_finOne_one, ← rayGenerator_projectiveLinePosRay]
  exact projectiveLineFan.rayGenerator_mem projectiveLinePosRay

private theorem neg_one_mem_projectiveLineNegRay :
    -(1 : Fin 1 → ℝ) ∈ projectiveLineNegRay.toCone.val := by
  rw [← intCast_finOne_one, ← map_neg, ← rayGenerator_projectiveLineNegRay]
  exact projectiveLineFan.rayGenerator_mem projectiveLineNegRay

/-- Complement ray finset of the positive ray cone in `projectiveLineFan` (`ℙ¹`). -/
@[simp] theorem complRayFinset_projectiveLinePos :
    projectiveLineFan.complRayFinset ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩ =
      {projectiveLineNegRay} := by
  ext ρ; simp only [Fan.mem_complRayFinset, Finset.mem_singleton]
  rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl
  · simp only [projectiveLinePosRay_ne_negRay, iff_false, not_not]
    exact Subtype.coe_le_coe.1 fun _ hx ↦
      (projectiveLineFan.toCone_eq_hull_rayGenerator projectiveLinePosRay ▸ hx :
        _ ∈ PointedCone.hull ℝ _) |> fun h ↦ by
        rwa [rayGenerator_projectiveLinePosRay, intCast_finOne_one, ← affineRayCone_def] at h
  · simp only [iff_true]
    exact fun hle ↦ neg_one_notMem_affineRayCone (hle neg_one_mem_projectiveLineNegRay)

/-- Complement ray finset of the negative ray cone in `projectiveLineFan` (`ℙ¹`). -/
@[simp] theorem complRayFinset_projectiveLineNeg :
    projectiveLineFan.complRayFinset ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩ =
      {projectiveLinePosRay} := by
  ext ρ; simp only [Fan.mem_complRayFinset, Finset.mem_singleton]
  rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl
  · simp only [iff_true]
    exact fun hle ↦ one_notMem_negativeRayCone (hle one_mem_projectiveLinePosRay)
  · simp only [projectiveLinePosRay_ne_negRay.symm, iff_false, not_not]
    exact Subtype.coe_le_coe.1 fun _ hx ↦
      (projectiveLineFan.toCone_eq_hull_rayGenerator projectiveLineNegRay ▸ hx :
        _ ∈ PointedCone.hull ℝ _) |> fun h ↦ by
        rwa [rayGenerator_projectiveLineNegRay, map_neg, intCast_finOne_one,
          ← negativeRayCone_def] at h

/-- On `projectiveLineFan` (`ℙ¹`), `B_R(ℙ¹) = Ideal.span {X ρ_+, X ρ_-}`. -/
theorem coxIrrelevantIdeal_projectiveLineFan (R : Type*) [CommSemiring R] :
    projectiveLineFan.coxIrrelevantIdeal R =
      Ideal.span {MvPolynomial.X projectiveLinePosRay, MvPolynomial.X projectiveLineNegRay} := by
  refine le_antisymm ?_ ?_
  · rw [Fan.coxIrrelevantIdeal_def, Ideal.span_le]
    rintro _ ⟨⟨σ, hσ⟩, rfl⟩
    rcases (mem_projectiveLineFan_cones σ).1 hσ with rfl | rfl | rfl
    · have hpos : projectiveLinePosRay ∈ projectiveLineFan.complRayFinset ⟨⊥, hσ⟩ := by
        rw [Fan.mem_complRayFinset]
        exact fun hle ↦ Fan.Ray.toCone_ne_bot projectiveLineFan projectiveLinePosRay
          (le_bot_iff.1 (Subtype.coe_le_coe.2 hle))
      rw [SetLike.mem_coe, Fan.coxConeMonomial_def, ← Finset.mul_prod_erase _ _ hpos]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · simpa [Fan.coxConeMonomial_def] using Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · simpa [Fan.coxConeMonomial_def] using Ideal.subset_span (Set.mem_insert _ _)
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · have h := projectiveLineFan.coxConeMonomial_mem_coxIrrelevantIdeal R
        ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩
      simpa [Fan.coxConeMonomial_def] using h
    · have h := projectiveLineFan.coxConeMonomial_mem_coxIrrelevantIdeal R
        ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩
      simpa [Fan.coxConeMonomial_def] using h

/-- Over `ℤ` (`[Nontrivial ℤ]`), `projectiveLineFan.coxIrrelevantIdeal ℤ ≠ ⊤`. -/
theorem coxIrrelevantIdeal_projectiveLineFan_int_ne_top :
    projectiveLineFan.coxIrrelevantIdeal ℤ ≠ ⊤ := by
  rw [ne_eq, projectiveLineFan.coxIrrelevantIdeal_eq_top_iff ℤ]
  rintro (hsub | ⟨⟨σ, hσ⟩, hall⟩)
  · exact not_subsingleton ℤ hsub
  · rcases (mem_projectiveLineFan_cones σ).1 hσ with rfl | rfl | rfl
    · exact Fan.Ray.toCone_ne_bot projectiveLineFan projectiveLinePosRay
        (le_bot_iff.1 (Subtype.coe_le_coe.2 (hall projectiveLinePosRay)))
    · exact neg_one_notMem_affineRayCone
        (hall projectiveLineNegRay neg_one_mem_projectiveLineNegRay)
    · exact one_notMem_negativeRayCone
        (hall projectiveLinePosRay one_mem_projectiveLinePosRay)

/-- On `affineRayFan` (`𝔸¹`), `B_R(𝔸¹) = ⊤` since `affineRayFanMaxCone` contains all rays. -/
@[simp] theorem coxIrrelevantIdeal_affineRayFan (R : Type*) [CommSemiring R] :
    affineRayFan.coxIrrelevantIdeal R = ⊤ := by
  rw [affineRayFan.coxIrrelevantIdeal_eq_top_iff R]
  exact Or.inr ⟨affineRayFanMaxCone, fun ρ ↦ (mem_affineRayFan_cones.1 ρ.toCone.property).le⟩

/-- Concrete `[Nontrivial ℤ]` positive witness: `affineRayFan.coxIrrelevantIdeal ℤ = ⊤`. -/
theorem coxIrrelevantIdeal_affineRayFan_int_eq_top :
    affineRayFan.coxIrrelevantIdeal ℤ = ⊤ :=
  coxIrrelevantIdeal_affineRayFan ℤ

/-- On `projectiveLineFan` (`ℙ¹`), `{ρ_+, ρ_-}` is a Cox transversal whereas `{ρ_+}` is not. -/
theorem isCoxTransversal_projectiveLineFan_witnesses :
    projectiveLineFan.IsCoxTransversal {projectiveLinePosRay, projectiveLineNegRay} ∧
      ¬ projectiveLineFan.IsCoxTransversal {projectiveLinePosRay} := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (mem_projectiveLineFan_cones σ).1 hσ with rfl | rfl | rfl
    · exact ⟨projectiveLinePosRay, Or.inl rfl, fun hle ↦
        Fan.Ray.toCone_ne_bot projectiveLineFan projectiveLinePosRay
          (le_bot_iff.1 (Subtype.coe_le_coe.2 hle))⟩
    · exact ⟨projectiveLineNegRay, Or.inr rfl,
        (projectiveLineFan.mem_complRayFinset _ _).1 (by simp)⟩
    · exact ⟨projectiveLinePosRay, Or.inl rfl,
        (projectiveLineFan.mem_complRayFinset _ _).1 (by simp)⟩
  · obtain ⟨ρ, hρ, hnot⟩ := h ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩
    rw [Set.mem_singleton_iff] at hρ; subst hρ
    have hmem := (projectiveLineFan.mem_complRayFinset
      ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩ projectiveLinePosRay).2 hnot
    rw [complRayFinset_projectiveLinePos, Finset.mem_singleton] at hmem
    exact projectiveLinePosRay_ne_negRay hmem

end ConcreteWitnesses

end TauCeti.Toric
