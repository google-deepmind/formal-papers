module

public import PaperLib.Algebra.OreExtension.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Commutativity, Units, and Opposite Algebras of Ore Extensions

This module develops three structural pillars for an Ore extension `R[X; σ, δ]`
(`TauCeti.OreExtension σ δ`) over a `k`-algebra `R`:

1. **Comparison with `Polynomial R` and commutativity (`polynomialAlgEquiv`, `mul_comm_iff`)**:
   when `σ = AlgHom.id k R` and `δ = 0`, the universal property identifies `R[X; id, 0]` with
   `Polynomial R` as a `k`-algebra, preserving constants, the variable, monomials, coefficients,
   natural degrees, and leading coefficients. For general `(σ, δ)`, multiplication on
   `OreExtension σ δ` is commutative if and only if `R` is commutative, `σ = AlgHom.id k R`, and
   `δ = 0`.
2. **Units over semirings without zero divisors and the dual-number counterexample
   (`isUnit_iff_eq_C_and_isUnit`, `unitsEquiv`,
   `isUnit_one_add_C_eps_mul_X_dualNumber_int`)**: when `R` has no zero divisors and `σ` is
   injective, every unit of `OreExtension σ δ` has natural degree `0`, yielding an explicit
   choice-free multiplicative equivalence `(OreExtension σ δ)ˣ ≃* Rˣ`. When `[NoZeroDivisors R]`
   is omitted, `1 + C ε * X` in `(DualNumber ℤ)[X; id, 0]` is a unit of natural degree `1`.
3. **Opposite algebra of an Ore extension (`oppositeTwist`, `oppositeSigmaDerivation`,
   `mulOppositeAlgEquiv`, `mulOppositeAlgEquivOfBijective`)**: when `eσ : R ≃ₐ[k] R` is a
   `k`-algebra automorphism of a ring `R` and `δ` is an `eσ`-derivation, the opposite `k`-algebra
   `(OreExtension eσ.toAlgHom δ)ᵐᵒᵖ` is canonically isomorphic to the Ore extension over `Rᵐᵒᵖ`
   with twist `op a ↦ op (eσ.symm a)` and skew derivation `op a ↦ op (-δ (eσ.symm a))`, preserving
   natural degrees.

## Main declarations

- `TauCeti.OreExtension.polynomialAlgEquiv`: `k`-algebra equivalence
  `OreExtension (AlgHom.id k R) 0 ≃ₐ[k] Polynomial R`.
- `TauCeti.OreExtension.mul_comm_iff`: characterization of commutativity of `OreExtension σ δ`.
- `TauCeti.OreExtension.eq_C_coeff_zero_of_natDegree_eq_zero`,
  `TauCeti.OreExtension.IsUnit.C`, `TauCeti.OreExtension.natDegree_eq_zero_of_isUnit`,
  `TauCeti.OreExtension.isUnit_iff_eq_C_and_isUnit`, `TauCeti.OreExtension.isUnit_C_iff`,
  `TauCeti.OreExtension.unitsEquiv`: characterization of units and explicit isomorphism
  `(OreExtension σ δ)ˣ ≃* Rˣ` under `[NoZeroDivisors R]` and `Function.Injective σ`.
- `TauCeti.OreExtension.isUnit_one_add_C_eps_mul_X_dualNumber_int`,
  `TauCeti.OreExtension.natDegree_one_add_C_eps_mul_X_dualNumber_int`: degree-`1` unit witness in
  `(DualNumber ℤ)[X; id, 0]` when `[NoZeroDivisors R]` is omitted.
- `TauCeti.OreExtension.oppositeTwist`, `TauCeti.OreExtension.oppositeSigmaDerivation`,
  `TauCeti.OreExtension.mulOppositeAlgEquiv`,
  `TauCeti.OreExtension.mulOppositeAlgEquivOfBijective`: opposite `k`-algebra presentation of an
  Ore extension by an automorphism (or bijective algebra endomorphism).

## References

* Nicolas Aragon, Chloé Baïsse, Anthony Fraga, Philippe Gaborit, Ilaria Zappatore,
  *Constant-time decoding of Gabidulin codes and their generalizations with application to RQC*,
  arXiv:2607.20305 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.OreExtension

/-! ### 1. Comparison with `Polynomial R` and commutativity characterization -/

section Polynomial

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]

/-- The Ore extension `R[X; id, 0]` with trivial twist and zero skew derivation is canonically
isomorphic as a `k`-algebra to the ordinary polynomial ring `Polynomial R`. -/
def polynomialAlgEquiv : OreExtension (AlgHom.id k R) 0 ≃ₐ[k] Polynomial R :=
  AlgEquiv.ofAlgHom
    (liftAlgHom Polynomial.CAlgHom Polynomial.X fun a ↦ by
      simp [Polynomial.X_mul_C])
    (Polynomial.eval₂AlgHom CAlgHom X fun a ↦ by
      rw [commute_iff_eq, CAlgHom_eq_C]
      symm
      simpa using X_mul_C (σ := AlgHom.id k R) (δ := 0) a)
    (by
      ext a
      · simp
      · simp)
    (algHom_ext (fun a ↦ by simp) (by simp))

/-- `polynomialAlgEquiv` sends constant Ore polynomials `C a` to `Polynomial.C a`. -/
@[simp, grind =]
theorem polynomialAlgEquiv_C (a : R) :
    polynomialAlgEquiv (k := k) (C a) = Polynomial.C a := by
  simp [polynomialAlgEquiv]

/-- `polynomialAlgEquiv` sends the Ore indeterminate `X` to `Polynomial.X`. -/
@[simp, grind =]
theorem polynomialAlgEquiv_X :
    polynomialAlgEquiv (k := k) (R := R) X = Polynomial.X := by
  simp [polynomialAlgEquiv]

/-- `polynomialAlgEquiv` sends left monomials `monomial n a` to `Polynomial.monomial n a`. -/
@[simp, grind =]
theorem polynomialAlgEquiv_monomial (n : ℕ) (a : R) :
    polynomialAlgEquiv (k := k) (monomial n a) = Polynomial.monomial n a := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, polynomialAlgEquiv_C, polynomialAlgEquiv_X,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- Explicit evaluation formula for `polynomialAlgEquiv` on an Ore polynomial. -/
theorem polynomialAlgEquiv_def (p : OreExtension (AlgHom.id k R) 0) :
    polynomialAlgEquiv (k := k) p = eval₂ Polynomial.C Polynomial.X p := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, map_add, ih, polynomialAlgEquiv_monomial, eval₂_monomial,
      Polynomial.C_mul_X_pow_eq_monomial]

/-- The inverse of `polynomialAlgEquiv` sends `Polynomial.C a` to `C a`. -/
@[simp, grind =]
theorem polynomialAlgEquiv_symm_C (a : R) :
    (polynomialAlgEquiv (k := k)).symm (Polynomial.C a) = C a := by
  rw [AlgEquiv.symm_apply_eq, polynomialAlgEquiv_C]

/-- The inverse of `polynomialAlgEquiv` sends `Polynomial.X` to `X`. -/
@[simp, grind =]
theorem polynomialAlgEquiv_symm_X :
    (polynomialAlgEquiv (k := k) (R := R)).symm Polynomial.X = X := by
  rw [AlgEquiv.symm_apply_eq, polynomialAlgEquiv_X]

/-- The inverse of `polynomialAlgEquiv` sends `Polynomial.monomial n a` to `monomial n a`. -/
@[simp, grind =]
theorem polynomialAlgEquiv_symm_monomial (n : ℕ) (a : R) :
    (polynomialAlgEquiv (k := k)).symm (Polynomial.monomial n a) = monomial n a := by
  rw [AlgEquiv.symm_apply_eq, polynomialAlgEquiv_monomial]

/-- `polynomialAlgEquiv` preserves all coefficients. -/
@[simp, grind =]
theorem coeff_polynomialAlgEquiv (p : OreExtension (AlgHom.id k R) 0) (n : ℕ) :
    (polynomialAlgEquiv (k := k) p).coeff n = coeff p n := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [map_add, Polynomial.coeff_add, coeff_add, ih, polynomialAlgEquiv_monomial,
      Polynomial.coeff_monomial, coeff_monomial, Finsupp.single_apply]
    simp only [eq_comm (a := n) (b := m)]

/-- The inverse of `polynomialAlgEquiv` preserves all coefficients. -/
@[simp, grind =]
theorem coeff_polynomialAlgEquiv_symm (p : Polynomial R) (n : ℕ) :
    coeff ((polynomialAlgEquiv (k := k)).symm p) n = p.coeff n := by
  rw [← coeff_polynomialAlgEquiv (k := k), AlgEquiv.apply_symm_apply]

/-- `polynomialAlgEquiv` preserves natural degrees (including `natDegree 0 = 0`). -/
@[simp, grind =]
theorem natDegree_polynomialAlgEquiv (p : OreExtension (AlgHom.id k R) 0) :
    (polynomialAlgEquiv (k := k) p).natDegree = p.natDegree := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
    intro i hi
    rw [Nat.cast_lt] at hi
    rw [coeff_polynomialAlgEquiv, coeff_eq_zero_of_natDegree_lt hi]
  · refine natDegree_le_iff.mpr fun i hi ↦ ?_
    rw [← coeff_polynomialAlgEquiv (k := k)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hi

/-- The inverse of `polynomialAlgEquiv` preserves natural degrees. -/
@[simp, grind =]
theorem natDegree_polynomialAlgEquiv_symm (p : Polynomial R) :
    ((polynomialAlgEquiv (k := k)).symm p).natDegree = p.natDegree := by
  rw [← natDegree_polynomialAlgEquiv (k := k), AlgEquiv.apply_symm_apply]

/-- `polynomialAlgEquiv` preserves leading coefficients. -/
@[simp, grind =]
theorem leadingCoeff_polynomialAlgEquiv (p : OreExtension (AlgHom.id k R) 0) :
    (polynomialAlgEquiv (k := k) p).leadingCoeff = p.leadingCoeff := by
  rw [← Polynomial.coeff_natDegree, leadingCoeff_def, natDegree_polynomialAlgEquiv,
    coeff_polynomialAlgEquiv]

/-- The inverse of `polynomialAlgEquiv` preserves leading coefficients. -/
@[simp, grind =]
theorem leadingCoeff_polynomialAlgEquiv_symm (p : Polynomial R) :
    ((polynomialAlgEquiv (k := k)).symm p).leadingCoeff = p.leadingCoeff := by
  rw [← leadingCoeff_polynomialAlgEquiv (k := k), AlgEquiv.apply_symm_apply]

end Polynomial

section Commutativity

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Multiplication in an Ore extension `OreExtension σ δ` is commutative if and only if the
coefficient semiring `R` has commutative multiplication, the twist `σ` is the identity `k`-algebra
homomorphism, and the skew derivation `δ` is zero. -/
theorem mul_comm_iff :
    (∀ p q : OreExtension σ δ, p * q = q * p) ↔
      (∀ a b : R, a * b = b * a) ∧ σ = AlgHom.id k R ∧ δ = 0 := by
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_, AlgHom.ext fun a ↦ ?_, SigmaDerivation.ext fun a ↦ ?_⟩
    · have hab := congrArg (fun p ↦ coeff p 0) (h (C a) (C b))
      simpa [← C_mul] using hab
    · have hXa := congrArg (fun p ↦ coeff p 1) (h X (C a))
      rw [X_mul_C, ← pow_one X, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial] at hXa
      simpa using hXa
    · have hXa := congrArg (fun p ↦ coeff p 0) (h X (C a))
      rw [X_mul_C, ← pow_one X, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial] at hXa
      simpa using hXa
  · rintro ⟨hR, rfl, rfl⟩ p q
    let : CommSemiring R := { ‹Semiring R› with mul_comm := hR }
    exact (polynomialAlgEquiv (k := k)).injective (by rw [map_mul, map_mul, mul_comm])

end Commutativity

/-! ### 2. Units over semirings without zero divisors and the dual-number witness -/

section Units

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- An Ore polynomial of natural degree zero equals the constant Ore polynomial given by its
degree-zero coefficient. -/
theorem eq_C_coeff_zero_of_natDegree_eq_zero {p : OreExtension σ δ} (hp : p.natDegree = 0) :
    p = C (coeff p 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 1)]

/-- Every unit of the coefficient semiring `R` embeds as a constant unit in `OreExtension σ δ`. -/
theorem IsUnit.C {a : R} (ha : IsUnit a) : IsUnit (C (σ := σ) (δ := δ) a) := by
  simpa using ha.map (CRingHom (σ := σ) (δ := δ))

section NoZeroDivisors

variable [NoZeroDivisors R]

/-- Over a semiring without zero divisors with an injective twist `σ`, every unit of
`OreExtension σ δ` has natural degree zero. -/
theorem natDegree_eq_zero_of_isUnit (hσ : Function.Injective σ) {p : OreExtension σ δ}
    (hp : IsUnit p) : p.natDegree = 0 := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · refine Nat.eq_zero_of_le_zero (natDegree_le_iff.mpr fun i _ ↦ ?_)
    exact Subsingleton.elim _ _
  · rcases hp with ⟨u, rfl⟩
    have hmul : ((u : OreExtension σ δ) * ↑u⁻¹).natDegree =
        (u : OreExtension σ δ).natDegree + (↑u⁻¹ : OreExtension σ δ).natDegree :=
      natDegree_mul hσ u.ne_zero u⁻¹.ne_zero
    rw [Units.mul_inv, natDegree_one] at hmul
    omega

/-- Over a semiring without zero divisors with an injective twist `σ`, an Ore polynomial is a unit
if and only if it is the constant embedding `C a` of a unit `a : R`. -/
theorem isUnit_iff_eq_C_and_isUnit (hσ : Function.Injective σ) {p : OreExtension σ δ} :
    IsUnit p ↔ ∃ a : R, IsUnit a ∧ p = C a := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · have hp0 : p = C (coeff p 0) :=
      eq_C_coeff_zero_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hσ hp)
    rcases hp with ⟨u, rfl⟩
    have hinv0 : (↑u⁻¹ : OreExtension σ δ) = C (coeff (↑u⁻¹ : OreExtension σ δ) 0) :=
      eq_C_coeff_zero_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hσ u⁻¹.isUnit)
    have h1 : coeff (u : OreExtension σ δ) 0 * coeff (↑u⁻¹ : OreExtension σ δ) 0 = 1 :=
      C_injective (σ := σ) (δ := δ) (by rw [C_mul, ← hp0, ← hinv0, Units.mul_inv, C_one])
    have h2 : coeff (↑u⁻¹ : OreExtension σ δ) 0 * coeff (u : OreExtension σ δ) 0 = 1 :=
      C_injective (σ := σ) (δ := δ) (by rw [C_mul, ← hp0, ← hinv0, Units.inv_mul, C_one])
    exact ⟨coeff (u : OreExtension σ δ) 0, ⟨⟨_, _, h1, h2⟩, rfl⟩, hp0⟩
  · rintro ⟨a, ha, rfl⟩
    exact IsUnit.C ha

/-- Over a semiring without zero divisors with an injective twist `σ`, a constant Ore polynomial
`C a` is a unit in `OreExtension σ δ` if and only if `a` is a unit in `R`. -/
@[simp, grind =]
theorem isUnit_C_iff (hσ : Function.Injective σ) {a : R} :
    IsUnit (C (σ := σ) (δ := δ) a) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, IsUnit.C⟩
  obtain ⟨b, hb, hC⟩ := (isUnit_iff_eq_C_and_isUnit hσ).mp h
  rwa [C_injective hC]

/-- Explicit choice-free multiplicative equivalence between the unit group of `OreExtension σ δ`
and `Rˣ` when `R` has no zero divisors and `σ` is injective. -/
def unitsEquiv (hσ : Function.Injective σ) : (OreExtension σ δ)ˣ ≃* Rˣ where
  toFun u :=
    { val := coeff (u : OreExtension σ δ) 0
      inv := coeff (↑u⁻¹ : OreExtension σ δ) 0
      val_inv := by
        have hu : (u : OreExtension σ δ) = C (coeff (u : OreExtension σ δ) 0) :=
          eq_C_coeff_zero_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hσ u.isUnit)
        have hinv : (↑u⁻¹ : OreExtension σ δ) = C (coeff (↑u⁻¹ : OreExtension σ δ) 0) :=
          eq_C_coeff_zero_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hσ u⁻¹.isUnit)
        exact C_injective (σ := σ) (δ := δ) (by rw [C_mul, ← hu, ← hinv, Units.mul_inv, C_one])
      inv_val := by
        have hu : (u : OreExtension σ δ) = C (coeff (u : OreExtension σ δ) 0) :=
          eq_C_coeff_zero_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hσ u.isUnit)
        have hinv : (↑u⁻¹ : OreExtension σ δ) = C (coeff (↑u⁻¹ : OreExtension σ δ) 0) :=
          eq_C_coeff_zero_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hσ u⁻¹.isUnit)
        exact C_injective (σ := σ) (δ := δ) (by rw [C_mul, ← hu, ← hinv, Units.inv_mul, C_one]) }
  invFun u :=
    { val := C (u : R)
      inv := C (↑u⁻¹ : R)
      val_inv := by rw [← C_mul, Units.mul_inv, C_one]
      inv_val := by rw [← C_mul, Units.inv_mul, C_one] }
  left_inv u := Units.ext <|
    (eq_C_coeff_zero_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hσ u.isUnit)).symm
  right_inv u := Units.ext (by simp)
  map_mul' u₁ u₂ := Units.ext <| by
    have hu₁ : (u₁ : OreExtension σ δ) = C (coeff (u₁ : OreExtension σ δ) 0) :=
      eq_C_coeff_zero_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hσ u₁.isUnit)
    have hu₂ : (u₂ : OreExtension σ δ) = C (coeff (u₂ : OreExtension σ δ) 0) :=
      eq_C_coeff_zero_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hσ u₂.isUnit)
    change coeff ((u₁ : OreExtension σ δ) * (u₂ : OreExtension σ δ)) 0 =
      coeff (u₁ : OreExtension σ δ) 0 * coeff (u₂ : OreExtension σ δ) 0
    rw [hu₁, hu₂, ← C_mul, coeff_C]
    simp

/-- Explicit description of the value and inverse coordinates of `unitsEquiv`. -/
theorem unitsEquiv_def (hσ : Function.Injective σ) (u : (OreExtension σ δ)ˣ) :
    (unitsEquiv hσ u).val = coeff (u : OreExtension σ δ) 0 ∧
      (unitsEquiv hσ u).inv = coeff (↑u⁻¹ : OreExtension σ δ) 0 :=
  ⟨rfl, rfl⟩

/-- The underlying ring element of `unitsEquiv hσ u` is the degree-zero coefficient of `u`. -/
@[simp, grind =]
theorem val_unitsEquiv (hσ : Function.Injective σ) (u : (OreExtension σ δ)ˣ) :
    ((unitsEquiv hσ u : Rˣ) : R) = coeff (u : OreExtension σ δ) 0 :=
  rfl

/-- The underlying Ore polynomial of `(unitsEquiv hσ).symm u` is the constant `C u`. -/
@[simp, grind =]
theorem val_unitsEquiv_symm (hσ : Function.Injective σ) (u : Rˣ) :
    ((unitsEquiv (σ := σ) (δ := δ) hσ).symm u : OreExtension σ δ) = C (u : R) :=
  rfl

end NoZeroDivisors

end Units

section DualNumberWitness

/-- Over `DualNumber ℤ` (which has nilpotent zero divisors since `ε ^ 2 = 0`), the linear Ore
polynomial `1 + C ε * X` is a unit in `OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0` with inverse
`1 - C ε * X`, showing that `[NoZeroDivisors R]` cannot be dropped from
`isUnit_iff_eq_C_and_isUnit`. -/
theorem isUnit_one_add_C_eps_mul_X_dualNumber_int :
    IsUnit ((1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) + C DualNumber.eps * X) := by
  set u : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0 := C DualNumber.eps * X
  have hu2 : u * u = 0 := by
    have hcomm : X * C (σ := AlgHom.id ℤ (DualNumber ℤ)) (δ := 0) DualNumber.eps =
        C DualNumber.eps * X := by
      simpa using X_mul_C (σ := AlgHom.id ℤ (DualNumber ℤ)) (δ := 0) DualNumber.eps
    calc
      u * u = C DualNumber.eps * (X * C DualNumber.eps) * X := by simp [u, mul_assoc]
      _ = (C DualNumber.eps * C DualNumber.eps) * (X * X) := by
        rw [hcomm]; simp [mul_assoc]
      _ = 0 := by rw [← C_mul, DualNumber.eps_mul_eps, map_zero, zero_mul]
  refine ⟨⟨1 + u, 1 - u, ?_, ?_⟩, rfl⟩
  · calc
      (1 + u) * (1 - u) = 1 - u + (u - u * u) := by
        rw [add_mul, one_mul, mul_sub, mul_one]
      _ = 1 := by rw [hu2, sub_zero, sub_add_cancel]
  · calc
      (1 - u) * (1 + u) = 1 + u - (u + u * u) := by
        rw [sub_mul, one_mul, mul_add, mul_one]
      _ = 1 := by rw [hu2, add_zero, add_sub_cancel_right]

/-- The unit `1 + C ε * X` in `OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0` has natural degree `1`,
witnessing failure of `natDegree_eq_zero_of_isUnit` when `[NoZeroDivisors R]` is omitted. -/
theorem natDegree_one_add_C_eps_mul_X_dualNumber_int :
    ((1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) + C DualNumber.eps * X).natDegree = 1 := by
  have hterm : (C DualNumber.eps * X : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) =
      monomial 1 DualNumber.eps := by
    simpa using C_mul_X_pow_eq_monomial
      (σ := AlgHom.id ℤ (DualNumber ℤ)) (δ := 0) DualNumber.eps 1
  rw [hterm]
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_monomial_le 1 _))
  · rw [coeff_add, ← C_one, coeff_C, coeff_monomial]
    simp only [Nat.one_ne_zero, ↓reduceIte, zero_add]
    intro h
    exact (one_ne_zero (α := ℤ)) (by simpa using congrArg TrivSqZeroExt.snd h)

end DualNumberWitness

/-! ### 3. Opposite algebra of an Ore extension -/

section Opposite

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The induced twist `Rᵐᵒᵖ →ₐ[k] Rᵐᵒᵖ` on the opposite coefficient algebra associated to a
`k`-algebra automorphism `eσ : R ≃ₐ[k] R`, sending `MulOpposite.op a` to
`MulOpposite.op (eσ.symm a)`. -/
def oppositeTwist (eσ : R ≃ₐ[k] R) : Rᵐᵒᵖ →ₐ[k] Rᵐᵒᵖ where
  toFun x := MulOpposite.op (eσ.symm x.unop)
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp
  commutes' c := by simp

/-- Pointwise formula for `oppositeTwist`. -/
theorem oppositeTwist_def (eσ : R ≃ₐ[k] R) (x : Rᵐᵒᵖ) :
    oppositeTwist eσ x = MulOpposite.op (eσ.symm x.unop) :=
  rfl

/-- Evaluation of `oppositeTwist eσ` on `MulOpposite.op a`. -/
@[simp, grind =]
theorem oppositeTwist_op (eσ : R ≃ₐ[k] R) (a : R) :
    oppositeTwist eσ (MulOpposite.op a) = MulOpposite.op (eσ.symm a) :=
  rfl

/-- The opposite twist of the identity automorphism `AlgEquiv.refl` is `AlgHom.id k Rᵐᵒᵖ`. -/
@[simp, grind =]
theorem oppositeTwist_refl :
    oppositeTwist (AlgEquiv.refl : R ≃ₐ[k] R) = AlgHom.id k Rᵐᵒᵖ := by
  ext x
  simp [oppositeTwist_def]

/-- The opposite twist `oppositeTwist eσ` is bijective on `Rᵐᵒᵖ`. -/
theorem oppositeTwist_bijective (eσ : R ≃ₐ[k] R) : Function.Bijective (oppositeTwist eσ) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨MulOpposite.op (eσ y.unop), ?_⟩⟩
  · exact MulOpposite.unop_injective (eσ.symm.injective (MulOpposite.op_injective h))
  · simp [oppositeTwist_def]

/-- Given a `k`-algebra automorphism `eσ : R ≃ₐ[k] R` and an `eσ`-derivation `δ`, the map sending
`MulOpposite.op a` to `MulOpposite.op (-δ (eσ.symm a))` is an `oppositeTwist eσ`-derivation on
`Rᵐᵒᵖ`. -/
def oppositeSigmaDerivation (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom) :
    SigmaDerivation (oppositeTwist eσ) where
  toFun x := MulOpposite.op (-δ (eσ.symm x.unop))
  map_add' x y := by
    refine MulOpposite.unop_injective ?_
    simp only [MulOpposite.unop_add, MulOpposite.unop_op, map_add]
    abel
  map_smul' c x := by
    refine MulOpposite.unop_injective ?_
    simp [MulOpposite.unop_smul]
  leibniz' x y := by
    refine MulOpposite.unop_injective ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MulOpposite.unop_add, MulOpposite.unop_mul,
      MulOpposite.unop_op, oppositeTwist_def]
    rw [map_mul, δ.leibniz, AlgEquiv.coe_toAlgHom, eσ.apply_symm_apply, neg_add_rev,
      ← neg_mul, ← mul_neg, add_comm]
  map_one' := by simp

/-- Pointwise formula for `oppositeSigmaDerivation`. -/
theorem oppositeSigmaDerivation_def (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom)
    (x : Rᵐᵒᵖ) :
    oppositeSigmaDerivation eσ δ x = MulOpposite.op (-δ (eσ.symm x.unop)) :=
  rfl

/-- Evaluation of `oppositeSigmaDerivation eσ δ` on `MulOpposite.op a`. -/
@[simp, grind =]
theorem oppositeSigmaDerivation_op (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom) (a : R) :
    oppositeSigmaDerivation eσ δ (MulOpposite.op a) = MulOpposite.op (-δ (eσ.symm a)) :=
  rfl

/-- The opposite skew derivation of the zero derivation is zero. -/
@[simp, grind =]
theorem oppositeSigmaDerivation_zero (eσ : R ≃ₐ[k] R) :
    oppositeSigmaDerivation eσ 0 = 0 := by
  ext x
  simp [oppositeSigmaDerivation_def]

/-- For a `k`-algebra automorphism `eσ : R ≃ₐ[k] R` and an `eσ`-derivation `δ`, the opposite
`k`-algebra `(OreExtension eσ.toAlgHom δ)ᵐᵒᵖ` is canonically isomorphic to the Ore extension
`OreExtension (oppositeTwist eσ) (oppositeSigmaDerivation eσ δ)` over `Rᵐᵒᵖ`, sending
`MulOpposite.op (C a)` to `C (MulOpposite.op a)` and `MulOpposite.op X` to `X`. -/
def mulOppositeAlgEquiv (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom) :
    (OreExtension eσ.toAlgHom δ)ᵐᵒᵖ ≃ₐ[k]
      OreExtension (oppositeTwist eσ) (oppositeSigmaDerivation eσ δ) :=
  let φ : OreExtension eσ.toAlgHom δ →ₐ[k]
      (OreExtension (oppositeTwist eσ) (oppositeSigmaDerivation eσ δ))ᵐᵒᵖ :=
    liftAlgHom
      { toFun := fun a ↦ MulOpposite.op (C (MulOpposite.op a))
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [← MulOpposite.op_mul, ← C_mul]
        map_zero' := by simp
        map_add' := fun a b ↦ by rw [MulOpposite.op_add, map_add, MulOpposite.op_add]
        commutes' := fun c ↦ by simp [MulOpposite.algebraMap_apply] }
      (MulOpposite.op X)
      fun a ↦ MulOpposite.unop_injective <| by
        simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op, AlgEquiv.coe_toAlgHom]
        have h := X_mul_C (σ := oppositeTwist eσ) (δ := oppositeSigmaDerivation eσ δ)
          (MulOpposite.op (eσ a))
        rw [oppositeTwist_op, oppositeSigmaDerivation_op, eσ.symm_apply_apply,
          MulOpposite.op_neg, map_neg] at h
        rw [h]
        abel
  let fwd : (OreExtension eσ.toAlgHom δ)ᵐᵒᵖ →ₐ[k]
      OreExtension (oppositeTwist eσ) (oppositeSigmaDerivation eσ δ) :=
    { toFun := fun z ↦ (φ z.unop).unop
      map_one' := by simp
      map_mul' := fun z w ↦ by rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
      map_zero' := by simp
      map_add' := fun z w ↦ by simp
      commutes' := fun c ↦ by
        rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op, φ.commutes,
          MulOpposite.algebraMap_apply, MulOpposite.unop_op] }
  let bwd : OreExtension (oppositeTwist eσ) (oppositeSigmaDerivation eσ δ) →ₐ[k]
      (OreExtension eσ.toAlgHom δ)ᵐᵒᵖ :=
    liftAlgHom
      { toFun := fun x ↦ MulOpposite.op (C x.unop)
        map_one' := by simp
        map_mul' := fun x y ↦ by simp [← MulOpposite.op_mul, ← C_mul]
        map_zero' := by simp
        map_add' := fun x y ↦ by rw [MulOpposite.unop_add, map_add, MulOpposite.op_add]
        commutes' := fun c ↦ by simp [MulOpposite.algebraMap_apply] }
      (MulOpposite.op X)
      fun x ↦ MulOpposite.unop_injective <| by
        simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op,
          oppositeTwist_def, oppositeSigmaDerivation_def, map_neg]
        have h := X_mul_C (σ := eσ.toAlgHom) (δ := δ) (eσ.symm x.unop)
        rw [AlgEquiv.coe_toAlgHom, eσ.apply_symm_apply] at h
        rw [h, add_neg_cancel_right]
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext
      (fun x ↦ by simp [fwd, bwd, φ])
      (by simp [fwd, bwd, φ]))
    (AlgHom.ext <| MulOpposite.rec' fun p ↦ by
      induction p using induction_on_mul with
      | C a => simp [fwd, bwd, φ]
      | X => simp [fwd, bwd, φ]
      | add p q hp hq =>
        rw [MulOpposite.op_add, map_add, AlgHom.id_apply] at *
        simpa using congrArg₂ (· + ·) hp hq
      | mul p q hp hq =>
        rw [MulOpposite.op_mul, map_mul, AlgHom.id_apply] at *
        simpa using congrArg₂ (· * ·) hq hp)

/-- `mulOppositeAlgEquiv eσ δ` sends `MulOpposite.op (C a)` to `C (MulOpposite.op a)`. -/
@[simp, grind =]
theorem mulOppositeAlgEquiv_op_C (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom) (a : R) :
    mulOppositeAlgEquiv eσ δ (MulOpposite.op (C a)) = C (MulOpposite.op a) := by
  simp [mulOppositeAlgEquiv]

/-- `mulOppositeAlgEquiv eσ δ` sends `MulOpposite.op X` to `X`. -/
@[simp, grind =]
theorem mulOppositeAlgEquiv_op_X (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom) :
    mulOppositeAlgEquiv eσ δ (MulOpposite.op X) = X := by
  simp [mulOppositeAlgEquiv]

/-- The inverse of `mulOppositeAlgEquiv eσ δ` sends `C x` to `MulOpposite.op (C x.unop)`. -/
@[simp, grind =]
theorem mulOppositeAlgEquiv_symm_C (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom)
    (x : Rᵐᵒᵖ) :
    (mulOppositeAlgEquiv eσ δ).symm (C x) = MulOpposite.op (C x.unop) := by
  simp [mulOppositeAlgEquiv]

/-- The inverse of `mulOppositeAlgEquiv eσ δ` sends `X` to `MulOpposite.op X`. -/
@[simp, grind =]
theorem mulOppositeAlgEquiv_symm_X (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom) :
    (mulOppositeAlgEquiv eσ δ).symm X = MulOpposite.op X := by
  simp [mulOppositeAlgEquiv]

/-- `mulOppositeAlgEquiv eσ δ` sends `MulOpposite.op (monomial n a)` to
`X ^ n * C (MulOpposite.op a)`. -/
@[simp, grind =]
theorem mulOppositeAlgEquiv_op_monomial (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom)
    (n : ℕ) (a : R) :
    mulOppositeAlgEquiv eσ δ (MulOpposite.op (monomial n a)) = X ^ n * C (MulOpposite.op a) := by
  rw [← C_mul_X_pow_eq_monomial, MulOpposite.op_mul, MulOpposite.op_pow, map_mul, map_pow,
    mulOppositeAlgEquiv_op_X, mulOppositeAlgEquiv_op_C]

/-- Explicit right-monomial expansion of `mulOppositeAlgEquiv` on an element `z` in terms of the
left-coefficient support of `z.unop`. -/
theorem mulOppositeAlgEquiv_def (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom)
    (z : (OreExtension eσ.toAlgHom δ)ᵐᵒᵖ) :
    mulOppositeAlgEquiv eσ δ z =
      ∑ i ∈ z.unop.toFinsupp.support, X ^ i * C (MulOpposite.op (coeff z.unop i)) := by
  obtain ⟨p⟩ := z
  change mulOppositeAlgEquiv eσ δ (MulOpposite.op p) =
    ∑ i ∈ p.toFinsupp.support, X ^ i * C (MulOpposite.op (coeff p i))
  conv_lhs => rw [← sum_monomial_eq p]
  have hop : MulOpposite.op (∑ i ∈ p.toFinsupp.support, monomial i (coeff p i)) =
      ∑ i ∈ p.toFinsupp.support, MulOpposite.op (monomial i (coeff p i)) :=
    map_sum (MulOpposite.opAddEquiv : OreExtension eσ.toAlgHom δ ≃+ _) _ _
  rw [hop, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mulOppositeAlgEquiv_op_monomial eσ δ i (coeff p i)

/-- `mulOppositeAlgEquiv` preserves the natural degree of every Ore polynomial. -/
@[simp, grind =]
theorem natDegree_mulOppositeAlgEquiv (eσ : R ≃ₐ[k] R) (δ : SigmaDerivation eσ.toAlgHom)
    (z : (OreExtension eσ.toAlgHom δ)ᵐᵒᵖ) :
    (mulOppositeAlgEquiv eσ δ z).natDegree = z.unop.natDegree := by
  obtain ⟨p⟩ := z
  change (mulOppositeAlgEquiv eσ δ (MulOpposite.op p)).natDegree = p.natDegree
  refine le_antisymm (natDegree_le_iff.mpr fun m hm ↦ ?_) ?_
  · rw [mulOppositeAlgEquiv_def, MulOpposite.unop_op, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ p.natDegree :=
      le_natDegree_of_ne_zero (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_X_pow_mul_C_le i _).trans_lt (lt_of_le_of_lt hi' hm))
  · by_cases hp : p = 0
    · simp [hp]
    · refine le_natDegree_of_ne_zero ?_
      rw [mulOppositeAlgEquiv_def, MulOpposite.unop_op, finsetSum_coeff,
        Finset.sum_eq_single p.natDegree]
      · rw [coeff_X_pow_mul_C_self]
        have hne : MulOpposite.op (coeff p p.natDegree) ≠ 0 := fun h0 ↦
          leadingCoeff_eq_zero.not.mpr hp (by
            rw [leadingCoeff_def]
            exact MulOpposite.op_injective h0)
        exact fun h ↦ hne (((oppositeTwist_bijective eσ).injective.iterate _).eq_iff.mp
          (h.trans (iterate_map_zero (oppositeTwist eσ) _).symm))
      · intro i hi hne
        have hi' : i ≤ p.natDegree :=
          le_natDegree_of_ne_zero (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
        exact coeff_eq_zero_of_natDegree_lt
          ((natDegree_X_pow_mul_C_le i _).trans_lt (lt_of_le_of_ne hi' hne))
      · intro hmem
        exfalso
        apply leadingCoeff_eq_zero.not.mpr hp
        rw [leadingCoeff_def, coeff_def]
        exact Finsupp.notMem_support_iff.mp hmem

/-- The inverse of `mulOppositeAlgEquiv eσ δ` preserves the natural degree of every Ore
polynomial. -/
@[simp, grind =]
theorem natDegree_unop_mulOppositeAlgEquiv_symm (eσ : R ≃ₐ[k] R)
    (δ : SigmaDerivation eσ.toAlgHom)
    (q : OreExtension (oppositeTwist eσ) (oppositeSigmaDerivation eσ δ)) :
    ((mulOppositeAlgEquiv eσ δ).symm q).unop.natDegree = q.natDegree := by
  rw [← natDegree_mulOppositeAlgEquiv eσ δ, AlgEquiv.apply_symm_apply]

/-- Convenience wrapper for `mulOppositeAlgEquiv` accepting a bijective `k`-algebra endomorphism
`σ : R →ₐ[k] R` and promoting it via `AlgEquiv.ofBijective σ hσ`. -/
def mulOppositeAlgEquivOfBijective {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) :
    (OreExtension σ δ)ᵐᵒᵖ ≃ₐ[k]
      OreExtension (oppositeTwist (AlgEquiv.ofBijective σ hσ))
        (oppositeSigmaDerivation (AlgEquiv.ofBijective σ hσ) δ) :=
  mulOppositeAlgEquiv (AlgEquiv.ofBijective σ hσ) δ

/-- Definitional unfolding of `mulOppositeAlgEquivOfBijective` in terms of `mulOppositeAlgEquiv`. -/
theorem mulOppositeAlgEquivOfBijective_def {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) :
    mulOppositeAlgEquivOfBijective hσ δ =
      mulOppositeAlgEquiv (AlgEquiv.ofBijective σ hσ) δ :=
  rfl

/-- `mulOppositeAlgEquivOfBijective hσ δ` sends `MulOpposite.op (C a)` to `C (MulOpposite.op a)`. -/
@[simp, grind =]
theorem mulOppositeAlgEquivOfBijective_op_C {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) (a : R) :
    mulOppositeAlgEquivOfBijective hσ δ (MulOpposite.op (C a)) = C (MulOpposite.op a) :=
  mulOppositeAlgEquiv_op_C (AlgEquiv.ofBijective σ hσ) δ a

/-- `mulOppositeAlgEquivOfBijective hσ δ` sends `MulOpposite.op X` to `X`. -/
@[simp, grind =]
theorem mulOppositeAlgEquivOfBijective_op_X {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) :
    mulOppositeAlgEquivOfBijective hσ δ (MulOpposite.op X) = X :=
  mulOppositeAlgEquiv_op_X (AlgEquiv.ofBijective σ hσ) δ

/-- The inverse of `mulOppositeAlgEquivOfBijective hσ δ` sends `C x` to
`MulOpposite.op (C x.unop)`. -/
@[simp, grind =]
theorem mulOppositeAlgEquivOfBijective_symm_C {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) (x : Rᵐᵒᵖ) :
    (mulOppositeAlgEquivOfBijective hσ δ).symm (C x) = MulOpposite.op (C x.unop) :=
  mulOppositeAlgEquiv_symm_C (AlgEquiv.ofBijective σ hσ) δ x

/-- The inverse of `mulOppositeAlgEquivOfBijective hσ δ` sends `X` to `MulOpposite.op X`. -/
@[simp, grind =]
theorem mulOppositeAlgEquivOfBijective_symm_X {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) :
    (mulOppositeAlgEquivOfBijective hσ δ).symm X = MulOpposite.op X :=
  mulOppositeAlgEquiv_symm_X (AlgEquiv.ofBijective σ hσ) δ

/-- `mulOppositeAlgEquivOfBijective hσ δ` preserves the natural degree of every Ore polynomial. -/
@[simp, grind =]
theorem natDegree_mulOppositeAlgEquivOfBijective {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) (z : (OreExtension σ δ)ᵐᵒᵖ) :
    (mulOppositeAlgEquivOfBijective hσ δ z).natDegree = z.unop.natDegree :=
  natDegree_mulOppositeAlgEquiv (AlgEquiv.ofBijective σ hσ) δ z

/-- The inverse of `mulOppositeAlgEquivOfBijective hσ δ` preserves the natural degree of every Ore
polynomial. -/
@[simp, grind =]
theorem natDegree_unop_mulOppositeAlgEquivOfBijective_symm {σ : R →ₐ[k] R}
    (hσ : Function.Bijective σ) (δ : SigmaDerivation σ)
    (q : OreExtension (oppositeTwist (AlgEquiv.ofBijective σ hσ))
      (oppositeSigmaDerivation (AlgEquiv.ofBijective σ hσ) δ)) :
    ((mulOppositeAlgEquivOfBijective hσ δ).symm q).unop.natDegree = q.natDegree :=
  natDegree_unop_mulOppositeAlgEquiv_symm (AlgEquiv.ofBijective σ hσ) δ q

end Opposite

/-! ### 4. Concrete domain and noncommutative witnesses over `ℤ` -/

section Witnesses

/-- Over the integral domain `ℤ`, the constant `-1` is a unit in `OreExtension (AlgHom.id ℤ ℤ) 0`
whereas the variable `X` is not a unit. -/
theorem isUnit_C_neg_one_and_not_isUnit_X_int :
    IsUnit (C (σ := AlgHom.id ℤ ℤ) (δ := 0) (-1 : ℤ)) ∧
      ¬ IsUnit (X : OreExtension (AlgHom.id ℤ ℤ) 0) := by
  refine ⟨by simp, fun hX ↦ ?_⟩
  have hdeg := natDegree_eq_zero_of_isUnit Function.injective_id hX
  rw [natDegree_X] at hdeg
  exact one_ne_zero hdeg

/-- Twisting `DualNumber ℤ` by the `ℤ`-algebra involution sending `ε` to `-ε` produces a genuinely
noncommutative Ore extension over a nontrivial ring. -/
theorem not_forall_mul_comm_neg_eps_dualNumber_int :
    let σ : DualNumber ℤ →ₐ[ℤ] DualNumber ℤ :=
      DualNumber.lift ⟨(Algebra.ofId ℤ (DualNumber ℤ), -DualNumber.eps),
        by simp, fun _ ↦ (DualNumber.commute_eps_left _).neg_left⟩
    ¬ ∀ p q : OreExtension σ 0, p * q = q * p := by
  intro σ hcomm
  obtain ⟨_, hσ, _⟩ := mul_comm_iff.mp hcomm
  have heps : (σ DualNumber.eps).snd = (AlgHom.id ℤ (DualNumber ℤ) DualNumber.eps).snd :=
    congrArg (fun (f : DualNumber ℤ →ₐ[ℤ] DualNumber ℤ) ↦ (f DualNumber.eps).snd) hσ
  simp [σ] at heps

end Witnesses

end TauCeti.OreExtension
