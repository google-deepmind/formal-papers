module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.QuadraticAlgebra
public import TauCeti.Algebra.QuadraticAlgebra.Etale

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Polynomial Presentations, Characteristic Polynomials, and Functoriality for Quadratic Algebras

This module develops the polynomial theory and coefficient functoriality of
`QuadraticAlgebra R a b`, building on `Mathlib.Algebra.QuadraticAlgebra`,
`Mathlib.RingTheory.QuadraticAlgebra`, `Mathlib.RingTheory.AdjoinRoot`,
`Mathlib.LinearAlgebra.Charpoly.Basic`, and `Mathlib.FieldTheory.Minpoly.Field`:

1. **Defining polynomial & separability (`QuadraticAlgebra.defPoly`,
   `QuadraticAlgebra.separable_defPoly_iff_isUnit_discr`)**: over any commutative ring `R`, the
   monic quadratic `defPoly a b = X ^ 2 - C b * X - C a : R[X]` annihilates `ω`, has discriminant
   `discr a b`, satisfies `(defPoly a b).derivative ^ 2 - 4 * defPoly a b = C (discr a b)`, and is
   separable iff `IsUnit (discr a b)` (over fields, `discr a b ≠ 0`).
2. **Quotient presentations & power basis (`QuadraticAlgebra.adjoinRootAlgEquiv`,
   `QuadraticAlgebra.quotientSpanAlgEquiv`, `QuadraticAlgebra.powerBasis`)**: evaluation at `ω`
   reduces modulo `defPoly a b`, has kernel `Ideal.span {defPoly a b}`, identifies
   `AdjoinRoot (defPoly a b)` and `R[X] ⧸ Ideal.span {defPoly a b}` with `QuadraticAlgebra R a b`,
   and furnishes the canonical rank-two `PowerBasis R (QuadraticAlgebra R a b)`.
3. **Characteristic and minimal polynomials (`QuadraticAlgebra.charpoly`)**: `charpoly z` is monic
   quadratic, agrees with left multiplication in `basis a b` and `LinearMap.mulLeft R z`,
   annihilates `z` and `star z`, and yields the minimal-polynomial degree dichotomy over domains.
4. **Coefficient functoriality (`QuadraticAlgebra.mapRingEquiv`, `QuadraticAlgebra.mapAlgHom`,
   `QuadraticAlgebra.mapAlgEquiv`)**: functorial action on coefficients preserving `ω`, `trace`,
   `norm`, `star`, and `charpoly`.
5. **Classification of `R`-derivations (`QuadraticAlgebra.derivationLinearEquiv`,
   `QuadraticAlgebra.discr_smul_derivation_apply`)**: `Derivation R (QuadraticAlgebra R a b) M` is
   `R`-linearly isomorphic to the annihilator of `ω - star ω` in `M`, universally killed by
   `discr a b`, and trivial whenever `IsUnit (discr a b)` or `Algebra.Etale`.

## Main declarations

- `QuadraticAlgebra.defPoly`, `QuadraticAlgebra.derivative_defPoly`,
  `QuadraticAlgebra.derivative_defPoly_sq_sub_four_mul`,
  `QuadraticAlgebra.separable_defPoly_iff_isUnit_discr`,
  `QuadraticAlgebra.separable_defPoly_iff_discr_ne_zero`: defining polynomial and separability.
- `QuadraticAlgebra.adjoinRootAlgEquiv`, `QuadraticAlgebra.quotientSpanAlgEquiv`,
  `QuadraticAlgebra.powerBasis`: quotient presentations and canonical power basis.
- `QuadraticAlgebra.charpoly`, `QuadraticAlgebra.charpoly_leftMulMatrix`,
  `QuadraticAlgebra.charpoly_mulLeft`, `QuadraticAlgebra.minpoly_eq_charpoly_iff`: characteristic
  and minimal polynomials.
- `QuadraticAlgebra.mapRingEquiv`, `QuadraticAlgebra.mapAlgHom`, `QuadraticAlgebra.mapAlgEquiv`:
  functoriality in the base ring or algebra.
- `QuadraticAlgebra.derivationLinearEquiv`, `QuadraticAlgebra.discr_smul_derivation_apply`,
  `QuadraticAlgebra.subsingleton_derivation_of_isUnit_discr`, `QuadraticAlgebra.dualIntDerivation`:
  classification of `R`-derivations and arithmetic witnesses.
-/

@[expose] public section

open Polynomial

namespace QuadraticAlgebra

/-! ### 1. Defining polynomial -/

section DefPoly

variable {R : Type*} [CommRing R]

/-- The defining monic quadratic polynomial `X ^ 2 - C b * X - C a : R[X]` of
`QuadraticAlgebra R a b`. -/
noncomputable def defPoly (a b : R) : R[X] :=
  X ^ 2 - C b * X - C a

/-- Explicit formula for `QuadraticAlgebra.defPoly`. -/
theorem defPoly_def (a b : R) : defPoly a b = X ^ 2 - C b * X - C a := rfl

/-- The defining polynomial `defPoly a b` is monic over any commutative ring `R`. -/
theorem monic_defPoly (a b : R) : (defPoly a b).Monic := by
  rw [defPoly_def]; monicity!

/-- Over a nontrivial commutative ring `R`, `defPoly a b` is nonzero. -/
theorem defPoly_ne_zero [Nontrivial R] (a b : R) : defPoly a b ≠ 0 :=
  (monic_defPoly a b).ne_zero

/-- Over a nontrivial commutative ring `R`, `defPoly a b` has degree `2`. -/
@[simp]
theorem degree_defPoly [Nontrivial R] (a b : R) : (defPoly a b).degree = 2 := by
  rw [defPoly_def]; compute_degree!

/-- Over a nontrivial commutative ring `R`, `defPoly a b` has natural degree `2`. -/
@[simp]
theorem natDegree_defPoly [Nontrivial R] (a b : R) : (defPoly a b).natDegree = 2 := by
  rw [defPoly_def]; compute_degree!

/-- The constant coefficient of `defPoly a b` is `-a`. -/
@[simp, grind =]
theorem coeff_defPoly_zero (a b : R) : (defPoly a b).coeff 0 = -a := by simp [defPoly_def]

/-- The linear coefficient of `defPoly a b` is `-b`. -/
@[simp, grind =]
theorem coeff_defPoly_one (a b : R) : (defPoly a b).coeff 1 = -b := by simp [defPoly_def]

/-- The quadratic coefficient of `defPoly a b` is `1`. -/
@[simp, grind =]
theorem coeff_defPoly_two (a b : R) : (defPoly a b).coeff 2 = 1 := by simp [defPoly_def]

/-- All coefficients of `defPoly a b` of degree strictly greater than `2` vanish. -/
@[simp]
theorem coeff_defPoly_of_two_lt (a b : R) {n : ℕ} (hn : 2 < n) : (defPoly a b).coeff n = 0 := by
  nontriviality R
  exact coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_defPoly] using hn)

/-- Evaluating `defPoly a b` at `r : R` gives `r ^ 2 - b * r - a`. -/
theorem eval_defPoly (a b r : R) : (defPoly a b).eval r = r ^ 2 - b * r - a := by simp [defPoly_def]

/-- An element `r : R` is a root of `defPoly a b` iff `r ^ 2 = a + b * r`. -/
theorem isRoot_defPoly_iff (a b r : R) : (defPoly a b).IsRoot r ↔ r ^ 2 = a + b * r := by
  rw [IsRoot.def, eval_defPoly, sub_eq_zero, sub_eq_iff_eq_add, add_comm]

/-- Evaluating `defPoly a b` in any commutative `R`-algebra `A` gives
`x ^ 2 - b • x - algebraMap R A a`. -/
theorem aeval_defPoly {A : Type*} [CommRing A] [Algebra R A] (a b : R) (x : A) :
    aeval x (defPoly a b) = x ^ 2 - b • x - algebraMap R A a := by
  simp [defPoly_def, Algebra.smul_def]

/-- The canonical generator `ω` of `QuadraticAlgebra R a b` is a root of `defPoly a b`. -/
@[simp]
theorem aeval_omega_defPoly {a b : R} :
    aeval (ω : QuadraticAlgebra R a b) (defPoly a b) = 0 := by
  rw [aeval_defPoly, omega_pow_two_eq_add, Algebra.algebraMap_eq_smul_one]
  abel

/-- The polynomial discriminant of `defPoly a b` equals the algebra discriminant `discr a b`. -/
@[simp]
theorem discr_defPoly (a b : R) : (defPoly a b).discr = discr a b := by
  rw [defPoly_def, polynomial_discr_eq_discr]

/-- Mapping `defPoly a b` along a ring homomorphism `f : R →+* S` yields `defPoly (f a) (f b)`. -/
@[simp]
theorem map_defPoly {S : Type*} [CommRing S] (f : R →+* S) (a b : R) :
    (defPoly a b).map f = defPoly (f a) (f b) := by
  simp [defPoly_def]

/-- The formal derivative of `defPoly a b` is `2 * X - C b`. -/
@[simp, grind =]
theorem derivative_defPoly (a b : R) : (defPoly a b).derivative = 2 * X - C b := by
  rw [defPoly_def, derivative_sub, derivative_sub, derivative_X_pow, derivative_C_mul_X,
    derivative_C, sub_zero, Nat.cast_ofNat, pow_one, Polynomial.C_ofNat]

/-- Polynomial identity relating the formal derivative of `defPoly a b` to `discr a b`. -/
theorem derivative_defPoly_sq_sub_four_mul (a b : R) :
    (defPoly a b).derivative ^ 2 - 4 * defPoly a b = C (discr a b) := by
  rw [derivative_defPoly, defPoly_def, discr_def, map_add, map_pow, map_mul, map_ofNat]
  ring

end DefPoly

/-! ### 2. Quotient-algebra presentations -/

section QuotientPresentation

variable {R : Type*} [CommRing R]

private lemma eq_C_add_C_mul_X_of_degree_lt_two {p : R[X]} (hp : p.degree < 2) :
    p = C (p.coeff 0) + C (p.coeff 1) * X := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hzero : p.coeff (n + 2) = 0 :=
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast Nat.le_add_left 2 n))
    simp [hzero]

private theorem aeval_omega_C_add_C_mul_X {a b : R} (x y : R) :
    aeval (ω : QuadraticAlgebra R a b) (C x + C y * X) = ⟨x, y⟩ := by
  ext <;> simp

/-- Evaluating any polynomial `p : R[X]` at `ω` extracts the constant and linear coefficients of
its remainder modulo `defPoly a b`. -/
theorem aeval_omega_eq_modByMonic {a b : R} (p : R[X]) :
    aeval (ω : QuadraticAlgebra R a b) p =
      ⟨(p %ₘ defPoly a b).coeff 0, (p %ₘ defPoly a b).coeff 1⟩ := by
  nontriviality R
  have hdeg : (p %ₘ defPoly a b).degree < 2 := by
    rw [← degree_defPoly a b]
    exact degree_modByMonic_lt p (monic_defPoly a b)
  conv_lhs =>
    rw [← aeval_modByMonic_eq_self_of_root (aeval_omega_defPoly (a := a) (b := b)),
      eq_C_add_C_mul_X_of_degree_lt_two hdeg]
  exact aeval_omega_C_add_C_mul_X _ _

/-- Over any commutative ring `R`, a polynomial `p : R[X]` vanishes at `ω` iff `defPoly a b ∣ p`. -/
theorem aeval_omega_eq_zero_iff {a b : R} (p : R[X]) :
    aeval (ω : QuadraticAlgebra R a b) p = 0 ↔ defPoly a b ∣ p := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq⟩ ↦ by simp [hq]⟩
  nontriviality R
  simp only [aeval_omega_eq_modByMonic, QuadraticAlgebra.ext_iff, re_zero, im_zero] at hp
  have hdeg : (p %ₘ defPoly a b).degree < 2 := by
    rw [← degree_defPoly a b]
    exact degree_modByMonic_lt p (monic_defPoly a b)
  rw [← modByMonic_eq_zero_iff_dvd (monic_defPoly a b),
    eq_C_add_C_mul_X_of_degree_lt_two hdeg, hp.1, hp.2]
  simp

/-- Over any commutative ring `R`, the kernel of `Polynomial.aeval (ω : QuadraticAlgebra R a b)`
is the principal ideal generated by `defPoly a b`. -/
theorem ker_aeval_omega (a b : R) :
    RingHom.ker (aeval (ω : QuadraticAlgebra R a b)).toRingHom = Ideal.span {defPoly a b} := by
  ext p
  rw [RingHom.mem_ker]
  exact (aeval_omega_eq_zero_iff p).trans Ideal.mem_span_singleton.symm

/-- Canonical `R`-algebra isomorphism `AdjoinRoot (defPoly a b) ≃ₐ[R] QuadraticAlgebra R a b`,
sending `AdjoinRoot.root (defPoly a b)` to `ω`, with explicit inverse
`z ↦ AdjoinRoot.mk (defPoly a b) (C z.re + C z.im * X)`. -/
noncomputable def adjoinRootAlgEquiv (a b : R) :
    AdjoinRoot (defPoly a b) ≃ₐ[R] QuadraticAlgebra R a b :=
  let f := AdjoinRoot.liftAlgHom (defPoly a b) (Algebra.ofId R (QuadraticAlgebra R a b)) ω
    (by simpa [aeval_def] using aeval_omega_defPoly (a := a) (b := b))
  { toFun := f
    invFun := fun z ↦ AdjoinRoot.mk (defPoly a b) (C z.re + C z.im * X)
    left_inv := fun x ↦ by
      induction x using AdjoinRoot.induction_on with
      | ih p =>
        have hf : f (AdjoinRoot.mk (defPoly a b) p) = aeval (ω : QuadraticAlgebra R a b) p := by
          rw [AdjoinRoot.liftAlgHom_mk, aeval_def]; rfl
        rw [hf, AdjoinRoot.mk_eq_mk, ← aeval_omega_eq_zero_iff, map_sub,
          aeval_omega_C_add_C_mul_X, mk_eta, sub_self]
    right_inv := fun z ↦ by
      have hf : f (AdjoinRoot.mk (defPoly a b) (C z.re + C z.im * X)) =
          aeval (ω : QuadraticAlgebra R a b) (C z.re + C z.im * X) := by
        rw [AdjoinRoot.liftAlgHom_mk, aeval_def]; rfl
      rw [hf, aeval_omega_C_add_C_mul_X]
    map_mul' := f.map_mul
    map_add' := f.map_add
    map_smul' := map_smul f }

/-- Explicit forward `AlgHom` formula for `QuadraticAlgebra.adjoinRootAlgEquiv`. -/
theorem adjoinRootAlgEquiv_def (a b : R) (x : AdjoinRoot (defPoly a b)) :
    adjoinRootAlgEquiv a b x =
      AdjoinRoot.liftAlgHom (defPoly a b) (Algebra.ofId R (QuadraticAlgebra R a b)) ω
        (by simpa [aeval_def] using aeval_omega_defPoly (a := a) (b := b)) x :=
  rfl

/-- `adjoinRootAlgEquiv a b` sends the adjoined root of `defPoly a b` to `ω`. -/
@[simp, grind =]
theorem adjoinRootAlgEquiv_root (a b : R) :
    adjoinRootAlgEquiv a b (AdjoinRoot.root (defPoly a b)) = ω := by
  simp [adjoinRootAlgEquiv_def]

/-- `adjoinRootAlgEquiv a b` sends the coset of `p : R[X]` to `aeval ω p`. -/
@[simp, grind =]
theorem adjoinRootAlgEquiv_mk (a b : R) (p : R[X]) :
    adjoinRootAlgEquiv a b (AdjoinRoot.mk (defPoly a b) p) =
      aeval (ω : QuadraticAlgebra R a b) p := by
  rw [adjoinRootAlgEquiv_def, AdjoinRoot.liftAlgHom_mk, aeval_def]
  rfl

/-- The inverse of `adjoinRootAlgEquiv a b` sends `z` to the coset of `C z.re + C z.im * X`. -/
@[simp, grind =]
theorem adjoinRootAlgEquiv_symm_apply (a b : R) (z : QuadraticAlgebra R a b) :
    (adjoinRootAlgEquiv a b).symm z = AdjoinRoot.mk (defPoly a b) (C z.re + C z.im * X) :=
  rfl

/-- The inverse of `adjoinRootAlgEquiv a b` sends `ω` to `AdjoinRoot.root (defPoly a b)`. -/
theorem adjoinRootAlgEquiv_symm_omega (a b : R) :
    (adjoinRootAlgEquiv a b).symm ω = AdjoinRoot.root (defPoly a b) := by
  simp

/-- Canonical `R`-algebra isomorphism
`(R[X] ⧸ Ideal.span {defPoly a b}) ≃ₐ[R] QuadraticAlgebra R a b` induced by evaluation at `ω`,
with explicit inverse `z ↦ Ideal.Quotient.mk _ (C z.re + C z.im * X)`. -/
noncomputable def quotientSpanAlgEquiv (a b : R) :
    (R[X] ⧸ Ideal.span {defPoly a b}) ≃ₐ[R] QuadraticAlgebra R a b :=
  adjoinRootAlgEquiv a b

/-- Explicit definition of `QuadraticAlgebra.quotientSpanAlgEquiv` via `adjoinRootAlgEquiv`. -/
theorem quotientSpanAlgEquiv_def (a b : R) :
    quotientSpanAlgEquiv a b = adjoinRootAlgEquiv a b :=
  rfl

/-- `quotientSpanAlgEquiv a b` sends the coset of `p : R[X]` to `aeval ω p`. -/
@[simp, grind =]
theorem quotientSpanAlgEquiv_mk (a b : R) (p : R[X]) :
    quotientSpanAlgEquiv a b (Ideal.Quotient.mk (Ideal.span {defPoly a b}) p) =
      aeval (ω : QuadraticAlgebra R a b) p :=
  adjoinRootAlgEquiv_mk a b p

/-- The inverse of `quotientSpanAlgEquiv a b` sends `z` to the coset of `C z.re + C z.im * X`. -/
@[simp, grind =]
theorem quotientSpanAlgEquiv_symm_apply (a b : R) (z : QuadraticAlgebra R a b) :
    (quotientSpanAlgEquiv a b).symm z =
      Ideal.Quotient.mk (Ideal.span {defPoly a b}) (C z.re + C z.im * X) :=
  adjoinRootAlgEquiv_symm_apply a b z

/-- The inverse of `quotientSpanAlgEquiv a b` sends `ω` to the coset of `X`. -/
theorem quotientSpanAlgEquiv_symm_omega (a b : R) :
    (quotientSpanAlgEquiv a b).symm ω = Ideal.Quotient.mk (Ideal.span {defPoly a b}) X := by
  simp

/-- Characteristic-free separability criterion: `defPoly a b` is separable iff `IsUnit (discr a b)`.
-/
theorem separable_defPoly_iff_isUnit_discr (a b : R) :
    (defPoly a b).Separable ↔ IsUnit (discr a b) := by
  rw [← (monic_defPoly a b).etale_adjoinRoot_iff, ← etale_iff_isUnit_discr]
  exact ⟨fun h ↦ h.of_equiv (adjoinRootAlgEquiv a b),
    fun h ↦ h.of_equiv (adjoinRootAlgEquiv a b).symm⟩

/-- Over a field `K`, `defPoly a b` is separable iff `discr a b ≠ 0`. -/
theorem separable_defPoly_iff_discr_ne_zero {K : Type*} [Field K] (a b : K) :
    (defPoly a b).Separable ↔ discr a b ≠ 0 := by
  rw [separable_defPoly_iff_isUnit_discr, isUnit_iff_ne_zero]

/-- The canonical rank-two `PowerBasis R (QuadraticAlgebra R a b)` with generator `ω` and basis
`basis a b`. -/
noncomputable def powerBasis (a b : R) : PowerBasis R (QuadraticAlgebra R a b) where
  gen := ω
  dim := 2
  basis := basis a b
  basis_eq_pow i := by fin_cases i <;> simp

@[simp, grind =] theorem powerBasis_gen (a b : R) : (powerBasis a b).gen = ω := rfl

@[simp, grind =] theorem powerBasis_dim (a b : R) : (powerBasis a b).dim = 2 := rfl

@[simp, grind =] theorem powerBasis_basis (a b : R) : (powerBasis a b).basis = basis a b := rfl

end QuotientPresentation

/-! ### 3. Characteristic and minimal polynomials -/

section Charpoly

variable {R : Type*} [CommRing R] {a b : R}

/-- The quadratic characteristic polynomial `X ^ 2 - C (trace z) * X + C (norm z) : R[X]` of an
element `z : QuadraticAlgebra R a b`. -/
noncomputable def charpoly (z : QuadraticAlgebra R a b) : R[X] :=
  X ^ 2 - C (trace z) * X + C (norm z)

/-- Explicit formula for `QuadraticAlgebra.charpoly`. -/
theorem charpoly_def (z : QuadraticAlgebra R a b) :
    charpoly z = X ^ 2 - C (trace z) * X + C (norm z) := rfl

/-- The characteristic polynomial `charpoly z` is monic over any commutative ring `R`. -/
theorem monic_charpoly (z : QuadraticAlgebra R a b) : (charpoly z).Monic := by
  rw [charpoly_def]; monicity!

/-- Over a nontrivial commutative ring `R`, `charpoly z` is nonzero. -/
theorem charpoly_ne_zero [Nontrivial R] (z : QuadraticAlgebra R a b) : charpoly z ≠ 0 :=
  (monic_charpoly z).ne_zero

/-- Over a nontrivial commutative ring `R`, `charpoly z` has degree `2`. -/
@[simp]
theorem degree_charpoly [Nontrivial R] (z : QuadraticAlgebra R a b) : (charpoly z).degree = 2 := by
  rw [charpoly_def]; compute_degree!

/-- Over a nontrivial commutative ring `R`, `charpoly z` has natural degree `2`. -/
@[simp]
theorem natDegree_charpoly [Nontrivial R] (z : QuadraticAlgebra R a b) :
    (charpoly z).natDegree = 2 := by
  rw [charpoly_def]; compute_degree!

/-- The constant coefficient of `charpoly z` is `norm z`. -/
@[simp, grind =]
theorem coeff_charpoly_zero (z : QuadraticAlgebra R a b) : (charpoly z).coeff 0 = norm z := by
  simp [charpoly_def]

/-- The linear coefficient of `charpoly z` is `-trace z`. -/
@[simp, grind =]
theorem coeff_charpoly_one (z : QuadraticAlgebra R a b) : (charpoly z).coeff 1 = -trace z := by
  simp [charpoly_def]

/-- The quadratic coefficient of `charpoly z` is `1`. -/
@[simp, grind =]
theorem coeff_charpoly_two (z : QuadraticAlgebra R a b) : (charpoly z).coeff 2 = 1 := by
  simp [charpoly_def]

/-- All coefficients of `charpoly z` of degree strictly greater than `2` vanish. -/
@[simp]
theorem coeff_charpoly_of_two_lt (z : QuadraticAlgebra R a b) {n : ℕ} (hn : 2 < n) :
    (charpoly z).coeff n = 0 := by
  nontriviality R
  exact coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_charpoly] using hn)

/-- Evaluating `charpoly z` at `r : R` gives `r ^ 2 - trace z * r + norm z`. -/
theorem eval_charpoly (z : QuadraticAlgebra R a b) (r : R) :
    (charpoly z).eval r = r ^ 2 - trace z * r + norm z := by simp [charpoly_def]

/-- The characteristic polynomial of the canonical generator `ω` is `defPoly a b`. -/
@[simp]
theorem charpoly_omega : charpoly (ω : QuadraticAlgebra R a b) = defPoly a b := by
  rw [charpoly_def, defPoly_def, trace_omega]
  have hnorm : norm (ω : QuadraticAlgebra R a b) = -a := by simp [norm_def]
  rw [hnorm, map_neg, ← sub_eq_add_neg]

/-- Conjugation preserves the characteristic polynomial. -/
@[simp]
theorem charpoly_star (z : QuadraticAlgebra R a b) : charpoly (star z) = charpoly z := by
  simp [charpoly_def]

/-- The characteristic polynomial of a scalar `algebraMap R _ r` is `(X - C r) ^ 2`. -/
@[simp]
theorem charpoly_algebraMap (r : R) :
    charpoly (algebraMap R (QuadraticAlgebra R a b) r) = (X - C r) ^ 2 := by
  rw [charpoly_def, trace_algebraMap, norm_algebraMap, map_mul, map_ofNat, map_pow]
  ring

/-- The characteristic polynomial commutes with coefficient ring homomorphisms `mapRingHom f`. -/
@[simp]
theorem charpoly_mapRingHom {S : Type*} [CommRing S] (f : R →+* S) (a b : R)
    (z : QuadraticAlgebra R a b) :
    charpoly (mapRingHom f a b z) = (charpoly z).map f := by
  simp [charpoly_def]

/-- The polynomial discriminant of `charpoly z` equals `z.im ^ 2 * discr a b`. -/
theorem discr_charpoly (z : QuadraticAlgebra R a b) :
    (charpoly z).discr = z.im ^ 2 * discr a b := by
  nontriviality R
  rw [discr_of_degree_eq_two (degree_charpoly z), coeff_charpoly_one, coeff_charpoly_two,
    coeff_charpoly_zero, im_sq_mul_discr]
  ring

/-- Over `QuadraticAlgebra R a b`, `charpoly z` factors as `(X - C z) * (X - C (star z))`. -/
theorem map_algebraMap_charpoly (z : QuadraticAlgebra R a b) :
    (charpoly z).map (algebraMap R (QuadraticAlgebra R a b)) = (X - C z) * (X - C (star z)) := by
  simp only [charpoly_def, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, algebraMap_trace_eq_add_star,
    algebraMap_norm_eq_mul_star, map_add, map_mul]
  ring

/-- Cayley-Hamilton for `QuadraticAlgebra.charpoly`: every element `z` is a root of `charpoly z`. -/
@[simp]
theorem aeval_self_charpoly (z : QuadraticAlgebra R a b) : aeval z (charpoly z) = 0 := by
  rw [charpoly_def]
  simpa [← Algebra.smul_def] using sq_sub_trace_smul_add_norm_eq_zero z

/-- The conjugate `star z` is also a root of `charpoly z`. -/
theorem aeval_star_charpoly (z : QuadraticAlgebra R a b) : aeval (star z) (charpoly z) = 0 := by
  rw [← charpoly_star, aeval_self_charpoly]

/-- `charpoly z` agrees with the matrix characteristic polynomial of left multiplication by `z` in
the standard basis `{1, ω}`. -/
theorem charpoly_leftMulMatrix (z : QuadraticAlgebra R a b) :
    (Algebra.leftMulMatrix (basis a b) z).charpoly = charpoly z := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Algebra.leftMulMatrix_quadraticAlgebra]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq, zero_sub, neg_mul_neg, charpoly_def, trace_def,
    norm_def, map_add, map_sub, map_mul, map_ofNat]
  ring

/-- `charpoly z` agrees with the linear-map characteristic polynomial
`(LinearMap.mulLeft R z).charpoly`. -/
theorem charpoly_mulLeft (z : QuadraticAlgebra R a b) :
    (LinearMap.mulLeft R z).charpoly = charpoly z := by
  rw [← LinearMap.charpoly_toMatrix _ (basis a b), Algebra.toMatrix_lmul_eq, charpoly_leftMulMatrix]

/-- Every element of `QuadraticAlgebra R a b` is integral over `R`, witnessed by `charpoly z`. -/
theorem isIntegral_self (z : QuadraticAlgebra R a b) : IsIntegral R z :=
  ⟨charpoly z, monic_charpoly z, aeval_self_charpoly z⟩

end Charpoly

section Minpoly

variable {R : Type*} [CommRing R] {a b : R}

private lemma mem_range_algebraMap_iff {z : QuadraticAlgebra R a b} :
    z ∈ (algebraMap R (QuadraticAlgebra R a b)).range ↔ z.im = 0 :=
  ⟨fun ⟨r, hr⟩ ↦ hr ▸ algebraMap_im r, fun hz ↦ ⟨z.re, QuadraticAlgebra.ext rfl hz.symm⟩⟩

/-- Over any commutative ring `R`, the minimal polynomial of a scalar `algebraMap R _ r` in
`QuadraticAlgebra R a b` is `X - C r`. -/
@[simp]
theorem minpoly_algebraMap (r : R) :
    minpoly R (algebraMap R (QuadraticAlgebra R a b) r) = X - C r :=
  minpoly.eq_X_sub_C_of_algebraMap_inj r algebraMap_injective

/-- Over any commutative ring `R`, if `z.im` is regular in `R`, then `minpoly R z = charpoly z`. -/
theorem minpoly_eq_charpoly_of_isRegular_im {z : QuadraticAlgebra R a b} (hz : IsRegular z.im) :
    minpoly R z = charpoly z := by
  nontriviality R
  refine (minpoly.unique' R z (monic_charpoly z) (aeval_self_charpoly z) fun q hq ↦ ?_).symm
  rw [degree_charpoly] at hq
  rw [or_iff_not_imp_right]
  intro hqz
  have hqz0 := not_not.mp hqz
  rw [eq_C_add_C_mul_X_of_degree_lt_two hq] at hqz0 ⊢
  have hc1 : q.coeff 1 = 0 := hz.right (by simpa using congrArg im hqz0)
  have hc0 : q.coeff 0 = 0 := by simpa [hc1] using congrArg re hqz0
  simp [hc0, hc1]

/-- Over any commutative ring `R`, conjugation preserves the minimal polynomial. -/
@[simp]
theorem minpoly_star (z : QuadraticAlgebra R a b) : minpoly R (star z) = minpoly R z :=
  minpoly.algEquiv_eq starAlgEquiv z

/-- Over a nontrivial commutative ring `R`, `(minpoly R z).natDegree = 1` iff `z.im = 0`. -/
theorem minpoly_natDegree_eq_one_iff [Nontrivial R] {z : QuadraticAlgebra R a b} :
    (minpoly R z).natDegree = 1 ↔ z.im = 0 := by
  rw [minpoly.natDegree_eq_one_iff, mem_range_algebraMap_iff]

section Domain

variable [IsDomain R]

/-- Over an integral domain `R` (in particular, over a field), every element `z` with `z.im ≠ 0`
has minimal polynomial equal to `charpoly z`. -/
theorem minpoly_eq_charpoly_of_im_ne_zero {z : QuadraticAlgebra R a b} (hz : z.im ≠ 0) :
    minpoly R z = charpoly z :=
  minpoly_eq_charpoly_of_isRegular_im (IsRegular.of_ne_zero hz)

/-- Over an integral domain `R` (in particular, over a field), `minpoly R z = charpoly z` iff
`z.im ≠ 0`. -/
theorem minpoly_eq_charpoly_iff {z : QuadraticAlgebra R a b} :
    minpoly R z = charpoly z ↔ z.im ≠ 0 := by
  refine ⟨fun h hz ↦ ?_, minpoly_eq_charpoly_of_im_ne_zero⟩
  have hdeg1 : (minpoly R z).natDegree = 1 := minpoly_natDegree_eq_one_iff.mpr hz
  rw [h, natDegree_charpoly] at hdeg1
  exact absurd hdeg1 (by decide)

/-- Over an integral domain `R` (in particular, over a field), `(minpoly R z).natDegree = 2` iff
`z.im ≠ 0`. -/
theorem minpoly_natDegree_eq_two_iff {z : QuadraticAlgebra R a b} :
    (minpoly R z).natDegree = 2 ↔ z.im ≠ 0 := by
  refine ⟨fun h hz ↦ ?_, fun hz ↦ by rw [minpoly_eq_charpoly_of_im_ne_zero hz, natDegree_charpoly]⟩
  have h1 := minpoly_natDegree_eq_one_iff.mpr hz
  omega

/-- Over an integral domain `R` (in particular, over a field), `minpoly R z` divides
`charpoly z`. -/
theorem minpoly_dvd_charpoly (z : QuadraticAlgebra R a b) : minpoly R z ∣ charpoly z := by
  by_cases hz : z.im = 0
  · have hzeq : z = algebraMap R (QuadraticAlgebra R a b) z.re := QuadraticAlgebra.ext rfl hz
    rw [hzeq, minpoly_algebraMap, charpoly_algebraMap, sq]
    exact dvd_mul_right _ _
  · rw [minpoly_eq_charpoly_of_im_ne_zero hz]

end Domain

end Minpoly

/-! ### 4. Functoriality under ring and algebra maps -/

section MapRingEquiv

section CommSemiring

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- The ring isomorphism `QuadraticAlgebra R a b ≃+* QuadraticAlgebra S (e a) (e b)` induced
coordinatewise by a ring isomorphism `e : R ≃+* S`, sending `ω` to `ω`. -/
def mapRingEquiv (e : R ≃+* S) (a b : R) :
    QuadraticAlgebra R a b ≃+* QuadraticAlgebra S (e a) (e b) where
  toFun z := ⟨e z.re, e z.im⟩
  invFun z := ⟨e.symm z.re, e.symm z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' := (mapRingHom (e : R →+* S) a b).map_mul
  map_add' := (mapRingHom (e : R →+* S) a b).map_add

/-- Explicit coordinate formula for `QuadraticAlgebra.mapRingEquiv`. -/
theorem mapRingEquiv_def (e : R ≃+* S) (a b : R) (z : QuadraticAlgebra R a b) :
    mapRingEquiv e a b z = ⟨e z.re, e z.im⟩ := rfl

/-- Real coordinate of `QuadraticAlgebra.mapRingEquiv e a b z`. -/
@[simp, grind =]
theorem re_mapRingEquiv (e : R ≃+* S) (a b : R) (z : QuadraticAlgebra R a b) :
    (mapRingEquiv e a b z).re = e z.re := rfl

/-- Imaginary coordinate of `QuadraticAlgebra.mapRingEquiv e a b z`. -/
@[simp, grind =]
theorem im_mapRingEquiv (e : R ≃+* S) (a b : R) (z : QuadraticAlgebra R a b) :
    (mapRingEquiv e a b z).im = e z.im := rfl

/-- `QuadraticAlgebra.mapRingEquiv` sends the canonical generator `ω` to `ω`. -/
@[simp]
theorem mapRingEquiv_omega (e : R ≃+* S) (a b : R) :
    mapRingEquiv e a b ω = ω := by ext <;> simp

/-- Real coordinate of `(QuadraticAlgebra.mapRingEquiv e a b).symm z`. -/
@[simp, grind =]
theorem re_mapRingEquiv_symm (e : R ≃+* S) (a b : R) (z : QuadraticAlgebra S (e a) (e b)) :
    ((mapRingEquiv e a b).symm z).re = e.symm z.re := rfl

/-- Imaginary coordinate of `(QuadraticAlgebra.mapRingEquiv e a b).symm z`. -/
@[simp, grind =]
theorem im_mapRingEquiv_symm (e : R ≃+* S) (a b : R) (z : QuadraticAlgebra S (e a) (e b)) :
    ((mapRingEquiv e a b).symm z).im = e.symm z.im := rfl

/-- The inverse of `QuadraticAlgebra.mapRingEquiv` sends `ω` to `ω`. -/
@[simp]
theorem mapRingEquiv_symm_omega (e : R ≃+* S) (a b : R) :
    (mapRingEquiv e a b).symm ω = ω := by ext <;> simp

/-- `QuadraticAlgebra.mapRingEquiv` sends the identity ring equivalence to the identity. -/
@[simp]
theorem mapRingEquiv_refl (a b : R) :
    mapRingEquiv (RingEquiv.refl R) a b = RingEquiv.refl (QuadraticAlgebra R a b) := by
  ext z <;> rfl

/-- `mapRingEquiv` respects composition of ring equivalences. -/
theorem mapRingEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) (a b : R) :
    (mapRingEquiv e₁ a b).trans (mapRingEquiv e₂ (e₁ a) (e₁ b)) =
      mapRingEquiv (e₁.trans e₂) a b := by
  ext z <;> rfl

end CommSemiring

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `QuadraticAlgebra.mapRingEquiv` intertwines the quadratic norm with `e`. -/
@[simp]
theorem norm_mapRingEquiv (e : R ≃+* S) (a b : R) (z : QuadraticAlgebra R a b) :
    norm (mapRingEquiv e a b z) = e (norm z) := norm_mapRingHom (e : R →+* S) a b z

/-- `QuadraticAlgebra.mapRingEquiv` intertwines the quadratic trace with `e`. -/
@[simp]
theorem trace_mapRingEquiv (e : R ≃+* S) (a b : R) (z : QuadraticAlgebra R a b) :
    trace (mapRingEquiv e a b z) = e (trace z) := trace_mapRingHom (e : R →+* S) a b z

/-- `QuadraticAlgebra.mapRingEquiv` commutes with quadratic conjugation `star`. -/
@[simp]
theorem mapRingEquiv_star (e : R ≃+* S) (a b : R) (z : QuadraticAlgebra R a b) :
    mapRingEquiv e a b (star z) = star (mapRingEquiv e a b z) := mapRingHom_star (e : R →+* S) a b z

/-- `QuadraticAlgebra.mapRingEquiv` intertwines `charpoly` with polynomial coefficient mapping. -/
@[simp]
theorem charpoly_mapRingEquiv (e : R ≃+* S) (a b : R) (z : QuadraticAlgebra R a b) :
    charpoly (mapRingEquiv e a b z) = (charpoly z).map (e : R →+* S) :=
  charpoly_mapRingHom (e : R →+* S) a b z

end CommRing

end MapRingEquiv

section MapAlg

variable {R A B C : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [CommSemiring C]
variable [Algebra R A] [Algebra R B] [Algebra R C]

/-- The `R`-algebra homomorphism `QuadraticAlgebra A a b →ₐ[R] QuadraticAlgebra B (f a) (f b)`
induced coordinatewise by an `R`-algebra homomorphism `f : A →ₐ[R] B`, sending `ω` to `ω`. -/
def mapAlgHom (f : A →ₐ[R] B) (a b : A) :
    QuadraticAlgebra A a b →ₐ[R] QuadraticAlgebra B (f a) (f b) where
  __ := mapRingHom (f : A →+* B) a b
  commutes' r := QuadraticAlgebra.ext (f.commutes r) (map_zero f)

/-- Explicit coordinate formula for `QuadraticAlgebra.mapAlgHom`. -/
theorem mapAlgHom_def (f : A →ₐ[R] B) (a b : A) (z : QuadraticAlgebra A a b) :
    mapAlgHom f a b z = ⟨f z.re, f z.im⟩ := rfl

/-- Real coordinate of `QuadraticAlgebra.mapAlgHom f a b z`. -/
@[simp, grind =]
theorem re_mapAlgHom (f : A →ₐ[R] B) (a b : A) (z : QuadraticAlgebra A a b) :
    (mapAlgHom f a b z).re = f z.re := rfl

/-- Imaginary coordinate of `QuadraticAlgebra.mapAlgHom f a b z`. -/
@[simp, grind =]
theorem im_mapAlgHom (f : A →ₐ[R] B) (a b : A) (z : QuadraticAlgebra A a b) :
    (mapAlgHom f a b z).im = f z.im := rfl

/-- `QuadraticAlgebra.mapAlgHom` sends the canonical generator `ω` to `ω`. -/
@[simp]
theorem mapAlgHom_omega (f : A →ₐ[R] B) (a b : A) :
    mapAlgHom f a b ω = ω := by ext <;> simp

/-- `QuadraticAlgebra.mapAlgHom` sends the identity `R`-algebra homomorphism to the identity. -/
@[simp]
theorem mapAlgHom_id (a b : A) :
    mapAlgHom (AlgHom.id R A) a b = AlgHom.id R (QuadraticAlgebra A a b) := by ext z <;> rfl

/-- `mapAlgHom` respects composition of `R`-algebra homomorphisms. -/
theorem mapAlgHom_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) (a b : A) :
    (mapAlgHom g (f a) (f b)).comp (mapAlgHom f a b) = mapAlgHom (g.comp f) a b := by
  ext z <;> rfl

/-- `mapAlgHom f a b` is injective iff `f` is injective. -/
theorem mapAlgHom_injective_iff (f : A →ₐ[R] B) (a b : A) :
    Function.Injective (mapAlgHom f a b) ↔ Function.Injective f := by
  refine ⟨fun h x y hxy ↦ ?_, fun hf ↦ mapRingHom_injective (f : A →+* B) a b hf⟩
  exact congrArg re (h (a₁ := ⟨x, 0⟩) (a₂ := ⟨y, 0⟩) (QuadraticAlgebra.ext hxy rfl))

/-- `mapAlgHom f a b` is surjective iff `f` is surjective. -/
theorem mapAlgHom_surjective_iff (f : A →ₐ[R] B) (a b : A) :
    Function.Surjective (mapAlgHom f a b) ↔ Function.Surjective f := by
  refine ⟨fun h y ↦ ?_, fun hf ↦ mapRingHom_surjective (f : A →+* B) a b hf⟩
  obtain ⟨z, hz⟩ := h ⟨y, 0⟩
  exact ⟨z.re, by simpa using congrArg re hz⟩

/-- Applying `mapAlgHom` to `Algebra.ofId R A` recovers Mathlib's `QuadraticAlgebra.baseChange`. -/
theorem mapAlgHom_ofId (a b : R) :
    mapAlgHom (Algebra.ofId R A) a b = baseChange A a b := by ext z <;> rfl

/-- The `R`-algebra isomorphism `QuadraticAlgebra A a b ≃ₐ[R] QuadraticAlgebra B (e a) (e b)`
induced coordinatewise by an `R`-algebra isomorphism `e : A ≃ₐ[R] B`, sending `ω` to `ω`. -/
def mapAlgEquiv (e : A ≃ₐ[R] B) (a b : A) :
    QuadraticAlgebra A a b ≃ₐ[R] QuadraticAlgebra B (e a) (e b) where
  __ := mapRingEquiv (e : A ≃+* B) a b
  map_smul' r z := QuadraticAlgebra.ext (map_smul e r z.re) (map_smul e r z.im)

/-- Explicit coordinate formula for `QuadraticAlgebra.mapAlgEquiv`. -/
theorem mapAlgEquiv_def (e : A ≃ₐ[R] B) (a b : A) (z : QuadraticAlgebra A a b) :
    mapAlgEquiv e a b z = ⟨e z.re, e z.im⟩ := rfl

/-- Real coordinate of `QuadraticAlgebra.mapAlgEquiv e a b z`. -/
@[simp, grind =]
theorem re_mapAlgEquiv (e : A ≃ₐ[R] B) (a b : A) (z : QuadraticAlgebra A a b) :
    (mapAlgEquiv e a b z).re = e z.re := rfl

/-- Imaginary coordinate of `QuadraticAlgebra.mapAlgEquiv e a b z`. -/
@[simp, grind =]
theorem im_mapAlgEquiv (e : A ≃ₐ[R] B) (a b : A) (z : QuadraticAlgebra A a b) :
    (mapAlgEquiv e a b z).im = e z.im := rfl

/-- `QuadraticAlgebra.mapAlgEquiv` sends the canonical generator `ω` to `ω`. -/
@[simp]
theorem mapAlgEquiv_omega (e : A ≃ₐ[R] B) (a b : A) :
    mapAlgEquiv e a b ω = ω := by ext <;> simp

/-- Real coordinate of `(QuadraticAlgebra.mapAlgEquiv e a b).symm z`. -/
@[simp, grind =]
theorem re_mapAlgEquiv_symm (e : A ≃ₐ[R] B) (a b : A) (z : QuadraticAlgebra B (e a) (e b)) :
    ((mapAlgEquiv e a b).symm z).re = e.symm z.re := rfl

/-- Imaginary coordinate of `(QuadraticAlgebra.mapAlgEquiv e a b).symm z`. -/
@[simp, grind =]
theorem im_mapAlgEquiv_symm (e : A ≃ₐ[R] B) (a b : A) (z : QuadraticAlgebra B (e a) (e b)) :
    ((mapAlgEquiv e a b).symm z).im = e.symm z.im := rfl

/-- The inverse of `QuadraticAlgebra.mapAlgEquiv` sends `ω` to `ω`. -/
@[simp]
theorem mapAlgEquiv_symm_omega (e : A ≃ₐ[R] B) (a b : A) :
    (mapAlgEquiv e a b).symm ω = ω := by ext <;> simp

/-- `QuadraticAlgebra.mapAlgEquiv` sends the identity `R`-algebra equivalence to the identity. -/
@[simp]
theorem mapAlgEquiv_refl (a b : A) :
    mapAlgEquiv (AlgEquiv.refl : A ≃ₐ[R] A) a b = AlgEquiv.refl := by ext z <;> rfl

/-- `mapAlgEquiv` respects composition of `R`-algebra equivalences. -/
theorem mapAlgEquiv_trans (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) (a b : A) :
    (mapAlgEquiv e₁ a b).trans (mapAlgEquiv e₂ (e₁ a) (e₁ b)) =
      mapAlgEquiv (e₁.trans e₂) a b := by
  ext z <;> rfl

end MapAlg

/-! ### 5. Classification of `R`-derivations and discriminant annihilation -/

section Derivations

variable {R : Type*} [CommRing R] {a b : R} {M : Type*} [AddCommGroup M] [Module R M]
  [Module (QuadraticAlgebra R a b) M]

private theorem omega_sub_star_omega_eq (a b : R) :
    (ω : QuadraticAlgebra R a b) - star ω =
      2 * ω - algebraMap R (QuadraticAlgebra R a b) b := by
  ext
  · simp
  · simp; ring

/-- For every `R`-derivation `D` out of `QuadraticAlgebra R a b`, the different `ω - star ω`
annihilates `D ω`. -/
theorem different_smul_derivation_omega (D : Derivation R (QuadraticAlgebra R a b) M) :
    ((ω : QuadraticAlgebra R a b) - star ω) • D ω = 0 := by
  have h := D.map_aeval (defPoly a b) ω
  rw [aeval_omega_defPoly, map_zero, derivative_defPoly, map_sub, map_mul, map_ofNat, aeval_X,
    aeval_C, ← omega_sub_star_omega_eq] at h
  exact h.symm

/-- Every `R`-derivation `D` out of `QuadraticAlgebra R a b` satisfies `D z = z.im • D ω`. -/
theorem derivation_apply_eq_im_smul (D : Derivation R (QuadraticAlgebra R a b) M)
    (z : QuadraticAlgebra R a b) : D z = z.im • D ω := by
  conv_lhs => rw [← re_smul_add_im_smul z]
  rw [map_add, Derivation.map_smul, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero,
    zero_add]

section ScalarTower

variable [IsScalarTower R (QuadraticAlgebra R a b) M]

variable (a b M) in
/-- Evaluation at `ω` gives an `R`-linear isomorphism between
`Derivation R (QuadraticAlgebra R a b) M` and the annihilator of `ω - star ω` in `M`,
with inverse `m ↦ (z ↦ z.im • m.1)`. -/
def derivationLinearEquiv :
    Derivation R (QuadraticAlgebra R a b) M ≃ₗ[R]
      LinearMap.ker (LinearMap.lsmul (QuadraticAlgebra R a b) M (ω - star ω)) where
  toFun D := ⟨D ω, by
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply]; exact different_smul_derivation_omega D⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun m :=
    { toLinearMap :=
        { toFun z := z.im • m.val
          map_add' x y := add_smul x.im y.im m.val
          map_smul' r z := mul_smul r z.im m.val }
      map_one_eq_zero' := by simp
      leibniz' x y := by
        let m₀ : M := m.val
        let ω₀ : QuadraticAlgebra R a b := ω
        have hm : (ω₀ - star ω₀) • m₀ = 0 := by
          simpa only [m₀, ω₀, LinearMap.mem_ker, LinearMap.lsmul_apply] using m.property
        have h2ω : (2 * ω₀) • m₀ = b • m₀ := by
          change (2 * (ω : QuadraticAlgebra R a b)) • m₀ = b • m₀
          rw [omega_sub_star_omega_eq, sub_smul, algebraMap_smul, sub_eq_zero] at hm
          exact hm
        have hx : x • (y.im • m₀) = (x.re * y.im) • m₀ + (x.im * y.im) • (ω₀ • m₀) := by
          conv_lhs => rw [← re_smul_add_im_smul x]
          change (x.re • (1 : QuadraticAlgebra R a b) + x.im • ω₀) • (y.im • m₀) = _
          rw [add_smul, smul_assoc, one_smul, smul_assoc, smul_comm x.re y.im m₀, ← mul_smul,
            mul_comm y.im x.re, smul_comm ω₀ y.im m₀, ← mul_smul]
        have hy : y • (x.im • m₀) = (y.re * x.im) • m₀ + (y.im * x.im) • (ω₀ • m₀) := by
          conv_lhs => rw [← re_smul_add_im_smul y]
          change (y.re • (1 : QuadraticAlgebra R a b) + y.im • ω₀) • (x.im • m₀) = _
          rw [add_smul, smul_assoc, one_smul, smul_assoc, smul_comm y.re x.im m₀, ← mul_smul,
            mul_comm x.im y.re, smul_comm ω₀ x.im m₀, ← mul_smul]
        change (x * y).im • m₀ = x • (y.im • m₀) + y • (x.im • m₀)
        rw [hx, hy, mul_comm y.im x.im]
        calc
          (x * y).im • m₀
              = (x.re * y.im + x.im * y.re) • m₀ + (x.im * y.im) • (b • m₀) := by
                rw [im_mul, add_smul, mul_comm b x.im, mul_assoc x.im b y.im, mul_comm b y.im,
                  ← mul_assoc, mul_smul]
          _ = (x.re * y.im + x.im * y.re) • m₀ + (x.im * y.im) • ((2 * ω₀) • m₀) := by rw [h2ω]
          _ = ((x.re * y.im) • m₀ + (x.im * y.im) • (ω₀ • m₀)) +
                ((y.re * x.im) • m₀ + (x.im * y.im) • (ω₀ • m₀)) := by
                rw [two_mul, add_smul ω₀ ω₀ m₀, smul_add, add_smul, mul_comm y.re x.im]; abel }
  left_inv D := Derivation.ext fun z ↦ (derivation_apply_eq_im_smul D z).symm
  right_inv m := Subtype.ext (one_smul R m.val)

/-- Explicit subtype formula for `QuadraticAlgebra.derivationLinearEquiv`. -/
theorem derivationLinearEquiv_def (D : Derivation R (QuadraticAlgebra R a b) M) :
    derivationLinearEquiv a b M D =
      ⟨D ω, by
        rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
        exact different_smul_derivation_omega D⟩ :=
  rfl

/-- The underlying module value of `derivationLinearEquiv a b M D` is `D ω`. -/
@[simp, grind =]
theorem coe_derivationLinearEquiv_apply (D : Derivation R (QuadraticAlgebra R a b) M) :
    (derivationLinearEquiv a b M D : M) = D ω := rfl

/-- Evaluation of the inverse derivation `(derivationLinearEquiv a b M).symm m` at `z` is
`z.im • m.1`. -/
@[simp, grind =]
theorem derivationLinearEquiv_symm_apply_apply
    (m : LinearMap.ker (LinearMap.lsmul (QuadraticAlgebra R a b) M (ω - star ω)))
    (z : QuadraticAlgebra R a b) :
    (derivationLinearEquiv a b M).symm m z = z.im • m.val := rfl

/-- Universal discriminant annihilation: `discr a b • D z = 0` for every `R`-derivation `D`. -/
theorem discr_smul_derivation_apply (D : Derivation R (QuadraticAlgebra R a b) M)
    (z : QuadraticAlgebra R a b) : discr a b • D z = 0 := by
  have hω : discr a b • D ω = 0 := by
    rw [← algebraMap_smul (QuadraticAlgebra R a b), algebraMap_discr, sq, mul_smul,
      different_smul_derivation_omega, smul_zero]
  rw [derivation_apply_eq_im_smul, smul_comm, hω, smul_zero]

/-- If `discr a b` acts without nonzero torsion on `M`, then every `R`-derivation vanishes. -/
theorem derivation_eq_zero_of_smul_eq_zero (hreg : ∀ m : M, discr a b • m = 0 → m = 0)
    (D : Derivation R (QuadraticAlgebra R a b) M) : D = 0 :=
  Derivation.ext fun z ↦ hreg (D z) (discr_smul_derivation_apply D z)

/-- Whenever `IsUnit (discr a b)`, `Derivation R (QuadraticAlgebra R a b) M` is a subsingleton. -/
theorem subsingleton_derivation_of_isUnit_discr (hu : IsUnit (discr a b)) :
    Subsingleton (Derivation R (QuadraticAlgebra R a b) M) := by
  have hzero : ∀ D : Derivation R (QuadraticAlgebra R a b) M, D = 0 := by
    refine derivation_eq_zero_of_smul_eq_zero fun m hm ↦ ?_
    obtain ⟨u, hu'⟩ := hu
    rw [← hu'] at hm
    simpa only [Units.smul_def, smul_smul, Units.inv_mul, one_smul, smul_zero] using
      congr_arg ((u⁻¹ : Rˣ) • ·) hm
  exact Subsingleton.intro fun D₁ D₂ ↦ (hzero D₁).trans (hzero D₂).symm

/-- Whenever `QuadraticAlgebra R a b` is étale over `R`, every `R`-derivation vanishes. -/
theorem subsingleton_derivation_of_etale [Algebra.Etale R (QuadraticAlgebra R a b)] :
    Subsingleton (Derivation R (QuadraticAlgebra R a b) M) :=
  subsingleton_derivation_of_isUnit_discr (etale_iff_isUnit_discr.mp inferInstance)

end ScalarTower

end Derivations

/-! ### 6. Concrete non-vacuity and arithmetic derivation witnesses -/

section Witnesses

/-- The canonical nonzero `ℤ`-derivation `x + y ω ↦ y • ω` on `QuadraticAlgebra ℤ 0 0`. -/
def dualIntDerivation :
    Derivation ℤ (QuadraticAlgebra ℤ 0 0) (QuadraticAlgebra ℤ 0 0) :=
  (derivationLinearEquiv (0 : ℤ) (0 : ℤ) (QuadraticAlgebra ℤ 0 0)).symm
    ⟨ω, by rw [LinearMap.mem_ker, LinearMap.lsmul_apply]; ext <;> simp⟩

/-- Evaluation of `dualIntDerivation` at `z` equals `z.im • ω`. -/
@[simp, grind =]
theorem dualIntDerivation_apply (z : QuadraticAlgebra ℤ 0 0) :
    dualIntDerivation z = z.im • ω := rfl

/-- `dualIntDerivation` on `QuadraticAlgebra ℤ 0 0` is nonzero. -/
theorem dualIntDerivation_ne_zero : dualIntDerivation ≠ 0 := by
  intro h
  have hω : (dualIntDerivation ω).im = (0 : QuadraticAlgebra ℤ 0 0).im :=
    congr_arg im (Derivation.congr_fun h ω)
  simp at hω

/-- Contrast on `QuadraticAlgebra ℤ (-1) 0`: not étale over `ℤ`, yet every `ℤ`-derivation vanishes.
-/
theorem not_etale_and_subsingleton_derivation_gaussianInt :
    ¬ Algebra.Etale ℤ (QuadraticAlgebra ℤ (-1) 0) ∧
      Subsingleton (Derivation ℤ (QuadraticAlgebra ℤ (-1) 0) (QuadraticAlgebra ℤ (-1) 0)) := by
  refine ⟨by rw [etale_iff_isUnit_discr, discr_def, Int.isUnit_iff]; omega, ?_⟩
  have hzero :
      ∀ D : Derivation ℤ (QuadraticAlgebra ℤ (-1) 0) (QuadraticAlgebra ℤ (-1) 0), D = 0 := by
    refine derivation_eq_zero_of_smul_eq_zero fun m hm ↦ ?_
    have hd : discr (-1 : ℤ) (0 : ℤ) = -4 := by simp [discr_def]
    rw [hd] at hm
    have hre : (-4 : ℤ) * m.re = 0 := by simpa using congr_arg re hm
    have him : (-4 : ℤ) * m.im = 0 := by simpa using congr_arg im hm
    ext <;> simp <;> omega
  exact Subsingleton.intro fun D₁ D₂ ↦ (hzero D₁).trans (hzero D₂).symm

/-- Concrete witness over `ℤ`: in `QuadraticAlgebra ℤ (-1) 0`, `defPoly (-1) 0` has discriminant
`-4`, and `adjoinRootAlgEquiv (-1) 0` sends the coset of `X ^ 3 + C 2 * X + 1` to `⟨1, 1⟩`. -/
theorem adjoinRootAlgEquiv_int_witness :
    ∃ p : ℤ[X],
      (defPoly (-1 : ℤ) 0).discr = -4 ∧
      adjoinRootAlgEquiv (-1 : ℤ) 0 (AdjoinRoot.mk (defPoly (-1 : ℤ) 0) p) = ⟨1, 1⟩ := by
  refine ⟨X ^ 3 + C 2 * X + 1, by rw [discr_defPoly, discr_def]; norm_num, ?_⟩
  rw [adjoinRootAlgEquiv_mk]
  ext <;> simp [pow_succ, map_ofNat]

/-- Concrete witness over `ℤ`: in `QuadraticAlgebra ℤ 1 1` (`ℤ[(1 + √5)/2]`), `z = ⟨2, 3⟩` has
`minpoly ℤ z = charpoly z = X ^ 2 - C 7 * X + 1` of degree `2`. -/
theorem charpoly_minpoly_int_witness :
    ∃ z : QuadraticAlgebra ℤ 1 1,
      minpoly ℤ z = charpoly z ∧
      charpoly z = X ^ 2 - C 7 * X + 1 ∧
      (minpoly ℤ z).natDegree = 2 := by
  refine ⟨⟨2, 3⟩, minpoly_eq_charpoly_of_im_ne_zero (by decide), ?_,
    minpoly_natDegree_eq_two_iff.mpr (by decide)⟩
  rw [charpoly_def, trace_def, norm_def]
  ext n
  match n with
  | 0 | 1 | 2 => simp
  | n + 3 => simp [coeff_X_pow, show n + 3 ≠ 2 by omega]

/-- Positive and negative minimal-polynomial witnesses over `ℚ` in `QuadraticAlgebra ℚ 2 0`:
`⟨1, 1⟩` has minimal polynomial equal to `charpoly` of degree `2`, while `algebraMap ℚ _ 3` has
minimal polynomial of degree `1` distinct from `charpoly`. -/
theorem minpoly_rat_pos_neg_witness :
    (∃ z : QuadraticAlgebra ℚ 2 0,
      minpoly ℚ z = charpoly z ∧ (minpoly ℚ z).natDegree = 2) ∧
    (∃ z : QuadraticAlgebra ℚ 2 0,
      minpoly ℚ z ≠ charpoly z ∧ (minpoly ℚ z).natDegree = 1) := by
  refine ⟨⟨⟨1, 1⟩, minpoly_eq_charpoly_of_im_ne_zero (by norm_num),
    minpoly_natDegree_eq_two_iff.mpr (by norm_num)⟩,
    ⟨algebraMap ℚ (QuadraticAlgebra ℚ 2 0) 3, ?_, minpoly_natDegree_eq_one_iff.mpr rfl⟩⟩
  rw [ne_eq, minpoly_eq_charpoly_iff]
  simp

/-- Concrete nontrivial functoriality witness over `ℚ`: conjugation
`starAlgEquiv : QuadraticAlgebra ℚ 2 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 2 0` induces a nontrivial
`ℚ`-algebra equivalence between iterated quadratic algebras mapping `⟨ω, 1⟩` to `⟨-ω, 1⟩`. -/
theorem mapAlgEquiv_rat_witness :
    ∃ z : QuadraticAlgebra (QuadraticAlgebra ℚ 2 0) ω 0,
      (mapAlgEquiv (starAlgEquiv : QuadraticAlgebra ℚ 2 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 2 0) ω 0 z).re
        = -(ω : QuadraticAlgebra ℚ 2 0) ∧
      (mapAlgEquiv (starAlgEquiv : QuadraticAlgebra ℚ 2 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 2 0) ω 0 z).im
        = 1 := by
  refine ⟨⟨ω, 1⟩, ?_, by rw [im_mapAlgEquiv, map_one]⟩
  rw [re_mapAlgEquiv, starAlgEquiv_apply]
  ext <;> simp

end Witnesses

end QuadraticAlgebra
