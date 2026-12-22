module

public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.OreExtension.Degree

/-!
# Characteristic-Free PBW Basis and Positive-Characteristic Center of the First Weyl Algebra

This module develops the characteristic-free Ore-extension structure of the first Weyl algebra
`WeylAlgebra R Unit` over an arbitrary commutative ring `R`, and establishes the
positive-characteristic structure theorems over an integral domain `R` of prime characteristic `p`:

- **Ore-extension isomorphism** (`WeylAlgebra.oreExtensionAlgEquiv`): over any commutative ring `R`,
  `WeylAlgebra R Unit` is canonically isomorphic as an `R`-algebra to the differential-operator Ore
  extension `TauCeti.OreExtension (AlgHom.id R R[X]) (polyDerivSigma R)` over `R[X]`.
- **Characteristic-free PBW basis and domain property**: transferring the Ore monomial basis yields
  explicit PBW coefficient extraction `WeylAlgebra.pbwCoeff : WeylAlgebra R Unit → ℕ → ℕ → R`
  (satisfying `∑ p ∈ s, pbwCoeff w p.1 p.2 • (X R () ^ p.1 * D R () ^ p.2) = w`), extensionality
  `WeylAlgebra.pbwCoeff_ext`, the free `R`-basis `WeylAlgebra.pbwBasisUnit` indexed by `ℕ × ℕ`,
  and the characteristic-free domain theorem `WeylAlgebra.isDomain_unit` whenever `R` is an
  integral domain.
- **Exact commutation formulas for `pbwCoeff`**: multiplying on the left or right by `X` or `D`
  recovers the exact PBW coefficients, giving coefficient criteria for commuting with `X R ()`
  (`WeylAlgebra.commute_X_iff_pbwCoeff`) and `D R ()` (`WeylAlgebra.commute_D_iff_pbwCoeff`), and
  hence for membership in the center.
- **Positive-characteristic center, centralizer of `X`, and rank `p ^ 2`**: over an integral
  domain `R` of characteristic `p > 0`:
  1. `WeylAlgebra.mem_center_iff_pbwCoeff_charP`: $w \in Z(A_1(R))$ iff every nonzero PBW
     coefficient `pbwCoeff w i j` has `p ∣ i` and `p ∣ j`, equivalently
     `Subalgebra.center R (WeylAlgebra R Unit) = Algebra.adjoin R {X R () ^ p, D R () ^ p}`.
  2. `WeylAlgebra.centralizer_X_eq_adjoin_charP`: the centralizer of `X R ()` in
     `WeylAlgebra R Unit` equals `Algebra.adjoin R {X R (), D R () ^ p}` and is **not** finitely
     generated as a module over `Algebra.adjoin R {X R ()}`
     (`WeylAlgebra.not_finite_centralizer_X_over_adjoin_X`).
  3. `WeylAlgebra.centerBasisUnitCharP`: `WeylAlgebra R Unit` is a free module over its center
     `Subring.center (WeylAlgebra R Unit)` with explicit basis
     `{X R () ^ a * D R () ^ b | (a, b) : Fin p × Fin p}`, hence finitely generated of rank `p ^ 2`
     (`WeylAlgebra.finite_over_center_unit_charP`, `WeylAlgebra.finrank_over_center_unit_charP`).
- **Two-variable tensor decomposition and centralizer of `X 0` in `A_2(R)`**: over any commutative
  ring `R`, `WeylAlgebra.tensorUnitAlgEquivFin2` identifies
  `WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit ≃ₐ[R] WeylAlgebra R (Fin 2)`. Over an integral domain
  `R` of characteristic `p`, `WeylAlgebra.centralizer_X_fin2_eq_adjoin_charP` proves that the
  centralizer of `X R 0` in `WeylAlgebra R (Fin 2)` equals `R[X 0, D 0 ^ p, X 1, D 1]`, and over
  any nontrivial commutative ring `R` it is **noncommutative**
  (`WeylAlgebra.not_commute_centralizer_X_fin2`).

## Main declarations

- `WeylAlgebra.polyDerivSigma`, `WeylAlgebra.oreExtensionAlgEquiv`, `WeylAlgebra.isDomain_unit`:
  characteristic-free Ore-extension equivalence and domain theorem for `WeylAlgebra R Unit`.
- `WeylAlgebra.pbwCoeff`, `WeylAlgebra.pbwCoeff_ext`, `WeylAlgebra.pbwCoeff_X_pow_mul_D_pow`,
  `WeylAlgebra.pbwCoeff_X_mul`, `WeylAlgebra.pbwCoeff_mul_X`, `WeylAlgebra.pbwCoeff_D_mul`,
  `WeylAlgebra.pbwCoeff_mul_D`, `WeylAlgebra.pbwCoeffFinsupp`, `WeylAlgebra.pbwBasisUnit`:
  characteristic-free PBW coordinates and free `R`-basis of `WeylAlgebra R Unit`.
- `WeylAlgebra.commute_X_iff_pbwCoeff`, `WeylAlgebra.commute_D_iff_pbwCoeff`,
  `WeylAlgebra.mem_center_iff_pbwCoeff_charP`, `WeylAlgebra.center_eq_adjoin_charP`: exact
  characterization of the center $Z(A_1(R)) = R[X^p, D^p]$ in positive characteristic `p`.
- `WeylAlgebra.centralizer_X_eq_adjoin_charP`,
  `WeylAlgebra.not_finite_centralizer_X_over_adjoin_X`: characterization and non-finiteness of the
  centralizer $B_X = R[X, D^p]$ over $R[X]$.
- `WeylAlgebra.centerBasisUnitCharP`, `WeylAlgebra.finite_over_center_unit_charP`,
  `WeylAlgebra.finrank_over_center_unit_charP`: free basis of size `p ^ 2` for `WeylAlgebra R Unit`
  over `Subring.center (WeylAlgebra R Unit)`.
- `WeylAlgebra.tensorUnitAlgEquivFin2`, `WeylAlgebra.generators_mem_centralizer_X_fin2`,
  `WeylAlgebra.centralizer_X_fin2_eq_adjoin_charP`, `WeylAlgebra.not_commute_centralizer_X_fin2`:
  tensor-product decomposition $A_1(R) \otimes_R A_1(R) \simeq A_2(R)$, exact identification
  $C_{A_2(R)}(X_0) = R[X_0, D_0^p, X_1, D_1]$, and noncommutativity.

## References

* Thomas Bitoun, Justin Desrochers, *On centralizers in Azumaya domains*, arXiv:2201.04606
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace WeylAlgebra

/-! ### 1. Characteristic-free Ore extension equivalence for `WeylAlgebra R Unit` -/

section OreEquiv

variable (R : Type*) [CommRing R]

/-- Formal differentiation `Polynomial.derivative` packaged as a `TauCeti.SigmaDerivation` for the
identity endomorphism on `R[X]`. -/
noncomputable def polyDerivSigma : TauCeti.SigmaDerivation (AlgHom.id R R[X]) where
  toLinearMap := Polynomial.derivative
  leibniz' p q := by
    simp only [AlgHom.id_apply, Polynomial.derivative_mul]
    ring
  map_one' := Polynomial.derivative_one

/-- Evaluating `polyDerivSigma R` returns `Polynomial.derivative`. -/
@[simp, grind =]
theorem polyDerivSigma_apply (p : R[X]) :
    polyDerivSigma R p = Polynomial.derivative p :=
  rfl

/-- Canonical `R`-algebra homomorphism from `WeylAlgebra R Unit` to the differential-operator Ore
extension `R[X][D; d/dX]`. -/
noncomputable def toOreExtensionAlgHom :
    WeylAlgebra R Unit →ₐ[R] TauCeti.OreExtension (AlgHom.id R R[X]) (polyDerivSigma R) :=
  WeylAlgebra.lift R
    ⟨(fun _ ↦ TauCeti.OreExtension.C Polynomial.X, fun _ ↦ TauCeti.OreExtension.X), by
      refine isWeylPair_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ ?_, fun _ ↦ ?_⟩
      · exact (hij (Subsingleton.elim i j)).elim
      · rw [TauCeti.OreExtension.X_mul_C, AlgHom.id_apply, polyDerivSigma_apply,
          Polynomial.derivative_X, TauCeti.OreExtension.C_one]⟩

/-- Definitional expansion of `toOreExtensionAlgHom`. -/
theorem toOreExtensionAlgHom_def :
    toOreExtensionAlgHom R =
      WeylAlgebra.lift R
        ⟨(fun _ ↦ TauCeti.OreExtension.C Polynomial.X, fun _ ↦ TauCeti.OreExtension.X), by
          refine isWeylPair_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ ?_, fun _ ↦ ?_⟩
          · exact (hij (Subsingleton.elim i j)).elim
          · rw [TauCeti.OreExtension.X_mul_C, AlgHom.id_apply, polyDerivSigma_apply,
              Polynomial.derivative_X, TauCeti.OreExtension.C_one]⟩ :=
  rfl

/-- `toOreExtensionAlgHom R` sends `X R ()` to `C Polynomial.X`. -/
@[simp, grind =]
theorem toOreExtensionAlgHom_X :
    toOreExtensionAlgHom R (X R ()) = TauCeti.OreExtension.C Polynomial.X :=
  lift_X _ ()

/-- `toOreExtensionAlgHom R` sends `D R ()` to `OreExtension.X`. -/
@[simp, grind =]
theorem toOreExtensionAlgHom_D :
    toOreExtensionAlgHom R (D R ()) = TauCeti.OreExtension.X :=
  lift_D _ ()

/-- Canonical `R`-algebra homomorphism from `R[X]` into `WeylAlgebra R Unit` sending `Polynomial.X`
to `X R ()`. -/
noncomputable def ofPolynomialX : R[X] →ₐ[R] WeylAlgebra R Unit :=
  Polynomial.aeval (X R ())

/-- `ofPolynomialX R` sends `Polynomial.X` to `X R ()`. -/
@[simp, grind =]
theorem ofPolynomialX_X : ofPolynomialX R Polynomial.X = X R () :=
  Polynomial.aeval_X (X R ())

/-- Commutation relation `D * p(X) = p(X) * D + p'(X)` in `WeylAlgebra R Unit` for `p : R[X]`. -/
theorem D_mul_ofPolynomialX (p : R[X]) :
    D R () * ofPolynomialX R p =
      ofPolynomialX R p * D R () + ofPolynomialX R (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  | monomial n a =>
    rw [ofPolynomialX, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, smul_mul_assoc, D_mul_X_pow_self, smul_add, ← Nat.cast_smul_eq_nsmul R,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]

/-- Canonical `R`-algebra homomorphism from the Ore extension `R[X][D; d/dX]` back to
`WeylAlgebra R Unit`. -/
noncomputable def ofOreExtensionAlgHom :
    TauCeti.OreExtension (AlgHom.id R R[X]) (polyDerivSigma R) →ₐ[R] WeylAlgebra R Unit :=
  TauCeti.OreExtension.liftAlgHom (ofPolynomialX R) (D R ()) fun p ↦ by
    simpa only [AlgHom.id_apply, polyDerivSigma_apply] using D_mul_ofPolynomialX R p

/-- `ofOreExtensionAlgHom R` sends `OreExtension.C p` to `ofPolynomialX R p`. -/
@[simp, grind =]
theorem ofOreExtensionAlgHom_C (p : R[X]) :
    ofOreExtensionAlgHom R (TauCeti.OreExtension.C p) = ofPolynomialX R p :=
  TauCeti.OreExtension.liftAlgHom_C _ _ _ p

/-- `ofOreExtensionAlgHom R` sends `OreExtension.X` to `D R ()`. -/
@[simp, grind =]
theorem ofOreExtensionAlgHom_X :
    ofOreExtensionAlgHom R TauCeti.OreExtension.X = D R () :=
  TauCeti.OreExtension.liftAlgHom_X _ _ _

/-- Characteristic-free `R`-algebra isomorphism between the first Weyl algebra `WeylAlgebra R Unit`
and the Ore extension `R[X][D; d/dX]`. -/
noncomputable def oreExtensionAlgEquiv :
    WeylAlgebra R Unit ≃ₐ[R] TauCeti.OreExtension (AlgHom.id R R[X]) (polyDerivSigma R) :=
  AlgEquiv.ofAlgHom (toOreExtensionAlgHom R) (ofOreExtensionAlgHom R)
    (TauCeti.OreExtension.algHom_ext
      (fun p ↦ by
        have heq :
            ((toOreExtensionAlgHom R).comp (ofOreExtensionAlgHom R)).comp
              (TauCeti.OreExtension.CAlgHom (σ := AlgHom.id R R[X]) (δ := polyDerivSigma R)) =
            TauCeti.OreExtension.CAlgHom (σ := AlgHom.id R R[X]) (δ := polyDerivSigma R) :=
          Polynomial.algHom_ext <| by
            simp [AlgHom.comp_apply, TauCeti.OreExtension.CAlgHom_eq_C]
        simpa [AlgHom.comp_apply, TauCeti.OreExtension.CAlgHom_eq_C] using
          AlgHom.congr_fun heq p)
      (by simp [AlgHom.comp_apply]))
    (WeylAlgebra.algHom_ext
      (fun i ↦ by cases i; simp [AlgHom.comp_apply])
      (fun i ↦ by cases i; simp [AlgHom.comp_apply]))

/-- Forward direction of `oreExtensionAlgEquiv R` agrees with `toOreExtensionAlgHom R`. -/
@[simp, grind =]
theorem oreExtensionAlgEquiv_apply (w : WeylAlgebra R Unit) :
    oreExtensionAlgEquiv R w = toOreExtensionAlgHom R w := by
  rfl

/-- Inverse direction of `oreExtensionAlgEquiv R` agrees with `ofOreExtensionAlgHom R`. -/
@[simp, grind =]
theorem oreExtensionAlgEquiv_symm_apply
    (w : TauCeti.OreExtension (AlgHom.id R R[X]) (polyDerivSigma R)) :
    (oreExtensionAlgEquiv R).symm w = ofOreExtensionAlgHom R w := by
  rfl

/-- Over any integral domain `R` (of any characteristic), the first Weyl algebra
`WeylAlgebra R Unit` is a domain. -/
theorem isDomain_unit [IsDomain R] : IsDomain (WeylAlgebra R Unit) := by
  have hOre : IsDomain (TauCeti.OreExtension (AlgHom.id R R[X]) (polyDerivSigma R)) :=
    TauCeti.OreExtension.isDomain (k := R) (S := R[X]) (τ := AlgHom.id R R[X])
      (ε := polyDerivSigma R) Function.injective_id
  exact (oreExtensionAlgEquiv R).toRingEquiv.symm.isDomain_iff.mp hOre

end OreEquiv

/-! ### 2. Characteristic-free PBW coordinates and exact commutation formulas -/

section PBWUnit

variable {R : Type*} [CommRing R]

/-- The `(i, j)`-th PBW coefficient of `w : WeylAlgebra R Unit`, defined as the `X^i`-coefficient
of the `D^j`-coefficient of `oreExtensionAlgEquiv R w`. -/
noncomputable def pbwCoeff (w : WeylAlgebra R Unit) (i j : ℕ) : R :=
  (TauCeti.OreExtension.coeff (oreExtensionAlgEquiv R w) j).coeff i

/-- Definitional expansion of `pbwCoeff`. -/
theorem pbwCoeff_def (w : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff w i j = (TauCeti.OreExtension.coeff (oreExtensionAlgEquiv R w) j).coeff i :=
  rfl

/-- `pbwCoeff` is additive in `w`. -/
@[simp]
theorem pbwCoeff_add (u v : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (u + v) i j = pbwCoeff u i j + pbwCoeff v i j := by
  simp [pbwCoeff]

/-- `pbwCoeff` vanishes on `0`. -/
@[simp]
theorem pbwCoeff_zero (i j : ℕ) : pbwCoeff (0 : WeylAlgebra R Unit) i j = 0 := by
  simp [pbwCoeff]

/-- `pbwCoeff` commutes with scalar multiplication by `R`. -/
@[simp]
theorem pbwCoeff_smul (r : R) (w : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (r • w) i j = r * pbwCoeff w i j := by
  rw [pbwCoeff_def, map_smul, TauCeti.OreExtension.coeff_smul,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← pbwCoeff_def]

/-- `pbwCoeff` on negation. -/
@[simp]
theorem pbwCoeff_neg (w : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (-w) i j = -pbwCoeff w i j := by
  simp [pbwCoeff]

/-- `pbwCoeff` on subtraction. -/
@[simp]
theorem pbwCoeff_sub (u v : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (u - v) i j = pbwCoeff u i j - pbwCoeff v i j := by
  simp [pbwCoeff]

/-- `pbwCoeff` commutes with finite sums. -/
@[simp]
theorem pbwCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (∑ k ∈ s, f k) i j = ∑ k ∈ s, pbwCoeff (f k) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- PBW coefficient extensionality: two elements of `WeylAlgebra R Unit` are equal iff all their
`pbwCoeff` values agree. -/
theorem pbwCoeff_ext {u v : WeylAlgebra R Unit} (h : ∀ i j : ℕ, pbwCoeff u i j = pbwCoeff v i j) :
    u = v := by
  apply (oreExtensionAlgEquiv R).injective
  apply TauCeti.OreExtension.ext
  intro j
  apply AddMonoidAlgebra.ext
  ext i
  exact h i j

/-- Evaluating `oreExtensionAlgEquiv R` on a PBW monomial `X^i * D^j`. -/
theorem oreExtensionAlgEquiv_X_pow_mul_D_pow (i j : ℕ) :
    oreExtensionAlgEquiv R (X R () ^ i * D R () ^ j) =
      TauCeti.OreExtension.monomial j (Polynomial.X ^ i) := by
  have hCpow : (TauCeti.OreExtension.C (σ := AlgHom.id R R[X]) (δ := polyDerivSigma R)
      (Polynomial.X : R[X])) ^ i =
      TauCeti.OreExtension.C (Polynomial.X ^ i) := by
    rw [← TauCeti.OreExtension.CRingHom_eq_C, ← map_pow, TauCeti.OreExtension.CRingHom_eq_C]
  rw [map_mul, map_pow, map_pow, oreExtensionAlgEquiv_apply, oreExtensionAlgEquiv_apply,
    toOreExtensionAlgHom_X, toOreExtensionAlgHom_D, hCpow,
    TauCeti.OreExtension.C_mul_X_pow_eq_monomial]

/-- The PBW coefficients of a monomial `X^a * D^b` are Kronecker deltas. -/
@[simp]
theorem pbwCoeff_X_pow_mul_D_pow (a b i j : ℕ) :
    pbwCoeff (X R () ^ a * D R () ^ b) i j = if i = a ∧ j = b then 1 else 0 := by
  rw [pbwCoeff_def, oreExtensionAlgEquiv_X_pow_mul_D_pow, TauCeti.OreExtension.coeff_monomial]
  by_cases hjb : j = b
  · subst hjb
    simp only [↓reduceIte, Polynomial.coeff_X_pow, and_true]
  · have hne : b ≠ j := Ne.symm hjb
    simp [hjb, hne]

/-- The PBW coefficients of a scalar `algebraMap R (WeylAlgebra R Unit) r`. -/
@[simp]
theorem pbwCoeff_algebraMap (r : R) (i j : ℕ) :
    pbwCoeff (algebraMap R (WeylAlgebra R Unit) r) i j = if i = 0 ∧ j = 0 then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, pbwCoeff_smul]
  have h1 : (1 : WeylAlgebra R Unit) = X R () ^ 0 * D R () ^ 0 := by simp
  rw [h1, pbwCoeff_X_pow_mul_D_pow]
  split_ifs <;> simp

/-- Exact PBW coefficient formula for left multiplication by `X R ()`:
`(X * w)_{i, j} = w_{i - 1, j}` (and `0` for `i = 0`). -/
theorem pbwCoeff_X_mul (w : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (X R () * w) i j = if i = 0 then 0 else pbwCoeff w (i - 1) j := by
  rw [pbwCoeff_def, map_mul, oreExtensionAlgEquiv_apply, toOreExtensionAlgHom_X,
    TauCeti.OreExtension.coeff_C_mul]
  cases i with
  | zero => simp
  | succ k => simp [pbwCoeff_def]

/-- Exact PBW coefficient formula for right multiplication by `X R ()`:
`(w * X)_{i, j} = (X * w)_{i, j} + (j + 1) * w_{i, j + 1}`. -/
theorem pbwCoeff_mul_X (w : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (w * X R ()) i j =
      pbwCoeff (X R () * w) i j + ((j + 1 : ℕ) : R) * pbwCoeff w i (j + 1) := by
  let q := oreExtensionAlgEquiv R w
  have hw : w = (oreExtensionAlgEquiv R).symm q :=
    ((oreExtensionAlgEquiv R).symm_apply_apply w).symm
  have hmon : ∀ (n : ℕ) (f : R[X]),
      pbwCoeff ((oreExtensionAlgEquiv R).symm (TauCeti.OreExtension.monomial n f) * X R ()) i j =
        pbwCoeff (X R () * (oreExtensionAlgEquiv R).symm (TauCeti.OreExtension.monomial n f)) i j +
          ((j + 1 : ℕ) : R) *
            pbwCoeff ((oreExtensionAlgEquiv R).symm (TauCeti.OreExtension.monomial n f))
              i (j + 1) := by
    intro n f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, mul_add, pbwCoeff_add, ih₁, ih₂]
      ring
    | monomial m a =>
      have hterm : (oreExtensionAlgEquiv R).symm
          (TauCeti.OreExtension.monomial n (Polynomial.monomial m a)) =
          a • (X R () ^ m * D R () ^ n) := by
        apply (oreExtensionAlgEquiv R).injective
        rw [(oreExtensionAlgEquiv R).apply_symm_apply, map_smul,
          oreExtensionAlgEquiv_X_pow_mul_D_pow, TauCeti.OreExtension.smul_monomial,
          Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hterm, smul_mul_assoc, mul_smul_comm, pbwCoeff_smul, pbwCoeff_smul, pbwCoeff_smul]
      rw [mul_assoc, D_pow_mul_X_self, mul_add, ← mul_assoc, ← mul_assoc,
        (commute_X (k := R) () ()).pow_left m, mul_assoc (X R ()),
        mul_smul_comm, pbwCoeff_add, pbwCoeff_X_pow_mul_D_pow, ← Nat.cast_smul_eq_nsmul R,
        pbwCoeff_smul, pbwCoeff_X_pow_mul_D_pow]
      have hshift :
          (if i = m ∧ j = n - 1 then (1 : R) else 0) * (n : R) =
            ((j + 1 : ℕ) : R) * (if i = m ∧ j + 1 = n then 1 else 0) := by
        cases n with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]
          by_cases h : i = m ∧ j = k
          · obtain ⟨rfl, rfl⟩ := h
            simp
          · simp [h]
      calc
        a * (pbwCoeff (X R () * (X R () ^ m * D R () ^ n)) i j +
            (n : R) * (if i = m ∧ j = n - 1 then (1 : R) else 0))
          = a * pbwCoeff (X R () * (X R () ^ m * D R () ^ n)) i j +
              a * ((if i = m ∧ j = n - 1 then (1 : R) else 0) * (n : R)) := by ring
        _ = a * pbwCoeff (X R () * (X R () ^ m * D R () ^ n)) i j +
              a * (((j + 1 : ℕ) : R) * (if i = m ∧ j + 1 = n then 1 else 0)) := by rw [hshift]
        _ = a * pbwCoeff (X R () * (X R () ^ m * D R () ^ n)) i j +
              ((j + 1 : ℕ) : R) * (a * (if i = m ∧ j + 1 = n then 1 else 0)) := by ring
  suffices h : ∀ p : TauCeti.OreExtension (AlgHom.id R R[X]) (polyDerivSigma R),
      pbwCoeff ((oreExtensionAlgEquiv R).symm p * X R ()) i j =
        pbwCoeff (X R () * (oreExtensionAlgEquiv R).symm p) i j +
          ((j + 1 : ℕ) : R) * pbwCoeff ((oreExtensionAlgEquiv R).symm p) i (j + 1) by
    simpa only [← hw] using h q
  intro p
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add n f p _ _ ih =>
    simp only [map_add, add_mul, mul_add, pbwCoeff_add, hmon n f, ih]
    ring

/-- Exact PBW coefficient formula for right multiplication by `D R ()`:
`(w * D)_{i, j} = w_{i, j - 1}` (and `0` for `j = 0`). -/
theorem pbwCoeff_mul_D (w : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (w * D R ()) i j = if j = 0 then 0 else pbwCoeff w i (j - 1) := by
  let q := oreExtensionAlgEquiv R w
  have hw : w = (oreExtensionAlgEquiv R).symm q :=
    ((oreExtensionAlgEquiv R).symm_apply_apply w).symm
  have hmon : ∀ (n : ℕ) (f : R[X]),
      pbwCoeff ((oreExtensionAlgEquiv R).symm (TauCeti.OreExtension.monomial n f) * D R ()) i j =
        if j = 0 then 0
        else pbwCoeff ((oreExtensionAlgEquiv R).symm (TauCeti.OreExtension.monomial n f))
          i (j - 1) := by
    intro n f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, pbwCoeff_add, ih₁, ih₂]
      split_ifs <;> simp
    | monomial m a =>
      have hterm : (oreExtensionAlgEquiv R).symm
          (TauCeti.OreExtension.monomial n (Polynomial.monomial m a)) =
          a • (X R () ^ m * D R () ^ n) := by
        apply (oreExtensionAlgEquiv R).injective
        rw [(oreExtensionAlgEquiv R).apply_symm_apply, map_smul,
          oreExtensionAlgEquiv_X_pow_mul_D_pow, TauCeti.OreExtension.smul_monomial,
          Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hterm, smul_mul_assoc, mul_assoc, ← pow_succ, pbwCoeff_smul, pbwCoeff_smul,
        pbwCoeff_X_pow_mul_D_pow, pbwCoeff_X_pow_mul_D_pow]
      cases j with
      | zero => simp
      | succ k => simp
  suffices h : ∀ p : TauCeti.OreExtension (AlgHom.id R R[X]) (polyDerivSigma R),
      pbwCoeff ((oreExtensionAlgEquiv R).symm p * D R ()) i j =
        if j = 0 then 0 else pbwCoeff ((oreExtensionAlgEquiv R).symm p) i (j - 1) by
    simpa only [← hw] using h q
  intro p
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add n f p _ _ ih =>
    simp only [map_add, add_mul, pbwCoeff_add, hmon n f, ih]
    split_ifs <;> simp

/-- Exact PBW coefficient formula for left multiplication by `D R ()`:
`(D * w)_{i, j} = (w * D)_{i, j} + (i + 1) * w_{i + 1, j}`. -/
theorem pbwCoeff_D_mul (w : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (D R () * w) i j =
      pbwCoeff (w * D R ()) i j + ((i + 1 : ℕ) : R) * pbwCoeff w (i + 1) j := by
  rw [pbwCoeff_def, map_mul, oreExtensionAlgEquiv_apply, toOreExtensionAlgHom_D]
  cases j with
  | zero =>
    rw [TauCeti.OreExtension.coeff_X_mul_zero, polyDerivSigma_apply, Polynomial.coeff_derivative,
      pbwCoeff_mul_D]
    simp [pbwCoeff_def, mul_comm]
  | succ k =>
    rw [TauCeti.OreExtension.coeff_X_mul_succ, AlgHom.id_apply, polyDerivSigma_apply,
      Polynomial.coeff_add, Polynomial.coeff_derivative, pbwCoeff_mul_D]
    simp [pbwCoeff_def, mul_comm]

/-- `w` commutes with `X R ()` iff `(j + 1) * pbwCoeff w i (j + 1) = 0` for all `i, j`. -/
theorem commute_X_iff_pbwCoeff (w : WeylAlgebra R Unit) :
    Commute w (X R ()) ↔ ∀ i j : ℕ, ((j + 1 : ℕ) : R) * pbwCoeff w i (j + 1) = 0 := by
  constructor
  · intro h i j
    have hcoeff := congrArg (fun u ↦ pbwCoeff u i j) h.eq
    rw [pbwCoeff_mul_X] at hcoeff
    exact add_eq_left.mp hcoeff
  · intro h
    change w * X R () = X R () * w
    apply pbwCoeff_ext
    intro i j
    rw [pbwCoeff_mul_X, h i j, add_zero]

/-- `w` commutes with `D R ()` iff `(i + 1) * pbwCoeff w (i + 1) j = 0` for all `i, j`. -/
theorem commute_D_iff_pbwCoeff (w : WeylAlgebra R Unit) :
    Commute (D R ()) w ↔ ∀ i j : ℕ, ((i + 1 : ℕ) : R) * pbwCoeff w (i + 1) j = 0 := by
  constructor
  · intro h i j
    have hcoeff := congrArg (fun u ↦ pbwCoeff u i j) h.eq
    rw [pbwCoeff_D_mul] at hcoeff
    exact add_eq_left.mp hcoeff
  · intro h
    change D R () * w = w * D R ()
    apply pbwCoeff_ext
    intro i j
    rw [pbwCoeff_D_mul, h i j, add_zero]

/-- Finitely supported PBW coefficient map `pbwCoeffFinsupp w : (ℕ × ℕ) →₀ R`. -/
noncomputable def pbwCoeffFinsupp (w : WeylAlgebra R Unit) : (ℕ × ℕ) →₀ R := by
  classical
  let q := oreExtensionAlgEquiv R w
  let s : Finset (ℕ × ℕ) :=
    q.toFinsupp.support.biUnion fun j ↦
      (TauCeti.OreExtension.coeff q j).support.image fun i ↦ (i, j)
  exact
    { support := s.filter fun p ↦ pbwCoeff w p.1 p.2 ≠ 0
      toFun := fun p ↦ pbwCoeff w p.1 p.2
      mem_support_toFun := fun p ↦ by
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hne
        rw [Finset.mem_biUnion]
        refine ⟨p.2, ?_, Finset.mem_image.mpr ⟨p.1, ?_, rfl⟩⟩
        · rw [Finsupp.mem_support_iff]
          intro hq0
          apply hne
          rw [pbwCoeff_def, TauCeti.OreExtension.coeff_def, hq0, Polynomial.coeff_zero]
        · exact Polynomial.mem_support_iff.mpr hne }

/-- Evaluating `pbwCoeffFinsupp w` at `(i, j)` yields `pbwCoeff w i j`. -/
@[simp, grind =]
theorem pbwCoeffFinsupp_apply (w : WeylAlgebra R Unit) (p : ℕ × ℕ) :
    pbwCoeffFinsupp w p = pbwCoeff w p.1 p.2 :=
  rfl

/-- Explicit PBW expansion of any `w : WeylAlgebra R Unit` over its PBW support. -/
theorem sum_pbwCoeff_eq (w : WeylAlgebra R Unit) :
    ∑ p ∈ (pbwCoeffFinsupp w).support,
      pbwCoeff w p.1 p.2 • (X R () ^ p.1 * D R () ^ p.2) = w := by
  classical
  apply pbwCoeff_ext
  intro i j
  rw [pbwCoeff_finset_sum]
  simp only [pbwCoeff_smul, pbwCoeff_X_pow_mul_D_pow]
  by_cases hmem : (i, j) ∈ (pbwCoeffFinsupp w).support
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro b _ hbne
      have hne : ¬(i = b.1 ∧ j = b.2) := fun ⟨h1, h2⟩ ↦ hbne (Prod.ext h1.symm h2.symm)
      simp [hne]
    · intro hnot; exact (hnot hmem).elim
  · have hzero : pbwCoeff w i j = 0 := by
      simpa [pbwCoeffFinsupp_apply] using Finsupp.notMem_support_iff.mp hmem
    rw [hzero, Finset.sum_eq_zero]
    intro b hb
    have hne : ¬(i = b.1 ∧ j = b.2) := fun ⟨h1, h2⟩ ↦ hmem (by rwa [h1, h2])
    simp [hne]

variable (R) in
/-- Free `R`-basis `{X^i * D^j | (i, j) : ℕ × ℕ}` of `WeylAlgebra R Unit` over any commutative
ring `R`. -/
noncomputable def pbwBasisUnit :
    Module.Basis (ℕ × ℕ) R (WeylAlgebra R Unit) :=
  Module.Basis.ofRepr
    { toFun := pbwCoeffFinsupp
      map_add' := fun u v ↦ by ext ⟨i, j⟩; simp
      map_smul' := fun r w ↦ by ext ⟨i, j⟩; simp
      invFun := fun f ↦ f.sum fun p r ↦ r • (X R () ^ p.1 * D R () ^ p.2)
      left_inv := fun w ↦ sum_pbwCoeff_eq w
      right_inv := fun f ↦ by
        classical
        ext ⟨i, j⟩
        simp only [pbwCoeffFinsupp_apply, Finsupp.sum, pbwCoeff_finset_sum, pbwCoeff_smul,
          pbwCoeff_X_pow_mul_D_pow]
        by_cases hmem : (i, j) ∈ f.support
        · rw [Finset.sum_eq_single (i, j)]
          · simp
          · intro b _ hbne
            have hne : ¬(i = b.1 ∧ j = b.2) := fun ⟨h1, h2⟩ ↦ hbne (Prod.ext h1.symm h2.symm)
            simp [hne]
          · intro hnot; exact (hnot hmem).elim
        · have hzero : f (i, j) = 0 := Finsupp.notMem_support_iff.mp hmem
          rw [hzero, Finset.sum_eq_zero]
          intro b hb
          have hne : ¬(i = b.1 ∧ j = b.2) := fun ⟨h1, h2⟩ ↦ hmem (by rwa [h1, h2])
          simp [hne] }

variable (R) in
/-- Evaluating `pbwBasisUnit R` at `(i, j)` gives `X R () ^ i * D R () ^ j`. -/
@[simp, grind =]
theorem pbwBasisUnit_apply (p : ℕ × ℕ) :
    pbwBasisUnit R p = X R () ^ p.1 * D R () ^ p.2 := by
  classical
  change (Finsupp.single p (1 : R)).sum (fun q r ↦ r • (X R () ^ q.1 * D R () ^ q.2)) = _
  rw [Finsupp.sum_single_index (by simp), one_smul]

/-- Left multiplication by `X R () ^ (p * qx) * D R () ^ (p * qd)` shifts PBW indices by
`(p * qx, p * qd)` in characteristic `p`. -/
theorem pbwCoeff_center_monomial_mul {p : ℕ} [CharP R p] (qx qd : ℕ)
    (w : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff ((X R () ^ (p * qx) * D R () ^ (p * qd)) * w) i j =
      if p * qx ≤ i ∧ p * qd ≤ j then pbwCoeff w (i - p * qx) (j - p * qd) else 0 := by
  have hXpow : ∀ (m : ℕ) (u : WeylAlgebra R Unit) (a b : ℕ),
      pbwCoeff (X R () ^ m * u) a b = if m ≤ a then pbwCoeff u (a - m) b else 0 := by
    intro m
    induction m with
    | zero => intro u a b; simp
    | succ m ih =>
      intro u a b
      rw [pow_succ', mul_assoc, pbwCoeff_X_mul]
      cases a with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, ih, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub,
          Nat.sub_zero]
  have hDpow : ∀ (m : ℕ) (u : WeylAlgebra R Unit) (a b : ℕ),
      pbwCoeff (u * D R () ^ m) a b = if m ≤ b then pbwCoeff u a (b - m) else 0 := by
    intro m
    induction m with
    | zero => intro u a b; simp
    | succ m ih =>
      intro u a b
      rw [pow_succ, ← mul_assoc, pbwCoeff_mul_D]
      cases b with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, ih, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub,
          Nat.sub_zero]
  have hDcent : Commute w (D R () ^ (p * qd)) := by
    rw [pow_mul]
    have hDp : Commute w (D R () ^ p) :=
      Subalgebra.mem_center_iff.mp (D_pow_char_mem_center R p ()) w
    exact hDp.pow_right qd
  rw [mul_assoc, ← hDcent.eq, ← mul_assoc, hDpow, hXpow]
  by_cases h1 : p * qx ≤ i <;> by_cases h2 : p * qd ≤ j <;> simp [h1, h2]

/-- Every element of `Algebra.adjoin R {X R ()}` has vanishing PBW coefficients for `j > 0`. -/
theorem pbwCoeff_eq_zero_of_mem_adjoin_X {w : WeylAlgebra R Unit}
    (hw : w ∈ Algebra.adjoin R ({X R ()} : Set (WeylAlgebra R Unit)))
    {i j : ℕ} (hj : j ≠ 0) :
    pbwCoeff w i j = 0 := by
  have hmul : ∀ u ∈ Algebra.adjoin R ({X R ()} : Set (WeylAlgebra R Unit)),
      ∀ (v : WeylAlgebra R Unit), (∀ a b, b ≠ 0 → pbwCoeff v a b = 0) →
        ∀ a b, b ≠ 0 → pbwCoeff (u * v) a b = 0 := by
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz]
      intro v hv a b hb
      rw [pbwCoeff_X_mul]
      split_ifs
      · rfl
      · exact hv (a - 1) b hb
    | algebraMap r =>
      intro v hv a b hb
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, pbwCoeff_smul, hv a b hb,
        mul_zero]
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      intro v hv a b hb
      rw [add_mul, pbwCoeff_add, ih₁ v hv a b hb, ih₂ v hv a b hb, add_zero]
    | mul u₁ u₂ _ _ ih₁ ih₂ =>
      intro v hv a b hb
      rw [mul_assoc]
      exact ih₁ (u₂ * v) (ih₂ v hv) a b hb
  have hall : ∀ a b, b ≠ 0 → pbwCoeff w a b = 0 := by
    induction hw using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy]
      intro a b hb
      have hX : X R () = X R () ^ 1 * D R () ^ 0 := by simp
      rw [hX, pbwCoeff_X_pow_mul_D_pow]
      simp [hb]
    | algebraMap r =>
      intro a b hb
      rw [pbwCoeff_algebraMap]
      simp [hb]
    | add x y _ _ ihx ihy =>
      intro a b hb
      rw [pbwCoeff_add, ihx a b hb, ihy a b hb, add_zero]
    | mul x y hx _ _ ihy =>
      exact hmul x hx y ihy
  exact hall i j hj

/-- Multiplying an element `v : WeylAlgebra R Unit` on the left by any element
`u ∈ Algebra.adjoin R {X R ()}` cannot increase the maximum `D`-degree (`j`-coordinate): if
`pbwCoeff v i j = 0` for all `j > N`, then `pbwCoeff (u * v) i j = 0` for all `j > N`. -/
theorem pbwCoeff_mul_eq_zero_of_mem_adjoin_X {u : WeylAlgebra R Unit}
    (hu : u ∈ Algebra.adjoin R ({X R ()} : Set (WeylAlgebra R Unit)))
    {v : WeylAlgebra R Unit} {N : ℕ}
    (hv : ∀ i j : ℕ, N < j → pbwCoeff v i j = 0) :
    ∀ i j : ℕ, N < j → pbwCoeff (u * v) i j = 0 := by
  induction hu using Algebra.adjoin_induction generalizing v with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy]
    intro i j hj
    rw [pbwCoeff_X_mul]
    split_ifs
    · rfl
    · exact hv (i - 1) j hj
  | algebraMap r =>
    intro i j hj
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, pbwCoeff_smul, hv i j hj,
      mul_zero]
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    intro i j hj
    rw [add_mul, pbwCoeff_add, ih₁ hv i j hj, ih₂ hv i j hj, add_zero]
  | mul u₁ u₂ _ _ ih₁ ih₂ =>
    intro i j hj
    rw [mul_assoc]
    exact ih₁ (ih₂ hv) i j hj

end PBWUnit

/-! ### 3. Center, centralizer of `X`, and free basis of rank `p ^ 2` in characteristic `p` -/

section CharPCenter

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [CharP R p]

/-- Over an integral domain `R` of characteristic `p`, `w : WeylAlgebra R Unit` commutes with
`X R ()` iff every nonzero PBW coefficient `pbwCoeff w i j` satisfies `p ∣ j`. -/
theorem commute_X_iff_pbwCoeff_charP (w : WeylAlgebra R Unit) :
    Commute w (X R ()) ↔ ∀ i j : ℕ, pbwCoeff w i j ≠ 0 → p ∣ j := by
  rw [commute_X_iff_pbwCoeff]
  constructor
  · intro h i j hne
    cases j with
    | zero => exact dvd_zero p
    | succ k =>
      have h0 := (mul_eq_zero.mp (h i k)).resolve_right hne
      exact (CharP.cast_eq_zero_iff R p (k + 1)).mp h0
  · intro h i j
    by_cases h0 : pbwCoeff w i (j + 1) = 0
    · simp [h0]
    · have hdvd : p ∣ j + 1 := h i (j + 1) h0
      rw [(CharP.cast_eq_zero_iff R p (j + 1)).mpr hdvd, zero_mul]

/-- Over an integral domain `R` of characteristic `p`, `w : WeylAlgebra R Unit` commutes with
`D R ()` iff every nonzero PBW coefficient `pbwCoeff w i j` satisfies `p ∣ i`. -/
theorem commute_D_iff_pbwCoeff_charP (w : WeylAlgebra R Unit) :
    Commute (D R ()) w ↔ ∀ i j : ℕ, pbwCoeff w i j ≠ 0 → p ∣ i := by
  rw [commute_D_iff_pbwCoeff]
  constructor
  · intro h i j hne
    cases i with
    | zero => exact dvd_zero p
    | succ k =>
      have h0 := (mul_eq_zero.mp (h k j)).resolve_right hne
      exact (CharP.cast_eq_zero_iff R p (k + 1)).mp h0
  · intro h i j
    by_cases h0 : pbwCoeff w (i + 1) j = 0
    · simp [h0]
    · have hdvd : p ∣ i + 1 := h (i + 1) j h0
      rw [(CharP.cast_eq_zero_iff R p (i + 1)).mpr hdvd, zero_mul]

/-- Over an integral domain `R` of characteristic `p`, `w : WeylAlgebra R Unit` lies in the center
`Subring.center (WeylAlgebra R Unit)` iff every nonzero PBW coefficient `pbwCoeff w i j` has
`p ∣ i` and `p ∣ j`. -/
theorem mem_center_iff_pbwCoeff_charP (w : WeylAlgebra R Unit) :
    w ∈ Subring.center (WeylAlgebra R Unit) ↔
      ∀ i j : ℕ, pbwCoeff w i j ≠ 0 → p ∣ i ∧ p ∣ j := by
  constructor
  · intro hw i j hne
    rw [Subring.mem_center_iff] at hw
    have hX : Commute w (X R ()) := (hw (X R ())).symm
    have hD : Commute (D R ()) w := hw (D R ())
    exact ⟨(commute_D_iff_pbwCoeff_charP w).mp hD i j hne,
      (commute_X_iff_pbwCoeff_charP w).mp hX i j hne⟩
  · intro h
    have hX : Commute w (X R ()) :=
      (commute_X_iff_pbwCoeff_charP w).mpr fun i j hne ↦ (h i j hne).2
    have hD : Commute (D R ()) w :=
      (commute_D_iff_pbwCoeff_charP w).mpr fun i j hne ↦ (h i j hne).1
    rw [Subring.mem_center_iff]
    intro u
    change Commute u w
    induction u using WeylAlgebra.induction_on with
    | halg r => exact Algebra.commutes r w
    | hX i => cases i; exact hX.symm
    | hD i => cases i; exact hD
    | hadd a b iha ihb => exact iha.add_left ihb
    | hmul a b iha ihb => exact iha.mul_left ihb

/-- Over an integral domain `R` of characteristic `p`, the center of `WeylAlgebra R Unit` is
generated as an `R`-subalgebra by `X R () ^ p` and `D R () ^ p`. -/
theorem center_eq_adjoin_charP :
    Subalgebra.center R (WeylAlgebra R Unit) =
      Algebra.adjoin R ({X R () ^ p, D R () ^ p} : Set (WeylAlgebra R Unit)) := by
  refine le_antisymm ?_ ?_
  · intro w hw
    have hdiv : ∀ i j : ℕ, pbwCoeff w i j ≠ 0 → p ∣ i ∧ p ∣ j :=
      (mem_center_iff_pbwCoeff_charP w).mp
        (Subring.mem_center_iff.mpr fun u ↦ (Subalgebra.mem_center_iff.mp hw u))
    rw [← sum_pbwCoeff_eq w]
    refine Subalgebra.sum_mem _ fun q hq ↦ ?_
    have hne : pbwCoeff w q.1 q.2 ≠ 0 := by simpa using Finsupp.mem_support_iff.mp hq
    obtain ⟨⟨qx, hqx⟩, ⟨qd, hqd⟩⟩ := hdiv q.1 q.2 hne
    rw [hqx, hqd, pow_mul, pow_mul]
    refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) _
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) qx
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) qd
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    rcases hy with rfl | rfl
    · exact X_pow_char_mem_center R p ()
    · exact D_pow_char_mem_center R p ()

/-- Over an integral domain `R` of characteristic `p`, the centralizer of `X R ()` in
`WeylAlgebra R Unit` equals `R[X, D^p]`. -/
theorem centralizer_X_eq_adjoin_charP :
    Subalgebra.centralizer R ({X R ()} : Set (WeylAlgebra R Unit)) =
      Algebra.adjoin R ({X R (), D R () ^ p} : Set (WeylAlgebra R Unit)) := by
  refine le_antisymm ?_ ?_
  · intro w hw
    rw [Subalgebra.mem_centralizer_iff] at hw
    have hX : Commute w (X R ()) := (hw (X R ()) rfl).symm
    have hdiv : ∀ i j : ℕ, pbwCoeff w i j ≠ 0 → p ∣ j :=
      (commute_X_iff_pbwCoeff_charP w).mp hX
    rw [← sum_pbwCoeff_eq w]
    refine Subalgebra.sum_mem _ fun q hq ↦ ?_
    have hne : pbwCoeff w q.1 q.2 ≠ 0 := by simpa using Finsupp.mem_support_iff.mp hq
    obtain ⟨qd, hqd⟩ := hdiv q.1 q.2 hne
    rw [hqd, pow_mul]
    refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) _
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) q.1
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) qd
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    change y ∈ Subalgebra.centralizer R ({X R ()} : Set (WeylAlgebra R Unit))
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    rcases hy with rfl | rfl
    · rfl
    · exact Subalgebra.mem_center_iff.mp (D_pow_char_mem_center R p ()) (X R ())

/-- Over an integral domain `R` of characteristic `p > 0`, the centralizer `B_X = R[X, D^p]` of
`X R ()` in `WeylAlgebra R Unit` is **not** finitely generated as a module over `R[X]`. -/
theorem not_finite_centralizer_X_over_adjoin_X (hp : p ≠ 0) :
    let RX := Algebra.adjoin R ({X R ()} : Set (WeylAlgebra R Unit))
    let BX := Subalgebra.centralizer R ({X R ()} : Set (WeylAlgebra R Unit))
    let _ : Module RX BX :=
      { smul := fun r b ↦
          ⟨(r : WeylAlgebra R Unit) * (b : WeylAlgebra R Unit), by
            have hr : (r : WeylAlgebra R Unit) ∈
                Subalgebra.centralizer R ({X R ()} : Set (WeylAlgebra R Unit)) := by
              rw [centralizer_X_eq_adjoin_charP (R := R) (p := p)]
              exact Algebra.adjoin_mono (by simp) r.property
            exact BX.mul_mem hr b.property⟩
        one_smul := fun b ↦ Subtype.ext (one_mul _)
        mul_smul := fun r s b ↦ Subtype.ext (mul_assoc _ _ _)
        smul_zero := fun r ↦ Subtype.ext (mul_zero _)
        smul_add := fun r b₁ b₂ ↦ Subtype.ext (mul_add _ _ _)
        add_smul := fun r s b ↦ Subtype.ext (add_mul _ _ _)
        zero_smul := fun b ↦ Subtype.ext (zero_mul _) }
    ¬ Module.Finite RX BX := by
  intro RX BX _ hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let N : ℕ := s.sup fun b ↦ (pbwCoeffFinsupp (b : WeylAlgebra R Unit)).support.sup Prod.snd
  have hgen_bound : ∀ b ∈ s, ∀ i j : ℕ, N < j →
      pbwCoeff (b : WeylAlgebra R Unit) i j = 0 := by
    intro b hb i j hj
    by_contra hne
    have hmem : (i, j) ∈ (pbwCoeffFinsupp (b : WeylAlgebra R Unit)).support := by
      simpa using hne
    have hle1 : j ≤ (pbwCoeffFinsupp (b : WeylAlgebra R Unit)).support.sup Prod.snd :=
      Finset.le_sup (f := Prod.snd) hmem
    have hle2 : (pbwCoeffFinsupp (b : WeylAlgebra R Unit)).support.sup Prod.snd ≤ N :=
      Finset.le_sup (f := fun b : BX ↦
        (pbwCoeffFinsupp (b : WeylAlgebra R Unit)).support.sup Prod.snd) hb
    omega
  have hspan_bound : ∀ w ∈ Submodule.span RX (s : Set BX), ∀ i j : ℕ, N < j →
      pbwCoeff (w : WeylAlgebra R Unit) i j = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem b hb => exact hgen_bound b hb
    | zero => intro i j _; simp
    | add x y _ _ ihx ihy =>
      intro i j hj
      change pbwCoeff ((x : WeylAlgebra R Unit) + (y : WeylAlgebra R Unit)) i j = 0
      rw [pbwCoeff_add, ihx i j hj, ihy i j hj, add_zero]
    | smul r x _ ihx =>
      intro i j hj
      exact pbwCoeff_mul_eq_zero_of_mem_adjoin_X r.property ihx i j hj
  have hDp_mem : D R () ^ (p * (N + 1)) ∈ BX := by
    change D R () ^ (p * (N + 1)) ∈
      Subalgebra.centralizer R ({X R ()} : Set (WeylAlgebra R Unit))
    rw [centralizer_X_eq_adjoin_charP (R := R) (p := p), pow_mul]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) (N + 1)
  have hmem_span : (⟨D R () ^ (p * (N + 1)), hDp_mem⟩ : BX) ∈ Submodule.span RX (s : Set BX) := by
    rw [hs]; trivial
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hlt : N < p * (N + 1) := by nlinarith
  have hzero := hspan_bound ⟨D R () ^ (p * (N + 1)), hDp_mem⟩ hmem_span 0 (p * (N + 1)) hlt
  have h1 : D R () ^ (p * (N + 1)) = X R () ^ 0 * D R () ^ (p * (N + 1)) := by simp
  change pbwCoeff (D R () ^ (p * (N + 1))) 0 (p * (N + 1)) = 0 at hzero
  rw [h1, pbwCoeff_X_pow_mul_D_pow] at hzero
  simp at hzero

/-! ### 4. Free basis of `WeylAlgebra R Unit` of size `p ^ 2` over its center -/

/-- The `(a, b)`-th center-coordinate of `w : WeylAlgebra R Unit` in characteristic `p`:
extracting PBW terms with `i ≡ a (mod p)` and `j ≡ b (mod p)` as an element of
`Subring.center (WeylAlgebra R Unit)`. -/
noncomputable def centerCoordUnitCharP (w : WeylAlgebra R Unit) (ab : Fin p × Fin p) :
    Subring.center (WeylAlgebra R Unit) :=
  let s := (pbwCoeffFinsupp w).support.filter fun q ↦ q.1 % p = ab.1.val ∧ q.2 % p = ab.2.val
  ⟨∑ q ∈ s, pbwCoeff w q.1 q.2 • (X R () ^ (p * (q.1 / p)) * D R () ^ (p * (q.2 / p))), by
    refine Subring.sum_mem _ fun q _ ↦ ?_
    have hX : X R () ^ (p * (q.1 / p)) ∈ Subring.center (WeylAlgebra R Unit) := by
      rw [pow_mul]
      exact Subring.pow_mem _ (Subring.mem_center_iff.mpr fun u ↦
        Subalgebra.mem_center_iff.mp (X_pow_char_mem_center R p ()) u) _
    have hD : D R () ^ (p * (q.2 / p)) ∈ Subring.center (WeylAlgebra R Unit) := by
      rw [pow_mul]
      exact Subring.pow_mem _ (Subring.mem_center_iff.mpr fun u ↦
        Subalgebra.mem_center_iff.mp (D_pow_char_mem_center R p ()) u) _
    have hR : algebraMap R (WeylAlgebra R Unit) (pbwCoeff w q.1 q.2) ∈
        Subring.center (WeylAlgebra R Unit) :=
      Subring.mem_center_iff.mpr fun u ↦ (Algebra.commutes _ u).symm
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ hR (Subring.mul_mem _ hX hD)⟩

omit [IsDomain R] in
/-- PBW coefficients of `centerCoordUnitCharP w ab`: at `(p * qx, p * qd)` it equals
`pbwCoeff w (p * qx + ab.1) (p * qd + ab.2)`. -/
theorem pbwCoeff_centerCoordUnitCharP (hp : p ≠ 0) (w : WeylAlgebra R Unit) (ab : Fin p × Fin p)
    (qx qd : ℕ) :
    pbwCoeff (centerCoordUnitCharP w ab : WeylAlgebra R Unit) (p * qx) (p * qd) =
      pbwCoeff w (p * qx + ab.1.val) (p * qd + ab.2.val) := by
  classical
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  change pbwCoeff (∑ q ∈ (pbwCoeffFinsupp w).support.filter
      (fun q ↦ q.1 % p = ab.1.val ∧ q.2 % p = ab.2.val),
      pbwCoeff w q.1 q.2 • (X R () ^ (p * (q.1 / p)) * D R () ^ (p * (q.2 / p))))
    (p * qx) (p * qd) = _
  rw [pbwCoeff_finset_sum]
  simp only [pbwCoeff_smul, pbwCoeff_X_pow_mul_D_pow]
  let target : ℕ × ℕ := (p * qx + ab.1.val, p * qd + ab.2.val)
  have htarget_div1 : target.1 / p = qx := by
    change (p * qx + ab.1.val) / p = qx
    rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ab.1.isLt, add_zero]
  have htarget_mod1 : target.1 % p = ab.1.val := by
    change (p * qx + ab.1.val) % p = ab.1.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ab.1.isLt]
  have htarget_div2 : target.2 / p = qd := by
    change (p * qd + ab.2.val) / p = qd
    rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ab.2.isLt, add_zero]
  have htarget_mod2 : target.2 % p = ab.2.val := by
    change (p * qd + ab.2.val) % p = ab.2.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ab.2.isLt]
  by_cases hmem : target ∈ (pbwCoeffFinsupp w).support
  · have hmem' : target ∈ (pbwCoeffFinsupp w).support.filter
        (fun q ↦ q.1 % p = ab.1.val ∧ q.2 % p = ab.2.val) :=
      Finset.mem_filter.mpr ⟨hmem, htarget_mod1, htarget_mod2⟩
    rw [Finset.sum_eq_single target]
    · simp only [htarget_div1, htarget_div2, and_self, ↓reduceIte, mul_one]
      rfl
    · intro q hq hne
      have hqmod := (Finset.mem_filter.mp hq).2
      have hcond : ¬(p * qx = p * (q.1 / p) ∧ p * qd = p * (q.2 / p)) := by
        rintro ⟨h1, h2⟩
        apply hne
        apply Prod.ext
        · have hdiv1 : q.1 = p * (q.1 / p) + q.1 % p := (Nat.div_add_mod q.1 p).symm
          rw [hdiv1, ← h1, hqmod.1]
        · have hdiv2 : q.2 = p * (q.2 / p) + q.2 % p := (Nat.div_add_mod q.2 p).symm
          rw [hdiv2, ← h2, hqmod.2]
      simp only [hcond, ↓reduceIte, mul_zero]
    · intro hnot; exact (hnot hmem').elim
  · have hzero : pbwCoeff w target.1 target.2 = 0 := by
      simpa [pbwCoeffFinsupp_apply] using Finsupp.notMem_support_iff.mp hmem
    change _ = pbwCoeff w target.1 target.2
    rw [hzero, Finset.sum_eq_zero]
    intro q hq
    have hqmod := (Finset.mem_filter.mp hq).2
    have hcond : ¬(p * qx = p * (q.1 / p) ∧ p * qd = p * (q.2 / p)) := by
      rintro ⟨h1, h2⟩
      have hqeq : q = target := Prod.ext
        (by rw [← Nat.div_add_mod q.1 p, ← h1, hqmod.1])
        (by rw [← Nat.div_add_mod q.2 p, ← h2, hqmod.2])
      exact hmem (hqeq ▸ (Finset.mem_filter.mp hq).1)
    simp only [hcond, ↓reduceIte, mul_zero]

/-- PBW coefficient of `c * (X^a * D^b)` for a central element `c ∈ Z(WeylAlgebra R Unit)` and
`a, b < p`: it is nonzero only when `i % p = a` and `j % p = b`, in which case it equals
`pbwCoeff c (p * (i / p)) (p * (j / p))`. -/
theorem pbwCoeff_center_smul_monomial (hp : p ≠ 0) (c : Subring.center (WeylAlgebra R Unit))
    (ab : Fin p × Fin p) (i j : ℕ) :
    pbwCoeff ((c : WeylAlgebra R Unit) * (X R () ^ ab.1.val * D R () ^ ab.2.val)) i j =
      if i % p = ab.1.val ∧ j % p = ab.2.val then
        pbwCoeff (c : WeylAlgebra R Unit) (p * (i / p)) (p * (j / p))
      else 0 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hc_div : ∀ u v : ℕ, pbwCoeff (c : WeylAlgebra R Unit) u v ≠ 0 → p ∣ u ∧ p ∣ v :=
    (mem_center_iff_pbwCoeff_charP (c : WeylAlgebra R Unit)).mp c.property
  conv_lhs => rw [← sum_pbwCoeff_eq (c : WeylAlgebra R Unit), Finset.sum_mul, pbwCoeff_finset_sum]
  have hterm : ∀ q ∈ (pbwCoeffFinsupp (c : WeylAlgebra R Unit)).support,
      pbwCoeff ((pbwCoeff (c : WeylAlgebra R Unit) q.1 q.2 • (X R () ^ q.1 * D R () ^ q.2)) *
        (X R () ^ ab.1.val * D R () ^ ab.2.val)) i j =
      if q = (p * (i / p), p * (j / p)) ∧ i % p = ab.1.val ∧ j % p = ab.2.val then
        pbwCoeff (c : WeylAlgebra R Unit) q.1 q.2
      else 0 := by
    intro q hq
    have hne : pbwCoeff (c : WeylAlgebra R Unit) q.1 q.2 ≠ 0 := by
      simpa using Finsupp.mem_support_iff.mp hq
    obtain ⟨⟨qx, hqx⟩, ⟨qd, hqd⟩⟩ := hc_div q.1 q.2 hne
    rw [smul_mul_assoc, pbwCoeff_smul, hqx, hqd, pbwCoeff_center_monomial_mul,
      pbwCoeff_X_pow_mul_D_pow]
    by_cases hcond : p * qx ≤ i ∧ p * qd ≤ j ∧ i - p * qx = ab.1.val ∧ j - p * qd = ab.2.val
    · obtain ⟨h1, h2, h3, h4⟩ := hcond
      have hi_eq : i = p * qx + ab.1.val := by omega
      have hj_eq : j = p * qd + ab.2.val := by omega
      have hi_div : i / p = qx := by
        rw [hi_eq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ab.1.isLt, add_zero]
      have hj_div : j / p = qd := by
        rw [hj_eq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ab.2.isLt, add_zero]
      have hi_mod : i % p = ab.1.val := by
        rw [hi_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt ab.1.isLt]
      have hj_mod : j % p = ab.2.val := by
        rw [hj_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt ab.2.isLt]
      have hq_eq : q = (p * (i / p), p * (j / p)) :=
        Prod.ext (by rw [hqx, hi_div]) (by rw [hqd, hj_div])
      simp [h1, h2, h3, h4, hq_eq, hi_mod, hj_mod]
    · have hnot : ¬(q = (p * (i / p), p * (j / p)) ∧ i % p = ab.1.val ∧ j % p = ab.2.val) := by
        rintro ⟨hqeq, hmod1, hmod2⟩
        have h1 : p * qx = p * (i / p) := by rw [← hqx]; exact congrArg Prod.fst hqeq
        have h2 : p * qd = p * (j / p) := by rw [← hqd]; exact congrArg Prod.snd hqeq
        have hi_split : p * (i / p) + i % p = i := Nat.div_add_mod i p
        have hj_split : p * (j / p) + j % p = j := Nat.div_add_mod j p
        apply hcond
        refine ⟨by omega, by omega, by omega, by omega⟩
      by_cases hle : p * qx ≤ i ∧ p * qd ≤ j
      · have hne' : ¬(i - p * qx = ab.1.val ∧ j - p * qd = ab.2.val) :=
          fun h ↦ hcond ⟨hle.1, hle.2, h.1, h.2⟩
        simp [hle, hne', hnot]
      · simp [hle, hnot]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmod : i % p = ab.1.val ∧ j % p = ab.2.val
  · simp only [hmod, and_true, ↓reduceIte]
    by_cases hmem : (p * (i / p), p * (j / p)) ∈ (pbwCoeffFinsupp (c : WeylAlgebra R Unit)).support
    · rw [Finset.sum_eq_single (p * (i / p), p * (j / p))]
      · simp
      · intro q _ hqne; simp [hqne]
      · intro hnot; exact (hnot hmem).elim
    · have hzero : pbwCoeff (c : WeylAlgebra R Unit) (p * (i / p)) (p * (j / p)) = 0 := by
        simpa [pbwCoeffFinsupp_apply] using Finsupp.notMem_support_iff.mp hmem
      rw [hzero, Finset.sum_eq_zero]
      intro q hq
      have hqne : q ≠ (p * (i / p), p * (j / p)) := fun h ↦ hmem (h ▸ hq)
      simp [hqne]
  · simp only [hmod, and_false, ↓reduceIte, Finset.sum_const_zero]

/-- Over an integral domain `R` of characteristic `p > 0`, `WeylAlgebra R Unit` is a free module
over its center `Subring.center (WeylAlgebra R Unit)` with explicit basis
`{X R () ^ a * D R () ^ b | (a, b) : Fin p × Fin p}` of cardinality `p ^ 2`. -/
noncomputable def centerBasisUnitCharP (hp : p ≠ 0) :
    Module.Basis (Fin p × Fin p) (Subring.center (WeylAlgebra R Unit)) (WeylAlgebra R Unit) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  refine Module.Basis.mk
    (v := fun ab : Fin p × Fin p ↦ X R () ^ ab.1.val * D R () ^ ab.2.val) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro f hf ab
    apply Subtype.ext
    apply pbwCoeff_ext
    intro u v
    change pbwCoeff (f ab : WeylAlgebra R Unit) u v = pbwCoeff (0 : WeylAlgebra R Unit) u v
    rw [pbwCoeff_zero]
    by_cases hdiv : p ∣ u ∧ p ∣ v
    · obtain ⟨⟨qx, rfl⟩, ⟨qd, rfl⟩⟩ := hdiv
      have hcoeff := congrArg (fun w ↦ pbwCoeff w (p * qx + ab.1.val) (p * qd + ab.2.val)) hf
      rw [pbwCoeff_finset_sum, pbwCoeff_zero] at hcoeff
      have hdiv_x : (p * qx + ab.1.val) / p = qx := by
        rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ab.1.isLt, add_zero]
      have hmod_x : (p * qx + ab.1.val) % p = ab.1.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ab.1.isLt]
      have hdiv_d : (p * qd + ab.2.val) / p = qd := by
        rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ab.2.isLt, add_zero]
      have hmod_d : (p * qd + ab.2.val) % p = ab.2.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ab.2.isLt]
      rw [Finset.sum_eq_single ab] at hcoeff
      · change pbwCoeff ((f ab : WeylAlgebra R Unit) * (X R () ^ ab.1.val * D R () ^ ab.2.val))
          (p * qx + ab.1.val) (p * qd + ab.2.val) = 0 at hcoeff
        rw [pbwCoeff_center_smul_monomial hp (f ab) ab, hmod_x, hmod_d, hdiv_x, hdiv_d] at hcoeff
        simpa using hcoeff
      · intro ab' _ hab'
        change pbwCoeff ((f ab' : WeylAlgebra R Unit) * (X R () ^ ab'.1.val * D R () ^ ab'.2.val))
          (p * qx + ab.1.val) (p * qd + ab.2.val) = 0
        rw [pbwCoeff_center_smul_monomial hp (f ab') ab', hmod_x, hmod_d]
        have hne : ¬(ab.1.val = ab'.1.val ∧ ab.2.val = ab'.2.val) :=
          fun ⟨h1, h2⟩ ↦ hab' (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ ab)).elim
    · by_contra hne
      exact hdiv ((mem_center_iff_pbwCoeff_charP (f ab : WeylAlgebra R Unit)).mp
          (f ab).property u v hne)
  · intro w _
    have hsum : w = ∑ ab : Fin p × Fin p,
        centerCoordUnitCharP w ab • (X R () ^ ab.1.val * D R () ^ ab.2.val) := by
      apply pbwCoeff_ext
      intro i j
      rw [pbwCoeff_finset_sum]
      let ab0 : Fin p × Fin p := (⟨i % p, Nat.mod_lt i hp_pos⟩, ⟨j % p, Nat.mod_lt j hp_pos⟩)
      rw [Finset.sum_eq_single ab0]
      · change pbwCoeff w i j =
          pbwCoeff ((centerCoordUnitCharP w ab0 : WeylAlgebra R Unit) *
            (X R () ^ ab0.1.val * D R () ^ ab0.2.val)) i j
        rw [pbwCoeff_center_smul_monomial hp _ ab0]
        simp only [ab0, and_self, ↓reduceIte, pbwCoeff_centerCoordUnitCharP hp w _ (i / p) (j / p),
          Nat.div_add_mod]
      · intro ab' _ hab'
        change pbwCoeff ((centerCoordUnitCharP w ab' : WeylAlgebra R Unit) *
          (X R () ^ ab'.1.val * D R () ^ ab'.2.val)) i j = 0
        rw [pbwCoeff_center_smul_monomial hp _ ab']
        have hne : ¬(i % p = ab'.1.val ∧ j % p = ab'.2.val) :=
          fun ⟨h1, h2⟩ ↦ hab' (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        simp only [hne, ↓reduceIte]
      · intro hnot; exact (hnot (Finset.mem_univ ab0)).elim
    rw [hsum]
    refine Submodule.sum_mem _ fun ab _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨ab, rfl⟩

/-- Over an integral domain `R` of characteristic `p > 0`, `WeylAlgebra R Unit` is finitely
generated as a module over its center `Subring.center (WeylAlgebra R Unit)`. -/
theorem finite_over_center_unit_charP (hp : p ≠ 0) :
    Module.Finite (Subring.center (WeylAlgebra R Unit)) (WeylAlgebra R Unit) :=
  Module.Finite.of_basis (centerBasisUnitCharP (R := R) hp)

/-- Over an integral domain `R` of characteristic `p > 0`, `WeylAlgebra R Unit` has rank `p ^ 2`
over its center `Subring.center (WeylAlgebra R Unit)`. -/
theorem finrank_over_center_unit_charP (hp : p ≠ 0) :
    Module.finrank (Subring.center (WeylAlgebra R Unit)) (WeylAlgebra R Unit) = p ^ 2 := by
  have : Nontrivial (Subring.center (WeylAlgebra R Unit)) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
  have : StrongRankCondition (Subring.center (WeylAlgebra R Unit)) := inferInstance
  rw [Module.finrank_eq_card_basis (centerBasisUnitCharP (R := R) hp), Fintype.card_prod,
    Fintype.card_fin, sq]

end CharPCenter

/-! ### 5. Higher-rank witness: centralizer of `X 0` in `WeylAlgebra R (Fin 2)` -/

section HigherRankFin2

open scoped TensorProduct

section TensorDecomposition

variable (R : Type*) [CommRing R]

/-- Forward `R`-algebra homomorphism `WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit →ₐ[R]
WeylAlgebra R (Fin 2)` sending `X () ⊗ 1 ↦ X 0`, `D () ⊗ 1 ↦ D 0`, `1 ⊗ X () ↦ X 1`, and
`1 ⊗ D () ↦ D 1`. -/
noncomputable def tensorUnitToFin2 :
    WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit →ₐ[R] WeylAlgebra R (Fin 2) :=
  Algebra.TensorProduct.lift
    (WeylAlgebra.lift (k := R) (σ := Unit)
      ⟨(fun _ ↦ X R (0 : Fin 2), fun _ ↦ D R (0 : Fin 2)),
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (h rfl).elim, fun _ ↦ D_mul_X_self 0⟩⟩)
    (WeylAlgebra.lift (k := R) (σ := Unit)
      ⟨(fun _ ↦ X R (1 : Fin 2), fun _ ↦ D R (1 : Fin 2)),
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (h rfl).elim, fun _ ↦ D_mul_X_self 1⟩⟩)
    (fun a b ↦ by
      induction a using WeylAlgebra.induction_on with
      | halg r =>
        rw [AlgHom.commutes]
        exact Algebra.commutes r _
      | hX i =>
        cases i
        simp only [lift_X]
        induction b using WeylAlgebra.induction_on with
        | halg r =>
          rw [AlgHom.commutes]
          exact (Algebra.commutes r _).symm
        | hX j => cases j; simp only [lift_X]; exact commute_X (0 : Fin 2) 1
        | hD j =>
          cases j
          simp only [lift_D]
          exact (commute_D_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)).symm
        | hadd u v ihu ihv => rw [map_add]; exact ihu.add_right ihv
        | hmul u v ihu ihv => rw [map_mul]; exact ihu.mul_right ihv
      | hD i =>
        cases i
        simp only [lift_D]
        induction b using WeylAlgebra.induction_on with
        | halg r =>
          rw [AlgHom.commutes]
          exact (Algebra.commutes r _).symm
        | hX j =>
          cases j
          simp only [lift_X]
          exact commute_D_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)
        | hD j => cases j; simp only [lift_D]; exact commute_D (0 : Fin 2) 1
        | hadd u v ihu ihv => rw [map_add]; exact ihu.add_right ihv
        | hmul u v ihu ihv => rw [map_mul]; exact ihu.mul_right ihv
      | hadd u v ihu ihv => rw [map_add]; exact ihu.add_left ihv
      | hmul u v ihu ihv => rw [map_mul]; exact ihu.mul_left ihv)

/-- Inverse `R`-algebra homomorphism `WeylAlgebra R (Fin 2) →ₐ[R]
WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit`. -/
noncomputable def fin2ToTensorUnit :
    WeylAlgebra R (Fin 2) →ₐ[R] WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit :=
  WeylAlgebra.lift (k := R) (σ := Fin 2)
    ⟨(fun i ↦ if i = 0 then X R () ⊗ₜ[R] (1 : WeylAlgebra R Unit)
        else (1 : WeylAlgebra R Unit) ⊗ₜ[R] X R (),
      fun i ↦ if i = 0 then D R () ⊗ₜ[R] (1 : WeylAlgebra R Unit)
        else (1 : WeylAlgebra R Unit) ⊗ₜ[R] D R ()), by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;>
          simp [Algebra.TensorProduct.tmul_mul_tmul]
      · fin_cases i <;> fin_cases j <;>
          simp [Algebra.TensorProduct.tmul_mul_tmul]
      · fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simp [Algebra.TensorProduct.tmul_mul_tmul]
        · simp [Algebra.TensorProduct.tmul_mul_tmul]
        · exact (hij rfl).elim
      · fin_cases i <;>
          simp [Algebra.TensorProduct.tmul_mul_tmul, D_mul_X_self, TensorProduct.add_tmul,
            TensorProduct.tmul_add, Algebra.TensorProduct.one_def]⟩

/-- Canonical `R`-algebra isomorphism
`WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit ≃ₐ[R] WeylAlgebra R (Fin 2)`. -/
noncomputable def tensorUnitAlgEquivFin2 :
    WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit ≃ₐ[R] WeylAlgebra R (Fin 2) :=
  AlgEquiv.ofAlgHom (tensorUnitToFin2 R) (fin2ToTensorUnit R)
    (WeylAlgebra.algHom_ext
      (fun i ↦ by fin_cases i <;> simp [tensorUnitToFin2, fin2ToTensorUnit])
      (fun i ↦ by fin_cases i <;> simp [tensorUnitToFin2, fin2ToTensorUnit]))
    (Algebra.TensorProduct.ext
      (WeylAlgebra.algHom_ext
        (fun i ↦ by cases i; simp [tensorUnitToFin2, fin2ToTensorUnit])
        (fun i ↦ by cases i; simp [tensorUnitToFin2, fin2ToTensorUnit]))
      (WeylAlgebra.algHom_ext
        (fun i ↦ by cases i; simp [tensorUnitToFin2, fin2ToTensorUnit])
        (fun i ↦ by cases i; simp [tensorUnitToFin2, fin2ToTensorUnit])))

/-- `tensorUnitAlgEquivFin2 R` sends `X () ⊗ₜ 1` to `X 0`. -/
@[simp]
theorem tensorUnitAlgEquivFin2_tmul_X_one :
    tensorUnitAlgEquivFin2 R (X R () ⊗ₜ[R] 1) = X R (0 : Fin 2) := by
  simp [tensorUnitAlgEquivFin2, tensorUnitToFin2]

/-- `tensorUnitAlgEquivFin2 R` sends `D () ⊗ₜ 1` to `D 0`. -/
@[simp]
theorem tensorUnitAlgEquivFin2_tmul_D_one :
    tensorUnitAlgEquivFin2 R (D R () ⊗ₜ[R] 1) = D R (0 : Fin 2) := by
  simp [tensorUnitAlgEquivFin2, tensorUnitToFin2]

/-- `tensorUnitAlgEquivFin2 R` sends `1 ⊗ₜ X ()` to `X 1`. -/
@[simp]
theorem tensorUnitAlgEquivFin2_tmul_one_X :
    tensorUnitAlgEquivFin2 R (1 ⊗ₜ[R] X R ()) = X R (1 : Fin 2) := by
  simp [tensorUnitAlgEquivFin2, tensorUnitToFin2]

/-- `tensorUnitAlgEquivFin2 R` sends `1 ⊗ₜ D ()` to `D 1`. -/
@[simp]
theorem tensorUnitAlgEquivFin2_tmul_one_D :
    tensorUnitAlgEquivFin2 R (1 ⊗ₜ[R] D R ()) = D R (1 : Fin 2) := by
  simp [tensorUnitAlgEquivFin2, tensorUnitToFin2]

end TensorDecomposition

variable {R : Type*} [CommRing R]

/-- In the second Weyl algebra `WeylAlgebra R (Fin 2)` over a commutative ring `R` of
characteristic `p`, the generators `X 0`, `D 0 ^ p`, `X 1`, and `D 1` all belong to the
centralizer of `X 0`. -/
theorem generators_mem_centralizer_X_fin2 (p : ℕ) [CharP R p] :
    ({X R (0 : Fin 2), D R (0 : Fin 2) ^ p, X R (1 : Fin 2), D R (1 : Fin 2)} :
        Set (WeylAlgebra R (Fin 2))) ⊆
      Subalgebra.centralizer R ({X R (0 : Fin 2)} : Set (WeylAlgebra R (Fin 2))) := by
  intro w hw
  change w ∈ Subalgebra.centralizer R ({X R (0 : Fin 2)} : Set (WeylAlgebra R (Fin 2)))
  rw [Subalgebra.mem_centralizer_iff]
  intro z hz
  rw [Set.mem_singleton_iff.mp hz]
  rcases hw with rfl | rfl | rfl | rfl
  · rfl
  · exact Subalgebra.mem_center_iff.mp (D_pow_char_mem_center R p (0 : Fin 2)) (X R 0)
  · exact commute_X (0 : Fin 2) (1 : Fin 2)
  · exact (commute_D_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)).symm

/-- Over an integral domain `R` of characteristic `p`, the centralizer of `X R 0` in the second
Weyl algebra `WeylAlgebra R (Fin 2)` equals `R[X 0, D 0 ^ p, X 1, D 1]`. -/
theorem centralizer_X_fin2_eq_adjoin_charP [IsDomain R] {p : ℕ} [CharP R p] :
    Subalgebra.centralizer R ({X R (0 : Fin 2)} : Set (WeylAlgebra R (Fin 2))) =
      Algebra.adjoin R
        ({X R (0 : Fin 2), D R (0 : Fin 2) ^ p, X R (1 : Fin 2), D R (1 : Fin 2)} :
          Set (WeylAlgebra R (Fin 2))) := by
  refine le_antisymm ?_ (Algebra.adjoin_le (generators_mem_centralizer_X_fin2 p))
  intro w hw
  let e := tensorUnitAlgEquivFin2 R
  let t : WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit := e.symm w
  -- Represent `t` uniquely via the free `R`-basis `pbwBasisUnit R` on the second tensor factor:
  -- `WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit ≃ₗ[R] (ℕ × ℕ) →₀ WeylAlgebra R Unit`.
  let equivFinsupp :
      WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit ≃ₗ[R] (ℕ × ℕ →₀ WeylAlgebra R Unit) :=
    ((LinearEquiv.lTensor (WeylAlgebra R Unit) (pbwBasisUnit R).repr).trans
      (TensorProduct.finsuppRight R R (WeylAlgebra R Unit) R (ℕ × ℕ))).trans
      (Finsupp.mapRange.linearEquiv (TensorProduct.rid R (WeylAlgebra R Unit)))
  have hequiv_tmul : ∀ (a : WeylAlgebra R Unit) (r q : ℕ × ℕ),
      equivFinsupp (a ⊗ₜ[R] (X R () ^ r.1 * D R () ^ r.2)) q = if r = q then a else 0 := by
    intro a r q
    have hr : X R () ^ r.1 * D R () ^ r.2 = pbwBasisUnit R r := (pbwBasisUnit_apply R r).symm
    rw [hr]
    simp only [equivFinsupp, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
      Module.Basis.repr_self, TensorProduct.finsuppRight_apply_tmul, Finsupp.sum_single_index,
      TensorProduct.tmul_zero, Finsupp.single_zero, Finsupp.mapRange.linearEquiv_apply,
      Finsupp.mapRange_single, TensorProduct.rid_tmul, one_smul, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  let f : ℕ × ℕ →₀ WeylAlgebra R Unit := equivFinsupp t
  have hsum_apply : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → (ℕ × ℕ →₀ WeylAlgebra R Unit)) (q : ℕ × ℕ),
      (∑ r ∈ s, g r) q = ∑ r ∈ s, g r q := fun s g q ↦
    map_sum (FunLike.evalAddMonoidHom _ q) g s
  have hsum_t : t = ∑ q ∈ f.support, f q ⊗ₜ[R] (X R () ^ q.1 * D R () ^ q.2) := by
    apply equivFinsupp.injective
    rw [map_sum]
    ext q
    rw [hsum_apply]
    have hterm : ∀ r ∈ f.support,
        equivFinsupp (f r ⊗ₜ[R] (X R () ^ r.1 * D R () ^ r.2)) q =
          if r = q then f r else 0 := fun r _ ↦ hequiv_tmul (f r) r q
    rw [Finset.sum_congr rfl hterm]
    by_cases hq : q ∈ f.support
    · rw [Finset.sum_eq_single q]
      · simp [f]
      · intro r _ hrq; simp [hrq]
      · intro hnot; exact (hnot hq).elim
    · rw [Finsupp.notMem_support_iff.mp hq, Finset.sum_eq_zero]
      intro r hr
      have hrq : r ≠ q := fun h ↦ hq (h ▸ hr)
      simp [hrq]
  -- Commutation with `X 0` transfers to `(X () ⊗ 1) * t = t * (X () ⊗ 1)`,
  -- which forces each `f q` to commute with `X ()`.
  have ht_comm : (X R () ⊗ₜ[R] (1 : WeylAlgebra R Unit)) * t =
      t * (X R () ⊗ₜ[R] (1 : WeylAlgebra R Unit)) := by
    apply e.injective
    rw [map_mul, map_mul, tensorUnitAlgEquivFin2_tmul_X_one, AlgEquiv.apply_symm_apply]
    rw [Subalgebra.mem_centralizer_iff] at hw
    exact hw (X R 0) rfl
  have hf_comm : ∀ q ∈ f.support,
      f q ∈ Subalgebra.centralizer R ({X R ()} : Set (WeylAlgebra R Unit)) := by
    intro q _
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    have hmul_left :
        equivFinsupp ((X R () ⊗ₜ[R] (1 : WeylAlgebra R Unit)) * t) q = X R () * f q := by
      conv_lhs => rw [hsum_t, Finset.mul_sum, map_sum]
      rw [hsum_apply]
      have hterm : ∀ r ∈ f.support,
          equivFinsupp ((X R () ⊗ₜ[R] (1 : WeylAlgebra R Unit)) *
            (f r ⊗ₜ[R] (X R () ^ r.1 * D R () ^ r.2))) q =
            if r = q then X R () * f r else 0 := by
        intro r _
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        exact hequiv_tmul (X R () * f r) r q
      rw [Finset.sum_congr rfl hterm]
      by_cases hq : q ∈ f.support
      · rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hrq; simp [hrq]
        · intro hnot; exact (hnot hq).elim
      · rw [Finsupp.notMem_support_iff.mp hq, mul_zero, Finset.sum_eq_zero]
        intro r hr
        have hrq : r ≠ q := fun h ↦ hq (h ▸ hr)
        simp [hrq]
    have hmul_right :
        equivFinsupp (t * (X R () ⊗ₜ[R] (1 : WeylAlgebra R Unit))) q = f q * X R () := by
      conv_lhs => rw [hsum_t, Finset.sum_mul, map_sum]
      rw [hsum_apply]
      have hterm : ∀ r ∈ f.support,
          equivFinsupp ((f r ⊗ₜ[R] (X R () ^ r.1 * D R () ^ r.2)) *
            (X R () ⊗ₜ[R] (1 : WeylAlgebra R Unit))) q =
            if r = q then f r * X R () else 0 := by
        intro r _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        exact hequiv_tmul (f r * X R ()) r q
      rw [Finset.sum_congr rfl hterm]
      by_cases hq : q ∈ f.support
      · rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hrq; simp [hrq]
        · intro hnot; exact (hnot hq).elim
      · rw [Finsupp.notMem_support_iff.mp hq, zero_mul, Finset.sum_eq_zero]
        intro r hr
        have hrq : r ≠ q := fun h ↦ hq (h ▸ hr)
        simp [hrq]
    rw [← hmul_left, ht_comm, hmul_right]
  -- Map `w = e t = ∑ q, e (f q ⊗ 1) * (X 1 ^ q.1 * D 1 ^ q.2)` into the target subalgebra.
  have hw_eq : w = ∑ q ∈ f.support,
      e (f q ⊗ₜ[R] 1) * (X R (1 : Fin 2) ^ q.1 * D R (1 : Fin 2) ^ q.2) := by
    conv_lhs => rw [← e.apply_symm_apply w]
    change e t = _
    rw [hsum_t, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    let ι₂ : WeylAlgebra R Unit →ₐ[R] WeylAlgebra R Unit ⊗[R] WeylAlgebra R Unit :=
      Algebra.TensorProduct.includeRight
    have hfac : f q ⊗ₜ[R] (X R () ^ q.1 * D R () ^ q.2) =
        (f q ⊗ₜ[R] (1 : WeylAlgebra R Unit)) * ι₂ (X R () ^ q.1 * D R () ^ q.2) := by
      simp only [ι₂, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hfac, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
    simp [ι₂, e]
  rw [hw_eq]
  refine Subalgebra.sum_mem _ fun q hq ↦ Subalgebra.mul_mem _ ?_ ?_
  · have hfq : f q ∈ Algebra.adjoin R ({X R (), D R () ^ p} : Set (WeylAlgebra R Unit)) := by
      rw [← centralizer_X_eq_adjoin_charP (R := R) (p := p)]
      exact hf_comm q hq
    let ι₁ : WeylAlgebra R Unit →ₐ[R] WeylAlgebra R (Fin 2) :=
      e.toAlgHom.comp Algebra.TensorProduct.includeLeft
    have himg : ι₁ (f q) ∈ Algebra.adjoin R
        ({X R (0 : Fin 2), D R (0 : Fin 2) ^ p, X R (1 : Fin 2), D R (1 : Fin 2)} :
          Set (WeylAlgebra R (Fin 2))) := by
      have hmap_mem : ι₁ (f q) ∈ (Algebra.adjoin R
          ({X R (), D R () ^ p} : Set (WeylAlgebra R Unit))).map ι₁ := ⟨f q, hfq, rfl⟩
      rw [AlgHom.map_adjoin] at hmap_mem
      refine Algebra.adjoin_mono ?_ hmap_mem
      rintro y ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl
      · simp [ι₁, e]
      · simp [ι₁, e, map_pow]
    exact himg
  · exact Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) q.1)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) q.2)

/-- Over any nontrivial commutative ring `R`, the centralizer of `X R 0` in the second Weyl
algebra `WeylAlgebra R (Fin 2)` is **not** commutative, since both `X R 1` and `D R 1` commute with
`X R 0` while `D R 1 * X R 1 - X R 1 * D R 1 = 1 ≠ 0`. -/
theorem not_commute_centralizer_X_fin2 [Nontrivial R] :
    ∃ x y : Subalgebra.centralizer R ({X R (0 : Fin 2)} : Set (WeylAlgebra R (Fin 2))),
      x * y ≠ y * x := by
  have hx1 : X R (1 : Fin 2) ∈
      Subalgebra.centralizer R ({X R (0 : Fin 2)} : Set (WeylAlgebra R (Fin 2))) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact commute_X (0 : Fin 2) (1 : Fin 2)
  have hd1 : D R (1 : Fin 2) ∈
      Subalgebra.centralizer R ({X R (0 : Fin 2)} : Set (WeylAlgebra R (Fin 2))) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact (commute_D_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)).symm
  refine ⟨⟨D R 1, hd1⟩, ⟨X R 1, hx1⟩, fun hcomm ↦ ?_⟩
  have hval : D R (1 : Fin 2) * X R (1 : Fin 2) = X R (1 : Fin 2) * D R (1 : Fin 2) :=
    congrArg Subtype.val hcomm
  rw [D_mul_X_self] at hval
  exact one_ne_zero (add_eq_left.mp hval)

end HigherRankFin2

end WeylAlgebra
