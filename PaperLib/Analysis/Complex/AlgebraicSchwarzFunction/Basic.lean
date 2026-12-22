module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Planar Real Algebraic Curves, Complexification, and Regular Points

This module develops the local algebraic and topological theory of planar real algebraic curves
`P(x, y) = 0`, their complexified equations `Q(z, w) = 0` via the Wirtinger change of variables
`x = (z + w) / 2`, `y = (z - w) / (2 * i)`, non-degenerate continua, and regular and singular
points.

## Main declarations

* `Complex.realPolyZeroLocus`, `Complex.realPolyZeroLocus_def`, `Complex.mem_realPolyZeroLocus`:
  zero locus `{z : ℂ | P(z.re, z.im) = 0}` of a bivariate real polynomial.
* `Complex.complexifyRealPoly`, `Complex.complexifyRealPoly_def`, `Complex.eval_complexifyRealPoly`,
  `Complex.complexifyRealPoly_injective`, `Complex.complexifyRealPoly_ne_zero`,
  `Complex.complexifyRealPoly_hermitian`: Wirtinger complexification `P(x, y) ↦ Q(z, w)`,
  evaluation along `w = conj z`, injectivity, and Hermitian symmetry.
* `Complex.toPolyInSecond`, `Complex.toPolyInFirst`, `Complex.eval_map_toPolyInSecond`,
  `Complex.eval_map_toPolyInFirst`: algebra equivalences `MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] ℂ[X][X]`
  separating the second or first variable.
* `Complex.natDegree_toPolyInSecond_complexifyRealPoly_pos`,
  `Complex.natDegree_toPolyInFirst_complexifyRealPoly_pos`: every non-constant real bivariate
  polynomial has strictly positive degree in both `z` and `w` after complexification.
* `Complex.exists_irreducible_dvd_eval_eq_zero`: an algebraic relation satisfied by a pair of
  holomorphic functions on a nonempty connected open set is already satisfied by an irreducible
  factor.
* `Complex.IsNonDegenerateContinuum`, `Complex.isNonDegenerateContinuum_def`,
  `Complex.IsNonDegenerateContinuum.uncountable`, `Complex.IsNonDegenerateContinuum.infinite`,
  `Complex.IsNonDegenerateContinuum.uncountable_inter_ball`,
  `Complex.IsNonDegenerateContinuum.accPt`: non-degenerate continua in `ℂ` are uncountable and
  meet every disc around any of their points in an uncountable set.
* `Complex.IsRegularPointOfRealPoly`, `Complex.isRegularPointOfRealPoly_def`,
  `Complex.eval_pderiv_one_complexifyRealPoly`,
  `Complex.eval_pderiv_one_complexifyRealPoly_ne_zero_iff`: regular points and the Wirtinger
  derivative identity.
* `Complex.finite_singularPoints_of_irreducible`: an irreducible planar real algebraic curve has
  only finitely many singular points.

## References

* Tuen-Wai Ng, Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in
  the plane*, arXiv:2204.06753 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Metric MvPolynomial Polynomial Set Topology
open scoped ComplexConjugate

section RealPolyComplexification

/-- The zero locus in `ℂ` of a real bivariate polynomial `P(x, y)`. -/
def realPolyZeroLocus (P : MvPolynomial (Fin 2) ℝ) : Set ℂ :=
  {z : ℂ | MvPolynomial.eval ![z.re, z.im] P = 0}

/-- Unfolded characterization of `realPolyZeroLocus`. -/
theorem realPolyZeroLocus_def (P : MvPolynomial (Fin 2) ℝ) :
    realPolyZeroLocus P = {z : ℂ | MvPolynomial.eval ![z.re, z.im] P = 0} :=
  rfl

@[simp, grind =]
theorem mem_realPolyZeroLocus {P : MvPolynomial (Fin 2) ℝ} {z : ℂ} :
    z ∈ realPolyZeroLocus P ↔ MvPolynomial.eval ![z.re, z.im] P = 0 :=
  Iff.rfl

/-- Complexification of a real bivariate polynomial `P(x, y)` into `Q(z, w) ∈ ℂ[z, w]` via the
Wirtinger substitution `x ↦ (z + w) / 2` and `y ↦ (z - w) / (2 * i)`. -/
noncomputable def complexifyRealPoly (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    ![(MvPolynomial.C (1 / 2 : ℂ)) * (MvPolynomial.X 0 + MvPolynomial.X 1),
      (MvPolynomial.C (1 / (2 * Complex.I) : ℂ)) * (MvPolynomial.X 0 - MvPolynomial.X 1)]
    (MvPolynomial.map Complex.ofRealHom P)

/-- Unfolded characterization of `complexifyRealPoly`. -/
theorem complexifyRealPoly_def (P : MvPolynomial (Fin 2) ℝ) :
    complexifyRealPoly P =
      MvPolynomial.aeval
        ![(MvPolynomial.C (1 / 2 : ℂ)) * (MvPolynomial.X 0 + MvPolynomial.X 1),
          (MvPolynomial.C (1 / (2 * Complex.I) : ℂ)) * (MvPolynomial.X 0 - MvPolynomial.X 1)]
        (MvPolynomial.map Complex.ofRealHom P) :=
  rfl

/-- Complexification as a ring homomorphism `ℝ[x, y] →+* ℂ[z, w]`. -/
noncomputable def complexifyRealPolyHom :
    MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.aeval
    ![(MvPolynomial.C (1 / 2 : ℂ)) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1),
      (MvPolynomial.C (1 / (2 * Complex.I) : ℂ)) *
        (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1)]).toRingHom.comp
    (MvPolynomial.map Complex.ofRealHom)

@[simp, grind =]
theorem complexifyRealPolyHom_apply (P : MvPolynomial (Fin 2) ℝ) :
    complexifyRealPolyHom P = complexifyRealPoly P :=
  rfl

@[simp, grind =]
theorem complexifyRealPoly_zero : complexifyRealPoly 0 = 0 :=
  complexifyRealPolyHom.map_zero

@[simp, grind =]
theorem complexifyRealPoly_one : complexifyRealPoly 1 = 1 :=
  complexifyRealPolyHom.map_one

@[simp, grind =]
theorem complexifyRealPoly_add (P₁ P₂ : MvPolynomial (Fin 2) ℝ) :
    complexifyRealPoly (P₁ + P₂) = complexifyRealPoly P₁ + complexifyRealPoly P₂ :=
  complexifyRealPolyHom.map_add P₁ P₂

@[simp, grind =]
theorem complexifyRealPoly_sub (P₁ P₂ : MvPolynomial (Fin 2) ℝ) :
    complexifyRealPoly (P₁ - P₂) = complexifyRealPoly P₁ - complexifyRealPoly P₂ :=
  complexifyRealPolyHom.map_sub P₁ P₂

@[simp, grind =]
theorem complexifyRealPoly_mul (P₁ P₂ : MvPolynomial (Fin 2) ℝ) :
    complexifyRealPoly (P₁ * P₂) = complexifyRealPoly P₁ * complexifyRealPoly P₂ :=
  complexifyRealPolyHom.map_mul P₁ P₂

@[simp, grind =]
theorem complexifyRealPoly_C (c : ℝ) :
    complexifyRealPoly (MvPolynomial.C c) = MvPolynomial.C (c : ℂ) := by
  simp [complexifyRealPoly]

@[simp, grind =]
theorem complexifyRealPoly_X_zero :
    complexifyRealPoly (MvPolynomial.X 0) =
      MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  simp [complexifyRealPoly]

@[simp, grind =]
theorem complexifyRealPoly_X_one :
    complexifyRealPoly (MvPolynomial.X 1) =
      MvPolynomial.C (1 / (2 * Complex.I) : ℂ) * (MvPolynomial.X 0 - MvPolynomial.X 1) := by
  simp [complexifyRealPoly]

/-- Evaluating `complexifyRealPoly P` at `(z, w)` equals evaluating `map ofRealHom P` at
`((z + w) / 2, (z - w) / (2 * i))`. -/
theorem eval_complexifyRealPoly_pair (P : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    MvPolynomial.eval ![z, w] (complexifyRealPoly P) =
      MvPolynomial.eval ![(z + w) / 2, (z - w) / (2 * Complex.I)]
        (MvPolynomial.map Complex.ofRealHom P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.eval ![z, w] (complexifyRealPoly (p * MvPolynomial.X 0)) =
        MvPolynomial.eval ![(z + w) / 2, (z - w) / (2 * Complex.I)]
          (MvPolynomial.map Complex.ofRealHom (p * MvPolynomial.X 0))
      simp [hp, div_eq_inv_mul]
    · change MvPolynomial.eval ![z, w] (complexifyRealPoly (p * MvPolynomial.X 1)) =
        MvPolynomial.eval ![(z + w) / 2, (z - w) / (2 * Complex.I)]
          (MvPolynomial.map Complex.ofRealHom (p * MvPolynomial.X 1))
      simp [hp, div_eq_inv_mul]

/-- Evaluating `complexifyRealPoly P` along the anti-diagonal `(z, conj z)` recovers `P(re z, im z)`
coerced to `ℂ`. -/
@[simp, grind =]
theorem eval_complexifyRealPoly (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    MvPolynomial.eval ![z, conj z] (complexifyRealPoly P) =
      (MvPolynomial.eval ![z.re, z.im] P : ℂ) := by
  rw [eval_complexifyRealPoly_pair]
  have h1 : (z + conj z) / 2 = (z.re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have h2 : (z - conj z) / (2 * Complex.I) = (z.im : ℂ) := by
    rw [Complex.sub_conj]
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    push_cast; field_simp [h2i]
  have hvec : ![(z + conj z) / 2, (z - conj z) / (2 * Complex.I)] =
      fun i : Fin 2 ↦ ((![z.re, z.im] i : ℝ) : ℂ) := by
    ext i; fin_cases i <;> simp [h1, h2]
  rw [hvec, MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ P (RingHom.id ℝ) Complex.ofRealHom ![z.re, z.im]).symm

/-- Inverse Wirtinger change of variables `z ↦ x + i * y`, `w ↦ x - i * y` on `ℂ[z, w]`. -/
private noncomputable def decomplexifyPoly :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C Complex.I * MvPolynomial.X 1,
      MvPolynomial.X (0 : Fin 2) - MvPolynomial.C Complex.I * MvPolynomial.X 1]

private lemma decomplexifyPoly_complexifyRealPoly (P : MvPolynomial (Fin 2) ℝ) :
    decomplexifyPoly (complexifyRealPoly P) = MvPolynomial.map Complex.ofRealHom P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [decomplexifyPoly]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change decomplexifyPoly (complexifyRealPoly (p * MvPolynomial.X 0)) =
        MvPolynomial.map Complex.ofRealHom (p * MvPolynomial.X 0)
      rw [complexifyRealPoly_mul, map_mul, hp, map_mul, MvPolynomial.map_X]
      congr 1
      rw [complexifyRealPoly_X_zero]
      simp only [decomplexifyPoly, map_mul, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
      have hsum : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C Complex.I * MvPolynomial.X 1) +
          (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) =
          MvPolynomial.C (2 : ℂ) * MvPolynomial.X 0 := by
        rw [map_ofNat]; ring
      rw [hsum, ← mul_assoc, ← map_mul]
      norm_num
    · change decomplexifyPoly (complexifyRealPoly (p * MvPolynomial.X 1)) =
        MvPolynomial.map Complex.ofRealHom (p * MvPolynomial.X 1)
      rw [complexifyRealPoly_mul, map_mul, hp, map_mul, MvPolynomial.map_X]
      congr 1
      rw [complexifyRealPoly_X_one]
      simp only [decomplexifyPoly, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hdiff : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C Complex.I * MvPolynomial.X 1) -
          (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) =
          MvPolynomial.C (2 * Complex.I) * MvPolynomial.X 1 := by
        rw [map_mul, map_ofNat]; ring
      rw [hdiff, ← mul_assoc, ← map_mul, one_div_mul_cancel h2i, map_one, one_mul]

/-- Complexification `P ↦ complexifyRealPoly P` is injective. -/
theorem complexifyRealPoly_injective : Function.Injective complexifyRealPoly := by
  intro P₁ P₂ h
  have hmap : MvPolynomial.map Complex.ofRealHom P₁ = MvPolynomial.map Complex.ofRealHom P₂ := by
    rw [← decomplexifyPoly_complexifyRealPoly P₁, ← decomplexifyPoly_complexifyRealPoly P₂, h]
  exact MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective hmap

/-- The complexification of a nonzero real polynomial is nonzero. -/
theorem complexifyRealPoly_ne_zero {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) :
    complexifyRealPoly P ≠ 0 :=
  fun h ↦ hP (complexifyRealPoly_injective (by simpa using h))

/-- Hermitian involution on `ℂ[z, w]` swapping the two variables and conjugating coefficients. -/
noncomputable def hermitianInvolution (Q : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.map (starRingEnd ℂ) Q)

/-- Unfolded characterization of `hermitianInvolution`. -/
theorem hermitianInvolution_def (Q : MvPolynomial (Fin 2) ℂ) :
    hermitianInvolution Q =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.map (starRingEnd ℂ) Q) :=
  rfl

@[simp, grind =]
theorem hermitianInvolution_eval (Q : MvPolynomial (Fin 2) ℂ) (z w : ℂ) :
    MvPolynomial.eval ![z, w] (hermitianInvolution Q) =
      conj (MvPolynomial.eval ![conj w, conj z] Q) := by
  rw [hermitianInvolution_def, MvPolynomial.eval_rename, MvPolynomial.eval_map]
  have hcomp : ![z, w] ∘ (Equiv.swap (0 : Fin 2) 1) =
      fun i ↦ starRingEnd ℂ (![conj w, conj z] i) := by
    ext i; fin_cases i <;> simp
  rw [hcomp]
  exact (MvPolynomial.hom_eval₂ Q (RingHom.id ℂ) (starRingEnd ℂ) ![conj w, conj z]).symm

/-- `complexifyRealPoly P` is invariant under the Hermitian involution (conjugating coefficients
and swapping `z` and `w`). -/
@[simp, grind =]
theorem complexifyRealPoly_hermitian (P : MvPolynomial (Fin 2) ℝ) :
    hermitianInvolution (complexifyRealPoly P) = complexifyRealPoly P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [hermitianInvolution_def]
  | add p q hp hq =>
    simp only [complexifyRealPoly_add, hermitianInvolution_def, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [complexifyRealPoly_mul, hermitianInvolution_def, map_mul] at hp ⊢
    rw [hp]
    congr 1
    fin_cases i
    · change (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
        ((MvPolynomial.map (starRingEnd ℂ)) (complexifyRealPoly (MvPolynomial.X 0))) =
        complexifyRealPoly (MvPolynomial.X 0)
      rw [complexifyRealPoly_X_zero]
      have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
      simp only [map_mul, MvPolynomial.map_C, map_add, MvPolynomial.map_X, MvPolynomial.rename_C,
        MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, hhalf, add_comm]
    · change (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
        ((MvPolynomial.map (starRingEnd ℂ)) (complexifyRealPoly (MvPolynomial.X 1))) =
        complexifyRealPoly (MvPolynomial.X 1)
      rw [complexifyRealPoly_X_one]
      have hconj : (starRingEnd ℂ) (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
        simp [map_mul, map_ofNat, Complex.conj_I]
      simp only [map_mul, MvPolynomial.map_C, map_sub, MvPolynomial.map_X, MvPolynomial.rename_C,
        MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, hconj, map_neg]
      ring

/-- Algebra equivalence `MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] ℂ[X][X]` viewing the second variable (`X 1`)
as the outer polynomial indeterminate and the first variable (`X 0`) as the coefficient variable. -/
noncomputable def toPolyInSecond :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  ((MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv ℂ 1)).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))

/-- Algebra equivalence `MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] ℂ[X][X]` viewing the first variable (`X 0`)
as the outer polynomial indeterminate and the second variable (`X 1`) as the coefficient
variable. -/
noncomputable def toPolyInFirst :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (MvPolynomial.finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))

/-- Unfolded characterization of `toPolyInSecond`. -/
theorem toPolyInSecond_def :
    toPolyInSecond =
      ((MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans
        (MvPolynomial.finSuccEquiv ℂ 1)).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))) :=
  rfl

/-- Unfolded characterization of `toPolyInFirst`. -/
theorem toPolyInFirst_def :
    toPolyInFirst =
      (MvPolynomial.finSuccEquiv ℂ 1).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))) :=
  rfl

@[simp, grind =]
theorem toPolyInFirst_C (c : ℂ) :
    toPolyInFirst (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simp [toPolyInFirst_def, MvPolynomial.finSuccEquiv_apply]

@[simp, grind =]
theorem toPolyInFirst_X_zero :
    toPolyInFirst (MvPolynomial.X 0) = Polynomial.X := by
  rw [toPolyInFirst_def, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]; simp

@[simp, grind =]
theorem toPolyInFirst_X_one :
    toPolyInFirst (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  rw [toPolyInFirst_def, AlgEquiv.trans_apply]
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1, MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv]

@[simp, grind =]
theorem toPolyInSecond_C (c : ℂ) :
    toPolyInSecond (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simp [toPolyInSecond_def, MvPolynomial.finSuccEquiv_apply]

@[simp, grind =]
theorem toPolyInSecond_X_zero :
    toPolyInSecond (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  rw [toPolyInSecond_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left]
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1, MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv]

@[simp, grind =]
theorem toPolyInSecond_X_one :
    toPolyInSecond (MvPolynomial.X 1) = Polynomial.X := by
  rw [toPolyInSecond_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_right,
    MvPolynomial.finSuccEquiv_X_zero]; simp

/-- Evaluating `toPolyInSecond Q` at `z` in the coefficients and then at `w` equals
`MvPolynomial.eval ![z, w] Q`. -/
@[simp, grind =]
theorem eval_map_toPolyInSecond (Q : MvPolynomial (Fin 2) ℂ) (z w : ℂ) :
    ((toPolyInSecond Q).map (Polynomial.evalRingHom z)).eval w =
      MvPolynomial.eval ![z, w] Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change ((toPolyInSecond (p * MvPolynomial.X 0)).map (Polynomial.evalRingHom z)).eval w =
        MvPolynomial.eval ![z, w] (p * MvPolynomial.X 0)
      simp [hp]
    · change ((toPolyInSecond (p * MvPolynomial.X 1)).map (Polynomial.evalRingHom z)).eval w =
        MvPolynomial.eval ![z, w] (p * MvPolynomial.X 1)
      simp [hp]

/-- Evaluating `toPolyInFirst Q` at `w` in the coefficients and then at `z` equals
`MvPolynomial.eval ![z, w] Q`. -/
@[simp, grind =]
theorem eval_map_toPolyInFirst (Q : MvPolynomial (Fin 2) ℂ) (z w : ℂ) :
    ((toPolyInFirst Q).map (Polynomial.evalRingHom w)).eval z =
      MvPolynomial.eval ![z, w] Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change ((toPolyInFirst (p * MvPolynomial.X 0)).map (Polynomial.evalRingHom w)).eval z =
        MvPolynomial.eval ![z, w] (p * MvPolynomial.X 0)
      simp [hp]
    · change ((toPolyInFirst (p * MvPolynomial.X 1)).map (Polynomial.evalRingHom w)).eval z =
        MvPolynomial.eval ![z, w] (p * MvPolynomial.X 1)
      simp [hp]

/-- Evaluating the `w`-derivative of `toPolyInSecond Q` recovers `MvPolynomial.pderiv 1 Q`. -/
theorem eval_derivative_map_toPolyInSecond (Q : MvPolynomial (Fin 2) ℂ) (z w : ℂ) :
    (Polynomial.derivative ((toPolyInSecond Q).map (Polynomial.evalRingHom z))).eval w =
      MvPolynomial.eval ![z, w] (MvPolynomial.pderiv 1 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add]
    rw [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change (Polynomial.derivative ((toPolyInSecond (p * MvPolynomial.X 0)).map
        (Polynomial.evalRingHom z))).eval w =
        MvPolynomial.eval ![z, w] (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))
      simp only [map_mul, toPolyInSecond_X_zero, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.derivative_mul,
        Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Derivation.leibniz, MvPolynomial.pderiv_X,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.eval_X, Matrix.cons_val_zero, smul_eq_mul, zero_add]
      rw [hp]; ring
    · change (Polynomial.derivative ((toPolyInSecond (p * MvPolynomial.X 1)).map
        (Polynomial.evalRingHom z))).eval w =
        MvPolynomial.eval ![z, w] (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))
      simp only [map_mul, toPolyInSecond_X_one, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Derivation.leibniz, MvPolynomial.pderiv_X,
        Pi.single_eq_same, map_add, MvPolynomial.eval_X, Matrix.cons_val_one, smul_eq_mul]
      rw [hp, eval_map_toPolyInSecond]
      change MvPolynomial.eval ![z, w] (MvPolynomial.pderiv 1 p) * w +
        MvPolynomial.eval ![z, w] p =
        MvPolynomial.eval ![z, w] p + w * MvPolynomial.eval ![z, w] (MvPolynomial.pderiv 1 p)
      ring

private lemma natDegree_toPolyInSecond_hermitian (Q : MvPolynomial (Fin 2) ℂ) :
    (toPolyInSecond (hermitianInvolution Q)).natDegree = (toPolyInFirst Q).natDegree := by
  have hrel : toPolyInSecond (hermitianInvolution Q) =
      (toPolyInFirst Q).map (Polynomial.mapRingHom (starRingEnd ℂ)) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [hermitianInvolution_def]
    | add p q hp hq =>
      simp only [hermitianInvolution_def, map_add, Polynomial.map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [hermitianInvolution_def, map_mul, Polynomial.map_mul] at hp ⊢
      rw [hp]; congr 1; fin_cases i
      · change toPolyInSecond ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
          ((MvPolynomial.map (starRingEnd ℂ)) (MvPolynomial.X 0))) =
          Polynomial.map (Polynomial.mapRingHom (starRingEnd ℂ)) (toPolyInFirst (MvPolynomial.X 0))
        simp
      · change toPolyInSecond ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
          ((MvPolynomial.map (starRingEnd ℂ)) (MvPolynomial.X 1))) =
          Polynomial.map (Polynomial.mapRingHom (starRingEnd ℂ)) (toPolyInFirst (MvPolynomial.X 1))
        simp
  rw [hrel]
  exact Polynomial.natDegree_map_eq_of_injective
    (Polynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective) _

private lemma mem_range_C_of_natDegree_toPolyInSecond_eq_zero_and_first
    {Q : MvPolynomial (Fin 2) ℂ}
    (h2 : (toPolyInSecond Q).natDegree = 0)
    (h1 : (toPolyInFirst Q).natDegree = 0) :
    ∃ c : ℂ, Q = MvPolynomial.C c := by
  set p : Polynomial ℂ := (toPolyInSecond Q).coeff 0
  have hp : toPolyInSecond Q = Polynomial.C p := Polynomial.eq_C_of_natDegree_eq_zero h2
  have hp0 : p.natDegree = 0 := by
    by_contra hne
    have hQ : Q = toPolyInSecond.symm (Polynomial.C p) := by rw [← hp, AlgEquiv.symm_apply_apply]
    have hfirst : toPolyInFirst Q = Polynomial.map Polynomial.C p := by
      rw [hQ]; clear hQ hp h2 h1 hne
      induction p using Polynomial.induction_on' with
      | add r s hr hs => simp [map_add, hr, hs]
      | monomial n a =>
        have hsymm : toPolyInSecond.symm (Polynomial.C (Polynomial.monomial n a)) =
            MvPolynomial.C a * MvPolynomial.X 0 ^ n := by
          apply toPolyInSecond.injective
          rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, toPolyInSecond_C, toPolyInSecond_X_zero,
            ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rw [hsymm]; simp [Polynomial.C_mul_X_pow_eq_monomial]
    have hdeg1 : (toPolyInFirst Q).natDegree = p.natDegree := by
      rw [hfirst]; exact Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective p
    omega
  have hc : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
  refine ⟨p.coeff 0, toPolyInSecond.injective ?_⟩
  rw [hp, toPolyInSecond_C]
  exact congrArg Polynomial.C hc

/-- Every non-constant real bivariate polynomial has strictly positive `w`-degree after
complexification, by Hermitian symmetry. -/
theorem natDegree_toPolyInSecond_complexifyRealPoly_pos {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∉ Set.range MvPolynomial.C) :
    0 < (toPolyInSecond (complexifyRealPoly P)).natDegree := by
  by_contra h
  have h2 : (toPolyInSecond (complexifyRealPoly P)).natDegree = 0 := by omega
  have h1 : (toPolyInFirst (complexifyRealPoly P)).natDegree = 0 := by
    rw [← natDegree_toPolyInSecond_hermitian, complexifyRealPoly_hermitian, h2]
  obtain ⟨c, hc⟩ := mem_range_C_of_natDegree_toPolyInSecond_eq_zero_and_first h2 h1
  have hcre : c = (c.re : ℂ) := by
    have h0 := eval_complexifyRealPoly P 0
    rw [hc, MvPolynomial.eval_C] at h0; rw [h0]; simp
  have hPeq : P = MvPolynomial.C c.re := complexifyRealPoly_injective (by
    rw [hc, complexifyRealPoly_C, ← hcre])
  exact hP ⟨c.re, hPeq.symm⟩

/-- Every non-constant real bivariate polynomial has strictly positive `z`-degree after
complexification. -/
theorem natDegree_toPolyInFirst_complexifyRealPoly_pos {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∉ Set.range MvPolynomial.C) :
    0 < (toPolyInFirst (complexifyRealPoly P)).natDegree := by
  rw [← natDegree_toPolyInSecond_hermitian, complexifyRealPoly_hermitian]
  exact natDegree_toPolyInSecond_complexifyRealPoly_pos hP

/-- If a nonzero bivariate complex polynomial `Q` vanishes along a pair `(f, g)` of analytic
functions on a nonempty connected open set `N`, then some irreducible factor `Q₀ ∣ Q` already
vanishes along `(f, g)` on `N`. -/
theorem exists_irreducible_dvd_eval_eq_zero {Q : MvPolynomial (Fin 2) ℂ} (hQ : Q ≠ 0)
    {N : Set ℂ} (hNo : IsOpen N) (hNc : IsConnected N)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f N) (hg : AnalyticOnNhd ℂ g N)
    (hvan : ∀ z ∈ N, MvPolynomial.eval ![f z, g z] Q = 0) :
    ∃ Q₀ : MvPolynomial (Fin 2) ℂ, Irreducible Q₀ ∧ Q₀ ∣ Q ∧
      ∀ z ∈ N, MvPolynomial.eval ![f z, g z] Q₀ = 0 := by
  classical
  have han : ∀ R : MvPolynomial (Fin 2) ℂ,
      AnalyticOnNhd ℂ (fun z ↦ MvPolynomial.eval ![f z, g z] R) N := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C c => simpa using analyticOnNhd_const (v := c) (s := N)
    | add p q hp hq => intro z hz; simpa only [map_add] using (hp z hz).fun_add (hq z hz)
    | mul_X p i hp =>
      intro z hz; fin_cases i
      · have hfun : (fun u ↦ MvPolynomial.eval ![f u, g u] (p * MvPolynomial.X 0)) =
            fun u ↦ MvPolynomial.eval ![f u, g u] p * f u := by ext u; simp
        change AnalyticAt ℂ (fun u ↦ MvPolynomial.eval ![f u, g u] (p * MvPolynomial.X 0)) z
        rw [hfun]; exact (hp z hz).fun_mul (hf z hz)
      · have hfun : (fun u ↦ MvPolynomial.eval ![f u, g u] (p * MvPolynomial.X 1)) =
            fun u ↦ MvPolynomial.eval ![f u, g u] p * g u := by ext u; simp
        change AnalyticAt ℂ (fun u ↦ MvPolynomial.eval ![f u, g u] (p * MvPolynomial.X 1)) z
        rw [hfun]; exact (hp z hz).fun_mul (hg z hz)
  obtain ⟨factors, hfactors_irr, hfactors_prod⟩ :=
    UniqueFactorizationMonoid.exists_prime_factors Q hQ
  have hprod_van : ∀ z ∈ N, ∏ p ∈ factors.toFinset, MvPolynomial.eval ![f z, g z] p = 0 := by
    intro z hz
    obtain ⟨u, hu⟩ := hfactors_prod
    have hprod0 : (factors.map (fun p ↦ MvPolynomial.eval ![f z, g z] p)).prod = 0 := by
      have h1 := hvan z hz
      rw [← hu, MvPolynomial.eval_mul] at h1
      have hu_ne : MvPolynomial.eval ![f z, g z] (u : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
        obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
        rw [hceq, MvPolynomial.eval_C]; exact hcu.ne_zero
      simpa [map_multiset_prod] using (mul_eq_zero.mp h1).resolve_right hu_ne
    obtain ⟨p, hp_mem, hp0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hp_mem) hp0
  have hex : ∃ p ∈ factors.toFinset, ∀ z ∈ N, MvPolynomial.eval ![f z, g z] p = 0 := by
    by_contra hnone; push Not at hnone
    have hstep : ∀ s : Finset (MvPolynomial (Fin 2) ℂ),
        (∀ p ∈ s, ∃ z ∈ N, MvPolynomial.eval ![f z, g z] p ≠ 0) →
        ∃ z ∈ N, ∏ p ∈ s, MvPolynomial.eval ![f z, g z] p ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; obtain ⟨z₀, hz₀⟩ := hNc.nonempty; exact ⟨z₀, hz₀, by simp⟩
      | @insert a s has ih =>
        intro hs
        obtain ⟨z₁, hz₁N, hz₁ne⟩ := ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
        obtain ⟨z₂, hz₂N, hz₂ne⟩ := hs a (Finset.mem_insert_self a s)
        have hps : AnalyticOnNhd ℂ (fun z ↦ ∏ p ∈ s, MvPolynomial.eval ![f z, g z] p) N :=
          fun z hz ↦ Finset.analyticAt_fun_prod _ (fun p _ ↦ han p z hz)
        have hprod_not_zero : ∃ z ∈ N,
            MvPolynomial.eval ![f z, g z] a * ∏ p ∈ s, MvPolynomial.eval ![f z, g z] p ≠ 0 := by
          by_contra hall; push Not at hall
          have ha_ev0 : ∀ᶠ z in 𝓝 z₁, MvPolynomial.eval ![f z, g z] a = 0 := by
            filter_upwards [(hps z₁ hz₁N).continuousAt.eventually_ne hz₁ne, hNo.mem_nhds hz₁N]
              with z hzs hzN
            exact (mul_eq_zero.mp (hall z hzN)).resolve_right hzs
          exact hz₂ne
            ((han a).eqOn_zero_of_preconnected_of_eventuallyEq_zero hNc.isPreconnected hz₁N ha_ev0
              hz₂N)
        obtain ⟨z, hzN, hzne⟩ := hprod_not_zero
        exact ⟨z, hzN, by simpa [Finset.prod_insert has] using hzne⟩
    obtain ⟨z, hzN, hzne⟩ := hstep factors.toFinset hnone
    exact hzne (hprod_van z hzN)
  obtain ⟨Q₀, hQ₀_mem, hQ₀_van⟩ := hex
  have hQ₀_mem' : Q₀ ∈ factors := Multiset.mem_toFinset.mp hQ₀_mem
  exact ⟨Q₀, (hfactors_irr Q₀ hQ₀_mem').irreducible,
    (Multiset.dvd_prod hQ₀_mem').trans hfactors_prod.dvd, hQ₀_van⟩

end RealPolyComplexification

section NonDegenerateContinuum

/-- A non-degenerate continuum in `ℂ` is a compact, connected subset with at least two points. -/
def IsNonDegenerateContinuum (A : Set ℂ) : Prop :=
  IsCompact A ∧ IsConnected A ∧ A.Nontrivial

/-- Unfolded characterization of `IsNonDegenerateContinuum`. -/
theorem isNonDegenerateContinuum_def (A : Set ℂ) :
    IsNonDegenerateContinuum A ↔ IsCompact A ∧ IsConnected A ∧ A.Nontrivial :=
  Iff.rfl

/-- Every non-degenerate continuum in `ℂ` is uncountable. -/
theorem IsNonDegenerateContinuum.uncountable {A : Set ℂ} (hA : IsNonDegenerateContinuum A) :
    ¬ A.Countable := by
  obtain ⟨-, hAc, a, ha, b, hb, hab⟩ := hA
  have hdist_pos : 0 < dist a b := dist_pos.mpr hab
  have hIcc : Set.Icc (0 : ℝ) (dist a b) ⊆ (fun x ↦ dist a x) '' A := by
    intro t ht
    have hcont : ContinuousOn (fun x : ℂ ↦ dist a x) A :=
      (continuous_const.dist continuous_id).continuousOn
    exact hAc.isPreconnected.intermediate_value ha hb hcont (by simpa [dist_self a] using ht)
  intro hcount
  exact not_le_of_gt hdist_pos (Cardinal.Real.Icc_countable_iff.mp ((hcount.image _).mono hIcc))

/-- Every non-degenerate continuum in `ℂ` is infinite. -/
theorem IsNonDegenerateContinuum.infinite {A : Set ℂ} (hA : IsNonDegenerateContinuum A) :
    A.Infinite :=
  fun hfin ↦ hA.uncountable hfin.countable

/-- A non-degenerate continuum intersects every open disc centered at one of its points in an
uncountable set. -/
theorem IsNonDegenerateContinuum.uncountable_inter_ball {A : Set ℂ}
    (hA : IsNonDegenerateContinuum A) {z₀ : ℂ} (hz₀ : z₀ ∈ A) {r : ℝ} (hr : 0 < r) :
    ¬ (A ∩ Metric.ball z₀ r).Countable := by
  obtain ⟨-, hAc, a, ha, b, hb, hab⟩ := hA
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ A, w ≠ z₀ := by
    by_cases h : a = z₀
    · exact ⟨b, hb, h ▸ hab.symm⟩
    · exact ⟨a, ha, h⟩
  set ρ : ℝ := min (r / 2) (dist z₀ w)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) (dist_pos.mpr hwz.symm)
  have hρ_lt_r : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hIcc : Set.Icc (0 : ℝ) ρ ⊆ (fun x ↦ dist z₀ x) '' (A ∩ Metric.ball z₀ r) := by
    intro t ht
    have hcont : ContinuousOn (fun x : ℂ ↦ dist z₀ x) A :=
      (continuous_const.dist continuous_id).continuousOn
    obtain ⟨x, hxA, hxt⟩ := hAc.isPreconnected.intermediate_value hz₀ hw hcont
      ⟨by rw [dist_self]; exact ht.1, ht.2.trans (min_le_right _ _)⟩
    dsimp only at hxt
    exact ⟨x, ⟨hxA, by rw [Metric.mem_ball, dist_comm, hxt]; exact ht.2.trans_lt hρ_lt_r⟩, hxt⟩
  intro hcount
  exact not_le_of_gt hρ_pos (Cardinal.Real.Icc_countable_iff.mp ((hcount.image _).mono hIcc))

/-- Every point of a non-degenerate continuum is an accumulation point of the continuum. -/
theorem IsNonDegenerateContinuum.accPt {A : Set ℂ} (hA : IsNonDegenerateContinuum A)
    {z₀ : ℂ} (hz₀ : z₀ ∈ A) : AccPt z₀ (Filter.principal A) := by
  rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hne : ((A ∩ Metric.ball z₀ ε) \ {z₀}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hA.uncountable_inter_ball hz₀ hε ((Set.countable_singleton z₀).mono hempty)
  obtain ⟨w, ⟨hwA, hwball⟩, hwne⟩ := hne
  exact ⟨w, hball hwball, hwA, hwne⟩

end NonDegenerateContinuum

section RegularPoints

/-- A point `z ∈ ℂ` is a regular point of a real bivariate polynomial `P(x, y)` if `P(x, y) = 0`
and at least one of the partial derivatives `∂P/∂x`, `∂P/∂y` does not vanish at `(z.re, z.im)`. -/
def IsRegularPointOfRealPoly (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) : Prop :=
  MvPolynomial.eval ![z.re, z.im] P = 0 ∧
    (MvPolynomial.eval ![z.re, z.im] (MvPolynomial.pderiv 0 P) ≠ 0 ∨
      MvPolynomial.eval ![z.re, z.im] (MvPolynomial.pderiv 1 P) ≠ 0)

/-- Unfolded characterization of `IsRegularPointOfRealPoly`. -/
theorem isRegularPointOfRealPoly_def (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    IsRegularPointOfRealPoly P z ↔
      MvPolynomial.eval ![z.re, z.im] P = 0 ∧
        (MvPolynomial.eval ![z.re, z.im] (MvPolynomial.pderiv 0 P) ≠ 0 ∨
          MvPolynomial.eval ![z.re, z.im] (MvPolynomial.pderiv 1 P) ≠ 0) :=
  Iff.rfl

/-- Wirtinger derivative identity for `complexifyRealPoly P` with respect to the second variable:
`(∂Q/∂w)(z, conj z) = (1 / 2) * (P_x(x, y) + i * P_y(x, y))`. -/
theorem eval_pderiv_one_complexifyRealPoly (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    MvPolynomial.eval ![z, conj z] (MvPolynomial.pderiv 1 (complexifyRealPoly P)) =
      (1 / 2 : ℂ) * ((MvPolynomial.eval ![z.re, z.im] (MvPolynomial.pderiv 0 P) : ℂ) +
        Complex.I * (MvPolynomial.eval ![z.re, z.im] (MvPolynomial.pderiv 1 P) : ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [complexifyRealPoly_add, map_add, hp, hq]; push_cast; ring
  | mul_X p i hp =>
    have h2i : (1 / (2 * Complex.I) : ℂ) * (-1) = (1 / 2 : ℂ) * Complex.I := by
      have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hne]; simp [Complex.I_sq]
    have hdx0 : MvPolynomial.eval ![z, conj z]
        (MvPolynomial.pderiv 1 (complexifyRealPoly (MvPolynomial.X 0))) = 1 / 2 := by
      rw [complexifyRealPoly_X_zero]; simp [Derivation.leibniz, MvPolynomial.pderiv_X]
    have hdx1 : MvPolynomial.eval ![z, conj z]
        (MvPolynomial.pderiv 1 (complexifyRealPoly (MvPolynomial.X 1))) = (1 / 2) * Complex.I := by
      rw [complexifyRealPoly_X_one]
      have hsub : MvPolynomial.pderiv 1
          (MvPolynomial.C (1 / (2 * Complex.I) : ℂ) *
            (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1)) =
          MvPolynomial.C (1 / (2 * Complex.I) : ℂ) * (-1) := by
        simp [Derivation.leibniz, MvPolynomial.pderiv_X]
      rw [hsub]; simpa using h2i
    fin_cases i
    · change MvPolynomial.eval ![z, conj z]
        (MvPolynomial.pderiv 1 (complexifyRealPoly (p * MvPolynomial.X 0))) =
        (1 / 2 : ℂ) * ((MvPolynomial.eval ![z.re, z.im]
          (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0)) : ℂ) +
          Complex.I * (MvPolynomial.eval ![z.re, z.im]
            (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0)) : ℂ))
      rw [complexifyRealPoly_mul, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
      simp only [map_add, map_mul, smul_eq_mul, eval_complexifyRealPoly, hdx0, hp,
        MvPolynomial.pderiv_X, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_one, mul_zero, zero_add, MvPolynomial.eval_X, Matrix.cons_val_zero]
      push_cast; ring
    · change MvPolynomial.eval ![z, conj z]
        (MvPolynomial.pderiv 1 (complexifyRealPoly (p * MvPolynomial.X 1))) =
        (1 / 2 : ℂ) * ((MvPolynomial.eval ![z.re, z.im]
          (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1)) : ℂ) +
          Complex.I * (MvPolynomial.eval ![z.re, z.im]
            (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1)) : ℂ))
      rw [complexifyRealPoly_mul, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
      simp only [map_add, map_mul, smul_eq_mul, eval_complexifyRealPoly, hdx1, hp,
        MvPolynomial.pderiv_X, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_one, mul_zero, zero_add, MvPolynomial.eval_X, Matrix.cons_val_one]
      push_cast; ring

/-- At a point `z ∈ realPolyZeroLocus P`, the Wirtinger derivative `(∂Q/∂w)(z, conj z)` is
nonzero if and only if `z` is a regular point of `P`. -/
theorem eval_pderiv_one_complexifyRealPoly_ne_zero_iff {P : MvPolynomial (Fin 2) ℝ}
    {z : ℂ} (hz : z ∈ realPolyZeroLocus P) :
    MvPolynomial.eval ![z, conj z] (MvPolynomial.pderiv 1 (complexifyRealPoly P)) ≠ 0 ↔
      IsRegularPointOfRealPoly P z := by
  rw [eval_pderiv_one_complexifyRealPoly, isRegularPointOfRealPoly_def]
  have hz' : MvPolynomial.eval ![z.re, z.im] P = 0 := hz
  simp only [hz', true_and]
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  rw [mul_ne_zero_iff, and_iff_right hhalf]
  constructor
  · intro h; by_contra hboth; push Not at hboth; exact h (by simp [hboth.1, hboth.2])
  · intro h hzero
    have hre : MvPolynomial.eval ![z.re, z.im] (MvPolynomial.pderiv 0 P) = 0 := by
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re]
        using congrArg Complex.re hzero
    have him : MvPolynomial.eval ![z.re, z.im] (MvPolynomial.pderiv 1 P) = 0 := by
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Complex.zero_im]
        using congrArg Complex.im hzero
    exact h.elim (fun h0 ↦ h0 hre) (fun h1 ↦ h1 him)

private lemma exists_nonzero_poly_vanishing_at_common_roots
    {P' G' : Polynomial (Polynomial ℝ)} (hP' : Irreducible P') (hnd : ¬ P' ∣ G') :
    ∃ r : Polynomial ℝ, r ≠ 0 ∧ ∀ y x : ℝ,
      (P'.map (Polynomial.evalRingHom y)).eval x = 0 →
      (G'.map (Polynomial.evalRingHom y)).eval x = 0 →
      r.eval y = 0 := by
  classical
  let ι : Polynomial ℝ →+* FractionRing (Polynomial ℝ) :=
    algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  have hι_inj : Function.Injective ι :=
    IsFractionRing.injective (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  by_cases hdeg : P'.natDegree = 0
  · set c : Polynomial ℝ := P'.coeff 0
    have hc : P' = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0 : c ≠ 0 := fun h0 ↦ hP'.ne_zero (by rw [hc, h0, Polynomial.C_0])
    exact ⟨c, hc0, fun y _ hPx _ ↦ by simpa [hc] using hPx⟩
  · have hprim : P'.IsPrimitive := hP'.isPrimitive hdeg
    have hPirrK : Irreducible (P'.map ι) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map).mp hP'
    have hnotdvdK : ¬ (P'.map ι) ∣ (G'.map ι) := fun hd ↦
      hnd ((hprim.dvd_iff_fraction_map_dvd_fraction_map (K := FractionRing (Polynomial ℝ))).mpr hd)
    obtain ⟨A, B, hAB⟩ := (hPirrK.isCoprime_or_dvd (G'.map ι)).resolve_right hnotdvdK
    have hex_denom : ∀ f : Polynomial (FractionRing (Polynomial ℝ)),
        ∃ (d : Polynomial ℝ) (f₀ : Polynomial (Polynomial ℝ)),
          d ≠ 0 ∧ f₀.map ι = Polynomial.C (ι d) * f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨d₁, p₀, hd₁, hp₀⟩ := hp; obtain ⟨d₂, q₀, hd₂, hq₀⟩ := hq
        refine ⟨d₁ * d₂, Polynomial.C d₂ * p₀ + Polynomial.C d₁ * q₀, mul_ne_zero hd₁ hd₂, ?_⟩
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp₀, hq₀, map_mul]
        ring
      | monomial n a =>
        obtain ⟨num, den, hden_mem, hfrac⟩ := IsFractionRing.div_surjective (A := Polynomial ℝ) a
        have hden : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden_mem
        refine ⟨den, Polynomial.monomial n num, hden, ?_⟩
        rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, ← hfrac]; congr 1
        exact (mul_div_cancel₀ (ι num) ((map_ne_zero_iff ι hι_inj).mpr hden)).symm
    obtain ⟨d₁, A₀, hd₁, hA₀⟩ := hex_denom A
    obtain ⟨d₂, B₀, hd₂, hB₀⟩ := hex_denom B
    have hbezout_K :
        (Polynomial.C d₂ * A₀ * P' + Polynomial.C d₁ * B₀ * G').map ι =
          (Polynomial.C (d₁ * d₂)).map ι := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA₀, hB₀, map_mul]
      have h1 : Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * A) * P'.map ι +
          Polynomial.C (ι d₁) * (Polynomial.C (ι d₂) * B) * G'.map ι =
          Polynomial.C (ι d₁ * ι d₂) * (A * P'.map ι + B * G'.map ι) := by
        rw [Polynomial.C_mul]; ring
      rw [h1, hAB, mul_one, Polynomial.C_mul]
    have hbezout : Polynomial.C d₂ * A₀ * P' + Polynomial.C d₁ * B₀ * G' =
        Polynomial.C (d₁ * d₂) := Polynomial.map_injective ι hι_inj hbezout_K
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, fun y x hPx hGx ↦ ?_⟩
    have hev := congrArg (fun F : Polynomial (Polynomial ℝ) ↦
      (F.map (Polynomial.evalRingHom y)).eval x) hbezout
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.coe_evalRingHom, hPx, hGx, mul_zero, add_zero] at hev
    rw [Polynomial.eval_mul]; exact hev.symm

private lemma finite_common_zeros_of_irreducible_mvPoly {P G : MvPolynomial (Fin 2) ℝ}
    (hP : Irreducible P) (hnotdvd : ¬ P ∣ G) :
    {z : ℂ | MvPolynomial.eval ![z.re, z.im] P = 0 ∧
      MvPolynomial.eval ![z.re, z.im] G = 0}.Finite := by
  classical
  let e₁ : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
    (MvPolynomial.finSuccEquiv ℝ 1).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))
  let e₂ : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
    ((MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).trans
      (MvPolynomial.finSuccEquiv ℝ 1)).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))
  have he₁_eval : ∀ (R : MvPolynomial (Fin 2) ℝ) (x y : ℝ),
      ((e₁ R).map (Polynomial.evalRingHom y)).eval x = MvPolynomial.eval ![x, y] R := by
    intro R x y
    induction R using MvPolynomial.induction_on with
    | C c => simp [e₁, MvPolynomial.finSuccEquiv_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i
      · change (((e₁ (p * MvPolynomial.X 0)).map (Polynomial.evalRingHom y)).eval x) =
          MvPolynomial.eval ![x, y] (p * MvPolynomial.X 0)
        have hX0 : e₁ (MvPolynomial.X 0) = Polynomial.X := by
          simp [e₁, MvPolynomial.finSuccEquiv_X_zero]
        simp [map_mul, hX0, hp]
      · change (((e₁ (p * MvPolynomial.X 1)).map (Polynomial.evalRingHom y)).eval x) =
          MvPolynomial.eval ![x, y] (p * MvPolynomial.X 1)
        have hX1 : e₁ (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
          change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
            ((MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.X (0 : Fin 1).succ)) =
            Polynomial.C Polynomial.X
          rw [MvPolynomial.finSuccEquiv_X_succ]; simp [MvPolynomial.uniqueAlgEquiv]
        simp [map_mul, hX1, hp]
  have he₂_eval : ∀ (R : MvPolynomial (Fin 2) ℝ) (x y : ℝ),
      ((e₂ R).map (Polynomial.evalRingHom x)).eval y = MvPolynomial.eval ![x, y] R := by
    intro R x y
    induction R using MvPolynomial.induction_on with
    | C c => simp [e₂, MvPolynomial.finSuccEquiv_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i
      · change (((e₂ (p * MvPolynomial.X 0)).map (Polynomial.evalRingHom x)).eval y) =
          MvPolynomial.eval ![x, y] (p * MvPolynomial.X 0)
        have hX0 : e₂ (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
          change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
            ((MvPolynomial.finSuccEquiv ℝ 1)
              (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0))) =
            Polynomial.C Polynomial.X
          rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
          change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
            ((MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.X (0 : Fin 1).succ)) =
            Polynomial.C Polynomial.X
          rw [MvPolynomial.finSuccEquiv_X_succ]; simp [MvPolynomial.uniqueAlgEquiv]
        simp [map_mul, hX0, hp]
      · change (((e₂ (p * MvPolynomial.X 1)).map (Polynomial.evalRingHom x)).eval y) =
          MvPolynomial.eval ![x, y] (p * MvPolynomial.X 1)
        have hX1 : e₂ (MvPolynomial.X 1) = Polynomial.X := by
          change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
            ((MvPolynomial.finSuccEquiv ℝ 1)
              (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 1))) = Polynomial.X
          rw [MvPolynomial.rename_X, Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero]; simp
        simp [map_mul, hX1, hp]
  have hP₁ : Irreducible (e₁ P) := (MulEquiv.irreducible_iff e₁.toMulEquiv).mpr hP
  have hnd₁ : ¬ e₁ P ∣ e₁ G := fun h ↦ hnotdvd ((map_dvd_iff e₁.toMulEquiv).mp h)
  have hP₂ : Irreducible (e₂ P) := (MulEquiv.irreducible_iff e₂.toMulEquiv).mpr hP
  have hnd₂ : ¬ e₂ P ∣ e₂ G := fun h ↦ hnotdvd ((map_dvd_iff e₂.toMulEquiv).mp h)
  obtain ⟨r_y, hry0, hry⟩ := exists_nonzero_poly_vanishing_at_common_roots hP₁ hnd₁
  obtain ⟨r_x, hrx0, hrx⟩ := exists_nonzero_poly_vanishing_at_common_roots hP₂ hnd₂
  have hSx_fin : {x : ℝ | r_x.eval x = 0}.Finite := by
    refine (r_x.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hrx0, Polynomial.IsRoot]
    exact hx
  have hSy_fin : {y : ℝ | r_y.eval y = 0}.Finite := by
    refine (r_y.roots.toFinset.finite_toSet).subset fun y hy ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hry0, Polynomial.IsRoot]
    exact hy
  refine ((hSx_fin.prod hSy_fin).image
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).subset fun z ⟨hzP, hzG⟩ ↦ ?_
  exact ⟨(z.re, z.im),
    ⟨hrx z.re z.im (by rw [he₂_eval]; exact hzP) (by rw [he₂_eval]; exact hzG),
     hry z.im z.re (by rw [he₁_eval]; exact hzP) (by rw [he₁_eval]; exact hzG)⟩,
    Complex.re_add_im z⟩

private lemma totalDegree_pderiv_lt {P : MvPolynomial (Fin 2) ℝ} {i : Fin 2}
    (h : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  classical
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr h
  have hmem_supp : ∀ m ∈ (MvPolynomial.pderiv i P).support, m + Finsupp.single i 1 ∈ P.support := by
    intro m hm; rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
    have hpos : 0 < (m₀ + Finsupp.single i 1).sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega
    exact hpos.trans_le (MvPolynomial.le_totalDegree (hmem_supp m₀ hm₀)))]
  intro m hm
  have hlt : m.sum (fun _ e ↦ e) < (m + Finsupp.single i 1).sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    omega
  exact hlt.trans_le (MvPolynomial.le_totalDegree (hmem_supp m hm))

/-- An irreducible planar real algebraic curve `P(x, y) = 0` has only finitely many singular
points. -/
theorem finite_singularPoints_of_irreducible {P : MvPolynomial (Fin 2) ℝ} (hP : Irreducible P) :
    {z ∈ realPolyZeroLocus P | ¬ IsRegularPointOfRealPoly P z}.Finite := by
  have hdeg_zero_of_pderiv_zero : ∀ i : Fin 2, MvPolynomial.pderiv i P = 0 →
      ∀ m ∈ P.support, m i = 0 := by
    intro i hi0 m hm
    by_contra hmi
    have hc : (MvPolynomial.pderiv i P).coeff (m - Finsupp.single i 1) ≠ 0 := by
      rw [MvPolynomial.coeff_pderiv]
      have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j
        by_cases hij : j = i
        · subst hij; simp; omega
        · simp [hij]
      rw [hadd]
      have hpos : ((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℝ) + 1 ≠ 0 := by
        have : 0 ≤ ((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℝ) := Nat.cast_nonneg _
        linarith
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hpos
    rw [hi0, AddMonoidAlgebra.coeff_zero] at hc
    exact hc rfl
  have hnot_both_zero : MvPolynomial.pderiv 0 P ≠ 0 ∨ MvPolynomial.pderiv 1 P ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hP_C : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right hm0]
        by_contra hcm
        have hm : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hcm
        apply hm0; ext j; fin_cases j
        · exact hdeg_zero_of_pderiv_zero 0 hboth.1 m hm
        · exact hdeg_zero_of_pderiv_zero 1 hboth.2 m hm
    have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP.ne_zero (by rw [hP_C, h0, map_zero])
    exact hP.not_isUnit (MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr
      ⟨P.coeff 0, IsUnit.mk0 _ hc0, hP_C⟩)
  have hnotdvd : ∀ i : Fin 2, MvPolynomial.pderiv i P ≠ 0 → ¬ P ∣ MvPolynomial.pderiv i P := by
    intro i hne ⟨R, hR⟩
    have hR0 : R ≠ 0 := fun h0 ↦ hne (by rw [hR, h0, mul_zero])
    have hdeg_lt := totalDegree_pderiv_lt hne
    rw [hR, MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero hR0] at hdeg_lt
    omega
  rcases hnot_both_zero with h0 | h1
  · refine (finite_common_zeros_of_irreducible_mvPoly hP (hnotdvd 0 h0)).subset ?_
    exact fun z ⟨hzP, hzreg⟩ ↦ ⟨hzP, by_contra fun hne ↦ hzreg ⟨hzP, Or.inl hne⟩⟩
  · refine (finite_common_zeros_of_irreducible_mvPoly hP (hnotdvd 1 h1)).subset ?_
    exact fun z ⟨hzP, hzreg⟩ ↦ ⟨hzP, by_contra fun hne ↦ hzreg ⟨hzP, Or.inr hne⟩⟩

end RegularPoints

end Complex
