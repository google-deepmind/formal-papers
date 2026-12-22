module

public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.MvPolynomial.DirectionalOrder
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Analysis.Polynomial.RealRoots.Common
import PaperLib.Analysis.Analytic.GermRing

/-!
# Variety Delineability Foundations and Complex Intersection Multiplicity

Foundational algebraic and local-analytic infrastructure for equational cylindrical algebraic
decomposition and analytic variety delineability: fiber total degree, base specialization, fiber
Jacobian matrices and determinants, generalized resultants and generalized discriminants via
elimination ideals, local complex intersection multiplicity via localized module length, Walker's
implicit plane-curve intersection multiplicity theorem, and constant total complex multiplicity.

## Main declarations

- `AlgebraicGeometry.fiberTotalDegree`, `AlgebraicGeometry.specializeBase`,
  `AlgebraicGeometry.totalDegree_specializeBase_le`.
- `AlgebraicGeometry.fiberJacobianMatrix`, `AlgebraicGeometry.fiberJacobianDet`,
  `AlgebraicGeometry.IsGeneralizedResultant`, `AlgebraicGeometry.IsGeneralizedDiscriminant`,
  `AlgebraicGeometry.aeval_eq_zero_of_isGeneralizedResultant`,
  `AlgebraicGeometry.aeval_eq_zero_of_isGeneralizedDiscriminant`.
- `AlgebraicGeometry.maximalIdealAt`, `AlgebraicGeometry.complexIntersectionMult`,
  `AlgebraicGeometry.complexIntersectionMult_pos_iff`,
  `AlgebraicGeometry.complexIntersectionMult_comp_equiv`,
  `AlgebraicGeometry.complexIntersectionMult_rename_equiv`,
  `AlgebraicGeometry.complexIntersectionMult_translate`,
  `AlgebraicGeometry.complexIntersectionMult_fin_one_eq_rootMultiplicity`,
  `AlgebraicGeometry.complexIntersectionMult_pair_eq_analyticOrderAt`,
  `AlgebraicGeometry.HasConstantTotalComplexMultiplicity`.

## References

* James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu, *Iterated Resultants and
  Rational Functions in Real Quantifier Elimination*, arXiv:2312.16210 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Metric Polynomial Set Topology

namespace AlgebraicGeometry

/-! ### 1. Fiber Degrees, Base Specialization, Fiber Jacobian & Elimination Ideals -/

section FiberPolynomials

/-- Total degree of `f ∈ R[x_1, …, x_d, y_1, …, y_t]` with respect to the `Fin t` fiber variables,
obtained by viewing `f` as a polynomial in `Fin t` over `R[x_1, …, x_d]`. -/
noncomputable def fiberTotalDegree {d t : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin d ⊕ Fin t) R) : ℕ :=
  (MvPolynomial.sumAlgEquiv R (Fin t) (Fin d) (MvPolynomial.rename Sum.swap f)).totalDegree

theorem fiberTotalDegree_def {d t : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin d ⊕ Fin t) R) :
    fiberTotalDegree f =
      (MvPolynomial.sumAlgEquiv R (Fin t) (Fin d) (MvPolynomial.rename Sum.swap f)).totalDegree :=
  by rfl

@[simp, grind =] theorem fiberTotalDegree_C {d t : ℕ} {R : Type*} [CommSemiring R] (c : R) :
    fiberTotalDegree (MvPolynomial.C c : MvPolynomial (Fin d ⊕ Fin t) R) = 0 := by
  simp [fiberTotalDegree]

@[simp, grind =] theorem fiberTotalDegree_zero {d t : ℕ} {R : Type*} [CommSemiring R] :
    fiberTotalDegree (0 : MvPolynomial (Fin d ⊕ Fin t) R) = 0 := by
  simp [fiberTotalDegree]

@[simp, grind =] theorem fiberTotalDegree_one {d t : ℕ} {R : Type*} [CommSemiring R] :
    fiberTotalDegree (1 : MvPolynomial (Fin d ⊕ Fin t) R) = 0 := by
  simp [fiberTotalDegree]

@[simp, grind =] theorem fiberTotalDegree_X_inl {d t : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin d) :
    fiberTotalDegree (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin t) R) = 0 := by
  simp [fiberTotalDegree]

@[simp, grind =] theorem fiberTotalDegree_X_inr {d t : ℕ} {R : Type*} [CommSemiring R]
    [Nontrivial R] (j : Fin t) :
    fiberTotalDegree (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin d ⊕ Fin t) R) = 1 := by
  simp [fiberTotalDegree]

@[simp, grind =] theorem fiberTotalDegree_rename_inl {d t : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin d) R) :
    fiberTotalDegree (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Fin t) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [fiberTotalDegree, map_add] at hp hq ⊢
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.totalDegree_add _ _).trans (max_le hp.le hq.le))
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X]
    simp only [fiberTotalDegree, map_mul] at hp ⊢
    have hX : (MvPolynomial.sumAlgEquiv R (Fin t) (Fin d)
        (MvPolynomial.rename Sum.swap (MvPolynomial.X (Sum.inl i)))).totalDegree = 0 := by simp
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.totalDegree_mul _ _).trans (by omega))

/-- Specialization of the `Fin d` base coordinates of `f ∈ R[x, y]` at `x : Fin d → S` along
`φ : R →+* S`, yielding a polynomial in the `Fin t` fiber variables over `S`. -/
noncomputable def specializeBase {d t : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : Fin d → S) (f : MvPolynomial (Fin d ⊕ Fin t) R) :
    MvPolynomial (Fin t) S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ) (Sum.elim (MvPolynomial.C ∘ x) MvPolynomial.X) f

theorem specializeBase_def {d t : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : Fin d → S) (f : MvPolynomial (Fin d ⊕ Fin t) R) :
    specializeBase φ x f =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
        (Sum.elim (MvPolynomial.C ∘ x) MvPolynomial.X) f := by rfl

@[simp, grind =] theorem specializeBase_C {d t : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (x : Fin d → S) (r : R) :
    specializeBase φ x (MvPolynomial.C r : MvPolynomial (Fin d ⊕ Fin t) R) =
      MvPolynomial.C (φ r) := by simp [specializeBase]

@[simp, grind =] theorem specializeBase_zero {d t : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (x : Fin d → S) :
    specializeBase φ x (0 : MvPolynomial (Fin d ⊕ Fin t) R) = 0 := by simp [specializeBase]

@[simp, grind =] theorem specializeBase_one {d t : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (x : Fin d → S) :
    specializeBase φ x (1 : MvPolynomial (Fin d ⊕ Fin t) R) = 1 := by simp [specializeBase]

@[simp, grind =] theorem specializeBase_add {d t : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (x : Fin d → S) (f g : MvPolynomial (Fin d ⊕ Fin t) R) :
    specializeBase φ x (f + g) = specializeBase φ x f + specializeBase φ x g := by
  simp [specializeBase]

@[simp, grind =] theorem specializeBase_mul {d t : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (x : Fin d → S) (f g : MvPolynomial (Fin d ⊕ Fin t) R) :
    specializeBase φ x (f * g) = specializeBase φ x f * specializeBase φ x g := by
  simp [specializeBase]

@[simp, grind =] theorem specializeBase_X_inl {d t : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (x : Fin d → S) (i : Fin d) :
    specializeBase φ x (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin t) R) =
      MvPolynomial.C (x i) := by simp [specializeBase]

@[simp, grind =] theorem specializeBase_X_inr {d t : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (x : Fin d → S) (j : Fin t) :
    specializeBase φ x (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin d ⊕ Fin t) R) =
      MvPolynomial.X j := by simp [specializeBase]

@[simp, grind =] theorem eval_specializeBase {d t : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (x : Fin d → S) (y : Fin t → S)
    (f : MvPolynomial (Fin d ⊕ Fin t) R) :
    MvPolynomial.eval y (specializeBase φ x f) = MvPolynomial.eval₂ φ (Sum.elim x y) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => cases k <;> simp [MvPolynomial.eval₂_mul, hp]

/-- Specializing the base coordinates never increases the total degree in the fiber variables. -/
theorem totalDegree_specializeBase_le {d t : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : Fin d → S) (f : MvPolynomial (Fin d ⊕ Fin t) R) :
    (specializeBase φ x f).totalDegree ≤ fiberTotalDegree f := by
  have hmap : specializeBase φ x f =
      MvPolynomial.map (MvPolynomial.eval₂Hom φ x)
        (MvPolynomial.sumAlgEquiv R (Fin t) (Fin d) (MvPolynomial.rename Sum.swap f)) := by
    induction f using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p k hp => cases k <;> simp [hp, MvPolynomial.map_C, MvPolynomial.map_X]
  rw [hmap, fiberTotalDegree, MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  exact Finset.sup_le fun s hs ↦
    Finset.le_sup (f := fun s : Fin t →₀ ℕ ↦ s.sum fun _ e ↦ e)
      (MvPolynomial.support_map_subset _ _ hs)

/-- The `t × t` Jacobian matrix of a square fiber polynomial system
`F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R` with respect to the `Fin t` fiber variables. -/
noncomputable def fiberJacobianMatrix {d t : ℕ} {R : Type*} [CommRing R]
    (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R) :
    Matrix (Fin t) (Fin t) (MvPolynomial (Fin d ⊕ Fin t) R) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv (Sum.inr j) (F i)

@[simp, grind =] theorem fiberJacobianMatrix_apply {d t : ℕ} {R : Type*} [CommRing R]
    (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R) (i j : Fin t) :
    fiberJacobianMatrix F i j = MvPolynomial.pderiv (Sum.inr j) (F i) := by rfl

/-- The determinant of the `t × t` fiber Jacobian matrix of `F`. -/
noncomputable def fiberJacobianDet {d t : ℕ} {R : Type*} [CommRing R]
    (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R) : MvPolynomial (Fin d ⊕ Fin t) R :=
  (fiberJacobianMatrix F).det

theorem fiberJacobianDet_def {d t : ℕ} {R : Type*} [CommRing R]
    (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R) :
    fiberJacobianDet F = (fiberJacobianMatrix F).det := by rfl

/-- For `t = 1`, the fiber Jacobian determinant is the sole fiber partial derivative. -/
@[simp] theorem fiberJacobianDet_one {d : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin d ⊕ Fin 1) R) :
    fiberJacobianDet ![f] = MvPolynomial.pderiv (Sum.inr 0) f := by
  simp [fiberJacobianDet, Matrix.det_unique]

/-- For `t = 2`, the fiber Jacobian determinant expands as the `2 × 2` Jacobian bracket. -/
theorem fiberJacobianDet_two {d : ℕ} {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin d ⊕ Fin 2) R) :
    fiberJacobianDet ![f, g] =
      MvPolynomial.pderiv (Sum.inr 0) f * MvPolynomial.pderiv (Sum.inr 1) g -
        MvPolynomial.pderiv (Sum.inr 0) g * MvPolynomial.pderiv (Sum.inr 1) f := by
  rw [fiberJacobianDet, Matrix.det_fin_two]
  simp only [fiberJacobianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- A base polynomial `resP ∈ R[x]` is a *generalized resultant* of `(F, h)` if it belongs to the
elimination ideal `(F_1, …, F_t, h) ∩ R[x]`. -/
def IsGeneralizedResultant {d t : ℕ} {R : Type*} [CommRing R]
    (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R) (h : MvPolynomial (Fin d ⊕ Fin t) R)
    (resP : MvPolynomial (Fin d) R) : Prop :=
  MvPolynomial.rename Sum.inl resP ∈ Ideal.span (Set.range F ∪ {h})

@[simp, grind =] theorem isGeneralizedResultant_iff {d t : ℕ} {R : Type*} [CommRing R]
    {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R} {h : MvPolynomial (Fin d ⊕ Fin t) R}
    {resP : MvPolynomial (Fin d) R} :
    IsGeneralizedResultant F h resP ↔
      MvPolynomial.rename Sum.inl resP ∈ Ideal.span (Set.range F ∪ {h}) := Iff.rfl

/-- Any generalized resultant of `(F, h)` vanishes at the base projection of every common zero of
`F` and `h` in any commutative `R`-algebra. -/
theorem aeval_eq_zero_of_isGeneralizedResultant {d t : ℕ} {R A : Type*} [CommRing R]
    [CommSemiring A] [Algebra R A] {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R}
    {h : MvPolynomial (Fin d ⊕ Fin t) R} {resP : MvPolynomial (Fin d) R}
    (hres : IsGeneralizedResultant F h resP) {x : Fin d → A} {y : Fin t → A}
    (hF : ∀ i, MvPolynomial.aeval (Sum.elim x y) (F i) = 0)
    (hh : MvPolynomial.aeval (Sum.elim x y) h = 0) :
    MvPolynomial.aeval x resP = 0 := by
  have hker : Ideal.span (Set.range F ∪ {h}) ≤
      RingHom.ker (MvPolynomial.aeval (R := R) (Sum.elim x y)).toRingHom :=
    Ideal.span_le.2 (by rintro p (⟨i, rfl⟩ | rfl); exacts [hF i, hh])
  have hmem := hker hres
  rwa [AlgHom.toRingHom_eq_coe, RingHom.mem_ker, RingHom.coe_coe, MvPolynomial.aeval_rename,
    Sum.elim_comp_inl] at hmem

/-- A base polynomial `D ∈ R[x]` is a *generalized discriminant* of `F` if it belongs to the
elimination ideal `(F_1, …, F_t, \det ∂F/∂y) ∩ R[x]`. -/
def IsGeneralizedDiscriminant {d t : ℕ} {R : Type*} [CommRing R]
    (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R) (D : MvPolynomial (Fin d) R) : Prop :=
  MvPolynomial.rename Sum.inl D ∈ Ideal.span (Set.range F ∪ {fiberJacobianDet F})

@[simp, grind =] theorem isGeneralizedDiscriminant_iff {d t : ℕ} {R : Type*} [CommRing R]
    {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R} {D : MvPolynomial (Fin d) R} :
    IsGeneralizedDiscriminant F D ↔
      MvPolynomial.rename Sum.inl D ∈ Ideal.span (Set.range F ∪ {fiberJacobianDet F}) := Iff.rfl

theorem isGeneralizedDiscriminant_iff_isGeneralizedResultant {d t : ℕ} {R : Type*} [CommRing R]
    {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R} {D : MvPolynomial (Fin d) R} :
    IsGeneralizedDiscriminant F D ↔ IsGeneralizedResultant F (fiberJacobianDet F) D := Iff.rfl

/-- Any generalized discriminant of `F` vanishes at every base point over which `F` and its fiber
Jacobian determinant share a common zero in an `R`-algebra. -/
theorem aeval_eq_zero_of_isGeneralizedDiscriminant {d t : ℕ} {R A : Type*} [CommRing R]
    [CommSemiring A] [Algebra R A] {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) R}
    {D : MvPolynomial (Fin d) R} (hD : IsGeneralizedDiscriminant F D) {x : Fin d → A}
    {y : Fin t → A} (hF : ∀ i, MvPolynomial.aeval (Sum.elim x y) (F i) = 0)
    (hJ : MvPolynomial.aeval (Sum.elim x y) (fiberJacobianDet F) = 0) :
    MvPolynomial.aeval x D = 0 :=
  aeval_eq_zero_of_isGeneralizedResultant hD hF hJ

end FiberPolynomials

/-! ### 2. Complex Intersection Multiplicity & Walker's Plane-Curve Multiplicity Theorem -/

section IntersectionMultiplicity

/-- The maximal ideal of `ℂ[y_1, …, y_t]` consisting of polynomials vanishing at `w ∈ ℂ^t`. -/
noncomputable def maximalIdealAt {t : ℕ} (w : Fin t → ℂ) : Ideal (MvPolynomial (Fin t) ℂ) :=
  RingHom.ker (MvPolynomial.eval w)

theorem maximalIdealAt_def {t : ℕ} (w : Fin t → ℂ) :
    maximalIdealAt w = RingHom.ker (MvPolynomial.eval w) := by rfl

@[simp, grind =] theorem mem_maximalIdealAt_iff {t : ℕ} {w : Fin t → ℂ}
    {f : MvPolynomial (Fin t) ℂ} :
    f ∈ maximalIdealAt w ↔ MvPolynomial.eval w f = 0 := Iff.rfl

/-- Evaluation at `w ∈ ℂ^t` is surjective onto `ℂ`, so its kernel is maximal. -/
instance instIsMaximalMaximalIdealAt {t : ℕ} (w : Fin t → ℂ) : (maximalIdealAt w).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval w) fun c ↦
    ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩

/-- Local complex intersection multiplicity of `G : Fin t → MvPolynomial (Fin t) ℂ` at `w ∈ ℂ^t`,
defined as the `R_w`-module length of `R_w / (G_1, …, G_t) R_w` (`R_w = ℂ[y]_{\mathfrak{m}_w}`). -/
noncomputable def complexIntersectionMult {t : ℕ} (G : Fin t → MvPolynomial (Fin t) ℂ)
    (w : Fin t → ℂ) : ℕ∞ :=
  Module.length (Localization.AtPrime (maximalIdealAt w))
    (Localization.AtPrime (maximalIdealAt w) ⧸
      Ideal.span (Set.range fun i ↦
        algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt w)) (G i)))

theorem complexIntersectionMult_def {t : ℕ} (G : Fin t → MvPolynomial (Fin t) ℂ)
    (w : Fin t → ℂ) :
    complexIntersectionMult G w =
      Module.length (Localization.AtPrime (maximalIdealAt w))
        (Localization.AtPrime (maximalIdealAt w) ⧸
          Ideal.span (Set.range fun i ↦
            algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt w))
              (G i))) := by rfl

private def ringEquivOfHomInv {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (g : B →+* A) (hfg : ∀ b, f (g b) = b) (hgf : ∀ a, g (f a) = a) : A ≃+* B where
  toFun := f; invFun := g; left_inv := hgf; right_inv := hfg
  map_mul' := f.map_mul; map_add' := f.map_add

private theorem length_quotient_eq_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {I₁ : Ideal R₁} {I₂ : Ideal R₂} (e : (R₁ ⧸ I₁) ≃+* (R₂ ⧸ I₂)) :
    Module.length R₁ (R₁ ⧸ I₁) = Module.length R₂ (R₂ ⧸ I₂) := by
  rw [Module.length_eq_of_surjective (R := R₁ ⧸ I₁) Ideal.Quotient.mk_surjective,
    Module.length_eq_of_surjective (R := R₂ ⧸ I₂) Ideal.Quotient.mk_surjective]
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : (R₁ ⧸ I₁) →ₛₗ[e.toRingHom] (R₂ ⧸ I₂) := ⟨e.toAddHom, e.map_mul⟩
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f e.bijective)]

/-- Local complex intersection multiplicity at `w` is positive iff `w` is a common zero of `G`. -/
theorem complexIntersectionMult_pos_iff {t : ℕ} {G : Fin t → MvPolynomial (Fin t) ℂ}
    {w : Fin t → ℂ} :
    0 < complexIntersectionMult G w ↔ ∀ i, MvPolynomial.eval w (G i) = 0 := by
  let Rloc := Localization.AtPrime (maximalIdealAt w)
  have hmem_max (p : MvPolynomial (Fin t) ℂ) :
      algebraMap _ Rloc p ∈ IsLocalRing.maximalIdeal Rloc ↔ MvPolynomial.eval w p = 0 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsLocalization.AtPrime.isUnit_to_map_iff Rloc (maximalIdealAt w) p,
      Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff, not_not]
  have hlocal (J : Ideal Rloc) : J ≠ ⊤ ↔ J ≤ IsLocalRing.maximalIdeal Rloc :=
    ⟨IsLocalRing.le_maximalIdeal, fun hle htop ↦
      (IsLocalRing.maximalIdeal.isMaximal Rloc).ne_top (top_unique (htop ▸ hle))⟩
  rw [complexIntersectionMult, Module.length_pos_iff, Ideal.Quotient.nontrivial_iff, hlocal,
    Ideal.span_le]
  exact ⟨fun h i ↦ (hmem_max (G i)).1 (h (Set.mem_range_self i)),
    fun h _ ⟨i, hi⟩ ↦ hi ▸ (hmem_max (G i)).2 (h i)⟩

/-- Permuting the equations of `G` preserves `complexIntersectionMult`. -/
theorem complexIntersectionMult_comp_equiv {t : ℕ} (G : Fin t → MvPolynomial (Fin t) ℂ)
    (σ : Fin t ≃ Fin t) (w : Fin t → ℂ) :
    complexIntersectionMult (G ∘ σ) w = complexIntersectionMult G w := by
  have hrng : (Set.range fun i ↦
      algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt w)) ((G ∘ σ) i)) =
      Set.range fun i ↦
        algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt w)) (G i) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
  rw [complexIntersectionMult_def, complexIntersectionMult_def, hrng]

private theorem complexIntersectionMult_eq_of_algEquiv {t : ℕ}
    {G H : Fin t → MvPolynomial (Fin t) ℂ} {w v : Fin t → ℂ}
    (e : MvPolynomial (Fin t) ℂ ≃ₐ[ℂ] MvPolynomial (Fin t) ℂ)
    (heval : ∀ p, MvPolynomial.eval v (e p) = MvPolynomial.eval w p)
    (hGH : ∀ i, H i = e (G i)) :
    complexIntersectionMult H v = complexIntersectionMult G w := by
  have hmap : (maximalIdealAt w).primeCompl.map e.toRingEquiv.toRingHom.toMonoidHom =
      (maximalIdealAt v).primeCompl := by
    ext q
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff]
    refine ⟨fun ⟨p, hp, hpq⟩ h0 ↦ hp (by
      have hpq' : e p = q := hpq
      rw [← heval p, hpq', h0]), fun hq ↦
      ⟨e.symm q, fun h0 ↦ hq (by rw [← e.apply_symm_apply q, heval, h0]), e.apply_symm_apply q⟩⟩
  let Rw := Localization.AtPrime (maximalIdealAt w)
  let Rv := Localization.AtPrime (maximalIdealAt v)
  let eloc : Rw ≃+* Rv := IsLocalization.ringEquivOfRingEquiv Rw Rv e.toRingEquiv hmap
  let I₁ := Ideal.span (Set.range fun i ↦ algebraMap (MvPolynomial (Fin t) ℂ) Rw (G i))
  let I₂ := Ideal.span (Set.range fun i ↦ algebraMap (MvPolynomial (Fin t) ℂ) Rv (H i))
  have heloc_G (i : Fin t) : eloc (algebraMap _ Rw (G i)) = algebraMap _ Rv (H i) := by
    rw [IsLocalization.ringEquivOfRingEquiv_eq, AlgEquiv.coe_toRingEquiv, ← hGH i]
  have hI₁ : ∀ a ∈ I₁, ((Ideal.Quotient.mk I₂).comp eloc.toRingHom) a = 0 := fun a ha ↦
    RingHom.mem_ker.1 <| (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, heloc_G i, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_range_self i))) ha
  have hI₂ : ∀ a ∈ I₂, ((Ideal.Quotient.mk I₁).comp eloc.symm.toRingHom) a = 0 := fun a ha ↦
    RingHom.mem_ker.1 <| (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe]
      dsimp only
      rw [← heloc_G i, eloc.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_range_self i))) ha
  let f : (Rw ⧸ I₁) →+* (Rv ⧸ I₂) :=
    Ideal.Quotient.lift I₁ ((Ideal.Quotient.mk I₂).comp eloc.toRingHom) hI₁
  let g : (Rv ⧸ I₂) →+* (Rw ⧸ I₁) :=
    Ideal.Quotient.lift I₂ ((Ideal.Quotient.mk I₁).comp eloc.symm.toRingHom) hI₂
  refine (length_quotient_eq_of_ringEquiv (ringEquivOfHomInv f g (fun y ↦ ?_) (fun x ↦ ?_))).symm
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y; simp [f, g]
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; simp [f, g]

/-- Permuting the fiber coordinates of `ℂ^t` preserves `complexIntersectionMult`. -/
theorem complexIntersectionMult_rename_equiv {t : ℕ} (G : Fin t → MvPolynomial (Fin t) ℂ)
    (σ : Fin t ≃ Fin t) (w : Fin t → ℂ) :
    complexIntersectionMult (fun i ↦ MvPolynomial.rename σ (G i)) (w ∘ σ.symm) =
      complexIntersectionMult G w :=
  complexIntersectionMult_eq_of_algEquiv (MvPolynomial.renameEquiv ℂ σ)
    (fun p ↦ by
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
      exact congrArg (fun u ↦ MvPolynomial.eval u p) (funext fun j ↦ by simp))
    (fun _ ↦ rfl)

/-- Translating `w ∈ ℂ^t` via `X_j ↦ X_j + v_j` preserves `complexIntersectionMult`. -/
theorem complexIntersectionMult_translate {t : ℕ} (G : Fin t → MvPolynomial (Fin t) ℂ)
    (w v : Fin t → ℂ) :
    complexIntersectionMult
      (fun i ↦ MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (v j)) (G i))
      w = complexIntersectionMult G (w + v) := by
  let e : MvPolynomial (Fin t) ℂ ≃ₐ[ℂ] MvPolynomial (Fin t) ℂ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun j ↦ MvPolynomial.X j - MvPolynomial.C (v j))
      (MvPolynomial.aeval fun j ↦ MvPolynomial.X j + MvPolynomial.C (v j))
      (by ext j; simp) (by ext j; simp)
  refine complexIntersectionMult_eq_of_algEquiv e.symm (fun p ↦ ?_) (fun _ ↦ rfl)
  change (MvPolynomial.aeval w) ((MvPolynomial.aeval _) p) = (MvPolynomial.aeval (w + v)) p
  rw [MvPolynomial.comp_aeval_apply]
  exact congrArg (fun u ↦ MvPolynomial.aeval u p) (funext fun j ↦ by simp)

private theorem isUnit_mk_of_eval_zero_ne_zero {J : Ideal ℂ[X]} {k : ℕ}
    (hXk : Polynomial.X ^ k ∈ J) {s : ℂ[X]} (hs : s.eval 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk J s) := by
  have hcop : IsCoprime (Polynomial.X ^ k) s :=
    (Polynomial.irreducible_X.coprime_iff_not_dvd.2 fun hdvd ↦
      hs (by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact Polynomial.X_dvd_iff.1 hdvd)).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  have hmul : Ideal.Quotient.mk J s * Ideal.Quotient.mk J b = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hmem : s * b - 1 = -(a * Polynomial.X ^ k) := by linear_combination hab
    rw [hmem, Ideal.neg_mem_iff]; exact J.mul_mem_left a hXk
  exact isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk J b, hmul⟩

private theorem length_quotient_X_pow (k : ℕ) :
    Module.length ℂ[X] (ℂ[X] ⧸ Ideal.span ({Polynomial.X ^ k} : Set ℂ[X])) = (k : ℕ∞) := by
  induction k with
  | zero => simp [Module.length_eq_zero]
  | succ k ih =>
    let Ik := Ideal.span ({Polynomial.X ^ k} : Set ℂ[X])
    let Ik1 := Ideal.span ({Polynomial.X ^ (k + 1)} : Set ℂ[X])
    let I1 := Ideal.span ({Polynomial.X} : Set ℂ[X])
    have hle : Ik1 ≤ Ik := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ)
    let g : (ℂ[X] ⧸ Ik1) →ₗ[ℂ[X]] (ℂ[X] ⧸ Ik) :=
      { toFun := Ideal.Quotient.factor hle, map_add' := map_add _,
        map_smul' := fun r q ↦ by obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl }
    let f₀ : ℂ[X] →ₗ[ℂ[X]] (ℂ[X] ⧸ Ik1) :=
      { toFun := fun p ↦ Ideal.Quotient.mk Ik1 (Polynomial.X ^ k * p),
        map_add' := fun a b ↦ by rw [mul_add, map_add],
        map_smul' := fun r a ↦ by
          change Ideal.Quotient.mk Ik1 (Polynomial.X ^ k * (r * a)) =
            Ideal.Quotient.mk Ik1 r * Ideal.Quotient.mk Ik1 (Polynomial.X ^ k * a)
          rw [← map_mul]; congr 1; ring }
    have hker_f₀ : LinearMap.ker f₀ = I1 := by
      ext p
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk Ik1 (Polynomial.X ^ k * p) = 0 ↔ p ∈ I1
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
        pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k Polynomial.X_ne_zero)]
    let f : (ℂ[X] ⧸ I1) →ₗ[ℂ[X]] (ℂ[X] ⧸ Ik1) := I1.liftQ f₀ hker_f₀.ge
    have hf_inj : Function.Injective f :=
      LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot I1 f₀ hker_f₀.ge hker_f₀.le)
    have hexact : Function.Exact f g := fun q ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.factor_mk,
        Ideal.Quotient.eq_zero_iff_mem, Ik, Ideal.mem_span_singleton]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨Ideal.Quotient.mk I1 a, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
      · exact (Submodule.liftQ_apply I1 f₀ a).trans (by simp [f₀, ha])
      · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hb.symm)
        exact ⟨a + Polynomial.X * c, by linear_combination hc⟩
    have hlen1 : Module.length ℂ[X] (ℂ[X] ⧸ I1) = 1 := by
      have hmax : I1.IsMaximal := by
        have hker_ev : RingHom.ker (Polynomial.evalRingHom (0 : ℂ)) = I1 := by
          ext p; simp [I1, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
            Polynomial.coeff_zero_eq_eval_zero]
        rw [← hker_ev]
        exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩
      have : IsSimpleModule ℂ[X] (ℂ[X] ⧸ I1) :=
        isSimpleModule_iff_isCoatom.2 hmax.out
      exact Module.length_eq_one ℂ[X] (ℂ[X] ⧸ I1)
    rw [Module.length_eq_add_of_exact f g hf_inj (Ideal.Quotient.factor_surjective hle) hexact,
      hlen1, ih, add_comm]
    rfl

private theorem length_loc_quotient_eq_length_poly_quotient {t : ℕ} {ι : Type*}
    (G : ι → MvPolynomial (Fin t) ℂ) {J_poly : Ideal ℂ[X]} {N : ℕ}
    (hXN : Polynomial.X ^ N ∈ J_poly) (σ : Fin t → ℂ[X]) (hσ0 : ∀ j, (σ j).eval 0 = 0)
    (τ : MvPolynomial (Fin t) ℂ) (hτ_X : MvPolynomial.aeval σ τ = Polynomial.X)
    (hα_ker : ∀ i, MvPolynomial.aeval σ (G i) ∈ J_poly)
    (hβ_ker : ∀ q ∈ J_poly,
      algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt (0 : Fin t → ℂ)))
          (Polynomial.aeval τ q) ∈
        Ideal.span (Set.range fun i ↦
          algebraMap (MvPolynomial (Fin t) ℂ)
            (Localization.AtPrime (maximalIdealAt (0 : Fin t → ℂ))) (G i)))
    (hround : ∀ j, algebraMap (MvPolynomial (Fin t) ℂ)
          (Localization.AtPrime (maximalIdealAt (0 : Fin t → ℂ)))
          (MvPolynomial.X j - Polynomial.aeval τ (σ j)) ∈
        Ideal.span (Set.range fun i ↦
          algebraMap (MvPolynomial (Fin t) ℂ)
            (Localization.AtPrime (maximalIdealAt (0 : Fin t → ℂ))) (G i))) :
    Module.length (Localization.AtPrime (maximalIdealAt (0 : Fin t → ℂ)))
      (Localization.AtPrime (maximalIdealAt (0 : Fin t → ℂ)) ⧸
        Ideal.span (Set.range fun i ↦
          algebraMap (MvPolynomial (Fin t) ℂ)
            (Localization.AtPrime (maximalIdealAt (0 : Fin t → ℂ))) (G i))) =
      Module.length ℂ[X] (ℂ[X] ⧸ J_poly) := by
  let Rloc := Localization.AtPrime (maximalIdealAt (0 : Fin t → ℂ))
  let φ := algebraMap (MvPolynomial (Fin t) ℂ) Rloc
  let I_loc := Ideal.span (Set.range fun i ↦ φ (G i))
  let B := ℂ[X] ⧸ J_poly
  let α_alg : MvPolynomial (Fin t) ℂ →ₐ[ℂ] B :=
    (Ideal.Quotient.mkₐ ℂ J_poly).comp (MvPolynomial.aeval σ)
  have hα_unit : ∀ s : (maximalIdealAt (0 : Fin t → ℂ)).primeCompl,
      IsUnit (α_alg.toRingHom s.val) := by
    rintro ⟨s, hs⟩
    refine isUnit_mk_of_eval_zero_ne_zero hXN ?_
    have hev : (MvPolynomial.aeval σ s).eval 0 = MvPolynomial.eval 0 s := by
      change Polynomial.aeval (0 : ℂ) (MvPolynomial.aeval σ s) = MvPolynomial.aeval 0 s
      rw [MvPolynomial.comp_aeval_apply]
      exact congrArg (fun u ↦ MvPolynomial.aeval u s) (funext fun j ↦ by simp [hσ0 j])
    exact hev ▸ hs
  let α_loc : Rloc →+* B := IsLocalization.lift hα_unit
  have hα_lift : ∀ a ∈ I_loc, α_loc a = 0 := fun a ha ↦
    RingHom.mem_ker.1 <| (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change α_loc (φ (G i)) = 0; rw [IsLocalization.lift_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hα_ker i))) ha
  let α_bar : (Rloc ⧸ I_loc) →+* B := Ideal.Quotient.lift I_loc α_loc hα_lift
  let β₀ : ℂ[X] →+* (Rloc ⧸ I_loc) :=
    (Polynomial.aeval (Ideal.Quotient.mk I_loc (φ τ))).toRingHom
  have hβ_apply (q : ℂ[X]) : β₀ q = Ideal.Quotient.mk I_loc (φ (Polynomial.aeval τ q)) := by
    let ψ : MvPolynomial (Fin t) ℂ →ₐ[ℂ] Rloc ⧸ I_loc :=
      (Ideal.Quotient.mkₐ ℂ I_loc).comp (IsScalarTower.toAlgHom ℂ _ Rloc)
    change Polynomial.aeval (ψ τ) q = ψ (Polynomial.aeval τ q)
    rw [Polynomial.aeval_algHom_apply]
  have hβ_lift : ∀ q ∈ J_poly, β₀ q = 0 := fun q hq ↦
    (hβ_apply q).symm ▸ Ideal.Quotient.eq_zero_iff_mem.2 (hβ_ker q hq)
  let β_bar : B →+* (Rloc ⧸ I_loc) := Ideal.Quotient.lift J_poly β₀ hβ_lift
  have hα_mk (p : MvPolynomial (Fin t) ℂ) :
      α_bar (Ideal.Quotient.mk I_loc (φ p)) = Ideal.Quotient.mk J_poly (MvPolynomial.aeval σ p) :=
    IsLocalization.lift_eq _ p
  have hβ_mk (q : ℂ[X]) :
      β_bar (Ideal.Quotient.mk J_poly q) = Ideal.Quotient.mk I_loc (φ (Polynomial.aeval τ q)) :=
    hβ_apply q
  have hround_poly (p : MvPolynomial (Fin t) ℂ) :
      β_bar (α_bar (Ideal.Quotient.mk I_loc (φ p))) = Ideal.Quotient.mk I_loc (φ p) := by
    rw [hα_mk, hβ_mk]
    let ψ : MvPolynomial (Fin t) ℂ →ₐ[ℂ] Rloc ⧸ I_loc :=
      (Ideal.Quotient.mkₐ ℂ I_loc).comp (IsScalarTower.toAlgHom ℂ _ Rloc)
    change ψ (Polynomial.aeval τ (MvPolynomial.aeval σ p)) = ψ p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul_X x j hx =>
      rw [map_mul, map_mul, map_mul, map_mul, hx, MvPolynomial.aeval_X]
      congr 1
      exact (Ideal.Quotient.eq.2 (by simpa [← map_sub] using I_loc.neg_mem (hround j))).symm
  refine length_quotient_eq_of_ringEquiv (ringEquivOfHomInv α_bar β_bar (fun b ↦ ?_) (fun a ↦ ?_))
  · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hβ_mk, hα_mk]
    change Ideal.Quotient.mk J_poly (MvPolynomial.aeval σ (Polynomial.aeval τ q)) = _
    have hc := Polynomial.aeval_algHom_apply (MvPolynomial.aeval σ) τ q
    rw [← hc, hτ_X, Polynomial.aeval_X_left_apply]
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine Localization.induction_on r fun ⟨p, s⟩ ↦ ?_
    have hs_unit : IsUnit (Ideal.Quotient.mk I_loc (φ s.val)) :=
      (IsLocalization.map_units Rloc s).map (Ideal.Quotient.mk I_loc)
    apply hs_unit.mul_left_cancel
    have hmk : φ s.val * Localization.mk p s = φ p := by
      rw [Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec' Rloc p s
    have hsplit : β_bar (α_bar (Ideal.Quotient.mk I_loc (φ s.val))) =
        Ideal.Quotient.mk I_loc (φ s.val) := hround_poly s.val
    conv_lhs =>
      rw [← hsplit, ← map_mul β_bar, ← map_mul α_bar, ← map_mul (Ideal.Quotient.mk I_loc), hmk]
    rw [← map_mul (Ideal.Quotient.mk I_loc), hmk]
    exact hround_poly p

/-- In one fiber variable (`t = 1`), the complex intersection multiplicity of a nonzero
univariate polynomial `q` at `w` equals its root multiplicity at `w 0`. -/
theorem complexIntersectionMult_fin_one_eq_rootMultiplicity {q : ℂ[X]} (hq : q ≠ 0)
    (w : Fin 1 → ℂ) :
    complexIntersectionMult (fun _ : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X 0) q) w =
      (q.rootMultiplicity (w 0) : ℕ∞) := by
  let q₀ : ℂ[X] := q.comp (Polynomial.X + Polynomial.C (w 0))
  have hq₀ : q₀ ≠ 0 := fun h0 ↦ hq <| by
    have := congrArg (fun p : ℂ[X] ↦ p.comp (Polynomial.X - Polynomial.C (w 0))) h0
    simpa [q₀, Polynomial.comp_assoc] using this
  have hrm : q₀.rootMultiplicity 0 = q.rootMultiplicity (w 0) := by
    have htr : AnalyticAt ℂ (fun z : ℂ ↦ z + w 0) 0 := analyticAt_id.fun_add analyticAt_const
    have htr' : deriv (fun z ↦ z + w 0) 0 ≠ 0 := by
      rw [deriv_add_const, deriv_id'']; exact one_ne_zero
    have hord : analyticOrderAt (fun z ↦ q₀.eval z) 0 =
        analyticOrderAt (fun z ↦ q.eval z) (w 0) := by
      have hcmp : (fun z ↦ q₀.eval z) = (fun z ↦ q.eval z) ∘ (fun z ↦ z + w 0) :=
        funext fun z ↦ by simp [q₀, Polynomial.eval_comp]
      rw [hcmp, analyticOrderAt_comp_of_deriv_ne_zero htr htr', zero_add]
    rw [Polynomial.analyticOrderAt_eval hq₀ 0, Polynomial.analyticOrderAt_eval hq (w 0)] at hord
    exact Nat.cast_injective hord
  conv_lhs => rw [← zero_add w, ← complexIntersectionMult_translate]
  rw [← hrm]
  have haeval_eq : (fun _ : Fin 1 ↦ MvPolynomial.aeval
      (fun j : Fin 1 ↦ MvPolynomial.X j + MvPolynomial.C (w j))
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) q)) =
      (fun _ : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) q₀) := by
    funext _
    rw [← Polynomial.aeval_algHom_apply]
    simp [q₀, Polynomial.aeval_comp]
  rw [haeval_eq]
  obtain ⟨u_poly, hu_eq, hu_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q₀ hq₀ 0
  set μ := q₀.rootMultiplicity 0
  have hu0 : u_poly.eval 0 ≠ 0 := fun h0 ↦ hu_ndvd (Polynomial.dvd_iff_isRoot.2 h0)
  simp only [C_0, sub_zero] at hu_eq
  let Rloc := Localization.AtPrime (maximalIdealAt (0 : Fin 1 → ℂ))
  let φ := algebraMap (MvPolynomial (Fin 1) ℂ) Rloc
  let I_loc := Ideal.span (Set.range fun _ : Fin 1 ↦
    φ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) q₀))
  let J_μ := Ideal.span ({Polynomial.X ^ μ} : Set ℂ[X])
  have hXμ_mem : φ (MvPolynomial.X 0 ^ μ) ∈ I_loc := by
    have hunit_u :
        IsUnit (φ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) u_poly)) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff Rloc (maximalIdealAt (0 : Fin 1 → ℂ)),
        Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff]
      have hev : MvPolynomial.eval 0
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) u_poly) =
          u_poly.eval 0 := by
        change (MvPolynomial.aeval (0 : Fin 1 → ℂ))
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) u_poly) =
          Polynomial.aeval (0 : ℂ) u_poly
        rw [← Polynomial.aeval_algHom_apply]; simp
      exact hev ▸ hu0
    obtain ⟨v_inv, hv_inv⟩ := hunit_u.exists_right_inv
    have hmul := I_loc.mul_mem_right v_inv (Ideal.subset_span (Set.mem_range_self 0))
    have hq₀_map : φ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) q₀) =
        φ (MvPolynomial.X 0 ^ μ) *
          φ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) u_poly) := by
      rw [hu_eq, map_mul, map_pow, Polynomial.aeval_X, map_mul]
    rw [hq₀_map, mul_assoc, hv_inv, mul_one] at hmul
    exact hmul
  rw [complexIntersectionMult]
  refine (length_loc_quotient_eq_length_poly_quotient
    (fun _ : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) q₀)
    (J_poly := J_μ) (N := μ)
    (Ideal.subset_span rfl) (fun _ ↦ Polynomial.X) (fun _ ↦ Polynomial.eval_X)
    (MvPolynomial.X 0) (by simp) (fun _ ↦ ?_) (fun q hq_mem ↦ ?_) (fun j ↦ ?_)).trans
      (length_quotient_X_pow μ)
  · rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_X_left_apply,
      Ideal.mem_span_singleton, hu_eq]
    exact dvd_mul_right _ _
  · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 hq_mem
    rw [map_mul, map_pow, Polynomial.aeval_X, map_mul]
    exact I_loc.mul_mem_right _ hXμ_mem
  · rw [Subsingleton.elim j 0, Polynomial.aeval_X, sub_self, map_zero]; exact I_loc.zero_mem

private theorem pderiv_aeval_translate {t : ℕ} (k : Fin t) (v : Fin t → ℂ)
    (F : MvPolynomial (Fin t) ℂ) :
    MvPolynomial.pderiv k
        (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (v j)) F) =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (v j))
        (MvPolynomial.pderiv k F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ha]
    congr 1
    by_cases hj : j = k
    · subst hj; simp
    · simp [MvPolynomial.pderiv_X_of_ne hj]

private theorem exists_poly_add_pow_mul_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (N : ℕ) :
    ∃ (P : ℂ[X]) (r : ℂ → ℂ), AnalyticAt ℂ r 0 ∧
      ∀ᶠ y in 𝓝 (0 : ℂ), f y = P.eval y + y ^ N * r y := by
  induction N generalizing f with
  | zero => exact ⟨0, f, hf, .of_forall fun y ↦ by simp⟩
  | succ N ih =>
    obtain ⟨Q, r, hr, heq⟩ := ih (hf.dslope 0)
    refine ⟨Polynomial.C (f 0) + Polynomial.X * Q, r, hr, ?_⟩
    filter_upwards [heq] with y hy
    have hd : f y = f 0 + y * dslope f 0 y := by
      have := sub_smul_dslope f 0 y
      simp only [sub_zero, smul_eq_mul] at this; linear_combination -this
    rw [hd, hy]; simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]; ring

private theorem sub_aeval_dvd_X_one_sub {P : ℂ[X]} (Q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.X 1 - Polynomial.aeval (MvPolynomial.X 0) P ∣
      Q - MvPolynomial.aeval ![MvPolynomial.X 0, Polynomial.aeval (MvPolynomial.X 0) P] Q := by
  let J : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span {MvPolynomial.X 1 - Polynomial.aeval (MvPolynomial.X 0) P}
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  let φ₁ := Ideal.Quotient.mkₐ ℂ J
  let φ₂ := φ₁.comp (MvPolynomial.aeval ![MvPolynomial.X 0, Polynomial.aeval (MvPolynomial.X 0) P])
  have hφ : φ₁ = φ₂ := by
    ext j; fin_cases j
    · simp [φ₁, φ₂]
    · simp only [φ₁, φ₂, AlgHom.comp_apply, Fin.mk_one, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
  exact congrArg (fun ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _ ↦ ψ Q) hφ

private theorem exists_eval_add_pow_mul_analyticAt {P : ℂ[X]} {r : ℂ → ℂ} (hr : AnalyticAt ℂ r 0)
    (N : ℕ) (Q : MvPolynomial (Fin 2) ℂ) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s 0 ∧ ∀ y : ℂ,
      MvPolynomial.eval ![y, P.eval y + y ^ N * r y] Q =
        (MvPolynomial.aeval ![Polynomial.X, P] Q).eval y + y ^ N * s y := by
  let Q₁ : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 2] Q
  let Q₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] Q
  have hdvd : MvPolynomial.X 2 ∣ Q₁ - Q₂ := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    let J := Ideal.span ({MvPolynomial.X 2} : Set (MvPolynomial (Fin 3) ℂ))
    let ψ₁ := (Ideal.Quotient.mkₐ ℂ J).comp
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 2])
    let ψ₂ := (Ideal.Quotient.mkₐ ℂ J).comp
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1])
    have hψ : ψ₁ = ψ₂ := by
      ext j; fin_cases j
      · simp [ψ₁, ψ₂]
      · simp only [ψ₁, ψ₂, AlgHom.comp_apply, Fin.mk_one, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, Ideal.Quotient.mkₐ_eq_mk, map_add]
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), add_zero]
    exact congrArg (fun ψ ↦ ψ Q) hψ
  obtain ⟨K, hK⟩ := hdvd
  let s : ℂ → ℂ := fun y ↦ r y * MvPolynomial.eval ![y, P.eval y, y ^ N * r y] K
  have hs_an : AnalyticAt ℂ s 0 := by
    have hcoord : ∀ i : Fin 3, AnalyticAt ℂ (fun y : ℂ ↦ (![y, P.eval y, y ^ N * r y] :
        Fin 3 → ℂ) i) 0 := fun i ↦ by
      fin_cases i
      · exact analyticAt_id
      · exact (AnalyticOnNhd.eval_polynomial P) 0 trivial
      · exact (analyticAt_id.fun_pow N).fun_mul hr
    exact hr.fun_mul (by simpa only [MvPolynomial.aeval_eq_eval] using
      AnalyticAt.aeval_mvPolynomial hcoord K)
  refine ⟨s, hs_an, fun y ↦ ?_⟩
  have hev := congrArg (MvPolynomial.aeval ![y, P.eval y, y ^ N * r y]) hK
  have hQ₁ : MvPolynomial.aeval ![y, P.eval y, y ^ N * r y] Q₁ =
      MvPolynomial.eval ![y, P.eval y + y ^ N * r y] Q := by
    change (MvPolynomial.aeval ![y, P.eval y, y ^ N * r y])
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 2] Q) =
      MvPolynomial.aeval ![y, P.eval y + y ^ N * r y] Q
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun u ↦ MvPolynomial.aeval u Q) (funext fun j ↦ by fin_cases j <;> simp)
  have hQ₂ : MvPolynomial.aeval ![y, P.eval y, y ^ N * r y] Q₂ =
      (MvPolynomial.aeval ![Polynomial.X, P] Q).eval y := by
    change (MvPolynomial.aeval ![y, P.eval y, y ^ N * r y])
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] Q) =
      Polynomial.aeval y (MvPolynomial.aeval ![Polynomial.X, P] Q)
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    exact congrArg (fun u ↦ MvPolynomial.aeval u Q) (funext fun j ↦ by fin_cases j <;> simp)
  have hX2 : MvPolynomial.aeval ![y, P.eval y, y ^ N * r y]
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) = y ^ N * r y := by simp
  rw [map_sub, map_mul, hQ₁, hQ₂, hX2, MvPolynomial.aeval_eq_eval] at hev
  dsimp [s]; linear_combination hev

private theorem pow_maximalIdeal_le_of_length_eq {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} {m : ℕ} (hlen : Module.length R (R ⧸ I) = (m : ℕ∞)) :
    (IsLocalRing.maximalIdeal R) ^ (m + 1) ≤ I := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  have hfin : IsFiniteLength R (R ⧸ I) :=
    Module.length_ne_top_iff.1 (hlen ▸ ENat.natCast_ne_top m)
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hfin).1
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hfin).2
  let M : ℕ → Submodule R (R ⧸ I) := fun k ↦ (𝔪 ^ k) • ⊤
  have hdec : ∀ k, M (k + 1) ≤ M k := fun k ↦ by
    change (𝔪 ^ (k + 1)) • ⊤ ≤ M k
    rw [pow_succ', mul_smul]; exact Submodule.smul_le_right
  have hM_bot : M (m + 1) = ⊥ := by
    by_contra hne
    have hstrict : ∀ k < m + 1, M (k + 1) < M k := fun k hk ↦
      lt_of_le_of_ne (hdec k) fun heq ↦ hne <| by
        have hk_bot : M k = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 (M k)
          (IsNoetherian.noetherian _) (by
            have : 𝔪 • M k = M (k + 1) := by dsimp [M]; rw [pow_succ', mul_smul]
            rw [this, heq])
          ((IsLocalRing.ringJacobson_eq_maximalIdeal R).symm ▸ le_rfl)
        have hmono : ∀ a b, a ≤ b → M b ≤ M a := fun a b hab ↦ by
          induction hab with | refl => exact le_rfl | step _ ih => exact (hdec _).trans ih
        exact le_bot_iff.1 ((hmono k (m + 1) hk.le).trans hk_bot.le)
    have hht : ∀ j ≤ m + 1, (j : ℕ∞) ≤ Order.height (M (m + 1 - j)) := fun j hj ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hsub : m + 1 - (j + 1) + 1 = m + 1 - j := by omega
        exact Order.add_one_le_of_lt ((ih (by omega)).trans_lt
          (Submodule.height_strictMono (hsub ▸ hstrict (m + 1 - (j + 1)) (by omega))))
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ Module.length R (R ⧸ I) := by
      rw [Module.length_eq_height]; exact (hht (m + 1) le_rfl).trans (Order.height_mono le_top)
    rw [hlen, Nat.cast_le] at hle; omega
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hmem : x • (1 : R ⧸ I) ∈ M (m + 1) := Submodule.smul_mem_smul hx Submodule.mem_top
  rwa [hM_bot, Submodule.mem_bot, Algebra.smul_def, mul_one] at hmem

/-- **Walker's implicit plane-curve intersection multiplicity theorem.** If `F, G ∈ ℂ[y, z]`
intersect at `w = (w_0, w_1)` with finite positive intersection multiplicity `m`, `(∂F/∂z)(w) ≠ 0`,
and `z = ξ(y)` is an analytic branch through `w` along which `F(y, ξ(y)) = 0` near `w_0`, then
`y ↦ G(y, ξ(y))` has analytic order of vanishing `m` at `w_0`. -/
theorem complexIntersectionMult_pair_eq_analyticOrderAt {F G : MvPolynomial (Fin 2) ℂ}
    {w : Fin 2 → ℂ} {m : ℕ} (hm_pos : 0 < m)
    (hm : complexIntersectionMult ![F, G] w = m)
    (hFz : MvPolynomial.eval w (MvPolynomial.pderiv 1 F) ≠ 0)
    {ξ : ℂ → ℂ} (hξ_an : AnalyticAt ℂ ξ (w 0)) (hξ_val : ξ (w 0) = w 1)
    (hFξ : ∀ᶠ y in 𝓝 (w 0), MvPolynomial.eval ![y, ξ y] F = 0) :
    analyticOrderAt (fun y ↦ MvPolynomial.eval ![y, ξ y] G) (w 0) = m := by
  let τ : Fin 2 → MvPolynomial (Fin 2) ℂ := fun j ↦ MvPolynomial.X j + MvPolynomial.C (w j)
  let F₀ := MvPolynomial.aeval τ F; let G₀ := MvPolynomial.aeval τ G
  let ξ₀ : ℂ → ℂ := fun y ↦ ξ (y + w 0) - w 1
  have hm₀ : complexIntersectionMult ![F₀, G₀] 0 = m := by
    have hFG : (fun i : Fin 2 ↦ MvPolynomial.aeval τ (![F, G] i)) = ![F₀, G₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hFG, complexIntersectionMult_translate, zero_add, hm]
  have hξ₀_an : AnalyticAt ℂ ξ₀ 0 :=
    (hξ_an.comp_of_eq (analyticAt_id.fun_add analyticAt_const) (zero_add _)).fun_sub
      analyticAt_const
  have hξ₀_val : ξ₀ 0 = 0 := by simp [ξ₀, hξ_val]
  have heval_shift (y z : ℂ) (Q : MvPolynomial (Fin 2) ℂ) :
      MvPolynomial.eval ![y, z] (MvPolynomial.aeval τ Q) =
        MvPolynomial.eval ![y + w 0, z + w 1] Q := by
    change MvPolynomial.aeval ![y, z] (MvPolynomial.aeval τ Q) =
      MvPolynomial.aeval ![y + w 0, z + w 1] Q
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun u ↦ MvPolynomial.aeval u Q) (funext fun j ↦ by fin_cases j <;> simp [τ])
  have hF₀ξ₀ : ∀ᶠ y in 𝓝 (0 : ℂ), MvPolynomial.eval ![y, ξ₀ y] F₀ = 0 := by
    have htr : Tendsto (fun y : ℂ ↦ y + w 0) (𝓝 0) (𝓝 (w 0)) := by
      simpa using (continuous_add_const (w 0)).continuousAt (x := (0 : ℂ)).tendsto
    filter_upwards [htr.eventually hFξ] with y hy
    change MvPolynomial.eval ![y, ξ (y + w 0) - w 1] (MvPolynomial.aeval τ F) = 0
    rwa [heval_shift, sub_add_cancel]
  have hF₀z : MvPolynomial.eval 0 (MvPolynomial.pderiv 1 F₀) ≠ 0 := by
    have h00 : (![(0 : ℂ), 0] : Fin 2 → ℂ) = 0 := by ext j; fin_cases j <;> rfl
    have hw_eta : ![w 0, w 1] = w := by ext j; fin_cases j <;> rfl
    change MvPolynomial.eval 0 (MvPolynomial.pderiv 1 (MvPolynomial.aeval τ F)) ≠ 0
    rwa [pderiv_aeval_translate, ← h00, heval_shift, zero_add, zero_add, hw_eta]
  suffices h0_ord : analyticOrderAt (fun y ↦ MvPolynomial.eval ![y, ξ₀ y] G₀) 0 = m by
    have htr : AnalyticAt ℂ (fun y : ℂ ↦ y + w 0) 0 := analyticAt_id.fun_add analyticAt_const
    have htr' : deriv (fun y ↦ y + w 0) 0 ≠ 0 := by
      rw [deriv_add_const, deriv_id'']; exact one_ne_zero
    have hfn : (fun y ↦ MvPolynomial.eval ![y, ξ₀ y] G₀) =
        (fun y ↦ MvPolynomial.eval ![y, ξ y] G) ∘ (fun y ↦ y + w 0) := funext fun y ↦ by
      change MvPolynomial.eval ![y, ξ (y + w 0) - w 1] (MvPolynomial.aeval τ G) = _
      rw [heval_shift, sub_add_cancel]; rfl
    rwa [hfn, analyticOrderAt_comp_of_deriv_ne_zero htr htr', zero_add] at h0_ord
  set N := m + 1
  let Rloc := Localization.AtPrime (maximalIdealAt (0 : Fin 2 → ℂ))
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) Rloc
  let I_FG := Ideal.span (Set.range fun i : Fin 2 ↦ φ (![F₀, G₀] i))
  have h𝔪N_le : (IsLocalRing.maximalIdeal Rloc) ^ N ≤ I_FG :=
    pow_maximalIdeal_le_of_length_eq hm₀
  obtain ⟨P, r, hr_an, hξ₀_eq⟩ := exists_poly_add_pow_mul_of_analyticAt hξ₀_an N
  have hP0 : P.eval 0 = 0 := by
    have h0 := hξ₀_eq.self_of_nhds
    rw [hξ₀_val, zero_pow (by omega : N ≠ 0), zero_mul, add_zero] at h0; exact h0.symm
  let y_var : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  let z_var : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  let p_mv : MvPolynomial (Fin 2) ℂ := Polynomial.aeval y_var P
  let f_0 : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, P] F₀
  let g_0 : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, P] G₀
  have hsub_eq (Q : MvPolynomial (Fin 2) ℂ) :
      MvPolynomial.aeval ![y_var, p_mv] Q =
        Polynomial.aeval y_var (MvPolynomial.aeval ![Polynomial.X, P] Q) := by
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun u ↦ MvPolynomial.aeval u Q)
      (funext fun j ↦ by fin_cases j <;> simp [y_var, p_mv])
  obtain ⟨H_F, hHF_eq⟩ := sub_aeval_dvd_X_one_sub (P := P) F₀
  obtain ⟨H_G, hHG_eq⟩ := sub_aeval_dvd_X_one_sub (P := P) G₀
  have hHF0 : MvPolynomial.eval 0 H_F ≠ 0 := by
    have hpderiv_y : ∀ q : ℂ[X], MvPolynomial.pderiv 1 (Polynomial.aeval y_var q) = 0 := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | monomial n c => simp [y_var]
    have hF₀_decomp : F₀ = Polynomial.aeval y_var f_0 + (z_var - p_mv) * H_F := by
      have := hHF_eq; rw [hsub_eq] at this; linear_combination this
    have hpderiv := congrArg (MvPolynomial.pderiv 1) hF₀_decomp
    rw [map_add, hpderiv_y f_0, zero_add, MvPolynomial.pderiv_mul, map_sub,
      show MvPolynomial.pderiv 1 z_var = 1 by simp [z_var], hpderiv_y P, sub_zero, one_mul]
      at hpderiv
    have hev := congrArg (MvPolynomial.eval 0) hpderiv
    have hpmv0 : MvPolynomial.eval 0 p_mv = P.eval 0 := by
      change (MvPolynomial.aeval (0 : Fin 2 → ℂ)) (Polynomial.aeval y_var P) =
        Polynomial.aeval (0 : ℂ) P
      rw [← Polynomial.aeval_algHom_apply]; simp [y_var]
    rw [map_add, map_mul, map_sub, show MvPolynomial.eval 0 z_var = 0 by simp [z_var], hpmv0, hP0,
      sub_zero, zero_mul, add_zero] at hev
    exact hev ▸ hF₀z
  obtain ⟨s_F, hsF_an, hsF_eq⟩ := exists_eval_add_pow_mul_analyticAt (P := P) hr_an N F₀
  have hord_pow_mul {s : ℂ → ℂ} (hs : AnalyticAt ℂ s 0) :
      (N : ℕ∞) ≤ analyticOrderAt (fun y ↦ y ^ N * s y) 0 := by
    have hpow_an : AnalyticAt ℂ (fun y : ℂ ↦ y ^ N) 0 := analyticAt_id.pow N
    have h1 : analyticOrderAt (fun y : ℂ ↦ y ^ N) 0 = (N : ℕ∞) := by
      have hfn : (fun y : ℂ ↦ y ^ N) = (fun x : ℂ ↦ x - 0) ^ N := funext fun y ↦ by simp
      rw [hfn, analyticOrderAt_centeredMonomial]
    change (N : ℕ∞) ≤ analyticOrderAt ((fun y : ℂ ↦ y ^ N) * s) 0
    rw [analyticOrderAt_mul hpow_an hs, h1]; exact le_self_add
  have hf0_dvd : Polynomial.X ^ N ∣ f_0 := by
    by_cases hf0_zero : f_0 = 0
    · rw [hf0_zero]; exact dvd_zero _
    · have hf0_ev : (fun y ↦ f_0.eval y) =ᶠ[𝓝 (0 : ℂ)] fun y ↦ -(y ^ N * s_F y) := by
        filter_upwards [hF₀ξ₀, hξ₀_eq] with y hy0 hyξ
        rw [hyξ, hsF_eq y] at hy0; linear_combination hy0
      have hord : (N : ℕ∞) ≤ analyticOrderAt (fun y ↦ f_0.eval y) 0 := by
        rw [analyticOrderAt_congr hf0_ev]
        change (N : ℕ∞) ≤ analyticOrderAt (-(fun y ↦ y ^ N * s_F y)) 0
        rw [analyticOrderAt_neg]; exact hord_pow_mul hsF_an
      rw [Polynomial.analyticOrderAt_eval hf0_zero 0, Nat.cast_le] at hord
      obtain ⟨q_f, hqf, -⟩ :=
        Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f_0 hf0_zero 0
      simp only [C_0, sub_zero] at hqf
      rw [hqf]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hord) _
  have hyN_mem : φ (y_var ^ N) ∈ I_FG := h𝔪N_le (by
    rw [map_pow]; refine Ideal.pow_mem_pow ?_ N
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsLocalization.AtPrime.isUnit_to_map_iff Rloc (maximalIdealAt (0 : Fin 2 → ℂ)),
      Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff, not_not]; simp [y_var])
  have hf0_mem : φ (Polynomial.aeval y_var f_0) ∈ I_FG := by
    obtain ⟨q_f, hqf⟩ := hf0_dvd
    rw [hqf, map_mul, map_pow, Polynomial.aeval_X, map_mul]; exact I_FG.mul_mem_right _ hyN_mem
  have hzp_mem : φ (z_var - p_mv) ∈ I_FG := by
    have hunit_H : IsUnit (φ H_F) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff Rloc (maximalIdealAt (0 : Fin 2 → ℂ)) H_F).2 hHF0
    obtain ⟨u_inv, hu_inv⟩ := hunit_H.exists_right_inv
    have hmul := I_FG.mul_mem_right u_inv
      (map_sub φ F₀ _ ▸ I_FG.sub_mem (Ideal.subset_span (Set.mem_range_self 0)) hf0_mem)
    have hHF_eq' : F₀ - Polynomial.aeval y_var f_0 = (z_var - p_mv) * H_F := by
      rwa [hsub_eq] at hHF_eq
    rwa [hHF_eq', map_mul, mul_assoc, hu_inv, mul_one] at hmul
  have hg0_mem : φ (Polynomial.aeval y_var g_0) ∈ I_FG := by
    have hHG_eq' : G₀ - Polynomial.aeval y_var g_0 = (z_var - p_mv) * H_G := by
      rwa [hsub_eq] at hHG_eq
    have hdiff : φ G₀ - φ (Polynomial.aeval y_var g_0) ∈ I_FG := by
      rw [← map_sub, hHG_eq', map_mul]; exact I_FG.mul_mem_right _ hzp_mem
    simpa using I_FG.sub_mem (Ideal.subset_span (Set.mem_range_self 1)) hdiff
  let J_poly : Ideal ℂ[X] := Ideal.span ({g_0, Polynomial.X ^ N} : Set ℂ[X])
  have hlen_B : Module.length ℂ[X] (ℂ[X] ⧸ J_poly) = (m : ℕ∞) := by
    refine (length_loc_quotient_eq_length_poly_quotient ![F₀, G₀] (J_poly := J_poly) (N := N)
      (Ideal.subset_span (by simp)) ![Polynomial.X, P]
      (fun j ↦ by fin_cases j <;> simp [hP0]) y_var (by simp [y_var])
      (fun i ↦ ?_) (fun q hq ↦ ?_) (fun j ↦ ?_)).symm.trans hm₀
    · fin_cases i
      · obtain ⟨q_f, hqf⟩ := hf0_dvd
        change f_0 ∈ J_poly; rw [hqf]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.subset_span (Set.mem_insert g_0 _)
    · rcases Ideal.mem_span_pair.1 hq with ⟨a, b, rfl⟩
      rw [map_add, map_mul, map_mul, map_pow, Polynomial.aeval_X, map_add, map_mul, map_mul]
      exact I_FG.add_mem (I_FG.mul_mem_left _ hg0_mem) (I_FG.mul_mem_left _ hyN_mem)
    · fin_cases j
      · simp [y_var]
      · exact hzp_mem
  have hg0_ne : g_0 ≠ 0 := fun hg0_zero ↦ by
    have hJ : J_poly = Ideal.span ({Polynomial.X ^ N} : Set ℂ[X]) := by simp [J_poly, hg0_zero]
    have hlen_N : Module.length ℂ[X] (ℂ[X] ⧸ J_poly) = (N : ℕ∞) :=
      (length_quotient_eq_of_ringEquiv (Ideal.quotEquivOfEq hJ)).trans (length_quotient_X_pow N)
    have hNm : N = m := Nat.cast_injective (hlen_N.symm.trans hlen_B)
    omega
  obtain ⟨u_g, hug_eq, hug_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g_0 hg0_ne 0
  set μ := g_0.rootMultiplicity 0
  have hug0 : u_g.eval 0 ≠ 0 := fun h0 ↦ hug_ndvd (Polynomial.dvd_iff_isRoot.2 h0)
  simp only [C_0, sub_zero] at hug_eq
  have hJ_min : J_poly = Ideal.span ({Polynomial.X ^ min μ N} : Set ℂ[X]) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro q (rfl | hXN)
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton, hug_eq]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (Polynomial.X : ℂ[X]) (min_le_left μ N)) _
      · rw [Set.mem_singleton_iff.1 hXN, SetLike.mem_coe, Ideal.mem_span_singleton]
        exact pow_dvd_pow (Polynomial.X : ℂ[X]) (min_le_right μ N)
    · rw [Ideal.span_singleton_le_iff_mem]
      rcases le_total N μ with hNμ | hμN
      · rw [min_eq_right hNμ]; exact Ideal.subset_span (by simp)
      · rw [min_eq_left hμN]
        have hcop : IsCoprime u_g (Polynomial.X ^ (N - μ)) :=
          (Polynomial.irreducible_X.coprime_iff_not_dvd.2 fun hdvd ↦
            hug0 (by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact Polynomial.X_dvd_iff.1 hdvd)
            ).symm.pow_right
        obtain ⟨a, b, hab⟩ := hcop
        have h1 : a * g_0 + b * Polynomial.X ^ N = Polynomial.X ^ μ := by
          have hexp : (Polynomial.X : ℂ[X]) ^ μ * Polynomial.X ^ (N - μ) = Polynomial.X ^ N := by
            rw [← pow_add, Nat.add_sub_of_le hμN]
          calc a * g_0 + b * Polynomial.X ^ N
              = Polynomial.X ^ μ * (a * u_g + b * Polynomial.X ^ (N - μ)) := by
                rw [hug_eq, ← hexp]; ring
            _ = Polynomial.X ^ μ := by rw [hab, mul_one]
        rw [← h1]
        exact J_poly.add_mem (J_poly.mul_mem_left a (Ideal.subset_span (by simp)))
          (J_poly.mul_mem_left b (Ideal.subset_span (by simp)))
  have hlen_min : Module.length ℂ[X] (ℂ[X] ⧸ J_poly) = ((min μ N : ℕ) : ℕ∞) :=
    (length_quotient_eq_of_ringEquiv (Ideal.quotEquivOfEq hJ_min)).trans (length_quotient_X_pow _)
  have hmin_eq : min μ N = m := Nat.cast_injective (hlen_min.symm.trans hlen_B)
  have hμ_eq : μ = m := by
    rcases le_total μ N with hμN | hNμ
    · rwa [min_eq_left hμN] at hmin_eq
    · rw [min_eq_right hNμ] at hmin_eq; omega
  obtain ⟨s_G, hsG_an, hsG_eq⟩ := exists_eval_add_pow_mul_analyticAt (P := P) hr_an N G₀
  have hG₀_ev : (fun y ↦ MvPolynomial.eval ![y, ξ₀ y] G₀) =ᶠ[𝓝 (0 : ℂ)]
      fun y ↦ g_0.eval y + y ^ N * s_G y := by
    filter_upwards [hξ₀_eq] with y hy; rw [hy, hsG_eq y]
  have hord_g0 : analyticOrderAt (fun y ↦ g_0.eval y) 0 = (m : ℕ∞) := by
    rw [Polynomial.analyticOrderAt_eval hg0_ne 0]; exact congrArg Nat.cast hμ_eq
  rw [analyticOrderAt_congr hG₀_ev]
  change analyticOrderAt ((fun y ↦ g_0.eval y) + (fun y ↦ y ^ N * s_G y)) 0 = (m : ℕ∞)
  rw [analyticOrderAt_add_eq_left_of_lt (by
    rw [hord_g0]
    exact lt_of_lt_of_le (Nat.cast_lt.2 (by omega : m < N)) (hord_pow_mul hsG_an)), hord_g0]

/-- A real fiber polynomial system `F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ` has *constant
total complex multiplicity* `N` over `S ⊆ ℝ^d` if at every `x ∈ S`, the complex common zero locus
in `ℂ^t` of `F(x, ·)` is finite and the sum of its local complex intersection multiplicities
equals `N`. -/
def HasConstantTotalComplexMultiplicity {d t : ℕ}
    (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ) (S : Set (Fin d → ℝ)) (N : ℕ) : Prop :=
  ∀ x ∈ S, ∃ W : Finset (Fin t → ℂ),
    (↑W : Set (Fin t → ℂ)) =
      {w : Fin t → ℂ | ∀ i,
        MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun j ↦ (x j : ℂ)) (F i)) = 0} ∧
    ∑ w ∈ W,
      complexIntersectionMult
        (fun i ↦ specializeBase (algebraMap ℝ ℂ) (fun j ↦ (x j : ℂ)) (F i)) w = (N : ℕ∞)

@[simp, grind =] theorem hasConstantTotalComplexMultiplicity_iff {d t : ℕ}
    {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ} {S : Set (Fin d → ℝ)} {N : ℕ} :
    HasConstantTotalComplexMultiplicity F S N ↔
      ∀ x ∈ S, ∃ W : Finset (Fin t → ℂ),
        (↑W : Set (Fin t → ℂ)) =
          {w : Fin t → ℂ | ∀ i,
            MvPolynomial.eval w
              (specializeBase (algebraMap ℝ ℂ) (fun j ↦ (x j : ℂ)) (F i)) = 0} ∧
        ∑ w ∈ W,
          complexIntersectionMult
            (fun i ↦ specializeBase (algebraMap ℝ ℂ) (fun j ↦ (x j : ℂ)) (F i)) w = (N : ℕ∞) :=
  Iff.rfl

end IntersectionMultiplicity

end AlgebraicGeometry
