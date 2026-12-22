module

public import PaperLib.Optimization.SumOfSquares.SOSConvex
public import PaperLib.RingTheory.SegreSubalgebra.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.RestrictSupport

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Bihomogeneous Forms, Symmetric Biquadratics, and Bidegree Sum-of-Squares Cones

This module develops the bihomogeneous, symmetric bihomogeneous, and biquadratic polynomial
foundations over arbitrary commutative semirings and `ℝ`:

1. **Bihomogeneous and biquadratic forms**: `IsBihomogeneous`, `IsBiquadratic`,
   `bihomogeneousSubmodule`, `biquadraticSubmodule`, the tensor/matrix biquadratic constructors
   `biquadraticPoly` and `biquadraticOfMatrix`, factor-swap involution `factorSwapAlgEquiv`,
   diagonal pullback `diagonalRestrictAlgHom`, symmetric submodules `symBihomogeneousSubmodule`
   and `symBiquadraticSubmodule`, and the real bidegree SOS cone `IsBidegreeSOS` /
   `bidegreeSOSCone`.
2. **Monomial bases and exact rank formulas**: `bihomMonomialBasis` and `symBihomMonomialBasis`
   over any commutative semiring, giving exact `Module.finrank` formulas
   `(Fintype.card σ).multichoose d₁ * (Fintype.card ρ).multichoose d₂` and
   `((Fintype.card σ).multichoose d + 1).choose 2`, specializing to `36` and `21` for ternary
   biquadratics.
3. **Degree-exact bidegree SOS decomposition**: any nonzero real sum of squares of bidegree
   `(d₁, d₂)` has even bidegree `(2 * a, 2 * b)` with every summand of bidegree `(a, b)`,
   together with the single-block `Y`-degree analogue (`isWeightedHomogeneous_inr_of_sum_sq`).
4. **Concrete `Fin 2` witnesses**: positive and negative witnesses for `IsBiquadratic`,
   `IsSymBiquadratic`, and `IsBidegreeSOS`.

## Main declarations

* `Optimization.SumOfSquares.IsBihomogeneous`, `Optimization.SumOfSquares.IsBiquadratic`,
  `Optimization.SumOfSquares.bihomogeneousSubmodule`,
  `Optimization.SumOfSquares.biquadraticSubmodule`, `Optimization.SumOfSquares.biquadraticPoly`,
  `Optimization.SumOfSquares.biquadraticOfMatrix`, `Optimization.SumOfSquares.factorSwapAlgEquiv`,
  `Optimization.SumOfSquares.diagonalRestrictAlgHom`,
  `Optimization.SumOfSquares.IsSymBihomogeneous`,
  `Optimization.SumOfSquares.symBihomogeneousSubmodule`,
  `Optimization.SumOfSquares.IsSymBiquadratic`, `Optimization.SumOfSquares.symBiquadraticSubmodule`,
  `Optimization.SumOfSquares.IsBidegreeSOS`, `Optimization.SumOfSquares.bidegreeSOSCone`.
* `Optimization.SumOfSquares.bihomMonomialBasis`,
  `Optimization.SumOfSquares.finrank_bihomogeneousSubmodule`,
  `Optimization.SumOfSquares.finrank_biquadraticSubmodule`,
  `Optimization.SumOfSquares.symBihomMonomialBasis`,
  `Optimization.SumOfSquares.finrank_symBihomogeneousSubmodule`,
  `Optimization.SumOfSquares.finrank_biquadraticSubmodule_fin_three`,
  `Optimization.SumOfSquares.finrank_symBiquadraticSubmodule_fin_three`.
* `Optimization.SumOfSquares.isBihomogeneous_of_sum_sq_ne_zero`,
  `Optimization.SumOfSquares.isBihomogeneous_of_sum_sq`,
  `Optimization.SumOfSquares.isBidegreeSOS_iff_isBihomogeneous_and_isSumSq`,
  `Optimization.SumOfSquares.isWeightedHomogeneous_inr_of_sum_sq`.

## References

* Amir Ali Ahmadi, Grigoriy Blekherman, Pablo A. Parrilo, *Convex Ternary Quartics Are
  SOS-Convex*, arXiv:2404.14440 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Part 1: Bihomogeneous forms, symmetric biquadratics, and bidegree SOS cones -/

section BihomogeneousBasics

variable {σ ρ R : Type*} [CommSemiring R]

/-- A polynomial `F : MvPolynomial (σ ⊕ ρ) R` is *bihomogeneous of bidegree `(d₁, d₂)`* if it is
weighted homogeneous of degree `d₁` on `σ` and degree `d₂` on `ρ`. -/
def IsBihomogeneous (d₁ d₂ : ℕ) (F : MvPolynomial (σ ⊕ ρ) R) : Prop :=
  F.IsWeightedHomogeneous (Sum.elim (1 : σ → ℕ) 0) d₁ ∧
    F.IsWeightedHomogeneous (Sum.elim 0 (1 : ρ → ℕ)) d₂

/-- Definitional formula for `Optimization.SumOfSquares.IsBihomogeneous`. -/
theorem isBihomogeneous_def (d₁ d₂ : ℕ) (F : MvPolynomial (σ ⊕ ρ) R) :
    IsBihomogeneous d₁ d₂ F =
      (F.IsWeightedHomogeneous (Sum.elim (1 : σ → ℕ) 0) d₁ ∧
        F.IsWeightedHomogeneous (Sum.elim 0 (1 : ρ → ℕ)) d₂) := rfl

/-- Weighted-homogeneity characterization of `Optimization.SumOfSquares.IsBihomogeneous`. -/
@[simp, grind =]
theorem isBihomogeneous_iff (d₁ d₂ : ℕ) (F : MvPolynomial (σ ⊕ ρ) R) :
    IsBihomogeneous d₁ d₂ F ↔
      F.IsWeightedHomogeneous (Sum.elim (1 : σ → ℕ) 0) d₁ ∧
        F.IsWeightedHomogeneous (Sum.elim 0 (1 : ρ → ℕ)) d₂ := Iff.rfl

/-- Coefficient characterization of `IsBihomogeneous` via `degLeft` and `degRight`. -/
theorem isBihomogeneous_iff_degLeft_degRight {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R} :
    IsBihomogeneous d₁ d₂ F ↔
      ∀ ⦃e : σ ⊕ ρ →₀ ℕ⦄, F.coeff e ≠ 0 → degLeft e = d₁ ∧ degRight e = d₂ := by
  simp only [isBihomogeneous_iff, IsWeightedHomogeneous, ← degLeft_apply_eq_weight,
    ← degRight_apply_eq_weight, forall_and]

/-- Coordinate-sum characterization of `IsBihomogeneous` for finite index types. -/
theorem isBihomogeneous_iff_sum [Fintype σ] [Fintype ρ] {d₁ d₂ : ℕ}
    {F : MvPolynomial (σ ⊕ ρ) R} :
    IsBihomogeneous d₁ d₂ F ↔
      ∀ ⦃e : σ ⊕ ρ →₀ ℕ⦄, F.coeff e ≠ 0 →
        (∑ i : σ, e (Sum.inl i)) = d₁ ∧ (∑ j : ρ, e (Sum.inr j)) = d₂ := by
  simp only [isBihomogeneous_iff_degLeft_degRight, degLeft_eq_sum, degRight_eq_sum]

/-- Zero is bihomogeneous of every bidegree `(d₁, d₂)`. -/
theorem isBihomogeneous_zero (d₁ d₂ : ℕ) :
    IsBihomogeneous d₁ d₂ (0 : MvPolynomial (σ ⊕ ρ) R) :=
  ⟨isWeightedHomogeneous_zero R _ d₁, isWeightedHomogeneous_zero R _ d₂⟩

/-- Every constant polynomial is bihomogeneous of bidegree `(0, 0)`. -/
theorem isBihomogeneous_C (r : R) : IsBihomogeneous 0 0 (C r : MvPolynomial (σ ⊕ ρ) R) :=
  ⟨isWeightedHomogeneous_C _ r, isWeightedHomogeneous_C _ r⟩

/-- The constant polynomial `1` is bihomogeneous of bidegree `(0, 0)`. -/
theorem isBihomogeneous_one : IsBihomogeneous 0 0 (1 : MvPolynomial (σ ⊕ ρ) R) :=
  isBihomogeneous_C 1

/-- Each left variable `X (Sum.inl i)` is bihomogeneous of bidegree `(1, 0)`. -/
theorem isBihomogeneous_X_inl (i : σ) :
    IsBihomogeneous 1 0 (X (Sum.inl i) : MvPolynomial (σ ⊕ ρ) R) :=
  ⟨isWeightedHomogeneous_X R _ (Sum.inl i), isWeightedHomogeneous_X R _ (Sum.inl i)⟩

/-- Each right variable `X (Sum.inr j)` is bihomogeneous of bidegree `(0, 1)`. -/
theorem isBihomogeneous_X_inr (j : ρ) :
    IsBihomogeneous 0 1 (X (Sum.inr j) : MvPolynomial (σ ⊕ ρ) R) :=
  ⟨isWeightedHomogeneous_X R _ (Sum.inr j), isWeightedHomogeneous_X R _ (Sum.inr j)⟩

/-- A monomial `monomial e r` is bihomogeneous of bidegree `(degLeft e, degRight e)`. -/
theorem isBihomogeneous_monomial (e : σ ⊕ ρ →₀ ℕ) (r : R) :
    IsBihomogeneous (degLeft e) (degRight e) (monomial e r : MvPolynomial (σ ⊕ ρ) R) :=
  ⟨isWeightedHomogeneous_monomial _ e r (degLeft_apply_eq_weight e).symm,
    isWeightedHomogeneous_monomial _ e r (degRight_apply_eq_weight e).symm⟩

namespace IsBihomogeneous

/-- Sum of two `(d₁, d₂)`-bihomogeneous polynomials. -/
theorem add {d₁ d₂ : ℕ} {F G : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous d₁ d₂ F) (hG : IsBihomogeneous d₁ d₂ G) :
    IsBihomogeneous d₁ d₂ (F + G) :=
  ⟨hF.1.add hG.1, hF.2.add hG.2⟩

/-- Scalar multiple of a `(d₁, d₂)`-bihomogeneous polynomial. -/
theorem smul {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R} (hF : IsBihomogeneous d₁ d₂ F) (r : R) :
    IsBihomogeneous d₁ d₂ (r • F) := by
  rw [smul_eq_C_mul]; exact ⟨hF.1.C_mul r, hF.2.C_mul r⟩

/-- Multiplication by a constant preserves bidegree. -/
theorem C_mul {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R} (hF : IsBihomogeneous d₁ d₂ F) (r : R) :
    IsBihomogeneous d₁ d₂ (C r * F) :=
  ⟨hF.1.C_mul r, hF.2.C_mul r⟩

/-- Finite sums of `(d₁, d₂)`-bihomogeneous polynomials remain `(d₁, d₂)`-bihomogeneous. -/
theorem sum {κ : Type*} (s : Finset κ) (F : κ → MvPolynomial (σ ⊕ ρ) R) {d₁ d₂ : ℕ}
    (h : ∀ k ∈ s, IsBihomogeneous d₁ d₂ (F k)) : IsBihomogeneous d₁ d₂ (∑ k ∈ s, F k) :=
  ⟨IsWeightedHomogeneous.sum s F d₁ fun k hk ↦ (h k hk).1,
    IsWeightedHomogeneous.sum s F d₂ fun k hk ↦ (h k hk).2⟩

/-- Negation preserves bidegree over a commutative ring. -/
theorem neg {S : Type*} [CommRing S] {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) S}
    (hF : IsBihomogeneous d₁ d₂ F) : IsBihomogeneous d₁ d₂ (-F) :=
  ⟨hF.1.neg, hF.2.neg⟩

/-- Subtraction preserves bidegree over a commutative ring. -/
theorem sub {S : Type*} [CommRing S] {d₁ d₂ : ℕ} {F G : MvPolynomial (σ ⊕ ρ) S}
    (hF : IsBihomogeneous d₁ d₂ F) (hG : IsBihomogeneous d₁ d₂ G) :
    IsBihomogeneous d₁ d₂ (F - G) :=
  ⟨hF.1.sub hG.1, hF.2.sub hG.2⟩

/-- Multiplication adds bidegrees. -/
theorem mul {d₁ d₂ e₁ e₂ : ℕ} {F G : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous d₁ d₂ F) (hG : IsBihomogeneous e₁ e₂ G) :
    IsBihomogeneous (d₁ + e₁) (d₂ + e₂) (F * G) :=
  ⟨hF.1.mul hG.1, hF.2.mul hG.2⟩

/-- Natural powers scale both bidegrees. -/
theorem pow {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R} (hF : IsBihomogeneous d₁ d₂ F) (n : ℕ) :
    IsBihomogeneous (d₁ * n) (d₂ * n) (F ^ n) :=
  ⟨by simpa [nsmul_eq_mul, mul_comm] using hF.1.pow n,
    by simpa [nsmul_eq_mul, mul_comm] using hF.2.pow n⟩

/-- Base change preserves bidegree. -/
theorem map {S : Type*} [CommSemiring S] {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous d₁ d₂ F) (φ : R →+* S) :
    IsBihomogeneous d₁ d₂ (MvPolynomial.map φ F) := by
  rw [isBihomogeneous_iff_degLeft_degRight] at hF ⊢
  intro e he
  rw [coeff_map] at he
  exact hF fun h0 ↦ he (by rw [h0, map_zero])

/-- Every `(d₁, d₂)`-bihomogeneous polynomial is homogeneous of total degree `d₁ + d₂`. -/
theorem isHomogeneous {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous d₁ d₂ F) : F.IsHomogeneous (d₁ + d₂) := by
  rw [isBihomogeneous_iff_degLeft_degRight] at hF
  intro e he
  have hlr := hF he
  have hw : Finsupp.weight (1 : σ ⊕ ρ → ℕ) e = e.degree := by
    simp [Finsupp.degree_eq_weight_one, Pi.one_def]
  change Finsupp.weight (1 : σ ⊕ ρ → ℕ) e = d₁ + d₂
  rw [hw, ← degLeft_add_degRight, hlr.1, hlr.2]

/-- Left partial differentiation reduces the left bidegree by `1`. -/
theorem pderiv_inl {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous (d₁ + 1) d₂ F) (i : σ) :
    IsBihomogeneous d₁ d₂ (pderiv (Sum.inl i) F) :=
  ⟨hF.1.pderiv rfl, hF.2.pderiv (by simp)⟩

/-- Right partial differentiation reduces the right bidegree by `1`. -/
theorem pderiv_inr {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous d₁ (d₂ + 1) F) (j : ρ) :
    IsBihomogeneous d₁ d₂ (pderiv (Sum.inr j) F) :=
  ⟨hF.1.pderiv (by simp), hF.2.pderiv rfl⟩

/-- Left Euler partial-derivative identity for `(d₁, d₂)`-bihomogeneous polynomials. -/
theorem sum_X_inl_mul_pderiv [Fintype σ] [Finite ρ] {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous d₁ d₂ F) :
    ∑ i : σ, X (Sum.inl i) * pderiv (Sum.inl i) F = d₁ • F := by
  cases nonempty_fintype ρ
  have h := hF.1.sum_weight_X_mul_pderiv
  rw [Fintype.sum_sum_type] at h
  simpa using h

/-- Right Euler partial-derivative identity for `(d₁, d₂)`-bihomogeneous polynomials. -/
theorem sum_X_inr_mul_pderiv [Finite σ] [Fintype ρ] {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous d₁ d₂ F) :
    ∑ j : ρ, X (Sum.inr j) * pderiv (Sum.inr j) F = d₂ • F := by
  cases nonempty_fintype σ
  have h := hF.2.sum_weight_X_mul_pderiv
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.one_apply, zero_smul, one_smul,
    Finset.sum_const_zero, zero_add] at h
  exact h

private lemma eval_weighted_smul {ι : Type*} {w : ι → ℕ} {d : ℕ} {F : MvPolynomial ι R}
    (hF : F.IsWeightedHomogeneous w d) (a : R) (f : ι → R) :
    eval (fun i ↦ a ^ w i * f i) F = a ^ d * eval f F := by
  induction hF using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => simp [map_add, hp, hq, mul_add]
  | monomial e r he =>
    simp only [eval_monomial]
    have hprod : e.prod (fun i k ↦ (a ^ w i * f i) ^ k) =
        a ^ d * e.prod (fun i k ↦ f i ^ k) := by
      have hp1 : e.prod (fun i k ↦ (a ^ w i * f i) ^ k) =
          e.prod (fun i k ↦ a ^ (w i * k) * f i ^ k) :=
        Finsupp.prod_congr fun i _ ↦ by rw [mul_pow, pow_mul]
      rw [hp1, Finsupp.prod_mul]
      congr 1
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← he, Finsupp.weight_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [hprod]
    ring

/-- Left scaling identity for `(d₁, d₂)`-bihomogeneous polynomials. -/
theorem eval_smul_left {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R} (hF : IsBihomogeneous d₁ d₂ F)
    (a : R) (x : σ → R) (y : ρ → R) :
    eval (Sum.elim (a • x) y) F = a ^ d₁ * eval (Sum.elim x y) F := by
  have h : Sum.elim (a • x) y =
      fun v ↦ a ^ (Sum.elim (1 : σ → ℕ) (0 : ρ → ℕ) v) * Sum.elim x y v := by
    ext (i | j) <;> simp [smul_eq_mul]
  rw [h]
  exact eval_weighted_smul hF.1 a (Sum.elim x y)

/-- Right scaling identity for `(d₁, d₂)`-bihomogeneous polynomials. -/
theorem eval_smul_right {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R} (hF : IsBihomogeneous d₁ d₂ F)
    (b : R) (x : σ → R) (y : ρ → R) :
    eval (Sum.elim x (b • y)) F = b ^ d₂ * eval (Sum.elim x y) F := by
  have h : Sum.elim x (b • y) =
      fun v ↦ b ^ (Sum.elim (0 : σ → ℕ) (1 : ρ → ℕ) v) * Sum.elim x y v := by
    ext (i | j) <;> simp [smul_eq_mul]
  rw [h]
  exact eval_weighted_smul hF.2 b (Sum.elim x y)

/-- Pointwise bihomogeneous scaling identity. -/
theorem eval_smul {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R} (hF : IsBihomogeneous d₁ d₂ F)
    (a b : R) (x : σ → R) (y : ρ → R) :
    eval (Sum.elim (a • x) (b • y)) F = a ^ d₁ * b ^ d₂ * eval (Sum.elim x y) F := by
  rw [hF.eval_smul_left, hF.eval_smul_right, mul_assoc]

/-- A `(0, d₂)`-bihomogeneous polynomial does not depend on the left block `x`. -/
theorem eval_left_eq_zero {d₂ : ℕ} {F : MvPolynomial (σ ⊕ ρ) R} (hF : IsBihomogeneous 0 d₂ F)
    (x : σ → R) (y : ρ → R) :
    eval (Sum.elim x y) F = eval (Sum.elim 0 y) F := by
  simpa using (hF.eval_smul_left 0 x y).symm

/-- A `(d₁, d₂)`-bihomogeneous polynomial with `1 ≤ d₁` vanishes at `x = 0`. -/
theorem eval_zero_left {d₁ d₂ : ℕ} (hd : 1 ≤ d₁) {F : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous d₁ d₂ F) (y : ρ → R) : eval (Sum.elim 0 y) F = 0 := by
  have h := hF.eval_smul_left 0 0 y
  rwa [smul_zero, zero_pow (by omega), zero_mul] at h

/-- A `(d₁, d₂)`-bihomogeneous polynomial with `1 ≤ d₂` vanishes at `y = 0`. -/
theorem eval_zero_right {d₁ d₂ : ℕ} (hd : 1 ≤ d₂) {F : MvPolynomial (σ ⊕ ρ) R}
    (hF : IsBihomogeneous d₁ d₂ F) (x : σ → R) : eval (Sum.elim x 0) F = 0 := by
  have h := hF.eval_smul_right 0 x 0
  rwa [smul_zero, zero_pow (by omega), zero_mul] at h

end IsBihomogeneous

/-- A *biquadratic form* is a `(2, 2)`-bihomogeneous polynomial in `MvPolynomial (σ ⊕ ρ) R`. -/
def IsBiquadratic (F : MvPolynomial (σ ⊕ ρ) R) : Prop :=
  IsBihomogeneous 2 2 F

/-- Definitional formula for `Optimization.SumOfSquares.IsBiquadratic`. -/
theorem isBiquadratic_def (F : MvPolynomial (σ ⊕ ρ) R) :
    IsBiquadratic F = IsBihomogeneous 2 2 F := rfl

/-- Characterization of `Optimization.SumOfSquares.IsBiquadratic`. -/
@[simp, grind =]
theorem isBiquadratic_iff (F : MvPolynomial (σ ⊕ ρ) R) :
    IsBiquadratic F ↔ IsBihomogeneous 2 2 F := Iff.rfl

/-- Scaling identity for biquadratic forms. -/
theorem IsBiquadratic.eval_smul {F : MvPolynomial (σ ⊕ ρ) R} (hF : IsBiquadratic F)
    (a b : R) (x : σ → R) (y : ρ → R) :
    eval (Sum.elim (a • x) (b • y)) F = a ^ 2 * b ^ 2 * eval (Sum.elim x y) F :=
  IsBihomogeneous.eval_smul hF a b x y

variable (σ ρ R)

/-- The `R`-submodule `V_{d₁, d₂}(R)` of `(d₁, d₂)`-bihomogeneous polynomials. -/
noncomputable def bihomogeneousSubmodule (d₁ d₂ : ℕ) : Submodule R (MvPolynomial (σ ⊕ ρ) R) :=
  weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) 0) d₁ ⊓
    weightedHomogeneousSubmodule R (Sum.elim 0 (1 : ρ → ℕ)) d₂

/-- The `R`-submodule `V_{2, 2}(R)` of biquadratic forms. -/
noncomputable abbrev biquadraticSubmodule : Submodule R (MvPolynomial (σ ⊕ ρ) R) :=
  bihomogeneousSubmodule σ ρ R 2 2

variable {σ ρ R}

/-- Membership in `bihomogeneousSubmodule σ ρ R d₁ d₂`. -/
@[simp, grind =]
theorem mem_bihomogeneousSubmodule_iff (d₁ d₂ : ℕ) (F : MvPolynomial (σ ⊕ ρ) R) :
    F ∈ bihomogeneousSubmodule σ ρ R d₁ d₂ ↔ IsBihomogeneous d₁ d₂ F := Iff.rfl

/-- Membership in `biquadraticSubmodule σ ρ R`. -/
theorem mem_biquadraticSubmodule_iff (F : MvPolynomial (σ ⊕ ρ) R) :
    F ∈ biquadraticSubmodule σ ρ R ↔ IsBiquadratic F := Iff.rfl

section BiquadraticFormConstructors

variable [Fintype σ] [Fintype ρ]

/-- The biquadratic polynomial `∑ i, ∑ j, ∑ k, ∑ l, C (A i j k l) * Xᵢ Xⱼ Yₖ Yₗ`. -/
noncomputable def biquadraticPoly (A : σ → σ → ρ → ρ → R) : MvPolynomial (σ ⊕ ρ) R :=
  ∑ i : σ, ∑ j : σ, ∑ k : ρ, ∑ l : ρ,
    C (A i j k l) * X (Sum.inl i) * X (Sum.inl j) * X (Sum.inr k) * X (Sum.inr l)

theorem biquadraticPoly_def (A : σ → σ → ρ → ρ → R) :
    biquadraticPoly A = ∑ i : σ, ∑ j : σ, ∑ k : ρ, ∑ l : ρ,
      C (A i j k l) * X (Sum.inl i) * X (Sum.inl j) * X (Sum.inr k) * X (Sum.inr l) := rfl

@[simp, grind =]
theorem eval_biquadraticPoly (A : σ → σ → ρ → ρ → R) (x : σ → R) (y : ρ → R) :
    eval (Sum.elim x y) (biquadraticPoly A) =
      ∑ i : σ, ∑ j : σ, ∑ k : ρ, ∑ l : ρ, A i j k l * x i * x j * y k * y l := by
  simp [biquadraticPoly_def]

theorem isBiquadratic_biquadraticPoly (A : σ → σ → ρ → ρ → R) :
    IsBiquadratic (biquadraticPoly A) := by
  rw [isBiquadratic_iff, biquadraticPoly_def]
  refine IsBihomogeneous.sum _ _ fun i _ ↦ IsBihomogeneous.sum _ _ fun j _ ↦
    IsBihomogeneous.sum _ _ fun k _ ↦ IsBihomogeneous.sum _ _ fun l _ ↦ ?_
  simpa using ((((isBihomogeneous_C (σ := σ) (ρ := ρ) (A i j k l)).mul
    (isBihomogeneous_X_inl i)).mul (isBihomogeneous_X_inl j)).mul
      (isBihomogeneous_X_inr k)).mul (isBihomogeneous_X_inr l)

theorem biquadraticPoly_eval_smul (A : σ → σ → ρ → ρ → R) (a b : R) (x : σ → R) (y : ρ → R) :
    eval (Sum.elim (a • x) (b • y)) (biquadraticPoly A) =
      a ^ 2 * b ^ 2 * eval (Sum.elim x y) (biquadraticPoly A) :=
  (isBiquadratic_biquadraticPoly A).eval_smul a b x y

/-- The biquadratic polynomial associated to `Q : Matrix (σ × ρ) (σ × ρ) R`, representing
`(x ⊗ y)ᵀ Q (x ⊗ y)`. -/
noncomputable def biquadraticOfMatrix (Q : Matrix (σ × ρ) (σ × ρ) R) : MvPolynomial (σ ⊕ ρ) R :=
  ∑ p : σ × ρ, ∑ q : σ × ρ,
    C (Q p q) * X (Sum.inl p.1) * X (Sum.inr p.2) * (X (Sum.inl q.1) * X (Sum.inr q.2))

theorem biquadraticOfMatrix_def (Q : Matrix (σ × ρ) (σ × ρ) R) :
    biquadraticOfMatrix Q = ∑ p : σ × ρ, ∑ q : σ × ρ,
      C (Q p q) * X (Sum.inl p.1) * X (Sum.inr p.2) * (X (Sum.inl q.1) * X (Sum.inr q.2)) := rfl

@[simp, grind =]
theorem eval_biquadraticOfMatrix (Q : Matrix (σ × ρ) (σ × ρ) R) (x : σ → R) (y : ρ → R) :
    eval (Sum.elim x y) (biquadraticOfMatrix Q) =
      ∑ p : σ × ρ, ∑ q : σ × ρ, Q p q * x p.1 * y p.2 * (x q.1 * y q.2) := by
  simp [biquadraticOfMatrix_def]

theorem isBiquadratic_biquadraticOfMatrix (Q : Matrix (σ × ρ) (σ × ρ) R) :
    IsBiquadratic (biquadraticOfMatrix Q) := by
  rw [isBiquadratic_iff, biquadraticOfMatrix_def]
  refine IsBihomogeneous.sum _ _ fun p _ ↦ IsBihomogeneous.sum _ _ fun q _ ↦ ?_
  simpa using (((isBihomogeneous_C (σ := σ) (ρ := ρ) (Q p q)).mul
    (isBihomogeneous_X_inl p.1)).mul (isBihomogeneous_X_inr p.2)).mul
      ((isBihomogeneous_X_inl q.1).mul (isBihomogeneous_X_inr q.2))

end BiquadraticFormConstructors

end BihomogeneousBasics

section SymmetricBihomogeneous

variable (σ R : Type*) [CommSemiring R]

/-- Factor-swap `R`-algebra involution `τ` on `MvPolynomial (σ ⊕ σ) R`. -/
noncomputable def factorSwapAlgEquiv :
    MvPolynomial (σ ⊕ σ) R ≃ₐ[R] MvPolynomial (σ ⊕ σ) R :=
  MvPolynomial.renameEquiv R (Equiv.sumComm σ σ)

/-- Diagonal pullback `R`-algebra homomorphism `MvPolynomial (σ ⊕ σ) R →ₐ[R] MvPolynomial σ R`.
-/
noncomputable def diagonalRestrictAlgHom :
    MvPolynomial (σ ⊕ σ) R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.rename (Sum.elim id id)

variable {σ R}

theorem factorSwapAlgEquiv_def :
    factorSwapAlgEquiv σ R = MvPolynomial.renameEquiv R (Equiv.sumComm σ σ) := rfl

theorem diagonalRestrictAlgHom_def :
    diagonalRestrictAlgHom σ R = MvPolynomial.rename (Sum.elim id id) := rfl

@[simp, grind =]
theorem factorSwapAlgEquiv_X_inl (i : σ) :
    factorSwapAlgEquiv σ R (X (Sum.inl i)) = X (Sum.inr i) := by
  simp [factorSwapAlgEquiv_def]

@[simp, grind =]
theorem factorSwapAlgEquiv_X_inr (i : σ) :
    factorSwapAlgEquiv σ R (X (Sum.inr i)) = X (Sum.inl i) := by
  simp [factorSwapAlgEquiv_def]

@[simp, grind =]
theorem factorSwapAlgEquiv_symm :
    (factorSwapAlgEquiv σ R).symm = factorSwapAlgEquiv σ R := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  rintro (i | i) <;> simp [factorSwapAlgEquiv_def]

@[simp, grind =]
theorem factorSwapAlgEquiv_self (F : MvPolynomial (σ ⊕ σ) R) :
    factorSwapAlgEquiv σ R (factorSwapAlgEquiv σ R F) = F := by
  have h := (factorSwapAlgEquiv σ R).symm_apply_apply F
  rwa [factorSwapAlgEquiv_symm] at h

@[simp, grind =]
theorem eval_factorSwapAlgEquiv (x y : σ → R) (F : MvPolynomial (σ ⊕ σ) R) :
    eval (Sum.elim x y) (factorSwapAlgEquiv σ R F) = eval (Sum.elim y x) F := by
  rw [factorSwapAlgEquiv_def, renameEquiv_apply, eval_rename]
  exact congrArg (fun f ↦ eval f F) (funext fun v ↦ by rcases v with i | i <;> rfl)

@[simp, grind =]
theorem coeff_factorSwapAlgEquiv_sumElim (F : MvPolynomial (σ ⊕ σ) R) (a b : σ →₀ ℕ) :
    (factorSwapAlgEquiv σ R F).coeff (a.sumElim b) = F.coeff (b.sumElim a) := by
  rw [factorSwapAlgEquiv_def, renameEquiv_apply]
  have hswap : a.sumElim b = (b.sumElim a).mapDomain (Equiv.sumComm σ σ) := by
    simpa only [Equiv.sumComm_apply] using (Finsupp.mapDomain_swap_sumElim b a).symm
  rw [hswap, coeff_rename_mapDomain _ (Equiv.sumComm σ σ).injective]

@[simp, grind =]
theorem diagonalRestrictAlgHom_X_inl (i : σ) :
    diagonalRestrictAlgHom σ R (X (Sum.inl i)) = X i := by
  simp [diagonalRestrictAlgHom_def]

@[simp, grind =]
theorem diagonalRestrictAlgHom_X_inr (i : σ) :
    diagonalRestrictAlgHom σ R (X (Sum.inr i)) = X i := by
  simp [diagonalRestrictAlgHom_def]

@[simp, grind =]
theorem diagonalRestrictAlgHom_rename_inl (q : MvPolynomial σ R) :
    diagonalRestrictAlgHom σ R (q.rename Sum.inl) = q := by
  rw [diagonalRestrictAlgHom_def, rename_rename]
  exact AlgHom.congr_fun
    (MvPolynomial.algHom_ext (f := rename ((Sum.elim id id : σ ⊕ σ → σ) ∘ Sum.inl))
      (g := AlgHom.id R (MvPolynomial σ R)) fun i ↦ by simp) q

@[simp, grind =]
theorem eval_diagonalRestrictAlgHom (x : σ → R) (F : MvPolynomial (σ ⊕ σ) R) :
    eval x (diagonalRestrictAlgHom σ R F) = eval (Sum.elim x x) F := by
  rw [diagonalRestrictAlgHom_def, eval_rename]
  exact congrArg (fun f ↦ eval f F) (funext fun v ↦ by rcases v with i | i <;> rfl)

@[simp, grind =]
theorem diagonalRestrictAlgHom_factorSwapAlgEquiv (F : MvPolynomial (σ ⊕ σ) R) :
    diagonalRestrictAlgHom σ R (factorSwapAlgEquiv σ R F) = diagonalRestrictAlgHom σ R F :=
  AlgHom.congr_fun
    (MvPolynomial.algHom_ext
      (f := (diagonalRestrictAlgHom σ R).comp (factorSwapAlgEquiv σ R).toAlgHom)
      (g := diagonalRestrictAlgHom σ R) fun v ↦ by rcases v with i | i <;> simp) F

private lemma degLeft_sumElim (a b : σ →₀ ℕ) : degLeft (a.sumElim b) = a.degree := by
  rw [degLeft_def, Finsupp.sum_sumElim, Finsupp.degree_apply]
  change a.sum (fun _ n ↦ n) + b.sum (fun _ _ ↦ (0 : ℕ)) = ∑ i ∈ a.support, a i
  simp [Finsupp.sum]

private lemma degRight_sumElim (a b : σ →₀ ℕ) : degRight (a.sumElim b) = b.degree := by
  rw [degRight_def, Finsupp.sum_sumElim, Finsupp.degree_apply]
  change a.sum (fun _ _ ↦ (0 : ℕ)) + b.sum (fun _ n ↦ n) = ∑ i ∈ b.support, b i
  simp [Finsupp.sum]

/-- `factorSwapAlgEquiv` swaps the bidegree `(d₁, d₂)` to `(d₂, d₁)`. -/
theorem IsBihomogeneous.factorSwap {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ σ) R}
    (hF : IsBihomogeneous d₁ d₂ F) :
    IsBihomogeneous d₂ d₁ (factorSwapAlgEquiv σ R F) := by
  rw [isBihomogeneous_iff_degLeft_degRight] at hF ⊢
  intro e he
  rw [← Finsupp.comapDomain_sumElim_comapDomain e] at he ⊢
  rw [coeff_factorSwapAlgEquiv_sumElim] at he
  have hlr := hF he
  rw [degLeft_sumElim, degRight_sumElim] at hlr ⊢
  exact hlr.symm

/-- Diagonal restriction sends `(d₁, d₂)`-bihomogeneous polynomials to homogeneous polynomials of
total degree `d₁ + d₂`. -/
theorem IsBihomogeneous.diagonalRestrict {d₁ d₂ : ℕ} {F : MvPolynomial (σ ⊕ σ) R}
    (hF : IsBihomogeneous d₁ d₂ F) :
    (diagonalRestrictAlgHom σ R F).IsHomogeneous (d₁ + d₂) :=
  hF.isHomogeneous.rename_isHomogeneous

theorem map_factorSwapAlgEquiv {S : Type*} [CommSemiring S] (φ : R →+* S)
    (F : MvPolynomial (σ ⊕ σ) R) :
    MvPolynomial.map φ (factorSwapAlgEquiv σ R F) =
      factorSwapAlgEquiv σ S (MvPolynomial.map φ F) := by
  simp [factorSwapAlgEquiv_def, renameEquiv_apply, map_rename]

theorem map_diagonalRestrictAlgHom {S : Type*} [CommSemiring S] (φ : R →+* S)
    (F : MvPolynomial (σ ⊕ σ) R) :
    MvPolynomial.map φ (diagonalRestrictAlgHom σ R F) =
      diagonalRestrictAlgHom σ S (MvPolynomial.map φ F) := by
  simp [diagonalRestrictAlgHom_def, map_rename]

/-- Symmetric `(d, d)`-bihomogeneous predicate (`F ∈ V_d^sym(R)`). -/
def IsSymBihomogeneous (d : ℕ) (F : MvPolynomial (σ ⊕ σ) R) : Prop :=
  IsBihomogeneous d d F ∧ factorSwapAlgEquiv σ R F = F

theorem isSymBihomogeneous_def (d : ℕ) (F : MvPolynomial (σ ⊕ σ) R) :
    IsSymBihomogeneous d F = (IsBihomogeneous d d F ∧ factorSwapAlgEquiv σ R F = F) := rfl

@[simp, grind =]
theorem isSymBihomogeneous_iff (d : ℕ) (F : MvPolynomial (σ ⊕ σ) R) :
    IsSymBihomogeneous d F ↔ IsBihomogeneous d d F ∧ factorSwapAlgEquiv σ R F = F := Iff.rfl

/-- Predicate for symmetric biquadratic forms (`V_2^sym(R)`). -/
abbrev IsSymBiquadratic (F : MvPolynomial (σ ⊕ σ) R) : Prop :=
  IsSymBihomogeneous 2 F

variable (σ R)

/-- The `R`-submodule `V_d^sym(R)` of symmetric `(d, d)`-bihomogeneous forms. -/
noncomputable def symBihomogeneousSubmodule (d : ℕ) : Submodule R (MvPolynomial (σ ⊕ σ) R) where
  carrier := {F | IsSymBihomogeneous d F}
  zero_mem' := ⟨isBihomogeneous_zero d d, map_zero _⟩
  add_mem' hF hG := ⟨hF.1.add hG.1, by rw [map_add, hF.2, hG.2]⟩
  smul_mem' r F hF := ⟨hF.1.smul r, by rw [map_smul, hF.2]⟩

/-- The `R`-submodule `V_2^sym(R)` of symmetric biquadratic forms. -/
noncomputable abbrev symBiquadraticSubmodule : Submodule R (MvPolynomial (σ ⊕ σ) R) :=
  symBihomogeneousSubmodule σ R 2

variable {σ R}

@[simp, grind =]
theorem mem_symBihomogeneousSubmodule_iff (d : ℕ) (F : MvPolynomial (σ ⊕ σ) R) :
    F ∈ symBihomogeneousSubmodule σ R d ↔ IsSymBihomogeneous d F := Iff.rfl

end SymmetricBihomogeneous

section BidegreeSOS

variable {σ ρ : Type*}

/-- Membership in the `(a, b)`-bidegree SOS cone `Σ_{a, b}`. -/
def IsBidegreeSOS (a b : ℕ) (F : MvPolynomial (σ ⊕ ρ) ℝ) : Prop :=
  ∃ (r : ℕ) (g : Fin r → MvPolynomial (σ ⊕ ρ) ℝ),
    (∀ k, IsBihomogeneous a b (g k)) ∧ F = ∑ k, g k ^ 2

theorem isBidegreeSOS_def (a b : ℕ) (F : MvPolynomial (σ ⊕ ρ) ℝ) :
    IsBidegreeSOS a b F =
      (∃ (r : ℕ) (g : Fin r → MvPolynomial (σ ⊕ ρ) ℝ),
        (∀ k, IsBihomogeneous a b (g k)) ∧ F = ∑ k, g k ^ 2) := rfl

@[simp, grind =]
theorem isBidegreeSOS_iff (a b : ℕ) (F : MvPolynomial (σ ⊕ ρ) ℝ) :
    IsBidegreeSOS a b F ↔
      ∃ (r : ℕ) (g : Fin r → MvPolynomial (σ ⊕ ρ) ℝ),
        (∀ k, IsBihomogeneous a b (g k)) ∧ F = ∑ k, g k ^ 2 := Iff.rfl

theorem isBidegreeSOS_zero (a b : ℕ) : IsBidegreeSOS a b (0 : MvPolynomial (σ ⊕ ρ) ℝ) :=
  ⟨0, Fin.elim0, fun k ↦ k.elim0, by simp⟩

theorem isBidegreeSOS_sq {a b : ℕ} {g : MvPolynomial (σ ⊕ ρ) ℝ} (hg : IsBihomogeneous a b g) :
    IsBidegreeSOS a b (g ^ 2) :=
  ⟨1, fun _ ↦ g, fun _ ↦ hg, by simp⟩

theorem IsBidegreeSOS.add {a b : ℕ} {F G : MvPolynomial (σ ⊕ ρ) ℝ}
    (hF : IsBidegreeSOS a b F) (hG : IsBidegreeSOS a b G) : IsBidegreeSOS a b (F + G) := by
  obtain ⟨r₁, g₁, hg₁, rfl⟩ := hF
  obtain ⟨r₂, g₂, hg₂, rfl⟩ := hG
  refine ⟨r₁ + r₂, Fin.addCases g₁ g₂, Fin.addCases (fun i ↦ by simpa using hg₁ i)
    (fun j ↦ by simpa using hg₂ j), ?_⟩
  rw [Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp

theorem IsBidegreeSOS.smul {a b : ℕ} {c : ℝ} (hc : 0 ≤ c) {F : MvPolynomial (σ ⊕ ρ) ℝ}
    (hF : IsBidegreeSOS a b F) : IsBidegreeSOS a b (c • F) := by
  obtain ⟨r, g, hg, rfl⟩ := hF
  refine ⟨r, fun k ↦ Real.sqrt c • g k, fun k ↦ (hg k).smul (Real.sqrt c), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_pow, Real.sq_sqrt hc]

theorem IsBidegreeSOS.sum {κ : Type*} {a b : ℕ} (s : Finset κ)
    (F : κ → MvPolynomial (σ ⊕ ρ) ℝ) (h : ∀ k ∈ s, IsBidegreeSOS a b (F k)) :
    IsBidegreeSOS a b (∑ k ∈ s, F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBidegreeSOS_zero a b
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem IsBidegreeSOS.isBihomogeneous {a b : ℕ} {F : MvPolynomial (σ ⊕ ρ) ℝ}
    (hF : IsBidegreeSOS a b F) : IsBihomogeneous (2 * a) (2 * b) F := by
  obtain ⟨_, g, hg, rfl⟩ := hF
  exact IsBihomogeneous.sum _ _ fun k _ ↦ by simpa only [mul_comm 2] using (hg k).pow 2

theorem IsBidegreeSOS.isSumSq {a b : ℕ} {F : MvPolynomial (σ ⊕ ρ) ℝ}
    (hF : IsBidegreeSOS a b F) : IsSumSq F := by
  obtain ⟨_, g, -, rfl⟩ := hF; exact IsSumSq.sum_sq Finset.univ g

theorem IsBidegreeSOS.eval_nonneg {a b : ℕ} {F : MvPolynomial (σ ⊕ ρ) ℝ}
    (hF : IsBidegreeSOS a b F) (z : σ ⊕ ρ → ℝ) : 0 ≤ eval z F :=
  MvPolynomial.isSumSq_eval_nonneg hF.isSumSq z

/-- Every positive semidefinite matrix `Q : Matrix (σ × ρ) (σ × ρ) ℝ` yields a `(1, 1)`-bidegree
SOS form `biquadraticOfMatrix Q ∈ Σ_{1, 1}`. -/
theorem isBidegreeSOS_biquadraticOfMatrix_of_posSemidef [Fintype σ] [Fintype ρ]
    {Q : Matrix (σ × ρ) (σ × ρ) ℝ} (hQ : Q.PosSemidef) :
    IsBidegreeSOS 1 1 (biquadraticOfMatrix Q) := by
  classical
  open scoped MatrixOrder in
  let R := CFC.sqrt Q
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
  have hR_symm : ∀ a b, R a b = R b a := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hR_psd.isHermitian b) a
  have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  let e := Fintype.equivFin (σ × ρ)
  refine ⟨Fintype.card (σ × ρ), fun k ↦
    ∑ p : σ × ρ, C (R (e.symm k) p) * X (Sum.inl p.1) * X (Sum.inr p.2), fun k ↦ ?_, ?_⟩
  · refine IsBihomogeneous.sum _ _ fun p _ ↦ ?_
    simpa using ((isBihomogeneous_C (σ := σ) (ρ := ρ) (R (e.symm k) p)).mul
      (isBihomogeneous_X_inl p.1)).mul (isBihomogeneous_X_inr p.2)
  · refine MvPolynomial.funext fun z ↦ ?_
    rw [biquadraticOfMatrix_def]
    simp only [map_sum, map_pow, map_mul, eval_C, eval_X]
    have hsq : ∀ k : Fin (Fintype.card (σ × ρ)),
        (∑ p : σ × ρ, R (e.symm k) p * z (Sum.inl p.1) * z (Sum.inr p.2)) ^ 2 =
          ∑ p : σ × ρ, ∑ q : σ × ρ, R (e.symm k) p * R (e.symm k) q *
            (z (Sum.inl p.1) * z (Sum.inr p.2) * (z (Sum.inl q.1) * z (Sum.inr q.2))) :=
      fun k ↦ by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [hsq]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_mul]
    have hE := congrFun (congrFun hRR p) q
    rw [← hE, Matrix.mul_apply]
    have hsumR : ∑ k : Fin (Fintype.card (σ × ρ)), R (e.symm k) p * R (e.symm k) q =
        ∑ x : σ × ρ, R p x * R x q :=
      Fintype.sum_equiv e.symm (fun k ↦ R (e.symm k) p * R (e.symm k) q)
        (fun x ↦ R p x * R x q) fun k ↦ by rw [hR_symm p (e.symm k)]
    rw [hsumR]
    ring

variable (σ ρ)

/-- The `(a, b)`-bidegree SOS cone `Σ_{a, b}` inside
`bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)`. -/
noncomputable def bidegreeSOSCone (a b : ℕ) :
    PointedCone ℝ (bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)) where
  carrier := {F | IsBidegreeSOS a b F.val}
  zero_mem' := isBidegreeSOS_zero a b
  add_mem' hF hG := hF.add hG
  smul_mem' c _ hF := hF.smul c.val_nonneg

variable {σ ρ}

@[simp, grind =]
theorem mem_bidegreeSOSCone_iff (a b : ℕ)
    (F : bihomogeneousSubmodule σ ρ ℝ (2 * a) (2 * b)) :
    F ∈ bidegreeSOSCone σ ρ a b ↔ IsBidegreeSOS a b F.val := Iff.rfl

end BidegreeSOS

/-! ### Part 2: Monomial bases and exact rank formulas -/

section BihomogeneousRank

variable (σ ρ R : Type*) [CommSemiring R]

theorem bihomogeneousSubmodule_eq_restrictSupport (d₁ d₂ : ℕ) :
    bihomogeneousSubmodule σ ρ R d₁ d₂ =
      MvPolynomial.restrictSupport R
        {e : σ ⊕ ρ →₀ ℕ | degLeft e = d₁ ∧ degRight e = d₂} := by
  ext F
  simp only [mem_bihomogeneousSubmodule_iff, isBihomogeneous_iff_degLeft_degRight,
    mem_restrictSupport_iff, Set.subset_def]
  exact ⟨fun h e he ↦ h (mem_support_iff.mp he), fun h e he ↦ h e (mem_support_iff.mpr he)⟩

/-- The canonical monomial `R`-basis of `bihomogeneousSubmodule σ ρ R d₁ d₂`. -/
noncomputable def bihomMonomialBasis (d₁ d₂ : ℕ) :
    Module.Basis {e : σ ⊕ ρ →₀ ℕ // degLeft e = d₁ ∧ degRight e = d₂}
      R (bihomogeneousSubmodule σ ρ R d₁ d₂) :=
  (MvPolynomial.basisRestrictSupport R
    {e : σ ⊕ ρ →₀ ℕ | degLeft e = d₁ ∧ degRight e = d₂}).map
    (LinearEquiv.ofEq _ _ (bihomogeneousSubmodule_eq_restrictSupport σ ρ R d₁ d₂).symm)

variable {σ ρ R}

@[simp, grind =]
theorem bihomMonomialBasis_repr (d₁ d₂ : ℕ) (F : bihomogeneousSubmodule σ ρ R d₁ d₂)
    (e : {e : σ ⊕ ρ →₀ ℕ // degLeft e = d₁ ∧ degRight e = d₂}) :
    (bihomMonomialBasis σ ρ R d₁ d₂).repr F e = F.val.coeff e.val := rfl

@[simp, grind =]
theorem bihomMonomialBasis_apply (d₁ d₂ : ℕ)
    (e : {e : σ ⊕ ρ →₀ ℕ // degLeft e = d₁ ∧ degRight e = d₂}) :
    ((bihomMonomialBasis σ ρ R d₁ d₂ e : bihomogeneousSubmodule σ ρ R d₁ d₂) :
      MvPolynomial (σ ⊕ ρ) R) = monomial e.val 1 := by
  rw [bihomMonomialBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    MvPolynomial.basisRestrictSupport_apply_coe]

instance instModuleFreeBihomogeneousSubmodule (d₁ d₂ : ℕ) :
    Module.Free R (bihomogeneousSubmodule σ ρ R d₁ d₂) :=
  Module.Free.of_basis (bihomMonomialBasis σ ρ R d₁ d₂)

private noncomputable def bihomExpEquiv [Fintype σ] [Fintype ρ] (d₁ d₂ : ℕ) :
    {e : σ ⊕ ρ →₀ ℕ // degLeft e = d₁ ∧ degRight e = d₂} ≃
      {a : σ →₀ ℕ // a.degree = d₁} × {b : ρ →₀ ℕ // b.degree = d₂} where
  toFun e :=
    (⟨(Finsupp.sumFinsuppEquivProdFinsupp e.val).1, by
        rw [Finsupp.degree_eq_sum]; simpa [degLeft_eq_sum] using e.property.1⟩,
      ⟨(Finsupp.sumFinsuppEquivProdFinsupp e.val).2, by
        rw [Finsupp.degree_eq_sum]; simpa [degRight_eq_sum] using e.property.2⟩)
  invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
    ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b),
      ⟨by rw [degLeft_eq_sum, ← ha, Finsupp.degree_eq_sum]; simp,
       by rw [degRight_eq_sum, ← hb, Finsupp.degree_eq_sum]; simp⟩⟩
  left_inv e := by ext (i | j) <;> simp
  right_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ ↦ by ext i <;> simp

/-- Finiteness of degree-`d` exponent vectors in finitely many variables. -/
theorem finite_degExp (ι : Type*) [Finite ι] (d : ℕ) :
    Finite {a : ι →₀ ℕ // a.degree = d} := by
  classical
  cases nonempty_fintype ι
  exact Finite.of_equiv (Finset.univ.finsuppAntidiag d : Finset (ι →₀ ℕ))
    (Equiv.subtypeEquiv (Equiv.refl _) (fun a ↦ by
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum])).symm

/-- Finiteness of the bihomogeneous exponent index type `{e // degLeft e = d₁ ∧ degRight e = d₂}`
when `σ` and `ρ` are finite. -/
theorem finite_bihomExp (σ ρ : Type*) [Finite σ] [Finite ρ] (d₁ d₂ : ℕ) :
    Finite {e : σ ⊕ ρ →₀ ℕ // degLeft e = d₁ ∧ degRight e = d₂} := by
  cases nonempty_fintype σ
  cases nonempty_fintype ρ
  have := finite_degExp σ d₁
  have := finite_degExp ρ d₂
  exact Finite.of_equiv _ (bihomExpEquiv d₁ d₂).symm

instance instModuleFiniteBihomogeneousSubmodule [Finite σ] [Finite ρ] (d₁ d₂ : ℕ) :
    Module.Finite R (bihomogeneousSubmodule σ ρ R d₁ d₂) := by
  have := finite_bihomExp σ ρ d₁ d₂
  exact Module.Finite.of_basis (bihomMonomialBasis σ ρ R d₁ d₂)

private lemma natCard_degExp (ι : Type*) [Fintype ι] (d : ℕ) :
    Nat.card {a : ι →₀ ℕ // a.degree = d} = (Fintype.card ι).multichoose d := by
  have h := TauCeti.finrank_homogeneousSubmodule ι ℝ d
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose] at h
  exact h.symm

/-- Exact rank of `bihomogeneousSubmodule σ ρ R d₁ d₂`. -/
theorem finrank_bihomogeneousSubmodule [Fintype σ] [Fintype ρ] [StrongRankCondition R]
    (d₁ d₂ : ℕ) :
    Module.finrank R (bihomogeneousSubmodule σ ρ R d₁ d₂) =
      (Fintype.card σ).multichoose d₁ * (Fintype.card ρ).multichoose d₂ := by
  rw [Module.finrank_eq_nat_card_basis (bihomMonomialBasis σ ρ R d₁ d₂),
    Nat.card_congr (bihomExpEquiv d₁ d₂), Nat.card_prod,
    natCard_degExp σ d₁, natCard_degExp ρ d₂]

/-- Binomial rising-factorial form of `finrank_bihomogeneousSubmodule`. -/
theorem finrank_bihomogeneousSubmodule_choose [Fintype σ] [Fintype ρ] [StrongRankCondition R]
    (d₁ d₂ : ℕ) :
    Module.finrank R (bihomogeneousSubmodule σ ρ R d₁ d₂) =
      (Fintype.card σ + d₁ - 1).choose d₁ * (Fintype.card ρ + d₂ - 1).choose d₂ := by
  rw [finrank_bihomogeneousSubmodule, Nat.multichoose_eq, Nat.multichoose_eq]

/-- Exact rank of `biquadraticSubmodule σ ρ R`. -/
theorem finrank_biquadraticSubmodule [Fintype σ] [Fintype ρ] [StrongRankCondition R] :
    Module.finrank R (biquadraticSubmodule σ ρ R) =
      (Fintype.card σ + 1).choose 2 * (Fintype.card ρ + 1).choose 2 := by
  rw [finrank_bihomogeneousSubmodule_choose]; rfl

/-- Symmetrized monomial basis element for `symBihomogeneousSubmodule σ R d` indexed by
`s : Sym2 {a : σ →₀ ℕ // a.degree = d}`. -/
noncomputable def symBihomBasisElem (d : ℕ)
    (s : Sym2 {a : σ →₀ ℕ // a.degree = d}) : MvPolynomial (σ ⊕ σ) R :=
  Sym2.lift ⟨fun a b ↦ by
    classical
    exact if a = b then monomial (a.val.sumElim a.val) 1
    else monomial (a.val.sumElim b.val) 1 + monomial (b.val.sumElim a.val) 1,
    fun a b ↦ by
      classical
      dsimp only
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · exact add_comm _ _⟩ s

/-- Every `symBihomBasisElem` lies in `symBihomogeneousSubmodule σ R d`. -/
theorem symBihomBasisElem_mem (d : ℕ) (s : Sym2 {a : σ →₀ ℕ // a.degree = d}) :
    symBihomBasisElem (R := R) d s ∈ symBihomogeneousSubmodule σ R d := by
  have hm : ∀ u v : {x : σ →₀ ℕ // x.degree = d},
      IsBihomogeneous d d (monomial (u.val.sumElim v.val) (1 : R)) := fun u v ↦ by
    have h := isBihomogeneous_monomial (σ := σ) (ρ := σ) (u.val.sumElim v.val) (1 : R)
    rwa [degLeft_sumElim, degRight_sumElim, u.property, v.property] at h
  induction s using Sym2.ind with
  | _ a b =>
    dsimp [symBihomBasisElem]
    split_ifs with hab
    · subst hab
      refine ⟨hm a a, ?_⟩
      rw [factorSwapAlgEquiv_def, renameEquiv_apply, rename_monomial]
      simp [Finsupp.mapDomain_swap_sumElim]
    · refine ⟨(hm a b).add (hm b a), ?_⟩
      simp_rw [map_add, factorSwapAlgEquiv_def, renameEquiv_apply, rename_monomial]
      simp [Finsupp.mapDomain_swap_sumElim, add_comm]

private lemma coeff_symBihomBasisElem [DecidableEq σ] (d : ℕ)
    (s : Sym2 {a : σ →₀ ℕ // a.degree = d}) (a b : {x : σ →₀ ℕ // x.degree = d}) :
    (symBihomBasisElem (R := R) d s).coeff (a.val.sumElim b.val) =
      if s = s(a, b) then 1 else 0 := by
  classical
  have hinj : ∀ u₁ v₁ u₂ v₂ : {x : σ →₀ ℕ // x.degree = d},
      u₁.val.sumElim v₁.val = u₂.val.sumElim v₂.val ↔ u₁ = u₂ ∧ v₁ = v₂ := fun u₁ v₁ u₂ v₂ ↦ by
    refine ⟨fun h ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    · ext i; simpa using congrFun (congrArg DFunLike.coe h) (Sum.inl i)
    · ext i; simpa using congrFun (congrArg DFunLike.coe h) (Sum.inr i)
  have hadd : ∀ (P Q : MvPolynomial (σ ⊕ σ) R) (m : σ ⊕ σ →₀ ℕ),
      (P + Q).coeff m = P.coeff m + Q.coeff m := fun P Q m ↦ rfl
  induction s using Sym2.ind with
  | _ u v =>
    dsimp [symBihomBasisElem]
    by_cases huv : u = v <;> by_cases hsab : s(u, v) = s(a, b) <;>
      simp only [huv, hsab, ↓reduceIte]
    · subst huv
      rw [Sym2.eq_iff] at hsab
      rcases hsab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · subst huv
      rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd
        (by obtain ⟨rfl, rfl⟩ := (hinj _ _ _ _).mp h; rfl) hsab]
      simp [hsab]
    · rw [hadd, coeff_monomial, coeff_monomial]
      rw [Sym2.eq_iff] at hsab
      rcases hsab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [show ¬(u.val.sumElim v.val = v.val.sumElim u.val) from fun h ↦
          huv ((hinj _ _ _ _).mp h).1]
      · simp [show ¬(v.val.sumElim u.val = u.val.sumElim v.val) from fun h ↦
          huv ((hinj _ _ _ _).mp h).1.symm]
    · rw [hadd, coeff_monomial, coeff_monomial]
      rw [Sym2.eq_iff] at hsab
      simp [show ¬(a.val.sumElim b.val = u.val.sumElim v.val) from fun h ↦
        hsab (Or.inl ((hinj _ _ _ _).mp h.symm)),
        show ¬(a.val.sumElim b.val = v.val.sumElim u.val) from fun h ↦
          hsab (Or.inr ((hinj _ _ _ _).mp h.symm).symm)]

/-- Coefficients of a symmetric bihomogeneous form at `(a, b)` and `(b, a)` coincide. -/
theorem coeff_sumElim_swap_of_mem {d : ℕ}
    {F : MvPolynomial (σ ⊕ σ) R} (hF : F ∈ symBihomogeneousSubmodule σ R d) (a b : σ →₀ ℕ) :
    F.coeff (a.sumElim b) = F.coeff (b.sumElim a) := by
  have h1 := congrArg (fun P : MvPolynomial (σ ⊕ σ) R ↦ P.coeff (a.sumElim b)) hF.2
  rw [coeff_factorSwapAlgEquiv_sumElim] at h1
  exact h1.symm

/-- Linear equivalence identifying `symBihomogeneousSubmodule σ R d` with functions on
`Sym2 {a : σ →₀ ℕ // a.degree = d}`. -/
noncomputable def symBihomEquivFun [Finite σ] (d : ℕ) :
    symBihomogeneousSubmodule σ R d ≃ₗ[R] (Sym2 {a : σ →₀ ℕ // a.degree = d} → R) where
  toFun F s := Sym2.lift ⟨fun a b ↦ F.val.coeff (a.val.sumElim b.val),
    fun a b ↦ coeff_sumElim_swap_of_mem F.property a.val b.val⟩ s
  map_add' F G := by ext s; induction s using Sym2.ind with | _ a b => simp
  map_smul' r F := by ext s; induction s using Sym2.ind with | _ a b => simp
  invFun c := ⟨∑ᶠ s : Sym2 {a : σ →₀ ℕ // a.degree = d}, c s • symBihomBasisElem d s, by
    have := finite_degExp σ d
    cases nonempty_fintype (Sym2 {a : σ →₀ ℕ // a.degree = d})
    rw [finsum_eq_sum_of_fintype]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (symBihomBasisElem_mem d s)⟩
  left_inv F := by
    classical
    cases nonempty_fintype σ
    have := finite_degExp σ d
    cases nonempty_fintype (Sym2 {a : σ →₀ ℕ // a.degree = d})
    apply Subtype.ext
    dsimp only
    rw [finsum_eq_sum_of_fintype]
    ext e
    by_cases he : degLeft e = d ∧ degRight e = d
    · let a : {x : σ →₀ ℕ // x.degree = d} :=
        ⟨e.comapDomain Sum.inl Sum.inl_injective.injOn, by
          rw [Finsupp.degree_eq_sum]
          simpa [degLeft_eq_sum] using he.1⟩
      let b : {x : σ →₀ ℕ // x.degree = d} :=
        ⟨e.comapDomain Sum.inr Sum.inr_injective.injOn, by
          rw [Finsupp.degree_eq_sum]
          simpa [degRight_eq_sum] using he.2⟩
      have hab : a.val.sumElim b.val = e := Finsupp.comapDomain_sumElim_comapDomain e
      rw [← hab]
      simp only [coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
        coeff_symBihomBasisElem]
      simp
    · have hmem : ∑ s : Sym2 {x : σ →₀ ℕ // x.degree = d},
          (Sym2.lift ⟨fun u v ↦ F.val.coeff (u.val.sumElim v.val),
            fun u v ↦ coeff_sumElim_swap_of_mem F.property u.val v.val⟩ s) •
              symBihomBasisElem (R := R) d s ∈ symBihomogeneousSubmodule σ R d :=
        Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (symBihomBasisElem_mem d s)
      have h0L : (∑ s : Sym2 {x : σ →₀ ℕ // x.degree = d},
          (Sym2.lift ⟨fun u v ↦ F.val.coeff (u.val.sumElim v.val),
            fun u v ↦ coeff_sumElim_swap_of_mem F.property u.val v.val⟩ s) •
              symBihomBasisElem (R := R) d s).coeff e = 0 := by
        by_contra hne; exact he ((isBihomogeneous_iff_degLeft_degRight.mp hmem.1) hne)
      have h0R : F.val.coeff e = 0 := by
        by_contra hne; exact he ((isBihomogeneous_iff_degLeft_degRight.mp F.property.1) hne)
      exact h0L.trans h0R.symm
  right_inv c := by
    classical
    have := finite_degExp σ d
    cases nonempty_fintype (Sym2 {a : σ →₀ ℕ // a.degree = d})
    ext s
    induction s using Sym2.ind with
    | _ a b =>
      dsimp only [Sym2.lift_mk]
      rw [finsum_eq_sum_of_fintype]
      simp only [coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
        coeff_symBihomBasisElem]
      simp

/-- The canonical monomial `R`-basis of `symBihomogeneousSubmodule σ R d`. -/
noncomputable def symBihomMonomialBasis [Finite σ] (d : ℕ) :
    Module.Basis (Sym2 {a : σ →₀ ℕ // a.degree = d}) R (symBihomogeneousSubmodule σ R d) :=
  @Module.Basis.ofEquivFun (Sym2 {a : σ →₀ ℕ // a.degree = d}) R
    (symBihomogeneousSubmodule σ R d) _ _ _
    (by have := finite_degExp σ d
        exact Finite.of_surjective (fun p : _ × _ ↦ s(p.1, p.2))
          (fun s ↦ s.ind fun a b ↦ ⟨(a, b), rfl⟩))
    (symBihomEquivFun d)

instance instModuleFreeSymBihomogeneousSubmodule [Finite σ] (d : ℕ) :
    Module.Free R (symBihomogeneousSubmodule σ R d) :=
  Module.Free.of_basis (symBihomMonomialBasis d)

instance instModuleFiniteSymBihomogeneousSubmodule [Finite σ] (d : ℕ) :
    Module.Finite R (symBihomogeneousSubmodule σ R d) := by
  have := finite_degExp σ d
  exact Module.Finite.of_basis (symBihomMonomialBasis d)

/-- Exact rank of `symBihomogeneousSubmodule σ R d`. -/
theorem finrank_symBihomogeneousSubmodule [Fintype σ] [StrongRankCondition R] (d : ℕ) :
    Module.finrank R (symBihomogeneousSubmodule σ R d) =
      ((Fintype.card σ).multichoose d + 1).choose 2 := by
  classical
  have := finite_degExp σ d
  cases nonempty_fintype {a : σ →₀ ℕ // a.degree = d}
  rw [Module.finrank_eq_nat_card_basis (symBihomMonomialBasis d), Nat.card_eq_fintype_card,
    Sym2.card]
  have hdeg : Fintype.card {a : σ →₀ ℕ // a.degree = d} = (Fintype.card σ).multichoose d := by
    simpa [Nat.card_eq_fintype_card] using natCard_degExp σ d
  rw [hdeg]

theorem finrank_biquadraticSubmodule_fin_three (K : Type*) [CommSemiring K]
    [StrongRankCondition K] :
    Module.finrank K (biquadraticSubmodule (Fin 3) (Fin 3) K) = 36 := by
  rw [finrank_biquadraticSubmodule, Fintype.card_fin]; decide

theorem finrank_symBiquadraticSubmodule_fin_three (K : Type*) [CommSemiring K]
    [StrongRankCondition K] :
    Module.finrank K (symBiquadraticSubmodule (Fin 3) K) = 21 := by
  rw [finrank_symBihomogeneousSubmodule, Fintype.card_fin, Nat.multichoose_eq]; decide

end BihomogeneousRank

/-! ### Part 3: Degree-exact bidegree SOS decomposition -/

section DegreeExactBidegreeSOS

variable {ι σ ρ : Type*}

private lemma weightedHomogeneousComponent_sq_of_bound {w : ι → ℕ} {q : MvPolynomial ι ℝ} {u : ℕ}
    (h1 : ∀ d, q.coeff d ≠ 0 → Finsupp.weight w d ≤ u) :
    weightedHomogeneousComponent w (2 * u) (q ^ 2) =
      weightedHomogeneousComponent w u q ^ 2 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, sq, sq, coeff_mul, coeff_mul]
  by_cases hd : Finsupp.weight w d = 2 * u
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = 2 * u := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hd]
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases hx1 : Finsupp.weight w x.1 = u
    · have hx2 : Finsupp.weight w x.2 = u := by omega
      simp [hx1, hx2]
    · by_cases hc1 : q.coeff x.1 = 0
      · simp [hx1, hc1]
      · have : u < Finsupp.weight w x.2 := by have := h1 x.1 hc1; omega
        have hc2 : q.coeff x.2 = 0 := by
          by_contra hc2'; exact (h1 x.2 hc2').not_gt this
        simp [hx1, hc2]
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases hx1 : Finsupp.weight w x.1 = u
    · have hx2 : Finsupp.weight w x.2 ≠ u := fun h ↦
        hd (by rw [← Finset.mem_antidiagonal.mp hx, map_add, hx1, h, two_mul])
      simp [hx2]
    · simp [hx1]

private lemma weightedHomogeneousComponent_sq_of_ge {w : ι → ℕ} {q : MvPolynomial ι ℝ} {u : ℕ}
    (h1 : ∀ d, q.coeff d ≠ 0 → u ≤ Finsupp.weight w d) :
    weightedHomogeneousComponent w (2 * u) (q ^ 2) =
      weightedHomogeneousComponent w u q ^ 2 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, sq, sq, coeff_mul, coeff_mul]
  by_cases hd : Finsupp.weight w d = 2 * u
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = 2 * u := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hd]
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases hx1 : Finsupp.weight w x.1 = u
    · have hx2 : Finsupp.weight w x.2 = u := by omega
      simp [hx1, hx2]
    · by_cases hc1 : q.coeff x.1 = 0
      · simp [hx1, hc1]
      · have : Finsupp.weight w x.2 < u := by have := h1 x.1 hc1; omega
        have hc2 : q.coeff x.2 = 0 := by
          by_contra hc2'; exact (h1 x.2 hc2').not_gt this
        simp [hx1, hc2]
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases hx1 : Finsupp.weight w x.1 = u
    · have hx2 : Finsupp.weight w x.2 ≠ u := fun h ↦
        hd (by rw [← Finset.mem_antidiagonal.mp hx, map_add, hx1, h, two_mul])
      simp [hx2]
    · simp [hx1]

private lemma eval_weightedHomogeneousComponent_sq_eq_zero {w : ι → ℕ} {r : ℕ}
    {g : Fin r → MvPolynomial ι ℝ} {u m : ℕ} (hm : 2 * u ≠ m)
    (hf : (∑ k : Fin r, g k ^ 2).IsWeightedHomogeneous w m)
    (hcomp : ∀ k, weightedHomogeneousComponent w (2 * u) (g k ^ 2) =
      weightedHomogeneousComponent w u (g k) ^ 2) :
    ∀ k, weightedHomogeneousComponent w u (g k) = 0 := by
  have hsum : ∑ k : Fin r, weightedHomogeneousComponent w u (g k) ^ 2 = 0 := by
    rw [← Finset.sum_congr rfl fun k _ ↦ hcomp k, ← map_sum]
    exact hf.weightedHomogeneousComponent_ne (2 * u) hm
  intro k
  refine MvPolynomial.funext fun x ↦ ?_
  have hev := congrArg (eval x) hsum
  simp only [map_sum, map_pow, map_zero] at hev
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hev k (Finset.mem_univ k))

/-- If a nonzero real polynomial is `w`-weighted homogeneous of degree `m` (`w : ι → ℕ`) and
equals `∑ k, g k ^ 2`, then `2 ∣ m` and every `g k` is `w`-weighted homogeneous of degree `m / 2`.
-/
theorem isWeightedHomogeneous_of_sum_sq_ne_zero {w : ι → ℕ} {m r : ℕ}
    {g : Fin r → MvPolynomial ι ℝ}
    (hf : (∑ k : Fin r, g k ^ 2).IsWeightedHomogeneous w m)
    (hne : ∑ k : Fin r, g k ^ 2 ≠ 0) :
    2 ∣ m ∧ ∀ k : Fin r, (g k).IsWeightedHomogeneous w (m / 2) := by
  classical
  let S : Finset ℕ := Finset.univ.biUnion fun k : Fin r ↦ (g k).support.image (Finsupp.weight w)
  have hSne : S.Nonempty := by
    by_contra hSE
    rw [Finset.not_nonempty_iff_eq_empty] at hSE
    have hg0 : ∀ k, g k = 0 := fun k ↦ by
      rw [← support_eq_empty]
      by_contra hsupp
      obtain ⟨d, hd⟩ := Finset.ne_empty_iff_nonempty.mp hsupp
      have hmem : Finsupp.weight w d ∈ S := Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ hd⟩
      simp [hSE] at hmem
    exact hne (by simp [hg0])
  let uMax := S.max' hSne
  let uMin := S.min' hSne
  have hleMax : ∀ (k : Fin r) (d : ι →₀ ℕ), (g k).coeff d ≠ 0 → Finsupp.weight w d ≤ uMax :=
    fun k d hd ↦ Finset.le_max' S _ (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (mem_support_iff.mpr hd)⟩)
  have hgeMin : ∀ (k : Fin r) (d : ι →₀ ℕ), (g k).coeff d ≠ 0 → uMin ≤ Finsupp.weight w d :=
    fun k d hd ↦ Finset.min'_le S _ (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (mem_support_iff.mpr hd)⟩)
  have huMax : 2 * uMax = m := by
    by_contra hm
    obtain ⟨k₀, -, hk₀⟩ := Finset.mem_biUnion.mp (S.max'_mem hSne)
    obtain ⟨d₀, hd₀, hd₀w⟩ := Finset.mem_image.mp hk₀
    have h0 := eval_weightedHomogeneousComponent_sq_eq_zero hm hf
      (fun k ↦ weightedHomogeneousComponent_sq_of_bound (hleMax k)) k₀
    have hne0 : (weightedHomogeneousComponent w uMax (g k₀)).coeff d₀ ≠ 0 := by
      rw [coeff_weightedHomogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd hd₀w h]
      exact mem_support_iff.mp hd₀
    exact hne0 (by simp [h0])
  have huMin : 2 * uMin = m := by
    by_contra hm
    obtain ⟨k₀, -, hk₀⟩ := Finset.mem_biUnion.mp (S.min'_mem hSne)
    obtain ⟨d₀, hd₀, hd₀w⟩ := Finset.mem_image.mp hk₀
    have h0 := eval_weightedHomogeneousComponent_sq_eq_zero hm hf
      (fun k ↦ weightedHomogeneousComponent_sq_of_ge (hgeMin k)) k₀
    have hne0 : (weightedHomogeneousComponent w uMin (g k₀)).coeff d₀ ≠ 0 := by
      rw [coeff_weightedHomogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd hd₀w h]
      exact mem_support_iff.mp hd₀
    exact hne0 (by simp [h0])
  refine ⟨⟨uMax, by omega⟩, fun k d hd ↦ ?_⟩
  have h1 := hgeMin k d hd
  have h2 := hleMax k d hd
  omega

/-- If `∑ k, g k ^ 2` is `w`-weighted homogeneous of degree `2 * b` (`w : ι → ℕ`), then every
`g k` is `w`-weighted homogeneous of degree `b`. -/
theorem isWeightedHomogeneous_of_sum_sq_two_mul {w : ι → ℕ} {b r : ℕ}
    {g : Fin r → MvPolynomial ι ℝ}
    (hf : (∑ k : Fin r, g k ^ 2).IsWeightedHomogeneous w (2 * b)) :
    ∀ k : Fin r, (g k).IsWeightedHomogeneous w b := by
  by_cases hne : ∑ k : Fin r, g k ^ 2 = 0
  · intro k
    have hg0 : g k = 0 := MvPolynomial.funext fun x ↦ by
      have hev := congrArg (eval x) hne
      simp only [map_sum, map_pow, map_zero] at hev
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hev k (Finset.mem_univ k))
    rw [hg0]
    exact isWeightedHomogeneous_zero ℝ w b
  · obtain ⟨-, hg⟩ := isWeightedHomogeneous_of_sum_sq_ne_zero hf hne
    simpa [Nat.mul_div_right] using hg

/-- **Degree-Exact Bidegree SOS Decomposition**: if a nonzero polynomial `f = ∑ k, g k ^ 2` is
`(d₁, d₂)`-bihomogeneous, then `2 ∣ d₁`, `2 ∣ d₂`, and every `g k` is
`(d₁ / 2, d₂ / 2)`-bihomogeneous. -/
theorem isBihomogeneous_of_sum_sq_ne_zero {d₁ d₂ r : ℕ}
    {g : Fin r → MvPolynomial (σ ⊕ ρ) ℝ}
    (hf : IsBihomogeneous d₁ d₂ (∑ k : Fin r, g k ^ 2))
    (hne : ∑ k : Fin r, g k ^ 2 ≠ 0) :
    2 ∣ d₁ ∧ 2 ∣ d₂ ∧ ∀ k : Fin r, IsBihomogeneous (d₁ / 2) (d₂ / 2) (g k) := by
  obtain ⟨hd₁, hg₁⟩ := isWeightedHomogeneous_of_sum_sq_ne_zero hf.1 hne
  obtain ⟨hd₂, hg₂⟩ := isWeightedHomogeneous_of_sum_sq_ne_zero hf.2 hne
  exact ⟨hd₁, hd₂, fun k ↦ ⟨hg₁ k, hg₂ k⟩⟩

theorem isBihomogeneous_of_sum_sq {a b r : ℕ} {g : Fin r → MvPolynomial (σ ⊕ ρ) ℝ}
    (hf : IsBihomogeneous (2 * a) (2 * b) (∑ k : Fin r, g k ^ 2)) :
    ∀ k : Fin r, IsBihomogeneous a b (g k) :=
  fun k ↦ ⟨isWeightedHomogeneous_of_sum_sq_two_mul hf.1 k,
    isWeightedHomogeneous_of_sum_sq_two_mul hf.2 k⟩

theorem isBidegreeSOS_iff_isBihomogeneous_and_isSumSq {a b : ℕ} {F : MvPolynomial (σ ⊕ ρ) ℝ} :
    IsBidegreeSOS a b F ↔ IsBihomogeneous (2 * a) (2 * b) F ∧ IsSumSq F := by
  refine ⟨fun hF ↦ ⟨hF.isBihomogeneous, hF.isSumSq⟩, fun ⟨hB, hS⟩ ↦ ?_⟩
  obtain ⟨_, r, g, -, rfl⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hS
  exact ⟨r, g, isBihomogeneous_of_sum_sq hB, rfl⟩

theorem isWeightedHomogeneous_inr_of_sum_sq {b r : ℕ} {g : Fin r → MvPolynomial (σ ⊕ ρ) ℝ}
    (hf : (∑ k : Fin r, g k ^ 2).IsWeightedHomogeneous (Sum.elim 0 (1 : ρ → ℕ)) (2 * b)) :
    ∀ k : Fin r, (g k).IsWeightedHomogeneous (Sum.elim 0 (1 : ρ → ℕ)) b :=
  isWeightedHomogeneous_of_sum_sq_two_mul hf

end DegreeExactBidegreeSOS

/-! ### Part 4: Concrete `Fin 2` witnesses -/

section BiquadraticWitnesses

/-- Concrete `Fin 2` positive witness: `(X (inl 0) * X (inr 0) + X (inl 1) * X (inr 1)) ^ 2`
is symmetric biquadratic and belongs to `Σ_{1, 1}`. -/
theorem fin_two_isSymBiquadratic_isBidegreeSOS :
    let g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
      X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1)
    IsSymBiquadratic (g ^ 2) ∧ IsBidegreeSOS 1 1 (g ^ 2) := by
  let g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
    X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1)
  have hg11 : IsBihomogeneous 1 1 g :=
    ((isBihomogeneous_X_inl (0 : Fin 2)).mul (isBihomogeneous_X_inr (0 : Fin 2))).add
      ((isBihomogeneous_X_inl (1 : Fin 2)).mul (isBihomogeneous_X_inr (1 : Fin 2)))
  have hsym_g : factorSwapAlgEquiv (Fin 2) ℝ g = g := by
    simp [g, mul_comm]
  refine ⟨⟨by simpa using hg11.pow 2, by rw [map_pow, hsym_g]⟩, isBidegreeSOS_sq hg11⟩

/-- Concrete `Fin 2` negative witness: `X (Sum.inl 0) * X (Sum.inr 0)` is `(1, 1)`-bihomogeneous,
hence not biquadratic and not in `Σ_{1, 1}`. -/
theorem fin_two_not_isBiquadratic_not_isBidegreeSOS :
    let F : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := X (Sum.inl 0) * X (Sum.inr 0)
    ¬ IsBiquadratic F ∧ ¬ IsBidegreeSOS 1 1 F := by
  let F : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := X (Sum.inl 0) * X (Sum.inr 0)
  have h11 : IsBihomogeneous 1 1 F :=
    (isBihomogeneous_X_inl (0 : Fin 2)).mul (isBihomogeneous_X_inr (0 : Fin 2))
  have hFne : F ≠ 0 := fun h0 ↦ by
    have := congrArg (eval (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 : ℝ))) h0; simp [F] at this
  have hnot22 : ¬ IsBiquadratic F := fun h22 ↦ by
    have := h11.1.inj_right hFne h22.1; omega
  exact ⟨hnot22, fun hsos ↦ hnot22 hsos.isBihomogeneous⟩

end BiquadraticWitnesses

end Optimization.SumOfSquares
