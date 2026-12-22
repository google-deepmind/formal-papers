module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# Bihomogeneous Forms on $\mathbb{P}^2 \times \mathbb{P}^2$

This module develops the foundational commutative-algebraic infrastructure for bihomogeneous
polynomials on $\mathbb{P}^2 \times \mathbb{P}^2$ over an arbitrary commutative semiring or ring
$R$:

1. **Bihomogeneous coordinate ring and bidegree grading**: the polynomial algebra
   `AlgebraicGeometry.BihomPoly R := MvPolynomial (Fin 3 ⊕ Fin 3) R`, coordinate generators
   `AlgebraicGeometry.bihomX` and `AlgebraicGeometry.bihomY`, partial exponent degrees
   `AlgebraicGeometry.bihomLeftDeg` and `AlgebraicGeometry.bihomRightDeg`, the bihomogeneity
   predicate `AlgebraicGeometry.IsBihomogeneous`, and the bidegree submodule
   `AlgebraicGeometry.bihomSubmodule R d₁ d₂` with its monomial basis and exact rank
   `Nat.multichoose 3 d₁ * Nat.multichoose 3 d₂` (specializing to `36`, `9`, and `6` for
   bidegrees `(2, 2)`, `(1, 1)`, and ternary quadrics over any field).
2. **Factor swap, diagonal restriction, embeddings, and projections**: the factor-swap involution
   `AlgebraicGeometry.bihomSwapAlgEquiv`, the diagonal pullback
   `AlgebraicGeometry.diagonalRestrictAlgHom`, the factor inclusions
   `AlgebraicGeometry.embedLeftAlgHom` / `AlgebraicGeometry.embedRightAlgHom`, and the factor
   projections `AlgebraicGeometry.projLeftAlgHom` / `AlgebraicGeometry.projRightAlgHom`, together
   with partial-derivative, base-change, and Euler identities.

## Main declarations

- `AlgebraicGeometry.BihomPoly`, `AlgebraicGeometry.bihomX`, `AlgebraicGeometry.bihomY`,
  `AlgebraicGeometry.bihomLeftDeg`, `AlgebraicGeometry.bihomRightDeg`,
  `AlgebraicGeometry.IsBihomogeneous`, `AlgebraicGeometry.bihomSubmodule`,
  `AlgebraicGeometry.bihomMonomialBasis`, `AlgebraicGeometry.finrank_bihomSubmodule`,
  `AlgebraicGeometry.finrank_bihomSubmodule_two_two`,
  `AlgebraicGeometry.finrank_bihomSubmodule_one_one`,
  `AlgebraicGeometry.finrank_homogeneousSubmodule_two`.
- `AlgebraicGeometry.bihomSwapAlgEquiv`, `AlgebraicGeometry.diagonalRestrictAlgHom`,
  `AlgebraicGeometry.embedLeftAlgHom`, `AlgebraicGeometry.embedRightAlgHom`,
  `AlgebraicGeometry.projLeftAlgHom`, `AlgebraicGeometry.projRightAlgHom`.
-/

@[expose] public section

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Part 1: Bihomogeneous polynomial ring, partial degrees, and bidegree submodules -/

section BihomogeneousBasics

/-- The bihomogeneous coordinate ring $R[x_0, x_1, x_2, y_0, y_1, y_2]$ of
$\mathbb{P}^2 \times \mathbb{P}^2$ over a commutative semiring $R$. -/
abbrev BihomPoly (R : Type*) [CommSemiring R] : Type _ :=
  MvPolynomial (Fin 3 ⊕ Fin 3) R

variable {R : Type*} [CommSemiring R]

/-- Left projective coordinate variable $x_i$ on $\mathbb{P}^2 \times \mathbb{P}^2$. -/
noncomputable def bihomX (i : Fin 3) : BihomPoly R := MvPolynomial.X (Sum.inl i)

/-- Right projective coordinate variable $y_j$ on $\mathbb{P}^2 \times \mathbb{P}^2$. -/
noncomputable def bihomY (j : Fin 3) : BihomPoly R := MvPolynomial.X (Sum.inr j)

/-- Unfolding identity for `AlgebraicGeometry.bihomX`. -/
theorem bihomX_def (i : Fin 3) : (bihomX i : BihomPoly R) = MvPolynomial.X (Sum.inl i) := rfl

/-- Unfolding identity for `AlgebraicGeometry.bihomY`. -/
theorem bihomY_def (j : Fin 3) : (bihomY j : BihomPoly R) = MvPolynomial.X (Sum.inr j) := rfl

@[simp, grind =]
theorem eval_bihomX (x y : Fin 3 → R) (i : Fin 3) : eval (Sum.elim x y) (bihomX i) = x i := by
  simp [bihomX_def]

@[simp, grind =]
theorem eval_bihomY (x y : Fin 3 → R) (j : Fin 3) : eval (Sum.elim x y) (bihomY j) = y j := by
  simp [bihomY_def]

@[simp, grind =]
theorem map_bihomX {S : Type*} [CommSemiring S] (φ : R →+* S) (i : Fin 3) :
    MvPolynomial.map φ (bihomX i) = bihomX i := by simp [bihomX_def]

@[simp, grind =]
theorem map_bihomY {S : Type*} [CommSemiring S] (φ : R →+* S) (j : Fin 3) :
    MvPolynomial.map φ (bihomY j) = bihomY j := by simp [bihomY_def]

@[simp, grind =]
theorem pderiv_inl_bihomX (i k : Fin 3) :
    pderiv (Sum.inl i) (bihomX k : BihomPoly R) = if k = i then 1 else 0 := by
  simp [bihomX_def, pderiv_X, Pi.single_apply, eq_comm]

@[simp, grind =]
theorem pderiv_inr_bihomX (j k : Fin 3) :
    pderiv (Sum.inr j) (bihomX k : BihomPoly R) = 0 := by simp [bihomX_def, pderiv_X]

@[simp, grind =]
theorem pderiv_inl_bihomY (i k : Fin 3) :
    pderiv (Sum.inl i) (bihomY k : BihomPoly R) = 0 := by simp [bihomY_def, pderiv_X]

@[simp, grind =]
theorem pderiv_inr_bihomY (j k : Fin 3) :
    pderiv (Sum.inr j) (bihomY k : BihomPoly R) = if k = j then 1 else 0 := by
  simp [bihomY_def, pderiv_X, Pi.single_apply, eq_comm]

/-- Left partial degree $\sum_{i=0}^2 e(\mathrm{inl}\,i)$ of an exponent vector on
$\mathbb{P}^2 \times \mathbb{P}^2$. -/
def bihomLeftDeg (e : Fin 3 ⊕ Fin 3 →₀ ℕ) : ℕ := ∑ i : Fin 3, e (Sum.inl i)

/-- Right partial degree $\sum_{j=0}^2 e(\mathrm{inr}\,j)$ of an exponent vector on
$\mathbb{P}^2 \times \mathbb{P}^2$. -/
def bihomRightDeg (e : Fin 3 ⊕ Fin 3 →₀ ℕ) : ℕ := ∑ j : Fin 3, e (Sum.inr j)

private def leftWeight : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

private def rightWeight : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- Unfolding identity for `AlgebraicGeometry.bihomLeftDeg`. -/
theorem bihomLeftDeg_def (e : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    bihomLeftDeg e = ∑ i : Fin 3, e (Sum.inl i) := rfl

/-- Unfolding identity for `AlgebraicGeometry.bihomRightDeg`. -/
theorem bihomRightDeg_def (e : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    bihomRightDeg e = ∑ j : Fin 3, e (Sum.inr j) := rfl

@[simp, grind =]
theorem bihomLeftDeg_zero : bihomLeftDeg 0 = 0 := by simp [bihomLeftDeg_def]

@[simp, grind =]
theorem bihomRightDeg_zero : bihomRightDeg 0 = 0 := by simp [bihomRightDeg_def]

@[simp, grind =]
theorem bihomLeftDeg_add (e₁ e₂ : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    bihomLeftDeg (e₁ + e₂) = bihomLeftDeg e₁ + bihomLeftDeg e₂ := by
  simp [bihomLeftDeg_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem bihomRightDeg_add (e₁ e₂ : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    bihomRightDeg (e₁ + e₂) = bihomRightDeg e₁ + bihomRightDeg e₂ := by
  simp [bihomRightDeg_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem bihomLeftDeg_single_inl (i : Fin 3) (n : ℕ) :
    bihomLeftDeg (Finsupp.single (Sum.inl i) n) = n := by
  simp [bihomLeftDeg_def, Finsupp.single_apply]

@[simp, grind =]
theorem bihomLeftDeg_single_inr (j : Fin 3) (n : ℕ) :
    bihomLeftDeg (Finsupp.single (Sum.inr j) n) = 0 := by simp [bihomLeftDeg_def]

@[simp, grind =]
theorem bihomRightDeg_single_inl (i : Fin 3) (n : ℕ) :
    bihomRightDeg (Finsupp.single (Sum.inl i) n) = 0 := by simp [bihomRightDeg_def]

@[simp, grind =]
theorem bihomRightDeg_single_inr (j : Fin 3) (n : ℕ) :
    bihomRightDeg (Finsupp.single (Sum.inr j) n) = n := by
  simp [bihomRightDeg_def, Finsupp.single_apply]

/-- The sum of left and right partial degrees equals the total exponent degree. -/
theorem bihomLeftDeg_add_bihomRightDeg (e : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    bihomLeftDeg e + bihomRightDeg e = e.degree := by
  rw [bihomLeftDeg_def, bihomRightDeg_def, Finsupp.degree_eq_sum, Fintype.sum_sum_type]

private lemma bihomLeftDeg_eq_weight (e : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    bihomLeftDeg e = Finsupp.weight leftWeight e := by
  rw [bihomLeftDeg_def, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Fintype.sum_sum_type]
  simp [leftWeight]

private lemma bihomRightDeg_eq_weight (e : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    bihomRightDeg e = Finsupp.weight rightWeight e := by
  rw [bihomRightDeg_def, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Fintype.sum_sum_type]
  simp [rightWeight]

/-- A polynomial $F \in R[x_0, x_1, x_2, y_0, y_1, y_2]$ is *bihomogeneous of bidegree $(d_1, d_2)$*
if every monomial occurring in $F$ has left degree $d_1$ and right degree $d_2$. -/
def IsBihomogeneous (d₁ d₂ : ℕ) (F : BihomPoly R) : Prop :=
  ∀ ⦃e : Fin 3 ⊕ Fin 3 →₀ ℕ⦄, F.coeff e ≠ 0 → bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂

/-- Coefficient characterization of `AlgebraicGeometry.IsBihomogeneous`. -/
@[simp, grind =]
theorem isBihomogeneous_iff (d₁ d₂ : ℕ) (F : BihomPoly R) :
    IsBihomogeneous d₁ d₂ F ↔
      ∀ ⦃e : Fin 3 ⊕ Fin 3 →₀ ℕ⦄, F.coeff e ≠ 0 → bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂ :=
  Iff.rfl

private lemma isBihomogeneous_iff_isWeightedHomogeneous (d₁ d₂ : ℕ) (F : BihomPoly R) :
    IsBihomogeneous d₁ d₂ F ↔
      F.IsWeightedHomogeneous leftWeight d₁ ∧ F.IsWeightedHomogeneous rightWeight d₂ := by
  constructor
  · intro h
    exact ⟨fun e he ↦ by rw [← bihomLeftDeg_eq_weight]; exact (h he).1,
      fun e he ↦ by rw [← bihomRightDeg_eq_weight]; exact (h he).2⟩
  · rintro ⟨h₁, h₂⟩ e he
    exact ⟨by rw [bihomLeftDeg_eq_weight]; exact h₁ he,
      by rw [bihomRightDeg_eq_weight]; exact h₂ he⟩

/-- The zero polynomial is bihomogeneous of every bidegree $(d_1, d_2)$. -/
theorem isBihomogeneous_zero (d₁ d₂ : ℕ) : IsBihomogeneous d₁ d₂ (0 : BihomPoly R) := fun _ he ↦ by
  simp at he

/-- Every constant polynomial is bihomogeneous of bidegree $(0, 0)$. -/
theorem isBihomogeneous_C (r : R) : IsBihomogeneous 0 0 (C r : BihomPoly R) := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous]
  exact ⟨isWeightedHomogeneous_C _ r, isWeightedHomogeneous_C _ r⟩

/-- The constant polynomial `1` is bihomogeneous of bidegree $(0, 0)$. -/
theorem isBihomogeneous_one : IsBihomogeneous 0 0 (1 : BihomPoly R) := isBihomogeneous_C 1

/-- Each left coordinate variable $x_i$ is bihomogeneous of bidegree $(1, 0)$. -/
theorem isBihomogeneous_bihomX (i : Fin 3) : IsBihomogeneous 1 0 (bihomX i : BihomPoly R) := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous, bihomX_def]
  exact ⟨isWeightedHomogeneous_X R leftWeight (Sum.inl i),
    isWeightedHomogeneous_X R rightWeight (Sum.inl i)⟩

/-- Each right coordinate variable $y_j$ is bihomogeneous of bidegree $(0, 1)$. -/
theorem isBihomogeneous_bihomY (j : Fin 3) : IsBihomogeneous 0 1 (bihomY j : BihomPoly R) := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous, bihomY_def]
  exact ⟨isWeightedHomogeneous_X R leftWeight (Sum.inr j),
    isWeightedHomogeneous_X R rightWeight (Sum.inr j)⟩

/-- A monomial is bihomogeneous of bidegree `(bihomLeftDeg e, bihomRightDeg e)`. -/
theorem isBihomogeneous_monomial {e : Fin 3 ⊕ Fin 3 →₀ ℕ} {d₁ d₂ : ℕ} (r : R)
    (h₁ : bihomLeftDeg e = d₁) (h₂ : bihomRightDeg e = d₂) :
    IsBihomogeneous d₁ d₂ (monomial e r) := by
  intro d hd
  rw [coeff_monomial] at hd
  split_ifs at hd with h
  · subst h; exact ⟨h₁, h₂⟩
  · exact absurd rfl hd

namespace IsBihomogeneous

/-- Sum of two bihomogeneous polynomials of the same bidegree $(d_1, d_2)$. -/
theorem add {d₁ d₂ : ℕ} {F G : BihomPoly R}
    (hF : IsBihomogeneous d₁ d₂ F) (hG : IsBihomogeneous d₁ d₂ G) :
    IsBihomogeneous d₁ d₂ (F + G) := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous] at hF hG ⊢
  exact ⟨hF.1.add hG.1, hF.2.add hG.2⟩

/-- Scalar multiple of a bihomogeneous polynomial preserves bidegree. -/
theorem smul {d₁ d₂ : ℕ} {F : BihomPoly R} (hF : IsBihomogeneous d₁ d₂ F) (r : R) :
    IsBihomogeneous d₁ d₂ (r • F) := by
  rw [smul_eq_C_mul, isBihomogeneous_iff_isWeightedHomogeneous]
  rw [isBihomogeneous_iff_isWeightedHomogeneous] at hF
  exact ⟨hF.1.C_mul r, hF.2.C_mul r⟩

/-- Multiplication by a constant polynomial preserves bidegree. -/
theorem C_mul {d₁ d₂ : ℕ} {F : BihomPoly R} (hF : IsBihomogeneous d₁ d₂ F) (r : R) :
    IsBihomogeneous d₁ d₂ (C r * F) := by rw [← smul_eq_C_mul]; exact hF.smul r

/-- Negation of a bihomogeneous polynomial over a commutative ring preserves bidegree. -/
theorem neg {S : Type*} [CommRing S] {d₁ d₂ : ℕ} {F : BihomPoly S}
    (hF : IsBihomogeneous d₁ d₂ F) : IsBihomogeneous d₁ d₂ (-F) := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous] at hF ⊢; exact ⟨hF.1.neg, hF.2.neg⟩

/-- Difference of two bihomogeneous polynomials of the same bidegree over a commutative ring. -/
theorem sub {S : Type*} [CommRing S] {d₁ d₂ : ℕ} {F G : BihomPoly S}
    (hF : IsBihomogeneous d₁ d₂ F) (hG : IsBihomogeneous d₁ d₂ G) :
    IsBihomogeneous d₁ d₂ (F - G) := by rw [sub_eq_add_neg]; exact hF.add hG.neg

/-- Product of bihomogeneous polynomials adds bidegrees. -/
theorem mul {d₁ d₂ e₁ e₂ : ℕ} {F G : BihomPoly R}
    (hF : IsBihomogeneous d₁ d₂ F) (hG : IsBihomogeneous e₁ e₂ G) :
    IsBihomogeneous (d₁ + e₁) (d₂ + e₂) (F * G) := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous] at hF hG ⊢
  exact ⟨hF.1.mul hG.1, hF.2.mul hG.2⟩

/-- Natural power of a bihomogeneous polynomial scales both bidegrees. -/
theorem pow {d₁ d₂ : ℕ} {F : BihomPoly R} (hF : IsBihomogeneous d₁ d₂ F) (n : ℕ) :
    IsBihomogeneous (d₁ * n) (d₂ * n) (F ^ n) := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous] at hF ⊢
  simpa [nsmul_eq_mul, mul_comm] using And.intro (hF.1.pow n) (hF.2.pow n)

/-- Base change of coefficients preserves bihomogeneity. -/
theorem map {S : Type*} [CommSemiring S] {d₁ d₂ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous d₁ d₂ F) (φ : R →+* S) :
    IsBihomogeneous d₁ d₂ (MvPolynomial.map φ F) := fun _ he ↦ by
  rw [coeff_map] at he
  exact hF fun h0 ↦ he (by rw [h0, map_zero])

/-- Every $(d_1, d_2)$-bihomogeneous polynomial is homogeneous of total degree $d_1 + d_2$. -/
theorem isHomogeneous {d₁ d₂ : ℕ} {F : BihomPoly R} (hF : IsBihomogeneous d₁ d₂ F) :
    F.IsHomogeneous (d₁ + d₂) := by
  intro e he
  have ⟨h₁, h₂⟩ := hF he
  have hw : Finsupp.weight (1 : Fin 3 ⊕ Fin 3 → ℕ) e = e.degree := by
    rw [Finsupp.degree_eq_weight_one]; rfl
  rw [hw, ← bihomLeftDeg_add_bihomRightDeg, h₁, h₂]

/-- Left partial differentiation reduces the left bidegree by `1` and preserves the right bidegree.
-/
theorem pderiv_inl {d₁ d₂ : ℕ} {F : BihomPoly R} (hF : IsBihomogeneous (d₁ + 1) d₂ F) (i : Fin 3) :
    IsBihomogeneous d₁ d₂ (pderiv (Sum.inl i) F) := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous] at hF ⊢
  exact ⟨hF.1.pderiv rfl, hF.2.pderiv (by simp [rightWeight])⟩

/-- Right partial differentiation preserves the left bidegree and reduces the right bidegree by `1`.
-/
theorem pderiv_inr {d₁ d₂ : ℕ} {F : BihomPoly R} (hF : IsBihomogeneous d₁ (d₂ + 1) F) (j : Fin 3) :
    IsBihomogeneous d₁ d₂ (pderiv (Sum.inr j) F) := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous] at hF ⊢
  exact ⟨hF.1.pderiv (by simp [leftWeight]), hF.2.pderiv rfl⟩

/-- Left Euler identity: $\sum_{i=0}^2 x_i \partial_{x_i} F = d_1 F$ for every
$(d_1, d_2)$-bihomogeneous polynomial $F$. -/
theorem sum_bihomX_mul_pderiv_inl {d₁ d₂ : ℕ} {F : BihomPoly R} (hF : IsBihomogeneous d₁ d₂ F) :
    ∑ i : Fin 3, bihomX i * pderiv (Sum.inl i) F = d₁ • F := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous] at hF
  have h := hF.1.sum_weight_X_mul_pderiv
  rw [Fintype.sum_sum_type] at h
  simpa [leftWeight, bihomX_def] using h

/-- Right Euler identity: $\sum_{j=0}^2 y_j \partial_{y_j} F = d_2 F$ for every
$(d_1, d_2)$-bihomogeneous polynomial $F$. -/
theorem sum_bihomY_mul_pderiv_inr {d₁ d₂ : ℕ} {F : BihomPoly R} (hF : IsBihomogeneous d₁ d₂ F) :
    ∑ j : Fin 3, bihomY j * pderiv (Sum.inr j) F = d₂ • F := by
  rw [isBihomogeneous_iff_isWeightedHomogeneous] at hF
  have h := hF.2.sum_weight_X_mul_pderiv
  rw [Fintype.sum_sum_type] at h
  simpa [rightWeight, bihomY_def] using h

end IsBihomogeneous

variable (R)

/-- The $R$-submodule of bihomogeneous polynomials of bidegree $(d_1, d_2)$ on
$\mathbb{P}^2 \times \mathbb{P}^2$. -/
def bihomSubmodule (d₁ d₂ : ℕ) : Submodule R (BihomPoly R) where
  carrier := {F | IsBihomogeneous d₁ d₂ F}
  zero_mem' := isBihomogeneous_zero d₁ d₂
  add_mem' hF hG := hF.add hG
  smul_mem' r _ hF := hF.smul r

variable {R}

/-- Membership in `AlgebraicGeometry.bihomSubmodule R d₁ d₂` is equivalent to
`AlgebraicGeometry.IsBihomogeneous d₁ d₂`. -/
@[simp, grind =]
theorem mem_bihomSubmodule (d₁ d₂ : ℕ) (F : BihomPoly R) :
    F ∈ bihomSubmodule R d₁ d₂ ↔ IsBihomogeneous d₁ d₂ F := Iff.rfl

variable (R)

/-- `bihomSubmodule R d₁ d₂` coincides with `MvPolynomial.restrictSupport` on exponents of
bidegree `(d₁, d₂)`. -/
theorem bihomSubmodule_eq_restrictSupport (d₁ d₂ : ℕ) :
    bihomSubmodule R d₁ d₂ =
      MvPolynomial.restrictSupport R
        {e : Fin 3 ⊕ Fin 3 →₀ ℕ | bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂} := by
  ext F
  simp [mem_restrictSupport_iff, IsBihomogeneous, Set.subset_def, mem_support_iff]

/-- The canonical monomial basis of `AlgebraicGeometry.bihomSubmodule R d₁ d₂`. -/
noncomputable def bihomMonomialBasis (d₁ d₂ : ℕ) :
    Module.Basis {e : Fin 3 ⊕ Fin 3 →₀ ℕ // bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂}
      R (bihomSubmodule R d₁ d₂) :=
  (MvPolynomial.basisRestrictSupport R
    {e : Fin 3 ⊕ Fin 3 →₀ ℕ | bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂}).map
    (LinearEquiv.ofEq _ _ (bihomSubmodule_eq_restrictSupport R d₁ d₂).symm)

/-- Coordinates of a bihomogeneous form in `bihomMonomialBasis R d₁ d₂` are its coefficients. -/
@[simp, grind =] theorem bihomMonomialBasis_repr (d₁ d₂ : ℕ) (F : bihomSubmodule R d₁ d₂)
    (e : {e : Fin 3 ⊕ Fin 3 →₀ ℕ // bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂}) :
    (bihomMonomialBasis R d₁ d₂).repr F e = (F : BihomPoly R).coeff e.val := rfl

/-- Evaluation of `bihomMonomialBasis R d₁ d₂` on an exponent returns the corresponding monomial. -/
@[simp, grind =] theorem bihomMonomialBasis_apply (d₁ d₂ : ℕ)
    (e : {e : Fin 3 ⊕ Fin 3 →₀ ℕ // bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂}) :
    ((bihomMonomialBasis R d₁ d₂ e : bihomSubmodule R d₁ d₂) : BihomPoly R) =
      MvPolynomial.monomial e.val 1 := by
  ext d
  by_cases hd : bihomLeftDeg d = d₁ ∧ bihomRightDeg d = d₂
  · have h := bihomMonomialBasis_repr R d₁ d₂ (bihomMonomialBasis R d₁ d₂ e) ⟨d, hd⟩
    rw [Module.Basis.repr_self, Finsupp.single_apply] at h
    rw [← h, MvPolynomial.coeff_monomial]
    simp [Subtype.ext_iff]
  · have h0 : ((bihomMonomialBasis R d₁ d₂ e : bihomSubmodule R d₁ d₂) : BihomPoly R).coeff d =
        0 := by
      by_contra hne
      exact hd ((bihomMonomialBasis R d₁ d₂ e).property hne)
    simp [h0, MvPolynomial.coeff_monomial, show d ≠ e.val from fun h ↦ hd (h ▸ e.property)]

instance bihomSubmodule_moduleFree (d₁ d₂ : ℕ) :
    Module.Free R (bihomSubmodule R d₁ d₂) :=
  Module.Free.of_basis (bihomMonomialBasis R d₁ d₂)

private noncomputable def bihomExpEquiv (d₁ d₂ : ℕ) :
    {e : Fin 3 ⊕ Fin 3 →₀ ℕ // bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂} ≃
      {a : Fin 3 →₀ ℕ // a.degree = d₁} × {b : Fin 3 →₀ ℕ // b.degree = d₂} where
  toFun e :=
    (⟨(Finsupp.sumFinsuppEquivProdFinsupp e.val).1, by
        rw [Finsupp.degree_eq_sum]; simpa [bihomLeftDeg_def] using e.property.1⟩,
      ⟨(Finsupp.sumFinsuppEquivProdFinsupp e.val).2, by
        rw [Finsupp.degree_eq_sum]; simpa [bihomRightDeg_def] using e.property.2⟩)
  invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
    ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b),
      ⟨by rw [bihomLeftDeg_def, ← ha, Finsupp.degree_eq_sum]; simp,
       by rw [bihomRightDeg_def, ← hb, Finsupp.degree_eq_sum]; simp⟩⟩
  left_inv e := by ext v; rcases v with i | j <;> simp
  right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by ext i <;> simp

private lemma finite_bihomExp (d₁ d₂ : ℕ) :
    Finite {e : Fin 3 ⊕ Fin 3 →₀ ℕ // bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂} := by
  have hfin : ∀ d : ℕ, Finite {a : Fin 3 →₀ ℕ // a.degree = d} := fun d ↦
    Finite.of_equiv (Finset.univ.finsuppAntidiag d : Finset (Fin 3 →₀ ℕ))
      (Equiv.subtypeEquiv (Equiv.refl _) (fun a ↦ by
        simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum])).symm
  have := hfin d₁
  have := hfin d₂
  exact Finite.of_equiv _ (bihomExpEquiv d₁ d₂).symm

instance bihomSubmodule_moduleFinite (d₁ d₂ : ℕ) :
    Module.Finite R (bihomSubmodule R d₁ d₂) := by
  have : Finite {e : Fin 3 ⊕ Fin 3 →₀ ℕ // bihomLeftDeg e = d₁ ∧ bihomRightDeg e = d₂} :=
    finite_bihomExp d₁ d₂
  exact Module.Finite.of_basis (bihomMonomialBasis R d₁ d₂)

/-- Exact rank of `bihomSubmodule R d₁ d₂` over any commutative semiring with strong rank
condition: $\mathrm{rank}_R V_{d_1, d_2}(R) = \binom{d_1 + 2}{2} \binom{d_2 + 2}{2}$. -/
theorem finrank_bihomSubmodule [StrongRankCondition R] (d₁ d₂ : ℕ) :
    Module.finrank R (bihomSubmodule R d₁ d₂) = Nat.multichoose 3 d₁ * Nat.multichoose 3 d₂ := by
  rw [Module.finrank_eq_nat_card_basis (bihomMonomialBasis R d₁ d₂),
    Nat.card_congr (bihomExpEquiv d₁ d₂), Nat.card_prod]
  have hdeg : ∀ d : ℕ, Nat.card {a : Fin 3 →₀ ℕ // a.degree = d} = Nat.multichoose 3 d := fun d ↦ by
    have h := TauCeti.finrank_homogeneousSubmodule (Fin 3) R d
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin] at h
    exact h.symm
  rw [hdeg d₁, hdeg d₂]

variable {R}

/-- Over any field $K$, the space of $(2, 2)$-bihomogeneous forms on
$\mathbb{P}^2 \times \mathbb{P}^2$ has dimension $36$. -/
theorem finrank_bihomSubmodule_two_two (K : Type*) [Field K] :
    Module.finrank K (bihomSubmodule K 2 2) = 36 := by
  rw [finrank_bihomSubmodule, Nat.multichoose_eq]; decide

/-- Over any field $K$, the space of $(1, 1)$-bihomogeneous forms on
$\mathbb{P}^2 \times \mathbb{P}^2$ has dimension $9$. -/
theorem finrank_bihomSubmodule_one_one (K : Type*) [Field K] :
    Module.finrank K (bihomSubmodule K 1 1) = 9 := by
  rw [finrank_bihomSubmodule, Nat.multichoose_eq]; decide

/-- Over any field $K$, the space of ternary quadratic forms on $\mathbb{P}^2$ has dimension $6$.
-/
theorem finrank_homogeneousSubmodule_two (K : Type*) [Field K] :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 3) K 2) = 6 := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  decide

end BihomogeneousBasics

/-! ### Part 2: Factor swap, diagonal restriction, embeddings, and projections -/

section BihomogeneousMaps

variable (R : Type*) [CommSemiring R]

/-- Factor-swap $R$-algebra involution on $R[x, y]$ exchanging $x_i \leftrightarrow y_i$. -/
noncomputable def bihomSwapAlgEquiv : BihomPoly R ≃ₐ[R] BihomPoly R :=
  MvPolynomial.renameEquiv R (Equiv.sumComm (Fin 3) (Fin 3))

/-- Diagonal pullback $R$-algebra homomorphism $R[x, y] \to R[X_0, X_1, X_2]$ sending both $x_i$
and $y_i$ to $X_i$. -/
noncomputable def diagonalRestrictAlgHom : BihomPoly R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename (Sum.elim id id)

/-- Left-factor embedding $R[X_0, X_1, X_2] \hookrightarrow R[x, y]$ sending $X_i \mapsto x_i$. -/
noncomputable def embedLeftAlgHom : MvPolynomial (Fin 3) R →ₐ[R] BihomPoly R :=
  MvPolynomial.rename Sum.inl

/-- Right-factor embedding $R[X_0, X_1, X_2] \hookrightarrow R[x, y]$ sending $X_j \mapsto y_j$. -/
noncomputable def embedRightAlgHom : MvPolynomial (Fin 3) R →ₐ[R] BihomPoly R :=
  MvPolynomial.rename Sum.inr

/-- Left-factor evaluation projection sending $x_i \mapsto X_i$ and $y_j \mapsto 0$. -/
noncomputable def projLeftAlgHom : BihomPoly R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X 0)

/-- Right-factor evaluation projection sending $x_i \mapsto 0$ and $y_j \mapsto X_j$. -/
noncomputable def projRightAlgHom : BihomPoly R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (Sum.elim 0 MvPolynomial.X)

/-- Unfolding identity for `AlgebraicGeometry.bihomSwapAlgEquiv`. -/
theorem bihomSwapAlgEquiv_def :
    bihomSwapAlgEquiv R = MvPolynomial.renameEquiv R (Equiv.sumComm (Fin 3) (Fin 3)) := rfl

/-- Unfolding identity for `AlgebraicGeometry.diagonalRestrictAlgHom`. -/
theorem diagonalRestrictAlgHom_def :
    diagonalRestrictAlgHom R = MvPolynomial.rename (Sum.elim id id) := rfl

/-- Unfolding identity for `AlgebraicGeometry.embedLeftAlgHom`. -/
theorem embedLeftAlgHom_def : embedLeftAlgHom R = MvPolynomial.rename Sum.inl := rfl

/-- Unfolding identity for `AlgebraicGeometry.embedRightAlgHom`. -/
theorem embedRightAlgHom_def : embedRightAlgHom R = MvPolynomial.rename Sum.inr := rfl

/-- Unfolding identity for `AlgebraicGeometry.projLeftAlgHom`. -/
theorem projLeftAlgHom_def : projLeftAlgHom R = MvPolynomial.aeval (Sum.elim MvPolynomial.X 0) :=
  rfl

/-- Unfolding identity for `AlgebraicGeometry.projRightAlgHom`. -/
theorem projRightAlgHom_def : projRightAlgHom R = MvPolynomial.aeval (Sum.elim 0 MvPolynomial.X) :=
  rfl

@[simp, grind =]
theorem bihomSwapAlgEquiv_bihomX (i : Fin 3) : bihomSwapAlgEquiv R (bihomX i) = bihomY i := by
  simp [bihomSwapAlgEquiv_def, bihomX_def, bihomY_def]

@[simp, grind =]
theorem bihomSwapAlgEquiv_bihomY (j : Fin 3) : bihomSwapAlgEquiv R (bihomY j) = bihomX j := by
  simp [bihomSwapAlgEquiv_def, bihomX_def, bihomY_def]

@[simp, grind =]
theorem bihomSwapAlgEquiv_symm : (bihomSwapAlgEquiv R).symm = bihomSwapAlgEquiv R := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  rintro (i | j) <;> simp [bihomSwapAlgEquiv_def]

/-- `bihomSwapAlgEquiv R` is an involution. -/
@[simp, grind =]
theorem bihomSwapAlgEquiv_involutive (F : BihomPoly R) :
    bihomSwapAlgEquiv R (bihomSwapAlgEquiv R F) = F := by
  simpa [bihomSwapAlgEquiv_symm] using (bihomSwapAlgEquiv R).symm_apply_apply F

@[simp, grind =]
theorem diagonalRestrictAlgHom_bihomX (i : Fin 3) :
    diagonalRestrictAlgHom R (bihomX i) = MvPolynomial.X i := by
  simp [diagonalRestrictAlgHom_def, bihomX_def]

@[simp, grind =]
theorem diagonalRestrictAlgHom_bihomY (j : Fin 3) :
    diagonalRestrictAlgHom R (bihomY j) = MvPolynomial.X j := by
  simp [diagonalRestrictAlgHom_def, bihomY_def]

@[simp, grind =]
theorem embedLeftAlgHom_X (i : Fin 3) : embedLeftAlgHom R (MvPolynomial.X i) = bihomX i := by
  simp [embedLeftAlgHom_def, bihomX_def]

@[simp, grind =]
theorem embedRightAlgHom_X (j : Fin 3) : embedRightAlgHom R (MvPolynomial.X j) = bihomY j := by
  simp [embedRightAlgHom_def, bihomY_def]

@[simp, grind =]
theorem projLeftAlgHom_bihomX (i : Fin 3) :
    projLeftAlgHom R (bihomX i) = MvPolynomial.X i := by simp [projLeftAlgHom_def, bihomX_def]

@[simp, grind =]
theorem projLeftAlgHom_bihomY (j : Fin 3) :
    projLeftAlgHom R (bihomY j) = 0 := by simp [projLeftAlgHom_def, bihomY_def]

@[simp, grind =]
theorem projRightAlgHom_bihomX (i : Fin 3) :
    projRightAlgHom R (bihomX i) = 0 := by simp [projRightAlgHom_def, bihomX_def]

@[simp, grind =]
theorem projRightAlgHom_bihomY (j : Fin 3) :
    projRightAlgHom R (bihomY j) = MvPolynomial.X j := by simp [projRightAlgHom_def, bihomY_def]

@[simp, grind =]
theorem bihomSwapAlgEquiv_embedLeftAlgHom (f : MvPolynomial (Fin 3) R) :
    bihomSwapAlgEquiv R (embedLeftAlgHom R f) = embedRightAlgHom R f := by
  change ((bihomSwapAlgEquiv R).toAlgHom.comp (embedLeftAlgHom R)) f = embedRightAlgHom R f
  congr 1; apply MvPolynomial.algHom_ext; intro i; simp

@[simp, grind =]
theorem bihomSwapAlgEquiv_embedRightAlgHom (f : MvPolynomial (Fin 3) R) :
    bihomSwapAlgEquiv R (embedRightAlgHom R f) = embedLeftAlgHom R f := by
  change ((bihomSwapAlgEquiv R).toAlgHom.comp (embedRightAlgHom R)) f = embedLeftAlgHom R f
  congr 1; apply MvPolynomial.algHom_ext; intro j; simp

@[simp, grind =]
theorem diagonalRestrictAlgHom_embedLeftAlgHom (f : MvPolynomial (Fin 3) R) :
    diagonalRestrictAlgHom R (embedLeftAlgHom R f) = f := by
  change ((diagonalRestrictAlgHom R).comp (embedLeftAlgHom R)) f = AlgHom.id R _ f
  congr 1; apply MvPolynomial.algHom_ext; intro i; simp

@[simp, grind =]
theorem diagonalRestrictAlgHom_embedRightAlgHom (f : MvPolynomial (Fin 3) R) :
    diagonalRestrictAlgHom R (embedRightAlgHom R f) = f := by
  change ((diagonalRestrictAlgHom R).comp (embedRightAlgHom R)) f = AlgHom.id R _ f
  congr 1; apply MvPolynomial.algHom_ext; intro j; simp

@[simp, grind =]
theorem diagonalRestrictAlgHom_bihomSwapAlgEquiv (F : BihomPoly R) :
    diagonalRestrictAlgHom R (bihomSwapAlgEquiv R F) = diagonalRestrictAlgHom R F := by
  change ((diagonalRestrictAlgHom R).comp (bihomSwapAlgEquiv R).toAlgHom) F =
    diagonalRestrictAlgHom R F
  congr 1; apply MvPolynomial.algHom_ext; intro v
  rcases v with i | j <;> simp [← bihomX_def, ← bihomY_def]

@[simp, grind =]
theorem projLeftAlgHom_embedLeftAlgHom (f : MvPolynomial (Fin 3) R) :
    projLeftAlgHom R (embedLeftAlgHom R f) = f := by
  change ((projLeftAlgHom R).comp (embedLeftAlgHom R)) f = AlgHom.id R _ f
  congr 1; apply MvPolynomial.algHom_ext; intro i; simp

@[simp, grind =]
theorem projRightAlgHom_embedRightAlgHom (f : MvPolynomial (Fin 3) R) :
    projRightAlgHom R (embedRightAlgHom R f) = f := by
  change ((projRightAlgHom R).comp (embedRightAlgHom R)) f = AlgHom.id R _ f
  congr 1; apply MvPolynomial.algHom_ext; intro j; simp

@[simp, grind =]
theorem projLeftAlgHom_bihomSwapAlgEquiv (F : BihomPoly R) :
    projLeftAlgHom R (bihomSwapAlgEquiv R F) = projRightAlgHom R F := by
  change ((projLeftAlgHom R).comp (bihomSwapAlgEquiv R).toAlgHom) F = projRightAlgHom R F
  congr 1; apply MvPolynomial.algHom_ext; intro v
  rcases v with i | j <;> simp [← bihomX_def, ← bihomY_def]

@[simp, grind =]
theorem projRightAlgHom_bihomSwapAlgEquiv (F : BihomPoly R) :
    projRightAlgHom R (bihomSwapAlgEquiv R F) = projLeftAlgHom R F := by
  rw [← projLeftAlgHom_bihomSwapAlgEquiv, bihomSwapAlgEquiv_involutive]

variable {R}

@[simp, grind =]
theorem eval_bihomSwapAlgEquiv (x y : Fin 3 → R) (F : BihomPoly R) :
    eval (Sum.elim x y) (bihomSwapAlgEquiv R F) = eval (Sum.elim y x) F := by
  change ((aeval (Sum.elim x y)).comp (bihomSwapAlgEquiv R).toAlgHom) F = aeval (Sum.elim y x) F
  congr 1; apply MvPolynomial.algHom_ext; intro v
  rcases v with i | j <;> simp [← bihomX_def, ← bihomY_def]

@[simp, grind =]
theorem eval_diagonalRestrictAlgHom (x : Fin 3 → R) (F : BihomPoly R) :
    eval x (diagonalRestrictAlgHom R F) = eval (Sum.elim x x) F := by
  change ((aeval x).comp (diagonalRestrictAlgHom R)) F = aeval (Sum.elim x x) F
  congr 1; apply MvPolynomial.algHom_ext; intro v
  rcases v with i | j <;> simp [← bihomX_def, ← bihomY_def]

@[simp, grind =]
theorem eval_embedLeftAlgHom (x y : Fin 3 → R) (f : MvPolynomial (Fin 3) R) :
    eval (Sum.elim x y) (embedLeftAlgHom R f) = eval x f := by
  simp [embedLeftAlgHom_def, eval_rename, Function.comp_def]

@[simp, grind =]
theorem eval_embedRightAlgHom (x y : Fin 3 → R) (f : MvPolynomial (Fin 3) R) :
    eval (Sum.elim x y) (embedRightAlgHom R f) = eval y f := by
  simp [embedRightAlgHom_def, eval_rename, Function.comp_def]

@[simp, grind =]
theorem map_bihomSwapAlgEquiv {S : Type*} [CommSemiring S] (φ : R →+* S) (F : BihomPoly R) :
    MvPolynomial.map φ (bihomSwapAlgEquiv R F) = bihomSwapAlgEquiv S (MvPolynomial.map φ F) := by
  simpa [bihomSwapAlgEquiv_def] using map_rename φ (Equiv.sumComm (Fin 3) (Fin 3)) F

@[simp, grind =]
theorem map_projLeftAlgHom {S : Type*} [CommSemiring S] (φ : R →+* S) (F : BihomPoly R) :
    MvPolynomial.map φ (projLeftAlgHom R F) = projLeftAlgHom S (MvPolynomial.map φ F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [projLeftAlgHom_def]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with i | j <;> simp [← bihomX_def, ← bihomY_def, hp]

@[simp, grind =]
theorem map_embedLeftAlgHom {S : Type*} [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial (Fin 3) R) :
    MvPolynomial.map φ (embedLeftAlgHom R f) = embedLeftAlgHom S (MvPolynomial.map φ f) := by
  simp [embedLeftAlgHom_def, map_rename]

@[simp, grind =]
theorem map_embedRightAlgHom {S : Type*} [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial (Fin 3) R) :
    MvPolynomial.map φ (embedRightAlgHom R f) = embedRightAlgHom S (MvPolynomial.map φ f) := by
  simp [embedRightAlgHom_def, map_rename]

@[simp, grind =]
theorem pderiv_inl_bihomSwapAlgEquiv (i : Fin 3) (F : BihomPoly R) :
    pderiv (Sum.inl i) (bihomSwapAlgEquiv R F) = bihomSwapAlgEquiv R (pderiv (Sum.inr i) F) := by
  simpa [bihomSwapAlgEquiv_def] using
    MvPolynomial.pderiv_rename (Equiv.sumComm (Fin 3) (Fin 3)).injective (Sum.inr i) F

@[simp, grind =]
theorem pderiv_inr_bihomSwapAlgEquiv (j : Fin 3) (F : BihomPoly R) :
    pderiv (Sum.inr j) (bihomSwapAlgEquiv R F) = bihomSwapAlgEquiv R (pderiv (Sum.inl j) F) := by
  simpa [bihomSwapAlgEquiv_def] using
    MvPolynomial.pderiv_rename (Equiv.sumComm (Fin 3) (Fin 3)).injective (Sum.inl j) F

@[simp, grind =]
theorem pderiv_inl_embedLeftAlgHom (i : Fin 3) (f : MvPolynomial (Fin 3) R) :
    pderiv (Sum.inl i) (embedLeftAlgHom R f) = embedLeftAlgHom R (pderiv i f) := by
  simpa [embedLeftAlgHom_def] using MvPolynomial.pderiv_rename Sum.inl_injective i f

@[simp, grind =]
theorem pderiv_inr_embedLeftAlgHom (j : Fin 3) (f : MvPolynomial (Fin 3) R) :
    pderiv (Sum.inr j) (embedLeftAlgHom R f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [embedLeftAlgHom_def]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [Derivation.leibniz, hp]

@[simp, grind =]
theorem pderiv_inr_embedRightAlgHom (j : Fin 3) (f : MvPolynomial (Fin 3) R) :
    pderiv (Sum.inr j) (embedRightAlgHom R f) = embedRightAlgHom R (pderiv j f) := by
  simpa [embedRightAlgHom_def] using MvPolynomial.pderiv_rename Sum.inr_injective j f

@[simp, grind =]
theorem pderiv_inl_embedRightAlgHom (i : Fin 3) (f : MvPolynomial (Fin 3) R) :
    pderiv (Sum.inl i) (embedRightAlgHom R f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [embedRightAlgHom_def]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [Derivation.leibniz, hp]

/-- Factor swap exchanges the two bidegrees $(d_1, d_2) \mapsto (d_2, d_1)$. -/
theorem isBihomogeneous_bihomSwap {d₁ d₂ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous d₁ d₂ F) : IsBihomogeneous d₂ d₁ (bihomSwapAlgEquiv R F) := by
  intro e he
  let σ := Equiv.sumComm (Fin 3) (Fin 3)
  have hinv : Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm e) = e := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  have hcoeff : (bihomSwapAlgEquiv R F).coeff e = F.coeff (Finsupp.mapDomain σ.symm e) := by
    change (MvPolynomial.rename σ F).coeff e = _
    conv_lhs => rw [← hinv]
    exact MvPolynomial.coeff_rename_mapDomain σ σ.injective F _
  rw [hcoeff] at he
  have ⟨h₁, h₂⟩ := hF he
  constructor
  · rw [← h₂, bihomLeftDeg_def, bihomRightDeg_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [σ] using (Finsupp.mapDomain_apply_of_injective σ.symm.injective e (Sum.inl i)).symm
  · rw [← h₁, bihomLeftDeg_def, bihomRightDeg_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [σ] using (Finsupp.mapDomain_apply_of_injective σ.symm.injective e (Sum.inr j)).symm

/-- Factor swap preserves bihomogeneity as an equivalence $(d_1, d_2) \leftrightarrow (d_2, d_1)$.
-/
theorem isBihomogeneous_bihomSwap_iff (d₁ d₂ : ℕ) (F : BihomPoly R) :
    IsBihomogeneous d₂ d₁ (bihomSwapAlgEquiv R F) ↔ IsBihomogeneous d₁ d₂ F :=
  ⟨fun h ↦ by simpa using isBihomogeneous_bihomSwap h, isBihomogeneous_bihomSwap⟩

/-- Diagonal restriction sends $(d_1, d_2)$-bihomogeneous polynomials to homogeneous polynomials of
degree $d_1 + d_2$. -/
theorem isHomogeneous_diagonalRestrictAlgHom {d₁ d₂ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous d₁ d₂ F) : (diagonalRestrictAlgHom R F).IsHomogeneous (d₁ + d₂) := by
  rw [← mem_bihomSubmodule, bihomSubmodule_eq_restrictSupport,
    MvPolynomial.restrictSupport, AddMonoidAlgebra.supported_eq_span_single] at hF
  refine Submodule.span_induction ?_ ?_ (fun p q _ _ hp hq ↦ ?_) (fun r p _ hp ↦ ?_) hF
  · rintro _ ⟨e, ⟨h₁, h₂⟩, rfl⟩
    dsimp only
    rw [MvPolynomial.single_eq_monomial, diagonalRestrictAlgHom_def, rename_monomial]
    apply isHomogeneous_monomial
    rw [Finsupp.degree_mapDomain, ← bihomLeftDeg_add_bihomRightDeg, h₁, h₂]
  · rw [map_zero]; exact isHomogeneous_zero _ _ _
  · rw [map_add]; exact hp.add hq
  · rw [map_smul, smul_eq_C_mul]; exact hp.C_mul r

/-- Left embedding sends degree-$d$ homogeneous polynomials to $(d, 0)$-bihomogeneous polynomials.
-/
theorem isBihomogeneous_embedLeftAlgHom {d : ℕ} {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous d) : IsBihomogeneous d 0 (embedLeftAlgHom R f) := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hf
  refine Submodule.span_induction ?_ ?_ (fun p q _ _ hp hq ↦ ?_) (fun r p _ hp ↦ ?_) hf
  · rintro _ ⟨e, he, rfl⟩
    dsimp only
    rw [MvPolynomial.single_eq_monomial, embedLeftAlgHom_def, rename_monomial]
    apply isBihomogeneous_monomial
    · rw [bihomLeftDeg_def, ← he, Finsupp.degree_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective e i
    · rw [bihomRightDeg_def]
      exact Finset.sum_eq_zero fun j _ ↦
        Finsupp.mapDomain_of_notMem_range e (Sum.inr j) (by simp)
  · rw [map_zero]; exact isBihomogeneous_zero d 0
  · rw [map_add]; exact hp.add hq
  · rw [map_smul]; exact hp.smul r

/-- Right embedding sends degree-$d$ homogeneous polynomials to $(0, d)$-bihomogeneous polynomials.
-/
theorem isBihomogeneous_embedRightAlgHom {d : ℕ} {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous d) : IsBihomogeneous 0 d (embedRightAlgHom R f) := by
  rw [← bihomSwapAlgEquiv_embedLeftAlgHom]
  exact isBihomogeneous_bihomSwap (isBihomogeneous_embedLeftAlgHom hf)

/-- Every $(d_1, 0)$-bihomogeneous polynomial depends only on the left variables and is recovered
from `projLeftAlgHom R`. -/
theorem embedLeftAlgHom_projLeftAlgHom_of_isBihomogeneous {d₁ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous d₁ 0 F) : embedLeftAlgHom R (projLeftAlgHom R F) = F := by
  rw [← mem_bihomSubmodule, bihomSubmodule_eq_restrictSupport,
    MvPolynomial.restrictSupport, AddMonoidAlgebra.supported_eq_span_single] at hF
  refine Submodule.span_induction ?_ ?_ (fun p q _ _ hp hq ↦ ?_) (fun r p _ hp ↦ ?_) hF
  · rintro _ ⟨e, ⟨_, h₂⟩, rfl⟩
    dsimp only
    rw [MvPolynomial.single_eq_monomial, monomial_eq]
    have hzero : ∀ j : Fin 3, e (Sum.inr j) = 0 := fun j ↦ by
      rw [bihomRightDeg_def, Finset.sum_eq_zero_iff] at h₂; exact h₂ j (Finset.mem_univ j)
    rw [map_mul, map_mul, projLeftAlgHom_def, embedLeftAlgHom_def]
    simp only [aeval_C, algebraMap_eq, rename_C]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_sum_type]
    simp only [hzero, pow_zero, Finset.prod_const_one, mul_one, map_prod, map_pow,
      aeval_X, Sum.elim_inl, rename_X]
  · simp
  · simp [hp, hq]
  · simp [hp]

/-- Left projection sends $(d_1, 0)$-bihomogeneous polynomials to degree-$d_1$ homogeneous
polynomials. -/
theorem isHomogeneous_projLeftAlgHom {d₁ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous d₁ 0 F) : (projLeftAlgHom R F).IsHomogeneous d₁ := by
  have h := isHomogeneous_diagonalRestrictAlgHom hF
  rw [add_zero, ← embedLeftAlgHom_projLeftAlgHom_of_isBihomogeneous hF,
    diagonalRestrictAlgHom_embedLeftAlgHom] at h
  exact h

end BihomogeneousMaps

/-! ### Part 3: Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness: $x_0^2 y_0^2 \in \mathbb{Z}[x, y]$ is $(2, 2)$-bihomogeneous and nonzero. -/
theorem exists_isBihomogeneous_two_two_int :
    ∃ F : BihomPoly ℤ, IsBihomogeneous 2 2 F ∧ F ≠ 0 := by
  refine ⟨bihomX 0 ^ 2 * bihomY 0 ^ 2, ?_, ?_⟩
  · simpa using ((isBihomogeneous_bihomX (R := ℤ) 0).pow 2).mul
      ((isBihomogeneous_bihomY (R := ℤ) 0).pow 2)
  · intro h
    have he := congrArg (eval (Sum.elim (![1, 0, 0] : Fin 3 → ℤ) (![1, 0, 0] : Fin 3 → ℤ))) h
    simp at he

/-- Negative witness: $x_0 \in \mathbb{Z}[x, y]$ is not $(2, 2)$-bihomogeneous. -/
theorem not_isBihomogeneous_two_two_bihomX :
    ¬ IsBihomogeneous 2 2 (bihomX 0 : BihomPoly ℤ) := by
  intro h
  have hne : (bihomX 0 : BihomPoly ℤ).coeff (Finsupp.single (Sum.inl 0) 1) ≠ 0 := by
    simp [bihomX_def, coeff_X]
  have hl := (h hne).1
  simp at hl

end Witnesses

end AlgebraicGeometry
