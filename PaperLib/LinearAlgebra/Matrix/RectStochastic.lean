/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Rectangular Row-Stochastic Matrices and Rectangular Permutation Matrices

Rectangular $Y \times X$ row-stochastic matrices and rectangular (row) permutation matrices
$R(h)$ associated with arbitrary maps $h \colon Y \to X$, together with their convex-geometric
characterization, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Rectangular row-stochastic matrices (`Matrix.IsRectRowStochastic`)**: entrywise nonnegativity
   and unit row sums (equivalently `A *ᵥ 1 = 1`), convexity of the stochastic polytope, and
   exact equivalence with Mathlib's `Matrix.rowStochastic` when $Y = X$.
2. **Rectangular permutation matrices (`Matrix.rectPermMatrix`, `Matrix.IsRectPermMatrix`)**:
   pullback identity `rectPermMatrix R h *ᵥ φ = φ ∘ h`, contravariant functoriality
   `rectPermMatrix R (f₂ ∘ f₁) = rectPermMatrix R f₁ * rectPermMatrix R f₂`, compatibility with
   `Equiv.Perm.permMatrix`, and the bijection `Matrix.rectPermEquiv` between `Y → X` and
   rectangular permutation matrices over any nontrivial ring or semiring.
3. **Convex decomposition and extreme points**: explicit product-weight convex decomposition
   `Matrix.exists_convex_rectPermMatrix_of_isRectRowStochastic` over any ordered commutative
   semiring, convex-hull equality `Matrix.setOf_isRectRowStochastic_eq_convexHull_rectPermMatrix`,
   and extreme-point characterization `Matrix.extremePoints_isRectRowStochastic` over linearly
   ordered fields.
4. **Non-uniqueness witness**: concrete $2 \times 3$ stochastic matrix admitting two distinct
   convex combinations of rectangular permutation matrices.

## Main definitions

* `Matrix.IsRectRowStochastic`: predicate for entrywise nonnegative rectangular matrices whose
  rows sum to `1`.
* `Matrix.rectPermMatrix`: rectangular (row) permutation matrix `R(h)` attached to `h : Y → X`.
* `Matrix.IsRectPermMatrix`: `{0, 1}`-valued matrix predicate with a unique `1` in each row.
* `Matrix.rectPermEquiv`: canonical bijection `(Y → X) ≃ {A : Matrix Y X R // IsRectPermMatrix A}`.
* `Matrix.rectStochasticProdWeight`: barycentric product weights `∏ y, A y (h y)`.
* `Matrix.rectStochasticNonuniqueMatrix`: concrete $2 \times 3$ row-stochastic matrix witnessing
  non-uniqueness of convex decompositions.

## Main results

* `Matrix.isRectRowStochastic_iff_mulVec_one`, `Matrix.convex_isRectRowStochastic`,
  `Matrix.mem_rowStochastic_iff_isRectRowStochastic`: characterization via `A *ᵥ 1 = 1`,
  convexity of the rectangular stochastic polytope, and compatibility with `Matrix.rowStochastic`.
* `Matrix.rectPermMatrix_mulVec`, `Matrix.rectPermMatrix_comp`, `Matrix.rectPermMatrix_id`,
  `Matrix.rectPermMatrix_perm_eq`, `Matrix.rectPermMatrix_injective`,
  `Matrix.isRectRowStochastic_rectPermMatrix`, `Matrix.isRectPermMatrix_iff_exists_rectPermMatrix`:
  pullback action, contravariant functoriality, square specialization, and classification of
  rectangular permutation matrices.
* `Matrix.sum_rectStochasticProdWeight`, `Matrix.sum_rectStochasticProdWeight_smul_rectPermMatrix`,
  `Matrix.exists_convex_rectPermMatrix_of_isRectRowStochastic`,
  `Matrix.setOf_isRectRowStochastic_eq_convexHull_rectPermMatrix`: Cao–McLaren–Plosker product
  decomposition and convex-hull representation.
* `Matrix.extremePoints_isRectRowStochastic`: identification of the extreme points of the
  rectangular row-stochastic polytope with the rectangular permutation matrices.
* `Matrix.rectStochasticNonuniqueMatrix_isRectRowStochastic`,
  `Matrix.exists_distinct_rectPermMatrix_convex_comb`: non-uniqueness of convex decompositions
  into rectangular permutation matrices.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics **9**, SIAM, Philadelphia, 1994, `doi:10.1137/1.9781611971262`.
* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Encyclopedia of Mathematics and
  its Applications **39**, Cambridge University Press, 1991, `doi:10.1017/cbo9781107325708`.
* L. Cao, D. McLaren, and S. Plosker, *Centrosymmetric stochastic matrices*, Linear and
  Multilinear Algebra **70** (2022), no. 3, 449–464.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
* M. G. Krein and D. Milman, *On extreme points of regular convex sets*, Studia Mathematica **9**
  (1940), 133–138, `doi:10.4064/sm-9-1-133-138`.
* Francesco Conti, Patrizio Frosini, Nicola Quercioli, *An Algebraic Representation Theorem for
  Linear GENEOs in Machine Learning*, arXiv:2601.03910 (2026) (source licensed under CC BY 4.0).

## Tags

stochastic matrix, rectangular stochastic matrix, permutation matrix, extreme points, convex hull
-/

public section

open Finset Function

namespace Matrix

/-! ### 1. Rectangular row-stochastic matrices -/

section RectRowStochastic

variable {Y X R : Type*} [Fintype X] [Semiring R] [PartialOrder R]

/-- A rectangular matrix `A : Matrix Y X R` is *row-stochastic* if every entry is nonnegative and
every row sums to `1`. -/
@[expose]
def IsRectRowStochastic (A : Matrix Y X R) : Prop :=
  (∀ y x, 0 ≤ A y x) ∧ ∀ y, ∑ x : X, A y x = 1

/-- Entrywise and row-sum characterization of `Matrix.IsRectRowStochastic`. -/
@[simp, grind =]
theorem isRectRowStochastic_iff {A : Matrix Y X R} :
    IsRectRowStochastic A ↔ (∀ y x, 0 ≤ A y x) ∧ ∀ y, ∑ x : X, A y x = 1 :=
  Iff.rfl

/-- Every entry of a rectangular row-stochastic matrix is nonnegative. -/
theorem IsRectRowStochastic.nonneg {A : Matrix Y X R} (hA : IsRectRowStochastic A) (y : Y)
    (x : X) : 0 ≤ A y x :=
  hA.1 y x

/-- Every row of a rectangular row-stochastic matrix sums to `1`. -/
theorem IsRectRowStochastic.rowSum {A : Matrix Y X R} (hA : IsRectRowStochastic A) (y : Y) :
    ∑ x : X, A y x = 1 :=
  hA.2 y

/-- Every rectangular row-stochastic matrix maps the constant-`1` vector to the constant-`1`
vector. -/
theorem IsRectRowStochastic.mulVec_one {A : Matrix Y X R} (hA : IsRectRowStochastic A) :
    A *ᵥ (1 : X → R) = (1 : Y → R) := by
  ext y
  simp [Matrix.mulVec, dotProduct, hA.rowSum y]

/-- Rectangular row-stochasticity is equivalent to entrywise nonnegativity and `A *ᵥ 1 = 1`. -/
theorem isRectRowStochastic_iff_mulVec_one {A : Matrix Y X R} :
    IsRectRowStochastic A ↔ (∀ y x, 0 ≤ A y x) ∧ A *ᵥ (1 : X → R) = (1 : Y → R) := by
  simp [isRectRowStochastic_iff, funext_iff, Matrix.mulVec, dotProduct]

/-- Every entry of a rectangular row-stochastic matrix over an ordered semiring is at most `1`. -/
theorem IsRectRowStochastic.le_one [IsOrderedRing R] {A : Matrix Y X R}
    (hA : IsRectRowStochastic A) (y : Y) (x : X) : A y x ≤ 1 := by
  rw [← hA.rowSum y]
  exact Finset.single_le_sum (fun x' _ ↦ hA.nonneg y x') (Finset.mem_univ x)

/-- The set of rectangular row-stochastic matrices is convex. -/
theorem convex_isRectRowStochastic [IsOrderedRing R] :
    Convex R {A : Matrix Y X R | IsRectRowStochastic A} := by
  intro A hA B hB a b ha hb hab
  refine ⟨fun y x ↦ add_nonneg (mul_nonneg ha (hA.nonneg y x)) (mul_nonneg hb (hB.nonneg y x)),
    fun y ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hA.rowSum y, hB.rowSum y, mul_one, hab]

/-- On a square index type, `IsRectRowStochastic` coincides with `Matrix.rowStochastic`. -/
theorem mem_rowStochastic_iff_isRectRowStochastic [DecidableEq X] [IsOrderedRing R]
    {A : Matrix X X R} :
    A ∈ Matrix.rowStochastic R X ↔ IsRectRowStochastic A := by
  rw [Matrix.mem_rowStochastic_iff_sum, isRectRowStochastic_iff]

end RectRowStochastic

/-! ### 2. Rectangular permutation matrices -/

section RectPermMatrix

variable (R : Type*) {Y X : Type*}

/-- The rectangular (row) permutation matrix `R(h) : Matrix Y X R` associated with a function
`h : Y → X`, having entry `1` at `(y, h y)` and `0` elsewhere. -/
@[expose]
def rectPermMatrix [Zero R] [One R] [DecidableEq X] (h : Y → X) : Matrix Y X R :=
  fun y x ↦ if h y = x then 1 else 0

/-- Definitional expansion of `Matrix.rectPermMatrix`. -/
theorem rectPermMatrix_def [Zero R] [One R] [DecidableEq X] (h : Y → X) :
    rectPermMatrix R h = fun y x ↦ if h y = x then 1 else 0 :=
  rfl

/-- Entrywise formula for `Matrix.rectPermMatrix`. -/
@[simp, grind =]
theorem rectPermMatrix_apply [Zero R] [One R] [DecidableEq X] (h : Y → X) (y : Y) (x : X) :
    rectPermMatrix R h y x = if h y = x then 1 else 0 :=
  rfl

/-- Applying `rectPermMatrix R h` to a column vector `φ : X → R` produces the composition
`φ ∘ h`. -/
@[simp]
theorem rectPermMatrix_mulVec [Semiring R] [Fintype X] [DecidableEq X] (h : Y → X) (φ : X → R) :
    rectPermMatrix R h *ᵥ φ = φ ∘ h := by
  ext y
  simp [Matrix.mulVec, dotProduct, rectPermMatrix_apply]

/-- The rectangular permutation matrix of the identity map is the identity matrix. -/
@[simp]
theorem rectPermMatrix_id [Zero R] [One R] [DecidableEq X] :
    rectPermMatrix R (id : X → X) = (1 : Matrix X X R) := by
  ext x₁ x₂
  simp [rectPermMatrix_apply, Matrix.one_apply]

/-- Contravariant functoriality of `rectPermMatrix`: `R(f₂ ∘ f₁) = R(f₁) * R(f₂)`. -/
theorem rectPermMatrix_comp [Semiring R] {W : Type*} [Fintype W] [DecidableEq W] [DecidableEq X]
    (f₁ : Y → W) (f₂ : W → X) :
    rectPermMatrix R (f₂ ∘ f₁) = rectPermMatrix R f₁ * rectPermMatrix R f₂ := by
  ext y x
  simp only [Matrix.mul_apply, rectPermMatrix_apply, Function.comp_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- For a permutation `σ : Equiv.Perm X`, `rectPermMatrix R σ` coincides with Mathlib's
`σ.permMatrix R`. -/
theorem rectPermMatrix_perm_eq [Zero R] [One R] [DecidableEq X] (σ : Equiv.Perm X) :
    rectPermMatrix R (σ : X → X) = σ.permMatrix R := by
  ext x₁ x₂
  simp [rectPermMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Over a type with `0 ≠ 1`, `h ↦ rectPermMatrix R h` is injective. -/
theorem rectPermMatrix_injective [Zero R] [One R] [NeZero (1 : R)] [DecidableEq X] :
    Function.Injective (rectPermMatrix R : (Y → X) → Matrix Y X R) := by
  intro h₁ h₂ hEq
  ext y
  have hy := congr_fun (congr_fun hEq y) (h₁ y)
  simp only [rectPermMatrix_apply, ↓reduceIte] at hy
  by_contra hne
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.symm))] at hy
  exact one_ne_zero hy

/-- Every rectangular permutation matrix is rectangular row-stochastic. -/
theorem isRectRowStochastic_rectPermMatrix [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype X] [DecidableEq X] (h : Y → X) :
    IsRectRowStochastic (rectPermMatrix R h) := by
  refine ⟨fun y x ↦ ?_, fun y ↦ ?_⟩
  · simp only [rectPermMatrix_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · simp [rectPermMatrix_apply]

/-- A matrix `A : Matrix Y X R` is a *rectangular (row) permutation matrix* if every entry lies in
`{0, 1}` and every row has a unique entry equal to `1`. -/
@[expose]
def IsRectPermMatrix {R : Type*} [Zero R] [One R] (A : Matrix Y X R) : Prop :=
  (∀ y x, A y x = 0 ∨ A y x = 1) ∧ ∀ y, ∃! x, A y x = 1

/-- Entrywise `{0, 1}` and unique-`1`-per-row characterization of `Matrix.IsRectPermMatrix`. -/
@[simp, grind =]
theorem isRectPermMatrix_iff {R : Type*} [Zero R] [One R] {A : Matrix Y X R} :
    IsRectPermMatrix A ↔ (∀ y x, A y x = 0 ∨ A y x = 1) ∧ ∀ y, ∃! x, A y x = 1 :=
  Iff.rfl

/-- Every matrix `rectPermMatrix R h` satisfies `IsRectPermMatrix` when `0 ≠ 1`. -/
theorem isRectPermMatrix_rectPermMatrix [Zero R] [One R] [NeZero (1 : R)] [DecidableEq X]
    (h : Y → X) : IsRectPermMatrix (rectPermMatrix R h) := by
  refine ⟨fun y x ↦ ?_, fun y ↦ ⟨h y, ?_, ?_⟩⟩
  · simp only [rectPermMatrix_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · simp [rectPermMatrix_apply]
  · intro x hx
    simp only [rectPermMatrix_apply] at hx
    split_ifs at hx with hxy
    · exact hxy.symm
    · exact False.elim (zero_ne_one hx)

/-- Over a type with `0 ≠ 1`, a matrix satisfies `IsRectPermMatrix` if and only if it equals
`rectPermMatrix R h` for some `h : Y → X`. -/
theorem isRectPermMatrix_iff_exists_rectPermMatrix [Zero R] [One R] [NeZero (1 : R)] [DecidableEq X]
    {A : Matrix Y X R} :
    IsRectPermMatrix A ↔ ∃ h : Y → X, A = rectPermMatrix R h := by
  constructor
  · rintro ⟨h01, huniq⟩
    refine ⟨fun y ↦ (huniq y).choose, ?_⟩
    ext y x
    have hspec := (huniq y).choose_spec
    simp only [rectPermMatrix_apply]
    split_ifs with hxy
    · rw [← hxy]; exact hspec.1
    · rcases h01 y x with h0 | h1
      · exact h0
      · exact False.elim (hxy (hspec.2 x h1).symm)
  · rintro ⟨h, rfl⟩
    exact isRectPermMatrix_rectPermMatrix R h

/-- The canonical bijection between functions `Y → X` and rectangular permutation matrices in
`Matrix Y X R` (when `0 ≠ 1`). -/
@[expose]
noncomputable def rectPermEquiv [Zero R] [One R] [NeZero (1 : R)] [DecidableEq X] :
    (Y → X) ≃ {A : Matrix Y X R // IsRectPermMatrix A} :=
  Equiv.ofBijective
    (fun h ↦ ⟨rectPermMatrix R h, isRectPermMatrix_rectPermMatrix R h⟩)
    ⟨fun _ _ h ↦ rectPermMatrix_injective R (congrArg Subtype.val h),
      fun ⟨A, hA⟩ ↦ by
        obtain ⟨h, rfl⟩ := (isRectPermMatrix_iff_exists_rectPermMatrix R).mp hA
        exact ⟨h, rfl⟩⟩

/-- Coercing `rectPermEquiv R h` back to `Matrix Y X R` gives `rectPermMatrix R h`. -/
@[simp]
theorem rectPermEquiv_apply [Zero R] [One R] [NeZero (1 : R)] [DecidableEq X] (h : Y → X) :
    (rectPermEquiv R h : Matrix Y X R) = rectPermMatrix R h :=
  rfl

/-- Applying `(rectPermEquiv R).symm` to `rectPermMatrix R h` recovers `h`. -/
@[simp]
theorem rectPermEquiv_symm_apply [Zero R] [One R] [NeZero (1 : R)] [DecidableEq X] (h : Y → X) :
    (rectPermEquiv R).symm ⟨rectPermMatrix R h, isRectPermMatrix_rectPermMatrix R h⟩ = h :=
  (rectPermEquiv R).symm_apply_apply h

end RectPermMatrix

/-! ### 3. Convex decomposition and extreme points -/

section ProdWeight

variable {Y X R : Type*} [Fintype Y] [CommSemiring R]

/-- Product-distribution convex weight `w(h) = ∏ y, A y (h y)` decomposing a rectangular
row-stochastic matrix `A : Matrix Y X R` into rectangular permutation matrices. -/
@[expose]
def rectStochasticProdWeight (A : Matrix Y X R) (h : Y → X) : R :=
  ∏ y : Y, A y (h y)

/-- Definitional expansion of `Matrix.rectStochasticProdWeight`. -/
theorem rectStochasticProdWeight_def (A : Matrix Y X R) (h : Y → X) :
    rectStochasticProdWeight A h = ∏ y : Y, A y (h y) :=
  rfl

/-- Application formula for `Matrix.rectStochasticProdWeight`. -/
@[simp, grind =]
theorem rectStochasticProdWeight_apply (A : Matrix Y X R) (h : Y → X) :
    rectStochasticProdWeight A h = ∏ y : Y, A y (h y) :=
  rfl

end ProdWeight

section ConvexDecomposition

variable {Y X R : Type*} [Fintype X]

/-- Product weights of a rectangular row-stochastic matrix are nonnegative. -/
theorem rectStochasticProdWeight_nonneg [Fintype Y] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix Y X R} (hA : IsRectRowStochastic A) (h : Y → X) :
    0 ≤ rectStochasticProdWeight A h :=
  Finset.prod_nonneg fun y _ ↦ hA.nonneg y (h y)

/-- Product weights of a rectangular row-stochastic matrix sum to `1`. -/
theorem sum_rectStochasticProdWeight [Fintype Y] [CommSemiring R] [PartialOrder R]
    [DecidableEq Y] {A : Matrix Y X R} (hA : IsRectRowStochastic A) :
    ∑ h : Y → X, rectStochasticProdWeight A h = 1 := by
  simp only [rectStochasticProdWeight_apply]
  rw [← Fintype.prod_sum (fun y x ↦ A y x)]
  exact Finset.prod_eq_one fun y _ ↦ hA.rowSum y

/-- Every rectangular row-stochastic matrix `A` equals the weighted sum of `rectPermMatrix R h`
with product weights `rectStochasticProdWeight A h`. -/
theorem sum_rectStochasticProdWeight_smul_rectPermMatrix [Fintype Y] [CommSemiring R]
    [PartialOrder R] [DecidableEq Y] [DecidableEq X] {A : Matrix Y X R}
    (hA : IsRectRowStochastic A) :
    ∑ h : Y → X, rectStochasticProdWeight A h • rectPermMatrix R h = A := by
  ext y₀ x₀
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rectPermMatrix_apply,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  let e : {h : Y → X // h y₀ = x₀} ≃ ({y : Y // y ≠ y₀} → X) :=
    { toFun := fun h y ↦ h.val y.val
      invFun := fun g ↦ ⟨fun y ↦ if hy : y = y₀ then x₀ else g ⟨y, hy⟩, by simp⟩
      left_inv := fun ⟨h, hh⟩ ↦ by
        ext y
        by_cases hy : y = y₀
        · subst hy; simpa using hh.symm
        · simp [hy]
      right_inv := fun g ↦ by
        ext ⟨y, hy⟩
        simp [hy] }
  have hfilter :
      ∑ h ∈ Finset.univ.filter (fun h : Y → X ↦ h y₀ = x₀), rectStochasticProdWeight A h =
        ∑ h : {h : Y → X // h y₀ = x₀}, rectStochasticProdWeight A h.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun h : Y → X ↦ h y₀ = x₀))
      (p := fun h : Y → X ↦ h y₀ = x₀) (fun h ↦ by simp)]
  rw [hfilter]
  rw [Fintype.sum_equiv e _ (fun g ↦ A y₀ x₀ * ∏ y : {y : Y // y ≠ y₀}, A y.val (g y))]
  · rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (y : {y : Y // y ≠ y₀}) (x : X) ↦ A y.val x)]
    have hprod : (∏ y : {y : Y // y ≠ y₀}, ∑ x : X, A y.val x) = 1 :=
      Finset.prod_eq_one fun y _ ↦ hA.rowSum y.val
    rw [hprod, mul_one]
  · intro ⟨h, hh⟩
    simp only [rectStochasticProdWeight_apply, e, Equiv.coe_fn_mk]
    rw [← Finset.mul_prod_erase Finset.univ (fun y ↦ A y (h y)) (Finset.mem_univ y₀), hh]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase y₀) (p := fun y : Y ↦ y ≠ y₀)
      (fun y ↦ by simp) (fun y ↦ A y (h y))

/-- **Cao–McLaren–Plosker representation theorem** (Cao, McLaren, and Plosker, 2022): every
rectangular row-stochastic matrix over an ordered commutative semiring is a convex combination of
rectangular permutation matrices. -/
theorem exists_convex_rectPermMatrix_of_isRectRowStochastic [Fintype Y] [DecidableEq Y]
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R] [DecidableEq X] {A : Matrix Y X R}
    (hA : IsRectRowStochastic A) :
    ∃ w : (Y → X) → R, (∀ h, 0 ≤ w h) ∧ ∑ h, w h = 1 ∧ ∑ h, w h • rectPermMatrix R h = A :=
  ⟨rectStochasticProdWeight A, rectStochasticProdWeight_nonneg hA,
    sum_rectStochasticProdWeight hA, sum_rectStochasticProdWeight_smul_rectPermMatrix hA⟩

/-- Over a linearly ordered field, the set of rectangular row-stochastic matrices coincides with
the convex hull of the rectangular permutation matrices. -/
theorem setOf_isRectRowStochastic_eq_convexHull_rectPermMatrix [Finite Y]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq X] :
    {A : Matrix Y X R | IsRectRowStochastic A} =
      convexHull R {rectPermMatrix R h | h : Y → X} := by
  obtain ⟨_⟩ := nonempty_fintype Y
  have : DecidableEq Y := Classical.decEq Y
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ convex_isRectRowStochastic)
  · intro A hA
    obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ :=
      exists_convex_rectPermMatrix_of_isRectRowStochastic hA
    exact mem_convexHull_of_exists_fintype w (rectPermMatrix R) hw_nonneg hw_sum
      (fun h ↦ ⟨h, rfl⟩) hw_eq
  · rintro _ ⟨h, rfl⟩
    exact isRectRowStochastic_rectPermMatrix R h

/-- Over a linearly ordered field, the extreme points of the rectangular row-stochastic polytope
are precisely the rectangular permutation matrices. -/
theorem extremePoints_isRectRowStochastic [Finite Y] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [DecidableEq X] :
    Set.extremePoints R {A : Matrix Y X R | IsRectRowStochastic A} =
      {rectPermMatrix R h | h : Y → X} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [setOf_isRectRowStochastic_eq_convexHull_rectPermMatrix]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨h, rfl⟩
    refine ⟨isRectRowStochastic_rectPermMatrix R h, fun A₁ hA₁ A₂ hA₂ hmem ↦ ?_⟩
    suffices ∀ y x, A₁ y x = A₂ y x by
      obtain rfl : A₁ = A₂ := Matrix.ext this
      rw [openSegment_same] at hmem
      simp [Set.mem_singleton_iff.mp hmem]
    intro y x
    have hseg : rectPermMatrix R h y x ∈ openSegment R (A₁ y x) (A₂ y x) :=
      image_openSegment R (Matrix.entryLinearMap R R y x).toAffineMap A₁ A₂ ▸ ⟨_, hmem, rfl⟩
    by_contra hne
    have hsub : openSegment R (A₁ y x) (A₂ y x) ⊆ Set.Ioo (0 : R) 1 := by
      rw [openSegment_eq_Ioo' hne]
      exact Set.Ioo_subset_Ioo
        (le_min (hA₁.nonneg y x) (hA₂.nonneg y x))
        (max_le (hA₁.le_one y x) (hA₂.le_one y x))
    have hioo := hsub hseg
    simp only [rectPermMatrix_apply, Set.mem_Ioo] at hioo
    split_ifs at hioo
    · exact lt_irrefl (1 : R) hioo.2
    · exact lt_irrefl (0 : R) hioo.1

end ConvexDecomposition

/-! ### 4. Concrete non-uniqueness witness -/

section NonUniquenessWitness

/-- The $2 \times 3$ real row-stochastic matrix
$\begin{pmatrix} 1/2 & 0 & 1/2 \\ 1/3 & 1/3 & 1/3 \end{pmatrix}$ admitting distinct convex
decompositions into rectangular permutation matrices. -/
@[expose]
noncomputable def rectStochasticNonuniqueMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 0
    | 0, 2 => 1 / 2
    | 1, 0 => 1 / 3
    | 1, 1 => 1 / 3
    | 1, 2 => 1 / 3

/-- `rectStochasticNonuniqueMatrix` is rectangular row-stochastic. -/
theorem rectStochasticNonuniqueMatrix_isRectRowStochastic :
    IsRectRowStochastic rectStochasticNonuniqueMatrix := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [rectStochasticNonuniqueMatrix]
  · fin_cases i <;>
      simp only [Fin.sum_univ_three, rectStochasticNonuniqueMatrix, Matrix.of_apply] <;>
      norm_num

private noncomputable def rectPermWeight₁ (h : Fin 2 → Fin 3) : ℝ :=
  match h 0, h 1 with
  | 0, 0 => 1 / 12
  | 0, 1 => 5 / 24
  | 0, 2 => 5 / 24
  | 2, 0 => 1 / 4
  | 2, 1 => 1 / 8
  | 2, 2 => 1 / 8
  | _, _ => 0

private noncomputable def rectPermWeight₂ (h : Fin 2 → Fin 3) : ℝ :=
  match h 0, h 1 with
  | 0, 0 => 5 / 24
  | 0, 1 => 1 / 12
  | 0, 2 => 5 / 24
  | 2, 0 => 1 / 8
  | 2, 1 => 1 / 4
  | 2, 2 => 1 / 8
  | _, _ => 0

private noncomputable def finTwoThreeEquiv : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 where
  toFun := fun h ↦ (h 0, h 1)
  invFun := fun p i ↦ if i = 0 then p.1 else p.2
  left_inv := fun h ↦ by ext i; fin_cases i <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private lemma sum_finTwoThree {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 3) → α) :
    ∑ h : Fin 2 → Fin 3, f h = ∑ p : Fin 3 × Fin 3, f (finTwoThreeEquiv.symm p) :=
  Fintype.sum_equiv finTwoThreeEquiv f (fun p ↦ f (finTwoThreeEquiv.symm p)) (fun h ↦ by simp)

private lemma nonneg_of_finThree_pair {g : Fin 3 → Fin 3 → ℝ} (hg : ∀ a b : Fin 3, 0 ≤ g a b)
    (h : Fin 2 → Fin 3) : 0 ≤ g (h 0) (h 1) :=
  hg (h 0) (h 1)

/-- The convex decomposition of a rectangular row-stochastic matrix into rectangular permutation
matrices is not unique in general: `rectStochasticNonuniqueMatrix` admits two distinct convex
weightings `w₁ ≠ w₂`. -/
theorem exists_distinct_rectPermMatrix_convex_comb :
    ∃ w₁ w₂ : (Fin 2 → Fin 3) → ℝ,
      w₁ ≠ w₂ ∧
      (∀ h, 0 ≤ w₁ h) ∧ ∑ h, w₁ h = 1 ∧
      ∑ h, w₁ h • rectPermMatrix ℝ h = rectStochasticNonuniqueMatrix ∧
      (∀ h, 0 ≤ w₂ h) ∧ ∑ h, w₂ h = 1 ∧
      ∑ h, w₂ h • rectPermMatrix ℝ h = rectStochasticNonuniqueMatrix := by
  refine ⟨rectPermWeight₁, rectPermWeight₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq
    have h0 := congr_fun hEq (fun _ ↦ 0)
    norm_num [rectPermWeight₁, rectPermWeight₂] at h0
  · exact nonneg_of_finThree_pair (g := fun a b ↦ rectPermWeight₁ (fun i ↦ if i = 0 then a else b))
      fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [rectPermWeight₁]
  · rw [sum_finTwoThree]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, finTwoThreeEquiv,
      Equiv.coe_fn_symm_mk, rectPermWeight₁, ↓reduceIte, one_ne_zero]
    norm_num
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_finTwoThree]
    fin_cases i <;> fin_cases j <;>
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, finTwoThreeEquiv,
        Equiv.coe_fn_symm_mk, rectPermWeight₁, rectPermMatrix_apply,
        rectStochasticNonuniqueMatrix, Matrix.of_apply, ↓reduceIte, one_ne_zero] <;>
      norm_num
  · exact nonneg_of_finThree_pair (g := fun a b ↦ rectPermWeight₂ (fun i ↦ if i = 0 then a else b))
      fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [rectPermWeight₂]
  · rw [sum_finTwoThree]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, finTwoThreeEquiv,
      Equiv.coe_fn_symm_mk, rectPermWeight₂, ↓reduceIte, one_ne_zero]
    norm_num
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_finTwoThree]
    fin_cases i <;> fin_cases j <;>
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, finTwoThreeEquiv,
        Equiv.coe_fn_symm_mk, rectPermWeight₂, rectPermMatrix_apply,
        rectStochasticNonuniqueMatrix, Matrix.of_apply, ↓reduceIte, one_ne_zero] <;>
      norm_num

end NonUniquenessWitness

end Matrix
