/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maslov Dequantization, Tropical Corner Loci, Matrix Units, and Tropical Stone–Weierstrass

This module develops foundational results in max-plus tropical algebra, Maslov dequantization,
tropical hypersurface corner loci, invertible tropical matrices, and uniform approximation by
tropical rational functions (differences of tropical polynomials), proved unconditionally under
standard Lean axioms:

1. **Max-plus tropical semiring and invertible matrices**:
   `MaxTropical (WithBot R)` carries a commutative semiring structure (scoped to
   `PaperLib.Tropical`) without non-trivial additive inverses, and an `n × n` matrix over
   `MaxTropical (WithBot R)` is a unit if and only if it is a tropical monomial (generalized
   permutation) matrix (`PaperLib.Tropical.isUnit_matrix_maxTropical_iff`). In particular, when
   `n` is nontrivial, no matrix with exclusively finite entries is tropically invertible.
2. **Maslov dequantization semiring and tropical limit**:
   For every real parameter `h > 1`, `PaperLib.Tropical.MaslovSemiring h hh` equips `WithBot ℝ`
   with dequantized addition `a ⊕_h b = log_h (h^a + h^b)` and tropical multiplication `a + b`,
   admitting a canonical semiring isomorphism `PaperLib.Tropical.maslovRingEquiv : ℝ≥0 ≃+*
   MaslovSemiring h hh`. As `h → +∞`, `Real.logb h (∑ i ∈ s, h ^ (w i))` converges to the finite
   supremum `s.sup' hs w` (`PaperLib.Tropical.tendsto_logb_sum_rpow_atTop`).
3. **Logarithmic coordinate charts and base-derivative asymptotics**:
   For `h > 1`, `PaperLib.Tropical.logBaseHomeomorph` gives a homeomorphism from the positive
   orthant `{x : ι → ℝ | ∀ i, 0 < x i}` onto `ι → ℝ`. For fixed `x : ℝ`, both
   `deriv (fun b ↦ Real.logb b x) h` and `Real.logb h x` converge to `0` as `h → +∞`.
4. **Multivariate tropical polynomials, corner loci, and tropical Stone–Weierstrass**:
   Evaluation of a tropical polynomial `PaperLib.Tropical.evalTropicalPoly` agrees with semiring
   evaluation in `MaxTropical (WithBot ℝ)` (`PaperLib.Tropical.trop_evalTropicalPoly_eq_sum`),
   its corner locus `PaperLib.Tropical.tropicalCornerLocus` coincides with the complement of its
   local affine-linearity locus
   (`PaperLib.Tropical.mem_tropicalCornerLocus_iff_not_isLocallyAffineLinearAt`), and differences
   of finite-coefficient real tropical polynomials are uniformly dense on every compact subset of
   `ι → ℝ` (`PaperLib.Tropical.exists_realTropicalPoly_sub_approx_on_compact`).

## Main definitions

* `PaperLib.Tropical.IsTropicalMonomialMatrix`: predicate that a square matrix over
  `MaxTropical (WithBot R)` has at most one finite entry per row and column, given by a permutation
  and finite weights.
* `PaperLib.Tropical.maslovExp`, `PaperLib.Tropical.maslovLog`, `PaperLib.Tropical.maslovAdd`:
  Maslov exponential, base-`h` logarithm, and dequantized addition on `WithBot ℝ`.
* `PaperLib.Tropical.MaslovSemiring`, `PaperLib.Tropical.maslovRingEquiv`: the Maslov dequantized
  semiring for `1 < h` and its semiring isomorphism with `ℝ≥0`.
* `PaperLib.Tropical.posOrthant`, `PaperLib.Tropical.logBaseHomeomorph`: the open positive orthant
  in `ι → ℝ` and its base-`h` logarithmic homeomorphism onto `ι → ℝ`.
* `PaperLib.Tropical.evalTropicalPoly`, `PaperLib.Tropical.IsLocallyAffineLinearAt`,
  `PaperLib.Tropical.tropicalCornerLocus`, `PaperLib.Tropical.evalRealTropicalPoly`: multivariate
  tropical polynomial evaluation and corner locus.

## Main results

* `PaperLib.Tropical.not_exists_add_eq_zero_maxTropical`
* `PaperLib.Tropical.isUnit_matrix_maxTropical_iff`,
  `PaperLib.Tropical.not_isUnit_matrix_maxTropical_of_forall_ne_zero`
* `PaperLib.Tropical.tendsto_logb_sum_rpow_atTop`,
  `PaperLib.Tropical.max_le_logb_add_rpow`,
  `PaperLib.Tropical.logb_add_rpow_le_max_add`,
  `PaperLib.Tropical.tendsto_logb_add_rpow_atTop`
* `PaperLib.Tropical.hasDerivAt_logb_base`,
  `PaperLib.Tropical.tendsto_deriv_logb_base_atTop`,
  `PaperLib.Tropical.tendsto_logb_base_atTop`
* `PaperLib.Tropical.trop_evalTropicalPoly_eq_sum`,
  `PaperLib.Tropical.mem_tropicalCornerLocus_iff_not_isLocallyAffineLinearAt`,
  `PaperLib.Tropical.exists_realTropicalPoly_sub_approx_on_compact`

## References

* [O. Viro, *Dequantization of real algebraic geometry on logarithmic paper*][viro2001] (2001),
  Progress in Mathematics, vol. 201, Birkhäuser, pp. 135–146, doi:10.1007/978-3-0348-8268-2_8.
* [I. Itenberg, G. Mikhalkin, E. Shustin, *Tropical Algebraic Geometry*][ims2009] (2009),
  Oberwolfach Seminars, vol. 35, 2nd ed., Birkhäuser, doi:10.1007/978-3-0346-0048-4.
* [D. Maclagan, B. Sturmfels, *Introduction to Tropical Geometry*][maclagan2015] (2015),
  Graduate Studies in Mathematics, vol. 161, American Mathematical Society, ISBN 978-0-8218-5198-2.
* [P. Butkovič, *Max-linear Systems: Theory and Algorithms*][butkovic2010] (2010),
  Springer Monographs in Mathematics, Springer-Verlag, doi:10.1007/978-1-84996-299-5.
* Özgür Ceyhan, *Algorithmic Complexities in Backpropagation and Tropical Neural Networks*,
  arXiv:2101.00717 (2021) (source licensed under CC BY 4.0).

## Tags

tropical semiring, Maslov dequantization, corner locus, tropical matrix, Stone-Weierstrass
-/

public section

namespace PaperLib

namespace Tropical

open Filter Set
open scoped Topology NNReal

/-! ### Scoped `MaxTropical (WithBot R)` semiring and invertible matrices -/

section TropicalMatrices

/-- `MaxTropical (WithBot R)` forms a commutative semiring with tropical addition `max`
(additive zero `⊥`) and tropical multiplication `+` (multiplicative unit `0`). -/
scoped instance instCommSemiringMaxTropicalWithBot {R : Type*}
    [LinearOrder R] [AddCommMonoid R] [AddLeftMono R] [AddRightMono R] :
    CommSemiring (MaxTropical (WithBot R)) where
  zero_mul _ := MaxTropical.untrop_injective (by simp)
  mul_zero _ := MaxTropical.untrop_injective (by simp)

/-- `MaxTropical (WithBot R)` has no zero divisors when `R` is an additive commutative monoid. -/
scoped instance instNoZeroDivisorsMaxTropicalWithBot {R : Type*}
    [AddCommMonoid R] : NoZeroDivisors (MaxTropical (WithBot R)) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    simpa [← MaxTropical.untrop_inj_iff, WithBot.add_eq_bot] using h

/-- No nonzero element of `MaxTropical (WithBot R)` admits an additive inverse: tropical
subtraction is impossible on `WithBot R` outside `⊥`. -/
theorem not_exists_add_eq_zero_maxTropical {R : Type*} [LinearOrder R]
    {x : MaxTropical (WithBot R)} (hx : x ≠ 0) :
    ¬ ∃ y : MaxTropical (WithBot R), x + y = 0 := by
  rintro ⟨y, hxy⟩
  exact hx (MaxTropical.add_eq_zero_iff.mp hxy).1

/-- A square matrix over `MaxTropical (WithBot R)` is a tropical monomial (generalized
permutation) matrix if there exist a permutation `σ` and finite weights `w` such that the `(i, j)`
entry equals `trop (w i)` when `j = σ i` and `0` (`⊥`) otherwise. -/
def IsTropicalMonomialMatrix {n R : Type*} [DecidableEq n]
    (A : Matrix n n (MaxTropical (WithBot R))) : Prop :=
  ∃ (σ : Equiv.Perm n) (w : n → R),
    ∀ i j, A i j = if j = σ i then MaxTropical.trop (w i : WithBot R) else 0

private lemma finset_sum_eq_zero_iff_maxTropical {ι R : Type*} [LinearOrder R]
    {s : Finset ι} {f : ι → MaxTropical (WithBot R)} :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, MaxTropical.add_eq_zero_iff, ih, Finset.forall_mem_insert]

/-- Over `MaxTropical (WithBot R)` for a linearly ordered additive commutative group `R`, a square
matrix is invertible (a unit in the matrix semiring) if and only if it is a tropical monomial
matrix. -/
theorem isUnit_matrix_maxTropical_iff {n R : Type*} [Fintype n] [DecidableEq n]
    [LinearOrder R] [AddCommGroup R] [AddLeftMono R] [AddRightMono R]
    {A : Matrix n n (MaxTropical (WithBot R))} :
    IsUnit A ↔ IsTropicalMonomialMatrix A := by
  constructor
  · rintro ⟨⟨A, B, hAB, hBA⟩, rfl⟩
    have hdiag : ∀ i : n, ∃ j : n, A i j ≠ 0 ∧ B j i ≠ 0 := by
      intro i
      have hii : (A * B) i i ≠ 0 := by
        rw [hAB]
        simp
      rw [Matrix.mul_apply] at hii
      by_contra! hzero
      apply hii
      rw [finset_sum_eq_zero_iff_maxTropical]
      intro j _
      by_cases hAj : A i j = 0
      · simp [hAj]
      · simp [hzero j hAj]
    choose φ hAφ hBφ using hdiag
    have hoff : ∀ i k : n, i ≠ k → A i (φ k) = 0 := by
      intro i k hik
      have hik0 : (A * B) i k = 0 := by
        rw [hAB]
        simp [hik]
      rw [Matrix.mul_apply, finset_sum_eq_zero_iff_maxTropical] at hik0
      have hmul := hik0 (φ k) (Finset.mem_univ _)
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with hA0 | hB0
      · exact hA0
      · exact absurd hB0 (hBφ k)
    have hφ_inj : Function.Injective φ := by
      intro i k hik
      by_contra hne
      have h0 := hoff i k hne
      rw [← hik] at h0
      exact hAφ i h0
    let σ : Equiv.Perm n := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
    have hAσ : ∀ i : n, ∃ r : R, A i (σ i) = MaxTropical.trop (r : WithBot R) := by
      intro i
      have hne : MaxTropical.untrop (A i (σ i)) ≠ ⊥ := by
        intro hbot
        apply hAφ i
        exact MaxTropical.untrop_injective hbot
      rcases WithBot.ne_bot_iff_exists.mp hne with ⟨r, hr⟩
      exact ⟨r, MaxTropical.untrop_injective hr.symm⟩
    choose w hw using hAσ
    refine ⟨σ, w, fun i j ↦ ?_⟩
    by_cases hj : j = σ i
    · subst hj
      simp [hw i]
    · simp only [hj, ↓reduceIte]
      have hk : i ≠ σ.symm j := by
        intro hEq
        apply hj
        rw [hEq, Equiv.apply_symm_apply]
      have hφσ : φ (σ.symm j) = j := by
        change σ (σ.symm j) = j
        exact Equiv.apply_symm_apply σ j
      rw [← hφσ]
      exact hoff i (σ.symm j) hk
  · rintro ⟨σ, w, hA⟩
    let B : Matrix n n (MaxTropical (WithBot R)) := fun i j ↦
      if j = σ.symm i then MaxTropical.trop ((-w (σ.symm i) : R) : WithBot R) else 0
    refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
    · ext i k
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · simp only [hA i (σ i), ↓reduceIte, B, Equiv.symm_apply_apply]
        by_cases hik : k = i
        · subst hik
          apply MaxTropical.untrop_injective
          simp [← WithBot.coe_add]
        · have hne : i ≠ k := fun h ↦ hik h.symm
          simp [hik, hne]
      · intro j _ hj
        simp [hA i j, hj]
      · intro hmem
        exact absurd (Finset.mem_univ (σ i)) hmem
    · ext i k
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
      · simp only [B, ↓reduceIte, hA (σ.symm i) k, Equiv.apply_symm_apply]
        by_cases hik : k = i
        · subst hik
          apply MaxTropical.untrop_injective
          simp [← WithBot.coe_add]
        · have hne : i ≠ k := fun h ↦ hik h.symm
          simp [hik, hne]
      · intro j _ hj
        simp [B, hj]
      · intro hmem
        exact absurd (Finset.mem_univ (σ.symm i)) hmem

/-- When the index type `n` has at least two distinct elements, no `n × n` matrix over
`MaxTropical (WithBot R)` whose entries are all nonzero (finite) is invertible. -/
theorem not_isUnit_matrix_maxTropical_of_forall_ne_zero {n R : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] [LinearOrder R] [AddCommGroup R] [AddLeftMono R] [AddRightMono R]
    {A : Matrix n n (MaxTropical (WithBot R))} (hA : ∀ i j, A i j ≠ 0) :
    ¬ IsUnit A := by
  rw [isUnit_matrix_maxTropical_iff]
  rintro ⟨σ, w, hmono⟩
  obtain ⟨j₁, j₂, hj⟩ := exists_pair_ne n
  by_cases h₁ : j₁ = σ j₁
  · have h₂ : j₂ ≠ σ j₁ := fun hEq ↦ hj (h₁.trans hEq.symm)
    have hzero : A j₁ j₂ = 0 := by
      simp [hmono j₁ j₂, h₂]
    exact hA j₁ j₂ hzero
  · have hzero : A j₁ j₁ = 0 := by
      simp [hmono j₁ j₁, h₁]
    exact hA j₁ j₁ hzero

end TropicalMatrices

/-! ### Maslov dequantization semiring and tropical limit -/

section MaslovDequantization

/-- Base-`h` exponential map from `WithBot ℝ` to `ℝ`, sending `⊥` (`-∞`) to `0` and `(a : ℝ)` to
`h ^ a`. -/
noncomputable def maslovExp (h : ℝ) : WithBot ℝ → ℝ
  | ⊥ => 0
  | (a : ℝ) => h ^ a

@[simp]
theorem maslovExp_bot (h : ℝ) : maslovExp h ⊥ = 0 := by
  rfl

@[simp]
theorem maslovExp_coe (h a : ℝ) : maslovExp h (a : WithBot ℝ) = h ^ a := by
  rfl

theorem maslovExp_nonneg {h : ℝ} (hh : 0 ≤ h) (a : WithBot ℝ) : 0 ≤ maslovExp h a := by
  cases a with
  | bot => simp
  | coe r => exact Real.rpow_nonneg hh r

/-- Base-`h` Maslov logarithm from `ℝ` to `WithBot ℝ`, sending nonpositive numbers to `⊥` (`-∞`)
and positive numbers `y > 0` to `↑(Real.logb h y)`. -/
noncomputable def maslovLog (h y : ℝ) : WithBot ℝ :=
  if y ≤ 0 then ⊥ else (Real.logb h y : WithBot ℝ)

@[simp]
theorem maslovLog_of_nonpos {h y : ℝ} (hy : y ≤ 0) : maslovLog h y = ⊥ := by
  simp [maslovLog, hy]

theorem maslovLog_of_pos {h y : ℝ} (hy : 0 < y) :
    maslovLog h y = (Real.logb h y : WithBot ℝ) := by
  simp [maslovLog, not_le.mpr hy]

/-- Maslov dequantized addition `a ⊕_h b = log_h (h^a + h^b)` on `WithBot ℝ`. -/
noncomputable def maslovAdd (h : ℝ) (a b : WithBot ℝ) : WithBot ℝ :=
  maslovLog h (maslovExp h a + maslovExp h b)

theorem maslovAdd_coe_coe {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    maslovAdd h (a : WithBot ℝ) (b : WithBot ℝ) =
      (Real.logb h (h ^ a + h ^ b) : WithBot ℝ) := by
  have hpos : 0 < h ^ a + h ^ b := add_pos (Real.rpow_pos_of_pos hh a) (Real.rpow_pos_of_pos hh b)
  simp [maslovAdd, maslovLog_of_pos hpos]

/-- Carrier of the Maslov dequantized semiring `S_h = (ℝ ∪ {-∞}, ⊕_h, ⊗_h)` for `1 < h`. -/
@[ext]
structure MaslovSemiring (h : ℝ) (hh : 1 < h) where
  /-- Underlying element of `WithBot ℝ = ℝ ∪ {-∞}`. -/
  ofWithBot ::
  /-- Projection to `WithBot ℝ = ℝ ∪ {-∞}`. -/
  toWithBot : WithBot ℝ

/-- Quantization map `MaslovSemiring h hh → ℝ≥0` sending `⊥` to `0` and `a : ℝ` to `h ^ a`. -/
noncomputable def maslovQuantize (h : ℝ) (hh : 1 < h) (x : MaslovSemiring h hh) : ℝ≥0 :=
  ⟨maslovExp h x.toWithBot, maslovExp_nonneg (zero_le_one.trans hh.le) x.toWithBot⟩

/-- Dequantization map `D_h : ℝ≥0 → MaslovSemiring h hh` sending `0` to `⊥` and `y > 0` to
`log_h y`. -/
noncomputable def maslovDequantize (h : ℝ) (hh : 1 < h) (y : ℝ≥0) : MaslovSemiring h hh :=
  ⟨maslovLog h (y : ℝ)⟩

theorem maslovQuantize_maslovDequantize {h : ℝ} (hh : 1 < h) (y : ℝ≥0) :
    maslovQuantize h hh (maslovDequantize h hh y) = y := by
  apply Nonneg.ext
  change maslovExp h (maslovLog h (y : ℝ)) = (y : ℝ)
  by_cases hy : (y : ℝ) ≤ 0
  · have hy0 : (y : ℝ) = 0 := le_antisymm hy y.val_nonneg
    rw [maslovLog_of_nonpos hy, maslovExp_bot, hy0]
  · push Not at hy
    rw [maslovLog_of_pos hy, maslovExp_coe,
      Real.rpow_logb (zero_lt_one.trans hh) hh.ne' hy]

theorem maslovDequantize_maslovQuantize {h : ℝ} (hh : 1 < h) (x : MaslovSemiring h hh) :
    maslovDequantize h hh (maslovQuantize h hh x) = x := by
  ext
  change maslovLog h (maslovExp h x.toWithBot) = x.toWithBot
  cases hx : x.toWithBot with
  | bot =>
    rw [maslovExp_bot, maslovLog_of_nonpos le_rfl]
  | coe r =>
    have hpos : 0 < h ^ r := Real.rpow_pos_of_pos (zero_lt_one.trans hh) r
    rw [maslovExp_coe, maslovLog_of_pos hpos,
      Real.logb_rpow (zero_lt_one.trans hh) hh.ne']

/-- Canonical bijection between `MaslovSemiring h hh` and `ℝ≥0`. -/
noncomputable def maslovEquiv (h : ℝ) (hh : 1 < h) : MaslovSemiring h hh ≃ ℝ≥0 where
  toFun := maslovQuantize h hh
  invFun := maslovDequantize h hh
  left_inv := maslovDequantize_maslovQuantize hh
  right_inv := maslovQuantize_maslovDequantize hh

noncomputable instance instZeroMaslovSemiring (h : ℝ) (hh : 1 < h) :
    Zero (MaslovSemiring h hh) := ⟨⟨⊥⟩⟩

noncomputable instance instOneMaslovSemiring (h : ℝ) (hh : 1 < h) :
    One (MaslovSemiring h hh) := ⟨⟨(0 : ℝ)⟩⟩

noncomputable instance instAddMaslovSemiring (h : ℝ) (hh : 1 < h) :
    Add (MaslovSemiring h hh) := ⟨fun a b ↦ ⟨maslovAdd h a.toWithBot b.toWithBot⟩⟩

noncomputable instance instMulMaslovSemiring (h : ℝ) (hh : 1 < h) :
    Mul (MaslovSemiring h hh) := ⟨fun a b ↦ ⟨a.toWithBot + b.toWithBot⟩⟩

@[simp]
theorem MaslovSemiring.toWithBot_zero (h : ℝ) (hh : 1 < h) :
    (0 : MaslovSemiring h hh).toWithBot = ⊥ := by
  rfl

@[simp]
theorem MaslovSemiring.toWithBot_one (h : ℝ) (hh : 1 < h) :
    (1 : MaslovSemiring h hh).toWithBot = (0 : ℝ) := by
  rfl

@[simp]
theorem MaslovSemiring.toWithBot_add (h : ℝ) (hh : 1 < h) (a b : MaslovSemiring h hh) :
    (a + b).toWithBot = maslovAdd h a.toWithBot b.toWithBot := by
  rfl

@[simp]
theorem MaslovSemiring.toWithBot_mul (h : ℝ) (hh : 1 < h) (a b : MaslovSemiring h hh) :
    (a * b).toWithBot = a.toWithBot + b.toWithBot := by
  rfl

private lemma maslovQuantize_zero {h : ℝ} (hh : 1 < h) :
    maslovQuantize h hh 0 = 0 := by
  apply Nonneg.ext
  change maslovExp h (0 : MaslovSemiring h hh).toWithBot = 0
  rw [MaslovSemiring.toWithBot_zero, maslovExp_bot]

private lemma maslovQuantize_one {h : ℝ} (hh : 1 < h) :
    maslovQuantize h hh 1 = 1 := by
  apply Nonneg.ext
  change maslovExp h (1 : MaslovSemiring h hh).toWithBot = 1
  rw [MaslovSemiring.toWithBot_one, maslovExp_coe, Real.rpow_zero]

private lemma maslovQuantize_add {h : ℝ} (hh : 1 < h) (a b : MaslovSemiring h hh) :
    maslovQuantize h hh (a + b) = maslovQuantize h hh a + maslovQuantize h hh b := by
  have h1 : maslovDequantize h hh (maslovQuantize h hh a + maslovQuantize h hh b) = a + b := by
    ext
    rfl
  rw [← h1, maslovQuantize_maslovDequantize]

private lemma maslovQuantize_mul {h : ℝ} (hh : 1 < h) (a b : MaslovSemiring h hh) :
    maslovQuantize h hh (a * b) = maslovQuantize h hh a * maslovQuantize h hh b := by
  apply Nonneg.ext
  change maslovExp h (a.toWithBot + b.toWithBot) =
    maslovExp h a.toWithBot * maslovExp h b.toWithBot
  cases ha : a.toWithBot with
  | bot => simp
  | coe r =>
    cases hb : b.toWithBot with
    | bot => simp
    | coe s =>
      rw [← WithBot.coe_add, maslovExp_coe, maslovExp_coe, maslovExp_coe,
        Real.rpow_add (zero_lt_one.trans hh)]

noncomputable instance instCommSemiringMaslovSemiring (h : ℝ) (hh : 1 < h) :
    CommSemiring (MaslovSemiring h hh) where
  add_assoc a b c := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (a + b + c) = maslovQuantize h hh (a + (b + c))
    simp only [maslovQuantize_add, add_assoc]
  zero_add a := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (0 + a) = maslovQuantize h hh a
    simp only [maslovQuantize_add, maslovQuantize_zero, zero_add]
  add_zero a := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (a + 0) = maslovQuantize h hh a
    simp only [maslovQuantize_add, maslovQuantize_zero, add_zero]
  nsmul := nsmulRec
  add_comm a b := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (a + b) = maslovQuantize h hh (b + a)
    simp only [maslovQuantize_add, add_comm]
  mul_assoc a b c := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (a * b * c) = maslovQuantize h hh (a * (b * c))
    simp only [maslovQuantize_mul, mul_assoc]
  one_mul a := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (1 * a) = maslovQuantize h hh a
    simp only [maslovQuantize_mul, maslovQuantize_one, one_mul]
  mul_one a := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (a * 1) = maslovQuantize h hh a
    simp only [maslovQuantize_mul, maslovQuantize_one, mul_one]
  npow := npowRec
  zero_mul a := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (0 * a) = maslovQuantize h hh 0
    simp only [maslovQuantize_mul, maslovQuantize_zero, zero_mul]
  mul_zero a := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (a * 0) = maslovQuantize h hh 0
    simp only [maslovQuantize_mul, maslovQuantize_zero, mul_zero]
  left_distrib a b c := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (a * (b + c)) = maslovQuantize h hh (a * b + a * c)
    simp only [maslovQuantize_mul, maslovQuantize_add, mul_add]
  right_distrib a b c := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh ((a + b) * c) = maslovQuantize h hh (a * c + b * c)
    simp only [maslovQuantize_mul, maslovQuantize_add, add_mul]
  mul_comm a b := by
    apply (maslovEquiv h hh).injective
    change maslovQuantize h hh (a * b) = maslovQuantize h hh (b * a)
    simp only [maslovQuantize_mul, mul_comm]

/-- Maslov dequantization semiring isomorphism `D_h : ℝ≥0 ≃+* MaslovSemiring h hh` for `1 < h`,
transporting classical `(+, ×)` on `ℝ≥0` to `(⊕_h, ⊗_h)` on `ℝ ∪ {-∞}`. -/
noncomputable def maslovRingEquiv (h : ℝ) (hh : 1 < h) :
    ℝ≥0 ≃+* MaslovSemiring h hh :=
  RingEquiv.symm
    { maslovEquiv h hh with
      map_mul' := by exact maslovQuantize_mul hh
      map_add' := by exact maslovQuantize_add hh }

@[simp]
theorem maslovRingEquiv_apply (h : ℝ) (hh : 1 < h) (y : ℝ≥0) :
    maslovRingEquiv h hh y = maslovDequantize h hh y := by
  rfl

@[simp]
theorem maslovRingEquiv_symm_apply (h : ℝ) (hh : 1 < h) (x : MaslovSemiring h hh) :
    (maslovRingEquiv h hh).symm x = maslovQuantize h hh x := by
  rfl

/-- For `1 < h` and any nonempty finite family of real exponents `w : ι → ℝ`, the dequantized
sum `log_h (∑ i ∈ s, h ^ (w i))` is bounded below by `s.sup' hs w`. -/
theorem sup'_le_logb_sum_rpow {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {h : ℝ} (hh : 1 < h) (w : ι → ℝ) :
    s.sup' hs w ≤ Real.logb h (∑ i ∈ s, h ^ w i) := by
  have hh0 : 0 < h := zero_lt_one.trans hh
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs w
  have hsum_pos : 0 < ∑ i ∈ s, h ^ w i :=
    Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos hh0 (w i)) hs
  rw [Real.le_logb_iff_rpow_le hh hsum_pos, hmax]
  exact Finset.single_le_sum (fun i _ ↦ (Real.rpow_pos_of_pos hh0 (w i)).le) hi₀

/-- For `1 < h` and any nonempty finite family of real exponents `w : ι → ℝ`, the dequantized
sum `log_h (∑ i ∈ s, h ^ (w i))` is at most `s.sup' hs w + log_h |s|`. -/
theorem logb_sum_rpow_le_sup'_add {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {h : ℝ} (hh : 1 < h) (w : ι → ℝ) :
    Real.logb h (∑ i ∈ s, h ^ w i) ≤ s.sup' hs w + Real.logb h s.card := by
  have hh0 : 0 < h := zero_lt_one.trans hh
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsum_pos : 0 < ∑ i ∈ s, h ^ w i :=
    Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos hh0 (w i)) hs
  have hsum_le : ∑ i ∈ s, h ^ w i ≤ (s.card : ℝ) * h ^ s.sup' hs w := by
    calc
      ∑ i ∈ s, h ^ w i ≤ ∑ _i ∈ s, h ^ s.sup' hs w := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact Real.rpow_le_rpow_of_exponent_le hh.le (Finset.le_sup' w hi)
      _ = (s.card : ℝ) * h ^ s.sup' hs w := by simp
  calc
    Real.logb h (∑ i ∈ s, h ^ w i)
        ≤ Real.logb h ((s.card : ℝ) * h ^ s.sup' hs w) :=
      Real.logb_le_logb_of_le hh hsum_pos hsum_le
    _ = Real.logb h s.card + Real.logb h (h ^ s.sup' hs w) :=
      Real.logb_mul hcard_pos.ne' (Real.rpow_pos_of_pos hh0 _).ne'
    _ = s.sup' hs w + Real.logb h s.card := by
      rw [Real.logb_rpow hh0 hh.ne', add_comm]

/-- Lower Maslov sandwich bound for two real numbers: `max a b ≤ log_h (h^a + h^b)` for `1 < h`. -/
theorem max_le_logb_add_rpow {h : ℝ} (hh : 1 < h) (a b : ℝ) :
    max a b ≤ Real.logb h (h ^ a + h ^ b) := by
  have hh0 : 0 < h := zero_lt_one.trans hh
  have hpos : 0 < h ^ a + h ^ b := add_pos (Real.rpow_pos_of_pos hh0 a) (Real.rpow_pos_of_pos hh0 b)
  rw [Real.le_logb_iff_rpow_le hh hpos]
  rcases max_cases a b with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
  · linarith [Real.rpow_pos_of_pos hh0 b]
  · linarith [Real.rpow_pos_of_pos hh0 a]

/-- Upper Maslov sandwich bound for two real numbers:
`log_h (h^a + h^b) ≤ max a b + log_h 2` for `1 < h`. -/
theorem logb_add_rpow_le_max_add {h : ℝ} (hh : 1 < h) (a b : ℝ) :
    Real.logb h (h ^ a + h ^ b) ≤ max a b + Real.logb h 2 := by
  have hh0 : 0 < h := zero_lt_one.trans hh
  have hpos : 0 < h ^ a + h ^ b := add_pos (Real.rpow_pos_of_pos hh0 a) (Real.rpow_pos_of_pos hh0 b)
  have hle : h ^ a + h ^ b ≤ 2 * h ^ max a b := by
    have ha : h ^ a ≤ h ^ max a b := Real.rpow_le_rpow_of_exponent_le hh.le (le_max_left a b)
    have hb : h ^ b ≤ h ^ max a b := Real.rpow_le_rpow_of_exponent_le hh.le (le_max_right a b)
    linarith
  calc
    Real.logb h (h ^ a + h ^ b) ≤ Real.logb h (2 * h ^ max a b) :=
      Real.logb_le_logb_of_le hh hpos hle
    _ = Real.logb h 2 + Real.logb h (h ^ max a b) :=
      Real.logb_mul two_ne_zero (Real.rpow_pos_of_pos hh0 _).ne'
    _ = max a b + Real.logb h 2 := by
      rw [Real.logb_rpow hh0 hh.ne', add_comm]

/-- For fixed `x : ℝ`, `Real.logb h x → 0` as the base `h → +∞`. -/
theorem tendsto_logb_base_atTop (x : ℝ) :
    Tendsto (fun h : ℝ ↦ Real.logb h x) atTop (𝓝 0) := by
  have hinv : Tendsto (fun h : ℝ ↦ (Real.log h)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  simpa [Real.logb, div_eq_mul_inv] using tendsto_const_nhds.mul hinv

/-- Finite-sum Maslov dequantization limit: for any nonempty finite family `w : ι → ℝ`,
`Real.logb h (∑ i ∈ s, h ^ (w i))` converges to `s.sup' hs w` as `h → +∞`. -/
theorem tendsto_logb_sum_rpow_atTop {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (w : ι → ℝ) :
    Tendsto (fun h : ℝ ↦ Real.logb h (∑ i ∈ s, h ^ w i)) atTop (𝓝 (s.sup' hs w)) := by
  have hlow : ∀ᶠ h : ℝ in atTop, s.sup' hs w ≤ Real.logb h (∑ i ∈ s, h ^ w i) :=
    (eventually_gt_atTop (1 : ℝ)).mono fun h hh ↦ sup'_le_logb_sum_rpow hs hh w
  have hhigh : ∀ᶠ h : ℝ in atTop,
      Real.logb h (∑ i ∈ s, h ^ w i) ≤ s.sup' hs w + Real.logb h s.card :=
    (eventually_gt_atTop (1 : ℝ)).mono fun h hh ↦ logb_sum_rpow_le_sup'_add hs hh w
  have hupper : Tendsto (fun h : ℝ ↦ s.sup' hs w + Real.logb h s.card) atTop
      (𝓝 (s.sup' hs w)) := by
    simpa using tendsto_const_nhds.add (tendsto_logb_base_atTop (s.card : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlow hhigh

/-- Binary Maslov dequantization limit: `Real.logb h (h ^ a + h ^ b) → max a b` as `h → +∞`. -/
theorem tendsto_logb_add_rpow_atTop (a b : ℝ) :
    Tendsto (fun h : ℝ ↦ Real.logb h (h ^ a + h ^ b)) atTop (𝓝 (max a b)) := by
  have hlow : ∀ᶠ h : ℝ in atTop, max a b ≤ Real.logb h (h ^ a + h ^ b) :=
    (eventually_gt_atTop (1 : ℝ)).mono fun h hh ↦ max_le_logb_add_rpow hh a b
  have hhigh : ∀ᶠ h : ℝ in atTop, Real.logb h (h ^ a + h ^ b) ≤ max a b + Real.logb h 2 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun h hh ↦ logb_add_rpow_le_max_add hh a b
  have hupper : Tendsto (fun h : ℝ ↦ max a b + Real.logb h 2) atTop (𝓝 (max a b)) := by
    simpa using tendsto_const_nhds.add (tendsto_logb_base_atTop 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlow hhigh

end MaslovDequantization

/-! ### Logarithmic coordinate homeomorphisms and base-derivative asymptotics -/

section LogarithmicChart

/-- The open positive orthant `(0, +∞)^ι` in `ι → ℝ`. -/
@[expose]
def posOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 < x i}

/-- For `1 < h`, coordinatewise `log_h` defines a homeomorphism from the open positive orthant
`posOrthant ι` onto `ι → ℝ`, with inverse `u ↦ (i ↦ h ^ (u i))`. -/
noncomputable def logBaseHomeomorph {ι : Type*} (h : ℝ) (hh : 1 < h) :
    posOrthant ι ≃ₜ (ι → ℝ) where
  toFun x i := Real.logb h (x.val i)
  invFun u := ⟨fun i ↦ h ^ u i, fun i ↦ Real.rpow_pos_of_pos (zero_lt_one.trans hh) (u i)⟩
  left_inv x := by
    ext i
    exact Real.rpow_logb (zero_lt_one.trans hh) hh.ne' (x.property i)
  right_inv u := by
    ext i
    exact Real.logb_rpow (zero_lt_one.trans hh) hh.ne'
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    have hcoord : Continuous (fun x : posOrthant ι ↦ x.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    have hlog : Continuous (fun x : posOrthant ι ↦ Real.log (x.val i)) :=
      hcoord.log fun x ↦ (x.property i).ne'
    have heq : (fun x : posOrthant ι ↦ Real.logb h (x.val i)) =
        fun x : posOrthant ι ↦ Real.log (x.val i) * (Real.log h)⁻¹ := by
      ext x
      rw [Real.logb, div_eq_mul_inv]
    rw [heq]
    exact hlog.mul continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hh0 : 0 < h := zero_lt_one.trans hh
    have heq : (fun u : ι → ℝ ↦ h ^ u i) = fun u : ι → ℝ ↦ Real.exp (Real.log h * u i) := by
      ext u
      rw [Real.rpow_def_of_pos hh0]
    rw [heq]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))

@[simp]
theorem logBaseHomeomorph_apply {ι : Type*} (h : ℝ) (hh : 1 < h) (x : posOrthant ι) (i : ι) :
    logBaseHomeomorph h hh x i = Real.logb h (x.val i) := by
  rfl

@[simp]
theorem logBaseHomeomorph_symm_apply {ι : Type*} (h : ℝ) (hh : 1 < h) (u : ι → ℝ) (i : ι) :
    ((logBaseHomeomorph h hh).symm u).val i = h ^ u i := by
  rfl

/-- Derivative of `b ↦ Real.logb b x` with respect to the base `b` at `h > 1`. -/
theorem hasDerivAt_logb_base {x h : ℝ} (hh : 1 < h) :
    HasDerivAt (fun b : ℝ ↦ Real.logb b x) (-Real.log x / (h * (Real.log h) ^ 2)) h := by
  have hh0 : h ≠ 0 := (zero_lt_one.trans hh).ne'
  have hlog : Real.log h ≠ 0 := (Real.log_pos hh).ne'
  have hd := ((Real.hasDerivAt_log hh0).inv hlog).const_mul (Real.log x)
  have hfn : (fun b : ℝ ↦ Real.logb b x) = fun b : ℝ ↦ Real.log x * (Real.log⁻¹ b) := by
    ext b
    simp [Real.logb, div_eq_mul_inv]
  have hval : Real.log x * (-h⁻¹ / (Real.log h) ^ 2) =
      -Real.log x / (h * (Real.log h) ^ 2) := by
    field_simp
  rw [hfn, ← hval]
  exact hd

/-- As `h → +∞`, the derivative `(d / dh) (Real.logb h x)` converges to `0` for every fixed `x`
(even though `Real.logb h x` itself converges to `0` rather than stabilizing near a nonzero
limit). -/
theorem tendsto_deriv_logb_base_atTop (x : ℝ) :
    Tendsto (fun h : ℝ ↦ deriv (fun b : ℝ ↦ Real.logb b x) h) atTop (𝓝 0) := by
  have heq : ∀ᶠ h : ℝ in atTop,
      -Real.log x / (h * (Real.log h) ^ 2) = deriv (fun b : ℝ ↦ Real.logb b x) h :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ hh ↦ (hasDerivAt_logb_base hh).deriv.symm
  refine Tendsto.congr' heq ?_
  have hden : Tendsto (fun h : ℝ ↦ h * (Real.log h) ^ 2) atTop atTop := by
    have hsq : Tendsto (fun h : ℝ ↦ (Real.log h) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop
    exact tendsto_id.atTop_mul_atTop₀ hsq
  have hinv : Tendsto (fun h : ℝ ↦ (h * (Real.log h) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hmul : Tendsto (fun h : ℝ ↦ -Real.log x * (h * (Real.log h) ^ 2)⁻¹) atTop
      (𝓝 (-Real.log x * 0)) :=
    tendsto_const_nhds.mul hinv
  simpa only [div_eq_mul_inv, mul_zero] using hmul

end LogarithmicChart

/-! ### Multivariate tropical polynomials, corner loci, and tropical Stone–Weierstrass -/

section TropicalPolynomials

/-- Evaluation of a multivariate tropical polynomial with finite support `V ⊆ (ι → ℕ)` and
coefficients `a : (ι → ℕ) → WithBot ℝ` at a finite vector `x : ι → ℝ`:
`P^{tr}(x) = sup_{m ∈ V} (a_m + ∑ i, m_i x_i)`. -/
@[expose]
noncomputable def evalTropicalPoly {ι : Type*} [Fintype ι] (V : Finset (ι → ℕ))
    (a : (ι → ℕ) → WithBot ℝ) (x : ι → ℝ) : WithBot ℝ :=
  V.sup fun m ↦ a m + (∑ i, (m i : ℝ) * x i : ℝ)

private lemma untrop_finset_sum_maxTropical {α R : Type*} [LinearOrder R]
    (s : Finset α) (f : α → MaxTropical (WithBot R)) :
    MaxTropical.untrop (∑ a ∈ s, f a) = s.sup fun a ↦ MaxTropical.untrop (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, MaxTropical.untrop_add, ih]

private lemma untrop_finset_prod_coe {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    MaxTropical.untrop (∏ i ∈ s, MaxTropical.trop (g i : WithBot ℝ)) =
      ((∑ i ∈ s, g i : ℝ) : WithBot ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, MaxTropical.untrop_mul, ih,
      MaxTropical.untrop_trop, WithBot.coe_add]

/-- Tropical polynomial evaluation `evalTropicalPoly V a x` coincides with semiring evaluation
`∑ m ∈ V, trop (a m) * ∏ i, trop (x i) ^ (m i)` in `MaxTropical (WithBot ℝ)`. -/
theorem trop_evalTropicalPoly_eq_sum {ι : Type*} [Fintype ι] (V : Finset (ι → ℕ))
    (a : (ι → ℕ) → WithBot ℝ) (x : ι → ℝ) :
    MaxTropical.trop (evalTropicalPoly V a x) =
      ∑ m ∈ V, MaxTropical.trop (a m) * ∏ i, MaxTropical.trop (x i : WithBot ℝ) ^ m i := by
  apply MaxTropical.untrop_injective
  rw [MaxTropical.untrop_trop, untrop_finset_sum_maxTropical, evalTropicalPoly]
  refine Finset.sup_congr rfl fun m _ ↦ ?_
  rw [MaxTropical.untrop_mul, MaxTropical.untrop_trop]
  congr 1
  have hpow : (∏ i : ι, MaxTropical.trop (x i : WithBot ℝ) ^ m i) =
      ∏ i : ι, MaxTropical.trop (((m i : ℝ) * x i : ℝ) : WithBot ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    apply MaxTropical.untrop_injective
    rw [MaxTropical.untrop_pow, MaxTropical.untrop_trop, MaxTropical.untrop_trop]
    have hnsmul : m i • (x i : WithBot ℝ) = ((m i • x i : ℝ) : WithBot ℝ) := by
      induction m i with
      | zero => simp
      | succ k ih => rw [succ_nsmul, succ_nsmul, ih, WithBot.coe_add]
    rw [hnsmul, nsmul_eq_mul]
  rw [hpow, untrop_finset_prod_coe]

/-- A `WithBot ℝ`-valued function on `ι → ℝ` is locally affine-linear at `x` if it agrees with a
finite affine-linear functional `y ↦ c + ∑ i, v i * y i` on a neighborhood of `x`. -/
@[expose]
def IsLocallyAffineLinearAt {ι : Type*} [Fintype ι] (P : (ι → ℝ) → WithBot ℝ) (x : ι → ℝ) :
    Prop :=
  ∃ (c : ℝ) (v : ι → ℝ), ∀ᶠ y in 𝓝 x, P y = ((c + ∑ i, v i * y i : ℝ) : WithBot ℝ)

/-- The tropical zero set (corner locus) of a tropical polynomial `evalTropicalPoly V a`: the set
of `x : ι → ℝ` where either `P^{tr}(x) = ⊥` (`-∞`) or the value `P^{tr}(x)` is attained by at
least two distinct exponent vectors `m₁ ≠ m₂` in `V`. -/
@[expose]
def tropicalCornerLocus {ι : Type*} [Fintype ι] (V : Finset (ι → ℕ))
    (a : (ι → ℕ) → WithBot ℝ) : Set (ι → ℝ) :=
  {x | evalTropicalPoly V a x = ⊥ ∨
    ∃ m₁ ∈ V, ∃ m₂ ∈ V, m₁ ≠ m₂ ∧
      evalTropicalPoly V a x = a m₁ + ((∑ i, (m₁ i : ℝ) * x i : ℝ) : WithBot ℝ) ∧
      evalTropicalPoly V a x = a m₂ + ((∑ i, (m₂ i : ℝ) * x i : ℝ) : WithBot ℝ)}

private lemma exists_mem_eq_evalTropicalPoly {ι : Type*} [Fintype ι] {V : Finset (ι → ℕ)}
    {a : (ι → ℕ) → WithBot ℝ} {x : ι → ℝ} (hne : evalTropicalPoly V a x ≠ ⊥) :
    ∃ m ∈ V, evalTropicalPoly V a x = a m + ((∑ i, (m i : ℝ) * x i : ℝ) : WithBot ℝ) := by
  classical
  have hV : V.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hne rfl
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup' hV fun m ↦
    a m + ((∑ i, (m i : ℝ) * x i : ℝ) : WithBot ℝ)
  refine ⟨m, hm, ?_⟩
  rw [evalTropicalPoly, ← Finset.sup'_eq_sup hV, hsup]

private lemma sum_mul_add_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v x : ι → ℝ) (t : ℝ) (i₀ : ι) :
    (∑ i : ι, v i * (x i + t * (if i = i₀ then 1 else 0))) =
      (∑ i : ι, v i * x i) + t * v i₀ := by
  have hsplit : ∀ i : ι, v i * (x i + t * (if i = i₀ then 1 else 0)) =
      v i * x i + (if i = i₀ then t * v i else 0) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp [mul_add, mul_comm]
    · simp [hi]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

private lemma continuous_sum_mul_coord {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun y : ι → ℝ ↦ ∑ i : ι, v i * y i) := by
  classical
  have hgen : ∀ s : Finset ι, Continuous (fun y : ι → ℝ ↦ ∑ i ∈ s, v i * y i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      have heq : (fun y : ι → ℝ ↦ ∑ j ∈ insert i s, v j * y j) =
          fun y : ι → ℝ ↦ v i * y i + ∑ j ∈ s, v j * y j := by
        ext y
        rw [Finset.sum_insert hi]
      rw [heq]
      exact (continuous_const.mul (continuous_apply i)).add ih
  exact hgen Finset.univ

/-- The corner locus of a tropical polynomial `evalTropicalPoly V a` is precisely the locus where
`evalTropicalPoly V a` fails to be locally affine-linear. -/
theorem mem_tropicalCornerLocus_iff_not_isLocallyAffineLinearAt {ι : Type*} [Fintype ι]
    (V : Finset (ι → ℕ)) (a : (ι → ℕ) → WithBot ℝ) (x : ι → ℝ) :
    x ∈ tropicalCornerLocus V a ↔ ¬ IsLocallyAffineLinearAt (evalTropicalPoly V a) x := by
  classical
  constructor
  · rintro (hbot | ⟨m₁, hm₁, m₂, hm₂, hne, heq₁, heq₂⟩) ⟨c, v, hnhds⟩
    · have hx_eq : evalTropicalPoly V a x = ((c + ∑ i, v i * x i : ℝ) : WithBot ℝ) :=
        hnhds.self_of_nhds
      rw [hbot] at hx_eq
      exact WithBot.bot_ne_coe hx_eq
    · have hx_val : evalTropicalPoly V a x = ((c + ∑ i, v i * x i : ℝ) : WithBot ℝ) :=
        hnhds.self_of_nhds
      have ha₁ : ∃ c₁ : ℝ, (c₁ : WithBot ℝ) = a m₁ := by
        refine WithBot.ne_bot_iff_exists.mp fun hb ↦ ?_
        rw [hb, WithBot.bot_add, hx_val] at heq₁
        exact WithBot.coe_ne_bot heq₁
      have ha₂ : ∃ c₂ : ℝ, (c₂ : WithBot ℝ) = a m₂ := by
        refine WithBot.ne_bot_iff_exists.mp fun hb ↦ ?_
        rw [hb, WithBot.bot_add, hx_val] at heq₂
        exact WithBot.coe_ne_bot heq₂
      rcases ha₁ with ⟨c₁, hc₁⟩
      rcases ha₂ with ⟨c₂, hc₂⟩
      rw [hx_val, ← hc₁, ← WithBot.coe_add, WithBot.coe_eq_coe] at heq₁
      rw [hx_val, ← hc₂, ← WithBot.coe_add, WithBot.coe_eq_coe] at heq₂
      have hex_coord : ∃ i₀ : ι, m₁ i₀ ≠ m₂ i₀ := by
        by_contra! hall
        exact hne (funext hall)
      rcases hex_coord with ⟨i₀, hi₀⟩
      let dir : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
      have hcont : Continuous (fun t : ℝ ↦ x + t • dir) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 : Tendsto (fun t : ℝ ↦ x + t • dir) (𝓝 0) (𝓝 x) := by
        simpa [dir] using hcont.tendsto 0
      have hev_t : ∀ᶠ t : ℝ in 𝓝 0, evalTropicalPoly V a (x + t • dir) =
          ((c + ∑ i, v i * (x + t • dir) i : ℝ) : WithBot ℝ) := h0.eventually hnhds
      rcases Metric.eventually_nhds_iff.mp hev_t with ⟨δ, hδ, hball⟩
      have hbound : ∀ t : ℝ, |t| < δ →
          t * (m₁ i₀ : ℝ) ≤ t * v i₀ ∧ t * (m₂ i₀ : ℝ) ≤ t * v i₀ := by
        intro t ht
        have hyt : evalTropicalPoly V a (x + t • dir) =
            ((c + ∑ i, v i * (x i + t * dir i) : ℝ) : WithBot ℝ) := by
          simpa [Pi.add_apply, Pi.smul_apply] using hball (y :=
            t) (by simpa [Real.dist_eq] using ht)
        have hle₁ : ((c₁ + ∑ i, (m₁ i : ℝ) * (x i + t * dir i) : ℝ) : WithBot ℝ) ≤
            evalTropicalPoly V a (x + t • dir) := by
          rw [evalTropicalPoly]
          have hterm : ((c₁ + ∑ i, (m₁ i : ℝ) * (x i + t * dir i) : ℝ) : WithBot ℝ) =
              a m₁ + ((∑ i, (m₁ i : ℝ) * (x + t • dir) i : ℝ) : WithBot ℝ) := by
            simp [← hc₁, WithBot.coe_add, Pi.add_apply, Pi.smul_apply]
          rw [hterm]
          exact Finset.le_sup (f := fun m ↦
            a m + ((∑ i, (m i : ℝ) * (x + t • dir) i : ℝ) : WithBot ℝ)) hm₁
        have hle₂ : ((c₂ + ∑ i, (m₂ i : ℝ) * (x i + t * dir i) : ℝ) : WithBot ℝ) ≤
            evalTropicalPoly V a (x + t • dir) := by
          rw [evalTropicalPoly]
          have hterm : ((c₂ + ∑ i, (m₂ i : ℝ) * (x i + t * dir i) : ℝ) : WithBot ℝ) =
              a m₂ + ((∑ i, (m₂ i : ℝ) * (x + t • dir) i : ℝ) : WithBot ℝ) := by
            simp [← hc₂, WithBot.coe_add, Pi.add_apply, Pi.smul_apply]
          rw [hterm]
          exact Finset.le_sup (f := fun m ↦
            a m + ((∑ i, (m i : ℝ) * (x + t • dir) i : ℝ) : WithBot ℝ)) hm₂
        rw [hyt, WithBot.coe_le_coe] at hle₁ hle₂
        have hsum_v : (∑ i, v i * (x i + t * dir i)) = (∑ i, v i * x i) + t * v i₀ :=
          sum_mul_add_single v x t i₀
        have hsum₁ : (∑ i, (m₁ i : ℝ) * (x i + t * dir i)) =
            (∑ i, (m₁ i : ℝ) * x i) + t * (m₁ i₀ : ℝ) :=
          sum_mul_add_single (fun i ↦ (m₁ i : ℝ)) x t i₀
        have hsum₂ : (∑ i, (m₂ i : ℝ) * (x i + t * dir i)) =
            (∑ i, (m₂ i : ℝ) * x i) + t * (m₂ i₀ : ℝ) :=
          sum_mul_add_single (fun i ↦ (m₂ i : ℝ)) x t i₀
        rw [hsum_v, hsum₁] at hle₁
        rw [hsum_v, hsum₂] at hle₂
        exact ⟨by linarith, by linarith⟩
      have hpos_t : |δ / 2| < δ := by
        rw [abs_of_pos (half_pos hδ)]
        linarith
      have hneg_t : |-(δ / 2)| < δ := by
        rw [abs_neg, abs_of_pos (half_pos hδ)]
        linarith
      have hp := hbound (δ / 2) hpos_t
      have hn := hbound (-(δ / 2)) hneg_t
      have hv₁ : v i₀ = (m₁ i₀ : ℝ) := by nlinarith [hp.1, hn.1, hδ]
      have hv₂ : v i₀ = (m₂ i₀ : ℝ) := by nlinarith [hp.2, hn.2, hδ]
      exact hi₀ (Nat.cast_injective (hv₁.symm.trans hv₂))
  · intro hnot
    by_contra hnc
    apply hnot
    rw [tropicalCornerLocus] at hnc
    change ¬ (evalTropicalPoly V a x = ⊥ ∨
      ∃ m₁ ∈ V, ∃ m₂ ∈ V, m₁ ≠ m₂ ∧
        evalTropicalPoly V a x = a m₁ + ((∑ i, (m₁ i : ℝ) * x i : ℝ) : WithBot ℝ) ∧
        evalTropicalPoly V a x = a m₂ + ((∑ i, (m₂ i : ℝ) * x i : ℝ) : WithBot ℝ)) at hnc
    simp only [not_or, not_exists, not_and] at hnc
    rcases hnc with ⟨hne_bot, huniq⟩
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := exists_mem_eq_evalTropicalPoly hne_bot
    have ha₀ : ∃ c₀ : ℝ, (c₀ : WithBot ℝ) = a m₀ := by
      refine WithBot.ne_bot_iff_exists.mp fun hb ↦ ?_
      rw [hb, WithBot.bot_add] at hm₀_eq
      exact hne_bot hm₀_eq
    rcases ha₀ with ⟨c₀, hc₀⟩
    refine ⟨c₀, fun i ↦ (m₀ i : ℝ), ?_⟩
    have hev_all : ∀ m ∈ V.erase m₀, ∀ᶠ y in 𝓝 x,
        a m + ((∑ i, (m i : ℝ) * y i : ℝ) : WithBot ℝ) ≤
          ((c₀ + ∑ i, (m₀ i : ℝ) * y i : ℝ) : WithBot ℝ) := by
      intro m hm
      have hmV : m ∈ V := Finset.mem_of_mem_erase hm
      have hm_ne : m ≠ m₀ := Finset.ne_of_mem_erase hm
      cases ham : a m with
      | bot =>
        exact Filter.Eventually.of_forall fun y ↦ by simp
      | coe cm =>
        have hlt_bot : a m + ((∑ i, (m i : ℝ) * x i : ℝ) : WithBot ℝ) <
            evalTropicalPoly V a x := by
          refine lt_of_le_of_ne ?_ fun hEq ↦ huniq m hmV m₀ hm₀ hm_ne hEq.symm hm₀_eq
          rw [evalTropicalPoly]
          exact Finset.le_sup (f := fun m ↦
            a m + ((∑ i, (m i : ℝ) * x i : ℝ) : WithBot ℝ)) hmV
        rw [hm₀_eq, ← hc₀, ham, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe] at hlt_bot
        have hcont₁ : Continuous (fun y : ι → ℝ ↦ cm + ∑ i, (m i : ℝ) * y i) :=
          continuous_const.add (continuous_sum_mul_coord fun i ↦ (m i : ℝ))
        have hcont₂ : Continuous (fun y : ι → ℝ ↦ c₀ + ∑ i, (m₀ i : ℝ) * y i) :=
          continuous_const.add (continuous_sum_mul_coord fun i ↦ (m₀ i : ℝ))
        have hopen : IsOpen {y : ι → ℝ |
            cm + ∑ i, (m i : ℝ) * y i < c₀ + ∑ i, (m₀ i : ℝ) * y i} :=
          isOpen_lt hcont₁ hcont₂
        have hx_in : x ∈ {y : ι → ℝ |
            cm + ∑ i, (m i : ℝ) * y i < c₀ + ∑ i, (m₀ i : ℝ) * y i} := hlt_bot
        exact Filter.Eventually.mono (hopen.mem_nhds hx_in) fun y hy ↦ by
          rw [← WithBot.coe_add]
          exact WithBot.coe_le_coe.mpr (le_of_lt hy)
    have hev_finset : ∀ᶠ y in 𝓝 x, ∀ m ∈ V.erase m₀,
        a m + ((∑ i, (m i : ℝ) * y i : ℝ) : WithBot ℝ) ≤
          ((c₀ + ∑ i, (m₀ i : ℝ) * y i : ℝ) : WithBot ℝ) :=
      (Filter.eventually_all_finset (V.erase m₀)).mpr hev_all
    refine hev_finset.mono fun y hy ↦ ?_
    rw [evalTropicalPoly]
    apply le_antisymm
    · refine Finset.sup_le fun m hm ↦ ?_
      by_cases h : m = m₀
      · subst h
        simp [← hc₀, WithBot.coe_add]
      · exact hy m (Finset.mem_erase.mpr ⟨h, hm⟩)
    · calc
        ((c₀ + ∑ i, (m₀ i : ℝ) * y i : ℝ) : WithBot ℝ)
            = a m₀ + ((∑ i, (m₀ i : ℝ) * y i : ℝ) : WithBot ℝ) := by simp [← hc₀, WithBot.coe_add]
        _ ≤ V.sup (fun m ↦ a m + ((∑ i, (m i : ℝ) * y i : ℝ) : WithBot ℝ)) :=
          Finset.le_sup (f := fun m ↦ a m + ((∑ i, (m i : ℝ) * y i : ℝ) : WithBot ℝ)) hm₀

/-- Real-valued evaluation of a nonempty finite-support tropical polynomial with finite real
coefficients `a : (ι → ℕ) → ℝ`: `x ↦ max_{m ∈ V} (a m + ∑ i, m i * x i)`. -/
@[expose]
def evalRealTropicalPoly {ι : Type*} [Fintype ι] (V : Finset (ι → ℕ)) (hV : V.Nonempty)
    (a : (ι → ℕ) → ℝ) (x : ι → ℝ) : ℝ :=
  V.sup' hV fun m ↦ a m + ∑ i, (m i : ℝ) * x i

@[fun_prop]
theorem continuous_evalRealTropicalPoly {ι : Type*} [Fintype ι] (V : Finset (ι → ℕ))
    (hV : V.Nonempty) (a : (ι → ℕ) → ℝ) :
    Continuous (evalRealTropicalPoly V hV a) := by
  unfold evalRealTropicalPoly
  exact Continuous.finset_sup'_apply hV fun m _ ↦
    continuous_const.add (continuous_sum_mul_coord fun i ↦ (m i : ℝ))

private def IsRealTropicalPolyFn {ι : Type*} [Fintype ι] (g : (ι → ℝ) → ℝ) : Prop :=
  ∃ (V : Finset (ι → ℕ)) (hV : V.Nonempty) (a : (ι → ℕ) → ℝ),
    g = evalRealTropicalPoly V hV a

private lemma isRealTropicalPolyFn_const {ι : Type*} [Fintype ι] (c : ℝ) :
    IsRealTropicalPolyFn (fun _ : ι → ℝ ↦ c) := by
  refine ⟨{0}, Finset.singleton_nonempty 0, fun _ ↦ c, ?_⟩
  ext x
  simp [evalRealTropicalPoly]

private lemma isRealTropicalPolyFn_max_exact {ι : Type*} [Fintype ι] {g₁ g₂ : (ι → ℝ) → ℝ}
    (hg₁ : IsRealTropicalPolyFn g₁) (hg₂ : IsRealTropicalPolyFn g₂) :
    ∃ (V : Finset (ι → ℕ)) (hV : V.Nonempty) (a : (ι → ℕ) → ℝ),
      (fun x ↦ max (g₁ x) (g₂ x)) = evalRealTropicalPoly V hV a := by
  classical
  rcases hg₁ with ⟨V₁, hV₁, a₁, rfl⟩
  rcases hg₂ with ⟨V₂, hV₂, a₂, rfl⟩
  let a : (ι → ℕ) → ℝ := fun m ↦
    if m ∈ V₁ then
      if m ∈ V₂ then max (a₁ m) (a₂ m) else a₁ m
    else a₂ m
  refine ⟨V₁ ∪ V₂, hV₁.mono Finset.subset_union_left, a, ?_⟩
  ext x
  simp only [evalRealTropicalPoly]
  apply le_antisymm
  · rw [max_le_iff]
    constructor
    · rw [Finset.sup'_le_iff]
      intro m hm₁
      refine le_trans ?_ (Finset.le_sup' (f := fun m ↦ a m + ∑ i, (m i : ℝ) * x i)
        (Finset.mem_union_left V₂ hm₁))
      by_cases hm₂ : m ∈ V₂ <;> simp [a, hm₁, hm₂]
    · rw [Finset.sup'_le_iff]
      intro m hm₂
      refine le_trans ?_ (Finset.le_sup' (f := fun m ↦ a m + ∑ i, (m i : ℝ) * x i)
        (Finset.mem_union_right V₁ hm₂))
      by_cases hm₁ : m ∈ V₁ <;> simp [a, hm₁, hm₂]
  · rw [Finset.sup'_le_iff]
    intro m hm
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · by_cases hm₂ : m ∈ V₂
      · have ha_eq : a m = max (a₁ m) (a₂ m) := by simp [a, hm₁, hm₂]
        rw [ha_eq, ← max_add_add_right]
        exact max_le_max
          (Finset.le_sup' (f := fun m ↦ a₁ m + ∑ i, (m i : ℝ) * x i) hm₁)
          (Finset.le_sup' (f := fun m ↦ a₂ m + ∑ i, (m i : ℝ) * x i) hm₂)
      · have ha_eq : a m = a₁ m := by simp [a, hm₁, hm₂]
        rw [ha_eq]
        exact le_trans (Finset.le_sup' (f := fun m ↦ a₁ m + ∑ i, (m i : ℝ) * x i) hm₁)
          (le_max_left _ _)
    · by_cases hm₁ : m ∈ V₁
      · have ha_eq : a m = max (a₁ m) (a₂ m) := by simp [a, hm₁, hm₂]
        rw [ha_eq, ← max_add_add_right]
        exact max_le_max
          (Finset.le_sup' (f := fun m ↦ a₁ m + ∑ i, (m i : ℝ) * x i) hm₁)
          (Finset.le_sup' (f := fun m ↦ a₂ m + ∑ i, (m i : ℝ) * x i) hm₂)
      · have ha_eq : a m = a₂ m := by simp [a, hm₁]
        rw [ha_eq]
        exact le_trans (Finset.le_sup' (f := fun m ↦ a₂ m + ∑ i, (m i : ℝ) * x i) hm₂)
          (le_max_right _ _)

private lemma isRealTropicalPolyFn_add {ι : Type*} [Fintype ι] {g₁ g₂ : (ι → ℝ) → ℝ}
    (hg₁ : IsRealTropicalPolyFn g₁) (hg₂ : IsRealTropicalPolyFn g₂) :
    IsRealTropicalPolyFn (fun x ↦ g₁ x + g₂ x) := by
  classical
  rcases hg₁ with ⟨V₁, hV₁, a₁, rfl⟩
  rcases hg₂ with ⟨V₂, hV₂, a₂, rfl⟩
  let V : Finset (ι → ℕ) := (V₁ ×ˢ V₂).image fun p ↦ p.1 + p.2
  have hV : V.Nonempty := (hV₁.product hV₂).image _
  let a : (ι → ℕ) → ℝ := fun m ↦
    let S := (V₁ ×ˢ V₂).filter fun p ↦ p.1 + p.2 = m
    if hS : S.Nonempty then S.sup' hS (fun p ↦ a₁ p.1 + a₂ p.2) else 0
  refine ⟨V, hV, a, ?_⟩
  ext x
  simp only [evalRealTropicalPoly]
  apply le_antisymm
  · obtain ⟨m₁, hm₁, h₁⟩ := Finset.exists_mem_eq_sup' hV₁
      (fun m ↦ a₁ m + ∑ i, (m i : ℝ) * x i)
    obtain ⟨m₂, hm₂, h₂⟩ := Finset.exists_mem_eq_sup' hV₂
      (fun m ↦ a₂ m + ∑ i, (m i : ℝ) * x i)
    rw [h₁, h₂]
    have hmemV : m₁ + m₂ ∈ V :=
      Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨hm₁, hm₂⟩, rfl⟩
    refine le_trans ?_ (Finset.le_sup' (f := fun m ↦ a m + ∑ i, (m i : ℝ) * x i) hmemV)
    have hmemS : (m₁, m₂) ∈ (V₁ ×ˢ V₂).filter (fun p ↦ p.1 + p.2 = m₁ + m₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁, hm₂⟩, rfl⟩
    have hS : ((V₁ ×ˢ V₂).filter (fun p ↦ p.1 + p.2 = m₁ + m₂)).Nonempty := ⟨(m₁, m₂), hmemS⟩
    have ha_le : a₁ m₁ + a₂ m₂ ≤ a (m₁ + m₂) := by
      dsimp only [a]
      simp only [hS, ↓reduceDIte]
      exact Finset.le_sup' (f := fun p : (ι → ℕ) × (ι → ℕ) ↦ a₁ p.1 + a₂ p.2) hmemS
    have hlin : (∑ i, ((m₁ + m₂) i : ℝ) * x i) =
        (∑ i, (m₁ i : ℝ) * x i) + (∑ i, (m₂ i : ℝ) * x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Pi.add_apply, add_mul]
    linarith
  · rw [Finset.sup'_le_iff]
    intro m hm
    obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.mp hm
    have hmemS : (p₁, p₂) ∈ (V₁ ×ˢ V₂).filter (fun p ↦ p.1 + p.2 = p₁ + p₂) :=
      Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hS : ((V₁ ×ˢ V₂).filter (fun p ↦ p.1 + p.2 = p₁ + p₂)).Nonempty := ⟨(p₁, p₂), hmemS⟩
    dsimp only [a]
    simp only [hS, ↓reduceDIte]
    obtain ⟨⟨q₁, q₂⟩, hqS, hsup⟩ := Finset.exists_mem_eq_sup' hS
      (fun p : (ι → ℕ) × (ι → ℕ) ↦ a₁ p.1 + a₂ p.2)
    rw [hsup]
    rcases Finset.mem_filter.mp hqS with ⟨hqP, hqEq⟩
    rcases Finset.mem_product.mp hqP with ⟨hq₁, hq₂⟩
    rw [← hqEq]
    have h₁ := Finset.le_sup' (f := fun m ↦ a₁ m + ∑ i, (m i : ℝ) * x i) hq₁
    have h₂ := Finset.le_sup' (f := fun m ↦ a₂ m + ∑ i, (m i : ℝ) * x i) hq₂
    have hlin : (∑ i, ((q₁ + q₂) i : ℝ) * x i) =
        (∑ i, (q₁ i : ℝ) * x i) + (∑ i, (q₂ i : ℝ) * x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Pi.add_apply, add_mul]
    linarith

private lemma isRealTropicalPolyFn_ramp_sep {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    {i₀ : ι} (hxy : x i₀ < y i₀) {u v : ℝ} (huv : u ≤ v) :
    ∃ g : (ι → ℝ) → ℝ, IsRealTropicalPolyFn g ∧ g x = u ∧ g y = v := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_ge ((v - u) / (y i₀ - x i₀))
  have hdiff : 0 < y i₀ - x i₀ := sub_pos.mpr hxy
  have hk_mul : v - u ≤ (k : ℝ) * (y i₀ - x i₀) := (div_le_iff₀ hdiff).mp hk
  let m : ι → ℕ := fun i ↦ if i = i₀ then k + 1 else 0
  let V : Finset (ι → ℕ) := {0, m}
  have hV : V.Nonempty := ⟨0, by simp [V]⟩
  have hm0 : m ≠ 0 := by
    intro hEq
    have := congr_fun hEq i₀
    simp [m] at this
  let a : (ι → ℕ) → ℝ := fun q ↦ if q = 0 then u else v - ((k + 1 : ℕ) : ℝ) * y i₀
  have hval_eval : ∀ z : ι → ℝ,
      evalRealTropicalPoly V hV a z =
        max u (v - ((k + 1 : ℕ) : ℝ) * y i₀ + ((k + 1 : ℕ) : ℝ) * z i₀) := by
    intro z
    have hlin : (∑ i, (m i : ℝ) * z i) = ((k + 1 : ℕ) : ℝ) * z i₀ := by simp [m]
    have ha0 : a 0 = u := by simp [a]
    have ham : a m = v - ((k + 1 : ℕ) : ℝ) * y i₀ := by simp [a, hm0]
    apply le_antisymm
    · rw [evalRealTropicalPoly, Finset.sup'_le_iff]
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqm
      · simp [ha0]
      · rcases Finset.mem_singleton.mp hqm with rfl
        rw [ham, hlin]
        exact le_max_right _ _
    · refine max_le ?_ ?_
      · have h0V : (0 : ι → ℕ) ∈ V := by simp [V]
        rw [evalRealTropicalPoly]
        exact le_trans (by simp [ha0])
          (Finset.le_sup' (f := fun q ↦ a q + ∑ i, (q i : ℝ) * z i) h0V)
      · have hmV : m ∈ V := by simp [V]
        rw [evalRealTropicalPoly]
        exact le_trans (by rw [ham, hlin])
          (Finset.le_sup' (f := fun q ↦ a q + ∑ i, (q i : ℝ) * z i) hmV)
  refine ⟨evalRealTropicalPoly V hV a, ⟨V, hV, a, rfl⟩, ?_, ?_⟩
  · rw [hval_eval x, max_eq_left]
    have hstep : (k : ℝ) * (y i₀ - x i₀) ≤ ((k + 1 : ℕ) : ℝ) * (y i₀ - x i₀) := by
      push_cast
      nlinarith
    nlinarith
  · rw [hval_eval y]
    have : v - ((k + 1 : ℕ) : ℝ) * y i₀ + ((k + 1 : ℕ) : ℝ) * y i₀ = v := by ring
    rw [this, max_eq_right huv]

/-- **Tropical Stone–Weierstrass Theorem**: On any compact subset `K` of `ι → ℝ`, every continuous
real-valued function `f : K → ℝ` can be uniformly approximated within any `ε > 0` by the difference
`P₁ - P₂` of two finite-coefficient real tropical polynomials (with nonnegative integer exponent
vectors). -/
theorem exists_realTropicalPoly_sub_approx_on_compact {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} (hK : IsCompact K) (f : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V₁ V₂ : Finset (ι → ℕ)) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
      (a₁ a₂ : (ι → ℕ) → ℝ),
      ∀ x : K, |evalRealTropicalPoly V₁ hV₁ a₁ x.val -
        evalRealTropicalPoly V₂ hV₂ a₂ x.val - f x| < ε := by
  have _instCompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let L : Set C(K, ℝ) :=
    {F | ∃ g₁ g₂ : (ι → ℝ) → ℝ, IsRealTropicalPolyFn g₁ ∧ IsRealTropicalPolyFn g₂ ∧
      ∀ x : K, F x = g₁ x.val - g₂ x.val}
  have hL_nonempty : L.Nonempty := by
    refine ⟨ContinuousMap.const K 0, fun _ ↦ 0, fun _ ↦ 0,
      isRealTropicalPolyFn_const 0, isRealTropicalPolyFn_const 0, fun _ ↦ by simp⟩
  have hL_sup : ∀ F₁ ∈ L, ∀ F₂ ∈ L, F₁ ⊔ F₂ ∈ L := by
    rintro F₁ ⟨p₁, q₁, hp₁, hq₁, hF₁⟩ F₂ ⟨p₂, q₂, hp₂, hq₂, hF₂⟩
    obtain ⟨V, hV, a, hmax⟩ := isRealTropicalPolyFn_max_exact
      (isRealTropicalPolyFn_add hp₁ hq₂) (isRealTropicalPolyFn_add hp₂ hq₁)
    refine ⟨evalRealTropicalPoly V hV a, fun x ↦ q₁ x + q₂ x, ⟨V, hV, a, rfl⟩,
      isRealTropicalPolyFn_add hq₁ hq₂, fun x ↦ ?_⟩
    have hm : evalRealTropicalPoly V hV a x.val = max (p₁ x.val + q₂ x.val) (p₂ x.val + q₁ x.val) :=
      (congr_fun hmax x.val).symm
    change max (F₁ x) (F₂ x) = evalRealTropicalPoly V hV a x.val - (q₁ x.val + q₂ x.val)
    rw [hF₁ x, hF₂ x, hm]
    rcases le_total (p₁ x.val - q₁ x.val) (p₂ x.val - q₂ x.val) with hle | hle
    · have hle' : p₁ x.val + q₂ x.val ≤ p₂ x.val + q₁ x.val := by linarith
      rw [max_eq_right hle, max_eq_right hle']
      ring
    · have hle' : p₂ x.val + q₁ x.val ≤ p₁ x.val + q₂ x.val := by linarith
      rw [max_eq_left hle, max_eq_left hle']
      ring
  have hL_inf : ∀ F₁ ∈ L, ∀ F₂ ∈ L, F₁ ⊓ F₂ ∈ L := by
    rintro F₁ ⟨p₁, q₁, hp₁, hq₁, hF₁⟩ F₂ ⟨p₂, q₂, hp₂, hq₂, hF₂⟩
    obtain ⟨V, hV, a, hmax⟩ := isRealTropicalPolyFn_max_exact
      (isRealTropicalPolyFn_add hq₁ hp₂) (isRealTropicalPolyFn_add hq₂ hp₁)
    refine ⟨fun x ↦ p₁ x + p₂ x, evalRealTropicalPoly V hV a,
      isRealTropicalPolyFn_add hp₁ hp₂, ⟨V, hV, a, rfl⟩, fun x ↦ ?_⟩
    have hm : evalRealTropicalPoly V hV a x.val = max (q₁ x.val + p₂ x.val) (q₂ x.val + p₁ x.val) :=
      (congr_fun hmax x.val).symm
    change min (F₁ x) (F₂ x) = (p₁ x.val + p₂ x.val) - evalRealTropicalPoly V hV a x.val
    rw [hF₁ x, hF₂ x, hm]
    rcases le_total (p₁ x.val - q₁ x.val) (p₂ x.val - q₂ x.val) with hle | hle
    · have hle' : q₂ x.val + p₁ x.val ≤ q₁ x.val + p₂ x.val := by linarith
      rw [min_eq_left hle, max_eq_left hle']
      ring
    · have hle' : q₁ x.val + p₂ x.val ≤ q₂ x.val + p₁ x.val := by linarith
      rw [min_eq_right hle, max_eq_right hle']
      ring
  have hL_sep : L.SeparatesPointsStrongly := by
    intro v x y
    by_cases hxy : x = y
    · subst hxy
      refine ⟨ContinuousMap.const K (v x), ⟨fun _ ↦ v x, fun _ ↦ 0,
        isRealTropicalPolyFn_const (v x), isRealTropicalPolyFn_const 0, fun _ ↦ by simp⟩,
        rfl, rfl⟩
    · have hval_ne : x.val ≠ y.val := Subtype.coe_ne_coe.mpr hxy
      have hex_i : ∃ i₀ : ι, x.val i₀ ≠ y.val i₀ := by
        by_contra! hall
        exact hval_ne (funext hall)
      rcases hex_i with ⟨i₀, hi₀⟩
      have construct_pair : ∀ (a b : K) (ua ub : ℝ), a.val i₀ < b.val i₀ →
          ∃ F ∈ L, F a = ua ∧ F b = ub := by
        intro a b ua ub hab
        rcases le_total ua ub with hu | hu
        · obtain ⟨g, ⟨V, hV, coeff, rfl⟩, hga, hgb⟩ := isRealTropicalPolyFn_ramp_sep hab hu
          let F : C(K, ℝ) := ⟨fun z ↦ evalRealTropicalPoly V hV coeff z.val,
            (continuous_evalRealTropicalPoly V hV coeff).comp continuous_subtypeVal⟩
          exact ⟨F, ⟨evalRealTropicalPoly V hV coeff, fun _ ↦ 0, ⟨V, hV, coeff, rfl⟩,
            isRealTropicalPolyFn_const 0, fun z ↦ by simp [F]⟩, hga, hgb⟩
        · have hneg : -ua ≤ -ub := neg_le_neg hu
          obtain ⟨g, ⟨V, hV, coeff, rfl⟩, hga, hgb⟩ := isRealTropicalPolyFn_ramp_sep hab hneg
          let F : C(K, ℝ) := ⟨fun z ↦ -evalRealTropicalPoly V hV coeff z.val,
            ((continuous_evalRealTropicalPoly V hV coeff).comp continuous_subtypeVal).neg⟩
          refine ⟨F, ⟨fun _ ↦ 0, evalRealTropicalPoly V hV coeff,
            isRealTropicalPolyFn_const 0, ⟨V, hV, coeff, rfl⟩, fun z ↦ by simp [F]⟩, ?_, ?_⟩
          · simp [F, hga]
          · simp [F, hgb]
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact construct_pair x y (v x) (v y) hlt
      · obtain ⟨F, hFL, hFy, hFx⟩ := construct_pair y x (v y) (v x) hgt
        exact ⟨F, hFL, hFx, hFy⟩
  have hclosure : closure L = ⊤ :=
    ContinuousMap.sublattice_closure_eq_top L hL_nonempty hL_inf hL_sup hL_sep
  have hf_mem : f ∈ closure L := by
    rw [hclosure]
    trivial
  obtain ⟨F, hFL, hdist⟩ := Metric.mem_closure_iff.mp hf_mem ε hε
  rw [dist_comm] at hdist
  rcases hFL with ⟨g₁, g₂, ⟨V₁, hV₁, a₁, rfl⟩, ⟨V₂, hV₂, a₂, rfl⟩, hF⟩
  refine ⟨V₁, V₂, hV₁, hV₂, a₁, a₂, fun x ↦ ?_⟩
  have hx : dist (F x) (f x) < ε := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hdist
  rw [Real.dist_eq, hF x] at hx
  exact hx

/-! ### Private non-vacuity and sharpness checks -/

private example :
    let m₁ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 0
    let V : Finset (Fin 2 → ℕ) := {0, m₁}
    (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ tropicalCornerLocus V (fun _ ↦ (0 : ℝ)) := by
  intro m₁ V
  right
  refine ⟨0, by simp [V], m₁, by simp [V], ?_, ?_, ?_⟩
  · intro h
    have := congr_fun h 0
    simp [m₁] at this
  · rw [evalTropicalPoly]
    apply le_antisymm
    · refine Finset.sup_le fun m hm ↦ ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    · exact Finset.le_sup (f := fun m : Fin 2 → ℕ ↦
        ((0 : ℝ) : WithBot ℝ) + ((∑ i, (m i : ℝ) * (0 : ℝ) : ℝ) : WithBot ℝ))
        (b := 0) (by simp [V])
  · rw [evalTropicalPoly]
    apply le_antisymm
    · refine Finset.sup_le fun m hm ↦ ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    · exact Finset.le_sup (f := fun m : Fin 2 → ℕ ↦
        ((0 : ℝ) : WithBot ℝ) + ((∑ i, (m i : ℝ) * (0 : ℝ) : ℝ) : WithBot ℝ))
        (b := m₁) (by simp [V])

end TropicalPolynomials

end Tropical

end PaperLib
