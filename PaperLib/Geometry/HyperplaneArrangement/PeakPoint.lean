/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AbeAdditiveFreeness
public import PaperLib.Geometry.HyperplaneArrangement.AbeExponentBound
public import PaperLib.Geometry.HyperplaneArrangement.BalancedExponentBound
public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Coxeter Arrangements of Type `B₂`, Balanced Peak Points, and Arrangement Conjectures

Develops the Coxeter arrangement of type `B₂`, Abe–Numata balanced peak points in dimension `2`,
coordinate-free and cross-dimension equivalences for `HyperplaneArrangement.TeraoConjecture`, and
the Coxeter `B₂` non-peak-point conjecture over an arbitrary field `K` (under standard Lean axioms):
- **Coxeter `B₂` arrangement**: `coxeterB2LineX`, `coxeterB2LineY`, `coxeterB2LineXSubY`,
  `coxeterB2LineXAddY`, pairwise distinctness away from characteristic `2`, characteristic-`2`
  degeneration (`coxeterB2LineXSubY_eq_XAddY`, `card_coxeterB2Arrangement_char_two`), multiplicity
  sum, and defining polynomials (`associated_multiDefiningPoly_coxeterB2`,
  `associated_definingPoly_coxeterB2`, `associated_definingPoly_coxeterB2_char_two`).
- **Balanced peak points**: `IsBalancedPeakPoint`, nonemptiness and minimum cardinality
  (`not_isBalancedPeakPoint_empty`, `three_le_card_of_isBalancedPeakPoint`), linear-equivalence
  invariance (`isBalancedPeakPoint_mapCentral_iff`), and the three-line sharpness witness
  (`exists_isBalancedPeakPoint_threeLines`).
- **Open conjectures**: coordinate-free and cross-dimension formulations
  `teraoConjecture_iff_central` and `teraoConjecture_iff_coord` extending
  `HyperplaneArrangement.TeraoConjecture`, and `CoxeterB2NonPeakConjecture` (with joint-hypothesis
  non-vacuity witness `exists_coxeterB2NonPeakHypotheses`).

## Main declarations

* `coxeterB2LineX`, `coxeterB2LineY`, `coxeterB2LineXSubY`, `coxeterB2LineXAddY`,
  `coxeterB2Arrangement`, `mem_coxeterB2Arrangement_iff`, `card_coxeterB2Arrangement`,
  `card_coxeterB2Arrangement_char_two`, `sum_coxeterB2Arrangement`,
  `associated_multiDefiningPoly_coxeterB2`, `associated_definingPoly_coxeterB2`,
  `associated_definingPoly_coxeterB2_char_two`.
* `IsBalancedPeakPoint`, `isBalancedPeakPoint_iff`, `not_isBalancedPeakPoint_empty`,
  `three_le_card_of_isBalancedPeakPoint`, `isBalancedPeakPoint_mapCentral_iff`,
  `exists_isBalancedPeakPoint_threeLines`.
* `teraoConjecture_iff_central`, `teraoConjecture_iff_coord`,
  `CoxeterB2NonPeakConjecture`, `coxeterB2NonPeakConjecture_iff`,
  `exists_coxeterB2NonPeakHypotheses`.

## References

* Shota Maehara, *On an exponent-preserving duality for Coxeter multiarrangements of type
  $B_2$*, arXiv:2610.36547 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective)

/-! ### 1. Coxeter arrangement of type `B₂` -/

section CoxeterB2

private abbrev coxeterB2FormX (K : Type*) [Field K] : Dual K (Fin 2 → K) :=
  LinearMap.proj (R := K) (0 : Fin 2)

private abbrev coxeterB2FormY (K : Type*) [Field K] : Dual K (Fin 2 → K) :=
  LinearMap.proj (R := K) (1 : Fin 2)

private abbrev coxeterB2FormXSubY (K : Type*) [Field K] : Dual K (Fin 2 → K) :=
  (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) -
    LinearMap.proj (R := K) (1 : Fin 2)

private abbrev coxeterB2FormXAddY (K : Type*) [Field K] : Dual K (Fin 2 → K) :=
  (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) +
    LinearMap.proj (R := K) (1 : Fin 2)

private lemma coxeterB2FormX_ne_zero (K : Type*) [Field K] : coxeterB2FormX K ≠ 0 := by
  intro h
  have h0 := LinearMap.congr_fun h ![1, 0]
  simp at h0

private lemma coxeterB2FormY_ne_zero (K : Type*) [Field K] : coxeterB2FormY K ≠ 0 := by
  intro h
  have h0 := LinearMap.congr_fun h ![0, 1]
  simp at h0

private lemma coxeterB2FormXSubY_ne_zero (K : Type*) [Field K] : coxeterB2FormXSubY K ≠ 0 := by
  intro h
  have h0 := LinearMap.congr_fun h ![1, 0]
  simp at h0

private lemma coxeterB2FormXAddY_ne_zero (K : Type*) [Field K] : coxeterB2FormXAddY K ≠ 0 := by
  intro h
  have h0 := LinearMap.congr_fun h ![1, 0]
  simp at h0

/-- The coordinate line `x = 0` in `Fin 2 → K` as a point in `ℙ K (Dual K (Fin 2 → K))`. -/
noncomputable def coxeterB2LineX (K : Type*) [Field K] : ℙ K (Dual K (Fin 2 → K)) :=
  Projectivization.mk K (coxeterB2FormX K) (coxeterB2FormX_ne_zero K)

/-- The coordinate line `y = 0` in `Fin 2 → K` as a point in `ℙ K (Dual K (Fin 2 → K))`. -/
noncomputable def coxeterB2LineY (K : Type*) [Field K] : ℙ K (Dual K (Fin 2 → K)) :=
  Projectivization.mk K (coxeterB2FormY K) (coxeterB2FormY_ne_zero K)

/-- The diagonal line `x - y = 0` in `Fin 2 → K` as a point in `ℙ K (Dual K (Fin 2 → K))`. -/
noncomputable def coxeterB2LineXSubY (K : Type*) [Field K] : ℙ K (Dual K (Fin 2 → K)) :=
  Projectivization.mk K (coxeterB2FormXSubY K) (coxeterB2FormXSubY_ne_zero K)

/-- The anti-diagonal line `x + y = 0` in `Fin 2 → K` as a point in `ℙ K (Dual K (Fin 2 → K))`. -/
noncomputable def coxeterB2LineXAddY (K : Type*) [Field K] : ℙ K (Dual K (Fin 2 → K)) :=
  Projectivization.mk K (coxeterB2FormXAddY K) (coxeterB2FormXAddY_ne_zero K)

@[simp] theorem hyperplane_coxeterB2LineX (K : Type*) [Field K] :
    hyperplane (coxeterB2LineX K) = LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) := by
  rw [coxeterB2LineX, hyperplane_mk]

@[simp] theorem hyperplane_coxeterB2LineY (K : Type*) [Field K] :
    hyperplane (coxeterB2LineY K) = LinearMap.ker (LinearMap.proj (R := K) (1 : Fin 2)) := by
  rw [coxeterB2LineY, hyperplane_mk]

@[simp] theorem hyperplane_coxeterB2LineXSubY (K : Type*) [Field K] :
    hyperplane (coxeterB2LineXSubY K) =
      LinearMap.ker ((LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) -
        LinearMap.proj (R := K) (1 : Fin 2)) := by
  rw [coxeterB2LineXSubY, hyperplane_mk]

@[simp] theorem hyperplane_coxeterB2LineXAddY (K : Type*) [Field K] :
    hyperplane (coxeterB2LineXAddY K) =
      LinearMap.ker ((LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) +
        LinearMap.proj (R := K) (1 : Fin 2)) := by
  rw [coxeterB2LineXAddY, hyperplane_mk]

theorem coxeterB2LineX_ne_Y (K : Type*) [Field K] :
    coxeterB2LineX K ≠ coxeterB2LineY K := by
  intro heq
  have hmem : (![0, 1] : Fin 2 → K) ∈ hyperplane (coxeterB2LineX K) := by simp
  rw [heq, hyperplane_coxeterB2LineY] at hmem
  simp at hmem

theorem coxeterB2LineX_ne_XSubY (K : Type*) [Field K] :
    coxeterB2LineX K ≠ coxeterB2LineXSubY K := by
  intro heq
  have hmem : (![0, 1] : Fin 2 → K) ∈ hyperplane (coxeterB2LineX K) := by simp
  rw [heq, hyperplane_coxeterB2LineXSubY] at hmem
  simp at hmem

theorem coxeterB2LineX_ne_XAddY (K : Type*) [Field K] :
    coxeterB2LineX K ≠ coxeterB2LineXAddY K := by
  intro heq
  have hmem : (![0, 1] : Fin 2 → K) ∈ hyperplane (coxeterB2LineX K) := by simp
  rw [heq, hyperplane_coxeterB2LineXAddY] at hmem
  simp at hmem

theorem coxeterB2LineY_ne_XSubY (K : Type*) [Field K] :
    coxeterB2LineY K ≠ coxeterB2LineXSubY K := by
  intro heq
  have hmem : (![1, 0] : Fin 2 → K) ∈ hyperplane (coxeterB2LineY K) := by simp
  rw [heq, hyperplane_coxeterB2LineXSubY] at hmem
  simp at hmem

theorem coxeterB2LineY_ne_XAddY (K : Type*) [Field K] :
    coxeterB2LineY K ≠ coxeterB2LineXAddY K := by
  intro heq
  have hmem : (![1, 0] : Fin 2 → K) ∈ hyperplane (coxeterB2LineY K) := by simp
  rw [heq, hyperplane_coxeterB2LineXAddY] at hmem
  simp at hmem

theorem coxeterB2LineXSubY_ne_XAddY (K : Type*) [Field K] (hp : ringChar K ≠ 2) :
    coxeterB2LineXSubY K ≠ coxeterB2LineXAddY K := by
  intro heq
  have hmem : (![1, 1] : Fin 2 → K) ∈ hyperplane (coxeterB2LineXSubY K) := by simp
  rw [heq, hyperplane_coxeterB2LineXAddY, LinearMap.mem_ker] at hmem
  simp only [LinearMap.add_apply, LinearMap.proj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_add_one_eq_two] at hmem
  have hdvd : ringChar K ∣ 2 := (CharP.cast_eq_zero_iff K (ringChar K) 2).mp hmem
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | hzero
  · have hle : ringChar K ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ ringChar K := hprime.two_le
    omega
  · simp [hzero] at hdvd

/-- In characteristic `2`, the lines `x - y = 0` and `x + y = 0` coincide. -/
theorem coxeterB2LineXSubY_eq_XAddY (K : Type*) [Field K] (hp : ringChar K = 2) :
    coxeterB2LineXSubY K = coxeterB2LineXAddY K := by
  have htwo : (2 : K) = 0 := (CharP.cast_eq_zero_iff K (ringChar K) 2).mpr (by simp [hp])
  have hform : coxeterB2FormXSubY K = coxeterB2FormXAddY K := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [coxeterB2FormXSubY, coxeterB2FormXAddY, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.proj_apply]
    have hneg : -(v 1) = v 1 := by
      have hsum : v 1 + v 1 = 0 := by
        calc v 1 + v 1 = (2 : K) * v 1 := by ring
          _ = 0 := by rw [htwo, zero_mul]
      exact (add_eq_zero_iff_neg_eq.mp hsum)
    rw [sub_eq_add_neg, hneg]
  simp only [coxeterB2LineXSubY, coxeterB2LineXAddY, hform]

/-- The central Coxeter arrangement of type `B₂` in `Fin 2 → K`, consisting of the four lines
`x = 0`, `y = 0`, `x - y = 0`, and `x + y = 0`. -/
noncomputable def coxeterB2Arrangement (K : Type*) [Field K] :
    Finset (ℙ K (Dual K (Fin 2 → K))) := by
  classical
  exact {coxeterB2LineX K, coxeterB2LineY K, coxeterB2LineXSubY K, coxeterB2LineXAddY K}

lemma coxeterB2Arrangement_def (K : Type*) [Field K] [DecidableEq (ℙ K (Dual K (Fin 2 → K)))] :
    coxeterB2Arrangement K =
      {coxeterB2LineX K, coxeterB2LineY K, coxeterB2LineXSubY K, coxeterB2LineXAddY K} := by
  ext H
  simp [coxeterB2Arrangement]

@[simp] theorem mem_coxeterB2Arrangement_iff (K : Type*) [Field K]
    (H : ℙ K (Dual K (Fin 2 → K))) :
    H ∈ coxeterB2Arrangement K ↔
      H = coxeterB2LineX K ∨ H = coxeterB2LineY K ∨
        H = coxeterB2LineXSubY K ∨ H = coxeterB2LineXAddY K := by
  classical
  simp [coxeterB2Arrangement]

/-- Away from characteristic `2`, the Coxeter `B₂` arrangement has cardinality `4`. -/
theorem card_coxeterB2Arrangement (K : Type*) [Field K] (hp : ringChar K ≠ 2) :
    (coxeterB2Arrangement K).card = 4 := by
  classical
  rw [coxeterB2Arrangement_def,
    Finset.card_insert_of_notMem (by
      simp [coxeterB2LineX_ne_Y, coxeterB2LineX_ne_XSubY, coxeterB2LineX_ne_XAddY]),
    Finset.card_insert_of_notMem (by
      simp [coxeterB2LineY_ne_XSubY, coxeterB2LineY_ne_XAddY]),
    Finset.card_insert_of_notMem (by
      simp [coxeterB2LineXSubY_ne_XAddY K hp]),
    Finset.card_singleton]

/-- In characteristic `2`, the Coxeter `B₂` arrangement degenerates to `3` distinct lines. -/
theorem card_coxeterB2Arrangement_char_two (K : Type*) [Field K] (hp : ringChar K = 2) :
    (coxeterB2Arrangement K).card = 3 := by
  classical
  have hset : coxeterB2Arrangement K =
      {coxeterB2LineX K, coxeterB2LineY K, coxeterB2LineXAddY K} := by
    ext H
    simp [mem_coxeterB2Arrangement_iff, coxeterB2LineXSubY_eq_XAddY K hp]
  rw [hset,
    Finset.card_insert_of_notMem (by simp [coxeterB2LineX_ne_Y, coxeterB2LineX_ne_XAddY]),
    Finset.card_insert_of_notMem (by simp [coxeterB2LineY_ne_XAddY]),
    Finset.card_singleton]

/-- Away from characteristic `2`, the total multiplicity on `coxeterB2Arrangement K` is the sum
of its four line multiplicities. -/
theorem sum_coxeterB2Arrangement (K : Type*) [Field K] (hp : ringChar K ≠ 2)
    (m : ℙ K (Dual K (Fin 2 → K)) → ℕ) :
    ∑ H ∈ coxeterB2Arrangement K, m H =
      m (coxeterB2LineX K) + m (coxeterB2LineY K) +
        m (coxeterB2LineXSubY K) + m (coxeterB2LineXAddY K) := by
  classical
  rw [coxeterB2Arrangement_def,
    Finset.sum_insert (by
      simp [coxeterB2LineX_ne_Y, coxeterB2LineX_ne_XSubY, coxeterB2LineX_ne_XAddY]),
    Finset.sum_insert (by
      simp [coxeterB2LineY_ne_XSubY, coxeterB2LineY_ne_XAddY]),
    Finset.sum_insert (by
      simp [coxeterB2LineXSubY_ne_XAddY K hp]),
    Finset.sum_singleton]
  omega

private lemma associated_pow {R : Type*} [CommMonoid R] {a b : R} (h : Associated a b) (k : ℕ) :
    Associated (a ^ k) (b ^ k) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ k, by rw [Units.val_pow_eq_pow_val, mul_pow]⟩

private lemma associated_linearPoly_mk {K σ : Type*} [Field K] [Fintype σ]
    {α : Dual K (σ → K)} (hα : α ≠ 0) :
    Associated (linearPoly (Projectivization.mk K α hα).rep) (linearPoly α) := by
  have hrep := (Projectivization.mk K α hα).rep_ne_zero
  exact (associated_linearPoly_iff hrep hα).mpr (Projectivization.mk K α hα).mk_rep

private lemma associated_finset_prod_of_forall {R ι : Type*} [CommMonoid R] (s : Finset ι)
    {f g : ι → R} (h : ∀ i ∈ s, Associated (f i) (g i)) :
    Associated (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Away from characteristic `2`, the multi-defining polynomial of `(coxeterB2Arrangement K, m)`
is associated to `x^{m(H_x)} y^{m(H_y)} (x - y)^{m(H_{x-y})} (x + y)^{m(H_{x+y})}`. -/
theorem associated_multiDefiningPoly_coxeterB2 (K : Type*) [Field K] (hp : ringChar K ≠ 2)
    (m : ℙ K (Dual K (Fin 2 → K)) → ℕ) :
    Associated (multiDefiningPoly (coxeterB2Arrangement K) m)
      ((X 0 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineX K) *
        X 1 ^ m (coxeterB2LineY K) *
        (X 0 - X 1) ^ m (coxeterB2LineXSubY K) *
        (X 0 + X 1) ^ m (coxeterB2LineXAddY K)) := by
  classical
  let f : ℙ K (Dual K (Fin 2 → K)) → MvPolynomial (Fin 2) K := fun H ↦
    if H = coxeterB2LineX K then (X 0 : MvPolynomial (Fin 2) K) ^ m H
    else if H = coxeterB2LineY K then (X 1 : MvPolynomial (Fin 2) K) ^ m H
    else if H = coxeterB2LineXSubY K then ((X 0 : MvPolynomial (Fin 2) K) - X 1) ^ m H
    else ((X 0 : MvPolynomial (Fin 2) K) + X 1) ^ m H
  have hassoc : Associated (multiDefiningPoly (coxeterB2Arrangement K) m)
      (∏ H ∈ coxeterB2Arrangement K, f H) := by
    rw [multiDefiningPoly_def]
    refine associated_finset_prod_of_forall _ fun H hH ↦ ?_
    rcases (mem_coxeterB2Arrangement_iff K H).mp hH with rfl | rfl | rfl | rfl
    · simp only [f, ↓reduceIte]
      have h1 := associated_linearPoly_mk (K := K) (coxeterB2FormX_ne_zero K)
      rw [linearPoly_proj] at h1
      exact associated_pow h1 _
    · simp only [f, (coxeterB2LineX_ne_Y K).symm, ↓reduceIte]
      have h1 := associated_linearPoly_mk (K := K) (coxeterB2FormY_ne_zero K)
      rw [linearPoly_proj] at h1
      exact associated_pow h1 _
    · simp only [f, (coxeterB2LineX_ne_XSubY K).symm, (coxeterB2LineY_ne_XSubY K).symm,
        ↓reduceIte]
      have h1 := associated_linearPoly_mk (K := K) (coxeterB2FormXSubY_ne_zero K)
      rw [linearPoly_sub, linearPoly_proj, linearPoly_proj] at h1
      exact associated_pow h1 _
    · simp only [f, (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm,
        (coxeterB2LineXSubY_ne_XAddY K hp).symm, ↓reduceIte]
      have h1 := associated_linearPoly_mk (K := K) (coxeterB2FormXAddY_ne_zero K)
      rw [linearPoly_add, linearPoly_proj, linearPoly_proj] at h1
      exact associated_pow h1 _
  have hprod : ∏ H ∈ coxeterB2Arrangement K, f H =
      (X 0 : MvPolynomial (Fin 2) K) ^ m (coxeterB2LineX K) *
        X 1 ^ m (coxeterB2LineY K) *
        (X 0 - X 1) ^ m (coxeterB2LineXSubY K) *
        (X 0 + X 1) ^ m (coxeterB2LineXAddY K) := by
    rw [coxeterB2Arrangement_def,
      Finset.prod_insert (by
        simp [coxeterB2LineX_ne_Y, coxeterB2LineX_ne_XSubY, coxeterB2LineX_ne_XAddY]),
      Finset.prod_insert (by
        simp [coxeterB2LineY_ne_XSubY, coxeterB2LineY_ne_XAddY]),
      Finset.prod_insert (by
        simp [coxeterB2LineXSubY_ne_XAddY K hp]),
      Finset.prod_singleton]
    simp only [f, ↓reduceIte, (coxeterB2LineX_ne_Y K).symm,
      (coxeterB2LineX_ne_XSubY K).symm, (coxeterB2LineY_ne_XSubY K).symm,
      (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm,
      (coxeterB2LineXSubY_ne_XAddY K hp).symm]
    ring
  rwa [hprod] at hassoc

/-- Away from characteristic `2`, the defining polynomial of `coxeterB2Arrangement K` is
associated to `x y (x - y) (x + y)`. -/
theorem associated_definingPoly_coxeterB2 (K : Type*) [Field K] (hp : ringChar K ≠ 2) :
    Associated (definingPoly (coxeterB2Arrangement K))
      ((X 0 : MvPolynomial (Fin 2) K) * X 1 * (X 0 - X 1) * (X 0 + X 1)) := by
  have h := associated_multiDefiningPoly_coxeterB2 K hp (fun _ ↦ 1)
  have hdef : multiDefiningPoly (coxeterB2Arrangement K) (fun _ ↦ 1) =
      definingPoly (coxeterB2Arrangement K) := by
    simp [multiDefiningPoly_def, definingPoly_def]
  rw [hdef] at h
  simpa using h

/-- In characteristic `2`, the defining polynomial of `coxeterB2Arrangement K` is associated to
`x y (x + y)`. -/
theorem associated_definingPoly_coxeterB2_char_two (K : Type*) [Field K] (hp : ringChar K = 2) :
    Associated (definingPoly (coxeterB2Arrangement K))
      ((X 0 : MvPolynomial (Fin 2) K) * X 1 * (X 0 + X 1)) := by
  classical
  have hset : coxeterB2Arrangement K =
      {coxeterB2LineX K, coxeterB2LineY K, coxeterB2LineXAddY K} := by
    ext H
    simp [mem_coxeterB2Arrangement_iff, coxeterB2LineXSubY_eq_XAddY K hp]
  let f : ℙ K (Dual K (Fin 2 → K)) → MvPolynomial (Fin 2) K := fun H ↦
    if H = coxeterB2LineX K then (X 0 : MvPolynomial (Fin 2) K)
    else if H = coxeterB2LineY K then (X 1 : MvPolynomial (Fin 2) K)
    else (X 0 : MvPolynomial (Fin 2) K) + X 1
  have hassoc : Associated (definingPoly (coxeterB2Arrangement K))
      (∏ H ∈ coxeterB2Arrangement K, f H) := by
    rw [definingPoly_def]
    refine associated_finset_prod_of_forall _ fun H hH ↦ ?_
    rcases (mem_coxeterB2Arrangement_iff K H).mp hH with rfl | rfl | rfl | rfl
    · simp only [f, ↓reduceIte]
      have h1 := associated_linearPoly_mk (K := K) (coxeterB2FormX_ne_zero K)
      rwa [linearPoly_proj] at h1
    · simp only [f, (coxeterB2LineX_ne_Y K).symm, ↓reduceIte]
      have h1 := associated_linearPoly_mk (K := K) (coxeterB2FormY_ne_zero K)
      rwa [linearPoly_proj] at h1
    · rw [coxeterB2LineXSubY_eq_XAddY K hp]
      simp only [f, (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm,
        ↓reduceIte]
      have h1 := associated_linearPoly_mk (K := K) (coxeterB2FormXAddY_ne_zero K)
      rwa [linearPoly_add, linearPoly_proj, linearPoly_proj] at h1
    · simp only [f, (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm,
        ↓reduceIte]
      have h1 := associated_linearPoly_mk (K := K) (coxeterB2FormXAddY_ne_zero K)
      rwa [linearPoly_add, linearPoly_proj, linearPoly_proj] at h1
  have hprod : ∏ H ∈ coxeterB2Arrangement K, f H =
      (X 0 : MvPolynomial (Fin 2) K) * X 1 * (X 0 + X 1) := by
    rw [hset,
      Finset.prod_insert (by simp [coxeterB2LineX_ne_Y, coxeterB2LineX_ne_XAddY]),
      Finset.prod_insert (by simp [coxeterB2LineY_ne_XAddY]),
      Finset.prod_singleton]
    simp only [f, ↓reduceIte, (coxeterB2LineX_ne_Y K).symm,
      (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm]
    ring
  rwa [hprod] at hassoc

end CoxeterB2

/-! ### 2. Balanced peak points (Abe–Numata) -/

section PeakPoints

/-- A balanced central `2`-multiarrangement `(A, m)` is a *peak point* when its multi-exponents
`{d₁, d₂}` saturate Abe's balanced exponent bound `|d₁ - d₂| = |A| - 2`. -/
def IsBalancedPeakPoint {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (A : Finset (ℙ K (Dual K V)))
    (m : ℙ K (Dual K V) → ℕ) : Prop :=
  IsBalancedMulti A m ∧
    ∃ d₁ d₂ : ℕ, multiExponents A m = {d₁, d₂} ∧
      Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) + 2 = A.card

lemma isBalancedPeakPoint_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (A : Finset (ℙ K (Dual K V))) (m : ℙ K (Dual K V) → ℕ) :
    IsBalancedPeakPoint A m ↔
      IsBalancedMulti A m ∧
        ∃ d₁ d₂ : ℕ, multiExponents A m = {d₁, d₂} ∧
          Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) + 2 = A.card := Iff.rfl

theorem isBalancedPeakPoint_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} {m : ℙ K (Dual K V) → ℕ} :
    IsBalancedPeakPoint A m ↔
      IsBalancedMulti A m ∧
        ∃ d₁ d₂ : ℕ, multiExponents A m = {d₁, d₂} ∧
          Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) + 2 = A.card := Iff.rfl

/-- The empty arrangement is never a balanced peak point. -/
@[simp] theorem not_isBalancedPeakPoint_empty {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (m : ℙ K (Dual K V) → ℕ) :
    ¬ IsBalancedPeakPoint (∅ : Finset (ℙ K (Dual K V))) m := by
  rintro ⟨_, d₁, d₂, _, hcard⟩
  simp at hcard

/-- Every balanced peak point has at least `3` hyperplanes. -/
theorem three_le_card_of_isBalancedPeakPoint {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {A : Finset (ℙ K (Dual K V))}
    {m : ℙ K (Dual K V) → ℕ} (hpeak : IsBalancedPeakPoint A m) :
    3 ≤ A.card := by
  have hne : A.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact not_isBalancedPeakPoint_empty m hpeak
  exact three_le_card_of_isBalancedMulti_nonempty hne hpeak.1

/-- Linear equivalences preserve balanced peak points. -/
theorem isBalancedPeakPoint_mapCentral_iff {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) (m : ℙ K (Dual K V) → ℕ) :
    IsBalancedPeakPoint (mapCentral e A) (m ∘ mapDual e.symm) ↔ IsBalancedPeakPoint A m := by
  simp only [isBalancedPeakPoint_iff, isBalancedMulti_mapCentral_iff,
    multiExponents_mapCentral, card_mapCentral]

/-- Over any field `K`, the three-line arrangement `{x = 0, y = 0, x - y = 0}` with constant
multiplicity `1` is a balanced peak point of cardinality `3`. -/
theorem exists_isBalancedPeakPoint_threeLines (K : Type*) [Field K] :
    ∃ (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (m : ℙ K (Dual K (Fin 2 → K)) → ℕ),
      A.card = 3 ∧ IsBalancedPeakPoint A m := by
  obtain ⟨A, m, hcard, hbal, hexp⟩ := exists_isBalancedMulti_threeLines K
  refine ⟨A, m, hcard, hbal, 1, 2, hexp, ?_⟩
  omega

end PeakPoints

/-! ### 3. Open conjectures in hyperplane arrangement theory -/

section Conjectures

private lemma subsingleton_flat_empty (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Subsingleton (Flat (∅ : Finset (ℙ K (Dual K V)))) :=
  ⟨fun X Y ↦ Flat.ext (by
    obtain ⟨S₁, hS₁, hX⟩ := mem_flatFinset_iff.mp X.subspace_mem_flatFinset
    obtain ⟨S₂, hS₂, hY⟩ := mem_flatFinset_iff.mp Y.subspace_mem_flatFinset
    rw [Finset.subset_empty.mp hS₁, center_empty] at hX
    rw [Finset.subset_empty.mp hS₂, center_empty] at hY
    exact hX.symm.trans hY)⟩

private def flatProdEmptyOrderIso {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (A₁ : Finset (ℙ K (Dual K V₁))) :
    Flat A₁ × Flat (∅ : Finset (ℙ K (Dual K V₂))) ≃o Flat A₁ where
  toFun p := p.1
  invFun x := (x, ⊥)
  left_inv p := by
    have := subsingleton_flat_empty K V₂
    exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_rel_iff' := by
    intro p q
    have := subsingleton_flat_empty K V₂
    have hpq : p.2 ≤ q.2 := le_of_eq (Subsingleton.elim p.2 q.2)
    exact ⟨fun h ↦ ⟨h, hpq⟩, fun h ↦ h.1⟩

private def flatEmptyProdOrderIso {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (A₂ : Finset (ℙ K (Dual K V₂))) :
    Flat (∅ : Finset (ℙ K (Dual K V₁))) × Flat A₂ ≃o Flat A₂ where
  toFun p := p.2
  invFun y := (⊥, y)
  left_inv p := by
    have := subsingleton_flat_empty K V₁
    exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro p q
    have := subsingleton_flat_empty K V₁
    have hpq : p.1 ≤ q.1 := le_of_eq (Subsingleton.elim p.1 q.1)
    exact ⟨fun h ↦ ⟨hpq, h⟩, fun h ↦ h.2⟩

private lemma isFreeCentral_empty_prodCentral_iff {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    (A₂ : Finset (ℙ K (Dual K V₂))) :
    IsFreeCentral (prodCentral (∅ : Finset (ℙ K (Dual K V₁))) A₂) ↔ IsFreeCentral A₂ := by
  let sw : (V₁ × V₂) ≃ₗ[K] (V₂ × V₁) :=
    { toFun := Prod.swap
      invFun := Prod.swap
      left_inv := Prod.swap_swap
      right_inv := Prod.swap_swap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap : mapCentral sw (prodCentral (∅ : Finset (ℙ K (Dual K V₁))) A₂) =
      prodCentral A₂ (∅ : Finset (ℙ K (Dual K V₁))) := by
    ext H
    simp only [mem_mapCentral_iff_exists, mem_prodCentral_iff]
    constructor
    · rintro ⟨H', hH', rfl⟩
      rcases hH' with ⟨H₁, hH₁, _⟩ | ⟨H₂, hH₂, rfl⟩
      · exact False.elim (Finset.notMem_empty H₁ hH₁)
      · refine Or.inl ⟨H₂, hH₂, hyperplane_injective ?_⟩
        rw [hyperplane_mapDual, hyperplane_inrDual, hyperplane_inlDual]
        ext ⟨v₂, v₁⟩
        simp [sw]
    · rintro (⟨H₂, hH₂, rfl⟩ | ⟨H₁, hH₁, _⟩)
      · refine ⟨inrDual H₂, Or.inr ⟨H₂, hH₂, rfl⟩, hyperplane_injective ?_⟩
        rw [hyperplane_mapDual, hyperplane_inrDual, hyperplane_inlDual]
        ext ⟨v₂, v₁⟩
        simp [sw]
      · exact False.elim (Finset.notMem_empty H₁ hH₁)
  rw [← isFreeCentral_mapCentral_iff sw, hmap, isFreeCentral_prodCentral_empty_iff]

/-- Coordinate-free formulation of Terao's conjecture across arbitrary finite-dimensional
`K`-vector spaces `V₁, V₂ : Type (max u v)`. -/
theorem teraoConjecture_iff_central.{u, v} (K : Type u) [Field K] :
    TeraoConjecture K ↔
      ∀ {V₁ V₂ : Type (max u v)} [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
        [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
        (A₁ : Finset (ℙ K (Dual K V₁))) (A₂ : Finset (ℙ K (Dual K V₂))),
        Nonempty (Flat A₁ ≃o Flat A₂) → (IsFreeCentral A₁ ↔ IsFreeCentral A₂) := by
  constructor
  · intro hT V₁ V₂ _ _ _ _ _ _ A₁ A₂ ⟨φ⟩
    let B₁ : Finset (ℙ K (Dual K (V₁ × V₂))) := prodCentral A₁ ∅
    let B₂ : Finset (ℙ K (Dual K (V₁ × V₂))) := prodCentral ∅ A₂
    let e : (V₁ × V₂) ≃ₗ[K] (Fin (finrank K (V₁ × V₂)) → K) :=
      (Module.finBasis K (V₁ × V₂)).equivFun
    have hisoB : Flat B₁ ≃o Flat B₂ :=
      (flatOrderIsoProdCentral A₁ (∅ : Finset (ℙ K (Dual K V₂)))).trans
        ((flatProdEmptyOrderIso A₁).trans
          (φ.trans ((flatEmptyProdOrderIso A₂).symm.trans
            (flatOrderIsoProdCentral (∅ : Finset (ℙ K (Dual K V₁))) A₂).symm)))
    have hisoCoord : Nonempty (Flat (mapCentral e B₁) ≃o Flat (mapCentral e B₂)) :=
      ⟨(flatOrderIsoMapCentral e B₁).symm.trans (hisoB.trans (flatOrderIsoMapCentral e B₂))⟩
    have hfreeB : IsFreeCentral (mapCentral e B₁) ↔ IsFreeCentral (mapCentral e B₂) :=
      (teraoConjectureOn_iff K _).mp
        ((teraoConjecture_iff K).mp hT (finrank K (V₁ × V₂)))
        (mapCentral e B₁) (mapCentral e B₂) hisoCoord
    rw [isFreeCentral_mapCentral_iff e B₁, isFreeCentral_mapCentral_iff e B₂,
      isFreeCentral_prodCentral_empty_iff A₁,
      isFreeCentral_empty_prodCentral_iff A₂] at hfreeB
    exact hfreeB
  · intro hC
    rw [teraoConjecture_iff]
    intro d
    rw [teraoConjectureOn_iff]
    intro A₁ A₂ ⟨φ⟩
    let e : ULift.{v} (Fin d → K) ≃ₗ[K] (Fin d → K) := ULift.moduleEquiv
    let iso : Flat (mapCentral e.symm A₁) ≃o Flat (mapCentral e.symm A₂) :=
      (flatOrderIsoMapCentral e.symm A₁).symm.trans (φ.trans (flatOrderIsoMapCentral e.symm A₂))
    have hfree : IsFreeCentral (mapCentral e.symm A₁) ↔ IsFreeCentral (mapCentral e.symm A₂) :=
      @hC (ULift.{v} (Fin d → K)) (ULift.{v} (Fin d → K)) _ _ _ _ _ _
        (mapCentral e.symm A₁) (mapCentral e.symm A₂) ⟨iso⟩
    rwa [isFreeCentral_mapCentral_iff e.symm A₁,
      isFreeCentral_mapCentral_iff e.symm A₂] at hfree

/-- Coordinate-space formulation of Terao's conjecture across arbitrary dimensions
`ℓ₁, ℓ₂ : ℕ`. -/
theorem teraoConjecture_iff_coord (K : Type*) [Field K] :
    TeraoConjecture K ↔
      ∀ {ℓ₁ ℓ₂ : ℕ} (A₁ : Finset (ℙ K (Dual K (Fin ℓ₁ → K))))
        (A₂ : Finset (ℙ K (Dual K (Fin ℓ₂ → K)))),
        Nonempty (Flat A₁ ≃o Flat A₂) → (IsFreeCoord A₁ ↔ IsFreeCoord A₂) := by
  rw [teraoConjecture_iff_central.{_, 0} K]
  constructor
  · intro hC ℓ₁ ℓ₂ A₁ A₂ hiso
    rw [← isFreeCentral_coord_iff, ← isFreeCentral_coord_iff]
    exact hC A₁ A₂ hiso
  · intro hCoord V₁ V₂ _ _ _ _ _ _ A₁ A₂ ⟨φ⟩
    let e₁ : V₁ ≃ₗ[K] (Fin (finrank K V₁) → K) := (Module.finBasis K V₁).equivFun
    let e₂ : V₂ ≃ₗ[K] (Fin (finrank K V₂) → K) := (Module.finBasis K V₂).equivFun
    have hiso : Nonempty (Flat (mapCentral e₁ A₁) ≃o Flat (mapCentral e₂ A₂)) :=
      ⟨(flatOrderIsoMapCentral e₁ A₁).symm.trans (φ.trans (flatOrderIsoMapCentral e₂ A₂))⟩
    rw [isFreeCentral_iff_of_equiv e₁ A₁, isFreeCentral_iff_of_equiv e₂ A₂]
    exact hCoord (mapCentral e₁ A₁) (mapCentral e₂ A₂) hiso


/-- **Coxeter `B₂` Non-Peak-Point Conjecture**: over a field `K` of characteristic zero,
every balanced even-size multiplicity `m` on `coxeterB2Arrangement K` satisfying
`3 ≤ m H ≤ |m| / 2 - 3` for all `H ∈ coxeterB2Arrangement K` and
`4 ≤ min |m(H_x) - m(H_y)| |m(H_{x-y}) - m(H_{x+y})|` is not a balanced peak point. -/
def CoxeterB2NonPeakConjecture (K : Type*) [Field K] : Prop :=
  ringChar K = 0 →
    ∀ m : ℙ K (Dual K (Fin 2 → K)) → ℕ,
      IsBalancedMulti (coxeterB2Arrangement K) m →
      Even (∑ H ∈ coxeterB2Arrangement K, m H) →
      (∀ H ∈ coxeterB2Arrangement K,
        3 ≤ m H ∧ m H ≤ (∑ J ∈ coxeterB2Arrangement K, m J) / 2 - 3) →
      4 ≤ min (Int.natAbs ((m (coxeterB2LineX K) : ℤ) - m (coxeterB2LineY K)))
        (Int.natAbs ((m (coxeterB2LineXSubY K) : ℤ) - m (coxeterB2LineXAddY K))) →
      ¬ IsBalancedPeakPoint (coxeterB2Arrangement K) m

lemma coxeterB2NonPeakConjecture_def (K : Type*) [Field K] :
    CoxeterB2NonPeakConjecture K ↔
      ringChar K = 0 →
        ∀ m : ℙ K (Dual K (Fin 2 → K)) → ℕ,
          IsBalancedMulti (coxeterB2Arrangement K) m →
          Even (∑ H ∈ coxeterB2Arrangement K, m H) →
          (∀ H ∈ coxeterB2Arrangement K,
            3 ≤ m H ∧ m H ≤ (∑ J ∈ coxeterB2Arrangement K, m J) / 2 - 3) →
          4 ≤ min (Int.natAbs ((m (coxeterB2LineX K) : ℤ) - m (coxeterB2LineY K)))
            (Int.natAbs ((m (coxeterB2LineXSubY K) : ℤ) - m (coxeterB2LineXAddY K))) →
          ¬ IsBalancedPeakPoint (coxeterB2Arrangement K) m := Iff.rfl

theorem coxeterB2NonPeakConjecture_iff (K : Type*) [Field K] :
    CoxeterB2NonPeakConjecture K ↔
      ringChar K = 0 →
        ∀ m : ℙ K (Dual K (Fin 2 → K)) → ℕ,
          IsBalancedMulti (coxeterB2Arrangement K) m →
          Even (∑ H ∈ coxeterB2Arrangement K, m H) →
          (∀ H ∈ coxeterB2Arrangement K,
            3 ≤ m H ∧ m H ≤ (∑ J ∈ coxeterB2Arrangement K, m J) / 2 - 3) →
          4 ≤ min (Int.natAbs ((m (coxeterB2LineX K) : ℤ) - m (coxeterB2LineY K)))
            (Int.natAbs ((m (coxeterB2LineXSubY K) : ℤ) - m (coxeterB2LineXAddY K))) →
          ¬ IsBalancedPeakPoint (coxeterB2Arrangement K) m := Iff.rfl

/-- Non-vacuity witness for `CoxeterB2NonPeakConjecture`: over any field `K` of characteristic
zero, the multiplicity `(3, 7, 4, 8)` of total size `22` on `coxeterB2Arrangement K` satisfies
all hypotheses of `CoxeterB2NonPeakConjecture K`. -/
theorem exists_coxeterB2NonPeakHypotheses (K : Type*) [Field K] [CharZero K] :
    ringChar K = 0 ∧
      ∃ m : ℙ K (Dual K (Fin 2 → K)) → ℕ,
        IsBalancedMulti (coxeterB2Arrangement K) m ∧
        Even (∑ H ∈ coxeterB2Arrangement K, m H) ∧
        (∀ H ∈ coxeterB2Arrangement K,
          3 ≤ m H ∧ m H ≤ (∑ J ∈ coxeterB2Arrangement K, m J) / 2 - 3) ∧
        4 ≤ min (Int.natAbs ((m (coxeterB2LineX K) : ℤ) - m (coxeterB2LineY K)))
          (Int.natAbs ((m (coxeterB2LineXSubY K) : ℤ) - m (coxeterB2LineXAddY K))) := by
  classical
  have hchar : ringChar K = 0 := ringChar.eq_zero
  have hp : ringChar K ≠ 2 := by omega
  let m : ℙ K (Dual K (Fin 2 → K)) → ℕ := fun H ↦
    if H = coxeterB2LineX K then 3
    else if H = coxeterB2LineY K then 7
    else if H = coxeterB2LineXSubY K then 4
    else if H = coxeterB2LineXAddY K then 8
    else 0
  have hmx : m (coxeterB2LineX K) = 3 := by simp [m]
  have hmy : m (coxeterB2LineY K) = 7 := by simp [m, (coxeterB2LineX_ne_Y K).symm]
  have hmsub : m (coxeterB2LineXSubY K) = 4 := by
    simp [m, (coxeterB2LineX_ne_XSubY K).symm, (coxeterB2LineY_ne_XSubY K).symm]
  have hmadd : m (coxeterB2LineXAddY K) = 8 := by
    simp [m, (coxeterB2LineX_ne_XAddY K).symm, (coxeterB2LineY_ne_XAddY K).symm,
      (coxeterB2LineXSubY_ne_XAddY K hp).symm]
  have hsum : ∑ H ∈ coxeterB2Arrangement K, m H = 22 := by
    rw [sum_coxeterB2Arrangement K hp m, hmx, hmy, hmsub, hmadd]
  refine ⟨hchar, m, ?_, ?_, ?_, ?_⟩
  · rw [isBalancedMulti_iff]
    intro H hH
    rw [hsum]
    rcases (mem_coxeterB2Arrangement_iff K H).mp hH with rfl | rfl | rfl | rfl
    · rw [hmx]; omega
    · rw [hmy]; omega
    · rw [hmsub]; omega
    · rw [hmadd]; omega
  · rw [hsum]
    exact ⟨11, rfl⟩
  · intro H hH
    rw [hsum]
    rcases (mem_coxeterB2Arrangement_iff K H).mp hH with rfl | rfl | rfl | rfl
    · rw [hmx]; omega
    · rw [hmy]; omega
    · rw [hmsub]; omega
    · rw [hmadd]; omega
  · rw [hmx, hmy, hmsub, hmadd]
    decide

end Conjectures

end HyperplaneArrangement
