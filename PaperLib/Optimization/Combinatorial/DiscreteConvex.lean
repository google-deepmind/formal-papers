module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Convex Analysis: M-Convexity, M$^\natural$-Convexity, and Generalized Matroids

This module develops foundational structures and theorems of Murota's discrete convex analysis
over integer lattices `E → ℤ` and finite set families `Finset α`:

- **Lattice vectors, supports, effective domains, and indicators**: positive supports `posSupp`,
  effective domains `effDom` for functions `(E → ℤ) → WithTop ℝ`, unit coordinate vectors
  `singleVec`, characteristic vectors `charVec` of finite sets, integer inner products `intDot`,
  the $\ell_1$-norm `l1Norm` with unit-exchange decrement identities (`l1Norm_sub_step_one`,
  `l1Norm_sub_step_two`), and `{0, +∞}` set indicators `indicatorTop`.
- **M-convex and M$^\natural$-convex functions and sets**: `IsMConvex`, `IsMNatConvex`,
  `IsMConvexSet`, and `IsMNatConvexSet`, the hierarchy `IsMConvex.isMNatConvex`, effective-domain
  inheritance (`IsMConvex.isMConvexSet_effDom`, `IsMNatConvex.isMNatConvexSet_effDom`), constant-sum
  hyperplane localization of M-convex sets (`IsMConvexSet.sum_eq`), invariance under real linear
  perturbations (`IsMConvex.add_linear`, `IsMNatConvex.add_linear`), M-convexity and
  M$^\natural$-convexity of global minimizer sets (`IsMConvex.isMConvexSet_argMinSet`,
  `IsMNatConvex.isMNatConvexSet_argMinSet`), and face restriction to linear-minimizer sets
  (`IsMConvex.restrict_argMinLinear`, `IsMNatConvex.restrict_argMinLinear`).
- **Matroid base families and generalized matroids (g-matroids)**: `IsMatroidBaseFamily` and
  `IsGMatroid`, the inclusion `IsMatroidBaseFamily.isGMatroid`, g-matroid structure of category
  cardinal-box families (`isGMatroid_categoryBox`), and the characteristic-vector bridge showing
  that `{0, 1}` indicator images of g-matroids are M$^\natural$-convex sets
  (`isMNatConvexSet_image_charVec_of_isGMatroid`).
- **Non-vacuity and separation witnesses on `Fin 2 → ℤ`**: an explicit M-convex base family on
  `Fin 2 → ℤ`, an M$^\natural$-convex set that is not M-convex
  (`exists_isMNatConvex_not_isMConvex_fin_two`), and a two-point diagonal set that fails
  M$^\natural$-convexity (`exists_not_isMNatConvex_fin_two`).

## Main declarations

- `DiscreteConvex.posSupp`, `DiscreteConvex.effDom`, `DiscreteConvex.singleVec`,
  `DiscreteConvex.charVec`, `DiscreteConvex.intDot`, `DiscreteConvex.l1Norm`,
  `DiscreteConvex.l1Norm_sub_step_two`, `DiscreteConvex.indicatorTop`.
- `DiscreteConvex.IsMConvex`, `DiscreteConvex.IsMNatConvex`, `DiscreteConvex.IsMConvexSet`,
  `DiscreteConvex.IsMNatConvexSet`, `DiscreteConvex.IsMConvex.isMNatConvex`,
  `DiscreteConvex.IsMConvex.isMConvexSet_effDom`,
  `DiscreteConvex.IsMNatConvex.isMNatConvexSet_effDom`, `DiscreteConvex.IsMConvexSet.sum_eq`,
  `DiscreteConvex.IsMConvex.add_linear`, `DiscreteConvex.IsMNatConvex.add_linear`,
  `DiscreteConvex.argMinSet`, `DiscreteConvex.IsMConvex.isMConvexSet_argMinSet`,
  `DiscreteConvex.IsMNatConvex.isMNatConvexSet_argMinSet`, `DiscreteConvex.restrictTop`,
  `DiscreteConvex.linearArgMinOn`, `DiscreteConvex.IsMConvex.restrict_argMinLinear`,
  `DiscreteConvex.IsMNatConvex.restrict_argMinLinear`.
- `DiscreteConvex.IsMatroidBaseFamily`, `DiscreteConvex.IsGMatroid`,
  `DiscreteConvex.IsMatroidBaseFamily.isGMatroid`, `DiscreteConvex.categoryBoxFamily`,
  `DiscreteConvex.isGMatroid_categoryBox`,
  `DiscreteConvex.isMNatConvexSet_image_charVec_of_isGMatroid`.
- `DiscreteConvex.isMConvexSet_basis_fin_two`,
  `DiscreteConvex.exists_isMNatConvex_not_isMConvex_fin_two`,
  `DiscreteConvex.exists_not_isMNatConvex_fin_two`.

## References

* Ellen H. Fukuda, Satoru Iwata, Itsuki Nakagawa, *Biobjective optimization with M-convex
  functions*, arXiv:2507.23423 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DiscreteConvex

/-! ### Lattice vectors, supports, effective domains, and indicators -/

section LatticePrimitives

variable {E : Type*}

/-- The positive support `{e | 0 < x e}` of an integer lattice vector `x : E → ℤ`. -/
def posSupp (x : E → ℤ) : Set E := {e | 0 < x e}

/-- Definitional equality for `DiscreteConvex.posSupp`. -/
theorem posSupp_def (x : E → ℤ) : posSupp x = {e | 0 < x e} := rfl

/-- Membership characterization for `posSupp x`. -/
@[simp, grind =]
theorem mem_posSupp_iff {x : E → ℤ} {e : E} : e ∈ posSupp x ↔ 0 < x e := Iff.rfl

/-- Positive support of a difference `x - y`: `u ∈ posSupp (x - y) ↔ y u < x u`. -/
theorem posSupp_sub_iff {x y : E → ℤ} {u : E} : u ∈ posSupp (x - y) ↔ y u < x u := by
  simp only [mem_posSupp_iff, Pi.sub_apply, sub_pos]

/-- The positive support of the zero vector is empty. -/
@[simp]
theorem posSupp_zero : posSupp (0 : E → ℤ) = ∅ := by
  ext e; simp

/-- The effective domain `{x | f x ≠ ⊤}` of a function `f : (E → ℤ) → WithTop ℝ`. -/
def effDom (f : (E → ℤ) → WithTop ℝ) : Set (E → ℤ) := {x | f x ≠ ⊤}

/-- Definitional equality for `DiscreteConvex.effDom`. -/
theorem effDom_def (f : (E → ℤ) → WithTop ℝ) : effDom f = {x | f x ≠ ⊤} := rfl

/-- Membership characterization for `effDom f`. -/
@[simp, grind =]
theorem mem_effDom_iff {f : (E → ℤ) → WithTop ℝ} {x : E → ℤ} : x ∈ effDom f ↔ f x ≠ ⊤ := Iff.rfl

/-- A point outside `effDom f` takes the value `⊤`. -/
theorem notMem_effDom_iff {f : (E → ℤ) → WithTop ℝ} {x : E → ℤ} : x ∉ effDom f ↔ f x = ⊤ :=
  not_not

/-- Every point `x ∈ effDom f` has a finite real value `f x = (r : WithTop ℝ)`. -/
theorem exists_coe_of_mem_effDom {f : (E → ℤ) → WithTop ℝ} {x : E → ℤ} (hx : x ∈ effDom f) :
    ∃ r : ℝ, f x = (r : WithTop ℝ) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hx
  exact ⟨r, hr.symm⟩

/-- The `u`-th standard unit basis vector `Pi.single u 1 : E → ℤ`. -/
def singleVec [DecidableEq E] (u : E) : E → ℤ := Pi.single u 1

/-- Definitional equality for `DiscreteConvex.singleVec`. -/
theorem singleVec_def [DecidableEq E] (u : E) : singleVec u = Pi.single u 1 := rfl

/-- Evaluating `singleVec u` at `u` yields `1`. -/
@[simp]
theorem singleVec_apply_self [DecidableEq E] (u : E) : singleVec u u = 1 :=
  Pi.single_eq_same u 1

/-- Evaluating `singleVec u` at `e ≠ u` yields `0`. -/
@[simp]
theorem singleVec_apply_of_ne [DecidableEq E] {u e : E} (h : e ≠ u) : singleVec u e = 0 :=
  Pi.single_eq_of_ne h 1

/-- Conditional coordinate formula for `singleVec u`. -/
theorem singleVec_apply [DecidableEq E] (u e : E) :
    singleVec u e = if e = u then 1 else 0 := by
  by_cases h : e = u <;> simp [h]

/-- The positive support of `singleVec u` is `{u}`. -/
@[simp]
theorem posSupp_singleVec [DecidableEq E] (u : E) : posSupp (singleVec u) = {u} := by
  ext e
  by_cases he : e = u <;> simp [he]

/-- The `{0, 1}` characteristic vector of a finite subset `S : Finset E`. -/
def charVec [DecidableEq E] (S : Finset E) : E → ℤ := fun e ↦ if e ∈ S then 1 else 0

/-- Definitional equality for `DiscreteConvex.charVec`. -/
theorem charVec_def [DecidableEq E] (S : Finset E) :
    charVec S = fun e ↦ if e ∈ S then 1 else 0 := rfl

/-- Coordinate evaluation of `charVec S`. -/
@[simp, grind =]
theorem charVec_apply [DecidableEq E] (S : Finset E) (e : E) :
    charVec S e = if e ∈ S then 1 else 0 := rfl

/-- The characteristic vector of the empty set is `0`. -/
@[simp]
theorem charVec_empty [DecidableEq E] : charVec (∅ : Finset E) = 0 := by
  ext e; simp

/-- The characteristic vector of a singleton `{u}` is `singleVec u`. -/
@[simp]
theorem charVec_singleton [DecidableEq E] (u : E) : charVec ({u} : Finset E) = singleVec u := by
  ext e; simp [singleVec_apply]

/-- Inserting a fresh element `u ∉ S` adds `singleVec u` to `charVec S`. -/
theorem charVec_insert [DecidableEq E] {S : Finset E} {u : E} (hu : u ∉ S) :
    charVec (insert u S) = charVec S + singleVec u := by
  ext e
  by_cases he : e = u
  · subst he; simp [hu]
  · simp [he]

/-- Erasing an element `u ∈ S` subtracts `singleVec u` from `charVec S`. -/
theorem charVec_erase [DecidableEq E] {S : Finset E} {u : E} (hu : u ∈ S) :
    charVec (S.erase u) = charVec S - singleVec u := by
  ext e
  by_cases he : e = u
  · subst he; simp [hu]
  · simp [he]

/-- Simultaneously erasing `u ∈ S` and inserting `v ∉ S` shifts `charVec S` by
`- singleVec u + singleVec v`. -/
theorem charVec_insert_erase [DecidableEq E] {S : Finset E} {u v : E} (hu : u ∈ S) (hv : v ∉ S) :
    charVec (insert v (S.erase u)) = charVec S - singleVec u + singleVec v := by
  have hv' : v ∉ S.erase u := fun h ↦ hv (Finset.mem_of_mem_erase h)
  rw [charVec_insert hv', charVec_erase hu]

/-- The positive support of `charVec S` is the carrier set `(S : Set E)`. -/
@[simp]
theorem posSupp_charVec [DecidableEq E] (S : Finset E) : posSupp (charVec S) = (S : Set E) := by
  ext e
  by_cases he : e ∈ S <;> simp [he]

/-- The positive support of `charVec A - charVec B` is the set difference `A \ B`. -/
@[simp]
theorem posSupp_charVec_sub_charVec [DecidableEq E] (A B : Finset E) :
    posSupp (charVec A - charVec B) = ((A \ B : Finset E) : Set E) := by
  ext e
  simp only [posSupp_sub_iff, charVec_apply, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> simp [hA, hB]

/-- Standard integer inner product `∑ e : E, c e * x e`. -/
def intDot [Fintype E] (c x : E → ℤ) : ℤ := ∑ e : E, c e * x e

/-- Definitional equality for `DiscreteConvex.intDot`. -/
theorem intDot_def [Fintype E] (c x : E → ℤ) : intDot c x = ∑ e : E, c e * x e := rfl

/-- Evaluation formula for `intDot c x`. -/
@[simp, grind =]
theorem intDot_apply [Fintype E] (c x : E → ℤ) : intDot c x = ∑ e : E, c e * x e := rfl

/-- Inner product with `0` on the right vanishes. -/
theorem intDot_zero_right [Fintype E] (c : E → ℤ) : intDot c 0 = 0 := by
  simp

/-- `intDot c` is additive in its second argument. -/
theorem intDot_add_right [Fintype E] (c x y : E → ℤ) :
    intDot c (x + y) = intDot c x + intDot c y := by
  simp only [intDot_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `intDot c` preserves subtraction in its second argument. -/
theorem intDot_sub_right [Fintype E] (c x y : E → ℤ) :
    intDot c (x - y) = intDot c x - intDot c y := by
  simp only [intDot_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `intDot c` is homogeneous under scalar multiplication in its second argument. -/
theorem intDot_smul_right [Fintype E] (c : E → ℤ) (a : ℤ) (x : E → ℤ) :
    intDot c (a • x) = a * intDot c x := by
  simp only [intDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Inner product with `singleVec u` selects `c u`. -/
theorem intDot_singleVec [Fintype E] [DecidableEq E] (c : E → ℤ) (u : E) :
    intDot c (singleVec u) = c u := by
  simp only [intDot_def, singleVec_def, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Inner product with `charVec S` sums `c e` over `e ∈ S`. -/
theorem intDot_charVec [Fintype E] [DecidableEq E] (c : E → ℤ) (S : Finset E) :
    intDot c (charVec S) = ∑ e ∈ S, c e := by
  simp only [intDot_def, charVec_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1
  ext e
  simp

/-- The $\ell_1$-norm `∑ e : E, |x e|` of an integer lattice vector `x : E → ℤ`. -/
def l1Norm [Fintype E] (x : E → ℤ) : ℤ := ∑ e : E, |x e|

/-- Definitional equality for `DiscreteConvex.l1Norm`. -/
theorem l1Norm_def [Fintype E] (x : E → ℤ) : l1Norm x = ∑ e : E, |x e| := rfl

/-- The $\ell_1$-norm is nonnegative. -/
theorem l1Norm_nonneg [Fintype E] (x : E → ℤ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell_1$-norm of `0` is `0`. -/
@[simp]
theorem l1Norm_zero [Fintype E] : l1Norm (0 : E → ℤ) = 0 := by
  simp [l1Norm_def]

/-- `l1Norm x = 0` if and only if `x = 0`. -/
theorem l1Norm_eq_zero_iff [Fintype E] {x : E → ℤ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [funext_iff]

/-- The $\ell_1$-norm is symmetric under negation. -/
theorem l1Norm_neg [Fintype E] (x : E → ℤ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def, abs_neg]

/-- Symmetry of the $\ell_1$-distance: `l1Norm (x - y) = l1Norm (y - x)`. -/
theorem l1Norm_sub_symm [Fintype E] (x y : E → ℤ) : l1Norm (x - y) = l1Norm (y - x) := by
  simpa [neg_sub] using l1Norm_neg (y - x)

/-- Stepping `y` toward `x` along `u ∈ posSupp (x - y)` decreases `l1Norm (y - x)` by `1`. -/
theorem l1Norm_sub_step_one [Fintype E] [DecidableEq E] {x y : E → ℤ} {u : E}
    (hu : u ∈ posSupp (x - y)) :
    l1Norm ((y + singleVec u) - x) = l1Norm (y - x) - 1 := by
  rw [posSupp_sub_iff] at hu
  simp only [l1Norm_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  have hrest :
      ∑ e ∈ Finset.univ.erase u, |(y + singleVec u - x) e| =
        ∑ e ∈ Finset.univ.erase u, |(y - x) e| := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heu : e ≠ u := (Finset.mem_erase.mp he).1
    simp [heu]
  rw [hrest]
  have hat : |(y + singleVec u - x) u| = |(y - x) u| - 1 := by
    simp only [Pi.sub_apply, Pi.add_apply, singleVec_apply_self]
    rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]
    omega
  omega

/-- Decreasing `y` at `v ∈ posSupp (y - x)` decreases `l1Norm (y - x)` by `1`. -/
theorem l1Norm_sub_step_one_sub [Fintype E] [DecidableEq E] {x y : E → ℤ} {v : E}
    (hv : v ∈ posSupp (y - x)) :
    l1Norm ((y - singleVec v) - x) = l1Norm (y - x) - 1 := by
  rw [posSupp_sub_iff] at hv
  simp only [l1Norm_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hrest :
      ∑ e ∈ Finset.univ.erase v, |(y - singleVec v - x) e| =
        ∑ e ∈ Finset.univ.erase v, |(y - x) e| := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hev : e ≠ v := (Finset.mem_erase.mp he).1
    simp [hev]
  rw [hrest]
  have hat : |(y - singleVec v - x) v| = |(y - x) v| - 1 := by
    simp only [Pi.sub_apply, singleVec_apply_self]
    rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]
    omega
  omega

/-- A paired exchange `(u, v)` with `u ∈ posSupp (x - y)` and `v ∈ posSupp (y - x)` decreases
`l1Norm (y - x)` by `2`. -/
theorem l1Norm_sub_step_two [Fintype E] [DecidableEq E] {x y : E → ℤ} {u v : E}
    (hu : u ∈ posSupp (x - y)) (hv : v ∈ posSupp (y - x)) :
    l1Norm ((y + singleVec u - singleVec v) - x) = l1Norm (y - x) - 2 := by
  have hu' : y u < x u := posSupp_sub_iff.mp hu
  have hv' : x v < y v := posSupp_sub_iff.mp hv
  have huv : u ≠ v := by intro h; subst h; omega
  have hv_step : v ∈ posSupp ((y + singleVec u) - x) := by
    rw [posSupp_sub_iff]
    simp [huv.symm, hv']
  rw [l1Norm_sub_step_one_sub hv_step, l1Norm_sub_step_one hu]
  omega

/-- The `{0, ⊤}` indicator function of a set `S : Set (E → ℤ)` taking values in `WithTop ℝ`. -/
noncomputable def indicatorTop (S : Set (E → ℤ)) (x : E → ℤ) : WithTop ℝ := by
  classical exact if x ∈ S then (0 : WithTop ℝ) else ⊤

/-- Evaluation of `indicatorTop S` at a member `x ∈ S`. -/
@[simp]
theorem indicatorTop_of_mem {S : Set (E → ℤ)} {x : E → ℤ} (hx : x ∈ S) :
    indicatorTop S x = 0 := by
  dsimp only [indicatorTop]
  split_ifs
  rfl

/-- Evaluation of `indicatorTop S` outside `S`. -/
@[simp]
theorem indicatorTop_of_notMem {S : Set (E → ℤ)} {x : E → ℤ} (hx : x ∉ S) :
    indicatorTop S x = ⊤ := by
  dsimp only [indicatorTop]
  split_ifs
  rfl

/-- Definitional conditional formula for `DiscreteConvex.indicatorTop`. -/
theorem indicatorTop_def (S : Set (E → ℤ)) [DecidablePred (· ∈ S)] (x : E → ℤ) :
    indicatorTop S x = if x ∈ S then (0 : WithTop ℝ) else ⊤ := by
  dsimp only [indicatorTop]
  split_ifs <;> rfl

/-- The effective domain of `indicatorTop S` is `S`. -/
@[simp]
theorem effDom_indicatorTop (S : Set (E → ℤ)) : effDom (indicatorTop S) = S := by
  ext x
  by_cases hx : x ∈ S <;> simp [hx]

/-- `indicatorTop S x ≤ 0` holds if and only if `x ∈ S`. -/
@[simp]
theorem indicatorTop_le_zero_iff {S : Set (E → ℤ)} {x : E → ℤ} :
    indicatorTop S x ≤ 0 ↔ x ∈ S := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- A sum of two `indicatorTop` values is `≤ 0` if and only if both points lie in `S`. -/
theorem indicatorTop_add_indicatorTop_le_zero_iff {S : Set (E → ℤ)} {a b : E → ℤ} :
    indicatorTop S a + indicatorTop S b ≤ 0 ↔ a ∈ S ∧ b ∈ S := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

end LatticePrimitives

/-! ### M-convex and M$^\natural$-convex functions and sets -/

section MConvexFunctions

variable {E : Type*} [DecidableEq E]

/-- A function `f : (E → ℤ) → WithTop ℝ` is *M-convex* if its effective domain is nonempty and
for all `x, y ∈ effDom f` and `u ∈ posSupp (x - y)`, there exists `v ∈ posSupp (y - x)` satisfying
`f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v) ≤ f x + f y`. -/
def IsMConvex (f : (E → ℤ) → WithTop ℝ) : Prop :=
  (effDom f).Nonempty ∧
    ∀ x ∈ effDom f, ∀ y ∈ effDom f, ∀ u ∈ posSupp (x - y),
      ∃ v ∈ posSupp (y - x),
        f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v) ≤ f x + f y

/-- Definitional equality for `DiscreteConvex.IsMConvex`. -/
theorem isMConvex_def (f : (E → ℤ) → WithTop ℝ) :
    IsMConvex f ↔ (effDom f).Nonempty ∧
      ∀ x ∈ effDom f, ∀ y ∈ effDom f, ∀ u ∈ posSupp (x - y),
        ∃ v ∈ posSupp (y - x),
          f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v) ≤ f x + f y :=
  Iff.rfl

/-- Characterization of `IsMConvex f`. -/
@[simp, grind =]
theorem isMConvex_iff {f : (E → ℤ) → WithTop ℝ} :
    IsMConvex f ↔ (effDom f).Nonempty ∧
      ∀ x ∈ effDom f, ∀ y ∈ effDom f, ∀ u ∈ posSupp (x - y),
        ∃ v ∈ posSupp (y - x),
          f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v) ≤ f x + f y :=
  Iff.rfl

/-- A function `f : (E → ℤ) → WithTop ℝ` is *M$^\natural$-convex* if its effective domain is
nonempty and for all `x, y ∈ effDom f` and `u ∈ posSupp (x - y)`, either
`f (x - singleVec u) + f (y + singleVec u) ≤ f x + f y` or there exists `v ∈ posSupp (y - x)` with
`f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v) ≤ f x + f y`. -/
def IsMNatConvex (f : (E → ℤ) → WithTop ℝ) : Prop :=
  (effDom f).Nonempty ∧
    ∀ x ∈ effDom f, ∀ y ∈ effDom f, ∀ u ∈ posSupp (x - y),
      (f (x - singleVec u) + f (y + singleVec u) ≤ f x + f y) ∨
        (∃ v ∈ posSupp (y - x),
          f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v) ≤ f x + f y)

/-- Definitional equality for `DiscreteConvex.IsMNatConvex`. -/
theorem isMNatConvex_def (f : (E → ℤ) → WithTop ℝ) :
    IsMNatConvex f ↔ (effDom f).Nonempty ∧
      ∀ x ∈ effDom f, ∀ y ∈ effDom f, ∀ u ∈ posSupp (x - y),
        (f (x - singleVec u) + f (y + singleVec u) ≤ f x + f y) ∨
          (∃ v ∈ posSupp (y - x),
            f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v) ≤ f x + f y) :=
  Iff.rfl

/-- Characterization of `IsMNatConvex f`. -/
@[simp, grind =]
theorem isMNatConvex_iff {f : (E → ℤ) → WithTop ℝ} :
    IsMNatConvex f ↔ (effDom f).Nonempty ∧
      ∀ x ∈ effDom f, ∀ y ∈ effDom f, ∀ u ∈ posSupp (x - y),
        (f (x - singleVec u) + f (y + singleVec u) ≤ f x + f y) ∨
          (∃ v ∈ posSupp (y - x),
            f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v) ≤ f x + f y) :=
  Iff.rfl

/-- Every M-convex function is M$^\natural$-convex. -/
theorem IsMConvex.isMNatConvex {f : (E → ℤ) → WithTop ℝ} (hf : IsMConvex f) :
    IsMNatConvex f :=
  ⟨hf.1, fun x hx y hy u hu ↦ Or.inr (hf.2 x hx y hy u hu)⟩

/-- An M-convex function has nonempty effective domain. -/
theorem IsMConvex.effDom_nonempty {f : (E → ℤ) → WithTop ℝ} (hf : IsMConvex f) :
    (effDom f).Nonempty :=
  hf.1

/-- An M$^\natural$-convex function has nonempty effective domain. -/
theorem IsMNatConvex.effDom_nonempty {f : (E → ℤ) → WithTop ℝ} (hf : IsMNatConvex f) :
    (effDom f).Nonempty :=
  hf.1

/-- A set `S : Set (E → ℤ)` is *M-convex* if its `{0, ⊤}` indicator is M-convex. -/
def IsMConvexSet (S : Set (E → ℤ)) : Prop := IsMConvex (indicatorTop S)

/-- Definitional equality for `DiscreteConvex.IsMConvexSet`. -/
theorem isMConvexSet_def (S : Set (E → ℤ)) : IsMConvexSet S ↔ IsMConvex (indicatorTop S) :=
  Iff.rfl

/-- A set `S : Set (E → ℤ)` is *M$^\natural$-convex* if its `{0, ⊤}` indicator is
M$^\natural$-convex. -/
def IsMNatConvexSet (S : Set (E → ℤ)) : Prop := IsMNatConvex (indicatorTop S)

/-- Definitional equality for `DiscreteConvex.IsMNatConvexSet`. -/
theorem isMNatConvexSet_def (S : Set (E → ℤ)) :
    IsMNatConvexSet S ↔ IsMNatConvex (indicatorTop S) :=
  Iff.rfl

/-- Exchange characterization of `IsMConvexSet S`. -/
@[simp, grind =]
theorem isMConvexSet_iff {S : Set (E → ℤ)} :
    IsMConvexSet S ↔ S.Nonempty ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ posSupp (x - y),
        ∃ v ∈ posSupp (y - x),
          x - singleVec u + singleVec v ∈ S ∧ y + singleVec u - singleVec v ∈ S := by
  simp only [isMConvexSet_def, isMConvex_iff, effDom_indicatorTop]
  refine and_congr Iff.rfl ⟨fun h x hx y hy u hu ↦ ?_, fun h x hx y hy u hu ↦ ?_⟩
  · obtain ⟨v, hv, hle⟩ := h x hx y hy u hu
    rw [indicatorTop_of_mem hx, indicatorTop_of_mem hy, add_zero,
      indicatorTop_add_indicatorTop_le_zero_iff] at hle
    exact ⟨v, hv, hle⟩
  · obtain ⟨v, hv, hmem⟩ := h x hx y hy u hu
    refine ⟨v, hv, ?_⟩
    rw [indicatorTop_of_mem hx, indicatorTop_of_mem hy, add_zero,
      indicatorTop_add_indicatorTop_le_zero_iff]
    exact hmem

/-- Exchange characterization of `IsMNatConvexSet S`. -/
@[simp, grind =]
theorem isMNatConvexSet_iff {S : Set (E → ℤ)} :
    IsMNatConvexSet S ↔ S.Nonempty ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ posSupp (x - y),
        (x - singleVec u ∈ S ∧ y + singleVec u ∈ S) ∨
          (∃ v ∈ posSupp (y - x),
            x - singleVec u + singleVec v ∈ S ∧ y + singleVec u - singleVec v ∈ S) := by
  simp only [isMNatConvexSet_def, isMNatConvex_iff, effDom_indicatorTop]
  refine and_congr Iff.rfl ⟨fun h x hx y hy u hu ↦ ?_, fun h x hx y hy u hu ↦ ?_⟩
  · rcases h x hx y hy u hu with hleft | ⟨v, hv, hright⟩
    · rw [indicatorTop_of_mem hx, indicatorTop_of_mem hy, add_zero,
        indicatorTop_add_indicatorTop_le_zero_iff] at hleft
      exact Or.inl hleft
    · rw [indicatorTop_of_mem hx, indicatorTop_of_mem hy, add_zero,
        indicatorTop_add_indicatorTop_le_zero_iff] at hright
      exact Or.inr ⟨v, hv, hright⟩
  · rcases h x hx y hy u hu with hleft | ⟨v, hv, hright⟩
    · left
      rw [indicatorTop_of_mem hx, indicatorTop_of_mem hy, add_zero,
        indicatorTop_add_indicatorTop_le_zero_iff]
      exact hleft
    · right
      refine ⟨v, hv, ?_⟩
      rw [indicatorTop_of_mem hx, indicatorTop_of_mem hy, add_zero,
        indicatorTop_add_indicatorTop_le_zero_iff]
      exact hright

/-- Every M-convex set is M$^\natural$-convex. -/
theorem IsMConvexSet.isMNatConvexSet {S : Set (E → ℤ)} (hS : IsMConvexSet S) :
    IsMNatConvexSet S :=
  hS.isMNatConvex

/-- Every M-convex set is nonempty. -/
theorem IsMConvexSet.nonempty {S : Set (E → ℤ)} (hS : IsMConvexSet S) : S.Nonempty :=
  (isMConvexSet_iff.mp hS).1

/-- Every M$^\natural$-convex set is nonempty. -/
theorem IsMNatConvexSet.nonempty {S : Set (E → ℤ)} (hS : IsMNatConvexSet S) : S.Nonempty :=
  (isMNatConvexSet_iff.mp hS).1

end MConvexFunctions

section NonDecidableHelpers

variable {E : Type*}

private theorem mem_effDom_both_of_add_le {f : (E → ℤ) → WithTop ℝ} {a b x y : E → ℤ}
    (hx : x ∈ effDom f) (hy : y ∈ effDom f) (hle : f a + f b ≤ f x + f y) :
    a ∈ effDom f ∧ b ∈ effDom f := by
  have hxy : f x + f y ≠ ⊤ := WithTop.add_ne_top.mpr ⟨hx, hy⟩
  refine ⟨fun ha ↦ hxy ?_, fun hb ↦ hxy ?_⟩
  · rw [ha, WithTop.top_add] at hle
    exact top_unique hle
  · rw [hb, WithTop.add_top] at hle
    exact top_unique hle

private theorem effDom_add_realDot [Fintype E] (f : (E → ℤ) → WithTop ℝ) (c : E → ℝ) :
    effDom (fun x ↦ f x + ((∑ e : E, c e * (x e : ℝ) : ℝ) : WithTop ℝ)) = effDom f := by
  ext x
  simp [mem_effDom_iff]

/-- The set of global minimizers of `f : (E → ℤ) → WithTop ℝ` within its effective domain. -/
def argMinSet (f : (E → ℤ) → WithTop ℝ) : Set (E → ℤ) :=
  {x ∈ effDom f | ∀ y ∈ effDom f, f x ≤ f y}

/-- Definitional equality for `DiscreteConvex.argMinSet`. -/
theorem argMinSet_def (f : (E → ℤ) → WithTop ℝ) :
    argMinSet f = {x ∈ effDom f | ∀ y ∈ effDom f, f x ≤ f y} := rfl

/-- Membership characterization for `argMinSet f`. -/
@[simp, grind =]
theorem mem_argMinSet_iff {f : (E → ℤ) → WithTop ℝ} {x : E → ℤ} :
    x ∈ argMinSet f ↔ x ∈ effDom f ∧ ∀ y ∈ effDom f, f x ≤ f y :=
  Iff.rfl

private theorem mem_argMinSet_both_of_add_le {f : (E → ℤ) → WithTop ℝ} {a b x y : E → ℤ}
    (hx : x ∈ argMinSet f) (hy : y ∈ argMinSet f) (hle : f a + f b ≤ f x + f y) :
    a ∈ argMinSet f ∧ b ∈ argMinSet f := by
  have ⟨ha_dom, hb_dom⟩ := mem_effDom_both_of_add_le hx.1 hy.1 hle
  obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hx.1
  obtain ⟨ry, hry⟩ := exists_coe_of_mem_effDom hy.1
  obtain ⟨ra, hra⟩ := exists_coe_of_mem_effDom ha_dom
  obtain ⟨rb, hrb⟩ := exists_coe_of_mem_effDom hb_dom
  have hxa : rx ≤ ra := WithTop.coe_le_coe.mp (hrx ▸ hra ▸ hx.2 a ha_dom)
  have hyb : ry ≤ rb := WithTop.coe_le_coe.mp (hry ▸ hrb ▸ hy.2 b hb_dom)
  have hab : ra + rb ≤ rx + ry := by
    rw [hra, hrb, hrx, hry, ← WithTop.coe_add, ← WithTop.coe_add] at hle
    exact WithTop.coe_le_coe.mp hle
  have hfa : f a = f x := by rw [hra, hrx]; congr 1; linarith
  have hfb : f b = f y := by rw [hrb, hry]; congr 1; linarith
  exact ⟨⟨ha_dom, fun z hz ↦ hfa ▸ hx.2 z hz⟩, ⟨hb_dom, fun z hz ↦ hfb ▸ hy.2 z hz⟩⟩

end NonDecidableHelpers

section MConvexDerived

variable {E : Type*} [DecidableEq E]

/-- The effective domain of an M-convex function is an M-convex set. -/
theorem IsMConvex.isMConvexSet_effDom {f : (E → ℤ) → WithTop ℝ} (hf : IsMConvex f) :
    IsMConvexSet (effDom f) := by
  rw [isMConvexSet_iff]
  refine ⟨hf.1, fun x hx y hy u hu ↦ ?_⟩
  obtain ⟨v, hv, hle⟩ := hf.2 x hx y hy u hu
  exact ⟨v, hv, mem_effDom_both_of_add_le hx hy hle⟩

/-- The effective domain of an M$^\natural$-convex function is an M$^\natural$-convex set. -/
theorem IsMNatConvex.isMNatConvexSet_effDom {f : (E → ℤ) → WithTop ℝ} (hf : IsMNatConvex f) :
    IsMNatConvexSet (effDom f) := by
  rw [isMNatConvexSet_iff]
  refine ⟨hf.1, fun x hx y hy u hu ↦ ?_⟩
  rcases hf.2 x hx y hy u hu with hleft | ⟨v, hv, hright⟩
  · exact Or.inl (mem_effDom_both_of_add_le hx hy hleft)
  · exact Or.inr ⟨v, hv, mem_effDom_both_of_add_le hx hy hright⟩

private theorem sum_eq_of_isMConvexSet_aux [Fintype E] {S : Set (E → ℤ)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ posSupp (x - y),
      ∃ v ∈ posSupp (y - x),
        x - singleVec u + singleVec v ∈ S ∧ y + singleVec u - singleVec v ∈ S)
    (n : ℕ) :
    ∀ x ∈ S, ∀ y ∈ S, l1Norm (x - y) ≤ (n : ℤ) → ∑ e : E, x e = ∑ e : E, y e := by
  induction n with
  | zero =>
    intro x _ y _ hle
    have h0 : l1Norm (x - y) = 0 := le_antisymm hle (l1Norm_nonneg _)
    have hxy : x = y := sub_eq_zero.mp (l1Norm_eq_zero_iff.mp h0)
    subst hxy
    rfl
  | succ m ih =>
    intro x hx y hy hle
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hex : ∃ e : E, x e ≠ y e := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      obtain ⟨e₀, he₀⟩ := hex
      rcases lt_or_gt_of_ne he₀ with hlt | hgt
      · have hu : e₀ ∈ posSupp (y - x) := posSupp_sub_iff.mpr hlt
        obtain ⟨v, hv, hy', hx'⟩ := hS y hy x hx e₀ hu
        let x₁ := x + singleVec e₀ - singleVec v
        have hstep : l1Norm (x₁ - y) = l1Norm (x - y) - 2 :=
          l1Norm_sub_step_two (x := y) (y := x) hu hv
        have hle' : l1Norm (x₁ - y) ≤ (m : ℤ) := by omega
        have hsum := ih x₁ hx' y hy hle'
        have hshift : ∑ e : E, x₁ e = ∑ e : E, x e := by
          simp only [x₁, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, singleVec_def, Finset.sum_pi_single', Finset.mem_univ,
            ↓reduceIte]
          ring
        linarith
      · have hu : e₀ ∈ posSupp (x - y) := posSupp_sub_iff.mpr hgt
        obtain ⟨v, hv, hx', hy'⟩ := hS x hx y hy e₀ hu
        let y₁ := y + singleVec e₀ - singleVec v
        have hstep : l1Norm (y₁ - x) = l1Norm (y - x) - 2 := l1Norm_sub_step_two hu hv
        have hsymm : l1Norm (x - y₁) = l1Norm (y - x) - 2 := by
          rw [l1Norm_sub_symm]; exact hstep
        have hsymm0 : l1Norm (y - x) = l1Norm (x - y) := l1Norm_sub_symm y x
        have hle' : l1Norm (x - y₁) ≤ (m : ℤ) := by omega
        have hsum := ih x hx y₁ hy' hle'
        have hshift : ∑ e : E, y₁ e = ∑ e : E, y e := by
          simp only [y₁, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, singleVec_def, Finset.sum_pi_single', Finset.mem_univ,
            ↓reduceIte]
          ring
        linarith

/-- Any two points of an M-convex set on a finite coordinate space have the same coordinate sum. -/
theorem IsMConvexSet.sum_eq [Fintype E] {S : Set (E → ℤ)} (hS : IsMConvexSet S)
    {x y : E → ℤ} (hx : x ∈ S) (hy : y ∈ S) :
    ∑ e : E, x e = ∑ e : E, y e :=
  sum_eq_of_isMConvexSet_aux (isMConvexSet_iff.mp hS).2 (l1Norm (x - y)).toNat x hx y hy
    (by have := l1Norm_nonneg (x - y); omega)

private theorem realDot_single_pair [Fintype E] (c : E → ℝ) (x y : E → ℤ) (u : E) :
    (∑ e : E, c e * ((x - singleVec u) e : ℝ)) + (∑ e : E, c e * ((y + singleVec u) e : ℝ)) =
      (∑ e : E, c e * (x e : ℝ)) + (∑ e : E, c e * (y e : ℝ)) := by
  simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private theorem realDot_double_pair [Fintype E] (c : E → ℝ) (x y : E → ℤ) (u v : E) :
    (∑ e : E, c e * ((x - singleVec u + singleVec v) e : ℝ)) +
        (∑ e : E, c e * ((y + singleVec u - singleVec v) e : ℝ)) =
      (∑ e : E, c e * (x e : ℝ)) + (∑ e : E, c e * (y e : ℝ)) := by
  simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Adding a real linear functional preserves M-convexity. -/
theorem IsMConvex.add_linear [Fintype E] {f : (E → ℤ) → WithTop ℝ} (hf : IsMConvex f)
    (c : E → ℝ) :
    IsMConvex (fun x ↦ f x + ((∑ e : E, c e * (x e : ℝ) : ℝ) : WithTop ℝ)) := by
  rw [isMConvex_iff, effDom_add_realDot]
  refine ⟨hf.1, fun x hx y hy u hu ↦ ?_⟩
  obtain ⟨v, hv, hle⟩ := hf.2 x hx y hy u hu
  refine ⟨v, hv, ?_⟩
  calc
    (f (x - singleVec u + singleVec v) +
        ((∑ e : E, c e * ((x - singleVec u + singleVec v) e : ℝ) : ℝ) : WithTop ℝ)) +
      (f (y + singleVec u - singleVec v) +
        ((∑ e : E, c e * ((y + singleVec u - singleVec v) e : ℝ) : ℝ) : WithTop ℝ))
      = (f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v)) +
          (((∑ e : E, c e * ((x - singleVec u + singleVec v) e : ℝ)) +
            (∑ e : E, c e * ((y + singleVec u - singleVec v) e : ℝ)) : ℝ) : WithTop ℝ) := by
          rw [add_add_add_comm, ← WithTop.coe_add]
    _ = (f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v)) +
          (((∑ e : E, c e * (x e : ℝ)) + (∑ e : E, c e * (y e : ℝ)) : ℝ) : WithTop ℝ) := by
          rw [realDot_double_pair]
    _ ≤ (f x + f y) +
          (((∑ e : E, c e * (x e : ℝ)) + (∑ e : E, c e * (y e : ℝ)) : ℝ) : WithTop ℝ) :=
          add_le_add_left hle _
    _ = (f x + ((∑ e : E, c e * (x e : ℝ) : ℝ) : WithTop ℝ)) +
          (f y + ((∑ e : E, c e * (y e : ℝ) : ℝ) : WithTop ℝ)) := by
          rw [WithTop.coe_add, add_add_add_comm]

/-- Adding a real linear functional preserves M$^\natural$-convexity. -/
theorem IsMNatConvex.add_linear [Fintype E] {f : (E → ℤ) → WithTop ℝ} (hf : IsMNatConvex f)
    (c : E → ℝ) :
    IsMNatConvex (fun x ↦ f x + ((∑ e : E, c e * (x e : ℝ) : ℝ) : WithTop ℝ)) := by
  rw [isMNatConvex_iff, effDom_add_realDot]
  refine ⟨hf.1, fun x hx y hy u hu ↦ ?_⟩
  rcases hf.2 x hx y hy u hu with hleft | ⟨v, hv, hright⟩
  · left
    calc
      (f (x - singleVec u) + ((∑ e : E, c e * ((x - singleVec u) e : ℝ) : ℝ) : WithTop ℝ)) +
        (f (y + singleVec u) + ((∑ e : E, c e * ((y + singleVec u) e : ℝ) : ℝ) : WithTop ℝ))
        = (f (x - singleVec u) + f (y + singleVec u)) +
            (((∑ e : E, c e * ((x - singleVec u) e : ℝ)) +
              (∑ e : E, c e * ((y + singleVec u) e : ℝ)) : ℝ) : WithTop ℝ) := by
            rw [add_add_add_comm, ← WithTop.coe_add]
      _ = (f (x - singleVec u) + f (y + singleVec u)) +
            (((∑ e : E, c e * (x e : ℝ)) + (∑ e : E, c e * (y e : ℝ)) : ℝ) : WithTop ℝ) := by
            rw [realDot_single_pair]
      _ ≤ (f x + f y) +
            (((∑ e : E, c e * (x e : ℝ)) + (∑ e : E, c e * (y e : ℝ)) : ℝ) : WithTop ℝ) :=
            add_le_add_left hleft _
      _ = (f x + ((∑ e : E, c e * (x e : ℝ) : ℝ) : WithTop ℝ)) +
            (f y + ((∑ e : E, c e * (y e : ℝ) : ℝ) : WithTop ℝ)) := by
            rw [WithTop.coe_add, add_add_add_comm]
  · right
    refine ⟨v, hv, ?_⟩
    calc
      (f (x - singleVec u + singleVec v) +
          ((∑ e : E, c e * ((x - singleVec u + singleVec v) e : ℝ) : ℝ) : WithTop ℝ)) +
        (f (y + singleVec u - singleVec v) +
          ((∑ e : E, c e * ((y + singleVec u - singleVec v) e : ℝ) : ℝ) : WithTop ℝ))
        = (f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v)) +
            (((∑ e : E, c e * ((x - singleVec u + singleVec v) e : ℝ)) +
              (∑ e : E, c e * ((y + singleVec u - singleVec v) e : ℝ)) : ℝ) : WithTop ℝ) := by
            rw [add_add_add_comm, ← WithTop.coe_add]
      _ = (f (x - singleVec u + singleVec v) + f (y + singleVec u - singleVec v)) +
            (((∑ e : E, c e * (x e : ℝ)) + (∑ e : E, c e * (y e : ℝ)) : ℝ) : WithTop ℝ) := by
            rw [realDot_double_pair]
      _ ≤ (f x + f y) +
            (((∑ e : E, c e * (x e : ℝ)) + (∑ e : E, c e * (y e : ℝ)) : ℝ) : WithTop ℝ) :=
            add_le_add_left hright _
      _ = (f x + ((∑ e : E, c e * (x e : ℝ) : ℝ) : WithTop ℝ)) +
            (f y + ((∑ e : E, c e * (y e : ℝ) : ℝ) : WithTop ℝ)) := by
            rw [WithTop.coe_add, add_add_add_comm]

/-- When nonempty, the global minimizer set of an M-convex function is M-convex. -/
theorem IsMConvex.isMConvexSet_argMinSet {f : (E → ℤ) → WithTop ℝ} (hf : IsMConvex f)
    (hne : (argMinSet f).Nonempty) :
    IsMConvexSet (argMinSet f) := by
  rw [isMConvexSet_iff]
  refine ⟨hne, fun x hx y hy u hu ↦ ?_⟩
  obtain ⟨v, hv, hle⟩ := hf.2 x hx.1 y hy.1 u hu
  exact ⟨v, hv, mem_argMinSet_both_of_add_le hx hy hle⟩

/-- When nonempty, the global minimizer set of an M$^\natural$-convex function is
M$^\natural$-convex. -/
theorem IsMNatConvex.isMNatConvexSet_argMinSet {f : (E → ℤ) → WithTop ℝ} (hf : IsMNatConvex f)
    (hne : (argMinSet f).Nonempty) :
    IsMNatConvexSet (argMinSet f) := by
  rw [isMNatConvexSet_iff]
  refine ⟨hne, fun x hx y hy u hu ↦ ?_⟩
  rcases hf.2 x hx.1 y hy.1 u hu with hleft | ⟨v, hv, hright⟩
  · exact Or.inl (mem_argMinSet_both_of_add_le hx hy hleft)
  · exact Or.inr ⟨v, hv, mem_argMinSet_both_of_add_le hx hy hright⟩

end MConvexDerived

section RestrictTop

variable {E : Type*}

/-- Restrict a `WithTop ℝ`-valued function `f` to a subset `S : Set (E → ℤ)` by setting it to `⊤`
outside `S`. -/
noncomputable def restrictTop (f : (E → ℤ) → WithTop ℝ) (S : Set (E → ℤ)) (x : E → ℤ) :
    WithTop ℝ := by
  classical exact if x ∈ S then f x else ⊤

/-- Evaluation of `restrictTop f S` on `x ∈ S`. -/
@[simp]
theorem restrictTop_of_mem {f : (E → ℤ) → WithTop ℝ} {S : Set (E → ℤ)} {x : E → ℤ} (hx : x ∈ S) :
    restrictTop f S x = f x := by
  dsimp only [restrictTop]
  split_ifs
  rfl

/-- Evaluation of `restrictTop f S` outside `S`. -/
@[simp]
theorem restrictTop_of_notMem {f : (E → ℤ) → WithTop ℝ} {S : Set (E → ℤ)} {x : E → ℤ}
    (hx : x ∉ S) :
    restrictTop f S x = ⊤ := by
  dsimp only [restrictTop]
  split_ifs
  rfl

/-- Definitional conditional formula for `DiscreteConvex.restrictTop`. -/
theorem restrictTop_def (f : (E → ℤ) → WithTop ℝ) (S : Set (E → ℤ))
    [DecidablePred (· ∈ S)] (x : E → ℤ) :
    restrictTop f S x = if x ∈ S then f x else ⊤ := by
  dsimp only [restrictTop]
  split_ifs <;> rfl

/-- The effective domain of `restrictTop f S` is `effDom f ∩ S`. -/
@[simp]
theorem effDom_restrictTop (f : (E → ℤ) → WithTop ℝ) (S : Set (E → ℤ)) :
    effDom (restrictTop f S) = effDom f ∩ S := by
  ext x
  by_cases hx : x ∈ S <;> simp [hx, and_comm]

/-- The set of minimizers of the linear form `intDot c` over a domain `D : Set (E → ℤ)`,
expressed as `argMinSet` of the restricted linear objective. -/
noncomputable def linearArgMinOn [Fintype E] (c : E → ℤ) (D : Set (E → ℤ)) : Set (E → ℤ) :=
  argMinSet (restrictTop (fun x ↦ ((intDot c x : ℝ) : WithTop ℝ)) D)

/-- Definitional equality for `DiscreteConvex.linearArgMinOn`. -/
theorem linearArgMinOn_def [Fintype E] (c : E → ℤ) (D : Set (E → ℤ)) :
    linearArgMinOn c D = argMinSet (restrictTop (fun x ↦ ((intDot c x : ℝ) : WithTop ℝ)) D) :=
  rfl

/-- Characterization of `linearArgMinOn c D`: elements `x ∈ D` minimizing `intDot c` over `D`. -/
@[simp, grind =]
theorem mem_linearArgMinOn_iff [Fintype E] {c : E → ℤ} {D : Set (E → ℤ)} {x : E → ℤ} :
    x ∈ linearArgMinOn c D ↔ x ∈ D ∧ ∀ y ∈ D, intDot c x ≤ intDot c y := by
  dsimp only [linearArgMinOn, argMinSet, restrictTop, effDom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx_ne, hmin⟩
    have hxD : x ∈ D := by
      by_contra hnot
      simp [hnot] at hx_ne
    refine ⟨hxD, fun y hyD ↦ ?_⟩
    have hle := hmin y (by simp [hyD])
    simp only [hxD, hyD, ↓reduceIte, WithTop.coe_le_coe, Int.cast_le] at hle
    exact hle
  · rintro ⟨hxD, hmin⟩
    refine ⟨by simp [hxD], fun y hy ↦ ?_⟩
    have hyD : y ∈ D := by
      by_contra hnot
      simp [hnot] at hy
    simp only [hxD, hyD, ↓reduceIte, WithTop.coe_le_coe, Int.cast_le]
    exact hmin y hyD

end RestrictTop

section LinearFaceRestriction

variable {E : Type*} [DecidableEq E]

private theorem mem_linearArgMinOn_both_of_single [Fintype E] {c : E → ℤ} {D : Set (E → ℤ)}
    {x y : E → ℤ} {u : E} (hx : x ∈ linearArgMinOn c D) (hy : y ∈ linearArgMinOn c D)
    (ha : x - singleVec u ∈ D) (hb : y + singleVec u ∈ D) :
    x - singleVec u ∈ linearArgMinOn c D ∧ y + singleVec u ∈ linearArgMinOn c D := by
  simp only [mem_linearArgMinOn_iff] at hx hy ⊢
  have hxa : intDot c x ≤ intDot c (x - singleVec u) := hx.2 _ ha
  have hyb : intDot c y ≤ intDot c (y + singleVec u) := hy.2 _ hb
  have hsum :
      intDot c (x - singleVec u) + intDot c (y + singleVec u) = intDot c x + intDot c y := by
    rw [intDot_sub_right, intDot_add_right]
    ring
  refine ⟨⟨ha, fun z hz ↦ ?_⟩, ⟨hb, fun z hz ↦ ?_⟩⟩
  · have := hx.2 z hz; omega
  · have := hy.2 z hz; omega

private theorem mem_linearArgMinOn_both_of_double [Fintype E] {c : E → ℤ} {D : Set (E → ℤ)}
    {x y : E → ℤ} {u v : E} (hx : x ∈ linearArgMinOn c D) (hy : y ∈ linearArgMinOn c D)
    (ha : x - singleVec u + singleVec v ∈ D) (hb : y + singleVec u - singleVec v ∈ D) :
    x - singleVec u + singleVec v ∈ linearArgMinOn c D ∧
      y + singleVec u - singleVec v ∈ linearArgMinOn c D := by
  simp only [mem_linearArgMinOn_iff] at hx hy ⊢
  have hxa : intDot c x ≤ intDot c (x - singleVec u + singleVec v) := hx.2 _ ha
  have hyb : intDot c y ≤ intDot c (y + singleVec u - singleVec v) := hy.2 _ hb
  have hsum :
      intDot c (x - singleVec u + singleVec v) + intDot c (y + singleVec u - singleVec v) =
        intDot c x + intDot c y := by
    rw [intDot_add_right, intDot_sub_right, intDot_sub_right, intDot_add_right]
    ring
  refine ⟨⟨ha, fun z hz ↦ ?_⟩, ⟨hb, fun z hz ↦ ?_⟩⟩
  · have := hx.2 z hz; omega
  · have := hy.2 z hz; omega

/-- Restricting an M-convex function `f` to the face `linearArgMinOn c (effDom f)` of minimizers of
a linear functional `intDot c` preserves M-convexity whenever the face is nonempty. -/
theorem IsMConvex.restrict_argMinLinear [Fintype E] {f : (E → ℤ) → WithTop ℝ} (hf : IsMConvex f)
    (c : E → ℤ) (hne : (linearArgMinOn c (effDom f)).Nonempty) :
    IsMConvex (restrictTop f (linearArgMinOn c (effDom f))) := by
  have hsub : linearArgMinOn c (effDom f) ⊆ effDom f := fun _ hx ↦ (mem_linearArgMinOn_iff.mp hx).1
  rw [isMConvex_iff, effDom_restrictTop, Set.inter_eq_right.mpr hsub]
  refine ⟨hne, fun x hx y hy u hu ↦ ?_⟩
  obtain ⟨v, hv, hle⟩ := hf.2 x (hsub hx) y (hsub hy) u hu
  have ⟨ha_dom, hb_dom⟩ := mem_effDom_both_of_add_le (hsub hx) (hsub hy) hle
  have ⟨ha_min, hb_min⟩ := mem_linearArgMinOn_both_of_double hx hy ha_dom hb_dom
  refine ⟨v, hv, ?_⟩
  simpa [hx, hy, ha_min, hb_min] using hle

/-- Restricting an M$^\natural$-convex function `f` to the face `linearArgMinOn c (effDom f)` of
minimizers of a linear functional `intDot c` preserves M$^\natural$-convexity whenever the face is
nonempty. -/
theorem IsMNatConvex.restrict_argMinLinear [Fintype E] {f : (E → ℤ) → WithTop ℝ}
    (hf : IsMNatConvex f) (c : E → ℤ) (hne : (linearArgMinOn c (effDom f)).Nonempty) :
    IsMNatConvex (restrictTop f (linearArgMinOn c (effDom f))) := by
  have hsub : linearArgMinOn c (effDom f) ⊆ effDom f := fun _ hx ↦ (mem_linearArgMinOn_iff.mp hx).1
  rw [isMNatConvex_iff, effDom_restrictTop, Set.inter_eq_right.mpr hsub]
  refine ⟨hne, fun x hx y hy u hu ↦ ?_⟩
  rcases hf.2 x (hsub hx) y (hsub hy) u hu with hleft | ⟨v, hv, hright⟩
  · have ⟨ha_dom, hb_dom⟩ := mem_effDom_both_of_add_le (hsub hx) (hsub hy) hleft
    have ⟨ha_min, hb_min⟩ := mem_linearArgMinOn_both_of_single hx hy ha_dom hb_dom
    left
    simpa [hx, hy, ha_min, hb_min] using hleft
  · have ⟨ha_dom, hb_dom⟩ := mem_effDom_both_of_add_le (hsub hx) (hsub hy) hright
    have ⟨ha_min, hb_min⟩ := mem_linearArgMinOn_both_of_double hx hy ha_dom hb_dom
    right
    refine ⟨v, hv, ?_⟩
    simpa [hx, hy, ha_min, hb_min] using hright

end LinearFaceRestriction

/-! ### Matroid base families and generalized matroids (g-matroids) -/

section CategoryBox

variable {α : Type*}

/-- Subsets `X ⊆ E` whose category counts `|X ∩ cat⁻¹(i)|` lie within integer bounds
`[lo i, hi i]` for every category `i : ι`. -/
def categoryBoxFamily {ι : Type*} [DecidableEq ι] (E : Finset α) (cat : α → ι)
    (lo hi : ι → ℤ) : Set (Finset α) :=
  {X : Finset α | X ⊆ E ∧
    ∀ i : ι, lo i ≤ ((X.filter (fun e ↦ cat e = i)).card : ℤ) ∧
      ((X.filter (fun e ↦ cat e = i)).card : ℤ) ≤ hi i}

/-- Definitional equality for `DiscreteConvex.categoryBoxFamily`. -/
theorem categoryBoxFamily_def {ι : Type*} [DecidableEq ι] (E : Finset α) (cat : α → ι)
    (lo hi : ι → ℤ) :
    categoryBoxFamily E cat lo hi =
      {X : Finset α | X ⊆ E ∧
        ∀ i : ι, lo i ≤ ((X.filter (fun e ↦ cat e = i)).card : ℤ) ∧
          ((X.filter (fun e ↦ cat e = i)).card : ℤ) ≤ hi i} :=
  rfl

/-- Membership characterization for `categoryBoxFamily E cat lo hi`. -/
@[simp, grind =]
theorem mem_categoryBoxFamily_iff {ι : Type*} [DecidableEq ι] {E : Finset α} {cat : α → ι}
    {lo hi : ι → ℤ} {X : Finset α} :
    X ∈ categoryBoxFamily E cat lo hi ↔
      X ⊆ E ∧ ∀ i : ι, lo i ≤ ((X.filter (fun e ↦ cat e = i)).card : ℤ) ∧
        ((X.filter (fun e ↦ cat e = i)).card : ℤ) ≤ hi i :=
  Iff.rfl

end CategoryBox

section GMatroids

variable {α : Type*} [DecidableEq α]

/-- A nonempty family `B : Set (Finset α)` of subsets of `E : Finset α` is a *matroid base family*
if it satisfies the symmetric base-exchange axiom. -/
def IsMatroidBaseFamily (E : Finset α) (B : Set (Finset α)) : Prop :=
  B.Nonempty ∧ (∀ X ∈ B, X ⊆ E) ∧
    ∀ B₁ ∈ B, ∀ B₂ ∈ B, ∀ u ∈ B₁ \ B₂,
      ∃ v ∈ B₂ \ B₁, insert v (B₁.erase u) ∈ B ∧ insert u (B₂.erase v) ∈ B

/-- Definitional equality for `DiscreteConvex.IsMatroidBaseFamily`. -/
theorem isMatroidBaseFamily_def (E : Finset α) (B : Set (Finset α)) :
    IsMatroidBaseFamily E B ↔
      B.Nonempty ∧ (∀ X ∈ B, X ⊆ E) ∧
        ∀ B₁ ∈ B, ∀ B₂ ∈ B, ∀ u ∈ B₁ \ B₂,
          ∃ v ∈ B₂ \ B₁, insert v (B₁.erase u) ∈ B ∧ insert u (B₂.erase v) ∈ B :=
  Iff.rfl

/-- Characterization of `IsMatroidBaseFamily E B`. -/
@[simp, grind =]
theorem isMatroidBaseFamily_iff {E : Finset α} {B : Set (Finset α)} :
    IsMatroidBaseFamily E B ↔
      B.Nonempty ∧ (∀ X ∈ B, X ⊆ E) ∧
        ∀ B₁ ∈ B, ∀ B₂ ∈ B, ∀ u ∈ B₁ \ B₂,
          ∃ v ∈ B₂ \ B₁, insert v (B₁.erase u) ∈ B ∧ insert u (B₂.erase v) ∈ B :=
  Iff.rfl

/-- A nonempty family `P : Set (Finset α)` of subsets of `E : Finset α` is a *generalized matroid*
(*g-matroid*) if for all `P₁, P₂ ∈ P` and `v ∈ P₁ \ P₂`, either `P₁.erase v ∈ P ∧ insert v P₂ ∈ P`
or there exists `u ∈ P₂ \ P₁` with `insert u (P₁.erase v) ∈ P ∧ insert v (P₂.erase u) ∈ P`. -/
def IsGMatroid (E : Finset α) (P : Set (Finset α)) : Prop :=
  P.Nonempty ∧ (∀ X ∈ P, X ⊆ E) ∧
    ∀ P₁ ∈ P, ∀ P₂ ∈ P, ∀ v ∈ P₁ \ P₂,
      (P₁.erase v ∈ P ∧ insert v P₂ ∈ P) ∨
        (∃ u ∈ P₂ \ P₁, insert u (P₁.erase v) ∈ P ∧ insert v (P₂.erase u) ∈ P)

/-- Definitional equality for `DiscreteConvex.IsGMatroid`. -/
theorem isGMatroid_def (E : Finset α) (P : Set (Finset α)) :
    IsGMatroid E P ↔
      P.Nonempty ∧ (∀ X ∈ P, X ⊆ E) ∧
        ∀ P₁ ∈ P, ∀ P₂ ∈ P, ∀ v ∈ P₁ \ P₂,
          (P₁.erase v ∈ P ∧ insert v P₂ ∈ P) ∨
            (∃ u ∈ P₂ \ P₁, insert u (P₁.erase v) ∈ P ∧ insert v (P₂.erase u) ∈ P) :=
  Iff.rfl

/-- Characterization of `IsGMatroid E P`. -/
@[simp, grind =]
theorem isGMatroid_iff {E : Finset α} {P : Set (Finset α)} :
    IsGMatroid E P ↔
      P.Nonempty ∧ (∀ X ∈ P, X ⊆ E) ∧
        ∀ P₁ ∈ P, ∀ P₂ ∈ P, ∀ v ∈ P₁ \ P₂,
          (P₁.erase v ∈ P ∧ insert v P₂ ∈ P) ∨
            (∃ u ∈ P₂ \ P₁, insert u (P₁.erase v) ∈ P ∧ insert v (P₂.erase u) ∈ P) :=
  Iff.rfl

/-- Every matroid base family is a g-matroid. -/
theorem IsMatroidBaseFamily.isGMatroid {E : Finset α} {B : Set (Finset α)}
    (hB : IsMatroidBaseFamily E B) :
    IsGMatroid E B :=
  ⟨hB.1, hB.2.1, fun P₁ hP₁ P₂ hP₂ v hv ↦ Or.inr (hB.2.2 P₁ hP₁ P₂ hP₂ v hv)⟩

private theorem card_filter_erase_eq {ι : Type*} [DecidableEq ι] (X : Finset α) (cat : α → ι)
    {v : α} (hv : v ∈ X) (i : ι) :
    ((X.erase v).filter (fun e ↦ cat e = i)).card =
      if cat v = i then (X.filter (fun e ↦ cat e = i)).card - 1
      else (X.filter (fun e ↦ cat e = i)).card := by
  have hfilt : (X.erase v).filter (fun e ↦ cat e = i) = (X.filter (fun e ↦ cat e = i)).erase v := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt]
  by_cases hvi : cat v = i
  · have hmem : v ∈ X.filter (fun e ↦ cat e = i) := Finset.mem_filter.mpr ⟨hv, hvi⟩
    simp [hvi, Finset.card_erase_of_mem hmem]
  · simp [hvi]

private theorem card_filter_insert_eq {ι : Type*} [DecidableEq ι] (X : Finset α) (cat : α → ι)
    {v : α} (hv : v ∉ X) (i : ι) :
    ((insert v X).filter (fun e ↦ cat e = i)).card =
      if cat v = i then (X.filter (fun e ↦ cat e = i)).card + 1
      else (X.filter (fun e ↦ cat e = i)).card := by
  by_cases hvi : cat v = i
  · have hfilt :
        (insert v X).filter (fun e ↦ cat e = i) = insert v (X.filter (fun e ↦ cat e = i)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert]
      aesop
    have hnot : v ∉ X.filter (fun e ↦ cat e = i) := fun h ↦ hv (Finset.mem_of_mem_filter v h)
    rw [hfilt, Finset.card_insert_of_notMem hnot]
    simp [hvi]
  · have hfilt : (insert v X).filter (fun e ↦ cat e = i) = X.filter (fun e ↦ cat e = i) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert]
      aesop
    rw [hfilt]
    simp [hvi]

/-- Every nonempty category cardinal-box family is a g-matroid. -/
theorem isGMatroid_categoryBox {ι : Type*} [DecidableEq ι] {E : Finset α} {cat : α → ι}
    {lo hi : ι → ℤ} (hne : (categoryBoxFamily E cat lo hi).Nonempty) :
    IsGMatroid E (categoryBoxFamily E cat lo hi) := by
  rw [isGMatroid_iff]
  refine ⟨hne, fun X hX ↦ hX.1, fun P₁ hP₁ P₂ hP₂ v hv ↦ ?_⟩
  obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
  let i₀ := cat v
  let F₁ := P₁.filter (fun e ↦ cat e = i₀)
  let F₂ := P₂.filter (fun e ↦ cat e = i₀)
  by_cases hlt : F₂.card < F₁.card
  · left
    refine ⟨⟨Finset.erase_subset _ _ |>.trans hP₁.1, fun i ↦ ?_⟩,
      ⟨Finset.insert_subset (hP₁.1 hv1) hP₂.1, fun i ↦ ?_⟩⟩
    · rw [card_filter_erase_eq P₁ cat hv1 i]
      by_cases hi₀ : i₀ = i
      · rw [← hi₀]
        have hb1 := hP₁.2 i₀
        have hb2 := hP₂.2 i₀
        have hpos : 1 ≤ (P₁.filter (fun e ↦ cat e = i₀)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv1, rfl⟩⟩
        simp only [i₀, ↓reduceIte, Nat.cast_sub hpos]
        dsimp [i₀, F₁, F₂] at hlt hb1 hb2
        omega
      · simp only [i₀] at hi₀
        simp only [hi₀, ↓reduceIte]
        exact hP₁.2 i
    · rw [card_filter_insert_eq P₂ cat hv2 i]
      by_cases hi₀ : i₀ = i
      · rw [← hi₀]
        have hb1 := hP₁.2 i₀
        have hb2 := hP₂.2 i₀
        simp only [i₀, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        dsimp [i₀, F₁, F₂] at hlt hb1 hb2
        omega
      · simp only [i₀] at hi₀
        simp only [hi₀, ↓reduceIte]
        exact hP₂.2 i
  · right
    have hle : F₁.card ≤ F₂.card := Nat.not_lt.mp hlt
    have hvF : v ∈ F₁ \ F₂ := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hv1, rfl⟩, fun h ↦ hv2 (Finset.mem_of_mem_filter v h)⟩
    have hpos1 : 1 ≤ (F₁ \ F₂).card := Finset.card_pos.mpr ⟨v, hvF⟩
    have hs1 := Finset.card_sdiff_add_card_inter F₁ F₂
    have hs2 := Finset.card_sdiff_add_card_inter F₂ F₁
    rw [Finset.inter_comm] at hs2
    have hpos2 : 0 < (F₂ \ F₁).card := by omega
    obtain ⟨u, huF⟩ := Finset.card_pos.mp hpos2
    obtain ⟨huF2, huF1⟩ := Finset.mem_sdiff.mp huF
    have hu2 : u ∈ P₂ := Finset.mem_of_mem_filter u huF2
    have hcatu : cat u = i₀ := (Finset.mem_filter.mp huF2).2
    have hu1 : u ∉ P₁ := fun h ↦ huF1 (Finset.mem_filter.mpr ⟨h, hcatu⟩)
    have hu1' : u ∉ P₁.erase v := fun h ↦ hu1 (Finset.mem_of_mem_erase h)
    have hv2' : v ∉ P₂.erase u := fun h ↦ hv2 (Finset.mem_of_mem_erase h)
    refine ⟨u, Finset.mem_sdiff.mpr ⟨hu2, hu1⟩, ?_, ?_⟩
    · refine ⟨Finset.insert_subset (hP₂.1 hu2) (Finset.erase_subset _ _ |>.trans hP₁.1), fun i ↦ ?_⟩
      rw [card_filter_insert_eq (P₁.erase v) cat hu1' i, card_filter_erase_eq P₁ cat hv1 i]
      by_cases hi₀ : i₀ = i
      · have hcatv : cat v = i := hi₀
        have hcatu' : cat u = i := hcatu.trans hi₀
        have hpos : 1 ≤ (P₁.filter (fun e ↦ cat e = i)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv1, hcatv⟩⟩
        simp only [hcatu', hcatv, ↓reduceIte, Nat.sub_add_cancel hpos]
        exact hP₁.2 i
      · have hnotv : cat v ≠ i := hi₀
        have hnotu : cat u ≠ i := by rw [hcatu]; exact hi₀
        simp only [hnotu, hnotv, ↓reduceIte]
        exact hP₁.2 i
    · refine ⟨Finset.insert_subset (hP₁.1 hv1) (Finset.erase_subset _ _ |>.trans hP₂.1), fun i ↦ ?_⟩
      rw [card_filter_insert_eq (P₂.erase u) cat hv2' i, card_filter_erase_eq P₂ cat hu2 i]
      by_cases hi₀ : i₀ = i
      · have hcatv : cat v = i := hi₀
        have hcatu' : cat u = i := hcatu.trans hi₀
        have hpos : 1 ≤ (P₂.filter (fun e ↦ cat e = i)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu2, hcatu'⟩⟩
        simp only [hcatu', hcatv, ↓reduceIte, Nat.sub_add_cancel hpos]
        exact hP₂.2 i
      · have hnotv : cat v ≠ i := hi₀
        have hnotu : cat u ≠ i := by rw [hcatu]; exact hi₀
        simp only [hnotu, hnotv, ↓reduceIte]
        exact hP₂.2 i

/-- The image of any g-matroid `P` under `charVec` is an M$^\natural$-convex set in `α → ℤ`. -/
theorem isMNatConvexSet_image_charVec_of_isGMatroid {E : Finset α} {P : Set (Finset α)}
    (hP : IsGMatroid E P) :
    IsMNatConvexSet (charVec '' P) := by
  rw [isMNatConvexSet_iff]
  refine ⟨hP.1.image charVec, ?_⟩
  rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ v hv
  rw [posSupp_charVec_sub_charVec, Finset.mem_coe] at hv
  obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
  rcases hP.2.2 P₁ hP₁ P₂ hP₂ v hv with ⟨herase, hinsert⟩ | ⟨u, hu, h1, h2⟩
  · left
    exact ⟨⟨P₁.erase v, herase, charVec_erase hv1⟩, ⟨insert v P₂, hinsert, charVec_insert hv2⟩⟩
  · right
    obtain ⟨hu2, hu1⟩ := Finset.mem_sdiff.mp hu
    have hu' : u ∈ posSupp (charVec P₂ - charVec P₁) := by
      rw [posSupp_charVec_sub_charVec, Finset.mem_coe]
      exact hu
    refine ⟨u, hu', ⟨insert u (P₁.erase v), h1, ?_⟩, ⟨insert v (P₂.erase u), h2, ?_⟩⟩
    · rw [charVec_insert_erase hv1 hu1]
    · rw [charVec_insert_erase hu2 hv2]
      exact sub_add_eq_add_sub _ _ _

end GMatroids

/-! ### Non-vacuity and separation witnesses on `Fin 2 → ℤ` -/

section FinTwoWitnesses

/-- The standard basis `{singleVec 0, singleVec 1}` of `Fin 2 → ℤ` is an M-convex set. -/
theorem isMConvexSet_basis_fin_two :
    IsMConvexSet ({singleVec (0 : Fin 2), singleVec (1 : Fin 2)} : Set (Fin 2 → ℤ)) := by
  rw [isMConvexSet_iff]
  refine ⟨⟨singleVec 0, Set.mem_insert _ _⟩, ?_⟩
  intro x hx y hy u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rw [posSupp_sub_iff] at hu
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (lt_irrefl _ hu).elim
  · fin_cases u
    · refine ⟨1, ?_, ?_, ?_⟩
      · rw [posSupp_sub_iff]; decide
      · right; ext i; fin_cases i <;> decide
      · left; ext i; fin_cases i <;> decide
    · exfalso; revert hu; decide
  · fin_cases u
    · exfalso; revert hu; decide
    · refine ⟨0, ?_, ?_, ?_⟩
      · rw [posSupp_sub_iff]; decide
      · left; ext i; fin_cases i <;> decide
      · right; ext i; fin_cases i <;> decide
  · exact (lt_irrefl _ hu).elim

/-- The set `{0, singleVec 0, singleVec 1} ⊆ (Fin 2 → ℤ)` is M$^\natural$-convex, and its
indicator is an M$^\natural$-convex function that is not M-convex. -/
theorem exists_isMNatConvex_not_isMConvex_fin_two :
    ∃ f : (Fin 2 → ℤ) → WithTop ℝ, IsMNatConvex f ∧ ¬ IsMConvex f := by
  let S : Set (Fin 2 → ℤ) := {0, singleVec 0, singleVec 1}
  refine ⟨indicatorTop S, ?_, ?_⟩
  · change IsMNatConvexSet S
    rw [isMNatConvexSet_iff]
    refine ⟨⟨0, Set.mem_insert _ _⟩, ?_⟩
    intro x hx y hy u hu
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [posSupp_sub_iff] at hu
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (lt_irrefl _ hu).elim
    · fin_cases u <;> (exfalso; revert hu; decide)
    · fin_cases u <;> (exfalso; revert hu; decide)
    · fin_cases u
      · left
        refine ⟨Or.inl (by ext i; fin_cases i <;> decide),
          Or.inr (Or.inl (by ext i; fin_cases i <;> decide))⟩
      · exfalso; revert hu; decide
    · exact (lt_irrefl _ hu).elim
    · fin_cases u
      · right
        refine ⟨1, ?_, Or.inr (Or.inr (by ext i; fin_cases i <;> decide)),
          Or.inr (Or.inl (by ext i; fin_cases i <;> decide))⟩
        rw [posSupp_sub_iff]; decide
      · exfalso; revert hu; decide
    · fin_cases u
      · exfalso; revert hu; decide
      · left
        refine ⟨Or.inl (by ext i; fin_cases i <;> decide),
          Or.inr (Or.inr (by ext i; fin_cases i <;> decide))⟩
    · fin_cases u
      · exfalso; revert hu; decide
      · right
        refine ⟨0, ?_, Or.inr (Or.inl (by ext i; fin_cases i <;> decide)),
          Or.inr (Or.inr (by ext i; fin_cases i <;> decide))⟩
        rw [posSupp_sub_iff]; decide
    · exact (lt_irrefl _ hu).elim
  · intro hM
    have hsum := IsMConvexSet.sum_eq hM (x := 0) (y := singleVec 0)
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    revert hsum
    decide

/-- The diagonal set `{0, singleVec 0 + singleVec 1} ⊆ (Fin 2 → ℤ)` is not M$^\natural$-convex,
providing an explicit function `(Fin 2 → ℤ) → WithTop ℝ` with nonempty effective domain that fails
`IsMNatConvex`. -/
theorem exists_not_isMNatConvex_fin_two :
    ∃ f : (Fin 2 → ℤ) → WithTop ℝ, (effDom f).Nonempty ∧ ¬ IsMNatConvex f := by
  let S : Set (Fin 2 → ℤ) := {0, singleVec 0 + singleVec 1}
  refine ⟨indicatorTop S, ?_, ?_⟩
  · rw [effDom_indicatorTop]
    exact ⟨0, Set.mem_insert _ _⟩
  · intro hMN
    change IsMNatConvexSet S at hMN
    have hex := (isMNatConvexSet_iff.mp hMN).2 (singleVec 0 + singleVec 1)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) 0 (Set.mem_insert _ _) 0
      (by rw [posSupp_sub_iff]; decide)
    rcases hex with ⟨h1, _⟩ | ⟨v, hv, _⟩
    · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h0 | h11
      · have := congrFun h0 1; revert this; decide
      · have := congrFun h11 0; revert this; decide
    · rw [posSupp_sub_iff] at hv
      fin_cases v <;> (revert hv; decide)

end FinTwoWitnesses

end DiscreteConvex
