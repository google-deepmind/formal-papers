module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Associative Weyl–Euler Normal Ordering and Positive-Orthant Differential Operators

This module develops two complementary layers for oscillator representations and toric
differential equations:

1. **Associative Weyl–Euler falling-factorial normal-ordering calculus
   (`namespace PaperLib.Ring`)**:
   In any associative ring `A`, we define the falling-factorial product
   `PaperLib.Ring.fallingFactorialProd D m = ∏_{k=0}^{m-1} (D - k)` via `List.range m`, prove
   the shift commutation law `D * E ^ m = E ^ m * (D - m)` from `D * E = E * (D - 1)`
   (`PaperLib.Ring.mul_pow_of_mul_eq_mul_sub_one`), establish single-index normal ordering
   `F ^ m * E ^ m = C ^ m * PaperLib.Ring.fallingFactorialProd D m` from `F * E = C * D` and
   `D * E = E * (D - 1)` (`PaperLib.Ring.pow_mul_pow_eq_pow_mul_fallingFactorialProd`), exhibit
   the `m = 2` curvature discrepancy `(F * E) ^ 2 - F ^ 2 * E ^ 2 = C ^ 2 * D = C * (F * E)`
   (`PaperLib.Ring.sq_mul_sub_sq_mul_sq_eq_sq_mul`, `PaperLib.Ring.sq_mul_sub_sq_mul_sq_eq_mul`),
   and prove ordered multi-index commuting-family normal-ordering identities over `List ι` and
   `Fin N` (`PaperLib.Ring.finRange_prod_mul_pow_eq`,
   `PaperLib.Ring.finRange_prod_pow_mul_prod_pow_eq`).

2. **Smooth functions on the open positive orthant and operators
   (`namespace PaperLib.Analysis`)**:
   We define the open positive orthant
   `PaperLib.Analysis.posOrthant N = {t : Fin N → ℝ | ∀ i, 0 < t i}` and the commutative
   `ℂ`-algebra `PaperLib.Analysis.PosOrthantSmooth N` of `C^∞` complex-valued functions on
   `PaperLib.Analysis.posOrthant N` canonically clamped to `0` outside
   `PaperLib.Analysis.posOrthant N` (so that equality in `PaperLib.Analysis.PosOrthantSmooth N` is
   extensional on `PaperLib.Analysis.posOrthant N`). On this genuine infinite-dimensional function
   space, we construct the coordinate-partial, multiplication, and shifted Euler endomorphisms
   (`PaperLib.Analysis.orthantPartial`, `PaperLib.Analysis.orthantCoord`,
   `PaperLib.Analysis.orthantEuler`) together with the oscillator family
   `PaperLib.Analysis.orthantE`, `PaperLib.Analysis.orthantF`, `PaperLib.Analysis.orthantH`,
   `PaperLib.Analysis.orthantC`, prove all exact Heisenberg–Euler commutator and Weyl–Euler
   normal-ordering relations in `Module.End ℂ (PaperLib.Analysis.PosOrthantSmooth N)`, and
   construct the smooth exponential witness `PaperLib.Analysis.psiR N` satisfying
   `PaperLib.Analysis.orthantPartial N i (PaperLib.Analysis.psiR N) = -PaperLib.Analysis.psiR N`.

## Main declarations

* `PaperLib.Ring.fallingFactorialProd`, `PaperLib.Ring.fallingFactorialProd_two`,
  `PaperLib.Ring.map_fallingFactorialProd`, `PaperLib.Ring.commute_fallingFactorialProd`,
  `PaperLib.Ring.commute_fallingFactorialProd_fallingFactorialProd`,
  `PaperLib.Ring.fallingFactorialProd_eq_finset_prod`: associative falling-factorial product and
  commutative `Finset.range` specialization.
* `PaperLib.Ring.mul_pow_of_mul_eq_mul_sub_one`, `PaperLib.Ring.mul_pow_eq_pow_mul_pow`,
  `PaperLib.Ring.pow_mul_pow_eq_pow_mul_fallingFactorialProd`: shift commutation and single-index
  Weyl–Euler normal ordering.
* `PaperLib.Ring.sq_mul_eq_sq_mul_sq`, `PaperLib.Ring.sq_mul_sq_eq_sq_mul_mul_sub_one`,
  `PaperLib.Ring.sq_mul_sub_sq_mul_sq_eq_sq_mul`, `PaperLib.Ring.sq_mul_sub_sq_mul_sq_eq_mul`,
  `PaperLib.Ring.sq_mul_ne_sq_mul_sq_of_ne_zero`: `m = 2` non-coincidence between `(F * E) ^ 2`
  and `F ^ 2 * E ^ 2`.
* `PaperLib.Ring.list_prod_mul_pow_eq`, `PaperLib.Ring.list_prod_mul_pow_eq_pow_sum_mul`,
  `PaperLib.Ring.list_prod_pow_mul_prod_pow_eq`, `PaperLib.Ring.finRange_prod_mul_pow_eq`,
  `PaperLib.Ring.finRange_prod_mul_pow_eq_pow_sum_mul`,
  `PaperLib.Ring.finRange_prod_pow_mul_prod_pow_eq`: ordered multi-index normal-ordering identities.
* `PaperLib.Analysis.posOrthant`, `PaperLib.Analysis.isOpen_posOrthant`,
  `PaperLib.Analysis.uniqueDiffOn_posOrthant`, `PaperLib.Analysis.ones_mem_posOrthant`,
  `PaperLib.Analysis.exp_mul_mem_posOrthant`, `PaperLib.Analysis.exp_mul_mem_posOrthant_iff`: open
  positive orthant `(0, ∞)^N` and scaling invariance.
* `PaperLib.Analysis.PosOrthantSmooth`, `PaperLib.Analysis.PosOrthantSmooth.mkOfContDiffOn`,
  `PaperLib.Analysis.PosOrthantSmooth.ext_of_posOrthant`,
  `PaperLib.Analysis.PosOrthantSmooth.ext_posOrthant_iff`: unital commutative `ℂ`-algebra of
  smooth functions on `PaperLib.Analysis.posOrthant N`.
* `PaperLib.Analysis.orthantPartial`, `PaperLib.Analysis.orthantCoord`,
  `PaperLib.Analysis.orthantEuler`, `PaperLib.Analysis.orthantE`, `PaperLib.Analysis.orthantF`,
  `PaperLib.Analysis.orthantH`, `PaperLib.Analysis.orthantC`: differential-operator oscillator
  representation in `Module.End ℂ (PaperLib.Analysis.PosOrthantSmooth N)`.
* `PaperLib.Analysis.orthantPartial_mul_orthantCoord`,
  `PaperLib.Analysis.lie_orthantPartial_orthantCoord`, `PaperLib.Analysis.commute_orthantPartial`,
  `PaperLib.Analysis.commute_orthantCoord`, `PaperLib.Analysis.lie_orthantE_orthantF`,
  `PaperLib.Analysis.lie_orthantE_orthantH`, `PaperLib.Analysis.lie_orthantF_orthantH`,
  `PaperLib.Analysis.orthantF_mul_orthantE`, `PaperLib.Analysis.orthantH_sub_mul_orthantE`,
  `PaperLib.Analysis.orthantF_pow_mul_orthantE_pow`,
  `PaperLib.Analysis.finRange_prod_orthantF_mul_orthantE_pow`,
  `PaperLib.Analysis.finRange_prod_orthantF_pow_mul_orthantE_pow`: exact commutator and Weyl–Euler
  identities for the positive-orthant oscillator operators.
* `PaperLib.Analysis.psiR`, `PaperLib.Analysis.psiR_ones_ne_zero`,
  `PaperLib.Analysis.psiR_ne_zero`, `PaperLib.Analysis.orthantPartial_psiR`,
  `PaperLib.Analysis.orthantE_psiR`, `PaperLib.Analysis.orthantE_one_psiR`,
  `PaperLib.Analysis.orthantF_mul_orthantE_sq_ne`: exponential right-vector eigenfunction and
  intended-domain non-coincidence witness.

## References

* A. A. Gerasimov, D. R. Lebedev, S. V. Oblezin, *On a matrix element representation of special
  functions associated with toric varieties*, arXiv:2112.15013 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open scoped ContDiff Topology

/-! ### Associative Weyl–Euler Falling-Factorial Normal-Ordering Calculus -/

namespace PaperLib.Ring

section AssocRing

variable {A : Type*} [Ring A]

/-- The associative falling-factorial product `∏_{k=0}^{m-1} (D - k)` in a ring `A`,
evaluated left-to-right over `List.range m`. -/
def fallingFactorialProd (D : A) (m : ℕ) : A :=
  ((List.range m).map fun k : ℕ ↦ D - (k : A)).prod

/-- Definitional unfolding of `PaperLib.Ring.fallingFactorialProd`. -/
theorem fallingFactorialProd_def (D : A) (m : ℕ) :
    fallingFactorialProd D m = ((List.range m).map fun k : ℕ ↦ D - (k : A)).prod := by
  rfl

@[simp, grind =]
theorem fallingFactorialProd_zero (D : A) : fallingFactorialProd D 0 = 1 := by
  rfl

/-- Step recurrence `fallingFactorialProd D (m + 1) = fallingFactorialProd D m * (D - m)`. -/
theorem fallingFactorialProd_succ (D : A) (m : ℕ) :
    fallingFactorialProd D (m + 1) = fallingFactorialProd D m * (D - (m : A)) := by
  simp [fallingFactorialProd, List.range_succ]

@[simp, grind =]
theorem fallingFactorialProd_one (D : A) : fallingFactorialProd D 1 = D := by
  rw [fallingFactorialProd_succ, fallingFactorialProd_zero, one_mul, Nat.cast_zero, sub_zero]

/-- Explicit expansion `fallingFactorialProd D 2 = D * (D - 1)`. -/
theorem fallingFactorialProd_two (D : A) : fallingFactorialProd D 2 = D * (D - 1) := by
  rw [fallingFactorialProd_succ, fallingFactorialProd_one, Nat.cast_one]

/-- Ring homomorphisms preserve `PaperLib.Ring.fallingFactorialProd`. -/
theorem map_fallingFactorialProd {B F : Type*} [Ring B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) (D : A) (m : ℕ) :
    φ (fallingFactorialProd D m) = fallingFactorialProd (φ D) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fallingFactorialProd_succ, fallingFactorialProd_succ, map_mul, ih, map_sub, map_natCast]

/-- Any element commuting with `D` commutes with `fallingFactorialProd D m`. -/
theorem commute_fallingFactorialProd {x D : A} (hx : Commute x D) (m : ℕ) :
    Commute x (fallingFactorialProd D m) := by
  induction m with
  | zero =>
    rw [fallingFactorialProd_zero]
    exact Commute.one_right x
  | succ m ih =>
    rw [fallingFactorialProd_succ]
    exact ih.mul_right (hx.sub_right (Nat.cast_commute m x).symm)

/-- Commuting elements generate commuting falling-factorial products of arbitrary degrees. -/
theorem commute_fallingFactorialProd_fallingFactorialProd {D₁ D₂ : A} (h : Commute D₁ D₂)
    (m₁ m₂ : ℕ) :
    Commute (fallingFactorialProd D₁ m₁) (fallingFactorialProd D₂ m₂) :=
  commute_fallingFactorialProd (commute_fallingFactorialProd h.symm m₁).symm m₂

/-- Shift commutation law: if `D * E = E * (D - 1)` in an associative ring `A`, then
`D * E ^ m = E ^ m * (D - m)` for every `m : ℕ`. -/
theorem mul_pow_of_mul_eq_mul_sub_one {D E : A} (hDE : D * E = E * (D - 1)) (m : ℕ) :
    D * E ^ m = E ^ m * (D - (m : A)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmE : (m : A) * E = E * (m : A) := Nat.cast_commute m E
    calc
      D * E ^ (m + 1) = (D * E ^ m) * E := by rw [pow_succ, mul_assoc]
      _ = E ^ m * ((D - (m : A)) * E) := by rw [ih, mul_assoc]
      _ = E ^ m * (D * E - (m : A) * E) := by rw [sub_mul]
      _ = E ^ m * (E * (D - 1) - E * (m : A)) := by rw [hDE, hmE]
      _ = E ^ m * (E * (D - 1 - (m : A))) := by rw [← mul_sub]
      _ = E ^ (m + 1) * (D - ((m + 1 : ℕ) : A)) := by
        rw [← mul_assoc, ← pow_succ, Nat.cast_add, Nat.cast_one, sub_sub, add_comm (1 : A)]

/-- Power factorization `(F * E) ^ m = C ^ m * D ^ m` when `F * E = C * D` and `Commute C D`. -/
theorem mul_pow_eq_pow_mul_pow {F E C D : A} (hFE : F * E = C * D) (hCD : Commute C D)
    (m : ℕ) :
    (F * E) ^ m = C ^ m * D ^ m := by
  rw [hFE, hCD.mul_pow]

/-- Single-index Weyl–Euler normal-ordering identity: if `F * E = C * D`,
`D * E = E * (D - 1)`, and `Commute C F`, then
`F ^ m * E ^ m = C ^ m * fallingFactorialProd D m` for every `m : ℕ`. -/
theorem pow_mul_pow_eq_pow_mul_fallingFactorialProd {F E C D : A}
    (hFE : F * E = C * D) (hDE : D * E = E * (D - 1)) (hCF : Commute C F) (m : ℕ) :
    F ^ m * E ^ m = C ^ m * fallingFactorialProd D m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hCFm : F ^ m * C = C * F ^ m := (hCF.pow_right m).eq.symm
    have hDEm : D * E ^ m = E ^ m * (D - (m : A)) := mul_pow_of_mul_eq_mul_sub_one hDE m
    calc
      F ^ (m + 1) * E ^ (m + 1) = (F ^ m * F) * (E * E ^ m) := by rw [pow_succ, pow_succ']
      _ = F ^ m * (F * E) * E ^ m := by simp only [mul_assoc]
      _ = (F ^ m * C) * (D * E ^ m) := by rw [hFE]; simp only [mul_assoc]
      _ = C * (F ^ m * E ^ m) * (D - (m : A)) := by rw [hCFm, hDEm]; simp only [mul_assoc]
      _ = (C * C ^ m) * (fallingFactorialProd D m * (D - (m : A))) := by
        rw [ih]; simp only [mul_assoc]
      _ = C ^ (m + 1) * fallingFactorialProd D (m + 1) := by
        rw [← pow_succ', ← fallingFactorialProd_succ]

/-- Degree-2 un-normal-ordered square `(F * E) ^ 2 = C ^ 2 * D ^ 2`. -/
theorem sq_mul_eq_sq_mul_sq {F E C D : A} (hFE : F * E = C * D) (hCD : Commute C D) :
    (F * E) ^ 2 = C ^ 2 * D ^ 2 :=
  mul_pow_eq_pow_mul_pow hFE hCD 2

/-- Degree-2 normal-ordered product `F ^ 2 * E ^ 2 = C ^ 2 * (D * (D - 1))`. -/
theorem sq_mul_sq_eq_sq_mul_mul_sub_one {F E C D : A} (hFE : F * E = C * D)
    (hDE : D * E = E * (D - 1)) (hCF : Commute C F) :
    F ^ 2 * E ^ 2 = C ^ 2 * (D * (D - 1)) := by
  rw [pow_mul_pow_eq_pow_mul_fallingFactorialProd hFE hDE hCF 2, fallingFactorialProd_two]

/-- Exact `m = 2` normal-ordering discrepancy `(F * E) ^ 2 - F ^ 2 * E ^ 2 = C ^ 2 * D`. -/
theorem sq_mul_sub_sq_mul_sq_eq_sq_mul {F E C D : A} (hFE : F * E = C * D)
    (hDE : D * E = E * (D - 1)) (hCF : Commute C F) (hCD : Commute C D) :
    (F * E) ^ 2 - F ^ 2 * E ^ 2 = C ^ 2 * D := by
  rw [sq_mul_eq_sq_mul_sq hFE hCD, sq_mul_sq_eq_sq_mul_mul_sub_one hFE hDE hCF,
    ← mul_sub (C ^ 2), sq D, mul_sub D D 1, mul_one, sub_sub_cancel]

/-- Exact `m = 2` normal-ordering discrepancy `(F * E) ^ 2 - F ^ 2 * E ^ 2 = C * (F * E)`. -/
theorem sq_mul_sub_sq_mul_sq_eq_mul {F E C D : A} (hFE : F * E = C * D)
    (hDE : D * E = E * (D - 1)) (hCF : Commute C F) (hCD : Commute C D) :
    (F * E) ^ 2 - F ^ 2 * E ^ 2 = C * (F * E) := by
  rw [sq_mul_sub_sq_mul_sq_eq_sq_mul hFE hDE hCF hCD, sq C, mul_assoc, hFE]

/-- Non-coincidence of `(F * E) ^ 2` and `F ^ 2 * E ^ 2` whenever `C * (F * E) ≠ 0`. -/
theorem sq_mul_ne_sq_mul_sq_of_ne_zero {F E C D : A} (hFE : F * E = C * D)
    (hDE : D * E = E * (D - 1)) (hCF : Commute C F) (hCD : Commute C D)
    (hne : C * (F * E) ≠ 0) :
    (F * E) ^ 2 ≠ F ^ 2 * E ^ 2 := by
  intro heq
  apply hne
  rw [← sq_mul_sub_sq_mul_sq_eq_mul hFE hDE hCF hCD, heq, sub_self]

/-- Ordered `List` factorization `∏ (F_j * E_j)^{μ_j} = ∏ (C^{μ_j} * D_j^{μ_j})`. -/
theorem list_prod_mul_pow_eq {ι : Type*} {F E D : ι → A} {C : A}
    (hFE : ∀ j, F j * E j = C * D j) (hCD : ∀ j, Commute C (D j))
    (μ : ι → ℕ) (l : List ι) :
    (l.map fun j ↦ (F j * E j) ^ (μ j)).prod =
      (l.map fun j ↦ C ^ (μ j) * (D j) ^ (μ j)).prod := by
  congr 1
  exact List.map_congr_left fun j _ ↦ mul_pow_eq_pow_mul_pow (hFE j) (hCD j) (μ j)

/-- Ordered `List` factorization `∏ (F_j * E_j)^{μ_j} = C^{∑ μ_j} * ∏ D_j^{μ_j}`. -/
theorem list_prod_mul_pow_eq_pow_sum_mul {ι : Type*} {F E D : ι → A} {C : A}
    (hFE : ∀ j, F j * E j = C * D j) (hCD : ∀ j, Commute C (D j))
    (μ : ι → ℕ) (l : List ι) :
    (l.map fun j ↦ (F j * E j) ^ (μ j)).prod =
      C ^ (l.map μ).sum * (l.map fun j ↦ (D j) ^ (μ j)).prod := by
  rw [list_prod_mul_pow_eq hFE hCD μ l]
  induction l with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hcomm : (D i) ^ (μ i) * C ^ (tl.map μ).sum = C ^ (tl.map μ).sum * (D i) ^ (μ i) :=
      (((hCD i).pow_left (tl.map μ).sum).pow_right (μ i)).eq.symm
    calc
      (C ^ μ i * D i ^ μ i) * (List.map (fun j ↦ C ^ μ j * D j ^ μ j) tl).prod
          = C ^ μ i * (D i ^ μ i * C ^ (tl.map μ).sum) *
              (List.map (fun j ↦ D j ^ μ j) tl).prod := by
            rw [ih]; simp only [mul_assoc]
      _ = (C ^ μ i * C ^ (tl.map μ).sum) *
            (D i ^ μ i * (List.map (fun j ↦ D j ^ μ j) tl).prod) := by
            rw [hcomm]; simp only [mul_assoc]
      _ = C ^ (μ i + (tl.map μ).sum) * (D i ^ μ i * (List.map (fun j ↦ D j ^ μ j) tl).prod) := by
            rw [← pow_add]

private lemma commute_list_prod_pow_of_ne {ι : Type*} {F E : ι → A}
    (hEF : ∀ ⦃i j⦄, i ≠ j → Commute (E i) (F j)) (μ : ι → ℕ) {i : ι} {tl : List ι}
    (hi : i ∉ tl) :
    (tl.map fun j ↦ (F j) ^ (μ j)).prod * (E i) ^ (μ i) =
      (E i) ^ (μ i) * (tl.map fun j ↦ (F j) ^ (μ j)).prod := by
  have hcomm : Commute ((E i) ^ (μ i)) ((tl.map fun j ↦ (F j) ^ (μ j)).prod) := by
    induction tl with
    | nil => exact Commute.one_right ((E i) ^ (μ i))
    | cons j rest ih =>
      rw [List.mem_cons, not_or] at hi
      simp only [List.map_cons, List.prod_cons]
      exact (((hEF hi.1).pow_left (μ i)).pow_right (μ j)).mul_right (ih hi.2)
  exact hcomm.eq.symm

/-- Ordered multi-index Weyl–Euler normal ordering along any duplicate-free list `l : List ι`:
`(∏_{j ∈ l} F_j^{μ_j}) * (∏_{j ∈ l} E_j^{μ_j}) = C^{∑_{j ∈ l} μ_j} * ∏_{j ∈ l} D_j^{(μ_j)}`. -/
theorem list_prod_pow_mul_prod_pow_eq {ι : Type*} {F E D : ι → A} {C : A}
    (hFE : ∀ j, F j * E j = C * D j)
    (hDE : ∀ j, D j * E j = E j * (D j - 1))
    (hCF : ∀ j, Commute C (F j))
    (hCD : ∀ j, Commute C (D j))
    (hEF : ∀ ⦃i j⦄, i ≠ j → Commute (E i) (F j))
    (μ : ι → ℕ) {l : List ι} (hl : l.Nodup) :
    (l.map fun j ↦ (F j) ^ (μ j)).prod * (l.map fun j ↦ (E j) ^ (μ j)).prod =
      C ^ (l.map μ).sum * (l.map fun j ↦ fallingFactorialProd (D j) (μ j)).prod := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hswapFE :
        (tl.map fun j ↦ (F j) ^ (μ j)).prod * (E i) ^ (μ i) =
          (E i) ^ (μ i) * (tl.map fun j ↦ (F j) ^ (μ j)).prod :=
      commute_list_prod_pow_of_ne hEF μ hl.1
    have hhead :
        (F i) ^ (μ i) * (E i) ^ (μ i) = C ^ (μ i) * fallingFactorialProd (D i) (μ i) :=
      pow_mul_pow_eq_pow_mul_fallingFactorialProd (hFE i) (hDE i) (hCF i) (μ i)
    have hswapCD :
        fallingFactorialProd (D i) (μ i) * C ^ (tl.map μ).sum =
          C ^ (tl.map μ).sum * fallingFactorialProd (D i) (μ i) :=
      ((commute_fallingFactorialProd (hCD i) (μ i)).pow_left (tl.map μ).sum).eq.symm
    calc
      (F i ^ μ i * (List.map (fun j ↦ F j ^ μ j) tl).prod) *
          (E i ^ μ i * (List.map (fun j ↦ E j ^ μ j) tl).prod)
          = F i ^ μ i * ((List.map (fun j ↦ F j ^ μ j) tl).prod * E i ^ μ i) *
              (List.map (fun j ↦ E j ^ μ j) tl).prod := by simp only [mul_assoc]
      _ = (F i ^ μ i * E i ^ μ i) *
            ((List.map (fun j ↦ F j ^ μ j) tl).prod *
              (List.map (fun j ↦ E j ^ μ j) tl).prod) := by
            rw [hswapFE]; simp only [mul_assoc]
      _ = C ^ μ i * (fallingFactorialProd (D i) (μ i) * C ^ (tl.map μ).sum) *
            (List.map (fun j ↦ fallingFactorialProd (D j) (μ j)) tl).prod := by
            rw [hhead, ih hl.2]; simp only [mul_assoc]
      _ = (C ^ μ i * C ^ (tl.map μ).sum) *
            (fallingFactorialProd (D i) (μ i) *
              (List.map (fun j ↦ fallingFactorialProd (D j) (μ j)) tl).prod) := by
            rw [hswapCD]; simp only [mul_assoc]
      _ = C ^ (μ i + (tl.map μ).sum) *
            (fallingFactorialProd (D i) (μ i) *
              (List.map (fun j ↦ fallingFactorialProd (D j) (μ j)) tl).prod) := by
            rw [← pow_add]

/-- Multi-index factorization over `Fin N`:
`∏_{j=0}^{N-1} (F_j * E_j)^{μ_j} = ∏_{j=0}^{N-1} (C^{μ_j} * D_j^{μ_j})`. -/
theorem finRange_prod_mul_pow_eq {N : ℕ} {F E D : Fin N → A} {C : A}
    (hFE : ∀ j, F j * E j = C * D j) (hCD : ∀ j, Commute C (D j)) (μ : Fin N → ℕ) :
    ((List.finRange N).map fun j ↦ (F j * E j) ^ (μ j)).prod =
      ((List.finRange N).map fun j ↦ C ^ (μ j) * (D j) ^ (μ j)).prod :=
  list_prod_mul_pow_eq hFE hCD μ (List.finRange N)

/-- Multi-index factorization over `Fin N` with collected central power `C ^ (∑ j, μ j)`:
`∏_{j=0}^{N-1} (F_j * E_j)^{μ_j} = C ^ (∑ j, μ j) * ∏_{j=0}^{N-1} D_j^{μ_j}`. -/
theorem finRange_prod_mul_pow_eq_pow_sum_mul {N : ℕ} {F E D : Fin N → A} {C : A}
    (hFE : ∀ j, F j * E j = C * D j) (hCD : ∀ j, Commute C (D j)) (μ : Fin N → ℕ) :
    ((List.finRange N).map fun j ↦ (F j * E j) ^ (μ j)).prod =
      C ^ (∑ j, μ j) * ((List.finRange N).map fun j ↦ (D j) ^ (μ j)).prod := by
  rw [list_prod_mul_pow_eq_pow_sum_mul hFE hCD μ (List.finRange N), ← Fin.sum_univ_def]

/-- Ordered multi-index Weyl–Euler normal ordering over `Fin N`:
`(∏_{j=0}^{N-1} F_j^{μ_j}) * (∏_{j=0}^{N-1} E_j^{μ_j})` equals
`C^{∑ j, μ_j} * ∏_{j=0}^{N-1} fallingFactorialProd (D j) (μ j)`. -/
theorem finRange_prod_pow_mul_prod_pow_eq {N : ℕ} {F E D : Fin N → A} {C : A}
    (hFE : ∀ j, F j * E j = C * D j)
    (hDE : ∀ j, D j * E j = E j * (D j - 1))
    (hCF : ∀ j, Commute C (F j))
    (hCD : ∀ j, Commute C (D j))
    (hEF : ∀ ⦃i j⦄, i ≠ j → Commute (E i) (F j))
    (μ : Fin N → ℕ) :
    ((List.finRange N).map fun j ↦ (F j) ^ (μ j)).prod *
        ((List.finRange N).map fun j ↦ (E j) ^ (μ j)).prod =
      C ^ (∑ j, μ j) * ((List.finRange N).map fun j ↦ fallingFactorialProd (D j) (μ j)).prod := by
  rw [list_prod_pow_mul_prod_pow_eq hFE hDE hCF hCD hEF μ (List.nodup_finRange N),
    ← Fin.sum_univ_def]

end AssocRing

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring, `PaperLib.Ring.fallingFactorialProd` coincides with the
`Finset.range` product `∏ k ∈ Finset.range m, (D - k)`. -/
theorem fallingFactorialProd_eq_finset_prod (D : R) (m : ℕ) :
    fallingFactorialProd D m = ∏ k ∈ Finset.range m, (D - (k : R)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [fallingFactorialProd_succ, Finset.prod_range_succ, ih]

end CommRing

end PaperLib.Ring

/-! ### Smooth Functions on the Open Positive Orthant and Oscillator Differential Operators -/

namespace PaperLib.Analysis

/-- The open positive orthant `(0, ∞)^N` inside `Fin N → ℝ`. -/
def posOrthant (N : ℕ) : Set (Fin N → ℝ) :=
  {t | ∀ i, 0 < t i}

/-- Definitional unfolding of `PaperLib.Analysis.posOrthant`. -/
theorem posOrthant_def (N : ℕ) : posOrthant N = {t | ∀ i, 0 < t i} := by
  rfl

@[simp, grind =]
theorem mem_posOrthant {N : ℕ} {t : Fin N → ℝ} : t ∈ posOrthant N ↔ ∀ i, 0 < t i := by
  rfl

/-- `PaperLib.Analysis.posOrthant N` is open in `Fin N → ℝ`. -/
theorem isOpen_posOrthant (N : ℕ) : IsOpen (posOrthant N) := by
  have hpi : posOrthant N = Set.univ.pi fun _ : Fin N ↦ Set.Ioi (0 : ℝ) := by
    ext t
    simp [posOrthant]
  rw [hpi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- `PaperLib.Analysis.posOrthant N` has unique differentiability over `ℝ` at every point. -/
theorem uniqueDiffOn_posOrthant (N : ℕ) : UniqueDiffOn ℝ (posOrthant N) :=
  (isOpen_posOrthant N).uniqueDiffOn

/-- The constant-one vector `(1, …, 1)` belongs to `PaperLib.Analysis.posOrthant N`. -/
theorem ones_mem_posOrthant (N : ℕ) : (fun _ : Fin N ↦ (1 : ℝ)) ∈ posOrthant N := by
  intro _
  exact zero_lt_one

/-- `PaperLib.Analysis.posOrthant N` is closed under positive exponential coordinate scaling
`t_i ↦ exp (y_i) * t_i`. -/
theorem exp_mul_mem_posOrthant {N : ℕ} (y : Fin N → ℝ) {t : Fin N → ℝ} (ht : t ∈ posOrthant N) :
    (fun i ↦ Real.exp (y i) * t i) ∈ posOrthant N := by
  intro i
  exact mul_pos (Real.exp_pos (y i)) (ht i)

/-- Exponential coordinate scaling preserves and reflects membership in
`PaperLib.Analysis.posOrthant N`. -/
theorem exp_mul_mem_posOrthant_iff {N : ℕ} (y : Fin N → ℝ) (t : Fin N → ℝ) :
    (fun i ↦ Real.exp (y i) * t i) ∈ posOrthant N ↔ t ∈ posOrthant N :=
  ⟨fun ht i ↦ pos_of_mul_pos_right (ht i) (Real.exp_pos (y i)).le, exp_mul_mem_posOrthant y⟩

/-- Smooth (`C^∞` over `ℝ`) complex-valued functions on the open positive orthant
`PaperLib.Analysis.posOrthant N`, canonically clamped to `0` outside
`PaperLib.Analysis.posOrthant N` so that two elements coincide if and only if they agree pointwise
on `PaperLib.Analysis.posOrthant N`. -/
@[ext]
structure PosOrthantSmooth (N : ℕ) where
  /-- Underlying function `(Fin N → ℝ) → ℂ`, vanishing outside `PaperLib.Analysis.posOrthant N`. -/
  toFun : (Fin N → ℝ) → ℂ
  /-- Smoothness (`C^∞` over `ℝ`) on the open positive orthant `PaperLib.Analysis.posOrthant N`. -/
  contDiffOn_posOrthant : ContDiffOn ℝ (⊤ : ℕ∞) toFun (posOrthant N)
  /-- Canonical vanishing outside `PaperLib.Analysis.posOrthant N`. -/
  eq_zero_of_notMem : ∀ t ∉ posOrthant N, toFun t = 0

attribute [coe] PosOrthantSmooth.toFun

namespace PosOrthantSmooth

/-- Coercion of `PaperLib.Analysis.PosOrthantSmooth N` to functions `(Fin N → ℝ) → ℂ`. -/
instance instCoeFun (N : ℕ) : CoeFun (PosOrthantSmooth N) (fun _ ↦ (Fin N → ℝ) → ℂ) where
  coe := PosOrthantSmooth.toFun

@[simp]
theorem coe_mk {N : ℕ} (f : (Fin N → ℝ) → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (posOrthant N))
    (h0 : ∀ t ∉ posOrthant N, f t = 0) :
    ⇑(⟨f, hf, h0⟩ : PosOrthantSmooth N) = f := by
  rfl

/-- Extensionality of `PaperLib.Analysis.PosOrthantSmooth N` restricted to
`PaperLib.Analysis.posOrthant N`. -/
theorem ext_of_posOrthant {N : ℕ} {f g : PosOrthantSmooth N}
    (h : ∀ t ∈ posOrthant N, f t = g t) : f = g := by
  ext t
  by_cases ht : t ∈ posOrthant N
  · exact h t ht
  · rw [f.eq_zero_of_notMem t ht, g.eq_zero_of_notMem t ht]

/-- Two elements of `PaperLib.Analysis.PosOrthantSmooth N` are equal iff they agree on
`posOrthant N`. -/
theorem ext_posOrthant_iff {N : ℕ} {f g : PosOrthantSmooth N} :
    f = g ↔ ∀ t ∈ posOrthant N, f t = g t :=
  ⟨fun h _ _ ↦ h ▸ rfl, ext_of_posOrthant⟩

/-- Construct an element of `PaperLib.Analysis.PosOrthantSmooth N` from any function smooth on
`PaperLib.Analysis.posOrthant N` by clamping it to `0` outside
`PaperLib.Analysis.posOrthant N`. -/
noncomputable def mkOfContDiffOn {N : ℕ} (f : (Fin N → ℝ) → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (posOrthant N)) : PosOrthantSmooth N where
  toFun := Set.indicator (posOrthant N) f
  contDiffOn_posOrthant := hf.congr fun _ ht ↦ Set.indicator_of_mem ht f
  eq_zero_of_notMem := fun _ ht ↦ Set.indicator_of_notMem ht f

/-- Definitional unfolding of `PaperLib.Analysis.PosOrthantSmooth.mkOfContDiffOn`. -/
theorem mkOfContDiffOn_def {N : ℕ} (f : (Fin N → ℝ) → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (posOrthant N)) :
    ⇑(mkOfContDiffOn f hf) = Set.indicator (posOrthant N) f := by
  rfl

@[simp, grind =]
theorem mkOfContDiffOn_apply_of_mem {N : ℕ} (f : (Fin N → ℝ) → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (posOrthant N)) {t : Fin N → ℝ} (ht : t ∈ posOrthant N) :
    mkOfContDiffOn f hf t = f t := by
  exact Set.indicator_of_mem ht f

@[simp, grind =]
theorem mkOfContDiffOn_apply_of_notMem {N : ℕ} (f : (Fin N → ℝ) → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (posOrthant N)) {t : Fin N → ℝ} (ht : t ∉ posOrthant N) :
    mkOfContDiffOn f hf t = 0 := by
  exact Set.indicator_of_notMem ht f

/-- `ContDiffAt` regularity of `f : PosOrthantSmooth N` at every point of `posOrthant N`. -/
theorem contDiffAt_of_mem {N : ℕ} (f : PosOrthantSmooth N) {t : Fin N → ℝ}
    (ht : t ∈ posOrthant N) :
    ContDiffAt ℝ (⊤ : ℕ∞) (f : (Fin N → ℝ) → ℂ) t :=
  f.contDiffOn_posOrthant.contDiffAt ((isOpen_posOrthant N).mem_nhds ht)

/-- `DifferentiableAt` regularity of `f : PosOrthantSmooth N` at every point of `posOrthant N`. -/
theorem differentiableAt_of_mem {N : ℕ} (f : PosOrthantSmooth N) {t : Fin N → ℝ}
    (ht : t ∈ posOrthant N) :
    DifferentiableAt ℝ (f : (Fin N → ℝ) → ℂ) t :=
  (f.contDiffAt_of_mem ht).differentiableAt (by simp)

/-- Zero smooth function on `PaperLib.Analysis.posOrthant N`. -/
instance instZero (N : ℕ) : Zero (PosOrthantSmooth N) where
  zero := ⟨0, by exact contDiffOn_const, fun _ _ ↦ by rfl⟩

/-- Unit smooth function on `PaperLib.Analysis.posOrthant N`, equal to `1` on `posOrthant N` and
`0` off. -/
noncomputable instance instOne (N : ℕ) : One (PosOrthantSmooth N) where
  one := mkOfContDiffOn 1 (by exact contDiffOn_const)

/-- Pointwise addition on `PaperLib.Analysis.PosOrthantSmooth N`. -/
instance instAdd (N : ℕ) : Add (PosOrthantSmooth N) where
  add f g :=
    ⟨f + g, by exact f.contDiffOn_posOrthant.add g.contDiffOn_posOrthant, fun t ht ↦ by
      simp [f.eq_zero_of_notMem t ht, g.eq_zero_of_notMem t ht]⟩

/-- Pointwise negation on `PaperLib.Analysis.PosOrthantSmooth N`. -/
instance instNeg (N : ℕ) : Neg (PosOrthantSmooth N) where
  neg f :=
    ⟨-f, by exact f.contDiffOn_posOrthant.neg, fun t ht ↦ by simp [f.eq_zero_of_notMem t ht]⟩

/-- Pointwise subtraction on `PaperLib.Analysis.PosOrthantSmooth N`. -/
instance instSub (N : ℕ) : Sub (PosOrthantSmooth N) where
  sub f g :=
    ⟨f - g, by exact f.contDiffOn_posOrthant.sub g.contDiffOn_posOrthant, fun t ht ↦ by
      simp [f.eq_zero_of_notMem t ht, g.eq_zero_of_notMem t ht]⟩

/-- Pointwise multiplication on `PaperLib.Analysis.PosOrthantSmooth N`. -/
noncomputable instance instMul (N : ℕ) : Mul (PosOrthantSmooth N) where
  mul f g :=
    ⟨f * g, by exact f.contDiffOn_posOrthant.mul g.contDiffOn_posOrthant, fun t ht ↦ by
      simp [f.eq_zero_of_notMem t ht]⟩

/-- Complex scalar multiplication on `PaperLib.Analysis.PosOrthantSmooth N`. -/
noncomputable instance instSMulComplex (N : ℕ) : SMul ℂ (PosOrthantSmooth N) where
  smul c f :=
    ⟨fun t ↦ c * f t, by exact contDiffOn_const.mul f.contDiffOn_posOrthant, fun t ht ↦ by
      simp [f.eq_zero_of_notMem t ht]⟩

/-- Natural-number power on `PaperLib.Analysis.PosOrthantSmooth N`. -/
noncomputable instance instPow (N : ℕ) : Pow (PosOrthantSmooth N) ℕ where
  pow f m := mkOfContDiffOn (⇑f ^ m) (by exact f.contDiffOn_posOrthant.pow m)

@[simp, grind =]
theorem zero_apply {N : ℕ} (t : Fin N → ℝ) : (0 : PosOrthantSmooth N) t = 0 := by
  rfl

@[simp, grind =]
theorem one_apply_of_mem {N : ℕ} {t : Fin N → ℝ} (ht : t ∈ posOrthant N) :
    (1 : PosOrthantSmooth N) t = 1 := by
  exact Set.indicator_of_mem ht 1

@[simp, grind =]
theorem one_apply_of_notMem {N : ℕ} {t : Fin N → ℝ} (ht : t ∉ posOrthant N) :
    (1 : PosOrthantSmooth N) t = 0 := by
  exact Set.indicator_of_notMem ht 1

@[simp, grind =]
theorem add_apply {N : ℕ} (f g : PosOrthantSmooth N) (t : Fin N → ℝ) :
    (f + g) t = f t + g t := by
  rfl

@[simp, grind =]
theorem neg_apply {N : ℕ} (f : PosOrthantSmooth N) (t : Fin N → ℝ) :
    (-f) t = -f t := by
  rfl

@[simp, grind =]
theorem sub_apply {N : ℕ} (f g : PosOrthantSmooth N) (t : Fin N → ℝ) :
    (f - g) t = f t - g t := by
  rfl

@[simp, grind =]
theorem mul_apply {N : ℕ} (f g : PosOrthantSmooth N) (t : Fin N → ℝ) :
    (f * g) t = f t * g t := by
  rfl

@[simp, grind =]
theorem smul_apply {N : ℕ} (c : ℂ) (f : PosOrthantSmooth N) (t : Fin N → ℝ) :
    (c • f) t = c * f t := by
  rfl

@[simp, grind =]
theorem pow_apply_of_mem {N : ℕ} (f : PosOrthantSmooth N) (m : ℕ) {t : Fin N → ℝ}
    (ht : t ∈ posOrthant N) :
    (f ^ m) t = (f t) ^ m := by
  exact Set.indicator_of_mem ht _

@[simp, grind =]
theorem pow_apply_of_notMem {N : ℕ} (f : PosOrthantSmooth N) (m : ℕ) {t : Fin N → ℝ}
    (ht : t ∉ posOrthant N) :
    (f ^ m) t = 0 := by
  exact Set.indicator_of_notMem ht _

/-- Pointwise commutative ring structure on `PaperLib.Analysis.PosOrthantSmooth N`. -/
noncomputable instance instCommRing (N : ℕ) : CommRing (PosOrthantSmooth N) where
  add_assoc _ _ _ := by refine ext_of_posOrthant fun _ _ ↦ ?_; simp only [add_apply, add_assoc]
  zero_add _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [add_apply, zero_apply, zero_add]
  add_zero _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [add_apply, zero_apply, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [add_apply, neg_apply, zero_apply, neg_add_cancel]
  add_comm _ _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [add_apply]; exact add_comm _ _
  sub_eq_add_neg _ _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [sub_apply, add_apply, neg_apply, sub_eq_add_neg]
  mul_assoc _ _ _ := by refine ext_of_posOrthant fun _ _ ↦ ?_; simp only [mul_apply, mul_assoc]
  one_mul _ := by
    refine ext_of_posOrthant fun _ ht ↦ ?_
    rw [mul_apply, one_apply_of_mem ht, one_mul]
  mul_one _ := by
    refine ext_of_posOrthant fun _ ht ↦ ?_
    rw [mul_apply, one_apply_of_mem ht, mul_one]
  zero_mul _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [mul_apply, zero_apply, zero_mul]
  mul_zero _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [mul_apply, zero_apply, mul_zero]
  left_distrib _ _ _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [mul_apply, add_apply, mul_add]
  right_distrib _ _ _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [mul_apply, add_apply, add_mul]
  mul_comm _ _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [mul_apply]; exact mul_comm _ _
  npow m f := f ^ m
  npow_zero f := by
    refine ext_of_posOrthant fun _ ht ↦ ?_
    rw [pow_apply_of_mem f 0 ht, one_apply_of_mem ht, pow_zero]
  npow_succ m f := by
    refine ext_of_posOrthant fun _ ht ↦ ?_
    rw [pow_apply_of_mem f (m + 1) ht, mul_apply, pow_apply_of_mem f m ht, pow_succ]

/-- Pointwise `ℂ`-module structure on `PaperLib.Analysis.PosOrthantSmooth N`. -/
noncomputable instance instModule (N : ℕ) : Module ℂ (PosOrthantSmooth N) where
  one_smul _ := by refine ext_of_posOrthant fun _ _ ↦ ?_; simp only [smul_apply, one_mul]
  mul_smul _ _ _ := by refine ext_of_posOrthant fun _ _ ↦ ?_; simp only [smul_apply, mul_assoc]
  smul_zero _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [smul_apply, zero_apply, mul_zero]
  smul_add _ _ _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [smul_apply, add_apply, mul_add]
  add_smul _ _ _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [smul_apply, add_apply, add_mul]
  zero_smul _ := by
    refine ext_of_posOrthant fun _ _ ↦ ?_
    simp only [smul_apply, zero_apply, zero_mul]

/-- Pointwise `ℂ`-algebra structure on `PaperLib.Analysis.PosOrthantSmooth N`. -/
noncomputable instance instAlgebra (N : ℕ) : Algebra ℂ (PosOrthantSmooth N) :=
  Algebra.ofModule
    (fun _ _ _ ↦ by
      refine ext_of_posOrthant fun _ _ ↦ ?_
      simp only [mul_apply, smul_apply, mul_assoc])
    (fun _ _ _ ↦ by
      refine ext_of_posOrthant fun _ _ ↦ ?_
      simp only [mul_apply, smul_apply]
      exact mul_left_comm _ _ _)

@[simp, grind =]
theorem algebraMap_apply_of_mem {N : ℕ} (c : ℂ) {t : Fin N → ℝ} (ht : t ∈ posOrthant N) :
    algebraMap ℂ (PosOrthantSmooth N) c t = c := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_of_mem ht, mul_one]

@[simp, grind =]
theorem algebraMap_apply_of_notMem {N : ℕ} (c : ℂ) {t : Fin N → ℝ} (ht : t ∉ posOrthant N) :
    algebraMap ℂ (PosOrthantSmooth N) c t = 0 :=
  (algebraMap ℂ (PosOrthantSmooth N) c).eq_zero_of_notMem t ht

end PosOrthantSmooth

/-! ### Differential Operators on `PosOrthantSmooth N` -/

private lemma ext_posOrthant_end {N : ℕ} {S T : Module.End ℂ (PosOrthantSmooth N)}
    (h : ∀ (f : PosOrthantSmooth N) {t : Fin N → ℝ}, t ∈ posOrthant N → S f t = T f t) :
    S = T :=
  LinearMap.ext fun f ↦ PosOrthantSmooth.ext_of_posOrthant fun _ ht ↦ h f ht

private noncomputable def coordCLM {N : ℕ} (i : Fin N) : (Fin N → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)

private lemma coordCLM_apply {N : ℕ} (i : Fin N) (t : Fin N → ℝ) :
    coordCLM i t = (t i : ℂ) := by
  rfl

private lemma coordCLM_single {N : ℕ} (i j : Fin N) :
    coordCLM j (Pi.single i (1 : ℝ)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [coordCLM]
  · simp [coordCLM, hij]

/-- Coordinate partial-derivative operator `∂_{t_i}` on
`PaperLib.Analysis.PosOrthantSmooth N` as a `ℂ`-linear endomorphism. -/
noncomputable def orthantPartial (N : ℕ) (i : Fin N) : Module.End ℂ (PosOrthantSmooth N) where
  toFun f :=
    PosOrthantSmooth.mkOfContDiffOn
      (fun t ↦ fderiv ℝ (f : (Fin N → ℝ) → ℂ) t (Pi.single i (1 : ℝ))) <| by
      have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (f : (Fin N → ℝ) → ℂ)) (posOrthant N) :=
        ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_posOrthant N)).1
          f.contDiffOn_posOrthant).2
      exact ((ContinuousLinearMap.apply ℝ ℂ
        (Pi.single i (1 : ℝ) : Fin N → ℝ)).contDiff.fun_comp_contDiffOn hdf).congr fun _ _ ↦ rfl
  map_add' f g := by
    refine PosOrthantSmooth.ext_of_posOrthant fun t ht ↦ ?_
    rw [PosOrthantSmooth.add_apply, PosOrthantSmooth.mkOfContDiffOn_apply_of_mem _ _ ht,
      PosOrthantSmooth.mkOfContDiffOn_apply_of_mem _ _ ht,
      PosOrthantSmooth.mkOfContDiffOn_apply_of_mem _ _ ht]
    have hfg : ⇑(f + g) = (f : (Fin N → ℝ) → ℂ) + (g : (Fin N → ℝ) → ℂ) := rfl
    rw [hfg, fderiv_add (f.differentiableAt_of_mem ht) (g.differentiableAt_of_mem ht), add_apply]
  map_smul' c f := by
    refine PosOrthantSmooth.ext_of_posOrthant fun t ht ↦ ?_
    rw [RingHom.id_apply, PosOrthantSmooth.smul_apply,
      PosOrthantSmooth.mkOfContDiffOn_apply_of_mem _ _ ht,
      PosOrthantSmooth.mkOfContDiffOn_apply_of_mem _ _ ht]
    have hcf : ⇑(c • f) = c • (f : (Fin N → ℝ) → ℂ) := rfl
    rw [hcf, fderiv_const_smul (f.differentiableAt_of_mem ht) c, smul_apply, smul_eq_mul]

/-- Definitional characterization of `PaperLib.Analysis.orthantPartial` on
`PaperLib.Analysis.PosOrthantSmooth N`. -/
theorem orthantPartial_def (N : ℕ) (i : Fin N) (f : PosOrthantSmooth N) :
    ⇑(orthantPartial N i f) =
      Set.indicator (posOrthant N)
        (fun t ↦ fderiv ℝ (f : (Fin N → ℝ) → ℂ) t (Pi.single i (1 : ℝ))) := by
  rfl

@[simp, grind =]
theorem orthantPartial_apply_of_mem (N : ℕ) (i : Fin N) (f : PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∈ posOrthant N) :
    orthantPartial N i f t = fderiv ℝ (f : (Fin N → ℝ) → ℂ) t (Pi.single i (1 : ℝ)) := by
  rw [orthantPartial_def]
  exact Set.indicator_of_mem ht _

@[simp, grind =]
theorem orthantPartial_apply_of_notMem (N : ℕ) (i : Fin N) (f : PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∉ posOrthant N) :
    orthantPartial N i f t = 0 :=
  (orthantPartial N i f).eq_zero_of_notMem t ht

/-- Coordinate multiplication operator `f ↦ (t ↦ t_i * f(t))` on
`PaperLib.Analysis.PosOrthantSmooth N` as a `ℂ`-linear endomorphism. -/
noncomputable def orthantCoord (N : ℕ) (i : Fin N) : Module.End ℂ (PosOrthantSmooth N) where
  toFun f :=
    ⟨fun t ↦ (t i : ℂ) * f t,
      (coordCLM i).contDiff.contDiffOn.mul f.contDiffOn_posOrthant,
      fun t ht ↦ by simp [f.eq_zero_of_notMem t ht]⟩
  map_add' _ _ := by
    refine PosOrthantSmooth.ext_of_posOrthant fun _ _ ↦ ?_
    simp only [PosOrthantSmooth.add_apply, mul_add]
  map_smul' _ _ := by
    refine PosOrthantSmooth.ext_of_posOrthant fun _ _ ↦ ?_
    simp only [RingHom.id_apply, PosOrthantSmooth.smul_apply]
    exact mul_left_comm _ _ _

/-- Definitional unfolding of `PaperLib.Analysis.orthantCoord`. -/
theorem orthantCoord_def (N : ℕ) (i : Fin N) (f : PosOrthantSmooth N) (t : Fin N → ℝ) :
    orthantCoord N i f t = (t i : ℂ) * f t := by
  rfl

@[simp, grind =]
theorem orthantCoord_apply (N : ℕ) (i : Fin N) (f : PosOrthantSmooth N) (t : Fin N → ℝ) :
    orthantCoord N i f t = (t i : ℂ) * f t := by
  rfl

/-- Shifted Euler differential operator `t_i ∂_{t_i} + i λ_i` on
`PaperLib.Analysis.PosOrthantSmooth N` for a real shift vector `lam : Fin N → ℝ`. -/
noncomputable def orthantEuler (N : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    Module.End ℂ (PosOrthantSmooth N) :=
  orthantCoord N i * orthantPartial N i + (Complex.I * (lam i : ℂ)) • 1

/-- Definitional unfolding of `PaperLib.Analysis.orthantEuler`. -/
theorem orthantEuler_def (N : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    orthantEuler N lam i =
      orthantCoord N i * orthantPartial N i + (Complex.I * (lam i : ℂ)) • 1 := by
  rfl

@[simp, grind =]
theorem orthantEuler_apply_of_mem (N : ℕ) (lam : Fin N → ℝ) (i : Fin N) (f : PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∈ posOrthant N) :
    orthantEuler N lam i f t =
      (t i : ℂ) * fderiv ℝ (f : (Fin N → ℝ) → ℂ) t (Pi.single i (1 : ℝ)) +
        Complex.I * (lam i : ℂ) * f t := by
  rw [orthantEuler_def]
  simp [ht]

/-- Oscillator annihilation/derivative generator `E_i = c ∂_{t_i}` on `PosOrthantSmooth N`. -/
noncomputable def orthantE (N : ℕ) (c : ℂ) (i : Fin N) : Module.End ℂ (PosOrthantSmooth N) :=
  c • orthantPartial N i

/-- Definitional unfolding of `PaperLib.Analysis.orthantE`. -/
theorem orthantE_def (N : ℕ) (c : ℂ) (i : Fin N) :
    orthantE N c i = c • orthantPartial N i := by
  rfl

@[simp, grind =]
theorem orthantE_apply_of_mem (N : ℕ) (c : ℂ) (i : Fin N) (f : PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∈ posOrthant N) :
    orthantE N c i f t = c * fderiv ℝ (f : (Fin N → ℝ) → ℂ) t (Pi.single i (1 : ℝ)) := by
  rw [orthantE_def]
  simp [ht]

/-- Oscillator creation/coordinate generator `F_i = t_i` on `PosOrthantSmooth N`. -/
noncomputable def orthantF (N : ℕ) (i : Fin N) : Module.End ℂ (PosOrthantSmooth N) :=
  orthantCoord N i

/-- Definitional unfolding of `PaperLib.Analysis.orthantF`. -/
theorem orthantF_def (N : ℕ) (i : Fin N) : orthantF N i = orthantCoord N i := by
  rfl

@[simp, grind =]
theorem orthantF_apply (N : ℕ) (i : Fin N) (f : PosOrthantSmooth N) (t : Fin N → ℝ) :
    orthantF N i f t = (t i : ℂ) * f t := by
  rfl

/-- Oscillator Cartan/Euler generator `H_i = t_i ∂_{t_i} + i λ_i` on `PosOrthantSmooth N`. -/
noncomputable def orthantH (N : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    Module.End ℂ (PosOrthantSmooth N) :=
  orthantEuler N lam i

/-- Definitional unfolding of `PaperLib.Analysis.orthantH`. -/
theorem orthantH_def (N : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    orthantH N lam i = orthantEuler N lam i := by
  rfl

@[simp, grind =]
theorem orthantH_apply_of_mem (N : ℕ) (lam : Fin N → ℝ) (i : Fin N) (f : PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∈ posOrthant N) :
    orthantH N lam i f t =
      (t i : ℂ) * fderiv ℝ (f : (Fin N → ℝ) → ℂ) t (Pi.single i (1 : ℝ)) +
        Complex.I * (lam i : ℂ) * f t :=
  orthantEuler_apply_of_mem N lam i f ht

/-- Oscillator central scalar generator `C = c · 1` on `PosOrthantSmooth N`. -/
noncomputable def orthantC (N : ℕ) (c : ℂ) : Module.End ℂ (PosOrthantSmooth N) :=
  c • 1

/-- Definitional unfolding of `PaperLib.Analysis.orthantC`. -/
theorem orthantC_def (N : ℕ) (c : ℂ) : orthantC N c = c • 1 := by
  rfl

@[simp, grind =]
theorem orthantC_apply (N : ℕ) (c : ℂ) (f : PosOrthantSmooth N) (t : Fin N → ℝ) :
    orthantC N c f t = c * f t := by
  rw [orthantC_def]
  simp

/-! ### Exact Commutator and Weyl–Euler Relations on `PosOrthantSmooth N` -/

/-- Leibniz product rule `∂_{t_i} ∘ t_j = t_j ∘ ∂_{t_i} + δ_{i,j}` in
`Module.End ℂ (PosOrthantSmooth N)`. -/
theorem orthantPartial_mul_orthantCoord (N : ℕ) (i j : Fin N) :
    orthantPartial N i * orthantCoord N j =
      orthantCoord N j * orthantPartial N i + if i = j then 1 else 0 := by
  refine ext_posOrthant_end fun f {t} ht ↦ ?_
  have hfn : ⇑(orthantCoord N j f) = (coordCLM j : (Fin N → ℝ) → ℂ) * (f : (Fin N → ℝ) → ℂ) := by
    ext s
    rfl
  have hmul := ((coordCLM j).hasFDerivAt (x := t)).mul (f.differentiableAt_of_mem ht).hasFDerivAt
  have heval : orthantPartial N i (orthantCoord N j f) t =
      (t j : ℂ) * orthantPartial N i f t + (if i = j then 1 else 0) * f t := by
    rw [orthantPartial_apply_of_mem N i _ ht, hfn, hmul.fderiv]
    simp only [add_apply, smul_apply, coordCLM_apply, orthantPartial_apply_of_mem N i f ht,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Pi.single_eq_same, Complex.ofReal_one]
      ring
    · simp only [hij, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hij), Complex.ofReal_zero]
      ring
  by_cases hij : i = j
  · subst hij
    simp [heval]
  · simp [heval, hij]

/-- Canonical Heisenberg commutation relation `⁅∂_{t_i}, t_j⁆ = δ_{i,j}` on `PosOrthantSmooth N`. -/
theorem lie_orthantPartial_orthantCoord (N : ℕ) (i j : Fin N) :
    ⁅orthantPartial N i, orthantCoord N j⁆ = if i = j then 1 else 0 := by
  rw [Ring.lie_def, orthantPartial_mul_orthantCoord, add_sub_cancel_left]

/-- Coordinate partial derivatives commute on `PosOrthantSmooth N` by symmetry of second Fréchet
derivatives on the open positive orthant. -/
theorem commute_orthantPartial (N : ℕ) (i j : Fin N) :
    Commute (orthantPartial N i) (orthantPartial N j) := by
  change orthantPartial N i * orthantPartial N j = orthantPartial N j * orthantPartial N i
  refine ext_posOrthant_end fun f {t} ht ↦ ?_
  have hsecond : ∀ a b : Fin N,
      orthantPartial N a (orthantPartial N b f) t =
        fderiv ℝ (fderiv ℝ (f : (Fin N → ℝ) → ℂ)) t
          (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
    intro a b
    let evalB : ((Fin N → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ (Pi.single b (1 : ℝ) : Fin N → ℝ)
    have hev : (orthantPartial N b f : (Fin N → ℝ) → ℂ) =ᶠ[𝓝 t]
        evalB ∘ fderiv ℝ (f : (Fin N → ℝ) → ℂ) := by
      filter_upwards [(isOpen_posOrthant N).mem_nhds ht] with s hs
      exact orthantPartial_apply_of_mem N b f hs
    have hdf_cont : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (f : (Fin N → ℝ) → ℂ)) t :=
      (((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_posOrthant N)).1
        f.contDiffOn_posOrthant).2).contDiffAt ((isOpen_posOrthant N).mem_nhds ht)
    have hdf_diff : DifferentiableAt ℝ (fderiv ℝ (f : (Fin N → ℝ) → ℂ)) t :=
      hdf_cont.differentiableAt (by simp)
    have hcomp := evalB.hasFDerivAt.comp t hdf_diff.hasFDerivAt
    rw [orthantPartial_apply_of_mem N a _ ht, hev.fderiv_eq, hcomp.fderiv]
    rfl
  simp only [mul_apply_eq_comp, hsecond]
  exact ((f.contDiffAt_of_mem ht).isSymmSndFDerivAt (by simp)).eq
    (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

/-- Coordinate multiplication operators commute on `PosOrthantSmooth N`. -/
theorem commute_orthantCoord (N : ℕ) (i j : Fin N) :
    Commute (orthantCoord N i) (orthantCoord N j) := by
  change orthantCoord N i * orthantCoord N j = orthantCoord N j * orthantCoord N i
  refine ext_posOrthant_end fun f {t} _ ↦ ?_
  simp only [mul_apply_eq_comp, orthantCoord_apply]
  ring

/-- Distinct coordinate partials and coordinate multiplications commute (`i ≠ j`). -/
theorem commute_orthantPartial_orthantCoord_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Commute (orthantPartial N i) (orthantCoord N j) := by
  rw [Commute, SemiconjBy, orthantPartial_mul_orthantCoord]
  simp [hij]

/-- Centrality of `PaperLib.Analysis.orthantC N c` in
`Module.End ℂ (PosOrthantSmooth N)`. -/
theorem commute_orthantC (N : ℕ) (c : ℂ) (T : Module.End ℂ (PosOrthantSmooth N)) :
    Commute (orthantC N c) T := by
  rw [Commute, SemiconjBy, orthantC_def]
  simp

@[simp, grind =]
theorem lie_orthantC_left (N : ℕ) (c : ℂ) (T : Module.End ℂ (PosOrthantSmooth N)) :
    ⁅orthantC N c, T⁆ = 0 := by
  rw [Ring.lie_def, (commute_orthantC N c T).eq, sub_self]

@[simp, grind =]
theorem lie_orthantC_right (N : ℕ) (c : ℂ) (T : Module.End ℂ (PosOrthantSmooth N)) :
    ⁅T, orthantC N c⁆ = 0 := by
  rw [Ring.lie_def, (commute_orthantC N c T).eq, sub_self]

private lemma smul_sub_end (N : ℕ) (c : ℂ) (S T : Module.End ℂ (PosOrthantSmooth N)) :
    c • S - c • T = c • (S - T) :=
  ext_posOrthant_end fun _ {_} _ ↦ by simp [mul_sub]

/-- Heisenberg bracket `⁅E_i, F_j⁆ = δ_{i,j} C` in `Module.End ℂ (PosOrthantSmooth N)`. -/
@[simp, grind =]
theorem lie_orthantE_orthantF (N : ℕ) (c : ℂ) (i j : Fin N) :
    ⁅orthantE N c i, orthantF N j⁆ = if i = j then orthantC N c else 0 := by
  rw [orthantE_def, orthantF_def, orthantC_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm,
    smul_sub_end, ← Ring.lie_def, lie_orthantPartial_orthantCoord]
  split_ifs <;> simp

/-- Creation–annihilation commutation for distinct indices (`i ≠ j`): `Commute (E_i) (F_j)`. -/
theorem commute_orthantE_orthantF_of_ne {N : ℕ} (c : ℂ) {i j : Fin N} (hij : i ≠ j) :
    Commute (orthantE N c i) (orthantF N j) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, ← Ring.lie_def, lie_orthantE_orthantF]
  simp [hij]

/-- Euler bracket `⁅E_i, H_j⁆ = δ_{i,j} E_i` in `Module.End ℂ (PosOrthantSmooth N)`. -/
@[simp, grind =]
theorem lie_orthantE_orthantH (N : ℕ) (c : ℂ) (lam : Fin N → ℝ) (i j : Fin N) :
    ⁅orthantE N c i, orthantH N lam j⁆ = if i = j then orthantE N c i else 0 := by
  have hC : Commute (orthantE N c i) ((Complex.I * (lam j : ℂ)) • 1) :=
    (commute_orthantC N (Complex.I * (lam j : ℂ)) (orthantE N c i)).symm
  have hdrop :
      ⁅orthantE N c i, orthantH N lam j⁆ =
        orthantE N c i * (orthantCoord N j * orthantPartial N j) -
          (orthantCoord N j * orthantPartial N j) * orthantE N c i := by
    rw [orthantH_def, orthantEuler_def, Ring.lie_def, mul_add, add_mul, hC.eq,
      add_sub_add_right_eq_sub]
  rw [hdrop, orthantE_def, smul_mul_assoc, mul_smul_comm, smul_sub_end]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← mul_assoc, orthantPartial_mul_orthantCoord]
    simp [add_mul]
  · simp only [hij, ↓reduceIte]
    have h1 : (orthantPartial N i * orthantCoord N j) * orthantPartial N j =
        orthantCoord N j * (orthantPartial N i * orthantPartial N j) := by
      rw [(commute_orthantPartial_orthantCoord_of_ne hij).eq, mul_assoc]
    rw [← mul_assoc, h1, (commute_orthantPartial N i j).eq, ← mul_assoc, sub_self, smul_zero]

/-- Dual Euler bracket `⁅F_i, H_j⁆ = -δ_{i,j} F_i` in `Module.End ℂ (PosOrthantSmooth N)`. -/
@[simp, grind =]
theorem lie_orthantF_orthantH (N : ℕ) (lam : Fin N → ℝ) (i j : Fin N) :
    ⁅orthantF N i, orthantH N lam j⁆ = if i = j then -orthantF N i else 0 := by
  have hC : Commute (orthantF N i) ((Complex.I * (lam j : ℂ)) • 1) :=
    (commute_orthantC N (Complex.I * (lam j : ℂ)) (orthantF N i)).symm
  have hdrop :
      ⁅orthantF N i, orthantH N lam j⁆ =
        orthantF N i * (orthantCoord N j * orthantPartial N j) -
          (orthantCoord N j * orthantPartial N j) * orthantF N i := by
    rw [orthantH_def, orthantEuler_def, Ring.lie_def, mul_add, add_mul, hC.eq,
      add_sub_add_right_eq_sub]
  rw [hdrop, orthantF_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [mul_assoc (orthantCoord N i) (orthantPartial N i) (orthantCoord N i),
      orthantPartial_mul_orthantCoord]
    simp [mul_add, ← mul_assoc]
  · simp only [hij, ↓reduceIte]
    have h1 : (orthantCoord N j * orthantPartial N j) * orthantCoord N i =
        orthantCoord N i * (orthantCoord N j * orthantPartial N j) := by
      calc
        (orthantCoord N j * orthantPartial N j) * orthantCoord N i
            = orthantCoord N j * (orthantCoord N i * orthantPartial N j) := by
              rw [mul_assoc, (commute_orthantPartial_orthantCoord_of_ne (Ne.symm hij)).eq]
        _ = orthantCoord N i * (orthantCoord N j * orthantPartial N j) := by
              rw [← mul_assoc, (commute_orthantCoord N j i).eq, mul_assoc]
    rw [h1, sub_self]

/-- Derivative generators commute pairwise: `Commute (E_i) (E_j)`. -/
theorem commute_orthantE (N : ℕ) (c₁ c₂ : ℂ) (i j : Fin N) :
    Commute (orthantE N c₁ i) (orthantE N c₂ j) := by
  rw [orthantE_def, orthantE_def]
  exact ((commute_orthantPartial N i j).smul_left c₁).smul_right c₂

/-- Lie bracket `⁅E_i, E_j⁆ = 0` in `Module.End ℂ (PosOrthantSmooth N)`. -/
@[simp, grind =]
theorem lie_orthantE_orthantE (N : ℕ) (c : ℂ) (i j : Fin N) :
    ⁅orthantE N c i, orthantE N c j⁆ = 0 := by
  rw [Ring.lie_def, (commute_orthantE N c c i j).eq, sub_self]

/-- Coordinate generators commute pairwise: `Commute (F_i) (F_j)`. -/
theorem commute_orthantF (N : ℕ) (i j : Fin N) :
    Commute (orthantF N i) (orthantF N j) :=
  commute_orthantCoord N i j

/-- Lie bracket `⁅F_i, F_j⁆ = 0` in `Module.End ℂ (PosOrthantSmooth N)`. -/
@[simp, grind =]
theorem lie_orthantF_orthantF (N : ℕ) (i j : Fin N) :
    ⁅orthantF N i, orthantF N j⁆ = 0 := by
  rw [Ring.lie_def, (commute_orthantF N i j).eq, sub_self]

/-- Unshifted Euler operators `t_i ∂_{t_i}` commute pairwise across all indices `i, j : Fin N`. -/
theorem commute_orthantCoord_mul_orthantPartial (N : ℕ) (i j : Fin N) :
    Commute (orthantCoord N i * orthantPartial N i) (orthantCoord N j * orthantPartial N j) := by
  by_cases hij : i = j
  · subst hij
    exact Commute.refl _
  · refine Commute.mul_left ?_ ?_
    · exact (commute_orthantCoord N i j).mul_right
        (commute_orthantPartial_orthantCoord_of_ne (Ne.symm hij)).symm
    · exact (commute_orthantPartial_orthantCoord_of_ne hij).mul_right
        (commute_orthantPartial N i j)

/-- Shifted Euler generators commute pairwise: `Commute (H_i) (H_j)`. -/
theorem commute_orthantH (N : ℕ) (lam : Fin N → ℝ) (i j : Fin N) :
    Commute (orthantH N lam i) (orthantH N lam j) := by
  rw [orthantH_def, orthantH_def, orthantEuler_def, orthantEuler_def, ← orthantC_def,
    ← orthantC_def]
  exact ((commute_orthantCoord_mul_orthantPartial N i j).add_right
    (commute_orthantC N _ _).symm).add_left ((commute_orthantC N _ _).add_right
      (commute_orthantC N _ _))

/-- Lie bracket `⁅H_i, H_j⁆ = 0` in `Module.End ℂ (PosOrthantSmooth N)`. -/
@[simp, grind =]
theorem lie_orthantH_orthantH (N : ℕ) (lam : Fin N → ℝ) (i j : Fin N) :
    ⁅orthantH N lam i, orthantH N lam j⁆ = 0 := by
  rw [Ring.lie_def, (commute_orthantH N lam i j).eq, sub_self]

/-- Unshifted Euler operator identity `H_j - (i λ_j) • 1 = t_j ∂_{t_j}`. -/
theorem orthantH_sub_smul_eq (N : ℕ) (lam : Fin N → ℝ) (j : Fin N) :
    orthantH N lam j - (Complex.I * (lam j : ℂ)) • 1 =
      orthantCoord N j * orthantPartial N j := by
  rw [orthantH_def, orthantEuler_def, add_sub_cancel_right]

/-- Euler factorization `F_j * E_j = C * (H_j - i λ_j)` in `Module.End ℂ (PosOrthantSmooth N)`
for every `c : ℂ` and `lam : Fin N → ℝ`. -/
theorem orthantF_mul_orthantE (N : ℕ) (c : ℂ) (lam : Fin N → ℝ) (j : Fin N) :
    orthantF N j * orthantE N c j =
      orthantC N c * (orthantH N lam j - (Complex.I * (lam j : ℂ)) • 1) := by
  rw [orthantH_sub_smul_eq, orthantF_def, orthantE_def, orthantC_def, mul_smul_comm,
    smul_mul_assoc, one_mul]

/-- Shift relation `(H_j - i λ_j) * E_j = E_j * ((H_j - i λ_j) - 1)` in
`Module.End ℂ (PosOrthantSmooth N)` for every `c : ℂ` and `lam : Fin N → ℝ`. -/
theorem orthantH_sub_mul_orthantE (N : ℕ) (c : ℂ) (lam : Fin N → ℝ) (j : Fin N) :
    (orthantH N lam j - (Complex.I * (lam j : ℂ)) • 1) * orthantE N c j =
      orthantE N c j * ((orthantH N lam j - (Complex.I * (lam j : ℂ)) • 1) - 1) := by
  rw [orthantH_sub_smul_eq, orthantE_def, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [mul_sub, mul_one, ← mul_assoc (orthantPartial N j), orthantPartial_mul_orthantCoord]
  simp [add_mul]

/-- Single-index Weyl–Euler normal ordering on `PosOrthantSmooth N` for arbitrary `c : ℂ`:
`(F_j)^m * (E_j)^m = C^m * fallingFactorialProd (H_j - i λ_j) m`. -/
theorem orthantF_pow_mul_orthantE_pow (N : ℕ) (c : ℂ) (lam : Fin N → ℝ) (j : Fin N) (m : ℕ) :
    (orthantF N j) ^ m * (orthantE N c j) ^ m =
      (orthantC N c) ^ m *
        PaperLib.Ring.fallingFactorialProd
          (orthantH N lam j - (Complex.I * (lam j : ℂ)) • 1) m :=
  PaperLib.Ring.pow_mul_pow_eq_pow_mul_fallingFactorialProd
    (orthantF_mul_orthantE N c lam j)
    (orthantH_sub_mul_orthantE N c lam j)
    (commute_orthantC N c (orthantF N j))
    m

/-- Multi-index Casimir-type polynomial identity on `PosOrthantSmooth N`:
`∏_{j=0}^{N-1} (F_j * E_j)^{μ_j} = ∏_{j=0}^{N-1} (C^{μ_j} * (H_j - i λ_j)^{μ_j})`. -/
theorem finRange_prod_orthantF_mul_orthantE_pow (N : ℕ) (c : ℂ) (lam : Fin N → ℝ)
    (μ : Fin N → ℕ) :
    ((List.finRange N).map fun j ↦ (orthantF N j * orthantE N c j) ^ (μ j)).prod =
      ((List.finRange N).map fun j ↦
        (orthantC N c) ^ (μ j) *
          (orthantH N lam j - (Complex.I * (lam j : ℂ)) • 1) ^ (μ j)).prod :=
  PaperLib.Ring.finRange_prod_mul_pow_eq
    (fun j ↦ orthantF_mul_orthantE N c lam j)
    (fun j ↦ commute_orthantC N c (orthantH N lam j - (Complex.I * (lam j : ℂ)) • 1))
    μ

/-- Ordered multi-index Weyl–Euler normal ordering on `PosOrthantSmooth N` for arbitrary `c : ℂ`:
`(∏ F_j^{μ_j}) * (∏ E_j^{μ_j}) = C^{∑ μ_j} * ∏ fallingFactorialProd (H_j - i λ_j) (μ_j)`. -/
theorem finRange_prod_orthantF_pow_mul_orthantE_pow (N : ℕ) (c : ℂ) (lam : Fin N → ℝ)
    (μ : Fin N → ℕ) :
    ((List.finRange N).map fun j ↦ (orthantF N j) ^ (μ j)).prod *
        ((List.finRange N).map fun j ↦ (orthantE N c j) ^ (μ j)).prod =
      (orthantC N c) ^ (∑ j, μ j) *
        ((List.finRange N).map fun j ↦
          PaperLib.Ring.fallingFactorialProd
            (orthantH N lam j - (Complex.I * (lam j : ℂ)) • 1) (μ j)).prod :=
  PaperLib.Ring.finRange_prod_pow_mul_prod_pow_eq
    (fun j ↦ orthantF_mul_orthantE N c lam j)
    (fun j ↦ orthantH_sub_mul_orthantE N c lam j)
    (fun j ↦ commute_orthantC N c (orthantF N j))
    (fun j ↦ commute_orthantC N c (orthantH N lam j - (Complex.I * (lam j : ℂ)) • 1))
    (fun _ _ hij ↦ commute_orthantE_orthantF_of_ne c hij)
    μ

/-! ### Exponential Right-Vector Witness `psiR` -/

private noncomputable def negSumCoordCLM (N : ℕ) : (Fin N → ℝ) →L[ℝ] ℂ :=
  -∑ i : Fin N, coordCLM i

private lemma negSumCoordCLM_apply (N : ℕ) (t : Fin N → ℝ) :
    negSumCoordCLM N t = -∑ i : Fin N, (t i : ℂ) := by
  simp [negSumCoordCLM, coordCLM_apply]

private lemma negSumCoordCLM_single (N : ℕ) (i : Fin N) :
    negSumCoordCLM N (Pi.single i (1 : ℝ)) = -1 := by
  simp [negSumCoordCLM, coordCLM_single]

/-- Smooth exponential right-vector `ψ_R(t) = exp(-∑_{i=1}^N t_i)` in `PosOrthantSmooth N`. -/
noncomputable def psiR (N : ℕ) : PosOrthantSmooth N :=
  PosOrthantSmooth.mkOfContDiffOn (fun t ↦ Complex.exp (-∑ i : Fin N, (t i : ℂ))) <| by
    exact ((negSumCoordCLM N).contDiff.contDiffOn.cexp).congr fun t _ ↦ by
      simp [negSumCoordCLM_apply]

/-- Definitional unfolding of `PaperLib.Analysis.psiR`. -/
theorem psiR_def (N : ℕ) :
    ⇑(psiR N) =
      Set.indicator (posOrthant N) (fun t ↦ Complex.exp (-∑ i : Fin N, (t i : ℂ))) := by
  rfl

@[simp, grind =]
theorem psiR_apply_of_mem (N : ℕ) {t : Fin N → ℝ} (ht : t ∈ posOrthant N) :
    psiR N t = Complex.exp (-∑ i : Fin N, (t i : ℂ)) := by
  rw [psiR_def]
  exact Set.indicator_of_mem ht _

@[simp, grind =]
theorem psiR_apply_of_notMem (N : ℕ) {t : Fin N → ℝ} (ht : t ∉ posOrthant N) :
    psiR N t = 0 :=
  (psiR N).eq_zero_of_notMem t ht

/-- `PaperLib.Analysis.psiR N` is non-vanishing at
`(1, …, 1) ∈ PaperLib.Analysis.posOrthant N`. -/
theorem psiR_ones_ne_zero (N : ℕ) : psiR N (fun _ ↦ 1) ≠ 0 := by
  rw [psiR_apply_of_mem N (ones_mem_posOrthant N)]
  exact Complex.exp_ne_zero _

/-- `PaperLib.Analysis.psiR N` is a nonzero vector in `PaperLib.Analysis.PosOrthantSmooth N` for
every `N : ℕ`. -/
theorem psiR_ne_zero (N : ℕ) : psiR N ≠ 0 := by
  intro h0
  exact psiR_ones_ne_zero N (by rw [h0, PosOrthantSmooth.zero_apply])

/-- Eigenfunction equation `∂_{t_i} ψ_R = -ψ_R` in
`PaperLib.Analysis.PosOrthantSmooth N`. -/
@[simp, grind =]
theorem orthantPartial_psiR (N : ℕ) (i : Fin N) :
    orthantPartial N i (psiR N) = -psiR N := by
  refine PosOrthantSmooth.ext_of_posOrthant fun t ht ↦ ?_
  have hev : (psiR N : (Fin N → ℝ) → ℂ) =ᶠ[𝓝 t]
      fun s ↦ Complex.exp (negSumCoordCLM N s) := by
    filter_upwards [(isOpen_posOrthant N).mem_nhds ht] with s hs
    rw [psiR_apply_of_mem N hs, negSumCoordCLM_apply]
  have hcomp := ((negSumCoordCLM N).hasFDerivAt (x := t)).cexp
  rw [orthantPartial_apply_of_mem N i (psiR N) ht, hev.fderiv_eq, hcomp.fderiv,
    smul_apply, negSumCoordCLM_single]
  simp [psiR_apply_of_mem N ht, negSumCoordCLM_apply]

/-- Scaled annihilation equation `E_i ψ_R = (-c) • ψ_R` in
`PaperLib.Analysis.PosOrthantSmooth N`. -/
@[simp, grind =]
theorem orthantE_psiR (N : ℕ) (c : ℂ) (i : Fin N) :
    orthantE N c i (psiR N) = (-c) • psiR N := by
  rw [orthantE_def, LinearMap.smul_apply, orthantPartial_psiR, smul_neg, neg_smul]

/-- Unit-central-charge annihilation equation `E_i ψ_R = -ψ_R` (`c = 1`). -/
theorem orthantE_one_psiR (N : ℕ) (i : Fin N) :
    orthantE N 1 i (psiR N) = -psiR N := by
  rw [orthantE_psiR, neg_one_smul]

/-- Concrete intended-domain sharpness witness: for every `i : Fin N` and `c ≠ 0`, the operators
`(F_i * E_i) ^ 2` and `(F_i) ^ 2 * (E_i) ^ 2` are distinct in
`Module.End ℂ (PosOrthantSmooth N)`. -/
theorem orthantF_mul_orthantE_sq_ne {N : ℕ} {c : ℂ} (hc : c ≠ 0) (i : Fin N) :
    (orthantF N i * orthantE N c i) ^ 2 ≠ (orthantF N i) ^ 2 * (orthantE N c i) ^ 2 := by
  refine PaperLib.Ring.sq_mul_ne_sq_mul_sq_of_ne_zero
    (orthantF_mul_orthantE N c 0 i)
    (orthantH_sub_mul_orthantE N c 0 i)
    (commute_orthantC N c (orthantF N i))
    (commute_orthantC N c (orthantH N 0 i - (Complex.I * ((0 : Fin N → ℝ) i : ℂ)) • 1)) ?_
  intro hzero
  have heval : (orthantC N c * (orthantF N i * orthantE N c i)) (psiR N) (fun _ ↦ 1) = 0 := by
    rw [hzero, LinearMap.zero_apply, PosOrthantSmooth.zero_apply]
  simp only [mul_apply_eq_comp, orthantE_psiR, orthantC_apply, orthantF_apply,
    PosOrthantSmooth.smul_apply, Complex.ofReal_one, one_mul] at heval
  have hprod : c * (-c * psiR N (fun _ ↦ 1)) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero (neg_ne_zero.mpr hc) (psiR_ones_ne_zero N))
  exact hprod heval

end PaperLib.Analysis
