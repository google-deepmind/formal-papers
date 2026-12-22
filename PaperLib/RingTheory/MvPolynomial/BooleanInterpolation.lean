/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MvPolynomial.BooleanRing
public import Mathlib.Algebra.Ring.Aut

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Multilinear Lagrange Interpolation and Automorphisms of Boolean Polynomial Rings

For any commutative ring `K` and any `m : ℕ`, the Boolean polynomial ring
`MvPolynomial.BooleanPolynomialRing K m`, i.e.,
`K[x_0, ..., x_{m-1}] / (x_0^2 - x_0, ..., x_{m-1}^2 - x_{m-1})`, admits canonical ring and
`K`-algebra isomorphisms onto the product ring `(Fin m → Bool) → K` of `K`-valued functions on
the `m`-dimensional Boolean cube, established via evaluation at `{0, 1}`-tuples and multilinear
Lagrange minterm interpolation. When `K` is an integral domain, the `K`-algebra automorphism group
of `BooleanPolynomialRing K m` is canonically isomorphic to the symmetric group
`Equiv.Perm (Fin m → Bool)`, specializing over `K = ℤ` to
`RingAut (BooleanPolynomialRing ℤ m) ≃* Equiv.Perm (Fin m → Bool)`.

## Main definitions

* `PaperLib.MvPolynomial.BooleanPolynomialRing.boolToRing`: embedding `Fin m → Bool` into
  `Fin m → K` via `true ↦ 1`, `false ↦ 0`.
* `PaperLib.MvPolynomial.BooleanPolynomialRing.evalBool`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.evalAllBool`: evaluation ring homomorphisms at a
  single Boolean tuple and simultaneously on the full cube.
* `PaperLib.MvPolynomial.BooleanPolynomialRing.literalPoly`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.mintermPoly`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.interpPoly`: coordinate literals, Lagrange minterms,
  and multilinear interpolation polynomials over any commutative ring `K`.
* `PaperLib.MvPolynomial.BooleanPolynomialRing.equivFunBool`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.algEquivFunBool`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.equivFinFun`: canonical ring and `K`-algebra
  isomorphisms from `BooleanPolynomialRing K m` to `(Fin m → Bool) → K` and `Fin (2 ^ m) → K`.
* `PaperLib.MvPolynomial.BooleanPolynomialRing.endActBool`: contravariant action of a `K`-algebra
  endomorphism of `BooleanPolynomialRing K m` on `Fin m → Bool` over an integral domain `K`.
* `PaperLib.MvPolynomial.BooleanPolynomialRing.algAutEquivPerm`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.ringAutIntEquivPerm`: canonical group isomorphisms
  identifying `K`-algebra automorphisms (for any integral domain `K`) and `ℤ`-ring automorphisms
  with `Equiv.Perm (Fin m → Bool)`.

## Main results

* `PaperLib.MvPolynomial.BooleanPolynomialRing.sum_mintermPoly`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.degreeOf_interpPoly_le`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.eval_interpPoly`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.eq_interpPoly_of_degreeOf_le_one_of_eval_eq`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.mk_interpPoly_eval`: partition of unity,
  multilinearity (`degreeOf ≤ 1`), Kronecker-delta evaluation, uniqueness of multilinear
  interpolation, and quotient-ring representation.
* `PaperLib.MvPolynomial.BooleanPolynomialRing.mk_mintermPoly_sq`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.mk_mintermPoly_mul_of_ne`: orthogonal idempotents
  in `BooleanPolynomialRing K m`.
* `PaperLib.MvPolynomial.BooleanPolynomialRing.mem_fieldEqIdeal_iff_eval_bool_eq_zero`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.ext_evalBool`: ideal membership and extensionality
  via Boolean evaluation.
* `PaperLib.MvPolynomial.BooleanPolynomialRing.evalAllBool_bijective`: bijectivity of joint
  Boolean evaluation over any commutative ring `K`.
* `PaperLib.MvPolynomial.BooleanPolynomialRing.evalBool_algEnd`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.evalBool_algAut`,
  `PaperLib.MvPolynomial.BooleanPolynomialRing.evalBool_ringAutInt`: evaluation laws for
  endomorphisms and automorphisms of `BooleanPolynomialRing K m`.

## References

* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer, Berlin, 1998, ISBN `3-540-64243-9`.
* M. Brickenstein and A. Dreyer, *PolyBoRi: A framework for Gröbner-basis computations with
  Boolean polynomials*, J. Symbolic Comput. **44** (2009), 1326–1345,
  `doi:10.1016/j.jsc.2008.02.017`.
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, Undergraduate Texts
  in Mathematics, Springer, New York, 2007, `doi:10.1007/978-0-387-35651-8`.
* C. Curto, V. Itskov, A. Veliz-Cuba, and N. Youngs, *The Neural Ring: An Algebraic Tool for
  Analyzing the Intrinsic Structure of Neural Codes*, Bull. Math. Biol. **75** (2013), 1571–1611,
  `doi:10.1007/s11538-013-9860-3`.

## Tags

Boolean polynomial ring, Lagrange interpolation, minterm, orthogonal idempotent, automorphism group
-/

public section

namespace PaperLib.MvPolynomial.BooleanPolynomialRing

open _root_.MvPolynomial
open _root_.MvPolynomial.BooleanPolynomialRing

section CommRing

variable (K : Type*) [CommRing K]

/-- Embedding a Boolean `m`-tuple `b : Fin m → Bool` into `Fin m → K` via `true ↦ 1`,
`false ↦ 0`. -/
def boolToRing {m : ℕ} (b : Fin m → Bool) : Fin m → K :=
  fun i ↦ if b i then 1 else 0

/-- Coordinatewise value of `boolToRing K b`. -/
lemma boolToRing_apply {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    boolToRing K b i = if b i then 1 else 0 := by
  unfold boolToRing
  rfl

/-- `boolToRing K b i = 1` when `b i = true`. -/
@[simp]
lemma boolToRing_true {m : ℕ} {b : Fin m → Bool} {i : Fin m} (h : b i = true) :
    boolToRing K b i = 1 := by
  simp [boolToRing, h]

/-- `boolToRing K b i = 0` when `b i = false`. -/
@[simp]
lemma boolToRing_false {m : ℕ} {b : Fin m → Bool} {i : Fin m} (h : b i = false) :
    boolToRing K b i = 0 := by
  simp [boolToRing, h]

/-- Every coordinate of `boolToRing K b` is idempotent. -/
@[simp]
lemma boolToRing_sq {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    boolToRing K b i ^ 2 = boolToRing K b i := by
  cases h : b i <;> simp [h]

/-- Multiplicative form of idempotence for `boolToRing K b i`. -/
lemma boolToRing_mul_self {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    boolToRing K b i * boolToRing K b i = boolToRing K b i := by
  rw [← sq, boolToRing_sq]

/-- Over a nontrivial commutative ring `K`, `boolToRing K` is injective on `Fin m → Bool`. -/
theorem boolToRing_injective [Nontrivial K] {m : ℕ} :
    Function.Injective (boolToRing K (m := m)) := by
  intro b c h
  ext i
  have hi := congrFun h i
  cases hbi : b i <;> cases hci : c i <;> simp_all

/-- Pointwise evaluation ring homomorphism `BooleanPolynomialRing K m →+* K` at a Boolean
tuple `b : Fin m → Bool`. -/
noncomputable def evalBool {m : ℕ} (b : Fin m → Bool) : BooleanPolynomialRing K m →+* K :=
  eval (boolToRing K b) (boolToRing_sq K b)

/-- Evaluating `evalBool K b` on `mk K m f` recovers `MvPolynomial.eval (boolToRing K b) f`. -/
@[simp]
theorem evalBool_mk {m : ℕ} (b : Fin m → Bool) (f : MvPolynomial (Fin m) K) :
    evalBool K b (mk K m f) = MvPolynomial.eval (boolToRing K b) f := by
  unfold evalBool
  exact eval_mk (boolToRing K b) (boolToRing_sq K b) f

/-- Evaluating `evalBool K b` on `algebraMap K _ c` yields `c`. -/
@[simp]
theorem evalBool_algebraMap {m : ℕ} (b : Fin m → Bool) (c : K) :
    evalBool K b (algebraMap K (BooleanPolynomialRing K m) c) = c := by
  unfold evalBool
  exact eval_algebraMap (boolToRing K b) (boolToRing_sq K b) c

/-- Evaluation ring homomorphism `BooleanPolynomialRing K m →+* ((Fin m → Bool) → K)` at all
Boolean tuples simultaneously. -/
noncomputable def evalAllBool (m : ℕ) :
    BooleanPolynomialRing K m →+* ((Fin m → Bool) → K) :=
  RingHom.pi (fun b ↦ evalBool K b)

/-- Pointwise value of `evalAllBool K m p` at `b : Fin m → Bool`. -/
@[simp]
theorem evalAllBool_apply {m : ℕ} (p : BooleanPolynomialRing K m) (b : Fin m → Bool) :
    evalAllBool K m p b = evalBool K b p := by
  unfold evalAllBool
  rfl

/-- Applying `evalAllBool K m` to `mk K m f` evaluates `f` at every Boolean tuple. -/
theorem evalAllBool_mk {m : ℕ} (f : MvPolynomial (Fin m) K) (b : Fin m → Bool) :
    evalAllBool K m (mk K m f) b = MvPolynomial.eval (boolToRing K b) f := by
  simp

/-- The coordinate literal polynomial `ℓ_{b, i}(x_i)`, equal to `X i` if `b i = true`
and `1 - X i` if `b i = false`. -/
noncomputable def literalPoly {m : ℕ} (b : Fin m → Bool) (i : Fin m) : MvPolynomial (Fin m) K :=
  if b i then X i else 1 - X i

/-- Piecewise formula for `literalPoly K b i`. -/
lemma literalPoly_eq_ite {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    literalPoly K b i = if b i then X i else 1 - X i := by
  unfold literalPoly
  rfl

/-- When `b i = true`, `literalPoly K b i = X i`. -/
@[simp]
lemma literalPoly_true {m : ℕ} {b : Fin m → Bool} {i : Fin m} (h : b i = true) :
    literalPoly K b i = X i := by
  simp [literalPoly, h]

/-- When `b i = false`, `literalPoly K b i = 1 - X i`. -/
@[simp]
lemma literalPoly_false {m : ℕ} {b : Fin m → Bool} {i : Fin m} (h : b i = false) :
    literalPoly K b i = 1 - X i := by
  simp [literalPoly, h]

/-- Evaluating `literalPoly K b i` at its own Boolean tuple `b` yields `1`. -/
@[simp]
theorem eval_literalPoly_self {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    MvPolynomial.eval (boolToRing K b) (literalPoly K b i) = 1 := by
  cases h : b i <;> simp [h]

/-- Evaluating `literalPoly K b i` at a tuple `c` with `c i ≠ b i` yields `0`. -/
theorem eval_literalPoly_eq_zero_of_ne {m : ℕ} {b c : Fin m → Bool} {i : Fin m}
    (hne : c i ≠ b i) :
    MvPolynomial.eval (boolToRing K c) (literalPoly K b i) = 0 := by
  cases hbi : b i <;> cases hci : c i <;> simp_all

/-- Full Kronecker-delta evaluation of `literalPoly K b i` at `boolToRing K c`. -/
theorem eval_literalPoly {m : ℕ} (b c : Fin m → Bool) (i : Fin m) :
    MvPolynomial.eval (boolToRing K c) (literalPoly K b i) = if c i = b i then 1 else 0 := by
  split_ifs with h
  · rw [literalPoly_eq_ite]
    cases hbi : b i <;> simp_all
  · exact eval_literalPoly_eq_zero_of_ne K h

/-- `literalPoly K b j` has degree `0` in every variable `X i` with `i ≠ j`. -/
theorem degreeOf_literalPoly_of_ne {m : ℕ} (b : Fin m → Bool) {i j : Fin m} (hij : i ≠ j) :
    (literalPoly K b j).degreeOf i = 0 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · simp [Subsingleton.elim (literalPoly K b j) 0]
  · rw [literalPoly_eq_ite]
    cases b j
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg]
      have hle := degreeOf_add_le i (C (1 : K)) (-X j)
      rw [C_1, degreeOf_neg, degreeOf_X, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)] at hle
      have h1 : (C (1 : K) : MvPolynomial (Fin m) K).degreeOf i = 0 := degreeOf_C 1 i
      rw [C_1] at h1
      omega
    · simp only [↓reduceIte, degreeOf_X]
      exact ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)

/-- `literalPoly K b j` has degree at most `1` in every variable `X i`. -/
theorem degreeOf_literalPoly_le {m : ℕ} (b : Fin m → Bool) (i j : Fin m) :
    (literalPoly K b j).degreeOf i ≤ 1 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · simp [Subsingleton.elim (literalPoly K b j) 0]
  · by_cases hij : i = j
    · subst hij
      rw [literalPoly_eq_ite]
      cases b i
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg]
        have hle := degreeOf_add_le i (C (1 : K)) (-X i)
        rw [C_1, degreeOf_neg, degreeOf_X, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hle
        have h1 : (C (1 : K) : MvPolynomial (Fin m) K).degreeOf i = 0 := degreeOf_C 1 i
        rw [C_1] at h1
        omega
      · simp
    · exact (degreeOf_literalPoly_of_ne K b hij).le.trans (Nat.zero_le 1)

/-- In `BooleanPolynomialRing K m`, multiplying the `i`-th literal of `b` by `mk K m (X i)`
replaces `mk K m (X i)` by the scalar `boolToRing K b i`. -/
theorem mk_X_mul_literalPoly {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    mk K m (X i) * mk K m (literalPoly K b i) =
      mk K m (C (boolToRing K b i)) * mk K m (literalPoly K b i) := by
  cases hbi : b i
  · simp only [hbi, literalPoly_false, boolToRing_false, map_sub, map_one, map_zero, zero_mul,
      mul_sub, mul_one, ← sq, mk_X_sq, sub_self]
  · simp only [hbi, literalPoly_true, boolToRing_true, map_one, one_mul, ← sq, mk_X_sq]

/-- The Lagrange minterm polynomial `∏ i : Fin m, literalPoly K b i` associated to a
Boolean tuple `b : Fin m → Bool`. -/
noncomputable def mintermPoly {m : ℕ} (b : Fin m → Bool) : MvPolynomial (Fin m) K :=
  ∏ i : Fin m, literalPoly K b i

/-- Product expansion of `mintermPoly K b`. -/
lemma mintermPoly_eq_prod {m : ℕ} (b : Fin m → Bool) :
    mintermPoly K b = ∏ i : Fin m, literalPoly K b i := by
  unfold mintermPoly
  rfl

/-- Evaluating `mintermPoly K b` at `boolToRing K c` yields the Kronecker delta
`if c = b then 1 else 0`. -/
@[simp]
theorem eval_mintermPoly {m : ℕ} (b c : Fin m → Bool) :
    MvPolynomial.eval (boolToRing K c) (mintermPoly K b) = if c = b then 1 else 0 := by
  rw [mintermPoly, map_prod]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one (fun i _ ↦ eval_literalPoly_self K c i)
  · have hex : ∃ i : Fin m, c i ≠ b i := by
      by_contra! hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (eval_literalPoly_eq_zero_of_ne K hi)

/-- Evaluating `mintermPoly K b` at `boolToRing K b` yields `1`. -/
theorem eval_mintermPoly_self {m : ℕ} (b : Fin m → Bool) :
    MvPolynomial.eval (boolToRing K b) (mintermPoly K b) = 1 := by
  simp

/-- Evaluating `mintermPoly K b` at `boolToRing K c` for `c ≠ b` yields `0`. -/
theorem eval_mintermPoly_of_ne {m : ℕ} {b c : Fin m → Bool} (h : c ≠ b) :
    MvPolynomial.eval (boolToRing K c) (mintermPoly K b) = 0 := by
  simp [h]

/-- Each Lagrange minterm polynomial is multilinear: `degreeOf i ≤ 1` for every `i`. -/
theorem degreeOf_mintermPoly_le {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    (mintermPoly K b).degreeOf i ≤ 1 := by
  rw [mintermPoly_eq_prod]
  refine (degreeOf_prod_le i Finset.univ (fun j ↦ literalPoly K b j)).trans ?_
  calc
    ∑ j : Fin m, (literalPoly K b j).degreeOf i
      = (literalPoly K b i).degreeOf i := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
        exact degreeOf_literalPoly_of_ne K b hji.symm
    _ ≤ 1 := degreeOf_literalPoly_le K b i i

/-- The Lagrange minterm polynomials form a partition of unity in `MvPolynomial (Fin m) K`. -/
theorem sum_mintermPoly (m : ℕ) :
    (∑ b : Fin m → Bool, mintermPoly K b) = 1 := by
  let g : Fin m → Bool → MvPolynomial (Fin m) K :=
    fun i b ↦ if b then X i else 1 - X i
  have hterm : ∀ b : Fin m → Bool, mintermPoly K b = ∏ i : Fin m, g i (b i) :=
    fun _ ↦ rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one (fun i _ ↦ ?_)
  simp [g]

/-- In `BooleanPolynomialRing K m`, multiplying the minterm of `b` by `mk K m (X i)` acts by
the scalar `boolToRing K b i`. -/
theorem mk_X_mul_mintermPoly {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    mk K m (X i) * mk K m (mintermPoly K b) =
      mk K m (C (boolToRing K b i)) * mk K m (mintermPoly K b) := by
  rw [mintermPoly, map_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ mk K m (literalPoly K b j)) (Finset.mem_univ i)]
  rw [← mul_assoc, mk_X_mul_literalPoly, mul_assoc]

/-- In `BooleanPolynomialRing K m`, multiplying the minterm of `b` by any polynomial `f` acts by
the scalar `MvPolynomial.eval (boolToRing K b) f`. -/
theorem mk_mul_mintermPoly {m : ℕ} (f : MvPolynomial (Fin m) K) (b : Fin m → Bool) :
    mk K m f * mk K m (mintermPoly K b) =
      mk K m (C (MvPolynomial.eval (boolToRing K b) f)) * mk K m (mintermPoly K b) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, hp, hq]
  | mul_X p i hp =>
    calc
      mk K m (p * X i) * mk K m (mintermPoly K b)
        = mk K m p * (mk K m (X i) * mk K m (mintermPoly K b)) := by
          rw [map_mul, mul_assoc]
      _ = mk K m (C (boolToRing K b i)) * (mk K m p * mk K m (mintermPoly K b)) := by
          rw [mk_X_mul_mintermPoly]
          ring
      _ = mk K m (C (boolToRing K b i)) *
            (mk K m (C (MvPolynomial.eval (boolToRing K b) p)) * mk K m (mintermPoly K b)) := by
          rw [hp]
      _ = mk K m (C (MvPolynomial.eval (boolToRing K b) (p * X i))) *
            mk K m (mintermPoly K b) := by
          rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, C_mul, map_mul]
          ring

/-- The multilinear Lagrange interpolation polynomial
`∑ b : Fin m → Bool, C (f b) * mintermPoly K b` representing `f : (Fin m → Bool) → K`. -/
noncomputable def interpPoly {m : ℕ} (f : (Fin m → Bool) → K) : MvPolynomial (Fin m) K :=
  ∑ b : Fin m → Bool, C (f b) * mintermPoly K b

/-- Sum expansion of `interpPoly K f`. -/
lemma interpPoly_eq_sum {m : ℕ} (f : (Fin m → Bool) → K) :
    interpPoly K f = ∑ b : Fin m → Bool, C (f b) * mintermPoly K b := by
  unfold interpPoly
  rfl

/-- Evaluating `interpPoly K f` at `boolToRing K c` recovers `f c`. -/
@[simp]
theorem eval_interpPoly {m : ℕ} (f : (Fin m → Bool) → K) (c : Fin m → Bool) :
    MvPolynomial.eval (boolToRing K c) (interpPoly K f) = f c := by
  simp [interpPoly, map_sum]

/-- Interpolation of the zero function is `0`. -/
@[simp]
theorem interpPoly_zero (m : ℕ) :
    interpPoly K (0 : (Fin m → Bool) → K) = 0 := by
  simp [interpPoly]

/-- `interpPoly K` preserves addition. -/
theorem interpPoly_add {m : ℕ} (f g : (Fin m → Bool) → K) :
    interpPoly K (f + g) = interpPoly K f + interpPoly K g := by
  simp [interpPoly, add_mul, Finset.sum_add_distrib]

/-- `interpPoly K` preserves scalar multiplication by `K`. -/
theorem interpPoly_smul {m : ℕ} (c : K) (f : (Fin m → Bool) → K) :
    interpPoly K (c • f) = c • interpPoly K f := by
  simp only [interpPoly, Pi.smul_apply, smul_eq_mul, C_mul, ← smul_eq_C_mul, smul_mul_assoc]
  rw [← Finset.smul_sum]

/-- Interpolation of a constant function `fun _ ↦ c` is the constant polynomial `C c`. -/
theorem interpPoly_const {m : ℕ} (c : K) :
    interpPoly K (fun _ : Fin m → Bool ↦ c) = C c := by
  rw [interpPoly_eq_sum, ← Finset.mul_sum, sum_mintermPoly, mul_one]

/-- Every multilinear Lagrange interpolation polynomial has degree at most `1` in each variable. -/
theorem degreeOf_interpPoly_le {m : ℕ} (f : (Fin m → Bool) → K) (i : Fin m) :
    (interpPoly K f).degreeOf i ≤ 1 := by
  rw [interpPoly_eq_sum]
  refine (degreeOf_sum_le i Finset.univ (fun b ↦ C (f b) * mintermPoly K b)).trans ?_
  refine Finset.sup_le (fun b _ ↦ ?_)
  refine (degreeOf_mul_le i (C (f b)) (mintermPoly K b)).trans ?_
  rw [degreeOf_C, zero_add]
  exact degreeOf_mintermPoly_le K b i

/-- Any multilinear polynomial (`∀ i, f.degreeOf i ≤ 1`) over a commutative ring `K` that vanishes
at every Boolean tuple `boolToRing K b` is identically `0`. -/
theorem eq_zero_of_degreeOf_le_one_of_eval_bool_eq_zero {m : ℕ} {f : MvPolynomial (Fin m) K}
    (hdeg : ∀ i, f.degreeOf i ≤ 1)
    (heval : ∀ b : Fin m → Bool, MvPolynomial.eval (boolToRing K b) f = 0) :
    f = 0 := by
  classical
  by_contra hne
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨μ₀, hμ₀, hmin⟩ :=
    Finset.exists_min_image f.support (fun μ ↦ μ.support.card) hsupp
  let b : Fin m → Bool := fun i ↦ decide (μ₀ i = 1)
  have hterm : ∀ μ ∈ f.support,
      f.coeff μ * (∏ i : Fin m, boolToRing K b i ^ μ i) =
        if μ = μ₀ then f.coeff μ₀ else 0 := by
    intro μ hμ
    have hle1 : ∀ i : Fin m, μ i ≤ 1 := fun i ↦ (monomial_le_degreeOf i hμ).trans (hdeg i)
    have hμ₀le1 : ∀ i : Fin m, μ₀ i ≤ 1 := fun i ↦ (monomial_le_degreeOf i hμ₀).trans (hdeg i)
    split_ifs with heq
    · subst heq
      have hprod1 : (∏ i : Fin m, boolToRing K b i ^ μ i) = 1 := by
        refine Finset.prod_eq_one (fun i _ ↦ ?_)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hμ₀le1 i) with hi0 | hi1
        · simp [hi0]
        · have hbi : b i = true := by simp [b, hi1]
          simp [hi1, hbi]
      rw [hprod1, mul_one]
    · have hex : ∃ i : Fin m, μ i = 1 ∧ μ₀ i = 0 := by
        by_contra! hall
        have hsub : μ.support ⊆ μ₀.support := by
          intro i hi
          rw [Finsupp.mem_support_iff] at hi ⊢
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle1 i) with hi0 | hi1
          · exact (hi hi0).elim
          · have := hall i hi1
            omega
        have hcard : μ.support.card ≤ μ₀.support.card := Finset.card_le_card hsub
        have hcard_eq : μ.support.card = μ₀.support.card := Nat.le_antisymm hcard (hmin μ hμ)
        have hsupp_eq : μ.support = μ₀.support := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        apply heq
        ext i
        have hi_iff : μ i ≠ 0 ↔ μ₀ i ≠ 0 := by
          simp only [← Finsupp.mem_support_iff, hsupp_eq]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle1 i) with hi0 | hi1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hμ₀le1 i) with hi0' | hi1' <;>
          omega
      rcases hex with ⟨i, hi1, hi0⟩
      have hbi : b i = false := by simp [b, hi0]
      have hprod0 : (∏ j : Fin m, boolToRing K b j ^ μ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi1, hbi])
      rw [hprod0, mul_zero]
  have hev : MvPolynomial.eval (boolToRing K b) f = f.coeff μ₀ := by
    rw [MvPolynomial.eval_eq']
    calc
      ∑ μ ∈ f.support, f.coeff μ * ∏ i : Fin m, boolToRing K b i ^ μ i
        = ∑ μ ∈ f.support, if μ = μ₀ then f.coeff μ₀ else 0 :=
          Finset.sum_congr rfl (fun μ hμ ↦ hterm μ hμ)
      _ = f.coeff μ₀ := by simp [hμ₀]
  exact (MvPolynomial.mem_support_iff.mp hμ₀) (hev.symm.trans (heval b))

/-- Uniqueness of multilinear Lagrange interpolation: every multilinear polynomial
`p : MvPolynomial (Fin m) K` (`∀ i, p.degreeOf i ≤ 1`) agreeing with `f` on all Boolean tuples
equals `interpPoly K f`. -/
theorem eq_interpPoly_of_degreeOf_le_one_of_eval_eq {m : ℕ} {p : MvPolynomial (Fin m) K}
    {f : (Fin m → Bool) → K} (hdeg : ∀ i, p.degreeOf i ≤ 1)
    (heval : ∀ b : Fin m → Bool, MvPolynomial.eval (boolToRing K b) p = f b) :
    p = interpPoly K f := by
  apply sub_eq_zero.mp
  apply eq_zero_of_degreeOf_le_one_of_eval_bool_eq_zero K
  · intro i
    have hle := degreeOf_add_le i p (-interpPoly K f)
    rw [← sub_eq_add_neg, degreeOf_neg] at hle
    exact hle.trans (max_le (hdeg i) (degreeOf_interpPoly_le K f i))
  · intro b
    rw [map_sub, heval b, eval_interpPoly, sub_self]

/-- Every polynomial `f : MvPolynomial (Fin m) K` coincides in `BooleanPolynomialRing K m`
with the multilinear Lagrange interpolation polynomial of its values on Boolean tuples. -/
theorem mk_interpPoly_eval {m : ℕ} (f : MvPolynomial (Fin m) K) :
    mk K m (interpPoly K (fun b ↦ MvPolynomial.eval (boolToRing K b) f)) = mk K m f := by
  calc
    mk K m (interpPoly K (fun b ↦ MvPolynomial.eval (boolToRing K b) f))
      = ∑ b : Fin m → Bool,
          mk K m (C (MvPolynomial.eval (boolToRing K b) f)) * mk K m (mintermPoly K b) := by
        simp [interpPoly, map_sum]
    _ = ∑ b : Fin m → Bool, mk K m f * mk K m (mintermPoly K b) := by
        refine Finset.sum_congr rfl (fun b _ ↦ (mk_mul_mintermPoly K f b).symm)
    _ = mk K m f * mk K m (∑ b : Fin m → Bool, mintermPoly K b) := by
        rw [map_sum, Finset.mul_sum]
    _ = mk K m f := by
        rw [sum_mintermPoly, map_one, mul_one]

/-- A polynomial `f : MvPolynomial (Fin m) K` belongs to `fieldEqIdeal K m` if and only if it
vanishes on every Boolean tuple `boolToRing K b`. -/
theorem mem_fieldEqIdeal_iff_eval_bool_eq_zero {m : ℕ} (f : MvPolynomial (Fin m) K) :
    f ∈ fieldEqIdeal K m ↔ ∀ b : Fin m → Bool, MvPolynomial.eval (boolToRing K b) f = 0 := by
  constructor
  · intro hf b
    rw [← evalBool_mk K b f, (mk_eq_zero_iff f).mpr hf, map_zero]
  · intro h
    rw [← mk_eq_zero_iff, ← mk_interpPoly_eval K f]
    have hzero : interpPoly K (fun b : Fin m → Bool ↦ MvPolynomial.eval (boolToRing K b) f) = 0 :=
      Finset.sum_eq_zero (fun b _ ↦ by simp [h b])
    rw [hzero, map_zero]

/-- Two elements of `BooleanPolynomialRing K m` are equal if and only if they have the same
evaluation at every Boolean tuple. -/
theorem ext_evalBool {m : ℕ} {p q : BooleanPolynomialRing K m}
    (h : ∀ b : Fin m → Bool, evalBool K b p = evalBool K b q) :
    p = q := by
  rcases mk_surjective K m p with ⟨f, rfl⟩
  rcases mk_surjective K m q with ⟨g, rfl⟩
  rw [mk_eq_iff, mem_fieldEqIdeal_iff_eval_bool_eq_zero]
  intro b
  rw [map_sub, sub_eq_zero]
  exact h b

/-- Each quotient minterm `mk K m (mintermPoly K b)` is idempotent in
`BooleanPolynomialRing K m`. -/
theorem mk_mintermPoly_sq {m : ℕ} (b : Fin m → Bool) :
    mk K m (mintermPoly K b) ^ 2 = mk K m (mintermPoly K b) := by
  apply ext_evalBool K
  intro c
  simp only [map_pow, evalBool_mk, eval_mintermPoly]
  split_ifs <;> simp

/-- Distinct quotient minterms `mk K m (mintermPoly K b)` and `mk K m (mintermPoly K c)` are
orthogonal in `BooleanPolynomialRing K m`. -/
theorem mk_mintermPoly_mul_of_ne {m : ℕ} {b c : Fin m → Bool} (h : b ≠ c) :
    mk K m (mintermPoly K b) * mk K m (mintermPoly K c) = 0 := by
  apply ext_evalBool K
  intro d
  simp only [map_mul, evalBool_mk, eval_mintermPoly, map_zero]
  split_ifs with hdb hdc <;> simp_all

/-- Joint Boolean evaluation `evalAllBool K m` is bijective onto `(Fin m → Bool) → K`. -/
theorem evalAllBool_bijective (m : ℕ) :
    Function.Bijective (evalAllBool K m) := by
  refine ⟨fun p q h ↦ ext_evalBool K (congrFun h), fun f ↦ ⟨mk K m (interpPoly K f), ?_⟩⟩
  ext b
  simp

/-- Canonical ring isomorphism
`BooleanPolynomialRing K m ≃+* ((Fin m → Bool) → K)` over any commutative ring `K`. -/
noncomputable def equivFunBool (m : ℕ) :
    BooleanPolynomialRing K m ≃+* ((Fin m → Bool) → K) :=
  RingEquiv.ofBijective (evalAllBool K m) (evalAllBool_bijective K m)

/-- Pointwise evaluation of `equivFunBool K m p` at `b : Fin m → Bool` equals `evalBool K b p`. -/
@[simp]
theorem equivFunBool_apply {m : ℕ} (p : BooleanPolynomialRing K m) (b : Fin m → Bool) :
    equivFunBool K m p b = evalBool K b p := by
  unfold equivFunBool
  rfl

/-- Inverse of `equivFunBool K m` sends `f` to `mk K m (interpPoly K f)`. -/
@[simp]
theorem equivFunBool_symm_apply {m : ℕ} (f : (Fin m → Bool) → K) :
    (equivFunBool K m).symm f = mk K m (interpPoly K f) := by
  apply (equivFunBool K m).injective
  rw [RingEquiv.apply_symm_apply]
  ext b
  simp

/-- Underlying ring homomorphism of `equivFunBool K m` coincides with `evalAllBool K m`. -/
theorem equivFunBool_toRingHom (m : ℕ) :
    (equivFunBool K m : BooleanPolynomialRing K m →+* ((Fin m → Bool) → K)) =
      evalAllBool K m := by
  unfold equivFunBool
  rfl

/-- Canonical `K`-algebra isomorphism
`BooleanPolynomialRing K m ≃ₐ[K] ((Fin m → Bool) → K)` over any commutative ring `K`. -/
noncomputable def algEquivFunBool (m : ℕ) :
    BooleanPolynomialRing K m ≃ₐ[K] ((Fin m → Bool) → K) :=
  AlgEquiv.ofCommutes (e := equivFunBool K m) (fun c ↦ by
    ext b
    exact evalBool_algebraMap K b c)

/-- Pointwise evaluation of `algEquivFunBool K m p` at `b : Fin m → Bool` equals
`evalBool K b p`. -/
@[simp]
theorem algEquivFunBool_apply {m : ℕ} (p : BooleanPolynomialRing K m) (b : Fin m → Bool) :
    algEquivFunBool K m p b = evalBool K b p := by
  unfold algEquivFunBool
  exact equivFunBool_apply K p b

/-- Inverse of `algEquivFunBool K m` sends `f` to `mk K m (interpPoly K f)`. -/
@[simp]
theorem algEquivFunBool_symm_apply {m : ℕ} (f : (Fin m → Bool) → K) :
    (algEquivFunBool K m).symm f = mk K m (interpPoly K f) :=
  equivFunBool_symm_apply K f

/-- Underlying ring equivalence of `algEquivFunBool K m` coincides with `equivFunBool K m`. -/
theorem algEquivFunBool_toRingEquiv (m : ℕ) :
    (algEquivFunBool K m).toRingEquiv = equivFunBool K m := by
  unfold algEquivFunBool
  rfl

/-- Canonical ring isomorphism `BooleanPolynomialRing K m ≃+* (Fin (2 ^ m) → K)`
between the Boolean polynomial ring and the finite product of `2 ^ m` copies of `K`. -/
noncomputable def equivFinFun (m : ℕ) :
    BooleanPolynomialRing K m ≃+* (Fin (2 ^ m) → K) :=
  (equivFunBool K m).trans
    (RingEquiv.piCongrLeft (fun _ ↦ K)
      (Fintype.equivFinOfCardEq (show Fintype.card (Fin m → Bool) = 2 ^ m by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])))

end CommRing

section IsDomain

variable (K : Type*) [CommRing K] [IsDomain K]

private lemma eq_zero_or_one_of_sq_eq_self {a : K} (h : a ^ 2 = a) : a = 0 ∨ a = 1 := by
  have hmul : a * (a - 1) = 0 := by
    calc
      a * (a - 1) = a ^ 2 - a := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The action of a `K`-algebra endomorphism
`φ : BooleanPolynomialRing K m →ₐ[K] BooleanPolynomialRing K m` on the Boolean cube
`Fin m → Bool` when `K` is an integral domain. -/
noncomputable def endActBool {m : ℕ}
    (φ : BooleanPolynomialRing K m →ₐ[K] BooleanPolynomialRing K m)
    (b : Fin m → Bool) : Fin m → Bool := by
  classical
  exact fun i ↦ decide (evalBool K b (φ (mk K m (X i))) = 1)

/-- Evaluating `φ (mk K m (X i))` at `b` recovers `boolToRing K (endActBool K φ b) i`. -/
theorem boolToRing_endActBool {m : ℕ}
    (φ : BooleanPolynomialRing K m →ₐ[K] BooleanPolynomialRing K m)
    (b : Fin m → Bool) (i : Fin m) :
    boolToRing K (endActBool K φ b) i = evalBool K b (φ (mk K m (X i))) := by
  classical
  have hsq : evalBool K b (φ (mk K m (X i))) ^ 2 = evalBool K b (φ (mk K m (X i))) := by
    rw [← map_pow, ← map_pow, mk_X_sq]
  rcases eq_zero_or_one_of_sq_eq_self K hsq with h0 | h1
  · simp [boolToRing, endActBool, h0]
  · simp [boolToRing, endActBool, h1]

/-- Evaluating `φ p` at a Boolean tuple `b` coincides with evaluating `p` at
`endActBool K φ b`. -/
theorem evalBool_algEnd {m : ℕ}
    (φ : BooleanPolynomialRing K m →ₐ[K] BooleanPolynomialRing K m)
    (p : BooleanPolynomialRing K m) (b : Fin m → Bool) :
    evalBool K b (φ p) = evalBool K (endActBool K φ b) p := by
  rcases mk_surjective K m p with ⟨f, rfl⟩
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [mk_C, AlgHom.commutes, evalBool_algebraMap, evalBool_algebraMap]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
  | mul_X f₁ i ih =>
    simp only [map_mul, ih, evalBool_mk, MvPolynomial.eval_X, boolToRing_endActBool]

/-- The identity `K`-algebra endomorphism induces the identity map on `Fin m → Bool`. -/
@[simp]
theorem endActBool_id {m : ℕ} (b : Fin m → Bool) :
    endActBool K (AlgHom.id K (BooleanPolynomialRing K m)) b = b := by
  classical
  ext i
  simp only [endActBool, AlgHom.id_apply, evalBool_mk, MvPolynomial.eval_X, boolToRing]
  cases b i <;> simp

/-- Composition of `K`-algebra endomorphisms acts contravariantly on `Fin m → Bool`. -/
@[simp]
theorem endActBool_comp {m : ℕ}
    (ψ φ : BooleanPolynomialRing K m →ₐ[K] BooleanPolynomialRing K m)
    (b : Fin m → Bool) :
    endActBool K (ψ.comp φ) b = endActBool K φ (endActBool K ψ b) := by
  classical
  ext i
  simp only [endActBool, AlgHom.comp_apply, evalBool_algEnd]

private def permToPiAlgAut {m : ℕ} (σ : Equiv.Perm (Fin m → Bool)) :
    ((Fin m → Bool) → K) ≃ₐ[K] ((Fin m → Bool) → K) where
  toFun f b := f (σ.symm b)
  invFun f b := f (σ b)
  left_inv f := by ext b; simp
  right_inv f := by ext b; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsDomain K] in
private lemma evalBool_permToPiAlgAut_conj {m : ℕ} (σ : Equiv.Perm (Fin m → Bool))
    (p : BooleanPolynomialRing K m) (b : Fin m → Bool) :
    evalBool K b
      ((algEquivFunBool K m).symm (permToPiAlgAut K σ (algEquivFunBool K m p))) =
      evalBool K (σ.symm b) p := by
  have h : algEquivFunBool K m
      ((algEquivFunBool K m).symm (permToPiAlgAut K σ (algEquivFunBool K m p))) b =
      evalBool K (σ.symm b) p := by
    rw [AlgEquiv.apply_symm_apply]
    rfl
  simpa only [algEquivFunBool_apply] using h

/-- Canonical group isomorphism between the `K`-algebra automorphism group of
`BooleanPolynomialRing K m` and the symmetric group `Equiv.Perm (Fin m → Bool)` for any
integral domain `K`. -/
noncomputable def algAutEquivPerm (m : ℕ) :
    (BooleanPolynomialRing K m ≃ₐ[K] BooleanPolynomialRing K m) ≃*
      Equiv.Perm (Fin m → Bool) where
  toFun φ :=
    { toFun := endActBool K φ.symm.toAlgHom
      invFun := endActBool K φ.toAlgHom
      left_inv := fun b ↦ by
        rw [← endActBool_comp]
        have hcomp : φ.symm.toAlgHom.comp φ.toAlgHom =
            AlgHom.id K (BooleanPolynomialRing K m) :=
          AlgHom.ext (fun x ↦ φ.symm_apply_apply x)
        rw [hcomp, endActBool_id]
      right_inv := fun b ↦ by
        rw [← endActBool_comp]
        have hcomp : φ.toAlgHom.comp φ.symm.toAlgHom =
            AlgHom.id K (BooleanPolynomialRing K m) :=
          AlgHom.ext (fun x ↦ φ.apply_symm_apply x)
        rw [hcomp, endActBool_id] }
  invFun σ :=
    (algEquivFunBool K m).trans ((permToPiAlgAut K σ).trans (algEquivFunBool K m).symm)
  left_inv φ := by
    ext p : 1
    apply ext_evalBool K
    intro b
    change evalBool K b
      ((algEquivFunBool K m).symm (permToPiAlgAut K _ (algEquivFunBool K m p))) =
      evalBool K b (φ p)
    rw [evalBool_permToPiAlgAut_conj]
    exact (evalBool_algEnd K φ.toAlgHom p b).symm
  right_inv σ := by
    classical
    ext b i
    let e := (algEquivFunBool K m).trans ((permToPiAlgAut K σ).trans (algEquivFunBool K m).symm)
    have hev : evalBool K b (e.symm (mk K m (X i))) = boolToRing K (σ b) i := by
      change evalBool K b
        ((algEquivFunBool K m).symm
          (permToPiAlgAut K σ.symm (algEquivFunBool K m (mk K m (X i))))) = _
      rw [evalBool_permToPiAlgAut_conj, Equiv.symm_symm, evalBool_mk, MvPolynomial.eval_X]
    change decide (evalBool K b (e.symm (mk K m (X i))) = 1) = σ b i
    rw [hev, boolToRing_apply]
    cases σ b i <;> simp
  map_mul' φ₁ φ₂ := by
    ext b i
    change endActBool K (φ₁ * φ₂).symm.toAlgHom b i =
      endActBool K φ₁.symm.toAlgHom (endActBool K φ₂.symm.toAlgHom b) i
    rw [← endActBool_comp]
    rfl

/-- Explicit action of `algAutEquivPerm K m φ` on `Fin m → Bool`. -/
theorem algAutEquivPerm_apply_apply {m : ℕ}
    (φ : BooleanPolynomialRing K m ≃ₐ[K] BooleanPolynomialRing K m)
    (b : Fin m → Bool) :
    algAutEquivPerm K m φ b = endActBool K φ.symm.toAlgHom b := by
  unfold algAutEquivPerm
  rfl

/-- Evaluating `(algAutEquivPerm K m).symm σ p` at `b` evaluates `p` at `σ.symm b`. -/
@[simp]
theorem evalBool_algAutEquivPerm_symm {m : ℕ} (σ : Equiv.Perm (Fin m → Bool))
    (p : BooleanPolynomialRing K m) (b : Fin m → Bool) :
    evalBool K b ((algAutEquivPerm K m).symm σ p) = evalBool K (σ.symm b) p := by
  unfold algAutEquivPerm
  exact evalBool_permToPiAlgAut_conj K σ p b

/-- Evaluating `φ p` at `b` evaluates `p` at `(algAutEquivPerm K m φ).symm b`. -/
theorem evalBool_algAut {m : ℕ}
    (φ : BooleanPolynomialRing K m ≃ₐ[K] BooleanPolynomialRing K m)
    (p : BooleanPolynomialRing K m) (b : Fin m → Bool) :
    evalBool K b (φ p) = evalBool K ((algAutEquivPerm K m φ).symm b) p :=
  evalBool_algEnd K φ.toAlgHom p b

end IsDomain

section IntAut

private noncomputable def ringAutEquivIntAlgAut (m : ℕ) :
    RingAut (BooleanPolynomialRing ℤ m) ≃*
      (BooleanPolynomialRing ℤ m ≃ₐ[ℤ] BooleanPolynomialRing ℤ m) where
  toFun φ :=
    { toRingEquiv := φ
      map_smul' := fun a x ↦ map_zsmul φ a x }
  invFun φ := φ.toRingEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Canonical group isomorphism
`RingAut (BooleanPolynomialRing ℤ m) ≃* Equiv.Perm (Fin m → Bool)` over the integers. -/
noncomputable def ringAutIntEquivPerm (m : ℕ) :
    RingAut (BooleanPolynomialRing ℤ m) ≃* Equiv.Perm (Fin m → Bool) :=
  (ringAutEquivIntAlgAut m).trans (algAutEquivPerm ℤ m)

/-- Evaluating `φ p` at `b` evaluates `p` at `(ringAutIntEquivPerm m φ).symm b`. -/
theorem evalBool_ringAutInt {m : ℕ} (φ : RingAut (BooleanPolynomialRing ℤ m))
    (p : BooleanPolynomialRing ℤ m) (b : Fin m → Bool) :
    evalBool ℤ b (φ p) = evalBool ℤ ((ringAutIntEquivPerm m φ).symm b) p :=
  evalBool_algAut ℤ (ringAutEquivIntAlgAut m φ) p b

/-- Evaluating `(ringAutIntEquivPerm m).symm σ p` at `b` evaluates `p` at `σ.symm b`. -/
@[simp]
theorem evalBool_ringAutIntEquivPerm_symm {m : ℕ} (σ : Equiv.Perm (Fin m → Bool))
    (p : BooleanPolynomialRing ℤ m) (b : Fin m → Bool) :
    evalBool ℤ b ((ringAutIntEquivPerm m).symm σ p) = evalBool ℤ (σ.symm b) p :=
  evalBool_algAutEquivPerm_symm ℤ σ p b

end IntAut

end PaperLib.MvPolynomial.BooleanPolynomialRing
