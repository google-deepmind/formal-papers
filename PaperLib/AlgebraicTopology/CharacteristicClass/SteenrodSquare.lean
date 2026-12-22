module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Graded Steenrod Squares, Polynomial Steenrod Algebra, Wu Formula, and Adem Relations

This module develops graded Steenrod square operations on `ℕ`-graded additive commutative monoids
and graded multiplications (`AlgebraicTopology.SteenrodSquares`,
`AlgebraicTopology.IsSteenrodAlgebra`), establishes their low-degree evaluations in degrees `0` and
`1`, equips univariate polynomials `R[X]` with their canonical internal `ℕ`-graded `R`-algebra
structure on monomial submodules (`Polynomial.monomialSubmodule`, `Polynomial.monomialLinearEquiv`,
`Polynomial.instGradedAlgebraMonomialSubmodule`), constructs the mod-`2` polynomial Steenrod algebra
via the total Steenrod endomorphism $X \mapsto X + X^2$ (`Polynomial.totalSteenrodSq`) and
Vandermonde's convolution identity, formulates both the graded Wu formula
(`AlgebraicTopology.SteenrodSquares.wuStiefelWhitney`) and the scalar polynomial Wu formula
(`AlgebraicTopology.polyWuCoeff`), and develops mod-`2` Adem binomial coefficients
(`AlgebraicTopology.ademCoeff`) together with the $\mathrm{Sq}^1$ Adem relations on
$(\mathbb{Z}/2\mathbb{Z})[X]$.

## Main declarations

- `AlgebraicTopology.SteenrodSquares`: typeclass equipping an `ℕ`-graded additive commutative monoid
  with additive homomorphisms $\mathrm{Sq}^i_n \colon A_n \to+ A_{n+i}$.
- `AlgebraicTopology.SteenrodSquares.cartanTerm`,
  `AlgebraicTopology.SteenrodSquares.cartanTermIdx`: the $i$-th Cartan product summand in
  $A_{p+q+k}$.
- `AlgebraicTopology.IsSteenrodAlgebra`: `Prop`-valued mixin encoding $\mathrm{Sq}^0 = \mathrm{id}$,
  $\mathrm{Sq}^p_p(x) = x \cdot x$, unstability $\mathrm{Sq}^i_p = 0$ for $p < i$, and the Cartan
  derivation formula.
- `AlgebraicTopology.SteenrodSquares.wuStiefelWhitney`, `AlgebraicTopology.polyWuCoeff`: the graded
  Wu Stiefel--Whitney class $w_k(v) = \sum_{i=0}^k \mathrm{Sq}^i_{k-i}(v_{k-i})$ and its scalar
  polynomial counterpart $w_k^{\mathrm{poly}}(c) = \sum_{i=0}^k \binom{k-i}{i} c_{k-i}$.
- `AlgebraicTopology.ademCoeff`: the mod-$2$ Adem binomial coefficient
  $c_{\mathrm{Adem}}(a, b, j) = \binom{b - 1 - j}{a - 2j} \bmod 2 \in \mathbb{Z}/2\mathbb{Z}$.
- `Polynomial.monomialSubmodule`, `Polynomial.monomialLinearEquiv`,
  `Polynomial.instGradedAlgebraMonomialSubmodule`: the homogeneous monomial submodules
  $R \cdot X^n \le R[X]$ and their internal `GradedAlgebra` decomposition.
- `Polynomial.totalSteenrodSq`, `Polynomial.instSteenrodSquaresMonomialSubmodule`,
  `Polynomial.instIsSteenrodAlgebraMonomialSubmodule`: the mod-$2$ polynomial Steenrod algebra on
  $(\mathbb{Z}/2\mathbb{Z})[X]$ and its $\mathrm{Sq}^1$ Adem relations
  `Polynomial.sq_one_sq_two_mul` and `Polynomial.sq_one_sq_two_mul_add_one`.

## References

* Patrick Orson, Mark Powell, *Mapping class groups of simply connected 4-manifolds with
  boundary*, arXiv:2207.05986 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace AlgebraicTopology

/-! ### Graded Steenrod squares, Cartan summands, and Steenrod algebras -/

/-- A Steenrod square structure on an `ℕ`-graded family of additive commutative monoids
`A = (Aₙ)` consists of additive homomorphisms `Sqⁱₙ : A n →+ A (n + i)` for all `i, n : ℕ`. -/
class SteenrodSquares (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)] where
  /-- The `i`-th Steenrod square additive homomorphism `Sqⁱₙ : A n →+ A (n + i)` on degree-`n`
  classes. -/
  sq (i n : ℕ) : A n →+ A (n + i)

namespace SteenrodSquares

section CartanTerms

variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] [GradedMonoid.GMul A] [SteenrodSquares A]

/-- For `x : A p`, `y : A q`, and `k, i : ℕ`, the `i`-th Cartan summand in `A (p + q + k)` is
`Sqⁱₚ(x) · Sqᵏ⁻ⁱ_q(y)` transported along `(p + i) + (q + (k - i)) = p + q + k` when `i ≤ k`,
and `0` for `k < i`. -/
def cartanTerm (p q k i : ℕ) (x : A p) (y : A q) : A (p + q + k) :=
  if h : (p + i) + (q + (k - i)) = p + q + k then
    h ▸ GradedMonoid.GMul.mul (sq i p x) (sq (k - i) q y)
  else 0

/-- Definitional unfolding of `cartanTerm`. -/
theorem cartanTerm_def (p q k i : ℕ) (x : A p) (y : A q) :
    cartanTerm p q k i x y = if h : (p + i) + (q + (k - i)) = p + q + k then
        h ▸ GradedMonoid.GMul.mul (sq i p x) (sq (k - i) q y)
      else 0 := rfl

/-- For `i ≤ k`, `cartanTerm` evaluates to the graded product `Sqⁱₚ(x) · Sqᵏ⁻ⁱ_q(y)` transported
along `(p + i) + (q + (k - i)) = p + q + k`. -/
@[simp, grind =]
theorem cartanTerm_of_le (p q k i : ℕ) (x : A p) (y : A q) (hi : i ≤ k) :
    cartanTerm p q k i x y = (by omega : (p + i) + (q + (k - i)) = p + q + k) ▸
        GradedMonoid.GMul.mul (sq i p x) (sq (k - i) q y) := by
  have h : (p + i) + (q + (k - i)) = p + q + k := by omega
  simp only [cartanTerm, h, ↓reduceDIte]

/-- For `k < i`, `cartanTerm` vanishes. -/
@[simp, grind =]
theorem cartanTerm_of_gt (p q k i : ℕ) (x : A p) (y : A q) (hi : k < i) :
    cartanTerm p q k i x y = 0 := by
  have h : ¬ ((p + i) + (q + (k - i)) = p + q + k) := by omega
  simp only [cartanTerm, h, ↓reduceDIte]

/-- The `Fin (k + 1)`-indexed `i`-th Cartan summand `Sqⁱₚ(x) · Sqᵏ⁻ⁱ_q(y)` in `A (p + q + k)`. -/
def cartanTermIdx (p q k : ℕ) (x : A p) (y : A q) (i : Fin (k + 1)) : A (p + q + k) :=
  (by omega : (p + i.val) + (q + (k - i.val)) = p + q + k) ▸
    GradedMonoid.GMul.mul (sq i.val p x) (sq (k - i.val) q y)

/-- Evaluation formula for `cartanTermIdx` at index `i : Fin (k + 1)`. -/
@[simp, grind =]
theorem cartanTermIdx_apply (p q k : ℕ) (x : A p) (y : A q) (i : Fin (k + 1)) :
    cartanTermIdx p q k x y i = (by omega : (p + i.val) + (q + (k - i.val)) = p + q + k) ▸
        GradedMonoid.GMul.mul (sq i.val p x) (sq (k - i.val) q y) := rfl

/-- Evaluating `cartanTerm` at `(i : ℕ)` for `i : Fin (k + 1)` agrees with `cartanTermIdx`. -/
theorem cartanTerm_coe_fin (p q k : ℕ) (x : A p) (y : A q) (i : Fin (k + 1)) :
    cartanTerm p q k i.val x y = cartanTermIdx p q k x y i :=
  cartanTerm_of_le p q k i.val x y (Nat.lt_succ_iff.mp i.isLt)

/-- Summing `cartanTerm` over `Finset.range (k + 1)` coincides with summing `cartanTermIdx` over
`Finset.univ : Finset (Fin (k + 1))`. -/
theorem sum_cartanTerm_eq_sum_cartanTermIdx (p q k : ℕ) (x : A p) (y : A q) :
    ∑ i ∈ Finset.range (k + 1), cartanTerm p q k i x y =
      ∑ i : Fin (k + 1), cartanTermIdx p q k x y i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ cartanTerm_coe_fin p q k x y i

end CartanTerms

end SteenrodSquares

/-- An `ℕ`-graded additive commutative monoid `A` with graded multiplication (`GradedMonoid.GMul`)
and `SteenrodSquares` is a *Steenrod algebra* if `Sq⁰` is the identity, `Sqᵖₚ(x) = x · x`,
`Sqⁱₚ(x) = 0` for `p < i`, and `Sqᵏ` satisfies the Cartan formula on graded products. -/
class IsSteenrodAlgebra (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)]
    [GradedMonoid.GMul A] [SteenrodSquares A] : Prop where
  /-- Degree-`0` Steenrod square acts as the identity: `Sq⁰ₙ(x) = x`. -/
  sq_zero (n : ℕ) (x : A n) : SteenrodSquares.sq 0 n x = x
  /-- Top Steenrod square coincides with the graded cup square: `Sqᵖₚ(x) = x · x`. -/
  sq_self (p : ℕ) (x : A p) : SteenrodSquares.sq p p x = GradedMonoid.GMul.mul x x
  /-- Unstability: `Sqⁱₚ(x) = 0` whenever `p < i`. -/
  sq_of_gt {p i : ℕ} (x : A p) (h : p < i) : SteenrodSquares.sq i p x = 0
  /-- Cartan derivation formula on graded products over `Finset.range (k + 1)`. -/
  sq_mul (p q k : ℕ) (x : A p) (y : A q) :
    SteenrodSquares.sq k (p + q) (GradedMonoid.GMul.mul x y) =
      ∑ i ∈ Finset.range (k + 1), SteenrodSquares.cartanTerm p q k i x y

/-- Characterization of `IsSteenrodAlgebra` by its four defining Steenrod axioms over
`Finset.range (k + 1)`. -/
theorem isSteenrodAlgebra_iff (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)]
    [GradedMonoid.GMul A] [SteenrodSquares A] :
    IsSteenrodAlgebra A ↔
      (∀ (n : ℕ) (x : A n), SteenrodSquares.sq 0 n x = x) ∧
      (∀ (p : ℕ) (x : A p), SteenrodSquares.sq p p x = GradedMonoid.GMul.mul x x) ∧
      (∀ (p i : ℕ) (x : A p), p < i → SteenrodSquares.sq i p x = 0) ∧
      (∀ (p q k : ℕ) (x : A p) (y : A q),
        SteenrodSquares.sq k (p + q) (GradedMonoid.GMul.mul x y) =
          ∑ i ∈ Finset.range (k + 1), SteenrodSquares.cartanTerm p q k i x y) :=
  ⟨fun h ↦ ⟨h.sq_zero, h.sq_self, fun _ _ x hi ↦ h.sq_of_gt x hi, h.sq_mul⟩,
    fun ⟨h0, hself, hgt, hmul⟩ ↦ ⟨h0, hself, fun x hi ↦ hgt _ _ x hi, hmul⟩⟩

/-- Equivalent characterization of `IsSteenrodAlgebra` with the Cartan sum indexed over
`Finset.univ : Finset (Fin (k + 1))` via `SteenrodSquares.cartanTermIdx`. -/
theorem isSteenrodAlgebra_iff_fin (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)]
    [GradedMonoid.GMul A] [SteenrodSquares A] :
    IsSteenrodAlgebra A ↔
      (∀ (n : ℕ) (x : A n), SteenrodSquares.sq 0 n x = x) ∧
      (∀ (p : ℕ) (x : A p), SteenrodSquares.sq p p x = GradedMonoid.GMul.mul x x) ∧
      (∀ (p i : ℕ) (x : A p), p < i → SteenrodSquares.sq i p x = 0) ∧
      (∀ (p q k : ℕ) (x : A p) (y : A q),
        SteenrodSquares.sq k (p + q) (GradedMonoid.GMul.mul x y) =
          ∑ i : Fin (k + 1), SteenrodSquares.cartanTermIdx p q k x y i) := by
  rw [isSteenrodAlgebra_iff]
  simp only [SteenrodSquares.sum_cartanTerm_eq_sum_cartanTermIdx]

namespace IsSteenrodAlgebra

variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
  [GradedMonoid.GMul A] [SteenrodSquares A] [IsSteenrodAlgebra A]

/-- In any Steenrod algebra, the Cartan formula holds over `Fin (k + 1)`. -/
theorem sq_mul_fin (p q k : ℕ) (x : A p) (y : A q) :
    SteenrodSquares.sq k (p + q) (GradedMonoid.GMul.mul x y) =
      ∑ i : Fin (k + 1), SteenrodSquares.cartanTermIdx p q k x y i := by
  rw [IsSteenrodAlgebra.sq_mul, SteenrodSquares.sum_cartanTerm_eq_sum_cartanTermIdx]

/-- On degree-`0` classes in a Steenrod algebra, `Sq⁰₀(u) = u`. -/
@[simp, grind =]
theorem sq_zero_zero (u : A 0) :
    SteenrodSquares.sq 0 0 u = u := IsSteenrodAlgebra.sq_zero 0 u

/-- On degree-`0` classes in a Steenrod algebra, `Sqⁱ₀(u) = 0` for all `1 ≤ i`. -/
theorem sq_zero_of_one_le {i : ℕ} (hi : 1 ≤ i) (u : A 0) :
    SteenrodSquares.sq i 0 u = 0 := IsSteenrodAlgebra.sq_of_gt u (by omega)

/-- On degree-`1` classes in a Steenrod algebra, `Sq⁰₁(x) = x`. -/
@[simp, grind =]
theorem sq_zero_one (x : A 1) :
    SteenrodSquares.sq 0 1 x = x := IsSteenrodAlgebra.sq_zero 1 x

/-- On degree-`1` classes in a Steenrod algebra, `Sq¹₁(x) = x · x`. -/
theorem sq_one_one (x : A 1) :
    SteenrodSquares.sq 1 1 x = GradedMonoid.GMul.mul x x := IsSteenrodAlgebra.sq_self 1 x

/-- On degree-`1` classes in a Steenrod algebra, `Sqⁱ₁(x) = 0` for all `2 ≤ i`. -/
theorem sq_one_of_two_le {i : ℕ} (hi : 2 ≤ i) (x : A 1) :
    SteenrodSquares.sq i 1 x = 0 := IsSteenrodAlgebra.sq_of_gt x (by omega)

end IsSteenrodAlgebra

/-! ### Graded Wu formula and scalar polynomial Wu coefficients -/

namespace SteenrodSquares

section MonoidWu

variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] [SteenrodSquares A]

/-- Given a graded Wu sequence `v : ∀ m, A m`, its `k`-th Wu Stiefel--Whitney class in `A k` is
`w_k(v) = ∑ i : Fin (k + 1), Sqⁱ_{k-i}(v_{k-i})`, transported termwise along `(k - i) + i = k`. -/
def wuStiefelWhitney (v : ∀ m, A m) (k : ℕ) : A k :=
  ∑ i : Fin (k + 1),
    (by omega : (k - i.val) + i.val = k) ▸ sq i.val (k - i.val) (v (k - i.val))

/-- Definitional unfolding of `wuStiefelWhitney`. -/
theorem wuStiefelWhitney_def (v : ∀ m, A m) (k : ℕ) :
    wuStiefelWhitney v k = ∑ i : Fin (k + 1),
        (by omega : (k - i.val) + i.val = k) ▸ sq i.val (k - i.val) (v (k - i.val)) := rfl

/-- Evaluating `wuStiefelWhitney` on the zero graded sequence yields `0` in every degree `k`. -/
@[simp, grind =]
theorem wuStiefelWhitney_zero (k : ℕ) :
    wuStiefelWhitney (0 : ∀ m, A m) k = 0 := by
  have hzero {m n : ℕ} (h : m = n) : (h ▸ (0 : A m) : A n) = 0 := by subst h; rfl
  rw [wuStiefelWhitney_def]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [Pi.zero_apply, map_zero]; exact hzero _

/-- `wuStiefelWhitney` is additive in the graded sequence of Wu classes. -/
theorem wuStiefelWhitney_add (u v : ∀ m, A m) (k : ℕ) :
    wuStiefelWhitney (u + v) k = wuStiefelWhitney u k + wuStiefelWhitney v k := by
  have hadd {m n : ℕ} (h : m = n) (x y : A m) : (h ▸ (x + y) : A n) = (h ▸ x) + (h ▸ y) := by
    subst h; rfl
  simp only [wuStiefelWhitney_def, Pi.add_apply, map_add, hadd, Finset.sum_add_distrib]

end MonoidWu

section AlgebraWu

variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
  [GradedMonoid.GMul A] [SteenrodSquares A] [IsSteenrodAlgebra A]

/-- In a Steenrod algebra, the degree-`0` Wu Stiefel--Whitney class is `w_0(v) = v_0`. -/
@[simp, grind =]
theorem wuStiefelWhitney_zero_deg (v : ∀ m, A m) :
    wuStiefelWhitney v 0 = v 0 := by
  rw [wuStiefelWhitney_def, (by decide : (Finset.univ : Finset (Fin 1)) = {0}),
    Finset.sum_singleton]
  exact IsSteenrodAlgebra.sq_zero 0 (v 0)

/-- In a Steenrod algebra, the degree-`1` Wu Stiefel--Whitney class is `w_1(v) = v_1`. -/
@[simp, grind =]
theorem wuStiefelWhitney_one_deg (v : ∀ m, A m) :
    wuStiefelWhitney v 1 = v 1 := by
  rw [wuStiefelWhitney_def, (by decide : (Finset.univ : Finset (Fin 2)) = {0, 1}),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self]
  rw [IsSteenrodAlgebra.sq_zero 1 (v 1), IsSteenrodAlgebra.sq_zero_of_one_le le_rfl (v 0),
    add_zero]

/-- In a Steenrod algebra, the degree-`2` Wu Stiefel--Whitney class is
`w_2(v) = v_2 + v_1 · v_1`. -/
theorem wuStiefelWhitney_two_deg (v : ∀ m, A m) :
    wuStiefelWhitney v 2 = v 2 + GradedMonoid.GMul.mul (v 1) (v 1) := by
  rw [wuStiefelWhitney_def, (by decide : (Finset.univ : Finset (Fin 3)) = {0, 1, 2}),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.reduceSub]
  rw [IsSteenrodAlgebra.sq_zero 2 (v 2), IsSteenrodAlgebra.sq_one_one (v 1),
    IsSteenrodAlgebra.sq_zero_of_one_le (by omega) (v 0), add_zero]

end AlgebraWu

end SteenrodSquares

section PolyWuCoeff

variable {R : Type*} [Semiring R]

/-- Over a semiring `R`, the `k`-th polynomial Wu scalar coefficient of `c : ℕ → R` is
`w_k^{poly}(c) = ∑ i ∈ Finset.range (k + 1), ((k - i).choose i : R) * c (k - i)`. -/
def polyWuCoeff (c : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), (Nat.choose (k - i) i : R) * c (k - i)

/-- Definitional unfolding of `polyWuCoeff`. -/
theorem polyWuCoeff_def (c : ℕ → R) (k : ℕ) :
    polyWuCoeff c k = ∑ i ∈ Finset.range (k + 1), (Nat.choose (k - i) i : R) * c (k - i) := rfl

/-- Evaluating `polyWuCoeff` on the zero coefficient sequence yields `0`. -/
@[simp, grind =]
theorem polyWuCoeff_zero (k : ℕ) :
    polyWuCoeff (0 : ℕ → R) k = 0 := by
  simp only [polyWuCoeff_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- `polyWuCoeff` is additive on scalar coefficient sequences. -/
theorem polyWuCoeff_add (c d : ℕ → R) (k : ℕ) :
    polyWuCoeff (c + d) k = polyWuCoeff c k + polyWuCoeff d k := by
  simp only [polyWuCoeff_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Pointwise additivity of `polyWuCoeff`. -/
theorem polyWuCoeff_add_apply (c d : ℕ → R) (k : ℕ) :
    polyWuCoeff (fun n ↦ c n + d n) k = polyWuCoeff c k + polyWuCoeff d k := polyWuCoeff_add c d k

/-- Semiring homomorphisms commute with `polyWuCoeff`. -/
theorem map_polyWuCoeff {S : Type*} [Semiring S] (f : R →+* S) (c : ℕ → R) (k : ℕ) :
    f (polyWuCoeff c k) = polyWuCoeff (fun n ↦ f (c n)) k := by
  simp only [polyWuCoeff_def, map_sum, map_mul, map_natCast]

/-- In degree `0`, `polyWuCoeff c 0 = c 0`. -/
@[simp, grind =]
theorem polyWuCoeff_zero_deg (c : ℕ → R) :
    polyWuCoeff c 0 = c 0 := by
  simp only [polyWuCoeff_def, zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul]

/-- In degree `1`, `polyWuCoeff c 1 = c 1`. -/
@[simp, grind =]
theorem polyWuCoeff_one_deg (c : ℕ → R) :
    polyWuCoeff c 1 = c 1 := by
  simp only [polyWuCoeff_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    tsub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_self, Nat.choose_zero_succ,
    Nat.cast_zero, zero_mul, add_zero]

/-- In degree `2`, `polyWuCoeff c 2 = c 2 + c 1`. -/
@[simp, grind =]
theorem polyWuCoeff_two_deg (c : ℕ → R) :
    polyWuCoeff c 2 = c 2 + c 1 := by
  rw [polyWuCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  norm_num

end PolyWuCoeff

/-! ### Mod-`2` Adem binomial coefficients and binomial absorption congruences -/

/-- The mod-`2` Adem binomial coefficient
`c_Adem(a, b, j) = ((b - 1 - j).choose (a - 2 * j) : ZMod 2)` with natural subtraction on `ℕ`. -/
def ademCoeff (a b j : ℕ) : ZMod 2 := ((b - 1 - j).choose (a - 2 * j) : ZMod 2)

/-- Definitional unfolding of `ademCoeff`. -/
theorem ademCoeff_def (a b j : ℕ) :
    ademCoeff a b j = ((b - 1 - j).choose (a - 2 * j) : ZMod 2) := rfl

/-- Whenever `a < 2 * b` and `j ≤ a / 2`, truncated natural subtraction in `b - 1 - j` and
`a - 2 * j` coincides with integer subtraction. -/
theorem ademCoeff_sub_intCast {a b j : ℕ} (hab : a < 2 * b) (hj : j ≤ a / 2) :
    ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - j ∧
      ((a - 2 * j : ℕ) : ℤ) = (a : ℤ) - 2 * j := by
  omega

/-- For every inadmissible triple `0 < a`, `a < 2 * b`, and `j ≤ a / 2`, we have the strict upper
bound `j < a` and natural subtraction in `b - 1 - j` and `a - 2 * j` coincides with integer
subtraction. -/
theorem ademCoeff_inadmissible_sub_intCast {a b j : ℕ} (ha : 0 < a) (hab : a < 2 * b)
    (hj : j ≤ a / 2) :
    j < a ∧ ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - j ∧
      ((a - 2 * j : ℕ) : ℤ) = (a : ℤ) - 2 * j := by
  omega

/-- Parity characterization of vanishing of `ademCoeff`: `ademCoeff a b j = 0` iff
`(b - 1 - j).choose (a - 2 * j) % 2 = 0`. -/
theorem ademCoeff_eq_zero_iff (a b j : ℕ) :
    ademCoeff a b j = 0 ↔ (b - 1 - j).choose (a - 2 * j) % 2 = 0 := by
  rw [ademCoeff_def, ← ZMod.natCast_mod _ 2]
  rcases Nat.mod_two_eq_zero_or_one ((b - 1 - j).choose (a - 2 * j)) with h | h <;>
    · rw [h]; decide

/-- Parity characterization of nonvanishing of `ademCoeff`: `ademCoeff a b j = 1` iff
`(b - 1 - j).choose (a - 2 * j) % 2 = 1`. -/
theorem ademCoeff_eq_one_iff (a b j : ℕ) :
    ademCoeff a b j = 1 ↔ (b - 1 - j).choose (a - 2 * j) % 2 = 1 := by
  rw [ademCoeff_def, ← ZMod.natCast_mod _ 2]
  rcases Nat.mod_two_eq_zero_or_one ((b - 1 - j).choose (a - 2 * j)) with h | h <;>
    · rw [h]; decide

/-- Whenever `a ≤ 2 * j`, `a - 2 * j = 0`, so `ademCoeff a b j = 1`. -/
theorem ademCoeff_of_le_two_mul {a j : ℕ} (b : ℕ) (h : a ≤ 2 * j) :
    ademCoeff a b j = 1 := by
  rw [ademCoeff_def, Nat.sub_eq_zero_of_le h, Nat.choose_zero_right, Nat.cast_one]

/-- Along the top Adem summation index `a = 2 * j`, `ademCoeff (2 * j) b j = 1`. -/
@[simp, grind =]
theorem ademCoeff_two_mul_left (b j : ℕ) :
    ademCoeff (2 * j) b j = 1 := ademCoeff_of_le_two_mul b le_rfl

/-- Whenever `b - 1 - j < a - 2 * j`, the binomial coefficient vanishes, so
`ademCoeff a b j = 0`. -/
theorem ademCoeff_of_lt {a b j : ℕ} (h : b - 1 - j < a - 2 * j) :
    ademCoeff a b j = 0 := by
  rw [ademCoeff_def, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

/-- At `a = 1` and `j = 0`, `ademCoeff 1 b 0` simplifies to `((b - 1 : ℕ) : ZMod 2)`. -/
theorem ademCoeff_one_zero (b : ℕ) :
    ademCoeff 1 b 0 = ((b - 1 : ℕ) : ZMod 2) := by
  simp only [ademCoeff_def, mul_zero, tsub_zero, Nat.choose_one_right]

/-- For `1 ≤ k`, `ademCoeff 1 (2 * k) 0 = 1`. -/
theorem ademCoeff_one_two_mul_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    ademCoeff 1 (2 * k) 0 = 1 := by
  have hsub : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [ademCoeff_one_zero, hsub]
  push_cast
  rw [CharTwo.two_eq_zero (R := ZMod 2), zero_mul, zero_add]

/-- At `a = 1` and `b = 2 * k`, `ademCoeff 1 (2 * k) 0 = 1` holds if and only if `1 ≤ k`. -/
@[simp, grind =]
theorem ademCoeff_one_two_mul_iff (k : ℕ) :
    ademCoeff 1 (2 * k) 0 = 1 ↔ 1 ≤ k := by
  rcases k with _ | k
  · decide
  · refine ⟨fun _ ↦ by omega, fun hk ↦ ademCoeff_one_two_mul_of_one_le hk⟩

/-- At `a = 1` and `b = 2 * k + 1`, `ademCoeff 1 (2 * k + 1) 0 = 0` for every `k : ℕ`. -/
@[simp, grind =]
theorem ademCoeff_one_two_mul_add_one (k : ℕ) :
    ademCoeff 1 (2 * k + 1) 0 = 0 := by
  rw [ademCoeff_one_zero, Nat.add_sub_cancel]
  push_cast
  rw [CharTwo.two_eq_zero (R := ZMod 2), zero_mul]

private lemma choose_one_mul_choose_zmod_two (m n : ℕ) :
    ((n + m).choose 1 : ZMod 2) * (n.choose m : ZMod 2) =
      (n.choose (m + 1) : ZMod 2) * ((m : ZMod 2) + 1) := by
  by_cases hnm : n < m
  · simp only [Nat.choose_eq_zero_of_lt hnm, Nat.choose_eq_zero_of_lt (by omega : n < m + 1),
      Nat.cast_zero, mul_zero, zero_mul]
  · have hnm_eq : n + m = (n - m) + 2 * m := by omega
    have hsub : ((n + m : ℕ) : ZMod 2) = ((n - m : ℕ) : ZMod 2) := by
      rw [hnm_eq]
      push_cast
      rw [CharTwo.two_eq_zero (R := ZMod 2), zero_mul, add_zero]
    have habs := congrArg (Nat.cast (R := ZMod 2)) (Nat.choose_succ_right_eq n m)
    push_cast at habs
    rw [Nat.choose_one_right, hsub, mul_comm, ← habs]

/-- Mod-`2` binomial absorption congruence `((n + 2 * k).choose 1) * (n.choose (2 * k)) =
n.choose (2 * k + 1)` in `ZMod 2`. -/
theorem choose_one_mul_choose_two_mul_zmod_two (k n : ℕ) :
    ((n + 2 * k).choose 1 : ZMod 2) * (n.choose (2 * k) : ZMod 2) =
      (n.choose (2 * k + 1) : ZMod 2) := by
  rw [choose_one_mul_choose_zmod_two]
  push_cast
  rw [CharTwo.two_eq_zero (R := ZMod 2), zero_mul, zero_add, mul_one]

/-- Mod-`2` binomial absorption congruence `((n + 2 * k + 1).choose 1) * (n.choose (2 * k + 1)) =
0` in `ZMod 2`. -/
theorem choose_one_mul_choose_two_mul_add_one_zmod_two (k n : ℕ) :
    ((n + 2 * k + 1).choose 1 : ZMod 2) * (n.choose (2 * k + 1) : ZMod 2) = 0 := by
  rw [add_assoc, choose_one_mul_choose_zmod_two]
  push_cast
  rw [CharTwo.two_eq_zero (R := ZMod 2), zero_mul, zero_add,
    CharTwo.add_self_eq_zero (1 : ZMod 2), mul_zero]

/-- Low-degree Adem evaluation `ademCoeff 1 2 0 = 1` (`Sq¹ Sq² = Sq³`). -/
theorem ademCoeff_one_two_zero : ademCoeff 1 2 0 = 1 := by decide

/-- Low-degree Adem evaluation `ademCoeff 1 3 0 = 0` (`Sq¹ Sq³ = 0`). -/
theorem ademCoeff_one_three_zero : ademCoeff 1 3 0 = 0 := by decide

/-- Low-degree Adem evaluation `ademCoeff 2 2 0 = 0` (`Sq² Sq² = Sq³ Sq¹`). -/
theorem ademCoeff_two_two_zero : ademCoeff 2 2 0 = 0 := by decide

/-- Low-degree Adem evaluation `ademCoeff 2 2 1 = 1` (`Sq² Sq² = Sq³ Sq¹`). -/
theorem ademCoeff_two_two_one : ademCoeff 2 2 1 = 1 := by decide

/-- Low-degree Adem evaluation `ademCoeff 2 3 0 = 1` (`Sq² Sq³ = Sq⁵ + Sq⁴ Sq¹`). -/
theorem ademCoeff_two_three_zero : ademCoeff 2 3 0 = 1 := by decide

/-- Low-degree Adem evaluation `ademCoeff 2 3 1 = 1` (`Sq² Sq³ = Sq⁵ + Sq⁴ Sq¹`). -/
theorem ademCoeff_two_three_one : ademCoeff 2 3 1 = 1 := by decide

/-- Low-degree Adem evaluation `ademCoeff 3 3 0 = 0` (`Sq³ Sq³ = Sq⁵ Sq¹`). -/
theorem ademCoeff_three_three_zero : ademCoeff 3 3 0 = 0 := by decide

/-- Low-degree Adem evaluation `ademCoeff 3 3 1 = 1` (`Sq³ Sq³ = Sq⁵ Sq¹`). -/
theorem ademCoeff_three_three_one : ademCoeff 3 3 1 = 1 := by decide

/-- Low-degree Adem evaluation `ademCoeff 4 3 0 = 0` (`Sq⁴ Sq³ = Sq⁵ Sq²`). -/
theorem ademCoeff_four_three_zero : ademCoeff 4 3 0 = 0 := by decide

/-- Low-degree Adem evaluation `ademCoeff 4 3 1 = 0` (`Sq⁴ Sq³ = Sq⁵ Sq²`). -/
theorem ademCoeff_four_three_one : ademCoeff 4 3 1 = 0 := by decide

/-- Low-degree Adem evaluation `ademCoeff 4 3 2 = 1` (`Sq⁴ Sq³ = Sq⁵ Sq²`). -/
theorem ademCoeff_four_three_two : ademCoeff 4 3 2 = 1 := by decide

end AlgebraicTopology

/-! ### Polynomial monomial grading, mod-`2` polynomial Steenrod algebra, and Adem relations -/

namespace Polynomial

open AlgebraicTopology DirectSum

section SemiringGrading

variable {R : Type*} [Semiring R]

variable (R) in
/-- The `n`-th homogeneous monomial submodule `R · X^n ≤ R[X]`, defined as the range of
`Polynomial.monomial n`. -/
noncomputable def monomialSubmodule (n : ℕ) : Submodule R R[X] := LinearMap.range (monomial n)

variable (R) in
/-- Definitional unfolding of `monomialSubmodule`. -/
theorem monomialSubmodule_def (n : ℕ) : monomialSubmodule R n = LinearMap.range (monomial n) := rfl

/-- Membership criterion for `monomialSubmodule R n`: a polynomial lies in the degree-`n` monomial
submodule if and only if it is `monomial n r` for some `r : R`. -/
@[simp, grind =]
theorem mem_monomialSubmodule_iff {n : ℕ} {p : R[X]} :
    p ∈ monomialSubmodule R n ↔ ∃ r : R, monomial n r = p := Iff.rfl

variable (R) in
/-- Every monomial `monomial n r` lies in `monomialSubmodule R n`. -/
theorem monomial_mem_monomialSubmodule (n : ℕ) (r : R) :
    monomial n r ∈ monomialSubmodule R n :=
  ⟨r, rfl⟩

variable (R) in
/-- The monomial power `X ^ n` lies in `monomialSubmodule R n`. -/
theorem X_pow_mem_monomialSubmodule (n : ℕ) :
    (X : R[X]) ^ n ∈ monomialSubmodule R n :=
  ⟨1, monomial_one_right_eq_X_pow n⟩

variable (R) in
/-- The indeterminate `X` lies in `monomialSubmodule R 1`. -/
theorem X_mem_monomialSubmodule :
    (X : R[X]) ∈ monomialSubmodule R 1 :=
  ⟨1, monomial_one_one_eq_X⟩

variable (R) in
/-- Multiplicative `SetLike.GradedMonoid` instance on `monomialSubmodule R`, inducing
`GradedMonoid.GOne`, `GradedMonoid.GMul`, `DirectSum.GSemiring`, and (when `R` is commutative)
`DirectSum.GCommSemiring` on `fun n ↦ monomialSubmodule R n`. -/
instance instSetLikeGradedMonoidMonomialSubmodule :
    SetLike.GradedMonoid (monomialSubmodule R) where
  one_mem := ⟨1, by simp⟩
  mul_mem _ _ _ _ := by
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by rw [monomial_mul_monomial]⟩

variable (R) in
/-- Canonical `R`-linear equivalence `R ≃ₗ[R] monomialSubmodule R n` sending `r ↦ r X^n` with
inverse given by degree-`n` coefficient extraction `lcoeff R n`. -/
noncomputable def monomialLinearEquiv (n : ℕ) : R ≃ₗ[R] monomialSubmodule R n :=
  LinearEquiv.ofLinearMap
    ((monomial n).codRestrict (monomialSubmodule R n) (monomial_mem_monomialSubmodule R n))
    ((lcoeff R n).comp (monomialSubmodule R n).subtype)
    (LinearMap.ext fun ⟨_, ⟨r, hr⟩⟩ ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, lcoeff_apply,
        Submodule.subtype_apply, ← hr, coeff_monomial_same, LinearMap.id_apply])
    (LinearMap.ext fun r ↦ by
      simp only [LinearMap.comp_apply, lcoeff_apply, Submodule.subtype_apply,
        LinearMap.codRestrict_apply, coeff_monomial_same, LinearMap.id_apply])

variable (R) in
/-- Definitional unfolding of `monomialLinearEquiv`. -/
theorem monomialLinearEquiv_def (n : ℕ) :
    monomialLinearEquiv R n = LinearEquiv.ofLinearMap
        ((monomial n).codRestrict (monomialSubmodule R n) (monomial_mem_monomialSubmodule R n))
        ((lcoeff R n).comp (monomialSubmodule R n).subtype)
        (LinearMap.ext fun ⟨_, ⟨r, hr⟩⟩ ↦ Subtype.ext <| by
          simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, lcoeff_apply,
            Submodule.subtype_apply, ← hr, coeff_monomial_same, LinearMap.id_apply])
        (LinearMap.ext fun r ↦ by
          simp only [LinearMap.comp_apply, lcoeff_apply, Submodule.subtype_apply,
            LinearMap.codRestrict_apply, coeff_monomial_same, LinearMap.id_apply]) := rfl

/-- Underlying polynomial coercion of `monomialLinearEquiv R n r` is `monomial n r`. -/
@[simp, grind =]
theorem coe_monomialLinearEquiv (n : ℕ) (r : R) :
    ((monomialLinearEquiv R n r : monomialSubmodule R n) : R[X]) = monomial n r := rfl

/-- The inverse of `monomialLinearEquiv R n` extracts the degree-`n` coefficient. -/
@[simp, grind =]
theorem monomialLinearEquiv_symm_apply (n : ℕ) (x : monomialSubmodule R n) :
    (monomialLinearEquiv R n).symm x = (x : R[X]).coeff n := rfl

variable (R) in
/-- The graded identity in `monomialSubmodule R 0` corresponds to `1 : R` under
`monomialLinearEquiv R 0`. -/
@[simp]
theorem gOne_eq_monomialLinearEquiv :
    GradedMonoid.GOne.one (A := fun m ↦ monomialSubmodule R m) = monomialLinearEquiv R 0 1 := by
  apply Subtype.ext
  exact monomial_zero_one.symm

/-- Graded multiplication `GradedMonoid.GMul.mul` on `monomialSubmodule R` intertwines scalar
multiplication in `R` via `monomialLinearEquiv`. -/
@[simp, grind =]
theorem gMul_monomialLinearEquiv (p q : ℕ) (a b : R) :
    GradedMonoid.GMul.mul (A := fun m ↦ monomialSubmodule R m)
      (monomialLinearEquiv R p a) (monomialLinearEquiv R q b) =
      monomialLinearEquiv R (p + q) (a * b) := by
  apply Subtype.ext
  exact monomial_mul_monomial p q a b

/-- Transporting `monomialLinearEquiv R m r` along an equality `h : m = n` yields
`monomialLinearEquiv R n r`. -/
theorem eq_rec_monomialLinearEquiv {m n : ℕ} (h : m = n) (r : R) :
    (h ▸ monomialLinearEquiv R m r : monomialSubmodule R n) = monomialLinearEquiv R n r := by
  subst h
  rfl

end SemiringGrading

section CommSemiringGradedAlgebra

variable (R : Type*) [CommSemiring R]

/-- Canonical `R`-algebra decomposition homomorphism
`R[X] →ₐ[R] ⨁ n : ℕ, monomialSubmodule R n` sending `X` to its degree-`1` homogeneous generator. -/
noncomputable def decomposeAlgHom : R[X] →ₐ[R] ⨁ n : ℕ, monomialSubmodule R n :=
  aeval (DirectSum.of (fun n ↦ monomialSubmodule R n) 1 ⟨X, X_mem_monomialSubmodule R⟩)

/-- Definitional unfolding of `decomposeAlgHom`. -/
theorem decomposeAlgHom_def :
    decomposeAlgHom R =
      aeval (DirectSum.of (fun n ↦ monomialSubmodule R n) 1 ⟨X, X_mem_monomialSubmodule R⟩) := rfl

/-- Evaluation of `decomposeAlgHom R` on the indeterminate `X`. -/
@[simp, grind =]
theorem decomposeAlgHom_X :
    decomposeAlgHom R X =
      DirectSum.of (fun n ↦ monomialSubmodule R n) 1 ⟨X, X_mem_monomialSubmodule R⟩ := aeval_X _

/-- Internal `GradedAlgebra` instance on `R[X]` graded by `monomialSubmodule R`. -/
noncomputable instance instGradedAlgebraMonomialSubmodule :
    GradedAlgebra (monomialSubmodule R) :=
  GradedAlgebra.ofAlgHom (monomialSubmodule R) (decomposeAlgHom R)
    (by
      ext1
      simp [decomposeAlgHom])
    (by
      rintro n ⟨_, ⟨r, rfl⟩⟩
      simp only [decomposeAlgHom, aeval_monomial]
      have hpow : (DirectSum.of (fun m ↦ monomialSubmodule R m) 1
          ⟨X, X_mem_monomialSubmodule R⟩) ^ n =
          DirectSum.of (fun m ↦ monomialSubmodule R m) n
            ⟨X ^ n, X_pow_mem_monomialSubmodule R n⟩ := by
        induction n with
        | zero =>
          rw [pow_zero]
          exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl rfl)
        | succ m ih =>
          rw [pow_succ, ih, DirectSum.of_mul_of]
          exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl (pow_succ X m).symm)
      rw [hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← DirectSum.of_smul]
      have hsmul : (r • (⟨X ^ n, X_pow_mem_monomialSubmodule R n⟩ : monomialSubmodule R n) :
          monomialSubmodule R n) = ⟨monomial n r, monomial_mem_monomialSubmodule R n r⟩ :=
        Subtype.ext (by rw [SetLike.val_smul, smul_eq_C_mul, C_mul_X_pow_eq_monomial])
      rw [hsmul])

/-- Canonical internal `R`-algebra equivalence `R[X] ≃ₐ[R] ⨁ n : ℕ, monomialSubmodule R n` induced
by `instGradedAlgebraMonomialSubmodule`. -/
noncomputable def monomialDecomposeAlgEquiv : R[X] ≃ₐ[R] ⨁ n : ℕ, monomialSubmodule R n :=
  DirectSum.decomposeAlgEquiv (monomialSubmodule R)

/-- Definitional unfolding of `monomialDecomposeAlgEquiv`. -/
theorem monomialDecomposeAlgEquiv_def :
    monomialDecomposeAlgEquiv R = DirectSum.decomposeAlgEquiv (monomialSubmodule R) := rfl

/-- The inverse of `monomialDecomposeAlgEquiv R` maps a homogeneous component to its underlying
polynomial. -/
@[simp, grind =]
theorem monomialDecomposeAlgEquiv_symm_of (n : ℕ) (x : monomialSubmodule R n) :
    (monomialDecomposeAlgEquiv R).symm (DirectSum.of (fun m ↦ monomialSubmodule R m) n x) =
      (x : R[X]) := by
  simp [monomialDecomposeAlgEquiv]

end CommSemiringGradedAlgebra

section ModTwoSteenrodPolynomial

/-- The total Steenrod square `(ZMod 2)`-algebra endomorphism on `(ZMod 2)[X]` uniquely determined
by `X ↦ X + X ^ 2`. -/
noncomputable def totalSteenrodSq : (ZMod 2)[X] →ₐ[ZMod 2] (ZMod 2)[X] :=
  aeval (X + X ^ 2 : (ZMod 2)[X])

/-- Definitional unfolding of `totalSteenrodSq`. -/
theorem totalSteenrodSq_def : totalSteenrodSq = aeval (X + X ^ 2 : (ZMod 2)[X]) := rfl

/-- Evaluation of `totalSteenrodSq` on the indeterminate `X`. -/
@[simp, grind =]
theorem totalSteenrodSq_X :
    totalSteenrodSq X = X + X ^ 2 := aeval_X (X + X ^ 2 : (ZMod 2)[X])

/-- On a degree-`n` monomial `monomial n c` in `(ZMod 2)[X]`, the degree-`(n + i)` coefficient of
`totalSteenrodSq` equals `(n.choose i : ZMod 2) * c`. -/
theorem coeff_totalSteenrodSq_monomial (n i : ℕ) (c : ZMod 2) :
    (totalSteenrodSq (monomial n c)).coeff (n + i) = (Nat.choose n i : ZMod 2) * c := by
  rw [totalSteenrodSq, aeval_monomial, algebraMap_eq, coeff_C_mul]
  have hpow : (X + X ^ 2 : (ZMod 2)[X]) ^ n =
      ∑ m ∈ Finset.range (n + 1), C (Nat.choose n m : ZMod 2) * X ^ (n + m) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hexp : 2 * m + (n - m) = n + m := by
      have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      omega
    rw [← pow_mul, ← pow_add, hexp, map_natCast, mul_comm]
  rw [hpow, finsetSum_coeff, mul_comm]
  congr 1
  by_cases hi : i ≤ n
  · rw [Finset.sum_eq_single i]
    · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
    · intro m _ hmi
      simp only [coeff_C_mul, coeff_X_pow, add_right_inj, hmi.symm, ↓reduceIte, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi), Nat.cast_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hne : i ≠ m := by
      have hlt : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      omega
    simp only [coeff_C_mul, coeff_X_pow, add_right_inj, hne, ↓reduceIte, mul_zero]

/-- Canonical `SteenrodSquares` structure on `monomialSubmodule (ZMod 2)` induced by extracting the
degree-`(n + i)` homogeneous component of `totalSteenrodSq`. -/
noncomputable instance instSteenrodSquaresMonomialSubmodule :
    SteenrodSquares (fun n ↦ monomialSubmodule (ZMod 2) n) where
  sq i n :=
    ((monomialLinearEquiv (ZMod 2) (n + i)).toLinearMap.comp
      ((lcoeff (ZMod 2) (n + i)).comp
        (totalSteenrodSq.toLinearMap.comp
          (monomialSubmodule (ZMod 2) n).subtype))).toAddMonoidHom

/-- Underlying polynomial coercion of `SteenrodSquares.sq i n x` on `monomialSubmodule (ZMod 2)` is
the degree-`(n + i)` monomial term of `totalSteenrodSq x`. -/
@[simp, grind =]
theorem coe_sq_monomialSubmodule (i n : ℕ) (x : monomialSubmodule (ZMod 2) n) :
    ((SteenrodSquares.sq (A := fun m ↦ monomialSubmodule (ZMod 2) m) i n x :
        monomialSubmodule (ZMod 2) (n + i)) : (ZMod 2)[X]) =
      monomial (n + i) ((totalSteenrodSq (x : (ZMod 2)[X])).coeff (n + i)) := rfl

/-- On `(ZMod 2)[X]`, `Sqⁱₙ` acts on `monomialLinearEquiv (ZMod 2) n c` by multiplying by
`(n.choose i : ZMod 2)`. -/
@[simp, grind =]
theorem sq_monomialLinearEquiv (i n : ℕ) (c : ZMod 2) :
    SteenrodSquares.sq (A := fun m ↦ monomialSubmodule (ZMod 2) m) i n
      (monomialLinearEquiv (ZMod 2) n c) =
      monomialLinearEquiv (ZMod 2) (n + i) ((Nat.choose n i : ZMod 2) * c) := by
  apply Subtype.ext
  rw [coe_sq_monomialSubmodule, coe_monomialLinearEquiv, coe_monomialLinearEquiv,
    coeff_totalSteenrodSq_monomial]

/-- Evaluation of `SteenrodSquares.cartanTerm` on homogeneous monomials in `(ZMod 2)[X]` for
`i ≤ k`. -/
theorem cartanTerm_monomialLinearEquiv_of_le (p q k i : ℕ) (a b : ZMod 2) (hi : i ≤ k) :
    SteenrodSquares.cartanTerm (A := fun m ↦ monomialSubmodule (ZMod 2) m) p q k i
      (monomialLinearEquiv (ZMod 2) p a) (monomialLinearEquiv (ZMod 2) q b) =
      monomialLinearEquiv (ZMod 2) (p + q + k)
        (((Nat.choose p i : ZMod 2) * a) * ((Nat.choose q (k - i) : ZMod 2) * b)) := by
  rw [SteenrodSquares.cartanTerm_of_le _ _ _ _ _ _ hi, sq_monomialLinearEquiv,
    sq_monomialLinearEquiv, gMul_monomialLinearEquiv, eq_rec_monomialLinearEquiv]

/-- The homogeneous polynomial algebra `monomialSubmodule (ZMod 2)` satisfies `IsSteenrodAlgebra`
via Vandermonde's convolution identity. -/
instance instIsSteenrodAlgebraMonomialSubmodule :
    IsSteenrodAlgebra (fun n ↦ monomialSubmodule (ZMod 2) n) where
  sq_zero n x := by
    obtain ⟨c, rfl⟩ := (monomialLinearEquiv (ZMod 2) n).surjective x
    rw [sq_monomialLinearEquiv, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rfl
  sq_self p x := by
    obtain ⟨c, rfl⟩ := (monomialLinearEquiv (ZMod 2) p).surjective x
    have hc : c * c = c := by revert c; decide
    rw [sq_monomialLinearEquiv, gMul_monomialLinearEquiv, Nat.choose_self, Nat.cast_one, one_mul,
      hc]
  sq_of_gt {_ _} x hi := by
    obtain ⟨c, rfl⟩ := (monomialLinearEquiv (ZMod 2) _).surjective x
    rw [sq_monomialLinearEquiv, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul, map_zero]
  sq_mul p q k x y := by
    obtain ⟨a, rfl⟩ := (monomialLinearEquiv (ZMod 2) p).surjective x
    obtain ⟨b, rfl⟩ := (monomialLinearEquiv (ZMod 2) q).surjective y
    rw [gMul_monomialLinearEquiv, sq_monomialLinearEquiv, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.choose i * q.choose j) k]
    push_cast
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [cartanTerm_monomialLinearEquiv_of_le p q k i a b
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    congr 1
    ring

/-- On the degree-`1` generator `X` of `(ZMod 2)[X]`, `Sq¹₁(X) = X ^ 2`. -/
theorem sq_one_one_X :
    ((SteenrodSquares.sq (A := fun m ↦ monomialSubmodule (ZMod 2) m) 1 1
        ⟨X, X_mem_monomialSubmodule (ZMod 2)⟩ :
        monomialSubmodule (ZMod 2) 2) : (ZMod 2)[X]) = X ^ 2 := by
  have hx : (⟨X, X_mem_monomialSubmodule (ZMod 2)⟩ : monomialSubmodule (ZMod 2) 1) =
      monomialLinearEquiv (ZMod 2) 1 1 := Subtype.ext monomial_one_one_eq_X.symm
  rw [hx, sq_monomialLinearEquiv, Nat.choose_self, Nat.cast_one, one_mul, coe_monomialLinearEquiv,
    monomial_one_right_eq_X_pow]

/-- Non-vacuity witness: `monomialSubmodule (ZMod 2)` is nontrivial and admits a `SteenrodSquares`
structure satisfying `IsSteenrodAlgebra` with `Sq¹₁(X) ≠ 0`. -/
theorem exists_isSteenrodAlgebra_monomialSubmodule :
    Nontrivial (monomialSubmodule (ZMod 2) 1) ∧
    ∃ (inst : SteenrodSquares (fun n ↦ monomialSubmodule (ZMod 2) n)),
      @IsSteenrodAlgebra (fun n ↦ monomialSubmodule (ZMod 2) n) _ _ inst ∧
      @SteenrodSquares.sq (fun n ↦ monomialSubmodule (ZMod 2) n) _ inst 1 1
        ⟨X, X_mem_monomialSubmodule (ZMod 2)⟩ ≠ 0 := by
  refine ⟨(monomialLinearEquiv (ZMod 2) 1).symm.toEquiv.nontrivial,
    instSteenrodSquaresMonomialSubmodule, instIsSteenrodAlgebraMonomialSubmodule, ?_⟩
  intro h
  have hval := congrArg (fun z : monomialSubmodule (ZMod 2) 2 ↦ (z : (ZMod 2)[X]).coeff 2) h
  simp only [sq_one_one_X, coeff_X_pow, ↓reduceIte, ZeroMemClass.coe_zero, coeff_zero,
    one_ne_zero] at hval

/-- Non-tautology witness: the identically zero `SteenrodSquares` structure on the nontrivial
graded family `monomialSubmodule (ZMod 2)` fails `IsSteenrodAlgebra`. -/
theorem exists_not_isSteenrodAlgebra_monomialSubmodule :
    Nontrivial (monomialSubmodule (ZMod 2) 0) ∧
    ∃ (inst : SteenrodSquares (fun n ↦ monomialSubmodule (ZMod 2) n)),
      ¬ @IsSteenrodAlgebra (fun n ↦ monomialSubmodule (ZMod 2) n) _ _ inst := by
  refine ⟨(monomialLinearEquiv (ZMod 2) 0).symm.toEquiv.nontrivial, ⟨fun _ _ ↦ 0⟩, fun h ↦ ?_⟩
  have h0 : (0 : monomialSubmodule (ZMod 2) 0) = monomialLinearEquiv (ZMod 2) 0 1 :=
    @IsSteenrodAlgebra.sq_zero (fun n ↦ monomialSubmodule (ZMod 2) n) _ _
      ⟨fun _ _ ↦ 0⟩ h 0 (monomialLinearEquiv (ZMod 2) 0 1)
  have hcoeff := congrArg (fun z : monomialSubmodule (ZMod 2) 0 ↦ (z : (ZMod 2)[X]).coeff 0) h0
  simp only [ZeroMemClass.coe_zero, coeff_zero, coe_monomialLinearEquiv, coeff_monomial_same,
    zero_ne_one] at hcoeff

/-- Intertwining of the graded Wu formula `SteenrodSquares.wuStiefelWhitney` on
`monomialSubmodule (ZMod 2)` with `polyWuCoeff` via `monomialLinearEquiv`. -/
theorem wuStiefelWhitney_monomialLinearEquiv (c : ℕ → ZMod 2) (k : ℕ) :
    SteenrodSquares.wuStiefelWhitney (A := fun m ↦ monomialSubmodule (ZMod 2) m)
      (fun m ↦ monomialLinearEquiv (ZMod 2) m (c m)) k =
      monomialLinearEquiv (ZMod 2) k (polyWuCoeff c k) := by
  rw [SteenrodSquares.wuStiefelWhitney_def, polyWuCoeff_def, ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq_monomialLinearEquiv]
  exact eq_rec_monomialLinearEquiv (by omega) _

/-- For the Wu sequence on `(ZMod 2)[X]` with `v_1 = X` and `v_m = 0` for `m ≠ 1`, the second
Stiefel--Whitney class evaluates to `X ^ 2`. -/
theorem wuStiefelWhitney_single_X_two :
    SteenrodSquares.wuStiefelWhitney (A := fun m ↦ monomialSubmodule (ZMod 2) m)
      (fun m ↦ monomialLinearEquiv (ZMod 2) m (if m = 1 then 1 else 0)) 2 =
      monomialLinearEquiv (ZMod 2) 2 1 := by
  rw [wuStiefelWhitney_monomialLinearEquiv, polyWuCoeff_two_deg]
  rfl

/-- Nonvanishing witness for `SteenrodSquares.wuStiefelWhitney` in degree `2` on `(ZMod 2)[X]`:
when `v_1 = X` and `v_m = 0` for `m ≠ 1`, `w_2(v) ≠ 0`. -/
theorem wuStiefelWhitney_single_X_two_ne_zero :
    SteenrodSquares.wuStiefelWhitney (A := fun m ↦ monomialSubmodule (ZMod 2) m)
      (fun m ↦ monomialLinearEquiv (ZMod 2) m (if m = 1 then 1 else 0)) 2 ≠ 0 := by
  rw [wuStiefelWhitney_single_X_two]
  intro h
  have hcoeff := congrArg (fun z : monomialSubmodule (ZMod 2) 2 ↦ (z : (ZMod 2)[X]).coeff 2) h
  simp only [coe_monomialLinearEquiv, coeff_monomial_same, ZeroMemClass.coe_zero, coeff_zero,
    one_ne_zero] at hcoeff

/-- The Adem relation `Sq¹_{n + 2k}(Sq²ᵏ_n(x)) = Sq²ᵏ⁺¹_n(x)` on `monomialSubmodule (ZMod 2)`
(up to the associativity cast `n + (2 * k + 1) = (n + 2 * k) + 1`). -/
theorem sq_one_sq_two_mul (k n : ℕ) (x : monomialSubmodule (ZMod 2) n) :
    SteenrodSquares.sq (A := fun m ↦ monomialSubmodule (ZMod 2) m) 1 (n + 2 * k)
      (SteenrodSquares.sq (A := fun m ↦ monomialSubmodule (ZMod 2) m) (2 * k) n x) =
      (by omega : n + (2 * k + 1) = (n + 2 * k) + 1) ▸
        SteenrodSquares.sq (A := fun m ↦ monomialSubmodule (ZMod 2) m) (2 * k + 1) n x := by
  obtain ⟨c, rfl⟩ := (monomialLinearEquiv (ZMod 2) n).surjective x
  have hcast := eq_rec_monomialLinearEquiv (R := ZMod 2)
    (by omega : n + (2 * k + 1) = (n + 2 * k) + 1) ((n.choose (2 * k + 1) : ZMod 2) * c)
  rw [sq_monomialLinearEquiv, sq_monomialLinearEquiv, sq_monomialLinearEquiv, hcast, ← mul_assoc,
    choose_one_mul_choose_two_mul_zmod_two]

/-- The Adem relation `Sq¹_{n + (2k + 1)}(Sq²ᵏ⁺¹_n(x)) = 0` on `monomialSubmodule (ZMod 2)`. -/
theorem sq_one_sq_two_mul_add_one (k n : ℕ) (x : monomialSubmodule (ZMod 2) n) :
    SteenrodSquares.sq (A := fun m ↦ monomialSubmodule (ZMod 2) m) 1 (n + (2 * k + 1))
      (SteenrodSquares.sq (A := fun m ↦ monomialSubmodule (ZMod 2) m) (2 * k + 1) n x) = 0 := by
  obtain ⟨c, rfl⟩ := (monomialLinearEquiv (ZMod 2) n).surjective x
  have hmul : ((n + (2 * k + 1)).choose 1 : ZMod 2) * (n.choose (2 * k + 1) : ZMod 2) = 0 := by
    rw [← add_assoc]
    exact choose_one_mul_choose_two_mul_add_one_zmod_two k n
  rw [sq_monomialLinearEquiv, sq_monomialLinearEquiv, ← mul_assoc, hmul, zero_mul, map_zero]

end ModTwoSteenrodPolynomial

end Polynomial
