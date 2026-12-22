module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Graded Vector Spaces, Hilbert–Poincaré Polynomials, and Künneth Convolution

This module develops Cauchy–Künneth convolution on `ℕ`-indexed rank sequences together with the
linear-algebraic theory of finite-dimensional `ℕ`-graded vector spaces, bounded direct-sum
truncations, graded tensor products, Hilbert–Poincaré polynomials, and graded Euler
characteristics.

## Main declarations

* `TauCeti.kunnethConv`, `TauCeti.kunnethUnit`, `TauCeti.kunnethListConv`: Cauchy–Künneth
  convolution of degree-indexed rank sequences `b c : ℕ → ℕ`, unit rank sequence `δ₀`, and
  iterated convolution of a list of rank sequences.
* `TauCeti.kunnethConv_comm`, `TauCeti.kunnethConv_assoc`, `TauCeti.kunnethUnit_kunnethConv`,
  `TauCeti.kunnethConv_kunnethUnit`: commutative monoid laws of Cauchy–Künneth convolution.
* `TauCeti.kunnethConv_eq_zero_of_gt`, `TauCeti.finite_support_kunnethConv`: support additivity
  and preservation of finite support under Cauchy–Künneth convolution.
* `TauCeti.add_le_kunnethConv`, `TauCeti.add_lt_kunnethConv_add`: positive-degree
  superadditivity and strict cross-term positivity for connected (`b 0 = 1`, `c 0 = 1`) rank
  sequences.
* `TauCeti.directSumTruncLinearEquiv`, `TauCeti.finrank_directSum_of_gt_subsingleton`: explicit
  `K`-linear truncation isomorphism `(⨁ n : ℕ, V n) ≃ₗ[K] (∀ i : Fin (N + 1), V i)` when `V n` is
  subsingleton above degree `N`, together with the resulting finite-sum `finrank` formula.
* `TauCeti.HasFiniteGradedDim`, `TauCeti.hasFiniteGradedDim_iff_finite_directSum`: finite graded
  dimension predicate for `V : ℕ → Type*` over a division ring `K` and its equivalence with
  `Module.Finite K (⨁ n : ℕ, V n)`.
* `TauCeti.GradedTensor`, `TauCeti.gradedTensorCommLinearEquiv`, `TauCeti.finrank_gradedTensor`:
  degree-`n` component `⨁ p : Fin (n + 1), (V p.1 ⊗[K] W (n - p.1))` of the graded tensor
  product, its involutive symmetry `K`-linear isomorphism, and its Künneth `finrank` formula.
* `TauCeti.hilbertPoincarePoly`, `TauCeti.evenGradedDim`, `TauCeti.oddGradedDim`,
  `TauCeti.gradedEulerChar`: intrinsic Hilbert–Poincaré polynomial in `ℤ[X]`, even and odd
  graded dimensions, and graded Euler characteristic, together with parity decomposition,
  additivity on degreewise products, and multiplicativity on graded tensor products.
* `TauCeti.SingleDegreeSpace`, `TauCeti.hasFiniteGradedDim_singleDegreeSpace`,
  `TauCeti.not_hasFiniteGradedDim_const`: concrete positive and negative non-vacuity witnesses
  for `TauCeti.HasFiniteGradedDim`.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace TauCeti

/-! ### Cauchy–Künneth convolution of rank sequences -/

section KunnethConvolution
/-- The Cauchy–Künneth convolution `b ⋆ c` of two `ℕ` -indexed rank sequences `b, c : ℕ → ℕ` ,
defined in degree `n` by `∑ p ∈ Finset.range (n + 1), b p * c (n - p)`. -/
def kunnethConv (b c : ℕ → ℕ) (n : ℕ) : ℕ := ∑ p ∈ Finset.range (n + 1), b p * c (n - p)

/-- Definitional expansion of `TauCeti.kunnethConv`. -/
theorem kunnethConv_def (b c : ℕ → ℕ) (n : ℕ) :
    kunnethConv b c n = ∑ p ∈ Finset.range (n + 1), b p * c (n - p) := rfl

/-- Antidiagonal sum formulation of Cauchy–Künneth convolution:
`kunnethConv b c n = ∑ pq ∈ Finset.antidiagonal n, b pq.1 * c pq.2`. -/
theorem kunnethConv_eq_sum_antidiagonal (b c : ℕ → ℕ) (n : ℕ) :
    kunnethConv b c n = ∑ pq ∈ Finset.antidiagonal n, b pq.1 * c pq.2 :=
  (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦ b p * c q) n).symm

/-- In degree `0`, the Cauchy–Künneth convolution of `b` and `c` is `b 0 * c 0`. -/
@[simp, grind =]
theorem kunnethConv_zero (b c : ℕ → ℕ) : kunnethConv b c 0 = b 0 * c 0 := by simp [kunnethConv]

/-- Left absorption of the zero rank sequence under Cauchy–Künneth convolution. -/
@[simp, grind =] theorem zero_kunnethConv (b : ℕ → ℕ) : kunnethConv 0 b = 0 := by
  ext n; simp [kunnethConv]

/-- Right absorption of the zero rank sequence under Cauchy–Künneth convolution. -/
@[simp, grind =] theorem kunnethConv_zero_right (b : ℕ → ℕ) : kunnethConv b 0 = 0 := by
  ext n; simp [kunnethConv]

/-- The unit rank sequence `δ₀ : ℕ → ℕ` taking value `1` at degree `0` and `0` in positive
degrees. -/
def kunnethUnit : ℕ → ℕ := fun n ↦ if n = 0 then 1 else 0

/-- Definitional expansion of `TauCeti.kunnethUnit`. -/
theorem kunnethUnit_def (n : ℕ) : kunnethUnit n = if n = 0 then 1 else 0 := rfl

/-- At degree `0`, `kunnethUnit` evaluates to `1`. -/
@[simp, grind =] theorem kunnethUnit_zero : kunnethUnit 0 = 1 := rfl

/-- At every successor degree `n + 1`, `kunnethUnit` evaluates to `0`. -/
@[simp, grind =] theorem kunnethUnit_succ (n : ℕ) : kunnethUnit (n + 1) = 0 := rfl

/-- For every nonzero degree `n`, `kunnethUnit n = 0`. -/
theorem kunnethUnit_eq_zero_of_ne_zero {n : ℕ} (hn : n ≠ 0) : kunnethUnit n = 0 := by
  simp [kunnethUnit, hn]

/-- Left unit law for Cauchy–Künneth convolution: `kunnethConv kunnethUnit b = b`. -/
@[simp, grind =] theorem kunnethUnit_kunnethConv (b : ℕ → ℕ) : kunnethConv kunnethUnit b = b := by
  ext n
  rw [kunnethConv_def, Finset.sum_eq_single 0]
  · simp
  · intro p _ hp0; simp [kunnethUnit_eq_zero_of_ne_zero hp0]
  · simp

/-- Commutativity of Cauchy–Künneth convolution: `kunnethConv b c = kunnethConv c b`. -/
theorem kunnethConv_comm (b c : ℕ → ℕ) : kunnethConv b c = kunnethConv c b := by
  ext n
  rw [kunnethConv_eq_sum_antidiagonal, kunnethConv_eq_sum_antidiagonal,
    ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun pq _ ↦ mul_comm (b pq.2) (c pq.1)

/-- Right unit law for Cauchy–Künneth convolution: `kunnethConv b kunnethUnit = b`. -/
@[simp, grind =] theorem kunnethConv_kunnethUnit (b : ℕ → ℕ) : kunnethConv b kunnethUnit = b := by
  rw [kunnethConv_comm, kunnethUnit_kunnethConv]

/-- Associativity of Cauchy–Künneth convolution:
`kunnethConv (kunnethConv a b) c = kunnethConv a (kunnethConv b c)`. -/
theorem kunnethConv_assoc (a b c : ℕ → ℕ) :
    kunnethConv (kunnethConv a b) c = kunnethConv a (kunnethConv b c) := by
  ext n; simp only [kunnethConv_eq_sum_antidiagonal, Finset.sum_mul, Finset.mul_sum]
  simpa only [mul_assoc] using
    Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n (fun i j k ↦ a i * b j * c k)

/-- Iterated Cauchy–Künneth convolution of a finite list of rank sequences, with `[]` mapping to
`kunnethUnit`. -/
def kunnethListConv : List (ℕ → ℕ) → ℕ → ℕ
  | [] => kunnethUnit
  | b :: bs => kunnethConv b (kunnethListConv bs)

/-- `kunnethListConv` agrees with right-folding `kunnethConv` from `kunnethUnit`. -/
theorem kunnethListConv_def (bs : List (ℕ → ℕ)) :
    kunnethListConv bs = bs.foldr kunnethConv kunnethUnit := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [kunnethListConv, ih]

/-- Iterated convolution of the empty list is `kunnethUnit`. -/
@[simp, grind =] theorem kunnethListConv_nil : kunnethListConv [] = kunnethUnit := rfl

/-- Iterated convolution of `b :: bs` convolves `b` with `kunnethListConv bs`. -/
@[simp, grind =] theorem kunnethListConv_cons (b : ℕ → ℕ) (bs : List (ℕ → ℕ)) :
    kunnethListConv (b :: bs) = kunnethConv b (kunnethListConv bs) := rfl

/-- Iterated convolution of a singleton list `[b]` equals `b`. -/
theorem kunnethListConv_singleton (b : ℕ → ℕ) : kunnethListConv [b] = b := by simp

/-- Iterated convolution turns list concatenation into `kunnethConv`. -/
@[simp, grind =] theorem kunnethListConv_append (as bs : List (ℕ → ℕ)) :
    kunnethListConv (as ++ bs) = kunnethConv (kunnethListConv as) (kunnethListConv bs) := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, kunnethConv_assoc]

/-- Evaluating `kunnethListConv bs` at degree `0` gives the product of the degree-`0` values. -/
theorem kunnethListConv_zero (bs : List (ℕ → ℕ)) :
    kunnethListConv bs 0 = (bs.map fun b ↦ b 0).prod := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [ih]

/-- If every sequence in `bs` has connected normalization `b 0 = 1` , then
`kunnethListConv bs 0 = 1`. -/
theorem kunnethListConv_zero_eq_one {bs : List (ℕ → ℕ)} (hbs : ∀ b ∈ bs, b 0 = 1) :
    kunnethListConv bs 0 = 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [kunnethListConv_cons, kunnethConv_zero, hbs b List.mem_cons_self,
      ih (fun c hc ↦ hbs c (List.mem_cons_of_mem b hc)), one_mul]

/-- Support additivity of Cauchy–Künneth convolution: if `b` vanishes above `M` and `c` vanishes
above `N` , then `kunnethConv b c` vanishes above `M + N`. -/
theorem kunnethConv_eq_zero_of_gt {b c : ℕ → ℕ} {M N : ℕ}
    (hb : ∀ i > M, b i = 0) (hc : ∀ j > N, c j = 0) {n : ℕ} (hn : n > M + N) :
    kunnethConv b c n = 0 := by
  rw [kunnethConv_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  by_cases hpM : p > M
  · simp [hb p hpM]
  · have hnp : n - p > N := by omega
    simp [hc (n - p) hnp]

/-- Cauchy–Künneth convolution preserves finiteness of `Function.support`. -/
theorem finite_support_kunnethConv {b c : ℕ → ℕ}
    (hb : (Function.support b).Finite) (hc : (Function.support c).Finite) :
    (Function.support (kunnethConv b c)).Finite := by
  let M := hb.toFinset.sup id; let N := hc.toFinset.sup id
  refine (Finset.range (M + N + 1)).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle
  have hbM : ∀ i > M, b i = 0 := by
    intro i hi; by_contra hbi
    have hi_le : i ≤ M := Finset.le_sup (f := id) (hb.mem_toFinset.mpr hbi); omega
  have hcN : ∀ j > N, c j = 0 := by
    intro j hj; by_contra hcj
    have hj_le : j ≤ N := Finset.le_sup (f := id) (hc.mem_toFinset.mpr hcj); omega
  exact hn (kunnethConv_eq_zero_of_gt hbM hcN (by omega))

/-- Connected normalization in degree `0` : if `b 0 = 1` and `c 0 = 1` , then
`kunnethConv b c 0 = 1`. -/
theorem kunnethConv_zero_eq_one {b c : ℕ → ℕ} (hb0 : b 0 = 1) (hc0 : c 0 = 1) :
    kunnethConv b c 0 = 1 := by simp [hb0, hc0]

/-- Positive-degree superadditivity for connected rank sequences: if `b 0 = 1` and `c 0 = 1` ,
then `b n + c n ≤ kunnethConv b c n` for every `n ≥ 1`. -/
theorem add_le_kunnethConv {b c : ℕ → ℕ} (hb0 : b 0 = 1) (hc0 : c 0 = 1) {n : ℕ}
    (hn : 1 ≤ n) : b n + c n ≤ kunnethConv b c n := by
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; omega
  have h0n : (0 : ℕ) ≠ n := by omega
  calc
    b n + c n = b 0 * c (n - 0) + b n * c (n - n) := by simp [hb0, hc0, add_comm]
    _ = ∑ p ∈ ({0, n} : Finset ℕ), b p * c (n - p) :=
      (Finset.sum_pair (f := fun p ↦ b p * c (n - p)) h0n).symm
    _ ≤ kunnethConv b c n := by
      rw [kunnethConv_def]
      exact Finset.sum_le_sum_of_subset hsub

/-- Strict positive-degree superadditivity for connected rank sequences: if `b 0 = 1` ,
`c 0 = 1` , `1 ≤ p` , `1 ≤ q` , `0 < b p` , and `0 < c q` , then
`b (p + q) + c (p + q) < kunnethConv b c (p + q)`. -/
theorem add_lt_kunnethConv_add {b c : ℕ → ℕ} (hb0 : b 0 = 1) (hc0 : c 0 = 1) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hbp : 0 < b p) (hcq : 0 < c q) :
    b (p + q) + c (p + q) < kunnethConv b c (p + q) := by
  let s : Finset ℕ := insert 0 (insert p {p + q})
  have hs_sub : s ⊆ Finset.range (p + q + 1) := by
    intro k hk; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; omega
  have h0_notMem : (0 : ℕ) ∉ (insert p {p + q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hp_notMem : p ∉ ({p + q} : Finset ℕ) := by
    rw [Finset.mem_singleton]; omega
  have hsum : ∑ k ∈ s, b k * c (p + q - k) = c (p + q) + (b p * c q + b (p + q)) := by
    simp only [s, Finset.sum_insert h0_notMem, Finset.sum_insert hp_notMem, Finset.sum_singleton]
    simp [hb0, hc0]
  have hle : ∑ k ∈ s, b k * c (p + q - k) ≤ kunnethConv b c (p + q) := by
    rw [kunnethConv_def]
    exact Finset.sum_le_sum_of_subset hs_sub
  have hpos : 0 < b p * c q := Nat.mul_pos hbp hcq; omega
end KunnethConvolution

/-! ### Bounded truncation of `ℕ`-graded modules and finite graded dimension -/

section BoundedTruncationSemiring
variable (K : Type*) [Semiring K] (V : ℕ → Type*) [∀ n, AddCommMonoid (V n)] [∀ n, Module K (V n)]

/-- When an `ℕ` -indexed family of `K` -modules `V` is subsingleton above degree `N` ,
restricting coordinates to `0 ≤ i ≤ N` gives a `K` -linear isomorphism
`(⨁ n : ℕ, V n) ≃ₗ[K] (∀ i : Fin (N + 1), V i)`. -/
def directSumTruncLinearEquiv {N : ℕ} (hN : ∀ n > N, Subsingleton (V n)) :
    (⨁ n : ℕ, V n) ≃ₗ[K] (∀ i : Fin (N + 1), V i) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i : Fin (N + 1) ↦ DirectSum.component K ℕ V i.val)
    (∑ i : Fin (N + 1), (DirectSum.lof K ℕ V i.val).comp (LinearMap.proj i))
    (LinearMap.ext fun f ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, map_sum, LinearMap.id_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hval : i.val ≠ j.val := Fin.val_ne_of_ne hij
        simp [DirectSum.component.of, hval]
      · simp)
    (DirectSum.linearMap_ext K fun m ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
        LinearMap.pi_apply, LinearMap.proj_apply]
      by_cases hm : m < N + 1
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro i _ him
          have hval : m ≠ i.val := fun h ↦ him (Fin.ext h.symm)
          simp [DirectSum.component.of, hval]
        · simp
      · have := hN m (by omega); simp [Subsingleton.elim v 0])

/-- The underlying `K`-linear map of `directSumTruncLinearEquiv K V hN` projects onto degrees
`0, ..., N`. -/
theorem directSumTruncLinearEquiv_def {N : ℕ} (hN : ∀ n > N, Subsingleton (V n)) :
    (directSumTruncLinearEquiv K V hN).toLinearMap =
      LinearMap.pi fun i : Fin (N + 1) ↦ DirectSum.component K ℕ V i.val := rfl

/-- Coordinatewise evaluation of `directSumTruncLinearEquiv K V hN` extracts degree `i.1`. -/
@[simp, grind =] theorem directSumTruncLinearEquiv_apply {N : ℕ} (hN : ∀ n > N, Subsingleton (V n))
    (x : ⨁ n : ℕ, V n) (i : Fin (N + 1)) :
    directSumTruncLinearEquiv K V hN x i = x i.val := rfl

/-- Explicit finite-sum formula for `(directSumTruncLinearEquiv K V hN).symm`. -/
theorem directSumTruncLinearEquiv_symm_eq_sum {N : ℕ} (hN : ∀ n > N, Subsingleton (V n))
    (f : ∀ i : Fin (N + 1), V i) :
    (directSumTruncLinearEquiv K V hN).symm f =
      ∑ i : Fin (N + 1), DirectSum.lof K ℕ V i.val (f i) := by
  change (∑ i : Fin (N + 1), (DirectSum.lof K ℕ V i.val).comp (LinearMap.proj i)) f = _; simp

/-- For `m < N + 1`, evaluating `(directSumTruncLinearEquiv K V hN).symm f` at `m` yields
`f ⟨m, hm⟩`. -/
@[simp, grind =]
theorem directSumTruncLinearEquiv_symm_apply_lt {N : ℕ} (hN : ∀ n > N, Subsingleton (V n))
    (f : ∀ i : Fin (N + 1), V i) {m : ℕ} (hm : m < N + 1) :
    (directSumTruncLinearEquiv K V hN).symm f m = f ⟨m, hm⟩ := by
  simpa using congrFun ((directSumTruncLinearEquiv K V hN).apply_symm_apply f) ⟨m, hm⟩

/-- Evaluating `(directSumTruncLinearEquiv K V hN).symm f` at `i.1` recovers `f i`. -/
theorem directSumTruncLinearEquiv_symm_apply_coe {N : ℕ} (hN : ∀ n > N, Subsingleton (V n))
    (f : ∀ i : Fin (N + 1), V i) (i : Fin (N + 1)) :
    (directSumTruncLinearEquiv K V hN).symm f i.val = f i :=
  directSumTruncLinearEquiv_symm_apply_lt K V hN f i.isLt

/-- For `m > N`, `(directSumTruncLinearEquiv K V hN).symm f` vanishes at degree `m`. -/
@[simp, grind =]
theorem directSumTruncLinearEquiv_symm_apply_of_gt {N : ℕ} (hN : ∀ n > N, Subsingleton (V n))
    (f : ∀ i : Fin (N + 1), V i) {m : ℕ} (hm : m > N) :
    (directSumTruncLinearEquiv K V hN).symm f m = 0 := by
  have := hN m hm
  exact Subsingleton.elim _ 0
end BoundedTruncationSemiring

section BoundedTruncationDivisionRing
/-- For a degreewise finite-dimensional `ℕ`-graded vector space `V` over a division ring `K`
vanishing above degree `N`, the dimension of `⨁ n : ℕ, V n` is
`∑ i ∈ Finset.range (N + 1), Module.finrank K (V i)`. -/
theorem finrank_directSum_of_gt_subsingleton (K : Type*) [DivisionRing K] (V : ℕ → Type*)
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)] [∀ n, Module.Finite K (V n)]
    {N : ℕ} (hN : ∀ n > N, Subsingleton (V n)) :
    Module.finrank K (⨁ n : ℕ, V n) =
      ∑ i ∈ Finset.range (N + 1), Module.finrank K (V i) := by
  rw [(directSumTruncLinearEquiv K V hN).finrank_eq, Module.finrank_pi_fintype,
    Fin.sum_univ_eq_sum_range (fun i ↦ Module.finrank K (V i)) (N + 1)]
end BoundedTruncationDivisionRing

section FiniteGradedDim
/-- An `ℕ`-graded vector space `V` over a division ring `K` has *finite graded dimension* if
every homogeneous piece `V n` is finite-dimensional over `K` and only finitely many degrees
`n : ℕ` have nonzero `K`-dimension. -/
def HasFiniteGradedDim (K : Type*) [DivisionRing K] (V : ℕ → Type*)
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)] : Prop :=
  (∀ n, Module.Finite K (V n)) ∧ (Function.support fun n ↦ Module.finrank K (V n)).Finite

/-- Definitional characterization of `TauCeti.HasFiniteGradedDim`. -/
theorem hasFiniteGradedDim_def (K : Type*) [DivisionRing K] (V : ℕ → Type*)
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)] :
    HasFiniteGradedDim K V ↔
      (∀ n, Module.Finite K (V n)) ∧
        (Function.support fun n ↦ Module.finrank K (V n)).Finite := Iff.rfl

variable {K : Type*} [DivisionRing K] {V : ℕ → Type*}
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]

/-- Every homogeneous piece of a space with finite graded dimension is finite-dimensional. -/
theorem HasFiniteGradedDim.finite (hV : HasFiniteGradedDim K V) (n : ℕ) :
    Module.Finite K (V n) := hV.1 n

/-- The support of `n ↦ Module.finrank K (V n)` is finite under `HasFiniteGradedDim K V`. -/
theorem HasFiniteGradedDim.finite_support_finrank (hV : HasFiniteGradedDim K V) :
    (Function.support fun n ↦ Module.finrank K (V n)).Finite := hV.2

/-- Every `V` with `HasFiniteGradedDim K V` vanishes (is subsingleton) above some truncation
bound `N : ℕ`. -/
theorem HasFiniteGradedDim.exists_bound (hV : HasFiniteGradedDim K V) :
    ∃ N : ℕ, ∀ n > N, Subsingleton (V n) := by
  refine ⟨hV.2.toFinset.sup id, fun n hn ↦ ?_⟩
  have := hV.1 n
  rw [← Module.finrank_zero_iff (R := K) (M := V n)]
  by_contra hne
  have hle : n ≤ hV.2.toFinset.sup id := Finset.le_sup (f := id) (hV.2.mem_toFinset.mpr hne); omega

/-- A degreewise finite-dimensional `ℕ` -graded vector space that is subsingleton above degree
`N` has finite graded dimension. -/
theorem HasFiniteGradedDim.of_gt_subsingleton [∀ n, Module.Finite K (V n)]
    {N : ℕ} (hN : ∀ n > N, Subsingleton (V n)) :
    HasFiniteGradedDim K V := by
  refine ⟨inferInstance, (Finset.range (N + 1)).finite_toSet.subset fun n hn ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle
  have := hN n (by omega)
  exact hn (Module.finrank_zero_of_subsingleton (R := K) (M := V n))

/-- Degreewise `K` -linear equivalences preserve `HasFiniteGradedDim`. -/
theorem HasFiniteGradedDim.congr {W : ℕ → Type*}
    [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)] (e : ∀ n, V n ≃ₗ[K] W n) :
    HasFiniteGradedDim K V ↔ HasFiniteGradedDim K W := by
  have hfun : (fun n ↦ Module.finrank K (V n)) = fun n ↦ Module.finrank K (W n) :=
    funext fun n ↦ (e n).finrank_eq
  constructor
  · intro h
    refine ⟨fun n ↦ ?_, hfun ▸ h.2⟩
    have := h.1 n
    exact Module.Finite.equiv (e n)
  · intro h
    refine ⟨fun n ↦ ?_, hfun.symm ▸ h.2⟩
    have := h.1 n
    exact Module.Finite.equiv (e n).symm
end FiniteGradedDim

section FiniteGradedDimDirectSum
/-- An `ℕ` -graded vector space `V` over a division ring `K` has finite graded dimension if and
only if the external direct sum `⨁ n : ℕ, V n` is finite-dimensional over `K`. -/
theorem hasFiniteGradedDim_iff_finite_directSum (K : Type*) [DivisionRing K] (V : ℕ → Type*)
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)] :
    HasFiniteGradedDim K V ↔ Module.Finite K (⨁ n : ℕ, V n) := by
  constructor
  · intro hV
    obtain ⟨N, hN⟩ := hV.exists_bound
    have := hV.1
    exact Module.Finite.equiv (directSumTruncLinearEquiv K V hN).symm
  · intro hsum
    have hcomp : ∀ n, Function.Surjective (DirectSum.component K ℕ V n) := fun n v ↦
      ⟨DirectSum.lof K ℕ V n v, DirectSum.component.lof_self K n v⟩
    have hfin : ∀ n, Module.Finite K (V n) := fun n ↦
      Module.Finite.of_surjective (DirectSum.component K ℕ V n) (hcomp n)
    classical
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := K) (M := ⨁ n : ℕ, V n)
    let U : Finset ℕ := S.biUnion DFinsupp.support
    refine ⟨hfin, U.finite_toSet.subset fun n hn ↦ ?_⟩
    rw [Finset.mem_coe]; by_contra hnU
    have hsub : Subsingleton (V n) := by
      refine Subsingleton.intro fun a b ↦ ?_
      have hzero : ∀ v : V n, v = 0 := by
        intro v
        have hker : (⊤ : Submodule K (⨁ m : ℕ, V m)) ≤
            LinearMap.ker (DirectSum.component K ℕ V n) := by
          rw [← hS, Submodule.span_le]
          intro g hg
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          change g n = 0
          by_contra hgn
          exact hnU (Finset.mem_biUnion.mpr ⟨g, hg, DFinsupp.mem_support_toFun g n |>.mpr hgn⟩)
        have hv : DirectSum.lof K ℕ V n v ∈ LinearMap.ker (DirectSum.component K ℕ V n) :=
          hker Submodule.mem_top
        simpa [LinearMap.mem_ker] using hv
      rw [hzero a, hzero b]
    exact hn (Module.finrank_zero_of_subsingleton (R := K) (M := V n))
end FiniteGradedDimDirectSum

section FiniteGradedDimProd
variable {K : Type*} [DivisionRing K] {V W : ℕ → Type*}
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]

/-- The degreewise direct sum `fun n ↦ V n × W n` has finite graded dimension whenever both `V`
and `W` do. -/
theorem HasFiniteGradedDim.prod (hV : HasFiniteGradedDim K V) (hW : HasFiniteGradedDim K W) :
    HasFiniteGradedDim K (fun n ↦ V n × W n) := by
  obtain ⟨M, hM⟩ := hV.exists_bound; obtain ⟨N, hN⟩ := hW.exists_bound
  have : ∀ n, Module.Finite K (V n × W n) := fun n ↦ by
    have := hV.1 n; have := hW.1 n; infer_instance
  refine HasFiniteGradedDim.of_gt_subsingleton (N := max M N) fun n hn ↦ ?_
  have := hM n (by omega); have := hN n (by omega); infer_instance

private theorem hasFiniteGradedDim_of_prod_left
    (h : HasFiniteGradedDim K (fun n ↦ V n × W n)) : HasFiniteGradedDim K V := by
  have hfinV : ∀ n, Module.Finite K (V n) := fun n ↦ by
    have := h.1 n
    exact Module.Finite.of_surjective (LinearMap.fst K (V n) (W n)) Prod.fst_surjective
  refine ⟨hfinV, h.2.subset fun n hn ↦ ?_⟩
  have := h.1 n; have := hfinV n
  have hfinW : Module.Finite K (W n) :=
    Module.Finite.of_surjective (LinearMap.snd K (V n) (W n)) Prod.snd_surjective
  rw [Function.mem_support, Module.finrank_prod]
  rw [Function.mem_support] at hn; omega

/-- Characterization of `HasFiniteGradedDim` on a degreewise product `fun n ↦ V n × W n`. -/
@[simp] theorem hasFiniteGradedDim_prod_iff : HasFiniteGradedDim K (fun n ↦ V n × W n) ↔
      HasFiniteGradedDim K V ∧ HasFiniteGradedDim K W :=
  ⟨fun h ↦ ⟨hasFiniteGradedDim_of_prod_left h,
    hasFiniteGradedDim_of_prod_left ((HasFiniteGradedDim.congr fun n ↦
      LinearEquiv.prodComm K (V n) (W n)).mp h)⟩,
   fun ⟨hV, hW⟩ ↦ hV.prod hW⟩
end FiniteGradedDimProd

/-! ### Graded tensor product, symmetry isomorphism, and Künneth dimension formula -/

section GradedTensorCommRing
/-- `K` -linear equivalence `V a ≃ₗ[K] V b` induced by an equality of degrees `h : a = b`. -/
def degreeCastLinearEquiv (K : Type*) [Semiring K] (V : ℕ → Type*)
    [∀ m, AddCommMonoid (V m)] [∀ m, Module K (V m)] {a b : ℕ} (h : a = b) :
    V a ≃ₗ[K] V b := Eq.rec (motive := fun m _ ↦ V a ≃ₗ[K] V m) (LinearEquiv.refl K (V a)) h

/-- Evaluation of `degreeCastLinearEquiv K V h` agrees with `cast (congrArg V h)`. -/
@[simp, grind =] theorem degreeCastLinearEquiv_apply (K : Type*) [Semiring K] (V : ℕ → Type*)
    [∀ m, AddCommMonoid (V m)] [∀ m, Module K (V m)] {a b : ℕ} (h : a = b) (v : V a) :
    degreeCastLinearEquiv K V h v = cast (congrArg V h) v := by
  cases h; rfl

private theorem dcongr3 {α : Type*} {β : α → Type*} {γ : α → Type*} {δ : Type*}
    (F : ∀ a, β a → γ a → δ) {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : β a₁} {b₂ : β a₂} (hb : b₁ ≍ b₂)
    {c₁ : γ a₁} {c₂ : γ a₂} (hc : c₁ ≍ c₂) :
    F a₁ b₁ c₁ = F a₂ b₂ c₂ := by
  subst ha; cases hb
  cases hc; rfl

variable (K : Type*) [CommRing K] (V W : ℕ → Type*)
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]

/-- Degree-`n` component `⨁ p : Fin (n + 1), (V p.1 ⊗[K] W (n - p.1))` of the graded tensor
product of two `ℕ`-graded `K`-modules `V` and `W`. -/
def GradedTensor (n : ℕ) : Type _ := ⨁ p : Fin (n + 1), (V p.val ⊗[K] W (n - p.val))

/-- Definitional expansion of `TauCeti.GradedTensor`. -/
theorem gradedTensor_def (n : ℕ) :
    GradedTensor K V W n = ⨁ p : Fin (n + 1), (V p.val ⊗[K] W (n - p.val)) := rfl

/-- Additive abelian group structure on `GradedTensor K V W n`. -/
instance instAddCommGroupGradedTensor (n : ℕ) : AddCommGroup (GradedTensor K V W n) :=
  inferInstanceAs (AddCommGroup (⨁ p : Fin (n + 1), (V p.val ⊗[K] W (n - p.val))))

/-- `K`-module structure on `GradedTensor K V W n`. -/
instance instModuleGradedTensor (n : ℕ) : Module K (GradedTensor K V W n) :=
  inferInstanceAs (Module K (⨁ p : Fin (n + 1), (V p.val ⊗[K] W (n - p.val))))

/-- If `V` and `W` are degreewise finitely generated `K`-modules, then every graded tensor
piece `GradedTensor K V W n` is a finitely generated `K`-module. -/
instance instModuleFiniteGradedTensor
    [∀ p, Module.Finite K (V p)] [∀ q, Module.Finite K (W q)] (n : ℕ) :
    Module.Finite K (GradedTensor K V W n) :=
  inferInstanceAs (Module.Finite K (⨁ p : Fin (n + 1), (V p.val ⊗[K] W (n - p.val))))

/-- Explicit theorem form of degreewise `Module.Finite` preservation for `GradedTensor`. -/
theorem moduleFinite_gradedTensor
    (hV : ∀ p, Module.Finite K (V p)) (hW : ∀ q, Module.Finite K (W q)) (n : ℕ) :
    Module.Finite K (GradedTensor K V W n) := instModuleFiniteGradedTensor K V W n

/-- Canonical `K`-linear inclusion of the `p`-th summand `V p.1 ⊗[K] W (n - p.1)` into
`GradedTensor K V W n`. -/
def gradedTensorLof (n : ℕ) (p : Fin (n + 1)) :
    (V p.val ⊗[K] W (n - p.val)) →ₗ[K] GradedTensor K V W n :=
  DirectSum.lof K (Fin (n + 1)) (fun i : Fin (n + 1) ↦ V i.val ⊗[K] W (n - i.val)) p

/-- Definitional expansion of `TauCeti.gradedTensorLof`. -/
theorem gradedTensorLof_def (n : ℕ) (p : Fin (n + 1)) : gradedTensorLof K V W n p =
      DirectSum.lof K (Fin (n + 1)) (fun i : Fin (n + 1) ↦ V i.val ⊗[K] W (n - i.val)) p := rfl

/-- Underlying `K`-linear swap map on graded tensor product summands, reindexing `p ↦ n - p`
and swapping tensor factors via `TensorProduct.comm`. -/
def gradedTensorCommMap (n : ℕ) : (⨁ p : Fin (n + 1), (V p.val ⊗[K] W (n - p.val))) →ₗ[K]
      (⨁ q : Fin (n + 1), (W q.val ⊗[K] V (n - q.val))) :=
  DirectSum.toModule K (Fin (n + 1)) (⨁ q : Fin (n + 1), (W q.val ⊗[K] V (n - q.val))) fun p ↦
    (DirectSum.lof K (Fin (n + 1)) (fun q : Fin (n + 1) ↦ W q.val ⊗[K] V (n - q.val))
      ⟨n - p.val, by omega⟩).comp
      ((TensorProduct.comm K (V p.val) (W (n - p.val))).trans
        (TensorProduct.congr (LinearEquiv.refl K (W (n - p.val)))
          (degreeCastLinearEquiv K V (Nat.sub_sub_self
            (Nat.lt_succ_iff.mp p.isLt)).symm))).toLinearMap

private theorem gradedTensorCommMap_lof_tmul (n : ℕ) (p : Fin (n + 1))
    (v : V p.val) (w : W (n - p.val)) :
    gradedTensorCommMap K V W n
        (DirectSum.lof K (Fin (n + 1)) (fun i : Fin (n + 1) ↦ V i.val ⊗[K] W (n - i.val)) p
          (v ⊗ₜ[K] w)) =
      DirectSum.lof K (Fin (n + 1)) (fun j : Fin (n + 1) ↦ W j.val ⊗[K] V (n - j.val))
        ⟨n - p.val, by omega⟩
        (w ⊗ₜ[K] cast (congrArg V (Nat.sub_sub_self (Nat.lt_succ_iff.mp p.isLt)).symm) v) := by
  simp [gradedTensorCommMap]

private theorem gradedTensorCommMap_comp (n : ℕ) :
    (gradedTensorCommMap K W V n).comp (gradedTensorCommMap K V W n) = LinearMap.id := by
  refine DirectSum.linearMap_ext K fun p ↦ TensorProduct.ext' fun v w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, gradedTensorCommMap_lof_tmul]
  exact dcongr3
    (fun q (v' : V q.val) (w' : W (n - q.val)) ↦
      DirectSum.lof K (Fin (n + 1)) (fun i : Fin (n + 1) ↦ V i.val ⊗[K] W (n - i.val)) q
        (v' ⊗ₜ[K] w'))
    (Fin.ext (Nat.sub_sub_self (Nat.lt_succ_iff.mp p.isLt)))
    (cast_heq _ v) (cast_heq _ w)

/-- Symmetry `K`-linear isomorphism `GradedTensor K V W n ≃ₗ[K] GradedTensor K W V n` swapping
tensor factors and reindexing `p ↦ n - p`. -/
def gradedTensorCommLinearEquiv (n : ℕ) : GradedTensor K V W n ≃ₗ[K] GradedTensor K W V n :=
  LinearEquiv.ofLinearMap (gradedTensorCommMap K V W n) (gradedTensorCommMap K W V n)
    (by exact gradedTensorCommMap_comp K W V n)
    (by exact gradedTensorCommMap_comp K V W n)

/-- The underlying `K`-linear map of `gradedTensorCommLinearEquiv K V W n` is
`gradedTensorCommMap K V W n`. -/
theorem gradedTensorCommLinearEquiv_def (n : ℕ) :
    (gradedTensorCommLinearEquiv K V W n).toLinearMap = gradedTensorCommMap K V W n := rfl

/-- Action of `gradedTensorCommLinearEquiv K V W n` on a `DirectSum.lof` pure tensor. -/
@[simp, grind =] theorem gradedTensorCommLinearEquiv_lof_tmul (n : ℕ) (p : Fin (n + 1))
    (v : V p.val) (w : W (n - p.val)) :
    gradedTensorCommLinearEquiv K V W n
        (DirectSum.lof K (Fin (n + 1)) (fun i : Fin (n + 1) ↦ V i.val ⊗[K] W (n - i.val)) p
          (v ⊗ₜ[K] w)) =
      DirectSum.lof K (Fin (n + 1)) (fun j : Fin (n + 1) ↦ W j.val ⊗[K] V (n - j.val))
        ⟨n - p.val, by omega⟩
        (w ⊗ₜ[K] cast (congrArg V (Nat.sub_sub_self (Nat.lt_succ_iff.mp p.isLt)).symm) v) :=
  gradedTensorCommMap_lof_tmul K V W n p v w

/-- Action of `gradedTensorCommLinearEquiv K V W n` on a `gradedTensorLof` pure tensor. -/
@[simp, grind =] theorem gradedTensorCommLinearEquiv_gradedTensorLof_tmul (n : ℕ) (p : Fin (n + 1))
    (v : V p.val) (w : W (n - p.val)) :
    gradedTensorCommLinearEquiv K V W n (gradedTensorLof K V W n p (v ⊗ₜ[K] w)) =
      gradedTensorLof K W V n ⟨n - p.val, by omega⟩
        (w ⊗ₜ[K] cast (congrArg V (Nat.sub_sub_self (Nat.lt_succ_iff.mp p.isLt)).symm) v) :=
  gradedTensorCommMap_lof_tmul K V W n p v w

/-- The inverse of `gradedTensorCommLinearEquiv K V W n` is `gradedTensorCommLinearEquiv K W V n`.
-/
@[simp, grind =] theorem gradedTensorCommLinearEquiv_symm (n : ℕ) :
    (gradedTensorCommLinearEquiv K V W n).symm = gradedTensorCommLinearEquiv K W V n := rfl

/-- `gradedTensorCommLinearEquiv` is involutive upon swapping `V` and `W`. -/
@[simp, grind =]
theorem gradedTensorCommLinearEquiv_apply_apply (n : ℕ) (x : GradedTensor K V W n) :
    gradedTensorCommLinearEquiv K W V n (gradedTensorCommLinearEquiv K V W n x) = x :=
  (gradedTensorCommLinearEquiv K V W n).symm_apply_apply x
end GradedTensorCommRing

section GradedTensorField
variable (K : Type*) [Field K] (V W : ℕ → Type*)
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]

/-- Künneth dimension formula for graded tensor products: over a field `K` , for degreewise
finite-dimensional `ℕ` -graded vector spaces `V` and `W` , the dimension of
`GradedTensor K V W n` is the Cauchy–Künneth convolution of their degreewise dimensions at `n`. -/
@[simp] theorem finrank_gradedTensor
    [∀ p, Module.Finite K (V p)] [∀ q, Module.Finite K (W q)] (n : ℕ) :
    Module.finrank K (GradedTensor K V W n) =
      kunnethConv (fun p ↦ Module.finrank K (V p)) (fun q ↦ Module.finrank K (W q)) n := by
  change Module.finrank K (⨁ p : Fin (n + 1), (V p.val ⊗[K] W (n - p.val))) = _
  rw [Module.finrank_directSum, kunnethConv_def,
    ← Fin.sum_univ_eq_sum_range (fun p ↦ Module.finrank K (V p) * Module.finrank K (W (n - p)))
      (n + 1)]
  exact Finset.sum_congr rfl fun p _ ↦ Module.finrank_tensorProduct
end GradedTensorField

section GradedTensorFiniteDim
/-- Over a field `K` , the graded tensor product of two `ℕ` -graded vector spaces of finite
graded dimension also has finite graded dimension. -/
theorem HasFiniteGradedDim.gradedTensor {K : Type*} [Field K] {V W : ℕ → Type*}
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]
    (hV : HasFiniteGradedDim K V) (hW : HasFiniteGradedDim K W) :
    HasFiniteGradedDim K (GradedTensor K V W) := by
  have := hV.1; have := hW.1
  refine ⟨fun n ↦ inferInstance, ?_⟩
  have hfun : (fun n ↦ Module.finrank K (GradedTensor K V W n)) =
      kunnethConv (fun p ↦ Module.finrank K (V p)) (fun q ↦ Module.finrank K (W q)) :=
    funext (finrank_gradedTensor K V W)
  rw [hfun]
  exact finite_support_kunnethConv hV.2 hW.2
end GradedTensorFiniteDim

/-! ### Intrinsic Hilbert–Poincaré polynomial and graded Euler characteristic -/

section HilbertPoincareDefs
variable (K : Type*) [DivisionRing K] (V : ℕ → Type*)
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]

/-- The Hilbert–Poincaré polynomial `P_V(t) = ∑ᶠ n : ℕ, (dim_K V_n) t^n ∈ ℤ[t]` of an `ℕ`
-graded vector space `V` over a division ring `K`. -/
noncomputable def hilbertPoincarePoly : Polynomial ℤ :=
  ∑ᶠ n : ℕ, Polynomial.monomial n (Module.finrank K (V n) : ℤ)

/-- Definitional expansion of `TauCeti.hilbertPoincarePoly`. -/
theorem hilbertPoincarePoly_def : hilbertPoincarePoly K V =
      ∑ᶠ n : ℕ, Polynomial.monomial n (Module.finrank K (V n) : ℤ) := rfl

/-- Total dimension of the even-degree pieces of an `ℕ`-graded vector space `V` over `K`. -/
noncomputable def evenGradedDim : ℕ := ∑ᶠ n : ℕ, if Even n then Module.finrank K (V n) else 0

/-- Definitional expansion of `TauCeti.evenGradedDim`. -/
theorem evenGradedDim_def :
    evenGradedDim K V = ∑ᶠ n : ℕ, if Even n then Module.finrank K (V n) else 0 := rfl

/-- Total dimension of the odd-degree pieces of an `ℕ`-graded vector space `V` over `K`. -/
noncomputable def oddGradedDim : ℕ := ∑ᶠ n : ℕ, if Odd n then Module.finrank K (V n) else 0

/-- Definitional expansion of `TauCeti.oddGradedDim`. -/
theorem oddGradedDim_def :
    oddGradedDim K V = ∑ᶠ n : ℕ, if Odd n then Module.finrank K (V n) else 0 := rfl

/-- Graded Euler characteristic `χ(V) = P_V(-1) ∈ ℤ` of an `ℕ`-graded vector space `V` over
`K`. -/
noncomputable def gradedEulerChar : ℤ := (hilbertPoincarePoly K V).eval (-1)

/-- Definitional expansion of `TauCeti.gradedEulerChar`. -/
theorem gradedEulerChar_def : gradedEulerChar K V = (hilbertPoincarePoly K V).eval (-1) := rfl
end HilbertPoincareDefs

section HilbertPoincareDivisionRing
variable {K : Type*} [DivisionRing K] {V : ℕ → Type*}
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]

private theorem support_monomial_finrank_subset :
    (Function.support fun n : ℕ ↦ Polynomial.monomial n (Module.finrank K (V n) : ℤ)) ⊆
      Function.support fun n : ℕ ↦ Module.finrank K (V n) := by
  intro n hn hzero
  exact hn (by simp [hzero])

/-- When `V` has finite graded dimension over `K` , the degree-`n` coefficient of
`hilbertPoincarePoly K V` is `(Module.finrank K (V n) : ℤ)`. -/
@[simp, grind =] theorem coeff_hilbertPoincarePoly (hV : HasFiniteGradedDim K V) (n : ℕ) :
    (hilbertPoincarePoly K V).coeff n = (Module.finrank K (V n) : ℤ) := by
  rw [hilbertPoincarePoly_def,
    finsum_eq_sum_of_support_subset _
      (support_monomial_finrank_subset.trans hV.2.coe_toFinset.symm.subset),
    Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ hV.2.toFinset
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      exact Polynomial.coeff_monomial_of_ne (Module.finrank K (V m) : ℤ) hmn.symm
    · intro hn'
      exact absurd hn hn'
  · have hzero : Module.finrank K (V n) = 0 := by
      by_contra hne
      exact hn (hV.2.mem_toFinset.mpr hne)
    rw [hzero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
    exact Polynomial.coeff_monomial_of_ne (Module.finrank K (V m) : ℤ) hmn.symm

/-- Finite-range sum representation of `hilbertPoincarePoly K V` whenever
`Module.finrank K (V n)` vanishes for all `n > N`. -/
theorem hilbertPoincarePoly_eq_sum_range {N : ℕ}
    (hN : ∀ n > N, Module.finrank K (V n) = 0) :
    hilbertPoincarePoly K V =
      ∑ n ∈ Finset.range (N + 1), Polynomial.monomial n (Module.finrank K (V n) : ℤ) := by
  rw [hilbertPoincarePoly_def]
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle
  exact hn (by simp [hN n (by omega)])

/-- Degreewise `K` -linear equivalences preserve `hilbertPoincarePoly`. -/
theorem hilbertPoincarePoly_congr_equiv {W : ℕ → Type*}
    [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)] (e : ∀ n, V n ≃ₗ[K] W n) :
    hilbertPoincarePoly K V = hilbertPoincarePoly K W := by
  simp only [hilbertPoincarePoly_def, (e _).finrank_eq]

private theorem finsum_ite_finrank_eq_sum_range (P : ℕ → Prop) [DecidablePred P] {N : ℕ}
    (hN : ∀ n > N, Module.finrank K (V n) = 0) :
    (∑ᶠ n : ℕ, if P n then Module.finrank K (V n) else 0) =
      ∑ n ∈ Finset.range (N + 1), if P n then Module.finrank K (V n) else 0 := by
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle
  exact hn (by simp [hN n (by omega)])

/-- Finite-range sum representation of `evenGradedDim K V` when `Module.finrank K (V n) = 0` for
`n > N`. -/
theorem evenGradedDim_eq_sum_range {N : ℕ} (hN : ∀ n > N, Module.finrank K (V n) = 0) :
    evenGradedDim K V =
      ∑ n ∈ Finset.range (N + 1), if Even n then Module.finrank K (V n) else 0 :=
  finsum_ite_finrank_eq_sum_range Even hN

/-- Finite-range sum representation of `oddGradedDim K V` when `Module.finrank K (V n) = 0` for
`n > N`. -/
theorem oddGradedDim_eq_sum_range {N : ℕ} (hN : ∀ n > N, Module.finrank K (V n) = 0) :
    oddGradedDim K V =
      ∑ n ∈ Finset.range (N + 1), if Odd n then Module.finrank K (V n) else 0 :=
  finsum_ite_finrank_eq_sum_range Odd hN

private theorem finrank_eq_zero_of_gt_subsingleton {N : ℕ} (hN : ∀ n > N, Subsingleton (V n)) :
    ∀ n > N, Module.finrank K (V n) = 0 := fun n hn ↦ by
  have := hN n hn; exact Module.finrank_zero_of_subsingleton

/-- Evaluating `hilbertPoincarePoly K V` at `1` computes the total dimension
`Module.finrank K (⨁ n : ℕ, V n)`. -/
@[simp] theorem eval_one_hilbertPoincarePoly (hV : HasFiniteGradedDim K V) :
    (hilbertPoincarePoly K V).eval 1 = (Module.finrank K (⨁ n : ℕ, V n) : ℤ) := by
  obtain ⟨N, hN⟩ := hV.exists_bound
  have := hV.1
  rw [hilbertPoincarePoly_eq_sum_range (finrank_eq_zero_of_gt_subsingleton hN),
    Polynomial.eval_finsetSum, finrank_directSum_of_gt_subsingleton K V hN, Nat.cast_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by simp

/-- Parity decomposition of total graded dimension: under `HasFiniteGradedDim K V` ,
`Module.finrank K (⨁ n : ℕ, V n) = evenGradedDim K V + oddGradedDim K V`. -/
theorem finrank_directSum_eq_evenGradedDim_add_oddGradedDim (hV : HasFiniteGradedDim K V) :
    Module.finrank K (⨁ n : ℕ, V n) = evenGradedDim K V + oddGradedDim K V := by
  obtain ⟨N, hN⟩ := hV.exists_bound
  have := hV.1
  have hfin0 := finrank_eq_zero_of_gt_subsingleton (K := K) hN
  rw [finrank_directSum_of_gt_subsingleton K V hN, evenGradedDim_eq_sum_range hfin0,
    oddGradedDim_eq_sum_range hfin0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases Nat.even_or_odd n with hev | hodd
  · simp [hev, Nat.not_odd_iff_even.mpr hev]
  · simp [hodd, Nat.not_even_iff_odd.mpr hodd]

/-- Euler parity decomposition: under `HasFiniteGradedDim K V` ,
`gradedEulerChar K V = (evenGradedDim K V : ℤ) - (oddGradedDim K V : ℤ)`. -/
theorem gradedEulerChar_eq_evenGradedDim_sub_oddGradedDim (hV : HasFiniteGradedDim K V) :
    gradedEulerChar K V = (evenGradedDim K V : ℤ) - (oddGradedDim K V : ℤ) := by
  obtain ⟨N, hN⟩ := hV.exists_bound
  have hfin0 := finrank_eq_zero_of_gt_subsingleton (K := K) hN
  rw [gradedEulerChar_def, hilbertPoincarePoly_eq_sum_range hfin0, Polynomial.eval_finsetSum,
    evenGradedDim_eq_sum_range hfin0, oddGradedDim_eq_sum_range hfin0,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.eval_monomial]
  rcases Nat.even_or_odd n with hev | hodd
  · simp [hev, Nat.not_odd_iff_even.mpr hev, hev.neg_one_pow]
  · simp [hodd, Nat.not_even_iff_odd.mpr hodd, hodd.neg_one_pow]

/-- Alternating `finsum` formula for `gradedEulerChar K V` under `HasFiniteGradedDim K V`. -/
theorem gradedEulerChar_eq_finsum (hV : HasFiniteGradedDim K V) :
    gradedEulerChar K V = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank K (V n) : ℤ) := by
  obtain ⟨N, hN⟩ := hV.exists_bound
  have hfin0 := finrank_eq_zero_of_gt_subsingleton (K := K) hN
  rw [gradedEulerChar_def, hilbertPoincarePoly_eq_sum_range hfin0, Polynomial.eval_finsetSum]
  symm
  refine (finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1)) fun n hn ↦ ?_).trans ?_
  · rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hle
    exact hn (by simp [hfin0 n (by omega)])
  · exact Finset.sum_congr rfl fun n _ ↦ by
      rw [Polynomial.eval_monomial, mul_comm]
end HilbertPoincareDivisionRing

section HilbertPoincareProd
variable {K : Type*} [DivisionRing K] {V W : ℕ → Type*}
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]

/-- Additivity of Hilbert–Poincaré polynomials on degreewise products `fun n ↦ V n × W n`. -/
@[simp]
theorem hilbertPoincarePoly_prod (hV : HasFiniteGradedDim K V) (hW : HasFiniteGradedDim K W) :
    hilbertPoincarePoly K (fun n ↦ V n × W n) =
      hilbertPoincarePoly K V + hilbertPoincarePoly K W := by
  ext n
  have := hV.1 n; have := hW.1 n
  rw [coeff_hilbertPoincarePoly (hV.prod hW), Polynomial.coeff_add,
    coeff_hilbertPoincarePoly hV, coeff_hilbertPoincarePoly hW, Module.finrank_prod, Nat.cast_add]

private theorem finsum_ite_finrank_prod (P : ℕ → Prop) [DecidablePred P]
    (hV : HasFiniteGradedDim K V) (hW : HasFiniteGradedDim K W) :
    (∑ᶠ n : ℕ, if P n then Module.finrank K (V n × W n) else 0) =
      (∑ᶠ n : ℕ, if P n then Module.finrank K (V n) else 0) +
        (∑ᶠ n : ℕ, if P n then Module.finrank K (W n) else 0) := by
  obtain ⟨M, hM⟩ := hV.exists_bound; obtain ⟨N, hN⟩ := hW.exists_bound
  have hVMN : ∀ n > max M N, Module.finrank K (V n) = 0 :=
    fun n hn ↦ finrank_eq_zero_of_gt_subsingleton hM n (by omega)
  have hWMN : ∀ n > max M N, Module.finrank K (W n) = 0 :=
    fun n hn ↦ finrank_eq_zero_of_gt_subsingleton hN n (by omega)
  have hPWMN : ∀ n > max M N, Module.finrank K (V n × W n) = 0 := fun n hn ↦ by
    have := hM n (by omega); have := hN n (by omega); exact Module.finrank_zero_of_subsingleton
  rw [finsum_ite_finrank_eq_sum_range P hPWMN, finsum_ite_finrank_eq_sum_range P hVMN,
    finsum_ite_finrank_eq_sum_range P hWMN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have := hV.1 n; have := hW.1 n
  split_ifs
  · exact Module.finrank_prod
  · rfl

/-- Additivity of `evenGradedDim` on degreewise products `fun n ↦ V n × W n`. -/
theorem evenGradedDim_prod (hV : HasFiniteGradedDim K V) (hW : HasFiniteGradedDim K W) :
    evenGradedDim K (fun n ↦ V n × W n) = evenGradedDim K V + evenGradedDim K W :=
  finsum_ite_finrank_prod Even hV hW

/-- Additivity of `oddGradedDim` on degreewise products `fun n ↦ V n × W n`. -/
theorem oddGradedDim_prod (hV : HasFiniteGradedDim K V) (hW : HasFiniteGradedDim K W) :
    oddGradedDim K (fun n ↦ V n × W n) = oddGradedDim K V + oddGradedDim K W :=
  finsum_ite_finrank_prod Odd hV hW

/-- Additivity of `gradedEulerChar` on degreewise products `fun n ↦ V n × W n`. -/
@[simp] theorem gradedEulerChar_prod (hV : HasFiniteGradedDim K V) (hW : HasFiniteGradedDim K W) :
    gradedEulerChar K (fun n ↦ V n × W n) = gradedEulerChar K V + gradedEulerChar K W := by
  rw [gradedEulerChar_def, gradedEulerChar_def, gradedEulerChar_def,
    hilbertPoincarePoly_prod hV hW, Polynomial.eval_add]
end HilbertPoincareProd

section HilbertPoincareField
variable {K : Type*} [Field K] {V W : ℕ → Type*}
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]

/-- Multiplicativity of Hilbert–Poincaré polynomials under graded tensor product over a field
`K` :
`hilbertPoincarePoly K (GradedTensor K V W) = hilbertPoincarePoly K V * hilbertPoincarePoly K W`.
-/
@[simp] theorem hilbertPoincarePoly_gradedTensor
    (hV : HasFiniteGradedDim K V) (hW : HasFiniteGradedDim K W) :
    hilbertPoincarePoly K (GradedTensor K V W) =
      hilbertPoincarePoly K V * hilbertPoincarePoly K W := by
  have := hV.1; have := hW.1
  ext n
  rw [coeff_hilbertPoincarePoly (hV.gradedTensor hW), finrank_gradedTensor,
    kunnethConv_eq_sum_antidiagonal, Polynomial.coeff_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [coeff_hilbertPoincarePoly hV, coeff_hilbertPoincarePoly hW, Nat.cast_mul]

/-- Multiplicativity of graded Euler characteristics under graded tensor product over a field
`K` : `gradedEulerChar K (GradedTensor K V W) = gradedEulerChar K V * gradedEulerChar K W`. -/
@[simp] theorem gradedEulerChar_gradedTensor
    (hV : HasFiniteGradedDim K V) (hW : HasFiniteGradedDim K W) :
    gradedEulerChar K (GradedTensor K V W) = gradedEulerChar K V * gradedEulerChar K W := by
  rw [gradedEulerChar_def, gradedEulerChar_def, gradedEulerChar_def,
    hilbertPoincarePoly_gradedTensor hV hW, Polynomial.eval_mul]
end HilbertPoincareField

/-! ### Non-vacuity and separation witnesses -/

section Witnesses
universe u

/-- Single-degree `ℕ` -graded vector space concentrated in degree `d` of rank `r` , defined as
`if n = d then (Fin r → K) else PUnit`. -/
def SingleDegreeSpace (K : Type u) (d r n : ℕ) : Type u :=
  if n = d then Fin r → K else PUnit.{u + 1}

/-- Definitional expansion of `TauCeti.SingleDegreeSpace`. -/
theorem singleDegreeSpace_def (K : Type u) (d r n : ℕ) :
    SingleDegreeSpace K d r n = if n = d then Fin r → K else PUnit.{u + 1} := rfl

/-- Canonical bijection between `SingleDegreeSpace K d r n` and
`Fin (if n = d then r else 0) → K`. -/
def singleDegreeSpaceEquiv (K : Type u) (d r n : ℕ) :
    SingleDegreeSpace K d r n ≃ (Fin (if n = d then r else 0) → K) := by
  rw [singleDegreeSpace_def]
  split_ifs with h
  · exact Equiv.refl (Fin r → K)
  · exact
      { toFun := fun _ i ↦ i.elim0
        invFun := fun _ ↦ PUnit.unit
        left_inv := fun u ↦ PUnit.ext u PUnit.unit
        right_inv := fun f ↦ funext fun i ↦ i.elim0 }

/-- Additive abelian group structure on `SingleDegreeSpace K d r n` transferred along
`singleDegreeSpaceEquiv`. -/
instance instAddCommGroupSingleDegreeSpace (K : Type u) [Ring K] (d r n : ℕ) :
    AddCommGroup (SingleDegreeSpace K d r n) := (singleDegreeSpaceEquiv K d r n).addCommGroup

/-- `K`-module structure on `SingleDegreeSpace K d r n` transferred along
`singleDegreeSpaceEquiv`. -/
instance instModuleSingleDegreeSpace (K : Type u) [Ring K] (d r n : ℕ) :
    Module K (SingleDegreeSpace K d r n) := (singleDegreeSpaceEquiv K d r n).addEquiv.module K

/-- Canonical `K`-linear equivalence identifying `SingleDegreeSpace K d r n` with
`Fin (if n = d then r else 0) → K`. -/
def singleDegreeSpaceLinearEquiv (K : Type u) [Ring K] (d r n : ℕ) :
    SingleDegreeSpace K d r n ≃ₗ[K] (Fin (if n = d then r else 0) → K) :=
  (singleDegreeSpaceEquiv K d r n).addEquiv.linearEquiv K

/-- The `K`-dimension of `SingleDegreeSpace K d r n` is `r` when `n = d` and `0` otherwise. -/
@[simp] theorem finrank_singleDegreeSpace (K : Type u) [DivisionRing K] (d r n : ℕ) :
    Module.finrank K (SingleDegreeSpace K d r n) = if n = d then r else 0 := by
  rw [(singleDegreeSpaceLinearEquiv K d r n).finrank_eq, Module.finrank_fin_fun]

/-- Positive non-vacuity witness: the single-degree space `SingleDegreeSpace K d r`
(`fun n ↦ if n = d then (Fin r → K) else PUnit`) has finite graded dimension over `K`. -/
theorem hasFiniteGradedDim_singleDegreeSpace (K : Type u) [DivisionRing K] (d r : ℕ) :
    HasFiniteGradedDim K (SingleDegreeSpace K d r) := by
  refine (HasFiniteGradedDim.congr (fun n ↦ singleDegreeSpaceLinearEquiv K d r n)).mpr ?_
  refine HasFiniteGradedDim.of_gt_subsingleton (N := d) fun n hn ↦ ?_
  rw [show (if n = d then r else 0) = 0 by simp [show n ≠ d by omega]]; infer_instance

/-- The Hilbert–Poincaré polynomial of `SingleDegreeSpace K d r` is `r t^d`. -/
@[simp] theorem hilbertPoincarePoly_singleDegreeSpace (K : Type u) [DivisionRing K] (d r : ℕ) :
    hilbertPoincarePoly K (SingleDegreeSpace K d r) = Polynomial.monomial d (r : ℤ) := by
  have h0 : ∀ n > d, Module.finrank K (SingleDegreeSpace K d r n) = 0 := by
    intro n hn; have hne : n ≠ d := by omega
    simp [hne]
  rw [hilbertPoincarePoly_eq_sum_range h0, Finset.sum_eq_single d]
  · simp
  · intro n _ hnd; simp [hnd]
  · simp

/-- When `1 ≤ r` , `⨁ n : ℕ, SingleDegreeSpace K d r n` is a `[Nontrivial]` module witnessing
`HasFiniteGradedDim K`. -/
theorem nontrivial_directSum_singleDegreeSpace (K : Type u) [DivisionRing K] (d : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    Nontrivial (⨁ n : ℕ, SingleDegreeSpace K d r n) := by
  have h0 : 0 < (if d = d then r else 0) := by simp; omega
  let i0 : Fin (if d = d then r else 0) := ⟨0, h0⟩
  let v : SingleDegreeSpace K d r d :=
    (singleDegreeSpaceLinearEquiv K d r d).symm (fun _ ↦ (1 : K))
  have hv0 : v ≠ 0 := by
    intro hv
    have h1 : (singleDegreeSpaceLinearEquiv K d r d v) i0 = 0 := by simp [hv]
    simp [v] at h1
  refine ⟨⟨DirectSum.lof K ℕ (SingleDegreeSpace K d r) d v, 0, fun heq ↦ hv0 ?_⟩⟩
  simpa using congrArg (DirectSum.component K ℕ (SingleDegreeSpace K d r) d) heq

/-- Negative non-vacuity witness: the constant `1` -dimensional family `fun _ : ℕ ↦ K` over any
division ring `K` does not have finite graded dimension. -/
theorem not_hasFiniteGradedDim_const (K : Type u) [DivisionRing K] :
    ¬ HasFiniteGradedDim K (fun _ : ℕ ↦ K) := by
  intro h
  exact Set.infinite_univ (by convert h.2; ext; simp)
end Witnesses
end TauCeti
