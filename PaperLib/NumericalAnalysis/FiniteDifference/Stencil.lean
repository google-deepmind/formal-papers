module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Finite-Difference Stencils, Lagrange Interpolation, and Fornberg Differentiation Matrices

This module develops the algebraic and analytic theory of nodal polynomial interpolation,
bounded-degree polynomial differentiation, finite Taylor shifts, and Fornberg arbitrary-order
finite-difference differentiation matrices on an arbitrary finite stencil of pairwise distinct
nodes `x : ι → K`.

## Main declarations

* `NumericalAnalysis.polyEvalLinearMap`: nodal evaluation linear map from
  `Polynomial.degreeLT K (Fintype.card ι)` to `ι → K`.
* `NumericalAnalysis.lagrangeInterpLinearMap`: Lagrange interpolation linear map from `ι → K`
  to `Polynomial.degreeLT K (Fintype.card ι)`, backed by
  `NumericalAnalysis.degree_lagrange_interpolate_lt`.
* `NumericalAnalysis.polyEvalLinearEquiv`: the `K`-linear isomorphism between
  `Polynomial.degreeLT K (Fintype.card ι)` and `ι → K` on any injective stencil.
* `NumericalAnalysis.lagrangeInterpLinearMap_eval_node`,
  `NumericalAnalysis.lagrangeInterpLinearMap_polyEval`,
  `NumericalAnalysis.polyEvalLinearMap_lagrangeInterp`,
  `NumericalAnalysis.lagrangeInterpLinearMap_eq_sum_basis`, and
  `NumericalAnalysis.lagrangeInterpLinearMap_derivative_iterate_eval`: fundamental interpolation
  and basis-differentiation identities.
* `NumericalAnalysis.polyDerivLinearMap`, `NumericalAnalysis.polyDerivLinearMap_pow_apply`,
  `NumericalAnalysis.polyDerivLinearMap_pow_eq_zero`, and
  `NumericalAnalysis.isNilpotent_polyDerivLinearMap`: the nilpotent differentiation endomorphism
  on `Polynomial.degreeLT K n`.
* `NumericalAnalysis.iteratedDeriv_polynomial_eval`: analytic-algebraic bridge equating
  `iteratedDeriv k` of polynomial evaluation over a nontrivially normed field with iterated
  formal polynomial differentiation.
* `NumericalAnalysis.polynomial_eval_add_eq_sum_derivative`: exact finite Taylor shift formula
  for polynomials of degree `< n` over a characteristic-zero field.
* `NumericalAnalysis.fornbergDiffMatrix`: the `k`-th order Fornberg finite-difference
  differentiation matrix `D_x^{(k)}` with `(i, j)`-entry
  `(Polynomial.derivative^[k] (Lagrange.basis Finset.univ x j)).eval (x i)`.
* `NumericalAnalysis.fornbergDiffMatrix_mulVec_eval`,
  `NumericalAnalysis.fornbergDiffMatrix_mulVec_polyEval`,
  `NumericalAnalysis.toLin'_fornbergDiffMatrix`, and
  `NumericalAnalysis.eq_fornbergDiffMatrix_of_mulVec_pow`: polynomial exactness, conjugacy with
  `polyDerivLinearMap`, and uniqueness via monomial exactness.
* `NumericalAnalysis.fornbergDiffMatrix_zero`, `NumericalAnalysis.fornbergDiffMatrix_one_pow`,
  `NumericalAnalysis.fornbergDiffMatrix_mul`, `NumericalAnalysis.fornbergDiffMatrix_commute`,
  `NumericalAnalysis.fornbergDiffMatrix_eq_zero_of_card_le`,
  `NumericalAnalysis.isNilpotent_fornbergDiffMatrix_one`,
  `NumericalAnalysis.fornbergDiffMatrix_row_sum_zero`,
  `NumericalAnalysis.fornbergDiffMatrix_row_sum_pos`,
  `NumericalAnalysis.fornbergDiffMatrix_smul`,
  `NumericalAnalysis.fornbergDiffMatrix_add_const`, and
  `NumericalAnalysis.fornbergDiffMatrix_comp_equiv`: complete algebraic, nilpotency, row-sum,
  affine-covariance, and reindexing laws.
* `NumericalAnalysis.fornbergDiffMatrix_fin3_one_ne_zero`,
  `NumericalAnalysis.fornbergDiffMatrix_fin3_two_ne_zero`, and
  `NumericalAnalysis.fornbergDiffMatrix_fin3_three_eq_zero`: nontriviality witnesses on `Fin 3`.

## References

* Nour G. Al Hassanieh, Jeffrey W. Banks, William D. Henshaw, Donald W. Schwendeman, *Local
  Compatibility Boundary Conditions for High-Order Accurate Finite-Difference Approximations of
  PDEs*, arXiv:2111.02915 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace NumericalAnalysis

/-! ### Nodal Evaluation and Lagrange Interpolation Isomorphism -/

section NodalEvaluation

variable {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι]

/-- The `K`-linear nodal evaluation map sending a polynomial `p` of degree strictly less than
`Fintype.card ι` to its vector of values `fun i ↦ p.1.eval (x i)` on the stencil `x : ι → K`. -/
def polyEvalLinearMap (x : ι → K) :
    Polynomial.degreeLT K (Fintype.card ι) →ₗ[K] (ι → K) where
  toFun p i := p.val.eval (x i)
  map_add' p q := by
    ext i
    simp
  map_smul' c p := by
    ext i
    simp

/-- Definitional characterization of `NumericalAnalysis.polyEvalLinearMap`. -/
theorem polyEvalLinearMap_def (x : ι → K) :
    polyEvalLinearMap x =
      { toFun := fun p i ↦ p.val.eval (x i)
        map_add' := fun p q ↦ by ext i; simp
        map_smul' := fun c p ↦ by ext i; simp } :=
  rfl

@[simp, grind =]
theorem polyEvalLinearMap_apply (x : ι → K)
    (p : Polynomial.degreeLT K (Fintype.card ι)) (i : ι) :
    polyEvalLinearMap x p i = p.val.eval (x i) :=
  rfl

end NodalEvaluation

section LagrangeInterpolation

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem degree_basisDivisor_le (a b : K) : (Lagrange.basisDivisor a b).degree ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    simp
  · rw [Lagrange.degree_basisDivisor_of_ne hab]

private theorem degree_lagrange_basis_lt (x : ι → K) (i : ι) :
    (Lagrange.basis Finset.univ x i).degree < (Fintype.card ι : ℕ) := by
  have hprod :
      (Lagrange.basis Finset.univ x i).degree ≤
        ∑ j ∈ (Finset.univ : Finset ι).erase i, (Lagrange.basisDivisor (x i) (x j)).degree := by
    simpa [Lagrange.basis] using
      Polynomial.degree_prod_le ((Finset.univ : Finset ι).erase i)
        (fun j ↦ Lagrange.basisDivisor (x i) (x j))
  have hsum :
      (∑ j ∈ (Finset.univ : Finset ι).erase i, (Lagrange.basisDivisor (x i) (x j)).degree) ≤
        (((Finset.univ : Finset ι).erase i).card : WithBot ℕ) := by
    calc
      ∑ j ∈ (Finset.univ : Finset ι).erase i, (Lagrange.basisDivisor (x i) (x j)).degree
          ≤ ∑ _j ∈ (Finset.univ : Finset ι).erase i, (1 : WithBot ℕ) :=
            Finset.sum_le_sum fun j _ ↦ degree_basisDivisor_le (x i) (x j)
      _ = (((Finset.univ : Finset ι).erase i).card : WithBot ℕ) := by
            simp
  have hcard : ((Finset.univ : Finset ι).erase i).card < Fintype.card ι := by
    simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using
      Nat.pred_lt (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩))
  exact lt_of_le_of_lt (hprod.trans hsum) (WithBot.coe_lt_coe.mpr hcard)

/-- For any finite stencil `x : ι → K` (not necessarily injective) and nodal vector `u : ι → K`,
the Lagrange interpolant `Lagrange.interpolate Finset.univ x u` has degree strictly less than
`Fintype.card ι`. -/
theorem degree_lagrange_interpolate_lt (x : ι → K) (u : ι → K) :
    (Lagrange.interpolate Finset.univ x u).degree < (Fintype.card ι : ℕ) := by
  rw [Lagrange.interpolate_apply]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe (Fintype.card ι))]
  intro i _
  refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
  have hadd :
      (Polynomial.C (u i)).degree + (Lagrange.basis Finset.univ x i).degree ≤
        (Lagrange.basis Finset.univ x i).degree := by
    simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := u i)) _
  exact lt_of_le_of_lt hadd (degree_lagrange_basis_lt x i)

/-- The `K`-linear Lagrange interpolation map sending a nodal vector `u : ι → K` to the
polynomial `Lagrange.interpolate Finset.univ x u` inside `Polynomial.degreeLT K (Fintype.card ι)`.
-/
noncomputable def lagrangeInterpLinearMap (x : ι → K) :
    (ι → K) →ₗ[K] Polynomial.degreeLT K (Fintype.card ι) where
  toFun u :=
    ⟨Lagrange.interpolate Finset.univ x u,
      Polynomial.mem_degreeLT.mpr (degree_lagrange_interpolate_lt x u)⟩
  map_add' u v := by
    ext : 1
    exact (Lagrange.interpolate Finset.univ x).map_add u v
  map_smul' c u := by
    ext : 1
    exact (Lagrange.interpolate Finset.univ x).map_smul c u

/-- Definitional characterization of `NumericalAnalysis.lagrangeInterpLinearMap`. -/
theorem lagrangeInterpLinearMap_def (x : ι → K) (u : ι → K) :
    lagrangeInterpLinearMap x u =
      ⟨Lagrange.interpolate Finset.univ x u,
        Polynomial.mem_degreeLT.mpr (degree_lagrange_interpolate_lt x u)⟩ :=
  rfl

@[simp, grind =]
theorem lagrangeInterpLinearMap_apply (x : ι → K) (u : ι → K) :
    (lagrangeInterpLinearMap x u).val = Lagrange.interpolate Finset.univ x u :=
  rfl

/-- Expansion of `lagrangeInterpLinearMap x u` as a linear combination of the Lagrange basis
polynomials `Lagrange.basis Finset.univ x j`. -/
theorem lagrangeInterpLinearMap_eq_sum_basis (x : ι → K) (u : ι → K) :
    (lagrangeInterpLinearMap x u).val =
      ∑ j : ι, Polynomial.C (u j) * Lagrange.basis Finset.univ x j :=
  Lagrange.interpolate_apply Finset.univ x u

/-- On an injective stencil `x`, the Lagrange interpolant `lagrangeInterpLinearMap x u` reproduces
the nodal value `u i` at every stencil node `x i`. -/
theorem lagrangeInterpLinearMap_eval_node {x : ι → K} (hx : Function.Injective x)
    (u : ι → K) (i : ι) :
    (lagrangeInterpLinearMap x u).val.eval (x i) = u i :=
  Lagrange.eval_interpolate_at_node u hx.injOn (Finset.mem_univ i)

/-- On an injective stencil `x`, nodal evaluation is a left inverse to Lagrange interpolation. -/
theorem polyEvalLinearMap_lagrangeInterp {x : ι → K} (hx : Function.Injective x) (u : ι → K) :
    polyEvalLinearMap x (lagrangeInterpLinearMap x u) = u := by
  ext i
  exact lagrangeInterpLinearMap_eval_node hx u i

/-- On an injective stencil `x`, Lagrange interpolation is a left inverse to nodal evaluation on
`Polynomial.degreeLT K (Fintype.card ι)`. -/
theorem lagrangeInterpLinearMap_polyEval {x : ι → K} (hx : Function.Injective x)
    (p : Polynomial.degreeLT K (Fintype.card ι)) :
    lagrangeInterpLinearMap x (polyEvalLinearMap x p) = p := by
  ext : 1
  have hp : p.val.degree < (Fintype.card ι : ℕ) := Polynomial.mem_degreeLT.mp p.property
  exact (Lagrange.eq_interpolate hx.injOn (by simpa using hp)).symm

/-- Interpolating the standard basis vector `Pi.single j 1` yields the `j`-th Lagrange basis
polynomial `Lagrange.basis Finset.univ x j`. -/
theorem lagrangeInterpLinearMap_single (x : ι → K) (j : ι) :
    (lagrangeInterpLinearMap x (Pi.single j 1)).val = Lagrange.basis Finset.univ x j := by
  rw [lagrangeInterpLinearMap_eq_sum_basis]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The `K`-linear isomorphism between `Polynomial.degreeLT K (Fintype.card ι)` and the space of
nodal vectors `ι → K` induced by evaluation on an injective stencil `x : ι → K`, with explicit
inverse given by `lagrangeInterpLinearMap x`. -/
noncomputable def polyEvalLinearEquiv (x : ι → K) (hx : Function.Injective x) :
    Polynomial.degreeLT K (Fintype.card ι) ≃ₗ[K] (ι → K) :=
  LinearEquiv.ofLinearMap (polyEvalLinearMap x) (lagrangeInterpLinearMap x)
    (LinearMap.ext (polyEvalLinearMap_lagrangeInterp hx))
    (LinearMap.ext (lagrangeInterpLinearMap_polyEval hx))

/-- Definitional characterization of `NumericalAnalysis.polyEvalLinearEquiv`. -/
theorem polyEvalLinearEquiv_def (x : ι → K) (hx : Function.Injective x) :
    polyEvalLinearEquiv x hx =
      LinearEquiv.ofLinearMap (polyEvalLinearMap x) (lagrangeInterpLinearMap x)
        (LinearMap.ext (polyEvalLinearMap_lagrangeInterp hx))
        (LinearMap.ext (lagrangeInterpLinearMap_polyEval hx)) :=
  rfl

@[simp, grind =]
theorem polyEvalLinearEquiv_toLinearMap (x : ι → K) (hx : Function.Injective x) :
    (polyEvalLinearEquiv x hx).toLinearMap = polyEvalLinearMap x :=
  rfl

@[simp, grind =]
theorem polyEvalLinearEquiv_apply (x : ι → K) (hx : Function.Injective x)
    (p : Polynomial.degreeLT K (Fintype.card ι)) (i : ι) :
    polyEvalLinearEquiv x hx p i = p.val.eval (x i) :=
  rfl

@[simp, grind =]
theorem polyEvalLinearEquiv_symm_toLinearMap (x : ι → K) (hx : Function.Injective x) :
    (polyEvalLinearEquiv x hx).symm.toLinearMap = lagrangeInterpLinearMap x :=
  rfl

@[simp, grind =]
theorem polyEvalLinearEquiv_symm_apply (x : ι → K) (hx : Function.Injective x) (u : ι → K) :
    (polyEvalLinearEquiv x hx).symm u = lagrangeInterpLinearMap x u :=
  rfl

private theorem derivative_iterate_eq_pow {R : Type*} [CommSemiring R] (k : ℕ) (p : R[X]) :
    Polynomial.derivative^[k] p = (Polynomial.derivative ^ k : Module.End R R[X]) p := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp]

/-- Evaluating the `k`-th formal derivative of `lagrangeInterpLinearMap x u` at an arbitrary
point `y : K` expands linearly in the nodal values `u j` and the `k`-th derivatives of the
Lagrange basis polynomials. -/
theorem lagrangeInterpLinearMap_derivative_iterate_eval (x : ι → K) (u : ι → K) (k : ℕ) (y : K) :
    (Polynomial.derivative^[k] (lagrangeInterpLinearMap x u).val).eval y =
      ∑ j : ι, u j * (Polynomial.derivative^[k] (Lagrange.basis Finset.univ x j)).eval y := by
  rw [lagrangeInterpLinearMap_eq_sum_basis, derivative_iterate_eq_pow, map_sum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.C_mul', map_smul, ← derivative_iterate_eq_pow, Polynomial.eval_smul, smul_eq_mul]

end LagrangeInterpolation

/-! ### Polynomial Differentiation Operator and Analytic Bridge -/

section PolynomialDifferentiation

variable (K : Type*) [CommSemiring K]

/-- The formal differentiation endomorphism on the bounded-degree polynomial subspace
`Polynomial.degreeLT K n`, sending `p` to `Polynomial.derivative p.1`. -/
noncomputable def polyDerivLinearMap (n : ℕ) :
    Polynomial.degreeLT K n →ₗ[K] Polynomial.degreeLT K n where
  toFun p :=
    ⟨Polynomial.derivative p.val,
      Polynomial.mem_degreeLT.mpr
        (lt_of_le_of_lt Polynomial.degree_derivative_le (Polynomial.mem_degreeLT.mp p.property))⟩
  map_add' p q := by
    ext : 1
    exact Polynomial.derivative_add
  map_smul' c p := by
    ext : 1
    exact Polynomial.derivative_smul c p.val

/-- Definitional characterization of `NumericalAnalysis.polyDerivLinearMap`. -/
theorem polyDerivLinearMap_def (n : ℕ) (p : Polynomial.degreeLT K n) :
    polyDerivLinearMap K n p =
      ⟨Polynomial.derivative p.val,
        Polynomial.mem_degreeLT.mpr
          (lt_of_le_of_lt Polynomial.degree_derivative_le (Polynomial.mem_degreeLT.mp p.property))⟩
            :=
  rfl

@[simp, grind =]
theorem polyDerivLinearMap_apply (n : ℕ) (p : Polynomial.degreeLT K n) :
    (polyDerivLinearMap K n p).val = Polynomial.derivative p.val :=
  rfl

/-- Applying the `k`-th power of `polyDerivLinearMap K n` coincides with `k`-fold formal
polynomial differentiation. -/
theorem polyDerivLinearMap_pow_apply (n k : ℕ) (p : Polynomial.degreeLT K n) :
    ((polyDerivLinearMap K n ^ k) p).val = Polynomial.derivative^[k] p.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, polyDerivLinearMap_apply, ih,
        Function.iterate_succ_apply']

private theorem derivative_iterate_eq_zero_of_degree_lt {R : Type*} [CommSemiring R] :
    ∀ {k : ℕ} {p : R[X]}, p.degree < (k : ℕ) → Polynomial.derivative^[k] p = 0
  | 0, p, hp => by
      have hp0 : p = 0 := by
        refine Polynomial.degree_eq_bot.mp ?_
        rcases eq_or_ne p.degree ⊥ with hbot | hne
        · exact hbot
        · exfalso
          rcases WithBot.ne_bot_iff_exists.mp hne with ⟨d, hd⟩
          simp [← hd] at hp
      simp [hp0]
  | k + 1, p, hp => by
      rw [Function.iterate_succ_apply]
      by_cases hp0 : p = 0
      · subst hp0
        exact derivative_iterate_eq_zero_of_degree_lt (k := k) (by simp)
      · have hdeg_le : p.degree ≤ (k : ℕ) := by
          rcases WithBot.ne_bot_iff_exists.mp (Polynomial.degree_ne_bot.mpr hp0) with ⟨d, hd⟩
          rw [← hd] at hp ⊢
          exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp))
        have hderiv_lt : p.derivative.degree < (k : ℕ) :=
          lt_of_lt_of_le (Polynomial.degree_derivative_lt hp0) hdeg_le
        exact derivative_iterate_eq_zero_of_degree_lt hderiv_lt

/-- Nilpotency of `polyDerivLinearMap K n`: every power `k ≥ n` vanishes identically on
`Polynomial.degreeLT K n`. -/
theorem polyDerivLinearMap_pow_eq_zero {n k : ℕ} (hk : n ≤ k) :
    polyDerivLinearMap K n ^ k = 0 := by
  ext p : 2
  rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, polyDerivLinearMap_pow_apply]
  have hp : p.val.degree < (k : ℕ) :=
    lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.property) (WithBot.coe_le_coe.mpr hk)
  exact derivative_iterate_eq_zero_of_degree_lt hp

/-- The differentiation endomorphism `polyDerivLinearMap K n` is nilpotent. -/
theorem isNilpotent_polyDerivLinearMap (n : ℕ) : IsNilpotent (polyDerivLinearMap K n) :=
  ⟨n, polyDerivLinearMap_pow_eq_zero K le_rfl⟩

end PolynomialDifferentiation

section AnalyticAndTaylorBridge

/-- Analytic-algebraic bridge over any nontrivially normed field `𝕜`: the `k`-th iterated
analytic derivative `iteratedDeriv k` of polynomial evaluation `t ↦ p.eval t` at `y` equals the
evaluation of the `k`-th formal derivative `(Polynomial.derivative^[k] p).eval y`. -/
theorem iteratedDeriv_polynomial_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : Polynomial 𝕜) (k : ℕ) (y : 𝕜) :
    iteratedDeriv k (fun t ↦ p.eval t) y = (Polynomial.derivative^[k] p).eval y := by
  induction k generalizing y with
  | zero =>
      simp [iteratedDeriv_zero]
  | succ k ih =>
      rw [iteratedDeriv_succ, show iteratedDeriv k (fun t ↦ p.eval t) =
        fun t ↦ (Polynomial.derivative^[k] p).eval t from funext ih,
        Polynomial.deriv, Function.iterate_succ_apply']

/-- Exact finite Taylor shift formula over a characteristic-zero field `K`: for any polynomial
`p : Polynomial K` with `p.degree < n` and any basepoint `y` and increment `Δ`,
`p.eval (y + Δ) = ∑ k ∈ Finset.range n, ((k.factorial : K)⁻¹ * Δ ^ k) * (derivative^[k] p).eval y`.
-/
theorem polynomial_eval_add_eq_sum_derivative {K : Type*} [Field K] [CharZero K]
    (p : Polynomial K) {n : ℕ} (hp : p.degree < n) (y Δ : K) :
    p.eval (y + Δ) =
      ∑ k ∈ Finset.range n,
        ((k.factorial : K)⁻¹ * Δ ^ k) * (Polynomial.derivative^[k] p).eval y := by
  by_cases hp0 : p = 0
  · subst hp0
    have hzero : ∀ k : ℕ, Polynomial.derivative^[k] (0 : K[X]) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]
    simp [hzero]
  · have hnat : p.natDegree < n := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact WithBot.coe_lt_coe.mp hp
    have htaylor_deg : (Polynomial.taylor y p).natDegree < n := by
      rwa [Polynomial.natDegree_taylor]
    rw [add_comm, ← Polynomial.taylor_eval y p Δ,
      Polynomial.eval_eq_sum_range' htaylor_deg Δ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.taylor_coeff]
    have hhasse :
        (k.factorial : K) * (Polynomial.hasseDeriv k p).eval y =
          (Polynomial.derivative^[k] p).eval y := by
      have hfac := congrArg (fun q : K[X] ↦ q.eval y)
        (congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) (k := k)) p)
      simpa [LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul] using hfac
    have hfac_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hhasse_eq :
        (Polynomial.hasseDeriv k p).eval y =
          (k.factorial : K)⁻¹ * (Polynomial.derivative^[k] p).eval y := by
      rw [← hhasse, inv_mul_cancel_left₀ hfac_ne]
    rw [hhasse_eq]
    ring

end AnalyticAndTaylorBridge

/-! ### Fornberg Finite-Difference Differentiation Matrices -/

section FornbergDiffMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th order Fornberg finite-difference differentiation matrix on a finite stencil
`x : ι → K`, whose `(i, j)`-entry is the `k`-th formal derivative of the `j`-th Lagrange basis
polynomial evaluated at `x i`. -/
noncomputable def fornbergDiffMatrix (x : ι → K) (k : ℕ) : Matrix ι ι K :=
  Matrix.of fun i j ↦ (Polynomial.derivative^[k] (Lagrange.basis Finset.univ x j)).eval (x i)

/-- Definitional characterization of `NumericalAnalysis.fornbergDiffMatrix`. -/
theorem fornbergDiffMatrix_def (x : ι → K) (k : ℕ) :
    fornbergDiffMatrix x k =
      Matrix.of fun i j ↦
        (Polynomial.derivative^[k] (Lagrange.basis Finset.univ x j)).eval (x i) :=
  rfl

@[simp, grind =]
theorem fornbergDiffMatrix_apply (x : ι → K) (k : ℕ) (i j : ι) :
    fornbergDiffMatrix x k i j =
      (Polynomial.derivative^[k] (Lagrange.basis Finset.univ x j)).eval (x i) :=
  rfl

/-- Applying `fornbergDiffMatrix x k` to an arbitrary nodal vector `u` evaluates the `k`-th
derivative of its Lagrange interpolant `lagrangeInterpLinearMap x u` at each stencil node. -/
theorem fornbergDiffMatrix_mulVec_apply (x : ι → K) (k : ℕ) (u : ι → K) (i : ι) :
    (fornbergDiffMatrix x k *ᵥ u) i =
      (Polynomial.derivative^[k] (lagrangeInterpLinearMap x u).val).eval (x i) := by
  rw [lagrangeInterpLinearMap_derivative_iterate_eval, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fornbergDiffMatrix_apply, mul_comm]

/-- The zeroth-order Fornberg differentiation matrix on an injective stencil is the identity
matrix. -/
theorem fornbergDiffMatrix_zero {x : ι → K} (hx : Function.Injective x) :
    fornbergDiffMatrix x 0 = 1 := by
  ext i j
  rw [fornbergDiffMatrix_apply, Function.iterate_zero_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ i)]
  · simp [hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]

/-- **Polynomial exactness of Fornberg differentiation matrices**: on an injective stencil `x`,
`fornbergDiffMatrix x k` differentiates every polynomial of degree `< Fintype.card ι` exactly at
every stencil node `x i`. -/
theorem fornbergDiffMatrix_mulVec_eval {x : ι → K} (hx : Function.Injective x) (k : ℕ)
    (p : Polynomial K) (hp : p.degree < Fintype.card ι) (i : ι) :
    (fornbergDiffMatrix x k *ᵥ fun j ↦ p.eval (x j)) i =
      (Polynomial.derivative^[k] p).eval (x i) := by
  let q : Polynomial.degreeLT K (Fintype.card ι) := ⟨p, Polynomial.mem_degreeLT.mpr hp⟩
  have hq : lagrangeInterpLinearMap x (polyEvalLinearMap x q) = q :=
    lagrangeInterpLinearMap_polyEval hx q
  calc
    (fornbergDiffMatrix x k *ᵥ fun j ↦ p.eval (x j)) i
        = (fornbergDiffMatrix x k *ᵥ polyEvalLinearMap x q) i := rfl
    _ = (Polynomial.derivative^[k] (lagrangeInterpLinearMap x (polyEvalLinearMap x q)).val).eval
          (x i) := fornbergDiffMatrix_mulVec_apply x k (polyEvalLinearMap x q) i
    _ = (Polynomial.derivative^[k] p).eval (x i) := by rw [hq]

/-- Intertwining of `fornbergDiffMatrix x k` with `polyDerivLinearMap K (Fintype.card ι) ^ k`
through the nodal evaluation map `polyEvalLinearMap x`. -/
theorem fornbergDiffMatrix_mulVec_polyEval {x : ι → K} (hx : Function.Injective x) (k : ℕ)
    (p : Polynomial.degreeLT K (Fintype.card ι)) :
    fornbergDiffMatrix x k *ᵥ polyEvalLinearMap x p =
      polyEvalLinearMap x ((polyDerivLinearMap K (Fintype.card ι) ^ k) p) := by
  ext i
  rw [polyEvalLinearMap_apply, polyDerivLinearMap_pow_apply]
  exact fornbergDiffMatrix_mulVec_eval hx k p.val (Polynomial.mem_degreeLT.mp p.property) i

/-- Conjugacy form of polynomial exactness: the linear endomorphism `Matrix.toLin'` of
`fornbergDiffMatrix x k` is conjugate via `polyEvalLinearEquiv x hx` to
`polyDerivLinearMap K (Fintype.card ι) ^ k`. -/
theorem toLin'_fornbergDiffMatrix {x : ι → K} (hx : Function.Injective x) (k : ℕ) :
    Matrix.toLin' (fornbergDiffMatrix x k) =
      (polyEvalLinearEquiv x hx).conj (polyDerivLinearMap K (Fintype.card ι) ^ k) := by
  refine LinearMap.ext fun u ↦ funext fun i ↦ ?_
  have hsymm : polyEvalLinearMap x ((polyEvalLinearEquiv x hx).symm u) = u :=
    polyEvalLinearMap_lagrangeInterp hx u
  calc
    Matrix.toLin' (fornbergDiffMatrix x k) u i
        = (fornbergDiffMatrix x k *ᵥ u) i := rfl
    _ = (fornbergDiffMatrix x k *ᵥ polyEvalLinearMap x ((polyEvalLinearEquiv x hx).symm u)) i := by
          rw [hsymm]
    _ = polyEvalLinearMap x
          ((polyDerivLinearMap K (Fintype.card ι) ^ k) ((polyEvalLinearEquiv x hx).symm u)) i := by
          rw [fornbergDiffMatrix_mulVec_polyEval hx k]
    _ = (polyEvalLinearEquiv x hx).conj (polyDerivLinearMap K (Fintype.card ι) ^ k) u i := rfl

omit [DecidableEq ι] in
private theorem eq_of_mulVec_polyEval {x : ι → K} (hx : Function.Injective x)
    {A B : Matrix ι ι K}
    (h : ∀ p : Polynomial.degreeLT K (Fintype.card ι),
      A *ᵥ polyEvalLinearMap x p = B *ᵥ polyEvalLinearMap x p) :
    A = B := by
  classical
  ext i j
  have hj := congrFun (h (lagrangeInterpLinearMap x (Pi.single j 1))) i
  rw [polyEvalLinearMap_lagrangeInterp hx, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at hj
  exact hj

/-- **Uniqueness via monomial exactness**: on an injective stencil `x`, a matrix `M` that
differentiates every monomial `X ^ m` (`m < Fintype.card ι`) to order `k` at the nodes `x i`
must equal `fornbergDiffMatrix x k`. -/
theorem eq_fornbergDiffMatrix_of_mulVec_pow {x : ι → K} (hx : Function.Injective x) (k : ℕ)
    {M : Matrix ι ι K}
    (hM : ∀ m < Fintype.card ι, ∀ i,
      (M *ᵥ fun j ↦ x j ^ m) i = (Polynomial.derivative^[k] (Polynomial.X ^ m)).eval (x i)) :
    M = fornbergDiffMatrix x k := by
  refine eq_of_mulVec_polyEval hx fun p ↦ ?_
  by_cases hp0 : p.val = 0
  · have hpe : polyEvalLinearMap x p = 0 := by
      ext i
      simp [hp0]
    simp [hpe]
  · have hnat : p.val.natDegree < Fintype.card ι := by
      have hp : p.val.degree < (Fintype.card ι : ℕ) := Polynomial.mem_degreeLT.mp p.property
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact WithBot.coe_lt_coe.mp hp
    have hpoly :
        polyEvalLinearMap x p =
          ∑ m ∈ Finset.range (Fintype.card ι), p.val.coeff m • fun j ↦ x j ^ m := by
      ext j
      rw [polyEvalLinearMap_apply, Polynomial.eval_eq_sum_range' hnat (x j), Finset.sum_apply]
      rfl
    rw [hpoly, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    congr 1
    ext i
    have hm_lt : m < Fintype.card ι := Finset.mem_range.mp hm
    have hdeg : (Polynomial.X ^ m : K[X]).degree < Fintype.card ι := by
      simpa [Polynomial.degree_X_pow] using WithBot.coe_lt_coe.mpr hm_lt
    have hF := fornbergDiffMatrix_mulVec_eval hx k (Polynomial.X ^ m) hdeg i
    have hvec : (fun j ↦ (Polynomial.X ^ m : K[X]).eval (x j)) = fun j ↦ x j ^ m := by
      ext j
      simp
    rw [hvec] at hF
    rw [hM m hm_lt i, hF]

/-- **Product law**: multiplying the `k`-th and `l`-th Fornberg differentiation matrices on an
injective stencil yields the `(k + l)`-th Fornberg differentiation matrix. -/
theorem fornbergDiffMatrix_mul {x : ι → K} (hx : Function.Injective x) (k l : ℕ) :
    fornbergDiffMatrix x k * fornbergDiffMatrix x l = fornbergDiffMatrix x (k + l) := by
  refine eq_of_mulVec_polyEval hx fun p ↦ ?_
  rw [← Matrix.mulVec_mulVec, fornbergDiffMatrix_mulVec_polyEval hx l p,
    fornbergDiffMatrix_mulVec_polyEval hx k, fornbergDiffMatrix_mulVec_polyEval hx (k + l),
    ← mul_apply_eq_comp, ← pow_add]

/-- **Power law**: on an injective stencil, the `k`-th power of the first-order Fornberg
differentiation matrix equals the `k`-th order Fornberg differentiation matrix. -/
theorem fornbergDiffMatrix_one_pow {x : ι → K} (hx : Function.Injective x) (k : ℕ) :
    fornbergDiffMatrix x 1 ^ k = fornbergDiffMatrix x k := by
  induction k with
  | zero =>
      rw [pow_zero, fornbergDiffMatrix_zero hx]
  | succ k ih =>
      rw [pow_succ, ih, fornbergDiffMatrix_mul hx k 1]

/-- **Commutativity**: Fornberg differentiation matrices of all orders on the same injective
stencil commute. -/
theorem fornbergDiffMatrix_commute {x : ι → K} (hx : Function.Injective x) (k l : ℕ) :
    Commute (fornbergDiffMatrix x k) (fornbergDiffMatrix x l) := by
  rw [Commute, SemiconjBy, fornbergDiffMatrix_mul hx, fornbergDiffMatrix_mul hx, add_comm]

/-- **High-order vanishing**: on an injective stencil of cardinality `Fintype.card ι`, every
Fornberg differentiation matrix of order `k ≥ Fintype.card ι` is identically zero. -/
theorem fornbergDiffMatrix_eq_zero_of_card_le {x : ι → K} (hx : Function.Injective x)
    {k : ℕ} (hk : Fintype.card ι ≤ k) :
    fornbergDiffMatrix x k = 0 := by
  refine eq_of_mulVec_polyEval hx fun p ↦ ?_
  rw [fornbergDiffMatrix_mulVec_polyEval hx k p, polyDerivLinearMap_pow_eq_zero K hk,
    LinearMap.zero_apply, map_zero, Matrix.zero_mulVec]

/-- The first-order Fornberg differentiation matrix on an injective stencil is nilpotent. -/
theorem isNilpotent_fornbergDiffMatrix_one {x : ι → K} (hx : Function.Injective x) :
    IsNilpotent (fornbergDiffMatrix x 1) :=
  ⟨Fintype.card ι, by
    rw [fornbergDiffMatrix_one_pow hx, fornbergDiffMatrix_eq_zero_of_card_le hx le_rfl]⟩

/-- Every positive-order Fornberg differentiation matrix on an injective stencil is nilpotent. -/
theorem isNilpotent_fornbergDiffMatrix {x : ι → K} (hx : Function.Injective x)
    {k : ℕ} (hk : 0 < k) :
    IsNilpotent (fornbergDiffMatrix x k) := by
  refine ⟨Fintype.card ι, ?_⟩
  rw [← fornbergDiffMatrix_one_pow hx, ← pow_mul, fornbergDiffMatrix_one_pow hx]
  exact fornbergDiffMatrix_eq_zero_of_card_le hx (Nat.le_mul_of_pos_left _ hk)

/-- Zeroth-order row-sum identity: every row of `fornbergDiffMatrix x 0` sums to `1`. -/
theorem fornbergDiffMatrix_row_sum_zero {x : ι → K} (hx : Function.Injective x) (i : ι) :
    ∑ j : ι, fornbergDiffMatrix x 0 i j = 1 := by
  rw [fornbergDiffMatrix_zero hx]
  simp [Matrix.one_apply]

/-- Positive-order row-sum identity: every row of `fornbergDiffMatrix x k` (`0 < k`) sums to `0`.
-/
theorem fornbergDiffMatrix_row_sum_pos {x : ι → K} (hx : Function.Injective x)
    {k : ℕ} (hk : 0 < k) (i : ι) :
    ∑ j : ι, fornbergDiffMatrix x k i j = 0 := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hdeg : (1 : K[X]).degree < Fintype.card ι := by
    simpa [Polynomial.degree_one] using WithBot.coe_lt_coe.mpr hpos
  have heval := fornbergDiffMatrix_mulVec_eval hx k 1 hdeg i
  have hzero : Polynomial.derivative^[k] (1 : K[X]) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Function.iterate_succ_apply, Polynomial.derivative_one]
    exact derivative_iterate_eq_zero_of_degree_lt (by simp)
  rw [hzero, Polynomial.eval_zero] at heval
  simpa [Matrix.mulVec, dotProduct] using heval

private theorem derivative_iterate_comp_affine {R : Type*} [CommSemiring R] (a b : R) :
    ∀ (k : ℕ) (p : R[X]),
      Polynomial.derivative^[k] (p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) =
        Polynomial.C (a ^ k) *
          (Polynomial.derivative^[k] p).comp (Polynomial.C a * Polynomial.X + Polynomial.C b)
  | 0, p => by simp
  | k + 1, p => by
      rw [Function.iterate_succ_apply', derivative_iterate_comp_affine a b k p,
        Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_C_mul, Polynomial.derivative_X, Polynomial.derivative_C, mul_one,
        add_zero, Function.iterate_succ_apply', pow_succ, map_mul]
      ring

/-- **Scaling covariance**: rescaling an injective stencil by a nonzero factor `h : K` scales the
`k`-th Fornberg differentiation matrix by `h⁻¹ ^ k`. -/
theorem fornbergDiffMatrix_smul {x : ι → K} (hx : Function.Injective x)
    {h : K} (hh : h ≠ 0) (k : ℕ) :
    fornbergDiffMatrix (h • x) k = (h⁻¹ ^ k) • fornbergDiffMatrix x k := by
  have hx' : Function.Injective (h • x) := fun i j hij ↦
    hx (mul_left_cancel₀ hh hij)
  refine (eq_fornbergDiffMatrix_of_mulVec_pow hx' k ?_).symm
  intro m hm i
  let q : K[X] := (Polynomial.X ^ m).comp (Polynomial.C h * Polynomial.X + Polynomial.C 0)
  have hq_eq : q = Polynomial.C (h ^ m) * Polynomial.X ^ m := by
    simp [q, mul_pow, ← map_pow]
  have hq_deg : q.degree < Fintype.card ι := by
    rw [hq_eq]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    have hadd :
        (Polynomial.C (h ^ m)).degree + (Polynomial.X ^ m : K[X]).degree ≤
          (Polynomial.X ^ m : K[X]).degree := by
      simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := h ^ m)) _
    have hX : (Polynomial.X ^ m : K[X]).degree < Fintype.card ι := by
      simpa [Polynomial.degree_X_pow] using WithBot.coe_lt_coe.mpr hm
    exact lt_of_le_of_lt hadd hX
  have heval := fornbergDiffMatrix_mulVec_eval hx k q hq_deg i
  have hvec : (fun j ↦ q.eval (x j)) = fun j ↦ (h • x) j ^ m := by
    ext j
    simp [q, Pi.smul_apply, smul_eq_mul]
  rw [hvec] at heval
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, heval]
  have hcomp := derivative_iterate_comp_affine h 0 k (Polynomial.X ^ m)
  rw [show q = (Polynomial.X ^ m).comp (Polynomial.C h * Polynomial.X + Polynomial.C 0) from rfl,
    hcomp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    add_zero, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh, one_pow, one_mul]

/-- **Translation invariance**: shifting an injective stencil by a constant `c : K` leaves every
Fornberg differentiation matrix unchanged. -/
theorem fornbergDiffMatrix_add_const {x : ι → K} (hx : Function.Injective x) (c : K) (k : ℕ) :
    fornbergDiffMatrix (fun i ↦ x i + c) k = fornbergDiffMatrix x k := by
  have hx' : Function.Injective (fun i ↦ x i + c) := fun i j hij ↦
    hx (add_right_cancel hij)
  refine (eq_fornbergDiffMatrix_of_mulVec_pow hx' k ?_).symm
  intro m hm i
  let q : K[X] := (Polynomial.X ^ m).comp (Polynomial.C 1 * Polynomial.X + Polynomial.C c)
  have hq_eq : q = (Polynomial.X + Polynomial.C c) ^ m := by
    simp [q]
  have hq_deg : q.degree < Fintype.card ι := by
    rw [hq_eq, Polynomial.degree_pow, Polynomial.degree_X_add_C]
    simpa using WithBot.coe_lt_coe.mpr hm
  have heval := fornbergDiffMatrix_mulVec_eval hx k q hq_deg i
  have hvec : (fun j ↦ q.eval (x j)) = fun j ↦ (x j + c) ^ m := by
    ext j
    simp [q]
  rw [hvec] at heval
  rw [heval]
  have hcomp := derivative_iterate_comp_affine (1 : K) c k (Polynomial.X ^ m)
  rw [show q = (Polynomial.X ^ m).comp (Polynomial.C 1 * Polynomial.X + Polynomial.C c) from rfl,
    hcomp, one_pow, map_one, one_mul, Polynomial.eval_comp]
  simp

/-- **Reindexing covariance**: permuting or reindexing a stencil by an equivalence `e : ι' ≃ ι`
conjugates the entries of `fornbergDiffMatrix` by `e`. -/
theorem fornbergDiffMatrix_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (x : ι → K) (e : ι' ≃ ι) (k : ℕ) (i j : ι') :
    fornbergDiffMatrix (x ∘ e) k i j = fornbergDiffMatrix x k (e i) (e j) := by
  have hbasis :
      Lagrange.basis Finset.univ (x ∘ e) j = Lagrange.basis Finset.univ x (e j) := by
    simp only [Lagrange.basis, Function.comp_apply]
    refine Finset.prod_bij (fun a _ ↦ e a) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp ha).1 (e.injective h), Finset.mem_univ _⟩
    · intro a₁ _ a₂ _ h
      exact e.injective h
    · intro b hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 ?_, Finset.mem_univ _⟩
      simpa using congrArg e h
    · intro a _
      rfl
  simp [fornbergDiffMatrix_apply, hbasis]

end FornbergDiffMatrix

/-! ### Nontriviality Witnesses on a Three-Node Stencil -/

section Witnesses

variable {K : Type*} [Field K] [CharZero K]

private theorem fin3_natCast_injective : Function.Injective (fun i : Fin 3 ↦ (i : K)) := by
  intro i j hij
  exact Fin.ext (Nat.cast_injective hij)

/-- Nontriviality witness: on the three-node stencil `0, 1, 2` in a characteristic-zero field `K`,
the first-order Fornberg differentiation matrix is nonzero. -/
theorem fornbergDiffMatrix_fin3_one_ne_zero :
    fornbergDiffMatrix (fun i : Fin 3 ↦ (i : K)) 1 ≠ 0 := by
  intro hzero
  have heval :=
    fornbergDiffMatrix_mulVec_eval (fin3_natCast_injective (K := K)) 1 Polynomial.X
      (by simp) (0 : Fin 3)
  rw [hzero, Matrix.zero_mulVec, Pi.zero_apply, Function.iterate_one, Polynomial.derivative_X,
    Polynomial.eval_one] at heval
  exact zero_ne_one heval

/-- Nontriviality witness: on the three-node stencil `0, 1, 2` in a characteristic-zero field `K`,
the second-order Fornberg differentiation matrix is nonzero. -/
theorem fornbergDiffMatrix_fin3_two_ne_zero :
    fornbergDiffMatrix (fun i : Fin 3 ↦ (i : K)) 2 ≠ 0 := by
  intro hzero
  have hdeg : (Polynomial.X ^ 2 : K[X]).degree < Fintype.card (Fin 3) := by
    rw [Polynomial.degree_X_pow, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have heval :=
    fornbergDiffMatrix_mulVec_eval (fin3_natCast_injective (K := K)) 2 (Polynomial.X ^ 2)
      hdeg (0 : Fin 3)
  have hderiv : Polynomial.derivative^[2] (Polynomial.X ^ 2 : K[X]) = Polynomial.C 2 := by
    simp [Function.iterate_succ_apply', one_add_one_eq_two]
  rw [hzero, Matrix.zero_mulVec, Pi.zero_apply, hderiv, Polynomial.eval_C] at heval
  exact (two_ne_zero (α := K)) heval.symm

/-- Sharp nilpotency witness: on the three-node stencil `0, 1, 2` in a characteristic-zero field
`K`, the third-order Fornberg differentiation matrix vanishes identically. -/
theorem fornbergDiffMatrix_fin3_three_eq_zero :
    fornbergDiffMatrix (fun i : Fin 3 ↦ (i : K)) 3 = 0 :=
  fornbergDiffMatrix_eq_zero_of_card_le (fin3_natCast_injective (K := K)) (by simp)

end Witnesses

end NumericalAnalysis
