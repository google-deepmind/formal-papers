module

public import PaperLib.NumericalAnalysis.Quadrature.ClenshawCurtis.WeightsAliasingError
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Collocation.ChebyshevLobatto
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Clenshaw-Curtis Dyadic Node Nesting and Real Banach-Algebra Quadrature

This module bridges the Chebyshev-Lobatto quadrature nodes and functional from
`PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse` and
`PaperLib.NumericalAnalysis.Collocation.ChebyshevLobatto` with the canonical cosine-sum weights
`NumericalAnalysis.ClenshawCurtis.ccWeight` and functional `NumericalAnalysis.ClenshawCurtis.ccQuad`
from `PaperLib.NumericalAnalysis.Quadrature.ClenshawCurtis.WeightsAliasingError`, establishes
dyadic nesting of Chebyshev-Lobatto nodes, extends Clenshaw-Curtis quadrature to arbitrary real
modules and real Banach algebras (covering `ℝ`, `ℂ`, and `Quaternion ℝ`), and transfers the rule
to `Quadrature.UnitRule (n + 1)` on `[0, 1]`.

## Main declarations

* `Polynomial.Chebyshev.clenshawCurtisNode_mul`,
  `Polynomial.Chebyshev.clenshawCurtisNode_dyadic_step`,
  `Polynomial.Chebyshev.clenshawCurtisNode_dyadic_le`: integer refinement and dyadic nesting for
  Chebyshev-Lobatto nodes.
* `Polynomial.Chebyshev.chebyshevNodeSecond_eq_clenshawCurtisNode`,
  `Polynomial.Chebyshev.ccWeight_eq_integral_lagrangeBasis`,
  `Polynomial.Chebyshev.clenshawCurtisQuadrature_eq_sum`,
  `Polynomial.Chebyshev.clenshawCurtisQuadrature_eq_ccQuad`: identification of nodes, Lagrange-basis
  integral representation of `NumericalAnalysis.ClenshawCurtis.ccWeight`, and equivalence between
  `clenshawCurtisQuadrature` and `ccQuad`.
* `Polynomial.Chebyshev.clenshawCurtisQuadratureE`,
  `Polynomial.Chebyshev.clenshawCurtisQuadratureE_real`,
  `Polynomial.Chebyshev.clenshawCurtisQuadratureE_eq_ccQuad`,
  `Polynomial.Chebyshev.clenshawCurtisQuadratureE_eq_integral_poly`: module-valued Clenshaw-Curtis
  quadrature on `[-1, 1]` and polynomial exactness in real Banach algebras.
* `Polynomial.Chebyshev.clenshawCurtisUnitRule`,
  `Polynomial.Chebyshev.clenshawCurtisUnitRule_isInUnitInterval`,
  `Polynomial.Chebyshev.clenshawCurtisUnitRule_isLobatto`,
  `Polynomial.Chebyshev.isExactOfDegree_clenshawCurtisUnitRule`: affine transfer to
  `Quadrature.UnitRule (n + 1)` on `[0, 1]` with Lobatto endpoints and degree-`n` exactness.
* `Polynomial.Chebyshev.ccWeight_one_eq`,
  `Polynomial.Chebyshev.clenshawCurtisQuadrature_one_sharpness`: explicit 2-point trapezoidal
  weights and degree-sharpness witness.

## References

* Patrice Koehl, Stephan Tillmann, *An Edge-Based Formulation for the Exact Computation of
  High-Order Zernike Moments of 2D Shapes and Images*, arXiv:2607.11158 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Polynomial
open NumericalAnalysis.BarycentricChebyshev NumericalAnalysis.ClenshawCurtis

namespace Polynomial.Chebyshev

/-! ### Chebyshev-Lobatto node refinement and dyadic nesting -/

/-- Grid-refinement compatibility of Chebyshev-Lobatto nodes under positive integer scaling `d`
of the polynomial degree `n`. -/
theorem clenshawCurtisNode_mul {d n : ℕ} (hd : 0 < d) (j : Fin (n + 1)) :
    clenshawCurtisNode (d * n)
        ⟨d * (j : ℕ), Nat.lt_succ_of_le (Nat.mul_le_mul_left d (Nat.lt_succ_iff.mp j.isLt))⟩ =
      clenshawCurtisNode n j := by
  rw [clenshawCurtisNode_eq_cos, clenshawCurtisNode_eq_cos]
  congr 1
  push_cast
  rw [mul_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- Single-step dyadic nesting of Chebyshev-Lobatto nodes: every node at level `2^k` sits at an
even index in level `2^(k + 1)`. -/
theorem clenshawCurtisNode_dyadic_step (k : ℕ) (j : Fin (2 ^ k + 1)) :
    clenshawCurtisNode (2 ^ (k + 1))
        ⟨2 * (j : ℕ), by have := j.isLt; rw [Nat.pow_succ']; omega⟩ =
      clenshawCurtisNode (2 ^ k) j := by
  rw [clenshawCurtisNode_eq_cos, clenshawCurtisNode_eq_cos]
  congr 1
  have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
    rw [Nat.pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  rw [hpow]
  push_cast
  rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- General dyadic nesting of Chebyshev-Lobatto nodes: for `k ≤ m`, every node at level `2^k`
reappears at index `2^(m - k) * j` in level `2^m`. -/
theorem clenshawCurtisNode_dyadic_le {k m : ℕ} (hkm : k ≤ m) (j : Fin (2 ^ k + 1)) :
    clenshawCurtisNode (2 ^ m)
        ⟨2 ^ (m - k) * (j : ℕ),
          Nat.lt_succ_of_le ((Nat.mul_le_mul_left (2 ^ (m - k))
            (Nat.lt_succ_iff.mp j.isLt)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hkm]))⟩ =
      clenshawCurtisNode (2 ^ k) j := by
  rw [clenshawCurtisNode_eq_cos, clenshawCurtisNode_eq_cos]
  congr 1
  have hpow : ((2 ^ m : ℕ) : ℝ) = ((2 ^ (m - k) : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hkm]
  rw [hpow]
  push_cast
  rw [mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]

/-! ### Bridge to `NumericalAnalysis.ClenshawCurtis.ccWeight` and `ccQuad` -/

/-- Exact coincidence between `chebyshevNodeSecond n j` and `clenshawCurtisNode n j`. -/
theorem chebyshevNodeSecond_eq_clenshawCurtisNode (n : ℕ) (j : Fin (n + 1)) :
    chebyshevNodeSecond n j = clenshawCurtisNode n j := by
  rw [chebyshevNodeSecond_def, clenshawCurtisNode_eq_cos]

/-- Interpolatory Lagrange-basis integral formula for the canonical cosine-sum Clenshaw-Curtis
weights `NumericalAnalysis.ClenshawCurtis.ccWeight`: `ccWeight n j` equals the integral over
`[-1, 1]` of the `j`-th Lagrange cardinal basis polynomial at `clenshawCurtisNode n`. -/
theorem ccWeight_eq_integral_lagrangeBasis (n : ℕ) (j : Fin (n + 1)) :
    ccWeight n j =
      ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval x := by
  let p : ℝ[X] := Lagrange.basis Finset.univ (clenshawCurtisNode n) j
  have hdeg : p.natDegree ≤ n := by
    have h := Lagrange.natDegree_basis (injective_clenshawCurtisNode n).injOn (Finset.mem_univ j)
    simpa [p] using h.le
  have hexact := ccQuad_exact_of_natDegree_le n hdeg
  rw [ccQuad_def] at hexact
  have hterm : ∀ i : Fin (n + 1),
      ccWeight n i * p.eval (chebyshevNodeSecond n i) = if i = j then ccWeight n j else 0 := by
    intro i
    rw [chebyshevNodeSecond_eq_clenshawCurtisNode]
    by_cases hij : i = j
    · subst hij
      simp [p, Lagrange.eval_basis_self (injective_clenshawCurtisNode n).injOn
        (Finset.mem_univ _)]
    · simp [p, hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ _)]
  simp_rw [hterm, Finset.sum_ite_eq'] at hexact
  simp only [Finset.mem_univ, ↓reduceIte] at hexact
  exact hexact

/-- Weighted-sum representation of `Polynomial.Chebyshev.clenshawCurtisQuadrature` via
`NumericalAnalysis.ClenshawCurtis.ccWeight`. -/
theorem clenshawCurtisQuadrature_eq_sum (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    clenshawCurtisQuadrature n f =
      ∑ j : Fin (n + 1),
        ccWeight n j * f ⟨clenshawCurtisNode n j, clenshawCurtisNode_mem_Icc n j⟩ := by
  rw [clenshawCurtisQuadrature_def, clenshawCurtisProjector_def]
  have hcongr :
      (∫ x in (-1 : ℝ)..1,
        Lagrange.nodalProjector (-1) 1 (clenshawCurtisNode n) (clenshawCurtisNode_mem_Icc n) f
          (Set.projIcc (-1) 1 (by norm_num) x)) =
      ∫ x in (-1 : ℝ)..1,
        ∑ j : Fin (n + 1),
          f ⟨clenshawCurtisNode n j, clenshawCurtisNode_mem_Icc n j⟩ *
            (Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [Lagrange.nodalProjector_apply, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx]
  rw [hcongr, intervalIntegral.integral_finsetSum (f := fun j (x : ℝ) ↦
    f ⟨clenshawCurtisNode n j, clenshawCurtisNode_mem_Icc n j⟩ *
      (Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval x) fun j _ ↦
    (continuous_const.mul (Lagrange.basis Finset.univ (clenshawCurtisNode n) j).continuous
      ).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, mul_comm, ← ccWeight_eq_integral_lagrangeBasis]

/-- Exact identification between `Polynomial.Chebyshev.clenshawCurtisQuadrature` and
`NumericalAnalysis.ClenshawCurtis.ccQuad` on continuous functions extended via `Set.projIcc`. -/
theorem clenshawCurtisQuadrature_eq_ccQuad (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    clenshawCurtisQuadrature n f =
      ccQuad n (fun x ↦ f (Set.projIcc (-1) 1 (by norm_num) x)) := by
  rw [clenshawCurtisQuadrature_eq_sum, ccQuad_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chebyshevNodeSecond_eq_clenshawCurtisNode,
    Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (clenshawCurtisNode_mem_Icc n j)]

/-! ### Module-valued Clenshaw-Curtis quadrature and polynomial exactness -/

section VectorQuadrature

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Module-valued `(n + 1)`-point Clenshaw-Curtis quadrature on `[-1, 1]`, sending `f : ℝ → E` to
`∑ j, ccWeight n j • f (clenshawCurtisNode n j)`. -/
noncomputable def clenshawCurtisQuadratureE (n : ℕ) (f : ℝ → E) : E :=
  ∑ j : Fin (n + 1), ccWeight n j • f (clenshawCurtisNode n j)

/-- Definitional expansion of `Polynomial.Chebyshev.clenshawCurtisQuadratureE` as a function on
`ℝ → E`. -/
theorem clenshawCurtisQuadratureE_def (n : ℕ) :
    clenshawCurtisQuadratureE (E := E) n =
      fun f ↦ ∑ j : Fin (n + 1), ccWeight n j • f (clenshawCurtisNode n j) := by
  rfl

/-- Pointwise evaluation formula for `Polynomial.Chebyshev.clenshawCurtisQuadratureE`. -/
@[simp, grind =]
theorem clenshawCurtisQuadratureE_apply (n : ℕ) (f : ℝ → E) :
    clenshawCurtisQuadratureE n f =
      ∑ j : Fin (n + 1), ccWeight n j • f (clenshawCurtisNode n j) := by
  rfl

/-- `Polynomial.Chebyshev.clenshawCurtisQuadratureE` vanishes on the zero function. -/
theorem clenshawCurtisQuadratureE_zero (n : ℕ) :
    clenshawCurtisQuadratureE n (fun _ ↦ (0 : E)) = 0 := by
  simp

/-- Additivity of `Polynomial.Chebyshev.clenshawCurtisQuadratureE`. -/
theorem clenshawCurtisQuadratureE_add (n : ℕ) (f g : ℝ → E) :
    clenshawCurtisQuadratureE n (fun t ↦ f t + g t) =
      clenshawCurtisQuadratureE n f + clenshawCurtisQuadratureE n g := by
  simp [clenshawCurtisQuadratureE_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Polynomial.Chebyshev.clenshawCurtisQuadratureE`. -/
theorem clenshawCurtisQuadratureE_smul (n : ℕ) (c : ℝ) (f : ℝ → E) :
    clenshawCurtisQuadratureE n (fun t ↦ c • f t) = c • clenshawCurtisQuadratureE n f := by
  simp only [clenshawCurtisQuadratureE_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- `Polynomial.Chebyshev.clenshawCurtisQuadratureE` integrates constant functions `t ↦ c` to
`(2 : ℝ) • c`. -/
theorem clenshawCurtisQuadratureE_const (n : ℕ) (c : E) :
    clenshawCurtisQuadratureE n (fun _ ↦ c) = (2 : ℝ) • c := by
  rw [clenshawCurtisQuadratureE_apply, ← Finset.sum_smul, sum_ccWeight]

/-- Nodal congruence for `Polynomial.Chebyshev.clenshawCurtisQuadratureE`. -/
theorem clenshawCurtisQuadratureE_congr (n : ℕ) {f g : ℝ → E}
    (h : ∀ j : Fin (n + 1), f (clenshawCurtisNode n j) = g (clenshawCurtisNode n j)) :
    clenshawCurtisQuadratureE n f = clenshawCurtisQuadratureE n g :=
  Finset.sum_congr rfl fun j _ ↦ by rw [h j]

end VectorQuadrature

/-- Subtractivity of `Polynomial.Chebyshev.clenshawCurtisQuadratureE` in a real module with
subtraction. -/
theorem clenshawCurtisQuadratureE_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (f g : ℝ → E) :
    clenshawCurtisQuadratureE n (fun t ↦ f t - g t) =
      clenshawCurtisQuadratureE n f - clenshawCurtisQuadratureE n g := by
  simp [clenshawCurtisQuadratureE_apply, smul_sub, Finset.sum_sub_distrib]

/-- Exact agreement between `Polynomial.Chebyshev.clenshawCurtisQuadratureE` on `ℝ` and
`NumericalAnalysis.ClenshawCurtis.ccQuad`. -/
theorem clenshawCurtisQuadratureE_eq_ccQuad (n : ℕ) (f : ℝ → ℝ) :
    clenshawCurtisQuadratureE n f = ccQuad n f := by
  rw [clenshawCurtisQuadratureE_apply, ccQuad_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chebyshevNodeSecond_eq_clenshawCurtisNode, smul_eq_mul]

/-- Agreement of `Polynomial.Chebyshev.clenshawCurtisQuadratureE` on `ℝ` with
`Polynomial.Chebyshev.clenshawCurtisQuadrature` for continuous functions on `[-1, 1]` extended via
`Set.projIcc`. -/
theorem clenshawCurtisQuadratureE_real (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    clenshawCurtisQuadratureE n (fun x ↦ f (Set.projIcc (-1) 1 (by norm_num) x)) =
      clenshawCurtisQuadrature n f := by
  rw [clenshawCurtisQuadratureE_eq_ccQuad, clenshawCurtisQuadrature_eq_ccQuad]

/-- **Polynomial exactness of Clenshaw-Curtis quadrature in real Banach algebras**: for every
real Banach algebra `A` (commutative or noncommutative, such as `ℝ`, `ℂ`, or `Quaternion ℝ`),
`clenshawCurtisQuadratureE n` integrates `t ↦ p.eval (algebraMap ℝ A t)` exactly over `[-1, 1]`
whenever `p.natDegree ≤ n`. -/
theorem clenshawCurtisQuadratureE_eq_integral_poly {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (n : ℕ) {p : A[X]} (hp : p.natDegree ≤ n) :
    clenshawCurtisQuadratureE n (fun t ↦ p.eval (algebraMap ℝ A t)) =
      ∫ t in (-1 : ℝ)..1, p.eval (algebraMap ℝ A t) := by
  have hexpand : ∀ t : ℝ,
      p.eval (algebraMap ℝ A t) =
        ∑ k ∈ Finset.range (p.natDegree + 1), (t ^ k) • p.coeff k := fun t ↦ by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← map_pow, (Algebra.commutes (t ^ k) (p.coeff k)).symm, ← Algebra.smul_def]
  have hreal_pow : ∀ k ≤ n,
      (∑ j : Fin (n + 1), ccWeight n j * (clenshawCurtisNode n j) ^ k) =
        ∫ t in (-1 : ℝ)..1, t ^ k := fun k hk ↦ by
    have hdeg : (Polynomial.X ^ k : ℝ[X]).natDegree ≤ n :=
      (Polynomial.natDegree_X_pow_le k).trans hk
    have h := ccQuad_exact_of_natDegree_le n hdeg
    rw [ccQuad_def] at h
    simpa [chebyshevNodeSecond_eq_clenshawCurtisNode] using h
  calc clenshawCurtisQuadratureE n (fun t ↦ p.eval (algebraMap ℝ A t))
      = ∑ j : Fin (n + 1),
          ccWeight n j •
            ∑ k ∈ Finset.range (p.natDegree + 1),
              ((clenshawCurtisNode n j) ^ k) • p.coeff k := by
          simp_rw [clenshawCurtisQuadratureE_apply, hexpand]
    _ = ∑ j : Fin (n + 1),
          ∑ k ∈ Finset.range (p.natDegree + 1),
            (ccWeight n j * (clenshawCurtisNode n j) ^ k) • p.coeff k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _
    _ = ∑ k ∈ Finset.range (p.natDegree + 1),
          (∑ j : Fin (n + 1),
            ccWeight n j * (clenshawCurtisNode n j) ^ k) • p.coeff k := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_smul]
    _ = ∑ k ∈ Finset.range (p.natDegree + 1), (∫ t in (-1 : ℝ)..1, t ^ k) • p.coeff k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hreal_pow k (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp)]
    _ = ∑ k ∈ Finset.range (p.natDegree + 1),
          ∫ t in (-1 : ℝ)..1, (t ^ k) • p.coeff k := by
          refine Finset.sum_congr rfl fun k _ ↦ (intervalIntegral.integral_smul_const _ _).symm
    _ = ∫ t in (-1 : ℝ)..1,
          ∑ k ∈ Finset.range (p.natDegree + 1), (t ^ k) • p.coeff k := by
          rw [intervalIntegral.integral_finsetSum (f := fun k (t : ℝ) ↦ (t ^ k) • p.coeff k)
            fun k _ ↦ ((continuous_pow k).smul continuous_const).intervalIntegrable _ _]
    _ = ∫ t in (-1 : ℝ)..1, p.eval (algebraMap ℝ A t) := by
          simp_rw [hexpand]

/-! ### Bridge to `Quadrature.UnitRule (n + 1)` on `[0, 1]` -/

/-- The `(n + 1)`-point Clenshaw-Curtis quadrature rule transported affinely from `[-1, 1]` to the
reference unit interval `[0, 1]` via `x ↦ (1 - x) / 2`. -/
noncomputable def clenshawCurtisUnitRule (n : ℕ) : Quadrature.UnitRule (n + 1) where
  nodes j := (1 - clenshawCurtisNode n j) / 2
  weights j := ccWeight n j / 2

/-- Definitional unfolding of `Polynomial.Chebyshev.clenshawCurtisUnitRule`. -/
theorem clenshawCurtisUnitRule_def (n : ℕ) :
    clenshawCurtisUnitRule n =
      ⟨fun j ↦ (1 - clenshawCurtisNode n j) / 2, fun j ↦ ccWeight n j / 2⟩ := by
  rfl

/-- Nodal coordinates of `Polynomial.Chebyshev.clenshawCurtisUnitRule`. -/
@[simp, grind =]
theorem clenshawCurtisUnitRule_nodes (n : ℕ) (j : Fin (n + 1)) :
    (clenshawCurtisUnitRule n).nodes j = (1 - clenshawCurtisNode n j) / 2 := by
  rfl

/-- Quadrature weights of `Polynomial.Chebyshev.clenshawCurtisUnitRule`. -/
@[simp, grind =]
theorem clenshawCurtisUnitRule_weights (n : ℕ) (j : Fin (n + 1)) :
    (clenshawCurtisUnitRule n).weights j = ccWeight n j / 2 := by
  rfl

/-- All nodes of `Polynomial.Chebyshev.clenshawCurtisUnitRule n` lie in `[0, 1]`. -/
theorem clenshawCurtisUnitRule_isInUnitInterval (n : ℕ) :
    (clenshawCurtisUnitRule n).IsInUnitInterval := by
  intro j
  have hx := clenshawCurtisNode_mem_Icc n j
  rw [clenshawCurtisUnitRule_nodes, Set.mem_Icc]
  constructor <;> linarith [hx.1, hx.2]

/-- For `n ≥ 1`, `Polynomial.Chebyshev.clenshawCurtisUnitRule n` is a Lobatto rule (`nodes 0 = 0`
and `nodes (Fin.last n) = 1`). -/
theorem clenshawCurtisUnitRule_isLobatto {n : ℕ} (hn : 1 ≤ n) :
    (clenshawCurtisUnitRule n).IsLobatto := by
  rw [Quadrature.UnitRule.isLobatto_iff, clenshawCurtisUnitRule_nodes,
    clenshawCurtisUnitRule_nodes, clenshawCurtisNode_zero, clenshawCurtisNode_last hn]
  constructor <;> norm_num

/-- **Polynomial exactness on `[0, 1]`**: for every `n : ℕ`,
`Polynomial.Chebyshev.clenshawCurtisUnitRule n` is exact of degree `n`. -/
theorem isExactOfDegree_clenshawCurtisUnitRule (n : ℕ) :
    (clenshawCurtisUnitRule n).IsExactOfDegree n := by
  intro p hp
  let q : ℝ[X] := p.comp (Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X)
  have haff_deg :
      (Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by
      simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
      exact (Polynomial.natDegree_C_mul_le _ Polynomial.X).trans Polynomial.natDegree_X_le)
  have hq_deg : q.natDegree ≤ n :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans (by simpa using hp)
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval ((1 - x) / 2) := fun x ↦ by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    ring_nf
  have hquad := ccQuad_exact_of_natDegree_le n hq_deg
  rw [ccQuad_def] at hquad
  simp_rw [chebyshevNodeSecond_eq_clenshawCurtisNode] at hquad
  have heval_sum :
      (clenshawCurtisUnitRule n).eval (fun t ↦ p.eval t) =
        (1 / 2 : ℝ) *
          ∑ j : Fin (n + 1), ccWeight n j * q.eval (clenshawCurtisNode n j) := by
    rw [Quadrature.UnitRule.eval_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [clenshawCurtisUnitRule_weights, clenshawCurtisUnitRule_nodes, smul_eq_mul, hq_eval]
    ring
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ p.eval t) (by norm_num : (-1 / 2 : ℝ) ≠ 0) (1 / 2)
  have hint_eq :
      ∫ x in (-1 : ℝ)..1, q.eval x = 2 * ∫ t in (0 : ℝ)..1, p.eval t := by
    have h1 : (fun x : ℝ ↦ q.eval x) = fun x : ℝ ↦ p.eval ((-1 / 2 : ℝ) * x + 1 / 2) := by
      ext x
      rw [hq_eval]
      ring_nf
    rw [h1, hsub]
    norm_num
    rw [intervalIntegral.integral_symm]
    ring
  rw [heval_sum, hquad, hint_eq]
  ring

/-- The weights of `Polynomial.Chebyshev.clenshawCurtisUnitRule n` on `[0, 1]` sum to `1`. -/
theorem clenshawCurtisUnitRule_sum_weights (n : ℕ) :
    ∑ j : Fin (n + 1), (clenshawCurtisUnitRule n).weights j = 1 :=
  (isExactOfDegree_clenshawCurtisUnitRule n).sum_weights

/-- Single-step dyadic nesting of `Polynomial.Chebyshev.clenshawCurtisUnitRule` nodes on
`[0, 1]`. -/
theorem clenshawCurtisUnitRule_nodes_dyadic_step (k : ℕ) (j : Fin (2 ^ k + 1)) :
    (clenshawCurtisUnitRule (2 ^ (k + 1))).nodes
        ⟨2 * (j : ℕ), by have := j.isLt; rw [Nat.pow_succ']; omega⟩ =
      (clenshawCurtisUnitRule (2 ^ k)).nodes j := by
  simp only [clenshawCurtisUnitRule_nodes, clenshawCurtisNode_dyadic_step]

/-- General dyadic nesting of `Polynomial.Chebyshev.clenshawCurtisUnitRule` nodes on `[0, 1]`. -/
theorem clenshawCurtisUnitRule_nodes_dyadic_le {k m : ℕ} (hkm : k ≤ m) (j : Fin (2 ^ k + 1)) :
    (clenshawCurtisUnitRule (2 ^ m)).nodes
        ⟨2 ^ (m - k) * (j : ℕ),
          Nat.lt_succ_of_le ((Nat.mul_le_mul_left (2 ^ (m - k))
            (Nat.lt_succ_iff.mp j.isLt)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hkm]))⟩ =
      (clenshawCurtisUnitRule (2 ^ k)).nodes j := by
  simp only [clenshawCurtisUnitRule_nodes, clenshawCurtisNode_dyadic_le hkm]

/-- Identification of `Polynomial.Chebyshev.clenshawCurtisUnitRule n` with the interpolatory unit
rule on its strictly increasing nodes. -/
theorem clenshawCurtisUnitRule_eq_interpolatoryUnitRule (n : ℕ) :
    clenshawCurtisUnitRule n = Quadrature.interpolatoryUnitRule (clenshawCurtisUnitRule n).nodes :=
  Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
    (fun i j hij ↦ injective_clenshawCurtisNode n (by
      simp only [clenshawCurtisUnitRule_nodes] at hij
      linarith))
    (isExactOfDegree_clenshawCurtisUnitRule n)

/-! ### Explicit 2-point weight evaluation and degree sharpness witness -/

/-- Explicit weights `(1, 1)` of the 2-point Clenshaw-Curtis (trapezoidal) rule on `[-1, 1]`,
specialized from `sum_ccWeight` and `ccWeight_rev`. -/
theorem ccWeight_one_eq :
    ccWeight 1 0 = 1 ∧ ccWeight 1 1 = 1 := by
  have hsum := sum_ccWeight 1
  rw [Fin.sum_univ_two] at hsum
  have hrev : ccWeight 1 1 = ccWeight 1 0 := ccWeight_rev 1 0
  constructor <;> linarith

/-- Degree sharpness witness: the 2-point Clenshaw-Curtis rule (`n = 1`) does not integrate
`X^2` exactly on `[-1, 1]`. -/
theorem clenshawCurtisQuadrature_one_sharpness :
    clenshawCurtisQuadrature 1 ((Polynomial.X ^ 2 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ≠
      ∫ x in (-1 : ℝ)..1, (Polynomial.X ^ 2 : ℝ[X]).eval x := by
  rw [clenshawCurtisQuadrature_eq_sum, Fin.sum_univ_two]
  have hw := ccWeight_one_eq
  have hn0 : clenshawCurtisNode 1 0 = 1 := clenshawCurtisNode_zero 1
  have hn1 : clenshawCurtisNode 1 1 = -1 := clenshawCurtisNode_last (by norm_num)
  have hint : ∫ x in (-1 : ℝ)..1, (Polynomial.X ^ 2 : ℝ[X]).eval x = 2 / 3 := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X, integral_pow]
    norm_num
  rw [hint]
  simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
    Polynomial.eval_pow, Polynomial.eval_X, hw.1, hw.2, hn0, hn1]
  norm_num

end Polynomial.Chebyshev
