/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Jacobian.HyperplaneChart
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Vertical Jacobian Matrices, Euler's Bihomogeneous Radial Identity, and Critical-Rank Relaxations

Given a polynomial family `F : ν → MvPolynomial (σ ⊕ τ) R` in vertical variables `σ` and base
parameters `τ` over a commutative semiring `R`, the vertical Jacobian matrix
`PaperLib.MvPolynomial.verticalJacobian F x u` records the vertical partial derivatives
`(∂_{X_{inl j}} F_i)(x, u)` at `(x, u) ∈ (σ → R) × (τ → R)`. Entrywise, it agrees with the
partial derivatives at `x` of the base-specialized fiber family
`fun i ↦ aeval (Sum.elim X (C ∘ u)) (F i)`, and for finite `σ` its action on `w : σ → R`
extracts the dual-number `ε`-coefficient of evaluating the fiber family at `x + ε w`.

When `σ` is finite and each `F_i` is weighted homogeneous of degree `d_i` for weight `1` on `σ`
and weight `0` on `τ`, transferring along `MvPolynomial.sumAlgEquiv` reduces Euler's bihomogeneous
identity `∑ j, X_{inl j} * ∂_{X_{inl j}} f = d • f` to Mathlib's
`MvPolynomial.IsWeightedHomogeneous.sum_weight_X_mul_pderiv`. Evaluating at `(x, u)` shows that
`x` lies in the right kernel of `verticalJacobian F x u` at every common zero of `F`.

Over a field `k` with finite column index `σ`, for `J : Matrix ν σ k` annihilating a nonzero
radial vector `x`, rank-nullity yields a three-way equivalence (`List.TFAE`) between projective
vertical critical rank `J.rank + 1 < Fintype.card σ` (`PaperLib.Matrix.HasVerticalCriticalRank`),
kernel dimension `2 ≤ finrank k (ker J.mulVecLin)`, and existence of a non-radial vertical kernel
vector (`PaperLib.Matrix.HasNonRadialKernel`). Specializing to single-equation families with
`Fintype.card σ ≤ 2` forces `d default • eval (Sum.elim x u) (F default) = 0`. Finally, we
formalize subsystem, minor-linear-combination, and affine-hyperplane null-vector-chart
complete-intersection relaxations of vertical critical loci. All declarations are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.MvPolynomial.verticalJacobian`: the `ν × σ` matrix of vertical partial derivatives of
  `F : ν → MvPolynomial (σ ⊕ τ) R` evaluated at `(x, u)`.
- `PaperLib.Matrix.HasVerticalCriticalRank`, `PaperLib.Matrix.HasNonRadialKernel`: projective
  vertical critical rank `J.rank + 1 < Fintype.card σ` and existence of a non-radial kernel vector
  for a matrix `J : Matrix ν σ k` over a field `k`.
- `PaperLib.MvPolynomial.minorLinearCombRelaxation`, `PaperLib.Matrix.subsystemRelaxation`,
  `PaperLib.Matrix.nullVectorChartLocus`: complete-intersection critical-locus relaxations.

## Main results

- `PaperLib.MvPolynomial.aeval_sumElim_X_C_pderiv_inl`,
  `PaperLib.MvPolynomial.eval_aeval_sumElim_X_C`,
  `PaperLib.MvPolynomial.verticalJacobian_apply_eq_eval_pderiv_aeval`,
  `PaperLib.MvPolynomial.verticalJacobian_mulVec_apply_eq_snd_aeval`: fiber-specialization and
  dual-number characterizations of `PaperLib.MvPolynomial.verticalJacobian`.
- `PaperLib.MvPolynomial.isHomogeneous_sumAlgEquiv`,
  `PaperLib.MvPolynomial.sum_X_mul_pderiv_inl_eq_nsmul`,
  `PaperLib.MvPolynomial.verticalJacobian_mulVec_self`,
  `PaperLib.MvPolynomial.verticalJacobian_mulVec_self_eq_zero`: Euler's bihomogeneous radial
  identity and vanishing of `(verticalJacobian F x u).mulVec x` at common zeros.
- `PaperLib.Matrix.hasVerticalCriticalRank_tfae`,
  `PaperLib.Matrix.hasVerticalCriticalRank_iff_hasNonRadialKernel`,
  `PaperLib.MvPolynomial.hasVerticalCriticalRank_verticalJacobian_iff_hasNonRadialKernel`,
  `PaperLib.MvPolynomial.nsmul_eval_eq_zero_of_hasVerticalCriticalRank`: projective vertical
  critical-rank `List.TFAE` equivalence and hypersurface specialization.
- `PaperLib.Matrix.subsystemRelaxation_eq_zero_of_eq_zero`,
  `PaperLib.MvPolynomial.minorLinearCombRelaxation_eq_zero_of_forall_eq_zero`,
  `PaperLib.Matrix.mem_nullVectorChartLocus_of_mulVec_eq_zero`,
  `PaperLib.Matrix.hasNonRadialKernel_of_mem_nullVectorChartLocus`: vanishing and chart-lifting
  properties of complete-intersection relaxations via `LinearMap.projectiveChartNormalize`.

## References

- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  doi:10.1007/978-1-4757-3849-0.
- I. R. Shafarevich, *Basic Algebraic Geometry 1*, 2nd ed., Springer, 1994,
  doi:10.1007/978-3-642-57908-0.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, doi:10.1007/978-1-4612-5350-1.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section VerticalJacobian

variable {R ν σ τ : Type*} [CommSemiring R]

/-- Given a commutative semiring `R` and a polynomial family `F : ν → MvPolynomial (σ ⊕ τ) R` in
vertical variables `σ` and base variables `τ`, the vertical Jacobian matrix
`verticalJacobian F x u` at `(x, u)` has `(i, j)`-entry
`eval (Sum.elim x u) (pderiv (Sum.inl j) (F i))`. -/
@[expose]
noncomputable def verticalJacobian (F : ν → _root_.MvPolynomial (σ ⊕ τ) R) (x : σ → R)
    (u : τ → R) : _root_.Matrix ν σ R :=
  _root_.Matrix.of fun i j ↦ eval (Sum.elim x u) (pderiv (Sum.inl j) (F i))

/-- Defining matrix expression for `PaperLib.MvPolynomial.verticalJacobian`. -/
theorem verticalJacobian_def (F : ν → _root_.MvPolynomial (σ ⊕ τ) R) (x : σ → R) (u : τ → R) :
    verticalJacobian F x u =
      _root_.Matrix.of fun i j ↦ eval (Sum.elim x u) (pderiv (Sum.inl j) (F i)) := rfl

/-- Entrywise evaluation formula for `PaperLib.MvPolynomial.verticalJacobian`. -/
@[simp, grind =]
theorem verticalJacobian_apply (F : ν → _root_.MvPolynomial (σ ⊕ τ) R) (x : σ → R) (u : τ → R)
    (i : ν) (j : σ) :
    verticalJacobian F x u i j = eval (Sum.elim x u) (pderiv (Sum.inl j) (F i)) := rfl

/-- The vertical Jacobian of the zero polynomial family is the zero matrix. -/
@[simp]
theorem verticalJacobian_zero (x : σ → R) (u : τ → R) :
    verticalJacobian (0 : ν → _root_.MvPolynomial (σ ⊕ τ) R) x u = 0 := by
  ext i j
  simp [verticalJacobian_apply]

/-- `PaperLib.MvPolynomial.verticalJacobian` is additive in the polynomial family `F`. -/
theorem verticalJacobian_add (F G : ν → _root_.MvPolynomial (σ ⊕ τ) R) (x : σ → R) (u : τ → R) :
    verticalJacobian (F + G) x u = verticalJacobian F x u + verticalJacobian G x u := by
  ext i j
  simp [verticalJacobian_apply]

/-- `PaperLib.MvPolynomial.verticalJacobian` commutes with scalar multiplication by `c : R`. -/
theorem verticalJacobian_smul (c : R) (F : ν → _root_.MvPolynomial (σ ⊕ τ) R) (x : σ → R)
    (u : τ → R) :
    verticalJacobian (c • F) x u = c • verticalJacobian F x u := by
  ext i j
  simp [verticalJacobian_apply, Derivation.map_smul]

/-- Specializing the base variables `τ` via `aeval (Sum.elim X (C ∘ f))` commutes with vertical
partial differentiation `pderiv` over any commutative semiring `S`. -/
theorem aeval_sumElim_X_C_pderiv_inl {S : Type*} [CommSemiring S] [Algebra R S]
    (p : _root_.MvPolynomial (σ ⊕ τ) R) (f : τ → S) (j : σ) :
    aeval (Sum.elim X (C ∘ f)) (pderiv (Sum.inl j) p) =
      pderiv j (aeval (Sum.elim X (C ∘ f)) p) := by
  classical
  induction p using _root_.MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p q h =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, h]
    cases q <;> simp [Pi.single_apply]

/-- Evaluating `aeval (Sum.elim X (C ∘ u)) p` at `x : σ → R` agrees with evaluating `p` at
`Sum.elim x u`. -/
theorem eval_aeval_sumElim_X_C (p : _root_.MvPolynomial (σ ⊕ τ) R) (x : σ → R) (u : τ → R) :
    eval x (aeval (Sum.elim X (C ∘ u)) p) = eval (Sum.elim x u) p := by
  have hhom : (eval x).comp (aeval (Sum.elim X (C ∘ u))).toRingHom = eval (Sum.elim x u) := by
    ext k
    · simp
    · cases k <;> simp
  exact DFunLike.congr_fun hhom p

/-- Over any commutative semiring `R`, the `(i, j)`-entry of `verticalJacobian F x u` coincides
with the evaluation at `x` of `pderiv j` applied to the base-specialized polynomial
`aeval (Sum.elim X (C ∘ u)) (F i)`. -/
theorem verticalJacobian_apply_eq_eval_pderiv_aeval (F : ν → _root_.MvPolynomial (σ ⊕ τ) R)
    (x : σ → R) (u : τ → R) (i : ν) (j : σ) :
    verticalJacobian F x u i j = eval x (pderiv j (aeval (Sum.elim X (C ∘ u)) (F i))) := by
  rw [verticalJacobian_apply, ← aeval_sumElim_X_C_pderiv_inl, eval_aeval_sumElim_X_C]

private lemma aeval_trivSqZeroExt_fst_snd [Fintype σ] (p : _root_.MvPolynomial σ R) (x w : σ → R) :
    (aeval (fun j ↦ TrivSqZeroExt.inl (x j) + TrivSqZeroExt.inr (w j) :
        σ → TrivSqZeroExt R R) p).fst = eval x p ∧
      (aeval (fun j ↦ TrivSqZeroExt.inl (x j) + TrivSqZeroExt.inr (w j) :
        σ → TrivSqZeroExt R R) p).snd = ∑ j : σ, eval x (pderiv j p) * w j := by
  classical
  induction p using _root_.MvPolynomial.induction_on with
  | C a =>
    constructor
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq =>
    constructor
    · simp [hp.1, hq.1]
    · simp [hp.2, hq.2, add_mul, Finset.sum_add_distrib]
  | mul_X p k ih =>
    constructor
    · simp [TrivSqZeroExt.fst_mul, ih.1]
    · have hterm1 :
          ∑ j : σ, eval x p * eval x ((pderiv j) (X k : _root_.MvPolynomial σ R)) * w j =
            eval x p * w k := by
        simp only [pderiv_X, Pi.single_apply, apply_ite (eval x), map_one, map_zero,
          mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      have hterm_all :
          ∑ j : σ, (eval x (pderiv j p) * x k +
              eval x p * eval x ((pderiv j) (X k : _root_.MvPolynomial σ R))) * w j =
            (∑ j : σ, eval x (pderiv j p) * w j) * x k + eval x p * w k := by
        simp only [add_mul, Finset.sum_add_distrib]
        have hsum_k :
            ∑ j : σ, eval x (pderiv j p) * x k * w j =
              (∑ j : σ, eval x (pderiv j p) * w j) * x k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_right_comm]
        rw [hsum_k, hterm1]
      simp only [map_mul, aeval_X, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add, smul_eq_mul,
        op_smul_eq_mul, ih.1, ih.2, Derivation.leibniz, map_add, eval_X]
      rw [add_comm (eval x p * w k), ← hterm_all]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [add_comm, mul_comm]

/-- Dual-number infinitesimal characterization of `PaperLib.MvPolynomial.verticalJacobian`: over
any commutative semiring `R`, applying `verticalJacobian F x u` to `w : σ → R` extracts the
`ε`-coefficient of evaluating the base-specialized family at `x + ε w`. -/
theorem verticalJacobian_mulVec_apply_eq_snd_aeval [Fintype σ]
    (F : ν → _root_.MvPolynomial (σ ⊕ τ) R) (x w : σ → R) (u : τ → R) (i : ν) :
    ((verticalJacobian F x u).mulVec w) i =
      (aeval (fun j ↦ TrivSqZeroExt.inl (x j) + TrivSqZeroExt.inr (w j) :
        σ → TrivSqZeroExt R R) (aeval (Sum.elim X (C ∘ u)) (F i))).snd := by
  rw [(aeval_trivSqZeroExt_fst_snd (aeval (Sum.elim X (C ∘ u)) (F i)) x w).2,
    _root_.Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [verticalJacobian_apply_eq_eval_pderiv_aeval]

end VerticalJacobian

section EulerIdentity

variable {R ν σ τ : Type*} [CommSemiring R]

/-- If `f : MvPolynomial (σ ⊕ τ) R` is weighted homogeneous of degree `d` for weight `1` on `σ`
and weight `0` on `τ`, then `sumAlgEquiv R σ τ f` is homogeneous of degree `d` over
`MvPolynomial τ R`. -/
theorem isHomogeneous_sumAlgEquiv {d : ℕ} {f : _root_.MvPolynomial (σ ⊕ τ) R}
    (hf : f.IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) d) :
    _root_.MvPolynomial.IsHomogeneous (sumAlgEquiv R σ τ f) d := by
  have heq : sumAlgEquiv R σ τ f = eval₂ (C.comp C) (Sum.elim X (C ∘ X)) f := by
    have hhom : (sumAlgEquiv R σ τ).toRingHom = eval₂Hom (C.comp C) (Sum.elim X (C ∘ X)) := by
      ext k
      · simp
      · cases k <;> simp
    exact DFunLike.congr_fun hhom f
  rw [heq]
  have := WeightedHomogeneousSubmodule.gradedMonoid
    (R := _root_.MvPolynomial τ R) (w := (1 : σ → ℕ))
  exact hf.eval₂_mem (𝒜 := homogeneousSubmodule σ (_root_.MvPolynomial τ R))
    (fun r ↦ isHomogeneous_C σ (C r)) fun k ↦ by
      cases k with
      | inl j => exact isHomogeneous_X (_root_.MvPolynomial τ R) j
      | inr t => exact isHomogeneous_C σ (X t)

/-- Euler's bihomogeneous polynomial identity: if `f : MvPolynomial (σ ⊕ τ) R` is weighted
homogeneous of degree `d` with weight `1` on finite vertical variables `σ` and weight `0` on base
variables `τ`, then `∑ j : σ, X (Sum.inl j) * pderiv (Sum.inl j) f = d • f`. -/
theorem sum_X_mul_pderiv_inl_eq_nsmul [Fintype σ] {d : ℕ} {f : _root_.MvPolynomial (σ ⊕ τ) R}
    (hf : f.IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) d) :
    ∑ j : σ, X (Sum.inl j) * pderiv (Sum.inl j) f = d • f := by
  have heuler := _root_.MvPolynomial.IsWeightedHomogeneous.sum_weight_X_mul_pderiv (σ := σ)
    (isHomogeneous_sumAlgEquiv hf)
  have hsymm := congr_arg (sumAlgEquiv R σ τ).symm heuler
  simpa only [Pi.one_apply, one_smul, map_sum, map_mul, map_nsmul, pderiv_sumAlgEquiv,
    sumAlgEquiv_symm_X, AlgEquiv.symm_apply_apply] using hsymm

/-- Componentwise evaluated Euler radial identity: for vertically weighted homogeneous polynomials
`F i` of degrees `d i`, `(verticalJacobian F x u).mulVec x i = d i • eval (Sum.elim x u) (F i)`. -/
theorem verticalJacobian_mulVec_self_apply [Fintype σ] (F : ν → _root_.MvPolynomial (σ ⊕ τ) R)
    (d : ν → ℕ) (hF : ∀ i, (F i).IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (d i))
    (x : σ → R) (u : τ → R) (i : ν) :
    (verticalJacobian F x u).mulVec x i = d i • eval (Sum.elim x u) (F i) := by
  have hev := congr_arg (eval (Sum.elim x u)) (sum_X_mul_pderiv_inl_eq_nsmul (hF i))
  simp only [map_sum, map_mul, eval_X, Sum.elim_inl, map_nsmul] at hev
  simpa only [_root_.Matrix.mulVec, dotProduct, verticalJacobian_apply, mul_comm (x _)] using hev

/-- Vector-valued Euler radial identity: applying `verticalJacobian F x u` to `x` returns
`fun i ↦ d i • eval (Sum.elim x u) (F i)`. -/
theorem verticalJacobian_mulVec_self [Fintype σ] (F : ν → _root_.MvPolynomial (σ ⊕ τ) R)
    (d : ν → ℕ) (hF : ∀ i, (F i).IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (d i))
    (x : σ → R) (u : τ → R) :
    (verticalJacobian F x u).mulVec x = fun i ↦ d i • eval (Sum.elim x u) (F i) :=
  funext (verticalJacobian_mulVec_self_apply F d hF x u)

/-- At every common zero `(x, u)` of a vertically weighted homogeneous polynomial family `F`, the
radial vector `x` lies in the right kernel of `PaperLib.MvPolynomial.verticalJacobian F x u`. -/
theorem verticalJacobian_mulVec_self_eq_zero [Fintype σ] (F : ν → _root_.MvPolynomial (σ ⊕ τ) R)
    (d : ν → ℕ) (hF : ∀ i, (F i).IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (d i))
    {x : σ → R} {u : τ → R} (hzero : ∀ i, eval (Sum.elim x u) (F i) = 0) :
    (verticalJacobian F x u).mulVec x = 0 := by
  ext i
  rw [verticalJacobian_mulVec_self_apply F d hF x u i, hzero i, smul_zero, Pi.zero_apply]

end EulerIdentity

end PaperLib.MvPolynomial

namespace PaperLib.Matrix

open _root_.Matrix

section CriticalRank

variable {k ν σ : Type*} [Field k]

/-- Over a field `k` with finite column index `σ`, a matrix `J : Matrix ν σ k` has projective
vertical critical rank if `J.rank + 1 < Fintype.card σ`. -/
@[expose]
def HasVerticalCriticalRank [Fintype σ] (J : _root_.Matrix ν σ k) : Prop :=
  J.rank + 1 < Fintype.card σ

/-- Defining equality for `PaperLib.Matrix.HasVerticalCriticalRank`. -/
theorem hasVerticalCriticalRank_def [Fintype σ] (J : _root_.Matrix ν σ k) :
    HasVerticalCriticalRank J = (J.rank + 1 < Fintype.card σ) := rfl

/-- `HasVerticalCriticalRank J` holds if and only if `J.rank + 1 < Fintype.card σ`. -/
@[simp, grind =]
theorem hasVerticalCriticalRank_iff [Fintype σ] (J : _root_.Matrix ν σ k) :
    HasVerticalCriticalRank J ↔ J.rank + 1 < Fintype.card σ := Iff.rfl

/-- Over a field `k` with finite column index `σ`, `(J, x)` admits a non-radial kernel vector if
there exists `v : σ → k` with `J.mulVec v = 0` outside `Submodule.span k {x}`. -/
@[expose]
def HasNonRadialKernel [Fintype σ] (J : _root_.Matrix ν σ k) (x : σ → k) : Prop :=
  ∃ v : σ → k, J.mulVec v = 0 ∧ v ∉ Submodule.span k ({x} : Set (σ → k))

/-- Defining equality for `PaperLib.Matrix.HasNonRadialKernel`. -/
theorem hasNonRadialKernel_def [Fintype σ] (J : _root_.Matrix ν σ k) (x : σ → k) :
    HasNonRadialKernel J x =
      (∃ v : σ → k, J.mulVec v = 0 ∧ v ∉ Submodule.span k ({x} : Set (σ → k))) := rfl

/-- `HasNonRadialKernel J x` holds if and only if there exists `v` in the right kernel of `J`
outside `Submodule.span k {x}`. -/
@[grind =]
theorem hasNonRadialKernel_iff [Fintype σ] (J : _root_.Matrix ν σ k) (x : σ → k) :
    HasNonRadialKernel J x ↔
      ∃ v : σ → k, J.mulVec v = 0 ∧ v ∉ Submodule.span k ({x} : Set (σ → k)) := Iff.rfl

private lemma rank_add_finrank_ker_mulVecLin [Fintype σ] (J : _root_.Matrix ν σ k) :
    J.rank + Module.finrank k (LinearMap.ker J.mulVecLin) = Fintype.card σ := by
  rw [← _root_.Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

/-- If `x ≠ 0` satisfies `J.mulVec x = 0`, then `1 ≤ finrank k (ker J.mulVecLin)`. -/
theorem one_le_finrank_ker_mulVecLin_of_mulVec_eq_zero [Fintype σ] {J : _root_.Matrix ν σ k}
    {x : σ → k} (hx : x ≠ 0) (hxJ : J.mulVec x = 0) :
    1 ≤ Module.finrank k (LinearMap.ker J.mulVecLin) := by
  have hle := (Submodule.span_singleton_le_iff_mem x (LinearMap.ker J.mulVecLin)).mpr hxJ
  simpa only [finrank_span_singleton hx] using Submodule.finrank_mono hle

/-- If `x ≠ 0` satisfies `J.mulVec x = 0` for `J : Matrix ν σ k`, then
`J.rank < Fintype.card σ`. -/
theorem rank_lt_card_of_mulVec_eq_zero [Fintype σ] {J : _root_.Matrix ν σ k} {x : σ → k}
    (hx : x ≠ 0) (hxJ : J.mulVec x = 0) : J.rank < Fintype.card σ := by
  have hsum := rank_add_finrank_ker_mulVecLin J
  have h1 := one_le_finrank_ker_mulVecLin_of_mulVec_eq_zero hx hxJ
  omega

/-- For `J : Matrix ν σ k` over a field `k` with `[Fintype σ]`, `HasVerticalCriticalRank J` holds
if and only if `2 ≤ finrank k (ker J.mulVecLin)`. -/
theorem hasVerticalCriticalRank_iff_two_le_finrank_ker [Fintype σ] (J : _root_.Matrix ν σ k) :
    HasVerticalCriticalRank J ↔ 2 ≤ Module.finrank k (LinearMap.ker J.mulVecLin) := by
  have hsum := rank_add_finrank_ker_mulVecLin J
  rw [hasVerticalCriticalRank_iff]
  omega

/-- For `x ≠ 0` with `J.mulVec x = 0`, `2 ≤ finrank k (ker J.mulVecLin)` holds if and only if
`HasNonRadialKernel J x`. -/
theorem two_le_finrank_ker_iff_hasNonRadialKernel [Fintype σ] (J : _root_.Matrix ν σ k)
    {x : σ → k} (hx : x ≠ 0) (hxJ : J.mulVec x = 0) :
    2 ≤ Module.finrank k (LinearMap.ker J.mulVecLin) ↔ HasNonRadialKernel J x := by
  rw [hasNonRadialKernel_iff]
  have hle := (Submodule.span_singleton_le_iff_mem x (LinearMap.ker J.mulVecLin)).mpr hxJ
  have hfin : Module.finrank k (Submodule.span k ({x} : Set (σ → k))) = 1 :=
    finrank_span_singleton hx
  refine ⟨fun h2 ↦ exists_mem_notMem_of_lt (lt_of_le_of_ne hle fun heq ↦ ?_),
    fun ⟨v, hvk, hvn⟩ ↦ ?_⟩
  · rw [← heq, hfin] at h2
    omega
  · have hmono := Submodule.finrank_mono
      (sup_le hle ((Submodule.span_singleton_le_iff_mem v _).mpr hvk))
    rw [Submodule.finrank_sup_span_singleton hvn, hfin] at hmono
    omega

/-- Three-way equivalence (`List.TFAE`) of `HasVerticalCriticalRank J`,
`2 ≤ finrank k (ker J.mulVecLin)`, and `HasNonRadialKernel J x` when `x ≠ 0` and
`J.mulVec x = 0`. -/
theorem hasVerticalCriticalRank_tfae [Fintype σ] (J : _root_.Matrix ν σ k) {x : σ → k}
    (hx : x ≠ 0) (hxJ : J.mulVec x = 0) :
    [HasVerticalCriticalRank J, 2 ≤ Module.finrank k (LinearMap.ker J.mulVecLin),
      HasNonRadialKernel J x].TFAE := by
  tfae_have 1 ↔ 2 := hasVerticalCriticalRank_iff_two_le_finrank_ker J
  tfae_have 2 ↔ 3 := two_le_finrank_ker_iff_hasNonRadialKernel J hx hxJ
  tfae_finish

/-- When `x ≠ 0` and `J.mulVec x = 0`, `HasVerticalCriticalRank J` holds if and only if
`HasNonRadialKernel J x`. -/
theorem hasVerticalCriticalRank_iff_hasNonRadialKernel [Fintype σ] (J : _root_.Matrix ν σ k)
    {x : σ → k} (hx : x ≠ 0) (hxJ : J.mulVec x = 0) :
    HasVerticalCriticalRank J ↔ HasNonRadialKernel J x :=
  (hasVerticalCriticalRank_iff_two_le_finrank_ker J).trans
    (two_le_finrank_ker_iff_hasNonRadialKernel J hx hxJ)

/-- Single-row rank-zero criterion: for `J : Matrix ν σ k` with `[Unique ν]`,
`J.rank < 1` if and only if every entry vanishes. -/
theorem rank_lt_one_iff [Unique ν] (J : _root_.Matrix ν σ k) :
    J.rank < 1 ↔ ∀ j : σ, J default j = 0 := by
  rw [Nat.lt_one_iff, ← _root_.Matrix.finrank_span_range_col, Submodule.finrank_eq_zero,
    Submodule.span_eq_bot]
  refine ⟨fun h j ↦ ?_, fun hj v hv ↦ ?_⟩
  · exact congr_fun (h (J.col j) ⟨j, rfl⟩) default
  · rcases hv with ⟨j, rfl⟩
    ext i
    rw [Unique.eq_default i, _root_.Matrix.col_apply, Pi.zero_apply, hj j]

end CriticalRank

end PaperLib.Matrix

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section VerticalCriticalRank

variable {k ν σ τ : Type*} [Field k]

/-- At any common zero `(x, u)` with `x ≠ 0` of a vertically weighted homogeneous polynomial family
`F : ν → MvPolynomial (σ ⊕ τ) k` with `[Fintype σ]`,
`HasVerticalCriticalRank (verticalJacobian F x u)` holds if and only if
`HasNonRadialKernel (verticalJacobian F x u) x`. -/
theorem hasVerticalCriticalRank_verticalJacobian_iff_hasNonRadialKernel [Fintype σ]
    (F : ν → _root_.MvPolynomial (σ ⊕ τ) k) (d : ν → ℕ)
    (hF : ∀ i, (F i).IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (d i))
    {x : σ → k} {u : τ → k} (hx : x ≠ 0) (hzero : ∀ i, eval (Sum.elim x u) (F i) = 0) :
    PaperLib.Matrix.HasVerticalCriticalRank (verticalJacobian F x u) ↔
      PaperLib.Matrix.HasNonRadialKernel (verticalJacobian F x u) x :=
  PaperLib.Matrix.hasVerticalCriticalRank_iff_hasNonRadialKernel (verticalJacobian F x u) hx
    (verticalJacobian_mulVec_self_eq_zero F d hF hzero)

/-- For a single-equation vertically weighted homogeneous family `F : ν → MvPolynomial (σ ⊕ τ) k`
with `[Unique ν]` and `Fintype.card σ ≤ 2`, projective vertical critical rank forces
`d default • eval (Sum.elim x u) (F default) = 0`. -/
theorem nsmul_eval_eq_zero_of_hasVerticalCriticalRank [Unique ν] [Fintype σ]
    (hcard : Fintype.card σ ≤ 2) (F : ν → _root_.MvPolynomial (σ ⊕ τ) k) (d : ν → ℕ)
    (hF : ∀ i, (F i).IsWeightedHomogeneous (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (d i))
    {x : σ → k} {u : τ → k}
    (hrank : PaperLib.Matrix.HasVerticalCriticalRank (verticalJacobian F x u)) :
    d default • eval (Sum.elim x u) (F default) = 0 := by
  have hlt : (verticalJacobian F x u).rank < 1 := by
    rw [PaperLib.Matrix.hasVerticalCriticalRank_iff] at hrank
    omega
  have hentry := (PaperLib.Matrix.rank_lt_one_iff (verticalJacobian F x u)).mp hlt
  have hmul : (verticalJacobian F x u).mulVec x default = 0 := by
    rw [_root_.Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hentry j, zero_mul]
  rw [← verticalJacobian_mulVec_self_apply F d hF x u default, hmul]

end VerticalCriticalRank

section MinorRelaxation

/-- Minor linear combination complete-intersection relaxation `∑ α ∈ I, c α * minors α z` over a
commutative semiring `R`. -/
@[expose]
def minorLinearCombRelaxation {X ι R : Type*} [CommSemiring R] (I : Finset ι) (c : ι → R)
    (minors : ι → X → R) (z : X) : R := ∑ α ∈ I, c α * minors α z

/-- Defining function expression for `PaperLib.MvPolynomial.minorLinearCombRelaxation`. -/
theorem minorLinearCombRelaxation_def {X ι R : Type*} [CommSemiring R] (I : Finset ι) (c : ι → R)
    (minors : ι → X → R) :
    minorLinearCombRelaxation I c minors = fun z ↦ ∑ α ∈ I, c α * minors α z := rfl

/-- Pointwise evaluation formula for `PaperLib.MvPolynomial.minorLinearCombRelaxation`. -/
@[simp, grind =]
theorem minorLinearCombRelaxation_apply {X ι R : Type*} [CommSemiring R] (I : Finset ι)
    (c : ι → R) (minors : ι → X → R) (z : X) :
    minorLinearCombRelaxation I c minors z = ∑ α ∈ I, c α * minors α z := rfl

/-- Every common zero of `minors α` (`α ∈ I`) is a zero of
`PaperLib.MvPolynomial.minorLinearCombRelaxation`. -/
theorem minorLinearCombRelaxation_eq_zero_of_forall_eq_zero {X ι R : Type*} [CommSemiring R]
    (I : Finset ι) (c : ι → R) {minors : ι → X → R} {z : X} (hz : ∀ α ∈ I, minors α z = 0) :
    minorLinearCombRelaxation I c minors z = 0 :=
  Finset.sum_eq_zero fun α hα ↦ by rw [hz α hα, mul_zero]

end MinorRelaxation

end PaperLib.MvPolynomial

namespace PaperLib.Matrix

open _root_.Matrix

section Relaxations

/-- Subsystem complete-intersection relaxation `subsystemRelaxation M F z = M.mulVec (F z)` for a
mixing matrix `M : Matrix μ ν R` over a semiring `R` with `[Fintype ν]`. -/
@[expose]
def subsystemRelaxation {X μ ν R : Type*} [Semiring R] [Fintype ν] (M : _root_.Matrix μ ν R)
    (F : X → ν → R) (z : X) : μ → R := M.mulVec (F z)

/-- Defining function expression for `PaperLib.Matrix.subsystemRelaxation`. -/
theorem subsystemRelaxation_def {X μ ν R : Type*} [Semiring R] [Fintype ν]
    (M : _root_.Matrix μ ν R) (F : X → ν → R) :
    subsystemRelaxation M F = fun z ↦ M.mulVec (F z) := rfl

/-- Pointwise evaluation formula for `PaperLib.Matrix.subsystemRelaxation`. -/
@[simp, grind =]
theorem subsystemRelaxation_apply {X μ ν R : Type*} [Semiring R] [Fintype ν]
    (M : _root_.Matrix μ ν R) (F : X → ν → R) (z : X) :
    subsystemRelaxation M F z = M.mulVec (F z) := rfl

/-- Every zero of `F` is a zero of `PaperLib.Matrix.subsystemRelaxation M F`. -/
theorem subsystemRelaxation_eq_zero_of_eq_zero {X μ ν R : Type*} [Semiring R] [Fintype ν]
    (M : _root_.Matrix μ ν R) {F : X → ν → R} {z : X} (hz : F z = 0) :
    subsystemRelaxation M F z = 0 := by
  rw [subsystemRelaxation_apply, hz, _root_.Matrix.mulVec_zero]

/-- Complete-intersection null-vector chart locus
`{(x, u, v) | F x u = 0 ∧ (Jx x u).mulVec v = 0 ∧ v ∈ ℓ.affineHyperplaneChart}` over a semiring
`R` with finite vertical index `σ`. -/
@[expose]
def nullVectorChartLocus {R U Y ν σ : Type*} [Semiring R] [Zero Y] [Fintype σ]
    (F : (σ → R) → U → Y) (Jx : (σ → R) → U → _root_.Matrix ν σ R) (ℓ : (σ → R) →ₗ[R] R) :
    Set ((σ → R) × U × (σ → R)) :=
  {p | F p.1 p.2.1 = 0 ∧ (Jx p.1 p.2.1).mulVec p.2.2 = 0 ∧ p.2.2 ∈ ℓ.affineHyperplaneChart}

/-- Defining set-comprehension equation for `PaperLib.Matrix.nullVectorChartLocus`. -/
theorem nullVectorChartLocus_def {R U Y ν σ : Type*} [Semiring R] [Zero Y] [Fintype σ]
    (F : (σ → R) → U → Y) (Jx : (σ → R) → U → _root_.Matrix ν σ R) (ℓ : (σ → R) →ₗ[R] R) :
    nullVectorChartLocus F Jx ℓ =
      {p | F p.1 p.2.1 = 0 ∧ (Jx p.1 p.2.1).mulVec p.2.2 = 0 ∧ p.2.2 ∈ ℓ.affineHyperplaneChart} :=
  rfl

/-- Membership characterization for `PaperLib.Matrix.nullVectorChartLocus`. -/
@[grind =]
theorem mem_nullVectorChartLocus_iff {R U Y ν σ : Type*} [Semiring R] [Zero Y] [Fintype σ]
    (F : (σ → R) → U → Y) (Jx : (σ → R) → U → _root_.Matrix ν σ R) (ℓ : (σ → R) →ₗ[R] R)
    (p : (σ → R) × U × (σ → R)) :
    p ∈ nullVectorChartLocus F Jx ℓ ↔
      F p.1 p.2.1 = 0 ∧ (Jx p.1 p.2.1).mulVec p.2.2 = 0 ∧ ℓ p.2.2 = 1 := by
  simp only [nullVectorChartLocus_def, Set.mem_ofPred_eq, LinearMap.mem_affineHyperplaneChart_iff]

/-- Over a nontrivial semiring `R`, every triple `(x, u, v)` in
`PaperLib.Matrix.nullVectorChartLocus` has nonzero vertical null vector `v ≠ 0`. -/
theorem ne_zero_of_mem_nullVectorChartLocus {R U Y ν σ : Type*} [Semiring R] [Nontrivial R]
    [Zero Y] [Fintype σ] {F : (σ → R) → U → Y} {Jx : (σ → R) → U → _root_.Matrix ν σ R}
    {ℓ : (σ → R) →ₗ[R] R} {p : (σ → R) × U × (σ → R)}
    (hp : p ∈ nullVectorChartLocus F Jx ℓ) : p.2.2 ≠ 0 :=
  LinearMap.ne_zero_of_mem_affineHyperplaneChart ((nullVectorChartLocus_def F Jx ℓ ▸ hp).2.2)

/-- Over a division ring `k`, any zero `(x, u)` of `F` with `ℓ v ≠ 0` whose vertical kernel
condition `(Jx x u).mulVec · = 0` is preserved under left scaling of `v` by nonzero scalars lifts
via `LinearMap.projectiveChartNormalize` into `PaperLib.Matrix.nullVectorChartLocus`. -/
theorem mem_nullVectorChartLocus_of_mulVec_eq_zero_of_smul {k U Y ν σ : Type*} [DivisionRing k]
    [Zero Y] [Fintype σ] {F : (σ → k) → U → Y} {Jx : (σ → k) → U → _root_.Matrix ν σ k}
    (ℓ : (σ → k) →ₗ[k] k) {x v : σ → k} {u : U} (hF : F x u = 0)
    (hker : ∀ c : k, c ≠ 0 → (Jx x u).mulVec (c • v) = 0) (hℓ : ℓ v ≠ 0) :
    (x, u, ℓ.projectiveChartNormalize v) ∈ nullVectorChartLocus F Jx ℓ := by
  rw [nullVectorChartLocus_def, Set.mem_ofPred_eq]
  exact ⟨hF, LinearMap.projectiveChartNormalize_apply ℓ v ▸ hker (ℓ v)⁻¹ (inv_ne_zero hℓ),
    ℓ.projectiveChartNormalize_mem_affineHyperplaneChart hℓ⟩

/-- Over a field `k`, any zero `(x, u)` of `F` admitting a vertical kernel vector `v` with
`ℓ v ≠ 0` lifts via `LinearMap.projectiveChartNormalize` into
`PaperLib.Matrix.nullVectorChartLocus`. -/
theorem mem_nullVectorChartLocus_of_mulVec_eq_zero {k U Y ν σ : Type*} [Field k] [Zero Y]
    [Fintype σ] {F : (σ → k) → U → Y} {Jx : (σ → k) → U → _root_.Matrix ν σ k}
    (ℓ : (σ → k) →ₗ[k] k) {x v : σ → k} {u : U} (hF : F x u = 0)
    (hv : (Jx x u).mulVec v = 0) (hℓ : ℓ v ≠ 0) :
    (x, u, ℓ.projectiveChartNormalize v) ∈ nullVectorChartLocus F Jx ℓ :=
  mem_nullVectorChartLocus_of_mulVec_eq_zero_of_smul ℓ hF
    (fun c _ ↦ by rw [_root_.Matrix.mulVec_smul, hv, smul_zero]) hℓ

/-- Over a field `k`, if `(x, u, v)` lies in `PaperLib.Matrix.nullVectorChartLocus F Jx ℓ` and
`ℓ x = 0`, then `Jx x u` admits `v` as a non-radial kernel vector
(`HasNonRadialKernel (Jx x u) x`). -/
theorem hasNonRadialKernel_of_mem_nullVectorChartLocus {k U Y ν σ : Type*} [Field k] [Zero Y]
    [Fintype σ] {F : (σ → k) → U → Y} {Jx : (σ → k) → U → _root_.Matrix ν σ k}
    {ℓ : (σ → k) →ₗ[k] k} {p : (σ → k) × U × (σ → k)}
    (hp : p ∈ nullVectorChartLocus F Jx ℓ) (hℓx : ℓ p.1 = 0) :
    HasNonRadialKernel (Jx p.1 p.2.1) p.1 := by
  rcases (mem_nullVectorChartLocus_iff F Jx ℓ p).mp hp with ⟨-, hv, hℓv⟩
  refine ⟨p.2.2, hv, fun hmem ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h0 : ℓ p.2.2 = 0 := by rw [← hc, map_smul, hℓx, smul_zero]
  exact one_ne_zero (hℓv.symm.trans h0)

end Relaxations

section NonVacuityExamples

/-! ### Non-vacuity and sharpness checks -/

-- Positive and negative separation for `HasVerticalCriticalRank` and `HasNonRadialKernel` over `ℚ`.
example :
    let J₁ : _root_.Matrix (Fin 2) (Fin 3) ℚ := _root_.Matrix.of fun | 0, 0 => 1 | _, _ => 0
    let J₂ : _root_.Matrix (Fin 2) (Fin 3) ℚ :=
      _root_.Matrix.of fun | 0, 0 => 1 | 1, 1 => 2 | _, _ => 0
    HasVerticalCriticalRank J₁ ∧ ¬ HasVerticalCriticalRank J₂ := by
  intro J₁ J₂
  have hne₁ : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congr_fun h 1)
  have hmul₁ : J₁.mulVec ![0, 1, 0] = 0 := by
    ext i; fin_cases i <;> simp [J₁, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnr₁ : HasNonRadialKernel J₁ ![0, 1, 0] := by
    refine ⟨![0, 0, 1], ?_, fun hmem ↦ ?_⟩
    · ext i; fin_cases i <;> simp [J₁, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have h2 := congr_fun hc 2
      norm_num at h2
  have hne₂ : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congr_fun h 2)
  have hmul₂ : J₂.mulVec ![0, 0, 1] = 0 := by
    ext i; fin_cases i <;> simp [J₂, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnr₂ : ¬ HasNonRadialKernel J₂ ![0, 0, 1] := by
    rintro ⟨v, hv, hspan⟩
    apply hspan
    rw [Submodule.mem_span_singleton]
    have h0 : v 0 = 0 := by
      simpa [J₂, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hv 0
    have h1 : 2 * v 1 = 0 := by
      simpa [J₂, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hv 1
    have hv1 : v 1 = 0 := by linarith
    refine ⟨v 2, ?_⟩
    ext j
    fin_cases j <;> simp [h0, hv1]
  exact ⟨(hasVerticalCriticalRank_iff_hasNonRadialKernel J₁ hne₁ hmul₁).mpr hnr₁,
    fun h ↦ hnr₂ ((hasVerticalCriticalRank_iff_hasNonRadialKernel J₂ hne₂ hmul₂).mp h)⟩

-- Joint non-vacuity and non-tautology for `nullVectorChartLocus` over `ℚ`.
example :
    let F : (Fin 3 → ℚ) → ℚ → ℚ := fun x u ↦ x 0 - u
    let Jx : (Fin 3 → ℚ) → ℚ → _root_.Matrix (Fin 2) (Fin 3) ℚ :=
      fun _ _ ↦ _root_.Matrix.of fun | 0, 0 => 1 | _, _ => 0
    let ℓ : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (2 : Fin 3)
    (∃ p, p ∈ nullVectorChartLocus F Jx ℓ) ∧ (∃ q, q ∉ nullVectorChartLocus F Jx ℓ) := by
  intro F Jx ℓ
  refine ⟨⟨(![0, 1, 0], 0, ![0, 0, 1]), ?_⟩, ⟨(![0, 1, 0], 0, ![0, 1, 0]), ?_⟩⟩
  · rw [mem_nullVectorChartLocus_iff]
    refine ⟨by norm_num [F], ?_, by simp [ℓ]⟩
    ext i; fin_cases i <;> simp [Jx, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [mem_nullVectorChartLocus_iff]
    rintro ⟨-, -, hℓ⟩
    simp [ℓ] at hℓ

end NonVacuityExamples

end PaperLib.Matrix
