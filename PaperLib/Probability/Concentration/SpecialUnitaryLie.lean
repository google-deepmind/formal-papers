/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lie Algebra $\mathfrak{su}(m)$, Killing Form Identity, and Exponential Surjectivity

This module develops the real Frobenius (Hilbert–Schmidt) inner product geometry of the special
unitary Lie algebra $\mathfrak{su}(m)$, proves the Killing form identity
$\sum_a \|[E_a, Y]\|_{\mathrm{F}}^2 = 2 m \|Y\|_{\mathrm{F}}^2$ for any Frobenius-orthonormal
basis $\{E_a\}$ of $\mathfrak{su}(m)$, constructs the matrix exponential $\exp : \mathfrak{su}(m)
\to \mathsf{SU}(m)$ together with its surjectivity onto $\mathsf{SU}(m)$ for $m \ge 1$, and
establishes smooth coordinate differentiation of one-parameter subgroups $s \mapsto U \exp(s X)$.

## Main definitions

* `PaperLib.Probability.suFrobEquiv`: real linear equivalence identifying
  `Matrix (Fin m) (Fin m) ℂ` with `EuclideanSpace ℝ (Fin m × Fin m × Bool)` carrying the Frobenius
  inner product.
* `PaperLib.Probability.IsSUAlg`: predicate for the real Lie algebra $\mathfrak{su}(m)$ of
  skew-Hermitian traceless $m \times m$ complex matrices.
* `PaperLib.Probability.suBasis`, `PaperLib.Probability.suE`: canonical Frobenius-orthonormal basis
  of $\mathfrak{su}(m)$.
* `PaperLib.Probability.suExp`: matrix exponential map from $\mathfrak{su}(m)$ into
  `Matrix.specialUnitaryGroup (Fin m) ℂ`.

## Main results

* `PaperLib.Probability.sum_frobNormSq_lieBracket_suE`: the Killing form identity
  $\sum_a \|[E_a, Y]\|_{\mathrm{F}}^2 = 2 m \|Y\|_{\mathrm{F}}^2$ for $Y \in \mathfrak{su}(m)$.
* `PaperLib.Probability.exists_suExp_eq`: surjectivity of $\exp : \mathfrak{su}(m) \to
  \mathsf{SU}(m)$ for every $m \ge 1$.
* `PaperLib.Probability.hasDerivAt_suFrobEquiv_mul_suExp`: velocity of the one-parameter curve
  $s \mapsto U \exp(s X)$ in Frobenius Euclidean coordinates.

## References

* E. S. Meckes (2019), *The Random Matrix Theory of the Classical Compact Groups*, Cambridge Tracts
  in Mathematics 218, Cambridge University Press, Chapter 5, doi:10.1017/9781108303453.
* Shima Bab Hadiashar, Ashwin Nayak, *On the Entanglement Cost of One-Shot Compression*,
  arXiv:1905.02110 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Probability

open Matrix
open scoped ComplexOrder

/-! ### Frobenius Inner Product Equivalence and Lie Algebra $\mathfrak{su}(m)$ -/

/-- Real linear equivalence identifying `Matrix (Fin m) (Fin m) ℂ` with
`EuclideanSpace ℝ (Fin m × Fin m × Bool)` via real and imaginary parts of matrix entries. -/
noncomputable def suFrobEquiv (m : ℕ) :
    Matrix (Fin m) (Fin m) ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin m × Bool) where
  toFun A := WithLp.toLp 2 fun ⟨i, j, b⟩ ↦ if b then (A i j).re else (A i j).im
  invFun v := Matrix.of fun i j ↦ ⟨v.ofLp (i, j, true), v.ofLp (i, j, false)⟩
  map_add' A B := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  map_smul' c A := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  left_inv A := by
    ext i j
    exact Complex.eta (A i j)
  right_inv v := by
    ext ⟨i, j, b⟩
    cases b <;> simp

theorem suFrobEquiv_apply_true {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    suFrobEquiv m A (i, j, true) = (A i j).re := by rfl

theorem suFrobEquiv_apply_false {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    suFrobEquiv m A (i, j, false) = (A i j).im := by rfl

theorem suFrobEquiv_inner {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    @inner ℝ _ _ (suFrobEquiv m A) (suFrobEquiv m B) = (Aᴴ * B).trace.re := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    suFrobEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext i
    rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  ring

theorem suFrobEquiv_norm_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖suFrobEquiv m A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [suFrobEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs, sq_abs]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem suFrobEquiv_norm_sq_eq_trace {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖suFrobEquiv m A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [← real_inner_self_eq_norm_sq, suFrobEquiv_inner]

@[fun_prop]
theorem continuous_suFrobEquiv (m : ℕ) : Continuous (suFrobEquiv m) := by
  have hpi : Continuous (fun A : Matrix (Fin m) (Fin m) ℂ ↦
      fun p : Fin m × Fin m × Bool ↦ if p.2.2 then (A p.1 p.2.1).re else (A p.1 p.2.1).im) := by
    refine continuous_pi fun ⟨i, j, b⟩ ↦ ?_
    have hentry : Continuous (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    cases b
    · exact Complex.continuous_im.comp hentry
    · exact Complex.continuous_re.comp hentry
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m × Fin m × Bool ↦ ℝ)).comp hpi

@[fun_prop]
theorem continuous_suFrobEquiv_symm (m : ℕ) : Continuous (suFrobEquiv m).symm := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin m × Fin m × Bool) ↦ v.ofLp (i, j, true)) :=
    (continuous_apply (i, j, true)).comp (PiLp.continuous_ofLp 2 _)
  have h2 : Continuous (fun v : EuclideanSpace ℝ (Fin m × Fin m × Bool) ↦ v.ofLp (i, j, false)) :=
    (continuous_apply (i, j, false)).comp (PiLp.continuous_ofLp 2 _)
  have heq : (fun v : EuclideanSpace ℝ (Fin m × Fin m × Bool) ↦ ((suFrobEquiv m).symm v) i j) =
      fun v ↦ (v.ofLp (i, j, true) : ℂ) + (v.ofLp (i, j, false) : ℂ) * Complex.I := by
    funext v
    apply Complex.ext <;> simp [suFrobEquiv]
  rw [heq]
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

theorem suFrobEquiv_norm_mul_unitary_left {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖suFrobEquiv m (U * A)‖ = ‖suFrobEquiv m A‖ := by
  have hsq : ‖suFrobEquiv m (U * A)‖ ^ 2 = ‖suFrobEquiv m A‖ ^ 2 := by
    rw [suFrobEquiv_norm_sq_eq_trace, suFrobEquiv_norm_sq_eq_trace]
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]
  nlinarith [norm_nonneg (suFrobEquiv m (U * A)), norm_nonneg (suFrobEquiv m A)]

theorem suFrobEquiv_norm_mul_unitary_right {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    ‖suFrobEquiv m (A * U)‖ = ‖suFrobEquiv m A‖ := by
  have hsq : ‖suFrobEquiv m (A * U)‖ ^ 2 = ‖suFrobEquiv m A‖ ^ 2 := by
    rw [suFrobEquiv_norm_sq_eq_trace, suFrobEquiv_norm_sq_eq_trace]
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A,
      Matrix.trace_mul_comm Uᴴ, Matrix.mul_assoc, hUU, Matrix.mul_one]
  nlinarith [norm_nonneg (suFrobEquiv m (A * U)), norm_nonneg (suFrobEquiv m A)]

private lemma suFrobEquiv_norm_I_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖suFrobEquiv m (Complex.I • A)‖ = ‖suFrobEquiv m A‖ := by
  have hsq : ‖suFrobEquiv m (Complex.I • A)‖ ^ 2 = ‖suFrobEquiv m A‖ ^ 2 := by
    rw [suFrobEquiv_norm_sq, suFrobEquiv_norm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.smul_apply, Complex.norm_I]
  nlinarith [norm_nonneg (suFrobEquiv m (Complex.I • A)), norm_nonneg (suFrobEquiv m A)]

/-- Membership predicate for the real Lie algebra $\mathfrak{su}(m)$: skew-Hermitian and
traceless. -/
def IsSUAlg {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  Xᴴ = -X ∧ X.trace = 0

/-- Characterization of `IsSUAlg X` as `Xᴴ = -X ∧ X.trace = 0`. -/
theorem isSUAlg_iff {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} :
    IsSUAlg X ↔ Xᴴ = -X ∧ X.trace = 0 :=
  Iff.rfl

theorem isSUAlg_zero (m : ℕ) : IsSUAlg (0 : Matrix (Fin m) (Fin m) ℂ) :=
  ⟨by simp, by simp⟩

theorem isSUAlg_add {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℂ}
    (hX : IsSUAlg X) (hY : IsSUAlg Y) : IsSUAlg (X + Y) :=
  ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
   by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩

theorem isSUAlg_smul {m : ℕ} (c : ℝ) {X : Matrix (Fin m) (Fin m) ℂ}
    (hX : IsSUAlg X) : IsSUAlg (c • X) := by
  refine ⟨?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun hX.1 i) j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hij
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hij]
    ring
  · rw [show (c • X : Matrix (Fin m) (Fin m) ℂ) = ((c : ℂ) • X) by
      ext i j; simp [Complex.real_smul], Matrix.trace_smul, hX.2, smul_zero]

theorem isSUAlg_lieBracket {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℂ}
    (hX : IsSUAlg X) (hY : IsSUAlg Y) : IsSUAlg (X * Y - Y * X) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hX.1, hY.1]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_sub]
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

/-- The Lie algebra $\mathfrak{su}(m)$ embedded as a real subspace of `EuclideanSpace ℝ`. -/
noncomputable def suSubmodule (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m × Fin m × Bool)) where
  carrier := {v | IsSUAlg ((suFrobEquiv m).symm v)}
  zero_mem' := by simp [isSUAlg_zero]
  add_mem' {u v} hu hv := by
    change IsSUAlg ((suFrobEquiv m).symm (u + v))
    rw [map_add]
    exact isSUAlg_add hu hv
  smul_mem' c {v} hv := by
    change IsSUAlg ((suFrobEquiv m).symm (c • v))
    rw [map_smul]
    exact isSUAlg_smul c hv

/-- Membership characterization for `suSubmodule m`. -/
theorem mem_suSubmodule_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m × Fin m × Bool)} :
    v ∈ suSubmodule m ↔ IsSUAlg ((suFrobEquiv m).symm v) :=
  Iff.rfl

private noncomputable def uSubmodule (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m × Fin m × Bool)) where
  carrier := {v | ((suFrobEquiv m).symm v)ᴴ = -((suFrobEquiv m).symm v)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ((suFrobEquiv m).symm (u + v))ᴴ = -((suFrobEquiv m).symm (u + v))
    rw [map_add, Matrix.conjTranspose_add, hu, hv, neg_add]
  smul_mem' c {v} hv := by
    change ((suFrobEquiv m).symm (c • v))ᴴ = -((suFrobEquiv m).symm (c • v))
    rw [map_smul]
    ext i j
    have hij := congrFun (congrFun hv i) j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hij
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hij]
    ring

/-- Canonical Frobenius-orthonormal basis of $\mathfrak{su}(m)$. -/
noncomputable def suBasis (m : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (suSubmodule m))) ℝ (suSubmodule m) :=
  stdOrthonormalBasis ℝ (suSubmodule m)

/-- The `a`-th orthonormal basis matrix of $\mathfrak{su}(m)$. -/
noncomputable def suE (m : ℕ) (a : Fin (Module.finrank ℝ (suSubmodule m))) :
    Matrix (Fin m) (Fin m) ℂ :=
  (suFrobEquiv m).symm (suBasis m a : EuclideanSpace ℝ (Fin m × Fin m × Bool))

theorem isSUAlg_suE (m : ℕ) (a : Fin (Module.finrank ℝ (suSubmodule m))) :
    IsSUAlg (suE m a) :=
  (suBasis m a).property

theorem suFrobEquiv_suE (m : ℕ) (a : Fin (Module.finrank ℝ (suSubmodule m))) :
    suFrobEquiv m (suE m a) = (suBasis m a : EuclideanSpace ℝ (Fin m × Fin m × Bool)) :=
  (suFrobEquiv m).apply_symm_apply _

theorem frobInner_comm_skew {m : ℕ} {X Y Z : Matrix (Fin m) (Fin m) ℂ}
    (hX : IsSUAlg X) (hY : IsSUAlg Y) (hZ : IsSUAlg Z) :
    (((X * Y - Y * X)ᴴ * Z).trace).re = -(((Z * Y - Y * Z)ᴴ * X).trace).re := by
  have h1 : (X * Y - Y * X)ᴴ = -(X * Y - Y * X) := (isSUAlg_lieBracket hX hY).1
  have h2 : (Z * Y - Y * Z)ᴴ = -(Z * Y - Y * Z) := (isSUAlg_lieBracket hZ hY).1
  rw [h1, h2]
  have htr : (-(X * Y - Y * X) * Z).trace = -(-(Z * Y - Y * Z) * X).trace := by
    simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.trace_neg, Matrix.trace_sub]
    have hA : (X * Y * Z).trace = (Y * Z * X).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    have hB : (Y * X * Z).trace = (Z * Y * X).trace := by
      rw [Matrix.trace_mul_cycle]
    rw [hA, hB]
    ring
  rw [htr, Complex.neg_re]

theorem frobInner_comm_adj {m : ℕ} {X Y Z : Matrix (Fin m) (Fin m) ℂ}
    (hX : IsSUAlg X) (hY : IsSUAlg Y) :
    (((X * Y - Y * X)ᴴ * Z).trace).re = -((Yᴴ * (X * Z - Z * X)).trace).re := by
  have h1 : (X * Y - Y * X)ᴴ = -(X * Y - Y * X) := (isSUAlg_lieBracket hX hY).1
  rw [h1, hY.1]
  have htr : (-(X * Y - Y * X) * Z).trace = -((-Y) * (X * Z - Z * X)).trace := by
    simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_neg, Matrix.trace_sub]
    have hA : (X * Y * Z).trace = (Y * (Z * X)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hB : (Y * X * Z).trace = (Y * (X * Z)).trace := by
      rw [Matrix.mul_assoc]
    rw [hA, hB]
    ring
  rw [htr, Complex.neg_re]

theorem suE_expansion {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : IsSUAlg Z) :
    Z = ∑ a, ((Zᴴ * suE m a).trace.re) • suE m a := by
  let z : suSubmodule m := ⟨suFrobEquiv m Z, by
    change IsSUAlg ((suFrobEquiv m).symm (suFrobEquiv m Z))
    rwa [(suFrobEquiv m).symm_apply_apply]⟩
  have hrepr := (suBasis m).sum_repr z
  have hval := congrArg (fun w : suSubmodule m ↦ (suFrobEquiv m).symm (w : _)) hrepr
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul] at hval
  have hlhs : (suFrobEquiv m).symm (z : _) = Z := (suFrobEquiv m).symm_apply_apply Z
  rw [hlhs] at hval
  conv_lhs => rw [← hval]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcoef : ((suBasis m).repr z).ofLp a = (Zᴴ * suE m a).trace.re := by
    rw [(suBasis m).repr_apply_apply, Submodule.coe_inner, real_inner_comm]
    change @inner ℝ _ _ (suFrobEquiv m Z) (suBasis m a : _) = _
    rw [← suFrobEquiv_suE, suFrobEquiv_inner]
  rw [hcoef]
  rfl

theorem sum_sq_frobInner_suE {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : IsSUAlg Z) :
    ∑ a, ((Zᴴ * suE m a).trace.re) ^ 2 = ‖suFrobEquiv m Z‖ ^ 2 := by
  let z : suSubmodule m := ⟨suFrobEquiv m Z, by
    change IsSUAlg ((suFrobEquiv m).symm (suFrobEquiv m Z))
    rwa [(suFrobEquiv m).symm_apply_apply]⟩
  have hparseval := (suBasis m).sum_sq_norm_inner_right z
  have hnorm : ‖z‖ = ‖suFrobEquiv m Z‖ := rfl
  rw [hnorm] at hparseval
  rw [← hparseval]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, Submodule.coe_inner, real_inner_comm]
  change ((Zᴴ * suE m a).trace.re) ^ 2 = (@inner ℝ _ _ (suFrobEquiv m Z) (suBasis m a : _)) ^ 2
  rw [← suFrobEquiv_suE, suFrobEquiv_inner]

private lemma sum_sq_norm_map_orthonormalBasis_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E) (T : E →ₗ[ℝ] F) :
    ∑ a : ι₁, ‖T (b₁ a)‖ ^ 2 = ∑ c : ι₂, ‖T (b₂ c)‖ ^ 2 := by
  let bF := stdOrthonormalBasis ℝ F
  have hparseF : ∀ x : F, ‖x‖ ^ 2 = ∑ k, (@inner ℝ _ _ (bF k) x) ^ 2 := fun x ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using (bF.sum_sq_norm_inner_right x).symm
  have hparse1 : ∀ x : E, ‖x‖ ^ 2 = ∑ a : ι₁, (@inner ℝ _ _ (b₁ a) x) ^ 2 := fun x ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using (b₁.sum_sq_norm_inner_right x).symm
  have hparse2 : ∀ x : E, ‖x‖ ^ 2 = ∑ c : ι₂, (@inner ℝ _ _ (b₂ c) x) ^ 2 := fun x ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using (b₂.sum_sq_norm_inner_right x).symm
  calc ∑ a : ι₁, ‖T (b₁ a)‖ ^ 2
      = ∑ a : ι₁, ∑ k, (@inner ℝ _ _ (bF k) (T (b₁ a))) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ hparseF (T (b₁ a))
    _ = ∑ k, ∑ a : ι₁, (@inner ℝ _ _ (bF k) (T (b₁ a))) ^ 2 := Finset.sum_comm
    _ = ∑ k, ∑ c : ι₂, (@inner ℝ _ _ (bF k) (T (b₂ c))) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        let w : E := ∑ c : ι₂, (@inner ℝ _ _ (bF k) (T (b₂ c))) • b₂ c
        have hinner_w : ∀ a : ι₁, @inner ℝ _ _ (bF k) (T (b₁ a)) = @inner ℝ _ _ (b₁ a) w := by
          intro a
          have hexp : b₁ a = ∑ c : ι₂, (@inner ℝ _ _ (b₂ c) (b₁ a)) • b₂ c := by
            simpa [b₂.repr_apply_apply] using (b₂.sum_repr (b₁ a)).symm
          conv_lhs => rw [hexp, map_sum]
          simp only [map_smul, inner_sum, inner_smul_right, w]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [real_inner_comm (b₁ a) (b₂ c)]
          ring
        have hnorm_w : ‖w‖ ^ 2 = ∑ c : ι₂, (@inner ℝ _ _ (bF k) (T (b₂ c))) ^ 2 := by
          rw [hparse2 w]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hwc : @inner ℝ _ _ (b₂ c) w = @inner ℝ _ _ (bF k) (T (b₂ c)) := by
            simp only [w, inner_sum, inner_smul_right]
            rw [Finset.sum_eq_single c]
            · rw [real_inner_self_eq_norm_sq, b₂.orthonormal.1 c, one_pow, mul_one]
            · intro c' _ hc'; rw [b₂.orthonormal.2 hc'.symm, mul_zero]
            · intro hc; exact absurd (Finset.mem_univ c) hc
          rw [hwc]
        simp_rw [hinner_w]
        rw [← hparse1 w, hnorm_w]
    _ = ∑ c : ι₂, ∑ k, (@inner ℝ _ _ (bF k) (T (b₂ c))) ^ 2 := Finset.sum_comm
    _ = ∑ c : ι₂, ‖T (b₂ c)‖ ^ 2 :=
        Finset.sum_congr rfl fun c _ ↦ (hparseF (T (b₂ c))).symm

/-- **Killing Form Identity on $\mathfrak{su}(m)$**:
For every `Y ∈ su(m)`, `∑ a, ‖[suE m a, Y]‖_F² = 2 * m * ‖Y‖_F²`. -/
theorem sum_frobNormSq_lieBracket_suE {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℂ}
    (hY : IsSUAlg Y) :
    ∑ a, ‖suFrobEquiv m (suE m a * Y - Y * suE m a)‖ ^ 2 =
      2 * (m : ℝ) * ‖suFrobEquiv m Y‖ ^ 2 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hY0 : Y = 0 := by ext i; exact Fin.elim0 i
    subst hY0
    simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let E := EuclideanSpace ℝ (Fin m × Fin m × Bool)
  let T : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ suFrobEquiv m ((suFrobEquiv m).symm v * Y - Y * (suFrobEquiv m).symm v)
      map_add' := fun u v ↦ by
        simp only [map_add, Matrix.add_mul, Matrix.mul_add]
        have : (suFrobEquiv m).symm u * Y + (suFrobEquiv m).symm v * Y -
            (Y * (suFrobEquiv m).symm u + Y * (suFrobEquiv m).symm v) =
            ((suFrobEquiv m).symm u * Y - Y * (suFrobEquiv m).symm u) +
            ((suFrobEquiv m).symm v * Y - Y * (suFrobEquiv m).symm v) := by abel
        rw [this, map_add]
      map_smul' := fun c v ↦ by
        simp only [map_smul, RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub] }
  let stdB : OrthonormalBasis (Fin m × Fin m × Bool) ℝ E := EuclideanSpace.basisFun _ ℝ
  have hstd_eval : ∑ idx : Fin m × Fin m × Bool, ‖T (stdB idx)‖ ^ 2 =
      4 * (m : ℝ) * ‖suFrobEquiv m Y‖ ^ 2 := by
    have hsingle : ∀ (p q : Fin m) (b : Bool),
        (suFrobEquiv m).symm (stdB (p, q, b)) =
          Matrix.single p q (if b then (1 : ℂ) else Complex.I) := by
      intro p q b
      ext i j
      have hcoord : ∀ c : Bool, (stdB (p, q, b)).ofLp (i, j, c) =
          if (i, j, c) = (p, q, b) then (1 : ℝ) else 0 := fun c ↦ by
        change (EuclideanSpace.basisFun (Fin m × Fin m × Bool) ℝ (p, q, b)).ofLp (i, j, c) = _
        rw [EuclideanSpace.basisFun_apply]
        change (WithLp.ofLp (EuclideanSpace.single (p, q, b) (1 : ℝ))) (i, j, c) = _
        rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
      simp only [suFrobEquiv, LinearEquiv.coe_symm_mk, Matrix.of_apply, Matrix.single_apply]
      apply Complex.ext
      · simp only [hcoord true]
        cases b <;> by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq, Ne.symm]
      · simp only [hcoord false]
        cases b <;> by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq, Ne.symm]
    have hbool : ∀ (p q : Fin m),
        ‖T (stdB (p, q, true))‖ ^ 2 + ‖T (stdB (p, q, false))‖ ^ 2 =
          2 * ‖suFrobEquiv m (Matrix.single p q (1 : ℂ) * Y -
            Y * Matrix.single p q (1 : ℂ))‖ ^ 2 := by
      intro p q
      have ht : T (stdB (p, q, true)) =
          suFrobEquiv m (Matrix.single p q (1 : ℂ) * Y - Y * Matrix.single p q (1 : ℂ)) := by
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hsingle, ↓reduceIte]
      have hf : T (stdB (p, q, false)) =
          suFrobEquiv m (Complex.I • (Matrix.single p q (1 : ℂ) * Y -
            Y * Matrix.single p q (1 : ℂ))) := by
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hsingle, Bool.false_eq_true, ↓reduceIte]
        congr 1
        have hI : Matrix.single p q Complex.I = Complex.I • Matrix.single p q (1 : ℂ) := by
          ext i j; by_cases hp : i = p <;> by_cases hq : j = q <;>
            simp [Matrix.single_apply, hp, hq]
        rw [hI, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [ht, hf, suFrobEquiv_norm_I_smul]
      ring
    have hEij : ∀ p q : Fin m,
        ‖suFrobEquiv m (Matrix.single p q (1 : ℂ) * Y - Y * Matrix.single p q (1 : ℂ))‖ ^ 2 =
          (∑ j : Fin m, ‖Y q j‖ ^ 2) + (∑ i : Fin m, ‖Y i p‖ ^ 2) -
            2 * (star (Y q q) * Y p p).re := by
      intro p q
      rw [suFrobEquiv_norm_sq]
      have hentry : ∀ i j : Fin m,
          (Matrix.single p q (1 : ℂ) * Y - Y * Matrix.single p q (1 : ℂ)) i j =
            (if i = p then Y q j else 0) - (if j = q then Y i p else 0) := by
        intro i j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
        congr 1
        · rw [Finset.sum_eq_single q]
          · by_cases hi : i = p
            · subst hi; simp
            · simp [hi, Ne.symm hi]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ q) h
        · rw [Finset.sum_eq_single p]
          · by_cases hj : j = q
            · subst hj; simp
            · simp [hj, Ne.symm hj]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ p) h
      have hsq_sub : ∀ (a b : ℂ), ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * b).re := by
        intro a b
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_sub]
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
          sub_neg_eq_add, Complex.normSq_apply]
        ring
      simp_rw [hentry, hsq_sub]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin m, ∑ j : Fin m, ‖if i = p then Y q j else 0‖ ^ 2) =
          ∑ j : Fin m, ‖Y q j‖ ^ 2 := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ p) h
      have h2 : (∑ i : Fin m, ∑ j : Fin m, ‖if j = q then Y i p else 0‖ ^ 2) =
          ∑ i : Fin m, ‖Y i p‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single q]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ q) h
      have h3 : (∑ i : Fin m, ∑ j : Fin m,
          2 * (star (if i = p then Y q j else 0) * (if j = q then Y i p else 0)).re) =
          2 * (star (Y q q) * Y p p).re := by
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ q) h
        · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [h1, h2, h3]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext p
      rw [Fintype.sum_prod_type]
      arg 2; ext q
      rw [Fintype.sum_bool, hbool p q, hEij p q]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum1 : (∑ _p : Fin m, ∑ q : Fin m, ∑ j : Fin m, ‖Y q j‖ ^ 2) =
        (m : ℝ) * ‖suFrobEquiv m Y‖ ^ 2 := by
      rw [suFrobEquiv_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum2 : (∑ p : Fin m, ∑ _q : Fin m, ∑ i : Fin m, ‖Y i p‖ ^ 2) =
        (m : ℝ) * ‖suFrobEquiv m Y‖ ^ 2 := by
      rw [suFrobEquiv_norm_sq]
      calc ∑ p : Fin m, ∑ _q : Fin m, ∑ i : Fin m, ‖Y i p‖ ^ 2
          = ∑ p : Fin m, (m : ℝ) * ∑ i : Fin m, ‖Y i p‖ ^ 2 :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (m : ℝ) * ∑ p : Fin m, ∑ i : Fin m, ‖Y i p‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = (m : ℝ) * ∑ i : Fin m, ∑ p : Fin m, ‖Y i p‖ ^ 2 := by rw [Finset.sum_comm]
    have hsum3 : (∑ p : Fin m, ∑ q : Fin m, (star (Y q q) * Y p p).re) = 0 := by
      have hprod : (∑ p : Fin m, ∑ q : Fin m, (star (Y q q) * Y p p).re) =
          (star Y.trace * Y.trace).re := by
        simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul, Finset.mul_sum,
          Complex.re_sum]
      rw [hprod, hY.2, mul_zero, Complex.zero_re]
    rw [hsum1, hsum2, hsum3]
    ring
  let uB := stdOrthonormalBasis ℝ (uSubmodule m)
  have hsu_le_u : suSubmodule m ≤ uSubmodule m := fun _ hv ↦ hv.1
  let mulIMap : E ≃ₗᵢ[ℝ] E :=
    LinearIsometryEquiv.mk
      { toFun := fun v ↦ suFrobEquiv m (Complex.I • (suFrobEquiv m).symm v)
        map_add' := fun u v ↦ by simp [smul_add]
        map_smul' := fun c v ↦ by
          simp only [RingHom.id_apply]
          rw [← (suFrobEquiv m).map_smul c, (suFrobEquiv m).symm.map_smul c]
          congr 1
          ext i j
          simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
          ring
        invFun := fun v ↦ suFrobEquiv m ((-Complex.I) • (suFrobEquiv m).symm v)
        left_inv := fun v ↦ by
          simp only [LinearEquiv.symm_apply_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
            one_smul, LinearEquiv.apply_symm_apply]
        right_inv := fun v ↦ by
          simp only [LinearEquiv.symm_apply_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
            one_smul, LinearEquiv.apply_symm_apply] }
      (fun v ↦ by
        change ‖suFrobEquiv m (Complex.I • (suFrobEquiv m).symm v)‖ = ‖v‖
        rw [suFrobEquiv_norm_I_smul, LinearEquiv.apply_symm_apply])
  have hmulI_mem_perp : ∀ v : E, v ∈ uSubmodule m → mulIMap v ∈ (uSubmodule m)ᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal]
    intro w hw
    change @inner ℝ _ _ w (suFrobEquiv m (Complex.I • (suFrobEquiv m).symm v)) = 0
    have hw_eq : w = suFrobEquiv m ((suFrobEquiv m).symm w) :=
      ((suFrobEquiv m).apply_symm_apply w).symm
    rw [hw_eq, suFrobEquiv_inner]
    set A := (suFrobEquiv m).symm w
    set B := (suFrobEquiv m).symm v
    have hA : Aᴴ = -A := hw
    have hB : Bᴴ = -B := hv
    have hconj : star (Aᴴ * (Complex.I • B)).trace = -(Aᴴ * (Complex.I • B)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_I, neg_smul, hB, smul_neg, neg_neg, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.trace_mul_comm B A, Matrix.mul_smul, Matrix.trace_smul, hA, Matrix.neg_mul,
        Matrix.trace_neg, smul_neg, neg_neg]
    have hre := congrArg Complex.re hconj
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hmulI_mem_u : ∀ v : E, v ∈ (uSubmodule m)ᗮ → mulIMap v ∈ uSubmodule m := by
    intro v hv
    set A := (suFrobEquiv m).symm v
    have hskew_zero : A - Aᴴ = 0 := by
      have hmem : suFrobEquiv m (A - Aᴴ) ∈ uSubmodule m := by
        change ((suFrobEquiv m).symm (suFrobEquiv m (A - Aᴴ)))ᴴ =
          -((suFrobEquiv m).symm (suFrobEquiv m (A - Aᴴ)))
        rw [LinearEquiv.symm_apply_apply, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose]
        abel
      have horth := (Submodule.mem_orthogonal (uSubmodule m) v).mp hv (suFrobEquiv m (A - Aᴴ)) hmem
      have hinner_eq : @inner ℝ _ _ (suFrobEquiv m (A - Aᴴ)) v =
          (1 / 2 : ℝ) * ‖suFrobEquiv m (A - Aᴴ)‖ ^ 2 := by
        have hv_eq : v = suFrobEquiv m A := ((suFrobEquiv m).apply_symm_apply v).symm
        rw [hv_eq, suFrobEquiv_inner, suFrobEquiv_norm_sq_eq_trace]
        have htr : ((A - Aᴴ)ᴴ * (A - Aᴴ)).trace.re = 2 * ((A - Aᴴ)ᴴ * A).trace.re := by
          rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
          have hsym : ((A - Aᴴ)ᴴ * Aᴴ).trace.re = -((A - Aᴴ)ᴴ * A).trace.re := by
            have h1 : (A - Aᴴ)ᴴ = -(A - Aᴴ) := by
              rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]; abel
            have h2 : star (((A - Aᴴ)ᴴ * A).trace) = -((A - Aᴴ)ᴴ * Aᴴ).trace := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, h1, Matrix.neg_mul, Matrix.trace_neg,
                Matrix.trace_mul_comm Aᴴ, neg_neg]
            have hre := congrArg Complex.re h2
            simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
            linarith
          linarith
        linarith
      rw [horth] at hinner_eq
      have hnorm0 : ‖suFrobEquiv m (A - Aᴴ)‖ = 0 := by
        nlinarith [norm_nonneg (suFrobEquiv m (A - Aᴴ))]
      exact (suFrobEquiv m).injective (by simpa using norm_eq_zero.mp hnorm0)
    have hAherm : Aᴴ = A := (sub_eq_zero.mp hskew_zero).symm
    change ((suFrobEquiv m).symm (suFrobEquiv m (Complex.I • A)))ᴴ =
      -((suFrobEquiv m).symm (suFrobEquiv m (Complex.I • A)))
    rw [LinearEquiv.symm_apply_apply, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      hAherm, neg_smul]
  let d_u := Module.finrank ℝ (uSubmodule m)
  let fullVec : Fin d_u ⊕ Fin d_u → E := fun
    | Sum.inl i => (uB i : E)
    | Sum.inr i => mulIMap (uB i : E)
  have hfull_orth : Orthonormal ℝ fullVec := by
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · simp only [fullVec, Sum.inl.injEq]
      simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp uB.orthonormal i j
    · simp only [fullVec, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal (uSubmodule m) _).mp (hmulI_mem_perp _ (uB j).property) _
        (uB i).property
    · simp only [fullVec, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (uSubmodule m) _).mp (hmulI_mem_perp _ (uB i).property) _
        (uB j).property
    · simp only [fullVec, Sum.inr.injEq, mulIMap.inner_map_map]
      simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp uB.orthonormal i j
  have hfull_span : ⊤ ≤ Submodule.span ℝ (Set.range fullVec) := by
    intro v _
    obtain ⟨y, hy, w, hw_perp, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := uSubmodule m) v
    apply Submodule.add_mem
    · have h1 := uB.sum_repr ⟨y, hy⟩
      have h1' := congrArg Subtype.val h1
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1'
      rw [← h1']
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    · have hmw_u : mulIMap w ∈ uSubmodule m := hmulI_mem_u w hw_perp
      have hneg_w : w = -(mulIMap (mulIMap w)) := by
        simp only [mulIMap, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, LinearEquiv.symm_apply_apply, smul_smul, Complex.I_mul_I, neg_one_smul,
          map_neg, neg_neg, LinearEquiv.apply_symm_apply]
      rw [hneg_w]
      apply Submodule.neg_mem
      have h2 := uB.sum_repr ⟨mulIMap w, hmw_u⟩
      have h3 := congrArg (fun z : uSubmodule m ↦ mulIMap (z : E)) h2
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h3
      rw [← h3]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
  let fullB : OrthonormalBasis (Fin d_u ⊕ Fin d_u) ℝ E :=
    OrthonormalBasis.mkOfOrthogonalEqBot hfull_orth (by
      rw [Submodule.orthogonal_eq_bot_iff, eq_top_iff]; exact hfull_span)
  have hfull_eq : ∑ idx : Fin d_u ⊕ Fin d_u, ‖T (fullB idx)‖ ^ 2 =
      2 * ∑ i : Fin d_u, ‖T (uB i : E)‖ ^ 2 := by
    rw [Fintype.sum_sum_type]
    have hL : ∀ i : Fin d_u, fullB (Sum.inl i) = (uB i : E) := fun i ↦ by
      simp [fullB, fullVec]
    have hR : ∀ i : Fin d_u, ‖T (fullB (Sum.inr i))‖ ^ 2 = ‖T (uB i : E)‖ ^ 2 := fun i ↦ by
      have hcoe : fullB (Sum.inr i) = mulIMap (uB i : E) := by simp [fullB, fullVec]
      rw [hcoe]
      have hTmulI : T (mulIMap (uB i : E)) = mulIMap (T (uB i : E)) := by
        simp only [T, mulIMap, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.coe_mk,
          LinearEquiv.coe_mk, LinearEquiv.symm_apply_apply, Matrix.smul_mul, Matrix.mul_smul,
          smul_sub]
      rw [hTmulI, mulIMap.norm_map]
    simp_rw [hL, hR]
    ring
  have hu_sum : ∑ i : Fin d_u, ‖T (uB i : E)‖ ^ 2 = 2 * (m : ℝ) * ‖suFrobEquiv m Y‖ ^ 2 := by
    have hinv := sum_sq_norm_map_orthonormalBasis_eq fullB stdB T
    rw [hfull_eq, hstd_eval] at hinv
    linarith
  let e0Mat : Matrix (Fin m) (Fin m) ℂ :=
    ((Real.sqrt (m : ℝ))⁻¹ : ℝ) • (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ))
  let e0 : E := suFrobEquiv m e0Mat
  have he0_u : e0 ∈ uSubmodule m := by
    change ((suFrobEquiv m).symm (suFrobEquiv m e0Mat))ᴴ =
      -((suFrobEquiv m).symm (suFrobEquiv m e0Mat))
    rw [LinearEquiv.symm_apply_apply]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [e0Mat, Matrix.conjTranspose_apply, Complex.real_smul]
    · simp [e0Mat, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [show e0 = suFrobEquiv m e0Mat from rfl, suFrobEquiv_norm_sq]
      have hdiag : ∀ i j : Fin m, ‖e0Mat i j‖ ^ 2 = if i = j then (m : ℝ)⁻¹ else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          simp [e0Mat, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Complex.norm_I, Real.sq_sqrt (Nat.cast_nonneg m)]
        · simp [e0Mat, hij]
      simp_rw [hdiag]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm0)
    nlinarith [norm_nonneg e0]
  have he0_orth : ∀ v ∈ suSubmodule m, @inner ℝ _ _ v e0 = 0 := by
    intro v hv
    have hv_eq : v = suFrobEquiv m ((suFrobEquiv m).symm v) :=
      ((suFrobEquiv m).apply_symm_apply v).symm
    rw [hv_eq, show e0 = suFrobEquiv m e0Mat from rfl, suFrobEquiv_inner]
    have htr : (((suFrobEquiv m).symm v)ᴴ * e0Mat).trace = 0 := by
      rw [hv.1, Matrix.neg_mul, Matrix.trace_neg]
      simp only [e0Mat, Matrix.mul_smul, Matrix.mul_one,
        show ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℂ), r • M = (r : ℂ) • M from
          fun _ _ ↦ by ext i j; simp [Complex.real_smul],
        Matrix.trace_smul, hv.2, smul_zero, neg_zero]
    rw [htr, Complex.zero_re]
  have hTe0 : T e0 = 0 := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, e0, LinearEquiv.symm_apply_apply, e0Mat,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self, map_zero]
  let d_su := Module.finrank ℝ (suSubmodule m)
  let uSplitVec : Option (Fin d_su) → uSubmodule m := fun
    | none => ⟨e0, he0_u⟩
    | some a => ⟨(suBasis m a : E), hsu_le_u (suBasis m a).property⟩
  have huSplit_orth : Orthonormal ℝ uSplitVec := by
    rw [orthonormal_iff_ite]
    rintro (⟨⟩ | a) (⟨⟩ | b)
    · simp [uSplitVec, he0_norm]
    · simp only [uSplitVec, reduceCtorEq, ↓reduceIte, Submodule.coe_inner]
      rw [real_inner_comm]
      exact he0_orth _ (suBasis m b).property
    · simp only [uSplitVec, reduceCtorEq, ↓reduceIte, Submodule.coe_inner]
      exact he0_orth _ (suBasis m a).property
    · simp only [uSplitVec, Option.some.injEq, Submodule.coe_inner]
      simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp (suBasis m).orthonormal a b
  have huSplit_span : ⊤ ≤ Submodule.span ℝ (Set.range uSplitVec) := by
    rintro ⟨v, hv⟩ _
    let c : ℝ := @inner ℝ _ _ v e0
    let w : E := v - c • e0
    have hw_su : w ∈ suSubmodule m := by
      refine ⟨Submodule.sub_mem _ hv (Submodule.smul_mem _ c he0_u), ?_⟩
      have hv_skew : ((suFrobEquiv m).symm v)ᴴ = -((suFrobEquiv m).symm v) := hv
      have htr_re : (((suFrobEquiv m).symm v).trace).re = 0 := by
        have h1 : star (((suFrobEquiv m).symm v).trace) = -((suFrobEquiv m).symm v).trace := by
          rw [← Matrix.trace_conjTranspose, hv_skew, Matrix.trace_neg]
        have hre := congrArg Complex.re h1
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
        linarith
      have hc_eq : c = (((suFrobEquiv m).symm v).trace).im / Real.sqrt (m : ℝ) := by
        change @inner ℝ _ _ v e0 = _
        conv_lhs => rw [← (suFrobEquiv m).apply_symm_apply v]
        rw [show e0 = suFrobEquiv m e0Mat from rfl, suFrobEquiv_inner]
        have hprod : (((suFrobEquiv m).symm v)ᴴ * e0Mat).trace =
            (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * (-Complex.I * ((suFrobEquiv m).symm v).trace) := by
          rw [hv_skew, Matrix.neg_mul, Matrix.trace_neg]
          simp only [e0Mat, Matrix.mul_smul, Matrix.mul_one,
            show ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℂ), r • M = (r : ℂ) • M from
              fun _ _ ↦ by ext i j; simp [Complex.real_smul],
            Matrix.trace_smul, smul_eq_mul]
          ring
        rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
        ring
      have htr_e0 : e0Mat.trace = (((Real.sqrt (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
        have htr1 : e0Mat.trace =
            (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * (Complex.I * (m : ℂ)) := by
          simp only [e0Mat,
            show ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℂ), r • M = (r : ℂ) • M from
              fun _ _ ↦ by ext i j; simp [Complex.real_smul],
            Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        rw [htr1]
        have hm_ne : (Real.sqrt (m : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)).ne'
        have hsq : ((Real.sqrt (m : ℝ) : ℝ) : ℂ) ^ 2 = (m : ℂ) := by
          exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m)
        rw [← hsq, Complex.ofReal_inv]
        field_simp [hm_ne]
      change ((suFrobEquiv m).symm (v - c • e0)).trace = 0
      rw [map_sub, map_smul, Matrix.trace_sub,
        show (suFrobEquiv m).symm e0 = e0Mat from (suFrobEquiv m).symm_apply_apply _,
        show (c • e0Mat : Matrix (Fin m) (Fin m) ℂ) = ((c : ℂ) • e0Mat) by
          ext i j; simp [Complex.real_smul],
        Matrix.trace_smul, htr_e0, smul_eq_mul]
      apply Complex.ext
      · simp [htr_re]
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul,
          Complex.zero_im, hc_eq]
        have hrt_ne : Real.sqrt (m : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)).ne'
        field_simp [hrt_ne]
        ring
    have hsplit_u : (⟨v, hv⟩ : uSubmodule m) = ⟨w, hsu_le_u hw_su⟩ + c • uSplitVec none := by
      apply Subtype.ext
      change v = (v - c • e0) + c • e0
      abel
    rw [hsplit_u]
    apply Submodule.add_mem
    · have hrepr := (suBasis m).sum_repr ⟨w, hw_su⟩
      have hcast : (⟨w, hsu_le_u hw_su⟩ : uSubmodule m) =
          ∑ a : Fin d_su, ((suBasis m).repr ⟨w, hw_su⟩ a) • uSplitVec (some a) := by
        apply Subtype.ext
        have := congrArg Subtype.val hrepr
        simpa [uSplitVec, Submodule.coe_sum, Submodule.coe_smul] using this.symm
      rw [hcast]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨some a, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
  let uSplitB : OrthonormalBasis (Option (Fin d_su)) ℝ (uSubmodule m) :=
    OrthonormalBasis.mkOfOrthogonalEqBot huSplit_orth (by
      rw [Submodule.orthogonal_eq_bot_iff, eq_top_iff]; exact huSplit_span)
  have hu_inv : ∑ i : Fin d_u, ‖T (uB i : E)‖ ^ 2 =
      ∑ o : Option (Fin d_su), ‖T (uSplitB o : E)‖ ^ 2 :=
    sum_sq_norm_map_orthonormalBasis_eq uB uSplitB (T.comp (uSubmodule m).subtype)
  rw [hu_inv, Fintype.sum_option] at hu_sum
  have hnone : ‖T (uSplitB none : E)‖ ^ 2 = 0 := by
    have : (uSplitB none : E) = e0 := by simp [uSplitB, uSplitVec]
    rw [this, hTe0, norm_zero, zero_pow (by norm_num)]
  have hsome : ∀ a : Fin d_su, ‖T (uSplitB (some a) : E)‖ ^ 2 =
      ‖suFrobEquiv m (suE m a * Y - Y * suE m a)‖ ^ 2 := fun a ↦ by
    have : (uSplitB (some a) : E) = suFrobEquiv m (suE m a) := by
      simp [uSplitB, uSplitVec, suFrobEquiv_suE]
    rw [this]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]
  rw [hnone, zero_add] at hu_sum
  simp_rw [hsome] at hu_sum
  exact hu_sum

/-! ### Matrix Exponential on $\mathfrak{su}(m)$ and Surjectivity onto $SU(m)$ -/

section MatrixExpHelpers

open scoped Matrix.Norms.Operator

private lemma exp_mem_specialUnitaryGroup_aux {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    (hX : IsSUAlg X) :
    NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      hX.1, Matrix.exp_mul_exp_neg]
  · rw [Matrix.det_exp, hX.2, NormedSpace.exp_zero]

/-- Matrix exponential mapping $\mathfrak{su}(m)$ into `Matrix.specialUnitaryGroup (Fin m) ℂ`. -/
noncomputable def suExp {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (hX : IsSUAlg X) :
    Matrix.specialUnitaryGroup (Fin m) ℂ :=
  ⟨NormedSpace.exp X, exp_mem_specialUnitaryGroup_aux hX⟩

@[simp]
theorem coe_suExp {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (hX : IsSUAlg X) :
    (suExp X hX : Matrix (Fin m) (Fin m) ℂ) = NormedSpace.exp X := by
  rfl

theorem suExp_zero {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (hX : IsSUAlg X) :
    suExp ((0 : ℝ) • X) (isSUAlg_smul 0 hX) = 1 := by
  apply Subtype.ext
  change NormedSpace.exp ((0 : ℝ) • X) = 1
  simp [NormedSpace.exp_zero]

theorem suExp_add {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : IsSUAlg X) (s t : ℝ) :
    suExp ((s + t) • X) (isSUAlg_smul (s + t) hX) =
      suExp (s • X) (isSUAlg_smul s hX) * suExp (t • X) (isSUAlg_smul t hX) := by
  apply Subtype.ext
  change NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X)
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)

/-- Surjectivity of `exp : su(m) → SU(m)` for every `m ≥ 1`. -/
theorem exists_suExp_eq {m : ℕ} (hm : 0 < m) (U : Matrix.specialUnitaryGroup (Fin m) ℂ) :
    ∃ (X : Matrix (Fin m) (Fin m) ℂ) (hX : IsSUAlg X), suExp X hX = U := by
  have hU_unit : (U : Matrix (Fin m) (Fin m) ℂ) ∈ Matrix.unitaryGroup (Fin m) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup U.property
  have _ : IsStarNormal (U : Matrix (Fin m) (Fin m) ℂ) := by
    refine ⟨?_⟩
    change star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ) =
      (U : Matrix (Fin m) (Fin m) ℂ) * star (U : Matrix (Fin m) (Fin m) ℂ)
    rw [(Matrix.mem_unitaryGroup_iff').mp hU_unit, (Matrix.mem_unitaryGroup_iff).mp hU_unit]
  obtain ⟨V, hV, d, hd⟩ :=
    Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (U : Matrix (Fin m) (Fin m) ℂ)
  have hVV : V * star V = 1 := (Matrix.mem_unitaryGroup_iff).mp hV
  have hV'V : star V * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV
  have hU_eq : (U : Matrix (Fin m) (Fin m) ℂ) = V * Matrix.diagonal d * star V := by
    calc (U : Matrix (Fin m) (Fin m) ℂ)
        = (V * star V) * (U : Matrix (Fin m) (Fin m) ℂ) * (V * star V) := by
          rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (star V * (U : Matrix (Fin m) (Fin m) ℂ) * V) * star V := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d * star V := by rw [hd]
  have hd_norm : ∀ i : Fin m, ‖d i‖ = 1 := by
    intro i
    have hdiag_u : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin m) ℂ := by
      rw [← hd]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hV) hU_unit) hV
    have hmem := (Matrix.diagonal_mem_unitary).mp hdiag_u
    have h1 := congrFun (Unitary.mem_iff.mp hmem).1 i
    simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, Complex.star_def] at h1
    have hsq : ‖d i‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, Complex.ofReal_one,
        ← Complex.mul_conj, mul_comm, h1]
    nlinarith [norm_nonneg (d i)]
  have hprod_d : ∏ i : Fin m, d i = 1 := by
    rw [← Matrix.det_diagonal, ← hd, Matrix.det_mul, Matrix.det_mul,
      show (U : Matrix (Fin m) (Fin m) ℂ).det = 1 from
        (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2,
      mul_one, ← Matrix.det_mul, hV'V, Matrix.det_one]
  let θ₀ : Fin m → ℝ := fun i ↦ Complex.arg (d i)
  have hexp_θ₀ : ∀ i : Fin m, Complex.exp ((θ₀ i : ℂ) * Complex.I) = d i := fun i ↦ by
    have h := Complex.norm_mul_exp_arg_mul_I (d i)
    rw [hd_norm i, Complex.ofReal_one, one_mul] at h
    exact h
  have hsum_exp : Complex.exp (((∑ i : Fin m, θ₀ i : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simpa [hexp_θ₀] using hprod_d
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsum_exp
  have hsum_eq : ∑ i : Fin m, θ₀ i = (k : ℝ) * (2 * Real.pi) := by
    have hcast : ((k : ℂ) * (2 * ↑Real.pi * Complex.I)) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast] at hk
    have him := congrArg Complex.im hk
    simpa using him
  let i₀ : Fin m := ⟨0, hm⟩
  let θ : Fin m → ℝ := fun i ↦ if i = i₀ then θ₀ i - (k : ℝ) * (2 * Real.pi) else θ₀ i
  have hθ_sum : ∑ i : Fin m, θ i = 0 := by
    have hpt : ∀ i : Fin m, θ i = θ₀ i - (if i = i₀ then (k : ℝ) * (2 * Real.pi) else 0) := by
      intro i; by_cases hi : i = i₀ <;> simp [θ, hi]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [hsum_eq]
  have hexp_θ : ∀ i : Fin m, Complex.exp ((θ i : ℂ) * Complex.I) = d i := by
    intro i
    by_cases hi : i = i₀
    · simp only [θ, hi, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_ofNat, sub_mul, Complex.exp_sub]
      have hk1 : Complex.exp ((k : ℂ) * (2 * ↑Real.pi) * Complex.I) = 1 :=
        Complex.exp_eq_one_iff.mpr ⟨k, by ring⟩
      rw [hk1, div_one, hexp_θ₀]
    · simp only [θ, hi, ↓reduceIte, hexp_θ₀]
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i ↦ (θ i : ℂ) * Complex.I
  let X : Matrix (Fin m) (Fin m) ℂ := V * D * star V
  have hX : IsSUAlg X := by
    refine ⟨?_, ?_⟩
    · have hD : star D = -D := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [D]
        · simp [D, hij, Ne.symm hij]
      rw [← Matrix.star_eq_conjTranspose]
      simp only [X, star_mul, star_star, hD, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · rw [show X = V * D * star V from rfl, Matrix.trace_mul_cycle, hV'V, Matrix.one_mul,
        Matrix.trace_diagonal]
      simp only [← Finset.sum_mul, ← Complex.ofReal_sum, hθ_sum, Complex.ofReal_zero, zero_mul]
  refine ⟨X, hX, Subtype.ext ?_⟩
  change NormedSpace.exp X = (U : Matrix (Fin m) (Fin m) ℂ)
  let Vunit : (Matrix (Fin m) (Fin m) ℂ)ˣ := ⟨V, star V, hVV, hV'V⟩
  have hX_conj : X = (Vunit : Matrix (Fin m) (Fin m) ℂ) * D *
      (↑Vunit⁻¹ : Matrix (Fin m) (Fin m) ℂ) := rfl
  rw [hX_conj, Matrix.exp_units_conj Vunit D, hU_eq]
  congr 1; congr 1
  have hdiag_exp : NormedSpace.exp D = Matrix.diagonal d := by
    have h1 := Matrix.exp_diagonal (fun i : Fin m ↦ (θ i : ℂ) * Complex.I)
    ext i j
    by_cases hij : i = j
    · subst hij
      have htri : D.IsUpperTriangular := fun a b hab ↦ Matrix.diagonal_apply_ne _ (ne_of_gt hab)
      have hdiag := htri.exp_apply_diag i
      rw [hdiag, show D i i = (θ i : ℂ) * Complex.I by simp [D], ← Complex.exp_eq_exp_ℂ,
        Matrix.diagonal_apply_eq]
      exact hexp_θ i
    · rw [show D = Matrix.diagonal (fun i : Fin m ↦ (θ i : ℂ) * Complex.I) from rfl, h1]
      simp [hij]
  exact hdiag_exp

theorem hasDerivAt_suFrobEquiv_mul_suExp {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    {X : Matrix (Fin m) (Fin m) ℂ} (hX : IsSUAlg X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ suFrobEquiv m (U * (suExp (s • X) (isSUAlg_smul s hX) :
        Matrix (Fin m) (Fin m) ℂ)))
      (suFrobEquiv m (U * (suExp (t • X) (isSUAlg_smul t hX) :
        Matrix (Fin m) (Fin m) ℂ) * X)) t := by
  let V : Matrix (Fin m) (Fin m) ℂ :=
    U * (suExp (t • X) (isSUAlg_smul t hX) : Matrix (Fin m) (Fin m) ℂ)
  have hshift : ∀ s : ℝ,
      U * (suExp (s • X) (isSUAlg_smul s hX) : Matrix (Fin m) (Fin m) ℂ) =
        V * NormedSpace.exp ((s - t) • X) := fun s ↦ by
    have hadd : (suExp (s • X) (isSUAlg_smul s hX) : Matrix (Fin m) (Fin m) ℂ) =
        (suExp (t • X) (isSUAlg_smul t hX) : Matrix (Fin m) (Fin m) ℂ) *
          (suExp ((s - t) • X) (isSUAlg_smul (s - t) hX) : Matrix (Fin m) (Fin m) ℂ) := by
      have h := congrArg Subtype.val (suExp_add hX t (s - t))
      have hst : t + (s - t) = s := by ring
      simpa [hst] using h
    rw [hadd, Matrix.mul_assoc]
    rfl
  have hentry : ∀ i j : Fin m,
      HasDerivAt (fun s : ℝ ↦ (U * (suExp (s • X) (isSUAlg_smul s hX) :
          Matrix (Fin m) (Fin m) ℂ)) i j) ((V * X) i j) t := by
    intro i j
    have heq : (fun s : ℝ ↦ (U * (suExp (s • X) (isSUAlg_smul s hX) :
        Matrix (Fin m) (Fin m) ℂ)) i j) =
        fun s : ℝ ↦ ∑ k : Fin m, V i k * NormedSpace.exp ((s - t) • X) k j := by
      funext s; rw [hshift s, Matrix.mul_apply]
    rw [heq, Matrix.mul_apply]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h0 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • X) k j) (X k j) (t - t) := by
      simpa using Matrix.hasDerivAt_exp_smul_apply X k j (0 : ℝ)
    have hcomp := HasDerivAt.scomp (h := fun s : ℝ ↦ s - t) t h0
      ((hasDerivAt_id t).sub_const t)
    simpa using hcomp.const_mul (V i k)
  have hpi : HasDerivAt
      (fun s : ℝ ↦ (suFrobEquiv m (U * (suExp (s • X) (isSUAlg_smul s hX) :
        Matrix (Fin m) (Fin m) ℂ))).ofLp)
      (suFrobEquiv m (V * X)).ofLp t := by
    rw [hasDerivAt_pi]
    rintro ⟨i, j, b⟩
    cases b
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hentry i j)
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hentry i j)
  exact (EuclideanSpace.equiv (Fin m × Fin m × Bool) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi

end MatrixExpHelpers

/-- Continuity of the one-parameter subgroup `s ↦ suExp (s • X)` into `SU(m)` for
`X ∈ su(m)`. -/
@[fun_prop]
theorem continuous_suExp_smul {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : IsSUAlg X) :
    Continuous (fun s : ℝ ↦ suExp (s • X) (isSUAlg_smul s hX)) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun s : ℝ ↦
      suFrobEquiv m ((suExp (s • X) (isSUAlg_smul s hX) : Matrix (Fin m) (Fin m) ℂ))) := by
    have hdiff : Differentiable ℝ (fun s : ℝ ↦
        suFrobEquiv m (1 * (suExp (s • X) (isSUAlg_smul s hX) : Matrix (Fin m) (Fin m) ℂ))) :=
      fun t ↦ (hasDerivAt_suFrobEquiv_mul_suExp 1 hX t).differentiableAt
    simpa [Matrix.one_mul] using hdiff.continuous
  have h2 := (continuous_suFrobEquiv_symm m).comp h1
  exact h2.congr fun s ↦ (suFrobEquiv m).symm_apply_apply _

end PaperLib.Probability
