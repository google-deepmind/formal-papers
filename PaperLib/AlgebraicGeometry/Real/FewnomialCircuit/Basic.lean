module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Positive Orthant Fewnomial Systems, Affine Circuits, and Diagonal Reduction

This module provides the foundational layer of positive-orthant fewnomial circuit theory:
generalized polynomial systems on $\mathbb{R}_{>0}^n$, Jacobian and logarithmic Jacobian
derivatives, non-degenerate positive solutions and power-rescaling equivalences, affine
dependencies and affine circuits, Cramer affine dependencies over commutative rings, Gaussian
elimination reducing circuit systems to diagonal form, and the open positive Gale chamber.

## Main declarations

* `Fewnomial.finite_of_subtype_equiv`, `Fewnomial.ncard_eq_of_subtype_equiv`: subtype finiteness
  and `Set.ncard` transport along equivalences.
* `Fewnomial.IsPositiveVec`, `Fewnomial.realMonomial`, `Fewnomial.expVec`, `Fewnomial.logVec`,
  `Fewnomial.evalSystem`, `Fewnomial.jacobianMatrix`, `Fewnomial.logJacobianMatrix`,
  `Fewnomial.IsNondegeneratePosSol`, `Fewnomial.nondegeneratePosSolSmulEquiv`: positive orthant
  vectors, real-exponent monomials, generalized polynomial evaluation, Jacobian and logarithmic
  Jacobian matrices, non-degenerate positive solutions, and power-rescaling equivalences.
* `Fewnomial.IsAffineDependency`, `Fewnomial.IsAffineCircuit`, `Fewnomial.cramerAffineDep`,
  `Fewnomial.isUnit_det_of_linearIndependent`, `Fewnomial.diagCoeff`, `Fewnomial.diagExponents`,
  `Fewnomial.compl_col_span_eq_top_of_pos_sol`, `Fewnomial.gaussian_elimination_of_det_ne_zero`,
  `Fewnomial.gaussian_elimination_of_compl_span_eq_top`, `Fewnomial.posChamber`: affine
  dependencies and circuits, Cramer dependencies, Gaussian elimination, and the open positive Gale
  chamber.
-/

@[expose] public section

open scoped Matrix Polynomial Topology

namespace Fewnomial

/-- Transfer finiteness across an equivalence between subtypes of sets. -/
theorem finite_of_subtype_equiv {α β : Type*} {s : Set α} {t : Set β} (e : s ≃ t)
    (ht : t.Finite) : s.Finite := by
  have : Finite t := ht.to_subtype
  have : Finite s := Finite.of_equiv t e.symm
  exact Set.toFinite s

/-- Transfer `Set.ncard` equality across an equivalence between subtypes of sets. -/
theorem ncard_eq_of_subtype_equiv {α β : Type*} {s : Set α} {t : Set β} (e : s ≃ t) :
    s.ncard = t.ncard := by
  simp only [Set.ncard_def]
  exact Nat.card_congr e

/-! ### Positive orthant vectors, real monomials, and generalized polynomial systems -/

section GeneralizedPolynomialSystems

variable {n : ℕ}

/-- A vector $z \in \mathbb{R}^n$ lies in the positive orthant $\mathbb{R}_{>0}^n$ if every
coordinate is strictly positive. -/
def IsPositiveVec (z : Fin n → ℝ) : Prop :=
  ∀ j, 0 < z j

lemma isPositiveVec_def (z : Fin n → ℝ) : IsPositiveVec z ↔ ∀ j, 0 < z j := Iff.rfl

@[simp, grind =]
lemma isPositiveVec_iff {z : Fin n → ℝ} : IsPositiveVec z ↔ ∀ j, 0 < z j := Iff.rfl

/-- The positive orthant $\mathbb{R}_{>0}^n$ is an open subset of $\mathbb{R}^n$. -/
theorem isOpen_setOf_isPositiveVec : IsOpen {z : Fin n → ℝ | IsPositiveVec z} := by
  have heq : {z : Fin n → ℝ | IsPositiveVec z} = ⋂ j : Fin n, {z | 0 < z j} := by
    ext z; simp [isPositiveVec_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)

/-- Coordinatewise exponential map $\mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def expVec (u : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ Real.exp (u j)

lemma expVec_def (u : Fin n → ℝ) : expVec u = fun j ↦ Real.exp (u j) := rfl

@[simp, grind =]
lemma expVec_apply (u : Fin n → ℝ) (j : Fin n) : expVec u j = Real.exp (u j) := rfl

/-- Coordinatewise natural logarithm map $\mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def logVec (z : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ Real.log (z j)

lemma logVec_def (z : Fin n → ℝ) : logVec z = fun j ↦ Real.log (z j) := rfl

@[simp, grind =]
lemma logVec_apply (z : Fin n → ℝ) (j : Fin n) : logVec z j = Real.log (z j) := rfl

theorem isPositiveVec_expVec (u : Fin n → ℝ) : IsPositiveVec (expVec u) :=
  fun j ↦ Real.exp_pos (u j)

theorem expVec_logVec {z : Fin n → ℝ} (hz : IsPositiveVec z) : expVec (logVec z) = z := by
  ext j; exact Real.exp_log (hz j)

@[simp]
theorem logVec_expVec (u : Fin n → ℝ) : logVec (expVec u) = u := by
  ext j; exact Real.log_exp (u j)

/-- Real-exponent monomial $z^a = \prod_{j=1}^n z_j^{a_j}$ for $a, z \in \mathbb{R}^n$. -/
noncomputable def realMonomial (a z : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, z j ^ a j

lemma realMonomial_def (a z : Fin n → ℝ) : realMonomial a z = ∏ j : Fin n, z j ^ a j := rfl

@[simp, grind =]
lemma realMonomial_zero (z : Fin n → ℝ) : realMonomial 0 z = 1 := by
  simp [realMonomial_def]

@[simp]
lemma realMonomial_natCast (a : Fin n → ℕ) (z : Fin n → ℝ) :
    realMonomial (fun j ↦ (a j : ℝ)) z = ∏ j : Fin n, z j ^ a j := by
  simp [realMonomial_def, Real.rpow_natCast]

@[simp]
lemma realMonomial_intCast (a : Fin n → ℤ) (z : Fin n → ℝ) :
    realMonomial (fun j ↦ (a j : ℝ)) z = ∏ j : Fin n, z j ^ a j := by
  simp [realMonomial_def, Real.rpow_intCast]

theorem realMonomial_pos {z : Fin n → ℝ} (a : Fin n → ℝ) (hz : IsPositiveVec z) :
    0 < realMonomial a z :=
  Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hz j) (a j)

theorem realMonomial_ne_zero (a : Fin n → ℝ) {z : Fin n → ℝ} (hz : IsPositiveVec z) :
    realMonomial a z ≠ 0 :=
  (realMonomial_pos a hz).ne'

theorem realMonomial_expVec (a u : Fin n → ℝ) :
    realMonomial a (expVec u) = Real.exp (∑ j : Fin n, a j * u j) := by
  rw [realMonomial_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [expVec_apply, ← Real.exp_mul, mul_comm]

theorem log_realMonomial (a : Fin n → ℝ) {z : Fin n → ℝ} (hz : IsPositiveVec z) :
    Real.log (realMonomial a z) = ∑ j : Fin n, a j * Real.log (z j) := by
  rw [← expVec_logVec hz, realMonomial_expVec, Real.log_exp]
  simp only [logVec_apply, expVec_logVec hz]

theorem realMonomial_add (a b : Fin n → ℝ) {z : Fin n → ℝ} (hz : IsPositiveVec z) :
    realMonomial (a + b) z = realMonomial a z * realMonomial b z := by
  simp only [realMonomial_def, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ Real.rpow_add (hz j) (a j) (b j)

theorem realMonomial_sub (a b : Fin n → ℝ) {z : Fin n → ℝ} (hz : IsPositiveVec z) :
    realMonomial (a - b) z = realMonomial a z / realMonomial b z := by
  simp only [realMonomial_def, Pi.sub_apply, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ Real.rpow_sub (hz j) (a j) (b j)

theorem realMonomial_smul (r : ℝ) (a : Fin n → ℝ) {z : Fin n → ℝ} (hz : IsPositiveVec z) :
    realMonomial (r • a) z = realMonomial a z ^ r := by
  rw [← expVec_logVec hz, realMonomial_expVec, realMonomial_expVec, ← Real.exp_mul, mul_comm _ r,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem realMonomial_rpow_vec (r : ℝ) (a : Fin n → ℝ) {z : Fin n → ℝ} (hz : IsPositiveVec z) :
    realMonomial a (fun j ↦ z j ^ r) = realMonomial (r • a) z := by
  simp only [realMonomial_def, Pi.smul_apply, smul_eq_mul]
  exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_mul (hz j).le r (a j)).symm

/-- Generalized polynomial system $F_{c, w} : \mathbb{R}^n \to \mathbb{R}^n$ with $i$-th entry
$\sum_{k \in \iota} c_{i, k} z^{w_k}$. -/
noncomputable def evalSystem {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ k : ι, c i k * realMonomial (w k) z

lemma evalSystem_def {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (z : Fin n → ℝ) :
    evalSystem c w z = fun i ↦ ∑ k : ι, c i k * realMonomial (w k) z := rfl

@[simp, grind =]
lemma evalSystem_apply {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (z : Fin n → ℝ) (i : Fin n) :
    evalSystem c w z i = ∑ k : ι, c i k * realMonomial (w k) z := rfl

/-- Jacobian matrix $J(c, w, z)_{i, j} = \sum_{k \in \iota} c_{i, k} w_{k, j} z_j^{-1} z^{w_k}$. -/
noncomputable def jacobianMatrix {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ k : ι, c i k * w k j * (z j)⁻¹ * realMonomial (w k) z

lemma jacobianMatrix_def {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (z : Fin n → ℝ) :
    jacobianMatrix c w z =
      Matrix.of fun i j ↦ ∑ k : ι, c i k * w k j * (z j)⁻¹ * realMonomial (w k) z := rfl

@[simp, grind =]
lemma jacobianMatrix_apply {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (z : Fin n → ℝ) (i j : Fin n) :
    jacobianMatrix c w z i j = ∑ k : ι, c i k * w k j * (z j)⁻¹ * realMonomial (w k) z := rfl

/-- Logarithmic Jacobian matrix
$J_{\log}(c, w, u)_{i, j} = \sum_{k \in \iota} c_{i, k} w_{k, j} (\exp(u))^{w_k}$. -/
noncomputable def logJacobianMatrix {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w : ι → Fin n → ℝ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ k : ι, c i k * w k j * realMonomial (w k) (expVec u)

lemma logJacobianMatrix_def {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (u : Fin n → ℝ) :
    logJacobianMatrix c w u =
      Matrix.of fun i j ↦ ∑ k : ι, c i k * w k j * realMonomial (w k) (expVec u) := rfl

@[simp, grind =]
lemma logJacobianMatrix_apply {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (u : Fin n → ℝ) (i j : Fin n) :
    logJacobianMatrix c w u i j = ∑ k : ι, c i k * w k j * realMonomial (w k) (expVec u) := rfl

theorem jacobianMatrix_mul_diagonal {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w : ι → Fin n → ℝ) {z : Fin n → ℝ} (hz : IsPositiveVec z) :
    jacobianMatrix c w z * Matrix.diagonal z = logJacobianMatrix c w (logVec z) := by
  ext i j
  rw [Matrix.mul_diagonal, jacobianMatrix_apply, logJacobianMatrix_apply, expVec_logVec hz,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzj : z j ≠ 0 := (hz j).ne'
  field_simp [hzj]

private lemma hasFDerivAt_realMonomial_expVec (a u : Fin n → ℝ) :
    HasFDerivAt (fun v : Fin n → ℝ ↦ realMonomial a (expVec v))
      (realMonomial a (expVec u) •
        ∑ j : Fin n, a j • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) u := by
  have hlin : HasFDerivAt (fun v : Fin n → ℝ ↦ ∑ j : Fin n, a j * v j)
      (∑ j : Fin n, a j • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) u :=
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := u)).const_mul (a j)
  have hexp := (Real.hasDerivAt_exp (∑ j : Fin n, a j * u j)).comp_hasFDerivAt u hlin
  have hfun : (fun v : Fin n → ℝ ↦ realMonomial a (expVec v)) =
      (Real.exp ∘ fun v : Fin n → ℝ ↦ ∑ j : Fin n, a j * v j) := by
    ext v; exact realMonomial_expVec a v
  rw [hfun]
  refine hexp.congr_fderiv ?_
  ext v
  simp [realMonomial_expVec, Finset.mul_sum]

/-- Fréchet derivative of $u \mapsto F_{c, w}(\exp(u))$ on $\mathbb{R}^n$, represented by
`logJacobianMatrix`. -/
theorem hasFDerivAt_evalSystem_expVec {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w : ι → Fin n → ℝ) (u : Fin n → ℝ) :
    HasFDerivAt (fun v : Fin n → ℝ ↦ evalSystem c w (expVec v))
      (Matrix.mulVecLin (logJacobianMatrix c w u)).toContinuousLinearMap u := by
  refine (hasFDerivAt_pi.mpr fun i ↦
    HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hasFDerivAt_realMonomial_expVec (w k) u).const_mul (c i k)).congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, logJacobianMatrix_apply, smul_eq_mul]
  calc ∑ x : ι, c i x * (realMonomial (w x) (expVec u) * ∑ j : Fin n, w x j * v j)
      = ∑ x : ι, ∑ j : Fin n, c i x * w x j * realMonomial (w x) (expVec u) * v j :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext j; ring
    _ = ∑ j : Fin n, (∑ k : ι, c i k * w k j * realMonomial (w k) (expVec u)) * v j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm

/-- Fréchet derivative of `evalSystem` at any positive orthant point $z \in \mathbb{R}_{>0}^n$,
represented by `jacobianMatrix`. -/
theorem hasFDerivAt_evalSystem {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    {z : Fin n → ℝ} (hz : IsPositiveVec z) :
    HasFDerivAt (evalSystem c w)
      (Matrix.mulVecLin (jacobianMatrix c w z)).toContinuousLinearMap z := by
  have hlog : HasFDerivAt logVec
      (Matrix.mulVecLin (Matrix.diagonal fun j ↦ (z j)⁻¹)).toContinuousLinearMap z := by
    refine (hasFDerivAt_pi.mpr fun j ↦
      (Real.hasDerivAt_log (hz j).ne').comp_hasFDerivAt z
        ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := z))).congr_fderiv ?_
    ext v j
    simp [Matrix.mulVec_diagonal, mul_comm]
  have hcomp := (hasFDerivAt_evalSystem_expVec c w (logVec z)).comp z hlog
  have hev : (fun y : Fin n → ℝ ↦ evalSystem c w (expVec (logVec y))) =ᶠ[𝓝 z] evalSystem c w := by
    filter_upwards [isOpen_setOf_isPositiveVec.mem_nhds hz] with y hy
    simp [expVec_logVec hy]
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  congr 1
  have hmul := jacobianMatrix_mul_diagonal c w hz
  have hinv : Matrix.diagonal z * Matrix.diagonal (fun j ↦ (z j)⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hz i).ne']
    · simp [hij]
  calc logJacobianMatrix c w (logVec z) * Matrix.diagonal (fun j ↦ (z j)⁻¹)
      = jacobianMatrix c w z * (Matrix.diagonal z * Matrix.diagonal (fun j ↦ (z j)⁻¹)) := by
        rw [← hmul, Matrix.mul_assoc]
    _ = jacobianMatrix c w z := by rw [hinv, Matrix.mul_one]

/-- A point $z \in \mathbb{R}_{>0}^n$ is a non-degenerate positive solution of $(c, w)$ if
$z \in \mathbb{R}_{>0}^n$, $F_{c, w}(z) = 0$, and $\det J(c, w, z) \neq 0$. -/
def IsNondegeneratePosSol {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (z : Fin n → ℝ) : Prop :=
  IsPositiveVec z ∧ evalSystem c w z = 0 ∧ (jacobianMatrix c w z).det ≠ 0

lemma isNondegeneratePosSol_def {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ) (w : ι → Fin n → ℝ)
    (z : Fin n → ℝ) :
    IsNondegeneratePosSol c w z ↔
      IsPositiveVec z ∧ evalSystem c w z = 0 ∧ (jacobianMatrix c w z).det ≠ 0 := Iff.rfl

@[simp, grind =]
lemma isNondegeneratePosSol_iff {ι : Type*} [Fintype ι] {c : Fin n → ι → ℝ} {w : ι → Fin n → ℝ}
    {z : Fin n → ℝ} :
    IsNondegeneratePosSol c w z ↔
      IsPositiveVec z ∧ evalSystem c w z = 0 ∧ (jacobianMatrix c w z).det ≠ 0 := Iff.rfl

/-- Characterization of `IsNondegeneratePosSol` via `logJacobianMatrix` at `logVec z`. -/
theorem isNondegeneratePosSol_iff_logJacobianMatrix {ι : Type*} [Fintype ι] {c : Fin n → ι → ℝ}
    {w : ι → Fin n → ℝ} {z : Fin n → ℝ} :
    IsNondegeneratePosSol c w z ↔
      IsPositiveVec z ∧ evalSystem c w z = 0 ∧ (logJacobianMatrix c w (logVec z)).det ≠ 0 := by
  refine and_congr_right fun hz ↦ and_congr_right fun _ ↦ ?_
  have hdet : (logJacobianMatrix c w (logVec z)).det =
      (jacobianMatrix c w z).det * ∏ j : Fin n, z j := by
    rw [← jacobianMatrix_mul_diagonal c w hz, Matrix.det_mul, Matrix.det_diagonal]
  rw [hdet]
  have hprod : (∏ j : Fin n, z j) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ hz j).ne'
  exact ⟨fun h ↦ mul_ne_zero h hprod, fun h ↦ left_ne_zero_of_mul h⟩

/-- Characterization of `IsNondegeneratePosSol` via bijectivity of the Fréchet derivative. -/
theorem isNondegeneratePosSol_iff_bijective_fderiv {ι : Type*} [Fintype ι] {c : Fin n → ι → ℝ}
    {w : ι → Fin n → ℝ} {z : Fin n → ℝ} :
    IsNondegeneratePosSol c w z ↔
      IsPositiveVec z ∧ evalSystem c w z = 0 ∧
        Function.Bijective (fderiv ℝ (evalSystem c w) z) := by
  refine and_congr_right fun hz ↦ and_congr_right fun _ ↦ ?_
  rw [(hasFDerivAt_evalSystem c w hz).fderiv]
  let L : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := Matrix.mulVecLin (jacobianMatrix c w z)
  change (jacobianMatrix c w z).det ≠ 0 ↔ Function.Bijective L
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  exact ⟨fun hinj ↦ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩, fun hbij ↦ hbij.1⟩

/-- Any coefficient matrix $c : \mathrm{Fin}\, n \to \iota \to \mathbb{R}$ admitting a
non-degenerate positive solution has full row rank $n$. -/
theorem IsNondegeneratePosSol.rank_eq {ι : Type*} [Fintype ι] {c : Fin n → ι → ℝ}
    {w : ι → Fin n → ℝ} {z : Fin n → ℝ} (hz : IsNondegeneratePosSol c w z) :
    Matrix.rank c = n := by
  classical
  rcases isNondegeneratePosSol_iff_logJacobianMatrix.mp hz with ⟨hpos, _, hdet⟩
  let C : Matrix (Fin n) ι ℝ := Matrix.of c
  let W : Matrix ι (Fin n) ℝ := Matrix.of fun k j ↦ w k j * realMonomial (w k) z
  have hJ : logJacobianMatrix c w (logVec z) = C * W := by
    ext i j
    simp only [logJacobianMatrix_apply, expVec_logVec hpos, Matrix.mul_apply, C, W, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrank_J : (logJacobianMatrix c w (logVec z)).rank = n := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hle1 : (C * W).rank ≤ C.rank := Matrix.rank_mul_le_left C W
  have hle2 : C.rank ≤ n := by
    simpa using Matrix.rank_le_card_height C
  rw [hJ] at hrank_J
  change C.rank = n
  omega

/-- Translating all exponent vectors by a common vector $v \in \mathbb{R}^n$ preserves
`IsNondegeneratePosSol` at every $z \in \mathbb{R}_{>0}^n$. -/
theorem isNondegeneratePosSol_add_const_iff {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w : ι → Fin n → ℝ) (v z : Fin n → ℝ) :
    IsNondegeneratePosSol c (fun k ↦ w k + v) z ↔ IsNondegeneratePosSol c w z := by
  rw [isNondegeneratePosSol_iff_logJacobianMatrix, isNondegeneratePosSol_iff_logJacobianMatrix]
  refine and_congr_right fun hz ↦ ?_
  have hmon_ne : realMonomial v z ≠ 0 := realMonomial_ne_zero v hz
  have heval : evalSystem c (fun k ↦ w k + v) z = realMonomial v z • evalSystem c w z := by
    ext i
    simp only [evalSystem_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [realMonomial_add (w k) v hz]; ring
  have hsol_iff : evalSystem c (fun k ↦ w k + v) z = 0 ↔ evalSystem c w z = 0 := by
    rw [heval, smul_eq_zero, or_iff_right hmon_ne]
  have hJ_of_sol : evalSystem c w z = 0 →
      logJacobianMatrix c (fun k ↦ w k + v) (logVec z) =
        realMonomial v z • logJacobianMatrix c w (logVec z) := fun hsol ↦ by
    ext i j
    simp only [logJacobianMatrix_apply, expVec_logVec hz, Pi.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    have hrow0 : ∑ k : ι, c i k * realMonomial (w k) z = 0 := by
      simpa [evalSystem_apply] using congr_fun hsol i
    calc ∑ k : ι, c i k * (w k j + v j) * realMonomial (w k + v) z
        = realMonomial v z * ∑ k : ι, c i k * w k j * realMonomial (w k) z +
            realMonomial v z * v j * ∑ k : ι, c i k * realMonomial (w k) z := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [realMonomial_add (w k) v hz]; ring
      _ = ∑ k : ι, realMonomial v z * (c i k * w k j * realMonomial (w k) z) := by
          rw [hrow0, mul_zero, add_zero, Finset.mul_sum]
  constructor
  · rintro ⟨hs, hd⟩
    have hsol := hsol_iff.mp hs
    rw [hJ_of_sol hsol, Matrix.det_smul, Fintype.card_fin] at hd
    exact ⟨hsol, right_ne_zero_of_mul hd⟩
  · rintro ⟨hsol, hd⟩
    refine ⟨hsol_iff.mpr hsol, ?_⟩
    rw [hJ_of_sol hsol, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n hmon_ne) hd

lemma isNondegeneratePosSol_rpow_iff {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w : ι → Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) {z : Fin n → ℝ} (hz : IsPositiveVec z) :
    IsNondegeneratePosSol c (r • w) z ↔ IsNondegeneratePosSol c w (fun j ↦ z j ^ r) := by
  have hzr : IsPositiveVec (fun j ↦ z j ^ r) := fun j ↦ Real.rpow_pos_of_pos (hz j) r
  rw [isNondegeneratePosSol_iff_logJacobianMatrix, isNondegeneratePosSol_iff_logJacobianMatrix]
  have heval : evalSystem c (r • w) z = evalSystem c w (fun j ↦ z j ^ r) := by
    ext i
    simp only [evalSystem_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← realMonomial_rpow_vec r (w k) hz]
  have hJ : logJacobianMatrix c (r • w) (logVec z) =
      r • logJacobianMatrix c w (logVec (fun j ↦ z j ^ r)) := by
    ext i j
    simp only [logJacobianMatrix_apply, expVec_logVec hz, expVec_logVec hzr, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← realMonomial_rpow_vec r (w k) hz]; ring
  rw [heval, hJ, Matrix.det_smul, Fintype.card_fin]
  have hr_pow : r ^ n ≠ 0 := pow_ne_zero n hr
  exact ⟨fun ⟨_, hs, hd⟩ ↦ ⟨hzr, hs, right_ne_zero_of_mul hd⟩,
    fun ⟨_, hs, hd⟩ ↦ ⟨hz, hs, mul_ne_zero hr_pow hd⟩⟩

/-- Nonzero scalar rescaling $r \cdot w$ of the exponent configuration induces an explicit power
bijection $z \mapsto (z_j^r)_j$ between non-degenerate positive solutions of $(c, r \cdot w)$ and
$(c, w)$. -/
noncomputable def nondegeneratePosSolSmulEquiv {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w : ι → Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) :
    {z : Fin n → ℝ // IsNondegeneratePosSol c (r • w) z} ≃
      {z : Fin n → ℝ // IsNondegeneratePosSol c w z} where
  toFun z := ⟨fun j ↦ z.val j ^ r,
    (isNondegeneratePosSol_rpow_iff c w hr
      (isNondegeneratePosSol_iff.mp z.property).1).mp z.property⟩
  invFun z := ⟨fun j ↦ z.val j ^ r⁻¹, by
    have hz_pos : IsPositiveVec z.val := (isNondegeneratePosSol_iff.mp z.property).1
    have hzr : IsPositiveVec (fun j ↦ z.val j ^ r⁻¹) :=
      fun j ↦ Real.rpow_pos_of_pos (hz_pos j) r⁻¹
    refine (isNondegeneratePosSol_rpow_iff c w hr hzr).mpr ?_
    convert z.property using 1
    ext j
    rw [← Real.rpow_mul (hz_pos j).le, inv_mul_cancel₀ hr, Real.rpow_one]⟩
  left_inv z := Subtype.ext <| funext fun j ↦ by
    have hz_pos : IsPositiveVec z.val := (isNondegeneratePosSol_iff.mp z.property).1
    dsimp only
    rw [← Real.rpow_mul (hz_pos j).le, mul_inv_cancel₀ hr, Real.rpow_one]
  right_inv z := Subtype.ext <| funext fun j ↦ by
    have hz_pos : IsPositiveVec z.val := (isNondegeneratePosSol_iff.mp z.property).1
    dsimp only
    rw [← Real.rpow_mul (hz_pos j).le, inv_mul_cancel₀ hr, Real.rpow_one]

@[simp]
theorem coe_nondegeneratePosSolSmulEquiv_apply {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w : ι → Fin n → ℝ) {r : ℝ} (hr : r ≠ 0)
    (z : {z : Fin n → ℝ // IsNondegeneratePosSol c (r • w) z}) :
    ((nondegeneratePosSolSmulEquiv c w hr z :
      {z : Fin n → ℝ // IsNondegeneratePosSol c w z}) : Fin n → ℝ) = fun j ↦ z.val j ^ r := rfl

@[simp]
theorem coe_nondegeneratePosSolSmulEquiv_symm_apply {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w : ι → Fin n → ℝ) {r : ℝ} (hr : r ≠ 0)
    (z : {z : Fin n → ℝ // IsNondegeneratePosSol c w z}) :
    (((nondegeneratePosSolSmulEquiv c w hr).symm z :
      {z : Fin n → ℝ // IsNondegeneratePosSol c (r • w) z}) : Fin n → ℝ) =
      fun j ↦ z.val j ^ r⁻¹ := rfl

end GeneralizedPolynomialSystems

/-! ### Affine dependencies, affine circuits, Cramer dependencies, and Gaussian elimination -/

section AffineCircuits

variable {n : ℕ}

/-- A weight vector $\mu : \iota \to \mathbb{R}$ is an *affine dependency* of a point family
$w : \iota \to \mathbb{R}^n$ if $\sum_k \mu_k w_k = 0$ and $\sum_k \mu_k = 0$. -/
def IsAffineDependency {ι : Type*} [Fintype ι] (w : ι → Fin n → ℝ) (μ : ι → ℝ) : Prop :=
  (∑ k : ι, μ k • w k = 0) ∧ (∑ k : ι, μ k = 0)

lemma isAffineDependency_def {ι : Type*} [Fintype ι] (w : ι → Fin n → ℝ) (μ : ι → ℝ) :
    IsAffineDependency w μ ↔ (∑ k : ι, μ k • w k = 0) ∧ (∑ k : ι, μ k = 0) := Iff.rfl

@[simp, grind =]
lemma isAffineDependency_iff {ι : Type*} [Fintype ι] {w : ι → Fin n → ℝ} {μ : ι → ℝ} :
    IsAffineDependency w μ ↔ (∑ k : ι, μ k • w k = 0) ∧ (∑ k : ι, μ k = 0) := Iff.rfl

/-- A point configuration $w : \iota \to \mathbb{R}^n$ is an *affine circuit* if it admits a
nonzero affine dependency while every proper subconfiguration is affinely independent over
$\mathbb{R}$. -/
def IsAffineCircuit {ι : Type*} [Fintype ι] (w : ι → Fin n → ℝ) : Prop :=
  (∃ μ : ι → ℝ, μ ≠ 0 ∧ IsAffineDependency w μ) ∧
    ∀ s : Set ι, s ≠ Set.univ → AffineIndependent ℝ (fun k : s ↦ w k.val)

lemma isAffineCircuit_def {ι : Type*} [Fintype ι] (w : ι → Fin n → ℝ) :
    IsAffineCircuit w ↔
      (∃ μ : ι → ℝ, μ ≠ 0 ∧ IsAffineDependency w μ) ∧
        ∀ s : Set ι, s ≠ Set.univ → AffineIndependent ℝ (fun k : s ↦ w k.val) := Iff.rfl

@[simp, grind =]
lemma isAffineCircuit_iff {ι : Type*} [Fintype ι] {w : ι → Fin n → ℝ} :
    IsAffineCircuit w ↔
      (∃ μ : ι → ℝ, μ ≠ 0 ∧ IsAffineDependency w μ) ∧
        ∀ s : Set ι, s ≠ Set.univ → AffineIndependent ℝ (fun k : s ↦ w k.val) := Iff.rfl

/-- Characterization of affine independence of a finite family via vanishing of affine
dependencies. -/
theorem affineIndependent_iff_forall_isAffineDependency_eq_zero {ι : Type*} [Fintype ι]
    (w : ι → Fin n → ℝ) :
    AffineIndependent ℝ w ↔ ∀ μ : ι → ℝ, IsAffineDependency w μ → μ = 0 := by
  classical
  constructor
  · intro h μ hμ
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      have hli := (affineIndependent_iff_linearIndependent_vsub ℝ w i₀).mp h
      rw [Fintype.linearIndependent_iff] at hli
      have hcomb : ∑ x : {k : ι // k ≠ i₀}, μ x.val • (w x.val -ᵥ w i₀) = 0 := by
        have hsub : ∑ k : ι, μ k • (w k - w i₀) = 0 := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hμ.1, hμ.2, zero_smul,
            sub_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), sub_self, smul_zero, zero_add] at hsub
        have hst : ∑ k ∈ Finset.univ.erase i₀, μ k • (w k - w i₀) =
            ∑ x : {k : ι // k ≠ i₀}, μ x.val • (w x.val - w i₀) :=
          Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp) (fun k ↦ μ k • (w k - w i₀))
        simpa [vsub_eq_sub] using hst.symm.trans hsub
      have hzero : ∀ x : {k : ι // k ≠ i₀}, μ x.val = 0 := fun x ↦ hli (fun y ↦ μ y.val) hcomb x
      have hi₀ : μ i₀ = 0 := by
        have hsum := hμ.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
        have her : ∑ x ∈ Finset.univ.erase i₀, μ x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ hzero ⟨x, (Finset.mem_erase.mp hx).1⟩
        linarith
      ext k
      by_cases hk : k = i₀
      · exact hk ▸ hi₀
      · exact hzero ⟨k, hk⟩
    · ext k; exact (hne ⟨k⟩).elim
  · intro h
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      rw [affineIndependent_iff_linearIndependent_vsub ℝ w i₀, Fintype.linearIndependent_iff]
      intro α hα x
      let ν : ι → ℝ := fun k ↦ if hk : k = i₀ then -∑ y : {j : ι // j ≠ i₀}, α y else α ⟨k, hk⟩
      have hν_sum : ∑ k : ι, ν k = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have her : ∑ k ∈ Finset.univ.erase i₀, ν k = ∑ y : {j : ι // j ≠ i₀}, α y := by
          have hst : ∑ k ∈ Finset.univ.erase i₀, ν k = ∑ y : {j : ι // j ≠ i₀}, ν y.val :=
            Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp) ν
          rw [hst]
          exact Finset.sum_congr rfl fun y _ ↦ by simp [ν, y.property]
        rw [her]; simp [ν]
      have hν_vec : ∑ k : ι, ν k • w k = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have her : ∑ k ∈ Finset.univ.erase i₀, ν k • w k =
            ∑ y : {j : ι // j ≠ i₀}, α y • w y.val := by
          have hst : ∑ k ∈ Finset.univ.erase i₀, ν k • w k =
              ∑ y : {j : ι // j ≠ i₀}, ν y.val • w y.val :=
            Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp) (fun k ↦ ν k • w k)
          rw [hst]
          exact Finset.sum_congr rfl fun y _ ↦ by simp [ν, y.property]
        rw [her]
        simp only [ν, ↓reduceDIte, neg_smul, Finset.sum_smul]
        have hα' : ∑ y : {j : ι // j ≠ i₀}, α y • w y.val -
            ∑ y : {j : ι // j ≠ i₀}, α y • w i₀ = 0 := by
          simpa [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib] using hα
        rw [← sub_eq_neg_add]; exact hα'
      have hν0 := h ν ⟨hν_vec, hν_sum⟩
      have hx0 := congr_fun hν0 x.val
      simpa [ν, x.property] using hx0
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      exact affineIndependent_of_subsingleton ℝ w

/-- A square matrix over a field whose rows are linearly independent has unit determinant. -/
theorem isUnit_det_of_linearIndependent {m : Type*} [Fintype m] [DecidableEq m]
    {K : Type*} [Field K] {v : m → m → K} (hv : LinearIndependent K v) :
    IsUnit (Matrix.of v).det := by
  have hcol : LinearIndependent K (Matrix.of v)ᵀ.col := hv
  rw [← Matrix.mulVec_injective_iff, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] at hcol
  exact hcol

private lemma linearIndependent_snoc_one_iff_affineIndependent {ι : Type*} [Finite ι]
    (w : ι → Fin n → ℝ) :
    LinearIndependent ℝ (fun k : ι ↦ Fin.snoc (α := fun _ ↦ ℝ) (w k) 1) ↔
      AffineIndependent ℝ w := by
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff, affineIndependent_iff_forall_isAffineDependency_eq_zero]
  constructor
  · intro h μ hμ
    ext k
    refine h μ ?_ k
    ext j
    refine Fin.lastCases ?_ (fun m ↦ ?_) j
    · simpa [Finset.sum_apply, Pi.smul_apply] using hμ.2
    · simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hμ.1 m
  · intro h μ hμ k
    have hdep : IsAffineDependency w μ := by
      refine ⟨?_, ?_⟩
      · ext m; simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hμ m.castSucc
      · simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hμ (Fin.last n)
    exact congr_fun (h μ hdep) k

/-- Over any commutative ring $R$, the canonical Cramer affine dependency of $n + 2$ points in
$R^n$: its $k$-th entry is $(-1)^k \det M_k$, where $M_k$ is the $(n + 1) \times (n + 1)$
homogeneous matrix with row $k$ deleted. -/
def cramerAffineDep {R : Type*} [CommRing R] (w : Fin (n + 2) → Fin n → R) (k : Fin (n + 2)) : R :=
  (-1 : R) ^ (k : ℕ) *
    (Matrix.of fun i : Fin (n + 1) ↦ Fin.snoc (α := fun _ ↦ R) (w (k.succAbove i)) 1).det

lemma cramerAffineDep_def {R : Type*} [CommRing R] (w : Fin (n + 2) → Fin n → R) :
    cramerAffineDep w = fun k : Fin (n + 2) ↦ (-1 : R) ^ (k : ℕ) *
      (Matrix.of fun i : Fin (n + 1) ↦ Fin.snoc (α := fun _ ↦ R) (w (k.succAbove i)) 1).det := rfl

@[simp, grind =]
lemma cramerAffineDep_apply {R : Type*} [CommRing R] (w : Fin (n + 2) → Fin n → R)
    (k : Fin (n + 2)) :
    cramerAffineDep w k = (-1 : R) ^ (k : ℕ) *
      (Matrix.of fun i : Fin (n + 1) ↦ Fin.snoc (α := fun _ ↦ R) (w (k.succAbove i)) 1).det := rfl

/-- Ring homomorphisms commute with `cramerAffineDep`. -/
theorem map_cramerAffineDep {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (w : Fin (n + 2) → Fin n → R) (k : Fin (n + 2)) :
    f (cramerAffineDep w k) = cramerAffineDep (fun i j ↦ f (w i j)) k := by
  simp only [cramerAffineDep_apply, map_mul, map_pow, map_neg, map_one, RingHom.map_det,
    RingHom.mapMatrix_apply]
  congr 2
  ext i j
  refine Fin.lastCases ?_ (fun m ↦ ?_) j <;> simp

private lemma cramerAffineDep_dot_snoc {R : Type*} [CommRing R] (w : Fin (n + 2) → Fin n → R)
    (c : Fin (n + 1)) :
    ∑ k : Fin (n + 2), cramerAffineDep w k * Fin.snoc (α := fun _ ↦ R) (w k) 1 c = 0 := by
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.of fun k j ↦
    Fin.cases (Fin.snoc (α := fun _ ↦ R) (w k) 1 c)
      (fun j' ↦ Fin.snoc (α := fun _ ↦ R) (w k) 1 j') j
  have hdet0 : M.det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := 0) (j := c.succ) (Fin.succ_ne_zero c).symm fun k ↦ ?_
    simp [M]
  rw [Matrix.det_succ_column_zero] at hdet0
  have hterm : ∀ k : Fin (n + 2),
      (-1 : R) ^ (k : ℕ) * M k 0 * (M.submatrix k.succAbove Fin.succ).det =
        cramerAffineDep w k * Fin.snoc (α := fun _ ↦ R) (w k) 1 c := fun k ↦ by
    have hsub : M.submatrix k.succAbove Fin.succ =
        Matrix.of fun i : Fin (n + 1) ↦ Fin.snoc (α := fun _ ↦ R) (w (k.succAbove i)) 1 := by
      ext i j; simp [M]
    rw [hsub, cramerAffineDep_apply]
    simp only [M, Matrix.of_apply, Fin.cases_zero]
    ring
  simpa [hterm] using hdet0

/-- The sum of the entries of `cramerAffineDep w` vanishes identically over any commutative ring. -/
theorem cramerAffineDep_sum_eq_zero {R : Type*} [CommRing R] (w : Fin (n + 2) → Fin n → R) :
    ∑ k : Fin (n + 2), cramerAffineDep w k = 0 := by
  simpa using cramerAffineDep_dot_snoc w (Fin.last n)

/-- The weighted vector sum $\sum_k \mathrm{cramerAffineDep}(w)_k \cdot w_k$ vanishes identically
over any commutative ring. -/
theorem cramerAffineDep_smul_sum_eq_zero {R : Type*} [CommRing R] (w : Fin (n + 2) → Fin n → R) :
    ∑ k : Fin (n + 2), cramerAffineDep w k • w k = 0 := by
  ext m
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using cramerAffineDep_dot_snoc w m.castSucc

/-- Over $\mathbb{R}$, `cramerAffineDep w` is always an affine dependency of $w$. -/
theorem isAffineDependency_cramerAffineDep (w : Fin (n + 2) → Fin n → ℝ) :
    IsAffineDependency w (cramerAffineDep w) :=
  ⟨cramerAffineDep_smul_sum_eq_zero w, cramerAffineDep_sum_eq_zero w⟩

/-- Every $(n + 2)$-point configuration in $\mathbb{R}^n$ admits a nonzero affine dependency. -/
theorem exists_ne_zero_isAffineDependency (w : Fin (n + 2) → Fin n → ℝ) :
    ∃ μ : Fin (n + 2) → ℝ, μ ≠ 0 ∧ IsAffineDependency w μ := by
  have hnot_li :
      ¬ LinearIndependent ℝ (fun k : Fin (n + 2) ↦ Fin.snoc (α := fun _ ↦ ℝ) (w k) 1) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard
    omega
  rw [linearIndependent_snoc_one_iff_affineIndependent,
    affineIndependent_iff_forall_isAffineDependency_eq_zero] at hnot_li
  push Not at hnot_li
  rcases hnot_li with ⟨μ, hdep, hne⟩
  exact ⟨μ, hne, hdep⟩

/-- Any proper subset of an affine circuit obtained by deleting one index $p$ is affinely
independent. -/
theorem IsAffineCircuit.affineIndependent_subtype_ne {ι : Type*} [Fintype ι]
    {w : ι → Fin n → ℝ} (hw : IsAffineCircuit w) (p : ι) :
    AffineIndependent ℝ (fun k : {k : ι // k ≠ p} ↦ w k.val) :=
  hw.2 {k | k ≠ p} fun h ↦ by
    have : p ∈ ({k : ι | k ≠ p} : Set ι) := h.symm ▸ Set.mem_univ p
    exact this rfl

/-- On an affine circuit, every nonzero affine dependency has all entries nonzero. -/
theorem IsAffineCircuit.ne_zero_of_isAffineDependency {ι : Type*} [Fintype ι]
    {w : ι → Fin n → ℝ} (hw : IsAffineCircuit w) {μ : ι → ℝ} (hμ_ne : μ ≠ 0)
    (hμ_dep : IsAffineDependency w μ) (k : ι) : μ k ≠ 0 := by
  classical
  intro hk0
  have hind := hw.affineIndependent_subtype_ne k
  rw [affineIndependent_iff_forall_isAffineDependency_eq_zero] at hind
  let μ' : {j : ι // j ≠ k} → ℝ := fun j ↦ μ j.val
  have hsum_sub : ∀ {M : Type} [AddCommMonoid M] (f : ι → M), f k = 0 →
      (∑ j : {j : ι // j ≠ k}, f j.val) = ∑ j : ι, f j := fun f hfk ↦ by
    rw [← Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ Finset.mem_erase.trans (by simp)) f,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hfk, zero_add]
  have hdep' : IsAffineDependency (fun j : {j : ι // j ≠ k} ↦ w j.val) μ' :=
    ⟨(hsum_sub (fun j ↦ μ j • w j) (by simp [hk0])).trans hμ_dep.1,
      (hsum_sub μ hk0).trans hμ_dep.2⟩
  have hμ'0 := hind μ' hdep'
  apply hμ_ne
  ext j
  by_cases hj : j = k
  · exact hj ▸ hk0
  · exact congr_fun hμ'0 ⟨j, hj⟩

/-- Deleting two distinct points $p \neq q$ from an affine circuit and shifting by $w_p$ yields
linearly independent vectors. -/
theorem IsAffineCircuit.linearIndependent_sub {ι : Type*} [Fintype ι]
    {w : ι → Fin n → ℝ} (hw : IsAffineCircuit w) {p q : ι} (hpq : p ≠ q) :
    LinearIndependent ℝ (fun k : {k : ι // k ≠ q ∧ k ≠ p} ↦ w k.val - w p) := by
  have hind := hw.affineIndependent_subtype_ne q
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨p, hpq⟩ : {k : ι // k ≠ q})] at hind
  let emb : {k : ι // k ≠ q ∧ k ≠ p} → {x : {k : ι // k ≠ q} // x ≠ ⟨p, hpq⟩} :=
    fun k ↦ ⟨⟨k.val, k.property.1⟩, fun h ↦ k.property.2 (congr_arg Subtype.val h)⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦ by
    have h1 : (emb a).val = (emb b).val := congrArg Subtype.val h
    have h2 : a.val = b.val := congrArg (fun x : {k : ι // k ≠ q} ↦ x.val) h1
    exact Subtype.ext h2
  exact hind.comp emb hemb_inj

/-- On an affine circuit $w : \mathrm{Fin}\, (n + 2) \to \mathrm{Fin}\, n \to \mathbb{R}$, the last
entry of `cramerAffineDep w` is nonzero. -/
theorem cramerAffineDep_last_ne_zero_of_isAffineCircuit {w : Fin (n + 2) → Fin n → ℝ}
    (hw : IsAffineCircuit w) :
    cramerAffineDep w (Fin.last (n + 1)) ≠ 0 := by
  rw [cramerAffineDep_apply]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (isUnit_iff_ne_zero.mp ?_)
  refine isUnit_det_of_linearIndependent ?_
  rw [linearIndependent_snoc_one_iff_affineIndependent]
  have hind := hw.affineIndependent_subtype_ne (Fin.last (n + 1))
  let f : Fin (n + 1) → {k : Fin (n + 2) // k ≠ Fin.last (n + 1)} :=
    fun i ↦ ⟨(Fin.last (n + 1)).succAbove i, Fin.succAbove_ne _ _⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Fin.succAbove_right_injective (congrArg Subtype.val h)
  exact hind.comp_embedding ⟨f, hf_inj⟩

/-- An affine circuit on $n + 2$ points in $\mathbb{R}^n$ has a unique affine dependency up to
scalar multiplication, with all coordinates nonzero. -/
theorem IsAffineCircuit.exists_isAffineDependency_forall_ne_zero {w : Fin (n + 2) → Fin n → ℝ}
    (hw : IsAffineCircuit w) :
    ∃ μ : Fin (n + 2) → ℝ,
      (∀ k, μ k ≠ 0) ∧
      (∑ k, μ k = 0) ∧
      (∑ k, μ k • w k = 0) ∧
      (∀ ν : Fin (n + 2) → ℝ, (∑ k, ν k = 0 ∧ ∑ k, ν k • w k = 0) → ∃ t : ℝ, ν = t • μ) := by
  let μ := cramerAffineDep w
  have hμ_dep : IsAffineDependency w μ := isAffineDependency_cramerAffineDep w
  have hμ_last : μ (Fin.last (n + 1)) ≠ 0 := cramerAffineDep_last_ne_zero_of_isAffineCircuit hw
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hμ_last (congr_fun h0 _)
  have hμ_all : ∀ k, μ k ≠ 0 := hw.ne_zero_of_isAffineDependency hμ_ne hμ_dep
  refine ⟨μ, hμ_all, hμ_dep.2, hμ_dep.1, fun ν ⟨hν_sum, hν_vec⟩ ↦ ?_⟩
  let t : ℝ := ν (Fin.last (n + 1)) / μ (Fin.last (n + 1))
  refine ⟨t, ?_⟩
  have hdiff_dep : IsAffineDependency w (ν - t • μ) := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
        Finset.sum_sub_distrib, ← Finset.smul_sum, hν_vec, hμ_dep.1, smul_zero, sub_zero]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hν_sum, hμ_dep.2, mul_zero, sub_zero]
  have hdiff_last : (ν - t • μ) (Fin.last (n + 1)) = 0 := by
    simp [t, div_mul_cancel₀ _ hμ_last]
  have hdiff0 : ν - t • μ = 0 := by
    by_contra hne
    exact hw.ne_zero_of_isAffineDependency hne hdiff_dep (Fin.last (n + 1)) hdiff_last
  exact sub_eq_zero.mp hdiff0

private lemma isAffineCircuit_comp_equiv_of {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (u : ι → Fin n → ℝ) (f : ι' ≃ ι) (hu : IsAffineCircuit u) :
    IsAffineCircuit (u ∘ f) := by
  rcases hu with ⟨⟨μ, hμ_ne, hμ_vec, hμ_sum⟩, hind⟩
  refine ⟨⟨μ ∘ f, fun h0 ↦ hμ_ne (funext fun a ↦ by simpa using congr_fun h0 (f.symm a)),
    (f.sum_comp (fun a ↦ μ a • u a)).trans hμ_vec, (f.sum_comp μ).trans hμ_sum⟩, fun s hs ↦ ?_⟩
  have hfs : f '' s ≠ Set.univ := fun h ↦ hs <| by
    ext b; simp only [Set.mem_univ, iff_true]
    have : f b ∈ f '' s := h.symm ▸ Set.mem_univ (f b)
    rcases this with ⟨b', hb', hbb'⟩
    exact f.injective hbb' ▸ hb'
  have h1 := hind (f '' s) hfs
  let g : s → f '' s := fun b ↦ ⟨f b.val, Set.mem_image_of_mem f b.property⟩
  have hg : Function.Injective g := fun a b h ↦
    Subtype.ext (f.injective (congrArg Subtype.val h))
  exact h1.comp_embedding ⟨g, hg⟩

/-- Reindexing a point configuration by an equivalence preserves `IsAffineCircuit`. -/
theorem isAffineCircuit_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (w : ι → Fin n → ℝ) (e : ι' ≃ ι) :
    IsAffineCircuit (w ∘ e) ↔ IsAffineCircuit w := by
  refine ⟨fun h ↦ ?_, isAffineCircuit_comp_equiv_of w e⟩
  have h2 := isAffineCircuit_comp_equiv_of (w ∘ e) e.symm h
  have heq : (w ∘ e) ∘ e.symm = w := by ext k; simp
  rwa [heq] at h2

private lemma isAffineDependency_smul_iff_aux {α : Type*} [Fintype α] (u : α → Fin n → ℝ)
    {r : ℝ} (hr : r ≠ 0) (μ : α → ℝ) :
    IsAffineDependency (r • u) μ ↔ IsAffineDependency u μ := by
  rw [isAffineDependency_iff, isAffineDependency_iff]
  have hsum : (∑ k, μ k • (r • u) k) = r • ∑ k, μ k • u k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, smul_eq_zero, or_iff_right hr]

/-- Nonzero scalar scaling preserves `IsAffineCircuit`. -/
theorem isAffineCircuit_smul_iff {ι : Type*} [Fintype ι] (w : ι → Fin n → ℝ) {r : ℝ}
    (hr : r ≠ 0) :
    IsAffineCircuit (r • w) ↔ IsAffineCircuit w := by
  rw [isAffineCircuit_iff, isAffineCircuit_iff]
  refine and_congr (exists_congr fun μ ↦ and_congr_right fun _ ↦
      isAffineDependency_smul_iff_aux w hr μ)
    (forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_)
  cases nonempty_fintype s
  rw [affineIndependent_iff_forall_isAffineDependency_eq_zero,
    affineIndependent_iff_forall_isAffineDependency_eq_zero]
  exact forall_congr' fun μ ↦
    imp_congr_left (isAffineDependency_smul_iff_aux (fun k : s ↦ w k.val) hr μ)

/-- If $w : \mathrm{Fin}\, (n + 2) \to \mathrm{Fin}\, n \to \mathbb{R}$ spans $\mathbb{R}^n$
affinely and $\mu$ is an affine dependency with $\mu_p \neq 0$, then deleting $p$ yields an
affinely independent family. -/
theorem affineIndependent_compl_of_affineSpan_eq_top {w : Fin (n + 2) → Fin n → ℝ}
    (hspan : affineSpan ℝ (Set.range w) = ⊤) {μ : Fin (n + 2) → ℝ}
    (hdep : IsAffineDependency w μ) {p : Fin (n + 2)} (hp : μ p ≠ 0) :
    AffineIndependent ℝ (fun k : {k : Fin (n + 2) // k ≠ p} ↦ w k.val) := by
  classical
  have hspan_p : affineSpan ℝ (Set.range fun k : {k : Fin (n + 2) // k ≠ p} ↦ w k.val) = ⊤ := by
    refine top_unique ?_
    rw [← hspan, affineSpan_le]
    rintro _ ⟨k, rfl⟩
    by_cases hkp : k = p
    · subst hkp
      let α : {j : Fin (n + 2) // j ≠ k} → ℝ := fun j ↦ -μ j.val / μ k
      have hsum1 : ∑ j : {j : Fin (n + 2) // j ≠ k}, α j = 1 := by
        have hsum_er : ∑ j : {j : Fin (n + 2) // j ≠ k}, μ j.val = -μ k := by
          have h := hdep.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h
          have hsub : ∑ x ∈ Finset.univ.erase k, μ x = ∑ j : {j : Fin (n + 2) // j ≠ k}, μ j.val :=
            Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ by simp) μ
          linarith
        simp only [α, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib, hsum_er, neg_neg,
          mul_inv_cancel₀ hp]
      have hcomb : Finset.univ.affineCombination ℝ (fun j : {j : Fin (n + 2) // j ≠
        k} ↦ w j.val) α =
          w k := by
        rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum1 0,
          Finset.weightedVSubOfPoint_apply]
        ext m
        have hvm := congr_fun hdep.1 m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hvm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hvm
        have hsub : ∑ x ∈ Finset.univ.erase k, μ x * w x m =
            ∑ j : {j : Fin (n + 2) // j ≠ k}, μ j.val * w j.val m :=
          Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ by simp) (fun j ↦ μ j * w j m)
        have hsum_m : ∑ j : {j : Fin (n + 2) // j ≠ k}, μ j.val * w j.val m = -(μ k * w k m) := by
          linarith
        simp only [vadd_eq_add, vsub_eq_sub, sub_zero, add_zero, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, α]
        have hfac : (∑ j : {j : Fin (n + 2) // j ≠ k}, (-μ j.val / μ k) * w j.val m) =
            -(μ k)⁻¹ * ∑ j : {j : Fin (n + 2) // j ≠ k}, μ j.val * w j.val m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfac, hsum_m]
        field_simp [hp]
      exact hcomb ▸ affineCombination_mem_affineSpan hsum1 _
    · exact subset_affineSpan ℝ _ ⟨⟨k, hkp⟩, rfl⟩
  let base : {k : Fin (n + 2) // k ≠ p} :=
    ⟨if p = 0 then 1 else 0, by split_ifs with h <;> [exact h ▸ one_ne_zero; exact Ne.symm h]⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ base]
  have hcard : Fintype.card {x : {k : Fin (n + 2) // k ≠ p} // x ≠ base} = n := by
    have h1 : Fintype.card {k : Fin (n + 2) // k ≠ p} = n + 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase p) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]; omega
    rw [Fintype.card_of_subtype (Finset.univ.erase base) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ base), Finset.card_univ, h1]; omega
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp [hcard])
  have hsub_span :
      Submodule.span ℝ (Set.range fun x : {x : {k : Fin (n + 2) // k ≠ p} // x ≠ base} ↦
        w x.val.val -ᵥ w base) =
      vectorSpan ℝ (Set.range fun k : {k : Fin (n + 2) // k ≠ p} ↦ w k.val) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self base)]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨w x.val.val, Set.mem_range_self x.val, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      by_cases hx : x = base
      · subst hx; simp
      · exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  rw [hsub_span, ← direction_affineSpan, hspan_p, AffineSubspace.direction_top]

/-- If $w : \mathrm{Fin}\, (n + 2) \to \mathrm{Fin}\, n \to \mathbb{R}$ spans $\mathbb{R}^n$
affinely and admits an affine dependency with all entries nonzero, then $w$ is an affine circuit. -/
theorem isAffineCircuit_of_affineSpan_eq_top_of_forall_ne_zero {w : Fin (n + 2) → Fin n → ℝ}
    (hspan : affineSpan ℝ (Set.range w) = ⊤) {μ : Fin (n + 2) → ℝ}
    (hdep : IsAffineDependency w μ) (hne : ∀ k, μ k ≠ 0) :
    IsAffineCircuit w := by
  refine ⟨⟨μ, fun h0 ↦ hne 0 (congr_fun h0 0), hdep⟩, fun s hs ↦ ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 2), p ∉ s := by
    by_contra hall; push Not at hall; exact hs (Set.eq_univ_of_forall hall)
  have hind := affineIndependent_compl_of_affineSpan_eq_top hspan hdep (hne p)
  let g : s → {k : Fin (n + 2) // k ≠ p} := fun x ↦ ⟨x.val, fun h ↦ hp (h ▸ x.property)⟩
  have hg : Function.Injective g := fun a b h ↦
    Subtype.ext (congrArg (fun x : {k : Fin (n + 2) // k ≠ p} ↦ x.val) h)
  exact hind.comp_embedding ⟨g, hg⟩

end AffineCircuits

section GaussianElimination

variable {n : ℕ}

/-- Coefficient matrix $c^{\mathrm{diag}}(a, b) \in \mathbb{R}^{n \times (n + 2)}$ of the diagonal
system $z^{v_i} - b_i z^{v_{\mathrm{last}}} - a_i = 0$ ($1 \le i \le n$). -/
def diagCoeff (a b : Fin n → ℝ) : Fin n → Fin (n + 2) → ℝ :=
  fun i ↦ Fin.snoc (Fin.snoc (fun j : Fin n ↦ if i = j then (1 : ℝ) else 0) (-b i)) (-a i)

lemma diagCoeff_def (a b : Fin n → ℝ) :
    diagCoeff a b = fun i ↦
      Fin.snoc (Fin.snoc (fun j : Fin n ↦ if i = j then (1 : ℝ) else 0) (-b i)) (-a i) := rfl

@[simp, grind =]
lemma diagCoeff_castSucc_castSucc (a b : Fin n → ℝ) (i j : Fin n) :
    diagCoeff a b i j.castSucc.castSucc = if i = j then 1 else 0 := by
  simp [diagCoeff]

@[simp, grind =]
lemma diagCoeff_castSucc_last (a b : Fin n → ℝ) (i : Fin n) :
    diagCoeff a b i (Fin.castSucc (Fin.last n)) = -b i := by
  simp [diagCoeff]

@[simp, grind =]
lemma diagCoeff_last (a b : Fin n → ℝ) (i : Fin n) :
    diagCoeff a b i (Fin.last (n + 1)) = -a i := by
  simp [diagCoeff]

/-- Exponent family $(v_0, \dots, v_{n-1}, v_{\mathrm{last}}, 0) : \mathrm{Fin}\, (n + 2) \to
\mathrm{Fin}\, n \to \mathbb{R}$ of a diagonal circuit system. -/
def diagExponents (v : Fin n → Fin n → ℝ) (v_last : Fin n → ℝ) : Fin (n + 2) → Fin n → ℝ :=
  Fin.snoc (Fin.snoc v v_last) 0

lemma diagExponents_def (v : Fin n → Fin n → ℝ) (v_last : Fin n → ℝ) :
    diagExponents v v_last = Fin.snoc (Fin.snoc v v_last) 0 := rfl

@[simp, grind =]
lemma diagExponents_castSucc_castSucc (v : Fin n → Fin n → ℝ) (v_last : Fin n → ℝ) (j : Fin n) :
    diagExponents v v_last j.castSucc.castSucc = v j := by
  simp [diagExponents]

@[simp, grind =]
lemma diagExponents_castSucc_last (v : Fin n → Fin n → ℝ) (v_last : Fin n → ℝ) :
    diagExponents v v_last (Fin.castSucc (Fin.last n)) = v_last := by
  simp [diagExponents]

@[simp, grind =]
lemma diagExponents_last (v : Fin n → Fin n → ℝ) (v_last : Fin n → ℝ) :
    diagExponents v v_last (Fin.last (n + 1)) = 0 := by
  simp [diagExponents]

/-- Evaluation of the diagonal circuit system: $F_{\mathrm{diag}}(z) = 0$ iff
$z^{v_i} = a_i + b_i z^{v_{\mathrm{last}}}$ for every $i$. -/
theorem evalSystem_diag_eq_zero_iff (a b : Fin n → ℝ) (v : Fin n → Fin n → ℝ)
    (v_last z : Fin n → ℝ) :
    evalSystem (diagCoeff a b) (diagExponents v v_last) z = 0 ↔
      ∀ i : Fin n, realMonomial (v i) z = a i + b i * realMonomial v_last z := by
  constructor
  · intro h i
    have hi := congr_fun h i
    simp only [evalSystem_apply, Fin.sum_univ_castSucc, diagCoeff_last, diagCoeff_castSucc_last,
      diagCoeff_castSucc_castSucc, diagExponents_last, diagExponents_castSucc_last,
      diagExponents_castSucc_castSucc, realMonomial_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
    linarith
  · intro h
    ext i
    simp only [evalSystem_apply, Fin.sum_univ_castSucc, diagCoeff_last, diagCoeff_castSucc_last,
      diagCoeff_castSucc_castSucc, diagExponents_last, diagExponents_castSucc_last,
      diagExponents_castSucc_castSucc, realMonomial_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    linarith [h i]

/-- If $(c, w)$ has full row rank $n$ and admits a positive solution $z_0 \in \mathbb{R}_{>0}^n$,
then for every omitted column index $p$, the complementary columns $\{c_{\cdot, k} \mid k \neq p\}$
span $\mathbb{R}^n$. -/
theorem compl_col_span_eq_top_of_pos_sol {ι : Type*} [Fintype ι] {c : Fin n → ι → ℝ}
    {w : ι → Fin n → ℝ} {z₀ : Fin n → ℝ} (hrank : Matrix.rank c = n) (hz₀ : IsPositiveVec z₀)
    (hsol : evalSystem c w z₀ = 0) (p : ι) :
    Submodule.span ℝ (Set.range fun k : {k : ι // k ≠ p} ↦ Matrix.col c k.val) = ⊤ := by
  classical
  have htop_all : Submodule.span ℝ (Set.range (Matrix.col c)) = ⊤ := by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.col c))) = n := by
      have h := Matrix.finrank_span_range_col c
      rw [hrank] at h
      exact h
    exact Submodule.eq_top_of_finrank_eq (by simpa using hfin)
  refine top_unique ?_
  rw [← htop_all, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  by_cases hkp : k = p
  · subst hkp
    have hmon_p : realMonomial (w k) z₀ ≠ 0 := realMonomial_ne_zero (w k) hz₀
    have hcomb : Matrix.col c k =
        ∑ j : {j : ι // j ≠ k},
          (-(realMonomial (w j.val) z₀ / realMonomial (w k) z₀)) • Matrix.col c j.val := by
      ext i
      have hi := congr_fun hsol i
      simp only [evalSystem_apply, Pi.zero_apply] at hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hi
      have hsub : ∑ x ∈ Finset.univ.erase k, c i x * realMonomial (w x) z₀ =
          ∑ j : {j : ι // j ≠ k}, c i j.val * realMonomial (w j.val) z₀ :=
        Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ by simp)
          (fun j ↦ c i j * realMonomial (w j) z₀)
      have hsum : ∑ j : {j : ι // j ≠ k}, c i j.val * realMonomial (w j.val) z₀ =
          -(c i k * realMonomial (w k) z₀) := by linarith
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change c i k = ∑ j : {j : ι // j ≠ k},
        -(realMonomial (w j.val) z₀ / realMonomial (w k) z₀) * c i j.val
      have hfac :
          (∑ j : {j : ι // j ≠ k},
            -(realMonomial (w j.val) z₀ / realMonomial (w k) z₀) * c i j.val) =
            -(realMonomial (w k) z₀)⁻¹ *
              ∑ j : {j : ι // j ≠ k}, c i j.val * realMonomial (w j.val) z₀ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfac, hsum]
      field_simp [hmon_p]
    rw [hcomb]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact Submodule.subset_span ⟨⟨k, hkp⟩, rfl⟩

/-- Gaussian elimination from any column permutation $\sigma$ whose leading $n \times n$ block of
$c$ is invertible reduces $(c, w)$ to a diagonal system `(diagCoeff a b, diagExponents v v_last)`
with the exact same positive and non-degenerate positive solutions. -/
theorem gaussian_elimination_of_det_ne_zero {c : Fin n → Fin (n + 2) → ℝ}
    {w : Fin (n + 2) → Fin n → ℝ} (σ : Fin (n + 2) ≃ Fin (n + 2))
    (hdet : (Matrix.of fun i (j : Fin n) ↦ c i (σ j.castSucc.castSucc)).det ≠ 0) :
    ∃ (M : (Matrix (Fin n) (Fin n) ℝ)ˣ) (a b : Fin n → ℝ),
      (M : Matrix (Fin n) (Fin n) ℝ) * (Matrix.of c).submatrix id σ = diagCoeff a b ∧
      (∀ z : Fin n → ℝ, IsPositiveVec z →
        (evalSystem c w z = 0 ↔
          evalSystem (diagCoeff a b)
            (diagExponents
              (fun i ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1))))
              (w (σ (Fin.castSucc (Fin.last n))) - w (σ (Fin.last (n + 1))))) z = 0)) ∧
      (∀ z : Fin n → ℝ,
        IsNondegeneratePosSol c w z ↔
          IsNondegeneratePosSol (diagCoeff a b)
            (diagExponents
              (fun i ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1))))
              (w (σ (Fin.castSucc (Fin.last n))) - w (σ (Fin.last (n + 1))))) z) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ c i (σ j.castSucc.castSucc)
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  let uA : (Matrix (Fin n) (Fin n) ℝ)ˣ := hA_unit.unit
  let M : (Matrix (Fin n) (Fin n) ℝ)ˣ := uA⁻¹
  let Cσ : Matrix (Fin n) (Fin (n + 2)) ℝ := (Matrix.of c).submatrix id σ
  let a : Fin n → ℝ := fun i ↦ -((M : Matrix (Fin n) (Fin n) ℝ) * Cσ) i (Fin.last (n + 1))
  let b : Fin n → ℝ := fun i ↦ -((M : Matrix (Fin n) (Fin n) ℝ) * Cσ) i (Fin.castSucc (Fin.last n))
  have hMC : (M : Matrix (Fin n) (Fin n) ℝ) * Cσ = diagCoeff a b := by
    ext i k
    refine Fin.lastCases ?_ (fun k₁ ↦ Fin.lastCases ?_ (fun j ↦ ?_) k₁) k
    · simp [a]
    · simp [b]
    · have hMA : (M : Matrix (Fin n) (Fin n) ℝ) * A = 1 := by
        have h1 : (M : Matrix (Fin n) (Fin n) ℝ) * (uA : Matrix (Fin n) (Fin n) ℝ) = 1 :=
          Units.inv_mul uA
        simpa [uA, hA_unit.unit_spec] using h1
      have hij := congr_fun (congr_fun hMA i) j
      simpa [Matrix.mul_apply, A, Cσ, Matrix.one_apply] using hij
  let v : Fin n → Fin n → ℝ := fun i ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1)))
  let v_last : Fin n → ℝ := w (σ (Fin.castSucc (Fin.last n))) - w (σ (Fin.last (n + 1)))
  have hw_eq : diagExponents v v_last = fun k ↦ (w ∘ σ) k + (-w (σ (Fin.last (n + 1)))) := by
    ext k j
    refine Fin.lastCases ?_ (fun k₁ ↦ Fin.lastCases ?_ (fun i ↦ ?_) k₁) k <;>
      simp [v, v_last, sub_eq_add_neg]
  have hentry : ∀ i k, diagCoeff a b i k =
      ∑ r : Fin n, (M : Matrix (Fin n) (Fin n) ℝ) i r * c r (σ k) := fun i k ↦ by
    have h := congr_fun (congr_fun hMC i) k
    simpa [Matrix.mul_apply, Cσ] using h.symm
  have hM_mul_eval : ∀ z : Fin n → ℝ,
      evalSystem (diagCoeff a b) (w ∘ σ) z =
        (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ evalSystem c w z := fun z ↦ by
    ext i
    simp only [evalSystem_apply, Matrix.mulVec, dotProduct, Function.comp_apply]
    simp_rw [hentry i]
    calc ∑ k : Fin (n + 2), (∑ r : Fin n, (M : Matrix (Fin n) (Fin n) ℝ) i r * c r (σ k)) *
            realMonomial (w (σ k)) z
        = ∑ r : Fin n, (M : Matrix (Fin n) (Fin n) ℝ) i r *
            ∑ k : Fin (n + 2), c r (σ k) * realMonomial (w (σ k)) z := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ r : Fin n, (M : Matrix (Fin n) (Fin n) ℝ) i r *
            ∑ k : Fin (n + 2), c r k * realMonomial (w k) z :=
          Finset.sum_congr rfl fun r _ ↦
            congr_arg _ (σ.sum_comp fun k ↦ c r k * realMonomial (w k) z)
  have hM_mul_jac : ∀ z : Fin n → ℝ,
      jacobianMatrix (diagCoeff a b) (w ∘ σ) z =
        (M : Matrix (Fin n) (Fin n) ℝ) * jacobianMatrix c w z := fun z ↦ by
    ext i j
    simp only [jacobianMatrix_apply, Matrix.mul_apply, Function.comp_apply]
    simp_rw [hentry i]
    calc ∑ k : Fin (n + 2), (∑ r : Fin n, (M : Matrix (Fin n) (Fin n) ℝ) i r * c r (σ k)) *
            w (σ k) j * (z j)⁻¹ * realMonomial (w (σ k)) z
        = ∑ r : Fin n, (M : Matrix (Fin n) (Fin n) ℝ) i r *
            ∑ k : Fin (n + 2), c r (σ k) * w (σ k) j * (z j)⁻¹ * realMonomial (w (σ k)) z := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ r : Fin n, (M : Matrix (Fin n) (Fin n) ℝ) i r *
            ∑ k : Fin (n + 2), c r k * w k j * (z j)⁻¹ * realMonomial (w k) z :=
          Finset.sum_congr rfl fun r _ ↦
            congr_arg _ (σ.sum_comp fun k ↦ c r k * w k j * (z j)⁻¹ * realMonomial (w k) z)
  have hM_det : (M : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit)
  have hM_inj : Function.Injective ((M : Matrix (Fin n) (Fin n) ℝ).mulVec) :=
    Matrix.mulVec_injective_iff_isUnit.mpr M.isUnit
  have heval_iff : ∀ z : Fin n → ℝ, IsPositiveVec z →
      (evalSystem c w z = 0 ↔ evalSystem (diagCoeff a b) (diagExponents v v_last) z = 0) := by
    intro z hz
    rw [hw_eq]
    have hshift : evalSystem (diagCoeff a b) (fun k ↦ (w ∘ σ) k + (-w (σ (Fin.last (n + 1))))) z =
        realMonomial (-w (σ (Fin.last (n + 1)))) z • evalSystem (diagCoeff a b) (w ∘ σ) z := by
      ext i
      simp only [evalSystem_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [realMonomial_add _ _ hz]; ring
    rw [hshift, smul_eq_zero, or_iff_right (realMonomial_ne_zero _ hz), hM_mul_eval z]
    exact ⟨fun h ↦ by rw [h, Matrix.mulVec_zero],
      fun h ↦ hM_inj (h.trans (Matrix.mulVec_zero _).symm)⟩
  have hnondeg_iff : ∀ z : Fin n → ℝ,
      IsNondegeneratePosSol c w z ↔
        IsNondegeneratePosSol (diagCoeff a b) (diagExponents v v_last) z := fun z ↦ by
    rw [hw_eq, isNondegeneratePosSol_add_const_iff, isNondegeneratePosSol_iff,
      isNondegeneratePosSol_iff, hM_mul_eval, hM_mul_jac, Matrix.det_mul]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact ⟨fun h ↦ by rw [h, Matrix.mulVec_zero],
        fun h ↦ hM_inj (h.trans (Matrix.mulVec_zero _).symm)⟩
    · exact ⟨fun h ↦ mul_ne_zero hM_det h, fun h ↦ right_ne_zero_of_mul h⟩
  exact ⟨M, a, b, hMC, heval_iff, hnondeg_iff⟩

/-- Given a distinguished column $p$ whose complementary columns span $\mathbb{R}^n$ and whose
complementary exponent points are affinely independent, Gaussian elimination produces a column
permutation $\sigma$ with $\sigma(n) = p$, linearly independent shifted exponents $v_0, \dots,
v_{n-1}$, and an equivalent diagonal system `(diagCoeff a b, diagExponents v v_last)`. -/
theorem gaussian_elimination_of_compl_span_eq_top {c : Fin n → Fin (n + 2) → ℝ}
    {w : Fin (n + 2) → Fin n → ℝ} (p : Fin (n + 2))
    (hind : AffineIndependent ℝ (fun k : {k : Fin (n + 2) // k ≠ p} ↦ w k.val))
    (hcol : Submodule.span ℝ
      (Set.range fun k : {k : Fin (n + 2) // k ≠ p} ↦ Matrix.col c k.val) = ⊤) :
    ∃ (M : (Matrix (Fin n) (Fin n) ℝ)ˣ) (σ : Fin (n + 2) ≃ Fin (n + 2)) (a b : Fin n → ℝ),
      σ (Fin.castSucc (Fin.last n)) = p ∧
      (M : Matrix (Fin n) (Fin n) ℝ) * (Matrix.of c).submatrix id σ = diagCoeff a b ∧
      LinearIndependent ℝ (fun i : Fin n ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1)))) ∧
      (∀ z : Fin n → ℝ, IsPositiveVec z →
        (evalSystem c w z = 0 ↔
          evalSystem (diagCoeff a b)
            (diagExponents
              (fun i ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1))))
              (w (σ (Fin.castSucc (Fin.last n))) - w (σ (Fin.last (n + 1))))) z = 0)) ∧
      (∀ z : Fin n → ℝ,
        IsNondegeneratePosSol c w z ↔
          IsNondegeneratePosSol (diagCoeff a b)
            (diagExponents
              (fun i ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1))))
              (w (σ (Fin.castSucc (Fin.last n))) - w (σ (Fin.last (n + 1))))) z) := by
  classical
  let cols : {k : Fin (n + 2) // k ≠ p} → Fin n → ℝ := fun k ↦ Matrix.col c k.val
  obtain ⟨I, _, _, hI_span, hI_li⟩ := exists_linearIndepOn_extension
    (s := (∅ : Set {k : Fin (n + 2) // k ≠ p})) (t := Set.univ) (v := cols)
    (linearIndepOn_empty ℝ _) (Set.empty_subset _)
  have hI_top : Submodule.span ℝ (cols '' I) = ⊤ := by
    refine top_unique ?_
    rw [← hcol, Submodule.span_le]
    simpa [cols, Set.image_univ] using hI_span
  have hI_card : Fintype.card I = n := by
    have hsp : Submodule.span ℝ (Set.range fun x : I ↦ cols x.val) = ⊤ := by
      have hre : (Set.range fun x : I ↦ cols x.val) = cols '' I := by
        ext y; simp
      rw [hre]; exact hI_top
    have hfin := finrank_span_eq_card (b := fun x : I ↦ cols x.val) hI_li
    rw [hsp, finrank_top, Module.finrank_fin_fun] at hfin
    exact hfin.symm
  have hcomp_card : Fintype.card {x : {k : Fin (n + 2) // k ≠ p} // x ∉ I} = 1 := by
    have htot : Fintype.card {k : Fin (n + 2) // k ≠ p} = n + 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase p) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]; omega
    have hsplit := Fintype.card_subtype_compl (· ∈ I)
    change Fintype.card {x : {k : Fin (n + 2) // k ≠ p} // x ∉ I} = 1
    rw [hsplit, htot, hI_card]; omega
  have hne_comp : Nonempty {x : {k : Fin (n + 2) // k ≠ p} // x ∉ I} :=
    Fintype.card_pos_iff.mp (by omega)
  let q_sub : {x : {k : Fin (n + 2) // k ≠ p} // x ∉ I} := Classical.arbitrary _
  let q : Fin (n + 2) := q_sub.val.val
  have hqp : q ≠ p := q_sub.val.property
  let eI : Fin n ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hI_card])
  let f : Fin (n + 2) → Fin (n + 2) :=
    Fin.snoc (Fin.snoc (fun i : Fin n ↦ (eI i).val.val) p) q
  have hf_last : f (Fin.last (n + 1)) = q := by simp [f]
  have hf_n : f (Fin.castSucc (Fin.last n)) = p := by simp [f]
  have hf_i : ∀ i : Fin n, f i.castSucc.castSucc = (eI i).val.val := fun i ↦ by simp [f]
  have hf_inj : Function.Injective f := by
    intro a b
    refine Fin.lastCases ?_ (fun a₁ ↦ Fin.lastCases ?_ (fun i ↦ ?_) a₁) a <;>
      refine Fin.lastCases ?_ (fun b₁ ↦ Fin.lastCases ?_ (fun j ↦ ?_) b₁) b <;>
      intro hab
    · rfl
    · rw [hf_last, hf_n] at hab; exact (hqp hab).elim
    · rw [hf_last, hf_i] at hab
      exact (q_sub.property (Subtype.ext hab ▸ (eI j).property)).elim
    · rw [hf_n, hf_last] at hab; exact (hqp hab.symm).elim
    · rfl
    · rw [hf_n, hf_i] at hab; exact ((eI j).val.property hab.symm).elim
    · rw [hf_i, hf_last] at hab
      exact (q_sub.property (Subtype.ext hab.symm ▸ (eI i).property)).elim
    · rw [hf_i, hf_n] at hab; exact ((eI i).val.property hab).elim
    · rw [hf_i, hf_i] at hab
      exact congrArg (fun t : Fin n ↦ t.castSucc.castSucc)
        (eI.injective (Subtype.ext (Subtype.ext hab)))
  let σ : Fin (n + 2) ≃ Fin (n + 2) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_n : σ (Fin.castSucc (Fin.last n)) = p := hf_n
  have hσ_last : σ (Fin.last (n + 1)) = q := hf_last
  have hσ_i : ∀ i : Fin n, σ i.castSucc.castSucc = (eI i).val.val := hf_i
  have hdet : (Matrix.of fun i (j : Fin n) ↦ c i (σ j.castSucc.castSucc)).det ≠ 0 := by
    have hli_col :
        LinearIndependent ℝ (fun j : Fin n ↦ fun i : Fin n ↦ c i (σ j.castSucc.castSucc)) := by
      have hli_I : LinearIndependent ℝ (fun x : I ↦ cols x.val) := hI_li
      have hcomp := hli_I.comp eI eI.injective
      convert hcomp using 1
      ext j i
      simp only [Function.comp_apply, cols, hσ_i]
      rfl
    have hu := isUnit_det_of_linearIndependent hli_col
    rw [← Matrix.det_transpose] at hu
    exact isUnit_iff_ne_zero.mp hu
  obtain ⟨M, a, b, hMC, heval_iff, hnondeg_iff⟩ :=
    gaussian_elimination_of_det_ne_zero (w := w) σ hdet
  have hv_li : LinearIndependent ℝ
      (fun i : Fin n ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1)))) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ q_sub.val] at hind
    let g : Fin n → {x : {k : Fin (n + 2) // k ≠ p} // x ≠ q_sub.val} :=
      fun i ↦ ⟨(eI i).val, fun h ↦ q_sub.property (h ▸ (eI i).property)⟩
    have hg : Function.Injective g := fun a b h ↦
      eI.injective (Subtype.ext
        (congrArg (fun x : {x : {k : Fin (n + 2) // k ≠ p} // x ≠ q_sub.val} ↦ x.val) h))
    have hli := hind.comp g hg
    convert hli using 1
    ext i j
    simp [hσ_i, hσ_last, g, q, vsub_eq_sub]
  exact ⟨M, σ, a, b, hσ_n, hMC, hv_li, heval_iff, hnondeg_iff⟩

/-- Any affine circuit $w : \mathrm{Fin}\, (n + 2) \to \mathrm{Fin}\, n \to \mathbb{R}$ and
full-row-rank matrix $c : \mathrm{Fin}\, n \to \mathrm{Fin}\, (n + 2) \to \mathbb{R}$ admit
Gaussian elimination to a diagonal circuit system. -/
theorem IsAffineCircuit.exists_diagonal_reduction {c : Fin n → Fin (n + 2) → ℝ}
    {w : Fin (n + 2) → Fin n → ℝ} (hw : IsAffineCircuit w) (hrank : Matrix.rank c = n) :
    ∃ (M : (Matrix (Fin n) (Fin n) ℝ)ˣ) (σ : Fin (n + 2) ≃ Fin (n + 2)) (a b : Fin n → ℝ),
      (M : Matrix (Fin n) (Fin n) ℝ) * (Matrix.of c).submatrix id σ = diagCoeff a b ∧
      LinearIndependent ℝ (fun i : Fin n ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1)))) ∧
      (∀ z : Fin n → ℝ, IsPositiveVec z →
        (evalSystem c w z = 0 ↔
          evalSystem (diagCoeff a b)
            (diagExponents
              (fun i ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1))))
              (w (σ (Fin.castSucc (Fin.last n))) - w (σ (Fin.last (n + 1))))) z = 0)) ∧
      (∀ z : Fin n → ℝ,
        IsNondegeneratePosSol c w z ↔
          IsNondegeneratePosSol (diagCoeff a b)
            (diagExponents
              (fun i ↦ w (σ i.castSucc.castSucc) - w (σ (Fin.last (n + 1))))
              (w (σ (Fin.castSucc (Fin.last n))) - w (σ (Fin.last (n + 1))))) z) := by
  classical
  let cols : Fin (n + 2) → Fin n → ℝ := fun k ↦ Matrix.col c k
  have htop_all : Submodule.span ℝ (Set.range cols) = ⊤ := by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range cols)) = n := by
      have h := Matrix.finrank_span_range_col c; rw [hrank] at h; exact h
    exact Submodule.eq_top_of_finrank_eq (by simpa using hfin)
  obtain ⟨I, _, _, hI_span, hI_li⟩ := exists_linearIndepOn_extension
    (s := (∅ : Set (Fin (n + 2)))) (t := Set.univ) (v := cols)
    (linearIndepOn_empty ℝ _) (Set.empty_subset _)
  have hI_top : Submodule.span ℝ (cols '' I) = ⊤ := by
    refine top_unique ?_
    rw [← htop_all, Submodule.span_le]
    simpa [Set.image_univ] using hI_span
  have hI_card : Fintype.card I = n := by
    have hsp : Submodule.span ℝ (Set.range fun x : I ↦ cols x.val) = ⊤ := by
      have hre : (Set.range fun x : I ↦ cols x.val) = cols '' I := by
        ext y; simp
      rw [hre]; exact hI_top
    have hfin := finrank_span_eq_card (b := fun x : I ↦ cols x.val) hI_li
    rw [hsp, finrank_top, Module.finrank_fin_fun] at hfin
    exact hfin.symm
  have hcomp_card : Fintype.card {k : Fin (n + 2) // k ∉ I} = 2 := by
    rw [Fintype.card_subtype_compl (· ∈ I), Fintype.card_fin, hI_card]; omega
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 2), p ∉ I := by
    have hne : Nonempty {k : Fin (n + 2) // k ∉ I} := Fintype.card_pos_iff.mp (by omega)
    let x : {k : Fin (n + 2) // k ∉ I} := Classical.arbitrary _
    exact ⟨x.val, x.property⟩
  have hcol_p : Submodule.span ℝ
      (Set.range fun k : {k : Fin (n + 2) // k ≠ p} ↦ Matrix.col c k.val) = ⊤ := by
    refine top_unique ?_
    rw [← hI_top, Submodule.span_le]
    rintro _ ⟨k, hkI, rfl⟩
    exact Submodule.subset_span ⟨⟨k, fun h ↦ hp (h ▸ hkI)⟩, rfl⟩
  obtain ⟨M, σ, a, b, _, hMC, hv_li, heval_iff, hnondeg_iff⟩ :=
    gaussian_elimination_of_compl_span_eq_top p (hw.affineIndependent_subtype_ne p) hcol_p
  exact ⟨M, σ, a, b, hMC, hv_li, heval_iff, hnondeg_iff⟩

end GaussianElimination

/-! ### Non-Vacuity Witnesses ($n = 2$) -/

section BasicWitnesses

/-- Positive witness: $(1, 2) \in \mathbb{R}^2$ satisfies `IsPositiveVec` with nontrivial index
type $\mathrm{Fin}\, 2$. -/
theorem exists_isPositiveVec_nontrivial :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (z : Fin n → ℝ), IsPositiveVec z :=
  ⟨2, inferInstance, ![1, 2], fun j ↦ by fin_cases j <;> norm_num⟩

/-- Negative witness: $(1, 0) \in \mathbb{R}^2$ fails `IsPositiveVec`. -/
theorem exists_not_isPositiveVec_nontrivial :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (z : Fin n → ℝ), ¬ IsPositiveVec z :=
  ⟨2, inferInstance, ![1, 0], fun h ↦ by have := h 1; norm_num at this⟩

/-- Positive witness: the $4$ points $(0,0), (1,0), (0,1), (1,1) \in \mathbb{R}^2$ have the
nonzero affine dependency $(1, -1, -1, 1)$ and form an affine circuit in $\mathbb{R}^2$. -/
theorem exists_isAffineCircuit_nontrivial :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (w : Fin (n + 2) → Fin n → ℝ) (μ : Fin (n + 2) → ℝ),
      μ ≠ 0 ∧ IsAffineDependency w μ ∧ IsAffineCircuit w := by
  let w : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]
  let μ : Fin 4 → ℝ := ![1, -1, -1, 1]
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num [μ] at this
  have hdep : IsAffineDependency w μ := by
    refine ⟨?_, ?_⟩
    · ext j; fin_cases j <;> simp [w, μ, Fin.sum_univ_four]
    · simp [μ, Fin.sum_univ_four]
  have hspan : affineSpan ℝ (Set.range w) = ⊤ := by
    have hdir : (affineSpan ℝ (Set.range w)).direction = ⊤ := by
      rw [direction_affineSpan,
        vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self (0 : Fin 4))]
      refine top_unique fun x _ ↦ ?_
      have hx : x = x 0 • (w 1 -ᵥ w 0) + x 1 • (w 2 -ᵥ w 0) := by
        ext j; fin_cases j <;> simp [w]
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w 1, Set.mem_range_self 1, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w 2, Set.mem_range_self 2, rfl⟩))
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty
      ((affineSpan_nonempty ℝ (s := Set.range w)).mpr (Set.range_nonempty w))).mp hdir
  have hne : ∀ k : Fin 4, μ k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [μ]
  exact ⟨2, inferInstance, w, μ, hμ_ne, hdep,
    isAffineCircuit_of_affineSpan_eq_top_of_forall_ne_zero hspan hdep hne⟩

/-- Negative witness: $4$ points on the $x$-axis in $\mathbb{R}^2$ do not form an affine circuit. -/
theorem exists_not_isAffineCircuit_nontrivial :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (w : Fin (n + 2) → Fin n → ℝ), ¬ IsAffineCircuit w := by
  let w : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![2, 0], ![3, 0]]
  refine ⟨2, inferInstance, w, fun hw ↦ ?_⟩
  let μ : Fin 4 → ℝ := ![1, -2, 1, 0]
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num [μ] at this
  have hdep : IsAffineDependency w μ := by
    refine ⟨?_, ?_⟩
    · ext j; fin_cases j <;> simp [w, μ, Fin.sum_univ_four]
    · simp [μ, Fin.sum_univ_four]; norm_num
  exact hw.ne_zero_of_isAffineDependency hμ_ne hdep 3 (by simp [μ])

/-- Positive and negative witnesses for `IsNondegeneratePosSol` at $n = 2$. -/
theorem exists_isNondegeneratePosSol_nontrivial :
    ∃ (c : Fin 2 → Fin 3 → ℝ) (w : Fin 3 → Fin 2 → ℝ) (z₁ z₂ : Fin 2 → ℝ),
      IsNondegeneratePosSol c w z₁ ∧ ¬ IsNondegeneratePosSol c w z₂ := by
  let c' : Fin 2 → Fin 3 → ℝ := ![![1, 0, -1], ![0, 1, -1]]
  let w : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![0, 0]]
  let z₁ : Fin 2 → ℝ := ![1, 1]
  have h1 : IsNondegeneratePosSol c' w z₁ := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [z₁], ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [c', w, z₁, evalSystem_apply, realMonomial, Fin.sum_univ_three, Fin.prod_univ_two]
    · simp [c', w, z₁, jacobianMatrix_apply, realMonomial, Fin.sum_univ_three, Fin.prod_univ_two,
        Matrix.det_fin_two]
  have h2 : ¬ IsNondegeneratePosSol c' w ![0, 1] := fun h ↦ by
    have := (isNondegeneratePosSol_iff.mp h).1 0
    norm_num at this
  exact ⟨c', w, z₁, ![0, 1], h1, h2⟩

end BasicWitnesses

/-! ### Open Positive Gale Chamber -/

section GaleChamber

variable {n : ℕ}

/-- The open positive Gale chamber $\Delta^+(a, b) = \{y > 0 \mid \forall i,\,
a_i + b_i y > 0\}$. -/
def posChamber (a b : Fin n → ℝ) : Set ℝ :=
  {y : ℝ | 0 < y ∧ ∀ i : Fin n, 0 < a i + b i * y}

lemma posChamber_def (a b : Fin n → ℝ) :
    posChamber a b = {y : ℝ | 0 < y ∧ ∀ i : Fin n, 0 < a i + b i * y} := rfl

@[simp, grind =]
lemma mem_posChamber_iff {a b : Fin n → ℝ} {y : ℝ} :
    y ∈ posChamber a b ↔ 0 < y ∧ ∀ i : Fin n, 0 < a i + b i * y := Iff.rfl

/-- The open positive Gale chamber `posChamber a b` is an open subset of $\mathbb{R}$. -/
theorem isOpen_posChamber (a b : Fin n → ℝ) : IsOpen (posChamber a b) := by
  have heq : posChamber a b =
      Set.Ioi (0 : ℝ) ∩ ⋂ i : Fin n, {y : ℝ | 0 < a i + b i * y} := by
    ext y; simp [posChamber]
  rw [heq]
  exact isOpen_Ioi.inter <| isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))

/-- The open positive Gale chamber `posChamber a b` is convex in $\mathbb{R}$. -/
theorem convex_posChamber (a b : Fin n → ℝ) : Convex ℝ (posChamber a b) := by
  intro x hx y hy s t hs ht hst
  rw [mem_posChamber_iff] at hx hy ⊢
  refine ⟨?_, fun i ↦ ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs'
    · simp only [zero_add] at hst; subst hst; simpa using hy.1
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' hx.1) (mul_nonneg ht hy.1.le)
  · have hlin : a i + b i * (s * x + t * y) =
        s * (a i + b i * x) + t * (a i + b i * y) := by
      have : s * a i + t * a i = a i := by rw [← add_mul, hst, one_mul]
      linarith
    simp only [smul_eq_mul, hlin]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · simp only [zero_add] at hst; subst hst; simpa using hy.2 i
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' (hx.2 i)) (mul_nonneg ht (hy.2 i).le)

/-- Zero does not belong to `posChamber a b`. -/
lemma zero_notMem_posChamber (a b : Fin n → ℝ) : (0 : ℝ) ∉ posChamber a b := by
  simp [mem_posChamber_iff]

/-- Positive and negative witnesses for `posChamber` at $n = 2$. -/
theorem exists_posChamber_witnesses :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (a b : Fin n → ℝ) (y₁ y₂ : ℝ),
      y₁ ∈ posChamber a b ∧ y₂ ∉ posChamber a b :=
  ⟨2, inferInstance, ![1, 1], ![1, 1], 1, 0,
    ⟨zero_lt_one, fun i ↦ by fin_cases i <;> norm_num⟩, zero_notMem_posChamber _ _⟩

end GaleChamber

end Fewnomial
