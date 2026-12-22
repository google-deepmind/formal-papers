module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Linear-Constraint RHS Sensitivity and Lagrange Dual Regularity

Convex optimization sensitivity for linear inequality constraints `G x ≤ v` on a real Hilbert space
`E`, where `G : E →L[ℝ] EuclideanSpace ℝ (Fin m)` has Hilbert adjoint
`G.adjoint : EuclideanSpace ℝ (Fin m) →L[ℝ] E`. Develops linear inequality feasible sets,
nonnegative-orthant projections, full-row-rank coercivity with real matrix Gram bridges, KKT
characterizations and LICQ dual uniqueness, quantitative RHS primal–dual sensitivity with a 2D
proper-subspace counterexample, and Lagrange dual Fenchel-conjugate representation, Danskin
differentiability, smoothness, strong concavity, and weak/strong duality.

## Main declarations

- `Performative.linearIneqSet`, `Performative.nonnegOrthant`, `Performative.posPartProj`:
  feasible sets, nonnegative orthant, and `1`-Lipschitz positive-part projection API.
- `Performative.IsCoerciveRowRank`, `Performative.matrixToEuclideanCLM`,
  `Performative.IsCoerciveRowRank.of_matrix_gram_bound`,
  `Performative.IsCoerciveRowRank.exists_of_posDef_gram`: coercive row rank and matrix Gram bridges.
- `Performative.IsLinearKKTPair`, `Performative.IsLinearKKTPair.isMinOn`,
  `Performative.IsLinearKKTPair.isMinOn_lagrangian`, `Performative.IsLinearKKTPair.unique_dual`,
  `Performative.IsLinearKKTPair.posPartProj_fixedPoint_iff`: linear KKT pairs, optimality, LICQ
  dual uniqueness, and orthant fixed-point equivalence.
- `Performative.norm_dual_sub_le_of_isLinearKKTPair_rhs`,
  `Performative.norm_primal_sub_le_of_isLinearKKTPair_rhs`,
  `Performative.opNorm_fderiv_le_of_lipschitz`,
  `Performative.exists_properSubspace_rhsSensitivity_violation`: quantitative RHS primal–dual
  sensitivity and 2D proper-subspace sharpness counterexample.
- `Performative.linearLagrangian`, `Performative.lagrangeDualFun`,
  `Performative.lagrangeDualGrad`, `Performative.lagrangeDualFun_eq_neg_fenchelConjugate`,
  `Performative.neg_adjoint_mem_subdifferential_iff_isMinOn_lagrangian`,
  `Performative.norm_lagrangianMin_sub_le`, `Performative.hasFDerivAt_lagrangeDualFun`,
  `Performative.norm_lagrangeDualGrad_sub_le`,
  `Performative.strongConvexOn_neg_lagrangeDualFun`,
  `Performative.lagrangeDualFun_le_tangent_sub_sq`,
  `Performative.lagrangeDualFun_le_of_mem_linearIneqSet`,
  `Performative.lagrangeDualFun_eq_of_isLinearKKTPair`,
  `Performative.exists_isCoerciveRowRank_and_not`: Lagrange dual regularity, Fenchel/subdifferential
  bridges, duality, and separation witnesses.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Performative

/-! ### Linear inequality sets, nonnegative orthant, and positive-part projection -/

section FeasibilityAndOrthant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- The polyhedral feasible set `{x : E | ∀ i, G x i ≤ v i}` for a continuous linear operator
`G : E →L[ℝ] EuclideanSpace ℝ (Fin m)`. -/
def linearIneqSet (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) : Set E :=
  {x | ∀ i, G x i ≤ v i}

theorem linearIneqSet_def (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    linearIneqSet G v = {x | ∀ i, G x i ≤ v i} := rfl

@[simp, grind =] theorem mem_linearIneqSet_iff {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {x : E} : x ∈ linearIneqSet G v ↔ ∀ i, G x i ≤ v i := Iff.rfl

/-- Every linear inequality feasible set `linearIneqSet G v` is convex. -/
theorem convex_linearIneqSet (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) : Convex ℝ (linearIneqSet G v) := by
  intro x hx y hy a b ha hb hab i
  have hlin : G (a • x + b • y) i = a * G x i + b * G y i := by simp [smul_eq_mul]
  rw [hlin]
  have h1 := mul_le_mul_of_nonneg_left (hx i) ha
  have h2 := mul_le_mul_of_nonneg_left (hy i) hb
  have h3 : a * v i + b * v i = v i := by rw [← add_mul, hab, one_mul]
  linarith

/-- Every linear inequality feasible set `linearIneqSet G v` is closed. -/
theorem isClosed_linearIneqSet (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) : IsClosed (linearIneqSet G v) := by
  have heq : linearIneqSet G v = ⋂ i : Fin m, {x : E | G x i ≤ v i} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le ((PiLp.continuous_apply 2 _ i).comp G.continuous) continuous_const

/-- The nonnegative orthant `{lam : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ lam i}` in `ℝ^m`. -/
def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {lam | ∀ i, 0 ≤ lam i}

theorem nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {lam : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ lam i} := rfl

@[simp, grind =] theorem mem_nonnegOrthant_iff {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ nonnegOrthant m ↔ ∀ i, 0 ≤ lam i := Iff.rfl

/-- The zero vector belongs to the nonnegative orthant. -/
theorem zero_mem_nonnegOrthant (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ nonnegOrthant m := fun _ ↦ le_rfl

/-- The nonnegative orthant `nonnegOrthant m` is convex. -/
theorem convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) := by
  intro u hu v hv a b ha hb _ i
  have h : (a • u + b • v) i = a * u i + b * v i := by simp [smul_eq_mul]
  rw [h]; exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))

/-- The nonnegative orthant `nonnegOrthant m` is closed. -/
theorem isClosed_nonnegOrthant (m : ℕ) : IsClosed (nonnegOrthant m) := by
  have heq : nonnegOrthant m = ⋂ i : Fin m, {lam : EuclideanSpace ℝ (Fin m) | 0 ≤ lam i} := by
    ext lam; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- Coordinatewise Euclidean projection `v ↦ [v]_+` onto `nonnegOrthant m`. -/
def posPartProj (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ max (v i) 0)

theorem posPartProj_def (v : EuclideanSpace ℝ (Fin m)) :
    posPartProj v = WithLp.toLp 2 (fun i ↦ max (v i) 0) := rfl

@[simp, grind =] theorem posPartProj_apply (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    posPartProj v i = max (v i) 0 := rfl

/-- Every positive-part projection lies in the nonnegative orthant. -/
theorem posPartProj_mem_nonnegOrthant (v : EuclideanSpace ℝ (Fin m)) :
    posPartProj v ∈ nonnegOrthant m := fun i ↦ le_max_right (v i) 0

@[simp] theorem posPartProj_eq_self_iff {v : EuclideanSpace ℝ (Fin m)} :
    posPartProj v = v ↔ v ∈ nonnegOrthant m := by
  constructor
  · intro h i
    have hi : max (v i) 0 = v i := by
      simpa [posPartProj_apply] using congrArg (fun z ↦ z i) h
    exact hi ▸ le_max_right (v i) 0
  · intro hv; ext i; exact max_eq_left (hv i)

@[simp, grind =] theorem posPartProj_idem (v : EuclideanSpace ℝ (Fin m)) :
    posPartProj (posPartProj v) = posPartProj v :=
  posPartProj_eq_self_iff.mpr (posPartProj_mem_nonnegOrthant v)

/-- `posPartProj` is nonexpansive (`1`-Lipschitz) in the Euclidean norm. -/
theorem norm_posPartProj_sub_le (u v : EuclideanSpace ℝ (Fin m)) :
    ‖posPartProj u - posPartProj v‖ ≤ ‖u - v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : |max (u i) 0 - max (v i) 0| ^ 2 ≤ |u i - v i| ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_max_sub_max_le_abs (u i) (v i) 0)
  simpa only [PiLp.sub_apply, posPartProj_apply, Real.norm_eq_abs] using hsq

/-- `LipschitzWith 1` formulation of nonexpansiveness of `posPartProj`. -/
theorem lipschitzWith_one_posPartProj : LipschitzWith 1 (posPartProj (m := m)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v; simpa [dist_eq_norm] using norm_posPartProj_sub_le u v

/-- Obtuse-angle variational characterization of `posPartProj`. -/
theorem inner_posPartProj_sub_le_zero (v : EuclideanSpace ℝ (Fin m))
    {mu : EuclideanSpace ℝ (Fin m)} (hmu : mu ∈ nonnegOrthant m) :
    ⟪v - posPartProj v, mu - posPartProj v⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [PiLp.sub_apply, posPartProj_apply, RCLike.inner_apply, conj_trivial]
  by_cases hvi : 0 ≤ v i
  · rw [max_eq_left hvi]; simp
  · push Not at hvi; rw [max_eq_right hvi.le, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hmu i) hvi.le

private lemma inner_nonpos_of_mem_nonnegOrthant_of_mem_linearIneqSet
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    {y : E} {lam : EuclideanSpace ℝ (Fin m)}
    (hlam : ∀ i, 0 ≤ lam i) (hy : ∀ i, G y i ≤ v i) : ⟪lam, G y - v⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy i)) (hlam i)

/-- **Positive-orthant fixed-point characterization of complementarity**: for any `η > 0`, dual
nonnegativity, primal feasibility, and complementary slackness hold iff
`posPartProj (lam + η • (G x - v)) = lam`. -/
theorem IsLinearKKTPair.posPartProj_fixedPoint_iff {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {x : E} {lam : EuclideanSpace ℝ (Fin m)} {η : ℝ}
    (hη : 0 < η) :
    ((∀ i, 0 ≤ lam i) ∧ (∀ i, G x i ≤ v i) ∧ (∀ i, lam i * (G x i - v i) = 0)) ↔
      posPartProj (lam + η • (G x - v)) = lam := by
  constructor
  · rintro ⟨hlam, hfeas, hcomp⟩; ext i
    simp only [posPartProj_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (hcomp i) with hli | hgi
    · rw [hli, zero_add]
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr (hfeas i)))
    · rw [hgi, mul_zero, add_zero]; exact max_eq_left (hlam i)
  · intro hfix
    have hcoord : ∀ i, max (lam i + η * (G x i - v i)) 0 = lam i := fun i ↦ by
      simpa [posPartProj_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using
        congrArg (fun z ↦ z i) hfix
    have hlam : ∀ i, 0 ≤ lam i := fun i ↦ (le_max_right _ 0).trans_eq (hcoord i)
    have hfeas : ∀ i, G x i ≤ v i := fun i ↦ by
      have hle : lam i + η * (G x i - v i) ≤ lam i := (le_max_left _ 0).trans_eq (hcoord i)
      have hsub : G x i - v i ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hη
      linarith
    refine ⟨hlam, hfeas, fun i ↦ ?_⟩
    by_cases hli : lam i = 0
    · simp [hli]
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm hli)
      have hmax : lam i + η * (G x i - v i) = lam i := by
        have hEq := hcoord i
        rcases max_choice (lam i + η * (G x i - v i)) 0 with h1 | h2 <;> linarith
      have hsub : G x i - v i = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hη.ne'
      rw [hsub, mul_zero]

end FeasibilityAndOrthant

/-! ### Coercive row rank, matrix Gram bridges, and linear KKT pairs -/

section CoerciveRowRankAndKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- Full-row-rank coercivity for `G : E →L[ℝ] EuclideanSpace ℝ (Fin m)`: `w > 0` and
`w * ‖lam‖ ≤ ‖G.adjoint lam‖` for all `lam`. -/
def IsCoerciveRowRank (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (w : ℝ) : Prop :=
  0 < w ∧ ∀ lam : EuclideanSpace ℝ (Fin m), w * ‖lam‖ ≤ ‖G.adjoint lam‖

theorem isCoerciveRowRank_def (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (w : ℝ) :
    IsCoerciveRowRank G w = (0 < w ∧ ∀ lam, w * ‖lam‖ ≤ ‖G.adjoint lam‖) := rfl

@[simp, grind =]
theorem isCoerciveRowRank_iff {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {w : ℝ} :
    IsCoerciveRowRank G w ↔ 0 < w ∧ ∀ lam, w * ‖lam‖ ≤ ‖G.adjoint lam‖ := Iff.rfl

/-- Coercive row rank implies positivity of the lower singular-value constant `w`. -/
theorem IsCoerciveRowRank.pos {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {w : ℝ}
    (hG : IsCoerciveRowRank G w) : 0 < w := hG.1

/-- Coercive row rank gives the adjoint norm lower bound `w * ‖lam‖ ≤ ‖G.adjoint lam‖`. -/
theorem IsCoerciveRowRank.norm_le {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {w : ℝ}
    (hG : IsCoerciveRowRank G w) (lam : EuclideanSpace ℝ (Fin m)) :
    w * ‖lam‖ ≤ ‖G.adjoint lam‖ := hG.2 lam

/-- Under coercive row rank, `G.adjoint` is injective. -/
theorem IsCoerciveRowRank.adjoint_injective {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {w : ℝ}
    (hG : IsCoerciveRowRank G w) : Function.Injective G.adjoint := by
  intro lam₁ lam₂ h
  have hsub : G.adjoint (lam₁ - lam₂) = 0 := by rw [map_sub, h, sub_self]
  have hle : w * ‖lam₁ - lam₂‖ ≤ 0 := by simpa [hsub] using hG.norm_le (lam₁ - lam₂)
  have hnn : 0 ≤ ‖lam₁ - lam₂‖ := norm_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [hG.pos]))

/-- Whenever `0 < m`, any coercive row-rank constant `w` satisfies `w ≤ ‖G‖`. -/
theorem IsCoerciveRowRank.le_opNorm {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {w : ℝ}
    (hG : IsCoerciveRowRank G w) (hm : 0 < m) : w ≤ ‖G‖ := by
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : w ≤ ‖G.adjoint e‖ := by simpa [he] using hG.norm_le e
  have h2 : ‖G.adjoint e‖ ≤ ‖G‖ := by
    have hle := G.adjoint.le_opNorm e
    rwa [he, mul_one, ContinuousLinearMap.adjoint.norm_map] at hle
  exact h1.trans h2

/-- Rectangular matrix-to-CLM map `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)`
built directly from Mathlib's `Matrix.toEuclideanLin` and `LinearMap.toContinuousLinearMap`. -/
noncomputable def matrixToEuclideanCLM {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

theorem matrixToEuclideanCLM_def {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixToEuclideanCLM A = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) := rfl

@[simp, grind =]
theorem matrixToEuclideanCLM_apply {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : matrixToEuclideanCLM A x = Matrix.toEuclideanLin A x := rfl

/-- The adjoint of `matrixToEuclideanCLM A` is `matrixToEuclideanCLM Aᵀ`. -/
theorem adjoint_matrixToEuclideanCLM {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (matrixToEuclideanCLM A).adjoint = matrixToEuclideanCLM Aᵀ := by
  have h : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).adjoint =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A).adjoint :=
    (LinearMap.adjoint_toContinuousLinearMap (Matrix.toEuclideanLin A)).symm
  have hA : (Matrix.toEuclideanLin A).adjoint = Matrix.toEuclideanLin Aᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [matrixToEuclideanCLM_def, matrixToEuclideanCLM_def, h, hA]

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of `matrixToEuclideanCLM A` equals the `L²` operator norm `‖A‖`. -/
theorem norm_matrixToEuclideanCLM {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖matrixToEuclideanCLM A‖ = ‖A‖ := (Matrix.l2_opNorm_def A).symm

/-- For a square matrix `A`, `matrixToEuclideanCLM A` equals `Matrix.toEuclideanCLM (𝕜 := ℝ) A`. -/
theorem matrixToEuclideanCLM_eq_toEuclideanCLM (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixToEuclideanCLM A = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
  ext x i; simp [matrixToEuclideanCLM_apply]

/-- Gram quadratic identity:
`‖(matrixToEuclideanCLM A).adjoint lam‖ ^ 2 = ⟪lam, (A * Aᵀ).toEuclideanCLM lam⟫_ℝ`. -/
theorem norm_adjoint_matrixToEuclideanCLM_sq {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) :
    ‖(matrixToEuclideanCLM A).adjoint lam‖ ^ 2 =
      ⟪lam, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) lam⟫_ℝ := by
  rw [adjoint_matrixToEuclideanCLM, matrixToEuclideanCLM_apply, ← real_inner_self_eq_norm_sq]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin Aᵀ 1 lam
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_one] at h
  rw [h, Matrix.toEuclideanCLM_apply]

/-- **Matrix Gram coercivity criterion** (rectangular `m × n` version): if `0 < w` and
`w ^ 2 * ‖lam‖ ^ 2 ≤ ⟪lam, (A * Aᵀ).toEuclideanCLM lam⟫_ℝ` for all `lam`, then
`matrixToEuclideanCLM A` has `w`-coercive row rank. -/
theorem IsCoerciveRowRank.of_matrix_gram_bound {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : ℝ}
    (hw : 0 < w)
    (hgram : ∀ lam : EuclideanSpace ℝ (Fin m),
      w ^ 2 * ‖lam‖ ^ 2 ≤ ⟪lam, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) lam⟫_ℝ) :
    IsCoerciveRowRank (matrixToEuclideanCLM A) w := by
  refine ⟨hw, fun lam ↦ ?_⟩
  have hsq : (w * ‖lam‖) ^ 2 ≤ ‖(matrixToEuclideanCLM A).adjoint lam‖ ^ 2 := by
    rw [mul_pow, norm_adjoint_matrixToEuclideanCLM_sq]; exact hgram lam
  exact (sq_le_sq₀ (mul_nonneg hw.le (norm_nonneg _)) (norm_nonneg _)).mp hsq

/-- **Full-row-rank Gram positive-definiteness bridge** (rectangular `m × n` version): if
`(A * Aᵀ).PosDef`, then `matrixToEuclideanCLM A` has `w`-coercive row rank for some `w > 0`. -/
theorem IsCoerciveRowRank.exists_of_posDef_gram {n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hgram : (A * Aᵀ).PosDef) :
    ∃ w : ℝ, 0 < w ∧ IsCoerciveRowRank (matrixToEuclideanCLM A) w := by
  obtain ⟨a, _, ha, _, hbound⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ A * Aᵀ) continuous_const
      (fun _ ↦ hgram)
  refine ⟨Real.sqrt a, Real.sqrt_pos.mpr ha,
    IsCoerciveRowRank.of_matrix_gram_bound A (Real.sqrt_pos.mpr ha) fun lam ↦ ?_⟩
  rw [Real.sq_sqrt ha.le, Matrix.inner_toEuclideanCLM]
  have hle := (hbound () lam).1
  rwa [Matrix.toQuadraticForm'_apply] at hle

/-- Square-matrix specialization of `IsCoerciveRowRank.of_matrix_gram_bound`. -/
theorem IsCoerciveRowRank.of_square_matrix_gram_bound (A : Matrix (Fin m) (Fin m) ℝ) {w : ℝ}
    (hw : 0 < w)
    (hgram : ∀ lam : EuclideanSpace ℝ (Fin m),
      w ^ 2 * ‖lam‖ ^ 2 ≤ ⟪lam, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) lam⟫_ℝ) :
    IsCoerciveRowRank (Matrix.toEuclideanCLM (𝕜 := ℝ) A) w := by
  rw [← matrixToEuclideanCLM_eq_toEuclideanCLM]
  exact IsCoerciveRowRank.of_matrix_gram_bound A hw hgram

/-- Square-matrix specialization of `IsCoerciveRowRank.exists_of_posDef_gram`. -/
theorem IsCoerciveRowRank.exists_of_square_posDef_gram {A : Matrix (Fin m) (Fin m) ℝ}
    (hgram : (A * Aᵀ).PosDef) :
    ∃ w : ℝ, 0 < w ∧ IsCoerciveRowRank (Matrix.toEuclideanCLM (𝕜 := ℝ) A) w := by
  rw [← matrixToEuclideanCLM_eq_toEuclideanCLM]
  exact IsCoerciveRowRank.exists_of_posDef_gram hgram

/-- **Linear KKT pair**: `(x, lam)` satisfies primal feasibility `G x ≤ v`, dual nonnegativity
`0 ≤ lam`, complementary slackness `lam i * (G x i - v i) = 0`, and stationarity
`g x + G.adjoint lam = 0`. -/
def IsLinearKKTPair (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
    (g : E → E) (x : E) (lam : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i, G x i ≤ v i) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * (G x i - v i) = 0) ∧
    g x + G.adjoint lam = 0

theorem isLinearKKTPair_def (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (g : E → E) (x : E) (lam : EuclideanSpace ℝ (Fin m)) :
    IsLinearKKTPair G v g x lam =
      ((∀ i, G x i ≤ v i) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * (G x i - v i) = 0) ∧
        g x + G.adjoint lam = 0) := rfl

@[simp, grind =]
theorem isLinearKKTPair_iff {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {g : E → E} {x : E} {lam : EuclideanSpace ℝ (Fin m)} :
    IsLinearKKTPair G v g x lam ↔
      (∀ i, G x i ≤ v i) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * (G x i - v i) = 0) ∧
        g x + G.adjoint lam = 0 := Iff.rfl

/-- Inner-product complementary slackness at a linear KKT pair: `⟪lam, G x - v⟫_ℝ = 0`. -/
theorem IsLinearKKTPair.inner_eq_zero {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {g : E → E} {x : E} {lam : EuclideanSpace ℝ (Fin m)}
    (hkkt : IsLinearKKTPair G v g x lam) : ⟪lam, G x - v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]; exact hkkt.2.2.1 i

/-- **KKT sufficiency for primal minimization**: if `f` is convex on `Set.univ` with Fréchet
gradient `g x` at `x` and `(x, lam)` is a linear KKT pair, then `x` minimizes `f` on
`linearIneqSet G v`. -/
theorem IsLinearKKTPair.isMinOn {f : E → ℝ} {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {g : E → E} {x : E} {lam : EuclideanSpace ℝ (Fin m)}
    (hf : ConvexOn ℝ univ f) (hfg : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hkkt : IsLinearKKTPair G v g x lam) : IsMinOn f (linearIneqSet G v) x := by
  intro y hy
  have htan : f x + ⟪g x, y - x⟫_ℝ ≤ f y := by
    have h0 := (strongConvexOn_zero.mpr hf).add_add_le_of_hasFDerivWithinAt
      (mem_univ x) (mem_univ y) hfg.hasFDerivWithinAt
    simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using h0
  have hinner : ⟪g x, y - x⟫_ℝ = -⟪lam, G y - v⟫_ℝ := by
    rw [eq_neg_of_add_eq_zero_left hkkt.2.2.2, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, map_sub,
      show G y - G x = (G y - v) - (G x - v) by abel, inner_sub_right, hkkt.inner_eq_zero,
      sub_zero]
  have hnonpos := inner_nonpos_of_mem_nonnegOrthant_of_mem_linearIneqSet hkkt.2.1 hy
  change f x ≤ f y; linarith

/-- **KKT sufficiency for global Lagrangian minimization**: if `f` is convex on `Set.univ` with
Fréchet gradient `g x` at `x` and `(x, lam)` is a linear KKT pair, then `x` globally minimizes
`z ↦ f z + ⟪lam, G z - v⟫_ℝ`. -/
theorem IsLinearKKTPair.isMinOn_lagrangian {f : E → ℝ} {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {g : E → E} {x : E} {lam : EuclideanSpace ℝ (Fin m)}
    (hf : ConvexOn ℝ univ f) (hfg : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hkkt : IsLinearKKTPair G v g x lam) : IsMinOn (fun z ↦ f z + ⟪lam, G z - v⟫_ℝ) univ x := by
  intro y _
  have htan : f x + ⟪g x, y - x⟫_ℝ ≤ f y := by
    have h0 := (strongConvexOn_zero.mpr hf).add_add_le_of_hasFDerivWithinAt
      (mem_univ x) (mem_univ y) hfg.hasFDerivWithinAt
    simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using h0
  have hinner : ⟪g x, y - x⟫_ℝ = ⟪lam, G x - v⟫_ℝ - ⟪lam, G y - v⟫_ℝ := by
    rw [eq_neg_of_add_eq_zero_left hkkt.2.2.2, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, map_sub,
      show G y - G x = (G y - v) - (G x - v) by abel, inner_sub_right]
    ring
  change f x + ⟪lam, G x - v⟫_ℝ ≤ f y + ⟪lam, G y - v⟫_ℝ; linarith

/-- **LICQ uniqueness of dual multipliers**: under `w`-coercive row rank, a primal point `x`
admits at most one KKT Lagrange multiplier `lam`. -/
theorem IsLinearKKTPair.unique_dual {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {g : E → E} {x : E}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin m)} {w : ℝ} (hG : IsCoerciveRowRank G w)
    (h₁ : IsLinearKKTPair G v g x lam₁) (h₂ : IsLinearKKTPair G v g x lam₂) : lam₁ = lam₂ :=
  hG.adjoint_injective <| by
    rw [eq_neg_of_add_eq_zero_right h₁.2.2.2, eq_neg_of_add_eq_zero_right h₂.2.2.2]

end CoerciveRowRankAndKKT

/-! ### Quantitative RHS primal–dual sensitivity and planar proper-subspace counterexample -/

section RHSSensitivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

private lemma inner_grad_sub_le_norm_dual_mul_rhs
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v₁ v₂ : EuclideanSpace ℝ (Fin m)}
    {g : E → E} {x₁ x₂ : E} {lam₁ lam₂ : EuclideanSpace ℝ (Fin m)}
    (h₁ : IsLinearKKTPair G v₁ g x₁ lam₁) (h₂ : IsLinearKKTPair G v₂ g x₂ lam₂) :
    ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ ≤ ‖lam₁ - lam₂‖ * ‖v₁ - v₂‖ := by
  have h11 := h₁.inner_eq_zero; have h22 := h₂.inner_eq_zero
  have h12 := inner_nonpos_of_mem_nonnegOrthant_of_mem_linearIneqSet h₁.2.1 h₂.1
  have h21 := inner_nonpos_of_mem_nonnegOrthant_of_mem_linearIneqSet h₂.2.1 h₁.1
  have hdual_ge : ⟪lam₁ - lam₂, v₁ - v₂⟫_ℝ ≤ ⟪lam₁ - lam₂, G (x₁ - x₂)⟫_ℝ := by
    have hexp : ⟪lam₁ - lam₂, G (x₁ - x₂)⟫_ℝ - ⟪lam₁ - lam₂, v₁ - v₂⟫_ℝ =
        ⟪lam₁, G x₁ - v₁⟫_ℝ - ⟪lam₁, G x₂ - v₂⟫_ℝ -
          ⟪lam₂, G x₁ - v₁⟫_ℝ + ⟪lam₂, G x₂ - v₂⟫_ℝ := by
      have hsub : G (x₁ - x₂) - (v₁ - v₂) = (G x₁ - v₁) - (G x₂ - v₂) := by rw [map_sub]; abel
      rw [← inner_sub_right, hsub, inner_sub_left,
        inner_sub_right lam₁ (G x₁ - v₁) (G x₂ - v₂),
        inner_sub_right lam₂ (G x₁ - v₁) (G x₂ - v₂)]
      ring
    linarith
  have hstat : g x₁ - g x₂ = -G.adjoint (lam₁ - lam₂) := by
    rw [eq_neg_of_add_eq_zero_left h₁.2.2.2, eq_neg_of_add_eq_zero_left h₂.2.2.2, map_sub]; abel
  calc
    ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ = -⟪lam₁ - lam₂, G (x₁ - x₂)⟫_ℝ := by
      rw [hstat, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
    _ ≤ -⟪lam₁ - lam₂, v₁ - v₂⟫_ℝ := neg_le_neg hdual_ge
    _ ≤ |⟪lam₁ - lam₂, v₁ - v₂⟫_ℝ| := neg_le_abs _
    _ ≤ ‖lam₁ - lam₂‖ * ‖v₁ - v₂‖ := abs_real_inner_le_norm _ _

/-- **Quantitative RHS dual sensitivity**: if `f` is convex on `Set.univ` with `β`-Lipschitz
Fréchet gradient `g` (`0 < β`) and `G` has `w`-coercive row rank, then any two linear KKT pairs
`(x₁, lam₁)` for `v₁` and `(x₂, lam₂)` for `v₂` satisfy
`‖lam₁ - lam₂‖ ≤ (β / w ^ 2) * ‖v₁ - v₂‖`. -/
theorem norm_dual_sub_le_of_isLinearKKTPair_rhs {f : E → ℝ} {g : E → E} {β w : ℝ}
    (hβ : 0 < β) (hf : ConvexOn ℝ univ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hglip : ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    {v₁ v₂ : EuclideanSpace ℝ (Fin m)} {x₁ x₂ : E} {lam₁ lam₂ : EuclideanSpace ℝ (Fin m)}
    (h₁ : IsLinearKKTPair G v₁ g x₁ lam₁) (h₂ : IsLinearKKTPair G v₂ g x₂ lam₂) :
    ‖lam₁ - lam₂‖ ≤ (β / w ^ 2) * ‖v₁ - v₂‖ := by
  have hcoco := (baillon_haddad_iff hβ hfg).mp ⟨hf, hglip⟩ x₁ x₂
  have hinner := inner_grad_sub_le_norm_dual_mul_rhs h₁ h₂
  have hstat : g x₁ - g x₂ = -G.adjoint (lam₁ - lam₂) := by
    rw [eq_neg_of_add_eq_zero_left h₁.2.2.2, eq_neg_of_add_eq_zero_left h₂.2.2.2, map_sub]; abel
  have hcoerc : w * ‖lam₁ - lam₂‖ ≤ ‖g x₁ - g x₂‖ := by
    rw [hstat, norm_neg]; exact hG.norm_le (lam₁ - lam₂)
  have hsq : w ^ 2 * ‖lam₁ - lam₂‖ ^ 2 ≤ β * (‖lam₁ - lam₂‖ * ‖v₁ - v₂‖) := by
    have h1 := (sq_le_sq₀ (mul_nonneg hG.pos.le (norm_nonneg _)) (norm_nonneg _)).mpr hcoerc
    have h2 : ‖g x₁ - g x₂‖ ^ 2 ≤ β * ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hcoco hβ.le
      have hβ0 : β ≠ 0 := hβ.ne'
      have hlhs : β * ((1 / β) * ‖g x₁ - g x₂‖ ^ 2) = ‖g x₁ - g x₂‖ ^ 2 := by field_simp
      linarith
    calc
      w ^ 2 * ‖lam₁ - lam₂‖ ^ 2 = (w * ‖lam₁ - lam₂‖) ^ 2 := by ring
      _ ≤ ‖g x₁ - g x₂‖ ^ 2 := h1
      _ ≤ β * ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ := h2
      _ ≤ β * (‖lam₁ - lam₂‖ * ‖v₁ - v₂‖) := mul_le_mul_of_nonneg_left hinner hβ.le
  by_cases h0 : ‖lam₁ - lam₂‖ = 0
  · rw [h0]; have hw := hG.pos; positivity
  · have hpos : 0 < ‖lam₁ - lam₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : w ^ 2 * ‖lam₁ - lam₂‖ ≤ β * ‖v₁ - v₂‖ :=
      le_of_mul_le_mul_right (by linarith : (w ^ 2 * ‖lam₁ - lam₂‖) * ‖lam₁ - lam₂‖ ≤
        (β * ‖v₁ - v₂‖) * ‖lam₁ - lam₂‖) hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hG.pos)]; linarith

/-- **Quantitative RHS primal sensitivity**: if `f` is `γ`-strongly convex on `Set.univ` (`0 < γ`)
with `β`-Lipschitz Fréchet gradient `g` (`0 < β`) and `G` has `w`-coercive row rank, then any two
linear KKT pairs `(x₁, lam₁)` for `v₁` and `(x₂, lam₂)` for `v₂` satisfy
`‖x₁ - x₂‖ ≤ (Real.sqrt (β / γ) / w) * ‖v₁ - v₂‖`. -/
theorem norm_primal_sub_le_of_isLinearKKTPair_rhs {f : E → ℝ} {g : E → E} {γ β w : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hglip : ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    {v₁ v₂ : EuclideanSpace ℝ (Fin m)} {x₁ x₂ : E} {lam₁ lam₂ : EuclideanSpace ℝ (Fin m)}
    (h₁ : IsLinearKKTPair G v₁ g x₁ lam₁) (h₂ : IsLinearKKTPair G v₂ g x₂ lam₂) :
    ‖x₁ - x₂‖ ≤ (Real.sqrt (β / γ) / w) * ‖v₁ - v₂‖ := by
  have hconv : ConvexOn ℝ univ f := hf.convexOn (fun r ↦ by positivity)
  have hdual := norm_dual_sub_le_of_isLinearKKTPair_rhs hβ hconv hfg hglip hG h₁ h₂
  have hinner := inner_grad_sub_le_norm_dual_mul_rhs h₁ h₂
  have hmono : γ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ := by
    have hm := (strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ (hfg z).hasFDerivWithinAt)).mp hf x₁ (mem_univ x₁) x₂ (mem_univ x₂)
    simpa only [sub_apply, innerSL_apply_apply, inner_sub_left] using hm
  have hchain : γ * ‖x₁ - x₂‖ ^ 2 ≤ (β / w ^ 2) * ‖v₁ - v₂‖ ^ 2 := by
    calc
      γ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ := hmono
      _ ≤ ‖lam₁ - lam₂‖ * ‖v₁ - v₂‖ := hinner
      _ ≤ ((β / w ^ 2) * ‖v₁ - v₂‖) * ‖v₁ - v₂‖ :=
          mul_le_mul_of_nonneg_right hdual (norm_nonneg _)
      _ = (β / w ^ 2) * ‖v₁ - v₂‖ ^ 2 := by ring
  have hw := hG.pos
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ ((Real.sqrt (β / γ) / w) * ‖v₁ - v₂‖) ^ 2 := by
    have hdiv : ‖x₁ - x₂‖ ^ 2 ≤ (β / γ) / w ^ 2 * ‖v₁ - v₂‖ ^ 2 := by
      rw [div_div, mul_comm γ (w ^ 2), ← div_div, div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith
    have hrhs : ((Real.sqrt (β / γ) / w) * ‖v₁ - v₂‖) ^ 2 = (β / γ) / w ^ 2 * ‖v₁ - v₂‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Operator-norm bound on the Fréchet derivative of a globally `L`-Lipschitz map. -/
theorem opNorm_fderiv_le_of_lipschitz {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {h : F₁ → F₂} {D : F₁ →L[ℝ] F₂} {v : F₁} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ v₁ v₂ : F₁, ‖h v₁ - h v₂‖ ≤ L * ‖v₁ - v₂‖)
    (hD : HasFDerivAt h D v) : ‖D‖ ≤ L :=
  hD.le_of_lip' hL (Filter.Eventually.of_forall fun w ↦ hlip w v)

/-- **2D proper-subspace sharpness counterexample**: on `X = {x | x 1 = 10 * x 0}` with
`f x = (1 / 2) * ‖x‖ ^ 2` (`γ = β = 1`) and `G x = (-x 0)` (`w = 1`), the minimizers at `v₁ = 0`
and `v₂ = -1` are `x₁ = (0, 0)` and `x₂ = (1, 10)` with `‖x₁ - x₂‖ = Real.sqrt 101 > ‖v₁ - v₂‖`. -/
theorem exists_properSubspace_rhsSensitivity_violation :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (X : Set (EuclideanSpace ℝ (Fin 2)))
      (v₁ v₂ : EuclideanSpace ℝ (Fin 1)) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      StrongConvexOn univ 1 f ∧ (∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        (∀ x y, ‖g x - g y‖ ≤ 1 * ‖x - y‖) ∧ IsCoerciveRowRank G 1 ∧ Convex ℝ X ∧
        x₁ ∈ X ∩ linearIneqSet G v₁ ∧ IsMinOn f (X ∩ linearIneqSet G v₁) x₁ ∧
        x₂ ∈ X ∩ linearIneqSet G v₂ ∧ IsMinOn f (X ∩ linearIneqSet G v₂) x₂ ∧
        ‖x₁ - x₂‖ = Real.sqrt 101 ∧ (Real.sqrt (1 / 1) / 1) * ‖v₁ - v₂‖ < ‖x₁ - x₂‖ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (-1 : ℝ) else 0
  let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := matrixToEuclideanCLM A
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 10 * x 0}
  let v₁ : EuclideanSpace ℝ (Fin 1) := 0
  let v₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let x₁ : EuclideanSpace ℝ (Fin 2) := 0
  let x₂ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 10)
  have hG_apply : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 1, G x i = -x 0 := fun x i ↦ by
    fin_cases i
    simp [G, matrixToEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, A]
  have hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x := fun x ↦ hasFDerivAt_half_norm_sq x
  have hf_sc : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun x _ ↦ (hf_deriv x).hasFDerivWithinAt)]
    intro x _ y _
    simp only [sub_apply, innerSL_apply_apply, g, id_eq, one_mul]
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hG_coerc : IsCoerciveRowRank G 1 := by
    refine IsCoerciveRowRank.of_matrix_gram_bound A zero_lt_one fun lam ↦ ?_
    rw [one_pow, one_mul, Matrix.inner_toEuclideanCLM, EuclideanSpace.norm_sq_eq]
    have hAA : (A * Aᵀ) 0 0 = 1 := by simp [A, Matrix.mul_apply]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hAA, one_mul, Real.norm_eq_abs, sq]
    rw [abs_mul_abs_self]
  have hX_conv : Convex ℝ X := by
    intro u hu v hv a b _ _ _
    simp only [X, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    rw [hu, hv]; ring
  have hx1_mem : x₁ ∈ X ∩ linearIneqSet G v₁ :=
    ⟨by simp [X, x₁], fun i ↦ by rw [hG_apply]; simp [x₁, v₁]⟩
  have hx1_min : IsMinOn f (X ∩ linearIneqSet G v₁) x₁ := fun y _ ↦ by
    change f x₁ ≤ f y; simp only [f, x₁, norm_zero, sq, mul_zero]; positivity
  have hx2_mem : x₂ ∈ X ∩ linearIneqSet G v₂ :=
    ⟨by norm_num [X, x₂], fun i ↦ by rw [hG_apply]; simp [x₂, v₂]⟩
  have hx2_min : IsMinOn f (X ∩ linearIneqSet G v₂) x₂ := by
    intro y ⟨hyX, hyF⟩
    have hy0 : 1 ≤ y 0 := by
      have h0 := hyF 0; rw [hG_apply] at h0; simp only [v₂] at h0; linarith
    have hy1 : y 1 = 10 * y 0 := hyX
    have hnorm_y : ‖y‖ ^ 2 = 101 * (y 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hy1]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have hnorm_x2 : ‖x₂‖ ^ 2 = 101 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₂]
    have hsq_ge : (1 : ℝ) ≤ (y 0) ^ 2 := by nlinarith
    change f x₂ ≤ f y; simp only [f, hnorm_y, hnorm_x2]; nlinarith
  have hdist_x : ‖x₁ - x₂‖ = Real.sqrt 101 := by
    have hsq : ‖x₁ - x₂‖ ^ 2 = 101 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₁, x₂]
    rw [← Real.sqrt_sq (norm_nonneg (x₁ - x₂)), hsq]
  have hdist_v : ‖v₁ - v₂‖ = 1 := by
    have hsq : ‖v₁ - v₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; norm_num [v₁, v₂]
    rw [← Real.sqrt_sq (norm_nonneg (v₁ - v₂)), hsq, Real.sqrt_one]
  refine ⟨f, g, G, X, v₁, v₂, x₁, x₂, hf_sc, hf_deriv, fun x y ↦ by simp [g], hG_coerc,
    hX_conv, hx1_mem, hx1_min, hx2_mem, hx2_min, hdist_x, ?_⟩
  rw [hdist_x, hdist_v]; norm_num; exact Real.lt_sqrt_of_sq_lt (by norm_num)

end RHSSensitivity

/-! ### Lagrange dual function, Fenchel conjugate bridge, Danskin gradient, and strong concavity -/

section LagrangeDualDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- The Lagrangian `L(x, lam) = f x + ⟪lam, G x - v⟫_ℝ` for `min { f x | G x ≤ v }`. -/
noncomputable def linearLagrangian (f : E → ℝ) (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (x : E) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + ⟪lam, G x - v⟫_ℝ

theorem linearLagrangian_def (f : E → ℝ) (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (x : E) (lam : EuclideanSpace ℝ (Fin m)) :
    linearLagrangian f G v x lam = f x + ⟪lam, G x - v⟫_ℝ := rfl

/-- The Lagrange dual function `d(lam) = inf_{x : E} (f x + ⟪lam, G x - v⟫_ℝ)`. -/
noncomputable def lagrangeDualFun (f : E → ℝ) (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sInf (Set.range fun x ↦ linearLagrangian f G v x lam)

theorem lagrangeDualFun_def (f : E → ℝ) (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin m)) :
    lagrangeDualFun f G v lam = sInf (Set.range fun x ↦ linearLagrangian f G v x lam) := rfl

/-- The Danskin dual gradient vector `G xHat - v` at a Lagrangian minimizer `xHat`. -/
def lagrangeDualGrad (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
    (xHat : E) : EuclideanSpace ℝ (Fin m) := G xHat - v

theorem lagrangeDualGrad_def (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (xHat : E) : lagrangeDualGrad G v xHat = G xHat - v := rfl

/-- **Weak duality**: if `x ∈ linearIneqSet G v`, `lam ∈ nonnegOrthant m`, and the Lagrangian
is bounded below at `lam`, then `lagrangeDualFun f G v lam ≤ f x`. -/
theorem lagrangeDualFun_le_of_mem_linearIneqSet {f : E → ℝ}
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    {x : E} {lam : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ linearIneqSet G v) (hlam : lam ∈ nonnegOrthant m)
    (hbdd : BddBelow (Set.range fun z ↦ linearLagrangian f G v z lam)) :
    lagrangeDualFun f G v lam ≤ f x := by
  have hle : lagrangeDualFun f G v lam ≤ linearLagrangian f G v x lam := csInf_le hbdd ⟨x, rfl⟩
  have hnonpos := inner_nonpos_of_mem_nonnegOrthant_of_mem_linearIneqSet hlam hx
  rw [linearLagrangian_def] at hle; linarith

end LagrangeDualDefs

section LagrangeDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- **Subdifferential characterization of Lagrangian minimizers**: `-G.adjoint lam` lies in
`TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) xHat` iff `xHat` globally minimizes
`x ↦ linearLagrangian f G v x lam`. -/
theorem neg_adjoint_mem_subdifferential_iff_isMinOn_lagrangian
    {f : E → ℝ} {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {xHat : E} :
    -G.adjoint lam ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) xHat ↔
      IsMinOn (fun x ↦ linearLagrangian f G v x lam) univ xHat := by
  rw [TauCeti.mem_subdifferential_coe_iff, isMinOn_iff]
  simp only [mem_univ, forall_const, linearLagrangian_def]
  have hinner : ∀ x : E,
      innerₗ E (x - xHat) (-G.adjoint lam) = ⟪lam, G xHat - v⟫_ℝ - ⟪lam, G x - v⟫_ℝ := fun x ↦ by
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm (G.adjoint lam) (x - xHat),
      ContinuousLinearMap.adjoint_inner_left, map_sub,
      show G x - G xHat = (G x - v) - (G xHat - v) by abel, inner_sub_right]
    ring
  constructor <;> intro h x <;> have hx := h x <;> [rw [hinner x] at hx; rw [hinner x]] <;> linarith

/-- **Fenchel-conjugate representation of the Lagrange dual**: whenever `xHat` minimizes
`x ↦ linearLagrangian f G v x lam`, `lagrangeDualFun f G v lam = linearLagrangian f G v xHat lam`
and `(lagrangeDualFun f G v lam : EReal) = -f*(-G.adjoint lam) - ⟪lam, v⟫_ℝ`. -/
theorem lagrangeDualFun_eq_neg_fenchelConjugate {f : E → ℝ}
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {xHat : E}
    (hmin : IsMinOn (fun x ↦ linearLagrangian f G v x lam) univ xHat) :
    lagrangeDualFun f G v lam = linearLagrangian f G v xHat lam ∧
      (lagrangeDualFun f G v lam : EReal) =
        -TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (f x : EReal)) (-G.adjoint lam) -
          (⟪lam, v⟫_ℝ : EReal) := by
  have hval : lagrangeDualFun f G v lam = linearLagrangian f G v xHat lam := by
    rw [lagrangeDualFun_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨linearLagrangian f G v xHat lam, fun _ ⟨x, hx⟩ ↦ hx ▸ hmin (mem_univ x)⟩
        ⟨xHat, rfl⟩
    · exact le_csInf ⟨linearLagrangian f G v xHat lam, ⟨xHat, rfl⟩⟩
        fun _ ⟨x, hx⟩ ↦ hx ▸ hmin (mem_univ x)
  have hsub := neg_adjoint_mem_subdifferential_iff_isMinOn_lagrangian.mpr hmin
  have hconj := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hsub
  have hinner : innerₗ E xHat (-G.adjoint lam) = -⟪lam, G xHat⟫_ℝ := by
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm,
      ContinuousLinearMap.adjoint_inner_left]
  refine ⟨hval, ?_⟩
  rw [hval, linearLagrangian_def, hconj, hinner, ← EReal.coe_sub, ← EReal.coe_neg,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff, inner_sub_right]
  ring

private lemma grad_add_adjoint_eq_zero_of_isMinOn_lagrangian {f : E → ℝ} {g : E → E}
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {xHat : E}
    (hfg : HasFDerivAt f (innerSL ℝ (g xHat)) xHat)
    (hmin : IsMinOn (fun x ↦ linearLagrangian f G v x lam) univ xHat) :
    g xHat + G.adjoint lam = 0 := by
  have hL_deriv : HasFDerivAt (fun x ↦ linearLagrangian f G v x lam)
      (innerSL ℝ (g xHat + G.adjoint lam)) xHat := by
    have hlin : HasFDerivAt (fun x ↦ ⟪lam, G x - v⟫_ℝ) (innerSL ℝ (G.adjoint lam)) xHat := by
      have heq : (fun x ↦ ⟪lam, G x - v⟫_ℝ) =
          fun x ↦ innerSL ℝ (G.adjoint lam) x + (-⟪lam, v⟫_ℝ) := by
        ext x
        rw [inner_sub_right, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
          sub_eq_add_neg]
      rw [heq]; exact (innerSL ℝ (G.adjoint lam)).hasFDerivAt.add_const (-⟪lam, v⟫_ℝ)
    have hadd := hfg.add hlin
    have hclm : innerSL ℝ (g xHat) + innerSL ℝ (G.adjoint lam) =
        innerSL ℝ (g xHat + G.adjoint lam) := by ext w; simp
    rwa [hclm] at hadd
  have hzero : innerSL ℝ (g xHat + G.adjoint lam) = 0 :=
    hL_deriv.fderiv ▸ IsLocalMin.fderiv_eq_zero (hmin.isLocalMin univ_mem)
  have hself : ⟪g xHat + G.adjoint lam, g xHat + G.adjoint lam⟫_ℝ = 0 := by
    have h0 := congrArg (fun L : E →L[ℝ] ℝ ↦ L (g xHat + G.adjoint lam)) hzero
    simpa only [innerSL_apply_apply, zero_apply] using h0
  exact inner_self_eq_zero.mp hself

/-- **Primal response Lipschitz continuity**: if `f` is `γ`-strongly convex on `Set.univ` (`0 < γ`)
with Fréchet gradient `g`, and `xHat₁, xHat₂` minimize the Lagrangians at `lam₁, lam₂`, then
`‖xHat₁ - xHat₂‖ ≤ (‖G‖ / γ) * ‖lam₁ - lam₂‖`. -/
theorem norm_lagrangianMin_sub_le {f : E → ℝ} {g : E → E} {γ : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin m)} {xHat₁ xHat₂ : E}
    (h₁ : IsMinOn (fun x ↦ linearLagrangian f G v x lam₁) univ xHat₁)
    (h₂ : IsMinOn (fun x ↦ linearLagrangian f G v x lam₂) univ xHat₂) :
    ‖xHat₁ - xHat₂‖ ≤ (‖G‖ / γ) * ‖lam₁ - lam₂‖ := by
  have hs1 := grad_add_adjoint_eq_zero_of_isMinOn_lagrangian (hfg xHat₁) h₁
  have hs2 := grad_add_adjoint_eq_zero_of_isMinOn_lagrangian (hfg xHat₂) h₂
  have hdiff : g xHat₁ - g xHat₂ = -G.adjoint (lam₁ - lam₂) := by
    rw [eq_neg_of_add_eq_zero_left hs1, eq_neg_of_add_eq_zero_left hs2, map_sub]; abel
  have hmono : γ * ‖xHat₁ - xHat₂‖ ^ 2 ≤ ⟪g xHat₁ - g xHat₂, xHat₁ - xHat₂⟫_ℝ := by
    have hm := (strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ (hfg z).hasFDerivWithinAt)).mp hf xHat₁ (mem_univ xHat₁) xHat₂ (mem_univ xHat₂)
    simpa only [sub_apply, innerSL_apply_apply, inner_sub_left] using hm
  have hcs : ⟪g xHat₁ - g xHat₂, xHat₁ - xHat₂⟫_ℝ ≤ ‖G‖ * ‖lam₁ - lam₂‖ * ‖xHat₁ - xHat₂‖ := by
    calc
      ⟪g xHat₁ - g xHat₂, xHat₁ - xHat₂⟫_ℝ ≤ ‖g xHat₁ - g xHat₂‖ * ‖xHat₁ - xHat₂‖ :=
        real_inner_le_norm _ _
      _ = ‖G.adjoint (lam₁ - lam₂)‖ * ‖xHat₁ - xHat₂‖ := by rw [hdiff, norm_neg]
      _ ≤ (‖G.adjoint‖ * ‖lam₁ - lam₂‖) * ‖xHat₁ - xHat₂‖ :=
          mul_le_mul_of_nonneg_right (G.adjoint.le_opNorm _) (norm_nonneg _)
      _ = ‖G‖ * ‖lam₁ - lam₂‖ * ‖xHat₁ - xHat₂‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
  by_cases h0 : ‖xHat₁ - xHat₂‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖xHat₁ - xHat₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hle : γ * ‖xHat₁ - xHat₂‖ ≤ ‖G‖ * ‖lam₁ - lam₂‖ :=
      le_of_mul_le_mul_right (by nlinarith : (γ * ‖xHat₁ - xHat₂‖) * ‖xHat₁ - xHat₂‖ ≤
        (‖G‖ * ‖lam₁ - lam₂‖) * ‖xHat₁ - xHat₂‖) hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith

/-- **`L_d`-smoothness of the Lagrange dual gradient**:
`‖lagrangeDualGrad G v (xHat lam₁) - lagrangeDualGrad G v (xHat lam₂)‖` is at most
`(‖G‖ ^ 2 / γ) * ‖lam₁ - lam₂‖`. -/
theorem norm_lagrangeDualGrad_sub_le {f : E → ℝ} {g : E → E} {γ : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    {xHat : EuclideanSpace ℝ (Fin m) → E}
    (hxHat : ∀ lam, IsMinOn (fun x ↦ linearLagrangian f G v x lam) univ (xHat lam))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) :
    ‖lagrangeDualGrad G v (xHat lam₁) - lagrangeDualGrad G v (xHat lam₂)‖ ≤
      (‖G‖ ^ 2 / γ) * ‖lam₁ - lam₂‖ := by
  have hsub : lagrangeDualGrad G v (xHat lam₁) - lagrangeDualGrad G v (xHat lam₂) =
      G (xHat lam₁ - xHat lam₂) := by
    rw [lagrangeDualGrad_def, lagrangeDualGrad_def, map_sub]; abel
  have hx := norm_lagrangianMin_sub_le hγ hf hfg (hxHat lam₁) (hxHat lam₂)
  rw [hsub]
  calc
    ‖G (xHat lam₁ - xHat lam₂)‖ ≤ ‖G‖ * ‖xHat lam₁ - xHat lam₂‖ := G.le_opNorm _
    _ ≤ ‖G‖ * ((‖G‖ / γ) * ‖lam₁ - lam₂‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg G)
    _ = (‖G‖ ^ 2 / γ) * ‖lam₁ - lam₂‖ := by ring

/-- **Danskin's theorem for the Lagrange dual function**: `lagrangeDualFun f G v` is Fréchet
differentiable at every `lam` with gradient `lagrangeDualGrad G v (xHat lam)`. -/
theorem hasFDerivAt_lagrangeDualFun {f : E → ℝ} {g : E → E} {γ : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    {xHat : EuclideanSpace ℝ (Fin m) → E}
    (hxHat : ∀ lam, IsMinOn (fun x ↦ linearLagrangian f G v x lam) univ (xHat lam))
    (lam : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (lagrangeDualFun f G v) (innerSL ℝ (lagrangeDualGrad G v (xHat lam))) lam := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hd_eq : ∀ mu, lagrangeDualFun f G v mu = linearLagrangian f G v (xHat mu) mu :=
    fun mu ↦ (lagrangeDualFun_eq_neg_fenchelConjugate (hxHat mu)).1
  have hbound : ∀ h : EuclideanSpace ℝ (Fin m),
      ‖lagrangeDualFun f G v (lam + h) - lagrangeDualFun f G v lam -
          innerSL ℝ (lagrangeDualGrad G v (xHat lam)) h‖ ≤ (‖G‖ ^ 2 / γ) * ‖h‖ ^ 2 := by
    intro h
    have hupper : lagrangeDualFun f G v (lam + h) - lagrangeDualFun f G v lam ≤
        ⟪lagrangeDualGrad G v (xHat lam), h⟫_ℝ := by
      have h1 : linearLagrangian f G v (xHat (lam + h)) (lam + h) ≤
          linearLagrangian f G v (xHat lam) (lam + h) := hxHat (lam + h) (mem_univ (xHat lam))
      rw [hd_eq (lam + h), hd_eq lam, linearLagrangian_def, linearLagrangian_def,
        lagrangeDualGrad_def]
      rw [linearLagrangian_def, linearLagrangian_def,
        inner_add_left lam h (G (xHat lam) - v),
        real_inner_comm (G (xHat lam) - v) h] at h1
      linarith
    have hlower : ⟪lagrangeDualGrad G v (xHat (lam + h)), h⟫_ℝ ≤
        lagrangeDualFun f G v (lam + h) - lagrangeDualFun f G v lam := by
      have h2 : linearLagrangian f G v (xHat lam) lam ≤
          linearLagrangian f G v (xHat (lam + h)) lam := hxHat lam (mem_univ (xHat (lam + h)))
      rw [hd_eq (lam + h), hd_eq lam, linearLagrangian_def, linearLagrangian_def,
        lagrangeDualGrad_def, inner_add_left lam h (G (xHat (lam + h)) - v),
        real_inner_comm (G (xHat (lam + h)) - v) h]
      rw [linearLagrangian_def, linearLagrangian_def] at h2
      linarith
    have hdiff_abs :
        |lagrangeDualFun f G v (lam + h) - lagrangeDualFun f G v lam -
            ⟪lagrangeDualGrad G v (xHat lam), h⟫_ℝ| ≤
          |⟪lagrangeDualGrad G v (xHat (lam + h)) - lagrangeDualGrad G v (xHat lam), h⟫_ℝ| := by
      rw [inner_sub_left, abs_of_nonpos (by linarith)]
      exact (by linarith : -(lagrangeDualFun f G v (lam + h) - lagrangeDualFun f G v lam -
        ⟪lagrangeDualGrad G v (xHat lam), h⟫_ℝ) ≤ -(⟪lagrangeDualGrad G v (xHat (lam + h)), h⟫_ℝ -
          ⟪lagrangeDualGrad G v (xHat lam), h⟫_ℝ)).trans (neg_le_abs _)
    have hlip := norm_lagrangeDualGrad_sub_le hγ hf hfg hxHat (lam + h) lam
    rw [add_sub_cancel_left] at hlip
    rw [Real.norm_eq_abs, innerSL_apply_apply]
    calc
      |lagrangeDualFun f G v (lam + h) - lagrangeDualFun f G v lam -
          ⟪lagrangeDualGrad G v (xHat lam), h⟫_ℝ|
          ≤ |⟪lagrangeDualGrad G v (xHat (lam + h)) - lagrangeDualGrad G v (xHat lam), h⟫_ℝ| :=
            hdiff_abs
      _ ≤ ‖lagrangeDualGrad G v (xHat (lam + h)) - lagrangeDualGrad G v (xHat lam)‖ * ‖h‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ ((‖G‖ ^ 2 / γ) * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
      _ = (‖G‖ ^ 2 / γ) * ‖h‖ ^ 2 := by ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set L : ℝ := ‖G‖ ^ 2 / γ
  have hL : 0 ≤ L := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m))
    (div_pos hc (by linarith : 0 < L + 1))] with h hh
  have hh_lt : ‖h‖ < c / (L + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hLh : L * ‖h‖ ≤ c := by
    have h1 : (L + 1) * ‖h‖ < c := (lt_div_iff₀' (by linarith)).mp hh_lt
    nlinarith [norm_nonneg h]
  calc
    ‖lagrangeDualFun f G v (lam + h) - lagrangeDualFun f G v lam -
        innerSL ℝ (lagrangeDualGrad G v (xHat lam)) h‖ ≤ L * ‖h‖ ^ 2 := hbound h
    _ = (L * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hLh (norm_nonneg h)

/-- **Strong concavity of the Lagrange dual function**: `-lagrangeDualFun f G v` is
`(w ^ 2 / β)`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_neg_lagrangeDualFun {f : E → ℝ} {g : E → E} {γ β w : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hglip : ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    {v : EuclideanSpace ℝ (Fin m)} {xHat : EuclideanSpace ℝ (Fin m) → E}
    (hxHat : ∀ lam, IsMinOn (fun x ↦ linearLagrangian f G v x lam) univ (xHat lam)) :
    StrongConvexOn univ (w ^ 2 / β) (fun lam ↦ -lagrangeDualFun f G v lam) := by
  have hderiv : ∀ lam ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
      HasFDerivWithinAt (fun mu ↦ -lagrangeDualFun f G v mu)
        (-innerSL ℝ (lagrangeDualGrad G v (xHat lam))) univ lam :=
    fun lam _ ↦ (hasFDerivAt_lagrangeDualFun hγ hf hfg hxHat lam).neg.hasFDerivWithinAt
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ hderiv]
  intro lam₁ _ lam₂ _
  have hconv : ConvexOn ℝ univ f := hf.convexOn (fun r ↦ by positivity)
  have hcoco := (baillon_haddad_iff hβ hfg).mp ⟨hconv, hglip⟩ (xHat lam₁) (xHat lam₂)
  have hs1 := grad_add_adjoint_eq_zero_of_isMinOn_lagrangian (hfg (xHat lam₁)) (hxHat lam₁)
  have hs2 := grad_add_adjoint_eq_zero_of_isMinOn_lagrangian (hfg (xHat lam₂)) (hxHat lam₂)
  have hdiff : g (xHat lam₁) - g (xHat lam₂) = -G.adjoint (lam₁ - lam₂) := by
    rw [eq_neg_of_add_eq_zero_left hs1, eq_neg_of_add_eq_zero_left hs2, map_sub]; abel
  have hcoerc : w ^ 2 * ‖lam₁ - lam₂‖ ^ 2 ≤ ‖g (xHat lam₁) - g (xHat lam₂)‖ ^ 2 := by
    have h1 := hG.norm_le (lam₁ - lam₂)
    rw [← norm_neg (G.adjoint (lam₁ - lam₂)), ← hdiff] at h1
    have h2 := (sq_le_sq₀ (mul_nonneg hG.pos.le (norm_nonneg _)) (norm_nonneg _)).mpr h1
    linarith [mul_pow w ‖lam₁ - lam₂‖ 2]
  have hinner_eq :
      ⟪g (xHat lam₁) - g (xHat lam₂), xHat lam₁ - xHat lam₂⟫_ℝ =
        (-innerSL ℝ (lagrangeDualGrad G v (xHat lam₁)) -
          -innerSL ℝ (lagrangeDualGrad G v (xHat lam₂))) (lam₁ - lam₂) := by
    rw [hdiff, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_sub]
    simp only [sub_apply, neg_apply, innerSL_apply_apply, lagrangeDualGrad_def]
    have hgdiff : G (xHat lam₁) - G (xHat lam₂) =
        (G (xHat lam₁) - v) - (G (xHat lam₂) - v) := by abel
    rw [hgdiff, inner_sub_right,
      real_inner_comm (G (xHat lam₁) - v) (lam₁ - lam₂),
      real_inner_comm (G (xHat lam₂) - v) (lam₁ - lam₂)]
    ring
  have hfinal := (mul_le_mul_of_nonneg_left hcoerc (by positivity : 0 ≤ 1 / β)).trans hcoco
  rw [hinner_eq] at hfinal
  have hcoef : (1 / β) * (w ^ 2 * ‖lam₁ - lam₂‖ ^ 2) = (w ^ 2 / β) * ‖lam₁ - lam₂‖ ^ 2 := by ring
  linarith

/-- **Quadratic tangent upper bound for the strongly concave Lagrange dual**. -/
theorem lagrangeDualFun_le_tangent_sub_sq {f : E → ℝ} {g : E → E} {γ β w : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hglip : ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    {v : EuclideanSpace ℝ (Fin m)} {xHat : EuclideanSpace ℝ (Fin m) → E}
    (hxHat : ∀ lam, IsMinOn (fun x ↦ linearLagrangian f G v x lam) univ (xHat lam))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) :
    lagrangeDualFun f G v lam₁ ≤
      lagrangeDualFun f G v lam₂ +
        ⟪lagrangeDualGrad G v (xHat lam₂), lam₁ - lam₂⟫_ℝ -
        (w ^ 2 / β) / 2 * ‖lam₁ - lam₂‖ ^ 2 := by
  have hsc := strongConvexOn_neg_lagrangeDualFun hγ hβ hf hfg hglip hG hxHat
  have hderiv : HasFDerivWithinAt (fun mu ↦ -lagrangeDualFun f G v mu)
      (-innerSL ℝ (lagrangeDualGrad G v (xHat lam₂))) univ lam₂ :=
    (hasFDerivAt_lagrangeDualFun hγ hf hfg hxHat lam₂).neg.hasFDerivWithinAt
  have htan := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ lam₂) (mem_univ lam₁) hderiv
  simp only [neg_apply, innerSL_apply_apply] at htan
  linarith

/-- **Strong duality at a linear KKT pair**: `lagrangeDualFun f G v lam = f x`. -/
theorem lagrangeDualFun_eq_of_isLinearKKTPair {f : E → ℝ}
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    {g : E → E} {x : E} {lam : EuclideanSpace ℝ (Fin m)}
    (hf : ConvexOn ℝ univ f) (hfg : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hkkt : IsLinearKKTPair G v g x lam) : lagrangeDualFun f G v lam = f x := by
  have hval := (lagrangeDualFun_eq_neg_fenchelConjugate (hkkt.isMinOn_lagrangian hf hfg)).1
  rw [hval, linearLagrangian_def, hkkt.inner_eq_zero, add_zero]

end LagrangeDual

/-! ### Nontrivial separation witnesses -/

section Witnesses

/-- **Nontrivial positive and negative separation witnesses for `IsCoerciveRowRank`**: on
`EuclideanSpace ℝ (Fin 2)`, the identity matrix `1` is `1`-coercive, whereas the zero matrix `0`
is not `w`-coercive for any `w : ℝ`. -/
theorem exists_isCoerciveRowRank_and_not :
    IsCoerciveRowRank (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 1) 1 ∧
      ∀ w : ℝ, ¬ IsCoerciveRowRank (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 0) w := by
  refine ⟨?_, ?_⟩
  · refine IsCoerciveRowRank.of_square_matrix_gram_bound (1 : Matrix (Fin 2) (Fin 2) ℝ)
      zero_lt_one fun lam ↦ ?_
    rw [Matrix.transpose_one, mul_one, map_one, one_apply_eq_self,
      real_inner_self_eq_norm_sq, one_pow, one_mul]
  · intro w hw
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hle := hw.norm_le e
    rw [he, mul_one, map_zero, map_zero, zero_apply, norm_zero] at hle
    linarith [hw.pos]

end Witnesses

end Performative
