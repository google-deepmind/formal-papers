/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CartanHadamard
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Instances.Matrix

/-!
# The Hadamard Geometry of Real Positive Definite Matrices

This module equips `posDefCone n` in `SymMatrix n` with `g_P(U, V) = tr (P⁻¹ U P⁻¹ V)`:
* **Cone & metric**: `Matrix.SymMatrix`, `Matrix.posDefCone`,
  `Matrix.traceRiemannianMetric` (`C^∞`), `Matrix.PosDefHadamard n :=
  WithMetric (traceRiemannianMetric n)` (`MetricSpace`, `IsRiemannianManifold`,
  `IsHadamardManifold`, `SimplyConnectedSpace`, `T3Space`, `posDefHadamardEquivPosDefMatrix`).
* **Connection & curvature**: `∇_U V (P) = -(1 / 2) • (U P⁻¹ V + V P⁻¹ U)`, curvature tensor
  `R(U, V) W (P)`, `⟪R(U, V) V, U⟫_P = -(1 / 4) * frobNormSq (A B - B A) ≤ 0`, and `K ≤ 0`.
* **Geodesics & gradients**: `γ(t) = P^(1/2) exp (t • (P^(-1/2) V P^(-1/2))) P^(1/2)` solving
  `γ'' - γ' γ⁻¹ γ' = 0`, `expDomain = Set.univ`, `CompleteSpace`, `ProperSpace`,
  `riemannianEDist ≤ posDefDist`, gradients of `det` and `trace`, strict geodesic convexity of
  `trace` vs flat `det`, and a `Fin 2` negative-curvature witness.

## Main declarations

* `Matrix.SymMatrix`, `Matrix.posDefCone`, `Matrix.convex_posDefCone`
* `Matrix.traceRiemannianMetric`, `Matrix.PosDefHadamard`,
  `Matrix.posDefHadamardEquivPosDefMatrix`, `Matrix.constantField`,
  `Matrix.leviCivitaConnection_posDefHadamard_const`, `Matrix.curvatureTensor_posDefHadamard_eq`,
  `Matrix.inner_curvatureTensor_posDefHadamard_eq`,
  `Matrix.inner_curvatureTensor_posDefHadamard_nonpos`,
  `Matrix.sectionalCurvature_posDefHadamard_nonpos`,
  `Matrix.instIsHadamardManifoldPosDefHadamard`, `Matrix.posDefGeodesic`,
  `Matrix.isGeodesicCurve_posDefHadamard`, `Matrix.expDomain_posDefHadamard_eq_univ`,
  `Matrix.riemannianExp_posDefHadamard_eq`, `Matrix.riemannianEDist_posDefHadamard_le_posDefDist`,
  `Matrix.mgradient_det_posDefHadamard`, `Matrix.mgradient_trace_posDefHadamard`,
  `Matrix.strictConvexOn_trace_posDefGeodesic`, `Matrix.witness_det_posDefGeodesic_const_fin_two`,
  `Matrix.witness_negative_curvature_fin_two`
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Matrix Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

/-! ### 1. Symmetric Matrix Inner Product Space & Open Positive Definite Cone -/

namespace Matrix

/-- Real symmetric `n × n` matrices, packaged as a dedicated structure so its Frobenius inner
product space structure carries no diamond with scoped operator norms on `Matrix n n ℝ`. -/
@[ext]
structure SymMatrix (n : Type*) where
  /-- The underlying `n × n` real matrix. -/
  val : Matrix n n ℝ
  /-- Symmetry condition `valᵀ = val`. -/
  isSymm : val.IsSymm

namespace SymMatrix

section Algebraic

variable {n : Type*}

/-- The inclusion `SymMatrix n → Matrix n n ℝ` is injective. -/
theorem val_injective : Function.Injective (SymMatrix.val : SymMatrix n → Matrix n n ℝ) :=
  fun _ _ h ↦ SymMatrix.ext h

instance instZero : Zero (SymMatrix n) := ⟨⟨0, isSymm_zero⟩⟩

instance instOne [DecidableEq n] : One (SymMatrix n) := ⟨⟨1, isSymm_one⟩⟩

instance instAdd : Add (SymMatrix n) := ⟨fun A B ↦ ⟨A.val + B.val, A.isSymm.add B.isSymm⟩⟩

instance instNeg : Neg (SymMatrix n) := ⟨fun A ↦ ⟨-A.val, A.isSymm.neg⟩⟩

instance instSub : Sub (SymMatrix n) := ⟨fun A B ↦ ⟨A.val - B.val, A.isSymm.sub B.isSymm⟩⟩

instance instSMulNat : SMul ℕ (SymMatrix n) :=
  ⟨fun k A ↦ ⟨k • A.val, by rw [Matrix.IsSymm, Matrix.transpose_smul, A.isSymm.eq]⟩⟩

instance instSMulInt : SMul ℤ (SymMatrix n) :=
  ⟨fun k A ↦ ⟨k • A.val, by rw [Matrix.IsSymm, Matrix.transpose_smul, A.isSymm.eq]⟩⟩

instance instSMulReal : SMul ℝ (SymMatrix n) := ⟨fun c A ↦ ⟨c • A.val, A.isSymm.smul c⟩⟩

@[simp] theorem val_zero : (0 : SymMatrix n).val = 0 := rfl

@[simp] theorem val_one [DecidableEq n] : (1 : SymMatrix n).val = 1 := rfl

@[simp] theorem val_add (A B : SymMatrix n) : (A + B).val = A.val + B.val := rfl

@[simp] theorem val_neg (A : SymMatrix n) : (-A).val = -A.val := rfl

@[simp] theorem val_sub (A B : SymMatrix n) : (A - B).val = A.val - B.val := rfl

@[simp] theorem val_smul (c : ℝ) (A : SymMatrix n) : (c • A).val = c • A.val := rfl

instance instAddCommGroup : AddCommGroup (SymMatrix n) := val_injective.addCommGroup
  SymMatrix.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (SymMatrix n) := val_injective.module ℝ
  { toFun := SymMatrix.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Symmetrization of an arbitrary square matrix: `M ↦ (1 / 2) • (M + Mᵀ)`. -/
def symmetrize (M : Matrix n n ℝ) : SymMatrix n := ⟨(1 / 2 : ℝ) • (M + Mᵀ), by
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]⟩

theorem val_symmetrize (M : Matrix n n ℝ) : (symmetrize M).val = (1 / 2 : ℝ) • (M + Mᵀ) := by
  rw [symmetrize]

@[simp] theorem val_symmetrize_of_isSymm {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (symmetrize M).val = M := by
  ext i j; have hji : M j i = M i j := congrFun (congrFun hM.eq i) j
  rw [val_symmetrize]; simp [hji]; ring

end Algebraic

section InnerProduct

variable {n : Type*} [Fintype n]

private lemma val_mul_self_trace (A : SymMatrix n) :
    (A.val * A.val).trace = ∑ i, ∑ j, A.val i j ^ 2 := by
  rw [show (A.val * A.val).trace = (A.valᵀ * A.val).trace by rw [A.isSymm.eq]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- Frobenius inner product core on `SymMatrix n`, given by `⟪A, B⟫ = (A.val * B.val).trace`. -/
instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ (SymMatrix n) where
  inner A B := (A.val * B.val).trace
  conj_inner_symm A B := by
    simp only [starRingEnd_apply, star_trivial, Matrix.trace_mul_comm A.val B.val]
  add_left _ _ _ := by simp [Matrix.add_mul, Matrix.trace_add]
  smul_left _ _ _ := by simp [Matrix.smul_mul, Matrix.trace_smul]
  re_inner_nonneg A := by
    rw [RCLike.re_to_real, val_mul_self_trace]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  definite A h := by
    have htr : (A.val * A.val).trace = 0 := h
    rw [val_mul_self_trace] at htr; ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _).mp htr i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sq_nonneg _).mp hi j (Finset.mem_univ j))

/-- The Frobenius normed additive commutative group structure on `SymMatrix n`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SymMatrix n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- The Frobenius inner product space structure on `SymMatrix n`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (SymMatrix n) := InnerProductSpace.ofCore _

/-- The Frobenius inner product on `SymMatrix n` equals `tr (A.val * B.val)`. -/
@[simp, grind =] theorem inner_eq_trace (A B : SymMatrix n) :
    inner ℝ A B = (A.val * B.val).trace := rfl

/-- The squared Frobenius norm on `SymMatrix n` equals the sum of squared matrix entries. -/
theorem norm_sq_eq_sum_sq (A : SymMatrix n) : ‖A‖ ^ 2 = ∑ i, ∑ j, A.val i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_trace, val_mul_self_trace]

/-- The `(i, j)` matrix entry as a continuous linear functional on `SymMatrix n`. -/
def entryCLM (i j : n) : SymMatrix n →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun A ↦ A.val i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  1 fun A ↦ by
    rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg A)]
    refine Real.sqrt_le_sqrt ?_; rw [norm_sq_eq_sum_sq]
    exact (Finset.single_le_sum (f := fun b ↦ A.val i b ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b, A.val a b ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

@[simp] theorem entryCLM_apply (i j : n) (A : SymMatrix n) : entryCLM i j A = A.val i j := by
  rw [entryCLM]; rfl

/-- The underlying matrix map `SymMatrix.val : SymMatrix n → Matrix n n ℝ` is continuous. -/
theorem continuous_val : Continuous (SymMatrix.val : SymMatrix n → Matrix n n ℝ) :=
  continuous_matrix fun i j ↦ by
    rw [show (fun A : SymMatrix n ↦ A.val i j) = ⇑(entryCLM i j) from
      funext fun A ↦ (entryCLM_apply i j A).symm]
    exact (entryCLM i j).continuous

/-- `SymMatrix n` is finite-dimensional over `ℝ` for any finite index type `n`. -/
instance instFiniteDimensional {m : Type*} [Finite m] : FiniteDimensional ℝ (SymMatrix m) :=
  let : Fintype m := Fintype.ofFinite m
  let φ : SymMatrix m →ₗ[ℝ] (m × m → ℝ) :=
    { toFun := fun A p ↦ A.val p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  FiniteDimensional.of_injective φ fun _ _ h ↦ SymMatrix.ext <| Matrix.ext fun i j ↦
    congrFun h (i, j)

/-- Symmetrization of `n → n → ℝ` as a continuous linear map into `SymMatrix n`. -/
def symmetrizeCLM : (n → n → ℝ) →L[ℝ] SymMatrix n := LinearMap.toContinuousLinearMap
  { toFun := fun M ↦ symmetrize (Matrix.of M),
    map_add' := fun M N ↦ by ext i j; simp [val_symmetrize, Function.swap]; ring,
    map_smul' := fun c M ↦ by ext i j; simp [val_symmetrize, Function.swap]; ring }

@[simp] theorem symmetrizeCLM_apply (M : n → n → ℝ) :
    symmetrizeCLM M = symmetrize (Matrix.of M) := by rw [symmetrizeCLM]; rfl

end InnerProduct

end SymMatrix

section PosDefCone

variable (n : Type*) [Fintype n]

/-- The open cone of real symmetric positive definite `n × n` matrices in `SymMatrix n`. -/
def posDefCone : Opens (SymMatrix n) where
  carrier := {P : SymMatrix n | P.val.PosDef}
  is_open' := by
    have hset : {P : SymMatrix n | P.val.PosDef} = SymMatrix.val ⁻¹' {M : Matrix n n ℝ |
        ∀ x : n → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} := by
      ext P; rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨fun ⟨_, hpos⟩ x hx ↦ by simpa only [RCLike.re_to_real] using hpos hx,
        fun hpos ↦ ⟨by simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          using P.isSymm.eq, fun {x} hx ↦ by simpa only [RCLike.re_to_real] using hpos x hx⟩⟩
    rw [hset]
    exact (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := n) (𝕜 := ℝ)).preimage
      SymMatrix.continuous_val

variable {n}

@[simp, grind =]
theorem mem_posDefCone_iff {P : SymMatrix n} : P ∈ posDefCone n ↔ P.val.PosDef := Iff.rfl

/-- The positive definite cone `posDefCone n` is convex in `SymMatrix n`. -/
theorem convex_posDefCone : Convex ℝ (posDefCone n : Set (SymMatrix n)) :=
  convex_iff_forall_pos.mpr fun _ hP _ hQ _ _ ha hb _ ↦ (hP.smul ha).add (hQ.smul hb)

instance instNonemptyPosDefCone : Nonempty (posDefCone n) := by
  classical exact ⟨1, Matrix.PosDef.one⟩

instance instContractibleSpacePosDefCone : ContractibleSpace (posDefCone n) := by
  classical exact convex_posDefCone.contractibleSpace ⟨1, Matrix.PosDef.one⟩

instance instSimplyConnectedSpacePosDefCone : SimplyConnectedSpace (posDefCone n) :=
  SimplyConnectedSpace.ofContractible _

instance instT3SpacePosDefCone : T3Space (posDefCone n) := Subtype.t3Space

end PosDefCone

/-! ### 2. Trace Riemannian Metric & `PosDefHadamard` -/

section TraceMetricForm

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isSymm_nonsing_inv {M : Matrix n n ℝ} (hM : M.IsSymm) : M⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.eq]

/-- Symmetric matrix inverse on `SymMatrix n`, preserving symmetry unconditionally. -/
def symInv (P : SymMatrix n) : SymMatrix n := ⟨P.val⁻¹, isSymm_nonsing_inv P.isSymm⟩

@[simp]
theorem val_symInv (P : SymMatrix n) : (symInv P).val = P.val⁻¹ := by rw [symInv]

private lemma contDiffAt_symMatrix_inv_entry {P : SymMatrix n} (hdet : P.val.det ≠ 0) (i j : n) :
    ContDiffAt ℝ ω (fun Q : SymMatrix n ↦ Q.val⁻¹ i j) P := by
  have hcoord : ∀ a b : n, ContDiff ℝ ω (fun Q : SymMatrix n ↦ Q.val a b) := fun a b ↦ by
    rw [show (fun Q : SymMatrix n ↦ Q.val a b) = ⇑(SymMatrix.entryCLM a b) from
      funext fun Q ↦ (SymMatrix.entryCLM_apply a b Q).symm]; exact (SymMatrix.entryCLM a b).contDiff
  have hadj_sm : ContDiff ℝ ω (fun Q : SymMatrix n ↦ Q.val.adjugate i j) := by
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det fun k l ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne hk] using hcoord k l
  rw [show (fun Q : SymMatrix n ↦ Q.val⁻¹ i j) =
      fun Q : SymMatrix n ↦ Q.val.det⁻¹ * Q.val.adjugate i j from
    funext fun Q ↦ by simp [Matrix.inv_def, smul_eq_mul]]
  exact ((ContDiff.matrix_det hcoord).contDiffAt.inv hdet).mul hadj_sm.contDiffAt

private def symInvDeriv (P : SymMatrix n) : SymMatrix n →L[ℝ] SymMatrix n :=
  SymMatrix.symmetrizeCLM.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      { toFun := fun W : SymMatrix n ↦ (-P.val⁻¹ * W.val * P.val⁻¹) i j,
        map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul, add_comm],
        map_smul' := fun (_ : ℝ) _ ↦ by simp })

private lemma hasFDerivAt_symInv {P : SymMatrix n} (hdet : P.val.det ≠ 0) :
    HasFDerivAt symInv (symInvDeriv P) P := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det P.val).2 hdet.isUnit
  have hu' : ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = P.val⁻¹ := by rw [Matrix.coe_units_inv, hu]
  have hambient : HasFDerivAt (Ring.inverse (M₀ := Matrix n n ℝ))
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) P.val⁻¹ P.val⁻¹) P.val := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u; rwa [hu', hu] at h
  let valOp : SymMatrix n →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
    { toFun := SymMatrix.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let matToSym : Matrix n n ℝ →L[ℝ] SymMatrix n := SymMatrix.symmetrizeCLM.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ LinearMap.mkContinuous
      { toFun := fun A : Matrix n n ℝ ↦ A i j, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
        rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j)
  have hsym_ev : (fun Q ↦ matToSym (Ring.inverse (valOp Q))) =ᶠ[𝓝 P] symInv := by
    filter_upwards [(Continuous.matrix_det SymMatrix.continuous_val).continuousAt.eventually_ne
      hdet] with Q hQ
    obtain ⟨v, hv⟩ := (Matrix.isUnit_iff_isUnit_det Q.val).2 hQ.isUnit
    have hv' : Ring.inverse (valOp Q) = Q.val⁻¹ := by
      change Ring.inverse Q.val = Q.val⁻¹; rw [← hv, Ring.inverse_unit, Matrix.coe_units_inv]
    ext i j
    change (SymMatrix.symmetrize (Matrix.of fun i j ↦ (Ring.inverse (valOp Q)) i j)).val i j =
      Q.val⁻¹ i j
    rw [hv', show Matrix.of (fun i j ↦ Q.val⁻¹ i j) = Q.val⁻¹ from rfl,
      SymMatrix.val_symmetrize_of_isSymm (isSymm_nonsing_inv Q.isSymm)]
  refine (matToSym.hasFDerivAt.comp P (hambient.comp P valOp.hasFDerivAt)).congr_of_eventuallyEq
    hsym_ev.symm |>.congr_fderiv ?_
  ext W i j; dsimp only [symInvDeriv, matToSym, valOp]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    SymMatrix.symmetrizeCLM_apply]
  congr 3; ext a b; simp; rfl

private lemma fderiv_symInv_apply {P : SymMatrix n} (hdet : P.val.det ≠ 0) (W : SymMatrix n) :
    (fderiv ℝ symInv P W).val = -P.val⁻¹ * W.val * P.val⁻¹ := by
  rw [(hasFDerivAt_symInv hdet).fderiv]
  have hL : (-P.val⁻¹ * W.val * P.val⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.neg_mul, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, (isSymm_nonsing_inv P.isSymm).eq, W.isSymm.eq, Matrix.mul_assoc]
  rw [show symInvDeriv P W = SymMatrix.symmetrize (-P.val⁻¹ * W.val * P.val⁻¹) from by
      change SymMatrix.symmetrizeCLM _ = _; rw [SymMatrix.symmetrizeCLM_apply]; congr 1,
    SymMatrix.val_symmetrize_of_isSymm hL]

/-- Continuous bilinear pairing `(U, V) ↦ tr (P⁻¹ U P⁻¹ V)` on `SymMatrix n`. -/
def traceMetricForm (P : SymMatrix n) : SymMatrix n →L[ℝ] SymMatrix n →L[ℝ] ℝ :=
  ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
    (P.val⁻¹ i j * P.val⁻¹ k l) • ((SymMatrix.entryCLM j k).smulRight (SymMatrix.entryCLM l i))

theorem traceMetricForm_def (P : SymMatrix n) :
    traceMetricForm P = ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
      (P.val⁻¹ i j * P.val⁻¹ k l) • ((SymMatrix.entryCLM j k).smulRight (SymMatrix.entryCLM l i)) :=
  by rw [traceMetricForm]

@[simp, grind =] theorem traceMetricForm_apply (P U V : SymMatrix n) :
    traceMetricForm P U V = (P.val⁻¹ * U.val * P.val⁻¹ * V.val).trace := by
  rw [traceMetricForm_def]; simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, SymMatrix.entryCLM_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  calc ∑ k : n, ∑ j : n, ∑ l : n, P.val⁻¹ i j * P.val⁻¹ k l * (U.val j k * V.val l i)
      = ∑ k : n, ∑ l : n, ∑ j : n, P.val⁻¹ i j * U.val j k * P.val⁻¹ k l * V.val l i :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ l : n, ∑ k : n, ∑ j : n, P.val⁻¹ i j * U.val j k * P.val⁻¹ k l * V.val l i :=
        Finset.sum_comm

private lemma traceMetricForm_symm (P U V : SymMatrix n) :
    traceMetricForm P U V = traceMetricForm P V U := by
  have hP : P.val⁻¹ᵀ = P.val⁻¹ := (isSymm_nonsing_inv P.isSymm).eq
  rw [traceMetricForm_apply, traceMetricForm_apply]
  calc (P.val⁻¹ * U.val * P.val⁻¹ * V.val).trace
      = ((P.val⁻¹ * U.val * P.val⁻¹ * V.val)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (V.val * P.val⁻¹ * U.val * P.val⁻¹).trace := by
        simp only [Matrix.transpose_mul, hP, U.isSymm.eq, V.isSymm.eq, Matrix.mul_assoc]
    _ = (P.val⁻¹ * V.val * P.val⁻¹ * U.val).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

private lemma rpow_neg_half_isSymm {P : Matrix n n ℝ} (hP : P.PosDef) :
    (Matrix.PosDefMatrix.invSqrt ⟨P, hP⟩ : Matrix n n ℝ).IsSymm := by
  have hH := (Matrix.PosDefMatrix.invSqrt ⟨P, hP⟩).prop.1; rwa [Matrix.isHermitian_iff_isSymm] at hH

private lemma rpow_neg_half_sq {P : Matrix n n ℝ} (hP : P.PosDef) :
    (Matrix.PosDefMatrix.invSqrt ⟨P, hP⟩ : Matrix n n ℝ) *
      (Matrix.PosDefMatrix.invSqrt ⟨P, hP⟩ : Matrix n n ℝ) = P⁻¹ := by
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  rw [Matrix.PosDefMatrix.coe_invSqrt, ← CFC.rpow_add hP.isUnit,
    show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
    ← hP.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv hP.isUnit.unit, Matrix.coe_units_inv]

private lemma traceMetricForm_self_eq_frobNormSq {P : Matrix n n ℝ} (hP : P.PosDef)
    (U : SymMatrix n) : (P⁻¹ * U.val * P⁻¹ * U.val).trace = Matrix.PosDefMatrix.frobNormSq
      ((Matrix.PosDefMatrix.invSqrt ⟨P, hP⟩ : Matrix n n ℝ) * U.val *
        (Matrix.PosDefMatrix.invSqrt ⟨P, hP⟩ : Matrix n n ℝ)) := by
  let S : Matrix n n ℝ := Matrix.PosDefMatrix.invSqrt ⟨P, hP⟩
  let A : SymMatrix n := ⟨S * U.val * S, by rw [Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, (rpow_neg_half_isSymm hP).eq, U.isSymm.eq, Matrix.mul_assoc]⟩
  rw [← rpow_neg_half_sq hP]
  change ((S * S) * U.val * (S * S) * U.val).trace = Matrix.PosDefMatrix.frobNormSq (S * U.val * S)
  rw [Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul, show (S * U.val * S)ᵀ = A.val from
    A.isSymm.eq]
  calc ((S * S) * U.val * (S * S) * U.val).trace
      = (S * (S * U.val * S * S * U.val)).trace := by simp only [Matrix.mul_assoc]
    _ = ((S * U.val * S * S * U.val) * S).trace := Matrix.trace_mul_comm _ _
    _ = (A.val * (S * U.val * S)).trace := by simp only [A, Matrix.mul_assoc]

private lemma traceMetricForm_pos {P : SymMatrix n} (hP : P.val.PosDef) {U : SymMatrix n}
    (hU : U ≠ 0) : 0 < traceMetricForm P U U := by
  rw [traceMetricForm_apply, traceMetricForm_self_eq_frobNormSq hP U]
  let Ppd : Matrix.PosDefMatrix n := ⟨P.val, hP⟩; let A := Ppd.invSqrt.val * U.val * Ppd.invSqrt.val
  have hA0 : A ≠ 0 := fun h0 ↦ hU <| SymMatrix.ext <| by
    have hmul := congrArg (fun M ↦ Ppd.sqrt.val * M * Ppd.sqrt.val) h0
    simp only [Matrix.zero_mul, Matrix.mul_zero] at hmul
    have hUeq : Ppd.sqrt.val * A * Ppd.sqrt.val = U.val := by
      simp only [A, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ppd.sqrt.val Ppd.invSqrt.val,
        Matrix.PosDefMatrix.sqrt_mul_invSqrt Ppd, Matrix.one_mul,
        Matrix.PosDefMatrix.invSqrt_mul_sqrt Ppd, Matrix.mul_one]
    exact hUeq.symm.trans hmul
  rw [← Matrix.PosDefMatrix.frobNorm_sq]
  exact sq_pos_iff.mpr ((Matrix.PosDefMatrix.frobNorm_eq_zero_iff A).not.mpr hA0)

private lemma contDiffAt_traceMetricForm {P : SymMatrix n} (hdet : P.val.det ≠ 0) :
    ContDiffAt ℝ ∞ traceMetricForm P := by
  rw [show traceMetricForm = fun Q : SymMatrix n ↦ ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
      (Q.val⁻¹ i j * Q.val⁻¹ k l) • ((SymMatrix.entryCLM j k).smulRight (SymMatrix.entryCLM l i))
    from funext fun Q ↦ traceMetricForm_def Q]
  exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    ContDiffAt.sum fun l _ ↦ (((contDiffAt_symMatrix_inv_entry hdet i j).of_le le_top).mul
      ((contDiffAt_symMatrix_inv_entry hdet k l).of_le le_top)).smul contDiffAt_const

private def traceMetricBundleForm (Q : SymMatrix n) :
    TangentSpace 𝓘(ℝ, SymMatrix n) Q →L[ℝ] TangentSpace 𝓘(ℝ, SymMatrix n) Q →L[ℝ] ℝ :=
  (traceMetricForm Q).bilinearComp (NormedSpace.fromTangentSpace Q).toContinuousLinearMap
    (NormedSpace.fromTangentSpace Q).toContinuousLinearMap

private lemma isVonNBounded_traceRiemannianMetric (P : posDefCone n) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace 𝓘(ℝ, SymMatrix n) P |
      restrictOpenTangentSpaceBilinear traceMetricBundleForm (posDefCone n) P v v < 1} := by
  refine (((traceMetricForm P.val).isVonNBounded_setOf_lt_one_of_pos fun _ hv ↦
    traceMetricForm_pos P.property hv).image ((NormedSpace.fromTangentSpace
        (P : SymMatrix n)).symm.trans
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, SymMatrix n)) P).symm).toContinuousLinearMap).subset ?_
  intro v hv; refine ⟨NormedSpace.fromTangentSpace (P : SymMatrix n)
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, SymMatrix n)) P v), ?_, by
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.symm_apply_apply]⟩
  rw [Set.mem_ofPred_eq, restrictOpenTangentSpaceBilinear_apply] at hv; exact hv

end TraceMetricForm

/-- The smooth affine-invariant trace Riemannian metric `g_P(U, V) = tr (P⁻¹ U P⁻¹ V)` on the
open positive definite cone `Matrix.posDefCone n`. -/
def traceRiemannianMetric (n : Type*) [Fintype n] [DecidableEq n] :
    ContMDiffRiemannianMetric 𝓘(ℝ, SymMatrix n) ∞ (SymMatrix n)
      (fun P : posDefCone n ↦ TangentSpace 𝓘(ℝ, SymMatrix n) P) where
  inner P := restrictOpenTangentSpaceBilinear traceMetricBundleForm (posDefCone n) P
  symm P _ _ := by
    rw [restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply]
    exact traceMetricForm_symm P.val _ _
  pos P U hU := by
    rw [restrictOpenTangentSpaceBilinear_apply]
    exact traceMetricForm_pos P.property
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, SymMatrix n)) P).map_ne_zero_iff.mpr hU)
  isVonNBounded := isVonNBounded_traceRiemannianMetric
  contMDiff P := by
    refine contMDiffAt_restrictOpenTangentSpaceBilinear (x := P) ?_; rw [contMDiffAt_section_iff]
    refine (contDiffAt_traceMetricForm P.property.det_pos.ne').contMDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun Q ↦ ?_)
    ext U V; dsimp only
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := (P : SymMatrix n)) (x := Q) (by simp)]
    have hcc (Z : SymMatrix n) : tangentCoordChange 𝓘(ℝ, SymMatrix n) (P : SymMatrix n) Q Q Z = Z :=
      tangentCoordChange_self (I := 𝓘(ℝ, SymMatrix n)) (x := Q) (by simp)
    rw [hcc U, hcc V]; rfl

@[simp, grind =] theorem traceRiemannianMetric_inner {n : Type*} [Fintype n] [DecidableEq n]
    (P : posDefCone n) (U V : TangentSpace 𝓘(ℝ, SymMatrix n) P) :
    (traceRiemannianMetric n).inner P U V =
      (P.val.val⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P U).val *
        P.val.val⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P V).val).trace := by
  rw [traceRiemannianMetric]; change restrictOpenTangentSpaceBilinear traceMetricBundleForm
    (posDefCone n) P U V = _
  rw [restrictOpenTangentSpaceBilinear_apply, tangentSpaceOpenEquiv_apply,
    tangentSpaceOpenEquiv_apply]
  change traceMetricForm P.val (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P U)
    (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P V) = _; rw [traceMetricForm_apply]

/-- The Hadamard Riemannian manifold of real symmetric `n × n` positive definite matrices equipped
with the affine-invariant trace metric `tr (P⁻¹ U P⁻¹ V)`. -/
abbrev PosDefHadamard (n : Type*) [Fintype n] [DecidableEq n] : Type _ :=
  TauCeti.WithMetric (traceRiemannianMetric n)

section Instances

variable {n : Type*} [Fintype n] [DecidableEq n]

instance instRegularSpacePosDefHadamard : RegularSpace (PosDefHadamard n) :=
  (WithMetric.homeomorph (traceRiemannianMetric n)).isInducing.regularSpace

instance instT0SpacePosDefHadamard : T0Space (PosDefHadamard n) :=
  (WithMetric.homeomorph (traceRiemannianMetric n)).isEmbedding.t0Space

instance instContractibleSpacePosDefHadamard : ContractibleSpace (PosDefHadamard n) :=
  (WithMetric.homeomorph (traceRiemannianMetric n)).contractibleSpace

instance instSimplyConnectedSpacePosDefHadamard : SimplyConnectedSpace (PosDefHadamard n) :=
  SimplyConnectedSpace.ofContractible _

/-- The Riemannian metric space structure on `PosDefHadamard n` induced by `traceRiemannianMetric`,
sharing its manifold topology definitionally and avoiding `Subtype.pseudoMetricSpace`. -/
@[reducible] instance instMetricSpacePosDefHadamard : MetricSpace (PosDefHadamard n) :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, SymMatrix n) (PosDefHadamard n)

instance instIsRiemannianManifoldPosDefHadamard :
    IsRiemannianManifold 𝓘(ℝ, SymMatrix n) (PosDefHadamard n) := inferInstance

/-- Underlying symmetric matrix of a point in `PosDefHadamard n`. -/
@[expose] def PosDefHadamard.sym (P : PosDefHadamard n) : SymMatrix n := P.ofWithMetric.val

/-- Underlying `n × n` matrix of a point in `PosDefHadamard n`. -/
@[expose] def PosDefHadamard.mat (P : PosDefHadamard n) : Matrix n n ℝ := P.ofWithMetric.val.val

/-- Positive definiteness of `P.mat`. -/
theorem PosDefHadamard.posDef (P : PosDefHadamard n) : P.mat.PosDef := P.ofWithMetric.property

/-- Symmetry of `P.mat`. -/
theorem PosDefHadamard.isSymm (P : PosDefHadamard n) : P.mat.IsSymm := P.ofWithMetric.val.isSymm

@[ext] theorem PosDefHadamard.ext {P Q : PosDefHadamard n} (h : P.mat = Q.mat) : P = Q :=
  WithMetric.ext (Subtype.ext (SymMatrix.ext h))

instance instOnePosDefHadamard : One (PosDefHadamard n) :=
  ⟨WithMetric.toWithMetric (traceRiemannianMetric n) ⟨1, mem_posDefCone_iff.mpr Matrix.PosDef.one⟩⟩

@[simp] theorem PosDefHadamard.mat_one : ((1 : PosDefHadamard n).mat) = 1 := rfl

@[simp] theorem PosDefHadamard.sym_one : ((1 : PosDefHadamard n).sym) = 1 := rfl

/-- Canonical bijection between `PosDefHadamard n` and `Matrix.PosDefMatrix n`. -/
@[expose] def posDefHadamardEquivPosDefMatrix : PosDefHadamard n ≃ Matrix.PosDefMatrix n where
  toFun P := ⟨P.mat, P.posDef⟩
  invFun Q := WithMetric.toWithMetric (traceRiemannianMetric n)
    ⟨⟨Q.val, Matrix.isHermitian_iff_isSymm.mp Q.prop.1⟩, mem_posDefCone_iff.mpr Q.prop⟩
  left_inv P := by cases P; rfl
  right_inv Q := by cases Q; rfl

@[simp] theorem posDefHadamardEquivPosDefMatrix_apply (P : PosDefHadamard n) :
    (posDefHadamardEquivPosDefMatrix P : Matrix n n ℝ) = P.mat := rfl

@[simp] theorem posDefHadamardEquivPosDefMatrix_symm_apply (Q : Matrix.PosDefMatrix n) :
    (posDefHadamardEquivPosDefMatrix.symm Q).mat = Q.val := rfl

@[simp, grind =] theorem inner_posDefHadamard (P : PosDefHadamard n)
    (U V : TangentSpace 𝓘(ℝ, SymMatrix n) P) : inner ℝ U V =
      (P.mat⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P U).val *
        P.mat⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P V).val).trace := by
  rw [WithMetric.inner_def, traceRiemannianMetric_inner,
    WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]; rfl

end Instances

/-! ### 3. Levi-Civita Connection & Nonpositive Curvature -/

section ConnectionAndCurvature

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "J" => 𝓘(ℝ, SymMatrix n)

/-- Constant coordinate vector field on the open positive definite cone `posDefCone n`. -/
def coneConstantField (U : SymMatrix n) (P : posDefCone n) : TangentSpace J P :=
  (tangentSpaceCastModel J P).symm U

omit [DecidableEq n] in
@[simp] theorem coneConstantField_apply (U : SymMatrix n) (P : posDefCone n) :
    coneConstantField U P = (tangentSpaceCastModel J P).symm U := by rw [coneConstantField]

/-- Constant coordinate vector field on `PosDefHadamard n`. -/
def constantField (U : SymMatrix n) (P : PosDefHadamard n) : TangentSpace J P :=
  (tangentSpaceCastModel J P).symm U

@[simp] theorem constantField_apply (U : SymMatrix n) (P : PosDefHadamard n) :
    constantField U P = (tangentSpaceCastModel J P).symm U := by rw [constantField]

private theorem contMDiff_sym :
    ContMDiff J J ω (PosDefHadamard.sym : PosDefHadamard n → SymMatrix n) :=
  (contMDiff_subtypeVal (I := J) (U := posDefCone n)).comp
    (WithMetric.contMDiff_ofWithMetric (g := traceRiemannianMetric n))

private theorem mfderiv_sym (P : PosDefHadamard n) :
    mfderiv J J (PosDefHadamard.sym : PosDefHadamard n → SymMatrix n) P =
      ((tangentSpaceCastModel J P).trans
        (NormedSpace.fromTangentSpace P.sym).symm).toContinuousLinearMap := by
  rw [show (PosDefHadamard.sym : PosDefHadamard n → SymMatrix n) =
      (Subtype.val : posDefCone n → SymMatrix n) ∘ WithMetric.ofWithMetric from rfl,
    mfderiv_comp P ((contMDiff_subtypeVal (I := J) (U := posDefCone n) (n := 1)
      P.ofWithMetric).mdifferentiableAt one_ne_zero)
      (WithMetric.hasMFDerivAt_ofWithMetric P).mdifferentiableAt,
    mfderiv_subtype_val, (WithMetric.hasMFDerivAt_ofWithMetric P).mfderiv]
  ext U; simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply]
  exact tangentSpaceOpenEquiv_apply (I := J) P.ofWithMetric U

private theorem mpullback_const_field (U : SymMatrix n) :
    VectorField.mpullback J J (PosDefHadamard.sym : PosDefHadamard n → SymMatrix n)
      (fun _ : SymMatrix n ↦ U : ∀ y : SymMatrix n, TangentSpace J y) = constantField U := by
  let A : ∀ y : SymMatrix n, TangentSpace J y := fun _ ↦ U
  change VectorField.mpullback J J PosDefHadamard.sym A = constantField U; funext P
  rw [VectorField.mpullback_apply, mfderiv_sym P, ContinuousLinearMap.inverse_equiv,
    constantField_apply]; rfl

/-- Constant coordinate vector fields on `PosDefHadamard n` are `C^∞` sections. -/
theorem contMDiff_constantField (U : SymMatrix n) :
    ContMDiff J ((J).prod J) ∞ (fun P : PosDefHadamard n ↦
      (⟨P, constantField U P⟩ : TangentBundle J (PosDefHadamard n))) := by
  rw [← mpullback_const_field U]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := U))).mpullback_vectorField (contMDiff_sym.of_le le_top)
      (fun P ↦ by rw [mfderiv_sym P]; exact ContinuousLinearMap.isInvertible_equiv) (le_refl _)

private theorem mdifferentiableAt_constantField (U : SymMatrix n) (P : PosDefHadamard n) :
    MDifferentiableAt J ((J).prod J) (fun Q : PosDefHadamard n ↦
      (⟨Q, constantField U Q⟩ : TangentBundle J (PosDefHadamard n))) P :=
  (contMDiff_constantField U P).mdifferentiableAt (by simp)

/-- Constant coordinate vector fields on `PosDefHadamard n` have vanishing Lie bracket. -/
@[simp] theorem mlieBracket_constantField (U V : SymMatrix n) (P : PosDefHadamard n) :
    VectorField.mlieBracket J (constantField U) (constantField V) P = 0 := by
  rw [← mpullback_const_field U, ← mpullback_const_field V]
  have h := VectorField.mpullback_mlieBracket (I := J) (I' := J)
    (f := (PosDefHadamard.sym : PosDefHadamard n → SymMatrix n))
    (V := fun _ : SymMatrix n ↦ U) (W := fun _ : SymMatrix n ↦ V)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (contMDiff_sym.of_le (show (2 : ℕ∞ω) ≤ ω from le_top) P) (by simp)
  rw [← h]; simp only [VectorField.mpullback, VectorField.mlieBracket_const_model_space, map_zero]

private theorem mvfderiv_comp_sym {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : SymMatrix n → F} {P : PosDefHadamard n} (hf : DifferentiableAt ℝ f P.sym)
    (W : SymMatrix n) :
    mvfderiv J (f ∘ PosDefHadamard.sym) P (constantField W P) = fderiv ℝ f P.sym W := by
  rw [mvfderiv_comp_apply P hf.mdifferentiableAt
      ((contMDiff_sym (n := n) P).mdifferentiableAt (by simp)),
    mfderiv_sym P, mvfderiv_eq_fderiv, constantField_apply]; rfl

omit [DecidableEq n] in
private lemma trace_cycle6 (A B C D E F : Matrix n n ℝ) :
    (A * B * C * D * E * F).trace = (C * D * E * F * A * B).trace := by
  calc (A * B * C * D * E * F).trace
      = ((A * B) * (C * D * E * F)).trace := by simp only [Matrix.mul_assoc]
    _ = ((C * D * E * F) * (A * B)).trace := Matrix.trace_mul_comm _ _
    _ = (C * D * E * F * A * B).trace := by simp only [Matrix.mul_assoc]

private lemma mvfderiv_inner_constantField (U V W : SymMatrix n) (P : PosDefHadamard n) :
    mvfderiv J (fun Q : PosDefHadamard n ↦ inner ℝ (constantField U Q) (constantField V Q)) P
        (constantField W P) = -((P.mat⁻¹ * U.val * P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace +
          (P.mat⁻¹ * V.val * P.mat⁻¹ * U.val * P.mat⁻¹ * W.val).trace) := by
  let B : SymMatrix n →L[ℝ] SymMatrix n →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap
    (LinearMap.mk₂ ℝ (fun A C : SymMatrix n ↦ (A.val * U.val * C.val * V.val).trace)
      (fun _ _ _ ↦ by simp [Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ ↦ by simp [Matrix.trace_smul])
      (fun _ _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ ↦ by simp [Matrix.trace_smul]))
  have hB (A C : SymMatrix n) : B A C = (A.val * U.val * C.val * V.val).trace := rfl
  have heq : (fun Q : PosDefHadamard n ↦ inner ℝ (constantField U Q) (constantField V Q)) =
      (fun Q : SymMatrix n ↦ B (symInv Q) (symInv Q)) ∘ PosDefHadamard.sym := by
    funext Q; simp only [Function.comp_apply, inner_posDefHadamard, constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply, hB, val_symInv]; rfl
  have hd_inv := (hasFDerivAt_symInv (P := P.sym) P.posDef.det_pos.ne').differentiableAt
  have hg_deriv : HasFDerivAt (fun Q : SymMatrix n ↦ B (symInv Q) (symInv Q))
      ((B (symInv P.sym)).comp (fderiv ℝ symInv P.sym) +
        (B.comp (fderiv ℝ symInv P.sym)).flip (symInv P.sym)) P.sym :=
    (B.hasFDerivAt.comp P.sym hd_inv.hasFDerivAt).clm_apply hd_inv.hasFDerivAt
  rw [heq, mvfderiv_comp_sym hg_deriv.differentiableAt W, hg_deriv.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hB,
    val_symInv, fderiv_symInv_apply (P := P.sym) P.posDef.det_pos.ne' W]
  have hneg1 : (P.sym.val⁻¹ * U.val * (-P.sym.val⁻¹ * W.val * P.sym.val⁻¹) * V.val) =
      -(P.mat⁻¹ * U.val * P.mat⁻¹ * W.val * P.mat⁻¹ * V.val) := by
    simp [PosDefHadamard.sym, PosDefHadamard.mat, Matrix.mul_assoc]
  have hneg2 : ((-P.sym.val⁻¹ * W.val * P.sym.val⁻¹) * U.val * P.sym.val⁻¹ * V.val) =
      -(P.mat⁻¹ * W.val * P.mat⁻¹ * U.val * P.mat⁻¹ * V.val) := by
    simp [PosDefHadamard.sym, PosDefHadamard.mat, Matrix.mul_assoc]
  rw [hneg1, hneg2, Matrix.trace_neg, Matrix.trace_neg,
    show (P.mat⁻¹ * U.val * P.mat⁻¹ * W.val * P.mat⁻¹ * V.val).trace = (P.mat⁻¹ * V.val * P.mat⁻¹
      * U.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6, trace_cycle6],
    show (P.mat⁻¹ * W.val * P.mat⁻¹ * U.val * P.mat⁻¹ * V.val).trace =
      (P.mat⁻¹ * U.val * P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6]]; ring

/-- Symmetry of `U P⁻¹ V + V P⁻¹ U` for symmetric `U`, `V` and `P : PosDefHadamard n`. -/
theorem isSymm_mul_inv_mul_add (P : PosDefHadamard n) (U V : SymMatrix n) :
    (U.val * P.mat⁻¹ * V.val + V.val * P.mat⁻¹ * U.val).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_nonsing_inv P.isSymm).eq,
    U.isSymm.eq, V.isSymm.eq, Matrix.mul_assoc, Matrix.mul_assoc, add_comm]

/-- **Levi-Civita connection on constant coordinate fields.** On `PosDefHadamard n`,
`∇_U V (P) = -(1 / 2) • (U P⁻¹ V + V P⁻¹ U)`. -/
@[simp] theorem leviCivitaConnection_posDefHadamard_const (P : PosDefHadamard n)
    (U V : SymMatrix n) :
    tangentSpaceCastModel J P (CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)
        (constantField V) P ((tangentSpaceCastModel J P).symm U)) =
      -(1 / 2 : ℝ) • ⟨U.val * P.mat⁻¹ * V.val + V.val * P.mat⁻¹ * U.val,
        isSymm_mul_inv_mul_add P U V⟩ := by
  rw [← constantField_apply U P]; apply (tangentSpaceCastModel J P).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]; apply ext_inner_right ℝ; intro W_t
  obtain ⟨W, rfl⟩ := (tangentSpaceCastModel J P).symm.surjective W_t
  have h := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul (I := J)
    (M := PosDefHadamard n) (X := constantField U) (Y := constantField V) (Z := constantField W)
    (mdifferentiableAt_constantField U P) (mdifferentiableAt_constantField V P)
    (mdifferentiableAt_constantField W P)
  rw [TauCeti.Manifold.koszul_apply] at h; simp only [mlieBracket_constantField, inner_zero_left,
    mvfderiv_inner_constantField, sub_zero] at h
  rw [show (P.mat⁻¹ * V.val * P.mat⁻¹ * W.val * P.mat⁻¹ * U.val).trace = (P.mat⁻¹ * U.val *
      P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6, trace_cycle6],
    show (P.mat⁻¹ * W.val * P.mat⁻¹ * V.val * P.mat⁻¹ * U.val).trace =
      (P.mat⁻¹ * V.val * P.mat⁻¹ * U.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6],
    show (P.mat⁻¹ * W.val * P.mat⁻¹ * U.val * P.mat⁻¹ * V.val).trace =
      (P.mat⁻¹ * U.val * P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6],
    show (P.mat⁻¹ * U.val * P.mat⁻¹ * W.val * P.mat⁻¹ * V.val).trace = (P.mat⁻¹ * V.val *
      P.mat⁻¹ * U.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6, trace_cycle6]] at h
  have hinner : inner ℝ (CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)
      (constantField V) P (constantField U P)) ((tangentSpaceCastModel J P).symm W) =
      -(1 / 2 : ℝ) * ((P.mat⁻¹ * U.val * P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace +
        (P.mat⁻¹ * V.val * P.mat⁻¹ * U.val * P.mat⁻¹ * W.val).trace) := by
    rw [← constantField_apply W P]; linarith
  rw [hinner, inner_posDefHadamard]; simp only [ContinuousLinearEquiv.apply_symm_apply,
    SymMatrix.val_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]

private lemma eventually_trivializationAt_symm_eq (P : PosDefHadamard n) :
    ∀ᶠ Q in 𝓝 P, ∀ V : SymMatrix n,
      (trivializationAt (SymMatrix n) (TangentSpace J) P).symm Q V = constantField V Q := by
  have hmem := (trivializationAt (SymMatrix n) (TangentSpace J) P).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (SymMatrix n) (TangentSpace J) P)
  have hmem₀ : ∀ᶠ Q : posDefCone n in 𝓝 P.ofWithMetric,
      Q ∈ (trivializationAt (SymMatrix n) (TangentSpace J) P.ofWithMetric).baseSet :=
    (trivializationAt (SymMatrix n) (TangentSpace J) P.ofWithMetric).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (SymMatrix n) (TangentSpace J) P.ofWithMetric)
  have hcom := WithMetric.continuous_ofWithMetric.continuousAt.eventually
    (hmem₀.and (eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := J) P.ofWithMetric))
  filter_upwards [hmem, hcom] with Q hQP ⟨hQ₀, hsymm⟩ V
  rw [← (trivializationAt (SymMatrix n) (TangentSpace J) P).symmL_apply (R := ℝ) hQP]
  have hsymm_eq : (trivializationAt (SymMatrix n) (TangentSpace J) P).symmL ℝ Q V =
      (trivializationAt (SymMatrix n) (TangentSpace J) P.ofWithMetric).symmL ℝ
        Q.ofWithMetric V := by
    rw [Trivialization.symmL_apply (R := ℝ) _ hQP, Trivialization.symmL_apply (R := ℝ) _ hQ₀]
    apply ((trivializationAt (SymMatrix n) (TangentSpace J) P).linearEquivAt ℝ Q hQP).injective
    let v : TangentSpace J Q :=
      (trivializationAt (SymMatrix n) (TangentSpace J) P.ofWithMetric).symm Q.ofWithMetric V
    change (trivializationAt (SymMatrix n) (TangentSpace J) P
        ⟨Q, (trivializationAt (SymMatrix n) (TangentSpace J) P).symm Q V⟩).2 =
      (trivializationAt (SymMatrix n) (TangentSpace J) P ⟨Q, v⟩).2
    rw [(trivializationAt (SymMatrix n) (TangentSpace J) P).apply_mk_symm hQP V,
      WithMetric.trivializationAt_apply_snd P Q v,
      (trivializationAt (SymMatrix n) (TangentSpace J) P.ofWithMetric).apply_mk_symm hQ₀ V]
  rw [hsymm_eq]; have hV := hsymm V; rw [TangentBundle.symmL_model_space] at hV
  exact (tangentSpaceOpenEquiv_apply (I := J) Q.ofWithMetric _).symm.trans hV

private lemma christoffelMap_posDefHadamard {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (SymMatrix n)) (P : PosDefHadamard n) (U V : SymMatrix n) :
    christoffelMap b ((CovariantDerivative.leviCivitaConnection J
        (PosDefHadamard n)).isCovariantDerivativeOn
        (s := (trivializationAt (SymMatrix n) (TangentSpace J) P).baseSet)) P V U =
      -(1 / 2 : ℝ) • ⟨U.val * P.mat⁻¹ * V.val + V.val * P.mat⁻¹ * U.val,
        isSymm_mul_inv_mul_add P U V⟩ := by
  let e := trivializationAt (SymMatrix n) (TangentSpace J) P
  have hP : P ∈ e.baseSet := mem_baseSet_trivializationAt (SymMatrix n) (TangentSpace J) P
  have hev := eventually_trivializationAt_symm_eq P
  have hconst : (fun Q ↦ e.symm Q V) =ᶠ[𝓝 P] constantField V := hev.mono fun Q hQ ↦ hQ V
  have hcov := covariantDerivative_symm_apply_symm b ((CovariantDerivative.leviCivitaConnection J
    (PosDefHadamard n)).isCovariantDerivativeOn (s := e.baseSet)) hP V U
  have hmd1 := (mdifferentiableAt_constantField V P).congr_of_eventuallyEq
    (hconst.mono fun Q hQ ↦ congrArg (TotalSpace.mk' (SymMatrix n) Q) hQ)
  rw [show CovariantDerivative.leviCivitaConnection J (PosDefHadamard n) (fun Q ↦ e.symm Q V) P
        (e.symm P U) = CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)
        (constantField V) P (constantField U P) by
      rw [hev.self_of_nhds U]; exact congrArg (fun L ↦ L (constantField U P))
        ((CovariantDerivative.leviCivitaConnection J
          (PosDefHadamard n)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          hmd1 (mdifferentiableAt_constantField V P) Filter.univ_mem hconst)] at hcov
  have hread := congrArg (e.continuousLinearMapAt ℝ P) hcov
  rw [← e.symmL_apply (R := ℝ) hP, e.continuousLinearMapAt_symmL (R := ℝ) hP] at hread
  have heP : e.continuousLinearMapAt ℝ P (CovariantDerivative.leviCivitaConnection J
      (PosDefHadamard n) (constantField V) P (constantField U P)) =
      tangentSpaceCastModel J P (CovariantDerivative.leviCivitaConnection J
        (PosDefHadamard n) (constantField V) P (constantField U P)) :=
    continuousLinearMapAt_trivializationAt_self P _
  rw [heP, constantField_apply] at hread; rw [← hread, leviCivitaConnection_posDefHadamard_const]

private lemma leviCivitaConnection_posDefHadamard_constantField_comp
    {P : PosDefHadamard n} {F : PosDefHadamard n → SymMatrix n}
    (hF : MDifferentiableAt J J F P) (U : SymMatrix n) :
    tangentSpaceCastModel J P (CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)
        (fun Q : PosDefHadamard n ↦ constantField (F Q) Q) P (constantField U P)) =
      mvfderiv J F P (constantField U P) + -(1 / 2 : ℝ) •
        ⟨U.val * P.mat⁻¹ * (F P).val + (F P).val * P.mat⁻¹ * U.val,
          isSymm_mul_inv_mul_add P U (F P)⟩ := by
  let e := trivializationAt (SymMatrix n) (TangentSpace J) P
  have hP : P ∈ e.baseSet := mem_baseSet_trivializationAt (SymMatrix n) (TangentSpace J) P
  have hev : (fun Q : PosDefHadamard n ↦ constantField (F Q) Q) =ᶠ[𝓝 P] fun Q ↦ e.symm Q (F Q) :=
    (eventually_trivializationAt_symm_eq P).mono fun Q hQ ↦ (hQ (F Q)).symm
  have hP_eq : ∀ A, e.symm P A = constantField A P :=
    fun A ↦ (eventually_trivializationAt_symm_eq P).self_of_nhds A
  have hσe : MDifferentiableAt J ((J).prod J)
      (fun Q ↦ (⟨Q, e.symm Q (F Q)⟩ : TangentBundle J (PosDefHadamard n))) P :=
    (e.mdifferentiableAt_section_iff J _ hP).2 (hF.congr_of_eventuallyEq
      (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hP) fun Q hQ ↦ by
        dsimp only; rw [e.apply_mk_symm hQ]))
  have hcongr : CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)
      (fun Q : PosDefHadamard n ↦ constantField (F Q) Q) P (constantField U P) =
      CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)
        (fun Q ↦ e.symm Q (F Q)) P (e.symm P U) := by
    convert congrArg (fun L ↦ L (e.symm P U))
      ((CovariantDerivative.leviCivitaConnection J
        (PosDefHadamard n)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hσe.congr_of_eventuallyEq (hev.mono fun Q hQ ↦
          congrArg (TotalSpace.mk' (SymMatrix n) Q) hQ)) hσe Filter.univ_mem hev) using 2
    exact (hP_eq U).symm
  rw [hcongr, covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ (SymMatrix n))
    ((CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)).isCovariantDerivativeOn
      (s := e.baseSet)) hP hF U, hP_eq, hP_eq,
    christoffelMap_posDefHadamard (Module.finBasis ℝ (SymMatrix n)) P U (F P)]
  simp only [constantField_apply, ContinuousLinearEquiv.apply_symm_apply]

private lemma isSymm_neg_inv_mul_inv (P : PosDefHadamard n) (a : SymMatrix n) :
    (-P.mat⁻¹ * a.val * P.mat⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.neg_mul, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_mul, (isSymm_nonsing_inv P.isSymm).eq, a.isSymm.eq, Matrix.mul_assoc]

private lemma leviCivitaConnection_second_constantField (P : PosDefHadamard n)
    (a b w : SymMatrix n) :
    (tangentSpaceCastModel J P (CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)
        (fun Q : PosDefHadamard n ↦ CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)
          (constantField w) Q (constantField b Q)) P (constantField a P))).val =
      (1 / 2 : ℝ) • (b.val * P.mat⁻¹ * a.val * P.mat⁻¹ * w.val +
        w.val * P.mat⁻¹ * a.val * P.mat⁻¹ * b.val) +
      (1 / 4 : ℝ) • (a.val * P.mat⁻¹ * (b.val * P.mat⁻¹ * w.val + w.val * P.mat⁻¹ * b.val) +
        (b.val * P.mat⁻¹ * w.val + w.val * P.mat⁻¹ * b.val) * P.mat⁻¹ * a.val) := by
  let F : PosDefHadamard n → SymMatrix n := fun Q ↦
    -(1 / 2 : ℝ) • ⟨b.val * Q.mat⁻¹ * w.val + w.val * Q.mat⁻¹ * b.val,
      isSymm_mul_inv_mul_add Q b w⟩
  have hFeq : (fun Q : PosDefHadamard n ↦ CovariantDerivative.leviCivitaConnection J
        (PosDefHadamard n) (constantField w) Q (constantField b Q)) =
      fun Q ↦ constantField (F Q) Q := by
    funext Q; apply (tangentSpaceCastModel J Q).injective
    rw [constantField_apply (F Q) Q, ContinuousLinearEquiv.apply_symm_apply,
      constantField_apply b Q]; exact leviCivitaConnection_posDefHadamard_const Q b w
  let L : SymMatrix n →L[ℝ] SymMatrix n := SymMatrix.symmetrizeCLM.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ LinearMap.toContinuousLinearMap
      { toFun := fun X : SymMatrix n ↦ (b.val * X.val * w.val + w.val * X.val * b.val) i j
        map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]; ring
        map_smul' := fun c X ↦ by
          simp only [SymMatrix.val_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
            smul_eq_mul, Matrix.add_apply, RingHom.id_apply]; ring })
  have hL_apply (X : SymMatrix n) :
      L X = SymMatrix.symmetrize (b.val * X.val * w.val + w.val * X.val * b.val) := by
    change SymMatrix.symmetrizeCLM _ = _; rw [SymMatrix.symmetrizeCLM_apply]; congr 1
  let Fsym : SymMatrix n → SymMatrix n := fun Q ↦ -(1 / 2 : ℝ) • L (symInv Q)
  have hF_comp : F = Fsym ∘ PosDefHadamard.sym := by
    funext Q; ext i j; simp only [Function.comp_apply, F, Fsym, hL_apply, val_symInv,
      show Q.sym.val = Q.mat from rfl, SymMatrix.val_smul, Matrix.smul_apply, smul_eq_mul]
    rw [SymMatrix.val_symmetrize_of_isSymm (isSymm_mul_inv_mul_add Q b w)]
  have hFsym_deriv : HasFDerivAt Fsym ((-(1 / 2 : ℝ) • L).comp (fderiv ℝ symInv P.sym)) P.sym :=
    ((L.hasFDerivAt.comp P.sym (hasFDerivAt_symInv (P := P.sym)
      P.posDef.det_pos.ne').differentiableAt.hasFDerivAt).const_smul
        (-(1 / 2 : ℝ))).congr_fderiv (by ext X; simp)
  rw [hFeq, leviCivitaConnection_posDefHadamard_constantField_comp (hF_comp ▸
    hFsym_deriv.differentiableAt.mdifferentiableAt.comp P
      ((contMDiff_sym (n := n) P).mdifferentiableAt (by simp))) a]
  have h1_symm := isSymm_neg_inv_mul_inv P a
  have hmvf : mvfderiv J F P (constantField a P) =
      -(1 / 2 : ℝ) • L (SymMatrix.symmetrize (-P.mat⁻¹ * a.val * P.mat⁻¹)) := by
    rw [hF_comp, mvfderiv_comp_sym hFsym_deriv.differentiableAt a, hFsym_deriv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply]; congr 2; ext i j
    rw [SymMatrix.val_symmetrize_of_isSymm h1_symm]
    exact congrArg (fun M ↦ M i j) (fderiv_symInv_apply (P := P.sym) P.posDef.det_pos.ne' a)
  have h2_symm : (b.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * w.val +
      w.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * b.val).IsSymm := by
    have ht1 : (b.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * w.val)ᵀ =
        w.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * b.val := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, h1_symm.eq, b.isSymm.eq, w.isSymm.eq]
      simp only [Matrix.mul_assoc]
    have ht2 : (w.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * b.val)ᵀ =
        b.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * w.val := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, h1_symm.eq, b.isSymm.eq, w.isSymm.eq]
      simp only [Matrix.mul_assoc]
    rw [Matrix.IsSymm, Matrix.transpose_add, ht1, ht2, add_comm]
  rw [SymMatrix.val_add, hmvf, hL_apply, SymMatrix.val_smul, SymMatrix.val_smul,
    SymMatrix.val_symmetrize_of_isSymm h1_symm, SymMatrix.val_symmetrize_of_isSymm h2_symm]
  simp only [F, SymMatrix.val_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum]; ring

/-- **Curvature tensor of `PosDefHadamard n`.**
`R(U, V) W (P) = -(1 / 4) • (U P⁻¹ V P⁻¹ W - V P⁻¹ U P⁻¹ W + W P⁻¹ V P⁻¹ U - W P⁻¹ U P⁻¹ V)`. -/
theorem curvatureTensor_posDefHadamard_eq (P : PosDefHadamard n) (U V W : TangentSpace J P) :
    (tangentSpaceCastModel J P
        ((CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)).curvatureTensor
          P U V W)).val = -(1 / 4 : ℝ) •
        ((tangentSpaceCastModel J P U).val * P.mat⁻¹ * (tangentSpaceCastModel J P V).val *
            P.mat⁻¹ * (tangentSpaceCastModel J P W).val -
          (tangentSpaceCastModel J P V).val * P.mat⁻¹ * (tangentSpaceCastModel J P U).val *
            P.mat⁻¹ * (tangentSpaceCastModel J P W).val +
          (tangentSpaceCastModel J P W).val * P.mat⁻¹ * (tangentSpaceCastModel J P V).val *
            P.mat⁻¹ * (tangentSpaceCastModel J P U).val -
          (tangentSpaceCastModel J P W).val * P.mat⁻¹ * (tangentSpaceCastModel J P U).val *
            P.mat⁻¹ * (tangentSpaceCastModel J P V).val) := by
  let u := tangentSpaceCastModel J P U; let v := tangentSpaceCastModel J P V
  let w := tangentSpaceCastModel J P W
  have hu : constantField u P = U := by
    rw [constantField_apply]; exact (tangentSpaceCastModel J P).symm_apply_apply U
  have hv : constantField v P = V := by
    rw [constantField_apply]; exact (tangentSpaceCastModel J P).symm_apply_apply V
  have hw : constantField w P = W := by
    rw [constantField_apply]; exact (tangentSpaceCastModel J P).symm_apply_apply W
  rw [← hu, ← hv, ← hw,
    (CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)).curvatureTensor_apply P
      (contMDiff_constantField u) (contMDiff_constantField v) (contMDiff_constantField w),
    CovariantDerivative.curvatureOperator_apply, mlieBracket_constantField, map_zero, sub_zero,
    map_sub, SymMatrix.val_sub, leviCivitaConnection_second_constantField P u v w,
    leviCivitaConnection_second_constantField P v u w]
  simp only [constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, u, v, w]; ring

omit [DecidableEq n] in
private lemma trace_inv_quad (Q X₁ X₂ X₃ X₄ : Matrix n n ℝ) :
    (Q * Q * X₁ * (Q * Q) * X₂ * (Q * Q) * X₃ * (Q * Q) * X₄).trace =
      ((Q * X₁ * Q) * (Q * X₂ * Q) * (Q * X₃ * Q) * (Q * X₄ * Q)).trace := by
  calc (Q * Q * X₁ * (Q * Q) * X₂ * (Q * Q) * X₃ * (Q * Q) * X₄).trace
      = (Q * (Q * X₁ * (Q * Q) * X₂ * (Q * Q) * X₃ * (Q * Q) * X₄)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Q * X₁ * (Q * Q) * X₂ * (Q * Q) * X₃ * (Q * Q) * X₄) * Q).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((Q * X₁ * Q) * (Q * X₂ * Q) * (Q * X₃ * Q) * (Q * X₄ * Q)).trace := by
        simp only [Matrix.mul_assoc]

/-- **Commutator formula for the sectional curvature numerator.** For `P : PosDefHadamard n` and
tangent vectors `U, V`, setting `A = P^(-1/2) U P^(-1/2)` and `B = P^(-1/2) V P^(-1/2)`,
`⟪R(U, V) V, U⟫_P = -(1 / 4) * frobNormSq (A * B - B * A)`. -/
theorem inner_curvatureTensor_posDefHadamard_eq (P : PosDefHadamard n) (U V : TangentSpace J P) :
    let S_mat : Matrix n n ℝ := (posDefHadamardEquivPosDefMatrix P).invSqrt
    let A : Matrix n n ℝ := S_mat * (tangentSpaceCastModel J P U).val * S_mat
    let B : Matrix n n ℝ := S_mat * (tangentSpaceCastModel J P V).val * S_mat
    inner ℝ ((CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)).curvatureTensor
        P U V V) U = -(1 / 4 : ℝ) * Matrix.PosDefMatrix.frobNormSq (A * B - B * A) := by
  intro S_mat A B
  rw [inner_posDefHadamard, curvatureTensor_posDefHadamard_eq]
  let u := (tangentSpaceCastModel J P U).val; let v := (tangentSpaceCastModel J P V).val
  have hS2 : S_mat * S_mat = P.mat⁻¹ := rpow_neg_half_sq P.posDef
  have hSsymm : S_matᵀ = S_mat := (rpow_neg_half_isSymm P.posDef).eq
  have hA : Aᵀ = A := by simp only [A, Matrix.transpose_mul, hSsymm,
    (tangentSpaceCastModel J P U).isSymm.eq, Matrix.mul_assoc]
  have hB : Bᵀ = B := by simp only [B, Matrix.transpose_mul, hSsymm,
    (tangentSpaceCastModel J P V).isSymm.eq, Matrix.mul_assoc]
  rw [Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul, show (A * B - B * A)ᵀ = B * A - A * B
      from by rw [Matrix.transpose_sub, Matrix.transpose_mul A B, Matrix.transpose_mul B A, hA, hB],
    show (B * A - A * B) * (A * B - B * A) =
      B * A * A * B - B * A * B * A - A * B * A * B + A * B * B * A from by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have htr_lhs :
      (P.mat⁻¹ * (-(1 / 4 : ℝ) • (u * P.mat⁻¹ * v * P.mat⁻¹ * v -
          v * P.mat⁻¹ * u * P.mat⁻¹ * v + v * P.mat⁻¹ * v * P.mat⁻¹ * u -
          v * P.mat⁻¹ * u * P.mat⁻¹ * v)) * P.mat⁻¹ * u).trace =
      -(1 / 4 : ℝ) * ((A * B * B * A).trace + (B * B * A * A).trace -
        2 * (B * A * B * A).trace) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_sub, Matrix.trace_add]
    have ht (x₁ x₂ x₃ x₄ : Matrix n n ℝ) :
        (P.mat⁻¹ * x₁ * P.mat⁻¹ * x₂ * P.mat⁻¹ * x₃ * P.mat⁻¹ * x₄).trace =
          ((S_mat * x₁ * S_mat) * (S_mat * x₂ * S_mat) *
            (S_mat * x₃ * S_mat) * (S_mat * x₄ * S_mat)).trace := by
      rw [← hS2]; simpa only [Matrix.mul_assoc] using trace_inv_quad S_mat x₁ x₂ x₃ x₄
    rw [show (P.mat⁻¹ * (u * P.mat⁻¹ * v * P.mat⁻¹ * v) * P.mat⁻¹ * u).trace = (A * B * B * A).trace
        from by simpa only [Matrix.mul_assoc, A, B] using ht u v v u,
      show (P.mat⁻¹ * (v * P.mat⁻¹ * u * P.mat⁻¹ * v) * P.mat⁻¹ * u).trace = (B * A * B * A).trace
        from by simpa only [Matrix.mul_assoc, A, B] using ht v u v u,
      show (P.mat⁻¹ * (v * P.mat⁻¹ * v * P.mat⁻¹ * u) * P.mat⁻¹ * u).trace = (B * B * A * A).trace
        from by simpa only [Matrix.mul_assoc, A, B] using ht v v u u]; ring
  have hcA : (B * A * A * B).trace = (B * B * A * A).trace := by
    calc (B * A * A * B).trace = (B * (B * A * A)).trace := Matrix.trace_mul_comm _ _
      _ = (B * B * A * A).trace := by simp only [Matrix.mul_assoc]
  have hcB : (A * B * A * B).trace = (B * A * B * A).trace := by
    calc (A * B * A * B).trace = ((A * B * A) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (A * B * A)).trace := Matrix.trace_mul_comm _ _
      _ = (B * A * B * A).trace := by simp only [Matrix.mul_assoc]
  rw [htr_lhs, hcA, hcB]; ring

/-- Every curvature numerator `⟪R(U, V) V, U⟫_P` on `PosDefHadamard n` is nonpositive. -/
theorem inner_curvatureTensor_posDefHadamard_nonpos (P : PosDefHadamard n)
    (U V : TangentSpace J P) : inner ℝ ((CovariantDerivative.leviCivitaConnection J
      (PosDefHadamard n)).curvatureTensor P U V V) U ≤ 0 := by
  rw [inner_curvatureTensor_posDefHadamard_eq, ← Matrix.PosDefMatrix.frobNorm_sq]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

/-- **Nonpositive sectional curvature (`K ≤ 0`) of `PosDefHadamard n`.** -/
theorem sectionalCurvature_posDefHadamard_nonpos (P : PosDefHadamard n) (U V : TangentSpace J P)
    (hUV : LinearIndependent ℝ ![U, V]) :
    (CovariantDerivative.leviCivitaConnection J (PosDefHadamard n)).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection J (M := PosDefHadamard n))
      P U V ≤ 0 := by
  rw [CovariantDerivative.sectionalCurvature_apply]
  exact div_nonpos_of_nonpos_of_nonneg (inner_curvatureTensor_posDefHadamard_nonpos P U V)
    (Matrix.posDef_gram_of_linearIndependent hUV).det_pos.le

end ConnectionAndCurvature

/-! ### 4. Geodesic ODE, Completeness, Exponential Map & Gradients -/

section GeodesicsAndGradients

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "J" => 𝓘(ℝ, SymMatrix n)

private lemma isSymm_invSqrt (P : PosDefHadamard n) :
    (posDefHadamardEquivPosDefMatrix P).invSqrt.val.IsSymm := rpow_neg_half_isSymm P.posDef

private lemma isSymm_sqrt (P : PosDefHadamard n) :
    (posDefHadamardEquivPosDefMatrix P).sqrt.val.IsSymm := by
  have h := (posDefHadamardEquivPosDefMatrix P).sqrt.prop.1
  rwa [Matrix.isHermitian_iff_isSymm] at h

private lemma isSymm_conj_invSqrt (P : PosDefHadamard n) (V : TangentSpace J P) :
    ((posDefHadamardEquivPosDefMatrix P).invSqrt.val * (tangentSpaceCastModel J P V).val *
      (posDefHadamardEquivPosDefMatrix P).invSqrt.val).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_invSqrt P).eq,
    (tangentSpaceCastModel J P V).isSymm.eq, Matrix.mul_assoc]

private lemma sqrt_conj_invSqrt_cancel (P : PosDefHadamard n) (A : Matrix n n ℝ) :
    (posDefHadamardEquivPosDefMatrix P).sqrt.val *
        ((posDefHadamardEquivPosDefMatrix P).invSqrt.val * A *
          (posDefHadamardEquivPosDefMatrix P).invSqrt.val) *
        (posDefHadamardEquivPosDefMatrix P).sqrt.val = A := by
  let Ppd := posDefHadamardEquivPosDefMatrix P; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Ppd.sqrt.val Ppd.invSqrt.val, Matrix.PosDefMatrix.sqrt_mul_invSqrt Ppd,
    Matrix.one_mul, Matrix.PosDefMatrix.invSqrt_mul_sqrt Ppd, Matrix.mul_one]

private lemma invSqrt_conj_sqrt_cancel (P : PosDefHadamard n) (A : Matrix n n ℝ) :
    (posDefHadamardEquivPosDefMatrix P).invSqrt.val *
        ((posDefHadamardEquivPosDefMatrix P).sqrt.val * A *
          (posDefHadamardEquivPosDefMatrix P).sqrt.val) *
        (posDefHadamardEquivPosDefMatrix P).invSqrt.val = A := by
  let Ppd := posDefHadamardEquivPosDefMatrix P; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Ppd.invSqrt.val Ppd.sqrt.val, Matrix.PosDefMatrix.invSqrt_mul_sqrt Ppd,
    Matrix.one_mul, Matrix.PosDefMatrix.sqrt_mul_invSqrt Ppd, Matrix.mul_one]

private lemma isSymm_exp_smul {H : Matrix n n ℝ} (hH : H.IsSymm) (t : ℝ) :
    (NormedSpace.exp (t • H)).IsSymm := by
  have htH : (t • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      hH.eq]
  have h1 := htH.posDef_exp.1; rwa [Matrix.isHermitian_iff_isSymm] at h1

private lemma posDef_sqrt_conj_exp {P : PosDefHadamard n} (H : Matrix n n ℝ) (hH : H.IsSymm)
    (t : ℝ) : ((posDefHadamardEquivPosDefMatrix P).sqrt.val * NormedSpace.exp (t • H) *
      (posDefHadamardEquivPosDefMatrix P).sqrt.val).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  let Ppd := posDefHadamardEquivPosDefMatrix P
  have htH : (t • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      hH.eq]
  simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, Ppd.sqrt.prop.1.eq] using
    htH.posDef_exp.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit Ppd.sqrt.prop.isUnit)

private lemma isSymm_sqrt_conj_exp {P : PosDefHadamard n} (H : Matrix n n ℝ) (hH : H.IsSymm)
    (t : ℝ) : ((posDefHadamardEquivPosDefMatrix P).sqrt.val * NormedSpace.exp (t • H) *
      (posDefHadamardEquivPosDefMatrix P).sqrt.val).IsSymm := by
  have h := (posDef_sqrt_conj_exp (P := P) H hH t).1; rwa [Matrix.isHermitian_iff_isSymm] at h

/-- **Global affine-invariant geodesic** starting at `P : PosDefHadamard n` with velocity `V`:
`γ(t) = P^(1/2) * exp (t • (P^(-1/2) V P^(-1/2))) * P^(1/2)`. -/
def posDefGeodesic (P : PosDefHadamard n) (V : TangentSpace J P) (t : ℝ) : PosDefHadamard n :=
  let Ppd := posDefHadamardEquivPosDefMatrix P
  let H := Ppd.invSqrt.val * (tangentSpaceCastModel J P V).val * Ppd.invSqrt.val
  WithMetric.toWithMetric (traceRiemannianMetric n)
    ⟨⟨Ppd.sqrt.val * NormedSpace.exp (t • H) * Ppd.sqrt.val,
        isSymm_sqrt_conj_exp H (isSymm_conj_invSqrt P V) t⟩,
      mem_posDefCone_iff.mpr (posDef_sqrt_conj_exp H (isSymm_conj_invSqrt P V) t)⟩

@[simp] theorem posDefGeodesic_mat (P : PosDefHadamard n) (V : TangentSpace J P) (t : ℝ) :
    (posDefGeodesic P V t).mat = (posDefHadamardEquivPosDefMatrix P).sqrt.val *
      NormedSpace.exp (t • ((posDefHadamardEquivPosDefMatrix P).invSqrt.val *
        (tangentSpaceCastModel J P V).val * (posDefHadamardEquivPosDefMatrix P).invSqrt.val)) *
      (posDefHadamardEquivPosDefMatrix P).sqrt.val := by rw [posDefGeodesic]; rfl

@[simp] theorem posDefGeodesic_zero (P : PosDefHadamard n) (V : TangentSpace J P) :
    posDefGeodesic P V 0 = P := by
  ext : 1; rw [posDefGeodesic_mat, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    Matrix.PosDefMatrix.sqrt_mul_sqrt]; rfl

private lemma isSymm_sqrt_conj_exp_mul (P : PosDefHadamard n) (V : TangentSpace J P)
    (k : ℕ) (t : ℝ) :
    let Ppd := posDefHadamardEquivPosDefMatrix P
    let H := Ppd.invSqrt.val * (tangentSpaceCastModel J P V).val * Ppd.invSqrt.val
    (Ppd.sqrt.val * (NormedSpace.exp (t • H) * H ^ k) * Ppd.sqrt.val).IsSymm := by
  open scoped Matrix.Norms.L2Operator in intro Ppd H
  have hcomm : Commute (NormedSpace.exp (t • H)) (H ^ k) :=
    ((Commute.refl H).smul_left t).exp_left.pow_right k
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_sqrt P).eq,
    Matrix.transpose_mul, Matrix.transpose_pow, (isSymm_exp_smul (isSymm_conj_invSqrt P V) t).eq,
    (isSymm_conj_invSqrt P V).eq, ← hcomm.eq]
  dsimp only [Ppd]; simp only [Matrix.mul_assoc]

private lemma posDefGeodesic_calculus (P : PosDefHadamard n) (V : TangentSpace J P) :
    let Ppd := posDefHadamardEquivPosDefMatrix P; let Q := Ppd.sqrt.val
    let H := Ppd.invSqrt.val * (tangentSpaceCastModel J P V).val * Ppd.invSqrt.val
    let γ₁ : ℝ → SymMatrix n := fun t ↦ ⟨Q * (NormedSpace.exp (t • H) * H) * Q, by
      simpa only [pow_one] using isSymm_sqrt_conj_exp_mul P V 1 t⟩
    let γ₂ : ℝ → SymMatrix n := fun t ↦ ⟨Q * (NormedSpace.exp (t • H) * H ^ 2) * Q,
      isSymm_sqrt_conj_exp_mul P V 2 t⟩
    ContDiff ℝ ∞ (fun t ↦ (posDefGeodesic P V t).sym) ∧
      (∀ t, HasDerivAt (fun s ↦ (posDefGeodesic P V s).sym) (γ₁ t) t) ∧
      (∀ t, HasDerivAt γ₁ (γ₂ t) t) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  intro Ppd Q H γ₁ γ₂
  let matToSym : Matrix n n ℝ →L[ℝ] SymMatrix n := SymMatrix.symmetrizeCLM.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ LinearMap.mkContinuous
      { toFun := fun A : Matrix n n ℝ ↦ A i j, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
        rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j)
  have hmatToSym {A : Matrix n n ℝ} (hA : A.IsSymm) : matToSym A = ⟨A, hA⟩ := by
    ext i j; change (SymMatrix.symmetrize (Matrix.of fun i j ↦ A i j)).val i j = A i j
    rw [show Matrix.of (fun i j ↦ A i j) = A from rfl, SymMatrix.val_symmetrize_of_isSymm hA]
  have hsym_eq : (fun t ↦ (posDefGeodesic P V t).sym) =
      fun t ↦ matToSym (Q * NormedSpace.exp (t • H) * Q) := funext fun t ↦ by
    rw [show (posDefGeodesic P V t).sym = ⟨(posDefGeodesic P V t).mat,
      (posDefGeodesic P V t).isSymm⟩ from rfl, ← hmatToSym (posDefGeodesic P V t).isSymm,
      posDefGeodesic_mat]
  refine ⟨by rw [hsym_eq]; exact matToSym.contDiff.comp ((contDiff_const.mul
      ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_id.smul contDiff_const))).mul
        contDiff_const), fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hsym_eq]; exact (matToSym.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_exp_smul_const H t).const_mul Q).mul_const Q)).congr_deriv <| by
        ext i j; exact congrArg (fun M : SymMatrix n ↦ M.val i j)
          (hmatToSym (by simpa only [pow_one] using isSymm_sqrt_conj_exp_mul P V 1 t))
  · rw [show γ₁ = fun s ↦ matToSym (Q * (NormedSpace.exp (s • H) * H) * Q) from funext fun s ↦
      (hmatToSym (by simpa only [pow_one] using isSymm_sqrt_conj_exp_mul P V 1 s)).symm]
    exact (matToSym.hasFDerivAt.comp_hasDerivAt t
      ((((hasDerivAt_exp_smul_const H t).mul_const H).const_mul Q).mul_const Q)).congr_deriv <| by
        ext i j; have h1 : Q * ((NormedSpace.exp (t • H) * H) * H) * Q =
            Q * (NormedSpace.exp (t • H) * H ^ 2) * Q := by simp only [Matrix.mul_assoc, sq]
        change (matToSym (Q * ((NormedSpace.exp (t • H) * H) * H) * Q)).val i j = _
        rw [h1, hmatToSym (isSymm_sqrt_conj_exp_mul P V 2 t)]

/-- The curve `posDefGeodesic P V` is `C^∞` into `PosDefHadamard n`. -/
theorem contMDiff_posDefGeodesic (P : PosDefHadamard n) (V : TangentSpace J P) :
    ContMDiff 𝓘(ℝ, ℝ) J ∞ (posDefGeodesic P V) := WithMetric.contMDiff_toWithMetric.comp
  ((TauCeti.ContMDiff.subtypeVal_comp_iff (posDefCone n) _).mp
    (posDefGeodesic_calculus P V).1.contMDiff)

/-- **Geodesic ODE on `PosDefHadamard n`**: `γ''(t) - γ'(t) γ(t)⁻¹ γ'(t) = 0`. -/
theorem posDefGeodesic_ode (P : PosDefHadamard n) (V : TangentSpace J P) (t : ℝ) :
    (deriv (deriv (fun s ↦ (posDefGeodesic P V s).sym)) t).val -
      (deriv (fun s ↦ (posDefGeodesic P V s).sym) t).val * (posDefGeodesic P V t).mat⁻¹ *
        (deriv (fun s ↦ (posDefGeodesic P V s).sym) t).val = 0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let Ppd := posDefHadamardEquivPosDefMatrix P; let Q := Ppd.sqrt.val; let S := Ppd.invSqrt.val
  let H := S * (tangentSpaceCastModel J P V).val * S
  obtain ⟨_, hder1, hder2⟩ := posDefGeodesic_calculus P V
  have hd1_fun : deriv (fun s ↦ (posDefGeodesic P V s).sym) = fun s ↦ ⟨Q * (NormedSpace.exp
      (s • H) * H) * Q, by simpa only [pow_one] using isSymm_sqrt_conj_exp_mul P V 1 s⟩ :=
    funext fun s ↦ (hder1 s).deriv
  have hexp_inv : NormedSpace.exp (t • H) * NormedSpace.exp (-(t • H)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl (t • H))),
      add_neg_cancel, NormedSpace.exp_zero]
  have hexp_inv' : NormedSpace.exp (-(t • H)) * NormedSpace.exp (t • H) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl (t • H))),
      neg_add_cancel, NormedSpace.exp_zero]
  have hinv : (posDefGeodesic P V t).mat⁻¹ = S * NormedSpace.exp (-(t • H)) * S :=
    Matrix.inv_eq_right_inv <| by
      rw [posDefGeodesic_mat]; change (Q * NormedSpace.exp (t • H) * Q) *
        (S * NormedSpace.exp (-(t • H)) * S) = 1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q S, Matrix.PosDefMatrix.sqrt_mul_invSqrt
        Ppd, Matrix.one_mul, ← Matrix.mul_assoc (NormedSpace.exp (t • H)), hexp_inv,
        Matrix.one_mul, Matrix.PosDefMatrix.sqrt_mul_invSqrt Ppd]
  rw [show (deriv (deriv (fun s ↦ (posDefGeodesic P V s).sym)) t).val = Q * (NormedSpace.exp
      (t • H) * H ^ 2) * Q by rw [hd1_fun, (hder2 t).deriv], show (deriv (fun s ↦
      (posDefGeodesic P V s).sym) t).val = Q * (NormedSpace.exp (t • H) * H) * Q by rw [hd1_fun],
    hinv]
  have hprod : (Q * (NormedSpace.exp (t • H) * H) * Q) * (S * NormedSpace.exp (-(t • H)) * S) *
      (Q * (NormedSpace.exp (t • H) * H) * Q) = Q * (NormedSpace.exp (t • H) * H ^ 2) * Q := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q S, Matrix.PosDefMatrix.sqrt_mul_invSqrt
      Ppd, Matrix.one_mul, ← Matrix.mul_assoc S Q, Matrix.PosDefMatrix.invSqrt_mul_sqrt Ppd,
      Matrix.one_mul, ← Matrix.mul_assoc (NormedSpace.exp (-(t • H))), hexp_inv', Matrix.one_mul,
      ← Matrix.mul_assoc H H Q, ← sq]
  rw [hprod, sub_self]

/-- `posDefGeodesic P V` is an all-time geodesic with initial data `(P, V)`. -/
theorem isGeodesicCurveOnFrom_posDefGeodesic (P : PosDefHadamard n) (V : TangentSpace J P) :
    IsGeodesicCurveOnFrom J (posDefGeodesic P V) Set.univ P V := by
  have hchart_eq : ∀ r : ℝ, extChartAt J (posDefGeodesic P V r) ∘ posDefGeodesic P V =
      fun s ↦ (posDefGeodesic P V s).sym := fun r ↦ funext fun s ↦ by
    rw [Function.comp_apply, WithMetric.extChartAt_apply]; rfl
  refine ⟨?_, Set.mem_univ 0, ?_⟩
  · rw [isGeodesicCurveOn_iff_chart uniqueDiffOn_univ]
    refine ⟨(contMDiff_posDefGeodesic P V).contMDiffOn.of_le (by simp), fun r _ ↦ ?_⟩
    rw [hchart_eq r, derivWithin_univ, derivWithin_univ,
      christoffelMap_posDefHadamard (Module.finBasis ℝ (SymMatrix n)) (posDefGeodesic P V r)
        (deriv (fun s ↦ (posDefGeodesic P V s).sym) r)
        (deriv (fun s ↦ (posDefGeodesic P V s).sym) r)]
    ext i j; have hode := congrArg (fun M : Matrix n n ℝ ↦ M i j) (posDefGeodesic_ode P V r)
    simp only [SymMatrix.val_add, SymMatrix.val_smul, SymMatrix.val_zero, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hode ⊢; linarith
  · have hv : curveVelocityWithin J (posDefGeodesic P V) Set.univ 0 = V := by
      have hcomp := derivWithin_extChartAt_comp_curve (I := J) (s := Set.univ)
        (contMDiff_posDefGeodesic P V 0).continuousAt.continuousWithinAt
      rw [derivWithin_univ, hchart_eq 0, ((posDefGeodesic_calculus P V).2.1 0).deriv] at hcomp
      rw [← hcomp]; apply (tangentSpaceCastModel J P).injective; ext i j
      let Ppd := posDefHadamardEquivPosDefMatrix P
      let H := Ppd.invSqrt.val * (tangentSpaceCastModel J P V).val * Ppd.invSqrt.val
      change (Ppd.sqrt.val * (NormedSpace.exp (0 • H) * H) * Ppd.sqrt.val) i j =
        (tangentSpaceCastModel J P V).val i j
      rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      exact congrArg (fun M : Matrix n n ℝ ↦ M i j) (sqrt_conj_invSqrt_cancel P _)
    apply TotalSpace.ext <;> [simp; exact heq_of_eq hv]

/-- Every `posDefGeodesic P V` is an all-time geodesic on `PosDefHadamard n`. -/
theorem isGeodesicCurve_posDefHadamard (P : PosDefHadamard n) (V : TangentSpace J P) :
    IsGeodesicCurve J (posDefGeodesic P V) :=
  (isGeodesicCurveOn_univ (I := J)).1 (isGeodesicCurveOnFrom_posDefGeodesic P V).isGeodesicCurveOn

/-- Every geodesic in `PosDefHadamard n` is defined for all `t : ℝ`. -/
@[simp] theorem geodesicInterval_posDefHadamard_eq_univ (P : PosDefHadamard n)
    (V : TangentSpace J P) : geodesicInterval J (PosDefHadamard n) P V = Set.univ := by
  refine Set.eq_univ_of_forall fun t ↦ ?_; let a := -(|t| + 1); let b := |t| + 1
  exact (mem_geodesicInterval_iff (I := J) (M := PosDefHadamard n)).2 ⟨posDefGeodesic P V, a, b,
    (isGeodesicCurveOnFrom_posDefGeodesic P V).mono (uniqueDiffOn_Ioo a b) (Set.subset_univ _)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩,
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩⟩

/-- **Geodesic completeness**: exponential map domain of `PosDefHadamard n` is all of `T_P M`. -/
@[simp] theorem expDomain_posDefHadamard_eq_univ (P : PosDefHadamard n) :
    expDomain J (PosDefHadamard n) P = Set.univ :=
  Set.eq_univ_of_forall fun V ↦ mem_expDomain_iff.2 <| by
    rw [geodesicInterval_posDefHadamard_eq_univ P V]; exact Set.mem_univ 1

/-- Closed-form formula for the Riemannian exponential map of `PosDefHadamard n`:
`exp_P(V) = P^(1/2) * exp (P^(-1/2) V P^(-1/2)) * P^(1/2)`. -/
@[simp] theorem riemannianExp_posDefHadamard_eq (P : PosDefHadamard n) (V : TangentSpace J P) :
    (riemannianExp J (PosDefHadamard n) P V).mat = (posDefHadamardEquivPosDefMatrix P).sqrt.val *
      NormedSpace.exp ((posDefHadamardEquivPosDefMatrix P).invSqrt.val *
        (tangentSpaceCastModel J P V).val * (posDefHadamardEquivPosDefMatrix P).invSqrt.val) *
      (posDefHadamardEquivPosDefMatrix P).sqrt.val := by
  rw [riemannianExp_def, (isGeodesicCurveOnFrom_posDefGeodesic P V).eq_maximalGeodesic_of_univ 1,
    posDefGeodesic_mat, one_smul]

instance instProperSpacePosDefHadamard : ProperSpace (PosDefHadamard n) :=
  properSpace_of_expDomain_eq_univ (expDomain_posDefHadamard_eq_univ (1 : PosDefHadamard n))

instance instCompleteSpacePosDefHadamard : CompleteSpace (PosDefHadamard n) := complete_of_proper

/-- `PosDefHadamard n` with the affine-invariant trace metric is a Hadamard manifold. -/
instance instIsHadamardManifoldPosDefHadamard :
    Manifold.IsHadamardManifold 𝓘(ℝ, SymMatrix n) (PosDefHadamard n) where
  nonpos_sectionalCurvature := inner_curvatureTensor_posDefHadamard_nonpos

/-- **Riemannian distance upper bound against `Matrix.PosDefMatrix.posDefDist`:**
joining `P` to `Q` by `posDefGeodesic P V` of speed `posDefDist P Q` gives
`riemannianEDist J P Q ≤ ENNReal.ofReal (posDefDist P' Q')`. -/
theorem riemannianEDist_posDefHadamard_le_posDefDist (P Q : PosDefHadamard n) :
    riemannianEDist J P Q ≤ ENNReal.ofReal (Matrix.PosDefMatrix.posDefDist
        (posDefHadamardEquivPosDefMatrix P) (posDefHadamardEquivPosDefMatrix Q)) := by
  open scoped Matrix.Norms.L2Operator in
  let Ppd := posDefHadamardEquivPosDefMatrix P; let Qpd := posDefHadamardEquivPosDefMatrix Q
  let H := cfc Real.log (Ppd.invSqrt.val * Q.mat * Ppd.invSqrt.val)
  have hconj_pd : (Ppd.invSqrt.val * Q.mat * Ppd.invSqrt.val).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_invSqrt P).eq, Ppd] using
      Q.posDef.conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit Ppd.invSqrt.prop.isUnit)
  have hH_symm : H.IsSymm := by
    have hH : H.IsHermitian := cfc_predicate Real.log _; rwa [Matrix.isHermitian_iff_isSymm] at hH
  have hV_symm : (Ppd.sqrt.val * H * Ppd.sqrt.val).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_sqrt P).eq, hH_symm.eq,
      Matrix.mul_assoc]
  let V : TangentSpace J P := (tangentSpaceCastModel J P).symm
    ⟨Ppd.sqrt.val * H * Ppd.sqrt.val, hV_symm⟩
  have hexp_eq : riemannianExp J (PosDefHadamard n) P V = Q := by
    ext : 1; rw [riemannianExp_posDefHadamard_eq]
    change Ppd.sqrt.val * NormedSpace.exp (Ppd.invSqrt.val * (Ppd.sqrt.val * H * Ppd.sqrt.val) *
      Ppd.invSqrt.val) * Ppd.sqrt.val = Q.mat
    rw [invSqrt_conj_sqrt_cancel P H, hconj_pd.exp_cfc_log]; exact sqrt_conj_invSqrt_cancel P Q.mat
  have hnorm : ‖V‖ = Matrix.PosDefMatrix.posDefDist Ppd Qpd := by
    have hsq : ‖V‖ ^ 2 = Matrix.PosDefMatrix.frobNormSq H := by
      rw [← real_inner_self_eq_norm_sq, inner_posDefHadamard]; change (P.mat⁻¹ * (Ppd.sqrt.val *
        H * Ppd.sqrt.val) * P.mat⁻¹ * (Ppd.sqrt.val * H * Ppd.sqrt.val)).trace = _
      rw [traceMetricForm_self_eq_frobNormSq P.posDef ⟨Ppd.sqrt.val * H * Ppd.sqrt.val, hV_symm⟩]
      congr 1; exact invSqrt_conj_sqrt_cancel P H
    rw [← Matrix.PosDefMatrix.frobNorm_sq] at hsq; have heq := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg V), Real.sqrt_sq (Matrix.PosDefMatrix.frobNorm_nonneg H)] at heq
    rw [heq, Matrix.PosDefMatrix.posDefDist_def]; rfl
  nth_rw 1 [← hexp_eq]; rw [← hnorm, ofReal_norm]; exact edist_riemannianExp_le P V

/-- Distance upper bound on `PosDefHadamard n`: `dist P Q ≤ posDefDist P' Q'`. -/
theorem dist_posDefHadamard_le_posDefDist (P Q : PosDefHadamard n) :
    dist P Q ≤ Matrix.PosDefMatrix.posDefDist
      (posDefHadamardEquivPosDefMatrix P) (posDefHadamardEquivPosDefMatrix Q) := by
  have h := riemannianEDist_posDefHadamard_le_posDefDist P Q
  rw [← IsRiemannianManifold.out (I := J) P Q, edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.PosDefMatrix.frobNorm_nonneg _)).1 h

private def traceCLM : SymMatrix n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun A : SymMatrix n ↦ A.val.trace, map_add' := fun _ _ ↦ Matrix.trace_add _ _,
    map_smul' := fun _ _ ↦ Matrix.trace_smul _ _ }

/-- **Gradient of the determinant** on `PosDefHadamard n`: `grad (det) P = det P • P`. -/
theorem mgradient_det_posDefHadamard (P : PosDefHadamard n) : tangentSpaceCastModel J P
    (mgradient J (fun Q : PosDefHadamard n ↦ Q.mat.det) P) = P.mat.det • P.sym := by
  open scoped Matrix.Norms.Operator in
  apply (tangentSpaceCastModel J P).symm.injective; rw [ContinuousLinearEquiv.symm_apply_apply]
  apply ext_inner_right ℝ; intro W_t
  obtain ⟨W, rfl⟩ := (tangentSpaceCastModel J P).symm.surjective W_t; rw [inner_mgradient]
  let valOp : SymMatrix n →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
    { toFun := SymMatrix.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hd : HasFDerivAt (fun Q : SymMatrix n ↦ Q.val.det)
      ((P.mat.det • (⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ :
          Matrix n n ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) P.mat⁻¹)).comp
        valOp) P.sym :=
    (Matrix.hasFDerivAt_det P.posDef.det_pos.ne'.isUnit).comp P.sym valOp.hasFDerivAt
  rw [show (fun Q : PosDefHadamard n ↦ Q.mat.det) = (fun Q : SymMatrix n ↦ Q.val.det) ∘
      PosDefHadamard.sym from rfl, ← constantField_apply W P,
    mvfderiv_comp_sym hd.differentiableAt W, hd.fderiv]
  change P.mat.det * (P.mat⁻¹ * W.val).trace = _; rw [inner_posDefHadamard]
  simp only [constantField_apply, ContinuousLinearEquiv.apply_symm_apply, SymMatrix.val_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change P.mat.det * (P.mat⁻¹ * W.val).trace = P.mat.det * (P.mat⁻¹ * P.mat * P.mat⁻¹ * W.val).trace
  rw [Matrix.nonsing_inv_mul P.mat P.posDef.det_pos.ne'.isUnit, Matrix.one_mul]

/-- **Gradient of the trace** on `PosDefHadamard n`: `grad (tr) P = P ^ 2`. -/
theorem mgradient_trace_posDefHadamard (P : PosDefHadamard n) : (tangentSpaceCastModel J P
    (mgradient J (fun Q : PosDefHadamard n ↦ Q.mat.trace) P)).val = P.mat * P.mat := by
  have hP2_symm : (P.mat * P.mat).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, P.isSymm.eq]
  have heq : tangentSpaceCastModel J P (mgradient J (fun Q : PosDefHadamard n ↦ Q.mat.trace) P) =
      ⟨P.mat * P.mat, hP2_symm⟩ := by
    apply (tangentSpaceCastModel J P).symm.injective; rw [ContinuousLinearEquiv.symm_apply_apply]
    apply ext_inner_right ℝ; intro W_t
    obtain ⟨W, rfl⟩ := (tangentSpaceCastModel J P).symm.surjective W_t
    rw [inner_mgradient, show (fun Q : PosDefHadamard n ↦ Q.mat.trace) = ⇑(traceCLM (n := n)) ∘
        PosDefHadamard.sym from rfl, ← constantField_apply W P,
      mvfderiv_comp_sym (traceCLM (n := n)).hasFDerivAt.differentiableAt W,
      (traceCLM (n := n)).hasFDerivAt.fderiv]
    change W.val.trace = _; rw [inner_posDefHadamard]; simp only [constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.mat P.mat⁻¹, Matrix.mul_nonsing_inv P.mat P.posDef.det_pos.ne'.isUnit,
      Matrix.one_mul, ← Matrix.mul_assoc P.mat⁻¹ P.mat,
      Matrix.nonsing_inv_mul P.mat P.posDef.det_pos.ne'.isUnit, Matrix.one_mul]
  exact congrArg SymMatrix.val heq

/-- **Strict geodesic convexity of the matrix trace** along every nonzero-velocity geodesic
`t ↦ posDefGeodesic P V t`. -/
theorem strictConvexOn_trace_posDefGeodesic (P : PosDefHadamard n) {V : TangentSpace J P}
    (hV : V ≠ 0) : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ (posDefGeodesic P V t).mat.trace) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let Ppd := posDefHadamardEquivPosDefMatrix P; let Q := Ppd.sqrt.val
  let H := Ppd.invSqrt.val * (tangentSpaceCastModel J P V).val * Ppd.invSqrt.val
  obtain ⟨hcd, hder1, hder2⟩ := posDefGeodesic_calculus P V
  refine strictConvexOn_univ_of_deriv2_pos ((traceCLM (n := n)).continuous.comp hcd.continuous)
    fun t ↦ ?_
  have hd1_fun : deriv (fun s : ℝ ↦ (posDefGeodesic P V s).mat.trace) = fun s ↦ (traceCLM (n := n))
      ⟨Q * (NormedSpace.exp (s • H) * H) * Q, by
        simpa only [pow_one] using isSymm_sqrt_conj_exp_mul P V 1 s⟩ :=
    funext fun s ↦ ((traceCLM (n := n)).hasFDerivAt.comp_hasDerivAt s (hder1 s)).deriv
  have hd2 : (deriv^[2] (fun s : ℝ ↦ (posDefGeodesic P V s).mat.trace)) t =
      (Q * (NormedSpace.exp (t • H) * H ^ 2) * Q).trace := by
    change deriv (deriv (fun s : ℝ ↦ (posDefGeodesic P V s).mat.trace)) t = _
    rw [hd1_fun]; exact ((traceCLM (n := n)).hasFDerivAt.comp_hasDerivAt t (hder2 t)).deriv
  rw [hd2]; let E := NormedSpace.exp ((t / 2) • H)
  have hE_sq : E * E = NormedSpace.exp (t • H) := by
    rw [← NormedSpace.exp_add_smul H (t / 2) (t / 2)]; ring_nf
  have hEH : E * H = H * E := ((Commute.refl H).smul_left (t / 2)).exp_left
  have hprod : Q * (NormedSpace.exp (t • H) * H ^ 2) * Q = (H * E * Q)ᵀ * (H * E * Q) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_sqrt P).eq,
      (isSymm_exp_smul (isSymm_conj_invSqrt P V) (t / 2)).eq, (isSymm_conj_invSqrt P V).eq,
      ← hE_sq, sq]
    calc Q * (E * E * (H * H)) * Q = Q * (E * (E * H) * H) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (E * (H * E) * H) * Q := by rw [hEH]
      _ = Q * (E * H * (E * H)) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (E * H * (H * E)) * Q := by rw [hEH]
      _ = _ := by dsimp only [Q, H, Ppd, E]; simp only [Matrix.mul_assoc]
  rw [hprod, ← Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
    ← Matrix.PosDefMatrix.frobNorm_sq]
  have hH0 : H ≠ 0 := fun h0 ↦ hV <| by
    have hV0 : (tangentSpaceCastModel J P V).val = 0 := by
      have hmul := congrArg (fun M ↦ Q * M * Q) h0; simp only [Matrix.zero_mul, Matrix.mul_zero]
        at hmul; exact (sqrt_conj_invSqrt_cancel P _).symm.trans hmul
    exact (tangentSpaceCastModel J P).injective (SymMatrix.ext hV0)
  have hHEQ0 : H * E * Q ≠ 0 := fun h0 ↦ hH0 <| by
    have hm := congrArg (· * Q⁻¹) h0
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp
      Ppd.sqrt.prop.isUnit), Matrix.mul_one, Matrix.zero_mul] at hm
    have hm2 := congrArg (· * E⁻¹) hm
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv E ((Matrix.isUnit_iff_isUnit_det E).mp
      (Matrix.isUnit_exp ((t / 2) • H))), Matrix.mul_one, Matrix.zero_mul] at hm2
  exact sq_pos_iff.mpr ((Matrix.PosDefMatrix.frobNorm_eq_zero_iff _).not.mpr hHEQ0)

private lemma sqrt_one_posDef : (posDefHadamardEquivPosDefMatrix (1 : PosDefHadamard n)).sqrt = 1 :=
  by ext i j; open scoped Matrix.Norms.L2Operator in simp [Matrix.PosDefMatrix.coe_sqrt,
    show (posDefHadamardEquivPosDefMatrix (1 : PosDefHadamard n)).val = 1 from rfl, CFC.one_rpow]

private lemma invSqrt_one_posDef :
    (posDefHadamardEquivPosDefMatrix (1 : PosDefHadamard n)).invSqrt = 1 := by
  ext i j; open scoped Matrix.Norms.L2Operator in simp [Matrix.PosDefMatrix.coe_invSqrt,
    show (posDefHadamardEquivPosDefMatrix (1 : PosDefHadamard n)).val = 1 from rfl, CFC.one_rpow]

/-- Concrete `Fin 2` witness: `t ↦ diag (exp t, exp (-t))` is a unit-speed geodesic with
nonzero velocity `diag (1, -1)` along which `det` is identically `1`, hence not strictly convex. -/
theorem witness_det_posDefGeodesic_const_fin_two :
    let V₀ : TangentSpace (𝓘(ℝ, SymMatrix (Fin 2))) (1 : PosDefHadamard (Fin 2)) :=
      (tangentSpaceCastModel (𝓘(ℝ, SymMatrix (Fin 2))) (1 : PosDefHadamard (Fin 2))).symm
        ⟨Matrix.diagonal ![1, -1], Matrix.isSymm_diagonal _⟩
    V₀ ≠ 0 ∧ (∀ t : ℝ, (posDefGeodesic (1 : PosDefHadamard (Fin 2)) V₀ t).mat.det = 1) ∧
      ¬ StrictConvexOn ℝ Set.univ (fun t : ℝ ↦
        (posDefGeodesic (1 : PosDefHadamard (Fin 2)) V₀ t).mat.det) := by
  intro V₀
  have hV0 : V₀ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun X : TangentSpace (𝓘(ℝ, SymMatrix (Fin 2)))
        (1 : PosDefHadamard (Fin 2)) ↦ (tangentSpaceCastModel (𝓘(ℝ, SymMatrix (Fin 2)))
        (1 : PosDefHadamard (Fin 2)) X).val 0 0) h0
    simp [V₀] at h00
  have hdet (t : ℝ) : (posDefGeodesic (1 : PosDefHadamard (Fin 2)) V₀ t).mat.det = 1 := by
    have hsmul : t • Matrix.diagonal (![1, -1] : Fin 2 → ℝ) = Matrix.diagonal ![t, -t] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [posDefGeodesic_mat, sqrt_one_posDef, invSqrt_one_posDef]
    simp only [Matrix.PosDefMatrix.coe_one, Matrix.one_mul, Matrix.mul_one, V₀,
      ContinuousLinearEquiv.apply_symm_apply, hsmul, Matrix.exp_diagonal, Matrix.det_diagonal,
      Fin.prod_univ_two]
    simp [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  refine ⟨hV0, hdet, fun hsc ↦ ?_⟩
  have hlt := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [hdet, smul_eq_mul] at hlt; linarith

/-- Concrete `Fin 2` negative-curvature witness at `I₂`: for the orthonormal tangent pair
`E₁₁ = diag (1, 0)` and `E₁₂ = (1 / √2) (e₀₁ + e₁₀)`,
`⟪R(E₁₁, E₁₂) E₁₂, E₁₁⟫_{I₂} = -1 / 4` and the sectional curvature is `-1 / 4 < 0`. -/
theorem witness_negative_curvature_fin_two :
    let J₂ := 𝓘(ℝ, SymMatrix (Fin 2))
    let E₁₁ : TangentSpace J₂ (1 : PosDefHadamard (Fin 2)) :=
      (tangentSpaceCastModel J₂ (1 : PosDefHadamard (Fin 2))).symm
        ⟨Matrix.diagonal ![1, 0], Matrix.isSymm_diagonal _⟩
    let E₁₂ : TangentSpace J₂ (1 : PosDefHadamard (Fin 2)) :=
      (tangentSpaceCastModel J₂ (1 : PosDefHadamard (Fin 2))).symm
        ⟨Matrix.of (fun i j : Fin 2 ↦ if i ≠ j then 1 / Real.sqrt 2 else 0), by
          ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, ne_comm]⟩
    LinearIndependent ℝ ![E₁₁, E₁₂] ∧
      inner ℝ ((CovariantDerivative.leviCivitaConnection J₂
        (PosDefHadamard (Fin 2))).curvatureTensor 1 E₁₁ E₁₂ E₁₂) E₁₁ = -(1 / 4 : ℝ) ∧
      (CovariantDerivative.leviCivitaConnection J₂ (PosDefHadamard (Fin 2))).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection J₂
            (M := PosDefHadamard (Fin 2))) 1 E₁₁ E₁₂ = -(1 / 4 : ℝ) := by
  intro J₂ E₁₁ E₁₂
  have hinner_num : inner ℝ ((CovariantDerivative.leviCivitaConnection J₂
        (PosDefHadamard (Fin 2))).curvatureTensor 1 E₁₁ E₁₂ E₁₂) E₁₁ = -(1 / 4 : ℝ) := by
    rw [inner_curvatureTensor_posDefHadamard_eq, invSqrt_one_posDef]; dsimp only [E₁₁, E₁₂, J₂]
    simp only [Matrix.PosDefMatrix.coe_one, Matrix.one_mul, Matrix.mul_one,
      ContinuousLinearEquiv.apply_symm_apply, Matrix.PosDefMatrix.frobNormSq_def,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]
    norm_num
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hgram : Matrix.gram ℝ ![E₁₁, E₁₂] = 1 := by
    ext i j; rw [Matrix.gram_apply, Matrix.one_apply]; fin_cases i <;> fin_cases j
    all_goals
      dsimp [E₁₁, E₁₂, J₂]; rw [inner_posDefHadamard]
      simp only [PosDefHadamard.mat_one, inv_one, Matrix.one_mul,
        ContinuousLinearEquiv.apply_symm_apply, Matrix.trace, Matrix.diag_apply,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, one_div,
        Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one, ite_not, ↓reduceIte,
        mul_zero, add_zero, zero_add, mul_one]
      norm_num
    rw [hsq]; norm_num
  have hli : LinearIndependent ℝ ![E₁₁, E₁₂] := Matrix.det_gram_ne_zero_iff_linearIndependent.mp
    (by rw [hgram, Matrix.det_one]; exact one_ne_zero)
  refine ⟨hli, hinner_num, ?_⟩
  rw [CovariantDerivative.sectionalCurvature_apply, hinner_num, hgram, Matrix.det_one, div_one]

end GeodesicsAndGradients

end Matrix

end
