module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Projective Space Model and Furstenberg's Projective Measure Lemma

Implements the projective-space and measure-theoretic machinery for Furstenberg's proof of Borel's
Zariski density theorem:

1. **Rank-1 orthogonal projection model `Dynamics.ProjSpace`** of real projective space
   $\mathbb{P}(\mathbb{R}^M)$ as symmetric idempotent trace-one matrices, inheriting compactness,
   metric topology, and Borel measurability directly from `Matrix (Fin M) (Fin M) ℝ`.
2. **Furstenberg's projective measure lemma** (`Dynamics.furstenberg_isUnit_of_forall_proper_zero`)
   and **minimal positive-measure invariant subspace extraction**
   (`Dynamics.exists_invariant_subspace_precompact`) for connected groups preserving a Borel
   probability measure on `Dynamics.ProjSpace M`.

## Main declarations

- `Dynamics.ProjSpace`, `Dynamics.projOfVec`, `Dynamics.projSubspace`, `Dynamics.glProjAct`:
  rank-1 projection carrier for $\mathbb{P}(\mathbb{R}^M)$, linear subspaces, and continuous
  `GL (Fin M) ℝ` action.
- `Dynamics.furstenberg_isUnit_of_forall_proper_zero`: Furstenberg's lemma when no proper
  subspace carries positive measure.
- `Dynamics.exists_invariant_subspace_precompact`: connected-group extraction of a nonzero
  invariant subspace with positive measure on which the induced action is projectively precompact.
-/

public section

open Filter MeasureTheory Module Set Topology
open scoped ENNReal Matrix Matrix.Norms.Elementwise

namespace Dynamics

/-! ### 1. Rank-1 orthogonal projection model of `ℙ(ℝ^M)` -/

section ProjSpaceModel

/-- Rank-1 orthogonal projection model of real projective space `ℙ(ℝ^M)`: symmetric idempotent
matrices of trace `1`. -/
@[expose]
def ProjSpace (M : ℕ) : Type :=
  {P : Matrix (Fin M) (Fin M) ℝ // Pᵀ = P ∧ P * P = P ∧ P.trace = 1}

noncomputable instance instMetricSpaceProjSpace (M : ℕ) : MetricSpace (ProjSpace M) :=
  MetricSpace.induced Subtype.val (fun _ _ h ↦ Subtype.ext h) inferInstance

noncomputable instance instMeasurableSpaceProjSpace (M : ℕ) : MeasurableSpace (ProjSpace M) :=
  borel (ProjSpace M)

instance instBorelSpaceProjSpace (M : ℕ) : BorelSpace (ProjSpace M) := ⟨rfl⟩

private theorem dotProduct_self_nonneg {M : ℕ} (u : Fin M → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private theorem dotProduct_self_pos_iff {M : ℕ} {u : Fin M → ℝ} :
    0 < u ⬝ᵥ u ↔ u ≠ 0 := by
  constructor
  · intro h h0; subst h0; simp at h
  · intro hu
    have hne : u ⬝ᵥ u ≠ 0 := by
      intro h0
      apply hu; ext i
      have hsq : u i * u i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).mp h0 i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hsq
    exact lt_of_le_of_ne (dotProduct_self_nonneg u) hne.symm

private theorem trace_mul_transpose_self {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    (A * Aᵀ).trace = ∑ i : Fin M, ∑ j : Fin M, (A i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

private theorem eq_zero_of_symm_idemp_trace_zero {M : ℕ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hsym : Rᵀ = R) (hidemp : R * R = R) (htr : R.trace = 0) : R = 0 := by
  have hsum : ∑ i : Fin M, ∑ j : Fin M, (R i j) ^ 2 = 0 := by
    rw [← trace_mul_transpose_self, hsym, hidemp, htr]
  ext i j
  have hi : ∑ k : Fin M, (R i k) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (R a b)).mp hsum i (Finset.mem_univ i)
  have hij : (R i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (R i b)).mp hi j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hij

/-- The set of rank-1 orthogonal projections is compact in `Matrix (Fin M) (Fin M) ℝ`. -/
theorem isCompact_projSpace_set (M : ℕ) :
    IsCompact {P : Matrix (Fin M) (Fin M) ℝ | Pᵀ = P ∧ P * P = P ∧ P.trace = 1} := by
  have hclosed :
      IsClosed {P : Matrix (Fin M) (Fin M) ℝ | Pᵀ = P ∧ P * P = P ∧ P.trace = 1} := by
    have hc1 : IsClosed {P : Matrix (Fin M) (Fin M) ℝ | Pᵀ = P} :=
      isClosed_eq (continuous_matrix fun i j ↦ continuous_apply_apply j i) continuous_id
    have hc2 : IsClosed {P : Matrix (Fin M) (Fin M) ℝ | P * P = P} :=
      isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id
    have hc3 : IsClosed {P : Matrix (Fin M) (Fin M) ℝ | P.trace = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply_apply i i) continuous_const
    exact hc1.inter (hc2.inter hc3)
  have hsub : {P : Matrix (Fin M) (Fin M) ℝ | Pᵀ = P ∧ P * P = P ∧ P.trace = 1} ⊆
      Metric.closedBall (0 : Matrix (Fin M) (Fin M) ℝ) 1 := by
    intro P ⟨hsym, hidemp, htr⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    have hsum : ∑ a : Fin M, ∑ b : Fin M, (P a b) ^ 2 = 1 := by
      rw [← trace_mul_transpose_self, hsym, hidemp, htr]
    have hle1 : (P i j) ^ 2 ≤ 1 := by
      have h1 : (P i j) ^ 2 ≤ ∑ b : Fin M, (P i b) ^ 2 :=
        Finset.single_le_sum (f := fun b ↦ (P i b) ^ 2) (fun b _ ↦ sq_nonneg _)
          (Finset.mem_univ j)
      have h2 : ∑ b : Fin M, (P i b) ^ 2 ≤ ∑ a : Fin M, ∑ b : Fin M, (P a b) ^ 2 :=
        Finset.single_le_sum (f := fun a ↦ ∑ b : Fin M, (P a b) ^ 2)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]; exact hle1
  exact (isCompact_closedBall (0 : Matrix (Fin M) (Fin M) ℝ) 1).of_isClosed_subset hclosed hsub

instance compactSpace_projSpace (M : ℕ) : CompactSpace (ProjSpace M) := by
  refine isCompact_univ_iff.mp ?_
  let valFn : ProjSpace M → Matrix (Fin M) (Fin M) ℝ := fun P ↦ P.val
  have hind : Topology.IsInducing valFn := ⟨rfl⟩
  refine hind.isCompact_iff.mpr ?_
  rw [Set.image_univ]
  convert isCompact_projSpace_set M using 1
  ext Q
  exact ⟨by rintro ⟨P, rfl⟩; exact P.property, fun hQ ↦ ⟨⟨Q, hQ⟩, rfl⟩⟩

/-- Every element of `ProjSpace M` is `u uᵀ` for a unit vector `u : Fin M → ℝ`. -/
theorem exists_unit_vecMulVec_of_projSpace {M : ℕ} (P : ProjSpace M) :
    ∃ u : Fin M → ℝ, u ⬝ᵥ u = 1 ∧ P.val = Matrix.vecMulVec u u := by
  obtain ⟨hsym, hidemp, htr⟩ := P.property
  have hne : P.val ≠ 0 := fun h0 ↦ by simp [h0] at htr
  obtain ⟨w, hw⟩ : ∃ w : Fin M → ℝ, P.val.mulVec w ≠ 0 := by
    by_contra h; push Not at h
    apply hne; ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  let v : Fin M → ℝ := P.val.mulVec w
  have hv_fix : P.val.mulVec v = v := by
    simp only [v, Matrix.mulVec_mulVec, hidemp]
  have hvv : 0 < v ⬝ᵥ v := dotProduct_self_pos_iff.mpr hw
  let r : ℝ := Real.sqrt (v ⬝ᵥ v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hvv
  let u : Fin M → ℝ := r⁻¹ • v
  have hu_dot : u ⬝ᵥ u = 1 := by
    have hrr : r * r = v ⬝ᵥ v := Real.mul_self_sqrt hvv.le
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← hrr]; field_simp [hr_pos.ne']
  have hu_fix : P.val.mulVec u = u := by
    simp only [u, Matrix.mulVec_smul, hv_fix]
  let Q : Matrix (Fin M) (Fin M) ℝ := Matrix.vecMulVec u u
  have hQ_sym : Qᵀ = Q := by ext i j; simp [Q, Matrix.vecMulVec_apply, mul_comm]
  have hPQ : P.val * Q = Q := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hi := congrFun hu_fix i
    simp only [Matrix.mulVec, dotProduct] at hi
    rw [← hi, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hQP : Q * P.val = Q := by
    have := congrArg Matrix.transpose hPQ
    rw [Matrix.transpose_mul, hQ_sym, hsym] at this
    exact this
  have hQQ : Q * Q = Q := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have : ∑ k : Fin M, u i * u k * (u k * u j) = u i * (u ⬝ᵥ u) * u j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [this, hu_dot, mul_one]
  have hQ_tr : Q.trace = 1 := by
    simpa [Q, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct] using hu_dot
  have hR0 : P.val - Q = 0 := eq_zero_of_symm_idemp_trace_zero
    (by rw [Matrix.transpose_sub, hsym, hQ_sym])
    (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hidemp, hPQ, hQP, hQQ]; abel)
    (by rw [Matrix.trace_sub, htr, hQ_tr, sub_self])
  exact ⟨u, hu_dot, sub_eq_zero.mp hR0⟩

/-- Rank-1 orthogonal projection onto the line spanned by a nonzero vector `u : Fin M → ℝ`. -/
noncomputable def projOfVec {M : ℕ} (u : Fin M → ℝ) (hu : u ≠ 0) : ProjSpace M :=
  ⟨(u ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u u, by
    have hpos : 0 < u ⬝ᵥ u := dotProduct_self_pos_iff.mpr hu
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    · ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      have hsum :
          ∑ k : Fin M, (u ⬝ᵥ u)⁻¹ * (u i * u k) * ((u ⬝ᵥ u)⁻¹ * (u k * u j)) =
          (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ u) * (u i * u j) := by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum, mul_assoc (u ⬝ᵥ u)⁻¹, inv_mul_cancel₀ hpos.ne', mul_one]
    · rw [Matrix.trace_smul, smul_eq_mul]
      have htr : (Matrix.vecMulVec u u).trace = u ⬝ᵥ u := by
        simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
      rw [htr, inv_mul_cancel₀ hpos.ne']⟩

theorem projOfVec_val {M : ℕ} (u : Fin M → ℝ) (hu : u ≠ 0) :
    (projOfVec u hu).val = (u ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u u := by rfl

theorem projOfVec_mulVec {M : ℕ} (u : Fin M → ℝ) (hu : u ≠ 0) (v : Fin M → ℝ) :
    (projOfVec u hu).val.mulVec v = ((u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ v)) • u := by
  ext i
  simp only [projOfVec_val, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem projOfVec_eq_iff {M : ℕ} {u v : Fin M → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    projOfVec u hu = projOfVec v hv ↔ ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos_iff.mpr hu
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_iff.mpr hv
  constructor
  · intro heq
    have hmul : (projOfVec u hu).val.mulVec v = (projOfVec v hv).val.mulVec v :=
      congrArg (fun P : ProjSpace M ↦ P.val.mulVec v) heq
    rw [projOfVec_mulVec, projOfVec_mulVec, inv_mul_cancel₀ hv_pos.ne', one_smul] at hmul
    refine ⟨(u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ v), ?_, hmul.symm⟩
    intro hc; rw [hc, zero_smul] at hmul; exact hv hmul.symm
  · rintro ⟨c, hc, rfl⟩
    apply Subtype.ext; ext i j
    simp only [projOfVec_val, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp [hc, hu_pos.ne']

/-- Projective subspace `ℙ(W) ⊆ ProjSpace M` associated to a linear subspace `W ≤ ℝ^M`. -/
def projSubspace {M : ℕ} (W : Submodule ℝ (Fin M → ℝ)) : Set (ProjSpace M) :=
  {P | ∀ v : Fin M → ℝ, P.val.mulVec v ∈ W}

theorem projSubspace_def {M : ℕ} (W : Submodule ℝ (Fin M → ℝ)) :
    projSubspace W = {P | ∀ v : Fin M → ℝ, P.val.mulVec v ∈ W} := by rfl

theorem projOfVec_mem_projSubspace_iff {M : ℕ} {W : Submodule ℝ (Fin M → ℝ)}
    {u : Fin M → ℝ} (hu : u ≠ 0) :
    projOfVec u hu ∈ projSubspace W ↔ u ∈ W := by
  have hpos : 0 < u ⬝ᵥ u := dotProduct_self_pos_iff.mpr hu
  constructor
  · intro h
    have hu' := h u
    rw [projOfVec_mulVec, inv_mul_cancel₀ hpos.ne', one_smul] at hu'
    exact hu'
  · intro huW v
    rw [projOfVec_mulVec]
    exact W.smul_mem _ huW

theorem mem_projSubspace_of_vecMulVec_iff {M : ℕ} {W : Submodule ℝ (Fin M → ℝ)}
    {P : ProjSpace M} {u : Fin M → ℝ} (hu : u ⬝ᵥ u = 1) (hP : P.val = Matrix.vecMulVec u u) :
    P ∈ projSubspace W ↔ u ∈ W := by
  have hu_ne : u ≠ 0 := dotProduct_self_pos_iff.mp (by linarith)
  have hPe : P = projOfVec u hu_ne := Subtype.ext (by simp [projOfVec_val, hP, hu])
  rw [hPe, projOfVec_mem_projSubspace_iff]

theorem isClosed_projSubspace {M : ℕ} (W : Submodule ℝ (Fin M → ℝ)) :
    IsClosed (projSubspace W) := by
  have hW : IsClosed (W : Set (Fin M → ℝ)) := Submodule.isClosed_of_finiteDimensional W
  rw [show projSubspace W =
      ⋂ v : Fin M → ℝ, (fun P : ProjSpace M ↦ P.val.mulVec v) ⁻¹' W by
    ext P; simp [projSubspace]]
  refine isClosed_iInter fun v ↦ hW.preimage ?_
  refine continuous_pi fun i ↦ ?_
  change Continuous fun P : ProjSpace M ↦ ∑ j : Fin M, P.val i j * v j
  have hval : Continuous (Subtype.val : ProjSpace M → Matrix (Fin M) (Fin M) ℝ) :=
    continuous_induced_dom
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_apply_apply i j).comp hval).mul continuous_const

theorem projSubspace_inf {M : ℕ} (W₁ W₂ : Submodule ℝ (Fin M → ℝ)) :
    projSubspace (W₁ ⊓ W₂) = projSubspace W₁ ∩ projSubspace W₂ := by
  ext P; simp [projSubspace, forall_and]

@[simp] theorem projSubspace_top {M : ℕ} :
    projSubspace (⊤ : Submodule ℝ (Fin M → ℝ)) = Set.univ := by
  ext P; simp [projSubspace]

@[simp] theorem projSubspace_bot {M : ℕ} :
    projSubspace (⊥ : Submodule ℝ (Fin M → ℝ)) = ∅ := by
  ext P; simp only [mem_empty_iff_false, iff_false]
  obtain ⟨u, hu, hP⟩ := exists_unit_vecMulVec_of_projSpace P
  rw [mem_projSubspace_of_vecMulVec_iff hu hP, Submodule.mem_bot]
  exact dotProduct_self_pos_iff.mp (by linarith)

/-- Raw formula `A • P = (tr(A P Aᵀ))⁻¹ (A P Aᵀ)` for the projective action of `A`. -/
noncomputable def matProjAct {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (P : ProjSpace M) :
    Matrix (Fin M) (Fin M) ℝ :=
  (A * P.val * Aᵀ).trace⁻¹ • (A * P.val * Aᵀ)

private theorem mat_mul_vecMulVec_mul_transpose {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℝ)
    (u : Fin K → ℝ) :
    A * Matrix.vecMulVec u u * Aᵀ = Matrix.vecMulVec (A.mulVec u) (A.mulVec u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct]
  calc ∑ l : Fin K, (∑ k : Fin K, A i k * (u k * u l)) * A j l
      = ∑ l : Fin K, ∑ k : Fin K, A i k * (u k * u l) * A j l :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_mul _ _ _
    _ = ∑ k : Fin K, ∑ l : Fin K, A i k * (u k * u l) * A j l := Finset.sum_comm
    _ = ∑ k : Fin K, (A i k * u k) * ∑ l : Fin K, A j l * u l :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (∑ k : Fin K, A i k * u k) * ∑ l : Fin K, A j l * u l := (Finset.sum_mul _ _ _).symm

private theorem trace_mat_mul_proj_mul_transpose_of_vec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    {P : ProjSpace M} {u : Fin M → ℝ} (hP : P.val = Matrix.vecMulVec u u) :
    (A * P.val * Aᵀ).trace = (A.mulVec u) ⬝ᵥ (A.mulVec u) := by
  rw [hP, mat_mul_vecMulVec_mul_transpose]
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]

/-- Continuous action of `GL (Fin M) ℝ` on `ProjSpace M`. -/
noncomputable def glProjAct {M : ℕ} (g : GL (Fin M) ℝ) (P : ProjSpace M) : ProjSpace M :=
  ⟨matProjAct g.val P, by
    obtain ⟨u, hu, hP⟩ := exists_unit_vecMulVec_of_projSpace P
    have hu_ne : u ≠ 0 := dotProduct_self_pos_iff.mp (by linarith)
    have hgu_ne : g.val.mulVec u ≠ 0 := fun h0 ↦ hu_ne <| by
      have := congrArg g⁻¹.val.mulVec h0
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have heq : matProjAct g.val P = (projOfVec (g.val.mulVec u) hgu_ne).val := by
      rw [matProjAct, trace_mat_mul_proj_mul_transpose_of_vec g.val hP,
        hP, mat_mul_vecMulVec_mul_transpose, projOfVec_val]
    rw [heq]; exact (projOfVec (g.val.mulVec u) hgu_ne).property⟩

theorem glProjAct_val {M : ℕ} (g : GL (Fin M) ℝ) (P : ProjSpace M) :
    (glProjAct g P).val = matProjAct g.val P := by rfl

theorem glProjAct_projOfVec {M : ℕ} (g : GL (Fin M) ℝ) {u : Fin M → ℝ} (hu : u ≠ 0)
    (hgu : g.val.mulVec u ≠ 0) :
    glProjAct g (projOfVec u hu) = projOfVec (g.val.mulVec u) hgu := by
  have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos_iff.mpr hu
  have hgu_pos : 0 < (g.val.mulVec u) ⬝ᵥ (g.val.mulVec u) := dotProduct_self_pos_iff.mpr hgu
  apply Subtype.ext
  simp only [glProjAct_val, matProjAct, projOfVec_val, Matrix.mul_smul, Matrix.smul_mul,
    mat_mul_vecMulVec_mul_transpose, Matrix.trace_smul, smul_eq_mul, smul_smul]
  have htr : (Matrix.vecMulVec (g.val.mulVec u) (g.val.mulVec u)).trace =
      (g.val.mulVec u) ⬝ᵥ (g.val.mulVec u) := by
    simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
  rw [htr]; congr 1; field_simp [hu_pos.ne', hgu_pos.ne']

@[simp] theorem glProjAct_one {M : ℕ} (P : ProjSpace M) :
    glProjAct (1 : GL (Fin M) ℝ) P = P := by
  obtain ⟨u, hu, hP⟩ := exists_unit_vecMulVec_of_projSpace P
  have hu_ne : u ≠ 0 := dotProduct_self_pos_iff.mp (by linarith)
  have hPe : P = projOfVec u hu_ne := Subtype.ext (by simp [projOfVec_val, hP, hu])
  rw [hPe, glProjAct_projOfVec (1 : GL (Fin M) ℝ) hu_ne (by simpa using hu_ne)]
  simp [Matrix.one_mulVec]

theorem glProjAct_mul {M : ℕ} (g₁ g₂ : GL (Fin M) ℝ) (P : ProjSpace M) :
    glProjAct (g₁ * g₂) P = glProjAct g₁ (glProjAct g₂ P) := by
  obtain ⟨u, hu, hP⟩ := exists_unit_vecMulVec_of_projSpace P
  have hu_ne : u ≠ 0 := dotProduct_self_pos_iff.mp (by linarith)
  have hPe : P = projOfVec u hu_ne := Subtype.ext (by simp [projOfVec_val, hP, hu])
  have h2 : g₂.val.mulVec u ≠ 0 := fun h0 ↦ hu_ne <| by
    have := congrArg g₂⁻¹.val.mulVec h0
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have h12 : g₁.val.mulVec (g₂.val.mulVec u) ≠ 0 := fun h0 ↦ h2 <| by
    have := congrArg g₁⁻¹.val.mulVec h0
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have h12' : (g₁ * g₂).val.mulVec u ≠ 0 := by
    simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec] using h12
  rw [hPe, glProjAct_projOfVec g₂ hu_ne h2, glProjAct_projOfVec g₁ h2 h12,
    glProjAct_projOfVec (g₁ * g₂) hu_ne h12']
  apply Subtype.ext
  simp only [projOfVec_val, Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec]

theorem continuous_glProjAct {M : ℕ} :
    Continuous (fun p : GL (Fin M) ℝ × ProjSpace M ↦ glProjAct p.1 p.2) := by
  refine continuous_induced_rng.mpr ?_
  have hprod : Continuous fun p : GL (Fin M) ℝ × ProjSpace M ↦ p.1.val * p.2.val * p.1.valᵀ := by
    have hg : Continuous fun p : GL (Fin M) ℝ × ProjSpace M ↦ p.1.val :=
      Units.continuous_val.comp continuous_fst
    have hP : Continuous fun p : GL (Fin M) ℝ × ProjSpace M ↦ p.2.val :=
      continuous_induced_dom.comp continuous_snd
    have hgT : Continuous fun p : GL (Fin M) ℝ × ProjSpace M ↦ p.1.valᵀ :=
      continuous_matrix fun i j ↦ (continuous_apply_apply j i).comp hg
    exact (hg.matrix_mul hP).matrix_mul hgT
  have htr :
      Continuous fun p : GL (Fin M) ℝ × ProjSpace M ↦ (p.1.val * p.2.val * p.1.valᵀ).trace :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply_apply i i).comp hprod
  refine (htr.inv₀ fun p ↦ ?_).smul hprod
  obtain ⟨u, hu, hP⟩ := exists_unit_vecMulVec_of_projSpace p.2
  rw [trace_mat_mul_proj_mul_transpose_of_vec p.1.val hP]
  refine (dotProduct_self_pos_iff.mpr fun h0 ↦ ?_).ne'
  have hu_ne : u ≠ 0 := dotProduct_self_pos_iff.mp (by linarith)
  apply hu_ne
  have := congrArg p.1⁻¹.val.mulVec h0
  rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact this

theorem glProjAct_mem_projSubspace_iff {M : ℕ} (g : GL (Fin M) ℝ)
    (W : Submodule ℝ (Fin M → ℝ)) (P : ProjSpace M) :
    glProjAct g P ∈ projSubspace (W.map (Matrix.mulVecLin g.val)) ↔ P ∈ projSubspace W := by
  obtain ⟨u, hu, hP⟩ := exists_unit_vecMulVec_of_projSpace P
  have hu_ne : u ≠ 0 := dotProduct_self_pos_iff.mp (by linarith)
  have hPe : P = projOfVec u hu_ne := Subtype.ext (by simp [projOfVec_val, hP, hu])
  have hgu_ne : g.val.mulVec u ≠ 0 := fun h0 ↦ hu_ne <| by
    have := congrArg g⁻¹.val.mulVec h0
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  rw [hPe, glProjAct_projOfVec g hu_ne hgu_ne, projOfVec_mem_projSubspace_iff,
    projOfVec_mem_projSubspace_iff, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, hgv⟩
    have hvu : v = u := by
      have := congrArg g⁻¹.val.mulVec hgv
      simpa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] using this
    exact hvu ▸ hv
  · intro huW; exact ⟨u, huW, rfl⟩

theorem preimage_glProjAct_projSubspace {M : ℕ} (g : GL (Fin M) ℝ)
    (W : Submodule ℝ (Fin M → ℝ)) :
    glProjAct g ⁻¹' projSubspace (W.map (Matrix.mulVecLin g.val)) = projSubspace W :=
  ext fun P ↦ glProjAct_mem_projSubspace_iff g W P

theorem glProjAct_eq_matProjAct_smul {M : ℕ} (g : GL (Fin M) ℝ) {c : ℝ} (hc : c ≠ 0)
    (P : ProjSpace M) :
    (glProjAct g P).val = matProjAct (c • g.val) P := by
  simp only [glProjAct_val, matProjAct, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, smul_eq_mul, mul_inv]
  congr 1; field_simp [hc]

/-- If `c_n • g_n → B` with `c_n > 0` and `P ∉ ℙ(ker B)`, then `g_n • P` converges into
`ℙ(im B)`. -/
theorem tendsto_glProjAct_of_tendsto_smul {M : ℕ} {g : ℕ → GL (Fin M) ℝ} {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) {B : Matrix (Fin M) (Fin M) ℝ}
    (hlim : Tendsto (fun n ↦ c n • (g n).val) atTop (𝓝 B))
    {P : ProjSpace M} (hP : P ∉ projSubspace (LinearMap.ker (Matrix.mulVecLin B))) :
    ∃ Q ∈ projSubspace (LinearMap.range (Matrix.mulVecLin B)),
      Tendsto (fun n ↦ glProjAct (g n) P) atTop (𝓝 Q) := by
  obtain ⟨u, hu, hPu⟩ := exists_unit_vecMulVec_of_projSpace P
  have hBu_ne : B.mulVec u ≠ 0 := by
    intro h0; apply hP
    rw [mem_projSubspace_of_vecMulVec_iff hu hPu, LinearMap.mem_ker]; exact h0
  let Q : ProjSpace M := projOfVec (B.mulVec u) hBu_ne
  refine ⟨Q, (projOfVec_mem_projSubspace_iff hBu_ne).mpr ⟨u, rfl⟩, ?_⟩
  let valFn : ProjSpace M → Matrix (Fin M) (Fin M) ℝ := fun P ↦ P.val
  have hind : Topology.IsInducing valFn := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff]
  dsimp only [valFn, Function.comp_def]
  have hQ_eq : Q.val = matProjAct B P := by
    rw [matProjAct, trace_mat_mul_proj_mul_transpose_of_vec B hPu, hPu,
      mat_mul_vecMulVec_mul_transpose, projOfVec_val]
  rw [hQ_eq]
  have hfun : (fun n ↦ (glProjAct (g n) P).val) = fun n ↦ matProjAct (c n • (g n).val) P :=
    funext fun n ↦ glProjAct_eq_matProjAct_smul (g n) (hc n).ne' P
  rw [hfun]
  have hprod : Tendsto (fun n ↦ (c n • (g n).val) * P.val * (c n • (g n).val)ᵀ) atTop
      (𝓝 (B * P.val * Bᵀ)) := by
    have hT : Tendsto (fun n ↦ (c n • (g n).val)ᵀ) atTop (𝓝 Bᵀ) :=
      ((continuous_matrix fun i j ↦ continuous_apply_apply j i).tendsto B).comp hlim
    exact (((continuous_id.matrix_mul continuous_const).tendsto B).comp hlim).mul hT
  have htr_cont : Continuous (Matrix.trace : Matrix (Fin M) (Fin M) ℝ → ℝ) :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply_apply i i
  have htr : Tendsto (fun n ↦ ((c n • (g n).val) * P.val * (c n • (g n).val)ᵀ).trace) atTop
      (𝓝 (B * P.val * Bᵀ).trace) :=
    (htr_cont.tendsto _).comp hprod
  have htr_ne : (B * P.val * Bᵀ).trace ≠ 0 := by
    rw [trace_mat_mul_proj_mul_transpose_of_vec B hPu]
    exact (dotProduct_self_pos_iff.mpr hBu_ne).ne'
  exact (htr.inv₀ htr_ne).smul hprod

end ProjSpaceModel

/-! ### 2. Furstenberg's projective measure lemma and invariant subspace extraction -/

section FurstenbergLemma

/-- **Furstenberg's Projective Measure Lemma (non-degenerate case).** If a Borel probability
measure `ν` on `ProjSpace M` assigns zero mass to every proper projective subspace and is
preserved by `g_n ∈ GL (Fin M) ℝ`, then every nonzero limit `B` of `c_n • g_n` (`c_n > 0`)
is invertible. -/
theorem furstenberg_isUnit_of_forall_proper_zero {M : ℕ}
    (ν : Measure (ProjSpace M)) [IsProbabilityMeasure ν]
    (g : ℕ → GL (Fin M) ℝ) (hinv : ∀ n, Measure.map (glProjAct (g n)) ν = ν)
    (hproper : ∀ W : Submodule ℝ (Fin M → ℝ), W ≠ ⊤ → ν (projSubspace W) = 0)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (B : Matrix (Fin M) (Fin M) ℝ) (hB_ne : B ≠ 0)
    (hlim : Tendsto (fun n ↦ c n • (g n).val) atTop (𝓝 B)) :
    IsUnit B := by
  by_contra hnotu
  let K : Submodule ℝ (Fin M → ℝ) := LinearMap.ker (Matrix.mulVecLin B)
  let I : Submodule ℝ (Fin M → ℝ) := LinearMap.range (Matrix.mulVecLin B)
  have hK_ne : K ≠ ⊤ := by
    intro htop; apply hB_ne; ext i j
    have h0 : B.mulVec (Pi.single j 1) = 0 := by
      have : Pi.single j (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
      exact this
    simpa [Matrix.mulVec_single] using congrFun h0 i
  have hI_ne : I ≠ ⊤ := by
    intro htop; apply hnotu
    have hsurj : Function.Surjective (Matrix.mulVecLin B) := LinearMap.range_eq_top.mp htop
    have hbij : Function.Bijective (Matrix.mulVecLin B) :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let e : (Fin M → ℝ) ≃ₗ[ℝ] (Fin M → ℝ) :=
      LinearEquiv.ofBijective (Matrix.mulVecLin B) hbij
    let C : Matrix (Fin M) (Fin M) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hC_mul : ∀ v : Fin M → ℝ, C.mulVec v = e.symm v := fun v ↦ by simp [C]
    have hBC : B * C = 1 := by
      ext i j
      have h1 : (B * C) i j = ((B * C).mulVec (Pi.single j 1)) i := by
        simp [Matrix.mulVec_single]
      rw [h1, ← Matrix.mulVec_mulVec, hC_mul]
      have h2 : B.mulVec (e.symm (Pi.single j 1)) = Pi.single j 1 :=
        e.apply_symm_apply (Pi.single j 1)
      rw [h2]
      simp [Matrix.one_apply, Pi.single_apply]
    have hCB : C * B = 1 := by
      ext i j
      have h1 : (C * B) i j = ((C * B).mulVec (Pi.single j 1)) i := by
        simp [Matrix.mulVec_single]
      rw [h1, ← Matrix.mulVec_mulVec, hC_mul]
      have h2 : e.symm (B.mulVec (Pi.single j 1)) = Pi.single j 1 :=
        e.symm_apply_apply (Pi.single j 1)
      rw [h2]
      simp [Matrix.one_apply, Pi.single_apply]
    exact ⟨⟨B, C, hBC, hCB⟩, rfl⟩
  have hνK : ν (projSubspace K) = 0 := hproper K hK_ne
  have hνI : ν (projSubspace I) = 0 := hproper I hI_ne
  have hclosed_zero : ∀ F : Set (ProjSpace M), IsClosed F → Disjoint F (projSubspace I) →
      ν F = 0 := by
    intro F hF hdisj
    have hmeas_act (n : ℕ) : Measurable (glProjAct (g n)) :=
      (continuous_glProjAct.comp (continuous_const.prodMk continuous_id)).measurable
    let indF : ProjSpace M → ℝ≥0∞ := F.indicator (1 : ProjSpace M → ℝ≥0∞)
    have heq_int (n : ℕ) : ν F = ∫⁻ x, indF (glProjAct (g n) x) ∂ν := by
      conv_lhs => rw [← hinv n]
      rw [Measure.map_apply (hmeas_act n) hF.measurableSet,
        ← lintegral_indicator_one (hF.measurableSet.preimage (hmeas_act n))]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : glProjAct (g n) x ∈ F <;> simp [indF, hx]
    have hae_lim : ∀ᵐ x ∂ν,
        Tendsto (fun n ↦ indF (glProjAct (g n) x)) atTop (𝓝 0) := by
      filter_upwards [compl_mem_ae_iff.mpr hνK] with x hx
      obtain ⟨Q, hQI, hQlim⟩ := tendsto_glProjAct_of_tendsto_smul hc hlim hx
      have hQF : Q ∈ Fᶜ := Set.disjoint_right.mp hdisj hQI
      have hev : ∀ᶠ n in atTop, glProjAct (g n) x ∈ Fᶜ :=
        hQlim.eventually (hF.isOpen_compl.mem_nhds hQF)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      have hnot : glProjAct (g n) x ∉ F := hn
      simp [indF, hnot]
    have htend :
        Tendsto (fun n ↦ ∫⁻ x, indF (glProjAct (g n) x) ∂ν) atTop
          (𝓝 (∫⁻ _, (0 : ℝ≥0∞) ∂ν)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
        (fun n ↦ (measurable_const.indicator hF.measurableSet).comp (hmeas_act n))
        (fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : glProjAct (g n) x ∈ F <;> simp [indF, hx])
        (by simp) hae_lim
    simp_rw [← heq_int, lintegral_zero] at htend
    exact tendsto_nhds_unique tendsto_const_nhds htend
  have hI_nonempty : (projSubspace I).Nonempty := by
    have : ∃ u : Fin M → ℝ, B.mulVec u ≠ 0 := by
      by_contra h; push Not at h
      exact hK_ne (Submodule.eq_top_iff'.mpr fun u ↦ h u)
    obtain ⟨u, hu⟩ := this
    exact ⟨projOfVec (B.mulVec u) hu, (projOfVec_mem_projSubspace_iff hu).mpr ⟨u, rfl⟩⟩
  let F : ℕ → Set (ProjSpace M) := fun k ↦
    {P : ProjSpace M | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist P (projSubspace I)}
  have hF_zero (k : ℕ) : ν (F k) = 0 := by
    refine hclosed_zero (F k)
      (isClosed_le continuous_const (Metric.continuous_infDist_pt (projSubspace I))) ?_
    rw [Set.disjoint_left]
    intro P hPF hPI
    change ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist P (projSubspace I) at hPF
    have h0 : Metric.infDist P (projSubspace I) = 0 := Metric.infDist_zero_of_mem hPI
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hcompl_eq : (projSubspace I)ᶜ = ⋃ k : ℕ, F k := by
    ext P; simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, F]
    rw [(isClosed_projSubspace I).notMem_iff_infDist_pos hI_nonempty]
    constructor
    · intro hpos
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact ⟨k, by simpa [one_div] using hk.le⟩
    · rintro ⟨k, hk⟩; exact lt_of_lt_of_le (by positivity) hk
  have hνIc : ν (projSubspace I)ᶜ = 0 := by
    rw [hcompl_eq, ← nonpos_iff_eq_zero]
    exact (measure_iUnion_le F).trans (by simp [hF_zero])
  have h1 : ν Set.univ = 0 := by
    rw [← union_compl_self (projSubspace I)]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hνI, hνIc])) bot_le
  exact absurd h1 (by simp)

private theorem measure_biUnion_eq_sum_of_inter_zero {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset β) (f : β → Set α) (hf : ∀ i ∈ s, MeasurableSet (f i))
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (f i ∩ f j) = 0) :
    μ (⋃ i ∈ s, f i) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hU : MeasurableSet (⋃ i ∈ s, f i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hdisj : μ (f a ∩ ⋃ i ∈ s, f i) = 0 := by
      rw [Set.inter_iUnion₂, ← nonpos_iff_eq_zero]
      refine (measure_biUnion_finset_le s fun i ↦ f a ∩ f i).trans ?_
      rw [Finset.sum_eq_zero]
      intro i hi
      exact hinter a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun heq ↦ ha (heq ▸ hi))
    have hadd := measure_union_add_inter (μ := μ) (f a) hU
    rw [hdisj, add_zero] at hadd
    rw [hadd, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦ hinter i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)]

/-- **Minimal positive-measure invariant subspace extraction.** If a connected topological group
`G` acts continuously on `ℝ^M` (`M ≥ 1`) preserving a Borel probability measure `ν` on
`ProjSpace M`, there is a nonzero `G`-invariant subspace `W ≤ ℝ^M` with `0 < ν(ℙ(W))` such
that every proper subspace `W' < W` has `ν(ℙ(W')) = 0`. -/
theorem exists_invariant_subspace_minimal {M : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (ρ : G →ₜ* GL (Fin M) ℝ)
    (ν : Measure (ProjSpace M)) [IsProbabilityMeasure ν]
    (hinv : ∀ g : G, Measure.map (glProjAct (ρ g)) ν = ν) :
    ∃ W : Submodule ℝ (Fin M → ℝ),
      W ≠ ⊥ ∧ 0 < ν (projSubspace W) ∧
      (∀ g : G, W.map (Matrix.mulVecLin (ρ g).val) = W) ∧
      (∀ W' : Submodule ℝ (Fin M → ℝ), W' < W → ν (projSubspace W') = 0) := by
  classical
  have hex : ∃ n : ℕ, ∃ W : Submodule ℝ (Fin M → ℝ),
      Module.finrank ℝ W = n ∧ 0 < ν (projSubspace W) :=
    ⟨Module.finrank ℝ (⊤ : Submodule ℝ (Fin M → ℝ)), ⊤, rfl, by
      rw [projSubspace_top, measure_univ]; exact zero_lt_one⟩
  let d : ℕ := Nat.find hex
  have hd_spec : ∃ W : Submodule ℝ (Fin M → ℝ),
      Module.finrank ℝ W = d ∧ 0 < ν (projSubspace W) := Nat.find_spec hex
  have hd_min : ∀ W : Submodule ℝ (Fin M → ℝ), Module.finrank ℝ W < d →
      ν (projSubspace W) = 0 := fun W hlt ↦ by
    by_contra hne
    exact Nat.find_min hex hlt ⟨W, rfl, pos_iff_ne_zero.mpr hne⟩
  let 𝒞 : Set (Submodule ℝ (Fin M → ℝ)) :=
    {W | Module.finrank ℝ W = d ∧ 0 < ν (projSubspace W)}
  have h𝒞_ne : 𝒞.Nonempty := hd_spec
  have hpair_zero : ∀ W₁ ∈ 𝒞, ∀ W₂ ∈ 𝒞, W₁ ≠ W₂ →
      ν (projSubspace W₁ ∩ projSubspace W₂) = 0 := by
    intro W₁ hW₁ W₂ hW₂ hne
    rw [← projSubspace_inf]
    refine hd_min (W₁ ⊓ W₂) ?_
    have hlt : W₁ ⊓ W₂ < W₁ := lt_of_le_of_ne inf_le_left fun heq ↦ hne <|
      Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right) (hW₁.1.trans hW₂.1.symm)
    exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hW₁.1
  let m : ℝ := sSup ((fun W ↦ (ν (projSubspace W)).toReal) '' 𝒞)
  have hbdd : BddAbove ((fun W ↦ (ν (projSubspace W)).toReal) '' 𝒞) :=
    ⟨1, by
      rintro _ ⟨W, _, rfl⟩
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  have hm_pos : 0 < m := by
    obtain ⟨W, hW⟩ := h𝒞_ne
    have hW_pos : 0 < (ν (projSubspace W)).toReal :=
      ENNReal.toReal_pos hW.2.ne' (measure_ne_top ν _)
    exact hW_pos.trans_le (le_csSup hbdd ⟨W, hW, rfl⟩)
  let 𝒞_half : Set (Submodule ℝ (Fin M → ℝ)) :=
    {W ∈ 𝒞 | m / 2 ≤ (ν (projSubspace W)).toReal}
  have h𝒞_half_ne : 𝒞_half.Nonempty := by
    obtain ⟨_, ⟨W, hW, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup (h𝒞_ne.image _) (half_lt_self hm_pos)
    exact ⟨W, hW, hgt.le⟩
  have h𝒞_half_fin : 𝒞_half.Finite := by
    by_contra hinf
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / m)
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf k
    have hsum_le : ∑ W ∈ s, ν (projSubspace W) ≤ 1 := by
      rw [← measure_biUnion_eq_sum_of_inter_zero ν s projSubspace
        (fun W _ ↦ (isClosed_projSubspace W).measurableSet)
        (fun W₁ h1 W₂ h2 hne ↦ hpair_zero W₁ (hs_sub h1).1 W₂ (hs_sub h2).1 hne)]
      exact prob_le_one
    have hsum_real : ∑ W ∈ s, (ν (projSubspace W)).toReal ≤ 1 := by
      rw [← ENNReal.toReal_sum (fun W _ ↦ measure_ne_top ν _)]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum_le)
    have hlower : (k : ℝ) * (m / 2) ≤ ∑ W ∈ s, (ν (projSubspace W)).toReal := by
      calc (k : ℝ) * (m / 2) = ∑ _W ∈ s, (m / 2) := by
            rw [Finset.sum_const, hs_card, nsmul_eq_mul]
        _ ≤ ∑ W ∈ s, (ν (projSubspace W)).toReal :=
            Finset.sum_le_sum fun W hW ↦ (hs_sub hW).2
    have : 1 < (k : ℝ) * (m / 2) := by
      have h1 : 2 < (k : ℝ) * m := (div_lt_iff₀ hm_pos).mp hk
      linarith
    linarith
  obtain ⟨W₀, hW₀_mem', hW₀_max'⟩ := Finset.exists_max_image h𝒞_half_fin.toFinset
    (fun W ↦ (ν (projSubspace W)).toReal) (h𝒞_half_fin.toFinset_nonempty.mpr h𝒞_half_ne)
  have hW₀_mem : W₀ ∈ 𝒞_half := h𝒞_half_fin.mem_toFinset.mp hW₀_mem'
  have hW₀_max :
      ∀ W ∈ 𝒞_half, (ν (projSubspace W)).toReal ≤ (ν (projSubspace W₀)).toReal :=
    fun W hW ↦ hW₀_max' W (h𝒞_half_fin.mem_toFinset.mpr hW)
  have hW₀_eq_m : (ν (projSubspace W₀)).toReal = m := by
    refine le_antisymm (le_csSup hbdd ⟨W₀, hW₀_mem.1, rfl⟩) (csSup_le (h𝒞_ne.image _) ?_)
    rintro _ ⟨W, hW, rfl⟩
    by_cases hhalf : m / 2 ≤ (ν (projSubspace W)).toReal
    · exact hW₀_max W ⟨hW, hhalf⟩
    · linarith [hW₀_mem.2]
  let ℱ_max : Set (Submodule ℝ (Fin M → ℝ)) :=
    {W ∈ 𝒞 | (ν (projSubspace W)).toReal = m}
  have hℱ_fin : ℱ_max.Finite :=
    h𝒞_half_fin.subset fun W ⟨hW, heq⟩ ↦ ⟨hW, by linarith⟩
  have hmeas_act (g : G) : Measurable (glProjAct (ρ g)) :=
    (continuous_glProjAct.comp (continuous_const.prodMk continuous_id)).measurable
  have hG_pres : ∀ g : G, ∀ W ∈ ℱ_max, W.map (Matrix.mulVecLin (ρ g).val) ∈ ℱ_max := by
    intro g W ⟨⟨hW_dim, hW_pos⟩, hW_m⟩
    have hlin_inj : Function.Injective (Matrix.mulVecLin (ρ g).val) := fun v₁ v₂ h ↦ by
      have := congrArg (ρ g)⁻¹.val.mulVec h
      simpa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] using this
    have hdim' : Module.finrank ℝ (W.map (Matrix.mulVecLin (ρ g).val)) = d := by
      rw [(Submodule.equivMapOfInjective (Matrix.mulVecLin (ρ g).val) hlin_inj W).finrank_eq.symm,
        hW_dim]
    have hmeas' : ν (projSubspace (W.map (Matrix.mulVecLin (ρ g).val))) = ν (projSubspace W) := by
      conv_lhs => rw [← hinv g]
      rw [Measure.map_apply (hmeas_act g) (isClosed_projSubspace _).measurableSet,
        preimage_glProjAct_projSubspace]
    exact ⟨⟨hdim', hmeas'.symm ▸ hW_pos⟩, by rw [hmeas', hW_m]⟩
  let Stab : Subgroup G :=
    { carrier := {g : G | W₀.map (Matrix.mulVecLin (ρ g).val) = W₀}
      one_mem' := by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change W₀.map (Matrix.mulVecLin (ρ (g₁ * g₂)).val) = W₀
        rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVecLin_mul, Submodule.map_comp]
        change (W₀.map (Matrix.mulVecLin (ρ g₂).val)).map (Matrix.mulVecLin (ρ g₁).val) = W₀
        rw [h₂, h₁]
      inv_mem' := fun {g} hg ↦ by
        have hcomp :
            (W₀.map (Matrix.mulVecLin (ρ g).val)).map (Matrix.mulVecLin (ρ g⁻¹).val) = W₀ := by
          rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, map_inv,
            ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.mulVecLin_one, Submodule.map_id]
        have hg' : W₀.map (Matrix.mulVecLin (ρ g).val) = W₀ := hg
        rwa [hg'] at hcomp }
  have hStab_closed : IsClosed (Stab : Set G) := by
    have hW₀_closed : IsClosed (W₀ : Set (Fin M → ℝ)) :=
      Submodule.isClosed_of_finiteDimensional W₀
    have hsub_eq :
        (Stab : Set G) = ⋂ w : W₀, (fun g : G ↦ (ρ g).val.mulVec w.val) ⁻¹' W₀ := by
      ext g; simp only [SetLike.mem_coe, mem_iInter, mem_preimage, Stab, Subgroup.mem_mk,
        Submonoid.mem_mk, Subsemigroup.mem_mk, mem_ofPred_eq]
      constructor
      · intro hg w
        have hw' : (ρ g).val.mulVec w.val ∈ W₀.map (Matrix.mulVecLin (ρ g).val) :=
          ⟨w.val, w.property, rfl⟩
        rwa [hg] at hw'
      · intro hle
        have hlin_inj : Function.Injective (Matrix.mulVecLin (ρ g).val) := fun v₁ v₂ h ↦ by
          have := congrArg (ρ g)⁻¹.val.mulVec h
          simpa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] using this
        refine Submodule.eq_of_le_of_finrank_eq ?_
          (Submodule.equivMapOfInjective (Matrix.mulVecLin (ρ g).val) hlin_inj W₀).finrank_eq.symm
        rintro _ ⟨w, hw, rfl⟩; exact hle ⟨w, hw⟩
    rw [hsub_eq]
    have hρ_val : Continuous (fun g : G ↦ (ρ g).val) :=
      (Units.continuous_val : Continuous (fun u : GL (Fin M) ℝ ↦
        (u : Matrix (Fin M) (Fin M) ℝ))).comp ρ.continuous
    refine isClosed_iInter fun w ↦ hW₀_closed.preimage ?_
    refine continuous_pi fun i ↦ ?_
    change Continuous fun g : G ↦ ∑ j : Fin M, (ρ g).val i j * w.val j
    exact continuous_finsetSum _ fun j _ ↦
      ((continuous_apply_apply i j).comp hρ_val).mul continuous_const
  have hStab_fin : Finite (G ⧸ Stab) := by
    let φ : G ⧸ Stab → ℱ_max := Quotient.lift
      (fun g ↦ ⟨W₀.map (Matrix.mulVecLin (ρ g).val),
        hG_pres g W₀ ⟨hW₀_mem.1, hW₀_eq_m⟩⟩)
      (fun g₁ g₂ hrel ↦ Subtype.ext <| by
        have hmem : g₁⁻¹ * g₂ ∈ Stab := QuotientGroup.leftRel_apply.mp hrel
        have h1 : W₀.map (Matrix.mulVecLin (ρ (g₁⁻¹ * g₂)).val) = W₀ := hmem
        calc W₀.map (Matrix.mulVecLin (ρ g₁).val)
            = (W₀.map (Matrix.mulVecLin (ρ (g₁⁻¹ * g₂)).val)).map
                (Matrix.mulVecLin (ρ g₁).val) := by rw [h1]
          _ = W₀.map (Matrix.mulVecLin (ρ (g₁ * (g₁⁻¹ * g₂))).val) := by
                rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul,
                  ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul]
          _ = W₀.map (Matrix.mulVecLin (ρ g₂).val) := by rw [mul_inv_cancel_left])
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ hq
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have heq :
          W₀.map (Matrix.mulVecLin (ρ g₁).val) = W₀.map (Matrix.mulVecLin (ρ g₂).val) :=
        congrArg Subtype.val hq
      refine QuotientGroup.eq.mpr ?_
      change W₀.map (Matrix.mulVecLin (ρ (g₁⁻¹ * g₂)).val) = W₀
      rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVecLin_mul, Submodule.map_comp,
        ← heq, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Matrix.GeneralLinearGroup.coe_mul,
        ← map_mul, inv_mul_cancel, map_one, Matrix.GeneralLinearGroup.coe_one,
        Matrix.mulVecLin_one, Submodule.map_id]
    have _ : Finite ℱ_max := hℱ_fin.to_subtype
    exact Finite.of_injective φ hφ_inj
  have hStab_open : IsOpen (Stab : Set G) := by
    rw [← isClosed_compl_iff]
    have hcompl : (Stab : Set G)ᶜ =
        ⋃ q : {q : G ⧸ Stab // q ≠ QuotientGroup.mk (1 : G)},
          (fun x : G ↦ q.val.out⁻¹ * x) ⁻¹' (Stab : Set G) := by
      ext x; simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, mem_preimage, Subtype.exists]
      constructor
      · intro hx
        refine ⟨QuotientGroup.mk x, fun h1 ↦ hx ?_, ?_⟩
        · have := QuotientGroup.eq.mp h1.symm
          simpa using this
        · have hmk : QuotientGroup.mk (QuotientGroup.mk x : G ⧸ Stab).out = QuotientGroup.mk x :=
            QuotientGroup.out_eq' _
          exact QuotientGroup.eq.mp hmk
      · rintro ⟨q, hq1, hx⟩ hxin
        apply hq1
        have h1 : QuotientGroup.mk q.out = QuotientGroup.mk x := QuotientGroup.eq.mpr hx
        rw [QuotientGroup.out_eq'] at h1
        rw [h1]
        exact (QuotientGroup.eq.mpr (by simpa using hxin)).symm
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun q ↦
      hStab_closed.preimage (continuous_const.mul continuous_id)
  have hStab_top : (Stab : Set G) = Set.univ :=
    IsClopen.eq_univ ⟨hStab_closed, hStab_open⟩ ⟨1, Stab.one_mem⟩
  have hW₀_ne : W₀ ≠ ⊥ := by
    intro hbot
    have hpos : 0 < ν (projSubspace W₀) := hW₀_mem.1.2
    rw [hbot, projSubspace_bot, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨W₀, hW₀_ne, hW₀_mem.1.2, fun g ↦ ?_, fun W' hW' ↦ hd_min W' ?_⟩
  · have : g ∈ (Stab : Set G) := hStab_top ▸ trivial; exact this
  · exact (Submodule.finrank_lt_finrank_of_lt hW').trans_eq hW₀_mem.1.1

/-- Combines minimal invariant subspace extraction with an orthonormal-basis reduction and
Furstenberg's lemma to obtain a positive-dimensional continuous `ρ_W : G →ₜ* GL(d, ℝ)`
intertwining `W` with `ℝ^d` whose projective image is precompact (all nonzero rescaled limits are
invertible). -/
theorem exists_invariant_subspace_precompact {M : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (ρ : G →ₜ* GL (Fin M) ℝ)
    (ν : Measure (ProjSpace M)) [IsProbabilityMeasure ν]
    (hinv : ∀ g : G, Measure.map (glProjAct (ρ g)) ν = ν) :
    ∃ (W : Submodule ℝ (Fin M → ℝ)) (d : ℕ) (_ : 0 < d) (E : Matrix (Fin M) (Fin d) ℝ)
      (ρW : G →ₜ* GL (Fin d) ℝ),
      0 < ν (projSubspace W) ∧
      (∀ g : G, W.map (Matrix.mulVecLin (ρ g).val) = W) ∧
      LinearMap.range (Matrix.mulVecLin E) = W ∧
      (∀ g : G, (ρ g).val * E = E * (ρW g).val) ∧
      (∀ (g : ℕ → G) (c : ℕ → ℝ), (∀ n, 0 < c n) →
        ∀ B : Matrix (Fin d) (Fin d) ℝ,
        B ≠ 0 → Tendsto (fun n ↦ c n • (ρW (g n)).val) atTop (𝓝 B) → IsUnit B) := by
  classical
  obtain ⟨W, hW_ne, hW_pos, hW_inv, hW_min⟩ := exists_invariant_subspace_minimal ρ ν hinv
  let W_E : Submodule ℝ (EuclideanSpace ℝ (Fin M)) :=
    W.map (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).symm.toLinearMap
  let d : ℕ := Module.finrank ℝ W_E
  have hd_pos : 0 < d := by
    have hne : W_E ≠ ⊥ := by
      intro hbot; apply hW_ne
      rw [eq_bot_iff]; intro v hv
      have : (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).symm v ∈ W_E := ⟨v, hv, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).symm.injective (by simpa using this)
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  let b : OrthonormalBasis (Fin d) ℝ W_E := stdOrthonormalBasis ℝ W_E
  let E : Matrix (Fin M) (Fin d) ℝ := Matrix.of fun i j ↦ (b j).val.ofLp i
  have hE_col (j : Fin d) : E.mulVec (Pi.single j 1) = (b j).val.ofLp := by
    ext i; simp [E, Matrix.mulVec_single]
  have hE_ortho : Eᵀ * E = 1 := by
    ext j k
    have horth := b.orthonormal.2
    have hnorm := b.orthonormal.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, E, Matrix.of_apply]
    have hinner :
        @inner ℝ _ _ (b j).val (b k).val = ∑ i : Fin M, (b j).val.ofLp i * (b k).val.ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, star_trivial, mul_comm]
    rw [← hinner]
    change @inner ℝ W_E _ (b j) (b k) = if j = k then 1 else 0
    by_cases hjk : j = k
    · subst hjk; simp [hnorm j]
    · simp [hjk, horth hjk]
  have hE_dot (v : Fin d → ℝ) : (E.mulVec v) ⬝ᵥ (E.mulVec v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hE_ortho, Matrix.one_mulVec]
  have hE_range : LinearMap.range (Matrix.mulVecLin E) = W := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hsum : E.mulVec v = ∑ j : Fin d, v j • (b j).val.ofLp := by
        ext i
        simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      change E.mulVec v ∈ W
      rw [hsum]
      refine W.sum_mem fun j _ ↦ W.smul_mem (v j) ?_
      obtain ⟨w, hw, hwe⟩ := (b j).property
      have : w = (b j).val.ofLp := by
        simpa using congrArg (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)) hwe
      exact this ▸ hw
    · intro w hw
      let wE : W_E := ⟨(WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).symm w, ⟨w, hw, rfl⟩⟩
      refine ⟨fun j ↦ b.repr wE j, ?_⟩
      have hrepr := b.sum_repr wE
      have hof : w = ∑ j : Fin d, b.repr wE j • (b j).val.ofLp := by
        have := congrArg (fun x : W_E ↦ x.val.ofLp) hrepr
        simpa [wE] using this.symm
      ext i
      change E.mulVec (fun j ↦ b.repr wE j) i = w i
      rw [hof]
      simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hEE_id_W : ∀ w ∈ W, E.mulVec (Eᵀ.mulVec w) = w := by
    intro w hw
    rw [← hE_range] at hw
    obtain ⟨v, rfl⟩ := hw
    change E.mulVec (Eᵀ.mulVec (E.mulVec v)) = E.mulVec v
    congr 1
    rw [Matrix.mulVec_mulVec, hE_ortho, Matrix.one_mulVec]
  have hρ_inter (g : G) : (ρ g).val * E = E * (Eᵀ * (ρ g).val * E) := by
    ext i j
    have hcol : ((ρ g).val * E).mulVec (Pi.single j 1) ∈ W := by
      rw [← Matrix.mulVec_mulVec, ← hW_inv g]
      exact ⟨E.mulVec (Pi.single j 1), hE_range ▸ ⟨Pi.single j 1, rfl⟩, rfl⟩
    have hfix := hEE_id_W _ hcol
    have hfix' := congrFun hfix i
    simp only [Matrix.mulVec_mulVec] at hfix'
    simpa [Matrix.mulVec_single, Matrix.mul_assoc] using hfix'.symm
  let ρW_mat (g : G) : Matrix (Fin d) (Fin d) ℝ := Eᵀ * (ρ g).val * E
  have hρW_mul (g₁ g₂ : G) : ρW_mat (g₁ * g₂) = ρW_mat g₁ * ρW_mat g₂ := by
    simp only [ρW_mat, map_mul, Matrix.GeneralLinearGroup.coe_mul]
    calc Eᵀ * ((ρ g₁).val * (ρ g₂).val) * E
        = Eᵀ * (ρ g₁).val * ((ρ g₂).val * E) := by simp [Matrix.mul_assoc]
      _ = Eᵀ * (ρ g₁).val * (E * (Eᵀ * (ρ g₂).val * E)) := by rw [hρ_inter g₂]
      _ = (Eᵀ * (ρ g₁).val * E) * (Eᵀ * (ρ g₂).val * E) := by simp [Matrix.mul_assoc]
  have hρW_one : ρW_mat 1 = 1 := by simp [ρW_mat, hE_ortho]
  let ρW_hom : G →* GL (Fin d) ℝ :=
    { toFun := fun g ↦
        ⟨ρW_mat g, ρW_mat g⁻¹, by rw [← hρW_mul, mul_inv_cancel, hρW_one],
          by rw [← hρW_mul, inv_mul_cancel, hρW_one]⟩
      map_one' := Units.ext hρW_one
      map_mul' := fun g₁ g₂ ↦ Units.ext (hρW_mul g₁ g₂) }
  have hρW_mat_cont : Continuous ρW_mat :=
    (continuous_const.matrix_mul (Units.continuous_val.comp ρ.continuous)).matrix_mul
      continuous_const
  let ρW : G →ₜ* GL (Fin d) ℝ :=
    { toMonoidHom := ρW_hom
      continuous_toFun := Units.continuous_iff.mpr
        ⟨hρW_mat_cont, hρW_mat_cont.comp continuous_inv⟩ }
  let ι : ProjSpace d → ProjSpace M := fun P ↦
    ⟨E * P.val * Eᵀ, by
      obtain ⟨hsym, hidemp, htr⟩ := P.property
      refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.transpose_mul, hsym, Matrix.mul_assoc]
      · calc (E * P.val * Eᵀ) * (E * P.val * Eᵀ)
            = E * P.val * (Eᵀ * E) * P.val * Eᵀ := by simp [Matrix.mul_assoc]
          _ = E * (P.val * P.val) * Eᵀ := by rw [hE_ortho, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = E * P.val * Eᵀ := by rw [hidemp]
      · rw [Matrix.trace_mul_cycle, hE_ortho, Matrix.one_mul, htr]⟩
  have hι_cont : Continuous ι := continuous_induced_rng.mpr
    ((continuous_const.matrix_mul continuous_induced_dom).matrix_mul continuous_const)
  have hι_inj : Function.Injective ι := fun P₁ P₂ h ↦ Subtype.ext <| by
    have hval := congrArg (fun Q : ProjSpace M ↦ Eᵀ * Q.val * E) h
    calc P₁.val = (Eᵀ * E) * P₁.val * (Eᵀ * E) := by rw [hE_ortho, Matrix.one_mul, Matrix.mul_one]
      _ = Eᵀ * (ι P₁).val * E := by simp [ι, Matrix.mul_assoc]
      _ = Eᵀ * (ι P₂).val * E := hval
      _ = (Eᵀ * E) * P₂.val * (Eᵀ * E) := by simp [ι, Matrix.mul_assoc]
      _ = P₂.val := by rw [hE_ortho, Matrix.one_mul, Matrix.mul_one]
  have hι_mem (P : ProjSpace d) : ι P ∈ projSubspace W := by
    intro v
    rw [← hE_range]
    exact ⟨(P.val * Eᵀ).mulVec v, by simp [ι, Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  have hι_range : Set.range ι = projSubspace W := by
    ext Q; refine ⟨by rintro ⟨P, rfl⟩; exact hι_mem P, fun hQW ↦ ?_⟩
    obtain ⟨u, hu, hQu⟩ := exists_unit_vecMulVec_of_projSpace Q
    have huW : u ∈ W := (mem_projSubspace_of_vecMulVec_iff hu hQu).mp hQW
    rw [← hE_range] at huW
    obtain ⟨v, rfl⟩ := huW
    change (E.mulVec v) ⬝ᵥ (E.mulVec v) = 1 at hu
    change Q.val = Matrix.vecMulVec (E.mulVec v) (E.mulVec v) at hQu
    have hv_dot : v ⬝ᵥ v = 1 := by rw [← hE_dot v]; exact hu
    have hv_ne : v ≠ 0 := dotProduct_self_pos_iff.mp (by linarith)
    refine ⟨projOfVec v hv_ne, Subtype.ext ?_⟩
    simp only [ι, projOfVec_val, hv_dot, inv_one, one_smul, hQu, mat_mul_vecMulVec_mul_transpose]
  have hι_equiv (g : G) (P : ProjSpace d) :
      ι (glProjAct (ρW g) P) = glProjAct (ρ g) (ι P) := by
    apply Subtype.ext
    change E * ((ρW_mat g * P.val * (ρW_mat g)ᵀ).trace⁻¹ •
        (ρW_mat g * P.val * (ρW_mat g)ᵀ)) * Eᵀ =
      ((ρ g).val * (E * P.val * Eᵀ) * (ρ g).valᵀ).trace⁻¹ •
        ((ρ g).val * (E * P.val * Eᵀ) * (ρ g).valᵀ)
    have hmul : E * (ρW_mat g * P.val * (ρW_mat g)ᵀ) * Eᵀ =
        (ρ g).val * (E * P.val * Eᵀ) * (ρ g).valᵀ := by
      have h1 : E * ρW_mat g = (ρ g).val * E := (hρ_inter g).symm
      have h2 : (ρW_mat g)ᵀ * Eᵀ = Eᵀ * (ρ g).valᵀ := by
        rw [← Matrix.transpose_mul, h1, Matrix.transpose_mul]
      calc E * (ρW_mat g * P.val * (ρW_mat g)ᵀ) * Eᵀ
          = (E * ρW_mat g) * P.val * ((ρW_mat g)ᵀ * Eᵀ) := by simp [Matrix.mul_assoc]
        _ = ((ρ g).val * E) * P.val * (Eᵀ * (ρ g).valᵀ) := by rw [h1, h2]
        _ = (ρ g).val * (E * P.val * Eᵀ) * (ρ g).valᵀ := by simp [Matrix.mul_assoc]
    have htr : (ρW_mat g * P.val * (ρW_mat g)ᵀ).trace =
        ((ρ g).val * (E * P.val * Eᵀ) * (ρ g).valᵀ).trace := by
      calc (ρW_mat g * P.val * (ρW_mat g)ᵀ).trace
          = ((Eᵀ * E) * (ρW_mat g * P.val * (ρW_mat g)ᵀ)).trace := by
              rw [hE_ortho, Matrix.one_mul]
        _ = (E * (ρW_mat g * P.val * (ρW_mat g)ᵀ) * Eᵀ).trace :=
              (Matrix.trace_mul_cycle E (ρW_mat g * P.val * (ρW_mat g)ᵀ) Eᵀ).symm
        _ = ((ρ g).val * (E * P.val * Eᵀ) * (ρ g).valᵀ).trace := by rw [hmul]
    rw [Matrix.mul_smul, Matrix.smul_mul, hmul, htr]
  have hι_closed_emb : Topology.IsClosedEmbedding ι :=
    hι_cont.isClosedEmbedding hι_inj
  have hι_meas_img : ∀ s : Set (ProjSpace d), MeasurableSet s → MeasurableSet (ι '' s) :=
    fun _ hs ↦ hι_closed_emb.measurableEmbedding.measurableSet_image.mpr hs
  let νW_raw : Measure (ProjSpace d) :=
    Measure.comap ι ((ν (projSubspace W))⁻¹ • ν.restrict (projSubspace W))
  have _ : IsProbabilityMeasure νW_raw := by
    refine ⟨?_⟩
    rw [Measure.comap_apply ι hι_inj hι_meas_img _ MeasurableSet.univ, Set.image_univ,
      hι_range, smul_apply, Measure.restrict_apply (isClosed_projSubspace W).measurableSet,
      Set.inter_self, smul_eq_mul,
      ENNReal.inv_mul_cancel hW_pos.ne' (measure_ne_top ν _)]
  have hνW_inv (g : G) : Measure.map (glProjAct (ρW g)) νW_raw = νW_raw := by
    have hmg : Measurable (glProjAct (ρW g)) :=
      (continuous_glProjAct.comp (continuous_const.prodMk continuous_id)).measurable
    have hmρ : Measurable (glProjAct (ρ g)) :=
      (continuous_glProjAct.comp (continuous_const.prodMk continuous_id)).measurable
    ext s hs
    rw [Measure.map_apply hmg hs,
      Measure.comap_apply ι hι_inj hι_meas_img _ (hs.preimage hmg),
      Measure.comap_apply ι hι_inj hι_meas_img _ hs,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    have hpre : ι '' (glProjAct (ρW g) ⁻¹' s) =
        glProjAct (ρ g) ⁻¹' (ι '' s) ∩ projSubspace W := by
      ext Q; constructor
      · rintro ⟨P, hPs, rfl⟩
        exact ⟨⟨glProjAct (ρW g) P, hPs, hι_equiv g P⟩, hι_mem P⟩
      · rintro ⟨⟨P, hPs, hPQ⟩, hQW⟩
        rw [← hι_range] at hQW
        obtain ⟨P₀, rfl⟩ := hQW
        have hPeq : glProjAct (ρW g) P₀ = P := hι_inj ((hι_equiv g P₀).trans hPQ.symm)
        exact ⟨P₀, by change glProjAct (ρW g) P₀ ∈ s; rwa [hPeq], rfl⟩
    rw [hpre, Measure.restrict_apply (hι_meas_img s hs),
      Measure.restrict_apply
        (((hι_meas_img s hs).preimage hmρ).inter (isClosed_projSubspace W).measurableSet),
      Set.inter_assoc, Set.inter_self]
    conv_rhs =>
      rw [← hinv g, Measure.map_apply hmρ
        ((hι_meas_img s hs).inter (isClosed_projSubspace W).measurableSet)]
    congr 1; ext Q
    have hWpre : glProjAct (ρ g) Q ∈ projSubspace W ↔ Q ∈ projSubspace W := by
      have := glProjAct_mem_projSubspace_iff (ρ g) W Q
      rwa [hW_inv g] at this
    simp [hWpre]
  have hνW_proper (U : Submodule ℝ (Fin d → ℝ)) (hU : U ≠ ⊤) :
      νW_raw (projSubspace U) = 0 := by
    rw [Measure.comap_apply ι hι_inj hι_meas_img _ (isClosed_projSubspace U).measurableSet,
      smul_apply, smul_eq_mul]
    have himg : ι '' projSubspace U = projSubspace (U.map (Matrix.mulVecLin E)) := by
      ext Q; constructor
      · rintro ⟨P, hPU, rfl⟩
        obtain ⟨v, hv, hPv⟩ := exists_unit_vecMulVec_of_projSpace P
        have hvU : v ∈ U := (mem_projSubspace_of_vecMulVec_iff hv hPv).mp hPU
        have hEv_dot : (E.mulVec v) ⬝ᵥ (E.mulVec v) = 1 := by rw [hE_dot v, hv]
        have hQE : (ι P).val = Matrix.vecMulVec (E.mulVec v) (E.mulVec v) := by
          simp [ι, hPv, mat_mul_vecMulVec_mul_transpose]
        exact (mem_projSubspace_of_vecMulVec_iff hEv_dot hQE).mpr ⟨v, hvU, rfl⟩
      · intro hQU
        obtain ⟨u, hu, hQu⟩ := exists_unit_vecMulVec_of_projSpace Q
        obtain ⟨v, hvU, rfl⟩ := (mem_projSubspace_of_vecMulVec_iff hu hQu).mp hQU
        change (E.mulVec v) ⬝ᵥ (E.mulVec v) = 1 at hu
        change Q.val = Matrix.vecMulVec (E.mulVec v) (E.mulVec v) at hQu
        have hv_dot : v ⬝ᵥ v = 1 := by rw [← hE_dot v]; exact hu
        have hv_ne : v ≠ 0 := dotProduct_self_pos_iff.mp (by linarith)
        refine ⟨projOfVec v hv_ne, (projOfVec_mem_projSubspace_iff hv_ne).mpr hvU,
          Subtype.ext ?_⟩
        simp [ι, projOfVec_val, hv_dot, hQu, mat_mul_vecMulVec_mul_transpose]
    rw [himg, Measure.restrict_apply (isClosed_projSubspace _).measurableSet]
    have hlt : U.map (Matrix.mulVecLin E) < W := by
      refine lt_of_le_of_ne (by rintro _ ⟨v, _, rfl⟩; exact hE_range ▸ ⟨v, rfl⟩)
        fun heq ↦ hU ?_
      rw [eq_top_iff]; intro v _
      have hvW : E.mulVec v ∈ W := hE_range ▸ ⟨v, rfl⟩
      rw [← heq] at hvW
      obtain ⟨v', hv'U, hEq⟩ := hvW
      have hv_eq : v' = v := by
        have := congrArg Eᵀ.mulVec hEq
        simpa [Matrix.mulVec_mulVec, hE_ortho] using this
      exact hv_eq ▸ hv'U
    have h0 : ν (projSubspace (U.map (Matrix.mulVecLin E))) = 0 := hW_min _ hlt
    rw [measure_mono_null Set.inter_subset_left h0, mul_zero]
  refine ⟨W, d, hd_pos, E, ρW, hW_pos, hW_inv, hE_range, hρ_inter,
    fun g c hc B hB hlim ↦ ?_⟩
  exact furstenberg_isUnit_of_forall_proper_zero νW_raw (fun n ↦ ρW (g n))
    (fun n ↦ hνW_inv (g n)) hνW_proper c hc B hB hlim

end FurstenbergLemma

end Dynamics
