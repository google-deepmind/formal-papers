module

public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Schmidt
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Hilbert-Space Singular Value Decomposition and Partial Diagonal Maps

Develops singular value decompositions `ContinuousLinearMap.IsSVD` for bounded linear operators
`Atilde : X →L[ℝ] Y` between real inner product spaces with arbitrary index type `ι` (covering
both finite-rank and countably infinite-rank operators), partial orthonormal Hilbert bases and
linear/nonlinear diagonal maps `InnerProductSpace.orthonormalDiagOp` and
`InnerProductSpace.orthonormalDiagMap` acting on `closure (span ℝ (range v))`, existence of a
countable SVD with `Tendsto σ cofinite (𝓝 0)` for every compact operator, and concrete
infinite-rank (`lp 2`), finite-rank kernel, and non-compact identity witnesses.

## Main declarations

* `ContinuousLinearMap.IsSVD`: predicate for an SVD system `(u, v, σ)` of `Atilde : X →L[ℝ] Y`
  over an arbitrary index type `ι`.
* `ContinuousLinearMap.IsSVD.apply_right`, `ContinuousLinearMap.IsSVD.adjoint_apply_left`,
  `ContinuousLinearMap.IsSVD.gram_apply_right`, `ContinuousLinearMap.IsSVD.singularValue_le_opNorm`,
  `ContinuousLinearMap.IsSVD.hasSum_adjoint_apply`, `ContinuousLinearMap.IsSVD.hasSum_gram_apply`,
  `ContinuousLinearMap.IsSVD.hasSum_apply_norm_sq`,
  `ContinuousLinearMap.IsSVD.closure_span_right_eq_orthogonal_ker`,
  `ContinuousLinearMap.IsSVD.hasSum_repr_orthogonal_ker`,
  `ContinuousLinearMap.IsSVD.norm_sq_eq_ker_proj_add_tsum_inner_sq`,
  `ContinuousLinearMap.IsSVD.adjoint`: core SVD identities, normal-equation Gram diagonalization,
  orthogonal decomposition relative to `ker Atilde`, and adjoint symmetry.
* `InnerProductSpace.orthonormalHilbertBasis`, `InnerProductSpace.orthonormalDiagOp`,
  `InnerProductSpace.orthonormalDiagMap`: partial orthonormal Hilbert basis of
  `(Submodule.span ℝ (Set.range v)).topologicalClosure` and linear/nonlinear diagonal maps along
  an orthonormal family `v : ι → X`, including Lipschitz preservation
  (`lipschitzWith_orthonormalDiagMap`) and contraction inversion on coordinates
  (`eq_of_sub_orthonormalDiagMap_eq`).
* `IsCompactOperator.exists_isSVD`: existence of a countable SVD `(s, u, v, σ)` with
  `Tendsto σ cofinite (𝓝 0)` for any compact operator between real Hilbert spaces.
* `ContinuousLinearMap.harmonicSvdOp`, `ContinuousLinearMap.isSVD_harmonicSvdOp`,
  `ContinuousLinearMap.fstProjHalf`, `ContinuousLinearMap.isSVD_fstProjHalf`,
  `ContinuousLinearMap.not_isCompactOperator_of_isSVD_id`: concrete infinite-rank compact witness,
  finite-rank witness with nontrivial kernel, and non-compact identity SVD sharpness witness.

## References

* Clemens Arndt, Alexander Denker, Sören Dittmer, Nick Heilenkötter, Meira Iske, et al.,
  *Invertible residual networks in the context of regularization theory for linear inverse
  problems*, arXiv:2306.01335 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### 1. Singular Value Decomposition Predicate and Core Identities -/

section IsSVDDef

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A system `(u, v, σ)` indexed by `ι` is a singular value decomposition (`IsSVD`) of
`Atilde : X →L[ℝ] Y` if `(u_j)` and `(v_j)` are orthonormal families in `Y` and `X`, every
singular value `σ_j` is strictly positive, `(span ℝ (range v))ᗮ = ker Atilde`, and every
`Atilde x` expands unconditionally as `∑' j, (σ_j * ⟪x, v_j⟫_ℝ) • u_j`. -/
@[expose]
def IsSVD (Atilde : X →L[ℝ] Y) (u : ι → Y) (v : ι → X) (σ : ι → ℝ) : Prop :=
  Orthonormal ℝ u ∧
  Orthonormal ℝ v ∧
  (∀ j, 0 < σ j) ∧
  (Submodule.span ℝ (Set.range v))ᗮ = LinearMap.ker (Atilde : X →ₗ[ℝ] Y) ∧
  (∀ x : X, HasSum (fun j ↦ (σ j * ⟪x, v j⟫_ℝ) • u j) (Atilde x))

/-- Definitional equation for `ContinuousLinearMap.IsSVD`. -/
theorem isSVD_def (Atilde : X →L[ℝ] Y) (u : ι → Y) (v : ι → X) (σ : ι → ℝ) :
    Atilde.IsSVD u v σ =
      (Orthonormal ℝ u ∧ Orthonormal ℝ v ∧ (∀ j, 0 < σ j) ∧
        (Submodule.span ℝ (Set.range v))ᗮ = LinearMap.ker (Atilde : X →ₗ[ℝ] Y) ∧
        (∀ x : X, HasSum (fun j ↦ (σ j * ⟪x, v j⟫_ℝ) • u j) (Atilde x))) :=
  rfl

/-- Logical characterization of `ContinuousLinearMap.IsSVD`. -/
theorem isSVD_iff {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} :
    Atilde.IsSVD u v σ ↔
      Orthonormal ℝ u ∧ Orthonormal ℝ v ∧ (∀ j, 0 < σ j) ∧
        (Submodule.span ℝ (Set.range v))ᗮ = LinearMap.ker (Atilde : X →ₗ[ℝ] Y) ∧
        (∀ x : X, HasSum (fun j ↦ (σ j * ⟪x, v j⟫_ℝ) • u j) (Atilde x)) :=
  Iff.rfl

end IsSVDDef

namespace IsSVD

section Basic

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}

/-- The left singular vectors `(u_j)` in an SVD form an orthonormal family in `Y`. -/
theorem orthonormal_left (h : Atilde.IsSVD u v σ) : Orthonormal ℝ u := h.1

/-- The right singular vectors `(v_j)` in an SVD form an orthonormal family in `X`. -/
theorem orthonormal_right (h : Atilde.IsSVD u v σ) : Orthonormal ℝ v := h.2.1

/-- Every singular value `σ_j` in an SVD is strictly positive. -/
theorem singularValue_pos (h : Atilde.IsSVD u v σ) (j : ι) : 0 < σ j := h.2.2.1 j

/-- Every singular value `σ_j` in an SVD is nonnegative. -/
theorem singularValue_nonneg (h : Atilde.IsSVD u v σ) (j : ι) : 0 ≤ σ j :=
  (h.singularValue_pos j).le

/-- The orthogonal complement of the span of `(v_j)` equals `ker Atilde`. -/
theorem orthogonal_span_right (h : Atilde.IsSVD u v σ) :
    (Submodule.span ℝ (Set.range v))ᗮ = LinearMap.ker (Atilde : X →ₗ[ℝ] Y) :=
  h.2.2.2.1

/-- The SVD expansion `Atilde x = ∑' j, (σ_j * ⟪x, v_j⟫_ℝ) • u_j` holds unconditionally. -/
theorem hasSum_apply (h : Atilde.IsSVD u v σ) (x : X) :
    HasSum (fun j ↦ (σ j * ⟪x, v j⟫_ℝ) • u j) (Atilde x) :=
  h.2.2.2.2 x

/-- Action of `Atilde` on a right singular vector: `Atilde (v_j) = σ_j • u_j`. -/
theorem apply_right (h : Atilde.IsSVD u v σ) (j : ι) :
    Atilde (v j) = σ j • u j := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then σ j • u j else 0) (Atilde (v j)) := by
    refine (h.hasSum_apply (v j)).congr_fun fun k ↦ ?_
    rcases eq_or_ne k j with rfl | hkj
    · simp [h.orthonormal_right.norm_eq_one k]
    · simp [hkj, h.orthonormal_right.inner_eq_zero (Ne.symm hkj)]
  exact hsum.unique (hasSum_ite_eq j (σ j • u j))

/-- Every right singular vector satisfies `‖Atilde (v_j)‖ = σ_j`. -/
theorem norm_apply_right (h : Atilde.IsSVD u v σ) (j : ι) : ‖Atilde (v j)‖ = σ j := by
  rw [h.apply_right j, norm_smul, Real.norm_eq_abs, h.orthonormal_left.norm_eq_one j,
    mul_one, abs_of_pos (h.singularValue_pos j)]

/-- Every singular value is bounded above by the operator norm: `σ_j ≤ ‖Atilde‖`. -/
theorem singularValue_le_opNorm (h : Atilde.IsSVD u v σ) (j : ι) : σ j ≤ ‖Atilde‖ := by
  calc
    σ j = ‖Atilde (v j)‖ := (h.norm_apply_right j).symm
    _ ≤ ‖Atilde‖ * ‖v j‖ := Atilde.le_opNorm (v j)
    _ = ‖Atilde‖ := by rw [h.orthonormal_right.norm_eq_one j, mul_one]

/-- If `‖Atilde‖ ≤ 1`, then every singular value satisfies `σ_j ≤ 1`. -/
theorem singularValue_le_one (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) (j : ι) :
    σ j ≤ 1 :=
  (h.singularValue_le_opNorm j).trans hnorm

/-- If `‖Atilde‖ ≤ 1`, then every squared singular value satisfies `σ_j ^ 2 ≤ 1`. -/
theorem singularValue_sq_le_one (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) (j : ι) :
    σ j ^ 2 ≤ 1 := by
  nlinarith [h.singularValue_nonneg j, h.singularValue_le_one hnorm j]

/-- A singular value decomposition has bounded singular values (bounded above by `‖Atilde‖`). -/
theorem bddAbove_singularValue (h : Atilde.IsSVD u v σ) : BddAbove (Set.range σ) :=
  ⟨‖Atilde‖, by rintro _ ⟨j, rfl⟩; exact h.singularValue_le_opNorm j⟩

/-- A singular value decomposition has bounded squared singular values. -/
theorem bddAbove_abs_singularValue_sq (h : Atilde.IsSVD u v σ) :
    BddAbove (Set.range fun j ↦ |σ j ^ 2|) :=
  ⟨‖Atilde‖ ^ 2, by
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (h.singularValue_nonneg j) (h.singularValue_le_opNorm j) 2⟩

/-- Vectors in `ker Atilde` are orthogonal to every right singular vector `v_j`. -/
theorem inner_right_eq_zero_of_mem_ker (h : Atilde.IsSVD u v σ) {x : X}
    (hx : x ∈ LinearMap.ker (Atilde : X →ₗ[ℝ] Y)) (j : ι) : ⟪x, v j⟫_ℝ = 0 := by
  rw [← h.orthogonal_span_right, Submodule.mem_orthogonal'] at hx
  exact hx (v j) (Submodule.subset_span ⟨j, rfl⟩)

/-- Pythagorean formula for `‖Atilde x‖ ^ 2` along the SVD:
`HasSum (fun j ↦ σ_j ^ 2 * ⟪x, v_j⟫_ℝ ^ 2) (‖Atilde x‖ ^ 2)`. -/
theorem hasSum_apply_norm_sq (h : Atilde.IsSVD u v σ) (x : X) :
    HasSum (fun j ↦ σ j ^ 2 * ⟪x, v j⟫_ℝ ^ 2) (‖Atilde x‖ ^ 2) := by
  have horth : Pairwise fun i j ↦
      ⟪(σ i * ⟪x, v i⟫_ℝ) • u i, (σ j * ⟪x, v j⟫_ℝ) • u j⟫_ℝ = 0 := fun i j hij ↦ by
    simp [real_inner_smul_left, real_inner_smul_right, h.orthonormal_left.inner_eq_zero hij]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth (h.hasSum_apply x)).congr_fun ?_
  intro j
  rw [norm_smul, Real.norm_eq_abs, h.orthonormal_left.norm_eq_one j, mul_one, sq_abs, mul_pow]

/-- Inner product of `Atilde x` with a left singular vector `u_j` equals `σ_j * ⟪x, v_j⟫_ℝ`. -/
theorem inner_apply_left (h : Atilde.IsSVD u v σ) (x : X) (j : ι) :
    ⟪Atilde x, u j⟫_ℝ = σ j * ⟪x, v j⟫_ℝ := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then σ j * ⟪x, v j⟫_ℝ else 0) ⟪u j, Atilde x⟫_ℝ := by
    refine ((innerSL ℝ (u j)).hasSum (h.hasSum_apply x)).congr_fun fun k ↦ ?_
    dsimp only [innerSL_apply_apply]
    rw [real_inner_smul_right]
    rcases eq_or_ne k j with rfl | hkj
    · simp [h.orthonormal_left.norm_eq_one k]
    · simp [hkj, h.orthonormal_left.inner_eq_zero (Ne.symm hkj)]
  rw [real_inner_comm]
  exact ((hasSum_ite_eq j (σ j * ⟪x, v j⟫_ℝ)).unique hsum).symm

end Basic

section Hilbert

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}

/-- Action of the adjoint `Atilde†` on a left singular vector: `Atilde† (u_j) = σ_j • v_j`. -/
theorem adjoint_apply_left (h : Atilde.IsSVD u v σ) (j : ι) :
    Atilde.adjoint (u j) = σ j • v j := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [adjoint_inner_left, real_inner_smul_left, real_inner_comm, h.inner_apply_left,
    real_inner_comm (v j) x]

/-- Action of the Gram operator `Atilde† ∘L Atilde` on a right singular vector:
`(Atilde† ∘L Atilde) (v_j) = σ_j ^ 2 • v_j`. -/
theorem gram_apply_right (h : Atilde.IsSVD u v σ) (j : ι) :
    (Atilde.adjoint ∘L Atilde) (v j) = (σ j ^ 2) • v j := by
  rw [comp_apply, h.apply_right j, map_smul, h.adjoint_apply_left j, smul_smul, sq]

/-- Unconditional SVD expansion of the adjoint `Atilde†`:
`HasSum (fun j ↦ (σ_j * ⟪y, u_j⟫_ℝ) • v_j) (Atilde† y)`. -/
theorem hasSum_adjoint_apply (h : Atilde.IsSVD u v σ) (y : Y) :
    HasSum (fun j ↦ (σ j * ⟪y, u j⟫_ℝ) • v j) (Atilde.adjoint y) := by
  have hinner : Summable fun j ↦ ⟪u j, y⟫_ℝ ^ 2 :=
    (h.orthonormal_left.inner_products_summable y).congr fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs]
  have hmem : Summable fun j ↦ ‖σ j * ⟪y, u j⟫_ℝ‖ ^ 2 := by
    have hcoeff : Summable fun j ↦ (‖Atilde‖ ^ 2) * ⟪u j, y⟫_ℝ ^ 2 :=
      hinner.mul_left (‖Atilde‖ ^ 2)
    refine hcoeff.of_nonneg_of_le (fun j ↦ sq_nonneg _) fun j ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, mul_pow, real_inner_comm y (u j)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (h.singularValue_nonneg j) (h.singularValue_le_opNorm j) 2)
      (sq_nonneg _)
  obtain ⟨s, hs⟩ := (h.orthonormal_right.orthogonalFamily.summable_iff_norm_sq_summable
    (fun j ↦ σ j * ⟪y, u j⟫_ℝ)).mpr hmem
  simp only [LinearIsometry.toSpanSingleton_apply] at hs
  suffices hseq : s = Atilde.adjoint y from hseq ▸ hs
  refine ext_inner_right ℝ fun x ↦ ?_
  have h1 : HasSum (fun j ↦ (σ j * ⟪y, u j⟫_ℝ) * ⟪v j, x⟫_ℝ) ⟪s, x⟫_ℝ := by
    have hl : HasSum (fun j ↦ ⟪(σ j * ⟪y, u j⟫_ℝ) • v j, x⟫_ℝ) ⟪s, x⟫_ℝ := by
      simpa only [innerSL_apply_apply, real_inner_comm x] using (innerSL ℝ x).hasSum hs
    exact hl.congr_fun fun j ↦ by rw [real_inner_smul_left]
  have h2 : HasSum (fun j ↦ (σ j * ⟪y, u j⟫_ℝ) * ⟪v j, x⟫_ℝ) ⟪Atilde.adjoint y, x⟫_ℝ := by
    rw [adjoint_inner_left]
    refine ((innerSL ℝ y).hasSum (h.hasSum_apply x)).congr_fun fun j ↦ ?_
    dsimp only [innerSL_apply_apply]
    rw [real_inner_smul_right, real_inner_comm x (v j)]
    ring
  exact h1.unique h2

/-- Unconditional spectral expansion of the Gram operator `Atilde† ∘L Atilde`:
`HasSum (fun j ↦ (σ_j ^ 2 * ⟪x, v_j⟫_ℝ) • v_j) ((Atilde† ∘L Atilde) x)`. -/
theorem hasSum_gram_apply (h : Atilde.IsSVD u v σ) (x : X) :
    HasSum (fun j ↦ (σ j ^ 2 * ⟪x, v j⟫_ℝ) • v j) ((Atilde.adjoint ∘L Atilde) x) := by
  refine (h.hasSum_adjoint_apply (Atilde x)).congr_fun fun j ↦ ?_
  rw [h.inner_apply_left x j, ← mul_assoc, sq]

omit [CompleteSpace Y] in
/-- In a complete domain `X`, the closed span of `(v_j)` equals `(ker Atilde)ᗮ`. -/
theorem closure_span_right_eq_orthogonal_ker (h : Atilde.IsSVD u v σ) :
    (Submodule.span ℝ (Set.range v)).topologicalClosure =
      (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, h.orthogonal_span_right]

/-- The orthogonal complement of `span ℝ (range u)` equals `ker (Atilde†)`. -/
theorem orthogonal_span_left (h : Atilde.IsSVD u v σ) :
    (Submodule.span ℝ (Set.range u))ᗮ = LinearMap.ker (Atilde.adjoint : Y →ₗ[ℝ] X) := by
  ext y
  rw [Submodule.mem_orthogonal', LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hy
    have hzero : HasSum (fun _ : ι ↦ (0 : X)) (Atilde.adjoint y) :=
      (h.hasSum_adjoint_apply y).congr_fun fun j ↦ by
        rw [hy (u j) (Submodule.subset_span ⟨j, rfl⟩), mul_zero, zero_smul]
    exact hzero.unique hasSum_zero
  · intro hy w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hz ↦ by rw [inner_add_right, hx, hz, add_zero])
      (fun r _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
    rintro _ ⟨j, rfl⟩
    have hsig : σ j * ⟪y, u j⟫_ℝ = 0 := by
      have hid := congrArg (fun x ↦ ⟪x, v j⟫_ℝ) hy
      rw [adjoint_inner_left, h.apply_right j, real_inner_smul_right, inner_zero_left] at hid
      exact hid
    exact (mul_eq_zero.mp hsig).resolve_left (h.singularValue_pos j).ne'

/-- Adjoint symmetry: if `(u, v, σ)` is an SVD of `Atilde`, then `(v, u, σ)` is an SVD of
`Atilde.adjoint`. -/
theorem adjoint (h : Atilde.IsSVD u v σ) : Atilde.adjoint.IsSVD v u σ :=
  ⟨h.orthonormal_right, h.orthonormal_left, h.singularValue_pos, h.orthogonal_span_left,
    h.hasSum_adjoint_apply⟩

end Hilbert

end IsSVD

/-! ### 2. Partial Orthonormal Hilbert Bases, Linear & Nonlinear Diagonal Maps -/

end ContinuousLinearMap

namespace InnerProductSpace

section PartialOrthonormal

variable {ι X : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private instance instCompleteSpaceSpanRangeClosure (v : ι → X) :
    CompleteSpace (Submodule.span ℝ (Set.range v)).topologicalClosure :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Given an orthonormal family `v : ι → X` in a real Hilbert space, constructs the canonical
Hilbert basis of the closed span `(Submodule.span ℝ (Set.range v)).topologicalClosure`. -/
@[expose]
noncomputable def orthonormalHilbertBasis {v : ι → X} (hv : Orthonormal ℝ v) :
    HilbertBasis ι ℝ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
  let K := (Submodule.span ℝ (Set.range v)).topologicalClosure
  let vSub : ι → K := fun j ↦
    ⟨v j, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)⟩
  have hvSub : Orthonormal ℝ vSub :=
    ⟨fun j ↦ hv.norm_eq_one j, fun {_ _} hij ↦ hv.inner_eq_zero hij⟩
  have hbot : (Submodule.span ℝ (Set.range vSub))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ hmem
    rw [Submodule.mem_orthogonal'] at hmem
    have hx_orth : x ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun r _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
      rintro _ ⟨j, rfl⟩
      exact hmem (vSub j) (Submodule.subset_span ⟨j, rfl⟩)
    have hx_cl : x ∈ (Submodule.span ℝ (Set.range v))ᗮᗮ :=
      (Submodule.orthogonal_orthogonal_eq_closure (Submodule.span ℝ (Set.range v))).symm ▸ hx
    have hx0 : ⟪x, x⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).mp hx_cl x hx_orth
    exact Subtype.ext (inner_self_eq_zero.mp hx0)
  HilbertBasis.mkOfOrthogonalEqBot hvSub hbot

/-- Coercion of `orthonormalHilbertBasis hv j` to the ambient space `X` is `v j`. -/
@[simp, grind =]
theorem coe_orthonormalHilbertBasis {v : ι → X} (hv : Orthonormal ℝ v) (j : ι) :
    (orthonormalHilbertBasis hv j : X) = v j := by
  dsimp only [orthonormalHilbertBasis]
  exact congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) j)

/-- Coordinate representation of the orthogonal projection of `x` onto
`(Submodule.span ℝ (Set.range v)).topologicalClosure` in `orthonormalHilbertBasis hv`. -/
@[simp, grind =]
theorem orthonormalHilbertBasis_repr_orthogonalProjectionOnto {v : ι → X} (hv : Orthonormal ℝ v)
    (x : X) (j : ι) :
    (orthonormalHilbertBasis hv).repr
        ((Submodule.span ℝ (Set.range v)).topologicalClosure.orthogonalProjectionOnto x) j =
      ⟪x, v j⟫_ℝ := by
  rw [HilbertBasis.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    coe_orthonormalHilbertBasis, real_inner_comm]

/-- For every `x : X`, the orthogonal series `∑' j, ⟪x, v_j⟫_ℝ • v_j` converges unconditionally
to `(Submodule.span ℝ (Set.range v)).topologicalClosure.starProjection x`. -/
theorem hasSum_inner_smul_starProjection_closure_span {v : ι → X} (hv : Orthonormal ℝ v) (x : X) :
    HasSum (fun j ↦ ⟪x, v j⟫_ℝ • v j)
      ((Submodule.span ℝ (Set.range v)).topologicalClosure.starProjection x) := by
  let K := (Submodule.span ℝ (Set.range v)).topologicalClosure
  have hsub := (orthonormalHilbertBasis hv).hasSum_repr (K.orthogonalProjectionOnto x)
  have hmap := K.subtypeL.hasSum hsub
  refine hmap.congr_fun fun j ↦ ?_
  rw [map_smul, Submodule.subtypeL_apply, orthonormalHilbertBasis_repr_orthogonalProjectionOnto,
    coe_orthonormalHilbertBasis]

/-- For every `x ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure`,
`HasSum (fun j ↦ ⟪x, v_j⟫_ℝ • v_j) x`. -/
theorem hasSum_inner_smul_of_mem_closure_span {v : ι → X} (hv : Orthonormal ℝ v) {x : X}
    (hx : x ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure) :
    HasSum (fun j ↦ ⟪x, v j⟫_ℝ • v j) x := by
  simpa only [Submodule.starProjection_eq_self_iff.mpr hx] using
    hasSum_inner_smul_starProjection_closure_span hv x

/-- Parseval identity on `(Submodule.span ℝ (Set.range v)).topologicalClosure`:
`HasSum (fun j ↦ ⟪x, v_j⟫_ℝ ^ 2) (‖x‖ ^ 2)`. -/
theorem hasSum_inner_sq_of_mem_closure_span {v : ι → X} (hv : Orthonormal ℝ v) {x : X}
    (hx : x ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure) :
    HasSum (fun j ↦ ⟪x, v j⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  have horth : Pairwise fun i j ↦ ⟪⟪x, v i⟫_ℝ • v i, ⟪x, v j⟫_ℝ • v j⟫_ℝ = 0 := fun i j hij ↦ by
    simp [real_inner_smul_left, real_inner_smul_right, hv.inner_eq_zero hij]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth
    (hasSum_inner_smul_of_mem_closure_span hv hx)).congr_fun fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, hv.norm_eq_one j, mul_one, sq_abs]

/-- Pythagorean norm decomposition relative to `(Submodule.span ℝ (Set.range v))ᗮ`: for any
`x : X`, `‖x‖ ^ 2 = ‖...starProjection x‖ ^ 2 + ∑' j, ⟪x, v_j⟫_ℝ ^ 2`. -/
theorem norm_sq_eq_starProjection_orthogonal_add_tsum_inner_sq {v : ι → X} (hv : Orthonormal ℝ v)
    (x : X) :
    ‖x‖ ^ 2 =
      ‖(Submodule.span ℝ (Set.range v))ᗮ.starProjection x‖ ^ 2 + ∑' j, ⟪x, v j⟫_ℝ ^ 2 := by
  let K := (Submodule.span ℝ (Set.range v)).topologicalClosure
  have horthK : Kᗮ = (Submodule.span ℝ (Set.range v))ᗮ := by
    change (Submodule.span ℝ (Set.range v)).topologicalClosureᗮ = (Submodule.span ℝ (Set.range v))ᗮ
    rw [← Submodule.orthogonal_orthogonal_eq_closure (Submodule.span ℝ (Set.range v)),
      Submodule.triorthogonal_eq_orthogonal]
  have hpyth := K.norm_sq_eq_add_norm_sq_starProjection x
  have hsum := hasSum_inner_sq_of_mem_closure_span hv (K.starProjection_apply_mem x)
  have hinner : (fun j ↦ ⟪K.starProjection x, v j⟫_ℝ ^ 2) = fun j ↦ ⟪x, v j⟫_ℝ ^ 2 := by
    ext j
    rw [K.inner_starProjection_left_eq_right x (v j),
      K.starProjection_eq_self_iff.mpr
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩))]
  have hproj_eq : (Submodule.span ℝ (Set.range v))ᗮ.starProjection x = Kᗮ.starProjection x := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [← horthK]
      exact Submodule.starProjection_apply_mem Kᗮ x
    · rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
      exact (Submodule.orthogonal_orthogonal_eq_closure
        (Submodule.span ℝ (Set.range v))).symm ▸ (K.starProjection_apply_mem x)
  rw [hinner] at hsum
  rw [hpyth, hproj_eq, hsum.tsum_eq, add_comm]

/-- Bounded diagonal linear operator `x ↦ ∑' j, (w_j * ⟪x, v_j⟫_ℝ) • v_j` acting along a
partial orthonormal family `v : ι → X`. -/
@[expose]
noncomputable def orthonormalDiagOp {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) : X →L[ℝ] X :=
  let K := (Submodule.span ℝ (Set.range v)).topologicalClosure
  let d : lp (fun _ : ι ↦ ℝ) ∞ :=
    ⟨w, memℓp_infty (let ⟨C, hC⟩ := hw; ⟨C, by rintro _ ⟨j, rfl⟩; exact hC ⟨j, rfl⟩⟩)⟩
  K.subtypeL ∘L (orthonormalHilbertBasis hv).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ∘L (lp.diagonalCLM d) ∘L
    (orthonormalHilbertBasis hv).repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    K.orthogonalProjectionOnto

/-- Definitional formula for `orthonormalDiagOp`. -/
theorem orthonormalDiagOp_def {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) :
    orthonormalDiagOp hv w hw =
      let K := (Submodule.span ℝ (Set.range v)).topologicalClosure
      let d : lp (fun _ : ι ↦ ℝ) ∞ :=
        ⟨w, memℓp_infty (let ⟨C, hC⟩ := hw; ⟨C, by rintro _ ⟨j, rfl⟩; exact hC ⟨j, rfl⟩⟩)⟩
      K.subtypeL ∘L
        (orthonormalHilbertBasis hv).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (lp.diagonalCLM d) ∘L
        (orthonormalHilbertBasis hv).repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        K.orthogonalProjectionOnto :=
  rfl

/-- Unconditional series expansion of `orthonormalDiagOp`:
`HasSum (fun j ↦ (w_j * ⟪x, v_j⟫_ℝ) • v_j) (orthonormalDiagOp hv w hw x)`. -/
theorem hasSum_orthonormalDiagOp {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) (x : X) :
    HasSum (fun j ↦ (w j * ⟪x, v j⟫_ℝ) • v j) (orthonormalDiagOp hv w hw x) := by
  let K := (Submodule.span ℝ (Set.range v)).topologicalClosure
  let d : lp (fun _ : ι ↦ ℝ) ∞ :=
    ⟨w, memℓp_infty (let ⟨C, hC⟩ := hw; ⟨C, by rintro _ ⟨j, rfl⟩; exact hC ⟨j, rfl⟩⟩)⟩
  have hsum := K.subtypeL.hasSum ((orthonormalHilbertBasis hv).hasSum_repr_symm
    (lp.diagonalCLM d ((orthonormalHilbertBasis hv).repr (K.orthogonalProjectionOnto x))))
  refine hsum.congr_fun fun j ↦ ?_
  rw [map_smul, Submodule.subtypeL_apply, lp.diagonalCLM_apply,
    orthonormalHilbertBasis_repr_orthogonalProjectionOnto, coe_orthonormalHilbertBasis]
  rfl

/-- Inner product of `orthonormalDiagOp hv w hw x` with `v_j` equals `w_j * ⟪x, v_j⟫_ℝ`. -/
theorem inner_orthonormalDiagOp {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) (x : X) (j : ι) :
    ⟪orthonormalDiagOp hv w hw x, v j⟫_ℝ = w j * ⟪x, v j⟫_ℝ := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then w j * ⟪x, v j⟫_ℝ else 0)
      ⟪v j, orthonormalDiagOp hv w hw x⟫_ℝ := by
    refine ((innerSL ℝ (v j)).hasSum (hasSum_orthonormalDiagOp hv w hw x)).congr_fun fun k ↦ ?_
    dsimp only [innerSL_apply_apply]
    rw [real_inner_smul_right]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hv.norm_eq_one k]
    · simp [hkj, hv.inner_eq_zero (Ne.symm hkj)]
  rw [real_inner_comm]
  exact ((hasSum_ite_eq j (w j * ⟪x, v j⟫_ℝ)).unique hsum).symm

/-- Action of `orthonormalDiagOp` on `v_j`: `orthonormalDiagOp hv w hw (v_j) = w_j • v_j`. -/
theorem orthonormalDiagOp_apply_orthonormal {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) (j : ι) :
    orthonormalDiagOp hv w hw (v j) = w j • v j := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then w j • v j else 0)
      (orthonormalDiagOp hv w hw (v j)) := by
    refine (hasSum_orthonormalDiagOp hv w hw (v j)).congr_fun fun k ↦ ?_
    rcases eq_or_ne k j with rfl | hkj
    · simp [hv.norm_eq_one k]
    · simp [hkj, hv.inner_eq_zero (Ne.symm hkj)]
  exact hsum.unique (hasSum_ite_eq j (w j • v j))

/-- Vectors orthogonal to `span ℝ (range v)` lie in the kernel of `orthonormalDiagOp`. -/
theorem orthonormalDiagOp_apply_mem_orthogonal {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) {x : X}
    (hx : x ∈ (Submodule.span ℝ (Set.range v))ᗮ) :
    orthonormalDiagOp hv w hw x = 0 := by
  rw [Submodule.mem_orthogonal'] at hx
  have hzero : HasSum (fun _ : ι ↦ (0 : X)) (orthonormalDiagOp hv w hw x) :=
    (hasSum_orthonormalDiagOp hv w hw x).congr_fun fun j ↦ by
      have hvx : ⟪x, v j⟫_ℝ = 0 := hx (v j) (Submodule.subset_span ⟨j, rfl⟩)
      rw [hvx, mul_zero, zero_smul]
  exact hzero.unique hasSum_zero

/-- Operator norm bound for `orthonormalDiagOp`: if `0 ≤ C` and `∀ j, |w j| ≤ C`, then
`‖orthonormalDiagOp hv w hw‖ ≤ C`. -/
theorem norm_orthonormalDiagOp_le {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) {C : ℝ} (hC : 0 ≤ C) (hwC : ∀ j, |w j| ≤ C) :
    ‖orthonormalDiagOp hv w hw‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  let K := (Submodule.span ℝ (Set.range v)).topologicalClosure
  let d : lp (fun _ : ι ↦ ℝ) ∞ :=
    ⟨w, memℓp_infty (let ⟨M, hM⟩ := hw; ⟨M, by rintro _ ⟨j, rfl⟩; exact hM ⟨j, rfl⟩⟩)⟩
  have hnorm_d : ‖d‖ ≤ C := lp.norm_le_of_forall_le hC fun j ↦ by simpa [d] using hwC j
  have hx_eq : ‖orthonormalDiagOp hv w hw x‖ =
      ‖lp.diagonalCLM d ((orthonormalHilbertBasis hv).repr (K.orthogonalProjectionOnto x))‖ := by
    dsimp only [orthonormalDiagOp, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
    rw [Submodule.subtypeL_apply, Submodule.norm_coe,
      (orthonormalHilbertBasis hv).repr.symm.norm_map]
  calc
    ‖orthonormalDiagOp hv w hw x‖ =
        ‖lp.diagonalCLM d ((orthonormalHilbertBasis hv).repr (K.orthogonalProjectionOnto x))‖ :=
      hx_eq
    _ ≤ ‖lp.diagonalCLM d‖ * ‖(orthonormalHilbertBasis hv).repr (K.orthogonalProjectionOnto x)‖ :=
      (lp.diagonalCLM d).le_opNorm _
    _ = ‖d‖ * ‖K.starProjection x‖ := by
      rw [lp.norm_diagonalCLM, (orthonormalHilbertBasis hv).repr.norm_map,
        ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
    _ ≤ C * ‖x‖ := mul_le_mul hnorm_d (K.norm_starProjection_apply_le x) (norm_nonneg _) hC

/-- `orthonormalDiagOp hv w hw` is self-adjoint. -/
@[simp]
theorem orthonormalDiagOp_adjoint {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) :
    (orthonormalDiagOp hv w hw).adjoint = orthonormalDiagOp hv w hw := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h1 : HasSum (fun j ↦ w j * ⟪x, v j⟫_ℝ * ⟪v j, y⟫_ℝ) ⟪orthonormalDiagOp hv w hw x, y⟫_ℝ := by
    rw [real_inner_comm]
    refine ((innerSL ℝ y).hasSum (hasSum_orthonormalDiagOp hv w hw x)).congr_fun fun j ↦ ?_
    dsimp only [innerSL_apply_apply]
    rw [real_inner_smul_right, real_inner_comm y (v j)]
  have h2 : HasSum (fun j ↦ w j * ⟪x, v j⟫_ℝ * ⟪v j, y⟫_ℝ) ⟪x, orthonormalDiagOp hv w hw y⟫_ℝ := by
    refine ((innerSL ℝ x).hasSum (hasSum_orthonormalDiagOp hv w hw y)).congr_fun fun j ↦ ?_
    dsimp only [innerSL_apply_apply]
    rw [real_inner_smul_right, real_inner_comm y (v j)]
    ring
  exact h1.unique h2

/-- Extensionality by pointwise equality of weights for `orthonormalDiagOp`. -/
theorem orthonormalDiagOp_congr {v : ι → X} (hv : Orthonormal ℝ v) {w₁ w₂ : ι → ℝ}
    (hw₁ : BddAbove (Set.range fun j ↦ |w₁ j|)) (hw₂ : BddAbove (Set.range fun j ↦ |w₂ j|))
    (heq : ∀ j, w₁ j = w₂ j) :
    orthonormalDiagOp hv w₁ hw₁ = orthonormalDiagOp hv w₂ hw₂ := by
  ext x
  exact (hasSum_orthonormalDiagOp hv w₁ hw₁ x).unique
    ((hasSum_orthonormalDiagOp hv w₂ hw₂ x).congr_fun fun j ↦ by rw [heq j])

end PartialOrthonormal

section DiagMapBasic

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Diagonal map acting componentwise along a partial orthonormal family `v : ι → X`:
`x ↦ ∑' j, g_j ⟪x, v_j⟫_ℝ • v_j`. -/
@[expose]
noncomputable def orthonormalDiagMap (v : ι → X) (g : ι → ℝ → ℝ) (x : X) : X :=
  ∑' j, g j ⟪x, v j⟫_ℝ • v j

/-- Definitional unfolding of `orthonormalDiagMap`. -/
theorem orthonormalDiagMap_def (v : ι → X) (g : ι → ℝ → ℝ) :
    orthonormalDiagMap v g = fun x ↦ ∑' j, g j ⟪x, v j⟫_ℝ • v j :=
  rfl

/-- Unconditional membership of `orthonormalDiagMap v g x` in
`(Submodule.span ℝ (Set.range v)).topologicalClosure`. -/
theorem orthonormalDiagMap_mem_closure_span (v : ι → X) (g : ι → ℝ → ℝ) (x : X) :
    orthonormalDiagMap v g x ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
  classical
  by_cases hs : Summable fun j ↦ g j ⟪x, v j⟫_ℝ • v j
  · refine mem_closure_of_tendsto hs.hasSum (Eventually.of_forall fun s ↦ ?_)
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · dsimp only [orthonormalDiagMap]
    rw [tsum_eq_zero_of_not_summable hs]
    exact Submodule.zero_mem _

end DiagMapBasic

section PartialOrthonormalDiag

variable {ι X : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Compatibility between `orthonormalDiagOp` and `orthonormalDiagMap`. -/
theorem orthonormalDiagOp_eq_orthonormalDiagMap {v : ι → X} (hv : Orthonormal ℝ v) (w : ι → ℝ)
    (hw : BddAbove (Set.range fun j ↦ |w j|)) (x : X) :
    orthonormalDiagOp hv w hw x = orthonormalDiagMap v (fun j s ↦ w j * s) x := by
  dsimp only [orthonormalDiagMap]
  exact (hasSum_orthonormalDiagOp hv w hw x).tsum_eq.symm

/-- A series `∑' j, c_j • v_j` along an orthonormal family `(v_j)` converges iff `∑' j, c_j ^ 2`
converges. -/
theorem summable_smul_orthonormal_iff {v : ι → X} (hv : Orthonormal ℝ v) (c : ι → ℝ) :
    Summable (fun j ↦ c j • v j) ↔ Summable (fun j ↦ c j ^ 2) := by
  simpa only [LinearIsometry.toSpanSingleton_apply, Real.norm_eq_abs, sq_abs] using
    hv.orthogonalFamily.summable_iff_norm_sq_summable c

/-- Whenever `∑' j, (g_j ⟪x, v_j⟫_ℝ) ^ 2` is summable, `HasSum (fun j ↦ g_j ⟪x, v_j⟫_ℝ • v_j)
(orthonormalDiagMap v g x)`. -/
theorem hasSum_orthonormalDiagMap {v : ι → X} (hv : Orthonormal ℝ v) {g : ι → ℝ → ℝ} {x : X}
    (hg : Summable fun j ↦ g j ⟪x, v j⟫_ℝ ^ 2) :
    HasSum (fun j ↦ g j ⟪x, v j⟫_ℝ • v j) (orthonormalDiagMap v g x) :=
  ((summable_smul_orthonormal_iff hv (fun j ↦ g j ⟪x, v j⟫_ℝ)).mpr hg).hasSum

/-- Every point orthogonal to `span ℝ (range v)` is orthogonal to `orthonormalDiagMap v g x`. -/
theorem inner_orthonormalDiagMap_eq_zero_of_mem_orthogonal (v : ι → X) (g : ι → ℝ → ℝ) (x : X)
    {z : X} (hz : z ∈ (Submodule.span ℝ (Set.range v))ᗮ) :
    ⟪orthonormalDiagMap v g x, z⟫_ℝ = 0 := by
  have horthK : (Submodule.span ℝ (Set.range v))ᗮ =
      (Submodule.span ℝ (Set.range v)).topologicalClosureᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure (Submodule.span ℝ (Set.range v)),
      Submodule.triorthogonal_eq_orthogonal]
  rw [horthK, Submodule.mem_orthogonal'] at hz
  rw [real_inner_comm]
  exact hz _ (orthonormalDiagMap_mem_closure_span v g x)

/-- Coordinate extraction `⟪orthonormalDiagMap v g x, v_j⟫_ℝ = g_j ⟪x, v_j⟫_ℝ` under square
summability. -/
theorem inner_orthonormalDiagMap {v : ι → X} (hv : Orthonormal ℝ v) {g : ι → ℝ → ℝ} {x : X}
    (hg : Summable fun j ↦ g j ⟪x, v j⟫_ℝ ^ 2) (j : ι) :
    ⟪orthonormalDiagMap v g x, v j⟫_ℝ = g j ⟪x, v j⟫_ℝ := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then g j ⟪x, v j⟫_ℝ else 0)
      ⟪v j, orthonormalDiagMap v g x⟫_ℝ := by
    refine ((innerSL ℝ (v j)).hasSum (hasSum_orthonormalDiagMap hv hg)).congr_fun fun k ↦ ?_
    dsimp only [innerSL_apply_apply]
    rw [real_inner_smul_right]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hv.norm_eq_one k]
    · simp [hkj, hv.inner_eq_zero (Ne.symm hkj)]
  rw [real_inner_comm]
  exact ((hasSum_ite_eq j (g j ⟪x, v j⟫_ℝ)).unique hsum).symm

omit [CompleteSpace X] in
/-- Uniform Lipschitz continuity of component maps `(g_j)` together with square-summability of
`(g_j 0)` guarantees square-summability of `(g_j ⟪x, v_j⟫_ℝ)` for every `x : X`. -/
theorem summable_orthonormalDiagMap_of_lipschitz {v : ι → X} (hv : Orthonormal ℝ v)
    {K : NNReal} {g : ι → ℝ → ℝ} (hLip : ∀ j, LipschitzWith K (g j))
    (hg0 : Summable fun j ↦ g j 0 ^ 2) (x : X) :
    Summable fun j ↦ g j ⟪x, v j⟫_ℝ ^ 2 := by
  have hx : Summable fun j ↦ ⟪v j, x⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv.inner_products_summable x
  have hbound : Summable fun j ↦ 2 * ((K : ℝ) ^ 2 * ⟪x, v j⟫_ℝ ^ 2) + 2 * g j 0 ^ 2 :=
    ((hx.congr fun j ↦ by rw [real_inner_comm]).mul_left ((K : ℝ) ^ 2)).mul_left 2 |>.add
      (hg0.mul_left 2)
  refine hbound.of_nonneg_of_le (fun j ↦ sq_nonneg _) fun j ↦ ?_
  have hdiff : |g j ⟪x, v j⟫_ℝ - g j 0| ≤ (K : ℝ) * |⟪x, v j⟫_ℝ| := by
    simpa only [Real.dist_eq, sub_zero] using (hLip j).dist_le_mul ⟪x, v j⟫_ℝ 0
  have h1 : |g j ⟪x, v j⟫_ℝ| ≤ (K : ℝ) * |⟪x, v j⟫_ℝ| + |g j 0| :=
    calc
      |g j ⟪x, v j⟫_ℝ| = |(g j ⟪x, v j⟫_ℝ - g j 0) + g j 0| := by ring_nf
      _ ≤ |g j ⟪x, v j⟫_ℝ - g j 0| + |g j 0| := abs_add_le _ _
      _ ≤ (K : ℝ) * |⟪x, v j⟫_ℝ| + |g j 0| := by gcongr
  calc
    g j ⟪x, v j⟫_ℝ ^ 2 = |g j ⟪x, v j⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ ((K : ℝ) * |⟪x, v j⟫_ℝ| + |g j 0|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ 2 * ((K : ℝ) * |⟪x, v j⟫_ℝ|) ^ 2 + 2 * |g j 0| ^ 2 := by
      nlinarith [sq_nonneg ((K : ℝ) * |⟪x, v j⟫_ℝ| - |g j 0|)]
    _ = 2 * ((K : ℝ) ^ 2 * ⟪x, v j⟫_ℝ ^ 2) + 2 * g j 0 ^ 2 := by rw [mul_pow, sq_abs, sq_abs]

/-- Pythagorean squared-norm expansion for differences of `orthonormalDiagMap`:
`‖orthonormalDiagMap v g x - orthonormalDiagMap v g y‖ ^ 2 =
∑' j, (g_j ⟪x, v_j⟫ - g_j ⟪y, v_j⟫) ^ 2`. -/
theorem hasSum_norm_sub_sq_orthonormalDiagMap {v : ι → X} (hv : Orthonormal ℝ v)
    {g : ι → ℝ → ℝ} {x y : X}
    (hx : Summable fun j ↦ g j ⟪x, v j⟫_ℝ ^ 2)
    (hy : Summable fun j ↦ g j ⟪y, v j⟫_ℝ ^ 2) :
    HasSum (fun j ↦ (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) ^ 2)
      (‖orthonormalDiagMap v g x - orthonormalDiagMap v g y‖ ^ 2) := by
  have hsub : HasSum (fun j ↦ (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) • v j)
      (orthonormalDiagMap v g x - orthonormalDiagMap v g y) := by
    refine ((hasSum_orthonormalDiagMap hv hx).sub (hasSum_orthonormalDiagMap hv hy)).congr_fun ?_
    intro j
    rw [sub_smul]
  have horth : Pairwise fun i j ↦
      ⟪(g i ⟪x, v i⟫_ℝ - g i ⟪y, v i⟫_ℝ) • v i,
        (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) • v j⟫_ℝ = 0 := fun i j hij ↦ by
    simp [real_inner_smul_left, real_inner_smul_right, hv.inner_eq_zero hij]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hsub).congr_fun fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, hv.norm_eq_one j, mul_one, sq_abs]

/-- If every coordinate map `g_j` is `K`-Lipschitz and `(g_j 0)` is square-summable, then
`orthonormalDiagMap v g` is `K`-Lipschitz on `X`. -/
theorem lipschitzWith_orthonormalDiagMap {v : ι → X} (hv : Orthonormal ℝ v)
    {K : NNReal} {g : ι → ℝ → ℝ} (hLip : ∀ j, LipschitzWith K (g j))
    (hg0 : Summable fun j ↦ g j 0 ^ 2) :
    LipschitzWith K (orthonormalDiagMap v g) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hx := summable_orthonormalDiagMap_of_lipschitz hv hLip hg0 x
  have hy := summable_orthonormalDiagMap_of_lipschitz hv hLip hg0 y
  have hpyth := hasSum_norm_sub_sq_orthonormalDiagMap hv hx hy
  have hterm : ∀ j, (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) ^ 2 ≤
      (K : ℝ) ^ 2 * ⟪x - y, v j⟫_ℝ ^ 2 := fun j ↦ by
    have hd : |g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ| ≤ (K : ℝ) * |⟪x - y, v j⟫_ℝ| := by
      have h0 := (hLip j).dist_le_mul ⟪x, v j⟫_ℝ ⟪y, v j⟫_ℝ
      simpa only [Real.dist_eq, inner_sub_left] using h0
    calc
      (g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ) ^ 2 = |g j ⟪x, v j⟫_ℝ - g j ⟪y, v j⟫_ℝ| ^ 2 :=
        (sq_abs _).symm
      _ ≤ ((K : ℝ) * |⟪x - y, v j⟫_ℝ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = (K : ℝ) ^ 2 * ⟪x - y, v j⟫_ℝ ^ 2 := by rw [mul_pow, sq_abs]
  have hbes : HasSum (fun j ↦ (K : ℝ) ^ 2 * ⟪x - y, v j⟫_ℝ ^ 2)
      ((K : ℝ) ^ 2 * ∑' j, ⟪x - y, v j⟫_ℝ ^ 2) :=
    ((hv.inner_products_summable (x - y)).congr fun j ↦ by
      simp only [Real.norm_eq_abs, sq_abs, real_inner_comm]).hasSum.mul_left _
  have hle_sum : ‖orthonormalDiagMap v g x - orthonormalDiagMap v g y‖ ^ 2 ≤
      (K : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
    calc
      ‖orthonormalDiagMap v g x - orthonormalDiagMap v g y‖ ^ 2 ≤
          (K : ℝ) ^ 2 * ∑' j, ⟪x - y, v j⟫_ℝ ^ 2 := hasSum_le hterm hpyth hbes
      _ ≤ (K : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hbes' := hv.tsum_inner_products_le (x - y)
        simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hbes'
  have hsq : ‖orthonormalDiagMap v g x - orthonormalDiagMap v g y‖ ^ 2 ≤
      ((K : ℝ) * ‖x - y‖) ^ 2 := by
    simpa only [mul_pow] using hle_sum
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))
    two_ne_zero).mp hsq

/-- Componentwise fixed-point equations for `xbar - orthonormalDiagMap v g xbar = z`: every right
singular coordinate satisfies `⟪xbar, v_j⟫_ℝ - g_j ⟪xbar, v_j⟫_ℝ = ⟪z, v_j⟫_ℝ`, and the
component in `(span ℝ (range v))ᗮ` of `xbar` coincides with that of `z`. -/
theorem eq_of_sub_orthonormalDiagMap_eq {v : ι → X} (hv : Orthonormal ℝ v) {g : ι → ℝ → ℝ}
    {xbar z : X} (hx : Summable fun j ↦ g j ⟪xbar, v j⟫_ℝ ^ 2)
    (heq : xbar - orthonormalDiagMap v g xbar = z) :
    (∀ j, ⟪xbar, v j⟫_ℝ - g j ⟪xbar, v j⟫_ℝ = ⟪z, v j⟫_ℝ) ∧
      (Submodule.span ℝ (Set.range v))ᗮ.starProjection xbar =
        (Submodule.span ℝ (Set.range v))ᗮ.starProjection z := by
  constructor
  · intro j
    rw [← heq, inner_sub_left, inner_orthonormalDiagMap hv hx j]
  · have hz0 :
        (Submodule.span ℝ (Set.range v))ᗮ.starProjection (orthonormalDiagMap v g xbar) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      have horth : (Submodule.span ℝ (Set.range v)).topologicalClosure ≤
          (Submodule.span ℝ (Set.range v))ᗮᗮ :=
        (Submodule.orthogonal_orthogonal_eq_closure (Submodule.span ℝ (Set.range v))).ge
      exact horth (orthonormalDiagMap_mem_closure_span v g xbar)
    rw [← heq, map_sub, hz0, sub_zero]

/-- For `z ∈ closure (span ℝ (range v))`, a solution `xbar - orthonormalDiagMap v g xbar = z`
lies in `closure (span ℝ (range v))` and expands unconditionally as
`HasSum (fun j ↦ ⟪xbar, v_j⟫_ℝ • v_j) xbar`. -/
theorem hasSum_of_sub_orthonormalDiagMap_eq_of_mem_closure_span {v : ι → X} (hv : Orthonormal ℝ v)
    {g : ι → ℝ → ℝ} {xbar z : X}
    (hz : z ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure)
    (heq : xbar - orthonormalDiagMap v g xbar = z) :
    HasSum (fun j ↦ ⟪xbar, v j⟫_ℝ • v j) xbar := by
  have hxbar : xbar = z + orthonormalDiagMap v g xbar := eq_add_of_sub_eq heq
  have hxmem : xbar ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    hxbar ▸ Submodule.add_mem _ hz (orthonormalDiagMap_mem_closure_span v g xbar)
  exact hasSum_inner_smul_of_mem_closure_span hv hxmem

end PartialOrthonormalDiag

end InnerProductSpace

/-! ### 3. Existence of a Countable SVD for Compact Operators -/

namespace IsCompactOperator

section CompactSVD

/-- Every compact linear operator `Atilde : X →L[ℝ] Y` from a real Hilbert space admits a
countable singular value decomposition `(s, u, v, σ)` indexed by `s : Set X` (`v = Subtype.val`),
whose singular values tend to `0` along `Filter.cofinite`. -/
theorem exists_isSVD {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {Atilde : X →L[ℝ] Y} (hcomp : IsCompactOperator Atilde) :
    ∃ (s : Set X), s.Countable ∧ ∃ (u : s → Y) (σ : s → ℝ),
      Atilde.IsSVD u ((↑) : s → X) σ ∧ Tendsto σ cofinite (𝓝 0) := by
  classical
  obtain ⟨s0, b, hb, hpair⟩ := hcomp.exists_hilbertBasis_pairwise_inner_eq_zero
  have hb_eq : ∀ k : s0, b k = (k : X) := fun k ↦ congrFun hb k
  let t : Set s0 := {i : s0 | Atilde (b i) ≠ 0}
  have ht_cnt : t.Countable := by
    have hcov : t = ⋃ n : ℕ, {i : s0 | 1 / ((n : ℝ) + 1) ≤ ‖Atilde (b i)‖} := by
      ext i
      simp only [t, Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq, ← norm_pos_iff]
      constructor
      · intro hi
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hi
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        exact lt_of_lt_of_le (by positivity) hn
    rw [hcov]
    refine Set.countable_iUnion fun n ↦
      (b.orthonormal.finite_setOf_le_norm_apply hcomp (by positivity)).countable
  let s : Set X := Subtype.val '' t
  have hs_cnt : s.Countable := ht_cnt.image Subtype.val
  let σ : s → ℝ := fun x ↦ ‖Atilde x.val‖
  let u : s → Y := fun x ↦ (σ x)⁻¹ • Atilde x.val
  have hσ_pos : ∀ x : s, 0 < σ x := by
    rintro ⟨x, i, hi, hix⟩
    change 0 < ‖Atilde x‖
    rw [← hix, ← hb_eq i]
    exact norm_pos_iff.mpr hi
  have hv_ortho : Orthonormal ℝ ((↑) : s → X) := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rcases x with ⟨x, i, _, hix⟩
      change ‖x‖ = 1
      rw [← hix, ← hb_eq i]
      exact b.orthonormal.norm_eq_one i
    · rcases x with ⟨x, i, _, hix⟩
      rcases y with ⟨y, j, _, hjy⟩
      have hij : i ≠ j := fun h ↦
        hxy (Subtype.ext (hix.symm.trans ((congrArg Subtype.val h).trans hjy)))
      change ⟪x, y⟫_ℝ = 0
      rw [← hix, ← hjy, ← hb_eq i, ← hb_eq j]
      exact b.orthonormal.inner_eq_zero hij
  have hu_ortho : Orthonormal ℝ u := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hσ_pos x),
        inv_mul_cancel₀ (hσ_pos x).ne']
    · rcases x with ⟨x, i, _, hix⟩
      rcases y with ⟨y, j, _, hjy⟩
      have hij : i ≠ j := fun h ↦
        hxy (Subtype.ext (hix.symm.trans ((congrArg Subtype.val h).trans hjy)))
      dsimp only [u]
      rw [real_inner_smul_left, real_inner_smul_right]
      suffices h0 : ⟪Atilde x, Atilde y⟫_ℝ = 0 by rw [h0, mul_zero, mul_zero]
      rw [← hix, ← hjy, ← hb_eq i, ← hb_eq j, hpair hij]
  let hequiv : t ≃ s :=
    Equiv.Set.image Subtype.val t Subtype.val_injective
  have hker : (Submodule.span ℝ (Set.range ((↑) : s → X)))ᗮ =
      LinearMap.ker (Atilde : X →ₗ[ℝ] Y) := by
    ext z
    rw [Submodule.mem_orthogonal', LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hz
      have hsum := Atilde.hasSum (b.hasSum_repr z)
      have hzero : HasSum (fun _ : s0 ↦ (0 : Y)) (Atilde z) := by
        refine hsum.congr_fun fun i ↦ ?_
        by_cases hi : i ∈ t
        · have hx : (b i : X) ∈ s := ⟨i, hi, (hb_eq i).symm⟩
          have hzx : ⟪(b i : X), z⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact hz (b i) (Submodule.subset_span ⟨⟨b i, hx⟩, rfl⟩)
          rw [map_smul, b.repr_apply_apply, hzx, zero_smul]
        · have hbi : Atilde (b i) = 0 := by simpa [t] using hi
          rw [map_smul, hbi, smul_zero]
      exact hzero.unique hasSum_zero
    · intro hz w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hc ↦ by rw [inner_add_right, ha, hc, add_zero])
        (fun r _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
      rintro _ ⟨⟨x, i, hi, hix⟩, rfl⟩
      change ⟪z, x⟫_ℝ = 0
      rw [← hix, ← hb_eq i, real_inner_comm]
      exact b.inner_eq_zero_of_apply_eq_zero hpair hz hi
  have hsum_all : ∀ z : X, HasSum (fun x : s ↦ (σ x * ⟪z, x.val⟫_ℝ) • u x) (Atilde z) := by
    intro z
    have h0 : HasSum (fun i : s0 ↦ ⟪b i, z⟫_ℝ • Atilde (b i)) (Atilde z) := by
      simpa only [map_smul, b.repr_apply_apply] using Atilde.hasSum (b.hasSum_repr z)
    have hsupp : Function.support (fun i : s0 ↦ ⟪b i, z⟫_ℝ • Atilde (b i)) ⊆ t := fun i hi ↦ by
      change Atilde (b i) ≠ 0
      intro hzero
      exact hi (by simp [hzero])
    have ht_sum : HasSum (fun i : t ↦ ⟪b i.val, z⟫_ℝ • Atilde (b i.val)) (Atilde z) := by
      simpa only [Function.comp_def] using (hasSum_subtype_iff_of_support_subset hsupp).mpr h0
    have hs_sum : HasSum (fun x : s ↦ ⟪b (hequiv.symm x : s0), z⟫_ℝ •
        Atilde (b (hequiv.symm x : s0))) (Atilde z) :=
      (hequiv.symm.hasSum_iff (f := fun i : t ↦ ⟪b i.val, z⟫_ℝ • Atilde (b i.val))).mpr ht_sum
    refine hs_sum.congr_fun fun x ↦ ?_
    rcases x with ⟨x, i, hi, hix⟩
    have hx_val : b i = x := (hb_eq i).trans hix
    have hx_symm : (hequiv.symm ⟨x, i, hi, hix⟩ : s0) = i := by
      apply Subtype.ext
      have hval : ((hequiv (hequiv.symm ⟨x, i, hi, hix⟩) : s) : X) = x :=
        congrArg Subtype.val (hequiv.apply_symm_apply ⟨x, i, hi, hix⟩)
      change ((hequiv.symm ⟨x, i, hi, hix⟩ : s0) : X) = x at hval
      exact hval.trans hix.symm
    dsimp only [σ, u]
    rw [hx_symm, hx_val, real_inner_comm z x, smul_smul, mul_right_comm,
      mul_inv_cancel₀ (hσ_pos ⟨x, i, hi, hix⟩).ne', one_mul]
  have htend : Tendsto σ cofinite (𝓝 0) := by
    have hcomp_t : Tendsto (fun i : s0 ↦ ‖Atilde (b i)‖) cofinite (𝓝 0) :=
      b.orthonormal.tendsto_norm_apply_cofinite hcomp
    have hfac : (fun x : s ↦ σ x) =
        (fun i : s0 ↦ ‖Atilde (b i)‖) ∘ (fun x : s ↦ (hequiv.symm x : s0)) := by
      ext x
      have hx_eq : ((hequiv (hequiv.symm x) : s) : X) = x.val :=
        congrArg (fun p : s ↦ (p : X)) (hequiv.apply_symm_apply x)
      change ((hequiv.symm x : s0) : X) = x.val at hx_eq
      have hx_b : b (hequiv.symm x : s0) = x.val := (hb_eq _).trans hx_eq
      change σ x = ‖Atilde (b (hequiv.symm x : s0))‖
      rw [hx_b]
    change Tendsto (fun x : s ↦ σ x) cofinite (𝓝 0)
    rw [hfac]
    exact hcomp_t.comp ((Subtype.coe_injective.comp hequiv.symm.injective).tendsto_cofinite)
  exact ⟨s, hs_cnt, u, σ, ⟨hu_ortho, hv_ortho, hσ_pos, hker, hsum_all⟩, htend⟩

end CompactSVD

end IsCompactOperator

namespace ContinuousLinearMap

/-! ### 4. Concrete Nontrivial SVD Witnesses -/

section Witnesses

/-- Compact diagonal operator `x ↦ (n ↦ (n + 1)⁻¹ * x n)` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
@[expose]
noncomputable def harmonicSvdOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hn⟩⟩

/-- Coordinate evaluation of `harmonicSvdOp`. -/
@[simp, grind =]
theorem harmonicSvdOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicSvdOp x n = ((n : ℝ) + 1)⁻¹ * x n :=
  lp.diagonalCLM_apply _ x n

/-- The canonical Hilbert basis of `lp (fun _ : ℕ ↦ ℝ) 2` gives an SVD of `harmonicSvdOp` with
strictly positive singular values `σ_n = (n + 1)⁻¹ ∈ (0, 1]`. -/
theorem isSVD_harmonicSvdOp :
    harmonicSvdOp.IsSVD HilbertBasis.stdL2Basis HilbertBasis.stdL2Basis
      (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  refine ⟨HilbertBasis.stdL2Basis.orthonormal, HilbertBasis.stdL2Basis.orthonormal,
    fun n ↦ by positivity, ?_, ?_⟩
  · have hker : LinearMap.ker (harmonicSvdOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 2) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      ext n
      have hn : harmonicSvdOp x n = harmonicSvdOp y n :=
        congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hxy
      simp only [harmonicSvdOp_apply] at hn
      exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hn
    rw [hker, Submodule.topologicalClosure_eq_top_iff.mp HilbertBasis.stdL2Basis.dense_span]
  · intro x
    refine (HilbertBasis.stdL2Basis.hasSum_repr (harmonicSvdOp x)).congr_fun fun n ↦ ?_
    have hxn : ⟪x, HilbertBasis.stdL2Basis n⟫_ℝ = x n := by
      rw [real_inner_comm, ← HilbertBasis.repr_apply_apply, HilbertBasis.stdL2Basis_repr_apply]
    rw [HilbertBasis.stdL2Basis_repr_apply, harmonicSvdOp_apply, hxn]

/-- `harmonicSvdOp` is compact on `lp (fun _ : ℕ ↦ ℝ) 2` and has operator norm `1`. -/
theorem isCompactOperator_harmonicSvdOp_and_norm :
    IsCompactOperator harmonicSvdOp ∧ ‖harmonicSvdOp‖ = 1 := by
  let w : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ hn⟩⟩
  have hw : ∀ n : ℕ, w n = ((n : ℝ) + 1)⁻¹ := fun _ ↦ rfl
  have hdiag : harmonicSvdOp = lp.diagonalCLM w := rfl
  have htend : Tendsto (fun n : ℕ ↦ ‖w n‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine hdiv.congr fun n ↦ ?_
    rw [hw n, one_div, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcomp : IsCompactOperator harmonicSvdOp :=
    hdiag ▸ lp.isCompactOperator_diagonalCLM (p := 2) w htend
  have hnorm : ‖harmonicSvdOp‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [hdiag, lp.norm_diagonalCLM]
      exact lp.norm_le_of_forall_le zero_le_one fun n ↦ by
        rw [hw n, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact inv_le_one_of_one_le₀ hn
    · have h0 := isSVD_harmonicSvdOp.singularValue_le_opNorm 0
      simpa using h0
  exact ⟨hcomp, hnorm⟩

/-- Concrete rank-one finite-rank operator `(x₀, x₁) ↦ (1 / 2 * x₀, 0)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def fstProjHalf : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • ((innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℝ 0))

/-- Finite-rank SVD witness on `EuclideanSpace ℝ (Fin 2)` indexed by `Fin 1`, with nontrivial
one-dimensional kernel spanned by `EuclideanSpace.basisFun (Fin 2) ℝ 1`. -/
theorem isSVD_fstProjHalf :
    let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
    fstProjHalf.IsSVD (fun _ : Fin 1 ↦ e0) (fun _ : Fin 1 ↦ e0) (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∧
      e1 ∈ LinearMap.ker (fstProjHalf : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)) ∧
      e1 ≠ 0 := by
  intro e0 e1
  have he_ortho := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have he0_one : ‖e0‖ = 1 := he_ortho.norm_eq_one 0
  have he01 : ⟪e0, e1⟫_ℝ = 0 := he_ortho.inner_eq_zero (by decide)
  have hfst : ∀ x : EuclideanSpace ℝ (Fin 2), fstProjHalf x = ((1 / 2 : ℝ) * ⟪x, e0⟫_ℝ) • e0 := by
    intro x
    rw [fstProjHalf, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    change (1 / 2 : ℝ) • ⟪e0, x⟫_ℝ • e0 = _
    rw [real_inner_comm e0 x, smul_smul]
  refine ⟨⟨?_, ?_, fun _ ↦ by positivity, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun _ ↦ he0_one, fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
  · refine ⟨fun _ ↦ he0_one, fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
  · ext x
    rw [Submodule.mem_orthogonal', LinearMap.mem_ker, coe_coe, hfst]
    constructor
    · intro hx
      have hx0 : ⟪x, e0⟫_ℝ = 0 := hx e0 (Submodule.subset_span ⟨0, rfl⟩)
      rw [hx0, mul_zero, zero_smul]
    · intro hx w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hc ↦ by rw [inner_add_right, ha, hc, add_zero])
        (fun r _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
      rintro _ ⟨_, rfl⟩
      have hnorm : ‖((1 / 2 : ℝ) * ⟪x, e0⟫_ℝ) • e0‖ = 0 := by rw [hx, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, he0_one, mul_one, abs_eq_zero, mul_eq_zero,
        or_iff_right (by norm_num)] at hnorm
      exact hnorm
  · intro x
    rw [hfst x]
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using
      hasSum_fintype (fun _ : Fin 1 ↦ ((1 / 2 : ℝ) * ⟪x, e0⟫_ℝ) • e0)
  · rw [LinearMap.mem_ker, coe_coe, hfst, real_inner_comm, he01, mul_zero, zero_smul]
  · intro hzero
    have hnorm : ‖e1‖ = 1 := he_ortho.norm_eq_one 1
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm

/-- Sharpness witness: the identity operator on `lp (fun _ : ℕ ↦ ℝ) 2` admits an SVD with
constant singular values `σ_n = 1`, showing that `IsSVD` strictly encompasses non-compact
operators whose singular values do not decay to `0`. -/
theorem not_isCompactOperator_of_isSVD_id :
    (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).IsSVD
        HilbertBasis.stdL2Basis HilbertBasis.stdL2Basis (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  refine ⟨⟨HilbertBasis.stdL2Basis.orthonormal, HilbertBasis.stdL2Basis.orthonormal,
    fun _ ↦ one_pos, ?_, ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.coe_id, LinearMap.ker_id,
      Submodule.topologicalClosure_eq_top_iff.mp HilbertBasis.stdL2Basis.dense_span]
  · intro x
    refine (HilbertBasis.stdL2Basis.hasSum_repr x).congr_fun fun n ↦ ?_
    have hxn : ⟪x, HilbertBasis.stdL2Basis n⟫_ℝ = x n := by
      rw [real_inner_comm, ← HilbertBasis.repr_apply_apply, HilbertBasis.stdL2Basis_repr_apply]
    rw [HilbertBasis.stdL2Basis_repr_apply, hxn, one_mul]
  · intro hcomp
    have hfin : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      isCompactOperator_id_iff_finiteDimensional.mp hcomp
    have hcard : Cardinal.mk ℕ ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.stdL2Basis.orthonormal.linearIndependent.cardinal_le_rank
    exact (Cardinal.mk_nat ▸ hcard).not_gt (Module.rank_lt_aleph0_iff.mpr hfin)

end Witnesses

end ContinuousLinearMap
