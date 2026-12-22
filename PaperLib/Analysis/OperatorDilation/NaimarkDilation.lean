/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.OperatorKernel
public import PaperLib.Analysis.OperatorDilation.OperatorMeasure

import PaperLib.Analysis.OperatorDilation.MonotoneLimit

/-!
# Naimark's Dilation Theorem and Uniqueness of Minimal Dilations

This module proves Naimark's dilation theorem for positive operator-valued measures (POVMs) on
an arbitrary measurable space `X` acting on a complex Hilbert space `H`:

1. **Minimal dilation space and canonical embedding (`OperatorDilation.PosOpValMeasure`)**:
   - `PosOpValMeasure.NaimarkSpace`: minimal dilation Hilbert space realized as the
     operator-valued reproducing kernel Hilbert space `KernelRKHS Q.posSemidef_interKernel` of the
     intersection kernel `K(A, B) = Q(A ∩ B)`.
   - `PosOpValMeasure.naimarkIsometry`: canonical isometric embedding `H →ₗᵢ[ℂ] Q.NaimarkSpace`
     evaluating `kernelFactor` at `Set.univ`, with `V† ∘L V = 1`.
   - `PosOpValMeasure.naimarkPVM`: canonical projection-valued measure on `Q.NaimarkSpace`
     obtained via the non-commutative Radon–Nikodym theorem applied to the sliced intersection
     kernel `K_A(B₁, B₂) = Q(B₁ ∩ A ∩ B₂)`.
2. **Existence, minimality, and unitary uniqueness**:
   - `PosOpValMeasure.naimark_dilation` and `PosOpValMeasure.exists_naimark_dilation`:
     `V† ∘L P(A) ∘L V = Q(A)` for every measurable set `A : Set X`.
   - `PosOpValMeasure.naimark_minimal`: density of the cyclic span
     `span ℂ {P(A) (V h) | A measurable, h ∈ H}` in `Q.NaimarkSpace`.
   - `PosOpValMeasure.existsUnique_unitary_of_minimal_dilation`: uniqueness of minimal Naimark
     dilations up to a unique unitary intertwiner.
3. **Non-vacuity witness (`PosOpValMeasure.exists_naimark_dilation_witness`)**:
   - Explicit minimal Naimark dilation of the noisy binary coin-flip POVM on
     `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `OperatorDilation.PosOpValMeasure.NaimarkSpace`,
  `OperatorDilation.PosOpValMeasure.naimarkIsometry`,
  `OperatorDilation.PosOpValMeasure.naimarkIsometry_def`,
  `OperatorDilation.PosOpValMeasure.naimarkIsometry_apply`,
  `OperatorDilation.PosOpValMeasure.naimarkIsometry_adjoint_comp_naimarkIsometry`.
* `OperatorDilation.PosOpValMeasure.naimarkPVM`,
  `OperatorDilation.PosOpValMeasure.naimarkPVM_proj_kernelFactor`,
  `OperatorDilation.PosOpValMeasure.naimarkPVM_proj_naimarkIsometry`.
* `OperatorDilation.PosOpValMeasure.naimark_dilation`,
  `OperatorDilation.PosOpValMeasure.naimark_minimal`,
  `OperatorDilation.PosOpValMeasure.exists_naimark_dilation`,
  `OperatorDilation.PosOpValMeasure.existsUnique_unitary_of_minimal_dilation`,
  `OperatorDilation.PosOpValMeasure.exists_naimark_dilation_witness`.

## References

* Palle E. T. Jorgensen, James Tian, *From Classical to Quantum: Polymorphisms in
  Non-Commutative Probability*, arXiv:2407.11846 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Function Topology
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder ComplexConjugate

namespace OperatorDilation

namespace PosOpValMeasure

section NaimarkDilation

universe u v

variable {X : Type u} [MeasurableSpace X]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The minimal dilation Hilbert space associated with a POVM `Q`, realized as the operator-valued
reproducing kernel Hilbert space of `Q.interKernel`. -/
abbrev NaimarkSpace (Q : PosOpValMeasure X H) : Type (max u v) :=
  KernelRKHS Q.posSemidef_interKernel

/-- The canonical isometric embedding `V : H →ₗᵢ[ℂ] Q.NaimarkSpace` sending `h` to the
reproducing kernel vector at `Set.univ`. -/
@[expose] noncomputable def naimarkIsometry (Q : PosOpValMeasure X H) :
    H →ₗᵢ[ℂ] Q.NaimarkSpace where
  toLinearMap :=
    (kernelFactor Q.posSemidef_interKernel ⟨Set.univ, MeasurableSet.univ⟩).toLinearMap
  norm_map' h := by
    dsimp only [ContinuousLinearMap.coe_coe]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hin :
        ⟪kernelFactor Q.posSemidef_interKernel ⟨Set.univ, MeasurableSet.univ⟩ h,
          kernelFactor Q.posSemidef_interKernel ⟨Set.univ, MeasurableSet.univ⟩ h⟫_ℂ =
          ⟪h, h⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        kernelFactor_adjoint_comp, Q.interKernel_apply]
      simp
    have hre := congrArg RCLike.re hin
    simpa only [norm_sq_eq_re_inner (𝕜 := ℂ)] using hre

/-- Definitional characterization of `PosOpValMeasure.naimarkIsometry`. -/
theorem naimarkIsometry_def (Q : PosOpValMeasure X H) (h : H) :
    Q.naimarkIsometry h =
      kernelFactor Q.posSemidef_interKernel ⟨Set.univ, MeasurableSet.univ⟩ h :=
  rfl

/-- Evaluation of `Q.naimarkIsometry` on a vector `h : H`. -/
@[simp, grind =]
theorem naimarkIsometry_apply (Q : PosOpValMeasure X H) (h : H) :
    Q.naimarkIsometry h =
      kernelFactor Q.posSemidef_interKernel ⟨Set.univ, MeasurableSet.univ⟩ h :=
  rfl

/-- Isometry adjoint relation `V† ∘L V = 1` for `Q.naimarkIsometry`. -/
theorem naimarkIsometry_adjoint_comp_naimarkIsometry (Q : PosOpValMeasure X H) :
    Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
        Q.naimarkIsometry.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ H := by
  ext h
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, Q.naimarkIsometry_apply, Q.naimarkIsometry_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
    kernelFactor_adjoint_comp, Q.interKernel_apply]
  simp

private def naimarkSliceKernel (Q : PosOpValMeasure X H) (A : Set X) (hA : MeasurableSet A) :
    Matrix {B : Set X // MeasurableSet B} {B : Set X // MeasurableSet B} (H →L[ℂ] H) :=
  Matrix.of fun B₁ B₂ ↦ Q.op (B₁.val ∩ A ∩ B₂.val) ((B₁.property.inter hA).inter B₂.property)

private lemma posSemidef_naimarkSliceKernel (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) :
    (Q.naimarkSliceKernel A hA).PosSemidef := by
  rw [posSemidef_iff_forall_fin]
  intro n B h
  let B' : Fin n → {S : Set X // MeasurableSet S} :=
    fun i ↦ ⟨(B i).val ∩ A, (B i).property.inter hA⟩
  have hquad := (posSemidef_iff_forall_fin Q.interKernel).mp Q.posSemidef_interKernel n B' h
  refine hquad.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [B', interKernel_apply, naimarkSliceKernel, Matrix.of_apply]
  rw [Q.op_congr (by dsimp only [B']; ext x; simp only [Set.mem_inter_iff]; tauto)
    ((B' i).property.inter (B' j).property) (((B i).property.inter hA).inter (B j).property)]

private lemma posSemidef_interKernel_sub_naimarkSliceKernel (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) :
    (Q.interKernel - Q.naimarkSliceKernel A hA).PosSemidef := by
  rw [posSemidef_iff_forall_fin]
  intro n B h
  let B' : Fin n → {S : Set X // MeasurableSet S} :=
    fun i ↦ ⟨(B i).val \ A, (B i).property.diff hA⟩
  have hquad := (posSemidef_iff_forall_fin Q.interKernel).mp Q.posSemidef_interKernel n B' h
  refine hquad.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [B', Matrix.sub_apply, interKernel_apply, naimarkSliceKernel, Matrix.of_apply]
  have hsub : (B i).val ∩ A ∩ (B j).val ⊆ (B i).val ∩ (B j).val := fun x hx ↦ ⟨hx.1.1, hx.2⟩
  rw [← Q.op_sdiff hsub (((B i).property.inter hA).inter (B j).property)
    ((B i).property.inter (B j).property)]
  have hset :
      ((B i).val \ A) ∩ ((B j).val \ A) =
        ((B i).val ∩ (B j).val) \ ((B i).val ∩ A ∩ (B j).val) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [Q.op_congr hset ((B' i).property.inter (B' j).property)
    (((B i).property.inter (B j).property).diff (((B i).property.inter hA).inter (B j).property))]

private noncomputable def naimarkProjOp (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) :
    Q.NaimarkSpace →L[ℂ] Q.NaimarkSpace :=
  (existsUnique_radonNikodym_of_posSemidef Q.posSemidef_interKernel
    (Q.posSemidef_naimarkSliceKernel A hA)
    (Q.posSemidef_interKernel_sub_naimarkSliceKernel A hA)).choose

private lemma naimarkProjOp_spec (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) :
    0 ≤ naimarkProjOp Q A hA ∧ naimarkProjOp Q A hA ≤ 1 ∧
      ∀ B₁ B₂,
        (kernelFactor Q.posSemidef_interKernel B₁).adjoint ∘L
          naimarkProjOp Q A hA ∘L kernelFactor Q.posSemidef_interKernel B₂ =
          Q.naimarkSliceKernel A hA B₁ B₂ :=
  (existsUnique_radonNikodym_of_posSemidef Q.posSemidef_interKernel
    (Q.posSemidef_naimarkSliceKernel A hA)
    (Q.posSemidef_interKernel_sub_naimarkSliceKernel A hA)).choose_spec.1

private lemma eq_of_inner_kernelFactor_eq (Q : PosOpValMeasure X H)
    {x y : Q.NaimarkSpace}
    (h : ∀ (B : {S : Set X // MeasurableSet S}) (g : H),
      ⟪kernelFactor Q.posSemidef_interKernel B g, x⟫_ℂ =
        ⟪kernelFactor Q.posSemidef_interKernel B g, y⟫_ℂ) :
    x = y := by
  rw [← sub_eq_zero]
  have horth : x - y ∈ (Submodule.span ℂ
      {kernelFactor Q.posSemidef_interKernel B g |
        (B : {S : Set X // MeasurableSet S}) (g : H)})ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction
      (p := fun z _ ↦ ⟪z, x - y⟫_ℂ = 0)
      ?_ (inner_zero_left _)
      (fun z₁ z₂ _ _ hz₁ hz₂ ↦ by rw [inner_add_left, hz₁, hz₂, add_zero])
      (fun c z₁ _ hz₁ ↦ by rw [inner_smul_left, hz₁, mul_zero]) hz
    rintro _ ⟨B, g, rfl⟩
    rw [inner_sub_right, h B g, sub_self]
  rw [← Submodule.orthogonal_closure, kernelFactor_dense Q.posSemidef_interKernel,
    Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
  exact horth

private lemma clm_eq_of_kernelFactor_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (Q : PosOpValMeasure X H)
    {T₁ T₂ : Q.NaimarkSpace →L[ℂ] K}
    (h : ∀ (B : {S : Set X // MeasurableSet S}) (g : H),
      T₁ (kernelFactor Q.posSemidef_interKernel B g) =
        T₂ (kernelFactor Q.posSemidef_interKernel B g)) :
    T₁ = T₂ := by
  ext x
  rw [← sub_eq_zero, ← _root_.sub_apply]
  have hker : (⊤ : Submodule ℂ Q.NaimarkSpace) ≤ (T₁ - T₂).ker := by
    rw [← kernelFactor_dense Q.posSemidef_interKernel]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (T₁ - T₂).isClosed_ker
    rintro _ ⟨B, g, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h B g))
  exact LinearMap.mem_ker.mp (hker trivial)

private lemma naimarkProjOp_kernelFactor (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) (B : {S : Set X // MeasurableSet S}) (h : H) :
    naimarkProjOp Q A hA (kernelFactor Q.posSemidef_interKernel B h) =
      kernelFactor Q.posSemidef_interKernel ⟨A ∩ B.val, hA.inter B.property⟩ h := by
  refine eq_of_inner_kernelFactor_eq Q fun B₁ g ↦ ?_
  have hspec := (naimarkProjOp_spec Q A hA).2.2 B₁ B
  have h1 := DFunLike.congr_fun hspec h
  simp only [ContinuousLinearMap.comp_apply, naimarkSliceKernel, Matrix.of_apply] at h1
  rw [← ContinuousLinearMap.adjoint_inner_right, h1,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
    kernelFactor_adjoint_comp, interKernel_apply]
  rw [Q.op_congr (Set.inter_assoc B₁.val A B.val)
    ((B₁.property.inter hA).inter B.property) (B₁.property.inter (hA.inter B.property))]

private lemma naimarkProjOp_congr (Q : PosOpValMeasure X H) {A₁ A₂ : Set X} (h : A₁ = A₂)
    (h₁ : MeasurableSet A₁) (h₂ : MeasurableSet A₂) :
    naimarkProjOp Q A₁ h₁ = naimarkProjOp Q A₂ h₂ := by
  subst h; rfl

private lemma naimarkProjOp_univ (Q : PosOpValMeasure X H) :
    naimarkProjOp Q Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ Q.NaimarkSpace := by
  refine clm_eq_of_kernelFactor_eq Q fun B h ↦ ?_
  rw [naimarkProjOp_kernelFactor, ContinuousLinearMap.id_apply]
  rw [show (⟨Set.univ ∩ B.val, MeasurableSet.univ.inter B.property⟩ :
    {S : Set X // MeasurableSet S}) = B from Subtype.ext (Set.univ_inter B.val)]

private lemma naimarkProjOp_inter (Q : PosOpValMeasure X H)
    (A₁ A₂ : Set X) (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    naimarkProjOp Q A₁ hA₁ * naimarkProjOp Q A₂ hA₂ =
      naimarkProjOp Q (A₁ ∩ A₂) (hA₁.inter hA₂) := by
  refine clm_eq_of_kernelFactor_eq Q fun B h ↦ ?_
  change naimarkProjOp Q A₁ hA₁ (naimarkProjOp Q A₂ hA₂
    (kernelFactor Q.posSemidef_interKernel B h)) = _
  rw [naimarkProjOp_kernelFactor, naimarkProjOp_kernelFactor, naimarkProjOp_kernelFactor]
  rw [show (⟨A₁ ∩ (A₂ ∩ B.val), hA₁.inter (hA₂.inter B.property)⟩ :
      {S : Set X // MeasurableSet S}) =
    ⟨(A₁ ∩ A₂) ∩ B.val, (hA₁.inter hA₂).inter B.property⟩ from
    Subtype.ext (Set.inter_assoc A₁ A₂ B.val).symm]

private lemma naimarkProjOp_empty (Q : PosOpValMeasure X H) :
    naimarkProjOp Q ∅ MeasurableSet.empty = 0 := by
  refine clm_eq_of_kernelFactor_eq Q fun B h ↦ ?_
  rw [naimarkProjOp_kernelFactor, _root_.zero_apply, ← norm_eq_zero]
  refine (sq_eq_zero_iff).mp ?_
  have hin :
      ⟪kernelFactor Q.posSemidef_interKernel ⟨∅ ∩ B.val, MeasurableSet.empty.inter B.property⟩ h,
        kernelFactor Q.posSemidef_interKernel ⟨∅ ∩ B.val, MeasurableSet.empty.inter B.property⟩ h⟫_ℂ
        = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      kernelFactor_adjoint_comp, interKernel_apply]
    have hempty : (∅ ∩ B.val) ∩ (∅ ∩ B.val) = ∅ := by simp
    rw [Q.op_congr hempty
        ((MeasurableSet.empty.inter B.property).inter (MeasurableSet.empty.inter B.property))
      MeasurableSet.empty, Q.op_empty, _root_.zero_apply, inner_zero_right]
  have hre := congrArg RCLike.re hin
  simpa only [norm_sq_eq_re_inner (𝕜 := ℂ), map_zero] using hre

private lemma isSelfAdjoint_naimarkProjOp (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) :
    IsSelfAdjoint (naimarkProjOp Q A hA) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (naimarkProjOp_spec Q A hA).1).isSelfAdjoint

private lemma isStarProjection_naimarkProjOp (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) :
    IsStarProjection (naimarkProjOp Q A hA) := by
  refine isStarProjection_iff'.2 ⟨?_, ?_⟩
  · rw [naimarkProjOp_inter]
    exact naimarkProjOp_congr Q (Set.inter_self A) (hA.inter hA) hA
  · exact (isSelfAdjoint_naimarkProjOp Q A hA).star_eq

private lemma partialSum_naimarkProjOp_isStarProjection (Q : PosOpValMeasure X H)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (n : ℕ) :
    IsStarProjection (∑ k ∈ Finset.range n, naimarkProjOp Q (f k) (hf k)) := by
  refine isStarProjection_iff'.2 ⟨?_, ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, add_mul, add_mul, ih]
      have hzero1 :
          (∑ k ∈ Finset.range n, naimarkProjOp Q (f k) (hf k)) *
            naimarkProjOp Q (f n) (hf n) = 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hlt : k < n := Finset.mem_range.mp hk
        rw [naimarkProjOp_inter,
          naimarkProjOp_congr Q (Disjoint.inter_eq (hdisj hlt.ne))
            ((hf k).inter (hf n)) MeasurableSet.empty,
          naimarkProjOp_empty]
      have hzero2 :
          naimarkProjOp Q (f n) (hf n) *
            (∑ k ∈ Finset.range n, naimarkProjOp Q (f k) (hf k)) = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hlt : k < n := Finset.mem_range.mp hk
        rw [naimarkProjOp_inter,
          naimarkProjOp_congr Q (Disjoint.inter_eq (hdisj hlt.ne'))
            ((hf n).inter (hf k)) MeasurableSet.empty,
          naimarkProjOp_empty]
      have hidem : naimarkProjOp Q (f n) (hf n) * naimarkProjOp Q (f n) (hf n) =
          naimarkProjOp Q (f n) (hf n) :=
        (isStarProjection_naimarkProjOp Q (f n) (hf n)).isIdempotentElem.eq
      rw [hzero1, hzero2, hidem, add_zero, zero_add]
  · rw [star_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (isSelfAdjoint_naimarkProjOp Q (f k) (hf k)).star_eq

private lemma hasSum_inner_naimarkProjOp_span (Q : PosOpValMeasure X H)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f))
    {u v : Q.NaimarkSpace}
    (hu : u ∈ Submodule.span ℂ {kernelFactor Q.posSemidef_interKernel B g |
      (B : {S : Set X // MeasurableSet S}) (g : H)})
    (hv : v ∈ Submodule.span ℂ {kernelFactor Q.posSemidef_interKernel B g |
      (B : {S : Set X // MeasurableSet S}) (g : H)}) :
    HasSum (fun n ↦ ⟪u, naimarkProjOp Q (f n) (hf n) v⟫_ℂ)
      ⟪u, naimarkProjOp Q (⋃ n, f n) (MeasurableSet.iUnion hf) v⟫_ℂ := by
  induction hu using Submodule.span_induction generalizing v with
  | mem _ hgen =>
    rcases hgen with ⟨A, ψ, rfl⟩
    induction hv using Submodule.span_induction with
    | mem _ hgen' =>
      rcases hgen' with ⟨B, η, rfl⟩
      let g : ℕ → Set X := fun n ↦ f n ∩ (A.val ∩ B.val)
      have hg : ∀ n, MeasurableSet (g n) := fun n ↦ (hf n).inter (A.property.inter B.property)
      have hg_disj : Pairwise (Disjoint on g) :=
        hdisj.mono fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left
      have hsum := Q.hasSum_inner_op_of_pairwise_disjoint hg hg_disj ψ η
      have heq_n : ∀ n,
          ⟪kernelFactor Q.posSemidef_interKernel A ψ,
            naimarkProjOp Q (f n) (hf n) (kernelFactor Q.posSemidef_interKernel B η)⟫_ℂ =
            ⟪ψ, Q.op (g n) (hg n) η⟫_ℂ := fun n ↦ by
        rw [naimarkProjOp_kernelFactor, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.comp_apply, kernelFactor_adjoint_comp, interKernel_apply]
        rw [Q.op_congr (Set.inter_left_comm A.val (f n) B.val)
          (A.property.inter ((hf n).inter B.property)) (hg n)]
      have hU_eq : (⋃ n, g n) = (⋃ n, f n) ∩ (A.val ∩ B.val) := (Set.iUnion_inter _ _).symm
      have heq_lim :
          ⟪kernelFactor Q.posSemidef_interKernel A ψ,
            naimarkProjOp Q (⋃ n, f n) (MeasurableSet.iUnion hf)
              (kernelFactor Q.posSemidef_interKernel B η)⟫_ℂ =
            ⟪ψ, Q.op (⋃ n, g n) (MeasurableSet.iUnion hg) η⟫_ℂ := by
        rw [naimarkProjOp_kernelFactor, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.comp_apply, kernelFactor_adjoint_comp, interKernel_apply]
        rw [Q.op_congr ((Set.inter_left_comm A.val (⋃ n, f n) B.val).trans hU_eq.symm)
          (A.property.inter ((MeasurableSet.iUnion hf).inter B.property))
          (MeasurableSet.iUnion hg)]
      rw [heq_lim]
      exact hsum.congr_fun heq_n
    | zero =>
      simp only [map_zero, inner_zero_right]
      exact hasSum_zero
    | add x y _ _ hx hy =>
      simp only [map_add, inner_add_right]
      exact hx.add hy
    | smul c x _ hx =>
      simp only [map_smul, inner_smul_right]
      exact hx.const_smul c
  | zero =>
    simp only [inner_zero_left]
    exact hasSum_zero
  | add x y _ _ hx hy =>
    simp only [inner_add_left]
    exact (hx hv).add (hy hv)
  | smul c x _ hx =>
    simp only [inner_smul_left]
    exact (hx hv).const_smul (star c)

private lemma tendsto_sum_inner_naimarkProjOp (Q : PosOpValMeasure X H)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f))
    (ξ : Q.NaimarkSpace) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ⟪ξ, naimarkProjOp Q (f n) (hf n) ξ⟫_ℂ)
      atTop (𝓝 ⟪ξ, naimarkProjOp Q (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ) := by
  let E := ⋃ n, f n
  have hE : MeasurableSet E := MeasurableSet.iUnion hf
  let P_E := naimarkProjOp Q E hE
  have hPE_norm : ‖P_E‖ ≤ 1 := (isStarProjection_naimarkProjOp Q E hE).norm_le
  let S : ℕ → Q.NaimarkSpace →L[ℂ] Q.NaimarkSpace :=
    fun N ↦ ∑ n ∈ Finset.range N, naimarkProjOp Q (f n) (hf n)
  have hS_norm : ∀ N, ‖S N‖ ≤ 1 := fun N ↦
    (partialSum_naimarkProjOp_isStarProjection Q hf hdisj N).norm_le
  have hsum_eq : ∀ N,
      (∑ n ∈ Finset.range N, ⟪ξ, naimarkProjOp Q (f n) (hf n) ξ⟫_ℂ) = ⟪ξ, S N ξ⟫_ℂ := fun N ↦ by
    simp only [S, _root_.sum_apply, inner_sum]
  simp_rw [hsum_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := ‖ξ‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (5 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hdense : Dense (Submodule.span ℂ {kernelFactor Q.posSemidef_interKernel B g |
      (B : {S : Set X // MeasurableSet S}) (g : H)} : Set Q.NaimarkSpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (kernelFactor_dense Q.posSemidef_interKernel)
  obtain ⟨u, hux, hu_mem⟩ := Metric.dense_iff.mp hdense ξ δ hδ
  rw [Metric.mem_ball, dist_eq_norm] at hux
  have hu_norm : ‖u‖ ≤ M := by
    calc ‖u‖ = ‖(u - ξ) + ξ‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - ξ‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ δ + ‖ξ‖ := by gcongr
      _ ≤ 1 + ‖ξ‖ := by gcongr; exact min_le_left _ _
      _ = M := add_comm 1 ‖ξ‖
  have hlim_u := (hasSum_inner_naimarkProjOp_span Q hf hdisj hu_mem hu_mem).tendsto_sum_nat
  have hlim_u' : Tendsto (fun N ↦ ⟪u, S N u⟫_ℂ) atTop (𝓝 ⟪u, P_E u⟫_ℂ) := by
    refine hlim_u.congr fun N ↦ ?_
    simp only [S, _root_.sum_apply, inner_sum]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim_u' (ε / 5) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : ⟪ξ, S N ξ⟫_ℂ - ⟪ξ, P_E ξ⟫_ℂ =
      ⟪ξ - u, S N ξ⟫_ℂ + ⟪u, S N (ξ - u)⟫_ℂ + (⟪u, S N u⟫_ℂ - ⟪u, P_E u⟫_ℂ) +
        ⟪u, P_E (u - ξ)⟫_ℂ + ⟪u - ξ, P_E ξ⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  have hb1 : ‖⟪ξ - u, S N ξ⟫_ℂ‖ ≤ δ * M := by
    calc ‖⟪ξ - u, S N ξ⟫_ℂ‖ ≤ ‖ξ - u‖ * ‖S N ξ‖ := norm_inner_le_norm _ _
      _ = ‖u - ξ‖ * ‖S N ξ‖ := by rw [norm_sub_rev]
      _ ≤ δ * (‖S N‖ * ‖ξ‖) := mul_le_mul hux.le ((S N).le_opNorm ξ) (norm_nonneg _) hδ.le
      _ ≤ δ * (1 * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hS_norm N) (by linarith) (norm_nonneg _) zero_le_one) hδ.le
      _ = δ * M := by rw [one_mul]
  have hb2 : ‖⟪u, S N (ξ - u)⟫_ℂ‖ ≤ δ * M := by
    calc ‖⟪u, S N (ξ - u)⟫_ℂ‖ ≤ ‖u‖ * ‖S N (ξ - u)‖ := norm_inner_le_norm _ _
      _ ≤ M * (‖S N‖ * ‖ξ - u‖) :=
          mul_le_mul hu_norm ((S N).le_opNorm _) (norm_nonneg _) hM.le
      _ ≤ M * (1 * δ) := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hS_norm N) hux.le (norm_nonneg _) zero_le_one) hM.le
      _ = δ * M := by ring
  have hb3 : ‖⟪u, S N u⟫_ℂ - ⟪u, P_E u⟫_ℂ‖ < ε / 5 := by
    simpa only [dist_eq_norm] using hN₀ N hN
  have hb4 : ‖⟪u, P_E (u - ξ)⟫_ℂ‖ ≤ δ * M := by
    calc ‖⟪u, P_E (u - ξ)⟫_ℂ‖ ≤ ‖u‖ * ‖P_E (u - ξ)‖ := norm_inner_le_norm _ _
      _ ≤ M * (‖P_E‖ * ‖u - ξ‖) :=
          mul_le_mul hu_norm (P_E.le_opNorm _) (norm_nonneg _) hM.le
      _ ≤ M * (1 * δ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hPE_norm hux.le (norm_nonneg _) zero_le_one) hM.le
      _ = δ * M := by ring
  have hb5 : ‖⟪u - ξ, P_E ξ⟫_ℂ‖ ≤ δ * M := by
    calc ‖⟪u - ξ, P_E ξ⟫_ℂ‖ ≤ ‖u - ξ‖ * ‖P_E ξ‖ := norm_inner_le_norm _ _
      _ ≤ δ * (‖P_E‖ * ‖ξ‖) := mul_le_mul hux.le (P_E.le_opNorm ξ) (norm_nonneg _) hδ.le
      _ ≤ δ * (1 * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hPE_norm (by linarith) (norm_nonneg _) zero_le_one) hδ.le
      _ = δ * M := by rw [one_mul]
  have hδM : δ * M ≤ ε / 5 := by
    calc δ * M ≤ (ε / (5 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = ε / 5 := by field_simp [hM.ne']
  rw [hsplit]
  calc ‖⟪ξ - u, S N ξ⟫_ℂ + ⟪u, S N (ξ - u)⟫_ℂ + (⟪u, S N u⟫_ℂ - ⟪u, P_E u⟫_ℂ) +
          ⟪u, P_E (u - ξ)⟫_ℂ + ⟪u - ξ, P_E ξ⟫_ℂ‖
      ≤ ‖⟪ξ - u, S N ξ⟫_ℂ + ⟪u, S N (ξ - u)⟫_ℂ + (⟪u, S N u⟫_ℂ - ⟪u, P_E u⟫_ℂ) +
          ⟪u, P_E (u - ξ)⟫_ℂ‖ + ‖⟪u - ξ, P_E ξ⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖⟪ξ - u, S N ξ⟫_ℂ + ⟪u, S N (ξ - u)⟫_ℂ + (⟪u, S N u⟫_ℂ - ⟪u, P_E u⟫_ℂ)‖ +
          ‖⟪u, P_E (u - ξ)⟫_ℂ‖ + ‖⟪u - ξ, P_E ξ⟫_ℂ‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖⟪ξ - u, S N ξ⟫_ℂ + ⟪u, S N (ξ - u)⟫_ℂ‖ + ‖⟪u, S N u⟫_ℂ - ⟪u, P_E u⟫_ℂ‖ +
          ‖⟪u, P_E (u - ξ)⟫_ℂ‖ + ‖⟪u - ξ, P_E ξ⟫_ℂ‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖⟪ξ - u, S N ξ⟫_ℂ‖ + ‖⟪u, S N (ξ - u)⟫_ℂ‖ + ‖⟪u, S N u⟫_ℂ - ⟪u, P_E u⟫_ℂ‖ +
          ‖⟪u, P_E (u - ξ)⟫_ℂ‖ + ‖⟪u - ξ, P_E ξ⟫_ℂ‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 5 + ε / 5 + ε / 5 + ε / 5 + ε / 5 := by linarith
    _ = ε := by ring

private lemma tsum_ofReal_re_inner_naimarkProjOp_iUnion (Q : PosOpValMeasure X H)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f))
    (ξ : Q.NaimarkSpace) :
    (∑' n : ℕ, ENNReal.ofReal (RCLike.re ⟪ξ, naimarkProjOp Q (f n) (hf n) ξ⟫_ℂ)) =
      ENNReal.ofReal (RCLike.re ⟪ξ, naimarkProjOp Q (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ) := by
  let a : ℕ → ℝ := fun n ↦ RCLike.re ⟪ξ, naimarkProjOp Q (f n) (hf n) ξ⟫_ℂ
  let L : ℝ := RCLike.re ⟪ξ, naimarkProjOp Q (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (naimarkProjOp_spec Q (f n) (hf n)).1).re_inner_nonneg_right ξ
  have htend : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n) atTop (𝓝 L) := by
    have h1 := (RCLike.reCLM.continuous.tendsto _).comp
      (tendsto_sum_inner_naimarkProjOp Q hf hdisj ξ)
    simpa only [Function.comp_def, map_sum, RCLike.reCLM_apply] using h1
  have hbdd : BddAbove (Set.range fun N ↦ ∑ n ∈ Finset.range N, a n) :=
    htend.bddAbove_range
  have hsum : Summable a := summable_of_sum_range_le ha0 fun N ↦ le_ciSup hbdd N
  have hasum : HasSum a L := (hsum.hasSum_iff_tendsto_nat).2 htend
  change (∑' n : ℕ, ENNReal.ofReal (a n)) = ENNReal.ofReal L
  rw [← hasum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg ha0 hsum]

private lemma naimarkPVM_diag_finite (Q : PosOpValMeasure X H) (ξ : Q.NaimarkSpace) :
    IsFiniteMeasure (Measure.ofMeasurable
      (fun A hA ↦ ENNReal.ofReal (RCLike.re ⟪ξ, naimarkProjOp Q A hA ξ⟫_ℂ))
      (by rw [naimarkProjOp_empty Q]; simp)
      (fun f hf hdisj ↦ (tsum_ofReal_re_inner_naimarkProjOp_iUnion Q hf hdisj ξ).symm)) := by
  refine ⟨?_⟩
  rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

private lemma naimarkPVM_inner_proj (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) (ξ : Q.NaimarkSpace) :
    (((Measure.ofMeasurable
      (fun A hA ↦ ENNReal.ofReal (RCLike.re ⟪ξ, naimarkProjOp Q A hA ξ⟫_ℂ))
      (by rw [naimarkProjOp_empty Q]; simp)
      (fun f hf hdisj ↦ (tsum_ofReal_re_inner_naimarkProjOp_iUnion Q hf hdisj ξ).symm)) A).toReal :
        ℂ) = ⟪ξ, naimarkProjOp Q A hA ξ⟫_ℂ := by
  have hpos : (naimarkProjOp Q A hA).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (naimarkProjOp_spec Q A hA).1
  rw [Measure.ofMeasurable_apply A hA, ENNReal.toReal_ofReal (hpos.re_inner_nonneg_right ξ)]
  have hc := ((ContinuousLinearMap.isPositive_iff_complex (naimarkProjOp Q A hA)).mp hpos ξ).1
  rw [← hpos.inner_left_eq_inner_right ξ ξ]
  exact hc

/-- The canonical projection-valued measure `Q.naimarkPVM : TauCeti.ProjValMeasure X Q.NaimarkSpace`
dilating `Q`. -/
noncomputable def naimarkPVM (Q : PosOpValMeasure X H) :
    TauCeti.ProjValMeasure X Q.NaimarkSpace where
  proj := naimarkProjOp Q
  diag ξ := Measure.ofMeasurable
    (fun A hA ↦ ENNReal.ofReal (RCLike.re ⟪ξ, naimarkProjOp Q A hA ξ⟫_ℂ))
    (by rw [naimarkProjOp_empty Q]; simp)
    (fun f hf hdisj ↦ (tsum_ofReal_re_inner_naimarkProjOp_iUnion Q hf hdisj ξ).symm)
  diag_finite := naimarkPVM_diag_finite Q
  inner_proj A hA ξ := (naimarkPVM_inner_proj Q A hA ξ).symm
  proj_univ := naimarkProjOp_univ Q
  proj_inter := naimarkProjOp_inter Q

private lemma naimarkPVM_proj_eq (Q : PosOpValMeasure X H) (A : Set X) (hA : MeasurableSet A) :
    Q.naimarkPVM.proj A hA = naimarkProjOp Q A hA :=
  rfl

/-- Action of `Q.naimarkPVM` on reproducing kernel vectors `kernelFactor`. -/
@[simp]
theorem naimarkPVM_proj_kernelFactor (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) (B : {S : Set X // MeasurableSet S}) (h : H) :
    Q.naimarkPVM.proj A hA (kernelFactor Q.posSemidef_interKernel B h) =
      kernelFactor Q.posSemidef_interKernel ⟨A ∩ B.val, hA.inter B.property⟩ h :=
  naimarkProjOp_kernelFactor Q A hA B h

/-- Action of `Q.naimarkPVM` on the image of `Q.naimarkIsometry`. -/
theorem naimarkPVM_proj_naimarkIsometry (Q : PosOpValMeasure X H)
    (A : Set X) (hA : MeasurableSet A) (h : H) :
    Q.naimarkPVM.proj A hA (Q.naimarkIsometry h) =
      kernelFactor Q.posSemidef_interKernel ⟨A, hA⟩ h := by
  rw [Q.naimarkIsometry_apply, Q.naimarkPVM_proj_kernelFactor]
  rw [show (⟨A ∩ Set.univ, hA.inter MeasurableSet.univ⟩ :
    {S : Set X // MeasurableSet S}) = ⟨A, hA⟩ from Subtype.ext (Set.inter_univ A)]

/-- **Naimark's dilation theorem.** Every POVM `Q` on `(X, MeasurableSpace X)` acting on a
complex Hilbert space `H` is the compression `V† P(·) V` of the projection-valued measure
`Q.naimarkPVM` along the isometric embedding `Q.naimarkIsometry : H →ₗᵢ[ℂ] Q.NaimarkSpace`. -/
theorem naimark_dilation (Q : PosOpValMeasure X H) (A : Set X) (hA : MeasurableSet A) :
    Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
        Q.naimarkPVM.proj A hA ∘L Q.naimarkIsometry.toContinuousLinearMap =
      Q.op A hA := by
  ext h
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    Q.naimarkIsometry_apply, Q.naimarkIsometry_apply, naimarkPVM_proj_eq]
  have hspec := (naimarkProjOp_spec Q A hA).2.2
    ⟨Set.univ, MeasurableSet.univ⟩ ⟨Set.univ, MeasurableSet.univ⟩
  have h1 := congrArg (fun T : H →L[ℂ] H ↦ ⟪g, T h⟫_ℂ) hspec
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    naimarkSliceKernel, Matrix.of_apply] at h1
  rw [h1, Q.op_congr (by simp)
    ((MeasurableSet.univ.inter hA).inter MeasurableSet.univ) hA]

/-- **Minimality of the canonical Naimark dilation.** The closed linear span of
`{Q.naimarkPVM.proj A hA (Q.naimarkIsometry h) | A measurable, h ∈ H}` is the entire
dilation space `Q.NaimarkSpace`. -/
theorem naimark_minimal (Q : PosOpValMeasure X H) :
    (Submodule.span ℂ {Q.naimarkPVM.proj A hA (Q.naimarkIsometry h) |
      (A : Set X) (hA : MeasurableSet A) (h : H)}).topologicalClosure = ⊤ := by
  have hset :
      {Q.naimarkPVM.proj A hA (Q.naimarkIsometry h) |
        (A : Set X) (hA : MeasurableSet A) (h : H)} =
      {kernelFactor Q.posSemidef_interKernel B h |
        (B : {S : Set X // MeasurableSet S}) (h : H)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Q.naimarkIsometry_apply, Q.naimarkPVM_proj_kernelFactor]
    constructor
    · rintro ⟨A, hA, h, rfl⟩
      exact ⟨⟨A ∩ Set.univ, hA.inter MeasurableSet.univ⟩, h, rfl⟩
    · rintro ⟨B, h, rfl⟩
      refine ⟨B.val, B.property, h, ?_⟩
      rw [show (⟨B.val ∩ Set.univ, B.property.inter MeasurableSet.univ⟩ :
        {S : Set X // MeasurableSet S}) = B from Subtype.ext (Set.inter_univ B.val)]
  rw [hset]
  exact kernelFactor_dense Q.posSemidef_interKernel

/-- **Existence of a minimal Naimark dilation.** Every POVM `Q` on `(X, MeasurableSpace X)` acting
on a complex Hilbert space `H` admits a Hilbert space `K`, an isometry `V : H →ₗᵢ[ℂ] K`, and a
projection-valued measure `P : TauCeti.ProjValMeasure X K` with `V† P(A) V = Q(A)` for all
measurable sets `A` and dense cyclic span `{P(A) V h}`. -/
theorem exists_naimark_dilation (Q : PosOpValMeasure X H) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : H →ₗᵢ[ℂ] K) (P : TauCeti.ProjValMeasure X K),
      (∀ (A : Set X) (hA : MeasurableSet A),
        V.toContinuousLinearMap.adjoint ∘L P.proj A hA ∘L V.toContinuousLinearMap =
          Q.op A hA) ∧
      (Submodule.span ℂ {P.proj A hA (V h) |
        (A : Set X) (hA : MeasurableSet A) (h : H)}).topologicalClosure = ⊤ :=
  ⟨Q.NaimarkSpace, inferInstance, inferInstance, inferInstance,
    Q.naimarkIsometry, Q.naimarkPVM, Q.naimark_dilation, Q.naimark_minimal⟩

/-- **Uniqueness of minimal Naimark dilations up to unitary equivalence.** If `(K, V, P)` is any
other minimal dilation of `Q` (`V† ∘L P(A) ∘L V = Q(A)` for all measurable `A` and dense cyclic
span), then there exists a unique linear isometric equivalence `U : Q.NaimarkSpace ≃ₗᵢ[ℂ] K` such
that `U ∘ V_Q = V` and `U ∘ P_Q(A) = P(A) ∘ U` for all measurable sets `A`. -/
theorem existsUnique_unitary_of_minimal_dilation {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : PosOpValMeasure X H) (V : H →ₗᵢ[ℂ] K) (P : TauCeti.ProjValMeasure X K)
    (hdil : ∀ (A : Set X) (hA : MeasurableSet A),
      V.toContinuousLinearMap.adjoint ∘L P.proj A hA ∘L V.toContinuousLinearMap = Q.op A hA)
    (hmin : (Submodule.span ℂ {P.proj A hA (V h) |
      (A : Set X) (hA : MeasurableSet A) (h : H)}).topologicalClosure = ⊤) :
    ∃! U : Q.NaimarkSpace ≃ₗᵢ[ℂ] K,
      (U.toLinearIsometry.toContinuousLinearMap ∘L
        Q.naimarkIsometry.toContinuousLinearMap = V.toContinuousLinearMap) ∧
      (∀ (A : Set X) (hA : MeasurableSet A),
        U.toLinearIsometry.toContinuousLinearMap ∘L Q.naimarkPVM.proj A hA =
          P.proj A hA ∘L U.toLinearIsometry.toContinuousLinearMap) := by
  let S := {B : Set X // MeasurableSet B}
  let e₁ : (S × H →₀ ℂ) →ₗ[ℂ] Q.NaimarkSpace :=
    Finsupp.linearCombination ℂ fun p : S × H ↦ kernelFactor Q.posSemidef_interKernel p.1 p.2
  let e₂ : (S × H →₀ ℂ) →ₗ[ℂ] K :=
    Finsupp.linearCombination ℂ fun p : S × H ↦ P.proj p.1.val p.1.property (V p.2)
  have hinner_gen : ∀ p q : S × H,
      ⟪P.proj p.1.val p.1.property (V p.2), P.proj q.1.val q.1.property (V q.2)⟫_ℂ =
        ⟪kernelFactor Q.posSemidef_interKernel p.1 p.2,
          kernelFactor Q.posSemidef_interKernel q.1 q.2⟫_ℂ := fun p q ↦ by
    have hadj : (P.proj p.1.val p.1.property).adjoint = P.proj p.1.val p.1.property :=
      (P.isSelfAdjoint_proj p.1.val p.1.property).adjoint_eq
    calc ⟪P.proj p.1.val p.1.property (V p.2), P.proj q.1.val q.1.property (V q.2)⟫_ℂ
        = ⟪V p.2, (P.proj p.1.val p.1.property).adjoint
            (P.proj q.1.val q.1.property (V q.2))⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪V p.2, (P.proj p.1.val p.1.property * P.proj q.1.val q.1.property) (V q.2)⟫_ℂ := by
          rw [hadj]; rfl
      _ = ⟪V p.2, P.proj (p.1.val ∩ q.1.val) (p.1.property.inter q.1.property) (V q.2)⟫_ℂ := by
          rw [P.proj_inter]
      _ = ⟪p.2, (V.toContinuousLinearMap.adjoint ∘L
            P.proj (p.1.val ∩ q.1.val) (p.1.property.inter q.1.property) ∘L
            V.toContinuousLinearMap) q.2⟫_ℂ := by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
            LinearIsometry.coe_toContinuousLinearMap]
      _ = ⟪p.2, Q.op (p.1.val ∩ q.1.val) (p.1.property.inter q.1.property) q.2⟫_ℂ := by
          rw [hdil]
      _ = ⟪kernelFactor Q.posSemidef_interKernel p.1 p.2,
            kernelFactor Q.posSemidef_interKernel q.1 q.2⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
            kernelFactor_adjoint_comp, interKernel_apply]
  have hinner_eq : ∀ f : S × H →₀ ℂ, ⟪e₂ f, e₂ f⟫_ℂ = ⟪e₁ f, e₁ f⟫_ℂ := fun f ↦ by
    simp only [e₁, e₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, starRingEnd_apply, hinner_gen]
  have hnorm_eq : ∀ f : S × H →₀ ℂ, ‖e₂ f‖ = ‖e₁ f‖ := fun f ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hre := congrArg RCLike.re (hinner_eq f)
    simpa only [norm_sq_eq_re_inner (𝕜 := ℂ)] using hre
  have hdense₁ : DenseRange e₁ := by
    change Dense (LinearMap.range e₁ : Set Q.NaimarkSpace)
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    have hrange : LinearMap.range e₁ =
        Submodule.span ℂ {kernelFactor Q.posSemidef_interKernel B h | (B : S) (h : H)} := by
      rw [Finsupp.range_linearCombination]
      congr 1
      ext x
      simp
    rw [hrange]
    exact kernelFactor_dense Q.posSemidef_interKernel
  have hdense₂ : DenseRange e₂ := by
    change Dense (LinearMap.range e₂ : Set K)
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    have hrange : LinearMap.range e₂ =
        Submodule.span ℂ {P.proj A hA (V h) | (A : Set X) (hA : MeasurableSet A) (h : H)} := by
      rw [Finsupp.range_linearCombination]
      congr 1
      ext x
      simp only [Set.mem_range, Prod.exists, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨A, hA⟩, h, rfl⟩; exact ⟨A, hA, h, rfl⟩
      · rintro ⟨A, hA, h, rfl⟩; exact ⟨⟨A, hA⟩, h, rfl⟩
    rw [hrange]
    exact hmin
  have hle₁ : ∀ f : S × H →₀ ℂ, ‖e₂ f‖ ≤ 1 * ‖e₁ f‖ := fun f ↦ by rw [one_mul, hnorm_eq f]
  have hle₂ : ∀ f : S × H →₀ ℂ, ‖e₁ f‖ ≤ 1 * ‖e₂ f‖ := fun f ↦ by rw [one_mul, hnorm_eq f]
  let U_to : Q.NaimarkSpace →L[ℂ] K := e₂.extendOfNorm e₁
  let U_inv : K →L[ℂ] Q.NaimarkSpace := e₁.extendOfNorm e₂
  have hU_to_norm : ‖U_to‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hdense₁ zero_le_one hle₁
  have hU_inv_norm : ‖U_inv‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hdense₂ zero_le_one hle₂
  have hU_to_eq : ∀ f, U_to (e₁ f) = e₂ f := LinearMap.extendOfNorm_eq hdense₁ ⟨1, hle₁⟩
  have hU_inv_eq : ∀ f, U_inv (e₂ f) = e₁ f := LinearMap.extendOfNorm_eq hdense₂ ⟨1, hle₂⟩
  have hleft : ∀ x : Q.NaimarkSpace, U_inv (U_to x) = x := fun x ↦
    hdense₁.induction_on x (isClosed_eq (U_inv.continuous.comp U_to.continuous) continuous_id)
      fun f ↦ by rw [hU_to_eq f, hU_inv_eq f]
  have hright : ∀ y : K, U_to (U_inv y) = y := fun y ↦
    hdense₂.induction_on y (isClosed_eq (U_to.continuous.comp U_inv.continuous) continuous_id)
      fun f ↦ by rw [hU_inv_eq f, hU_to_eq f]
  have hU_isom : ∀ x : Q.NaimarkSpace, ‖U_to x‖ = ‖x‖ := fun x ↦ by
    refine le_antisymm ?_ ?_
    · simpa only [one_mul] using U_to.le_of_opNorm_le hU_to_norm x
    · calc ‖x‖ = ‖U_inv (U_to x)‖ := by rw [hleft x]
        _ ≤ ‖U_inv‖ * ‖U_to x‖ := U_inv.le_opNorm _
        _ ≤ 1 * ‖U_to x‖ := mul_le_mul_of_nonneg_right hU_inv_norm (norm_nonneg _)
        _ = ‖U_to x‖ := one_mul _
  let U : Q.NaimarkSpace ≃ₗᵢ[ℂ] K :=
    { toLinearMap := U_to.toLinearMap
      invFun := U_inv
      left_inv := hleft
      right_inv := hright
      norm_map' := hU_isom }
  have hU_gen : ∀ (B : S) (h : H),
      U (kernelFactor Q.posSemidef_interKernel B h) = P.proj B.val B.property (V h) := fun B h ↦ by
    change U_to (kernelFactor Q.posSemidef_interKernel B h) = P.proj B.val B.property (V h)
    have h1 := hU_to_eq (Finsupp.single (B, h) (1 : ℂ))
    simpa only [e₁, e₂, Finsupp.linearCombination_single, one_smul] using h1
  have hUV :
      U.toLinearIsometry.toContinuousLinearMap ∘L Q.naimarkIsometry.toContinuousLinearMap =
        V.toContinuousLinearMap := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, Q.naimarkIsometry_apply]
    rw [hU_gen ⟨Set.univ, MeasurableSet.univ⟩ h]
    simp [P.proj_univ]
  have hUP : ∀ (A : Set X) (hA : MeasurableSet A),
      U.toLinearIsometry.toContinuousLinearMap ∘L Q.naimarkPVM.proj A hA =
        P.proj A hA ∘L U.toLinearIsometry.toContinuousLinearMap := fun A hA ↦ by
    refine Q.clm_eq_of_kernelFactor_eq fun B h ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [Q.naimarkPVM_proj_kernelFactor, hU_gen ⟨A ∩ B.val, hA.inter B.property⟩ h, hU_gen B h,
      ← P.proj_inter A B.val hA B.property]
    rfl
  refine ⟨U, ⟨hUV, hUP⟩, fun U' ⟨hU'V, hU'P⟩ ↦ ?_⟩
  ext x
  refine DFunLike.congr_fun
    (Q.clm_eq_of_kernelFactor_eq (T₁ := U'.toLinearIsometry.toContinuousLinearMap)
      (T₂ := U.toLinearIsometry.toContinuousLinearMap) fun B h ↦ ?_) x
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  have h2 : U' (Q.naimarkIsometry h) = V h := DFunLike.congr_fun hU'V h
  calc U' (kernelFactor Q.posSemidef_interKernel B h)
      = U' (Q.naimarkPVM.proj B.val B.property (Q.naimarkIsometry h)) := by
        rw [Q.naimarkPVM_proj_naimarkIsometry]
    _ = P.proj B.val B.property (U' (Q.naimarkIsometry h)) :=
        DFunLike.congr_fun (hU'P B.val B.property) (Q.naimarkIsometry h)
    _ = P.proj B.val B.property (V h) := by rw [h2]
    _ = U (kernelFactor Q.posSemidef_interKernel B h) :=
        (hU_gen B h).symm

/-- Concrete witness of Naimark's dilation theorem: for the non-projective noisy binary coin-flip
POVM `Q` on `EuclideanSpace ℂ (Fin 2)`, `Q.naimarkPVM` is an orthogonal projection-valued measure
on `Q.NaimarkSpace` whose compression along `Q.naimarkIsometry` recovers `Q` and whose cyclic
span is dense in `Q.NaimarkSpace`. -/
theorem exists_naimark_dilation_witness :
    ∃ Q : PosOpValMeasure Bool (EuclideanSpace ℂ (Fin 2)),
      (Q.naimarkPVM.proj {true} (MeasurableSet.singleton true) *
        Q.naimarkPVM.proj {true} (MeasurableSet.singleton true) =
        Q.naimarkPVM.proj {true} (MeasurableSet.singleton true)) ∧
      (∀ (A : Set Bool) (hA : MeasurableSet A),
        Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
          Q.naimarkPVM.proj A hA ∘L Q.naimarkIsometry.toContinuousLinearMap = Q.op A hA) ∧
      (Submodule.span ℂ {Q.naimarkPVM.proj A hA (Q.naimarkIsometry h) |
        (A : Set Bool) (hA : MeasurableSet A) (h : EuclideanSpace ℂ (Fin 2))}).topologicalClosure =
          ⊤ := by
  obtain ⟨Q, -⟩ := exists_nonProjective_posOpValMeasure_witness
  refine ⟨Q, ?_, Q.naimark_dilation, Q.naimark_minimal⟩
  rw [Q.naimarkPVM.proj_inter]
  congr 1
  exact Set.inter_self {true}

end NaimarkDilation

end PosOpValMeasure

end OperatorDilation
