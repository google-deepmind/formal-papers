/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.ContactMetricTensor
public import PaperLib.Geometry.Contact.Sasakian
public import PaperLib.Geometry.Contact.TransSasakianCurvature
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Generalized $(\kappa, \mu)$-Space Forms and Curvature Identities

Curvature decomposition and unconditional curvature, Ricci, and covariant-derivative identities for
generalized $(\kappa, \mu)$-space forms on almost contact metric manifolds (Carriazo–Martín-Molina–
Tripathi 2013) and the specialization to $(\kappa, \mu)$-space forms (Koufogiorgos 1997).

## Main declarations
- `ContactGeometry.curvR1`..`ContactGeometry.curvR6` and `curvR1_def`..`curvR6_def`.
- `ContactGeometry.IsGeneralizedKappaMuSpaceForm`, `_def`, `_iff`, and odd-dimensional curvature
  identities `curvatureTensor_ξ`, `curvatureTensor_ξ_left`, `ricciTensor_eq`, `ricciOperator_eq`,
  `ricciTensor_ξ_right`, `ricciOperator_ξ`, `scalarCurvature_eq`.
- `ContactGeometry.HasReebDerivativeFormula` and `ContactGeometry.HasPhiCovariantFormula`, with
  contact metric and Sasakian specializations via `S.hOp`.
- `ContactGeometry.isGeneralizedKappaMuSpaceForm_of_koufogiorgos`.

## References

* Mehraj Ahmad Lone, Towseef Ali Wani, *Conformal Ricci solitons on generalized ($\kappa,
  \mu$)-space forms*, arXiv:2303.10159 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace ContactGeometry

/-! ### 1. Fundamental Curvature Tensor Blocks `R₁`–`R₆` -/

section CurvatureBlocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- First curvature tensor block `R₁(u, v) w = ⟪v, w⟫ u - ⟪u, w⟫ v`. -/
@[expose] def curvR1 (_S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  inner ℝ v w • u - inner ℝ u w • v

/-- Second curvature tensor block
`R₂(u, v) w = ⟪u, φ w⟫ φ v - ⟪v, φ w⟫ φ u + 2 ⟪u, φ v⟫ φ w`. -/
@[expose] def curvR2 (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  inner ℝ u (S.φ x w) • S.φ x v - inner ℝ v (S.φ x w) • S.φ x u +
    (2 * inner ℝ u (S.φ x v)) • S.φ x w

/-- Third curvature tensor block
`R₃(u, v) w = η(u) η(w) v - η(v) η(w) u + ⟪u, w⟫ η(v) ξ - ⟪v, w⟫ η(u) ξ`. -/
@[expose] def curvR3 (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  (S.η x u * S.η x w) • v - (S.η x v * S.η x w) • u +
    (inner ℝ u w * S.η x v) • S.ξ x - (inner ℝ v w * S.η x u) • S.ξ x

/-- Fourth curvature tensor block
`R₄(u, v) w = ⟪v, w⟫ h u - ⟪u, w⟫ h v + ⟪h v, w⟫ u - ⟪h u, w⟫ v`. -/
@[expose] def curvR4 (_S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  inner ℝ v w • h x u - inner ℝ u w • h x v + inner ℝ (h x v) w • u - inner ℝ (h x u) w • v

/-- Fifth curvature tensor block
`R₅(u, v) w = ⟪h v, w⟫ h u - ⟪h u, w⟫ h v + ⟪φ(h u), w⟫ φ(h v) - ⟪φ(h v), w⟫ φ(h u)`. -/
@[expose] def curvR5 (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  inner ℝ (h x v) w • h x u - inner ℝ (h x u) w • h x v +
    inner ℝ (S.φ x (h x u)) w • S.φ x (h x v) - inner ℝ (S.φ x (h x v)) w • S.φ x (h x u)

/-- Sixth curvature tensor block
`R₆(u, v) w = η(u) η(w) h v - η(v) η(w) h u + ⟪h u, w⟫ η(v) ξ - ⟪h v, w⟫ η(u) ξ`. -/
@[expose] def curvR6 (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  (S.η x u * S.η x w) • h x v - (S.η x v * S.η x w) • h x u +
    (inner ℝ (h x u) w * S.η x v) • S.ξ x - (inner ℝ (h x v) w * S.η x u) • S.ξ x

/-- Definitional unfolding for `curvR1`. -/
theorem curvR1_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : curvR1 S x u v w = inner ℝ v w • u - inner ℝ u w • v := rfl

/-- Definitional unfolding for `curvR2`. -/
theorem curvR2_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) :
    curvR2 S x u v w = inner ℝ u (S.φ x w) • S.φ x v - inner ℝ v (S.φ x w) • S.φ x u +
      (2 * inner ℝ u (S.φ x v)) • S.φ x w := rfl

/-- Definitional unfolding for `curvR3`. -/
theorem curvR3_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) :
    curvR3 S x u v w = (S.η x u * S.η x w) • v - (S.η x v * S.η x w) • u +
      (inner ℝ u w * S.η x v) • S.ξ x - (inner ℝ v w * S.η x u) • S.ξ x := rfl

/-- Definitional unfolding for `curvR4`. -/
theorem curvR4_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) :
    curvR4 S h x u v w = inner ℝ v w • h x u - inner ℝ u w • h x v +
      inner ℝ (h x v) w • u - inner ℝ (h x u) w • v := rfl

/-- Definitional unfolding for `curvR5`. -/
theorem curvR5_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) :
    curvR5 S h x u v w = inner ℝ (h x v) w • h x u - inner ℝ (h x u) w • h x v +
      inner ℝ (S.φ x (h x u)) w • S.φ x (h x v) -
      inner ℝ (S.φ x (h x v)) w • S.φ x (h x u) := rfl

/-- Definitional unfolding for `curvR6`. -/
theorem curvR6_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) :
    curvR6 S h x u v w = (S.η x u * S.η x w) • h x v - (S.η x v * S.η x w) • h x u +
      (inner ℝ (h x u) w * S.η x v) • S.ξ x -
      (inner ℝ (h x v) w * S.η x u) • S.ξ x := rfl

end CurvatureBlocks

/-! ### 2. Factored Orthonormal-Basis Trace Helpers -/

section OrthonormalTraceHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem sum_inner_mul_inner_left {ι : Type*} [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    (∑ i, inner ℝ (b i) u * inner ℝ (b i) v) = inner ℝ u v := by
  simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner u v

omit [FiniteDimensional ℝ E] in
private theorem sum_η_mul_inner {ι : Type*} [Fintype ι]
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    (∑ i, S.η x (b i) * inner ℝ (b i) w) = S.η x w := by
  simpa only [S.inner_ξ_left] using b.sum_inner_mul_inner (S.ξ x) w

omit [FiniteDimensional ℝ E] in
private theorem sum_η_mul_η {ι : Type*} [Fintype ι]
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (∑ i, S.η x (b i) * S.η x (b i)) = 1 := by
  simpa only [S.inner_ξ_right, S.η_ξ] using sum_η_mul_inner S b (S.ξ x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem sum_inner_self {ι : Type*} [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (∑ i, inner ℝ (b i) (b i)) = (Fintype.card ι : ℝ) := by simp [b.norm_eq_one]

omit [FiniteDimensional ℝ E] in
private theorem sum_inner_h_self {ι : Type*} [Fintype ι]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} (ha : IsAdaptedPhiTensor S h)
    {x : M} (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (∑ i, inner ℝ (b i) (h x (b i))) = 0 := by
  rw [← LinearMap.trace_eq_sum_inner _ b, ha.trace_eq_zero]

omit [FiniteDimensional ℝ E] in
private theorem sum_inner_φ_h_self {ι : Type*} [Fintype ι]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} (ha : IsAdaptedPhiTensor S h)
    {x : M} (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (∑ i, inner ℝ (b i) (S.φ x (h x (b i)))) = 0 := by
  have h0 := ha.trace_φ_comp_eq_zero x; rwa [LinearMap.trace_eq_sum_inner _ b] at h0

private def curvBlockEndo (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v : TangentSpace I x) : Fin 6 → TangentSpace I x →ₗ[ℝ] TangentSpace I x
  | ⟨0, _⟩ =>
    { toFun := fun z ↦ curvR1 S x z u v
      map_add' := fun z₁ z₂ ↦ by
        simp only [curvR1, inner_add_left, smul_add, add_smul]; abel
      map_smul' := fun c z ↦ by
        simp only [curvR1, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub,
          mul_smul, smul_comm _ c] }
  | ⟨1, _⟩ =>
    { toFun := fun z ↦ curvR2 S x z u v
      map_add' := fun z₁ z₂ ↦ by
        simp only [curvR2, map_add, inner_add_left, mul_add, smul_add, add_smul]; abel
      map_smul' := fun c z ↦ by
        simp only [curvR2, map_smul, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply,
          mul_left_comm _ c, smul_add, smul_sub, mul_smul, smul_comm _ c] }
  | ⟨2, _⟩ =>
    { toFun := fun z ↦ curvR3 S x z u v
      map_add' := fun z₁ z₂ ↦ by
        simp only [curvR3, map_add, inner_add_left, add_mul, mul_add, smul_add, add_smul]; abel
      map_smul' := fun c z ↦ by
        simp only [curvR3, map_smul, inner_smul_left, RCLike.conj_to_real, smul_eq_mul,
          RingHom.id_apply, mul_assoc, mul_left_comm _ c, smul_add, smul_sub, mul_smul,
          smul_comm _ c] }
  | ⟨3, _⟩ =>
    { toFun := fun z ↦ curvR4 S h x z u v
      map_add' := fun z₁ z₂ ↦ by
        simp only [curvR4, map_add, inner_add_left, smul_add, add_smul]; abel
      map_smul' := fun c z ↦ by
        simp only [curvR4, map_smul, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply,
          smul_add, smul_sub, mul_smul, smul_comm _ c] }
  | ⟨4, _⟩ =>
    { toFun := fun z ↦ curvR5 S h x z u v
      map_add' := fun z₁ z₂ ↦ by
        simp only [curvR5, map_add, inner_add_left, smul_add, add_smul]; abel
      map_smul' := fun c z ↦ by
        simp only [curvR5, map_smul, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply,
          smul_add, smul_sub, mul_smul, smul_comm _ c] }
  | ⟨5, _⟩ =>
    { toFun := fun z ↦ curvR6 S h x z u v
      map_add' := fun z₁ z₂ ↦ by
        simp only [curvR6, map_add, inner_add_left, add_mul, mul_add, smul_add, add_smul]; abel
      map_smul' := fun c z ↦ by
        simp only [curvR6, map_smul, inner_smul_left, RCLike.conj_to_real, smul_eq_mul,
          RingHom.id_apply, mul_assoc, mul_left_comm _ c, smul_add, smul_sub, mul_smul,
          smul_comm _ c] }

private theorem trace_curvBlockEndo_0 (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (curvBlockEndo S h x u v 0) =
      ((Module.finrank ℝ E : ℝ) - 1) * inner ℝ u v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x); rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, inner ℝ (b i) (curvBlockEndo S h x u v 0 (b i)) =
      inner ℝ u v * inner ℝ (b i) (b i) - inner ℝ (b i) v * inner ℝ (b i) u := fun i ↦ by
    change inner ℝ (b i) (inner ℝ u v • b i - inner ℝ (b i) v • u) = _
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_inner_self, Fintype.card_fin,
    sum_inner_mul_inner_left, real_inner_comm v u]
  rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]; ring

private theorem trace_curvBlockEndo_1 (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (curvBlockEndo S h x u v 1) =
      3 * inner ℝ u v - 3 * S.η x u * S.η x v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x); rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, inner ℝ (b i) (curvBlockEndo S h x u v 1 (b i)) =
      inner ℝ (b i) (S.φ x v) * inner ℝ (b i) (S.φ x u) +
        2 * (inner ℝ (b i) (S.φ x u) * inner ℝ (b i) (S.φ x v)) := fun i ↦ by
    change inner ℝ (b i) (inner ℝ (b i) (S.φ x v) • S.φ x u -
      inner ℝ u (S.φ x v) • S.φ x (b i) + (2 * inner ℝ (b i) (S.φ x u)) • S.φ x v) = _
    rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_comm (S.φ x (b i)) (b i), S.inner_φ_self x (b i)]; ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_inner_mul_inner_left,
    S.inner_φ_φ', real_inner_comm v u]; ring

private theorem trace_curvBlockEndo_2 (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (curvBlockEndo S h x u v 2) =
      -inner ℝ u v - ((Module.finrank ℝ E : ℝ) - 2) * S.η x u * S.η x v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x); rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, inner ℝ (b i) (curvBlockEndo S h x u v 2 (b i)) =
      S.η x v * (S.η x (b i) * inner ℝ (b i) u) - (S.η x u * S.η x v) * inner ℝ (b i) (b i) +
        S.η x u * (S.η x (b i) * inner ℝ (b i) v) -
        inner ℝ u v * (S.η x (b i) * S.η x (b i)) := fun i ↦ by
    change inner ℝ (b i) ((S.η x (b i) * S.η x v) • u - (S.η x u * S.η x v) • b i +
      (inner ℝ (b i) v * S.η x u) • S.ξ x - (inner ℝ u v * S.η x (b i)) • S.ξ x) = _
    rw [inner_sub_right, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, S.inner_ξ_right]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_η_mul_inner, sum_η_mul_η, sum_inner_self, Fintype.card_fin]
  rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]; ring

private theorem trace_curvBlockEndo_3 {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} (ha : IsAdaptedPhiTensor S h)
    (x : M) (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (curvBlockEndo S h x u v 3) =
      ((Module.finrank ℝ E : ℝ) - 2) * inner ℝ (h x u) v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x); rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, inner ℝ (b i) (curvBlockEndo S h x u v 3 (b i)) =
      inner ℝ u v * inner ℝ (b i) (h x (b i)) - inner ℝ (b i) v * inner ℝ (b i) (h x u) +
        inner ℝ (h x u) v * inner ℝ (b i) (b i) - inner ℝ (b i) (h x v) * inner ℝ (b i) u :=
    fun i ↦ by
      change inner ℝ (b i) (inner ℝ u v • h x (b i) - inner ℝ (b i) v • h x u +
        inner ℝ (h x u) v • b i - inner ℝ (h x (b i)) v • u) = _
      rw [inner_sub_right, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, ha.symm x (b i) v]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_inner_h_self ha b, sum_inner_self, Fintype.card_fin, sum_inner_mul_inner_left,
    real_inner_comm v (h x u)]
  rw [ha.symm x v u, show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]; ring

private theorem trace_curvBlockEndo_4 {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} (ha : IsAdaptedPhiTensor S h)
    (x : M) (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (curvBlockEndo S h x u v 4) = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x); rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, inner ℝ (b i) (curvBlockEndo S h x u v 4 (b i)) =
      inner ℝ (h x u) v * inner ℝ (b i) (h x (b i)) -
        inner ℝ (b i) (h x v) * inner ℝ (b i) (h x u) +
        inner ℝ (b i) (S.φ x (h x v)) * inner ℝ (b i) (S.φ x (h x u)) -
        inner ℝ (S.φ x (h x u)) v * inner ℝ (b i) (S.φ x (h x (b i))) := fun i ↦ by
    change inner ℝ (b i) (inner ℝ (h x u) v • h x (b i) - inner ℝ (h x (b i)) v • h x u +
      inner ℝ (S.φ x (h x (b i))) v • S.φ x (h x u) -
      inner ℝ (S.φ x (h x u)) v • S.φ x (h x (b i))) = _
    rw [inner_sub_right, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, ha.symm x (b i) v, ha.inner_φ_h x (b i) v]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_inner_h_self ha b, sum_inner_φ_h_self ha b, sum_inner_mul_inner_left,
    S.inner_φ_φ', ha.η_apply]; ring

private theorem trace_curvBlockEndo_5 {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} (ha : IsAdaptedPhiTensor S h)
    (x : M) (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (curvBlockEndo S h x u v 5) = -inner ℝ (h x u) v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x); rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, inner ℝ (b i) (curvBlockEndo S h x u v 5 (b i)) =
      S.η x v * (S.η x (b i) * inner ℝ (b i) (h x u)) -
        (S.η x u * S.η x v) * inner ℝ (b i) (h x (b i)) +
        S.η x u * (S.η x (b i) * inner ℝ (b i) (h x v)) -
        inner ℝ (h x u) v * (S.η x (b i) * S.η x (b i)) := fun i ↦ by
    change inner ℝ (b i) ((S.η x (b i) * S.η x v) • h x u - (S.η x u * S.η x v) • h x (b i) +
      (inner ℝ (h x (b i)) v * S.η x u) • S.ξ x -
      (inner ℝ (h x u) v * S.η x (b i)) • S.ξ x) = _
    rw [inner_sub_right, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, S.inner_ξ_right, ha.symm x (b i) v]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_η_mul_inner, sum_η_mul_η, sum_inner_h_self ha b, ha.η_apply]; ring

end OrthonormalTraceHelpers

/-! ### 3. Generalized $(\kappa, \mu)$-Space Forms and Curvature Identities -/

section GeneralizedKappaMu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- An almost contact metric manifold `(M, φ, ξ, η, g)` with adapted `φ`-tensor `h` is a
*generalized `(κ, μ)`-space form* with smooth structure functions `f₁, ..., f₆ : M → ℝ` if
`R(u, v) w = ∑_{k=1}^6 f_k R_k(u, v) w` (Carriazo–Martín-Molina–Tripathi 2013). -/
@[expose] def IsGeneralizedKappaMuSpaceForm
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f₁ ∧ ContMDiff I 𝓘(ℝ) ∞ f₂ ∧ ContMDiff I 𝓘(ℝ) ∞ f₃ ∧
    ContMDiff I 𝓘(ℝ) ∞ f₄ ∧ ContMDiff I 𝓘(ℝ) ∞ f₅ ∧ ContMDiff I 𝓘(ℝ) ∞ f₆ ∧
    (∀ ⦃U : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% U) → CMDiff ∞ (T% fun y ↦ h y (U y))) ∧
    IsAdaptedPhiTensor S h ∧ ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        f₁ x • curvR1 S x u v w + f₂ x • curvR2 S x u v w + f₃ x • curvR3 S x u v w +
          f₄ x • curvR4 S h x u v w + f₅ x • curvR5 S h x u v w + f₆ x • curvR6 S h x u v w

/-- Unfolding characterization of `ContactGeometry.IsGeneralizedKappaMuSpaceForm`. -/
theorem isGeneralizedKappaMuSpaceForm_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ) :
    IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆ ↔
      ContMDiff I 𝓘(ℝ) ∞ f₁ ∧ ContMDiff I 𝓘(ℝ) ∞ f₂ ∧ ContMDiff I 𝓘(ℝ) ∞ f₃ ∧
        ContMDiff I 𝓘(ℝ) ∞ f₄ ∧ ContMDiff I 𝓘(ℝ) ∞ f₅ ∧ ContMDiff I 𝓘(ℝ) ∞ f₆ ∧
        (∀ ⦃U : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% U) → CMDiff ∞ (T% fun y ↦ h y (U y))) ∧
        IsAdaptedPhiTensor S h ∧ ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).curvatureTensor x u v w =
            f₁ x • curvR1 S x u v w + f₂ x • curvR2 S x u v w + f₃ x • curvR3 S x u v w +
              f₄ x • curvR4 S h x u v w + f₅ x • curvR5 S h x u v w +
              f₆ x • curvR6 S h x u v w := Iff.rfl

/-- Unpacked characterization of `ContactGeometry.IsGeneralizedKappaMuSpaceForm`. -/
theorem isGeneralizedKappaMuSpaceForm_iff {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ} :
    IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆ ↔
      ContMDiff I 𝓘(ℝ) ∞ f₁ ∧ ContMDiff I 𝓘(ℝ) ∞ f₂ ∧ ContMDiff I 𝓘(ℝ) ∞ f₃ ∧
        ContMDiff I 𝓘(ℝ) ∞ f₄ ∧ ContMDiff I 𝓘(ℝ) ∞ f₅ ∧ ContMDiff I 𝓘(ℝ) ∞ f₆ ∧
        (∀ ⦃U : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% U) → CMDiff ∞ (T% fun y ↦ h y (U y))) ∧
        IsAdaptedPhiTensor S h ∧ ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).curvatureTensor x u v w =
            f₁ x • curvR1 S x u v w + f₂ x • curvR2 S x u v w + f₃ x • curvR3 S x u v w +
              f₄ x • curvR4 S h x u v w + f₅ x • curvR5 S h x u v w +
              f₆ x • curvR6 S h x u v w := Iff.rfl

namespace IsGeneralizedKappaMuSpaceForm

variable {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
  {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}

/-- Smoothness of `h` acting on smooth vector fields. -/
theorem contMDiff_h_apply (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
    CMDiff ∞ (T% fun y ↦ h y (U y)) := hgm.2.2.2.2.2.2.1 hU

/-- The adapted `φ`-tensor property of `h`. -/
theorem isAdaptedPhiTensor (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆) :
    IsAdaptedPhiTensor S h := hgm.2.2.2.2.2.2.2.1

/-- Pointwise curvature decomposition of a generalized `(κ, μ)`-space form. -/
theorem curvatureTensor_eq (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      f₁ x • curvR1 S x u v w + f₂ x • curvR2 S x u v w + f₃ x • curvR3 S x u v w +
        f₄ x • curvR4 S h x u v w + f₅ x • curvR5 S h x u v w + f₆ x • curvR6 S h x u v w :=
  hgm.2.2.2.2.2.2.2.2 x u v w

/-- Curvature formula along `ξ` in the third slot:
`R(u, v) ξ = (f₁ - f₃) (η(v) u - η(u) v) + (f₄ - f₆) (η(v) h u - η(u) h v)`. -/
theorem curvatureTensor_ξ (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      (f₁ x - f₃ x) • (S.η x v • u - S.η x u • v) +
        (f₄ x - f₆ x) • (S.η x v • h x u - S.η x u • h x v) := by
  have ha := hgm.isAdaptedPhiTensor
  simp only [hgm.curvatureTensor_eq, curvR1, curvR2, curvR3, curvR4, curvR5, curvR6,
    S.inner_ξ_right, S.φ_ξ, S.η_ξ, ha.η_apply, S.η_φ, inner_zero_right, zero_smul, sub_zero,
    smul_zero, add_zero, mul_one, zero_mul, mul_comm (S.η x u) (S.η x v)]
  module

/-- Curvature formula along `ξ` in the first slot:
`R(ξ, v) w = (f₁ - f₃) (⟪v, w⟫ ξ - η(w) v) + (f₄ - f₆) (⟪h v, w⟫ ξ - η(w) h v)`. -/
theorem curvatureTensor_ξ_left (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    (x : M) (v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) v w =
      (f₁ x - f₃ x) • (inner ℝ v w • S.ξ x - S.η x w • v) +
        (f₄ x - f₆ x) • (inner ℝ (h x v) w • S.ξ x - S.η x w • h x v) := by
  have ha := hgm.isAdaptedPhiTensor
  simp only [hgm.curvatureTensor_eq, curvR1, curvR2, curvR3, curvR4, curvR5, curvR6,
    S.inner_ξ_left, S.φ_ξ, S.η_φ, S.η_ξ, ha.h_ξ, inner_zero_left, map_zero, zero_smul, sub_zero,
    smul_zero, add_zero, one_mul, zero_mul, mul_comm (S.η x w) (S.η x v)]
  module

/-- Ricci tensor formula in dimension `2n + 1`:
`S(u, v) = (2n f₁ + 3 f₂ - f₃) ⟪u, v⟫ - (3 f₂ + (2n - 1) f₃) η(u) η(v)
+ ((2n - 1) f₄ - f₆) ⟪h u, v⟫`. -/
theorem ricciTensor_eq (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      (2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x) * inner ℝ u v -
        (3 * f₂ x + (2 * (n : ℝ) - 1) * f₃ x) * S.η x u * S.η x v +
        ((2 * (n : ℝ) - 1) * f₄ x - f₆ x) * inner ℝ (h x u) v := by
  have ha := hgm.isAdaptedPhiTensor
  have hendo : ((((leviCivitaConnection I M).curvatureTensor x).flip u).flip v) =
      f₁ x • curvBlockEndo S h x u v 0 + f₂ x • curvBlockEndo S h x u v 1 +
        f₃ x • curvBlockEndo S h x u v 2 + f₄ x • curvBlockEndo S h x u v 3 +
        f₅ x • curvBlockEndo S h x u v 4 + f₆ x • curvBlockEndo S h x u v 5 :=
    LinearMap.ext fun z ↦ hgm.curvatureTensor_eq x z u v
  rw [(leviCivitaConnection I M).ricciTensor_apply, hendo]
  simp only [map_add, map_smul, smul_eq_mul, trace_curvBlockEndo_0, trace_curvBlockEndo_1,
    trace_curvBlockEndo_2, trace_curvBlockEndo_3 ha, trace_curvBlockEndo_4 ha,
    trace_curvBlockEndo_5 ha, hdim, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Ricci operator formula in dimension `2n + 1`:
`Q u = (2n f₁ + 3 f₂ - f₃) u - (3 f₂ + (2n - 1) f₃) η(u) ξ + ((2n - 1) f₄ - f₆) h u`. -/
theorem ricciOperator_eq (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    TauCeti.Manifold.ricciOperator I x u =
      (2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x) • u -
        ((3 * f₂ x + (2 * (n : ℝ) - 1) * f₃ x) * S.η x u) • S.ξ x +
        ((2 * (n : ℝ) - 1) * f₄ x - f₆ x) • h x u := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [TauCeti.Manifold.inner_ricciOperator, hgm.ricciTensor_eq hdim x u v]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real, S.inner_ξ_left]

/-- Ricci curvature along `ξ`: `S(u, ξ) = 2n (f₁ - f₃) η(u)`. -/
theorem ricciTensor_ξ_right (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      2 * (n : ℝ) * (f₁ x - f₃ x) * S.η x u := by
  have ha := hgm.isAdaptedPhiTensor
  rw [hgm.ricciTensor_eq hdim x u (S.ξ x), S.inner_ξ_right, S.η_ξ, ha.symm x u (S.ξ x),
    ha.h_ξ, inner_zero_right]; ring

/-- Ricci operator on `ξ`: `Q ξ = 2n (f₁ - f₃) ξ`. -/
theorem ricciOperator_ξ (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    TauCeti.Manifold.ricciOperator I x (S.ξ x) = (2 * (n : ℝ) * (f₁ x - f₃ x)) • S.ξ x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [TauCeti.Manifold.inner_ricciOperator, IsMetricCompatible.ricciTensor_comm
    (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
    (torsion_leviCivitaConnection_eq_zero I), hgm.ricciTensor_ξ_right hdim x v,
    inner_smul_left, RCLike.conj_to_real, S.inner_ξ_left]

/-- Scalar curvature `r = 2n(2n + 1) f₁ + 6n f₂ - 4n f₃` in dimension `2n + 1`. -/
theorem scalarCurvature_eq (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x =
      2 * (n : ℝ) * (2 * (n : ℝ) + 1) * f₁ x + 6 * (n : ℝ) * f₂ x - 4 * (n : ℝ) * f₃ x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  have hterm : ∀ i, (leviCivitaConnection I M).ricciTensor x (b i) (b i) =
      (2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x) * inner ℝ (b i) (b i) -
        (3 * f₂ x + (2 * (n : ℝ) - 1) * f₃ x) * (S.η x (b i) * S.η x (b i)) +
        ((2 * (n : ℝ) - 1) * f₄ x - f₆ x) * inner ℝ (b i) (h x (b i)) := fun i ↦ by
    rw [hgm.ricciTensor_eq hdim x (b i) (b i), real_inner_comm (h x (b i)) (b i)]; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_inner_self, Fintype.card_fin, sum_η_mul_η, sum_inner_h_self hgm.isAdaptedPhiTensor b]
  rw [show Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 from hdim]; push_cast; ring

end IsGeneralizedKappaMuSpaceForm

/-! ### 4. Reeb and `φ`-Covariant Derivative Formulas -/

/-- Reeb covariant derivative formula: `∇_u ξ = (f₃ - f₁) φ u + (f₆ - f₄) φ(h u)`. -/
@[expose] def HasReebDerivativeFormula (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (f₁ f₃ f₄ f₆ : M → ℝ) : Prop :=
  ∀ (x : M) (u : TangentSpace I x),
    leviCivitaConnection I M S.ξ x u = (f₃ x - f₁ x) • S.φ x u + (f₆ x - f₄ x) • S.φ x (h x u)

omit [T2Space M] in
/-- Unfolding characterization of `ContactGeometry.HasReebDerivativeFormula`. -/
theorem hasReebDerivativeFormula_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (f₁ f₃ f₄ f₆ : M → ℝ) :
    HasReebDerivativeFormula S h f₁ f₃ f₄ f₆ ↔
      ∀ (x : M) (u : TangentSpace I x),
        leviCivitaConnection I M S.ξ x u =
          (f₃ x - f₁ x) • S.φ x u + (f₆ x - f₄ x) • S.φ x (h x u) := Iff.rfl

omit [T2Space M] in
/-- Unpacked characterization of `ContactGeometry.HasReebDerivativeFormula`. -/
@[simp, grind =]
theorem hasReebDerivativeFormula_iff {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₃ f₄ f₆ : M → ℝ} :
    HasReebDerivativeFormula S h f₁ f₃ f₄ f₆ ↔
      ∀ (x : M) (u : TangentSpace I x),
        leviCivitaConnection I M S.ξ x u =
          (f₃ x - f₁ x) • S.φ x u + (f₆ x - f₄ x) • S.φ x (h x u) := Iff.rfl

namespace HasReebDerivativeFormula

variable {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
  {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₃ f₄ f₆ : M → ℝ}

/-- On a contact metric manifold (`dη = Φ`), `h = S.hOp` satisfies `HasReebDerivativeFormula`
whenever `f₃ - f₁ = -1` and `f₆ - f₄ = -1`. -/
theorem of_isContactMetric (hcm : S.IsContactMetric)
    (hf₁₃ : ∀ x : M, f₃ x - f₁ x = -1) (hf₄₆ : ∀ x : M, f₆ x - f₄ x = -1) :
    HasReebDerivativeFormula S S.hOp f₁ f₃ f₄ f₆ := by
  intro x u; rw [hcm.covDeriv_ξ_eq x u, hf₁₃ x, hf₄₆ x]; module

omit [T2Space M] in
/-- Geodesic Reeb flow `∇_ξ ξ = 0` from `HasReebDerivativeFormula`. -/
theorem covDeriv_ξ_ξ (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆) (ha : IsAdaptedPhiTensor S h)
    (x : M) : leviCivitaConnection I M S.ξ x (S.ξ x) = 0 := by
  simp [hr x (S.ξ x), S.φ_ξ, ha.h_ξ]

omit [T2Space M] in
/-- Covariant derivative of `η`: `(∇_X η)(Y) = (f₃ - f₁) ⟪φ X, Y⟫ + (f₆ - f₄) ⟪φ(h X), Y⟫`. -/
theorem covDerivEta_eq (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x =
      (f₃ x - f₁ x) * inner ℝ (S.φ x (X x)) (Y x) +
        (f₆ x - f₄ x) * inner ℝ (S.φ x (h x (X x))) (Y x) := by
  rw [S.covDerivEta_eq_inner_covDeriv_ξ X hY x, hr x (X x), inner_add_left,
    inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]

omit [T2Space M] in
/-- Derivative of `η(Y)` along `ξ` vanishes: `ξ(η(Y)) = η(∇_ξ Y)`. -/
theorem mvfderiv_η_apply_ξ (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    (ha : IsAdaptedPhiTensor S h) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (S.ξ x) =
      S.η x (leviCivitaConnection I M Y x (S.ξ x)) := by
  have h0 := hr.covDerivEta_eq S.ξ hY x
  simp only [S.φ_ξ, ha.h_ξ, map_zero, inner_zero_left, mul_zero, add_zero] at h0
  rw [S.covDerivEta_def, sub_eq_zero] at h0; exact h0

omit [T2Space M] in
/-- Exterior derivative of `η`: `dη(X, Y) = (f₃ - f₁) ⟪φ X, Y⟫`, since `φ ∘ h` is self-adjoint. -/
theorem extDerivEta_eq (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    (ha : IsAdaptedPhiTensor S h)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.extDerivEta X Y x = (f₃ x - f₁ x) * inner ℝ (S.φ x (X x)) (Y x) := by
  rw [S.extDerivEta_eq_covDerivEta hX hY x, hr.covDerivEta_eq X hY x, hr.covDerivEta_eq Y hX x,
    S.inner_φ_left x (Y x) (X x), real_inner_comm (Y x) (S.φ x (X x)),
    ha.inner_φ_h x (Y x) (X x), real_inner_comm (Y x) (S.φ x (h x (X x)))]
  ring

omit [T2Space M] in
/-- Vanishing of `dη(ξ, Y)` under `HasReebDerivativeFormula`. -/
theorem extDerivEta_ξ_left (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    (ha : IsAdaptedPhiTensor S h) {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) : S.extDerivEta S.ξ Y x = 0 := by
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  rw [hr.extDerivEta_eq ha hξ hY x, S.φ_ξ, inner_zero_left, mul_zero]

omit [T2Space M] in
/-- Vanishing of `dη(X, ξ)` under `HasReebDerivativeFormula`. -/
theorem extDerivEta_ξ_right (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    (ha : IsAdaptedPhiTensor S h) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (x : M) : S.extDerivEta X S.ξ x = 0 := by
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  rw [hr.extDerivEta_eq ha hX hξ x, S.inner_ξ_right, S.η_φ, mul_zero]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem exists_horiz_nonnull_at (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n) (x : M) :
    ∃ u : TangentSpace I x, S.η x u = 0 ∧ inner ℝ u u ≠ 0 := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  by_contra hall; push Not at hall
  have he_col : ∀ i, e i = S.η x (e i) • S.ξ x := fun i ↦ by
    have hi0 := hall (e i - S.η x (e i) • S.ξ x) (by simp)
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hi0
  have hsum_e : (∑ i, inner ℝ (e i) (e i)) = 2 * (n : ℝ) + 1 := by
    rw [sum_inner_self, Fintype.card_fin,
      show Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 from hdim]; push_cast; ring
  have hsum_eq : (∑ i, inner ℝ (e i) (e i)) = 1 := by
    calc (∑ i, inner ℝ (e i) (e i))
        = ∑ i, S.η x (e i) * S.η x (e i) := Finset.sum_congr rfl fun i _ ↦ by
          conv_lhs => rw [he_col i]
          rw [inner_smul_left, inner_smul_right, S.inner_ξ_ξ, RCLike.conj_to_real]; ring
      _ = 1 := sum_η_mul_η S e
  have h0 : 2 * n + 1 = 1 := by exact_mod_cast hsum_e.symm.trans hsum_eq
  omega

/-- On a `(2n + 1)`-dimensional (`n ≥ 1`) almost contact metric manifold satisfying
`HasReebDerivativeFormula`, `f₁ x ≠ f₃ x` yields smooth vector fields `X, Y` with
`dη(X, Y)(x) ≠ 0`. -/
theorem exists_extDerivEta_ne_zero_of_ne (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    (ha : IsAdaptedPhiTensor S h) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    {x : M} (hf₁₃ : f₁ x ≠ f₃ x) :
    ∃ (X Y : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% X) ∧ CMDiff ∞ (T% Y) ∧ S.extDerivEta X Y x ≠ 0 := by
  obtain ⟨u, huη, hunorm⟩ := exists_horiz_nonnull_at S hdim hn x
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  let Y : Π y : M, TangentSpace I y := fun y ↦ S.φ y (X y)
  have hY : CMDiff ∞ (T% Y) := S.contMDiff_φ_apply hX
  refine ⟨X, Y, hX, hY, ?_⟩
  rw [hr.extDerivEta_eq ha hX hY x]; simp only [Y, hXu, S.inner_φ_φ', huη, mul_zero, sub_zero]
  exact mul_ne_zero (sub_ne_zero.mpr hf₁₃.symm) hunorm

end HasReebDerivativeFormula

/-- Covariant derivative formula for `φ`:
`(∇_X φ) Y = (f₁ - f₃) (⟪X, Y⟫ ξ - η(Y) X) + (f₄ - f₆) (⟪h X, Y⟫ ξ - η(Y) h X)`. -/
@[expose] def HasPhiCovariantFormula (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (f₁ f₃ f₄ f₆ : M → ℝ) : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
    S.covDerivPhi X Y x =
      (f₁ x - f₃ x) • (inner ℝ (X x) (Y x) • S.ξ x - S.η x (Y x) • X x) +
        (f₄ x - f₆ x) • (inner ℝ (h x (X x)) (Y x) • S.ξ x - S.η x (Y x) • h x (X x))

omit [T2Space M] in
/-- Unfolding characterization of `ContactGeometry.HasPhiCovariantFormula`. -/
theorem hasPhiCovariantFormula_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (f₁ f₃ f₄ f₆ : M → ℝ) :
    HasPhiCovariantFormula S h f₁ f₃ f₄ f₆ ↔
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.covDerivPhi X Y x =
          (f₁ x - f₃ x) • (inner ℝ (X x) (Y x) • S.ξ x - S.η x (Y x) • X x) +
            (f₄ x - f₆ x) • (inner ℝ (h x (X x)) (Y x) • S.ξ x - S.η x (Y x) • h x (X x)) :=
  Iff.rfl

omit [T2Space M] in
/-- Unpacked characterization of `ContactGeometry.HasPhiCovariantFormula`. -/
@[simp, grind =]
theorem hasPhiCovariantFormula_iff {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₃ f₄ f₆ : M → ℝ} :
    HasPhiCovariantFormula S h f₁ f₃ f₄ f₆ ↔
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.covDerivPhi X Y x =
          (f₁ x - f₃ x) • (inner ℝ (X x) (Y x) • S.ξ x - S.η x (Y x) • X x) +
            (f₄ x - f₆ x) • (inner ℝ (h x (X x)) (Y x) • S.ξ x - S.η x (Y x) • h x (X x)) :=
  Iff.rfl

namespace HasPhiCovariantFormula

variable {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
  {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} {f₁ f₃ f₄ f₆ : M → ℝ}

/-- `HasPhiCovariantFormula` implies `HasReebDerivativeFormula`. -/
theorem hasReebDerivativeFormula (hφ : HasPhiCovariantFormula S h f₁ f₃ f₄ f₆) :
    HasReebDerivativeFormula S h f₁ f₃ f₄ f₆ := by
  intro x u
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have h1 := hφ hX S.contMDiff_ξ x
  rw [S.covDerivPhi_def] at h1
  have hzero : (fun y ↦ S.φ y (S.toAlmostContact y).ξ) = 0 := funext S.φ_ξ
  have hξ_eq : (fun y ↦ (S.toAlmostContact y).ξ) = S.ξ := rfl
  rw [hzero, hξ_eq, ((leviCivitaConnection I M).isCovariantDerivativeOn
    (s := Set.univ)).zero (Set.mem_univ x), zero_apply, zero_sub, hXu] at h1
  simp only [← S.ξ_def, S.η_ξ, one_smul] at h1
  have h2 := congrArg (S.φ x) h1
  rw [map_neg, S.φ_apply_φ, S.η_covDeriv_ξ, zero_smul, add_zero, neg_neg, map_add, map_smul,
    map_smul, map_sub, map_sub, map_smul, map_smul, S.φ_ξ, smul_zero, smul_zero, zero_sub,
    zero_sub] at h2
  rw [h2]; module

/-- On a Sasakian manifold, `h = S.hOp` satisfies `HasPhiCovariantFormula` whenever
`f₁ - f₃ = 1`. -/
theorem of_isSasakian (hsas : S.IsSasakian) (hf₁₃ : ∀ x : M, f₁ x - f₃ x = 1) :
    HasPhiCovariantFormula S S.hOp f₁ f₃ f₄ f₆ := by
  intro X Y hX hY x
  have hh : S.hOp x (X x) = 0 := by
    rw [S.hOp_apply_eq_one_half_nijenhuisThree hX x, hsas.2.nijenhuisThree_eq_zero hX x, smul_zero]
  rw [hsas.covDerivPhi_eq hX hY x, hf₁₃ x, hh, inner_zero_left, zero_smul, smul_zero,
    sub_self, smul_zero, add_zero, one_smul]

end HasPhiCovariantFormula

/-- Specialization of `IsGeneralizedKappaMuSpaceForm` to Koufogiorgos's `(κ, μ)`-space forms
with `f₁ = (c + 3) / 4`, `f₂ = (c - 1) / 4`, `f₃ = (c + 3) / 4 - κ`, `f₄ = 1`, `f₅ = 1 / 2`, and
`f₆ = 1 - μ`. -/
theorem isGeneralizedKappaMuSpaceForm_of_koufogiorgos
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M} (hcm : S.IsContactMetric)
    (c κ μ : ℝ)
    (hR : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        ((c + 3) / 4) • curvR1 S x u v w + ((c - 1) / 4) • curvR2 S x u v w +
        ((c + 3) / 4 - κ) • curvR3 S x u v w + curvR4 S S.hOp x u v w +
        (1 / 2 : ℝ) • curvR5 S S.hOp x u v w + (1 - μ) • curvR6 S S.hOp x u v w) :
    IsGeneralizedKappaMuSpaceForm S S.hOp
      (fun _ ↦ (c + 3) / 4) (fun _ ↦ (c - 1) / 4) (fun _ ↦ (c + 3) / 4 - κ)
      (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 - μ) := by
  refine ⟨contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const,
    contMDiff_const, contMDiff_const, fun _ hU ↦ S.contMDiff_hOp_apply hU,
    hcm.isAdaptedPhiTensor_hOp, fun x u v w ↦ ?_⟩
  rw [hR x u v w, one_smul]

end GeneralizedKappaMu

end ContactGeometry

end
