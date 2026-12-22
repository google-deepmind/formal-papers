/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ClosedSpectrum
public import PaperLib.Geometry.Riemannian.HodgeCompactness
public import PaperLib.Geometry.Riemannian.OrientationCoverSpectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Order.Northcott.Enumeration

/-!
# Oriented Laplace–Beltrami Eigenbases and Weyl Counting Primitives on Closed Manifolds

This module constructs `ℕ`-indexed orthonormal Laplace–Beltrami eigenbases of smooth functions
in `Lp ℝ 2 (riemannianVolume I M)` on oriented closed smooth Riemannian manifolds and develops the
foundational `L²` bridge, infinite-dimensionality, Courant–Fischer eigenvalue identification, and
Weyl counting primitives:

1. **Canonical `L²` bridge and infinite-dimensionality**:
   `hodgeInner_zero_eq_integral` expresses the `0`-form Hodge inner product as a Riemannian volume
   integral, `hodgeL2ZeroEquivLp : HodgeL2 o h0m ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume I M)` identifies
   the completion `HodgeL2 o h0m` of smooth `0`-forms isometrically with `L²(M, dV_g)`, and
   `not_finiteDimensional_Lp_restrict_riemannianVolume` /
   `not_finiteDimensional_Lp_riemannianVolume` prove infinite-dimensionality in positive dimension.
2. **Oriented closed manifold eigenbasis**:
   `exists_hilbertBasis_laplaceBeltrami_of_orientation` applies the coercive variational spectral
   theorem (`IsCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner`) together with elliptic
   regularity (`exists_smoothForm_of_weak_hodgeLaplacian_eigenform`) and compact-resolvent
   sublevel finiteness (`finite_setOf_le_of_compact_diag`) to produce a `ℕ`-indexed
   `HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M))` of smooth Laplace–Beltrami eigenfunctions
   with `Monotone eig`, `0 ≤ eig 0`, and `Tendsto eig atTop atTop`.
3. **Courant–Fischer eigenvalue identification and Weyl counting primitives**:
   `laplaceEigenvalue_eq_of_hilbertBasis` identifies the eigenvalues of any smooth orthonormal
   eigenbasis with `laplaceEigenvalue I M k`, and `eigenvalueCounting`, `eigenvalueStrictCounting`,
   `laplaceEigenvalueCounting`, `laplaceEigenvalueStrictCounting` define the Weyl counting
   functions together with sublevel finiteness and comparison lemmas.

## Main declarations

* `TauCeti.Manifold.hodgeInner_zero_eq_integral`: integral representation of the `0`-form Hodge
  `L²` inner product.
* `TauCeti.Manifold.hodgeL2ZeroEquivLp`: canonical linear isometry equivalence
  `HodgeL2 o h0m ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume I M)`.
* `TauCeti.Manifold.not_finiteDimensional_Lp_restrict_riemannianVolume`,
  `TauCeti.Manifold.not_finiteDimensional_Lp_riemannianVolume`: infinite-dimensionality of `L²`
  on positive-dimensional manifolds and nonempty open subsets.
* `TauCeti.Manifold.exists_hilbertBasis_laplaceBeltrami_of_orientation`,
  `TauCeti.Manifold.laplaceEigenvalue_eq_of_hilbertBasis`,
  `TauCeti.Manifold.exists_hilbertBasis_laplaceBeltrami_eq_of_orientation`: oriented `ℕ`-indexed
  smooth orthonormal Laplace–Beltrami eigenbasis and identification with `laplaceEigenvalue I M`.
* `TauCeti.Manifold.eigenvalueCounting`, `TauCeti.Manifold.eigenvalueStrictCounting`,
  `TauCeti.Manifold.laplaceEigenvalueCounting`,
  `TauCeti.Manifold.laplaceEigenvalueStrictCounting`: Weyl eigenvalue counting primitives.

## References

* Yuval Zelig, Shai Dekel, *Numerical Methods For PDEs Over Manifolds Using Spectral Physics
  Informed Neural Networks*, arXiv:2302.05322 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

namespace TauCeti.Manifold

/-! ### Section 1: Canonical `L²` Bridge for Zero-Forms and Infinite-Dimensionality -/

section ZeroFormHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def zeroFormToContinuousMap (α : SmoothForm I M ℝ 0) : C(M, ℝ) :=
  ⟨fun x ↦ α.val x 0,
    (isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)).continuous⟩

@[simp]
private lemma zeroFormToContinuousMap_apply (α : SmoothForm I M ℝ 0) (x : M) :
    zeroFormToContinuousMap α x = α.val x 0 := (rfl)

private lemma zeroFormToContinuousMap_ofFunction (f : C^∞⟮I, M; ℝ⟯) :
    zeroFormToContinuousMap (SmoothForm.ofFunction f) = ContinuousMap.ofClass f := by
  ext x
  exact congrFun (SmoothForm.ofFunction_apply_zero f) x

end ZeroFormHelpers

section L2Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {m : ℕ} [NeZero m]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NeZero m] in
/-- Integral formula for the `L²` inner product of smooth `0`-forms on a compact oriented
Riemannian manifold. -/
theorem hodgeInner_zero_eq_integral (o : Manifold.Orientation I M (Fin m))
    (α β : SmoothForm I M ℝ 0) :
    hodgeInner o α β = ∫ x, (α.val x 0) * (β.val x 0) ∂riemannianVolume I M := by
  rw [hodgeInner_def]
  have hpt : ∀ x,
      alternatingFormInner (TangentSpace I x) 0 (α.val x) (β.val x) = α.val x 0 * β.val x 0 := by
    intro x
    let _ : Unique (Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I x))) 0) :=
      ⟨⟨⟨∅, by simp⟩⟩, fun s ↦ Subtype.ext (Finset.card_eq_zero.mp s.property)⟩
    rw [alternatingFormInner_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x))]
    change ∑ _ : Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I x))) 0, _ = _
    rw [Fintype.sum_unique]
    congr 1 <;> (congr 1; ext i; exact i.elim0)
  simp_rw [hpt]
  have hα : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ α.val x 0) :=
    isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)
  have hβ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ β.val x 0) :=
    isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction β.val ▸ β.isSmoothForm)
  exact integralTopForm_smul_riemannianVolumeForm o (hα.continuous.mul hβ.continuous)
    (HasCompactSupport.of_compactSpace _)

private def preHodgeL2ToLpLinear (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m) :
    PreHodgeL2 o h0m →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M) where
  toFun u := ContinuousMap.toLp 2 (riemannianVolume I M) ℝ
    (zeroFormToContinuousMap (ofPreHodgeL2 o h0m u))
  map_add' u v := by
    rw [← map_add]
    congr 1
    ext x
    simp [map_add]
  map_smul' r u := by
    rw [← map_smul]
    congr 1
    ext x
    simp [map_smul]

omit [T2Space M] in
private lemma norm_preHodgeL2ToLpLinear (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m)
    (u : PreHodgeL2 o h0m) :
    ‖preHodgeL2ToLpLinear o h0m u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, preHodgeL2ToLpLinear, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.inner_toLp]
  simp only [zeroFormToContinuousMap_apply, conj_trivial]
  obtain ⟨α, rfl⟩ := (toPreHodgeL2 o h0m).surjective u
  rw [ofPreHodgeL2_toPreHodgeL2, inner_toPreHodgeL2, hodgeInner_zero_eq_integral]

private def preHodgeL2ToCompl (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m) :
    PreHodgeL2 o h0m →ₗ[ℝ] HodgeL2 o h0m where
  toFun := ((↑) : PreHodgeL2 o h0m → HodgeL2 o h0m)
  map_add' := UniformSpace.Completion.coe_add
  map_smul' := UniformSpace.Completion.coe_smul

omit [T2Space M] in
private lemma norm_preHodgeL2ToLpLinear_le
    (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m) (u : PreHodgeL2 o h0m) :
    ‖preHodgeL2ToLpLinear o h0m u‖ ≤ 1 * ‖preHodgeL2ToCompl o h0m u‖ := by
  change ‖preHodgeL2ToLpLinear o h0m u‖ ≤ 1 * ‖(u : HodgeL2 o h0m)‖
  rw [one_mul, norm_preHodgeL2ToLpLinear, UniformSpace.Completion.norm_coe]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [NeZero m] in
private lemma denseRange_preHodgeL2ToLpLinear
    (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m) :
    DenseRange (preHodgeL2ToLpLinear o h0m) := by
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  let T : C(M, ℝ) →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
    ContinuousMap.toLp 2 (riemannianVolume I M) ℝ
  have hT_dense : DenseRange T :=
    ContinuousMap.toLp_denseRange ℝ (riemannianVolume I M) (p := 2) ℝ (by norm_num)
  rw [Metric.denseRange_iff]
  intro v ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hT_dense v (ε / 2) (half_pos hε)
  let δ : ℝ := (ε / 2) / (‖T‖ + 1)
  have hδ_pos : 0 < δ := div_pos (half_pos hε) (by positivity)
  obtain ⟨g, hg, _⟩ :=
    f.continuous.exists_contMDiff_approx I (⊤ : ℕ∞) continuous_const (fun _ ↦ hδ_pos)
  let gC : C(M, ℝ) := ContinuousMap.ofClass g
  have hg_norm : ‖gC - f‖ ≤ δ := by
    rw [ContinuousMap.norm_le _ hδ_pos.le]
    intro x
    exact (hg x).le
  have hTg : ‖T gC - T f‖ < ε / 2 := by
    calc ‖T gC - T f‖ = ‖T (gC - f)‖ := by rw [← map_sub]
      _ ≤ ‖T‖ * ‖gC - f‖ := T.le_opNorm _
      _ ≤ ‖T‖ * δ := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg T)
      _ < (‖T‖ + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one ‖T‖) hδ_pos
      _ = ε / 2 := by dsimp [δ]; field_simp
  refine ⟨toPreHodgeL2 o h0m (SmoothForm.ofFunction g), ?_⟩
  have heq : preHodgeL2ToLpLinear o h0m (toPreHodgeL2 o h0m (SmoothForm.ofFunction g)) =
      T gC := by
    simp only [preHodgeL2ToLpLinear, LinearMap.coe_mk, AddHom.coe_mk, ofPreHodgeL2_toPreHodgeL2,
      zeroFormToContinuousMap_ofFunction, T, gC]
  rw [heq, dist_eq_norm]
  have htri : ‖v - T gC‖ ≤ ‖v - T f‖ + ‖T f - T gC‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hTf : ‖v - T f‖ < ε / 2 := by simpa only [dist_eq_norm] using hf
  rw [norm_sub_rev (T f)] at htri
  linarith

/-- Canonical linear isometry equivalence identifying `HodgeL2 o h0m` (the Hilbert completion of
smooth `0`-forms) with `Lp ℝ 2 (riemannianVolume I M)`. -/
def hodgeL2ZeroEquivLp (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m) :
    HodgeL2 o h0m ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  let F : HodgeL2 o h0m →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
    (preHodgeL2ToLpLinear o h0m).extendOfNorm (preHodgeL2ToCompl o h0m)
  have hF_norm : ∀ w : HodgeL2 o h0m, ‖F w‖ = ‖w‖ := fun w ↦ by
    refine UniformSpace.Completion.denseRange_coe.induction_on w
      (isClosed_eq F.continuous.norm continuous_norm) fun u ↦ ?_
    change ‖F (u : HodgeL2 o h0m)‖ = ‖(u : HodgeL2 o h0m)‖
    have hFu : F (u : HodgeL2 o h0m) = preHodgeL2ToLpLinear o h0m u :=
      LinearMap.extendOfNorm_eq UniformSpace.Completion.denseRange_coe
        ⟨1, norm_preHodgeL2ToLpLinear_le o h0m⟩ u
    rw [hFu, norm_preHodgeL2ToLpLinear, UniformSpace.Completion.norm_coe]
  let Fli : HodgeL2 o h0m →ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
    { toLinearMap := F.toLinearMap
      norm_map' := hF_norm }
  have hF_surj : Function.Surjective F := by
    have hclosed : IsClosed (Set.range F) := Fli.isometry.isClosedEmbedding.isClosed_range
    have hdense : DenseRange F := by
      refine (denseRange_preHodgeL2ToLpLinear o h0m).mono ?_
      rintro _ ⟨u, rfl⟩
      refine ⟨(u : HodgeL2 o h0m), ?_⟩
      exact LinearMap.extendOfNorm_eq UniformSpace.Completion.denseRange_coe
        ⟨1, norm_preHodgeL2ToLpLinear_le o h0m⟩ u
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]
  { toLinearEquiv := LinearEquiv.ofBijective F.toLinearMap ⟨Fli.injective, hF_surj⟩
    norm_map' := hF_norm }

@[simp]
theorem hodgeL2ZeroEquivLp_toH (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m)
    (α : SmoothForm I M ℝ 0) :
    hodgeL2ZeroEquivLp o h0m (toH o h0m α) =
      ContinuousMap.toLp 2 (riemannianVolume I M) ℝ
        ⟨fun x ↦ α.val x 0, (isSmoothForm_ofFunction_iff.1
          (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)).continuous⟩ := by
  rw [toH_apply]
  refine (LinearMap.extendOfNorm_eq UniformSpace.Completion.denseRange_coe
    ⟨1, norm_preHodgeL2ToLpLinear_le o h0m⟩ (toPreHodgeL2 o h0m α)).trans ?_
  simp only [preHodgeL2ToLpLinear, LinearMap.coe_mk, AddHom.coe_mk, ofPreHodgeL2_toPreHodgeL2]
  congr 1

theorem hodgeL2ZeroEquivLp_toH_ofFunction (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m)
    (f : C^∞⟮I, M; ℝ⟯) :
    hodgeL2ZeroEquivLp o h0m (toH o h0m (SmoothForm.ofFunction f)) =
      ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (ContinuousMap.ofClass f) := by
  rw [hodgeL2ZeroEquivLp_toH]
  congr 1
  ext x
  exact congrFun (SmoothForm.ofFunction_apply_zero f) x

theorem hodgeL2ZeroEquivLp_ae_eq (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m)
    (α : SmoothForm I M ℝ 0) :
    hodgeL2ZeroEquivLp o h0m (toH o h0m α) =ᵐ[riemannianVolume I M] fun x ↦ α.val x 0 := by
  rw [hodgeL2ZeroEquivLp_toH]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) _ _

end L2Bridge

section InfiniteDimLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
/-- Construct pairwise disjoint nonempty open subsets of finite measure inside a nonempty open
set `Ω : Opens M` in positive dimension. -/
theorem exists_pairwise_disjoint_open_in_opens
    (hdim : 0 < Module.finrank ℝ E) {Ω : Opens M} (hne : (Ω : Set M).Nonempty) :
    ∃ A : ℕ → Set M, (∀ k, IsOpen (A k)) ∧ (∀ k, A k ⊆ (Ω : Set M)) ∧
      (∀ k, (A k).Nonempty) ∧ Pairwise (Disjoint on A) ∧
      (∀ k, riemannianVolume I M (A k) < (∞ : ℝ≥0∞)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  let e := extChartAt I x₀
  have hU_open : IsOpen (e.target ∩ e.symm ⁻¹' (Ω : Set M)) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) Ω.isOpen
  have hx₀_mem : e x₀ ∈ e.target ∩ e.symm ⁻¹' (Ω : Set M) :=
    ⟨mem_extChartAt_target x₀,
      by simpa only [mem_preimage, e.left_inv (mem_extChartAt_source x₀)] using hx₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open (e x₀) hx₀_mem
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : E := (‖v₀‖⁻¹) • v₀
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀
  let c : ℕ → E := fun k ↦ e x₀ + (r / ((k : ℝ) + 2)) • v
  let rad : ℕ → ℝ := fun k ↦ r / (4 * ((k : ℝ) + 2) * ((k : ℝ) + 3))
  have hrad_pos : ∀ k, 0 < rad k := fun k ↦ div_pos hr_pos (by positivity)
  let B : ℕ → Set E := fun k ↦ Metric.ball (c k) (rad k)
  have hB_sub : ∀ k,
      Metric.closedBall (c k) (rad k) ⊆ e.target ∩ e.symm ⁻¹' (Ω : Set M) := by
    intro k z hz
    rw [Metric.mem_closedBall] at hz
    have hck : dist (c k) (e x₀) = r / ((k : ℝ) + 2) := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg]
      positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk3 : (1 : ℝ) < (k : ℝ) + 3 := by linarith
    have hrad_le : rad k ≤ r / (2 * ((k : ℝ) + 2)) := by
      dsimp [rad]
      exact div_le_div_of_nonneg_left hr_pos.le (by positivity) (by nlinarith)
    have hsum_eq : r / (2 * ((k : ℝ) + 2)) + r / ((k : ℝ) + 2) =
        (3 / 2) * (r / ((k : ℝ) + 2)) := by
      have hne0 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne0]
      ring
    have hdiv_le : r / ((k : ℝ) + 2) ≤ r / 2 :=
      div_le_div_of_nonneg_left hr_pos.le zero_lt_two (by linarith)
    have hlt : dist z (e x₀) < r := by
      calc dist z (e x₀) ≤ dist z (c k) + dist (c k) (e x₀) := dist_triangle z (c k) (e x₀)
        _ ≤ rad k + r / ((k : ℝ) + 2) := add_le_add hz hck.le
        _ ≤ r / (2 * ((k : ℝ) + 2)) + r / ((k : ℝ) + 2) := add_le_add hrad_le le_rfl
        _ = (3 / 2) * (r / ((k : ℝ) + 2)) := hsum_eq
        _ ≤ (3 / 2) * (r / 2) := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ < r := by linarith
    exact hr_sub (Metric.mem_ball.mpr hlt)
  have hB_disj_lt : ∀ j k : ℕ, j < k → Disjoint (B j) (B k) := by
    intro j k hlt
    rw [Set.disjoint_left]
    intro z hzj hzk
    rw [Metric.mem_ball] at hzj hzk
    have hjk_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    have hdiff_c : dist (c j) (c k) = r / ((j : ℝ) + 2) - r / ((k : ℝ) + 2) := by
      have hsub : c j - c k = (r / ((j : ℝ) + 2) - r / ((k : ℝ) + 2)) • v := by
        dsimp only [c]; rw [add_sub_add_left_eq_sub, ← sub_smul]
      have hpos_diff : 0 ≤ r / ((j : ℝ) + 2) - r / ((k : ℝ) + 2) := by
        rw [sub_nonneg]
        exact div_le_div_of_nonneg_left hr_pos.le (by positivity) (by linarith)
      rw [dist_eq_norm, hsub, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg hpos_diff]
    have htri : dist (c j) (c k) < rad j + rad k := by
      calc dist (c j) (c k) ≤ dist (c j) z + dist z (c k) := dist_triangle (c j) z (c k)
        _ = dist z (c j) + dist z (c k) := by rw [dist_comm (c j) z]
        _ < rad j + rad k := add_lt_add hzj hzk
    have hlow : r / (((j : ℝ) + 2) * ((j : ℝ) + 3)) ≤ dist (c j) (c k) := by
      rw [hdiff_c]
      have hdiv : r / ((k : ℝ) + 2) ≤ r / ((j : ℝ) + 3) :=
        div_le_div_of_nonneg_left hr_pos.le (by positivity) (by linarith)
      have hid : r / ((j : ℝ) + 2) - r / ((j : ℝ) + 3) =
          r / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
        have h1 : (j : ℝ) + 2 ≠ 0 := by positivity
        have h2 : (j : ℝ) + 3 ≠ 0 := by positivity
        field_simp [h1, h2]
        ring
      linarith
    have h1 : 0 < ((j : ℝ) + 2) * ((j : ℝ) + 3) := by positivity
    have h2 : ((j : ℝ) + 2) * ((j : ℝ) + 3) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by nlinarith
    have hradk : rad k ≤ rad j := by
      dsimp [rad]
      rw [show 4 * ((k : ℝ) + 2) * ((k : ℝ) + 3) = 4 * (((k : ℝ) + 2) * ((k : ℝ) + 3)) by ring,
        show 4 * ((j : ℝ) + 2) * ((j : ℝ) + 3) = 4 * (((j : ℝ) + 2) * ((j : ℝ) + 3)) by ring]
      exact div_le_div_of_nonneg_left hr_pos.le (by positivity) (by linarith)
    have h2radj : 2 * rad j = r / (2 * (((j : ℝ) + 2) * ((j : ℝ) + 3))) := by
      have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
      have hj3 : (j : ℝ) + 3 ≠ 0 := by positivity
      dsimp [rad]
      field_simp [hj2, hj3]
      ring
    have hhalf : r / (2 * (((j : ℝ) + 2) * ((j : ℝ) + 3))) <
        r / (((j : ℝ) + 2) * ((j : ℝ) + 3)) :=
      div_lt_div_of_pos_left hr_pos h1 (by linarith)
    linarith
  have hB_disj : Pairwise (Disjoint on B) := fun j k hjk ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hB_disj_lt j k hlt
    · exact absurd rfl hjk
    · exact (hB_disj_lt k j hgt).symm
  let A : ℕ → Set M := fun k ↦ (extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' B k
  have hA_open : ∀ k, IsOpen (A k) := fun k ↦ by
    simpa only [A, extChartAt_source] using isOpen_extChartAt_preimage x₀ Metric.isOpen_ball
  refine ⟨A, hA_open, fun k x hx ↦ ?_, fun k ↦ ?_,
    fun j k hjk ↦ (hB_disj hjk).preimage (extChartAt I x₀) |>.mono
      inter_subset_right inter_subset_right,
    fun k ↦ ?_⟩
  · have hmem := (hB_sub k (Metric.ball_subset_closedBall hx.2)).2
    rw [mem_preimage] at hmem
    rwa [← (extChartAt I x₀).left_inv hx.1]
  · have hck_tgt : c k ∈ (extChartAt I x₀).target :=
      (hB_sub k (Metric.mem_closedBall_self (hrad_pos k).le)).1
    refine ⟨(extChartAt I x₀).symm (c k), (extChartAt I x₀).map_target hck_tgt, ?_⟩
    rw [mem_preimage, (extChartAt I x₀).right_inv hck_tgt]
    exact Metric.mem_ball_self (hrad_pos k)
  · let K : Set M := e.symm '' Metric.closedBall (c k) (rad k)
    have hK_comp : IsCompact K := (isCompact_closedBall (c k) (rad k)).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono fun z hz ↦ (hB_sub k hz).1)
    have hAK : A k ⊆ K := fun x hx ↦ ⟨e x, Metric.ball_subset_closedBall hx.2, e.left_inv hx.1⟩
    exact (measure_mono hAK).trans_lt hK_comp.measure_lt_top

omit [T2Space M] in
/-- On any boundaryless Hausdorff smooth Riemannian manifold of positive dimension, the space
`Lp ℝ 2 ((riemannianVolume I M).restrict Ω)` on a nonempty open set `Ω` is infinite-dimensional. -/
theorem not_finiteDimensional_Lp_restrict_riemannianVolume
    (hdim : 0 < Module.finrank ℝ E) {Ω : Opens M} (hne : (Ω : Set M).Nonempty) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) := by
  obtain ⟨A, hA_open, hA_sub, hA_ne, hA_disj, hA_lt⟩ :=
    exists_pairwise_disjoint_open_in_opens (I := I) hdim hne
  let μΩ := (riemannianVolume I M).restrict (Ω : Set M)
  have hA_pos : ∀ k, 0 < μΩ (A k) := fun k ↦ by
    rw [Measure.restrict_apply (hA_open k).measurableSet, inter_eq_left.mpr (hA_sub k)]
    exact (hA_open k).measure_pos (riemannianVolume I M) (hA_ne k)
  have hA_lt' : ∀ k, μΩ (A k) < (∞ : ℝ≥0∞) := fun k ↦ by
    rw [Measure.restrict_apply (hA_open k).measurableSet, inter_eq_left.mpr (hA_sub k)]
    exact hA_lt k
  let f : ℕ → Lp ℝ 2 μΩ := fun k ↦
    indicatorConstLp 2 (hA_open k).measurableSet (hA_lt' k).ne (1 : ℝ)
  have hf_norm : ∀ k, ‖f k‖ = (μΩ (A k)).toReal ^ (1 / 2 : ℝ) := fun k ↦ by
    simp [f, norm_indicatorConstLp, Measure.real_def]
  have hf_pos : ∀ k, 0 < ‖f k‖ := fun k ↦ by
    rw [hf_norm k]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (hA_pos k).ne' (hA_lt' k).ne) _
  have hf_orth : Pairwise (fun j k ↦ ⟪f j, f k⟫_ℝ = 0) := by
    intro j k hjk
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have hj_ae : (f j : M → ℝ) =ᵐ[μΩ] (A j).indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hk_ae : (f k : M → ℝ) =ᵐ[μΩ] (A k).indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [hj_ae, hk_ae] with x hxj hxk
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hxj, hxk]
    by_cases hmem : x ∈ A j
    · have hnot : x ∉ A k := (Set.disjoint_left.mp (hA_disj hjk)) hmem
      simp [hmem, hnot]
    · simp [hmem]
  let g : ℕ → Lp ℝ 2 μΩ := fun k ↦ (‖f k‖)⁻¹ • f k
  have hg_ortho : Orthonormal ℝ g := by
    rw [orthonormal_iff_ite]
    intro j k
    split_ifs with h
    · subst h
      rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hf_pos j).ne',
        one_pow]
    · rw [inner_smul_left, inner_smul_right, conj_trivial, hf_orth h, mul_zero, mul_zero]
  intro hfin
  have hfinN : Finite ℕ := hg_ortho.linearIndependent.finite
  exact not_finite ℕ

omit [T2Space M] in
/-- On any nonempty boundaryless Hausdorff smooth Riemannian manifold of positive dimension,
`Lp ℝ 2 (riemannianVolume I M)` is infinite-dimensional. -/
theorem not_finiteDimensional_Lp_riemannianVolume [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M)) := by
  have h := not_finiteDimensional_Lp_restrict_riemannianVolume (I := I) (Ω := (⊤ : Opens M))
    hdim Set.univ_nonempty
  rwa [Opens.coe_top, Measure.restrict_univ] at h

end InfiniteDimLp

/-! ### Section 2: Oriented Closed Riemannian Manifold Eigenbasis -/

section OrientedEigenbasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Nonempty M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [Nonempty M] [T2Space M] [CompactSpace M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Convert a smooth `0`-form eigenform of `hodgeLaplacian` into a smooth scalar eigenfunction of
`laplaceBeltrami`. -/
theorem smoothForm_zero_eigen_to_fun
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m)
    (α : SmoothForm I M ℝ 0) (lam : ℝ)
    (hα_lap : SmoothForm.hodgeLaplacian o h0m α = lam • α) :
    let φ : M → ℝ := fun x ↦ α.val x 0
    ContMDiff I 𝓘(ℝ) ∞ φ ∧ ∀ x : M, laplaceBeltrami I φ x = -lam * φ x := by
  intro φ
  have hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ :=
    isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)
  refine ⟨hφ_sm, fun x ↦ ?_⟩
  have h1 := congrFun (SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o h0m α) x
  have h2 := congrArg (fun γ : SmoothForm I M ℝ 0 ↦ γ.val x 0) hα_lap
  have h3 := congrFun (congrArg DFunLike.coe h1) (0 : Fin 0 → TangentSpace I x)
  simp only [RoughForm.ofFunction_apply, Pi.neg_apply] at h2 h3
  have h4 : -laplaceBeltrami I φ x = lam * φ x := h3.symm.trans h2
  linarith

/-- Finiteness of sublevel sets for eigenvalues of a diagonal compact operator on an
orthonormal basis. -/
theorem finite_setOf_le_of_compact_diag
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {s : Type*} (b : HilbertBasis s ℝ H') (S : H' →L[ℝ] H') (hS : IsCompactOperator S)
    (f : s → ℝ) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hSx : ∀ x, S (b x) = (f x + 1)⁻¹ • b x) (R : ℝ) :
    {x : s | f x ≤ R}.Finite := by
  have hδ : 0 < (max R 0 + 1)⁻¹ := inv_pos.mpr (by positivity)
  refine (hS.finite_setOf_le_norm_of_orthonormal (T := (S : H' →ₗ[ℝ] H'))
    b.orthonormal hSx hδ).subset fun x hx ↦ ?_
  rw [mem_ofPred_eq] at hx ⊢
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (hf_nonneg x) zero_le_one))]
  exact inv_anti₀ (add_pos_of_nonneg_of_pos (hf_nonneg x) zero_lt_one)
    (add_le_add_left (hx.trans (le_max_left R 0)) 1)

/-- Enumerate an infinite type `s` into `ℕ ≃ s` so that `f ∘ e` is monotone whenever every
sublevel set `{x : s | f x ≤ R}` is finite. -/
theorem exists_equiv_monotone_of_finite_sublevel
    {s : Type*} [Infinite s] (f : s → ℝ)
    (hfin : ∀ R : ℝ, {x : s | f x ≤ R}.Finite) :
    ∃ e : ℕ ≃ s, Monotone (f ∘ e) ∧ Tendsto (f ∘ e) atTop atTop := by
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le f hfin
  exact ⟨e, he, TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin e.injective⟩

/-- Transport and reindex a Hilbert basis along `e : ℕ ≃ s` and a linear isometry equivalence. -/
theorem hilbertBasis_nat_of_isometryEquiv
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {s : Type*} (b : HilbertBasis s ℝ H₁) (e : ℕ ≃ s) (E_equiv : H₁ ≃ₗᵢ[ℝ] H₂) :
    ∃ bNat : HilbertBasis ℕ ℝ H₂, ∀ k : ℕ, bNat k = E_equiv (b (e k)) :=
  ⟨(b.mapₗᵢ E_equiv).reindex e.symm, fun k ↦ by
    rw [HilbertBasis.reindex_apply, Equiv.symm_symm, HilbertBasis.mapₗᵢ_apply]⟩

/-- **Oriented closed manifold Laplace–Beltrami eigenbasis**: on any nonempty compact boundaryless
Hausdorff smooth Riemannian manifold `(M, g)` with orientation
`o : Manifold.Orientation I M (Fin m)` and `0 < m`, `Lp ℝ 2 (riemannianVolume I M)` admits a
`ℕ`-indexed orthonormal basis `b` of smooth Laplace–Beltrami eigenfunctions `φ k`
(`Δ_g (φ k) = -(eig k) (φ k)`) with `Monotone eig`, `0 ≤ eig 0`, and
`Tendsto eig atTop atTop`. -/
theorem exists_hilbertBasis_laplaceBeltrami_of_orientation
    {m : ℕ} (hm : 0 < m) (o : Manifold.Orientation I M (Fin m)) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
      (eig : ℕ → ℝ) (φ : ℕ → M → ℝ),
      Monotone eig ∧ 0 ≤ eig 0 ∧ Tendsto eig atTop atTop ∧
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k)) ∧
      (∀ k, b k =ᵐ[riemannianVolume I M] φ k) ∧
      (∀ k x, laplaceBeltrami I (φ k) x = -(eig k) * φ k x) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have h0m : 0 + m = m := Nat.zero_add m
  let B : HodgeH1 o h0m →L[ℝ] HodgeH1 o h0m →L[ℝ] ℝ := innerSL ℝ
  have hB : IsCoercive B := ⟨1, one_pos, fun w ↦ by
    change 1 * ‖w‖ * ‖w‖ ≤ ⟪w, w⟫_ℝ
    rw [one_mul, ← sq, real_inner_self_eq_norm_sq]⟩
  have hB_symm : ∀ u v : HodgeH1 o h0m, B u v = B v u := fun u v ↦ by
    change ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ
    exact real_inner_comm v u
  let J := hodgeInc o h0m
  have hJ : IsCompactOperator J := isCompactOperator_hodgeInc o h0m
  have hJ_dense : DenseRange J := by
    refine (denseRange_toH o h0m).mono ?_
    rintro _ ⟨α, rfl⟩
    exact ⟨toV o h0m α, hodgeInc_toV o h0m α⟩
  obtain ⟨s, b, kappa, u, hb, hkappa_pos, hu_ne, hJu, heq, hsum⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hJ hJ_dense hB_symm
  have hkappa_ge_one : ∀ x : s, 1 ≤ kappa x := fun x ↦ by
    have hself : ‖u x‖ ^ 2 = kappa x * ‖J (u x)‖ ^ 2 := by
      have h1 : B (u x) (u x) = kappa x * ⟪J (u x), J (u x)⟫_ℝ := heq x (u x)
      change ⟪u x, u x⟫_ℝ = _ at h1
      rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    have hnorm_le : ‖J (u x)‖ ^ 2 ≤ ‖u x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_hodgeInc_apply_le o h0m (u x)) 2
    have hu_pos : 0 < ‖u x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hu_ne x))
    have hle : ‖u x‖ ^ 2 ≤ kappa x * ‖u x‖ ^ 2 :=
      hself.le.trans (mul_le_mul_of_nonneg_left hnorm_le (hkappa_pos x).le)
    nlinarith
  let lam : s → ℝ := fun x ↦ kappa x - 1
  have hlam_nonneg : ∀ x : s, 0 ≤ lam x := fun x ↦ sub_nonneg.mpr (hkappa_ge_one x)
  have hreg : ∀ x : s, ∃ α : SmoothForm I M ℝ 0,
      toH o h0m α = (x : HodgeL2 o h0m) ∧
      SmoothForm.hodgeLaplacian o h0m α = lam x • α := fun x ↦ by
    refine exists_smoothForm_of_weak_hodgeLaplacian_eigenform o h0m (x : HodgeL2 o h0m) (lam x)
      fun ψ ↦ ?_
    rw [← hJu x, ← hodgeDirichlet_toV_right o h0m (u x) ψ, hodgeDirichlet_apply]
    have h1 : ⟪u x, toV o h0m ψ⟫_ℝ = kappa x * ⟪J (u x), J (toV o h0m ψ)⟫_ℝ :=
      heq x (toV o h0m ψ)
    rw [h1, hodgeInc_toV]
    dsimp only [J, lam]
    ring
  choose α hα_toH hα_lap using hreg
  have hSx : ∀ x : s, hB.formSolutionOperator J (b x) = (lam x + 1)⁻¹ • b x := fun x ↦ by
    have hs1 := hsum (b x)
    have hsing : ∀ y : s, (kappa y)⁻¹ • b.repr (b x) y • b y =
        if y = x then (kappa x)⁻¹ • b x else 0 := fun y ↦ by
      rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal y x]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hsing] at hs1
    have hlam1 : lam x + 1 = kappa x := by dsimp [lam]; ring
    rw [hlam1]
    exact hs1.unique (hasSum_ite_eq x ((kappa x)⁻¹ • b x))
  have hfin : ∀ R : ℝ, {x : s | lam x ≤ R}.Finite := fun R ↦
    finite_setOf_le_of_compact_diag b (hB.formSolutionOperator J)
      (hB.isCompactOperator_formSolutionOperator hJ) lam hlam_nonneg hSx R
  have hdimE : 0 < Module.finrank ℝ E := by
    have hcard : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
    omega
  have _ : Infinite s := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have _ : Fintype s := Fintype.ofFinite s
    have _ : FiniteDimensional ℝ (HodgeL2 o h0m) :=
      Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    have _ : FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M)) :=
      (hodgeL2ZeroEquivLp o h0m).toLinearEquiv.finiteDimensional
    exact not_finiteDimensional_Lp_riemannianVolume (I := I) (M := M) hdimE ‹_›
  obtain ⟨e, he_mono, he_tendsto⟩ := exists_equiv_monotone_of_finite_sublevel lam hfin
  obtain ⟨bNat, hbNat⟩ := hilbertBasis_nat_of_isometryEquiv b e (hodgeL2ZeroEquivLp o h0m)
  refine ⟨bNat, lam ∘ e, fun k x ↦ (α (e k)).val x 0, he_mono, hlam_nonneg (e 0), he_tendsto,
    fun k ↦ (smoothForm_zero_eigen_to_fun o h0m (α (e k)) (lam (e k)) (hα_lap (e k))).1,
    fun k ↦ ?_,
    fun k x ↦ (smoothForm_zero_eigen_to_fun o h0m (α (e k)) (lam (e k)) (hα_lap (e k))).2 x⟩
  have hbk : b (e k) = ((e k : s) : HodgeL2 o h0m) := congrFun hb (e k)
  rw [hbNat k, hbk, ← hα_toH (e k)]
  exact hodgeL2ZeroEquivLp_ae_eq o h0m (α (e k))

end OrientedEigenbasis

/-! ### Section 3: Courant–Fischer Eigenvalue Identification and Counting Primitives -/

section CourantFischerAndCounting

/-- Bessel-inequality characterization equating the `k`-th Courant–Fischer variational eigenvalue
of a coercive variational eigenbasis with `eig k`. -/
theorem bessel_dirichletForm_ineq
    {V H' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (D : V →L[ℝ] V →L[ℝ] ℝ) (hD_symm : ∀ u v, D u v = D v u) (hD_nonneg : ∀ w, 0 ≤ D w w)
    (J : V →L[ℝ] H') (hJ_inj : Function.Injective J)
    (b : HilbertBasis ℕ ℝ H') (eig : ℕ → ℝ) (heig_mono : Monotone eig)
    (heig_nonneg : ∀ k, 0 ≤ eig k) (u : ℕ → V) (hJu : ∀ k, J (u k) = b k)
    (heig_eq : ∀ k (v : V), D (u k) v = eig k * ⟪b k, J v⟫_ℝ) (k : ℕ) :
    D.toBilinForm.courantFischer ((innerSL ℝ).bilinearComp J J).toBilinForm ⊤ k = eig k := by
  let M_form : BilinForm ℝ V := ((innerSL ℝ).bilinearComp J J).toBilinForm
  have hM_pos : M_form.IsPosDefOn ⊤ := fun w _ hwne ↦ by
    change 0 < ⟪J w, J w⟫_ℝ
    exact real_inner_self_pos.mpr fun h0 ↦ hwne (hJ_inj (h0.trans (map_zero J).symm))
  have hD_nn : D.toBilinForm.IsNonnegOn ⊤ := fun w _ ↦ hD_nonneg w
  have hbdd := LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg hD_nn hM_pos k
  let g : Fin (k + 1) → V := fun j ↦ u j.val
  have hg_li : LinearIndependent ℝ g := by
    have hJb : LinearIndependent ℝ (fun j : Fin (k + 1) ↦ b j.val) :=
      b.orthonormal.linearIndependent.comp Fin.val Fin.val_injective
    refine LinearIndependent.of_comp J.toLinearMap ?_
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, g, hJu] using hJb
  let W := Submodule.span ℝ (Set.range g)
  have _ : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range g)
  have hDim : Module.finrank ℝ W = k + 1 := by
    rw [finrank_span_eq_card hg_li, Fintype.card_fin]
  have hcf_ne : (D.toBilinForm.courantFischerSet M_form ⊤ k).Nonempty :=
    ⟨_, W, ⟨le_top, ‹_›, hDim⟩, rfl⟩
  apply le_antisymm
  · refine LinearMap.BilinForm.courantFischer_le_of_subspace le_top hDim hM_pos hbdd
      fun w hw ↦ ?_
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    have hM_sum : M_form (∑ j : Fin (k + 1), c j • g j) (∑ j : Fin (k + 1), c j • g j) =
        ∑ j : Fin (k + 1), c j ^ 2 := by
      change ⟪J (∑ j, c j • u j.val), J (∑ j, c j • u j.val)⟫_ℝ = _
      simp only [map_sum, map_smul, hJu, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        conj_trivial, orthonormal_iff_ite.mp b.orthonormal, Fin.val_inj, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq]
    have hD_sum : D.toBilinForm (∑ j : Fin (k + 1), c j • g j)
        (∑ j : Fin (k + 1), c j • g j) =
        ∑ j : Fin (k + 1), eig j.val * c j ^ 2 := by
      change D (∑ j, c j • u j.val) (∑ j, c j • u j.val) = _
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, heig_eq, hJu,
        orthonormal_iff_ite.mp b.orthonormal, Fin.val_inj, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hD_sum, hM_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (heig_mono (Nat.lt_succ_iff.mp j.isLt)) (sq_nonneg (c j))
  · refine LinearMap.BilinForm.le_courantFischer_of_forall_ortho_le hM_pos hcf_ne
      (fun j : Fin k ↦ u j.val) fun w _ horth_fin ↦ ?_
    have horth : ∀ j : ℕ, j < k → ⟪b j, J w⟫_ℝ = 0 := fun j hj ↦ by
      have h1 := horth_fin ⟨j, hj⟩
      change ⟪J (u j), J w⟫_ℝ = 0 at h1
      rwa [hJu j] at h1
    have hbessel : ∀ N : ℕ, ∑ j ∈ Finset.range N, eig j * ⟪b j, J w⟫_ℝ ^ 2 ≤ D w w := by
      intro N
      let sN : V := ∑ j ∈ Finset.range N, ⟪b j, J w⟫_ℝ • u j
      have h0 : 0 ≤ D (w - sN) (w - sN) := hD_nonneg (w - sN)
      have hDsN1 : D w sN = ∑ j ∈ Finset.range N, eig j * ⟪b j, J w⟫_ℝ ^ 2 := by
        rw [hD_symm]
        simp only [sN, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, heig_eq]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hDsN2 : D sN sN = ∑ j ∈ Finset.range N, eig j * ⟪b j, J w⟫_ℝ ^ 2 := by
        simp only [sN, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, heig_eq, hJu,
          orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [hj]
        ring
      have hexp : D (w - sN) (w - sN) = D w w - 2 * D w sN + D sN sN := by
        simp only [map_sub, sub_apply]
        rw [hD_symm sN w]
        ring
      linarith
    have hparseval : HasSum (fun j : ℕ ↦ (⟪b j, J w⟫_ℝ) ^ 2) (‖J w‖ ^ 2) := by
      have h0 : HasSum (fun i ↦ ⟪J w, b i⟫_ℝ * ⟪b i, J w⟫_ℝ) ⟪J w, J w⟫_ℝ :=
        b.hasSum_inner_mul_inner (J w) (J w)
      rw [real_inner_self_eq_norm_sq] at h0
      exact h0.congr_fun fun j ↦ by
        rw [real_inner_comm (b j) (J w), ← sq]
    have htail_ge : ∀ N ≥ k, eig k * ∑ j ∈ Finset.range N, ⟪b j, J w⟫_ℝ ^ 2 ≤ D w w := by
      intro N hNk
      have hsum_eq : ∑ j ∈ Finset.range N, ⟪b j, J w⟫_ℝ ^ 2 =
          ∑ j ∈ Finset.Ico k N, ⟪b j, J w⟫_ℝ ^ 2 := by
        rw [← Finset.sum_range_add_sum_Ico _ hNk, Finset.sum_eq_zero (fun j hj ↦ by
          rw [horth j (Finset.mem_range.mp hj), zero_pow two_ne_zero]), zero_add]
      have hsum_eig : eig k * ∑ j ∈ Finset.Ico k N, ⟪b j, J w⟫_ℝ ^ 2 ≤
          ∑ j ∈ Finset.Ico k N, eig j * ⟪b j, J w⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact mul_le_mul_of_nonneg_right (heig_mono (Finset.mem_Ico.mp hj).1) (sq_nonneg _)
      have hsub_le : ∑ j ∈ Finset.Ico k N, eig j * ⟪b j, J w⟫_ℝ ^ 2 ≤
          ∑ j ∈ Finset.range N, eig j * ⟪b j, J w⟫_ℝ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
          fun j _ _ ↦ mul_nonneg (heig_nonneg j) (sq_nonneg _)
      calc eig k * ∑ j ∈ Finset.range N, ⟪b j, J w⟫_ℝ ^ 2
          = eig k * ∑ j ∈ Finset.Ico k N, ⟪b j, J w⟫_ℝ ^ 2 := by rw [hsum_eq]
        _ ≤ ∑ j ∈ Finset.Ico k N, eig j * ⟪b j, J w⟫_ℝ ^ 2 := hsum_eig
        _ ≤ ∑ j ∈ Finset.range N, eig j * ⟪b j, J w⟫_ℝ ^ 2 := hsub_le
        _ ≤ D w w := hbessel N
    have htend : Tendsto (fun N ↦ eig k * ∑ j ∈ Finset.range N, ⟪b j, J w⟫_ℝ ^ 2)
        atTop (𝓝 (eig k * ‖J w‖ ^ 2)) :=
      ((hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ sq_nonneg _) (‖J w‖ ^ 2)).mp
        hparseval).const_mul (eig k)
    have henergy : eig k * ‖J w‖ ^ 2 ≤ D w w :=
      le_of_tendsto htend (Filter.eventually_atTop.2 ⟨k, htail_ge⟩)
    rw [← real_inner_self_eq_norm_sq] at henergy
    exact henergy

section EigenvalueId

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Courant–Fischer eigenvalue identification**: for any `ℕ`-indexed orthonormal basis `b`
of `Lp ℝ 2 (riemannianVolume I M)` represented by smooth Laplace–Beltrami eigenfunctions `φ k`
with `Δ_g (φ k) = -(eig k) (φ k)` and `Monotone eig`, the `k`-th eigenvalue `eig k` equals
`laplaceEigenvalue I M k`. -/
theorem laplaceEigenvalue_eq_of_hilbertBasis
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
    (eig : ℕ → ℝ) (φ : ℕ → M → ℝ)
    (heig_mono : Monotone eig)
    (hφ_sm : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k))
    (hb_ae : ∀ k, b k =ᵐ[riemannianVolume I M] φ k)
    (hφ_eig : ∀ k x, laplaceBeltrami I (φ k) x = -(eig k) * φ k x) :
    ∀ k, eig k = laplaceEigenvalue I M k := by
  let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  let ψ : ℕ → C^∞⟮I, M; ℝ⟯ := fun k ↦ ⟨φ k, hφ_sm k⟩
  let u : ℕ → SobolevH1 I M := fun k ↦ SobolevH1.ofSmooth (ψ k)
  have hJu : ∀ k, SobolevH1.toLp (u k) = b k := fun k ↦ by
    apply Lp.ext
    filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq (ψ k), hb_ae k] with x hx1 hx2
    exact hx1.trans hx2.symm
  have heig_eq : ∀ k (v : SobolevH1 I M),
      SobolevH1.dirichletForm (u k) v = eig k * ⟪b k, SobolevH1.toLp v⟫_ℝ := fun k v ↦ by
    dsimp only [u]
    rw [SobolevH1.dirichletForm_comm, SobolevH1.dirichletForm_ofSmooth_right]
    have hψ_coe : (ψ k : M → ℝ) = φ k := rfl
    have hpt : ∀ x, SobolevH1.toLp v x * -laplaceBeltrami I (ψ k : M → ℝ) x =
        eig k * (φ k x * SobolevH1.toLp v x) := fun x ↦ by
      rw [hψ_coe, hφ_eig k x]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, real_inner_comm]
    congr 1
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    refine integral_congr_ae ?_
    filter_upwards [hb_ae k] with x hx
    rw [hx]
  have heig_nn : ∀ k, 0 ≤ eig k := fun k ↦ by
    have h0 := SobolevH1.dirichletForm_self_nonneg (u k)
    rw [heig_eq k (u k), hJu k, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one k,
      one_pow, mul_one] at h0
    exact h0
  have hM_eq : ((innerSL ℝ).bilinearComp (SobolevH1.toLp (I := I) (M := M))
      (SobolevH1.toLp (I := I) (M := M))).toBilinForm =
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm := by
    ext w v
    exact (SobolevH1.massForm_apply w v).symm
  intro k
  rw [laplaceEigenvalue_def, ← hM_eq]
  exact (bessel_dirichletForm_ineq SobolevH1.dirichletForm SobolevH1.dirichletForm_comm
    SobolevH1.dirichletForm_self_nonneg SobolevH1.toLp SobolevH1.toLp_injective b eig heig_mono
    heig_nn u hJu heig_eq k).symm

/-- Oriented closed-manifold eigenbasis theorem with `eig k = laplaceEigenvalue I M k`. -/
theorem exists_hilbertBasis_laplaceBeltrami_eq_of_orientation [Nonempty M]
    {m : ℕ} (hm : 0 < m) (o : Manifold.Orientation I M (Fin m)) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
      (φ : ℕ → M → ℝ),
      Tendsto (laplaceEigenvalue I M) atTop atTop ∧
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k)) ∧
      (∀ k, b k =ᵐ[riemannianVolume I M] φ k) ∧
      (∀ k x, laplaceBeltrami I (φ k) x = -(laplaceEigenvalue I M k) * φ k x) := by
  obtain ⟨b, eig, φ, heig_mono, _, heig_tend, hφ_sm, hb_ae, hφ_eig⟩ :=
    exists_hilbertBasis_laplaceBeltrami_of_orientation hm o
  have heq := laplaceEigenvalue_eq_of_hilbertBasis b eig φ heig_mono hφ_sm hb_ae hφ_eig
  have heig_fun : eig = laplaceEigenvalue I M := funext heq
  subst heig_fun
  exact ⟨b, φ, heig_tend, hφ_sm, hb_ae, hφ_eig⟩

end EigenvalueId

/-- Non-strict Weyl eigenvalue counting function `#{k : ℕ | eig k ≤ Λ}` of a sequence
`eig : ℕ → ℝ`. -/
def eigenvalueCounting (eig : ℕ → ℝ) (Λ : ℝ) : ℕ :=
  Nat.card {k : ℕ | eig k ≤ Λ}

/-- Definitional expansion of `eigenvalueCounting`. -/
theorem eigenvalueCounting_def (eig : ℕ → ℝ) (Λ : ℝ) :
    eigenvalueCounting eig Λ = Nat.card {k : ℕ | eig k ≤ Λ} := (rfl)

/-- Strict Weyl eigenvalue counting function `#{k : ℕ | eig k < Λ}` of a sequence
`eig : ℕ → ℝ`. -/
def eigenvalueStrictCounting (eig : ℕ → ℝ) (Λ : ℝ) : ℕ :=
  Nat.card {k : ℕ | eig k < Λ}

/-- Definitional expansion of `eigenvalueStrictCounting`. -/
theorem eigenvalueStrictCounting_def (eig : ℕ → ℝ) (Λ : ℝ) :
    eigenvalueStrictCounting eig Λ = Nat.card {k : ℕ | eig k < Λ} := (rfl)

section LaplaceCounting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Non-strict Weyl Laplace–Beltrami counting function `N_M(Λ) = #{k : ℕ | λ_k(M) ≤ Λ}` on a
closed Riemannian manifold `(M, g)`. -/
def laplaceEigenvalueCounting (Λ : ℝ) : ℕ :=
  eigenvalueCounting (laplaceEigenvalue I M) Λ

omit [LindelofSpace M] in
/-- Definitional expansion of `laplaceEigenvalueCounting`. -/
theorem laplaceEigenvalueCounting_def (Λ : ℝ) :
    laplaceEigenvalueCounting I M Λ = Nat.card {k : ℕ | laplaceEigenvalue I M k ≤ Λ} := (rfl)

/-- Strict Weyl Laplace–Beltrami counting function `#{k : ℕ | λ_k(M) < Λ}` on a closed Riemannian
manifold `(M, g)`. -/
def laplaceEigenvalueStrictCounting (Λ : ℝ) : ℕ :=
  eigenvalueStrictCounting (laplaceEigenvalue I M) Λ

omit [LindelofSpace M] in
/-- Definitional expansion of `laplaceEigenvalueStrictCounting`. -/
theorem laplaceEigenvalueStrictCounting_def (Λ : ℝ) :
    laplaceEigenvalueStrictCounting I M Λ = Nat.card {k : ℕ | laplaceEigenvalue I M k < Λ} := (rfl)

end LaplaceCounting

/-- Sublevel finiteness for any sequence tending to `+∞`. -/
theorem finite_setOf_le_of_tendsto_atTop {eig : ℕ → ℝ} (htend : Tendsto eig atTop atTop)
    (Λ : ℝ) : {k : ℕ | eig k ≤ Λ}.Finite := by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (Λ + 1)
  refine (Set.finite_lt_nat N).subset fun k hk ↦ ?_
  rw [mem_ofPred_eq] at hk ⊢
  by_contra! hNk
  linarith [hN k hNk]

/-- Strict sublevel finiteness for any sequence tending to `+∞`. -/
theorem finite_setOf_lt_of_tendsto_atTop {eig : ℕ → ℝ} (htend : Tendsto eig atTop atTop)
    (Λ : ℝ) : {k : ℕ | eig k < Λ}.Finite :=
  (finite_setOf_le_of_tendsto_atTop htend Λ).subset fun _ hk ↦ le_of_lt (mem_ofPred_eq.mp hk)

/-- Pointwise dominance of eigenvalue sequences reverses the Weyl counting functions. -/
theorem eigenvalueCounting_le_of_pointwise_le {eig₁ eig₂ : ℕ → ℝ} {Λ : ℝ}
    (hle : ∀ k, eig₂ k ≤ eig₁ k) (hfin : {k : ℕ | eig₂ k ≤ Λ}.Finite) :
    eigenvalueCounting eig₁ Λ ≤ eigenvalueCounting eig₂ Λ :=
  Nat.card_mono hfin fun k hk ↦ (hle k).trans hk

/-- Strict-inequality version of `eigenvalueCounting_le_of_pointwise_le`. -/
theorem eigenvalueStrictCounting_le_of_pointwise_le {eig₁ eig₂ : ℕ → ℝ} {Λ : ℝ}
    (hle : ∀ k, eig₂ k ≤ eig₁ k) (hfin : {k : ℕ | eig₂ k < Λ}.Finite) :
    eigenvalueStrictCounting eig₁ Λ ≤ eigenvalueStrictCounting eig₂ Λ :=
  Nat.card_mono hfin fun k hk ↦ lt_of_le_of_lt (hle k) (mem_ofPred_eq.mp hk)

end CourantFischerAndCounting

end TauCeti.Manifold
