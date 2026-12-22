/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.AlmostKenmotsu
public import PaperLib.Geometry.Contact.Sasakian
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Adapted `φ`-Tensors and Contact Metric Reeb Covariant Derivative

Algebraic theory of adapted `φ`-tensors on smooth almost contact metric manifolds and Blair's
fundamental identities for the canonical tensor `h = (1 / 2) 𝓛_ξ φ` on smooth contact metric
manifolds (`dη = Φ`).

## Main declarations
- `ContactGeometry.IsAdaptedPhiTensor`, `ContactGeometry.isAdaptedPhiTensor_def`,
  `ContactGeometry.isAdaptedPhiTensor_iff`: endomorphism fields `h` that are symmetric, annihilate
  `ξ`, and anticommute with `φ`.
- `ContactGeometry.IsAdaptedPhiTensor.η_apply`, `ContactGeometry.IsAdaptedPhiTensor.φ_h_φ`,
  `ContactGeometry.IsAdaptedPhiTensor.inner_φ_h`, `ContactGeometry.IsAdaptedPhiTensor.φ_h_comp_φ_h`,
  `ContactGeometry.IsAdaptedPhiTensor.trace_φ_eq_zero`,
  `ContactGeometry.IsAdaptedPhiTensor.trace_eq_zero`,
  `ContactGeometry.IsAdaptedPhiTensor.trace_φ_comp_eq_zero`: algebraic and trace consequences.
- `TauCeti.Manifold.AlmostContactMetricStructure.IsContactMetric.isAdaptedPhiTensor_hOp`,
  `TauCeti.Manifold.AlmostContactMetricStructure.IsContactMetric.covDeriv_ξ_eq`,
  `TauCeti.Manifold.AlmostContactMetricStructure.IsContactMetric.covDeriv_ξ_ξ`: on any smooth
  finite-dimensional Hausdorff contact metric manifold, `S.hOp` (which equals `(1 / 2) N^(3)` by
  `S.hOp_apply_eq_one_half_nijenhuisThree`) is an adapted `φ`-tensor, `∇_ξ ξ = 0`, and
  `∇_u ξ = -φ u - φ (h u)`.

## References

* Mehraj Ahmad Lone, Towseef Ali Wani, *Conformal Ricci solitons on generalized ($\kappa,
  \mu$)-space forms*, arXiv:2303.10159 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace ContactGeometry

section AdaptedPhiTensor

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- An endomorphism field `h` on an almost contact metric manifold `S` is **adapted to `φ`**
(matching Blair's axioms on `h = (1 / 2) 𝓛_ξ φ`) if pointwise `h` is symmetric, `h ξ = 0`, and
`h ∘ φ = -φ ∘ h`. Vanishing of `η ∘ h`, `tr h`, and `tr(φ ∘ h)` follows automatically. -/
structure IsAdaptedPhiTensor (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) : Prop where
  /-- Symmetry of `h`: `⟪h u, v⟫ = ⟪u, h v⟫`. -/
  symm : ∀ (x : M) (u v : TangentSpace I x), inner ℝ (h x u) v = inner ℝ u (h x v)
  /-- `h` annihilates the characteristic vector field `ξ`. -/
  h_ξ : ∀ x : M, h x (S.ξ x) = 0
  /-- `h` anticommutes with `φ`: `h (φ u) = -φ (h u)`. -/
  h_φ : ∀ (x : M) (u : TangentSpace I x), h x (S.φ x u) = -S.φ x (h x u)

/-- Unfolding lemma for `ContactGeometry.IsAdaptedPhiTensor`. -/
theorem isAdaptedPhiTensor_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    IsAdaptedPhiTensor S h ↔
      (∀ (x : M) (u v : TangentSpace I x), inner ℝ (h x u) v = inner ℝ u (h x v)) ∧
        (∀ x : M, h x (S.ξ x) = 0) ∧
        (∀ (x : M) (u : TangentSpace I x), h x (S.φ x u) = -S.φ x (h x u)) :=
  ⟨fun ha ↦ ⟨ha.symm, ha.h_ξ, ha.h_φ⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Unpacked characterization of `ContactGeometry.IsAdaptedPhiTensor`. -/
@[grind =]
theorem isAdaptedPhiTensor_iff {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} :
    IsAdaptedPhiTensor S h ↔
      (∀ (x : M) (u v : TangentSpace I x), inner ℝ (h x u) v = inner ℝ u (h x v)) ∧
        (∀ x : M, h x (S.ξ x) = 0) ∧
        (∀ (x : M) (u : TangentSpace I x), h x (S.φ x u) = -S.φ x (h x u)) :=
  isAdaptedPhiTensor_def S h

namespace IsAdaptedPhiTensor

section Basic

variable {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
  {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} (ha : IsAdaptedPhiTensor S h)

include ha

/-- `η(h u) = 0` follows from symmetry of `h` and `h ξ = 0`. -/
@[simp]
theorem η_apply (x : M) (u : TangentSpace I x) : S.η x (h x u) = 0 := by
  rw [← S.inner_ξ_right, ha.symm, ha.h_ξ, inner_zero_right]

/-- `φ(h(φ u)) = h u` follows from `h φ = -φ h` and `η(h u) = 0`. -/
@[simp]
theorem φ_h_φ (x : M) (u : TangentSpace I x) : S.φ x (h x (S.φ x u)) = h x u := by
  rw [ha.h_φ, map_neg, S.φ_apply_φ, ha.η_apply, zero_smul, add_zero, neg_neg]

/-- `φ ∘ h` is self-adjoint: `⟪φ(h u), v⟫ = ⟪u, φ(h v)⟫`. -/
theorem inner_φ_h (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x (h x u)) v = inner ℝ u (S.φ x (h x v)) := by
  rw [S.inner_φ_left, ha.symm, ha.h_φ, inner_neg_right, neg_neg]

/-- `(φ ∘ h)² = h²` pointwise for any adapted `φ`-tensor `h`. -/
@[simp]
theorem φ_h_comp_φ_h (x : M) :
    ((S.φ x).comp (h x)).comp ((S.φ x).comp (h x)) = (h x).comp (h x) :=
  LinearMap.ext fun u ↦ ha.φ_h_φ x (h x u)

end Basic

private def contactFlipEquiv (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x ≃ₗ[ℝ] TangentSpace I x where
  toFun u := S.φ x u + S.η x u • S.ξ x
  invFun u := -S.φ x u + S.η x u • S.ξ x
  map_add' u v := by simp only [map_add, add_smul]; abel
  map_smul' c u := by simp only [map_smul, smul_add, smul_smul, smul_eq_mul, RingHom.id_apply]
  left_inv u := by
    simp only [map_add, map_smul, S.φ_apply_φ, S.φ_ξ, S.η_φ, S.η_ξ, smul_zero, add_zero]
    module
  right_inv u := by
    simp only [map_add, map_neg, map_smul, S.φ_apply_φ, S.φ_ξ, S.η_φ, S.η_ξ, smul_zero, add_zero]
    module

private theorem contactFlipEquiv_apply (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (x : M) (u : TangentSpace I x) :
    contactFlipEquiv S x u = S.φ x u + S.η x u • S.ξ x := rfl

private theorem contactFlipEquiv_symm_apply (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (x : M) (u : TangentSpace I x) :
    (contactFlipEquiv S x).symm u = -S.φ x u + S.η x u • S.ξ x := rfl

/-- Trace of `φ` vanishes on any finite-dimensional almost contact metric manifold. -/
@[simp]
theorem trace_φ_eq_zero [FiniteDimensional ℝ E]
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (S.φ x) = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [real_inner_comm]
    exact S.inner_φ_self x (b i)

/-- Trace of an adapted `φ`-tensor `h` vanishes identically. -/
theorem trace_eq_zero {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} (ha : IsAdaptedPhiTensor S h)
    (x : M) : LinearMap.trace ℝ (TangentSpace I x) (h x) = 0 := by
  let J := contactFlipEquiv S x
  have hconj : J.conj (h x) = -h x := by
    refine LinearMap.ext fun u ↦ ?_
    rw [LinearEquiv.conj_apply_apply]
    dsimp only [J]
    simp only [contactFlipEquiv_apply, contactFlipEquiv_symm_apply, map_add, map_neg, map_smul,
      ha.h_ξ, smul_zero, add_zero, ha.h_φ, neg_neg, S.φ_apply_φ, S.η_φ, ha.η_apply, zero_smul,
      LinearMap.neg_apply]
  have htr := LinearMap.trace_conj' (h x) J
  rw [hconj, map_neg] at htr
  linarith

/-- Trace of `φ ∘ h` vanishes identically for any adapted `φ`-tensor `h`. -/
@[simp]
theorem trace_φ_comp_eq_zero {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x} (ha : IsAdaptedPhiTensor S h)
    (x : M) : LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (h x)) = 0 := by
  let J := contactFlipEquiv S x
  have hconj : J.conj ((S.φ x).comp (h x)) = -((S.φ x).comp (h x)) := by
    refine LinearMap.ext fun u ↦ ?_
    rw [LinearEquiv.conj_apply_apply]
    dsimp only [J]
    simp only [LinearMap.comp_apply, contactFlipEquiv_apply, contactFlipEquiv_symm_apply, map_add,
      map_neg, map_smul, map_zero, ha.h_ξ, smul_zero, add_zero, ha.h_φ, neg_neg, S.φ_apply_φ,
      ha.η_apply, zero_smul, LinearMap.neg_apply]
  have htr := LinearMap.trace_conj' ((S.φ x).comp (h x)) J
  rw [hconj, map_neg] at htr
  linarith

end IsAdaptedPhiTensor

end AdaptedPhiTensor

end ContactGeometry

namespace TauCeti.Manifold.AlmostContactMetricStructure.IsContactMetric

section MinimalHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem nijenhuisTwo_eq_zero {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.nijenhuisTwo Y Z x = 0 := by
  have h2 := S.isContactMetric_iff_twoDEta.mp hc
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply hZ
  have h1 := h2 hφY hZ x
  have h2' := h2 hφZ hY x
  rw [S.twoDEta_def, S.fundamentalForm_def] at h1 h2'
  simp only [S.η_φ, mvfderiv_const, zero_apply, sub_zero] at h1 h2'
  rw [S.nijenhuisTwo_def, h1, h2', real_inner_comm (S.φ x (Z x))]
  ring

end MinimalHelpers

section ContactMetricHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem extDerivPhi_eq_zero {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) : S.extDerivPhi X Y Z x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 3) M := .of_le (n := ∞) (by simp)
  have h2 := S.isContactMetric_iff_twoDEta.mp hc
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hfun : ∀ {U V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
      (fun y ↦ 2 * S.fundamentalForm y (U y) (V y)) =
        fun y ↦ mvfderiv I (fun z ↦ S.η z (V z)) y (U y) -
          mvfderiv I (fun z ↦ S.η z (U z)) y (V y) - S.η y (mlieBracket I U V y) :=
    fun hU hV ↦ funext fun y ↦ by rw [← h2 hU hV y, S.twoDEta_def]
  have hderiv : ∀ {U V W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
      2 * mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ S.η z (W z)) y (V y)) x (U x) -
          mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ S.η z (V z)) y (W y)) x (U x) -
          mvfderiv I (fun y ↦ S.η y (mlieBracket I V W y)) x (U x) := by
    intro U V W _ hV hW
    have hΦd : MDiffAt (fun y ↦ S.fundamentalForm y (V y) (W y)) x :=
      (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hV
        (S.contMDiff_φ_apply hW) : ContMDiff I 𝓘(ℝ) ∞ _).contMDiffAt.mdifferentiableAt
          (by simp)
    have hmul : 2 * mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        mvfderiv I (fun y ↦ 2 * S.fundamentalForm y (V y) (W y)) x (U x) := by
      change 2 * _ = mvfderiv I (fun y ↦ (2 : ℝ) • S.fundamentalForm y (V y) (W y)) x (U x)
      rw [mvfderiv_const_smul hΦd, smul_apply, smul_eq_mul]
    have h1 := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hW).contMDiffAt (x := x)) (by simp) (hmd hV)
    have h2' := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hV).contMDiffAt (x := x)) (by simp) (hmd hW)
    rw [hmul, hfun hV hW]
    have h3' := S.mdifferentiableAt_η_apply (contMDiff_mlieBracket hV hW) x
    change mvfderiv I (((fun y ↦ mvfderiv I (fun z ↦ S.η z (W z)) y (V y)) -
      (fun y ↦ mvfderiv I (fun z ↦ S.η z (V z)) y (W y))) -
      (fun y ↦ S.η y (mlieBracket I V W y))) x (U x) = _
    rw [mvfderiv_sub (h1.sub h2') h3', mvfderiv_sub h1 h2']; simp
  have hbrX := mvfderiv_mlieBracket (S.contMDiff_η_apply hX).contMDiffAt (by simp) (hmd hY) (hmd hZ)
  have hbrY := mvfderiv_mlieBracket (S.contMDiff_η_apply hY).contMDiffAt (by simp) (hmd hZ) (hmd hX)
  have hbrZ := mvfderiv_mlieBracket (S.contMDiff_η_apply hZ).contMDiffAt (by simp) (hmd hX) (hmd hY)
  have hjac : S.η x (mlieBracket I (mlieBracket I X Y) Z x) +
      S.η x (mlieBracket I (mlieBracket I Y Z) X x) +
      S.η x (mlieBracket I (mlieBracket I Z X) Y x) = 0 := by
    have hηj := congrArg (S.η x) (jacobi_identity_mlieBracket_apply (I := I)
      (hX.contMDiffAt.of_le (by simp)) (hY.contMDiffAt.of_le (by simp))
      (hZ.contMDiffAt.of_le (by simp)))
    rw [mlieBracket_swap_apply (V := mlieBracket I X Y) (W := Z),
      mlieBracket_swap_apply (V := mlieBracket I Y Z) (W := X),
      mlieBracket_swap_apply (V := mlieBracket I Z X) (W := Y)]
    simp only [map_add, map_neg, map_zero] at hηj ⊢; linarith
  have hXY' := h2 (contMDiff_mlieBracket hX hY) hZ x
  have hYZ' := h2 (contMDiff_mlieBracket hY hZ) hX x
  have hZX' := h2 (contMDiff_mlieBracket hZ hX) hY x
  rw [S.twoDEta_def] at hXY' hYZ' hZX'
  have hd1 := hderiv hX hY hZ; have hd2 := hderiv hY hZ hX; have hd3 := hderiv hZ hX hY
  rw [S.extDerivPhi_def]; linarith

end ContactMetricHelpers

section MainTheorems

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem hskew_ξ {S : AlmostContactMetricStructure I M} (hcm : S.IsContactMetric)
    (x : M) (u v : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M S.ξ x u) v -
      inner ℝ (leviCivitaConnection I M S.ξ x v) u = 2 * inner ℝ u (S.φ x v) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hcm' := (S.isContactMetric_iff_twoDEta.mp hcm) hX hY x
  rw [S.twoDEta_eq_covDerivEta hX hY x, S.covDerivEta_eq_inner_covDeriv_ξ X hY x,
    S.covDerivEta_eq_inner_covDeriv_ξ Y hX x, S.fundamentalForm_def] at hcm'
  linarith

/-- On a contact metric manifold, the Reeb vector field is geodesic: `∇_ξ ξ = 0`. -/
theorem covDeriv_ξ_ξ {S : AlmostContactMetricStructure I M} (hcm : S.IsContactMetric)
    (x : M) : leviCivitaConnection I M S.ξ x (S.ξ x) = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hs := hskew_ξ hcm x (S.ξ x) v
  rw [S.inner_ξ_left, S.η_φ, mul_zero, S.inner_ξ_right, S.η_covDeriv_ξ, sub_zero] at hs
  rw [inner_zero_left]
  exact hs

private theorem covDerivPhi_ξ_left {S : AlmostContactMetricStructure I M} (hcm : S.IsContactMetric)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi S.ξ Y x = 0 := by
  refine ext_inner_right ℝ fun z ↦ ?_
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have h2 := S.isContactMetric_iff_twoDEta.mp hcm
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply hZ
  have hbk := S.two_mul_inner_covDerivPhi hξ hY hZ x
  rw [extDerivPhi_eq_zero hcm hξ hφY hφZ x, extDerivPhi_eq_zero hcm hξ hY hZ x,
    S.φ_ξ, inner_zero_right, nijenhuisTwo_eq_zero hcm hY hZ x,
    h2 hφY hξ x, h2 hφZ hξ x, S.fundamentalForm_def, S.fundamentalForm_def, S.φ_ξ,
    inner_zero_right, inner_zero_right] at hbk
  ring_nf at hbk
  rw [inner_zero_left]
  linarith

private theorem hOp_apply_eq {S : AlmostContactMetricStructure I M} (hcm : S.IsContactMetric)
    (x : M) (u : TangentSpace I x) :
    S.hOp x u =
      (1 / 2 : ℝ) •
        (-leviCivitaConnection I M S.ξ x (S.φ x u) + S.φ x (leviCivitaConnection I M S.ξ x u)) := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hcov : covDerivEndo S.φ x (S.ξ x) (U x) = 0 := by
    change covDerivEndo (fun y ↦ (S.toAlmostContact y).φ) x (S.ξ x) (U x) = 0
    rw [covDerivEndo_apply (fun _ hW ↦ S.contMDiff_φ_apply hW)
      (hU.contMDiffAt.mdifferentiableAt (by simp))]
    simp only [← S.φ_def]
    rw [← S.covDerivPhi_def, covDerivPhi_ξ_left hcm hU x]
  rw [S.hOp_apply, hcov, zero_sub]

/-- On a contact metric manifold (`dη = Φ`), the canonical operator `h = (1 / 2) 𝓛_ξ φ` (`S.hOp`)
is an adapted `φ`-tensor: symmetric, annihilating `ξ`, and anticommuting with `φ`. -/
theorem isAdaptedPhiTensor_hOp {S : AlmostContactMetricStructure I M} (hcm : S.IsContactMetric) :
    ContactGeometry.IsAdaptedPhiTensor S S.hOp := by
  refine ⟨fun x u v ↦ ?_, fun x ↦ ?_, fun x u ↦ ?_⟩
  · rw [hOp_apply_eq hcm x u, hOp_apply_eq hcm x v, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      S.inner_φ_left x (leviCivitaConnection I M S.ξ x u) v,
      S.inner_φ_right x u (leviCivitaConnection I M S.ξ x v)]
    have hs1 := hskew_ξ hcm x (S.φ x u) v
    have hs2 := hskew_ξ hcm x u (S.φ x v)
    rw [S.inner_φ_φ'] at hs1
    rw [S.φ_apply_φ, inner_add_right, inner_neg_right, real_inner_smul_right,
      S.inner_ξ_right, mul_comm (S.η x v) (S.η x u)] at hs2
    rw [real_inner_comm (leviCivitaConnection I M S.ξ x v) (S.φ x u),
      real_inner_comm (leviCivitaConnection I M S.ξ x (S.φ x v)) u]
    linarith
  · rw [hOp_apply_eq hcm x (S.ξ x), S.φ_ξ, map_zero, hcm.covDeriv_ξ_ξ x, map_zero, neg_zero,
      add_zero, smul_zero]
  · have h1 := hOp_apply_eq hcm x (S.φ x u)
    have h2 := congrArg (S.φ x) (hOp_apply_eq hcm x u)
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, hcm.covDeriv_ξ_ξ x, smul_zero, add_zero] at h1
    simp only [map_smul, map_add, map_neg, S.φ_apply_φ, S.η_covDeriv_ξ, zero_smul, add_zero] at h2
    rw [h1, h2, ← smul_neg]
    congr 1; abel

/-- On a contact metric manifold (`dη = Φ`), Blair's covariant-derivative identity holds:
`∇_u ξ = -φ u - φ(h u)` where `h = S.hOp`. -/
theorem covDeriv_ξ_eq {S : AlmostContactMetricStructure I M} (hcm : S.IsContactMetric)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = -S.φ x u - S.φ x (S.hOp x u) := by
  have hsum : S.φ x (leviCivitaConnection I M S.ξ x u) +
      leviCivitaConnection I M S.ξ x (S.φ x u) = (2 : ℝ) • (u - S.η x u • S.ξ x) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
    have hdPhi := extDerivPhi_eq_zero hcm hξ hU hV x
    rw [S.extDerivPhi_eq_covDerivPhi hξ hU hV x, covDerivPhi_ξ_left hcm hV x,
      inner_zero_right, zero_add] at hdPhi
    have hc1 : S.covDerivPhi U S.ξ x = -S.φ x (leviCivitaConnection I M S.ξ x (U x)) := by
      rw [S.covDerivPhi_def]
      have hzero : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
      rw [hzero, ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
        (Set.mem_univ x), zero_apply, zero_sub]
    have hc2 : inner ℝ (S.ξ x) (S.covDerivPhi V U x) =
        -inner ℝ (leviCivitaConnection I M S.ξ x (V x)) (S.φ x (U x)) := by
      have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
      have hm := hmc.mvfderiv_inner_eq V (S.mdifferentiableAt_ξ x)
        (S.mdifferentiableAt_φ_apply hU x)
      have hzero_d : mvfderiv I (fun y ↦ inner ℝ (S.ξ y) (S.φ y (U y))) x (V x) = 0 := by
        have heq : (fun y ↦ inner ℝ (S.ξ y) (S.φ y (U y))) = fun _ ↦ (0 : ℝ) := by
          funext y; rw [S.inner_ξ_left, S.η_φ]
        rw [heq, mvfderiv_const, zero_apply]
      rw [hzero_d] at hm; dsimp only at hm
      rw [S.covDerivPhi_def, inner_sub_right,
        S.inner_ξ_left (x := x) (u := S.φ x (leviCivitaConnection I M U x (V x))),
        S.η_φ, sub_zero]
      linarith [hm]
    have hs := hskew_ξ hcm x (V x) (S.φ x (U x))
    rw [S.φ_apply_φ, inner_add_right, inner_neg_right, real_inner_smul_right,
      S.inner_ξ_right] at hs
    rw [hc1, hc2, inner_neg_right] at hdPhi
    rw [inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      S.inner_ξ_left]
    linarith [hdPhi, hs, real_inner_comm (V x) (U x),
      real_inner_comm (V x) (S.φ x (leviCivitaConnection I M S.ξ x (U x)))]
  have h2op : (2 : ℝ) • S.hOp x u =
      -leviCivitaConnection I M S.ξ x (S.φ x u) + S.φ x (leviCivitaConnection I M S.ξ x u) := by
    rw [hOp_apply_eq hcm x u, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  have hφcov : S.φ x (leviCivitaConnection I M S.ξ x u) =
      u - S.η x u • S.ξ x + S.hOp x u := by
    have h2 : (2 : ℝ) • S.φ x (leviCivitaConnection I M S.ξ x u) =
        (2 : ℝ) • (u - S.η x u • S.ξ x + S.hOp x u) := by
      rw [smul_add, ← hsum, h2op, show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      abel
    have h2' := congrArg ((1 / 2 : ℝ) • ·) h2
    rw [smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul] at h2'
    exact h2'
  have hφ2 := congrArg (S.φ x) hφcov
  rw [S.φ_apply_φ, S.η_covDeriv_ξ, zero_smul, add_zero, map_add, map_sub, map_smul, S.φ_ξ,
    smul_zero, sub_zero] at hφ2
  have hneg := congrArg Neg.neg hφ2
  rw [neg_neg] at hneg; rw [hneg]; abel

end MainTheorems

end TauCeti.Manifold.AlmostContactMetricStructure.IsContactMetric

end
