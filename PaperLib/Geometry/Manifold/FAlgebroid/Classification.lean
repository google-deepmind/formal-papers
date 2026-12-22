/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.FAlgebroid.Basic
public import PaperLib.Geometry.Manifold.JacobiManifold.Basic
public import PaperLib.Geometry.Manifold.LieAlgebroid.Connection
public import TauCeti.Geometry.Manifold.VectorField.Derivation

import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Classification of Transposed F-Algebroids

Local and global classification of transposed `F`-algebroids over finite-dimensional Hausdorff
smooth real manifolds: bracket locality, rank-one factorization, rank-one forcing, Wronskian
line-bundle models, global unital dichotomy with Jacobi identification, and tangent `F`-manifold
characterization with 1D/2D witnesses. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.Manifold.FAlgebroid.rankOneForm`: pointwise normalizing linear form on a fiber with
  nonvanishing anchor derivation.
* `PaperLib.Manifold.FAlgebroid.lineBundleIdentity`,
  `PaperLib.Manifold.FAlgebroid.lineBundleModel`: canonical Wronskian transposed `F`-algebroid on
  the trivial line bundle `Bundle.Trivial M ℝ`.
* `PaperLib.Manifold.CommAssocAlgebroid.IsIdentitySection.rankOneSectionEquiv`: global
  `C^∞(M, ℝ)`-algebra isomorphism `C^∞(M, ℝ) ≃ₗ[C^∞(M, ℝ)] Γ(V)` in rank `1`.
* `PaperLib.Manifold.FAlgebroid.rankOneFunctionBracket`: transported `ℝ`-bilinear bracket on
  `C^∞(M, ℝ)` across `f ↦ f • e`.
* `PaperLib.Manifold.FManifold.realLineIdentity`, `PaperLib.Manifold.FManifold.realLine`,
  `PaperLib.Manifold.FManifold.realPlaneIdentity`, `PaperLib.Manifold.FManifold.realPlane`:
  positive 1D and negative semisimple 2D unital `F`-manifold witnesses.

## Main results

* `PaperLib.Manifold.lieAlgebroid_exists_anchorDeriv_ne_zero`,
  `PaperLib.Manifold.lieAlgebroid_bracket_smul_smul_self`: Lie algebroid anchor-derivation
  existence and Wronskian identity.
* `PaperLib.Manifold.FAlgebroid.IsTransposed.mul_eq_rankOneForm_smul`,
  `PaperLib.Manifold.FAlgebroid.IsTransposed.bundleMul_eq_rankOneForm_smul`,
  `PaperLib.Manifold.FAlgebroid.IsTransposed.anchor_eq_rankOneForm_smul`,
  `PaperLib.Manifold.FAlgebroid.IsTransposed.exists_local_rankOne_factorization`: pointwise and
  local rank-one factorization of multiplication and anchor.
* `PaperLib.Manifold.FAlgebroid.IsTransposed.finrank_fiber_eq_one`,
  `PaperLib.Manifold.FAlgebroid.IsTransposed.finrank_model_eq_one`,
  `PaperLib.Manifold.FAlgebroid.IsTransposed.exists_local_wronskian_model`: rank-one forcing
  and local Wronskian line-bundle normal form.
* `PaperLib.Manifold.FAlgebroid.IsTransposed.anchor_eq_zero_of_two_le_finrank`,
  `PaperLib.Manifold.FAlgebroid.isTransposed_of_finrank_eq_one`,
  `PaperLib.Manifold.FAlgebroid.isJacobiBracket_rankOneFunctionBracket`,
  `PaperLib.Manifold.FAlgebroid.IsTransposed.unital_dichotomy`: global unital dichotomy and
  Kirillov–Lichnerowicz Jacobi identification.
* `PaperLib.Manifold.FManifold.isTransposed_tangentFAlgebroid_iff_le_one`,
  `PaperLib.Manifold.FManifold.realLine_tangentFAlgebroid_isTransposed`,
  `PaperLib.Manifold.FManifold.not_isTransposed_realPlane_tangentFAlgebroid`: tangent
  `F`-manifold characterization and dimensional separation witnesses.

## References

* C. Hertling and Y. I. Manin, *Weak Frobenius manifolds*, Internat. Math. Res. Notices (1999),
  doi:10.1155/s1073792899000148.
* Y. I. Manin, *Frobenius Manifolds, Quantum Cohomology, and Moduli Spaces*, Amer. Math. Soc.,
  1999, doi:10.1090/coll/047.
* C. Hertling, *Frobenius Manifolds and Moduli Spaces for Singularities*, Cambridge University
  Press, 2002, doi:10.1017/cbo9780511543104.
* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, Cambridge University
  Press, 2005, doi:10.1017/cbo9781107325883.
* C. Bai, R. Bai, L. Guo, and Y. Wu, *Transposed Poisson algebras, Novikov-Poisson algebras and
  3-Lie algebras*, J. Algebra (2023), doi:10.1016/j.jalgebra.2023.06.006.

## Tags

F-algebroid, transposed F-algebroid, F-manifold, Jacobi bracket, Wronskian normal form,
classification
-/

public section
noncomputable section
open Bundle FiberBundle Filter Manifold Set TauCeti
open scoped ContDiff Topology

namespace PaperLib.Manifold
section ClassificationTheory
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

private theorem contMDiff_mul_of_tsupport_subset {ρ g : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ U) (hg : ContMDiffOn I 𝓘(ℝ) ∞ g U) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ρ x * g x) := fun x ↦ by
  by_cases hx : x ∈ U
  · exact (hρ x).mul (hg.contMDiffAt (hU.mem_nhds hx))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hsupp h)] with y hy; simp [hy]

private theorem isOpen_section_ne_zero (s : Cₛ^∞⟮I; F, V⟯) :
    IsOpen {x : M | s x ≠ 0} := isOpen_iff_mem_nhds.2 fun x₀ hx₀ ↦ by
  let t := trivializationAt F V x₀; have hx₀t := mem_baseSet_trivializationAt F V x₀
  have hc := ((Bundle.contMDiffAt_section_iff (IB := I) (F := F) (E := V) x₀).1
    (s.contMDiff x₀)).continuousAt
  have hne : (t (TotalSpace.mk' F x₀ (s x₀))).2 ≠ 0 :=
    fun h0 ↦ hx₀ ((t.continuousLinearEquivAt ℝ x₀ hx₀t).map_eq_zero_iff.1 h0)
  filter_upwards [t.open_baseSet.mem_nhds hx₀t, hc.eventually_ne hne] with y hy hny hy0
  exact hny (by rw [hy0]; exact map_zero (t.continuousLinearEquivAt ℝ y hy))

private def smulRightBundleHom [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (s : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; ℝ →L[ℝ] F, fun x ↦ Bundle.Trivial M ℝ x →L[ℝ] V x⟯ :=
  ⟨fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (s x), fun x₀ ↦ by
    rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩; let e := trivializationAt F V x₀
    have hc := (Bundle.contMDiffAt_section_iff (IB := I) (F := F) (E := V) x₀).1 (s.contMDiff x₀)
    have hL : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ →L[ℝ] F) ∞
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ))
        (e (TotalSpace.mk' F x₀ (s x₀))).2 :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)).contMDiff.contMDiffAt
    refine (hL.comp x₀ hc).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀)] with y hy
    have hyb : y ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) x₀).baseSet := by
      simp [Bundle.Trivial.eq_trivialization M ℝ]
    ext; rw [ContinuousLinearMap.inCoordinates_eq hyb hy]
    simp only [e, Bundle.Trivial.eq_trivialization M ℝ, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      (Bundle.Trivial.trivialization M ℝ).symm_continuousLinearEquivAt_eq hyb,
      Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.id_apply, one_smul,
      Trivialization.continuousLinearEquivAt_apply]⟩

@[simp] private theorem smulRightBundleHom_apply [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] (s : Cₛ^∞⟮I; F, V⟯) (x : M) (c : ℝ) :
    smulRightBundleHom s x c = c • s x := (rfl)

section LieAlgebroidLocality
variable [IsManifold I ∞ M]

/-- If `L.anchor p ≠ 0`, there exist `X₀` and `f₀` with `L.anchorDeriv X₀ f₀ p ≠ 0`. -/
theorem lieAlgebroid_exists_anchorDeriv_ne_zero [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] (L : LieAlgebroid I F V) {p : M} (hρ : L.anchor p ≠ 0) :
    ∃ (X₀ : Cₛ^∞⟮I; F, V⟯) (f₀ : C^∞⟮I, M; ℝ⟯), L.anchorDeriv X₀ f₀ p ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : V p, L.anchor p v ≠ 0 :=
    by by_contra h; push Not at h; exact hρ (ContinuousLinearMap.ext h)
  obtain ⟨s, hs, hsv⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v
  refine ⟨⟨s, hs⟩, ?_⟩; by_contra h; push Not at h
  refine hv (tangentToPointDerivation_injective p ?_); ext (f : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, map_zero]
  simpa [LieAlgebroid.anchorDeriv_apply, hsv] using h f

/-- Wronskian formula `[f • e, g • e] = (f * W(g) - g * W(f)) • e` for `W = L.anchorField e`. -/
theorem lieAlgebroid_bracket_smul_smul_self (L : LieAlgebroid I F V) (e : Cₛ^∞⟮I; F, V⟯)
    (f g : C^∞⟮I, M; ℝ⟯) : L.bracket (f • e) (g • e) = (f * vectorFieldDerivation
      (L.anchorField e) g - g * vectorFieldDerivation (L.anchorField e) f) • e := by
  have hd (h : C^∞⟮I, M; ℝ⟯) : L.anchorDeriv e h = vectorFieldDerivation (L.anchorField e) h := by
    ext x; rw [LieAlgebroid.anchorDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      LieAlgebroid.anchorField_apply]
  rw [L.bracket_smul_left, L.bracket_smul_right, L.bracket_self, smul_zero, zero_add,
    L.anchorDeriv_smul_left, smul_smul, sub_smul, hd g, hd f]
end LieAlgebroidLocality

namespace FAlgebroid
section RankOneFactorization
variable [IsManifold I ∞ M]
/-- The pointwise normalizing linear form `v ↦ (a_V(X₀)(f₀)(x))⁻¹ • df₀_x(a_V(v))` on `V x`. -/
def rankOneForm (A : FAlgebroid I F V) (X₀ : Cₛ^∞⟮I; F, V⟯) (f₀ : C^∞⟮I, M; ℝ⟯) (x : M) :
    V x →L[ℝ] ℝ := (A.anchorDeriv X₀ f₀ x)⁻¹ • (mvfderiv I f₀ x).comp (A.anchor x)

/-- Definitional unfolding of `FAlgebroid.rankOneForm`. -/
theorem rankOneForm_def (A : FAlgebroid I F V) (X₀ : Cₛ^∞⟮I; F, V⟯) (f₀ : C^∞⟮I, M; ℝ⟯) (x : M) :
    A.rankOneForm X₀ f₀ x = (A.anchorDeriv X₀ f₀ x)⁻¹ • (mvfderiv I f₀ x).comp (A.anchor x) := (rfl)

/-- Evaluation formula for `FAlgebroid.rankOneForm`. -/
@[simp] theorem rankOneForm_apply (A : FAlgebroid I F V) (X₀ : Cₛ^∞⟮I; F, V⟯)
    (f₀ : C^∞⟮I, M; ℝ⟯) (x : M) (v : V x) :
    A.rankOneForm X₀ f₀ x v = (A.anchorDeriv X₀ f₀ x)⁻¹ * mvfderiv I f₀ x (A.anchor x v) := by
  rw [rankOneForm_def]; rfl

/-- Evaluation of `FAlgebroid.rankOneForm` on a smooth section `Y`. -/
theorem rankOneForm_apply_section (A : FAlgebroid I F V) (X₀ : Cₛ^∞⟮I; F, V⟯)
    (f₀ : C^∞⟮I, M; ℝ⟯) (x : M) (Y : Cₛ^∞⟮I; F, V⟯) :
    A.rankOneForm X₀ f₀ x (Y x) = (A.anchorDeriv X₀ f₀ x)⁻¹ * A.anchorDeriv Y f₀ x := by
  simp [LieAlgebroid.anchorDeriv_apply]

/-- Normalization `A.rankOneForm X₀ f₀ x (X₀ x) = 1` wherever `a_V(X₀)(f₀)(x) ≠ 0`. -/
theorem rankOneForm_self (A : FAlgebroid I F V) {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯}
    {x : M} (hx : A.anchorDeriv X₀ f₀ x ≠ 0) : A.rankOneForm X₀ f₀ x (X₀ x) = 1 := by
  rw [rankOneForm_apply_section, inv_mul_cancel₀ hx]

/-- Pointwise rank-one product factorization `(Z · Y)(x) = (φ_x(Z(x)) * φ_x(Y(x))) • u(x)`. -/
theorem IsTransposed.mul_eq_rankOneForm_smul {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯} {x : M} (hx : A.anchorDeriv X₀ f₀ x ≠ 0)
    (Y Z : Cₛ^∞⟮I; F, V⟯) : A.mul Z Y x =
      (A.rankOneForm X₀ f₀ x (Z x) * A.rankOneForm X₀ f₀ x (Y x)) • A.mul X₀ X₀ x := by
  have step (S T : Cₛ^∞⟮I; F, V⟯) : A.mul T S x = A.rankOneForm X₀ f₀ x (S x) • A.mul T X₀ x := by
    simpa only [ContMDiffSection.smul_apply, smul_smul, inv_mul_cancel₀ hx, one_smul,
      A.rankOneForm_apply_section] using congrArg
        (fun W : Cₛ^∞⟮I; F, V⟯ ↦ (A.anchorDeriv X₀ f₀ x)⁻¹ • W x)
        (hA.anchorDeriv_smul_mul X₀ S T f₀)
  rw [step Y Z, A.mul_comm Z X₀, step Z X₀, smul_smul, mul_comm]

/-- Fiberwise rank-one product factorization for `A.bundleMul`. -/
theorem IsTransposed.bundleMul_eq_rankOneForm_smul [FiniteDimensional ℝ E] [T2Space M]
    [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [ContMDiffVectorBundle ∞ F V I] {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯} {x : M} (hx : A.anchorDeriv X₀ f₀ x ≠ 0)
    (w v : V x) : A.bundleMul x w v =
      (A.rankOneForm X₀ f₀ x w * A.rankOneForm X₀ f₀ x v) • A.mul X₀ X₀ x := by
  obtain ⟨sw, hsw, hswx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w
  obtain ⟨sv, hsv, hsvx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v
  have h := hA.mul_eq_rankOneForm_smul hx ⟨sv, hsv⟩ ⟨sw, hsw⟩
  rw [← A.toCommAssocAlgebroid.bundleMul_apply ⟨sw, hsw⟩ ⟨sv, hsv⟩ x] at h
  simpa only [ContMDiffSection.coeFn_mk, hswx, hsvx] using h

/-- Anchor-derivation rank-one factorization when `a_V(X₀)(f₀)(x) ≠ 0` and `(X₀ · X₀)(x) ≠ 0`. -/
theorem IsTransposed.anchorDeriv_eq_rankOneForm_mul {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯} {x : M} (hx : A.anchorDeriv X₀ f₀ x ≠ 0)
    (hu : A.mul X₀ X₀ x ≠ 0) (X : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv X f x = A.rankOneForm X₀ f₀ x (X x) * A.anchorDeriv X₀ f x := by
  have h := congrArg (fun W : Cₛ^∞⟮I; F, V⟯ ↦ W x) (hA.anchorDeriv_smul_mul X X₀ X₀ f)
  simp only [ContMDiffSection.smul_apply] at h
  rw [hA.mul_eq_rankOneForm_smul hx X X₀, A.rankOneForm_self hx, one_mul, smul_smul, mul_comm] at h
  exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h, sub_self])).resolve_right hu)

/-- Fiberwise anchor rank-one factorization `a_{V, x}(v) = φ_x(v) • a_V(X₀)(x)`. -/
theorem IsTransposed.anchor_eq_rankOneForm_smul [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯} {x : M} (hx : A.anchorDeriv X₀ f₀ x ≠ 0)
    (hu : A.mul X₀ X₀ x ≠ 0) (v : V x) :
    A.anchor x v = A.rankOneForm X₀ f₀ x v • A.anchorField X₀ x := by
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v
  apply tangentToPointDerivation_injective x; ext (f : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, map_smul, smul_eq_mul]
  simpa only [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.anchorField_apply,
    ContMDiffSection.coeFn_mk, hsx] using hA.anchorDeriv_eq_rankOneForm_mul hx hu ⟨s, hs⟩ f

/-- Rescaling formula for `X₀ · X₀` under changing the normalizing section. -/
theorem IsTransposed.mul_rescale {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯} {x : M} (hx : A.anchorDeriv X₀ f₀ x ≠ 0)
    (X₀' : Cₛ^∞⟮I; F, V⟯) :
    A.mul X₀' X₀' x = (A.rankOneForm X₀ f₀ x (X₀' x) ^ 2) • A.mul X₀ X₀ x := by
  rw [hA.mul_eq_rankOneForm_smul hx X₀' X₀', sq]

/-- Rescaling formula for `a_V(X₀)` under changing the normalizing section. -/
theorem IsTransposed.anchorField_rescale [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯} {x : M} (hx : A.anchorDeriv X₀ f₀ x ≠ 0)
    (hu : A.mul X₀ X₀ x ≠ 0) (X₀' : Cₛ^∞⟮I; F, V⟯) :
    A.anchorField X₀' x = A.rankOneForm X₀ f₀ x (X₀' x) • A.anchorField X₀ x := by
  rw [LieAlgebroid.anchorField_apply]; exact hA.anchor_eq_rankOneForm_smul hx hu (X₀' x)

/-- Local rank-one product and anchor factorization around `p` with `a_{V, p} ≠ 0`. -/
theorem IsTransposed.exists_local_rankOne_factorization [FiniteDimensional ℝ E] [T2Space M]
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] {A : FAlgebroid I F V}
    (hA : A.IsTransposed) {p : M} (hρ : A.anchor p ≠ 0) :
    ∃ (U : Set M) (X₀ : Cₛ^∞⟮I; F, V⟯) (f₀ : C^∞⟮I, M; ℝ⟯)
      (φ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Bundle.Trivial M ℝ x⟯),
      IsOpen U ∧ p ∈ U ∧ (∀ x ∈ U, A.anchorDeriv X₀ f₀ x ≠ 0) ∧
      (∀ x ∈ U, φ x = A.rankOneForm X₀ f₀ x) ∧ (∀ x ∈ U, φ x (X₀ x) = 1) ∧
      (∀ (Y Z : Cₛ^∞⟮I; F, V⟯), ∀ x ∈ U, A.mul Z Y x = φ x (Z x) • φ x (Y x) • A.mul X₀ X₀ x) ∧
      (A.mul X₀ X₀ p ≠ 0 → ∃ U' : Set M, IsOpen U' ∧ p ∈ U' ∧ U' ⊆ U ∧ A.anchorField X₀ p ≠ 0 ∧
        (∀ x ∈ U', A.mul X₀ X₀ x ≠ 0) ∧
        (∀ x ∈ U', ∀ v : V x, A.anchor x v = φ x v • A.anchorField X₀ x)) := by
  obtain ⟨X₀, f₀, hp₀⟩ := lieAlgebroid_exists_anchorDeriv_ne_zero A.toLieAlgebroid hρ
  let U₀ : Set M := {x : M | A.anchorDeriv X₀ f₀ x ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne.preimage (A.anchorDeriv X₀ f₀).contMDiff.continuous
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.1 (hU₀.mem_nhds hp₀)
  let g : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ χ x * (A.anchorDeriv X₀ f₀ x)⁻¹,
    contMDiff_mul_of_tsupport_subset hU₀ χ.contMDiff hχ
      ((A.anchorDeriv X₀ f₀).contMDiff.contMDiffOn.inv₀ fun _ hx ↦ hx)⟩
  let φMap : ∀ x : M, V x →L[ℝ] Bundle.Trivial M ℝ x :=
    fun x ↦ g x • (mvfderiv I f₀ x).comp (A.anchor x)
  let φ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Bundle.Trivial M ℝ x⟯ :=
    ⟨φMap, (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := F) (V := V)
      (G := ℝ) (W := Bundle.Trivial M ℝ) φMap).2 fun s hs ↦ by
      let sec := LieAlgebroid.trivialLineEquiv (I := I) (N := M) (g * A.anchorDeriv ⟨s, hs⟩ f₀)
      have hfun : (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (φMap x (s x))) =
          fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (sec x) := funext fun x ↦
        congrArg (TotalSpace.mk' ℝ x) (by simp [φMap, sec, LieAlgebroid.anchorDeriv_apply])
      rw [hfun]; exact sec.contMDiff⟩
  let U : Set M := interior {x : M | x ∈ U₀ ∧ χ x = 1}
  have hpU : p ∈ U := mem_interior_iff_mem_nhds.2 <| by
    filter_upwards [hU₀.mem_nhds hp₀, χ.eventuallyEq_one] with x hx hχx using ⟨hx, hχx⟩
  have hφ_eq : ∀ x ∈ U, φ x = A.rankOneForm X₀ f₀ x := fun x hx ↦ by
    change (χ x * (A.anchorDeriv X₀ f₀ x)⁻¹) • (mvfderiv I f₀ x).comp (A.anchor x) = _
    rw [(interior_subset hx).2, one_mul, rankOneForm_def]
  refine ⟨U, X₀, f₀, φ, isOpen_interior, hpU, fun _ hx ↦ (interior_subset hx).1, hφ_eq,
    fun x hx ↦ by rw [hφ_eq x hx]; exact A.rankOneForm_self (interior_subset hx).1,
    fun Y Z x hx ↦ by
      rw [hφ_eq x hx, smul_smul]; exact hA.mul_eq_rankOneForm_smul (interior_subset hx).1 Y Z,
    fun hu ↦ ⟨U ∩ {x : M | A.mul X₀ X₀ x ≠ 0}, isOpen_interior.inter (isOpen_section_ne_zero _),
      ⟨hpU, hu⟩, inter_subset_left, fun h0 ↦ hp₀ (by
        rw [LieAlgebroid.anchorDeriv_apply, ← A.anchorField_apply X₀ p, h0, map_zero]),
      fun _ hx ↦ hx.2, fun x hx v ↦ by
        rw [hφ_eq x hx.1]; exact hA.anchor_eq_rankOneForm_smul (interior_subset hx.1).1 hx.2 v⟩⟩
end RankOneFactorization

section RankOneTheorem
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem rankOneForm_contMDiffOn (A : FAlgebroid I F V) (X₀ : Cₛ^∞⟮I; F, V⟯)
    (f₀ : C^∞⟮I, M; ℝ⟯) (S : Cₛ^∞⟮I; F, V⟯) {U : Set M}
    (hU : ∀ x ∈ U, A.anchorDeriv X₀ f₀ x ≠ 0) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ A.rankOneForm X₀ f₀ x (S x)) U :=
  (((A.anchorDeriv X₀ f₀).contMDiff.contMDiffOn.inv₀ hU).mul
    (A.anchorDeriv S f₀).contMDiff.contMDiffOn).congr fun _ _ ↦ by
      simp [A.rankOneForm_apply_section]

private theorem exists_bump_rankOneSet (A : FAlgebroid I F V) (X₀ : Cₛ^∞⟮I; F, V⟯)
    (f₀ : C^∞⟮I, M; ℝ⟯) {p : M} (hp₀ : A.anchorDeriv X₀ f₀ p ≠ 0) (hu : A.mul X₀ X₀ p ≠ 0) :
    ∃ χ : SmoothBumpFunction I p,
      IsOpen ({x : M | A.anchorDeriv X₀ f₀ x ≠ 0} ∩ {x : M | A.mul X₀ X₀ x ≠ 0}) ∧
      tsupport (χ : M → ℝ) ⊆ {x : M | A.anchorDeriv X₀ f₀ x ≠ 0} ∩ {x : M | A.mul X₀ X₀ x ≠ 0} := by
  have hU : IsOpen ({x : M | A.anchorDeriv X₀ f₀ x ≠ 0} ∩ {x : M | A.mul X₀ X₀ x ≠ 0}) :=
    (isOpen_ne.preimage (A.anchorDeriv X₀ f₀).contMDiff.continuous).inter (isOpen_section_ne_zero _)
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.1 (hU.mem_nhds ⟨hp₀, hu⟩)
  exact ⟨χ, hU, hχ⟩

private theorem IsTransposed.rankOne_collinear_at {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯} {p : M} (hp₀ : A.anchorDeriv X₀ f₀ p ≠ 0)
    (hu : A.mul X₀ X₀ p ≠ 0) (Y : Cₛ^∞⟮I; F, V⟯) :
    A.rankOneForm X₀ f₀ p (A.mul X₀ X₀ p) • Y p =
      A.rankOneForm X₀ f₀ p (Y p) • A.mul X₀ X₀ p := by
  let φ := A.rankOneForm X₀ f₀; let u := A.mul X₀ X₀; let W := A.anchorField X₀
  obtain ⟨ρ, hU', hρs⟩ := exists_bump_rankOneSet A X₀ f₀ hp₀ hu
  let ψ (S : Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ ρ x * φ x (S x),
    contMDiff_mul_of_tsupport_subset hU' ρ.contMDiff hρs
      (rankOneForm_contMDiffOn A X₀ f₀ S fun _ hx ↦ hx.1)⟩
  have hψp (S) : ψ S p = φ p (S p) := by
    change ρ p * _ = _; rw [show ρ p = 1 from ρ.eventuallyEq_one.eq_of_nhds, one_mul]
  have hψ_add (S₁ S₂) (x : M) : ψ (S₁ + S₂) x = ψ S₁ x + ψ S₂ x := by
    change ρ x * φ x (S₁ x + S₂ x) = _; rw [map_add, mul_add]; rfl
  have hψ_smul (f : C^∞⟮I, M; ℝ⟯) (S) : ψ (f • S) = f * ψ S := by
    ext x; change ρ x * φ x ((f • S) x) = _
    rw [ContMDiffSection.smul_apply, map_smul, smul_eq_mul]; change _ = f x * (ρ x * _); ring
  have hmul_ev (S) : ∀ᶠ x in 𝓝 p, A.mul X₀ S x = (ψ S • u) x := by
    filter_upwards [ρ.eventuallyEq_one, hU'.mem_nhds ⟨hp₀, hu⟩] with x hρx hx
    rw [hA.mul_eq_rankOneForm_smul hx.1 S X₀, A.rankOneForm_self hx.1, one_mul,
      ContMDiffSection.smul_apply]; change _ = (ρ x * _) • u x; rw [show ρ x = 1 from hρx, one_mul]
  let c (S) : ℝ := 2 * ψ (A.bracket X₀ S) p - vectorFieldDerivation W (ψ S) p
  have hkey (S) : A.bracket u S p = ψ S p • A.bracket u X₀ p + c S • u p := by
    have htp := congrArg (fun Z : Cₛ^∞⟮I; F, V⟯ ↦ Z p) ((A.isTransposed_iff.1 hA) X₀ S X₀)
    have hlhs : ((2 : ℝ) • A.mul X₀ (A.bracket X₀ S)) p = (2 * ψ (A.bracket X₀ S) p) • u p := by
      simp only [ContMDiffSection.coe_smul, Pi.smul_apply]
      rw [hA.mul_eq_rankOneForm_smul hp₀ (A.bracket X₀ S) X₀, A.rankOneForm_self hp₀, one_mul,
        smul_smul, hψp]
    have hbr2 : A.bracket X₀ (A.mul X₀ S) p =
        -(ψ S p • A.bracket u X₀ p) + vectorFieldDerivation W (ψ S) p • u p := by
      rw [A.toLieAlgebroid.bracket_apply_eq_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) (hmul_ev S),
        A.bracket_smul_apply, A.bracket_swap X₀ u]
      simp only [ContMDiffSection.coe_neg, Pi.neg_apply, smul_neg,
        ContMDiffSection.vectorFieldDerivation_apply_apply, LieAlgebroid.anchorField_apply, W]
    have hadd : (2 * ψ (A.bracket X₀ S) p) • u p = A.bracket u S p +
        (-(ψ S p • A.bracket u X₀ p) + vectorFieldDerivation W (ψ S) p • u p) := by
      simpa only [hlhs, ContMDiffSection.coe_add, Pi.add_apply, hbr2] using htp
    rw [show c S • u p = (2 * ψ (A.bracket X₀ S) p) • u p -
      vectorFieldDerivation W (ψ S) p • u p from sub_smul _ _ _, hadd]; abel
  have h1 := hkey (f₀ • Y); have h2 := hkey Y
  have hc_smul : c (f₀ • Y) = f₀ p * c Y + A.anchorDeriv X₀ f₀ p * ψ Y p := by
    have hbr : ψ (A.bracket X₀ (f₀ • Y)) p =
        f₀ p * ψ (A.bracket X₀ Y) p + A.anchorDeriv X₀ f₀ p * ψ Y p := by
      rw [A.bracket_smul_right, hψ_add, hψ_smul, hψ_smul]; simp
    have hW : vectorFieldDerivation W (ψ (f₀ • Y)) p =
        f₀ p * vectorFieldDerivation W (ψ Y) p + A.anchorDeriv X₀ f₀ p * ψ Y p := by
      rw [hψ_smul, Derivation.leibniz]
      simp only [smul_eq_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply,
        Pi.mul_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
        LieAlgebroid.anchorField_apply, W, ← LieAlgebroid.anchorDeriv_apply, mul_comm (ψ Y p)]
    simp only [c, hbr, hW]; ring
  have hleft : A.bracket u (f₀ • Y) p =
      f₀ p • A.bracket u Y p + (φ p (u p) * A.anchorDeriv X₀ f₀ p) • Y p := by
    rw [A.bracket_smul_apply, ← LieAlgebroid.anchorDeriv_apply,
      hA.anchorDeriv_eq_rankOneForm_mul hp₀ hu u f₀]
  have hrhs : ψ (f₀ • Y) p • A.bracket u X₀ p + c (f₀ • Y) • u p =
      f₀ p • A.bracket u Y p + (A.anchorDeriv X₀ f₀ p * ψ Y p) • u p := by
    rw [show ψ (f₀ • Y) p = f₀ p * ψ Y p by rw [hψ_smul]; simp, hc_smul, add_smul, mul_smul,
      mul_smul, ← add_assoc, ← smul_add, ← h2]
  rw [hleft, hrhs] at h1
  simpa only [smul_smul, mul_comm (φ p (u p)), ← mul_assoc, inv_mul_cancel₀ hp₀, one_mul, hψp]
    using congrArg (fun v : V p ↦ (A.anchorDeriv X₀ f₀ p)⁻¹ • v) (add_left_cancel h1)

variable [ContMDiffVectorBundle ∞ F V I]
omit [ContMDiffVectorBundle ∞ F V I] in
/-- When `a_V(X₀)(f₀)(p) ≠ 0` and `(X₀ · X₀)(p) ≠ 0`, `φ_p((X₀ · X₀)(p)) ≠ 0`. -/
theorem IsTransposed.rankOneForm_mul_self_ne_zero {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯} {p : M} (hp₀ : A.anchorDeriv X₀ f₀ p ≠ 0)
    (hu : A.mul X₀ X₀ p ≠ 0) : A.rankOneForm X₀ f₀ p (A.mul X₀ X₀ p) ≠ 0 := fun h0 ↦ by
  have h := hA.rankOne_collinear_at hp₀ hu X₀
  rw [h0, zero_smul, A.rankOneForm_self hp₀, one_smul] at h; exact hu h.symm

/-- When `a_V(X₀)(f₀)(p) ≠ 0` and `(X₀ · X₀)(p) ≠ 0`, every `v : V p` equals `φ_p(v) • X₀(p)`. -/
theorem IsTransposed.eq_rankOneForm_smul_of_mul_self_ne_zero {A : FAlgebroid I F V}
    (hA : A.IsTransposed) {X₀ : Cₛ^∞⟮I; F, V⟯} {f₀ : C^∞⟮I, M; ℝ⟯} {p : M}
    (hp₀ : A.anchorDeriv X₀ f₀ p ≠ 0) (hu : A.mul X₀ X₀ p ≠ 0) (v : V p) :
    v = A.rankOneForm X₀ f₀ p v • X₀ p := by
  let φ := A.rankOneForm X₀ f₀
  obtain ⟨s, hs, hsv⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v
  let S : Cₛ^∞⟮I; F, V⟯ := ⟨s, hs⟩; have h1 := hA.rankOne_collinear_at hp₀ hu S
  have h2 := hA.rankOne_collinear_at hp₀ hu X₀; rw [A.rankOneForm_self hp₀, one_smul] at h2
  have h1' : φ p (A.mul X₀ X₀ p) • v = (φ p v * φ p (A.mul X₀ X₀ p)) • X₀ p := by
    simpa only [S, ContMDiffSection.coeFn_mk, hsv, smul_smul] using
      h1.trans (congrArg (φ p (S p) • ·) h2.symm)
  have hφu : φ p (A.mul X₀ X₀ p) ≠ 0 := hA.rankOneForm_mul_self_ne_zero hp₀ hu
  have h0 := congrArg (fun w : V p ↦ (φ p (A.mul X₀ X₀ p))⁻¹ • w) h1'
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hφu, one_smul, mul_comm (φ p v), ← mul_assoc,
    inv_mul_cancel₀ hφu, one_mul] at h0

/-- **Rank-one theorem (fiber form)**: `a_{V, p} ≠ 0` and `mul ≠ 0` at `p` give `finrank = 1`. -/
theorem IsTransposed.finrank_fiber_eq_one {A : FAlgebroid I F V} (hA : A.IsTransposed) {p : M}
    (hρ : A.anchor p ≠ 0) (hmul : ∃ Y Z : Cₛ^∞⟮I; F, V⟯, A.mul Z Y p ≠ 0) :
    Module.finrank ℝ (V p) = 1 := by
  obtain ⟨X₀, f₀, hp₀⟩ :=
    lieAlgebroid_exists_anchorDeriv_ne_zero A.toLieAlgebroid hρ; obtain ⟨Y, Z, hYZ⟩ := hmul
  have hu : A.mul X₀ X₀ p ≠ 0 :=
    fun h0 ↦ hYZ <| by rw [hA.mul_eq_rankOneForm_smul hp₀ Y Z, h0, smul_zero]
  have hX₀p : X₀ p ≠ 0 := fun h0 ↦ hu <| by
    simpa [h0] using hA.eq_rankOneForm_smul_of_mul_self_ne_zero hp₀ hu (A.mul X₀ X₀ p)
  exact finrank_eq_one (X₀ p) hX₀p fun v ↦
    ⟨A.rankOneForm X₀ f₀ p v, (hA.eq_rankOneForm_smul_of_mul_self_ne_zero hp₀ hu v).symm⟩

/-- **Rank-one theorem (model fiber form)**: `Module.finrank ℝ F = 1`. -/
theorem IsTransposed.finrank_model_eq_one {A : FAlgebroid I F V} (hA : A.IsTransposed) {p : M}
    (hρ : A.anchor p ≠ 0) (hmul : ∃ Y Z : Cₛ^∞⟮I; F, V⟯, A.mul Z Y p ≠ 0) :
    Module.finrank ℝ F = 1 :=
  ((trivializationAt F V p).continuousLinearEquivAt ℝ p
    (mem_baseSet_trivializationAt F V p)).toLinearEquiv.finrank_eq.symm.trans
      (hA.finrank_fiber_eq_one hρ hmul)

/-- **Rank-one theorem (`bundleMul` form)**: `a_{V, p} ≠ 0`, `bundleMul p ≠ 0` give rank `1`. -/
theorem IsTransposed.finrank_fiber_eq_one_of_bundleMul_ne_zero [FiniteDimensional ℝ F]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] {A : FAlgebroid I F V}
    (hA : A.IsTransposed) {p : M} (hρ : A.anchor p ≠ 0) (hbm : A.bundleMul p ≠ 0) :
    Module.finrank ℝ (V p) = 1 := by
  refine hA.finrank_fiber_eq_one hρ ?_; by_contra h; push Not at h; apply hbm; ext w v
  obtain ⟨sw, hsw, hswp⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w
  obtain ⟨sv, hsv, hsvp⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v
  have h0 := h ⟨sv, hsv⟩ ⟨sw, hsw⟩
  rw [← A.toCommAssocAlgebroid.bundleMul_apply ⟨sw, hsw⟩ ⟨sv, hsv⟩ p] at h0
  simpa only [ContMDiffSection.coeFn_mk, hswp, hsvp, zero_apply] using h0
end RankOneTheorem

section LineBundleIdentity
variable (I M) in
/-- The constant unit section `1` of the trivial line bundle `Bundle.Trivial M ℝ`. -/
def lineBundleIdentity : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯ :=
  LieAlgebroid.trivialLineEquiv (I := I) (N := M) 1

/-- Definitional unfolding of `FAlgebroid.lineBundleIdentity`. -/
theorem lineBundleIdentity_def :
    lineBundleIdentity I M = LieAlgebroid.trivialLineEquiv (I := I) (N := M) 1 := (rfl)

/-- Pointwise evaluation of `FAlgebroid.lineBundleIdentity`. -/
@[simp] theorem lineBundleIdentity_apply (x : M) : lineBundleIdentity I M x = (1 : ℝ) := by
  simp [lineBundleIdentity_def]
end LineBundleIdentity

section LineBundleModel
variable [IsManifold I ∞ M]

private theorem isJacobiBracket_wronskian (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (LinearMap.jacobiOfBiderivationReeb
      (0 : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
      (vectorFieldDerivation W)).IsJacobiBracket :=
  (LinearMap.isJacobiBracket_jacobiOfBiderivationReeb_iff
    LinearMap.isAlternatingBiderivation_zero (vectorFieldDerivation W)).2
      ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

private def trivialLineCommAssoc : CommAssocAlgebroid I ℝ (Bundle.Trivial M ℝ) where
  mul := let e := LieAlgebroid.trivialLineEquiv (I := I) (N := M)
    LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun X Y ↦ e (e.symm X * e.symm Y))
      (fun _ _ _ ↦ e.symm.injective <| by simp [add_mul])
      (fun _ _ _ ↦ e.symm.injective <| by simp [smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ e.symm.injective <| by simp [mul_add])
      (fun _ _ _ ↦ e.symm.injective <| by simp [smul_eq_mul, mul_left_comm])
  mul_comm _ _ :=
    (LieAlgebroid.trivialLineEquiv (I := I) (N := M)).symm.injective <| by simp [_root_.mul_comm]
  mul_assoc _ _ _ :=
    (LieAlgebroid.trivialLineEquiv (I := I) (N := M)).symm.injective <| by simp [_root_.mul_assoc]

private def trivialLineLieAlgebroid (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    LieAlgebroid I ℝ (Bundle.Trivial M ℝ) :=
  let eR := (LieAlgebroid.trivialLineEquiv (I := I) (N := M)).restrictScalars ℝ
  let J := LinearMap.jacobiOfBiderivationReeb
    (0 : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) (vectorFieldDerivation W)
  have hJ : J.IsJacobiBracket := isJacobiBracket_wronskian W
  { anchor := smulRightBundleHom W
    bracket := { toFun := fun X ↦ (eR.toLinearMap.comp (J (eR.symm X))).comp eR.symm.toLinearMap
                 map_add' := fun _ _ ↦ by ext Y; simp
                 map_smul' := fun _ _ ↦ by ext Y; simp }
    bracket_self := fun _ ↦ by simp [hJ.apply_self]
    bracket_bracket := fun X Y Z ↦ eR.symm.injective <| by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        eR.symm_apply_apply, map_add]
      exact sub_eq_iff_eq_add.1 (hJ.commutator_apply (eR.symm X) (eR.symm Y) (eR.symm Z))
    bracket_smul_apply := fun X Y f x ↦ by
      have hsm : eR.symm (f • Y) = f * eR.symm Y := by ext y; simp [eR]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        hsm, J, LinearMap.jacobiOfBiderivationReeb_apply, LinearMap.zero_apply, zero_add,
        Derivation.leibniz, eR, LinearEquiv.restrictScalars_apply,
        LinearEquiv.restrictScalars_symm_apply, LieAlgebroid.trivialLineEquiv_apply,
        ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply,
        Pi.add_apply, Pi.mul_apply, LieAlgebroid.trivialLineEquiv_symm_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply, smulRightBundleHom_apply,
        map_smul, smul_eq_mul]
      change (_ : ℝ) = (_ : ℝ)
      ring }

private theorem lineBundleModel_hertling (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X Y Z : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯) :
    (2 : ℝ) • trivialLineCommAssoc.mul Z ((trivialLineLieAlgebroid W).bracket X Y) =
      (trivialLineLieAlgebroid W).bracket (trivialLineCommAssoc.mul Z X) Y +
        (trivialLineLieAlgebroid W).bracket X (trivialLineCommAssoc.mul Z Y) :=
  (LieAlgebroid.trivialLineEquiv (I := I) (N := M)).symm.injective <| by
    rw [LinearMapClass.map_smul_of_tower
      (LieAlgebroid.trivialLineEquiv (I := I) (N := M)).symm (2 : ℝ)]
    simp only [trivialLineCommAssoc, trivialLineLieAlgebroid, LinearMap.mk₂_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.restrictScalars_apply,
      LinearEquiv.restrictScalars_symm_apply, map_add, LinearEquiv.symm_apply_apply,
      LinearMap.jacobiOfBiderivationReeb_apply, LinearMap.zero_apply, zero_add, Derivation.leibniz,
      smul_eq_mul, two_smul]; ring

/-- Canonical transposed `F`-algebroid on `Bundle.Trivial M ℝ` for a vector field `W`. -/
def lineBundleModel (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    FAlgebroid I ℝ (Bundle.Trivial M ℝ) :=
  ofTransposed (trivialLineLieAlgebroid W) trivialLineCommAssoc (lineBundleModel_hertling W)

/-- Anchor evaluation formula for `FAlgebroid.lineBundleModel`. -/
@[simp] theorem lineBundleModel_anchor_apply (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (c : ℝ) : (lineBundleModel W).anchor x c = c • W x :=
  congrArg (fun L : LieAlgebroid I ℝ (Bundle.Trivial M ℝ) ↦ L.anchor x c)
    (ofTransposed_toLieAlgebroid (trivialLineLieAlgebroid W) trivialLineCommAssoc _)

/-- Anchor vector field formula for `FAlgebroid.lineBundleModel`. -/
@[simp] theorem lineBundleModel_anchorField (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯) : (lineBundleModel W).anchorField X =
      (LieAlgebroid.trivialLineEquiv (I := I) (N := M)).symm X • W := by
  ext x; rw [LieAlgebroid.anchorField_apply, lineBundleModel_anchor_apply,
    ContMDiffSection.smul_apply, LieAlgebroid.trivialLineEquiv_symm_apply]

/-- Multiplication evaluation formula for `FAlgebroid.lineBundleModel`. -/
@[simp] theorem lineBundleModel_mul_apply (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X Y : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯) (x : M) :
    (lineBundleModel W).mul X Y x = (X x : ℝ) * (Y x : ℝ) :=
  (congrArg (fun C : CommAssocAlgebroid I ℝ (Bundle.Trivial M ℝ) ↦ C.mul X Y x)
    (ofTransposed_toCommAssocAlgebroid (trivialLineLieAlgebroid W) trivialLineCommAssoc
      (lineBundleModel_hertling W))).trans (by simp [trivialLineCommAssoc])

/-- Anchor multiplicativity on the line bundle: `a_V(X · Y) = (f * g) • W`. -/
theorem lineBundleModel_anchorField_mul (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X Y : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯) :
    (lineBundleModel W).anchorField ((lineBundleModel W).mul X Y) =
      ((LieAlgebroid.trivialLineEquiv (I := I) (N := M)).symm X *
        (LieAlgebroid.trivialLineEquiv (I := I) (N := M)).symm Y) • W := by
  ext x; simp [ContMDiffSection.smul_apply]

/-- Bracket evaluation formula for `FAlgebroid.lineBundleModel`. -/
@[simp] theorem lineBundleModel_bracket_apply (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X Y : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯) (x : M) :
    (lineBundleModel W).bracket X Y x =
      (X x : ℝ) * vectorFieldDerivation W
          ((LieAlgebroid.trivialLineEquiv (I := I) (N := M)).symm Y) x -
        (Y x : ℝ) * vectorFieldDerivation W
          ((LieAlgebroid.trivialLineEquiv (I := I) (N := M)).symm X) x :=
  (congrArg (fun L : LieAlgebroid I ℝ (Bundle.Trivial M ℝ) ↦ L.bracket X Y x)
    (ofTransposed_toLieAlgebroid (trivialLineLieAlgebroid W) trivialLineCommAssoc
      (lineBundleModel_hertling W))).trans (by simp [trivialLineLieAlgebroid])

/-- Every canonical line-bundle model `FAlgebroid.lineBundleModel W` is transposed. -/
theorem lineBundleModel_isTransposed (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (lineBundleModel W).IsTransposed := ofTransposed_isTransposed _ _ _

/-- `FAlgebroid.lineBundleIdentity I M` is an identity section of `FAlgebroid.lineBundleModel W`. -/
theorem lineBundleModel_isIdentitySection (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (lineBundleModel W).IsIdentitySection (lineBundleIdentity I M) :=
  ((lineBundleModel W).isIdentitySection_iff (lineBundleIdentity I M)).2 fun _ ↦ by ext x; simp

/-- Local Wronskian normal form around `p` where `a_{V, p} ≠ 0` and `mul ≠ 0`. -/
theorem IsTransposed.exists_local_wronskian_model [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] {A : FAlgebroid I F V} (hA : A.IsTransposed) {p : M}
    (hρ : A.anchor p ≠ 0) (hmul : ∃ Y Z : Cₛ^∞⟮I; F, V⟯, A.mul Z Y p ≠ 0) :
    ∃ (U : Set M) (e_loc : Cₛ^∞⟮I; F, V⟯) (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      IsOpen U ∧ p ∈ U ∧ W = A.anchorField e_loc ∧
      (∀ x ∈ U, e_loc x ≠ 0 ∧ Submodule.span ℝ {e_loc x} = ⊤ ∧ W x ≠ 0) ∧
      (∀ (Y : Cₛ^∞⟮I; F, V⟯), ∀ x ∈ U, A.mul e_loc Y x = Y x) ∧
      (∀ (f g : C^∞⟮I, M; ℝ⟯), ∀ x ∈ U,
        A.mul (f • e_loc) (g • e_loc) x = (f x * g x) • e_loc x ∧
        A.anchorField (f • e_loc) x = f x • W x ∧
        A.bracket (f • e_loc) (g • e_loc) x =
          (f x * vectorFieldDerivation W g x - g x * vectorFieldDerivation W f x) • e_loc x) := by
  obtain ⟨X₀, f₀, hp₀⟩ := lieAlgebroid_exists_anchorDeriv_ne_zero A.toLieAlgebroid hρ
  obtain ⟨Y₀, Z₀, hYZ⟩ := hmul; let φ := A.rankOneForm X₀ f₀; let u := A.mul X₀ X₀
  have hup : u p ≠ 0 := fun h0 ↦
    hYZ <| by rw [hA.mul_eq_rankOneForm_smul hp₀ Y₀ Z₀, show A.mul X₀ X₀ p = 0 from h0, smul_zero]
  let U' : Set M := {x : M | A.anchorDeriv X₀ f₀ x ≠ 0} ∩ {x : M | u x ≠ 0}
  obtain ⟨χ, hU', hχs⟩ := exists_bump_rankOneSet A X₀ f₀ hp₀ hup
  have hφu_ne : ∀ x ∈ U', φ x (u x) ≠ 0 := fun _ hx ↦ hA.rankOneForm_mul_self_ne_zero hx.1 hx.2
  let g_inv : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ χ x * (φ x (u x))⁻¹,
    contMDiff_mul_of_tsupport_subset hU' χ.contMDiff hχs
      ((rankOneForm_contMDiffOn A X₀ f₀ u fun _ (hx : _ ∈ U') ↦ hx.1).inv₀ hφu_ne)⟩
  let e_loc : Cₛ^∞⟮I; F, V⟯ := g_inv • X₀; let U : Set M := interior {x : M | x ∈ U' ∧ χ x = 1}
  have hpU : p ∈ U := mem_interior_iff_mem_nhds.2 <| by
    filter_upwards [hU'.mem_nhds ⟨hp₀, hup⟩, χ.eventuallyEq_one] with x hx hχx using ⟨hx, hχx⟩
  have he_loc_eq (x : M) (hx : x ∈ U) : e_loc x = (φ x (u x))⁻¹ • X₀ x := by
    rw [ContMDiffSection.smul_apply]
    change (χ x * _) • X₀ x = _; rw [(interior_subset hx).2, one_mul]
  have hmul_id (Y : Cₛ^∞⟮I; F, V⟯) (x : M) (hx : x ∈ U) : A.mul e_loc Y x = Y x := by
    have hx' : x ∈ U' := (interior_subset hx).1
    have hφe : φ x (e_loc x) = (φ x (u x))⁻¹ := by
      rw [he_loc_eq x hx, map_smul, A.rankOneForm_self hx'.1, smul_eq_mul, mul_one]
    have hu_eq : u x = φ x (u x) • X₀ x :=
      hA.eq_rankOneForm_smul_of_mul_self_ne_zero hx'.1 hx'.2 (u x)
    rw [hA.mul_eq_rankOneForm_smul hx'.1 Y e_loc, hφe]; conv_lhs => arg 2; rw [hu_eq]
    rw [smul_smul, mul_assoc, mul_comm (φ x (Y x)), ← mul_assoc,
      inv_mul_cancel₀ (hφu_ne x hx'), one_mul]
    exact (hA.eq_rankOneForm_smul_of_mul_self_ne_zero hx'.1 hx'.2 (Y x)).symm
  refine ⟨U, e_loc, A.anchorField e_loc, isOpen_interior, hpU, rfl, fun x hx ↦ ?_, hmul_id,
    fun f g x hx ↦ ⟨by rw [A.mul_smul_left, A.mul_smul_right, smul_smul]
                       simp [ContMDiffSection.smul_apply, hmul_id e_loc x hx],
      by simp [ContMDiffSection.smul_apply],
      by simpa only [ContMDiffSection.smul_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
          Pi.sub_apply, Pi.mul_apply] using congrArg (fun S : Cₛ^∞⟮I; F, V⟯ ↦ S x)
            (lieAlgebroid_bracket_smul_smul_self A.toLieAlgebroid e_loc f g)⟩⟩
  have hx' : x ∈ U' := (interior_subset hx).1
  have hX₀x : X₀ x ≠ 0 := fun h0 ↦
    hx'.2 <| by simpa [h0] using hA.eq_rankOneForm_smul_of_mul_self_ne_zero hx'.1 hx'.2 (u x)
  have hWx : A.anchorField X₀ x ≠ 0 := fun h0 ↦ hx'.1 <| by
    rw [LieAlgebroid.anchorDeriv_apply, ← A.anchorField_apply X₀ x, h0, map_zero]
  refine ⟨by rw [he_loc_eq x hx]; exact smul_ne_zero (inv_ne_zero (hφu_ne x hx')) hX₀x,
    eq_top_iff.2 fun v _ ↦ Submodule.mem_span_singleton.2 ⟨φ x v * φ x (u x), by
      rw [he_loc_eq x hx, smul_smul, mul_assoc, mul_inv_cancel₀ (hφu_ne x hx'), mul_one]
      exact (hA.eq_rankOneForm_smul_of_mul_self_ne_zero hx'.1 hx'.2 v).symm⟩, by
    rw [LieAlgebroid.anchorField_apply, he_loc_eq x hx, map_smul, ← A.anchorField_apply X₀ x]
    exact smul_ne_zero (inv_ne_zero (hφu_ne x hx')) hWx⟩
end LineBundleModel
end FAlgebroid

namespace CommAssocAlgebroid
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I]
/-- On a nontrivial finite-rank bundle, any identity section is nowhere vanishing. -/
theorem IsIdentitySection.ne_zero_at [Nontrivial F] {C : CommAssocAlgebroid I F V}
    {e : Cₛ^∞⟮I; F, V⟯} (he : C.IsIdentitySection e) (x : M) : e x ≠ 0 := fun hex ↦ by
  have : Nontrivial (V x) := ((trivializationAt F V x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F V x)).toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V x)
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v
  have hmul : C.mul e ⟨s, hs⟩ x = 0 := C.mul_apply_eq_zero_of_left hex
  rw [he.mul_left ⟨s, hs⟩] at hmul; exact hv (by simpa [hsx] using hmul)

omit [T2Space M] [FiniteDimensional ℝ F] in
private theorem existsUnique_smul_eq_at (hr : Module.finrank ℝ F = 1) {x : M} {u : V x}
    (hu : u ≠ 0) (v : V x) : ∃! c : ℝ, c • u = v := by
  have hdim : Module.finrank ℝ (V x) = 1 := ((trivializationAt F V x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F V x)).toLinearEquiv.finrank_eq.trans hr
  have ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).1 hdim v
  exact ⟨a, ha, fun c hc ↦
    sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, hc, ha, sub_self])).resolve_right hu)⟩

/-- On a rank-`1` bundle, a global identity `e` gives `C^∞(M, ℝ) ≃ₗ[C^∞(M, ℝ)] Γ(V)`. -/
def IsIdentitySection.rankOneSectionEquiv {C : CommAssocAlgebroid I F V} {e : Cₛ^∞⟮I; F, V⟯}
    (he : C.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) :
    C^∞⟮I, M; ℝ⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
  have : Nontrivial F := (Module.finrank_pos_iff (R := ℝ) (M := F)).1 (by omega)
  let coeff (Y : Cₛ^∞⟮I; F, V⟯) (x : M) : ℝ :=
    (existsUnique_smul_eq_at hr (he.ne_zero_at x) (Y x)).choose
  have hcoeff (Y) (x) : coeff Y x • e x = Y x :=
    (existsUnique_smul_eq_at hr (he.ne_zero_at x) (Y x)).choose_spec.1
  have hcoeff_unique (Y) (x) (c : ℝ) (hc : c • e x = Y x) : c = coeff Y x :=
    (existsUnique_smul_eq_at hr (he.ne_zero_at x) (Y x)).choose_spec.2 c hc
  have hcoeff_smooth (Y : Cₛ^∞⟮I; F, V⟯) : ContMDiff I 𝓘(ℝ) ∞ (coeff Y) := fun x₀ ↦ by
    let t := trivializationAt F V x₀; have hx₀t := mem_baseSet_trivializationAt F V x₀
    have hv₀ : (t (TotalSpace.mk' F x₀ (e x₀))).2 ≠ 0 :=
      fun h0 ↦ he.ne_zero_at x₀ ((t.continuousLinearEquivAt ℝ x₀ hx₀t).map_eq_zero_iff.1 h0)
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv₀
    let gY : M → ℝ := fun y ↦ ℓ (t (TotalSpace.mk' F y (Y y))).2
    let ge : M → ℝ := fun y ↦ ℓ (t (TotalSpace.mk' F y (e y))).2
    have hgY : ContMDiffAt I 𝓘(ℝ) ∞ gY x₀ := ℓ.contMDiff.contMDiffAt.comp x₀
      ((Bundle.contMDiffAt_section_iff (IB := I) (F := F) (E := V) x₀).1 (Y.contMDiff x₀))
    have hge : ContMDiffAt I 𝓘(ℝ) ∞ ge x₀ := ℓ.contMDiff.contMDiffAt.comp x₀
      ((Bundle.contMDiffAt_section_iff (IB := I) (F := F) (E := V) x₀).1 (e.contMDiff x₀))
    refine (hgY.mul (hge.inv₀ hℓ)).congr_of_eventuallyEq ?_
    filter_upwards [t.open_baseSet.mem_nhds hx₀t, hge.continuousAt.eventually_ne hℓ] with y hy hny
    have h2 : gY y = coeff Y y * ge y := by
      simpa only [gY, ge, Trivialization.continuousLinearEquivAt_apply, map_smul, smul_eq_mul] using
        congrArg (fun w : V y ↦ ℓ (t.continuousLinearEquivAt ℝ y hy w)) (hcoeff Y y).symm
    dsimp only [Pi.mul_apply, Pi.inv_apply]; rw [h2, mul_inv_cancel_right₀ hny]
  let invFn (Y : Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ := ⟨coeff Y, hcoeff_smooth Y⟩
  { toFun := fun f ↦ f • e, invFun := invFn
    left_inv := fun f ↦ by
      ext x; exact (hcoeff_unique (f • e) x (f x) (ContMDiffSection.smul_apply f e x).symm).symm
    right_inv := fun Y ↦ by
      ext x; change (invFn Y • e) x = Y x; rw [ContMDiffSection.smul_apply]; exact hcoeff Y x
    map_add' := fun f g ↦ add_smul f g e
    map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }

/-- Evaluation formula for `CommAssocAlgebroid.IsIdentitySection.rankOneSectionEquiv`. -/
@[simp] theorem IsIdentitySection.rankOneSectionEquiv_apply {C : CommAssocAlgebroid I F V}
    {e : Cₛ^∞⟮I; F, V⟯} (he : C.IsIdentitySection e) (hr : Module.finrank ℝ F = 1)
    (f : C^∞⟮I, M; ℝ⟯) : he.rankOneSectionEquiv hr f = f • e := (rfl)

/-- `rankOneSectionEquiv` sends `1` to the identity section `e`. -/
theorem IsIdentitySection.rankOneSectionEquiv_one {C : CommAssocAlgebroid I F V}
    {e : Cₛ^∞⟮I; F, V⟯} (he : C.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) :
    he.rankOneSectionEquiv hr 1 = e := by rw [rankOneSectionEquiv_apply, one_smul]

/-- Pointwise reconstruction `((he.rankOneSectionEquiv hr).symm s) • e = s`. -/
theorem IsIdentitySection.rankOneSectionEquiv_symm_smul {C : CommAssocAlgebroid I F V}
    {e : Cₛ^∞⟮I; F, V⟯} (he : C.IsIdentitySection e) (hr : Module.finrank ℝ F = 1)
    (s : Cₛ^∞⟮I; F, V⟯) : (he.rankOneSectionEquiv hr).symm s • e = s := by
  simpa only [rankOneSectionEquiv_apply] using (he.rankOneSectionEquiv hr).apply_symm_apply s

/-- `(he.rankOneSectionEquiv hr).symm` sends the identity section `e` to `1`. -/
@[simp] theorem IsIdentitySection.rankOneSectionEquiv_symm_self
    {C : CommAssocAlgebroid I F V} {e : Cₛ^∞⟮I; F, V⟯} (he : C.IsIdentitySection e)
    (hr : Module.finrank ℝ F = 1) :
    (he.rankOneSectionEquiv hr).symm e = 1 := by
  simpa only [rankOneSectionEquiv_one] using
    (he.rankOneSectionEquiv hr).symm_apply_apply (1 : C^∞⟮I, M; ℝ⟯)

/-- Inverse evaluation on multiples of `e`: `(he.rankOneSectionEquiv hr).symm (f • e) = f`. -/
theorem IsIdentitySection.rankOneSectionEquiv_symm_apply_smul
    {C : CommAssocAlgebroid I F V} {e : Cₛ^∞⟮I; F, V⟯} (he : C.IsIdentitySection e)
    (hr : Module.finrank ℝ F = 1) (f : C^∞⟮I, M; ℝ⟯) :
    (he.rankOneSectionEquiv hr).symm (f • e) = f := (he.rankOneSectionEquiv hr).symm_apply_apply f

/-- `rankOneSectionEquiv` intertwines pointwise function multiplication with `C.mul`. -/
theorem IsIdentitySection.rankOneSectionEquiv_mul {C : CommAssocAlgebroid I F V}
    {e : Cₛ^∞⟮I; F, V⟯} (he : C.IsIdentitySection e) (hr : Module.finrank ℝ F = 1)
    (f g : C^∞⟮I, M; ℝ⟯) : C.mul (he.rankOneSectionEquiv hr f) (he.rankOneSectionEquiv hr g) =
      he.rankOneSectionEquiv hr (f * g) := by
  simp only [rankOneSectionEquiv_apply, C.mul_smul_left, C.mul_smul_right, he.mul_left, smul_smul]

/-- The inverse of `rankOneSectionEquiv` is multiplicative for `C.mul`. -/
theorem IsIdentitySection.rankOneSectionEquiv_symm_mul {C : CommAssocAlgebroid I F V}
    {e : Cₛ^∞⟮I; F, V⟯} (he : C.IsIdentitySection e) (hr : Module.finrank ℝ F = 1)
    (X Y : Cₛ^∞⟮I; F, V⟯) : (he.rankOneSectionEquiv hr).symm (C.mul X Y) =
      (he.rankOneSectionEquiv hr).symm X * (he.rankOneSectionEquiv hr).symm Y := by
  apply (he.rankOneSectionEquiv hr).injective
  rw [LinearEquiv.apply_symm_apply, ← he.rankOneSectionEquiv_mul hr,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
end CommAssocAlgebroid

namespace FAlgebroid
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
private theorem wronskian_transposed_scalar
    (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) (f g h : C^∞⟮I, M; ℝ⟯) :
    h * (f * D g - g * D f) + h * (f * D g - g * D f) =
      ((h * f) * D g - g * D (h * f)) + (f * D (h * g) - (h * g) * D f) := by
  ext x; simp only [Derivation.leibniz, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]; ring

/-- In a unital transposed `F`-algebroid of rank at least `2`, the anchor vanishes identically. -/
theorem IsTransposed.anchor_eq_zero_of_two_le_finrank {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) (hr : 2 ≤ Module.finrank ℝ F) :
    A.anchor = 0 := by
  have : Nontrivial F := (Module.finrank_pos_iff (R := ℝ) (M := F)).1 (by omega)
  ext x v; by_contra h
  have h1 := hA.finrank_model_eq_one (p := x) (fun h0 ↦ h (by simp [h0]))
    ⟨e, e, by rw [he.mul_left]; exact he.ne_zero_at x⟩; omega

/-- In rank `≥ 2`, `A` equals `zeroAnchorTransposed` of `A.derivationAtIdentity e`. -/
theorem IsTransposed.eq_zeroAnchorTransposed_of_two_le_finrank {A : FAlgebroid I F V}
    (hA : A.IsTransposed) {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e)
    (hr : 2 ≤ Module.finrank ℝ F) : A = A.toCommAssocAlgebroid.zeroAnchorTransposed
      (A.derivationAtIdentity e (hA.anchor_eq_zero_of_two_le_finrank he hr))
      (A.isSectionDerivation_derivationAtIdentity hA he
        (hA.anchor_eq_zero_of_two_le_finrank he hr)) :=
  A.eq_zeroAnchorTransposed_derivationAtIdentity hA he (hA.anchor_eq_zero_of_two_le_finrank he hr)

/-- In rank `≥ 2`, `A.derivationAtIdentityBundleHom` realizes `Y ↦ [e, Y]` fiberwise. -/
theorem IsTransposed.bracket_identity_eq_derivationAtIdentityBundleHom
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] {A : FAlgebroid I F V}
    (hA : A.IsTransposed) {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e)
    (hr : 2 ≤ Module.finrank ℝ F) (Y : Cₛ^∞⟮I; F, V⟯) (x : M) : A.bracket e Y x =
      A.derivationAtIdentityBundleHom e (hA.anchor_eq_zero_of_two_le_finrank he hr) x (Y x) :=
  (A.derivationAtIdentityBundleHom_apply e (hA.anchor_eq_zero_of_two_le_finrank he hr) Y x).symm

/-- Every unital `F`-algebroid of rank `1` is automatically transposed. -/
theorem isTransposed_of_finrank_eq_one (A : FAlgebroid I F V) {e : Cₛ^∞⟮I; F, V⟯}
    (he : A.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) : A.IsTransposed :=
  A.isTransposed_iff.2 fun X Y Z ↦ by
    let eqv := he.rankOneSectionEquiv hr; let D := vectorFieldDerivation (A.anchorField e)
    have hbr (U T : Cₛ^∞⟮I; F, V⟯) :
        A.bracket U T = (eqv.symm U * D (eqv.symm T) - eqv.symm T * D (eqv.symm U)) • e := by
      conv_lhs =>
        rw [← he.rankOneSectionEquiv_symm_smul hr U, ← he.rankOneSectionEquiv_symm_smul hr T]
      exact lieAlgebroid_bracket_smul_smul_self A.toLieAlgebroid e _ _
    have hmul (U T : Cₛ^∞⟮I; F, V⟯) : A.mul U T = (eqv.symm U * eqv.symm T) • e := by
      rw [← he.rankOneSectionEquiv_apply hr, ← he.rankOneSectionEquiv_symm_mul hr,
        LinearEquiv.apply_symm_apply]
    rw [hbr X Y, hmul Z, he.rankOneSectionEquiv_symm_apply_smul, hmul Z X, hmul Z Y, hbr, hbr,
      he.rankOneSectionEquiv_symm_apply_smul, he.rankOneSectionEquiv_symm_apply_smul,
      two_smul, ← add_smul, ← add_smul]
    exact congrArg (· • e) (wronskian_transposed_scalar D (eqv.symm X) (eqv.symm Y) (eqv.symm Z))

/-- The `ℝ`-bilinear bracket on `C^∞(M, ℝ)` transported from `A.bracket` across `f ↦ f • e`. -/
def rankOneFunctionBracket (A : FAlgebroid I F V) {e : Cₛ^∞⟮I; F, V⟯}
    (he : A.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  LinearMap.mk₂ ℝ (fun f g ↦ (he.rankOneSectionEquiv hr).symm (A.bracket (f • e) (g • e)))
    (fun _ _ _ ↦ by rw [add_smul, map_add, LinearMap.add_apply, map_add])
    (fun c f g ↦ by
      rw [show (c • f) • e = c • (f • e) by ext x; simp [smul_smul], A.bracket.map_smul,
        LinearMap.smul_apply, LinearMapClass.map_smul_of_tower (he.rankOneSectionEquiv hr).symm c])
    (fun _ _ _ ↦ by rw [add_smul, map_add, map_add])
    (fun c f g ↦ by
      rw [show (c • g) • e = c • (g • e) by ext x; simp [smul_smul], map_smul,
        LinearMapClass.map_smul_of_tower (he.rankOneSectionEquiv hr).symm c])

/-- Definitional unfolding of `FAlgebroid.rankOneFunctionBracket`. -/
theorem rankOneFunctionBracket_def (A : FAlgebroid I F V) {e : Cₛ^∞⟮I; F, V⟯}
    (he : A.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) (f g : C^∞⟮I, M; ℝ⟯) :
    A.rankOneFunctionBracket he hr f g =
      (he.rankOneSectionEquiv hr).symm (A.bracket (f • e) (g • e)) := (rfl)

/-- Evaluation formula for `FAlgebroid.rankOneFunctionBracket`. -/
@[simp] theorem rankOneFunctionBracket_apply (A : FAlgebroid I F V) {e : Cₛ^∞⟮I; F, V⟯}
    (he : A.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) (f g : C^∞⟮I, M; ℝ⟯) :
    A.rankOneFunctionBracket he hr f g = f * vectorFieldDerivation (A.anchorField e) g -
      g * vectorFieldDerivation (A.anchorField e) f := by
  rw [rankOneFunctionBracket_def, lieAlgebroid_bracket_smul_smul_self A.toLieAlgebroid e f g,
    he.rankOneSectionEquiv_symm_apply_smul]

/-- **Jacobi identification**: `rankOneFunctionBracket` equals `jacobiOfBiderivationReeb 0 D`. -/
theorem rankOneFunctionBracket_eq_jacobiOfBiderivationReeb (A : FAlgebroid I F V)
    {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) :
    A.rankOneFunctionBracket he hr =
      LinearMap.jacobiOfBiderivationReeb 0 (vectorFieldDerivation (A.anchorField e)) := by
  ext f g; simp

/-- The transported function bracket is an algebraic Kirillov–Lichnerowicz Jacobi bracket. -/
theorem isJacobiBracket_rankOneFunctionBracket (A : FAlgebroid I F V) {e : Cₛ^∞⟮I; F, V⟯}
    (he : A.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) :
    (A.rankOneFunctionBracket he hr).IsJacobiBracket := by
  rw [A.rankOneFunctionBracket_eq_jacobiOfBiderivationReeb he hr]
  exact isJacobiBracket_wronskian (A.anchorField e)

/-- The Lichnerowicz biderivation part of `A.rankOneFunctionBracket he hr` vanishes. -/
theorem biderivationPart_rankOneFunctionBracket (A : FAlgebroid I F V) {e : Cₛ^∞⟮I; F, V⟯}
    (he : A.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) :
    (A.isJacobiBracket_rankOneFunctionBracket he hr).biderivationPart = 0 := by
  ext f g; simp [LinearMap.IsJacobiBracket.biderivationPart_apply, Derivation.map_one_eq_zero]

/-- The Lichnerowicz Reeb derivation is `vectorFieldDerivation (A.anchorField e)`. -/
theorem reebDerivation_rankOneFunctionBracket (A : FAlgebroid I F V) {e : Cₛ^∞⟮I; F, V⟯}
    (he : A.IsIdentitySection e) (hr : Module.finrank ℝ F = 1) :
    (A.isJacobiBracket_rankOneFunctionBracket he hr).reebDerivation =
      vectorFieldDerivation (A.anchorField e) := by
  ext f; simp only [LinearMap.IsJacobiBracket.reebDerivation_apply, rankOneFunctionBracket_apply,
    one_mul, Derivation.map_one_eq_zero, mul_zero, sub_zero]

/-- **Global unital dichotomy**: either rank `≥ 2` with zero anchor or rank `1` Wronskian. -/
theorem IsTransposed.unital_dichotomy {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) (hpos : 1 ≤ Module.finrank ℝ F) :
    Xor (2 ≤ Module.finrank ℝ F ∧ A.anchor = 0 ∧
        ∀ X Y : Cₛ^∞⟮I; F, V⟯, A.bracket X Y = A.mul X (A.bracket e Y) - A.mul Y (A.bracket e X))
      (Module.finrank ℝ F = 1 ∧ (∀ x : M, e x ≠ 0) ∧ ∀ f g : C^∞⟮I, M; ℝ⟯,
        A.mul (f • e) (g • e) = (f * g) • e ∧ A.anchorField (f • e) = f • A.anchorField e ∧
        A.bracket (f • e) (g • e) =
          (f * vectorFieldDerivation (A.anchorField e) g -
            g * vectorFieldDerivation (A.anchorField e) f) • e) := by
  have : Nontrivial F := (Module.finrank_pos_iff (R := ℝ) (M := F)).1 (by omega)
  by_cases hr : Module.finrank ℝ F = 1
  · exact Or.inr ⟨⟨hr, he.ne_zero_at, fun f g ↦
      ⟨by rw [A.mul_smul_left, A.mul_smul_right, he.mul_left, smul_smul],
        map_smul A.anchorField f e, lieAlgebroid_bracket_smul_smul_self A.toLieAlgebroid e f g⟩⟩,
      fun ⟨_h2, _⟩ ↦ by omega⟩
  · have hr2 : 2 ≤ Module.finrank ℝ F := by omega
    exact Or.inl ⟨⟨hr2, hA.anchor_eq_zero_of_two_le_finrank he hr2,
      fun X Y ↦ hA.bracket_eq_of_isIdentitySection he X Y⟩, fun ⟨h1, _⟩ ↦ hr h1⟩
end FAlgebroid

namespace FManifold
section TangentCharacterization
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
/-- On a `0`-dimensional manifold, every `F`-manifold has a transposed tangent `F`-algebroid. -/
theorem tangentFAlgebroid_isTransposed_of_finrank_eq_zero (FM : FManifold I M)
    (h0 : Module.finrank ℝ E = 0) : FM.tangentFAlgebroid.IsTransposed := by
  have : Subsingleton E := Module.finrank_zero_iff.1 h0
  exact FM.tangentFAlgebroid.isTransposed_iff.2 fun _ _ _ ↦ by
    ext x
    have : Subsingleton (TangentSpace I x) := ((trivializationAt E (TangentSpace I)
      x).continuousLinearEquivAt ℝ x
        (mem_baseSet_trivializationAt E (TangentSpace I) x)).toEquiv.subsingleton
    exact Subsingleton.elim _ _

/-- **Tangent `F`-manifold characterization (`dim M ≤ 1`)**: transposed iff `finrank ℝ E ≤ 1`. -/
theorem isTransposed_tangentFAlgebroid_iff_le_one [T2Space M] [Nonempty M] (FM : FManifold I M)
    {e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (he : FM.IsIdentitySection e) :
    FM.tangentFAlgebroid.IsTransposed ↔ Module.finrank ℝ E ≤ 1 := by
  have he' : FM.tangentFAlgebroid.IsIdentitySection e :=
    (FM.tangentFAlgebroid.isIdentitySection_iff e).2 fun X ↦ by
      simpa only [FM.tangentFAlgebroid_toCommAssocAlgebroid] using he.mul_left X
  refine ⟨fun hT ↦ ?_, fun hle ↦ ?_⟩
  · by_contra h; have hr2 : 2 ≤ Module.finrank ℝ E := Nat.lt_of_not_ge h
    have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).1 (by omega)
    have hρ : FM.tangentFAlgebroid.anchor = 0 := hT.anchor_eq_zero_of_two_le_finrank he' hr2
    obtain ⟨p⟩ := ‹Nonempty M›
    have : Nontrivial (TangentSpace I p) := ((trivializationAt E (TangentSpace I)
      p).continuousLinearEquivAt ℝ p
        (mem_baseSet_trivializationAt E (TangentSpace I) p)).toEquiv.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I p)
    have h0 : FM.tangentFAlgebroid.anchor p v = 0 := by rw [hρ]; simp
    have hid : FM.tangentFAlgebroid.anchor p v = v := by
      simpa only [FM.tangentFAlgebroid_toLieAlgebroid] using LieAlgebroid.tangent_anchor_apply p v
    exact hv (hid.symm.trans h0)
  · by_cases h0 : Module.finrank ℝ E = 0
    · exact FM.tangentFAlgebroid_isTransposed_of_finrank_eq_zero h0
    · exact FM.tangentFAlgebroid.isTransposed_of_finrank_eq_one he' (by omega)

/-- **Tangent `F`-manifold characterization (`dim M ≥ 1`)**: transposed iff `finrank ℝ E = 1`. -/
theorem isTransposed_tangentFAlgebroid_iff [T2Space M] [Nonempty M] (FM : FManifold I M)
    {e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (he : FM.IsIdentitySection e)
    (hdim : 1 ≤ Module.finrank ℝ E) :
    FM.tangentFAlgebroid.IsTransposed ↔ Module.finrank ℝ E = 1 := by
  rw [FM.isTransposed_tangentFAlgebroid_iff_le_one he]; omega

/-- **Tangent `F`-manifold characterization (`[Nontrivial E]` form)**. -/
theorem isTransposed_tangentFAlgebroid_iff_of_nontrivial [T2Space M] [Nonempty M] [Nontrivial E]
    (FM : FManifold I M) {e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (he : FM.IsIdentitySection e) :
    FM.tangentFAlgebroid.IsTransposed ↔ Module.finrank ℝ E = 1 :=
  FM.isTransposed_tangentFAlgebroid_iff he (Module.finrank_pos (R := ℝ) (M := E))
end TangentCharacterization
end FManifold
end ClassificationTheory

namespace FManifold
section Witnesses
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "Cℝ" => C^∞⟮IR, ℝ; ℝ⟯
local notation "Vℝ" => Cₛ^∞⟮IR; ℝ, (TangentSpace IR : ℝ → Type _)⟯
local notation "Plane" => ℝ × ℝ
local notation "IPlane" => 𝓘(ℝ, ℝ × ℝ)
local notation "CP" => C^∞⟮IPlane, Plane; ℝ⟯
local notation "VP" => Cₛ^∞⟮IPlane; Plane, (TangentSpace IPlane : Plane → Type _)⟯

private def realLineCoord : Vℝ →ₗ[Cℝ] Cℝ where
  toFun X := ⟨fun x ↦ (X x : ℝ),
    contMDiff_iff_contDiff.2 (contMDiff_vectorSpace_iff_contDiff.1 X.contMDiff)⟩
  map_add' _ _ := by ext x; rfl
  map_smul' f X := ContMDiffMap.ext fun x ↦ by
    change ((f • X) x : TangentSpace IR x) = f x • X x; exact ContMDiffSection.smul_apply f X x

/-- The constant coordinate vector field `∂_u` on `ℝ`. -/
def realLineIdentity : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯ :=
  ⟨fun _ ↦ (1 : ℝ), contMDiff_vectorSpace_iff_contDiff.2 contDiff_const⟩

/-- Pointwise evaluation of `FManifold.realLineIdentity`. -/
@[simp] theorem realLineIdentity_apply (x : ℝ) : realLineIdentity x = (1 : ℝ) := (rfl)

@[simp] private theorem realLineCoord_apply (X : Vℝ) (x : ℝ) : realLineCoord X x = (X x : ℝ) :=
  (rfl)

@[simp] private theorem realLineCoord_identity : realLineCoord realLineIdentity = 1 := by ext x; rfl

private theorem realLineCoord_injective : Function.Injective realLineCoord :=
  fun _ _ h ↦ by ext x; exact congrArg (fun f : Cℝ ↦ f x) h

private def realLineCommAssoc : CommAssocAlgebroid IR ℝ (TangentSpace IR : ℝ → Type _) where
  mul := LinearMap.mk₂ Cℝ (fun X Y ↦ (realLineCoord X * realLineCoord Y) • realLineIdentity)
    (fun _ _ _ ↦ by simp [add_mul, add_smul])
    (fun _ _ _ ↦ by simp [smul_eq_mul, _root_.mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm, mul_smul])
  mul_comm _ _ := by simp [_root_.mul_comm]
  mul_assoc _ _ _ := realLineCoord_injective <| by simp [smul_eq_mul]; ring

/-- Positive nontrivial 1D witness: unital `F`-manifold on `ℝ` with identity `∂_u`. -/
def realLine : FManifold 𝓘(ℝ, ℝ) ℝ where
  toCommAssocAlgebroid := realLineCommAssoc
  hertlingManin := by
    let T := LieAlgebroid.tangent IR ℝ
    let D := vectorFieldDerivation (T.anchorField realLineIdentity)
    have hsm (X) : X = realLineCoord X • realLineIdentity := realLineCoord_injective <| by simp
    have hbr (X Y) : T.bracket X Y =
        (realLineCoord X * D (realLineCoord Y) -
          realLineCoord Y * D (realLineCoord X)) • realLineIdentity := by
      conv_lhs => rw [hsm X, hsm Y]
      exact lieAlgebroid_bracket_smul_smul_self T realLineIdentity _ _
    simpa only [FAlgebroid.ofTransposed_toLieAlgebroid,
      FAlgebroid.ofTransposed_toCommAssocAlgebroid] using
      (FAlgebroid.ofTransposed T realLineCommAssoc fun X Y Z ↦ by
        change (2 : ℝ) • ((realLineCoord Z * realLineCoord (T.bracket X Y)) • realLineIdentity) =
          T.bracket ((realLineCoord Z * realLineCoord X) • realLineIdentity) Y +
            T.bracket X ((realLineCoord Z * realLineCoord Y) • realLineIdentity)
        rw [hbr X Y, hbr ((realLineCoord Z * realLineCoord X) • realLineIdentity) Y,
          hbr X ((realLineCoord Z * realLineCoord Y) • realLineIdentity)]
        simp only [map_smul, realLineCoord_identity, smul_eq_mul, mul_one, two_smul, ← add_smul]
        exact congrArg (· • realLineIdentity) (FAlgebroid.wronskian_transposed_scalar D
          (realLineCoord X) (realLineCoord Y) (realLineCoord Z))).hertlingManin

/-- Pointwise evaluation of multiplication in `FManifold.realLine`. -/
@[simp] theorem realLine_mul_apply
    (X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯) (x : ℝ) :
    realLine.mul X Y x = @HMul.hMul ℝ ℝ ℝ _ (X x) (Y x) := by
  change realLineCoord (realLineCommAssoc.mul X Y) x = _
  simp [realLineCommAssoc]

/-- `FManifold.realLineIdentity` is an identity vector field of `FManifold.realLine`. -/
theorem realLineIdentity_isIdentity : realLine.IsIdentitySection realLineIdentity :=
  (realLine.isIdentitySection_iff realLineIdentity).2 fun X ↦ realLineCoord_injective <| by
    change realLineCoord (realLineCommAssoc.mul realLineIdentity X) = realLineCoord X
    simp [realLineCommAssoc]

/-- `FManifold.realLine` has a transposed tangent `F`-algebroid. -/
theorem realLine_tangentFAlgebroid_isTransposed : realLine.tangentFAlgebroid.IsTransposed :=
  (realLine.isTransposed_tangentFAlgebroid_iff_of_nontrivial realLineIdentity_isIdentity).2
    (Module.finrank_self ℝ)

/-- The tangent `F`-algebroid of `FManifold.realLine` has a nonvanishing Wronskian bracket. -/
theorem realLine_tangentFAlgebroid_bracket_ne_zero :
    realLine.tangentFAlgebroid.bracket ≠ 0 := fun h0 ↦ by
  let u : Cℝ := ⟨id, contMDiff_id⟩
  have h' : (LieAlgebroid.tangent IR ℝ).bracket
      ((1 : Cℝ) • realLineIdentity) (u • realLineIdentity) = 0 := by
    simpa only [realLine.tangentFAlgebroid_toLieAlgebroid] using
      (show realLine.tangentFAlgebroid.bracket
        ((1 : Cℝ) • realLineIdentity) (u • realLineIdentity) = 0 by rw [h0]; simp)
  have h1 : realLineCoord ((LieAlgebroid.tangent IR ℝ).bracket
      ((1 : Cℝ) • realLineIdentity) (u • realLineIdentity)) 0 = 0 := by
    rw [h', LinearMap.map_zero]; rfl
  have hbr := congrArg (fun S ↦ realLineCoord S 0)
    (lieAlgebroid_bracket_smul_smul_self (LieAlgebroid.tangent IR ℝ) realLineIdentity 1 u)
  rw [h1, map_smul, realLineCoord_identity] at hbr
  have hdu : vectorFieldDerivation
      ((LieAlgebroid.tangent IR ℝ).anchorField realLineIdentity) u 0 = 1 := by
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply, LieAlgebroid.anchorField_apply,
      LieAlgebroid.tangent_anchor_apply, mvfderiv_eq_fderiv_apply]
    change fderiv ℝ id 0 (1 : ℝ) = 1; simp
  simp [hdu, Derivation.map_one_eq_zero] at hbr

private def realPlanePair (f g : CP) : VP :=
  ⟨fun p ↦ (f p, g p), contMDiff_vectorSpace_iff_contDiff.2
    ((contMDiff_iff_contDiff.1 f.contMDiff).prodMk (contMDiff_iff_contDiff.1 g.contMDiff))⟩

private def realPlaneProj (pr : Plane →L[ℝ] ℝ) : VP →ₗ[CP] CP where
  toFun X := ⟨fun p ↦ pr (X p),
    contMDiff_iff_contDiff.2 (pr.contDiff.comp (contMDiff_vectorSpace_iff_contDiff.1 X.contMDiff))⟩
  map_add' _ _ := by ext p; exact pr.map_add _ _
  map_smul' f X := ContMDiffMap.ext fun p ↦ by
    have hsm : ((f • X) p : Plane) = f p • (X p : Plane) := ContMDiffSection.smul_apply f X p
    exact congrArg pr hsm |>.trans (pr.map_smul (f p) (X p : Plane))

private abbrev realPlaneFst := realPlaneProj (ContinuousLinearMap.fst ℝ ℝ ℝ)

private abbrev realPlaneSnd := realPlaneProj (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] private theorem realPlaneFst_pair (f g : CP) : realPlaneFst (realPlanePair f g) = f := by
  ext p; rfl

@[simp] private theorem realPlaneSnd_pair (f g : CP) : realPlaneSnd (realPlanePair f g) = g := by
  ext p; rfl

private theorem realPlane_ext {X Y : VP} (h1 : realPlaneFst X = realPlaneFst Y)
    (h2 : realPlaneSnd X = realPlaneSnd Y) : X = Y :=
  ContMDiffSection.ext fun p ↦ Prod.ext (congrArg (· p) h1) (congrArg (· p) h2)

private def realPlaneCommAssoc :
    CommAssocAlgebroid IPlane Plane (TangentSpace IPlane : Plane → Type _) where
  mul := LinearMap.mk₂ CP (fun X Y ↦ realPlanePair (realPlaneFst X * realPlaneFst Y)
      (realPlaneSnd X * realPlaneSnd Y))
    (fun _ _ _ ↦ realPlane_ext (by simp [add_mul]) (by simp [add_mul]))
    (fun _ _ _ ↦ realPlane_ext
      (by simp [smul_eq_mul, _root_.mul_assoc]) (by simp [smul_eq_mul, _root_.mul_assoc]))
    (fun _ _ _ ↦ realPlane_ext (by simp [mul_add]) (by simp [mul_add]))
    (fun _ _ _ ↦ realPlane_ext
      (by simp [smul_eq_mul, mul_left_comm]) (by simp [smul_eq_mul, mul_left_comm]))
  mul_comm _ _ := realPlane_ext (by simp [_root_.mul_comm]) (by simp [_root_.mul_comm])
  mul_assoc _ _ _ := realPlane_ext (by simp [_root_.mul_assoc]) (by simp [_root_.mul_assoc])

/-- The constant identity vector field `(1, 1)` of `FManifold.realPlane`. -/
def realPlaneIdentity : Cₛ^∞⟮IPlane; Plane, (TangentSpace IPlane : Plane → Type _)⟯ :=
  realPlanePair 1 1

/-- Pointwise evaluation of `FManifold.realPlaneIdentity`. -/
@[simp] theorem realPlaneIdentity_apply (p : ℝ × ℝ) :
    realPlaneIdentity p = ((1 : ℝ), (1 : ℝ)) := (rfl)

private def realPlaneE₁ : VP := realPlanePair 1 0

private def realPlaneE₂ : VP := realPlanePair 0 1

private abbrev realPlaneDeriv (E₀ : VP) :=
  vectorFieldDerivation ((LieAlgebroid.tangent IPlane Plane).anchorField E₀)

private theorem realPlane_bracket_eq (A B : VP) :
    (LieAlgebroid.tangent IPlane Plane).bracket A B = realPlanePair
      (realPlaneFst A * realPlaneDeriv realPlaneE₁ (realPlaneFst B) +
        realPlaneSnd A * realPlaneDeriv realPlaneE₂ (realPlaneFst B) -
        realPlaneFst B * realPlaneDeriv realPlaneE₁ (realPlaneFst A) -
        realPlaneSnd B * realPlaneDeriv realPlaneE₂ (realPlaneFst A))
      (realPlaneFst A * realPlaneDeriv realPlaneE₁ (realPlaneSnd B) +
        realPlaneSnd A * realPlaneDeriv realPlaneE₂ (realPlaneSnd B) -
        realPlaneFst B * realPlaneDeriv realPlaneE₁ (realPlaneSnd A) -
        realPlaneSnd B * realPlaneDeriv realPlaneE₂ (realPlaneSnd A)) := by
  have he₁₂ : (LieAlgebroid.tangent IPlane Plane).bracket realPlaneE₁ realPlaneE₂ = 0 := by
    ext p; rw [LieAlgebroid.tangent_bracket_apply]
    exact VectorField.mlieBracket_const_model_space ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) p
  have he₂₁ : (LieAlgebroid.tangent IPlane Plane).bracket realPlaneE₂ realPlaneE₁ = 0 := by
    rw [LieAlgebroid.bracket_swap, he₁₂, neg_zero]
  have had (E₀) (f : CP) :
      (LieAlgebroid.tangent IPlane Plane).anchorDeriv E₀ f = realPlaneDeriv E₀ f := by
    ext p; rw [LieAlgebroid.anchorDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      LieAlgebroid.anchorField_apply]
  have hdec (S) : S = realPlaneFst S • realPlaneE₁ + realPlaneSnd S • realPlaneE₂ :=
    realPlane_ext (by simp [realPlaneE₁, realPlaneE₂]) (by simp [realPlaneE₁, realPlaneE₂])
  conv_lhs => rw [hdec A, hdec B]
  simp only [map_add, LinearMap.add_apply, LieAlgebroid.bracket_smul_left,
    LieAlgebroid.bracket_smul_right, LieAlgebroid.bracket_self, smul_zero]
  rw [he₁₂, he₂₁]; simp only [smul_zero, LieAlgebroid.anchorDeriv_smul_left]; simp only [had]
  exact realPlane_ext (by simp [realPlaneE₁, realPlaneE₂, smul_eq_mul]; ring)
    (by simp [realPlaneE₁, realPlaneE₂, smul_eq_mul]; ring)

/-- Negative 2D witness: the semisimple unital `F`-manifold on `ℝ × ℝ`. -/
def realPlane : FManifold IPlane Plane where
  toCommAssocAlgebroid := realPlaneCommAssoc
  hertlingManin X Y Z W := realPlane_ext
    (by simp only [map_sub, map_add, realPlaneCommAssoc, LinearMap.mk₂_apply,
          realPlane_bracket_eq, realPlaneFst_pair, Derivation.leibniz, smul_eq_mul]; ring)
    (by simp only [map_sub, map_add, realPlaneCommAssoc, LinearMap.mk₂_apply,
          realPlane_bracket_eq, realPlaneSnd_pair, Derivation.leibniz, smul_eq_mul]; ring)

/-- Pointwise evaluation of multiplication in `FManifold.realPlane`. -/
@[simp] theorem realPlane_mul_apply
    (X Y : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)⟯)
    (p : ℝ × ℝ) :
    realPlane.mul X Y p = (((X p).1 * (Y p).1, (X p).2 * (Y p).2) : ℝ × ℝ) := by
  change (realPlaneCommAssoc.mul X Y p : ℝ × ℝ) = _
  simp [realPlaneCommAssoc, realPlanePair]; rfl

/-- `FManifold.realPlaneIdentity` is an identity vector field of `FManifold.realPlane`. -/
theorem realPlaneIdentity_isIdentity : realPlane.IsIdentitySection realPlaneIdentity :=
  (realPlane.isIdentitySection_iff realPlaneIdentity).2 fun X ↦ realPlane_ext
    (by simp [realPlane, realPlaneCommAssoc, realPlaneIdentity])
    (by simp [realPlane, realPlaneCommAssoc, realPlaneIdentity])

/-- The 2D semisimple `F`-manifold `FManifold.realPlane` is not transposed. -/
theorem not_isTransposed_realPlane_tangentFAlgebroid :
    ¬ realPlane.tangentFAlgebroid.IsTransposed := by
  rw [realPlane.isTransposed_tangentFAlgebroid_iff_of_nontrivial realPlaneIdentity_isIdentity]
  simp [Module.finrank_prod]
end Witnesses
end FManifold
end PaperLib.Manifold
