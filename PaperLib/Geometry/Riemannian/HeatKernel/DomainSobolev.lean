/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Dirichlet Sobolev Space `H¹₀(Ω)`, Precompact Exhaustions, and Dirichlet Resolvent

This module develops the Dirichlet Sobolev space `DomainH10 I Ω` on open subsets `Ω : Opens M` of
general (possibly noncompact) smooth boundaryless Riemannian manifolds `(M, g)`, precompact open
exhaustions, and the Lax–Milgram Dirichlet resolvent `(L_Ω + λ)⁻¹`, under standard Lean axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.RiemannianGeometry

/-! ### Section 1: Compactly Supported Smooth Functions and `DomainH10` -/

section DomainSmoothCompactDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Submodule of smooth real functions on `M` with compact support contained in `Ω : Opens M`. -/
def domainSmoothCompactSubmodule (Ω : Opens M) : Submodule ℝ C^∞⟮I, M; ℝ⟯ where
  carrier := {u | HasCompactSupport (u : M → ℝ) ∧ tsupport (u : M → ℝ) ⊆ (Ω : Set M)}
  add_mem' {u v} hu hv :=
    ⟨hu.1.add hv.1, (tsupport_add (u : M → ℝ) (v : M → ℝ)).trans (union_subset hu.2 hv.2)⟩
  zero_mem' := ⟨HasCompactSupport.zero, by simp [tsupport_zero]⟩
  smul_mem' c {u} hu :=
    ⟨hu.1.smul_left, (tsupport_smul_subset_right (fun _ : M ↦ c) (u : M → ℝ)).trans hu.2⟩

/-- Smooth compactly supported functions inside an open subset `Ω : Opens M`. -/
abbrev DomainSmoothCompact (Ω : Opens M) : Type _ := domainSmoothCompactSubmodule I Ω

variable {I} {Ω : Opens M}

@[simp] theorem mem_domainSmoothCompactSubmodule_iff {u : C^∞⟮I, M; ℝ⟯} :
    u ∈ domainSmoothCompactSubmodule I Ω ↔
      HasCompactSupport (u : M → ℝ) ∧ tsupport (u : M → ℝ) ⊆ (Ω : Set M) := Iff.rfl

instance : DFunLike (DomainSmoothCompact I Ω) M (fun _ ↦ ℝ) where
  coe u := (u.val : M → ℝ)
  coe_injective _ _ h := Subtype.ext (DFunLike.ext _ _ (congrFun h))

/-- Construct an element of `DomainSmoothCompact I Ω` from a smooth map and support proofs. -/
def DomainSmoothCompact.mk (f : C^∞⟮I, M; ℝ⟯) (hsupp : HasCompactSupport (f : M → ℝ))
    (htsupp : tsupport (f : M → ℝ) ⊆ (Ω : Set M)) : DomainSmoothCompact I Ω :=
  ⟨f, hsupp, htsupp⟩

@[ext] theorem DomainSmoothCompact.ext {u v : DomainSmoothCompact I Ω} (h : ∀ x, u x = v x) :
    u = v := DFunLike.ext u v h

@[simp] theorem DomainSmoothCompact.coe_zero : ⇑(0 : DomainSmoothCompact I Ω) = 0 := (rfl)

@[simp] theorem DomainSmoothCompact.coe_add (u v : DomainSmoothCompact I Ω) :
    ⇑(u + v) = ⇑u + ⇑v := (rfl)

@[simp] theorem DomainSmoothCompact.coe_neg (u : DomainSmoothCompact I Ω) : ⇑(-u) = -⇑u := (rfl)

@[simp] theorem DomainSmoothCompact.coe_sub (u v : DomainSmoothCompact I Ω) :
    ⇑(u - v) = ⇑u - ⇑v := (rfl)

@[simp] theorem DomainSmoothCompact.coe_smul (c : ℝ) (u : DomainSmoothCompact I Ω) :
    ⇑(c • u) = c • ⇑u := (rfl)

@[simp] theorem DomainSmoothCompact.coe_mk (f : C^∞⟮I, M; ℝ⟯) (hsupp) (htsupp) :
    ⇑(DomainSmoothCompact.mk (I := I) (Ω := Ω) f hsupp htsupp) = (f : M → ℝ) := (rfl)

theorem DomainSmoothCompact.contMDiff (u : DomainSmoothCompact I Ω) :
    ContMDiff I 𝓘(ℝ) ∞ (u : M → ℝ) := u.val.contMDiff

theorem DomainSmoothCompact.continuous (u : DomainSmoothCompact I Ω) :
    Continuous (u : M → ℝ) := u.contMDiff.continuous

@[simp] theorem DomainSmoothCompact.hasCompactSupport (u : DomainSmoothCompact I Ω) :
    HasCompactSupport (u : M → ℝ) := u.property.1

@[simp] theorem DomainSmoothCompact.tsupport_subset (u : DomainSmoothCompact I Ω) :
    tsupport (u : M → ℝ) ⊆ (Ω : Set M) := u.property.2

theorem DomainSmoothCompact.eq_zero_of_notMem (u : DomainSmoothCompact I Ω) {x : M}
    (hx : x ∉ (Ω : Set M)) : u x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (u.tsupport_subset h)

/-- Monotone inclusion `DomainSmoothCompact I Ω₁ →ₗ[ℝ] DomainSmoothCompact I Ω₂` for `Ω₁ ≤ Ω₂`. -/
def DomainSmoothCompact.inclusion {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) :
    DomainSmoothCompact I Ω₁ →ₗ[ℝ] DomainSmoothCompact I Ω₂ where
  toFun u := ⟨u.val, u.hasCompactSupport, u.tsupport_subset.trans h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem DomainSmoothCompact.inclusion_apply {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (u : DomainSmoothCompact I Ω₁) (x : M) : inclusion (I := I) h u x = u x := (rfl)

end DomainSmoothCompactDef

section DomainH10Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pre-completion inner product space for `DomainH10 I Ω`. -/
def PreDomainH10 (Ω : Opens M) : Type _ := DomainSmoothCompact I Ω

instance (Ω : Opens M) : AddCommGroup (PreDomainH10 I Ω) :=
  inferInstanceAs (AddCommGroup (DomainSmoothCompact I Ω))

instance (Ω : Opens M) : Module ℝ (PreDomainH10 I Ω) :=
  inferInstanceAs (Module ℝ (DomainSmoothCompact I Ω))

namespace PreDomainH10

variable {I} {Ω : Opens M}

/-- Identification of `DomainSmoothCompact I Ω` with `PreDomainH10 I Ω`. -/
def toPre : DomainSmoothCompact I Ω ≃ₗ[ℝ] PreDomainH10 I Ω := LinearEquiv.refl ℝ _

/-- Identification of `PreDomainH10 I Ω` with `DomainSmoothCompact I Ω`. -/
def ofPre : PreDomainH10 I Ω ≃ₗ[ℝ] DomainSmoothCompact I Ω := toPre.symm

@[simp] theorem toPre_ofPre (u : PreDomainH10 I Ω) : toPre (ofPre u) = u := (rfl)

@[simp] theorem ofPre_toPre (u : DomainSmoothCompact I Ω) : ofPre (toPre u) = u := (rfl)

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma integrable_mul (u v : DomainSmoothCompact I Ω) :
    Integrable (fun x ↦ u x * v x) (riemannianVolume I M) :=
  (u.continuous.mul v.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right

private lemma integrable_inner_grad (u v : DomainSmoothCompact I Ω) :
    Integrable (fun x ↦ ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ)
      (riemannianVolume I M) :=
  (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
    (v.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
    (u.hasCompactSupport.inner_mgradient (I := I) (mgradient I (v : M → ℝ)))

/-- The `H¹` pre-inner product `∫ u v dV + ∫ ⟪∇u, ∇v⟫ dV` on `PreDomainH10 I Ω`. -/
abbrev preInner : PreInnerProductSpace.Core ℝ (PreDomainH10 I Ω) where
  inner u v :=
    (∫ x, ofPre u x * ofPre v x ∂riemannianVolume I M) +
      ∫ x, ⟪mgradient I (ofPre u : M → ℝ) x, mgradient I (ofPre v : M → ℝ) x⟫_ℝ
        ∂riemannianVolume I M
  conj_inner_symm u v := by simp only [conj_trivial, mul_comm, real_inner_comm]
  re_inner_nonneg u := add_nonneg (integral_nonneg fun x ↦ mul_self_nonneg _)
    (integral_nonneg fun _ ↦ real_inner_self_nonneg)
  add_left u v w := by
    have h1 : ∫ x, (ofPre (u + v) x) * ofPre w x ∂riemannianVolume I M =
        (∫ x, ofPre u x * ofPre w x ∂riemannianVolume I M) +
          ∫ x, ofPre v x * ofPre w x ∂riemannianVolume I M := by
      simp only [map_add, DomainSmoothCompact.coe_add, Pi.add_apply, add_mul]
      exact integral_add (integrable_mul (ofPre u) (ofPre w)) (integrable_mul (ofPre v) (ofPre w))
    have h2 : ∫ x, ⟪mgradient I (ofPre (u + v) : M → ℝ) x, mgradient I (ofPre w : M → ℝ) x⟫_ℝ
          ∂riemannianVolume I M =
        (∫ x, ⟪mgradient I (ofPre u : M → ℝ) x, mgradient I (ofPre w : M → ℝ) x⟫_ℝ
          ∂riemannianVolume I M) +
          ∫ x, ⟪mgradient I (ofPre v : M → ℝ) x, mgradient I (ofPre w : M → ℝ) x⟫_ℝ
            ∂riemannianVolume I M := by
      rw [map_add, DomainSmoothCompact.coe_add,
        mgradient_add (((ofPre u).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          (((ofPre v).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)]
      simp only [Pi.add_apply, inner_add_left]
      exact integral_add (integrable_inner_grad (ofPre u) (ofPre w))
        (integrable_inner_grad (ofPre v) (ofPre w))
    rw [h1, h2]; ring
  smul_left u v r := by
    simp only [map_smul, DomainSmoothCompact.coe_smul, mgradient_smul, Pi.smul_apply, smul_eq_mul,
      inner_smul_left, conj_trivial, mul_assoc, integral_const_mul]
    ring

instance : SeminormedAddCommGroup (PreDomainH10 I Ω) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner)

instance : InnerProductSpace ℝ (PreDomainH10 I Ω) := InnerProductSpace.ofCore preInner

theorem inner_toPre (u v : DomainSmoothCompact I Ω) :
    ⟪toPre u, toPre v⟫_ℝ =
      (∫ x, u x * v x ∂riemannianVolume I M) +
        ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ
          ∂riemannianVolume I M := (rfl)

end PreDomainH10

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Canonical Sobolev space `H¹₀(Ω)` as the Hilbert completion of `PreDomainH10 I Ω`. -/
abbrev DomainH10 (Ω : Opens M) := UniformSpace.Completion (PreDomainH10 I Ω)

namespace DomainH10

variable {I} {Ω : Opens M}

/-- Canonical linear inclusion `DomainSmoothCompact I Ω →ₗ[ℝ] DomainH10 I Ω`. -/
def ofSmoothCompact : DomainSmoothCompact I Ω →ₗ[ℝ] DomainH10 I Ω :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ PreDomainH10.toPre.toLinearMap

theorem ofSmoothCompact_apply (u : DomainSmoothCompact I Ω) :
    ofSmoothCompact u = ((PreDomainH10.toPre u : PreDomainH10 I Ω) : DomainH10 I Ω) := (rfl)

@[simp] theorem inner_ofSmoothCompact (u v : DomainSmoothCompact I Ω) :
    ⟪ofSmoothCompact u, ofSmoothCompact v⟫_ℝ =
      (∫ x, u x * v x ∂riemannianVolume I M) +
        ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ
          ∂riemannianVolume I M := by
  rw [ofSmoothCompact_apply, ofSmoothCompact_apply, UniformSpace.Completion.inner_coe,
    PreDomainH10.inner_toPre]

theorem norm_ofSmoothCompact_sq (u : DomainSmoothCompact I Ω) :
    ‖ofSmoothCompact u‖ ^ 2 =
      (∫ x, u x * u x ∂riemannianVolume I M) +
        ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (u : M → ℝ) x⟫_ℝ
          ∂riemannianVolume I M := by
  rw [← real_inner_self_eq_norm_sq, inner_ofSmoothCompact]

theorem denseRange_ofSmoothCompact : DenseRange (ofSmoothCompact (I := I) (Ω := Ω)) :=
  UniformSpace.Completion.denseRange_coe.comp PreDomainH10.toPre.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

@[elab_as_elim]
theorem induction_on {p : DomainH10 I Ω → Prop} (w : DomainH10 I Ω) (hp : IsClosed {w | p w})
    (h : ∀ u : DomainSmoothCompact I Ω, p (ofSmoothCompact u)) : p w :=
  denseRange_ofSmoothCompact.induction_on w hp h

private lemma memLp_smoothCompact (u : DomainSmoothCompact I Ω) :
    MemLp (u : M → ℝ) 2 (riemannianVolume I M) :=
  u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport

private def preToLpLinear : PreDomainH10 I Ω →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M) where
  toFun u := (memLp_smoothCompact (PreDomainH10.ofPre u)).toLp (PreDomainH10.ofPre u : M → ℝ)
  map_add' u v := by
    have hu := memLp_smoothCompact (PreDomainH10.ofPre u)
    have hv := memLp_smoothCompact (PreDomainH10.ofPre v)
    have huv := memLp_smoothCompact (PreDomainH10.ofPre (u + v))
    apply Lp.ext
    filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _),
      hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, map_add, DomainSmoothCompact.coe_add, Pi.add_apply]
  map_smul' c u := by
    have hu := memLp_smoothCompact (PreDomainH10.ofPre u)
    have hcu := memLp_smoothCompact (PreDomainH10.ofPre (c • u))
    apply Lp.ext
    filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, map_smul, DomainSmoothCompact.coe_smul,
      Pi.smul_apply]

private lemma inner_preToLp (u v : DomainSmoothCompact I Ω) :
    ⟪preToLpLinear (PreDomainH10.toPre u), preToLpLinear (PreDomainH10.toPre v)⟫_ℝ =
      ∫ x, u x * v x ∂riemannianVolume I M := by
  have hu := memLp_smoothCompact u; have hv := memLp_smoothCompact v
  change ⟪hu.toLp _, hv.toLp _⟫_ℝ = _
  rw [L2.inner_toLp]; refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hux; simp [hux, mul_comm]

private def preToLp : PreDomainH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  LinearMap.mkContinuous preToLpLinear 1 fun u ↦ by
    obtain ⟨u, rfl⟩ := PreDomainH10.toPre.surjective u
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_preToLp, PreDomainH10.inner_toPre]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ real_inner_self_nonneg)

/-- Continuous value map `DomainH10 I Ω →L[ℝ] L²(M, dV)`. -/
def toLp : DomainH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  (preToLp (I := I) (Ω := Ω)).fromCompletion

theorem toLp_ofSmoothCompact_ae_eq (u : DomainSmoothCompact I Ω) :
    toLp (ofSmoothCompact u) =ᵐ[riemannianVolume I M] (u : M → ℝ) := by
  rw [toLp, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  exact (memLp_smoothCompact u).coeFn_toLp

@[simp] theorem inner_toLp_ofSmoothCompact (u v : DomainSmoothCompact I Ω) :
    ⟪toLp (ofSmoothCompact u), toLp (ofSmoothCompact v)⟫_ℝ =
      ∫ x, u x * v x ∂riemannianVolume I M := by
  rw [toLp, ofSmoothCompact_apply, ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.fromCompletion_apply_coe]
  exact inner_preToLp u v

/-- Continuous `L²` mass bilinear form on `DomainH10 I Ω`. -/
def massForm : DomainH10 I Ω →L[ℝ] DomainH10 I Ω →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (toLp (I := I) (Ω := Ω)) (toLp (I := I) (Ω := Ω))

/-- Continuous Dirichlet bilinear form on `DomainH10 I Ω`. -/
def dirichletForm : DomainH10 I Ω →L[ℝ] DomainH10 I Ω →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (toLp (I := I) (Ω := Ω)) (toLp (I := I) (Ω := Ω))

@[simp] theorem massForm_apply (w v : DomainH10 I Ω) : massForm w v = ⟪toLp w, toLp v⟫_ℝ := (rfl)

@[simp] theorem dirichletForm_apply (w v : DomainH10 I Ω) :
    dirichletForm w v = ⟪w, v⟫_ℝ - ⟪toLp w, toLp v⟫_ℝ := (rfl)

theorem massForm_ofSmoothCompact (u v : DomainSmoothCompact I Ω) :
    massForm (ofSmoothCompact u) (ofSmoothCompact v) = ∫ x, u x * v x ∂riemannianVolume I M :=
  inner_toLp_ofSmoothCompact u v

theorem dirichletForm_ofSmoothCompact (u v : DomainSmoothCompact I Ω) :
    dirichletForm (ofSmoothCompact u) (ofSmoothCompact v) =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
  rw [dirichletForm_apply, inner_ofSmoothCompact, inner_toLp_ofSmoothCompact, add_sub_cancel_left]

theorem massForm_self_nonneg (w : DomainH10 I Ω) : 0 ≤ massForm w w := by
  rw [massForm_apply]; exact real_inner_self_nonneg

theorem dirichletForm_self_nonneg (w : DomainH10 I Ω) : 0 ≤ dirichletForm w w := by
  induction w using induction_on with
  | hp => exact isClosed_le continuous_const (by fun_prop)
  | h u => rw [dirichletForm_ofSmoothCompact]; exact integral_nonneg fun _ ↦ real_inner_self_nonneg

variable (I) in
/-- Canonical continuous restriction `DomainH10 I Ω →L[ℝ] L²(Ω, dV|_Ω)`. -/
def toLpRestrict (Ω : Opens M) :
    DomainH10 I Ω →L[ℝ] Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) :=
  (LpToLpRestrictCLM M ℝ ℝ (riemannianVolume I M) 2 (Ω : Set M)).comp (toLp (I := I) (Ω := Ω))

theorem toLpRestrict_def (Ω : Opens M) :
    toLpRestrict I Ω =
      (LpToLpRestrictCLM M ℝ ℝ (riemannianVolume I M) 2 (Ω : Set M)).comp
        (toLp (I := I) (Ω := Ω)) := (rfl)

theorem toLpRestrict_ofSmoothCompact_ae_eq (u : DomainSmoothCompact I Ω) :
    toLpRestrict I Ω (ofSmoothCompact u) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      (u : M → ℝ) :=
  (LpToLpRestrictCLM_coeFn ℝ (Ω : Set M) (toLp (ofSmoothCompact u))).trans
    (ae_restrict_of_ae (toLp_ofSmoothCompact_ae_eq u))

@[simp] theorem inner_toLpRestrict (w₁ w₂ : DomainH10 I Ω) :
    ⟪toLpRestrict I Ω w₁, toLpRestrict I Ω w₂⟫_ℝ = ⟪toLp w₁, toLp w₂⟫_ℝ := by
  refine induction_on w₁ (isClosed_eq (by fun_prop) (by fun_prop)) fun u₁ ↦ ?_
  refine induction_on w₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun u₂ ↦ ?_
  rw [inner_toLp_ofSmoothCompact, L2.inner_def]
  have h1 : ∫ x in (Ω : Set M),
        inner ℝ (toLpRestrict I Ω (ofSmoothCompact u₁) x)
          (toLpRestrict I Ω (ofSmoothCompact u₂) x) ∂riemannianVolume I M =
      ∫ x in (Ω : Set M), u₁ x * u₂ x ∂riemannianVolume I M := by
    refine integral_congr_ae ?_
    filter_upwards [toLpRestrict_ofSmoothCompact_ae_eq u₁,
      toLpRestrict_ofSmoothCompact_ae_eq u₂] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  simp [u₁.eq_zero_of_notMem hx]

@[simp] theorem norm_toLpRestrict (w : DomainH10 I Ω) : ‖toLpRestrict I Ω w‖ = ‖toLp w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_toLpRestrict]

theorem toLp_injective [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    Function.Injective (toLp (I := I) (Ω := Ω)) := by
  refine (injective_iff_map_eq_zero toLp).2 fun w hw ↦ ?_
  refine denseRange_ofSmoothCompact.eq_zero_of_inner_left ℝ fun φ ↦ ?_
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hφ : MemLp (fun x ↦ φ x - laplaceBeltrami I (φ : M → ℝ) x) 2 (riemannianVolume I M) :=
    (φ.continuous.sub (continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp)))
      ).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.sub (φ.hasCompactSupport.laplaceBeltrami I))
  have hinner : ∀ z : DomainH10 I Ω, ⟪z, ofSmoothCompact φ⟫_ℝ = ⟪toLp z, hφ.toLp _⟫_ℝ := fun z ↦ by
    refine induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
    rw [inner_ofSmoothCompact, L2.inner_toLp]
    have hgreen : ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (φ : M → ℝ) x⟫_ℝ
          ∂riemannianVolume I M =
        -∫ x, u x * laplaceBeltrami I (φ : M → ℝ) x ∂riemannianVolume I M := by
      rw [integral_mul_laplaceBeltrami (u.contMDiff.of_le (by simp)) u.hasCompactSupport
        (φ.contMDiff.of_le (by simp)), neg_neg]
    rw [hgreen]
    have h1 := PreDomainH10.integrable_mul u φ
    have h2 : Integrable (fun x ↦ u x * laplaceBeltrami I (φ : M → ℝ) x) (riemannianVolume I M) :=
      (u.continuous.mul (continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp)))
        ).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
    rw [← sub_eq_add_neg, ← integral_sub h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [toLp_ofSmoothCompact_ae_eq u] with x hu; simp [hu]; ring
  rw [hinner w, hw, inner_zero_left]

theorem toLpRestrict_injective [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    Function.Injective (toLpRestrict I Ω) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h0 : ‖toLp w‖ = 0 := by rw [← norm_toLpRestrict, hw, norm_zero]
  exact toLp_injective ((norm_eq_zero.mp h0).trans (map_zero toLp).symm)

/-- The image of `DomainH10.toLpRestrict` is dense in `L²(Ω)`. -/
theorem denseRange_toLpRestrict [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
    (Ω : Opens M) :
    DenseRange (toLpRestrict I Ω) := by
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let μ := riemannianVolume I M
  let μΩ := μ.restrict (Ω : Set M)
  have _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hsf_dense : DenseRange ((↑) : Lp.simpleFunc ℝ 2 μΩ → Lp ℝ 2 μΩ) :=
    Lp.simpleFunc.denseRange ENNReal.ofNat_ne_top
  rw [Metric.denseRange_iff]
  intro v ε hε
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.mp hsf_dense v (ε / 2) (half_pos hε)
  have hsf_approx : ∀ (f : Lp.simpleFunc ℝ 2 μΩ) (δ : ℝ), 0 < δ →
      ∃ u : DomainSmoothCompact I Ω,
        ‖toLpRestrict I Ω (ofSmoothCompact u) - (f : Lp ℝ 2 μΩ)‖ < δ := by
    refine Lp.simpleFunc.induction (P := fun g : Lp.simpleFunc ℝ 2 μΩ ↦ ∀ δ > 0,
      ∃ u : DomainSmoothCompact I Ω,
        ‖toLpRestrict I Ω (ofSmoothCompact u) - (g : Lp ℝ 2 μΩ)‖ < δ)
      ENNReal.ofNat_ne_top ?_ ?_
    · intro c t ht hμt δ hδ
      let t' : Set M := t ∩ (Ω : Set M)
      have ht'_meas : MeasurableSet t' := ht.inter Ω.isOpen.measurableSet
      have hμt' : μ t' < (∞ : ℝ≥0∞) := by simpa only [μΩ, Measure.restrict_apply ht] using hμt
      have hind_eq : (indicatorConstLp 2 ht hμt.ne c : Lp ℝ 2 μΩ) =
          LpToLpRestrictCLM M ℝ ℝ μ 2 (Ω : Set M) (indicatorConstLp 2 ht'_meas hμt'.ne c) := by
        apply Lp.ext
        filter_upwards [(indicatorConstLp_coeFn : ⇑(indicatorConstLp 2 ht hμt.ne c) =ᵐ[μΩ] _),
          LpToLpRestrictCLM_coeFn ℝ (Ω : Set M) (indicatorConstLp 2 ht'_meas hμt'.ne c),
          ae_restrict_of_ae (s := (Ω : Set M))
            (indicatorConstLp_coeFn : ⇑(indicatorConstLp 2 ht'_meas hμt'.ne c) =ᵐ[μ] _),
          ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hx3 hxΩ
        rw [hx1, hx2, hx3]; by_cases hxt : x ∈ t <;> simp [t', hxt, hxΩ]
      let δ₂ : ℝ := δ / 2; let δ₃ : ℝ := δ₂ / 3
      have hδ₂ : 0 < δ₂ := half_pos hδ
      have hδ₃ : 0 < δ₃ := by positivity
      obtain ⟨η, ηpos, hη⟩ := exists_eLpNorm_indicator_le (E := ℝ) (μ := μ) (p := 2)
        ENNReal.ofNat_ne_top c (ENNReal.ofReal_pos.mpr hδ₃).ne'
      obtain ⟨K, hKt', hK_comp, hK_closed, hdiff⟩ :=
        ht'_meas.exists_isCompact_isClosed_sdiff_lt hμt'.ne (ENNReal.coe_pos.mpr ηpos).ne'
      obtain ⟨L₁, hL₁_comp, hKL₁, hL₁Ω⟩ :=
        exists_compact_between hK_comp Ω.isOpen (hKt'.trans inter_subset_right)
      obtain ⟨L₂, hL₂_comp, hL₁L₂, hL₂Ω⟩ := exists_compact_between hL₁_comp Ω.isOpen hL₁Ω
      obtain ⟨g, g_cont, hg_eLp, _, g_supp, _⟩ :=
        exists_continuous_eLpNorm_sub_le_of_closed (E := ℝ) (μ := μ) (p := 2)
          ENNReal.ofNat_ne_top hK_closed isOpen_interior hKL₁
          ((measure_mono hKt').trans_lt hμt').ne c (ENNReal.ofReal_pos.mpr hδ₃).ne'
      have hμL₂ : μ L₂ < (∞ : ℝ≥0∞) := hL₂_comp.measure_lt_top
      let θ : ℝ := δ₃ / (Real.sqrt (μ L₂).toReal + 1)
      have hθ_pos : 0 < θ := div_pos hδ₃ (by positivity)
      have hgU : ContMDiffOn I 𝓘(ℝ) ∞ g L₁ᶜ := (contMDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦
        Function.notMem_support.mp fun hmem ↦ hx (interior_subset (g_supp hmem))
      obtain ⟨h, hh_approx, hh_eqOn, _⟩ :=
        g_cont.exists_contMDiff_approx_and_eqOn I (⊤ : ℕ∞) continuous_const (fun _ ↦ hθ_pos)
          isOpen_interior.isClosed_compl
          (hL₁_comp.isClosed.isOpen_compl.mem_nhdsSet.mpr (compl_subset_compl.mpr hL₁L₂)) hgU
      have hh_supp : Function.support h ⊆ L₂ := fun x hx ↦ by
        by_contra hxL₂
        have hxni : x ∈ (interior L₂)ᶜ := fun hmem ↦ hxL₂ (interior_subset hmem)
        exact hx ((hh_eqOn hxni).trans (Function.notMem_support.mp fun hmem ↦
          hxL₂ (interior_subset (hL₁L₂ (interior_subset (g_supp hmem))))))
      let u : DomainSmoothCompact I Ω := DomainSmoothCompact.mk h
        (HasCompactSupport.of_support_subset_isCompact hL₂_comp hh_supp)
        ((closure_minimal hh_supp hL₂_comp.isClosed).trans hL₂Ω)
      have heLp_hg : eLpNorm ((h : M → ℝ) - g) 2 μ ≤ ENNReal.ofReal δ₃ := by
        have h1 : eLpNorm ((h : M → ℝ) - g) 2 μ ≤ eLpNorm (L₂.indicator (fun _ ↦ θ)) 2 μ :=
          eLpNorm_mono (h.contMDiff.continuous.sub g_cont).aestronglyMeasurable fun x ↦ by
            by_cases hxL₂ : x ∈ L₂
            · rw [indicator_of_mem hxL₂, Real.norm_of_nonneg hθ_pos.le]
              simpa [Real.dist_eq, Pi.sub_apply] using (hh_approx x).le
            · have hxni : x ∈ (interior L₂)ᶜ := fun hmem ↦ hxL₂ (interior_subset hmem)
              rw [indicator_of_notMem hxL₂, Pi.sub_apply, hh_eqOn hxni, sub_self, norm_zero]
        have h2 : eLpNorm (L₂.indicator (fun _ ↦ θ)) 2 μ ≤
            ENNReal.ofReal θ * μ L₂ ^ (1 / 2 : ℝ) := by
          have hraw := eLpNorm_indicator_const_le (s := L₂) (c := θ) (p := 2) (μ := μ)
            hL₂_comp.measurableSet.nullMeasurableSet
          rwa [← ofReal_norm, Real.norm_of_nonneg hθ_pos.le] at hraw
        refine h1.trans (h2.trans ?_)
        rw [show μ L₂ ^ (1 / 2 : ℝ) = ENNReal.ofReal ((μ L₂).toReal ^ (1 / 2 : ℝ)) by
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
            ENNReal.ofReal_toReal hμL₂.ne], ← ENNReal.ofReal_mul hθ_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sqrt_eq_rpow]
        calc θ * Real.sqrt (μ L₂).toReal ≤ θ * (Real.sqrt (μ L₂).toReal + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hθ_pos.le
          _ = δ₃ := by dsimp [θ]; field_simp
      have heLp_Kt : eLpNorm (K.indicator (fun _ ↦ c) - t'.indicator (fun _ ↦ c)) 2 μ ≤
          ENNReal.ofReal δ₃ := by
        rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hKt']
        exact hη _ hdiff.le (ht'_meas.diff hK_closed.measurableSet).nullMeasurableSet
      have heLp_tot : eLpNorm ((h : M → ℝ) - t'.indicator (fun _ ↦ c)) 2 μ ≤ ENNReal.ofReal δ₂ := by
        have hdec : (h : M → ℝ) - t'.indicator (fun _ ↦ c) =
            ((h : M → ℝ) - g) + ((g - K.indicator (fun _ ↦ c)) +
              (K.indicator (fun _ ↦ c) - t'.indicator (fun _ ↦ c))) := by ext x; simp
        calc eLpNorm ((h : M → ℝ) - t'.indicator (fun _ ↦ c)) 2 μ
            ≤ eLpNorm ((h : M → ℝ) - g) 2 μ + (eLpNorm (g - K.indicator (fun _ ↦ c)) 2 μ +
                eLpNorm (K.indicator (fun _ ↦ c) - t'.indicator (fun _ ↦ c)) 2 μ) := by
              rw [hdec]; exact (eLpNorm_add_le one_le_two).trans
                (add_le_add le_rfl (eLpNorm_add_le one_le_two))
          _ ≤ ENNReal.ofReal δ₃ + (ENNReal.ofReal δ₃ + ENNReal.ofReal δ₃) :=
              add_le_add heLp_hg (add_le_add hg_eLp heLp_Kt)
          _ = ENNReal.ofReal δ₂ := by
              rw [← ENNReal.ofReal_add hδ₃.le hδ₃.le,
                ← ENNReal.ofReal_add hδ₃.le (add_nonneg hδ₃.le hδ₃.le)]
              congr 1; dsimp [δ₃]; ring
      have hnorm_M : ‖toLp (ofSmoothCompact u) - indicatorConstLp 2 ht'_meas hμt'.ne c‖ ≤ δ₂ := by
        rw [Lp.norm_def, ← ENNReal.ofReal_le_ofReal_iff hδ₂.le,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        refine (eLpNorm_congr_ae ?_).le.trans heLp_tot
        filter_upwards [Lp.coeFn_sub (toLp (ofSmoothCompact u))
          (indicatorConstLp 2 ht'_meas hμt'.ne c), toLp_ofSmoothCompact_ae_eq u,
          (indicatorConstLp_coeFn :
            ⇑(indicatorConstLp 2 ht'_meas hμt'.ne c) =ᵐ[μ] t'.indicator (fun _ ↦ c))] with
          x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]; rfl
      refine ⟨u, ?_⟩
      change ‖toLpRestrict I Ω (ofSmoothCompact u) - indicatorConstLp 2 ht hμt.ne c‖ < δ
      rw [hind_eq, toLpRestrict_def, ContinuousLinearMap.comp_apply, ← map_sub]
      have hres : ‖LpToLpRestrictCLM M ℝ ℝ μ 2 (Ω : Set M)
            (toLp (ofSmoothCompact u) - indicatorConstLp 2 ht'_meas hμt'.ne c)‖ ≤
          ‖toLp (ofSmoothCompact u) - indicatorConstLp 2 ht'_meas hμt'.ne c‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
        calc eLpNorm (LpToLpRestrictCLM M ℝ ℝ μ 2 (Ω : Set M) _) 2 μΩ
            = eLpNorm (toLp (ofSmoothCompact u) - indicatorConstLp 2 ht'_meas hμt'.ne c) 2 μΩ :=
              eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℝ (Ω : Set M) _)
          _ ≤ eLpNorm _ 2 μ := eLpNorm_mono_measure _ Measure.restrict_le_self
      exact hres.trans_lt (hnorm_M.trans_lt (half_lt_self hδ))
    · intro f₁ f₂ hf₁ hf₂ _ ih₁ ih₂ δ hδ
      obtain ⟨u₁, hu₁⟩ := ih₁ (δ / 2) (half_pos hδ)
      obtain ⟨u₂, hu₂⟩ := ih₂ (δ / 2) (half_pos hδ)
      refine ⟨u₁ + u₂, ?_⟩
      change ‖toLpRestrict I Ω (ofSmoothCompact (u₁ + u₂)) - (f₁.toLp hf₁ + f₂.toLp hf₂)‖ < δ
      rw [map_add, map_add]
      calc ‖toLpRestrict I Ω (ofSmoothCompact u₁) + toLpRestrict I Ω (ofSmoothCompact u₂) -
              (f₁.toLp hf₁ + f₂.toLp hf₂)‖
          = ‖(toLpRestrict I Ω (ofSmoothCompact u₁) - f₁.toLp hf₁) +
              (toLpRestrict I Ω (ofSmoothCompact u₂) - f₂.toLp hf₂)‖ := by congr 1; abel
        _ ≤ ‖toLpRestrict I Ω (ofSmoothCompact u₁) - f₁.toLp hf₁‖ +
              ‖toLpRestrict I Ω (ofSmoothCompact u₂) - f₂.toLp hf₂‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hu₁ hu₂
        _ = δ := add_halves δ
  obtain ⟨u, hu⟩ := hsf_approx s (ε / 2) (half_pos hε)
  refine ⟨ofSmoothCompact u, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖toLpRestrict I Ω (ofSmoothCompact u) - v‖
      ≤ ‖toLpRestrict I Ω (ofSmoothCompact u) - (s : Lp ℝ 2 μΩ)‖ +
          ‖(s : Lp ℝ 2 μΩ) - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hu (by simpa [dist_eq_norm, norm_sub_rev] using hs)
    _ = ε := add_halves ε

/-- Monotone isometric inclusion `DomainH10 I Ω₁ →L[ℝ] DomainH10 I Ω₂` for `Ω₁ ≤ Ω₂`. -/
def inclusion {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) : DomainH10 I Ω₁ →L[ℝ] DomainH10 I Ω₂ :=
  let preInc : PreDomainH10 I Ω₁ →L[ℝ] DomainH10 I Ω₂ :=
    LinearMap.mkContinuous
      (ofSmoothCompact ∘ₗ DomainSmoothCompact.inclusion h ∘ₗ PreDomainH10.ofPre.toLinearMap) 1
      fun u ↦ by
        obtain ⟨u, rfl⟩ := PreDomainH10.toPre.surjective u
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PreDomainH10.ofPre_toPre,
          inner_ofSmoothCompact, PreDomainH10.inner_toPre]
        have hcoe : ((DomainSmoothCompact.inclusion h u : DomainSmoothCompact I Ω₂) : M → ℝ) =
            (u : M → ℝ) := funext fun _ ↦ rfl
        simp only [hcoe, le_rfl]
  preInc.fromCompletion

@[simp] theorem inclusion_ofSmoothCompact {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (u : DomainSmoothCompact I Ω₁) :
    inclusion h (ofSmoothCompact u) = ofSmoothCompact (DomainSmoothCompact.inclusion h u) := by
  rw [inclusion, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]; rfl

@[simp] theorem toLp_inclusion {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) (w : DomainH10 I Ω₁) :
    toLp (inclusion h w) = toLp w := by
  induction w using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    rw [inclusion_ofSmoothCompact]
    apply Lp.ext
    filter_upwards [toLp_ofSmoothCompact_ae_eq (DomainSmoothCompact.inclusion h u),
      toLp_ofSmoothCompact_ae_eq u] with x h1 h2
    exact h1.trans h2.symm

theorem dirichletForm_inclusion {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) (w v : DomainH10 I Ω₁) :
    dirichletForm (inclusion h w) (inclusion h v) = dirichletForm w v := by
  refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  refine induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
  rw [inclusion_ofSmoothCompact, inclusion_ofSmoothCompact, dirichletForm_ofSmoothCompact,
    dirichletForm_ofSmoothCompact]
  have h1 : ((DomainSmoothCompact.inclusion h u : DomainSmoothCompact I Ω₂) : M → ℝ) =
      (u : M → ℝ) := funext fun _ ↦ rfl
  have h2 : ((DomainSmoothCompact.inclusion h z : DomainSmoothCompact I Ω₂) : M → ℝ) =
      (z : M → ℝ) := funext fun _ ↦ rfl
  rw [h1, h2]

theorem massForm_inclusion {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) (w v : DomainH10 I Ω₁) :
    massForm (inclusion h w) (inclusion h v) = massForm w v := by
  simp only [massForm_apply, toLp_inclusion]

end DomainH10

end DomainH10Def

/-! ### Section 2: Precompact Open Exhaustions -/

section PrecompactExhaustion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M]

include I in
/-- Every nonempty second-countable Hausdorff manifold admits a precompact open exhaustion
`Ω : ℕ → Opens M` with `(Ω k).Nonempty`, `IsCompact (closure (Ω k))`,
`closure (Ω k) ⊆ Ω (k + 1)`, and `⋃ k, Ω k = univ`. -/
theorem exists_precompact_open_exhaustion [Nonempty M] :
    ∃ Ω : ℕ → Opens M,
      (∀ k, (Ω k : Set M).Nonempty) ∧
      (∀ k, IsCompact (closure (Ω k : Set M))) ∧
      (∀ k, closure (Ω k : Set M) ⊆ (Ω (k + 1) : Set M)) ∧
      (⋃ k, (Ω k : Set M)) = Set.univ := by
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K : CompactExhaustion M := CompactExhaustion.choice M
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨k₀, hx₀⟩ : ∃ k₀, x₀ ∈ K k₀ := by
    have : x₀ ∈ ⋃ n, (K n : Set M) := by rw [K.iUnion_eq]; exact mem_univ x₀
    simpa only [mem_iUnion] using this
  let Ω : ℕ → Opens M := fun k ↦ ⟨interior (K (k + k₀ + 1)), isOpen_interior⟩
  refine ⟨Ω, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨x₀, K.subset_interior_succ (k + k₀) ?_⟩
    exact K.subset (Nat.le_add_left k₀ k) hx₀
  · intro k
    have hsub : closure (Ω k : Set M) ⊆ K (k + k₀ + 1) :=
      closure_minimal interior_subset (K.isCompact _).isClosed
    exact (K.isCompact _).of_isClosed_subset isClosed_closure hsub
  · intro k
    have hsub : closure (Ω k : Set M) ⊆ K (k + k₀ + 1) :=
      closure_minimal interior_subset (K.isCompact _).isClosed
    have heq : k + k₀ + 1 + 1 = k + 1 + k₀ + 1 := by omega
    have hstep : K (k + k₀ + 1) ⊆ interior (K (k + 1 + k₀ + 1)) := by
      simpa only [heq] using K.subset_interior_succ (k + k₀ + 1)
    exact hsub.trans hstep
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    have : x ∈ ⋃ n, (K n : Set M) := by rw [K.iUnion_eq]; exact mem_univ x
    obtain ⟨n, hn⟩ := mem_iUnion.mp this
    refine mem_iUnion.mpr ⟨n, K.subset_interior_succ (n + k₀) ?_⟩
    exact K.subset (Nat.le_add_right n k₀) hn

end PrecompactExhaustion

/-! ### Section 3: Dirichlet Resolvent via Lax–Milgram -/

section DirichletResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The shifted Dirichlet bilinear form `D_Ω(u, v) + λ M_Ω(u, v)` on `DomainH10 I Ω`. -/
def dirichletResolventForm (Ω : Opens M) (lam : ℝ) :
    DomainH10 I Ω →L[ℝ] DomainH10 I Ω →L[ℝ] ℝ :=
  DomainH10.dirichletForm + lam • DomainH10.massForm

/-- Evaluation formula for `dirichletResolventForm`. -/
theorem dirichletResolventForm_apply (Ω : Opens M) (lam : ℝ) (u v : DomainH10 I Ω) :
    dirichletResolventForm I Ω lam u v =
      DomainH10.dirichletForm u v + lam * DomainH10.massForm u v := by
  simp [dirichletResolventForm]

/-- Symmetry of `dirichletResolventForm`. -/
theorem dirichletResolventForm_symm (Ω : Opens M) (lam : ℝ) (u v : DomainH10 I Ω) :
    dirichletResolventForm I Ω lam u v = dirichletResolventForm I Ω lam v u := by
  simp only [dirichletResolventForm_apply, DomainH10.dirichletForm_apply, DomainH10.massForm_apply,
    real_inner_comm]

/-- Coercivity of `dirichletResolventForm` for `λ > 0`. -/
theorem isCoercive_dirichletResolventForm (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam) :
    IsCoercive (dirichletResolventForm I Ω lam) := by
  refine ⟨min 1 lam, lt_min zero_lt_one hlam, fun w ↦ ?_⟩
  have hnorm_sq : ‖w‖ ^ 2 = DomainH10.dirichletForm w w + DomainH10.massForm w w := by
    rw [← real_inner_self_eq_norm_sq, DomainH10.dirichletForm_apply,
      DomainH10.massForm_apply, sub_add_cancel]
  have hD : 0 ≤ DomainH10.dirichletForm w w := DomainH10.dirichletForm_self_nonneg w
  have hM : 0 ≤ DomainH10.massForm w w := DomainH10.massForm_self_nonneg w
  rw [dirichletResolventForm_apply, mul_assoc, ← sq, hnorm_sq, mul_add]
  exact add_le_add (by nlinarith [min_le_left (1 : ℝ) lam])
    (mul_le_mul_of_nonneg_right (min_le_right 1 lam) hM)

/-- The `H¹₀(Ω)`-valued Dirichlet resolvent `(L_Ω + λ)⁻¹ : L²(Ω) →L[ℝ] H¹₀(Ω)` for `λ > 0`. -/
def dirichletResolventH10 (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) →L[ℝ] DomainH10 I Ω :=
  (isCoercive_dirichletResolventForm I Ω hlam).formSolutionMap (DomainH10.toLpRestrict I Ω)

/-- The `L²(Ω)`-valued Dirichlet resolvent `(L_Ω + λ)⁻¹ : L²(Ω) →L[ℝ] L²(Ω)` for `λ > 0`. -/
def dirichletResolventL2 (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) :=
  (isCoercive_dirichletResolventForm I Ω hlam).formSolutionOperator (DomainH10.toLpRestrict I Ω)

/-- Weak formulation characterizing `dirichletResolventH10`:
`D(R_λ f, v) + λ M(R_λ f, v) = ⟪f, v⟫_{L²(Ω)}` for every `v ∈ DomainH10 I Ω`. -/
theorem dirichletForm_add_mul_massForm_dirichletResolventH10 (Ω : Opens M) {lam : ℝ}
    (hlam : 0 < lam) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)))
    (v : DomainH10 I Ω) :
    DomainH10.dirichletForm (dirichletResolventH10 I Ω hlam f) v +
        lam * DomainH10.massForm (dirichletResolventH10 I Ω hlam f) v =
      ⟪f, DomainH10.toLpRestrict I Ω v⟫_ℝ :=
  (isCoercive_dirichletResolventForm I Ω hlam).apply_formSolutionMap
    (DomainH10.toLpRestrict I Ω) f v

/-- Uniqueness of weak solutions to `(L_Ω + λ) u = f`. -/
theorem eq_dirichletResolventH10 (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))} {u : DomainH10 I Ω}
    (hu : ∀ v : DomainH10 I Ω,
      DomainH10.dirichletForm u v + lam * DomainH10.massForm u v =
        ⟪f, DomainH10.toLpRestrict I Ω v⟫_ℝ) :
    u = dirichletResolventH10 I Ω hlam f :=
  (isCoercive_dirichletResolventForm I Ω hlam).eq_formSolutionMap (DomainH10.toLpRestrict I Ω) hu

@[simp]
theorem dirichletResolventL2_apply (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    dirichletResolventL2 I Ω hlam f =
      DomainH10.toLpRestrict I Ω (dirichletResolventH10 I Ω hlam f) := by
  simp [dirichletResolventL2, dirichletResolventH10]

/-- Symmetry of the `L²(Ω)` Dirichlet resolvent: `⟪R_λ f, g⟫ = ⟪f, R_λ g⟫`. -/
theorem dirichletResolventL2_symm (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam)
    (f g : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    ⟪dirichletResolventL2 I Ω hlam f, g⟫_ℝ = ⟪f, dirichletResolventL2 I Ω hlam g⟫_ℝ :=
  (isCoercive_dirichletResolventForm I Ω hlam).isSymmetric_formSolutionOperator
    (DomainH10.toLpRestrict I Ω) (dirichletResolventForm_symm I Ω lam) f g

/-- Injectivity of the `L²(Ω)` Dirichlet resolvent on any open domain `Ω`. -/
theorem dirichletResolventL2_injective [T2Space M] [IsManifold I ∞ M]
    (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (dirichletResolventL2 I Ω hlam) := by
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  exact (isCoercive_dirichletResolventForm I Ω hlam).formSolutionOperator_injective
    (DomainH10.denseRange_toLpRestrict Ω)

end DirichletResolvent

end PaperLib.RiemannianGeometry
