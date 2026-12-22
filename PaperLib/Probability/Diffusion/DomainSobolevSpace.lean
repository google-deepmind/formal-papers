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
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Domain Sobolev Spaces and Smooth Cutoffs on Riemannian Open Domains

Develops the Hilbert completion `DomainH10 I Ω` (`H¹₀(Ω)`) of smooth compactly supported test
functions `DomainTestFn I Ω` on an open domain `Ω ⊆ M` of a smooth Riemannian manifold `(M, g)`,
proves coercivity of the symmetric resolvent bilinear form
`resolventForm h = massForm + (h / 2) • dirichletForm` for every step size `h > 0`, and provides
local smooth cutoff extensions and germ congruence for the Laplace–Beltrami operator.

## Main declarations

* `PaperLib.ProbabilityTheory.domainTestSubmodule`, `PaperLib.ProbabilityTheory.DomainTestFn`,
  `PaperLib.ProbabilityTheory.DomainPreH10`, `PaperLib.ProbabilityTheory.DomainH10`.
* `PaperLib.ProbabilityTheory.DomainH10.ofTest`, `PaperLib.ProbabilityTheory.DomainH10.toLp`,
  `PaperLib.ProbabilityTheory.DomainH10.massForm`,
  `PaperLib.ProbabilityTheory.DomainH10.dirichletForm`,
  `PaperLib.ProbabilityTheory.DomainH10.resolventForm`,
  `PaperLib.ProbabilityTheory.DomainH10.isCoercive_resolventForm`.
* `PaperLib.ProbabilityTheory.laplaceBeltrami_congr_nhds`,
  `PaperLib.ProbabilityTheory.exists_smooth_cutoff_on_domain`,
  `PaperLib.ProbabilityTheory.cutoffMulExtend`.

## References

* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Domain Test Functions, `H¹₀(Ω)` Completion, and Coercive Resolvent Form -/

section DomainSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth real functions on `M` with compact support contained in `Ω : Opens M`. -/
def domainTestSubmodule (Ω : Opens M) : Submodule ℝ C^∞⟮I, M; ℝ⟯ where
  carrier := {u | HasCompactSupport (u : M → ℝ) ∧ tsupport (u : M → ℝ) ⊆ (Ω : Set M)}
  add_mem' {u v} hu hv :=
    ⟨hu.1.add hv.1, (tsupport_add (u : M → ℝ) (v : M → ℝ)).trans (union_subset hu.2 hv.2)⟩
  zero_mem' := ⟨HasCompactSupport.zero, by simp [tsupport_zero]⟩
  smul_mem' c {u} hu :=
    ⟨hu.1.smul_left, (tsupport_smul_subset_right (fun _ : M ↦ c) (u : M → ℝ)).trans hu.2⟩

/-- Type of smooth compactly supported test functions in `Ω : Opens M`. -/
structure DomainTestFn (Ω : Opens M) : Type _ where
  /-- Underlying element of `domainTestSubmodule I Ω`. -/
  val : domainTestSubmodule I Ω

section DomainTestFnInstances

variable {I} {Ω : Opens M}

lemma DomainTestFn.val_injective :
    Function.Injective (DomainTestFn.val (I := I) (Ω := Ω)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg DomainTestFn.mk h

instance : Zero (DomainTestFn I Ω) := ⟨⟨0⟩⟩

instance : Add (DomainTestFn I Ω) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

instance : Neg (DomainTestFn I Ω) := ⟨fun u ↦ ⟨-u.val⟩⟩

instance : Sub (DomainTestFn I Ω) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

instance : SMul ℕ (DomainTestFn I Ω) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

instance : SMul ℤ (DomainTestFn I Ω) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

instance : SMul ℝ (DomainTestFn I Ω) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

instance : AddCommGroup (DomainTestFn I Ω) :=
  DomainTestFn.val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (DomainTestFn I Ω) :=
  DomainTestFn.val_injective.module ℝ
    { toFun := DomainTestFn.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

end DomainTestFnInstances

/-- Pre-completion inner product space for `H¹₀(Ω)`. -/
def DomainPreH10 (Ω : Opens M) : Type _ := DomainTestFn I Ω

instance (Ω : Opens M) : AddCommGroup (DomainPreH10 I Ω) :=
  inferInstanceAs (AddCommGroup (DomainTestFn I Ω))

instance (Ω : Opens M) : Module ℝ (DomainPreH10 I Ω) :=
  inferInstanceAs (Module ℝ (DomainTestFn I Ω))

variable {I} {Ω : Opens M}

instance : DFunLike (DomainTestFn I Ω) M (fun _ ↦ ℝ) where
  coe u := (u.val.val : M → ℝ)
  coe_injective _ _ h :=
    DomainTestFn.val_injective (Subtype.ext (DFunLike.ext _ _ (congrFun h)))

/-- Constructor for `DomainTestFn I Ω` from a smooth map and compact-support proofs. -/
def DomainTestFn.ofSmooth (f : C^∞⟮I, M; ℝ⟯) (hsupp : HasCompactSupport (f : M → ℝ))
    (htsupp : tsupport (f : M → ℝ) ⊆ (Ω : Set M)) : DomainTestFn I Ω :=
  ⟨⟨f, hsupp, htsupp⟩⟩

/-- Underlying bundled `C^∞` map of a domain test function. -/
def DomainTestFn.toSmoothMap (u : DomainTestFn I Ω) : C^∞⟮I, M; ℝ⟯ := u.val.val

@[simp] lemma DomainTestFn.coe_ofSmooth (f : C^∞⟮I, M; ℝ⟯) (hsupp : HasCompactSupport (f : M → ℝ))
    (htsupp : tsupport (f : M → ℝ) ⊆ (Ω : Set M)) :
    ⇑(DomainTestFn.ofSmooth (I := I) (Ω := Ω) f hsupp htsupp) = (f : M → ℝ) := (rfl)

@[simp] lemma DomainTestFn.coe_toSmoothMap (u : DomainTestFn I Ω) :
    (u.toSmoothMap : M → ℝ) = (u : M → ℝ) := (rfl)

@[simp] lemma DomainTestFn.coe_zero : ⇑(0 : DomainTestFn I Ω) = 0 := (rfl)

@[simp] lemma DomainTestFn.coe_add (u v : DomainTestFn I Ω) : ⇑(u + v) = ⇑u + ⇑v := (rfl)

@[simp] lemma DomainTestFn.coe_sub (u v : DomainTestFn I Ω) : ⇑(u - v) = ⇑u - ⇑v := (rfl)

@[simp] lemma DomainTestFn.coe_smul (c : ℝ) (u : DomainTestFn I Ω) : ⇑(c • u) = c • ⇑u := (rfl)

lemma DomainTestFn.contMDiff (u : DomainTestFn I Ω) : ContMDiff I 𝓘(ℝ) ∞ (u : M → ℝ) :=
  u.val.val.contMDiff

lemma DomainTestFn.continuous (u : DomainTestFn I Ω) : Continuous (u : M → ℝ) :=
  u.contMDiff.continuous

lemma DomainTestFn.hasCompactSupport (u : DomainTestFn I Ω) : HasCompactSupport (u : M → ℝ) :=
  u.val.property.1

lemma DomainTestFn.tsupport_subset (u : DomainTestFn I Ω) : tsupport (u : M → ℝ) ⊆ (Ω : Set M) :=
  u.val.property.2

lemma mgradient_eq_zero_of_notMem_tsupport_domain [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {x : M}
    (hx : x ∉ tsupport f) : mgradient I f x = 0 :=
  mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans
    mvfderiv_zero)

lemma integrable_mul_domainTest [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (u v : DomainTestFn I Ω) :
    Integrable (fun x ↦ u x * v x) (riemannianVolume I M) :=
  (u.continuous.mul v.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right

lemma integrable_inner_mgradient_domainTest [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (u v : DomainTestFn I Ω) :
    Integrable (fun x ↦ ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ)
      (riemannianVolume I M) :=
  (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
    (v.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
    (u.hasCompactSupport.inner_mgradient (I := I) (mgradient I (v : M → ℝ)))

namespace DomainPreH10

/-- Linear identification `DomainTestFn I Ω ≃ₗ[ℝ] DomainPreH10 I Ω`. -/
def toPre : DomainTestFn I Ω ≃ₗ[ℝ] DomainPreH10 I Ω := LinearEquiv.refl ℝ _

/-- Linear identification `DomainPreH10 I Ω ≃ₗ[ℝ] DomainTestFn I Ω`. -/
def ofPre : DomainPreH10 I Ω ≃ₗ[ℝ] DomainTestFn I Ω := toPre.symm

@[simp] lemma toPre_ofPre (u : DomainPreH10 I Ω) : toPre (ofPre u) = u := (rfl)

@[simp] lemma ofPre_toPre (u : DomainTestFn I Ω) : ofPre (toPre u) = u := (rfl)

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `H¹` pre-inner product `∫ u v dV + ∫ ⟪∇u, ∇v⟫ dV` on `DomainPreH10 I Ω`. -/
abbrev preInner : PreInnerProductSpace.Core ℝ (DomainPreH10 I Ω) where
  inner u v :=
    (∫ x, ofPre u x * ofPre v x ∂riemannianVolume I M) +
      ∫ x, ⟪mgradient I (ofPre u : M → ℝ) x, mgradient I (ofPre v : M → ℝ) x⟫_ℝ
        ∂riemannianVolume I M
  conj_inner_symm u v := by
    simp only [conj_trivial]
    congr 1
    · exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    · exact integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
  re_inner_nonneg u := add_nonneg (integral_nonneg fun _ ↦ mul_self_nonneg _)
    (integral_nonneg fun _ ↦ real_inner_self_nonneg)
  add_left u v w := by
    simp only [map_add, DomainTestFn.coe_add, Pi.add_apply, add_mul]
    rw [integral_add (integrable_mul_domainTest _ _) (integrable_mul_domainTest _ _),
      mgradient_add (((ofPre u).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
        (((ofPre v).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)]
    simp only [Pi.add_apply, inner_add_left]
    rw [integral_add (integrable_inner_mgradient_domainTest _ _)
      (integrable_inner_mgradient_domainTest _ _)]
    ring
  smul_left u v r := by
    simp only [map_smul, DomainTestFn.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul, mgradient_smul, inner_smul_left, conj_trivial]
    ring

instance : SeminormedAddCommGroup (DomainPreH10 I Ω) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner)

instance : InnerProductSpace ℝ (DomainPreH10 I Ω) :=
  InnerProductSpace.ofCore preInner

lemma inner_toPre (u v : DomainTestFn I Ω) :
    ⟪toPre u, toPre v⟫_ℝ =
      (∫ x, u x * v x ∂riemannianVolume I M) +
        ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M :=
  (rfl)

end DomainPreH10

section CompletionAndForms

variable (I)
variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Hilbert completion `H¹₀(Ω)` of `DomainTestFn I Ω`. -/
def DomainH10 (Ω : Opens M) : Type _ :=
  UniformSpace.Completion (DomainPreH10 I Ω)

instance (Ω : Opens M) : NormedAddCommGroup (DomainH10 I Ω) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (DomainPreH10 I Ω)))

instance (Ω : Opens M) : InnerProductSpace ℝ (DomainH10 I Ω) :=
  inferInstanceAs (InnerProductSpace ℝ (UniformSpace.Completion (DomainPreH10 I Ω)))

instance (Ω : Opens M) : CompleteSpace (DomainH10 I Ω) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (DomainPreH10 I Ω)))

namespace DomainH10

variable {I} {Ω : Opens M}

/-- Canonical linear embedding `DomainTestFn I Ω →ₗ[ℝ] DomainH10 I Ω`. -/
def ofTest : DomainTestFn I Ω →ₗ[ℝ] DomainH10 I Ω :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ DomainPreH10.toPre.toLinearMap

theorem inner_ofTest (u v : DomainTestFn I Ω) :
    ⟪ofTest u, ofTest v⟫_ℝ =
      (∫ x, u x * v x ∂riemannianVolume I M) +
        ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
  change ⟪((DomainPreH10.toPre u : DomainPreH10 I Ω) : UniformSpace.Completion (DomainPreH10 I Ω)),
    ((DomainPreH10.toPre v : DomainPreH10 I Ω) : UniformSpace.Completion (DomainPreH10 I Ω))⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe, DomainPreH10.inner_toPre]

theorem norm_ofTest_sq (u : DomainTestFn I Ω) :
    ‖ofTest u‖ ^ 2 =
      (∫ x, u x * u x ∂riemannianVolume I M) +
        ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (u : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
  rw [← real_inner_self_eq_norm_sq, inner_ofTest]

theorem denseRange_ofTest : DenseRange (ofTest (I := I) (Ω := Ω)) :=
  UniformSpace.Completion.denseRange_coe.comp DomainPreH10.toPre.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

@[elab_as_elim]
theorem induction_on {p : DomainH10 I Ω → Prop} (w : DomainH10 I Ω) (hp : IsClosed {w | p w})
    (h : ∀ u : DomainTestFn I Ω, p (ofTest u)) : p w :=
  denseRange_ofTest.induction_on w hp h

/-- Continuous linear extension of `T₀ : DomainTestFn I Ω →ₗ[ℝ] F` to `DomainH10 I Ω →L[ℝ] F`
into any complete normed space `F`. -/
def liftOfTestCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T₀ : DomainTestFn I Ω →ₗ[ℝ] F) (A : ℝ) (hbound : ∀ u, ‖T₀ u‖ ≤ A * ‖ofTest u‖) :
    DomainH10 I Ω →L[ℝ] F :=
  ((T₀ ∘ₗ (DomainPreH10.ofPre (I := I)).toLinearMap).mkContinuous A fun v ↦ by
    obtain ⟨u, rfl⟩ := (DomainPreH10.toPre (I := I)).surjective v
    have hb := hbound u
    change ‖T₀ u‖ ≤ A * ‖((DomainPreH10.toPre u : DomainPreH10 I Ω) :
      UniformSpace.Completion (DomainPreH10 I Ω))‖ at hb
    rwa [UniformSpace.Completion.norm_coe] at hb).fromCompletion

@[simp] lemma liftOfTestCLM_ofTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (T₀ : DomainTestFn I Ω →ₗ[ℝ] F) (A : ℝ)
    (hbound : ∀ u, ‖T₀ u‖ ≤ A * ‖ofTest u‖) (u : DomainTestFn I Ω) :
    liftOfTestCLM T₀ A hbound (ofTest u) = T₀ u := by
  change ((T₀ ∘ₗ (DomainPreH10.ofPre (I := I)).toLinearMap).mkContinuous A _).fromCompletion
    ((DomainPreH10.toPre u : DomainPreH10 I Ω) : UniformSpace.Completion (DomainPreH10 I Ω)) = T₀ u
  rw [ContinuousLinearMap.fromCompletion_apply_coe, LinearMap.mkContinuous_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DomainPreH10.ofPre_toPre]

lemma memLp_domainTest (u : DomainTestFn I Ω) :
    MemLp (u : M → ℝ) 2 (riemannianVolume I M) :=
  u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport

private def preToLpLinear : DomainPreH10 I Ω →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M) where
  toFun u := (memLp_domainTest (DomainPreH10.ofPre u)).toLp (DomainPreH10.ofPre u : M → ℝ)
  map_add' u v := by
    have hu := memLp_domainTest (DomainPreH10.ofPre u)
    have hv := memLp_domainTest (DomainPreH10.ofPre v)
    have huv := memLp_domainTest (DomainPreH10.ofPre (u + v))
    apply Lp.ext
    filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _),
      hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, map_add, DomainTestFn.coe_add, Pi.add_apply]
  map_smul' c u := by
    have hu := memLp_domainTest (DomainPreH10.ofPre u)
    have hcu := memLp_domainTest (DomainPreH10.ofPre (c • u))
    apply Lp.ext
    filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, map_smul, DomainTestFn.coe_smul, Pi.smul_apply]

private lemma inner_preToLp (u v : DomainTestFn I Ω) :
    ⟪preToLpLinear (DomainPreH10.toPre u), preToLpLinear (DomainPreH10.toPre v)⟫_ℝ =
      ∫ x, u x * v x ∂riemannianVolume I M := by
  have hu := memLp_domainTest u; have hv := memLp_domainTest v
  change ⟪hu.toLp _, hv.toLp _⟫_ℝ = _
  rw [L2.inner_toLp]; refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hux; simp [hux, mul_comm]

private def preToLp : DomainPreH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  LinearMap.mkContinuous preToLpLinear 1 fun u ↦ by
    obtain ⟨u, rfl⟩ := (DomainPreH10.toPre (I := I)).surjective u
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_preToLp, DomainPreH10.inner_toPre]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ real_inner_self_nonneg)

/-- Continuous value operator `DomainH10 I Ω →L[ℝ] L²(M, dV)`. -/
def toLp : DomainH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  (preToLp (I := I) (Ω := Ω)).fromCompletion

private lemma toLp_ofTest_eq (u : DomainTestFn I Ω) :
    toLp (ofTest u) = preToLpLinear (DomainPreH10.toPre u) := by
  change (preToLp (I := I) (Ω := Ω)).fromCompletion
    ((DomainPreH10.toPre u : DomainPreH10 I Ω) :
      UniformSpace.Completion (DomainPreH10 I Ω)) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl

lemma toLp_ofTest_ae_eq (u : DomainTestFn I Ω) :
    toLp (ofTest u) =ᵐ[riemannianVolume I M] (u : M → ℝ) := by
  rw [toLp_ofTest_eq]
  exact (memLp_domainTest u).coeFn_toLp

theorem inner_toLp_ofTest (u v : DomainTestFn I Ω) :
    ⟪toLp (ofTest u), toLp (ofTest v)⟫_ℝ = ∫ x, u x * v x ∂riemannianVolume I M := by
  rw [toLp_ofTest_eq, toLp_ofTest_eq]
  exact inner_preToLp u v

lemma norm_toLp_le (w : DomainH10 I Ω) : ‖toLp w‖ ≤ ‖w‖ := by
  refine induction_on w (isClosed_le (by fun_prop) continuous_norm) fun u ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_toLp_ofTest, norm_ofTest_sq]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ real_inner_self_nonneg)

/-- Continuous `L²` mass bilinear form on `DomainH10 I Ω`. -/
def massForm : DomainH10 I Ω →L[ℝ] DomainH10 I Ω →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (toLp (I := I) (Ω := Ω)) (toLp (I := I) (Ω := Ω))

/-- Continuous Dirichlet energy bilinear form on `DomainH10 I Ω`. -/
def dirichletForm : DomainH10 I Ω →L[ℝ] DomainH10 I Ω →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (toLp (I := I) (Ω := Ω)) (toLp (I := I) (Ω := Ω))

/-- Continuous resolvent bilinear form `massForm + (h / 2) • dirichletForm` on `DomainH10 I Ω`. -/
def resolventForm (h : ℝ) : DomainH10 I Ω →L[ℝ] DomainH10 I Ω →L[ℝ] ℝ :=
  massForm (I := I) (Ω := Ω) + (h / 2) • dirichletForm (I := I) (Ω := Ω)

@[simp] lemma massForm_apply (w v : DomainH10 I Ω) : massForm w v = ⟪toLp w, toLp v⟫_ℝ := (rfl)

@[simp] lemma dirichletForm_apply (w v : DomainH10 I Ω) :
    dirichletForm w v = ⟪w, v⟫_ℝ - ⟪toLp w, toLp v⟫_ℝ := (rfl)

@[simp] lemma resolventForm_apply (h : ℝ) (w v : DomainH10 I Ω) :
    resolventForm h w v = massForm w v + (h / 2) * dirichletForm w v := by
  simp [resolventForm, add_apply, smul_apply, smul_eq_mul]

theorem massForm_ofTest (u v : DomainTestFn I Ω) :
    massForm (ofTest u) (ofTest v) = ∫ x, u x * v x ∂riemannianVolume I M :=
  inner_toLp_ofTest u v

theorem dirichletForm_ofTest (u v : DomainTestFn I Ω) :
    dirichletForm (ofTest u) (ofTest v) =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
  rw [dirichletForm_apply, inner_ofTest, inner_toLp_ofTest, add_sub_cancel_left]

lemma massForm_self_nonneg (w : DomainH10 I Ω) : 0 ≤ massForm w w := by
  rw [massForm_apply]; exact real_inner_self_nonneg

lemma dirichletForm_self_nonneg (w : DomainH10 I Ω) : 0 ≤ dirichletForm w w := by
  induction w using induction_on with
  | hp => exact isClosed_le continuous_const (by fun_prop)
  | h u => rw [dirichletForm_ofTest]; exact integral_nonneg fun _ ↦ real_inner_self_nonneg

/-- Coercivity of `resolventForm h` on `DomainH10 I Ω` for `h > 0` with constant `min 1 (h / 2)`. -/
theorem isCoercive_resolventForm {h : ℝ} (hh : 0 < h) :
    IsCoercive (resolventForm (I := I) (Ω := Ω) h) := by
  refine ⟨min 1 (h / 2), lt_min one_pos (half_pos hh), fun w ↦ ?_⟩
  have hm : 0 ≤ massForm w w := massForm_self_nonneg w
  have hd : 0 ≤ dirichletForm w w := dirichletForm_self_nonneg w
  have hsum : massForm w w + dirichletForm w w = ‖w‖ * ‖w‖ := by
    rw [massForm_apply, dirichletForm_apply, add_sub_cancel, real_inner_self_eq_norm_mul_norm]
  calc min 1 (h / 2) * ‖w‖ * ‖w‖
      = min 1 (h / 2) * (massForm w w + dirichletForm w w) := by rw [mul_assoc, ← hsum]
    _ ≤ 1 * massForm w w + (h / 2) * dirichletForm w w := by
        nlinarith [min_le_left 1 (h / 2), min_le_right 1 (h / 2)]
    _ = resolventForm h w w := by simp [resolventForm, add_apply, smul_apply, smul_eq_mul]

end DomainH10

end CompletionAndForms

end DomainSobolev

/-! ### 2. Local Smooth Cutoffs and Laplace–Beltrami Germ Congruence -/

section SmoothCutoffs

/-- Germ invariance of `laplaceBeltrami`: two `C²` functions agreeing on a neighborhood of `x`
have equal Laplace–Beltrami values at `x`. -/
lemma laplaceBeltrami_congr_nhds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hev : f =ᶠ[𝓝 x] g) :
    laplaceBeltrami I f x = laplaceBeltrami I g x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hg : ContMDiffAt I 𝓘(ℝ) 2 g x := hf.congr_of_eventuallyEq hev.symm
  have hgrad {u : M → ℝ} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
      MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I u y⟩ : TangentBundle I M)) x :=
    (contMDiffAt_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using hu)).mdifferentiableAt (by simp)
  obtain ⟨O, hO_mem, hO_eq⟩ := hev.exists_mem
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hO_mem
  have hev_grad : ∀ᶠ y in 𝓝 x, mgradient I f y = mgradient I g y := by
    filter_upwards [hU_open.mem_nhds hxU] with y hyU
    have hy_ev : f =ᶠ[𝓝 y] g :=
      Filter.eventually_of_mem (hU_open.mem_nhds hyU) fun z hz ↦ hO_eq (hU_sub hz)
    apply ext_inner_right ℝ; intro v
    rw [inner_mgradient, inner_mgradient, hy_ev.mvfderiv_eq]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hgrad hf) (hgrad hg) Filter.univ_mem hev_grad
  rw [laplaceBeltrami_def, laplaceBeltrami_def, divergence_def, divergence_def, hcov]

/-- Existence of a `[0, 1]`-valued smooth cutoff `χ ∈ DomainTestFn I Ω` equal to `1` on a
precompact open neighborhood `V` of a compact subset `K ⊆ Ω`. -/
lemma exists_smooth_cutoff_on_domain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    {Ω : Opens M} {K : Set M} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set M)) :
    ∃ (V : Set M) (χ : DomainTestFn I Ω),
      IsOpen V ∧ K ⊆ V ∧ closure V ⊆ (Ω : Set M) ∧ IsCompact (closure V) ∧
      (∀ x ∈ V, χ x = 1) ∧ ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨V, hV_open, hKV, hclV_Ω, hclV_comp⟩ :=
    exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  obtain ⟨W, hW_open, hclV_W, hclW_Ω, hclW_comp⟩ :=
    exists_open_between_and_isCompact_closure hclV_comp Ω.isOpen hclV_Ω
  obtain ⟨χ₀, hχ_cmd, hχ_rng, hχ_supp, hχ_one⟩ :=
    exists_contMDiff_support_eq_eq_one_iff I (n := (⊤ : ℕ∞)) hW_open isClosed_closure hclV_W
  have htsupp_W : tsupport χ₀ ⊆ closure W := by rw [tsupport, hχ_supp]
  refine ⟨V, DomainTestFn.ofSmooth ⟨χ₀, hχ_cmd⟩
    (hclW_comp.of_isClosed_subset (isClosed_tsupport χ₀) htsupp_W) (htsupp_W.trans hclW_Ω),
    hV_open, hKV, hclV_Ω, hclV_comp,
    fun x hx ↦ (hχ_one x).mp (subset_closure hx), fun x ↦ hχ_rng (mem_range_self x)⟩

/-- Extension by zero outside `s` of a cutoff product `χ * g`. -/
def cutoffMulExtend {M : Type*} (s : Set M) (χ g : M → ℝ) (x : M) : ℝ := by
  classical exact if x ∈ s then χ x * g x else 0

lemma cutoffMulExtend_of_mem {M : Type*} {s : Set M} {χ g : M → ℝ} {x : M} (hx : x ∈ s) :
    cutoffMulExtend s χ g x = χ x * g x := by
  classical simp [cutoffMulExtend, hx]

lemma cutoffMulExtend_of_notMem {M : Type*} {s : Set M} {χ g : M → ℝ} {x : M} (hx : x ∉ s) :
    cutoffMulExtend s χ g x = 0 := by
  classical simp [cutoffMulExtend, hx]

lemma contMDiff_cutoffMulExtend
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {s : Set M} (hs : IsOpen s) {g : M → ℝ} (hg : ContMDiffOn I 𝓘(ℝ) ∞ g s)
    {χ : M → ℝ} (hχ_cd : ContMDiff I 𝓘(ℝ) ∞ χ) (hχ_supp : tsupport χ ⊆ s) :
    ContMDiff I 𝓘(ℝ) ∞ (cutoffMulExtend s χ g) := by
  intro x
  by_cases hx : x ∈ s
  · refine (hχ_cd.contMDiffAt.mul (hg.contMDiffAt (hs.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [hs.mem_nhds hx] with y hy
    exact cutoffMulExtend_of_mem hy
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h ↦ hx (hχ_supp h)] with y hy
    have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    by_cases hys : y ∈ s
    · rw [cutoffMulExtend_of_mem hys, h0, zero_mul]
    · exact cutoffMulExtend_of_notMem hys

lemma hasCompactSupport_cutoffMulExtend
    {M : Type*} [TopologicalSpace M] {s : Set M} {χ g : M → ℝ} (hχ : HasCompactSupport χ) :
    HasCompactSupport (cutoffMulExtend s χ g) := by
  refine hχ.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_) (isClosed_tsupport _))
  by_cases hxs : x ∈ s
  · rw [cutoffMulExtend_of_mem hxs, h0, zero_mul]
  · exact cutoffMulExtend_of_notMem hxs

end SmoothCutoffs

end PaperLib.ProbabilityTheory

end
end
