/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.AnosovDiffeo
public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.Topological.Recurrence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Discrete-Time Uniformly Hyperbolic Sets, Axiom A Diffeomorphisms, and Exponential Separation

This module introduces discrete-time uniformly hyperbolic compact invariant sets, Smale Axiom A
diffeomorphisms, and equilibrium states on $C^1$ Riemannian manifolds (polymorphic in the model
with corners `I : ModelWithCorners ℝ E H`), proves inversion permanence, establishes the adapted
finite-sum hyperbolic norm and discrete maximum principle yielding exponential two-sided orbit
separation and two-sided expansivity on any compact uniformly hyperbolic set $\Lambda$, and
provides identity-map sharpness counterexamples.

## Main declarations

- `Dynamics.IsUniformlyHyperbolicSetWith`, `Dynamics.IsUniformlyHyperbolicSet`,
  `Dynamics.IsAxiomADiffeo`, `Dynamics.IsEquilibriumState`, `Dynamics.restrictHomeomorph`:
  canonical predicates for discrete-time hyperbolic sets, Axiom A diffeomorphisms, equilibrium
  states, and invariant-set homeomorphism restrictions.
- `Dynamics.IsUniformlyHyperbolicSetWith.symm`, `Dynamics.IsUniformlyHyperbolicSet.symm`,
  `Dynamics.IsAnosovDiffeoWith.isUniformlyHyperbolicSetWith_univ`,
  `Dynamics.IsAnosovDiffeo.isUniformlyHyperbolicSet_univ`,
  `Dynamics.IsAnosovDiffeo.isAxiomADiffeo_of_dense_periodicPts`: inversion permanence and Anosov
  realization.
- `Dynamics.exists_exp_twoSided_separation_of_isUniformlyHyperbolicSetWith`,
  `Dynamics.exists_exp_twoSided_separation_of_isUniformlyHyperbolicSet`,
  `Dynamics.IsUniformlyHyperbolicSet.isTwoSidedExpansive_restrict`: exponential two-sided orbit
  separation and two-sided expansivity on compact uniformly hyperbolic sets via the adapted norm
  and discrete maximum principle.
- `Dynamics.not_isUniformlyHyperbolicSetWith_refl`, `Dynamics.not_isUniformlyHyperbolicSet_refl`,
  `Dynamics.not_isAxiomADiffeo_refl`: sharpness counterexamples on nontrivial manifolds.

## References

* Alejandro Rodriguez Sponheimer, *A Recurrence-type Strong Borel--Cantelli Lemma for Axiom A
  Diffeomorphisms*, arXiv:2307.12928 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Uniformly hyperbolic sets, Axiom A diffeomorphisms, and equilibrium states -/

section AxiomADefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Explicit-constant uniformly hyperbolic compact invariant set $\Lambda \subseteq M$ for a
$C^1$ diffeomorphism $f : M \simeq_t M$: $\Lambda$ is compact and $f$-invariant ($f(\Lambda) =
\Lambda$), $1 \le C$, $0 < \lambda < 1$, and there is a continuous $Df$-invariant splitting
projection $P_x$ on $T_x M$ ($x \in \Lambda$) with uniform forward contraction on
$\mathrm{range}(P_x)$ and backward contraction on $\ker(P_x)$ at rate $C \lambda^n$. -/
def IsUniformlyHyperbolicSetWith (f : M ≃ₜ M) (Λ : Set M) (C lam : ℝ) : Prop :=
  IsCompact Λ ∧ (⇑f '' Λ = Λ) ∧ 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
    ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
    ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
      (∀ x ∈ Λ, (P x).comp (P x) = P x) ∧
      (∀ x ∈ Λ, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
      ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) Λ ∧
      (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
        ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
      (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
        ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)

/-- Definitional unfolding of `Dynamics.IsUniformlyHyperbolicSetWith`. -/
lemma isUniformlyHyperbolicSetWith_def (f : M ≃ₜ M) (Λ : Set M) (C lam : ℝ) :
    IsUniformlyHyperbolicSetWith I f Λ C lam =
      (IsCompact Λ ∧ (⇑f '' Λ = Λ) ∧ 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
        ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
        ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
          (∀ x ∈ Λ, (P x).comp (P x) = P x) ∧
          (∀ x ∈ Λ, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
          ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) Λ ∧
          (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
          (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)) := rfl

@[simp, grind =]
lemma isUniformlyHyperbolicSetWith_iff {f : M ≃ₜ M} {Λ : Set M} {C lam : ℝ} :
    IsUniformlyHyperbolicSetWith I f Λ C lam ↔
      IsCompact Λ ∧ (⇑f '' Λ = Λ) ∧ 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
        ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
        ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
          (∀ x ∈ Λ, (P x).comp (P x) = P x) ∧
          (∀ x ∈ Λ, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
          ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) Λ ∧
          (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
          (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖) := Iff.rfl

/-- Existential uniformly hyperbolic compact invariant set predicate on `(M, I)`. -/
def IsUniformlyHyperbolicSet (f : M ≃ₜ M) (Λ : Set M) : Prop :=
  ∃ C lam, IsUniformlyHyperbolicSetWith I f Λ C lam

/-- Definitional unfolding of `Dynamics.IsUniformlyHyperbolicSet`. -/
lemma isUniformlyHyperbolicSet_def (f : M ≃ₜ M) (Λ : Set M) :
    IsUniformlyHyperbolicSet I f Λ = ∃ C lam, IsUniformlyHyperbolicSetWith I f Λ C lam := rfl

@[simp, grind =]
lemma isUniformlyHyperbolicSet_iff {f : M ≃ₜ M} {Λ : Set M} :
    IsUniformlyHyperbolicSet I f Λ ↔ ∃ C lam, IsUniformlyHyperbolicSetWith I f Λ C lam := Iff.rfl

/-- **Smale Axiom A diffeomorphism** on `(M, I)`: `f` is a $C^1$ diffeomorphism whose
nonwandering set $\Omega(f)$ is uniformly hyperbolic and equals the closure of the periodic
points ($\Omega(f) \subseteq \overline{\mathrm{Per}(f)}$). -/
def IsAxiomADiffeo (f : M ≃ₜ M) : Prop :=
  ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
    IsUniformlyHyperbolicSet I f (nonwanderingSet ⇑f) ∧
    nonwanderingSet ⇑f ⊆ closure (Function.periodicPts ⇑f)

/-- Definitional unfolding of `Dynamics.IsAxiomADiffeo`. -/
lemma isAxiomADiffeo_def (f : M ≃ₜ M) :
    IsAxiomADiffeo I f =
      (ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
        IsUniformlyHyperbolicSet I f (nonwanderingSet ⇑f) ∧
        nonwanderingSet ⇑f ⊆ closure (Function.periodicPts ⇑f)) := rfl

@[simp, grind =]
lemma isAxiomADiffeo_iff {f : M ≃ₜ M} :
    IsAxiomADiffeo I f ↔
      ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
        IsUniformlyHyperbolicSet I f (nonwanderingSet ⇑f) ∧
        nonwanderingSet ⇑f ⊆ closure (Function.periodicPts ⇑f) := Iff.rfl

end AxiomADefs

section EquilibriumStateDef

variable {X : Type*} [UniformSpace X] [MeasurableSpace X]

/-- A Borel probability measure $\mu$ is an **equilibrium state** for a transformation $f : X \to X$
and potential $\varphi : X \to \mathbb{R}$ if $\mu$ is an $f$-invariant probability measure,
$\varphi \in L^1(\mu)$, $h_\mu(f) < \infty$, and
$h_\mu(f) + \int \varphi \, d\mu = P_{\mathrm{top}}(f, \varphi)$. Comparing in `EReal` avoids the
`EReal.toReal ⊤ = 0` junk value. -/
def IsEquilibriumState (f : X → X) (φ : X → ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧ Integrable φ μ ∧
    kolmogorovSinaiEntropy f μ ≠ ⊤ ∧
    ((measureFreeEnergy f φ μ : ℝ) : EReal) = topologicalPressure f φ Set.univ

/-- Definitional unfolding of `Dynamics.IsEquilibriumState`. -/
lemma isEquilibriumState_def (f : X → X) (φ : X → ℝ) (μ : Measure X) :
    IsEquilibriumState f φ μ =
      (IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧ Integrable φ μ ∧
        kolmogorovSinaiEntropy f μ ≠ ⊤ ∧
        ((measureFreeEnergy f φ μ : ℝ) : EReal) = topologicalPressure f φ Set.univ) := rfl

@[simp, grind =]
lemma isEquilibriumState_iff {f : X → X} {φ : X → ℝ} {μ : Measure X} :
    IsEquilibriumState f φ μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧ Integrable φ μ ∧
        kolmogorovSinaiEntropy f μ ≠ ⊤ ∧
        ((measureFreeEnergy f φ μ : ℝ) : EReal) = topologicalPressure f φ Set.univ := Iff.rfl

lemma IsEquilibriumState.isProbabilityMeasure {f : X → X} {φ : X → ℝ} {μ : Measure X}
    (h : IsEquilibriumState f φ μ) : IsProbabilityMeasure μ := h.1

lemma IsEquilibriumState.measurePreserving {f : X → X} {φ : X → ℝ} {μ : Measure X}
    (h : IsEquilibriumState f φ μ) : MeasurePreserving f μ μ := h.2.1

lemma IsEquilibriumState.integrable {f : X → X} {φ : X → ℝ} {μ : Measure X}
    (h : IsEquilibriumState f φ μ) : Integrable φ μ := h.2.2.1

lemma IsEquilibriumState.kolmogorovSinaiEntropy_ne_top {f : X → X} {φ : X → ℝ} {μ : Measure X}
    (h : IsEquilibriumState f φ μ) : kolmogorovSinaiEntropy f μ ≠ ⊤ := h.2.2.2.1

lemma IsEquilibriumState.freeEnergy_eq_pressure {f : X → X} {φ : X → ℝ} {μ : Measure X}
    (h : IsEquilibriumState f φ μ) :
    ((measureFreeEnergy f φ μ : ℝ) : EReal) = topologicalPressure f φ Set.univ := h.2.2.2.2

end EquilibriumStateDef

/-! ### 2. Basic API, inversion permanence, Anosov realization, and sharpness -/

section BasicAPI

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma mfderiv_symm_comp_mfderiv_local {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) :
    (mfderiv I I f.symm (f x)).comp (mfderiv I I f x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [← mfderiv_comp x ((hfs (f x)).mdifferentiableAt one_ne_zero)
    ((hf x).mdifferentiableAt one_ne_zero)]
  have hcomp : (f.symm : M → M) ∘ f = id := funext f.symm_apply_apply
  rw [hcomp, mfderiv_id]

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma mfderiv_comp_mfderiv_symm_local {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) :
    (mfderiv I I f (f.symm x)).comp (mfderiv I I f.symm x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  mfderiv_symm_comp_mfderiv_local (f := f.symm) hfs hf x

private lemma symm_image_eq_of_image_eq {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {Λ : Set X}
    (hΛ : ⇑f '' Λ = Λ) : ⇑f.symm '' Λ = Λ := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hΛ] at hy; obtain ⟨z, hz, rfl⟩ := hy; rwa [f.symm_apply_apply]
  · intro hx; exact ⟨f x, hΛ ▸ mem_image_of_mem ⇑f hx, f.symm_apply_apply x⟩

/-- Inversion permanence for `Dynamics.IsUniformlyHyperbolicSetWith`. -/
theorem IsUniformlyHyperbolicSetWith.symm {f : M ≃ₜ M} {Λ : Set M} {C lam : ℝ}
    (h : IsUniformlyHyperbolicSetWith I f Λ C lam) :
    IsUniformlyHyperbolicSetWith I f.symm Λ C lam := by
  rcases h with ⟨hK, hinvΛ, hC, hlam0, hlam1, hf, hfs, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩
  have hinvSymm : ⇑f.symm '' Λ = Λ := symm_image_eq_of_image_eq hinvΛ
  refine ⟨hK, hinvSymm, hC, hlam0, hlam1, hfs, hf,
    fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x) - P x,
    fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, fun x hx n v ↦ ?_, fun x hx n v ↦ ?_⟩
  · ext v; simp [DFunLike.congr_fun (hPidem x hx) v]
  · ext v
    have hfx_mem : f.symm x ∈ Λ := hinvSymm ▸ mem_image_of_mem ⇑f.symm hx
    have h1 : mfderiv I I f (f.symm x) (P (f.symm x) (mfderiv I I f.symm x v)) =
        P (f (f.symm x)) (mfderiv I I f (f.symm x) (mfderiv I I f.symm x v)) :=
      DFunLike.congr_fun (hPinv (f.symm x) hfx_mem) (mfderiv I I f.symm x v)
    have h2 : mfderiv I I f (f.symm x) (mfderiv I I f.symm x v) = v :=
      DFunLike.congr_fun (mfderiv_comp_mfderiv_symm_local hf hfs x) v
    rw [h2, f.apply_symm_apply x] at h1
    have h3 : mfderiv I I f.symm x (P x v) = P (f.symm x) (mfderiv I I f.symm x v) := by
      have h4 := congrArg (mfderiv I I f.symm x) h1.symm
      have h5 := DFunLike.congr_fun (mfderiv_symm_comp_mfderiv_local hf hfs (f.symm x))
        (P (f.symm x) (mfderiv I I f.symm x v))
      rw [f.apply_symm_apply x] at h5
      exact h4.trans h5
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, map_sub, h3]
  · intro x₀ hx₀
    rw [continuousWithinAt_hom_bundle]
    have hP₀ := hPcont x₀ hx₀
    rw [continuousWithinAt_hom_bundle] at hP₀
    refine ⟨continuousWithinAt_id, ?_⟩
    refine ((continuousWithinAt_const (b := ContinuousLinearMap.id ℝ E)).sub
      hP₀.2).congr_of_eventuallyEq ?_ ?_
    · filter_upwards
        [nhdsWithin_le_nhds ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))]
        with x hx
      ext v
      have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := hx
      simp only [ContinuousLinearMap.inCoordinates_eq hbase hbase, FunLike.coe_sub,
        Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    · ext v
      have hbase : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := mem_chart_source H x₀
      simp only [ContinuousLinearMap.inCoordinates_eq hbase hbase, FunLike.coe_sub,
        Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  · simpa only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply] using hbwd x hx n v
  · have hsub : v - (ContinuousLinearMap.id ℝ (TangentSpace I x) - P x) v = P x v := by
      simp [sub_sub_cancel]
    rw [hsub]
    exact hfwd x hx n v

/-- Inversion permanence for `Dynamics.IsUniformlyHyperbolicSet`. -/
theorem IsUniformlyHyperbolicSet.symm {f : M ≃ₜ M} {Λ : Set M}
    (h : IsUniformlyHyperbolicSet I f Λ) : IsUniformlyHyperbolicSet I f.symm Λ := by
  rcases h with ⟨C, lam, hC⟩; exact ⟨C, lam, hC.symm⟩

/-- Every Anosov diffeomorphism on a compact manifold has `Set.univ` uniformly hyperbolic. -/
theorem IsAnosovDiffeoWith.isUniformlyHyperbolicSetWith_univ [CompactSpace M]
    {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    IsUniformlyHyperbolicSetWith I f Set.univ C lam := by
  rcases h with ⟨hC, hlam0, hlam1, hf, hfs, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩
  refine ⟨isCompact_univ, Set.image_univ.trans f.surjective.range_eq, hC, hlam0, hlam1, hf, hfs, P,
    fun x _ ↦ hPidem x, fun x _ ↦ hPinv x, hPcont.continuousOn,
    fun x _ n v ↦ hfwd x n v, fun x _ n v ↦ hbwd x n v⟩

/-- Every Anosov diffeomorphism on a compact manifold has `Set.univ` uniformly hyperbolic. -/
theorem IsAnosovDiffeo.isUniformlyHyperbolicSet_univ [CompactSpace M]
    {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) :
    IsUniformlyHyperbolicSet I f Set.univ := by
  rcases h with ⟨C, lam, hC⟩; exact ⟨C, lam, hC.isUniformlyHyperbolicSetWith_univ⟩

/-- Any Anosov diffeomorphism on a compact manifold with dense periodic points is Axiom A. -/
theorem IsAnosovDiffeo.isAxiomADiffeo_of_dense_periodicPts [CompactSpace M]
    {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) (hdense : Dense (Function.periodicPts ⇑f)) :
    IsAxiomADiffeo I f := by
  have hΩ : nonwanderingSet ⇑f = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    have hsub := closure_periodicPts_subset_nonwanderingSet (⇑f)
    rwa [hdense.closure_eq] at hsub
  rcases h with ⟨C, lam, hC⟩
  exact ⟨hC.contMDiff, hC.contMDiff_symm, hΩ ▸ ⟨C, lam, hC.isUniformlyHyperbolicSetWith_univ⟩,
    by rw [hdense.closure_eq]; exact Set.subset_univ _⟩

/-- Sharpness: the identity homeomorphism has no nonempty uniformly hyperbolic set on a manifold
with nontrivial tangent model `E`. -/
theorem not_isUniformlyHyperbolicSetWith_refl [Nontrivial E]
    {Λ : Set M} (hΛ : Λ.Nonempty) (C lam : ℝ) :
    ¬ IsUniformlyHyperbolicSetWith I (Homeomorph.refl M) Λ C lam := by
  intro h
  rcases h with ⟨-, -, hC, hlam0, hlam1, -, -, P, -, -, -, hfwd, hbwd⟩
  obtain ⟨x, hx⟩ := hΛ
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let v₀ : TangentSpace I x :=
    ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_chart_source H x)).symm e₀
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ he₀ <| by
    have h1 := congrArg ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_chart_source H x)) h0
    simpa [v₀] using h1
  have hnot_zero : P x v₀ ≠ 0 ∨ v₀ - P x v₀ ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hv₀ (by rw [← sub_add_cancel v₀ (P x v₀), hboth.2, hboth.1, add_zero])
  have hkill : ∀ w : TangentSpace I x, (∀ n : ℕ, ‖w‖ ≤ C * lam ^ n * ‖w‖) → w = 0 := by
    intro w hw; by_contra hw0
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have htend : Tendsto (fun n : ℕ ↦ C * lam ^ n * ‖w‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1)).mul tendsto_const_nhds
    obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 ‖w‖ hpos).exists
    exact absurd (hw n) (not_le.mpr hn)
  have hid : ∀ n : ℕ, ((Homeomorph.refl M : M → M)^[n]) = id := fun n ↦ by
    induction n with | zero => rfl | succ k ih => rw [Function.iterate_succ, ih]; rfl
  rcases hnot_zero with hP | hQ
  · exact hP (hkill (P x v₀) fun n ↦ by
      have h1 := hfwd x hx n v₀
      rw [hid n, mfderiv_id] at h1; exact h1)
  · exact hQ (hkill (v₀ - P x v₀) fun n ↦ by
      have h1 := hbwd x hx n v₀
      rw [show (Homeomorph.refl M).symm = Homeomorph.refl M from rfl, hid n, mfderiv_id] at h1
      exact h1)

/-- Sharpness: the identity homeomorphism has no nonempty uniformly hyperbolic set when `E` is
nontrivial. -/
theorem not_isUniformlyHyperbolicSet_refl [Nontrivial E]
    {Λ : Set M} (hΛ : Λ.Nonempty) :
    ¬ IsUniformlyHyperbolicSet I (Homeomorph.refl M) Λ := by
  rintro ⟨C, lam, h⟩; exact not_isUniformlyHyperbolicSetWith_refl (I := I) hΛ C lam h

/-- Sharpness: the identity homeomorphism on a nonempty manifold with nontrivial model space `E`
is never Axiom A. -/
theorem not_isAxiomADiffeo_refl [Nonempty M] [Nontrivial E] :
    ¬ IsAxiomADiffeo I (Homeomorph.refl M) := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hx₀ : x₀ ∈ nonwanderingSet ⇑(Homeomorph.refl M) :=
    recurrentSet_subset_nonwanderingSet _ (uniformlyRecurrentSet_subset_recurrentSet _
      (periodicPts_subset_uniformlyRecurrentSet _ ⟨1, Nat.one_pos, rfl⟩))
  exact not_isUniformlyHyperbolicSet_refl (I := I) ⟨x₀, hx₀⟩ h.2.2.1

end BasicAPI

/-! ### 3. Adapted 1-step norm, discrete maximum principle, and exponential two-sided separation -/

section ExponentialSeparation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

private lemma discrete_max_principle {r : ℝ} (hr0 : 0 ≤ r)
    {M : ℝ} {m : ℤ → ℝ} {N : ℕ}
    (hbound : ∀ k : ℤ, |k| ≤ N → m k ≤ M)
    (hstep : ∀ k : ℤ, |k| < N → m k ≤ r * max (m (k - 1)) (m (k + 1))) :
    ∀ j : ℕ, j ≤ N → ∀ k : ℤ, |k| + (j : ℤ) ≤ N → m k ≤ r ^ j * M := by
  intro j
  induction j with
  | zero =>
    intro _ k hk; rw [pow_zero, one_mul]; exact hbound k (by omega)
  | succ j ih =>
    intro hj k hk
    have hk_lt : |k| < N := by omega
    have hk1 : |k - 1| + (j : ℤ) ≤ N := by
      have : |k - 1| ≤ |k| + 1 := by simpa [sub_eq_add_neg] using abs_add_le k (-1 : ℤ)
      omega
    have hk2 : |k + 1| + (j : ℤ) ≤ N := by
      have : |k + 1| ≤ |k| + 1 := abs_add_le k (1 : ℤ)
      omega
    calc m k ≤ r * max (m (k - 1)) (m (k + 1)) := hstep k hk_lt
      _ ≤ r * (r ^ j * M) :=
          mul_le_mul_of_nonneg_left
            (max_le (ih (by omega) (k - 1) hk1) (ih (by omega) (k + 1) hk2)) hr0
      _ = r ^ (j + 1) * M := by rw [pow_succ']; ring

section ChartPrep

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma exists_uniform_fderiv_radius_local {U S : Set E} {g : E → E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, ∀ c ∈ S, Metric.closedBall c σ ⊆ U ∧
      ∀ v : E, ‖v‖ ≤ σ → ‖g (c + v) - g c - fderiv ℝ g c v‖ ≤ ε * ‖v‖ := by
  classical
  have hcont : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have hloc : ∀ u ∈ S, ∃ σ > 0, Metric.closedBall u (2 * σ) ⊆ U ∧
      ∀ w ∈ Metric.closedBall u (2 * σ), ‖fderiv ℝ g w - fderiv ℝ g u‖ ≤ ε / 2 := fun u hu ↦ by
    obtain ⟨σ₁, hσ₁, hU₁⟩ := Metric.isOpen_iff.mp hU u (hSU hu)
    obtain ⟨σ₂, hσ₂, hε₂⟩ := Metric.continuousAt_iff.mp
      ((hcont u (hSU hu)).continuousAt (hU.mem_nhds (hSU hu))) (ε / 2) (by positivity)
    let σ : ℝ := min σ₁ σ₂ / 3
    refine ⟨σ, by positivity, fun w hw ↦ hU₁ ?_, fun w hw ↦ ?_⟩
    · rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball]; dsimp only [σ] at hw
      linarith [div_le_div_of_nonneg_right (min_le_left σ₁ σ₂) (by norm_num : (0 : ℝ) ≤ 3)]
    · rw [← dist_eq_norm]; rw [Metric.mem_closedBall] at hw; dsimp only [σ] at hw
      exact (hε₂ (by
        linarith [div_le_div_of_nonneg_right (min_le_right σ₁ σ₂) (by norm_num : (0 : ℝ) ≤ 3)])).le
  choose σ_of hσ_pos hσ_U hσ_lip using hloc
  obtain ⟨t, ht_sub, ht_cov⟩ := hS.elim_nhds_subcover
    (fun u ↦ if hu : u ∈ S then Metric.ball u (σ_of u hu) else univ) fun u hu ↦ by
      simp only [hu, ↓reduceDIte]; exact Metric.ball_mem_nhds u (hσ_pos u hu)
  let σ : ℝ := if hne : t.Nonempty then
    t.inf' hne (fun u ↦ if hu : u ∈ S then σ_of u hu else 1) else 1
  have hσ0 : 0 < σ := by
    dsimp only [σ]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro u hu
      simp only [ht_sub u hu, ↓reduceDIte]; exact hσ_pos u (ht_sub u hu)
    · exact zero_lt_one
  refine ⟨σ, hσ0, fun c hc ↦ ?_⟩
  obtain ⟨u, hut, hcu⟩ := mem_iUnion₂.mp (ht_cov hc)
  have huS : u ∈ S := ht_sub u hut
  simp only [huS, ↓reduceDIte] at hcu
  have hσ_le : σ ≤ σ_of u huS := by
    have hne : t.Nonempty := ⟨u, hut⟩
    simp only [σ, hne, ↓reduceDIte]
    exact (Finset.inf'_le (f := fun x ↦ if hx : x ∈ S then σ_of x hx else 1) hut).trans_eq
      (by simp only [huS, ↓reduceDIte])
  have hcb_sub : Metric.closedBall c σ ⊆ Metric.closedBall u (2 * σ_of u huS) := fun w hw ↦ by
    rw [Metric.mem_closedBall] at hw ⊢; rw [Metric.mem_ball] at hcu; linarith [dist_triangle w c u]
  have hc_sub : Metric.closedBall c σ ⊆ U := hcb_sub.trans (hσ_U u huS)
  refine ⟨hc_sub, fun v hv ↦ ?_⟩
  let hfun : E → E := fun w ↦ g w - fderiv ℝ g c w
  have hdiff : ∀ w ∈ Metric.closedBall c σ, DifferentiableAt ℝ hfun w := fun w hw ↦
    ((hg.differentiableOn one_ne_zero w (hc_sub hw)).differentiableAt
      (hU.mem_nhds (hc_sub hw))).sub (fderiv ℝ g c).differentiableAt
  have hfd_bound : ∀ w ∈ Metric.closedBall c σ, ‖fderiv ℝ hfun w‖ ≤ ε := fun w hw ↦ by
    have hgw := (hg.differentiableOn one_ne_zero w (hc_sub hw)).differentiableAt
      (hU.mem_nhds (hc_sub hw))
    have hsub : fderiv ℝ hfun w = fderiv ℝ g w - fderiv ℝ g c :=
      (hgw.hasFDerivAt.sub (fderiv ℝ g c).hasFDerivAt).fderiv
    rw [hsub]
    calc ‖fderiv ℝ g w - fderiv ℝ g c‖
        = ‖(fderiv ℝ g w - fderiv ℝ g u) - (fderiv ℝ g c - fderiv ℝ g u)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ g w - fderiv ℝ g u‖ + ‖fderiv ℝ g c - fderiv ℝ g u‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hσ_lip u huS w (hcb_sub hw))
          (hσ_lip u huS c (hcb_sub (Metric.mem_closedBall_self hσ0.le)))
      _ = ε := add_halves ε
  have hmvt := (convex_closedBall c σ).norm_image_sub_le_of_norm_fderiv_le hdiff hfd_bound
    (x := c) (Metric.mem_closedBall_self hσ0.le)
    (y := c + v) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
  have heq : hfun (c + v) - hfun c = g (c + v) - g c - fderiv ℝ g c v := by
    simp only [hfun, map_add]; abel
  rwa [heq, add_sub_cancel_left] at hmvt

private structure SepChart (z : M) where
  r : ℝ
  ρ : ℝ
  K : ℝ
  hr : 0 < r
  hρ : 0 < ρ
  hK : 1 ≤ K
  hsrc : Metric.closedBall z (7 * r) ⊆ (chartAt H z).source
  htriv : ∀ p ∈ Metric.closedBall z (7 * r),
    ‖(trivializationAt E (TangentSpace I) z).continuousLinearMapAt ℝ p‖ ≤ K
  hsymmL : ∀ p ∈ Metric.closedBall z (7 * r),
    ‖(trivializationAt E (TangentSpace I) z).symmL ℝ p‖ ≤ K
  hlip_φ : ∀ p ∈ Metric.closedBall z (2 * r), ∀ q ∈ Metric.closedBall z (2 * r),
    dist (extChartAt I z p) (extChartAt I z q) ≤ K * dist p q
  htgt : Metric.closedBall (extChartAt I z z) (3 * ρ) ⊆ (extChartAt I z).target
  hlip_symm : ∀ u ∈ Metric.closedBall (extChartAt I z z) (3 * ρ),
    ∀ v ∈ Metric.closedBall (extChartAt I z z) (3 * ρ),
      dist ((extChartAt I z).symm u) ((extChartAt I z).symm v) ≤ K * dist u v
  hmap_φ : ∀ p ∈ Metric.closedBall z (2 * r),
    extChartAt I z p ∈ Metric.ball (extChartAt I z z) ρ

private lemma extChartAt_dist_le_of_ball_sep [IsRiemannianManifold I M]
    {z : M} {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (hsrc : Metric.ball z (7 * r) ⊆ (chartAt H z).source)
    (htriv : ∀ p ∈ Metric.ball z (7 * r),
      ‖(trivializationAt E (TangentSpace I) z).continuousLinearMapAt ℝ p‖ ≤ K)
    {p q : M} (hp : p ∈ Metric.closedBall z (2 * r)) (hq : q ∈ Metric.closedBall z (2 * r)) :
    dist (extChartAt I z p) (extChartAt I z q) ≤ K * dist p q := by
  have hK0 : 0 < K := by linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min (δ / K) r
  have hε0 : 0 < ε := lt_min (div_pos hδ hK0) hr
  have hεK : K * ε ≤ δ :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hK0.le).trans_eq (mul_div_cancel₀ δ hK0.ne')
  have hlt : Manifold.riemannianEDist I p q < ENNReal.ofReal (dist p q + ε) := by
    rw [← IsRiemannianManifold.out (I := I) p q, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
  have hγball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball z (7 * r) := fun t ht ↦ by
    have hed : edist p (γ t) < ENNReal.ofReal (dist p q + ε) :=
      calc edist p (γ t) = Manifold.riemannianEDist I p (γ t) := IsRiemannianManifold.out p (γ t)
        _ ≤ Manifold.pathELength I γ 0 t :=
            Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl ht.1
        _ ≤ Manifold.pathELength I γ 0 1 := Manifold.pathELength_mono le_rfl ht.2
        _ < ENNReal.ofReal (dist p q + ε) := hlen
    have hdp : dist p (γ t) < dist p q + ε :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by rwa [edist_dist] at hed)
    rw [Metric.mem_ball, dist_comm]
    have hzp : dist z p ≤ 2 * r := by rwa [dist_comm]
    have hpq_le : dist p q ≤ 4 * r := by
      have : dist z q ≤ 2 * r := by rwa [dist_comm]
      linarith [dist_triangle p z q, Metric.mem_closedBall.mp hp]
    linarith [dist_triangle z p (γ t), min_le_right (δ / K) r]
  let Knn : ℝ≥0 := ⟨K, hK0.le⟩
  have hstep : ‖extChartAt I z q - extChartAt I z p‖ₑ ≤ Knn * ENNReal.ofReal (dist p q + ε) := by
    have hbound := TauCeti.Manifold.enorm_extChartAt_sub_le_mul_pathELength z zero_le_one
      hγ.contMDiffOn (fun t ht ↦ hsrc (hγball t ht)) (C := Knn) fun t ht ↦ by
        have hv : ‖(mfderiv% (extChartAt I z) (γ t)) (mfderiv[Icc 0 1] γ t 1)‖ₑ =
            ‖((trivializationAt E (TangentSpace I) z).continuousLinearMapAt ℝ (γ t))
              (mfderiv[Icc 0 1] γ t 1)‖ₑ := by
          rw [TangentBundle.continuousLinearMapAt_trivializationAt (hsrc (hγball t ht))]; rfl
        rw [hv, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal <| (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (htriv (γ t) (hγball t ht)) (norm_nonneg _))
    rw [hγ0, hγ1] at hbound; exact hbound.trans (mul_le_mul_of_nonneg_left hlen.le bot_le)
  have hreal : dist (extChartAt I z p) (extChartAt I z q) ≤ K * (dist p q + ε) := by
    rw [dist_comm, dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_mul hK0.le, ofReal_norm, ENNReal.ofReal_eq_coe_nnreal hK0.le]
    exact hstep
  linarith

private noncomputable def sepChartAt [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (z : M) : SepChart (I := I) z :=
  Classical.choice <| by
    obtain ⟨C₁, -, hC₁⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) z
    obtain ⟨C₂, -, hC₂⟩ := eventually_norm_symmL_trivializationAt_lt E (TangentSpace I) z
    obtain ⟨R₁, hR₁, hR₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and (chart_source_mem_nhds H z) (hC₁.and hC₂))
    have hsymm_cd : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I z).symm (extChartAt I z z) :=
      (contMDiffOn_extChartAt_symm z _ (mem_extChartAt_target (I := I) z)).contMDiffAt
        ((isOpen_extChartAt_target (I := I) z).mem_nhds (mem_extChartAt_target (I := I) z))
    obtain ⟨ρ₁, hρ₁, C₃, hlip_symm⟩ :=
      TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hsymm_cd
    obtain ⟨ρ₂, hρ₂, hρ₂_tgt⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := I) z) _
      (mem_extChartAt_target (I := I) z)
    let ρ : ℝ := min ρ₁ ρ₂ / 4
    have hρ : 0 < ρ := by positivity
    let K : ℝ := max 1 (max (max C₁ C₂) (C₃ : ℝ))
    have hC₁K : C₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hC₂K : C₂ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hC₃K : (C₃ : ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨R₂, hR₂, hR₂_map⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_extChartAt (I := I) z) ρ hρ
    let r : ℝ := min (R₁ / 8) (R₂ / 3)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have h7r : Metric.closedBall z (7 * r) ⊆ Metric.ball z R₁ := fun p hp ↦ by
      rw [Metric.mem_closedBall] at hp; rw [Metric.mem_ball]; dsimp only [r] at hp
      linarith [min_le_left (R₁ / 8) (R₂ / 3)]
    have h3ρ₁ : Metric.closedBall (extChartAt I z z) (3 * ρ) ⊆ Metric.ball (extChartAt I z z) ρ₁ :=
      fun u hu ↦ by
        rw [Metric.mem_closedBall] at hu; rw [Metric.mem_ball]; dsimp only [ρ] at hu
        linarith [div_le_div_of_nonneg_right (min_le_left ρ₁ ρ₂) (by norm_num : (0 : ℝ) ≤ 4)]
    have h3ρ₂ : Metric.closedBall (extChartAt I z z) (3 * ρ) ⊆ Metric.ball (extChartAt I z z) ρ₂ :=
      fun u hu ↦ by
        rw [Metric.mem_closedBall] at hu; rw [Metric.mem_ball]; dsimp only [ρ] at hu
        linarith [div_le_div_of_nonneg_right (min_le_right ρ₁ ρ₂) (by norm_num : (0 : ℝ) ≤ 4)]
    exact ⟨⟨r, ρ, K, hr, hρ, le_max_left _ _,
      fun p hp ↦ (hR₁_prop p (h7r hp)).1,
      fun p hp ↦ (hR₁_prop p (h7r hp)).2.1.le.trans hC₁K,
      fun p hp ↦ (hR₁_prop p (h7r hp)).2.2.le.trans hC₂K,
      fun p hp q hq ↦ extChartAt_dist_le_of_ball_sep hr (le_max_left _ _)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).1)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).2.1.le.trans hC₁K)
        hp hq,
      fun u hu ↦ hρ₂_tgt (h3ρ₂ hu),
      fun u hu v hv ↦ (hlip_symm.dist_le_mul u (h3ρ₁ hu) v (h3ρ₁ hv)).trans
        (mul_le_mul_of_nonneg_right hC₃K dist_nonneg),
      fun p hp ↦ by
        rw [Metric.mem_closedBall] at hp; rw [Metric.mem_ball]; dsimp only [r] at hp
        exact hR₂_map (by linarith [min_le_right (R₁ / 8) (R₂ / 3)])⟩⟩

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_iterate_local {f : M → M} (hf : ContMDiff I I 1 f) (n : ℕ) :
    ContMDiff I I 1 (f^[n]) := by
  induction n with
  | zero => exact contMDiff_id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hf

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma mfderiv_iterate_succ_local {f : M → M} (hf : ContMDiff I I 1 f) (n : ℕ) (x : M) :
    mfderiv I I (f^[n + 1]) x =
      (mfderiv I I (f^[n]) (f x)).comp (mfderiv I I f x) := by
  rw [Function.iterate_succ]
  exact mfderiv_comp x ((contMDiff_iterate_local hf n _).mdifferentiableAt one_ne_zero)
    ((hf x).mdifferentiableAt one_ne_zero)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma fderiv_chart_comp_eq_sep [I.Boundaryless] {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    {a b z : M} (ha : z ∈ (chartAt H a).source) (hb : f z ∈ (chartAt H b).source) (v : E) :
    fderiv ℝ (fun u ↦ extChartAt I b (f ((extChartAt I a).symm u))) (extChartAt I a z) v =
      (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f z) hb
        (mfderiv I I f z
          (((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha).symm v)) := by
  have hfd := ((hf z).mdifferentiableAt one_ne_zero).hasMFDerivAt.hasFDerivWithinAt_of_mem_source
    ha hb
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hfd
  have h1 := DFunLike.congr_fun hfd.fderiv v
  have ha' : z ∈ (trivializationAt E (TangentSpace I) a).baseSet := ha
  have hb' : f z ∈ (trivializationAt E (TangentSpace I) b).baseSet := hb
  have hsymm_triv : mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm univ (extChartAt I a z) v =
      ((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha').symm v := by
    have hs := DFunLike.congr_fun (TangentBundle.symmL_trivializationAt (I := I) ha) v
    rw [ModelWithCorners.range_eq_univ] at hs
    have h2 := congrFun (Trivialization.symm_continuousLinearEquivAt_eq
      (e := trivializationAt E (TangentSpace I) a) (R := ℝ) ha') v
    exact hs.symm.trans h2.symm
  have hφ_triv : ∀ w : TangentSpace I (f z), mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f z) w =
      (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f z) hb' w :=
    fun w ↦ by
      have hp := DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt
        (I := I) hb) w
      have h2 := congrFun (Trivialization.coe_continuousLinearEquivAt_eq
        (e := trivializationAt E (TangentSpace I) b) (R := ℝ) hb') w
      exact hp.symm.trans h2.symm
  change fderiv ℝ (extChartAt I b ∘ f ∘ (extChartAt I a).symm) (extChartAt I a z) v = _
  rw [h1]
  change mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f z)
    (mfderiv I I f z (mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm univ (extChartAt I a z) v)) = _
  rw [hsymm_triv, hφ_triv]

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma mfderiv_proj_comm_symm {f : M ≃ₜ M} {Λ : Set M}
    (hinvΛ : ⇑f '' Λ = Λ) (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPinv : ∀ x ∈ Λ, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    {x : M} (hx : x ∈ Λ) (v : TangentSpace I x) :
    mfderiv I I f.symm x (P x v) = P (f.symm x) (mfderiv I I f.symm x v) := by
  have hfx : f.symm x ∈ Λ := (symm_image_eq_of_image_eq hinvΛ) ▸ mem_image_of_mem ⇑f.symm hx
  have h1 := DFunLike.congr_fun (hPinv (f.symm x) hfx) (mfderiv I I f.symm x v)
  have h2 := DFunLike.congr_fun (mfderiv_comp_mfderiv_symm_local hf hfs x) v
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [h2, f.apply_symm_apply x] at h1
  have h3 := congrArg (mfderiv I I f.symm x) h1.symm
  have h4 := DFunLike.congr_fun (mfderiv_symm_comp_mfderiv_local hf hfs (f.symm x))
    (P (f.symm x) (mfderiv I I f.symm x v))
  rw [f.apply_symm_apply x] at h4
  exact h3.trans h4

private lemma exists_proj_norm_bound {Λ : Set M} (hK : IsCompact Λ)
    {ch : ∀ z : M, SepChart (I := I) z} {s : Finset M} (hs_ne : s.Nonempty)
    (hs_cov : Λ ⊆ ⋃ a ∈ s, Metric.ball a (ch a).r) {K_max : ℝ} (hK_max : 1 ≤ K_max)
    (hK_le : ∀ a ∈ s, (ch a).K ≤ K_max)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPcont : ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) Λ) :
    ∃ M_P : ℝ, 1 ≤ M_P ∧ ∀ x ∈ Λ, ∀ v : TangentSpace I x, ‖P x v‖ ≤ M_P * ‖v‖ := by
  classical
  have hloc : ∀ a ∈ s, ∃ B : ℝ, ∀ x ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r),
      ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        a x a x (P x)‖ ≤ B := by
    intro a _
    have hcomp : IsCompact (Λ ∩ Metric.closedBall a (2 * (ch a).r)) :=
      hK.inter_right Metric.isClosed_closedBall
    have hcont : ContinuousOn (fun x : M ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I)
        E (TangentSpace I) a x a x (P x)) (Λ ∩ Metric.closedBall a (2 * (ch a).r)) := by
      have hsub : Λ ∩ Metric.closedBall a (2 * (ch a).r) ⊆ (chartAt H a).source := fun q hq ↦
        (ch a).hsrc (by
          rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hq.2, (ch a).hr])
      let trivH := trivializationAt (E →L[ℝ] E)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) a
      exact (continuous_snd.comp_continuousOn <| trivH.continuousOn.comp
        (hPcont.mono Set.inter_subset_left) fun q hq ↦
          trivH.mem_source.mpr ⟨hsub hq, hsub hq⟩).congr fun _ _ ↦ rfl
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont
    exact ⟨max 1 B, fun x hx ↦ (hB x hx).trans (le_max_right 1 B)⟩
  choose B_of hB_of using hloc
  let M₀ : ℝ := max 1 (s.attach.sup'
      (Finset.attach_nonempty_iff.mpr hs_ne) fun a ↦ B_of a.val a.property)
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  refine ⟨K_max ^ 2 * M₀, by nlinarith [one_le_pow₀ hK_max (n := 2)], fun x hx v ↦ ?_⟩
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs_cov hx)
  have hx_cb : x ∈ Metric.closedBall a (2 * (ch a).r) := by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp hxa, (ch a).hr]
  have hx_7r : x ∈ Metric.closedBall a (7 * (ch a).r) := by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp hxa, (ch a).hr]
  have hx_src : x ∈ (chartAt H a).source := (ch a).hsrc hx_7r
  set Ja := (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ x hx_src
  set Pa := ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) a x a x (P x)
  have hPx : P x v = Ja.symm (Pa (Ja v)) := by
    have ha' : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := hx_src
    rw [show Pa = (Ja : TangentSpace I x →L[ℝ] E).comp
      ((P x).comp (Ja.symm : E →L[ℝ] TangentSpace I x)) from
        ContinuousLinearMap.inCoordinates_eq ha' ha']
    simp [ContinuousLinearEquiv.symm_apply_apply]
  have hJa : ‖Ja v‖ ≤ K_max * ‖v‖ := by
    have hcoe := congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
      (trivializationAt E (TangentSpace I) a) (by exact hx_src)) v
    rw [hcoe]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (((ch a).htriv x hx_7r).trans (hK_le a ha)) (norm_nonneg v))
  have hJa_symm : ∀ w : E, ‖Ja.symm w‖ ≤ K_max * ‖w‖ := fun w ↦ by
    have hcoe := congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ)
      (trivializationAt E (TangentSpace I) a) (by exact hx_src)) w
    rw [hcoe]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (((ch a).hsymmL x hx_7r).trans (hK_le a ha)) (norm_nonneg w))
  have hPa : ‖Pa‖ ≤ M₀ := by
    have h1 : ‖Pa‖ ≤ B_of a ha := hB_of a ha x ⟨hx, hx_cb⟩
    have h2 : B_of a ha ≤
        s.attach.sup' (Finset.attach_nonempty_iff.mpr hs_ne) fun b ↦ B_of b.val b.property :=
      Finset.le_sup' (f := fun b : s ↦ B_of b.val b.property) (Finset.mem_attach s ⟨a, ha⟩)
    exact h1.trans (h2.trans (le_max_right 1 _))
  rw [hPx]
  calc ‖Ja.symm (Pa (Ja v))‖ ≤ K_max * ‖Pa (Ja v)‖ := hJa_symm _
    _ ≤ K_max * (M₀ * ‖Ja v‖) :=
        mul_le_mul_of_nonneg_left ((Pa.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hPa (norm_nonneg _))) (by linarith)
    _ ≤ K_max * (M₀ * (K_max * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJa (by linarith)) (by linarith)
    _ = K_max ^ 2 * M₀ * ‖v‖ := by ring

private lemma exists_chart_pair_rem_radius [I.Boundaryless] {Λ : Set M} (hK : IsCompact Λ)
    {ch : ∀ z : M, SepChart (I := I) z} {s : Finset M} (hs_ne : s.Nonempty)
    {g : M ≃ₜ M} (hg : ContMDiff I I 1 g) {ε_rem : ℝ} (hε : 0 < ε_rem) :
    ∃ σ > 0, ∀ a ∈ s, ∀ b ∈ s,
      ∀ c ∈ (extChartAt I a '' (Λ ∩ Metric.closedBall a (2 * (ch a).r))) ∩
          ((extChartAt I a).symm ⁻¹' (g ⁻¹' Metric.closedBall b (2 * (ch b).r))),
        Metric.closedBall c σ ⊆
          (extChartAt I a).target ∩ ((extChartAt I a).symm ⁻¹' (g ⁻¹' (chartAt H b).source)) ∧
        ∀ v : E, ‖v‖ ≤ σ →
          ‖extChartAt I b (g ((extChartAt I a).symm (c + v))) -
            extChartAt I b (g ((extChartAt I a).symm c)) -
            fderiv ℝ (fun u ↦ extChartAt I b (g ((extChartAt I a).symm u))) c v‖ ≤
            ε_rem * ‖v‖ := by
  classical
  have hpair : ∀ p : M × M, ∃ σ > 0,
      ∀ c ∈ (extChartAt I p.1 '' (Λ ∩ Metric.closedBall p.1 (2 * (ch p.1).r))) ∩
          ((extChartAt I p.1).symm ⁻¹' (g ⁻¹' Metric.closedBall p.2 (2 * (ch p.2).r))),
        Metric.closedBall c σ ⊆
          (extChartAt I p.1).target ∩
            ((extChartAt I p.1).symm ⁻¹' (g ⁻¹' (chartAt H p.2).source)) ∧
        ∀ v : E, ‖v‖ ≤ σ →
          ‖extChartAt I p.2 (g ((extChartAt I p.1).symm (c + v))) -
            extChartAt I p.2 (g ((extChartAt I p.1).symm c)) -
            fderiv ℝ (fun u ↦ extChartAt I p.2 (g ((extChartAt I p.1).symm u))) c v‖ ≤
            ε_rem * ‖v‖ := by
    intro p
    let a := p.1; let b := p.2
    let U : Set E :=
      (extChartAt I a).target ∩ ((extChartAt I a).symm ⁻¹' (g ⁻¹' (chartAt H b).source))
    let K_a : Set E := extChartAt I a '' (Λ ∩ Metric.closedBall a (2 * (ch a).r))
    let S : Set E := K_a ∩ ((extChartAt I a).symm ⁻¹' (g ⁻¹' Metric.closedBall b (2 * (ch b).r)))
    have hU_open : IsOpen U := by
      have h1 := (continuousOn_extChartAt_symm (I := I) a).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := I) a) ((chartAt H b).open_source.preimage g.continuous)
      simpa [U, Set.inter_assoc] using h1
    have hKa_comp : IsCompact K_a := by
      refine (hK.inter_right Metric.isClosed_closedBall).image_of_continuousOn
        ((continuousOn_extChartAt (I := I) a).mono fun z hz ↦ ?_)
      rw [extChartAt_source]
      exact (ch a).hsrc (by
        rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hz.2, (ch a).hr])
    have hKa_sub_tgt : K_a ⊆ (extChartAt I a).target := by
      rintro _ ⟨z, hz, rfl⟩
      exact (extChartAt I a).map_source <| by
        rw [extChartAt_source]
        exact (ch a).hsrc (by
          rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hz.2, (ch a).hr])
    have hS_sub_U : S ⊆ U := fun u hu ↦ ⟨hKa_sub_tgt hu.1, (ch b).hsrc <| by
      rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hu.2, (ch b).hr]⟩
    have hS_comp : IsCompact S := by
      have hcont : ContinuousOn (fun u ↦ g ((extChartAt I a).symm u)) K_a :=
        g.continuous.comp_continuousOn ((continuousOn_extChartAt_symm (I := I) a).mono hKa_sub_tgt)
      exact hKa_comp.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed hKa_comp.isClosed Metric.isClosed_closedBall)
        Set.inter_subset_left
    have hcd : ContDiffOn ℝ 1 (fun u ↦ extChartAt I b (g ((extChartAt I a).symm u))) U := by
      have h1 : ContMDiffOn 𝓘(ℝ, E) I 1 (extChartAt I a).symm U :=
        (contMDiffOn_extChartAt_symm a).mono Set.inter_subset_left
      have h2 : ContMDiffOn 𝓘(ℝ, E) I 1 (fun u ↦ g ((extChartAt I a).symm u)) U :=
        hg.comp_contMDiffOn h1
      have h3 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1
          (fun u ↦ extChartAt I b (g ((extChartAt I a).symm u))) U :=
        (contMDiffOn_extChartAt (I := I) (x := b)).comp h2 fun u hu ↦ hu.2
      exact contMDiffOn_iff_contDiffOn.mp h3
    exact exists_uniform_fderiv_radius_local hU_open hS_comp hS_sub_U hcd hε
  choose σ_of hσ_pos hσ_prop using hpair
  let sp : Finset (M × M) := s ×ˢ s
  have hsp_ne : sp.Nonempty := hs_ne.product hs_ne
  let σ_min : ℝ := sp.inf' hsp_ne σ_of
  refine ⟨σ_min, (Finset.lt_inf'_iff hsp_ne).mpr fun p _ ↦ hσ_pos p, fun a ha b hb c hc ↦ ?_⟩
  have hle : σ_min ≤ σ_of (a, b) := Finset.inf'_le σ_of (Finset.mem_product.mpr ⟨ha, hb⟩)
  have hspec := hσ_prop (a, b) c hc
  exact ⟨(Metric.closedBall_subset_closedBall hle).trans hspec.1,
    fun v hv ↦ hspec.2 v (hv.trans hle)⟩

omit [IsManifold I 1 M] in
private lemma exists_adapted_seminorms {f : M ≃ₜ M} {Λ : Set M} {C lam : ℝ}
    (hinvΛ : ⇑f '' Λ = Λ) (hC : 1 ≤ C) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPinv : ∀ x ∈ Λ, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (hfwd : ∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    (hbwd : ∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    {M_P : ℝ} (hM_P : 1 ≤ M_P) (hP_op : ∀ x ∈ Λ, ∀ v : TangentSpace I x, ‖P x v‖ ≤ M_P * ‖v‖) :
    ∃ (θ_ad A_ad : ℝ) (sNorm uNorm : ∀ x : M, TangentSpace I x → ℝ),
      0 < θ_ad ∧ θ_ad < 1 ∧ 0 < A_ad ∧
      (∀ x v, 0 ≤ sNorm x v) ∧ (∀ x v, 0 ≤ uNorm x v) ∧
      (∀ x v w, sNorm x (v + w) ≤ sNorm x v + sNorm x w) ∧
      (∀ x v w, uNorm x (v + w) ≤ uNorm x v + uNorm x w) ∧
      (∀ x v, ‖v‖ ≤ sNorm x v + uNorm x v) ∧
      (∀ x ∈ Λ, ∀ v, sNorm x v ≤ A_ad * ‖v‖) ∧
      (∀ x ∈ Λ, ∀ v, uNorm x v ≤ A_ad * ‖v‖) ∧
      (∀ x ∈ Λ, ∀ v, sNorm (f x) (mfderiv I I f x v) ≤ θ_ad * sNorm x v) ∧
      (∀ x ∈ Λ, ∀ v, uNorm (f.symm x) (mfderiv I I f.symm x v) ≤ θ_ad * uNorm x v) := by
  let μ : ℝ := (lam + 1) / 2
  have hlamμ : lam < μ := by dsimp [μ]; linarith
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  have hμ1 : μ < 1 := by dsimp [μ]; linarith
  have hratio0 : 0 ≤ lam / μ := div_nonneg hlam0.le hμ0.le
  have hratio1 : lam / μ < 1 := (div_lt_one hμ0).mpr hlamμ
  have htend_ratio : Tendsto (fun m : ℕ ↦ C * (lam / μ) ^ m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1)
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp htend_ratio).2 ((1 - μ) / 2) (by linarith)).exists
  let N_ad : ℕ := max 1 N₀
  have hNad_pos : 1 ≤ N_ad := le_max_left 1 N₀
  have hNad_bound : C * (lam / μ) ^ N_ad < (1 - μ) / 2 := by
    have hle : (lam / μ) ^ N_ad ≤ (lam / μ) ^ N₀ :=
      pow_le_pow_of_le_one hratio0 hratio1.le (le_max_right 1 N₀)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by linarith)) hN₀
  let θ_ad : ℝ := (1 + μ) / 2
  let S_geo : ℝ := ∑ j ∈ Finset.range N_ad, (lam / μ) ^ j
  have hSgeo_pos : 0 < S_geo := by
    have h0 : 0 ∈ Finset.range N_ad := Finset.mem_range.mpr hNad_pos
    have h1 : (1 : ℝ) ≤ S_geo := by
      simpa using Finset.single_le_sum (f := fun j ↦ (lam / μ) ^ j)
        (fun j _ ↦ pow_nonneg hratio0 j) h0
    linarith
  let A_ad : ℝ := C * S_geo * (1 + M_P)
  let sNorm : ∀ x : M, TangentSpace I x → ℝ := fun x v ↦
    ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * ‖mfderiv I I (f^[j]) x (P x v)‖
  let uNorm : ∀ x : M, TangentSpace I x → ℝ := fun x v ↦
    ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * ‖mfderiv I I (f.symm^[j]) x (v - P x v)‖
  have hsNorm_ge : ∀ x v, ‖P x v‖ ≤ sNorm x v := fun x v ↦ by
    have h0 : 0 ∈ Finset.range N_ad := Finset.mem_range.mpr hNad_pos
    have hle := Finset.single_le_sum
      (f := fun j ↦ μ⁻¹ ^ j * ‖mfderiv I I (f^[j]) x (P x v)‖)
      (fun j _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hμ0.le) j) (norm_nonneg _)) h0
    have h0eq : μ⁻¹ ^ 0 * ‖mfderiv I I (f^[0]) x (P x v)‖ = ‖P x v‖ := by
      simp only [pow_zero, one_mul, Function.iterate_zero, mfderiv_id]; rfl
    exact h0eq ▸ hle
  have huNorm_ge : ∀ x v, ‖v - P x v‖ ≤ uNorm x v := fun x v ↦ by
    have h0 : 0 ∈ Finset.range N_ad := Finset.mem_range.mpr hNad_pos
    have hle := Finset.single_le_sum
      (f := fun j ↦ μ⁻¹ ^ j * ‖mfderiv I I (f.symm^[j]) x (v - P x v)‖)
      (fun j _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hμ0.le) j) (norm_nonneg _)) h0
    have h0eq : μ⁻¹ ^ 0 * ‖mfderiv I I (f.symm^[0]) x (v - P x v)‖ = ‖v - P x v‖ := by
      simp only [pow_zero, one_mul, Function.iterate_zero, mfderiv_id]; rfl
    exact h0eq ▸ hle
  refine ⟨θ_ad, A_ad, sNorm, uNorm, by dsimp [θ_ad]; linarith, by dsimp [θ_ad]; linarith,
    by positivity,
    fun x v ↦ Finset.sum_nonneg fun j _ ↦ by positivity,
    fun x v ↦ Finset.sum_nonneg fun j _ ↦ by positivity,
    fun x v w ↦ by
      dsimp only [sNorm]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [map_add, map_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity),
    fun x v w ↦ by
      dsimp only [uNorm]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [map_add, show v + w - (P x v + P x w) = (v - P x v) + (w - P x w) by abel,
        map_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity),
    fun x v ↦ by
      have htri : ‖v‖ ≤ ‖P x v‖ + ‖v - P x v‖ := by
        have := norm_add_le (P x v) (v - P x v); rwa [add_sub_cancel] at this
      linarith [hsNorm_ge x v, huNorm_ge x v],
    fun x hx v ↦ ?_, fun x hx v ↦ ?_, fun x hx v ↦ ?_, fun x hx v ↦ ?_⟩
  · have h1 : sNorm x v ≤ C * S_geo * ‖P x v‖ := by
      dsimp only [sNorm, S_geo]
      calc ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * ‖mfderiv I I (f^[j]) x (P x v)‖
          ≤ ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * (C * lam ^ j * ‖P x v‖) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfwd x hx j v) (by positivity)
        _ = C * (∑ j ∈ Finset.range N_ad, (lam / μ) ^ j) * ‖P x v‖ := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [div_eq_mul_inv, mul_pow]; ring
    have h2 : C * S_geo * ‖P x v‖ ≤ C * S_geo * (M_P * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hP_op x hx v) (by positivity)
    have h3 : C * S_geo * M_P ≤ A_ad := by dsimp [A_ad]; nlinarith
    nlinarith [norm_nonneg v]
  · have h1 : uNorm x v ≤ C * S_geo * ‖v - P x v‖ := by
      dsimp only [uNorm, S_geo]
      calc ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * ‖mfderiv I I (f.symm^[j]) x (v - P x v)‖
          ≤ ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * (C * lam ^ j * ‖v - P x v‖) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbwd x hx j v) (by positivity)
        _ = C * (∑ j ∈ Finset.range N_ad, (lam / μ) ^ j) * ‖v - P x v‖ := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [div_eq_mul_inv, mul_pow]; ring
    have hsub : ‖v - P x v‖ ≤ (1 + M_P) * ‖v‖ := by
      have := (norm_sub_le v (P x v)).trans (add_le_add le_rfl (hP_op x hx v)); linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq
      (by dsimp [A_ad]; ring))
  · have hcomm : P (f x) (mfderiv I I f x v) = mfderiv I I f x (P x v) :=
      (DFunLike.congr_fun (hPinv x hx) v).symm
    have hshift : ∀ j : ℕ, mfderiv I I (f^[j]) (f x) (P (f x) (mfderiv I I f x v)) =
        mfderiv I I (f^[j + 1]) x (P x v) := fun j ↦ by
      rw [hcomm]; exact (DFunLike.congr_fun (mfderiv_iterate_succ_local hf j x) (P x v)).symm
    have hsum_eq : sNorm (f x) (mfderiv I I f x v) =
        μ * (∑ j ∈ Finset.range N_ad, μ⁻¹ ^ (j + 1) * ‖mfderiv I I (f^[j + 1]) x (P x v)‖) := by
      dsimp only [sNorm]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hshift j, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμ0.ne', one_mul]
      rfl
    let a : ℕ → ℝ := fun j ↦ μ⁻¹ ^ j * ‖mfderiv I I (f^[j]) x (P x v)‖
    have htele : ∑ j ∈ Finset.range N_ad, a (j + 1) =
        sNorm x v - ‖P x v‖ + a N_ad := by
      have h1 := Finset.sum_range_succ a N_ad
      have h2 := Finset.sum_range_succ' a N_ad
      have ha0 : a 0 = ‖P x v‖ := by
        simp only [a, pow_zero, one_mul, Function.iterate_zero, mfderiv_id]; rfl
      have hsx : sNorm x v = ∑ j ∈ Finset.range N_ad, a j := rfl
      linarith
    have hlast : μ * a N_ad ≤ ((1 - μ) / 2) * ‖P x v‖ := by
      have h1 : a N_ad ≤ C * (lam / μ) ^ N_ad * ‖P x v‖ := by
        calc a N_ad ≤ μ⁻¹ ^ N_ad * (C * lam ^ N_ad * ‖P x v‖) :=
              mul_le_mul_of_nonneg_left (hfwd x hx N_ad v) (by positivity)
          _ = C * (lam / μ) ^ N_ad * ‖P x v‖ := by rw [div_eq_mul_inv, mul_pow]; ring
      have hlt : μ * (C * (lam / μ) ^ N_ad) ≤ (1 - μ) / 2 := by
        have hnn : 0 ≤ C * (lam / μ) ^ N_ad := by positivity
        nlinarith [hNad_bound]
      calc μ * a N_ad ≤ (μ * (C * (lam / μ) ^ N_ad)) * ‖P x v‖ :=
            (mul_le_mul_of_nonneg_left h1 hμ0.le).trans_eq (by ring)
        _ ≤ ((1 - μ) / 2) * ‖P x v‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
    rw [hsum_eq]; change μ * (∑ j ∈ Finset.range N_ad, a (j + 1)) ≤ _; rw [htele]
    have hP_le : ‖P x v‖ ≤ sNorm x v := hsNorm_ge x v
    have hμP : 0 ≤ μ * ‖P x v‖ := mul_nonneg hμ0.le (norm_nonneg _)
    dsimp only [θ_ad]; nlinarith
  · have hcomm : mfderiv I I f.symm x v - P (f.symm x) (mfderiv I I f.symm x v) =
        mfderiv I I f.symm x (v - P x v) := by
      rw [map_sub, mfderiv_proj_comm_symm hinvΛ hf hfs hPinv hx v]
    have hshift : ∀ j : ℕ, mfderiv I I (f.symm^[j]) (f.symm x)
        (mfderiv I I f.symm x v - P (f.symm x) (mfderiv I I f.symm x v)) =
        mfderiv I I (f.symm^[j + 1]) x (v - P x v) := fun j ↦ by
      rw [hcomm]; exact (DFunLike.congr_fun (mfderiv_iterate_succ_local hfs j x) (v - P x v)).symm
    have hsum_eq : uNorm (f.symm x) (mfderiv I I f.symm x v) =
        μ * (∑ j ∈ Finset.range N_ad,
          μ⁻¹ ^ (j + 1) * ‖mfderiv I I (f.symm^[j + 1]) x (v - P x v)‖) := by
      dsimp only [uNorm]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hshift j, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμ0.ne', one_mul]
      rfl
    let a : ℕ → ℝ := fun j ↦ μ⁻¹ ^ j * ‖mfderiv I I (f.symm^[j]) x (v - P x v)‖
    have htele : ∑ j ∈ Finset.range N_ad, a (j + 1) =
        uNorm x v - ‖v - P x v‖ + a N_ad := by
      have h1 := Finset.sum_range_succ a N_ad
      have h2 := Finset.sum_range_succ' a N_ad
      have ha0 : a 0 = ‖v - P x v‖ := by
        simp only [a, pow_zero, one_mul, Function.iterate_zero, mfderiv_id]; rfl
      have hux : uNorm x v = ∑ j ∈ Finset.range N_ad, a j := rfl
      linarith
    have hlast : μ * a N_ad ≤ ((1 - μ) / 2) * ‖v - P x v‖ := by
      have h1 : a N_ad ≤ C * (lam / μ) ^ N_ad * ‖v - P x v‖ := by
        calc a N_ad ≤ μ⁻¹ ^ N_ad * (C * lam ^ N_ad * ‖v - P x v‖) :=
              mul_le_mul_of_nonneg_left (hbwd x hx N_ad v) (by positivity)
          _ = C * (lam / μ) ^ N_ad * ‖v - P x v‖ := by rw [div_eq_mul_inv, mul_pow]; ring
      have hlt : μ * (C * (lam / μ) ^ N_ad) ≤ (1 - μ) / 2 := by
        have hnn : 0 ≤ C * (lam / μ) ^ N_ad := by positivity
        nlinarith [hNad_bound]
      calc μ * a N_ad ≤ (μ * (C * (lam / μ) ^ N_ad)) * ‖v - P x v‖ :=
            (mul_le_mul_of_nonneg_left h1 hμ0.le).trans_eq (by ring)
        _ ≤ ((1 - μ) / 2) * ‖v - P x v‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
    rw [hsum_eq]; change μ * (∑ j ∈ Finset.range N_ad, a (j + 1)) ≤ _; rw [htele]
    have hQ_le : ‖v - P x v‖ ≤ uNorm x v := huNorm_ge x v
    have hμQ : 0 ≤ μ * ‖v - P x v‖ := mul_nonneg hμ0.le (norm_nonneg _)
    dsimp only [θ_ad]; nlinarith

/-- **Exponential Two-Sided Separation on a Compact Uniformly Hyperbolic Set**: on any compact
uniformly hyperbolic invariant set $\Lambda$ of a $C^1$ diffeomorphism $f$ on a boundaryless $C^1$
Riemannian manifold, there exist $c > 0$, $C_{\mathrm{sep}} > 0$, and $r \in (0, 1)$ such that
whenever $x, y \in \Lambda$ satisfy $\mathrm{dist}(f^k x, f^k y) \le c$ for all $|k| \le n$, one
has $\mathrm{dist}(x, y) \le C_{\mathrm{sep}} r^n$. -/
theorem exists_exp_twoSided_separation_of_isUniformlyHyperbolicSetWith [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {f : M ≃ₜ M} {Λ : Set M} {C lam : ℝ}
    (h : IsUniformlyHyperbolicSetWith I f Λ C lam) :
    ∃ c > 0, ∃ C_sep > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ n : ℕ,
        (∀ k : ℤ, |k| ≤ n → dist ((f ^ k) x) ((f ^ k) y) ≤ c) →
        dist x y ≤ C_sep * r ^ n := by
  classical
  rcases h with ⟨hK, hinvΛ, hC, hlam0, hlam1, hf, hfs, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩
  have hinvSymm : ⇑f.symm '' Λ = Λ := symm_image_eq_of_image_eq hinvΛ
  have hzpow_mem : ∀ x ∈ Λ, ∀ k : ℤ, (f ^ k) x ∈ Λ := by
    intro x hx k
    have hnat : ∀ (g : M ≃ₜ M), (⇑g '' Λ = Λ) → ∀ m : ℕ, (⇑g)^[m] x ∈ Λ := by
      intro g hg m; induction m with
      | zero => exact hx
      | succ m ih => rw [Function.iterate_succ_apply']; exact hg ▸ mem_image_of_mem ⇑g ih
    cases k with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate]; exact hnat f hinvΛ m
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl, ← homeomorph_symm_zpow_apply,
        homeomorph_zpow_natCast_eq_iterate]
      exact hnat f.symm hinvSymm (m + 1)
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨1, one_pos, 1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩,
      fun _ hx ↦ False.elim hx⟩
  let ch : ∀ z : M, SepChart (I := I) z := sepChartAt (I := I)
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun a : M ↦ Metric.ball a (ch a).r)
    (fun _ ↦ Metric.isOpen_ball) (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (ch z).hr⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (hs_cov hz₀); exact ⟨a, ha⟩
  let r_min : ℝ := s.inf' hs_ne fun a ↦ (ch a).r
  let K_max : ℝ := s.sup' hs_ne fun a ↦ (ch a).K
  have hr_min : 0 < r_min := (Finset.lt_inf'_iff hs_ne).mpr fun a _ ↦ (ch a).hr
  have hK_max : 1 ≤ K_max := by
    obtain ⟨a, ha⟩ := hs_ne; exact (ch a).hK.trans (Finset.le_sup' (fun b ↦ (ch b).K) ha)
  have hr_le : ∀ a ∈ s, r_min ≤ (ch a).r := fun a ha ↦ Finset.inf'_le (fun b ↦ (ch b).r) ha
  have hK_le : ∀ a ∈ s, (ch a).K ≤ K_max := fun a ha ↦ Finset.le_sup' (fun b ↦ (ch b).K) ha
  obtain ⟨M_P, hM_P1, hP_op⟩ := exists_proj_norm_bound hK hs_ne hs_cov hK_max hK_le hPcont
  obtain ⟨θ_ad, A_ad, sNorm, uNorm, hθ0, hθ1, hAad_pos, hsNorm_nn, _,
      hsNorm_tri, huNorm_tri, hnorm_le_sum, hsNorm_le_A, huNorm_le_A, hsNorm_step, huNorm_step⟩ :=
    exists_adapted_seminorms hinvΛ hC hlam0 hlam1 hf hfs hPinv hfwd hbwd hM_P1 hP_op
  let r_max : ℝ := (1 + θ_ad) / 2
  have hr_max0 : 0 < r_max := by dsimp [r_max]; linarith
  have hr_max1 : r_max < 1 := by dsimp [r_max]; linarith
  let ε_rem : ℝ := (1 - θ_ad) / (8 * A_ad * K_max ^ 2)
  have hε_rem : 0 < ε_rem := by positivity
  obtain ⟨σ₁, hσ₁_pos, hσ₁⟩ := exists_chart_pair_rem_radius hK hs_ne hf hε_rem
  obtain ⟨σ₂, hσ₂_pos, hσ₂⟩ := exists_chart_pair_rem_radius hK hs_ne hfs hε_rem
  let σ_min : ℝ := min σ₁ σ₂
  have hσ_min : 0 < σ_min := lt_min hσ₁_pos hσ₂_pos
  let c_sep : ℝ := min (r_min / 2) (σ_min / K_max)
  have hc_pos : 0 < c_sep := lt_min (by positivity) (div_pos hσ_min (by linarith))
  let C_sep : ℝ := 2 * K_max ^ 4 * A_ad * c_sep
  have hCsep_pos : 0 < C_sep := by positivity
  refine ⟨c_sep, hc_pos, C_sep, hCsep_pos, r_max, ⟨hr_max0, hr_max1⟩, fun x hx y hy N hclose ↦ ?_⟩
  have hcov_k : ∀ k : ℤ, ∃ a ∈ s, (f ^ k) x ∈ Metric.ball a (ch a).r := fun k ↦ by
    obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.mp (hs_cov (hzpow_mem x hx k)); exact ⟨a, ha, hmem⟩
  choose idx hidx_mem hidx_ball using hcov_k
  have hx_cb : ∀ k : ℤ, (f ^ k) x ∈ Metric.closedBall (idx k) (2 * (ch (idx k)).r) := fun k ↦ by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp (hidx_ball k), (ch (idx k)).hr]
  have hx_7r : ∀ k : ℤ, (f ^ k) x ∈ Metric.closedBall (idx k) (7 * (ch (idx k)).r) := fun k ↦ by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp (hidx_ball k), (ch (idx k)).hr]
  have hx_src : ∀ k : ℤ, (f ^ k) x ∈ (chartAt H (idx k)).source :=
    fun k ↦ (ch (idx k)).hsrc (hx_7r k)
  have hy_cb : ∀ k : ℤ, |k| ≤ N → (f ^ k) y ∈ Metric.closedBall (idx k) (2 * (ch (idx k)).r) :=
    fun k hk ↦ by
      rw [Metric.mem_closedBall]
      have h1 := Metric.mem_ball.mp (hidx_ball k)
      have h2 : dist ((f ^ k) y) ((f ^ k) x) ≤ c_sep := by rw [dist_comm]; exact hclose k hk
      have h3 : c_sep ≤ (ch (idx k)).r :=
        (min_le_left _ _).trans ((half_lt_self hr_min).le.trans (hr_le _ (hidx_mem k)))
      linarith [dist_triangle ((f ^ k) y) ((f ^ k) x) (idx k)]
  let v : ℤ → E := fun k ↦ extChartAt I (idx k) ((f ^ k) y) - extChartAt I (idx k) ((f ^ k) x)
  let J : ∀ k : ℤ, TangentSpace I ((f ^ k) x) ≃L[ℝ] E := fun k ↦
    (trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt ℝ ((f ^ k) x) (hx_src k)
  let ξ : ∀ k : ℤ, TangentSpace I ((f ^ k) x) := fun k ↦ (J k).symm (v k)
  let m : ℤ → ℝ := fun k ↦ max (sNorm ((f ^ k) x) (ξ k)) (uNorm ((f ^ k) x) (ξ k))
  have hJ_le : ∀ k : ℤ, ∀ w : TangentSpace I ((f ^ k) x), ‖J k w‖ ≤ K_max * ‖w‖ := fun k w ↦ by
    have hcoe := congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
      (trivializationAt E (TangentSpace I) (idx k)) (by exact hx_src k)) w
    rw [hcoe]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (((ch (idx k)).htriv _ (hx_7r k)).trans (hK_le _ (hidx_mem k)))
        (norm_nonneg w))
  have hJsymm_le : ∀ k : ℤ, ∀ w : E, ‖(J k).symm w‖ ≤ K_max * ‖w‖ := fun k w ↦ by
    have hcoe := congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ)
      (trivializationAt E (TangentSpace I) (idx k)) (by exact hx_src k)) w
    rw [hcoe]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (((ch (idx k)).hsymmL _ (hx_7r k)).trans (hK_le _ (hidx_mem k)))
        (norm_nonneg w))
  have hv_le_σ : ∀ k : ℤ, |k| ≤ N → ‖v k‖ ≤ K_max * dist ((f ^ k) x) ((f ^ k) y) := fun k hk ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact ((ch (idx k)).hlip_φ _ (hx_cb k) _ (hy_cb k hk)).trans
      (mul_le_mul_of_nonneg_right (hK_le _ (hidx_mem k)) dist_nonneg)
  have hv_le_σmin : ∀ k : ℤ, |k| ≤ N → ‖v k‖ ≤ σ_min := fun k hk ↦
    (hv_le_σ k hk).trans <| (mul_le_mul_of_nonneg_left ((hclose k hk).trans (min_le_right _ _))
      (by linarith)).trans_eq (mul_div_cancel₀ σ_min (by linarith))
  have hv_le_m : ∀ k : ℤ, ‖v k‖ ≤ 2 * K_max * m k := fun k ↦ by
    have h1 : v k = J k (ξ k) := ((J k).apply_symm_apply (v k)).symm
    have hξ_le : ‖ξ k‖ ≤ 2 * m k := by
      have := hnorm_le_sum ((f ^ k) x) (ξ k)
      linarith [le_max_left (sNorm ((f ^ k) x) (ξ k)) (uNorm ((f ^ k) x) (ξ k)),
        le_max_right (sNorm ((f ^ k) x) (ξ k)) (uNorm ((f ^ k) x) (ξ k))]
    rw [h1]
    exact (hJ_le k _).trans ((mul_le_mul_of_nonneg_left hξ_le (by linarith)).trans_eq (by ring))
  let M_bd : ℝ := K_max ^ 2 * A_ad * c_sep
  have hm_nn : ∀ k : ℤ, 0 ≤ m k := fun k ↦ (hsNorm_nn ((f ^ k) x) (ξ k)).trans (le_max_left _ _)
  have hm_bd : ∀ k : ℤ, |k| ≤ N → m k ≤ M_bd := fun k hk ↦ by
    have hξ_le : ‖ξ k‖ ≤ K_max ^ 2 * c_sep := by
      calc ‖ξ k‖ ≤ K_max * ‖v k‖ := hJsymm_le k (v k)
        _ ≤ K_max * (K_max * c_sep) :=
            mul_le_mul_of_nonneg_left ((hv_le_σ k hk).trans
              (mul_le_mul_of_nonneg_left (hclose k hk) (by linarith))) (by linarith)
        _ = K_max ^ 2 * c_sep := by ring
    exact max_le
      ((hsNorm_le_A _ (hzpow_mem x hx k) _).trans
        ((mul_le_mul_of_nonneg_left hξ_le hAad_pos.le).trans_eq (by dsimp [M_bd]; ring)))
      ((huNorm_le_A _ (hzpow_mem x hx k) _).trans
        ((mul_le_mul_of_nonneg_left hξ_le hAad_pos.le).trans_eq (by dsimp [M_bd]; ring)))
  have hstep_gen : ∀ (g : M ≃ₜ M) (hg : ContMDiff I I 1 g)
      (nrm : ∀ z : M, TangentSpace I z → ℝ)
      (hnrm_tri : ∀ z w₁ w₂, nrm z (w₁ + w₂) ≤ nrm z w₁ + nrm z w₂)
      (hnrm_le_A : ∀ z ∈ Λ, ∀ w, nrm z w ≤ A_ad * ‖w‖)
      (hnrm_step : ∀ z ∈ Λ, ∀ w, nrm (g z) (mfderiv I I g z w) ≤ θ_ad * nrm z w)
      (hσg : ∀ a ∈ s, ∀ b ∈ s,
        ∀ c ∈ (extChartAt I a '' (Λ ∩ Metric.closedBall a (2 * (ch a).r))) ∩
            ((extChartAt I a).symm ⁻¹' (g ⁻¹' Metric.closedBall b (2 * (ch b).r))),
          Metric.closedBall c σ_min ⊆
            (extChartAt I a).target ∩ ((extChartAt I a).symm ⁻¹' (g ⁻¹' (chartAt H b).source)) ∧
          ∀ w : E, ‖w‖ ≤ σ_min →
            ‖extChartAt I b (g ((extChartAt I a).symm (c + w))) -
              extChartAt I b (g ((extChartAt I a).symm c)) -
              fderiv ℝ (fun u ↦ extChartAt I b (g ((extChartAt I a).symm u))) c w‖ ≤
              ε_rem * ‖w‖)
      (k l : ℤ) (hl : |l| ≤ N) (hgn : nrm ((f ^ l) x) (ξ l) ≤ m l)
      (hgx : g ((f ^ l) x) = (f ^ k) x) (hgy : g ((f ^ l) y) = (f ^ k) y),
      nrm ((f ^ k) x) (ξ k) ≤ r_max * m l := by
    intro g hg nrm hnrm_tri hnrm_le_A hnrm_step hσg k l hl hgn hgx hgy
    have hmemS : extChartAt I (idx l) ((f ^ l) x) ∈
        (extChartAt I (idx l) '' (Λ ∩ Metric.closedBall (idx l) (2 * (ch (idx l)).r))) ∩
        ((extChartAt I (idx l)).symm ⁻¹'
          (g ⁻¹' Metric.closedBall (idx k) (2 * (ch (idx k)).r))) := by
      refine ⟨mem_image_of_mem _ ⟨hzpow_mem x hx l, hx_cb l⟩, ?_⟩
      change g ((extChartAt I (idx l)).symm (extChartAt I (idx l) ((f ^ l) x))) ∈
        Metric.closedBall (idx k) (2 * (ch (idx k)).r)
      rw [(extChartAt I (idx l)).left_inv (by rw [extChartAt_source]; exact hx_src l), hgx]
      exact hx_cb k
    have hrem := (hσg (idx l) (hidx_mem l) (idx k) (hidx_mem k) _ hmemS).2
      (v l) (hv_le_σmin l hl)
    have hy_src_l : (f ^ l) y ∈ (chartAt H (idx l)).source := (ch (idx l)).hsrc (by
      rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp (hy_cb l hl), (ch (idx l)).hr])
    have hsymm_add : (extChartAt I (idx l)).symm
        (extChartAt I (idx l) ((f ^ l) x) + v l) = (f ^ l) y := by
      dsimp only [v]; rw [add_sub_cancel]
      exact (extChartAt I (idx l)).left_inv (by rw [extChartAt_source]; exact hy_src_l)
    have hsymm_base : (extChartAt I (idx l)).symm (extChartAt I (idx l) ((f ^ l) x)) = (f ^ l) x :=
      (extChartAt I (idx l)).left_inv (by rw [extChartAt_source]; exact hx_src l)
    rw [hsymm_add, hsymm_base, hgx, hgy] at hrem
    set lin : E := fderiv ℝ (fun u ↦ extChartAt I (idx k) (g ((extChartAt I (idx l)).symm u)))
      (extChartAt I (idx l) ((f ^ l) x)) (v l)
    set err : E := v k - lin
    have herr_norm : ‖err‖ ≤ ε_rem * ‖v l‖ := by simpa [err, v, lin] using hrem
    have hlin_eq : (J k).symm lin = Eq.ndrec (mfderiv I I g ((f ^ l) x) (ξ l)) hgx := by
      have hfd := fderiv_chart_comp_eq_sep (I := I) hg (a := idx l) (b := idx k)
        (hx_src l) (by rw [hgx]; exact hx_src k) (v l)
      dsimp only [lin]; rw [hfd]
      have htriv_eq : (trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt ℝ
          (g ((f ^ l) x)) (by rw [hgx]; exact hx_src k) (mfderiv I I g ((f ^ l) x) (ξ l)) =
          J k (Eq.ndrec (mfderiv I I g ((f ^ l) x) (ξ l)) hgx) := by
        generalize hgx' : g ((f ^ l) x) = w at hgx ⊢; subst hgx; rfl
      rw [htriv_eq, ContinuousLinearEquiv.symm_apply_apply]
    have hdecomp : ξ k = (J k).symm lin + (J k).symm err := by
      change (J k).symm (v k) = _; rw [← map_add, show lin + err = v k by simp [err]]
    have hlin_le : nrm ((f ^ k) x) ((J k).symm lin) ≤ θ_ad * nrm ((f ^ l) x) (ξ l) := by
      rw [hlin_eq]
      have hstep_g := hnrm_step ((f ^ l) x) (hzpow_mem x hx l) (ξ l)
      generalize hgx' : g ((f ^ l) x) = w at hgx hstep_g ⊢; subst hgx; exact hstep_g
    have herr_le : nrm ((f ^ k) x) ((J k).symm err) ≤ ((1 - θ_ad) / 2) * m l := by
      calc nrm ((f ^ k) x) ((J k).symm err)
          ≤ A_ad * ‖(J k).symm err‖ := hnrm_le_A _ (hzpow_mem x hx k) _
        _ ≤ A_ad * (K_max * ‖err‖) := mul_le_mul_of_nonneg_left (hJsymm_le k err) hAad_pos.le
        _ ≤ A_ad * (K_max * (ε_rem * ‖v l‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left herr_norm (by linarith)) hAad_pos.le
        _ ≤ A_ad * (K_max * (ε_rem * (2 * K_max * m l))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hv_le_m l) hε_rem.le) (by linarith)) hAad_pos.le
        _ = ((1 - θ_ad) / 4) * m l := by
            dsimp only [ε_rem]
            field_simp [hAad_pos.ne', (show (0 : ℝ) < K_max by linarith).ne']; ring
        _ ≤ ((1 - θ_ad) / 2) * m l := by have hnn := hm_nn l; nlinarith
    calc nrm ((f ^ k) x) (ξ k)
        ≤ nrm ((f ^ k) x) ((J k).symm lin) + nrm ((f ^ k) x) ((J k).symm err) := by
          rw [hdecomp]; exact hnrm_tri _ _ _
      _ ≤ θ_ad * m l + ((1 - θ_ad) / 2) * m l :=
          add_le_add (hlin_le.trans (mul_le_mul_of_nonneg_left hgn hθ0.le)) herr_le
      _ = r_max * m l := by dsimp [r_max]; ring
  have hm_step : ∀ k : ℤ, |k| < N → m k ≤ r_max * max (m (k - 1)) (m (k + 1)) := by
    intro k hk
    have hk_prev : |k - 1| ≤ N := by
      have : |k - 1| ≤ |k| + 1 := by simpa [sub_eq_add_neg] using abs_add_le k (-1 : ℤ)
      omega
    have hk_next : |k + 1| ≤ N := by
      have : |k + 1| ≤ |k| + 1 := abs_add_le k (1 : ℤ)
      omega
    have hfx_prev : f ((f ^ (k - 1)) x) = (f ^ k) x := by
      have h1 := homeomorph_zpow_add_apply f (1 : ℤ) (k - 1) x
      rw [zpow_one, show (1 : ℤ) + (k - 1) = k by omega] at h1
      exact h1.symm
    have hfy_prev : f ((f ^ (k - 1)) y) = (f ^ k) y := by
      have h1 := homeomorph_zpow_add_apply f (1 : ℤ) (k - 1) y
      rw [zpow_one, show (1 : ℤ) + (k - 1) = k by omega] at h1
      exact h1.symm
    have hfx_next : f.symm ((f ^ (k + 1)) x) = (f ^ k) x := by
      have h1 := homeomorph_zpow_add_apply f (1 : ℤ) k x
      rw [zpow_one, show (1 : ℤ) + k = k + 1 by omega] at h1
      rw [h1, f.symm_apply_apply]
    have hfy_next : f.symm ((f ^ (k + 1)) y) = (f ^ k) y := by
      have h1 := homeomorph_zpow_add_apply f (1 : ℤ) k y
      rw [zpow_one, show (1 : ℤ) + k = k + 1 by omega] at h1
      rw [h1, f.symm_apply_apply]
    have hs_est : sNorm ((f ^ k) x) (ξ k) ≤ r_max * m (k - 1) :=
      hstep_gen f hf sNorm hsNorm_tri hsNorm_le_A hsNorm_step
        (fun a ha b hb c hc ↦
          let hs := hσ₁ a ha b hb c hc
          ⟨(Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hs.1,
            fun w hw ↦ hs.2 w (hw.trans (min_le_left _ _))⟩)
        k (k - 1) hk_prev (le_max_left _ _) hfx_prev hfy_prev
    have hu_est : uNorm ((f ^ k) x) (ξ k) ≤ r_max * m (k + 1) :=
      hstep_gen f.symm hfs uNorm huNorm_tri huNorm_le_A huNorm_step
        (fun a ha b hb c hc ↦
          let hs := hσ₂ a ha b hb c hc
          ⟨(Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hs.1,
            fun w hw ↦ hs.2 w (hw.trans (min_le_right _ _))⟩)
        k (k + 1) hk_next (le_max_right _ _) hfx_next hfy_next
    exact max_le (hs_est.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hr_max0.le))
      (hu_est.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hr_max0.le))
  have hm0 : m 0 ≤ r_max ^ N * M_bd :=
    discrete_max_principle hr_max0.le hm_bd hm_step N le_rfl 0 (by simp)
  have hx0_cb : x ∈ Metric.closedBall (idx 0) (2 * (ch (idx 0)).r) := by simpa using hx_cb 0
  have hy0_cb : y ∈ Metric.closedBall (idx 0) (2 * (ch (idx 0)).r) := by
    simpa using hy_cb 0 (by simp)
  have hx0_src : x ∈ (chartAt H (idx 0)).source := by simpa using hx_src 0
  have hy0_src : y ∈ (chartAt H (idx 0)).source := (ch (idx 0)).hsrc (by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hy0_cb, (ch (idx 0)).hr])
  have hx0_map : extChartAt I (idx 0) x ∈
      Metric.closedBall (extChartAt I (idx 0) (idx 0)) (3 * (ch (idx 0)).ρ) := by
    rw [Metric.mem_closedBall]
    linarith [Metric.mem_ball.mp ((ch (idx 0)).hmap_φ x hx0_cb), (ch (idx 0)).hρ]
  have hy0_map : extChartAt I (idx 0) y ∈
      Metric.closedBall (extChartAt I (idx 0) (idx 0)) (3 * (ch (idx 0)).ρ) := by
    rw [Metric.mem_closedBall]
    linarith [Metric.mem_ball.mp ((ch (idx 0)).hmap_φ y hy0_cb), (ch (idx 0)).hρ]
  have hdist_xy : dist x y ≤ K_max * ‖v 0‖ := by
    have h1 := (ch (idx 0)).hlip_symm _ hx0_map _ hy0_map
    rw [(extChartAt I (idx 0)).left_inv (by rw [extChartAt_source]; exact hx0_src),
      (extChartAt I (idx 0)).left_inv (by rw [extChartAt_source]; exact hy0_src),
      dist_comm (extChartAt I (idx 0) x), dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hK_le _ (hidx_mem 0)) (norm_nonneg _))
  calc dist x y ≤ K_max * ‖v 0‖ := hdist_xy
    _ ≤ K_max * (2 * K_max * m 0) := mul_le_mul_of_nonneg_left (hv_le_m 0) (by linarith)
    _ ≤ K_max * (2 * K_max * (r_max ^ N * M_bd)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm0 (by positivity)) (by linarith)
    _ = C_sep * r_max ^ N := by dsimp [C_sep, M_bd]; ring

/-- Existential version of `exists_exp_twoSided_separation_of_isUniformlyHyperbolicSetWith`. -/
theorem exists_exp_twoSided_separation_of_isUniformlyHyperbolicSet [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {f : M ≃ₜ M} {Λ : Set M} (h : IsUniformlyHyperbolicSet I f Λ) :
    ∃ c > 0, ∃ C_sep > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ n : ℕ,
        (∀ k : ℤ, |k| ≤ n → dist ((f ^ k) x) ((f ^ k) y) ≤ c) →
        dist x y ≤ C_sep * r ^ n := by
  rcases h with ⟨C, lam, hC⟩
  exact exists_exp_twoSided_separation_of_isUniformlyHyperbolicSetWith hC

/-- Restriction of a homeomorphism `f : X ≃ₜ X` to a fully `f`-invariant subset `Λ`
(`f '' Λ = Λ`). -/
noncomputable def restrictHomeomorph {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {Λ : Set X} (hinv : ⇑f '' Λ = Λ) : Λ ≃ₜ Λ where
  toFun x := ⟨f x.val, by
    have h1 : f x.val ∈ ⇑f '' Λ := mem_image_of_mem (⇑f) x.property
    exact Set.ext_iff.mp hinv (f x.val) |>.mp h1⟩
  invFun x := ⟨f.symm x.val, by
    have hx : x.val ∈ ⇑f '' Λ := hinv.symm ▸ x.property
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [← hyx, f.symm_apply_apply]⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv x := Subtype.ext (f.apply_symm_apply x.val)
  continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtypeVal).subtype_mk _

@[simp]
lemma restrictHomeomorph_coe_apply {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {Λ : Set X} (hinv : ⇑f '' Λ = Λ) (x : Λ) :
    ((restrictHomeomorph f hinv x : Λ) : X) = f x.val := rfl

@[simp]
lemma restrictHomeomorph_symm_coe_apply {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {Λ : Set X} (hinv : ⇑f '' Λ = Λ) (x : Λ) :
    (((restrictHomeomorph f hinv).symm x : Λ) : X) = f.symm x.val := rfl

lemma restrictHomeomorph_zpow_coe_apply {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {Λ : Set X} (hinv : ⇑f '' Λ = Λ) (k : ℤ) (x : Λ) :
    (((restrictHomeomorph f hinv ^ k) x : Λ) : X) = (f ^ k) x.val := by
  have hnat : ∀ (g : X ≃ₜ X) (hg : ⇑g '' Λ = Λ) (n : ℕ) (y : Λ),
      ((restrictHomeomorph g hg ^ (n : ℤ)) y : X) = (g ^ (n : ℤ)) y.val := by
    intro g hg n y
    rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (⇑g) ih
  cases k with
  | ofNat n => exact hnat f hinv n x
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by rfl, ← homeomorph_symm_zpow_apply,
      ← homeomorph_symm_zpow_apply]
    have hsymm : (restrictHomeomorph f hinv).symm =
        restrictHomeomorph f.symm (symm_image_eq_of_image_eq hinv) := by
      ext y; rfl
    rw [hsymm]
    exact hnat f.symm (symm_image_eq_of_image_eq hinv) (n + 1) x

/-- Every compact uniformly hyperbolic invariant set `Λ` is two-sided expansive under the
restricted homeomorphism `restrictHomeomorph f hinv`. -/
theorem IsUniformlyHyperbolicSet.isTwoSidedExpansive_restrict [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {f : M ≃ₜ M} {Λ : Set M} (h : IsUniformlyHyperbolicSet I f Λ)
    (hinv : ⇑f '' Λ = Λ) :
    IsTwoSidedExpansive (restrictHomeomorph f hinv) := by
  obtain ⟨c, hc, C_sep, _, r, ⟨hr0, hr1⟩, hsep⟩ :=
    exists_exp_twoSided_separation_of_isUniformlyHyperbolicSet h
  refine ⟨c, hc, fun x y hxy ↦ Subtype.ext <| eq_of_dist_eq_zero <| le_antisymm ?_ dist_nonneg⟩
  have hbound : ∀ n : ℕ, dist x.val y.val ≤ C_sep * r ^ n := fun n ↦
    hsep x.val x.property y.val y.property n fun k _ ↦ by
      have hk := hxy k
      rw [Subtype.dist_eq, restrictHomeomorph_zpow_coe_apply,
        restrictHomeomorph_zpow_coe_apply] at hk
      exact hk
  have htend : Tendsto (fun n : ℕ ↦ C_sep * r ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

end ChartPrep

end ExponentialSeparation

end Dynamics
