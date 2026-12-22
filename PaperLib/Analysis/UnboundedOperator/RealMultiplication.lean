/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Unbounded Real Multiplication Operators on `L²`

Theory of maximal unbounded real-valued multiplication operators `mulRealLp μ f` on `Lp ℂ 2 μ`,
including dense domain, formal symmetry, self-adjointness for arbitrary measures, resolvent
characterization and explicit pointwise resolvent formula, identification of the spectrum with
the closed essential range for `SigmaFinite` measures, absence of eigenvalues when level sets
are null, the canonical spectral projection-valued measure `mulRealLpPVM`, functional-calculus
and quadratic-form compatibility, pure absolute continuity, spectral cyclicity (multiplicity one),
unitary conjugation transfer of Lebesgue spectral subspaces and cyclicity, and concrete
non-vacuity witnesses.

## Main declarations

* `TauCeti.ProjValMeasure.IsCyclicVector`,
  `TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff`,
  `TauCeti.ProjValMeasure.isPurelyAtomicOn_unitaryConj_iff`,
  `TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff`,
  `TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff`,
  `TauCeti.ProjValMeasure.unitaryConj_proj_eq_zero_iff`,
  `TauCeti.ProjValMeasure.isCyclicVector_unitaryConj_iff`: spectral cyclicity and unitary
  transfer of projection-valued measures.
* `MeasureTheory.mulRealLpDomain`, `MeasureTheory.mulRealLp`,
  `MeasureTheory.dense_mulRealLp_domain`, `MeasureTheory.isFormalAdjoint_mulRealLp`,
  `MeasureTheory.isSelfAdjoint_mulRealLp`: maximal real multiplication operator and its
  self-adjointness on `Lp ℂ 2 μ` for arbitrary measures.
* `MeasureTheory.essentialRange`, `MeasureTheory.isClosed_essentialRange`,
  `MeasureTheory.mem_resolventSet_mulRealLp_of_ae_lower_bound`,
  `MeasureTheory.resolvent_mulRealLp_apply_ae_of_ae_lower_bound`,
  `MeasureTheory.mem_resolventSet_mulRealLp_iff`, `MeasureTheory.resolvent_mulRealLp_apply_ae`,
  `MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange`,
  `MeasureTheory.essentialRange_eq_closure_image_of_continuousOn`,
  `MeasureTheory.essentialRange_withDensity_restrict_volume_eq_closure_image`,
  `MeasureTheory.essentialRange_restrict_volume_eq_closure_image`,
  `MeasureTheory.mulRealLp_apply_eq_smul_iff`,
  `MeasureTheory.no_eigenvalue_of_measure_preimage_eq_zero`: closed essential range, resolvent,
  spectrum, and eigenvalues.
* `MeasureTheory.mulRealLpPVM`, `MeasureTheory.mulRealLpPVM_proj_apply_ae`,
  `MeasureTheory.mulRealLpPVM_diag`, `MeasureTheory.coeFn_mulRealLpPVM_integral`,
  `MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM`,
  `MeasureTheory.inner_mulRealLp_eq_integral_diag`,
  `MeasureTheory.norm_sq_mulRealLp_eq_integral_diag`,
  `MeasureTheory.isPurelyAbsolutelyContinuousOn_mulRealLpPVM`,
  `MeasureTheory.absolutelyContinuousSubspace_mulRealLpPVM_eq_top`,
  `MeasureTheory.purePointSubspace_mulRealLpPVM_eq_bot`,
  `MeasureTheory.mulRealLpPVM_proj_singleton_eq_zero`,
  `MeasureTheory.isCyclicVector_mulRealLpPVM_of_leftInverse`,
  `MeasureTheory.isCyclicVector_mulRealLpPVM_const_one`,
  `MeasureTheory.map_restrict_volume_absolutelyContinuous_of_leftInverse`: spectral PVM,
  resolvent and quadratic-form compatibility, pure absolute continuity, and cyclicity.
* `MeasureTheory.nontrivial_lp_two_volume_Ioi_zero`,
  `MeasureTheory.exists_unbounded_mulRealLp_witness`: concrete non-vacuity witness for
  multiplication by `-x ^ 2` on `L²((0, ∞))`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VIII.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapters 4–5.
* Hongrui Yuan, *The Casimir on the $K$-fixed tensor square of the minimal representation of
  $G_{2(2)}$*, arXiv:2610.24656 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal LinearPMap

/-! ### Cyclicity and unitary conjugation transfer of projection-valued measures -/

namespace TauCeti.ProjValMeasure

section CyclicAndUnitary

variable {X H H' : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- A vector `v : H` is *cyclic* for a projection-valued measure `P` if the spectral projections
`{P(B) v | B measurable}` span a dense subspace of `H`. -/
def IsCyclicVector (P : ProjValMeasure X H) (v : H) : Prop :=
  (Submodule.span ℂ
    {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB v}).topologicalClosure = ⊤

/-- Definitional expansion of `IsCyclicVector`. -/
theorem isCyclicVector_def (P : ProjValMeasure X H) (v : H) :
    P.IsCyclicVector v =
      ((Submodule.span ℂ
        {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB v}).topologicalClosure =
        ⊤) := (rfl)

@[simp, grind =] theorem isCyclicVector_iff (P : ProjValMeasure X H) (v : H) :
    P.IsCyclicVector v ↔
      (Submodule.span ℂ
        {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB v}).topologicalClosure =
        ⊤ := (Iff.rfl)

/-- Single-vector cyclicity coincides with cyclic-set cyclicity for the singleton `{v}`. -/
theorem isCyclicVector_iff_singleton (P : ProjValMeasure X H) (v : H) :
    P.IsCyclicVector v ↔
      (Submodule.span ℂ
        {w : H | ∃ (B : Set X) (hB : MeasurableSet B) (u : H),
          u ∈ ({v} : Set H) ∧ w = P.proj B hB u}).topologicalClosure = ⊤ := by
  have hset : {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB v} =
      {w : H | ∃ (B : Set X) (hB : MeasurableSet B) (u : H),
        u ∈ ({v} : Set H) ∧ w = P.proj B hB u} := by ext w; simp
  rw [isCyclicVector_iff, hset]

/-- Vanishing of a spectral projection is invariant under unitary conjugation. -/
theorem unitaryConj_proj_eq_zero_iff (P : ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H') {B : Set X}
    (hB : MeasurableSet B) :
    (P.unitaryConj U).proj B hB = 0 ↔ P.proj B hB = 0 := by
  rw [unitaryConj_proj]
  exact ⟨fun h ↦ U.conjStarAlgEquiv.injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Spectral cyclicity of a vector transfers across unitary conjugation. -/
theorem isCyclicVector_unitaryConj_iff (P : ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H') (w : H') :
    (P.unitaryConj U).IsCyclicVector w ↔ P.IsCyclicVector (U.symm w) := by
  let S₁ : Set H := {u : H | ∃ (B : Set X) (hB : MeasurableSet B), u = P.proj B hB (U.symm w)}
  let S₂ : Set H' :=
    {u : H' | ∃ (B : Set X) (hB : MeasurableSet B), u = (P.unitaryConj U).proj B hB w}
  have hS : S₂ = U '' S₁ := by
    ext y; constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨P.proj B hB (U.symm w), ⟨B, hB, rfl⟩, by simp [unitaryConj_proj]⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨B, hB, by simp [unitaryConj_proj]⟩
  have hmap : (Submodule.span ℂ S₁).map U.toLinearEquiv.toLinearMap = Submodule.span ℂ S₂ := by
    rw [hS, Submodule.map_span]; rfl
  have hcl : ((Submodule.span ℂ S₁).topologicalClosure).map U.toLinearEquiv.toLinearMap =
      (Submodule.span ℂ S₂).topologicalClosure := by
    apply SetLike.coe_injective
    change U.toHomeomorph '' closure (Submodule.span ℂ S₁ : Set H) =
      closure (Submodule.span ℂ S₂ : Set H')
    rw [U.toHomeomorph.image_closure, ← hmap]; rfl
  rw [isCyclicVector_iff, isCyclicVector_iff]
  change (Submodule.span ℂ S₂).topologicalClosure = ⊤ ↔
    (Submodule.span ℂ S₁).topologicalClosure = ⊤
  rw [← hcl]
  refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun h ↦ by rw [h, Submodule.map_top,
    LinearEquiv.range]⟩
  have hx : U x ∈ ((Submodule.span ℂ S₁).topologicalClosure).map U.toLinearEquiv.toLinearMap := by
    rw [h]; trivial
  rcases hx with ⟨y, hy, hyx⟩
  exact (U.injective hyx) ▸ hy

/-- Unitary conjugation carries a cyclic vector `v` of `P` to the cyclic vector `U v`. -/
theorem IsCyclicVector.unitaryConj {P : ProjValMeasure X H} {v : H} (hv : P.IsCyclicVector v)
    (U : H ≃ₗᵢ[ℂ] H') : (P.unitaryConj U).IsCyclicVector (U v) := by
  rwa [isCyclicVector_unitaryConj_iff, U.symm_apply_apply]

end CyclicAndUnitary

section RealUnitary

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Pure absolute continuity on `V` is invariant under unitary conjugation. -/
theorem isPurelyAbsolutelyContinuousOn_unitaryConj_iff (P : ProjValMeasure ℝ H)
    (U : H ≃ₗᵢ[ℂ] H') (V : Set ℝ) :
    (P.unitaryConj U).IsPurelyAbsolutelyContinuousOn V ↔ P.IsPurelyAbsolutelyContinuousOn V := by
  simp only [isPurelyAbsolutelyContinuousOn_iff, unitaryConj_diag]
  exact ⟨fun h ψ ↦ by simpa using h (U ψ), fun h ξ ↦ h (U.symm ξ)⟩

/-- Pure atomicity on `V` is invariant under unitary conjugation. -/
theorem isPurelyAtomicOn_unitaryConj_iff (P : ProjValMeasure ℝ H)
    (U : H ≃ₗᵢ[ℂ] H') (V : Set ℝ) :
    (P.unitaryConj U).IsPurelyAtomicOn V ↔ P.IsPurelyAtomicOn V := by
  simp only [isPurelyAtomicOn_iff, unitaryConj_diag]
  exact ⟨fun h ψ ↦ by simpa using h (U ψ), fun h ξ ↦ h (U.symm ξ)⟩

/-- Fullness of the absolutely continuous subspace is invariant under unitary conjugation. -/
theorem absolutelyContinuousSubspace_unitaryConj_eq_top_iff (P : ProjValMeasure ℝ H)
    (U : H ≃ₗᵢ[ℂ] H') :
    (P.unitaryConj U).absolutelyContinuousSubspace = ⊤ ↔ P.absolutelyContinuousSubspace = ⊤ := by
  simp only [Submodule.eq_top_iff', mem_absolutelyContinuousSubspace_iff, unitaryConj_diag]
  exact ⟨fun h ψ ↦ by simpa using h (U ψ), fun h ξ ↦ h (U.symm ξ)⟩

/-- Triviality of the pure-point subspace is invariant under unitary conjugation. -/
theorem purePointSubspace_unitaryConj_eq_bot_iff (P : ProjValMeasure ℝ H) (U : H ≃ₗᵢ[ℂ] H') :
    (P.unitaryConj U).purePointSubspace = ⊥ ↔ P.purePointSubspace = ⊥ := by
  simp only [Submodule.eq_bot_iff, mem_purePointSubspace_iff, unitaryConj_diag]
  refine ⟨fun h ψ hψ ↦ U.injective (by simpa using h (U ψ) (by simpa using hψ)),
    fun h ξ hξ ↦ U.symm.injective (by simpa using h (U.symm ξ) hξ)⟩

end RealUnitary

end TauCeti.ProjValMeasure

/-! ### Maximal real multiplication operator on `Lp ℂ 2 μ` -/

namespace MeasureTheory

section Helpers

variable {X : Type*} [MeasurableSpace X]

private lemma memLp_mulBound {μ : Measure X} {m : X → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable m μ) (hbd : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) (g : Lp ℂ 2 μ) :
    MemLp (fun x ↦ m x * g x) 2 μ :=
  ((Lp.memLp g).norm.const_mul C).mono' (hm.mul (Lp.aestronglyMeasurable g)) (by
    filter_upwards [hbd] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private lemma eLpNorm_mulBound_le {μ : Measure X} {m : X → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable m μ) (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) (g : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ m x * g x) 2 μ ≤ ENNReal.ofReal C * eLpNorm (g : X → ℂ) 2 μ := by
  calc eLpNorm (fun x ↦ m x * g x) 2 μ
      ≤ eLpNorm (fun x ↦ (C : ℂ) * g x) 2 μ := by
        refine eLpNorm_mono_ae (hm.mul (Lp.aestronglyMeasurable g)) ?_
        filter_upwards [hbd] with x hx
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = ENNReal.ofReal C * eLpNorm (g : X → ℂ) 2 μ := by
        have hsm : (fun x ↦ (C : ℂ) * g x) = (C : ℂ) • (g : X → ℂ) := rfl
        rw [hsm, eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
          Real.nnNorm_of_nonneg hC, ENNReal.ofReal_eq_coe_nnreal hC]

private def mulBoundCLM {μ : Measure X} {m : X → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable m μ) (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mulBound hm hbd g).toLp (fun x ↦ m x * g x)
      map_add' := fun g₁ g₂ ↦ Lp.ext (by
        filter_upwards [(memLp_mulBound hm hbd (g₁ + g₂)).coeFn_toLp, Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add ((memLp_mulBound hm hbd g₁).toLp _) ((memLp_mulBound hm hbd g₂).toLp _),
          (memLp_mulBound hm hbd g₁).coeFn_toLp, (memLp_mulBound hm hbd g₂).coeFn_toLp]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5])
      map_smul' := fun c g ↦ Lp.ext (by
        filter_upwards [(memLp_mulBound hm hbd (c • g)).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((memLp_mulBound hm hbd g).toLp _),
          (memLp_mulBound hm hbd g).coeFn_toLp] with x h1 h2 h3 h4
        simp only [RingHom.id_apply] at h3 ⊢
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]; ring) }
    C fun g ↦ by
      change ‖(memLp_mulBound hm hbd g).toLp (fun x ↦ m x * g x)‖ ≤ C * ‖g‖
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g))
        (eLpNorm_mulBound_le hm hC hbd g)

private lemma coeFn_mulBoundCLM {μ : Measure X} {m : X → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable m μ) (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) (g : Lp ℂ 2 μ) :
    ⇑(mulBoundCLM hm hC hbd g) =ᵐ[μ] fun x ↦ m x * g x :=
  (memLp_mulBound hm hbd g).coeFn_toLp

private lemma norm_mulBoundCLM_le {μ : Measure X} {m : X → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable m μ) (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) :
    ‖mulBoundCLM hm hC hbd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private lemma norm_sq_eq_integral_norm_sq_lp {μ : Measure X} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : X → ℂ) x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ x, ⟪(u : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ := L2.inner_def u u
    _ = ∫ x, ((‖(u : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        congr 1; ext x; simp [inner_self_eq_norm_sq_to_K]

end Helpers

section MulRealLp

variable {X : Type*} [MeasurableSpace X]

/-- Maximal domain of the real multiplication operator `g ↦ f · g` on `Lp ℂ 2 μ`. -/
def mulRealLpDomain (μ : Measure X) (f : X → ℝ) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g : Lp ℂ 2 μ | MemLp (fun x ↦ (f x : ℂ) * g x) 2 μ}
  zero_mem' := (MemLp.zero (p := 2) (μ := μ)).ae_eq (by
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx, Pi.zero_apply, mul_zero])
  add_mem' {g₁ g₂} h₁ h₂ := (h₁.add h₂).ae_eq (by
    filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
    simp only [Pi.add_apply, hx, mul_add])
  smul_mem' c {g} hg := (hg.const_smul c).ae_eq (by
    filter_upwards [Lp.coeFn_smul c g] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx]; ring)

theorem mulRealLpDomain_def (μ : Measure X) (f : X → ℝ) :
    (mulRealLpDomain μ f : Set (Lp ℂ 2 μ)) =
      {g : Lp ℂ 2 μ | MemLp (fun x ↦ (f x : ℂ) * g x) 2 μ} := (rfl)

@[simp, grind =] theorem mem_mulRealLpDomain_iff (μ : Measure X) (f : X → ℝ) (g : Lp ℂ 2 μ) :
    g ∈ mulRealLpDomain μ f ↔ MemLp (fun x ↦ (f x : ℂ) * g x) 2 μ := (Iff.rfl)

/-- Maximal unbounded real multiplication operator `g ↦ f · g` on `Lp ℂ 2 μ`. -/
def mulRealLp (μ : Measure X) (f : X → ℝ) : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ where
  domain := mulRealLpDomain μ f
  toFun :=
    { toFun := fun g ↦ g.property.toLp (fun x ↦ (f x : ℂ) * (g : Lp ℂ 2 μ) x)
      map_add' := fun g₁ g₂ ↦ Lp.ext (by
        filter_upwards [(g₁ + g₂).property.coeFn_toLp, Lp.coeFn_add (g₁ : Lp ℂ 2 μ) (g₂ : Lp ℂ 2 μ),
          Lp.coeFn_add (g₁.property.toLp _)
              (g₂.property.toLp _), g₁.property.coeFn_toLp, g₂.property.coeFn_toLp]
          with x h1 h2 h3 h4 h5
        rw [h1, h3, Pi.add_apply, h4, h5, Submodule.coe_add, h2, Pi.add_apply, mul_add])
      map_smul' := fun c g ↦ Lp.ext (by
        filter_upwards [(c • g).property.coeFn_toLp, Lp.coeFn_smul c (g : Lp ℂ 2 μ),
          Lp.coeFn_smul c (g.property.toLp _), g.property.coeFn_toLp] with x h1 h2 h3 h4
        simp only [RingHom.id_apply] at h3 ⊢
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h4, Submodule.coe_smul, h2, Pi.smul_apply,
          smul_eq_mul]; ring) }

/-- The domain of `mulRealLp μ f` is definitionally `mulRealLpDomain μ f`. -/
theorem mulRealLp_domain_eq (μ : Measure X) (f : X → ℝ) :
    (mulRealLp μ f).domain = mulRealLpDomain μ f := (rfl)

@[simp] theorem mem_mulRealLp_domain_iff (μ : Measure X) (f : X → ℝ) (g : Lp ℂ 2 μ) :
    g ∈ (mulRealLp μ f).domain ↔ MemLp (fun x ↦ (f x : ℂ) * g x) 2 μ := (Iff.rfl)

/-- Almost-everywhere evaluation formula for `mulRealLp μ f`. -/
theorem coeFn_mulRealLp_apply (μ : Measure X) (f : X → ℝ) (g : (mulRealLp μ f).domain) :
    ⇑(mulRealLp μ f g) =ᵐ[μ] fun x ↦ (f x : ℂ) * (g : Lp ℂ 2 μ) x :=
  g.property.coeFn_toLp

private def cutoffSet {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ) (N : ℕ) : Set X :=
  {x | |hf.mk f x| ≤ (N : ℝ)}

private lemma measurableSet_cutoffSet {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ)
    (N : ℕ) : MeasurableSet (cutoffSet hf N) :=
  measurableSet_le (continuous_abs.measurable.comp hf.measurable_mk) measurable_const

private lemma memLp_cutoffLp {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ) (N : ℕ)
    (g : Lp ℂ 2 μ) : MemLp ((cutoffSet hf N).indicator g) 2 μ :=
  (Lp.memLp g).indicator (measurableSet_cutoffSet hf N).nullMeasurableSet

private def cutoffLp {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ) (N : ℕ)
    (g : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_cutoffLp hf N g).toLp ((cutoffSet hf N).indicator g)

private lemma coeFn_cutoffLp {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ) (N : ℕ)
    (g : Lp ℂ 2 μ) : ⇑(cutoffLp hf N g) =ᵐ[μ] (cutoffSet hf N).indicator g :=
  (memLp_cutoffLp hf N g).coeFn_toLp

private lemma memLp_mul_indicator_cutoff {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ)
    (N : ℕ) (g : Lp ℂ 2 μ) :
    MemLp (fun x ↦ (f x : ℂ) * (cutoffSet hf N).indicator g x) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (f x : ℂ) * (cutoffSet hf N).indicator g x) μ :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hf).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable g).indicator (measurableSet_cutoffSet hf N))
  refine ((Lp.memLp g).norm.const_mul (N : ℝ)).mono' hmeas ?_
  filter_upwards [hf.ae_eq_mk] with x hfx
  by_cases hx : x ∈ cutoffSet hf N
  · rw [indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, hfx]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  · rw [indicator_of_notMem hx, mul_zero, norm_zero]; positivity

private lemma cutoffLp_mem_domain {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ) (N : ℕ)
    (g : Lp ℂ 2 μ) : cutoffLp hf N g ∈ (mulRealLp μ f).domain := by
  rw [mem_mulRealLp_domain_iff]
  refine (memLp_mul_indicator_cutoff hf N g).ae_eq ?_
  filter_upwards [coeFn_cutoffLp hf N g] with x hx; rw [hx]

/-- For an `AEMeasurable` real function `f`, `mulRealLp μ f` is densely defined on `Lp ℂ 2 μ`. -/
theorem dense_mulRealLp_domain (μ : Measure X) (f : X → ℝ) (hf : AEMeasurable f μ) :
    Dense ((mulRealLp μ f).domain : Set (Lp ℂ 2 μ)) := by
  rw [Metric.dense_iff]
  intro g r hr
  have hsq : Integrable (fun x ↦ ‖(g : X → ℂ) x‖ ^ 2) μ := (Lp.memLp g).norm.integrable_sq
  have htend : Tendsto (fun N : ℕ ↦ ‖cutoffLp hf N g - g‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ‖cutoffLp hf N g - g‖ ^ 2) =
        fun N : ℕ ↦ ∫ x, (cutoffSet hf N)ᶜ.indicator (fun y ↦ ‖(g : X → ℂ) y‖ ^ 2) x ∂μ := by
      ext N
      rw [norm_sq_eq_integral_norm_sq_lp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (cutoffLp hf N g) g, coeFn_cutoffLp hf N g] with x hsub hcut
      rw [hsub, Pi.sub_apply, hcut]
      by_cases hx : x ∈ cutoffSet hf N <;> simp [hx]
    rw [heq]
    have h0 : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(g : X → ℂ) x‖ ^ 2)
      (fun N ↦ hsq.aestronglyMeasurable.indicator (measurableSet_cutoffSet hf N).compl)
      hsq (fun N ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ cutoffSet hf N <;> simp [hx]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|hf.mk f x|⌉₊] with N hN
      have hx : x ∈ cutoffSet hf N := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
      simp [hx]
  have hnorm : Tendsto (fun N : ℕ ↦ ‖cutoffLp hf N g - g‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp htend
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm r hr
  refine ⟨cutoffLp hf N g, ?_, cutoffLp_mem_domain hf N g⟩
  rw [Metric.mem_ball, dist_eq_norm]
  simpa using hN N le_rfl

/-- `mulRealLp μ f` is formally symmetric (formally self-adjoint) on its maximal domain. -/
theorem isFormalAdjoint_mulRealLp (μ : Measure X) (f : X → ℝ) :
    (mulRealLp μ f).IsFormalAdjoint (mulRealLp μ f) := fun g h ↦ by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulRealLp_apply μ f g, coeFn_mulRealLp_apply μ f h] with x hg hh
  rw [hg, hh, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-- **Self-adjointness of maximal real multiplication operators**: for any measure `μ` and any
`AEMeasurable` real function `f`, `mulRealLp μ f` is self-adjoint on `Lp ℂ 2 μ`. -/
theorem isSelfAdjoint_mulRealLp (μ : Measure X) (f : X → ℝ) (hf : AEMeasurable f μ) :
    IsSelfAdjoint (mulRealLp μ f) := by
  have hdense := dense_mulRealLp_domain μ f hf
  have hle : mulRealLp μ f ≤ (mulRealLp μ f)† :=
    (isFormalAdjoint_mulRealLp μ f).le_adjoint hdense
  have hdom : ((mulRealLp μ f)†).domain ≤ (mulRealLp μ f).domain := by
    intro h hh
    set k : Lp ℂ 2 μ := (mulRealLp μ f)† ⟨h, hh⟩
    have hae_all : ∀ N : ℕ,
        (cutoffSet hf N).indicator (k : X → ℂ) =ᵐ[μ]
          (cutoffSet hf N).indicator (fun x ↦ (f x : ℂ) * (h : X → ℂ) x) := by
      intro N
      let kN : Lp ℂ 2 μ := cutoffLp hf N k
      have hfh_mem := memLp_mul_indicator_cutoff hf N h
      let fhN : Lp ℂ 2 μ := hfh_mem.toLp (fun x ↦ (f x : ℂ) * (cutoffSet hf N).indicator h x)
      have heq_lp : kN = fhN := by
        refine ext_inner_right ℂ fun g ↦ ?_
        have h1 : ⟪kN, g⟫_ℂ = ⟪k, cutoffLp hf N g⟫_ℂ := by
          rw [L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_cutoffLp hf N k, coeFn_cutoffLp hf N g] with x hkx hgx
          rw [hkx, hgx]
          by_cases hx : x ∈ cutoffSet hf N <;> simp [hx]
        have h2 : ⟪k, cutoffLp hf N g⟫_ℂ =
            ⟪h, mulRealLp μ f ⟨cutoffLp hf N g, cutoffLp_mem_domain hf N g⟩⟫_ℂ :=
          LinearPMap.adjoint_isFormalAdjoint hdense ⟨h, hh⟩
            ⟨cutoffLp hf N g, cutoffLp_mem_domain hf N g⟩
        have h3 : ⟪h, mulRealLp μ f ⟨cutoffLp hf N g, cutoffLp_mem_domain hf N g⟩⟫_ℂ =
            ⟪fhN, g⟫_ℂ := by
          rw [L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_mulRealLp_apply μ f ⟨cutoffLp hf N g, cutoffLp_mem_domain hf N g⟩,
            coeFn_cutoffLp hf N g, hfh_mem.coeFn_toLp] with x hmul hcut hfh
          rw [hmul, hcut, hfh]
          by_cases hx : x ∈ cutoffSet hf N
          · rw [indicator_of_mem hx, indicator_of_mem hx, RCLike.inner_apply, RCLike.inner_apply,
              map_mul, Complex.conj_ofReal]; ring
          · simp [hx]
        rw [h1, h2, h3]
      filter_upwards [coeFn_cutoffLp hf N k, hfh_mem.coeFn_toLp, Lp.ext_iff.mp heq_lp]
        with x hkx hfh hkf
      rw [← hkx, hkf, hfh]
      by_cases hx : x ∈ cutoffSet hf N <;> simp [hx]
    have hk_eq : (k : X → ℂ) =ᵐ[μ] fun x ↦ (f x : ℂ) * (h : X → ℂ) x := by
      filter_upwards [ae_all_iff.mpr hae_all] with x hx
      let N : ℕ := ⌈|hf.mk f x|⌉₊
      have hxN : x ∈ cutoffSet hf N := Nat.le_ceil |hf.mk f x|
      simpa [indicator_of_mem hxN] using hx N
    exact (Lp.memLp k).ae_eq hk_eq
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

end MulRealLp

/-! ### Essential range, resolvent, spectrum, and eigenvalues -/

section Spectrum

variable {X : Type*} [MeasurableSpace X]

/-- The *closed essential range* of a real-valued function `f` with respect to a measure `μ`:
those `r : ℝ` whose every open neighborhood has nonzero preimage measure. -/
def essentialRange (μ : Measure X) (f : X → ℝ) : Set ℝ :=
  {r : ℝ | ∀ ε > 0, μ {x | |f x - r| < ε} ≠ 0}

theorem essentialRange_def (μ : Measure X) (f : X → ℝ) :
    essentialRange μ f = {r : ℝ | ∀ ε > 0, μ {x | |f x - r| < ε} ≠ 0} := (rfl)

@[simp, grind =] theorem mem_essentialRange_iff (μ : Measure X) (f : X → ℝ) (r : ℝ) :
    r ∈ essentialRange μ f ↔ ∀ ε > 0, μ {x | |f x - r| < ε} ≠ 0 := (Iff.rfl)

/-- The essential range of any real-valued function is a closed subset of `ℝ`. -/
theorem isClosed_essentialRange (μ : Measure X) (f : X → ℝ) :
    IsClosed (essentialRange μ f) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro r hr
  simp only [mem_compl_iff, mem_essentialRange_iff, not_forall, not_not] at hr
  obtain ⟨ε, hε, hzero⟩ := hr
  refine ⟨ε / 2, half_pos hε, fun s hs ↦ ?_⟩
  simp only [mem_compl_iff, mem_essentialRange_iff, not_forall, not_not]
  refine ⟨ε / 2, half_pos hε, measure_mono_null (fun x hx ↦ ?_) hzero⟩
  have hsr : |s - r| < ε / 2 := by simpa [Real.dist_eq] using hs
  calc |f x - r| = |(f x - s) + (s - r)| := by ring_nf
    _ ≤ |f x - s| + |s - r| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx hsr
    _ = ε := add_halves ε

private lemma isResolventAt_invShift {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ)
    {z : ℂ} {c : ℝ} (hc : 0 < c) (hbound : ∀ᵐ x ∂μ, c ≤ ‖z - (f x : ℂ)‖) :
    let hm : AEStronglyMeasurable (fun x ↦ (z - (f x : ℂ))⁻¹) μ :=
      (aemeasurable_const.sub (Complex.continuous_ofReal.measurable.comp_aemeasurable hf)).inv
        |>.aestronglyMeasurable
    let hbd : ∀ᵐ x ∂μ, ‖(z - (f x : ℂ))⁻¹‖ ≤ c⁻¹ := by
      filter_upwards [hbound] with x hx
      rw [norm_inv]; exact inv_anti₀ hc hx
    LinearPMap.IsResolventAt (mulRealLp μ f) z (mulBoundCLM hm (inv_nonneg.mpr hc.le) hbd) := by
  intro hm hbd
  set R := mulBoundCLM hm (inv_nonneg.mpr hc.le) hbd
  have hne : ∀ᵐ x ∂μ, z - (f x : ℂ) ≠ 0 := by
    filter_upwards [hbound] with x hx; exact norm_pos_iff.mp (hc.trans_le hx)
  have hmem (g : Lp ℂ 2 μ) : R g ∈ (mulRealLp μ f).domain := by
    rw [mem_mulRealLp_domain_iff]
    refine (Lp.memLp (z • R g - g)).ae_eq ?_
    filter_upwards [Lp.coeFn_sub (z • R g) g, Lp.coeFn_smul z (R g),
      coeFn_mulBoundCLM hm (inv_nonneg.mpr hc.le) hbd g, hne] with x hsub hsmul hinv hnz
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hinv]
    have hmul : (z - (f x : ℂ)) * ((z - (f x : ℂ))⁻¹ * g x) = g x := by
      rw [← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
    linear_combination hmul
  refine ⟨hmem, fun g ↦ Lp.ext ?_, fun g ↦ Lp.ext ?_⟩
  · filter_upwards [Lp.coeFn_sub (z • R g) (mulRealLp μ f ⟨R g, hmem g⟩), Lp.coeFn_smul z (R g),
      coeFn_mulRealLp_apply μ f ⟨R g, hmem g⟩, coeFn_mulBoundCLM hm (inv_nonneg.mpr hc.le) hbd g,
      hne] with x hsub hsmul hmul hinv hnz
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmul, hinv]
    calc z * ((z - (f x : ℂ))⁻¹ * g x) - (f x : ℂ) * ((z - (f x : ℂ))⁻¹ * g x)
        = (z - (f x : ℂ)) * (z - (f x : ℂ))⁻¹ * g x := by ring
      _ = g x := by rw [mul_inv_cancel₀ hnz, one_mul]
  · filter_upwards [coeFn_mulBoundCLM hm (inv_nonneg.mpr hc.le) hbd
        (z • (g : Lp ℂ 2 μ) - mulRealLp μ f g),
      Lp.coeFn_sub (z • (g : Lp ℂ 2 μ)) (mulRealLp μ f g),
      Lp.coeFn_smul z (g : Lp ℂ 2 μ), coeFn_mulRealLp_apply μ f g, hne]
      with x hinv hsub hsmul hmul hnz
    rw [hinv, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmul]
    calc (z - (f x : ℂ))⁻¹ * (z * (g : X → ℂ) x - (f x : ℂ) * (g : X → ℂ) x)
        = (z - (f x : ℂ))⁻¹ * (z - (f x : ℂ)) * (g : X → ℂ) x := by ring
      _ = (g : X → ℂ) x := by rw [inv_mul_cancel₀ hnz, one_mul]

/-- If `z - f` is bounded away from `0` almost everywhere, then `z` lies in the resolvent set of
`mulRealLp μ f`. -/
theorem mem_resolventSet_mulRealLp_of_ae_lower_bound (μ : Measure X) (f : X → ℝ)
    (hf : AEMeasurable f μ) {z : ℂ} (h : ∃ c > 0, ∀ᵐ x ∂μ, c ≤ ‖z - (f x : ℂ)‖) :
    z ∈ (mulRealLp μ f).continuousResolventSet := by
  obtain ⟨c, hc, hbound⟩ := h
  exact (isResolventAt_invShift hf hc hbound).mem_continuousResolventSet

/-- Explicit almost-everywhere resolvent formula under an almost-everywhere lower bound on
`‖z - f x‖`. -/
theorem resolvent_mulRealLp_apply_ae_of_ae_lower_bound (μ : Measure X) (f : X → ℝ)
    (hf : AEMeasurable f μ) {z : ℂ} (h : ∃ c > 0, ∀ᵐ x ∂μ, c ≤ ‖z - (f x : ℂ)‖)
    (g : Lp ℂ 2 μ) :
    ⇑((mulRealLp μ f).resolvent z g) =ᵐ[μ] fun x ↦ (z - (f x : ℂ))⁻¹ * g x := by
  obtain ⟨c, hc, hbound⟩ := h
  rw [LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_invShift hf hc hbound)]
  exact coeFn_mulBoundCLM _ _ _ g

/-- Explicit almost-everywhere resolvent formula at every nonreal complex parameter `z`. -/
theorem resolvent_mulRealLp_apply_ae_of_im_ne_zero (μ : Measure X) (f : X → ℝ)
    (hf : AEMeasurable f μ) {z : ℂ} (hz : z.im ≠ 0) (g : Lp ℂ 2 μ) :
    ⇑((mulRealLp μ f).resolvent z g) =ᵐ[μ] fun x ↦ (z - (f x : ℂ))⁻¹ * g x := by
  refine resolvent_mulRealLp_apply_ae_of_ae_lower_bound μ f hf
    ⟨|z.im|, abs_pos.mpr hz, Eventually.of_forall fun x ↦ ?_⟩ g
  have him : (z - (f x : ℂ)).im = z.im := by simp
  rw [← him]; exact Complex.abs_im_le_norm (z - (f x : ℂ))

/-- Resolvent-set characterization for `mulRealLp μ f` on a `SigmaFinite` measure space:
`z ∈ ρ(mulRealLp μ f)` if and only if `‖z - f x‖` is bounded away from `0` almost everywhere. -/
theorem mem_resolventSet_mulRealLp_iff (μ : Measure X) [SigmaFinite μ] (f : X → ℝ)
    (hf : AEMeasurable f μ) (z : ℂ) :
    z ∈ (mulRealLp μ f).continuousResolventSet ↔ ∃ c > 0, ∀ᵐ x ∂μ, c ≤ ‖z - (f x : ℂ)‖ := by
  refine ⟨fun hz ↦ ?_, mem_resolventSet_mulRealLp_of_ae_lower_bound μ f hf⟩
  let M : ℝ := ‖(mulRealLp μ f).resolvent z‖ + 1
  have hM_pos : 0 < M := by positivity
  let c : ℝ := (2 * M)⁻¹
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  by_contra hnot
  let f' : X → ℝ := hf.mk f
  let E : Set X := {x | ‖z - (f' x : ℂ)‖ < c}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (measurable_const.sub (Complex.continuous_ofReal.measurable.comp
      hf.measurable_mk)).norm measurable_const
  have hE_ne : μ E ≠ 0 := by
    intro hE0; apply hnot
    have haeE : ∀ᵐ x ∂μ, x ∉ E := by simpa [ae_iff] using hE0
    filter_upwards [haeE, hf.ae_eq_mk] with x hx hfx
    rw [hfx]; exact not_lt.mp hx
  have hex : ∃ n : ℕ, μ (E ∩ spanningSets μ n) ≠ 0 := by
    by_contra hall; push Not at hall
    have hcov : E = ⋃ n : ℕ, E ∩ spanningSets μ n := by
      rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    exact hE_ne (by rw [hcov]; exact measure_iUnion_null hall)
  obtain ⟨n, hn⟩ := hex
  let A : Set X := E ∩ spanningSets μ n
  have hA_meas : MeasurableSet A := hE_meas.inter (measurableSet_spanningSets μ n)
  have hA_fin : μ A ≠ ∞ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n))
  let g : Lp ℂ 2 μ := indicatorConstLp 2 hA_meas hA_fin (1 : ℂ)
  have hg_pos : 0 < ‖g‖ := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hn hA_fin) _
  have hg_mem : g ∈ (mulRealLp μ f).domain := by
    rw [mem_mulRealLp_domain_iff]
    have hmeas : AEStronglyMeasurable (fun x ↦ (f x : ℂ) * g x) μ :=
      (Complex.continuous_ofReal.measurable.comp_aemeasurable hf).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g)
    refine ((Lp.memLp g).norm.const_mul (‖z‖ + c)).mono' hmeas ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA_meas) (hμs := hA_fin) (c := (1 : ℂ)),
      hf.ae_eq_mk] with x hgx hfx
    by_cases hx : x ∈ A
    · have hfx_bd : ‖(f x : ℂ)‖ ≤ ‖z‖ + c := by
        rw [hfx]
        calc ‖(f' x : ℂ)‖ = ‖z - (z - (f' x : ℂ))‖ := by ring_nf
          _ ≤ ‖z‖ + ‖z - (f' x : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖z‖ + c := by gcongr; exact le_of_lt hx.1
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hfx_bd (norm_nonneg _)
    · rw [hgx, indicator_of_notMem hx, mul_zero, norm_zero]; positivity
  have hshift_le : ‖z • g - mulRealLp μ f ⟨g, hg_mem⟩‖ ≤ c * ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have hel : eLpNorm (⇑(z • g - mulRealLp μ f ⟨g, hg_mem⟩)) 2 μ ≤
        ENNReal.ofReal c * eLpNorm (g : X → ℂ) 2 μ := by
      calc eLpNorm (⇑(z • g - mulRealLp μ f ⟨g, hg_mem⟩)) 2 μ
          ≤ eLpNorm (fun x ↦ (c : ℂ) * g x) 2 μ := by
            refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
            filter_upwards [Lp.coeFn_sub (z • g) (mulRealLp μ f ⟨g, hg_mem⟩),
              Lp.coeFn_smul z g, coeFn_mulRealLp_apply μ f ⟨g, hg_mem⟩,
              indicatorConstLp_coeFn (p := 2) (hs := hA_meas) (hμs := hA_fin) (c := (1 : ℂ)),
              hf.ae_eq_mk] with x hsub hsmul hmul hgx hfx
            rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmul, ← sub_mul,
              norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
            by_cases hx : x ∈ A
            · rw [hfx]; exact mul_le_mul_of_nonneg_right (le_of_lt hx.1) (norm_nonneg _)
            · rw [hgx, indicator_of_notMem hx, norm_zero, mul_zero, mul_zero]
        _ = ENNReal.ofReal c * eLpNorm (g : X → ℂ) 2 μ := by
            have hsm : (fun x ↦ (c : ℂ) * g x) = (c : ℂ) • (g : X → ℂ) := rfl
            rw [hsm, eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
              Real.nnNorm_of_nonneg hc_pos.le, ENNReal.ofReal_eq_coe_nnreal hc_pos.le]
    rw [← ENNReal.toReal_ofReal hc_pos.le, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hel
  have hlower : ‖g‖ ≤ M * ‖z • g - mulRealLp μ f ⟨g, hg_mem⟩‖ := by
    calc ‖g‖ = ‖(mulRealLp μ f).resolvent z (z • g - mulRealLp μ f ⟨g, hg_mem⟩)‖ := by
          rw [LinearPMap.resolvent_smul_sub_apply hz ⟨g, hg_mem⟩]
      _ ≤ ‖(mulRealLp μ f).resolvent z‖ * ‖z • g - mulRealLp μ f ⟨g, hg_mem⟩‖ :=
          ((mulRealLp μ f).resolvent z).le_opNorm _
      _ ≤ M * ‖z • g - mulRealLp μ f ⟨g, hg_mem⟩‖ := by gcongr; linarith
  have hMc : M * c = 1 / 2 := by dsimp only [c]; field_simp [hM_pos.ne']
  have hcontra : ‖g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
    calc ‖g‖ ≤ M * (c * ‖g‖) := hlower.trans (mul_le_mul_of_nonneg_left hshift_le hM_pos.le)
      _ = (1 / 2 : ℝ) * ‖g‖ := by rw [← mul_assoc, hMc]
  linarith

/-- Explicit almost-everywhere resolvent formula at every resolvent point on a `SigmaFinite`
measure space. -/
theorem resolvent_mulRealLp_apply_ae (μ : Measure X) [SigmaFinite μ] (f : X → ℝ)
    (hf : AEMeasurable f μ) {z : ℂ} (hz : z ∈ (mulRealLp μ f).continuousResolventSet)
    (g : Lp ℂ 2 μ) :
    ⇑((mulRealLp μ f).resolvent z g) =ᵐ[μ] fun x ↦ (z - (f x : ℂ))⁻¹ * g x :=
  resolvent_mulRealLp_apply_ae_of_ae_lower_bound μ f hf
    ((mem_resolventSet_mulRealLp_iff μ f hf z).mp hz) g

/-- **Spectrum of a real multiplication operator**: for a `SigmaFinite` measure `μ` and an
`AEMeasurable` real function `f`, the spectrum of `mulRealLp μ f` equals the real embedding of
the closed essential range `essentialRange μ f`. -/
theorem spectrum_mulRealLp_eq_ofReal_essentialRange (μ : Measure X) [SigmaFinite μ] (f : X → ℝ)
    (hf : AEMeasurable f μ) :
    (mulRealLp μ f).spectrum = Complex.ofReal '' essentialRange μ f := by
  ext z
  rw [LinearPMap.mem_spectrum_iff, mem_resolventSet_mulRealLp_iff μ f hf z]
  constructor
  · intro hnot
    have him : z.im = 0 :=
      (isSelfAdjoint_mulRealLp μ f hf).spectrum_subset_im_eq_zero
        ((LinearPMap.mem_spectrum_iff _ _).mpr fun hz ↦
          hnot ((mem_resolventSet_mulRealLp_iff μ f hf z).mp hz))
    refine ⟨z.re, fun ε hε hzero ↦ hnot ⟨ε, hε, ?_⟩, Complex.ext rfl him.symm⟩
    have hae : ∀ᵐ x ∂μ, ¬ |f x - z.re| < ε := by rw [ae_iff]; simpa using hzero
    filter_upwards [hae] with x hx
    have hzre : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hzre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact not_lt.mp hx
  · rintro ⟨r, hr, rfl⟩ ⟨c, hc, hbound⟩
    have hzero : μ {x | |f x - r| < c} = 0 := by
      have hae : ∀ᵐ x ∂μ, ¬ |f x - r| < c := by
        filter_upwards [hbound] with x hx
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hx
        exact not_lt.mpr hx
      simpa [ae_iff] using hae
    exact hr c hc hzero

/-- On a topological space, if `f` is continuous on an open full-measure set `s` whose nonempty
open subsets all have nonzero `μ`-measure, then `essentialRange μ f = closure (f '' s)`. -/
theorem essentialRange_eq_closure_image_of_continuousOn [TopologicalSpace X] (μ : Measure X)
    {s : Set X} (hs_open : IsOpen s) (hs_full : μ sᶜ = 0)
    (hpos : ∀ U : Set X, IsOpen U → U ⊆ s → U.Nonempty → μ U ≠ 0)
    {f : X → ℝ} (hf : ContinuousOn f s) :
    essentialRange μ f = closure (f '' s) := by
  refine subset_antisymm ?_ (closure_minimal ?_ (isClosed_essentialRange μ f))
  · intro r hr
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hne : μ ({x | |f x - r| < ε} ∩ s) ≠ 0 := by
      intro h0; apply hr ε hε
      refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0 hs_full)
      by_cases hxs : x ∈ s
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr hxs
    have hnonempty : ({x | |f x - r| < ε} ∩ s).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hne (by simp [hempty])
    obtain ⟨x, hfx, hxs⟩ := hnonempty
    exact ⟨f x, ⟨x, hxs, rfl⟩, by simpa [Real.dist_eq, abs_sub_comm] using hfx⟩
  · rintro _ ⟨x, hxs, rfl⟩ ε hε
    let U : Set X := s ∩ f ⁻¹' Metric.ball (f x) ε
    have hU_open : IsOpen U := hf.isOpen_inter_preimage hs_open Metric.isOpen_ball
    have hU_le : U ⊆ {y | |f y - f x| < ε} := fun y hy ↦ by simpa [Real.dist_eq] using hy.2
    exact fun h0 ↦ hpos U hU_open inter_subset_left ⟨x, hxs, Metric.mem_ball_self hε⟩
      (measure_mono_null hU_le h0)

/-- For a continuous function `f` on an open set `s ⊆ ℝ` and a weighted Lebesgue measure
`(volume.restrict s).withDensity w` with `AEMeasurable` positive density `w`, the essential range
equals `closure (f '' s)`. -/
theorem essentialRange_withDensity_restrict_volume_eq_closure_image {s : Set ℝ} (hs : IsOpen s)
    {w : ℝ → ℝ≥0∞} (hw_meas : AEMeasurable w (volume.restrict s))
    (hw_pos : ∀ᵐ x ∂volume.restrict s, w x ≠ 0) {f : ℝ → ℝ} (hf : ContinuousOn f s) :
    essentialRange ((volume.restrict s).withDensity w) f = closure (f '' s) := by
  refine essentialRange_eq_closure_image_of_continuousOn _ hs ?_ ?_ hf
  · rw [withDensity_apply _ hs.measurableSet.compl,
      Measure.restrict_restrict hs.measurableSet.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  · intro U hU hUs hUne hzero
    rw [withDensity_apply _ hU.measurableSet, lintegral_eq_zero_iff' hw_meas.restrict] at hzero
    have hcontra : ∀ᵐ x ∂(volume.restrict s).restrict U, False := by
      filter_upwards [hzero, ae_restrict_of_ae hw_pos] with x hx0 hxne; exact hxne hx0
    have hvol0 : ((volume.restrict s).restrict U) Set.univ = 0 := by
      simpa [ae_iff] using hcontra
    rw [Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hUs,
      Measure.restrict_apply_univ] at hvol0
    exact (hU.measure_pos volume hUne).ne' hvol0

/-- For a continuous function `f` on an open set `s ⊆ ℝ`, the essential range with respect to
`volume.restrict s` equals `closure (f '' s)`. -/
theorem essentialRange_restrict_volume_eq_closure_image {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) :
    essentialRange (volume.restrict s) f = closure (f '' s) := by
  refine essentialRange_eq_closure_image_of_continuousOn _ hs ?_ ?_ hf
  · rw [Measure.restrict_apply hs.measurableSet.compl, compl_inter_self, measure_empty]
  · intro U hU hUs hUne
    rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr hUs]
    exact (hU.measure_pos volume hUne).ne'

/-- Eigenvalue characterization for `mulRealLp μ f`: `mulRealLp μ f g = z • g` if and only if
`f x = z` almost everywhere on `{x | g x ≠ 0}`. -/
theorem mulRealLp_apply_eq_smul_iff (μ : Measure X) (f : X → ℝ) (g : (mulRealLp μ f).domain)
    (z : ℂ) :
    mulRealLp μ f g = z • (g : Lp ℂ 2 μ) ↔
      ∀ᵐ x ∂μ, (g : X → ℂ) x ≠ 0 → (f x : ℂ) = z := by
  rw [Lp.ext_iff]
  constructor
  · intro heq
    filter_upwards [heq, coeFn_mulRealLp_apply μ f g, Lp.coeFn_smul z (g : Lp ℂ 2 μ)]
      with x h1 h2 h3 hgx
    rw [h2, h3, Pi.smul_apply, smul_eq_mul] at h1
    exact mul_right_cancel₀ hgx h1
  · intro hae
    filter_upwards [hae, coeFn_mulRealLp_apply μ f g, Lp.coeFn_smul z (g : Lp ℂ 2 μ)]
      with x hx h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul]
    by_cases hgx : (g : X → ℂ) x = 0
    · simp [hgx]
    · rw [hx hgx]

/-- If the level set `f ⁻¹' {r}` has `μ`-measure zero, then `r` is not an eigenvalue of
`mulRealLp μ f`. -/
theorem no_eigenvalue_of_measure_preimage_eq_zero (μ : Measure X) (f : X → ℝ) {r : ℝ}
    (hnull : μ (f ⁻¹' {r}) = 0) (g : (mulRealLp μ f).domain)
    (heig : mulRealLp μ f g = (r : ℂ) • (g : Lp ℂ 2 μ)) :
    (g : Lp ℂ 2 μ) = 0 := by
  have hae := (mulRealLp_apply_eq_smul_iff μ f g (r : ℂ)).mp heig
  have hnotr : ∀ᵐ x ∂μ, f x ≠ r := by
    rw [ae_iff]; simpa [Set.preimage, Set.mem_singleton_iff] using hnull
  refine Lp.ext ?_
  filter_upwards [hae, hnotr, Lp.coeFn_zero ℂ 2 μ] with x h1 h2 h0
  rw [h0, Pi.zero_apply]
  by_contra hgx
  exact h2 (Complex.ofReal_injective (h1 hgx))

end Spectrum

/-! ### Spectral PVM, functional calculus compatibility, pure AC, and cyclicity -/

section SpectralPVM

variable {X : Type*} [MeasurableSpace X]

/-- The canonical spectral projection-valued measure of `mulRealLp μ f` on `ℝ`, obtained by
pushing `TauCeti.ProjValMeasure.mulIndicator μ` forward along `f`. -/
def mulRealLpPVM (μ : Measure X) (f : X → ℝ) (hf : Measurable f) :
    TauCeti.ProjValMeasure ℝ (Lp ℂ 2 μ) :=
  (TauCeti.ProjValMeasure.mulIndicator μ).map f hf

theorem mulRealLpPVM_def (μ : Measure X) (f : X → ℝ) (hf : Measurable f) :
    mulRealLpPVM μ f hf = (TauCeti.ProjValMeasure.mulIndicator μ).map f hf := (rfl)

@[simp] theorem mulRealLpPVM_proj (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (B : Set ℝ)
    (hB : MeasurableSet B) :
    (mulRealLpPVM μ f hf).proj B hB =
      (TauCeti.ProjValMeasure.mulIndicator μ).proj (f ⁻¹' B) (hf hB) := by
  rw [mulRealLpPVM_def, TauCeti.ProjValMeasure.map_proj]

@[simp] theorem mulRealLpPVM_diag (μ : Measure X) (f : X → ℝ) (hf : Measurable f)
    (g : Lp ℂ 2 μ) :
    (mulRealLpPVM μ f hf).diag g =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (‖(g : X → ℂ) x‖ ^ 2))).map f := by
  rw [mulRealLpPVM_def, TauCeti.ProjValMeasure.map_diag, TauCeti.ProjValMeasure.mulIndicator_diag]

/-- Recover the almost-everywhere indicator action of `TauCeti.ProjValMeasure.mulIndicator`
purely from its public diagonal-measure API. -/
private lemma mulIndicator_proj_apply_ae (μ : Measure X) {A : Set X} (hA : MeasurableSet A)
    (g : Lp ℂ 2 μ) :
    ⇑((TauCeti.ProjValMeasure.mulIndicator μ).proj A hA g) =ᵐ[μ] A.indicator g := by
  set P := TauCeti.ProjValMeasure.mulIndicator μ
  set u := P.proj A hA g
  set v := P.proj Aᶜ hA.compl g
  have huv : v = g - u := by
    change P.proj Aᶜ hA.compl g = g - P.proj A hA g; rw [P.proj_compl A hA]; simp
  have hvanish (S : Set X) (hS : MeasurableSet S) (w : Lp ℂ 2 μ) (hdiag : P.diag w S = 0) :
      ∀ᵐ x ∂μ, x ∈ S → (w : X → ℂ) x = 0 := by
    have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖(w : X → ℂ) x‖ ^ 2)) μ :=
      ((Lp.aestronglyMeasurable w).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [TauCeti.ProjValMeasure.mulIndicator_diag, withDensity_apply _ hS,
      lintegral_eq_zero_iff' hmeas.restrict] at hdiag
    filter_upwards [(ae_restrict_iff' hS).mp hdiag] with x hx hxS
    have hsq0 : ‖(w : X → ℂ) x‖ ^ 2 = 0 :=
      (ENNReal.ofReal_eq_zero.mp (hx hxS)).antisymm (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq0)
  have hu0 : ∀ᵐ x ∂μ, x ∈ Aᶜ → (u : X → ℂ) x = 0 := hvanish Aᶜ hA.compl u (by
    rw [P.diag_proj A hA g, Measure.restrict_apply hA.compl, compl_inter_self, measure_empty])
  have hv0 : ∀ᵐ x ∂μ, x ∈ A → (v : X → ℂ) x = 0 := hvanish A hA v (by
    rw [P.diag_proj Aᶜ hA.compl g, Measure.restrict_apply hA, inter_compl_self, measure_empty])
  have hsub : (v : X → ℂ) =ᵐ[μ] (g : X → ℂ) - (u : X → ℂ) := by rw [huv]; exact Lp.coeFn_sub g u
  filter_upwards [hu0, hv0, hsub] with x hux hvx hvu
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact (sub_eq_zero.mp (by rw [← Pi.sub_apply, ← hvu, hvx hx])).symm
  · rw [indicator_of_notMem hx]; exact hux hx

/-- Almost-everywhere action of the spectral projection `(mulRealLpPVM μ f hf).proj B hB`. -/
theorem mulRealLpPVM_proj_apply_ae (μ : Measure X) (f : X → ℝ) (hf : Measurable f)
    {B : Set ℝ} (hB : MeasurableSet B) (g : Lp ℂ 2 μ) :
    ⇑((mulRealLpPVM μ f hf).proj B hB g) =ᵐ[μ] (f ⁻¹' B).indicator g := by
  rw [mulRealLpPVM_proj]
  exact mulIndicator_proj_apply_ae μ (hf hB) g

private def mulBoundedBorelCLM (μ : Measure X) (m : TauCeti.BoundedBorelFunction X) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulBoundCLM m.measurable.aestronglyMeasurable (norm_nonneg m)
    (Eventually.of_forall m.norm_coe_le_norm)

private lemma coeFn_mulBoundedBorelCLM (μ : Measure X) (m : TauCeti.BoundedBorelFunction X)
    (g : Lp ℂ 2 μ) : ⇑(mulBoundedBorelCLM μ m g) =ᵐ[μ] fun x ↦ m x * g x :=
  coeFn_mulBoundCLM _ _ _ g

private lemma mulIndicator_integral_eq (μ : Measure X) (m : TauCeti.BoundedBorelFunction X) :
    (TauCeti.ProjValMeasure.mulIndicator μ).integral m = mulBoundedBorelCLM μ m := by
  have hadd (m₁ m₂ : TauCeti.BoundedBorelFunction X) :
      mulBoundedBorelCLM μ (m₁ + m₂) = mulBoundedBorelCLM μ m₁ + mulBoundedBorelCLM μ m₂ := by
    ext1 g; refine Lp.ext ?_; rw [add_apply]
    filter_upwards [coeFn_mulBoundedBorelCLM μ (m₁ + m₂) g,
      Lp.coeFn_add (mulBoundedBorelCLM μ m₁ g) (mulBoundedBorelCLM μ m₂ g),
      coeFn_mulBoundedBorelCLM μ m₁ g, coeFn_mulBoundedBorelCLM μ m₂ g] with x h1 h2 h3 h4
    rw [h1, add_apply, add_mul, h2, Pi.add_apply, h3, h4]
  have hsmul (c : ℂ) (m₁ : TauCeti.BoundedBorelFunction X) :
      mulBoundedBorelCLM μ (c • m₁) = c • mulBoundedBorelCLM μ m₁ := by
    ext1 g; refine Lp.ext ?_; rw [smul_apply]
    filter_upwards [coeFn_mulBoundedBorelCLM μ (c • m₁) g,
      Lp.coeFn_smul c (mulBoundedBorelCLM μ m₁ g),
      coeFn_mulBoundedBorelCLM μ m₁ g] with x h1 h2 h3
    rw [h1, smul_apply, smul_eq_mul, h2, Pi.smul_apply, smul_eq_mul, h3, mul_assoc]
  have hcont : Continuous (mulBoundedBorelCLM μ) := by
    let L : TauCeti.BoundedBorelFunction X →ₗ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
      { toFun := mulBoundedBorelCLM μ, map_add' := hadd, map_smul' := hsmul }
    exact (L.mkContinuous 1 fun m₁ ↦ by
      rw [one_mul]
      exact norm_mulBoundCLM_le m₁.measurable.aestronglyMeasurable (norm_nonneg m₁)
        (Eventually.of_forall m₁.norm_coe_le_norm)).continuous
  refine (congrFun ((TauCeti.ProjValMeasure.mulIndicator μ).eq_integral_of_continuous
    hcont fun s ↦ ?_) m).symm
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    have h0 : SimpleFunc.const X (0 : ℂ) = 0 := rfl
    rw [h0, TauCeti.BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
      map_smul, TauCeti.ProjValMeasure.integral_indicator, hsmul]
    congr 1; ext1 g; refine Lp.ext ?_
    filter_upwards [coeFn_mulBoundedBorelCLM μ (TauCeti.BoundedBorelFunction.indicator B hB 1) g,
      mulIndicator_proj_apply_ae μ hB g] with x h1 h2
    rw [h1, h2, TauCeti.BoundedBorelFunction.indicator_apply]
    by_cases hx : x ∈ B <;> simp [hx]
  | add _ hs₁ hs₂ => rw [map_add, map_add, hadd, hs₁, hs₂]

/-- Bounded Borel functional calculus of `mulRealLpPVM μ f hf` acts by pointwise multiplication
with `φ ∘ f`. -/
theorem coeFn_mulRealLpPVM_integral (μ : Measure X) (f : X → ℝ) (hf : Measurable f)
    (φ : TauCeti.BoundedBorelFunction ℝ) (g : Lp ℂ 2 μ) :
    ⇑((mulRealLpPVM μ f hf).integral φ g) =ᵐ[μ] fun x ↦ φ (f x) * g x := by
  rw [mulRealLpPVM_def, TauCeti.ProjValMeasure.integral_map, mulIndicator_integral_eq]
  simpa using coeFn_mulBoundedBorelCLM μ (TauCeti.BoundedBorelFunction.compStarAlgHom' f hf φ) g

/-- **Resolvent–PVM compatibility**: at every nonreal `z : ℂ`, the resolvent of `mulRealLp μ f`
equals the spectral integral of `t ↦ (z - t)⁻¹` against `mulRealLpPVM μ f hf`. -/
theorem resolvent_mulRealLp_eq_integral_mulRealLpPVM (μ : Measure X) (f : X → ℝ)
    (hf : Measurable f) {z : ℂ} (hz : z.im ≠ 0) :
    (mulRealLp μ f).resolvent z =
      (mulRealLpPVM μ f hf).integral (TauCeti.ProjValMeasure.resolventSymbol z hz) := by
  ext1 g; refine Lp.ext ?_
  filter_upwards [resolvent_mulRealLp_apply_ae_of_im_ne_zero μ f hf.aemeasurable hz g,
    coeFn_mulRealLpPVM_integral μ f hf (TauCeti.ProjValMeasure.resolventSymbol z hz) g]
    with x h1 h2
  rw [h1, h2, TauCeti.ProjValMeasure.resolventSymbol_apply]

/-- Quadratic-form compatibility: on the domain of `mulRealLp μ f`, `⟪g, mulRealLp μ f g⟫_ℂ`
equals `∫ t, (t : ℂ) ∂((mulRealLpPVM μ f hf).diag g)`. -/
theorem inner_mulRealLp_eq_integral_diag (μ : Measure X) (f : X → ℝ) (hf : Measurable f)
    (g : (mulRealLp μ f).domain) :
    ⟪(g : Lp ℂ 2 μ), mulRealLp μ f g⟫_ℂ =
      ∫ t : ℝ, (t : ℂ) ∂((mulRealLpPVM μ f hf).diag (g : Lp ℂ 2 μ)) := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖(g : X → ℂ) x‖ ^ 2)) μ :=
    ((Lp.aestronglyMeasurable (g : Lp ℂ 2 μ)).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [mulRealLpPVM_diag,
    integral_map hf.aemeasurable Complex.continuous_ofReal.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulRealLp_apply μ f g] with x hx
  rw [hx, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, RCLike.inner_apply]
  have hsq : (g : X → ℂ) x * (starRingEnd ℂ) ((g : X → ℂ) x) =
      ((‖(g : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc ((f x : ℂ) * (g : X → ℂ) x) * (starRingEnd ℂ) ((g : X → ℂ) x)
      = ((g : X → ℂ) x * (starRingEnd ℂ) ((g : X → ℂ) x)) * (f x : ℂ) := by ring
    _ = ((‖(g : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) * (f x : ℂ) := by rw [hsq]

/-- Graph-norm compatibility: on the domain of `mulRealLp μ f`, `‖mulRealLp μ f g‖ ^ 2` equals
`∫ t, t ^ 2 ∂((mulRealLpPVM μ f hf).diag g)`. -/
theorem norm_sq_mulRealLp_eq_integral_diag (μ : Measure X) (f : X → ℝ) (hf : Measurable f)
    (g : (mulRealLp μ f).domain) :
    ‖mulRealLp μ f g‖ ^ 2 =
      ∫ t : ℝ, t ^ 2 ∂((mulRealLpPVM μ f hf).diag (g : Lp ℂ 2 μ)) := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖(g : X → ℂ) x‖ ^ 2)) μ :=
    ((Lp.aestronglyMeasurable (g : Lp ℂ 2 μ)).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [mulRealLpPVM_diag,
    integral_map hf.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    norm_sq_eq_integral_norm_sq_lp]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulRealLp_apply μ f g] with x hx
  rw [hx, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

/-- If the pushforward `μ.map f` is absolutely continuous with respect to Lebesgue measure, then
`mulRealLpPVM μ f hf` is purely absolutely continuous on every subset `U : Set ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_mulRealLpPVM (μ : Measure X) (f : X → ℝ)
    (hf : Measurable f) (hac : μ.map f ≪ volume) (U : Set ℝ) :
    (mulRealLpPVM μ f hf).IsPurelyAbsolutelyContinuousOn U := by
  rw [TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff]
  intro g
  refine Measure.restrict_le_self.absolutelyContinuous.trans ?_
  rw [mulRealLpPVM_diag]
  refine Measure.AbsolutelyContinuous.trans ?_ hac
  exact Measure.AbsolutelyContinuous.mk fun B hB h0 ↦ by
    rw [Measure.map_apply hf hB] at h0 ⊢; exact withDensity_absolutelyContinuous _ _ h0

/-- If `μ.map f ≪ volume`, then the absolutely continuous spectral subspace of
`mulRealLpPVM μ f hf` is the entire space `Lp ℂ 2 μ`. -/
theorem absolutelyContinuousSubspace_mulRealLpPVM_eq_top (μ : Measure X) (f : X → ℝ)
    (hf : Measurable f) (hac : μ.map f ≪ volume) :
    (mulRealLpPVM μ f hf).absolutelyContinuousSubspace = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro g
  rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff]
  have h := (TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff _ _).mp
    (isPurelyAbsolutelyContinuousOn_mulRealLpPVM μ f hf hac Set.univ) g
  rwa [Measure.restrict_univ] at h

/-- If `μ.map f ≪ volume`, then `mulRealLpPVM μ f hf` has trivial pure-point subspace. -/
theorem purePointSubspace_mulRealLpPVM_eq_bot (μ : Measure X) (f : X → ℝ) (hf : Measurable f)
    (hac : μ.map f ≪ volume) :
    (mulRealLpPVM μ f hf).purePointSubspace = ⊥ := by
  have hc : (mulRealLpPVM μ f hf).continuousSubspace = ⊤ :=
    eq_top_iff.mpr ((absolutelyContinuousSubspace_mulRealLpPVM_eq_top μ f hf hac).symm.le.trans
      (mulRealLpPVM μ f hf).absolutelyContinuousSubspace_le_continuousSubspace)
  rw [(mulRealLpPVM μ f hf).purePointSubspace_eq_continuousSubspace_orthogonal, hc,
    Submodule.top_orthogonal_eq_bot]

/-- If `μ.map f ≪ volume`, then every singleton spectral projection of `mulRealLpPVM μ f hf`
vanishes (no spectral atoms). -/
theorem mulRealLpPVM_proj_singleton_eq_zero (μ : Measure X) (f : X → ℝ) (hf : Measurable f)
    (hac : μ.map f ≪ volume) (r : ℝ) :
    (mulRealLpPVM μ f hf).proj {r} (measurableSet_singleton r) = 0 := by
  ext1 g
  rw [zero_apply, ← (mulRealLpPVM μ f hf).diag_apply_eq_zero_iff (measurableSet_singleton r) g]
  have h := (TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff _ _).mp
    (isPurelyAbsolutelyContinuousOn_mulRealLpPVM μ f hf hac Set.univ) g
  rw [Measure.restrict_univ] at h
  exact h Real.volume_singleton

/-- Helper: an integrable real function with vanishing integral on every measurable set is zero
almost everywhere (requiring no `SigmaFinite` assumption). -/
private lemma ae_eq_zero_of_forall_setIntegral_real_eq_zero {μ : Measure X} {h : X → ℝ}
    (hint : Integrable h μ) (hzero : ∀ A : Set X, MeasurableSet A → ∫ x in A, h x ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  let h' : X → ℝ := hint.aestronglyMeasurable.mk h
  have hh' : h =ᵐ[μ] h' := hint.aestronglyMeasurable.ae_eq_mk
  have hmeas' : Measurable h' := hint.aestronglyMeasurable.measurable_mk
  have hint' : Integrable h' μ := hint.congr hh'
  have hpos : ∀ᵐ x ∂μ, ¬ (0 < h' x) := by
    let A : Set X := {x | 0 < h' x}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hmeas'
    have hA_int : ∫ x in A, h' x ∂μ = 0 := by
      rw [← integral_congr_ae (ae_restrict_of_ae hh')]; exact hzero A hA
    have hnonneg : 0 ≤ᵐ[μ.restrict A] h' :=
      (ae_restrict_iff' hA).mpr (Eventually.of_forall fun _ hx ↦ le_of_lt hx)
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint'.integrableOn).mp hA_int
    filter_upwards [(ae_restrict_iff' hA).mp h0] with x hx hxpos
    exact (ne_of_gt hxpos) (hx hxpos)
  have hneg : ∀ᵐ x ∂μ, ¬ (h' x < 0) := by
    let A : Set X := {x | h' x < 0}
    have hA : MeasurableSet A := measurableSet_lt hmeas' measurable_const
    have hA_int : ∫ x in A, (-h' x) ∂μ = 0 := by
      rw [integral_neg, ← integral_congr_ae (ae_restrict_of_ae hh'), hzero A hA, neg_zero]
    have hnonneg : 0 ≤ᵐ[μ.restrict A] (-h') :=
      (ae_restrict_iff' hA).mpr (Eventually.of_forall fun _ hx ↦ neg_nonneg.mpr (le_of_lt hx))
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint'.neg.integrableOn).mp hA_int
    filter_upwards [(ae_restrict_iff' hA).mp h0] with x hx hxneg
    exact (ne_of_lt hxneg) (neg_eq_zero.mp (hx hxneg))
  filter_upwards [hh', hpos, hneg] with x hEq h1 h2
  rw [hEq, Pi.zero_apply]; linarith [not_lt.mp h1, not_lt.mp h2]

/-- **Spectral cyclicity (multiplicity one)** of `mulRealLpPVM μ f hf`: if `f` admits a
measurable left inverse `g_inv : ℝ → X` on a measurable full-measure set `S`, then every vector
`v : Lp ℂ 2 μ` that is nonzero almost everywhere is cyclic for `mulRealLpPVM μ f hf`. -/
theorem isCyclicVector_mulRealLpPVM_of_leftInverse (μ : Measure X) (f : X → ℝ)
    (hf : Measurable f) {S : Set X} (hS_meas : MeasurableSet S) (hS_full : μ Sᶜ = 0)
    {g_inv : ℝ → X} (hg_meas : Measurable g_inv) (hinv : ∀ x ∈ S, g_inv (f x) = x)
    {v : Lp ℂ 2 μ} (hv_ne : ∀ᵐ x ∂μ, (v : X → ℂ) x ≠ 0) :
    (mulRealLpPVM μ f hf).IsCyclicVector v := by
  let L : Submodule ℂ (Lp ℂ 2 μ) :=
    (Submodule.span ℂ
      {w : Lp ℂ 2 μ | ∃ (B : Set ℝ) (hB : MeasurableSet B),
        w = (mulRealLpPVM μ f hf).proj B hB v}).topologicalClosure
  rw [TauCeti.ProjValMeasure.isCyclicVector_iff]
  change L = ⊤
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  have hinner_zero : ∀ A : Set X, MeasurableSet A →
      ∫ x in A, ⟪(v : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ = 0 := by
    intro A hA
    let B : Set ℝ := g_inv ⁻¹' (A ∩ S)
    have hB : MeasurableSet B := hg_meas (hA.inter hS_meas)
    have horth : ⟪(mulRealLpPVM μ f hf).proj B hB v, u⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal L u).mp hu _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨B, hB, rfl⟩))
    have hpre : (f ⁻¹' B).indicator (v : X → ℂ) =ᵐ[μ] A.indicator (v : X → ℂ) := by
      have hS_ae : ∀ᵐ x ∂μ, x ∈ S := hS_full
      filter_upwards [hS_ae] with x hxS
      have hiff : x ∈ f ⁻¹' B ↔ x ∈ A := by
        simp only [B, mem_preimage, mem_inter_iff, hinv x hxS, hxS, and_true]
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem (hiff.mpr hxA), indicator_of_mem hxA]
      · rw [indicator_of_notMem (mt hiff.mp hxA), indicator_of_notMem hxA]
    rw [L2.inner_def] at horth
    have hcongr : (fun x ↦ ⟪((mulRealLpPVM μ f hf).proj B hB v : X → ℂ) x, (u : X → ℂ) x⟫_ℂ)
        =ᵐ[μ] A.indicator (fun x ↦ ⟪(v : X → ℂ) x, (u : X → ℂ) x⟫_ℂ) := by
      filter_upwards [mulRealLpPVM_proj_apply_ae μ f hf hB v, hpre] with x h1 h2
      rw [h1, h2]; by_cases hx : x ∈ A <;> simp [hx]
    rwa [integral_congr_ae hcongr, integral_indicator hA] at horth
  have hint : Integrable (fun x ↦ ⟪(v : X → ℂ) x, (u : X → ℂ) x⟫_ℂ) μ := L2.integrable_inner v u
  have hre : (fun x ↦ (⟪(v : X → ℂ) x, (u : X → ℂ) x⟫_ℂ).re) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_real_eq_zero
      (Complex.reCLM.integrable_comp hint) fun A hA ↦ ?_
    change ∫ x in A, Complex.reCLM ⟪(v : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hint.integrableOn, hinner_zero A hA, map_zero]
  have him : (fun x ↦ (⟪(v : X → ℂ) x, (u : X → ℂ) x⟫_ℂ).im) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_real_eq_zero
      (Complex.imCLM.integrable_comp hint) fun A hA ↦ ?_
    change ∫ x in A, Complex.imCLM ⟪(v : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hint.integrableOn, hinner_zero A hA, map_zero]
  refine Lp.ext ?_
  filter_upwards [hre, him, hv_ne, Lp.coeFn_zero ℂ 2 μ] with x hrx hix hvx h0
  rw [h0, Pi.zero_apply]
  have hinner0 : ⟪(v : X → ℂ) x, (u : X → ℂ) x⟫_ℂ = 0 := Complex.ext hrx hix
  rw [RCLike.inner_apply, mul_eq_zero] at hinner0
  exact hinner0.resolve_right (by simp [hvx])

/-- On a finite measure space, if `f` admits a measurable left inverse on a measurable full-measure
set `S`, then the constant function `1` is cyclic for `mulRealLpPVM μ f hf`. -/
theorem isCyclicVector_mulRealLpPVM_const_one (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : Measurable f) {S : Set X} (hS_meas : MeasurableSet S) (hS_full : μ Sᶜ = 0)
    {g_inv : ℝ → X} (hg_meas : Measurable g_inv) (hinv : ∀ x ∈ S, g_inv (f x) = x) :
    (mulRealLpPVM μ f hf).IsCyclicVector
      ((memLp_const (1 : ℂ) (p := 2) (μ := μ)).toLp (fun _ ↦ (1 : ℂ))) := by
  refine isCyclicVector_mulRealLpPVM_of_leftInverse μ f hf hS_meas hS_full hg_meas hinv ?_
  filter_upwards [(memLp_const (1 : ℂ) (p := 2) (μ := μ)).coeFn_toLp] with x hx
  rw [hx]; exact one_ne_zero

/-- Smooth-left-inverse criterion for absolute continuity of the pushforward of restricted
Lebesgue measure: if `f` is measurable on `ℝ` and admits a left inverse `g_inv` that is
differentiable on `f '' s`, then `(volume.restrict s).map f ≪ volume`. -/
theorem map_restrict_volume_absolutelyContinuous_of_leftInverse {s : Set ℝ} {f g_inv : ℝ → ℝ}
    (hf : Measurable f) (hinv : ∀ x ∈ s, g_inv (f x) = x)
    (hdiff : DifferentiableOn ℝ g_inv (f '' s)) :
    ((volume : Measure ℝ).restrict s).map f ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB)]
  have hsub : f ⁻¹' B ∩ s ⊆ g_inv '' (B ∩ f '' s) := by
    rintro x ⟨hxB, hxs⟩; exact ⟨f x, ⟨hxB, x, hxs, rfl⟩, hinv x hxs⟩
  refine measure_mono_null hsub ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hdiff.mono inter_subset_right) (measure_mono_null inter_subset_left hB0)

end SpectralPVM

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- `Lp ℂ 2 ((volume : Measure ℝ).restrict (Set.Ioi 0))` is nontrivial. -/
theorem nontrivial_lp_two_volume_Ioi_zero :
    Nontrivial (Lp ℂ 2 ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  have hfin : μ₀ (Ioc 0 1) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]; simp
  let u₀ : Lp ℂ 2 μ₀ := indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℂ)
  refine ⟨⟨u₀, 0, fun h0 ↦ ?_⟩⟩
  have hnorm : ‖u₀‖ = 0 := by rw [h0, norm_zero]
  rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul] at hnorm
  have hreal : μ₀.real (Ioc 0 1) = 1 := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self, Real.volume_Ioc]
    norm_num
  rw [hreal, Real.one_rpow] at hnorm; norm_num at hnorm

/-- Concrete non-vacuity witness on the nontrivial Hilbert space `L²((0, ∞), dx)` for the
unbounded multiplication operator `f(x) = -x ^ 2`: it is self-adjoint with spectrum
`(-∞, 0] ⊆ ℂ`, its spectral PVM is purely absolutely continuous (and not purely atomic) with
trivial pure-point subspace and no singleton atoms, and it admits a cyclic vector. -/
theorem exists_unbounded_mulRealLp_witness :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let f₀ : ℝ → ℝ := fun x ↦ -(x ^ 2)
    have hf₀ : Measurable f₀ := (continuous_neg.comp (continuous_pow 2)).measurable
    Nontrivial (Lp ℂ 2 μ₀) ∧
      IsSelfAdjoint (mulRealLp μ₀ f₀) ∧
      (mulRealLp μ₀ f₀).spectrum = Complex.ofReal '' Set.Iic (0 : ℝ) ∧
      (mulRealLpPVM μ₀ f₀ hf₀).IsPurelyAbsolutelyContinuousOn Set.univ ∧
      ¬ (mulRealLpPVM μ₀ f₀ hf₀).IsPurelyAtomicOn Set.univ ∧
      (mulRealLpPVM μ₀ f₀ hf₀).purePointSubspace = ⊥ ∧
      (∀ r : ℝ, (mulRealLpPVM μ₀ f₀ hf₀).proj {r} (measurableSet_singleton r) = 0) ∧
      ∃ v : Lp ℂ 2 μ₀, (mulRealLpPVM μ₀ f₀ hf₀).IsCyclicVector v := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let f₀ : ℝ → ℝ := fun x ↦ -(x ^ 2)
  have hf₀_cont : Continuous f₀ := continuous_neg.comp (continuous_pow 2)
  have hf₀ : Measurable f₀ := hf₀_cont.measurable
  have himg : f₀ '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [f₀, mem_Iio, Left.neg_neg_iff]; exact sq_pos_of_pos hx
    · intro hy
      exact ⟨Real.sqrt (-y), Real.sqrt_pos.mpr (neg_pos.mpr hy), by
        simp [f₀, Real.sq_sqrt (neg_nonneg.mpr hy.le)]⟩
  have hspec : (mulRealLp μ₀ f₀).spectrum = Complex.ofReal '' Set.Iic (0 : ℝ) := by
    rw [spectrum_mulRealLp_eq_ofReal_essentialRange μ₀ f₀ hf₀.aemeasurable,
      essentialRange_restrict_volume_eq_closure_image isOpen_Ioi hf₀_cont.continuousOn,
      himg, closure_Iio]
  let g_inv : ℝ → ℝ := fun t ↦ Real.sqrt (-t)
  have hg_meas : Measurable g_inv := Real.continuous_sqrt.measurable.comp measurable_neg
  have hinv : ∀ x ∈ Set.Ioi (0 : ℝ), g_inv (f₀ x) = x := fun x hx ↦ by
    simp [g_inv, f₀, Real.sqrt_sq hx.le]
  have hdiff : DifferentiableOn ℝ g_inv (f₀ '' Set.Ioi (0 : ℝ)) := by
    rw [himg]; intro t ht
    have hnt : -t ≠ 0 := ne_of_gt (neg_pos.mpr ht)
    exact ((Real.hasDerivAt_sqrt hnt).differentiableAt.comp t
      differentiableAt_id.neg).differentiableWithinAt
  have hac : μ₀.map f₀ ≪ volume :=
    map_restrict_volume_absolutelyContinuous_of_leftInverse hf₀ hinv hdiff
  have hpure_ac : (mulRealLpPVM μ₀ f₀ hf₀).IsPurelyAbsolutelyContinuousOn Set.univ :=
    isPurelyAbsolutelyContinuousOn_mulRealLpPVM μ₀ f₀ hf₀ hac Set.univ
  have hnot_atomic : ¬ (mulRealLpPVM μ₀ f₀ hf₀).IsPurelyAtomicOn Set.univ := by
    rw [TauCeti.ProjValMeasure.isPurelyAtomicOn_iff]
    intro hat
    have := nontrivial_lp_two_volume_Ioi_zero
    obtain ⟨u, hu_ne⟩ := exists_ne (0 : Lp ℂ 2 μ₀)
    have hpos_empty :
        Measure.positiveSingletons (((mulRealLpPVM μ₀ f₀ hf₀).diag u).restrict Set.univ) = ∅ := by
      ext r
      simp only [Measure.mem_positiveSingletons_iff, mem_empty_iff_false, iff_false, not_not]
      exact (TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff _ _).mp hpure_ac u
        Real.volume_singleton
    have hmass := hat u
    rw [hpos_empty, compl_empty, Measure.restrict_univ,
      (mulRealLpPVM μ₀ f₀ hf₀).diag_univ u] at hmass
    simp [hu_ne] at hmass
  have hv_mem : MemLp (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) 2 μ₀ := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) μ₀ :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hsq : (fun x : ℝ ↦ ‖(Real.exp (-x) : ℂ)‖ ^ 2) = fun x : ℝ ↦ Real.exp ((-2 : ℝ) * x) := by
      ext x
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
      ring_nf
    rw [hsq]; exact integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hv_cyc : (mulRealLpPVM μ₀ f₀ hf₀).IsCyclicVector (hv_mem.toLp _) := by
    have hcompl : μ₀ (Set.Ioi (0 : ℝ))ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]
    refine isCyclicVector_mulRealLpPVM_of_leftInverse μ₀ f₀ hf₀ measurableSet_Ioi hcompl
      hg_meas hinv ?_
    filter_upwards [hv_mem.coeFn_toLp] with x hx
    rw [hx]; exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  exact ⟨nontrivial_lp_two_volume_Ioi_zero,
    isSelfAdjoint_mulRealLp μ₀ f₀ hf₀.aemeasurable,
    hspec, hpure_ac, hnot_atomic,
    purePointSubspace_mulRealLpPVM_eq_bot μ₀ f₀ hf₀ hac,
    mulRealLpPVM_proj_singleton_eq_zero μ₀ f₀ hf₀ hac,
    ⟨hv_mem.toLp _, hv_cyc⟩⟩

end Witnesses

end MeasureTheory
