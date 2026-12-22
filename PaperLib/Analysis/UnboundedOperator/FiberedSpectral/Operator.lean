/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.FiberedSpectral.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Closeds
public import TauCeti.Analysis.Normed.Operator.Resolvent.RealSpectrum

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null

/-!
# Direct Integral Self-Adjoint Operators and Their Spectral Theory

This module develops constant-fiber direct integral operators `MeasureTheory.fiberedOp μ A` on
`Lp H' 2 μ` and their spectral theory:

1. **Operator definition and self-adjointness**: maximal `L²` domain
   `MeasureTheory.fiberedOpDomain μ A`, direct integral operator `MeasureTheory.fiberedOp μ A`,
   formal symmetry (`MeasureTheory.isFormalAdjoint_fiberedOp`), domain density
   (`MeasureTheory.dense_fiberedOp_domain`), nonreal resolvent formula
   (`MeasureTheory.resolvent_fiberedOp_apply_ae`), and self-adjointness
   (`MeasureTheory.isSelfAdjoint_fiberedOp`) for arbitrary measure spaces `(M, μ)` whenever `A m`
   is self-adjoint `μ`-almost everywhere and `(A ·).resolvent (±i) v` is `μ`-a.e. strongly
   measurable.
2. **Fiberwise spectral measurability and spectral PVM**: Stone–Weierstrass and Cayley-transform
   measurability propagation (`MeasureTheory.aestronglyMeasurable_realSpectralPVM_proj`,
   `MeasureTheory.aestronglyMeasurable_resolvent_of_im_ne_zero`) and the fiberwise identification
   `MeasureTheory.realSpectralPVM_fiberedOp`.
3. **Spectrum and eigenvalue lifting**: under `[TopologicalSpace.SeparableSpace H']` and
   `[SigmaFinite μ]`, `MeasureTheory.mem_spectrum_fiberedOp_iff` characterizes
   `(fiberedOp μ A).spectrum` as the essential union of fiber spectra,
   `MeasureTheory.resolvent_fiberedOp_apply_ae_of_mem_continuousResolventSet` extends the pointwise
   resolvent formula to real resolvent points,
   `MeasureTheory.exists_eigenvector_fiberedOp_of_measure_pos` lifts eigenvalues of positive
   `μ`-measure to eigenvectors of `fiberedOp μ A`,
   `MeasureTheory.spectrum_fiberedOp_subset_closure_iUnion` bounds the spectrum by the closure of
   the fiber spectra union, `MeasureTheory.spectrum_fiberedOp_eq_of_iUnion_eq` and
   `MeasureTheory.spectrum_fiberedOp_eq_iUnion_of_continuous_closeds` identify
   `(fiberedOp μ A).spectrum` under positive-measure closed/finite union and Hausdorff-continuous
   compact parameterizations, and
   `MeasureTheory.isPurelyAbsolutelyContinuousOn_realSpectralPVM_fiberedOp` transfers fiberwise
   local pure absolute continuity to `fiberedOp μ A`.

## References

* Jonathan Ben-Artzi, Baptiste Morisse, *A uniform ergodic theorem for degenerate flows on the
  annulus*, arXiv:1902.06681 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal

namespace MeasureTheory

open TauCeti (BoundedBorelFunction ProjValMeasure)
open TauCeti.ProjValMeasure

section FiberedOperator

variable {M H' : Type*} [MeasurableSpace M]
  [NormedAddCommGroup H'] [NormedSpace ℂ H']

private def fiberedOpRaw (A : M → H' →ₗ.[ℂ] H') (f : M → H') (m : M) : H' := by
  classical
  exact if h : f m ∈ (A m).domain then A m ⟨f m, h⟩ else 0

omit [MeasurableSpace M] in
private lemma fiberedOpRaw_eq_of_mem (A : M → H' →ₗ.[ℂ] H') {f : M → H'} {m : M}
    (hm : f m ∈ (A m).domain) :
    fiberedOpRaw A f m = A m ⟨f m, hm⟩ := by
  classical
  dsimp [fiberedOpRaw]
  split_ifs
  rfl

/-- Maximal `L²` domain of the constant-fiber direct integral operator `f ↦ (m ↦ A m (f m))`
on `Lp H' 2 μ`. -/
def fiberedOpDomain (μ : Measure M) (A : M → H' →ₗ.[ℂ] H') : Submodule ℂ (Lp H' 2 μ) where
  carrier := {f : Lp H' 2 μ |
    (∀ᵐ m ∂μ, (f : M → H') m ∈ (A m).domain) ∧
    MemLp (fiberedOpRaw A (f : M → H')) 2 μ}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero H' 2 μ] with m hm
      rw [hm, Pi.zero_apply]; exact (A m).domain.zero_mem
    · refine (MemLp.zero (p := 2) (μ := μ)).ae_eq ?_
      filter_upwards [Lp.coeFn_zero H' 2 μ] with m hm
      have hz : ((0 : Lp H' 2 μ) : M → H') m = 0 := hm
      have hmem : ((0 : Lp H' 2 μ) : M → H') m ∈ (A m).domain := by
        rw [hz]; exact (A m).domain.zero_mem
      rw [Pi.zero_apply, fiberedOpRaw_eq_of_mem A hmem]
      rw [show (⟨((0 : Lp H' 2 μ) : M → H') m, hmem⟩ : (A m).domain) = 0 from Subtype.ext hz]
      exact (LinearPMap.map_zero (A m)).symm
  add_mem' {f g} hf hg := by
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_add f g, hf.1, hg.1] with m hfg hfm hgm
      rw [hfg, Pi.add_apply]; exact (A m).domain.add_mem hfm hgm
    · refine (hf.2.add hg.2).ae_eq ?_
      filter_upwards [Lp.coeFn_add f g, hf.1, hg.1] with m hfg hfm hgm
      have hadd : (f + g : Lp H' 2 μ) m ∈ (A m).domain := by
        rw [hfg, Pi.add_apply]; exact (A m).domain.add_mem hfm hgm
      rw [Pi.add_apply, fiberedOpRaw_eq_of_mem A hfm, fiberedOpRaw_eq_of_mem A hgm,
        fiberedOpRaw_eq_of_mem A hadd]
      have hsub : (⟨(f + g : Lp H' 2 μ) m, hadd⟩ : (A m).domain) =
          ⟨(f : M → H') m, hfm⟩ + ⟨(g : M → H') m, hgm⟩ :=
        Subtype.ext (by simp only [hfg, Pi.add_apply]; rfl)
      rw [hsub, LinearPMap.map_add]
  smul_mem' c {f} hf := by
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c f, hf.1] with m hcf hfm
      rw [hcf, Pi.smul_apply]; exact (A m).domain.smul_mem c hfm
    · refine (hf.2.const_smul c).ae_eq ?_
      filter_upwards [Lp.coeFn_smul c f, hf.1] with m hcf hfm
      have hsm : (c • f : Lp H' 2 μ) m ∈ (A m).domain := by
        rw [hcf, Pi.smul_apply]; exact (A m).domain.smul_mem c hfm
      rw [Pi.smul_apply, fiberedOpRaw_eq_of_mem A hfm, fiberedOpRaw_eq_of_mem A hsm]
      have hsub : (⟨(c • f : Lp H' 2 μ) m, hsm⟩ : (A m).domain) =
          c • ⟨(f : M → H') m, hfm⟩ :=
        Subtype.ext (by simp only [hcf, Pi.smul_apply]; rfl)
      rw [hsub, LinearPMap.map_smul]

/-- Definitional equality for `fiberedOpDomain μ A`. -/
theorem fiberedOpDomain_def (μ : Measure M) (A : M → H' →ₗ.[ℂ] H') :
    (fiberedOpDomain μ A : Set (Lp H' 2 μ)) =
      {f : Lp H' 2 μ |
        (∀ᵐ m ∂μ, (f : M → H') m ∈ (A m).domain) ∧
        MemLp (fun m : M ↦ (by
          classical
          exact if h : (f : M → H') m ∈ (A m).domain then
              A m ⟨(f : M → H') m, h⟩ else 0 : H')) 2 μ} := (rfl)

/-- Membership characterization for `fiberedOpDomain μ A`. -/
@[simp, grind =] theorem mem_fiberedOpDomain_iff (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (f : Lp H' 2 μ) :
    f ∈ fiberedOpDomain μ A ↔
      (∀ᵐ m ∂μ, (f : M → H') m ∈ (A m).domain) ∧
      MemLp (fun m : M ↦ (by
        classical
        exact if h : (f : M → H') m ∈ (A m).domain then
            A m ⟨(f : M → H') m, h⟩ else 0 : H')) 2 μ := (Iff.rfl)

/-- Constant-fiber direct integral operator `∫^⊕ A(m) dμ(m)` on `Lp H' 2 μ`. -/
def fiberedOp (μ : Measure M) (A : M → H' →ₗ.[ℂ] H') : Lp H' 2 μ →ₗ.[ℂ] Lp H' 2 μ where
  domain := fiberedOpDomain μ A
  toFun :=
    { toFun := fun f ↦ f.property.2.toLp (fiberedOpRaw A (f : Lp H' 2 μ))
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [(f + g).property.2.coeFn_toLp, f.property.2.coeFn_toLp,
          g.property.2.coeFn_toLp, Lp.coeFn_add (f : Lp H' 2 μ) (g : Lp H' 2 μ),
          Lp.coeFn_add (f.property.2.toLp _) (g.property.2.toLp _), f.property.1, g.property.1,
          (f + g).property.1] with m h1 h2 h3 h4 h5 hfm hgm hfgm
        rw [h1, h5, Pi.add_apply, h2, h3, fiberedOpRaw_eq_of_mem A hfm,
          fiberedOpRaw_eq_of_mem A hgm, fiberedOpRaw_eq_of_mem A hfgm]
        have hsub : (⟨((f + g : fiberedOpDomain μ A) : Lp H' 2 μ) m, hfgm⟩ : (A m).domain) =
            ⟨(f : Lp H' 2 μ) m, hfm⟩ + ⟨(g : Lp H' 2 μ) m, hgm⟩ :=
          Subtype.ext (by simp only [Submodule.coe_add, h4, Pi.add_apply])
        rw [hsub, LinearPMap.map_add])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [(c • f).property.2.coeFn_toLp, f.property.2.coeFn_toLp,
          Lp.coeFn_smul c (f : Lp H' 2 μ), Lp.coeFn_smul c (f.property.2.toLp _),
          f.property.1, (c • f).property.1] with m h1 h2 h3 h4 hfm hcfm
        simp only [RingHom.id_apply] at h4 ⊢
        rw [h1, h4, Pi.smul_apply, h2, fiberedOpRaw_eq_of_mem A hfm,
          fiberedOpRaw_eq_of_mem A hcfm]
        have hsub : (⟨((c • f : fiberedOpDomain μ A) : Lp H' 2 μ) m, hcfm⟩ : (A m).domain) =
            c • ⟨(f : Lp H' 2 μ) m, hfm⟩ :=
          Subtype.ext (by simp only [Submodule.coe_smul, h3, Pi.smul_apply])
        rw [hsub, LinearPMap.map_smul]) }

/-- The domain of `fiberedOp μ A` is definitionally `fiberedOpDomain μ A`. -/
theorem fiberedOp_domain (μ : Measure M) (A : M → H' →ₗ.[ℂ] H') :
    (fiberedOp μ A).domain = fiberedOpDomain μ A := (rfl)

/-- Membership in `(fiberedOp μ A).domain`. -/
@[simp] theorem mem_fiberedOp_domain_iff (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (f : Lp H' 2 μ) :
    f ∈ (fiberedOp μ A).domain ↔
      (∀ᵐ m ∂μ, (f : M → H') m ∈ (A m).domain) ∧
      MemLp (fun m : M ↦ (by
        classical
        exact if h : (f : M → H') m ∈ (A m).domain then
            A m ⟨(f : M → H') m, h⟩ else 0 : H')) 2 μ := (Iff.rfl)

/-- Pointwise almost-everywhere action of `fiberedOp μ A`. -/
theorem fiberedOp_apply_ae (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (f : (fiberedOp μ A).domain) :
    ⇑(fiberedOp μ A f) =ᵐ[μ] fun m : M ↦ (by
      classical
      exact if h : ((f : Lp H' 2 μ) : M → H') m ∈ (A m).domain then
          A m ⟨((f : Lp H' 2 μ) : M → H') m, h⟩ else 0 : H') :=
  f.property.2.coeFn_toLp

/-- Pointwise almost-everywhere domain membership and action of `fiberedOp μ A`. -/
theorem fiberedOp_apply_ae_mem (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (f : (fiberedOp μ A).domain) :
    ∀ᵐ m ∂μ, ∃ h : ((f : Lp H' 2 μ) : M → H') m ∈ (A m).domain,
      (fiberedOp μ A f : M → H') m = A m ⟨((f : Lp H' 2 μ) : M → H') m, h⟩ := by
  filter_upwards [f.property.1, fiberedOp_apply_ae μ A f] with m hmem hval
  refine ⟨hmem, ?_⟩
  rw [hval]
  exact fiberedOpRaw_eq_of_mem A hmem

end FiberedOperator

section SelfAdjointAndResolvent

variable {M H' : Type*} [MeasurableSpace M]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Formal symmetry of `fiberedOp μ A` when the fibers `A m` are formally self-adjoint
`μ`-almost everywhere. -/
theorem isFormalAdjoint_fiberedOp (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, (A m).IsFormalAdjoint (A m)) :
    (fiberedOp μ A).IsFormalAdjoint (fiberedOp μ A) := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA, fiberedOp_apply_ae_mem μ A f, fiberedOp_apply_ae_mem μ A g] with
    m hm ⟨hf, hfeq⟩ ⟨hg, hgeq⟩
  rw [hfeq, hgeq]
  exact hm ⟨_, hf⟩ ⟨_, hg⟩

variable [CompleteSpace H']

omit [CompleteSpace H'] in
private lemma isResolventAt_fiberedOp_of_ae_resolvent (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (z : ℂ) (R : Lp H' 2 μ →L[ℂ] Lp H' 2 μ)
    (hzm : ∀ᵐ m ∂μ, z ∈ (A m).continuousResolventSet)
    (hR : ∀ g : Lp H' 2 μ, ⇑(R g) =ᵐ[μ] fun m ↦ (A m).resolvent z ((g : M → H') m)) :
    LinearPMap.IsResolventAt (fiberedOp μ A) z R := by
  have hmem (g : Lp H' 2 μ) : R g ∈ (fiberedOp μ A).domain := by
    rw [mem_fiberedOp_domain_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hzm, hR g] with m hz hRm
      rw [hRm]
      exact LinearPMap.resolvent_mem_domain hz _
    · refine ((Lp.memLp (z • R g - g)).ae_eq ?_)
      filter_upwards [hzm, hR g, Lp.coeFn_sub (z • R g) g, Lp.coeFn_smul z (R g)]
        with m hz hRm hsub hsm
      have hdom : (R g : M → H') m ∈ (A m).domain := by
        rw [hRm]; exact LinearPMap.resolvent_mem_domain hz _
      change _ = fiberedOpRaw A (R g : M → H') m
      rw [fiberedOpRaw_eq_of_mem A hdom, hsub, Pi.sub_apply, hsm, Pi.smul_apply]
      have hsub_dom : (⟨(R g : M → H') m, hdom⟩ : (A m).domain) =
          ⟨(A m).resolvent z ((g : M → H') m), LinearPMap.resolvent_mem_domain hz _⟩ :=
        Subtype.ext hRm
      rw [hsub_dom]
      have hs := LinearPMap.smul_sub_apply_resolvent hz ((g : M → H') m)
      rw [hRm]
      exact sub_eq_of_eq_add ((eq_add_of_sub_eq hs).trans (add_comm _ _))
  refine ⟨hmem, fun g ↦ Lp.ext ?_, fun f ↦ Lp.ext ?_⟩
  · filter_upwards [hzm, Lp.coeFn_sub (z • R g) (fiberedOp μ A ⟨R g, hmem g⟩),
      Lp.coeFn_smul z (R g), hR g, fiberedOp_apply_ae μ A ⟨R g, hmem g⟩]
      with m hz hsub hsm hRm hAop
    have hdom : (R g : M → H') m ∈ (A m).domain := by
      rw [hRm]; exact LinearPMap.resolvent_mem_domain hz _
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hAop]
    change z • (R g : M → H') m - fiberedOpRaw A (R g : M → H') m = (g : M → H') m
    rw [fiberedOpRaw_eq_of_mem A hdom]
    have hsub_dom : (⟨(R g : M → H') m, hdom⟩ : (A m).domain) =
        ⟨(A m).resolvent z ((g : M → H') m), LinearPMap.resolvent_mem_domain hz _⟩ :=
      Subtype.ext hRm
    rw [hsub_dom, hRm]
    exact LinearPMap.smul_sub_apply_resolvent hz ((g : M → H') m)
  · filter_upwards [hzm, hR (z • (f : Lp H' 2 μ) - fiberedOp μ A f),
      Lp.coeFn_sub (z • (f : Lp H' 2 μ)) (fiberedOp μ A f), Lp.coeFn_smul z (f : Lp H' 2 μ),
      fiberedOp_apply_ae_mem μ A f] with m hz hRm hsub hsm ⟨hfm, hfeq⟩
    rw [hRm, hsub, Pi.sub_apply, hsm, Pi.smul_apply, hfeq]
    exact LinearPMap.resolvent_smul_sub_apply hz ⟨((f : Lp H' 2 μ) : M → H') m, hfm⟩

private def fiberedResolventCandidate (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m)) {z : ℂ} (hz : z.im ≠ 0)
    (hres : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent z v) μ) :
    Lp H' 2 μ →L[ℂ] Lp H' 2 μ :=
  let T : M → H' →L[ℂ] H' := fun m ↦ (A m).resolvent z
  have hnorm : ∀ᵐ m ∂μ, ‖T m‖ ≤ |z.im|⁻¹ :=
    hA.mono fun m hm ↦ hm.norm_resolvent_le (by simpa using hz)
  fiberedBoundedCLM μ T |z.im|⁻¹ (inv_nonneg.2 (abs_nonneg _)) hnorm hres

private lemma coeFn_fiberedResolventCandidate (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m)) {z : ℂ} (hz : z.im ≠ 0)
    (hres : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent z v) μ)
    (g : Lp H' 2 μ) :
    ⇑(fiberedResolventCandidate μ A hA hz hres g) =ᵐ[μ]
      fun m ↦ (A m).resolvent z ((g : M → H') m) :=
  coeFn_fiberedBoundedCLM μ (fun m ↦ (A m).resolvent z) |z.im|⁻¹ (inv_nonneg.2 (abs_nonneg _))
    (hA.mono fun _ hm ↦ hm.norm_resolvent_le (by simpa using hz)) hres g

private lemma isResolventAt_fiberedResolventCandidate (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m)) {z : ℂ} (hz : z.im ≠ 0)
    (hres : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent z v) μ) :
    LinearPMap.IsResolventAt (fiberedOp μ A) z
      (fiberedResolventCandidate μ A hA hz hres) :=
  isResolventAt_fiberedOp_of_ae_resolvent μ A z (fiberedResolventCandidate μ A hA hz hres)
    (hA.mono fun _ hm ↦ hm.mem_continuousResolventSet_of_im_ne_zero (by simpa using hz))
    (coeFn_fiberedResolventCandidate μ A hA hz hres)

/-- Every nonreal scalar `z` lies in `(fiberedOp μ A).continuousResolventSet` when `A m` is
self-adjoint `μ`-a.e. and `(A ·).resolvent z v` is `μ`-a.e. strongly measurable for every `v`. -/
theorem mem_continuousResolventSet_fiberedOp_of_im_ne_zero (μ : Measure M)
    (A : M → H' →ₗ.[ℂ] H') (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m)) {z : ℂ} (hz : z.im ≠ 0)
    (hres : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent z v) μ) :
    z ∈ (fiberedOp μ A).continuousResolventSet :=
  (isResolventAt_fiberedResolventCandidate μ A hA hz hres).mem_continuousResolventSet

/-- Explicit almost-everywhere resolvent formula for `fiberedOp μ A` at nonreal `z`. -/
theorem resolvent_fiberedOp_apply_ae (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m)) {z : ℂ} (hz : z.im ≠ 0)
    (hres : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent z v) μ)
    (g : Lp H' 2 μ) :
    ⇑((fiberedOp μ A).resolvent z g) =ᵐ[μ] fun m ↦ (A m).resolvent z ((g : M → H') m) := by
  have heq : (fiberedOp μ A).resolvent z = fiberedResolventCandidate μ A hA hz hres :=
    LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_fiberedResolventCandidate μ A hA hz hres)
  rw [heq]
  exact coeFn_fiberedResolventCandidate μ A hA hz hres g

private lemma neg_I_im_ne_zero_op : (-Complex.I).im ≠ 0 := by simp

private lemma I_im_ne_zero_op : (Complex.I).im ≠ 0 := by simp

private lemma surjective_add_I_fiberedOp (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ) :
    ∀ φ : Lp H' 2 μ, ∃ ψ : (fiberedOp μ A).domain,
      fiberedOp μ A ψ + Complex.I • (ψ : Lp H' 2 μ) = φ := by
  intro φ
  have hres := isResolventAt_fiberedResolventCandidate μ A hA neg_I_im_ne_zero_op hresNegI
  set R := fiberedResolventCandidate μ A hA neg_I_im_ne_zero_op hresNegI
  refine ⟨⟨R (-φ), hres.mem_domain (-φ)⟩, ?_⟩
  have hs := hres.smul_sub_apply (-φ)
  linear_combination (norm := module) -hs

private lemma surjective_sub_I_fiberedOp (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ) :
    ∀ φ : Lp H' 2 μ, ∃ ψ : (fiberedOp μ A).domain,
      fiberedOp μ A ψ - Complex.I • (ψ : Lp H' 2 μ) = φ := by
  intro φ
  have hres := isResolventAt_fiberedResolventCandidate μ A hA I_im_ne_zero_op hresI
  set R := fiberedResolventCandidate μ A hA I_im_ne_zero_op hresI
  refine ⟨⟨R (-φ), hres.mem_domain (-φ)⟩, ?_⟩
  have hs := hres.smul_sub_apply (-φ)
  linear_combination (norm := module) -hs

private lemma dense_domain_of_surjective_add_I {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (B : E →ₗ.[ℂ] E) (hsym : B.IsFormalAdjoint B)
    (hplus : ∀ φ : E, ∃ ψ : B.domain, B ψ + Complex.I • (ψ : E) = φ) :
    Dense (B.domain : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨ψ, hψ⟩ := hplus w
  have him := congrArg RCLike.im (Submodule.inner_right_of_mem_orthogonal ψ.property hw)
  rw [← hψ, inner_add_right, inner_smul_right, _root_.map_add, hsym.im_inner_self_apply ψ,
    zero_add, _root_.map_zero] at him
  have hre : RCLike.re (inner ℂ (ψ : E) (ψ : E)) = 0 := by
    simpa [RCLike.im_eq_complex_im, RCLike.re_eq_complex_re, Complex.mul_im] using him
  rw [inner_self_eq_norm_sq] at hre
  have hψ0 : ψ = 0 := Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hre))
  simpa [hψ0] using hψ.symm

/-- Density of `(fiberedOp μ A).domain` in `Lp H' 2 μ` for arbitrary measures `μ`, when `A m`
is self-adjoint `μ`-a.e. and `(A ·).resolvent (-i) v` is `μ`-a.e. strongly measurable. -/
theorem dense_fiberedOp_domain (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ) :
    Dense ((fiberedOp μ A).domain : Set (Lp H' 2 μ)) :=
  dense_domain_of_surjective_add_I (fiberedOp μ A)
    (isFormalAdjoint_fiberedOp μ A (hA.mono fun _ hm ↦ hm.isFormalAdjoint))
    (surjective_add_I_fiberedOp μ A hA hresNegI)

/-- **Self-adjointness of constant-fiber direct integral operators** (arbitrary measure `μ`):
when `A m` is self-adjoint `μ`-a.e. and `(A ·).resolvent (±i) v` is `μ`-a.e. strongly measurable
for every `v : H'`, `fiberedOp μ A` is self-adjoint on `Lp H' 2 μ`. -/
theorem isSelfAdjoint_fiberedOp (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ) :
    IsSelfAdjoint (fiberedOp μ A) :=
  LinearPMap.isSelfAdjoint_of_surjective_addSub (fiberedOp μ A)
    (isFormalAdjoint_fiberedOp μ A (hA.mono fun _ hm ↦ hm.isFormalAdjoint))
    (surjective_add_I_fiberedOp μ A hA hresNegI)
    (surjective_sub_I_fiberedOp μ A hA hresI)

end SelfAdjointAndResolvent

section SpectralPVMAndMeasurability

variable {M H' : Type*} [MeasurableSpace M]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private def diracZeroPVM : ProjValMeasure ℝ H' where
  proj B _ := by classical exact if (0 : ℝ) ∈ B then 1 else 0
  diag ξ := (‖ξ‖ₑ ^ 2) • Measure.dirac 0
  diag_finite ξ := ⟨by simp⟩
  inner_proj B hB ξ := by
    classical
    by_cases h0 : (0 : ℝ) ∈ B
    · simp [h0, inner_self_eq_norm_sq_to_K, Measure.dirac_apply' _ hB,
        ENNReal.toReal_pow, toReal_eNorm]
    · simp [h0, Measure.dirac_apply' _ hB]
  proj_univ := by
    classical
    simp only [mem_univ, ↓reduceIte]
    rfl
  proj_inter B₁ B₂ _ _ := by
    classical
    by_cases h1 : (0 : ℝ) ∈ B₁ <;> by_cases h2 : (0 : ℝ) ∈ B₂ <;> simp [h1, h2]

/-- Auxiliary PVM family equal to `(A m).realSpectralPVM` wherever `A m` is self-adjoint, and the
Dirac PVM at `0` elsewhere. -/
def realSpectralPVMFamily (A : M → H' →ₗ.[ℂ] H') (m : M) : ProjValMeasure ℝ H' := by
  classical
  exact if hm : IsSelfAdjoint (A m) then (A m).realSpectralPVM hm else diracZeroPVM

omit [MeasurableSpace M] in
/-- Definitional identification of `realSpectralPVMFamily` on self-adjoint fibers. -/
theorem realSpectralPVMFamily_eq_of_isSelfAdjoint (A : M → H' →ₗ.[ℂ] H')
    {m : M} (hm : IsSelfAdjoint (A m)) :
    realSpectralPVMFamily A m = (A m).realSpectralPVM hm := by
  classical
  dsimp [realSpectralPVMFamily]
  split_ifs
  rfl

private def cayleySphereFS (t : ℝ) : Metric.sphere (0 : ℂ) 1 :=
  ⟨LinearPMap.cayleyMap t, mem_sphere_zero_iff_norm.2 (LinearPMap.norm_cayleyMap t)⟩

private lemma continuous_cayleySphereFS : Continuous cayleySphereFS :=
  LinearPMap.continuous_cayleyMap.subtype_mk _

private lemma cayleyMap_cayleyInv_of_sphere (w : Metric.sphere (0 : ℂ) 1) (hw : (w : ℂ) ≠ 1) :
    LinearPMap.cayleyMap (LinearPMap.cayleyInv (w : ℂ)) = (w : ℂ) := by
  have hu : (w : ℂ) * star (w : ℂ) = 1 := by
    have hn : ‖(w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 w.property
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow,
      Complex.ofReal_one]
  set z := Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ))
  have hw0 : (w : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have h1w : 1 - (w : ℂ) ≠ 0 := sub_ne_zero.2 hw.symm
  have hconj : (starRingEnd ℂ) z = z := by
    simp only [z, map_div₀, map_mul, _root_.map_add, _root_.map_sub, map_one, Complex.conj_I]
    change (-Complex.I) * (1 + star (w : ℂ)) / (1 - star (w : ℂ)) =
      Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ))
    rw [eq_inv_of_mul_eq_one_right hu]
    have h1w' : 1 - (w : ℂ)⁻¹ ≠ 0 := fun h ↦ h1w <| by
      have : (w : ℂ) * (1 - (w : ℂ)⁻¹) = 0 := by rw [h, mul_zero]
      rw [mul_sub, mul_one, mul_inv_cancel₀ hw0] at this; linear_combination -this
    field_simp [h1w, h1w', hw0]; ring
  have hof : (LinearPMap.cayleyInv (w : ℂ) : ℂ) = z :=
    Complex.ext (by simp [LinearPMap.cayleyInv_def, z]) (by simp [Complex.conj_eq_iff_im.1 hconj])
  have hden : (LinearPMap.cayleyInv (w : ℂ) : ℂ) + Complex.I ≠ 0 :=
    fun h ↦ by simpa using congrArg Complex.im h
  rw [LinearPMap.cayleyMap_def, hof]
  dsimp [z]
  field_simp [h1w, by simpa [hof] using hden]; ring

private lemma borel_real_eq_generateFrom_Ioo :
    (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom {s : Set ℝ | ∃ a b : ℝ, s = Set.Ioo a b} := by
  have hIoo_meas (a b : ℝ) : MeasurableSet (Set.Ioo a b) := measurableSet_Ioo
  rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio]
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨a, rfl⟩
    let m : MeasurableSpace ℝ :=
      MeasurableSpace.generateFrom {s : Set ℝ | ∃ a b : ℝ, s = Set.Ioo a b}
    have hIoo (c d : ℝ) : MeasurableSet[m] (Set.Ioo c d) :=
      MeasurableSpace.measurableSet_generateFrom ⟨c, d, rfl⟩
    have hEq : Set.Iio a = ⋃ n : ℕ, Set.Ioo (a - (n + 1 : ℝ)) a := by
      ext t; constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_gt (a - t)
        exact mem_iUnion.2 ⟨n, by linarith, ht⟩
      · rintro ⟨_, ⟨n, rfl⟩, _, ht⟩; exact ht
    rw [hEq]
    exact MeasurableSet.iUnion fun n ↦ hIoo _ _
  · rintro _ ⟨a, b, rfl⟩
    convert hIoo_meas a b
    rw [← borel_eq_generateFrom_Iio, ← BorelSpace.measurable_eq]

private lemma isPiSystem_Ioo_real :
    IsPiSystem {s : Set ℝ | ∃ a b : ℝ, s = Set.Ioo a b} := by
  rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ _
  exact ⟨max a₁ a₂, min b₁ b₂, Set.Ioo_inter_Ioo⟩

/-- Measurability of the spectral projections of `realSpectralPVMFamily A` from `μ`-a.e.
self-adjointness and strong measurability of the resolvents at `±i`. -/
theorem aestronglyMeasurable_realSpectralPVMFamily_proj (μ : Measure M)
    (A : M → H' →ₗ.[ℂ] H') (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ) :
    ∀ (B : Set ℝ) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ (realSpectralPVMFamily A m).proj B hB v) μ := by
  set S1 := Metric.sphere (0 : ℂ) 1
  let P_c (m : M) : ProjValMeasure S1 H' :=
    (realSpectralPVMFamily A m).map cayleySphereFS continuous_cayleySphereFS.measurable
  let rNeg : BoundedBorelFunction ℝ :=
    resolventSymbol (-Complex.I) neg_I_im_ne_zero_op
  let zId : C(S1, ℂ) := ⟨fun w : S1 ↦ (w : ℂ), continuous_subtypeVal⟩
  have hS1_gen : ∀ v : H', AEStronglyMeasurable
      (fun m ↦ (P_c m).integral (BoundedBorelFunction.ofContinuousMap zId) v) μ := by
    intro v
    have hfun : BoundedBorelFunction.compStarAlgHom' cayleySphereFS
        continuous_cayleySphereFS.measurable (BoundedBorelFunction.ofContinuousMap zId) =
        1 + (2 * Complex.I) • rNeg := by
      ext t
      simpa [zId, cayleySphereFS, rNeg] using LinearPMap.cayleyMap_eq_one_add t
    have hae : (fun m ↦ (P_c m).integral (BoundedBorelFunction.ofContinuousMap zId) v) =ᵐ[μ]
        fun m ↦ v + (2 * Complex.I) • (A m).resolvent (-Complex.I) v := by
      filter_upwards [hA] with m hm
      rw [ProjValMeasure.integral_map, hfun, _root_.map_add, map_one, _root_.map_smul,
        realSpectralPVMFamily_eq_of_isSelfAdjoint A hm,
        ← LinearPMap.resolvent_eq_integral_realSpectralPVM hm neg_I_im_ne_zero_op]
      simp
    exact (aestronglyMeasurable_const.add ((hresNegI v).const_smul (2 * Complex.I))).congr hae.symm
  have hS1_star_gen : ∀ v : H', AEStronglyMeasurable
      (fun m ↦ (P_c m).integral (BoundedBorelFunction.ofContinuousMap (star zId)) v) μ := by
    intro v
    have hfun : BoundedBorelFunction.compStarAlgHom' cayleySphereFS
        continuous_cayleySphereFS.measurable (BoundedBorelFunction.ofContinuousMap zId) =
        1 + (2 * Complex.I) • rNeg := by
      ext t
      simpa [zId, cayleySphereFS, rNeg] using LinearPMap.cayleyMap_eq_one_add t
    have hae :
        (fun m ↦ (P_c m).integral (BoundedBorelFunction.ofContinuousMap (star zId)) v) =ᵐ[μ]
        fun m ↦ v - (2 * Complex.I) • (A m).resolvent Complex.I v := by
      filter_upwards [hA] with m hm
      rw [map_star, map_star, ProjValMeasure.integral_map, hfun,
        _root_.map_add, map_one, _root_.map_smul,
        realSpectralPVMFamily_eq_of_isSelfAdjoint A hm,
        ← LinearPMap.resolvent_eq_integral_realSpectralPVM hm neg_I_im_ne_zero_op]
      have hstar : star ((A m).resolvent (-Complex.I)) = (A m).resolvent Complex.I := by
        rw [ContinuousLinearMap.star_eq_adjoint,
          hm.adjoint_resolvent hm.neg_I_mem_continuousResolventSet]
        simp
      have hconj : star (2 * Complex.I) = -(2 * Complex.I) := by simp
      simp [star_add, star_smul, hstar, hconj, sub_eq_add_neg]
    exact (aestronglyMeasurable_const.sub ((hresI v).const_smul (2 * Complex.I))).congr hae.symm
  let S : StarSubalgebra ℂ C(S1, ℂ) :=
    { carrier := {f : C(S1, ℂ) |
        (∀ v : H', AEStronglyMeasurable
          (fun m ↦ (P_c m).integral (BoundedBorelFunction.ofContinuousMap f) v) μ) ∧
        (∀ v : H', AEStronglyMeasurable
          (fun m ↦ (P_c m).integral (BoundedBorelFunction.ofContinuousMap (star f)) v) μ)}
      zero_mem' := ⟨fun _ ↦ by simp [aestronglyMeasurable_const],
        fun _ ↦ by simp [aestronglyMeasurable_const]⟩
      one_mem' := ⟨fun _ ↦ by simp [aestronglyMeasurable_const],
        fun _ ↦ by simp [aestronglyMeasurable_const]⟩
      add_mem' := fun {f g} hf hg ↦ by
        refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
        · have h : AEStronglyMeasurable (fun m ↦
              (P_c m).integral (BoundedBorelFunction.ofContinuousMap f) v +
                (P_c m).integral (BoundedBorelFunction.ofContinuousMap g) v) μ :=
            (hf.1 v).add (hg.1 v)
          simpa only [map_add, add_apply] using h
        · have h : AEStronglyMeasurable (fun m ↦
              (P_c m).integral (BoundedBorelFunction.ofContinuousMap (star f)) v +
                (P_c m).integral (BoundedBorelFunction.ofContinuousMap (star g)) v) μ :=
            (hf.2 v).add (hg.2 v)
          simpa only [star_add, map_add, add_apply] using h
      mul_mem' := fun {f g} hf hg ↦ by
        refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
        · simp only [map_mul, mul_apply_eq_comp]
          exact aestronglyMeasurable_fibered_apply μ hf.1 (hg.1 v)
        · simp only [star_mul, map_mul, mul_apply_eq_comp]
          exact aestronglyMeasurable_fibered_apply μ hg.2 (hf.2 v)
      algebraMap_mem' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Set.mem_ofPred_eq]
        refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
        · simpa only [map_smul, map_one, smul_apply, one_apply_eq_self] using
            aestronglyMeasurable_const
        · simpa only [star_smul, star_one, map_smul, map_one, smul_apply, one_apply_eq_self]
            using aestronglyMeasurable_const
      star_mem' := fun {f} hf ↦ ⟨hf.2, by simpa only [star_star] using hf.1⟩ }
  have hS_closed : _root_.IsClosed (S : Set C(S1, ℂ)) := by
    refine IsSeqClosed.isClosed fun f_seq f hf_seq hlim ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · have hseq (n : ℕ) : AEStronglyMeasurable
          (fun m ↦ (P_c m).integral (BoundedBorelFunction.ofContinuousMap (f_seq n)) v) μ :=
        (hf_seq n).1 v
      refine aestronglyMeasurable_of_tendsto_ae atTop hseq (Eventually.of_forall fun m ↦ ?_)
      have hnorm : Tendsto (fun n ↦
          ‖(P_c m).integral (BoundedBorelFunction.ofContinuousMap (f_seq n)) v -
            (P_c m).integral (BoundedBorelFunction.ofContinuousMap f) v‖) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun n ↦ ‖f_seq n - f‖ * ‖v‖)
          (fun n ↦ ?_) ?_
        · rw [← sub_apply, ← _root_.map_sub, ← _root_.map_sub]
          calc ‖(P_c m).integral (BoundedBorelFunction.ofContinuousMap (f_seq n - f)) v‖
              ≤ ‖(P_c m).integral (BoundedBorelFunction.ofContinuousMap (f_seq n - f))‖ *
                  ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖BoundedBorelFunction.ofContinuousMap (f_seq n - f)‖ * ‖v‖ :=
                mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ _)
                  (norm_nonneg _)
            _ = ‖f_seq n - f‖ * ‖v‖ := by
                rw [BoundedBorelFunction.norm_ofContinuousMap]
        · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim).mul_const ‖v‖
      exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm
    · have hseq (n : ℕ) : AEStronglyMeasurable
          (fun m ↦ (P_c m).integral
            (BoundedBorelFunction.ofContinuousMap (star (f_seq n))) v) μ :=
        (hf_seq n).2 v
      refine aestronglyMeasurable_of_tendsto_ae atTop hseq (Eventually.of_forall fun m ↦ ?_)
      have hlim_star : Tendsto (fun n ↦ star (f_seq n)) atTop (𝓝 (star f)) :=
        continuous_star.continuousAt.tendsto.comp hlim
      have hnorm : Tendsto (fun n ↦
          ‖(P_c m).integral (BoundedBorelFunction.ofContinuousMap (star (f_seq n))) v -
            (P_c m).integral (BoundedBorelFunction.ofContinuousMap (star f)) v‖) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (g := fun n ↦ ‖star (f_seq n) - star f‖ * ‖v‖) (fun n ↦ ?_) ?_
        · rw [← sub_apply, ← _root_.map_sub, ← _root_.map_sub]
          calc ‖(P_c m).integral
                  (BoundedBorelFunction.ofContinuousMap (star (f_seq n) - star f)) v‖
              ≤ ‖BoundedBorelFunction.ofContinuousMap (star (f_seq n) - star f)‖ * ‖v‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ _)
                    (norm_nonneg _))
            _ = ‖star (f_seq n) - star f‖ * ‖v‖ := by
                rw [BoundedBorelFunction.norm_ofContinuousMap]
        · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim_star).mul_const ‖v‖
      exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm
  have hS_top : S = ⊤ := SetLike.coe_injective <| by
    have hzId : zId ∈ S := ⟨hS1_gen, hS1_star_gen⟩
    have hcl := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S
      (fun w₁ w₂ hne ↦ ⟨zId, ⟨zId, hzId, rfl⟩, fun heq ↦ hne (Subtype.ext heq)⟩)
    simpa [hS_closed.closure_eq] using congrArg SetLike.coe hcl
  have hIoo : ∀ (a b : ℝ) (v : H'),
      AEStronglyMeasurable (fun m ↦ (realSpectralPVMFamily A m).proj (Set.Ioo a b)
        measurableSet_Ioo v) μ := by
    intro a b v
    let φ : ℕ → ℝ → ℝ := fun n t ↦ min 1 (max 0 (((n : ℝ) + 1) * min (t - a) (b - t)))
    have hφ_cont (n : ℕ) : Continuous (φ n) := by fun_prop
    have hφ_zero (n : ℕ) {t : ℝ} (ht : t ∉ Set.Ioo a b) : φ n t = 0 := by
      have hmin : min (t - a) (b - t) ≤ 0 := by
        simp only [Set.mem_Ioo, not_and, not_lt] at ht
        by_cases hta : a < t
        · exact min_le_of_right_le (sub_nonpos.2 (ht hta))
        · exact min_le_of_left_le (sub_nonpos.2 (not_lt.1 hta))
      have hmul : ((n : ℝ) + 1) * min (t - a) (b - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin
      simp [φ, max_eq_left hmul]
    have hφ_bdd (n : ℕ) (t : ℝ) : 0 ≤ φ n t ∧ φ n t ≤ 1 :=
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hφ_lim (t : ℝ) : Tendsto (fun n ↦ (φ n t : ℂ)) atTop
        (𝓝 ((Set.Ioo a b).indicator (1 : ℝ → ℂ) t)) := by
      by_cases ht : t ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem ht, Pi.one_apply]
        have hpos : 0 < min (t - a) (b - t) := lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)
        obtain ⟨N, hN⟩ := exists_nat_gt ((min (t - a) (b - t))⁻¹)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hn1 : 1 ≤ ((n : ℝ) + 1) * min (t - a) (b - t) := by
          have hlt : (min (t - a) (b - t))⁻¹ ≤ (n : ℝ) + 1 :=
            hN.le.trans (le_trans (Nat.cast_le.2 hn) (by linarith))
          calc (1 : ℝ) = (min (t - a) (b - t))⁻¹ * min (t - a) (b - t) :=
                (inv_mul_cancel₀ hpos.ne').symm
            _ ≤ ((n : ℝ) + 1) * min (t - a) (b - t) := by gcongr
        have hmax : max 0 (((n : ℝ) + 1) * min (t - a) (b - t)) =
            ((n : ℝ) + 1) * min (t - a) (b - t) := max_eq_right (zero_le_one.trans hn1)
        have hmin : φ n t = 1 := by
          dsimp [φ]; rw [hmax, min_eq_left hn1]
        rw [hmin, Complex.ofReal_one]
      · rw [Set.indicator_of_notMem ht]
        simp [hφ_zero _ ht]
    let oneS1 : S1 := ⟨1, mem_sphere_zero_iff_norm.2 norm_one⟩
    let K : Set S1 := cayleySphereFS '' Set.Icc a b
    have hK_closed : _root_.IsClosed K :=
      (isCompact_Icc.image continuous_cayleySphereFS).isClosed
    have h1_not_K : oneS1 ∉ K := by
      rintro ⟨t, _, ht⟩
      exact LinearPMap.cayleyMap_ne_one t (congrArg Subtype.val ht)
    let ψ_fun : ℕ → S1 → ℂ := fun n w ↦
      if (w : ℂ) = 1 then 0 else ((φ n (LinearPMap.cayleyInv (w : ℂ)) : ℝ) : ℂ)
    have hψ_cont (n : ℕ) : Continuous (ψ_fun n) := by
      rw [continuous_iff_continuousAt]
      intro w
      by_cases hw : (w : ℂ) = 1
      · have hw_eq : w = oneS1 := Subtype.ext hw
        rw [hw_eq]
        refine ContinuousAt.congr (f := fun _ : S1 ↦ (0 : ℂ)) continuousAt_const ?_
        filter_upwards [hK_closed.isOpen_compl.mem_nhds h1_not_K] with u hu
        dsimp [ψ_fun]
        split_ifs with hu1
        · rfl
        · have hnot_icc : LinearPMap.cayleyInv (u : ℂ) ∉ Set.Icc a b := by
            intro hicc
            apply hu
            refine ⟨LinearPMap.cayleyInv (u : ℂ), hicc, Subtype.ext ?_⟩
            exact cayleyMap_cayleyInv_of_sphere u hu1
          have hnot_ioo : LinearPMap.cayleyInv (u : ℂ) ∉ Set.Ioo a b :=
            fun h ↦ hnot_icc (Set.Ioo_subset_Icc_self h)
          rw [hφ_zero n hnot_ioo, Complex.ofReal_zero]
      · have hne_open : IsOpen {u : S1 | (u : ℂ) ≠ 1} := isOpen_ne.preimage continuous_subtypeVal
        refine ContinuousAt.congr
          (f := fun u : S1 ↦ ((φ n (LinearPMap.cayleyInv (u : ℂ)) : ℝ) : ℂ)) ?_
          (Filter.eventually_of_mem (hne_open.mem_nhds hw) fun u hu ↦ ?_)
        · have hinv_cont : ContinuousAt (fun u : S1 ↦ LinearPMap.cayleyInv (u : ℂ)) w := by
            simp only [LinearPMap.cayleyInv_def]
            refine Complex.continuous_re.continuousAt.comp ?_
            exact ContinuousAt.div
              (continuous_const.mul (continuous_const.add continuous_subtypeVal)).continuousAt
              (continuous_const.sub continuous_subtypeVal).continuousAt
              (sub_ne_zero.2 (Ne.symm hw))
          exact (Complex.continuous_ofReal.comp (hφ_cont n)).continuousAt.comp hinv_cont
        · symm
          dsimp [ψ_fun]
          by_cases h' : (u : ℂ) = 1
          · exact absurd h' hu
          · simp [h']
    let ψ : ℕ → C(S1, ℂ) := fun n ↦ ⟨ψ_fun n, hψ_cont n⟩
    have hψ_meas (n : ℕ) : AEStronglyMeasurable
        (fun m ↦ (P_c m).integral (BoundedBorelFunction.ofContinuousMap (ψ n)) v) μ := by
      have hmem : ψ n ∈ S := by rw [hS_top]; trivial
      exact hmem.1 v
    let g_seq (n : ℕ) : BoundedBorelFunction ℝ :=
      BoundedBorelFunction.ofFunction (fun t : ℝ ↦ (φ n t : ℂ))
        (Complex.continuous_ofReal.comp (hφ_cont n)).measurable
        ⟨1, zero_le_one, fun t ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (hφ_bdd n t).1]
          exact (hφ_bdd n t).2⟩
    have hcomp_eq (n : ℕ) :
        BoundedBorelFunction.compStarAlgHom' cayleySphereFS continuous_cayleySphereFS.measurable
          (BoundedBorelFunction.ofContinuousMap (ψ n)) = g_seq n := by
      ext t
      simp [ψ, ψ_fun, g_seq, cayleySphereFS, LinearPMap.cayleyMap_ne_one t,
        LinearPMap.cayleyInv_cayleyMap]
    have hP_seq (n : ℕ) : AEStronglyMeasurable
        (fun m ↦ (realSpectralPVMFamily A m).integral (g_seq n) v) μ := by
      simpa only [P_c, ProjValMeasure.integral_map, hcomp_eq] using hψ_meas n
    refine aestronglyMeasurable_of_tendsto_ae atTop hP_seq (Eventually.of_forall fun m ↦ ?_)
    have hlim_m :=
      (realSpectralPVMFamily A m).tendsto_integral_apply_filter_of_dominated_convergence
        (M := 1) (F := g_seq)
        (f := BoundedBorelFunction.indicator (Set.Ioo a b) measurableSet_Ioo 1) v
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun t ↦ by
          simp only [g_seq, BoundedBorelFunction.ofFunction_apply, Complex.norm_real,
            Real.norm_of_nonneg (hφ_bdd n t).1]
          exact (hφ_bdd n t).2)
        (Eventually.of_forall fun t ↦ by
          simpa [g_seq, BoundedBorelFunction.indicator_apply] using hφ_lim t)
    simpa [ProjValMeasure.integral_indicator] using hlim_m
  intro B hB v
  revert v
  refine MeasurableSpace.induction_on_inter borel_real_eq_generateFrom_Ioo isPiSystem_Ioo_real
    (fun v ↦ by simp [aestronglyMeasurable_const])
    (fun s hs v ↦ ?_)
    (fun s hs ih v ↦ ?_)
    (fun f hdisj hf ih v ↦ ?_)
    B hB
  · rcases hs with ⟨a, b, rfl⟩
    exact hIoo a b v
  · have hcompl : (fun m ↦ (realSpectralPVMFamily A m).proj sᶜ hs.compl v) =
        fun m ↦ v - (realSpectralPVMFamily A m).proj s hs v := by
      funext m
      rw [ProjValMeasure.proj_compl _ s hs, sub_apply, ContinuousLinearMap.id_apply]
    rw [hcompl]
    exact aestronglyMeasurable_const.sub (ih v)
  · have hsum (m : M) : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (realSpectralPVMFamily A m).proj (f k) (hf k) v) atTop
        (𝓝 ((realSpectralPVMFamily A m).proj (⋃ k, f k) (MeasurableSet.iUnion hf) v)) := by
      simpa only [Nat.Iio_eq_range, sum_apply] using
        (realSpectralPVMFamily A m).tendsto_sum_proj_of_pairwise_disjoint hf hdisj v
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ ?_) (Eventually.of_forall hsum)
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ih k v

/-- Measurability of the fiberwise spectral projections `(A m).realSpectralPVM (hA m)` from
`μ`-a.e. strong measurability of the resolvents at `±i`. -/
theorem aestronglyMeasurable_realSpectralPVM_proj (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ m, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ) :
    ∀ (B : Set ℝ) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ ((A m).realSpectralPVM (hA m)).proj B hB v) μ := by
  intro B hB v
  have h := aestronglyMeasurable_realSpectralPVMFamily_proj μ A
    (Eventually.of_forall hA) hresI hresNegI B hB v
  simpa only [realSpectralPVMFamily_eq_of_isSelfAdjoint A (hA _)] using h

private lemma aestronglyMeasurable_realSpectralPVMFamily_integral (μ : Measure M)
    (A : M → H' →ₗ.[ℂ] H') (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    (φ : BoundedBorelFunction ℝ) (v : H') :
    AEStronglyMeasurable (fun m ↦ (realSpectralPVMFamily A m).integral φ v) μ := by
  obtain ⟨s, -, hs_lim⟩ := TauCeti.BoundedBorelFunction.exists_seq_tendsto_ofSimpleFunc φ
  have hP := aestronglyMeasurable_realSpectralPVMFamily_proj μ A hA hresI hresNegI
  have hseq (n : ℕ) : AEStronglyMeasurable
      (fun m ↦ (realSpectralPVMFamily A m).integral
        (BoundedBorelFunction.ofSimpleFunc (s n)) v) μ := by
    have heq : (fun m ↦ (realSpectralPVMFamily A m).integral
        (BoundedBorelFunction.ofSimpleFunc (s n)) v) =
        fun m ↦ ∑ c ∈ (s n).range, c • (realSpectralPVMFamily A m).proj ((s n) ⁻¹' {c})
          ((s n).measurableSet_fiber c) v := by
      funext m
      rw [(realSpectralPVMFamily A m).integral_ofSimpleFunc]
      simp only [sum_apply, smul_apply]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun c _ ↦
      (hP ((s n) ⁻¹' {c}) ((s n).measurableSet_fiber c) v).const_smul c
  refine aestronglyMeasurable_of_tendsto_ae atTop hseq (Eventually.of_forall fun m ↦ ?_)
  exact (((ContinuousLinearMap.apply ℂ H' v).continuous.comp
    (realSpectralPVMFamily A m).continuous_integral).tendsto φ).comp hs_lim

/-- Propagation of resolvent measurability: if `A m` is self-adjoint `μ`-a.e. and
`(A ·).resolvent (±i) v` is `μ`-a.e. strongly measurable for every `v`, then `(A ·).resolvent z v`
is `μ`-a.e. strongly measurable for every nonreal `z : ℂ`. -/
theorem aestronglyMeasurable_resolvent_of_im_ne_zero (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    {z : ℂ} (hz : z.im ≠ 0) (v : H') :
    AEStronglyMeasurable (fun m ↦ (A m).resolvent z v) μ := by
  have hint := aestronglyMeasurable_realSpectralPVMFamily_integral μ A hA hresI hresNegI
    (resolventSymbol z hz) v
  refine hint.congr ?_
  filter_upwards [hA] with m hm
  rw [realSpectralPVMFamily_eq_of_isSelfAdjoint A hm,
    ← LinearPMap.resolvent_eq_integral_realSpectralPVM hm hz]

/-- **Spectral PVM of a fibered self-adjoint operator** (`μ`-almost-everywhere form). -/
theorem realSpectralPVM_fiberedOp_ae (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    (hFA : IsSelfAdjoint (fiberedOp μ A)) :
    (fiberedOp μ A).realSpectralPVM hFA =
      fiberedPVM μ (realSpectralPVMFamily A)
        (aestronglyMeasurable_realSpectralPVMFamily_proj μ A hA hresI hresNegI) := by
  symm
  refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent hFA (hz := neg_I_im_ne_zero_op) ?_
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_fiberedPVM_integral μ (realSpectralPVMFamily A)
      (aestronglyMeasurable_realSpectralPVMFamily_proj μ A hA hresI hresNegI)
      (resolventSymbol (-Complex.I) neg_I_im_ne_zero_op) f,
    hA,
    resolvent_fiberedOp_apply_ae μ A hA neg_I_im_ne_zero_op hresNegI f] with m h1 hm h3
  rw [h1, h3, realSpectralPVMFamily_eq_of_isSelfAdjoint A hm,
    ← LinearPMap.resolvent_eq_integral_realSpectralPVM hm neg_I_im_ne_zero_op]

/-- **Spectral PVM of a fibered self-adjoint operator**: when every `A m` is self-adjoint and the
resolvents at `±i` are `μ`-a.e. strongly measurable, the spectral PVM of `fiberedOp μ A` is the
fibered PVM of `(A m).realSpectralPVM`. -/
theorem realSpectralPVM_fiberedOp (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ m, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    (hP : ∀ (B : Set ℝ) (hB : MeasurableSet B) (v : H'),
      AEStronglyMeasurable (fun m ↦ ((A m).realSpectralPVM (hA m)).proj B hB v) μ)
    (hFA : IsSelfAdjoint (fiberedOp μ A)) :
    (fiberedOp μ A).realSpectralPVM hFA =
      fiberedPVM μ (fun m ↦ (A m).realSpectralPVM (hA m)) hP := by
  rw [realSpectralPVM_fiberedOp_ae μ A (Eventually.of_forall hA) hresI hresNegI hFA]
  exact fiberedPVM_congr_ae μ _ hP (Eventually.of_forall fun m ↦
    realSpectralPVMFamily_eq_of_isSelfAdjoint A (hA m))

end SpectralPVMAndMeasurability

section SpectrumAndEigenvalues

variable {M H' : Type*} [MeasurableSpace M]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private lemma isResolventAt_fiberedOp_of_null_ball (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    (r : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hnull : μ {m | ((A m).spectrum ∩ Metric.ball (r : ℂ) ε).Nonempty} = 0) :
    ∃ R : Lp H' 2 μ →L[ℂ] Lp H' 2 μ,
      LinearPMap.IsResolventAt (fiberedOp μ A) (r : ℂ) R ∧
      ∀ g : Lp H' 2 μ, ⇑(R g) =ᵐ[μ] fun m ↦ (A m).resolvent (r : ℂ) ((g : M → H') m) := by
  set φ := LinearPMap.resolventOutsideBallSymbol r hε
  let T : M → H' →L[ℂ] H' := fun m ↦ (realSpectralPVMFamily A m).integral φ
  have hnorm : ∀ᵐ m ∂μ, ‖T m‖ ≤ ε⁻¹ := Eventually.of_forall fun m ↦ by
    refine (realSpectralPVMFamily A m).norm_integral_le (M := ε⁻¹) (inv_nonneg.2 hε.le) fun t ↦ ?_
    rw [LinearPMap.resolventOutsideBallSymbol_apply]
    classical
    by_cases ht : t ∈ Metric.ball r ε
    · simp [ht, inv_nonneg.2 hε.le]
    · simp only [ht, ↓reduceIte, norm_inv]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact inv_anti₀ hε (not_lt.mp (by simpa [Real.dist_eq] using ht))
  have hT : ∀ v : H', AEStronglyMeasurable (fun m ↦ T m v) μ :=
    aestronglyMeasurable_realSpectralPVMFamily_integral μ A hA hresI hresNegI φ
  let R := fiberedBoundedCLM μ T ε⁻¹ (inv_nonneg.2 hε.le) hnorm hT
  have hdisj_ae : ∀ᵐ m ∂μ, Disjoint (Metric.ball r ε) (Complex.ofReal ⁻¹' (A m).spectrum) := by
    have hnot : ∀ᵐ m ∂μ, ¬ ((A m).spectrum ∩ Metric.ball (r : ℂ) ε).Nonempty := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [hA, hnot] with m _ hnot_m
    rw [Set.disjoint_left]
    intro t ht htspec
    apply hnot_m
    refine ⟨(t : ℂ), htspec, ?_⟩
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hzm_ae : ∀ᵐ m ∂μ, (r : ℂ) ∈ (A m).continuousResolventSet := by
    filter_upwards [hA, hdisj_ae] with m hm hdisj
    exact (LinearPMap.isResolventAt_integral_of_disjoint_ball hm r hε
      hdisj).mem_continuousResolventSet
  have hres_ae (g : Lp H' 2 μ) :
      ⇑(R g) =ᵐ[μ] fun m ↦ (A m).resolvent (r : ℂ) ((g : M → H') m) := by
    filter_upwards [coeFn_fiberedBoundedCLM μ T ε⁻¹ (inv_nonneg.2 hε.le) hnorm hT g,
      hA, hdisj_ae] with m hRm hm hdisj
    have hresAt := LinearPMap.isResolventAt_integral_of_disjoint_ball hm r hε hdisj
    have hReq := LinearPMap.resolvent_eq_of_isResolventAt hresAt
    rw [hRm]
    dsimp [T]
    rw [realSpectralPVMFamily_eq_of_isSelfAdjoint A hm, ← hReq]
  exact ⟨R, isResolventAt_fiberedOp_of_ae_resolvent μ A (r : ℂ) R hzm_ae hres_ae, hres_ae⟩

private lemma exists_nonzero_fibered_vector_of_proj_ne_zero
    [TopologicalSpace.SeparableSpace H'] (μ : Measure M) [SigmaFinite μ]
    (A : M → H' →ₗ.[ℂ] H') (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    {B : Set ℝ} (hB : MeasurableSet B)
    (hpos : μ {m | (realSpectralPVMFamily A m).proj B hB ≠ 0} ≠ 0) :
    ∃ (v₀ : H') (S : Set M) (hSm : MeasurableSet S) (hSfin : μ S ≠ ∞),
      ((fiberedPVM μ (realSpectralPVMFamily A)
        (aestronglyMeasurable_realSpectralPVMFamily_proj μ A hA hresI hresNegI)).proj B hB
        (indicatorConstLp 2 hSm hSfin v₀)) ≠ 0 := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H'
  let _ : Countable ↥D := hDc.to_subtype
  have hsub : {m | (realSpectralPVMFamily A m).proj B hB ≠ 0} ⊆
      ⋃ d : ↥D, {m | (realSpectralPVMFamily A m).proj B hB (d : H') ≠ 0} := by
    intro m hm
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot
    apply hm
    ext v
    have hEq : Set.EqOn ((realSpectralPVMFamily A m).proj B hB) 0 D := fun d hd ↦ hnot ⟨d, hd⟩
    exact (hEq.of_subset_closure ((realSpectralPVMFamily A m).proj B hB).continuous.continuousOn
      continuous_zero.continuousOn (Set.subset_univ D)
      (fun _ _ ↦ hDd.closure_eq.symm ▸ mem_univ _)) (mem_univ v)
  have hunion : μ (⋃ d : ↥D, {m | (realSpectralPVMFamily A m).proj B hB (d : H') ≠ 0}) ≠ 0 :=
    fun h0 ↦ hpos (measure_mono_null hsub h0)
  obtain ⟨⟨v₀, _⟩, hv₀⟩ := exists_measure_pos_of_not_measure_iUnion_null hunion
  let g : M → H' := fun m ↦ (realSpectralPVMFamily A m).proj B hB v₀
  have hg : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_realSpectralPVMFamily_proj μ A hA hresI hresNegI B hB v₀
  let g' := hg.mk g
  have hmeas_norm : Measurable fun m ↦ ‖g' m‖ := hg.stronglyMeasurable_mk.norm.measurable
  let E : Set M := {m | 0 < ‖g' m‖}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hmeas_norm
  have hE_ne : μ E ≠ 0 := by
    intro h0
    apply hv₀.ne'
    have hg'_zero : ∀ᵐ m ∂μ, g' m = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun m hm ↦ ?_) h0
      exact norm_pos_iff.mpr hm
    have hg_zero : ∀ᵐ m ∂μ, g m = 0 := by
      filter_upwards [hg.ae_eq_mk, hg'_zero] with m hm hgm
      exact hm.trans hgm
    simpa [ae_iff] using hg_zero
  have hE_union : E = ⋃ k : ℕ, E ∩ spanningSets μ k := by
    rw [← inter_iUnion, iUnion_spanningSets μ, inter_univ]
  have hspan_ne : μ (⋃ k : ℕ, E ∩ spanningSets μ k) ≠ 0 := hE_union ▸ hE_ne
  obtain ⟨k, hk⟩ := exists_measure_pos_of_not_measure_iUnion_null hspan_ne
  let S : Set M := E ∩ spanningSets μ k
  have hSm : MeasurableSet S := hEm.inter (measurableSet_spanningSets μ k)
  have hSfin : μ S ≠ ∞ :=
    ne_top_of_le_ne_top (measure_spanningSets_lt_top μ k).ne (measure_mono inter_subset_right)
  let P_fib := fiberedPVM μ (realSpectralPVMFamily A)
    (aestronglyMeasurable_realSpectralPVMFamily_proj μ A hA hresI hresNegI)
  refine ⟨v₀, S, hSm, hSfin, fun hzero ↦ ?_⟩
  have hae0 : ⇑(P_fib.proj B hB (indicatorConstLp 2 hSm hSfin v₀)) =ᵐ[μ] 0 := by
    rw [hzero]; exact Lp.coeFn_zero H' 2 μ
  have hae_ind : ⇑(indicatorConstLp 2 hSm hSfin v₀) =ᵐ[μ] S.indicator (fun _ ↦ v₀) :=
    indicatorConstLp_coeFn
  have hae_proj : ⇑(P_fib.proj B hB (indicatorConstLp 2 hSm hSfin v₀)) =ᵐ[μ]
      fun m ↦ (realSpectralPVMFamily A m).proj B hB (S.indicator (fun _ ↦ v₀) m) := by
    filter_upwards [fiberedPVM_proj_apply_ae μ (realSpectralPVMFamily A) _ hB
        (indicatorConstLp 2 hSm hSfin v₀), hae_ind] with m h1 h2
    rw [h1, h2]
  have hS_null : μ S = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae0, hae_proj, hg.ae_eq_mk] with m h0 hpr hmk hmS
    have hmE : 0 < ‖g' m‖ := hmS.1
    have hg0 : g m = 0 := by
      have := hpr.symm.trans h0
      simpa [g, hmS] using this
    have : ‖g' m‖ = 0 := by dsimp [g']; rw [← hmk, hg0, norm_zero]
    linarith
  exact hk.ne' hS_null

/-- **Spectrum of a fibered self-adjoint operator**: under `[TopologicalSpace.SeparableSpace H']`
and `[SigmaFinite μ]`, `z` belongs to `(fiberedOp μ A).spectrum` if and only if for every
`ε > 0`, `{m | ((A m).spectrum ∩ Metric.ball z ε).Nonempty}` has nonzero `μ`-measure. -/
theorem mem_spectrum_fiberedOp_iff [TopologicalSpace.SeparableSpace H']
    (μ : Measure M) [SigmaFinite μ] (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    (z : ℂ) :
    z ∈ (fiberedOp μ A).spectrum ↔
      ∀ ε > 0, μ {m | ((A m).spectrum ∩ Metric.ball z ε).Nonempty} ≠ 0 := by
  have hFA : IsSelfAdjoint (fiberedOp μ A) := isSelfAdjoint_fiberedOp μ A hA hresI hresNegI
  constructor
  · intro hz ε hε
    by_contra hnull
    have him : z.im = 0 := hFA.spectrum_subset_im_eq_zero hz
    have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
    rw [← hzr] at hnull hz
    obtain ⟨R, hR, _⟩ := isResolventAt_fiberedOp_of_null_ball μ A hA hresI hresNegI z.re hε hnull
    exact ((fiberedOp μ A).mem_spectrum_iff _).mp hz hR.mem_continuousResolventSet
  · intro hpos
    have him : z.im = 0 := by
      by_contra hne
      let ε : ℝ := |z.im| / 2
      have hε : 0 < ε := by positivity
      have hzero : μ {m | ((A m).spectrum ∩ Metric.ball z ε).Nonempty} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hA] with m hm
        rintro ⟨w, hwspec, hwball⟩
        have hwim : w.im = 0 := hm.spectrum_subset_im_eq_zero hwspec
        have hdist : dist w z < ε := hwball
        have him_le : |z.im| ≤ dist w z := by
          rw [dist_comm, Complex.dist_eq]
          calc |z.im| = |(z - w).im| := by simp [hwim]
            _ ≤ ‖z - w‖ := Complex.abs_im_le_norm _
        have hzm_pos : 0 < |z.im| := abs_pos.2 hne
        dsimp [ε] at hdist
        linarith
      exact hpos ε hε hzero
    have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
    rw [← hzr] at hpos ⊢
    by_contra hnot
    rw [LinearPMap.mem_spectrum_iff, not_not] at hnot
    let M₀ : ℝ := ‖(fiberedOp μ A).resolvent (z.re : ℂ)‖ + 1
    have hM₀ : 0 < M₀ := by positivity
    let ε : ℝ := (2 * M₀)⁻¹
    have hε : 0 < ε := by positivity
    have hball_pos : μ {m | ((A m).spectrum ∩ Metric.ball (z.re : ℂ) ε).Nonempty} ≠ 0 :=
      hpos ε hε
    have hproj_pos : μ {m | (realSpectralPVMFamily A m).proj (Metric.ball z.re ε)
        measurableSet_ball ≠ 0} ≠ 0 := by
      intro h0
      apply hball_pos
      have hun : μ ({m | ¬ IsSelfAdjoint (A m)} ∪
          {m | (realSpectralPVMFamily A m).proj (Metric.ball z.re ε)
            measurableSet_ball ≠ 0}) = 0 :=
        measure_union_null (ae_iff.1 hA) h0
      refine measure_mono_null (fun m hm ↦ ?_) hun
      by_cases hAm : IsSelfAdjoint (A m)
      · right
        rw [mem_ofPred_eq, realSpectralPVMFamily_eq_of_isSelfAdjoint A hAm]
        refine LinearPMap.realSpectralPVM_proj_ne_zero_of_isOpen hAm Metric.isOpen_ball ?_
        obtain ⟨w, hwspec, hwball⟩ := hm
        have hwim : w.im = 0 := hAm.spectrum_subset_im_eq_zero hwspec
        have hwr : (w.re : ℂ) = w := Complex.ext rfl hwim.symm
        refine ⟨w.re, ?_, (by simpa [Set.mem_preimage, hwr] using hwspec)⟩
        rw [← hwr, Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] at hwball
        simpa [Metric.mem_ball, Real.dist_eq] using hwball
      · exact Set.mem_union_left _ hAm
    obtain ⟨v₀, S, hSm, hSfin, hf_ne⟩ := exists_nonzero_fibered_vector_of_proj_ne_zero
      μ A hA hresI hresNegI measurableSet_ball hproj_pos
    let P_fib := fiberedPVM μ (realSpectralPVMFamily A)
      (aestronglyMeasurable_realSpectralPVMFamily_proj μ A hA hresI hresNegI)
    let f : Lp H' 2 μ := P_fib.proj (Metric.ball z.re ε) measurableSet_ball
      (indicatorConstLp 2 hSm hSfin v₀)
    have hPeq : (fiberedOp μ A).realSpectralPVM hFA = P_fib :=
      realSpectralPVM_fiberedOp_ae μ A hA hresI hresNegI hFA
    have hf_dom : f ∈ (fiberedOp μ A).domain := by
      dsimp [f]; rw [← hPeq]
      exact LinearPMap.mem_domain_realSpectralPVM_ball hFA z.re ε _
    have hbound : ‖(z.re : ℂ) • f - fiberedOp μ A ⟨f, hf_dom⟩‖ ≤ ε * ‖f‖ := by
      have hloc := LinearPMap.norm_smul_sub_realSpectralPVM_ball_le hFA z.re hε.le
        (indicatorConstLp 2 hSm hSfin v₀)
      simpa only [f, ← hPeq] using hloc
    have hres_id : (fiberedOp μ A).resolvent (z.re : ℂ)
        ((z.re : ℂ) • f - fiberedOp μ A ⟨f, hf_dom⟩) = f :=
      LinearPMap.resolvent_smul_sub_apply hnot ⟨f, hf_dom⟩
    have hf_norm_le : ‖f‖ ≤ ‖(fiberedOp μ A).resolvent (z.re : ℂ)‖ * (ε * ‖f‖) := by
      calc ‖f‖ = ‖(fiberedOp μ A).resolvent (z.re : ℂ)
              ((z.re : ℂ) • f - fiberedOp μ A ⟨f, hf_dom⟩)‖ := by rw [hres_id]
        _ ≤ ‖(fiberedOp μ A).resolvent (z.re : ℂ)‖ *
              ‖(z.re : ℂ) • f - fiberedOp μ A ⟨f, hf_dom⟩‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(fiberedOp μ A).resolvent (z.re : ℂ)‖ * (ε * ‖f‖) :=
              mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    have hlt : ‖(fiberedOp μ A).resolvent (z.re : ℂ)‖ * ε < 1 := by
      calc ‖(fiberedOp μ A).resolvent (z.re : ℂ)‖ * ε < M₀ * (2 * M₀)⁻¹ := by
            gcongr; linarith
        _ = 1 / 2 := by field_simp [hM₀.ne']
        _ < 1 := by norm_num
    have hcontra : ‖f‖ < 1 * ‖f‖ := by
      calc ‖f‖ ≤ (‖(fiberedOp μ A).resolvent (z.re : ℂ)‖ * ε) * ‖f‖ := by
            simpa [mul_assoc] using hf_norm_le
        _ < 1 * ‖f‖ := mul_lt_mul_of_pos_right hlt hf_pos
    linarith

/-- Explicit almost-everywhere resolvent formula for `fiberedOp μ A` at any point `z` in its
resolvent set, assuming `[TopologicalSpace.SeparableSpace H']` and `[SigmaFinite μ]`. -/
theorem resolvent_fiberedOp_apply_ae_of_mem_continuousResolventSet
    [TopologicalSpace.SeparableSpace H'] (μ : Measure M) [SigmaFinite μ]
    (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    {z : ℂ} (hz : z ∈ (fiberedOp μ A).continuousResolventSet) (g : Lp H' 2 μ) :
    ⇑((fiberedOp μ A).resolvent z g) =ᵐ[μ] fun m ↦ (A m).resolvent z ((g : M → H') m) := by
  by_cases him : z.im ≠ 0
  · exact resolvent_fiberedOp_apply_ae μ A hA him
      (aestronglyMeasurable_resolvent_of_im_ne_zero μ A hA hresI hresNegI him) g
  · push Not at him
    have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
    have hnot : z ∉ (fiberedOp μ A).spectrum := by rwa [LinearPMap.mem_spectrum_iff, not_not]
    rw [mem_spectrum_fiberedOp_iff μ A hA hresI hresNegI z] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hnull⟩ := hnot
    rw [← hzr] at hnull ⊢
    obtain ⟨R, hR, hRae⟩ := isResolventAt_fiberedOp_of_null_ball μ A hA hresI hresNegI z.re hε hnull
    rw [LinearPMap.resolvent_eq_of_isResolventAt hR]
    exact hRae g

/-- **Eigenvalue lifting for fibered self-adjoint operators**: under
`[TopologicalSpace.SeparableSpace H']` and `[SigmaFinite μ]`, if `z : ℂ` is an eigenvalue of
`A m` on a set of positive `μ`-measure, then `z` is an eigenvalue of `fiberedOp μ A`. -/
theorem exists_eigenvector_fiberedOp_of_measure_pos
    [TopologicalSpace.SeparableSpace H'] (μ : Measure M) [SigmaFinite μ]
    (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    {z : ℂ} (hpos : μ {m | ∃ v : (A m).domain, (v : H') ≠ 0 ∧ A m v = z • (v : H')} ≠ 0) :
    ∃ f : (fiberedOp μ A).domain,
      (f : Lp H' 2 μ) ≠ 0 ∧ fiberedOp μ A f = z • (f : Lp H' 2 μ) := by
  have hFA : IsSelfAdjoint (fiberedOp μ A) := isSelfAdjoint_fiberedOp μ A hA hresI hresNegI
  have him : z.im = 0 := by
    by_contra hne
    apply hpos
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hA] with m hm
    rintro ⟨v, hv_ne, hv_eq⟩
    exact hv_ne (hm.isFormalAdjoint.eq_zero_of_apply_eq_smul (by simpa using hne) hv_eq)
  have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
  rw [← hzr] at hpos ⊢
  have hproj_pos : μ {m | (realSpectralPVMFamily A m).proj {z.re}
      (measurableSet_singleton z.re) ≠ 0} ≠ 0 := by
    intro h0
    apply hpos
    have hun : μ ({m | ¬ IsSelfAdjoint (A m)} ∪
        {m | (realSpectralPVMFamily A m).proj {z.re} (measurableSet_singleton z.re) ≠ 0}) = 0 :=
      measure_union_null (ae_iff.1 hA) h0
    refine measure_mono_null (fun m hm ↦ ?_) hun
    by_cases hAm : IsSelfAdjoint (A m)
    · right
      rw [mem_ofPred_eq, realSpectralPVMFamily_eq_of_isSelfAdjoint A hAm]
      obtain ⟨v, hv_ne, hv_eq⟩ := hm
      have hv_rng : (v : H') ∈
          (((A m).realSpectralPVM hAm).proj {z.re} (measurableSet_singleton z.re)).range :=
        (LinearPMap.mem_range_realSpectralPVM_singleton_iff hAm z.re (v : H')).2
          ⟨v.property, hv_eq⟩
      obtain ⟨u, hu⟩ := hv_rng
      intro hproj0
      rw [hproj0] at hu
      exact hv_ne (by simpa using hu.symm)
    · exact Set.mem_union_left _ hAm
  obtain ⟨v₀, S, hSm, hSfin, hf_ne⟩ := exists_nonzero_fibered_vector_of_proj_ne_zero
    μ A hA hresI hresNegI (measurableSet_singleton z.re) hproj_pos
  let P_fib := fiberedPVM μ (realSpectralPVMFamily A)
    (aestronglyMeasurable_realSpectralPVMFamily_proj μ A hA hresI hresNegI)
  let f : Lp H' 2 μ := P_fib.proj {z.re} (measurableSet_singleton z.re)
    (indicatorConstLp 2 hSm hSfin v₀)
  have hPeq : (fiberedOp μ A).realSpectralPVM hFA = P_fib :=
    realSpectralPVM_fiberedOp_ae μ A hA hresI hresNegI hFA
  have hf_rng : f ∈ (((fiberedOp μ A).realSpectralPVM hFA).proj {z.re}
      (measurableSet_singleton z.re)).range := by
    rw [hPeq]
    exact ⟨indicatorConstLp 2 hSm hSfin v₀, rfl⟩
  obtain ⟨hf_dom, hf_eq⟩ :=
    (LinearPMap.mem_range_realSpectralPVM_singleton_iff hFA z.re f).1 hf_rng
  exact ⟨⟨f, hf_dom⟩, hf_ne, hf_eq⟩

/-- **Spectral closure inclusion for direct integrals**: `(fiberedOp μ A).spectrum` is always
contained in the closure of the union of the fiber spectra `⋃ m, (A m).spectrum`. -/
theorem spectrum_fiberedOp_subset_closure_iUnion
    (μ : Measure M) (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ) :
    (fiberedOp μ A).spectrum ⊆ closure (⋃ m : M, (A m).spectrum) := by
  have hFA : IsSelfAdjoint (fiberedOp μ A) := isSelfAdjoint_fiberedOp μ A hA hresI hresNegI
  intro z hz
  by_contra hnot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hnot
  have hnull : μ {m | ((A m).spectrum ∩ Metric.ball (z.re : ℂ) ε).Nonempty} = 0 := by
    have him : z.im = 0 := hFA.spectrum_subset_im_eq_zero hz
    have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
    rw [hzr]
    have hemp : {m | ((A m).spectrum ∩ Metric.ball z ε).Nonempty} = ∅ := by
      ext m
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_nonempty_iff_eq_empty]
      rw [eq_empty_iff_forall_notMem]
      rintro w ⟨hw_spec, hw_ball⟩
      have hw_cl : w ∈ closure (⋃ k : M, (A k).spectrum) :=
        subset_closure (mem_iUnion.mpr ⟨m, hw_spec⟩)
      exact hball hw_ball hw_cl
    rw [hemp, measure_empty]
  have him : z.im = 0 := hFA.spectrum_subset_im_eq_zero hz
  have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
  obtain ⟨R, hR, _⟩ := isResolventAt_fiberedOp_of_null_ball μ A hA hresI hresNegI z.re hε hnull
  rw [hzr] at hR
  exact ((fiberedOp μ A).mem_spectrum_iff z).mp hz hR.mem_continuousResolventSet

/-- **Closed spectrum union equality**: if `⋃ m, (A m).spectrum ⊆ Complex.ofReal '' S` for a
closed real set `S : Set ℝ` and every `r ∈ S` belongs to `(A m).spectrum` on a set of positive
`μ`-measure, then `(fiberedOp μ A).spectrum = Complex.ofReal '' S`. -/
theorem spectrum_fiberedOp_eq_of_iUnion_eq [TopologicalSpace.SeparableSpace H']
    (μ : Measure M) [SigmaFinite μ] (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    {S : Set ℝ} (hS : IsClosed S)
    (hsub : (⋃ m : M, (A m).spectrum) ⊆ Complex.ofReal '' S)
    (hpos : ∀ r ∈ S, μ {m | (r : ℂ) ∈ (A m).spectrum} ≠ 0) :
    (fiberedOp μ A).spectrum = Complex.ofReal '' S := by
  have hclosed_img : IsClosed (Complex.ofReal '' S) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosed_iff_image_isClosed.mp hS
  refine Subset.antisymm ?_ ?_
  · refine (spectrum_fiberedOp_subset_closure_iUnion μ A hA hresI hresNegI).trans ?_
    exact closure_minimal hsub hclosed_img
  · rintro _ ⟨r, hr, rfl⟩
    rw [mem_spectrum_fiberedOp_iff μ A hA hresI hresNegI (r : ℂ)]
    intro ε hε
    refine fun h0 ↦ hpos r hr (measure_mono_null (fun m hm ↦ ?_) h0)
    exact ⟨(r : ℂ), hm, Metric.mem_ball_self hε⟩

/-- **Finite spectrum equality**: if `⋃ m, (A m).spectrum = Complex.ofReal '' (s : Set ℝ)` for a
finite real set `s : Finset ℝ` and every `E ∈ s` belongs to `(A m).spectrum` on a set of positive
`μ`-measure, then `(fiberedOp μ A).spectrum = Complex.ofReal '' (s : Set ℝ)`. -/
theorem spectrum_fiberedOp_eq_of_iUnion_eq_finset [TopologicalSpace.SeparableSpace H']
    (μ : Measure M) [SigmaFinite μ] (A : M → H' →ₗ.[ℂ] H')
    (hA : ∀ᵐ m ∂μ, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    (s : Finset ℝ) (hun : (⋃ m : M, (A m).spectrum) = Complex.ofReal '' (s : Set ℝ))
    (hpos : ∀ E ∈ s, μ {m | (E : ℂ) ∈ (A m).spectrum} ≠ 0) :
    (fiberedOp μ A).spectrum = Complex.ofReal '' (s : Set ℝ) :=
  spectrum_fiberedOp_eq_of_iUnion_eq μ A hA hresI hresNegI s.finite_toSet.isClosed hun.subset hpos

/-- **Preservation of local pure absolute continuity for direct integral operators**: if each
fiber `A m` has purely absolutely continuous spectral PVM on a Borel set `U ⊆ ℝ` for `μ`-a.e. `m`,
then `(fiberedOp μ A).realSpectralPVM hFA` is purely absolutely continuous on `U`. -/
theorem isPurelyAbsolutelyContinuousOn_realSpectralPVM_fiberedOp
    (μ : Measure M) (A : M → H' →ₗ.[ℂ] H') (hA : ∀ m, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    (hFA : IsSelfAdjoint (fiberedOp μ A)) {U : Set ℝ} (hU : MeasurableSet U)
    (hac : ∀ᵐ m ∂μ, ((A m).realSpectralPVM (hA m)).IsPurelyAbsolutelyContinuousOn U) :
    ((fiberedOp μ A).realSpectralPVM hFA).IsPurelyAbsolutelyContinuousOn U := by
  have hP := aestronglyMeasurable_realSpectralPVM_proj μ A hA hresI hresNegI
  rw [realSpectralPVM_fiberedOp μ A hA hresI hresNegI hP hFA]
  exact isPurelyAbsolutelyContinuousOn_fiberedPVM μ (fun m ↦ (A m).realSpectralPVM (hA m)) hP hU hac

/-- If `M` is compact and `Σ : M → TopologicalSpace.Closeds α` is continuous for the Hausdorff
extended metric on `TopologicalSpace.Closeds α`, then `⋃ m : M, (Σ m : Set α)` is closed. -/
theorem isClosed_iUnion_closeds_of_continuous {N α : Type*} [TopologicalSpace N] [CompactSpace N]
    [EMetricSpace α] (S : N → TopologicalSpace.Closeds α) (hcont : Continuous S) :
    IsClosed (⋃ m : N, (S m : Set α)) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  by_cases hN : IsEmpty N
  · simp [iUnion_of_empty] at hx
  rw [not_isEmpty_iff] at hN
  let f : N → ℝ≥0∞ := fun m ↦ Metric.infEDist x (S m : Set α)
  have hf_cont : Continuous f :=
    TopologicalSpace.Closeds.continuous_infEDist.comp (continuous_const.prodMk hcont)
  obtain ⟨m₀, -, hm₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hf_zero : f m₀ = 0 := by
    by_contra hne
    have hpos : 0 < f m₀ := pos_iff_ne_zero.mpr hne
    have hmem : Metric.eball x (f m₀) ∈ 𝓝 x := Metric.eball_mem_nhds x hpos
    obtain ⟨y, hy_ball, hy_mem⟩ := mem_closure_iff_nhds.mp hx (Metric.eball x (f m₀)) hmem
    rcases mem_iUnion.mp hy_mem with ⟨m, hm⟩
    have hfm : f m ≤ edist x y := Metric.infEDist_le_edist_of_mem hm
    have hlt : f m < f m₀ := hfm.trans_lt (by simpa [Metric.mem_eball, edist_comm] using hy_ball)
    exact not_lt_of_ge (hm₀ (mem_univ m)) hlt
  rw [mem_iUnion]
  exact ⟨m₀, (Metric.mem_iff_infEDist_zero_of_closed (S m₀).isClosed).mpr hf_zero⟩

/-- **Continuous fiber spectra on a compact base**: if `M` is compact, `μ` is `σ`-finite and
assigns positive measure to nonempty open sets, `A m` is self-adjoint everywhere with strongly
measurable resolvents at `±i`, and `m ↦ σ(A m) ∩ ℝ` is continuous in the Hausdorff extended metric
on `TopologicalSpace.Closeds ℝ`, then `(fiberedOp μ A).spectrum = ⋃ m, (A m).spectrum`. -/
theorem spectrum_fiberedOp_eq_iUnion_of_continuous_closeds
    [TopologicalSpace M] [CompactSpace M] [TopologicalSpace.SeparableSpace H']
    (μ : Measure M) [SigmaFinite μ] [Measure.IsOpenPosMeasure μ]
    (A : M → H' →ₗ.[ℂ] H') (hA : ∀ m, IsSelfAdjoint (A m))
    (hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ)
    (hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ)
    (hcont : Continuous fun m : M ↦
      (⟨Complex.ofReal ⁻¹' (A m).spectrum, (A m).isClosed_preimage_ofReal_spectrum⟩ :
        TopologicalSpace.Closeds ℝ)) :
    (fiberedOp μ A).spectrum = ⋃ m : M, (A m).spectrum := by
  let S : M → TopologicalSpace.Closeds ℝ := fun m ↦
    ⟨Complex.ofReal ⁻¹' (A m).spectrum, (A m).isClosed_preimage_ofReal_spectrum⟩
  have hreal (m : M) : (A m).spectrum = Complex.ofReal '' (S m : Set ℝ) := by
    ext z
    simp only [S, SetLike.mem_coe, mem_image]
    constructor
    · intro hz
      have him : z.im = 0 := (hA m).spectrum_subset_im_eq_zero hz
      have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
      exact ⟨z.re, by simpa [hzr] using hz, hzr⟩
    · rintro ⟨r, hr, rfl⟩
      exact hr
  have hclosed_real : IsClosed (⋃ m : M, (S m : Set ℝ)) :=
    isClosed_iUnion_closeds_of_continuous S hcont
  have hun_eq : (⋃ m : M, (A m).spectrum) = Complex.ofReal '' (⋃ m : M, (S m : Set ℝ)) := by
    simp_rw [hreal, Set.image_iUnion]
  have hclosed_C : IsClosed (⋃ m : M, (A m).spectrum) := by
    rw [hun_eq]
    exact Complex.isometry_ofReal.isClosedEmbedding.isClosed_iff_image_isClosed.mp hclosed_real
  refine Subset.antisymm ?_ ?_
  · refine (spectrum_fiberedOp_subset_closure_iUnion μ A (Eventually.of_forall hA)
      hresI hresNegI).trans ?_
    rw [hclosed_C.closure_eq]
  · intro z hz
    rw [mem_iUnion] at hz
    obtain ⟨m₀, hm₀⟩ := hz
    have him : z.im = 0 := (hA m₀).spectrum_subset_im_eq_zero hm₀
    have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
    have hre₀ : z.re ∈ (S m₀ : Set ℝ) := by simpa [S, hzr] using hm₀
    rw [mem_spectrum_fiberedOp_iff μ A (Eventually.of_forall hA) hresI hresNegI z]
    intro ε hε
    let U : Set M := S ⁻¹' Metric.eball (S m₀) (ENNReal.ofReal ε)
    have hU_open : IsOpen U := Metric.isOpen_eball.preimage hcont
    have hm₀U : m₀ ∈ U := by
      simp [U, ENNReal.ofReal_pos.mpr hε]
    have hU_sub : U ⊆ {m | ((A m).spectrum ∩ Metric.ball z ε).Nonempty} := by
      intro m hmU
      have hed : Metric.hausdorffEDist (S m₀ : Set ℝ) (S m : Set ℝ) < ENNReal.ofReal ε := by
        change edist (S m) (S m₀) < ENNReal.ofReal ε at hmU
        rwa [edist_comm, TopologicalSpace.Closeds.edist_eq] at hmU
      obtain ⟨y, hy, hyd⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hre₀ hed
      refine ⟨(y : ℂ), ?_, ?_⟩
      · simpa [S] using hy
      · rw [← hzr, Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact edist_lt_ofReal.mp hyd
    exact fun h0 ↦ hU_open.measure_ne_zero μ ⟨m₀, hm₀U⟩ (measure_mono_null hU_sub h0)

end SpectrumAndEigenvalues

end MeasureTheory
