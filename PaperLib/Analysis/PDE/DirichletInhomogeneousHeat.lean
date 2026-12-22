module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Inhomogeneous Dirichlet Heat Evolution: Weak Solutions and Energy Identity

Variational weak solution theory in
$L^2((0, T); W_0^{1,2}(\Omega)) \cap C([0, T]; L^2(\Omega))$ for the inhomogeneous Dirichlet
heat equation $\partial_t u - \Delta u = f$ on an arbitrary open subset
$\Omega \subseteq E$ of a finite-dimensional real inner product space under standard Lean
axioms, covering the canonical $W_0^{1,2}(\Omega)$ lift, linearity, time translation, the
$L^2(\Omega)$ energy identity, uniqueness from initial data, and a $C^1((0, T); W_0^{1,2}(\Omega))$
sufficiency criterion.

## Main declarations

* `MeasureTheory.w1p0_valueL_injective`, `MeasureTheory.dirichletHeatLift`: injectivity of the
  value embedding `W1p0 volume Ω 2 →L[ℝ] L²(Ω)` and canonical lift `dirichletHeatLift` from
  `L²(Ω)` curves to `W1p0 volume Ω 2`.
* `MeasureTheory.IsWeakDirichletHeatEvolution`: variational weak solution predicate for
  `u ∈ C([0, T]; L²(Ω)) ∩ L²((0, T); W^{1,2}_0(Ω))` with Gelfand-dual weak time derivative in
  `L²((0, T); (W^{1,2}_0(Ω))*)` and forcing `f ∈ L²((0, T); L²(Ω))`.
* `MeasureTheory.isWeakDirichletHeatEvolution_zero`, `.add`, `.sub`, `.smul`, `.shift_time`:
  linear closure and time translation on `[t₀, T]` to `[0, T - t₀]`.
* `MeasureTheory.IsWeakDirichletHeatEvolution.ae_dirichletHeatLift_eq`, `.norm_sq_eq`:
  a.e. identification with `dirichletHeatLift` and the $L^2(\Omega)$ energy identity.
* `MeasureTheory.eqOn_of_isWeakDirichletHeatEvolution`,
  `MeasureTheory.eqOn_dirichletHeatLift_of_isWeakDirichletHeatEvolution`: uniqueness on `[0, T]`
  from initial data.
* `MeasureTheory.isWeakDirichletHeatEvolution_of_hasDerivAt_w1p0`: sufficient condition from a
  differentiable `W^{1,2}_0(Ω)` trajectory.

## References

* Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials*,
  arXiv:1707.07744 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Canonical `W^{1,2}_0(\Omega)` lift and weak solution predicate -/

section LiftAndPredicate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The canonical value embedding `W1p0 volume Ω 2 →L[ℝ] L²(Ω)` is injective. -/
theorem w1p0_valueL_injective (Ω : Opens E) :
    Function.Injective (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  intro u v huv
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  simpa only [TauCeti.W1p0.valueL_apply] using huv

/-- Canonical pointwise lift of an `L²(Ω)`-valued time curve into `W^{1,2}_0(Ω)`, choosing the
unique preimage under `TauCeti.W1p0.valueL` whenever it exists and `0` otherwise. -/
def dirichletHeatLift (Ω : Opens E)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) (t : ℝ) : TauCeti.W1p0 volume Ω 2 :=
  @dite _ (u t ∈ Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `dirichletHeatLift`. -/
theorem dirichletHeatLift_def (Ω : Opens E)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) (t : ℝ) :
    dirichletHeatLift Ω u t =
      @dite _ (u t ∈ Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rw [dirichletHeatLift]

/-- Applying `TauCeti.W1p0.valueL` to `dirichletHeatLift` recovers `u t` whenever `u t` lies in
the range of `TauCeti.W1p0.valueL`. -/
theorem valueL_dirichletHeatLift_of_mem_range (Ω : Opens E)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {t : ℝ}
    (h : u t ∈ Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))) :
    TauCeti.W1p0.valueL (dirichletHeatLift Ω u t) = u t := by
  classical
  rw [dirichletHeatLift_def, dite_eq_left h]
  exact h.choose_spec

/-- Outside the range of `TauCeti.W1p0.valueL`, `dirichletHeatLift` vanishes. -/
@[simp, grind =]
theorem dirichletHeatLift_of_notMem_range (Ω : Opens E)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {t : ℝ}
    (h : u t ∉ Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))) :
    dirichletHeatLift Ω u t = 0 := by
  rw [dirichletHeatLift_def, dite_eq_right h]

/-- Lifting any constant `TauCeti.W1p0.valueL w` curve recovers `w`. -/
theorem dirichletHeatLift_valueL_eq (Ω : Opens E)
    (w : TauCeti.W1p0 volume Ω 2) (t : ℝ) :
    dirichletHeatLift Ω (fun _ ↦ TauCeti.W1p0.valueL w) t = w :=
  w1p0_valueL_injective Ω (valueL_dirichletHeatLift_of_mem_range Ω ⟨w, rfl⟩)

/-- If `TauCeti.W1p0.valueL w = u t`, then `dirichletHeatLift Ω u t = w`. -/
theorem dirichletHeatLift_eq_of_valueL_eq (Ω : Opens E)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {t : ℝ}
    {w : TauCeti.W1p0 volume Ω 2} (hw : TauCeti.W1p0.valueL w = u t) :
    dirichletHeatLift Ω u t = w :=
  w1p0_valueL_injective Ω (by rw [valueL_dirichletHeatLift_of_mem_range Ω ⟨w, hw⟩, hw])

/-- Lifting the zero curve yields `0`. -/
@[simp, grind =]
theorem dirichletHeatLift_zero (Ω : Opens E) (t : ℝ) :
    dirichletHeatLift Ω (0 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) t = 0 :=
  dirichletHeatLift_eq_of_valueL_eq Ω (by rw [map_zero, Pi.zero_apply])

/-- Almost-everywhere equality `valueL (uV t) = u t` implies `uV =ᵐ dirichletHeatLift Ω u`. -/
theorem ae_eq_dirichletHeatLift_of_ae_valueL (Ω : Opens E) {μ : Measure ℝ}
    {uV : ℝ → TauCeti.W1p0 volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : ∀ᵐ t ∂μ, TauCeti.W1p0.valueL (uV t) = u t) :
    uV =ᵐ[μ] dirichletHeatLift Ω u :=
  h.mono fun _ ht ↦ (dirichletHeatLift_eq_of_valueL_eq Ω ht).symm

/-- Weak variational solution predicate for the inhomogeneous Dirichlet heat equation
`\partial_t u - \Delta u = f` on `(0, T) × Ω`:
`u ∈ C([0, T]; L²(Ω))`, `f ∈ L²(0, T; L²(Ω))`, there exist `uV ∈ L²(0, T; W^{1,2}_0(Ω))`
lifting `u` a.e. on `(0, T)` and `u' ∈ L²(0, T; (W^{1,2}_0(Ω))*)` giving the Gelfand-dual weak
time derivative of `u` on `(0, T)`, and `u'(t)(v) + ⟪∇uV(t), ∇v⟫_{L²} = ⟪f(t), v⟫_{L²}` for
a.e. `t ∈ (0, T)` and all `v ∈ W^{1,2}_0(Ω)`. -/
def IsWeakDirichletHeatEvolution (Ω : Opens E) (T : ℝ)
    (f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) : Prop :=
  0 < T ∧
  ContinuousOn u (Icc 0 T) ∧
  MemLp f 2 (volume.restrict (Ioo 0 T)) ∧
  ∃ (uV : ℝ → TauCeti.W1p0 volume Ω 2)
    (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)),
    MemLp uV 2 (volume.restrict (Ioo 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), TauCeti.W1p0.valueL (uV t) = u t) ∧
    MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual (u t))
      u' 1 ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
      u' t v + ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ

/-- Definitional equality for `IsWeakDirichletHeatEvolution`. -/
theorem isWeakDirichletHeatEvolution_def (Ω : Opens E) (T : ℝ)
    (f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    IsWeakDirichletHeatEvolution Ω T f u =
      (0 < T ∧ ContinuousOn u (Icc 0 T) ∧ MemLp f 2 (volume.restrict (Ioo 0 T)) ∧
      ∃ (uV : ℝ → TauCeti.W1p0 volume Ω 2) (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)),
        MemLp uV 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), TauCeti.W1p0.valueL (uV t) = u t) ∧
        MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual (u t))
          u' 1 ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
          u' t v + ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
            ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) := by
  rw [IsWeakDirichletHeatEvolution]

/-- Characterization of `IsWeakDirichletHeatEvolution`. -/
@[simp, grind =]
theorem isWeakDirichletHeatEvolution_iff (Ω : Opens E) (T : ℝ)
    (f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    IsWeakDirichletHeatEvolution Ω T f u ↔
      0 < T ∧ ContinuousOn u (Icc 0 T) ∧ MemLp f 2 (volume.restrict (Ioo 0 T)) ∧
      ∃ (uV : ℝ → TauCeti.W1p0 volume Ω 2) (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)),
        MemLp uV 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), TauCeti.W1p0.valueL (uV t) = u t) ∧
        MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual (u t))
          u' 1 ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
          u' t v + ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
            ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ := by
  rw [isWeakDirichletHeatEvolution_def]

end LiftAndPredicate

/-! ### Linearity, time shift, energy identity, uniqueness, and `C^1` criterion -/

section EvolutionProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isFiniteMeasure_restrict_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_Ioo {a b : ℝ} (hab : a ≤ b) (φ : ℝ → ℝ) :
    ∫ τ in a..b, φ τ = ∫ τ in Ioo a b, φ τ := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma continuousOn_Icc_memLp_Ioo {F : Type*} [NormedAddCommGroup F] (a b : ℝ)
    {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) : MemLp g 2 (volume.restrict (Ioo a b)) :=
  hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private def w1p0GradientL (Ω : Opens E) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp E 2 (volume.restrict (Ω : Set E)) :=
  (TauCeti.W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).comp
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL

private lemma w1p0GradientL_apply (Ω : Opens E) (w : TauCeti.W1p0 volume Ω 2) :
    w1p0GradientL Ω w = TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) := by
  simp [w1p0GradientL]

private lemma measurePreserving_add_left_Ioo (t₀ T : ℝ) :
    MeasurePreserving (t₀ + ·) (volume.restrict (Ioo 0 (T - t₀)))
      (volume.restrict (Ioo t₀ T)) := by
  have hpre : (t₀ + ·) ⁻¹' Ioo t₀ T = Ioo 0 (T - t₀) := by ext s; simp [lt_sub_iff_add_lt']
  simpa only [hpre] using
    (measurePreserving_add_left (volume : Measure ℝ) t₀).restrict_preimage_emb
      (measurableEmbedding_addLeft t₀) (Ioo t₀ T)

private lemma hasWeakLineDerivOn_Ioo_shift_left {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {T t₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ < T)
    {g g' : ℝ → F} (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ g g' 1)
    (hg' : IntegrableOn g' (Ioo 0 T) volume) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 (T - t₀), isOpen_Ioo⟩
      (fun s ↦ g (t₀ + s)) (fun s ↦ g' (t₀ + s)) 1 := by
  have hT : 0 ≤ T := ht₀0.trans ht₀T.le
  have hmp := measurePreserving_add_left_Ioo t₀ T
  have hsub : Ioo t₀ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left ht₀0
  have hg'_s := hmp.integrable_comp_of_integrable (hg'.mono_set hsub)
  obtain ⟨c, hc⟩ := hg.exists_ae_eq_add_intervalIntegral_left hg'
  have hc_pull := hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub hc)
  have hg'_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hg'
  have ht₀_mem : t₀ ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨ht₀0, ht₀T.le⟩
  have hc_s : (fun s ↦ g (t₀ + s)) =ᵐ[volume.restrict (Ioo 0 (T - t₀))]
      fun s ↦ (c + ∫ τ in (0 : ℝ)..t₀, g' τ) + ∫ τ in (0 : ℝ)..s, g' (t₀ + τ) := by
    filter_upwards [hc_pull, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
    have hts_mem : t₀ + s ∈ uIcc 0 T := by
      rw [uIcc_of_le hT]; exact ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg'_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ht₀_mem))
      (hg'_int.mono_set (uIcc_subset_uIcc ht₀_mem hts_mem))
    have hshift : ∫ τ in t₀..(t₀ + s), g' τ = ∫ τ in (0 : ℝ)..s, g' (t₀ + τ) := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left g' t₀ (a := 0) (b := s)).symm
    rw [hs, ← hsplit, hshift, add_assoc]
  exact (((TauCeti.hasWeakLineDerivOn_const (c + ∫ τ in (0 : ℝ)..t₀, g' τ)).add
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg'_s)).congr_ae hc_s.symm).congr_ae_deriv
    (.of_forall fun _ ↦ zero_add _)

/-- The zero curve solves the homogeneous weak Dirichlet heat evolution. -/
theorem isWeakDirichletHeatEvolution_zero {Ω : Opens E} {T : ℝ} (hT : 0 < T) :
    IsWeakDirichletHeatEvolution Ω T 0 0 := by
  refine (isWeakDirichletHeatEvolution_iff Ω T 0 0).2 ⟨hT, continuousOn_const, MemLp.zero, 0, 0,
    MemLp.zero, .of_forall fun _ ↦ map_zero _, MemLp.zero, ?_, .of_forall fun _ v ↦ ?_⟩
  · exact (TauCeti.hasWeakLineDerivOn_zero (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩)
      (F := StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) (v := 1)).congr_ae
      (.of_forall fun _ ↦ by simp)
  · simp

/-- Sums of weak Dirichlet heat evolutions solve the summed problem. -/
theorem IsWeakDirichletHeatEvolution.add {Ω : Opens E} {T : ℝ}
    {f₁ f₂ u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsWeakDirichletHeatEvolution Ω T f₁ u₁)
    (h₂ : IsWeakDirichletHeatEvolution Ω T f₂ u₂) :
    IsWeakDirichletHeatEvolution Ω T (f₁ + f₂) (u₁ + u₂) := by
  rcases (isWeakDirichletHeatEvolution_iff Ω T f₁ u₁).1 h₁ with
    ⟨hT, hcont₁, hf₁, uV₁, u₁', huV₁, hae₁, hu₁', hwd₁, hpde₁⟩
  rcases (isWeakDirichletHeatEvolution_iff Ω T f₂ u₂).1 h₂ with
    ⟨_, hcont₂, hf₂, uV₂, u₂', huV₂, hae₂, hu₂', hwd₂, hpde₂⟩
  refine (isWeakDirichletHeatEvolution_iff Ω T (f₁ + f₂) (u₁ + u₂)).2
    ⟨hT, hcont₁.add hcont₂, hf₁.add hf₂, uV₁ + uV₂, u₁' + u₂', huV₁.add huV₂, ?_,
      hu₁'.add hu₂', (hwd₁.add hwd₂).congr_ae (.of_forall fun t ↦ by simp), ?_⟩
  · filter_upwards [hae₁, hae₂] with t ht₁ ht₂; simp only [Pi.add_apply, map_add, ht₁, ht₂]
  · filter_upwards [hpde₁, hpde₂] with t ht₁ ht₂ v
    simp only [Pi.add_apply, add_apply, Submodule.coe_add, map_add,
      inner_add_left]; linarith [ht₁ v, ht₂ v]

/-- Scalar multiples of weak Dirichlet heat evolutions solve the scaled problem. -/
theorem IsWeakDirichletHeatEvolution.smul {Ω : Opens E} {T : ℝ} (c : ℝ)
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : IsWeakDirichletHeatEvolution Ω T f u) :
    IsWeakDirichletHeatEvolution Ω T (c • f) (c • u) := by
  rcases (isWeakDirichletHeatEvolution_iff Ω T f u).1 h with
    ⟨hT, hcont, hf, uV, u', huV, hae, hu', hwd, hpde⟩
  refine (isWeakDirichletHeatEvolution_iff Ω T (c • f) (c • u)).2
    ⟨hT, continuousOn_const.smul hcont, hf.const_smul c, c • uV, c • u', huV.const_smul c,
      hae.mono fun t ht ↦ by simp only [Pi.smul_apply, map_smul, ht], hu'.const_smul c,
      (hwd.const_smul c).congr_ae (.of_forall fun t ↦ by simp), ?_⟩
  filter_upwards [hpde] with t ht v
  have hgrad : TauCeti.W1p.gradient ((c • uV t : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2) = c • TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) := by
    rw [← w1p0GradientL_apply, map_smul, w1p0GradientL_apply]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, hgrad, inner_smul_left, RCLike.conj_to_real]
  linarith [congrArg (c * ·) (ht v)]

/-- Differences of weak Dirichlet heat evolutions solve the difference problem. -/
theorem IsWeakDirichletHeatEvolution.sub {Ω : Opens E} {T : ℝ}
    {f₁ f₂ u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsWeakDirichletHeatEvolution Ω T f₁ u₁)
    (h₂ : IsWeakDirichletHeatEvolution Ω T f₂ u₂) :
    IsWeakDirichletHeatEvolution Ω T (f₁ - f₂) (u₁ - u₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; simpa only [neg_one_smul] using h₁.add (h₂.smul (-1))

/-- Time translation of a weak Dirichlet heat evolution from `[t₀, T]` (`0 ≤ t₀ < T`) to
`[0, T - t₀]`. -/
theorem IsWeakDirichletHeatEvolution.shift_time {Ω : Opens E} {T t₀ : ℝ}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : IsWeakDirichletHeatEvolution Ω T f u) (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ < T) :
    IsWeakDirichletHeatEvolution Ω (T - t₀) (fun s ↦ f (t₀ + s)) (fun s ↦ u (t₀ + s)) := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  rcases (isWeakDirichletHeatEvolution_iff Ω T f u).1 h with
    ⟨_, hcont, hf, uV, u', huV, hae, hu', hwd, hpde⟩
  have hmp := measurePreserving_add_left_Ioo t₀ T
  have hsub : Ioo t₀ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left ht₀0
  have pull_ae {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t) :
      ∀ᵐ s ∂volume.restrict (Ioo 0 (T - t₀)), P (t₀ + s) :=
    hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub hP)
  exact (isWeakDirichletHeatEvolution_iff Ω (T - t₀) _ _).2 ⟨sub_pos.mpr ht₀T,
    hcont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    (hf.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp,
    fun s ↦ uV (t₀ + s), fun s ↦ u' (t₀ + s),
    (huV.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp,
    pull_ae hae,
    (hu'.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp,
    hasWeakLineDerivOn_Ioo_shift_left ht₀0 ht₀T hwd (hu'.integrable one_le_two), pull_ae hpde⟩

/-- Almost-everywhere identification of the canonical lift `dirichletHeatLift Ω u` on `(0, T)`
and `L²((0, T); W^{1,2}_0(Ω))` regularity for any weak Dirichlet heat evolution. -/
theorem IsWeakDirichletHeatEvolution.ae_dirichletHeatLift_eq {Ω : Opens E} {T : ℝ}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsWeakDirichletHeatEvolution Ω T f u) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.W1p0.valueL (dirichletHeatLift Ω u t) = u t) ∧
    MemLp (dirichletHeatLift Ω u) 2 (volume.restrict (Ioo 0 T)) := by
  rcases (isWeakDirichletHeatEvolution_iff Ω T f u).1 hu with ⟨_, _, _, uV, _, huV, hae, _, _, _⟩
  exact ⟨hae.mono fun t ht ↦ valueL_dirichletHeatLift_of_mem_range Ω ⟨uV t, ht⟩,
    huV.ae_eq (ae_eq_dirichletHeatLift_of_ae_valueL Ω hae)⟩

/-- **$L^2(\Omega)$ energy identity** for any weak Dirichlet heat evolution: for all
`s, t ∈ [0, T]` with `s ≤ t`, `(1 / 2) ‖u(t)‖² + ∫_s^t ‖∇(dirichletHeatLift Ω u τ)‖² dτ =`
`(1 / 2) ‖u(s)‖² + ∫_s^t ⟪f τ, u τ⟫ dτ`. -/
theorem IsWeakDirichletHeatEvolution.norm_sq_eq {Ω : Opens E} {T : ℝ}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsWeakDirichletHeatEvolution Ω T f u) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    (1 / 2 : ℝ) * ‖u t‖ ^ 2 +
        ∫ τ in s..t, ‖TauCeti.W1p.gradient
          (dirichletHeatLift Ω u τ : TauCeti.W1p volume Ω 2)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u s‖ ^ 2 + ∫ τ in s..t, ⟪f τ, u τ⟫_ℝ := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  rcases (isWeakDirichletHeatEvolution_iff Ω T f u).1 hu with
    ⟨_, hcont, _, uV, u', huV, hae, hu', hwd, hpde⟩
  let ι := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hwd_uV := hwd.congr_ae (hae.mono fun τ hτ ↦ congrArg ι.gelfandDual hτ.symm)
  have hnorm_sub := hwd_uV.norm_sq_sub_norm_sq_eq_of_gelfandDual huV hu' hcont hae hs ht
  have hsub_oo : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs.1 ht.2
  have hgrad_mem := (w1p0GradientL Ω).comp_memLp' huV
  have hgrad_sq_int : IntegrableOn (fun τ ↦ ‖w1p0GradientL Ω (uV τ)‖ ^ 2) (Ioo 0 T) volume :=
    (memLp_two_iff_integrable_sq_norm hgrad_mem.aestronglyMeasurable).mp hgrad_mem
  have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
    (IntegrableOn.mono_set (hu'.integrable_apply huV) hsub_oo)
  have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
    (hgrad_sq_int.mono_set hsub_oo)
  have hgrad_congr : ∫ τ in s..t, ‖TauCeti.W1p.gradient
      (dirichletHeatLift Ω u τ : TauCeti.W1p volume Ω 2)‖ ^ 2 =
      ∫ τ in s..t, ‖w1p0GradientL Ω (uV τ)‖ ^ 2 := by
    rw [intervalIntegral_eq_Ioo hst, intervalIntegral_eq_Ioo hst]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub_oo
      (ae_eq_dirichletHeatLift_of_ae_valueL Ω hae)).mono fun τ hτ ↦ by
        dsimp only; rw [← hτ, w1p0GradientL_apply])
  have hpde_eq : (fun τ ↦ u' τ (uV τ) + ‖w1p0GradientL Ω (uV τ)‖ ^ 2) =ᵐ[volume.restrict
      (Ioo 0 T)] fun τ ↦ ⟪f τ, u τ⟫_ℝ := by
    filter_upwards [hpde, hae] with τ hτ hτ_val
    have hv := hτ (uV τ)
    rw [real_inner_self_eq_norm_sq] at hv; rw [w1p0GradientL_apply]
    simpa only [ι, TauCeti.W1p0.valueL_apply, hτ_val] using hv
  have hint_eq : (∫ τ in s..t, u' τ (uV τ)) + ∫ τ in s..t, ‖TauCeti.W1p.gradient
      (dirichletHeatLift Ω u τ : TauCeti.W1p volume Ω 2)‖ ^ 2 = ∫ τ in s..t, ⟪f τ, u τ⟫_ℝ := by
    rw [hgrad_congr, ← intervalIntegral.integral_add h1 h2, intervalIntegral_eq_Ioo hst,
      intervalIntegral_eq_Ioo hst]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub_oo hpde_eq)
  linarith

/-- **Uniqueness on `[0, T]`:** two weak Dirichlet heat evolutions with the same forcing and
initial datum agree everywhere on `[0, T]`. -/
theorem eqOn_of_isWeakDirichletHeatEvolution {Ω : Opens E} {T : ℝ}
    {f u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsWeakDirichletHeatEvolution Ω T f u₁)
    (h₂ : IsWeakDirichletHeatEvolution Ω T f u₂) (h₀ : u₁ 0 = u₂ 0) :
    EqOn u₁ u₂ (Icc 0 T) := fun t ht ↦ by
  have hdiff : IsWeakDirichletHeatEvolution Ω T 0 (u₁ - u₂) := by
    simpa only [sub_self] using h₁.sub h₂
  have hT := (isWeakDirichletHeatEvolution_iff Ω T _ _).1 hdiff |>.1
  have hen := hdiff.norm_sq_eq ⟨le_rfl, hT.le⟩ ht ht.1
  have hgnn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖TauCeti.W1p.gradient
      (dirichletHeatLift Ω (u₁ - u₂) τ : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  rw [Pi.sub_apply, Pi.sub_apply, h₀, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    zero_add] at hen
  have hf0 : ∫ τ in (0 : ℝ)..t, ⟪(0 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) τ,
      (u₁ - u₂) τ⟫_ℝ = 0 := by simp
  rw [hf0] at hen
  simpa only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] using
    (by linarith [sq_nonneg ‖u₁ t - u₂ t‖] : ‖u₁ t - u₂ t‖ ^ 2 = 0)

/-- Consequence of uniqueness for canonical lifts on `[0, T]`. -/
theorem eqOn_dirichletHeatLift_of_isWeakDirichletHeatEvolution {Ω : Opens E} {T : ℝ}
    {f u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsWeakDirichletHeatEvolution Ω T f u₁)
    (h₂ : IsWeakDirichletHeatEvolution Ω T f u₂) (h₀ : u₁ 0 = u₂ 0) :
    EqOn (dirichletHeatLift Ω u₁) (dirichletHeatLift Ω u₂) (Icc 0 T) := fun t ht ↦ by
  have heq := eqOn_of_isWeakDirichletHeatEvolution h₁ h₂ h₀ ht
  by_cases h1 : u₁ t ∈ Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
  · exact w1p0_valueL_injective Ω (by rw [valueL_dirichletHeatLift_of_mem_range Ω h1,
      valueL_dirichletHeatLift_of_mem_range Ω (heq ▸ h1), heq])
  · rw [dirichletHeatLift_of_notMem_range Ω h1, dirichletHeatLift_of_notMem_range Ω (heq ▸ h1)]

/-- **Sufficient condition from a differentiable `W^{1,2}_0(\Omega)` trajectory:** any curve
`uV` continuous on `[0, T]` and differentiable on `(0, T)` with `L²` derivative and forcing
satisfying the weak PDE yields a weak Dirichlet heat evolution `valueL ∘ uV`. -/
theorem isWeakDirichletHeatEvolution_of_hasDerivAt_w1p0 {Ω : Opens E} {T : ℝ} (hT : 0 < T)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (huV_cont : ContinuousOn uV (Icc 0 T))
    (huV_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt uV (uV' t) t)
    (huV'_mem : MemLp uV' 2 (volume.restrict (Ioo 0 T)))
    (hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hpde : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪f t, TauCeti.W1p0.valueL v⟫_ℝ) :
    IsWeakDirichletHeatEvolution Ω T f (fun t ↦ TauCeti.W1p0.valueL (uV t)) := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  let ι := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  let L := ι.gelfandDual.comp ι
  have huV_mem := continuousOn_Icc_memLp_Ioo 0 T huV_cont
  have huV_int : IntegrableOn (L ∘ uV) (Ioo 0 T) volume :=
    (L.comp_memLp' huV_mem).integrable one_le_two
  have huV'_int : IntegrableOn (L ∘ uV') (Ioo 0 T) volume :=
    (L.comp_memLp' huV'_mem).integrable one_le_two
  refine (isWeakDirichletHeatEvolution_iff Ω T f _).2
    ⟨hT, ι.continuous.comp_continuousOn huV_cont, hf_mem, uV, fun t ↦ L (uV' t), huV_mem,
    .of_forall fun _ ↦ rfl, L.comp_memLp' huV'_mem, ?_, ?_⟩
  · refine (TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt huV_int.locallyIntegrableOn
      huV'_int.locallyIntegrableOn fun t ht ↦ ?_).congr_ae (.of_forall fun _ ↦ rfl)
    simpa only [L, ι, ContinuousLinearMap.comp_apply, Function.comp_def,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (L.hasFDerivAt.comp_hasDerivAt t (huV_deriv t ht)).hasFDerivAt.hasLineDerivAt 1
  · filter_upwards [hpde] with t ht v
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply] using
      ht v

end EvolutionProperties

end MeasureTheory

end
