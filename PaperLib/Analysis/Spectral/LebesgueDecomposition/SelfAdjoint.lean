module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition

/-!
# Real Spectral Measures of Bounded Self-Adjoint Operators and Canonical PVMs

This module constructs the Borel projection-valued measure `ContinuousLinearMap.realSpectralPVM`
on `ℝ` associated with a bounded self-adjoint operator `T : H →L[ℂ] H`, identifies its singleton
spectral projections with the real eigenspaces `ker (T - μ • id)` and its pure-point subspace with
the closed linear span of all real eigenspaces, and shows that polynomial cyclicity implies
spectral-projection cyclicity. It also provides canonical purely atomic (`dirac`) and purely
absolutely continuous (`mulIndicator`) projection-valued measures together with non-vacuity
separation witnesses.

## Main declarations

- Bounded self-adjoint real spectral measure (`ContinuousLinearMap`): `realSpectralPVM`,
  `realSpectralPVM_def`, `realSpectralPVM_proj`, `realSpectralPVM_diag`,
  `integral_realSpectralPVM`, `ker_sub_smul_eq_range_realSpectralPVM_singleton`,
  `purePointSubspace_realSpectralPVM`, `topologicalClosure_span_realSpectralPVM_proj_eq_top_of_pow`.
- Canonical PVMs and separation witnesses (`TauCeti.ProjValMeasure`): `dirac`, `dirac_def`,
  `dirac_diag`, `dirac_proj_of_mem`, `dirac_proj_of_notMem`, `isPurelyAtomicOn_dirac`,
  `not_isPurelyAbsolutelyContinuousOn_dirac_univ`,
  `exists_isPurelyAtomicOn_and_not_isPurelyAbsolutelyContinuousOn`, `mulIndicator`,
  `mulIndicator_def`, `mulIndicator_diag`, `isPurelyAbsolutelyContinuousOn_mulIndicator_volume`,
  `nontrivial_lp_two_volume_real`, `not_isPurelyAtomicOn_mulIndicator_volume_univ`,
  `exists_isPurelyAbsolutelyContinuousOn_and_not_isPurelyAtomicOn`.

## References

* Robert Salzmann, *Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology*,
  arXiv:2409.06469 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

/-! ### Real spectral measure and eigenspaces of bounded self-adjoint operators
-/

namespace ContinuousLinearMap

section SelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Borel projection-valued spectral measure on `ℝ` of a bounded self-adjoint operator `T`,
obtained by pushing `T.spectralPVM` forward from `spectrum ℂ T` along the real-part inclusion. -/
def realSpectralPVM (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) : TauCeti.ProjValMeasure ℝ H :=
  have := hT.isStarNormal
  T.spectralPVM.map (fun z : spectrum ℂ T ↦ (z : ℂ).re)
    (Complex.continuous_re.measurable.comp measurable_subtypeVal)

/-- Definitional equality for `T.realSpectralPVM hT` for self-adjoint `T`. -/
theorem realSpectralPVM_def (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    have := hT.isStarNormal
    T.realSpectralPVM hT =
      T.spectralPVM.map (fun z : spectrum ℂ T ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtypeVal) := (rfl)

/-- Spectral projections of `T.realSpectralPVM hT` are pullbacks of `T.spectralPVM` projections
along the real-part map on `spectrum ℂ T`. -/
@[simp] theorem realSpectralPVM_proj (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (B : Set ℝ)
    (hB : MeasurableSet B) :
    have := hT.isStarNormal
    (T.realSpectralPVM hT).proj B hB =
      T.spectralPVM.proj ((fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' B)
        ((Complex.continuous_re.measurable.comp measurable_subtypeVal) hB) := by
  have := hT.isStarNormal; rw [realSpectralPVM_def, TauCeti.ProjValMeasure.map_proj]

/-- Diagonal scalar measures of `T.realSpectralPVM hT` are pushforwards of `T.diagMeasure` along
the real-part map on `spectrum ℂ T`. -/
@[simp] theorem realSpectralPVM_diag (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (ψ : H) :
    have := hT.isStarNormal
    (T.realSpectralPVM hT).diag ψ =
      Measure.map (fun z : spectrum ℂ T ↦ (z : ℂ).re) (T.diagMeasure ψ) := by
  have := hT.isStarNormal
  rw [realSpectralPVM_def, TauCeti.ProjValMeasure.map_diag, T.spectralPVM_diag]

/-- Change of variables for integrating a bounded Borel symbol against `T.realSpectralPVM hT`. -/
theorem integral_realSpectralPVM (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f : TauCeti.BoundedBorelFunction ℝ) :
    have := hT.isStarNormal
    (T.realSpectralPVM hT).integral f =
      T.borelCalculus (TauCeti.BoundedBorelFunction.compStarAlgHom'
        (fun z : spectrum ℂ T ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtypeVal) f) := by
  have := hT.isStarNormal
  rw [realSpectralPVM_def, TauCeti.ProjValMeasure.integral_map, T.integral_spectralPVM]

private lemma preimage_re_singleton_spectrum (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (μ : ℝ) :
    ((fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' {μ}) =
      {z : spectrum ℂ T | (z : ℂ) = (μ : ℂ)} := by
  ext z; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  exact ⟨fun h ↦ by rw [hT.mem_spectrum_eq_re z.property, h],
    fun h ↦ by simpa using congrArg Complex.re h⟩

/-- For a bounded self-adjoint operator `T` and any real scalar `μ : ℝ`, the eigenspace
`ker (T - μ • id)` coincides with the range of the singleton spectral projection
`(T.realSpectralPVM hT).proj {μ}`. -/
theorem ker_sub_smul_eq_range_realSpectralPVM_singleton (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (μ : ℝ) :
    (T - (μ : ℂ) • ContinuousLinearMap.id ℂ H).ker =
      ((T.realSpectralPVM hT).proj {μ} (measurableSet_singleton μ)).range := by
  have := hT.isStarNormal
  have hκ : Measurable (fun z : spectrum ℂ T ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  ext ψ
  rw [LinearMap.mem_ker, (T.realSpectralPVM hT).mem_range_proj_iff (measurableSet_singleton μ),
    (T.realSpectralPVM hT).proj_apply_eq_self_iff_diag_compl_eq_zero (measurableSet_singleton μ)]
  let φ : TauCeti.BoundedBorelFunction (spectrum ℂ T) :=
    T.spectrumId - algebraMap ℂ _ (μ : ℂ)
  have hφ_calc : T.spectralPVM.integral φ = T - (μ : ℂ) • ContinuousLinearMap.id ℂ H := by
    rw [T.integral_spectralPVM, map_sub, T.borelCalculus_spectrumId,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, ContinuousLinearMap.one_def]
  change (T - (μ : ℂ) • ContinuousLinearMap.id ℂ H) ψ = 0 ↔ _
  rw [← hφ_calc, T.spectralPVM.integral_apply_eq_zero_iff φ ψ]
  have hset : {z : spectrum ℂ T | φ z ≠ 0} =
      ((fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' ({μ} : Set ℝ)ᶜ) := by
    rw [preimage_compl, preimage_re_singleton_spectrum T hT μ]
    ext z; simp [φ, sub_eq_zero, T.spectrumId_apply]
  rw [realSpectralPVM_def, TauCeti.ProjValMeasure.map_diag,
    Measure.map_apply hκ (measurableSet_singleton μ).compl, Filter.EventuallyEq, ae_iff]
  simp only [Pi.zero_apply]; rw [hset]

/-- The pure-point spectral subspace of `T.realSpectralPVM hT` is the closed linear span of all
real eigenspaces `ker (T - μ • id)`. -/
theorem purePointSubspace_realSpectralPVM (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    (T.realSpectralPVM hT).purePointSubspace =
      (⨆ μ : ℝ, (T - (μ : ℂ) • ContinuousLinearMap.id ℂ H).ker).topologicalClosure := by
  rw [(T.realSpectralPVM hT).purePointSubspace_eq_topologicalClosure_iSup_range]
  congr 1; exact iSup_congr fun μ ↦ (ker_sub_smul_eq_range_realSpectralPVM_singleton T hT μ).symm

private lemma integral_realSpectralPVM_cutoff_eq_self (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃ g : TauCeti.BoundedBorelFunction ℝ, (T.realSpectralPVM hT).integral g = T := by
  have := hT.isStarNormal
  let f₀ : ℝ → ℂ := (Icc (-‖T‖) ‖T‖).indicator fun x : ℝ ↦ (x : ℂ)
  have hf₀_meas : Measurable f₀ :=
    Complex.continuous_ofReal.measurable.indicator measurableSet_Icc
  have hf₀_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f₀ x‖ ≤ M := by
    refine ⟨‖T‖, norm_nonneg T, fun x ↦ ?_⟩
    by_cases hx : x ∈ Icc (-‖T‖) ‖T‖
    · simp only [f₀, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
    · simp [f₀, indicator_of_notMem hx, norm_nonneg T]
  let g : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction f₀ hf₀_meas hf₀_bound
  refine ⟨g, ?_⟩
  rw [T.integral_realSpectralPVM hT g]
  have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
      (fun z : spectrum ℂ T ↦ (z : ℂ).re)
      (Complex.continuous_re.measurable.comp measurable_subtypeVal) g =
      T.spectrumId := by
    ext z
    by_cases hH : Nontrivial H
    · have hnorm : |(z : ℂ).re| ≤ ‖T‖ :=
        (Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.property)
      have hzIcc : (z : ℂ).re ∈ Icc (-‖T‖) ‖T‖ := abs_le.1 hnorm
      rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, T.spectrumId_apply]
      dsimp only [g]; rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
      simpa only [f₀, indicator_of_mem hzIcc] using (hT.mem_spectrum_eq_re z.property).symm
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
      exact False.elim (by simpa [spectrum.of_subsingleton] using z.property)
  rw [hcomp, T.borelCalculus_spectrumId]

/-- Polynomial cyclicity of a subset `S ⊆ H` for a bounded self-adjoint operator `T` implies
spectral-projection cyclicity of `S` for `T.realSpectralPVM hT`. -/
theorem topologicalClosure_span_realSpectralPVM_proj_eq_top_of_pow (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {S : Set H}
    (hS : (Submodule.span ℂ
      {w : H | ∃ (k : ℕ) (v : H), v ∈ S ∧ w = (T ^ k) v}).topologicalClosure = ⊤) :
    (Submodule.span ℂ
      {w : H | ∃ (B : Set ℝ) (hB : MeasurableSet B) (v : H),
        v ∈ S ∧ w = (T.realSpectralPVM hT).proj B hB v}).topologicalClosure = ⊤ := by
  let L := Submodule.span ℂ
    {w : H | ∃ (B : Set ℝ) (hB : MeasurableSet B) (v : H),
      v ∈ S ∧ w = (T.realSpectralPVM hT).proj B hB v}
  rw [eq_top_iff, ← hS]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure L)
  rintro w ⟨k, v, hvS, rfl⟩
  obtain ⟨g, hg⟩ := T.integral_realSpectralPVM_cutoff_eq_self hT
  have hgk : (T ^ k) v = (T.realSpectralPVM hT).integral (g ^ k) v := by rw [map_pow, hg]
  rw [hgk]
  exact (T.realSpectralPVM hT).integral_apply_mem_topologicalClosure_span_proj hvS (g ^ k)

end SelfAdjoint

end ContinuousLinearMap

/-! ### Canonical point-mass and indicator-multiplication PVMs and non-vacuity witnesses -/

namespace TauCeti.ProjValMeasure

section DiracPVM

variable {X : Type*} [MeasurableSpace X]

/-- Point-mass projection-valued measure supported at `x₀ : X`, assigning the identity operator to
measurable sets containing `x₀` and `0` otherwise. -/
def dirac (x₀ : X) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ProjValMeasure X H where
  proj B _ := by classical exact if x₀ ∈ B then ContinuousLinearMap.id ℂ H else 0
  diag ξ := (‖ξ‖ₑ ^ 2) • Measure.dirac x₀
  diag_finite ξ := ⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ]⟩
  inner_proj B hB ξ := by
    classical by_cases hx : x₀ ∈ B
    · simp [hx, Measure.dirac_apply' _ hB, inner_self_eq_norm_sq_to_K, ENNReal.toReal_pow,
        toReal_eNorm]
    · simp [hx, Measure.dirac_apply' _ hB]
  proj_univ := by simp
  proj_inter B₁ B₂ _ _ := by
    ext ξ; classical by_cases h₁ : x₀ ∈ B₁ <;> by_cases h₂ : x₀ ∈ B₂ <;> simp [h₁, h₂]

/-- Diagonal measure family of `dirac x₀ H`. -/
theorem dirac_def (x₀ : X) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    (dirac x₀ H).diag = fun ξ : H ↦ (‖ξ‖ₑ ^ 2) • Measure.dirac x₀ := (rfl)

/-- The diagonal scalar measure of `dirac x₀ H` at `ξ` is `‖ξ‖ₑ ^ 2 • Measure.dirac x₀`. -/
@[simp] theorem dirac_diag (x₀ : X) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ξ : H) : (dirac x₀ H).diag ξ = (‖ξ‖ₑ ^ 2) • Measure.dirac x₀ := (rfl)

/-- If `x₀ ∈ B` for measurable `B`, then `(dirac x₀ H).proj B hB` is the identity on `H`. -/
theorem dirac_proj_of_mem {x₀ : X} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : Set X} (hB : MeasurableSet B) (hx : x₀ ∈ B) :
    (dirac x₀ H).proj B hB = ContinuousLinearMap.id ℂ H := by
  change (by classical exact if x₀ ∈ B then ContinuousLinearMap.id ℂ H else 0) = _; simp [hx]

/-- If `x₀ ∉ B` for measurable `B`, then `(dirac x₀ H).proj B hB` is `0`. -/
theorem dirac_proj_of_notMem {x₀ : X} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : Set X} (hB : MeasurableSet B) (hx : x₀ ∉ B) :
    (dirac x₀ H).proj B hB = 0 := by
  change (by classical exact if x₀ ∈ B then ContinuousLinearMap.id ℂ H else 0) = _; simp [hx]

/-- On `ℝ`, the point-mass PVM `dirac x₀ H` is purely atomic on every subset `U : Set ℝ`. -/
theorem isPurelyAtomicOn_dirac (x₀ : ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : Set ℝ) :
    (dirac x₀ H).IsPurelyAtomicOn U := by
  rw [isPurelyAtomicOn_iff]; intro ψ
  set μ := ((dirac x₀ H).diag ψ).restrict U
  have hcompl : μ {x₀}ᶜ = 0 := by
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le
    simp [dirac_diag, Measure.dirac_apply' _ (measurableSet_singleton x₀).compl]
  by_cases hx : x₀ ∈ Measure.positiveSingletons μ
  · exact measure_mono_null (compl_subset_compl.2 (singleton_subset_iff.2 hx)) hcompl
  · have hx0 : μ {x₀} = 0 := by simpa using hx
    have hsub : (Measure.positiveSingletons μ)ᶜ ⊆ {x₀}ᶜ ∪ {x₀} := by simp
    exact measure_mono_null hsub (measure_union_null hcompl hx0)

/-- On any nontrivial Hilbert space `H`, `dirac x₀ H` is not purely absolutely continuous on
`Set.univ`. -/
theorem not_isPurelyAbsolutelyContinuousOn_dirac_univ (x₀ : ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ¬ (dirac x₀ H).IsPurelyAbsolutelyContinuousOn Set.univ := by
  rw [isPurelyAbsolutelyContinuousOn_iff]; intro hac; obtain ⟨ψ, hψ⟩ := exists_ne (0 : H)
  have h0 : ((dirac x₀ H).diag ψ).restrict Set.univ {x₀} = 0 := hac ψ Real.volume_singleton
  rw [Measure.restrict_univ, dirac_diag, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton x₀)] at h0
  simp [hψ] at h0

/-- Non-vacuity witness: on every nontrivial Hilbert space `H`, there exists a Borel PVM on `ℝ`
that is purely atomic on `Set.univ` and not purely absolutely continuous on `Set.univ`. -/
theorem exists_isPurelyAtomicOn_and_not_isPurelyAbsolutelyContinuousOn (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ∃ P : ProjValMeasure ℝ H,
      P.IsPurelyAtomicOn Set.univ ∧ ¬ P.IsPurelyAbsolutelyContinuousOn Set.univ :=
  ⟨dirac 0 H, isPurelyAtomicOn_dirac 0 H Set.univ,
    not_isPurelyAbsolutelyContinuousOn_dirac_univ 0 H⟩

end DiracPVM

section MulIndicatorPVM

variable {X : Type*} [MeasurableSpace X]

private def mulIndicatorLM (μ : Measure X) (B : Set X) (hB : MeasurableSet B) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := ((Lp.memLp f).indicator hB.nullMeasurableSet).toLp (B.indicator f)
  map_add' f g := by
    refine Lp.ext ((MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator hB.nullMeasurableSet)).trans ?_)
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [Lp.coeFn_add f g,
      MemLp.coeFn_toLp ((Lp.memLp f).indicator hB.nullMeasurableSet),
      MemLp.coeFn_toLp ((Lp.memLp g).indicator hB.nullMeasurableSet)] with x hfg hf hg
    rw [Pi.add_apply, hf, hg]
    by_cases hx : x ∈ B
    · simp only [indicator_of_mem hx]; exact hfg
    · simp [hx]
  map_smul' c f := by
    refine Lp.ext ((MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator hB.nullMeasurableSet)).trans ?_)
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    filter_upwards [Lp.coeFn_smul c f,
      MemLp.coeFn_toLp ((Lp.memLp f).indicator hB.nullMeasurableSet)] with x hcf hf
    rw [Pi.smul_apply, hf]
    by_cases hx : x ∈ B
    · simp only [indicator_of_mem hx]; exact hcf
    · simp [hx]

private def mulIndicatorCLM (μ : Measure X) (B : Set X) (hB : MeasurableSet B) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (mulIndicatorLM μ B hB).mkContinuous 1 fun f ↦ by
    rw [one_mul, mulIndicatorLM, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f hB.nullMeasurableSet)

private lemma mulIndicatorCLM_coeFn (μ : Measure X) {B : Set X} (hB : MeasurableSet B)
    (f : Lp ℂ 2 μ) : ⇑(mulIndicatorCLM μ B hB f) =ᵐ[μ] B.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hB.nullMeasurableSet)

/-- Projection-valued measure on `Lp ℂ 2 μ` acting by pointwise multiplication with measurable set
indicators, with diagonal scalar measures `d(diag f) = ‖f‖ ^ 2 dμ`. -/
def mulIndicator (μ : Measure X) : ProjValMeasure X (Lp ℂ 2 μ) where
  proj B hB := mulIndicatorCLM μ B hB
  diag f := μ.withDensity fun x ↦ ENNReal.ofReal (‖(f : X → ℂ) x‖ ^ 2)
  diag_finite f := by
    have hint : Integrable (fun x ↦ ‖(f : X → ℂ) x‖ ^ 2) μ := (Lp.memLp f).norm.integrable_sq
    refine isFiniteMeasure_withDensity (ne_of_lt (lt_of_le_of_lt ?_ hint.hasFiniteIntegral))
    refine lintegral_mono fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  inner_proj B hB f := by
    rw [L2.inner_def, withDensity_apply _ hB]
    have hae : (fun x ↦ ⟪(f : X → ℂ) x, (mulIndicatorCLM μ B hB f : X → ℂ) x⟫_ℂ) =ᵐ[μ]
        B.indicator fun x ↦ ((‖(f : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [mulIndicatorCLM_coeFn μ hB f] with x hx
      by_cases hxB : x ∈ B <;> simp [hx, hxB, inner_self_eq_norm_sq_to_K]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator hB,
      integral_complex_ofReal]
    congr 1
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((Lp.aestronglyMeasurable f).norm.pow 2).restrict)
  proj_univ := by
    ext f : 1; refine Lp.ext ?_
    filter_upwards [mulIndicatorCLM_coeFn μ MeasurableSet.univ f] with x hx; simpa using hx
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext f : 1; rw [mul_apply_eq_comp]; refine Lp.ext ?_
    filter_upwards [mulIndicatorCLM_coeFn μ hB₁ (mulIndicatorCLM μ B₂ hB₂ f),
      mulIndicatorCLM_coeFn μ hB₂ f,
      mulIndicatorCLM_coeFn μ (hB₁.inter hB₂) f] with x h1 h2 h12
    rw [h1, h12]
    by_cases hx1 : x ∈ B₁
    · simp only [indicator_of_mem hx1, h2]
      by_cases hx2 : x ∈ B₂ <;> simp [hx1, hx2]
    · simp [hx1]

/-- Diagonal measure family of `mulIndicator μ`. -/
theorem mulIndicator_def (μ : Measure X) :
    (mulIndicator μ).diag =
      fun f : Lp ℂ 2 μ ↦ μ.withDensity fun x ↦ ENNReal.ofReal (‖(f : X → ℂ) x‖ ^ 2) := (rfl)

/-- The diagonal scalar measure of `mulIndicator μ` at `f` has density `‖f x‖ ^ 2` with respect
to `μ`. -/
@[simp] theorem mulIndicator_diag (μ : Measure X) (f : Lp ℂ 2 μ) :
    (mulIndicator μ).diag f = μ.withDensity fun x ↦ ENNReal.ofReal (‖(f : X → ℂ) x‖ ^ 2) := (rfl)

/-- Multiplication by measurable indicators on `Lp ℂ 2 (volume : Measure ℝ)` is purely absolutely
continuous on every subset `U : Set ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_mulIndicator_volume (U : Set ℝ) :
    (mulIndicator (volume : Measure ℝ)).IsPurelyAbsolutelyContinuousOn U := by
  rw [isPurelyAbsolutelyContinuousOn_iff]; intro f; rw [mulIndicator_diag]
  exact Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

/-- `Lp ℂ 2 (volume : Measure ℝ)` is nontrivial, witnessed by the indicator of `[0, 1]`. -/
theorem nontrivial_lp_two_volume_real : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := by
  have hfin : (volume : Measure ℝ) (Icc 0 1) ≠ ∞ := by simp
  let f₀ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hfin (1 : ℂ)
  refine ⟨⟨f₀, 0, fun h0 ↦ ?_⟩⟩
  have hnorm : ‖f₀‖ = 0 := by rw [h0, norm_zero]
  rw [norm_indicatorConstLp (by norm_num) (by simp)] at hnorm
  simp [Real.volume_real_Icc_of_le zero_le_one] at hnorm

/-- Multiplication by measurable indicators on `Lp ℂ 2 (volume : Measure ℝ)` is not purely atomic
on `Set.univ`. -/
theorem not_isPurelyAtomicOn_mulIndicator_volume_univ :
    ¬ (mulIndicator (volume : Measure ℝ)).IsPurelyAtomicOn Set.univ := by
  rw [isPurelyAtomicOn_iff]; intro hat; have := nontrivial_lp_two_volume_real
  obtain ⟨f₀, hf₀_ne⟩ := exists_ne (0 : Lp ℂ 2 (volume : Measure ℝ))
  have hpos_empty :
      Measure.positiveSingletons
        (((mulIndicator (volume : Measure ℝ)).diag f₀).restrict Set.univ) = ∅ := by
    ext x
    simp only [Measure.mem_positiveSingletons_iff, mem_empty_iff_false, iff_false, not_not]
    exact (isPurelyAbsolutelyContinuousOn_iff _ _).1
      (isPurelyAbsolutelyContinuousOn_mulIndicator_volume Set.univ) f₀ Real.volume_singleton
  have hmass := hat f₀
  rw [hpos_empty, compl_empty, Measure.restrict_univ,
    (mulIndicator (volume : Measure ℝ)).diag_univ f₀] at hmass
  simp [hf₀_ne] at hmass

/-- Non-vacuity witness: on the nontrivial Hilbert space `Lp ℂ 2 (volume : Measure ℝ)`, there
exists a Borel PVM on `ℝ` that is purely absolutely continuous on `Set.univ` and not purely atomic
on `Set.univ`. -/
theorem exists_isPurelyAbsolutelyContinuousOn_and_not_isPurelyAtomicOn :
    Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) ∧
      ∃ P : ProjValMeasure ℝ (Lp ℂ 2 (volume : Measure ℝ)),
        P.IsPurelyAbsolutelyContinuousOn Set.univ ∧ ¬ P.IsPurelyAtomicOn Set.univ :=
  ⟨nontrivial_lp_two_volume_real, mulIndicator (volume : Measure ℝ),
    isPurelyAbsolutelyContinuousOn_mulIndicator_volume Set.univ,
    not_isPurelyAtomicOn_mulIndicator_volume_univ⟩

end MulIndicatorPVM

end TauCeti.ProjValMeasure
