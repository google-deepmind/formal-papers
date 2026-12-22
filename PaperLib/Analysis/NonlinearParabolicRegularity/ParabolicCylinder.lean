module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Compatibility
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.MoserExponent
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Distribution.TestFunction.TensorDensity
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Parabolic Cylinder `Lᵖ` Extension, Restriction, and Fubini Currying

Provides the space-time cylinder `Lᵖ` infrastructure on `ℝ^N × (0, T)` (`1 ≤ p < ∞`):
1. Linear isometry extension by zero `extZeroCylL : Lᵖ(ℝ^N × (0, T)) →ₗᵢ Lᵖ(ℝ^N × ℝ)` and
   contractive restriction `restrictCylL : Lᵖ(ℝ^N × ℝ) →L Lᵖ(ℝ^N × (0, T))`.
2. Dense tensor-product test-function submodule `tensorSubmodule N T` in `Lᵖ(ℝ^N × (0, T))`
   (`denseRange_tensorCylEmb`).
3. Contractive Fubini currying CLM `curryCylL : Lᵖ(ℝ^N × (0, T)) →L Lᵖ(0, T; Lᵖ(ℝ^N))` together
   with slice identification `coeFn_curryCylL`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace TauCeti.PDE

section CylinderTools

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The parabolic cylinder measure on `ℝ^N × (0, T)` equals the Lebesgue measure restricted to
`univ ×ˢ Ioo 0 T`. -/
theorem parabolicCylinderMeasure_univ_eq_restrict (N : ℕ) (T : ℝ) :
    parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T =
      (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)).restrict (Set.univ ×ˢ Ioo (0 : ℝ) T) := by
  rw [parabolicCylinderMeasure_def, Measure.volume_eq_prod, Measure.prod_restrict]

private lemma measurableSet_univ_prod_Ioo (N : ℕ) (T : ℝ) :
    MeasurableSet (Set.univ ×ˢ Ioo (0 : ℝ) T : Set (Euc N × ℝ)) :=
  MeasurableSet.univ.prod measurableSet_Ioo

/-- Extension by zero from `Lᵖ(ℝ^N × (0, T))` to `Lᵖ(ℝ^N × ℝ)` as a linear isometry. -/
def extZeroCylL (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →ₗᵢ[ℝ]
      Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) :=
  (TauCeti.extendByZeroRestrict ℝ (volume : Measure (Euc N × ℝ))
    (measurableSet_univ_prod_Ioo N T).nullMeasurableSet).comp
    (TauCeti.castLpₗᵢ (parabolicCylinderMeasure_univ_eq_restrict N T)).toLinearIsometry

theorem coeFn_extZeroCylL (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (extZeroCylL N T p f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) =ᵐ[volume]
      (Set.univ ×ˢ Ioo (0 : ℝ) T).indicator (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) := by
  refine (TauCeti.coeFn_extendByZeroRestrict ℝ
    (measurableSet_univ_prod_Ioo N T).nullMeasurableSet _).trans (.of_forall fun z => ?_)
  by_cases hz : z ∈ Set.univ ×ˢ Ioo (0 : ℝ) T
  · simp only [Set.indicator_of_mem hz]
    exact TauCeti.coeFn_castLpₗᵢ (parabolicCylinderMeasure_univ_eq_restrict N T) f z
  · simp [hz]

/-- Restriction from `Lᵖ(ℝ^N × ℝ)` to `Lᵖ(ℝ^N × (0, T))` as a contraction. -/
def restrictCylL (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  ContinuousLinearMap.comp
    (LinearIsometry.toContinuousLinearMap
      (TauCeti.castLpₗᵢ
        (parabolicCylinderMeasure_univ_eq_restrict N T).symm).toLinearIsometry)
    (LpToLpRestrictCLM (Euc N × ℝ) ℝ ℝ volume p (Set.univ ×ˢ Ioo (0 : ℝ) T))

theorem norm_restrictCylL_le (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖restrictCylL N T p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, restrictCylL, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  exact norm_Lp_toLp_restrict_le _ f

theorem coeFn_restrictCylL (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ))) :
    (restrictCylL N T p f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T]
      (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) := by
  refine Filter.EventuallyEq.trans (.of_forall fun z =>
    TauCeti.coeFn_castLpₗᵢ (parabolicCylinderMeasure_univ_eq_restrict N T).symm _ z) ?_
  rw [parabolicCylinderMeasure_univ_eq_restrict]
  exact LpToLpRestrictCLM_coeFn ℝ (Set.univ ×ˢ Ioo (0 : ℝ) T) f

theorem norm_extZeroCylL (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ‖extZeroCylL N T p f‖ = ‖f‖ :=
  (extZeroCylL N T p).norm_map f

/-- Linear isometry equivalence between `Lᵖ(volume.restrict univ)` and `Lᵖ(volume)` on `ℝ^N`. -/
def lpRestrictUnivEquiv (N : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp F p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))) ≃ₗᵢ[ℝ]
      Lp F p (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  TauCeti.castLpₗᵢ Measure.restrict_univ

theorem coeFn_lpRestrictUnivEquiv {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp F p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) :
    (lpRestrictUnivEquiv N F p f : EuclideanSpace ℝ (Fin N) → F)
      =ᵐ[volume] (f : EuclideanSpace ℝ (Fin N) → F) :=
  .of_forall (TauCeti.coeFn_castLpₗᵢ Measure.restrict_univ f)

theorem coeFn_lpRestrictUnivEquiv_symm {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp F p (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    ((lpRestrictUnivEquiv N F p).symm f : EuclideanSpace ℝ (Fin N) → F)
      =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
      (f : EuclideanSpace ℝ (Fin N) → F) := by
  rw [lpRestrictUnivEquiv, TauCeti.castLpₗᵢ_symm]
  exact .of_forall (TauCeti.coeFn_castLpₗᵢ Measure.restrict_univ.symm f)

@[simp]
theorem restrictCylL_extZeroCylL (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    restrictCylL N T p (extZeroCylL N T p f) = f := by
  refine Lp.ext ?_
  let gf : Euc N × ℝ → ℝ := f
  let ge : Euc N × ℝ → ℝ := extZeroCylL N T p f
  have h1 : (restrictCylL N T p (extZeroCylL N T p f) : Euc N × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (Euc N)) T] ge :=
    coeFn_restrictCylL N T p (extZeroCylL N T p f)
  have h2 : ge =ᵐ[parabolicCylinderMeasure (Set.univ : Set (Euc N)) T]
      (Set.univ ×ˢ Ioo (0 : ℝ) T).indicator gf := by
    rw [parabolicCylinderMeasure_univ_eq_restrict]
    exact ae_restrict_of_ae (coeFn_extZeroCylL N T p f)
  have h3 : (Set.univ ×ˢ Ioo (0 : ℝ) T).indicator gf
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (Euc N)) T] gf := by
    rw [parabolicCylinderMeasure_univ_eq_restrict]
    exact indicator_ae_eq_restrict (measurableSet_univ_prod_Ioo N T).nullMeasurableSet
  exact h1.trans (h2.trans h3)

/-- The open space-time cylinder `ℝ^N × (0, T)`. -/
def spaceTimeCylOpen (N : ℕ) (T : ℝ) : Opens (EuclideanSpace ℝ (Fin N) × ℝ) :=
  ⟨Set.univ ×ˢ Ioo (0 : ℝ) T, isOpen_univ.prod isOpen_Ioo⟩

@[simp]
theorem coe_spaceTimeCylOpen (N : ℕ) (T : ℝ) :
    (spaceTimeCylOpen N T : Set (EuclideanSpace ℝ (Fin N) × ℝ)) = Set.univ ×ˢ Ioo (0 : ℝ) T := by
  rfl

/-- The submodule of `𝓓(ℝ^N × (0, T), ℝ)` spanned by separated tensor products
`(x, t) ↦ b t * a x`. -/
def tensorSubmodule (N : ℕ) (T : ℝ) : Submodule ℝ 𝓓(spaceTimeCylOpen N T, ℝ) :=
  Submodule.span ℝ (Set.range fun q : 𝓓(⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩, ℝ) ×
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) =>
    TestFunction.prodSMulCLM q.1 (by rfl) q.2)

instance isFiniteMeasureOnCompacts_parabolicCylinderMeasure {N : ℕ}
    (s : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    IsFiniteMeasureOnCompacts (parabolicCylinderMeasure s T) := by
  rw [parabolicCylinderMeasure_def, Measure.prod_restrict, ← Measure.volume_eq_prod]
  infer_instance

/-- Test functions on `ℝ^N × (0, T)` have dense image in `Lᵖ(ℝ^N × (0, T))` for `1 ≤ p < ∞`. -/
theorem denseRange_ambientToLp_cyl (N : ℕ) (T : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    DenseRange (TestFunction.ambientToLp ℝ p
      (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :
      𝓓(spaceTimeCylOpen N T, ℝ) →L[ℝ]
        Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) := by
  have aux : ∀ {ν₁ ν₂ : Measure (Euc N × ℝ)} [IsFiniteMeasureOnCompacts ν₁]
      [IsFiniteMeasureOnCompacts ν₂], ν₁ = ν₂ →
      DenseRange (TestFunction.ambientToLp ℝ p ν₁ : 𝓓(spaceTimeCylOpen N T, ℝ) →L[ℝ] Lp ℝ p ν₁) →
      DenseRange (TestFunction.ambientToLp ℝ p ν₂ :
        𝓓(spaceTimeCylOpen N T, ℝ) →L[ℝ] Lp ℝ p ν₂) := by
    rintro ν _ _ _ rfl
    exact id
  exact aux (parabolicCylinderMeasure_univ_eq_restrict N T).symm
    (TestFunction.denseRange_ambientToLp_restrict (n := ⊤) (E := Euc N × ℝ) (F := ℝ)
      (Ω := spaceTimeCylOpen N T) (p := p) (μ := volume) hpt)

/-- Canonical linear embedding of the tensor-product test function submodule into
`Lᵖ(ℝ^N × (0, T))`. -/
def tensorCylEmb (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    tensorSubmodule N T →ₗ[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (TestFunction.ambientToLp ℝ p
    (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)).toLinearMap.comp
    (tensorSubmodule N T).subtype

/-- Tensor-product test functions have dense image in `Lᵖ(ℝ^N × (0, T))` for `1 ≤ p < ∞`. -/
theorem denseRange_tensorCylEmb (N : ℕ) (T : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    DenseRange (tensorCylEmb N T p) := by
  have hspan : Dense ((tensorSubmodule N T : Set 𝓓(spaceTimeCylOpen N T, ℝ))) :=
    TestFunction.dense_span_prodSMulCLM (E := Euc N) (D := ℝ)
      (Ω := (⊤ : Opens (Euc N))) (O := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩)
      (V := spaceTimeCylOpen N T) rfl
  have hamb := denseRange_ambientToLp_cyl N T (p := p) hpt
  set Φ : 𝓓(spaceTimeCylOpen N T, ℝ) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) :=
    TestFunction.ambientToLp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)
  intro f
  have h1 : Set.range (tensorCylEmb N T p) = Φ '' (tensorSubmodule N T : Set _) := by
    ext y
    simp [tensorCylEmb, Φ]
  rw [h1]
  have h2 : Set.range Φ ⊆ closure (Φ '' (tensorSubmodule N T : Set _)) := by
    have := image_closure_subset_closure_image Φ.continuous
      (s := (tensorSubmodule N T : Set _))
    simpa [hspan.closure_eq] using this
  exact closure_minimal h2 isClosed_closure (hamb f)

/-- Iterated `Lᵖ` seminorm on a parabolic cylinder: spatial norm inside, time norm outside. -/
theorem eLpNorm_cyl_eq_eLpNorm_time {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (parabolicCylinderMeasure Ω T)) :
    eLpNorm f p (parabolicCylinderMeasure Ω T) =
      eLpNorm (fun t => eLpNorm (fun x => f (x, t)) p (volume.restrict Ω)) p
        (volume.restrict (Ioo (0 : ℝ) T)) := by
  rw [parabolicCylinderMeasure_def] at hf ⊢
  exact TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hf

/-- Every spatial slice `x ↦ g (x, t)` of a continuous compactly supported function on `ℝ^N × ℝ`
belongs to `Lᵖ(μ)` for any measure `μ` finite on compact sets. -/
theorem memLp_slice_of_hasCompactSupport {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → F} (hg : Continuous g) (hgc : HasCompactSupport g)
    (t : ℝ) : MemLp (fun x => g (x, t)) p μ := by
  have hct : Continuous (fun x => g (x, t)) := hg.comp (continuous_id.prodMk continuous_const)
  have hsupp : HasCompactSupport (fun x => g (x, t)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hgc.image continuous_fst) fun x hx => ?_
    exact ⟨(x, t), subset_tsupport g hx, rfl⟩
  exact hct.memLp_of_hasCompactSupport hsupp

/-- The spatial slice curve `t ↦ (g(·, t))_{Lᵖ(μ)}` of a continuous compactly supported function is
continuous from `ℝ` into `Lᵖ(μ; F)`. -/
theorem continuous_sliceLp_of_hasCompactSupport {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin N) × ℝ → F} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Continuous (fun t : ℝ => (memLp_slice_of_hasCompactSupport (μ := μ) (p := p) hg hgc t).toLp
      (fun x => g (x, t))) := by
  set K : Set (Euc N) := Prod.fst '' tsupport g
  have hK : IsCompact K := hgc.image continuous_fst
  have hK_lt : μ K < ⊤ := hK.measure_lt_top
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hunif : UniformContinuous g := hgc.uniformContinuous_of_continuous hg
  set M : ℝ := (μ K).toReal ^ p.toReal⁻¹ + 1
  have hM_pos : 0 < M := by positivity
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1 hunif (ε / M) (div_pos hε hM_pos)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  have hsub_zero : ∀ x, x ∉ K → g (x, t) - g (x, t₀) = 0 := fun x hx => by
    have h1 : g (x, t) = 0 := by
      by_contra hne; exact hx ⟨(x, t), subset_tsupport g hne, rfl⟩
    have h2 : g (x, t₀) = 0 := by
      by_contra hne; exact hx ⟨(x, t₀), subset_tsupport g hne, rfl⟩
    simp [h1, h2]
  have hbound : eLpNorm (fun x => g (x, t) - g (x, t₀)) p μ ≤
      ENNReal.ofReal (ε / M) * (μ K) ^ p.toReal⁻¹ := by
    have hind : (fun x => g (x, t) - g (x, t₀)) =
        K.indicator (fun x => g (x, t) - g (x, t₀)) := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hsub_zero x hx]
    rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet]
    have hmeas : AEStronglyMeasurable (fun x => g (x, t) - g (x, t₀)) (μ.restrict K) :=
      ((hg.comp (continuous_id.prodMk continuous_const)).sub
        (hg.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    have hle := eLpNorm_le_of_ae_bound (μ := μ.restrict K) (p := p) hmeas (C := ε / M)
      (ae_of_all _ fun x => by
        have hd : dist (x, t) (x, t₀) < δ := by
          simpa [Prod.dist_eq, dist_self] using ht
        exact (dist_eq_norm (g (x, t)) (g (x, t₀)) ▸ hδg hd).le)
    rw [mul_comm]
    simpa [Measure.restrict_apply_univ, one_div] using hle
  have hfin : ENNReal.ofReal (ε / M) * (μ K) ^ p.toReal⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hK_lt.ne)
  calc (eLpNorm (fun x => g (x, t) - g (x, t₀)) p μ).toReal
      ≤ (ENNReal.ofReal (ε / M) * (μ K) ^ p.toReal⁻¹).toReal :=
        ENNReal.toReal_mono hfin hbound
    _ = (ε / M) * (μ K).toReal ^ p.toReal⁻¹ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hε hM_pos).le,
          ENNReal.toReal_rpow]
    _ < (ε / M) * M := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hM_pos)
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

private lemma memLp_smoothSlice {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : tensorSubmodule N T) :
    MemLp (fun t : ℝ =>
      (memLp_slice_of_hasCompactSupport (μ := volume.restrict Set.univ) (p := p)
        φ.val.continuous φ.val.hasCompactSupport t).toLp (fun x => (φ.val : Euc N × ℝ → ℝ) (x, t)))
      p (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hcont : Continuous (fun t : ℝ =>
      (memLp_slice_of_hasCompactSupport (μ := volume.restrict Set.univ) (p := p)
        φ.val.continuous φ.val.hasCompactSupport t).toLp (fun x => (φ.val : Euc N × ℝ →
            ℝ) (x, t))) :=
    continuous_sliceLp_of_hasCompactSupport φ.val.continuous φ.val.hasCompactSupport
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable B
    (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      ((ae_restrict_mem isClosed_Icc.measurableSet).mono fun t ht => hB t ht))

private def smoothSliceMap (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    tensorSubmodule N T →ₗ[ℝ]
      Lp (Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))) p
        (volume.restrict (Ioo (0 : ℝ) T)) where
  toFun φ := (memLp_smoothSlice φ).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun t => ?_)
    dsimp only [Pi.add_apply]
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun _ => rfl)
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun t => ?_)
    dsimp only [Pi.smul_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun _ => rfl)

private lemma norm_smoothSliceMap_eq {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : tensorSubmodule N T) :
    ‖smoothSliceMap N T p φ‖ = ‖tensorCylEmb N T p φ‖ := by
  change ‖(memLp_smoothSlice φ).toLp _‖ = ‖tensorCylEmb N T p φ‖
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  have h1 : eLpNorm (tensorCylEmb N T p φ) p
      (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) =
      eLpNorm (φ.val : Euc N × ℝ → ℝ) p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) :=
    eLpNorm_congr_ae (TestFunction.coeFn_ambientToLp (p := p) φ.val)
  rw [h1, eLpNorm_cyl_eq_eLpNorm_time φ.val.continuous.aestronglyMeasurable]
  rw [← eLpNorm_eNorm _ (continuous_sliceLp_of_hasCompactSupport φ.val.continuous
    φ.val.hasCompactSupport).aestronglyMeasurable]
  refine eLpNorm_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← ofReal_norm, Lp.norm_toLp]
  exact ENNReal.ofReal_toReal (memLp_slice_of_hasCompactSupport
    (μ := volume.restrict Set.univ) (p := p)
    φ.val.continuous φ.val.hasCompactSupport t).eLpNorm_ne_top

private lemma coeFn_tensorCylEmb {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : tensorSubmodule N T) :
    (tensorCylEmb N T p φ : Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure (Set.univ : Set (Euc N)) T]
      (φ.val : Euc N × ℝ → ℝ) :=
  TestFunction.coeFn_ambientToLp (p := p) φ.val

/-- Fubini currying CLM `Lᵖ(ℝ^N × (0, T)) →L[ℝ] Lᵖ(0, T; Lᵖ(ℝ^N))` for `1 ≤ p < ∞`. -/
def curryCylL (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp (Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) p
        (volume.restrict (Ioo (0 : ℝ) T)) :=
  (smoothSliceMap N T p).extendOfNorm (tensorCylEmb N T p)

theorem norm_curryCylL_le (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    ‖curryCylL N T p‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_tensorCylEmb N T hpt) zero_le_one fun φ => by
    rw [one_mul, norm_smoothSliceMap_eq]

private theorem curryCylL_tensorCylEmb (N : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (φ : tensorSubmodule N T) :
    curryCylL N T p (tensorCylEmb N T p φ) = smoothSliceMap N T p φ :=
  LinearMap.extendOfNorm_eq (denseRange_tensorCylEmb N T hpt)
    ⟨1, fun ψ => by rw [one_mul, norm_smoothSliceMap_eq]⟩ φ

private lemma ae_memLp_slice_of_cyl {N : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {g : Euc N × ℝ → ℝ}
    (hg : MemLp g p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      MemLp (fun x => g (x, t)) p (volume.restrict (Set.univ : Set (Euc N))) := by
  have hswap := Measure.measurePreserving_swap
    (μ := volume.restrict (Ioo (0 : ℝ) T))
    (ν := volume.restrict (Set.univ : Set (Euc N)))
  rw [parabolicCylinderMeasure_def] at hg
  exact (hg.comp_measurePreserving hswap).ae_memLp_prod_right

private lemma eLpNorm_sliceErr_eq {N : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {g : Euc N × ℝ → ℝ}
    (hg : MemLp g p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)) :
    eLpNorm (fun t =>
        (eLpNorm (fun x => g (x, t)) p (volume.restrict (Set.univ : Set (Euc N)))).toReal)
      p (volume.restrict (Ioo (0 : ℝ) T)) =
      eLpNorm g p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) := by
  set μX : Measure (Euc N) := volume.restrict (Set.univ : Set (Euc N))
  set νT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hswap := Measure.measurePreserving_swap (μ := νT) (ν := μX)
  have hmeas_en : AEStronglyMeasurable
      (fun t => eLpNorm (fun x => g (x, t)) p μX) νT := by
    have hgm : AEStronglyMeasurable g (μX.prod νT) := by
      rw [← parabolicCylinderMeasure_def]; exact hg.aestronglyMeasurable
    exact (hgm.comp_measurePreserving hswap).eLpNorm_prod_right
  have hmeas_real : AEStronglyMeasurable
      (fun t => (eLpNorm (fun x => g (x, t)) p μX).toReal) νT :=
    (ENNReal.measurable_toReal.comp_aemeasurable hmeas_en.aemeasurable).aestronglyMeasurable
  rw [eLpNorm_cyl_eq_eLpNorm_time hg.aestronglyMeasurable, ← eLpNorm_eNorm _ hmeas_real]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_memLp_slice_of_cyl hg] with t ht
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.eLpNorm_ne_top]

private lemma ae_eq_of_tendsto_slice_zero {N : ℕ} {μX : Measure (Euc N)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : Lp ℝ p μX) {g : Euc N → ℝ}
    {ψ : ℕ → Euc N → ℝ} (hψ_mem : ∀ k, MemLp (ψ k) p μX)
    (h1 : Tendsto (fun k => (hψ_mem k).toLp (ψ k)) atTop (𝓝 u))
    (h2 : Tendsto (fun k => (eLpNorm (fun x => ψ k x - g x) p μX).toReal) atTop (𝓝 0))
    (hfin : ∀ k, eLpNorm (fun x => ψ k x - g x) p μX ≠ ⊤) :
    (u : Euc N → ℝ) =ᵐ[μX] g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have ht1 : Tendsto (fun k => eLpNorm (fun x => (u : Euc N → ℝ) x - ψ k x) p μX)
      atTop (𝓝 0) := by
    have hn : Tendsto (fun k => ‖(hψ_mem k).toLp (ψ k) - u‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 h1
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hn
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun k => ?_
    dsimp only [Function.comp_apply]
    rw [norm_sub_rev, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u ((hψ_mem k).toLp (ψ k)), (hψ_mem k).coeFn_toLp] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have ht2 : Tendsto (fun k => eLpNorm (fun x => ψ k x - g x) p μX) atTop (𝓝 0) := by
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rw [ENNReal.ofReal_zero] at hof
    exact hof.congr fun k => ENNReal.ofReal_toReal (hfin k)
  have hsum : Tendsto (fun k =>
      eLpNorm (fun x => (u : Euc N → ℝ) x - ψ k x) p μX +
      eLpNorm (fun x => ψ k x - g x) p μX) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  have hle : ∀ k, eLpNorm (fun x => (u : Euc N → ℝ) x - g x) p μX ≤
      eLpNorm (fun x => (u : Euc N → ℝ) x - ψ k x) p μX +
      eLpNorm (fun x => ψ k x - g x) p μX := fun k => by
    have heq : (fun x => (u : Euc N → ℝ) x - g x) =
        (fun x => (u : Euc N → ℝ) x - ψ k x) + (fun x => ψ k x - g x) := by
      funext x; simp [Pi.add_apply]
    rw [heq]
    exact eLpNorm_add_le Fact.out
  have hzero : eLpNorm (fun x => (u : Euc N → ℝ) x - g x) p μX = 0 :=
    le_antisymm (ge_of_tendsto' hsum hle) zero_le
  have hsub0 := (eLpNorm_eq_zero_iff hp0).1 hzero
  filter_upwards [hsub0] with x hx
  exact sub_eq_zero.1 hx

private lemma exists_seq_tensorCylEmb_tendsto {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)) :
    ∃ φ : ℕ → tensorSubmodule N T,
      Tendsto (fun n => tensorCylEmb N T p (φ n)) atTop (𝓝 f) := by
  have hdense := denseRange_tensorCylEmb N T (p := p) hpt
  have hex : ∀ n : ℕ, ∃ ψ : tensorSubmodule N T,
      dist f (tensorCylEmb N T p ψ) < 1 / ((n : ℝ) + 1) := fun n =>
    Metric.mem_closure_range_iff.1 (hdense f) _ (one_div_pos.2 (Nat.cast_add_one_pos n))
  choose φ hφ using hex
  refine ⟨φ, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
  refine ⟨n₀, fun n hn => ?_⟩
  rw [dist_comm]
  exact (hφ n).trans_le ((one_div_le_one_div (Nat.cast_add_one_pos n)
    (Nat.cast_add_one_pos n₀)).2 (by exact_mod_cast Nat.add_le_add_right hn 1) |>.trans hn₀.le)

private lemma tendsto_eLpNorm_slice_sub_zero {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : ℕ → tensorSubmodule N T}
    {f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)}
    (hφ : Tendsto (fun k => tensorCylEmb N T p (φ k)) atTop (𝓝 f)) :
    Tendsto (fun k => eLpNorm
      (fun t => (eLpNorm (fun x => ((φ k).val : Euc N × ℝ → ℝ) (x, t) -
        (f : Euc N × ℝ → ℝ) (x, t)) p (volume.restrict (Set.univ : Set (Euc N)))).toReal)
      p (volume.restrict (Ioo (0 : ℝ) T))) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun k => ‖tensorCylEmb N T p (φ k) - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hφ
  have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  rw [ENNReal.ofReal_zero] at hof
  refine hof.congr fun k => ?_
  dsimp only [Function.comp_apply]
  have hdiff : MemLp (fun z : Euc N × ℝ => ((φ k).val : Euc N × ℝ → ℝ) z - (f : Euc N × ℝ → ℝ) z) p
      (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) :=
    ((Lp.memLp (tensorCylEmb N T p (φ k))).ae_eq (coeFn_tensorCylEmb (p := p) (φ k))).sub
      (Lp.memLp f)
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_sliceErr_eq hdiff]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (tensorCylEmb N T p (φ k)) f,
    coeFn_tensorCylEmb (p := p) (φ k)] with z h1 h2
  rw [h1, Pi.sub_apply, h2]

/-- For every `f ∈ Lᵖ(ℝ^N × (0, T))` (`1 ≤ p < ∞`), almost every time slice of `curryCylL f`
agrees a.e. in space with `x ↦ f (x, t)`. -/
theorem coeFn_curryCylL {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ((curryCylL N T p f t :
          Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) :
        EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨φ, hφ_tend⟩ := exists_seq_tensorCylEmb_tendsto hpt f
  have hcurry_tend : Tendsto (fun n => curryCylL N T p (tensorCylEmb N T p (φ n))) atTop
      (𝓝 (curryCylL N T p f)) :=
    ((curryCylL N T p).continuous.tendsto f).comp hφ_tend
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hcurry_tend).exists_seq_tendsto_ae
  have herr_tend : Tendsto (fun k => eLpNorm
      ((fun t => (eLpNorm (fun x => ((φ (ns₁ k)).val : Euc N × ℝ → ℝ) (x, t) -
        (f : Euc N × ℝ → ℝ) (x, t)) p (volume.restrict (Set.univ : Set (Euc N)))).toReal) - 0)
      p (volume.restrict (Ioo (0 : ℝ) T))) atTop (𝓝 0) := by
    simpa only [sub_zero] using
      tendsto_eLpNorm_slice_sub_zero (hφ_tend.comp hns₁_mono.tendsto_atTop)
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 herr_tend).exists_seq_tendsto_ae
  have hslice_ae : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      curryCylL N T p (tensorCylEmb N T p (φ (ns₁ (ns₂ k)))) t =
        (memLp_slice_of_hasCompactSupport
          (μ := volume.restrict (Set.univ : Set (Euc N))) (p := p)
          (φ (ns₁ (ns₂ k))).val.continuous (φ (ns₁ (ns₂ k))).val.hasCompactSupport t).toLp
          (fun x => ((φ (ns₁ (ns₂ k))).val : Euc N × ℝ → ℝ) (x, t)) := fun k => by
    rw [curryCylL_tensorCylEmb N T p hpt]
    exact (memLp_smoothSlice (φ (ns₁ (ns₂ k)))).coeFn_toLp
  have hfin_ae : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      eLpNorm (fun x => ((φ (ns₁ (ns₂ k))).val : Euc N × ℝ → ℝ) (x, t) -
        (f : Euc N × ℝ → ℝ) (x, t)) p (volume.restrict (Set.univ : Set (Euc N))) ≠ ⊤ := fun k => by
    have hdiff : MemLp (fun z : Euc N × ℝ =>
        ((φ (ns₁ (ns₂ k))).val : Euc N × ℝ → ℝ) z - (f : Euc N × ℝ → ℝ) z) p
        (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) :=
      ((Lp.memLp (tensorCylEmb N T p (φ (ns₁ (ns₂ k))))).ae_eq
        (coeFn_tensorCylEmb (p := p) (φ (ns₁ (ns₂ k))))).sub (Lp.memLp f)
    filter_upwards [ae_memLp_slice_of_cyl hdiff] with t ht
    exact ht.eLpNorm_ne_top
  filter_upwards [hns₁_ae, hns₂_ae, ae_all_iff.2 hslice_ae, ae_all_iff.2 hfin_ae]
    with t ht1 ht2 ht3 hfin
  exact ae_eq_of_tendsto_slice_zero (curryCylL N T p f t)
    (fun k => memLp_slice_of_hasCompactSupport
      (μ := volume.restrict (Set.univ : Set (Euc N))) (p := p)
      (φ (ns₁ (ns₂ k))).val.continuous (φ (ns₁ (ns₂ k))).val.hasCompactSupport t)
    ((ht1.comp hns₂_mono.tendsto_atTop).congr fun k => ht3 k) ht2 hfin

/-- Characterization of `curryCylL N T p f` by almost-everywhere equality of its time slices. -/
theorem eq_curryCylL_of_ae_slice {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)}
    {U : Lp (Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) p
      (volume.restrict (Ioo (0 : ℝ) T))}
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (U t : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t)) :
    U = curryCylL N T p f := by
  refine Lp.ext ?_
  filter_upwards [h, coeFn_curryCylL hpt f] with t ht1 ht2
  exact Lp.ext (ht1.trans ht2.symm)

/-- The cylinder embedding of a tensor test function agrees a.e. with its underlying function. -/
theorem coeFn_tensorCylEmb_eq {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : tensorSubmodule N T) :
    (tensorCylEmb N T p φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T]
      (φ.val : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :=
  TestFunction.coeFn_ambientToLp (p := p) φ.val

end CylinderTools

end TauCeti.PDE
