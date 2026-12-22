module

public import PaperLib.Geometry.Finsler.WeightedRicci

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# One-Dimensional Needle Comparison Calculus on Finsler Measure Spaces

Unconditional one-dimensional comparison calculus on Klartag–Ohta geodesic needles of smooth
Finsler measure spaces `(M, F, 𝔪)` satisfying `Ric_∞ ≥ K`, proved entirely under standard Lean
axioms without axiomatic pillars.

## Main definitions

- `PaperLib.FinslerGeometry.FinslerNeedle`: a single one-dimensional Klartag–Ohta geodesic needle
  with open convex parameter domain `I ⊆ ℝ`, minimizing unit-speed geodesic `γ`, distortion `τ`,
  transverse Jacobian `J`, and locally square-integrable logarithmic derivative `θ` satisfying the
  integrated Riccati–weighted-Ricci inequality under `Ric_∞ ≥ K`.
- `PaperLib.FinslerGeometry.FinslerNeedle.density`,
  `PaperLib.FinslerGeometry.FinslerNeedle.paramMeasure`,
  `PaperLib.FinslerGeometry.FinslerNeedle.measure`,
  `PaperLib.FinslerGeometry.FinslerNeedle.cdf`: needle density `h(t) = exp(-τ(t)) * J(t)`,
  parameter measure, pushed-forward manifold measure, and normalized CDF.
- `PaperLib.FinslerGeometry.FinslerNeedleDecomposition`: a measurable disintegration of
  `𝔪.restrict transportSet` into Finsler needles balancing a measurable function `f: M → ℝ`.
- `PaperLib.FinslerGeometry.needleRightThickening`: one-sided `ε`-thickening along a needle.

## Main results

- **Gaussian profile concavity & Taylor bound**: `hasDerivAt_gaussianIsoperimetricProfile`,
  `continuousOn_gaussianIsoperimetricProfile_Icc`, `concaveOn_gaussianIsoperimetricProfile`,
  `gaussianCDF_sub_ge_mul_profile`.
- **1D `K`-log-concavity & Caffarelli contraction**: `FinslerNeedle.log_density_le_tangent`,
  `FinslerNeedle.density_div_ge_sqrt_mul_profile`, `FinslerNeedle.gaussianQuantile_cdf_sub_ge`.

## References

- B. Klartag, *Needle decompositions in Riemannian geometry*, Mem. Amer. Math. Soc. 249 (2017),
  no. 1180, DOI `10.1090/memo/1180`.
- S. Ohta, *Needle decompositions and isoperimetric inequalities in Finsler geometry*, J. Math.
  Soc. Japan 70 (2018), no. 2, 651–693, DOI `10.2969/jmsj/07027604`.
- S. Ohta, *Comparison Finsler Geometry*, Springer Monographs in Mathematics, Springer, 2021,
  Chapters 14–15, DOI `10.1007/978-3-030-80650-7`.
-
.

Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open FinslerGeometry

namespace PaperLib.FinslerGeometry

universe u

/-! ### 1. Finsler Needles and Balanced Needle Decompositions -/

section NeedleDefinitions

/-- A single one-dimensional Klartag–Ohta geodesic needle on a smooth Finsler measure space
`(M, F, 𝔪)` satisfying `Ric_∞ ≥ K`. -/
structure FinslerNeedle (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (K : ℝ) where
  /-- The open convex parameter domain `I ⊆ ℝ` of the needle. -/
  domain : Set ℝ
  nonempty_domain : domain.Nonempty
  isOpen_domain : IsOpen domain
  convex_domain : Convex ℝ domain
  /-- Measurable parameterization `γ : ℝ → M` of the needle, smooth and unit-speed on `domain`. -/
  curve : ℝ → M
  measurable_curve : Measurable curve
  contMDiffOn_curve : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ curve domain
  unit_speed : ∀ ⦃t : ℝ⦄, t ∈ domain →
    F (curve t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1) = 1
  /-- Forward minimizing unit-speed property: `d_F(γ(s), γ(t)) = t - s` for `s ≤ t` in `domain`. -/
  dist_eq : ∀ ⦃s t : ℝ⦄, s ∈ domain → t ∈ domain → s ≤ t →
    finslerDist n F (curve s) (curve t) = t - s
  /-- Distortion `τ(t) = τ_𝔪(γ(t), γ'(t))` along the geodesic needle. -/
  distortion : ℝ → ℝ
  /-- Derivative `τ'(t) = S_𝔪(γ(t), γ'(t))` of the distortion along the needle. -/
  distortionDeriv : ℝ → ℝ
  hasDerivAt_distortion : ∀ ⦃t : ℝ⦄, t ∈ domain →
    HasDerivAt distortion (distortionDeriv t) t
  continuousOn_distortionDeriv : ContinuousOn distortionDeriv domain
  distortion_eq : ∀ ⦃t : ℝ⦄, t ∈ domain →
    distortion t = manifoldDistortion n F 𝔪 (curve t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1)
  /-- Positive transverse Jacobian factor `J(t) > 0` on `domain`. -/
  jacobian : ℝ → ℝ
  jacobian_pos : ∀ ⦃t : ℝ⦄, t ∈ domain → 0 < jacobian t
  continuousOn_jacobian : ContinuousOn jacobian domain
  /-- Logarithmic derivative `θ = (log J)'` of the transverse Jacobian factor. -/
  logJacDeriv : ℝ → ℝ
  intervalIntegrable_logJacDeriv : ∀ ⦃s t : ℝ⦄, s ∈ domain → t ∈ domain →
    IntervalIntegrable logJacDeriv volume s t
  intervalIntegrable_logJacDeriv_sq : ∀ ⦃s t : ℝ⦄, s ∈ domain → t ∈ domain →
    IntervalIntegrable (fun u ↦ logJacDeriv u ^ 2) volume s t
  log_jacobian_sub : ∀ ⦃s t : ℝ⦄, s ∈ domain → t ∈ domain →
    Real.log (jacobian t) - Real.log (jacobian s) = ∫ u in s..t, logJacDeriv u
  /-- Integrated Riccati–weighted-Ricci inequality under `Ric_∞ ≥ K`. -/
  riccati_le : ∀ ⦃s t : ℝ⦄, s ∈ domain → t ∈ domain → s ≤ t →
    logJacDeriv t - logJacDeriv s + ∫ u in s..t, logJacDeriv u ^ 2 / ((n : ℝ) - 1) ≤
      (distortionDeriv t - distortionDeriv s) - K * (t - s)

section FinslerNeedleBasic

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {𝔪 : Measure M} {K : ℝ}

/-- Parameter density `h(t) = exp(-τ(t)) * J(t)` of a `FinslerNeedle`. -/
noncomputable def FinslerNeedle.density (N : FinslerNeedle n F 𝔪 K) (t : ℝ) : ℝ :=
  Real.exp (-N.distortion t) * N.jacobian t

/-- Definitional formula for `FinslerNeedle.density`. -/
theorem FinslerNeedle.density_def (N : FinslerNeedle n F 𝔪 K) (t : ℝ) :
    N.density t = Real.exp (-N.distortion t) * N.jacobian t := by rfl

/-- One-dimensional parameter measure `dμ(t) = h(t) 1_I(t) dt` of a `FinslerNeedle`. -/
noncomputable def FinslerNeedle.paramMeasure (N : FinslerNeedle n F 𝔪 K) : Measure ℝ :=
  (volume.restrict N.domain).withDensity (fun t ↦ ENNReal.ofReal (N.density t))

/-- Definitional formula for `FinslerNeedle.paramMeasure`. -/
theorem FinslerNeedle.paramMeasure_def (N : FinslerNeedle n F 𝔪 K) :
    N.paramMeasure =
      (volume.restrict N.domain).withDensity (fun t ↦ ENNReal.ofReal (N.density t)) := by rfl

/-- Pushed-forward needle measure `γ_* μ` on `M`. -/
noncomputable def FinslerNeedle.measure (N : FinslerNeedle n F 𝔪 K) : Measure M :=
  N.paramMeasure.map N.curve

/-- Definitional formula for `FinslerNeedle.measure`. -/
theorem FinslerNeedle.measure_def (N : FinslerNeedle n F 𝔪 K) :
    N.measure = N.paramMeasure.map N.curve := by rfl

/-- The parameter density of a Finsler needle is strictly positive on its domain. -/
theorem FinslerNeedle.density_pos (N : FinslerNeedle n F 𝔪 K) {t : ℝ} (ht : t ∈ N.domain) :
    0 < N.density t :=
  mul_pos (Real.exp_pos _) (N.jacobian_pos ht)

/-- The distortion of a Finsler needle is continuous on its domain. -/
theorem FinslerNeedle.continuousOn_distortion (N : FinslerNeedle n F 𝔪 K) :
    ContinuousOn N.distortion N.domain :=
  fun _ ht ↦ (N.hasDerivAt_distortion ht).continuousAt.continuousWithinAt

/-- The parameter density of a Finsler needle is continuous on its domain. -/
theorem FinslerNeedle.continuousOn_density (N : FinslerNeedle n F 𝔪 K) :
    ContinuousOn N.density N.domain :=
  (Real.continuous_exp.comp_continuousOn N.continuousOn_distortion.neg).mul N.continuousOn_jacobian

/-- The parameter measure of any measurable set `S ⊆ ℝ` equals the Lebesgue integral of `density`
over `S ∩ N.domain`. -/
theorem FinslerNeedle.paramMeasure_apply (N : FinslerNeedle n F 𝔪 K) {S : Set ℝ}
    (hS : MeasurableSet S) :
    N.paramMeasure S = ∫⁻ t in S ∩ N.domain, ENNReal.ofReal (N.density t) := by
  rw [FinslerNeedle.paramMeasure_def, withDensity_apply _ hS, Measure.restrict_restrict hS]

/-- The parameter measure of a Finsler needle is supported on its domain. -/
@[simp]
theorem FinslerNeedle.paramMeasure_compl_domain (N : FinslerNeedle n F 𝔪 K) :
    N.paramMeasure N.domainᶜ = 0 := by
  rw [N.paramMeasure_apply N.isOpen_domain.measurableSet.compl, compl_inter_self,
    setLIntegral_empty]

/-- Singletons have zero needle parameter measure. -/
@[simp]
theorem FinslerNeedle.paramMeasure_singleton (N : FinslerNeedle n F 𝔪 K) (t : ℝ) :
    N.paramMeasure {t} = 0 := by
  rw [N.paramMeasure_apply (measurableSet_singleton t)]
  exact setLIntegral_measure_zero _ _
    (measure_mono_null Set.inter_subset_left (measure_singleton t))

/-- Every nonempty open subset of `N.domain` has strictly positive needle parameter measure. -/
theorem FinslerNeedle.paramMeasure_pos_of_open_nonempty (N : FinslerNeedle n F 𝔪 K) {U : Set ℝ}
    (hU_open : IsOpen U) (hU_sub : U ⊆ N.domain) (hU_ne : U.Nonempty) :
    0 < N.paramMeasure U := by
  obtain ⟨t₀, ht₀⟩ := hU_ne
  rw [N.paramMeasure_apply hU_open.measurableSet, Set.inter_eq_left.mpr hU_sub]
  have hpos : 0 < ENNReal.ofReal (N.density t₀) :=
    ENNReal.ofReal_pos.mpr (N.density_pos (hU_sub ht₀))
  have hcont : ContinuousAt (fun t ↦ ENNReal.ofReal (N.density t)) t₀ :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (N.continuousOn_density.continuousAt (N.isOpen_domain.mem_nhds (hU_sub ht₀)))
  have hnhds : ∀ᶠ t in 𝓝 t₀,
      t ∈ U ∧ ENNReal.ofReal (N.density t₀) / 2 < ENNReal.ofReal (N.density t) :=
    Filter.inter_mem (hU_open.mem_nhds ht₀)
      (hcont.eventually (Ioi_mem_nhds (ENNReal.half_lt_self hpos.ne' ENNReal.ofReal_ne_top)))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hnhds
  have hIoo_sub : Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ U := fun t ht ↦
    (hδ_prop (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
  have hle : (ENNReal.ofReal (N.density t₀) / 2) * volume (Set.Ioo (t₀ - δ) (t₀ + δ)) ≤
      ∫⁻ t in U, ENNReal.ofReal (N.density t) := by
    calc (ENNReal.ofReal (N.density t₀) / 2) * volume (Set.Ioo (t₀ - δ) (t₀ + δ))
        = ∫⁻ _ in Set.Ioo (t₀ - δ) (t₀ + δ), (ENNReal.ofReal (N.density t₀) / 2) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ t in Set.Ioo (t₀ - δ) (t₀ + δ), ENNReal.ofReal (N.density t) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact (hδ_prop (by
              rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.le
      _ ≤ ∫⁻ t in U, ENNReal.ofReal (N.density t) := lintegral_mono_set hIoo_sub
  have hvol_pos : 0 < volume (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hhalf_pos : 0 < ENNReal.ofReal (N.density t₀) / 2 :=
    ENNReal.div_pos hpos.ne' (by norm_num)
  exact lt_of_lt_of_le (ENNReal.mul_pos hhalf_pos.ne' hvol_pos.ne') hle

/-- Every Finsler needle has strictly positive total parameter measure. -/
theorem FinslerNeedle.paramMeasure_univ_pos (N : FinslerNeedle n F 𝔪 K) :
    0 < N.paramMeasure Set.univ :=
  lt_of_lt_of_le (N.paramMeasure_pos_of_open_nonempty N.isOpen_domain Subset.rfl N.nonempty_domain)
    (measure_mono (subset_univ _))

/-- Evaluation of `N.measure` on a measurable set `E ⊆ M`. -/
theorem FinslerNeedle.measure_apply (N : FinslerNeedle n F 𝔪 K) {E : Set M}
    (hE : MeasurableSet E) :
    N.measure E = N.paramMeasure (N.curve ⁻¹' E) := by
  rw [FinslerNeedle.measure_def, Measure.map_apply N.measurable_curve hE]

/-- Evaluation of `N.measure` on `Set.univ` equals `N.paramMeasure Set.univ`. -/
@[simp]
theorem FinslerNeedle.measure_univ (N : FinslerNeedle n F 𝔪 K) :
    N.measure Set.univ = N.paramMeasure Set.univ := by
  rw [N.measure_apply MeasurableSet.univ, preimage_univ]

/-- The logarithmic derivative `m(u) = θ(u) - τ'(u)` of the needle density `h(u)`. -/
noncomputable def FinslerNeedle.logDensityDeriv (N : FinslerNeedle n F 𝔪 K) (u : ℝ) : ℝ :=
  N.logJacDeriv u - N.distortionDeriv u

/-- Definitional formula for `FinslerNeedle.logDensityDeriv`. -/
theorem FinslerNeedle.logDensityDeriv_def (N : FinslerNeedle n F 𝔪 K) (u : ℝ) :
    N.logDensityDeriv u = N.logJacDeriv u - N.distortionDeriv u := by rfl

/-- Fundamental theorem of calculus for `log ∘ N.density` on `N.domain`. -/
theorem FinslerNeedle.log_density_sub (N : FinslerNeedle n F 𝔪 K) {s t : ℝ}
    (hs : s ∈ N.domain) (ht : t ∈ N.domain) :
    Real.log (N.density t) - Real.log (N.density s) = ∫ u in s..t, N.logDensityDeriv u := by
  have hIcc : Set.uIcc s t ⊆ N.domain := N.convex_domain.ordConnected.uIcc_subset hs ht
  have hτ_int : IntervalIntegrable N.distortionDeriv volume s t :=
    (N.continuousOn_distortionDeriv.mono hIcc).intervalIntegrable
  have hτ_ftc : ∫ u in s..t, N.distortionDeriv u = N.distortion t - N.distortion s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ N.hasDerivAt_distortion (hIcc hu)) hτ_int
  have hlog : ∀ u ∈ N.domain, Real.log (N.density u) = -N.distortion u + Real.log (N.jacobian u) :=
    fun u hu ↦ by
      rw [FinslerNeedle.density_def, Real.log_mul (Real.exp_pos _).ne' (N.jacobian_pos hu).ne',
        Real.log_exp]
  rw [hlog t ht, hlog s hs,
    show (-N.distortion t + Real.log (N.jacobian t)) - (-N.distortion s + Real.log (N.jacobian s)) =
      (Real.log (N.jacobian t) - Real.log (N.jacobian s)) - (N.distortion t - N.distortion s) by
        ring,
    N.log_jacobian_sub hs ht, ← hτ_ftc,
    ← intervalIntegral.integral_sub (N.intervalIntegrable_logJacDeriv hs ht) hτ_int]
  rfl

/-- One-dimensional right `ε`-thickening `{t ∈ I | ∃ s ∈ A, 0 ≤ t - s < ε}` inside a domain `I`. -/
def needleRightThickening (I A : Set ℝ) (ε : ℝ) : Set ℝ :=
  {t ∈ I | ∃ s ∈ A, 0 ≤ t - s ∧ t - s < ε}

/-- Definitional formula for `needleRightThickening`. -/
theorem needleRightThickening_def (I A : Set ℝ) (ε : ℝ) :
    needleRightThickening I A ε = {t ∈ I | ∃ s ∈ A, 0 ≤ t - s ∧ t - s < ε} := by rfl

end FinslerNeedleBasic

/-- A Klartag–Ohta balanced needle decomposition of `(M, F, 𝔪)` for a measurable function
`f : M → ℝ` under `Ric_∞ ≥ K`. -/
structure FinslerNeedleDecomposition (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (K : ℝ)
    (f : M → ℝ) where
  /-- Index space of needles. -/
  Index : Type u
  /-- Measurable space structure on `Index`. -/
  [measSpace : MeasurableSpace Index]
  /-- Disintegration measure `ν` on `Index`. -/
  indexMeasure : Measure Index
  /-- Measurable transport set `𝒯 ⊆ M`. -/
  transportSet : Set M
  measurableSet_transportSet : MeasurableSet transportSet
  /-- `f` vanishes `𝔪`-a.e. outside `transportSet`. -/
  ae_eq_zero_of_notMem : ∀ᵐ x ∂𝔪, x ∉ transportSet → f x = 0
  /-- The family of Finsler needles indexed by `Index`. -/
  needle : Index → FinslerNeedle n F 𝔪 K
  /-- Measurability of the needle measure kernel on Borel subsets of `M`. -/
  measurable_measure : ∀ ⦃E : Set M⦄, MeasurableSet E →
    Measurable (fun q ↦ (needle q).measure E)
  /-- Disintegration identity `𝔪(E ∩ 𝒯) = ∫_Q 𝔪_q(E) dν(q)` for all measurable `E ⊆ M`. -/
  disintegration : ∀ ⦃E : Set M⦄, MeasurableSet E →
    𝔪 (E ∩ transportSet) = ∫⁻ q, (needle q).measure E ∂indexMeasure
  /-- `f ∘ γ_q` is integrable on `ν`-a.e. needle. -/
  ae_integrable : ∀ᵐ q ∂indexMeasure,
    Integrable (fun t ↦ f ((needle q).curve t)) (needle q).paramMeasure
  /-- Zero-mean balance `∫ f ∘ γ_q dμ_q = 0` on `ν`-a.e. needle. -/
  ae_integral_eq_zero : ∀ᵐ q ∂indexMeasure,
    ∫ t, f ((needle q).curve t) ∂(needle q).paramMeasure = 0
  /-- Forward monotonicity `∫_{(-∞, s]} f ∘ γ_q dμ_q ≥ 0` for all `s ∈ I_q` on `ν`-a.e. needle. -/
  ae_integral_Iic_nonneg : ∀ᵐ q ∂indexMeasure, ∀ s ∈ (needle q).domain,
    0 ≤ ∫ t in Set.Iic s, f ((needle q).curve t) ∂(needle q).paramMeasure

end NeedleDefinitions

/-! ### 2. Gaussian Profile Concavity and Second-Order Taylor Bound -/

section GaussianProfileCalculus

/-- Derivative of the Gaussian isoperimetric profile on `(0, 1)`:
`HasDerivAt gaussianIsoperimetricProfile (-gaussianQuantile p) p`. -/
theorem hasDerivAt_gaussianIsoperimetricProfile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt gaussianIsoperimetricProfile (-gaussianQuantile p) p := by
  have hev : gaussianIsoperimetricProfile =ᶠ[𝓝 p]
      fun q ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(gaussianQuantile q) ^ 2 / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
    exact gaussianIsoperimetricProfile_of_mem_Ioo hq
  have hq : HasDerivAt gaussianQuantile (gaussianIsoperimetricProfile p)⁻¹ p :=
    hasDerivAt_gaussianQuantile hp
  have hsq : HasDerivAt (fun q ↦ -(gaussianQuantile q) ^ 2 / 2)
      (-(2 * gaussianQuantile p * (gaussianIsoperimetricProfile p)⁻¹) / 2) p :=
    (((hq.pow 2).neg).div_const 2).congr_deriv (by ring)
  have hexp : HasDerivAt
      (fun q ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(gaussianQuantile q) ^ 2 / 2))
      ((1 / Real.sqrt (2 * Real.pi)) *
        (Real.exp (-(gaussianQuantile p) ^ 2 / 2) *
          (-(2 * gaussianQuantile p * (gaussianIsoperimetricProfile p)⁻¹) / 2))) p :=
    (hsq.exp).const_mul (1 / Real.sqrt (2 * Real.pi))
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hI_eq := gaussianIsoperimetricProfile_of_mem_Ioo hp
  have hI_ne := (gaussianIsoperimetricProfile_pos hp).ne'
  calc (1 / Real.sqrt (2 * Real.pi)) *
        (Real.exp (-(gaussianQuantile p) ^ 2 / 2) *
          (-(2 * gaussianQuantile p * (gaussianIsoperimetricProfile p)⁻¹) / 2))
      = ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(gaussianQuantile p) ^ 2 / 2)) *
          (-(gaussianQuantile p) * (gaussianIsoperimetricProfile p)⁻¹) := by ring
    _ = gaussianIsoperimetricProfile p *
          (-(gaussianQuantile p) * (gaussianIsoperimetricProfile p)⁻¹) := by rw [← hI_eq]
    _ = -gaussianQuantile p := by field_simp [hI_ne]

/-- As `p → 0⁺`, `gaussianQuantile p → -∞`. -/
theorem tendsto_gaussianQuantile_nhdsGT_zero :
    Tendsto gaussianQuantile (𝓝[>] 0) atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  have hpos : 0 < gaussianCDF M := gaussianCDF_pos M
  filter_upwards [Ioo_mem_nhdsGT hpos] with p hp
  have hp_mem : p ∈ Set.Ioo 0 1 := ⟨hp.1, hp.2.trans (gaussianCDF_lt_one M)⟩
  have hlt := strictMonoOn_gaussianQuantile hp_mem (gaussianCDF_mem_Ioo M) hp.2
  rw [gaussianQuantile_gaussianCDF] at hlt
  exact hlt.le

/-- As `p → 1⁻`, `gaussianQuantile p → +∞`. -/
theorem tendsto_gaussianQuantile_nhdsLT_one :
    Tendsto gaussianQuantile (𝓝[<] 1) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hlt : gaussianCDF M < 1 := gaussianCDF_lt_one M
  filter_upwards [Ioo_mem_nhdsLT hlt] with p hp
  have hp_mem : p ∈ Set.Ioo 0 1 := ⟨(gaussianCDF_pos M).trans hp.1, hp.2⟩
  have h := strictMonoOn_gaussianQuantile (gaussianCDF_mem_Ioo M) hp_mem hp.1
  rw [gaussianQuantile_gaussianCDF] at h
  exact h.le

/-- `gaussianIsoperimetricProfile` is continuous on the closed unit interval `[0, 1]`. -/
theorem continuousOn_gaussianIsoperimetricProfile_Icc :
    ContinuousOn gaussianIsoperimetricProfile (Set.Icc 0 1) := by
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [ContinuousWithinAt, gaussianIsoperimetricProfile_zero]
    have hgt : Tendsto gaussianIsoperimetricProfile (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hev : gaussianIsoperimetricProfile =ᶠ[𝓝[>] (0 : ℝ)]
          fun q ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(gaussianQuantile q) ^ 2 / 2) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
        exact gaussianIsoperimetricProfile_of_mem_Ioo hq
      rw [tendsto_congr' hev]
      have hsq : Tendsto (fun q ↦ -(gaussianQuantile q) ^ 2 / 2) (𝓝[>] (0 : ℝ)) atBot := by
        have hneg : Tendsto (fun q ↦ -gaussianQuantile q) (𝓝[>] (0 : ℝ)) atTop :=
          tendsto_neg_atBot_atTop.comp tendsto_gaussianQuantile_nhdsGT_zero
        have hmul : Tendsto (fun q ↦ (-gaussianQuantile q) * (-gaussianQuantile q))
            (𝓝[>] (0 : ℝ)) atTop := hneg.atTop_mul_atTop₀ hneg
        have hdiv : Tendsto (fun q ↦ -((-gaussianQuantile q) * (-gaussianQuantile q) / 2))
            (𝓝[>] (0 : ℝ)) atBot :=
          tendsto_neg_atTop_atBot.comp (hmul.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        refine hdiv.congr fun q ↦ by ring
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (1 / Real.sqrt (2 * Real.pi))
    rw [Metric.tendsto_nhdsWithin_nhds] at hgt ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := hgt ε hε
    refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · simpa [gaussianIsoperimetricProfile_zero] using hε
    · exact hδ_prop hq0 hdist
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rw [ContinuousWithinAt, gaussianIsoperimetricProfile_one]
      have hlt : Tendsto gaussianIsoperimetricProfile (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hev : gaussianIsoperimetricProfile =ᶠ[𝓝[<] (1 : ℝ)]
            fun q ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(gaussianQuantile q) ^ 2 / 2) := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
          exact gaussianIsoperimetricProfile_of_mem_Ioo hq
        rw [tendsto_congr' hev]
        have hsq : Tendsto (fun q ↦ -(gaussianQuantile q) ^ 2 / 2) (𝓝[<] (1 : ℝ)) atBot := by
          have hmul : Tendsto (fun q ↦ gaussianQuantile q * gaussianQuantile q)
              (𝓝[<] (1 : ℝ)) atTop :=
            tendsto_gaussianQuantile_nhdsLT_one.atTop_mul_atTop₀
              tendsto_gaussianQuantile_nhdsLT_one
          have hdiv : Tendsto (fun q ↦ -(gaussianQuantile q * gaussianQuantile q / 2))
              (𝓝[<] (1 : ℝ)) atBot :=
            tendsto_neg_atTop_atBot.comp (hmul.atTop_div_const (by norm_num : (0 : ℝ) < 2))
          refine hdiv.congr fun q ↦ by ring
        simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (1 / Real.sqrt (2 * Real.pi))
      rw [Metric.tendsto_nhdsWithin_nhds] at hlt ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := hlt ε hε
      refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hq.2 with rfl | hq1
      · simpa [gaussianIsoperimetricProfile_one] using hε
      · exact hδ_prop hq1 hdist
    · exact (continuousOn_gaussianIsoperimetricProfile_Ioo.continuousAt
        (isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩)).continuousWithinAt

/-- The Gaussian isoperimetric profile `I = φ ∘ Φ⁻¹` is concave on `[0, 1]`. -/
theorem concaveOn_gaussianIsoperimetricProfile :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) gaussianIsoperimetricProfile := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc (0 : ℝ) 1)
    continuousOn_gaussianIsoperimetricProfile_Icc ?_ ?_
  · rw [interior_Icc]
    exact fun p hp ↦
      (hasDerivAt_gaussianIsoperimetricProfile hp).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro p hp q hq hpq
    rw [(hasDerivAt_gaussianIsoperimetricProfile hp).deriv,
      (hasDerivAt_gaussianIsoperimetricProfile hq).deriv]
    exact neg_le_neg (strictMonoOn_gaussianQuantile.monotoneOn hp hq hpq)

/-- Concavity ray inequality from `0`: for `0 ≤ p ≤ q ≤ 1` with `0 < q`,
`(p / q) * I(q) ≤ I(p)`. -/
theorem mul_gaussianIsoperimetricProfile_le_left {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) (hq0 : 0 < q) :
    (p / q) * gaussianIsoperimetricProfile q ≤ gaussianIsoperimetricProfile p := by
  have ha : 0 ≤ 1 - p / q := sub_nonneg.mpr ((div_le_one hq0).mpr hpq)
  have hb : 0 ≤ p / q := div_nonneg hp0 hq0.le
  have hab : (1 - p / q) + p / q = 1 := by ring
  have hcomb : (1 - p / q) • (0 : ℝ) + (p / q) • q = p := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hq0.ne']
  have h := concaveOn_gaussianIsoperimetricProfile.2
    ⟨le_rfl, zero_le_one⟩ ⟨hq0.le, hq1⟩ ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul, gaussianIsoperimetricProfile_zero, mul_zero, zero_add] at h
  exact h

/-- Concavity ray inequality from `1`: for `0 ≤ p ≤ q ≤ 1` with `p < 1`,
`((1 - q) / (1 - p)) * I(p) ≤ I(q)`. -/
theorem mul_gaussianIsoperimetricProfile_le_right {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) (hp1 : p < 1) :
    ((1 - q) / (1 - p)) * gaussianIsoperimetricProfile p ≤ gaussianIsoperimetricProfile q := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have ha : 0 ≤ (1 - q) / (1 - p) := div_nonneg (sub_nonneg.mpr hq1) h1p.le
  have hb : 0 ≤ (q - p) / (1 - p) := div_nonneg (sub_nonneg.mpr hpq) h1p.le
  have hab : (1 - q) / (1 - p) + (q - p) / (1 - p) = 1 := by field_simp [h1p.ne']; ring
  have hcomb : ((1 - q) / (1 - p)) • p + ((q - p) / (1 - p)) • (1 : ℝ) = q := by
    simp only [smul_eq_mul, mul_one]; field_simp [h1p.ne']; ring
  have h := concaveOn_gaussianIsoperimetricProfile.2
    ⟨hp0, hp1.le⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul, gaussianIsoperimetricProfile_one, mul_zero, add_zero] at h
  exact h

/-- Uniform Lipschitz bound `|φ'(z)| ≤ 1` for the standard Gaussian density `φ`. -/
private lemma abs_gaussianPDF_deriv_le_one (z : ℝ) :
    |(1 / Real.sqrt (2 * Real.pi)) * (-(z * Real.exp (-(z ^ 2) / 2)))| ≤ 1 := by
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith [Real.two_le_pi]
  have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hpi (by positivity)
  have h2 : |z| ≤ Real.exp (z ^ 2 / 2) := by
    have hsq : |z| ≤ z ^ 2 / 2 + 1 := by
      have hnn : 0 ≤ (|z| - 1) ^ 2 := sq_nonneg _
      have habs : |z| ^ 2 = z ^ 2 := sq_abs z
      nlinarith
    exact hsq.trans (Real.add_one_le_exp (z ^ 2 / 2))
  have h3 : |z| * Real.exp (-(z ^ 2) / 2) ≤ 1 := by
    rw [show -(z ^ 2) / 2 = -(z ^ 2 / 2) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using h2)
  rw [abs_mul, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi)),
    abs_of_pos (Real.exp_pos _)]
  calc (1 / Real.sqrt (2 * Real.pi)) * (|z| * Real.exp (-(z ^ 2) / 2))
      ≤ 1 * 1 := mul_le_mul h1 h3 (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- Uniform second-order Taylor lower bound for the Gaussian CDF: for every `u ∈ (0, 1)` and
`h ≥ 0`, `u - Φ(Φ⁻¹(u) - h) ≥ I(u) * h - h² / 2`. -/
theorem gaussianCDF_sub_ge_mul_profile {u : ℝ} (hu : u ∈ Set.Ioo 0 1) {h : ℝ} (hh : 0 ≤ h) :
    gaussianIsoperimetricProfile u * h - h ^ 2 / 2 ≤
      u - gaussianCDF (gaussianQuantile u - h) := by
  set x := gaussianQuantile u
  let φ : ℝ → ℝ := fun z ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2)
  have hφ_deriv : ∀ z : ℝ, HasDerivAt φ
      ((1 / Real.sqrt (2 * Real.pi)) * (-(z * Real.exp (-(z ^ 2) / 2)))) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ -(w ^ 2) / 2) (-z) z :=
      (((hasDerivAt_pow 2 z).neg).div_const 2).congr_deriv (by ring)
    exact ((h1.exp).const_mul (1 / Real.sqrt (2 * Real.pi))).congr_deriv (by ring)
  have hφ_lip : ∀ s t : ℝ, |φ s - φ t| ≤ |s - t| := fun s t ↦ by
    have hlip : LipschitzWith 1 φ :=
      lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hφ_deriv z).differentiableAt) fun z ↦ by
        rw [(hφ_deriv z).deriv]
        exact_mod_cast abs_gaussianPDF_deriv_le_one z
    simpa [Real.dist_eq] using hlip.dist_le_mul s t
  let G : ℝ → ℝ := fun t ↦
    gaussianCDF x - gaussianCDF (x - t) - φ x * t + t ^ 2 / 2
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (φ (x - t) - φ x + t) t := fun t ↦ by
    have hsub : HasDerivAt (fun w : ℝ ↦ x - w) (-1) t :=
      (hasDerivAt_id t).const_sub x
    have hcdf : HasDerivAt (fun w : ℝ ↦ gaussianCDF (x - w)) (φ (x - t) * (-1)) t :=
      (hasDerivAt_gaussianCDF (x - t)).comp t hsub
    have hlin : HasDerivAt (fun w : ℝ ↦ φ x * w) (φ x * 1) t :=
      (hasDerivAt_id t).const_mul (φ x)
    have hquad : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) (2 * t / 2) t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have h1 := ((hasDerivAt_const t (gaussianCDF x)).sub hcdf).sub hlin
    exact (h1.add hquad).congr_deriv (by ring)
  have hG_mono : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hG_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hG_deriv t).deriv]
    have hbound : |φ (x - t) - φ x| ≤ t := by
      have h := hφ_lip (x - t) x
      rwa [show x - t - x = -t by ring, abs_neg, abs_of_pos ht] at h
    linarith [(abs_le.mp hbound).1]
  have hG0 : G 0 ≤ G h := hG_mono Set.self_mem_Ici hh hh
  have hG0_val : G 0 = 0 := by simp [G]
  have hφx : φ x = gaussianIsoperimetricProfile u :=
    (gaussianIsoperimetricProfile_of_mem_Ioo hu).symm
  have hcdf_x : gaussianCDF x = u := gaussianCDF_gaussianQuantile hu
  rw [hG0_val] at hG0
  simp only [G, hφx, hcdf_x] at hG0
  linarith

end GaussianProfileCalculus

/-! ### 3. One-Dimensional `K`-Log-Concavity and Caffarelli Contraction on Needles -/

section NeedleCaffarelli

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {𝔪 : Measure M} {K : ℝ}

/-- Under `1 ≤ n`, the shifted logarithmic derivative `u ↦ m(u) + K * u` of a Finsler needle is
antitone on `N.domain`. -/
theorem FinslerNeedle.antitoneOn_logDensityDeriv_add (hn : 1 ≤ n)
    (N : FinslerNeedle n F 𝔪 K) :
    AntitoneOn (fun u ↦ N.logDensityDeriv u + K * u) N.domain := by
  intro s hs t ht hst
  have hric := N.riccati_le hs ht hst
  have hnn : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hint_nn : 0 ≤ ∫ u in s..t, N.logJacDeriv u ^ 2 / ((n : ℝ) - 1) :=
    intervalIntegral.integral_nonneg hst fun u _ ↦ div_nonneg (sq_nonneg _) hnn
  simp only [FinslerNeedle.logDensityDeriv_def]
  linarith

/-- One-dimensional `K`-log-concavity tangent upper bound: for `1 ≤ n` and all `t₀, t ∈ N.domain`,
`log h(t) - log h(t₀) ≤ m(t₀) * (t - t₀) - (K / 2) * (t - t₀)²`. -/
theorem FinslerNeedle.log_density_le_tangent (hn : 1 ≤ n) (N : FinslerNeedle n F 𝔪 K)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ N.domain) (ht : t ∈ N.domain) :
    Real.log (N.density t) - Real.log (N.density t₀) ≤
      N.logDensityDeriv t₀ * (t - t₀) - (K / 2) * (t - t₀) ^ 2 := by
  rw [N.log_density_sub ht₀ ht]
  have hIcc : Set.uIcc t₀ t ⊆ N.domain := N.convex_domain.ordConnected.uIcc_subset ht₀ ht
  have hm_int : IntervalIntegrable N.logDensityDeriv volume t₀ t :=
    (N.intervalIntegrable_logJacDeriv ht₀ ht).sub
      (N.continuousOn_distortionDeriv.mono hIcc).intervalIntegrable
  have hlin_int : IntervalIntegrable
      (fun u ↦ N.logDensityDeriv t₀ - K * (u - t₀)) volume t₀ t :=
    (continuous_const.sub
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable t₀ t
  have hlin_val : ∫ u in t₀..t, (N.logDensityDeriv t₀ - K * (u - t₀)) =
      N.logDensityDeriv t₀ * (t - t₀) - (K / 2) * (t - t₀) ^ 2 := by
    have hderiv : ∀ u ∈ Set.uIcc t₀ t,
        HasDerivAt (fun w ↦ N.logDensityDeriv t₀ * (w - t₀) - (K / 2) * (w - t₀) ^ 2)
          (N.logDensityDeriv t₀ - K * (u - t₀)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ w - t₀) 1 u := (hasDerivAt_id u).sub_const t₀
      have h2 := (h1.const_mul (N.logDensityDeriv t₀)).sub ((h1.pow 2).const_mul (K / 2))
      exact h2.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int]
    ring
  rw [← hlin_val]
  rcases le_total t₀ t with hle | hle
  · refine intervalIntegral.integral_mono_on hle hm_int hlin_int fun u hu ↦ ?_
    have hu_dom : u ∈ N.domain := N.convex_domain.ordConnected.out ht₀ ht hu
    have hant := N.antitoneOn_logDensityDeriv_add hn ht₀ hu_dom hu.1
    linarith
  · rw [intervalIntegral.integral_symm t t₀, intervalIntegral.integral_symm t t₀]
    refine neg_le_neg
      (intervalIntegral.integral_mono_on hle hlin_int.symm hm_int.symm fun u hu ↦ ?_)
    have hu_dom : u ∈ N.domain := N.convex_domain.ordConnected.out ht ht₀ hu
    have hant := N.antitoneOn_logDensityDeriv_add hn hu_dom ht₀ hu.2
    linarith

/-- Normalized cumulative distribution function `F(t) = Z⁻¹ * μ((-∞, t])` of a Finsler needle. -/
noncomputable def FinslerNeedle.cdf (N : FinslerNeedle n F 𝔪 K) (t : ℝ) : ℝ :=
  (N.paramMeasure (Set.Iic t)).toReal / (N.paramMeasure Set.univ).toReal

/-- Definitional formula for `FinslerNeedle.cdf`. -/
theorem FinslerNeedle.cdf_def (N : FinslerNeedle n F 𝔪 K) (t : ℝ) :
    N.cdf t = (N.paramMeasure (Set.Iic t)).toReal / (N.paramMeasure Set.univ).toReal := by rfl

/-- `N.cdf` is monotone increasing on `ℝ`. -/
theorem FinslerNeedle.mono_cdf (N : FinslerNeedle n F 𝔪 K)
    (hfin : N.paramMeasure Set.univ ≠ ⊤) : Monotone N.cdf := by
  intro s t hst
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _)))
    (measure_mono (Set.Iic_subset_Iic.mpr hst))

/-- On `N.domain`, `N.cdf t` lies strictly inside `(0, 1)`. -/
theorem FinslerNeedle.cdf_mem_Ioo (N : FinslerNeedle n F 𝔪 K)
    (hfin : N.paramMeasure Set.univ ≠ ⊤) {t : ℝ} (ht : t ∈ N.domain) :
    N.cdf t ∈ Set.Ioo 0 1 := by
  have hZ_pos : 0 < (N.paramMeasure Set.univ).toReal :=
    ENNReal.toReal_pos N.paramMeasure_univ_pos.ne' hfin
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp N.isOpen_domain t ht
  have hleft_sub : Set.Ioo (t - δ) t ⊆ N.domain := fun u hu ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hright_sub : Set.Ioo t (t + δ) ⊆ N.domain := fun u hu ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hleft_pos : 0 < N.paramMeasure (Set.Iic t) := by
    refine lt_of_lt_of_le
      (N.paramMeasure_pos_of_open_nonempty isOpen_Ioo hleft_sub
        ⟨t - δ / 2, by linarith, by linarith⟩)
      (measure_mono fun u hu ↦ hu.2.le)
  have hright_pos : 0 < N.paramMeasure (Set.Ioi t) := by
    refine lt_of_lt_of_le
      (N.paramMeasure_pos_of_open_nonempty isOpen_Ioo hright_sub
        ⟨t + δ / 2, by linarith, by linarith⟩)
      (measure_mono fun u hu ↦ hu.1)
  have hadd : N.paramMeasure (Set.Iic t) + N.paramMeasure (Set.Ioi t) =
      N.paramMeasure Set.univ := by
    rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi]
  have hlt_univ : N.paramMeasure (Set.Iic t) < N.paramMeasure Set.univ := by
    rw [← hadd]
    exact ENNReal.lt_add_right
      (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))) hright_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [FinslerNeedle.cdf_def]
    exact div_pos (ENNReal.toReal_pos hleft_pos.ne'
      (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _)))) hZ_pos
  · rw [FinslerNeedle.cdf_def, div_lt_one hZ_pos]
    exact (ENNReal.toReal_lt_toReal
      (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))) hfin).mpr hlt_univ

/-- For `s ≤ t` in `N.domain`, `N.cdf t - N.cdf s = (∫ u in s..t, N.density u) / Z`. -/
theorem FinslerNeedle.cdf_sub_eq_integral (N : FinslerNeedle n F 𝔪 K)
    (hfin : N.paramMeasure Set.univ ≠ ⊤) {s t : ℝ}
    (hs : s ∈ N.domain) (ht : t ∈ N.domain) (hst : s ≤ t) :
    N.cdf t - N.cdf s =
      (∫ u in s..t, N.density u) / (N.paramMeasure Set.univ).toReal := by
  have hIcc : Set.Icc s t ⊆ N.domain := N.convex_domain.ordConnected.out hs ht
  have hIoc_sub : Set.Ioc s t ⊆ N.domain := Set.Ioc_subset_Icc_self.trans hIcc
  have hmeas_add : N.paramMeasure (Set.Iic s) + N.paramMeasure (Set.Ioc s t) =
      N.paramMeasure (Set.Iic t) := by
    rw [← measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Set.Iic_union_Ioc_eq_Iic hst]
  have hsub_toReal : (N.paramMeasure (Set.Iic t)).toReal - (N.paramMeasure (Set.Iic s)).toReal =
      (N.paramMeasure (Set.Ioc s t)).toReal := by
    have h1 : N.paramMeasure (Set.Iic s) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    have h2 : N.paramMeasure (Set.Ioc s t) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    rw [← hmeas_add, ENNReal.toReal_add h1 h2]
    ring
  have hint_eq : (N.paramMeasure (Set.Ioc s t)).toReal = ∫ u in s..t, N.density u := by
    rw [N.paramMeasure_apply measurableSet_Ioc, Set.inter_eq_left.mpr hIoc_sub,
      intervalIntegral.integral_of_le hst]
    have hint_on : IntegrableOn N.density (Set.Ioc s t) volume :=
      (N.continuousOn_density.mono hIcc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc s t)] N.density := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (N.density_pos (hIoc_sub hu)).le
    exact (integral_eq_lintegral_of_nonneg_ae hnn hint_on.aestronglyMeasurable).symm
  rw [FinslerNeedle.cdf_def, FinslerNeedle.cdf_def, ← sub_div, hsub_toReal, hint_eq]

/-- On `N.domain`, `N.cdf` is differentiable with derivative `N.density t / Z`. -/
theorem FinslerNeedle.hasDerivAt_cdf (N : FinslerNeedle n F 𝔪 K)
    (hfin : N.paramMeasure Set.univ ≠ ⊤) {t₀ : ℝ} (ht₀ : t₀ ∈ N.domain) :
    HasDerivAt N.cdf (N.density t₀ / (N.paramMeasure Set.univ).toReal) t₀ := by
  have hev : N.cdf =ᶠ[𝓝 t₀]
      fun t ↦ N.cdf t₀ + (∫ u in t₀..t, N.density u) / (N.paramMeasure Set.univ).toReal := by
    filter_upwards [N.isOpen_domain.mem_nhds ht₀] with t ht
    rcases le_total t₀ t with hle | hle
    · linarith [N.cdf_sub_eq_integral hfin ht₀ ht hle]
    · have h := N.cdf_sub_eq_integral hfin ht ht₀ hle
      rw [intervalIntegral.integral_symm t t₀, neg_div]
      linarith
  have hcont : ContinuousAt N.density t₀ :=
    N.continuousOn_density.continuousAt (N.isOpen_domain.mem_nhds ht₀)
  have hmeas : StronglyMeasurableAtFilter N.density (𝓝 t₀) volume :=
    N.continuousOn_density.stronglyMeasurableAtFilter N.isOpen_domain t₀ ht₀
  have h_ftc : HasDerivAt (fun t ↦ ∫ u in t₀..t, N.density u) (N.density t₀) t₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((N.continuousOn_density.mono (by
        intro u hu; rw [Set.uIcc_self, Set.mem_singleton_iff] at hu; rwa [hu])).intervalIntegrable)
      hmeas hcont
  have h_all : HasDerivAt
      (fun t ↦ N.cdf t₀ + (∫ u in t₀..t, N.density u) / (N.paramMeasure Set.univ).toReal)
      (N.density t₀ / (N.paramMeasure Set.univ).toReal) t₀ :=
    (h_ftc.div_const (N.paramMeasure Set.univ).toReal).const_add (N.cdf t₀)
  exact h_all.congr_of_eventuallyEq hev

/-- Exhaustion of a finite-measure needle domain by compact subintervals `[a, b] ⊆ N.domain`
with arbitrarily small tail mass. -/
theorem FinslerNeedle.exists_cdf_lt_and_gt (N : FinslerNeedle n F 𝔪 K)
    (hfin : N.paramMeasure Set.univ ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ a ∈ N.domain, ∃ b ∈ N.domain, a < b ∧ N.cdf a < η ∧ 1 - η < N.cdf b := by
  have hZ_pos : 0 < (N.paramMeasure Set.univ).toReal :=
    ENNReal.toReal_pos N.paramMeasure_univ_pos.ne' hfin
  obtain ⟨t₀, ht₀⟩ := N.nonempty_domain
  have hvanish : ∀ (S : ℕ → Set ℝ), (∀ k, MeasurableSet (S k)) → Antitone S → (⋂ k, S k) = ∅ →
      ∃ k, (N.paramMeasure (S k)).toReal < η * (N.paramMeasure Set.univ).toReal :=
    fun S hSm hSa hSi ↦ by
      have htend : Tendsto (fun k ↦ N.paramMeasure (S k)) atTop (𝓝 0) := by
        simpa [hSi, Function.comp_def] using MeasureTheory.tendsto_measure_iInter_atTop
          (fun k ↦ (hSm k).nullMeasurableSet) hSa
          ⟨0, ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))⟩
      have htend_real : Tendsto (fun k ↦ (N.paramMeasure (S k)).toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
      exact (htend_real.eventually (Iio_mem_nhds (mul_pos hη hZ_pos))).exists
  have hleft : ∃ a ∈ N.domain, a < t₀ ∧ N.cdf a < η := by
    by_cases hbdd : BddBelow N.domain
    · set a₀ := sInf N.domain
      have ha₀_not : a₀ ∉ N.domain := fun ha₀ ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp N.isOpen_domain a₀ ha₀
        have hmem : a₀ - δ / 2 ∈ N.domain := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        have hle := csInf_le hbdd hmem
        linarith
      have ha₀_lt : a₀ < t₀ :=
        lt_of_le_of_ne (csInf_le hbdd ht₀) (fun h ↦ ha₀_not (h ▸ ht₀))
      have hIoc_sub : Set.Ioc a₀ t₀ ⊆ N.domain := fun x hx ↦ by
        obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt N.nonempty_domain hx.1
        exact N.convex_domain.ordConnected.out hy ht₀ ⟨hyx.le, hx.2⟩
      let S : ℕ → Set ℝ := fun k ↦ N.domain ∩ Set.Iic (a₀ + (t₀ - a₀) / (k + 2 : ℝ))
      obtain ⟨k, hk⟩ := hvanish S (fun k ↦ N.isOpen_domain.measurableSet.inter measurableSet_Iic)
        (fun _ _ hij ↦ Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr (by gcongr))) (by
          ext x
          simp only [Set.mem_iInter, S, Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false,
            iff_false, not_forall]
          by_cases hx : x ∈ N.domain
          · have hx_gt : a₀ < x := lt_of_le_of_ne (csInf_le hbdd hx) (fun h ↦ ha₀_not (h ▸ hx))
            obtain ⟨k, hk⟩ := exists_nat_gt ((t₀ - a₀) / (x - a₀))
            refine ⟨k, fun h ↦ ?_⟩
            have h1 : (t₀ - a₀) / ((k : ℝ) + 2) < x - a₀ := by
              rw [div_lt_iff₀ (by positivity)]
              nlinarith [(div_lt_iff₀ (sub_pos.mpr hx_gt)).mp hk]
            linarith [h.2]
          · exact ⟨0, fun h ↦ hx h.1⟩)
      let a := a₀ + (t₀ - a₀) / ((k : ℝ) + 2)
      have ha_gt : a₀ < a := by
        have : 0 < (t₀ - a₀) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr ha₀_lt) (by positivity)
        linarith
      have ha_lt : a < t₀ := by
        have : (t₀ - a₀) / ((k : ℝ) + 2) < t₀ - a₀ :=
          div_lt_self (sub_pos.mpr ha₀_lt) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith
      have hmeas_eq : N.paramMeasure (Set.Iic a) = N.paramMeasure (S k) := by
        rw [N.paramMeasure_apply measurableSet_Iic,
          N.paramMeasure_apply (N.isOpen_domain.measurableSet.inter measurableSet_Iic)]
        congr 1; congr 1; ext x; simp [a, and_comm]
      refine ⟨a, hIoc_sub ⟨ha_gt, ha_lt.le⟩, ha_lt, ?_⟩
      rw [FinslerNeedle.cdf_def, hmeas_eq, div_lt_iff₀ hZ_pos]
      exact hk
    · have hIic_sub : Set.Iic t₀ ⊆ N.domain := fun x hx ↦ by
        have hnot : ¬ ∀ y ∈ N.domain, x ≤ y := fun h ↦ hbdd ⟨x, h⟩
        push Not at hnot
        obtain ⟨y, hy, hyx⟩ := hnot
        exact N.convex_domain.ordConnected.out hy ht₀ ⟨hyx.le, hx⟩
      let S : ℕ → Set ℝ := fun k ↦ Set.Iic (t₀ - (k + 1 : ℝ))
      obtain ⟨k, hk⟩ := hvanish S (fun _ ↦ measurableSet_Iic)
        (fun i j hij ↦ Set.Iic_subset_Iic.mpr (by
          linarith [show (i : ℝ) ≤ j by exact_mod_cast hij])) (by
          ext x
          simp only [Set.mem_iInter, S, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall]
          obtain ⟨k, hk⟩ := exists_nat_gt (t₀ - x)
          exact ⟨k, by linarith⟩)
      let a := t₀ - ((k : ℝ) + 1)
      have ha_lt : a < t₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨a, hIic_sub ha_lt.le, ha_lt, ?_⟩
      rw [FinslerNeedle.cdf_def, div_lt_iff₀ hZ_pos]
      exact hk
  have hright : ∃ b ∈ N.domain, t₀ < b ∧ 1 - η < N.cdf b := by
    have hadd_b : ∀ b : ℝ,
        (N.paramMeasure (Set.Iic b)).toReal + (N.paramMeasure (Set.Ioi b)).toReal =
          (N.paramMeasure Set.univ).toReal := fun b ↦ by
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _)))
        (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))),
        ← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi]
    by_cases hbdd : BddAbove N.domain
    · set b₀ := sSup N.domain
      have hb₀_not : b₀ ∉ N.domain := fun hb₀ ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp N.isOpen_domain b₀ hb₀
        have hmem : b₀ + δ / 2 ∈ N.domain := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        have hle := le_csSup hbdd hmem
        linarith
      have hb₀_gt : t₀ < b₀ :=
        lt_of_le_of_ne (le_csSup hbdd ht₀) (fun h ↦ hb₀_not (h ▸ ht₀))
      have hIco_sub : Set.Ico t₀ b₀ ⊆ N.domain := fun x hx ↦ by
        obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup N.nonempty_domain hx.2
        exact N.convex_domain.ordConnected.out ht₀ hy ⟨hx.1, hxy.le⟩
      let S : ℕ → Set ℝ := fun k ↦ N.domain ∩ Set.Ioi (b₀ - (b₀ - t₀) / (k + 2 : ℝ))
      obtain ⟨k, hk⟩ := hvanish S (fun k ↦ N.isOpen_domain.measurableSet.inter measurableSet_Ioi)
        (fun i j hij ↦ Set.inter_subset_inter_right _ (Set.Ioi_subset_Ioi (by
          have : (b₀ - t₀) / ((j : ℝ) + 2) ≤ (b₀ - t₀) / ((i : ℝ) + 2) := by gcongr
          linarith))) (by
          ext x
          simp only [Set.mem_iInter, S, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_empty_iff_false,
            iff_false, not_forall]
          by_cases hx : x ∈ N.domain
          · have hx_lt : x < b₀ := lt_of_le_of_ne (le_csSup hbdd hx) (fun h ↦ hb₀_not (h ▸ hx))
            obtain ⟨k, hk⟩ := exists_nat_gt ((b₀ - t₀) / (b₀ - x))
            refine ⟨k, fun h ↦ ?_⟩
            have h1 : (b₀ - t₀) / ((k : ℝ) + 2) < b₀ - x := by
              rw [div_lt_iff₀ (by positivity)]
              nlinarith [(div_lt_iff₀ (sub_pos.mpr hx_lt)).mp hk]
            linarith [h.2]
          · exact ⟨0, fun h ↦ hx h.1⟩)
      let b := b₀ - (b₀ - t₀) / ((k : ℝ) + 2)
      have hb_lt : b < b₀ := by
        have : 0 < (b₀ - t₀) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hb₀_gt) (by positivity)
        linarith
      have hb_gt : t₀ < b := by
        have : (b₀ - t₀) / ((k : ℝ) + 2) < b₀ - t₀ :=
          div_lt_self (sub_pos.mpr hb₀_gt) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith
      have hmeas_eq : N.paramMeasure (Set.Ioi b) = N.paramMeasure (S k) := by
        rw [N.paramMeasure_apply measurableSet_Ioi,
          N.paramMeasure_apply (N.isOpen_domain.measurableSet.inter measurableSet_Ioi)]
        congr 1; congr 1; ext x; simp [b, and_comm]
      refine ⟨b, hIco_sub ⟨hb_gt.le, hb_lt⟩, hb_gt, ?_⟩
      rw [FinslerNeedle.cdf_def, lt_div_iff₀ hZ_pos]
      have hadd := hadd_b b
      rw [hmeas_eq] at hadd
      nlinarith
    · have hIci_sub : Set.Ici t₀ ⊆ N.domain := fun x hx ↦ by
        have hnot : ¬ ∀ y ∈ N.domain, y ≤ x := fun h ↦ hbdd ⟨x, h⟩
        push Not at hnot
        obtain ⟨y, hy, hxy⟩ := hnot
        exact N.convex_domain.ordConnected.out ht₀ hy ⟨hx, hxy.le⟩
      let S : ℕ → Set ℝ := fun k ↦ Set.Ioi (t₀ + (k + 1 : ℝ))
      obtain ⟨k, hk⟩ := hvanish S (fun _ ↦ measurableSet_Ioi)
        (fun i j hij ↦ Set.Ioi_subset_Ioi (by
          linarith [show (i : ℝ) ≤ j by exact_mod_cast hij])) (by
          ext x
          simp only [Set.mem_iInter, S, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall]
          obtain ⟨k, hk⟩ := exists_nat_gt (x - t₀)
          exact ⟨k, by linarith⟩)
      let b := t₀ + ((k : ℝ) + 1)
      have hb_gt : t₀ < b := by linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨b, hIci_sub hb_gt.le, hb_gt, ?_⟩
      rw [FinslerNeedle.cdf_def, lt_div_iff₀ hZ_pos]
      nlinarith [hadd_b b]
  obtain ⟨a, ha, hat, ha_cdf⟩ := hleft
  obtain ⟨b, hb, htb, hb_cdf⟩ := hright
  exact ⟨a, ha, b, hb, hat.trans htb, ha_cdf, hb_cdf⟩

/-- Linear substitution for Lebesgue integrals over lower half-lines: for `0 < a`,
`∫ t in Iic t₀, exp(-(a * (t - t₀) + y)² / 2) = (1 / a) * ∫ z in Iic y, exp(-z² / 2)`. -/
private lemma integral_Iic_exp_affine {a : ℝ} (ha : 0 < a) (t₀ y : ℝ) :
    ∫ t in Set.Iic t₀, Real.exp (-((a * (t - t₀) + y) ^ 2) / 2) =
      (1 / a) * ∫ z in Set.Iic y, Real.exp (-(z ^ 2) / 2) := by
  let g : ℝ → ℝ := (Set.Iic y).indicator (fun z ↦ Real.exp (-(z ^ 2) / 2))
  have hsub : Set.Iic t₀ = (fun t ↦ a * t + (y - a * t₀)) ⁻¹' Set.Iic y := by
    ext t; simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> nlinarith
  have hind : (∫ t in Set.Iic t₀, Real.exp (-((a * (t - t₀) + y) ^ 2) / 2)) =
      ∫ t, g (a * t + (y - a * t₀)) := by
    rw [hsub, ← MeasureTheory.integral_indicator (measurableSet_Iic.preimage (by fun_prop))]
    congr 1; ext t
    by_cases ht : a * t + (y - a * t₀) ∈ Set.Iic y
    · simp only [g, Set.mem_preimage, ht, Set.indicator_of_mem]; congr 2; ring
    · simp only [g, Set.mem_preimage, ht, not_false_eq_true, Set.indicator_of_notMem]
  rw [hind]
  have h1 : (∫ t, g (a * t + (y - a * t₀))) =
      ∫ t, (fun w ↦ g (w + (y - a * t₀))) (a * t) := rfl
  rw [h1, Measure.integral_comp_mul_left (fun w ↦ g (w + (y - a * t₀))) a,
    MeasureTheory.integral_add_right_eq_self g (y - a * t₀),
    MeasureTheory.integral_indicator measurableSet_Iic, smul_eq_mul, abs_inv, abs_of_pos ha,
    one_div]

/-- Linear substitution for Lebesgue integrals over upper half-lines: for `0 < a`,
`∫ t in Ioi t₀, exp(-(a * (t - t₀) + y)² / 2) = (1 / a) * ∫ z in Ioi y, exp(-z² / 2)`. -/
private lemma integral_Ioi_exp_affine {a : ℝ} (ha : 0 < a) (t₀ y : ℝ) :
    ∫ t in Set.Ioi t₀, Real.exp (-((a * (t - t₀) + y) ^ 2) / 2) =
      (1 / a) * ∫ z in Set.Ioi y, Real.exp (-(z ^ 2) / 2) := by
  let g : ℝ → ℝ := (Set.Ioi y).indicator (fun z ↦ Real.exp (-(z ^ 2) / 2))
  have hsub : Set.Ioi t₀ = (fun t ↦ a * t + (y - a * t₀)) ⁻¹' Set.Ioi y := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> nlinarith
  have hind : (∫ t in Set.Ioi t₀, Real.exp (-((a * (t - t₀) + y) ^ 2) / 2)) =
      ∫ t, g (a * t + (y - a * t₀)) := by
    rw [hsub, ← MeasureTheory.integral_indicator (measurableSet_Ioi.preimage (by fun_prop))]
    congr 1; ext t
    by_cases ht : a * t + (y - a * t₀) ∈ Set.Ioi y
    · simp only [g, Set.mem_preimage, ht, Set.indicator_of_mem]; congr 2; ring
    · simp only [g, Set.mem_preimage, ht, not_false_eq_true, Set.indicator_of_notMem]
  rw [hind]
  have h1 : (∫ t, g (a * t + (y - a * t₀))) =
      ∫ t, (fun w ↦ g (w + (y - a * t₀))) (a * t) := rfl
  rw [h1, Measure.integral_comp_mul_left (fun w ↦ g (w + (y - a * t₀))) a,
    MeasureTheory.integral_add_right_eq_self g (y - a * t₀),
    MeasureTheory.integral_indicator measurableSet_Ioi, smul_eq_mul, abs_inv, abs_of_pos ha,
    one_div]

/-- **One-dimensional Caffarelli density contraction** on a Finsler needle with `1 ≤ n`, `0 < K`,
and finite total measure `Z = μ(ℝ)`:
`h(t₀) / Z ≥ √K * I(F(t₀))` for every `t₀ ∈ N.domain`. -/
theorem FinslerNeedle.density_div_ge_sqrt_mul_profile (hn : 1 ≤ n)
    (N : FinslerNeedle n F 𝔪 K) (hK : 0 < K) (hfin : N.paramMeasure Set.univ ≠ ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ N.domain) :
    Real.sqrt K * gaussianIsoperimetricProfile (N.cdf t₀) ≤
      N.density t₀ / (N.paramMeasure Set.univ).toReal := by
  set Z := (N.paramMeasure Set.univ).toReal
  have hZ_pos : 0 < Z := ENNReal.toReal_pos N.paramMeasure_univ_pos.ne' hfin
  set sK := Real.sqrt K
  have hsK_pos : 0 < sK := Real.sqrt_pos.mpr hK
  set y := -N.logDensityDeriv t₀ / sK
  set C := N.density t₀ * Real.exp (y ^ 2 / 2)
  have hC_pos : 0 < C := mul_pos (N.density_pos ht₀) (Real.exp_pos _)
  have hbound : ∀ t ∈ N.domain,
      N.density t ≤ C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2) := fun t ht ↦ by
    have hlog := N.log_density_le_tangent hn ht₀ ht
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_sub, Real.exp_log (N.density_pos ht), Real.exp_log (N.density_pos ht₀),
      div_le_iff₀ (N.density_pos ht₀)] at hexp
    refine hexp.trans_eq ?_
    have hsq : -((sK * (t - t₀) + y) ^ 2) / 2 + y ^ 2 / 2 =
        N.logDensityDeriv t₀ * (t - t₀) - (K / 2) * (t - t₀) ^ 2 := by
      have hsK_sq : sK ^ 2 = K := Real.sq_sqrt hK.le
      have hy_mul : sK * y = -N.logDensityDeriv t₀ := by
        simp only [y]; field_simp [hsK_pos.ne']
      calc -((sK * (t - t₀) + y) ^ 2) / 2 + y ^ 2 / 2
          = -(sK ^ 2 * (t - t₀) ^ 2 + 2 * (sK * y) * (t - t₀)) / 2 := by ring
        _ = -(K * (t - t₀) ^ 2 + 2 * (-N.logDensityDeriv t₀) * (t - t₀)) / 2 := by
              rw [hsK_sq, hy_mul]
        _ = N.logDensityDeriv t₀ * (t - t₀) - (K / 2) * (t - t₀) ^ 2 := by ring
    calc Real.exp (N.logDensityDeriv t₀ * (t - t₀) - (K / 2) * (t - t₀) ^ 2) * N.density t₀
        = N.density t₀ * Real.exp (y ^ 2 / 2 + (-((sK * (t - t₀) + y) ^ 2) / 2)) := by
            rw [← hsq, add_comm, mul_comm]
      _ = C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2) := by
            rw [Real.exp_add]; ring
  have hgauss_int : Integrable (fun z : ℝ ↦ Real.exp (-(z ^ 2) / 2)) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
    exact h.congr (ae_of_all _ fun z ↦ by dsimp only; congr 1; ring)
  have haff_int : Integrable (fun t : ℝ ↦ Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2)) volume := by
    have hcomp := hgauss_int.comp_mul_left' hsK_pos.ne'
    have hshift := hcomp.comp_add_right ((y - sK * t₀) / sK)
    refine hshift.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only; congr 1; field_simp [hsK_pos.ne']; ring
  have hleft_bound : (N.paramMeasure (Set.Iic t₀)).toReal ≤
      (C * Real.sqrt (2 * Real.pi) / sK) * gaussianCDF y := by
    have hle : N.paramMeasure (Set.Iic t₀) ≤
        ∫⁻ t in Set.Iic t₀, ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2)) := by
      rw [N.paramMeasure_apply measurableSet_Iic]
      calc ∫⁻ t in Set.Iic t₀ ∩ N.domain, ENNReal.ofReal (N.density t)
          ≤ ∫⁻ t in Set.Iic t₀ ∩ N.domain,
              ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2)) := by
              refine lintegral_mono_ae ?_
              filter_upwards
                [ae_restrict_mem (measurableSet_Iic.inter N.isOpen_domain.measurableSet)]
                with t ht
              exact ENNReal.ofReal_le_ofReal (hbound t ht.2)
        _ ≤ ∫⁻ t in Set.Iic t₀,
              ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2)) :=
              lintegral_mono_set Set.inter_subset_left
    have hrhs_ne_top : (∫⁻ t in Set.Iic t₀,
        ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2))) ≠ ⊤ := by
      have hfi := (haff_int.integrableOn (s := Set.Iic t₀).const_mul C).hasFiniteIntegral.ne_top
      refine ne_of_eq_of_ne ?_ hfi
      exact lintegral_congr fun t ↦ (Real.eNorm_eq_ofReal (by positivity)).symm
    have htoReal := (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))) hrhs_ne_top).mpr hle
    have heq : (∫⁻ t in Set.Iic t₀,
        ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2))).toReal =
        (C * Real.sqrt (2 * Real.pi) / sK) * gaussianCDF y := by
      rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t ↦ by positivity)
        (haff_int.integrableOn.const_mul C).aestronglyMeasurable,
        integral_const_mul, integral_Iic_exp_affine hsK_pos t₀ y, gaussianCDF_def]
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hsK_pos.ne', hsqrt_ne]
    exact htoReal.trans_eq heq
  have hright_bound : (N.paramMeasure (Set.Ioi t₀)).toReal ≤
      (C * Real.sqrt (2 * Real.pi) / sK) * (1 - gaussianCDF y) := by
    have hle : N.paramMeasure (Set.Ioi t₀) ≤
        ∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2)) := by
      rw [N.paramMeasure_apply measurableSet_Ioi]
      calc ∫⁻ t in Set.Ioi t₀ ∩ N.domain, ENNReal.ofReal (N.density t)
          ≤ ∫⁻ t in Set.Ioi t₀ ∩ N.domain,
              ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2)) := by
              refine lintegral_mono_ae ?_
              filter_upwards
                [ae_restrict_mem (measurableSet_Ioi.inter N.isOpen_domain.measurableSet)]
                with t ht
              exact ENNReal.ofReal_le_ofReal (hbound t ht.2)
        _ ≤ ∫⁻ t in Set.Ioi t₀,
              ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2)) :=
              lintegral_mono_set Set.inter_subset_left
    have hrhs_ne_top : (∫⁻ t in Set.Ioi t₀,
        ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2))) ≠ ⊤ := by
      have hfi := (haff_int.integrableOn (s := Set.Ioi t₀).const_mul C).hasFiniteIntegral.ne_top
      refine ne_of_eq_of_ne ?_ hfi
      exact lintegral_congr fun t ↦ (Real.eNorm_eq_ofReal (by positivity)).symm
    have htoReal := (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))) hrhs_ne_top).mpr hle
    have hIoi_gauss : (1 / Real.sqrt (2 * Real.pi)) * ∫ z in Set.Ioi y, Real.exp (-(z ^ 2) / 2) =
        1 - gaussianCDF y := by
      rw [gaussianCDF_eq_one_sub_gaussianQ, sub_sub_cancel, ProbabilityTheory.gaussianQ_def,
        one_div]
    have heq : (∫⁻ t in Set.Ioi t₀,
        ENNReal.ofReal (C * Real.exp (-((sK * (t - t₀) + y) ^ 2) / 2))).toReal =
        (C * Real.sqrt (2 * Real.pi) / sK) * (1 - gaussianCDF y) := by
      rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t ↦ by positivity)
        (haff_int.integrableOn.const_mul C).aestronglyMeasurable,
        integral_const_mul, integral_Ioi_exp_affine hsK_pos t₀ y, ← hIoi_gauss]
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hsK_pos.ne', hsqrt_ne]
    exact htoReal.trans_eq heq
  set p := N.cdf t₀
  set q := gaussianCDF y
  have hp : p ∈ Set.Ioo 0 1 := N.cdf_mem_Ioo hfin ht₀
  have hq : q ∈ Set.Ioo 0 1 := gaussianCDF_mem_Ioo y
  have hIq : gaussianIsoperimetricProfile q =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(y ^ 2) / 2) := by
    rw [gaussianIsoperimetricProfile_of_mem_Ioo hq, gaussianQuantile_gaussianCDF]
  have hIq_pos : 0 < gaussianIsoperimetricProfile q := gaussianIsoperimetricProfile_pos hq
  have hcoeff : C * Real.sqrt (2 * Real.pi) / sK =
      N.density t₀ / (sK * gaussianIsoperimetricProfile q) := by
    rw [hIq]
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hexp_ne : Real.exp (-(y ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
    simp only [C]
    field_simp [hsK_pos.ne', hsqrt_ne, hexp_ne]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hp_le : p ≤ (N.density t₀ / (Z * sK * gaussianIsoperimetricProfile q)) * q := by
    simp only [p, FinslerNeedle.cdf_def]
    have h1 := div_le_div_of_nonneg_right (hleft_bound.trans_eq (by rw [hcoeff])) hZ_pos.le
    refine h1.trans_eq ?_
    ring
  have h1p_eq : 1 - p = (N.paramMeasure (Set.Ioi t₀)).toReal / Z := by
    have hadd : (N.paramMeasure (Set.Iic t₀)).toReal +
        (N.paramMeasure (Set.Ioi t₀)).toReal = Z := by
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _)))
        (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))),
        ← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi]
    have hp_def : p = (N.paramMeasure (Set.Iic t₀)).toReal / Z := FinslerNeedle.cdf_def N t₀
    rw [hp_def]
    field_simp [hZ_pos.ne']
    linarith
  have h1p_le : 1 - p ≤ (N.density t₀ / (Z * sK * gaussianIsoperimetricProfile q)) * (1 - q) := by
    rw [h1p_eq]
    have h1 := div_le_div_of_nonneg_right (hright_bound.trans_eq (by rw [hcoeff])) hZ_pos.le
    refine h1.trans_eq ?_
    ring
  rcases le_total p q with hpq | hqp
  · have hconc := mul_gaussianIsoperimetricProfile_le_right hp.1.le hpq hq.2.le hp.2
    have h2 : gaussianIsoperimetricProfile p * (1 - q) ≤
        gaussianIsoperimetricProfile q * (1 - p) := by
      have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
      have := mul_le_mul_of_nonneg_right hconc h1p_pos.le
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ h1p_pos.ne', mul_comm] at this
    have h3 : gaussianIsoperimetricProfile q * (1 - p) ≤
        (N.density t₀ / (Z * sK)) * (1 - q) := by
      have h := mul_le_mul_of_nonneg_left h1p_le hIq_pos.le
      refine h.trans_eq ?_
      field_simp [hIq_pos.ne', hZ_pos.ne', hsK_pos.ne']
    have h4 : gaussianIsoperimetricProfile p ≤ N.density t₀ / (Z * sK) :=
      le_of_mul_le_mul_right (h2.trans h3) (sub_pos.mpr hq.2)
    have h5 := mul_le_mul_of_nonneg_left h4 hsK_pos.le
    refine h5.trans_eq ?_
    field_simp [hsK_pos.ne', hZ_pos.ne']
  · have hconc := mul_gaussianIsoperimetricProfile_le_left hq.1.le hqp hp.2.le hp.1
    have h2 : gaussianIsoperimetricProfile p * q ≤ gaussianIsoperimetricProfile q * p := by
      have := mul_le_mul_of_nonneg_right hconc hp.1.le
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hp.1.ne', mul_comm] at this
    have h3 : gaussianIsoperimetricProfile q * p ≤ (N.density t₀ / (Z * sK)) * q := by
      have h := mul_le_mul_of_nonneg_left hp_le hIq_pos.le
      refine h.trans_eq ?_
      field_simp [hIq_pos.ne', hZ_pos.ne', hsK_pos.ne']
    have h4 : gaussianIsoperimetricProfile p ≤ N.density t₀ / (Z * sK) :=
      le_of_mul_le_mul_right (h2.trans h3) hq.1
    have h5 := mul_le_mul_of_nonneg_left h4 hsK_pos.le
    refine h5.trans_eq ?_
    field_simp [hsK_pos.ne', hZ_pos.ne']

/-- **One-dimensional Caffarelli quantile contraction** on a Finsler needle (`1 ≤ n`, `0 < K`,
finite total measure): for all `s ≤ t` in `N.domain`,
`Φ⁻¹(F(t)) - Φ⁻¹(F(s)) ≥ √K * (t - s)`. -/
theorem FinslerNeedle.gaussianQuantile_cdf_sub_ge (hn : 1 ≤ n)
    (N : FinslerNeedle n F 𝔪 K) (hK : 0 < K) (hfin : N.paramMeasure Set.univ ≠ ⊤)
    {s t : ℝ} (hs : s ∈ N.domain) (ht : t ∈ N.domain) (hst : s ≤ t) :
    Real.sqrt K * (t - s) ≤ gaussianQuantile (N.cdf t) - gaussianQuantile (N.cdf s) := by
  let g : ℝ → ℝ := fun u ↦ gaussianQuantile (N.cdf u) - Real.sqrt K * u
  have hIcc : Set.Icc s t ⊆ N.domain := N.convex_domain.ordConnected.out hs ht
  have hderiv : ∀ u ∈ Set.Icc s t,
      HasDerivAt g ((gaussianIsoperimetricProfile (N.cdf u))⁻¹ *
        (N.density u / (N.paramMeasure Set.univ).toReal) - Real.sqrt K) u := fun u hu ↦ by
    have hu_dom := hIcc hu
    have h1 := (hasDerivAt_gaussianQuantile (N.cdf_mem_Ioo hfin hu_dom)).comp u
      (N.hasDerivAt_cdf hfin hu_dom)
    have h2 : HasDerivAt (fun w : ℝ ↦ Real.sqrt K * w) (Real.sqrt K) u := by
      simpa using (hasDerivAt_id u).const_mul (Real.sqrt K)
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu_dom := hIcc (interior_subset hu)
    rw [(hderiv u (interior_subset hu)).deriv, sub_nonneg]
    have hI_pos : 0 < gaussianIsoperimetricProfile (N.cdf u) :=
      gaussianIsoperimetricProfile_pos (N.cdf_mem_Ioo hfin hu_dom)
    rw [inv_mul_eq_div, le_div_iff₀ hI_pos]
    exact N.density_div_ge_sqrt_mul_profile hn hK hfin hu_dom
  have hgs := hmono (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
  simp only [g] at hgs
  linarith

end NeedleCaffarelli

end PaperLib.FinslerGeometry
