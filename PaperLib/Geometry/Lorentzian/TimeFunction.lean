/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LipschitzCausal
public import PaperLib.Geometry.Lorentzian.WickMetric

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Time Functions, Cauchy Time Functions, and Admissible Time Functions

Metric and causal theory of continuous time functions, Cauchy time functions, and locally
admissible time functions on time-oriented smooth Lorentzian manifolds, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Time and Cauchy time functions**: `PaperLib.Geometry.Lorentzian.IsTimeFunction`,
  `PaperLib.Geometry.Lorentzian.IsCauchyTimeFunction`,
  `PaperLib.Geometry.Lorentzian.isCauchyTimeFunction_iff_tendsto`, and
  `PaperLib.Geometry.Lorentzian.IsTemporalFunction.isTimeFunction`.
* **Admissible time functions**: `PaperLib.Geometry.Lorentzian.IsLocallyAntiLipschitzTimeFunction`,
  `PaperLib.Geometry.Lorentzian.IsLocallyLipCausalTimeFunction`,
  `PaperLib.Geometry.Lorentzian.IsAdmissibleTimeFunction`, and independence of the auxiliary
  Riemannian metric.

## Main definitions

* `PaperLib.Geometry.Lorentzian.IsTimeFunction`
* `PaperLib.Geometry.Lorentzian.IsCauchyTimeFunction`
* `PaperLib.Geometry.Lorentzian.IsLocallyAntiLipschitzTimeFunction`
* `PaperLib.Geometry.Lorentzian.IsLocallyLipCausalTimeFunction`
* `PaperLib.Geometry.Lorentzian.IsAdmissibleTimeFunction`

## Main results

* `PaperLib.Geometry.Lorentzian.isLipCausalSpacetime_of_isTimeFunction`
* `PaperLib.Geometry.Lorentzian.IsTimeFunction.strictMono_of_isLipFutureCausalCurveOn`
* `PaperLib.Geometry.Lorentzian.IsTemporalFunction.isTimeFunction`
* `PaperLib.Geometry.Lorentzian.isCauchyTimeFunction_iff_tendsto`
* `PaperLib.Geometry.Lorentzian.IsLocallyAntiLipschitzTimeFunction.of_riemannianMetric`
* `PaperLib.Geometry.Lorentzian.IsLocallyLipCausalTimeFunction.of_riemannianMetric`
* `PaperLib.Geometry.Lorentzian.IsAdmissibleTimeFunction.of_riemannianMetric`

## References

* J. K. Beem, P. E. Ehrlich, and K. L. Easley, *Global Lorentzian Geometry*, 2nd ed., CRC Press,
  1996 (DOI: 10.1201/9780203753125).
* S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University
  Press, 1973 (DOI: 10.1017/cbo9780511524646).
* R. Geroch, *Domain of Dependence*, J. Math. Phys. 11 (1970), 437–449
  (DOI: 10.1063/1.1665157).
* C. Sormani and C. Vega, *Null distance on a spacetime*, Class. Quantum Grav. 33 (2016), 085001
  (DOI: 10.1088/0264-9381/33/7/085001).
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), 3
  (DOI: 10.1007/s41114-019-0019-x).
* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace PaperLib.Geometry.Lorentzian

/-! ### 1. Time Functions and Cauchy Time Functions -/

section TimeFunctions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A continuous function `τ : X → ℝ` is a **time function** with respect to `τ_or` if it
strictly increases along all nontrivial Lipschitz causal pairs (`p ≠ q`). -/
def IsTimeFunction {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) : Prop :=
  Continuous τ ∧ ∀ p q : X, LipCausalLe τ_or p q → p ≠ q → τ p < τ q

/-- Unfolding characterization of `PaperLib.Geometry.Lorentzian.IsTimeFunction`. -/
@[grind =]
theorem isTimeFunction_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) : IsTimeFunction τ_or τ ↔
      Continuous τ ∧ ∀ p q : X, LipCausalLe τ_or p q → p ≠ q → τ p < τ q := Iff.rfl

/-- Every time function is continuous. -/
theorem IsTimeFunction.continuous {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) :
    Continuous τ := hτ.1

/-- A time function strictly increases along any nontrivial Lipschitz causal pair. -/
theorem IsTimeFunction.lt_of_lipCausalLe_ne {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {p q : X} (hpq : LipCausalLe τ_or p q) (hne : p ≠ q) : τ p < τ q := hτ.2 p q hpq hne

/-- A time function is weakly increasing along all Lipschitz causal pairs. -/
theorem IsTimeFunction.mono_of_lipCausalLe {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {p q : X} (hpq : LipCausalLe τ_or p q) : τ p ≤ τ q :=
  (eq_or_ne p q).elim (· ▸ le_rfl) fun hne ↦ (hτ.lt_of_lipCausalLe_ne hpq hne).le

/-- Any spacetime admitting a time function is Lipschitz causal. -/
theorem isLipCausalSpacetime_of_isTimeFunction
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) :
    IsLipCausalSpacetime τ_or := by
  rw [isLipCausalSpacetime_iff]; intro x y hxy hyx; by_contra hne
  exact (hτ.lt_of_lipCausalLe_ne hxy hne).not_gt (hτ.lt_of_lipCausalLe_ne hyx (Ne.symm hne))

/-- A time function is strictly increasing along every locally Lipschitz future-pointing causal
curve. -/
theorem IsTimeFunction.strictMono_of_isLipFutureCausalCurveOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn τ_or γ a b) :
    StrictMonoOn (τ ∘ γ) (Icc a b) := fun s hs t ht hst ↦ by
  have hsub := hγ.mono hs.1 hst ht.2
  exact hτ.lt_of_lipCausalLe_ne
    ((lipCausalLe_iff τ_or _ _).mpr (Or.inr ⟨γ, s, t, hsub, rfl, rfl⟩))
    ((isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve τ_or).mp
      (isLipCausalSpacetime_of_isTimeFunction hτ) γ s t hsub)

/-- Every smooth temporal function on a finite-dimensional boundaryless Lorentzian spacetime is a
time function. -/
theorem IsTemporalFunction.isTimeFunction [FiniteDimensional ℝ E] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ) :
    IsTimeFunction τ_or τ := by
  refine ⟨hτ.contMDiff.continuous, fun p q hpq hpq_ne ↦ ?_⟩
  rcases (lipCausalLe_iff τ_or p q).mp hpq with rfl | ⟨γ, a, b, hγ, ha, hb⟩
  · exact (hpq_ne rfl).elim
  have hτ₁ : ContMDiff I 𝓘(ℝ, ℝ) 1 τ := hτ.contMDiff.of_le (by simp)
  obtain ⟨K, hK⟩ := hγ.isLocalLipschitzCurveOn.lipschitzOnWith_comp hτ₁
  have hae_deriv : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      HasDerivAt (τ ∘ γ) (mfderiv I 𝓘(ℝ, ℝ) τ (γ t) (curveVelocity I γ t)) t :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      (hγ.isLocalLipschitzCurveOn.ae_hasDerivAt_comp hτ₁)
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc a b)), 0 < deriv (τ ∘ γ) t := by
    filter_upwards [hae_deriv,
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2] with t hd ⟨_, hfc⟩
    rw [hd.deriv]; exact hτ.mvfderiv_pos_of_isFutureCausalVector hg hfc
  have hbd : ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖deriv (τ ∘ γ) t‖ ≤ (K : ℝ) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) hae_deriv] with t ht hd
    rw [hd.deriv]
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd).norm ?_
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2), self_mem_nhdsWithin] with s hs hne
    rw [slope_def_field, norm_div, Real.norm_eq_abs, ← Real.dist_eq, Real.norm_eq_abs,
      ← Real.dist_eq, div_le_iff₀ (dist_pos.mpr hne)]
    exact hK.dist_le_mul s hs t (Ioo_subset_Icc_self ht)
  have hint : IntegrableOn (deriv (τ ∘ γ)) (Ioc a b) volume :=
    Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (aestronglyMeasurable_deriv (τ ∘ γ) _) hbd
  have hpos : 0 < ∫ t in Ioc a b, deriv (τ ∘ γ) t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (hae.mono fun _ h ↦ h.le) hint]
    have hle : volume (Ioc a b) ≤ volume (Function.support (deriv (τ ∘ γ)) ∩ Ioc a b) :=
      measure_mono_ae (((ae_restrict_iff' measurableSet_Ioc).mp hae).mono fun _ ht hm ↦
        ⟨(ht hm).ne', hm⟩)
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hγ.lt)).trans_le (by rwa [Real.volume_Ioc] at hle)
  rw [← intervalIntegral.integral_of_le hγ.lt.le,
    hγ.isLocalLipschitzCurveOn.integral_deriv_comp_eq_sub hγ.lt.le hτ₁] at hpos
  rw [ha, hb] at hpos; linarith

/-- A time function `τ : X → ℝ` is a **Cauchy time function** if every level set
`τ ⁻¹' {s}` is a Lipschitz Cauchy surface. -/
def IsCauchyTimeFunction {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) : Prop :=
  IsTimeFunction τ_or τ ∧ ∀ s : ℝ, IsLipCauchySurface τ_or (τ ⁻¹' {s})

/-- Unfolding characterization of `PaperLib.Geometry.Lorentzian.IsCauchyTimeFunction`. -/
@[grind =]
theorem isCauchyTimeFunction_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) : IsCauchyTimeFunction τ_or τ ↔
      IsTimeFunction τ_or τ ∧ ∀ s : ℝ, IsLipCauchySurface τ_or (τ ⁻¹' {s}) := Iff.rfl

/-- Every Cauchy time function is a time function. -/
theorem IsCauchyTimeFunction.isTimeFunction {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsCauchyTimeFunction τ_or τ) :
    IsTimeFunction τ_or τ := hτ.1

/-- A time function `τ` is a Cauchy time function iff `τ ∘ γ` diverges to `±∞` at `±∞` along
every inextendible locally Lipschitz future-pointing causal curve `γ`. -/
theorem isCauchyTimeFunction_iff_tendsto
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) :
    IsCauchyTimeFunction τ_or τ ↔
      ∀ γ : ℝ → X, IsInextendibleLipFutureCausalCurve τ_or γ →
        Tendsto (τ ∘ γ) atTop atTop ∧ Tendsto (τ ∘ γ) atBot atBot := by
  have hstrict (γ : ℝ → X) (hγ : IsInextendibleLipFutureCausalCurve τ_or γ) :
      StrictMono (τ ∘ γ) := fun a b hab ↦
    hτ.strictMono_of_isLipFutureCausalCurveOn ((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ
      |>.1 a b hab) (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  refine ⟨fun hC γ hγ ↦ ⟨?_, ?_⟩,
    fun htend ↦ ⟨hτ, fun s ↦ (isLipCauchySurface_iff _ _).mpr fun γ hγ ↦ ?_⟩⟩
  · by_contra hnt; rw [tendsto_atTop_atTop] at hnt; push Not at hnt; obtain ⟨B, hB⟩ := hnt
    obtain ⟨t, ht, -⟩ := (isLipCauchySurface_iff _ _).mp (hC.2 (B + 1)) γ hγ
    obtain ⟨u, hut, huB⟩ := hB t
    have htu : τ (γ t) ≤ τ (γ u) := (hstrict γ hγ).monotone hut
    have hts : τ (γ t) = B + 1 := by simpa using ht
    linarith [show τ (γ u) < B from huB]
  · by_contra hnb; rw [tendsto_atBot_atBot] at hnb; push Not at hnb; obtain ⟨B, hB⟩ := hnb
    obtain ⟨t, ht, -⟩ := (isLipCauchySurface_iff _ _).mp (hC.2 (B - 1)) γ hγ
    obtain ⟨u, hut, huB⟩ := hB t
    have hut' : τ (γ u) ≤ τ (γ t) := (hstrict γ hγ).monotone hut
    have hts : τ (γ t) = B - 1 := by simpa using ht
    linarith [show B < τ (γ u) from huB]
  · obtain ⟨htop, hbot⟩ := htend γ hγ
    obtain ⟨a, ha⟩ := tendsto_atBot_atBot.mp hbot s
    obtain ⟨b, hb⟩ := tendsto_atTop_atTop.mp htop s
    have hcont : Continuous (τ ∘ γ) := hτ.continuous.comp <| continuous_iff_continuousAt.mpr
      fun t ↦ ((((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).1 (t - 1) (t + 1)
        (by linarith)).continuousOn).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have hab : a ≤ b :=
      not_lt.mp fun hgt ↦ by linarith [hstrict γ hγ hgt, ha a le_rfl, hb b le_rfl]
    obtain ⟨t, -, ht⟩ :=
      intermediate_value_Icc hab hcont.continuousOn ⟨ha a le_rfl, hb b le_rfl⟩
    exact ⟨t, ht, fun t' ht' ↦ (hstrict γ hγ).injective <|
      (mem_singleton_iff.mp (mem_preimage.mp ht')).trans ht.symm⟩

end TimeFunctions

/-! ### 2. Admissible Time Functions and Metric Independence -/

section AdmissibleTimeFunctions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A time function `τ : X → ℝ` is **locally anti-Lipschitz** with respect to a smooth
Riemannian metric `h` if every point `x : X` has a neighborhood `U` and `C ≥ 1` such that
`(1 / C) * d_h(p, q) ≤ τ q - τ p` whenever `p, q ∈ U` satisfy `LipCausalLe τ_or p q`. -/
def IsLocallyAntiLipschitzTimeFunction [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (τ : X → ℝ) : Prop :=
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  IsTimeFunction τ_or τ ∧ ∀ x : X, ∃ U ∈ 𝓝 x, ∃ C ≥ (1 : ℝ), ∀ p ∈ U, ∀ q ∈ U,
    LipCausalLe τ_or p q →
      (1 / C) * dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q) ≤ τ q - τ p

/-- Unfolding characterization of
`PaperLib.Geometry.Lorentzian.IsLocallyAntiLipschitzTimeFunction`. -/
@[grind =]
theorem isLocallyAntiLipschitzTimeFunction_iff [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (τ : X → ℝ) :
    IsLocallyAntiLipschitzTimeFunction τ_or h τ ↔
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      IsTimeFunction τ_or τ ∧ ∀ x : X, ∃ U ∈ 𝓝 x, ∃ C ≥ (1 : ℝ), ∀ p ∈ U, ∀ q ∈ U,
        LipCausalLe τ_or p q → (1 / C) * dist (WithMetric.toWithMetric h p)
          (WithMetric.toWithMetric h q) ≤ τ q - τ p := Iff.rfl

/-- Every locally anti-Lipschitz time function is a time function. -/
theorem IsLocallyAntiLipschitzTimeFunction.isTimeFunction [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ) : IsTimeFunction τ_or τ := hτ.1

/-- A time function `τ : X → ℝ` is **locally causally Lipschitz** with respect to a smooth
Riemannian metric `h` if every point `x : X` has a neighborhood `U` and `C ≥ 1` such that
`τ q - τ p ≤ C * d_h(p, q)` whenever `p, q ∈ U` satisfy `LipCausalLe τ_or p q`. -/
def IsLocallyLipCausalTimeFunction [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (τ : X → ℝ) : Prop :=
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  IsTimeFunction τ_or τ ∧ ∀ x : X, ∃ U ∈ 𝓝 x, ∃ C ≥ (1 : ℝ), ∀ p ∈ U, ∀ q ∈ U,
    LipCausalLe τ_or p q →
      τ q - τ p ≤ C * dist (WithMetric.toWithMetric h p) (WithMetric.toWithMetric h q)

/-- Unfolding characterization of `PaperLib.Geometry.Lorentzian.IsLocallyLipCausalTimeFunction`. -/
@[grind =]
theorem isLocallyLipCausalTimeFunction_iff [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (τ : X → ℝ) :
    IsLocallyLipCausalTimeFunction τ_or h τ ↔
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      IsTimeFunction τ_or τ ∧ ∀ x : X, ∃ U ∈ 𝓝 x, ∃ C ≥ (1 : ℝ), ∀ p ∈ U, ∀ q ∈ U,
        LipCausalLe τ_or p q → τ q - τ p ≤ C * dist (WithMetric.toWithMetric h p)
          (WithMetric.toWithMetric h q) := Iff.rfl

/-- Every locally causally Lipschitz time function is a time function. -/
theorem IsLocallyLipCausalTimeFunction.isTimeFunction [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsLocallyLipCausalTimeFunction τ_or h τ) : IsTimeFunction τ_or τ := hτ.1

/-- An **admissible time function** is a time function that is both locally anti-Lipschitz and
locally causally Lipschitz with respect to `h`. -/
def IsAdmissibleTimeFunction [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (τ : X → ℝ) : Prop :=
  IsLocallyAntiLipschitzTimeFunction τ_or h τ ∧ IsLocallyLipCausalTimeFunction τ_or h τ

/-- Unfolding characterization of `PaperLib.Geometry.Lorentzian.IsAdmissibleTimeFunction`. -/
@[grind =]
theorem isAdmissibleTimeFunction_iff [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (τ : X → ℝ) :
    IsAdmissibleTimeFunction τ_or h τ ↔ IsLocallyAntiLipschitzTimeFunction τ_or h τ ∧
      IsLocallyLipCausalTimeFunction τ_or h τ := Iff.rfl

/-- Every admissible time function is a time function. -/
theorem IsAdmissibleTimeFunction.isTimeFunction [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsAdmissibleTimeFunction τ_or h τ) : IsTimeFunction τ_or τ := hτ.1.isTimeFunction

private theorem exists_biLip_riemannian_nhds [T2Space X] [PreconnectedSpace X]
    (h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x : X) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric h₁)
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric h₂)
    ∃ K ∈ 𝓝 x, ∃ C ≥ (1 : ℝ), ∀ p ∈ K, ∀ q ∈ K,
      (1 / C) * dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) ≤
        dist (WithMetric.toWithMetric h₂ p) (WithMetric.toWithMetric h₂ q) ∧
      dist (WithMetric.toWithMetric h₂ p) (WithMetric.toWithMetric h₂ q) ≤
        C * dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hKc, hKm⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC, hbi⟩ := exists_biLip_riemannianDist_on_compact h₁ h₂ hKc
  exact ⟨K, hKm, C, hC, hbi⟩

/-- Local anti-Lipschitzness of a time function is independent of the Riemannian metric. -/
theorem IsLocallyAntiLipschitzTimeFunction.of_riemannianMetric [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    (h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h₁ τ) :
    IsLocallyAntiLipschitzTimeFunction τ_or h₂ τ := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h₁)
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h₂)
  refine ⟨hτ.1, fun x ↦ ?_⟩
  obtain ⟨K, hKm, C₂, hC₂, hbi⟩ := exists_biLip_riemannian_nhds h₁ h₂ x
  obtain ⟨U₁, hU₁, C₁, hC₁, hU₁_b⟩ := hτ.2 x
  refine ⟨U₁ ∩ K, inter_mem hU₁ hKm, C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂,
    fun p hp q hq hpq ↦ ?_⟩
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂
  calc (1 / (C₁ * C₂)) * dist (WithMetric.toWithMetric h₂ p) (WithMetric.toWithMetric h₂ q)
      ≤ (1 / (C₁ * C₂)) *
          (C₂ * dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q)) :=
        mul_le_mul_of_nonneg_left (hbi p hp.2 q hq.2).2 (by positivity)
    _ = (1 / C₁) * dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) := by
        field_simp [hC₂_pos.ne']
    _ ≤ τ q - τ p := hU₁_b p hp.1 q hq.1 hpq

/-- Local causal Lipschitzness of a time function is independent of the Riemannian metric. -/
theorem IsLocallyLipCausalTimeFunction.of_riemannianMetric [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    (h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {τ : X → ℝ} (hτ : IsLocallyLipCausalTimeFunction τ_or h₁ τ) :
    IsLocallyLipCausalTimeFunction τ_or h₂ τ := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h₁)
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h₂)
  refine ⟨hτ.1, fun x ↦ ?_⟩
  obtain ⟨K, hKm, C₂, hC₂, hbi⟩ := exists_biLip_riemannian_nhds h₁ h₂ x
  obtain ⟨U₁, hU₁, C₁, hC₁, hU₁_b⟩ := hτ.2 x
  refine ⟨U₁ ∩ K, inter_mem hU₁ hKm, C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂,
    fun p hp q hq hpq ↦ ?_⟩
  have h2 := (hbi p hp.2 q hq.2).1
  rw [one_div, inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one hC₂)] at h2
  exact (hU₁_b p hp.1 q hq.1 hpq).trans (by nlinarith [show 0 ≤ C₁ by positivity])

/-- Admissibility of a time function is independent of the choice of Riemannian metric. -/
theorem IsAdmissibleTimeFunction.of_riemannianMetric [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    (h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {τ : X → ℝ} (hτ : IsAdmissibleTimeFunction τ_or h₁ τ) :
    IsAdmissibleTimeFunction τ_or h₂ τ :=
  ⟨hτ.1.of_riemannianMetric h₁ h₂, hτ.2.of_riemannianMetric h₁ h₂⟩

end AdmissibleTimeFunctions

end PaperLib.Geometry.Lorentzian

end
