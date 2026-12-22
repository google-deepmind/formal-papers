module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.Measure.OpenPos

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Bathtub Rearrangement Inequalities, Open-Set Closure Identities, and Equal-Volume Ball Bounds

Lieb–Loss level-set (bathtub) rearrangement inequalities, open-set a.e. closure identities,
positively homogeneous, admissible, and radial weights, and equal-volume Schwarz ball bounds.

## Main declarations

- `MeasureTheory.measureReal_sdiff_le_of_measureReal_le`,
  `MeasureTheory.measureReal_sdiff_eq_of_measureReal_eq`: set-difference measure comparisons.
- `MeasureTheory.setIntegral_rearrangement_le_of_nonneg`,
  `MeasureTheory.setIntegral_rearrangement_le_of_measureReal_eq`,
  `MeasureTheory.setIntegral_rearrangement_le`, `MeasureTheory.mul_lt_setIntegral_of_subset_of_lt`,
  `MeasureTheory.setIntegral_rearrangement_lt_of_subset_general`,
  `MeasureTheory.setIntegral_rearrangement_lt_general`,
  `MeasureTheory.setIntegral_rearrangement_lt`: non-strict and strict bathtub inequalities.
- `IsOpen.subset_closure_of_measure_sdiff_eq_zero`, `IsOpen.subset_closure_of_ae_subset`,
  `IsOpen.closure_subset_closure_of_ae_subset`, `IsOpen.closure_eq_closedBall_of_ae_eq_ball`:
  open-set a.e. closure identities (reusing `IsOpen.closure_eq_of_ae_eq` from `TauCeti`).
- `MeasureTheory.IsPositivelyHomogeneous`, `MeasureTheory.IsHomogeneousWeight`,
  `MeasureTheory.IsAdmissibleWeight`, `MeasureTheory.radialWeight`,
  `MeasureTheory.IsRadialFunction`, `MeasureTheory.isRadialFunction_iff_exists_radialWeight`:
  positively homogeneous, homogeneous, admissible, and radial weights.
- `MeasureTheory.setIntegral_ball_norm_rpow_le_of_measureReal_le`,
  `MeasureTheory.setIntegral_ball_norm_rpow_lt_of_sdiff_pos`, `MeasureTheory.weightConstraint`,
  `MeasureTheory.equalVolumeBallRadius`, `MeasureTheory.measureReal_ball_equalVolumeBallRadius`,
  `MeasureTheory.weightConstraint_equalVolumeBallRadius_le_of_isRadialFunction`,
  `MeasureTheory.weightConstraint_equalVolumeBallRadius_lt_of_isRadialFunction_of_sdiff_pos`:
  centered-ball radial rearrangement, equal-volume ball radius, and rearrangement bounds.

## References

* Daniel Wachsmuth, *A topological derivative-based algorithm to solve optimal control problems
  with $L^0(\Omega)$ control cost*, arXiv:2211.12246 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BathtubRearrangement

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- If $\Omega, \Omega^\#$ are finite-measure measurable sets with
$\mu.\mathrm{real}(\Omega^\#) \le \mu.\mathrm{real}(\Omega)$, then $\mu.\mathrm{real}(\Omega^\#
\setminus \Omega) \le \mu.\mathrm{real}(\Omega \setminus \Omega^\#)$. -/
theorem measureReal_sdiff_le_of_measureReal_le {Ω Ω_sharp : Set E}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤) (hle : μ.real Ω_sharp ≤ μ.real Ω) :
    μ.real (Ω_sharp \ Ω) ≤ μ.real (Ω \ Ω_sharp) := by
  have hadd_sharp : μ.real Ω_sharp = μ.real (Ω_sharp ∩ Ω) + μ.real (Ω_sharp \ Ω) :=
    (measureReal_inter_add_sdiff₀ hΩ.nullMeasurableSet hfin_sharp).symm
  have hadd_Ω : μ.real Ω = μ.real (Ω_sharp ∩ Ω) + μ.real (Ω \ Ω_sharp) :=
    Set.inter_comm Ω Ω_sharp ▸ (measureReal_inter_add_sdiff₀ hΩ_sharp.nullMeasurableSet hfin).symm
  linarith

/-- For measurable sets $\Omega, \Omega^\#$ of equal finite measure
($\mu.\mathrm{real}(\Omega^\#) = \mu.\mathrm{real}(\Omega)$), one has
$\mu.\mathrm{real}(\Omega^\# \setminus \Omega) = \mu.\mathrm{real}(\Omega \setminus \Omega^\#)$. -/
theorem measureReal_sdiff_eq_of_measureReal_eq {Ω Ω_sharp : Set E}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤) (heq : μ.real Ω_sharp = μ.real Ω) :
    μ.real (Ω_sharp \ Ω) = μ.real (Ω \ Ω_sharp) :=
  le_antisymm
    (measureReal_sdiff_le_of_measureReal_le hΩ hΩ_sharp hfin hfin_sharp heq.le)
    (measureReal_sdiff_le_of_measureReal_le hΩ_sharp hΩ hfin_sharp hfin heq.ge)

private lemma setIntegral_sdiff_le_mul_measureReal {f : E → ℝ} {Ω Ω_sharp : Set E} {t_bar : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin_sharp : μ Ω_sharp ≠ ⊤) (hint_sharp : IntegrableOn f Ω_sharp μ)
    (hle : ∀ x ∈ Ω_sharp \ Ω, f x ≤ t_bar) :
    (∫ x in Ω_sharp \ Ω, f x ∂μ) ≤ t_bar * μ.real (Ω_sharp \ Ω) := by
  have hs_fin : μ (Ω_sharp \ Ω) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hfin_sharp)).ne
  refine (setIntegral_mono_on (hint_sharp.mono_set Set.sdiff_subset)
    (integrableOn_const hs_fin) (hΩ_sharp.diff hΩ) hle).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma mul_measureReal_le_setIntegral_sdiff {f : E → ℝ} {Ω Ω_sharp : Set E} {t_bar : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin : μ Ω ≠ ⊤) (hint : IntegrableOn f Ω μ) (hge : ∀ x ∈ Ω \ Ω_sharp, t_bar ≤ f x) :
    t_bar * μ.real (Ω \ Ω_sharp) ≤ ∫ x in Ω \ Ω_sharp, f x ∂μ :=
  setIntegral_ge_of_const_le_real (hΩ.diff hΩ_sharp)
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hfin)).ne
    hge (hint.mono_set Set.sdiff_subset)

/-- Non-strict Lieb–Loss bathtub rearrangement inequality under nonnegativity on
$\Omega \setminus \Omega^\#$. -/
theorem setIntegral_rearrangement_le_of_nonneg {f : E → ℝ} {Ω Ω_sharp : Set E} {t_bar : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤)
    (hint : IntegrableOn f Ω μ) (hint_sharp : IntegrableOn f Ω_sharp μ)
    (hf_nonneg : ∀ x ∈ Ω \ Ω_sharp, 0 ≤ f x)
    (hmeas : μ.real (Ω_sharp \ Ω) ≤ μ.real (Ω \ Ω_sharp))
    (hle : ∀ x ∈ Ω_sharp \ Ω, f x ≤ t_bar) (hge : ∀ x ∈ Ω \ Ω_sharp, t_bar ≤ f x) :
    (∫ x in Ω_sharp, f x ∂μ) ≤ ∫ x in Ω, f x ∂μ := by
  have h1 := setIntegral_sdiff_le_mul_measureReal hΩ hΩ_sharp hfin_sharp hint_sharp hle
  have h2 := mul_measureReal_le_setIntegral_sdiff hΩ hΩ_sharp hfin hint hge
  have hsdiff_ineq : (∫ x in Ω_sharp \ Ω, f x ∂μ) ≤ ∫ x in Ω \ Ω_sharp, f x ∂μ := by
    rcases le_or_gt 0 t_bar with ht_nonneg | ht_neg
    · exact h1.trans ((mul_le_mul_of_nonneg_left hmeas ht_nonneg).trans h2)
    · exact (h1.trans (mul_nonpos_of_nonpos_of_nonneg ht_neg.le ENNReal.toReal_nonneg)).trans
        (setIntegral_nonneg (hΩ.diff hΩ_sharp) hf_nonneg)
  rw [(integral_inter_add_sdiff₀ hΩ.nullMeasurableSet hint_sharp).symm,
    (integral_inter_add_sdiff₀ hΩ_sharp.nullMeasurableSet hint).symm, Set.inter_comm Ω Ω_sharp]
  exact add_le_add_right hsdiff_ineq _

/-- Non-strict Lieb–Loss bathtub rearrangement inequality under equal finite measure
($\mu.\mathrm{real}(\Omega^\#) = \mu.\mathrm{real}(\Omega)$). -/
theorem setIntegral_rearrangement_le_of_measureReal_eq {f : E → ℝ} {Ω Ω_sharp : Set E} {t_bar : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤)
    (hint : IntegrableOn f Ω μ) (hint_sharp : IntegrableOn f Ω_sharp μ)
    (hmeas : μ.real Ω_sharp = μ.real Ω)
    (hle : ∀ x ∈ Ω_sharp \ Ω, f x ≤ t_bar) (hge : ∀ x ∈ Ω \ Ω_sharp, t_bar ≤ f x) :
    (∫ x in Ω_sharp, f x ∂μ) ≤ ∫ x in Ω, f x ∂μ := by
  have h1 := setIntegral_sdiff_le_mul_measureReal hΩ hΩ_sharp hfin_sharp hint_sharp hle
  have h2 := mul_measureReal_le_setIntegral_sdiff hΩ hΩ_sharp hfin hint hge
  rw [measureReal_sdiff_eq_of_measureReal_eq hΩ hΩ_sharp hfin hfin_sharp hmeas] at h1
  rw [(integral_inter_add_sdiff₀ hΩ.nullMeasurableSet hint_sharp).symm,
    (integral_inter_add_sdiff₀ hΩ_sharp.nullMeasurableSet hint).symm, Set.inter_comm Ω Ω_sharp]
  exact add_le_add_right (h1.trans h2) _

/-- Squared-profile bathtub rearrangement inequality under $\mu.\mathrm{real}(\Omega^\# \setminus
\Omega) \le \mu.\mathrm{real}(\Omega \setminus \Omega^\#)$. -/
theorem setIntegral_rearrangement_le {g : E → ℝ} {Ω Ω_sharp : Set E} {t_bar : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤)
    (hint : IntegrableOn (fun x ↦ (g x) ^ 2) Ω μ)
    (hint_sharp : IntegrableOn (fun x ↦ (g x) ^ 2) Ω_sharp μ)
    (hmeas : μ.real (Ω_sharp \ Ω) ≤ μ.real (Ω \ Ω_sharp))
    (hle : ∀ x ∈ Ω_sharp \ Ω, (g x) ^ 2 ≤ t_bar) (hge : ∀ x ∈ Ω \ Ω_sharp, t_bar ≤ (g x) ^ 2) :
    (∫ x in Ω_sharp, (g x) ^ 2 ∂μ) ≤ ∫ x in Ω, (g x) ^ 2 ∂μ :=
  setIntegral_rearrangement_le_of_nonneg hΩ hΩ_sharp hfin hfin_sharp hint hint_sharp
    (fun x _ ↦ sq_nonneg (g x)) hmeas hle hge

/-- Strict lower bound $\mu.\mathrm{real}(S) \cdot t < \int_S f\,d\mu$ when $t \le f$ on $S$ and
$c \le f$ ($t < c$) on a measurable subset $A \subseteq S$ of positive real measure. -/
theorem mul_lt_setIntegral_of_subset_of_lt {f : E → ℝ} {S A : Set E} {t c : ℝ}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hS_fin : μ S ≠ ⊤)
    (hint : IntegrableOn f S μ) (hA_sub : A ⊆ S) (hA_pos : 0 < μ.real A)
    (hlt : t < c) (hge_S : ∀ x ∈ S, t ≤ f x) (hge_A : ∀ x ∈ A, c ≤ f x) :
    μ.real S * t < ∫ x in S, f x ∂μ := by
  have hS_lt : μ S < ⊤ := lt_top_iff_ne_top.mpr hS_fin
  have hA_fin : μ A ≠ ⊤ := (lt_of_le_of_lt (measure_mono hA_sub) hS_lt).ne
  have hrem_fin : μ (S \ A) ≠ ⊤ := (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hS_lt).ne
  have hinter_A : S ∩ A = A := Set.inter_eq_self_of_subset_right hA_sub
  have hint_split : (∫ x in S, f x ∂μ) = (∫ x in A, f x ∂μ) + ∫ x in S \ A, f x ∂μ := by
    simpa [hinter_A] using (integral_inter_add_sdiff₀ hA.nullMeasurableSet hint).symm
  have hmeas_split : μ.real S = μ.real A + μ.real (S \ A) := by
    simpa [hinter_A] using (measureReal_inter_add_sdiff₀ hA.nullMeasurableSet hS_fin).symm
  have h2A : μ.real A * c ≤ ∫ x in A, f x ∂μ :=
    mul_comm c (μ.real A) ▸ setIntegral_ge_of_const_le_real hA hA_fin hge_A (hint.mono_set hA_sub)
  have h2rem : μ.real (S \ A) * t ≤ ∫ x in S \ A, f x ∂μ := mul_comm t _ ▸
    setIntegral_ge_of_const_le_real (hS.diff hA) hrem_fin (fun x hx ↦ hge_S x hx.1)
      (hint.mono_set Set.sdiff_subset)
  calc μ.real S * t = μ.real A * t + μ.real (S \ A) * t := by rw [hmeas_split, add_mul]
    _ < μ.real A * c + μ.real (S \ A) * t := add_lt_add_left (mul_lt_mul_of_pos_left hlt hA_pos) _
    _ ≤ (∫ x in A, f x ∂μ) + ∫ x in S \ A, f x ∂μ := add_le_add h2A h2rem
    _ = ∫ x in S, f x ∂μ := hint_split.symm

/-- Strict Lieb–Loss bathtub rearrangement inequality via a positive-measure subset
$A \subseteq \Omega \setminus \Omega^\#$ on which $f \ge c > \bar{t}$. -/
theorem setIntegral_rearrangement_lt_of_subset_general {f : E → ℝ} {Ω Ω_sharp A : Set E}
    {t_bar c : ℝ} (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp) (hA : MeasurableSet A)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤)
    (hint : IntegrableOn f Ω μ) (hint_sharp : IntegrableOn f Ω_sharp μ)
    (hmeas : μ.real Ω_sharp = μ.real Ω) (hA_sub : A ⊆ Ω \ Ω_sharp) (hA_pos : 0 < μ.real A)
    (hlt : t_bar < c) (hle : ∀ x ∈ Ω_sharp \ Ω, f x ≤ t_bar)
    (hge_sdiff : ∀ x ∈ Ω \ Ω_sharp, t_bar ≤ f x) (hge_A : ∀ x ∈ A, c ≤ f x) :
    (∫ x in Ω_sharp, f x ∂μ) < ∫ x in Ω, f x ∂μ := by
  have hsdiff_fin : μ (Ω \ Ω_sharp) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hfin)).ne
  have h1 : (∫ x in Ω_sharp \ Ω, f x ∂μ) ≤ μ.real (Ω_sharp \ Ω) * t_bar :=
    mul_comm t_bar _ ▸ setIntegral_sdiff_le_mul_measureReal hΩ hΩ_sharp hfin_sharp hint_sharp hle
  have h2 : μ.real (Ω \ Ω_sharp) * t_bar < ∫ x in Ω \ Ω_sharp, f x ∂μ :=
    mul_lt_setIntegral_of_subset_of_lt (hΩ.diff hΩ_sharp) hA hsdiff_fin
      (hint.mono_set Set.sdiff_subset) hA_sub hA_pos hlt hge_sdiff hge_A
  rw [measureReal_sdiff_eq_of_measureReal_eq hΩ hΩ_sharp hfin hfin_sharp hmeas] at h1
  rw [(integral_inter_add_sdiff₀ hΩ.nullMeasurableSet hint_sharp).symm,
    (integral_inter_add_sdiff₀ hΩ_sharp.nullMeasurableSet hint).symm, Set.inter_comm Ω Ω_sharp]
  exact add_lt_add_right (lt_of_le_of_lt h1 h2) _

/-- Squared-profile strict bathtub rearrangement inequality via $A \subseteq \Omega \setminus
\Omega^\#$ on which $g(x)^2 \ge c > \bar{t}$. -/
theorem setIntegral_rearrangement_lt_of_subset {g : E → ℝ} {Ω Ω_sharp A : Set E} {t_bar c : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp) (hA : MeasurableSet A)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤)
    (hint : IntegrableOn (fun x ↦ (g x) ^ 2) Ω μ)
    (hint_sharp : IntegrableOn (fun x ↦ (g x) ^ 2) Ω_sharp μ)
    (hmeas : μ.real Ω_sharp = μ.real Ω) (hA_sub : A ⊆ Ω \ Ω_sharp) (hA_pos : 0 < μ.real A)
    (hlt : t_bar < c) (hle : ∀ x ∈ Ω_sharp \ Ω, (g x) ^ 2 ≤ t_bar)
    (hge_sdiff : ∀ x ∈ Ω \ Ω_sharp, t_bar ≤ (g x) ^ 2) (hge_A : ∀ x ∈ A, c ≤ (g x) ^ 2) :
    (∫ x in Ω_sharp, (g x) ^ 2 ∂μ) < ∫ x in Ω, (g x) ^ 2 ∂μ :=
  setIntegral_rearrangement_lt_of_subset_general hΩ hΩ_sharp hA hfin hfin_sharp hint hint_sharp
    hmeas hA_sub hA_pos hlt hle hge_sdiff hge_A

/-- Strict bathtub rearrangement inequality when $\mu.\mathrm{real}(\Omega \setminus \Omega^\#) > 0$
and $f \le \bar{t} < c \le f$. -/
theorem setIntegral_rearrangement_lt_general {f : E → ℝ} {Ω Ω_sharp : Set E} {t_bar c : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤)
    (hint : IntegrableOn f Ω μ) (hint_sharp : IntegrableOn f Ω_sharp μ)
    (hmeas : μ.real Ω_sharp = μ.real Ω) (hpos : 0 < μ.real (Ω \ Ω_sharp)) (hlt : t_bar < c)
    (hle : ∀ x ∈ Ω_sharp \ Ω, f x ≤ t_bar) (hge : ∀ x ∈ Ω \ Ω_sharp, c ≤ f x) :
    (∫ x in Ω_sharp, f x ∂μ) < ∫ x in Ω, f x ∂μ :=
  setIntegral_rearrangement_lt_of_subset_general hΩ hΩ_sharp (hΩ.diff hΩ_sharp) hfin hfin_sharp
    hint hint_sharp hmeas Set.Subset.rfl hpos hlt hle (fun x hx ↦ hlt.le.trans (hge x hx)) hge

/-- Squared-profile strict bathtub rearrangement inequality when
$\mu.\mathrm{real}(\Omega \setminus \Omega^\#) > 0$ and $g^2 \le \bar{t} < c \le g^2$. -/
theorem setIntegral_rearrangement_lt {g : E → ℝ} {Ω Ω_sharp : Set E} {t_bar c : ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_sharp : MeasurableSet Ω_sharp)
    (hfin : μ Ω ≠ ⊤) (hfin_sharp : μ Ω_sharp ≠ ⊤)
    (hint : IntegrableOn (fun x ↦ (g x) ^ 2) Ω μ)
    (hint_sharp : IntegrableOn (fun x ↦ (g x) ^ 2) Ω_sharp μ)
    (hmeas : μ.real Ω_sharp = μ.real Ω) (hpos : 0 < μ.real (Ω \ Ω_sharp)) (hlt : t_bar < c)
    (hle : ∀ x ∈ Ω_sharp \ Ω, (g x) ^ 2 ≤ t_bar) (hge : ∀ x ∈ Ω \ Ω_sharp, c ≤ (g x) ^ 2) :
    (∫ x in Ω_sharp, (g x) ^ 2 ∂μ) < ∫ x in Ω, (g x) ^ 2 ∂μ :=
  setIntegral_rearrangement_lt_general hΩ hΩ_sharp hfin hfin_sharp hint hint_sharp hmeas hpos hlt
    hle hge

end MeasureTheory
end BathtubRearrangement

section OpenSetClosure

open MeasureTheory

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}
  [μ.IsOpenPosMeasure] {U V : Set E}

/-- Under an open-positive measure, if $U$ is open and $\mu(U \setminus V) = 0$, then
$U \subseteq \overline{V}$. -/
theorem IsOpen.subset_closure_of_measure_sdiff_eq_zero (hU : IsOpen U) (h : μ (U \ V) = 0) :
    U ⊆ closure V := hU.subset_closure_of_ae_le (ae_subset.mpr h)

/-- Under an open-positive measure, if $U$ is open, $\mu(U \setminus V) < \infty$, and
$\mu.\mathrm{real}(U \setminus V) = 0$, then $U \subseteq \overline{V}$. -/
theorem IsOpen.subset_closure_of_measureReal_sdiff_eq_zero (hU : IsOpen U)
    (hfin : μ (U \ V) ≠ ⊤) (h : μ.real (U \ V) = 0) : U ⊆ closure V :=
  hU.subset_closure_of_measure_sdiff_eq_zero
    ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right hfin)

/-- Under an open-positive measure, if $U$ is open and $U \le^{\mathrm{ae}}_\mu V$, then
$U \subseteq \overline{V}$. -/
theorem IsOpen.subset_closure_of_ae_subset (hU : IsOpen U) (h : U ≤ᵐ[μ] V) : U ⊆ closure V :=
  hU.subset_closure_of_ae_le h

/-- Under an open-positive measure, if $U$ is open and $U =^{\mathrm{ae}}_\mu V$, then
$U \subseteq \overline{V}$. -/
theorem IsOpen.subset_closure_of_ae_eq (hU : IsOpen U) (h : U =ᵐ[μ] V) : U ⊆ closure V :=
  hU.subset_closure_of_ae_le h.subset

/-- Under an open-positive measure, if $U$ is open and $U \le^{\mathrm{ae}}_\mu V$, then
$\overline{U} \subseteq \overline{V}$. -/
theorem IsOpen.closure_subset_closure_of_ae_subset (hU : IsOpen U) (h : U ≤ᵐ[μ] V) :
    closure U ⊆ closure V := closure_minimal (hU.subset_closure_of_ae_le h) isClosed_closure

/-- In a real seminormed space with an open-positive measure, if $U$ is open, $R > 0$, and
$U =^{\mathrm{ae}}_\nu B(x, R)$, then $\overline{U} = \overline{B}(x, R)$. -/
theorem IsOpen.closure_eq_closedBall_of_ae_eq_ball {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] {ν : Measure F} [ν.IsOpenPosMeasure]
    {U : Set F} {x : F} {R : ℝ} (hU : IsOpen U) (hR : 0 < R) (h : U =ᵐ[ν] Metric.ball x R) :
    closure U = Metric.closedBall x R := by
  rw [hU.closure_eq_of_ae_eq Metric.isOpen_ball h, closure_ball x hR.ne']

end OpenSetClosure

section PositivelyHomogeneous

namespace MeasureTheory

/-- A function $g : E \to \mathbb{R}$ is positively homogeneous of degree $\alpha \in \mathbb{R}$
if $g(t \cdot x) = t^\alpha g(x)$ for all $t > 0$ and $x \in E$. -/
def IsPositivelyHomogeneous {E : Type*} [SMul ℝ E] (α : ℝ) (g : E → ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : E, g (t • x) = t ^ α * g x

/-- Unfolding equivalence for `IsPositivelyHomogeneous`. -/
@[simp, grind =] lemma isPositivelyHomogeneous_iff {E : Type*} [SMul ℝ E] {α : ℝ} {g : E → ℝ} :
    IsPositivelyHomogeneous α g ↔ ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : E, g (t • x) = t ^ α * g x := Iff.rfl

/-- The zero function $E \to \mathbb{R}$ is positively homogeneous of any degree $\alpha$. -/
lemma IsPositivelyHomogeneous.zero {E : Type*} [SMul ℝ E] (α : ℝ) :
    IsPositivelyHomogeneous α (0 : E → ℝ) := fun _ _ _ ↦ by simp

/-- The pointwise sum of two degree-$\alpha$ positively homogeneous functions is positively
homogeneous of degree $\alpha$. -/
lemma IsPositivelyHomogeneous.add {E : Type*} [SMul ℝ E] {α : ℝ} {f g : E → ℝ}
    (hf : IsPositivelyHomogeneous α f) (hg : IsPositivelyHomogeneous α g) :
    IsPositivelyHomogeneous α (fun x ↦ f x + g x) :=
  fun _ ht x ↦ by simp only [hf ht x, hg ht x, mul_add]

/-- Scaling a degree-$\alpha$ positively homogeneous function by $c \in \mathbb{R}$ preserves
degree-$\alpha$ positive homogeneity. -/
lemma IsPositivelyHomogeneous.const_mul {E : Type*} [SMul ℝ E] {α c : ℝ} {g : E → ℝ}
    (hg : IsPositivelyHomogeneous α g) : IsPositivelyHomogeneous α (fun x ↦ c * g x) :=
  fun _ ht x ↦ by simp only [hg ht x, mul_left_comm]

/-- A function positively homogeneous of degree $\alpha > 0$ vanishes at $0$. -/
lemma IsPositivelyHomogeneous.map_zero {E : Type*} [Zero E] [SMulZeroClass ℝ E]
    {α : ℝ} {g : E → ℝ} (hg : IsPositivelyHomogeneous α g) (hα : 0 < α) : g 0 = 0 := by
  have h2 : g ((2 : ℝ) • (0 : E)) = (2 : ℝ) ^ α * g 0 := hg zero_lt_two 0
  rw [smul_zero] at h2
  have hpow : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  exact (mul_eq_zero.mp (show ((2 : ℝ) ^ α - 1) * g 0 = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hpow.ne')

/-- For $\alpha > 0$, the constant function $1$ is not positively homogeneous of degree
$\alpha$. -/
lemma not_isPositivelyHomogeneous_const_one {E : Type*} [Zero E] [SMulZeroClass ℝ E]
    {α : ℝ} (hα : 0 < α) : ¬ IsPositivelyHomogeneous α (fun _ : E ↦ (1 : ℝ)) :=
  fun hg ↦ one_ne_zero (hg.map_zero hα)

/-- For $\alpha > 0$, there exists a nonzero function $E \to \mathbb{R}$ that is not positively
homogeneous of degree $\alpha$. -/
theorem exists_not_isPositivelyHomogeneous (E : Type*) [Zero E] [SMulZeroClass ℝ E]
    {α : ℝ} (hα : 0 < α) : ∃ g : E → ℝ, g ≠ 0 ∧ ¬ IsPositivelyHomogeneous α g :=
  ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), not_isPositivelyHomogeneous_const_one hα⟩

section NormedWeights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function $g : E \to \mathbb{R}$ is a homogeneous weight of degree $\alpha$ if it is
positively homogeneous of degree $\alpha$, continuous on $E$, and strictly positive off $0$. -/
def IsHomogeneousWeight (α : ℝ) (g : E → ℝ) : Prop :=
  IsPositivelyHomogeneous α g ∧ Continuous g ∧ ∀ x : E, x ≠ 0 → 0 < g x

/-- Unfolding equivalence for `IsHomogeneousWeight`. -/
@[simp, grind =] lemma isHomogeneousWeight_iff {α : ℝ} {g : E → ℝ} :
    IsHomogeneousWeight α g ↔
      IsPositivelyHomogeneous α g ∧ Continuous g ∧ ∀ x : E, x ≠ 0 → 0 < g x := Iff.rfl

/-- Every homogeneous weight of degree $\alpha$ is positively homogeneous of degree $\alpha$. -/
lemma IsHomogeneousWeight.isPositivelyHomogeneous {α : ℝ} {g : E → ℝ}
    (hg : IsHomogeneousWeight α g) : IsPositivelyHomogeneous α g := hg.1

/-- Every homogeneous weight is continuous on $E$. -/
lemma IsHomogeneousWeight.continuous {α : ℝ} {g : E → ℝ} (hg : IsHomogeneousWeight α g) :
    Continuous g := hg.2.1

/-- Every homogeneous weight is strictly positive at every nonzero $x \in E$. -/
lemma IsHomogeneousWeight.pos_of_ne_zero {α : ℝ} {g : E → ℝ} (hg : IsHomogeneousWeight α g)
    (x : E) (hx : x ≠ 0) : 0 < g x := hg.2.2 x hx

/-- The pointwise sum of two degree-$\alpha$ homogeneous weights is a homogeneous weight of
degree $\alpha$. -/
lemma IsHomogeneousWeight.add {α : ℝ} {f g : E → ℝ} (hf : IsHomogeneousWeight α f)
    (hg : IsHomogeneousWeight α g) : IsHomogeneousWeight α (fun x ↦ f x + g x) :=
  ⟨hf.isPositivelyHomogeneous.add hg.isPositivelyHomogeneous, hf.continuous.add hg.continuous,
    fun x hx ↦ add_pos (hf.pos_of_ne_zero x hx) (hg.pos_of_ne_zero x hx)⟩

/-- Multiplying a degree-$\alpha$ homogeneous weight by $c > 0$ yields a homogeneous weight of
degree $\alpha$. -/
lemma IsHomogeneousWeight.const_mul {α c : ℝ} (hc : 0 < c) {g : E → ℝ}
    (hg : IsHomogeneousWeight α g) : IsHomogeneousWeight α (fun x ↦ c * g x) :=
  ⟨hg.isPositivelyHomogeneous.const_mul, continuous_const.mul hg.continuous,
    fun x hx ↦ mul_pos hc (hg.pos_of_ne_zero x hx)⟩

/-- A function $g : E \to \mathbb{R}$ is an admissible weight of degree $\alpha$ if it is
positively homogeneous of degree $\alpha$, locally Hölder continuous on bounded sets, and strictly
positive off $0$. -/
def IsAdmissibleWeight (α : ℝ) (g : E → ℝ) : Prop :=
  IsPositivelyHomogeneous α g ∧
    (∀ s : Set E, Bornology.IsBounded s →
      ∃ r : NNReal, 0 < r ∧ ∃ C : NNReal, HolderOnWith C r g s) ∧
    ∀ x : E, x ≠ 0 → 0 < g x

/-- Unfolding equivalence for `IsAdmissibleWeight`. -/
@[simp, grind =] lemma isAdmissibleWeight_iff {α : ℝ} {g : E → ℝ} :
    IsAdmissibleWeight α g ↔
      IsPositivelyHomogeneous α g ∧
        (∀ s : Set E, Bornology.IsBounded s →
          ∃ r : NNReal, 0 < r ∧ ∃ C : NNReal, HolderOnWith C r g s) ∧
        ∀ x : E, x ≠ 0 → 0 < g x := Iff.rfl

/-- Every admissible weight of degree $\alpha$ is positively homogeneous of degree $\alpha$. -/
lemma IsAdmissibleWeight.isPositivelyHomogeneous {α : ℝ} {g : E → ℝ}
    (hg : IsAdmissibleWeight α g) : IsPositivelyHomogeneous α g := hg.1

/-- Every admissible weight is Hölder continuous with some positive exponent on each bounded
subset $s \subseteq E$. -/
lemma IsAdmissibleWeight.exists_holderOnWith_of_isBounded {α : ℝ} {g : E → ℝ}
    (hg : IsAdmissibleWeight α g) {s : Set E} (hs : Bornology.IsBounded s) :
    ∃ r : NNReal, 0 < r ∧ ∃ C : NNReal, HolderOnWith C r g s := hg.2.1 s hs

/-- Every admissible weight is strictly positive at every nonzero $x \in E$. -/
lemma IsAdmissibleWeight.pos_of_ne_zero {α : ℝ} {g : E → ℝ} (hg : IsAdmissibleWeight α g)
    (x : E) (hx : x ≠ 0) : 0 < g x := hg.2.2 x hx

/-- Every admissible weight is continuous on $E$. -/
lemma IsAdmissibleWeight.continuous {α : ℝ} {g : E → ℝ} (hg : IsAdmissibleWeight α g) :
    Continuous g := by
  rw [continuous_iff_continuousAt]; intro x
  rcases hg.exists_holderOnWith_of_isBounded (Metric.isBounded_ball (x := x) (r := 1)) with
    ⟨r, hr, _, hhold⟩
  exact (hhold.continuousOn hr).continuousAt (Metric.ball_mem_nhds x zero_lt_one)

/-- Every admissible weight of degree $\alpha$ is a homogeneous weight of degree $\alpha$. -/
lemma IsAdmissibleWeight.isHomogeneousWeight {α : ℝ} {g : E → ℝ} (hg : IsAdmissibleWeight α g) :
    IsHomogeneousWeight α g := ⟨hg.isPositivelyHomogeneous, hg.continuous, hg.pos_of_ne_zero⟩

/-- Multiplying a degree-$\alpha$ admissible weight by $c > 0$ yields an admissible weight of
degree $\alpha$. -/
lemma IsAdmissibleWeight.const_mul {α c : ℝ} (hc : 0 < c) {g : E → ℝ}
    (hg : IsAdmissibleWeight α g) : IsAdmissibleWeight α (fun x ↦ c * g x) := by
  refine ⟨hg.isPositivelyHomogeneous.const_mul, fun s hs ↦ ?_,
    fun x hx ↦ mul_pos hc (hg.pos_of_ne_zero x hx)⟩
  rcases hg.exists_holderOnWith_of_isBounded hs with ⟨r, hr, C, hhold⟩
  let c_nn : NNReal := ⟨c, hc.le⟩
  refine ⟨r, hr, c_nn * C, fun x hx y hy ↦ ?_⟩
  rw [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc, ← Real.dist_eq,
    ENNReal.ofReal_mul hc.le, ← edist_dist]
  change ENNReal.ofReal (c_nn : ℝ) * edist (g x) (g y) ≤ ↑(c_nn * C) * edist x y ^ (r : ℝ)
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (hhold x hx y hy) (c_nn : ENNReal)

end NormedWeights

/-- Canonical radial weight $g(x) = k \|x\|^\alpha$ of degree $\alpha$ and coefficient $k$. -/
noncomputable def radialWeight {E : Type*} [NormedAddCommGroup E] (k α : ℝ) (x : E) : ℝ :=
  k * ‖x‖ ^ α

/-- Definitional function equality for `radialWeight k α`. -/
lemma radialWeight_def {E : Type*} [NormedAddCommGroup E] (k α : ℝ) :
    (radialWeight k α : E → ℝ) = fun x ↦ k * ‖x‖ ^ α := rfl

/-- Pointwise evaluation of `radialWeight k α` as $k \|x\|^\alpha$. -/
@[simp, grind =] lemma radialWeight_apply {E : Type*} [NormedAddCommGroup E] (k α : ℝ) (x : E) :
    radialWeight k α x = k * ‖x‖ ^ α := rfl

/-- For $\alpha > 0$, `radialWeight k α` vanishes at $0$. -/
lemma radialWeight_zero {E : Type*} [NormedAddCommGroup E] (k : ℝ) {α : ℝ} (hα : 0 < α) :
    radialWeight k α (0 : E) = 0 := by simp [radialWeight_apply, Real.zero_rpow hα.ne']

/-- For $\alpha \ge 0$, `radialWeight k α` is continuous on $E$. -/
lemma continuous_radialWeight {E : Type*} [NormedAddCommGroup E] (k : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Continuous (radialWeight k α : E → ℝ) :=
  continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hα)

/-- For $k > 0$ and $x \ne 0$, `radialWeight k α x` is strictly positive. -/
lemma radialWeight_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E] {k : ℝ} (hk : 0 < k) (α : ℝ)
    {x : E} (hx : x ≠ 0) : 0 < radialWeight k α x :=
  mul_pos hk (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α)

/-- For $k \ge 0$ and $0 < \alpha \le 1$, `radialWeight k α` is globally $\alpha$-Hölder continuous
with constant $k$. -/
theorem holderWith_radialWeight_of_le_one {F : Type*} [NormedAddCommGroup F]
    {k α : ℝ} (hk : 0 ≤ k) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HolderWith ⟨k, hk⟩ ⟨α, hα0.le⟩ (radialWeight k α : F → ℝ) := by
  let C : NNReal := ⟨k, hk⟩; let r : NNReal := ⟨α, hα0.le⟩
  intro x y; rw [edist_dist, edist_dist]
  have hdist : dist (radialWeight k α x) (radialWeight k α y) ≤ (C : ℝ) * dist x y ^ (r : ℝ) := by
    dsimp only [C, r]
    rw [Real.dist_eq, radialWeight_apply, radialWeight_apply, ← mul_sub, abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left
      ((Real.abs_rpow_sub_rpow_le (norm_nonneg x) (norm_nonneg y) hα0.le hα1).trans
        (Real.rpow_le_rpow (abs_nonneg _) (dist_eq_norm x y ▸ abs_norm_sub_norm_le x y) hα0.le)) hk
  calc ENNReal.ofReal (dist (radialWeight k α x) (radialWeight k α y))
      ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (r : ℝ)) := ENNReal.ofReal_le_ofReal hdist
    _ = (C : ENNReal) * ENNReal.ofReal (dist x y) ^ (r : ℝ) := by
      rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]

/-- For $\alpha \ge 1$ and $0 \le a, b \le R$,
$|a^\alpha - b^\alpha| \le \alpha R^{\alpha - 1} |a - b|$. -/
theorem abs_rpow_sub_rpow_le_of_one_le {α R : ℝ} (hα : 1 ≤ α) {a b : ℝ}
    (ha0 : 0 ≤ a) (haR : a ≤ R) (hb0 : 0 ≤ b) (hbR : b ≤ R) :
    |a ^ α - b ^ α| ≤ α * R ^ (α - 1) * |a - b| := by
  have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) R,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) (Set.Icc 0 R) x :=
    fun x _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hα)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) R, ‖α * x ^ (α - 1)‖ ≤ α * R ^ (α - 1) := fun x hx ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hα) (Real.rpow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr hα))
      (zero_le_one.trans hα)
  simpa [Real.norm_eq_abs] using (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbound ⟨hb0, hbR⟩ ⟨ha0, haR⟩

/-- For $k \ge 0$, $\alpha \ge 1$, and $R \ge 0$, `radialWeight k α` is Lipschitz on
$\overline{B}(0, R)$. -/
theorem lipschitzOnWith_radialWeight_closedBall_of_one_le {E : Type*} [NormedAddCommGroup E]
    {k α R : ℝ} (hk : 0 ≤ k) (hα : 1 ≤ α) (hR : 0 ≤ R) :
    LipschitzOnWith (NNReal.mk (k * (α * R ^ (α - 1)))
      (mul_nonneg hk (mul_nonneg (zero_le_one.trans hα) (Real.rpow_nonneg hR _))))
      (radialWeight k α : E → ℝ) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_closedBall_zero_iff] at hx hy
  rw [NNReal.coe_mk, Real.dist_eq, radialWeight_apply, radialWeight_apply, ← mul_sub, abs_mul,
    abs_of_nonneg hk, mul_assoc]
  refine mul_le_mul_of_nonneg_left
    ((abs_rpow_sub_rpow_le_of_one_le hα (norm_nonneg x) hx (norm_nonneg y) hy).trans ?_) hk
  exact mul_le_mul_of_nonneg_left (dist_eq_norm x y ▸ abs_norm_sub_norm_le x y)
    (mul_nonneg (zero_le_one.trans hα) (Real.rpow_nonneg hR _))

/-- On a nontrivial normed group, `radialWeight k α` is nonzero whenever $k \ne 0$. -/
lemma radialWeight_ne_zero {E : Type*} [NormedAddCommGroup E] [Nontrivial E]
    {k : ℝ} (hk : k ≠ 0) (α : ℝ) : (radialWeight k α : E → ℝ) ≠ 0 :=
  let ⟨x, hx⟩ := exists_ne (0 : E)
  fun h0 ↦ mul_ne_zero hk (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α).ne' (congrFun h0 x)

/-- `radialWeight k α` is positively homogeneous of degree $\alpha$. -/
lemma isPositivelyHomogeneous_radialWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k α : ℝ) : IsPositivelyHomogeneous α (radialWeight k α : E → ℝ) := fun _ ht x ↦ by
  simp only [radialWeight_apply, norm_smul, Real.norm_of_nonneg ht.le,
    Real.mul_rpow ht.le (norm_nonneg x), mul_left_comm]

/-- For $k > 0$ and $\alpha > 0$, `radialWeight k α` is a homogeneous weight of degree $\alpha$. -/
theorem isHomogeneousWeight_radialWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k α : ℝ} (hk : 0 < k) (hα : 0 < α) : IsHomogeneousWeight α (radialWeight k α : E → ℝ) :=
  ⟨isPositivelyHomogeneous_radialWeight k α, continuous_radialWeight k hα.le,
    fun _ hx ↦ radialWeight_pos_of_ne_zero hk α hx⟩

/-- On a nontrivial real normed space, `radialWeight k α` with $k \le 0$ is not a homogeneous
weight. -/
theorem not_isHomogeneousWeight_radialWeight_of_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {k : ℝ} (hk : k ≤ 0) (α : ℝ) :
    ¬ IsHomogeneousWeight α (radialWeight k α : E → ℝ) :=
  let ⟨x, hx⟩ := exists_ne (0 : E)
  fun hg ↦ not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hk (Real.rpow_nonneg (norm_nonneg x) α))
    (hg.pos_of_ne_zero x hx)

/-- For $k > 0$ and $\alpha > 0$, `radialWeight k α` is an admissible weight of degree $\alpha$. -/
theorem isAdmissibleWeight_radialWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k α : ℝ} (hk : 0 < k) (hα : 0 < α) : IsAdmissibleWeight α (radialWeight k α : E → ℝ) := by
  refine ⟨isPositivelyHomogeneous_radialWeight k α, fun s hs ↦ ?_,
    fun _ hx ↦ radialWeight_pos_of_ne_zero hk α hx⟩
  rcases le_or_gt α 1 with hα1 | hα1
  · exact ⟨⟨α, hα.le⟩, hα, ⟨k, hk.le⟩,
      (holderWith_radialWeight_of_le_one hk.le hα hα1).holderOnWith s⟩
  · rcases hs.subset_closedBall (0 : E) with ⟨R, hsub⟩
    exact ⟨1, zero_lt_one, _, holderOnWith_one.mpr <|
      (lipschitzOnWith_radialWeight_closedBall_of_one_le hk.le hα1.le (le_max_right R 0)).mono
        (hsub.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))⟩

/-- Positive non-vacuity witness for `IsPositivelyHomogeneous` on any nontrivial normed space. -/
theorem exists_isPositivelyHomogeneous (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (α : ℝ) : ∃ g : E → ℝ, g ≠ 0 ∧ IsPositivelyHomogeneous α g :=
  ⟨radialWeight 1 α, radialWeight_ne_zero one_ne_zero α, isPositivelyHomogeneous_radialWeight 1 α⟩

/-- Positive non-vacuity witness for `IsHomogeneousWeight` on any nontrivial normed space. -/
theorem exists_isHomogeneousWeight (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {α : ℝ} (hα : 0 < α) : ∃ g : E → ℝ, g ≠ 0 ∧ IsHomogeneousWeight α g :=
  ⟨radialWeight 1 α, radialWeight_ne_zero one_ne_zero α,
    isHomogeneousWeight_radialWeight zero_lt_one hα⟩

/-- Negative non-tautology witness for `IsHomogeneousWeight` on any nontrivial normed space. -/
theorem exists_not_isHomogeneousWeight (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (α : ℝ) : ∃ g : E → ℝ, g ≠ 0 ∧ ¬ IsHomogeneousWeight α g :=
  ⟨radialWeight (-1) α, radialWeight_ne_zero (by norm_num) α,
    not_isHomogeneousWeight_radialWeight_of_nonpos (by norm_num) α⟩

/-- Positive non-vacuity witness for `IsAdmissibleWeight` on any nontrivial normed space. -/
theorem exists_isAdmissibleWeight (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {α : ℝ} (hα : 0 < α) : ∃ g : E → ℝ, g ≠ 0 ∧ IsAdmissibleWeight α g :=
  ⟨radialWeight 1 α, radialWeight_ne_zero one_ne_zero α,
    isAdmissibleWeight_radialWeight zero_lt_one hα⟩

/-- Negative non-tautology witness for `IsAdmissibleWeight` on any nontrivial normed space. -/
theorem exists_not_isAdmissibleWeight (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (α : ℝ) : ∃ g : E → ℝ, g ≠ 0 ∧ ¬ IsAdmissibleWeight α g :=
  ⟨radialWeight (-1) α, radialWeight_ne_zero (by norm_num) α, fun hg ↦
    not_isHomogeneousWeight_radialWeight_of_nonpos (by norm_num) α hg.isHomogeneousWeight⟩

/-- A function $g : E \to \mathbb{R}$ on a normed group is radial if $g(x) = g(y)$ whenever
$\|x\| = \|y\|$. -/
def IsRadialFunction {E : Type*} [NormedAddCommGroup E] (g : E → ℝ) : Prop :=
  ∀ x y : E, ‖x‖ = ‖y‖ → g x = g y

/-- Unfolding equivalence for `IsRadialFunction`. -/
@[simp, grind =] lemma isRadialFunction_iff {E : Type*} [NormedAddCommGroup E] {g : E → ℝ} :
    IsRadialFunction g ↔ ∀ x y : E, ‖x‖ = ‖y‖ → g x = g y := Iff.rfl

/-- Composing a radial function with a linear isometric equivalence yields a radial function. -/
lemma IsRadialFunction.comp_linearIsometryEquiv {E F R : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [Semiring R] [Module R E] [Module R F]
    {g : F → ℝ} (hg : IsRadialFunction g) (e : E ≃ₗᵢ[R] F) : IsRadialFunction (g ∘ e) :=
  fun x y hxy ↦ hg (e x) (e y) (by simpa only [LinearIsometryEquiv.norm_map] using hxy)

/-- A function $g : F \to \mathbb{R}$ is radial if and only if $g \circ e$ is radial for a linear
isometric equivalence $e : E \simeq_{\mathrm{li}} F$. -/
@[grind =] lemma isRadialFunction_comp_linearIsometryEquiv_iff {E F R : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [Semiring R] [Module R E] [Module R F]
    (g : F → ℝ) (e : E ≃ₗᵢ[R] F) : IsRadialFunction (g ∘ e) ↔ IsRadialFunction g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearIsometryEquiv e⟩
  convert h.comp_linearIsometryEquiv e.symm; ext; simp

/-- Every canonical radial weight `radialWeight k α` is a radial function. -/
lemma isRadialFunction_radialWeight {E : Type*} [NormedAddCommGroup E] (k α : ℝ) :
    IsRadialFunction (radialWeight k α : E → ℝ) := fun _ _ h ↦ by simp [h]

/-- Positive non-vacuity witness for `IsRadialFunction` on any nontrivial normed group. -/
theorem exists_isRadialFunction (E : Type*) [NormedAddCommGroup E] [Nontrivial E] :
    ∃ g : E → ℝ, g ≠ 0 ∧ IsRadialFunction g :=
  ⟨radialWeight 1 1, radialWeight_ne_zero one_ne_zero 1, isRadialFunction_radialWeight 1 1⟩

/-- For $N \ne 0$, the first coordinate projection on $\mathbb{R}^N$ is not radial. -/
theorem not_isRadialFunction_coord (N : ℕ) [NeZero N] :
    ¬ IsRadialFunction (fun x : EuclideanSpace ℝ (Fin N) ↦ x (0 : Fin N)) := fun hrad ↦ by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (0 : Fin N) (1 : ℝ)
  have heq := hrad e₀ (-e₀) (norm_neg e₀).symm
  simp only [PiLp.neg_apply, e₀, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at heq
  linarith

/-- Negative non-tautology witness for `IsRadialFunction` on $\mathbb{R}^N$ ($N \ne 0$). -/
theorem exists_not_isRadialFunction (N : ℕ) [NeZero N] :
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ, g ≠ 0 ∧ ¬ IsRadialFunction g := by
  refine ⟨fun x ↦ x (0 : Fin N), fun h0 ↦ ?_, not_isRadialFunction_coord N⟩
  have h1 := congrFun h0 (EuclideanSpace.single (0 : Fin N) (1 : ℝ))
  simp [EuclideanSpace.single] at h1

/-- If $g : F \to \mathbb{R}$ is positively homogeneous of degree $\alpha > 0$ and radial, and
$\|e_0\| = 1$, then $g(x) = g(e_0) \|x\|^\alpha$ for all $x \in F$. -/
theorem eq_radialWeight_of_isRadialFunction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 < α) {g : F → ℝ} (hg_hom : IsPositivelyHomogeneous α g)
    (hg_rad : IsRadialFunction g) {e₀ : F} (he₀ : ‖e₀‖ = 1) (x : F) :
    g x = radialWeight (g e₀) α x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hg_hom.map_zero hα, radialWeight_zero (g e₀) hα]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hnorm_eq : ‖x‖ = ‖‖x‖ • e₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg hnorm_pos.le, he₀, mul_one]
    rw [hg_rad x (‖x‖ • e₀) hnorm_eq, hg_hom hnorm_pos e₀, radialWeight_apply, mul_comm]

/-- On $\mathbb{R}^N$ ($N \ne 0$), any radial function $h$ positively homogeneous of degree
$\alpha > 0$ and strictly positive off $0$ equals `radialWeight k α` for some $k > 0$. -/
theorem exists_pos_eq_radialWeight_of_isRadialFunction (N : ℕ) [NeZero N]
    {α : ℝ} (hα : 0 < α) {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh_hom : IsPositivelyHomogeneous α h)
    (hh_pos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < h x) (hh_rad : IsRadialFunction h) :
    ∃ k > 0, h = radialWeight k α := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (0 : Fin N) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  exact ⟨h e₀, hh_pos e₀ (norm_ne_zero_iff.mp (he₀_norm.symm ▸ one_ne_zero)),
    funext (eq_radialWeight_of_isRadialFunction hα hh_hom hh_rad he₀_norm)⟩

/-- On $\mathbb{R}^N$ ($N \ne 0$), a positively homogeneous function $h$ of degree $\alpha > 0$ is
radial if and only if $h = \mathrm{radialWeight}\;k\;\alpha$ for some $k \in \mathbb{R}$. -/
theorem isRadialFunction_iff_exists_radialWeight (N : ℕ) [NeZero N]
    {α : ℝ} (hα : 0 < α) {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh_hom : IsPositivelyHomogeneous α h) :
    IsRadialFunction h ↔ ∃ k : ℝ, h = radialWeight k α := by
  refine ⟨fun hh_rad ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ isRadialFunction_radialWeight k α⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (0 : Fin N) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  exact ⟨h e₀, funext (eq_radialWeight_of_isRadialFunction hα hh_hom hh_rad he₀_norm)⟩

end MeasureTheory
end PositivelyHomogeneous

section RadialRearrangement

namespace MeasureTheory

/-- Monotonicity of $(k \cdot a^\alpha)^2$ for $k \ge 0$, $\alpha \ge 0$, and $0 \le a \le b$. -/
theorem sq_mul_rpow_le_sq_mul_rpow {k α a b : ℝ} (hk : 0 ≤ k) (hα : 0 ≤ α)
    (ha : 0 ≤ a) (hab : a ≤ b) : (k * a ^ α) ^ 2 ≤ (k * b ^ α) ^ 2 := by
  refine sq_le_sq.mpr ?_
  rw [abs_of_nonneg (mul_nonneg hk (Real.rpow_nonneg ha α)),
    abs_of_nonneg (mul_nonneg hk (Real.rpow_nonneg (ha.trans hab) α))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hα) hk

/-- Strict monotonicity of $(k \cdot a^\alpha)^2$ for $k > 0$, $\alpha > 0$, and $0 \le a < b$. -/
theorem sq_mul_rpow_lt_sq_mul_rpow {k α a b : ℝ} (hk : 0 < k) (hα : 0 < α)
    (ha : 0 ≤ a) (hab : a < b) : (k * a ^ α) ^ 2 < (k * b ^ α) ^ 2 := by
  refine sq_lt_sq.mpr ?_
  rw [abs_of_nonneg (mul_nonneg hk.le (Real.rpow_nonneg ha α)),
    abs_of_pos (mul_pos hk (Real.rpow_pos_of_pos (ha.trans_lt hab) α))]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab hα) hk

private lemma sq_mul_norm_rpow_le_of_mem_ball {F : Type*} [NormedAddCommGroup F]
    {k α R : ℝ} (hk : 0 ≤ k) (hα : 0 ≤ α) {x : F} (hx : x ∈ Metric.ball (0 : F) R) :
    (k * ‖x‖ ^ α) ^ 2 ≤ (k * R ^ α) ^ 2 :=
  sq_mul_rpow_le_sq_mul_rpow hk hα (norm_nonneg x) (mem_ball_zero_iff.mp hx).le

private lemma sq_mul_rpow_le_sq_mul_norm_rpow_of_notMem_ball {F : Type*} [NormedAddCommGroup F]
    {k α R : ℝ} (hk : 0 ≤ k) (hα : 0 ≤ α) (hR : 0 ≤ R) {x : F} (hx : x ∉ Metric.ball (0 : F) R) :
    (k * R ^ α) ^ 2 ≤ (k * ‖x‖ ^ α) ^ 2 :=
  sq_mul_rpow_le_sq_mul_rpow hk hα hR (not_lt.mp (mem_ball_zero_iff.not.mp hx))

/-- Non-strict centered-ball radial power-weight rearrangement inequality. -/
theorem setIntegral_ball_norm_rpow_le_of_measureReal_le {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {μ : Measure F}
    {k α R : ℝ} (hk : 0 ≤ k) (hα : 0 ≤ α) (hR : 0 ≤ R)
    {Ω : Set F} (hΩ : MeasurableSet Ω) (hfin : μ Ω ≠ ⊤) (hfin_ball : μ (Metric.ball (0 : F) R) ≠ ⊤)
    (hint : IntegrableOn (fun x : F ↦ (k * ‖x‖ ^ α) ^ 2) Ω μ)
    (hint_ball : IntegrableOn (fun x : F ↦ (k * ‖x‖ ^ α) ^ 2) (Metric.ball (0 : F) R) μ)
    (hmeas : μ.real (Metric.ball (0 : F) R \ Ω) ≤ μ.real (Ω \ Metric.ball (0 : F) R)) :
    (∫ x in Metric.ball (0 : F) R, (k * ‖x‖ ^ α) ^ 2 ∂μ) ≤
      ∫ x in Ω, (k * ‖x‖ ^ α) ^ 2 ∂μ :=
  setIntegral_rearrangement_le (t_bar := (k * R ^ α) ^ 2) hΩ Metric.isOpen_ball.measurableSet hfin
    hfin_ball hint hint_ball hmeas (fun _ hx ↦ sq_mul_norm_rpow_le_of_mem_ball hk hα hx.1)
    (fun _ hx ↦ sq_mul_rpow_le_sq_mul_norm_rpow_of_notMem_ball hk hα hR hx.2)

/-- On $\mathbb{R}^N$ ($N \ne 0$), if $|\Omega \setminus B(0, R)| > 0$, then
$\mathrm{vol}(\Omega \setminus \overline{B}(0, R)) \ne 0$. -/
theorem measure_sdiff_closedBall_ne_zero_of_sdiff_ball_pos {N : ℕ} [NeZero N] {R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hpos : 0 < volume.real (Ω \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) :
    volume (Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) ≠ 0 := fun hzero ↦ by
  have hsdiff_sub : Ω \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ⊆
      (Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) ∪
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) R := fun x hx ↦ by
    rw [← Metric.ball_union_sphere]
    by_cases hxS : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) R
    · exact Or.inr hxS
    · exact Or.inl ⟨hx.1, fun hxB ↦ hx.2 (Or.resolve_right hxB hxS)⟩
  have hle := (measure_mono (μ := volume) hsdiff_sub).trans (measure_union_le _ _)
  rw [hzero, Measure.addHaar_sphere volume 0 R, add_zero, nonpos_iff_eq_zero] at hle
  exact (ENNReal.toReal_pos_iff.mp hpos).1.ne' hle

/-- On $\mathbb{R}^N$ ($N \ne 0$), if $|\Omega \setminus B(0, R)| > 0$, there exists $n \in
\mathbb{N}$ such that $\{x \in \Omega \mid R + (n + 1)^{-1} \le \|x\|\}$ has nonzero measure. -/
theorem exists_nat_measure_norm_ge_ne_zero_of_sdiff_ball_pos {N : ℕ} [NeZero N] {R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hpos : 0 < volume.real (Ω \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) :
    ∃ n : ℕ,
      volume {x : EuclideanSpace ℝ (Fin N) | x ∈ Ω ∧ R + 1 / ((n : ℝ) + 1) ≤ ‖x‖} ≠ 0 := by
  have hCB_ne_zero := measure_sdiff_closedBall_ne_zero_of_sdiff_ball_pos hpos
  have hsub : Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R ⊆
      ⋃ n : ℕ, {x : EuclideanSpace ℝ (Fin N) | x ∈ Ω ∧ R + 1 / ((n : ℝ) + 1) ≤ ‖x‖} :=
    fun x hx ↦ by
      rcases exists_nat_one_div_lt (sub_pos.mpr (not_le.mp (mem_closedBall_zero_iff.not.mp hx.2)))
        with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, hx.1, by linarith⟩
  by_contra h_all; push Not at h_all
  exact hCB_ne_zero (measure_mono_null hsub (measure_iUnion_null_iff.mpr h_all))

/-- Strict centered-ball radial power-weight rearrangement on $\mathbb{R}^N$ ($N \ne 0$) when
$|B(0, R)| = |\Omega|$ and $|\Omega \setminus B(0, R)| > 0$. -/
theorem setIntegral_ball_norm_rpow_lt_of_sdiff_pos {N : ℕ} [NeZero N]
    {k α R : ℝ} (hk : 0 < k) (hα : 0 < α) (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (k * ‖x‖ ^ α) ^ 2) Ω volume)
    (hmeas : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) = volume.real Ω)
    (hpos : 0 < volume.real (Ω \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (k * ‖x‖ ^ α) ^ 2) <
      ∫ x in Ω, (k * ‖x‖ ^ α) ^ 2 := by
  rcases exists_nat_measure_norm_ge_ne_zero_of_sdiff_ball_pos hpos with ⟨n, hn_ne⟩
  let r_n : ℝ := R + 1 / ((n : ℝ) + 1)
  let A_n : Set (EuclideanSpace ℝ (Fin N)) := {x | x ∈ Ω ∧ r_n ≤ ‖x‖}
  have hr_lt : R < r_n := lt_add_of_pos_right R (by positivity)
  have hAn_meas : MeasurableSet A_n :=
    hΩ.inter (measurableSet_le measurable_const continuous_norm.measurable)
  have hAn_sub : A_n ⊆ Ω \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R :=
    fun x hx ↦ ⟨hx.1, mem_ball_zero_iff.not.mpr (not_lt.mpr (hr_lt.le.trans hx.2))⟩
  have hAn_pos : 0 < volume.real A_n := ENNReal.toReal_pos hn_ne
    (lt_of_le_of_lt (measure_mono (s := A_n) fun _ hx ↦ hx.1) (lt_top_iff_ne_top.mpr hfin)).ne
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ (k * ‖x‖ ^ α) ^ 2) :=
    (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)).pow 2
  have hint_B : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (k * ‖x‖ ^ α) ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  exact setIntegral_rearrangement_lt_of_subset (g := fun x ↦ k * ‖x‖ ^ α)
    hΩ Metric.isOpen_ball.measurableSet hAn_meas hfin measure_ball_lt_top.ne
    hint hint_B hmeas hAn_sub hAn_pos (sq_mul_rpow_lt_sq_mul_rpow hk hα hR.le hr_lt)
    (fun _ hx ↦ sq_mul_norm_rpow_le_of_mem_ball hk.le hα.le hx.1)
    (fun _ hx ↦ sq_mul_rpow_le_sq_mul_norm_rpow_of_notMem_ball hk.le hα.le hR.le hx.2)
    (fun _ hx ↦ sq_mul_rpow_le_sq_mul_rpow hk.le hα.le (hR.trans hr_lt).le hx.2)

/-- Strict centered-ball radial power-weight rearrangement for bounded measurable $\Omega \subseteq
\mathbb{R}^N$ ($N \ne 0$). -/
theorem setIntegral_ball_radial_rpow_lt_of_sdiff_pos {N : ℕ} [NeZero N]
    {k α R : ℝ} (hk : 0 < k) (hα : 0 < α) (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hmeas : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) = volume.real Ω)
    (hpos : 0 < volume.real (Ω \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (k * ‖x‖ ^ α) ^ 2) <
      ∫ x in Ω, (k * ‖x‖ ^ α) ^ 2 := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ (k * ‖x‖ ^ α) ^ 2) :=
    (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)).pow 2
  exact setIntegral_ball_norm_rpow_lt_of_sdiff_pos hk hα hR hΩ hbdd.measure_lt_top.ne
    ((hcont.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure)
    hmeas hpos

end MeasureTheory
end RadialRearrangement

section EqualVolumeBallRearrangement

open scoped Pointwise

namespace MeasureTheory

section ProperSpaceIntegrable

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- On a proper locally compact space, $g^2$ is integrable on every bounded set $\Omega$ for any
continuous weight $g$. -/
theorem _root_.Continuous.integrableOn_sq_of_isBounded [OpensMeasurableSpace E] [ProperSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {g : E → ℝ} (hg : Continuous g) {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) : IntegrableOn (fun x ↦ (g x) ^ 2) Ω μ :=
  ((hg.pow 2).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

/-- For a homogeneous weight $g$, $g^2$ is integrable on every bounded set $\Omega$. -/
theorem IsHomogeneousWeight.integrableOn_sq_of_isBounded [NormedSpace ℝ E] [OpensMeasurableSpace E]
    [ProperSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {α : ℝ} {g : E → ℝ}
    (hg : IsHomogeneousWeight α g) {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    IntegrableOn (fun x ↦ (g x) ^ 2) Ω μ := hg.continuous.integrableOn_sq_of_isBounded hΩ

/-- On a finite-dimensional normed space with additive Haar measure, $\mu.\mathrm{real}(B(0, R)) =
R^{\dim E} \mu.\mathrm{real}(B(0, 1))$ for $R > 0$. -/
theorem measureReal_ball_zero_of_pos [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] {R : ℝ} (hR : 0 < R) :
    μ.real (Metric.ball (0 : E) R) = R ^ Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) := by
  simp only [Measure.real, Measure.addHaar_ball_of_pos μ (0 : E) hR,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]

end ProperSpaceIntegrable

/-- The real Lebesgue volume of $B(x_0, r) \subseteq \mathbb{R}^N$ ($r > 0$) equals
$r^N \mathrm{vol}(B(0, 1))$. -/
theorem measureReal_ball_eq_pow_mul_unitBall {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ}
    (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) =
      r ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [Measure.addHaar_real_ball_center volume x₀ r, measureReal_ball_zero_of_pos hr,
    finrank_euclideanSpace_fin]

/-- Real volume of a positively rescaled set $t \cdot \Omega \subseteq \mathbb{R}^N$ ($t > 0$):
$|t \cdot \Omega| = t^N |\Omega|$. -/
theorem measureReal_smul_of_pos {N : ℕ} {t : ℝ} (ht : 0 < t) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    volume.real (t • Ω) = t ^ N * volume.real Ω := by
  simp only [Measure.real, Measure.addHaar_smul_of_nonneg volume ht.le Ω,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]

/-- Weighted $L^2$ volume constraint functional $\phi(\Omega) = \int_\Omega g(x)^2\,d\mu(x)$. -/
noncomputable def weightConstraint {F : Type*} [MeasurableSpace F] (μ : Measure F)
    (g : F → ℝ) (Ω : Set F) : ℝ := ∫ x in Ω, (g x) ^ 2 ∂μ

/-- Definitional function equality for `weightConstraint μ g`. -/
lemma weightConstraint_def {F : Type*} [MeasurableSpace F] (μ : Measure F) (g : F → ℝ) :
    weightConstraint μ g = fun Ω ↦ ∫ x in Ω, (g x) ^ 2 ∂μ := rfl

/-- Evaluation of `weightConstraint μ g Ω` as $\int_\Omega g(x)^2\,d\mu(x)$. -/
@[simp, grind =] lemma weightConstraint_apply {F : Type*} [MeasurableSpace F] (μ : Measure F)
    (g : F → ℝ) (Ω : Set F) : weightConstraint μ g Ω = ∫ x in Ω, (g x) ^ 2 ∂μ := rfl

/-- Radius $R_\Omega = (|\Omega| / |B(0, 1)|)^{1/N}$ of the centered ball $B(0, R_\Omega)$ having
the same Lebesgue measure as $\Omega \subseteq \mathbb{R}^N$. -/
noncomputable def equalVolumeBallRadius (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) : ℝ :=
  (volume.real Ω / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ^ (1 / (N : ℝ))

/-- Definitional function equality for `equalVolumeBallRadius N`. -/
lemma equalVolumeBallRadius_def (N : ℕ) :
    equalVolumeBallRadius N = fun Ω ↦
      (volume.real Ω / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ^
        (1 / (N : ℝ)) := rfl

/-- Evaluation of `equalVolumeBallRadius N Ω` as $(|\Omega| / |B(0, 1)|)^{1/N}$. -/
@[simp, grind =] lemma equalVolumeBallRadius_apply (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    equalVolumeBallRadius N Ω =
      (volume.real Ω / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ^
        (1 / (N : ℝ)) := rfl

/-- The equal-volume ball radius $R_\Omega$ is always nonnegative. -/
theorem equalVolumeBallRadius_nonneg (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    0 ≤ equalVolumeBallRadius N Ω :=
  Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _

/-- For $N \ne 0$, $R_\Omega^N = |\Omega| / |B(0, 1)|$. -/
theorem equalVolumeBallRadius_pow (N : ℕ) [NeZero N] (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    equalVolumeBallRadius N Ω ^ N =
      volume.real Ω / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [equalVolumeBallRadius_apply, ← Real.rpow_natCast _ N,
    ← Real.rpow_mul (div_nonneg measureReal_nonneg measureReal_nonneg),
    one_div_mul_cancel hN_ne, Real.rpow_one]

/-- For $N \ne 0$ and any nonempty open set $\Omega \subseteq \mathbb{R}^N$ of finite measure,
$R_\Omega > 0$. -/
theorem equalVolumeBallRadius_pos (N : ℕ) [NeZero N]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hfin : volume Ω ≠ ⊤) : 0 < equalVolumeBallRadius N Ω := by
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hfin
  have h1_pos := Metric.measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) zero_lt_one
  refine lt_of_le_of_ne (equalVolumeBallRadius_nonneg N Ω) fun h0 ↦ ?_
  have hpow := equalVolumeBallRadius_pow N Ω
  rw [← h0, zero_pow (NeZero.ne N)] at hpow
  exact (div_pos hvol_pos h1_pos).ne hpow

variable {N : ℕ}

/-- When $N \ne 0$ and $\Omega \subseteq \mathbb{R}^N$ is nonempty, open, and of finite measure,
$|B(0, R_\Omega)| = |\Omega|$. -/
theorem measureReal_ball_equalVolumeBallRadius [NeZero N]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hfin : volume Ω ≠ ⊤) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (equalVolumeBallRadius N Ω)) =
      volume.real Ω := by
  have h1_pos := Metric.measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) zero_lt_one
  rw [measureReal_ball_eq_pow_mul_unitBall 0 (equalVolumeBallRadius_pos N hopen hne hfin),
    equalVolumeBallRadius_pow N Ω, div_mul_cancel₀ _ h1_pos.ne']

/-- The equal-volume ball radius of a centered ball $B(0, R)$ ($R > 0$) is $R$. -/
theorem equalVolumeBallRadius_ball [NeZero N] {R : ℝ} (hR : 0 < R) :
    equalVolumeBallRadius N (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) = R := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1_pos := Metric.measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) zero_lt_one
  rw [equalVolumeBallRadius_apply, measureReal_ball_eq_pow_mul_unitBall 0 hR,
    mul_div_cancel_right₀ _ h1_pos.ne', ← Real.rpow_natCast R N, ← Real.rpow_mul hR.le,
    mul_one_div_cancel hN_ne, Real.rpow_one]

/-- Positive homothety scaling of `equalVolumeBallRadius`: for $t > 0$,
$R_{t\Omega} = t R_\Omega$. -/
theorem equalVolumeBallRadius_smul [NeZero N] {t : ℝ} (ht : 0 < t)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    equalVolumeBallRadius N (t • Ω) = t * equalVolumeBallRadius N Ω := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [equalVolumeBallRadius_apply, equalVolumeBallRadius_apply, measureReal_smul_of_pos ht Ω,
    mul_div_assoc, Real.mul_rpow (pow_nonneg ht.le N) (div_nonneg measureReal_nonneg
      measureReal_nonneg), ← Real.rpow_natCast t N, ← Real.rpow_mul ht.le,
    mul_one_div_cancel hN_ne, Real.rpow_one]

/-- Non-strict ball rearrangement bound for `radialWeight k α` when $|B(0, R)| = |\Omega|$. -/
theorem weightConstraint_radialWeight_ball_le_of_measureReal_eq
    {k α : ℝ} (hk : 0 < k) (hα : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (hint : IntegrableOn (fun x ↦ (radialWeight k α x) ^ 2) Ω volume) {R : ℝ} (hR : 0 < R)
    (hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) = volume.real Ω) :
    weightConstraint volume (radialWeight k α)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) ≤
      weightConstraint volume (radialWeight k α) Ω :=
  setIntegral_ball_norm_rpow_le_of_measureReal_le hk.le hα.le hR.le hΩ hfin measure_ball_lt_top.ne
    hint ((isHomogeneousWeight_radialWeight hk hα).integrableOn_sq_of_isBounded
      Metric.isBounded_ball)
    (measureReal_sdiff_le_of_measureReal_le hΩ Metric.isOpen_ball.measurableSet hfin
      measure_ball_lt_top.ne hvol.le)

/-- For any nonempty bounded open $\Omega \subseteq \mathbb{R}^N$ ($N \ne 0$) and $k, \alpha > 0$,
$\phi(B(0, R_\Omega)) \le \phi(\Omega)$ for `radialWeight k α`. -/
theorem weightConstraint_radialWeight_equalVolumeBallRadius_le [NeZero N]
    {k α : ℝ} (hk : 0 < k) (hα : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) :
    weightConstraint volume (radialWeight k α)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (equalVolumeBallRadius N Ω)) ≤
      weightConstraint volume (radialWeight k α) Ω :=
  weightConstraint_radialWeight_ball_le_of_measureReal_eq hk hα hopen.measurableSet
    hbdd.measure_lt_top.ne
    ((isHomogeneousWeight_radialWeight hk hα).integrableOn_sq_of_isBounded hbdd)
    (equalVolumeBallRadius_pos N hopen hne hbdd.measure_lt_top.ne)
    (measureReal_ball_equalVolumeBallRadius hopen hne hbdd.measure_lt_top.ne)

/-- Strict equal-volume ball rearrangement inequality for `radialWeight k α` when
$|\Omega \setminus B(0, R_\Omega)| > 0$. -/
theorem weightConstraint_radialWeight_equalVolumeBallRadius_lt_of_sdiff_pos [NeZero N]
    {k α : ℝ} (hk : 0 < k) (hα : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω)
    (hpos : 0 < volume.real
      (Ω \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (equalVolumeBallRadius N Ω))) :
    weightConstraint volume (radialWeight k α)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (equalVolumeBallRadius N Ω)) <
      weightConstraint volume (radialWeight k α) Ω :=
  setIntegral_ball_radial_rpow_lt_of_sdiff_pos hk hα
    (equalVolumeBallRadius_pos N hopen hne hbdd.measure_lt_top.ne) hopen.measurableSet hbdd
    (measureReal_ball_equalVolumeBallRadius hopen hne hbdd.measure_lt_top.ne) hpos

/-- For any nonempty bounded open $\Omega \subseteq \mathbb{R}^N$ ($N \ne 0$) and any radial
admissible weight $g$ of degree $\alpha > 0$, $\phi(B(0, R_\Omega)) \le \phi(\Omega)$. -/
theorem weightConstraint_equalVolumeBallRadius_le_of_isRadialFunction [NeZero N]
    {α : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : IsAdmissibleWeight α g) (hrad : IsRadialFunction g)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) :
    weightConstraint volume g
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (equalVolumeBallRadius N Ω)) ≤
      weightConstraint volume g Ω := by
  rcases exists_pos_eq_radialWeight_of_isRadialFunction N hα
    hg.isPositivelyHomogeneous hg.pos_of_ne_zero hrad with ⟨k, hk, rfl⟩
  exact weightConstraint_radialWeight_equalVolumeBallRadius_le hk hα hopen hne hbdd

/-- Strict equal-volume ball rearrangement inequality for any radial admissible weight $g$ of
degree $\alpha > 0$ when $|\Omega \setminus B(0, R_\Omega)| > 0$. -/
theorem weightConstraint_equalVolumeBallRadius_lt_of_isRadialFunction_of_sdiff_pos [NeZero N]
    {α : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : IsAdmissibleWeight α g) (hrad : IsRadialFunction g)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω)
    (hpos : 0 < volume.real
      (Ω \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (equalVolumeBallRadius N Ω))) :
    weightConstraint volume g
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (equalVolumeBallRadius N Ω)) <
      weightConstraint volume g Ω := by
  rcases exists_pos_eq_radialWeight_of_isRadialFunction N hα
    hg.isPositivelyHomogeneous hg.pos_of_ne_zero hrad with ⟨k, hk, rfl⟩
  exact weightConstraint_radialWeight_equalVolumeBallRadius_lt_of_sdiff_pos
    hk hα hopen hne hbdd hpos

end MeasureTheory
end EqualVolumeBallRearrangement
