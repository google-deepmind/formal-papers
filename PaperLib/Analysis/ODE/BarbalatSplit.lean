module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Barbalat Lemma for $L^1 + L^\infty$ Derivatives

This module establishes the generalized Barbalat vanishing criterion on half-lines $[a, \infty)$
for functions taking values in a real normed space (or Banach space), together with the
$L^1 + L^\infty$ derivative criterion for uniform continuity:

1. **Integrable and uniformly continuous implies vanishing at $+\infty$**: any function
   $u \colon \mathbb{R} \to E$ that is integrable and uniformly continuous on $[a, \infty)$
   satisfies $u(t) \to 0$ as $t \to +\infty$.
2. **Uniform continuity from an $L^1 + L^\infty$ derivative**: if $u \colon \mathbb{R} \to E$ is
   continuous on $[a, \infty)$ with right-hand derivative $\xi(t) + \nu(t)$ on $(a, \infty)$, where
   $\xi \in L^1([a, \infty))$ and $\nu \in L^\infty([a, \infty))$ (either via `MemLp` with
   exponent `⊤` or via an explicit uniform norm bound), then $u$ is uniformly continuous on
   $[a, \infty)$.
3. **Generalized Barbalat lemma for $L^1 + L^\infty$ derivatives**: combining the two criteria
   yields both uniform continuity on $[a, \infty)$ and $u(t) \to 0$ as $t \to +\infty$ for
   $u \in L^1([a, \infty))$ with $u' = \xi + \nu \in L^1 + L^\infty$, in right-derivative,
   within-half-line, and two-sided derivative forms.
4. **Concrete witnesses**: an active decaying exponential witness $u(t) = e^{-t}$ and a negative
   sharpness counterexample showing that $L^1([0, \infty))$ integrability alone (for a bounded
   shrinking-width spike function) does not imply $u(t) \to 0$.

## Main declarations

* `ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn`:
  $u \in L^1([a, \infty))$ and uniformly continuous on $[a, \infty)$ implies $u(t) \to 0$.
* `ODE.uniformContinuousOn_of_hasDerivWithinAt_add`:
  uniform continuity on $[a, \infty)$ from $u' = \xi + \nu$ with $\xi \in L^1$, $\nu \in L^\infty$.
* `ODE.uniformContinuousOn_of_hasDerivAt_add`:
  two-sided derivative form of uniform continuity from $u' = \xi + \nu$.
* `ODE.tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add`:
  generalized Barbalat lemma (right-derivative / half-line form) with $\nu \in L^\infty$.
* `ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add`:
  generalized Barbalat lemma (two-sided derivative form) on $[0, \infty)$ with $\nu \in L^\infty$.
* `ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound`:
  convenient pointwise-bounded variant with `∀ t ≥ 0, ‖ν t‖ ≤ M`.
* `ODE.barbalatSplit_exp_witness`, `ODE.barbalatSplit_not_tendsto_zero_without_uc`:
  active exponential witness and shrinking-spike sharpness counterexample.

## References

* Ahmadjan Muhammadhaji, Zhidong Teng, Mehbuba Rehim, *Global attractivity of almost periodic
  solutions for competitive Lotka-Volterra diffusion system*, arXiv:1303.4807 (2013) (source
  licensed under CC BY 3.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ODE

section IntegrableUniformContinuous

/-- **Generalized Barbalat lemma** ($L^1$ + uniform continuity form): if `u : ℝ → E` is integrable
and uniformly continuous on `[a, ∞)`, then `u t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_integrableOn_of_uniformContinuousOn {E : Type*}
    [NormedAddCommGroup E] {u : ℝ → E} {a : ℝ}
    (hu_int : IntegrableOn u (Ici a) volume)
    (hu_uc : UniformContinuousOn u (Ici a)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (ε / 2) (half_pos hε)
  have htail : Tendsto (fun n : ℕ ↦ ∫ x in Ici (max a (n : ℝ)), ‖u x‖) atTop (𝓝 0) := by
    have hL : Tendsto (fun n : ℕ ↦ ∫ x in Ici (max a (n : ℝ)), ‖u x‖) atTop
        (𝓝 (∫ x in ⋂ n : ℕ, Ici (max a (n : ℝ)), ‖u x‖)) := by
      refine tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ici) ?_ ?_
      · intro m n hmn
        exact Ici_subset_Ici.mpr (max_le_max_left a (Nat.cast_le.mpr hmn))
      · exact ⟨0, (hu_int.mono_set (Ici_subset_Ici.mpr (le_max_left a _))).norm⟩
    have hinter : (⋂ n : ℕ, Ici (max a (n : ℝ))) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt x
      have hx' : max a (n : ℝ) ≤ x := mem_iInter.mp hx n
      linarith [le_max_right a (n : ℝ)]
    simpa [hinter] using hL
  obtain ⟨N, hN⟩ :=
    (tendsto_order.1 htail).2 (ε * δ / 4) (by positivity) |>.exists
  refine ⟨max a (N : ℝ), fun t ht ↦ ?_⟩
  by_contra hnot
  have hge : ε ≤ ‖u t‖ := not_lt.mp (by simpa [dist_zero_right] using hnot)
  have hta : a ≤ t := (le_max_left a (N : ℝ)).trans ht
  have hsub : Icc t (t + δ / 2) ⊆ Ici (max a (N : ℝ)) :=
    fun s hs ↦ ht.trans hs.1
  have hsub_a : Icc t (t + δ / 2) ⊆ Ici a :=
    hsub.trans (Ici_subset_Ici.mpr (le_max_left a (N : ℝ)))
  have hlb : ∀ s ∈ Icc t (t + δ / 2), ε / 2 ≤ ‖u s‖ := fun s hs ↦ by
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have hclose : ‖u s - u t‖ < ε / 2 := by
      simpa [dist_eq_norm] using huc s (hsub_a hs) t hta hdist
    have htri : ‖u t‖ ≤ ‖u s‖ + ‖u s - u t‖ := by
      calc ‖u t‖ = ‖u s - (u s - u t)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖u s‖ + ‖u s - u t‖ := norm_sub_le _ _
    linarith
  have hle_int : ε * δ / 4 ≤ ∫ s in Icc t (t + δ / 2), ‖u s‖ := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ ε / 2) (Icc t (t + δ / 2)) volume :=
      integrableOn_const (by simp)
    have hmono : ∫ _ in Icc t (t + δ / 2), (ε / 2) ≤ ∫ s in Icc t (t + δ / 2), ‖u s‖ :=
      setIntegral_mono_on hconst_int (hu_int.mono_set hsub_a).norm measurableSet_Icc hlb
    have hval : ∫ _ in Icc t (t + δ / 2), (ε / 2) = ε * δ / 4 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]
      ring
    linarith
  have hint_le : ∫ s in Icc t (t + δ / 2), ‖u s‖ ≤ ∫ s in Ici (max a (N : ℝ)), ‖u s‖ :=
    setIntegral_mono_set (hu_int.mono_set (Ici_subset_Ici.mpr (le_max_left a _))).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset
  linarith

end IntegrableUniformContinuous

section DerivSplit

private lemma intervalIntegrable_of_memLp_top_Ici {E : Type*} [NormedAddCommGroup E]
    {ν : ℝ → E} {a b c : ℝ} (hν : MemLp ν ∞ (volume.restrict (Ici a)))
    (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable ν volume b c := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbc]
  have hsub : Icc b c ⊆ Ici a := fun x hx ↦ hab.trans hx.1
  have hν_cc : MemLp ν ∞ (volume.restrict (Icc b c)) :=
    hν.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict (Icc b c)) := ⟨by simp⟩
  exact hν_cc.integrable le_top

private lemma exists_pos_forall_Icc_integral_norm_lt {E : Type*} [NormedAddCommGroup E]
    {ξ : ℝ → E} {a : ℝ} (hξ : IntegrableOn ξ (Ici a) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ b c, a ≤ b → b ≤ c → c - b < δ → ∫ t in Icc b c, ‖ξ t‖ < ε := by
  have hfin : ∫⁻ x, ‖ξ x‖ₑ ∂(volume.restrict (Ici a)) ≠ ∞ := hξ.2.ne
  obtain ⟨η, hη_pos, hη⟩ :=
    exists_pos_setLIntegral_lt_of_measure_lt hfin (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < η := by
    rcases eq_or_ne η ∞ with rfl | hη_top
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · refine ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη_pos.ne' hη_top), ?_⟩
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hη_top, ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hη_pos.ne' hη_top
  refine ⟨δ, hδ_pos, fun b c hab hbc hcb ↦ ?_⟩
  have hsub : Icc b c ⊆ Ici a := fun x hx ↦ hab.trans hx.1
  have hmeas : (volume.restrict (Ici a)) (Icc b c) < η := by
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub, Real.volume_Icc]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hcb |>.trans hδ_lt
  have hlint : ∫⁻ x in Icc b c, ‖ξ x‖ₑ ∂(volume.restrict (Ici a)) < ENNReal.ofReal ε :=
    hη (Icc b c) hmeas
  rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub] at hlint
  have hint_cc : IntegrableOn (fun t ↦ ‖ξ t‖) (Icc b c) volume :=
    (hξ.mono_set hsub).norm
  have heq : ENNReal.ofReal (∫ t in Icc b c, ‖ξ t‖) = ∫⁻ t in Icc b c, ‖ξ t‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_cc (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    refine lintegral_congr fun t ↦ ?_
    exact ofReal_norm (ξ t)
  rw [← heq] at hlint
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlint

private lemma norm_setIntegral_Icc_le_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ℝ → E} {a b c : ℝ}
    (hν : MemLp ν ∞ (volume.restrict (Ici a))) (hab : a ≤ b) (hbc : b ≤ c) :
    ‖∫ t in Icc b c, ν t‖ ≤ (eLpNormEssSup ν (volume.restrict (Ici a))).toReal * (c - b) := by
  have hsub : Icc b c ⊆ Ici a := fun x hx ↦ hab.trans hx.1
  have hlt_top : eLpNormEssSup ν (volume.restrict (Ici a)) < ∞ := by
    simpa [eLpNorm_exponent_top hν.aestronglyMeasurable] using hν.eLpNorm_lt_top
  have hae : ∀ᵐ t ∂(volume.restrict (Icc b c)),
      ‖ν t‖ ≤ (eLpNormEssSup ν (volume.restrict (Ici a))).toReal := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Ici a)),
        ‖ν t‖ₑ ≤ eLpNormEssSup ν (volume.restrict (Ici a)) :=
      ae_le_eLpNormEssSup
    have h2 : ∀ᵐ t ∂(volume.restrict (Icc b c)),
        ‖ν t‖ₑ ≤ eLpNormEssSup ν (volume.restrict (Ici a)) :=
      ae_mono (Measure.restrict_mono hsub le_rfl) h1
    filter_upwards [h2] with t ht
    rw [← ENNReal.toReal_ofReal (norm_nonneg (ν t)), ofReal_norm]
    exact ENNReal.toReal_mono hlt_top.ne ht
  have hbound := norm_setIntegral_le_of_norm_le_const_ae (f := ν) (s := Icc b c) (μ := volume)
    (by simp) hae
  simpa [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hbc)] using hbound

/-- **Uniform continuity from an $L^1 + L^\infty$ derivative** (right-derivative form): if
`u : ℝ → E` into a real Banach space is continuous on `[a, ∞)` and has right-hand derivative
`ξ t + ν t` for all `t > a`, where `ξ` is integrable on `[a, ∞)` and `ν ∈ L^\infty([a, ∞))`, then
`u` is uniformly continuous on `[a, ∞)`. -/
theorem uniformContinuousOn_of_hasDerivWithinAt_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u ξ ν : ℝ → E} {a : ℝ}
    (hu_cont : ContinuousOn u (Ici a))
    (hderiv : ∀ t > a, HasDerivWithinAt u (ξ t + ν t) (Ioi t) t)
    (hξ : IntegrableOn ξ (Ici a) volume)
    (hν : MemLp ν ∞ (volume.restrict (Ici a))) :
    UniformContinuousOn u (Ici a) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_forall_Icc_integral_norm_lt hξ (half_pos hε)
  let M : ℝ := (eLpNormEssSup ν (volume.restrict (Ici a))).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  let δ₂ : ℝ := ε / (2 * (M + 1))
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx y hy hxy ↦ ?_⟩
  have hordered : ∀ b c, a ≤ b → b ≤ c → c - b < min δ₁ δ₂ → ‖u c - u b‖ < ε := by
    intro b c hab hbc hcb
    have hsub : Icc b c ⊆ Ici a := fun t ht ↦ hab.trans ht.1
    have hξ_int : IntervalIntegrable ξ volume b c :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr (hξ.mono_set hsub)
    have hν_int : IntervalIntegrable ν volume b c :=
      intervalIntegrable_of_memLp_top_Ici hν hab hbc
    have hftc : ∫ t in b..c, (ξ t + ν t) = u c - u b :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hbc (hu_cont.mono hsub)
        (fun t ht ↦ hderiv t (hab.trans_lt ht.1)) (hξ_int.add hν_int)
    have hsplit : u c - u b = (∫ t in Icc b c, ξ t) + ∫ t in Icc b c, ν t := by
      rw [← hftc, intervalIntegral.integral_add hξ_int hν_int,
        intervalIntegral.integral_of_le hbc, intervalIntegral.integral_of_le hbc,
        integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    have hξ_bd : ‖∫ t in Icc b c, ξ t‖ < ε / 2 :=
      (norm_integral_le_integral_norm _).trans_lt (hδ₁ b c hab hbc (hcb.trans_le (min_le_left _ _)))
    have hν_bd : ‖∫ t in Icc b c, ν t‖ < ε / 2 := by
      have h1 := norm_setIntegral_Icc_le_of_memLp_top hν hab hbc
      have hcb₂ : c - b < ε / (2 * (M + 1)) := hcb.trans_le (min_le_right _ _)
      have h2 : M * (c - b) ≤ (M + 1) * (c - b) := by
        nlinarith [sub_nonneg.mpr hbc]
      have h3 : (M + 1) * (c - b) < ε / 2 := by
        have hpos : (0 : ℝ) < M + 1 := by linarith
        have hmul := mul_lt_mul_of_pos_left hcb₂ hpos
        have hEq : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp
        linarith
      linarith
    calc ‖u c - u b‖ = ‖(∫ t in Icc b c, ξ t) + ∫ t in Icc b c, ν t‖ := by rw [hsplit]
      _ ≤ ‖∫ t in Icc b c, ξ t‖ + ‖∫ t in Icc b c, ν t‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hξ_bd hν_bd
      _ = ε := add_halves ε
  rcases le_total x y with hle | hle
  · rw [dist_comm, dist_eq_norm]
    refine hordered x y hx hle ?_
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
  · rw [dist_eq_norm]
    refine hordered y x hy hle ?_
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy

/-- **Uniform continuity from an $L^1 + L^\infty$ derivative** (two-sided derivative form on
`[a, ∞)`): if `u : ℝ → E` into a real Banach space satisfies `HasDerivAt u (ξ t + ν t) t` for all
`t ≥ a`, with `ξ ∈ L¹([a, ∞))` and `ν ∈ L^\infty([a, ∞))`, then `u` is uniformly continuous on
`[a, ∞)`. -/
theorem uniformContinuousOn_of_hasDerivAt_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u ξ ν : ℝ → E} {a : ℝ}
    (hderiv : ∀ t ≥ a, HasDerivAt u (ξ t + ν t) t)
    (hξ : IntegrableOn ξ (Ici a) volume)
    (hν : MemLp ν ∞ (volume.restrict (Ici a))) :
    UniformContinuousOn u (Ici a) :=
  uniformContinuousOn_of_hasDerivWithinAt_add
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t ht.le).hasDerivWithinAt) hξ hν

/-- **Generalized Barbalat lemma for $L^1 + L^\infty$ derivatives** (right-derivative form on
`[a, ∞)`): if `u : ℝ → E` into a real Banach space is integrable and continuous on `[a, ∞)` with
right-hand derivative `ξ t + ν t` on `(a, ∞)`, where `ξ ∈ L¹([a, ∞))` and `ν ∈ L^\infty([a, ∞))`,
then `u` is uniformly continuous on `[a, ∞)` and `u t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u ξ ν : ℝ → E} {a : ℝ}
    (hu_int : IntegrableOn u (Ici a) volume)
    (hu_cont : ContinuousOn u (Ici a))
    (hderiv : ∀ t > a, HasDerivWithinAt u (ξ t + ν t) (Ioi t) t)
    (hξ : IntegrableOn ξ (Ici a) volume)
    (hν : MemLp ν ∞ (volume.restrict (Ici a))) :
    UniformContinuousOn u (Ici a) ∧ Tendsto u atTop (𝓝 0) := by
  have huc : UniformContinuousOn u (Ici a) :=
    uniformContinuousOn_of_hasDerivWithinAt_add hu_cont hderiv hξ hν
  exact ⟨huc, tendsto_zero_of_integrableOn_of_uniformContinuousOn hu_int huc⟩

/-- **Generalized Barbalat lemma for $L^1 + L^\infty$ derivatives** (two-sided derivative form on
`[0, ∞)`): if `u ∈ L¹([0, ∞))` has derivative `ξ t + ν t` for all `t ≥ 0` with `ξ ∈ L¹([0, ∞))`
and `ν ∈ L^\infty([0, ∞))`, then `u` is uniformly continuous on `[0, ∞)` and `u t → 0` as
`t → +∞`. -/
theorem tendsto_zero_of_integrableOn_of_hasDerivAt_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u ξ ν : ℝ → E}
    (hu_int : IntegrableOn u (Ici (0 : ℝ)) volume)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt u (ξ t + ν t) t)
    (hξ : IntegrableOn ξ (Ici (0 : ℝ)) volume)
    (hν : MemLp ν ∞ (volume.restrict (Ici (0 : ℝ)))) :
    UniformContinuousOn u (Ici (0 : ℝ)) ∧ Tendsto u atTop (𝓝 0) :=
  tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add hu_int
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t ht.le).hasDerivWithinAt) hξ hν

/-- **Generalized Barbalat lemma for $L^1 + L^\infty$ derivatives** (pointwise-bounded form on
`[0, ∞)`): if `u ∈ L¹([0, ∞))` has derivative `ξ t + ν t` for all `t ≥ 0` with `ξ ∈ L¹([0, ∞))`,
`ν` a.e. strongly measurable on `[0, ∞)`, and `‖ν t‖ ≤ M` for all `t ≥ 0`, then `u` is uniformly
continuous on `[0, ∞)` and `u t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u ξ ν : ℝ → E} {M : ℝ}
    (hu_int : IntegrableOn u (Ici (0 : ℝ)) volume)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt u (ξ t + ν t) t)
    (hξ : IntegrableOn ξ (Ici (0 : ℝ)) volume)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ici (0 : ℝ))))
    (hν_bd : ∀ t ≥ (0 : ℝ), ‖ν t‖ ≤ M) :
    UniformContinuousOn u (Ici (0 : ℝ)) ∧ Tendsto u atTop (𝓝 0) :=
  tendsto_zero_of_integrableOn_of_hasDerivAt_add hu_int hderiv hξ
    (memLp_top_of_bound hν_meas M
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hν_bd)))

end DerivSplit

section Witnesses

/-- **Active exponential witness**: `u(t) = exp (-t)` satisfies the hypotheses of
`ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add` on `[0, ∞)` with `ξ(t) = -exp (-t)` and
`ν(t) = 0`, yielding `UniformContinuousOn u (Ici 0)` and `u(t) → 0` as `t → +∞`. -/
theorem barbalatSplit_exp_witness :
    UniformContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Ici (0 : ℝ)) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ)
  have hderiv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t) + (0 : ℝ)) t := fun t _ ↦ by
    have h1 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def, add_zero] using h1
  exact tendsto_zero_of_integrableOn_of_hasDerivAt_add hexp_int hderiv hexp_int.neg
    (memLp_top_const (0 : ℝ))

/-- **Sharpness counterexample (integrability alone does not imply vanishing at `+∞`)**: the
shrinking-width unit-height spike function `u = ∑_{n ≥ 1} 1_{[n, n + 2^{-n}]}` is integrable on
`[0, ∞)` (with total integral `≤ 1`) yet attains `u(n) = 1` for every `n ≥ 1`, so `u(t)` does not
tend to `0` as `t → +∞`. -/
theorem barbalatSplit_not_tendsto_zero_without_uc :
    ∃ u : ℝ → ℝ, IntegrableOn u (Ici (0 : ℝ)) volume ∧ ¬ Tendsto u atTop (𝓝 0) := by
  let S : Set ℝ := ⋃ n : ℕ, Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + (1 / 2 : ℝ) ^ (n + 1))
  let u : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hvol_le : volume S ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
    refine (measure_iUnion_le _).trans ?_
    refine tsum_le_tsum fun n ↦ ?_
    rw [Real.volume_Icc, add_sub_cancel_left]
  have htsum_lt : (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) < ∞ := by
    have hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_two).comp_injective Nat.succ_injective
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have hvol_lt : volume S < ∞ := hvol_le.trans_lt htsum_lt
  have hu_int : IntegrableOn u (Ici (0 : ℝ)) volume := by
    have hu_full : Integrable u volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hvol_lt.ne)).integrable_indicator hS_meas
    exact hu_full.integrableOn
  refine ⟨u, hu_int, fun hlim ↦ ?_⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max T 0)
  have hmem : ((N : ℝ) + 1) ∈ S :=
    mem_iUnion.mpr ⟨N, left_mem_Icc.mpr (by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)])⟩
  have hu_val : u ((N : ℝ) + 1) = 1 := indicator_of_mem hmem _
  have hgeT : T ≤ (N : ℝ) + 1 := by linarith [le_max_left T 0]
  have hlt := hT ((N : ℝ) + 1) hgeT
  rw [hu_val, Real.dist_eq, sub_zero, abs_of_pos zero_lt_one] at hlt
  norm_num at hlt

end Witnesses

end ODE
