module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Uniform Continuity and Vanishing at Infinity of Convolutions

This module establishes the classical `L^p * L^q → C_0` and `L^1 * C_0 → C_0` mapping properties
for Bochner convolution `MeasureTheory.convolution` on commutative normed groups (Folland, *Real
Analysis*, Proposition 8.6 and Theorem 8.8).

## Main declarations

* `MeasureTheory.uniformContinuous_convolution_of_memLp`: for Hölder conjugates `p, q ∈ [1, ∞]`,
  the convolution `f ⋆[L, μ] g` of `f ∈ L^p(μ)` and `g ∈ L^q(μ)` is bounded and uniformly
  continuous.
* `MeasureTheory.tendsto_cocompact_convolution_of_memLp`: when both `p < ∞` and `q < ∞` (i.e.
  `1 < p, q < ∞`) on a proper normed additive commutative group, `f ⋆[L, μ] g` vanishes at
  infinity along `cocompact`.
* `MeasureTheory.convolutionZeroAtInfty`: bundles `f ⋆[L, μ] g` as a
  `ZeroAtInftyContinuousMap` (`C₀(G, F)`).
* `MeasureTheory.tendsto_cocompact_convolution_of_integrable_tendsto_cocompact`: for `f ∈ L^1(μ)`
  and essentially bounded `g` vanishing at infinity along `cocompact`, `f ⋆[L, μ] g` also
  vanishes at infinity.

## References

* Richard A. Zalik, *On the Hartree-Fock Eigenvalue Problem*, arXiv:2408.07708 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Topology
open scoped Convolution ENNReal ZeroAtInfty

namespace MeasureTheory

section UniformContinuity

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

omit [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] in
private lemma norm_convolution_le_of_memLp {p q : ℝ≥0∞} [p.HolderConjugate q]
    (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'}
    (hf : MemLp f p μ) (hg : MemLp g q μ) (x : G) :
    ‖(f ⋆[L, μ] g) x‖ ≤ (‖L‖ₑ * eLpNorm f p μ * eLpNorm g q μ).toReal := by
  have hlt : ‖L‖ₑ * eLpNorm f p μ * eLpNorm g q μ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hf.eLpNorm_lt_top) hg.eLpNorm_lt_top
  have h1 := eNorm_convolution_le (p := p) (q := q) L hf.aestronglyMeasurable
    hg.aestronglyMeasurable x
  rw [← ENNReal.ofReal_toReal hlt.ne, ← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1

private lemma uniformContinuous_convolution_of_memLp_left_ne_top {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] (hp_top : p ≠ ∞)
    (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    UniformContinuous (f ⋆[L, μ] g) := by
  have hconv := ConvolutionExists.of_memLp_memLp L hf hg
  have htend := hf.tendsto_eLpNorm_comp_add_sub hp_top
  refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
  set M : ℝ := ‖L‖ * (eLpNorm g q μ).toReal + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhds_nhds.mp
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend) (ε / M) (div_pos hε hM)
  refine ⟨δ, hδ, fun {y x} hyx ↦ ?_⟩
  set h : G := y - x
  have hh : dist h 0 < δ := by simpa [h, dist_eq_norm, dist_zero_right] using hyx
  have hdiff : (f ⋆[L, μ] g) y - (f ⋆[L, μ] g) x =
      ((fun s ↦ f (s + h) - f s) ⋆[L, μ] g) x := by
    have hy : y = x + h := by simp [h]
    rw [hy, convolution_def, convolution_def]
    have hshift : (∫ t, L (f t) (g (x + h - t)) ∂μ) =
        ∫ s, L (f (s + h)) (g (x - s)) ∂μ := by
      rw [← integral_add_right_eq_self (fun t ↦ L (f t) (g (x + h - t))) h]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      dsimp only
      have heq : x + h - (s + h) = x - s := by abel
      rw [heq]
    have hex1 : Integrable (fun s ↦ L (f (s + h)) (g (x - s))) μ := by
      have hf' : MemLp (fun s ↦ f (s + h)) p μ :=
        hf.comp_measurePreserving (measurePreserving_add_right μ h)
      exact ConvolutionExists.of_memLp_memLp L hf' hg x
    rw [hshift, ← integral_sub hex1 (hconv x)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp
  have hf_sub : MemLp (fun s ↦ f (s + h) - f s) p μ :=
    (hf.comp_measurePreserving (measurePreserving_add_right μ h)).sub hf
  have hbd := norm_convolution_le_of_memLp L hf_sub hg x
  rw [dist_eq_norm, hdiff]
  have hle_toReal : (‖L‖ₑ * eLpNorm (fun s ↦ f (s + h) - f s) p μ * eLpNorm g q μ).toReal ≤
      ‖L‖ * (eLpNorm (fun s ↦ f (s + h) - f s) p μ).toReal * (eLpNorm g q μ).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm]
  have hlim_sub : (eLpNorm (fun s ↦ f (s + h) - f s) p μ).toReal < ε / M := by
    have h1 := hδ_lim hh
    simpa [Real.dist_eq, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      using h1
  have hM_mul : ‖L‖ * (eLpNorm g q μ).toReal < M := by dsimp [M]; linarith
  calc ‖((fun s ↦ f (s + h) - f s) ⋆[L, μ] g) x‖
      ≤ (‖L‖ₑ * eLpNorm (fun s ↦ f (s + h) - f s) p μ * eLpNorm g q μ).toReal := hbd
    _ ≤ ‖L‖ * (eLpNorm (fun s ↦ f (s + h) - f s) p μ).toReal * (eLpNorm g q μ).toReal :=
        hle_toReal
    _ = (‖L‖ * (eLpNorm g q μ).toReal) * (eLpNorm (fun s ↦ f (s + h) - f s) p μ).toReal := by
        ring
    _ ≤ M * (eLpNorm (fun s ↦ f (s + h) - f s) p μ).toReal :=
        mul_le_mul_of_nonneg_right hM_mul.le ENNReal.toReal_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlim_sub hM
    _ = ε := mul_div_cancel₀ _ hM.ne'

/-- **Uniform continuity of `L^p * L^q` convolution** (Folland, Proposition 8.6 / Theorem 8.8):
for Hölder conjugate exponents `p, q ∈ [1, ∞]`, the convolution `f ⋆[L, μ] g` of `f ∈ L^p(μ)`
and `g ∈ L^q(μ)` is uniformly continuous on `G`. -/
theorem uniformContinuous_convolution_of_memLp {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    UniformContinuous (f ⋆[L, μ] g) := by
  rcases ne_or_eq p ∞ with hp | rfl
  · exact uniformContinuous_convolution_of_memLp_left_ne_top hp L hf hg
  · have hq : q = 1 := by simpa using hpq.inv_add_inv_eq_one
    have hq_top : q ≠ ∞ := by rw [hq]; exact ENNReal.one_ne_top
    rw [← convolution_flip]
    exact uniformContinuous_convolution_of_memLp_left_ne_top hq_top L.flip hg hf

omit [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] in
/-- Pointwise bound on `f ⋆[L, μ] g` for `f ∈ L^p(μ)` and `g ∈ L^q(μ)` with conjugate exponents. -/
theorem norm_convolution_le_mul_eLpNorm {p q : ℝ≥0∞} [p.HolderConjugate q]
    (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'}
    (hf : MemLp f p μ) (hg : MemLp g q μ) (x : G) :
    ‖(f ⋆[L, μ] g) x‖ ≤ ‖L‖ * (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  refine (norm_convolution_le_of_memLp L hf hg x).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm]

end UniformContinuity

section VanishingAtInfty

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup G] [ProperSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

omit [ProperSpace G] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
private lemma tendsto_eLpNorm_sub_indicator_closedBall {V : Type*} [NormedAddCommGroup V]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {u : G → V} (hu : MemLp u p μ) :
    Tendsto (fun R : ℝ ↦ (eLpNorm (u - (closedBall (0 : G) R).indicator u) p μ).toReal)
      atTop (𝓝 0) := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hint : Integrable (fun x : G ↦ ‖u x‖ ^ p.toReal) μ := hu.integrable_norm_rpow hp0 hp_top
  let F_R : ℝ → G → ℝ := fun R x ↦ if x ∈ closedBall (0 : G) R then 0 else ‖u x‖ ^ p.toReal
  have hmeas : ∀ᶠ R in atTop, AEStronglyMeasurable (F_R R) μ := .of_forall fun R ↦ by
    have hms : MeasurableSet (closedBall (0 : G) R) := measurableSet_closedBall
    exact aestronglyMeasurable_const.piecewise hms.nullMeasurableSet
      hint.aestronglyMeasurable.restrict
  have hbd : ∀ᶠ R in atTop, ∀ᵐ x ∂μ, ‖F_R R x‖ ≤ ‖u x‖ ^ p.toReal := .of_forall fun R ↦
    .of_forall fun x ↦ by
      dsimp only [F_R]
      split_ifs
      · rw [norm_zero]
        exact Real.rpow_nonneg (norm_nonneg _) _
      · exact (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).le
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun R : ℝ ↦ F_R R x) atTop (𝓝 0) := .of_forall fun x ↦ by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop ‖x‖).mono fun R hR ↦ ?_)
    have hx : x ∈ closedBall (0 : G) R := by simpa [mem_closedBall, dist_zero_right] using hR
    dsimp only [F_R]
    simp_all
  have htend_int := tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖u x‖ ^ p.toReal) hmeas hbd hint hlim
  have hpow := ((continuous_id (X := ℝ)).rpow_const (p := 1 / p.toReal)
    (fun _ ↦ Or.inr (by positivity))).continuousAt.tendsto.comp htend_int
  have hrpow0 : (0 : ℝ) ^ (1 / p.toReal) = 0 := Real.zero_rpow (by positivity)
  simp only [integral_zero, Function.comp_def, id_eq, hrpow0] at hpow
  refine hpow.congr' (.of_forall fun R ↦ ?_)
  have hms : NullMeasurableSet (closedBall (0 : G) R) μ :=
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : G) R)).nullMeasurableSet
  have hu_diff : MemLp (u - (closedBall (0 : G) R).indicator u) p μ :=
    hu.sub (hu.indicator hms)
  have heq : (fun x : G ↦ ‖(u - (closedBall (0 : G) R).indicator u) x‖ ^ p.toReal) = F_R R := by
    ext x
    dsimp only [Pi.sub_apply, F_R]
    by_cases hx : x ∈ closedBall (0 : G) R
    · simp [hx, Real.zero_rpow hpr.ne']
    · simp [hx]
  have hnorm_eq := hu_diff.eLpNorm_eq_integral_rpow_norm hp0 hp_top
  dsimp only
  rw [hnorm_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) _) _), heq, one_div]

/-- **Vanishing at infinity of `L^p * L^q` convolution** (Folland, Theorem 8.8): for
`1 < p, q < ∞` (`p.HolderConjugate q`, `p ≠ ∞`, `q ≠ ∞`), `f ∈ L^p(μ)`, and `g ∈ L^q(μ)`,
`(f ⋆[L, μ] g) x → 0` along `cocompact G`. -/
theorem tendsto_cocompact_convolution_of_memLp {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (L : E →L[𝕜] E' →L[𝕜] F)
    {f : G → E} {g : G → E'} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Tendsto (f ⋆[L, μ] g) (cocompact G) (𝓝 0) := by
  classical
  have hp1 : 1 ≤ p := hpq.one_le
  have hq1 : 1 ≤ q := hpq.symm.one_le
  rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  set M_f : ℝ := (‖L‖ + 1) * ((eLpNorm g q μ).toReal + 1)
  set M_g : ℝ := (‖L‖ + 1) * ((eLpNorm f p μ).toReal + 1)
  have hMf : 0 < M_f := by positivity
  have hMg : 0 < M_g := by positivity
  have hlim_f := tendsto_eLpNorm_sub_indicator_closedBall hp1 hp_top hf
  have hlim_g := tendsto_eLpNorm_sub_indicator_closedBall hq1 hq_top hg
  obtain ⟨R1, hR1⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 hlim_f (ε / (2 * M_f)) (by positivity))
  obtain ⟨R2, hR2⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 hlim_g (ε / (2 * M_g)) (by positivity))
  set R : ℝ := max (max R1 R2) 0
  have hR_f : (eLpNorm (f - (closedBall (0 : G) R).indicator f) p μ).toReal < ε / (2 * M_f) := by
    have h1 := hR1 R (le_trans (le_max_left _ _) (le_max_left _ _))
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using h1
  have hR_g : (eLpNorm (g - (closedBall (0 : G) R).indicator g) q μ).toReal < ε / (2 * M_g) := by
    have h1 := hR2 R (le_trans (le_max_right _ _) (le_max_left _ _))
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using h1
  let f_R : G → E := (closedBall (0 : G) R).indicator f
  let g_R : G → E' := (closedBall (0 : G) R).indicator g
  have hms : NullMeasurableSet (closedBall (0 : G) R) μ :=
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : G) R)).nullMeasurableSet
  have hf_R : MemLp f_R p μ := hf.indicator hms
  have hg_R : MemLp g_R q μ := hg.indicator hms
  have hf_R_norm : (eLpNorm f_R p μ).toReal ≤ (eLpNorm f p μ).toReal :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_indicator_le f hms)
  have hg_R_norm : (eLpNorm g_R q μ).toReal ≤ (eLpNorm g q μ).toReal :=
    ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_indicator_le g hms)
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : G)).eventually_iff]
  refine ⟨2 * R, trivial, fun x hx ↦ ?_⟩
  have hx_gt : 2 * R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
  have hzero : (f_R ⋆[L, μ] g_R) x = 0 := by
    rw [convolution_def]
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ closedBall (0 : G) R
    · have hxt : x - t ∉ closedBall (0 : G) R := by
        intro hmem
        rw [mem_closedBall, dist_zero_right] at ht hmem
        have htri : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by simpa [sub_add_cancel] using norm_add_le (x - t) t
        linarith
      simp [g_R, hxt]
    · simp [f_R, ht]
  have hsplit : (f ⋆[L, μ] g) x =
      ((f - f_R) ⋆[L, μ] g) x + (f_R ⋆[L, μ] (g - g_R)) x := by
    have h1 := ConvolutionExists.add_distrib
      (ConvolutionExists.of_memLp_memLp L (hf.sub hf_R) hg)
      (ConvolutionExists.of_memLp_memLp L hf_R hg)
    have h2 := ConvolutionExists.distrib_add
      (ConvolutionExists.of_memLp_memLp L hf_R hg_R)
      (ConvolutionExists.of_memLp_memLp L hf_R (hg.sub hg_R))
    have hsum1 : (f - f_R) + f_R = f := sub_add_cancel f f_R
    have hsum2 : g_R + (g - g_R) = g := add_sub_cancel g_R g
    have hpt1 := congrFun h1 x
    have hpt2 := congrFun h2 x
    rw [hsum1] at hpt1
    rw [hsum2] at hpt2
    rw [hpt1, Pi.add_apply, hpt2, Pi.add_apply, hzero, zero_add]
  have hbd1 := norm_convolution_le_mul_eLpNorm L (hf.sub hf_R) hg x
  have hbd2 := norm_convolution_le_mul_eLpNorm L hf_R (hg.sub hg_R) x
  have hterm1 : ‖((f - f_R) ⋆[L, μ] g) x‖ < ε / 2 := by
    have hgnn : 0 ≤ (eLpNorm g q μ).toReal := ENNReal.toReal_nonneg
    calc ‖((f - f_R) ⋆[L, μ] g) x‖
        ≤ ‖L‖ * (eLpNorm (f - f_R) p μ).toReal * (eLpNorm g q μ).toReal := hbd1
      _ = (‖L‖ * (eLpNorm g q μ).toReal) * (eLpNorm (f - f_R) p μ).toReal := by ring
      _ ≤ M_f * (eLpNorm (f - f_R) p μ).toReal :=
          mul_le_mul_of_nonneg_right (by dsimp [M_f]; nlinarith [norm_nonneg L, hgnn])
            ENNReal.toReal_nonneg
      _ < M_f * (ε / (2 * M_f)) := mul_lt_mul_of_pos_left hR_f hMf
      _ = ε / 2 := by field_simp
  have hterm2 : ‖(f_R ⋆[L, μ] (g - g_R)) x‖ < ε / 2 := by
    calc ‖(f_R ⋆[L, μ] (g - g_R)) x‖
        ≤ ‖L‖ * (eLpNorm f_R p μ).toReal * (eLpNorm (g - g_R) q μ).toReal := hbd2
      _ = (‖L‖ * (eLpNorm f_R p μ).toReal) * (eLpNorm (g - g_R) q μ).toReal := by ring
      _ ≤ M_g * (eLpNorm (g - g_R) q μ).toReal :=
          mul_le_mul_of_nonneg_right (by
            dsimp [M_g]
            have hnorm_nn : 0 ≤ (eLpNorm f_R p μ).toReal := ENNReal.toReal_nonneg
            nlinarith [norm_nonneg L, hf_R_norm]) ENNReal.toReal_nonneg
      _ < M_g * (ε / (2 * M_g)) := mul_lt_mul_of_pos_left hR_g hMg
      _ = ε / 2 := by field_simp
  rw [dist_zero_right, hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Bundle the convolution `f ⋆[L, μ] g` of `f ∈ L^p(μ)` and `g ∈ L^q(μ)` (`1 < p, q < ∞`)
as a `ZeroAtInftyContinuousMap` (`C₀(G, F)`). -/
@[expose] def convolutionZeroAtInfty {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (L : E →L[𝕜] E' →L[𝕜] F)
    {f : G → E} {g : G → E'} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    C₀(G, F) where
  toFun := f ⋆[L, μ] g
  continuous_toFun := (uniformContinuous_convolution_of_memLp L hf hg).continuous
  zero_at_infty' := tendsto_cocompact_convolution_of_memLp hp_top hq_top L hf hg

@[simp]
theorem convolutionZeroAtInfty_apply {p q : ℝ≥0∞} [p.HolderConjugate q]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (L : E →L[𝕜] E' →L[𝕜] F)
    {f : G → E} {g : G → E'} (hf : MemLp f p μ) (hg : MemLp g q μ) (x : G) :
    convolutionZeroAtInfty hp_top hq_top L hf hg x = (f ⋆[L, μ] g) x := rfl

/-- Convolution of an integrable function `f ∈ L^1(μ)` with an essentially bounded function
`g` vanishing at infinity along `cocompact` also vanishes at infinity. -/
theorem tendsto_cocompact_convolution_of_integrable_tendsto_cocompact
    (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'}
    (hf : Integrable f μ) (hg_top : MemLp g ∞ μ)
    (hg0 : Tendsto g (cocompact G) (𝓝 0)) :
    Tendsto (f ⋆[L, μ] g) (cocompact G) (𝓝 0) := by
  classical
  have hfp : MemLp f 1 μ := memLp_one_iff_integrable.2 hf
  rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds] at hg0 ⊢
  intro ε hε
  set M_f : ℝ := (‖L‖ + 1) * ((eLpNorm g ∞ μ).toReal + 1)
  have hMf : 0 < M_f := by positivity
  obtain ⟨R1, hR1⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (tendsto_eLpNorm_sub_indicator_closedBall le_rfl
      ENNReal.one_ne_top hfp) (ε / (2 * M_f)) (by positivity))
  set R_f : ℝ := max R1 0
  have hR_f : (eLpNorm (f - (closedBall (0 : G) R_f).indicator f) 1 μ).toReal <
      ε / (2 * M_f) := by
    have h1 := hR1 R_f (le_max_left _ _)
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using h1
  set M_g : ℝ := (‖L‖ + 1) * ((eLpNorm f 1 μ).toReal + 1)
  have hMg : 0 < M_g := by positivity
  obtain ⟨R_g, -, hR_g⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : G)).eventually_iff.1
      (hg0 (ε / (2 * M_g)) (by positivity))
  set R_g0 : ℝ := max R_g 0
  let f_R : G → E := (closedBall (0 : G) R_f).indicator f
  have hms : NullMeasurableSet (closedBall (0 : G) R_f) μ :=
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : G) R_f)).nullMeasurableSet
  have hf_R : MemLp f_R 1 μ := hfp.indicator hms
  have hf_R_norm : (eLpNorm f_R 1 μ).toReal ≤ (eLpNorm f 1 μ).toReal :=
    ENNReal.toReal_mono hfp.eLpNorm_ne_top (eLpNorm_indicator_le f hms)
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : G)).eventually_iff]
  refine ⟨R_f + R_g0, trivial, fun x hx ↦ ?_⟩
  have hx_gt : R_f + R_g0 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
  have hsplit : (f ⋆[L, μ] g) x = ((f - f_R) ⋆[L, μ] g) x + (f_R ⋆[L, μ] g) x := by
    have h1 := ConvolutionExists.add_distrib
      (ConvolutionExists.of_memLp_memLp L (hfp.sub hf_R) hg_top)
      (ConvolutionExists.of_memLp_memLp L hf_R hg_top)
    have hsum : (f - f_R) + f_R = f := sub_add_cancel f f_R
    have hpt := congrFun h1 x
    rw [hsum] at hpt
    exact hpt
  have hbd1 := norm_convolution_le_mul_eLpNorm L (hfp.sub hf_R) hg_top x
  have hterm1 : ‖((f - f_R) ⋆[L, μ] g) x‖ < ε / 2 := by
    have hgnn : 0 ≤ (eLpNorm g ∞ μ).toReal := ENNReal.toReal_nonneg
    calc ‖((f - f_R) ⋆[L, μ] g) x‖
        ≤ ‖L‖ * (eLpNorm (f - f_R) 1 μ).toReal * (eLpNorm g ∞ μ).toReal := hbd1
      _ = (‖L‖ * (eLpNorm g ∞ μ).toReal) * (eLpNorm (f - f_R) 1 μ).toReal := by ring
      _ ≤ M_f * (eLpNorm (f - f_R) 1 μ).toReal :=
          mul_le_mul_of_nonneg_right (by dsimp [M_f]; nlinarith [norm_nonneg L, hgnn])
            ENNReal.toReal_nonneg
      _ < M_f * (ε / (2 * M_f)) := mul_lt_mul_of_pos_left hR_f hMf
      _ = ε / 2 := by field_simp
  have hterm2 : ‖(f_R ⋆[L, μ] g) x‖ ≤ ε / 2 := by
    rw [convolution_def]
    have hf_R_int : Integrable f_R μ := memLp_one_iff_integrable.1 hf_R
    refine (norm_integral_le_of_norm_le (hf_R_int.norm.mul_const (‖L‖ * (ε / (2 * M_g))))
      (.of_forall fun t ↦ ?_)).trans ?_
    · by_cases ht : t ∈ closedBall (0 : G) R_f
      · have hxt_not : x - t ∈ (closedBall (0 : G) R_g)ᶜ := by
          rw [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
          rw [mem_closedBall, dist_zero_right] at ht
          have htri : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by simpa [sub_add_cancel] using norm_add_le (x - t) t
          have hR_g_le : R_g ≤ R_g0 := le_max_left _ _
          linarith
        have hg_xt : ‖g (x - t)‖ < ε / (2 * M_g) := by
          simpa [dist_zero_right] using hR_g hxt_not
        calc ‖(L (f_R t)) (g (x - t))‖
            ≤ ‖L‖ * ‖f_R t‖ * ‖g (x - t)‖ := L.le_opNorm₂ (f_R t) (g (x - t))
          _ ≤ ‖L‖ * ‖f_R t‖ * (ε / (2 * M_g)) :=
              mul_le_mul_of_nonneg_left hg_xt.le (mul_nonneg (norm_nonneg L) (norm_nonneg _))
          _ = ‖f_R t‖ * (‖L‖ * (ε / (2 * M_g))) := by ring
      · simp [f_R, ht]
    · rw [integral_mul_const]
      have hint_eq : ∫ a, ‖f_R a‖ ∂μ = (eLpNorm f_R 1 μ).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hf_R_int,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hf_R_int.aestronglyMeasurable
      rw [hint_eq]
      calc (eLpNorm f_R 1 μ).toReal * (‖L‖ * (ε / (2 * M_g)))
          = (‖L‖ * (eLpNorm f_R 1 μ).toReal) * (ε / (2 * M_g)) := by ring
        _ ≤ M_g * (ε / (2 * M_g)) :=
            mul_le_mul_of_nonneg_right (by
              dsimp [M_g]
              have : 0 ≤ (eLpNorm f_R 1 μ).toReal := ENNReal.toReal_nonneg
              nlinarith [norm_nonneg L, hf_R_norm]) (by positivity)
        _ = ε / 2 := by field_simp
  rw [dist_zero_right, hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

end VanishingAtInfty

end MeasureTheory
