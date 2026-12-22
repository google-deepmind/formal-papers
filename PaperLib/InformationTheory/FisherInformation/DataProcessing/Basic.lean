module

public import PaperLib.InformationTheory.FisherInformation.Score.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Expectation Differentiation, Data Processing, and Local Sufficiency

Differentiation of bounded and $L^2$-continuous expectation functionals under quadratic-mean score
regularity (`HasScoreAt`), the Rao–Blackwell score projection identity and exact Fisher information
loss under measurable statistics, and the data processing inequality for Markov kernels with
invariance under local Blackwell sufficiency.

## Main declarations

- `InformationTheory.HasScoreAt.hasDerivAt_integral_of_bdd`,
  `InformationTheory.HasScoreAt.hasDerivAt_integral_of_continuousAt_integral_sq`: differentiation
  of bounded and $L^2$-continuous expectation functionals under `HasScoreAt`.
- `InformationTheory.HasScoreAt.integral_mul_score_map`,
  `InformationTheory.HasScoreAt.norm_sq_eq_add_norm_sq_map`,
  `InformationTheory.HasScoreAt.fisherInfo_map_le`,
  `InformationTheory.HasScoreAt.fisherInfo_map_eq_iff`: Rao–Blackwell score projection, exact
  Fisher information loss, pushforward data processing inequality, and equality characterization.
- `InformationTheory.HasScoreAt.norm_score_comp_le`,
  `InformationTheory.HasScoreAt.fisherInfo_comp_le`,
  `InformationTheory.HasScoreAt.fisherInfo_map_eq_of_comp_eventuallyEq`,
  `InformationTheory.HasScoreAt.score_ae_eq_comp_of_comp_eventuallyEq`: Markov-kernel data
  processing inequality and invariance under local Blackwell sufficiency.

## References

* Andrew Feutrill, Matthew Roughan, *NPD Entropy: A Non-Parametric Differential Entropy Rate
  Estimator*, arXiv:2105.11580 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

namespace InformationTheory

section Helpers
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma abs_mul_le_weighted_sq {a b c : ℝ} (hc : 0 < c) :
    |a * b| ≤ (c / 2) * a ^ 2 + (2 * c)⁻¹ * b ^ 2 := by
  have hsq : 0 ≤ (c / 2) * (|a| - c⁻¹ * |b|) ^ 2 := by positivity
  have hexp : (c / 2) * (|a| - c⁻¹ * |b|) ^ 2 =
      (c / 2) * |a| ^ 2 - |a| * |b| + (2 * c)⁻¹ * |b| ^ 2 := by field_simp [hc.ne']; ring
  rw [abs_mul, ← sq_abs a, ← sq_abs b]; linarith

private noncomputable def truncNat {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  if |f x| ≤ n then f x else 0

private noncomputable def tailNat {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  if |f x| ≤ n then 0 else f x

private lemma truncNat_add_tailNat {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) :
    truncNat f n x + tailNat f n x = f x := by dsimp [truncNat, tailNat]; split_ifs <;> ring

private lemma truncNat_sq_add_tailNat_sq {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) :
    truncNat f n x ^ 2 + tailNat f n x ^ 2 = f x ^ 2 := by
  dsimp [truncNat, tailNat]; split_ifs <;> ring

private lemma truncNat_mul_self_eq_sq {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) :
    truncNat f n x * f x = truncNat f n x ^ 2 := by dsimp [truncNat]; split_ifs <;> ring

private lemma abs_truncNat_le_nat {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) :
    |truncNat f n x| ≤ n := by dsimp [truncNat]; split_ifs with h <;> [exact h; simp]

private lemma abs_truncNat_le {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) :
    |truncNat f n x| ≤ |f x| := by dsimp [truncNat]; split_ifs <;> simp

private lemma abs_tailNat_le {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) :
    |tailNat f n x| ≤ |f x| := by dsimp [tailNat]; split_ifs <;> simp

private lemma measurable_truncNat {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (n : ℕ) : Measurable (truncNat f n) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)
    hf measurable_const

private lemma measurable_tailNat {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (n : ℕ) : Measurable (tailNat f n) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)
    measurable_const hf

private lemma memLp_truncNat {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f)
    (hP : MemLp f 2 P) (n : ℕ) : MemLp (truncNat f n) 2 P :=
  hP.abs.mono' (measurable_truncNat hf n).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (abs_truncNat_le f n x))

private lemma memLp_tailNat {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f)
    (hP : MemLp f 2 P) (n : ℕ) : MemLp (tailNat f n) 2 P :=
  hP.abs.mono' (measurable_tailNat hf n).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (abs_tailNat_le f n x))

private lemma tendsto_truncNat {α : Type*} (f : α → ℝ) (x : α) :
    Tendsto (fun n : ℕ ↦ truncNat f n x) atTop (𝓝 (f x)) :=
  tendsto_atTop_of_eventually_const (i₀ := ⌈|f x|⌉₊) fun _ hn ↦ by
    dsimp [truncNat]
    split_ifs with h <;> [rfl; exact absurd ((Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn)) h]

private lemma tendsto_tailNat_zero {α : Type*} (f : α → ℝ) (x : α) :
    Tendsto (fun n : ℕ ↦ tailNat f n x) atTop (𝓝 0) :=
  tendsto_atTop_of_eventually_const (i₀ := ⌈|f x|⌉₊) fun _ hn ↦ by
    dsimp [tailNat]
    split_ifs with h <;> [rfl; exact absurd ((Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn)) h]

private lemma tendsto_integral_truncNat_mul {μ : Measure Ω} {f g : Ω → ℝ} (hf : Measurable f)
    (hf_lp : MemLp f 2 μ) (hg : Measurable g) (hg_lp : MemLp g 2 μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, truncNat f n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x ↦ |f x| * |g x|)
    (fun n ↦ ((measurable_truncNat hf n).mul hg).aestronglyMeasurable)
    (hf_lp.abs.integrable_mul hg_lp.abs)
    (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_truncNat_le f n x) (abs_nonneg _))
    (ae_of_all _ fun x ↦ (tendsto_truncNat f x).mul_const (g x))

end Helpers

section ExpectationDerivative
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma dqm_bdd_pointwise_bound {M δ h fx p q ux : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hh0 : h ≠ 0) (hf : |fx| ≤ M) :
    |fx * (h⁻¹ * (q ^ 2 - p ^ 2) - p ^ 2 * ux)| ≤
      (M * δ) * p ^ 2 + (M * |h| / 2) * (p ^ 2 * ux ^ 2) +
        (M * (δ⁻¹ + 2 * |h|) * h⁻¹ ^ 2) * (q - p - (h / 2) * ux * p) ^ 2 := by
  set r := q - p - (h / 2) * ux * p
  have hh_abs : 0 < |h| := abs_pos.mpr hh0
  rw [show h⁻¹ * (q ^ 2 - p ^ 2) - p ^ 2 * ux =
      p * (2 * (h⁻¹ * r)) + h⁻¹ * ((h / 2) * ux * p + r) ^ 2 by
    rw [show q = p + (h / 2) * ux * p + r by dsimp [r]; ring]; field_simp [hh0]; ring, abs_mul]
  set Z := p * (2 * (h⁻¹ * r)) + h⁻¹ * ((h / 2) * ux * p + r) ^ 2
  have h1 : |p * (2 * (h⁻¹ * r))| ≤ δ * p ^ 2 + δ⁻¹ * (h⁻¹ ^ 2 * r ^ 2) := by
    have ham := abs_mul_le_weighted_sq (a := p) (b := 2 * (h⁻¹ * r)) (by positivity : 0 < 2 * δ)
    have hsimp : (2 * δ / 2) * p ^ 2 + (2 * (2 * δ))⁻¹ * (2 * (h⁻¹ * r)) ^ 2 =
        δ * p ^ 2 + δ⁻¹ * (h⁻¹ ^ 2 * r ^ 2) := by field_simp [hδ.ne']
    linarith
  have h2 : |h⁻¹ * ((h / 2) * ux * p + r) ^ 2| ≤
      (|h| / 2) * (p ^ 2 * ux ^ 2) + 2 * |h| * (h⁻¹ ^ 2 * r ^ 2) := by
    rw [abs_mul, abs_inv, abs_of_nonneg (a := ((h / 2) * ux * p + r) ^ 2) (sq_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg ((h / 2) * ux * p - r)] :
        ((h / 2) * ux * p + r) ^ 2 ≤ 2 * ((h / 2) * ux * p) ^ 2 + 2 * r ^ 2)
      (inv_nonneg.mpr hh_abs.le)
    have h_eq : |h|⁻¹ * (2 * ((h / 2) * ux * p) ^ 2 + 2 * r ^ 2) =
        (|h| / 2) * (p ^ 2 * ux ^ 2) + 2 * |h| * (h⁻¹ ^ 2 * r ^ 2) := by
      have hh2 : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
      rw [show h⁻¹ ^ 2 = |h|⁻¹ ^ 2 by rw [inv_pow, inv_pow, sq_abs]]
      calc |h|⁻¹ * (2 * ((h / 2) * ux * p) ^ 2 + 2 * r ^ 2)
          = |h|⁻¹ * ((|h| ^ 2 / 2) * (p ^ 2 * ux ^ 2) + 2 * r ^ 2) := by rw [← hh2]; ring
        _ = (|h| / 2) * (p ^ 2 * ux ^ 2) + 2 * |h| * (|h|⁻¹ ^ 2 * r ^ 2) := by
              field_simp [hh_abs.ne']
    linarith
  have hZ : |Z| ≤ δ * p ^ 2 + (|h| / 2) * (p ^ 2 * ux ^ 2) +
      (δ⁻¹ + 2 * |h|) * (h⁻¹ ^ 2 * r ^ 2) := by
    dsimp [Z]; linarith [abs_add_le (p * (2 * (h⁻¹ * r))) (h⁻¹ * ((h / 2) * ux * p + r) ^ 2)]
  nlinarith [mul_le_mul hf hZ (abs_nonneg Z) hM]

/-- If $P$ admits parametric score $u$ at $\theta$ and $f : \Omega \to \mathbb{R}$ is measurable
and uniformly bounded, then $t \mapsto \int f\,\mathrm{d}P_t$ has derivative
$\int f u\,\mathrm{d}P_\theta$ at $\theta$. -/
theorem HasScoreAt.hasDerivAt_integral_of_bdd {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {f : Ω → ℝ} (hf : Measurable f) (hM : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    HasDerivAt (fun t ↦ ∫ x, f x ∂(P t)) (∫ x, f x * u x ∂(P θ)) θ := by
  obtain ⟨M, hfM⟩ := hM
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hne : Nonempty Ω := by
    by_contra! he; have h1 : P θ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1; exact zero_ne_one h1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfM hne.some)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h_bound : ∀ δ > (0 : ℝ), ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      |h⁻¹ * ((∫ x, f x ∂(P (θ + h))) - ∫ x, f x ∂(P θ)) - ∫ x, f x * u x ∂(P θ)| ≤
        M * δ + (M * |h| / 2) * ‖u‖ ^ 2 + M * (δ⁻¹ + 2 * |h|) *
          (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h u) := by
    intro δ hδ
    filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure,
      self_mem_nhdsWithin] with h hh_prob hh_ne
    have : IsProbabilityMeasure (P (θ + h)) := hh_prob
    let Q := P (θ + h); let μ := P θ + Q
    have hPμ : P θ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
    have hQμ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' (P θ)
    have hf_P : Integrable f (P θ) := (integrable_const M).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hfM x))
    have hf_Q : Integrable f Q := (integrable_const M).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hfM x))
    have hfu_P : Integrable (fun x ↦ f x * u x) (P θ) :=
      (((Lp.memLp u).integrable one_le_two).norm.const_mul M).mono'
        (hf.mul u.val.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hfM x) (abs_nonneg _))
    have hQf_μ := (integrable_toReal_rnDeriv_mul_iff hQμ).mpr hf_Q
    have hPf_μ := (integrable_toReal_rnDeriv_mul_iff hPμ).mpr hf_P
    have hPfu_μ := (integrable_toReal_rnDeriv_mul_iff hPμ).mpr hfu_P
    have hquot_μ : Integrable
        (fun x ↦ h⁻¹ * ((Q.rnDeriv μ x).toReal * f x - ((P θ).rnDeriv μ x).toReal * f x)) μ :=
      (hQf_μ.sub hPf_μ).const_mul h⁻¹
    have hlhs : h⁻¹ * ((∫ x, f x ∂Q) - ∫ x, f x ∂(P θ)) - ∫ x, f x * u x ∂(P θ) =
        ∫ x, f x * (h⁻¹ * ((Q.rnDeriv μ x).toReal - ((P θ).rnDeriv μ x).toReal) -
          ((P θ).rnDeriv μ x).toReal * u x) ∂μ := by
      rw [← integral_toReal_rnDeriv_mul hQμ, ← integral_toReal_rnDeriv_mul hPμ,
        ← integral_toReal_rnDeriv_mul hPμ, ← integral_sub hQf_μ hPf_μ,
        ← integral_const_mul, ← integral_sub hquot_μ hPfu_μ]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
    let d₁ : Ω → ℝ := fun x ↦ (M * δ) * ((P θ).rnDeriv μ x).toReal
    let d₂ : Ω → ℝ := fun x ↦ (M * |h| / 2) * (((P θ).rnDeriv μ x).toReal * u x ^ 2)
    let d₃ : Ω → ℝ := fun x ↦ (M * (δ⁻¹ + 2 * |h|) * h⁻¹ ^ 2) *
      (√((Q.rnDeriv μ x).toReal) - √(((P θ).rnDeriv μ x).toReal) -
        (h / 2) * u x * √(((P θ).rnDeriv μ x).toReal)) ^ 2
    have hd₁ : Integrable d₁ μ := (integrableOn_univ.mp
      (Measure.integrableOn_toReal_rnDeriv (measure_ne_top (P θ) Set.univ))).const_mul _
    have hd₂ : Integrable d₂ μ :=
      ((integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp u).integrable_sq).const_mul _
    have hd₃ : Integrable d₃ μ := (MeasureTheory.integrable_dqmIntegrand (P θ) Q h u).const_mul _
    have hd₁₂ : Integrable (fun x ↦ d₁ x + d₂ x) μ := hd₁.add hd₂
    have hint_lhs : Integrable (fun x ↦ f x *
        (h⁻¹ * ((Q.rnDeriv μ x).toReal - ((P θ).rnDeriv μ x).toReal) -
          ((P θ).rnDeriv μ x).toReal * u x)) μ :=
      (hquot_μ.sub hPfu_μ).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
    rw [hlhs]
    calc |∫ x, f x * (h⁻¹ * ((Q.rnDeriv μ x).toReal - ((P θ).rnDeriv μ x).toReal) -
            ((P θ).rnDeriv μ x).toReal * u x) ∂μ|
        ≤ ∫ x, |f x * (h⁻¹ * ((Q.rnDeriv μ x).toReal - ((P θ).rnDeriv μ x).toReal) -
            ((P θ).rnDeriv μ x).toReal * u x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (d₁ x + d₂ x + d₃ x) ∂μ :=
          integral_mono hint_lhs.abs (hd₁₂.add hd₃) fun x ↦ by
            have hb := dqm_bdd_pointwise_bound hM0 hδ hh_ne (hfM x)
              (p := √(((P θ).rnDeriv μ x).toReal)) (q := √((Q.rnDeriv μ x).toReal)) (ux := u x)
            rwa [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg] at hb
      _ = M * δ + (M * |h| / 2) * ‖u‖ ^ 2 +
            M * (δ⁻¹ + 2 * |h|) * (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) Q h u) := by
          rw [integral_add hd₁₂ hd₃, integral_add hd₁ hd₂]; dsimp only [d₁, d₂, d₃]
          rw [integral_const_mul, integral_const_mul, integral_const_mul,
            Measure.integral_toReal_rnDeriv hPμ, probReal_univ, mul_one,
            integral_toReal_rnDeriv_mul hPμ, ← Lp.integral_norm_sq_eq_norm_sq u,
            ← MeasureTheory.dqmRemainderSq_def]
          simp only [Real.norm_eq_abs, sq_abs]; ring
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  have hM1 : 0 < M + 1 := by positivity
  have hMδ : M * δ < ε / 2 := by
    have hlt : M / (M + 1) < 1 := (div_lt_one hM1).mpr (by linarith)
    have heq : M * δ = (ε / 2) * (M / (M + 1)) := by dsimp [δ]; field_simp [hM1.ne']
    nlinarith
  have habs_h : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto (fun h : ℝ ↦ M * δ + (M * |h| / 2) * ‖u‖ ^ 2 +
      M * (δ⁻¹ + 2 * |h|) * (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h u))
      (𝓝[≠] 0) (𝓝 (M * δ)) := by
    have ht1 : Tendsto (fun h : ℝ ↦ (M * |h| / 2) * ‖u‖ ^ 2) (𝓝[≠] 0) (𝓝 0) :=
      (by simpa only [mul_zero] using habs_h.const_mul (M * ‖u‖ ^ 2 / 2) :
        Tendsto (fun h : ℝ ↦ (M * ‖u‖ ^ 2 / 2) * |h|) (𝓝[≠] 0) (𝓝 0)).congr fun _ ↦ by ring
    have ht2_left : Tendsto (fun h : ℝ ↦ M * (δ⁻¹ + 2 * |h|)) (𝓝[≠] 0) (𝓝 (M * δ⁻¹)) :=
      (by simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (habs_h.const_mul 2) :
        Tendsto (fun h : ℝ ↦ δ⁻¹ + 2 * |h|) (𝓝[≠] 0) (𝓝 δ⁻¹)).const_mul M
    have ht2 : Tendsto (fun h : ℝ ↦ M * (δ⁻¹ + 2 * |h|) *
        (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h u)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero] using ht2_left.mul hP.tendsto_dqmRemainderSq
    simpa only [add_zero] using (tendsto_const_nhds.add ht1).add ht2
  filter_upwards [h_bound δ hδ, hrhs.eventually (gt_mem_nhds (by linarith : M * δ < ε))] with
    h hle hlt
  rw [Real.dist_eq, smul_eq_mul]; linarith

/-- Derivative formula for $t \mapsto \int f\,\mathrm{d}P_t$ under `HasScoreAt` for bounded
measurable $f$. -/
theorem HasScoreAt.deriv_integral_of_bdd {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {f : Ω → ℝ} (hf : Measurable f) (hM : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    deriv (fun t ↦ ∫ x, f x ∂(P t)) θ = ∫ x, f x * u x ∂(P θ) :=
  (hP.hasDerivAt_integral_of_bdd hf hM).deriv

/-- Because every parametric score has zero expectation under $P_\theta$, pairing $T \in
L^2(P_\theta)$ against $u$ equals pairing the centered observable $T - \mathbb{E}_{P_\theta}[T]$
against $u$. -/
theorem HasScoreAt.integral_mul_eq_integral_sub_integral_mul {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT : MemLp T 2 (P θ)) :
    ∫ x, T x * u x ∂(P θ) = ∫ x, (T x - ∫ y, T y ∂(P θ)) * u x ∂(P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  set m := ∫ y, T y ∂(P θ)
  have hTu : Integrable (fun x ↦ T x * u x) (P θ) := hT.integrable_mul (Lp.memLp u)
  have hmu : Integrable (fun x ↦ m * u x) (P θ) :=
    ((Lp.memLp u).integrable one_le_two).const_mul m
  rw [show (fun x ↦ (T x - m) * u x) = fun x ↦ T x * u x - m * u x by ext x; ring,
    integral_sub hTu hmu, integral_const_mul, hP.integral_eq_zero, mul_zero, sub_zero]

private lemma tail_diff_quot_bound {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {g : Ω → ℝ} (hg : MemLp g 2 P) (hgQ : MemLp g 2 Q) {h α : ℝ} (hh0 : h ≠ 0) (hα : 0 < α) :
    |h⁻¹ * ((∫ x, g x ∂Q) - ∫ x, g x ∂P)| ≤
      α * ((∫ x, g x ^ 2 ∂Q) + ∫ x, g x ^ 2 ∂P) + α⁻¹ * (h⁻¹ ^ 2 * sqHellingerDist P Q) := by
  let μ := P + Q
  have hPμ : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQμ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hQg_μ := (integrable_toReal_rnDeriv_mul_iff hQμ).mpr (hgQ.integrable one_le_two)
  have hPg_μ := (integrable_toReal_rnDeriv_mul_iff hPμ).mpr (hg.integrable one_le_two)
  have hQg2_μ := (integrable_toReal_rnDeriv_mul_iff hQμ).mpr hgQ.integrable_sq
  have hPg2_μ := (integrable_toReal_rnDeriv_mul_iff hPμ).mpr hg.integrable_sq
  have hdiff_μ :
      Integrable (fun x ↦ (Q.rnDeriv μ x).toReal * g x - (P.rnDeriv μ x).toReal * g x) μ :=
    hQg_μ.sub hPg_μ
  have hlhs : h⁻¹ * ((∫ x, g x ∂Q) - ∫ x, g x ∂P) =
      ∫ x, h⁻¹ * ((Q.rnDeriv μ x).toReal * g x - (P.rnDeriv μ x).toReal * g x) ∂μ := by
    rw [← integral_toReal_rnDeriv_mul hQμ, ← integral_toReal_rnDeriv_mul hPμ,
      ← integral_sub hQg_μ hPg_μ, ← integral_const_mul]
  let d₁ : Ω → ℝ := fun x ↦ α * ((Q.rnDeriv μ x).toReal * g x ^ 2 +
    (P.rnDeriv μ x).toReal * g x ^ 2)
  let d₂ : Ω → ℝ := fun x ↦ (α⁻¹ * h⁻¹ ^ 2 * (1 / 2)) *
    (√((P.rnDeriv μ x).toReal) - √((Q.rnDeriv μ x).toReal)) ^ 2
  have hd₁ : Integrable d₁ μ := (hQg2_μ.add hPg2_μ).const_mul α
  have hd₂ : Integrable d₂ μ := (integrable_sqHellingerIntegrand P Q).const_mul _
  rw [hlhs]
  calc |∫ x, h⁻¹ * ((Q.rnDeriv μ x).toReal * g x - (P.rnDeriv μ x).toReal * g x) ∂μ|
      ≤ ∫ x, |h⁻¹ * ((Q.rnDeriv μ x).toReal * g x - (P.rnDeriv μ x).toReal * g x)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (d₁ x + d₂ x) ∂μ :=
        integral_mono (hdiff_μ.const_mul h⁻¹).abs (hd₁.add hd₂) fun x ↦ by
          dsimp only [d₁, d₂]
          set p := √((P.rnDeriv μ x).toReal); set q := √((Q.rnDeriv μ x).toReal)
          rw [(Real.sq_sqrt (ENNReal.toReal_nonneg (a := P.rnDeriv μ x))).symm,
            (Real.sq_sqrt (ENNReal.toReal_nonneg (a := Q.rnDeriv μ x))).symm]
          set A := g x * (q + p); set B := h⁻¹ * (q - p)
          rw [show h⁻¹ * (q ^ 2 * g x - p ^ 2 * g x) = A * B by dsimp [A, B]; ring]
          have ham := abs_mul_le_weighted_sq (a := A) (b := B) hα
          have hA2 : A ^ 2 ≤ 2 * (q ^ 2 * g x ^ 2 + p ^ 2 * g x ^ 2) := by
            dsimp [A]; nlinarith [sq_nonneg (g x * (q - p))]
          have hB2 : (2 * α)⁻¹ * B ^ 2 = (α⁻¹ * h⁻¹ ^ 2 * (1 / 2)) * (p - q) ^ 2 := by
            dsimp [B]; field_simp [hα.ne', hh0]; ring
          nlinarith [mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ α / 2)]
    _ = α * ((∫ x, g x ^ 2 ∂Q) + ∫ x, g x ^ 2 ∂P) + α⁻¹ * (h⁻¹ ^ 2 * sqHellingerDist P Q) := by
        rw [integral_add hd₁ hd₂]; dsimp only [d₁, d₂]
        rw [integral_const_mul, integral_add hQg2_μ hPg2_μ, integral_toReal_rnDeriv_mul hQμ,
          integral_toReal_rnDeriv_mul hPμ, integral_const_mul, sqHellingerDist_def]; ring

/-- If $P$ admits parametric score $u$ at $\theta$, $T : \Omega \to \mathbb{R}$ is measurable with
$T \in L^2(P_t)$ near $\theta$, and $t \mapsto \int T^2\,\mathrm{d}P_t$ is continuous at $\theta$,
then $t \mapsto \int T\,\mathrm{d}P_t$ has derivative $\int T u\,\mathrm{d}P_\theta$ at $\theta$. -/
theorem HasScoreAt.hasDerivAt_integral_of_continuousAt_integral_sq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ) :
    HasDerivAt (fun t ↦ ∫ x, T x ∂(P t)) (∫ x, T x * u x ∂(P θ)) θ := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hT_θ : MemLp T 2 (P θ) := hT_lp.self_of_nhds
  have hshift : Tendsto (fun h : ℝ ↦ θ + h) (𝓝 0) (𝓝 θ) := by
    simpa only [add_zero] using (by fun_prop : Continuous fun h : ℝ ↦ θ + h).tendsto 0
  have hT_lp_shift : ∀ᶠ h in 𝓝 (0 : ℝ), MemLp T 2 (P (θ + h)) := hshift.eventually hT_lp
  have htail_tendsto : Tendsto (fun n : ℕ ↦ ∫ x, tailNat T n x ^ 2 ∂(P θ)) atTop (𝓝 0) := by
    have hdc := tendsto_integral_of_dominated_convergence (f := fun _ : Ω ↦ (0 : ℝ))
      (fun x ↦ T x ^ 2)
      (fun n ↦ ((measurable_tailNat hT_meas n).pow_const 2).aestronglyMeasurable)
      hT_θ.integrable_sq
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (T x), ← sq_abs (tailNat T n x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_tailNat_le T n x) 2)
      (ae_of_all _ fun x ↦ by
        simpa only [zero_pow two_ne_zero] using (tendsto_tailNat_zero T x).pow 2)
    rwa [integral_zero] at hdc
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let α : ℝ := 4 * (‖u‖ ^ 2 + 1) / ε
  have hα : 0 < α := by positivity
  have hu1 : 0 < ‖u‖ ^ 2 + 1 := by positivity
  have hfrac : ‖u‖ ^ 2 / (‖u‖ ^ 2 + 1) < 1 := (div_lt_one hu1).mpr (by linarith)
  have hα_u1 : α⁻¹ * ((1 / 8) * ‖u‖ ^ 2) < ε / 8 := by
    have heq : α⁻¹ * ((1 / 8) * ‖u‖ ^ 2) = (ε / 32) * (‖u‖ ^ 2 / (‖u‖ ^ 2 + 1)) := by
      dsimp [α]; field_simp [hε.ne', hu1.ne']; ring
    nlinarith
  have hα_u2 : (2 * α)⁻¹ * ‖u‖ ^ 2 < ε / 8 := by
    have heq : (2 * α)⁻¹ * ‖u‖ ^ 2 = (ε / 8) * (‖u‖ ^ 2 / (‖u‖ ^ 2 + 1)) := by
      dsimp [α]; field_simp [hε.ne', hu1.ne']; ring
    nlinarith
  obtain ⟨n, hn⟩ := (htail_tendsto.eventually
    (gt_mem_nhds (by positivity : 0 < ε / (8 * α)))).exists
  have htrunc_meas : Measurable (truncNat T n) := measurable_truncNat hT_meas n
  have htrunc_bdd : ∃ M : ℝ, ∀ x, |truncNat T n x| ≤ M := ⟨n, abs_truncNat_le_nat T n⟩
  have htrunc_sq_bdd : ∃ M : ℝ, ∀ x, |truncNat T n x ^ 2| ≤ M := ⟨(n : ℝ) ^ 2, fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncNat_le_nat T n x) 2⟩
  have htrunc_deriv := (hasDerivAt_iff_tendsto_slope_zero.mp
    (hP.hasDerivAt_integral_of_bdd htrunc_meas htrunc_bdd)).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
  have htrunc_sq_cont : ContinuousAt (fun t ↦ ∫ x, truncNat T n x ^ 2 ∂(P t)) θ :=
    (hP.hasDerivAt_integral_of_bdd (htrunc_meas.pow_const 2) htrunc_sq_bdd).continuousAt
  have htail_sq_cont : Tendsto (fun h : ℝ ↦ ∫ x, tailNat T n x ^ 2 ∂(P (θ + h)))
      (𝓝 0) (𝓝 (∫ x, tailNat T n x ^ 2 ∂(P θ))) := by
    have heq : ∀ {μ : Measure Ω}, MemLp T 2 μ →
        (∫ x, T x ^ 2 ∂μ) - (∫ x, truncNat T n x ^ 2 ∂μ) = ∫ x, tailNat T n x ^ 2 ∂μ :=
      fun hμ ↦ by
        rw [show (fun x ↦ T x ^ 2) = fun x ↦ truncNat T n x ^ 2 + tailNat T n x ^ 2 by
          ext x; exact (truncNat_sq_add_tailNat_sq T n x).symm,
          integral_add (memLp_truncNat hT_meas hμ n).integrable_sq
            (memLp_tailNat hT_meas hμ n).integrable_sq, add_sub_cancel_left]
    rw [← heq hT_θ]
    exact ((hT_cont.sub htrunc_sq_cont).tendsto.comp hshift).congr'
      (by filter_upwards [hT_lp_shift] with _ hh using heq hh)
  have htail_rhs_lim :=
    (((htail_sq_cont.mono_left nhdsWithin_le_nhds).add
      (tendsto_const_nhds (x := ∫ x, tailNat T n x ^ 2 ∂(P θ)))).const_mul α).add
        (hP.tendsto_sqHellingerDist_div_sq.const_mul α⁻¹)
  have hlim_lt : α * ((∫ x, tailNat T n x ^ 2 ∂(P θ)) + ∫ x, tailNat T n x ^ 2 ∂(P θ)) +
      α⁻¹ * ((1 / 8) * ‖u‖ ^ 2) < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hn (by positivity : 0 < 2 * α)
    have hcan : 2 * α * (ε / (8 * α)) = ε / 4 := by field_simp [hα.ne']; ring
    linarith
  have hta_θ : MemLp (tailNat T n) 2 (P θ) := memLp_tailNat hT_meas hT_θ n
  have htr_θ : MemLp (truncNat T n) 2 (P θ) := memLp_truncNat hT_meas hT_θ n
  have htail_u_lt : |∫ x, tailNat T n x * u x ∂(P θ)| < ε / 4 := by
    have hdom1 : Integrable (fun x ↦ (α / 2) * tailNat T n x ^ 2) (P θ) :=
      hta_θ.integrable_sq.const_mul (α / 2)
    have hdom2 : Integrable (fun x ↦ (2 * α)⁻¹ * u x ^ 2) (P θ) :=
      (Lp.memLp u).integrable_sq.const_mul (2 * α)⁻¹
    have hint : |∫ x, tailNat T n x * u x ∂(P θ)| ≤
        (α / 2) * (∫ x, tailNat T n x ^ 2 ∂(P θ)) + (2 * α)⁻¹ * ‖u‖ ^ 2 := by
      calc |∫ x, tailNat T n x * u x ∂(P θ)|
          ≤ ∫ x, |tailNat T n x * u x| ∂(P θ) := abs_integral_le_integral_abs
        _ ≤ ∫ x, ((α / 2) * tailNat T n x ^ 2 + (2 * α)⁻¹ * u x ^ 2) ∂(P θ) :=
            integral_mono (hta_θ.integrable_mul (Lp.memLp u)).abs (hdom1.add hdom2)
              fun _ ↦ abs_mul_le_weighted_sq hα
        _ = _ := by
            rw [integral_add hdom1 hdom2, integral_const_mul, integral_const_mul,
              ← Lp.integral_norm_sq_eq_norm_sq u]
            simp only [Real.norm_eq_abs, sq_abs]
    have hmul := mul_lt_mul_of_pos_left hn (by positivity : 0 < α / 2)
    have hcan : (α / 2) * (ε / (8 * α)) = ε / 16 := by field_simp [hα.ne']; ring
    linarith
  filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure,
    nhdsWithin_le_nhds hT_lp_shift, self_mem_nhdsWithin, htrunc_deriv,
    htail_rhs_lim.eventually (gt_mem_nhds hlim_lt)] with h hh_prob hh_lp hh_ne htr_err hta_rhs
  have : IsProbabilityMeasure (P (θ + h)) := hh_prob
  have htr_h : MemLp (truncNat T n) 2 (P (θ + h)) := memLp_truncNat hT_meas hh_lp n
  have hta_h : MemLp (tailNat T n) 2 (P (θ + h)) := memLp_tailNat hT_meas hh_lp n
  have hsum_T : T = fun x ↦ truncNat T n x + tailNat T n x := by
    ext x; exact (truncNat_add_tailNat T n x).symm
  have hint_θ : ∫ x, T x ∂(P θ) = (∫ x, truncNat T n x ∂(P θ)) + ∫ x, tailNat T n x ∂(P θ) := by
    conv_lhs => rw [hsum_T]
    exact integral_add (htr_θ.integrable one_le_two) (hta_θ.integrable one_le_two)
  have hint_h : ∫ x, T x ∂(P (θ + h)) =
      (∫ x, truncNat T n x ∂(P (θ + h))) + ∫ x, tailNat T n x ∂(P (θ + h)) := by
    conv_lhs => rw [hsum_T]
    exact integral_add (htr_h.integrable one_le_two) (hta_h.integrable one_le_two)
  have hint_u : ∫ x, T x * u x ∂(P θ) =
      (∫ x, truncNat T n x * u x ∂(P θ)) + ∫ x, tailNat T n x * u x ∂(P θ) := by
    have h1 : Integrable (fun x ↦ truncNat T n x * u x) (P θ) := htr_θ.integrable_mul (Lp.memLp u)
    have h2 : Integrable (fun x ↦ tailNat T n x * u x) (P θ) := hta_θ.integrable_mul (Lp.memLp u)
    rw [show (fun x ↦ T x * u x) = fun x ↦ truncNat T n x * u x + tailNat T n x * u x by
      ext x; rw [← add_mul, truncNat_add_tailNat], integral_add h1 h2]
  have hta_quot := tail_diff_quot_bound hta_θ hta_h hh_ne hα
  have htr_dist : |h⁻¹ * ((∫ x, truncNat T n x ∂(P (θ + h))) - ∫ x, truncNat T n x ∂(P θ)) -
      ∫ x, truncNat T n x * u x ∂(P θ)| < ε / 4 := by
    simpa only [Metric.mem_ball, Real.dist_eq, smul_eq_mul] using htr_err
  rw [Real.dist_eq, smul_eq_mul, hint_h, hint_θ, hint_u]
  set D_tr := h⁻¹ * ((∫ x, truncNat T n x ∂(P (θ + h))) - ∫ x, truncNat T n x ∂(P θ)) -
    ∫ x, truncNat T n x * u x ∂(P θ)
  set D_ta := h⁻¹ * ((∫ x, tailNat T n x ∂(P (θ + h))) - ∫ x, tailNat T n x ∂(P θ))
  set I_ta := ∫ x, tailNat T n x * u x ∂(P θ)
  rw [show h⁻¹ * (((∫ x, truncNat T n x ∂(P (θ + h))) + ∫ x, tailNat T n x ∂(P (θ + h))) -
      ((∫ x, truncNat T n x ∂(P θ)) + ∫ x, tailNat T n x ∂(P θ))) -
      ((∫ x, truncNat T n x * u x ∂(P θ)) + ∫ x, tailNat T n x * u x ∂(P θ)) =
      D_tr + D_ta - I_ta by dsimp [D_tr, D_ta, I_ta]; ring]
  linarith [abs_sub (D_tr + D_ta) I_ta, abs_add_le D_tr D_ta]

/-- Centered expectation derivative formula under `HasScoreAt` and second-moment continuity:
$t \mapsto \int T\,\mathrm{d}P_t$ has derivative
$\int (T - \mathbb{E}_{P_\theta}[T]) u\,\mathrm{d}P_\theta$ at $\theta$. -/
theorem HasScoreAt.hasDerivAt_integral_sub_of_continuousAt_integral_sq {P : ℝ → Measure Ω}
    {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ) :
    HasDerivAt (fun t ↦ ∫ x, T x ∂(P t)) (∫ x, (T x - ∫ y, T y ∂(P θ)) * u x ∂(P θ)) θ :=
  hP.integral_mul_eq_integral_sub_integral_mul hT_lp.self_of_nhds ▸
    hP.hasDerivAt_integral_of_continuousAt_integral_sq hT_meas hT_lp hT_cont

/-- Derivative of $t \mapsto \int T\,\mathrm{d}P_t$ at $\theta$ under `HasScoreAt` and continuity
of $t \mapsto \int T^2\,\mathrm{d}P_t$ at $\theta$. -/
theorem HasScoreAt.deriv_integral_of_continuousAt_integral_sq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ) :
    deriv (fun t ↦ ∫ x, T x ∂(P t)) θ = ∫ x, T x * u x ∂(P θ) :=
  (hP.hasDerivAt_integral_of_continuousAt_integral_sq hT_meas hT_lp hT_cont).deriv

end ExpectationDerivative

section DataProcessingAndSufficiency
variable {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

/-- Rao–Blackwell adjoint score projection identity: when $P$ admits score $u$ at $\theta$,
$T : \Omega \to \mathcal{Y}$ is measurable, and $t \mapsto T_\# P_t$ admits score $v$ at $\theta$,
every $f \in L^2(T_\# P_\theta)$ satisfies
$\int f v\,\mathrm{d}(T_\# P_\theta) = \int (f \circ T) u\,\mathrm{d}P_\theta$. -/
theorem HasScoreAt.integral_mul_score_map {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 ((P θ).map T)} (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v)
    (f : Lp ℝ 2 ((P θ).map T)) :
    ∫ y, f y * v y ∂((P θ).map T) = ∫ x, f (T x) * u x ∂(P θ) := by
  have hb : ∀ (g : 𝒴 → ℝ), Measurable g → (∃ M : ℝ, ∀ y, |g y| ≤ M) →
      ∫ y, g y * v y ∂((P θ).map T) = ∫ x, g (T x) * u x ∂(P θ) := fun g hg ⟨M, hgM⟩ ↦ by
    have hdQ := hQ.hasDerivAt_integral_of_bdd hg ⟨M, hgM⟩
    rw [show (fun t ↦ ∫ y, g y ∂((P t).map T)) = fun t ↦ ∫ x, g (T x) ∂(P t) by
      ext t; exact integral_map hT.aemeasurable hg.aestronglyMeasurable] at hdQ
    exact hdQ.unique (hP.hasDerivAt_integral_of_bdd (hg.comp hT) ⟨M, fun x ↦ hgM (T x)⟩)
  have hf_meas : Measurable (f : 𝒴 → ℝ) := f.val.measurable
  have hlimQ := tendsto_integral_truncNat_mul hf_meas (Lp.memLp f) v.val.measurable (Lp.memLp v)
  have hlimP : Tendsto (fun n : ℕ ↦ ∫ x, truncNat f n (T x) * u x ∂(P θ))
      atTop (𝓝 (∫ x, f (T x) * u x ∂(P θ))) :=
    tendsto_integral_truncNat_mul (hf_meas.comp hT)
      ((Lp.memLp f).comp_measurePreserving ⟨hT, rfl⟩) u.val.measurable (Lp.memLp u)
  have heq_n : ∀ n : ℕ,
      ∫ y, truncNat f n y * v y ∂((P θ).map T) = ∫ x, truncNat f n (T x) * u x ∂(P θ) :=
    fun n ↦ hb (truncNat f n) (measurable_truncNat hf_meas n) ⟨n, abs_truncNat_le_nat f n⟩
  exact tendsto_nhds_unique hlimQ (by simpa only [heq_n] using hlimP)

/-- Integral form of the exact Fisher information loss identity under a measurable statistic $T$:
$\int u^2\,\mathrm{d}P_\theta = \int v^2\,\mathrm{d}(T_\# P_\theta) +
\int (u - v \circ T)^2\,\mathrm{d}P_\theta$. -/
theorem HasScoreAt.integral_sq_eq_add_integral_sq_map {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 ((P θ).map T)} (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) :
    ∫ x, u x ^ 2 ∂(P θ) = (∫ y, v y ^ 2 ∂((P θ).map T)) + ∫ x, (u x - v (T x)) ^ 2 ∂(P θ) := by
  have hvT : MemLp (fun x ↦ v (T x)) 2 (P θ) := (Lp.memLp v).comp_measurePreserving ⟨hT, rfl⟩
  have hadj : ∫ x, v (T x) * u x ∂(P θ) = ∫ y, v y ^ 2 ∂((P θ).map T) := by
    simpa only [sq] using (hP.integral_mul_score_map hT hQ v).symm
  have hv2 : ∫ x, v (T x) ^ 2 ∂(P θ) = ∫ y, v y ^ 2 ∂((P θ).map T) :=
    (integral_map hT.aemeasurable (Lp.memLp v).integrable_sq.aestronglyMeasurable).symm
  have hu2_int : Integrable (fun x ↦ u x ^ 2) (P θ) := (Lp.memLp u).integrable_sq
  have hvu_int : Integrable (fun x ↦ 2 * (v (T x) * u x)) (P θ) :=
    (hvT.integrable_mul (Lp.memLp u)).const_mul 2
  have hsub_int : Integrable (fun x ↦ u x ^ 2 - 2 * (v (T x) * u x)) (P θ) := hu2_int.sub hvu_int
  rw [show (fun x ↦ (u x - v (T x)) ^ 2) =
      fun x ↦ (u x ^ 2 - 2 * (v (T x) * u x)) + v (T x) ^ 2 by ext x; ring,
    integral_add hsub_int hvT.integrable_sq, integral_sub hu2_int hvu_int,
    integral_const_mul, hadj, hv2]; ring

/-- $L^2$-norm form of the exact Fisher information loss identity under a measurable statistic $T$:
$\|u\|_{L^2(P_\theta)}^2 = \|v\|_{L^2(T_\# P_\theta)}^2 + \|u - v \circ T\|_{L^2(P_\theta)}^2$. -/
theorem HasScoreAt.norm_sq_eq_add_norm_sq_map {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 ((P θ).map T)} (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) :
    ‖u‖ ^ 2 = ‖v‖ ^ 2 + ‖u - Lp.compMeasurePreserving T ⟨hT, rfl⟩ v‖ ^ 2 := by
  let hmp : MeasurePreserving T (P θ) ((P θ).map T) := ⟨hT, rfl⟩
  rw [← Lp.integral_norm_sq_eq_norm_sq u, ← Lp.integral_norm_sq_eq_norm_sq v,
    ← Lp.integral_norm_sq_eq_norm_sq (u - Lp.compMeasurePreserving T hmp v)]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hP.integral_sq_eq_add_integral_sq_map hT hQ]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u (Lp.compMeasurePreserving T hmp v),
    Lp.coeFn_compMeasurePreserving v hmp] with x hsub hcomp
  rw [hsub, Pi.sub_apply, hcomp, Function.comp_apply]

/-- Squared $L^2$ score-norm contraction along a measurable statistic $T$. -/
theorem HasScoreAt.norm_score_map_le {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 ((P θ).map T)} (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) :
    ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  linarith [hP.norm_sq_eq_add_norm_sq_map hT hQ,
    sq_nonneg ‖u - Lp.compMeasurePreserving T ⟨hT, rfl⟩ v‖]

/-- Data processing inequality for Fisher information under a measurable statistic $T$:
$I_{T_\# P}(\theta) \le I_P(\theta)$ whenever both models admit parametric scores at $\theta$. -/
theorem HasScoreAt.fisherInfo_map_le {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 ((P θ).map T)} (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) :
    fisherInfo (fun t ↦ (P t).map T) θ ≤ fisherInfo P θ := by
  rw [hQ.fisherInfo_eq, hP.fisherInfo_eq]
  exact ENNReal.ofReal_le_ofReal (hP.norm_score_map_le hT hQ)

/-- Equality characterization in the pushforward Fisher information inequality:
$I_{T_\# P}(\theta) = I_P(\theta)$ if and only if $u = v \circ T$ $P_\theta$-almost everywhere. -/
theorem HasScoreAt.fisherInfo_map_eq_iff {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 ((P θ).map T)} (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) :
    fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ ↔
      (u : Ω → ℝ) =ᵐ[P θ] fun x ↦ v (T x) := by
  let hmp : MeasurePreserving T (P θ) ((P θ).map T) := ⟨hT, rfl⟩
  let w : Lp ℝ 2 (P θ) := Lp.compMeasurePreserving T hmp v
  rw [hQ.fisherInfo_eq, hP.fisherInfo_eq, ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _),
    hP.norm_sq_eq_add_norm_sq_map hT hQ]
  have hzero_iff : ‖v‖ ^ 2 = ‖v‖ ^ 2 + ‖u - w‖ ^ 2 ↔ u = w :=
    ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
      fun h ↦ by rw [h]; simp⟩
  rw [hzero_iff, Lp.ext_iff]
  exact ⟨fun huw ↦ huw.trans (Lp.coeFn_compMeasurePreserving v hmp),
    fun hae ↦ hae.trans (Lp.coeFn_compMeasurePreserving v hmp).symm⟩

/-- Squared $L^2$ score-norm contraction through any Markov kernel $\kappa : \Omega \rightsquigarrow
\mathcal{Y}$. -/
theorem HasScoreAt.norm_score_comp_le {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {κ : Kernel Ω 𝒴} [IsMarkovKernel κ]
    {v : Lp ℝ 2 (κ ∘ₘ P θ)} (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v) :
    ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hb : ∀ (g : 𝒴 → ℝ), Measurable g → (∃ M : ℝ, ∀ y, |g y| ≤ M) →
      (∫ y, g y * v y ∂(κ ∘ₘ P θ)) ^ 2 ≤ (∫ y, g y ^ 2 ∂(κ ∘ₘ P θ)) * ‖u‖ ^ 2 := by
    intro g hg ⟨M, hgM⟩
    let Kg : Ω → ℝ := fun x ↦ ∫ y, g y ∂(κ x)
    have hKg_meas : Measurable Kg := (hg.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    have hKg_bdd : ∀ x : Ω, |Kg x| ≤ M := fun x ↦ by
      calc |∫ y, g y ∂(κ x)| ≤ ∫ y, |g y| ∂(κ x) := abs_integral_le_integral_abs
        _ ≤ ∫ _, M ∂(κ x) := integral_mono ((integrable_const M).mono' hg.aestronglyMeasurable
            (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hgM y))).abs
            (integrable_const M) hgM
        _ = M := by simp
    have hev : (fun t ↦ ∫ y, g y ∂(κ ∘ₘ P t)) =ᶠ[𝓝 θ] fun t ↦ ∫ x, Kg x ∂(P t) := by
      filter_upwards [hP.eventually_nhds_isProbabilityMeasure] with t ht
      have : IsProbabilityMeasure (P t) := ht
      exact Measure.integral_bind κ.aemeasurable ((integrable_const M).mono' hg.aestronglyMeasurable
        (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hgM y)))
    have hadj : ∫ y, g y * v y ∂(κ ∘ₘ P θ) = ∫ x, Kg x * u x ∂(P θ) :=
      (hQ.hasDerivAt_integral_of_bdd hg ⟨M, hgM⟩).unique
        ((hP.hasDerivAt_integral_of_bdd hKg_meas ⟨M, hKg_bdd⟩).congr_of_eventuallyEq hev)
    have hKg_lp : MemLp Kg 2 (P θ) := MemLp.of_bound hKg_meas.aestronglyMeasurable M
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hKg_bdd x))
    let wK : Lp ℝ 2 (P θ) := hKg_lp.toLp Kg
    have hinner : ∫ x, Kg x * u x ∂(P θ) = ⟪wK, u⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hKg_lp] with x hx
      dsimp only [wK, RCLike.inner_apply]; rw [hx, conj_trivial, mul_comm]
    have hcs : (∫ x, Kg x * u x ∂(P θ)) ^ 2 ≤ (∫ x, Kg x ^ 2 ∂(P θ)) * ‖u‖ ^ 2 := by
      rw [hinner, ← sq_abs ⟪wK, u⟫_ℝ]
      calc |⟪wK, u⟫_ℝ| ^ 2 ≤ (‖wK‖ * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm wK u) 2
        _ = (∫ x, Kg x ^ 2 ∂(P θ)) * ‖u‖ ^ 2 := by
            rw [mul_pow, ← Lp.integral_norm_sq_eq_norm_sq wK]; congr 1
            simp only [Real.norm_eq_abs, sq_abs]; refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp hKg_lp] with x hx using by dsimp only [wK]; rw [hx]
    have hjensen : ∀ x : Ω, Kg x ^ 2 ≤ ∫ y, g y ^ 2 ∂(κ x) := fun x ↦ by
      have hg_lp_x : MemLp g 2 (κ x) := MemLp.of_bound hg.aestronglyMeasurable M
        (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hgM y))
      have hv_nn : 0 ≤ variance g (κ x) := variance_nonneg g (κ x)
      rw [variance_eq_sub hg_lp_x] at hv_nn; exact sub_nonneg.mp hv_nn
    have hg2_int : Integrable (fun y ↦ g y ^ 2) (κ ∘ₘ P θ) :=
      (integrable_const (M ^ 2)).mono' (hg.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgM y) 2)
    have hKg2_le : ∫ x, Kg x ^ 2 ∂(P θ) ≤ ∫ y, g y ^ 2 ∂(κ ∘ₘ P θ) := by
      rw [Measure.integral_bind κ.aemeasurable hg2_int]
      exact integral_mono hKg_lp.integrable_sq
        (Measure.integrable_integral_bind κ.aemeasurable hg2_int) hjensen
    rw [hadj]; exact hcs.trans (mul_le_mul_of_nonneg_right hKg2_le (sq_nonneg _))
  have hv_meas : Measurable (v : 𝒴 → ℝ) := v.val.measurable
  have hlim_sq : Tendsto (fun n : ℕ ↦ ∫ y, truncNat v n y ^ 2 ∂(κ ∘ₘ P θ))
      atTop (𝓝 (‖v‖ ^ 2)) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq v]; simp only [Real.norm_eq_abs, sq_abs]
    simpa only [truncNat_mul_self_eq_sq, sq] using
      tendsto_integral_truncNat_mul hv_meas (Lp.memLp v) hv_meas (Lp.memLp v)
  have hineq_n : ∀ n : ℕ, (∫ y, truncNat v n y ^ 2 ∂(κ ∘ₘ P θ)) ^ 2 ≤
      (∫ y, truncNat v n y ^ 2 ∂(κ ∘ₘ P θ)) * ‖u‖ ^ 2 := fun n ↦ by
    simpa only [truncNat_mul_self_eq_sq] using
      hb (truncNat v n) (measurable_truncNat hv_meas n) ⟨n, abs_truncNat_le_nat v n⟩
  have hlim_ineq : (‖v‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 :=
    le_of_tendsto_of_tendsto (hlim_sq.pow 2) (hlim_sq.mul_const (‖u‖ ^ 2))
      (Eventually.of_forall hineq_n)
  rcases eq_or_lt_of_le (sq_nonneg ‖v‖) with hv0 | hv_pos
  · rw [← hv0]; exact sq_nonneg _
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hlim_ineq) hv_pos

/-- Data processing inequality for Fisher information through a Markov kernel
$\kappa : \Omega \rightsquigarrow \mathcal{Y}$: $I_{\kappa \circ P}(\theta) \le I_P(\theta)$
whenever both models admit parametric scores at $\theta$. -/
theorem HasScoreAt.fisherInfo_comp_le {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {κ : Kernel Ω 𝒴} [IsMarkovKernel κ]
    {v : Lp ℝ 2 (κ ∘ₘ P θ)} (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v) :
    fisherInfo (fun t ↦ κ ∘ₘ P t) θ ≤ fisherInfo P θ := by
  rw [hQ.fisherInfo_eq, hP.fisherInfo_eq]
  exact ENNReal.ofReal_le_ofReal (hP.norm_score_comp_le hQ)

/-- Local Blackwell sufficiency preserves Fisher information: if $\kappa \circ (T_\# P_t) = P_t$
for all $t$ near $\theta$ with Markov reconstruction kernel $\kappa$, then
$I_{T_\# P}(\theta) = I_P(\theta)$. -/
theorem HasScoreAt.fisherInfo_map_eq_of_comp_eventuallyEq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 ((P θ).map T)} (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v)
    {κ : Kernel 𝒴 Ω} [IsMarkovKernel κ] (hsuff : (fun t ↦ κ ∘ₘ ((P t).map T)) =ᶠ[𝓝 θ] P) :
    fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ := by
  have hθ : κ ∘ₘ ((P θ).map T) = P θ := hsuff.self_of_nhds
  refine le_antisymm (hP.fisherInfo_map_le hT hQ) ?_
  rw [← fisherInfo_congr_nhds hsuff]
  exact hQ.fisherInfo_comp_le ((hasScoreAt_congr_nhds hsuff.symm hθ.symm u).mp hP)

/-- Under local Blackwell sufficiency $\kappa \circ (T_\# P_t) = P_t$ near $\theta$, the score $u$
of $P$ factors through $T$ as $u = v \circ T$ $P_\theta$-almost everywhere. -/
theorem HasScoreAt.score_ae_eq_comp_of_comp_eventuallyEq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T)
    {v : Lp ℝ 2 ((P θ).map T)} (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v)
    {κ : Kernel 𝒴 Ω} [IsMarkovKernel κ] (hsuff : (fun t ↦ κ ∘ₘ ((P t).map T)) =ᶠ[𝓝 θ] P) :
    (u : Ω → ℝ) =ᵐ[P θ] fun x ↦ v (T x) :=
  (hP.fisherInfo_map_eq_iff hT hQ).mp (hP.fisherInfo_map_eq_of_comp_eventuallyEq hT hQ hsuff)

end DataProcessingAndSufficiency

end InformationTheory
