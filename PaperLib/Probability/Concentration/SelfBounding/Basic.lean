module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.SubGamma
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Duality
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Comparison
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Perturbation
public import TauCeti.MeasureTheory.Integral.Entropy.Han
public import TauCeti.MeasureTheory.Integral.Entropy.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Product
public import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy

import PaperLib.Probability.Concentration.EntropyMethod
import PaperLib.Probability.LogSobolev.Entropy
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Self-Bounding Functions and Exponential Concentration via the Entropy Method

This module develops Boucheron--Lugosi--Massart's (2000) general lower-tail and upper-tail
exponential concentration inequalities for self-bounding functions on finite product probability
spaces via functional entropy tensorization and logarithmic moment-generating differential
inequalities:

1. **Lower-tail exponential entropy inequality**: for a bounded nonnegative measurable function `Z`
   on `(∀ i, α i, Measure.pi P)` admitting measurable coordinate-wise leave-one-out approximations
   `Z_loo i` satisfying `0 ≤ Z x - Z_loo i x ≤ 1` and `∑ i, (Z x - Z_loo i x) ≤ a * Z x + b`,
   tensorizing `Measure.entropy_le_integral_entropyDefect` via `TauCeti.entropy_pi_le_sum_integral`
   and convexity of `bennettPhi` yields
   `(Measure.pi P).entropy (exp (-s * Z)) ≤ bennettPhi s * ∫ (a * Z + b) * exp (-s * Z)`.
2. **Log-MGF ODE and lower-tail concentration for `(1, b)`-self-bounding functions**:
   `log_integral_exp_neg_le_of_entropy_le` integrates the differential inequality for
   `log ∫ exp (-s * W)` to `-(1 - exp (-s)) * ∫ W`, yielding the sharp Gaussian-like lower-tail
   exponential bounds `measureReal_sub_integral_ge_le_exp_of_selfBounding` and
   `measureReal_lt_sub_integral_le_exp_of_selfBounding` with denominator `2 * (∫ Z + b)` and the
   `(1, 0)` specialization `measureReal_sub_integral_ge_le_exp_of_selfBounding_zero`.
3. **Sub-gamma MGF and upper-tail concentration for `(a, b)`-self-bounding functions**: combining
   `entropy_exp_le_sq_posPart_sub` with `0 ≤ Z (update x i y) - Z_loo i x` and
   `(max (Z x - Z (update x i y)) 0) ^ 2 ≤ Z x - Z_loo i x` yields the upper-tail entropy bound
   `entropy_exp_le_of_selfBounding`, the sub-gamma MGF bound
   `hasSubGammaMGF_sub_integral_of_selfBounding`, and the Bernstein-type upper-tail and quantile
   bounds `measureReal_ge_integral_add_le_exp_of_selfBounding`,
   `measureReal_gt_integral_add_le_exp_of_selfBounding`,
   `measureReal_ge_integral_add_le_exp_of_selfBounding_zero`, and
   `measureReal_gt_integral_add_quantile_le_of_selfBounding`.

## Main results

* `PaperLib.ProbabilityTheory.entropy_exp_neg_le_of_selfBounding`
* `PaperLib.ProbabilityTheory.log_integral_exp_neg_le_of_entropy_le`
* `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_exp_of_entropy_le`
* `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_exp_of_selfBounding`
* `PaperLib.ProbabilityTheory.measureReal_lt_sub_integral_le_exp_of_selfBounding`
* `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_exp_of_selfBounding_zero`
* `PaperLib.ProbabilityTheory.measureReal_lt_sub_integral_le_exp_of_selfBounding_zero`
* `PaperLib.ProbabilityTheory.entropy_exp_le_of_selfBounding`
* `PaperLib.ProbabilityTheory.hasSubGammaMGF_sub_integral_of_selfBounding`
* `PaperLib.ProbabilityTheory.measureReal_ge_integral_add_le_exp_of_selfBounding`
* `PaperLib.ProbabilityTheory.measureReal_gt_integral_add_le_exp_of_selfBounding`
* `PaperLib.ProbabilityTheory.measureReal_ge_integral_add_le_exp_of_selfBounding_zero`
* `PaperLib.ProbabilityTheory.measureReal_gt_integral_add_quantile_le_of_selfBounding`

## References

* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart,
  *A sharp concentration inequality with applications*,
  Random Structures and Algorithms 16 (2000), no. 3, 277--292.
  DOI: `10.1002/(SICI)1098-2418(200005)16:3<277::AID-RSA4>3.0.CO;2-1`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart,
  *On concentration of self-bounding functions*,
  Electronic Journal of Probability 14 (2009), 1884--1899.
  DOI: `10.1214/EJP.v14-690`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart,
  *Concentration Inequalities: A Nonasymptotic Theory of Independence*,
  Oxford University Press, 2013.
  DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
* Louigi Addario-Berry, Pat Morin, Ralph Neininger, *Patricia's Bad Distributions*,
  arXiv:2403.05269 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 0. Analytic and Integrability Helpers -/

section Helpers

private lemma bennettPhi_mul_le_mul_bennettPhi {s Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    bennettPhi (s * Δ) ≤ Δ * bennettPhi s := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ s) (sub_nonneg.mpr hΔ1) hΔ0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm Δ s] at hconv
  rw [bennettPhi_def, bennettPhi_def]
  nlinarith

private lemma integrable_exp_neg_and_mul_log {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} {M s : ℝ} (hs : 0 < s)
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ M) :
    let g : Ω → ℝ := fun ω ↦ Real.exp (-s * f ω)
    Integrable g μ ∧ Integrable (fun ω ↦ g ω * Real.log (g ω)) μ := by
  intro g
  have hg_meas : Measurable g := (hf_meas.const_mul (-s)).exp
  have hg_le_one : ∀ ω, g ω ≤ 1 := fun ω ↦ Real.exp_le_one_iff.mpr (by nlinarith [hf_nn ω])
  refine ⟨Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hg_le_one ω), ?_⟩
  rw [show (fun ω ↦ g ω * Real.log (g ω)) = fun ω ↦ (-s) * (f ω * g ω) from
    funext fun ω ↦ by dsimp only [g]; rw [Real.log_exp]; ring]
  exact (Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
    change ‖f ω * g ω‖ ≤ M
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn ω) (Real.exp_nonneg _))]
    calc f ω * g ω ≤ f ω * 1 := mul_le_mul_of_nonneg_left (hg_le_one ω) (hf_nn ω)
      _ ≤ M := by linarith [hf_le ω])).const_mul (-s)

private lemma integrable_exp_mul_and_mul_log {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} {M lam : ℝ} (hlam : 0 ≤ lam)
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ M) :
    let g : Ω → ℝ := fun ω ↦ Real.exp (lam * f ω)
    Integrable g μ ∧ Integrable (fun ω ↦ g ω * Real.log (g ω)) μ := by
  intro g
  have hg_meas : Measurable g := (hf_meas.const_mul lam).exp
  have hg_le : ∀ ω, g ω ≤ Real.exp (lam * M) := fun ω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf_le ω) hlam)
  refine ⟨Integrable.of_bound hg_meas.aestronglyMeasurable (Real.exp (lam * M))
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hg_le ω), ?_⟩
  rw [show (fun ω ↦ g ω * Real.log (g ω)) = fun ω ↦ lam * (f ω * g ω) from
    funext fun ω ↦ by dsimp only [g]; rw [Real.log_exp]; ring]
  have hM0 : 0 ≤ M := by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
    exact (hf_nn ω₀).trans (hf_le ω₀)
  exact (Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable
    (M * Real.exp (lam * M)) (ae_of_all _ fun ω ↦ by
      change ‖f ω * g ω‖ ≤ M * Real.exp (lam * M)
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn ω) (Real.exp_nonneg _))]
      exact mul_le_mul (hf_le ω) (hg_le ω) (Real.exp_nonneg _) hM0)).const_mul lam

private lemma exp_neg_add_sub_one_le_sq_div_two {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) + s - 1 ≤ s ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) + u - 1)
  have hd : ∀ u : ℝ, HasDerivAt g (u + Real.exp (-u) - 1) u := fun u ↦ by
    have h1d : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      simpa using ((hasDerivAt_id u).pow 2).div_const 2
    have h2d : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) + x - 1) (-Real.exp (-u) + 1) u :=
      ((by simpa using (hasDerivAt_id u).neg.exp :
        HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u).add
        (hasDerivAt_id u)).sub_const 1
    exact (h1d.sub h2d).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ by rw [(hd u).deriv]; linarith [Real.add_one_le_exp (-u)])
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
  dsimp only [g] at h0
  norm_num at h0
  linarith

end Helpers

/-! ### 1. Lower-Tail Entropy Inequality for Self-Bounding Functions -/

section LowerTailEntropy

private lemma integral_entropy_update_exp_neg_le_selfBounding {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : (∀ i, α i) → ℝ} {M s : ℝ} (i : ι)
    (hs : 0 < s) (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : Measurable Z_loo) (hloo_upd : ∀ x y, Z_loo (Function.update x i y) = Z_loo x)
    (hdiff : ∀ x, 0 ≤ Z x - Z_loo x ∧ Z x - Z_loo x ≤ 1) :
    ∫ x, (P i).entropy (fun y ↦ Real.exp (-s * Z (Function.update x i y))) ∂(Measure.pi P) ≤
      bennettPhi s * ∫ x, (Z x - Z_loo x) * Real.exp (-s * Z x) ∂(Measure.pi P) := by
  let μ := Measure.pi P
  let g : (∀ j, α j) → ℝ := fun x ↦ Real.exp (-s * Z x)
  let Δ : (∀ j, α j) → ℝ := fun x ↦ Z x - Z_loo x
  have hg_meas : Measurable g := (hZ.const_mul (-s)).exp
  have hg_le_one : ∀ x, g x ≤ 1 := fun x ↦ Real.exp_le_one_iff.mpr (by nlinarith [hZ_nn x])
  obtain ⟨hg_int, hglog_int⟩ := integrable_exp_neg_and_mul_log μ hs hZ hZ_nn hZ_le
  have hterm_int : Integrable (fun x ↦ Δ x * g x) μ :=
    Integrable.of_bound ((hZ.sub hloo_meas).mul hg_meas).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        change ‖Δ x * g x‖ ≤ 1
        rw [Real.norm_of_nonneg (mul_nonneg (hdiff x).1 (Real.exp_nonneg _))]
        calc Δ x * g x ≤ 1 * 1 :=
              mul_le_mul (hdiff x).2 (hg_le_one x) (Real.exp_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have hlhs_int :=
    (TauCeti.integrable_entropyAlong P hg_int.aestronglyMeasurable hglog_int i).congr
      (ae_of_all _ fun x ↦ TauCeti.entropyAlong_def P _ i x)
  let H : (∀ j, α j) × α i → ℝ :=
    fun p ↦ Δ (Function.update p.1 i p.2) * g (Function.update p.1 i p.2)
  have hmp := TauCeti.measurePreserving_update_prod_pi P i
  have hH_int : Integrable H (μ.prod (P i)) := hmp.integrable_comp_of_integrable hterm_int
  have hpt : ∀ x, (P i).entropy (fun y ↦ g (Function.update x i y)) ≤
      bennettPhi s * ∫ y, H (x, y) ∂(P i) := fun x ↦ by
    obtain ⟨hgy_int, hgylog_int⟩ := integrable_exp_neg_and_mul_log (P i) hs
      (f := fun y ↦ Z (Function.update x i y)) (hZ.comp (measurable_update x))
      (fun y ↦ hZ_nn (Function.update x i y)) (fun y ↦ hZ_le (Function.update x i y))
    have hdef_le := Measure.entropy_le_integral_entropyDefect (μ := P i)
      (g := fun y ↦ g (Function.update x i y))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hgy_int hgylog_int
      (t := Real.exp (-s * Z_loo x)) (Real.exp_pos _)
    have hHy_int : Integrable (fun y ↦ H (x, y)) (P i) :=
      Integrable.of_bound
        ((((hZ.sub hloo_meas).mul hg_meas).comp (measurable_update x)).aestronglyMeasurable) 1
        (ae_of_all _ fun y ↦ by
          change ‖Δ (Function.update x i y) * g (Function.update x i y)‖ ≤ 1
          rw [Real.norm_of_nonneg (mul_nonneg (hdiff _).1 (Real.exp_nonneg _))]
          calc Δ (Function.update x i y) * g (Function.update x i y)
              ≤ 1 * 1 := mul_le_mul (hdiff _).2 (hg_le_one _) (Real.exp_nonneg _) zero_le_one
            _ = 1 := one_mul 1)
    refine hdef_le.trans ((integral_mono (Measure.integrable_entropyDefect hgy_int hgylog_int _)
      (hHy_int.const_mul _) fun y ↦ ?_).trans_eq (integral_const_mul _ _))
    set u := Function.update x i y
    have hdef_eq : entropyDefect (Real.exp (-s * Z_loo x)) (g u) =
        g u * bennettPhi (s * Δ u) := by
      rw [entropyDefect_apply, bennettPhi_def]
      dsimp only [g, Δ]
      rw [Real.log_exp, Real.log_exp, ← hloo_upd x y]
      have hexp : Real.exp (-s * Z u) * Real.exp (s * (Z u - Z_loo u)) =
          Real.exp (-s * Z_loo u) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [hdef_eq]
    calc g u * bennettPhi (s * Δ u)
        ≤ g u * (Δ u * bennettPhi s) :=
          mul_le_mul_of_nonneg_left
            (bennettPhi_mul_le_mul_bennettPhi (hdiff u).1 (hdiff u).2)
            (Real.exp_nonneg _)
      _ = bennettPhi s * H (x, y) := by dsimp only [H, u]; ring
  have hrhs_eq : ∫ x, (∫ y, H (x, y) ∂(P i)) ∂μ = ∫ x, Δ x * g x ∂μ :=
    TauCeti.integral_integral_update_pi P i hterm_int
  calc ∫ x, (P i).entropy (fun y ↦ g (Function.update x i y)) ∂μ
      ≤ ∫ x, bennettPhi s * (∫ y, H (x, y) ∂(P i)) ∂μ :=
        integral_mono hlhs_int (hH_int.integral_prod_left.const_mul _) hpt
    _ = bennettPhi s * ∫ x, Δ x * g x ∂μ := by rw [integral_const_mul, hrhs_eq]

/-- **Self-bounding exponential entropy inequality for negative tilts**: if `Z` is bounded,
nonnegative, and measurable on `(∀ i, α i, Measure.pi P)` and admits measurable coordinate-wise
leave-one-out approximations `Z_loo i` satisfying `0 ≤ Z x - Z_loo i x ≤ 1` and
`∑ i, (Z x - Z_loo i x) ≤ a * Z x + b`, then for every `s > 0`,
`(Measure.pi P).entropy (fun x ↦ Real.exp (-s * Z x)) ≤
  bennettPhi s * ∫ x, (a * Z x + b) * Real.exp (-s * Z x) ∂(Measure.pi P)`. -/
theorem entropy_exp_neg_le_of_selfBounding
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b s : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (hs : 0 < s) :
    (Measure.pi P).entropy (fun x ↦ Real.exp (-s * Z x)) ≤
      bennettPhi s * ∫ x, (a * Z x + b) * Real.exp (-s * Z x) ∂(Measure.pi P) := by
  let μ := Measure.pi P
  let g : (∀ j, α j) → ℝ := fun x ↦ Real.exp (-s * Z x)
  have hg_meas : Measurable g := (hZ.const_mul (-s)).exp
  have hg_le_one : ∀ x, g x ≤ 1 := fun x ↦ Real.exp_le_one_iff.mpr (by nlinarith [hZ_nn x])
  obtain ⟨hg_int, hglog_int⟩ := integrable_exp_neg_and_mul_log μ hs hZ hZ_nn hZ_le
  have hterm_int : ∀ i : ι, Integrable (fun x ↦ (Z x - Z_loo i x) * g x) μ := fun i ↦
    Integrable.of_bound (((hZ.sub (hloo_meas i)).mul hg_meas).aestronglyMeasurable) 1
      (ae_of_all _ fun x ↦ by
        change ‖(Z x - Z_loo i x) * g x‖ ≤ 1
        rw [Real.norm_of_nonneg (mul_nonneg (hdiff i x).1 (Real.exp_nonneg _))]
        calc (Z x - Z_loo i x) * g x ≤ 1 * 1 :=
              mul_le_mul (hdiff i x).2 (hg_le_one x) (Real.exp_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have hM0 : 0 ≤ M := by
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    exact (hZ_nn x₀).trans (hZ_le x₀)
  have hrhs_int : Integrable (fun x ↦ (a * Z x + b) * g x) μ :=
    Integrable.of_bound
      ((((hZ.const_mul a).add measurable_const).mul hg_meas).aestronglyMeasurable)
      (|a| * M + |b|) (ae_of_all _ fun x ↦ by
        have hnn : 0 ≤ a * Z x + b :=
          (Finset.sum_nonneg fun i _ ↦ (hdiff i x).1).trans (hsum x)
        rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_nonneg _))]
        have h1 : a * Z x + b ≤ |a| * M + |b| := by
          have haZ : a * Z x ≤ |a| * M := by
            calc a * Z x ≤ |a * Z x| := le_abs_self _
              _ = |a| * Z x := by rw [abs_mul, abs_of_nonneg (hZ_nn x)]
              _ ≤ |a| * M := mul_le_mul_of_nonneg_left (hZ_le x) (abs_nonneg _)
          linarith [le_abs_self b]
        exact (mul_le_mul h1 (hg_le_one x) (Real.exp_nonneg _)
          (add_nonneg (mul_nonneg (abs_nonneg _) hM0) (abs_nonneg _))).trans_eq (mul_one _))
  have hslice_le : ∀ i : ι,
      ∫ x, (P i).entropy (fun y ↦ g (Function.update x i y)) ∂μ ≤
        bennettPhi s * ∫ x, (Z x - Z_loo i x) * g x ∂μ := fun i ↦
    integral_entropy_update_exp_neg_le_selfBounding P i hs hZ hZ_nn hZ_le
      (hloo_meas i) (hloo_upd i) (hdiff i)
  calc μ.entropy g
      ≤ ∑ i : ι, ∫ x, (P i).entropy (fun y ↦ g (Function.update x i y)) ∂μ :=
        (TauCeti.entropy_pi_le_sum_integral P (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          hg_int.aestronglyMeasurable hglog_int).trans_eq
          (by simp only [TauCeti.entropyAlong_def, g, μ])
    _ ≤ ∑ i : ι, bennettPhi s * ∫ x, (Z x - Z_loo i x) * g x ∂μ :=
        Finset.sum_le_sum fun i _ ↦ hslice_le i
    _ = bennettPhi s * ∫ x, ∑ i : ι, (Z x - Z_loo i x) * g x ∂μ := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun i _ ↦ hterm_int i]
    _ ≤ bennettPhi s * ∫ x, (a * Z x + b) * g x ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono
          (integrable_finsetSum _ fun i _ ↦ hterm_int i) hrhs_int fun x ↦ ?_)
          (bennettPhi_nonneg s)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hsum x) (Real.exp_nonneg _)

end LowerTailEntropy

/-! ### 2. Log-MGF Differential Inequality and Lower-Tail Concentration -/

section LowerTailConcentration

/-- **Self-bounding logarithmic MGF differential inequality**: if a bounded nonnegative measurable
function `W : Ω → ℝ` on a probability space `(Ω, P)` satisfies
`P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤ bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P`
for all `s > 0`, then for every `s ≥ 0`,
`Real.log (∫ ω, Real.exp (-s * W ω) ∂P) ≤ -(1 - Real.exp (-s)) * ∫ ω, W ω ∂P`. -/
theorem log_integral_exp_neg_le_of_entropy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M : ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_le : ∀ ω, W ω ≤ M)
    (hent : ∀ s : ℝ, 0 < s →
      P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤
        bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P)
    {s : ℝ} (hs : 0 ≤ s) :
    Real.log (∫ ω, Real.exp (-s * W ω) ∂P) ≤ -(1 - Real.exp (-s)) * ∫ ω, W ω ∂P := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  have hE_int : ∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * (-W ω))) P := fun u ↦
    integrable_exp_mul_of_mem_Icc (a := -M) (b := 0) (X := fun ω ↦ -W ω)
      hW_meas.neg.aemeasurable
      (ae_of_all _ fun ω ↦ ⟨by linarith [hW_le ω], by linarith [hW_nn ω]⟩)
  let φ : ℝ → ℝ := fun u ↦ ∫ ω, Real.exp (-u * W ω) ∂P
  let F : ℝ → ℝ := fun u ↦ Real.log (φ u)
  have hφ_eq : ∀ u : ℝ, φ u = mgf (fun ω ↦ -W ω) P u := fun u ↦ by
    dsimp only [φ, mgf]; congr 1; ext ω; congr 1; ring
  have hφ_pos : ∀ u : ℝ, 0 < φ u := fun u ↦ by
    rw [hφ_eq]; exact integral_exp_pos (hE_int u)
  have hF_deriv : ∀ u : ℝ,
      HasDerivAt F (-(∫ ω, W ω * Real.exp (-u * W ω) ∂P) / φ u) u := by
    intro u
    have hmem : u ∈ interior (integrableExpSet (fun ω ↦ -W ω) P) := by
      have huniv : integrableExpSet (fun ω ↦ -W ω) P = Set.univ := by
        ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]; exact hE_int t
      rw [huniv, interior_univ]; trivial
    have hd := (hasDerivAt_mgf hmem).log (by rw [← hφ_eq]; exact (hφ_pos u).ne')
    have hfn : (fun t ↦ Real.log (mgf (fun ω ↦ -W ω) P t)) = F :=
      funext fun t ↦ by dsimp only [F]; rw [hφ_eq]
    rw [hfn, ← hφ_eq] at hd
    have hnum : ∫ ω, (-W ω) * Real.exp (u * (-W ω)) ∂P =
        -(∫ ω, W ω * Real.exp (-u * W ω) ∂P) := by
      rw [← integral_neg]; congr 1; ext ω; ring_nf
    rwa [hnum] at hd
  let h : ℝ → ℝ := fun u ↦ F u / (1 - Real.exp (-u))
  have h1e_pos : ∀ u : ℝ, 0 < u → 0 < 1 - Real.exp (-u) := fun u hu ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have hden_deriv : ∀ u : ℝ,
      HasDerivAt (fun t ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    simpa only [neg_neg] using h1.const_sub 1
  have hh_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt h
        (((-(∫ ω, W ω * Real.exp (-u * W ω) ∂P) / φ u) * (1 - Real.exp (-u)) -
          F u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u := fun u hu ↦
    (hF_deriv u).div (hden_deriv u) (h1e_pos u hu).ne'
  have hh_deriv_nonpos : ∀ u ∈ Ioi (0 : ℝ), deriv h u ≤ 0 := fun u hu ↦ by
    rw [(hh_deriv u hu).deriv]
    have hent_u := hent u hu
    rw [Measure.entropy_def] at hent_u
    simp_rw [show ∀ ω, Real.exp (-u * W ω) * Real.log (Real.exp (-u * W ω)) =
      (-u) * (W ω * Real.exp (-u * W ω)) from fun ω ↦ by rw [Real.log_exp]; ring,
      integral_const_mul] at hent_u
    set I : ℝ := ∫ ω, W ω * Real.exp (-u * W ω) ∂P
    have hstep : (-I * (Real.exp u - 1)) - φ u * F u ≤ 0 := by
      rw [bennettPhi_def] at hent_u; linarith
    have hrew : (-(I / φ u) * (1 - Real.exp (-u)) - F u * Real.exp (-u)) /
          (1 - Real.exp (-u)) ^ 2 =
        Real.exp (-u) * (-I * (Real.exp u - 1) - φ u * F u) /
          (φ u * (1 - Real.exp (-u)) ^ 2) := by
      have hexp : Real.exp (-u) * (Real.exp u - 1) = 1 - Real.exp (-u) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have h1 : Real.exp (-u) * (-I * (Real.exp u - 1) - φ u * F u) =
          -I * (1 - Real.exp (-u)) - φ u * F u * Real.exp (-u) := by
        calc Real.exp (-u) * (-I * (Real.exp u - 1) - φ u * F u)
            = -I * (Real.exp (-u) * (Real.exp u - 1)) - φ u * F u * Real.exp (-u) := by ring
          _ = -I * (1 - Real.exp (-u)) - φ u * F u * Real.exp (-u) := by rw [hexp]
      rw [h1]; field_simp [(hφ_pos u).ne', (h1e_pos u hu).ne']
    rw [neg_div, hrew]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hstep)
      (mul_nonneg (hφ_pos u).le (sq_nonneg _))
  have hh_anti : AntitoneOn h (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ hh_deriv_nonpos u (interior_subset hu))
  have hF0 : F 0 = 0 := by simp [F, φ]
  have hF_d0 : HasDerivAt F (-(∫ ω, W ω ∂P)) 0 := by simpa [φ] using hF_deriv 0
  have hF_div : Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) :=
    ((hasDerivAt_iff_tendsto_slope.mp hF_d0).mono_left (nhdsWithin_mono (0 : ℝ)
      fun _ hu ↦ ne_of_gt hu)).congr fun u ↦ by simp [slope_def_field, hF0]
  have hden_div : Tendsto (fun u ↦ (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa using hden_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hu ↦ ne_of_gt hu)).congr
      fun u ↦ by simp [slope_def_field]
  have hh_tend : Tendsto h (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) := by
    have hq := hF_div.div hden_div one_ne_zero
    rw [div_one] at hq
    refine hq.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_)
    change (F u / u) / ((1 - Real.exp (-u)) / u) = F u / (1 - Real.exp (-u))
    field_simp [hu.ne']
  have hhs_le : h s ≤ -(∫ ω, W ω ∂P) := ge_of_tendsto hh_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu ↦ hh_anti hu.1 hs_pos hu.2.le
  have hmul := mul_le_mul_of_nonneg_right hhs_le (h1e_pos s hs_pos).le
  dsimp only [h] at hmul
  rw [div_mul_cancel₀ _ (h1e_pos s hs_pos).ne'] at hmul
  linarith

/-- **Lower-tail concentration from the self-bounding entropy inequality**: if a bounded
nonnegative measurable function `W : Ω → ℝ` on a probability space `(Ω, P)` satisfies
`P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤ bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P`
for all `s > 0`, then for every `t ≥ 0`,
`P.real {ω | W ω ≤ ∫ y, W y ∂P - t} ≤ Real.exp (-(t ^ 2) / (2 * ∫ y, W y ∂P))`. -/
theorem measureReal_sub_integral_ge_le_exp_of_entropy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M t : ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_le : ∀ ω, W ω ≤ M)
    (hent : ∀ s : ℝ, 0 < s →
      P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤
        bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P)
    (ht : 0 ≤ t) :
    P.real {ω | W ω ≤ ∫ y, W y ∂P - t} ≤ Real.exp (-(t ^ 2) / (2 * ∫ y, W y ∂P)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact measureReal_le_one
  set m : ℝ := ∫ y, W y ∂P
  have hm_nn : 0 ≤ m := integral_nonneg hW_nn
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hempty : {ω | W ω ≤ m - t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, ← hm0, zero_sub]
      linarith [hW_nn ω]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  set s : ℝ := t / m
  have hs : 0 ≤ s := div_nonneg ht_pos.le hm_pos.le
  have hsub : {ω | W ω ≤ m - t} = {ω | t ≤ m - W ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hint_exp : Integrable (fun ω ↦ Real.exp (s * (m - W ω))) P :=
    integrable_exp_mul_of_mem_Icc (a := m - M) (b := m)
      (measurable_const.sub hW_meas).aemeasurable
      (ae_of_all _ fun ω ↦ ⟨by linarith [hW_le ω], by linarith [hW_nn ω]⟩)
  have hint_neg : Integrable (fun ω ↦ Real.exp (-s * W ω)) P :=
    integrable_exp_mul_of_mem_Icc (a := 0) (b := M) (t := -s) hW_meas.aemeasurable
      (ae_of_all _ fun ω ↦ ⟨hW_nn ω, hW_le ω⟩)
  have hE_pos : 0 < ∫ ω, Real.exp (-s * W ω) ∂P := integral_exp_pos hint_neg
  have hlog := log_integral_exp_neg_le_of_entropy_le hW_meas hW_nn hW_le hent hs
  have hmgf_le : mgf (fun ω ↦ m - W ω) P s ≤ Real.exp (s ^ 2 * m / 2) := by
    have h1 : ∫ ω, Real.exp (-s * W ω) ∂P ≤ Real.exp (-(1 - Real.exp (-s)) * m) := by
      rw [← Real.exp_log hE_pos]
      exact Real.exp_le_exp.mpr hlog
    have hquad := exp_neg_add_sub_one_le_sq_div_two hs
    have heq : mgf (fun ω ↦ m - W ω) P s =
        Real.exp (s * m) * ∫ ω, Real.exp (-s * W ω) ∂P := by
      rw [mgf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    calc Real.exp (s * m) * ∫ ω, Real.exp (-s * W ω) ∂P
        ≤ Real.exp (s * m) * Real.exp (-(1 - Real.exp (-s)) * m) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = Real.exp ((Real.exp (-s) + s - 1) * m) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (s ^ 2 * m / 2) := Real.exp_le_exp.mpr (by nlinarith)
  rw [hsub]
  calc P.real {ω | t ≤ m - W ω}
      ≤ Real.exp (-s * t) * mgf (fun ω ↦ m - W ω) P s :=
        measure_ge_le_exp_mul_mgf t hs hint_exp
    _ ≤ Real.exp (-s * t) * Real.exp (s ^ 2 * m / 2) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
    _ = Real.exp (-(t ^ 2) / (2 * m)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [s]
        field_simp [hm_pos.ne']
        ring

/-- **Boucheron--Lugosi--Massart lower-tail concentration for `(1, b)`-self-bounding functions**:
if `Z : (∀ i, α i) → ℝ` is bounded, nonnegative, and measurable on `Measure.pi P` and admits
measurable coordinate-wise leave-one-out approximations `Z_loo i` satisfying
`0 ≤ Z x - Z_loo i x ≤ 1` and `∑ i, (Z x - Z_loo i x) ≤ Z x + b` with `0 ≤ b`, then for every
`t ≥ 0`,
`(Measure.pi P).real {x | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} ≤
  Real.exp (-(t ^ 2) / (2 * (∫ y, Z y ∂(Measure.pi P) + b)))`. -/
theorem measureReal_sub_integral_ge_le_exp_of_selfBounding
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M b t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ Z x + b)
    (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (∫ y, Z y ∂(Measure.pi P) + b))) := by
  let μ := Measure.pi P
  let W : (∀ i, α i) → ℝ := fun x ↦ Z x + b
  have hW_meas : Measurable W := hZ.add measurable_const
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ add_nonneg (hZ_nn x) hb
  have hW_le : ∀ x, W x ≤ M + b := fun x ↦ add_le_add (hZ_le x) le_rfl
  have hZ_int : Integrable Z μ :=
    Integrable.of_bound hZ.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hZ_nn x)]; exact hZ_le x)
  have hW_mean : ∫ y, W y ∂μ = ∫ y, Z y ∂μ + b := by
    dsimp only [W]
    rw [integral_add hZ_int (integrable_const b), integral_const, probReal_univ, one_smul]
  have hent_W : ∀ s : ℝ, 0 < s →
      μ.entropy (fun x ↦ Real.exp (-s * W x)) ≤
        bennettPhi s * ∫ x, W x * Real.exp (-s * W x) ∂μ := fun s hs ↦ by
    obtain ⟨hg_int, hglog_int⟩ := integrable_exp_neg_and_mul_log μ hs hZ hZ_nn hZ_le
    have hscale : (fun x ↦ Real.exp (-s * W x)) =
        fun x ↦ Real.exp (-s * b) * Real.exp (-s * Z x) := funext fun x ↦ by
      dsimp only [W]; rw [← Real.exp_add]; congr 1; ring
    have hent_Z := entropy_exp_neg_le_of_selfBounding P (a := 1) (b := b)
      hZ hZ_nn hZ_le hloo_meas hloo_upd hdiff
      (fun x ↦ by simpa only [one_mul] using hsum x) hs
    rw [hscale, Measure.entropy_const_mul μ (Real.exp (-s * b)) _ hg_int hglog_int]
    calc Real.exp (-s * b) * μ.entropy (fun x ↦ Real.exp (-s * Z x))
        ≤ Real.exp (-s * b) *
            (bennettPhi s * ∫ x, (1 * Z x + b) * Real.exp (-s * Z x) ∂μ) :=
          mul_le_mul_of_nonneg_left hent_Z (Real.exp_pos _).le
      _ = bennettPhi s *
            (Real.exp (-s * b) * ∫ x, W x * Real.exp (-s * Z x) ∂μ) := by
          simp only [one_mul, W]; ring
      _ = bennettPhi s * ∫ x, W x * Real.exp (-s * W x) ∂μ := by
          rw [← integral_const_mul]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only [W]
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have htail := measureReal_sub_integral_ge_le_exp_of_entropy_le
    hW_meas hW_nn hW_le hent_W ht
  have hset : {x | Z x ≤ ∫ y, Z y ∂μ - t} = {x | W x ≤ ∫ y, W y ∂μ - t} := by
    ext x
    simp only [Set.mem_ofPred_eq, hW_mean, W]
    constructor <;> intro h <;> linarith
  rw [hset, ← hW_mean]
  exact htail

/-- **Strict lower-tail concentration for `(1, b)`-self-bounding functions**: under the hypotheses
of `measureReal_sub_integral_ge_le_exp_of_selfBounding`,
`(Measure.pi P).real {x | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ≤
  Real.exp (-(t ^ 2) / (2 * (∫ y, Z y ∂(Measure.pi P) + b)))`. -/
theorem measureReal_lt_sub_integral_le_exp_of_selfBounding
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M b t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ Z x + b)
    (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (∫ y, Z y ∂(Measure.pi P) + b))) := by
  have hsub : {x : ∀ i, α i | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ⊆
      {x : ∀ i, α i | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (measureReal_sub_integral_ge_le_exp_of_selfBounding P hZ hZ_nn hZ_le
      hloo_meas hloo_upd hdiff hsum hb ht)

/-- **Lower-tail concentration for `(1, 0)`-self-bounding functions**: specialization of
`measureReal_sub_integral_ge_le_exp_of_selfBounding` at `b = 0`. -/
theorem measureReal_sub_integral_ge_le_exp_of_selfBounding_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ Z x)
    (ht : 0 ≤ t) :
    (Measure.pi P).real {x | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} ≤
      Real.exp (-(t ^ 2) / (2 * ∫ y, Z y ∂(Measure.pi P))) := by
  simpa only [add_zero] using measureReal_sub_integral_ge_le_exp_of_selfBounding
    P hZ hZ_nn hZ_le hloo_meas hloo_upd hdiff (b := 0)
    (fun x ↦ by simpa only [add_zero] using hsum x) le_rfl ht

/-- **Strict lower-tail concentration for `(1, 0)`-self-bounding functions**: specialization of
`measureReal_lt_sub_integral_le_exp_of_selfBounding` at `b = 0`. -/
theorem measureReal_lt_sub_integral_le_exp_of_selfBounding_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ Z x)
    (ht : 0 ≤ t) :
    (Measure.pi P).real {x | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ≤
      Real.exp (-(t ^ 2) / (2 * ∫ y, Z y ∂(Measure.pi P))) := by
  have hsub : {x : ∀ i, α i | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ⊆
      {x : ∀ i, α i | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (measureReal_sub_integral_ge_le_exp_of_selfBounding_zero P hZ hZ_nn hZ_le
      hloo_meas hloo_upd hdiff hsum ht)

end LowerTailConcentration

/-! ### 3. Sub-Gamma MGF and Upper-Tail Concentration for `(a, b)`-Self-Bounding Functions -/

section UpperTailConcentration

private lemma posPart_sub_update_sq_le_selfBounding {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ}
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (i : ι) (x : ∀ j, α j) (y : α i) :
    (max (Z x - Z (Function.update x i y)) 0) ^ 2 ≤ Z x - Z_loo i x := by
  have hy_nn : 0 ≤ Z (Function.update x i y) - Z_loo i x := by
    rw [← hloo_upd i x y]
    exact (hdiff i (Function.update x i y)).1
  have hle_diff : Z x - Z (Function.update x i y) ≤ Z x - Z_loo i x := by linarith
  have hmax_le : max (Z x - Z (Function.update x i y)) 0 ≤ Z x - Z_loo i x :=
    max_le hle_diff (hdiff i x).1
  have hmax_le_one : max (Z x - Z (Function.update x i y)) 0 ≤ 1 :=
    hmax_le.trans (hdiff i x).2
  have hmax_nn : 0 ≤ max (Z x - Z (Function.update x i y)) 0 := le_max_right _ _
  calc (max (Z x - Z (Function.update x i y)) 0) ^ 2
      = max (Z x - Z (Function.update x i y)) 0 * max (Z x - Z (Function.update x i y)) 0 := sq _
    _ ≤ max (Z x - Z (Function.update x i y)) 0 * 1 :=
        mul_le_mul_of_nonneg_left hmax_le_one hmax_nn
    _ = max (Z x - Z (Function.update x i y)) 0 := mul_one _
    _ ≤ Z x - Z_loo i x := hmax_le

/-- **Positive-tilt exponential entropy inequality for `(a, b)`-self-bounding functions**:
if `Z` is bounded, nonnegative, and measurable on `(∀ i, α i, Measure.pi P)` and admits
coordinate-wise leave-one-out approximations `Z_loo i` satisfying
`Z_loo i (Function.update x i y) = Z_loo i x`, `0 ≤ Z x - Z_loo i x ≤ 1`, and
`∑ i, (Z x - Z_loo i x) ≤ a * Z x + b`, then for every `lam ≥ 0`,
`(Measure.pi P).entropy (fun x ↦ Real.exp (lam * Z x)) ≤
  lam ^ 2 * ∫ x, Real.exp (lam * Z x) * (a * Z x + b) ∂(Measure.pi P)`. -/
theorem entropy_exp_le_of_selfBounding
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b lam : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (hlam : 0 ≤ lam) :
    (Measure.pi P).entropy (fun x ↦ Real.exp (lam * Z x)) ≤
      lam ^ 2 * ∫ x, Real.exp (lam * Z x) * (a * Z x + b) ∂(Measure.pi P) := by
  let μ := Measure.pi P
  let E : (∀ j, α j) → ℝ := fun x ↦ Real.exp (lam * Z x)
  have hE_meas : Measurable E := (hZ.const_mul lam).exp
  have hE_le : ∀ x, E x ≤ Real.exp (lam * M) := fun x ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZ_le x) hlam)
  have hZ_abs : ∀ x, |Z x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hZ_nn x)]; exact hZ_le x
  obtain ⟨hE_int, hElog_int⟩ := integrable_exp_mul_and_mul_log μ hlam hZ hZ_nn hZ_le
  have hterm_int : ∀ i : ι, Integrable (fun x ↦ E x *
      (∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂(P i))) μ := fun i ↦ by
    have hker : Measurable fun p : (∀ j, α j) × α i ↦
        (max (Z p.1 - Z (Function.update p.1 i p.2)) 0) ^ 2 :=
      (((hZ.comp measurable_fst).sub
        (hZ.comp (measurable_update' (a := i)))).max measurable_const).pow_const 2
    refine Integrable.of_bound (hE_meas.stronglyMeasurable.mul
        (hker.stronglyMeasurable.integral_prod_right' (ν := P i))).aestronglyMeasurable
      (Real.exp (lam * M) * 1) (ae_of_all _ fun x ↦ ?_)
    have h0 : 0 ≤ ∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂(P i) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h0)]
    have hpt : ∀ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ≤ 1 := fun y ↦
      (posPart_sub_update_sq_le_selfBounding hloo_upd hdiff i x y).trans (hdiff i x).2
    have hi : Integrable (fun y ↦ (max (Z x - Z (Function.update x i y)) 0) ^ 2) (P i) :=
      Integrable.of_bound (((measurable_const.sub (hZ.comp (measurable_update x))).max
          measurable_const).pow_const 2).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
    exact mul_le_mul (hE_le x) (by simpa using integral_mono hi (integrable_const 1) hpt)
      h0 (Real.exp_nonneg _)
  have hslice_le : ∀ i : ι,
      ∫ x, (P i).entropy (fun y ↦ E (Function.update x i y)) ∂μ ≤
        lam ^ 2 * ∫ x, E x *
          (∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂(P i)) ∂μ := fun i ↦ by
    have hlhs_int :=
      (TauCeti.integrable_entropyAlong P hE_int.aestronglyMeasurable hElog_int i).congr
        (ae_of_all _ fun x ↦ TauCeti.entropyAlong_def P _ i x)
    let hfn : (∀ j, α j) → ℝ := fun x ↦
      E x * (∫ y', (max (Z x - Z (Function.update x i y')) 0) ^ 2 ∂(P i))
    let H : (∀ j, α j) × α i → ℝ := fun p ↦ hfn (Function.update p.1 i p.2)
    have hmp := TauCeti.measurePreserving_update_prod_pi P i
    have hH_int : Integrable H (μ.prod (P i)) := hmp.integrable_comp_of_integrable (hterm_int i)
    have hpt : ∀ x, (P i).entropy (fun y ↦ E (Function.update x i y)) ≤
        lam ^ 2 * ∫ y, H (x, y) ∂(P i) := fun x ↦ by
      simpa only [H, hfn, Function.update_idem] using entropy_exp_le_sq_posPart_sub (μ := P i)
        (Z := fun y ↦ Z (Function.update x i y)) (M := M)
        (hZ.comp (measurable_update x)) (fun y ↦ hZ_abs _) hlam
    have hrhs_eq : ∫ x, (∫ y, H (x, y) ∂(P i)) ∂μ = ∫ x, hfn x ∂μ :=
      TauCeti.integral_integral_update_pi P i (hterm_int i)
    calc ∫ x, (P i).entropy (fun y ↦ E (Function.update x i y)) ∂μ
        ≤ ∫ x, lam ^ 2 * (∫ y, H (x, y) ∂(P i)) ∂μ :=
          integral_mono hlhs_int (hH_int.integral_prod_left.const_mul (lam ^ 2)) hpt
      _ = lam ^ 2 * ∫ x, hfn x ∂μ := by rw [integral_const_mul, hrhs_eq]
  have hrhs_int : Integrable (fun x ↦ E x * (a * Z x + b)) μ :=
    Integrable.of_bound
      (hE_meas.mul ((hZ.const_mul a).add measurable_const)).aestronglyMeasurable
      (Real.exp (lam * M) * (|a| * M + |b|)) (ae_of_all _ fun x ↦ by
        have hnn : 0 ≤ a * Z x + b :=
          (Finset.sum_nonneg fun i _ ↦ (hdiff i x).1).trans (hsum x)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hnn)]
        have h1 : a * Z x + b ≤ |a| * M + |b| := by
          have haZ : a * Z x ≤ |a| * M := by
            calc a * Z x ≤ |a * Z x| := le_abs_self _
              _ = |a| * Z x := by rw [abs_mul, abs_of_nonneg (hZ_nn x)]
              _ ≤ |a| * M := mul_le_mul_of_nonneg_left (hZ_le x) (abs_nonneg _)
          linarith [le_abs_self b]
        exact mul_le_mul (hE_le x) h1 hnn (Real.exp_nonneg _))
  calc μ.entropy E
      ≤ ∑ i : ι, ∫ x, (P i).entropy (fun y ↦ E (Function.update x i y)) ∂μ :=
        (TauCeti.entropy_pi_le_sum_integral P (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          hE_int.aestronglyMeasurable hElog_int).trans_eq
          (by simp only [TauCeti.entropyAlong_def, E, μ])
    _ ≤ lam ^ 2 * ∫ x, ∑ i : ι, E x *
          (∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂(P i)) ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ hterm_int i, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hslice_le i
    _ ≤ lam ^ 2 * ∫ x, E x * (a * Z x + b) ∂μ := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono (integrable_finsetSum _ fun i _ ↦ hterm_int i) hrhs_int fun x ↦ ?_)
          (sq_nonneg _)
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        calc ∑ i : ι, ∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂(P i)
            ≤ ∑ i : ι, ∫ _y : α i, (Z x - Z_loo i x) ∂(P i) :=
              Finset.sum_le_sum fun i _ ↦ integral_mono
                (Integrable.of_bound (((measurable_const.sub (hZ.comp (measurable_update x))).max
                  measurable_const).pow_const 2).aestronglyMeasurable 1
                  (ae_of_all _ fun y ↦ by
                    rw [Real.norm_of_nonneg (sq_nonneg _)]
                    exact (posPart_sub_update_sq_le_selfBounding hloo_upd hdiff i x y).trans
                      (hdiff i x).2))
                (integrable_const _) (posPart_sub_update_sq_le_selfBounding hloo_upd hdiff i x)
          _ = ∑ i : ι, (Z x - Z_loo i x) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [integral_const, probReal_univ, one_smul]
          _ ≤ a * Z x + b := hsum x

/-- **Sub-gamma MGF bound for `(a, b)`-self-bounding functions**: if `Z` is bounded, nonnegative,
and measurable on `Measure.pi P` and admits coordinate-wise leave-one-out approximations `Z_loo i`
satisfying `Z_loo i (Function.update x i y) = Z_loo i x`, `0 ≤ Z x - Z_loo i x ≤ 1`, and
`∑ i, (Z x - Z_loo i x) ≤ a * Z x + b` with `0 < a` and `0 ≤ b`, then `Z - ∫ Z` satisfies
`HasSubGammaMGF` with variance factor `2 * (a * ∫ Z + b)` and scale parameter `a`. -/
theorem hasSubGammaMGF_sub_integral_of_selfBounding
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (ha : 0 < a) (hb : 0 ≤ b) :
    HasSubGammaMGF (fun x ↦ Z x - ∫ y, Z y ∂(Measure.pi P))
      (Real.toNNReal (2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b)))
      (Real.toNNReal a) (Measure.pi P) := by
  have hZ_abs : ∀ x, |Z x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hZ_nn x)]; exact hZ_le x
  have hEZ0 : 0 ≤ ∫ y, Z y ∂(Measure.pi P) := integral_nonneg hZ_nn
  have hv0 : 0 ≤ a * (∫ y, Z y ∂(Measure.pi P)) + b := add_nonneg (mul_nonneg ha.le hEZ0) hb
  have hsg := hasSubGammaMGF_sub_integral_of_entropy_exp_le hZ hZ_abs ha hv0
    fun lam hlam _ ↦ entropy_exp_le_of_selfBounding P hZ hZ_nn hZ_le hloo_upd hdiff hsum hlam.le
  have hv_eq : (⟨2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b), by linarith⟩ : ℝ≥0) =
      Real.toNNReal (2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b)) := by
    apply NNReal.eq
    change 2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b) =
      (Real.toNNReal (2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b)) : ℝ)
    rw [Real.coe_toNNReal _ (by linarith)]
  have ha_eq : (⟨a, ha.le⟩ : ℝ≥0) = Real.toNNReal a := by
    apply NNReal.eq
    change a = (Real.toNNReal a : ℝ)
    rw [Real.coe_toNNReal _ ha.le]
  rwa [hv_eq, ha_eq] at hsg

/-- **Boucheron--Lugosi--Massart upper-tail concentration for `(a, b)`-self-bounding functions**:
under the hypotheses of `hasSubGammaMGF_sub_integral_of_selfBounding`, for every `t ≥ 0`,
`(Measure.pi P).real {x | (∫ y, Z y ∂(Measure.pi P)) + t ≤ Z x} ≤
  Real.exp (-(t ^ 2) / (2 * (2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b) + a * t)))`. -/
theorem measureReal_ge_integral_add_le_exp_of_selfBounding
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (∫ y, Z y ∂(Measure.pi P)) + t ≤ Z x} ≤
      Real.exp (-(t ^ 2) / (2 * (2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b) + a * t))) := by
  have hEZ0 : 0 ≤ ∫ y, Z y ∂(Measure.pi P) := integral_nonneg hZ_nn
  have hv0 : 0 ≤ 2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b) :=
    mul_nonneg zero_le_two (add_nonneg (mul_nonneg ha.le hEZ0) hb)
  have htail := (hasSubGammaMGF_sub_integral_of_selfBounding P hZ hZ_nn hZ_le
    hloo_upd hdiff hsum ha hb).measureReal_ge_le ht
  rw [show {x : ∀ i, α i | (∫ y, Z y ∂(Measure.pi P)) + t ≤ Z x} =
      {x : ∀ i, α i | t ≤ Z x - ∫ y, Z y ∂(Measure.pi P)} by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  rwa [Real.coe_toNNReal _ hv0, Real.coe_toNNReal _ ha.le] at htail

/-- **Strict upper-tail concentration for `(a, b)`-self-bounding functions**: under the hypotheses
of `hasSubGammaMGF_sub_integral_of_selfBounding`, for every `t ≥ 0`,
`(Measure.pi P).real {x | (∫ y, Z y ∂(Measure.pi P)) + t < Z x} ≤
  Real.exp (-(t ^ 2) / (2 * (2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b) + a * t)))`. -/
theorem measureReal_gt_integral_add_le_exp_of_selfBounding
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (∫ y, Z y ∂(Measure.pi P)) + t < Z x} ≤
      Real.exp (-(t ^ 2) / (2 * (2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b) + a * t))) := by
  have hsub : {x : ∀ i, α i | (∫ y, Z y ∂(Measure.pi P)) + t < Z x} ⊆
      {x : ∀ i, α i | (∫ y, Z y ∂(Measure.pi P)) + t ≤ Z x} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (measureReal_ge_integral_add_le_exp_of_selfBounding P hZ hZ_nn hZ_le
      hloo_upd hdiff hsum ha hb ht)

/-- **Upper-tail concentration for `(1, 0)`-self-bounding functions**: specialization of
`measureReal_ge_integral_add_le_exp_of_selfBounding` at `a = 1` and `b = 0`. -/
theorem measureReal_ge_integral_add_le_exp_of_selfBounding_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ Z x)
    (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (∫ y, Z y ∂(Measure.pi P)) + t ≤ Z x} ≤
      Real.exp (-(t ^ 2) / (2 * (2 * (∫ y, Z y ∂(Measure.pi P)) + t))) := by
  simpa only [one_mul, add_zero] using measureReal_ge_integral_add_le_exp_of_selfBounding
    P hZ hZ_nn hZ_le hloo_upd hdiff (a := 1) (b := 0)
    (fun x ↦ by simpa only [one_mul, add_zero] using hsum x) zero_lt_one le_rfl ht

/-- **Quantile upper-tail concentration for `(a, b)`-self-bounding functions**: under the
hypotheses of `hasSubGammaMGF_sub_integral_of_selfBounding`, for every `s ≥ 0`,
`(Measure.pi P).real {x | (∫ y, Z y ∂(Measure.pi P)) +
  2 * √((a * (∫ y, Z y ∂(Measure.pi P)) + b) * s) + a * s < Z x} ≤ Real.exp (-s)`. -/
theorem measureReal_gt_integral_add_quantile_le_of_selfBounding
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b s : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (ha : 0 < a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (Measure.pi P).real {x | (∫ y, Z y ∂(Measure.pi P)) +
        2 * √((a * (∫ y, Z y ∂(Measure.pi P)) + b) * s) + a * s < Z x} ≤
      Real.exp (-s) := by
  have hEZ0 : 0 ≤ ∫ y, Z y ∂(Measure.pi P) := integral_nonneg hZ_nn
  have hv0 : 0 ≤ 2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b) :=
    mul_nonneg zero_le_two (add_nonneg (mul_nonneg ha.le hEZ0) hb)
  have hq := (hasSubGammaMGF_sub_integral_of_selfBounding P hZ hZ_nn hZ_le
    hloo_upd hdiff hsum ha hb).measureReal_gt_quantile_le hs
  rw [Real.coe_toNNReal _ hv0, Real.coe_toNNReal _ ha.le] at hq
  have hsqrt : √(2 * (2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b)) * s) =
      2 * √((a * (∫ y, Z y ∂(Measure.pi P)) + b) * s) := by
    rw [show 2 * (2 * (a * (∫ y, Z y ∂(Measure.pi P)) + b)) * s =
        2 ^ 2 * ((a * (∫ y, Z y ∂(Measure.pi P)) + b) * s) by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  rw [hsqrt] at hq
  refine hq.trans_eq' ?_
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

end UpperTailConcentration

/-! ### 4. Domain-Authentic `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

private lemma fairCoinBool_singleton (b : Bool) : Measure.fairCoinBool {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [Measure.fairCoinBool_apply]
  cases b <;> simp

private lemma fairCoinBool_pi_finTwo_singleton (x : Fin 2 → Bool) :
    (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool) {x} = (4⁻¹ : ℝ≥0∞) := by
  have hset : ({x} : Set (Fin 2 → Bool)) = Set.univ.pi fun i ↦ {x i} := by
    ext y
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  simp_rw [fairCoinBool_singleton]
  rw [Fin.prod_univ_two, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma integral_fairCoinBool_pi_finTwo (f : (Fin 2 → Bool) → ℝ) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool) =
      (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, f ![b₁, b₂] := by
  rw [integral_fintype Integrable.of_finite]
  have hsum : (∑ x : Fin 2 → Bool,
      (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool).real {x} • f x) =
      (1 / 4 : ℝ) * ∑ x : Fin 2 → Bool, f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_def, fairCoinBool_pi_finTwo_singleton, smul_eq_mul]
    norm_num
  rw [hsum]
  congr 1
  rw [← Fintype.sum_equiv (MeasurableEquiv.finTwoArrow.toEquiv.symm)
    (fun p : Bool × Bool ↦ f (MeasurableEquiv.finTwoArrow.symm p)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  rfl

private lemma fairCoinBool_pi_finTwo_real_singleton (x₀ : Fin 2 → Bool) :
    (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool).real {x₀} = 1 / 4 := by
  rw [measureReal_def, fairCoinBool_pi_finTwo_singleton]
  norm_num

private lemma finTwo_bool_filter_eq_sum (x : Fin 2 → Bool) :
    ((Finset.univ.filter fun i : Fin 2 ↦ x i).card : ℝ) =
      ∑ i : Fin 2, if x i then (1 : ℝ) else 0 := by
  rw [Finset.card_filter]
  push_cast
  rfl

private lemma finTwo_bool_filter_sub_erase (i : Fin 2) (x : Fin 2 → Bool) :
    ((Finset.univ.filter fun j : Fin 2 ↦ x j).card : ℝ) -
      (((Finset.univ.erase i).filter fun j : Fin 2 ↦ x j).card : ℝ) =
        if x i then (1 : ℝ) else 0 := by
  have hcard : (Finset.univ.filter fun j : Fin 2 ↦ x j).card =
      ((Finset.univ.erase i).filter fun j : Fin 2 ↦ x j).card + (if x i then 1 else 0) := by
    have hsplit : Finset.univ.filter (fun j : Fin 2 ↦ x j) =
        (if x i then {i} else ∅) ∪ (Finset.univ.erase i).filter (fun j : Fin 2 ↦ x j) := by
      ext j
      by_cases hji : j = i
      · subst hji; cases hxj : x j <;> simp [hxj]
      · cases hxi : x i <;> simp [hji]
    have hdis : Disjoint (if x i then ({i} : Finset (Fin 2)) else ∅)
        ((Finset.univ.erase i).filter fun j ↦ x j) := by
      cases hxi : x i <;> simp
    rw [hsplit, Finset.card_union_of_disjoint hdis, add_comm]
    cases hxi : x i <;> simp
  rw [hcard]
  push_cast
  ring

private lemma finTwo_bool_filter_erase_update (i : Fin 2) (x : Fin 2 → Bool) (y : Bool) :
    (Finset.univ.erase i).filter (fun j ↦ Function.update x i y j) =
      (Finset.univ.erase i).filter (fun j ↦ x j) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, and_congr_right_iff]
  intro hne
  rw [Function.update_of_ne hne.1]

/-- **Nontrivial `(1, 0)`-self-bounding witness on `Fin 2 → Bool`**: under the fair-coin product
measure `Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)`, the head-count observable
`Z x = (Finset.univ.filter fun i ↦ x i).card` satisfies all `(1, 0)`-self-bounding hypotheses
with expectation `1`, and both the lower-tail and upper-tail inequalities yield strict `< 1`
exponential bounds at deviation `t = 1`. -/
private theorem exists_nontrivial_selfBounding_fairCoin_witness :
    ∃ (Z : (Fin 2 → Bool) → ℝ) (Z_loo : Fin 2 → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧
      Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧ (∀ x, Z x ≤ 2) ∧
      (∀ i, Measurable (Z_loo i)) ∧
      (∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x) ∧
      (∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1) ∧
      (∀ x, ∑ i : Fin 2, (Z x - Z_loo i x) ≤ Z x) ∧
      ∫ y, Z y ∂(Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool) = 1 ∧
      (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool).real {x | Z x ≤ 1 - 1} ≤
        Real.exp (-(1 : ℝ) / 2) ∧ Real.exp (-(1 : ℝ) / 2) < 1 ∧
      (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool).real {x | 1 + 1 ≤ Z x} ≤
        Real.exp (-(1 : ℝ) / 6) ∧ Real.exp (-(1 : ℝ) / 6) < 1 := by
  let P : Fin 2 → Measure Bool := fun _ ↦ Measure.fairCoinBool
  let Z : (Fin 2 → Bool) → ℝ := fun x ↦ ((Finset.univ.filter fun i ↦ x i).card : ℝ)
  let Z_loo : Fin 2 → (Fin 2 → Bool) → ℝ :=
    fun i x ↦ (((Finset.univ.erase i).filter fun j ↦ x j).card : ℝ)
  have hZ_sum : ∀ x, Z x = ∑ i : Fin 2, if x i then (1 : ℝ) else 0 := finTwo_bool_filter_eq_sum
  have hZ_diff : ∀ i x, Z x - Z_loo i x = if x i then (1 : ℝ) else 0 :=
    finTwo_bool_filter_sub_erase
  have hZ_le : ∀ x, Z x ≤ 2 := fun x ↦ by
    dsimp only [Z]
    have hc : (Finset.univ.filter fun i : Fin 2 ↦ x i).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    exact_mod_cast hc
  have hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x := fun i x y ↦ by
    dsimp only [Z_loo]
    rw [finTwo_bool_filter_erase_update]
  have hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1 := fun i x ↦ by
    rw [hZ_diff]
    cases x i <;> norm_num
  have hsum : ∀ x, ∑ i : Fin 2, (Z x - Z_loo i x) ≤ Z x := fun x ↦ by
    simp_rw [hZ_diff, ← hZ_sum]
    exact le_rfl
  have hmean : ∫ y, Z y ∂(Measure.pi P) = 1 := by
    rw [integral_fairCoinBool_pi_finTwo]
    simp_rw [hZ_sum, Fin.sum_univ_two, Fintype.sum_bool]
    norm_num
  have hlo := measureReal_sub_integral_ge_le_exp_of_selfBounding_zero P
    (measurable_of_finite Z) (fun _ ↦ Nat.cast_nonneg _) hZ_le
    (fun i ↦ measurable_of_finite (Z_loo i)) hloo_upd hdiff hsum zero_le_one
  have hhi := measureReal_ge_integral_add_le_exp_of_selfBounding_zero P
    (measurable_of_finite Z) (fun _ ↦ Nat.cast_nonneg _) hZ_le
    hloo_upd hdiff hsum zero_le_one
  rw [hmean] at hlo hhi
  have hlo' : (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool).real {x | Z x ≤ 1 - 1} ≤
      Real.exp (-(1 : ℝ) / 2) := by
    refine hlo.trans_eq ?_
    congr 1; norm_num
  have hhi' : (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool).real {x | 1 + 1 ≤ Z x} ≤
      Real.exp (-(1 : ℝ) / 6) := by
    refine hhi.trans_eq ?_
    congr 1; norm_num
  refine ⟨Z, Z_loo, inferInstance, measurable_of_finite Z, fun _ ↦ Nat.cast_nonneg _, hZ_le,
    fun i ↦ measurable_of_finite (Z_loo i), hloo_upd, hdiff, hsum, hmean, hlo',
    Real.exp_lt_one_iff.mpr (by norm_num), hhi', Real.exp_lt_one_iff.mpr (by norm_num)⟩

/-- **Nontrivial `(2, 0)`-self-bounding witness on `Fin 2 → Bool`**: the conjunction indicator
`Z x = if x 0 && x 1 then 1 else 0` under `Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)` is
`(2, 0)`-self-bounding with `Z_loo i _ = 0`, has expectation `1 / 4`, and satisfies a strict `< 1`
upper-tail exponential bound at deviation `t = 3 / 4`. -/
private theorem exists_nontrivial_selfBounding_two_zero_witness :
    ∃ (Z : (Fin 2 → Bool) → ℝ) (Z_loo : Fin 2 → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧
      Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧ (∀ x, Z x ≤ 1) ∧
      (∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x) ∧
      (∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1) ∧
      (∀ x, ∑ i : Fin 2, (Z x - Z_loo i x) ≤ 2 * Z x + 0) ∧
      ∫ y, Z y ∂(Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool) = 1 / 4 ∧
      (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool).real
          {x | (1 / 4 : ℝ) + (3 / 4 : ℝ) ≤ Z x} ≤ Real.exp (-(9 : ℝ) / 80) ∧
      Real.exp (-(9 : ℝ) / 80) < 1 := by
  let P : Fin 2 → Measure Bool := fun _ ↦ Measure.fairCoinBool
  let Z : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 && x 1 then 1 else 0
  let Z_loo : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ _ ↦ 0
  have hZ_nn : ∀ x, 0 ≤ Z x := fun x ↦ by dsimp only [Z]; split_ifs <;> norm_num
  have hZ_le : ∀ x, Z x ≤ 1 := fun x ↦ by dsimp only [Z]; split_ifs <;> norm_num
  have hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1 := fun i x ↦ by
    dsimp only [Z_loo]; rw [sub_zero]; exact ⟨hZ_nn x, hZ_le x⟩
  have hsum : ∀ x, ∑ i : Fin 2, (Z x - Z_loo i x) ≤ 2 * Z x + 0 := fun x ↦ by
    simp [Z_loo]
  have hmean : ∫ y, Z y ∂(Measure.pi P) = 1 / 4 := by
    rw [integral_fairCoinBool_pi_finTwo]
    simp only [Z, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_bool]
    norm_num
  have htail := measureReal_ge_integral_add_le_exp_of_selfBounding P
    (measurable_of_finite Z) hZ_nn hZ_le (fun _ _ _ ↦ rfl) hdiff hsum
    (by norm_num : (0 : ℝ) < 2) le_rfl (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [hmean] at htail
  have hnorm : Real.exp (-((3 / 4 : ℝ) ^ 2) / (2 * (2 * (2 * (1 / 4 : ℝ) + 0) + 2 * (3 / 4 : ℝ)))) =
      Real.exp (-(9 : ℝ) / 80) := by
    congr 1; norm_num
  rw [hnorm] at htail
  refine ⟨Z, Z_loo, inferInstance, measurable_of_finite Z, hZ_nn, hZ_le,
    fun _ _ _ ↦ rfl, hdiff, hsum, hmean, htail, Real.exp_lt_one_iff.mpr (by norm_num)⟩

/-- **Sharpness witness for the unit-jump condition**: on `Fin 2 → Bool` with
`Measure.fairCoinBool`, scaling the head count by `4` preserves every `(1, 0)`-self-bounding
hypothesis except `Z x - Z_loo i x ≤ 1`, and strictly violates the lower-tail exponential bound at
`t = 4` since `(Measure.pi P).real {x | Z x ≤ ∫ Z - 4} = 1 / 4 > exp (-2)`. -/
private theorem exists_selfBounding_unitJump_sharpness_witness :
    ∃ (Z : (Fin 2 → Bool) → ℝ) (Z_loo : Fin 2 → (Fin 2 → Bool) → ℝ),
      Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧ (∀ x, Z x ≤ 8) ∧
      (∀ i, Measurable (Z_loo i)) ∧
      (∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x) ∧
      (∀ i x, 0 ≤ Z x - Z_loo i x) ∧
      (∀ x, ∑ i : Fin 2, (Z x - Z_loo i x) ≤ Z x) ∧
      Real.exp (-(4 : ℝ) ^ 2 /
        (2 * (∫ y, Z y ∂(Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool)))) <
      (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool).real
        {x | Z x ≤ ∫ y, Z y ∂(Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool) - 4} := by
  let P : Fin 2 → Measure Bool := fun _ ↦ Measure.fairCoinBool
  let Z : (Fin 2 → Bool) → ℝ := fun x ↦ 4 * ((Finset.univ.filter fun i ↦ x i).card : ℝ)
  let Z_loo : Fin 2 → (Fin 2 → Bool) → ℝ :=
    fun i x ↦ 4 * (((Finset.univ.erase i).filter fun j ↦ x j).card : ℝ)
  have hZ_sum : ∀ x, Z x = 4 * ∑ i : Fin 2, if x i then (1 : ℝ) else 0 := fun x ↦ by
    dsimp only [Z]; rw [finTwo_bool_filter_eq_sum]
  have hZ_diff : ∀ i x, Z x - Z_loo i x = if x i then (4 : ℝ) else 0 := fun i x ↦ by
    dsimp only [Z, Z_loo]
    rw [← mul_sub, finTwo_bool_filter_sub_erase]
    cases x i <;> norm_num
  have hZ_nn : ∀ x, 0 ≤ Z x := fun _ ↦ mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hZ_le : ∀ x, Z x ≤ 8 := fun x ↦ by
    dsimp only [Z]
    have hc : ((Finset.univ.filter fun i : Fin 2 ↦ x i).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    linarith
  have hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x := fun i x y ↦ by
    dsimp only [Z_loo]
    rw [finTwo_bool_filter_erase_update]
  have hdiff_nn : ∀ i x, 0 ≤ Z x - Z_loo i x := fun i x ↦ by
    rw [hZ_diff]; cases x i <;> norm_num
  have hsum : ∀ x, ∑ i : Fin 2, (Z x - Z_loo i x) ≤ Z x := fun x ↦ by
    have h1 : ∑ i : Fin 2, (Z x - Z_loo i x) = Z x := by
      calc ∑ i : Fin 2, (Z x - Z_loo i x)
          = ∑ i : Fin 2, (if x i then (4 : ℝ) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ hZ_diff i x
        _ = Z x := by
            rw [hZ_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            cases x i <;> norm_num
    exact le_of_eq h1
  have hmean : ∫ y, Z y ∂(Measure.pi P) = 4 := by
    rw [integral_fairCoinBool_pi_finTwo]
    simp_rw [hZ_sum, Fin.sum_univ_two, Fintype.sum_bool]
    norm_num
  have hset : {x : Fin 2 → Bool | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - 4} = {fun _ ↦ false} := by
    ext x
    rw [hmean, sub_self, Set.mem_ofPred_eq, Set.mem_singleton_iff, hZ_sum, Fin.sum_univ_two]
    constructor
    · intro hx
      ext i
      fin_cases i
      · cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all <;> linarith
      · cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all <;> linarith
    · rintro rfl; norm_num
  have hexp_lt : Real.exp (-2 : ℝ) < 1 / 4 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have h4e : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) h4e
  refine ⟨Z, Z_loo, measurable_of_finite Z, hZ_nn, hZ_le,
    fun i ↦ measurable_of_finite (Z_loo i), hloo_upd, hdiff_nn, hsum, ?_⟩
  rw [hset, fairCoinBool_pi_finTwo_real_singleton, hmean]
  simpa [show -((4 : ℝ) ^ 2) / (2 * 4) = -2 by norm_num] using hexp_lt

end Witnesses

end PaperLib.ProbabilityTheory
