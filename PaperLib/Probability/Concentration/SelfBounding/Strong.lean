module

public import PaperLib.Probability.Concentration.Bennett
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Duality
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Comparison
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Perturbation
public import TauCeti.MeasureTheory.Integral.Entropy.Han
public import TauCeti.MeasureTheory.Integral.Entropy.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Product
public import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy

import Mathlib.Probability.ProductMeasure
import PaperLib.Probability.Concentration.SelfBounding.Basic
import PaperLib.Probability.LogSobolev.Entropy

/-!
# Strongly Self-Bounding Functions and Lower-Tail Concentration

This module extends Boucheron--Lugosi--Massart's lower-tail entropy method from `(1, b)`-self-
bounding observables to general `(a, b)`-self-bounding observables with `1 ≤ a` and `0 ≤ b`
(Boucheron--Lugosi--Massart, *Concentration Inequalities*, 2013, Section 6.11, Theorem 6.20):

1. **Scaled exponential majorant and log-MGF differential inequality**: for `1 ≤ a` and `0 ≤ s`,
   `a * bennettPhi s + s ≤ (Real.exp (a * s) - 1) / a` (with strict reversal whenever `0 < a < 1`
   and `0 < s`). Since the log-MGF `F(s) = log ∫ exp (-s * W)` of a nonnegative observable `W` is
   antitone (`F'(s) ≤ 0`), multiplying this majorant by `F'(s)` preserves the differential
   inequality for `F(s) / ((1 - exp (-a * s)) / a)` and integrates to
   `log_integral_exp_neg_le_of_entropy_le_mul`:
   `Real.log (∫ ω, Real.exp (-s * W ω) ∂P) ≤ -((1 - Real.exp (-a * s)) / a) * ∫ ω, W ω ∂P`.
2. **Gaussian-scale lower-tail concentration for `(a, b)`-self-bounding functions (`1 ≤ a`)**:
   optimizing the Chernoff bound at `s = t / (a * ∫ W)` yields
   `measureReal_sub_integral_ge_le_exp_of_entropy_le_mul`, and shifting `W = Z + b / a` yields
   `measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one`,
   `measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one`, and their `b = 0` specializations
   with variance proxy `a * ∫ Z + b`, together with `iIndepFun` transfers to arbitrary probability
   spaces.
3. **Domain-authentic `[Nontrivial]` collision-excess witness and sharpness**: on the nontrivial
   cube `Fin 3 → Bool` under `Measure.fairCoinBool`, the collision excess
   `Z x = max ((#{i | x i} : ℝ) - 1) 0` is measurably `(2, 0)`-self-bounding with expectation
   `5 / 8` and `< 1` lower-tail bound; conversely, the majorant fails strictly for `0 < a < 1`,
   and scaling the collision excess by `8` refutes the `(2, 0)` lower-tail bound when the unit-jump
   condition `Z x - Z_loo i x ≤ 1` is dropped.

## Main results

All public declarations below live in `namespace PaperLib.ProbabilityTheory`:

* `log_integral_exp_neg_le_of_entropy_le_mul`,
  `measureReal_sub_integral_ge_le_exp_of_entropy_le_mul`
* `measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one`,
  `measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one`,
  `measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one_zero`,
  `measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one_zero`
* `iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one`,
  `iIndepFun.measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one`,
  `iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one_zero`,
  `iIndepFun.measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one_zero`
* `mul_bennettPhi_add_le_exp_mul_sub_one_div`,
  `exp_mul_sub_one_div_lt_mul_bennettPhi_add`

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
* Manuel M. Müller, Yuetian Luo, Rina Foygel Barber, *Are all models wrong? Fundamental limits
  in distribution-free empirical model falsification*, arXiv:2502.06765 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Exponential Majorant for Bennett's Remainder -/

section Majorant

/-- **Scaled exponential majorant for Bennett's remainder (`1 ≤ a`)**: for every `a ≥ 1` and
`s ≥ 0`, `a * bennettPhi s + s ≤ (Real.exp (a * s) - 1) / a`. -/
theorem mul_bennettPhi_add_le_exp_mul_sub_one_div {a s : ℝ} (ha : 1 ≤ a) (hs : 0 ≤ s) :
    a * bennettPhi s + s ≤ (Real.exp (a * s) - 1) / a := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  let f : ℝ → ℝ := fun u ↦ (Real.exp (a * u) - 1) / a - (a * (Real.exp u - 1 - u) + u)
  let df : ℝ → ℝ := fun u ↦ Real.exp (a * u) - a * (Real.exp u - 1) - 1
  have hdf : ∀ u : ℝ, HasDerivAt df (a * (Real.exp (a * u) - Real.exp u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul a).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ a * (Real.exp x - 1)) (a * Real.exp u) u :=
      ((Real.hasDerivAt_exp u).sub_const 1).const_mul a
    exact ((h1.sub h2).sub_const 1).congr_deriv (by ring)
  have hdf_mono : MonotoneOn df (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hdf u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hdf u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hdf u).deriv]
        have hu0 : 0 ≤ u := interior_subset hu
        have hexp : Real.exp u ≤ Real.exp (a * u) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_nonneg ha_pos.le (sub_nonneg.mpr hexp))
  have hdf_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ df u := fun u hu ↦ by
    have h0 := hdf_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
    have hdf0 : df 0 = 0 := by simp [df]
    rwa [hdf0] at h0
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (df u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (Real.exp (a * x) - 1) / a) (Real.exp (a * u)) u := by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x) - 1) (a * Real.exp (a * u)) u := by
        simpa [mul_comm] using (((hasDerivAt_id u).const_mul a).exp).sub_const 1
      exact (hexp.div_const a).congr_deriv (mul_div_cancel_left₀ _ ha_pos.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ a * (Real.exp x - 1 - x) + x)
        (a * (Real.exp u - 1) + 1) u := by
      have hsub : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 - x) (Real.exp u - 1) u :=
        ((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)
      exact (hsub.const_mul a).add (hasDerivAt_id u)
    exact (h1.sub h2).congr_deriv (by dsimp only [df]; ring)
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [(hf_deriv u).deriv]; exact hdf_nn u (interior_subset hu))
  have hfs := hf_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hfs
  dsimp only [f] at hfs
  rw [bennettPhi_def]
  linarith

/-- **Sharpness of `1 ≤ a` in the scaled exponential majorant**: for every `0 < a < 1` and `s > 0`,
`(Real.exp (a * s) - 1) / a < a * bennettPhi s + s`. -/
theorem exp_mul_sub_one_div_lt_mul_bennettPhi_add {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs : 0 < s) :
    (Real.exp (a * s) - 1) / a < a * bennettPhi s + s := by
  let g : ℝ → ℝ := fun u ↦ a * (Real.exp u - 1 - u) + u - (Real.exp (a * u) - 1) / a
  let dg : ℝ → ℝ := fun u ↦ a * (Real.exp u - 1) + 1 - Real.exp (a * u)
  have hdg : ∀ u : ℝ, HasDerivAt dg (a * (Real.exp u - Real.exp (a * u))) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ a * (Real.exp x - 1) + 1) (a * Real.exp u) u :=
      (((Real.hasDerivAt_exp u).sub_const 1).const_mul a).add_const 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul a).exp
    exact (h1.sub h2).congr_deriv (by ring)
  have hdg_strict : StrictMonoOn dg (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hdg u).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [(hdg u).deriv]
        have hu_pos : 0 < u := by simpa [interior_Ici] using hu
        have hexp : Real.exp (a * u) < Real.exp u :=
          Real.exp_lt_exp.mpr (by nlinarith)
        exact mul_pos ha0 (sub_pos.mpr hexp))
  have hdg_pos : ∀ u : ℝ, 0 < u → 0 < dg u := fun u hu ↦ by
    have h0 := hdg_strict (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu
    have hdg0 : dg 0 = 0 := by simp [dg]
    rwa [hdg0] at h0
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (dg u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ a * (Real.exp x - 1 - x) + x)
        (a * (Real.exp u - 1) + 1) u := by
      have hsub : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 - x) (Real.exp u - 1) u :=
        ((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)
      exact (hsub.const_mul a).add (hasDerivAt_id u)
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.exp (a * x) - 1) / a) (Real.exp (a * u)) u := by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x) - 1) (a * Real.exp (a * u)) u := by
        simpa [mul_comm] using (((hasDerivAt_id u).const_mul a).exp).sub_const 1
      exact (hexp.div_const a).congr_deriv (mul_div_cancel_left₀ _ ha0.ne')
    exact (h1.sub h2).congr_deriv (by dsimp only [dg])
  have hg_strict : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [(hg_deriv u).deriv]
        exact hdg_pos u (by simpa [interior_Ici] using hu))
  have hgs := hg_strict (le_rfl : (0 : ℝ) ∈ Ici 0) hs.le hs
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hgs
  dsimp only [g] at hgs
  rw [bennettPhi_def]
  linarith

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

end Majorant

/-! ### 2. Log-MGF Differential Inequality and Lower Tail from Scaled Entropy -/

section ScaledEntropyODE

/-- **Scaled self-bounding logarithmic MGF differential inequality**: if `1 ≤ a` and a bounded
nonnegative measurable function `W : Ω → ℝ` on a probability space `(Ω, P)` satisfies
`P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤ a * bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P`
for all `s > 0`, then for every `s ≥ 0`,
`Real.log (∫ ω, Real.exp (-s * W ω) ∂P) ≤ -((1 - Real.exp (-a * s)) / a) * ∫ ω, W ω ∂P`. -/
theorem log_integral_exp_neg_le_of_entropy_le_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M a : ℝ}
    (ha : 1 ≤ a) (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_le : ∀ ω, W ω ≤ M)
    (hent : ∀ s : ℝ, 0 < s →
      P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤
        a * bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P)
    {s : ℝ} (hs : 0 ≤ s) :
    Real.log (∫ ω, Real.exp (-s * W ω) ∂P) ≤
      -((1 - Real.exp (-a * s)) / a) * ∫ ω, W ω ∂P := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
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
  let g : ℝ → ℝ := fun u ↦ (1 - Real.exp (-a * u)) / a
  let h : ℝ → ℝ := fun u ↦ F u / g u
  have hg_pos : ∀ u : ℝ, 0 < u → 0 < g u := fun u hu ↦
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) ha_pos
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (Real.exp (-a * u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-a)).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-a * t)) (a * Real.exp (-a * u)) u := by
      simpa using h1.const_sub 1
    exact (h2.div_const a).congr_deriv (mul_div_cancel_left₀ _ ha_pos.ne')
  have hh_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt h
        (((-(∫ ω, W ω * Real.exp (-u * W ω) ∂P) / φ u) * g u -
          F u * Real.exp (-a * u)) / (g u) ^ 2) u := fun u hu ↦
    (hF_deriv u).div (hg_deriv u) (hg_pos u hu).ne'
  have hh_deriv_nonpos : ∀ u ∈ Ioi (0 : ℝ), deriv h u ≤ 0 := fun u hu ↦ by
    rw [(hh_deriv u hu).deriv]
    have hent_u := hent u hu
    rw [Measure.entropy_def] at hent_u
    simp_rw [show ∀ ω, Real.exp (-u * W ω) * Real.log (Real.exp (-u * W ω)) =
      (-u) * (W ω * Real.exp (-u * W ω)) from fun ω ↦ by rw [Real.log_exp]; ring,
      integral_const_mul] at hent_u
    set I : ℝ := ∫ ω, W ω * Real.exp (-u * W ω) ∂P
    have hI_nn : 0 ≤ I := integral_nonneg fun ω ↦ mul_nonneg (hW_nn ω) (Real.exp_nonneg _)
    have hmaj := mul_bennettPhi_add_le_exp_mul_sub_one_div ha (le_of_lt hu)
    have hstep1 : -I * (a * bennettPhi u + u) - φ u * F u ≤ 0 := by linarith
    have hstep2 : -I * ((Real.exp (a * u) - 1) / a) - φ u * F u ≤ 0 := by
      have hmul : I * (a * bennettPhi u + u) ≤ I * ((Real.exp (a * u) - 1) / a) :=
        mul_le_mul_of_nonneg_left hmaj hI_nn
      linarith [hstep1, hmul]
    have hrew : (-(I / φ u) * g u - F u * Real.exp (-a * u)) / (g u) ^ 2 =
        Real.exp (-a * u) * (-I * ((Real.exp (a * u) - 1) / a) - φ u * F u) /
          (φ u * (g u) ^ 2) := by
      have hexp : Real.exp (-a * u) * ((Real.exp (a * u) - 1) / a) = g u := by
        dsimp only [g]
        rw [← mul_div_assoc, mul_sub, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          mul_one]
      have h1 : Real.exp (-a * u) * (-I * ((Real.exp (a * u) - 1) / a) - φ u * F u) =
          -I * g u - φ u * F u * Real.exp (-a * u) := by
        calc Real.exp (-a * u) * (-I * ((Real.exp (a * u) - 1) / a) - φ u * F u)
            = -I * (Real.exp (-a * u) * ((Real.exp (a * u) - 1) / a)) -
                φ u * F u * Real.exp (-a * u) := by ring
          _ = -I * g u - φ u * F u * Real.exp (-a * u) := by rw [hexp]
      rw [h1]; field_simp [(hφ_pos u).ne', (hg_pos u hu).ne']
    rw [neg_div, hrew]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hstep2)
      (mul_nonneg (hφ_pos u).le (sq_nonneg _))
  have hh_anti : AntitoneOn h (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ hh_deriv_nonpos u (interior_subset hu))
  have hF0 : F 0 = 0 := by simp [F, φ]
  have hg0 : g 0 = 0 := by simp [g]
  have hF_d0 : HasDerivAt F (-(∫ ω, W ω ∂P)) 0 := by simpa [φ] using hF_deriv 0
  have hg_d0 : HasDerivAt g 1 0 := by simpa using hg_deriv 0
  have hF_div : Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) :=
    ((hasDerivAt_iff_tendsto_slope.mp hF_d0).mono_left (nhdsWithin_mono (0 : ℝ)
      fun _ hu ↦ ne_of_gt hu)).congr fun u ↦ by simp [slope_def_field, hF0]
  have hg_div : Tendsto (fun u ↦ g u / u) (𝓝[>] 0) (𝓝 1) :=
    ((hasDerivAt_iff_tendsto_slope.mp hg_d0).mono_left (nhdsWithin_mono (0 : ℝ)
      fun _ hu ↦ ne_of_gt hu)).congr fun u ↦ by simp [slope_def_field, hg0]
  have hh_tend : Tendsto h (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) := by
    have hq := hF_div.div hg_div one_ne_zero
    rw [div_one] at hq
    refine hq.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_)
    change (F u / u) / (g u / u) = F u / g u
    field_simp [hu.ne']
  have hhs_le : h s ≤ -(∫ ω, W ω ∂P) := ge_of_tendsto hh_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu ↦ hh_anti hu.1 hs_pos hu.2.le
  have hmul := mul_le_mul_of_nonneg_right hhs_le (hg_pos s hs_pos).le
  dsimp only [h] at hmul
  rw [div_mul_cancel₀ _ (hg_pos s hs_pos).ne'] at hmul
  dsimp only [F, φ, g] at hmul
  linarith

/-- **Lower-tail concentration from the scaled self-bounding entropy inequality**: if `1 ≤ a` and a
bounded nonnegative measurable function `W : Ω → ℝ` on `(Ω, P)` satisfies
`P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤ a * bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P`
for all `s > 0`, then for every `t ≥ 0`,
`P.real {ω | W ω ≤ ∫ y, W y ∂P - t} ≤ Real.exp (-(t ^ 2) / (2 * a * ∫ y, W y ∂P))`. -/
theorem measureReal_sub_integral_ge_le_exp_of_entropy_le_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M a t : ℝ}
    (ha : 1 ≤ a) (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_le : ∀ ω, W ω ≤ M)
    (hent : ∀ s : ℝ, 0 < s →
      P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤
        a * bennettPhi s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P)
    (ht : 0 ≤ t) :
    P.real {ω | W ω ≤ ∫ y, W y ∂P - t} ≤ Real.exp (-(t ^ 2) / (2 * a * ∫ y, W y ∂P)) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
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
  have ham_pos : 0 < a * m := mul_pos ha_pos hm_pos
  set s : ℝ := t / (a * m)
  have hs : 0 ≤ s := div_nonneg ht_pos.le ham_pos.le
  have has_nn : 0 ≤ a * s := mul_nonneg ha_pos.le hs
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
  have hlog := log_integral_exp_neg_le_of_entropy_le_mul ha hW_meas hW_nn hW_le hent hs
  have hmgf_le : mgf (fun ω ↦ m - W ω) P s ≤ Real.exp (a * m * s ^ 2 / 2) := by
    have h1 : ∫ ω, Real.exp (-s * W ω) ∂P ≤
        Real.exp (-((1 - Real.exp (-a * s)) / a) * m) := by
      rw [← Real.exp_log hE_pos]
      exact Real.exp_le_exp.mpr hlog
    have hquad := exp_neg_add_sub_one_le_sq_div_two has_nn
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
        ≤ Real.exp (s * m) * Real.exp (-((1 - Real.exp (-a * s)) / a) * m) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = Real.exp ((Real.exp (-(a * s)) + a * s - 1) * (m / a)) := by
          rw [← Real.exp_add]
          congr 1
          field_simp [ha_pos.ne']
          ring
      _ ≤ Real.exp (((a * s) ^ 2 / 2) * (m / a)) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hquad (div_nonneg hm_pos.le ha_pos.le))
      _ = Real.exp (a * m * s ^ 2 / 2) := by
          congr 1
          field_simp [ha_pos.ne']
  rw [hsub]
  calc P.real {ω | t ≤ m - W ω}
      ≤ Real.exp (-s * t) * mgf (fun ω ↦ m - W ω) P s :=
        measure_ge_le_exp_mul_mgf t hs hint_exp
    _ ≤ Real.exp (-s * t) * Real.exp (a * m * s ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
    _ = Real.exp (-(t ^ 2) / (2 * a * m)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [s]
        field_simp [ha_pos.ne', hm_pos.ne']
        ring

end ScaledEntropyODE

/-! ### 3. Lower-Tail Concentration for `(a, b)`-Self-Bounding Functions (`1 ≤ a`) -/

section ProductSelfBounding

/-- **Boucheron--Lugosi--Massart lower-tail concentration for `(a, b)`-self-bounding functions
(`1 ≤ a`)**: if `Z : (∀ i, α i) → ℝ` is bounded, nonnegative, and measurable on `Measure.pi P`
and admits measurable coordinate-invariant leave-one-out approximations `Z_loo i` satisfying
`0 ≤ Z x - Z_loo i x ≤ 1` and `∑ i, (Z x - Z_loo i x) ≤ a * Z x + b` with `1 ≤ a` and `0 ≤ b`,
then for every `t ≥ 0`,
`(Measure.pi P).real {x | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} ≤
  Real.exp (-(t ^ 2) / (2 * (a * ∫ y, Z y ∂(Measure.pi P) + b)))`. -/
theorem measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (a * ∫ y, Z y ∂(Measure.pi P) + b))) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  let μ := Measure.pi P
  let c : ℝ := b / a
  have hc : 0 ≤ c := div_nonneg hb ha_pos.le
  let W : (∀ i, α i) → ℝ := fun x ↦ Z x + c
  have hW_meas : Measurable W := hZ.add measurable_const
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ add_nonneg (hZ_nn x) hc
  have hW_le : ∀ x, W x ≤ M + c := fun x ↦ add_le_add (hZ_le x) le_rfl
  have hZ_int : Integrable Z μ :=
    Integrable.of_bound hZ.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hZ_nn x)]; exact hZ_le x)
  have hW_mean : ∫ y, W y ∂μ = ∫ y, Z y ∂μ + c := by
    dsimp only [W]
    rw [integral_add hZ_int (integrable_const c), integral_const, probReal_univ, one_smul]
  have hent_W : ∀ s : ℝ, 0 < s →
      μ.entropy (fun x ↦ Real.exp (-s * W x)) ≤
        a * bennettPhi s * ∫ x, W x * Real.exp (-s * W x) ∂μ := fun s hs ↦ by
    obtain ⟨hg_int, hglog_int⟩ := integrable_exp_neg_and_mul_log μ hs hZ hZ_nn hZ_le
    have hscale : (fun x ↦ Real.exp (-s * W x)) =
        fun x ↦ Real.exp (-s * c) * Real.exp (-s * Z x) := funext fun x ↦ by
      dsimp only [W]; rw [← Real.exp_add]; congr 1; ring
    have hent_Z := entropy_exp_neg_le_of_selfBounding P
      hZ hZ_nn hZ_le hloo_meas hloo_upd hdiff hsum hs
    rw [hscale, Measure.entropy_const_mul μ (Real.exp (-s * c)) _ hg_int hglog_int]
    have haW : ∀ x, a * Z x + b = a * W x := fun x ↦ by
      dsimp only [W, c]
      field_simp [ha_pos.ne']
    calc Real.exp (-s * c) * μ.entropy (fun x ↦ Real.exp (-s * Z x))
        ≤ Real.exp (-s * c) *
            (bennettPhi s * ∫ x, (a * Z x + b) * Real.exp (-s * Z x) ∂μ) :=
          mul_le_mul_of_nonneg_left hent_Z (Real.exp_pos _).le
      _ = Real.exp (-s * c) *
            (bennettPhi s * ∫ x, (a * W x) * Real.exp (-s * Z x) ∂μ) := by
          simp_rw [haW]
      _ = a * bennettPhi s * ∫ x, W x * Real.exp (-s * W x) ∂μ := by
          have hint_eq : Real.exp (-s * c) * ∫ x, (a * W x) * Real.exp (-s * Z x) ∂μ =
              a * ∫ x, W x * Real.exp (-s * W x) ∂μ := by
            rw [← integral_const_mul, ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only [W]
            have hexp : Real.exp (-s * c) * Real.exp (-s * Z x) =
                Real.exp (-s * (Z x + c)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-s * c) * (a * (Z x + c) * Real.exp (-s * Z x))
                = a * (Z x + c) * (Real.exp (-s * c) * Real.exp (-s * Z x)) := by ring
              _ = a * ((Z x + c) * Real.exp (-s * (Z x + c))) := by rw [hexp]; ring
          calc Real.exp (-s * c) *
                (bennettPhi s * ∫ x, (a * W x) * Real.exp (-s * Z x) ∂μ)
              = bennettPhi s *
                  (Real.exp (-s * c) * ∫ x, (a * W x) * Real.exp (-s * Z x) ∂μ) := by ring
            _ = bennettPhi s * (a * ∫ x, W x * Real.exp (-s * W x) ∂μ) := by rw [hint_eq]
            _ = a * bennettPhi s * ∫ x, W x * Real.exp (-s * W x) ∂μ := by ring
  have htail := measureReal_sub_integral_ge_le_exp_of_entropy_le_mul
    ha hW_meas hW_nn hW_le hent_W ht
  have hset : {x | Z x ≤ ∫ y, Z y ∂μ - t} = {x | W x ≤ ∫ y, W y ∂μ - t} := by
    ext x
    simp only [Set.mem_ofPred_eq, hW_mean, W]
    constructor <;> intro h <;> linarith
  have hden : 2 * a * ∫ y, W y ∂μ = 2 * (a * ∫ y, Z y ∂μ + b) := by
    rw [hW_mean]
    dsimp only [c]
    field_simp [ha_pos.ne']
  rw [hset, ← hden]
  exact htail

/-- **Strict lower-tail concentration for `(a, b)`-self-bounding functions (`1 ≤ a`)**: under the
hypotheses of `measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one`,
`(Measure.pi P).real {x | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ≤
  Real.exp (-(t ^ 2) / (2 * (a * ∫ y, Z y ∂(Measure.pi P) + b)))`. -/
theorem measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (a * ∫ y, Z y ∂(Measure.pi P) + b))) := by
  have hsub : {x : ∀ i, α i | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ⊆
      {x : ∀ i, α i | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one P hZ hZ_nn hZ_le
      hloo_meas hloo_upd hdiff hsum ha hb ht)

/-- **Lower-tail concentration for `(a, 0)`-self-bounding functions (`1 ≤ a`)**: specialization of
`measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one` at `b = 0`. -/
theorem measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x)
    (ha : 1 ≤ a) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} ≤
      Real.exp (-(t ^ 2) / (2 * a * ∫ y, Z y ∂(Measure.pi P))) := by
  have h := measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one
    P hZ hZ_nn hZ_le hloo_meas hloo_upd hdiff (b := 0)
    (fun x ↦ by simpa only [add_zero] using hsum x) ha le_rfl ht
  rwa [add_zero, ← mul_assoc] at h

/-- **Strict lower-tail concentration for `(a, 0)`-self-bounding functions (`1 ≤ a`)**:
specialization of `measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one` at `b = 0`. -/
theorem measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x)
    (ha : 1 ≤ a) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ≤
      Real.exp (-(t ^ 2) / (2 * a * ∫ y, Z y ∂(Measure.pi P))) := by
  have hsub : {x : ∀ i, α i | Z x < ∫ y, Z y ∂(Measure.pi P) - t} ⊆
      {x : ∀ i, α i | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one_zero P hZ hZ_nn hZ_le
      hloo_meas hloo_upd hdiff hsum ha ht)

end ProductSelfBounding

/-! ### 4. Independent-Family (`iIndepFun`) Transfer -/

section IndependentFamily

/-- **Independent-family lower-tail concentration for `(a, b)`-self-bounding functions (`1 ≤ a`)**:
if `Y : ∀ i, Ω → α i` is an independent family of `μ`-a.e. measurable random variables on `(Ω, μ)`
and `(Z, Z_loo)` is measurably `(a, b)`-self-bounding on `∀ i, α i` with `1 ≤ a` and `0 ≤ b`, then
for every `t ≥ 0`,
`μ.real {ω | Z (fun i ↦ Y i ω) ≤ ∫ ω', Z (fun i ↦ Y i ω') ∂μ - t} ≤
  Real.exp (-(t ^ 2) / (2 * (a * ∫ ω', Z (fun i ↦ Y i ω') ∂μ + b)))`. -/
theorem iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {Y : ∀ i, Ω → α i} (hIndep : iIndepFun Y μ) (hMeas : ∀ i, AEMeasurable (Y i) μ)
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    μ.real {ω | Z (fun i ↦ Y i ω) ≤ ∫ ω', Z (fun i ↦ Y i ω') ∂μ - t} ≤
      Real.exp (-(t ^ 2) / (2 * (a * ∫ ω', Z (fun i ↦ Y i ω') ∂μ + b))) := by
  have hProb : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  let P : ∀ i, Measure (α i) := fun i ↦ μ.map (Y i)
  have hP : ∀ i, IsProbabilityMeasure (P i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hMeas i)).mpr hProb
  have hLaw : HasLaw (fun ω i ↦ Y i ω) (Measure.pi P) μ :=
    hIndep.hasLaw_pi fun i ↦ hasLaw_map (hMeas i)
  have hint : ∫ ω', Z (fun i ↦ Y i ω') ∂μ = ∫ y, Z y ∂(Measure.pi P) :=
    hLaw.integral_comp hZ.aestronglyMeasurable
  have hmeas_set : MeasurableSet
      {x : ∀ i, α i | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - t} :=
    hZ measurableSet_Iic
  rw [hint, hLaw.measureReal_eq hmeas_set]
  exact @PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one
    _ _ _ _ _ P hP _ _ _ _ _ _ hZ hZ_nn hZ_le hloo_meas hloo_upd hdiff hsum ha hb ht

/-- **Strict independent-family lower-tail concentration for `(a, b)`-self-bounding functions
(`1 ≤ a`)**: strict `<` version of
`iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one`. -/
theorem iIndepFun.measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {Y : ∀ i, Ω → α i} (hIndep : iIndepFun Y μ) (hMeas : ∀ i, AEMeasurable (Y i) μ)
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x + b)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    μ.real {ω | Z (fun i ↦ Y i ω) < ∫ ω', Z (fun i ↦ Y i ω') ∂μ - t} ≤
      Real.exp (-(t ^ 2) / (2 * (a * ∫ ω', Z (fun i ↦ Y i ω') ∂μ + b))) := by
  have hProb : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hsub :
      {ω : Ω | Z (fun i ↦ Y i ω) < ∫ ω', Z (fun i ↦ Y i ω') ∂μ - t} ⊆
      {ω : Ω | Z (fun i ↦ Y i ω) ≤ ∫ ω', Z (fun i ↦ Y i ω') ∂μ - t} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one hIndep hMeas
      hZ hZ_nn hZ_le hloo_meas hloo_upd hdiff hsum ha hb ht)

/-- **Independent-family lower-tail concentration for `(a, 0)`-self-bounding functions
(`1 ≤ a`)**: specialization of
`iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one` at `b = 0`. -/
theorem iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {Y : ∀ i, Ω → α i} (hIndep : iIndepFun Y μ) (hMeas : ∀ i, AEMeasurable (Y i) μ)
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x)
    (ha : 1 ≤ a) (ht : 0 ≤ t) :
    μ.real {ω | Z (fun i ↦ Y i ω) ≤ ∫ ω', Z (fun i ↦ Y i ω') ∂μ - t} ≤
      Real.exp (-(t ^ 2) / (2 * a * ∫ ω', Z (fun i ↦ Y i ω') ∂μ)) := by
  have h := iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one hIndep hMeas
    hZ hZ_nn hZ_le hloo_meas hloo_upd hdiff (b := 0)
    (fun x ↦ by simpa only [add_zero] using hsum x) ha le_rfl ht
  rwa [add_zero, ← mul_assoc] at h

/-- **Strict independent-family lower-tail concentration for `(a, 0)`-self-bounding functions
(`1 ≤ a`)**: strict `<` version of
`iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one_zero`. -/
theorem iIndepFun.measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {Y : ∀ i, Ω → α i} (hIndep : iIndepFun Y μ) (hMeas : ∀ i, AEMeasurable (Y i) μ)
    {Z : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a t : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M)
    (hloo_meas : ∀ i, Measurable (Z_loo i))
    (hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (Z x - Z_loo i x) ≤ a * Z x)
    (ha : 1 ≤ a) (ht : 0 ≤ t) :
    μ.real {ω | Z (fun i ↦ Y i ω) < ∫ ω', Z (fun i ↦ Y i ω') ∂μ - t} ≤
      Real.exp (-(t ^ 2) / (2 * a * ∫ ω', Z (fun i ↦ Y i ω') ∂μ)) := by
  have hProb : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hsub :
      {ω : Ω | Z (fun i ↦ Y i ω) < ∫ ω', Z (fun i ↦ Y i ω') ∂μ - t} ⊆
      {ω : Ω | Z (fun i ↦ Y i ω) ≤ ∫ ω', Z (fun i ↦ Y i ω') ∂μ - t} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (iIndepFun.measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one_zero hIndep hMeas
      hZ hZ_nn hZ_le hloo_meas hloo_upd hdiff hsum ha ht)

end IndependentFamily

/-! ### 5. Domain-Authentic `[Nontrivial]` Collision-Excess Witness and Sharpness -/

section Witnesses

private lemma fairCoinBool_singleton_strong (b : Bool) :
    Measure.fairCoinBool {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [Measure.fairCoinBool_apply]
  cases b <;> simp

private lemma fairCoinBool_pi_finThree_singleton (x : Fin 3 → Bool) :
    (Measure.pi fun _ : Fin 3 ↦ Measure.fairCoinBool) {x} = (8⁻¹ : ℝ≥0∞) := by
  have hset : ({x} : Set (Fin 3 → Bool)) = Set.univ.pi fun i ↦ {x i} := by
    ext y
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  simp_rw [fairCoinBool_singleton_strong]
  rw [Fin.prod_univ_three,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma fairCoinBool_pi_finThree_real_apply (p : (Fin 3 → Bool) → Prop)
    [DecidablePred p] :
    (Measure.pi fun _ : Fin 3 ↦ Measure.fairCoinBool).real {x | p x} =
      (1 / 8 : ℝ) * ∑ x : Fin 3 → Bool, if p x then 1 else 0 := by
  have hS : ({x : Fin 3 → Bool | p x} : Set (Fin 3 → Bool)) =
      ⋃ x ∈ Finset.univ.filter p, ({x} : Set (Fin 3 → Bool)) := by
    ext x; simp
  rw [measureReal_def, hS,
    measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
  simp_rw [fairCoinBool_pi_finThree_singleton]
  rw [Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, Finset.card_filter]
  push_cast
  have h8 : ((8⁻¹ : ℝ≥0∞).toReal) = (1 / 8 : ℝ) := by norm_num
  rw [h8, mul_comm]

private lemma integral_fairCoinBool_pi_finThree (f : (Fin 3 → Bool) → ℝ) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin 3 ↦ Measure.fairCoinBool) =
      (1 / 8 : ℝ) * ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, f ![b₀, b₁, b₂] := by
  rw [integral_fintype Integrable.of_finite]
  have hsum : (∑ x : Fin 3 → Bool,
      (Measure.pi fun _ : Fin 3 ↦ Measure.fairCoinBool).real {x} • f x) =
      (1 / 8 : ℝ) * ∑ x : Fin 3 → Bool, f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_def, fairCoinBool_pi_finThree_singleton, smul_eq_mul]
    norm_num
  rw [hsum]
  congr 1
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun x ↦ (x 0, x 1, x 2)
      left_inv := fun ⟨b₀, b₁, b₂⟩ ↦ by simp
      right_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private def collisionExcessFinThree (x : Fin 3 → Bool) : ℝ :=
  (((Finset.univ.filter fun j : Fin 3 ↦ x j).card - 1 : ℕ) : ℝ)

private def collisionExcessLooFinThree (i : Fin 3) (x : Fin 3 → Bool) : ℝ :=
  ((((Finset.univ.erase i).filter fun j : Fin 3 ↦ x j).card - 1 : ℕ) : ℝ)

private lemma collisionExcessLooFinThree_update (i : Fin 3) (x : Fin 3 → Bool) (y : Bool) :
    collisionExcessLooFinThree i (Function.update x i y) = collisionExcessLooFinThree i x := by
  dsimp only [collisionExcessLooFinThree]
  have hfilt : (Finset.univ.erase i).filter (fun j : Fin 3 ↦ Function.update x i y j) =
      (Finset.univ.erase i).filter (fun j : Fin 3 ↦ x j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, and_congr_right_iff]
    intro hne
    rw [Function.update_of_ne hne.1]
  rw [hfilt]

private lemma collisionExcessFinThree_props :
    (∀ x, 0 ≤ collisionExcessFinThree x) ∧
    (∀ x, collisionExcessFinThree x ≤ 2) ∧
    (∀ i x, 0 ≤ collisionExcessFinThree x - collisionExcessLooFinThree i x ∧
      collisionExcessFinThree x - collisionExcessLooFinThree i x ≤ 1) ∧
    (∀ x, ∑ i : Fin 3, (collisionExcessFinThree x - collisionExcessLooFinThree i x) ≤
      2 * collisionExcessFinThree x) := by
  refine ⟨fun _ ↦ Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · intro x
    dsimp only [collisionExcessFinThree]
    have hc : (Finset.univ.filter fun j : Fin 3 ↦ x j).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    exact_mod_cast Nat.sub_le_sub_right hc 1
  · intro i x
    have hsplit : (Finset.univ.filter fun j : Fin 3 ↦ x j).card =
        ((Finset.univ.erase i).filter fun j : Fin 3 ↦ x j).card + (if x i then 1 else 0) := by
      have heq : Finset.univ.filter (fun j : Fin 3 ↦ x j) =
          (if x i then {i} else ∅) ∪ (Finset.univ.erase i).filter (fun j : Fin 3 ↦ x j) := by
        ext j
        by_cases hji : j = i
        · subst hji; cases hxj : x j <;> simp [hxj]
        · cases hxi : x i <;> simp [hji]
      have hdis : Disjoint (if x i then ({i} : Finset (Fin 3)) else ∅)
          ((Finset.univ.erase i).filter fun j ↦ x j) := by
        cases hxi : x i <;> simp
      rw [heq, Finset.card_union_of_disjoint hdis, add_comm]
      cases hxi : x i <;> simp
    dsimp only [collisionExcessFinThree, collisionExcessLooFinThree]
    set k := ((Finset.univ.erase i).filter fun j : Fin 3 ↦ x j).card
    rw [hsplit]
    cases hxi : x i
    · simp
    · simp only [ ↓reduceIte ]
      rcases k with _ | k'
      · norm_num
      · simp only [Nat.add_sub_cancel]
        push_cast
        constructor <;> linarith
  · intro x
    have hcard_split : ∀ i : Fin 3,
        (Finset.univ.filter fun j : Fin 3 ↦ x j).card =
          ((Finset.univ.erase i).filter fun j : Fin 3 ↦ x j).card + (if x i then 1 else 0) :=
      fun i ↦ by
        have heq : Finset.univ.filter (fun j : Fin 3 ↦ x j) =
            (if x i then {i} else ∅) ∪ (Finset.univ.erase i).filter (fun j : Fin 3 ↦ x j) := by
          ext j
          by_cases hji : j = i
          · subst hji; cases hxj : x j <;> simp [hxj]
          · cases hxi : x i <;> simp [hji]
        have hdis : Disjoint (if x i then ({i} : Finset (Fin 3)) else ∅)
            ((Finset.univ.erase i).filter fun j ↦ x j) := by
          cases hxi : x i <;> simp
        rw [heq, Finset.card_union_of_disjoint hdis, add_comm]
        cases hxi : x i <;> simp
    set C := (Finset.univ.filter fun j : Fin 3 ↦ x j).card
    have hC_le : C ≤ 3 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hterm : ∀ i : Fin 3,
        collisionExcessFinThree x - collisionExcessLooFinThree i x =
          if C ≥ 2 ∧ x i = true then 1 else 0 := fun i ↦ by
      dsimp only [collisionExcessFinThree, collisionExcessLooFinThree]
      have hs := hcard_split i
      set k := ((Finset.univ.erase i).filter fun j : Fin 3 ↦ x j).card
      change ((C - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) = if C ≥ 2 ∧ x i = true then 1 else 0
      cases hxi : x i
      · simp only [hxi, Bool.false_eq_true, ↓reduceIte, add_zero, and_false] at hs ⊢
        rw [hs, sub_self]
      · simp only [hxi, ↓reduceIte] at hs
        rcases k with _ | k'
        · have hC1 : C = 1 := by omega
          simp [hC1]
        · have hC2 : C ≥ 2 := by omega
          have hsub1 : C - 1 = k' + 1 := by omega
          simp [hC2, hsub1]
    simp_rw [hterm]
    dsimp only [collisionExcessFinThree]
    change (∑ i : Fin 3, if C ≥ 2 ∧ x i = true then (1 : ℝ) else 0) ≤ 2 * ((C - 1 : ℕ) : ℝ)
    by_cases hC2 : C ≥ 2
    · have hsum_eq : (∑ i : Fin 3, if C ≥ 2 ∧ x i = true then (1 : ℝ) else 0) = (C : ℝ) := by
        simp_rw [show ∀ i : Fin 3, (C ≥ 2 ∧ x i = true) ↔ x i = true from
          fun _ ↦ ⟨And.right, fun h ↦ ⟨hC2, h⟩⟩]
        have hc : C = ∑ i : Fin 3, if x i = true then 1 else 0 := by
          dsimp only [C]
          rw [Finset.card_filter]
        rw [hc]
        push_cast
        rfl
      rw [hsum_eq]
      have hnat : C ≤ 2 * (C - 1) := by omega
      exact_mod_cast hnat
    · simp only [hC2, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity

/-- **Nontrivial `(2, 0)`-self-bounding collision-excess witness on `Fin 3 → Bool`**: under the
fair-coin product measure `Measure.pi (fun _ : Fin 3 ↦ Measure.fairCoinBool)`, the collision excess
`Z x = ((#{j | x j} - 1 : ℕ) : ℝ)` is measurably `(2, 0)`-self-bounding with `0 ≤ Z x ≤ 2` and
expectation `5 / 8`, and `measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one_zero` at
deviation `t = 5 / 8` yields the strict `< 1` lower-tail bound
`(Measure.pi P).real {x | Z x ≤ 5 / 8 - 5 / 8} ≤ exp (-5 / 32) < 1`. -/
private theorem exists_nontrivial_selfBounding_collisionExcess_witness :
    ∃ (Z : (Fin 3 → Bool) → ℝ) (Z_loo : Fin 3 → (Fin 3 → Bool) → ℝ),
      Nontrivial (Fin 3 → Bool) ∧
      Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧ (∀ x, Z x ≤ 2) ∧
      (∀ i, Measurable (Z_loo i)) ∧
      (∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x) ∧
      (∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1) ∧
      (∀ x, ∑ i : Fin 3, (Z x - Z_loo i x) ≤ 2 * Z x) ∧
      ∫ y, Z y ∂(Measure.pi fun _ : Fin 3 ↦ Measure.fairCoinBool) = 5 / 8 ∧
      (Measure.pi fun _ : Fin 3 ↦ Measure.fairCoinBool).real
          {x | Z x ≤ (5 / 8 : ℝ) - (5 / 8 : ℝ)} ≤ Real.exp (-(5 : ℝ) / 32) ∧
      Real.exp (-(5 : ℝ) / 32) < 1 := by
  let P : Fin 3 → Measure Bool := fun _ ↦ Measure.fairCoinBool
  obtain ⟨hZ_nn, hZ_le, hdiff, hsum⟩ := collisionExcessFinThree_props
  have hmean : ∫ y, collisionExcessFinThree y ∂(Measure.pi P) = 5 / 8 := by
    rw [integral_fairCoinBool_pi_finThree]
    simp only [collisionExcessFinThree, Finset.card_filter, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fintype.sum_bool]
    norm_num
  have htail := measureReal_sub_integral_ge_le_exp_of_selfBounding_ge_one_zero P
    (measurable_of_finite collisionExcessFinThree) hZ_nn hZ_le
    (fun i ↦ measurable_of_finite (collisionExcessLooFinThree i))
    collisionExcessLooFinThree_update hdiff hsum
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 5 / 8)
  rw [hmean] at htail
  have hnorm : Real.exp (-((5 / 8 : ℝ) ^ 2) / (2 * 2 * (5 / 8 : ℝ))) =
      Real.exp (-(5 : ℝ) / 32) := by
    congr 1; norm_num
  rw [hnorm] at htail
  refine ⟨collisionExcessFinThree, collisionExcessLooFinThree, inferInstance,
    measurable_of_finite _, hZ_nn, hZ_le,
    fun i ↦ measurable_of_finite _, collisionExcessLooFinThree_update,
    hdiff, hsum, hmean, htail, Real.exp_lt_one_iff.mpr (by norm_num)⟩

/-- **Unit-jump sharpness witness for `(2, 0)`-self-bounding lower-tail concentration**: on
`Fin 3 → Bool` under `Measure.fairCoinBool`, scaling the collision excess by `8` preserves every
`(2, 0)`-self-bounding hypothesis except `Z x - Z_loo i x ≤ 1`, and strictly violates the
lower-tail bound `exp (-t^2 / (4 * ∫ Z))` at `t = 5` since
`(Measure.pi P).real {x | Z x ≤ ∫ Z - 5} = 1 / 2 > exp (-5 / 4)`. -/
private theorem exists_selfBounding_two_zero_unitJump_sharpness_witness :
    ∃ (Z : (Fin 3 → Bool) → ℝ) (Z_loo : Fin 3 → (Fin 3 → Bool) → ℝ),
      Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧ (∀ x, Z x ≤ 16) ∧
      (∀ i, Measurable (Z_loo i)) ∧
      (∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x) ∧
      (∀ i x, 0 ≤ Z x - Z_loo i x) ∧
      (∀ x, ∑ i : Fin 3, (Z x - Z_loo i x) ≤ 2 * Z x) ∧
      Real.exp (-(5 : ℝ) ^ 2 /
        (2 * 2 * (∫ y, Z y ∂(Measure.pi fun _ : Fin 3 ↦ Measure.fairCoinBool)))) <
      (Measure.pi fun _ : Fin 3 ↦ Measure.fairCoinBool).real
        {x | Z x ≤ ∫ y, Z y ∂(Measure.pi fun _ : Fin 3 ↦ Measure.fairCoinBool) - 5} := by
  let P : Fin 3 → Measure Bool := fun _ ↦ Measure.fairCoinBool
  obtain ⟨hZ0_nn, hZ0_le, hdiff0, hsum0⟩ := collisionExcessFinThree_props
  let Z : (Fin 3 → Bool) → ℝ := fun x ↦ 8 * collisionExcessFinThree x
  let Z_loo : Fin 3 → (Fin 3 → Bool) → ℝ := fun i x ↦ 8 * collisionExcessLooFinThree i x
  have hZ_nn : ∀ x, 0 ≤ Z x := fun x ↦ mul_nonneg (by norm_num) (hZ0_nn x)
  have hZ_le : ∀ x, Z x ≤ 16 := fun x ↦ by dsimp only [Z]; linarith [hZ0_le x]
  have hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x := fun i x y ↦ by
    dsimp only [Z_loo]; rw [collisionExcessLooFinThree_update]
  have hdiff_nn : ∀ i x, 0 ≤ Z x - Z_loo i x := fun i x ↦ by
    dsimp only [Z, Z_loo]; linarith [(hdiff0 i x).1]
  have hsum : ∀ x, ∑ i : Fin 3, (Z x - Z_loo i x) ≤ 2 * Z x := fun x ↦ by
    have heq : ∑ i : Fin 3, (Z x - Z_loo i x) =
        8 * ∑ i : Fin 3, (collisionExcessFinThree x - collisionExcessLooFinThree i x) := by
      dsimp only [Z, Z_loo]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    dsimp only [Z]
    linarith [hsum0 x]
  have hmean : ∫ y, Z y ∂(Measure.pi P) = 5 := by
    dsimp only [Z]
    rw [integral_const_mul, integral_fairCoinBool_pi_finThree]
    simp only [collisionExcessFinThree, Finset.card_filter, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fintype.sum_bool]
    norm_num
  have hprob : (Measure.pi P).real {x | Z x ≤ ∫ y, Z y ∂(Measure.pi P) - 5} = 1 / 2 := by
    classical
    rw [hmean, sub_self, fairCoinBool_pi_finThree_real_apply (fun x ↦ Z x ≤ 0)]
    have hint := integral_fairCoinBool_pi_finThree (fun x ↦ if Z x ≤ 0 then (1 : ℝ) else 0)
    have hint' : ∫ x, (if Z x ≤ 0 then (1 : ℝ) else 0) ∂(Measure.pi P) =
        (1 / 8 : ℝ) * ∑ x : Fin 3 → Bool, if Z x ≤ 0 then 1 else 0 := by
      rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [measureReal_def, fairCoinBool_pi_finThree_singleton, smul_eq_mul]
      norm_num
    rw [← hint', hint]
    simp only [Z, collisionExcessFinThree, Finset.card_filter, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fintype.sum_bool]
    norm_num
  have hexp_lt : Real.exp (-(5 : ℝ) / 4) < 1 / 2 := by
    have hgt : (2 : ℝ) < Real.exp (5 / 4 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    rw [show (-(5 : ℝ) / 4) = -(5 / 4 : ℝ) by ring, Real.exp_neg,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hgt
  refine ⟨Z, Z_loo, measurable_of_finite Z, hZ_nn, hZ_le,
    fun i ↦ measurable_of_finite (Z_loo i), hloo_upd, hdiff_nn, hsum, ?_⟩
  rw [hprob, hmean]
  simpa [show -((5 : ℝ) ^ 2) / (2 * 2 * 5) = -(5 : ℝ) / 4 by norm_num] using hexp_lt

end Witnesses

end PaperLib.ProbabilityTheory
