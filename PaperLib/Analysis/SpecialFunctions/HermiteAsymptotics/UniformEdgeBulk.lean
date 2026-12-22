module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit

import PaperLib.Probability.RandomMatrixUniversality.HermiteBulkLimit
import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

import all PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit

/-!
# Uniform Airy Edge Limit and Small-Scale Bulk Asymptotics for Hermite Functions

Under standard Lean axioms, this module identifies the shifted-contour Airy function
`ProbabilityTheory.airyEdgeFunc` with `Real.airyAi`, upgrades the soft-edge Airy limit of
`ProbabilityTheory.rescaledHermiteFunc N N` to uniform convergence on every compact interval
`[a, b] ⊂ ℝ`, deduces a uniform `k^{-1/12}` lower bound for `TauCeti.hermiteFunction k` in a
neighborhood of the soft edge `√(2k)`, and establishes the `O(k^{-5/4})` small-scale cosine
asymptotic near the origin `|x| ≤ B / √k`.

## Main declarations

* `ProbabilityTheory.airyEdgeFunc_eq_airyAi`: identification `airyEdgeFunc u = Real.airyAi u`.
* `ProbabilityTheory.tendstoUniformlyOn_rescaledHermiteFunc_airyAi`: uniform convergence of
  `rescaledHermiteFunc N N` to `Real.airyAi` on every compact interval `[a, b]`.
* `Real.exists_abs_hermiteFunction_edge_lower`: uniform `c k^{-1/12}` lower bound near the
  soft edge `ProbabilityTheory.gueEdgeScale k u` for `u ∈ [-u₀, u₀]`.
* `Real.exists_abs_hermiteFunction_smallScale_bulk`: `O(k^{-5/4})` small-scale cosine
  asymptotic for `TauCeti.hermiteFunction k x` on `|x| ≤ B / √k`.
* `ProbabilityTheory.airyEdgeFunc_zero_pos`,
  `ProbabilityTheory.rescaledHermiteFunc_edge_zero_tendsto`: concrete edge-positivity and
  convergence witnesses at `u = 0`.

## References

* S. G. Solodky, Y. A. Volynets, *Diagonal recovery from noisy Fourier--Hermite coefficients:
  exact orders of the error*, arXiv:2610.15610 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace ProbabilityTheory

/-! ### Private exposed bridges for `HermiteEdgeLimit` definitions -/

private lemma gueEdgeScale_eq (N : ℕ) (u : ℝ) :
    gueEdgeScale N u = Real.sqrt (2 * (N : ℝ)) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) :=
  rfl

private lemma rescaledHermiteFunc_eq (N n : ℕ) (u : ℝ) :
    rescaledHermiteFunc N n u =
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
        TauCeti.hermiteFunction n (gueEdgeScale N u) :=
  rfl

private lemma airyEdgeFunc_eq (u : ℝ) :
    airyEdgeFunc u =
      (2 * Real.pi)⁻¹ *
        (∫ w : ℝ, Complex.exp
          (Complex.I * (((w : ℂ) + Complex.I) ^ 3 / 3 + (u : ℂ) * ((w : ℂ) + Complex.I)))).re :=
  rfl

/-! ### Elementary calculus, logarithm, and trigonometric remainder bounds -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f' x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t :=
  hf0.trans <| monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hf' x (interior_subset hx))
    (by simp) ht ht

private lemma hasDerivAt_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
  simpa using ((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith)

private lemma hasDerivAt_pow_div_const (k : ℕ) (c : ℝ) (hc : c = (k + 1 : ℝ)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / c) (x ^ k) x := by
  have hne : c ≠ 0 := by rw [hc]; positivity
  convert (hasDerivAt_pow (k + 1) x).div_const c using 1
  rw [hc]; push_cast; field_simp [hne]

private lemma quad_le_log_one_add {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2))
    (f' := fun x ↦ x ^ 2 / (1 + x)) (by simp) (fun x hx ↦ by
      have hpos : (1 + x : ℝ) ≠ 0 := by linarith [mem_Ici.mp hx]
      convert (hasDerivAt_log_one_add (mem_Ici.mp hx)).fun_sub
        ((hasDerivAt_id' x).fun_sub (hasDerivAt_pow_div_const 1 2 (by norm_num) x)) using 1
      field_simp [hpos]; ring) (fun x hx ↦ by have := mem_Ici.mp hx; positivity) ht
  linarith

private lemma log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
    (f' := fun x ↦ x ^ 3 / (1 + x)) (by simp) (fun x hx ↦ by
      have hpos : (1 + x : ℝ) ≠ 0 := by linarith [mem_Ici.mp hx]
      convert (((hasDerivAt_id' x).fun_sub (hasDerivAt_pow_div_const 1 2 (by norm_num) x)).fun_add
        (hasDerivAt_pow_div_const 2 3 (by norm_num) x)).fun_sub
        (hasDerivAt_log_one_add (mem_Ici.mp hx)) using 1
      field_simp [hpos]; ring) (fun x hx ↦ by have := mem_Ici.mp hx; positivity) ht
  linarith

private lemma quartic_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4))
    (f' := fun x ↦ x ^ 4 / (1 + x)) (by simp) (fun x hx ↦ by
      have hpos : (1 + x : ℝ) ≠ 0 := by linarith [mem_Ici.mp hx]
      convert (hasDerivAt_log_one_add (mem_Ici.mp hx)).fun_sub
        ((((hasDerivAt_id' x).fun_sub (hasDerivAt_pow_div_const 1 2 (by norm_num) x)).fun_add
          (hasDerivAt_pow_div_const 2 3 (by norm_num) x)).fun_sub
          (hasDerivAt_pow_div_const 3 4 (by norm_num) x)) using 1
      field_simp [hpos]; ring) (fun x hx ↦ by have := mem_Ici.mp hx; positivity) ht
  linarith

private lemma abs_arctan_sub_cubic_le (θ : ℝ) :
    |Real.arctan θ - (θ - θ ^ 3 / 3)| ≤ |θ| ^ 5 / 5 := by
  have hpos_case : ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.arctan x - (x - x ^ 3 / 3) ∧ Real.arctan x - (x - x ^ 3 / 3) ≤ x ^ 5 / 5 := by
    intro x hx
    have hfd : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.arctan z - (z - z ^ 3 / 3))
        (y ^ 4 / (1 + y ^ 2)) y := fun y ↦ by
      have hne : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
      convert (Real.hasDerivAt_arctan y).fun_sub
        ((hasDerivAt_id' y).fun_sub (hasDerivAt_pow_div_const 2 3 (by norm_num) y)) using 1
      field_simp [hne]; ring
    exact ⟨nonneg_of_hasDerivAt_nonneg (by simp) (fun y _ ↦ hfd y) (fun _ _ ↦ by positivity) hx, by
      have h2 := nonneg_of_hasDerivAt_nonneg
        (f := fun z ↦ z ^ 5 / 5 - (Real.arctan z - (z - z ^ 3 / 3)))
        (f' := fun y ↦ y ^ 6 / (1 + y ^ 2)) (by simp) (fun y _ ↦ by
          have hne : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
          convert (hasDerivAt_pow_div_const 4 5 (by norm_num) y).fun_sub (hfd y) using 1
          field_simp [hne]; ring) (fun _ _ ↦ by positivity) hx
      linarith⟩
  rcases le_total 0 θ with hθ | hθ
  · obtain ⟨h1, h2⟩ := hpos_case θ hθ
    rw [abs_of_nonneg h1, abs_of_nonneg hθ]; exact h2
  · obtain ⟨h1, h2⟩ := hpos_case (-θ) (neg_nonneg.mpr hθ)
    rw [show Real.arctan (-θ) - (-θ - (-θ) ^ 3 / 3) = -(Real.arctan θ - (θ - θ ^ 3 / 3)) by
      rw [Real.arctan_neg]; ring] at h1 h2
    rw [← abs_neg, abs_of_nonneg h1, ← abs_neg, abs_of_nonneg (neg_nonneg.mpr hθ)]; exact h2

private lemma one_sub_I_mul_pow (n : ℕ) (θ : ℝ) :
    (1 - Complex.I * (θ : ℂ)) ^ n =
      Complex.exp ((((n : ℝ) / 2 * Real.log (1 + θ ^ 2) : ℝ) : ℂ) -
        Complex.I * (((n : ℝ) * Real.arctan θ : ℝ) : ℂ)) := by
  have h1 : Complex.exp (((Real.log (1 + θ ^ 2) / 2 : ℝ) : ℂ) -
      Complex.I * ((Real.arctan θ : ℝ) : ℂ)) = 1 - Complex.I * (θ : ℂ) := by
    have hpos : 0 < 1 + θ ^ 2 := by positivity
    have hsp : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.mpr hpos
    rw [show (((Real.log (1 + θ ^ 2) / 2 : ℝ) : ℂ) - Complex.I * ((Real.arctan θ : ℝ) : ℂ)) =
        ((Real.log (1 + θ ^ 2) / 2 : ℝ) : ℂ) + ((-Real.arctan θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,
      show Real.exp (Real.log (1 + θ ^ 2) / 2) = Real.sqrt (1 + θ ^ 2) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, div_eq_mul_inv]; ring_nf,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    apply Complex.ext <;> simp [mul_inv_cancel₀ hsp.ne', mul_div_cancel₀ _ hsp.ne']
  rw [← h1, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-! ### Identification of `airyEdgeFunc` with `Real.airyAi` -/

private def airyExponent (u w : ℝ) : ℂ :=
  ((-w ^ 2 + 1 / 3 - u : ℝ) : ℂ) + Complex.I * ((w ^ 3 / 3 + (u - 1) * w : ℝ) : ℂ)

private def airyIntegrand (u w : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((w : ℂ) + Complex.I) ^ 3 / 3 + (u : ℂ) * ((w : ℂ) + Complex.I)))

private lemma airyIntegrand_eq_exp (u w : ℝ) :
    airyIntegrand u w = Complex.exp (airyExponent u w) := by
  dsimp only [airyIntegrand, airyExponent]
  congr 1; push_cast; ring_nf
  rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring,
    show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
  ring

private lemma norm_airyIntegrand (u w : ℝ) :
    ‖airyIntegrand u w‖ = Real.exp (-w ^ 2 + 1 / 3 - u) := by
  rw [airyIntegrand_eq_exp, airyExponent, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]

private lemma integrable_airyIntegrand (u : ℝ) : Integrable (airyIntegrand u) := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
    (Real.exp (1 / 3 - u))).mono'
    (by unfold airyIntegrand; fun_prop : Continuous (airyIntegrand u)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  rw [norm_airyIntegrand, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Identification of the shifted-contour Airy function `ProbabilityTheory.airyEdgeFunc` with
`Real.airyAi` along the entire real line. -/
theorem airyEdgeFunc_eq_airyAi (u : ℝ) : airyEdgeFunc u = Real.airyAi u := by
  have h1 : airyEdgeFunc u = (2 * Real.pi)⁻¹ * (∫ w : ℝ, airyIntegrand u w).re :=
    airyEdgeFunc_eq u
  have h2 := congrArg Complex.re (airyContour_ofReal_eq_airyAi one_pos u)
  rw [airyContour_def, Complex.ofReal_re] at h2
  have hcoeff : (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hint : (fun t : ℝ ↦ Complex.exp (Complex.I *
      (((t : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) ^ 3 / 3 +
        (u : ℂ) * ((t : ℂ) + Complex.I * ((1 : ℝ) : ℂ))))) = airyIntegrand u := by
    funext w; dsimp only [airyIntegrand]; simp only [Complex.ofReal_one, mul_one]
  rw [hcoeff, hint, Complex.re_ofReal_mul] at h2
  exact h1.trans h2

/-! ### Saddle-point representation and uniform edge convergence -/

private def rSixth (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 6)

private lemma rSixth_pos {N : ℕ} (hN : 1 ≤ N) : 0 < rSixth N := by
  dsimp only [rSixth]; positivity

private lemma one_le_rSixth {N : ℕ} (hN : 1 ≤ N) : 1 ≤ rSixth N :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

private lemma rSixth_cube {N : ℕ} (hN : 1 ≤ N) : (rSixth N) ^ 3 = Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [rSixth, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num

private lemma rSixth_six {N : ℕ} (hN : 1 ≤ N) : (rSixth N) ^ 6 = (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [rSixth, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num

private lemma invR2_eq {N : ℕ} (hN : 1 ≤ N) :
    1 / (rSixth N) ^ 2 = (N : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [one_div, rSixth, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
    ← Real.rpow_neg hNpos.le]
  congr 1; norm_num

private lemma gueEdgeScale_mul_sqrt_two {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    gueEdgeScale N u * Real.sqrt 2 = 2 * (rSixth N) ^ 3 + u / rSixth N := by
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [gueEdgeScale_eq, add_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm (Real.sqrt 2) (Real.sqrt (N : ℝ)), mul_assoc,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm (Real.sqrt (N : ℝ)) 2,
    ← rSixth_cube hN, rSixth]
  congr 1; field_simp [hs2]

private lemma log_rSixth_le {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (1 + 1 / (rSixth N) ^ 2) ≤ (rSixth N) ^ 4 - (rSixth N) ^ 2 / 2 + 1 / 3 := by
  have hr_pos := rSixth_pos hN; rw [← rSixth_six hN]
  calc _ ≤ (rSixth N) ^ 6 * (1 / (rSixth N) ^ 2 - (1 / (rSixth N) ^ 2) ^ 2 / 2 +
        (1 / (rSixth N) ^ 2) ^ 3 / 3) :=
      mul_le_mul_of_nonneg_left (log_one_add_le_cubic (by positivity)) (by positivity)
    _ = _ := by field_simp [hr_pos.ne']

private def edgePrefactor (N : ℕ) : ℝ :=
  1 / (2 * Real.pi ^ ((3 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq N))

private lemma edgePrefactor_pos {N : ℕ} (hN : 1 ≤ N) : 0 < edgePrefactor N := by
  have hst_pos : 0 < Stirling.stirlingSeq N :=
    (Real.sqrt_pos.mpr Real.pi_pos).trans_le (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  dsimp only [edgePrefactor]; positivity

private lemma edgePrefactor_le {N : ℕ} (hN : 1 ≤ N) :
    edgePrefactor N ≤ (2 * Real.pi)⁻¹ := by
  have hpi := Real.pi_pos
  have hsqrt_st : Real.pi ^ ((1 : ℝ) / 4) ≤ Real.sqrt (Stirling.stirlingSeq N) := by
    rw [show Real.pi ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt Real.pi) by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpi.le]; norm_num]
    exact Real.sqrt_le_sqrt (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  dsimp only [edgePrefactor]
  rw [← one_div (2 * Real.pi)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc 2 * Real.pi = 2 * Real.pi ^ ((3 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4) := by
        rw [mul_assoc, ← Real.rpow_add hpi]; norm_num
    _ ≤ _ := by gcongr

private lemma tendsto_edgePrefactor :
    Tendsto edgePrefactor atTop (𝓝 ((2 * Real.pi)⁻¹)) := by
  have hsq : Tendsto (fun N : ℕ ↦ Real.sqrt (Stirling.stirlingSeq N))
      atTop (𝓝 (Real.pi ^ ((1 : ℝ) / 4))) := by
    rw [show Real.pi ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt Real.pi) by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num]
    exact (Real.continuous_sqrt.tendsto _).comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hden := hsq.const_mul (2 * Real.pi ^ ((3 : ℝ) / 4))
  rw [mul_assoc, show Real.pi ^ ((3 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4) = Real.pi by
    rw [← Real.rpow_add Real.pi_pos]; norm_num] at hden
  have hlim := hden.inv₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  refine hlim.congr fun N ↦ ?_
  simp only [edgePrefactor, one_div]

private lemma stirling_prefactor_eq {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
      (1 / (Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi))) =
      edgePrefactor N * (rSixth N)⁻¹ * Real.exp ((N : ℝ) / 2) / ((Real.sqrt (N : ℝ)) ^ N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hst_pos : 0 < Stirling.stirlingSeq N :=
    (Real.sqrt_pos.mpr Real.pi_pos).trans_le (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hfac : (N.factorial : ℝ) =
      Stirling.stirlingSeq N * Real.sqrt (2 * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N := by
    rw [Stirling.stirlingSeq]
    field_simp [(by positivity : Real.sqrt (2 * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N ≠ 0)]
  have hsqrt_fac : Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi) =
      Real.sqrt (Stirling.stirlingSeq N) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        Real.pi ^ ((1 : ℝ) / 4) * (Real.sqrt (N : ℝ)) ^ N / Real.exp ((N : ℝ) / 2) := by
    rw [hfac, div_pow, show Stirling.stirlingSeq N * Real.sqrt (2 * (N : ℝ)) *
        ((N : ℝ) ^ N / Real.exp 1 ^ N) * Real.sqrt Real.pi =
        (Stirling.stirlingSeq N * (Real.sqrt (2 * (N : ℝ)) * Real.sqrt Real.pi) * (N : ℝ) ^ N) /
          Real.exp 1 ^ N by ring,
      Real.sqrt_div (by positivity),
      show Real.sqrt ((Real.exp 1) ^ N) = Real.exp ((N : ℝ) / 2) by
        rw [← Real.exp_natCast_mul, mul_one, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show Real.sqrt ((N : ℝ) ^ N) = (Real.sqrt (N : ℝ)) ^ N by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le, mul_comm],
      show Real.sqrt (Real.sqrt (2 * (N : ℝ))) = (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)
        by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (Real.sqrt_nonneg 2),
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul h2pos.le, ← Real.rpow_mul hNpos.le]; norm_num,
      show Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ ((1 : ℝ) / 4) by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num]
    ring
  rw [edgePrefactor, hsqrt_fac, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow 2,
    Real.sqrt_eq_rpow Real.pi, neg_div]
  field_simp [(by positivity : Real.sqrt (Stirling.stirlingSeq N) ≠ 0),
    (by positivity : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0), (by positivity : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0),
    (by positivity : (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0), (rSixth_pos hN).ne',
    (by positivity : Real.pi ^ ((1 : ℝ) / 4) ≠ 0), (by positivity : Real.pi ^ ((1 : ℝ) / 2) ≠ 0),
    (by positivity : Real.pi ^ ((3 : ℝ) / 4) ≠ 0), (by positivity : (Real.sqrt (N : ℝ)) ^ N ≠ 0),
    (Real.exp_pos ((N : ℝ) / 2)).ne']
  calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 12) * 2 * Real.pi ^ ((3 : ℝ) / 4) * rSixth N
      = ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2) * ((N : ℝ) ^ ((1 : ℝ) / 12) * rSixth N) *
          Real.pi ^ ((3 : ℝ) / 4) := by ring
    _ = ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 4) *
          (Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 2)) := by
        rw [show (2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 = (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 2)
            by rw [show (2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (1 : ℝ)
              by rw [Real.rpow_one], ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]; norm_num,
          show (N : ℝ) ^ ((1 : ℝ) / 12) * rSixth N = (N : ℝ) ^ ((1 : ℝ) / 4) by
            rw [rSixth, ← Real.rpow_add hNpos]; norm_num,
          ← show Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 2) = Real.pi ^ ((3 : ℝ) / 4) by
            rw [← Real.rpow_add Real.pi_pos]; norm_num]
    _ = _ := by ring

private def edgeExponent (N : ℕ) (u w : ℝ) : ℂ :=
  let r : ℝ := rSixth N
  let c : ℝ := r ^ 3 + r
  let y : ℝ := 2 * r ^ 3 + u / r
  let E : ℝ := -r ^ 4 + r ^ 2 / 2 - u + u ^ 2 / (4 * r ^ 2) + (N : ℝ) * Real.log (1 + 1 / r ^ 2)
  let θ : ℝ := w / (r ^ 2 + 1)
  ((E + ((N : ℝ) / 2 * Real.log (1 + θ ^ 2) - (w * r) ^ 2 / 2) : ℝ) : ℂ) +
    Complex.I * ((-(N : ℝ) * Real.arctan θ + (w * r) * (y - c) : ℝ) : ℂ)

private def edgeIntegrand (N : ℕ) (u w : ℝ) : ℂ := Complex.exp (edgeExponent N u w)

private lemma rescaledHermiteFunc_eq_edgeIntegral {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    rescaledHermiteFunc N N u = edgePrefactor N * (∫ w : ℝ, edgeIntegrand N u w).re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hr_pos := rSixth_pos hN; have hr3 := rSixth_cube hN; have hr6 := rSixth_six hN
  have hy_eq := gueEdgeScale_mul_sqrt_two hN u
  set r : ℝ := rSixth N
  set c : ℝ := r ^ 3 + r
  set x : ℝ := gueEdgeScale N u
  set y : ℝ := x * Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  set E : ℝ := -r ^ 4 + r ^ 2 / 2 - u + u ^ 2 / (4 * r ^ 2) +
    (N : ℝ) * Real.log (1 + 1 / r ^ 2)
  have hE_eq : x ^ 2 / 2 + (c ^ 2 / 2 - c * y) + (N : ℝ) / 2 +
      (N : ℝ) * Real.log (c / Real.sqrt (N : ℝ)) = E := by
    have hx2 : x ^ 2 / 2 = y ^ 2 / 4 := by
      simp only [y, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hr6' : r ^ 6 = (N : ℝ) := hr6
    have hcr : c / Real.sqrt (N : ℝ) = 1 + 1 / r ^ 2 := by
      rw [← hr3]; dsimp only [c]
      rw [add_div, div_self (pow_ne_zero 3 hr_pos.ne')]
      have hinv : r / r ^ 3 = 1 / r ^ 2 := by
        rw [div_eq_div_iff (pow_ne_zero 3 hr_pos.ne') (pow_ne_zero 2 hr_pos.ne')]; ring
      rw [hinv]
    rw [hx2, hy_eq, hcr]
    dsimp only [E, c]
    rw [← hr6']
    field_simp [hr_pos.ne']; ring
  let g : ℝ → ℂ := fun s ↦ (-Complex.I * ((s : ℂ) + Complex.I * (c : ℂ))) ^ N *
    Complex.exp (-(((s : ℂ) + Complex.I * (c : ℂ)) ^ 2 / 2) +
      Complex.I * (y : ℂ) * ((s : ℂ) + Complex.I * (c : ℂ)))
  have hg_shift : ∀ w : ℝ, g (w * r) =
      (((Real.exp (-(x ^ 2 / 2) - (N : ℝ) / 2) * (Real.sqrt (N : ℝ)) ^ N : ℝ) : ℂ)) *
        edgeIntegrand N u w := fun w ↦ by
    have h1 : -Complex.I * (((w * r : ℝ) : ℂ) + Complex.I * (c : ℂ)) =
        (c : ℂ) * (1 - Complex.I * ((w / (r ^ 2 + 1) : ℝ) : ℂ)) := by
      have hθ : (w * r : ℝ) / c = w / (r ^ 2 + 1) := by
        simp only [c]; field_simp [hr_pos.ne', (by positivity : r ^ 2 + 1 ≠ 0)]
      rw [← hθ]; push_cast
      have : (c : ℂ) * (1 - Complex.I * (((w : ℂ) * (r : ℂ)) / (c : ℂ))) =
          (c : ℂ) - Complex.I * ((w : ℂ) * (r : ℂ)) := by field_simp [hc_ne]
      rw [this]; linear_combination -(c : ℂ) * Complex.I_sq
    have h2 : -((((w * r : ℝ) : ℂ) + Complex.I * (c : ℂ)) ^ 2 / 2) +
        Complex.I * (y : ℂ) * (((w * r : ℝ) : ℂ) + Complex.I * (c : ℂ)) =
        ((c ^ 2 / 2 - c * y - (w * r) ^ 2 / 2 : ℝ) : ℂ) +
          Complex.I * ((w * r * (y - c) : ℝ) : ℂ) := by
      push_cast; linear_combination (-(c : ℂ) ^ 2 / 2 + (y : ℂ) * (c : ℂ)) * Complex.I_sq
    have hlog : Real.exp E = Real.exp (x ^ 2 / 2) * Real.exp (c ^ 2 / 2 - c * y) *
        Real.exp ((N : ℝ) / 2) * (c ^ N / (Real.sqrt (N : ℝ)) ^ N) := by
      rw [← hE_eq, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_natCast_mul,
        Real.exp_log (div_pos hc_pos hsqrtN_pos), div_pow]
    have hcoef_eq : c ^ N * Real.exp (c ^ 2 / 2 - c * y) =
        Real.exp (-(x ^ 2 / 2) - (N : ℝ) / 2) * (Real.sqrt (N : ℝ)) ^ N * Real.exp E := by
      have hsqN : (Real.sqrt (N : ℝ)) ^ N ≠ 0 := pow_ne_zero N hsqrtN_pos.ne'
      have hexp1 : Real.exp (-(x ^ 2 / 2) - (N : ℝ) / 2) *
          (Real.exp (x ^ 2 / 2) * Real.exp ((N : ℝ) / 2)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        simp [show -(x ^ 2 / 2) - (N : ℝ) / 2 + (x ^ 2 / 2 + (N : ℝ) / 2) = 0 by ring]
      rw [hlog]
      calc c ^ N * Real.exp (c ^ 2 / 2 - c * y)
          = (Real.exp (-(x ^ 2 / 2) - (N : ℝ) / 2) *
              (Real.exp (x ^ 2 / 2) * Real.exp ((N : ℝ) / 2))) *
              (c ^ N * Real.exp (c ^ 2 / 2 - c * y)) *
              ((Real.sqrt (N : ℝ)) ^ N / (Real.sqrt (N : ℝ)) ^ N) := by
            rw [hexp1, div_self hsqN, one_mul, mul_one]
        _ = _ := by ring
    dsimp only [g, edgeIntegrand, edgeExponent]
    rw [h1, h2, mul_pow, one_sub_I_mul_pow, ← Complex.ofReal_pow]
    have hfac : ((c ^ N : ℝ) : ℂ) *
        Complex.exp ((((N : ℝ) / 2 * Real.log (1 + (w / (r ^ 2 + 1)) ^ 2) : ℝ) : ℂ) -
            Complex.I * (((N : ℝ) * Real.arctan (w / (r ^ 2 + 1)) : ℝ) : ℂ)) *
          Complex.exp (((c ^ 2 / 2 - c * y - (w * r) ^ 2 / 2 : ℝ) : ℂ) +
            Complex.I * ((w * r * (y - c) : ℝ) : ℂ)) =
        ((c ^ N * Real.exp (c ^ 2 / 2 - c * y) : ℝ) : ℂ) *
          Complex.exp ((((N : ℝ) / 2 * Real.log (1 + (w / (r ^ 2 + 1)) ^ 2) -
              (w * r) ^ 2 / 2 : ℝ) : ℂ) +
            Complex.I * ((-(N : ℝ) * Real.arctan (w / (r ^ 2 + 1)) +
              w * r * (y - c) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_mul (c ^ N), Complex.ofReal_exp, mul_assoc ((c ^ N : ℝ) : ℂ),
        mul_assoc ((c ^ N : ℝ) : ℂ), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac, hcoef_eq]
    rw [Complex.ofReal_mul (Real.exp (-(x ^ 2 / 2) - (N : ℝ) / 2) * (Real.sqrt (N : ℝ)) ^ N),
      Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; dsimp only [E, c]; rw [hy_eq]; dsimp only [r]; push_cast; ring
  have hcov := Measure.integral_comp_mul_right g r
  rw [abs_of_pos (inv_pos.mpr hr_pos), Complex.real_smul] at hcov
  have hint_s : (∫ s : ℝ, g s).re =
      r * (Real.exp (-(x ^ 2 / 2) - (N : ℝ) / 2) * (Real.sqrt (N : ℝ)) ^ N) *
        (∫ w : ℝ, edgeIntegrand N u w).re := by
    have hne : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hs : ∫ s : ℝ, g s = (r : ℂ) * ∫ w : ℝ, g (w * r) := by
      rw [Complex.ofReal_inv] at hcov; rw [hcov]; field_simp [hne]
    rw [hs, integral_congr_ae (ae_of_all _ hg_shift), integral_const_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    ring
  rw [rescaledHermiteFunc_eq, TauCeti.hermiteFunction_def, hermite_mul_exp_eq_fourier_re,
    show x * Real.sqrt 2 = y from rfl, hermite_fourier_integral_shift N y c]
  change (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
      (1 / Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * (∫ s : ℝ, g s).re /
        Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi)) = _
  rw [hint_s]
  have hpre := stirling_prefactor_eq hN
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hexp_x : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2) - (N : ℝ) / 2) =
      Real.exp (-((N : ℝ) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_N2 : Real.exp ((N : ℝ) / 2) * Real.exp (-((N : ℝ) / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsqN_ne : (Real.sqrt (N : ℝ)) ^ N ≠ 0 := pow_ne_zero N hsqrtN_pos.ne'
  calc (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
        (1 / Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) *
          (r * (Real.exp (-(x ^ 2 / 2) - (N : ℝ) / 2) * (Real.sqrt (N : ℝ)) ^ N) *
            (∫ w : ℝ, edgeIntegrand N u w).re) /
          Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi))
      = ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
          (1 / (Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi)))) *
          r * (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2) - (N : ℝ) / 2)) *
          (Real.sqrt (N : ℝ)) ^ N * (∫ w : ℝ, edgeIntegrand N u w).re := by
        field_simp [TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero N, hpi_ne]
    _ = (edgePrefactor N * (rSixth N)⁻¹ * Real.exp ((N : ℝ) / 2) / (Real.sqrt (N : ℝ)) ^ N) *
          rSixth N * Real.exp (-((N : ℝ) / 2)) * (Real.sqrt (N : ℝ)) ^ N *
          (∫ w : ℝ, edgeIntegrand N u w).re := by rw [hpre, hexp_x]
    _ = edgePrefactor N * ((rSixth N)⁻¹ * rSixth N) *
          (Real.exp ((N : ℝ) / 2) * Real.exp (-((N : ℝ) / 2))) *
          ((Real.sqrt (N : ℝ)) ^ N / (Real.sqrt (N : ℝ)) ^ N) *
          (∫ w : ℝ, edgeIntegrand N u w).re := by ring
    _ = edgePrefactor N * (∫ w : ℝ, edgeIntegrand N u w).re := by
        rw [inv_mul_cancel₀ hr_pos.ne', hexp_N2, div_self hsqN_ne]; ring

private lemma norm_edgeIntegrand_le {N : ℕ} (hN : 1 ≤ N) (u w : ℝ) :
    ‖edgeIntegrand N u w‖ ≤
      Real.exp (1 / 3 - u + u ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by
  have hr2_ge : 1 ≤ (rSixth N) ^ 2 := one_le_pow₀ (one_le_rSixth hN)
  have hr6 := rSixth_six hN
  set r : ℝ := rSixth N
  set θ : ℝ := w / (r ^ 2 + 1)
  set E : ℝ := -r ^ 4 + r ^ 2 / 2 - u + u ^ 2 / (4 * r ^ 2) + (N : ℝ) * Real.log (1 + 1 / r ^ 2)
  have hE_le : E ≤ 1 / 3 - u + u ^ 2 / 4 := by
    have hu2 : u ^ 2 / (4 * r ^ 2) ≤ u ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg u]
    simp only [E]; linarith only [log_rSixth_le hN, hu2]
  have hw_le : (N : ℝ) / 2 * Real.log (1 + θ ^ 2) - (w * r) ^ 2 / 2 ≤ -(1 / 4 : ℝ) * w ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + θ ^ 2)] :
        Real.log (1 + θ ^ 2) ≤ θ ^ 2) (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
    have h2 : (N : ℝ) / 2 * θ ^ 2 - (w * r) ^ 2 / 2 =
        -w ^ 2 * ((2 * r ^ 4 + r ^ 2) / (2 * (r ^ 2 + 1) ^ 2)) := by
      rw [← hr6]; simp only [θ]; field_simp [(by positivity : r ^ 2 + 1 ≠ 0)]; ring
    have h3 : 1 / 4 ≤ (2 * r ^ 4 + r ^ 2) / (2 * (r ^ 2 + 1) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    nlinarith [sq_nonneg w]
  rw [edgeIntegrand, Complex.norm_exp, edgeExponent]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (add_le_add hE_le hw_le)

private lemma integrable_edgeIntegrand {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    Integrable (edgeIntegrand N u) := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    (Real.exp (1 / 3 - u + u ^ 2 / 4))).mono' ?_
    (ae_of_all _ fun w ↦ norm_edgeIntegrand_le hN u w)
  refine Continuous.aestronglyMeasurable ?_
  unfold edgeIntegrand edgeExponent
  refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).add ?_)
  · exact continuous_const.add ((continuous_const.mul
      (Continuous.log (by fun_prop) fun _ ↦ by positivity)).sub (by fun_prop))
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul (Real.continuous_arctan.comp (by fun_prop))).add (by fun_prop)))

private lemma norm_edgeExponent_sub_airyExponent_le {N : ℕ} (hN : 1 ≤ N)
    {R W u w : ℝ} (hu : |u| ≤ R) (hw : |w| ≤ W) :
    ‖edgeExponent N u w - airyExponent u w‖ ≤
      ((1 + R ^ 2) / 4 + (5 * W ^ 2 / 2 + W ^ 4 / 4) + (W ^ 5 / 5 + W ^ 3 + W)) *
        (N : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hr_pos := rSixth_pos hN
  have hr2_ge : 1 ≤ (rSixth N) ^ 2 := one_le_pow₀ (one_le_rSixth hN)
  have hr6 := rSixth_six hN
  set r : ℝ := rSixth N
  set invR2 : ℝ := 1 / r ^ 2
  have hinv_pos : 0 < invR2 := by positivity
  have hinv_eq : invR2 = (N : ℝ) ^ (-(1 : ℝ) / 3) := invR2_eq hN
  set θ : ℝ := w / (r ^ 2 + 1)
  have hR_nn : 0 ≤ R := (abs_nonneg u).trans hu
  have hW_nn : 0 ≤ W := (abs_nonneg w).trans hw
  have hu2_le : u ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hw2_le : w ^ 2 ≤ W ^ 2 := by
    rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hw3_le : |w| ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ (abs_nonneg w) hw 3
  have hw4_le : w ^ 4 ≤ W ^ 4 := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, show W ^ 4 = (W ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg w) hw2_le 2
  have hw5_le : |w| ^ 5 ≤ W ^ 5 := pow_le_pow_left₀ (abs_nonneg w) hw 5
  have hE_diff : |(-r ^ 4 + r ^ 2 / 2 - u + u ^ 2 / (4 * r ^ 2) +
      (N : ℝ) * Real.log (1 + 1 / r ^ 2)) - (1 / 3 - u)| ≤ ((1 + R ^ 2) / 4) * invR2 := by
    have hq := mul_le_mul_of_nonneg_left (quartic_le_log_one_add (t := invR2) hinv_pos.le)
      hNpos.le
    have hq_eq : (N : ℝ) * (invR2 - invR2 ^ 2 / 2 + invR2 ^ 3 / 3 - invR2 ^ 4 / 4) =
        r ^ 4 - r ^ 2 / 2 + 1 / 3 - (1 / 4 : ℝ) * invR2 := by
      rw [← hr6]; simp only [invR2]; field_simp [hr_pos.ne']
    have hcube := log_rSixth_le hN
    have hu2_term : 0 ≤ u ^ 2 / (4 * r ^ 2) ∧ u ^ 2 / (4 * r ^ 2) ≤ (R ^ 2 / 4) * invR2 := by
      refine ⟨by positivity, ?_⟩
      rw [show u ^ 2 / (4 * r ^ 2) = u ^ 2 / 4 * invR2 by simp only [invR2]; ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu2_le (by norm_num))
        hinv_pos.le
    rw [abs_le]
    constructor <;> linarith only [hq, hq_eq, hcube, hu2_term.1, hu2_term.2, hinv_pos]
  have hW_diff : |((N : ℝ) / 2 * Real.log (1 + θ ^ 2) - (w * r) ^ 2 / 2) - (-w ^ 2)| ≤
      (5 * W ^ 2 / 2 + W ^ 4 / 4) * invR2 := by
    set lin : ℝ := (N : ℝ) / 2 * θ ^ 2 - (w * r) ^ 2 / 2
    have hlog_up : (N : ℝ) / 2 * Real.log (1 + θ ^ 2) - (w * r) ^ 2 / 2 ≤ lin := by
      have h := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + θ ^ 2)] :
          Real.log (1 + θ ^ 2) ≤ θ ^ 2) (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
      simp only [lin]; linarith
    have hlog_lo : lin - (N : ℝ) / 2 * ((θ ^ 2) ^ 2 / 2) ≤
        (N : ℝ) / 2 * Real.log (1 + θ ^ 2) - (w * r) ^ 2 / 2 := by
      have h := mul_le_mul_of_nonneg_left (quad_le_log_one_add (t := θ ^ 2) (by positivity))
        (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
      simp only [lin]; linarith
    have hlin_eq : lin - (-w ^ 2) = w ^ 2 * ((3 * r ^ 2 + 2) / (2 * (r ^ 2 + 1) ^ 2)) := by
      simp only [lin, θ]; rw [← hr6]; field_simp [(by positivity : r ^ 2 + 1 ≠ 0)]; ring
    have hlin_bounds : 0 ≤ lin - (-w ^ 2) ∧ lin - (-w ^ 2) ≤ (5 * W ^ 2 / 2) * invR2 := by
      rw [hlin_eq]
      refine ⟨by positivity, ?_⟩
      have hden : 2 * r ^ 4 ≤ 2 * (r ^ 2 + 1) ^ 2 := by nlinarith
      have hnum : 3 * r ^ 2 + 2 ≤ 5 * r ^ 2 := by linarith
      have hrat : (3 * r ^ 2 + 2) / (2 * (r ^ 2 + 1) ^ 2) ≤ 5 / 2 * invR2 := by
        simp only [invR2]
        rw [show 5 / 2 * (1 / r ^ 2) = (5 * r ^ 2) / (2 * r ^ 4) by
          field_simp [hr_pos.ne']]
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      calc w ^ 2 * ((3 * r ^ 2 + 2) / (2 * (r ^ 2 + 1) ^ 2))
          ≤ W ^ 2 * (5 / 2 * invR2) := mul_le_mul hw2_le hrat (by positivity) (by positivity)
        _ = (5 * W ^ 2 / 2) * invR2 := by ring
    have hquad_le : (N : ℝ) / 2 * ((θ ^ 2) ^ 2 / 2) ≤ (W ^ 4 / 4) * invR2 := by
      have heq : (N : ℝ) / 2 * ((θ ^ 2) ^ 2 / 2) =
          w ^ 4 / 4 * (r ^ 6 / (r ^ 2 + 1) ^ 4) := by
        rw [← hr6]; simp only [θ]; field_simp [(by positivity : r ^ 2 + 1 ≠ 0)]; ring
      have hden : r ^ 8 ≤ (r ^ 2 + 1) ^ 4 :=
        (show r ^ 8 = (r ^ 2) ^ 4 by ring).trans_le
          (pow_le_pow_left₀ (by positivity) (by linarith) 4)
      have hrat : r ^ 6 / (r ^ 2 + 1) ^ 4 ≤ invR2 := by
        simp only [invR2]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      rw [heq]
      calc w ^ 4 / 4 * (r ^ 6 / (r ^ 2 + 1) ^ 4)
          ≤ W ^ 4 / 4 * invR2 :=
            mul_le_mul (div_le_div_of_nonneg_right hw4_le (by norm_num)) hrat
              (by positivity) (by positivity)
        _ = (W ^ 4 / 4) * invR2 := by ring
    have hquad_nn : 0 ≤ (N : ℝ) / 2 * ((θ ^ 2) ^ 2 / 2) := by positivity
    rw [abs_le]
    constructor <;> linarith only [hlog_up, hlog_lo, hlin_bounds.1, hlin_bounds.2, hquad_le,
      hquad_nn, hinv_pos]
  have him_diff : |(-(N : ℝ) * Real.arctan θ + (w * r) * (2 * r ^ 3 + u / r - (r ^ 3 + r))) -
      (w ^ 3 / 3 + (u - 1) * w)| ≤ (W ^ 5 / 5 + W ^ 3 + W) * invR2 := by
    set linIm : ℝ := (w ^ 3 / 3) * ((1 + invR2) ^ 3)⁻¹ + u * w - w * (1 + invR2)⁻¹
    have halg : -(N : ℝ) * (θ - θ ^ 3 / 3) +
        (w * r) * (2 * r ^ 3 + u / r - (r ^ 3 + r)) = linIm := by
      rw [← hr6]; simp only [θ, invR2, linIm]
      field_simp [hr_pos.ne', (by positivity : r ^ 2 + 1 ≠ 0)]; ring
    have harctan_err : |(-(N : ℝ) * Real.arctan θ +
        (w * r) * (2 * r ^ 3 + u / r - (r ^ 3 + r))) - linIm| ≤ (W ^ 5 / 5) * invR2 := by
      rw [show (-(N : ℝ) * Real.arctan θ + (w * r) * (2 * r ^ 3 + u / r - (r ^ 3 + r))) - linIm =
          -(N : ℝ) * (Real.arctan θ - (θ - θ ^ 3 / 3)) by linarith only [halg],
        abs_mul, abs_neg, abs_of_pos hNpos]
      refine (mul_le_mul_of_nonneg_left (abs_arctan_sub_cubic_le θ) hNpos.le).trans ?_
      rw [show |θ| = |w| / (r ^ 2 + 1) by
          simp only [θ, abs_div, abs_of_pos (by positivity : 0 < r ^ 2 + 1)],
        div_pow, ← hr6, show r ^ 6 * (|w| ^ 5 / (r ^ 2 + 1) ^ 5 / 5) =
          (|w| ^ 5 / 5) * (r ^ 6 / (r ^ 2 + 1) ^ 5) by ring]
      have hden : r ^ 10 ≤ (r ^ 2 + 1) ^ 5 :=
        (show r ^ 10 = (r ^ 2) ^ 5 by ring).trans_le
          (pow_le_pow_left₀ (by positivity) (by linarith) 5)
      have hrat : r ^ 6 / (r ^ 2 + 1) ^ 5 ≤ invR2 := by
        simp only [invR2]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc r ^ 6 * r ^ 2 = r ^ 8 := by ring
          _ ≤ r ^ 10 := by
              rw [show r ^ 8 = r ^ 8 * 1 by ring, show r ^ 10 = r ^ 8 * r ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left hr2_ge (by positivity)
          _ ≤ 1 * (r ^ 2 + 1) ^ 5 := by rw [one_mul]; exact hden
      exact mul_le_mul (div_le_div_of_nonneg_right hw5_le (by norm_num)) hrat
        (by positivity) (by positivity)
    have hinv1 : |(1 + invR2)⁻¹ - 1| ≤ invR2 := by
      have heq : (1 + invR2)⁻¹ - 1 = -(invR2 / (1 + invR2)) := by
        field_simp [(by positivity : 1 + invR2 ≠ 0)]; ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_self hinv_pos.le (by linarith)
    have hinv3 : |((1 + invR2) ^ 3)⁻¹ - 1| ≤ 3 * invR2 := by
      set a : ℝ := (1 + invR2)⁻¹
      have ha_pos : 0 < a := by positivity
      have ha_le1 : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have heq : ((1 + invR2) ^ 3)⁻¹ - 1 = -(1 - a) * (1 + a + a ^ 2) := by
        simp only [a]; rw [inv_pow]; field_simp [(by positivity : 1 + invR2 ≠ 0)]; ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
      have h1a : 1 - a ≤ invR2 := by
        have := hinv1
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at this
        exact this
      have hsum : 1 + a + a ^ 2 ≤ 3 := by nlinarith
      exact (mul_le_mul h1a hsum (by positivity) hinv_pos.le).trans_eq (mul_comm _ _)
    have hlin_err : |linIm - (w ^ 3 / 3 + (u - 1) * w)| ≤ (W ^ 3 + W) * invR2 := by
      rw [show linIm - (w ^ 3 / 3 + (u - 1) * w) =
          (w ^ 3 / 3) * (((1 + invR2) ^ 3)⁻¹ - 1) - w * ((1 + invR2)⁻¹ - 1) by
            simp only [linIm]; ring]
      calc |(w ^ 3 / 3) * (((1 + invR2) ^ 3)⁻¹ - 1) - w * ((1 + invR2)⁻¹ - 1)|
          ≤ |(w ^ 3 / 3) * (((1 + invR2) ^ 3)⁻¹ - 1)| + |w * ((1 + invR2)⁻¹ - 1)| :=
            abs_sub _ _
        _ = (|w| ^ 3 / 3) * |((1 + invR2) ^ 3)⁻¹ - 1| + |w| * |(1 + invR2)⁻¹ - 1| := by
            simp only [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        _ ≤ (W ^ 3 / 3) * (3 * invR2) + W * invR2 := by gcongr
        _ = (W ^ 3 + W) * invR2 := by ring
    calc |(-(N : ℝ) * Real.arctan θ +
            (w * r) * (2 * r ^ 3 + u / r - (r ^ 3 + r))) - (w ^ 3 / 3 + (u - 1) * w)|
        ≤ |(-(N : ℝ) * Real.arctan θ + (w * r) * (2 * r ^ 3 + u / r - (r ^ 3 + r))) - linIm| +
            |linIm - (w ^ 3 / 3 + (u - 1) * w)| := abs_sub_le _ _ _
      _ ≤ (W ^ 5 / 5) * invR2 + (W ^ 3 + W) * invR2 := add_le_add harctan_err hlin_err
      _ = (W ^ 5 / 5 + W ^ 3 + W) * invR2 := by ring
  have hre : |(edgeExponent N u w - airyExponent u w).re| ≤
      ((1 + R ^ 2) / 4 + (5 * W ^ 2 / 2 + W ^ 4 / 4)) * invR2 := by
    simp only [edgeExponent, airyExponent, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero]
    rw [show (-(rSixth N) ^ 4 + (rSixth N) ^ 2 / 2 - u + u ^ 2 / (4 * (rSixth N) ^ 2) +
          (N : ℝ) * Real.log (1 + 1 / (rSixth N) ^ 2) +
          ((N : ℝ) / 2 * Real.log (1 + (w / ((rSixth N) ^ 2 + 1)) ^ 2) -
            (w * rSixth N) ^ 2 / 2)) -
          (-w ^ 2 + 1 / 3 - u) =
        ((-(rSixth N) ^ 4 + (rSixth N) ^ 2 / 2 - u + u ^ 2 / (4 * (rSixth N) ^ 2) +
          (N : ℝ) * Real.log (1 + 1 / (rSixth N) ^ 2)) - (1 / 3 - u)) +
        (((N : ℝ) / 2 * Real.log (1 + θ ^ 2) - (w * r) ^ 2 / 2) - (-w ^ 2)) by
      simp only [r, θ]; ring]
    exact (abs_add_le _ _).trans ((add_le_add hE_diff hW_diff).trans_eq (by ring))
  have him : |(edgeExponent N u w - airyExponent u w).im| ≤
      (W ^ 5 / 5 + W ^ 3 + W) * invR2 := by
    simp only [edgeExponent, airyExponent, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
      zero_add]
    exact him_diff
  have hnorm : ‖edgeExponent N u w - airyExponent u w‖ ≤
      |(edgeExponent N u w - airyExponent u w).re| +
        |(edgeExponent N u w - airyExponent u w).im| := by
    set d := edgeExponent N u w - airyExponent u w
    calc ‖d‖ = ‖(d.re : ℂ) + (d.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(d.re : ℂ)‖ + ‖(d.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |d.re| + |d.im| := by simp [Complex.norm_real]
  calc ‖edgeExponent N u w - airyExponent u w‖
      ≤ |(edgeExponent N u w - airyExponent u w).re| +
          |(edgeExponent N u w - airyExponent u w).im| := hnorm
    _ ≤ ((1 + R ^ 2) / 4 + (5 * W ^ 2 / 2 + W ^ 4 / 4)) * invR2 +
          (W ^ 5 / 5 + W ^ 3 + W) * invR2 := add_le_add hre him
    _ = ((1 + R ^ 2) / 4 + (5 * W ^ 2 / 2 + W ^ 4 / 4) + (W ^ 5 / 5 + W ^ 3 + W)) *
          (N : ℝ) ^ (-(1 : ℝ) / 3) := by rw [hinv_eq]; ring

private lemma outer_tail_bound {M₀ W : ℝ} (hM₀ : 0 ≤ M₀) (hW : 0 ≤ W) {f : ℝ → ℂ}
    (hf_int : Integrable f)
    (hf_bd : ∀ w : ℝ, ‖f w‖ ≤ M₀ * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) :
    ‖∫ w in (Icc (-W) W)ᶜ, f w‖ ≤
      M₀ * Real.sqrt (8 * Real.pi) * Real.exp (-(1 / 8 : ℝ) * W ^ 2) := by
  set C : ℝ := M₀ * Real.exp (-(1 / 8 : ℝ) * W ^ 2)
  have hdom : Integrable (fun w : ℝ ↦ C * Real.exp (-(1 / 8 : ℝ) * w ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul C
  have hpt : ∀ w ∈ (Icc (-W) W)ᶜ,
      ‖f w‖ ≤ C * Real.exp (-(1 / 8 : ℝ) * w ^ 2) := fun w hw ↦ by
    have hW_lt : W < |w| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hW2 : W ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs w]; exact pow_le_pow_left₀ hW hW_lt.le 2
    have hexp : Real.exp (-(1 / 4 : ℝ) * w ^ 2) ≤
        Real.exp (-(1 / 8 : ℝ) * W ^ 2) * Real.exp (-(1 / 8 : ℝ) * w ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc ‖f w‖ ≤ M₀ * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := hf_bd w
      _ ≤ M₀ * (Real.exp (-(1 / 8 : ℝ) * W ^ 2) * Real.exp (-(1 / 8 : ℝ) * w ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp hM₀
      _ = C * Real.exp (-(1 / 8 : ℝ) * w ^ 2) := by simp only [C]; ring
  have hle : ‖∫ w in (Icc (-W) W)ᶜ, f w‖ ≤
      ∫ w : ℝ, C * Real.exp (-(1 / 8 : ℝ) * w ^ 2) :=
    (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on hf_int.norm.integrableOn hdom.integrableOn
        measurableSet_Icc.compl hpt).trans <|
        setIntegral_le_integral hdom (ae_of_all _ fun w ↦ by positivity)
  rw [integral_const_mul, integral_gaussian (1 / 8 : ℝ),
    show Real.pi / (1 / 8 : ℝ) = 8 * Real.pi by ring] at hle
  exact hle.trans_eq (by simp only [C]; ring)

/-- **Uniform Airy edge convergence**: `rescaledHermiteFunc N N u` converges uniformly to
`Real.airyAi u` on every compact interval `[a, b] ⊂ ℝ`. -/
theorem tendstoUniformlyOn_rescaledHermiteFunc_airyAi (a b : ℝ) :
    TendstoUniformlyOn (fun N u ↦ rescaledHermiteFunc N N u) Real.airyAi atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set R : ℝ := max |a| |b|
  have hR_nn : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  set M₀ : ℝ := Real.exp (1 / 3 + R + R ^ 2 / 4)
  have hM₀_pos : 0 < M₀ := Real.exp_pos _
  set K_out : ℝ := (2 * Real.pi)⁻¹ * (2 * M₀ * Real.sqrt (8 * Real.pi))
  have hKout_pos : 0 < K_out := by positivity
  set W : ℝ := max 1 (Real.sqrt (8 * (3 * K_out / ε + 1)))
  have hW_ge1 : 1 ≤ W := le_max_left _ _
  have hW_pos : 0 < W := by linarith
  have hW_tail : K_out * Real.exp (-(1 / 8 : ℝ) * W ^ 2) < ε / 3 := by
    have hsq : 8 * (3 * K_out / ε + 1) ≤ W ^ 2 := by
      have harg_nn : 0 ≤ 8 * (3 * K_out / ε + 1) := by positivity
      calc 8 * (3 * K_out / ε + 1) = (Real.sqrt (8 * (3 * K_out / ε + 1))) ^ 2 :=
            (Real.sq_sqrt harg_nn).symm
        _ ≤ W ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have hexp_ge : 3 * K_out / ε + 1 ≤ Real.exp (W ^ 2 / 8) :=
      (by linarith : 3 * K_out / ε + 1 ≤ W ^ 2 / 8 + 1).trans (Real.add_one_le_exp (W ^ 2 / 8))
    have hexp_lt : Real.exp (-(1 / 8 : ℝ) * W ^ 2) < ε / (3 * K_out) := by
      rw [show -(1 / 8 : ℝ) * W ^ 2 = -(W ^ 2 / 8) by ring, Real.exp_neg,
        inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
      have hpos_rhs : 0 < 3 * K_out / ε := by positivity
      have h1 : 3 * K_out / ε < Real.exp (W ^ 2 / 8) := by linarith
      calc 1 = (ε / (3 * K_out)) * (3 * K_out / ε) := by
            field_simp [hε.ne', hKout_pos.ne']
        _ < (ε / (3 * K_out)) * Real.exp (W ^ 2 / 8) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
    calc K_out * Real.exp (-(1 / 8 : ℝ) * W ^ 2)
        < K_out * (ε / (3 * K_out)) := mul_lt_mul_of_pos_left hexp_lt hKout_pos
      _ = ε / 3 := by field_simp [hKout_pos.ne']
  set B_Ai : ℝ := Real.exp (1 / 3 + R) * Real.sqrt Real.pi + 1
  have hB_Ai_pos : 0 < B_Ai := by positivity
  set C₁ : ℝ := (1 + R ^ 2) / 4 + (5 * W ^ 2 / 2 + W ^ 4 / 4) + (W ^ 5 / 5 + W ^ 3 + W)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  set K_in : ℝ := (2 * Real.pi)⁻¹ * (2 * W * (2 * M₀ * C₁))
  have hKin_nn : 0 ≤ K_in := by positivity
  have htend_rpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hev_1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hev_pref : ∀ᶠ N : ℕ in atTop, |edgePrefactor N - (2 * Real.pi)⁻¹| * B_Ai < ε / 3 := by
    have hsub := tendsto_edgePrefactor.sub (tendsto_const_nhds (x := (2 * Real.pi)⁻¹))
    rw [sub_self] at hsub
    have hlim : Tendsto (fun N : ℕ ↦ |edgePrefactor N - (2 * Real.pi)⁻¹| * B_Ai) atTop (𝓝 0) := by
      simpa using (hsub.abs).mul_const B_Ai
    exact (tendsto_order.mp hlim).2 (ε / 3) (by linarith)
  have hev_C1 : ∀ᶠ N : ℕ in atTop, C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 := by
    have hlim : Tendsto (fun N : ℕ ↦ C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa using htend_rpow.const_mul C₁
    exact ((tendsto_order.mp hlim).2 1 zero_lt_one).mono fun _ h ↦ h.le
  have hev_in : ∀ᶠ N : ℕ in atTop, K_in * (N : ℝ) ^ (-(1 : ℝ) / 3) < ε / 3 := by
    have hlim : Tendsto (fun N : ℕ ↦ K_in * (N : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa using htend_rpow.const_mul K_in
    exact (tendsto_order.mp hlim).2 (ε / 3) (by linarith)
  filter_upwards [hev_1, hev_pref, hev_C1, hev_in] with N hN1 hpref hC1_le hin u hu
  have huR : |u| ≤ R := abs_le.mpr ⟨by linarith [hu.1, neg_abs_le a, le_max_left |a| |b|],
    by linarith [hu.2, le_abs_self b, le_max_right |a| |b|]⟩
  have hAi_bd : ∀ w : ℝ, ‖airyIntegrand u w‖ ≤ M₀ * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := fun w ↦ by
    rw [norm_airyIntegrand]
    have hexp_u : 1 / 3 - u ≤ 1 / 3 + R + R ^ 2 / 4 := by
      linarith [(abs_le.mp huR).1, sq_nonneg R]
    have hexp_w : -w ^ 2 ≤ -(1 / 4 : ℝ) * w ^ 2 := by nlinarith [sq_nonneg w]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hedge_bd : ∀ w : ℝ, ‖edgeIntegrand N u w‖ ≤
      M₀ * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := fun w ↦ by
    refine (norm_edgeIntegrand_le hN1 u w).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hu2 : u ^ 2 ≤ R ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) huR 2
    linarith [(abs_le.mp huR).1]
  have hIAi_bd : |(∫ w : ℝ, airyIntegrand u w).re| ≤ B_Ai := by
    have hint : ∫ w : ℝ, ‖airyIntegrand u w‖ ≤ Real.exp (1 / 3 + R) * Real.sqrt Real.pi := by
      have hdom : Integrable (fun w : ℝ ↦ Real.exp (1 / 3 + R) * Real.exp (-(1 : ℝ) * w ^ 2)) :=
        (integrable_exp_neg_mul_sq one_pos).const_mul _
      have hle := integral_mono (integrable_airyIntegrand u).norm hdom fun w ↦ by
        rw [norm_airyIntegrand, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp huR).1])
      rwa [integral_const_mul, integral_gaussian (1 : ℝ), div_one] at hle
    exact ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)).trans
      (hint.trans (by simp only [B_Ai]; linarith))
  have hinner_bd : ‖∫ w in Icc (-W) W, (edgeIntegrand N u w - airyIntegrand u w)‖ ≤
      2 * W * (2 * M₀ * C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by
    have hpt : ∀ w ∈ Icc (-W) W,
        ‖edgeIntegrand N u w - airyIntegrand u w‖ ≤
          2 * M₀ * C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3) := fun w hw ↦ by
      have hwW : |w| ≤ W := abs_le.mpr hw
      set d : ℂ := edgeExponent N u w - airyExponent u w
      have hd_bd : ‖d‖ ≤ C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
        norm_edgeExponent_sub_airyExponent_le hN1 huR hwW
      have hexp_d : ‖Complex.exp d - 1‖ ≤ 2 * ‖d‖ := by
        have hbd := Complex.exp_bound (x := d) (hd_bd.trans hC1_le) (n := 1) one_pos
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, pow_one, Nat.succ_eq_add_one, Nat.factorial_one,
          mul_one, inv_one] at hbd
        norm_num at hbd
        linarith
      have hfac : edgeIntegrand N u w - airyIntegrand u w =
          airyIntegrand u w * (Complex.exp d - 1) := by
        rw [edgeIntegrand, airyIntegrand_eq_exp, mul_sub, mul_one, ← Complex.exp_add]
        congr 2; simp only [d]; ring
      have hAi_w : ‖airyIntegrand u w‖ ≤ M₀ := by
        rw [norm_airyIntegrand]
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp huR).1, sq_nonneg w, sq_nonneg R])
      rw [hfac, norm_mul]
      calc ‖airyIntegrand u w‖ * ‖Complex.exp d - 1‖
          ≤ M₀ * (2 * (C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3))) :=
            mul_le_mul hAi_w (hexp_d.trans (mul_le_mul_of_nonneg_left hd_bd (by norm_num)))
              (norm_nonneg _) hM₀_pos.le
        _ = 2 * M₀ * C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3) := by ring
    have hdiff_int : IntegrableOn (fun w ↦ ‖edgeIntegrand N u w - airyIntegrand u w‖)
        (Icc (-W) W) :=
      ((integrable_edgeIntegrand hN1 u).sub (integrable_airyIntegrand u)).norm.integrableOn
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ 2 * M₀ * C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3))
        (Icc (-W) W) :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hmono := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hdiff_int hconst_int measurableSet_Icc hpt)
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)] at hmono
    exact hmono.trans_eq (by ring)
  have hint_diff : |(∫ w : ℝ, edgeIntegrand N u w).re - (∫ w : ℝ, airyIntegrand u w).re| ≤
      2 * W * (2 * M₀ * C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3)) +
        2 * (M₀ * Real.sqrt (8 * Real.pi) * Real.exp (-(1 / 8 : ℝ) * W ^ 2)) := by
    have hs1 := (integral_add_compl (measurableSet_Icc (a := -W) (b := W))
      (integrable_edgeIntegrand hN1 u)).symm
    have hs2 := (integral_add_compl (measurableSet_Icc (a := -W) (b := W))
      (integrable_airyIntegrand u)).symm
    have heq : (∫ w : ℝ, edgeIntegrand N u w) - (∫ w : ℝ, airyIntegrand u w) =
        (∫ w in Icc (-W) W, (edgeIntegrand N u w - airyIntegrand u w)) +
          ((∫ w in (Icc (-W) W)ᶜ, edgeIntegrand N u w) -
            (∫ w in (Icc (-W) W)ᶜ, airyIntegrand u w)) := by
      rw [hs1, hs2, integral_sub (integrable_edgeIntegrand hN1 u).integrableOn
        (integrable_airyIntegrand u).integrableOn]
      ring
    have ho1 := outer_tail_bound hM₀_pos.le hW_pos.le (integrable_edgeIntegrand hN1 u) hedge_bd
    have ho2 := outer_tail_bound hM₀_pos.le hW_pos.le (integrable_airyIntegrand u) hAi_bd
    rw [← Complex.sub_re]
    calc |((∫ w : ℝ, edgeIntegrand N u w) - ∫ w : ℝ, airyIntegrand u w).re|
        ≤ ‖(∫ w : ℝ, edgeIntegrand N u w) - ∫ w : ℝ, airyIntegrand u w‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖∫ w in Icc (-W) W, (edgeIntegrand N u w - airyIntegrand u w)‖ +
            (‖∫ w in (Icc (-W) W)ᶜ, edgeIntegrand N u w‖ +
              ‖∫ w in (Icc (-W) W)ᶜ, airyIntegrand u w‖) := by
          rw [heq]; refine (norm_add_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith only [hinner_bd, ho1, ho2]
  have hAi_eq : Real.airyAi u = (2 * Real.pi)⁻¹ * (∫ w : ℝ, airyIntegrand u w).re := by
    rw [← airyEdgeFunc_eq_airyAi]; exact airyEdgeFunc_eq u
  rw [Real.dist_eq, abs_sub_comm, rescaledHermiteFunc_eq_edgeIntegral hN1, hAi_eq]
  rw [show edgePrefactor N * (∫ w : ℝ, edgeIntegrand N u w).re -
        (2 * Real.pi)⁻¹ * (∫ w : ℝ, airyIntegrand u w).re =
      edgePrefactor N * ((∫ w : ℝ, edgeIntegrand N u w).re - (∫ w : ℝ, airyIntegrand u w).re) +
        (edgePrefactor N - (2 * Real.pi)⁻¹) * (∫ w : ℝ, airyIntegrand u w).re by ring]
  have hterm1 : edgePrefactor N *
      |(∫ w : ℝ, edgeIntegrand N u w).re - (∫ w : ℝ, airyIntegrand u w).re| <
      ε / 3 + ε / 3 := by
    calc edgePrefactor N *
          |(∫ w : ℝ, edgeIntegrand N u w).re - (∫ w : ℝ, airyIntegrand u w).re|
        ≤ (2 * Real.pi)⁻¹ *
            |(∫ w : ℝ, edgeIntegrand N u w).re - (∫ w : ℝ, airyIntegrand u w).re| :=
          mul_le_mul_of_nonneg_right (edgePrefactor_le hN1) (abs_nonneg _)
      _ ≤ (2 * Real.pi)⁻¹ *
            (2 * W * (2 * M₀ * C₁ * (N : ℝ) ^ (-(1 : ℝ) / 3)) +
              2 * (M₀ * Real.sqrt (8 * Real.pi) * Real.exp (-(1 / 8 : ℝ) * W ^ 2))) :=
          mul_le_mul_of_nonneg_left hint_diff (by positivity)
      _ = K_in * (N : ℝ) ^ (-(1 : ℝ) / 3) + K_out * Real.exp (-(1 / 8 : ℝ) * W ^ 2) := by
          simp only [K_in, K_out]; ring
      _ < ε / 3 + ε / 3 := add_lt_add hin hW_tail
  have hterm2 : |edgePrefactor N - (2 * Real.pi)⁻¹| * |(∫ w : ℝ, airyIntegrand u w).re| <
      ε / 3 :=
    (mul_le_mul_of_nonneg_left hIAi_bd (abs_nonneg _)).trans_lt hpref
  calc |edgePrefactor N * ((∫ w : ℝ, edgeIntegrand N u w).re - (∫ w : ℝ, airyIntegrand u w).re) +
          (edgePrefactor N - (2 * Real.pi)⁻¹) * (∫ w : ℝ, airyIntegrand u w).re|
      ≤ edgePrefactor N * |(∫ w : ℝ, edgeIntegrand N u w).re - (∫ w : ℝ, airyIntegrand u w).re| +
          |edgePrefactor N - (2 * Real.pi)⁻¹| * |(∫ w : ℝ, airyIntegrand u w).re| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (edgePrefactor_pos hN1)]
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add hterm1 hterm2
    _ = ε := by ring

end ProbabilityTheory

namespace Real

open TauCeti

/-! ### Edge lower bound and small-scale bulk cosine asymptotic -/

private lemma rescaledHermiteFunc_eq' (N n : ℕ) (u : ℝ) :
    ProbabilityTheory.rescaledHermiteFunc N n u =
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
        hermiteFunction n (ProbabilityTheory.gueEdgeScale N u) :=
  rfl

/-- **Uniform turning-point lower bound at the soft edge**: there exist `u₀ ∈ (0, 1)`, `c > 0`,
and `N₀ : ℕ` such that `|ψ_k(x_k(u))| ≥ c k^{-1/12}` for all `k ≥ N₀` and all `u ∈ [-u₀, u₀]`. -/
theorem exists_abs_hermiteFunction_edge_lower :
    ∃ u₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ u ∈ Set.Icc (-u₀) u₀,
      c * (k : ℝ) ^ (-(1 / 12 : ℝ)) ≤
        |hermiteFunction k (ProbabilityTheory.gueEdgeScale k u)| := by
  have hAi0 : 0 < Real.airyAi 0 := ProbabilityTheory.airyAi_pos_of_nonneg le_rfl
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_airyAi.continuousAt (x := 0)) (Real.airyAi 0 / 2) (half_pos hAi0)
  set u₀ : ℝ := min (1 / 2) (r / 2)
  have hu₀_pos : 0 < u₀ := lt_min (by norm_num) (half_pos hr_pos)
  have hu₀_lt1 : u₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (ProbabilityTheory.tendstoUniformlyOn_rescaledHermiteFunc_airyAi (-u₀) u₀)
    (Real.airyAi 0 / 4) (by linarith)
  rw [eventually_atTop] at hunif
  obtain ⟨N₁, hN₁⟩ := hunif
  set c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) * (Real.airyAi 0 / 4)
  refine ⟨u₀, ⟨hu₀_pos, hu₀_lt1⟩, c, by positivity, max N₁ 1, fun k hk u hu ↦ ?_⟩
  have hkN1 : N₁ ≤ k := (le_max_left N₁ 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right N₁ 1).trans hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hu_dist : dist u 0 < r := by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hu).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos))
  have hAi_u : Real.airyAi 0 / 2 ≤ Real.airyAi u := by
    have hd := hr hu_dist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hres_u : Real.airyAi 0 / 4 ≤ ProbabilityTheory.rescaledHermiteFunc k k u := by
    have hd := hN₁ k hkN1 u hu
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  rw [rescaledHermiteFunc_eq'] at hres_u
  have hscale_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ (-(1 / 12 : ℝ)) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hres_u hscale_pos.le
  have h2_id : (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hk_id : (k : ℝ) ^ (-(1 / 12 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 12) = 1 := by
    rw [← Real.rpow_add hkpos]; norm_num
  have hrhs : (2 : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ (-(1 / 12 : ℝ)) *
      ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 12) *
        hermiteFunction k (ProbabilityTheory.gueEdgeScale k u)) =
      hermiteFunction k (ProbabilityTheory.gueEdgeScale k u) := by
    calc _ = ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 4)) *
            ((k : ℝ) ^ (-(1 / 12 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 12)) *
            hermiteFunction k (ProbabilityTheory.gueEdgeScale k u) := by ring
      _ = _ := by rw [h2_id, hk_id, one_mul, one_mul]
  rw [hrhs] at hprod
  exact (hprod.trans (le_abs_self _)).trans_eq' (by simp only [c]; ring)

private lemma nonneg_of_hasDerivAt_nonneg' {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f' x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t :=
  hf0.trans <| monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hf' x (interior_subset hx))
    (by simp) ht ht

private lemma abs_sub_sin_le' (θ : ℝ) : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 := by
  have hpos_case : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x ∧ x - Real.sin x ≤ x ^ 3 / 6 := by
    intro x hx
    have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y - Real.sin y := fun y hy ↦
      nonneg_of_hasDerivAt_nonneg' (f := fun z ↦ z - Real.sin z) (f' := fun z ↦ 1 - Real.cos z)
        (by simp) (fun z _ ↦ (hasDerivAt_id' z).fun_sub (Real.hasDerivAt_sin z))
        (fun z _ ↦ by linarith [Real.cos_le_one z]) hy
    have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 2 / 2 - 1 + Real.cos y := fun y hy ↦
      nonneg_of_hasDerivAt_nonneg' (f := fun z ↦ z ^ 2 / 2 - 1 + Real.cos z)
        (f' := fun z ↦ z - Real.sin z) (by simp)
        (fun z _ ↦ by
          refine ((((hasDerivAt_pow 2 z).div_const 2).sub_const 1).fun_add
            (Real.hasDerivAt_cos z)).congr_deriv ?_
          ring)
        (fun z hz ↦ h1 z (Set.mem_Ici.mp hz)) hy
    have h3 : 0 ≤ x ^ 3 / 6 - (x - Real.sin x) :=
      nonneg_of_hasDerivAt_nonneg' (f := fun z ↦ z ^ 3 / 6 - (z - Real.sin z))
        (f' := fun z ↦ z ^ 2 / 2 - 1 + Real.cos z) (by simp)
        (fun z _ ↦ by
          refine (((hasDerivAt_pow 3 z).div_const 6).fun_sub
            ((hasDerivAt_id' z).fun_sub (Real.hasDerivAt_sin z))).congr_deriv ?_
          ring)
        (fun z hz ↦ h2 z (Set.mem_Ici.mp hz)) hx
    exact ⟨h1 x hx, by linarith⟩
  rcases le_total 0 θ with hθ | hθ
  · obtain ⟨h1, h2⟩ := hpos_case θ hθ
    rw [abs_of_nonneg h1, abs_of_nonneg hθ]; exact h2
  · obtain ⟨h1, h2⟩ := hpos_case (-θ) (neg_nonneg.mpr hθ)
    rw [show -θ - Real.sin (-θ) = -(θ - Real.sin θ) by rw [Real.sin_neg]; ring] at h1 h2
    rw [← abs_neg, abs_of_nonneg h1, ← abs_neg, abs_of_nonneg (neg_nonneg.mpr hθ)]; exact h2

private lemma abs_inv_sqrt_sin_sub_one_le {t : ℝ} (ht : |t| ≤ 1 / 2) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) (hcos : Real.cos θ = t) :
    |(Real.sin θ) ^ (-(1 : ℝ) / 2) - 1| ≤ 2 * t ^ 2 := by
  set s : ℝ := Real.sin θ
  have hs_nn : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hs_sq : s ^ 2 = 1 - t ^ 2 := by
    rw [← hcos]; linear_combination Real.sin_sq_add_cos_sq θ
  have ht2_le : t ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hs_ge_half : 1 / 2 ≤ s := by nlinarith
  have hs_le1 : s ≤ 1 := Real.sin_le_one θ
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hsq_ge_half : 1 / 2 ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsq_le1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs_le1
  have hrpow : s ^ (-(1 : ℝ) / 2) = (Real.sqrt s)⁻¹ := by
    rw [neg_div, Real.rpow_neg hs_nn, Real.sqrt_eq_rpow]
  have hpos_diff : 0 ≤ (Real.sqrt s)⁻¹ - 1 := by
    rw [sub_nonneg, one_le_inv₀ hsq_pos]; exact hsq_le1
  have h1_s : 1 - s ≤ t ^ 2 := by nlinarith
  have h1_sq : 1 - Real.sqrt s ≤ 1 - s := by
    have hmul : (1 - Real.sqrt s) * (1 + Real.sqrt s) = 1 - s := by
      nlinarith [Real.mul_self_sqrt hs_nn]
    nlinarith
  rw [hrpow, abs_of_nonneg hpos_diff, show (Real.sqrt s)⁻¹ - 1 = (1 - Real.sqrt s) / Real.sqrt s by
    field_simp [hsq_pos.ne']]
  rw [div_le_iff₀ hsq_pos]
  nlinarith

/-- **Small-scale bulk cosine asymptotic**: for every `B > 0`, there exist `C > 0` and `N₀ : ℕ`
such that for all `k ≥ N₀` and all `x` with `|x| ≤ B / √k`,
`|ψ_k(x) - √(2 / π) (2 k)^{-1/4} cos(√(2 k) x - k π / 2)| ≤ C k^{-5/4}`. -/
theorem exists_abs_hermiteFunction_smallScale_bulk {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ x : ℝ, |x| ≤ B / Real.sqrt k →
      |hermiteFunction k x -
          Real.sqrt (2 / Real.pi) * (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ)) *
            Real.cos (Real.sqrt (2 * (k : ℝ)) * x - (k : ℝ) * Real.pi / 2)| ≤
        C * (k : ℝ) ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨C_PR, hC_PR_pos, N_PR, hN_PR_ge, hPR⟩ :=
    ProbabilityTheory.exists_abs_hermiteFunction_sub_plancherelRotach_le
      (δ := Real.pi / 3) (by positivity) (by linarith [Real.pi_pos]) 0
  set K_trig : ℝ :=
    Real.sqrt (2 / Real.pi) * (2 * B ^ 2 + (Real.pi / 2) ^ 3 * B ^ 3 + Real.pi / 4 * B)
  refine ⟨C_PR + K_trig + 1, by positivity, max N_PR (max 1 (Nat.ceil (2 * B) + 1)),
    fun k hk x hx ↦ ?_⟩
  have hk_PR : N_PR ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk_ceil : Nat.ceil (2 * B) + 1 ≤ k :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h2B_le_k : 2 * B ≤ (k : ℝ) := by
    have h1 : 2 * B ≤ (Nat.ceil (2 * B) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * B) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 * B) ≤ k)
    linarith
  have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
  have hsqrt_2k_pos : 0 < Real.sqrt (2 * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  set t : ℝ := x / Real.sqrt (2 * (k : ℝ))
  have ht_le_Bk : |t| ≤ B / (k : ℝ) := by
    rw [show t = x / Real.sqrt (2 * (k : ℝ)) from rfl, abs_div,
      abs_of_pos hsqrt_2k_pos, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc |x| / (Real.sqrt 2 * Real.sqrt (k : ℝ))
        ≤ (B / Real.sqrt (k : ℝ)) / (Real.sqrt 2 * Real.sqrt (k : ℝ)) :=
          div_le_div_of_nonneg_right hx (by positivity)
      _ = B / (Real.sqrt 2 * (k : ℝ)) := by
          rw [div_div, mul_left_comm, Real.mul_self_sqrt hkpos.le]
      _ ≤ B / (1 * (k : ℝ)) :=
          div_le_div_of_nonneg_left hB.le (by positivity : 0 < 1 * (k : ℝ))
            (mul_le_mul_of_nonneg_right hsqrt2_ge1 hkpos.le)
      _ = B / (k : ℝ) := by rw [one_mul]
  have ht_half : |t| ≤ 1 / 2 :=
    ht_le_Bk.trans ((div_le_iff₀ hkpos).mpr (by linarith))
  have ht_Icc : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    have := abs_le.mp ht_half
    exact ⟨by linarith [this.1], this.2⟩
  set θ : ℝ := Real.arccos t
  have hθ_Icc : θ ∈ Set.Icc (Real.pi / 3) (Real.pi - Real.pi / 3) := by
    have hcos_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have hcos_nhalf : Real.arccos (-1 / 2 : ℝ) = Real.pi - Real.pi / 3 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.arccos_neg, hcos_half]
    exact ⟨hcos_half ▸ Real.antitone_arccos ht_Icc.2,
      hcos_nhalf ▸ Real.antitone_arccos ht_Icc.1⟩
  have hθ_nonneg : 0 ≤ θ := (by positivity : (0 : ℝ) ≤ Real.pi / 3).trans hθ_Icc.1
  have hθ_le_pi : θ ≤ Real.pi := hθ_Icc.2.trans (by linarith [Real.pi_pos])
  have hcos_θ : Real.cos θ = t := Real.cos_arccos (by linarith [ht_Icc.1]) (by linarith [ht_Icc.2])
  have hx_eq : Real.sqrt (2 * (k : ℝ)) * Real.cos θ = x := by
    rw [hcos_θ]; simp only [t]; exact mul_div_cancel₀ x hsqrt_2k_pos.ne'
  have hPR_k := hPR k hk_PR θ hθ_Icc
  simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at hPR_k
  rw [hx_eq] at hPR_k
  set A : ℝ := Real.sqrt (2 / Real.pi) * (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ))
  have hA_nn : 0 ≤ A := by positivity
  have hA_le : A ≤ Real.sqrt (2 / Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h2_le : (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hkpos (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_left h2_le (Real.sqrt_nonneg _)
  set Φ : ℝ := ProbabilityTheory.hermiteBulkPhase k θ
  set Ψ : ℝ := Real.sqrt (2 * (k : ℝ)) * x - (k : ℝ) * Real.pi / 2
  set α : ℝ := Real.pi / 2 - θ
  have hsin_α : Real.sin α = t := by
    simp only [α]; rw [Real.sin_pi_div_two_sub, hcos_θ]
  have hα_bd : |α| ≤ Real.pi / 6 := by
    rw [abs_le]; dsimp only [α]
    constructor <;> linarith [hθ_Icc.1, hθ_Icc.2]
  have hα_le : |α| ≤ (Real.pi / 2) * |t| := by
    have hmul := Real.mul_le_sin (abs_nonneg α) (hα_bd.trans (by linarith [Real.pi_pos]))
    have hsin_abs : Real.sin |α| = |t| := by
      rcases le_total 0 α with hα | hα
      · have ht_nn : 0 ≤ t := by
          rw [← hsin_α]
          exact Real.sin_nonneg_of_nonneg_of_le_pi hα
            ((abs_le.mp hα_bd).2.trans (by linarith [Real.pi_pos]))
        rw [abs_of_nonneg hα, hsin_α, abs_of_nonneg ht_nn]
      · have ht_np : t ≤ 0 := by
          rw [← hsin_α]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hα
            (by linarith [(abs_le.mp hα_bd).1, Real.pi_pos])
        rw [abs_of_nonpos hα, Real.sin_neg, hsin_α, abs_of_nonpos ht_np]
    rw [hsin_abs] at hmul
    calc |α| = (Real.pi / 2) * (2 / Real.pi * |α|) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) * |t| := mul_le_mul_of_nonneg_left hmul (by positivity)
  have hphase_id : Φ - Ψ =
      ((k : ℝ) / 2) * (Real.sin (2 * α) - 2 * α) + 2 * (k : ℝ) * (α - Real.sin α) + α / 2 := by
    have hsin2 : Real.sin (2 * θ) = Real.sin (2 * α) := by
      have : 2 * θ = Real.pi - 2 * α := by simp only [α]; ring
      rw [this, Real.sin_pi_sub]
    have hx_t : Real.sqrt (2 * (k : ℝ)) * x = 2 * (k : ℝ) * Real.sin α := by
      rw [← hx_eq, hcos_θ, ← hsin_α, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
    simp only [Φ, Ψ]
    rw [ProbabilityTheory.hermiteBulkPhase_def, hsin2, hx_t, show θ = Real.pi / 2 - α by
      simp only [α]; ring]
    ring
  have hphase_err : |Φ - Ψ| ≤ ((Real.pi / 2) ^ 3 * B ^ 3 + Real.pi / 4 * B) / (k : ℝ) := by
    have h1 := abs_sub_sin_le' (2 * α)
    rw [abs_sub_comm] at h1
    have h2 := abs_sub_sin_le' α
    have htri : |Φ - Ψ| ≤ ((k : ℝ) / 2) * (|2 * α| ^ 3 / 6) +
        2 * (k : ℝ) * (|α| ^ 3 / 6) + |α| / 2 := by
      rw [hphase_id]
      calc |((k : ℝ) / 2) * (Real.sin (2 * α) - 2 * α) + 2 * (k : ℝ) * (α - Real.sin α) + α / 2|
          ≤ |((k : ℝ) / 2) * (Real.sin (2 * α) - 2 * α) + 2 * (k : ℝ) * (α - Real.sin α)| +
              |α / 2| := abs_add_le _ _
        _ ≤ (|((k : ℝ) / 2) * (Real.sin (2 * α) - 2 * α)| +
              |2 * (k : ℝ) * (α - Real.sin α)|) + |α| / 2 := by
            gcongr
            · exact abs_add_le _ _
            · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = ((k : ℝ) / 2) * |Real.sin (2 * α) - 2 * α| +
              2 * (k : ℝ) * |α - Real.sin α| + |α| / 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / 2),
              abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ))]
        _ ≤ _ := by gcongr
    have hsimp : ((k : ℝ) / 2) * (|2 * α| ^ 3 / 6) + 2 * (k : ℝ) * (|α| ^ 3 / 6) + |α| / 2 =
        (k : ℝ) * |α| ^ 3 + |α| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    have hα_Bk : |α| ≤ Real.pi / 2 * B / (k : ℝ) :=
      hα_le.trans ((mul_le_mul_of_nonneg_left ht_le_Bk (by positivity)).trans_eq (by ring))
    have hα3_Bk : |α| ^ 3 ≤ (Real.pi / 2 * B / (k : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg α) hα_Bk 3
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    calc |Φ - Ψ| ≤ (k : ℝ) * |α| ^ 3 + |α| / 2 := htri.trans_eq hsimp
      _ ≤ (k : ℝ) * (Real.pi / 2 * B / (k : ℝ)) ^ 3 + (Real.pi / 2 * B / (k : ℝ)) / 2 := by
          gcongr
      _ = (Real.pi / 2) ^ 3 * B ^ 3 / (k : ℝ) ^ 2 + Real.pi / 4 * B / (k : ℝ) := by
          field_simp [hkpos.ne']; ring
      _ ≤ (Real.pi / 2) ^ 3 * B ^ 3 / (k : ℝ) + Real.pi / 4 * B / (k : ℝ) := by gcongr
      _ = ((Real.pi / 2) ^ 3 * B ^ 3 + Real.pi / 4 * B) / (k : ℝ) := by ring
  have hsin_err : |(Real.sin θ) ^ (-(1 : ℝ) / 2) - 1| ≤ 2 * B ^ 2 / (k : ℝ) := by
    have hs1 := abs_inv_sqrt_sin_sub_one_le ht_half hθ_nonneg hθ_le_pi hcos_θ
    have ht2 : t ^ 2 ≤ (B / (k : ℝ)) ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_le_Bk 2
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    calc |(Real.sin θ) ^ (-(1 : ℝ) / 2) - 1| ≤ 2 * t ^ 2 := hs1
      _ ≤ 2 * (B / (k : ℝ)) ^ 2 := by gcongr
      _ = 2 * B ^ 2 / (k : ℝ) ^ 2 := by ring
      _ ≤ 2 * B ^ 2 / (k : ℝ) := by gcongr
  have htrig_err : |A * (Real.sin θ) ^ (-(1 : ℝ) / 2) * Real.cos Φ - A * Real.cos Ψ| ≤
      K_trig * (k : ℝ) ^ (-(5 / 4 : ℝ)) := by
    have heq : A * (Real.sin θ) ^ (-(1 : ℝ) / 2) * Real.cos Φ - A * Real.cos Ψ =
        A * (((Real.sin θ) ^ (-(1 : ℝ) / 2) - 1) * Real.cos Φ + (Real.cos Φ - Real.cos Ψ)) := by
      ring
    have hcos_lip := Real.abs_cos_sub_cos_le Φ Ψ
    have hcos_bd := Real.abs_cos_le_one Φ
    have hpow_k : (k : ℝ) ^ (-(1 / 4 : ℝ)) / (k : ℝ) = (k : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hkpos]; congr 1; norm_num
    rw [heq, abs_mul, abs_of_nonneg hA_nn]
    calc A * |((Real.sin θ) ^ (-(1 : ℝ) / 2) - 1) * Real.cos Φ + (Real.cos Φ - Real.cos Ψ)|
        ≤ A * (|(Real.sin θ) ^ (-(1 : ℝ) / 2) - 1| * |Real.cos Φ| + |Real.cos Φ - Real.cos Ψ|) := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ A * (|(Real.sin θ) ^ (-(1 : ℝ) / 2) - 1| * 1 + |Φ - Ψ|) := by gcongr
      _ ≤ (Real.sqrt (2 / Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ))) *
            (2 * B ^ 2 / (k : ℝ) +
              ((Real.pi / 2) ^ 3 * B ^ 3 + Real.pi / 4 * B) / (k : ℝ)) := by
          rw [mul_one]; exact mul_le_mul hA_le (add_le_add hsin_err hphase_err)
            (by positivity) (by positivity)
      _ = K_trig * ((k : ℝ) ^ (-(1 / 4 : ℝ)) / (k : ℝ)) := by simp only [K_trig]; ring
      _ = K_trig * (k : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [hpow_k]
  have hPR_eq : C_PR / (k : ℝ) ^ ((5 : ℝ) / 4) = C_PR * (k : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hkpos.le]
  have hPR' : |hermiteFunction k x - A * (Real.sin θ) ^ (-(1 : ℝ) / 2) * Real.cos Φ| ≤
      C_PR * (k : ℝ) ^ (-(5 / 4 : ℝ)) := by
    simpa only [A, Φ, show -(1 : ℝ) / 4 = -(1 / 4 : ℝ) by norm_num, hPR_eq] using hPR_k
  calc |hermiteFunction k x - A * Real.cos Ψ|
      ≤ |hermiteFunction k x - A * (Real.sin θ) ^ (-(1 : ℝ) / 2) * Real.cos Φ| +
          |A * (Real.sin θ) ^ (-(1 : ℝ) / 2) * Real.cos Φ - A * Real.cos Ψ| :=
        abs_sub_le _ _ _
    _ ≤ C_PR * (k : ℝ) ^ (-(5 / 4 : ℝ)) + K_trig * (k : ℝ) ^ (-(5 / 4 : ℝ)) :=
        add_le_add hPR' htrig_err
    _ ≤ (C_PR + K_trig + 1) * (k : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### Concrete witnesses -/

end Real

namespace ProbabilityTheory

/-- Non-vacuity witness: the contour-integral Airy function `airyEdgeFunc` is strictly positive at
the origin. -/
theorem airyEdgeFunc_zero_pos : 0 < airyEdgeFunc 0 := by
  rw [airyEdgeFunc_eq_airyAi]
  exact airyAi_pos_of_nonneg le_rfl

/-- Concrete edge-limit witness: `rescaledHermiteFunc N N 0` converges to `Real.airyAi 0` as
`N → ∞`. -/
theorem rescaledHermiteFunc_edge_zero_tendsto :
    Tendsto (fun N ↦ rescaledHermiteFunc N N 0) atTop (𝓝 (Real.airyAi 0)) :=
  (tendstoUniformlyOn_rescaledHermiteFunc_airyAi (-1) 1).tendsto_at
    (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)

end ProbabilityTheory

end
