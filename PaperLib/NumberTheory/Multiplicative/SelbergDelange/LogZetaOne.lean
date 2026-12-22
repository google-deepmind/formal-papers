module

public import PaperLib.NumberTheory.SelbergDelange.DivisorPower

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.SelbergDelange.RieszPerron
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Holomorphic Zeta Cofactor Logarithm `PaperLib.logZetaOne`

This module constructs the global patched holomorphic branch `PaperLib.logZetaOne` of
$\log((s - 1)\zeta(s))$ on de la Vallée Poussin zero-free rectangles, normalized by
`logZetaOne 1 = 0` and agreeing with `Complex.logRiemannZeta s + Complex.log (s - 1)` on the
strip $1 < \mathrm{Re}(s) < 5 / 2$, together with the explicit logarithmic growth estimate
$\|\mathrm{logZetaOne}(s)\| \le C_\zeta \log(T + 5)$ on $[1 - r_T, 2] \times [-T, T]$.

## Main declarations

- `PaperLib.logZetaOne`
- `PaperLib.logZetaOne_spec`
- `PaperLib.logZetaOne_eq`
- `PaperLib.exists_riemannZeta_zeroFree_params`
- `PaperLib.logZetaOne_one`
- `PaperLib.exists_norm_logZetaOne_le`

## References

- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, Cambridge, 2006,
  Chapter 6, pp. 166--203. ISBN: 978-0-521-84903-6.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics **163**, American Mathematical Society, Providence, RI, 2015,
  Chapter II.3--II.4, pp. 210--278. ISBN: 978-0-8218-9854-3.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace PaperLib

private def IsGoodZetaRect (a h : ℝ) : Prop :=
  a < 2 ∧ 0 < h ∧
    DifferentiableOn ℂ riemannZeta₁ (Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h) ∧
    ∀ z ∈ Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h, riemannZeta₁ z ≠ 0

private lemma two_mem_goodZetaRect {a h : ℝ} (hrect : IsGoodZetaRect a h) :
    (2 : ℂ) ∈ Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [hrect.1, hrect.2.1]

private lemma exp_logRiemannZeta_two :
    Complex.exp (Complex.logRiemannZeta 2) = riemannZeta₁ 2 := by
  rw [Complex.exp_logRiemannZeta (by norm_num),
    riemannZeta_eq_inv_sub_mul (by norm_num : (2 : ℂ) ≠ 1)]
  norm_num

private lemma riemannZeta₁_ne_zero_of_riemannZeta_ne_zero {s : ℂ} (h : riemannZeta s ≠ 0) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; rw [riemannZeta₁_one]; exact one_ne_zero
  · intro h0
    have heq := riemannZeta_eq_inv_sub_mul hs1
    rw [h0, mul_zero] at heq
    exact h heq

/-- Global patched holomorphic branch of $\log((s - 1)\zeta(s))$ anchored at
$\mathrm{logZetaOne}(2) = \mathcal{L}_\zeta(2)$. -/
noncomputable def logZetaOne (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ p : ℝ × ℝ, IsGoodZetaRect p.1 p.2 ∧
      z ∈ Set.Ioo p.1 (5 / 2) ×ℂ Set.Ioo (-p.2) p.2 then
    (Complex.exists_holomorphic_log_openRect (by linarith [h.choose_spec.1.1])
      (by linarith [h.choose_spec.1.2.1]) h.choose_spec.1.2.2.1 h.choose_spec.1.2.2.2
      (two_mem_goodZetaRect h.choose_spec.1) exp_logRiemannZeta_two).choose z
  else 0

private lemma eqOn_of_hasDerivAt_openRect {a b c d : ℝ} {f g₁ g₂ : ℂ → ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ Set.Ioo a b ×ℂ Set.Ioo c d) (h0 : g₁ z₀ = g₂ z₀)
    (hg₁ : ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, HasDerivAt g₁ (f z) z)
    (hg₂ : ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, HasDerivAt g₂ (f z) z) :
    ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, g₁ z = g₂ z := by
  let U : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo c d
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hconv : Convex ℝ U := fun z hz w hw α β hα hβ hαβ ↦
    ⟨by change (α • z + β • w).re ∈ Set.Ioo a b; simp only [smul_re, add_re]
        exact convex_Ioo a b hz.1 hw.1 hα hβ hαβ,
     by change (α • z + β • w).im ∈ Set.Ioo c d; simp only [smul_im, add_im]
        exact convex_Ioo c d hz.2 hw.2 hα hβ hαβ⟩
  have hdiff : ∀ z ∈ U, HasDerivAt (g₁ - g₂) 0 z := fun z hz ↦ by
    simpa [sub_self] using (hg₁ z hz).sub (hg₂ z hz)
  intro z hz
  have hconst := hconv.is_const_of_fderivWithin_eq_zero
    (fun w hw ↦ (hdiff w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ by
      rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hw) (hdiff w hw).differentiableAt,
        (hdiff w hw).hasFDerivAt.fderiv]
      ext; simp) hz hz₀
  exact sub_eq_zero.mp (hconst.trans (sub_eq_zero.mpr h0))

private lemma hasDerivAt_logDeriv_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U)
    (hFne : ∀ z ∈ U, F z ≠ 0) (hexp : ∀ z ∈ U, Complex.exp (G z) = F z) :
    ∀ z ∈ U, HasDerivAt G (logDeriv F z) z := by
  intro z hz
  have hGz : HasDerivAt G (deriv G z) z := (hG.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hFz : HasDerivAt F (deriv F z) z := (hF.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hExp : HasDerivAt (fun w ↦ Complex.exp (G w)) (Complex.exp (G z) * deriv G z) z :=
    hGz.cexp
  have hExp' : HasDerivAt (fun w ↦ Complex.exp (G w)) (deriv F z) z :=
    hFz.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU.mem_nhds hz, fun w hw ↦ hexp w hw⟩)
  have hmul : F z * deriv G z = deriv F z := by
    rw [← hexp z hz]; exact hExp.unique hExp'
  have hderiv : deriv G z = logDeriv F z := by
    rw [logDeriv_apply]
    exact eq_div_of_mul_eq (hFne z hz) (mul_comm (deriv G z) (F z) ▸ hmul)
  rwa [hderiv] at hGz

/-- Specification of `PaperLib.logZetaOne` on any zero-free rectangle `(a, 5/2) × (-h, h)`. -/
theorem logZetaOne_spec {a h : ℝ} (ha : a < 2) (hh : 0 < h)
    (hne : ∀ z ∈ Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h, riemannZeta₁ z ≠ 0) :
    let U := Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h
    DifferentiableOn ℂ logZetaOne U ∧
      (∀ z ∈ U, Complex.exp (logZetaOne z) = riemannZeta₁ z) ∧
      (∀ z ∈ U, HasDerivAt logZetaOne (logDeriv riemannZeta₁ z) z) ∧
      logZetaOne 2 = Complex.logRiemannZeta 2 := by
  classical
  have hrect : IsGoodZetaRect a h :=
    ⟨ha, hh, differentiable_riemannZeta₁.differentiableOn, hne⟩
  let U : Set ℂ := Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨g, hg2, hg_diff, hg_deriv, hg_exp⟩ :=
    Complex.exists_holomorphic_log_openRect (by linarith) (by linarith)
      hrect.2.2.1 hrect.2.2.2 (two_mem_goodZetaRect hrect) exp_logRiemannZeta_two
  have hEq : ∀ z ∈ U, logZetaOne z = g z := by
    intro z hz
    have hex : ∃ p : ℝ × ℝ, IsGoodZetaRect p.1 p.2 ∧
        z ∈ Set.Ioo p.1 (5 / 2) ×ℂ Set.Ioo (-p.2) p.2 := ⟨(a, h), hrect, hz⟩
    simp only [logZetaOne, hex, ↓reduceDIte]
    set p := hex.choose
    have hp : IsGoodZetaRect p.1 p.2 := hex.choose_spec.1
    have hzp : z ∈ Set.Ioo p.1 (5 / 2) ×ℂ Set.Ioo (-p.2) p.2 := hex.choose_spec.2
    set hex' := Complex.exists_holomorphic_log_openRect (by linarith [hp.1])
      (by linarith [hp.2.1]) hp.2.2.1 hp.2.2.2 (two_mem_goodZetaRect hp) exp_logRiemannZeta_two
    set g' := hex'.choose
    have hg'_spec := hex'.choose_spec
    let V : Set ℂ := Set.Ioo (max a p.1) (5 / 2) ×ℂ Set.Ioo (-(min h p.2)) (min h p.2)
    have hVU : V ⊆ U := fun w hw ↦
      ⟨⟨(le_max_left a p.1).trans_lt hw.1.1, hw.1.2⟩,
        ⟨(neg_le_neg (min_le_left h p.2)).trans_lt hw.2.1, hw.2.2.trans_le (min_le_left h p.2)⟩⟩
    have hVp : V ⊆ Set.Ioo p.1 (5 / 2) ×ℂ Set.Ioo (-p.2) p.2 := fun w hw ↦
      ⟨⟨(le_max_right a p.1).trans_lt hw.1.1, hw.1.2⟩,
        ⟨(neg_le_neg (min_le_right h p.2)).trans_lt hw.2.1, hw.2.2.trans_le (min_le_right h p.2)⟩⟩
    have h2V : (2 : ℂ) ∈ V :=
      ⟨⟨max_lt ha hp.1, by norm_num⟩, ⟨by simp [lt_min hh hp.2.1], lt_min hh hp.2.1⟩⟩
    have hzV : z ∈ V :=
      ⟨⟨max_lt hz.1.1 hzp.1.1, hz.1.2⟩,
        ⟨neg_lt.mpr (lt_min (neg_lt.mp hz.2.1) (neg_lt.mp hzp.2.1)), lt_min hz.2.2 hzp.2.2⟩⟩
    exact eqOn_of_hasDerivAt_openRect h2V (hg'_spec.1.trans hg2.symm)
      (fun w hw ↦ hg'_spec.2.2.1 w (hVp hw)) (fun w hw ↦ hg_deriv w (hVU hw)) z hzV
  refine ⟨hg_diff.congr hEq, fun z hz ↦ by rw [hEq z hz]; exact hg_exp z hz,
    fun z hz ↦ (hg_deriv z hz).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU_open.mem_nhds hz, hEq⟩), by rw [hEq 2 (two_mem_goodZetaRect hrect), hg2]⟩

/-- On the strip $1 < \mathrm{Re}(s) < 5/2$, `PaperLib.logZetaOne s` equals
`Complex.logRiemannZeta s + Complex.log (s - 1)`. -/
theorem logZetaOne_eq {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 5 / 2) :
    logZetaOne s = Complex.logRiemannZeta s + Complex.log (s - 1) := by
  let h : ℝ := |s.im| + 1
  have hh : 0 < h := by positivity
  let U : Set ℂ := Set.Ioo (1 : ℝ) (5 / 2) ×ℂ Set.Ioo (-h) h
  have hU_sub : U ⊆ {w : ℂ | 1 < w.re} := fun w hw ↦ hw.1.1
  have hspec := logZetaOne_spec (a := 1) (h := h) (by norm_num) hh fun w hw ↦
    riemannZeta₁_ne_zero_of_riemannZeta_ne_zero (riemannZeta_ne_zero_of_one_lt_re hw.1.1)
  have hG_diff : DifferentiableOn ℂ (fun w ↦ Complex.logRiemannZeta w + Complex.log (w - 1)) U := by
    refine (Complex.differentiableOn_logRiemannZeta.mono hU_sub).add fun w hw ↦ ?_
    have hslit : w - 1 ∈ Complex.slitPlane := Or.inl (by simp; linarith [hw.1.1])
    exact ((Complex.differentiableAt_log hslit).comp w
      (differentiableAt_id.sub (differentiableAt_const 1))).differentiableWithinAt
  have hG_deriv := hasDerivAt_logDeriv_of_exp_eq (isOpen_Ioo.reProdIm isOpen_Ioo)
    differentiable_riemannZeta₁.differentiableOn hG_diff
    (fun w hw ↦ riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
      (riemannZeta_ne_zero_of_one_lt_re hw.1.1))
    (fun w hw ↦ by
      have hw1 : w ≠ 1 := fun h0 ↦ by subst h0; have := hw.1.1; simp at this
      have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
      rw [Complex.exp_add, Complex.exp_logRiemannZeta hw.1.1, Complex.exp_log hw1',
        riemannZeta_eq_inv_sub_mul hw1]
      field_simp [hw1'])
  have hsU : s ∈ U := ⟨⟨hs1, hs2⟩, ⟨by linarith [neg_abs_le s.im], by linarith [le_abs_self s.im]⟩⟩
  have h2U : (2 : ℂ) ∈ U := ⟨⟨by norm_num, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have h2_eq : logZetaOne 2 = Complex.logRiemannZeta 2 + Complex.log ((2 : ℂ) - 1) := by
    rw [hspec.2.2.2, show (2 : ℂ) - 1 = 1 by norm_num, Complex.log_one, add_zero]
  exact eqOn_of_hasDerivAt_openRect h2U h2_eq hspec.2.2.1 hG_deriv s hsU

/-- Zero-free region parameters for `riemannZeta₁` on standard logarithmic rectangles. -/
theorem exists_riemannZeta_zeroFree_params :
    ∃ ρ₀ c₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧ 0 < c₀ ∧
      (∀ w ∈ Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3, riemannZeta₁ w ≠ 0) ∧
      (∀ T : ℝ, 2 ≤ T →
        let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
        ∀ w ∈ Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2), riemannZeta₁ w ≠ 0) := by
  obtain ⟨c_ζ, hc_ζ, hzf⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region
  let c₀ : ℝ := c_ζ / 16
  have hlog6_pos : 0 < Real.log 6 + 2 := by
    have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num); linarith
  let ρ₀ : ℝ := min (1 / 16) (c_ζ / (2 * (Real.log 6 + 2)))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by norm_num) (div_pos hc_ζ (by positivity))
  refine ⟨ρ₀, c₀, hρ₀_pos, min_le_left _ _, by positivity, ?_, ?_⟩
  · intro w hw
    refine riemannZeta₁_ne_zero_of_riemannZeta_ne_zero (hzf w ?_)
    have him : |w.im| ≤ 3 := abs_le.mpr ⟨hw.2.1.le, hw.2.2.le⟩
    have hlog_pos : 0 < Real.log (|w.im| + 3) + 2 := by
      have : 0 ≤ Real.log (|w.im| + 3) := Real.log_nonneg (by linarith [abs_nonneg w.im])
      linarith
    have hlog : Real.log (|w.im| + 3) + 2 ≤ Real.log 6 + 2 := by
      have := Real.log_le_log (by positivity : (0 : ℝ) < |w.im| + 3) (by linarith : |w.im| + 3 ≤ 6)
      linarith
    have h2ρ : 2 * ρ₀ ≤ c_ζ / (Real.log 6 + 2) := by
      have h := min_le_right (1 / 16 : ℝ) (c_ζ / (2 * (Real.log 6 + 2)))
      calc 2 * ρ₀ ≤ 2 * (c_ζ / (2 * (Real.log 6 + 2))) := by linarith
        _ = c_ζ / (Real.log 6 + 2) := by field_simp [hlog6_pos.ne']
    have hdiv : c_ζ / (Real.log 6 + 2) ≤ c_ζ / (Real.log (|w.im| + 3) + 2) :=
      div_le_div_of_nonneg_left hc_ζ.le hlog_pos hlog
    linarith [hw.1.1]
  · intro T hT
    dsimp only
    set r_T : ℝ := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
    intro w hw
    refine riemannZeta₁_ne_zero_of_riemannZeta_ne_zero (hzf w ?_)
    have him : |w.im| ≤ T + 2 := abs_le.mpr ⟨hw.2.1.le, hw.2.2.le⟩
    have hlog_pos : 0 < Real.log (|w.im| + 3) + 2 := by
      have : 0 ≤ Real.log (|w.im| + 3) := Real.log_nonneg (by linarith [abs_nonneg w.im])
      linarith
    have hlog5 : 1 < Real.log (T + 5) := by
      have h : Real.exp 1 < T + 5 := by linarith [Real.exp_one_lt_d9]
      rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by linarith)]
    have hlog_le : Real.log (|w.im| + 3) + 2 ≤ 4 * Real.log (T + 5) := by
      have h1 : Real.log (|w.im| + 3) ≤ Real.log (T + 5) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have h4r : 4 * r_T ≤ c_ζ / (4 * Real.log (T + 5)) := by
      have h := min_le_right (ρ₀ / 2) (c₀ / Real.log (T + 5))
      calc 4 * r_T ≤ 4 * (c₀ / Real.log (T + 5)) := by linarith
        _ = c_ζ / (4 * Real.log (T + 5)) := by dsimp only [c₀]; ring
    have hdiv : c_ζ / (4 * Real.log (T + 5)) ≤ c_ζ / (Real.log (|w.im| + 3) + 2) :=
      div_le_div_of_nonneg_left hc_ζ.le hlog_pos hlog_le
    linarith [hw.1.1]

/-- Normalization `PaperLib.logZetaOne 1 = 0`. -/
theorem logZetaOne_one : logZetaOne 1 = 0 := by
  obtain ⟨ρ₀, _, hρ₀, _, _, hbox, _⟩ := exists_riemannZeta_zeroFree_params
  have hspec := logZetaOne_spec (a := 1 - 2 * ρ₀) (h := 3) (by linarith) (by norm_num) hbox
  have h1U : (1 : ℂ) ∈ Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3 :=
    ⟨⟨by simp; linarith, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hopen : IsOpen (Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3) :=
    isOpen_Ioo.reProdIm isOpen_Ioo
  have hcont_c : ContinuousAt logZetaOne ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]
    exact hspec.1.continuousOn.continuousAt (hopen.mem_nhds h1U)
  have hcont : ContinuousAt (fun σ : ℝ ↦ (logZetaOne (σ : ℂ)).im) (1 : ℝ) :=
    Complex.continuous_im.continuousAt.comp
      (hcont_c.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))))
  have ht1 : Tendsto (fun σ : ℝ ↦ (logZetaOne (σ : ℂ)).im)
      (𝓝[>] (1 : ℝ)) (𝓝 (logZetaOne 1).im) := by
    simpa only [Complex.ofReal_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto (fun σ : ℝ ↦ (logZetaOne (σ : ℂ)).im) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 5 / 2)] with σ hσ
    rw [logZetaOne_eq (by simpa using hσ.1) (by simpa using hσ.2)]
    have hlog1 : (Complex.log ((σ : ℂ) - 1)).im = 0 := by
      rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by linarith [hσ.1]), Complex.ofReal_im]
    have hlogζ : (Complex.logRiemannZeta (σ : ℂ)).im = 0 := by
      rw [Complex.logRiemannZeta_eq_tsum_primes (by simpa using hσ.1)]
      have hsumm := (Complex.hasSum_primes_neg_log_logRiemannZeta
        (s := (σ : ℂ)) (by simpa using hσ.1)).summable
      rw [Complex.im_tsum hsumm]
      have h0 : ∀ p : Nat.Primes, (-Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ)))).im = 0 := fun p ↦ by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
        have hpσ : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith [hσ.1])
        have hsub : 1 - ((p : ℂ) ^ (-(σ : ℂ))) = ((1 - (p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            ← Complex.ofReal_cpow (by positivity)]; push_cast; ring
        rw [hsub, ← Complex.ofReal_log (by linarith), neg_im, Complex.ofReal_im, neg_zero]
      simp [h0]
    simp [hlog1, hlogζ]
  have him0 : (logZetaOne 1).im = 0 := tendsto_nhds_unique ht1 ht0
  have hexp1 : Complex.exp (logZetaOne 1) = 1 := by
    rw [hspec.2.1 1 h1U, riemannZeta₁_one]
  have hre0 : (logZetaOne 1).re = 0 := by
    have hnorm : Real.exp (logZetaOne 1).re = 1 := by
      rw [← Complex.norm_exp, hexp1, norm_one]
    exact Real.exp_injective (by simpa using hnorm)
  exact Complex.ext hre0 him0

private lemma norm_logRiemannZeta_le_aux {s : ℂ} (hs : 1 < s.re) :
    ‖Complex.logRiemannZeta s‖ ≤ Real.log ((s.re - 1)⁻¹ + 2) := by
  rw [Complex.logRiemannZeta_eq_tsum_primes hs]
  have hpos : ∀ p : Nat.Primes, 0 < (p : ℝ) ^ (-s.re) := fun p ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) _
  have hlt1 : ∀ p : Nat.Primes, (p : ℝ) ^ (-s.re) < 1 := fun p ↦
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  have hterm : ∀ p : Nat.Primes,
      ‖-Complex.log (1 - (p : ℂ) ^ (-s))‖ ≤ -Real.log (1 - (p : ℝ) ^ (-s.re)) := fun p ↦ by
    rw [norm_neg]
    have hnorm_p : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, neg_re]
    have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := hnorm_p.symm ▸ hlt1 p
    have hser := Complex.hasSum_taylorSeries_neg_log hlt
    have hreal_ser := Real.hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_pos (hpos p)]; exact hlt1 p)
    have hreal_nn : Summable (fun n : ℕ ↦ ((p : ℝ) ^ (-s.re)) ^ n / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      exact hreal_ser.summable.congr fun n ↦ by push_cast; rfl
    rw [← neg_neg (Complex.log _), norm_neg, ← hser.tsum_eq]
    calc ‖∑' n : ℕ, ((p : ℂ) ^ (-s)) ^ n / n‖
      _ ≤ ∑' n : ℕ, ‖((p : ℂ) ^ (-s)) ^ n / n‖ :=
          norm_tsum_le_tsum_norm (hreal_nn.congr fun n ↦ by
            rw [norm_div, norm_pow, hnorm_p, Complex.norm_natCast])
      _ = ∑' n : ℕ, ((p : ℝ) ^ (-s.re)) ^ n / n :=
          tsum_congr fun n ↦ by rw [norm_div, norm_pow, hnorm_p, Complex.norm_natCast]
      _ = -Real.log (1 - (p : ℝ) ^ (-s.re)) := by
          have h0 : (∑' n : ℕ, ((p : ℝ) ^ (-s.re)) ^ (n + 1) / (n + 1 : ℕ)) =
              ∑' n : ℕ, ((p : ℝ) ^ (-s.re)) ^ n / n := by
            rw [hreal_nn.tsum_eq_zero_add]; simp
          rw [← h0]; simpa [Nat.cast_add, Nat.cast_one] using hreal_ser.tsum_eq
  have hreal_hs : HasSum (fun p : Nat.Primes ↦ -Real.log (1 - (p : ℝ) ^ (-s.re)))
      (Complex.logRiemannZeta (s.re : ℂ)).re := by
    have hre := Complex.hasSum_re
      (Complex.hasSum_primes_neg_log_logRiemannZeta (s := (s.re : ℂ)) (by simpa using hs))
    refine hre.congr_fun fun p ↦ ?_
    have hsub : 1 - (p : ℂ) ^ (-(s.re : ℂ)) = ((1 - (p : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
      push_cast; ring
    rw [hsub, ← Complex.ofReal_log (by linarith [hlt1 p]), neg_re, Complex.ofReal_re]
  have hle_re : ‖∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s))‖ ≤
      (Complex.logRiemannZeta (s.re : ℂ)).re := by
    calc ‖∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s))‖
      _ ≤ ∑' p : Nat.Primes, ‖-Complex.log (1 - (p : ℂ) ^ (-s))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
            hreal_hs.summable)
      _ ≤ ∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s.re)) :=
          Summable.tsum_le_tsum hterm
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hreal_hs.summable)
            hreal_hs.summable
      _ = (Complex.logRiemannZeta (s.re : ℂ)).re := hreal_hs.tsum_eq
  have hζ_le : ‖riemannZeta (s.re : ℂ)‖ ≤ (s.re - 1)⁻¹ + 2 := by
    have h1 := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₁_le (s := (s.re : ℂ))
      (by simp; linarith)
    have hne : (s.re : ℂ) ≠ 1 := fun h ↦ by
      have := congr_arg Complex.re h; simp at this; linarith
    have heq := riemannZeta_eq_inv_sub_mul hne
    rw [heq, norm_mul, norm_inv, show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by linarith : 0 ≤ s.re - 1)]
    have hnorm : ‖(s.re : ℂ)‖ = s.re := Complex.norm_of_nonneg (by linarith)
    have hre1 : ‖riemannZeta₁ (s.re : ℂ)‖ ≤ 1 + (s.re - 1) * 2 := by
      have h0 : ‖riemannZeta₁ (s.re : ℂ)‖ ≤
          1 + ‖(s.re : ℂ) - 1‖ * (1 + ‖(s.re : ℂ)‖ / s.re) := by
        simpa [hnorm] using h1
      rw [show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by linarith : 0 ≤ s.re - 1), hnorm,
        div_self (by linarith : s.re ≠ 0)] at h0
      linarith
    have hmul := mul_le_mul_of_nonneg_left hre1 (inv_nonneg.mpr (by linarith : 0 ≤ s.re - 1))
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ (by linarith : s.re - 1 ≠ 0),
      one_mul] at hmul
    exact hmul
  have hexp_eq : Real.exp (Complex.logRiemannZeta (s.re : ℂ)).re = ‖riemannZeta (s.re : ℂ)‖ := by
    rw [← Complex.norm_exp, Complex.exp_logRiemannZeta (by simpa using hs)]
  have hζ_pos : 0 < ‖riemannZeta (s.re : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hs))
  calc ‖∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s))‖
    _ ≤ (Complex.logRiemannZeta (s.re : ℂ)).re := hle_re
    _ = Real.log ‖riemannZeta (s.re : ℂ)‖ := by rw [← hexp_eq, Real.log_exp]
    _ ≤ Real.log ((s.re - 1)⁻¹ + 2) := Real.log_le_log hζ_pos hζ_le

/-- Logarithmic growth bound for `PaperLib.logZetaOne` on zero-free strips
`[1 - r_T, 2] × [-T, T]`. -/
theorem exists_norm_logZetaOne_le :
    ∃ ρ₀ c₀ C_ζ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧ 0 < c₀ ∧ 0 < C_ζ ∧
      AnalyticOnNhd ℂ logZetaOne (Metric.closedBall (1 : ℂ) ρ₀) ∧
      (∀ T : ℝ, 2 ≤ T →
        let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
        DifferentiableOn ℂ logZetaOne
          (Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2)) ∧
        (∀ s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T,
          ‖logZetaOne s‖ ≤ C_ζ * Real.log (T + 5))) := by
  obtain ⟨ρ₀, c₀, hρ₀, hρ₀_le, hc₀, hbox, hstrip⟩ := exists_riemannZeta_zeroFree_params
  obtain ⟨C_ld, hC_ld_pos, hld⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_logDeriv_riemannZeta₁_bound_of_zeroFree
  let C_inv : ℝ := max (Real.log (2 / ρ₀ + 2)) (Real.log (1 / c₀ + 2))
  have hCinv_nn : 0 ≤ C_inv := by
    have hge1 : 1 ≤ 2 / ρ₀ + 2 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hρ₀]
    exact (Real.log_nonneg hge1).trans (le_max_left _ _)
  let C_ζ : ℝ := 2 * C_inv + Real.pi + 4 + 2 * C_ld * (C_inv + 4)
  have hball_sub : Metric.closedBall (1 : ℂ) ρ₀ ⊆
      Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3 := fun s hs ↦ by
    have hd : ‖s - 1‖ ≤ ρ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have hre := abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hd)
    have him := abs_le.mp ((Complex.abs_im_le_norm (s - 1)).trans hd)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hre him
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hspec0 := logZetaOne_spec (a := 1 - 2 * ρ₀) (h := 3) (by linarith) (by norm_num) hbox
  have hanal_ball : AnalyticOnNhd ℂ logZetaOne (Metric.closedBall (1 : ℂ) ρ₀) :=
    (hspec0.1.analyticOnNhd (isOpen_Ioo.reProdIm isOpen_Ioo)).mono hball_sub
  refine ⟨ρ₀, c₀, C_ζ, hρ₀, hρ₀_le, hc₀, by positivity, hanal_ball, fun T hT ↦ ?_⟩
  dsimp only
  set r_T : ℝ := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
  have hlogT : 1 < Real.log (T + 5) := by
    have h : Real.exp 1 < T + 5 := by linarith [Real.exp_one_lt_d9]
    rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by linarith)]
  have hrT_pos : 0 < r_T := lt_min (half_pos hρ₀) (div_pos hc₀ (by linarith))
  have hrT_le : r_T ≤ 1 / 32 := (min_le_left _ _).trans (by linarith)
  have hspec := logZetaOne_spec (a := 1 - 4 * r_T) (h := T + 2) (by linarith) (by linarith)
    (hstrip T hT)
  refine ⟨hspec.1, fun s hs ↦ ?_⟩
  have hinv_le : Real.log (1 / r_T + 2) ≤ C_inv + Real.log (T + 5) := by
    rcases le_total (ρ₀ / 2) (c₀ / Real.log (T + 5)) with hmin | hmin
    · have hr_eq : r_T = ρ₀ / 2 := min_eq_left hmin
      rw [hr_eq, show 1 / (ρ₀ / 2) + 2 = 2 / ρ₀ + 2 by ring]
      linarith [le_max_left (Real.log (2 / ρ₀ + 2)) (Real.log (1 / c₀ + 2))]
    · have hr_eq : r_T = c₀ / Real.log (T + 5) := min_eq_right hmin
      rw [hr_eq, show 1 / (c₀ / Real.log (T + 5)) + 2 = Real.log (T + 5) / c₀ + 2 by
        rw [one_div_div]]
      have h1 : Real.log (T + 5) / c₀ + 2 ≤ (1 / c₀ + 2) * Real.log (T + 5) := by
        rw [add_mul, one_div_mul_eq_div]; nlinarith
      have h2 : Real.log (Real.log (T + 5)) ≤ Real.log (T + 5) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      calc Real.log (Real.log (T + 5) / c₀ + 2)
        _ ≤ Real.log ((1 / c₀ + 2) * Real.log (T + 5)) := Real.log_le_log (by positivity) h1
        _ = Real.log (1 / c₀ + 2) + Real.log (Real.log (T + 5)) :=
            Real.log_mul (by positivity) (by linarith)
        _ ≤ C_inv + Real.log (T + 5) := by
            linarith [le_max_right (Real.log (2 / ρ₀ + 2)) (Real.log (1 / c₀ + 2))]
  have hright_bd : ∀ w : ℂ, 1 + r_T ≤ w.re → w.re ≤ 2 → |w.im| ≤ T →
      ‖logZetaOne w‖ ≤ 2 * C_inv + 3 * Real.log (T + 5) + Real.pi := by
    intro w hw1 hw2 hwim
    have hw_gt1 : 1 < w.re := by linarith
    rw [logZetaOne_eq hw_gt1 (by linarith)]
    have hlogζ : ‖Complex.logRiemannZeta w‖ ≤ C_inv + Real.log (T + 5) := by
      calc ‖Complex.logRiemannZeta w‖
        _ ≤ Real.log ((w.re - 1)⁻¹ + 2) := norm_logRiemannZeta_le_aux hw_gt1
        _ ≤ Real.log (1 / r_T + 2) := by
            refine Real.log_le_log (by positivity) ?_
            rw [one_div]; linarith [inv_anti₀ hrT_pos (by linarith : r_T ≤ w.re - 1)]
        _ ≤ C_inv + Real.log (T + 5) := hinv_le
    have hw_sub_lo : r_T ≤ ‖w - 1‖ := by
      have hre : (w - 1).re = w.re - 1 := by simp
      calc r_T ≤ w.re - 1 := by linarith
        _ ≤ |w.re - 1| := le_abs_self _
        _ = |(w - 1).re| := by rw [hre]
        _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
    have hw_sub_hi : ‖w - 1‖ ≤ T + 5 := by
      calc ‖w - 1‖
        _ ≤ |(w - 1).re| + |(w - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |w.re - 1| + |w.im| := by simp
        _ ≤ 1 + T := by rw [abs_of_nonneg (by linarith)]; linarith
        _ ≤ T + 5 := by linarith
    have habs_log : |Real.log ‖w - 1‖| ≤ C_inv + 2 * Real.log (T + 5) := by
      rw [abs_le]
      constructor
      · have h1 : Real.log r_T ≤ Real.log ‖w - 1‖ := Real.log_le_log hrT_pos hw_sub_lo
        have h2 : -Real.log r_T ≤ Real.log (1 / r_T + 2) := by
          rw [← Real.log_inv, ← one_div]
          exact Real.log_le_log (by positivity) (by linarith)
        linarith
      · exact (Real.log_le_log (hrT_pos.trans_le hw_sub_lo) hw_sub_hi).trans (by linarith)
    have hlog_w : ‖Complex.log (w - 1)‖ ≤ C_inv + 2 * Real.log (T + 5) + Real.pi := by
      calc ‖Complex.log (w - 1)‖
        _ ≤ |(Complex.log (w - 1)).re| + |(Complex.log (w - 1)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |Real.log ‖w - 1‖| + |Complex.arg (w - 1)| := by simp [Complex.log_re, Complex.log_im]
        _ ≤ (C_inv + 2 * Real.log (T + 5)) + Real.pi :=
            add_le_add habs_log (Complex.abs_arg_le_pi _)
    exact (norm_add_le _ _).trans (by linarith)
  by_cases hre : 1 + r_T ≤ s.re
  · have h1 := hright_bd s hre hs.1.2 (abs_le.mpr hs.2)
    have hpi : 0 < Real.pi := Real.pi_pos
    calc ‖logZetaOne s‖
      _ ≤ 2 * C_inv + 3 * Real.log (T + 5) + Real.pi := h1
      _ ≤ C_ζ * Real.log (T + 5) := by
          dsimp only [C_ζ]
          nlinarith [mul_nonneg hC_ld_pos.le (by positivity : 0 ≤ C_inv + 4)]
  · push Not at hre
    let w₀ : ℂ := ((1 + r_T : ℝ) : ℂ) + (s.im : ℂ) * I
    have hw₀_bd : ‖logZetaOne w₀‖ ≤ 2 * C_inv + 3 * Real.log (T + 5) + Real.pi :=
      hright_bd w₀ (by simp [w₀]) (by simp [w₀]; linarith) (by simpa [w₀] using abs_le.mpr hs.2)
    have hld_seg : ∀ σ ∈ Set.uIcc s.re (1 + r_T),
        ‖logDeriv riemannZeta₁ ((σ : ℂ) + (s.im : ℂ) * I)‖ ≤
          C_ld * (Real.log ((T + 4) / r_T) + 1) / r_T := by
      intro σ hσ
      rw [Set.uIcc_of_le hre.le] at hσ
      refine hld (r := r_T) (T := T) hrT_pos (by linarith) (by linarith)
        (fun w hw_re hw_im ↦ by
          by_cases hw52 : w.re < 5 / 2
          · exact hstrip T hT w ⟨⟨by linarith, hw52⟩,
              ⟨by linarith [(abs_le.mp hw_im).1], by linarith [(abs_le.mp hw_im).2]⟩⟩
          · exact riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
              (riemannZeta_ne_zero_of_one_lt_re (by linarith)))
        ((σ : ℂ) + (s.im : ℂ) * I) (by simp; linarith [hs.1.1, hσ.1])
        (by simp; linarith [hσ.2]) (by simpa using abs_le.mpr hs.2)
    have hftc : (∫ σ in s.re..(1 + r_T), logDeriv riemannZeta₁ ((σ : ℂ) + (s.im : ℂ) * I)) =
        logZetaOne w₀ - logZetaOne s := by
      have hderiv : ∀ σ ∈ Set.uIcc s.re (1 + r_T),
          HasDerivAt (fun u : ℝ ↦ logZetaOne ((u : ℂ) + (s.im : ℂ) * I))
            (logDeriv riemannZeta₁ ((σ : ℂ) + (s.im : ℂ) * I)) σ := by
        intro σ hσ
        rw [Set.uIcc_of_le hre.le] at hσ
        have hmem : ((σ : ℂ) + (s.im : ℂ) * I) ∈
            Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2) :=
          ⟨⟨by simp; linarith [hs.1.1, hσ.1], by simp; linarith [hσ.2]⟩,
           ⟨by simp; linarith [hs.2.1], by simp; linarith [hs.2.2]⟩⟩
        have h2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + (s.im : ℂ) * I) 1 σ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((s.im : ℂ) * I)
        simpa [Function.comp_def, one_smul] using (hspec.2.2.1 _ hmem).scomp σ h2
      have hcont : ContinuousOn (fun σ : ℝ ↦ logDeriv riemannZeta₁ ((σ : ℂ) + (s.im : ℂ) * I))
          (Set.uIcc s.re (1 + r_T)) := by
        have hdiff_ld : ContinuousOn (logDeriv riemannZeta₁)
            (Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2)) := by
          intro z hz
          have hne : riemannZeta₁ z ≠ 0 := hstrip T hT z hz
          have hcont_d : ContinuousAt (deriv riemannZeta₁) z :=
            (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
              z (Set.mem_univ z)).deriv.continuousAt
          have hcont_f : ContinuousAt riemannZeta₁ z :=
            differentiable_riemannZeta₁.continuous.continuousAt
          have heq : logDeriv riemannZeta₁ = fun w ↦ deriv riemannZeta₁ w / riemannZeta₁ w := by
            ext w; rw [logDeriv_apply]
          rw [heq]
          exact (hcont_d.div hcont_f hne).continuousWithinAt
        refine hdiff_ld.comp (by fun_prop) fun σ hσ ↦ ?_
        rw [Set.uIcc_of_le hre.le] at hσ
        exact ⟨⟨by simp; linarith [hs.1.1, hσ.1], by simp; linarith [hσ.2]⟩,
               ⟨by simp; linarith [hs.2.1], by simp; linarith [hs.2.2]⟩⟩
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      have hs_eq : ((s.re : ℂ) + (s.im : ℂ) * I) = s := Complex.re_add_im s
      simpa [w₀, hs_eq] using hres
    have hdiff_bd : ‖logZetaOne w₀ - logZetaOne s‖ ≤
        2 * C_ld * (Real.log ((T + 4) / r_T) + 1) := by
      rw [← hftc]
      have hlen : |(1 + r_T) - s.re| ≤ 2 * r_T := by
        rw [abs_of_nonneg (by linarith)]; linarith [hs.1.1]
      have hCnn : 0 ≤ C_ld * (Real.log ((T + 4) / r_T) + 1) / r_T := by
        have hge : 1 ≤ (T + 4) / r_T := (one_le_div hrT_pos).mpr (by linarith)
        have hln : 0 ≤ Real.log ((T + 4) / r_T) := Real.log_nonneg hge
        positivity
      calc ‖∫ σ in s.re..(1 + r_T), logDeriv riemannZeta₁ ((σ : ℂ) + (s.im : ℂ) * I)‖
        _ ≤ (C_ld * (Real.log ((T + 4) / r_T) + 1) / r_T) * |(1 + r_T) - s.re| :=
            intervalIntegral.norm_integral_le_of_norm_le_const
              (fun σ hσ ↦ hld_seg σ (Set.uIoc_subset_uIcc hσ))
        _ ≤ (C_ld * (Real.log ((T + 4) / r_T) + 1) / r_T) * (2 * r_T) :=
            mul_le_mul_of_nonneg_left hlen hCnn
        _ = 2 * C_ld * (Real.log ((T + 4) / r_T) + 1) := by field_simp [hrT_pos.ne']
    have hlog_ratio : Real.log ((T + 4) / r_T) ≤ C_inv + 2 * Real.log (T + 5) := by
      rw [div_eq_mul_inv, Real.log_mul (by linarith) (inv_ne_zero hrT_pos.ne')]
      have h1 : Real.log (T + 4) ≤ Real.log (T + 5) := Real.log_le_log (by linarith) (by linarith)
      have h2 : Real.log r_T⁻¹ ≤ Real.log (1 / r_T + 2) := by
        rw [one_div]; exact Real.log_le_log (inv_pos.mpr hrT_pos) (by linarith)
      linarith
    have hnorm_s : ‖logZetaOne s‖ ≤ ‖logZetaOne w₀‖ + ‖logZetaOne w₀ - logZetaOne s‖ := by
      calc ‖logZetaOne s‖ = ‖logZetaOne w₀ - (logZetaOne w₀ - logZetaOne s)‖ := by ring_nf
        _ ≤ ‖logZetaOne w₀‖ + ‖logZetaOne w₀ - logZetaOne s‖ := norm_sub_le _ _
    have hpi : 0 < Real.pi := Real.pi_pos
    have hCld_Cinv : 0 ≤ C_ld * C_inv := mul_nonneg hC_ld_pos.le hCinv_nn
    calc ‖logZetaOne s‖
      _ ≤ (2 * C_inv + 3 * Real.log (T + 5) + Real.pi) +
          2 * C_ld * (C_inv + 2 * Real.log (T + 5) + 1) := by nlinarith
      _ ≤ C_ζ * Real.log (T + 5) := by
          dsimp only [C_ζ]
          nlinarith [mul_le_mul_of_nonneg_left hlogT.le hCld_Cinv]

end PaperLib
