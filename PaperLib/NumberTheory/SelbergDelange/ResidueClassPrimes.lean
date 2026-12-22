module

public import PaperLib.NumberTheory.SelbergDelange.ResidueClassEuler
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.SiegelTheorem
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.SelbergDelange.RieszPerron
import PaperLib.NumberTheory.SelbergDelange.RieszTransfer
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds

/-!
# Asymptotic Counts for Integers with Prime Factors in Residue Classes

Let $Q \ge 1$ be an integer modulus and let $B \subseteq (\mathbb{Z}/Q\mathbb{Z})^\times$ be a
nonempty set of reduced residue classes modulo $Q$, with density
$\beta = |B| / \varphi(Q) \in (0, 1]$. This module establishes the Selberg--Delange asymptotic
formula for the counting function of $\mathcal{P}(Q, B)$ (integers $1 \le n \le x$ all of whose
prime factors reduce into $B$ modulo $Q$; Landau 1908; Chang--Martin,
*Int. J. Number Theory* 16 (2020), 1377--1405):
$$
  \#\{1 \le n \le x : n \in \mathcal{P}(Q, B)\}
  = \frac{G_B(1)}{\Gamma(\beta)}\, x (\log x)^{\beta - 1}
    + O_{Q, B}\!\bigl(x (\log x)^{\beta - 2}\bigr)
  \qquad (x \ge 2),
$$
together with the $O(x (\log x)^{\beta - 5/4})$ form, the singleton specialization $B = \{1\}$
with its explicit $\varphi(Q)$-th power factorization of $G_{\{1\}}(1)$, and the explicit example
$Q = 4, B = \{1\}$.

The proof combines the Euler-product cofactor theory from
`PaperLib.NumberTheory.SelbergDelange.ResidueClassEuler`, zero-free regions for $\zeta(s)$ and
nonprincipal $L(s, \chi)$ (including Siegel's real-zero exclusion), patched holomorphic logarithms
on open rectangles via `Complex.exists_holomorphic_log_openRect`, Borel--Carathéodory polynomial
growth bounds, and the Hankel-contour Selberg--Delange transfer theorem
`ArithmeticFunction.exists_abs_sum_Icc_sub_selbergDelange_le`, entirely under standard Lean axioms.

## Main declarations

- `DirichletCharacter.exists_abs_card_residuePrimeSet_sub_le`: sharp
  $O(x (\log x)^{\beta - 2})$ asymptotic for $\mathcal{P}(Q, B)$ for any nonempty
  $B \subseteq (\mathbb{Z}/Q\mathbb{Z})^\times$.
- `DirichletCharacter.exists_abs_card_residuePrimeSet_sub_le_quarter`:
  $O(x (\log x)^{\beta - 5/4})$ form of the asymptotic for $\mathcal{P}(Q, B)$.
- `DirichletCharacter.residuePrimeCofactorOne_singleton_one_pow_totient`:
  $\varphi(Q)$-th power identity for the leading cofactor $G_{\{1\}}(1)$ at $B = \{1\}$.
- `DirichletCharacter.exists_abs_card_residuePrimeSet_singleton_one_le`:
  specialization of the asymptotic to $B = \{1\}$ with exponent $\beta = \varphi(Q)^{-1}$.
- `DirichletCharacter.exists_abs_card_residuePrimeSet_four_one_le`:
  explicit example at $Q = 4, B = \{1\}$ ($\beta = 1/2$, $\Gamma(1/2) = \sqrt{\pi}$).

## References

* Greg Martin, Chau Nguyen, *The least primary factor of the multiplicative group*,
  arXiv:2403.02548 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology Complex
open scoped Complex

namespace DirichletCharacter

/-! ### 1. Global Patched Holomorphic Logarithms on Open Rectangles -/

private lemma convex_openRect_aux (a b c d : ℝ) : Convex ℝ (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  intro z hz w hw α β hα hβ hαβ
  have hre : (α • z + β • w).re = α * z.re + β * w.re := by simp
  have him : (α • z + β • w).im = α * z.im + β * w.im := by simp
  refine ⟨?_, ?_⟩
  · change (α • z + β • w).re ∈ Set.Ioo a b
    rw [hre]; exact convex_Ioo a b hz.1 hw.1 hα hβ hαβ
  · change (α • z + β • w).im ∈ Set.Ioo c d
    rw [him]; exact convex_Ioo c d hz.2 hw.2 hα hβ hαβ

private lemma eqOn_of_hasDerivAt_openRect {a b c d : ℝ} {f g₁ g₂ : ℂ → ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ Set.Ioo a b ×ℂ Set.Ioo c d) (h0 : g₁ z₀ = g₂ z₀)
    (hg₁ : ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, HasDerivAt g₁ (f z) z)
    (hg₂ : ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, HasDerivAt g₂ (f z) z) :
    ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, g₁ z = g₂ z := by
  let U : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo c d
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hdiff : ∀ z ∈ U, HasDerivAt (g₁ - g₂) 0 z := fun z hz ↦ by
    simpa [sub_self] using (hg₁ z hz).sub (hg₂ z hz)
  intro z hz
  have hconst := (convex_openRect_aux a b c d).is_const_of_fderivWithin_eq_zero
    (fun w hw ↦ (hdiff w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ by
      rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hw) (hdiff w hw).differentiableAt,
        (hdiff w hw).hasFDerivAt.fderiv]
      ext; simp)
    hz hz₀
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

private def IsGoodRect (F : ℂ → ℂ) (a h : ℝ) : Prop :=
  a < 2 ∧ 0 < h ∧
    DifferentiableOn ℂ F (Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h) ∧
    ∀ z ∈ Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h, F z ≠ 0

private lemma two_mem_goodRect {F : ℂ → ℂ} {a h : ℝ} (hrect : IsGoodRect F a h) :
    (2 : ℂ) ∈ Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [hrect.1, hrect.2.1]

private noncomputable def rectLog (F : ℂ → ℂ) (w₀ : ℂ) (hw₀ : Complex.exp w₀ = F 2)
    (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ p : ℝ × ℝ, IsGoodRect F p.1 p.2 ∧
      z ∈ Set.Ioo p.1 (5 / 2) ×ℂ Set.Ioo (-p.2) p.2 then
    (Complex.exists_holomorphic_log_openRect (by linarith [h.choose_spec.1.1])
      (by linarith [h.choose_spec.1.2.1]) h.choose_spec.1.2.2.1 h.choose_spec.1.2.2.2
      (two_mem_goodRect h.choose_spec.1) hw₀).choose z
  else 0

private lemma rectLog_spec {F : ℂ → ℂ} {w₀ : ℂ} (hw₀ : Complex.exp w₀ = F 2)
    {a h : ℝ} (hrect : IsGoodRect F a h) :
    let U := Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h
    DifferentiableOn ℂ (rectLog F w₀ hw₀) U ∧
      (∀ z ∈ U, Complex.exp (rectLog F w₀ hw₀ z) = F z) ∧
      (∀ z ∈ U, HasDerivAt (rectLog F w₀ hw₀) (logDeriv F z) z) ∧
      rectLog F w₀ hw₀ 2 = w₀ := by
  classical
  let U : Set ℂ := Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨g, hg2, hg_diff, hg_deriv, hg_exp⟩ :=
    Complex.exists_holomorphic_log_openRect (by linarith [hrect.1]) (by linarith [hrect.2.1])
      hrect.2.2.1 hrect.2.2.2 (two_mem_goodRect hrect) hw₀
  have hEq : ∀ z ∈ U, rectLog F w₀ hw₀ z = g z := by
    intro z hz
    have hex : ∃ p : ℝ × ℝ, IsGoodRect F p.1 p.2 ∧
        z ∈ Set.Ioo p.1 (5 / 2) ×ℂ Set.Ioo (-p.2) p.2 := ⟨(a, h), hrect, hz⟩
    rw [rectLog, dite_eq_left hex]
    set p := hex.choose
    have hp : IsGoodRect F p.1 p.2 := hex.choose_spec.1
    have hzp : z ∈ Set.Ioo p.1 (5 / 2) ×ℂ Set.Ioo (-p.2) p.2 := hex.choose_spec.2
    set hex' := Complex.exists_holomorphic_log_openRect (by linarith [hp.1])
      (by linarith [hp.2.1]) hp.2.2.1 hp.2.2.2 (two_mem_goodRect hp) hw₀
    set g' := hex'.choose
    have hg'_spec := hex'.choose_spec
    let V : Set ℂ := Set.Ioo (max a p.1) (5 / 2) ×ℂ Set.Ioo (-(min h p.2)) (min h p.2)
    have hVU : V ⊆ U := fun w hw ↦
      ⟨⟨(le_max_left a p.1).trans_lt hw.1.1, hw.1.2⟩,
        ⟨(neg_le_neg (min_le_left h p.2)).trans_lt hw.2.1, hw.2.2.trans_le (min_le_left h p.2)⟩⟩
    have hVp : V ⊆ Set.Ioo p.1 (5 / 2) ×ℂ Set.Ioo (-p.2) p.2 := fun w hw ↦
      ⟨⟨(le_max_right a p.1).trans_lt hw.1.1, hw.1.2⟩,
        ⟨(neg_le_neg (min_le_right h p.2)).trans_lt hw.2.1,
          hw.2.2.trans_le (min_le_right h p.2)⟩⟩
    have h2V : (2 : ℂ) ∈ V := by
      refine ⟨⟨max_lt hrect.1 hp.1, by norm_num⟩, ⟨?_, lt_min hrect.2.1 hp.2.1⟩⟩
      simp [lt_min hrect.2.1 hp.2.1]
    have hzV : z ∈ V :=
      ⟨⟨max_lt hz.1.1 hzp.1.1, hz.1.2⟩,
        ⟨neg_lt.mpr (lt_min (neg_lt.mp hz.2.1) (neg_lt.mp hzp.2.1)), lt_min hz.2.2 hzp.2.2⟩⟩
    exact eqOn_of_hasDerivAt_openRect h2V (hg'_spec.1.trans hg2.symm)
      (fun w hw ↦ hg'_spec.2.2.1 w (hVp hw)) (fun w hw ↦ hg_deriv w (hVU hw)) z hzV
  refine ⟨hg_diff.congr hEq, fun z hz ↦ by rw [hEq z hz]; exact hg_exp z hz,
    fun z hz ↦ (hg_deriv z hz).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU_open.mem_nhds hz, hEq⟩), by rw [hEq 2 (two_mem_goodRect hrect), hg2]⟩

private lemma rectLog_eq_of_exp_eq {F G : ℂ → ℂ} {w₀ : ℂ} (hw₀ : Complex.exp w₀ = F 2)
    (hF : DifferentiableOn ℂ F {z : ℂ | 1 < z.re}) (hFne : ∀ z : ℂ, 1 < z.re → F z ≠ 0)
    (hG : DifferentiableOn ℂ G {z : ℂ | 1 < z.re}) (hG2 : G 2 = w₀)
    (hexp : ∀ z : ℂ, 1 < z.re → Complex.exp (G z) = F z) :
    ∀ z : ℂ, 1 < z.re → z.re < 5 / 2 → rectLog F w₀ hw₀ z = G z := by
  intro z hz1 hz2
  let h : ℝ := |z.im| + 1
  have hh : 0 < h := by positivity
  let U : Set ℂ := Set.Ioo (1 : ℝ) (5 / 2) ×ℂ Set.Ioo (-h) h
  have hU_sub : U ⊆ {w : ℂ | 1 < w.re} := fun w hw ↦ hw.1.1
  have hrect : IsGoodRect F 1 h :=
    ⟨by norm_num, hh, hF.mono hU_sub, fun w hw ↦ hFne w (hU_sub hw)⟩
  have hspec := rectLog_spec hw₀ hrect
  have hG_deriv := hasDerivAt_logDeriv_of_exp_eq (isOpen_Ioo.reProdIm isOpen_Ioo)
    hrect.2.2.1 (hG.mono hU_sub) hrect.2.2.2 (fun w hw ↦ hexp w (hU_sub hw))
  have hzU : z ∈ U :=
    ⟨⟨hz1, hz2⟩, ⟨by linarith [neg_abs_le z.im], by linarith [le_abs_self z.im]⟩⟩
  exact eqOn_of_hasDerivAt_openRect (two_mem_goodRect hrect) (hspec.2.2.2.trans hG2.symm)
    hspec.2.2.1 hG_deriv z hzU

/-! ### 2. Borel–Carathéodory Bounds and Half-Plane Estimates -/

private lemma norm_le_of_borelCaratheodory_ball {g : ℂ → ℂ} {w₀ s : ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (Metric.ball w₀ (3 * r)))
    (hre : ∀ w ∈ Metric.ball w₀ (3 * r), (g w).re ≤ M)
    (hs : ‖s - w₀‖ ≤ 2 * r) :
    ‖g s‖ ≤ 4 * M + 5 * ‖g w₀‖ := by
  let f : ℂ → ℂ := fun u ↦ g (w₀ + u)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 (3 * r)) := by
    refine hg.comp ((differentiable_const w₀).add differentiable_id).differentiableOn ?_
    intro u hu
    simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hf_re : Set.MapsTo f (Metric.ball 0 (3 * r)) {z : ℂ | z.re ≤ M} := fun u hu ↦
    hre (w₀ + u) (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
  have hu_mem : s - w₀ ∈ Metric.ball (0 : ℂ) (3 * r) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hbc := Complex.borelCaratheodory hM hf_diff hf_re (by positivity) hu_mem
  have hfs : f (s - w₀) = g s := by simp [f]
  have hf0 : f 0 = g w₀ := by simp [f]
  rw [hfs, hf0] at hbc
  have hden : r ≤ 3 * r - ‖s - w₀‖ := by linarith
  have h1 : 2 * M * ‖s - w₀‖ / (3 * r - ‖s - w₀‖) ≤ 4 * M := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : ‖g w₀‖ * (3 * r + ‖s - w₀‖) / (3 * r - ‖s - w₀‖) ≤ 5 * ‖g w₀‖ := by
    rw [div_le_iff₀ (by linarith)]
    have hnn : 0 ≤ ‖g w₀‖ := norm_nonneg _
    nlinarith
  linarith

private lemma re_logRiemannZeta_ofReal_le {σ : ℝ} (hσ : 1 < σ) :
    (Complex.logRiemannZeta (σ : ℂ)).re ≤ Real.log ((σ - 1)⁻¹ + 2) := by
  have hσ_re : (1 : ℝ) < ((σ : ℂ)).re := by simpa using hσ
  have hσ_ne : (σ : ℂ) ≠ 1 := fun h ↦ by
    have : σ = 1 := by exact_mod_cast h
    linarith
  have hexp : Real.exp (Complex.logRiemannZeta (σ : ℂ)).re = ‖riemannZeta (σ : ℂ)‖ := by
    rw [← Complex.norm_exp, Complex.exp_logRiemannZeta hσ_re]
  have hζ_pos : 0 < ‖riemannZeta (σ : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hσ_re)
  have hnorm_le : ‖riemannZeta (σ : ℂ)‖ ≤ (σ - 1)⁻¹ + 2 := by
    rw [riemannZeta_eq_inv_sub_mul hσ_ne, norm_mul, norm_inv]
    have hsub : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hζ1 := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₁_le (s := (σ : ℂ))
      (by simp; linarith)
    have hσn : ‖(σ : ℂ)‖ = σ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hsub, hσn, Complex.ofReal_re, div_self (by linarith : σ ≠ 0)] at hζ1
    rw [hsub]
    calc (σ - 1)⁻¹ * ‖riemannZeta₁ (σ : ℂ)‖
        ≤ (σ - 1)⁻¹ * (1 + (σ - 1) * (1 + 1)) :=
          mul_le_mul_of_nonneg_left hζ1 (inv_nonneg.mpr (by linarith))
      _ = (σ - 1)⁻¹ + 2 := by field_simp [show σ - 1 ≠ 0 by linarith]; ring
  rw [← Real.log_exp (Complex.logRiemannZeta (σ : ℂ)).re, hexp]
  exact Real.log_le_log hζ_pos hnorm_le

private lemma norm_LSeries_eulerLogCoeff_le_log {Q : ℕ} (χ : DirichletCharacter ℂ Q) {s : ℂ}
    (hs : 1 < s.re) :
    ‖LSeries χ.eulerLogCoeff s‖ ≤ Real.log ((s.re - 1)⁻¹ + 2) := by
  let σ : ℝ := s.re
  have hσ : 1 < σ := hs
  let f₁ : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ)
  have hsum_χ : Summable (LSeries.term χ.eulerLogCoeff s) := χ.LSeriesSummable_eulerLogCoeff hs
  have hsum_ζ : Summable (LSeries.term f₁ (σ : ℂ)) := by
    have h1 := (1 : DirichletCharacter ℂ 1).LSeriesSummable_eulerLogCoeff (s := (σ : ℂ))
      (by simpa [σ] using hσ)
    refine h1.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, eulerLogCoeff_apply, f₁]
      have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
      rw [MulChar.one_apply hu, one_mul]
      push_cast; rfl
  have hterm : ∀ n : ℕ, ‖LSeries.term χ.eulerLogCoeff s n‖ ≤ (LSeries.term f₁ (σ : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [LSeries.term_of_ne_zero, eulerLogCoeff_apply, f₁]
      · have hn2 : (2 : ℕ) ≤ n := by omega
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hpow_eq : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ σ := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hpow_re : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
        simp only [LSeries.term_of_ne_zero hn, eulerLogCoeff_apply, f₁]
        rw [norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hΛ_nn, abs_of_pos hlog_pos, hpow_eq, hpow_re,
          ← Complex.ofReal_div, Complex.ofReal_re]
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_of_le_one_left hΛ_nn (χ.norm_le_one n)) hlog_pos.le)
          (Real.rpow_nonneg hn_pos.le σ)
  have hre_sum : Summable (fun n ↦ (LSeries.term f₁ (σ : ℂ) n).re) :=
    Complex.reCLM.summable hsum_ζ
  have hle : ‖LSeries χ.eulerLogCoeff s‖ ≤ (Complex.logRiemannZeta (σ : ℂ)).re := by
    calc ‖LSeries χ.eulerLogCoeff s‖
        = ‖∑' n, LSeries.term χ.eulerLogCoeff s n‖ := rfl
      _ ≤ ∑' n, ‖LSeries.term χ.eulerLogCoeff s n‖ := norm_tsum_le_tsum_norm hsum_χ.norm
      _ ≤ ∑' n, (LSeries.term f₁ (σ : ℂ) n).re := hsum_χ.norm.tsum_le_tsum hterm hre_sum
      _ = (∑' n, LSeries.term f₁ (σ : ℂ) n).re := (Complex.re_tsum hsum_ζ).symm
      _ = (Complex.logRiemannZeta (σ : ℂ)).re := by
          rw [Complex.logRiemannZeta_def, LSeries]
          congr 1
          refine tsum_congr fun n ↦ ?_
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · simp [LSeries.term_of_ne_zero hn, f₁]
  exact hle.trans (re_logRiemannZeta_ofReal_le hσ)

private lemma norm_logRiemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖Complex.logRiemannZeta s‖ ≤ Real.log ((s.re - 1)⁻¹ + 2) := by
  rw [Complex.logRiemannZeta_eq_LSeries_eulerLogCoeff]
  exact norm_LSeries_eulerLogCoeff_le_log (1 : DirichletCharacter ℂ 1) hs

private lemma im_logRiemannZeta_ofReal {σ : ℝ} (hσ : 1 < σ) :
    (Complex.logRiemannZeta (σ : ℂ)).im = 0 := by
  rw [Complex.logRiemannZeta_eq_LSeries_eulerLogCoeff, LSeries]
  have hsum : Summable (LSeries.term (1 : DirichletCharacter ℂ 1).eulerLogCoeff (σ : ℂ)) :=
    (1 : DirichletCharacter ℂ 1).LSeriesSummable_eulerLogCoeff (by simpa using hσ)
  rw [Complex.im_tsum hsum]
  suffices (fun n ↦ (LSeries.term (1 : DirichletCharacter ℂ 1).eulerLogCoeff (σ : ℂ) n).im) =
      fun _ ↦ 0 by
    rw [this, tsum_zero]
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn, eulerLogCoeff_apply]
    have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
    rw [MulChar.one_apply hu, one_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, ← Complex.ofReal_div,
      Complex.ofReal_im]

private lemma norm_log_sub_one_le {z : ℂ} {r T : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hT : 2 ≤ T)
    (hlo : 1 + r ≤ z.re) (hhi : z.re ≤ 2) (him : |z.im| ≤ T) :
    ‖Complex.log (z - 1)‖ ≤ Real.log (1 / r) + Real.log (T + 5) + Real.pi := by
  have hre_ge : r ≤ (z - 1).re := by simp; linarith
  have hnorm_ge : r ≤ ‖z - 1‖ :=
    hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (z - 1)))
  have hnorm_le : ‖z - 1‖ ≤ T + 5 := by
    calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im (z - 1)
      _ = |z.re - 1| + |z.im| := by simp
      _ ≤ 1 + T := by rw [abs_of_nonneg (by linarith)]; linarith
      _ ≤ T + 5 := by linarith
  have hlog_ge : -Real.log (1 / r) ≤ Real.log ‖z - 1‖ := by
    rw [one_div, Real.log_inv, neg_neg]
    exact Real.log_le_log hr0 hnorm_ge
  have hlog_le : Real.log ‖z - 1‖ ≤ Real.log (T + 5) :=
    Real.log_le_log (hr0.trans_le hnorm_ge) hnorm_le
  have hlog_r_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [one_le_div hr0]; exact hr1)
  have hlog_T_nn : 0 ≤ Real.log (T + 5) := Real.log_nonneg (by linarith)
  have habs : |Real.log ‖z - 1‖| ≤ Real.log (1 / r) + Real.log (T + 5) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc ‖Complex.log (z - 1)‖
      = ‖(Real.log ‖z - 1‖ : ℂ) + (z - 1).arg * I‖ := by rw [Complex.log]
    _ ≤ ‖(Real.log ‖z - 1‖ : ℂ)‖ + ‖((z - 1).arg : ℂ) * I‖ := norm_add_le _ _
    _ = |Real.log ‖z - 1‖| + |(z - 1).arg| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (Real.log (1 / r) + Real.log (T + 5)) + Real.pi :=
        add_le_add habs (Complex.abs_arg_le_pi (z - 1))

private lemma one_lt_log_add_five {T : ℝ} (hT : 2 ≤ T) : 1 < Real.log (T + 5) := by
  have he : Real.exp 1 < T + 5 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) he

private lemma norm_log_one_sub_prime_cpow_le {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : (3 / 4 : ℝ) ≤ s.re) :
    ‖Complex.log (1 - (p : ℂ) ^ (-s))‖ ≤ |Real.log (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))| +
      Real.log 2 + Real.pi := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hnorm_p : ‖(p : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
  have h2lt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hlo : 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
    rw [norm_one] at h1
    linarith
  have hhi : ‖1 - (p : ℂ) ^ (-s)‖ ≤ 2 := by
    calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [norm_one]; linarith
      _ ≤ 2 := by linarith
  have hlo_pos : 0 < 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by linarith
  have hlog_lo : Real.log (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))) ≤ Real.log ‖1 - (p : ℂ) ^ (-s)‖ :=
    Real.log_le_log hlo_pos hlo
  have hlog_hi : Real.log ‖1 - (p : ℂ) ^ (-s)‖ ≤ Real.log 2 :=
    Real.log_le_log (hlo_pos.trans_le hlo) hhi
  have habs : |Real.log ‖1 - (p : ℂ) ^ (-s)‖| ≤
      |Real.log (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))| + Real.log 2 := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))))],
      by linarith [abs_nonneg (Real.log (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))))]⟩
  calc ‖Complex.log (1 - (p : ℂ) ^ (-s))‖
      = ‖(Real.log ‖1 - (p : ℂ) ^ (-s)‖ : ℂ) + (1 - (p : ℂ) ^ (-s)).arg * I‖ := by
        rw [Complex.log]
    _ ≤ ‖(Real.log ‖1 - (p : ℂ) ^ (-s)‖ : ℂ)‖ + ‖((1 - (p : ℂ) ^ (-s)).arg : ℂ) * I‖ :=
        norm_add_le _ _
    _ = |Real.log ‖1 - (p : ℂ) ^ (-s)‖| + |(1 - (p : ℂ) ^ (-s)).arg| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (|Real.log (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))| + Real.log 2) + Real.pi :=
        add_le_add habs (Complex.abs_arg_le_pi _)

private lemma differentiableOn_log_one_sub_prime_cpow {p : ℕ} (hp : p.Prime) :
    DifferentiableOn ℂ (fun s : ℂ ↦ Complex.log (1 - (p : ℂ) ^ (-s))) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs0 : (0 : ℝ) < s.re := by change (1 : ℝ) / 2 < s.re at hs; linarith
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (p : ℂ) ^ (-w)) s :=
    ((differentiableAt_id.neg).const_cpow (Or.inl hp0)).const_sub 1
  have hslit : 1 - (p : ℂ) ^ (-s) ∈ Complex.slitPlane := by
    have hnorm : ‖-((p : ℂ) ^ (-s))‖ < 1 := by
      rw [norm_neg, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
      calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
        _ < 1 := by
            rw [Real.rpow_neg (by norm_num)]
            exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hs0)
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hnorm
  exact ((Complex.differentiableAt_log hslit).comp s hcpow).differentiableWithinAt

/-! ### 3. Zero-Free Parameters and Global Analytic Cofactor Construction -/

private lemma riemannZeta₁_ne_zero_of_riemannZeta_ne_zero {s : ℂ} (h : riemannZeta s ≠ 0) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp
  · intro h0
    apply h
    rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero]

private lemma exists_residuePrime_zeroFree_params (Q : ℕ) [NeZero Q] :
    ∃ ρ₀ c₀ : ℝ,
      0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧ 0 < c₀ ∧
      IsGoodRect riemannZeta₁ (1 - 2 * ρ₀) 3 ∧
      (∀ χ : DirichletCharacter ℂ Q, χ ≠ 1 → IsGoodRect χ.LFunction (1 - 2 * ρ₀) 3) ∧
      (∀ T : ℝ, 2 ≤ T →
        let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
        IsGoodRect riemannZeta₁ (1 - 4 * r_T) (T + 2)) ∧
      (∀ χ : DirichletCharacter ℂ Q, χ ≠ 1 → ∀ T : ℝ, 2 ≤ T →
        let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
        IsGoodRect χ.LFunction (1 - 4 * r_T) (T + 2)) := by
  obtain ⟨c₁, hc₁_pos, hzf_ζ⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region
  obtain ⟨c₂, hc₂_pos, hzf_L⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_LFunction_zeroFree_region_siegel
      (ε := (1 / 2 : ℝ)) (by norm_num)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ_ge1
  have hlog6_nn : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hlog6Q_nn : 0 ≤ Real.log (6 * (Q : ℝ)) := Real.log_nonneg (by linarith)
  let w_Q : ℝ := min (c₁ / (Real.log 6 + 2))
    (min (c₂ / (Real.log (6 * (Q : ℝ)) + 2)) (c₂ * (Q : ℝ) ^ (-(1 / 2 : ℝ))))
  have hw_Q_pos : 0 < w_Q := by
    refine lt_min (div_pos hc₁_pos (by linarith)) (lt_min (div_pos hc₂_pos (by linarith)) ?_)
    exact mul_pos hc₂_pos (Real.rpow_pos_of_pos hQ_pos _)
  let ρ₀ : ℝ := min (1 / 16) (w_Q / 4)
  have hρ₀_pos : 0 < ρ₀ := lt_min (by norm_num) (by linarith)
  have hρ₀_le16 : ρ₀ ≤ 1 / 16 := min_le_left _ _
  have h4ρ₀_le : 4 * ρ₀ ≤ w_Q := by linarith [min_le_right (1 / 16 : ℝ) (w_Q / 4)]
  let c₀ : ℝ := min (c₁ / 12) (c₂ / (4 * (Real.log (Q : ℝ) + 3)))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (div_pos hc₂_pos (by linarith))
  refine ⟨ρ₀, c₀, hρ₀_pos, hρ₀_le16, hc₀_pos, ?_, ?_, ?_, ?_⟩
  · refine ⟨by linarith, by norm_num, differentiable_riemannZeta₁.differentiableOn, fun w hw ↦ ?_⟩
    apply riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
    apply hzf_ζ
    have hw_im : |w.im| ≤ 3 := abs_le.mpr ⟨hw.2.1.le, hw.2.2.le⟩
    have hlog_le : Real.log (|w.im| + 3) + 2 ≤ Real.log 6 + 2 := by gcongr; linarith
    have hdiv : c₁ / (Real.log 6 + 2) ≤ c₁ / (Real.log (|w.im| + 3) + 2) :=
      div_le_div_of_nonneg_left hc₁_pos.le (by
        have := Real.log_nonneg (by linarith [abs_nonneg w.im] : (1 : ℝ) ≤ |w.im| + 3); linarith)
        hlog_le
    have h2ρ_le : 2 * ρ₀ ≤ c₁ / (Real.log 6 + 2) :=
      (by linarith : 2 * ρ₀ ≤ w_Q).trans (min_le_left _ _)
    linarith [hw.1.1]
  · intro χ hχ
    refine ⟨by linarith, by norm_num,
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn, fun w hw ↦ ?_⟩
    apply hzf_L Q χ hχ
    have hw_im : |w.im| ≤ 3 := abs_le.mpr ⟨hw.2.1.le, hw.2.2.le⟩
    have hQim_ge1 : (1 : ℝ) ≤ (Q : ℝ) * (|w.im| + 3) := by nlinarith [abs_nonneg w.im]
    have hlog_le : Real.log ((Q : ℝ) * (|w.im| + 3)) + 2 ≤ Real.log (6 * (Q : ℝ)) + 2 := by
      have h1 : Real.log ((Q : ℝ) * (|w.im| + 3)) ≤ Real.log (6 * (Q : ℝ)) :=
        Real.log_le_log (by linarith) (by nlinarith)
      linarith
    have hdiv : c₂ / (Real.log (6 * (Q : ℝ)) + 2) ≤
        c₂ / (Real.log ((Q : ℝ) * (|w.im| + 3)) + 2) :=
      div_le_div_of_nonneg_left hc₂_pos.le (by linarith [Real.log_nonneg hQim_ge1]) hlog_le
    have h2ρ_w : 2 * ρ₀ ≤ w_Q := by linarith
    have h2ρ_1 : 2 * ρ₀ ≤ c₂ / (Real.log ((Q : ℝ) * (|w.im| + 3)) + 2) :=
      (h2ρ_w.trans ((min_le_right _ _).trans (min_le_left _ _))).trans hdiv
    have h2ρ_2 : 2 * ρ₀ ≤ c₂ * (Q : ℝ) ^ (-(1 / 2 : ℝ)) :=
      h2ρ_w.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [hw.1.1, le_min h2ρ_1 h2ρ_2]
  · intro T hT r_T
    have hlogT : 1 < Real.log (T + 5) := one_lt_log_add_five hT
    have hrT_pos : 0 < r_T := lt_min (by positivity) (div_pos hc₀_pos (by linarith))
    refine ⟨by linarith, by linarith, differentiable_riemannZeta₁.differentiableOn, fun w hw ↦ ?_⟩
    apply riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
    apply hzf_ζ
    have hw_im : |w.im| ≤ T + 2 := abs_le.mpr ⟨hw.2.1.le, hw.2.2.le⟩
    have hlog_le : Real.log (|w.im| + 3) + 2 ≤ 3 * Real.log (T + 5) := by
      have h1 : Real.log (|w.im| + 3) ≤ Real.log (T + 5) :=
        Real.log_le_log (by linarith [abs_nonneg w.im]) (by linarith)
      linarith
    have h4r : 4 * r_T ≤ c₁ / (Real.log (|w.im| + 3) + 2) := by
      calc 4 * r_T ≤ 4 * (c₀ / Real.log (T + 5)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ ≤ 4 * ((c₁ / 12) / Real.log (T + 5)) := by gcongr; exact min_le_left _ _
        _ = c₁ / (3 * Real.log (T + 5)) := by ring
        _ ≤ c₁ / (Real.log (|w.im| + 3) + 2) :=
            div_le_div_of_nonneg_left hc₁_pos.le
              (by linarith [Real.log_nonneg (by linarith [abs_nonneg w.im] : (1 : ℝ) ≤ |w.im| + 3)])
              hlog_le
    linarith [hw.1.1]
  · intro χ hχ T hT r_T
    have hlogT : 1 < Real.log (T + 5) := one_lt_log_add_five hT
    have hrT_pos : 0 < r_T := lt_min (by positivity) (div_pos hc₀_pos (by linarith))
    refine ⟨by linarith, by linarith,
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn, fun w hw ↦ ?_⟩
    apply hzf_L Q χ hχ
    have hw_im : |w.im| ≤ T + 2 := abs_le.mpr ⟨hw.2.1.le, hw.2.2.le⟩
    have hQim_ge1 : (1 : ℝ) ≤ (Q : ℝ) * (|w.im| + 3) := by nlinarith [abs_nonneg w.im]
    have hlog_le : Real.log ((Q : ℝ) * (|w.im| + 3)) + 2 ≤
        (Real.log (Q : ℝ) + 3) * Real.log (T + 5) := by
      have h1 : Real.log ((Q : ℝ) * (|w.im| + 3)) ≤ Real.log (Q : ℝ) + Real.log (T + 5) := by
        rw [← Real.log_mul hQ_pos.ne' (by linarith)]
        exact Real.log_le_log (by linarith) (by nlinarith)
      nlinarith
    have h4r_1 : 4 * r_T ≤ c₂ / (Real.log ((Q : ℝ) * (|w.im| + 3)) + 2) := by
      have hden1 : Real.log (Q : ℝ) + 3 ≠ 0 := by linarith
      have hden2 : Real.log (T + 5) ≠ 0 := by linarith
      calc 4 * r_T ≤ 4 * (c₀ / Real.log (T + 5)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ ≤ 4 * ((c₂ / (4 * (Real.log (Q : ℝ) + 3))) / Real.log (T + 5)) := by
            gcongr; exact min_le_right _ _
        _ = c₂ / ((Real.log (Q : ℝ) + 3) * Real.log (T + 5)) := by field_simp
        _ ≤ c₂ / (Real.log ((Q : ℝ) * (|w.im| + 3)) + 2) :=
            div_le_div_of_nonneg_left hc₂_pos.le (by linarith [Real.log_nonneg hQim_ge1]) hlog_le
    have h4r_2 : 4 * r_T ≤ c₂ * (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 : 4 * r_T ≤ 2 * ρ₀ := by linarith [min_le_left (ρ₀ / 2) (c₀ / Real.log (T + 5))]
      have h2 : 2 * ρ₀ ≤ w_Q := by linarith
      exact (h1.trans h2).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [hw.1.1, le_min h4r_1 h4r_2]

private lemma exp_logRiemannZeta_two :
    Complex.exp (Complex.logRiemannZeta 2) = riemannZeta₁ 2 := by
  rw [Complex.exp_logRiemannZeta (by norm_num),
    riemannZeta_eq_inv_sub_mul (by norm_num : (2 : ℂ) ≠ 1)]
  norm_num

private noncomputable def logZetaOne : ℂ → ℂ :=
  rectLog riemannZeta₁ (Complex.logRiemannZeta 2) exp_logRiemannZeta_two

private noncomputable def logDirichletL {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) : ℂ → ℂ :=
  rectLog χ.LFunction (LSeries χ.eulerLogCoeff 2) (χ.exp_LSeries_eulerLogCoeff (by norm_num))

private lemma logZetaOne_spec {a h : ℝ} (hrect : IsGoodRect riemannZeta₁ a h) :
    let U := Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h
    DifferentiableOn ℂ logZetaOne U ∧
      (∀ z ∈ U, Complex.exp (logZetaOne z) = riemannZeta₁ z) ∧
      (∀ z ∈ U, HasDerivAt logZetaOne (logDeriv riemannZeta₁ z) z) ∧
      logZetaOne 2 = Complex.logRiemannZeta 2 :=
  rectLog_spec exp_logRiemannZeta_two hrect

private lemma logDirichletL_spec {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {a h : ℝ}
    (hrect : IsGoodRect χ.LFunction a h) :
    let U := Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h
    DifferentiableOn ℂ (logDirichletL χ) U ∧
      (∀ z ∈ U, Complex.exp (logDirichletL χ z) = χ.LFunction z) ∧
      (∀ z ∈ U, HasDerivAt (logDirichletL χ) (logDeriv χ.LFunction z) z) ∧
      logDirichletL χ 2 = LSeries χ.eulerLogCoeff 2 :=
  rectLog_spec (χ.exp_LSeries_eulerLogCoeff (by norm_num)) hrect

private lemma logDirichletL_eq {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1)
    {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 5 / 2) :
    logDirichletL χ s = LSeries χ.eulerLogCoeff s :=
  rectLog_eq_of_exp_eq (χ.exp_LSeries_eulerLogCoeff (by norm_num))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    (fun w hw ↦ χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hw.le)
    χ.differentiableOn_LSeries_eulerLogCoeff rfl
    (fun w hw ↦ χ.exp_LSeries_eulerLogCoeff hw) s hs1 hs2

private lemma logZetaOne_eq {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 5 / 2) :
    logZetaOne s = Complex.logRiemannZeta s + Complex.log (s - 1) := by
  refine rectLog_eq_of_exp_eq (G := fun w ↦ Complex.logRiemannZeta w + Complex.log (w - 1))
    exp_logRiemannZeta_two differentiable_riemannZeta₁.differentiableOn
    (fun w hw ↦ riemannZeta₁_ne_zero_of_riemannZeta_ne_zero (riemannZeta_ne_zero_of_one_lt_re hw))
    ?_ (by norm_num) ?_ s hs1 hs2
  · refine Complex.differentiableOn_logRiemannZeta.add fun w hw ↦ ?_
    have hslit : w - 1 ∈ Complex.slitPlane := Or.inl (by change 1 < w.re at hw; simp; linarith)
    exact ((Complex.differentiableAt_log hslit).comp w
      (differentiableAt_id.sub (differentiableAt_const 1))).differentiableWithinAt
  · intro w hw
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    rw [Complex.exp_add, Complex.exp_logRiemannZeta hw, Complex.exp_log hw1',
      riemannZeta_eq_inv_sub_mul hw1]
    field_simp [hw1']

private lemma logZetaOne_one {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hgood : IsGoodRect riemannZeta₁ (1 - 2 * ρ₀) 3) :
    logZetaOne 1 = 0 := by
  have h1_ball : (1 : ℂ) ∈ Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  have hopen_ball : IsOpen (Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3) :=
    isOpen_Ioo.reProdIm isOpen_Ioo
  have hspec := logZetaOne_spec hgood
  have hcont_c : ContinuousAt logZetaOne ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]
    exact hspec.1.continuousOn.continuousAt (hopen_ball.mem_nhds h1_ball)
  have hcont : ContinuousAt (fun σ : ℝ ↦ (logZetaOne (σ : ℂ)).im) (1 : ℝ) :=
    Complex.continuous_im.continuousAt.comp
      (hcont_c.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))))
  have ht1 : Tendsto (fun σ : ℝ ↦ (logZetaOne (σ : ℂ)).im)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (logZetaOne 1).im) := by
    simpa only [Complex.ofReal_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto (fun σ : ℝ ↦ (logZetaOne (σ : ℂ)).im)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 5 / 2)] with σ hσ
    rw [logZetaOne_eq (by simpa using hσ.1) (by simpa using hσ.2), Complex.add_im,
      im_logRiemannZeta_ofReal hσ.1,
      show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by linarith [hσ.1]), Complex.ofReal_im, add_zero]
  have him0 : (logZetaOne 1).im = 0 := tendsto_nhds_unique ht1 ht0
  have hexp1 : Complex.exp (logZetaOne 1) = 1 := by
    rw [hspec.2.1 1 h1_ball, riemannZeta₁_one]
  have hre0 : (logZetaOne 1).re = 0 := by
    have hnorm : Real.exp (logZetaOne 1).re = 1 := by
      rw [← Complex.norm_exp, hexp1, norm_one]
    exact Real.exp_injective (hnorm.trans Real.exp_zero.symm)
  exact Complex.ext hre0 him0

private lemma log_inv_rT_le {ρ₀ c₀ T : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hT : 2 ≤ T) :
    let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
    let C_inv := Real.log (1 / min (ρ₀ / 2) c₀ + 2)
    Real.log (1 / r_T) ≤ C_inv + Real.log (T + 5) ∧
    Real.log (1 / r_T + 2) ≤ C_inv + Real.log (T + 5) := by
  intro r_T C_inv
  let a_min : ℝ := min (ρ₀ / 2) c₀
  have ha_min_pos : 0 < a_min := lt_min (by positivity) hc₀
  have hlogT : 1 < Real.log (T + 5) := one_lt_log_add_five hT
  have hrT_pos : 0 < r_T := lt_min (by positivity) (div_pos hc₀ (by linarith))
  have ha_le : a_min / Real.log (T + 5) ≤ r_T := by
    refine le_min ?_ ?_
    · exact (div_le_self ha_min_pos.le hlogT.le).trans (min_le_left _ _)
    · exact div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
  have hinv_le : 1 / r_T ≤ (1 / a_min) * (T + 5) := by
    have hlog_le_id : Real.log (T + 5) ≤ T + 5 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    calc 1 / r_T ≤ 1 / (a_min / Real.log (T + 5)) :=
          one_div_le_one_div_of_le (div_pos ha_min_pos (by linarith)) ha_le
      _ = (1 / a_min) * Real.log (T + 5) := by field_simp
      _ ≤ (1 / a_min) * (T + 5) := mul_le_mul_of_nonneg_left hlog_le_id (by positivity)
  have hadd_le : 1 / r_T + 2 ≤ (1 / a_min + 2) * (T + 5) := by nlinarith
  have h2 : Real.log (1 / r_T + 2) ≤ C_inv + Real.log (T + 5) := by
    calc Real.log (1 / r_T + 2)
        ≤ Real.log ((1 / a_min + 2) * (T + 5)) := Real.log_le_log (by positivity) hadd_le
      _ = C_inv + Real.log (T + 5) := Real.log_mul (by positivity) (by linarith)
  have h1 : Real.log (1 / r_T) ≤ Real.log (1 / r_T + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  exact ⟨h1.trans h2, h2⟩

private lemma ball_subset_zeroFreeRect {T r_T : ℝ} (hrT_pos : 0 < r_T) (hrT_le : r_T ≤ 1 / 32)
    {s : ℂ} (hs_im : |s.im| ≤ T) :
    Metric.ball (((1 + r_T : ℝ) : ℂ) + (s.im : ℂ) * I) (3 * r_T) ⊆
      Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2) := by
  intro w hw
  let w₀ : ℂ := ((1 + r_T : ℝ) : ℂ) + (s.im : ℂ) * I
  have hw₀_re : w₀.re = 1 + r_T := by simp [w₀]
  have hw₀_im : w₀.im = s.im := by simp [w₀]
  have hd : ‖w - w₀‖ < 3 * r_T := by simpa [w₀, Metric.mem_ball, dist_eq_norm] using hw
  have hre := abs_lt.mp ((Complex.abs_re_le_norm (w - w₀)).trans_lt hd)
  have him := abs_lt.mp ((Complex.abs_im_le_norm (w - w₀)).trans_lt hd)
  rw [Complex.sub_re, hw₀_re] at hre
  rw [Complex.sub_im, hw₀_im] at him
  have him' := abs_le.mp hs_im
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma norm_logDirichletL_le {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1)
    {T r_T C_inv : ℝ} (hT : 2 ≤ T) (hrT_pos : 0 < r_T) (hrT_le : r_T ≤ 1 / 32)
    (hC_inv_nn : 0 ≤ C_inv) (hinv : Real.log (1 / r_T + 2) ≤ C_inv + Real.log (T + 5))
    (hrect : IsGoodRect χ.LFunction (1 - 4 * r_T) (T + 2))
    {s : ℂ} (hs : s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T) :
    ‖logDirichletL χ s‖ ≤ (4 * Real.log (2 * (Q : ℝ)) + 5 * C_inv) + 9 * Real.log (T + 5) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  have hlog2Q_nn : 0 ≤ Real.log (2 * (Q : ℝ)) := Real.log_nonneg (by linarith)
  have hlogT : 1 < Real.log (T + 5) := one_lt_log_add_five hT
  have hs_lo : 1 - r_T ≤ s.re := hs.1.1
  have hs_hi : s.re ≤ 2 := hs.1.2
  have hs_im : |s.im| ≤ T := abs_le.mpr ⟨hs.2.1, hs.2.2⟩
  have hspec := logDirichletL_spec χ hrect
  by_cases hright : 1 + 2 * r_T ≤ s.re
  · rw [logDirichletL_eq χ hχ (by linarith) (by linarith)]
    have h1 := norm_LSeries_eulerLogCoeff_le_log χ (by linarith : 1 < s.re)
    have hs1_pos : 0 < s.re - 1 := by linarith
    have h2 : (s.re - 1)⁻¹ + 2 ≤ 1 / r_T + 2 := by
      rw [one_div]; gcongr; linarith
    have h3 : Real.log ((s.re - 1)⁻¹ + 2) ≤ C_inv + Real.log (T + 5) :=
      (Real.log_le_log (by positivity) h2).trans hinv
    linarith
  · push Not at hright
    let w₀ : ℂ := ((1 + r_T : ℝ) : ℂ) + (s.im : ℂ) * I
    have hw₀_re : w₀.re = 1 + r_T := by simp [w₀]
    have hball_rect := ball_subset_zeroFreeRect hrT_pos hrT_le hs_im
    have hs_dist : ‖s - w₀‖ ≤ 2 * r_T := by
      have heq : s - w₀ = ((s.re - (1 + r_T) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [w₀]
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let M_L : ℝ := Real.log (2 * (Q : ℝ)) + Real.log (T + 5)
    have hM_L_pos : 0 < M_L := by linarith
    have hre_bd : ∀ w ∈ Metric.ball w₀ (3 * r_T), (logDirichletL χ w).re ≤ M_L := by
      intro w hw
      have hwR := hball_rect hw
      have hw_re_gt : (1 / 2 : ℝ) < w.re := by linarith [hwR.1.1]
      have hw_norm : ‖w‖ ≤ T + 5 := by
        calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
          _ ≤ 5 / 2 + (T + 2) := by
              rw [abs_of_pos (by linarith)]
              exact add_le_add hwR.1.2.le (abs_le.mpr ⟨hwR.2.1.le, hwR.2.2.le⟩)
          _ ≤ T + 5 := by linarith
      have hL_le : ‖χ.LFunction w‖ ≤ 2 * (Q : ℝ) * (T + 5) := by
        have h1 := χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < w.re)
        refine h1.trans ?_
        rw [div_le_iff₀ (by linarith : 0 < w.re)]
        have h2 : (Q : ℝ) * ‖w‖ ≤ (Q : ℝ) * (T + 5) :=
          mul_le_mul_of_nonneg_left hw_norm hQ_pos.le
        have hQT_nn : 0 ≤ (Q : ℝ) * (T + 5) := by positivity
        have h3 : (Q : ℝ) * (T + 5) ≤ 2 * (Q : ℝ) * (T + 5) * w.re := by
          calc (Q : ℝ) * (T + 5) = (Q : ℝ) * (T + 5) * 1 := (mul_one _).symm
            _ ≤ (Q : ℝ) * (T + 5) * (2 * w.re) := mul_le_mul_of_nonneg_left (by linarith) hQT_nn
            _ = 2 * (Q : ℝ) * (T + 5) * w.re := by ring
        exact h2.trans h3
      have hexp_w : Real.exp (logDirichletL χ w).re = ‖χ.LFunction w‖ := by
        rw [← Complex.norm_exp, hspec.2.1 w hwR]
      have hL_pos : 0 < ‖χ.LFunction w‖ := norm_pos_iff.mpr (hrect.2.2.2 w hwR)
      rw [← Real.log_exp (logDirichletL χ w).re, hexp_w]
      calc Real.log ‖χ.LFunction w‖
          ≤ Real.log (2 * (Q : ℝ) * (T + 5)) := Real.log_le_log hL_pos hL_le
        _ = M_L := Real.log_mul (by positivity) (by linarith)
    have hbc := norm_le_of_borelCaratheodory_ball hrT_pos hM_L_pos
      (hspec.1.mono hball_rect) hre_bd hs_dist
    have hw₀_bd : ‖logDirichletL χ w₀‖ ≤ C_inv + Real.log (T + 5) := by
      rw [logDirichletL_eq χ hχ (by linarith) (by linarith)]
      have h1 := norm_LSeries_eulerLogCoeff_le_log χ (by linarith : 1 < w₀.re)
      rw [hw₀_re, add_sub_cancel_left, ← one_div] at h1
      exact h1.trans hinv
    dsimp only [M_L] at hbc; linarith

private lemma norm_logZetaOne_le {T r_T C_inv : ℝ} (hT : 2 ≤ T) (hrT_pos : 0 < r_T)
    (hrT_le : r_T ≤ 1 / 32) (hC_inv_nn : 0 ≤ C_inv)
    (hinv₁ : Real.log (1 / r_T) ≤ C_inv + Real.log (T + 5))
    (hinv₂ : Real.log (1 / r_T + 2) ≤ C_inv + Real.log (T + 5))
    (hrect : IsGoodRect riemannZeta₁ (1 - 4 * r_T) (T + 2))
    {s : ℂ} (hs : s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T) :
    ‖logZetaOne s‖ ≤ (4 * Real.log 3 + 10 * C_inv + 5 * Real.pi) + 28 * Real.log (T + 5) := by
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hlogT : 1 < Real.log (T + 5) := one_lt_log_add_five hT
  have hs_lo : 1 - r_T ≤ s.re := hs.1.1
  have hs_hi : s.re ≤ 2 := hs.1.2
  have hs_im : |s.im| ≤ T := abs_le.mpr ⟨hs.2.1, hs.2.2⟩
  have hspec := logZetaOne_spec hrect
  by_cases hright : 1 + 2 * r_T ≤ s.re
  · rw [logZetaOne_eq (by linarith) (by linarith)]
    have h1 := norm_logRiemannZeta_le (by linarith : 1 < s.re)
    have hs1_pos : 0 < s.re - 1 := by linarith
    have h1' : Real.log ((s.re - 1)⁻¹ + 2) ≤ C_inv + Real.log (T + 5) := by
      refine (Real.log_le_log (by positivity) ?_).trans hinv₂
      rw [one_div]; gcongr; linarith
    have h2 := norm_log_sub_one_le hrT_pos (by linarith) hT (by linarith) hs_hi hs_im
    have htri := norm_add_le (Complex.logRiemannZeta s) (Complex.log (s - 1))
    linarith
  · push Not at hright
    let w₀ : ℂ := ((1 + r_T : ℝ) : ℂ) + (s.im : ℂ) * I
    have hw₀_re : w₀.re = 1 + r_T := by simp [w₀]
    have hw₀_im : w₀.im = s.im := by simp [w₀]
    have hball_rect := ball_subset_zeroFreeRect hrT_pos hrT_le hs_im
    have hs_dist : ‖s - w₀‖ ≤ 2 * r_T := by
      have heq : s - w₀ = ((s.re - (1 + r_T) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [w₀]
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let M_ζ : ℝ := Real.log 3 + 2 * Real.log (T + 5)
    have hM_ζ_pos : 0 < M_ζ := by linarith
    have hre_bd : ∀ w ∈ Metric.ball w₀ (3 * r_T), (logZetaOne w).re ≤ M_ζ := by
      intro w hw
      have hwR := hball_rect hw
      have hw_re_gt : (1 / 2 : ℝ) < w.re := by linarith [hwR.1.1]
      have hw_norm : ‖w‖ ≤ T + 5 := by
        calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
          _ ≤ 5 / 2 + (T + 2) := by
              rw [abs_of_pos (by linarith)]
              exact add_le_add hwR.1.2.le (abs_le.mpr ⟨hwR.2.1.le, hwR.2.2.le⟩)
          _ ≤ T + 5 := by linarith
      have hw1_norm : ‖w - 1‖ ≤ T + 4 := by
        calc ‖w - 1‖ ≤ |w.re - 1| + |w.im| := by
              simpa using Complex.norm_le_abs_re_add_abs_im (w - 1)
          _ ≤ 2 + (T + 2) := add_le_add
              (abs_le.mpr ⟨by linarith [hwR.1.1], by linarith [hwR.1.2]⟩)
              (abs_le.mpr ⟨hwR.2.1.le, hwR.2.2.le⟩)
          _ = T + 4 := by ring
      have hζ_le : ‖riemannZeta₁ w‖ ≤ 3 * (T + 5) ^ 2 := by
        have h1 := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₁_le
          (by linarith : 0 < w.re)
        have hdiv : ‖w‖ / w.re ≤ 2 * (T + 5) := by
          rw [div_le_iff₀ (by linarith : 0 < w.re)]; nlinarith
        have hprod : ‖w - 1‖ * (1 + ‖w‖ / w.re) ≤ (T + 4) * (1 + 2 * (T + 5)) :=
          mul_le_mul hw1_norm (by linarith) (by positivity) (by linarith)
        have hpoly : 1 + (T + 4) * (1 + 2 * (T + 5)) ≤ 3 * (T + 5) ^ 2 := by nlinarith
        linarith
      have hexp_w : Real.exp (logZetaOne w).re = ‖riemannZeta₁ w‖ := by
        rw [← Complex.norm_exp, hspec.2.1 w hwR]
      have hζ_pos : 0 < ‖riemannZeta₁ w‖ := norm_pos_iff.mpr (hrect.2.2.2 w hwR)
      rw [← Real.log_exp (logZetaOne w).re, hexp_w]
      calc Real.log ‖riemannZeta₁ w‖
          ≤ Real.log (3 * (T + 5) ^ 2) := Real.log_le_log hζ_pos hζ_le
        _ = Real.log 3 + Real.log ((T + 5) ^ 2) := Real.log_mul (by norm_num) (by positivity)
        _ = M_ζ := by rw [Real.log_pow]; dsimp only [M_ζ]; push_cast; ring
    have hbc := norm_le_of_borelCaratheodory_ball hrT_pos hM_ζ_pos
      (hspec.1.mono hball_rect) hre_bd hs_dist
    have hw₀_bd : ‖logZetaOne w₀‖ ≤ 2 * C_inv + 3 * Real.log (T + 5) + Real.pi := by
      rw [logZetaOne_eq (by linarith) (by linarith)]
      have h1 := norm_logRiemannZeta_le (by linarith : 1 < w₀.re)
      rw [hw₀_re, add_sub_cancel_left, ← one_div] at h1
      have h2 := norm_log_sub_one_le hrT_pos (by linarith) hT (by linarith) (by linarith)
        (by simpa [hw₀_im] using hs_im)
      have htri := norm_add_le (Complex.logRiemannZeta w₀) (Complex.log (w₀ - 1))
      linarith
    dsimp only [M_ζ] at hbc; linarith

private noncomputable def residuePrimeGlobalGExp (Q : ℕ) [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ) (s : ℂ) : ℂ :=
  (Q.totient : ℂ)⁻¹ * (residuePrimeCorrectionLog Q B s +
    (B.card : ℂ) * ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s)) +
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
      residueCharSum Q B χ * logDirichletL χ s)

private noncomputable def residuePrimeGlobalU (Q : ℕ) [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ) (s : ℂ) : ℂ :=
  residuePrimeGlobalGExp Q B s + (((B.card : ℝ) / (Q.totient : ℝ) : ℝ) : ℂ) * logZetaOne s

private noncomputable def residuePrimeGlobalH (Q : ℕ) [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ) (s : ℂ) : ℂ :=
  Complex.exp (residuePrimeGlobalU Q B s)

private lemma differentiableOn_residuePrimeGlobalGExp_rect {Q : ℕ} [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ) {a h : ℝ}
    (ha : (1 / 2 : ℝ) < a)
    (hL_rect : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), IsGoodRect χ.LFunction a h) :
    DifferentiableOn ℂ (residuePrimeGlobalGExp Q B) (Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h) := by
  let R : Set ℂ := Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h
  have hR_half : R ⊆ {s : ℂ | 1 / 2 < s.re} := fun s hs ↦ ha.trans hs.1.1
  have h1 : DifferentiableOn ℂ (residuePrimeCorrectionLog Q B) R :=
    (differentiableOn_residuePrimeCorrectionLog B).mono hR_half
  have h2 : DifferentiableOn ℂ
      (fun s ↦ (B.card : ℂ) * ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s))) R :=
    DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun p hp ↦
      (differentiableOn_log_one_sub_prime_cpow (Nat.mem_primeFactors.mp hp).1).mono hR_half) _
  have h3 : DifferentiableOn ℂ
      (fun s ↦ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
        residueCharSum Q B χ * logDirichletL χ s) R :=
    DifferentiableOn.fun_sum fun χ hχ ↦
      ((logDirichletL_spec χ (hL_rect χ hχ)).1).const_mul _
  exact ((h1.add h2).add h3).const_mul _

private lemma differentiableOn_residuePrimeGlobalH_rect {Q : ℕ} [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ) {a h : ℝ}
    (ha : (1 / 2 : ℝ) < a) (hζ_rect : IsGoodRect riemannZeta₁ a h)
    (hL_rect : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), IsGoodRect χ.LFunction a h) :
    DifferentiableOn ℂ (residuePrimeGlobalH Q B) (Set.Ioo a (5 / 2) ×ℂ Set.Ioo (-h) h) :=
  ((differentiableOn_residuePrimeGlobalGExp_rect B ha hL_rect).add
    ((logZetaOne_spec hζ_rect).1.const_mul _)).cexp

private lemma residuePrimeLSeries_eq_globalH {Q : ℕ} [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ)
    {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 5 / 2) :
    LSeries (fun n ↦ (residuePrimeIndicatorReal Q B n : ℂ)) s =
      residuePrimeGlobalH Q B s * (s - 1) ^ (-(((B.card : ℝ) / (Q.totient : ℝ) : ℝ) : ℂ)) := by
  let β : ℝ := (B.card : ℝ) / (Q.totient : ℝ)
  have hfun : (fun n ↦ (residuePrimeIndicatorReal Q B n : ℂ)) =
      (residuePrimeIndicator Q B : ℕ → ℂ) := funext (ofReal_residuePrimeIndicatorReal Q B)
  rw [hfun, ← residuePrimeLSeries_def]
  have hG_eq : Complex.exp (residuePrimeGlobalGExp Q B s) = residuePrimeCofactor Q B s := by
    rw [residuePrimeCofactor_eq_exp_of_one_lt_re B hs1]
    dsimp only [residuePrimeGlobalGExp]
    congr 3
    exact Finset.sum_congr rfl fun χ hχ ↦ by
      rw [logDirichletL_eq χ (Finset.mem_erase.mp hχ).1 hs1 hs2]
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs1
  calc residuePrimeLSeries Q B s
      = residuePrimeLSeries Q B s * Complex.riemannZetaPow (-(β : ℂ)) s *
          Complex.riemannZetaPow (β : ℂ) s := by
        rw [mul_assoc, ← Complex.riemannZetaPow_add, neg_add_cancel,
          Complex.riemannZetaPow_zero_left, mul_one]
    _ = residuePrimeCofactor Q B s * Complex.exp ((β : ℂ) * Complex.logRiemannZeta s) := by
        rw [← Complex.riemannZetaPow_def, ← residuePrimeCofactor_def]
    _ = Complex.exp (residuePrimeGlobalGExp Q B s) *
          Complex.exp ((β : ℂ) * Complex.logRiemannZeta s) := by rw [hG_eq]
    _ = Complex.exp (residuePrimeGlobalGExp Q B s) *
          Complex.exp ((β : ℂ) * (Complex.logRiemannZeta s + Complex.log (s - 1))) *
          Complex.exp (-(β : ℂ) * Complex.log (s - 1)) := by
        rw [mul_assoc (Complex.exp (residuePrimeGlobalGExp Q B s)),
          ← Complex.exp_add ((β : ℂ) * (Complex.logRiemannZeta s + Complex.log (s - 1)))]
        congr 2; ring
    _ = residuePrimeGlobalH Q B s * (s - 1) ^ (-(β : ℂ)) := by
        dsimp only [residuePrimeGlobalH, residuePrimeGlobalU]
        rw [← logZetaOne_eq hs1 hs2, ← Complex.exp_add, Complex.cpow_def_of_ne_zero hs1_ne,
          mul_comm (Complex.log (s - 1))]

private lemma exp_residuePrimeGlobalGExp_one {Q : ℕ} [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 16)
    (hgood_L : ∀ χ : DirichletCharacter ℂ Q, χ ≠ 1 → IsGoodRect χ.LFunction (1 - 2 * ρ₀) 3) :
    Complex.exp (residuePrimeGlobalGExp Q B 1) = (residuePrimeCofactorOne Q B : ℂ) := by
  let R0 : Set ℂ := Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3
  have h1_ball : (1 : ℂ) ∈ R0 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  have hopen_ball : IsOpen R0 := isOpen_Ioo.reProdIm isOpen_Ioo
  have hG_diff : DifferentiableOn ℂ (fun s ↦ Complex.exp (residuePrimeGlobalGExp Q B s)) R0 :=
    (differentiableOn_residuePrimeGlobalGExp_rect B (by linarith)
      fun χ hχ ↦ hgood_L χ (Finset.mem_erase.mp hχ).1).cexp
  have hcont_c : ContinuousAt (fun s ↦ Complex.exp (residuePrimeGlobalGExp Q B s))
      ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]
    exact hG_diff.continuousOn.continuousAt (hopen_ball.mem_nhds h1_ball)
  have hcont : ContinuousAt (fun σ : ℝ ↦ Complex.exp (residuePrimeGlobalGExp Q B (σ : ℂ)))
      (1 : ℝ) :=
    hcont_c.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
  have ht1 : Tendsto (fun σ : ℝ ↦ Complex.exp (residuePrimeGlobalGExp Q B (σ : ℂ)))
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (Complex.exp (residuePrimeGlobalGExp Q B 1))) := by
    simpa only [Complex.ofReal_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun σ : ℝ ↦ Complex.exp (residuePrimeGlobalGExp Q B (σ : ℂ)))
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (residuePrimeCofactorOne Q B : ℂ)) := by
    refine (tendsto_residuePrimeCofactor_one B).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 5 / 2)] with σ hσ
    rw [residuePrimeCofactor_eq_exp_of_one_lt_re B (by simpa using hσ.1)]
    dsimp only [residuePrimeGlobalGExp]
    congr 3
    exact Finset.sum_congr rfl fun χ hχ ↦ by
      rw [logDirichletL_eq χ (Finset.mem_erase.mp hχ).1 (by simpa using hσ.1)
        (by simpa using hσ.2)]
  exact tendsto_nhds_unique ht1 ht2

private lemma norm_residuePrimeGlobalH_le {Q : ℕ} [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ)
    {M_corr C_inv T r_T : ℝ} (hT : 2 ≤ T) (hrT_pos : 0 < r_T) (hrT_le : r_T ≤ 1 / 32)
    (hC_inv_nn : 0 ≤ C_inv)
    (hM_corr : ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → ‖residuePrimeCorrectionLog Q B s‖ ≤ M_corr)
    (hinv₁ : Real.log (1 / r_T) ≤ C_inv + Real.log (T + 5))
    (hinv₂ : Real.log (1 / r_T + 2) ≤ C_inv + Real.log (T + 5))
    (hrect_ζ : IsGoodRect riemannZeta₁ (1 - 4 * r_T) (T + 2))
    (hrect_L : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
      IsGoodRect χ.LFunction (1 - 4 * r_T) (T + 2))
    {s : ℂ} (hs : s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T) :
    let E := Finset.univ.erase (1 : DirichletCharacter ℂ Q)
    let β : ℝ := (B.card : ℝ) / (Q.totient : ℝ)
    let C_L : ℝ := 4 * Real.log (2 * (Q : ℝ)) + 5 * C_inv
    let C_ζ : ℝ := 4 * Real.log 3 + 10 * C_inv + 5 * Real.pi
    let M_p : ℝ := |Real.log (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))| + Real.log 2 + Real.pi
    let A_U : ℝ := (Q.totient : ℝ)⁻¹ * (M_corr + (B.card : ℝ) * (Q.primeFactors.card : ℝ) * M_p +
      (E.card : ℝ) * (B.card : ℝ) * C_L) + β * C_ζ
    let K_U : ℝ := (Q.totient : ℝ)⁻¹ * ((E.card : ℝ) * (B.card : ℝ) * 9) + β * 28
    ‖residuePrimeGlobalH Q B s‖ ≤ Real.exp A_U * (T + 5) ^ ⌈K_U⌉₊ := by
  intro E β C_L C_ζ M_p A_U K_U
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  have hC_L_nn : 0 ≤ C_L := by
    have : 0 ≤ Real.log (2 * (Q : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hlogT : 1 < Real.log (T + 5) := one_lt_log_add_five hT
  have hφ_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos Q))
  have hβ_nn : 0 ≤ β := by positivity
  have hs_34 : (3 / 4 : ℝ) ≤ s.re := by linarith [hs.1.1]
  have hlog_χ_bd : ∀ χ ∈ E, ‖logDirichletL χ s‖ ≤ C_L + 9 * Real.log (T + 5) := fun χ hχ ↦
    norm_logDirichletL_le χ (Finset.mem_erase.mp hχ).1 hT hrT_pos hrT_le hC_inv_nn hinv₂
      (hrect_L χ hχ) hs
  have hlog_ζ_bd : ‖logZetaOne s‖ ≤ C_ζ + 28 * Real.log (T + 5) :=
    norm_logZetaOne_le hT hrT_pos hrT_le hC_inv_nn hinv₁ hinv₂ hrect_ζ hs
  have hprimes_bd : ‖∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s))‖ ≤
      (Q.primeFactors.card : ℝ) * M_p := by
    calc ‖∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s))‖
        ≤ ∑ p ∈ Q.primeFactors, ‖Complex.log (1 - (p : ℂ) ^ (-s))‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ Q.primeFactors, M_p :=
          Finset.sum_le_sum fun p hp ↦
            norm_log_one_sub_prime_cpow_le (Nat.mem_primeFactors.mp hp).1 hs_34
      _ = (Q.primeFactors.card : ℝ) * M_p := by simp [nsmul_eq_mul]
  have hchars_bd : ‖∑ χ ∈ E, residueCharSum Q B χ * logDirichletL χ s‖ ≤
      (E.card : ℝ) * (B.card : ℝ) * (C_L + 9 * Real.log (T + 5)) := by
    calc ‖∑ χ ∈ E, residueCharSum Q B χ * logDirichletL χ s‖
        ≤ ∑ χ ∈ E, ‖residueCharSum Q B χ * logDirichletL χ s‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ E, (B.card : ℝ) * (C_L + 9 * Real.log (T + 5)) := by
          refine Finset.sum_le_sum fun χ hχ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (norm_residueCharSum_le Q B χ) (hlog_χ_bd χ hχ)
            (norm_nonneg _) (by positivity)
      _ = (E.card : ℝ) * (B.card : ℝ) * (C_L + 9 * Real.log (T + 5)) := by
          simp [nsmul_eq_mul, mul_assoc]
  have hG_bd : ‖residuePrimeGlobalGExp Q B s‖ ≤ (Q.totient : ℝ)⁻¹ * (M_corr +
      (B.card : ℝ) * (Q.primeFactors.card : ℝ) * M_p +
      (E.card : ℝ) * (B.card : ℝ) * (C_L + 9 * Real.log (T + 5))) := by
    dsimp only [residuePrimeGlobalGExp]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖residuePrimeCorrectionLog Q B s +
            (B.card : ℂ) * ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s)) +
            ∑ χ ∈ E, residueCharSum Q B χ * logDirichletL χ s‖
        ≤ ‖residuePrimeCorrectionLog Q B s +
            (B.card : ℂ) * ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s))‖ +
          ‖∑ χ ∈ E, residueCharSum Q B χ * logDirichletL χ s‖ := norm_add_le _ _
      _ ≤ (‖residuePrimeCorrectionLog Q B s‖ +
            ‖(B.card : ℂ) * ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s))‖) +
          ‖∑ χ ∈ E, residueCharSum Q B χ * logDirichletL χ s‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ M_corr + (B.card : ℝ) * ((Q.primeFactors.card : ℝ) * M_p) +
          (E.card : ℝ) * (B.card : ℝ) * (C_L + 9 * Real.log (T + 5)) := by
          rw [norm_mul, Complex.norm_natCast]
          have h1 := hM_corr s hs_34
          have h2 := mul_le_mul_of_nonneg_left hprimes_bd (Nat.cast_nonneg B.card)
          linarith
      _ = M_corr + (B.card : ℝ) * (Q.primeFactors.card : ℝ) * M_p +
          (E.card : ℝ) * (B.card : ℝ) * (C_L + 9 * Real.log (T + 5)) := by ring
  have hU_bd : ‖residuePrimeGlobalU Q B s‖ ≤ A_U + K_U * Real.log (T + 5) := by
    have htri : ‖residuePrimeGlobalU Q B s‖ ≤
        ‖residuePrimeGlobalGExp Q B s‖ + ‖(β : ℂ) * logZetaOne s‖ := norm_add_le _ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ_nn] at htri
    have hζm := mul_le_mul_of_nonneg_left hlog_ζ_bd hβ_nn
    have hlin : (Q.totient : ℝ)⁻¹ * (M_corr +
          (B.card : ℝ) * (Q.primeFactors.card : ℝ) * M_p +
          (E.card : ℝ) * (B.card : ℝ) * (C_L + 9 * Real.log (T + 5))) +
        β * (C_ζ + 28 * Real.log (T + 5)) = A_U + K_U * Real.log (T + 5) := by
      dsimp only [A_U, K_U]; ring
    linarith
  have hK_le : K_U ≤ (⌈K_U⌉₊ : ℝ) := Nat.le_ceil K_U
  calc ‖residuePrimeGlobalH Q B s‖
      = Real.exp (residuePrimeGlobalU Q B s).re := Complex.norm_exp _
    _ ≤ Real.exp ‖residuePrimeGlobalU Q B s‖ :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    _ ≤ Real.exp (A_U + K_U * Real.log (T + 5)) := Real.exp_le_exp.mpr hU_bd
    _ = Real.exp A_U * Real.exp (K_U * Real.log (T + 5)) := Real.exp_add _ _
    _ = Real.exp A_U * (T + 5) ^ K_U := by
        rw [mul_comm K_U, ← Real.rpow_def_of_pos (by linarith : (0 : ℝ) < T + 5)]
    _ ≤ Real.exp A_U * (T + 5) ^ (⌈K_U⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hK_le) (Real.exp_pos A_U).le
    _ = Real.exp A_U * (T + 5) ^ ⌈K_U⌉₊ := by rw [Real.rpow_natCast]

private lemma exists_residuePrime_selbergDelange_cofactor (Q : ℕ) [NeZero Q]
    (B : Finset (ZMod Q)ˣ) :
    ∃ (ρ₀ c₀ C_H : ℝ) (K₀ : ℕ) (H : ℂ → ℂ),
      0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ 0 < c₀ ∧ 0 < C_H ∧
      AnalyticOnNhd ℂ H (Metric.closedBall (1 : ℂ) ρ₀) ∧
      (∀ T : ℝ, 2 ≤ T →
        let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
        DifferentiableOn ℂ H (Set.Ioo (1 - 2 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) ∧
        ∀ s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T, ‖H s‖ ≤ C_H * (T + 5) ^ K₀) ∧
      (∀ s : ℂ, 1 < s.re → s.re < 5 / 2 →
        LSeries (fun n ↦ (residuePrimeIndicatorReal Q B n : ℂ)) s =
          H s * (s - 1) ^ (-(((B.card : ℝ) / (Q.totient : ℝ) : ℝ) : ℂ))) ∧
      (H 1).re = residuePrimeCofactorOne Q B := by
  classical
  obtain ⟨ρ₀, c₀, hρ₀_pos, hρ₀_le16, hc₀_pos, hgood_ball_ζ, hgood_ball_L, hgood_T_ζ, hgood_T_L⟩ :=
    exists_residuePrime_zeroFree_params Q
  obtain ⟨M_corr, _, hM_corr⟩ :=
    exists_norm_residuePrimeCorrectionLog_le B (σ₀ := (3 / 4 : ℝ)) (by norm_num)
  let E : Finset (DirichletCharacter ℂ Q) := Finset.univ.erase (1 : DirichletCharacter ℂ Q)
  let β : ℝ := (B.card : ℝ) / (Q.totient : ℝ)
  let a_min : ℝ := min (ρ₀ / 2) c₀
  have ha_min_pos : 0 < a_min := lt_min (by positivity) hc₀_pos
  let C_inv : ℝ := Real.log (1 / a_min + 2)
  have hC_inv_nn : 0 ≤ C_inv :=
    Real.log_nonneg (by linarith [div_nonneg zero_le_one ha_min_pos.le])
  let C_L : ℝ := 4 * Real.log (2 * (Q : ℝ)) + 5 * C_inv
  let C_ζ : ℝ := 4 * Real.log 3 + 10 * C_inv + 5 * Real.pi
  let M_p : ℝ := |Real.log (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))| + Real.log 2 + Real.pi
  let A_U : ℝ := (Q.totient : ℝ)⁻¹ * (M_corr + (B.card : ℝ) * (Q.primeFactors.card : ℝ) * M_p +
    (E.card : ℝ) * (B.card : ℝ) * C_L) + β * C_ζ
  let K_U : ℝ := (Q.totient : ℝ)⁻¹ * ((E.card : ℝ) * (B.card : ℝ) * 9) + β * 28
  let H : ℂ → ℂ := residuePrimeGlobalH Q B
  have hH_ball_rect : DifferentiableOn ℂ H (Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3) :=
    differentiableOn_residuePrimeGlobalH_rect B (by linarith) hgood_ball_ζ
      fun χ hχ ↦ hgood_ball_L χ (Finset.mem_erase.mp hχ).1
  have hball_sub : Metric.closedBall (1 : ℂ) ρ₀ ⊆
      Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3 := by
    intro s hs
    have hd : ‖s - 1‖ ≤ ρ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have hre := abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hd)
    have him := abs_le.mp ((Complex.abs_im_le_norm (s - 1)).trans hd)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hre him
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hH_ball : AnalyticOnNhd ℂ H (Metric.closedBall (1 : ℂ) ρ₀) :=
    (hH_ball_rect.analyticOnNhd (isOpen_Ioo.reProdIm isOpen_Ioo)).mono hball_sub
  have hH_cont : ∀ T : ℝ, 2 ≤ T →
      let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
      DifferentiableOn ℂ H (Set.Ioo (1 - 2 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) ∧
      ∀ s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T, ‖H s‖ ≤ Real.exp A_U * (T + 5) ^ ⌈K_U⌉₊ := by
    intro T hT r_T
    have hlogT : 1 < Real.log (T + 5) := one_lt_log_add_five hT
    have hrT_pos : 0 < r_T := lt_min (by positivity) (div_pos hc₀_pos (by linarith))
    have hrT_le : r_T ≤ 1 / 32 := (min_le_left _ _).trans (by linarith)
    have hrect_ζ := hgood_T_ζ T hT
    have hrect_L : ∀ χ ∈ E, IsGoodRect χ.LFunction (1 - 4 * r_T) (T + 2) := fun χ hχ ↦
      hgood_T_L χ (Finset.mem_erase.mp hχ).1 T hT
    have hH_big := differentiableOn_residuePrimeGlobalH_rect B (by linarith) hrect_ζ hrect_L
    have hsub : Set.Ioo (1 - 2 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1) ⊆
        Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2) := fun s hs ↦
      ⟨⟨by linarith [hs.1.1], hs.1.2⟩, ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    have hinv_bds := log_inv_rT_le hρ₀_pos hc₀_pos hT
    refine ⟨hH_big.mono hsub, fun s hs ↦ ?_⟩
    exact norm_residuePrimeGlobalH_le B hT hrT_pos hrT_le hC_inv_nn hM_corr hinv_bds.1 hinv_bds.2
      hrect_ζ hrect_L hs
  have hH_one : (H 1).re = residuePrimeCofactorOne Q B := by
    have h1 : H 1 = (residuePrimeCofactorOne Q B : ℂ) := by
      dsimp only [H, residuePrimeGlobalH, residuePrimeGlobalU]
      rw [logZetaOne_one hρ₀_pos hgood_ball_ζ, mul_zero, add_zero,
        exp_residuePrimeGlobalGExp_one B hρ₀_pos hρ₀_le16 hgood_ball_L]
    rw [h1, Complex.ofReal_re]
  exact ⟨ρ₀, c₀, Real.exp A_U, ⌈K_U⌉₊, H, hρ₀_pos, hρ₀_le16.trans (by norm_num), hc₀_pos,
    Real.exp_pos A_U, hH_ball, hH_cont, fun s hs1 hs2 ↦ residuePrimeLSeries_eq_globalH B hs1 hs2,
    hH_one⟩

/-! ### 4. Main Asymptotic Theorems for Primes in Residue Classes -/

/-- **Sharp Selberg--Delange asymptotic for integers with prime factors in residue classes**:
for any modulus `Q ≥ 1` and nonempty subset `B ⊆ (ZMod Q)ˣ` with density
`β = B.card / Q.totient`, the count of integers `1 ≤ n ≤ x` all of whose prime factors reduce
into `B` modulo `Q` satisfies
`#{1 ≤ n ≤ x : n ∈ residuePrimeSet Q B} = G_B(1) / Γ(β) * x * (log x) ^ (β - 1) +
O(x * (log x) ^ (β - 2))` for all `x ≥ 2`. -/
theorem exists_abs_card_residuePrimeSet_sub_le (Q : ℕ) [NeZero Q]
    (B : Finset (ZMod Q)ˣ) (hB : B.Nonempty) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ residuePrimeSet Q B)).card : ℝ) -
          residuePrimeCofactorOne Q B / Real.Gamma ((B.card : ℝ) / (Q.totient : ℝ)) *
            x * Real.log x ^ (((B.card : ℝ) / (Q.totient : ℝ)) - 1)| ≤
        C * x * Real.log x ^ (((B.card : ℝ) / (Q.totient : ℝ)) - 2) := by
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hφ_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos Q))
  have hB_le : (B.card : ℝ) ≤ (Q.totient : ℝ) := by
    have hcard : B.card ≤ Fintype.card (ZMod Q)ˣ := Finset.card_le_univ B
    rw [ZMod.card_units_eq_totient Q] at hcard
    exact_mod_cast hcard
  have hβ₀ : 0 < (B.card : ℝ) / (Q.totient : ℝ) := div_pos hB_pos hφ_pos
  have hβ₁ : (B.card : ℝ) / (Q.totient : ℝ) ≤ 1 := (div_le_one hφ_pos).mpr hB_le
  obtain ⟨ρ₀, c₀, C_H, K₀, H, hρ₀, hρ₀_le, hc₀, hC_H, hH_ball, hH_cont, hL, hH_one⟩ :=
    exists_residuePrime_selbergDelange_cofactor Q B
  obtain ⟨C, hC_pos, hbound⟩ :=
    ArithmeticFunction.exists_abs_sum_Icc_sub_selbergDelange_le
      (residuePrimeIndicatorReal_nonneg Q B) (residuePrimeIndicatorReal_le_one Q B)
      hβ₀ hβ₁ hρ₀ hρ₀_le hc₀ hC_H K₀ hH_ball hH_cont hL
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  simpa only [sum_Icc_residuePrimeIndicatorReal_eq_card, hH_one] using hbound x hx

/-- **$O(x (\log x)^{\beta - 5/4})$ asymptotic for integers with prime factors in residue classes**:
corollary of `DirichletCharacter.exists_abs_card_residuePrimeSet_sub_le` with error exponent
`β - 5 / 4` valid for all `x ≥ 2`. -/
theorem exists_abs_card_residuePrimeSet_sub_le_quarter (Q : ℕ) [NeZero Q]
    (B : Finset (ZMod Q)ˣ) (hB : B.Nonempty) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ residuePrimeSet Q B)).card : ℝ) -
          residuePrimeCofactorOne Q B / Real.Gamma ((B.card : ℝ) / (Q.totient : ℝ)) *
            x * Real.log x ^ (((B.card : ℝ) / (Q.totient : ℝ)) - 1)| ≤
        C * x * Real.log x ^ (((B.card : ℝ) / (Q.totient : ℝ)) - 5 / 4) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_abs_card_residuePrimeSet_sub_le Q B hB
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * Real.log 2 ^ (-(3 / 4 : ℝ)), mul_pos hC_pos (Real.rpow_pos_of_pos hlog2_pos _),
    fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow_le : Real.log x ^ (-(3 / 4 : ℝ)) ≤ Real.log 2 ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hlog2_pos (Real.log_le_log (by norm_num) hx) (by norm_num)
  have hsplit : Real.log x ^ (((B.card : ℝ) / (Q.totient : ℝ)) - 2) =
      Real.log x ^ (-(3 / 4 : ℝ)) * Real.log x ^ (((B.card : ℝ) / (Q.totient : ℝ)) - 5 / 4) := by
    rw [← Real.rpow_add hlogx_pos]; congr 1; ring
  refine (hbound x hx).trans ?_
  rw [hsplit]
  have hmul : C * x * (Real.log x ^ (-(3 / 4 : ℝ)) *
        Real.log x ^ (((B.card : ℝ) / (Q.totient : ℝ)) - 5 / 4)) ≤
      C * x * (Real.log 2 ^ (-(3 / 4 : ℝ)) *
        Real.log x ^ (((B.card : ℝ) / (Q.totient : ℝ)) - 5 / 4)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hlogx_pos.le _))
      (mul_nonneg hC_pos.le (by linarith))
  linarith

/-- **$\varphi(Q)$-th power factorization of the leading cofactor at $B = \{1\}$**:
$G_{\{1\}}(1)^{\varphi(Q)} = A_{\{1\}}(1) \prod_{p \mid Q} (1 - p^{-1})
\prod_{\chi \neq 1} L(1, \chi)$. -/
theorem residuePrimeCofactorOne_singleton_one_pow_totient (Q : ℕ) [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] :
    (residuePrimeCofactorOne Q {(1 : (ZMod Q)ˣ)} : ℂ) ^ Q.totient =
      residuePrimeCorrection Q {(1 : (ZMod Q)ˣ)} 1 *
        (∏ p ∈ Q.primeFactors, (1 - (p : ℂ)⁻¹)) *
        ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), χ.LFunction 1 := by
  have hc : ∀ χ : DirichletCharacter ℂ Q,
      residueCharSum Q {(1 : (ZMod Q)ˣ)} χ = ((1 : ℤ) : ℂ) := fun χ ↦ by
    rw [residueCharSum_def, Finset.sum_singleton]; simp
  simpa only [Finset.card_singleton, pow_one, zpow_one] using
    residuePrimeCofactorOne_pow_totient_eq {(1 : (ZMod Q)ˣ)} (fun _ ↦ (1 : ℤ)) hc

/-- **Singleton specialization $B = \{1\}$**: for any modulus `Q ≥ 1`, the count of integers
`1 ≤ n ≤ x` all of whose prime factors satisfy `p ≡ 1 (mod Q)` satisfies
`#{1 ≤ n ≤ x : n ∈ residuePrimeSet Q {1}} = G_{1}(1) / Γ(φ(Q)⁻¹) * x * (log x) ^ (φ(Q)⁻¹ - 1) +
O(x * (log x) ^ (φ(Q)⁻¹ - 5 / 4))` for all `x ≥ 2`. -/
theorem exists_abs_card_residuePrimeSet_singleton_one_le (Q : ℕ) [NeZero Q] :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ residuePrimeSet Q {(1 : (ZMod Q)ˣ)})).card : ℝ) -
          residuePrimeCofactorOne Q {(1 : (ZMod Q)ˣ)} / Real.Gamma (Q.totient : ℝ)⁻¹ *
            x * Real.log x ^ ((Q.totient : ℝ)⁻¹ - 1)| ≤
        C * x * Real.log x ^ ((Q.totient : ℝ)⁻¹ - 5 / 4) := by
  simpa only [Finset.card_singleton, Nat.cast_one, one_div] using
    exists_abs_card_residuePrimeSet_sub_le_quarter Q {(1 : (ZMod Q)ˣ)}
      (Finset.singleton_nonempty 1)

/-- **Concrete non-vacuity witness (`Q = 4`, `B = {1}`)**: integers all of whose prime factors are
congruent to `1 (mod 4)` have count
`G_{4, {1}}(1) / √π * x * (log x) ^ (-1 / 2) + O(x * (log x) ^ (-3 / 2))` for all `x ≥ 2`. -/
theorem exists_abs_card_residuePrimeSet_four_one_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ residuePrimeSet 4 {(1 : (ZMod 4)ˣ)})).card : ℝ) -
          residuePrimeCofactorOne 4 {(1 : (ZMod 4)ˣ)} / Real.sqrt Real.pi *
            x * Real.log x ^ (-(1 / 2 : ℝ))| ≤
        C * x * Real.log x ^ (-(3 / 2 : ℝ)) := by
  have h := exists_abs_card_residuePrimeSet_sub_le 4 {(1 : (ZMod 4)ˣ)}
    (Finset.singleton_nonempty 1)
  have hφ4 : (Nat.totient 4 : ℝ) = 2 := by norm_num [show Nat.totient 4 = 2 by decide]
  have hβ : (({(1 : (ZMod 4)ˣ)} : Finset (ZMod 4)ˣ).card : ℝ) / (Nat.totient 4 : ℝ) = 1 / 2 := by
    rw [Finset.card_singleton, Nat.cast_one, hφ4]
  have hsub1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  have hsub2 : (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) := by norm_num
  simpa only [hβ, Real.Gamma_one_half_eq, hsub1, hsub2] using h

end DirichletCharacter
