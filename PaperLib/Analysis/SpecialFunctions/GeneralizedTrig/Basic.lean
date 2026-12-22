module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedSine
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Basic Theory of Two-Parameter Generalized Trigonometric Functions

Analytic theory of the two-parameter generalized trigonometric functions $\pi_{p,q}$,
$\arcsin_{p,q}$, $\sin_{p,q}$, and $\cos_{p,q}$ for $p, q > 0$, and the duality involution
`GeneralizedTrig.dualParam` ($r(p, q) = pq / (pq + p - q)$). When $1 < p$, $\pi_{p,q} = \frac{2}{q}
B(1 - 1/p, 1/q) < \infty$ and $\sin_{p,q}$ extends globally by triangle-wave folding to a $C^1$
solution of the half-linear ODE $(\Phi_p(u'))' + \frac{(p-1)q}{p}\Phi_q(u) = 0$; when $p \le 1$,
$\pi_{p,q} = \top$ in $\mathrm{EReal}$ and $\sin_{p,q}$ maps $\mathbb{R}$ onto $(-1, 1)$.

## Main declarations

* `GeneralizedTrig.dualParam`, `GeneralizedTrig.dualParam_dualParam`,
  `GeneralizedTrig.one_div_add_one_div_dualParam`: duality map.
* `GeneralizedTrig.piPQFinite`, `GeneralizedTrig.piPQ`,
  `GeneralizedTrig.coe_lt_piPQ_div_two_iff`: finite and extended half-periods.
* `GeneralizedTrig.arcsinPQ`, `GeneralizedTrig.bijOn_arcsinPQ_Ioo`,
  `GeneralizedTrig.bijOn_arcsinPQ_Icc`: generalized arcsine.
* `GeneralizedTrig.sinPQ`, `GeneralizedTrig.cosPQ`, `GeneralizedTrig.eq_sinPQ_of_halfLinearODE`,
  `GeneralizedTrig.sinPQ_self_eq_sinP`, `GeneralizedTrig.sinPQ_two_two`,
  `GeneralizedTrig.sinPQ_one_two`: generalized sine/cosine, IVP uniqueness, and specializations.

## References

* Hiroki Miyakawa, Shingo Takeuchi, *Applications of a duality between generalized trigonometric
  and hyperbolic functions*, arXiv:2011.06834 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Manifold
open scoped Topology

namespace GeneralizedTrig

/-! ### Private calculus and triangle-wave folding helpers -/

private lemma hasDerivAt_of_continuousAt_deriv {F g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hF : Continuous F) (hderiv : ∀ t, 0 < |t - x₀| → |t - x₀| < δ → HasDerivAt F (g t) t)
    (hg : ContinuousAt g x₀) : HasDerivAt F (g x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ η, lt_min hδ hη_pos, fun t ht hdist ↦ ?_⟩
  rw [mem_compl_singleton_iff] at ht; rw [Real.dist_eq] at hdist ⊢
  have hδ' : |t - x₀| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hη' : |t - x₀| < η := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope F g hlt hF.continuousOn fun y hy ↦
      hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.2.ne)) (by
        rw [abs_of_neg (sub_neg.mpr hy.2)]
        rw [abs_of_neg (sub_neg.mpr hlt)] at hδ'; linarith [hy.1])
    rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub, ← hs]
    exact hη (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      rw [abs_of_neg (sub_neg.mpr hlt)] at hη'; linarith [hc.1])
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope F g hgt hF.continuousOn fun y hy ↦
      hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.1.ne')) (by
        rw [abs_of_pos (sub_pos.mpr hy.1)]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hδ'; linarith [hy.2])
    rw [slope_def_field, ← hs]
    exact hη (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at hη'; linarith [hc.2])

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * signedPower p s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t ↦ (-t) ^ p := by
      filter_upwards [gt_mem_nhds hs] with t ht; rw [abs_of_neg ht]
    have hneg : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-s) ^ (p - 1) * (-1)) s :=
      (((hasDerivAt_id s).neg).rpow_const (p := p) (Or.inl (neg_pos.mpr hs).ne')).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)
    refine (hneg.congr_of_eventuallyEq hev).congr_deriv ?_; rw [signedPower_of_neg p hs]; ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le)
    refine squeeze_zero_norm' ?_ (by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using hc.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < |t| := abs_pos.mpr (mem_compl_singleton_iff.mp ht)
    rw [slope_def_field, sub_zero, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (rpow_nonneg ht0.le _),
      ← mul_div_cancel_right₀ (|t| ^ (p - 1)) ht0.ne', ← rpow_add_one ht0.ne', sub_add_cancel]
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t ↦ t ^ p := by
      filter_upwards [lt_mem_nhds hs] with t ht; rw [abs_of_pos ht]
    refine (hasDerivAt_rpow_const (Or.inl hs.ne')).congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [signedPower_of_nonneg hp hs.le]

private lemma foldPeriod_mem_Icc {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (T / π) * arcsin (sin (π * x / T)) ∈ Icc (-(T / 2)) (T / 2) := by
  have hpos : 0 < T / π := div_pos hT pi_pos
  exact ⟨by nlinarith [neg_pi_div_two_le_arcsin (sin (π * x / T)),
      show (T / π) * (-(π / 2)) = -(T / 2) by field_simp [pi_ne_zero]],
    by nlinarith [arcsin_le_pi_div_two (sin (π * x / T)),
      show (T / π) * (π / 2) = T / 2 by field_simp [pi_ne_zero]]⟩

private lemma foldPeriod_eq_self {T x : ℝ} (hT : 0 < T) (hx : x ∈ Icc (-(T / 2)) (T / 2)) :
    (T / π) * arcsin (sin (π * x / T)) = x := by
  rw [arcsin_sin (by rw [le_div_iff₀ hT]; nlinarith [pi_pos, hx.1])
    (by rw [div_le_iff₀ hT]; nlinarith [pi_pos, hx.2])]
  field_simp [pi_ne_zero, hT.ne']

private lemma abs_sin_lt_one_of_cos_ne_zero {θ : ℝ} (hcos : cos θ ≠ 0) : |sin θ| < 1 := by
  have hsq : |sin θ| ^ 2 < 1 ^ 2 := by
    rw [sq_abs, one_pow]; linarith [sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hcos]
  nlinarith [abs_nonneg (sin θ)]

private lemma foldPeriod_mem_Ioo_of_cos_ne_zero {T x : ℝ} (hT : 0 < T)
    (hcos : cos (π * x / T) ≠ 0) :
    (T / π) * arcsin (sin (π * x / T)) ∈ Ioo (-(T / 2)) (T / 2) := by
  have hpos : 0 < T / π := div_pos hT pi_pos
  have habs := abs_lt.mp (abs_sin_lt_one_of_cos_ne_zero hcos)
  exact ⟨by calc -(T / 2) = (T / π) * (-(π / 2)) := by field_simp [pi_ne_zero]
      _ < _ := mul_lt_mul_of_pos_left (neg_pi_div_two_lt_arcsin.mpr habs.1) hpos,
    by calc _ < (T / π) * (π / 2) := mul_lt_mul_of_pos_left (arcsin_lt_pi_div_two.mpr habs.2) hpos
      _ = T / 2 := by field_simp [pi_ne_zero]⟩

private lemma hasDerivAt_foldPeriod {T x : ℝ} (hT : 0 < T) (hcos : cos (π * x / T) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (T / π) * arcsin (sin (π * t / T)))
      (if 0 ≤ cos (π * x / T) then 1 else -1) x := by
  have habs := abs_lt.mp (abs_sin_lt_one_of_cos_ne_zero hcos)
  have hlin : HasDerivAt (fun t : ℝ ↦ π * t / T) (π / T) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul π).div_const T)
  have harcsin := hasDerivAt_arcsin (x := sin (π * x / T)) (by linarith) (by linarith)
  refine ((harcsin.comp x ((hasDerivAt_sin _).comp x hlin)).const_mul (T / π)).congr_deriv ?_
  rw [show √(1 - sin (π * x / T) ^ 2) = |cos (π * x / T)| by
    rw [show 1 - sin (π * x / T) ^ 2 = cos (π * x / T) ^ 2 by
      linarith [sin_sq_add_cos_sq (π * x / T)], sqrt_sq_eq_abs]]
  split_ifs with hge
  · have hc := lt_of_le_of_ne hge (Ne.symm hcos)
    rw [abs_of_pos hc]; field_simp [pi_ne_zero, hT.ne', hc.ne']
  · have hc : cos (π * x / T) < 0 := not_le.mp hge
    rw [abs_of_neg hc]; field_simp [pi_ne_zero, hT.ne', hc.ne']

private lemma cos_ne_zero_of_abs_sub_lt {T x t : ℝ} (hT : 0 < T)
    (hcos : cos (π * x / T) = 0) (hpos : 0 < |t - x|) (hlt : |t - x| < T / 2) :
    cos (π * t / T) ≠ 0 := by
  intro hcost; rw [cos_eq_zero_iff] at hcos hcost
  obtain ⟨k, hk⟩ := hcos; obtain ⟨m, hm⟩ := hcost
  have hsub : π * (t - x) / T = ((m : ℝ) - k) * π := by
    have : π * t / T - π * x / T = ((m : ℝ) - k) * π := by linarith
    linarith [show π * (t - x) / T = π * t / T - π * x / T by ring]
  have hmk : |((m : ℝ) - k)| * π < π / 2 := by
    rw [← show |π * (t - x) / T| = |((m : ℝ) - k)| * π by rw [hsub, abs_mul, abs_of_pos pi_pos],
      abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hT, div_lt_iff₀ hT]
    nlinarith [pi_pos]
  have hlt_half : |((m - k : ℤ) : ℝ)| < 1 / 2 := by push_cast; nlinarith [pi_pos]
  have hzero : m - k = 0 := by
    by_contra hne
    linarith [show (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)| from by exact_mod_cast Int.one_le_abs hne]
  have htx : t - x = 0 := by
    rw [show (m : ℝ) = k from by exact_mod_cast sub_eq_zero.mp hzero, sub_self, zero_mul] at hsub
    exact (mul_eq_zero.mp (by
      simpa [div_mul_cancel₀ _ hT.ne'] using congrArg (· * T) hsub)).resolve_left pi_ne_zero
  rw [htx, abs_zero] at hpos; exact lt_irrefl 0 hpos

/-! ### Duality parameter `r(p, q)` -/

/-- Duality parameter $r(p, q) = pq / (pq + p - q)$, satisfying $1/p + 1/r = 1 + 1/q$. -/
def dualParam (p q : ℝ) : ℝ := p * q / (p * q + p - q)

/-- Definitional unfolding of `GeneralizedTrig.dualParam`. -/
theorem dualParam_def (p q : ℝ) : dualParam p q = p * q / (p * q + p - q) := by rw [dualParam]

private lemma dualParam_denom_pos {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    0 < p * q + p - q := by
  have := (div_lt_iff₀ (by linarith : 0 < q + 1)).mp hp; linarith

/-- Reciprocal sum identity `1 / p + 1 / dualParam p q = 1 + 1 / q`. -/
theorem one_div_add_one_div_dualParam {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hden : p * q + p - q ≠ 0) : 1 / p + 1 / dualParam p q = 1 + 1 / q := by
  have hmul : (p * q + p - q) * dualParam p q = p * q := by
    rw [dualParam_def]; exact mul_div_cancel₀ _ hden
  have hr : dualParam p q ≠ 0 := by rw [dualParam_def]; exact div_ne_zero (mul_ne_zero hp hq) hden
  rw [show 1 / dualParam p q = (p * q + p - q) / (p * q) by
    rw [div_eq_div_iff hr (mul_ne_zero hp hq), one_mul, hmul]]
  field_simp [hp, hq]; ring

/-- Reciprocal sum identity `1 / p + 1 / dualParam p q = 1 + 1 / q` on `0 < q`, `q/(q+1) < p`. -/
theorem one_div_add_one_div_dualParam_of_gt {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    1 / p + 1 / dualParam p q = 1 + 1 / q :=
  one_div_add_one_div_dualParam (lt_trans (div_pos hq (by linarith)) hp).ne' hq.ne'
    (dualParam_denom_pos hq hp).ne'

/-- Positivity of `dualParam p q` on `0 < q`, `q / (q + 1) < p`. -/
theorem dualParam_pos {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) : 0 < dualParam p q := by
  rw [dualParam_def]
  exact div_pos (mul_pos (lt_trans (div_pos hq (by linarith)) hp) hq) (dualParam_denom_pos hq hp)

/-- For `0 < q`, `q / (q + 1) < dualParam p q ↔ q / (q + 1) < p`. -/
theorem dualParam_gt_div_add_one_iff {p q : ℝ} (hq : 0 < q) :
    q / (q + 1) < dualParam p q ↔ q / (q + 1) < p := by
  have hq1 : 0 < q + 1 := by linarith
  have hdiff : ∀ hden : p * q + p - q ≠ 0,
      dualParam p q - q / (q + 1) = q ^ 2 / ((p * q + p - q) * (q + 1)) := fun hden ↦ by
    rw [dualParam_def, div_sub_div _ _ hden hq1.ne']; congr 1; ring
  constructor
  · intro hr; by_contra hle; push Not at hle
    have hden_le : p * q + p - q ≤ 0 := by have := (le_div_iff₀ hq1).mp hle; linarith
    rcases eq_or_lt_of_le hden_le with hzero | hden_neg
    · rw [dualParam_def, hzero, div_zero] at hr; linarith [div_pos hq hq1]
    · rcases le_or_gt 0 p with hp0 | hp_neg
      · have : dualParam p q ≤ 0 := by
          rw [dualParam_def]
          exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg hp0 hq.le) hden_neg.le
        linarith [div_pos hq hq1]
      · have hneg : dualParam p q - q / (q + 1) < 0 := by
          rw [hdiff hden_neg.ne]
          exact div_neg_of_pos_of_neg
            (sq_pos_of_ne_zero hq.ne') (mul_neg_of_neg_of_pos hden_neg hq1)
        linarith
  · intro hp; have hden := dualParam_denom_pos hq hp
    linarith [show 0 < dualParam p q - q / (q + 1) by
      rw [hdiff hden.ne']; exact div_pos (sq_pos_of_ne_zero hq.ne') (mul_pos hden hq1)]

@[simp, grind =]
theorem dualParam_dualParam {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    dualParam (dualParam p q) q = p := by
  set d : ℝ := p * q + p - q; have hd : d ≠ 0 := (dualParam_denom_pos hq hp).ne'
  rw [dualParam_def, dualParam_def]
  have h1 : p * q / d * q + p * q / d - q = q ^ 2 / d := by field_simp [hd]; dsimp [d]; ring
  rw [h1, div_mul_eq_mul_div,
    show p * q * q / d / (q ^ 2 / d) = p * q ^ 2 / d / (q ^ 2 / d) by ring_nf,
    div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ _ (sq_pos_of_ne_zero hq.ne').ne']

/-- `dualParam p q < 1 ↔ q < p` on `0 < q`, `q / (q + 1) < p`. -/
theorem dualParam_lt_one_iff {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    dualParam p q < 1 ↔ q < p := by
  rw [dualParam_def, div_lt_one (dualParam_denom_pos hq hp)]; constructor <;> intro h <;> linarith

/-- `1 < dualParam p q ↔ p < q` on `0 < q`, `q / (q + 1) < p`. -/
theorem one_lt_dualParam_iff {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) :
    1 < dualParam p q ↔ p < q := by
  rw [dualParam_def, one_lt_div (dualParam_denom_pos hq hp)]; constructor <;> intro h <;> linarith

@[simp, grind =]
theorem dualParam_two_two : dualParam 2 2 = 1 := by norm_num [dualParam_def]

@[simp, grind =]
theorem dualParam_one_two : dualParam 1 2 = 2 := by norm_num [dualParam_def]

/-- Evaluation `dualParam 2 q = 2 * q / (q + 2)`. -/
theorem dualParam_two (q : ℝ) : dualParam 2 q = 2 * q / (q + 2) := by rw [dualParam_def]; ring_nf

/-- Evaluation `dualParam (conjExponent q) q = q / 2` for `q ≠ 1`. -/
theorem dualParam_conjExponent {q : ℝ} (hq : q ≠ 1) : dualParam (conjExponent q) q = q / 2 := by
  rw [dualParam_def, conjExponent]; have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  by_cases hq0 : q = 0; · subst hq0; norm_num
  have hden : q / (q - 1) * q + q / (q - 1) - q = 2 * q / (q - 1) := by field_simp [hq1]; ring
  rw [hden, div_mul_eq_mul_div, div_div_div_cancel_right₀ hq1,
    show q * q / (2 * q) = q / 2 by field_simp [hq0]]

/-- Evaluation `dualParam (q / 2) q = conjExponent q`. -/
theorem dualParam_half (q : ℝ) : dualParam (q / 2) q = conjExponent q := by
  rw [dualParam_def, conjExponent]
  by_cases hq0 : q = 0; · subst hq0; norm_num
  by_cases hq1 : q = 1; · subst hq1; norm_num
  have hden : q / 2 * q + q / 2 - q = q * (q - 1) / 2 := by ring
  rw [hden, div_mul_eq_mul_div, div_div_div_cancel_right₀ two_ne_zero, mul_div_mul_left _ _ hq0]

/-! ### Finite and extended-real generalized constants `piPQFinite` and `piPQ` -/

/-- Finite generalized half-period $\pi_{p,q} = \frac{2}{q} B(1 - 1/p, 1/q)$ ($1 < p$, $0 < q$). -/
def piPQFinite (p q : ℝ) : ℝ := 2 / q * ProbabilityTheory.beta (1 - 1 / p) (1 / q)

/-- Definitional unfolding of `GeneralizedTrig.piPQFinite`. -/
theorem piPQFinite_def (p q : ℝ) :
    piPQFinite p q = 2 / q * ProbabilityTheory.beta (1 - 1 / p) (1 / q) := by rw [piPQFinite]

/-- Positivity of `piPQFinite p q` for `1 < p` and `0 < q`. -/
theorem piPQFinite_pos {p q : ℝ} (hp : 1 < p) (hq : 0 < q) : 0 < piPQFinite p q := by
  rw [piPQFinite_def]
  exact mul_pos (div_pos two_pos hq)
    (ProbabilityTheory.beta_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp))
      (one_div_pos.mpr hq))

@[simp, grind =]
theorem piPQFinite_two_two : piPQFinite 2 2 = π := by
  rw [piPQFinite_def, div_self two_ne_zero, one_mul, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num,
    ProbabilityTheory.beta, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Gamma_one, div_one,
    Gamma_one_half_eq]
  exact mul_self_sqrt pi_pos.le

/-- Diagonal specialization `piPQFinite p p = piP p`. -/
theorem piPQFinite_self_eq_piP (p : ℝ) : piPQFinite p p = piP p := by
  rw [piPQFinite_def, piP_def, ProbabilityTheory.beta_comm, ProbabilityTheory.beta, one_div,
    add_sub_cancel, Gamma_one, div_one, Gamma_mul_Gamma_one_sub,
    show π * p⁻¹ = π / p from (div_eq_mul_inv π p).symm]
  ring

/-- Half-period integral identity $\pi_{p,q}/2 = \int_0^1 (1 - s^q)^{-1/p}\,ds$. -/
theorem piPQFinite_div_two_eq_integral {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    piPQFinite p q / 2 = ∫ s in (0 : ℝ)..1, (1 - s ^ q) ^ (-(1 / p)) := by
  have hbeta := TauCeti.integral_one_sub_rpow_rpow hq
    (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp))
  rw [show (1 - 1 / p) - 1 = -(1 / p) by ring] at hbeta
  rw [hbeta, one_div, ProbabilityTheory.beta_comm, piPQFinite_def, one_div, one_div]; ring

/-- Full-period integral identity $\pi_{p,q} = \int_{-1}^1 (1 - |s|^q)^{-1/p}\,ds$. -/
theorem piPQFinite_eq_integral {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    piPQFinite p q = ∫ s in (-1 : ℝ)..1, (1 - |s| ^ q) ^ (-(1 / p)) := by
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  have h01 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume 0 1 :=
    ((by convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hq hb using 1; ext s; ring_nf :
      IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ q) ^ (-(1 / p))) volume 0 1)).congr fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs; rw [abs_of_pos hs.1]
  have hm10 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume (-1) 0 := by
    simpa only [zero_sub, abs_neg, sub_zero] using (h01.comp_sub_left 0).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hm10 h01,
    show (∫ s in (-1 : ℝ)..0, (1 - |s| ^ q) ^ (-(1 / p))) =
      ∫ s in (0 : ℝ)..1, (1 - |s| ^ q) ^ (-(1 / p)) by simpa only [neg_zero, abs_neg] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p)))).symm,
    show (∫ s in (0 : ℝ)..1, (1 - |s| ^ q) ^ (-(1 / p))) =
      ∫ s in (0 : ℝ)..1, (1 - s ^ q) ^ (-(1 / p)) from intervalIntegral.integral_congr
      fun s hs ↦ by rw [uIcc_of_le zero_le_one] at hs; rw [abs_of_nonneg hs.1],
    ← piPQFinite_div_two_eq_integral hp hq]; ring

/-- Extended-real generalized constant $\pi_{p,q} \in \mathrm{EReal}$ (`(piPQFinite p q : EReal)`
for `1 < p`, `⊤` for `p ≤ 1`). -/
def piPQ (p q : ℝ) : EReal := if 1 < p then (piPQFinite p q : EReal) else ⊤

/-- Definitional unfolding of `GeneralizedTrig.piPQ`. -/
theorem piPQ_def (p q : ℝ) :
    piPQ p q = if 1 < p then (piPQFinite p q : EReal) else ⊤ := by rw [piPQ]

@[simp]
theorem piPQ_of_one_lt {p : ℝ} (q : ℝ) (hp : 1 < p) :
    piPQ p q = (piPQFinite p q : EReal) := by simp [piPQ_def, hp]

@[simp]
theorem piPQ_of_le_one {p : ℝ} (q : ℝ) (hp : p ≤ 1) : piPQ p q = ⊤ := by simp [piPQ_def, hp.not_gt]

/-- Positivity of `piPQ p q` for `0 < q`. -/
theorem piPQ_pos {p q : ℝ} (hq : 0 < q) : 0 < piPQ p q := by
  by_cases hp : 1 < p
  · rw [piPQ_of_one_lt q hp, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact piPQFinite_pos hp hq
  · rw [piPQ_of_le_one q (not_lt.mp hp)]; exact EReal.zero_lt_top

/-- Half-period evaluation `piPQ p q / 2 = ((piPQFinite p q / 2 : ℝ) : EReal)` for `1 < p`. -/
theorem piPQ_div_two_of_one_lt {p : ℝ} (q : ℝ) (hp : 1 < p) :
    piPQ p q / 2 = ((piPQFinite p q / 2 : ℝ) : EReal) := by
  rw [piPQ_of_one_lt q hp, EReal.coe_div]; rfl

/-- Infinite half-period `piPQ p q / 2 = ⊤` for `p ≤ 1`. -/
theorem piPQ_div_two_of_le_one {p : ℝ} (q : ℝ) (hp : p ≤ 1) : piPQ p q / 2 = ⊤ := by
  rw [piPQ_of_le_one q hp]; exact EReal.top_div_of_pos_ne_top (by norm_num) (EReal.coe_ne_top 2)

/-- Euclidean specialization `piPQ 2 2 = (π : EReal)`. -/
@[grind =]
theorem piPQ_two_two : piPQ 2 2 = (π : EReal) := by
  rw [piPQ_of_one_lt 2 one_lt_two, piPQFinite_two_two]

/-- Diagonal specialization `piPQ p p = piP p` for `1 < p`. -/
theorem piPQ_self_eq_piP {p : ℝ} (hp : 1 < p) :
    piPQ p p = (piP p : EReal) := by rw [piPQ_of_one_lt p hp, piPQFinite_self_eq_piP p]

/-- Comparison `(x : EReal) < piPQ p q / 2 ↔ (1 < p → x < piPQFinite p q / 2)`. -/
theorem coe_lt_piPQ_div_two_iff {p q x : ℝ} :
    (x : EReal) < piPQ p q / 2 ↔ (1 < p → x < piPQFinite p q / 2) := by
  by_cases hp : 1 < p
  · rw [piPQ_div_two_of_one_lt q hp, EReal.coe_lt_coe_iff]; exact ⟨fun h _ ↦ h, fun h ↦ h hp⟩
  · rw [piPQ_div_two_of_le_one q (not_lt.mp hp)]
    exact ⟨fun _ h ↦ absurd h hp, fun _ ↦ EReal.coe_lt_top x⟩

/-! ### Two-parameter generalized arcsine `arcsinPQ` -/

/-- Two-parameter generalized arcsine $\arcsin_{p,q}(y) = \int_0^y (1 - |s|^q)^{-1/p}\,ds$. -/
def arcsinPQ (p q y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, (1 - |s| ^ q) ^ (-(1 / p))

/-- Definitional unfolding of `GeneralizedTrig.arcsinPQ`. -/
theorem arcsinPQ_def (p q y : ℝ) :
    arcsinPQ p q y = ∫ s in (0 : ℝ)..y, (1 - |s| ^ q) ^ (-(1 / p)) := by rw [arcsinPQ]

@[simp, grind =]
theorem arcsinPQ_zero (p q : ℝ) : arcsinPQ p q 0 = 0 := by simp [arcsinPQ_def]

@[simp, grind =]
theorem arcsinPQ_neg (p q y : ℝ) : arcsinPQ p q (-y) = -arcsinPQ p q y := by
  rw [arcsinPQ_def, arcsinPQ_def]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := y)
    (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p)))
  simp only [neg_zero, abs_neg] at h; rw [intervalIntegral.integral_symm (-y) 0, h]

private lemma continuousOn_one_sub_abs_rpow_Ioo (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) (Ioo (-1) 1) := by
  refine (continuousOn_const.sub (continuous_abs.continuousOn.rpow_const fun _ _ ↦
    Or.inr hq.le)).rpow_const fun s hs ↦ Or.inl (sub_ne_zero.mpr (by
      simpa [one_rpow] using rpow_lt_rpow (abs_nonneg s) (abs_lt.mpr hs) hq : |s| ^ q < 1).ne')

/-- Interval integrability of `(1 - |s|^q)^{-1/p}` on `0..y` for `y ∈ (-1, 1)` and `0 < q`. -/
theorem intervalIntegrable_one_sub_abs_rpow_Ioo (p : ℝ) {q y : ℝ} (hq : 0 < q)
    (hy : y ∈ Ioo (-1 : ℝ) 1) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume 0 y :=
  ((continuousOn_one_sub_abs_rpow_Ioo p hq).mono
    (ordConnected_Ioo.uIcc_subset (by norm_num) hy)).intervalIntegrable

/-- Interval integrability of `(1 - |s|^q)^{-1/p}` on `[-1, 1]` for `1 < p` and `0 < q`. -/
theorem intervalIntegrable_one_sub_abs_rpow_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume (-1) 1 := by
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  have h01 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume 0 1 :=
    ((by convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hq hb using 1; ext s; ring_nf :
      IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ q) ^ (-(1 / p))) volume 0 1)).congr fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs; rw [abs_of_pos hs.1]
  have hm10 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume (-1) 0 := by
    simpa only [zero_sub, abs_neg, sub_zero] using (h01.comp_sub_left 0).symm
  exact hm10.trans h01

/-- Endpoint value `arcsinPQ p q 1 = piPQFinite p q / 2` for `1 < p`, `0 < q`. -/
theorem arcsinPQ_one {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    arcsinPQ p q 1 = piPQFinite p q / 2 := by
  rw [arcsinPQ_def, piPQFinite_div_two_eq_integral hp hq]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs; rw [abs_of_nonneg hs.1]

/-- Endpoint value `arcsinPQ p q (-1) = -(piPQFinite p q / 2)` for `1 < p`, `0 < q`. -/
theorem arcsinPQ_neg_one {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    arcsinPQ p q (-1) = -(piPQFinite p q / 2) := by rw [arcsinPQ_neg, arcsinPQ_one hp hq]

/-- Derivative of `arcsinPQ p q` at `y ∈ (-1, 1)` for `0 < q`. -/
theorem hasDerivAt_arcsinPQ (p : ℝ) {q y : ℝ} (hq : 0 < q) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (arcsinPQ p q) ((1 - |y| ^ q) ^ (-(1 / p))) y := by
  have hcont := continuousOn_one_sub_abs_rpow_Ioo p hq
  simpa only [← arcsinPQ_def] using intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_one_sub_abs_rpow_Ioo p hq hy)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo y hy) (hcont.continuousAt (Ioo_mem_nhds hy.1 hy.2))

/-- Continuity of `arcsinPQ p q` on `(-1, 1)` for `0 < q`. -/
theorem continuousOn_arcsinPQ_Ioo (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ContinuousOn (arcsinPQ p q) (Ioo (-1) 1) :=
  fun _ hy ↦ (hasDerivAt_arcsinPQ p hq hy).continuousAt.continuousWithinAt

/-- Continuity of `arcsinPQ p q` on `[-1, 1]` for `1 < p` and `0 < q`. -/
theorem continuousOn_arcsinPQ_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    ContinuousOn (arcsinPQ p q) (Icc (-1) 1) := by
  have h0 : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; norm_num
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_one_sub_abs_rpow_Icc hp hq) h0
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hcont
  simpa only [← arcsinPQ_def] using hcont

private lemma one_sub_abs_rpow_neg_inv_pos (p : ℝ) {q y : ℝ} (hq : 0 < q)
    (hy : y ∈ Ioo (-1 : ℝ) 1) : 0 < (1 - |y| ^ q) ^ (-(1 / p)) :=
  rpow_pos_of_pos (by
    linarith [show |y| ^ q < 1 by
      simpa [one_rpow] using rpow_lt_rpow (abs_nonneg y) (abs_lt.mpr hy) hq]) _

/-- Strict monotonicity of `arcsinPQ p q` on `(-1, 1)` for `0 < q`. -/
theorem strictMonoOn_arcsinPQ_Ioo (p : ℝ) {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (arcsinPQ p q) (Ioo (-1) 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1) (continuousOn_arcsinPQ_Ioo p hq) fun _ hy ↦ by
    rw [interior_Ioo] at hy; rw [(hasDerivAt_arcsinPQ p hq hy).deriv]
    exact one_sub_abs_rpow_neg_inv_pos p hq hy

/-- Strict monotonicity of `arcsinPQ p q` on `[-1, 1]` for `1 < p` and `0 < q`. -/
theorem strictMonoOn_arcsinPQ_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    StrictMonoOn (arcsinPQ p q) (Icc (-1) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (continuousOn_arcsinPQ_Icc hp hq) fun _ hy ↦ by
    rw [interior_Icc] at hy; rw [(hasDerivAt_arcsinPQ p hq hy).deriv]
    exact one_sub_abs_rpow_neg_inv_pos p hq hy

private lemma one_sub_rpow_le_max_mul_one_sub {q s : ℝ} (hq : 0 < q) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 - s ^ q ≤ max q 1 * (1 - s) := by
  rcases le_or_gt 1 q with hq1 | hq1
  · rcases eq_or_lt_of_le hs0 with rfl | hs_pos; · simp [hq.ne']
    rcases eq_or_lt_of_le hs1 with rfl | hs_lt; · simp
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
      (fun t : ℝ ↦ q * t ^ (q - 1)) hs_lt
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le hs_pos ht.1).ne')
      fun t ht ↦ hasDerivAt_rpow_const (Or.inl (lt_trans hs_pos ht.1).ne')
    have hcpow : c ^ (q - 1) ≤ 1 := by
      simpa [one_rpow] using rpow_le_rpow (lt_trans hs_pos hc.1).le hc.2.le (sub_nonneg.mpr hq1)
    have h1s : 0 < 1 - s := sub_pos.mpr hs_lt
    have hq_eq : (1 - s ^ q) / (1 - s) = q * c ^ (q - 1) := by simpa [one_rpow] using hslope.symm
    exact ((div_le_iff₀ h1s).mp (hq_eq.trans_le (mul_le_of_le_one_right hq.le hcpow))).trans
      (mul_le_mul_of_nonneg_right (le_max_left q 1) h1s.le)
  · have hpow : s ≤ s ^ q := by
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos; · rw [zero_rpow hq.ne']
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hs_pos hs1 hq1.le
    exact (by linarith : 1 - s ^ q ≤ 1 * (1 - s)).trans
      (mul_le_mul_of_nonneg_right (le_max_right q 1) (sub_nonneg.mpr hs1))

/-- Divergence of `arcsinPQ p q` to `+∞` as `y → 1⁻` when `0 < p ≤ 1` and `0 < q`. -/
theorem tendsto_arcsinPQ_one_of_le_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    Tendsto (arcsinPQ p q) (𝓝[<] 1) atTop := by
  set M : ℝ := max q 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right q 1)
  have h1y_lim : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[<] 1) (𝓝 0) := by
    simpa using (by fun_prop : ContinuousAt (fun y : ℝ ↦ 1 - y) 1).tendsto.mono_left
      nhdsWithin_le_nhds
  have h1y : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h1y_lim, by filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.mpr hy⟩
  have hlog : Tendsto (fun y : ℝ ↦ M ^ (-(1 / p)) * (-Real.log (1 - y))) (𝓝[<] 1) atTop :=
    Tendsto.const_mul_atTop (rpow_pos_of_pos hM _)
      (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h1y))
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with y hy
  have hcont_inv : ContinuousOn (fun s : ℝ ↦ (1 - s)⁻¹) (uIcc 0 y) :=
    ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ by
      rw [uIcc_of_le hy.1] at hs; exact (sub_pos.mpr (lt_of_le_of_lt hs.2 hy.2)).ne'
  have hprim : ∫ s in (0 : ℝ)..y, (1 - s)⁻¹ = -Real.log (1 - y) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) y, HasDerivAt (fun t ↦ -Real.log (1 - t)) (1 - s)⁻¹ s := by
      intro s hs; rw [uIcc_of_le hy.1] at hs
      have h1s : 1 - s ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt hs.2 hy.2)).ne'
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      refine (hlin.log h1s).neg.congr_deriv ?_; field_simp [h1s]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable
  rw [← hprim, ← intervalIntegral.integral_const_mul, arcsinPQ_def]
  refine intervalIntegral.integral_mono_on hy.1 (hcont_inv.const_mul _).intervalIntegrable
    (intervalIntegrable_one_sub_abs_rpow_Ioo p hq ⟨by linarith [hy.1], hy.2⟩) fun s hs ↦ ?_
  have hs_lt1 : s < 1 := lt_of_le_of_lt hs.2 hy.2; have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
  have hsq_pos : 0 < 1 - s ^ q := by
    have : s ^ q < 1 := by simpa [one_rpow] using rpow_lt_rpow hs.1 hs_lt1 hq
    linarith
  have h1 : (1 - s)⁻¹ ≤ (1 - s) ^ (-(1 / p)) := by
    rw [← rpow_neg_one (1 - s)]
    exact rpow_le_rpow_of_exponent_ge h1s_pos (by linarith [hs.1])
      (by have := (one_le_div hp0).mpr hp1; linarith)
  calc M ^ (-(1 / p)) * (1 - s)⁻¹ ≤ M ^ (-(1 / p)) * (1 - s) ^ (-(1 / p)) :=
        mul_le_mul_of_nonneg_left h1 (rpow_nonneg hM.le _)
    _ = (M * (1 - s)) ^ (-(1 / p)) := (mul_rpow hM.le h1s_pos.le).symm
    _ ≤ (1 - s ^ q) ^ (-(1 / p)) := rpow_le_rpow_of_nonpos hsq_pos
        (one_sub_rpow_le_max_mul_one_sub hq hs.1 hs_lt1.le)
        (neg_nonpos.mpr (one_div_nonneg.mpr hp0.le))
    _ = (1 - |s| ^ q) ^ (-(1 / p)) := by rw [abs_of_nonneg hs.1]

/-- Divergence of `arcsinPQ p q` to `-∞` as `y → (-1)⁺` when `0 < p ≤ 1` and `0 < q`. -/
theorem tendsto_arcsinPQ_neg_one_of_le_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    Tendsto (arcsinPQ p q) (𝓝[>] (-1)) atBot := by
  have hneg_lim : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] (-1)) (𝓝 1) := by
    simpa using (continuous_neg.continuousAt (x := (-1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] (-1)) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hneg_lim, by filter_upwards [self_mem_nhdsWithin] with y hy; exact neg_lt.mp hy⟩
  exact (tendsto_neg_atTop_atBot.comp ((tendsto_arcsinPQ_one_of_le_one hp0 hp1 hq).comp hneg))
    |>.congr fun y ↦ by simp [arcsinPQ_neg]

/-- Bijectivity of `arcsinPQ p q` from `[-1, 1]` onto `[-piPQFinite p q / 2, piPQFinite p q / 2]`
for `1 < p`, `0 < q`. -/
theorem bijOn_arcsinPQ_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    BijOn (arcsinPQ p q) (Icc (-1) 1) (Icc (-(piPQFinite p q / 2)) (piPQFinite p q / 2)) :=
  ⟨fun _ hy ↦ ⟨by rw [← arcsinPQ_neg_one hp hq]
                  exact (strictMonoOn_arcsinPQ_Icc hp hq).monotoneOn (by norm_num) hy hy.1,
    by rw [← arcsinPQ_one hp hq]
       exact (strictMonoOn_arcsinPQ_Icc hp hq).monotoneOn hy (by norm_num) hy.2⟩,
   (strictMonoOn_arcsinPQ_Icc hp hq).injOn, fun _ hx ↦ by
    rw [← arcsinPQ_neg_one hp hq, ← arcsinPQ_one hp hq] at hx
    exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (continuousOn_arcsinPQ_Icc hp hq) hx⟩

/-- Bijectivity of `arcsinPQ p q` from `(-1, 1)` onto `ℝ` for `0 < p ≤ 1`, `0 < q`. -/
theorem bijOn_arcsinPQ_Ioo_of_le_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    BijOn (arcsinPQ p q) (Ioo (-1) 1) univ := by
  refine ⟨fun _ _ ↦ mem_univ _, (strictMonoOn_arcsinPQ_Ioo p hq).injOn, fun x _ ↦ ?_⟩
  obtain ⟨b, hbx, hb⟩ := ((tendsto_arcsinPQ_one_of_le_one hp0 hp1 hq).eventually
    (eventually_gt_atTop x) |>.and (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1))).exists
  obtain ⟨a, hax, ha⟩ := ((tendsto_arcsinPQ_neg_one_of_le_one hp0 hp1 hq).eventually
    (eventually_lt_atBot x) |>.and (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))).exists
  have hab : a ≤ b := by
    by_contra hlt; push Not at hlt; linarith [(strictMonoOn_arcsinPQ_Ioo p hq) hb ha hlt]
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hab
    ((continuousOn_arcsinPQ_Ioo p hq).mono (Icc_subset_Ioo ha.1 hb.2)) ⟨hax.le, hbx.le⟩
  exact ⟨y, Icc_subset_Ioo ha.1 hb.2 hy_mem, hy_eq⟩

/-- Unified bijectivity of `arcsinPQ p q` from `(-1, 1)` onto
`{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}` for `0 < p` and `0 < q`. -/
theorem bijOn_arcsinPQ_Ioo {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    BijOn (arcsinPQ p q) (Ioo (-1) 1) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} := by
  by_cases hp1 : 1 < p
  · refine ⟨fun y hy ↦ coe_lt_piPQ_div_two_iff.mpr fun _ ↦ abs_lt.mpr
      ⟨by rw [← arcsinPQ_neg_one hp1 hq]
          exact strictMonoOn_arcsinPQ_Icc hp1 hq (by norm_num) (Ioo_subset_Icc_self hy) hy.1,
       by rw [← arcsinPQ_one hp1 hq]
          exact strictMonoOn_arcsinPQ_Icc hp1 hq (Ioo_subset_Icc_self hy) (by norm_num) hy.2⟩,
      (strictMonoOn_arcsinPQ_Ioo p hq).injOn, fun x hx ↦ ?_⟩
    have hx' : |x| < piPQFinite p q / 2 := coe_lt_piPQ_div_two_iff.mp hx hp1
    obtain ⟨y, hyIcc, hy_eq⟩ := (bijOn_arcsinPQ_Icc hp1 hq).surjOn (abs_le.mp hx'.le)
    have hm1 : y ≠ -1 := fun h ↦ by
      subst h; rw [arcsinPQ_neg_one hp1 hq] at hy_eq; linarith [(abs_lt.mp hx').1]
    have h1 : y ≠ 1 := fun h ↦ by
      subst h; rw [arcsinPQ_one hp1 hq] at hy_eq; linarith [(abs_lt.mp hx').2]
    exact ⟨y, ⟨lt_of_le_of_ne hyIcc.1 hm1.symm, lt_of_le_of_ne hyIcc.2 h1⟩, hy_eq⟩
  · have hle : p ≤ 1 := not_lt.mp hp1
    rw [show {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} = univ by
      ext x; simp [piPQ_div_two_of_le_one q hle]]
    exact bijOn_arcsinPQ_Ioo_of_le_one hp hle hq

/-- Unified bijectivity of `arcsinPQ p q` from `[0, 1)` onto
`{x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ p q / 2}` for `0 < p` and `0 < q`. -/
theorem bijOn_arcsinPQ_Ico {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    BijOn (arcsinPQ p q) (Ico 0 1) {x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ p q / 2} := by
  have hIoo := bijOn_arcsinPQ_Ioo hp hq
  refine ⟨fun y hy ↦ ?_, (strictMonoOn_arcsinPQ_Ioo p hq).injOn.mono
    (Ico_subset_Ioo (by norm_num) le_rfl), fun x hx ↦ ?_⟩
  · have hy0 : 0 ≤ arcsinPQ p q y := by
      rw [← arcsinPQ_zero p q]
      exact (strictMonoOn_arcsinPQ_Ioo p hq).monotoneOn (by norm_num)
        ⟨by linarith [hy.1], hy.2⟩ hy.1
    have hmem := hIoo.mapsTo ⟨by linarith [hy.1], hy.2⟩
    rw [mem_ofPred_eq, abs_of_nonneg hy0] at hmem; exact ⟨hy0, hmem⟩
  · obtain ⟨y, hy_Ioo, hy_eq⟩ := hIoo.surjOn
      (show ((|x| : ℝ) : EReal) < piPQ p q / 2 by rw [abs_of_nonneg hx.1]; exact hx.2)
    have hy0 : 0 ≤ y := by
      by_contra hlt; push Not at hlt
      have hneg := strictMonoOn_arcsinPQ_Ioo p hq hy_Ioo (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) hlt
      rw [hy_eq, arcsinPQ_zero] at hneg; linarith [hx.1]
    exact ⟨y, ⟨hy0, hy_Ioo.2⟩, hy_eq⟩

/-- Diagonal specialization `arcsinPQ p p y = arcsinP p y`. -/
theorem arcsinPQ_self_eq_arcsinP (p y : ℝ) : arcsinPQ p p y = arcsinP p y := by
  rw [arcsinPQ_def, arcsinP_def]

/-- Euclidean specialization `arcsinPQ 2 2 y = arcsin y` for `y ∈ [-1, 1]`. -/
theorem arcsinPQ_two_two {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    arcsinPQ 2 2 y = arcsin y := by rw [arcsinPQ_self_eq_arcsinP, arcsinP_two hy]

/-- Hyperbolic-tangent specialization `arcsinPQ 1 2 y = artanh y` for `y ∈ (-1, 1)`. -/
theorem arcsinPQ_one_two {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : arcsinPQ 1 2 y = artanh y := by
  rw [arcsinPQ_def, ← Real.integral_one_sub_sq_inv_eq_artanh hy]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs' := ordConnected_Ioo.uIcc_subset (by norm_num) hy hs
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
  rw [rpow_two, sq_abs, div_one, rpow_neg h1s.le, rpow_one]

/-! ### Two-parameter generalized sine `sinPQ` and cosine `cosPQ` -/

/-- Two-parameter generalized sine $\sin_{p,q}$: triangle-wave periodic extension of
$\arcsin_{p,q}^{-1}$ for $1 < p$, and global bijection $\mathbb{R} \to (-1, 1)$ for $p \le 1$. -/
def sinPQ (p q x : ℝ) : ℝ :=
  if 1 < p then
    Function.invFunOn (arcsinPQ p q) (Icc (-1) 1)
      ((piPQFinite p q / π) * arcsin (sin (π * x / piPQFinite p q)))
  else
    Function.invFunOn (arcsinPQ p q) (Ioo (-1) 1) x

/-- Definitional unfolding of `GeneralizedTrig.sinPQ`. -/
theorem sinPQ_def (p q x : ℝ) :
    sinPQ p q x = if 1 < p then Function.invFunOn (arcsinPQ p q) (Icc (-1) 1)
        ((piPQFinite p q / π) * arcsin (sin (π * x / piPQFinite p q)))
      else Function.invFunOn (arcsinPQ p q) (Ioo (-1) 1) x := by rw [sinPQ]

/-- Two-parameter generalized cosine $\cos_{p,q}(x) = \frac{d}{dx}\sin_{p,q}(x)$. -/
def cosPQ (p q x : ℝ) : ℝ := deriv (sinPQ p q) x

/-- Definitional unfolding of `GeneralizedTrig.cosPQ`. -/
theorem cosPQ_def (p q x : ℝ) : cosPQ p q x = deriv (sinPQ p q) x := by rw [cosPQ]

private lemma sinPQ_of_one_lt {p : ℝ} (q x : ℝ) (hp : 1 < p) :
    sinPQ p q x = Function.invFunOn (arcsinPQ p q) (Icc (-1) 1)
      ((piPQFinite p q / π) * arcsin (sin (π * x / piPQFinite p q))) := by simp [sinPQ_def, hp]

private lemma sinPQ_of_le_one {p : ℝ} (q x : ℝ) (hp : p ≤ 1) :
    sinPQ p q x = Function.invFunOn (arcsinPQ p q) (Ioo (-1) 1) x := by simp [sinPQ_def, hp.not_gt]

private lemma invFunOn_arcsinPQ_Icc_neg {p q u : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hu : u ∈ Icc (-(piPQFinite p q / 2)) (piPQFinite p q / 2)) :
    Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) (-u) =
      -Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) u := by
  have hnegu : -u ∈ Icc (-(piPQFinite p q / 2)) (piPQFinite p q / 2) :=
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hy_mem := Function.invFunOn_mem ((bijOn_arcsinPQ_Icc hp hq).surjOn hu)
  exact (bijOn_arcsinPQ_Icc hp hq).injOn
    (Function.invFunOn_mem ((bijOn_arcsinPQ_Icc hp hq).surjOn hnegu))
    ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
    ((Function.invFunOn_eq ((bijOn_arcsinPQ_Icc hp hq).surjOn hnegu)).trans
      (by rw [arcsinPQ_neg, Function.invFunOn_eq ((bijOn_arcsinPQ_Icc hp hq).surjOn hu)]))

private lemma invFunOn_arcsinPQ_Ioo_neg {p q x : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    Function.invFunOn (arcsinPQ p q) (Ioo (-1) 1) (-x) =
      -Function.invFunOn (arcsinPQ p q) (Ioo (-1) 1) x := by
  have hbij := bijOn_arcsinPQ_Ioo_of_le_one hp0 hp1 hq
  have hy_mem := Function.invFunOn_mem (hbij.surjOn (mem_univ x))
  exact hbij.injOn (Function.invFunOn_mem (hbij.surjOn (mem_univ (-x))))
    ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
    ((Function.invFunOn_eq (hbij.surjOn (mem_univ (-x)))).trans
      (by rw [arcsinPQ_neg, Function.invFunOn_eq (hbij.surjOn (mem_univ x))]))

private lemma sinPQ_mem_Ioo_and_arcsinPQ {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) :
    sinPQ p q x ∈ Ioo (-1 : ℝ) 1 ∧ arcsinPQ p q (sinPQ p q x) = x := by
  rw [coe_lt_piPQ_div_two_iff] at hx
  by_cases hp1 : 1 < p
  · have hx_lt := hx hp1
    have hxIcc : x ∈ Icc (-(piPQFinite p q / 2)) (piPQFinite p q / 2) := abs_le.mp hx_lt.le
    have hsin_eq : sinPQ p q x = Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) x := by
      rw [sinPQ_of_one_lt q x hp1, foldPeriod_eq_self (piPQFinite_pos hp1 hq) hxIcc]
    have hyIcc := hsin_eq ▸ Function.invFunOn_mem ((bijOn_arcsinPQ_Icc hp1 hq).surjOn hxIcc)
    have harc := hsin_eq ▸ Function.invFunOn_eq ((bijOn_arcsinPQ_Icc hp1 hq).surjOn hxIcc)
    have hm1 : sinPQ p q x ≠ -1 := fun h ↦ by
      rw [h, arcsinPQ_neg_one hp1 hq] at harc; linarith [(abs_lt.mp hx_lt).1]
    have h1 : sinPQ p q x ≠ 1 := fun h ↦ by
      rw [h, arcsinPQ_one hp1 hq] at harc; linarith [(abs_lt.mp hx_lt).2]
    exact ⟨⟨lt_of_le_of_ne hyIcc.1 hm1.symm, lt_of_le_of_ne hyIcc.2 h1⟩, harc⟩
  · have hle : p ≤ 1 := not_lt.mp hp1; rw [sinPQ_of_le_one q x hle]
    exact ⟨Function.invFunOn_mem ((bijOn_arcsinPQ_Ioo_of_le_one hp hle hq).surjOn (mem_univ x)),
      Function.invFunOn_eq ((bijOn_arcsinPQ_Ioo_of_le_one hp hle hq).surjOn (mem_univ x))⟩

/-- Strict bound `|sinPQ p q x| < 1` on `((|x| : ℝ) : EReal) < piPQ p q / 2`. -/
theorem abs_sinPQ_lt_one_of_abs_lt {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) :
    |sinPQ p q x| < 1 := abs_lt.mpr (sinPQ_mem_Ioo_and_arcsinPQ hp hq hx).1

/-- Right-inverse identity `arcsinPQ p q (sinPQ p q x) = x` on the open half-period. -/
theorem arcsinPQ_sinPQ_of_abs_lt {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) :
    arcsinPQ p q (sinPQ p q x) = x := (sinPQ_mem_Ioo_and_arcsinPQ hp hq hx).2

/-- Left-inverse identity `sinPQ p q (arcsinPQ p q y) = y` for `y ∈ (-1, 1)`. -/
theorem sinPQ_arcsinPQ_of_abs_lt {p q y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hy : y ∈ Ioo (-1 : ℝ) 1) : sinPQ p q (arcsinPQ p q y) = y := by
  obtain ⟨hmem, harc⟩ := sinPQ_mem_Ioo_and_arcsinPQ hp hq ((bijOn_arcsinPQ_Ioo hp hq).mapsTo hy)
  exact (strictMonoOn_arcsinPQ_Ioo p hq).injOn hmem hy harc

/-- Strict monotonicity of `sinPQ p q` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}`. -/
theorem strictMonoOn_sinPQ_halfPeriod {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (sinPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} := by
  intro x hx y hy hxy; by_contra hle; push Not at hle
  have hmono := (strictMonoOn_arcsinPQ_Ioo p hq).monotoneOn
    (sinPQ_mem_Ioo_and_arcsinPQ hp hq hy).1 (sinPQ_mem_Ioo_and_arcsinPQ hp hq hx).1 hle
  rw [arcsinPQ_sinPQ_of_abs_lt hp hq hy, arcsinPQ_sinPQ_of_abs_lt hp hq hx] at hmono; linarith

/-- Oddness `sinPQ p q (-x) = -sinPQ p q x` on `ℝ` for `0 < p` and `0 < q`. -/
theorem sinPQ_neg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    sinPQ p q (-x) = -sinPQ p q x := by
  by_cases hp1 : 1 < p
  · rw [sinPQ_of_one_lt q (-x) hp1, sinPQ_of_one_lt q x hp1,
      show π * (-x) / piPQFinite p q = -(π * x / piPQFinite p q) by ring,
      sin_neg, arcsin_neg, mul_neg]
    exact invFunOn_arcsinPQ_Icc_neg hp1 hq (foldPeriod_mem_Icc (piPQFinite_pos hp1 hq) x)
  · have hle : p ≤ 1 := not_lt.mp hp1
    rw [sinPQ_of_le_one q (-x) hle, sinPQ_of_le_one q x hle]
    exact invFunOn_arcsinPQ_Ioo_neg hp hle hq

/-- Origin value `sinPQ p q 0 = 0` for `0 < p` and `0 < q`. -/
theorem sinPQ_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : sinPQ p q 0 = 0 := by
  simpa only [arcsinPQ_zero] using
    sinPQ_arcsinPQ_of_abs_lt hp hq (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)

private lemma zero_abs_lt_piPQ_div_two (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ((|(0 : ℝ)| : ℝ) : EReal) < piPQ p q / 2 := by
  rw [abs_zero, EReal.coe_zero]
  exact EReal.div_pos (piPQ_pos hq) (by norm_num) (EReal.coe_ne_top 2)

/-- Nonnegative half-period image `sinPQ p q x ∈ [0, 1)`. -/
theorem sinPQ_mem_Ico_of_mem_halfPeriod {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) : sinPQ p q x ∈ Ico (0 : ℝ) 1 := by
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rwa [abs_of_nonneg hx0]
  refine ⟨?_, (sinPQ_mem_Ioo_and_arcsinPQ hp hq hx_abs).1.2⟩
  rw [← sinPQ_zero hp hq]
  exact (strictMonoOn_sinPQ_halfPeriod hp hq).monotoneOn (zero_abs_lt_piPQ_div_two p hq) hx_abs hx0

/-- Positivity `0 < sinPQ p q x` for `0 < x` in the half-period. -/
theorem sinPQ_pos_of_mem_halfPeriod {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 < x) (hx : (x : EReal) < piPQ p q / 2) : 0 < sinPQ p q x := by
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rwa [abs_of_pos hx0]
  rw [← sinPQ_zero hp hq]
  exact strictMonoOn_sinPQ_halfPeriod hp hq (zero_abs_lt_piPQ_div_two p hq) hx_abs hx0

/-- Negativity `sinPQ p q x < 0` for `x < 0` in the half-period. -/
theorem sinPQ_neg_of_mem_halfPeriod {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : x < 0) (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) : sinPQ p q x < 0 := by
  have hneg_lt : ((-x : ℝ) : EReal) < piPQ p q / 2 := by rwa [← abs_of_neg hx0]
  have hpos := sinPQ_pos_of_mem_halfPeriod hp hq (neg_pos.mpr hx0) hneg_lt
  rw [sinPQ_neg hp hq] at hpos; linarith

private lemma continuousOn_invFunOn_arcsinPQ_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    ContinuousOn (Function.invFunOn (arcsinPQ p q) (Icc (-1) 1))
      (Icc (-(piPQFinite p q / 2)) (piPQFinite p q / 2)) := by
  let iso : Icc (-1 : ℝ) 1 ≃o Icc (-(piPQFinite p q / 2)) (piPQFinite p q / 2) :=
    { toFun := fun y ↦ ⟨arcsinPQ p q y.val, (bijOn_arcsinPQ_Icc hp hq).mapsTo y.property⟩
      invFun := fun u ↦ ⟨Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) u.val,
        Function.invFunOn_mem ((bijOn_arcsinPQ_Icc hp hq).surjOn u.property)⟩
      left_inv := fun y ↦ Subtype.ext <| (bijOn_arcsinPQ_Icc hp hq).injOn
        (Function.invFunOn_mem ((bijOn_arcsinPQ_Icc hp hq).surjOn
          ((bijOn_arcsinPQ_Icc hp hq).mapsTo y.property))) y.property
        (Function.invFunOn_eq ((bijOn_arcsinPQ_Icc hp hq).surjOn
          ((bijOn_arcsinPQ_Icc hp hq).mapsTo y.property)))
      right_inv := fun u ↦ Subtype.ext <|
        Function.invFunOn_eq ((bijOn_arcsinPQ_Icc hp hq).surjOn u.property)
      map_rel_iff' :=
          fun {y₁ y₂} ↦ (strictMonoOn_arcsinPQ_Icc hp hq).le_iff_le y₁.property y₂.property }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp iso.toHomeomorph.symm.continuous

/-- Global continuity of `sinPQ p q` on `ℝ` for `1 < p` and `0 < q`. -/
theorem continuous_sinPQ {p q : ℝ} (hp : 1 < p) (hq : 0 < q) : Continuous (sinPQ p q) := by
  have hcomp := (continuousOn_invFunOn_arcsinPQ_Icc hp hq).comp_continuous
    (by fun_prop : Continuous fun x : ℝ ↦
      (piPQFinite p q / π) * arcsin (sin (π * x / piPQFinite p q)))
    (foldPeriod_mem_Icc (piPQFinite_pos hp hq))
  rwa [show (Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) ∘
      fun x : ℝ ↦ (piPQFinite p q / π) * arcsin (sin (π * x / piPQFinite p q))) = sinPQ p q from
    funext fun x ↦ (sinPQ_of_one_lt q x hp).symm] at hcomp

/-- Continuity of `sinPQ p q` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}` for `0 < p`,
`0 < q`. -/
theorem continuousOn_sinPQ_abs_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (sinPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} := by
  by_cases hp1 : 1 < p; · exact (continuous_sinPQ hp1 hq).continuousOn
  let iso : Ioo (-1 : ℝ) 1 ≃o ℝ :=
    { toFun := fun y ↦ arcsinPQ p q y.val
      invFun := fun x ↦ ⟨sinPQ p q x, (sinPQ_mem_Ioo_and_arcsinPQ hp hq
        (coe_lt_piPQ_div_two_iff.mpr fun h ↦ absurd h hp1)).1⟩
      left_inv := fun y ↦ Subtype.ext (sinPQ_arcsinPQ_of_abs_lt hp hq y.property)
      right_inv := fun x ↦ arcsinPQ_sinPQ_of_abs_lt hp hq
        (coe_lt_piPQ_div_two_iff.mpr fun h ↦ absurd h hp1)
      map_rel_iff' :=
          fun {y₁ y₂} ↦ (strictMonoOn_arcsinPQ_Ioo p hq).le_iff_le y₁.property y₂.property }
  exact (continuous_subtypeVal.comp iso.toHomeomorph.symm.continuous).continuousOn

private lemma isOpen_halfPeriod (p q : ℝ) :
    IsOpen {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} := by
  by_cases hp1 : 1 < p
  · rw [show {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} =
        Ioo (-(piPQFinite p q / 2)) (piPQFinite p q / 2) by
      ext x; rw [mem_ofPred_eq, coe_lt_piPQ_div_two_iff, mem_Ioo, ← abs_lt]
      exact ⟨fun h ↦ h hp1, fun h _ ↦ h⟩]; exact isOpen_Ioo
  · rw [show {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} = univ by
      ext x; rw [mem_ofPred_eq, coe_lt_piPQ_div_two_iff]; simp [hp1]]; exact isOpen_univ

private lemma hasDerivAt_sinPQ_of_abs_lt_explicit {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) :
    HasDerivAt (sinPQ p q) ((1 - |sinPQ p q x| ^ q) ^ (1 / p)) x := by
  have hy := (sinPQ_mem_Ioo_and_arcsinPQ hp hq hx).1
  have h1y : 0 < 1 - |sinPQ p q x| ^ q := by
    have : |sinPQ p q x| ^ q < 1 := by
      simpa [one_rpow] using rpow_lt_rpow (abs_nonneg _) (abs_lt.mpr hy) hq
    linarith
  have hd_pos : 0 < (1 - |sinPQ p q x| ^ q) ^ (-(1 / p)) := rpow_pos_of_pos h1y _
  have hcont := (continuousOn_sinPQ_abs_lt hp hq).continuousAt ((isOpen_halfPeriod p q).mem_nhds hx)
  have hfg : ∀ᶠ t in 𝓝 x, arcsinPQ p q (sinPQ p q t) = t := by
    filter_upwards [(isOpen_halfPeriod p q).mem_nhds hx] with t ht
    exact arcsinPQ_sinPQ_of_abs_lt hp hq ht
  refine ((hasDerivAt_arcsinPQ p hq hy).of_local_left_inverse hcont hd_pos.ne' hfg).congr_deriv ?_
  rw [rpow_neg h1y.le, inv_inv]

/-- Differentiability of `sinPQ p q` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}` with
derivative `cosPQ p q x`. -/
theorem hasDerivAt_sinPQ_of_abs_lt {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) : HasDerivAt (sinPQ p q) (cosPQ p q x) x := by
  have h := hasDerivAt_sinPQ_of_abs_lt_explicit hp hq hx; rwa [cosPQ_def, h.deriv]

/-- Explicit formula `cosPQ p q x = (1 - |sinPQ p q x| ^ q) ^ (1 / p)` on the half-period. -/
theorem cosPQ_eq_one_sub_abs_sinPQ_rpow {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) :
    cosPQ p q x = (1 - |sinPQ p q x| ^ q) ^ (1 / p) := by
  rw [cosPQ_def, (hasDerivAt_sinPQ_of_abs_lt_explicit hp hq hx).deriv]

/-- Positivity `0 < cosPQ p q x` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}`. -/
theorem cosPQ_pos_of_abs_lt {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) : 0 < cosPQ p q x := by
  rw [cosPQ_eq_one_sub_abs_sinPQ_rpow hp hq hx]
  have : |sinPQ p q x| ^ q < 1 := by
    simpa [one_rpow] using rpow_lt_rpow (abs_nonneg _) (abs_sinPQ_lt_one_of_abs_lt hp hq hx) hq
  exact rpow_pos_of_pos (by linarith) _

/-- Generalized Pythagorean identity `|cosPQ p q x| ^ p + |sinPQ p q x| ^ q = 1` on the
half-period. -/
theorem abs_cosPQ_rpow_add_abs_sinPQ_rpow_of_abs_lt {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) : |cosPQ p q x| ^ p + |sinPQ p q x| ^ q = 1 := by
  rw [abs_of_pos (cosPQ_pos_of_abs_lt hp hq hx), cosPQ_eq_one_sub_abs_sinPQ_rpow hp hq hx]
  have h1 : 0 ≤ 1 - |sinPQ p q x| ^ q := by
    have : |sinPQ p q x| ^ q ≤ 1 := by
      simpa [one_rpow] using
        rpow_le_rpow (abs_nonneg _) (abs_sinPQ_lt_one_of_abs_lt hp hq hx).le hq.le
    linarith
  rw [← rpow_mul h1, one_div_mul_cancel hp.ne', rpow_one]; ring

/-- Nonnegative half-period Pythagorean identity `cosPQ p q x ^ p + sinPQ p q x ^ q = 1`. -/
theorem cosPQ_rpow_add_sinPQ_rpow {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) :
    cosPQ p q x ^ p + sinPQ p q x ^ q = 1 := by
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rwa [abs_of_nonneg hx0]
  have hpyth := abs_cosPQ_rpow_add_abs_sinPQ_rpow_of_abs_lt hp hq hx_abs
  rwa [abs_of_pos (cosPQ_pos_of_abs_lt hp hq hx_abs),
    abs_of_nonneg (sinPQ_mem_Ico_of_mem_halfPeriod hp hq hx0 hx).1] at hpyth

/-- Origin value `cosPQ p q 0 = 1` for `0 < p` and `0 < q`. -/
theorem cosPQ_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : cosPQ p q 0 = 1 := by
  rw [cosPQ_eq_one_sub_abs_sinPQ_rpow hp hq (zero_abs_lt_piPQ_div_two p hq),
    sinPQ_zero hp hq, abs_zero, zero_rpow hq.ne', sub_zero, one_rpow]

/-- Continuity of `cosPQ p q` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}` for `0 < p`,
`0 < q`. -/
theorem continuousOn_cosPQ_abs_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (cosPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} :=
  ((continuousOn_const.sub ((continuous_abs.comp_continuousOn
    (continuousOn_sinPQ_abs_lt hp hq)).rpow_const fun _ _ ↦ Or.inr hq.le)).rpow_const
    fun _ _ ↦ Or.inr (one_div_pos.mpr hp).le).congr
    fun _ ht ↦ cosPQ_eq_one_sub_abs_sinPQ_rpow hp hq ht

/-- Limit `sinPQ p q x → 1` as `x → +∞` when `0 < p ≤ 1` and `0 < q`. -/
theorem tendsto_sinPQ_one_of_le_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) :
    Tendsto (sinPQ p q) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set y : ℝ := 1 - min (1 / 2 : ℝ) (ε / 2)
  have hmin_pos : 0 < min (1 / 2 : ℝ) (ε / 2) := lt_min (by norm_num) (half_pos hε)
  refine ⟨arcsinPQ p q y, fun x hx ↦ ?_⟩
  have hmem : ∀ z : ℝ, ((|z| : ℝ) : EReal) < piPQ p q / 2 := fun z ↦
    coe_lt_piPQ_div_two_iff.mpr fun h ↦ absurd h hp1.not_gt
  have hmono := (strictMonoOn_sinPQ_halfPeriod hp0 hq).monotoneOn (hmem _) (hmem _) hx
  rw [sinPQ_arcsinPQ_of_abs_lt hp0 hq ⟨by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)],
    by linarith⟩] at hmono
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr
    ((abs_lt.mp (abs_sinPQ_lt_one_of_abs_lt hp0 hq (hmem x))).2)), neg_sub]
  linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]

/-- Derivative of `cosPQ p q` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}` for `0 < p`,
`1 < q`. -/
theorem hasDerivAt_cosPQ_of_abs_lt {p q x : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) :
    HasDerivAt (cosPQ p q)
      (-(q / p) * (cosPQ p q x) ^ (2 - p) * signedPower q (sinPQ p q x)) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hc_pos := cosPQ_pos_of_abs_lt hp hq0 hx
  have h1_pos : 0 < 1 - |sinPQ p q x| ^ q := by
    have : |sinPQ p q x| ^ q < 1 := by
      simpa [one_rpow] using rpow_lt_rpow (abs_nonneg _) (abs_sinPQ_lt_one_of_abs_lt hp hq0 hx) hq0
    linarith
  have hev : cosPQ p q =ᶠ[𝓝 x] fun t ↦ (1 - |sinPQ p q t| ^ q) ^ (1 / p) := by
    filter_upwards [(isOpen_halfPeriod p q).mem_nhds hx] with t ht
    exact cosPQ_eq_one_sub_abs_sinPQ_rpow hp hq0 ht
  have hinner : HasDerivAt (fun t ↦ 1 - |sinPQ p q t| ^ q)
      (-(q * signedPower q (sinPQ p q x) * cosPQ p q x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_abs_rpow hq (sinPQ p q x)).comp x
      (hasDerivAt_sinPQ_of_abs_lt hp hq0 hx))).congr_deriv (by ring)
  refine ((hasDerivAt_rpow_const (p := 1 / p) (Or.inl h1_pos.ne')).comp x hinner)
    |>.congr_of_eventuallyEq hev |>.congr_deriv ?_
  have h1_eq : 1 - |sinPQ p q x| ^ q = cosPQ p q x ^ p := by
    have hpyth := abs_cosPQ_rpow_add_abs_sinPQ_rpow_of_abs_lt hp hq0 hx
    rw [abs_of_pos hc_pos] at hpyth; linarith
  have hpow : (1 - |sinPQ p q x| ^ q) ^ (1 / p - 1) * cosPQ p q x = cosPQ p q x ^ (2 - p) := by
    rw [h1_eq, ← rpow_mul hc_pos.le, show p * (1 / p - 1) = 1 - p by field_simp [hp.ne'],
      ← rpow_add_one hc_pos.ne']; congr 1; ring
  rw [show (1 / p) * (1 - |sinPQ p q x| ^ q) ^ (1 / p - 1) *
      (-(q * signedPower q (sinPQ p q x) * cosPQ p q x)) =
    -(q / p) * ((1 - |sinPQ p q x| ^ q) ^ (1 / p - 1) * cosPQ p q x) *
      signedPower q (sinPQ p q x) by ring, hpow]

/-- Half-linear ODE on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}` for `0 < p`, `1 < q`. -/
theorem hasDerivAt_signedPower_cosPQ_of_abs_lt {p q x : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) :
    HasDerivAt (fun t ↦ signedPower p (cosPQ p q t))
      (-((p - 1) * q / p) * signedPower q (sinPQ p q x)) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hc_pos := cosPQ_pos_of_abs_lt hp hq0 hx
  have hev : (fun t ↦ signedPower p (cosPQ p q t)) =ᶠ[𝓝 x] fun t ↦ (cosPQ p q t) ^ (p - 1) := by
    have hcont := (continuousOn_cosPQ_abs_lt hp hq0).continuousAt
      ((isOpen_halfPeriod p q).mem_nhds hx)
    filter_upwards [hcont.eventually (lt_mem_nhds hc_pos)] with t ht
    rw [signedPower_def, abs_of_pos ht, ← rpow_add_one ht.ne']; congr 1; ring
  refine ((hasDerivAt_rpow_const (p := p - 1) (Or.inl hc_pos.ne')).comp x
    (hasDerivAt_cosPQ_of_abs_lt hp hq hx)).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hcancel : cosPQ p q x ^ (p - 2) * cosPQ p q x ^ (2 - p) = 1 := by
    rw [← rpow_add hc_pos, show (p - 2) + (2 - p) = 0 by ring, rpow_zero]
  rw [show p - 1 - 1 = p - 2 by ring, show (p - 1) * cosPQ p q x ^ (p - 2) *
      (-(q / p) * cosPQ p q x ^ (2 - p) * signedPower q (sinPQ p q x)) =
    -((p - 1) * q / p) * (cosPQ p q x ^ (p - 2) * cosPQ p q x ^ (2 - p)) *
      signedPower q (sinPQ p q x) by ring, hcancel, mul_one]

/-! ### Global periodic calculus and IVP uniqueness for `1 < p` -/

/-- Global range bound `|sinPQ p q x| ≤ 1` for `1 < p` and `0 < q`. -/
theorem abs_sinPQ_le_one {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) : |sinPQ p q x| ≤ 1 := by
  rw [sinPQ_of_one_lt q x hp]
  exact abs_le.mpr (Function.invFunOn_mem ((bijOn_arcsinPQ_Icc hp hq).surjOn
    (foldPeriod_mem_Icc (piPQFinite_pos hp hq) x)))

/-- Right-inverse identity on `[-piPQFinite p q / 2, piPQFinite p q / 2]` for `1 < p`, `0 < q`. -/
theorem arcsinPQ_sinPQ_of_one_lt {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Icc (-(piPQFinite p q / 2)) (piPQFinite p q / 2)) :
    arcsinPQ p q (sinPQ p q x) = x := by
  rw [sinPQ_of_one_lt q x hp, foldPeriod_eq_self (piPQFinite_pos hp hq) hx]
  exact Function.invFunOn_eq ((bijOn_arcsinPQ_Icc hp hq).surjOn hx)

/-- Left-inverse identity on `[-1, 1]` for `1 < p` and `0 < q`. -/
theorem sinPQ_arcsinPQ_of_one_lt {p q y : ℝ} (hp : 1 < p) (hq : 0 < q) (hy : y ∈ Icc (-1 : ℝ) 1) :
    sinPQ p q (arcsinPQ p q y) = y := by
  have hmem := (bijOn_arcsinPQ_Icc hp hq).mapsTo hy
  rw [sinPQ_of_one_lt q _ hp, foldPeriod_eq_self (piPQFinite_pos hp hq) hmem]
  exact (bijOn_arcsinPQ_Icc hp hq).injOn
    (Function.invFunOn_mem ((bijOn_arcsinPQ_Icc hp hq).surjOn hmem)) hy
    (Function.invFunOn_eq ((bijOn_arcsinPQ_Icc hp hq).surjOn hmem))

/-- Reflection symmetry `sinPQ p q (piPQFinite p q - x) = sinPQ p q x` for `1 < p`, `0 < q`. -/
theorem sinPQ_piPQFinite_sub {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    sinPQ p q (piPQFinite p q - x) = sinPQ p q x := by
  rw [sinPQ_of_one_lt q _ hp, sinPQ_of_one_lt q x hp, show π * (piPQFinite p q - x) /
      piPQFinite p q = π - π * x / piPQFinite p q by field_simp [(piPQFinite_pos hp hq).ne'],
    sin_pi_sub]

/-- Half-period antiperiodicity `sinPQ p q (x + piPQFinite p q) = -sinPQ p q x`. -/
theorem sinPQ_add_piPQFinite {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    sinPQ p q (x + piPQFinite p q) = -sinPQ p q x := by
  have hT := piPQFinite_pos hp hq
  rw [sinPQ_of_one_lt q _ hp, sinPQ_of_one_lt q x hp,
    show π * (x + piPQFinite p q) / piPQFinite p q = π * x / piPQFinite p q + π by
      field_simp [hT.ne'], sin_add_pi, arcsin_neg, mul_neg]
  exact invFunOn_arcsinPQ_Icc_neg hp hq (foldPeriod_mem_Icc hT x)

/-- Full-period periodicity `sinPQ p q (x + 2 * piPQFinite p q) = sinPQ p q x`. -/
theorem sinPQ_add_two_piPQFinite {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    sinPQ p q (x + 2 * piPQFinite p q) = sinPQ p q x := by
  rw [show x + 2 * piPQFinite p q = (x + piPQFinite p q) + piPQFinite p q by ring,
    sinPQ_add_piPQFinite hp hq, sinPQ_add_piPQFinite hp hq, neg_neg]

/-- Quarter-period value `sinPQ p q (piPQFinite p q / 2) = 1`. -/
theorem sinPQ_piPQFinite_div_two {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    sinPQ p q (piPQFinite p q / 2) = 1 := by
  simpa only [arcsinPQ_one hp hq] using sinPQ_arcsinPQ_of_one_lt hp hq (y := 1) (by norm_num)

/-- Negative quarter-period value `sinPQ p q (-(piPQFinite p q / 2)) = -1`. -/
theorem sinPQ_neg_piPQFinite_div_two {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    sinPQ p q (-(piPQFinite p q / 2)) = -1 := by
  rw [sinPQ_neg (zero_lt_one.trans hp) hq, sinPQ_piPQFinite_div_two hp hq]

/-- Half-period root `sinPQ p q (piPQFinite p q) = 0`. -/
theorem sinPQ_piPQFinite {p q : ℝ} (hp : 1 < p) (hq : 0 < q) : sinPQ p q (piPQFinite p q) = 0 := by
  simpa only [zero_add, neg_zero] using
    (sinPQ_add_piPQFinite hp hq 0).trans (by rw [sinPQ_zero (zero_lt_one.trans hp) hq, neg_zero])

/-- Limit `sinPQ p q x → 1` as `x → piPQFinite p q / 2` when `1 < p` and `0 < q`. -/
theorem tendsto_sinPQ_one_of_one_lt {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    Tendsto (sinPQ p q) (𝓝 (piPQFinite p q / 2)) (𝓝 1) := by
  simpa only [sinPQ_piPQFinite_div_two hp hq] using
    ((continuous_sinPQ hp hq).continuousAt (x := piPQFinite p q / 2)).tendsto

/-- Positivity `0 < sinPQ p q x` on `(0, piPQFinite p q)` for `1 < p`, `0 < q`. -/
theorem sinPQ_pos_of_mem_Ioo {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Ioo 0 (piPQFinite p q)) : 0 < sinPQ p q x := by
  rcases lt_trichotomy x (piPQFinite p q / 2) with hlt | rfl | hgt
  · exact sinPQ_pos_of_mem_halfPeriod (zero_lt_one.trans hp) hq hx.1
      (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ hlt)
  · rw [sinPQ_piPQFinite_div_two hp hq]; exact zero_lt_one
  · rw [← sinPQ_piPQFinite_sub hp hq]
    exact sinPQ_pos_of_mem_halfPeriod (zero_lt_one.trans hp) hq (sub_pos.mpr hx.2)
      (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by linarith)

private lemma abs_sinPQ_eq_one_of_cos_eq_zero {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hcos : cos (π * x / piPQFinite p q) = 0) : |sinPQ p q x| = 1 := by
  have hT := piPQFinite_pos hp hq
  have habs_sin : |sin (π * x / piPQFinite p q)| = 1 := by
    have hpyth := sin_sq_add_cos_sq (π * x / piPQFinite p q)
    rw [hcos, zero_pow two_ne_zero, add_zero] at hpyth
    have hsq : |sin (π * x / piPQFinite p q)| ^ 2 = 1 := by simpa [sq_abs] using hpyth
    nlinarith [abs_nonneg (sin (π * x / piPQFinite p q))]
  rcases eq_or_eq_neg_of_abs_eq habs_sin with h1 | hm1
  · have hval : sinPQ p q x = 1 := by
      rw [sinPQ_of_one_lt q x hp, h1, arcsin_one,
        show (piPQFinite p q / π) * (π / 2) = piPQFinite p q / 2 by field_simp [pi_ne_zero]]
      have h := sinPQ_piPQFinite_div_two hp hq
      rwa [sinPQ_of_one_lt q _ hp, foldPeriod_eq_self hT ⟨by linarith, le_rfl⟩] at h
    simp [hval]
  · have hval : sinPQ p q x = -1 := by
      rw [sinPQ_of_one_lt q x hp, hm1, arcsin_neg_one,
        show (piPQFinite p q / π) * (-(π / 2)) = -(piPQFinite p q / 2) by field_simp [pi_ne_zero]]
      have h := sinPQ_neg_piPQFinite_div_two hp hq
      rwa [sinPQ_of_one_lt q _ hp, foldPeriod_eq_self hT ⟨le_rfl, by linarith⟩] at h
    simp [hval]

private lemma one_sub_abs_sinPQ_rpow_nonneg {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (t : ℝ) :
    0 ≤ 1 - |sinPQ p q t| ^ q := by
  have : |sinPQ p q t| ^ q ≤ 1 := by
    simpa [one_rpow] using rpow_le_rpow (abs_nonneg _) (abs_sinPQ_le_one hp hq t) hq.le
  linarith

private lemma abs_sign_mul_one_sub {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (t : ℝ) :
    |(if 0 ≤ cos (π * t / piPQFinite p q) then (1 : ℝ) else -1) *
        (1 - |sinPQ p q t| ^ q) ^ (1 / p)| = (1 - |sinPQ p q t| ^ q) ^ (1 / p) := by
  have : |(if 0 ≤ cos (π * t / piPQFinite p q) then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> norm_num
  rw [abs_mul, this, one_mul, abs_of_nonneg (rpow_nonneg (one_sub_abs_sinPQ_rpow_nonneg hp hq t) _)]

private lemma tendsto_one_sub_abs_sinPQ_rpow_zero {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hcos : cos (π * x / piPQFinite p q) = 0) :
    Tendsto (fun t : ℝ ↦ (1 - |sinPQ p q t| ^ q) ^ (1 / p)) (𝓝 x) (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hrad : ContinuousAt (fun t : ℝ ↦ (1 - |sinPQ p q t| ^ q) ^ (1 / p)) x :=
    ((continuous_const.sub ((continuous_sinPQ hp hq).abs.rpow_const fun _ ↦
      Or.inr hq.le)).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le).continuousAt
  have hrad0 : (1 - |sinPQ p q x| ^ q) ^ (1 / p) = 0 := by
    rw [abs_sinPQ_eq_one_of_cos_eq_zero hp hq hcos, one_rpow, sub_self, one_div,
      Real.zero_rpow (inv_pos.mpr hp0).ne']
  simpa only [hrad0] using hrad.tendsto

private lemma hasDerivAt_sinPQ_explicit {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    HasDerivAt (sinPQ p q) ((if 0 ≤ cos (π * x / piPQFinite p q) then (1 : ℝ) else -1) *
        (1 - |sinPQ p q x| ^ q) ^ (1 / p)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hT := piPQFinite_pos hp hq
  let g : ℝ → ℝ := fun t ↦
    (if 0 ≤ cos (π * t / piPQFinite p q) then (1 : ℝ) else -1) * (1 - |sinPQ p q t| ^ q) ^ (1 / p)
  have haway : ∀ t, cos (π * t / piPQFinite p q) ≠ 0 → HasDerivAt (sinPQ p q) (g t) t := by
    intro t hcos
    have hu_abs : ((|((piPQFinite p q / π) * arcsin (sin (π * t / piPQFinite p q)))| : ℝ) :
        EReal) < piPQ p q / 2 :=
      coe_lt_piPQ_div_two_iff.mpr fun _ ↦ abs_lt.mpr (foldPeriod_mem_Ioo_of_cos_ne_zero hT hcos)
    have hcomp := (hasDerivAt_sinPQ_of_abs_lt_explicit hp0 hq hu_abs).comp t
      (hasDerivAt_foldPeriod hT hcos)
    have hfold_sin : ∀ s, sinPQ p q ((piPQFinite p q / π) *
        arcsin (sin (π * s / piPQFinite p q))) = sinPQ p q s := fun s ↦ by
      rw [sinPQ_of_one_lt q _ hp, sinPQ_of_one_lt q s hp,
        foldPeriod_eq_self hT (foldPeriod_mem_Icc hT s)]
    rw [show (sinPQ p q ∘ fun s : ℝ ↦ (piPQFinite p q / π) *
        arcsin (sin (π * s / piPQFinite p q))) = sinPQ p q from funext hfold_sin] at hcomp
    exact hcomp.congr_deriv (by rw [hfold_sin t, mul_comm])
  by_cases hcos : cos (π * x / piPQFinite p q) = 0
  · have hgx : g x = 0 := by
      dsimp only [g]
      rw [abs_sinPQ_eq_one_of_cos_eq_zero hp hq hcos, one_rpow, sub_self, one_div,
        Real.zero_rpow (inv_pos.mpr hp0).ne', mul_zero]
    refine hasDerivAt_of_continuousAt_deriv (half_pos hT) (continuous_sinPQ hp hq)
      (fun t hpos hlt ↦ haway t (cos_ne_zero_of_abs_sub_lt hT hcos hpos hlt)) ?_
    rw [ContinuousAt, hgx, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ by rw [Real.norm_eq_abs]; exact (abs_sign_mul_one_sub hp hq t).le)
      (tendsto_one_sub_abs_sinPQ_rpow_zero hp hq hcos)
  · exact haway x hcos

/-- Global differentiability of `sinPQ p q` on `ℝ` with derivative `cosPQ p q`. -/
theorem hasDerivAt_sinPQ {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    HasDerivAt (sinPQ p q) (cosPQ p q x) x := by
  have h := hasDerivAt_sinPQ_explicit hp hq x; rwa [cosPQ_def, h.deriv]

private lemma cosPQ_eq_sign_mul {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    cosPQ p q x = (if 0 ≤ cos (π * x / piPQFinite p q) then (1 : ℝ) else -1) *
        (1 - |sinPQ p q x| ^ q) ^ (1 / p) := by
  rw [cosPQ_def, (hasDerivAt_sinPQ_explicit hp hq x).deriv]

/-- Global generalized Pythagorean identity `|sinPQ p q x| ^ q + |cosPQ p q x| ^ p = 1`. -/
theorem abs_sinPQ_rpow_add_abs_cosPQ_rpow {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    |sinPQ p q x| ^ q + |cosPQ p q x| ^ p = 1 := by
  have habs_cos : |cosPQ p q x| = (1 - |sinPQ p q x| ^ q) ^ (1 / p) := by
    rw [cosPQ_eq_sign_mul hp hq x]; exact abs_sign_mul_one_sub hp hq x
  rw [habs_cos, ← rpow_mul (one_sub_abs_sinPQ_rpow_nonneg hp hq x),
    one_div_mul_cancel (zero_lt_one.trans hp).ne', rpow_one]; ring

/-- Global range bound `|cosPQ p q x| ≤ 1` for `1 < p` and `0 < q`. -/
theorem abs_cosPQ_le_one {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) : |cosPQ p q x| ≤ 1 := by
  have hle : |cosPQ p q x| ^ p ≤ 1 ^ p := by
    rw [one_rpow]
    linarith [abs_sinPQ_rpow_add_abs_cosPQ_rpow hp hq x, rpow_nonneg (abs_nonneg (sinPQ p q x)) q]
  by_contra hgt; push Not at hgt; linarith [rpow_lt_rpow zero_le_one hgt (zero_lt_one.trans hp)]

/-- Evenness `cosPQ p q (-x) = cosPQ p q x` on `ℝ` for `0 < p` and `0 < q`. -/
theorem cosPQ_neg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ℝ) : cosPQ p q (-x) = cosPQ p q x := by
  have hdiff : ∀ t, HasDerivAt (sinPQ p q) (cosPQ p q t) t := fun t ↦ by
    by_cases hp1 : 1 < p; · exact hasDerivAt_sinPQ hp1 hq t
    exact hasDerivAt_sinPQ_of_abs_lt hp hq (coe_lt_piPQ_div_two_iff.mpr fun h ↦ absurd h hp1)
  have h1 := (hdiff (-x)).comp x (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t ↦ sinPQ p q (-t)) (-cosPQ p q x) x := by
    rw [show (fun t ↦ sinPQ p q (-t)) = fun t ↦ -sinPQ p q t from funext (sinPQ_neg hp hq)]
    exact (hdiff x).neg
  linarith [h1.unique h2]

/-- Reflection antisymmetry `cosPQ p q (piPQFinite p q - x) = -cosPQ p q x`. -/
theorem cosPQ_piPQFinite_sub {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    cosPQ p q (piPQFinite p q - x) = -cosPQ p q x := by
  have h1 : HasDerivAt (fun t ↦ sinPQ p q (piPQFinite p q - t))
      (cosPQ p q (piPQFinite p q - x) * (-1)) x :=
    (hasDerivAt_sinPQ hp hq (piPQFinite p q - x)).comp x
      (((hasDerivAt_const x (piPQFinite p q)).sub (hasDerivAt_id x)).congr_deriv (by ring))
  have h2 : HasDerivAt (fun t ↦ sinPQ p q (piPQFinite p q - t)) (cosPQ p q x) x := by
    rw [show (fun t ↦ sinPQ p q (piPQFinite p q - t)) = sinPQ p q from
      funext (sinPQ_piPQFinite_sub hp hq)]; exact hasDerivAt_sinPQ hp hq x
  linarith [h1.unique h2]

/-- Half-period antiperiodicity `cosPQ p q (x + piPQFinite p q) = -cosPQ p q x`. -/
theorem cosPQ_add_piPQFinite {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    cosPQ p q (x + piPQFinite p q) = -cosPQ p q x := by
  have h1 : HasDerivAt (fun t ↦ sinPQ p q (t + piPQFinite p q))
      (cosPQ p q (x + piPQFinite p q)) x := by
    simpa [Function.comp_def, mul_one] using (hasDerivAt_sinPQ hp hq (x + piPQFinite p q)).comp x
      ((hasDerivAt_id x).add_const (piPQFinite p q))
  have h2 : HasDerivAt (fun t ↦ sinPQ p q (t + piPQFinite p q)) (-cosPQ p q x) x := by
    rw [show (fun t ↦ sinPQ p q (t + piPQFinite p q)) = fun t ↦ -sinPQ p q t from
      funext (sinPQ_add_piPQFinite hp hq)]; exact (hasDerivAt_sinPQ hp hq x).neg
  exact h1.unique h2

/-- Full-period periodicity `cosPQ p q (x + 2 * piPQFinite p q) = cosPQ p q x`. -/
theorem cosPQ_add_two_piPQFinite {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    cosPQ p q (x + 2 * piPQFinite p q) = cosPQ p q x := by
  rw [show x + 2 * piPQFinite p q = (x + piPQFinite p q) + piPQFinite p q by ring,
    cosPQ_add_piPQFinite hp hq, cosPQ_add_piPQFinite hp hq, neg_neg]

/-- Quarter-period root `cosPQ p q (piPQFinite p q / 2) = 0`. -/
theorem cosPQ_piPQFinite_div_two {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    cosPQ p q (piPQFinite p q / 2) = 0 := by
  rw [cosPQ_eq_sign_mul hp hq (piPQFinite p q / 2), sinPQ_piPQFinite_div_two hp hq, abs_one,
    one_rpow, sub_self, one_div, Real.zero_rpow (inv_pos.mpr (zero_lt_one.trans hp)).ne', mul_zero]

/-- Negative quarter-period root `cosPQ p q (-(piPQFinite p q / 2)) = 0`. -/
theorem cosPQ_neg_piPQFinite_div_two {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    cosPQ p q (-(piPQFinite p q / 2)) = 0 := by
  rw [cosPQ_neg (zero_lt_one.trans hp) hq, cosPQ_piPQFinite_div_two hp hq]

/-- Half-period value `cosPQ p q (piPQFinite p q) = -1`. -/
theorem cosPQ_piPQFinite {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    cosPQ p q (piPQFinite p q) = -1 := by
  simpa only [zero_add] using
    (cosPQ_add_piPQFinite hp hq 0).trans (by rw [cosPQ_zero (zero_lt_one.trans hp) hq])

/-- Positivity `0 < cosPQ p q x` on `(-piPQFinite p q / 2, piPQFinite p q / 2)`. -/
theorem cosPQ_pos_of_mem_Ioo {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Ioo (-(piPQFinite p q / 2)) (piPQFinite p q / 2)) : 0 < cosPQ p q x :=
  cosPQ_pos_of_abs_lt (zero_lt_one.trans hp) hq (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ abs_lt.mpr hx)

/-- Global continuity of `cosPQ p q` on `ℝ` for `1 < p` and `0 < q`. -/
theorem continuous_cosPQ {p q : ℝ} (hp : 1 < p) (hq : 0 < q) : Continuous (cosPQ p q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hrad : Continuous (fun t : ℝ ↦ (1 - |sinPQ p q t| ^ q) ^ (1 / p)) :=
    (continuous_const.sub ((continuous_sinPQ hp hq).abs.rpow_const fun _ ↦
      Or.inr hq.le)).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy (cos (π * x / piPQFinite p q)) 0 with hneg | hzero | hpos
  · refine hrad.continuousAt.neg.congr (EventuallyEq.symm ?_)
    filter_upwards [(by fun_prop : ContinuousAt (fun t ↦ cos (π * t / piPQFinite p q)) x)
      |>.eventually (gt_mem_nhds hneg)] with t ht
    rw [cosPQ_eq_sign_mul hp hq t]; simp only [ht.not_ge, ↓reduceIte, neg_mul, one_mul]; rfl
  · have hcosx : cosPQ p q x = 0 := by
      rw [cosPQ_eq_sign_mul hp hq x, abs_sinPQ_eq_one_of_cos_eq_zero hp hq hzero,
        one_rpow, sub_self, one_div, Real.zero_rpow (inv_pos.mpr hp0).ne', mul_zero]
    rw [ContinuousAt, hcosx, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ by rw [cosPQ_eq_sign_mul hp hq t, Real.norm_eq_abs]
                  exact (abs_sign_mul_one_sub hp hq t).le)
      (tendsto_one_sub_abs_sinPQ_rpow_zero hp hq hzero)
  · refine hrad.continuousAt.congr (EventuallyEq.symm ?_)
    filter_upwards [(by fun_prop : ContinuousAt (fun t ↦ cos (π * t / piPQFinite p q)) x)
      |>.eventually (lt_mem_nhds hpos)] with t ht
    rw [cosPQ_eq_sign_mul hp hq t]; simp only [ht.le, ↓reduceIte, one_mul]

/-- Global $C^1$ regularity of `sinPQ p q` on `ℝ` for `1 < p` and `0 < q`. -/
theorem contDiff_one_sinPQ {p q : ℝ} (hp : 1 < p) (hq : 0 < q) : ContDiff ℝ 1 (sinPQ p q) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_sinPQ hp hq x).differentiableAt, ?_⟩
  rw [show deriv (sinPQ p q) = cosPQ p q from funext fun x ↦ (hasDerivAt_sinPQ hp hq x).deriv]
  exact continuous_cosPQ hp hq

private lemma cos_eq_zero_of_cosPQ_eq_zero {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hcx : cosPQ p q x = 0) : cos (π * x / piPQFinite p q) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hT := piPQFinite_pos hp hq; by_contra hne
  have hu_abs : ((|((piPQFinite p q / π) * arcsin (sin (π * x / piPQFinite p q)))| : ℝ) : EReal) <
      piPQ p q / 2 :=
    coe_lt_piPQ_div_two_iff.mpr fun _ ↦ abs_lt.mpr (foldPeriod_mem_Ioo_of_cos_ne_zero hT hne)
  have hsin_lt : |sinPQ p q x| < 1 := by
    have h := abs_sinPQ_lt_one_of_abs_lt hp0 hq hu_abs
    rwa [sinPQ_of_one_lt q _ hp, foldPeriod_eq_self hT (foldPeriod_mem_Icc hT x),
      ← sinPQ_of_one_lt q x hp] at h
  have : |sinPQ p q x| ^ q < 1 := by simpa [one_rpow] using rpow_lt_rpow (abs_nonneg _) hsin_lt hq
  have hpyth := abs_sinPQ_rpow_add_abs_cosPQ_rpow hp hq x
  rw [hcx, abs_zero, Real.zero_rpow hp0.ne', add_zero] at hpyth; linarith

/-- Global half-linear ODE for `cosPQ p q` on `ℝ` for `1 < p`, `1 < q`. -/
theorem hasDerivAt_signedPower_cosPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun t ↦ signedPower p (cosPQ p q t))
      (-((p - 1) * q / p) * signedPower q (sinPQ p q x)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  have hT := piPQFinite_pos hp hq0
  have hpos_case : ∀ t, 0 < cosPQ p q t → HasDerivAt (fun s ↦ signedPower p (cosPQ p q s))
      (-((p - 1) * q / p) * signedPower q (sinPQ p q t)) t := fun t ht ↦ by
    have hq_pos : 0 < 1 - |sinPQ p q t| ^ q := by
      have := abs_sinPQ_rpow_add_abs_cosPQ_rpow hp hq0 t
      have : 0 < |cosPQ p q t| ^ p := rpow_pos_of_pos (abs_pos.mpr ht.ne') p; linarith
    have hev : (fun s ↦ signedPower p (cosPQ p q s)) =ᶠ[𝓝 t]
        fun s ↦ (1 - |sinPQ p q s| ^ q) ^ ((p - 1) / p) := by
      filter_upwards [(continuous_cosPQ hp hq0).continuousAt.eventually (lt_mem_nhds ht)] with s hs
      have hcs : |cosPQ p q s| ^ p = 1 - |sinPQ p q s| ^ q := by
        linarith [abs_sinPQ_rpow_add_abs_cosPQ_rpow hp hq0 s]
      rw [signedPower_of_nonneg hp hs.le, ← hcs, abs_of_pos hs, ← rpow_mul hs.le,
        mul_div_cancel₀ _ hp0.ne']
    have hq_deriv : HasDerivAt (fun s ↦ 1 - |sinPQ p q s| ^ q)
        (-(q * signedPower q (sinPQ p q t) * cosPQ p q t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_abs_rpow hq (sinPQ p q t)).comp t
        (hasDerivAt_sinPQ hp hq0 t))).congr_deriv (by ring)
    refine ((hasDerivAt_rpow_const (p := (p - 1) / p) (Or.inl hq_pos.ne')).comp t
      hq_deriv).congr_of_eventuallyEq hev |>.congr_deriv ?_
    have hq_eq : 1 - |sinPQ p q t| ^ q = cosPQ p q t ^ p := by
      have := abs_sinPQ_rpow_add_abs_cosPQ_rpow hp hq0 t; rw [abs_of_pos ht] at this; linarith
    rw [show (1 - |sinPQ p q t| ^ q) ^ ((p - 1) / p - 1) = (cosPQ p q t)⁻¹ by
      rw [hq_eq, ← rpow_mul ht.le, show p * ((p - 1) / p - 1) = -1 by field_simp [hp0.ne']; ring,
        rpow_neg_one]]
    field_simp [hp0.ne', ht.ne']
  have hne_case : ∀ t, cosPQ p q t ≠ 0 → HasDerivAt (fun s ↦ signedPower p (cosPQ p q s))
      (-((p - 1) * q / p) * signedPower q (sinPQ p q t)) t := fun t ht ↦ by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hpos' : 0 < cosPQ p q (t + piPQFinite p q) := by
        rw [cosPQ_add_piPQFinite hp hq0]; linarith
      have hev : (fun s ↦ signedPower p (cosPQ p q s)) =ᶠ[𝓝 t]
          fun s ↦ -signedPower p (cosPQ p q (s + piPQFinite p q)) := Eventually.of_forall fun s ↦ by
        dsimp only; rw [cosPQ_add_piPQFinite hp hq0, signedPower_neg, neg_neg]
      refine (((hpos_case (t + piPQFinite p q) hpos').comp t
          ((hasDerivAt_id t).add_const (piPQFinite p q))).neg.congr_of_eventuallyEq hev).congr_deriv
        (by rw [sinPQ_add_piPQFinite hp hq0, signedPower_neg]; simp)
    · exact hpos_case t hpos
  by_cases hcx : cosPQ p q x = 0
  · exact hasDerivAt_of_continuousAt_deriv (half_pos hT)
      ((continuous_signedPower hp).comp (continuous_cosPQ hp hq0))
      (fun t hpos hlt ↦ hne_case t fun hct ↦ cos_ne_zero_of_abs_sub_lt hT
        (cos_eq_zero_of_cosPQ_eq_zero hp hq0 hcx) hpos hlt
        (cos_eq_zero_of_cosPQ_eq_zero hp hq0 hct))
      (continuous_const.mul
        ((continuous_signedPower hq).comp (continuous_sinPQ hp hq0))).continuousAt
  · exact hne_case x hcx

private lemma abs_signedPower_conjExponent {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |signedPower p s| ^ conjExponent p = |s| ^ p := by
  rw [abs_signedPower hp, conjExponent, ← rpow_mul (abs_nonneg s),
    show (p - 1) * (p / (p - 1)) = p by field_simp [sub_ne_zero.mpr hp.ne']]

private lemma signedPower_conjExponent_signedPower {p : ℝ} (hp : 1 < p) (s : ℝ) :
    signedPower (conjExponent p) (signedPower p s) = s := by
  have hp' : 1 < conjExponent p := by rw [conjExponent, one_lt_div (sub_pos.mpr hp)]; linarith
  have hexp : (p - 1) * (conjExponent p - 1) = 1 := by
    rw [conjExponent]; field_simp [sub_ne_zero.mpr hp.ne']; ring
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : signedPower p s < 0 := by
      rw [signedPower_of_neg p hs]; exact neg_lt_zero.mpr (rpow_pos_of_pos (neg_pos.mpr hs) _)
    rw [signedPower_of_neg _ hneg, signedPower_of_neg p hs, neg_neg,
      ← rpow_mul (neg_pos.mpr hs).le, hexp, rpow_one, neg_neg]
  · simp
  · rw [signedPower_of_nonneg hp' ((signedPower_nonneg_iff p s).mpr hs.le),
      signedPower_of_nonneg hp hs.le, ← rpow_mul hs.le, hexp, rpow_one]

private lemma halfLinearODE_energy_eq_one {p q b : ℝ} {u u' : ℝ → ℝ} (hp : 1 < p) (hq : 1 < q)
    (hu0 : u 0 = 0) (hu'0 : u' 0 = 1) (hdu : ∀ x ∈ Ico 0 b, HasDerivAt u (u' x) x)
    (hdo : ∀ x ∈ Ico 0 b, HasDerivAt (fun t ↦ signedPower p (u' t))
      (-((p - 1) * q / p) * signedPower q (u x)) x) :
    ∀ x ∈ Ico 0 b, |u' x| ^ p + |u x| ^ q = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  have hp' : 1 < conjExponent p := by rw [conjExponent, one_lt_div (sub_pos.mpr hp)]; linarith
  let E : ℝ → ℝ := fun t ↦ |u' t| ^ p + |u t| ^ q
  have hE_deriv : ∀ t ∈ Ico 0 b, HasDerivAt E 0 t := fun t ht ↦ by
    have h1 := (hasDerivAt_abs_rpow hp' (signedPower p (u' t))).comp t (hdo t ht)
    have h1' : HasDerivAt (fun s ↦ |u' s| ^ p) (-(q * signedPower q (u t) * u' t)) t := by
      rw [show (fun s ↦ |u' s| ^ p) = fun s ↦ |signedPower p (u' s)| ^ conjExponent p from
        funext fun s ↦ (abs_signedPower_conjExponent hp (u' s)).symm]
      refine h1.congr_deriv ?_
      rw [signedPower_conjExponent_signedPower hp (u' t), conjExponent]
      field_simp [sub_ne_zero.mpr hp.ne', hp0.ne']
    exact (h1'.add ((hasDerivAt_abs_rpow hq (u t)).comp t (hdu t ht))).congr_deriv (by ring)
  intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [hu0, hu'0, Real.zero_rpow hq0.ne', Real.one_rpow]
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hx_pos
    (fun t ht ↦ (hE_deriv t ⟨ht.1, ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ hE_deriv t ⟨ht.1.le, ht.2.trans hx.2⟩
  have h0 : E 0 = 1 := by simp [E, hu0, hu'0, Real.zero_rpow hq0.ne', Real.one_rpow]
  linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hx_pos.ne')]

private lemma halfLinearODE_arcsinPQ_eq {p q c : ℝ} {u u' : ℝ → ℝ} (hp : 1 < p) (hq : 1 < q)
    (hc0 : 0 < c) (hu0 : u 0 = 0) (hdu : ∀ t ∈ Ico 0 c, HasDerivAt u (u' t) t)
    (hu_cont : ContinuousOn u (Icc 0 c)) (hu_Icc : ∀ t ∈ Icc 0 c, u t ∈ Icc (-1 : ℝ) 1)
    (hu_Ioo : ∀ t ∈ Ioo 0 c, u t ∈ Ioo (-1 : ℝ) 1) (hu'_pos : ∀ t ∈ Ioo 0 c, 0 < u' t)
    (hE : ∀ t ∈ Ioo 0 c, |u' t| ^ p + |u t| ^ q = 1) : arcsinPQ p q (u c) = c := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  have hdiff : ∀ t ∈ Ioo 0 c, HasDerivAt (fun s ↦ arcsinPQ p q (u s) - s) 0 t := fun t ht ↦ by
    have hu'_t := hu'_pos t ht
    have h1_eq : 1 - |u t| ^ q = u' t ^ p := by
      have := hE t ht; rw [abs_of_pos hu'_t] at this; linarith
    refine (((hasDerivAt_arcsinPQ p hq0 (hu_Ioo t ht)).comp t (hdu t ⟨ht.1.le, ht.2⟩)).sub
      (hasDerivAt_id t)).congr_deriv ?_
    rw [h1_eq, ← rpow_mul hu'_t.le, show p * (-(1 / p)) = -1 by field_simp [hp0.ne'],
      rpow_neg_one, inv_mul_cancel₀ hu'_t.ne', sub_self]
  obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun s ↦ arcsinPQ p q (u s) - s) (fun _ ↦ 0) hc0
    (((continuousOn_arcsinPQ_Icc hp hq0).comp hu_cont hu_Icc).sub continuousOn_id) hdiff
  have h0 : arcsinPQ p q (u 0) - 0 = 0 := by simp [hu0]
  linarith [(div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hc0.ne')]

private lemma halfLinearODE_deriv_pos {p q b : ℝ} {u u' : ℝ → ℝ} (hp : 1 < p) (hq : 1 < q)
    (hb : b ≤ piPQFinite p q / 2) (hu0 : u 0 = 0) (hu'0 : u' 0 = 1)
    (hdu : ∀ x ∈ Ico 0 b, HasDerivAt u (u' x) x)
    (hdo : ∀ x ∈ Ico 0 b, HasDerivAt (fun t ↦ signedPower p (u' t))
      (-((p - 1) * q / p) * signedPower q (u x)) x)
    (hE_one : ∀ x ∈ Ico 0 b, |u' x| ^ p + |u x| ^ q = 1) : ∀ x ∈ Ico 0 b, 0 < u' x := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  have hp' : 1 < conjExponent p := by rw [conjExponent, one_lt_div (sub_pos.mpr hp)]; linarith
  intro x₀ hx₀; by_contra hx₀_le; push Not at hx₀_le
  have hu'_cont : ContinuousOn u' (Icc 0 x₀) := by
    rw [show u' = fun t ↦ signedPower (conjExponent p) (signedPower p (u' t)) from
      funext fun t ↦ (signedPower_conjExponent_signedPower hp (u' t)).symm]
    exact fun t ht ↦ ((continuous_signedPower hp').continuousAt.comp
      (hdo t ⟨ht.1, ht.2.trans_lt hx₀.2⟩).continuousAt).continuousWithinAt
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' hx₀.1 hu'_cont ⟨hx₀_le, by linarith [hu'0]⟩
  obtain ⟨c, hcS, hc_least⟩ := (isCompact_Icc.of_isClosed_subset
    (hu'_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    (fun _ h ↦ h.1)).exists_isLeast ⟨t₀, ht₀, ht₀_eq⟩
  have hc0 : 0 < c := by
    refine lt_of_le_of_ne hcS.1.1 ?_; rintro rfl; have : u' 0 = 0 := hcS.2; linarith [hu'0]
  have hu'_pos_c : ∀ t ∈ Ico 0 c, 0 < u' t := fun t ht ↦ by
    by_contra hle; push Not at hle
    have hne : u' t ≠ 0 := fun hz ↦ (hc_least ⟨⟨ht.1, ht.2.le.trans hcS.1.2⟩, hz⟩).not_gt ht.2
    obtain ⟨t', ht', ht'_eq⟩ := intermediate_value_Icc' ht.1
      (hu'_cont.mono (Icc_subset_Icc_right (ht.2.le.trans hcS.1.2)))
      ⟨(lt_of_le_of_ne hle hne).le, by linarith [hu'0]⟩
    linarith [hc_least ⟨⟨ht'.1, ht'.2.trans (ht.2.le.trans hcS.1.2)⟩, ht'_eq⟩, ht'.2, ht.2]
  have hu_cont_c : ContinuousOn u (Icc 0 c) := fun t ht ↦
    (hdu t ⟨ht.1, ht.2.trans_lt (lt_of_le_of_lt hcS.1.2 hx₀.2)⟩).continuousAt.continuousWithinAt
  have hu_mono : StrictMonoOn u (Icc 0 c) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 c) hu_cont_c fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hdu t ⟨ht.1.le, ht.2.trans (lt_of_le_of_lt hcS.1.2 hx₀.2)⟩).deriv]
      exact hu'_pos_c t ⟨ht.1.le, ht.2⟩
  have huc_pos : 0 < u c := by rw [← hu0]; exact hu_mono ⟨le_rfl, hc0.le⟩ ⟨hc0.le, le_rfl⟩ hc0
  have huc_eq : u c = 1 := by
    have hEc := hE_one c ⟨hcS.1.1, lt_of_le_of_lt hcS.1.2 hx₀.2⟩
    rw [hcS.2, abs_zero, Real.zero_rpow hp0.ne', zero_add, abs_of_pos huc_pos] at hEc
    exact (rpow_left_inj huc_pos.le zero_le_one hq0.ne').mp (by simpa [one_rpow] using hEc)
  have hu_Ioo : ∀ t ∈ Ioo 0 c, u t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦
    ⟨by have hpos : 0 < u t := by
          rw [← hu0]; exact hu_mono ⟨le_rfl, hc0.le⟩ (Ioo_subset_Icc_self ht) ht.1
        linarith,
     by rw [← huc_eq]; exact hu_mono (Ioo_subset_Icc_self ht) ⟨hc0.le, le_rfl⟩ ht.2⟩
  have hu_Icc : ∀ t ∈ Icc 0 c, u t ∈ Icc (-1 : ℝ) 1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt; · rw [hu0]; norm_num
    rcases eq_or_lt_of_le ht.2 with rfl | hlt; · rw [huc_eq]; norm_num
    exact Ioo_subset_Icc_self (hu_Ioo t ⟨hgt, hlt⟩)
  have harc := halfLinearODE_arcsinPQ_eq hp hq hc0 hu0
    (fun t ht ↦ hdu t ⟨ht.1, ht.2.trans (lt_of_le_of_lt hcS.1.2 hx₀.2)⟩) hu_cont_c hu_Icc hu_Ioo
    (fun t ht ↦ hu'_pos_c t ⟨ht.1.le, ht.2⟩)
    (fun t ht ↦ hE_one t ⟨ht.1.le, ht.2.trans (lt_of_le_of_lt hcS.1.2 hx₀.2)⟩)
  rw [huc_eq, arcsinPQ_one hp hq0] at harc; linarith [hcS.1.2, hx₀.2]

/-- Uniqueness for the half-linear IVP on `[0, b) ⊆ [0, π_{p,q}/2)` for `1 < p` and `1 < q`. -/
theorem eq_sinPQ_of_halfLinearODE {p q b : ℝ} {u u' : ℝ → ℝ} (hp : 1 < p) (hq : 1 < q)
    (hb : b ≤ piPQFinite p q / 2) (hu0 : u 0 = 0) (hu'0 : u' 0 = 1)
    (hdu : ∀ x ∈ Ico 0 b, HasDerivAt u (u' x) x)
    (hdo : ∀ x ∈ Ico 0 b, HasDerivAt (fun t ↦ signedPower p (u' t))
      (-((p - 1) * q / p) * signedPower q (u x)) x) : ∀ x ∈ Ico 0 b, u x = sinPQ p q x := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  have hE_one := halfLinearODE_energy_eq_one hp hq hu0 hu'0 hdu hdo
  have hu'_pos := halfLinearODE_deriv_pos hp hq hb hu0 hu'0 hdu hdo hE_one
  intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | hx_pos; · rw [hu0, sinPQ_zero hp0 hq0]
  have hu_Ioo : ∀ t ∈ Icc 0 x, u t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    have ht_b : t ∈ Ico 0 b := ⟨ht.1, ht.2.trans_lt hx.2⟩
    have : 0 < |u' t| ^ p := rpow_pos_of_pos (abs_pos.mpr (hu'_pos t ht_b).ne') p
    have : |u t| ^ q < 1 := by linarith [hE_one t ht_b]
    refine abs_lt.mp ?_; by_contra hge; push Not at hge; linarith [one_le_rpow hge hq0.le]
  have harc := halfLinearODE_arcsinPQ_eq hp hq hx_pos hu0
    (fun t ht ↦ hdu t ⟨ht.1, ht.2.trans hx.2⟩)
    (fun t ht ↦ (hdu t ⟨ht.1, ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ Ioo_subset_Icc_self (hu_Ioo t ht)) (fun t ht ↦ hu_Ioo t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hu'_pos t ⟨ht.1.le, ht.2.trans hx.2⟩)
    (fun t ht ↦ hE_one t ⟨ht.1.le, ht.2.trans hx.2⟩)
  exact (sinPQ_arcsinPQ_of_one_lt hp hq0
    (Ioo_subset_Icc_self (hu_Ioo x ⟨hx.1, le_rfl⟩))).symm.trans (congrArg _ harc)

/-! ### Specializations at `(p, p)`, `(2, 2)`, and `(1, 2)` -/

/-- Diagonal specialization `sinPQ p p x = sinP p x` for `1 < p`. -/
theorem sinPQ_self_eq_sinP {p : ℝ} (hp : 1 < p) (x : ℝ) : sinPQ p p x = sinP p x := by
  rw [sinPQ_of_one_lt p x hp, sinP_def, piPQFinite_self_eq_piP p,
    show arcsinPQ p p = arcsinP p from funext (arcsinPQ_self_eq_arcsinP p)]

/-- Diagonal specialization `cosPQ p p x = cosP p x` for `1 < p`. -/
theorem cosPQ_self_eq_cosP {p : ℝ} (hp : 1 < p) (x : ℝ) : cosPQ p p x = cosP p x := by
  rw [cosPQ_def, cosP_def, show sinPQ p p = sinP p from funext (sinPQ_self_eq_sinP hp)]

@[simp, grind =]
theorem sinPQ_two_two (x : ℝ) : sinPQ 2 2 x = sin x := by
  rw [sinPQ_self_eq_sinP one_lt_two, sinP_two]

@[simp, grind =]
theorem cosPQ_two_two (x : ℝ) : cosPQ 2 2 x = cos x := by
  rw [cosPQ_self_eq_cosP one_lt_two, cosP_two]

/-- Hyperbolic-tangent specialization `sinPQ 1 2 x = tanh x`. -/
theorem sinPQ_one_two (x : ℝ) : sinPQ 1 2 x = tanh x := by
  have hmem : tanh x ∈ Ioo (-1 : ℝ) 1 := ⟨neg_one_lt_tanh x, tanh_lt_one x⟩
  simpa [arcsinPQ_one_two hmem, artanh_tanh] using
    sinPQ_arcsinPQ_of_abs_lt (p := 1) (q := 2) zero_lt_one zero_lt_two hmem

/-- Hyperbolic-secant-squared specialization `cosPQ 1 2 x = 1 / cosh x ^ 2`. -/
theorem cosPQ_one_two (x : ℝ) : cosPQ 1 2 x = 1 / cosh x ^ 2 := by
  rw [cosPQ_def, show sinPQ 1 2 = tanh from funext sinPQ_one_two, (hasDerivAt_tanh x).deriv]

end GeneralizedTrig

end
