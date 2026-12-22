module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.Wright

import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic

/-!
# Two-Parameter Wright and Mainardi Special Functions

Develops the classical two-parameter Wright function
$$W_{\lambda, \mu}(z) = \sum_{n=0}^{\infty} \frac{z^n}{n!\,\Gamma(\lambda n + \mu)}$$
for all real slope parameters $\lambda > -1$ (including the negative-order strip $-1 < \lambda < 0$)
and Mainardi's auxiliary function $M_\beta(z) = W_{-\beta, 1 - \beta}(-z)$ for $\beta < 1$:
origin and zero-slope reductions, compatibility with the integer-order Wright seed $W_m$,
Euler-reflection and factorial-growth absolute convergence on $\mathbb{C}$ and $\mathbb{R}$, entire
holomorphy and $C^\infty$ smoothness, parameter continuity and the $\beta \to 0$ exponential limit,
termwise derivatives, the three-term parameter recurrence, critical divergence at $\lambda = -1$,
and closed-form evaluations of $M_0$, $M_{1/2}$, and $M_{1/3}$.

## Main declarations

* `Complex.wright`, `Real.wright`, `Complex.ofReal_wright`, `Complex.wright_zero`,
  `Real.wright_zero`, `Complex.wright_zero_lam`, `Real.wright_zero_lam`,
  `Real.wright_natCast_zero_eq_wrightSeed`: complex and real two-parameter Wright functions,
  coercion compatibility, origin evaluations, and $\lambda = 0$ and integer-seed reductions.
* `Complex.summable_norm_wright_term`, `Complex.hasSum_wright`, `Real.summable_norm_wright_term`,
  `Real.hasSum_wright`, `Complex.analyticOnNhd_wright`, `Complex.differentiable_wright`,
  `Real.analyticOnNhd_wright`, `Real.contDiff_wright`, `Real.continuous_wright`: absolute
  convergence, entire holomorphy on $\mathbb{C}$, and real analyticity and $C^\infty$-smoothness on
  $\mathbb{R}$ for $\lambda > -1$.
* `Real.continuous_wright_mu`, `Real.continuousOn_mainardi_param`,
  `Real.tendsto_mainardi_nhds_zero`: continuity in the shift parameter $\mu$ and locally uniform
  parameter continuity of $M_\beta(x)$ on $(-\infty, 1)$ with limit $e^{-x}$ as $\beta \to 0$.
* `Complex.hasDerivAt_wright`, `Real.hasDerivAt_wright`, `Complex.wright_recurrence`,
  `Real.wright_recurrence`, `Real.wright_neg_zero_eq_mul_mainardi`: termwise differentiation
  $W_{\lambda, \mu}'(z) = W_{\lambda, \lambda + \mu}(z)$ and three-term parameter recurrence
  $\lambda z W_{\lambda, \lambda + \mu}(z) + (\mu - 1) W_{\lambda, \mu}(z) =
  W_{\lambda, \mu - 1}(z)$.
* `Complex.mainardi`, `Real.mainardi`, `Complex.ofReal_mainardi`, `Complex.mainardi_zero`,
  `Real.mainardi_zero`, `Complex.mainardi_zero_param`, `Real.mainardi_zero_param`,
  `Complex.analyticOnNhd_mainardi`, `Real.contDiff_mainardi`, `Complex.mainardi_one_half`,
  `Real.mainardi_one_half`, `Real.mainardi_one_third`: Mainardi $M$-Wright functions, regularity for
  $\beta < 1$, and closed-form evaluations at $\beta \in \{0, 1/2, 1/3\}$.
* `Real.not_summable_wright_term_neg_one`: divergence counterexample at the critical slope
  $\lambda = -1$.

## References

* José Luís da Silva, Mohamed Erraoui, *Identification of the residual term in multiplicative
  self-decomposition using Fox $H$-functions*, arXiv:2507.23467 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff ENNReal Nat Real Topology

namespace Complex

/-! ### Complex Two-Parameter Wright and Mainardi Definitions -/

/-- Two-parameter complex Wright function
$W_{\lambda, \mu}(z) = \sum_{n=0}^{\infty} \frac{z^n}{n!\,\Gamma(\lambda n + \mu)}$. -/
def wright (lam : ℝ) (μ z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((n.factorial : ℂ) * Complex.Gamma ((lam : ℂ) * n + μ))

/-- Definitional unfolding of `Complex.wright`. -/
lemma wright_def (lam : ℝ) (μ z : ℂ) : wright lam μ z =
    ∑' n : ℕ, z ^ n / ((n.factorial : ℂ) * Complex.Gamma ((lam : ℂ) * n + μ)) := rfl

/-- Origin value $W_{\lambda, \mu}(0) = \Gamma(\mu)^{-1}$. -/
@[simp, grind =]
theorem wright_zero (lam : ℝ) (μ : ℂ) : wright lam μ 0 = (Complex.Gamma μ)⁻¹ := by
  rw [wright_def, tsum_eq_single 0]; · simp [one_div]
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- Zero-slope reduction $W_{0, \mu}(z) = \mathrm{e}^z / \Gamma(\mu)$. -/
theorem wright_zero_lam (μ z : ℂ) : wright 0 μ z = Complex.exp z / Complex.Gamma μ := by
  rw [wright_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, div_eq_mul_inv,
    ← tsum_mul_right]
  congr 1; ext n; rw [ofReal_zero, zero_mul, zero_add]; ring

/-- Complex Mainardi $M$-Wright function $M_\beta(z) = W_{-\beta, 1 - \beta}(-z)$. -/
def mainardi (β : ℝ) (z : ℂ) : ℂ := wright (-β) (1 - (β : ℂ)) (-z)

/-- Definitional unfolding of `Complex.mainardi`. -/
lemma mainardi_def (β : ℝ) (z : ℂ) : mainardi β z = wright (-β) (1 - (β : ℂ)) (-z) := rfl

/-- Origin value $M_\beta(0) = \Gamma(1 - \beta)^{-1}$. -/
@[simp, grind =]
theorem mainardi_zero (β : ℝ) : mainardi β 0 = (Complex.Gamma (1 - (β : ℂ)))⁻¹ := by
  rw [mainardi_def, neg_zero, wright_zero]

/-- Exponential reduction $M_0(z) = \mathrm{e}^{-z}$. -/
@[simp] theorem mainardi_zero_param (z : ℂ) : mainardi 0 z = Complex.exp (-z) := by
  rw [mainardi_def, neg_zero, ofReal_zero, sub_zero, wright_zero_lam, Complex.Gamma_one, div_one]

end Complex

namespace Real

/-! ### Real Two-Parameter Wright and Mainardi Definitions -/

/-- Two-parameter real Wright function
$W_{\lambda, \mu}(x) = \sum_{n=0}^{\infty} \frac{x^n}{n!\,\Gamma(\lambda n + \mu)}$. -/
def wright (lam μ x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / ((n.factorial : ℝ) * Real.Gamma (lam * n + μ))

/-- Definitional unfolding of `Real.wright`. -/
lemma wright_def (lam μ x : ℝ) :
    wright lam μ x = ∑' n : ℕ, x ^ n / ((n.factorial : ℝ) * Real.Gamma (lam * n + μ)) := rfl

/-- Origin value $W_{\lambda, \mu}(0) = \Gamma(\mu)^{-1}$ on $\mathbb{R}$. -/
@[simp, grind =]
theorem wright_zero (lam μ : ℝ) : wright lam μ 0 = (Real.Gamma μ)⁻¹ := by
  rw [wright_def, tsum_eq_single 0]; · simp [one_div]
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- Zero-slope reduction $W_{0, \mu}(x) = \mathrm{e}^x / \Gamma(\mu)$ on $\mathbb{R}$. -/
theorem wright_zero_lam (μ x : ℝ) : wright 0 μ x = Real.exp x / Real.Gamma μ := by
  rw [wright_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, div_eq_mul_inv,
    ← tsum_mul_right]
  congr 1; ext n; rw [zero_mul, zero_add]; ring

/-- Compatibility of `Real.wright` with the zero-anchored integer-order seed `Real.wrightSeed`:
$W_{m, 0}(x) = W_m(x)$ for every $m \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem wright_natCast_zero_eq_wrightSeed (m : ℕ) (x : ℝ) :
    wright (m : ℝ) 0 x = wrightSeed m x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [wright_def, wrightSeed_def, Real.Gamma_zero]
  · have hcast (j : ℕ) : (m : ℝ) * ((j + 1 : ℕ) : ℝ) + 0 = ((m * (j + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have hs : Summable fun n : ℕ ↦ x ^ n / ((n ! : ℝ) * Real.Gamma ((m : ℝ) * n + 0)) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_wrightSeed_term hm x).congr fun j ↦ by rw [hcast]
    rw [wright_def, hs.tsum_eq_zero_add, wrightSeed_def]; simp [Real.Gamma_zero]

/-- Real Mainardi $M$-Wright function $M_\beta(x) = W_{-\beta, 1 - \beta}(-x)$. -/
def mainardi (β x : ℝ) : ℝ := wright (-β) (1 - β) (-x)

/-- Definitional unfolding of `Real.mainardi`. -/
lemma mainardi_def (β x : ℝ) : mainardi β x = wright (-β) (1 - β) (-x) := rfl

/-- Origin value $M_\beta(0) = \Gamma(1 - \beta)^{-1}$ on $\mathbb{R}$. -/
@[simp, grind =]
theorem mainardi_zero (β : ℝ) : mainardi β 0 = (Real.Gamma (1 - β))⁻¹ := by
  rw [mainardi_def, neg_zero, wright_zero]

/-- Exponential reduction $M_0(x) = \mathrm{e}^{-x}$ on $\mathbb{R}$. -/
@[simp] theorem mainardi_zero_param (x : ℝ) : mainardi 0 x = Real.exp (-x) := by
  rw [mainardi_def, neg_zero, sub_zero, wright_zero_lam, Real.Gamma_one, div_one]

end Real

namespace Complex

/-! ### Coercion Bridges and Unconditional Reciprocal Reflection -/

private lemma ofReal_wright_term (lam μ x : ℝ) (n : ℕ) :
    ((x ^ n / ((n.factorial : ℝ) * Real.Gamma (lam * n + μ)) : ℝ) : ℂ) =
      (x : ℂ) ^ n / ((n.factorial : ℂ) * Complex.Gamma ((lam : ℂ) * n + (μ : ℂ))) := by
  have hG : (Real.Gamma (lam * n + μ) : ℂ) = Complex.Gamma ((lam : ℂ) * n + (μ : ℂ)) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [ofReal_div, ofReal_pow, ofReal_mul, ofReal_natCast, hG]

/-- Real coercion identity `(Real.wright lam μ x : ℂ) = Complex.wright lam μ x`. -/
@[simp, norm_cast]
theorem ofReal_wright (lam μ x : ℝ) :
    ((Real.wright lam μ x : ℝ) : ℂ) = wright lam (μ : ℂ) (x : ℂ) := by
  rw [Real.wright_def, wright_def, Complex.ofReal_tsum]
  exact congrArg tsum (funext (ofReal_wright_term lam μ x))

/-- Real coercion identity `(Real.mainardi β x : ℂ) = Complex.mainardi β x`. -/
@[simp, norm_cast]
theorem ofReal_mainardi (β x : ℝ) :
    ((Real.mainardi β x : ℝ) : ℂ) = mainardi β (x : ℂ) := by
  rw [Real.mainardi_def, mainardi_def, ofReal_wright, ofReal_sub, ofReal_one, ofReal_neg]

/-- Unconditional reciprocal Euler reflection on `0 < (1 - w).re`:
`(Γ(w))⁻¹ = (sin(π w) / π) Γ(1 - w)`, valid both away from and at the nonpositive integer poles
of `Γ`. -/
private lemma inv_Gamma_eq_sin_div_pi_mul_Gamma_one_sub {w : ℂ} (hw : 0 < (1 - w).re) :
    (Complex.Gamma w)⁻¹ = Complex.sin (Real.pi * w) / Real.pi * Complex.Gamma (1 - w) := by
  by_cases hGw : Complex.Gamma w = 0
  · obtain ⟨m, rfl⟩ := (Complex.Gamma_eq_zero_iff w).mp hGw
    have hsin : Complex.sin ((Real.pi : ℂ) * -(m : ℂ)) = 0 := by
      rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
    rw [hGw, inv_zero, hsin, zero_div, zero_mul]
  · have hG1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
    have hrefl := Complex.Gamma_mul_Gamma_one_sub w
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero] at hrefl
      exact mul_ne_zero hGw hG1 hrefl
    rw [eq_div_iff hsin] at hrefl
    field_simp [hGw, hpi]
    linear_combination -hrefl

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp [le_abs_self])
  have h2 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp [neg_le_abs])
  linarith [norm_sub_le (Complex.exp (-w * I)) (Complex.exp (w * I))]

end Complex

/-! ### Factorial-Dominated Gamma Growth for `0 < α < 1` and Entire Convergence -/

private lemma factorial_mul_pow_le_add_factorial (k d : ℕ) : k ! * k ^ d ≤ (k + d) ! := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, Nat.add_succ, Nat.factorial_succ, mul_comm (k + d + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- For `0 < α < 1`, `b : ℝ`, and `R ≥ 0`, `∑' n, R ^ n * |Real.Gamma (α * n + b)| / n!` converges,
because `α * n + b` grows strictly sublinearly relative to `n`. -/
private lemma summable_pow_mul_abs_Gamma_div_factorial {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (b : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ n * |Real.Gamma (α * n + b)| / (n.factorial : ℝ) := by
  obtain ⟨q, hq_gt⟩ := exists_nat_gt (2 / (1 - α))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < q := lt_trans (by positivity) hq_gt
    exact_mod_cast this
  have hq_re : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hαq : α + 1 / (q : ℝ) < 1 := by
    have h1 : 2 < (q : ℝ) * (1 - α) := (div_lt_iff₀ h1α).mp hq_gt
    have h2 : 2 / (q : ℝ) < 1 - α := (div_lt_iff₀ hq_re).mpr (by linarith)
    linarith [show 1 / (q : ℝ) ≤ 2 / (q : ℝ) by gcongr; norm_num]
  let B : ℕ := ⌈2 * R + 2⌉₊
  have hB_ge : 2 * R + 2 ≤ (B : ℝ) := Nat.le_ceil _
  have hB1 : 1 ≤ B := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ B)
  let M : ℕ := B ^ q
  have hlin1 : Tendsto (fun n : ℕ ↦ α * (n : ℝ) + b) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop' hα0).atTop_add tendsto_const_nhds
  have hlin2 : Tendsto (fun n : ℕ ↦ (1 - (α + 1 / (q : ℝ))) * (n : ℝ) - (b + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop' (sub_pos.mpr hαq)).atTop_add tendsto_const_nhds
  have hev : ∀ᶠ n : ℕ in atTop,
      R ^ n * |Real.Gamma (α * n + b)| / (n ! : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
    filter_upwards [hlin1.eventually_ge_atTop 2, hlin1.eventually_ge_atTop (M : ℝ),
      hlin2.eventually_ge_atTop 0] with n hn2 hnM hgap
    let k : ℕ := ⌊α * (n : ℝ) + b⌋₊
    have hk_ge : M ≤ k := Nat.le_floor hnM
    have hk_le_real : (k : ℝ) ≤ α * (n : ℝ) + b := Nat.floor_le (by linarith)
    have hkn1_real : α * (n : ℝ) + b ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hdiv_le : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_re, mul_comm]; exact_mod_cast Nat.mul_div_le n q
    have hexp : (1 - (α + 1 / (q : ℝ))) * (n : ℝ) =
        (n : ℝ) - α * (n : ℝ) - (n : ℝ) / (q : ℝ) := by ring
    have hk_sum_le : k + (n / q + 1) ≤ n := by
      have hreal : ((k + (n / q + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast hreal
    have hk_le_n : k ≤ n := Nat.le_of_add_right_le hk_sum_le
    have hsub_ge : n / q + 1 ≤ n - k := Nat.le_sub_of_add_le' hk_sum_le
    have hB_pow : B ^ n ≤ k ^ (n - k) :=
      (Nat.pow_le_pow_right hB1 (Nat.lt_mul_div_succ n hq_pos).le).trans <|
        (pow_mul B q (n / q + 1)).symm ▸ (Nat.pow_le_pow_left hk_ge _).trans
          (Nat.pow_le_pow_right (le_trans (Nat.one_le_pow q B hB1) hk_ge) hsub_ge)
    have hfac_bound : (k ! : ℝ) * (B : ℝ) ^ n ≤ (n ! : ℝ) := by
      have hnat : k ! * B ^ n ≤ n ! := (Nat.mul_le_mul_left (k !) hB_pow).trans <|
        (factorial_mul_pow_le_add_factorial k (n - k)).trans_eq
          (congrArg Nat.factorial (Nat.add_sub_of_le hk_le_n))
      exact_mod_cast hnat
    have hG_pos : 0 < Real.Gamma (α * (n : ℝ) + b) := Real.Gamma_pos_of_pos (by linarith)
    have hG_le : Real.Gamma (α * (n : ℝ) + b) ≤ (k ! : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial k]
      exact Real.Gamma_strictMonoOn_Ici.monotoneOn
        (mem_Ici.mpr hn2) (mem_Ici.mpr (by linarith)) hkn1_real
    rw [abs_of_pos hG_pos, div_le_iff₀ (by positivity)]
    have hRB : R ≤ (1 / 2 : ℝ) * (B : ℝ) := by linarith
    calc R ^ n * Real.Gamma (α * (n : ℝ) + b)
        ≤ ((1 / 2 : ℝ) * (B : ℝ)) ^ n * (k ! : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ hR hRB n) hG_le hG_pos.le (by positivity)
      _ = (1 / 2 : ℝ) ^ n * ((k ! : ℝ) * (B : ℝ) ^ n) := by rw [mul_pow]; ring
      _ ≤ (1 / 2 : ℝ) ^ n * (n ! : ℝ) := mul_le_mul_of_nonneg_left hfac_bound (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ hN (m + N) (Nat.le_add_left N m))
    (summable_geometric_two.comp_injective (add_left_injective N))

namespace Complex

/-- For every $\lambda > -1$ and $\mu, z \in \mathbb{C}$, the general term of `Complex.wright` is
norm-summable. -/
theorem summable_norm_wright_term {lam : ℝ} (hlam : -1 < lam) (μ z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n / ((n.factorial : ℂ) * Complex.Gamma ((lam : ℂ) * n + μ))‖ := by
  rcases lt_trichotomy 0 lam with hpos | rfl | hneg
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_pow_div_norm_Gamma (α := (lam : ℂ)) (by simpa using hpos) μ (norm_nonneg z))
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
    rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast]
    by_cases hG : ‖Complex.Gamma ((lam : ℂ) * n + μ)‖ = 0
    · simp [hG]
    · have hGp : 0 < ‖Complex.Gamma ((lam : ℂ) * n + μ)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG)
      calc ‖z‖ ^ n / ((n.factorial : ℝ) * ‖Complex.Gamma ((lam : ℂ) * n + μ)‖)
          ≤ ‖z‖ ^ n / (1 * ‖Complex.Gamma ((lam : ℂ) * n + μ)‖) := by gcongr
        _ = ‖z‖ ^ n / ‖Complex.Gamma ((lam : ℂ) * n + μ)‖ := by rw [one_mul]
  · refine ((Real.summable_pow_div_factorial ‖z‖).mul_right ‖(Complex.Gamma μ)⁻¹‖).congr fun n ↦ ?_
    rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, norm_inv, ofReal_zero, zero_mul,
      zero_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  · let α : ℝ := -lam
    have hα0 : 0 < α := neg_pos.mpr hneg
    have hα1 : α < 1 := by dsimp [α]; linarith
    let C : ℝ := Real.exp |(Real.pi * μ.im)| / Real.pi
    have hmaj : Summable fun n : ℕ ↦
        C * (‖z‖ ^ n * |Real.Gamma (α * n + (1 - μ.re))| / (n.factorial : ℝ)) :=
      (summable_pow_mul_abs_Gamma_div_factorial hα0 hα1 (1 - μ.re) (norm_nonneg z)).mul_left C
    have hre_pos : ∀ᶠ n : ℕ in atTop, 0 < α * (n : ℝ) + (1 - μ.re) :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop' hα0).atTop_add
        tendsto_const_nhds).eventually_gt_atTop 0
    obtain ⟨N, hN⟩ := eventually_atTop.mp hre_pos
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hmaj.comp_injective (add_left_injective N))
    let m : ℕ := k + N
    have hm_pos : 0 < α * (m : ℝ) + (1 - μ.re) := hN m (Nat.le_add_left N k)
    let w : ℂ := (lam : ℂ) * (m : ℂ) + μ
    have hw_one_sub : 1 - w = (α : ℂ) * (m : ℂ) + (1 - μ) := by dsimp [w, α]; push_cast; ring
    have hw_re : (1 - w).re = α * (m : ℝ) + (1 - μ.re) := by rw [hw_one_sub]; simp
    have hrefl := inv_Gamma_eq_sin_div_pi_mul_Gamma_one_sub (hw_re ▸ hm_pos)
    have hsin_im : ((Real.pi : ℂ) * w).im = Real.pi * μ.im := by dsimp [w]; simp
    have hsin_le : ‖Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)‖ ≤ C := by
      rw [norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
      exact div_le_div_of_nonneg_right (hsin_im ▸ norm_sin_le_exp_abs_im _) Real.pi_pos.le
    have hG_le : ‖Complex.Gamma (1 - w)‖ ≤ |Real.Gamma (α * (m : ℝ) + (1 - μ.re))| :=
      (Complex.norm_Gamma_le_Gamma_re (hw_re ▸ hm_pos)).trans (hw_re ▸ le_abs_self _)
    change ‖z ^ m / ((m.factorial : ℂ) * Complex.Gamma w)‖ ≤
      C * (‖z‖ ^ m * |Real.Gamma (α * (m : ℝ) + (1 - μ.re))| / (m.factorial : ℝ))
    rw [div_eq_mul_inv, mul_inv, mul_comm ((m.factorial : ℂ)⁻¹), ← mul_assoc, hrefl,
      norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    calc ‖z‖ ^ m * (‖Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)‖ * ‖Complex.Gamma (1 - w)‖) *
            ((m.factorial : ℝ)⁻¹)
        ≤ ‖z‖ ^ m * (C * |Real.Gamma (α * (m : ℝ) + (1 - μ.re))|) * ((m.factorial : ℝ)⁻¹) := by
          gcongr
      _ = C * (‖z‖ ^ m * |Real.Gamma (α * (m : ℝ) + (1 - μ.re))| / (m.factorial : ℝ)) := by
          rw [div_eq_mul_inv]; ring

/-- For $\lambda > -1$, the Wright power series sums to `Complex.wright lam μ z`. -/
theorem hasSum_wright {lam : ℝ} (hlam : -1 < lam) (μ z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n.factorial : ℂ) * Complex.Gamma ((lam : ℂ) * n + μ)))
      (wright lam μ z) :=
  (summable_norm_wright_term hlam μ z).of_norm.hasSum

/-- For $\lambda > -1$, `Complex.wright lam μ` is complex-analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_wright {lam : ℝ} (hlam : -1 < lam) (μ : ℂ) :
    AnalyticOnNhd ℂ (wright lam μ) Set.univ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
    ((n.factorial : ℂ) * Complex.Gamma ((lam : ℂ) * n + μ))⁻¹
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine (summable_norm_wright_term hlam μ (Complex.ofReal r.val)).congr fun n ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg r.val_nonneg, div_eq_mul_inv, mul_comm]; rfl
  have hp : HasFPowerSeriesOnBall (wright lam μ) p 0 ⊤ := by
    have h0 := p.hasFPowerSeriesOnBall (by simp [hrad])
    rw [hrad] at h0; refine h0.congr fun z _ ↦ ?_
    rw [FormalMultilinearSeries.sum, wright_def]; congr 1; ext n; dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_mul_inv, mul_comm]
  exact fun _ _ ↦ hp.analyticAt_of_mem (by simp)

/-- For $\lambda > -1$, `Complex.wright lam μ` is entire on $\mathbb{C}$. -/
theorem differentiable_wright {lam : ℝ} (hlam : -1 < lam) (μ : ℂ) :
    Differentiable ℂ (wright lam μ) :=
  fun z ↦ (analyticOnNhd_wright hlam μ z (mem_univ z)).differentiableAt

/-- For $\beta < 1$, `Complex.mainardi β` is complex-analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_mainardi {β : ℝ} (hβ : β < 1) :
    AnalyticOnNhd ℂ (mainardi β) Set.univ :=
  fun z _ ↦ (analyticOnNhd_wright (by linarith) (1 - (β : ℂ)) (-z) (mem_univ _)).comp
    analyticAt_id.neg

/-- For $\beta < 1$, `Complex.mainardi β` is entire on $\mathbb{C}$. -/
theorem differentiable_mainardi {β : ℝ} (hβ : β < 1) :
    Differentiable ℂ (mainardi β) :=
  fun z ↦ (analyticOnNhd_mainardi hβ z (mem_univ z)).differentiableAt

end Complex

namespace Real

/-! ### Real Entireness, Smoothness, and Parameter Continuity -/

/-- For $\lambda > -1$, the real Wright general term is norm-summable. -/
theorem summable_norm_wright_term {lam : ℝ} (hlam : -1 < lam) (μ x : ℝ) :
    Summable fun n : ℕ ↦ ‖x ^ n / ((n.factorial : ℝ) * Real.Gamma (lam * n + μ))‖ :=
  (Complex.summable_norm_wright_term hlam (μ : ℂ) (x : ℂ)).congr fun n ↦ by
    rw [← Complex.ofReal_wright_term, Complex.norm_real]

/-- For $\lambda > -1$, the real Wright series sums to `Real.wright lam μ x`. -/
theorem hasSum_wright {lam : ℝ} (hlam : -1 < lam) (μ x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / ((n.factorial : ℝ) * Real.Gamma (lam * n + μ)))
      (wright lam μ x) :=
  (summable_norm_wright_term hlam μ x).of_norm.hasSum

/-- For $\lambda > -1$, `Real.wright lam μ` is real-analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_wright {lam : ℝ} (hlam : -1 < lam) (μ : ℝ) :
    AnalyticOnNhd ℝ (wright lam μ) Set.univ := by
  refine analyticOnNhd_of_summable_norm_pow
    (a := fun n : ℕ ↦ ((n.factorial : ℝ) * Real.Gamma (lam * n + μ))⁻¹)
    (fun x ↦ ?_) (fun R hR ↦ ?_)
  · rw [wright_def]; congr 1; ext n; rw [div_eq_inv_mul]
  · refine (summable_norm_wright_term hlam μ R).congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hR, abs_inv, div_eq_inv_mul]

/-- For $\lambda > -1$, `Real.wright lam μ` is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_wright {lam : ℝ} (hlam : -1 < lam) (μ : ℝ) :
    ContDiff ℝ ∞ (wright lam μ) := (analyticOnNhd_wright hlam μ).contDiff

/-- For $\lambda > -1$, `Real.wright lam μ` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_wright {lam : ℝ} (hlam : -1 < lam) (μ : ℝ) :
    Continuous (wright lam μ) := (contDiff_wright hlam μ).continuous

/-- For $\beta < 1$, `Real.mainardi β` is real-analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_mainardi {β : ℝ} (hβ : β < 1) :
    AnalyticOnNhd ℝ (mainardi β) Set.univ :=
  fun x _ ↦ (analyticOnNhd_wright (by linarith) (1 - β) (-x) (mem_univ _)).comp analyticAt_id.neg

/-- For $\beta < 1$, `Real.mainardi β` is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_mainardi {β : ℝ} (hβ : β < 1) :
    ContDiff ℝ ∞ (mainardi β) := (analyticOnNhd_mainardi hβ).contDiff

/-- For $\beta < 1$, `Real.mainardi β` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_mainardi {β : ℝ} (hβ : β < 1) :
    Continuous (mainardi β) := (contDiff_mainardi hβ).continuous

private lemma inv_Gamma_real_eq_sin_div_pi_mul_Gamma_one_sub {w : ℝ} (hw : 0 < 1 - w) :
    (Real.Gamma w)⁻¹ = Real.sin (Real.pi * w) / Real.pi * Real.Gamma (1 - w) := by
  have hc := Complex.inv_Gamma_eq_sin_div_pi_mul_Gamma_one_sub (w := (w : ℂ)) (by simpa using hw)
  have h1 : Complex.Gamma (1 - (w : ℂ)) = (Real.Gamma (1 - w) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_inv, ← Complex.Gamma_ofReal, hc, h1]; push_cast; rfl

private lemma exists_abs_inv_Gamma_le_add_Gamma_of_one_sub_le :
    ∃ C ≥ 0, ∀ w M : ℝ, 1 - w ≤ M →
      |(Real.Gamma w)⁻¹| ≤ C + (if 2 ≤ M then Real.Gamma M else 0) := by
  obtain ⟨C₁, hC₁⟩ := Real.exists_abs_inv_Gamma_le (1 / 2)
  have hcontG : ContinuousOn Real.Gamma (Icc (1 / 2) 2) := fun s hs ↦
    (Real.differentiableAt_Gamma fun m hm ↦ by linarith [hs.1, Nat.cast_nonneg (α := ℝ) m])
      |>.continuousAt.continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontG
  let C : ℝ := max C₁ 0 + max C₂ 0
  refine ⟨C, by positivity, fun w M hwM ↦ ?_⟩
  have htail : 0 ≤ (if 2 ≤ M then Real.Gamma M else 0) := by
    split_ifs with hM
    · exact (Real.Gamma_pos_of_pos (by linarith)).le
    · exact le_rfl
  rcases le_or_gt (1 / 2) w with hw | hw
  · exact (hC₁ w hw).trans ((le_max_left _ _).trans (by dsimp [C]; linarith [le_max_right C₂ 0]))
  · have h1w_gt : 1 / 2 < 1 - w := by linarith
    have hrefl := inv_Gamma_real_eq_sin_div_pi_mul_Gamma_one_sub (by linarith : 0 < 1 - w)
    have hsin_le : |Real.sin (Real.pi * w) / Real.pi| ≤ 1 := by
      rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      exact (Real.abs_sin_le_one _).trans (by linarith [Real.two_le_pi])
    have habs_le : |(Real.Gamma w)⁻¹| ≤ |Real.Gamma (1 - w)| := by
      rw [hrefl, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hsin_le
    rcases le_or_gt (1 - w) 2 with hw2 | hw2
    · have hb : |Real.Gamma (1 - w)| ≤ C₂ := by
        simpa [Real.norm_eq_abs] using hC₂ (1 - w) ⟨h1w_gt.le, hw2⟩
      exact (habs_le.trans hb).trans
        ((le_max_left _ _).trans (by dsimp [C]; linarith [le_max_right C₁ 0]))
    · have hM2 : 2 ≤ M := by linarith
      have hG_pos : 0 < Real.Gamma (1 - w) := Real.Gamma_pos_of_pos (by linarith)
      have hmono : Real.Gamma (1 - w) ≤ Real.Gamma M :=
        Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr hw2.le) (mem_Ici.mpr hM2) hwM
      rw [ite_eq_left_iff.mpr fun h ↦ (h hM2).elim]
      rw [abs_of_pos hG_pos] at habs_le
      have hC0 : 0 ≤ C := by dsimp [C]; positivity
      linarith

private lemma summable_weierstrass_gamma_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (b R C : ℝ) (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦
      R ^ n / (n ! : ℝ) * (C + if 2 ≤ α * n + b then Real.Gamma (α * n + b) else 0) := by
  have hs1 : Summable fun n : ℕ ↦ R ^ n / (n ! : ℝ) * |C| :=
    (Real.summable_pow_div_factorial R).mul_right |C|
  have hs2 : Summable fun n : ℕ ↦ R ^ n * |Real.Gamma (α * n + b)| / (n ! : ℝ) :=
    summable_pow_mul_abs_Gamma_div_factorial hα0 hα1 b hR
  refine Summable.of_norm_bounded (hs1.add hs2) fun n ↦ ?_
  have hif_le : |if 2 ≤ α * (n : ℝ) + b then Real.Gamma (α * n + b) else 0| ≤
      |Real.Gamma (α * n + b)| := by split_ifs <;> simp
  have hsum_le : |C + if 2 ≤ α * (n : ℝ) + b then Real.Gamma (α * n + b) else 0| ≤
      |C| + |Real.Gamma (α * n + b)| := by
    linarith [abs_add_le C (if 2 ≤ α * (n : ℝ) + b then Real.Gamma (α * n + b) else 0)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hR n) (by positivity))]
  calc R ^ n / (n ! : ℝ) * |C + if 2 ≤ α * (n : ℝ) + b then Real.Gamma (α * n + b) else 0|
      ≤ R ^ n / (n ! : ℝ) * (|C| + |Real.Gamma (α * n + b)|) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = R ^ n / (n ! : ℝ) * |C| + R ^ n * |Real.Gamma (α * n + b)| / (n ! : ℝ) := by ring

/-- Continuity of `μ ↦ Real.wright lam μ x` on $\mathbb{R}$ for fixed $\lambda > -1$ and $x \in
\mathbb{R}$. -/
theorem continuous_wright_mu {lam : ℝ} (hlam : -1 < lam) (x : ℝ) :
    Continuous (fun μ : ℝ ↦ wright lam μ x) := by
  rw [continuous_iff_continuousAt]; intro μ₀
  obtain ⟨C, _, hC⟩ := exists_abs_inv_Gamma_le_add_Gamma_of_one_sub_le
  let α : ℝ := max (-lam) (1 / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hα1 : α < 1 := max_lt (by linarith) (by norm_num)
  have hc_on : ContinuousOn (fun μ : ℝ ↦ wright lam μ x) (Icc (μ₀ - 1) (μ₀ + 1)) := by
    have hfun : (fun μ : ℝ ↦ wright lam μ x) =
        fun μ : ℝ ↦ ∑' n : ℕ, x ^ n / (n ! : ℝ) * (Real.Gamma (lam * n + μ))⁻¹ := by
      ext μ; rw [wright_def]; congr 1; ext n; rw [div_eq_mul_inv, mul_inv]; ring
    rw [hfun]
    refine continuousOn_tsum
      (fun n ↦ (continuous_const.mul
        (Real.continuous_inv_Gamma.comp (continuous_const.add continuous_id))).continuousOn)
      (summable_weierstrass_gamma_bound hα0 hα1 (2 - μ₀) |x| C (abs_nonneg x))
      fun n μ hμ ↦ ?_
    have h1w : 1 - (lam * (n : ℝ) + μ) ≤ α * (n : ℝ) + (2 - μ₀) := by
      have hnl : -lam * (n : ℝ) ≤ α * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
      linarith [hμ.1]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hC _ _ h1w) (by positivity)
  exact hc_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Parameter continuity of `β ↦ Real.mainardi β x` on $(-\infty, 1)$ for fixed $x \in \mathbb{R}$.
-/
theorem continuousOn_mainardi_param (x : ℝ) :
    ContinuousOn (fun β : ℝ ↦ mainardi β x) (Iio 1) := by
  intro β₀ hβ₀
  rw [mem_Iio] at hβ₀
  let β₁ : ℝ := (β₀ + 1) / 2
  let α : ℝ := max β₁ (1 / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hα1 : α < 1 := max_lt (by dsimp [β₁]; linarith) (by norm_num)
  obtain ⟨C, _, hC⟩ := exists_abs_inv_Gamma_le_add_Gamma_of_one_sub_le
  have hc_iic : ContinuousOn (fun β : ℝ ↦ mainardi β x) (Iic β₁) := by
    have hfun : (fun β : ℝ ↦ mainardi β x) =
        fun β : ℝ ↦ ∑' n : ℕ, (-x) ^ n / (n ! : ℝ) * (Real.Gamma (-β * n + (1 - β)))⁻¹ := by
      ext β; rw [mainardi_def, wright_def]; congr 1; ext n; rw [div_eq_mul_inv, mul_inv]; ring
    rw [hfun]
    refine continuousOn_tsum
      (fun n ↦ (continuous_const.mul (Real.continuous_inv_Gamma.comp
        ((continuous_id.neg.mul continuous_const).add
          (continuous_const.sub continuous_id)))).continuousOn)
      (summable_weierstrass_gamma_bound hα0 hα1 α |x| C (abs_nonneg x))
      fun n β hβ ↦ ?_
    have hβα : β ≤ α := (mem_Iic.mp hβ).trans (le_max_left _ _)
    have h1w : 1 - (-β * (n : ℝ) + (1 - β)) ≤ α * (n : ℝ) + α := by
      have hmul : β * ((n : ℝ) + 1) ≤ α * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hβα (by positivity)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hC _ _ h1w) (by positivity)
  exact (hc_iic.continuousAt (Iic_mem_nhds (by dsimp [β₁]; linarith))).continuousWithinAt

/-- Exponential limit $\lim_{\beta \to 0} M_\beta(x) = \mathrm{e}^{-x}$ for every $x \in
\mathbb{R}$. -/
theorem tendsto_mainardi_nhds_zero (x : ℝ) :
    Tendsto (fun β : ℝ ↦ mainardi β x) (𝓝 0) (𝓝 (Real.exp (-x))) := by
  have hc := (continuousOn_mainardi_param x).continuousAt (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  simpa [mainardi_zero_param] using hc.tendsto

end Real

namespace Complex

/-! ### Termwise Derivatives and Three-Term Parameter Recurrence -/

/-- Termwise complex derivative of `Complex.wright`: for $\lambda > -1$,
$\frac{\mathrm{d}}{\mathrm{d}z} W_{\lambda, \mu}(z) = W_{\lambda, \lambda + \mu}(z)$. -/
theorem hasDerivAt_wright {lam : ℝ} (hlam : -1 < lam) (μ z : ℂ) :
    HasDerivAt (wright lam μ) (wright lam ((lam : ℂ) + μ) z) z := by
  let R : ℝ := ‖z‖ + 1
  let c : ℕ → ℂ := fun n ↦ ((n.factorial : ℂ) * Complex.Gamma ((lam : ℂ) * n + μ))⁻¹
  have hmaj : Summable fun n : ℕ ↦ ‖c n * (R : ℂ) ^ n‖ := by
    refine (summable_norm_wright_term hlam μ (R : ℂ)).congr fun n ↦ ?_
    dsimp [c]; rw [div_eq_inv_mul]
  have hd := hasSum_deriv_of_summable_norm hmaj
    (F := fun n w ↦ c n * w ^ n) (U := Metric.ball 0 R)
    (fun n ↦ ((differentiable_pow n).const_mul (c n)).differentiableOn) Metric.isOpen_ball
    (fun n w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      gcongr)
    (z := z) (by simp [R])
  have hfun : wright lam μ = fun w ↦ ∑' n : ℕ, c n * w ^ n := by
    ext w; rw [wright_def]; congr 1; ext n; dsimp [c]; rw [div_eq_inv_mul]
  have hsum : HasSum (fun n : ℕ ↦ deriv (fun w ↦ c n * w ^ n) z)
      (wright lam ((lam : ℂ) + μ) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one, deriv_const, sub_zero]
    refine (hasSum_wright hlam ((lam : ℂ) + μ) z).congr_fun fun n ↦ ?_
    have hd_n : deriv (fun w : ℂ ↦ c (n + 1) * w ^ (n + 1)) z =
        c (n + 1) * (((n + 1 : ℕ) : ℂ) * z ^ n) := by simp
    rw [hd_n]; dsimp only [c]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul,
      show (lam : ℂ) * ((n + 1 : ℕ) : ℂ) + μ = (lam : ℂ) * (n : ℂ) + ((lam : ℂ) + μ) by
        push_cast; ring]
    field_simp [hfac, hn1]
  rw [← hfun] at hd
  rw [← hd.unique hsum]
  exact (differentiable_wright hlam μ z).hasDerivAt

/-- Pointwise complex derivative $\frac{\mathrm{d}}{\mathrm{d}z} W_{\lambda, \mu}(z) =
W_{\lambda, \lambda + \mu}(z)$ for $\lambda > -1$. -/
theorem deriv_wright {lam : ℝ} (hlam : -1 < lam) (μ z : ℂ) :
    deriv (wright lam μ) z = wright lam ((lam : ℂ) + μ) z :=
  (hasDerivAt_wright hlam μ z).deriv

/-- Three-term parameter recurrence for `Complex.wright` ($\lambda > -1$):
$\lambda z W_{\lambda, \lambda + \mu}(z) + (\mu - 1) W_{\lambda, \mu}(z) =
W_{\lambda, \mu - 1}(z)$. -/
theorem wright_recurrence {lam : ℝ} (hlam : -1 < lam) (μ z : ℂ) :
    (lam : ℂ) * z * wright lam ((lam : ℂ) + μ) z + (μ - 1) * wright lam μ z =
      wright lam (μ - 1) z := by
  have hs₁ := (summable_norm_wright_term hlam ((lam : ℂ) + μ) z).of_norm
  have hs₂ := (summable_norm_wright_term hlam μ z).of_norm
  have hs₃ := (summable_norm_wright_term hlam (μ - 1) z).of_norm
  rw [wright_def, wright_def, hs₂.tsum_eq_zero_add, wright_def, hs₃.tsum_eq_zero_add]
  have h0 : (μ - 1) * (z ^ 0 / (((0 : ℕ) ! : ℂ) * Complex.Gamma ((lam : ℂ) * (0 : ℕ) + μ))) =
      z ^ 0 / (((0 : ℕ) ! : ℂ) * Complex.Gamma ((lam : ℂ) * (0 : ℕ) + (μ - 1))) := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero,
      zero_add]
    simpa [sub_add_cancel] using
      (Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (μ - 1)).symm
  have htail₁ : Summable fun n : ℕ ↦ ((lam : ℂ) * z) *
      (z ^ n / ((n.factorial : ℂ) * Complex.Gamma ((lam : ℂ) * (n : ℂ) + ((lam : ℂ) + μ)))) :=
    hs₁.mul_left ((lam : ℂ) * z)
  have htail₂ : Summable fun n : ℕ ↦ (μ - 1) *
      (z ^ (n + 1) / (((n + 1).factorial : ℂ) *
        Complex.Gamma ((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + μ))) :=
    (hs₂.comp_injective (add_left_injective 1)).mul_left (μ - 1)
  rw [mul_add, h0, ← tsum_mul_left, ← tsum_mul_left, add_left_comm, ← htail₁.tsum_add htail₂]
  congr 2; ext n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
    ((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + (μ - 1))
  rw [show (lam : ℂ) * ((n + 1 : ℕ) : ℂ) + (μ - 1) + 1 =
      (lam : ℂ) * ((n + 1 : ℕ) : ℂ) + μ by ring] at hG
  have hG' : ((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + (μ - 1)) /
      Complex.Gamma ((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + μ) =
      1 / Complex.Gamma ((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + (μ - 1)) := by
    simpa [div_eq_mul_inv] using hG.symm
  rw [show (lam : ℂ) * (n : ℂ) + ((lam : ℂ) + μ) =
      (lam : ℂ) * ((n + 1 : ℕ) : ℂ) + μ by push_cast; ring,
    Nat.factorial_succ, Nat.cast_mul, pow_succ']
  calc (lam : ℂ) * z * (z ^ n / ((n ! : ℂ) * Complex.Gamma ((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + μ))) +
          (μ - 1) * ((z * z ^ n) / ((((n + 1 : ℕ) : ℂ) * (n ! : ℂ)) *
            Complex.Gamma ((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + μ)))
      = (z * z ^ n) / (((n + 1 : ℕ) : ℂ) * (n ! : ℂ)) *
          (((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + (μ - 1)) /
            Complex.Gamma ((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + μ)) := by field_simp [hfac, hn1]
    _ = (z * z ^ n) / ((((n + 1 : ℕ) : ℂ) * (n ! : ℂ)) *
          Complex.Gamma ((lam : ℂ) * ((n + 1 : ℕ) : ℂ) + (μ - 1))) := by rw [hG']; ring

end Complex

namespace Real

/-- Termwise real derivative of `Real.wright`: for $\lambda > -1$,
$\frac{\mathrm{d}}{\mathrm{d}x} W_{\lambda, \mu}(x) = W_{\lambda, \lambda + \mu}(x)$. -/
theorem hasDerivAt_wright {lam : ℝ} (hlam : -1 < lam) (μ x : ℝ) :
    HasDerivAt (wright lam μ) (wright lam (lam + μ) x) x := by
  have hc := (Complex.hasDerivAt_wright hlam (μ : ℂ) (x : ℂ)).comp_ofReal
  have hfun : (fun y : ℝ ↦ Complex.wright lam (μ : ℂ) (y : ℂ)) =
      fun y : ℝ ↦ ((wright lam μ y : ℝ) : ℂ) := funext fun y ↦ (Complex.ofReal_wright lam μ y).symm
  rw [hfun] at hc
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (Complex.ofReal_re (wright lam μ y)).symm) |>.congr_deriv ?_
  have hrhs : Complex.wright lam ((lam : ℂ) + (μ : ℂ)) (x : ℂ) =
      ((wright lam (lam + μ) x : ℝ) : ℂ) := by rw [Complex.ofReal_wright, Complex.ofReal_add]
  change Complex.reCLM _ = _
  rw [hrhs]; exact Complex.ofReal_re _

/-- Pointwise real derivative $\frac{\mathrm{d}}{\mathrm{d}x} W_{\lambda, \mu}(x) =
W_{\lambda, \lambda + \mu}(x)$ for $\lambda > -1$. -/
theorem deriv_wright {lam : ℝ} (hlam : -1 < lam) (μ x : ℝ) :
    deriv (wright lam μ) x = wright lam (lam + μ) x :=
  (hasDerivAt_wright hlam μ x).deriv

/-- Three-term parameter recurrence for `Real.wright` ($\lambda > -1$):
$\lambda x W_{\lambda, \lambda + \mu}(x) + (\mu - 1) W_{\lambda, \mu}(x) =
W_{\lambda, \mu - 1}(x)$. -/
theorem wright_recurrence {lam : ℝ} (hlam : -1 < lam) (μ x : ℝ) :
    lam * x * wright lam (lam + μ) x + (μ - 1) * wright lam μ x = wright lam (μ - 1) x := by
  apply Complex.ofReal_injective; push_cast
  simpa [sub_eq_add_neg] using Complex.wright_recurrence hlam (μ : ℂ) (x : ℂ)

/-- Zero-shift Mainardi identity $W_{-\beta, 0}(-x) = \beta x M_\beta(x)$ for $\beta < 1$ and
$x \in \mathbb{R}$. -/
theorem wright_neg_zero_eq_mul_mainardi {β : ℝ} (hβ : β < 1) (x : ℝ) :
    wright (-β) 0 (-x) = β * x * mainardi β x := by
  have hlam : -1 < -β := by linarith
  have hrec := wright_recurrence hlam 1 (-x)
  rw [sub_self, zero_mul, add_zero, show -β + 1 = 1 - β by ring,
    show -β * -x = β * x by ring] at hrec
  rw [mainardi_def, ← hrec]

end Real

/-! ### Closed-Form Evaluations of `M_{1/2}` and `M_{1/3}`, and Critical Divergence at `λ = -1` -/

private lemma factorial_two_mul_Gamma_one_half_sub (k : ℕ) :
    ((2 * k) ! : ℝ) * Real.Gamma (1 / 2 - (k : ℝ)) =
      (-4 : ℝ) ^ k * (k ! : ℝ) * Real.sqrt Real.pi := by
  induction k with
  | zero =>
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero,
      pow_zero, Real.Gamma_one_half_eq]
  | succ k ih =>
    have hsub : (1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ) = -(2 * (k : ℝ) + 1) / 2 := by push_cast; ring
    have hne : -(2 * (k : ℝ) + 1) / 2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)
    have hstep := Real.Gamma_add_one (hsub ▸ hne)
    rw [show (1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = 1 / 2 - (k : ℝ) by push_cast; ring,
      hsub] at hstep
    have h2k : ((2 * (k + 1)) ! : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k) ! : ℝ) := by
      have hn : (2 * (k + 1)) ! = (2 * k + 2) * (2 * k + 1) * (2 * k) ! := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast hn
    have hk1 : ((k + 1) ! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hsub, h2k, hk1, pow_succ]
    apply mul_right_cancel₀ hne
    calc (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k) ! : ℝ) *
            Real.Gamma (-(2 * (k : ℝ) + 1) / 2) * (-(2 * (k : ℝ) + 1) / 2)
        = (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) *
            (((2 * k) ! : ℝ) * Real.Gamma (1 / 2 - (k : ℝ))) := by
          linear_combination (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k) ! : ℝ) * hstep.symm
      _ = ((-4 : ℝ) ^ k * -4) * (((k : ℝ) + 1) * (k ! : ℝ)) * Real.sqrt Real.pi *
            (-(2 * (k : ℝ) + 1) / 2) := by rw [ih]; ring

private lemma real_Gamma_one_half_sub_nat (k : ℕ) :
    Real.Gamma (1 / 2 - (k : ℝ)) =
      ((-4 : ℝ) ^ k * (k ! : ℝ) / ((2 * k) ! : ℝ)) * Real.sqrt Real.pi := by
  have h2k_fac : ((2 * k) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_eq_mul_div, eq_div_iff h2k_fac, mul_comm, factorial_two_mul_Gamma_one_half_sub k]

private lemma complex_Gamma_one_half_sub_nat (k : ℕ) :
    Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)) =
      ((-4 : ℂ) ^ k * (k ! : ℂ) / ((2 * k) ! : ℂ)) * (Real.sqrt Real.pi : ℂ) := by
  have h1 : ((1 / 2 : ℂ) - (k : ℂ)) = (((1 / 2 - (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.Gamma_ofReal, real_Gamma_one_half_sub_nat k]
  push_cast; rfl

private lemma sum_range_two_mul_eq {f : ℕ → ℂ} (h1 : ∀ k : ℕ, f (2 * k + 1) = 0) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M), f n = ∑ k ∈ Finset.range M, f (2 * k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, h1 M, add_zero, Finset.sum_range_succ]

namespace Complex

/-- Closed-form Gaussian evaluation $M_{1/2}(z) = \pi^{-1/2} \mathrm{e}^{-z^2 / 4}$ on
$\mathbb{C}$. -/
theorem mainardi_one_half (z : ℂ) :
    mainardi (1 / 2) z = (Real.sqrt Real.pi : ℂ)⁻¹ * Complex.exp (-z ^ 2 / 4) := by
  let f : ℕ → ℂ := fun n ↦ (-z) ^ n / ((n ! : ℂ) *
    Complex.Gamma (((-(1 / 2 : ℝ)) : ℂ) * (n : ℂ) + (1 - ((1 / 2 : ℝ) : ℂ))))
  have hf_sum : HasSum f (mainardi (1 / 2) z) := by
    simpa [mainardi_def, f] using
      hasSum_wright (lam := -(1 / 2)) (by norm_num) (1 - ((1 / 2 : ℝ) : ℂ)) (-z)
  have hf1 (k : ℕ) : f (2 * k + 1) = 0 := by
    dsimp only [f]
    rw [show ((-(1 / 2 : ℝ)) : ℂ) * ((2 * k + 1 : ℕ) : ℂ) + (1 - ((1 / 2 : ℝ) : ℂ)) =
      -(k : ℂ) by push_cast; ring, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  have hf0 (k : ℕ) : f (2 * k) = (Real.sqrt Real.pi : ℂ)⁻¹ * ((-z ^ 2 / 4) ^ k / (k ! : ℂ)) := by
    dsimp only [f]
    have hk_fac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2k_fac : ((2 * k) ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have h4 : ((-4 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [show ((-(1 / 2 : ℝ)) : ℂ) * ((2 * k : ℕ) : ℂ) + (1 - ((1 / 2 : ℝ) : ℂ)) =
        (1 / 2 : ℂ) - (k : ℂ) by push_cast; ring,
      complex_Gamma_one_half_sub_nat k,
      show (-z) ^ (2 * k) = (z ^ 2) ^ k by rw [pow_mul, neg_sq], div_pow, neg_pow]
    field_simp [hk_fac, h2k_fac, h4, hpi]
    rw [← mul_pow]; ring
  have hexp : HasSum (fun k : ℕ ↦ (-z ^ 2 / 4) ^ k / (k ! : ℂ)) (Complex.exp (-z ^ 2 / 4)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (-z ^ 2 / 4)).hasSum
  have ht1 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (2 * M), f n) atTop
      (𝓝 (mainardi (1 / 2) z)) :=
    hf_sum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have ht2 : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, f (2 * k)) atTop
      (𝓝 ((Real.sqrt Real.pi : ℂ)⁻¹ * Complex.exp (-z ^ 2 / 4))) :=
    ((hexp.mul_left (Real.sqrt Real.pi : ℂ)⁻¹).tendsto_sum_nat).congr
      fun M ↦ Finset.sum_congr rfl fun k _ ↦ (hf0 k).symm
  rw [funext (sum_range_two_mul_eq hf1)] at ht1
  exact tendsto_nhds_unique ht1 ht2

end Complex

namespace Real

/-- Closed-form Gaussian evaluation $M_{1/2}(x) = \pi^{-1/2} \mathrm{e}^{-x^2 / 4}$ on
$\mathbb{R}$. -/
theorem mainardi_one_half (x : ℝ) :
    mainardi (1 / 2) x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4) := by
  apply Complex.ofReal_injective
  push_cast [Complex.ofReal_mainardi]; exact Complex.mainardi_one_half (x : ℂ)

private lemma factorial_three_mul_Gamma_two_thirds_sub (k : ℕ) :
    ((3 * k) ! : ℝ) * Real.Gamma (2 / 3 - (k : ℝ)) =
      (-27 : ℝ) ^ k * (k ! : ℝ) * Real.Gamma (2 / 3 + (k : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : (2 / 3 : ℝ) - ((k + 1 : ℕ) : ℝ) = -(3 * (k : ℝ) + 1) / 3 := by push_cast; ring
    have hne : -(3 * (k : ℝ) + 1) / 3 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)
    have hstep := Real.Gamma_add_one (hsub ▸ hne)
    rw [show (2 / 3 : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = 2 / 3 - (k : ℝ) by push_cast; ring,
      hsub] at hstep
    have hG_add : Real.Gamma (2 / 3 + ((k + 1 : ℕ) : ℝ)) =
        (2 / 3 + (k : ℝ)) * Real.Gamma (2 / 3 + (k : ℝ)) := by
      rw [show (2 / 3 : ℝ) + ((k + 1 : ℕ) : ℝ) = (2 / 3 + (k : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    have hfac3 : ((3 * (k + 1)) ! : ℝ) =
        (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * ((3 * k) ! : ℝ) := by
      exact_mod_cast (show (3 * (k + 1)).factorial =
          (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial by
        rw [show 3 * (k + 1) = 3 * k + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
          Nat.factorial_succ]; ring)
    have hk1 : ((k + 1) ! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hsub, hfac3, hG_add, hk1, pow_succ]; apply mul_right_cancel₀ hne
    calc (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * ((3 * k) ! : ℝ) *
            Real.Gamma (-(3 * (k : ℝ) + 1) / 3) * (-(3 * (k : ℝ) + 1) / 3)
        = (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) *
            (((3 * k) ! : ℝ) * Real.Gamma (2 / 3 - (k : ℝ))) := by
          linear_combination (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) *
            ((3 * k) ! : ℝ) * hstep.symm
      _ = ((-27 : ℝ) ^ k * -27) * (((k : ℝ) + 1) * (k ! : ℝ)) *
            ((2 / 3 + (k : ℝ)) * Real.Gamma (2 / 3 + (k : ℝ))) *
            (-(3 * (k : ℝ) + 1) / 3) := by rw [ih]; ring

private lemma factorial_three_mul_add_one_Gamma_one_third_sub (k : ℕ) :
    ((3 * k + 1) ! : ℝ) * Real.Gamma (1 / 3 - (k : ℝ)) =
      3 * (-27 : ℝ) ^ k * (k ! : ℝ) * Real.Gamma (4 / 3 + (k : ℝ)) := by
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, one_mul, Nat.cast_zero,
      sub_zero, pow_zero, add_zero]
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
  | succ k ih =>
    have hsub : (1 / 3 : ℝ) - ((k + 1 : ℕ) : ℝ) = -(3 * (k : ℝ) + 2) / 3 := by push_cast; ring
    have hne : -(3 * (k : ℝ) + 2) / 3 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)
    have hstep := Real.Gamma_add_one (hsub ▸ hne)
    rw [show (1 / 3 : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = 1 / 3 - (k : ℝ) by push_cast; ring,
      hsub] at hstep
    have hG_add : Real.Gamma (4 / 3 + ((k + 1 : ℕ) : ℝ)) =
        (4 / 3 + (k : ℝ)) * Real.Gamma (4 / 3 + (k : ℝ)) := by
      rw [show (4 / 3 : ℝ) + ((k + 1 : ℕ) : ℝ) = (4 / 3 + (k : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    have hfac3 : ((3 * (k + 1) + 1) ! : ℝ) =
        (3 * (k : ℝ) + 4) * (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * ((3 * k + 1) ! : ℝ) := by
      exact_mod_cast (show (3 * (k + 1) + 1).factorial =
          (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1).factorial by
        rw [show 3 * (k + 1) + 1 = 3 * k + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
          Nat.factorial_succ]; ring)
    have hk1 : ((k + 1) ! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hsub, hfac3, hG_add, hk1, pow_succ]; apply mul_right_cancel₀ hne
    calc (3 * (k : ℝ) + 4) * (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * ((3 * k + 1) ! : ℝ) *
            Real.Gamma (-(3 * (k : ℝ) + 2) / 3) * (-(3 * (k : ℝ) + 2) / 3)
        = (3 * (k : ℝ) + 4) * (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) *
            (((3 * k + 1) ! : ℝ) * Real.Gamma (1 / 3 - (k : ℝ))) := by
          linear_combination (3 * (k : ℝ) + 4) * (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) *
            ((3 * k + 1) ! : ℝ) * hstep.symm
      _ = 3 * ((-27 : ℝ) ^ k * -27) * (((k : ℝ) + 1) * (k ! : ℝ)) *
            ((4 / 3 + (k : ℝ)) * Real.Gamma (4 / 3 + (k : ℝ))) *
            (-(3 * (k : ℝ) + 2) / 3) := by rw [ih]; ring

private lemma sum_range_three_mul_eq {f : ℕ → ℝ} (h2 : ∀ k : ℕ, f (3 * k + 2) = 0) (M : ℕ) :
    ∑ n ∈ Finset.range (3 * M), f n = ∑ k ∈ Finset.range M, (f (3 * k) + f (3 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 3 * (M + 1) = 3 * M + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, h2 M, add_zero, Finset.sum_range_succ, add_assoc]

/-- Closed-form Airy evaluation $M_{1/3}(x) = 3^{2/3} \mathrm{Ai}(3^{-1/3} x)$ on $\mathbb{R}$. -/
theorem mainardi_one_third (x : ℝ) :
    mainardi (1 / 3) x = (3 : ℝ) ^ (2 / 3 : ℝ) * Real.airyAi ((3 : ℝ) ^ (-1 / 3 : ℝ) * x) := by
  let f : ℕ → ℝ := fun n ↦ (-x) ^ n / ((n ! : ℝ) * Real.Gamma (-(1 / 3 : ℝ) * n + (1 - 1 / 3)))
  have hf_sum : HasSum f (mainardi (1 / 3) x) := by
    simpa [mainardi_def, f] using hasSum_wright (lam := -(1 / 3)) (by norm_num) (1 - 1 / 3) (-x)
  have hf2 (k : ℕ) : f (3 * k + 2) = 0 := by
    dsimp [f]
    rw [show -(1 / 3 : ℝ) * ((3 * k + 2 : ℕ) : ℝ) + (1 - 1 / 3) = -(k : ℝ) by push_cast; ring,
      Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  let y : ℝ := (3 : ℝ) ^ (-1 / 3 : ℝ) * x
  have hy3 : y ^ 3 / 9 = x ^ 3 / 27 := by
    dsimp [y]; rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      show (-1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]; ring
  have h3a : (3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), show (2 / 3 : ℝ) + (-2 / 3) = 0 by norm_num,
      Real.rpow_zero]
  have h3b : (3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (-4 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 3 : ℝ) = 3⁻¹ := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show (2 / 3 : ℝ) + (-4 / 3) + (-1 / 3) = -1 by norm_num, Real.rpow_neg_one]
  have hterm (k : ℕ) : f (3 * k) + f (3 * k + 1) = (3 : ℝ) ^ (2 / 3 : ℝ) *
      ((3 : ℝ) ^ (-2 / 3 : ℝ) * ((y ^ 3 / 9) ^ k / ((k ! : ℝ) * Real.Gamma (2 / 3 + k))) -
       (3 : ℝ) ^ (-4 / 3 : ℝ) * y * ((y ^ 3 / 9) ^ k / ((k ! : ℝ) * Real.Gamma (4 / 3 + k)))) := by
    dsimp only [f]
    rw [show -(1 / 3 : ℝ) * ((3 * k : ℕ) : ℝ) + (1 - 1 / 3) = 2 / 3 - (k : ℝ) by push_cast; ring,
      show -(1 / 3 : ℝ) * ((3 * k + 1 : ℕ) : ℝ) + (1 - 1 / 3) = 1 / 3 - (k : ℝ) by push_cast; ring,
      factorial_three_mul_Gamma_two_thirds_sub k,
      factorial_three_mul_add_one_Gamma_one_third_sub k, hy3]
    have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hG2 : Real.Gamma (2 / 3 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG4 : Real.Gamma (4 / 3 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hp0 : (-x) ^ (3 * k) = (-1 : ℝ) ^ k * (x ^ 3) ^ k := by
      rw [pow_mul, show (-x) ^ 3 = (-1 : ℝ) * x ^ 3 by ring, mul_pow]
    have hp1 : (-x) ^ (3 * k + 1) = -((-1 : ℝ) ^ k * (x ^ 3) ^ k * x) := by rw [pow_succ, hp0]; ring
    have hrhs : (3 : ℝ) ^ (2 / 3 : ℝ) *
        ((3 : ℝ) ^ (-2 / 3 : ℝ) * ((x ^ 3 / 27) ^ k / ((k ! : ℝ) * Real.Gamma (2 / 3 + k))) -
         (3 : ℝ) ^ (-4 / 3 : ℝ) * y * ((x ^ 3 / 27) ^ k / ((k ! : ℝ) * Real.Gamma (4 / 3 + k)))) =
        (x ^ 3 / 27) ^ k / ((k ! : ℝ) * Real.Gamma (2 / 3 + k)) -
          (x / 3) * ((x ^ 3 / 27) ^ k / ((k ! : ℝ) * Real.Gamma (4 / 3 + k))) := by
      dsimp only [y]
      linear_combination ((x ^ 3 / 27) ^ k / ((k ! : ℝ) * Real.Gamma (2 / 3 + k))) * h3a -
        x * ((x ^ 3 / 27) ^ k / ((k ! : ℝ) * Real.Gamma (4 / 3 + k))) * h3b
    have h27eq : (-27 : ℝ) ^ k = (-1 : ℝ) ^ k * (27 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hneg1 : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h27p : (27 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [hrhs, hp0, hp1, div_pow, h27eq]; field_simp [hk_fac, hG2, hG4, hneg1, h27p]; ring
  have ht1 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (3 * M), f n) atTop
      (𝓝 (mainardi (1 / 3) x)) := hf_sum.tendsto_sum_nat.comp
    (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have ht2 : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, (f (3 * k) + f (3 * k + 1))) atTop
      (𝓝 ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.airyAi y)) :=
    (((Real.hasSum_airyAi_gamma y).mul_left ((3 : ℝ) ^ (2 / 3 : ℝ))).tendsto_sum_nat).congr
      fun M ↦ Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
  rw [funext (sum_range_three_mul_eq hf2)] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma two_pow_mul_sq_factorial_le_two_mul_factorial (n : ℕ) :
    2 ^ n * (n !) ^ 2 ≤ (2 * n) ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2n : (2 * (n + 1)) ! = 2 * (n + 1) * (2 * n + 1) * (2 * n) ! := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [pow_succ, Nat.factorial_succ, h2n]
    exact (by ring : 2 ^ n * 2 * ((n + 1) * n !) ^ 2 =
      2 * (n + 1) * (n + 1) * (2 ^ n * (n !) ^ 2)).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul_left (2 * (n + 1)) (by omega)) ih)

/-- Critical divergence at $\lambda = -1$: for $\mu = 1/2$ and $x = 2$, the Wright general term
$2^n / (n!\,\Gamma(-n + 1/2))$ is not summable. -/
theorem not_summable_wright_term_neg_one :
    ¬ Summable (fun n : ℕ ↦
      (2 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma ((-1 : ℝ) * n + 1 / 2))) := by
  intro hs
  have hlim := hs.tendsto_atTop_zero.norm; rw [norm_zero] at hlim
  have hbound (n : ℕ) : (Real.sqrt Real.pi)⁻¹ ≤
      ‖(2 : ℝ) ^ n / ((n ! : ℝ) * Real.Gamma ((-1 : ℝ) * n + 1 / 2))‖ := by
    rw [show (-1 : ℝ) * (n : ℝ) + 1 / 2 = 1 / 2 - (n : ℝ) by ring,
      real_Gamma_one_half_sub_nat n, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul, abs_div, abs_mul, abs_pow,
      abs_of_neg (by norm_num : (-4 : ℝ) < 0), neg_neg, Nat.abs_cast, Nat.abs_cast,
      abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
    have hn_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2n_fac : ((2 * n) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    have hle : (2 : ℝ) ^ n * ((n ! : ℝ) ^ 2) ≤ ((2 * n) ! : ℝ) := by
      exact_mod_cast two_pow_mul_sq_factorial_le_two_mul_factorial n
    have h1 : (1 : ℝ) ≤ ((2 * n) ! : ℝ) / ((2 : ℝ) ^ n * (n ! : ℝ) ^ 2) :=
      (one_le_div (by positivity)).mpr hle
    have hsimp : (2 : ℝ) ^ n / ((n ! : ℝ) * (((4 : ℝ) ^ n * (n ! : ℝ) / ((2 * n) ! : ℝ)) *
          Real.sqrt Real.pi)) =
        (((2 * n) ! : ℝ) / ((2 : ℝ) ^ n * (n ! : ℝ) ^ 2)) * (Real.sqrt Real.pi)⁻¹ := by
      rw [h4]; field_simp [hn_fac, h2n_fac, hpi]
    rw [hsimp]
    simpa using mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.sqrt_pos.mpr Real.pi_pos).le)
  linarith [ge_of_tendsto hlim (Eventually.of_forall hbound),
    inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)]

end Real
