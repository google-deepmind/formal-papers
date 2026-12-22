module

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Sector.Bounds

/-!
# Large-Argument Asymptotics and Global Sectorial Bounds for Mittag-Leffler Functions

Develops the classical large-argument asymptotic expansion and global sectorial upper bounds for
the two-parameter Mittag-Leffler function $E_{\alpha, \beta}(z)$ ($0 < \alpha < 2$,
$\beta \in \mathbb{C}$, Podlubny Ch. 1), building directly on
`PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial`.

In the forward sector $|\arg z| \le r < \min(\pi, \pi \alpha / 2)$ (and more generally
$|\arg z| \le r < \min(\pi, \pi \alpha)$), shifting the log-polar Hankel contour $H(R, \varphi)$
across the unique interior pole $w_0 = \alpha^{-1} \log z$ of $(\mathrm{e}^{\alpha w} - z)^{-1}$
extracts the dominant exponential term $\alpha^{-1} z^{(1 - \beta)/\alpha} \exp(z^{1/\alpha})$
up to an $O((1 + \|z\|)^{-1})$ remainder. For the diagonal parameter $\beta = \alpha$ with
$0 < \alpha < 1$, decomposing $(\mathrm{e}^{\alpha w} - z)^{-1} = -z^{-1} +
\mathrm{e}^{\alpha w} / (z(\mathrm{e}^{\alpha w} - z))$ cancels the leading $z^{-1}$ Hankel
integral via $\Gamma(0)^{-1} = 0$, sharpening the forward-sector remainder to
$O((1 + \|z\|^2)^{-1})$, yielding a global bound across all of $\mathbb{C}$, and establishing the
positive-axis asymptotic equivalence
$E_{\alpha, \alpha}(x) \sim \alpha^{-1} x^{(1 - \alpha)/\alpha} \exp(x^{1/\alpha})$
as $x \to +\infty$.

## Main declarations

- `Complex.exists_norm_mittagLeffler_sub_exp_le`: large-argument exponential asymptotic bound
  $\|E_{\alpha, \beta}(z) - \alpha^{-1} z^{(1 - \beta)/\alpha} \exp(z^{1/\alpha})\| \le
  C / (1 + \|z\|)$ for $0 < \alpha < 2$, $\beta \in \mathbb{C}$, $\|z\| \ge 1$, and
  $|\arg z| \le r < \min(\pi, \pi \alpha / 2)$.
- `Complex.exists_norm_mittagLeffler_self_sub_exp_le_sq`: improved quadratic remainder bound
  $\|E_{\alpha, \alpha}(z) - \alpha^{-1} z^{(1 - \alpha)/\alpha} \exp(z^{1/\alpha})\| \le
  C / (1 + \|z\|^2)$ for $0 < \alpha < 1$, $\|z\| \ge 1$, and $|\arg z| \le r < \pi \alpha / 2$.
- `Complex.exists_norm_mittagLeffler_self_le`: global upper bound
  $\|E_{\alpha, \alpha}(z)\| \le C (\|z\|^{(1 - \alpha)/\alpha} \exp(\mathrm{Re}(z^{1/\alpha})) +
  (1 + \|z\|^2)^{-1})$ across all $z \in \mathbb{C}$ for $0 < \alpha < 1$.
- `Real.tendsto_mittagLeffler_div_exp`, `Real.tendsto_mittagLeffler_self_div_exp`: real
  positive-axis asymptotic equivalences
  $E_{\alpha, \beta}(x) / (\alpha^{-1} x^{(1 - \beta)/\alpha} \exp(x^{1/\alpha})) \to 1$
  ($0 < \alpha < 2$) and
  $E_{\alpha, \alpha}(x) / (\alpha^{-1} x^{(1 - \alpha)/\alpha} \exp(x^{1/\alpha})) \to 1$
  ($0 < \alpha < 1$) as $x \to +\infty$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Super-Exponential Integrability and Shifted Hankel Representation -/

private lemma re_exp_add_mul_I (u θ : ℝ) :
    (Complex.exp ((u : ℂ) + (θ : ℂ) * I)).re = Real.exp u * Real.cos θ := by
  rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

private lemma norm_exp_exp_add_mul (c : ℂ) (u θ : ℝ) :
    ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * I) + c * ((u : ℂ) + (θ : ℂ) * I))‖ =
      Real.exp (Real.exp u * Real.cos θ + c.re * u - c.im * θ) := by
  rw [Complex.norm_exp, Complex.add_re, re_exp_add_mul_I, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring_nf

private lemma tendsto_mul_exp_add_mul_atBot {κ : ℝ} (hκ : κ < 0) (M : ℝ) :
    Tendsto (fun u : ℝ ↦ κ * Real.exp u + M * u) atTop atBot := by
  have hzero : Tendsto (fun u : ℝ ↦ M * (u / Real.exp u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun u ↦ by
        simp [Real.exp_neg, div_eq_mul_inv])
  have hfac : Tendsto (fun u : ℝ ↦ κ + M * (u / Real.exp u)) atTop (𝓝 κ) := by
    simpa using tendsto_const_nhds.add hzero
  refine (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop hfac).congr fun u ↦ ?_
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp [hexp]

private lemma integrableOn_exp_superexp_Ioi {κ : ℝ} (hκ : κ < 0) (M a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi a) := by
  have hdom : ∀ᶠ u : ℝ in atTop, Real.exp (κ * Real.exp u + M * u) ≤ Real.exp (-u) := by
    filter_upwards [(tendsto_mul_exp_add_mul_atBot hκ (M + 1)).eventually_le_atBot 0] with u hu
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hdom
  let b : ℝ := max a R
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioc a b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_one_mul] using hR u (le_trans (le_max_right a R) (le_of_lt hu))
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left a R)).symm]
  exact h1.union h2

private lemma integrableOn_hankelRay {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) (c : ℂ) (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) + c * ((u : ℂ) + (σ : ℂ) * I)))
      (Set.Ioi a) := by
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  have hκ : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)
  have hdom := (integrableOn_exp_superexp_Ioi hκ c.re a).const_mul (Real.exp (-c.im * σ))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [norm_exp_exp_add_mul, hcos, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

private lemma integrableOn_hankelNegRay {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) (c : ℂ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) + c * ((u : ℂ) - (φ : ℂ) * I)))
      (Set.Ioi a) := by
  have h := integrableOn_hankelRay hφ₁ hφ₂ a c (-φ) (Or.inr rfl)
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [sub_eq_add_neg]

private lemma ml_term_tsum_eq_of_lt_exp {α R : ℝ} (hα : 0 < α) (β z w : ℂ)
    (hw : R ≤ w.re) (hz : ‖z‖ < Real.exp (α * R)) :
    (∑' n : ℕ, z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
        (Complex.exp ((α : ℂ) * w) - z) := by
  let q : ℂ := z * Complex.exp (-((α : ℂ) * w))
  have hq : ‖q‖ < 1 := by
    dsimp only [q]; rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * w)).re = -(α * w.re) := by simp [Complex.mul_re]
    rw [hre, Real.exp_neg]
    have hexp_le : Real.exp (α * R) ≤ Real.exp (α * w.re) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hα.le)
    rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact lt_of_lt_of_le hz hexp_le
  have hterm : ∀ n : ℕ,
      z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w) =
        Complex.exp (Complex.exp w + (1 - β) * w) * q ^ n := by
    intro n; dsimp only [q]
    rw [mul_pow, ← exp_natCast_mul]
    have hr : Complex.exp (Complex.exp w + (1 - β) * w) *
        (z ^ n * Complex.exp (n * -((α : ℂ) * w))) =
        z ^ n * (Complex.exp (Complex.exp w + (1 - β) * w) *
          Complex.exp (n * -((α : ℂ) * w))) := by ring
    rw [hr, ← Complex.exp_add]; congr 2; ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  have h1q : 1 - q = (Complex.exp ((α : ℂ) * w) - z) * Complex.exp (-((α : ℂ) * w)) := by
    dsimp only [q]; rw [sub_mul, ← Complex.exp_add]; simp
  have hnum : Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) =
      Complex.exp (Complex.exp w + (1 - β) * w) * Complex.exp ((α : ℂ) * w) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1q, hnum, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, neg_neg]
  ring

private lemma tsum_integral_ml_piece_of_lt_exp {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α R : ℝ} (hα : 0 < α)
    (hγ_re : ∀ t ∈ s, R ≤ (γ t).re) (β z : ℂ) (hz : ‖z‖ < Real.exp (α * R))
    (hbase : IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)) s) :
    (Summable fun n : ℕ ↦ z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) ∧
    (∑' n : ℕ, z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) =
      ∫ t in s, Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z) := by
  let base : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)
  let ρ : ℝ := ‖z‖ * Real.exp (-(α * R))
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hz
  let g : ℕ → ℝ → ℂ := fun n t ↦ z ^ n *
    Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)
  have hterm_norm : ∀ n : ℕ, ∀ t ∈ s, ‖g n t‖ ≤ ρ ^ n * ‖base t‖ := by
    intro n t ht
    have hfac : Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) =
        base t * Complex.exp (-((α : ℂ) * n * γ t)) := by
      dsimp only [base]; rw [← Complex.exp_add]; congr 1; ring
    dsimp only [g, ρ]
    rw [norm_mul, norm_pow, hfac, norm_mul, Complex.norm_exp (-((α : ℂ) * n * γ t)), mul_pow]
    have hre : (-((α : ℂ) * (n : ℂ) * γ t)).re = -(α * (n : ℝ) * (γ t).re) := by
      simp [Complex.mul_re]
    rw [hre, ← Real.exp_natCast_mul]
    have hmul_le : α * (n : ℝ) * R ≤ α * (n : ℝ) * (γ t).re :=
      mul_le_mul_of_nonneg_left (hγ_re t ht) (mul_nonneg hα.le (Nat.cast_nonneg n))
    have hexp_le : Real.exp (-(α * (n : ℝ) * (γ t).re)) ≤ Real.exp ((n : ℝ) * -(α * R)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc ‖z‖ ^ n * (‖base t‖ * Real.exp (-(α * (n : ℝ) * (γ t).re)))
        ≤ ‖z‖ ^ n * (‖base t‖ * Real.exp ((n : ℝ) * -(α * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
            (by positivity)
      _ = ‖z‖ ^ n * Real.exp ((n : ℝ) * -(α * R)) * ‖base t‖ := by ring
  have hpiece_int : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) s := by
    intro n
    refine (hbase.norm.const_mul (Real.exp (-(α * (n : ℝ) * R)))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    have hfac : Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) =
        base t * Complex.exp (-((α : ℂ) * n * γ t)) := by
      dsimp only [base]; rw [← Complex.exp_add]; congr 1; ring
    rw [hfac, norm_mul, Complex.norm_exp (-((α : ℂ) * n * γ t)), mul_comm]
    have hre : (-((α : ℂ) * (n : ℂ) * γ t)).re = -(α * (n : ℝ) * (γ t).re) := by
      simp [Complex.mul_re]
    rw [hre]
    have hmul_le : α * (n : ℝ) * R ≤ α * (n : ℝ) * (γ t).re :=
      mul_le_mul_of_nonneg_left (hγ_re t ht) (mul_nonneg hα.le (Nat.cast_nonneg n))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
  have hsum : Summable fun n : ℕ ↦ z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ρ ^ n * ∫ t in s, ‖base t‖)
      ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_right _) fun n ↦ ?_
    have heq : ‖z ^ n * ∫ t in s, Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)‖ =
        ‖∫ t in s, g n t‖ := by
      dsimp only [g]; rw [integral_const_mul]
    rw [heq]
    calc ‖∫ t in s, g n t‖
        ≤ ∫ t in s, ‖g n t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in s, ρ ^ n * ‖base t‖ :=
          setIntegral_mono_on ((hpiece_int n).const_mul (z ^ n)).norm
            (hbase.norm.const_mul (ρ ^ n)) hs fun t ht ↦ hterm_norm n t ht
      _ = ρ ^ n * ∫ t in s, ‖base t‖ := integral_const_mul _ _
  refine ⟨hsum, ?_⟩
  have hsum_nn : Summable fun n : ℕ ↦ ρ ^ n := summable_geometric_of_lt_one hρ_nn hρ_lt
  have hlintegral_sum : (∑' n : ℕ, ∫⁻ t in s, ‖g n t‖ₑ) ≠ ⊤ := by
    have hle : (∑' n : ℕ, ∫⁻ t in s, ‖g n t‖ₑ) ≤
        ENNReal.ofReal (∑' n : ℕ, ρ ^ n) * ∫⁻ t in s, ‖base t‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_nn, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun n ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hterm_norm n t ht)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase.2.ne) hle
  have htsum := MeasureTheory.integral_tsum (μ := volume.restrict s) (f := g)
    (fun n ↦ Continuous.aestronglyMeasurable (by fun_prop)) hlintegral_sum
  have hlhs : (∑' n : ℕ, z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) =
      ∑' n : ℕ, ∫ t in s, g n t := by
    congr 1; ext n; rw [← integral_const_mul]
  rw [hlhs, ← htsum]
  exact setIntegral_congr_fun hs fun t ht ↦
    ml_term_tsum_eq_of_lt_exp hα β z (γ t) (hγ_re t ht) hz

private lemma mittagLeffler_eq_hankelLogPolarIntegral_of_lt_exp {α φ R : ℝ} (hα : 0 < α)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (β z : ℂ) (hz : ‖z‖ < Real.exp (α * R)) :
    mittagLeffler (α : ℂ) β z = (2 * (π : ℂ) * I)⁻¹ *
      hankelLogPolarIntegral R φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
          (Complex.exp ((α : ℂ) * w) - z)) := by
  have hml : mittagLeffler (α : ℂ) β z =
      (2 * (π : ℂ) * I)⁻¹ * ∑' n : ℕ,
        z ^ n * hankelLogPolarIntegral R φ
          (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) := by
    rw [mittagLeffler_def, ← tsum_mul_left]
    congr 1; ext n
    rw [div_eq_mul_inv, inv_Gamma_eq_hankelLogPolarIntegral R hφ₁ hφ₂ ((α : ℂ) * n + β)]
    ring
  rw [hml]; congr 1
  have hpos := tsum_integral_ml_piece_of_lt_exp (s := Set.Ioi R) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * I) (by fun_prop) hα
    (fun u hu ↦ by simpa using hu.le) β z hz
    (integrableOn_hankelRay hφ₁ hφ₂ R (1 - β) φ (Or.inl rfl))
  have hneg := tsum_integral_ml_piece_of_lt_exp (s := Set.Ioi R) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * I) (by fun_prop) hα
    (fun u hu ↦ by simpa using hu.le) β z hz
    (integrableOn_hankelNegRay hφ₁ hφ₂ R (1 - β))
  have harc := tsum_integral_ml_piece_of_lt_exp (s := Set.Ioc (-φ) φ) measurableSet_Ioc
    (γ := fun θ : ℝ ↦ (R : ℂ) + (θ : ℂ) * I) (by fun_prop) hα
    (fun _ _ ↦ by simp) β z hz
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hle : -φ ≤ φ := by linarith [Real.pi_pos]
  have hterm_split : ∀ n : ℕ,
      z ^ n * hankelLogPolarIntegral R φ
        (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      (z ^ n * ∫ u in Set.Ioi R,
        Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) + (φ : ℂ) * I))) -
      (z ^ n * ∫ u in Set.Ioi R,
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) - (φ : ℂ) * I))) +
      I * (z ^ n * ∫ θ in Set.Ioc (-φ) φ,
        Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((R : ℂ) + (θ : ℂ) * I))) := by
    intro n; rw [hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]; ring
  simp_rw [hterm_split]
  rw [(hpos.1.sub hneg.1).tsum_add (harc.1.mul_left I), hpos.1.tsum_sub hneg.1, tsum_mul_left,
    hpos.2, hneg.2, harc.2, hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]

/-! ### Rectangle Winding Integral and Interior Pole Extraction -/

private lemma log_sub_log_neg_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    Complex.log ζ - Complex.log (-ζ) = π * I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hζ]
  push_cast; ring

private lemma log_neg_sub_log_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) :
    Complex.log (-ζ) - Complex.log ζ = π * I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hζ]
  push_cast; ring

private lemma integral_boundary_rect_sub_center_inv {a b c d : ℝ} {w₀ : ℂ}
    (ha : a < w₀.re) (hb : w₀.re < b) (hc : c < w₀.im) (hd : w₀.im < d) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - w₀)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - w₀)⁻¹) +
      I * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - w₀)⁻¹) -
      I * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - w₀)⁻¹) =
      2 * (π : ℂ) * I := by
  have hbot : (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - w₀)⁻¹) =
      Complex.log (-((b : ℂ) + (c : ℂ) * I - w₀)) -
        Complex.log (-((a : ℂ) + (c : ℂ) * I - w₀)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Complex.log (-((x : ℂ) + (c : ℂ) * I - w₀)))
      (f' := fun x : ℝ ↦ ((x : ℂ) + (c : ℂ) * I - w₀)⁻¹) (fun x _ ↦ ?_) ?_
    · have hslit : -((x : ℂ) + (c : ℂ) * I - w₀) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
      have hd1 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) + (c : ℂ) * I - w₀)) (-1 : ℂ) x :=
        ((((HasDerivAt.ofReal_comp (hasDerivAt_id x)).add_const
          ((c : ℂ) * I)).sub_const w₀).congr_deriv (by simp)).neg
      have hne : -((x : ℂ) + (c : ℂ) * I - w₀) ≠ 0 := Complex.slitPlane_ne_zero hslit
      refine ((Complex.hasDerivAt_log hslit).comp x hd1).congr_deriv ?_
      field_simp [hne]
    · refine ContinuousOn.intervalIntegrable (fun x _ ↦ ?_)
      have hslit : -((x : ℂ) + (c : ℂ) * I - w₀) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
      have hne : (x : ℂ) + (c : ℂ) * I - w₀ ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hslit)
      exact (((Complex.continuous_ofReal.add continuous_const).sub
        continuous_const).continuousAt.inv₀ hne).continuousWithinAt
  have htop : (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - w₀)⁻¹) =
      Complex.log ((b : ℂ) + (d : ℂ) * I - w₀) -
        Complex.log ((a : ℂ) + (d : ℂ) * I - w₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Complex.log ((x : ℂ) + (d : ℂ) * I - w₀))
      (f' := fun x : ℝ ↦ ((x : ℂ) + (d : ℂ) * I - w₀)⁻¹) (fun x _ ↦ ?_) ?_
    · have hslit : (x : ℂ) + (d : ℂ) * I - w₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
      have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (d : ℂ) * I - w₀) (1 : ℂ) x :=
        (((HasDerivAt.ofReal_comp (hasDerivAt_id x)).add_const
          ((d : ℂ) * I)).sub_const w₀).congr_deriv (by simp)
      refine ((Complex.hasDerivAt_log hslit).comp x hd1).congr_deriv ?_
      simp
    · refine ContinuousOn.intervalIntegrable (fun x _ ↦ ?_)
      have hslit : (x : ℂ) + (d : ℂ) * I - w₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
      exact (((Complex.continuous_ofReal.add continuous_const).sub
        continuous_const).continuousAt.inv₀ (Complex.slitPlane_ne_zero hslit)).continuousWithinAt
  have hright : I * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - w₀)⁻¹) =
      Complex.log ((b : ℂ) + (d : ℂ) * I - w₀) -
        Complex.log ((b : ℂ) + (c : ℂ) * I - w₀) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ Complex.log ((b : ℂ) + (y : ℂ) * I - w₀))
      (f' := fun y : ℝ ↦ I * ((b : ℂ) + (y : ℂ) * I - w₀)⁻¹) (fun y _ ↦ ?_) ?_
    · have hslit : (b : ℂ) + (y : ℂ) * I - w₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hd1 : HasDerivAt (fun t : ℝ ↦ (b : ℂ) + (t : ℂ) * I - w₀) I y :=
        ((((HasDerivAt.ofReal_comp (hasDerivAt_id y)).mul_const I).const_add
          (b : ℂ)).sub_const w₀).congr_deriv (by simp)
      refine ((Complex.hasDerivAt_log hslit).comp y hd1).congr_deriv ?_
      simp [mul_comm]
    · refine ContinuousOn.intervalIntegrable (fun y _ ↦ ?_)
      have hslit : (b : ℂ) + (y : ℂ) * I - w₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hc : Continuous (fun t : ℝ ↦ (b : ℂ) + (t : ℂ) * I - w₀) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
      exact (continuousAt_const.mul
        (hc.continuousAt.inv₀ (Complex.slitPlane_ne_zero hslit))).continuousWithinAt
  have hleft : I * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - w₀)⁻¹) =
      Complex.log (-((a : ℂ) + (d : ℂ) * I - w₀)) -
        Complex.log (-((a : ℂ) + (c : ℂ) * I - w₀)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ Complex.log (-((a : ℂ) + (y : ℂ) * I - w₀)))
      (f' := fun y : ℝ ↦ I * ((a : ℂ) + (y : ℂ) * I - w₀)⁻¹) (fun y _ ↦ ?_) ?_
    · have hslit : -((a : ℂ) + (y : ℂ) * I - w₀) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hd1 : HasDerivAt (fun t : ℝ ↦ -((a : ℂ) + (t : ℂ) * I - w₀)) (-I) y :=
        (((((HasDerivAt.ofReal_comp (hasDerivAt_id y)).mul_const I).const_add
          (a : ℂ)).sub_const w₀).congr_deriv (by simp)).neg
      have hne : -((a : ℂ) + (y : ℂ) * I - w₀) ≠ 0 := Complex.slitPlane_ne_zero hslit
      refine ((Complex.hasDerivAt_log hslit).comp y hd1).congr_deriv ?_
      field_simp [hne]
    · refine ContinuousOn.intervalIntegrable (fun y _ ↦ ?_)
      have hslit : -((a : ℂ) + (y : ℂ) * I - w₀) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hne : (a : ℂ) + (y : ℂ) * I - w₀ ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hslit)
      have hc : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * I - w₀) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
      exact (continuousAt_const.mul (hc.continuousAt.inv₀ hne)).continuousWithinAt
  rw [hbot, htop, hright, hleft]
  have h1 := log_sub_log_neg_of_im_pos (ζ := (a : ℂ) + (d : ℂ) * I - w₀) (by simp; linarith)
  have h2 := log_neg_sub_log_of_im_neg (ζ := (b : ℂ) + (c : ℂ) * I - w₀) (by simp; linarith)
  linear_combination h1 + h2

private lemma mittagLeffler_sub_exp_eq_hankel {α φ r : ℝ} (hα : 0 < α)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (hαφ_pi : α * φ < π)
    (hr_αφ : r < α * φ) (β : ℂ)
    {z : ℂ} (hz_norm : 1 < ‖z‖) (hz_arg : |z.arg| ≤ r) :
    mittagLeffler (α : ℂ) β z -
      (α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((α : ℂ)⁻¹)) =
      (2 * (π : ℂ) * I)⁻¹ *
        hankelLogPolarIntegral 0 φ (fun w ↦
          Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
            (Complex.exp ((α : ℂ) * w) - z)) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz_norm)
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  let w₀ : ℂ := (α : ℂ)⁻¹ * Complex.log z
  have hw₀_re : w₀.re = α⁻¹ * Real.log ‖z‖ := by
    dsimp only [w₀]
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.log_re, zero_mul, sub_zero]
  have hw₀_im : w₀.im = α⁻¹ * z.arg := by
    dsimp only [w₀]
    rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.log_im, zero_mul, add_zero]
  have hw₀_re_pos : 0 < w₀.re := by
    rw [hw₀_re]; exact mul_pos (inv_pos.mpr hα) (Real.log_pos hz_norm)
  have hw₀_im_abs : |w₀.im| < φ := by
    rw [hw₀_im, abs_mul, abs_of_pos (inv_pos.mpr hα)]
    have h1 : α⁻¹ * |z.arg| ≤ r / α := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hz_arg (inv_nonneg.mpr hα.le)
    exact lt_of_le_of_lt h1 ((div_lt_iff₀ hα).mpr (by linarith))
  let R : ℝ := w₀.re + 1
  have hR_gt : w₀.re < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_trans hw₀_re_pos hR_gt
  have hz_lt_expR : ‖z‖ < Real.exp (α * R) := by
    have hαR : α * R = Real.log ‖z‖ + α := by
      dsimp only [R]; rw [hw₀_re]; field_simp [hα.ne']
    rw [hαR, Real.exp_add, Real.exp_log (lt_trans zero_lt_one hz_norm)]
    nlinarith [Real.one_lt_exp_iff.mpr hα, norm_pos_iff.mpr hz0]
  have hmlR := mittagLeffler_eq_hankelLogPolarIntegral_of_lt_exp hα hφ₁ hφ₂ β z hz_lt_expR
  let c₀ : ℂ := (α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((α : ℂ)⁻¹))
  let N : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w)
  let h : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * w)
  let F : ℂ → ℂ := fun w ↦ N w / (h w - z)
  have hN_diff : Differentiable ℂ N := fun _ ↦ by dsimp only [N]; fun_prop
  have hh_diff : Differentiable ℂ h := fun _ ↦ by dsimp only [h]; fun_prop
  have hh_w₀ : Complex.exp ((α : ℂ) * w₀) = z := by
    dsimp only [w₀]; rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul, Complex.exp_log hz0]
  have hh_deriv : deriv h w₀ = (α : ℂ) * z := by
    have hd : HasDerivAt h ((α : ℂ) * Complex.exp ((α : ℂ) * w₀)) w₀ := by
      have h1 := ((hasDerivAt_id w₀).const_mul (α : ℂ)).cexp
      exact h1.congr_deriv (by simp [mul_comm])
    rw [hd.deriv, hh_w₀]
  have hN_w₀ : N w₀ = c₀ * ((α : ℂ) * z) := by
    have hexp1 : Complex.exp w₀ = z ^ ((α : ℂ)⁻¹) := by
      dsimp only [w₀]; rw [Complex.cpow_def_of_ne_zero hz0, mul_comm]
    have hexp2 : Complex.exp ((1 + (α : ℂ) - β) * w₀) = z * z ^ ((1 - β) / (α : ℂ)) := by
      have harg : (1 + (α : ℂ) - β) * w₀ = Complex.log z * (1 + (1 - β) / (α : ℂ)) := by
        dsimp only [w₀]; field_simp [hα_ne]; ring
      rw [harg, ← Complex.cpow_def_of_ne_zero hz0, Complex.cpow_add _ _ hz0, Complex.cpow_one]
    dsimp only [N, c₀]
    rw [Complex.exp_add, hexp1, hexp2]
    field_simp [hα_ne]
  let U : Set ℂ := {w : ℂ | |w.im| < π / α}
  have hmemU : ∀ x y : ℝ, |y| ≤ φ → ((x : ℂ) + (y : ℂ) * I) ∈ U := by
    intro x y hy
    change |((x : ℂ) + (y : ℂ) * I).im| < π / α
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, add_zero, zero_add]
    exact lt_of_le_of_lt hy ((lt_div_iff₀ hα).mpr (by linarith))
  have hh_inj : ∀ w ∈ U, h w = z → w = w₀ := by
    intro w hw hhw
    have him : |((α : ℂ) * w).im| < π := by
      have h1 : ((α : ℂ) * w).im = α * w.im := by simp [Complex.mul_im]
      rw [h1, abs_mul, abs_of_pos hα, mul_comm]
      exact (lt_div_iff₀ hα).mp hw
    have hlog : Complex.log (h w) = (α : ℂ) * w := by
      dsimp only [h]
      exact Complex.log_exp (neg_lt_of_abs_lt him) (abs_lt.mp him).2.le
    rw [hhw] at hlog
    dsimp only [w₀]
    rw [hlog, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
  let H : ℂ → ℂ := dslope h w₀
  have hH_diff : Differentiable ℂ H :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ w₀))).mpr
        hh_diff.differentiableOn)
  have hH_ne : ∀ w ∈ U, H w ≠ 0 := by
    intro w hw
    rcases eq_or_ne w w₀ with rfl | hne
    · dsimp only [H]; rw [dslope_same, hh_deriv]; exact mul_ne_zero hα_ne hz0
    · dsimp only [H, h]; rw [dslope_of_ne _ hne, slope_def_field, hh_w₀]
      exact div_ne_zero (sub_ne_zero.mpr fun h1 ↦ hne (hh_inj w hw h1)) (sub_ne_zero.mpr hne)
  let M : ℂ → ℂ := fun w ↦ N w - c₀ * H w
  have hM_diff : Differentiable ℂ M := hN_diff.sub (hH_diff.const_mul c₀)
  have hM_w₀ : M w₀ = 0 := by
    dsimp only [M, H]; rw [dslope_same, hh_deriv, hN_w₀, sub_self]
  let G : ℂ → ℂ := fun w ↦ dslope M w₀ w / H w
  have hG_diff : DifferentiableOn ℂ G U :=
    (differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ w₀))).mpr
        hM_diff.differentiableOn)).differentiableOn.div hH_diff.differentiableOn hH_ne
  have hrect_sub : Set.uIcc (0 : ℝ) R ×ℂ Set.uIcc (-φ) φ ⊆ U := by
    rintro w ⟨_, hw_im⟩
    simp only [Set.mem_preimage, Set.uIcc_of_le (by linarith : -φ ≤ φ)] at hw_im
    change |w.im| < π / α
    exact lt_of_le_of_lt (abs_le.mpr hw_im) ((lt_div_iff₀ hα).mpr (by linarith))
  have hG_int : (∫ x : ℝ in (0 : ℝ)..R, G ((x : ℂ) + ((-φ : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, G ((x : ℂ) + (φ : ℂ) * I)) +
      I * (∫ y : ℝ in -φ..φ, G ((R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in -φ..φ, G ((0 : ℝ) + (y : ℂ) * I)) = 0 := by
    simpa [smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨0, -φ⟩ ⟨R, φ⟩
        (hG_diff.mono hrect_sub)
  have hFG : ∀ w ∈ U, w ≠ w₀ → F w = G w + c₀ * (w - w₀)⁻¹ := by
    intro w hw hne
    have hHw : H w = (h w - z) / (w - w₀) := by
      dsimp only [H, h]; rw [dslope_of_ne _ hne, slope_def_field, hh_w₀]
    have hGw : G w = (M w - M w₀) / ((w - w₀) * H w) := by
      dsimp only [G]; rw [dslope_of_ne _ hne, slope_def_field, div_div]
    have hden1 : w - w₀ ≠ 0 := sub_ne_zero.mpr hne
    have hden2 : H w ≠ 0 := hH_ne w hw
    have hden3 : h w - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hne (hh_inj w hw h1)
    rw [hGw, hM_w₀, sub_zero]; dsimp only [F, M]; rw [hHw]; field_simp [hden1, hden2, hden3]; ring
  have hpole := integral_boundary_rect_sub_center_inv hw₀_re_pos hR_gt
    (abs_lt.mp hw₀_im_abs).1 (abs_lt.mp hw₀_im_abs).2
  have hF_rect : (∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + ((-φ : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (φ : ℂ) * I)) +
      I * (∫ y : ℝ in -φ..φ, F ((R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in -φ..φ, F ((0 : ℝ) + (y : ℂ) * I)) =
      c₀ * (2 * (π : ℂ) * I) := by
    have hhor : ∀ σ : ℝ, |σ| = φ →
        (∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (σ : ℂ) * I)) =
          (∫ x : ℝ in (0 : ℝ)..R, G ((x : ℂ) + (σ : ℂ) * I)) +
            c₀ * (∫ x : ℝ in (0 : ℝ)..R, ((x : ℂ) + (σ : ℂ) * I - w₀)⁻¹) := by
      intro σ hσ
      have hne_x : ∀ x : ℝ, (x : ℂ) + (σ : ℂ) * I ≠ w₀ := by
        intro x heq; have := congrArg Complex.im heq; simp at this
        rcases abs_eq hφ_pos.le |>.mp hσ with rfl | rfl <;> linarith [abs_lt.mp hw₀_im_abs]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · exact intervalIntegral.integral_congr fun x _ ↦
          hFG _ (hmemU x σ hσ.le) (hne_x x)
      · exact (hG_diff.continuousOn.comp (by fun_prop) fun x _ ↦
          hmemU x σ hσ.le).intervalIntegrable
      · refine ContinuousOn.intervalIntegrable (fun x _ ↦ ?_)
        have hc : Continuous (fun t : ℝ ↦ (t : ℂ) + (σ : ℂ) * I - w₀) :=
          (Complex.continuous_ofReal.add continuous_const).sub continuous_const
        exact (continuousAt_const.mul
          (hc.continuousAt.inv₀ (sub_ne_zero.mpr (hne_x x)))).continuousWithinAt
    have hvert : ∀ x₀ : ℝ, x₀ ≠ w₀.re →
        (∫ y : ℝ in -φ..φ, F ((x₀ : ℂ) + (y : ℂ) * I)) =
          (∫ y : ℝ in -φ..φ, G ((x₀ : ℂ) + (y : ℂ) * I)) +
            c₀ * (∫ y : ℝ in -φ..φ, ((x₀ : ℂ) + (y : ℂ) * I - w₀)⁻¹) := by
      intro x₀ hx₀
      have hne_y : ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I ≠ w₀ := by
        intro y heq; exact hx₀ (by simpa using congrArg Complex.re heq)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact hFG _ (hmemU x₀ y (abs_le.mpr hy)) (hne_y y)
      · refine (hG_diff.continuousOn.comp (by fun_prop) fun y hy ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact hmemU x₀ y (abs_le.mpr hy)
      · refine ContinuousOn.intervalIntegrable (fun y _ ↦ ?_)
        have hc : Continuous (fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * I - w₀) :=
          (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
        exact (continuousAt_const.mul
          (hc.continuousAt.inv₀ (sub_ne_zero.mpr (hne_y y)))).continuousWithinAt
    rw [hhor (-φ) (by simp [abs_of_pos hφ_pos]), hhor φ (abs_of_pos hφ_pos),
      hvert R (by linarith), hvert 0 (by linarith)]
    linear_combination hG_int + c₀ * hpole
  have hneg_eq : (fun u : ℝ ↦ F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) =
      fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I) := by ext u; simp [sub_eq_add_neg]
  rw [hneg_eq] at hF_rect
  have hint_ray : ∀ σ : ℝ, σ = φ ∨ σ = -φ →
      IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + (σ : ℂ) * I)) (Set.Ioi 0) := by
    intro σ hσ
    have hσ_abs : |σ| = φ := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hφ_pos]
    let c_pos : ℝ := Real.exp (α * R) - ‖z‖
    have hc_pos : 0 < c_pos := sub_pos.mpr hz_lt_expR
    have hdom : ∀ᶠ u : ℝ in atTop, ‖F ((u : ℂ) + (σ : ℂ) * I)‖ ≤
        ‖N ((u : ℂ) + (σ : ℂ) * I)‖ / c_pos := by
      filter_upwards [eventually_gt_atTop R] with u hu
      have h1 : Real.exp (α * R) ≤ ‖h ((u : ℂ) + (σ : ℂ) * I)‖ := by
        dsimp only [h]; rw [Complex.norm_exp]
        have hre : ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)).re = α * u := by simp [Complex.mul_re]
        rw [hre]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.le hα.le)
      have hrev := norm_sub_norm_le (h ((u : ℂ) + (σ : ℂ) * I)) z
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hc_pos (by dsimp only [c_pos]; linarith)
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hdom
    let B : ℝ := max 0 U₀
    have hcont_ray : ContinuousOn (fun u : ℝ ↦ F ((u : ℂ) + (σ : ℂ) * I)) (Set.Ici 0) := by
      intro u _
      have hne : h ((u : ℂ) + (σ : ℂ) * I) - z ≠ 0 := by
        intro h0
        have heq := hh_inj _ (hmemU u σ hσ_abs.le) (sub_eq_zero.mp h0)
        have := congrArg Complex.im heq; simp at this
        rcases hσ with rfl | rfl <;> linarith [abs_lt.mp hw₀_im_abs]
      have hline : Continuous (fun u : ℝ ↦ (u : ℂ) + (σ : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      exact ((hN_diff.continuous.comp hline).continuousAt.div
        (((hh_diff.continuous.comp hline).sub continuous_const).continuousAt)
        hne).continuousWithinAt
    have hc1 : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + (σ : ℂ) * I)) (Set.Ioc 0 B) :=
      (hcont_ray.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hc2 : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + (σ : ℂ) * I)) (Set.Ioi B) := by
      refine ((integrableOn_hankelRay hφ₁ hφ₂ B (1 + (α : ℂ) - β) σ hσ).norm.div_const
        c_pos).mono'
        ((hcont_ray.mono (Ioi_subset_Ici (le_max_left 0 U₀))).aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hU₀ u (le_trans (le_max_right 0 U₀) hu.le)
    rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left 0 U₀)]
    exact hc1.union hc2
  have hint_pos := hint_ray φ (Or.inl rfl)
  have hint_neg : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I)) (Set.Ioi 0) := by
    have h := hint_ray (-φ) (Or.inr rfl)
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp [sub_eq_add_neg]
  have hsplit_pos : (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)) =
      (∫ u in (0 : ℝ)..R, F ((u : ℂ) + (φ : ℂ) * I)) +
        (∫ u in Set.Ioi R, F ((u : ℂ) + (φ : ℂ) * I)) :=
    (intervalIntegral.integral_interval_add_Ioi hint_pos
      (hint_pos.mono_set (Set.Ioi_subset_Ioi hR_pos.le))).symm
  have hsplit_neg : (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)) =
      (∫ u in (0 : ℝ)..R, F ((u : ℂ) - (φ : ℂ) * I)) +
        (∫ u in Set.Ioi R, F ((u : ℂ) - (φ : ℂ) * I)) :=
    (intervalIntegral.integral_interval_add_Ioi hint_neg
      (hint_neg.mono_set (Set.Ioi_subset_Ioi hR_pos.le))).symm
  have hhankel_diff : hankelLogPolarIntegral 0 φ F - hankelLogPolarIntegral R φ F =
      -(c₀ * (2 * (π : ℂ) * I)) := by
    rw [hankelLogPolarIntegral_def, hankelLogPolarIntegral_def, hsplit_pos, hsplit_neg]
    linear_combination -hF_rect
  have h2pi : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  change mittagLeffler (α : ℂ) β z - c₀ = (2 * (π : ℂ) * I)⁻¹ * hankelLogPolarIntegral 0 φ F
  rw [hmlR]
  have h1 : hankelLogPolarIntegral R φ F - c₀ * (2 * (π : ℂ) * I) =
      hankelLogPolarIntegral 0 φ F := by
    linear_combination -hhankel_diff
  calc (2 * (π : ℂ) * I)⁻¹ * hankelLogPolarIntegral R φ F - c₀
      = (2 * (π : ℂ) * I)⁻¹ * (hankelLogPolarIntegral R φ F - c₀ * (2 * (π : ℂ) * I)) := by
        field_simp [h2pi]
    _ = (2 * (π : ℂ) * I)⁻¹ * hankelLogPolarIntegral 0 φ F := by rw [h1]

/-! ### Forward-Sector Denominator Lower Bounds and Compactness Helpers -/

private lemma norm_exp_alpha_sub_ge_of_cos_le {α δ : ℝ} (hα : 0 < α) (z w : ℂ)
    (hw_re : 0 ≤ w.re) (hcos : Real.cos (z.arg - α * w.im) ≤ Real.cos δ) :
    ((1 - Real.cos δ) / 2) * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * w) - z‖ := by
  let t : ℝ := Real.exp (α * w.re)
  let θ : ℝ := α * w.im
  have ht_ge : 1 ≤ t := Real.one_le_exp (mul_nonneg hα.le hw_re)
  have ht_nn : 0 ≤ t := by linarith
  have hexp : Complex.exp ((α : ℂ) * w) = (t : ℂ) * Complex.exp ((θ : ℂ) * I) := by
    dsimp only [t, θ]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  let c : ℝ := (1 - Real.cos δ) / 2
  let s : ℂ := -z * Complex.exp (-(θ : ℂ) * I)
  have hnorm_s : ‖s‖ = ‖z‖ := by
    dsimp only [s]
    rw [norm_mul, norm_neg, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_eq : ‖Complex.exp ((α : ℂ) * w) - z‖ = ‖s + (t : ℂ)‖ := by
    rw [hexp]
    have hfac : (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z =
        Complex.exp ((θ : ℂ) * I) * (s + (t : ℂ)) := by
      dsimp only [s]
      have hmul : Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z
          = (t : ℂ) * Complex.exp ((θ : ℂ) * I) -
              z * (Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I)) := by rw [hmul, mul_one]
        _ = _ := by ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hs_re : (2 * c - 1) * ‖s‖ ≤ s.re := by
    rw [hnorm_s]
    have hre_s : s.re = -‖z‖ * Real.cos (z.arg - θ) := by
      dsimp only [s]
      rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
        Real.cos_sub]
      ring
    rw [hre_s, show 2 * c - 1 = -Real.cos δ by dsimp only [c]; ring]
    nlinarith [norm_nonneg z]
  have hc_nn : 0 ≤ c := by dsimp only [c]; linarith [Real.cos_le_one δ]
  have hc_le1 : c ≤ 1 := by dsimp only [c]; linarith [Real.neg_one_le_cos δ]
  have hbd := Complex.mul_norm_add_le_norm_add_ofReal (t := t) hc_nn hc_le1 hs_re
  rw [hnorm_eq]
  calc c * (1 + ‖z‖)
      ≤ c * (‖z‖ + t) := mul_le_mul_of_nonneg_left (by linarith) hc_nn
    _ = c * (‖s‖ + t) := by rw [hnorm_s]
    _ ≤ _ := hbd

private lemma norm_exp_alpha_sub_ge_of_abs_arg_le {α φ r : ℝ} {z : ℂ}
    (hα : 0 < α) (hr_αφ : r < α * φ) (hαφ_pi : α * φ < π) (hz : |z.arg| ≤ r)
    {w : ℂ} (hw_re : 0 ≤ w.re) (hw_im : |w.im| = φ) :
    ((1 - Real.cos (α * φ - r)) / 2) * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * w) - z‖ := by
  have hθ_abs : |α * w.im| = α * φ := by rw [abs_mul, abs_of_pos hα, hw_im]
  have hcos : Real.cos (z.arg - α * w.im) ≤ Real.cos (α * φ - r) := by
    rw [← Real.cos_abs (z.arg - α * w.im)]
    have hlo : α * φ - r ≤ |z.arg - α * w.im| := by
      have h1 := abs_sub_abs_le_abs_sub (α * w.im) z.arg
      rw [abs_sub_comm] at h1
      linarith
    rcases le_or_gt |z.arg - α * w.im| π with hle | hgt
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle hlo
    · have hsum : |z.arg - α * w.im| ≤ r + α * φ :=
        (abs_sub z.arg (α * w.im)).trans (add_le_add hz hθ_abs.le)
      rw [← Real.cos_two_pi_sub |z.arg - α * w.im|]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  exact norm_exp_alpha_sub_ge_of_cos_le hα z w hw_re hcos

private lemma norm_exp_alpha_sub_ge_on_hankel {α φ r : ℝ} (hα : 0 < α)
    (hr₀ : 0 < r) (hr_αφ : r < α * φ) (hαφ_pi : α * φ < π) :
    ∃ c > 0, ∀ z : ℂ, 2 ≤ ‖z‖ → |z.arg| ≤ r →
      (∀ u : ℝ, 0 ≤ u → c * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z‖) ∧
      (∀ u : ℝ, 0 ≤ u → c * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z‖) ∧
      (∀ θ : ℝ, |θ| ≤ φ →
        c * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z‖) := by
  have hφ_pos : 0 < φ := pos_of_mul_pos_right (lt_trans hr₀ hr_αφ) hα.le
  have hcos_lt : Real.cos (α * φ - r) < 1 := by
    have hpos : 0 < α * φ - r := sub_pos.mpr hr_αφ
    have hlt : α * φ - r < π := by linarith
    calc Real.cos (α * φ - r) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos
      _ = 1 := Real.cos_zero
  let c : ℝ := min (1 / 3) ((1 - Real.cos (α * φ - r)) / 2)
  have hc : 0 < c := lt_min (by norm_num) (by linarith)
  refine ⟨c, hc, fun z hz_norm hz_arg ↦ ⟨?_, ?_, ?_⟩⟩
  · intro u hu
    have h1 := norm_exp_alpha_sub_ge_of_abs_arg_le hα hr_αφ hαφ_pi hz_arg
      (w := (u : ℂ) + (φ : ℂ) * I) (by simpa using hu) (by simp [abs_of_pos hφ_pos])
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) h1
  · intro u hu
    have h1 := norm_exp_alpha_sub_ge_of_abs_arg_le hα hr_αφ hαφ_pi hz_arg
      (w := (u : ℂ) - (φ : ℂ) * I) (by simpa using hu) (by simp [abs_of_pos hφ_pos])
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) h1
  · intro θ _
    have hexp_n : ‖Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hrev := norm_sub_norm_le z (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)))
    rw [norm_sub_rev, hexp_n] at hrev
    have h3 : (1 / 3 : ℝ) * (1 + ‖z‖) ≤ ‖z‖ - 1 := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (h3.trans hrev)

private lemma norm_integral_div_sub_le {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α : ℝ} (c₀ z : ℂ) {m : ℝ} (hm : 0 < m)
    (hlb : ∀ t ∈ s, m ≤ ‖Complex.exp ((α : ℂ) * γ t) - z‖)
    (hnum_int : IntegrableOn (fun t : ℝ ↦
      ‖Complex.exp (Complex.exp (γ t) + c₀ * γ t)‖) s) :
    ‖∫ t in s, Complex.exp (Complex.exp (γ t) + c₀ * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z)‖ ≤
      (∫ t in s, ‖Complex.exp (Complex.exp (γ t) + c₀ * γ t)‖) / m := by
  let num : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + c₀ * γ t)
  let den : ℝ → ℂ := fun t ↦ Complex.exp ((α : ℂ) * γ t)
  have hnum_cont : Continuous num := by dsimp only [num]; fun_prop
  have hden_cont : Continuous den := by dsimp only [den]; fun_prop
  have hcont : ContinuousOn (fun t ↦ num t / (den t - z)) s := fun t ht ↦
    ((hnum_cont.continuousAt).div ((hden_cont.continuousAt).sub continuousAt_const)
      (norm_pos_iff.mp (lt_of_lt_of_le hm (hlb t ht)))).continuousWithinAt
  have hint : IntegrableOn (fun t ↦ num t / (den t - z)) s := by
    refine (hnum_int.div_const m).mono' (hcont.aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb t ht)
  calc ‖∫ t in s, num t / (den t - z)‖
      ≤ ∫ t in s, ‖num t / (den t - z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in s, ‖num t‖ / m := by
        refine setIntegral_mono_on hint.norm (hnum_int.div_const m) hs fun t ht ↦ ?_
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb t ht)
    _ = (∫ t in s, ‖num t‖) / m := integral_div _ _

private lemma norm_hankelLogPolarIntegral_div_sub_le {α φ : ℝ}
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (c₀ z : ℂ) {m : ℝ} (hm : 0 < m)
    (hpos_lb : ∀ u : ℝ, 0 ≤ u → m ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z‖)
    (hneg_lb : ∀ u : ℝ, 0 ≤ u → m ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z‖)
    (harc_lb : ∀ θ : ℝ, |θ| ≤ φ → m ≤ ‖Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z‖) :
    ‖hankelLogPolarIntegral 0 φ (fun w ↦
      Complex.exp (Complex.exp w + c₀ * w) / (Complex.exp ((α : ℂ) * w) - z))‖ ≤
      ((∫ u in Set.Ioi (0 : ℝ),
          ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) + c₀ * ((u : ℂ) + (φ : ℂ) * I))‖) +
        (∫ u in Set.Ioi (0 : ℝ),
          ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) + c₀ * ((u : ℂ) - (φ : ℂ) * I))‖) +
        (∫ θ in Set.Ioc (-φ) φ,
          ‖Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
            c₀ * ((0 : ℝ) + (θ : ℂ) * I))‖)) / m := by
  have hle : -φ ≤ φ := by linarith [Real.pi_pos]
  have hbd_pos := norm_integral_div_sub_le measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * I) (by fun_prop) (α := α) c₀ z hm
    (fun u hu ↦ hpos_lb u hu.le)
    (integrableOn_hankelRay hφ₁ hφ₂ 0 c₀ φ (Or.inl rfl)).norm
  have hbd_neg := norm_integral_div_sub_le measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * I) (by fun_prop) (α := α) c₀ z hm
    (fun u hu ↦ hneg_lb u hu.le)
    (integrableOn_hankelNegRay hφ₁ hφ₂ 0 c₀).norm
  have hbd_arc : ‖I * ∫ θ in -φ..φ,
      Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) + c₀ * ((0 : ℝ) + (θ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z)‖ ≤
      (∫ θ in Set.Ioc (-φ) φ,
        ‖Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          c₀ * ((0 : ℝ) + (θ : ℂ) * I))‖) / m := by
    rw [norm_mul, Complex.norm_I, one_mul, intervalIntegral.integral_of_le hle]
    exact norm_integral_div_sub_le measurableSet_Ioc
      (γ := fun θ : ℝ ↦ (0 : ℝ) + (θ : ℂ) * I) (by fun_prop) (α := α) c₀ z hm
      (fun θ hθ ↦ harc_lb θ (abs_le.mpr ⟨hθ.1.le, hθ.2⟩))
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
  rw [hankelLogPolarIntegral_def]
  refine ((norm_add_le (_ : ℂ) _).trans (add_le_add_left (norm_sub_le (_ : ℂ) _) _)).trans ?_
  linarith [add_div (∫ u in Set.Ioi (0 : ℝ),
      ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) + c₀ * ((u : ℂ) + (φ : ℂ) * I))‖)
    (∫ u in Set.Ioi (0 : ℝ),
      ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) + c₀ * ((u : ℂ) - (φ : ℂ) * I))‖) m,
    add_div ((∫ u in Set.Ioi (0 : ℝ),
      ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) + c₀ * ((u : ℂ) + (φ : ℂ) * I))‖) +
      (∫ u in Set.Ioi (0 : ℝ),
        ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) + c₀ * ((u : ℂ) - (φ : ℂ) * I))‖))
      (∫ θ in Set.Ioc (-φ) φ,
        ‖Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) + c₀ * ((0 : ℝ) + (θ : ℂ) * I))‖) m]

private lemma inv_two_pi_mul_inv_norm_div_le {c J : ℝ} (hc : 0 < c) (hJ : 0 ≤ J)
    {z : ℂ} (hz1 : 1 ≤ ‖z‖) :
    (2 * π)⁻¹ * (‖z‖⁻¹ * (J / (c * (1 + ‖z‖)))) ≤ ((π * c)⁻¹ * J) / (1 + ‖z‖ ^ 2) := by
  have hz0 : ‖z‖ ≠ 0 := by linarith
  have hsq : 1 + ‖z‖ ^ 2 ≤ 2 * (‖z‖ * (1 + ‖z‖)) := by nlinarith
  have h1 : 2 * π ≠ 0 := by positivity
  have h2 : c ≠ 0 := hc.ne'
  have h3 : 1 + ‖z‖ ≠ 0 := by positivity
  have heq1 : (2 * π)⁻¹ * (‖z‖⁻¹ * (J / (c * (1 + ‖z‖)))) =
      J / (2 * π * c * (‖z‖ * (1 + ‖z‖))) := by field_simp [h1, h2, hz0, h3]
  have heq2 : ((π * c)⁻¹ * J) / (1 + ‖z‖ ^ 2) =
      (2 * J) / (2 * π * c * (1 + ‖z‖ ^ 2)) := by field_simp [h1, h2]
  rw [heq1, heq2, div_le_div_iff₀ (by positivity) (by positivity)]
  calc J * (2 * π * c * (1 + ‖z‖ ^ 2))
      ≤ J * (2 * π * c * (2 * (‖z‖ * (1 + ‖z‖)))) := by gcongr
    _ = 2 * J * (2 * π * c * (‖z‖ * (1 + ‖z‖))) := by ring

private lemma exists_norm_sub_exp_le_on_annulus {α : ℝ} (hα : 0 < α) (β : ℂ)
    {r : ℝ} (hr₀ : 0 < r) (hr_pi : r < π) :
    ∃ M > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → |z.arg| ≤ r →
      ‖mittagLeffler (α : ℂ) β z -
        (α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((α : ℂ)⁻¹))‖ ≤ M := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 2 ∩
    ({z : ℂ | 1 ≤ ‖z‖} ∩ {z : ℂ | Real.cos r * ‖z‖ ≤ z.re})
  have harg_closed : IsClosed {z : ℂ | Real.cos r * ‖z‖ ≤ z.re} :=
    isClosed_le (continuous_const.mul continuous_norm) Complex.continuous_re
  have hnorm_closed : IsClosed {z : ℂ | 1 ≤ ‖z‖} :=
    isClosed_le continuous_const continuous_norm
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 2).inter_right (hnorm_closed.inter harg_closed)
  have hK_slit : ∀ z ∈ K, z ∈ Complex.slitPlane := by
    intro z hz
    have hz_norm : 1 ≤ ‖z‖ := hz.2.1
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz_norm)
    have hz_arg : |z.arg| ≤ r := by
      have hre : ‖z‖ * Real.cos r ≤ ‖z‖ * Real.cos z.arg := by
        rw [Complex.norm_mul_cos_arg, mul_comm]; exact hz.2.2
      have hcos : Real.cos r ≤ Real.cos z.arg :=
        le_of_mul_le_mul_left hre (norm_pos_iff.mpr hz0)
      rw [← Real.cos_abs z.arg] at hcos
      exact (Real.strictAntiOn_cos.le_iff_ge ⟨hr₀.le, hr_pi.le⟩
        ⟨abs_nonneg z.arg, Complex.abs_arg_le_pi z⟩).mp hcos
    exact Complex.mem_slitPlane_of_abs_arg_lt (lt_of_le_of_lt hz_arg hr_pi) hz0
  let f : ℂ → ℂ := fun z ↦ mittagLeffler (α : ℂ) β z -
    (α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((α : ℂ)⁻¹))
  have hf_cont : ContinuousOn f K := by
    have hml : ContinuousOn (mittagLeffler (α : ℂ) β) K :=
      (analyticOnNhd_mittagLeffler (α := (α : ℂ)) (by simpa using hα) β).continuousOn.mono
        (subset_univ _)
    have hlog : ContinuousOn Complex.log K :=
      fun z hz ↦ (Complex.hasDerivAt_log (hK_slit z hz)).continuousAt.continuousWithinAt
    have hcp : ∀ γ : ℂ, ContinuousOn (fun z : ℂ ↦ z ^ γ) K := fun γ ↦
      (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const (c := γ)).mul hlog)).congr fun z hz ↦ by
          rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hK_slit z hz)), mul_comm]
          rfl
    exact hml.sub ((continuousOn_const.mul (hcp ((1 - β) / (α : ℂ)))).mul
      (Complex.continuous_exp.comp_continuousOn (hcp ((α : ℂ)⁻¹))))
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hf_cont
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz1 hz2 hz_arg ↦ ?_⟩
  have hzK : z ∈ K := by
    refine ⟨by rwa [Metric.mem_closedBall, dist_zero_right], hz1, ?_⟩
    change Real.cos r * ‖z‖ ≤ z.re
    rw [← Complex.norm_mul_cos_arg z, mul_comm (Real.cos r)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    rw [← Real.cos_abs z.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (x := |z.arg|) (y := r)
      (abs_nonneg z.arg) hr_pi.le hz_arg
  exact (hM₀ z hzK).trans (le_max_left _ _)

private lemma exists_contour_angle_of_lt_min {α r : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hr : r < min π (π * α)) :
    ∃ φ : ℝ, π / 2 < φ ∧ φ < π ∧ r < α * φ ∧ α * φ < π := by
  have hr_pi : r < π := lt_of_lt_of_le hr (min_le_left _ _)
  have hr_pa : r < π * α := lt_of_lt_of_le hr (min_le_right _ _)
  let φ : ℝ := (max (π / 2) (r / α) + min π (π / α)) / 2
  have hpi2_min : π / 2 < min π (π / α) :=
    lt_min (by linarith [Real.pi_pos]) ((lt_div_iff₀ hα).mpr (by nlinarith [Real.pi_pos]))
  have hra_min : r / α < min π (π / α) :=
    lt_min ((div_lt_iff₀ hα).mpr (by linarith)) ((div_lt_div_iff_of_pos_right hα).mpr hr_pi)
  have hmax_lt : max (π / 2) (r / α) < min π (π / α) := max_lt hpi2_min hra_min
  have hφ₁ : π / 2 < φ :=
    lt_of_le_of_lt (le_max_left (π / 2) (r / α)) (by dsimp only [φ]; linarith)
  have hφ₂ : φ < π :=
    lt_of_lt_of_le (by dsimp only [φ]; linarith) (min_le_left π (π / α))
  have hr_αφ : r < α * φ := by
    have h1 : r / α < φ :=
      lt_of_le_of_lt (le_max_right (π / 2) (r / α)) (by dsimp only [φ]; linarith)
    rwa [div_lt_iff₀ hα, mul_comm] at h1
  have hαφ_pi : α * φ < π := by
    have h1 : φ < π / α :=
      lt_of_lt_of_le (by dsimp only [φ]; linarith) (min_le_right π (π / α))
    rwa [lt_div_iff₀ hα, mul_comm] at h1
  exact ⟨φ, hφ₁, hφ₂, hr_αφ, hαφ_pi⟩

/-! ### Large-Argument Exponential Asymptotic Expansion (`0 < α < 2`) -/

/-- **Large-argument exponential asymptotic expansion of $E_{\alpha, \beta}(z)$**: for
$0 < \alpha < 2$, $\beta \in \mathbb{C}$, and any angle $r$ satisfying
$0 < r < \min(\pi, \pi \alpha / 2)$, there exists $C > 0$ such that
$$\|E_{\alpha, \beta}(z) - \alpha^{-1} z^{(1 - \beta)/\alpha} \exp(z^{1/\alpha})\|
  \le \frac{C}{1 + \|z\|}$$
for all $z \in \mathbb{C}$ with $\|z\| \ge 1$ and $|\arg z| \le r$. -/
theorem exists_norm_mittagLeffler_sub_exp_le {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (β : ℂ) {r : ℝ} (hr₀ : 0 < r) (hr : r < min π (π * α / 2)) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |z.arg| ≤ r →
      ‖mittagLeffler (α : ℂ) β z -
        (α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((α : ℂ)⁻¹))‖ ≤
        C / (1 + ‖z‖) := by
  have hr_pi : r < π := lt_of_lt_of_le hr (min_le_left _ _)
  have hr_pa : r < min π (π * α) :=
    lt_min hr_pi (by linarith [lt_of_lt_of_le hr (min_le_right _ _), mul_pos Real.pi_pos hα])
  obtain ⟨φ, hφ₁, hφ₂, hr_αφ, hαφ_pi⟩ := exists_contour_angle_of_lt_min hα hα2 hr_pa
  obtain ⟨M₁, hM₁, hbd_ann⟩ := exists_norm_sub_exp_le_on_annulus hα β hr₀ hr_pi
  obtain ⟨c, hc, hdenom⟩ := norm_exp_alpha_sub_ge_on_hankel hα hr₀ hr_αφ hαφ_pi
  let J : ℝ :=
    (∫ u in Set.Ioi (0 : ℝ),
      ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
        (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I))‖) +
    (∫ u in Set.Ioi (0 : ℝ),
      ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
        (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I))‖) +
    (∫ θ in Set.Ioc (-φ) φ,
      ‖Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
        (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I))‖)
  let C : ℝ := max (3 * M₁) ((2 * π * c)⁻¹ * J)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z hz1 hz_arg ↦ ?_⟩
  rcases le_or_gt ‖z‖ 2 with hz2 | hz2
  · have h1 := hbd_ann z hz1 hz2 hz_arg
    have h2 : M₁ ≤ (3 * M₁) / (1 + ‖z‖) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · rw [mittagLeffler_sub_exp_eq_hankel hα hφ₁ hφ₂ hαφ_pi hr_αφ β (by linarith) hz_arg,
      norm_mul, norm_inv]
    have h2pi_norm : ‖(2 : ℂ) * (π : ℂ) * I‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [h2pi_norm]
    obtain ⟨hpos_lb, hneg_lb, harc_lb⟩ := hdenom z hz2.le hz_arg
    have hbd := norm_hankelLogPolarIntegral_div_sub_le hφ₁ hφ₂ (1 + (α : ℂ) - β) z
      (mul_pos hc (by positivity)) hpos_lb hneg_lb harc_lb
    have hfinal : (2 * π)⁻¹ * (J / (c * (1 + ‖z‖))) = ((2 * π * c)⁻¹ * J) / (1 + ‖z‖) := by
      have h1 : 2 * π ≠ 0 := by positivity
      have h2 : c ≠ 0 := hc.ne'
      have h3 : 1 + ‖z‖ ≠ 0 := by positivity
      field_simp [h1, h2, h3]
    have hstep1 := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ (2 * π)⁻¹)
    have hstep2 : ((2 * π * c)⁻¹ * J) / (1 + ‖z‖) ≤ C / (1 + ‖z‖) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith [hfinal ▸ hstep1]

/-! ### Diagonal Quadratic Remainder Bound and Global Bound (`β = α`, `0 < α < 1`) -/

private lemma hankel_self_eq_inv_mul {α φ : ℝ}
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) {z : ℂ} (hz0 : z ≠ 0)
    (hpos_ne : ∀ u : ℝ, 0 < u → Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z ≠ 0)
    (hneg_ne : ∀ u : ℝ, 0 < u → Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z ≠ 0)
    (harc_ne : ∀ θ : ℝ, θ ∈ Set.uIcc (-φ) φ →
      Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z ≠ 0)
    (hpos_int : IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
        (1 + (α : ℂ)) * ((u : ℂ) + (φ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z)) (Set.Ioi 0))
    (hneg_int : IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
        (1 + (α : ℂ)) * ((u : ℂ) - (φ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z)) (Set.Ioi 0)) :
    hankelLogPolarIntegral 0 φ (fun w ↦
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - (α : ℂ)) * w) /
        (Complex.exp ((α : ℂ) * w) - z)) =
      z⁻¹ * hankelLogPolarIntegral 0 φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (α : ℂ)) * w) /
          (Complex.exp ((α : ℂ) * w) - z)) := by
  have hsplit_pt : ∀ w : ℂ, Complex.exp ((α : ℂ) * w) - z ≠ 0 →
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - (α : ℂ)) * w) /
        (Complex.exp ((α : ℂ) * w) - z) =
      (-z⁻¹) * Complex.exp (Complex.exp w + (1 - (0 : ℂ)) * w) +
        z⁻¹ * (Complex.exp (Complex.exp w + (1 + (α : ℂ)) * w) /
          (Complex.exp ((α : ℂ) * w) - z)) := by
    intro w hden
    have hexp1 : Complex.exp (Complex.exp w + (1 + (α : ℂ) - (α : ℂ)) * w) =
        Complex.exp (Complex.exp w + w) := by congr 2; ring
    have hexp2 : Complex.exp (Complex.exp w + (1 - (0 : ℂ)) * w) =
        Complex.exp (Complex.exp w + w) := by congr 2; ring
    have hexp3 : Complex.exp (Complex.exp w + (1 + (α : ℂ)) * w) =
        Complex.exp (Complex.exp w + w) * Complex.exp ((α : ℂ) * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp1, hexp2, hexp3, div_eq_mul_inv, div_eq_mul_inv]
    have h1 : (Complex.exp ((α : ℂ) * w) - z) * (Complex.exp ((α : ℂ) * w) - z)⁻¹ = 1 :=
      mul_inv_cancel₀ hden
    have h2 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    linear_combination -Complex.exp (Complex.exp w + w) * z⁻¹ * h1 -
      Complex.exp (Complex.exp w + w) * (Complex.exp ((α : ℂ) * w) - z)⁻¹ * h2
  have hray_eq : ∀ σ : ℝ, (σ = φ ∨ σ = -φ) →
      (∀ u ∈ Set.Ioi (0 : ℝ), Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z ≠ 0) →
      IntegrableOn (fun u : ℝ ↦
        Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
          (1 + (α : ℂ)) * ((u : ℂ) + (σ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z)) (Set.Ioi 0) →
      (∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
          (1 + (α : ℂ) - (α : ℂ)) * ((u : ℂ) + (σ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z)) =
        (-z⁻¹) * (∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
            (1 - (0 : ℂ)) * ((u : ℂ) + (σ : ℂ) * I))) +
        z⁻¹ * (∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
            (1 + (α : ℂ)) * ((u : ℂ) + (σ : ℂ) * I)) /
            (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z)) := by
    intro σ hσ hne hint
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrableOn_hankelRay hφ₁ hφ₂ 0 (1 - (0 : ℂ)) σ hσ).const_mul _)
        (hint.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hsplit_pt _ (hne u hu)
  have hpos_eq := hray_eq φ (Or.inl rfl) hpos_ne hpos_int
  have hneg_eq := by
    have h := hray_eq (-φ) (Or.inr rfl)
      (fun u hu ↦ by simpa [sub_eq_add_neg] using hneg_ne u hu)
      (by simpa [sub_eq_add_neg] using hneg_int)
    simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h
  have harc_eq : (∫ θ in -φ..φ,
      Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
        (1 + (α : ℂ) - (α : ℂ)) * ((0 : ℝ) + (θ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z)) =
      (-z⁻¹) * (∫ θ in -φ..φ,
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 - (0 : ℂ)) * ((0 : ℝ) + (θ : ℂ) * I))) +
      z⁻¹ * (∫ θ in -φ..φ,
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 + (α : ℂ)) * ((0 : ℝ) + (θ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z)) := by
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦
        (-z⁻¹) * Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 - (0 : ℂ)) * ((0 : ℝ) + (θ : ℂ) * I))) volume (-φ) φ :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦
        z⁻¹ * (Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 + (α : ℂ)) * ((0 : ℝ) + (θ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z))) volume (-φ) φ := by
      refine ContinuousOn.intervalIntegrable (fun θ hθ ↦ ?_)
      have hc_num : Continuous (fun t : ℝ ↦ Complex.exp (Complex.exp ((0 : ℝ) + (t : ℂ) * I) +
          (1 + (α : ℂ)) * ((0 : ℝ) + (t : ℂ) * I))) := by fun_prop
      have hc_den : Continuous (fun t : ℝ ↦
          Complex.exp ((α : ℂ) * ((0 : ℝ) + (t : ℂ) * I)) - z) := by fun_prop
      exact (continuousAt_const.mul (hc_num.continuousAt.div hc_den.continuousAt
        (harc_ne θ hθ))).continuousWithinAt
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun θ hθ ↦ hsplit_pt _ (harc_ne θ hθ)
  have hgam0 : hankelLogPolarIntegral 0 φ
      (fun w ↦ Complex.exp (Complex.exp w + (1 - (0 : ℂ)) * w)) = 0 := by
    have h1 := inv_Gamma_eq_hankelLogPolarIntegral 0 hφ₁ hφ₂ 0
    rw [Complex.Gamma_zero, inv_zero] at h1
    have h2pi : (2 * (π : ℂ) * I)⁻¹ ≠ 0 :=
      inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    exact (mul_eq_zero.mp h1.symm).resolve_left h2pi
  rw [hankelLogPolarIntegral_def, hpos_eq, hneg_eq, harc_eq, hankelLogPolarIntegral_def]
  rw [hankelLogPolarIntegral_def] at hgam0
  linear_combination (-z⁻¹) * hgam0

private lemma integrableOn_hankel_self_rays {α φ : ℝ}
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) {z : ℂ} {m : ℝ} (hm : 0 < m)
    (hpos_lb : ∀ u : ℝ, 0 ≤ u → m ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z‖)
    (hneg_lb : ∀ u : ℝ, 0 ≤ u → m ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z‖) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
        (1 + (α : ℂ)) * ((u : ℂ) + (φ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z)) (Set.Ioi 0) ∧
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
        (1 + (α : ℂ)) * ((u : ℂ) - (φ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z)) (Set.Ioi 0) := by
  have hray : ∀ σ : ℝ, (σ = φ ∨ σ = -φ) →
      (∀ u : ℝ, 0 ≤ u → m ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z‖) →
      IntegrableOn (fun u : ℝ ↦
        Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
          (1 + (α : ℂ)) * ((u : ℂ) + (σ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z)) (Set.Ioi 0) := by
    intro σ hσ hlb
    have hcont : ContinuousOn (fun u : ℝ ↦
        Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
          (1 + (α : ℂ)) * ((u : ℂ) + (σ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z)) (Set.Ici 0) := by
      intro u hu
      have hline : Continuous (fun t : ℝ ↦ (t : ℂ) + (σ : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      have hc1 : Continuous (fun t : ℝ ↦ Complex.exp (Complex.exp ((t : ℂ) + (σ : ℂ) * I) +
          (1 + (α : ℂ)) * ((t : ℂ) + (σ : ℂ) * I))) := by fun_prop
      have hc2 : Continuous (fun t : ℝ ↦
          Complex.exp ((α : ℂ) * ((t : ℂ) + (σ : ℂ) * I)) - z) := by fun_prop
      exact (hc1.continuousAt.div hc2.continuousAt
        (norm_pos_iff.mp (lt_of_lt_of_le hm (hlb u hu)))).continuousWithinAt
    refine ((integrableOn_hankelRay hφ₁ hφ₂ 0 (1 + (α : ℂ)) σ hσ).norm.div_const m).mono'
      ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb u hu.le)
  refine ⟨hray φ (Or.inl rfl) hpos_lb, ?_⟩
  have hneg := hray (-φ) (Or.inr rfl) fun u hu ↦ by
    simpa [sub_eq_add_neg] using hneg_lb u hu
  refine hneg.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [sub_eq_add_neg]

private noncomputable def hankelSelfTail (α φ : ℝ) : ℝ :=
  (∫ u in Set.Ioi (0 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
      (1 + (α : ℂ)) * ((u : ℂ) + (φ : ℂ) * I))‖) +
  (∫ u in Set.Ioi (0 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
      (1 + (α : ℂ)) * ((u : ℂ) - (φ : ℂ) * I))‖) +
  (∫ θ in Set.Ioc (-φ) φ,
    ‖Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
      (1 + (α : ℂ)) * ((0 : ℝ) + (θ : ℂ) * I))‖)

private lemma norm_inv_two_pi_mul_hankel_self_le {α φ c : ℝ}
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (hc : 0 < c) {z : ℂ} (hz1 : 1 ≤ ‖z‖)
    (hpos_lb : ∀ u : ℝ, 0 ≤ u →
      c * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z‖)
    (hneg_lb : ∀ u : ℝ, 0 ≤ u →
      c * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z‖)
    (harc_lb : ∀ θ : ℝ, |θ| ≤ φ →
      c * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z‖) :
    ‖(2 * (π : ℂ) * I)⁻¹ * hankelLogPolarIntegral 0 φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (α : ℂ) - (α : ℂ)) * w) /
          (Complex.exp ((α : ℂ) * w) - z))‖ ≤
      ((π * c)⁻¹ * hankelSelfTail α φ) / (1 + ‖z‖ ^ 2) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz1)
  have hcz_pos : 0 < c * (1 + ‖z‖) := mul_pos hc (by positivity)
  obtain ⟨hpos_int, hneg_int⟩ :=
    integrableOn_hankel_self_rays hφ₁ hφ₂ hcz_pos hpos_lb hneg_lb
  rw [hankel_self_eq_inv_mul hφ₁ hφ₂ hz0
      (fun u hu ↦ norm_pos_iff.mp (lt_of_lt_of_le hcz_pos (hpos_lb u hu.le)))
      (fun u hu ↦ norm_pos_iff.mp (lt_of_lt_of_le hcz_pos (hneg_lb u hu.le)))
      (fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact norm_pos_iff.mp (lt_of_lt_of_le hcz_pos (harc_lb θ (abs_le.mpr hθ))))
      hpos_int hneg_int,
    norm_mul, norm_mul, norm_inv, norm_inv, mul_assoc]
  have h2pi_norm : ‖(2 : ℂ) * ((π : ℂ) * I)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2pi_norm]
  have hbd := norm_hankelLogPolarIntegral_div_sub_le hφ₁ hφ₂ (1 + (α : ℂ)) z
    hcz_pos hpos_lb hneg_lb harc_lb
  unfold hankelSelfTail
  have hstep1 := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ (2 * π)⁻¹ * ‖z‖⁻¹)
  simp only [mul_assoc] at hstep1
  exact hstep1.trans (inv_two_pi_mul_inv_norm_div_le hc
    (add_nonneg (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (integral_nonneg fun _ ↦ norm_nonneg _)) (integral_nonneg fun _ ↦ norm_nonneg _)) hz1)

private lemma exists_norm_mittagLeffler_self_sub_exp_le_sq_of_lt_min {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {r : ℝ} (hr₀ : 0 < r) (hr : r < min π (π * α)) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |z.arg| ≤ r →
      ‖mittagLeffler (α : ℂ) (α : ℂ) z -
        (α : ℂ)⁻¹ * z ^ (((1 - α) / α : ℝ) : ℂ) * Complex.exp (z ^ ((α⁻¹ : ℝ) : ℂ))‖ ≤
        C / (1 + ‖z‖ ^ 2) := by
  have hr_pi : r < π := lt_of_lt_of_le hr (min_le_left _ _)
  obtain ⟨φ, hφ₁, hφ₂, hr_αφ, hαφ_pi⟩ := exists_contour_angle_of_lt_min hα (by linarith) hr
  obtain ⟨M₁, hM₁, hbd_ann⟩ := exists_norm_sub_exp_le_on_annulus hα (α : ℂ) hr₀ hr_pi
  obtain ⟨c, hc, hdenom⟩ := norm_exp_alpha_sub_ge_on_hankel hα hr₀ hr_αφ hαφ_pi
  let C : ℝ := max (5 * M₁) ((π * c)⁻¹ * hankelSelfTail α φ)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z hz1 hz_arg ↦ ?_⟩
  have hcast_eq :
      mittagLeffler (α : ℂ) (α : ℂ) z -
        (α : ℂ)⁻¹ * z ^ (((1 - α) / α : ℝ) : ℂ) * Complex.exp (z ^ ((α⁻¹ : ℝ) : ℂ)) =
      mittagLeffler (α : ℂ) (α : ℂ) z -
        (α : ℂ)⁻¹ * z ^ ((1 - (α : ℂ)) / (α : ℂ)) * Complex.exp (z ^ ((α : ℂ)⁻¹)) := by
    push_cast; rfl
  rw [hcast_eq]
  rcases le_or_gt ‖z‖ 2 with hz2 | hz2
  · have h1 := hbd_ann z hz1 hz2 hz_arg
    have hsq : 1 + ‖z‖ ^ 2 ≤ 5 := by nlinarith [norm_nonneg z]
    have h2 : M₁ ≤ (5 * M₁) / (1 + ‖z‖ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [hM₁.le, hsq]
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · obtain ⟨hpos_lb, hneg_lb, harc_lb⟩ := hdenom z hz2.le hz_arg
    rw [mittagLeffler_sub_exp_eq_hankel hα hφ₁ hφ₂ hαφ_pi hr_αφ (α : ℂ) (by linarith) hz_arg]
    exact (norm_inv_two_pi_mul_hankel_self_le hφ₁ hφ₂ hc hz1 hpos_lb hneg_lb harc_lb).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma exists_norm_mittagLeffler_self_le_sq_of_abs_arg_ge {α r : ℝ} (hα : 0 < α)
    (hr₁ : π * α / 2 < r) (hr₂ : r < min π (π * α)) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → r ≤ |z.arg| →
      ‖mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ C / (1 + ‖z‖ ^ 2) := by
  have hr_pi : r < π := lt_of_lt_of_le hr₂ (min_le_left _ _)
  let φ : ℝ := (π / 2 + min π (r / α)) / 2
  have hpi2_lt : π / 2 < min π (r / α) :=
    lt_min (by linarith [Real.pi_pos]) ((lt_div_iff₀ hα).mpr (by linarith))
  have hφ₁ : π / 2 < φ := by dsimp only [φ]; linarith
  have hφ₂ : φ < π := by dsimp only [φ]; linarith [min_le_left π (r / α)]
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hαφ_r : α * φ < r := by
    have h1 : φ < r / α := by dsimp only [φ]; linarith [min_le_right π (r / α)]
    rwa [lt_div_iff₀ hα, mul_comm] at h1
  have hαφ_pi : α * φ < π := lt_trans hαφ_r hr_pi
  have hcos_lt : Real.cos (r - α * φ) < 1 := by
    have hpos : 0 < r - α * φ := sub_pos.mpr hαφ_r
    have hlt : r - α * φ < π := by linarith [mul_pos hα hφ_pos]
    calc Real.cos (r - α * φ) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos
      _ = 1 := Real.cos_zero
  let c : ℝ := (1 - Real.cos (r - α * φ)) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  have hsep : ∀ z : ℂ, r ≤ |z.arg| → ∀ w : ℂ, 0 ≤ w.re → |w.im| ≤ φ →
      c * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * w) - z‖ := by
    intro z hz w hw_re hw_im
    have hθ : |α * w.im| ≤ α * φ := by
      rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left hw_im hα.le
    have hcos : Real.cos (z.arg - α * w.im) ≤ Real.cos (r - α * φ) := by
      rw [← Real.cos_abs (z.arg - α * w.im)]
      rcases le_or_gt |z.arg - α * w.im| π with hle | hgt
      · refine Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle ?_
        linarith [abs_sub_abs_le_abs_sub z.arg (α * w.im)]
      · have hsum : |z.arg - α * w.im| ≤ π + α * φ :=
          (abs_sub z.arg (α * w.im)).trans (add_le_add (Complex.abs_arg_le_pi z) hθ)
        rw [← Real.cos_two_pi_sub |z.arg - α * w.im|]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    exact norm_exp_alpha_sub_ge_of_cos_le hα z w hw_re hcos
  let C : ℝ := max 1 ((π * c)⁻¹ * hankelSelfTail α φ)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz1 hz_arg ↦ ?_⟩
  have hzΩ : ‖z‖ < 1 ∨ α * φ < |z.arg| := Or.inr (lt_of_lt_of_le hαφ_r hz_arg)
  have hray_lb : ∀ σ : ℝ, |σ| = φ → ∀ u : ℝ, 0 ≤ u →
      c * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z‖ :=
    fun σ hσ u hu ↦ hsep z hz_arg _ (by simpa using hu) (by simpa using hσ.le)
  rw [mittagLeffler_eq_hankelLogPolarIntegral hα hφ₁ hφ₂ hαφ_pi (α : ℂ) hzΩ]
  exact (norm_inv_two_pi_mul_hankel_self_le hφ₁ hφ₂ hc hz1
      (hray_lb φ (abs_of_pos hφ_pos))
      (fun u hu ↦ by simpa [sub_eq_add_neg] using hray_lb (-φ) (by simp [abs_of_pos hφ_pos]) u hu)
      (fun θ hθ ↦ hsep z hz_arg _ (by simp) (by simpa using hθ))).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Improved quadratic remainder bound for $E_{\alpha, \alpha}(z)$**: for $0 < \alpha < 1$
and any angle $r$ satisfying $0 < r < \pi \alpha / 2$, there exists $C > 0$ such that
$$\|E_{\alpha, \alpha}(z) - \alpha^{-1} z^{(1 - \alpha)/\alpha} \exp(z^{1/\alpha})\|
  \le \frac{C}{1 + \|z\|^2}$$
for all $z \in \mathbb{C}$ with $\|z\| \ge 1$ and $|\arg z| \le r$. -/
theorem exists_norm_mittagLeffler_self_sub_exp_le_sq {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {r : ℝ} (hr₀ : 0 < r) (hr : r < π * α / 2) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → |z.arg| ≤ r →
      ‖mittagLeffler (α : ℂ) (α : ℂ) z -
        (α : ℂ)⁻¹ * z ^ (((1 - α) / α : ℝ) : ℂ) * Complex.exp (z ^ ((α⁻¹ : ℝ) : ℂ))‖ ≤
        C / (1 + ‖z‖ ^ 2) := by
  have hr_min : r < min π (π * α) :=
    lt_min (by nlinarith [Real.pi_pos]) (by linarith [mul_pos Real.pi_pos hα])
  exact exists_norm_mittagLeffler_self_sub_exp_le_sq_of_lt_min hα hα1 hr₀ hr_min

/-- **Global complex bound for $E_{\alpha, \alpha}(z)$**: for $0 < \alpha < 1$, there exists
$C > 0$ such that
$$\|E_{\alpha, \alpha}(z)\|
  \le C \left(\|z\|^{(1 - \alpha)/\alpha} \exp\!\bigl(\mathrm{Re}(z^{1/\alpha})\bigr) +
    (1 + \|z\|^2)^{-1}\right)$$
for all $z \in \mathbb{C}$. -/
theorem exists_norm_mittagLeffler_self_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ z : ℂ,
      ‖mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤
        C * (‖z‖ ^ ((1 - α) / α) * Real.exp (z ^ ((α⁻¹ : ℝ) : ℂ)).re + (1 + ‖z‖ ^ 2)⁻¹) := by
  let r : ℝ := 3 * π * α / 4
  have hr₀ : 0 < r := by dsimp only [r]; positivity
  have hr_lo : π * α / 2 < r := by dsimp only [r]; nlinarith [Real.pi_pos]
  have hr_min : r < min π (π * α) :=
    lt_min (by dsimp only [r]; nlinarith [Real.pi_pos])
      (by dsimp only [r]; nlinarith [Real.pi_pos])
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((analyticOnNhd_mittagLeffler (α := (α : ℂ)) (by simpa using hα) (α : ℂ)).continuousOn.mono
      (subset_univ _))
  obtain ⟨C₁, hC₁, hbd_fwd⟩ :=
    exists_norm_mittagLeffler_self_sub_exp_le_sq_of_lt_min hα hα1 hr₀ hr_min
  obtain ⟨C₂, hC₂, hbd_sec⟩ :=
    exists_norm_mittagLeffler_self_le_sq_of_abs_arg_ge hα hr_lo hr_min
  let C : ℝ := max (2 * max M₀ 1) (max (max α⁻¹ C₁) C₂)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z ↦ ?_⟩
  have hmain_nn : 0 ≤ ‖z‖ ^ ((1 - α) / α) * Real.exp (z ^ ((α⁻¹ : ℝ) : ℂ)).re :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (Real.exp_pos _).le
  have hrem_pos : 0 < (1 + ‖z‖ ^ 2)⁻¹ := by positivity
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hm : ‖mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ max M₀ 1 :=
      (hM₀ z (by rwa [Metric.mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
    have hsq : 1 + ‖z‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z]
    have h1 : max M₀ 1 ≤ (2 * max M₀ 1) * (1 + ‖z‖ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith [le_max_right M₀ 1]
    calc ‖mittagLeffler (α : ℂ) (α : ℂ) z‖
        ≤ (2 * max M₀ 1) * (1 + ‖z‖ ^ 2)⁻¹ := hm.trans h1
      _ ≤ C * (1 + ‖z‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) hrem_pos.le
      _ ≤ C * (‖z‖ ^ ((1 - α) / α) * Real.exp (z ^ ((α⁻¹ : ℝ) : ℂ)).re + (1 + ‖z‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rcases le_or_gt |z.arg| r with harg | harg
    · let mainTerm : ℂ :=
        (α : ℂ)⁻¹ * z ^ (((1 - α) / α : ℝ) : ℂ) * Complex.exp (z ^ ((α⁻¹ : ℝ) : ℂ))
      have htri : ‖mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤
          ‖mainTerm‖ + ‖mittagLeffler (α : ℂ) (α : ℂ) z - mainTerm‖ := by
        simpa [sub_add_cancel] using
          norm_add_le mainTerm (mittagLeffler (α : ℂ) (α : ℂ) z - mainTerm)
      have hdom_norm :
          ‖mainTerm‖ = α⁻¹ * (‖z‖ ^ ((1 - α) / α) * Real.exp (z ^ ((α⁻¹ : ℝ) : ℂ)).re) := by
        dsimp only [mainTerm]
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα,
          Complex.norm_cpow_real z ((1 - α) / α), Complex.norm_exp]
        ring
      rw [hdom_norm] at htri
      have hrem := hbd_fwd z hz1.le harg
      rw [div_eq_mul_inv C₁] at hrem
      have hC_α : α⁻¹ ≤ C :=
        (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hC_1 : C₁ ≤ C :=
        (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      calc ‖mittagLeffler (α : ℂ) (α : ℂ) z‖
          ≤ α⁻¹ * (‖z‖ ^ ((1 - α) / α) * Real.exp (z ^ ((α⁻¹ : ℝ) : ℂ)).re) +
              C₁ * (1 + ‖z‖ ^ 2)⁻¹ := by linarith
        _ ≤ C * (‖z‖ ^ ((1 - α) / α) * Real.exp (z ^ ((α⁻¹ : ℝ) : ℂ)).re) +
              C * (1 + ‖z‖ ^ 2)⁻¹ :=
            add_le_add (mul_le_mul_of_nonneg_right hC_α hmain_nn)
              (mul_le_mul_of_nonneg_right hC_1 hrem_pos.le)
        _ = C * (‖z‖ ^ ((1 - α) / α) * Real.exp (z ^ ((α⁻¹ : ℝ) : ℂ)).re + (1 + ‖z‖ ^ 2)⁻¹) := by
            ring
    · have hrem := hbd_sec z hz1.le harg.le
      rw [div_eq_mul_inv C₂] at hrem
      have hC_2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc ‖mittagLeffler (α : ℂ) (α : ℂ) z‖
          ≤ C₂ * (1 + ‖z‖ ^ 2)⁻¹ := hrem
        _ ≤ C * (1 + ‖z‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hC_2 hrem_pos.le
        _ ≤ C * (‖z‖ ^ ((1 - α) / α) * Real.exp (z ^ ((α⁻¹ : ℝ) : ℂ)).re + (1 + ‖z‖ ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Complex

namespace Real

/-! ### Positive-Axis Asymptotic Equivalences -/

/-- **Positive-axis asymptotic equivalence for $E_{\alpha, \beta}(x)$**: for $0 < \alpha < 2$ and
$\beta \in \mathbb{R}$,
$$\lim_{x \to +\infty} \frac{E_{\alpha, \beta}(x)}{\alpha^{-1} x^{(1 - \beta)/\alpha}
  \exp(x^{1/\alpha})} = 1.$$ -/
theorem tendsto_mittagLeffler_div_exp {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (β : ℝ) :
    Tendsto (fun x : ℝ ↦
      mittagLeffler α β x / (α⁻¹ * x ^ ((1 - β) / α) * Real.exp (x ^ α⁻¹))) atTop (𝓝 1) := by
  let r : ℝ := min π (π * α / 2) / 2
  have hr₀ : 0 < r := half_pos (lt_min Real.pi_pos (by positivity))
  have hr : r < min π (π * α / 2) := half_lt_self (lt_min Real.pi_pos (by positivity))
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_sub_exp_le hα (β := (β : ℂ)) hα2 hr₀ hr
  let D : ℝ → ℝ := fun x ↦ α⁻¹ * x ^ ((1 - β) / α) * Real.exp (x ^ α⁻¹)
  have hD_pos : ∀ x : ℝ, 0 < x → 0 < D x := fun x hx ↦
    mul_pos (mul_pos (inv_pos.mpr hα) (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)
  have hD_atTop : Tendsto D atTop atTop := by
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ α⁻¹) atTop atTop :=
      tendsto_rpow_atTop (inv_pos.mpr hα)
    have hlog0 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun y ↦ by simp
    have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ α⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ α * (Real.log (x ^ α⁻¹) / x ^ α⁻¹)) atTop (𝓝 (α * 0)) :=
        (tendsto_const_nhds (x := α)).mul (hlog0.comp hrpow)
      have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ α⁻¹) atTop (𝓝 (α * 0)) := by
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        simp only [Real.log_rpow hx]
        field_simp [hα.ne']
      simpa using h2
    have hfac : Tendsto (fun x : ℝ ↦ 1 + ((1 - β) / α) * (Real.log x / x ^ α⁻¹)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hlog)
    have hexp_arg : Tendsto (fun x : ℝ ↦ x ^ α⁻¹ + ((1 - β) / α) * Real.log x) atTop atTop := by
      refine (Tendsto.atTop_mul_pos zero_lt_one hrpow hfac).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hp : x ^ α⁻¹ ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
      field_simp [hp]
    refine (Tendsto.const_mul_atTop (inv_pos.mpr hα)
      (Real.tendsto_exp_atTop.comp hexp_arg)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [D, Function.comp_apply]
    rw [Real.exp_add, mul_comm ((1 - β) / α), ← Real.rpow_def_of_pos hx]
    ring
  have hlim0 : Tendsto (fun x : ℝ ↦ C / D x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have harg : |((x : ℂ)).arg| ≤ r := by
    rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]; exact hr₀.le
  have hnorm_x : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have hcast : ((mittagLeffler α β x - D x : ℝ) : ℂ) =
      Complex.mittagLeffler (α : ℂ) (β : ℂ) (x : ℂ) -
        (α : ℂ)⁻¹ * (x : ℂ) ^ ((1 - (β : ℂ)) / (α : ℂ)) *
          Complex.exp ((x : ℂ) ^ ((α : ℂ)⁻¹)) := by
    dsimp only [D]
    push_cast
    rw [Complex.ofReal_cpow hx_pos.le, Complex.ofReal_cpow hx_pos.le]
    push_cast
    rfl
  have hsub_le : |mittagLeffler α β x - D x| ≤ C := by
    have h1 := hbd (x : ℂ) (by rwa [hnorm_x]) harg
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs, hnorm_x] at h1
    exact h1.trans (div_le_self hC.le (by linarith))
  rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, div_sub_one (hD_pos x hx_pos).ne',
    abs_div, abs_of_pos (hD_pos x hx_pos)]
  exact div_le_div_of_nonneg_right hsub_le (hD_pos x hx_pos).le

/-- **Positive-axis asymptotic equivalence for $E_{\alpha, \alpha}(x)$**: for $0 < \alpha < 1$,
$$\lim_{x \to +\infty} \frac{E_{\alpha, \alpha}(x)}{\alpha^{-1} x^{(1 - \alpha)/\alpha}
  \exp(x^{1/\alpha})} = 1.$$ -/
theorem tendsto_mittagLeffler_self_div_exp {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (fun x : ℝ ↦
      mittagLeffler α α x / (α⁻¹ * x ^ ((1 - α) / α) * Real.exp (x ^ α⁻¹))) atTop (𝓝 1) :=
  tendsto_mittagLeffler_div_exp hα (by linarith) α

end Real
