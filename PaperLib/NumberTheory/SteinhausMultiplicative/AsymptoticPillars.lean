module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.NumberTheory.SteinhausMultiplicative.FullIntervalSidon
import PaperLib.NumberTheory.SteinhausMultiplicative.HomogeneousLower
import PaperLib.NumberTheory.SteinhausMultiplicative.HomogeneousSidon
import PaperLib.NumberTheory.SteinhausMultiplicative.UniformSatheSelberg
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Steinhaus Moment Pillars, Uniform Sathe–Selberg Shells, and Dirichlet Sidon Bounds

This module collects the asymptotic analytic and probabilistic number theory results governing
Steinhaus random multiplicative functions on intervals and homogeneous prime-factor shells together
with their direct quantitative corollaries:

1. **Harper's full-interval Steinhaus first-moment bounds** (`megatheorem` + corollaries):
   two-sided Gaussian-multiplicative-chaos order $\Theta(\sqrt{x} / (\log\log x)^{1/4})$ for
   `steinhausIntervalMoment x` on $x \ge 16$, global extensions to $x \ge 2$ and $x \ge 3$,
   asymptotic `IsBigO` bound on `atTop`, and Helson's $o(\sqrt{x})$ cancellation limit.
2. **Bondarenko–Seip homogeneous Steinhaus lower bound and Selberg's uniform Sathe–Selberg shell
   estimates (standard Lean axioms)**: universal constant $c_{\mathrm{BS}} > 0$ bounding
   `steinhausFirstMoment` of `omegaShell m x` below by $c_{\mathrm{BS}}\sqrt{|N_\Omega(m, x)|}$
   uniformly for $1 \le m \le \frac{\log\log x}{2 e}$ (proved unconditionally in
   `HomogeneousLower`), Selberg's uniform counting bounds on `omegaShell m x` for
   $1 \le m \le (2 - \delta)\log\log x$ ($\delta \in (0, 2)$) deduced from `UniformSatheSelberg`,
   elementary dyadic nonemptiness of subcritical shells, and the synthesized two-sided uniform
   shell order on $1 \le m \le \frac{\log\log x}{2 e}$ across all $x \ge 16$.
3. **Asymptotic Dirichlet Sidon constants (standard Lean axioms)**: the
   Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip full-interval limit
   $\frac{\log(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots, \lfloor x\rfloor\}))}{\sqrt{\log x
   \log\log x}} \to \frac{1}{\sqrt{2}}$ deduced from `FullIntervalSidon` with its two-sided
   $\varepsilon$-exponential bounds, and the Balasubramanian–Calado–Queffélec $m$-homogeneous shell
   Sidon bounds $\Theta_m(x^{(m - 1)/(2 m)} / (\log x)^{(m - 1)/2})$ deduced from
   `HomogeneousSidon` with their `IsBigO` consequence.

## Main declarations

- `SteinhausMultiplicative.two_pow_mem_omegaShell_of_le_log_log`,
  `SteinhausMultiplicative.steinhausFirstMoment_omegaShell_elementary_bounds`
- `SteinhausMultiplicative.harper_steinhaus_first_moment_bounds`,
  `SteinhausMultiplicative.steinhausIntervalMoment_bounds_from_two`,
  `SteinhausMultiplicative.steinhausIntervalMoment_bounds_from_three`,
  `SteinhausMultiplicative.steinhausIntervalMoment_isBigO`,
  `SteinhausMultiplicative.tendsto_steinhausIntervalMoment_div_sqrt_zero`
- `SteinhausMultiplicative.bondarenko_seip_homogeneous_steinhaus_lower_bound`,
  `SteinhausMultiplicative.bondarenko_seip_two_sided_bounds`,
  `SteinhausMultiplicative.selberg_uniform_omega_shell_bounds`,
  `SteinhausMultiplicative.uniform_steinhausFirstMoment_omegaShell_bounds`
- `SteinhausMultiplicative.dfos_dirichlet_sidon_asymptotic`,
  `SteinhausMultiplicative.dfos_dirichlet_sidon_bounds`,
  `SteinhausMultiplicative.balasubramanian_calado_queffelec_homogeneous_sidon_bounds`,
  `SteinhausMultiplicative.dirichletSidonConstant_omegaShell_isBigO`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Set Topology
open scoped Real

namespace SteinhausMultiplicative

/-! ### 1. Elementary Iterated-Logarithm Guards and Subcritical Shell Nonemptiness -/

private lemma exp_one_lt_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    Real.exp 1 < Real.log x := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by rw [h16, Real.log_pow]; norm_num
  have hgt : Real.exp 1 < Real.log 16 := by
    rw [hlog16]
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  exact hgt.trans_le (Real.log_le_log (by positivity) hx)

private lemma one_lt_log_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    1 < Real.log (Real.log x) := by
  have h := Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_log_of_sixteen_le hx)
  rwa [Real.log_exp] at h

private lemma log_log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) :
    0 < Real.log (Real.log x) := by
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog_gt1 : 1 < Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (hexp_lt3.trans_le hx)
  exact Real.log_pos hlog_gt1

private lemma steinhausIntervalMoment_bounds_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ steinhausIntervalMoment x ∧ steinhausIntervalMoment x ≤ √x := by
  rw [steinhausIntervalMoment_def]
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (Nat.cast_one.trans_le hx)
  have hne : (Finset.Icc 1 ⌊x⌋₊).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hfl⟩⟩
  have hpos : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 ≤ n := fun _ hn ↦ (Finset.mem_Icc.mp hn).1
  obtain ⟨h1, h2⟩ := steinhausFirstMoment_bounds_of_nonempty hpos hne
  refine ⟨h1, h2.trans ?_⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Real.sqrt_le_sqrt (Nat.floor_le (zero_le_one.trans hx))

/-- Throughout the subcritical regime $x \ge 16$ and $m \le \frac{\log\log x}{2 e}$, the dyadic
power $2^m$ belongs to `omegaShell m x`. -/
theorem two_pow_mem_omegaShell_of_le_log_log {x : ℝ} {m : ℕ} (hx : 16 ≤ x)
    (hm : (m : ℝ) ≤ Real.log (Real.log x) / (2 * Real.exp 1)) :
    2 ^ m ∈ omegaShell m x := by
  have hx_pos : 0 < x := by linarith
  have hlogx_gt : Real.exp 1 < Real.log x := exp_one_lt_log_of_sixteen_le hx
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans hlogx_gt
  have hl2_le : Real.log 2 ≤ 2 * Real.exp 1 := by
    linarith [Real.log_two_lt_d9, Real.exp_one_gt_d9]
  have hm_log2 : (m : ℝ) * Real.log 2 ≤ Real.log (Real.log x) := by
    have hdiv : (m : ℝ) * (2 * Real.exp 1) ≤ Real.log (Real.log x) :=
      (le_div_iff₀ (by positivity)).mp hm
    calc (m : ℝ) * Real.log 2
        ≤ (m : ℝ) * (2 * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hl2_le (Nat.cast_nonneg m)
      _ ≤ Real.log (Real.log x) := hdiv
  have hll_le_log : Real.log (Real.log x) ≤ Real.log x := by
    linarith [Real.log_le_sub_one_of_pos hlogx_pos]
  have hpow_le : (2 : ℝ) ^ m ≤ x := by
    rw [← Real.exp_log (pow_pos zero_lt_two m), ← Real.exp_log hx_pos, Real.log_pow]
    exact Real.exp_le_exp.mpr (hm_log2.trans hll_le_log)
  exact mem_omegaShell.mpr ⟨Nat.one_le_two_pow, by exact_mod_cast hpow_le,
    ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two⟩

/-- Throughout the subcritical regime $x \ge 16$ and $m \le \frac{\log\log x}{2 e}$, the
homogeneous shell `omegaShell m x` is nonempty and its Steinhaus first moment satisfies
$1 \le M_1(N_\Omega(m, x)) \le \sqrt{x}$. -/
theorem steinhausFirstMoment_omegaShell_elementary_bounds {x : ℝ} {m : ℕ} (hx : 16 ≤ x)
    (hm : (m : ℝ) ≤ Real.log (Real.log x) / (2 * Real.exp 1)) :
    1 ≤ steinhausFirstMoment (omegaShell m x) ∧
      steinhausFirstMoment (omegaShell m x) ≤ √x := by
  have hne : (omegaShell m x).Nonempty :=
    ⟨2 ^ m, two_pow_mem_omegaShell_of_le_log_log hx hm⟩
  have hpos : ∀ n ∈ omegaShell m x, 1 ≤ n := fun _ hn ↦ (mem_omegaShell.mp hn).1
  obtain ⟨hlow, hhigh⟩ := steinhausFirstMoment_bounds_of_nonempty hpos hne
  have hsub : omegaShell m x ⊆ Finset.Icc 1 ⌊x⌋₊ := fun _ hn ↦ by
    obtain ⟨hn1, hnx, _⟩ := mem_omegaShell.mp hn
    exact Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor hnx⟩
  have hcard : ((omegaShell m x).card : ℝ) ≤ x := by
    calc ((omegaShell m x).card : ℝ)
        ≤ ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊x⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ x := Nat.floor_le (by linarith)
  exact ⟨hlow, hhigh.trans (Real.sqrt_le_sqrt hcard)⟩

/-! ### 2. Harper's Full-Interval Steinhaus First-Moment Bounds and Corollaries -/

/-- **Harper's Steinhaus First-Moment Bounds** (A. J. Harper, *Forum Math. Pi* **8** (2020), e1):
there exist absolute constants $0 < c \le C$ such that for all real $x \ge 16$,
$$c \frac{\sqrt{x}}{(\log\log x)^{1/4}} \le M_1(x) \le C \frac{\sqrt{x}}{(\log\log x)^{1/4}}.$$ -/
megatheorem harper_steinhaus_first_moment_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : ℝ, 16 ≤ x →
      c * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) ≤ steinhausIntervalMoment x ∧
        steinhausIntervalMoment x ≤ C * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)

/-- Global two-sided Steinhaus first-moment bounds for all real $x \ge 2$, using the clamped
denominator $(\max(1, \log\log x))^{1/4}$ so both $\log x > 0$ and the denominator remain strictly
positive on $[2, \infty)$. -/
@[megatheorem_corollary]
theorem steinhausIntervalMoment_bounds_from_two :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      c * √x / (max 1 (Real.log (Real.log x))) ^ ((1 : ℝ) / 4) ≤ steinhausIntervalMoment x ∧
        steinhausIntervalMoment x ≤ C * √x / (max 1 (Real.log (Real.log x))) ^ ((1 : ℝ) / 4) := by
  obtain ⟨c₀, C₀, hc₀, hcC₀, hharper⟩ := harper_steinhaus_first_moment_bounds
  have hll16_gt1 : 1 < Real.log (Real.log 16) := one_lt_log_log_of_sixteen_le le_rfl
  set r₁₆ : ℝ := (Real.log (Real.log 16)) ^ ((1 : ℝ) / 4)
  have hr₁₆_pos : 0 < r₁₆ := Real.rpow_pos_of_pos (zero_lt_one.trans hll16_gt1) _
  let c : ℝ := min c₀ (1 / 4)
  let C : ℝ := max (max C₀ r₁₆) c
  refine ⟨c, C, lt_min hc₀ (by positivity), le_max_right _ _, fun x hx2 ↦ ?_⟩
  by_cases hx16 : 16 ≤ x
  · obtain ⟨hlow, hhigh⟩ := hharper x hx16
    have hll_gt1 : 1 < Real.log (Real.log x) := one_lt_log_log_of_sixteen_le hx16
    rw [max_eq_right hll_gt1.le]
    have hll_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans hll_gt1
    have hscale_nn : 0 ≤ √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) := by positivity
    refine ⟨?_, ?_⟩
    · calc c * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)
          = c * (√x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)) := mul_div_assoc _ _ _
        _ ≤ c₀ * (√x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hscale_nn
        _ = c₀ * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) := (mul_div_assoc _ _ _).symm
        _ ≤ steinhausIntervalMoment x := hlow
    · calc steinhausIntervalMoment x
          ≤ C₀ * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) := hhigh
        _ = C₀ * (√x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)) := mul_div_assoc _ _ _
        _ ≤ C * (√x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hscale_nn
        _ = C * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) := (mul_div_assoc _ _ _).symm
  · have hx_le16 : x ≤ 16 := le_of_not_ge hx16
    obtain ⟨hm_low, hm_high⟩ := steinhausIntervalMoment_bounds_of_one_le (by linarith : 1 ≤ x)
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hll_le16 : Real.log (Real.log x) ≤ Real.log (Real.log 16) :=
      Real.log_le_log hlogx_pos (Real.log_le_log (by linarith) hx_le16)
    set mx : ℝ := max 1 (Real.log (Real.log x))
    have hmx_ge1 : 1 ≤ mx := le_max_left _ _
    have hmx_le : mx ≤ Real.log (Real.log 16) := max_le hll16_gt1.le hll_le16
    set rx : ℝ := mx ^ ((1 : ℝ) / 4)
    have hrx_ge1 : 1 ≤ rx := Real.one_le_rpow hmx_ge1 (by positivity)
    have hrx_le : rx ≤ r₁₆ := Real.rpow_le_rpow (zero_le_one.trans hmx_ge1) hmx_le (by positivity)
    have hrx_pos : 0 < rx := zero_lt_one.trans_le hrx_ge1
    have hsqrtx_le : √x ≤ 4 := by
      have h16_sq : √(16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      exact (Real.sqrt_le_sqrt hx_le16).trans_eq h16_sq
    refine ⟨?_, ?_⟩
    · calc c * √x / rx
          ≤ (1 / 4 : ℝ) * 4 / 1 := by
            have hnum : c * √x ≤ (1 / 4 : ℝ) * 4 :=
              mul_le_mul (min_le_right _ _) hsqrtx_le (Real.sqrt_nonneg x) (by positivity)
            exact div_le_div₀ (by positivity) hnum zero_lt_one hrx_ge1
        _ = 1 := by norm_num
        _ ≤ steinhausIntervalMoment x := hm_low
    · calc steinhausIntervalMoment x
          ≤ √x := hm_high
        _ = rx * √x / rx := by field_simp [hrx_pos.ne']
        _ ≤ r₁₆ * √x / rx := by gcongr
        _ ≤ C * √x / rx := by
            have hC_ge : r₁₆ ≤ C := (le_max_right C₀ r₁₆).trans (le_max_left _ _)
            gcongr

/-- Extension of Harper's two-sided Steinhaus first-moment bounds to all real $x \ge 3$ (the
integer threshold above $e$ where $\log\log x > 0$). -/
@[megatheorem_corollary]
theorem steinhausIntervalMoment_bounds_from_three :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
      c * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) ≤ steinhausIntervalMoment x ∧
        steinhausIntervalMoment x ≤ C * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) := by
  obtain ⟨c₀, C₀, hc₀, hcC₀, htwo⟩ := steinhausIntervalMoment_bounds_from_two
  have hC₀_pos : 0 < C₀ := hc₀.trans_le hcC₀
  have hll3_pos : 0 < Real.log (Real.log 3) := log_log_pos_of_three_le le_rfl
  set r₃ : ℝ := (Real.log (Real.log 3)) ^ ((1 : ℝ) / 4)
  have hr₃_pos : 0 < r₃ := Real.rpow_pos_of_pos hll3_pos _
  set K : ℝ := max 1 (1 / r₃)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hc_le_C : c₀ / K ≤ C₀ := (div_le_self hc₀.le hK_ge1).trans hcC₀
  refine ⟨c₀ / K, C₀, div_pos hc₀ hK_pos, hc_le_C, fun x hx3 ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := htwo x (by linarith)
  have hll_pos : 0 < Real.log (Real.log x) := log_log_pos_of_three_le hx3
  set rx : ℝ := (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)
  set mx : ℝ := (max 1 (Real.log (Real.log x))) ^ ((1 : ℝ) / 4)
  have hrx_pos : 0 < rx := Real.rpow_pos_of_pos hll_pos _
  have hrx_le_mx : rx ≤ mx := Real.rpow_le_rpow hll_pos.le (le_max_right _ _) (by positivity)
  have hmx_le_Krx : mx ≤ K * rx := by
    by_cases h1 : 1 ≤ Real.log (Real.log x)
    · have heq : mx = rx := by dsimp [mx, rx]; rw [max_eq_right h1]
      rw [heq]; exact le_mul_of_one_le_left hrx_pos.le hK_ge1
    · have hmax1 : mx = 1 := by dsimp [mx]; rw [max_eq_left (le_of_not_ge h1), Real.one_rpow]
      have hll_ge : Real.log (Real.log 3) ≤ Real.log (Real.log x) :=
        Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by positivity) hx3)
      have hrx_ge : r₃ ≤ rx := Real.rpow_le_rpow hll3_pos.le hll_ge (by positivity)
      rw [hmax1]
      calc (1 : ℝ) = (1 / r₃) * r₃ := (one_div_mul_cancel hr₃_pos.ne').symm
        _ ≤ K * rx := mul_le_mul (le_max_right _ _) hrx_ge hr₃_pos.le hK_pos.le
  refine ⟨?_, hhigh.trans (div_le_div_of_nonneg_left (by positivity) hrx_pos hrx_le_mx)⟩
  calc (c₀ / K) * √x / rx
      = c₀ * √x / (K * rx) := by ring
    _ ≤ c₀ * √x / mx :=
        div_le_div_of_nonneg_left (by positivity) (hrx_pos.trans_le hrx_le_mx) hmx_le_Krx
    _ ≤ steinhausIntervalMoment x := hlow

/-- Asymptotic upper bound $M_1(x) = O\bigl(\sqrt{x} / (\log\log x)^{1/4}\bigr)$ as $x \to \infty$.
-/
@[megatheorem_corollary]
theorem steinhausIntervalMoment_isBigO :
    steinhausIntervalMoment =O[atTop]
      fun x : ℝ ↦ √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) := by
  obtain ⟨c, C, hc, hcC, hharper⟩ := harper_steinhaus_first_moment_bounds
  have hC_pos : 0 < C := hc.trans_le hcC
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx
  have hll_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans (one_lt_log_log_of_sixteen_le hx)
  have hm_nn : 0 ≤ steinhausIntervalMoment x := by
    rw [steinhausIntervalMoment_def]; exact steinhausFirstMoment_nonneg _
  have hrhs_nn : 0 ≤ √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) := by positivity
  rw [Real.norm_of_nonneg hm_nn, Real.norm_of_nonneg hrhs_nn, ← mul_div_assoc]
  exact (hharper x hx).2

/-- Better-than-squareroot cancellation $\lim_{x \to \infty} M_1(x) / \sqrt{x} = 0$ for Steinhaus
random multiplicative functions on $\{1, \dots, \lfloor x \rfloor\}$ (Helson's problem, resolved by
Harper). -/
@[megatheorem_corollary]
theorem tendsto_steinhausIntervalMoment_div_sqrt_zero :
    Tendsto (fun x : ℝ ↦ steinhausIntervalMoment x / √x) atTop (𝓝 0) := by
  obtain ⟨_, C, _, _, hharper⟩ := harper_steinhaus_first_moment_bounds
  have hll_atTop : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hrpow_atTop :
      Tendsto (fun x : ℝ ↦ (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp hll_atTop
  have hupper_zero :
      Tendsto (fun x : ℝ ↦ C * ((Real.log (Real.log x)) ^ ((1 : ℝ) / 4))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hrpow_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx
    have hm_nn : 0 ≤ steinhausIntervalMoment x := by
      rw [steinhausIntervalMoment_def]; exact steinhausFirstMoment_nonneg _
    exact div_nonneg hm_nn (Real.sqrt_nonneg x)
  · filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx
    have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith)
    have hle := div_le_div_of_nonneg_right (hharper x hx).2 hsqrt_pos.le
    refine hle.trans_eq ?_
    field_simp [hsqrt_pos.ne']

/-! ### 3. Bondarenko–Seip Homogeneous Lower Bound and Uniform Sathe–Selberg Synthesis -/

/-- **Bondarenko–Seip Homogeneous Steinhaus Lower Bound** (A. Bondarenko and K. Seip,
*Mathematika* **62** (2016), 101–110): there exists a universal constant $c > 0$ such that for all
real $x \ge 16$ and all integers $m \ge 1$ satisfying $m \le \frac{\log\log x}{2 e}$,
$$c \sqrt{|N_\Omega(m, x)|} \le M_1\bigl(N_\Omega(m, x)\bigr).$$ -/
theorem bondarenko_seip_homogeneous_steinhaus_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ) (m : ℕ), 16 ≤ x → 1 ≤ m →
      (m : ℝ) ≤ Real.log (Real.log x) / (2 * Real.exp 1) →
        c * √((omegaShell m x).card : ℝ) ≤ steinhausFirstMoment (omegaShell m x) :=
  steinhausFirstMoment_omegaShell_lower_bound

/-- Two-sided uniform comparison $c \sqrt{|N_\Omega(m, x)|} \le M_1(N_\Omega(m, x)) \le
\sqrt{|N_\Omega(m, x)|}$ throughout $x \ge 16$ and $1 \le m \le \frac{\log\log x}{2 e}$, combining
Bondarenko–Seip's lower bound with Cauchy–Schwarz orthogonality. -/
theorem bondarenko_seip_two_sided_bounds :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (x : ℝ) (m : ℕ), 16 ≤ x → 1 ≤ m →
      (m : ℝ) ≤ Real.log (Real.log x) / (2 * Real.exp 1) →
        c * √((omegaShell m x).card : ℝ) ≤ steinhausFirstMoment (omegaShell m x) ∧
          steinhausFirstMoment (omegaShell m x) ≤ √((omegaShell m x).card : ℝ) := by
  obtain ⟨c₀, hc₀, hbs⟩ := bondarenko_seip_homogeneous_steinhaus_lower_bound
  refine ⟨min c₀ 1, lt_min hc₀ zero_lt_one, min_le_right _ _, fun x m hx hm1 hm_le ↦ ⟨?_, ?_⟩⟩
  · calc min c₀ 1 * √((omegaShell m x).card : ℝ)
        ≤ c₀ * √((omegaShell m x).card : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ ≤ steinhausFirstMoment (omegaShell m x) := hbs x m hx hm1 hm_le
  · exact steinhausFirstMoment_le_sqrt_card fun _ hn ↦ (mem_omegaShell.mp hn).1

/-- **Selberg's Uniform Sathe–Selberg Bounds for $\Omega$-Shells** (A. Selberg,
*J. Indian Math. Soc.* **18** (1954), 83–87): for every $\delta \in (0, 2)$, there exist
$x_0 \ge 16$ and constants $0 < c_1 \le c_2$ depending only on $\delta$ such that for all real
$x \ge x_0$ and all integers $1 \le m \le (2 - \delta)\log\log x$,
$$c_1 \frac{x}{\log x}\frac{(\log\log x)^{m-1}}{(m-1)!} \le |N_\Omega(m, x)| \le
c_2 \frac{x}{\log x}\frac{(\log\log x)^{m-1}}{(m-1)!}.$$ -/
theorem selberg_uniform_omega_shell_bounds :
    ∀ δ : ℝ, 0 < δ → δ < 2 → ∃ x₀ c₁ c₂ : ℝ, 16 ≤ x₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (x : ℝ) (m : ℕ), x₀ ≤ x → 1 ≤ m →
        (m : ℝ) ≤ (2 - δ) * Real.log (Real.log x) →
          c₁ * (x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) /
            ((m - 1).factorial : ℝ)) ≤ ((omegaShell m x).card : ℝ) ∧
          ((omegaShell m x).card : ℝ) ≤
            c₂ * (x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) /
              ((m - 1).factorial : ℝ)) :=
  uniform_selberg_omega_shell_bounds

/-- **Uniform Steinhaus Shell Order up to $\frac{\log\log x}{2 e}$**: there exist universal
constants $0 < c \le C$ (independent of both $m$ and $x$) such that for every real $x \ge 16$ and
every integer $1 \le m \le \frac{\log\log x}{2 e}$,
$$c \sqrt{\frac{x}{\log x}\frac{(\log\log x)^{m-1}}{(m-1)!}} \le M_1\bigl(N_\Omega(m, x)\bigr) \le
C \sqrt{\frac{x}{\log x}\frac{(\log\log x)^{m-1}}{(m-1)!}}.$$ -/
theorem uniform_steinhausFirstMoment_omegaShell_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (x : ℝ) (m : ℕ), 16 ≤ x → 1 ≤ m →
      (m : ℝ) ≤ Real.log (Real.log x) / (2 * Real.exp 1) →
        c * √(x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) /
          ((m - 1).factorial : ℝ)) ≤ steinhausFirstMoment (omegaShell m x) ∧
        steinhausFirstMoment (omegaShell m x) ≤
          C * √(x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) /
            ((m - 1).factorial : ℝ)) := by
  obtain ⟨c_bs, hc_bs_pos, _, hbs⟩ := bondarenko_seip_two_sided_bounds
  obtain ⟨x₀, c₁, c₂, hx₀16, hc₁_pos, hc₁₂, hsel⟩ :=
    selberg_uniform_omega_shell_bounds 1 zero_lt_one one_lt_two
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁₂
  have hlogx₀_gt : Real.exp 1 < Real.log x₀ := exp_one_lt_log_of_sixteen_le hx₀16
  have hlogx₀_pos : 0 < Real.log x₀ := (Real.exp_pos 1).trans hlogx₀_gt
  have hllx₀_gt1 : 1 < Real.log (Real.log x₀) := one_lt_log_log_of_sixteen_le hx₀16
  set M₀ : ℕ := ⌊Real.log (Real.log x₀) / (2 * Real.exp 1)⌋₊
  set S_low : ℝ := (16 / Real.log x₀) / (M₀.factorial : ℝ)
  set S_high : ℝ := x₀ * (Real.log (Real.log x₀)) ^ M₀
  have hM₀_fac_pos : (0 : ℝ) < (M₀.factorial : ℝ) := Nat.cast_pos.mpr M₀.factorial_pos
  have hS_low_pos : 0 < S_low := by dsimp [S_low]; positivity
  have hS_high_pos : 0 < S_high := by
    have : 0 < Real.log (Real.log x₀) := zero_lt_one.trans hllx₀_gt1
    dsimp [S_high]; positivity
  let c : ℝ := min (c_bs * √c₁) (1 / √S_high)
  let C : ℝ := max (max √c₂ (√x₀ / √S_low)) c
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, C, hc_pos, le_max_right _ _, fun x m hx16 hm1 hm_le ↦ ?_⟩
  set S : ℝ := x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)
  have hx_pos : 0 < x := by linarith
  have hlogx_gt : Real.exp 1 < Real.log x := exp_one_lt_log_of_sixteen_le hx16
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans hlogx_gt
  have hllx_gt1 : 1 < Real.log (Real.log x) := one_lt_log_log_of_sixteen_le hx16
  have hllx_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans hllx_gt1
  have hfac_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hS_pos : 0 < S := by dsimp [S]; positivity
  by_cases hx₀ : x₀ ≤ x
  · have hm_sel : (m : ℝ) ≤ (2 - 1) * Real.log (Real.log x) := by
      have h2e_ge1 : (1 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (m : ℝ)
          ≤ Real.log (Real.log x) / (2 * Real.exp 1) := hm_le
        _ ≤ Real.log (Real.log x) / 1 :=
            div_le_div_of_nonneg_left hllx_pos.le zero_lt_one h2e_ge1
        _ = (2 - 1) * Real.log (Real.log x) := by ring
    obtain ⟨hsel_low, hsel_high⟩ := hsel x m hx₀ hm1 hm_sel
    obtain ⟨hbs_low, hbs_high⟩ := hbs x m hx16 hm1 hm_le
    refine ⟨?_, ?_⟩
    · have hsqrt_low : √c₁ * √S ≤ √((omegaShell m x).card : ℝ) := by
        rw [← Real.sqrt_mul hc₁_pos.le]
        exact Real.sqrt_le_sqrt hsel_low
      calc c * √S
          ≤ (c_bs * √c₁) * √S := mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
        _ = c_bs * (√c₁ * √S) := mul_assoc _ _ _
        _ ≤ c_bs * √((omegaShell m x).card : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_low hc_bs_pos.le
        _ ≤ steinhausFirstMoment (omegaShell m x) := hbs_low
    · have hsqrt_high : √((omegaShell m x).card : ℝ) ≤ √c₂ * √S := by
        rw [← Real.sqrt_mul hc₂_pos.le]
        exact Real.sqrt_le_sqrt hsel_high
      calc steinhausFirstMoment (omegaShell m x)
          ≤ √((omegaShell m x).card : ℝ) := hbs_high
        _ ≤ √c₂ * √S := hsqrt_high
        _ ≤ C * √S :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
              (Real.sqrt_nonneg _)
  · have hx_le_x₀ : x ≤ x₀ := le_of_not_ge hx₀
    obtain ⟨hmom_low, hmom_high⟩ := steinhausFirstMoment_omegaShell_elementary_bounds hx16 hm_le
    have hlog_le : Real.log x ≤ Real.log x₀ := Real.log_le_log hx_pos hx_le_x₀
    have hll_le : Real.log (Real.log x) ≤ Real.log (Real.log x₀) :=
      Real.log_le_log hlogx_pos hlog_le
    have hm_le_M₀ : m ≤ M₀ := by
      refine Nat.le_floor (hm_le.trans ?_)
      exact div_le_div_of_nonneg_right hll_le (by positivity)
    have hm_sub_le : m - 1 ≤ M₀ := (Nat.sub_le m 1).trans hm_le_M₀
    have hS_ge : S_low ≤ S := by
      have hquot_ge : 16 / Real.log x₀ ≤ x / Real.log x :=
        div_le_div₀ (by positivity) hx16 hlogx_pos hlog_le
      have hpow_ge1 : 1 ≤ (Real.log (Real.log x)) ^ (m - 1) :=
        one_le_pow₀ hllx_gt1.le
      have hnum_ge : 16 / Real.log x₀ ≤ x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) := by
        calc 16 / Real.log x₀ = (16 / Real.log x₀) * 1 := (mul_one _).symm
          _ ≤ (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) :=
              mul_le_mul hquot_ge hpow_ge1 zero_le_one (by positivity)
      have hfac_le : ((m - 1).factorial : ℝ) ≤ (M₀.factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le hm_sub_le)
      exact div_le_div₀ (by positivity) hnum_ge hfac_pos hfac_le
    have hS_le : S ≤ S_high := by
      have hlogx_ge1 : 1 ≤ Real.log x := by linarith [Real.exp_one_gt_d9]
      have hquot_le : x / Real.log x ≤ x₀ := (div_le_self hx_pos.le hlogx_ge1).trans hx_le_x₀
      have hpow_le : (Real.log (Real.log x)) ^ (m - 1) ≤ (Real.log (Real.log x₀)) ^ M₀ :=
        (pow_le_pow_left₀ hllx_pos.le hll_le (m - 1)).trans
          (pow_le_pow_right₀ hllx₀_gt1.le hm_sub_le)
      have hfac_ge1 : (1 : ℝ) ≤ ((m - 1).factorial : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos _)
      calc S
          ≤ x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) :=
            div_le_self (by positivity) hfac_ge1
        _ ≤ x₀ * (Real.log (Real.log x₀)) ^ M₀ :=
            mul_le_mul hquot_le hpow_le (by positivity) (by positivity)
    refine ⟨?_, ?_⟩
    · have hsqrtS_high_pos : 0 < √S_high := Real.sqrt_pos.mpr hS_high_pos
      calc c * √S
          ≤ (1 / √S_high) * √S_high :=
            mul_le_mul (min_le_right _ _) (Real.sqrt_le_sqrt hS_le) (Real.sqrt_nonneg _)
              (by positivity)
        _ = 1 := one_div_mul_cancel hsqrtS_high_pos.ne'
        _ ≤ steinhausFirstMoment (omegaShell m x) := hmom_low
    · have hsqrtS_low_pos : 0 < √S_low := Real.sqrt_pos.mpr hS_low_pos
      calc steinhausFirstMoment (omegaShell m x)
          ≤ √x := hmom_high
        _ ≤ √x₀ := Real.sqrt_le_sqrt hx_le_x₀
        _ = (√x₀ / √S_low) * √S_low := (div_mul_cancel₀ _ hsqrtS_low_pos.ne').symm
        _ ≤ C * √S :=
            mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) (Real.sqrt_le_sqrt hS_ge)
              hsqrtS_low_pos.le (hc_pos.le.trans (le_max_right _ _))

/-! ### 4. Asymptotic Full-Interval and Homogeneous Dirichlet Sidon Constants -/

/-- **Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip Full-Interval Dirichlet Sidon Asymptotic**
(A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes, and K. Seip, *Ann. of Math.* (2) **174**
(2011), 485–497): as $x \to \infty$,
$$\lim_{x \to \infty} \frac{\log\bigl(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots,
\lfloor x \rfloor\})\bigr)}{\sqrt{\log x \log\log x}} = \frac{1}{\sqrt{2}}.$$ -/
theorem dfos_dirichlet_sidon_asymptotic :
    Tendsto (fun x : ℝ ↦
      Real.log (√x / dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊)) /
        √(Real.log x * Real.log (Real.log x)))
      atTop (𝓝 (1 / √2)) :=
  dirichlet_sidon_asymptotic

/-- Quantitative two-sided exponential bounds on the full-interval Dirichlet Sidon constant: for
every $\varepsilon > 0$, eventually for large $x$,
$$\frac{\sqrt{x}}{\exp\bigl((1/\sqrt{2} + \varepsilon)\sqrt{\log x \log\log x}\bigr)} \le
\mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots, \lfloor x \rfloor\}) \le
\frac{\sqrt{x}}{\exp\bigl((1/\sqrt{2} - \varepsilon)\sqrt{\log x \log\log x}\bigr)}.$$ -/
theorem dfos_dirichlet_sidon_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      √x / Real.exp ((1 / √2 + ε) * √(Real.log x * Real.log (Real.log x))) ≤
        dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊) ∧
      dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊) ≤
        √x / Real.exp ((1 / √2 - ε) * √(Real.log x * Real.log (Real.log x))) := by
  have hev_nhds := dfos_dirichlet_sidon_asymptotic.eventually
    (Ioo_mem_nhds (a := 1 / √2 - ε) (b := 1 / √2 + ε) (by linarith) (by linarith))
  filter_upwards [hev_nhds, eventually_ge_atTop (16 : ℝ)] with x hx_ioo hx16
  obtain ⟨hgt, hlt⟩ := hx_ioo
  have hx_pos : 0 < x := by linarith
  have hsqrtx_pos : 0 < √x := Real.sqrt_pos.mpr hx_pos
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hx16)
  have hllx_pos : 0 < Real.log (Real.log x) :=
    zero_lt_one.trans (one_lt_log_log_of_sixteen_le hx16)
  set L : ℝ := √(Real.log x * Real.log (Real.log x))
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (mul_pos hlogx_pos hllx_pos)
  set S : ℝ := dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊)
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (Nat.cast_one.trans_le (by linarith))
  have hne : (Finset.Icc 1 ⌊x⌋₊).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hfl⟩⟩
  have hS_ge1 : 1 ≤ S :=
    (dirichletSidonConstant_bounds_of_nonempty (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) hne).1
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  have hquot_pos : 0 < √x / S := div_pos hsqrtx_pos hS_pos
  have hlog_lt : Real.log (√x / S) < (1 / √2 + ε) * L := (div_lt_iff₀ hL_pos).mp hlt
  have hlog_gt : (1 / √2 - ε) * L < Real.log (√x / S) := (lt_div_iff₀ hL_pos).mp hgt
  have hexp_upper : √x / S ≤ Real.exp ((1 / √2 + ε) * L) := by
    rw [← Real.exp_log hquot_pos]
    exact Real.exp_le_exp.mpr hlog_lt.le
  have hexp_lower : Real.exp ((1 / √2 - ε) * L) ≤ √x / S := by
    rw [← Real.exp_log hquot_pos]
    exact Real.exp_le_exp.mpr hlog_gt.le
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (Real.exp_pos _)]
    have h := (div_le_iff₀ hS_pos).mp hexp_upper
    linarith
  · rw [le_div_iff₀ (Real.exp_pos _)]
    have h := (le_div_iff₀ hS_pos).mp hexp_lower
    linarith

/-- **Balasubramanian–Calado–Queffélec $m$-Homogeneous Dirichlet Sidon Bounds**
(R. Balasubramanian, B. Calado, and H. Queffélec, *Studia Math.* **175** (2006), 285–304): for
every integer $m \ge 1$, there exist $x_0 \ge 3$ and constants $0 < c_1 \le c_2$ depending only on
$m$ such that for all real $x \ge x_0$,
$$c_1 \frac{x^{\frac{m - 1}{2 m}}}{(\log x)^{\frac{m - 1}{2}}} \le
\mathrm{Sid}_{\mathrm{Dir}}\bigl(N_\Omega(m, x)\bigr) \le
c_2 \frac{x^{\frac{m - 1}{2 m}}}{(\log x)^{\frac{m - 1}{2}}}.$$ -/
theorem balasubramanian_calado_queffelec_homogeneous_sidon_bounds :
    ∀ m : ℕ, 1 ≤ m → ∃ x₀ c₁ c₂ : ℝ, 3 ≤ x₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x : ℝ, x₀ ≤ x →
        c₁ * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) /
          (Real.log x) ^ (((m : ℝ) - 1) / 2)) ≤
          dirichletSidonConstant (omegaShell m x) ∧
        dirichletSidonConstant (omegaShell m x) ≤
          c₂ * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) /
            (Real.log x) ^ (((m : ℝ) - 1) / 2)) :=
  homogeneous_sidon_bounds

/-- Asymptotic `IsBigO` bound $\mathrm{Sid}_{\mathrm{Dir}}(N_\Omega(m, x)) =
O_m\bigl(x^{(m - 1)/(2 m)} / (\log x)^{(m - 1)/2}\bigr)$ as $x \to \infty$ for every fixed
$m \ge 1$. -/
theorem dirichletSidonConstant_omegaShell_isBigO {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ dirichletSidonConstant (omegaShell m x)) =O[atTop]
      fun x : ℝ ↦ x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ (((m : ℝ) - 1) / 2) := by
  obtain ⟨x₀, c₁, c₂, hx₀3, hc₁, hc₁₂, hbcq⟩ :=
    balasubramanian_calado_queffelec_homogeneous_sidon_bounds m hm
  refine IsBigO.of_bound c₂ ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsid_nn : 0 ≤ dirichletSidonConstant (omegaShell m x) := by
    rw [← dirichletSidonConstant_empty]
    exact dirichletSidonConstant_mono (Finset.empty_subset _)
  have hrhs_pos : 0 < x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ (((m : ℝ) - 1) / 2) :=
    div_pos (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_pos_of_pos hlogx_pos _)
  rw [Real.norm_of_nonneg hsid_nn, Real.norm_of_nonneg hrhs_pos.le]
  exact (hbcq x hx).2

end SteinhausMultiplicative

end

end
