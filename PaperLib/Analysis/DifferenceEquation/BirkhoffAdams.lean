module

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import PaperLib.Analysis.DifferenceEquation.Basic
public import PaperLib.Analysis.DifferenceEquation.BirkhoffAdamsFormal
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-!
# Birkhoff–Adams Super-Polynomial Perturbations and Variation-of-Parameters Contractions

Analytic perturbation infrastructure and variation-of-parameters Banach contraction engines for
realizing formal Birkhoff–Adams asymptotic series as genuine solutions of second-order linear
difference equations $x(n + 2) = p(n)\,x(n + 1) + q(n)\,x(n)$:

1. **Super-polynomial Poincaré scale perturbations and growth bounds**: invariance of all-orders
   Poincaré asymptotic expansions along `invNatScale` and `invSqrtNatScale` under super-polynomial
   $O(n^{-M})$ perturbations (`hasAllOrders_add_superpoly_invNat`,
   `hasAllOrders_add_superpoly_invSqrtNat`), closure of super-polynomial decay under polynomial
   and logarithmic multiplication and index shifts, leading limits of Borel–Ritt realizations,
   and subexponential decay bounds (`exp_neg_mul_sqrt_isBigO`, `sqrt_sub_sqrt_ge`).
2. **Casoratian perturbation limit (`casoratian_perturb_tendsto`)**: preservation of weighted
   normalized Casoratian limits $w(n)\,W(x_1, x_2)(n + 1) / (s_1(n + 1)\,s_2(n + 1)) \to L$
   when $(x_i - y_i) / s_i$ decays super-polynomially to all orders.
3. **Super-polynomial variation-of-parameters contraction engines**: backward-only, subdominant,
   and dominant weighted-box contractions (`exists_variation_backward`,
   `exists_variation_subdominant`, `exists_variation_dominant`) converting ansatz pairs with
   super-polynomial residuals into genuine tail solutions whose variation coefficients match
   prescribed constants up to super-polynomial $O(n^{-M})$ error for every $M \in \mathbb{N}$.

## Main declarations

* `DifferenceEquation.invNatScale_isBigO_of_superpoly`,
  `DifferenceEquation.invSqrtNatScale_isBigO_of_superpoly`,
  `DifferenceEquation.hasAllOrders_add_superpoly_invNat`,
  `DifferenceEquation.hasAllOrders_add_superpoly_invSqrtNat`
* `DifferenceEquation.isBigO_superpoly_mul_pow`, `DifferenceEquation.isBigO_superpoly_mul_one`,
  `DifferenceEquation.isBigO_superpoly_mul_log`, `DifferenceEquation.isBigO_superpoly_shift`,
  `DifferenceEquation.isBigO_shift_one`
* `DifferenceEquation.tendsto_borelRittNat_atTop`,
  `DifferenceEquation.tendsto_borelRittSqrtNat_atTop`,
  `DifferenceEquation.tendsto_one_add_inv_cpow_atTop`,
  `DifferenceEquation.isBigO_cpow_nat_le`, `DifferenceEquation.tendsto_rpow_zero_of_re_neg`,
  `DifferenceEquation.tendsto_exp_neg_sqrt_zero`, `DifferenceEquation.exp_neg_mul_sqrt_isBigO`,
  `DifferenceEquation.sqrt_sub_sqrt_ge`, `DifferenceEquation.tendsto_pow_nat_mul_rpow_zero`
* `DifferenceEquation.casoratian_perturb_tendsto`
* `DifferenceEquation.exists_variation_backward`,
  `DifferenceEquation.exists_variation_subdominant`,
  `DifferenceEquation.exists_variation_dominant`

## References

* Davide Batic, Marek Nowakowski, *The mathematical foundations of the asymptotic iteration
  method*, arXiv:2303.03262 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Asymptotics
open scoped Topology BigOperators

namespace DifferenceEquation

/-! ### 1. Analytic, Super-Polynomial, and Casoratian Perturbation Helpers -/

section Helpers

private lemma nat_cast_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast Nat.succ_le_iff.mp hn

private lemma nat_cast_ne_zero_complex {n : ℕ} (hn : 1 ≤ n) : (n : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'

private lemma cpow_nat_ne_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) (α : ℂ) : (n : ℂ) ^ α ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (nat_cast_ne_zero_complex hn)]
  exact Complex.exp_ne_zero _

private lemma invSqrtNatScale_two_mul_eq (j n : ℕ) :
    invSqrtNatScale (2 * j) n = invNatScale j n := by
  simp only [invSqrtNatScale_apply, invNatScale_apply, pow_mul]
  congr 1
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- Super-polynomial real inverse-power decay $O(n^{-M})$ for all $M \in \mathbb{N}$ implies
$O(\varphi_N)$ along `invNatScale` for every order $N \in \mathbb{N}$. -/
theorem invNatScale_isBigO_of_superpoly {f : ℕ → ℂ}
    (hf : ∀ M : ℕ, f =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) (N : ℕ) :
    f =O[atTop] invNatScale N := by
  refine isBigO_norm_right.mp ?_
  exact (isBigO_norm_right.mpr (hf N)).congr_right fun n ↦ by
    simp only [invNatScale_apply, norm_pow, norm_inv, Complex.norm_natCast,
      Real.norm_natCast]

/-- Super-polynomial real inverse-power decay $O(n^{-M})$ for all $M \in \mathbb{N}$ implies
$O(\psi_N)$ along `invSqrtNatScale` for every half-integer order $N \in \mathbb{N}$. -/
theorem invSqrtNatScale_isBigO_of_superpoly {f : ℕ → ℂ}
    (hf : ∀ M : ℕ, f =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) (N : ℕ) :
    f =O[atTop] invSqrtNatScale N := by
  let M : ℕ := (N + 1) / 2
  have h1 : f =O[atTop] invNatScale M := invNatScale_isBigO_of_superpoly hf M
  have h2 : invNatScale M =O[atTop] invSqrtNatScale N :=
    (isAsymptoticScale_invSqrtNatScale.isBigO_of_le (show N ≤ 2 * M by omega)).congr_left
      fun n ↦ invSqrtNatScale_two_mul_eq M n
  exact h1.trans h2

/-- Perturbing a sequence by a super-polynomially decaying difference $f(n) - g(n) = O(n^{-M})$
preserves its all-orders Poincaré expansion along `invNatScale`. -/
theorem hasAllOrders_add_superpoly_invNat {f g c : ℕ → ℂ}
    (hg : HasAllOrdersPoincareExpansion atTop invNatScale g c)
    (hdiff : ∀ M : ℕ, (fun n ↦ f n - g n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) :
    HasAllOrdersPoincareExpansion atTop invNatScale f c := fun N ↦
  ((invNatScale_isBigO_of_superpoly hdiff N).add (hg N)).congr_left fun n ↦ by
    change (f n - g n) + (g n - ∑ k ∈ range N, invNatScale k n • c k) =
      f n - ∑ k ∈ range N, invNatScale k n • c k
    abel

/-- Perturbing a sequence by a super-polynomially decaying difference $f(n) - g(n) = O(n^{-M})$
preserves its all-orders Poincaré expansion along `invSqrtNatScale`. -/
theorem hasAllOrders_add_superpoly_invSqrtNat {f g c : ℕ → ℂ}
    (hg : HasAllOrdersPoincareExpansion atTop invSqrtNatScale g c)
    (hdiff : ∀ M : ℕ, (fun n ↦ f n - g n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) :
    HasAllOrdersPoincareExpansion atTop invSqrtNatScale f c := fun N ↦
  ((invSqrtNatScale_isBigO_of_superpoly hdiff N).add (hg N)).congr_left fun n ↦ by
    change (f n - g n) + (g n - ∑ k ∈ range N, invSqrtNatScale k n • c k) =
      f n - ∑ k ∈ range N, invSqrtNatScale k n • c k
    abel

/-- Multiplying a super-polynomially decaying sequence $f(n) = O(n^{-M})$ by a polynomially
bounded sequence $g(n) = O(n^D)$ preserves super-polynomial decay to all orders. -/
theorem isBigO_superpoly_mul_pow {f : ℕ → ℂ} {g : ℕ → ℂ} {D : ℕ}
    (hf : ∀ M : ℕ, f =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M))
    (hg : g =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ D)) :
    ∀ M : ℕ, (fun n ↦ f n * g n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := by
  intro M
  refine ((hf (M + D)).mul hg).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := (nat_cast_pos_of_one_le hn).ne'
  rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hn0, one_pow, mul_one]

/-- Multiplying a super-polynomially decaying sequence $f(n) = O(n^{-M})$ by a bounded sequence
$g(n) = O(1)$ preserves super-polynomial decay to all orders. -/
theorem isBigO_superpoly_mul_one {f g : ℕ → ℂ}
    (hf : ∀ M : ℕ, f =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M))
    (hg : g =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ M : ℕ, (fun n ↦ f n * g n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) :=
  fun M ↦ isBigO_superpoly_mul_pow (D := 0) hf (by simpa using hg) M

private lemma isBigO_log_nat_atTop :
    (fun n : ℕ ↦ Complex.log (n : ℂ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) := by linarith
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hn1),
      Real.norm_of_nonneg hpos.le, one_mul]
    linarith [Real.log_le_sub_one_of_pos hpos]⟩

/-- Multiplying a super-polynomially decaying sequence $f(n) = O(n^{-M})$ by $\log n$ preserves
super-polynomial decay to all orders. -/
theorem isBigO_superpoly_mul_log {f : ℕ → ℂ}
    (hf : ∀ M : ℕ, f =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) :
    ∀ M : ℕ, (fun n ↦ f n * Complex.log (n : ℂ)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) :=
  isBigO_superpoly_mul_pow (D := 1) hf (by simpa using isBigO_log_nat_atTop)

/-- Shifting the index of a super-polynomially decaying sequence $f(n) = O(n^{-M})$ by $h \in
\mathbb{N}$ preserves super-polynomial decay to all orders. -/
theorem isBigO_superpoly_shift {f : ℕ → ℂ}
    (hf : ∀ M : ℕ, f =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) (h : ℕ) :
    ∀ M : ℕ, (fun n ↦ f (n + h)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := by
  intro M
  refine ((hf M).comp_tendsto (tendsto_add_atTop_nat h)).trans ?_
  refine isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := nat_cast_pos_of_one_le hn
  simp only [Function.comp_def, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr _) _),
    Nat.cast_nonneg, one_mul]
  exact pow_le_pow_left₀ (by positivity)
    (inv_anti₀ hn0 (by exact_mod_cast Nat.le_add_right n h)) M

/-- Shifting the index of a bounded sequence $f(n) = O(1)$ by $1$ preserves $O(1)$ boundedness. -/
theorem isBigO_shift_one {f : ℕ → ℂ} (hf : f =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n ↦ f (n + 1)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  hf.comp_tendsto (tendsto_add_atTop_nat 1)

/-- The discrete Borel–Ritt realization `borelRittNat c` converges at infinity to its leading
formal coefficient `c 0`. -/
theorem tendsto_borelRittNat_atTop (c : ℕ → ℂ) :
    Tendsto (borelRittNat c) atTop (𝓝 (c 0)) := by
  have h := (hasAllOrdersPoincareExpansion_borelRittNat c 1).tendsto_inv_smul_sub_sum
    isAsymptoticScale_invNatScale (invNatScale_eventually_ne_zero 0)
  exact h.congr fun n ↦ by
    simp only [invNatScale_apply, pow_zero, inv_one, one_smul, range_zero, sum_empty, sub_zero]

/-- The half-integer Borel–Ritt realization `borelRittSqrtNat c` converges at infinity to its
leading formal coefficient `c 0`. -/
theorem tendsto_borelRittSqrtNat_atTop (c : ℕ → ℂ) :
    Tendsto (borelRittSqrtNat c) atTop (𝓝 (c 0)) := by
  have h := (hasAllOrdersPoincareExpansion_borelRittSqrtNat c 1).tendsto_inv_smul_sub_sum
    isAsymptoticScale_invSqrtNatScale (invSqrtNatScale_eventually_ne_zero 0)
  exact h.congr fun n ↦ by
    simp only [invSqrtNatScale_apply, pow_zero, inv_one, one_smul, range_zero, sum_empty, sub_zero]

/-- For every complex exponent $\alpha \in \mathbb{C}$, $(1 + n^{-1})^\alpha \to 1$ as
$n \to \infty$. -/
theorem tendsto_one_add_inv_cpow_atTop (α : ℂ) :
    Tendsto (fun n : ℕ ↦ (1 + (n : ℂ)⁻¹) ^ α) atTop (𝓝 1) := by
  have h := (hasAllOrdersPoincareExpansion_one_add_cpow 1 α 1).tendsto_inv_smul_sub_sum
    isAsymptoticScale_invNatScale (invNatScale_eventually_ne_zero 0)
  simpa only [invNatScale_apply, pow_zero, inv_one, one_smul, range_zero, sum_empty, sub_zero,
    Nat.cast_one, one_mul, genBinom_zero] using h

/-- If $\mathrm{Re}(\alpha) \le D$ for $D \in \mathbb{N}$, then the complex power sequence
$n^\alpha$ satisfies $n^\alpha = O(n^D)$ as $n \to \infty$. -/
theorem isBigO_cpow_nat_le {α : ℂ} {D : ℕ} (hD : α.re ≤ (D : ℝ)) :
    (fun n : ℕ ↦ (n : ℂ) ^ α) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ D) := by
  refine isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  have hpos := nat_cast_pos_of_one_le hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_le_iff.mp hn),
    Real.norm_of_nonneg (pow_nonneg hpos.le D), one_mul, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hn1 hD

/-- If $\mathrm{Re}(\gamma) < 0$, then $n^\gamma \to 0$ in $\mathbb{C}$ as $n \to \infty$. -/
theorem tendsto_rpow_zero_of_re_neg {γ : ℂ} (hγ : γ.re < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) ^ γ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_neg_atTop (neg_pos.mpr hγ) |>.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [Complex.norm_natCast_cpow_of_pos (Nat.succ_le_iff.mp hn)]

/-- For every $\delta > 0$, $\exp(-\delta \sqrt{n}) \to 0$ as $n \to \infty$. -/
theorem tendsto_exp_neg_sqrt_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-δ * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h1 : Tendsto (fun n : ℕ ↦ δ * Real.sqrt (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hδ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h1

/-- Subexponential decay $\exp(-\delta \sqrt{n})$ with $\delta > 0$ dominates every inverse
polynomial power $O(n^{-M})$ as $n \to \infty$. -/
theorem exp_neg_mul_sqrt_isBigO {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    (fun n : ℕ ↦ Real.exp (-δ * Real.sqrt (n : ℝ))) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := by
  let C : ℝ := (Nat.factorial (2 * M) : ℝ) / δ ^ (2 * M)
  refine isBigO_iff.mpr ⟨C, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  have hpos := nat_cast_pos_of_one_le hn
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hprod : 0 ≤ δ * Real.sqrt (n : ℝ) := mul_nonneg hδ.le hsqrt
  have hexp := Real.pow_div_factorial_le_exp (δ * Real.sqrt (n : ℝ)) hprod (2 * M)
  have hpow : (δ * Real.sqrt (n : ℝ)) ^ (2 * M) = δ ^ (2 * M) * (n : ℝ) ^ M := by
    rw [mul_pow, show (Real.sqrt (n : ℝ)) ^ (2 * M) = (Real.sqrt (n : ℝ) ^ 2) ^ M by rw [pow_mul],
      Real.sq_sqrt hpos.le]
  rw [hpow] at hexp
  have hinv : Real.exp (-δ * Real.sqrt (n : ℝ)) ≤ C * ((n : ℝ)⁻¹) ^ M := by
    rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    have hfac : 0 < (Nat.factorial (2 * M) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * M)
    have hδp : 0 < δ ^ (2 * M) := pow_pos hδ (2 * M)
    have hnp : 0 < (n : ℝ) ^ M := pow_pos hpos M
    have h1 : 1 ≤ ((Nat.factorial (2 * M) : ℝ) / δ ^ (2 * M) * ((n : ℝ)⁻¹) ^ M) *
        Real.exp (δ * Real.sqrt (n : ℝ)) := by
      calc (1 : ℝ) = ((Nat.factorial (2 * M) : ℝ) / δ ^ (2 * M) * ((n : ℝ)⁻¹) ^ M) *
            (δ ^ (2 * M) * (n : ℝ) ^ M / (Nat.factorial (2 * M) : ℝ)) := by
              rw [inv_pow]; field_simp [hfac.ne', hδp.ne', hnp.ne']
        _ ≤ ((Nat.factorial (2 * M) : ℝ) / δ ^ (2 * M) * ((n : ℝ)⁻¹) ^ M) *
            Real.exp (δ * Real.sqrt (n : ℝ)) := by
              gcongr
    simpa [C, mul_assoc] using h1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) M)]
  exact hinv

/-- Dyadic square-root separation: for $n \ge 1$ and $k < n / 2$, one has
$\sqrt{n} - \sqrt{k} \ge \sqrt{n} / 4$. -/
theorem sqrt_sub_sqrt_ge {n k : ℕ} (hn : 1 ≤ n) (hk : k < n / 2) :
    Real.sqrt (n : ℝ) / 4 ≤ Real.sqrt (n : ℝ) - Real.sqrt (k : ℝ) := by
  have hpos := nat_cast_pos_of_one_le hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hpos
  have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have : (k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hk.le
    exact this.trans (by exact_mod_cast Nat.cast_div_le (m := n) (n := 2) (α := ℝ))
  have hsk : Real.sqrt (k : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) := Real.sqrt_le_sqrt hk_le
  have hsk_le_sn : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) / 2) := by positivity
  have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) / 2)) *
      (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) / 2)) = (n : ℝ) / 2 := by
    calc _ = (Real.sqrt (n : ℝ)) ^ 2 - (Real.sqrt ((n : ℝ) / 2)) ^ 2 := by ring
      _ = (n : ℝ) - (n : ℝ) / 2 := by rw [Real.sq_sqrt hpos.le, Real.sq_sqrt (by linarith)]
      _ = (n : ℝ) / 2 := by ring
  have h1 : Real.sqrt (n : ℝ) / 4 ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) / 2) := by
    have hmul : (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) / 2)) * (Real.sqrt (n : ℝ) / 4) ≤
        (n : ℝ) / 2 := by
      have hle2 : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) / 2) ≤ 2 * Real.sqrt (n : ℝ) := by
        linarith
      calc (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) / 2)) * (Real.sqrt (n : ℝ) / 4)
          ≤ (2 * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 4) := by gcongr
        _ = (Real.sqrt (n : ℝ)) ^ 2 / 2 := by ring
        _ = (n : ℝ) / 2 := by rw [Real.sq_sqrt hpos.le]
    have hdiv : Real.sqrt (n : ℝ) / 4 ≤
        ((n : ℝ) / 2) / (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) / 2)) :=
      (le_div_iff₀ hsum_pos).mpr (by linarith)
    have heq : ((n : ℝ) / 2) / (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) / 2)) =
        Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) / 2) :=
      ((eq_div_iff hsum_pos.ne').mpr hdiff).symm
    linarith
  linarith

/-- Polynomial-times-geometric decay: for $0 \le q < 1$ and $K \in \mathbb{N}$,
$n^K q^n \to 0$ as $n \to \infty$. -/
theorem tendsto_pow_nat_mul_rpow_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K * q ^ n) atTop (𝓝 0) :=
  tendsto_pow_const_mul_const_pow_of_lt_one K hq0 hq1

private lemma summable_inv_nat_sq (C : ℝ) :
    Summable (fun k : ℕ ↦ C * ((k : ℝ)⁻¹) ^ 2) := by
  have h : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by omega)
  exact (h.mul_left C).congr fun k ↦ by rw [inv_pow]

private lemma exists_tsum_inv_sq_tail_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ N : ℕ, max N₀ 1 ≤ N ∧
      ∑' m : ℕ, C * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2) ≤ ε := by
  have hsum : Summable (fun k : ℕ ↦ max C 0 * ((k : ℝ)⁻¹) ^ 2) :=
    summable_inv_nat_sq (max C 0)
  have ht := tendsto_sum_nat_add (fun k : ℕ ↦ max C 0 * ((k : ℝ)⁻¹) ^ 2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨max (max N₀ 1) M, le_max_left _ _, ?_⟩
  let N := max (max N₀ 1) M
  have hleM : M ≤ N := le_max_right _ _
  have h1 : ∑' m : ℕ, max C 0 * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2) < ε := by
    simpa only [Nat.add_comm N] using hM N hleM
  have hsumN : Summable (fun m : ℕ ↦ max C 0 * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr hsum
  have hsumCN : Summable (fun m : ℕ ↦ C * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr (summable_inv_nat_sq C)
  have hle_tsum : ∑' m : ℕ, C * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2) ≤
      ∑' m : ℕ, max C 0 * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2) :=
    hsumCN.tsum_le_tsum (fun m ↦ by
      gcongr
      exact le_max_left C 0) hsumN
  exact hle_tsum.trans h1.le

private lemma tsum_inv_sq_mono {C : ℝ} (hC : 0 ≤ C) {N n : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n) :
    ∑' m : ℕ, C * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) ≤
      ∑' m : ℕ, C * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2) := by
  have hsumN : Summable (fun m : ℕ ↦ C * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr (summable_inv_nat_sq C)
  have hsumn : Summable (fun m : ℕ ↦ C * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
    simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr (summable_inv_nat_sq C)
  refine hsumn.tsum_le_tsum (fun m ↦ ?_) hsumN
  have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := nat_cast_pos_of_one_le (by omega)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ hpos (by exact_mod_cast Nat.add_le_add_right hNn m)) 2) hC

/-- **Casoratian perturbation limit**: if the weighted normalized Casoratian
$w(n)\,W(y_1, y_2)(n + 1) / (s_1(n + 1)\,s_2(n + 1))$ tends to $L$, $w(n) = O(n^D)$ grows at
most polynomially, $y_i / s_i$ and $s_i(n + 1) / s_i(n)$ are bounded, and $(x_i - y_i) / s_i$
decays super-polynomially to all orders, then
$w(n)\,W(x_1, x_2)(n + 1) / (s_1(n + 1)\,s_2(n + 1))$ also tends to $L$. -/
theorem casoratian_perturb_tendsto {y₁ y₂ s₁ s₂ x₁ x₂ w : ℕ → ℂ} {L : ℂ} {D : ℕ}
    (hW : Tendsto (fun n ↦ w n * casoratian y₁ y₂ (n + 1) / (s₁ (n + 1) * s₂ (n + 1)))
      atTop (𝓝 L))
    (hw : w =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ D))
    (hs₁ : ∀ᶠ n in atTop, s₁ n ≠ 0) (hs₂ : ∀ᶠ n in atTop, s₂ n ≠ 0)
    (hy₁ : (fun n ↦ y₁ n / s₁ n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hy₂ : (fun n ↦ y₂ n / s₂ n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hs₁r : (fun n ↦ s₁ (n + 1) / s₁ n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hs₂r : (fun n ↦ s₂ (n + 1) / s₂ n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (he₁ : ∀ M : ℕ, (fun n ↦ (x₁ n - y₁ n) / s₁ n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M))
    (he₂ : ∀ M : ℕ, (fun n ↦ (x₂ n - y₂ n) / s₂ n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) :
    Tendsto (fun n ↦ w n * casoratian x₁ x₂ (n + 1) / (s₁ (n + 1) * s₂ (n + 1)))
      atTop (𝓝 L) := by
  let u₁ : ℕ → ℂ := fun n ↦ y₁ n / s₁ n
  let u₂ : ℕ → ℂ := fun n ↦ y₂ n / s₂ n
  let d₁ : ℕ → ℂ := fun n ↦ (x₁ n - y₁ n) / s₁ n
  let d₂ : ℕ → ℂ := fun n ↦ (x₂ n - y₂ n) / s₂ n
  have hd₁ : ∀ M, d₁ =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := he₁
  have hd₂ : ∀ M, d₂ =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := he₂
  let E : ℕ → ℂ := fun n ↦
    (s₂ (n + 2) / s₂ (n + 1)) * (u₁ (n + 1) * d₂ (n + 2) + d₁ (n + 1) * u₂ (n + 2) +
      d₁ (n + 1) * d₂ (n + 2)) -
    (s₁ (n + 2) / s₁ (n + 1)) * (u₂ (n + 1) * d₁ (n + 2) + d₂ (n + 1) * u₁ (n + 2) +
      d₂ (n + 1) * d₁ (n + 2))
  have hE_super : ∀ M, E =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := by
    intro M
    have hu₁1 := isBigO_shift_one hy₁
    have hu₂2 := isBigO_shift_one (isBigO_shift_one hy₂)
    have hu₂1 := isBigO_shift_one hy₂
    have hu₁2 := isBigO_shift_one (isBigO_shift_one hy₁)
    have hs₁1 := isBigO_shift_one hs₁r
    have hs₂1 := isBigO_shift_one hs₂r
    have hd₁1 := isBigO_superpoly_shift hd₁ 1
    have hd₂1 := isBigO_superpoly_shift hd₂ 1
    have hd₁2 := isBigO_superpoly_shift hd₁ 2
    have hd₂2 := isBigO_superpoly_shift hd₂ 2
    have hsum1 : ∀ K, (fun n ↦ u₁ (n + 1) * d₂ (n + 2) + d₁ (n + 1) * u₂ (n + 2) +
        d₁ (n + 1) * d₂ (n + 2)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ K) := fun K ↦ by
      have t1 := (isBigO_superpoly_mul_one hd₂2 hu₁1 K).congr_left fun n ↦ mul_comm _ _
      have t2 := isBigO_superpoly_mul_one hd₁1 hu₂2 K
      have hd22_0 : (fun n ↦ d₂ (n + 2)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
        simpa using hd₂2 0
      have t3 := isBigO_superpoly_mul_one hd₁1 hd22_0 K
      exact (t1.add t2).add t3
    have hsum2 : ∀ K, (fun n ↦ u₂ (n + 1) * d₁ (n + 2) + d₂ (n + 1) * u₁ (n + 2) +
        d₂ (n + 1) * d₁ (n + 2)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ K) := fun K ↦ by
      have t4 := (isBigO_superpoly_mul_one hd₁2 hu₂1 K).congr_left fun n ↦ mul_comm _ _
      have t5 := isBigO_superpoly_mul_one hd₂1 hu₁2 K
      have hd12_0 : (fun n ↦ d₁ (n + 2)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
        simpa using hd₁2 0
      have t6 := isBigO_superpoly_mul_one hd₂1 hd12_0 K
      exact (t4.add t5).add t6
    exact ((isBigO_superpoly_mul_one hsum1 hs₂1 M).congr_left fun n ↦ mul_comm _ _).sub
      ((isBigO_superpoly_mul_one hsum2 hs₁1 M).congr_left fun n ↦ mul_comm _ _)
  have hwE : (fun n ↦ w n * E n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 1) := by
    have := isBigO_superpoly_mul_pow hE_super hw 1
    exact this.congr_left fun n ↦ mul_comm _ _
  have hwE_zero : Tendsto (fun n ↦ w n * E n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 1) atTop (𝓝 0) := by
      simpa only [Function.comp_def, pow_one] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    exact hwE.trans_tendsto hinv
  have hsum : Tendsto (fun n ↦ w n * casoratian y₁ y₂ (n + 1) / (s₁ (n + 1) * s₂ (n + 1)) +
      w n * E n) atTop (𝓝 L) := by
    simpa only [add_zero] using hW.add hwE_zero
  refine hsum.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hs₁,
    (tendsto_add_atTop_nat 2).eventually hs₁,
    (tendsto_add_atTop_nat 1).eventually hs₂,
    (tendsto_add_atTop_nat 2).eventually hs₂] with n hs11 hs12 hs21 hs22
  have hs11' : s₁ (n + 1) ≠ 0 := hs11
  have hs12' : s₁ (n + 2) ≠ 0 := hs12
  have hs21' : s₂ (n + 1) ≠ 0 := hs21
  have hs22' : s₂ (n + 2) ≠ 0 := hs22
  simp only [casoratian_apply, E, u₁, u₂, d₁, d₂]
  field_simp [hs11', hs12', hs21', hs22']
  ring

end Helpers

/-! ### 2. Super-Polynomial Variation-of-Parameters Contraction Engine -/

section ContractionEngine

private lemma exists_norm_bound_pow {f : ℕ → ℂ} {D : ℕ}
    (hf : f =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D)) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ k, N ≤ k → ‖f k‖ ≤ C * (k : ℝ) ^ D := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  refine ⟨max C 0, max N 1, le_max_right C 0, fun k hk ↦ ?_⟩
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 := hN k (by omega)
  rw [Real.norm_of_nonneg (pow_nonneg hk0 D)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hk0 D))

private lemma exists_norm_bound_inv_pow {f : ℕ → ℂ} {M : ℕ}
    (hf : f =O[atTop] (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M)) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ k, N ≤ k → ‖f k‖ ≤ C * ((k : ℝ)⁻¹) ^ M := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  refine ⟨max C 0, max N 1, le_max_right C 0, fun k hk ↦ ?_⟩
  have hk0 : 0 ≤ ((k : ℝ)⁻¹) ^ M := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) M
  have h1 := hN k (by omega)
  rw [Real.norm_of_nonneg hk0] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hk0)

private lemma exists_backward_kernel_fixedPoint
    {K : ℕ → ℕ → (ℂ × ℂ) → (ℂ × ℂ)} {a₀ b₀ : ℂ} (Nmin : ℕ)
    (hK_add : ∀ n k u v, K n k (u - v) = K n k u - K n k v)
    (hK_bound : ∀ M : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧
      ∀ n, N₀ ≤ n → ∀ k, n ≤ k → ∀ u : ℂ × ℂ, ‖K n k u‖ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖) :
    ∃ (N : ℕ) (u : ℕ → ℂ × ℂ), Nmin ≤ N ∧ 1 ≤ N ∧
      (∀ n, N ≤ n → u n = (a₀, b₀) - ∑' m : ℕ, K n (n + m) (u (n + m))) ∧
      (∀ n, N ≤ n → Summable (fun m : ℕ ↦ ‖K n (n + m) (u (n + m))‖)) ∧
      (∀ M : ℕ, (fun n ↦ u n - (a₀, b₀)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) := by
  obtain ⟨C₀, N₀, hC₀, hbK₀⟩ := hK_bound 0
  let R0 : ℝ := ‖(a₀, b₀)‖ + 1
  have hR0 : 1 ≤ R0 := by linarith [norm_nonneg (a₀, b₀)]
  obtain ⟨N, hNN, htail⟩ := exists_tsum_inv_sq_tail_le C₀
    (by positivity : 0 < 1 / (4 * R0)) (max N₀ Nmin)
  have hNN₀ : N₀ ≤ N := by omega
  have hNmin : Nmin ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  let Mbox : ℕ → ℝ := fun n ↦ if N ≤ n then 1 / 2 else 0
  let u₀ : ℕ → ℂ × ℂ := fun _ ↦ (a₀, b₀)
  let T : (ℕ → ℂ × ℂ) → (ℕ → ℂ × ℂ) := fun u n ↦
    if N ≤ n then (a₀, b₀) - ∑' m : ℕ, K n (n + m) (u (n + m)) else (a₀, b₀)
  have hMbox : ∀ n, 0 ≤ Mbox n := fun n ↦ by by_cases hn : N ≤ n <;> simp [Mbox, hn]
  have hu_bound : ∀ u : ℕ → ℂ × ℂ, (∀ n, ‖u n - u₀ n‖ ≤ Mbox n) →
      ∀ m, N ≤ m → ‖u m‖ ≤ R0 := fun u hu m hm ↦ by
    have h1 := hu m
    simp only [Mbox, u₀, hm, ↓reduceIte] at h1
    calc ‖u m‖ = ‖(u m - (a₀, b₀)) + (a₀, b₀)‖ := by abel_nf
      _ ≤ ‖u m - (a₀, b₀)‖ + ‖(a₀, b₀)‖ := norm_add_le _ _
      _ ≤ R0 := by dsimp only [R0]; linarith
  have hsum_K_norm : ∀ u : ℕ → ℂ × ℂ, (∀ n, ‖u n - u₀ n‖ ≤ Mbox n) →
      ∀ n, N ≤ n → Summable (fun m : ℕ ↦ ‖K n (n + m) (u (n + m))‖) := fun u hu n hn ↦ by
    have hs : Summable (fun m : ℕ ↦ (C₀ * R0) * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
      simpa only [Nat.add_comm n] using
        (summable_nat_add_iff n).mpr (summable_inv_nat_sq (C₀ * R0))
    refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hun := hu_bound u hu (n + m) (by omega)
    calc ‖K n (n + m) (u (n + m))‖
        ≤ C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ (0 + 2)) * ‖u (n + m)‖ :=
          hbK₀ n (by omega) (n + m) (by omega) _
      _ ≤ (C₀ * R0) * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) := by
          simp only [zero_add]
          have hc0 : 0 ≤ C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hun hc0]
  have hmap : ∀ u : ℕ → ℂ × ℂ, (∀ n, ‖u n - u₀ n‖ ≤ Mbox n) →
      ∀ n, ‖T u n - u₀ n‖ ≤ Mbox n := fun u hu n ↦ by
    by_cases hn : N ≤ n
    · simp only [T, u₀, Mbox, hn, ↓reduceIte, sub_sub_cancel_left, norm_neg]
      have hs := hsum_K_norm u hu n hn
      have hsC : Summable (fun m : ℕ ↦ C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
        simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr (summable_inv_nat_sq C₀)
      calc ‖∑' m : ℕ, K n (n + m) (u (n + m))‖
          ≤ ∑' m : ℕ, ‖K n (n + m) (u (n + m))‖ := norm_tsum_le_tsum_norm hs
        _ ≤ ∑' m : ℕ, R0 * (C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) :=
            hs.tsum_le_tsum (fun m ↦ by
              have hun := hu_bound u hu (n + m) (by omega)
              have hk := hbK₀ n (by omega) (n + m) (by omega) (u (n + m))
              simp only [zero_add] at hk
              calc ‖K n (n + m) (u (n + m))‖
                  ≤ C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) * R0 :=
                    hk.trans (mul_le_mul_of_nonneg_left hun (by positivity))
                _ = R0 * (C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by ring) (hsC.mul_left R0)
        _ = R0 * ∑' m : ℕ, C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) := tsum_mul_left
        _ ≤ R0 * ∑' m : ℕ, C₀ * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left (tsum_inv_sq_mono hC₀ hN1 hn) (by positivity)
        _ ≤ R0 * (1 / (4 * R0)) := mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 1 / 4 := by field_simp [R0]
        _ ≤ 1 / 2 := by norm_num
    · simp [T, u₀, Mbox, hn]
  have hlip : ∀ u v : ℕ → ℂ × ℂ, (∀ n, ‖u n - u₀ n‖ ≤ Mbox n) →
      (∀ n, ‖v n - u₀ n‖ ≤ Mbox n) → ∀ c : ℝ, 0 ≤ c →
      (∀ n, ‖u n - v n‖ ≤ c * Mbox n) → ∀ n, ‖T u n - T v n‖ ≤ ((1 / 2 : ℝ) * c) * Mbox n := by
    intro u v hu hv c hc huv n
    by_cases hn : N ≤ n
    · simp only [T, Mbox, hn, ↓reduceIte]
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      have hsu := (hsum_K_norm u hu n hn).of_norm
      have hsv := (hsum_K_norm v hv n hn).of_norm
      rw [← hsu.tsum_sub hsv]
      have hsC : Summable (fun m : ℕ ↦ C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
        simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr (summable_inv_nat_sq C₀)
      have hnorm_diff : ∀ m : ℕ, ‖K n (n + m) (u (n + m)) - K n (n + m) (v (n + m))‖ ≤
          (c / 2) * (C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := fun m ↦ by
        have h1 := huv (n + m)
        simp only [Mbox, show N ≤ n + m by omega, ↓reduceIte] at h1
        rw [← hK_add]
        have hk := hbK₀ n (by omega) (n + m) (by omega) (u (n + m) - v (n + m))
        simp only [zero_add] at hk
        calc ‖K n (n + m) (u (n + m) - v (n + m))‖
            ≤ C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) * (c * (1 / 2)) :=
              hk.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
          _ = (c / 2) * (C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by ring
      have hsdiff : Summable (fun m : ℕ ↦
          ‖K n (n + m) (u (n + m)) - K n (n + m) (v (n + m))‖) :=
        (hsC.mul_left (c / 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_diff
      have htail_le : ∑' m : ℕ, C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) ≤ 1 / 4 :=
        (tsum_inv_sq_mono hC₀ hN1 hn).trans
          (htail.trans (by rw [div_le_iff₀ (by positivity)]; linarith))
      calc ‖∑' m : ℕ, (K n (n + m) (u (n + m)) - K n (n + m) (v (n + m)))‖
          ≤ ∑' m : ℕ, ‖K n (n + m) (u (n + m)) - K n (n + m) (v (n + m))‖ :=
            norm_tsum_le_tsum_norm hsdiff
        _ ≤ (c / 2) * ∑' m : ℕ, C₀ * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) := by
            rw [← tsum_mul_left]; exact hsdiff.tsum_le_tsum hnorm_diff (hsC.mul_left (c / 2))
        _ ≤ (c / 2) * (1 / 4) := mul_le_mul_of_nonneg_left htail_le (by positivity)
        _ ≤ ((1 / 2 : ℝ) * c) * (1 / 2) := by linarith
    · simp [T, Mbox, hn]
  obtain ⟨u, ⟨hu_box, hu_fix⟩, -⟩ :=
    exists_seq_fixedPoint_of_contraction hMbox (by norm_num) (by norm_num) hmap hlip
  refine ⟨N, u, hNmin, hN1, fun n hn ↦ ?_, hsum_K_norm u hu_box, fun M ↦ ?_⟩
  · have h := congrFun hu_fix n; simp only [T, hn, ↓reduceIte] at h; exact h.symm
  · obtain ⟨CM, NM, hCM, hbKM⟩ := hK_bound M
    let S2 : ℝ := ∑' j : ℕ, ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 2)
    have hS2_sum : Summable (fun j : ℕ ↦ ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 2)) :=
      ((summable_nat_add_iff 1).mpr (summable_inv_nat_sq 1)).congr fun j ↦ by simp [one_mul]
    refine isBigO_iff.mpr ⟨CM * R0 * S2, (eventually_ge_atTop (max N NM)).mono fun n hn ↦ ?_⟩
    have hn_le : N ≤ n ∧ NM ≤ n := by simpa only [max_le_iff] using hn
    have hpos : (0 : ℝ) < (n : ℝ) := nat_cast_pos_of_one_le (le_trans hN1 hn_le.1)
    have hu_eq := congrFun hu_fix n; simp only [T, hn_le.1, ↓reduceIte] at hu_eq
    have hnorm_sum := hsum_K_norm u hu_box n hn_le.1
    have hbound : ‖u n - (a₀, b₀)‖ ≤
        ∑' m : ℕ, (CM * R0 * ((n : ℝ)⁻¹) ^ M) * ((((m + 1 : ℕ) : ℝ)⁻¹) ^ 2) := by
      rw [← hu_eq, sub_sub_cancel_left, norm_neg]
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans
        (hnorm_sum.tsum_le_tsum (fun m ↦ ?_) (hS2_sum.mul_left _))
      have hun := hu_bound u hu_box (n + m) (le_trans hn_le.1 (Nat.le_add_right n m))
      have hinv_m : ((n + m : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
          (by exact_mod_cast (by omega : m + 1 ≤ n + m))
      have hinv_n : ((n + m : ℕ) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ :=
        inv_anti₀ hpos (by exact_mod_cast Nat.le_add_right n m)
      calc ‖K n (n + m) (u (n + m))‖
          ≤ CM * ((((n + m : ℕ) : ℝ)⁻¹) ^ (M + 2)) * ‖u (n + m)‖ :=
            hbKM n hn_le.2 (n + m) (Nat.le_add_right n m) _
        _ ≤ CM * ((((n + m : ℕ) : ℝ)⁻¹) ^ M * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) * R0 := by
            rw [pow_add]; gcongr
        _ ≤ CM * (((n : ℝ)⁻¹) ^ M * ((((m + 1 : ℕ) : ℝ)⁻¹) ^ 2)) * R0 := by gcongr
        _ = (CM * R0 * ((n : ℝ)⁻¹) ^ M) * ((((m + 1 : ℕ) : ℝ)⁻¹) ^ 2) := by ring
    rw [tsum_mul_left] at hbound
    rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) M)]
    linarith

/-- **Backward variation-of-parameters contraction**: if all four Casoratian-normalized
cross-weights `yᵢ (k + 1) * sⱼ k / W k` grow at most polynomially `O(k ^ D)` while the
normalized residuals decay super-polynomially `O(k⁻¹ ^ M)` for every `M : ℕ`, then for any
target limit `(a₀, b₀)` there exists a tail solution `α n * y₁ n + β n * y₂ n` with
`α - a₀` and `β - b₀` decaying super-polynomially to all orders. -/
theorem exists_variation_backward {p q y₁ y₂ s₁ s₂ : ℕ → ℂ} {a₀ b₀ : ℂ} {D : ℕ}
    (hW : ∀ᶠ k in atTop, casoratian y₁ y₂ (k + 1) ≠ 0)
    (hs₁ : ∀ᶠ k in atTop, s₁ k ≠ 0) (hs₂ : ∀ᶠ k in atTop, s₂ k ≠ 0)
    (hy₁s₁ : (fun k : ℕ ↦ y₁ (k + 1) * s₁ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ D))
    (hy₁s₂ : (fun k : ℕ ↦ y₁ (k + 1) * s₂ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ D))
    (hy₂s₁ : (fun k : ℕ ↦ y₂ (k + 1) * s₁ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ D))
    (hy₂s₂ : (fun k : ℕ ↦ y₂ (k + 1) * s₂ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ D))
    (hR₁ : ∀ M : ℕ, (fun k : ℕ ↦ (y₁ (k + 2) - p k * y₁ (k + 1) - q k * y₁ k) / s₁ k) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M))
    (hR₂ : ∀ M : ℕ, (fun k : ℕ ↦ (y₂ (k + 2) - p k * y₂ (k + 1) - q k * y₂ k) / s₂ k) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M)) :
    ∃ (N : ℕ) (α β : ℕ → ℂ),
      IsOrderTwoSolFrom p q N (fun n ↦ α n * y₁ n + β n * y₂ n) ∧
      (∀ M : ℕ, (fun n ↦ α n - a₀) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) ∧
      (∀ M : ℕ, (fun n ↦ β n - b₀) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) := by
  let W : ℕ → ℂ := fun k ↦ casoratian y₁ y₂ (k + 1)
  let R₁ : ℕ → ℂ := fun k ↦ (y₁ (k + 2) - p k * y₁ (k + 1) - q k * y₁ k) / s₁ k
  let R₂ : ℕ → ℂ := fun k ↦ (y₂ (k + 2) - p k * y₂ (k + 1) - q k * y₂ k) / s₂ k
  let K : ℕ → ℕ → (ℂ × ℂ) → (ℂ × ℂ) := fun _ k u ↦
    ((y₂ (k + 1) * s₁ k / W k) * (u.1 * R₁ k) + (y₂ (k + 1) * s₂ k / W k) * (u.2 * R₂ k),
     -((y₁ (k + 1) * s₁ k / W k) * (u.1 * R₁ k) + (y₁ (k + 1) * s₂ k / W k) * (u.2 * R₂ k)))
  have hK_add : ∀ n k u v, K n k (u - v) = K n k u - K n k v := fun _ k u v ↦ by
    ext <;> simp only [K, Prod.fst_sub, Prod.snd_sub] <;> ring
  have hK_bound : ∀ M : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧
      ∀ n, N₀ ≤ n → ∀ k, n ≤ k → ∀ u : ℂ × ℂ, ‖K n k u‖ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
    intro M
    obtain ⟨C₁₁, N₁₁, hC₁₁, hb₁₁⟩ := exists_norm_bound_pow hy₁s₁
    obtain ⟨C₁₂, N₁₂, hC₁₂, hb₁₂⟩ := exists_norm_bound_pow hy₁s₂
    obtain ⟨C₂₁, N₂₁, hC₂₁, hb₂₁⟩ := exists_norm_bound_pow hy₂s₁
    obtain ⟨C₂₂, N₂₂, hC₂₂, hb₂₂⟩ := exists_norm_bound_pow hy₂s₂
    obtain ⟨CR₁, NR₁, hCR₁, hbR₁⟩ := exists_norm_bound_inv_pow (hR₁ (M + D + 2))
    obtain ⟨CR₂, NR₂, hCR₂, hbR₂⟩ := exists_norm_bound_inv_pow (hR₂ (M + D + 2))
    let C : ℝ := (C₂₁ + C₁₁) * CR₁ + (C₂₂ + C₁₂) * CR₂
    refine ⟨C, max (max (max N₁₁ N₁₂) (max N₂₁ N₂₂)) (max (max NR₁ NR₂) 1), by positivity,
      fun n hn k hnk u ↦ ?_⟩
    have hkb : max (max (max N₁₁ N₁₂) (max N₂₁ N₂₂)) (max (max NR₁ NR₂) 1) ≤ k := le_trans hn hnk
    simp only [max_le_iff] at hkb
    have hpos : (0 : ℝ) < (k : ℝ) := nat_cast_pos_of_one_le hkb.2.2
    have hpow_c : (k : ℝ) ^ D * ((k : ℝ)⁻¹) ^ (M + D + 2) = ((k : ℝ)⁻¹) ^ (M + 2) := by
      rw [show M + D + 2 = D + (M + 2) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
    have hN₁₁ := hb₁₁ k hkb.1.1.1; have hN₁₂ := hb₁₂ k hkb.1.1.2
    have hN₂₁ := hb₂₁ k hkb.1.2.1; have hN₂₂ := hb₂₂ k hkb.1.2.2
    have hNR₁ := hbR₁ k hkb.2.1.1; have hNR₂ := hbR₂ k hkb.2.1.2
    have hu1 := norm_fst_le u; have hu2 := norm_snd_le u
    have h1 : ‖(K n k u).1‖ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
      calc ‖(K n k u).1‖
          ≤ ‖y₂ (k + 1) * s₁ k / W k‖ * (‖u.1‖ * ‖R₁ k‖) +
              ‖y₂ (k + 1) * s₂ k / W k‖ * (‖u.2‖ * ‖R₂ k‖) :=
            (norm_add_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
        _ ≤ (C₂₁ * (k : ℝ) ^ D) * (‖u‖ * (CR₁ * ((k : ℝ)⁻¹) ^ (M + D + 2))) +
              (C₂₂ * (k : ℝ) ^ D) * (‖u‖ * (CR₂ * ((k : ℝ)⁻¹) ^ (M + D + 2))) := by gcongr
        _ = (C₂₁ * CR₁ + C₂₂ * CR₂) * ((k : ℝ) ^ D * ((k : ℝ)⁻¹) ^ (M + D + 2)) * ‖u‖ := by ring
        _ = (C₂₁ * CR₁ + C₂₂ * CR₂) * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by rw [hpow_c]
        _ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
            gcongr; dsimp only [C]; linarith [mul_nonneg hC₁₁ hCR₁, mul_nonneg hC₁₂ hCR₂]
    have h2 : ‖(K n k u).2‖ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
      calc ‖(K n k u).2‖
          ≤ ‖y₁ (k + 1) * s₁ k / W k‖ * (‖u.1‖ * ‖R₁ k‖) +
              ‖y₁ (k + 1) * s₂ k / W k‖ * (‖u.2‖ * ‖R₂ k‖) := by
            simp only [K, norm_neg]
            exact (norm_add_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
        _ ≤ (C₁₁ * (k : ℝ) ^ D) * (‖u‖ * (CR₁ * ((k : ℝ)⁻¹) ^ (M + D + 2))) +
              (C₁₂ * (k : ℝ) ^ D) * (‖u‖ * (CR₂ * ((k : ℝ)⁻¹) ^ (M + D + 2))) := by gcongr
        _ = (C₁₁ * CR₁ + C₁₂ * CR₂) * ((k : ℝ) ^ D * ((k : ℝ)⁻¹) ^ (M + D + 2)) * ‖u‖ := by ring
        _ = (C₁₁ * CR₁ + C₁₂ * CR₂) * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by rw [hpow_c]
        _ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
            gcongr; dsimp only [C]; linarith [mul_nonneg hC₂₁ hCR₁, mul_nonneg hC₂₂ hCR₂]
    rw [Prod.norm_def]; exact max_le h1 h2
  obtain ⟨NW, hNW⟩ := eventually_atTop.mp hW
  obtain ⟨Ns₁, hNs₁⟩ := eventually_atTop.mp hs₁
  obtain ⟨Ns₂, hNs₂⟩ := eventually_atTop.mp hs₂
  obtain ⟨N, u, hNmin, _, hu_eq, hsum_u, hsuper_u⟩ :=
    exists_backward_kernel_fixedPoint (a₀ := a₀) (b₀ := b₀) (max NW (max Ns₁ Ns₂)) hK_add hK_bound
  simp only [max_le_iff] at hNmin
  let α : ℕ → ℂ := fun n ↦ (u n).1
  let β : ℕ → ℂ := fun n ↦ (u n).2
  have hdiff_u : ∀ n, N ≤ n → u (n + 1) - u n = K n n (u n) := fun n hn ↦ by
    have hsplit : ∑' m : ℕ, K n (n + m) (u (n + m)) =
        K n n (u n) + ∑' m : ℕ, K (n + 1) (n + 1 + m) (u (n + 1 + m)) := by
      simpa only [add_zero, Nat.add_assoc, add_comm 1, K] using
        (hsum_u n hn).of_norm.tsum_eq_zero_add
    conv_lhs => rw [hu_eq (n + 1) (Nat.le_succ_of_le hn), hu_eq n hn, hsplit]
    abel
  refine ⟨N, α, β, isOrderTwoSolFrom_of_casoratian_variation
    (fun n hn ↦ hNW n (le_trans hNmin.1 hn)) (fun n hn ↦ ?_) (fun n hn ↦ ?_),
    fun M ↦ ?_, fun M ↦ ?_⟩
  · have hfst := congrArg Prod.fst (hdiff_u n hn)
    dsimp only [α, β, Prod.fst_sub, K, R₁, R₂, W] at hfst ⊢
    rw [hfst]; field_simp [hNs₁ n (le_trans hNmin.2.1 hn), hNs₂ n (le_trans hNmin.2.2 hn),
      hNW n (le_trans hNmin.1 hn)]
  · have hsnd := congrArg Prod.snd (hdiff_u n hn)
    dsimp only [α, β, Prod.snd_sub, K, R₁, R₂, W] at hsnd ⊢
    rw [hsnd]; field_simp [hNs₁ n (le_trans hNmin.2.1 hn), hNs₂ n (le_trans hNmin.2.2 hn),
      hNW n (le_trans hNmin.1 hn)]
  · exact (isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
      rw [one_mul]; exact norm_fst_le (u n - (a₀, b₀))⟩).trans (hsuper_u M)
  · exact (isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
      rw [one_mul]; exact norm_snd_le (u n - (a₀, b₀))⟩).trans (hsuper_u M)

/-- **Subdominant variation-of-parameters contraction**: when `s₂ n / s₁ n` is nondecreasing up to
polynomial loss (`‖(s₂ n / s₁ n) * (s₁ k / s₂ k)‖ ≤ C₀ * k ^ D` for `k ≥ n`), `y₂ s₁ / W` and
`y₁ s₂ / W` grow polynomially, and residuals decay super-polynomially, there exists a tail
solution `α n * y₁ n + β n * y₂ n` with `α - 1` and `β * (s₂ / s₁)` decaying super-polynomially.
-/
theorem exists_variation_subdominant {p q y₁ y₂ s₁ s₂ : ℕ → ℂ} {D : ℕ}
    (hW : ∀ᶠ k in atTop, casoratian y₁ y₂ (k + 1) ≠ 0)
    (hs₁ : ∀ᶠ k in atTop, s₁ k ≠ 0) (hs₂ : ∀ᶠ k in atTop, s₂ k ≠ 0)
    (hy₁s₂ : (fun k : ℕ ↦ y₁ (k + 1) * s₂ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ D))
    (hy₂s₁ : (fun k : ℕ ↦ y₂ (k + 1) * s₁ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ D))
    (hratio : ∃ C₀ : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ k, n ≤ k →
      ‖(s₂ n / s₁ n) * (s₁ k / s₂ k)‖ ≤ C₀ * (k : ℝ) ^ D)
    (hR₁ : ∀ M : ℕ, (fun k : ℕ ↦ (y₁ (k + 2) - p k * y₁ (k + 1) - q k * y₁ k) / s₁ k) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M))
    (hR₂ : ∀ M : ℕ, (fun k : ℕ ↦ (y₂ (k + 2) - p k * y₂ (k + 1) - q k * y₂ k) / s₂ k) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M)) :
    ∃ (N : ℕ) (α β : ℕ → ℂ),
      IsOrderTwoSolFrom p q N (fun n ↦ α n * y₁ n + β n * y₂ n) ∧
      (∀ M : ℕ, (fun n ↦ α n - 1) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) ∧
      (∀ M : ℕ, (fun n ↦ β n * (s₂ n / s₁ n)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) := by
  let W : ℕ → ℂ := fun k ↦ casoratian y₁ y₂ (k + 1)
  let R₁ : ℕ → ℂ := fun k ↦ (y₁ (k + 2) - p k * y₁ (k + 1) - q k * y₁ k) / s₁ k
  let R₂ : ℕ → ℂ := fun k ↦ (y₂ (k + 2) - p k * y₂ (k + 1) - q k * y₂ k) / s₂ k
  let K : ℕ → ℕ → (ℂ × ℂ) → (ℂ × ℂ) := fun n k u ↦
    ((y₂ (k + 1) * s₁ k / W k) * (u.1 * R₁ k + u.2 * R₂ k),
     -((s₂ n / s₁ n) * (y₁ (k + 1) * s₁ k / W k)) * (u.1 * R₁ k + u.2 * R₂ k))
  have hK_add : ∀ n k u v, K n k (u - v) = K n k u - K n k v := fun n k u v ↦ by
    ext <;> simp only [K, Prod.fst_sub, Prod.snd_sub] <;> ring
  obtain ⟨Cr, Nr, hrat⟩ := hratio
  obtain ⟨Ns₁, hNs₁⟩ := eventually_atTop.mp hs₁
  obtain ⟨Ns₂, hNs₂⟩ := eventually_atTop.mp hs₂
  obtain ⟨NW, hNW⟩ := eventually_atTop.mp hW
  have hK_bound : ∀ M : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧
      ∀ n, N₀ ≤ n → ∀ k, n ≤ k → ∀ u : ℂ × ℂ, ‖K n k u‖ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
    intro M
    obtain ⟨C₁, N₁, hC₁, hb₁⟩ := exists_norm_bound_pow hy₂s₁
    obtain ⟨C₂, N₂, hC₂, hb₂⟩ := exists_norm_bound_pow hy₁s₂
    obtain ⟨CR₁, NR₁, hCR₁, hbR₁⟩ := exists_norm_bound_inv_pow (hR₁ (M + 2 * D + 2))
    obtain ⟨CR₂, NR₂, hCR₂, hbR₂⟩ := exists_norm_bound_inv_pow (hR₂ (M + 2 * D + 2))
    let Cr' := max Cr 0
    let C : ℝ := (C₁ + Cr' * C₂) * (CR₁ + CR₂)
    refine ⟨C, max (max (max N₁ N₂) (max Nr Ns₂)) (max (max NR₁ NR₂) 1), by positivity,
      fun n hn k hnk u ↦ ?_⟩
    have hkb : max (max (max N₁ N₂) (max Nr Ns₂)) (max (max NR₁ NR₂) 1) ≤ k := le_trans hn hnk
    simp only [max_le_iff] at hn hkb
    have hpos : (0 : ℝ) < (k : ℝ) := nat_cast_pos_of_one_le hkb.2.2
    have hkD_le : (k : ℝ) ^ D ≤ (k : ℝ) ^ (2 * D) :=
      pow_le_pow_right₀ (by exact_mod_cast hkb.2.2) (by omega)
    have hN₁ := hb₁ k hkb.1.1.1; have hN₂ := hb₂ k hkb.1.1.2
    have hNR₁ := hbR₁ k hkb.2.1.1; have hNR₂ := hbR₂ k hkb.2.1.2
    have hsk2 : s₂ k ≠ 0 := hNs₂ k hkb.1.2.2
    have hpow_c : (k : ℝ) ^ (2 * D) * ((k : ℝ)⁻¹) ^ (M + 2 * D + 2) = ((k : ℝ)⁻¹) ^ (M + 2) := by
      rw [show M + 2 * D + 2 = 2 * D + (M + 2) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
    have hu1 := norm_fst_le u; have hu2 := norm_snd_le u
    have huR : ‖u.1 * R₁ k + u.2 * R₂ k‖ ≤ (CR₁ + CR₂) * ((k : ℝ)⁻¹) ^ (M + 2 * D + 2) * ‖u‖ := by
      calc ‖u.1 * R₁ k + u.2 * R₂ k‖
          ≤ ‖u.1‖ * ‖R₁ k‖ + ‖u.2‖ * ‖R₂ k‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
        _ ≤ ‖u‖ * (CR₁ * ((k : ℝ)⁻¹) ^ (M + 2 * D + 2)) +
              ‖u‖ * (CR₂ * ((k : ℝ)⁻¹) ^ (M + 2 * D + 2)) := by gcongr
        _ = (CR₁ + CR₂) * ((k : ℝ)⁻¹) ^ (M + 2 * D + 2) * ‖u‖ := by ring
    have h1 : ‖(K n k u).1‖ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
      calc ‖(K n k u).1‖
          = ‖y₂ (k + 1) * s₁ k / W k‖ * ‖u.1 * R₁ k + u.2 * R₂ k‖ := by simp only [K, norm_mul]
        _ ≤ (C₁ * (k : ℝ) ^ (2 * D)) * ((CR₁ + CR₂) * ((k : ℝ)⁻¹) ^ (M + 2 * D + 2) * ‖u‖) :=
            mul_le_mul (hN₁.trans (mul_le_mul_of_nonneg_left hkD_le hC₁)) huR
              (norm_nonneg _) (by positivity)
        _ = C₁ * (CR₁ + CR₂) * ((k : ℝ) ^ (2 * D) * ((k : ℝ)⁻¹) ^ (M + 2 * D + 2)) * ‖u‖ := by ring
        _ = C₁ * (CR₁ + CR₂) * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by rw [hpow_c]
        _ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
            gcongr; exact mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (mul_nonneg (le_max_right Cr 0) hC₂)) (add_nonneg hCR₁ hCR₂)
    have hrat_le : ‖(s₂ n / s₁ n) * (s₁ k / s₂ k)‖ ≤ Cr' * (k : ℝ) ^ D :=
      (hrat n hn.1.2.1 k hnk).trans (mul_le_mul_of_nonneg_right (le_max_left Cr 0) (by positivity))
    have hrew : (s₂ n / s₁ n) * (y₁ (k + 1) * s₁ k / W k) =
        ((s₂ n / s₁ n) * (s₁ k / s₂ k)) * (y₁ (k + 1) * s₂ k / W k) := by field_simp [hsk2]
    have h2 : ‖(K n k u).2‖ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
      calc ‖(K n k u).2‖
          = ‖(s₂ n / s₁ n) * (s₁ k / s₂ k)‖ * ‖y₁ (k + 1) * s₂ k / W k‖ *
              ‖u.1 * R₁ k + u.2 * R₂ k‖ := by simp only [K, norm_neg, norm_mul, hrew]
        _ ≤ (Cr' * (k : ℝ) ^ D) * (C₂ * (k : ℝ) ^ D) *
              ((CR₁ + CR₂) * ((k : ℝ)⁻¹) ^ (M + 2 * D + 2) * ‖u‖) := by gcongr
        _ = Cr' * C₂ * (CR₁ + CR₂) * ((k : ℝ) ^ (2 * D) * ((k : ℝ)⁻¹) ^ (M + 2 * D + 2)) *
              ‖u‖ := by ring_nf
        _ = Cr' * C₂ * (CR₁ + CR₂) * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by rw [hpow_c]
        _ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
            gcongr; exact mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left hC₁) (add_nonneg hCR₁ hCR₂)
    rw [Prod.norm_def]; exact max_le h1 h2
  obtain ⟨N, u, hNmin, _, hu_eq, hsum_u, hsuper_u⟩ :=
    exists_backward_kernel_fixedPoint (a₀ := (1 : ℂ)) (b₀ := (0 : ℂ))
      (max NW (max Ns₁ Ns₂)) hK_add hK_bound
  simp only [max_le_iff] at hNmin
  let α : ℕ → ℂ := fun n ↦ (u n).1
  let β : ℕ → ℂ := fun n ↦ if N ≤ n then (u n).2 * (s₁ n / s₂ n) else 0
  have htsum_fst : ∀ k, N ≤ k →
      (∑' m : ℕ, K k (k + m) (u (k + m))).1 = ∑' m : ℕ, (K k (k + m) (u (k + m))).1 :=
    fun k hk ↦ (ContinuousLinearMap.fst ℝ ℂ ℂ).map_tsum ((hsum_u k hk).of_norm)
  have htsum_snd : ∀ k, N ≤ k →
      (∑' m : ℕ, K k (k + m) (u (k + m))).2 = ∑' m : ℕ, (K k (k + m) (u (k + m))).2 :=
    fun k hk ↦ (ContinuousLinearMap.snd ℝ ℂ ℂ).map_tsum ((hsum_u k hk).of_norm)
  refine ⟨N, α, β, isOrderTwoSolFrom_of_casoratian_variation
    (fun n hn ↦ hNW n (le_trans hNmin.1 hn)) (fun n hn ↦ ?_) (fun n hn ↦ ?_),
    fun M ↦ ?_, fun M ↦ ?_⟩
  · have hs1 : Summable (fun m : ℕ ↦ (K n (n + m) (u (n + m))).1) :=
      ((hsum_u n hn).of_norm).map (ContinuousLinearMap.fst ℝ ℂ ℂ)
        (ContinuousLinearMap.fst ℝ ℂ ℂ).continuous
    have hsplit : ∑' m : ℕ, (K n (n + m) (u (n + m))).1 =
        (K n n (u n)).1 + ∑' m : ℕ, (K (n + 1) (n + 1 + m) (u (n + 1 + m))).1 := by
      simpa only [add_zero, Nat.add_assoc, add_comm 1, K] using hs1.tsum_eq_zero_add
    have hfn := congrArg Prod.fst (hu_eq n hn)
    have hfn1 := congrArg Prod.fst (hu_eq (n + 1) (Nat.le_succ_of_le hn))
    rw [Prod.fst_sub, htsum_fst n hn] at hfn
    rw [Prod.fst_sub, htsum_fst (n + 1) (Nat.le_succ_of_le hn)] at hfn1
    have hdiff : α (n + 1) - α n = (K n n (u n)).1 := by
      dsimp only [α]; rw [hfn1, hfn, hsplit]; ring
    have hβn : β n = (u n).2 * (s₁ n / s₂ n) := by simp only [β, hn, ↓reduceIte]
    dsimp only [α, K, R₁, R₂, W] at hdiff ⊢
    rw [hdiff, hβn]; field_simp [hNs₁ n (le_trans hNmin.2.1 hn), hNs₂ n (le_trans hNmin.2.2 hn),
      hNW n (le_trans hNmin.1 hn)]
  · let g : ℕ → ℂ := fun k ↦ (y₁ (k + 1) * s₁ k / W k) * ((u k).1 * R₁ k + (u k).2 * R₂ k)
    have hgs : ∀ k, N ≤ k → Summable (fun m : ℕ ↦ g (k + m)) := fun k hk ↦ by
      have hs2k : Summable (fun m : ℕ ↦ (K k (k + m) (u (k + m))).2) :=
        ((hsum_u k hk).of_norm).map (ContinuousLinearMap.snd ℝ ℂ ℂ)
          (ContinuousLinearMap.snd ℝ ℂ ℂ).continuous
      refine (hs2k.neg.mul_left (s₁ k / s₂ k)).congr fun m ↦ ?_
      dsimp only [K, g]; field_simp [hNs₁ k (le_trans hNmin.2.1 hk), hNs₂ k (le_trans hNmin.2.2 hk)]
    have hβ_eq : ∀ k, N ≤ k → β k = ∑' m : ℕ, g (k + m) := fun k hk ↦ by
      have hsn := congrArg Prod.snd (hu_eq k hk)
      rw [Prod.snd_sub, zero_sub, htsum_snd k hk] at hsn
      have hK_eq : (fun m : ℕ ↦ (K k (k + m) (u (k + m))).2) =
          fun m ↦ (-(s₂ k / s₁ k)) * g (k + m) := funext fun m ↦ by dsimp only [K, g]; ring
      rw [hK_eq, tsum_mul_left] at hsn
      simp only [β, hk, ↓reduceIte, hsn]
      field_simp [hNs₁ k (le_trans hNmin.2.1 hk), hNs₂ k (le_trans hNmin.2.2 hk)]
    have hsplit : ∑' m : ℕ, g (n + m) = g n + ∑' m : ℕ, g (n + 1 + m) := by
      simpa only [add_zero, Nat.add_assoc, add_comm 1] using (hgs n hn).tsum_eq_zero_add
    have hdiff : β (n + 1) - β n = -g n := by
      rw [hβ_eq (n + 1) (Nat.le_succ_of_le hn), hβ_eq n hn, hsplit]; ring
    have hβn : β n = (u n).2 * (s₁ n / s₂ n) := by simp only [β, hn, ↓reduceIte]
    rw [hdiff, hβn]; dsimp only [α, g, R₁, R₂, W]
    field_simp [hNs₁ n (le_trans hNmin.2.1 hn), hNs₂ n (le_trans hNmin.2.2 hn),
      hNW n (le_trans hNmin.1 hn)]
  · exact (isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
      rw [one_mul]; exact norm_fst_le (u n - (1, 0))⟩).trans (hsuper_u M)
  · refine (isBigO_iff.mpr ⟨1, (eventually_ge_atTop N).mono fun n hn ↦ ?_⟩).trans (hsuper_u M)
    have hβn : β n = (u n).2 * (s₁ n / s₂ n) := by simp only [β, hn, ↓reduceIte]
    rw [one_mul, hβn, show (u n).2 * (s₁ n / s₂ n) * (s₂ n / s₁ n) = (u n - (1, 0)).2 by
      simp only [Prod.snd_sub, sub_zero]
      field_simp [hNs₁ n (le_trans hNmin.2.1 hn), hNs₂ n (le_trans hNmin.2.2 hn)]]
    exact norm_snd_le (u n - (1, 0))

private lemma sum_Ico_bound_inv_pow {f : ℕ → ℂ} {a b n M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hn1 : 1 ≤ n) (hbn : b ≤ n) (hf : ∀ k ∈ Finset.Ico a b, ‖f k‖ ≤ K * ((n : ℝ)⁻¹) ^ (M + 2)) :
    ∑ k ∈ Finset.Ico a b, ‖f k‖ ≤ K * ((n : ℝ)⁻¹) ^ (M + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_cast_pos_of_one_le hn1
  have hcard : ((Finset.Ico a b).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico a b).card ≤ n)
  calc ∑ k ∈ Finset.Ico a b, ‖f k‖
      ≤ ((Finset.Ico a b).card : ℝ) * (K * ((n : ℝ)⁻¹) ^ (M + 2)) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hf
    _ ≤ (n : ℝ) * (K * ((n : ℝ)⁻¹) ^ (M + 2)) := by gcongr
    _ = K * ((n : ℝ)⁻¹) ^ (M + 1) := by
        rw [show ((n : ℝ)⁻¹) ^ (M + 2) = (n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ (M + 1) by rw [← pow_succ']]
        field_simp [hn_pos.ne']

/-- **Dominant variation-of-parameters contraction**: when `(s₁ n / s₂ n) * (s₂ k / s₁ k)` decays
super-polynomially in `n` on `1 ≤ k < n / 2` and grows at most polynomially `O(n ^ D)` on
`n / 2 ≤ k < n`, `y₁ s₂ / W` and `y₂ s₁ / W` grow polynomially, and residuals decay
super-polynomially, there exists a tail solution `α n * y₁ n + β n * y₂ n` with `α * (s₁ / s₂)`
and `β - 1` decaying super-polynomially to all orders. -/
theorem exists_variation_dominant {p q y₁ y₂ s₁ s₂ : ℕ → ℂ} {D : ℕ}
    (hW : ∀ᶠ k in atTop, casoratian y₁ y₂ (k + 1) ≠ 0)
    (hs₁ : ∀ᶠ k in atTop, s₁ k ≠ 0) (hs₂ : ∀ᶠ k in atTop, s₂ k ≠ 0)
    (hy₁s₂ : (fun k : ℕ ↦ y₁ (k + 1) * s₂ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ D))
    (hy₂s₁ : (fun k : ℕ ↦ y₂ (k + 1) * s₁ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ D))
    (hlow : ∀ M : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ k, 1 ≤ k → k < n / 2 →
      ‖(s₁ n / s₂ n) * (s₂ k / s₁ k)‖ ≤ C * ((n : ℝ)⁻¹) ^ M)
    (hhigh : ∃ C₀ : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ k, n / 2 ≤ k → k < n →
      ‖(s₁ n / s₂ n) * (s₂ k / s₁ k)‖ ≤ C₀ * (n : ℝ) ^ D)
    (hR₁ : ∀ M : ℕ, (fun k : ℕ ↦ (y₁ (k + 2) - p k * y₁ (k + 1) - q k * y₁ k) / s₁ k) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M))
    (hR₂ : ∀ M : ℕ, (fun k : ℕ ↦ (y₂ (k + 2) - p k * y₂ (k + 1) - q k * y₂ k) / s₂ k) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M)) :
    ∃ (N : ℕ) (α β : ℕ → ℂ),
      IsOrderTwoSolFrom p q N (fun n ↦ α n * y₁ n + β n * y₂ n) ∧
      (∀ M : ℕ, (fun n ↦ α n * (s₁ n / s₂ n)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) ∧
      (∀ M : ℕ, (fun n ↦ β n - 1) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) := by
  let W : ℕ → ℂ := fun k ↦ casoratian y₁ y₂ (k + 1)
  let R₁ : ℕ → ℂ := fun k ↦ (y₁ (k + 2) - p k * y₁ (k + 1) - q k * y₁ k) / s₁ k
  let R₂ : ℕ → ℂ := fun k ↦ (y₂ (k + 2) - p k * y₂ (k + 1) - q k * y₂ k) / s₂ k
  let K₁ : ℕ → ℕ → (ℂ × ℂ) → (ℂ × ℂ) := fun n k u ↦
    (((s₁ n / s₂ n) * (y₂ (k + 1) * s₂ k / W k)) * (u.1 * R₁ k + u.2 * R₂ k), 0)
  let K₂ : ℕ → (ℂ × ℂ) → (ℂ × ℂ) := fun k u ↦
    (0, -(y₁ (k + 1) * s₂ k / W k) * (u.1 * R₁ k + u.2 * R₂ k))
  obtain ⟨NW, hNW⟩ := eventually_atTop.mp hW
  obtain ⟨Ns₁, hNs₁⟩ := eventually_atTop.mp hs₁
  obtain ⟨Ns₂, hNs₂⟩ := eventually_atTop.mp hs₂
  obtain ⟨C₂₁, N₂₁, hC₂₁, hb₂₁⟩ := exists_norm_bound_pow hy₂s₁
  obtain ⟨C₁₂, N₁₂, hC₁₂, hb₁₂⟩ := exists_norm_bound_pow hy₁s₂
  obtain ⟨Chigh, Nhigh, hhigh'⟩ := hhigh
  obtain ⟨CR₁0, NR₁0, hCR₁0, hbR₁0⟩ := exists_norm_bound_inv_pow (hR₁ 0)
  obtain ⟨CR₂0, NR₂0, hCR₂0, hbR₂0⟩ := exists_norm_bound_inv_pow (hR₂ 0)
  let Ncontr : ℕ := max (max (max NW Ns₁) (max Ns₂ N₂₁))
    (max (max N₁₂ Nhigh) (max NR₁0 (max NR₂0 2)))
  have hK₂_bound : ∀ M : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧
      ∀ k, N₀ ≤ k → ∀ u : ℂ × ℂ, ‖K₂ k u‖ ≤ C * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
    intro M
    obtain ⟨CR₁, NR₁, hCR₁, hbR₁⟩ := exists_norm_bound_inv_pow (hR₁ (M + D + 2))
    obtain ⟨CR₂, NR₂, hCR₂, hbR₂⟩ := exists_norm_bound_inv_pow (hR₂ (M + D + 2))
    refine ⟨C₁₂ * (CR₁ + CR₂), max N₁₂ (max (max NR₁ NR₂) 1), by positivity, fun k hk u ↦ ?_⟩
    simp only [max_le_iff] at hk
    have hpos : (0 : ℝ) < (k : ℝ) := nat_cast_pos_of_one_le hk.2.2
    have hpow_c : (k : ℝ) ^ D * ((k : ℝ)⁻¹) ^ (M + D + 2) = ((k : ℝ)⁻¹) ^ (M + 2) := by
      rw [show M + D + 2 = D + (M + 2) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
    have hN₁₂' := hb₁₂ k hk.1; have hNR₁' := hbR₁ k hk.2.1.1; have hNR₂' := hbR₂ k hk.2.1.2
    have hu1 := norm_fst_le u; have hu2 := norm_snd_le u
    have hc2 : ‖(K₂ k u).2‖ ≤ C₁₂ * (CR₁ + CR₂) * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by
      calc ‖(K₂ k u).2‖
          = ‖y₁ (k + 1) * s₂ k / W k‖ * ‖u.1 * R₁ k + u.2 * R₂ k‖ := by
            simp only [K₂, norm_neg, norm_mul]
        _ ≤ ‖y₁ (k + 1) * s₂ k / W k‖ * (‖u.1‖ * ‖R₁ k‖ + ‖u.2‖ * ‖R₂ k‖) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
              (add_le_add (norm_mul _ _).le (norm_mul _ _).le)) (norm_nonneg _)
        _ ≤ (C₁₂ * (k : ℝ) ^ D) * (‖u‖ * (CR₁ * ((k : ℝ)⁻¹) ^ (M + D + 2)) +
              ‖u‖ * (CR₂ * ((k : ℝ)⁻¹) ^ (M + D + 2))) := by gcongr
        _ = C₁₂ * (CR₁ + CR₂) * ((k : ℝ) ^ D * ((k : ℝ)⁻¹) ^ (M + D + 2)) * ‖u‖ := by ring
        _ = C₁₂ * (CR₁ + CR₂) * ((k : ℝ)⁻¹) ^ (M + 2) * ‖u‖ := by rw [hpow_c]
    rw [Prod.norm_def]; exact max_le (by simp only [K₂, norm_zero]; positivity) hc2
  have hIco_bound : ∀ M : ℕ, ∃ C₁ : ℝ, ∃ N₁ : ℕ, 0 ≤ C₁ ∧
      ∀ N, Ncontr ≤ N → ∀ n, max N N₁ ≤ n → ∀ (w : ℕ → ℂ × ℂ) {B : ℝ}, 0 ≤ B →
        (∀ k, N ≤ k → k < n → ‖w k‖ ≤ B) →
        ∑ k ∈ Finset.Ico N n, ‖(K₁ n k (w k)).1‖ ≤ B * C₁ * ((n : ℝ)⁻¹) ^ (M + 1) := by
    intro M
    obtain ⟨Clow, Nlow, hlow'⟩ := hlow (M + D + 2)
    obtain ⟨CR₁M, NR₁M, hCR₁M, hbR₁M⟩ := exists_norm_bound_inv_pow (hR₁ (M + 2 * D + 2))
    obtain ⟨CR₂M, NR₂M, hCR₂M, hbR₂M⟩ := exists_norm_bound_inv_pow (hR₂ (M + 2 * D + 2))
    let C₁ : ℝ := max Clow 0 * C₂₁ * (CR₁0 + CR₂0) +
      max Chigh 0 * C₂₁ * (CR₁M + CR₂M) * (3 : ℝ) ^ (M + 2 * D + 2)
    refine ⟨C₁, max Nlow (max (2 * NR₁M + 2) (2 * NR₂M + 2)), by positivity,
      fun N hNNcontr n hn w B hB hw ↦ ?_⟩
    simp only [Ncontr, max_le_iff] at hNNcontr hn
    by_cases hn_eq : n ≤ N
    · rw [Finset.Ico_eq_empty_of_le hn_eq, Finset.sum_empty]; positivity
    have hn_ge2 : 2 ≤ n := le_trans hNNcontr.2.2.2.2 hn.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := nat_cast_pos_of_one_le (by omega)
    let m₀ : ℕ := max N (n / 2)
    rw [← Finset.sum_Ico_consecutive _ (le_max_left N (n / 2))
      (max_le hn.1 (Nat.div_le_self n 2))]
    have hlow_sum : ∑ k ∈ Finset.Ico N m₀, ‖(K₁ n k (w k)).1‖ ≤
        B * (max Clow 0 * C₂₁ * (CR₁0 + CR₂0)) * ((n : ℝ)⁻¹) ^ (M + 1) := by
      by_cases hNm : m₀ ≤ N
      · rw [Finset.Ico_eq_empty_of_le hNm, Finset.sum_empty]; positivity
      refine sum_Ico_bound_inv_pow (by positivity) (by omega)
        (max_le hn.1 (Nat.div_le_self n 2)) fun k hk ↦ ?_
      have hk_mem := Finset.mem_Ico.mp hk
      have hkm : k < n / 2 := by dsimp only [m₀] at hNm hk_mem; omega
      have hlow_k := (hlow' n hn.2.1 k (le_trans (le_trans (by omega : 1 ≤ 2)
        hNNcontr.2.2.2.2) hk_mem.1) hkm).trans
        (mul_le_mul_of_nonneg_right (le_max_left Clow 0) (by positivity))
      have hy2_k := (hb₂₁ k (le_trans hNNcontr.1.2.2 hk_mem.1)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k)
          (show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : k ≤ n)) D) hC₂₁)
      have hR1_k := hbR₁0 k (le_trans hNNcontr.2.2.1 hk_mem.1)
      have hR2_k := hbR₂0 k (le_trans hNNcontr.2.2.2.1 hk_mem.1)
      simp only [pow_zero, mul_one] at hR1_k hR2_k
      have hwk := hw k hk_mem.1 (by omega)
      have hrew : (s₁ n / s₂ n) * (y₂ (k + 1) * s₂ k / W k) =
          ((s₁ n / s₂ n) * (s₂ k / s₁ k)) * (y₂ (k + 1) * s₁ k / W k) := by
        field_simp [hNs₁ k (le_trans hNNcontr.1.1.2 hk_mem.1)]
      have hpow_c : ((n : ℝ)⁻¹) ^ (M + D + 2) * (n : ℝ) ^ D = ((n : ℝ)⁻¹) ^ (M + 2) := by
        rw [show M + D + 2 = (M + 2) + D by omega, pow_add, mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hn_pos.ne', one_pow, mul_one]
      calc ‖(K₁ n k (w k)).1‖
          = ‖(s₁ n / s₂ n) * (s₂ k / s₁ k)‖ * ‖y₂ (k + 1) * s₁ k / W k‖ *
              ‖(w k).1 * R₁ k + (w k).2 * R₂ k‖ := by simp only [K₁, norm_mul, hrew]
        _ ≤ (max Clow 0 * ((n : ℝ)⁻¹) ^ (M + D + 2)) * (C₂₁ * (n : ℝ) ^ D) *
              (‖(w k).1‖ * ‖R₁ k‖ + ‖(w k).2‖ * ‖R₂ k‖) := by
            gcongr; exact (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
        _ ≤ (max Clow 0 * ((n : ℝ)⁻¹) ^ (M + D + 2)) * (C₂₁ * (n : ℝ) ^ D) *
              (B * CR₁0 + B * CR₂0) := by
            gcongr
            · exact (norm_fst_le (w k)).trans hwk
            · exact (norm_snd_le (w k)).trans hwk
        _ = B * (max Clow 0 * C₂₁ * (CR₁0 + CR₂0)) *
              (((n : ℝ)⁻¹) ^ (M + D + 2) * (n : ℝ) ^ D) := by ring
        _ = B * (max Clow 0 * C₂₁ * (CR₁0 + CR₂0)) * ((n : ℝ)⁻¹) ^ (M + 2) := by rw [hpow_c]
    have hhigh_sum : ∑ k ∈ Finset.Ico m₀ n, ‖(K₁ n k (w k)).1‖ ≤
        B * (max Chigh 0 * C₂₁ * (CR₁M + CR₂M) * (3 : ℝ) ^ (M + 2 * D + 2)) *
          ((n : ℝ)⁻¹) ^ (M + 1) := by
      refine sum_Ico_bound_inv_pow (by positivity) (by omega) le_rfl fun k hk ↦ ?_
      have hk_mem := Finset.mem_Ico.mp hk
      have hkN : N ≤ k := le_trans (le_max_left _ _) hk_mem.1
      have hk_div : n / 2 ≤ k := le_trans (le_max_right _ _) hk_mem.1
      have hinv_k : (k : ℝ)⁻¹ ≤ 3 * (n : ℝ)⁻¹ := by
        calc (k : ℝ)⁻¹ = 3 * (3 * (k : ℝ))⁻¹ := by field_simp
          _ ≤ 3 * (n : ℝ)⁻¹ := by gcongr; exact_mod_cast (by omega : n ≤ 3 * k)
      have hhigh_k := (hhigh' n (le_trans hNNcontr.2.1.2 hn.1) k hk_div hk_mem.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left Chigh 0) (by positivity))
      have hy2_k := (hb₂₁ k (le_trans hNNcontr.1.2.2 hkN)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg k) (show (k : ℝ) ≤ (n : ℝ) by
          exact_mod_cast hk_mem.2.le) D) hC₂₁)
      have hR1_k := (hbR₁M k (by omega)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hinv_k _) hCR₁M)
      have hR2_k := (hbR₂M k (by omega)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hinv_k _) hCR₂M)
      rw [mul_pow] at hR1_k hR2_k
      have hwk := hw k hkN hk_mem.2
      have hrew : (s₁ n / s₂ n) * (y₂ (k + 1) * s₂ k / W k) =
          ((s₁ n / s₂ n) * (s₂ k / s₁ k)) * (y₂ (k + 1) * s₁ k / W k) := by
        field_simp [hNs₁ k (le_trans hNNcontr.1.1.2 hkN)]
      have hpow_c : (n : ℝ) ^ (2 * D) * ((n : ℝ)⁻¹) ^ (M + 2 * D + 2) =
          ((n : ℝ)⁻¹) ^ (M + 2) := by
        rw [show M + 2 * D + 2 = 2 * D + (M + 2) by omega, pow_add, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hn_pos.ne', one_pow, one_mul]
      calc ‖(K₁ n k (w k)).1‖
          = ‖(s₁ n / s₂ n) * (s₂ k / s₁ k)‖ * ‖y₂ (k + 1) * s₁ k / W k‖ *
              ‖(w k).1 * R₁ k + (w k).2 * R₂ k‖ := by simp only [K₁, norm_mul, hrew]
        _ ≤ (max Chigh 0 * (n : ℝ) ^ D) * (C₂₁ * (n : ℝ) ^ D) *
              (‖(w k).1‖ * ‖R₁ k‖ + ‖(w k).2‖ * ‖R₂ k‖) := by
            gcongr
            · exact (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
        _ ≤ (max Chigh 0 * (n : ℝ) ^ D) * (C₂₁ * (n : ℝ) ^ D) *
              (B * (CR₁M * ((3 : ℝ) ^ (M + 2 * D + 2) * ((n : ℝ)⁻¹) ^ (M + 2 * D + 2))) +
               B * (CR₂M * ((3 : ℝ) ^ (M + 2 * D + 2) * ((n : ℝ)⁻¹) ^ (M + 2 * D + 2)))) := by
            gcongr
            · exact (norm_fst_le (w k)).trans hwk
            · exact (norm_snd_le (w k)).trans hwk
        _ = B * (max Chigh 0 * C₂₁ * (CR₁M + CR₂M) * (3 : ℝ) ^ (M + 2 * D + 2)) *
              ((n : ℝ) ^ (2 * D) * ((n : ℝ)⁻¹) ^ (M + 2 * D + 2)) := by ring
        _ = B * (max Chigh 0 * C₂₁ * (CR₁M + CR₂M) * (3 : ℝ) ^ (M + 2 * D + 2)) *
              ((n : ℝ)⁻¹) ^ (M + 2) := by rw [hpow_c]
    linarith [add_le_add hlow_sum hhigh_sum]
  obtain ⟨C₂_0, N₂_0, hC₂_0, hbK₂_0⟩ := hK₂_bound 0
  obtain ⟨C₁_0, N₁_0, hC₁_0, hbIco_0⟩ := hIco_bound 0
  obtain ⟨N₂, hNN₂, htail₂⟩ := exists_tsum_inv_sq_tail_le C₂_0
    (by positivity : 0 < 1 / (4 * 2 : ℝ)) (max Ncontr (max N₂_0 N₁_0))
  let N : ℕ := max N₂ (Nat.ceil (8 * C₁_0) + 2)
  have hNN₂' : Ncontr ≤ N₂ ∧ N₂_0 ≤ N₂ ∧ N₁_0 ≤ N₂ ∧ 1 ≤ N₂ := by
    simp only [max_le_iff] at hNN₂
    exact ⟨hNN₂.1.1, hNN₂.1.2.1, hNN₂.1.2.2, hNN₂.2⟩
  have hN_le : Ncontr ≤ N ∧ N₂_0 ≤ N ∧ N₁_0 ≤ N ∧ 1 ≤ N :=
    have h1 : N₂ ≤ N := le_max_left _ _
    ⟨le_trans hNN₂'.1 h1, le_trans hNN₂'.2.1 h1, le_trans hNN₂'.2.2.1 h1, le_trans hNN₂'.2.2.2 h1⟩
  have htail₂' : ∑' m : ℕ, C₂_0 * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2) ≤ 1 / 8 :=
    (tsum_inv_sq_mono hC₂_0 hNN₂'.2.2.2 (le_max_left _ _)).trans (by linarith)
  have hIco_small : ∀ n, N ≤ n → C₁_0 * ((n : ℝ)⁻¹) ^ 1 ≤ 1 / 8 := fun n hn ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) := nat_cast_pos_of_one_le (le_trans hN_le.2.2.2 hn)
    have hceil : 8 * C₁_0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (Nat.le_add_right _ 2 |>.trans (le_max_right N₂ _)) hn)
    rw [pow_one, mul_inv_le_iff₀ hpos]; linarith
  let Mbox : ℕ → ℝ := fun n ↦ if N ≤ n then 1 / 2 else 0
  let u₀ : ℕ → ℂ × ℂ := fun _ ↦ (0, 1)
  let T : (ℕ → ℂ × ℂ) → (ℕ → ℂ × ℂ) := fun u n ↦
    if N ≤ n then (∑ k ∈ Finset.Ico N n, (K₁ n k (u k)).1,
      1 - ∑' m : ℕ, (K₂ (n + m) (u (n + m))).2) else (0, 1)
  have hMbox : ∀ n, 0 ≤ Mbox n := fun n ↦ by by_cases hn : N ≤ n <;> simp [Mbox, hn]
  have hu_bound : ∀ u : ℕ → ℂ × ℂ, (∀ n, ‖u n - u₀ n‖ ≤ Mbox n) →
      ∀ m, N ≤ m → ‖u m‖ ≤ 2 := fun u hu m hm ↦ by
    have h1 := hu m; simp only [Mbox, u₀, hm, ↓reduceIte] at h1
    have h01 : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp
    calc ‖u m‖ = ‖(u m - (0, 1)) + (0, 1)‖ := by abel_nf
      _ ≤ ‖u m - (0, 1)‖ + ‖((0 : ℂ), (1 : ℂ))‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hsum_K₂ : ∀ u : ℕ → ℂ × ℂ, (∀ n, ‖u n - u₀ n‖ ≤ Mbox n) →
      ∀ n, N ≤ n → Summable (fun m : ℕ ↦ ‖(K₂ (n + m) (u (n + m))).2‖) := fun u hu n hn ↦ by
    have hs : Summable (fun m : ℕ ↦ (C₂_0 * 2) * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
      simpa only [Nat.add_comm n] using
        (summable_nat_add_iff n).mpr (summable_inv_nat_sq (C₂_0 * 2))
    refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hun := hu_bound u hu (n + m) (le_trans hn (Nat.le_add_right n m))
    have hk := (norm_snd_le _).trans (hbK₂_0 (n + m)
      (le_trans hN_le.2.1 (le_trans hn (Nat.le_add_right n m))) (u (n + m)))
    simp only [zero_add] at hk
    exact hk.trans (by
      nlinarith [mul_le_mul_of_nonneg_left hun
        (by positivity : 0 ≤ C₂_0 * (((n + m : ℕ) : ℝ)⁻¹) ^ 2)])
  have hmap : ∀ u : ℕ → ℂ × ℂ, (∀ n, ‖u n - u₀ n‖ ≤ Mbox n) →
      ∀ n, ‖T u n - u₀ n‖ ≤ Mbox n := fun u hu n ↦ by
    by_cases hn : N ≤ n
    · simp only [T, u₀, Mbox, hn, ↓reduceIte, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
        sub_zero, sub_sub_cancel_left, norm_neg]
      have h1 : ‖∑ k ∈ Finset.Ico N n, (K₁ n k (u k)).1‖ ≤ 1 / 2 := by
        have hI := hbIco_0 N hN_le.1 n (max_le hn (le_trans hN_le.2.2.1 hn))
          u (by norm_num : (0 : ℝ) ≤ 2) (fun k hk _ ↦ hu_bound u hu k hk)
        calc ‖∑ k ∈ Finset.Ico N n, (K₁ n k (u k)).1‖
            ≤ ∑ k ∈ Finset.Ico N n, ‖(K₁ n k (u k)).1‖ := norm_sum_le _ _
          _ ≤ 2 * C₁_0 * ((n : ℝ)⁻¹) ^ (0 + 1) := hI
          _ = 2 * (C₁_0 * ((n : ℝ)⁻¹) ^ 1) := by ring
          _ ≤ 2 * (1 / 8) := by gcongr; exact hIco_small n hn
          _ ≤ 1 / 2 := by norm_num
      have hs := hsum_K₂ u hu n hn
      have hsC : Summable (fun m : ℕ ↦ C₂_0 * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
        simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr (summable_inv_nat_sq C₂_0)
      have h2 : ‖∑' m : ℕ, (K₂ (n + m) (u (n + m))).2‖ ≤ 1 / 2 := by
        calc ‖∑' m : ℕ, (K₂ (n + m) (u (n + m))).2‖
            ≤ ∑' m : ℕ, ‖(K₂ (n + m) (u (n + m))).2‖ := norm_tsum_le_tsum_norm hs
          _ ≤ 2 * ∑' m : ℕ, C₂_0 * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) := by
              rw [← tsum_mul_left]
              refine hs.tsum_le_tsum (fun m ↦ ?_) (hsC.mul_left 2)
              have hun := hu_bound u hu (n + m) (le_trans hn (Nat.le_add_right n m))
              have hk := (norm_snd_le _).trans (hbK₂_0 (n + m)
                (le_trans hN_le.2.1 (le_trans hn (Nat.le_add_right n m))) (u (n + m)))
              simp only [zero_add] at hk
              exact hk.trans (by
                nlinarith [mul_le_mul_of_nonneg_left hun
                  (by positivity : 0 ≤ C₂_0 * (((n + m : ℕ) : ℝ)⁻¹) ^ 2)])
          _ ≤ 2 * ∑' m : ℕ, C₂_0 * ((((N + m : ℕ) : ℝ)⁻¹) ^ 2) :=
              mul_le_mul_of_nonneg_left (tsum_inv_sq_mono hC₂_0 hN_le.2.2.2 hn) (by norm_num)
          _ ≤ 2 * (1 / 8) := mul_le_mul_of_nonneg_left htail₂' (by norm_num)
          _ ≤ 1 / 2 := by norm_num
      exact max_le h1 h2
    · simp [T, u₀, Mbox, hn]
  have hlip : ∀ u v : ℕ → ℂ × ℂ, (∀ n, ‖u n - u₀ n‖ ≤ Mbox n) →
      (∀ n, ‖v n - u₀ n‖ ≤ Mbox n) → ∀ c : ℝ, 0 ≤ c →
      (∀ n, ‖u n - v n‖ ≤ c * Mbox n) → ∀ n, ‖T u n - T v n‖ ≤ ((1 / 2 : ℝ) * c) * Mbox n := by
    intro u v hu hv c hc huv n
    by_cases hn : N ≤ n
    · simp only [T, Mbox, hn, ↓reduceIte, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      have h1 : ‖∑ k ∈ Finset.Ico N n, (K₁ n k (u k)).1 -
          ∑ k ∈ Finset.Ico N n, (K₁ n k (v k)).1‖ ≤ ((1 / 2 : ℝ) * c) * (1 / 2) := by
        rw [← Finset.sum_sub_distrib]
        have hcongr : ∀ k, (K₁ n k (u k)).1 - (K₁ n k (v k)).1 = (K₁ n k (u k - v k)).1 :=
          fun k ↦ by dsimp only [K₁, Prod.fst_sub, Prod.snd_sub]; ring
        simp_rw [hcongr]
        have hI := hbIco_0 N hN_le.1 n (max_le hn (le_trans hN_le.2.2.1 hn))
          (fun k ↦ u k - v k) (by positivity : 0 ≤ c * (1 / 2)) (fun k hk _ ↦ by
            simpa only [Mbox, hk, ↓reduceIte] using huv k)
        calc ‖∑ k ∈ Finset.Ico N n, (K₁ n k (u k - v k)).1‖
            ≤ ∑ k ∈ Finset.Ico N n, ‖(K₁ n k (u k - v k)).1‖ := norm_sum_le _ _
          _ ≤ c * (1 / 2) * C₁_0 * ((n : ℝ)⁻¹) ^ (0 + 1) := hI
          _ = (c / 2) * (C₁_0 * ((n : ℝ)⁻¹) ^ 1) := by ring
          _ ≤ (c / 2) * (1 / 8) := by gcongr; exact hIco_small n hn
          _ ≤ ((1 / 2 : ℝ) * c) * (1 / 2) := by linarith
      have hsu := (hsum_K₂ u hu n hn).of_norm
      have hsv := (hsum_K₂ v hv n hn).of_norm
      have hsC : Summable (fun m : ℕ ↦ C₂_0 * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by
        simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr (summable_inv_nat_sq C₂_0)
      have hnorm_diff : ∀ m : ℕ, ‖(K₂ (n + m) (v (n + m))).2 - (K₂ (n + m) (u (n + m))).2‖ ≤
          (c / 2) * (C₂_0 * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := fun m ↦ by
        have h1' := huv (n + m)
        simp only [Mbox, show N ≤ n + m by omega, ↓reduceIte] at h1'
        rw [show (K₂ (n + m) (v (n + m))).2 - (K₂ (n + m) (u (n + m))).2 =
          -(K₂ (n + m) (u (n + m) - v (n + m))).2 by
          dsimp only [K₂, Prod.fst_sub, Prod.snd_sub]; ring, norm_neg]
        have hk := (norm_snd_le _).trans (hbK₂_0 (n + m)
          (le_trans hN_le.2.1 (le_trans hn (Nat.le_add_right n m))) (u (n + m) - v (n + m)))
        simp only [zero_add] at hk
        calc ‖(K₂ (n + m) (u (n + m) - v (n + m))).2‖
            ≤ C₂_0 * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) * (c * (1 / 2)) :=
              hk.trans (mul_le_mul_of_nonneg_left h1' (by positivity))
          _ = (c / 2) * (C₂_0 * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) := by ring
      have hsdiff : Summable (fun m : ℕ ↦
          ‖(K₂ (n + m) (v (n + m))).2 - (K₂ (n + m) (u (n + m))).2‖) :=
        (hsC.mul_left (c / 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_diff
      have h2 : ‖(1 - ∑' m : ℕ, (K₂ (n + m) (u (n + m))).2) -
          (1 - ∑' m : ℕ, (K₂ (n + m) (v (n + m))).2)‖ ≤ ((1 / 2 : ℝ) * c) * (1 / 2) := by
        rw [sub_sub_sub_cancel_left, ← hsv.tsum_sub hsu]
        calc ‖∑' m : ℕ, ((K₂ (n + m) (v (n + m))).2 - (K₂ (n + m) (u (n + m))).2)‖
            ≤ ∑' m : ℕ, ‖(K₂ (n + m) (v (n + m))).2 - (K₂ (n + m) (u (n + m))).2‖ :=
              norm_tsum_le_tsum_norm hsdiff
          _ ≤ (c / 2) * ∑' m : ℕ, C₂_0 * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2) := by
              rw [← tsum_mul_left]; exact hsdiff.tsum_le_tsum hnorm_diff (hsC.mul_left (c / 2))
          _ ≤ (c / 2) * (1 / 8) := mul_le_mul_of_nonneg_left
              ((tsum_inv_sq_mono hC₂_0 hN_le.2.2.2 hn).trans htail₂') (by positivity)
          _ ≤ ((1 / 2 : ℝ) * c) * (1 / 2) := by linarith
      exact max_le h1 h2
    · simp [T, Mbox, hn]
  obtain ⟨u, ⟨hu_box, hu_fix⟩, -⟩ :=
    exists_seq_fixedPoint_of_contraction hMbox (by norm_num) (by norm_num) hmap hlip
  have hNc := hN_le.1
  simp only [Ncontr, max_le_iff] at hNc
  let α : ℕ → ℂ := fun n ↦ if N ≤ n then (u n).1 * (s₂ n / s₁ n) else 0
  let β : ℕ → ℂ := fun n ↦ (u n).2
  have hsol : IsOrderTwoSolFrom p q N (fun n ↦ α n * y₁ n + β n * y₂ n) := by
    refine isOrderTwoSolFrom_of_casoratian_variation
      (fun n hn ↦ hNW n (le_trans hNc.1.1.1 hn)) ?_ ?_
    · intro n hn
      let f : ℕ → ℂ := fun k ↦ (y₂ (k + 1) * s₂ k / W k) * ((u k).1 * R₁ k + (u k).2 * R₂ k)
      have hα_eq : ∀ k, N ≤ k → α k = ∑ j ∈ Finset.Ico N k, f j := fun k hk ↦ by
        have hu_k := congrArg Prod.fst (congrFun hu_fix k)
        simp only [T, hk, ↓reduceIte] at hu_k
        have heq : ∑ j ∈ Finset.Ico N k, (K₁ k j (u j)).1 =
            (s₁ k / s₂ k) * ∑ j ∈ Finset.Ico N k, f j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [K₁, f]; ring
        simp only [α, hk, ↓reduceIte, ← hu_k, heq]
        field_simp [hNs₁ k (le_trans hNc.1.1.2 hk), hNs₂ k (le_trans hNc.1.2.1 hk)]
      conv_lhs => rw [hα_eq (n + 1) (Nat.le_succ_of_le hn), hα_eq n hn,
        Finset.sum_Ico_succ_top hn, add_sub_cancel_left]
      simp only [α, hn, ↓reduceIte]; dsimp only [β, f, R₁, R₂, W]
      field_simp [hNs₁ n (le_trans hNc.1.1.2 hn), hNs₂ n (le_trans hNc.1.2.1 hn),
        hNW n (le_trans hNc.1.1.1 hn)]
    · intro n hn
      have hsnd_n := congrArg Prod.snd (congrFun hu_fix n)
      have hsnd_n1 := congrArg Prod.snd (congrFun hu_fix (n + 1))
      simp only [T, hn, Nat.le_succ_of_le hn, ↓reduceIte] at hsnd_n hsnd_n1
      have hsplit : ∑' m : ℕ, (K₂ (n + m) (u (n + m))).2 =
          (K₂ n (u n)).2 + ∑' m : ℕ, (K₂ (n + 1 + m) (u (n + 1 + m))).2 := by
        simpa only [add_zero, Nat.add_assoc, add_comm 1] using
          (hsum_K₂ u hu_box n hn).of_norm.tsum_eq_zero_add
      have hdiff : β (n + 1) - β n = (K₂ n (u n)).2 := by
        dsimp only [β]; conv_lhs => rw [← hsnd_n1, ← hsnd_n, hsplit]; abel_nf
      have hαn : α n = (u n).1 * (s₂ n / s₁ n) := by simp only [α, hn, ↓reduceIte]
      rw [hdiff, hαn]; dsimp only [K₂, β, R₁, R₂, W]
      field_simp [hNs₁ n (le_trans hNc.1.1.2 hn), hNs₂ n (le_trans hNc.1.2.1 hn),
        hNW n (le_trans hNc.1.1.1 hn)]
  refine ⟨N, α, β, hsol, ?_, ?_⟩
  · intro M
    obtain ⟨C₁, N₁, hC₁, hbIco⟩ := hIco_bound M
    refine isBigO_iff.mpr ⟨2 * C₁, (eventually_ge_atTop (max N N₁)).mono fun n hn ↦ ?_⟩
    have hn_le : N ≤ n ∧ N₁ ≤ n := by simpa only [max_le_iff] using hn
    have hpos : (0 : ℝ) < (n : ℝ) := nat_cast_pos_of_one_le (le_trans hN_le.2.2.2 hn_le.1)
    have hfst := congrArg Prod.fst (congrFun hu_fix n)
    simp only [T, hn_le.1, ↓reduceIte] at hfst
    have hmul : α n * (s₁ n / s₂ n) = (u n).1 := by
      simp only [α, hn_le.1, ↓reduceIte]
      field_simp [hNs₁ n (le_trans hNc.1.1.2 hn_le.1), hNs₂ n (le_trans hNc.1.2.1 hn_le.1)]
    rw [hmul, ← hfst, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) M)]
    have hI := hbIco N hN_le.1 n hn u (by norm_num : (0 : ℝ) ≤ 2)
      (fun k hk _ ↦ hu_bound u hu_box k hk)
    have hinv_le : ((n : ℝ)⁻¹) ^ (M + 1) ≤ ((n : ℝ)⁻¹) ^ M := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hpos.le) M)
        (inv_le_one_of_one_le₀ (by exact_mod_cast le_trans hN_le.2.2.2 hn_le.1))
    exact (norm_sum_le _ _).trans (hI.trans (by gcongr))
  · intro M
    obtain ⟨CM, NM, hCM, hbKM⟩ := hK₂_bound M
    let S2 : ℝ := ∑' j : ℕ, ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 2)
    have hS2_sum : Summable (fun j : ℕ ↦ ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 2)) :=
      ((summable_nat_add_iff 1).mpr (summable_inv_nat_sq 1)).congr fun j ↦ by simp [one_mul]
    refine isBigO_iff.mpr ⟨CM * 2 * S2, (eventually_ge_atTop (max N NM)).mono fun n hn ↦ ?_⟩
    have hn_le : N ≤ n ∧ NM ≤ n := by simpa only [max_le_iff] using hn
    have hpos : (0 : ℝ) < (n : ℝ) := nat_cast_pos_of_one_le (le_trans hN_le.2.2.2 hn_le.1)
    have hsnd := congrArg Prod.snd (congrFun hu_fix n)
    simp only [T, hn_le.1, ↓reduceIte] at hsnd
    have hnorm_sum := hsum_K₂ u hu_box n hn_le.1
    have hbound : ‖β n - 1‖ ≤
        ∑' m : ℕ, (CM * 2 * ((n : ℝ)⁻¹) ^ M) * ((((m + 1 : ℕ) : ℝ)⁻¹) ^ 2) := by
      dsimp only [β]
      rw [← hsnd, sub_sub_cancel_left, norm_neg]
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans
        (hnorm_sum.tsum_le_tsum (fun m ↦ ?_) (hS2_sum.mul_left _))
      have hun := hu_bound u hu_box (n + m) (le_trans hn_le.1 (Nat.le_add_right n m))
      have hinv_m : ((n + m : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
          (by exact_mod_cast (by omega : m + 1 ≤ n + m))
      have hinv_n : ((n + m : ℕ) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ :=
        inv_anti₀ hpos (by exact_mod_cast Nat.le_add_right n m)
      calc ‖(K₂ (n + m) (u (n + m))).2‖
          ≤ ‖K₂ (n + m) (u (n + m))‖ := norm_snd_le _
        _ ≤ CM * ((((n + m : ℕ) : ℝ)⁻¹) ^ (M + 2)) * ‖u (n + m)‖ :=
            hbKM (n + m) (le_trans hn_le.2 (Nat.le_add_right n m)) _
        _ ≤ CM * ((((n + m : ℕ) : ℝ)⁻¹) ^ M * ((((n + m : ℕ) : ℝ)⁻¹) ^ 2)) * 2 := by
            rw [pow_add]; gcongr
        _ ≤ CM * (((n : ℝ)⁻¹) ^ M * ((((m + 1 : ℕ) : ℝ)⁻¹) ^ 2)) * 2 := by gcongr
        _ = (CM * 2 * ((n : ℝ)⁻¹) ^ M) * ((((m + 1 : ℕ) : ℝ)⁻¹) ^ 2) := by ring
    rw [tsum_mul_left] at hbound
    rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) M)]
    linarith

end ContractionEngine

end DifferenceEquation
