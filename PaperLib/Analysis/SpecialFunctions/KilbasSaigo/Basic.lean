module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The Three-Parameter Kilbas–Saigo Special Function

Develops the complex and real three-parameter Kilbas–Saigo generalization of the Mittag-Leffler
function:
$$E_{\alpha, m, l}(z) = \sum_{n=0}^{\infty} c_n(\alpha, m, l)\, z^n, \qquad
c_n(\alpha, m, l) = \prod_{j=0}^{n-1}
  \frac{\Gamma(\alpha(j m + l) + 1)}{\Gamma(\alpha(j m + l + 1) + 1)},$$
with $c_0(\alpha, m, l) = 1$, for $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$. Establishes the
coefficient recurrence and Wendel growth bounds, global convergence and infinite radius of
convergence on $\mathbb{C}$, $C^\infty$ smoothness on $\mathbb{R}$, termwise iterated derivatives
and global Taylor-shift identity, and specializations to $\mathrm{e}^z$, $\mathrm{e}^{z/m}$, and
the Mittag-Leffler function $E_\alpha(z)$.

## Main definitions

- `PaperLib.Complex.kilbasSaigoCoeff`, `PaperLib.Complex.kilbasSaigo`: complex Kilbas–Saigo
  coefficients and three-parameter function.
- `PaperLib.Real.kilbasSaigoCoeff`, `PaperLib.Real.kilbasSaigo`: real Kilbas–Saigo coefficients
  and three-parameter function.

## Main results

- `PaperLib.Complex.kilbasSaigoCoeff_zero`, `PaperLib.Complex.kilbasSaigoCoeff_succ`,
  `PaperLib.Complex.kilbasSaigo_zero`, `PaperLib.Real.kilbasSaigoCoeff_zero`,
  `PaperLib.Real.kilbasSaigoCoeff_succ`, `PaperLib.Real.kilbasSaigo_zero`,
  `PaperLib.Complex.ofReal_kilbasSaigoCoeff`, `PaperLib.Complex.ofReal_kilbasSaigo`: recurrences,
  origin evaluations, and real–complex coercion bridges.
- `PaperLib.Real.kilbasSaigoCoeff_pos`, `PaperLib.Real.kilbasSaigoCoeff_ne_zero`,
  `PaperLib.Real.summable_abs_kilbasSaigoCoeff_mul_pow`,
  `PaperLib.Complex.summable_norm_kilbasSaigo_term`, `PaperLib.Complex.hasSum_kilbasSaigo`,
  `PaperLib.Real.summable_norm_kilbasSaigo_term`, `PaperLib.Real.hasSum_kilbasSaigo`: positivity,
  Wendel ratio decay, and global convergence on $\mathbb{C}$ and $\mathbb{R}$.
- `PaperLib.Complex.hasFPowerSeriesOnBall_kilbasSaigo`,
  `PaperLib.Complex.analyticOnNhd_kilbasSaigo`, `PaperLib.Complex.differentiable_kilbasSaigo`,
  `PaperLib.Real.hasFPowerSeriesOnBall_kilbasSaigo`, `PaperLib.Real.analyticOnNhd_kilbasSaigo`,
  `PaperLib.Real.contDiff_kilbasSaigo`: entire analyticity and $C^\infty$ regularity.
- `PaperLib.Complex.hasSum_iteratedDeriv_kilbasSaigo`,
  `PaperLib.Real.hasSum_iteratedDeriv_kilbasSaigo`, `PaperLib.Complex.hasSum_taylor_kilbasSaigo`,
  `PaperLib.Real.hasSum_taylor_kilbasSaigo`,
  `PaperLib.Real.hasSum_div_factorial_mul_iteratedDeriv_kilbasSaigo`: termwise iterated
  derivatives and Taylor-shift identities.
- `PaperLib.Complex.kilbasSaigo_one_one_zero`, `PaperLib.Real.kilbasSaigo_one_one_zero`,
  `PaperLib.Complex.kilbasSaigo_one_zero`, `PaperLib.Real.kilbasSaigo_one_zero`,
  `PaperLib.Complex.kilbasSaigo_one_self_sub_one`, `PaperLib.Real.kilbasSaigo_one_self_sub_one`,
  `PaperLib.Real.kilbasSaigo_one_add_sub`: exponential and Mittag-Leffler specializations.

## References

- A. A. Kilbas and M. Saigo, *On Mittag-Leffler type function, fractional calculus operators and
  solutions of integral equations*, Integral Transforms Spec. Funct. **4** (1996), no. 4, 355–370.
  DOI: `10.1080/10652469608819121`.
- A. A. Kilbas, M. Saigo, and R. K. Saxena, *Generalized Mittag-Leffler function and generalized
  fractional calculus operators*, Integral Transforms Spec. Funct. **15** (2003), no. 1, 31–49.
  DOI: `10.1080/10652460310001600717`.
- R. Gorenflo, A. A. Kilbas, F. Mainardi, and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer-Verlag, Berlin, 2014. DOI: `10.1007/978-3-662-43930-2`.
- A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo, *Theory and Applications of Fractional
  Differential Equations*, Elsevier, Amsterdam, 2006. DOI: `10.1016/s0304-0208(06)x8001-5`.
* Nick Laskin, *Fractional non-homogeneous counting process*, arXiv:2312.17389 (2023) (source
  licensed under CC BY 4.0).

## Tags

Kilbas-Saigo function, Mittag-Leffler function, special functions, entire functions,
fractional calculus
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Nat Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Complex Definitions, Recurrences, and Coercion Bridges -/

/-- The $n$-th complex Kilbas–Saigo coefficient
$c_n(\alpha, m, l) =
\prod_{j=0}^{n-1} \frac{\Gamma(\alpha(jm + l) + 1)}{\Gamma(\alpha(jm + l + 1) + 1)}$. -/
@[expose] def kilbasSaigoCoeff (α m l : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n,
    _root_.Complex.Gamma (α * ((j : ℂ) * m + l) + 1) /
      _root_.Complex.Gamma (α * ((j : ℂ) * m + l + 1) + 1)

/-- Definitional unfolding of `PaperLib.Complex.kilbasSaigoCoeff`. -/
lemma kilbasSaigoCoeff_def (α m l : ℂ) (n : ℕ) :
    kilbasSaigoCoeff α m l n =
      ∏ j ∈ Finset.range n,
        _root_.Complex.Gamma (α * ((j : ℂ) * m + l) + 1) /
          _root_.Complex.Gamma (α * ((j : ℂ) * m + l + 1) + 1) := rfl

/-- Base coefficient $c_0(\alpha, m, l) = 1$. -/
@[simp, grind =]
theorem kilbasSaigoCoeff_zero (α m l : ℂ) : kilbasSaigoCoeff α m l 0 = 1 := by
  simp [kilbasSaigoCoeff_def]

/-- Successor recurrence for `PaperLib.Complex.kilbasSaigoCoeff`. -/
theorem kilbasSaigoCoeff_succ (α m l : ℂ) (n : ℕ) :
    kilbasSaigoCoeff α m l (n + 1) =
      kilbasSaigoCoeff α m l n *
        (_root_.Complex.Gamma (α * ((n : ℂ) * m + l) + 1) /
          _root_.Complex.Gamma (α * ((n : ℂ) * m + l + 1) + 1)) := by
  rw [kilbasSaigoCoeff_def, kilbasSaigoCoeff_def, Finset.prod_range_succ]

/-- Three-parameter complex Kilbas–Saigo function
$E_{\alpha, m, l}(z) = \sum_{n=0}^\infty c_n(\alpha, m, l) z^n$. -/
@[expose] def kilbasSaigo (α m l z : ℂ) : ℂ :=
  ∑' n : ℕ, kilbasSaigoCoeff α m l n * z ^ n

/-- Definitional unfolding of `PaperLib.Complex.kilbasSaigo`. -/
lemma kilbasSaigo_def (α m l z : ℂ) :
    kilbasSaigo α m l z = ∑' n : ℕ, kilbasSaigoCoeff α m l n * z ^ n := rfl

/-- Origin value $E_{\alpha, m, l}(0) = 1$. -/
@[simp, grind =]
theorem kilbasSaigo_zero (α m l : ℂ) : kilbasSaigo α m l 0 = 1 := by
  rw [kilbasSaigo_def, tsum_eq_single 0]
  · simp
  · exact fun n hn ↦ by simp [zero_pow hn]

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-! ### Real Definitions and Recurrences -/

/-- The $n$-th real Kilbas–Saigo coefficient
$c_n(\alpha, m, l) =
\prod_{j=0}^{n-1} \frac{\Gamma(\alpha(jm + l) + 1)}{\Gamma(\alpha(jm + l + 1) + 1)}$. -/
@[expose] def kilbasSaigoCoeff (α m l : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n,
    _root_.Real.Gamma (α * ((j : ℝ) * m + l) + 1) /
      _root_.Real.Gamma (α * ((j : ℝ) * m + l + 1) + 1)

/-- Definitional unfolding of `PaperLib.Real.kilbasSaigoCoeff`. -/
lemma kilbasSaigoCoeff_def (α m l : ℝ) (n : ℕ) :
    kilbasSaigoCoeff α m l n =
      ∏ j ∈ Finset.range n,
        _root_.Real.Gamma (α * ((j : ℝ) * m + l) + 1) /
          _root_.Real.Gamma (α * ((j : ℝ) * m + l + 1) + 1) := rfl

/-- Base coefficient $c_0(\alpha, m, l) = 1$. -/
@[simp, grind =]
theorem kilbasSaigoCoeff_zero (α m l : ℝ) : kilbasSaigoCoeff α m l 0 = 1 := by
  simp [kilbasSaigoCoeff_def]

/-- Successor recurrence for `PaperLib.Real.kilbasSaigoCoeff`. -/
theorem kilbasSaigoCoeff_succ (α m l : ℝ) (n : ℕ) :
    kilbasSaigoCoeff α m l (n + 1) =
      kilbasSaigoCoeff α m l n *
        (_root_.Real.Gamma (α * ((n : ℝ) * m + l) + 1) /
          _root_.Real.Gamma (α * ((n : ℝ) * m + l + 1) + 1)) := by
  rw [kilbasSaigoCoeff_def, kilbasSaigoCoeff_def, Finset.prod_range_succ]

/-- Real three-parameter Kilbas–Saigo function $E_{\alpha, m, l}(x)$, defined as the real part of
`PaperLib.Complex.kilbasSaigo` along $\mathbb{R}$. -/
@[expose] def kilbasSaigo (α m l x : ℝ) : ℝ :=
  (PaperLib.Complex.kilbasSaigo α m l x).re

/-- Definitional unfolding of `PaperLib.Real.kilbasSaigo`. -/
lemma kilbasSaigo_def (α m l x : ℝ) :
    kilbasSaigo α m l x = (PaperLib.Complex.kilbasSaigo α m l x).re := rfl

/-- Real origin value $E_{\alpha, m, l}(0) = 1$. -/
@[simp, grind =]
theorem kilbasSaigo_zero (α m l : ℝ) : kilbasSaigo α m l 0 = 1 := by
  rw [kilbasSaigo_def, _root_.Complex.ofReal_zero, PaperLib.Complex.kilbasSaigo_zero,
    _root_.Complex.one_re]

/-- Strict positivity of `PaperLib.Real.kilbasSaigoCoeff α m l n` when $\alpha > 0$, $m \ge 0$,
and $\alpha l + 1 > 0$. -/
theorem kilbasSaigoCoeff_pos {α m l : ℝ} (hα : 0 < α) (hm : 0 ≤ m) (hl : 0 < α * l + 1)
    (n : ℕ) : 0 < kilbasSaigoCoeff α m l n := by
  rw [kilbasSaigoCoeff_def]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hjm : 0 ≤ α * ((j : ℝ) * m) := mul_nonneg hα.le (mul_nonneg (Nat.cast_nonneg j) hm)
  have h1 : 0 < α * ((j : ℝ) * m + l) + 1 := by linarith
  have h2 : 0 < α * ((j : ℝ) * m + l + 1) + 1 := by linarith
  exact div_pos (_root_.Real.Gamma_pos_of_pos h1) (_root_.Real.Gamma_pos_of_pos h2)

/-- Nonvanishing of `PaperLib.Real.kilbasSaigoCoeff α m l n` when $\alpha > 0$, $m \ge 0$, and
$\alpha l + 1 > 0$. -/
theorem kilbasSaigoCoeff_ne_zero {α m l : ℝ} (hα : 0 < α) (hm : 0 ≤ m) (hl : 0 < α * l + 1)
    (n : ℕ) : kilbasSaigoCoeff α m l n ≠ 0 :=
  (kilbasSaigoCoeff_pos hα hm hl n).ne'

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-- Real coercion identity for `PaperLib.Complex.kilbasSaigoCoeff`. -/
@[simp, norm_cast]
theorem ofReal_kilbasSaigoCoeff (α m l : ℝ) (n : ℕ) :
    (PaperLib.Real.kilbasSaigoCoeff α m l n : ℂ) = kilbasSaigoCoeff α m l n := by
  rw [PaperLib.Real.kilbasSaigoCoeff_def, kilbasSaigoCoeff_def, _root_.Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [_root_.Complex.ofReal_div, ← _root_.Complex.Gamma_ofReal, ← _root_.Complex.Gamma_ofReal]
  push_cast
  rfl

private lemma ofReal_kilbasSaigo_term (α m l x : ℝ) (n : ℕ) :
    ((PaperLib.Real.kilbasSaigoCoeff α m l n * x ^ n : ℝ) : ℂ) =
      kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) n * (x : ℂ) ^ n := by
  rw [_root_.Complex.ofReal_mul, ofReal_kilbasSaigoCoeff, _root_.Complex.ofReal_pow]

/-- Real coercion identity
`(PaperLib.Real.kilbasSaigo α m l x : ℂ) = PaperLib.Complex.kilbasSaigo α m l x`. -/
@[simp, norm_cast]
theorem ofReal_kilbasSaigo (α m l x : ℝ) :
    (PaperLib.Real.kilbasSaigo α m l x : ℂ) = kilbasSaigo α m l x := by
  have hval : kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ) (x : ℂ) =
      ((∑' n : ℕ, PaperLib.Real.kilbasSaigoCoeff α m l n * x ^ n : ℝ) : ℂ) := by
    rw [kilbasSaigo_def, ← funext (ofReal_kilbasSaigo_term α m l x), _root_.Complex.ofReal_tsum]
  rw [PaperLib.Real.kilbasSaigo_def, hval, _root_.Complex.ofReal_re]

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-! ### Wendel Gamma Ratio Decay, Entire Convergence, and Smoothness -/

private lemma gamma_add_nat_eq_prod_mul_gamma (k : ℕ) {z : ℝ}
    (hz : ∀ i < k, z + (i : ℝ) ≠ 0) :
    _root_.Real.Gamma (z + (k : ℝ)) =
      (∏ i ∈ Finset.range k, (z + (i : ℝ))) * _root_.Real.Gamma z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      _root_.Real.Gamma_add_one (hz k (Nat.lt_succ_self k)),
      ih fun i hi ↦ hz i (Nat.lt_succ_of_lt hi), Finset.prod_range_succ]
    ring

private lemma gamma_div_gamma_add_le_two_mul_rpow {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    _root_.Real.Gamma x / _root_.Real.Gamma (x + α) ≤ 2 * x ^ (-α) := by
  let k : ℕ := ⌊α⌋₊
  let r : ℝ := α - (k : ℝ)
  have hk_le : (k : ℝ) ≤ α := Nat.floor_le hα.le
  have hα_lt : α < (k : ℝ) + 1 := Nat.lt_floor_add_one α
  have hr0 : 0 ≤ r := sub_nonneg.mpr hk_le
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hx_pos : 0 < x := by linarith
  have hxr_pos : 0 < x + r := by linarith
  have hG_x : 0 < _root_.Real.Gamma x := _root_.Real.Gamma_pos_of_pos hx_pos
  have hG_xr : 0 < _root_.Real.Gamma (x + r) := _root_.Real.Gamma_pos_of_pos hxr_pos
  have hG_xα : 0 < _root_.Real.Gamma (x + α) := _root_.Real.Gamma_pos_of_pos (by linarith)
  have hprod_eq : _root_.Real.Gamma (x + α) =
      (∏ i ∈ Finset.range k, (x + r + (i : ℝ))) * _root_.Real.Gamma (x + r) := by
    rw [show x + α = (x + r) + (k : ℝ) by dsimp [r]; ring]
    exact gamma_add_nat_eq_prod_mul_gamma k fun i _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) i]
  have hprod_ge : x ^ k ≤ ∏ i ∈ Finset.range k, (x + r + (i : ℝ)) := by
    calc x ^ k = ∏ _i ∈ Finset.range k, x := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (x + r + (i : ℝ)) := by
        gcongr with i
        linarith [Nat.cast_nonneg (α := ℝ) i]
  have hw := _root_.Real.mul_rpow_le_Gamma_add_div_Gamma hx_pos ⟨hr0, hr1.le⟩
  have hr_div : _root_.Real.Gamma x / _root_.Real.Gamma (x + r) ≤ (x + r) ^ (1 - r) / x := by
    rw [div_le_div_iff₀ hG_xr hx_pos]
    have hmul : _root_.Real.Gamma x * (x * (x + r) ^ (r - 1)) ≤ _root_.Real.Gamma (x + r) := by
      have h1 := mul_le_mul_of_nonneg_left hw hG_x.le
      rwa [mul_div_cancel₀ _ hG_x.ne'] at h1
    have hpow : (x + r) ^ (r - 1) * (x + r) ^ (1 - r) = 1 := by
      rw [← _root_.Real.rpow_add hxr_pos, show r - 1 + (1 - r) = 0 by ring, _root_.Real.rpow_zero]
    calc _root_.Real.Gamma x * x
        = _root_.Real.Gamma x * x * ((x + r) ^ (r - 1) * (x + r) ^ (1 - r)) := by
          rw [hpow, mul_one]
      _ = _root_.Real.Gamma x * (x * (x + r) ^ (r - 1)) * (x + r) ^ (1 - r) := by ring
      _ ≤ _root_.Real.Gamma (x + r) * (x + r) ^ (1 - r) :=
          mul_le_mul_of_nonneg_right hmul (_root_.Real.rpow_nonneg hxr_pos.le _)
      _ = (x + r) ^ (1 - r) * _root_.Real.Gamma (x + r) := mul_comm _ _
  have h2x : (x + r) ^ (1 - r) ≤ 2 * x ^ (1 - r) := by
    have hle1 : x + r ≤ 2 * x := by linarith
    have hpow1 : (x + r) ^ (1 - r) ≤ (2 * x) ^ (1 - r) :=
      _root_.Real.rpow_le_rpow hxr_pos.le hle1 (sub_nonneg.mpr hr1.le)
    have hpow2 : (2 : ℝ) ^ (1 - r) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      _root_.Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [_root_.Real.mul_rpow (by norm_num) hx_pos.le] at hpow1
    rw [_root_.Real.rpow_one] at hpow2
    exact hpow1.trans (mul_le_mul_of_nonneg_right hpow2 (_root_.Real.rpow_nonneg hx_pos.le _))
  have hr_bound : _root_.Real.Gamma x / _root_.Real.Gamma (x + r) ≤ 2 * x ^ (-r) := by
    calc _root_.Real.Gamma x / _root_.Real.Gamma (x + r)
        ≤ (x + r) ^ (1 - r) / x := hr_div
      _ ≤ (2 * x ^ (1 - r)) / x := by gcongr
      _ = 2 * x ^ (-r) := by
        rw [mul_div_assoc, ← _root_.Real.rpow_sub_one hx_pos.ne', show 1 - r - 1 = -r by ring]
  have hk_bound : _root_.Real.Gamma (x + r) / _root_.Real.Gamma (x + α) ≤ x ^ (-(k : ℝ)) := by
    rw [hprod_eq, _root_.Real.rpow_neg hx_pos.le, _root_.Real.rpow_natCast]
    calc _root_.Real.Gamma (x + r) /
          ((∏ i ∈ Finset.range k, (x + r + (i : ℝ))) * _root_.Real.Gamma (x + r))
        = (∏ i ∈ Finset.range k, (x + r + (i : ℝ)))⁻¹ := by
          field_simp [hG_xr.ne', (lt_of_lt_of_le (pow_pos hx_pos k) hprod_ge).ne']
      _ ≤ (x ^ k)⁻¹ := inv_anti₀ (pow_pos hx_pos k) hprod_ge
  calc _root_.Real.Gamma x / _root_.Real.Gamma (x + α)
      = (_root_.Real.Gamma x / _root_.Real.Gamma (x + r)) *
          (_root_.Real.Gamma (x + r) / _root_.Real.Gamma (x + α)) := by
        field_simp [hG_xr.ne', hG_xα.ne']
    _ ≤ (2 * x ^ (-r)) * x ^ (-(k : ℝ)) :=
        mul_le_mul hr_bound hk_bound (div_nonneg hG_xr.le hG_xα.le) (by positivity)
    _ = 2 * x ^ (-α) := by
      rw [mul_assoc, ← _root_.Real.rpow_add hx_pos, show -r + -(k : ℝ) = -α by dsimp [r]; ring]

/-- For real $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$, the absolute Kilbas–Saigo series
$\sum_{n=0}^\infty |c_n(\alpha, m, l)| R^n$ converges for every $R \ge 0$. -/
theorem summable_abs_kilbasSaigoCoeff_mul_pow {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ |kilbasSaigoCoeff α m l n| * R ^ n := by
  let x : ℕ → ℝ := fun j ↦ α * ((j : ℝ) * m + l) + 1
  have hx_tend : Tendsto x atTop atTop := by
    have h1 : Tendsto (fun j : ℕ ↦ (α * m) * (j : ℝ) + (α * l + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop' (mul_pos hα hm)).atTop_add tendsto_const_nhds
    exact h1.congr fun j ↦ by dsimp [x]; ring
  have hratio_tend : Tendsto (fun j : ℕ ↦ 2 * (x j) ^ (-α) * R) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun j : ℕ ↦ (x j) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp hx_tend
    simpa using (hrpow.const_mul 2).mul_const R
  have hev : ∀ᶠ j : ℕ in atTop,
      1 ≤ x j ∧ 2 * (x j) ^ (-α) * R ≤ 1 / 2 :=
    (hx_tend.eventually_ge_atTop 1).and (hratio_tend.eventually_le_const (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hstep : ∀ k : ℕ, |kilbasSaigoCoeff α m l (k + N)| * R ^ (k + N) ≤
      (|kilbasSaigoCoeff α m l N| * R ^ N) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hN (k + N) (Nat.le_add_left N k)
      have hx_pos : 0 < x (k + N) := by linarith [hk.1]
      have hxα_pos : 0 < x (k + N) + α := by linarith
      have hfac_nn : 0 ≤ _root_.Real.Gamma (x (k + N)) / _root_.Real.Gamma (x (k + N) + α) :=
        div_nonneg (_root_.Real.Gamma_pos_of_pos hx_pos).le
          (_root_.Real.Gamma_pos_of_pos hxα_pos).le
      have hfac_le :
          |_root_.Real.Gamma (x (k + N)) / _root_.Real.Gamma (x (k + N) + α)| * R ≤ 1 / 2 := by
        rw [abs_of_nonneg hfac_nn]
        have hg := gamma_div_gamma_add_le_two_mul_rpow hk.1 hα
        exact (mul_le_mul_of_nonneg_right hg hR).trans hk.2
      have lhs_eq : |kilbasSaigoCoeff α m l (k + 1 + N)| * R ^ (k + 1 + N) =
          (|kilbasSaigoCoeff α m l (k + N)| * R ^ (k + N)) *
            (|_root_.Real.Gamma (x (k + N)) / _root_.Real.Gamma (x (k + N) + α)| * R) := by
        rw [show k + 1 + N = (k + N) + 1 by omega, kilbasSaigoCoeff_succ,
          show α * (((k + N : ℕ) : ℝ) * m + l + 1) + 1 = x (k + N) + α by dsimp [x]; ring,
          abs_mul, pow_succ]
        ring
      rw [lhs_eq]
      calc (|kilbasSaigoCoeff α m l (k + N)| * R ^ (k + N)) *
            (|_root_.Real.Gamma (x (k + N)) / _root_.Real.Gamma (x (k + N) + α)| * R)
          ≤ ((|kilbasSaigoCoeff α m l N| * R ^ N) * (1 / 2 : ℝ) ^ k) * (1 / 2) :=
          mul_le_mul ih hfac_le (by positivity) (by positivity)
        _ = (|kilbasSaigoCoeff α m l N| * R ^ N) * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; ring
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hstep
    (summable_geometric_two.mul_left _)

/-- For real $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$, the real Kilbas–Saigo term is
norm-summable at every $x \in \mathbb{R}$. -/
theorem summable_norm_kilbasSaigo_term {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l x : ℝ) :
    Summable fun n : ℕ ↦ ‖kilbasSaigoCoeff α m l n * x ^ n‖ := by
  refine (summable_abs_kilbasSaigoCoeff_mul_pow hα hm l (abs_nonneg x)).congr fun n ↦ ?_
  rw [_root_.Real.norm_eq_abs, abs_mul, abs_pow]

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-- For real $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$, the complex Kilbas–Saigo general term
is norm-summable at every $z \in \mathbb{C}$. -/
theorem summable_norm_kilbasSaigo_term {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) n * z ^ n‖ := by
  refine (PaperLib.Real.summable_abs_kilbasSaigoCoeff_mul_pow hα hm l
    (norm_nonneg z)).congr fun n ↦ ?_
  rw [norm_mul, ← ofReal_kilbasSaigoCoeff, _root_.Complex.norm_real, _root_.Real.norm_eq_abs,
    norm_pow]

/-- For real $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$, the complex Kilbas–Saigo series sums
to `PaperLib.Complex.kilbasSaigo α m l z`. -/
theorem hasSum_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) n * z ^ n)
      (kilbasSaigo α m l z) :=
  (summable_norm_kilbasSaigo_term hα hm l z).of_norm.hasSum

/-- Global complex power-series expansion of `PaperLib.Complex.kilbasSaigo α m l` at $0$ with
infinite radius of convergence when $\alpha, m > 0$. -/
theorem hasFPowerSeriesOnBall_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) :
    HasFPowerSeriesOnBall (kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) n) 0 ⊤ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) n
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine (summable_norm_kilbasSaigo_term hα hm l (_root_.Complex.ofReal r.val)).congr fun n ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, _root_.Complex.norm_real,
      _root_.Real.norm_of_nonneg r.val_nonneg]
    rfl
  have h0 := p.hasFPowerSeriesOnBall (by simp [hrad])
  rw [hrad] at h0
  refine h0.congr fun z _ ↦ ?_
  rw [FormalMultilinearSeries.sum, kilbasSaigo_def]
  congr 1; ext n; dsimp only [p]
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- For real $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$, `PaperLib.Complex.kilbasSaigo α m l` is
entire analytic on $\mathbb{C}$. -/
theorem analyticOnNhd_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) :
    AnalyticOnNhd ℂ (kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ)) Set.univ :=
  fun _ _ ↦ (hasFPowerSeriesOnBall_kilbasSaigo hα hm l).analyticAt_of_mem (by simp)

/-- For real $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$, `PaperLib.Complex.kilbasSaigo α m l` is
entire differentiable on $\mathbb{C}$. -/
theorem differentiable_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) :
    Differentiable ℂ (kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ)) :=
  fun z ↦ (analyticOnNhd_kilbasSaigo hα hm l z (mem_univ z)).differentiableAt

/-- Termwise $n$-th complex derivative of `PaperLib.Complex.kilbasSaigo α m l` when $\alpha, m > 0$:
$$\frac{\mathrm{d}^n}{\mathrm{d}z^n} E_{\alpha, m, l}(z) =
\sum_{k=0}^\infty \frac{(k + n)!}{k!} c_{k+n}(\alpha, m, l)\, z^k.$$ -/
theorem hasSum_iteratedDeriv_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) (n : ℕ)
    (z : ℂ) :
    HasSum (fun k : ℕ ↦
      (((k + n).factorial : ℂ) / (k.factorial : ℂ)) *
        kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) (k + n) * z ^ k)
      (iteratedDeriv n (kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ)) z) := by
  have htsum :=
    (hasFPowerSeriesOnBall_kilbasSaigo hα hm l).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      (y := z) (by simp) n
  have hsum_full : Summable fun k : ℕ ↦
      ((k.descFactorial n : ℂ) * kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) k * z ^ (k - n)) := by
    have hnorm : Summable fun k : ℕ ↦
        ‖(k.descFactorial n : ℂ) * kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) k * z ^ (k - n)‖ := by
      rw [← summable_nat_add_iff n]
      have hbound : Summable fun k : ℕ ↦
          (2 : ℝ) ^ (k + n) * ‖kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) (k + n)‖ * ‖z‖ ^ k := by
        have hs := (summable_nat_add_iff n).mpr
          (PaperLib.Real.summable_abs_kilbasSaigoCoeff_mul_pow hα hm l
            (R := 2 * (‖z‖ + 1)) (by positivity))
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          (hs.mul_right ((‖z‖ + 1) ^ n)⁻¹)
        rw [← ofReal_kilbasSaigoCoeff, _root_.Complex.norm_real, _root_.Real.norm_eq_abs]
        have hz_le : ‖z‖ ^ k ≤ (‖z‖ + 1) ^ k :=
          pow_le_pow_left₀ (norm_nonneg z) (by linarith) k
        have hpos_zn : 0 < (‖z‖ + 1) ^ n := by positivity
        calc (2 : ℝ) ^ (k + n) * |PaperLib.Real.kilbasSaigoCoeff α m l (k + n)| * ‖z‖ ^ k
            ≤ (2 : ℝ) ^ (k + n) * |PaperLib.Real.kilbasSaigoCoeff α m l (k + n)| *
                (‖z‖ + 1) ^ k :=
              mul_le_mul_of_nonneg_left hz_le (by positivity)
          _ = |PaperLib.Real.kilbasSaigoCoeff α m l (k + n)| * (2 * (‖z‖ + 1)) ^ (k + n) *
                ((‖z‖ + 1) ^ n)⁻¹ := by
              rw [mul_pow, pow_add (‖z‖ + 1) k n]
              field_simp [hpos_zn.ne']
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (hbound.mul_left (n.factorial : ℝ))
      rw [Nat.add_sub_cancel, norm_mul, norm_mul, _root_.Complex.norm_natCast, norm_pow,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hch : ((k + n).choose n : ℝ) ≤ (2 : ℝ) ^ (k + n) := by
        exact_mod_cast Nat.choose_le_two_pow (k + n) n
      calc ((n.factorial : ℝ) * ((k + n).choose n : ℝ)) *
            ‖kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) (k + n)‖ * ‖z‖ ^ k
          ≤ ((n.factorial : ℝ) * (2 : ℝ) ^ (k + n)) *
              ‖kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) (k + n)‖ * ‖z‖ ^ k := by gcongr
        _ = (n.factorial : ℝ) *
              ((2 : ℝ) ^ (k + n) * ‖kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) (k + n)‖ *
                ‖z‖ ^ k) :=
            by ring
    exact hnorm.of_norm
  have hhas := htsum ▸ hsum_full.hasSum
  have hshift := (hasSum_nat_add_iff' n).mpr hhas
  have hinit : ∑ i ∈ Finset.range n,
      ((i.descFactorial n : ℂ) * kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) i * z ^ (i - n)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero,
        zero_mul, zero_mul]
  rw [hinit, sub_zero] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [Nat.add_sub_cancel, Nat.descFactorial_eq_div (Nat.le_add_left n k),
    Nat.add_sub_cancel]
  have hdvd : k.factorial ∣ (k + n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right k n)
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-- Global complex Taylor expansion of `PaperLib.Complex.kilbasSaigo α m l` around any
$z \in \mathbb{C}$:
$\sum_{n=0}^\infty \frac{u^n}{n!} E_{\alpha, m, l}^{(n)}(z) = E_{\alpha, m, l}(z + u)$. -/
theorem hasSum_taylor_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) (z u : ℂ) :
    HasSum (fun n : ℕ ↦ (u ^ n / (n.factorial : ℂ)) *
      iteratedDeriv n (kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ)) z)
      (kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ) (z + u)) := by
  have hent := _root_.Complex.hasSum_taylorSeries_of_entire (differentiable_kilbasSaigo hα hm l)
    z (z + u)
  rw [add_sub_cancel_left] at hent
  refine hent.congr_fun fun n ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- Complex specialization $E_{1, m, m - 1}(z) = \mathrm{e}^{z / m}$ whenever $(n + 1) m \notin
-\mathbb{N}$ for all $n \in \mathbb{N}$ (in particular for $\mathrm{Re}(m) > 0$). -/
theorem kilbasSaigo_one_self_sub_one {m : ℂ}
    (hm : ∀ n k : ℕ, ((n + 1 : ℕ) : ℂ) * m ≠ -(k : ℂ)) (z : ℂ) :
    kilbasSaigo 1 m (m - 1) z = _root_.Complex.exp (z / m) := by
  have hm_ne : m ≠ 0 := by
    have h0 := hm 0 0
    simpa using h0
  have hcoeff (n : ℕ) : kilbasSaigoCoeff 1 m (m - 1) n = (m ^ n * (n.factorial : ℂ))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [kilbasSaigoCoeff_succ, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hj : (1 : ℂ) * ((n : ℂ) * m + (m - 1)) + 1 = ((n + 1 : ℕ) : ℂ) * m := by
        push_cast; ring
      have hj1 : (1 : ℂ) * ((n : ℂ) * m + (m - 1) + 1) + 1 = ((n + 1 : ℕ) : ℂ) * m + 1 := by
        push_cast; ring
      rw [hj, hj1]
      have hne : ((n + 1 : ℕ) : ℂ) * m ≠ 0 := by simpa using hm n 0
      have hG : _root_.Complex.Gamma (((n + 1 : ℕ) : ℂ) * m) ≠ 0 :=
        _root_.Complex.Gamma_ne_zero fun k ↦ hm n k
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [_root_.Complex.Gamma_add_one _ hne]
      field_simp [hm_ne, hfac, hn1, hG]
  rw [kilbasSaigo_def, _root_.Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  congr 1; ext n
  rw [hcoeff n, div_pow]
  have hmn : m ^ n ≠ 0 := pow_ne_zero n hm_ne
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hmn, hfac]

/-- Complex exponential specialization $E_{1, 1, 0}(z) = \mathrm{e}^z$. -/
@[grind =]
theorem kilbasSaigo_one_one_zero (z : ℂ) : kilbasSaigo 1 1 0 z = _root_.Complex.exp z := by
  have h : ∀ n k : ℕ, ((n + 1 : ℕ) : ℂ) * (1 : ℂ) ≠ -(k : ℂ) := fun n k heq ↦ by
    have hre := congrArg _root_.Complex.re heq
    simp only [mul_one, natCast_re, neg_re] at hre
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa [sub_self, div_one] using kilbasSaigo_one_self_sub_one h z

/-- Complex Mittag-Leffler specialization $E_{\alpha, 1, 0}(z) = E_\alpha(z)$ when
$\mathrm{Re}(\alpha) > 0$ (or whenever $\alpha n + 1 \notin -\mathbb{N}$). -/
@[simp, grind =]
theorem kilbasSaigo_one_zero {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    kilbasSaigo α 1 0 z = mittagLefflerOne α z := by
  have hcoeff (n : ℕ) : kilbasSaigoCoeff α 1 0 n = (_root_.Complex.Gamma (α * n + 1))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [kilbasSaigoCoeff_succ, ih, mul_one, add_zero]
      have hG : _root_.Complex.Gamma (α * (n : ℂ) + 1) ≠ 0 := by
        refine _root_.Complex.Gamma_ne_zero_of_re_pos ?_
        simp only [add_re, mul_re, natCast_re, natCast_im, mul_zero, sub_zero, one_re]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [show α * ((n : ℂ) + 1) + 1 = α * ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
      field_simp [hG]
  rw [kilbasSaigo_def, mittagLefflerOne_def, mittagLeffler_def]
  congr 1; ext n
  rw [hcoeff n, div_eq_inv_mul, mul_comm]

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-! ### Real Analyticity, Smoothness, Derivatives, Taylor Shifts, and Special Cases -/

/-- For real $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$, the real Kilbas–Saigo power series
sums to `PaperLib.Real.kilbasSaigo α m l x`. -/
theorem hasSum_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l x : ℝ) :
    HasSum (fun n : ℕ ↦ kilbasSaigoCoeff α m l n * x ^ n) (kilbasSaigo α m l x) := by
  refine _root_.Complex.hasSum_ofReal.mp ?_
  rw [PaperLib.Complex.ofReal_kilbasSaigo]
  exact (PaperLib.Complex.hasSum_kilbasSaigo hα hm l (x : ℂ)).congr_fun
    (PaperLib.Complex.ofReal_kilbasSaigo_term α m l x)

/-- Global real power-series expansion of `PaperLib.Real.kilbasSaigo α m l` at $0$ with infinite
radius of convergence when $\alpha, m > 0$. -/
theorem hasFPowerSeriesOnBall_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) :
    HasFPowerSeriesOnBall (kilbasSaigo α m l)
      (FormalMultilinearSeries.ofScalars ℝ (kilbasSaigoCoeff α m l)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ (kilbasSaigoCoeff α m l)
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine (summable_abs_kilbasSaigoCoeff_mul_pow hα hm l
      (NNReal.coe_nonneg r)).congr fun n ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, _root_.Real.norm_eq_abs]
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  rw [zero_add]
  refine (hasSum_kilbasSaigo hα hm l y).congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- For real $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$, `PaperLib.Real.kilbasSaigo α m l` is
real analytic on $\mathbb{R}$. -/
theorem analyticOnNhd_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) :
    AnalyticOnNhd ℝ (kilbasSaigo α m l) Set.univ :=
  fun _ _ ↦ (hasFPowerSeriesOnBall_kilbasSaigo hα hm l).analyticAt_of_mem (by simp)

/-- For real $\alpha > 0$, $m > 0$, and $l \in \mathbb{R}$, `PaperLib.Real.kilbasSaigo α m l` is
$C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) :
    ContDiff ℝ ∞ (kilbasSaigo α m l) :=
  (analyticOnNhd_kilbasSaigo hα hm l).contDiff

/-- Termwise $n$-th real derivative of `PaperLib.Real.kilbasSaigo α m l` when $\alpha, m > 0$:
$$\frac{\mathrm{d}^n}{\mathrm{d}x^n} E_{\alpha, m, l}(x) =
\sum_{k=0}^\infty \frac{(k + n)!}{k!} c_{k+n}(\alpha, m, l)\, x^k.$$ -/
theorem hasSum_iteratedDeriv_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) (n : ℕ)
    (x : ℝ) :
    HasSum (fun k : ℕ ↦
      (((k + n).factorial : ℝ) / (k.factorial : ℝ)) * kilbasSaigoCoeff α m l (k + n) * x ^ k)
      (iteratedDeriv n (kilbasSaigo α m l) x) := by
  have hc_cont : ContDiff ℂ ∞ (PaperLib.Complex.kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      (PaperLib.Complex.analyticOnNhd_kilbasSaigo hα hm l z (mem_univ z)).contDiffAt
  have hr_cont : ContDiff ℝ ∞ (kilbasSaigo α m l) := contDiff_kilbasSaigo hα hm l
  have hre : (iteratedDeriv n (PaperLib.Complex.kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ)) (x : ℂ)).re =
      iteratedDeriv n (kilbasSaigo α m l) x := by
    induction n generalizing x with
    | zero => simp [kilbasSaigo_def]
    | succ n ih =>
      have hd_c := ((hc_cont.differentiable_iteratedDeriv n
        (mod_cast ENat.natCast_lt_top n)) (x : ℂ)).hasDerivAt.comp_ofReal
      have hd_r := ((hr_cont.differentiable_iteratedDeriv n
        (mod_cast ENat.natCast_lt_top n)) x).hasDerivAt
      have hev : (⇑_root_.Complex.reCLM ∘ fun y : ℝ ↦
          iteratedDeriv n (PaperLib.Complex.kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ)) (y : ℂ)) =
          iteratedDeriv n (kilbasSaigo α m l) := funext fun y ↦ ih y
      have hre_deriv := _root_.Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_c
      rw [hev] at hre_deriv
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      simpa using hre_deriv.unique hd_r
  have hC := _root_.Complex.hasSum_re
    (PaperLib.Complex.hasSum_iteratedDeriv_kilbasSaigo hα hm l n (x : ℂ))
  rw [hre] at hC
  refine hC.congr_fun fun k ↦ ?_
  have hterm : ((((k + n).factorial : ℂ) / (k.factorial : ℂ)) *
      PaperLib.Complex.kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) (k + n) * (x : ℂ) ^ k) =
      ((((((k + n).factorial : ℝ) / (k.factorial : ℝ)) *
        kilbasSaigoCoeff α m l (k + n) * x ^ k : ℝ)) : ℂ) := by
    rw [← PaperLib.Complex.ofReal_kilbasSaigoCoeff]; push_cast; rfl
  rw [hterm, _root_.Complex.ofReal_re]

/-- Global real Taylor expansion of `PaperLib.Real.kilbasSaigo α m l` around any $x \in \mathbb{R}$:
$\sum_{n=0}^\infty \frac{u^n}{n!} E_{\alpha, m, l}^{(n)}(x) = E_{\alpha, m, l}(x + u)$. -/
theorem hasSum_taylor_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (l : ℝ) (x u : ℝ) :
    HasSum (fun n : ℕ ↦ (u ^ n / (n.factorial : ℝ)) * iteratedDeriv n (kilbasSaigo α m l) x)
      (kilbasSaigo α m l (x + u)) := by
  have hC := _root_.Complex.hasSum_re
    (PaperLib.Complex.hasSum_taylor_kilbasSaigo hα hm l (x : ℂ) (u : ℂ))
  have hid (n : ℕ) :
      (iteratedDeriv n (PaperLib.Complex.kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ)) (x : ℂ)).re =
        iteratedDeriv n (kilbasSaigo α m l) x := by
    have ht_c := _root_.Complex.hasSum_re
      (PaperLib.Complex.hasSum_iteratedDeriv_kilbasSaigo hα hm l n (x : ℂ))
    have ht_r := hasSum_iteratedDeriv_kilbasSaigo hα hm l n x
    refine ht_c.unique (ht_r.congr_fun fun k ↦ ?_)
    have hterm : ((((k + n).factorial : ℂ) / (k.factorial : ℂ)) *
        PaperLib.Complex.kilbasSaigoCoeff (α : ℂ) (m : ℂ) (l : ℂ) (k + n) * (x : ℂ) ^ k) =
        ((((((k + n).factorial : ℝ) / (k.factorial : ℝ)) *
          kilbasSaigoCoeff α m l (k + n) * x ^ k : ℝ)) : ℂ) := by
      rw [← PaperLib.Complex.ofReal_kilbasSaigoCoeff]; push_cast; rfl
    rw [hterm, _root_.Complex.ofReal_re]
  have h_re_sum : ∀ n : ℕ,
      (u ^ n / (n.factorial : ℝ)) * iteratedDeriv n (kilbasSaigo α m l) x =
        (((u : ℂ) ^ n / (n.factorial : ℂ)) *
          iteratedDeriv n (PaperLib.Complex.kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ)) (x : ℂ)).re :=
    fun n ↦ by
      have hdiv : ((u : ℂ) ^ n / (n.factorial : ℂ)) =
          ((u ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hdiv, _root_.Complex.re_ofReal_mul, hid n]
  have h_re_rhs :
      (PaperLib.Complex.kilbasSaigo (α : ℂ) (m : ℂ) (l : ℂ) ((x : ℂ) + (u : ℂ))).re =
        kilbasSaigo α m l (x + u) := by
    rw [← _root_.Complex.ofReal_add, ← PaperLib.Complex.ofReal_kilbasSaigo,
      _root_.Complex.ofReal_re]
  rw [h_re_rhs] at hC
  exact hC.congr_fun h_re_sum

/-- Real specialization of the Taylor-shift identity to $u = x$ at basepoint $-x$:
$\sum_{n=0}^\infty \frac{x^n}{n!} E_{\alpha, m, l}^{(n)}(-x) = 1$. -/
theorem hasSum_div_factorial_mul_iteratedDeriv_kilbasSaigo {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (l x : ℝ) :
    HasSum (fun n : ℕ ↦ (x ^ n / (n.factorial : ℝ)) * iteratedDeriv n (kilbasSaigo α m l) (-x))
      1 := by
  simpa [neg_add_cancel, kilbasSaigo_zero] using hasSum_taylor_kilbasSaigo hα hm l (-x) x

/-- Real specialization $E_{1, m, m - 1}(x) = \mathrm{e}^{x / m}$ for $m > 0$. -/
theorem kilbasSaigo_one_self_sub_one {m : ℝ} (hm : 0 < m) (x : ℝ) :
    kilbasSaigo 1 m (m - 1) x = _root_.Real.exp (x / m) := by
  apply _root_.Complex.ofReal_injective
  push_cast
  have hpole : ∀ n k : ℕ, ((n + 1 : ℕ) : ℂ) * (m : ℂ) ≠ -(k : ℂ) := fun n k heq ↦ by
    have hre := congrArg _root_.Complex.re heq
    simp only [_root_.Complex.mul_re, _root_.Complex.natCast_re, _root_.Complex.ofReal_re,
      _root_.Complex.natCast_im, _root_.Complex.ofReal_im, mul_zero, sub_zero,
      _root_.Complex.neg_re] at hre
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) * m := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa [_root_.Complex.ofReal_exp] using
    PaperLib.Complex.kilbasSaigo_one_self_sub_one hpole (x : ℂ)

/-- Real exponential specialization $E_{1, 1, 0}(x) = \mathrm{e}^x$. -/
@[grind =]
theorem kilbasSaigo_one_one_zero (x : ℝ) : kilbasSaigo 1 1 0 x = _root_.Real.exp x := by
  simpa [sub_self, div_one] using kilbasSaigo_one_self_sub_one zero_lt_one x

/-- Real Mittag-Leffler specialization $E_{\alpha, 1, 0}(x) = E_\alpha(x)$ for $\alpha > 0$. -/
@[simp, grind =]
theorem kilbasSaigo_one_zero {α : ℝ} (hα : 0 < α) (x : ℝ) :
    kilbasSaigo α 1 0 x = mittagLefflerOne α x := by
  apply _root_.Complex.ofReal_injective
  push_cast
  exact PaperLib.Complex.kilbasSaigo_one_zero (by simpa using hα) (x : ℂ)

/-- Real specialization for $\mu + \beta = 1$:
$E_{\mu, 1/\mu, (1 - \mu)/\mu}(x) =
1 + \sum_{n=1}^\infty x^n \prod_{k=0}^{n-1} \frac{\Gamma(k + 2 - \mu)}{\Gamma(k + 2)}$. -/
theorem kilbasSaigo_one_add_sub {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (∏ k ∈ Finset.range n,
        _root_.Real.Gamma ((k : ℝ) + 2 - μ) / _root_.Real.Gamma ((k : ℝ) + 2)) * x ^ n)
      (kilbasSaigo μ (1 / μ) ((1 - μ) / μ) x) := by
  have hm : 0 < 1 / μ := one_div_pos.mpr hμ
  refine (hasSum_kilbasSaigo hμ hm ((1 - μ) / μ) x).congr_fun fun n ↦ ?_
  congr 1
  rw [kilbasSaigoCoeff_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have h1 : μ * ((k : ℝ) * (1 / μ) + (1 - μ) / μ) + 1 = (k : ℝ) + 2 - μ := by
    field_simp [hμ.ne']; ring
  have h2 : μ * ((k : ℝ) * (1 / μ) + (1 - μ) / μ + 1) + 1 = (k : ℝ) + 2 := by
    field_simp [hμ.ne']; ring
  rw [h1, h2]

end PaperLib.Real
