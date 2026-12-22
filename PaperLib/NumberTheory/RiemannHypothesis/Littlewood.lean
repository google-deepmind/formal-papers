module

public import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
public import PaperLib.NumberTheory.RiemannHypothesis.Lindelof

import PaperLib.Analysis.Complex.ThreeCircles
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.RiemannHypothesis.Quasi
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Littlewood's Theorem: Conditional Lindelöf Bounds from the Riemann Hypothesis

This module formalizes in Lean with standard axioms Littlewood's conditional uniform
subpolynomial upper bounds for both `ζ(s)` and `ζ(s)⁻¹` on closed half-planes
`Re(s) ≥ σ₀ > 1 / 2`, vertical-strip convexity bounds across arbitrary left half-planes under
`LindelofHypothesis` and `RiemannHypothesis` (reusing `RiemannHypothesis.lindelofHypothesis`
from `PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds`), and unconditional
convergence-half-plane reciprocal bounds together with real-axis trivial-zero sharpness witnesses:

1. **Unconditional base cases and real-axis sharpness**: Möbius `L`-series identity
   `ζ(s)⁻¹ = L(μ, s)` and uniform bound `‖ζ(s)⁻¹‖ ≤ Re ζ(Re s)` on `Re(s) > 1`, together with
   vanishing `ζ(-2) = 0`, off-axis nonvanishing on `Re(s) ≤ 0`, and punctured blowup
   `‖ζ(-2 + it)⁻¹‖ → +∞` as `t → 0` (`t ≠ 0`).
2. **Holomorphic logarithm of `ζ` and Borel–Carathéodory bound under `RiemannHypothesis`**:
   construction of the normalized holomorphic branch of `log ζ` on
   `{s : ℂ | 1 / 2 < s.re ∧ 2 < s.im}` agreeing with `Complex.log ∘ riemannZeta` on `Re(s) ≥ 2`
   and satisfying `‖L s‖ ≤ C_δ log t` on concentric discs reaching `Re(s) ≥ 1 / 2 + δ`.
3. **Hadamard three-circles interpolation and Littlewood strip bounds**: subpolynomial growth
   `‖ζ(σ + it)‖ ≤ C |t|^ε` and `‖ζ(σ + it)⁻¹‖ ≤ C |t|^ε` uniformly for `σ ≥ σ₀ > 1 / 2` and
   `|t| ≥ 2`, and uniform strip bounds `‖ζ(σ + it)‖ ≤ C |t|^{max(0, 1/2 - σ) + ε}` for `σ ≥ a`,
   `|t| ≥ 2` under `LindelofHypothesis` and `RiemannHypothesis`.

## Main declarations

- `RiemannZeta.inv_riemannZeta_eq_LSeries_moebius`,
  `RiemannZeta.norm_inv_riemannZeta_le_re_of_one_lt`,
  `RiemannZeta.exists_norm_inv_riemannZeta_vertical_le_of_one_lt`,
  `RiemannZeta.inv_riemannZeta_vertical_isBigO_one_of_one_lt`, `RiemannZeta.riemannZeta_neg_two`,
  `RiemannZeta.riemannZeta_ne_zero_of_re_le_zero_of_im_ne_zero`,
  `RiemannZeta.tendsto_norm_inv_riemannZeta_neg_two_nhdsNE`,
  `RiemannZeta.not_exists_norm_inv_riemannZeta_neg_two_le`.
- `RiemannHypothesis.exists_holomorphic_log_zeta`, `RiemannHypothesis.exists_log_zeta_bound`.
- `RiemannHypothesis.zeta_bound_of_half_lt`, `RiemannHypothesis.inv_zeta_bound_of_half_lt`,
  `LindelofHypothesis.zeta_bound_of_half_le`,
  `LindelofHypothesis.lindelofHypothesisOn_of_half_le`,
  `LindelofHypothesis.zeta_bound_of_le`, `RiemannHypothesis.zeta_bound_of_le`.

## References

* Brian Conrey, *Character Sums and the Riemann Hypothesis*, arXiv:2404.19647 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open ArithmeticFunction Asymptotics Complex Filter Metric Real Set
open scoped ComplexConjugate LSeries.notation Moebius Topology

/-! ### 1. Unconditional Reciprocal Bounds on `Re(s) > 1` and Real-Axis Sharpness -/

namespace RiemannZeta

/-- On the open half-plane `1 < Re(s)`, the reciprocal of `riemannZeta s` equals the Dirichlet
series `LSeries ↗μ s` of the Möbius function. -/
theorem inv_riemannZeta_eq_LSeries_moebius {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = LSeries ↗μ s := by
  have hmul : riemannZeta s * LSeries ↗μ s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]; exact LSeries_one_mul_Lseries_moebius hs
  exact inv_eq_of_mul_eq_one_right hmul

/-- On the open half-plane `1 < Re(s)`, `‖(riemannZeta s)⁻¹‖ ≤ (riemannZeta s.re).re`. -/
theorem norm_inv_riemannZeta_le_re_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ (riemannZeta s.re).re := by
  rw [inv_riemannZeta_eq_LSeries_moebius hs]
  have hs_re : 1 < (s.re : ℂ).re := by simpa using hs
  have hsum_μ : Summable fun n : ℕ ↦ ‖LSeries.term ↗μ s n‖ :=
    (LSeriesSummable_moebius_iff.mpr hs).norm
  have hsum_one : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s.re :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hterm_le : ∀ n : ℕ, ‖LSeries.term ↗μ s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ s.re := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by linarith : s.re ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn.ne', norm_div, Complex.norm_natCast_cpow_of_pos hn]
      have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
      exact div_le_div_of_nonneg_right hμ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hreal_term : ∀ n : ℕ, (1 : ℂ) / (n : ℂ) ^ (s.re : ℂ) =
      (((1 : ℝ) / (n : ℝ) ^ s.re : ℝ) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (by linarith : s.re ≠ 0)),
        Real.zero_rpow (by linarith : s.re ≠ 0)]
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_div, Complex.ofReal_one]
  calc ‖LSeries ↗μ s‖
      ≤ ∑' n : ℕ, ‖LSeries.term ↗μ s n‖ := norm_tsum_le_tsum_norm hsum_μ
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s.re := hsum_μ.tsum_le_tsum hterm_le hsum_one
    _ = (((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s.re : ℝ) : ℂ)).re := rfl
    _ = (∑' n : ℕ, (((1 : ℝ) / (n : ℝ) ^ s.re : ℝ) : ℂ)).re := by rw [Complex.ofReal_tsum]
    _ = (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (s.re : ℂ)).re := by simp_rw [hreal_term]
    _ = (riemannZeta (s.re : ℂ)).re := by rw [← zeta_eq_tsum_one_div_nat_cpow hs_re]

/-- Unconditional vertical-line reciprocal bound in the convergence half-plane: for every `σ > 1`,
there exists `C > 0` such that `‖(riemannZeta (σ + t * I))⁻¹‖ ≤ C` for all `t : ℝ`. -/
theorem exists_norm_inv_riemannZeta_vertical_le_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    ∃ C > 0, ∀ t : ℝ, ‖(riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ C := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hpos : 0 < (riemannZeta (σ : ℂ)).re := by
    have hne : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs0
    have hnorm_pos : 0 < ‖(riemannZeta (σ : ℂ))⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hne)
    simpa using hnorm_pos.trans_le (norm_inv_riemannZeta_le_re_of_one_lt hs0)
  refine ⟨(riemannZeta (σ : ℂ)).re, hpos, fun t ↦ ?_⟩
  simpa using norm_inv_riemannZeta_le_re_of_one_lt
    (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ)

/-- On every vertical line `σ > 1`, `t ↦ (riemannZeta (σ + t * I))⁻¹` is uniformly bounded along
`Filter.cocompact ℝ`. -/
theorem inv_riemannZeta_vertical_isBigO_one_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    (fun t : ℝ ↦ (riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹) =O[Filter.cocompact ℝ]
      fun _ : ℝ ↦ (1 : ℝ) := by
  obtain ⟨C, _, hC⟩ := exists_norm_inv_riemannZeta_vertical_le_of_one_lt hσ
  rw [isBigO_iff]
  exact ⟨C, Eventually.of_forall fun t ↦ by simpa using hC t⟩

/-- Trivial-zero witness at `s = -2`: `riemannZeta (-2) = 0`. -/
theorem riemannZeta_neg_two : riemannZeta (-2 : ℂ) = 0 := by
  simpa using riemannZeta_neg_two_mul_nat_add_one 0

/-- Off the real axis in the closed left half-plane `Re(s) ≤ 0`, `riemannZeta s ≠ 0`. -/
theorem riemannZeta_ne_zero_of_re_le_zero_of_im_ne_zero {s : ℂ} (hre : s.re ≤ 0)
    (him : s.im ≠ 0) : riemannZeta s ≠ 0 := by
  intro hζ
  set w : ℂ := 1 - s
  have hw_re : 1 ≤ w.re := by simp only [w, sub_re, one_re]; linarith
  have hw_im : w.im ≠ 0 := by simp only [w, sub_im, one_im, zero_sub, neg_ne_zero]; exact him
  have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
    have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_ne_one : w ≠ 1 := fun h ↦ hw_im (by simp [h])
  have hfe := riemannZeta_one_sub hw_not_neg hw_ne_one
  rw [show 1 - w = s by simp [w]] at hfe; rw [hfe] at hζ
  have hζw : riemannZeta w ≠ 0 :=
    DirichletCharacter.LFunction_modOne_eq (χ := 1) ▸
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1)
        (.inr hw_ne_one) hw_re
  have hΓw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
    exact Complex.exp_ne_zero _
  have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
    intro h0; rw [Complex.cos_eq_zero_iff] at h0; rcases h0 with ⟨k, hk⟩
    exact hw_im (by simpa [Complex.div_ofNat_im, Real.pi_ne_zero] using congrArg Complex.im hk)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓw) hcos) hζw hζ

/-- Real-axis blowup witness at the trivial zero `s = -2`: as `t → 0` through nonzero real
ordinates, `‖(riemannZeta (-2 + t * I))⁻¹‖ → +∞`. -/
theorem tendsto_norm_inv_riemannZeta_neg_two_nhdsNE :
    Filter.Tendsto (fun t : ℝ ↦ ‖(riemannZeta ((-2 : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
      (𝓝[≠] 0) Filter.atTop := by
  have hcont : ContinuousAt (fun t : ℝ ↦ ‖riemannZeta ((-2 : ℂ) + (t : ℂ) * Complex.I)‖) 0 := by
    simpa using (continuous_riemannZeta_vertical (σ := -2) (by norm_num)).norm.continuousAt
  have htend0 : Filter.Tendsto (fun t : ℝ ↦ ‖riemannZeta ((-2 : ℂ) + (t : ℂ) * Complex.I)‖)
      (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [riemannZeta_neg_two] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Ioi, norm_pos_iff]
      exact riemannZeta_ne_zero_of_re_le_zero_of_im_ne_zero (by simp) (by simpa using ht)
  exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero htend0).congr fun t ↦ by
    simp only [Pi.inv_apply, norm_inv]

/-- Sharpness of avoiding the real axis on strips reaching `σ = -2`: there is no finite bound on
`‖(riemannZeta (-2 + t * I))⁻¹‖` across punctured real ordinates `0 < |t| ≤ 1`. -/
theorem not_exists_norm_inv_riemannZeta_neg_two_le :
    ¬ ∃ C : ℝ, ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      ‖(riemannZeta ((-2 : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ C := by
  rintro ⟨C, hC⟩
  have hev1 : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      C + 1 ≤ ‖(riemannZeta ((-2 : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ :=
    tendsto_norm_inv_riemannZeta_neg_two_nhdsNE.eventually_ge_atTop (C + 1)
  have hev2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| ≤ 1 := by
    refine Eventually.and self_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
    simpa [Real.dist_eq] using ht
  obtain ⟨t, ht1, ht_ne, ht_abs⟩ := (hev1.and hev2).exists
  linarith [hC t ht_ne ht_abs]

end RiemannZeta

/-! ### 2. Holomorphic Branch of `log ζ` and Borel–Carathéodory Bound under RH -/

private lemma norm_riemannZeta_sub_one_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 3 / 4 := by
  have hs1 : 1 < s.re := by linarith
  have hsum_all : Summable fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ s := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hs1).comp_injective
      (fun a b (hab : a + 1 = b + 1) ↦ Nat.add_right_cancel hab)
    simpa [Function.comp_def, Nat.cast_add] using h
  have hsplit : riemannZeta s - 1 = ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 2) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsum_all.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, Nat.cast_add, Nat.cast_one]
    have hcongr : (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1 + 1) ^ s) =
        ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 2) ^ s := tsum_congr fun n ↦ by ring_nf
    rw [hcongr]; ring
  have hzeta2 : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have hterm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 2) ^ s‖ ≤ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    intro n
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hcast : ((n : ℂ) + 2) = (((n + 2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hpos, one_div,
      ← Real.rpow_two]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 2)) hs)
  have hsum_norm : Summable fun n : ℕ ↦ ‖(1 : ℂ) / ((n : ℂ) + 2) ^ s‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hzeta2.summable
  rw [hsplit]
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 2) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 2) ^ s‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
        hsum_norm.tsum_le_tsum hterm hzeta2.summable
    _ = Real.pi ^ 2 / 6 - 1 := hzeta2.tsum_eq
    _ ≤ 3 / 4 := by have hpi := Real.pi_lt_d2; have hpi0 := Real.pi_pos; nlinarith

private lemma riemannZeta_mem_slitPlane_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    riemannZeta s ∈ Complex.slitPlane := by
  have hre : |(riemannZeta s - 1).re| ≤ 3 / 4 :=
    (Complex.abs_re_le_norm _).trans (norm_riemannZeta_sub_one_le_of_two_le_re hs)
  have hpos : 0 < (riemannZeta s).re := by
    have := (abs_le.mp hre).1; simp only [sub_re, one_re] at this; linarith
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hpos)

private lemma norm_log_riemannZeta_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖Complex.log (riemannZeta s)‖ ≤ Real.log 4 + Real.pi := by
  have hlo := RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re hs
  have hhi : ‖riemannZeta s‖ ≤ 4 := by
    have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < s.re)
    have h2 : 1 / (s.re - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  have hlog_abs : |Real.log ‖riemannZeta s‖| ≤ Real.log 4 := by
    rw [abs_le]; refine ⟨?_, Real.log_le_log (by linarith) hhi⟩
    rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by norm_num; exact hlo)
  calc ‖Complex.log (riemannZeta s)‖
      ≤ |(Complex.log (riemannZeta s)).re| + |(Complex.log (riemannZeta s)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖riemannZeta s‖| + |(riemannZeta s).arg| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ Real.log 4 + Real.pi := add_le_add hlog_abs (Complex.abs_arg_le_pi _)

/-- Under `RiemannHypothesis`, there exists a holomorphic branch `bL` of `log ζ` on the open
quadrant `{s : ℂ | 1 / 2 < s.re ∧ 2 < s.im}` normalized to agree with `Complex.log ∘ riemannZeta`
on `2 ≤ s.re` and uniformly bounded there by `Real.log 4 + Real.pi`. -/
theorem RiemannHypothesis.exists_holomorphic_log_zeta (hRH : RiemannHypothesis) :
    ∃ bL : ℂ → ℂ,
      DifferentiableOn ℂ bL {s : ℂ | 1 / 2 < s.re ∧ 2 < s.im} ∧
      (∀ s : ℂ, 1 / 2 < s.re → 2 < s.im → Complex.exp (bL s) = riemannZeta s) ∧
      (∀ s : ℂ, 2 ≤ s.re → 2 < s.im → bL s = Complex.log (riemannZeta s)) ∧
      ∀ s : ℂ, 2 ≤ s.re → 2 < s.im → ‖bL s‖ ≤ Real.log 4 + Real.pi := by
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ 2 < s.im}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUconv : Convex ℝ U := (convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_im_gt 2)
  set p₀ : ℂ := (3 : ℂ) + 3 * Complex.I
  have hp₀U : p₀ ∈ U := by simp [U, p₀]; norm_num
  have hUsc : IsSimplyConnected U := by
    have : ContractibleSpace U := hUconv.contractibleSpace ⟨p₀, hp₀U⟩
    exact SimplyConnectedSpace.ofContractible U
  have hne1_of_im : ∀ {s : ℂ}, 2 < s.im → s ≠ 1 := fun him h ↦ by rw [h, one_im] at him; linarith
  have hζ_diff : DifferentiableOn ℂ riemannZeta U := fun s hs ↦
    (differentiableAt_riemannZeta (hne1_of_im hs.2)).differentiableWithinAt
  have hQRH : QuasiRiemannHypothesis (1 / 2) := hRH.quasiRiemannHypothesis le_rfl
  have hζ_ne0 : ∀ s ∈ U, riemannZeta s ≠ 0 := fun s hs ↦
    hQRH.riemannZeta_ne_zero_of_lt_re (by linarith [hs.1]) hs.1 (hne1_of_im hs.2)
  obtain ⟨L₀, hL₀_diff, hL₀_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hUsc hUo
    hζ_diff (by rintro ⟨s, hs, hs0⟩; exact hζ_ne0 s hs hs0)
  let bL : ℂ → ℂ := fun s ↦ L₀ s + (Complex.log (riemannZeta p₀) - L₀ p₀)
  have hbL_diff : DifferentiableOn ℂ bL U := hL₀_diff.add_const _
  have hbL_exp : EqOn (Complex.exp ∘ bL) riemannZeta U := by
    intro s hs
    have hp₀_eq : Complex.exp (Complex.log (riemannZeta p₀)) = Complex.exp (L₀ p₀) := by
      rw [Complex.exp_log (hζ_ne0 p₀ hp₀U)]; exact (hL₀_exp hp₀U).symm
    simp only [bL, Function.comp_apply, Complex.exp_add, Complex.exp_sub, hp₀_eq,
      div_self (Complex.exp_ne_zero _), mul_one]
    exact hL₀_exp hs
  set W : Set ℂ := {s : ℂ | 2 < s.re ∧ 2 < s.im}
  set W_cl : Set ℂ := {s : ℂ | 2 ≤ s.re ∧ 2 < s.im}
  have hWU : W ⊆ U := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have hWclU : W_cl ⊆ U := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hWc : IsPreconnected W :=
    ((convex_halfSpace_re_gt 2).inter (convex_halfSpace_im_gt 2)).isPreconnected
  have hlog_diff : DifferentiableOn ℂ (fun s ↦ Complex.log (riemannZeta s)) W := fun s hs ↦
    ((differentiableAt_riemannZeta (hne1_of_im hs.2)).clog
      (riemannZeta_mem_slitPlane_of_two_le_re hs.1.le)).differentiableWithinAt
  have hp₀W : p₀ ∈ W := by simp [W, p₀]; norm_num
  have hEqW : EqOn bL (fun s ↦ Complex.log (riemannZeta s)) W :=
    ContinuousOn.eqOn_of_eqOn_exp_comp (hbL_diff.mono hWU).continuousOn hlog_diff.continuousOn hWc
      (fun s hs ↦ (hbL_exp (hWU hs)).trans (Complex.exp_log (hζ_ne0 s (hWU hs))).symm)
      hp₀W (by simp [bL])
  have hsub_cl : W_cl ⊆ closure W := by
    intro s hs
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun n : ℕ ↦ s + (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)), fun n ↦ ?_, ?_⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by simp only [add_re, ofReal_re]; linarith [hs.1],
        by simp only [add_im, ofReal_im, add_zero]; exact hs.2⟩
    · have htend0 :
          Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      simpa using tendsto_const_nhds.add htend0
  have hlog_cont : ContinuousOn (fun s ↦ Complex.log (riemannZeta s)) W_cl := fun s hs ↦
    ((continuousAt_clog (riemannZeta_mem_slitPlane_of_two_le_re hs.1)).comp
      (differentiableAt_riemannZeta (hne1_of_im hs.2)).continuousAt).continuousWithinAt
  have hEqWcl : EqOn bL (fun s ↦ Complex.log (riemannZeta s)) W_cl :=
    hEqW.of_subset_closure (hbL_diff.continuousOn.mono hWclU) hlog_cont (fun s hs ↦ ⟨hs.1.le, hs.2⟩)
      hsub_cl
  refine ⟨bL, hbL_diff, fun s h1 h2 ↦ hbL_exp ⟨h1, h2⟩, fun s h1 h2 ↦ hEqWcl ⟨h1, h2⟩,
    fun s h1 h2 ↦ ?_⟩
  rw [hEqWcl ⟨h1, h2⟩]; exact norm_log_riemannZeta_le_of_two_le_re h1

/-- **Borel–Carathéodory bound on `log ζ` under `RiemannHypothesis`**: for every `rad ∈ (0, 1 / 2)`,
there exists `C > 0` such that the normalized holomorphic branch `bL` of `log ζ` satisfies
`‖bL s‖ ≤ C * Real.log t` for all `t ≥ 8` and all `s ∈ closedBall (6 + t * I) (11 / 2 - rad)`. -/
theorem RiemannHypothesis.exists_log_zeta_bound (hRH : RiemannHypothesis) :
    ∃ bL : ℂ → ℂ,
      DifferentiableOn ℂ bL {s : ℂ | 1 / 2 < s.re ∧ 2 < s.im} ∧
      (∀ s : ℂ, 1 / 2 < s.re → 2 < s.im → Complex.exp (bL s) = riemannZeta s) ∧
      (∀ s : ℂ, 2 ≤ s.re → 2 < s.im → ‖bL s‖ ≤ Real.log 4 + Real.pi) ∧
      ∀ {rad : ℝ}, 0 < rad → rad < 1 / 2 →
        ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 8 ≤ t →
          ∀ s ∈ Metric.closedBall ((6 : ℂ) + (t : ℂ) * Complex.I) (11 / 2 - rad),
            ‖bL s‖ ≤ C * Real.log t := by
  obtain ⟨bL, hbL_diff, hbL_exp, _, hbL_right⟩ := hRH.exists_holomorphic_log_zeta
  refine ⟨bL, hbL_diff, hbL_exp, hbL_right, fun {rad} hδ0 hδ1 ↦ ?_⟩
  set M₀ : ℝ := Real.log 4 + Real.pi
  have hM₀_pos : 0 < M₀ := by
    dsimp only [M₀]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4), Real.pi_pos]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₁ : ℝ := 3 + M₀ / Real.log 2
  have hK₁_pos : 0 < K₁ := by positivity
  set C_δ : ℝ := 24 * K₁ / rad + M₀ / Real.log 2
  refine ⟨C_δ, by positivity, fun {t} ht s hs ↦ ?_⟩
  set z₀ : ℂ := (6 : ℂ) + (t : ℂ) * Complex.I
  set R : ℝ := 11 / 2 - rad / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hlogt_ge : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two (by linarith)
  have hlogt_pos : 0 < Real.log t := hlog2.trans_le hlogt_ge
  have hz₀_bound : ‖bL z₀‖ ≤ M₀ :=
    hbL_right z₀ (by simp [z₀]; norm_num) (by simp [z₀]; linarith)
  have hz₀_log : ‖bL z₀‖ ≤ (M₀ / Real.log 2) * Real.log t := by
    calc ‖bL z₀‖ ≤ M₀ := hz₀_bound
      _ = (M₀ / Real.log 2) * Real.log 2 := (div_mul_cancel₀ M₀ hlog2.ne').symm
      _ ≤ (M₀ / Real.log 2) * Real.log t := mul_le_mul_of_nonneg_left hlogt_ge (by positivity)
  set f : ℂ → ℂ := fun w ↦ bL (z₀ + w) - bL z₀
  have hball_U : ∀ w ∈ ball (0 : ℂ) R, 1 / 2 < (z₀ + w).re ∧ 2 < (z₀ + w).im := by
    intro w hw
    have hwn : ‖w‖ < R := mem_ball_zero_iff.mp hw
    have hre := (abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hwn)).1
    have him := (abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hwn)).1
    dsimp only [R] at hre him
    refine ⟨?_, ?_⟩
    · simp only [z₀, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]; linarith
    · simp only [z₀, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero]; linarith
  have hf_diff : DifferentiableOn ℂ f (ball 0 R) := by
    intro w hw
    have hU_open : IsOpen {u : ℂ | 1 / 2 < u.re ∧ 2 < u.im} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hzw := hball_U w hw
    exact (((hbL_diff (z₀ + w) hzw).differentiableAt (hU_open.mem_nhds hzw)).comp w
      (differentiableAt_id.const_add z₀) |>.sub_const (bL z₀)).differentiableWithinAt
  have hf_re : MapsTo f (ball 0 R) {z | z.re ≤ K₁ * Real.log t} := by
    intro w hw
    obtain ⟨hre_gt, him_gt⟩ := hball_U w hw
    have hwn : ‖w‖ < R := mem_ball_zero_iff.mp hw
    have hre_hi : (z₀ + w).re ≤ 12 := by
      have := (abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hwn)).2
      simp only [z₀, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      dsimp only [R] at this; linarith
    have him_hi : |(z₀ + w).im| ≤ t + 6 := by
      rw [abs_of_pos (by linarith)]
      have := (abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hwn)).2
      simp only [z₀, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero]
      dsimp only [R] at this; linarith
    have hζ_le : ‖riemannZeta (z₀ + w)‖ ≤ t ^ 3 := by
      have h1 := RiemannZeta.norm_riemannZeta_le_of_half_le_re hre_gt.le
        (by rw [abs_of_pos (by linarith)]; linarith)
      have h2 : 4 * (1 + |(z₀ + w).im|) + 2 * (z₀ + w).re ≤ 11 * t := by linarith
      have h3 : 11 * t ≤ t ^ 3 := by
        have ht2 : 11 ≤ t ^ 2 := by nlinarith
        nlinarith
      linarith
    have hexp : Complex.exp (bL (z₀ + w)) = riemannZeta (z₀ + w) := hbL_exp (z₀ + w) hre_gt him_gt
    have hζ_pos : 0 < ‖riemannZeta (z₀ + w)‖ := by
      rw [← hexp, Complex.norm_exp]; exact Real.exp_pos _
    have hL_re : (bL (z₀ + w)).re ≤ 3 * Real.log t := by
      rw [show (bL (z₀ + w)).re = Real.log ‖riemannZeta (z₀ + w)‖ by
        rw [← hexp, Complex.norm_exp, Real.log_exp]]
      calc Real.log ‖riemannZeta (z₀ + w)‖ ≤ Real.log (t ^ 3) := Real.log_le_log hζ_pos hζ_le
        _ = 3 * Real.log t := by rw [Real.log_pow]; ring
    rw [Set.mem_ofPred_eq]; simp only [f, sub_re]
    have hz₀_re : -(bL z₀).re ≤ ‖bL z₀‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    dsimp only [K₁]; linarith
  have hsw_le : ‖s - z₀‖ ≤ 11 / 2 - rad := by simpa only [mem_closedBall, dist_eq_norm] using hs
  have hsw_ball : s - z₀ ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp only [R]; linarith
  have hbc := Complex.borelCaratheodory_zero (mul_pos hK₁_pos hlogt_pos) hf_diff hf_re hR_pos
    hsw_ball (by simp [f])
  have hden : rad / 2 ≤ R - ‖s - z₀‖ := by dsimp only [R]; linarith
  have hf_bound : ‖f (s - z₀)‖ ≤ (24 * K₁ / rad) * Real.log t := by
    calc ‖f (s - z₀)‖
        ≤ 2 * (K₁ * Real.log t) * ‖s - z₀‖ / (R - ‖s - z₀‖) := hbc
      _ ≤ 2 * (K₁ * Real.log t) * 6 / (rad / 2) :=
          div_le_div₀ (by positivity) (by gcongr; linarith) (half_pos hδ0) hden
      _ = (24 * K₁ / rad) * Real.log t := by field_simp; ring
  have hs_eq : bL s = f (s - z₀) + bL z₀ := by simp [f]
  rw [hs_eq]
  calc ‖f (s - z₀) + bL z₀‖ ≤ ‖f (s - z₀)‖ + ‖bL z₀‖ := norm_add_le _ _
    _ ≤ (24 * K₁ / rad) * Real.log t + (M₀ / Real.log 2) * Real.log t := add_le_add hf_bound hz₀_log
    _ = C_δ * Real.log t := by dsimp only [C_δ]; ring

/-! ### 3. Hadamard Three-Circles, Littlewood's Theorem (`RH → LH`), and Strip Bounds -/

private lemma exists_norm_log_zeta_le_mul_log (hRH : RiemannHypothesis) {σ₀ ε : ℝ}
    (hσ₀ : 1 / 2 < σ₀) (hε : 0 < ε) :
    ∃ (bL : ℂ → ℂ) (T₀ : ℝ),
      8 ≤ T₀ ∧
      (∀ s : ℂ, 1 / 2 < s.re → 2 < s.im → Complex.exp (bL s) = riemannZeta s) ∧
      ∀ {σ t : ℝ}, σ₀ ≤ σ → σ ≤ 2 → T₀ ≤ t →
        ‖bL ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε * Real.log t := by
  obtain ⟨bL, hbL_diff, hbL_exp, hbL_right, hbL_bc⟩ := hRH.exists_log_zeta_bound
  set rad : ℝ := min (1 / 4) ((σ₀ - 1 / 2) / 2)
  have hδ_pos : 0 < rad := lt_min (by norm_num) (by linarith)
  have hδ_lt_half : rad < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_σ₀ : 1 / 2 + 2 * rad ≤ σ₀ := by have := min_le_right (1 / 4) ((σ₀ - 1 / 2) / 2); linarith
  obtain ⟨C_δ, hC_δ, hbc⟩ := hbL_bc hδ_pos hδ_lt_half
  set r₁ : ℝ := 1
  set r₂ : ℝ := 5 / 2 - rad
  set r_max : ℝ := 5 / 2 - 2 * rad
  have hr₁_pos : 0 < r₁ := zero_lt_one
  have hr_mem : r_max ∈ Set.Ioo r₁ r₂ := by
    refine ⟨?_, ?_⟩ <;> dsimp only [r₁, r₂, r_max] <;>
      linarith [min_le_left (1 / 4) ((σ₀ - 1 / 2) / 2)]
  have hr₁₂ : r₁ < r₂ := hr_mem.1.trans hr_mem.2
  set θ_max : ℝ := Complex.annulusExponent r₁ r₂ r_max
  have h1_sub_pos : 0 < 1 - θ_max :=
    sub_pos.mpr (Complex.annulusExponent_mem_Ioo hr₁_pos hr_mem).2
  set A₁ : ℝ := max 1 (Real.log 4 + Real.pi)
  have hA₁_ge1 : 1 ≤ A₁ := le_max_left _ _
  set K : ℝ := A₁ * C_δ ^ θ_max
  set u₀ : ℝ := max (1 / C_δ) ((K / ε + 1) ^ (1 / (1 - θ_max)))
  set T₀ : ℝ := max 8 (Real.exp u₀)
  refine ⟨bL, T₀, le_max_left _ _, hbL_exp, fun {σ t} hσlo hσhi ht ↦ ?_⟩
  have ht8 : 8 ≤ t := (le_max_left _ _).trans ht
  have hlogt_ge_u₀ : u₀ ≤ Real.log t := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos u₀) ((le_max_right _ _).trans ht)
  have hC_log_ge1 : 1 ≤ C_δ * Real.log t := by
    have hu : 1 / C_δ ≤ Real.log t := (le_max_left _ _).trans hlogt_ge_u₀
    rwa [div_le_iff₀ hC_δ, mul_comm] at hu
  set c_t : ℂ := (3 : ℂ) + (t : ℂ) * Complex.I
  have hann_sub : Complex.closedAnnulusAt c_t r₁ r₂ ⊆ {s : ℂ | 1 / 2 < s.re ∧ 2 < s.im} := by
    intro z hz
    have hzn : ‖z - c_t‖ ≤ r₂ := (Complex.mem_closedAnnulusAt.mp hz).2
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hzn)).1
    have him := (abs_le.mp ((Complex.abs_im_le_norm _).trans hzn)).1
    simp only [c_t, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] at hre
    simp only [c_t, sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero] at him
    dsimp only [r₂] at hre him; exact ⟨by linarith, by linarith⟩
  have hinner : ∀ z ∈ sphere c_t r₁, ‖bL z‖ ≤ A₁ := by
    intro z hz
    have hzn : ‖z - c_t‖ = 1 := by simpa only [r₁, mem_sphere, dist_eq_norm] using hz
    have hre : 2 ≤ z.re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm (z - c_t)).trans_eq hzn)).1
      simp only [c_t, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero] at this
      linarith
    exact (hbL_right z hre
      (hann_sub (Complex.sphere_subset_closedAnnulusAt ⟨le_rfl, hr₁₂.le⟩ hz)).2).trans
      (le_max_right _ _)
  have houter : ∀ z ∈ sphere c_t r₂, ‖bL z‖ ≤ C_δ * Real.log t := by
    intro z hz; apply hbc ht8 z; rw [mem_closedBall, dist_eq_norm]
    have hzn : ‖z - c_t‖ = r₂ := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hcz : c_t - ((6 : ℂ) + (t : ℂ) * Complex.I) = (-3 : ℂ) := by simp only [c_t]; ring
    have htri : ‖z - ((6 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ‖z - c_t‖ + ‖c_t - ((6 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - c_t)
        (c_t - ((6 : ℂ) + (t : ℂ) * Complex.I))
    rw [hzn, hcz] at htri; norm_num [r₂] at htri ⊢; linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hsc_norm : ‖s - c_t‖ = 3 - σ := by
    have hsc : s - c_t = ((σ - 3 : ℝ) : ℂ) := by simp only [s, c_t]; push_cast; ring
    rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have hs_ann : s ∈ Complex.closedAnnulusAt c_t r₁ r₂ := by
    rw [Complex.mem_closedAnnulusAt, hsc_norm]
    exact ⟨by dsimp only [r₁]; linarith, by dsimp only [r₂]; linarith⟩
  have h3c := Complex.norm_le_rpow_annulusExponent hr₁_pos hr₁₂
    (hbL_diff.continuousOn.mono hann_sub)
    (hbL_diff.mono ((Complex.openAnnulusAt_subset_closedAnnulusAt c_t r₁ r₂).trans hann_sub))
    hinner houter hs_ann
  set θ : ℝ := Complex.annulusExponent r₁ r₂ ‖s - c_t‖
  have hθ_le_max : θ ≤ θ_max := by
    have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
    have hnorm_pos : 0 < ‖s - c_t‖ := by rw [hsc_norm]; linarith
    have hrmax_pos : 0 < r_max := hr₁_pos.trans hr_mem.1
    dsimp only [θ, θ_max]
    rw [Complex.annulusExponent_eq_sub_div_sub hr₁_pos hr₂_pos hnorm_pos,
      Complex.annulusExponent_eq_sub_div_sub hr₁_pos hr₂_pos hrmax_pos]
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr (Real.log_lt_log hr₁_pos hr₁₂)).le
    refine sub_le_sub_right (Real.log_le_log hnorm_pos ?_) _
    rw [hsc_norm]; dsimp only [r_max]; linarith
  have hA₁_pow : A₁ ^ (1 - θ) ≤ A₁ :=
    (Real.rpow_le_rpow_of_exponent_le hA₁_ge1
      (by linarith [(Complex.annulusExponent_mem_Icc hr₁_pos hr₁₂
        (Complex.mem_closedAnnulusAt.mp hs_ann)).1])).trans_eq (Real.rpow_one A₁)
  have hA₂_pow : (C_δ * Real.log t) ^ θ ≤ C_δ ^ θ_max * (Real.log t) ^ θ_max := by
    calc (C_δ * Real.log t) ^ θ
        ≤ (C_δ * Real.log t) ^ θ_max := Real.rpow_le_rpow_of_exponent_le hC_log_ge1 hθ_le_max
      _ = C_δ ^ θ_max * (Real.log t) ^ θ_max :=
          Real.mul_rpow hC_δ.le (Real.log_pos (by linarith)).le
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hu_pow : K ≤ ε * (Real.log t) ^ (1 - θ_max) := by
    have hu : (K / ε + 1) ^ (1 / (1 - θ_max)) ≤ Real.log t := (le_max_right _ _).trans hlogt_ge_u₀
    have hpow := Real.rpow_le_rpow (by positivity) hu h1_sub_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1_sub_pos.ne', Real.rpow_one] at hpow
    have hdiv : K / ε ≤ (Real.log t) ^ (1 - θ_max) := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at hdiv
  calc ‖bL s‖
      ≤ A₁ ^ (1 - θ) * (C_δ * Real.log t) ^ θ := h3c
    _ ≤ A₁ * (C_δ ^ θ_max * (Real.log t) ^ θ_max) :=
        mul_le_mul hA₁_pow hA₂_pow (by positivity) (by positivity)
    _ = K * (Real.log t) ^ θ_max := by dsimp only [K]; ring
    _ ≤ (ε * (Real.log t) ^ (1 - θ_max)) * (Real.log t) ^ θ_max :=
        mul_le_mul_of_nonneg_right hu_pow (by positivity)
    _ = ε * ((Real.log t) ^ (1 - θ_max) * (Real.log t) ^ θ_max) := by ring
    _ = ε * Real.log t := by rw [← Real.rpow_add hlogt_pos, sub_add_cancel, Real.rpow_one]

/-- Under `RiemannHypothesis`, on every closed half-plane `Re(s) ≥ σ₀` with `σ₀ > 1 / 2` and every
`ε > 0`, `‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ ε` uniformly for all `σ ≥ σ₀` and `|t| ≥ 2`. -/
theorem RiemannHypothesis.zeta_bound_of_half_lt (hRH : RiemannHypothesis)
    {σ₀ ε : ℝ} (hσ₀ : 1 / 2 < σ₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, σ₀ ≤ σ → 2 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε := by
  obtain ⟨bL, T₀, _, hbL_exp, hbL_bd⟩ := exists_norm_log_zeta_le_mul_log hRH hσ₀ hε
  have hcomp : IsCompact (Set.Icc σ₀ 2 ×ℂ Set.Icc (2 : ℝ) T₀) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun s : ℂ ↦ ‖riemannZeta s‖)
      (Set.Icc σ₀ 2 ×ℂ Set.Icc (2 : ℝ) T₀) := by
    refine ContinuousOn.norm fun s hs ↦ ?_
    have hs1 : s ≠ 1 := fun h ↦ by
      have him := (Complex.mem_reProdIm.mp hs).2.1; rw [h, one_im] at him; linarith
    exact (differentiableAt_riemannZeta hs1).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  set C : ℝ := max 2 (max M 1)
  refine ⟨C, by positivity, fun {σ t} hσ ht ↦ ?_⟩
  set u : ℝ := |t|
  have hsym : ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ := by
    dsimp only [u]; rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0]; simpa using norm_riemannZeta_add_neg_mul_I σ (-t)
  rw [hsym]
  have hpow_ge1 : 1 ≤ u ^ ε := Real.one_le_rpow (by dsimp only [u]; linarith) hε.le
  by_cases hσ2 : 2 ≤ σ
  · have hre_s : ((σ : ℂ) + (u : ℂ) * Complex.I).re = σ := by simp
    have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv
      (s := (σ : ℂ) + (u : ℂ) * Complex.I) (by rw [hre_s]; linarith)
    rw [hre_s] at h1
    have h2 : 1 / (σ - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    calc ‖riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 2 := by linarith
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * u ^ ε := mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
  · push Not at hσ2
    by_cases htT : T₀ ≤ u
    · have hexp := hbL_exp ((σ : ℂ) + (u : ℂ) * Complex.I)
        (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]; linarith)
        (by simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero]; dsimp only [u]; linarith)
      have hre_le : (bL ((σ : ℂ) + (u : ℂ) * Complex.I)).re ≤ ε * Real.log u :=
        ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (hbL_bd hσ hσ2.le htT)
      have hu_pos : 0 < u := by dsimp only [u]; linarith
      calc ‖riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖
          = Real.exp (bL ((σ : ℂ) + (u : ℂ) * Complex.I)).re := by
              rw [← hexp, Complex.norm_exp]
        _ ≤ Real.exp (ε * Real.log u) := Real.exp_le_exp.mpr hre_le
        _ = u ^ ε := by rw [Real.rpow_def_of_pos hu_pos, mul_comm]
        _ = 1 * u ^ ε := (one_mul _).symm
        _ ≤ C * u ^ ε := mul_le_mul_of_nonneg_right
            ((le_max_right M 1).trans (le_max_right 2 _)) (by positivity)
    · push Not at htT
      have hmem : (σ : ℂ) + (u : ℂ) * Complex.I ∈ Set.Icc σ₀ 2 ×ℂ Set.Icc (2 : ℝ) T₀ := by
        rw [Complex.mem_reProdIm]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [hσ, hσ2.le, u, ht, htT.le]
      have hleM : ‖riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM _ hmem
      calc ‖riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M := hleM
        _ ≤ C := (le_max_left M 1).trans (le_max_right 2 _)
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * u ^ ε := mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)

/-- Under `RiemannHypothesis`, on every closed half-plane `Re(s) ≥ σ₀` with `σ₀ > 1 / 2` and every
`ε > 0`, `‖(riemannZeta (σ + t * I))⁻¹‖ ≤ C * |t| ^ ε` uniformly for all `σ ≥ σ₀` and
`|t| ≥ 2`. -/
theorem RiemannHypothesis.inv_zeta_bound_of_half_lt (hRH : RiemannHypothesis)
    {σ₀ ε : ℝ} (hσ₀ : 1 / 2 < σ₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, σ₀ ≤ σ → 2 ≤ |t| →
      ‖(riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ C * |t| ^ ε := by
  obtain ⟨bL, T₀, _, hbL_exp, hbL_bd⟩ := exists_norm_log_zeta_le_mul_log hRH hσ₀ hε
  have hQRH : QuasiRiemannHypothesis (1 / 2) := hRH.quasiRiemannHypothesis le_rfl
  have hcomp : IsCompact (Set.Icc σ₀ 2 ×ℂ Set.Icc (2 : ℝ) T₀) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun s : ℂ ↦ ‖(riemannZeta s)⁻¹‖)
      (Set.Icc σ₀ 2 ×ℂ Set.Icc (2 : ℝ) T₀) := by
    refine ContinuousOn.norm (ContinuousOn.inv₀ (fun s hs ↦ ?_) fun s hs ↦ ?_)
    · have hs1 : s ≠ 1 := fun h ↦ by
        have him := (Complex.mem_reProdIm.mp hs).2.1; rw [h, one_im] at him; linarith
      exact (differentiableAt_riemannZeta hs1).continuousAt.continuousWithinAt
    · have hre : σ₀ ≤ s.re := (Complex.mem_reProdIm.mp hs).1.1
      have him : 2 ≤ s.im := (Complex.mem_reProdIm.mp hs).2.1
      exact hQRH.riemannZeta_ne_zero_of_lt_re (by linarith) (by linarith)
        (fun h ↦ by rw [h, one_im] at him; linarith)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  set C : ℝ := max 4 (max M 1)
  refine ⟨C, by positivity, fun {σ t} hσ ht ↦ ?_⟩
  set u : ℝ := |t|
  have hsym : ‖(riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ =
      ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ := by
    dsimp only [u]; rw [norm_inv, norm_inv]; congr 1
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0]; simpa using norm_riemannZeta_add_neg_mul_I σ (-t)
  rw [hsym]
  have hpow_ge1 : 1 ≤ u ^ ε := Real.one_le_rpow (by dsimp only [u]; linarith) hε.le
  by_cases hσ2 : 2 ≤ σ
  · have h1 := RiemannZeta.inv_norm_riemannZeta_le_four_of_two_le_re
      (s := (σ : ℂ) + (u : ℂ) * Complex.I) (by simpa using hσ2)
    rw [norm_inv]
    calc ‖riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤ 4 := h1
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * u ^ ε := mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
  · push Not at hσ2
    by_cases htT : T₀ ≤ u
    · have hexp := hbL_exp ((σ : ℂ) + (u : ℂ) * Complex.I)
        (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]; linarith)
        (by simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero]; dsimp only [u]; linarith)
      have hre_le : -(bL ((σ : ℂ) + (u : ℂ) * Complex.I)).re ≤ ε * Real.log u :=
        ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (hbL_bd hσ hσ2.le htT)
      have hu_pos : 0 < u := by dsimp only [u]; linarith
      calc ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖
          = Real.exp (-(bL ((σ : ℂ) + (u : ℂ) * Complex.I)).re) := by
              rw [← hexp, ← Complex.exp_neg, Complex.norm_exp, neg_re]
        _ ≤ Real.exp (ε * Real.log u) := Real.exp_le_exp.mpr hre_le
        _ = u ^ ε := by rw [Real.rpow_def_of_pos hu_pos, mul_comm]
        _ = 1 * u ^ ε := (one_mul _).symm
        _ ≤ C * u ^ ε := mul_le_mul_of_nonneg_right
            ((le_max_right M 1).trans (le_max_right 4 _)) (by positivity)
    · push Not at htT
      have hmem : (σ : ℂ) + (u : ℂ) * Complex.I ∈ Set.Icc σ₀ 2 ×ℂ Set.Icc (2 : ℝ) T₀ := by
        rw [Complex.mem_reProdIm]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [hσ, hσ2.le, u, ht, htT.le]
      have hleM : ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤ M := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM _ hmem
      calc ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤ M := hleM
        _ ≤ C := (le_max_left M 1).trans (le_max_right 4 _)
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * u ^ ε := mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)

private lemma norm_cpow_ofReal {w : ℂ} (hw : w ≠ 0) (c : ℝ) : ‖w ^ (c : ℂ)‖ = ‖w‖ ^ c := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

private lemma exists_zeta_strip_interp {a b α C_e : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hα : 0 ≤ α)
    (hC_e : 0 < C_e)
    (hleft : ∀ w : ℂ, w.re = a → w ≠ 1 → ‖riemannZeta w‖ ≤ C_e * (1 + |w.im|) ^ α)
    (hright : ∀ w : ℂ, w.re = b → w ≠ 1 → ‖riemannZeta w‖ ≤ C_e * (1 + |w.im|) ^ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, a ≤ σ → σ ≤ b → 2 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ α := by
  have hb_pos : 0 < b := ha0.trans_lt hab
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := RiemannZeta.exists_norm_riemannZeta₁_le_on_strip a b
  set f : ℂ → ℂ := fun z ↦ riemannZeta₁ z * (z + 2) ^ ((-(1 + α) : ℝ) : ℂ)
  have hslit : ∀ z : ℂ, a ≤ z.re → z + 2 ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hne2 : ∀ z : ℂ, a ≤ z.re → z + 2 ≠ 0 := fun z hz h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have hf_diff_cl : DifferentiableOn ℂ f (Complex.re ⁻¹' Set.Icc a b) := fun z hz ↦
    ((differentiable_riemannZeta₁ z).mul
      ((differentiableAt_id.add_const 2).cpow_const (hslit z hz.1))).differentiableWithinAt
  have hf_dc : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b) := by
    have hcl : closure (Complex.re ⁻¹' Set.Ioo a b) ⊆ Complex.re ⁻¹' Set.Icc a b :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
    exact ⟨hf_diff_cl.mono (preimage_mono Ioo_subset_Icc_self), hf_diff_cl.continuousOn.mono hcl⟩
  have hf_growth : ∃ A B : ℝ,
      f =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
        (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    refine ⟨1, As, Asymptotics.IsBigO.of_bound (Cs * 3 ^ As) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with w hwn hwab
    have hw2_ge1 : 1 ≤ ‖w + 2‖ := by
      calc (1 : ℝ) ≤ w.re + 2 := by linarith [hwab.1]
        _ ≤ |w.re + 2| := le_abs_self _
        _ ≤ ‖w + 2‖ := by simpa using Complex.abs_re_le_norm (w + 2)
    have hpow_le1 : ‖(w + 2) ^ ((-(1 + α) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_cpow_ofReal (hne2 w hwab.1.le)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hw2_ge1 (by linarith)
    have h2im : 2 + |w.im| ≤ 3 * ‖w‖ := by linarith [Complex.abs_im_le_norm w]
    have hpow_exp : (2 + |w.im|) ^ As ≤ 3 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by
      have hexp : ‖w‖ ^ As ≤ Real.exp (As * ‖w‖) := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < ‖w‖)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log ‖w‖ ≤ ‖w‖ :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog hAs
      calc (2 + |w.im|) ^ As ≤ (3 * ‖w‖) ^ As := Real.rpow_le_rpow (by positivity) h2im hAs
        _ = 3 ^ As * ‖w‖ ^ As := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 3 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; gcongr
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp only [f]; rw [norm_mul]
    calc ‖riemannZeta₁ w‖ * ‖(w + 2) ^ ((-(1 + α) : ℝ) : ℂ)‖
        ≤ (Cs * (2 + |w.im|) ^ As) * 1 :=
          mul_le_mul (hstrip w hwab.1.le hwab.2.le) hpow_le1 (norm_nonneg _) (by positivity)
      _ = Cs * (2 + |w.im|) ^ As := mul_one _
      _ ≤ Cs * (3 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ))) := mul_le_mul_of_nonneg_left hpow_exp hCs.le
      _ = Cs * 3 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by ring
  set C_edge : ℝ := max 1 ((b + 2) * C_e * 2 ^ α)
  have hedge_bound : ∀ w : ℂ, (w.re = a ∨ w.re = b) →
      (w ≠ 1 → ‖riemannZeta w‖ ≤ C_e * (1 + |w.im|) ^ α) → ‖f w‖ ≤ C_edge := by
    intro w hwre hζbd
    have hw_lo : a ≤ w.re := by rcases hwre with h | h <;> linarith
    have hw_hi : w.re ≤ b := by rcases hwre with h | h <;> linarith
    have hw2_ge2 : 2 ≤ ‖w + 2‖ := by
      calc (2 : ℝ) ≤ w.re + 2 := by linarith
        _ ≤ |w.re + 2| := le_abs_self _
        _ ≤ ‖w + 2‖ := by simpa using Complex.abs_re_le_norm (w + 2)
    dsimp only [f]; rw [norm_mul, norm_cpow_ofReal (hne2 w hw_lo)]
    by_cases hw1 : w = 1
    · subst hw1; rw [riemannZeta₁_one, norm_one, one_mul]
      exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)).trans
        (le_max_left _ _)
    · have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
      rw [hz1, norm_mul]
      have h1im_le : 1 + |w.im| ≤ 2 * ‖w + 2‖ := by
        have him : |w.im| ≤ ‖w + 2‖ := by simpa using Complex.abs_im_le_norm (w + 2)
        linarith
      have hw1_le : ‖w - 1‖ ≤ (b + 2) * ‖w + 2‖ := by
        have hre_le : |w.re - 1| ≤ b + 1 := by rw [abs_le]; constructor <;> linarith
        have him : |w.im| ≤ ‖w + 2‖ := by simpa using Complex.abs_im_le_norm (w + 2)
        have hnorm : ‖w - 1‖ ≤ |w.re - 1| + |w.im| := by
          simpa using Complex.norm_le_abs_re_add_abs_im (w - 1)
        nlinarith
      have hpow_α : (1 + |w.im|) ^ α ≤ 2 ^ α * ‖w + 2‖ ^ α := by
        calc (1 + |w.im|) ^ α ≤ (2 * ‖w + 2‖) ^ α := Real.rpow_le_rpow (by positivity) h1im_le hα
          _ = 2 ^ α * ‖w + 2‖ ^ α := Real.mul_rpow zero_le_two (norm_nonneg _)
      have hw2_pos : 0 < ‖w + 2‖ := by linarith
      have hc : ‖w + 2‖ * ‖w + 2‖ ^ α * ‖w + 2‖ ^ (-(1 + α)) = 1 := by
        calc ‖w + 2‖ * ‖w + 2‖ ^ α * ‖w + 2‖ ^ (-(1 + α))
            = ‖w + 2‖ ^ (1 : ℝ) * ‖w + 2‖ ^ α * ‖w + 2‖ ^ (-(1 + α)) := by rw [Real.rpow_one]
          _ = ‖w + 2‖ ^ ((1 : ℝ) + α + -(1 + α)) := by
                rw [← Real.rpow_add hw2_pos, ← Real.rpow_add hw2_pos]
          _ = 1 := by ring_nf; exact Real.rpow_zero _
      calc ‖w - 1‖ * ‖riemannZeta w‖ * ‖w + 2‖ ^ (-(1 + α))
          ≤ ((b + 2) * ‖w + 2‖) * (C_e * (2 ^ α * ‖w + 2‖ ^ α)) * ‖w + 2‖ ^ (-(1 + α)) := by
            gcongr; exact (hζbd hw1).trans (by gcongr)
        _ = ((b + 2) * C_e * 2 ^ α) * (‖w + 2‖ * ‖w + 2‖ ^ α * ‖w + 2‖ ^ (-(1 + α))) := by ring
        _ = (b + 2) * C_e * 2 ^ α := by rw [hc, mul_one]
        _ ≤ C_edge := le_max_right _ _
  have hb3_pos : 0 < b + 3 := by linarith
  have hC_edge_pos : 0 < C_edge := zero_lt_one.trans_le (le_max_left _ _)
  set K_out : ℝ := C_edge * (b + 3) ^ (1 + α)
  refine ⟨K_out, mul_pos hC_edge_pos (Real.rpow_pos_of_pos hb3_pos _), fun {σ t} hσa hσb ht ↦ ?_⟩
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hf_z := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow hab hf_dc hf_growth
    (fun w hw ↦ hedge_bound w (Or.inl hw) (hleft w hw))
    (fun w hw ↦ hedge_bound w (Or.inr hw) (hright w hw))
    (z := z) ⟨by simp [z, hσa], by simp [z, hσb]⟩
  have hz1_ne : z ≠ 1 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [z, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add,
      add_zero, one_im] at him
    rw [him, abs_zero] at ht; linarith
  have hz1_eq : riemannZeta₁ z = (z - 1) * riemannZeta z := by
    rw [riemannZeta_eq_inv_sub_mul hz1_ne]; field_simp [sub_ne_zero.mpr hz1_ne]
  have hz1_ge : |t| ≤ ‖z - 1‖ := by simpa [z] using Complex.abs_im_le_norm (z - 1)
  have hz2_le : ‖z + 2‖ ≤ (b + 3) * |t| := by
    have hre : |(z + 2).re| ≤ b + 2 := by
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, re_ofNat]
      rw [abs_of_nonneg (by linarith)]; linarith
    have him : |(z + 2).im| = |t| := by simp [z]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (z + 2)
    nlinarith
  have hz2_pos : 0 < ‖z + 2‖ := norm_pos_iff.mpr (hne2 z (by simp [z, hσa]))
  have hprod_le : |t| * ‖riemannZeta z‖ ≤ C_edge * ‖z + 2‖ ^ (1 + α) := by
    have hfz' : ‖z - 1‖ * ‖riemannZeta z‖ * ‖z + 2‖ ^ (-(1 + α)) ≤ C_edge := by
      dsimp only [f] at hf_z
      rwa [hz1_eq, norm_mul, norm_mul, norm_cpow_ofReal (hne2 z (by simp [z, hσa]))] at hf_z
    have hmul := mul_le_mul_of_nonneg_right hfz' (Real.rpow_nonneg hz2_pos.le (1 + α))
    rw [mul_assoc (‖z - 1‖ * ‖riemannZeta z‖), ← Real.rpow_add hz2_pos, neg_add_cancel,
      Real.rpow_zero, mul_one] at hmul
    exact (mul_le_mul_of_nonneg_right hz1_ge (norm_nonneg _)).trans hmul
  have ht_pos : 0 < |t| := by linarith
  have hrhs_le : C_edge * ‖z + 2‖ ^ (1 + α) ≤ |t| * (K_out * |t| ^ α) := by
    calc C_edge * ‖z + 2‖ ^ (1 + α)
        ≤ C_edge * ((b + 3) * |t|) ^ (1 + α) := by gcongr
      _ = C_edge * ((b + 3) ^ (1 + α) * |t| ^ (1 + α)) :=
          by rw [Real.mul_rpow hb3_pos.le ht_pos.le]
      _ = |t| * (K_out * |t| ^ α) := by
          rw [Real.rpow_add ht_pos, Real.rpow_one]; dsimp only [K_out]; ring
  exact le_of_mul_le_mul_left (hprod_le.trans hrhs_le) ht_pos

/-- Under `LindelofHypothesis`, for every `ε > 0` there exists `C > 0` such that
`‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ ε` uniformly for all `σ ≥ 1 / 2` and `|t| ≥ 2`. -/
theorem LindelofHypothesis.zeta_bound_of_half_le (hLH : LindelofHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, 1 / 2 ≤ σ → 2 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε := by
  obtain ⟨C_lh, hC_lh, h_lh⟩ := lindelofHypothesis_iff_forall_abs.mp hLH ε hε
  set C_e : ℝ := max 2 C_lh
  have hleft : ∀ w : ℂ, w.re = 1 / 2 → w ≠ 1 → ‖riemannZeta w‖ ≤ C_e * (1 + |w.im|) ^ ε := by
    intro w hw _
    have hw_eq : w = (1 / 2 : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hw]
    nth_rw 1 [hw_eq]
    exact (h_lh w.im).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hright : ∀ w : ℂ, w.re = 2 → w ≠ 1 → ‖riemannZeta w‖ ≤ C_e * (1 + |w.im|) ^ ε := by
    intro w hw _
    have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := w) (by linarith)
    rw [hw] at h1
    have hpow1 : 1 ≤ (1 + |w.im|) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg w.im]) hε.le
    calc ‖riemannZeta w‖ ≤ 2 := by norm_num at h1; exact h1
      _ ≤ C_e := le_max_left _ _
      _ = C_e * 1 := (mul_one C_e).symm
      _ ≤ C_e * (1 + |w.im|) ^ ε := mul_le_mul_of_nonneg_left hpow1 (by positivity)
  obtain ⟨C_strip, hC_strip, hinterp⟩ := exists_zeta_strip_interp
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2) hε.le (by positivity)
    hleft hright
  refine ⟨max 2 C_strip, by positivity, fun {σ t} hσ ht ↦ ?_⟩
  by_cases hσ2 : σ ≤ 2
  · exact (hinterp hσ hσ2 ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · push Not at hσ2
    have hre_s : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv
      (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre_s]; linarith)
    rw [hre_s] at h1
    have h2 : 1 / (σ - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hpow1 : 1 ≤ |t| ^ ε := Real.one_le_rpow (by linarith) hε.le
    calc ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 := by linarith
      _ ≤ max 2 C_strip := le_max_left _ _
      _ = max 2 C_strip * 1 := (mul_one _).symm
      _ ≤ max 2 C_strip * |t| ^ ε := mul_le_mul_of_nonneg_left hpow1 (by positivity)

/-- Under `LindelofHypothesis`, `LindelofHypothesisOn σ` holds for every `σ ≥ 1 / 2`. -/
theorem LindelofHypothesis.lindelofHypothesisOn_of_half_le (hLH : LindelofHypothesis)
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) : LindelofHypothesisOn σ := by
  rw [lindelofHypothesisOn_iff_exists_bound]
  intro ε hε
  obtain ⟨C, hC, hbd⟩ := hLH.zeta_bound_of_half_le hε
  refine ⟨C, hC, 2, by norm_num, fun t ht ↦ ?_⟩
  have habs : |t| = t := abs_of_nonneg (by linarith)
  have hb := hbd (σ := σ) (t := t) hσ (by rw [habs]; exact ht)
  rwa [habs] at hb

/-- Under `LindelofHypothesis`, on any half-plane `σ ≥ a` and every `ε > 0`,
`‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ (max 0 (1 / 2 - σ) + ε)` uniformly for `|t| ≥ 2`. -/
theorem LindelofHypothesis.zeta_bound_of_le (hLH : LindelofHypothesis)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, a ≤ σ → 2 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ (max 0 (1 / 2 - σ) + ε) := by
  obtain ⟨C_r, hC_r, h_r⟩ := hLH.zeta_bound_of_half_le hε
  set B : ℝ := max (1 / 2) (1 - a)
  obtain ⟨Cχ, hCχ, hχ⟩ := RiemannZeta.exists_norm_chi_factor_le (B := B) (le_max_left _ _)
  set C_big : ℝ := max C_r (Cχ * 2 ^ B * C_r)
  refine ⟨C_big, by positivity, fun {σ t} hσ ht ↦ ?_⟩
  have ht_pos : 0 < |t| := by linarith
  rcases le_or_gt (1 / 2 : ℝ) σ with hge | hlt
  · rw [max_eq_left (by linarith : 1 / 2 - σ ≤ 0), zero_add]
    exact (h_r hge ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [max_eq_right (by linarith : 0 ≤ 1 / 2 - σ)]
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    set w : ℂ := 1 - s
    have hw_eq : w = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      simp only [w, s]; push_cast; ring
    have hw_re : w.re = 1 - σ := by simp [w, s]
    have hw_im : |w.im| = |t| := by simp [w, s]
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h; simp only [neg_re, natCast_re, hw_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [w, s, sub_im, one_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero, zero_sub, neg_eq_zero] at him
      rw [him, abs_zero] at ht; linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    rw [show 1 - w = s by simp [w]] at hfe; rw [hfe, norm_mul]
    have hχ_w := hχ w (by rw [hw_re]; linarith)
      (by rw [hw_re]; exact (by linarith : 1 - σ ≤ 1 - a).trans (le_max_right _ _))
    rw [hw_re, hw_im, show 1 - σ - 1 / 2 = 1 / 2 - σ by ring] at hχ_w
    have hζ_w : ‖riemannZeta w‖ ≤ C_r * |t| ^ ε := by
      rw [hw_eq]
      simpa only [abs_neg] using h_r (σ := 1 - σ) (t := -t) (by linarith)
        (by rw [abs_neg]; exact ht)
    have h1t : (1 + |t|) ^ (1 / 2 - σ) ≤ 2 ^ B * |t| ^ (1 / 2 - σ) := by
      have hsub_le : 1 / 2 - σ ≤ B :=
        (by linarith : 1 / 2 - σ ≤ 1 - a).trans (le_max_right _ _)
      calc (1 + |t|) ^ (1 / 2 - σ)
          ≤ (2 * |t|) ^ (1 / 2 - σ) := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ = 2 ^ (1 / 2 - σ) * |t| ^ (1 / 2 - σ) := Real.mul_rpow zero_le_two ht_pos.le
        _ ≤ 2 ^ B * |t| ^ (1 / 2 - σ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hsub_le)
              (by positivity)
    calc ‖(2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
            Complex.cos ((Real.pi : ℂ) * w / 2)‖ * ‖riemannZeta w‖
        ≤ (Cχ * (2 ^ B * |t| ^ (1 / 2 - σ))) * (C_r * |t| ^ ε) :=
          mul_le_mul (hχ_w.trans (mul_le_mul_of_nonneg_left h1t hCχ.le)) hζ_w
            (norm_nonneg _) (by positivity)
      _ = (Cχ * 2 ^ B * C_r) * |t| ^ (1 / 2 - σ + ε) := by rw [Real.rpow_add ht_pos]; ring
      _ ≤ C_big * |t| ^ (1 / 2 - σ + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Under `RiemannHypothesis`, on any half-plane `σ ≥ a` and every `ε > 0`,
`‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ (max 0 (1 / 2 - σ) + ε)` uniformly for `|t| ≥ 2`. -/
theorem RiemannHypothesis.zeta_bound_of_le (hRH : RiemannHypothesis)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, a ≤ σ → 2 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ (max 0 (1 / 2 - σ) + ε) :=
  hRH.lindelofHypothesis.zeta_bound_of_le a hε

end
