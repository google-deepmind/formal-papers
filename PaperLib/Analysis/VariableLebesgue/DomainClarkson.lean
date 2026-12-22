module

public import PaperLib.Analysis.VariableLebesgue.DomainModular
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Clarkson

/-!
# Pointwise Clarkson Power Inequalities for Variable Exponents

Elementary pointwise $r$-power and integrated modular midpoint inequalities used to establish
uniform convexity of variable exponent Lebesgue spaces $L^{p(\cdot)}(E)$ in Lean with standard
Lean axioms.

## Main declarations

- `MeasureTheory.VariableLebesgue.rpow_midpoint_le_arith_mean`: convexity bound
  $|(a + b) / 2|^q \le (|a|^q + |b|^q) / 2$ for $q \ge 1$.
- `MeasureTheory.VariableLebesgue.rpow_midpoint_add_mul_le`: quantitative Clarkson midpoint bound
  $|(a + b) / 2|^q + \kappa |(a - b) / 2|^q \le (|a|^q + |b|^q) / 2$ whenever
  $|a - b| \ge \gamma \max(|a|, |b|)$ and $q \ge p_{\min} > 1$.
- `MeasureTheory.VariableLebesgue.ennreal_ofReal_midpoint`: extended non-negative real midpoint
  identity for non-negative real numbers.
- `MeasureTheory.VariableLebesgue.lintegral_midpoint_add_mul_le`: integrated Clarkson midpoint
  inequality on $E \cap B$ for variable exponents $p$.

## References

* David Cruz-Uribe, Michael Penrod, Scott Rodney, *Poincaré Inequalities and Neumann Problems
  for the Variable Exponent Setting*, arXiv:2108.09514 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- Pointwise midpoint convexity bound `|(a + b) / 2| ^ q ≤ (|a| ^ q + |b| ^ q) / 2` for
`1 ≤ q`. -/
lemma rpow_midpoint_le_arith_mean {q : ℝ} (hq : 1 ≤ q) (a b : ℝ) :
    |(a + b) / 2| ^ q ≤ (|a| ^ q + |b| ^ q) / 2 := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have h1 : |(a + b) / 2| ^ q ≤ ((|a| + |b|) / 2) ^ q :=
    Real.rpow_le_rpow (abs_nonneg _)
      (by rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (abs_add_le a b) zero_le_two)
      hq0
  have hconv := (convexOn_rpow hq).map_sum_le
    (t := ({0, 1} : Finset ℕ)) (w := fun _ ↦ (1 / 2 : ℝ))
    (p := fun i ↦ if i = 0 then |a| else |b|)
    (fun _ _ ↦ by positivity) (by simp)
    (fun i _ ↦ by split_ifs <;> exact abs_nonneg _)
  simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1), smul_eq_mul, ite_true] at hconv
  have h2 : ((|a| + |b|) / 2) ^ q ≤ (|a| ^ q + |b| ^ q) / 2 := by
    have hlhs : (|a| + |b|) / 2 = 1 / 2 * |a| + 1 / 2 * |b| := by ring
    have hrhs : (|a| ^ q + |b| ^ q) / 2 = 1 / 2 * |a| ^ q + 1 / 2 * |b| ^ q := by ring
    rw [hlhs, hrhs]; exact hconv
  exact h1.trans h2

private lemma rpow_sub_midpoint_rpow_ge_subcase {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    (q * (q - 1) / 8) * (1 - v) ^ 2 ≤ (1 + v ^ q) / 2 - ((1 + v) / 2) ^ q := by
  set c : ℝ := q * (q - 1) / 8
  let h : ℝ → ℝ := fun t ↦ (1 + t ^ q) / 2 - ((1 + t) / 2) ^ q - c * (1 - t) ^ 2
  suffices hh : 0 ≤ h v by exact sub_nonneg.mp hh
  rcases eq_or_lt_of_le hv1 with rfl | hv_lt1
  · simp [h]
  have hderiv : ∀ t ∈ Ico v 1, HasDerivAt h
      ((q / 2) * (t ^ (q - 1) - ((1 + t) / 2) ^ (q - 1)) + 2 * c * (1 - t)) t := by
    intro t ⟨hvt, _⟩
    have ht0 : 0 < t := hv0.trans_le hvt
    have ht_mid : 0 < (1 + t) / 2 := by linarith
    have d1 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ q) / 2) ((q / 2) * t ^ (q - 1)) t := by
      have d1' := ((hasDerivAt_const t (1 : ℝ)).add
        (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht0.ne'))).div_const 2
      have h_eq : (0 + q * t ^ (q - 1)) / 2 = (q / 2) * t ^ (q - 1) := by ring
      rwa [h_eq] at d1'
    have d2 : HasDerivAt (fun s : ℝ ↦ ((1 + s) / 2) ^ q)
        ((q / 2) * ((1 + t) / 2) ^ (q - 1)) t := by
      have dinner : HasDerivAt (fun s : ℝ ↦ (1 + s) / 2) (1 / 2) t := by
        have dinner' := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div_const 2
        have h_eq : (0 + (1 : ℝ)) / 2 = 1 / 2 := by ring
        rwa [h_eq] at dinner'
      have douter : HasDerivAt (fun u : ℝ ↦ u ^ q)
          (q * ((1 + t) / 2) ^ (q - 1)) ((1 + t) / 2) :=
        Real.hasDerivAt_rpow_const (p := q) (Or.inl ht_mid.ne')
      have dcomp := douter.comp t dinner
      have h_eq : q * ((1 + t) / 2) ^ (q - 1) * (1 / 2) =
          (q / 2) * ((1 + t) / 2) ^ (q - 1) := by ring
      rwa [h_eq] at dcomp
    have d3 : HasDerivAt (fun s : ℝ ↦ c * (1 - s) ^ 2) (-(2 * c * (1 - t))) t := by
      have dinner : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        have d' := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have h01 : (0 : ℝ) - 1 = -1 := by norm_num
        rwa [h01] at d'
      convert (dinner.mul dinner).const_mul c using 1
      · funext s; simp only [Pi.mul_apply]; ring
      · ring
    have h_eq_all : (q / 2) * t ^ (q - 1) - (q / 2) * ((1 + t) / 2) ^ (q - 1) -
        (-(2 * c * (1 - t))) =
        (q / 2) * (t ^ (q - 1) - ((1 + t) / 2) ^ (q - 1)) + 2 * c * (1 - t) := by ring
    exact h_eq_all ▸ (d1.sub d2).sub d3
  have hderiv_nonpos : ∀ t ∈ Ioo v 1,
      (q / 2) * (t ^ (q - 1) - ((1 + t) / 2) ^ (q - 1)) + 2 * c * (1 - t) ≤ 0 := by
    intro t ⟨hvt, ht1⟩
    have ht0 : 0 < t := hv0.trans hvt
    have hlt_mid : t < (1 + t) / 2 := by linarith
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (q - 1)) (Icc t ((1 + t) / 2)) :=
      fun s hs ↦ (Real.continuousAt_rpow_const s (q - 1)
        (Or.inl (ht0.trans_le hs.1).ne')).continuousWithinAt
    have hdif : ∀ s ∈ Ioo t ((1 + t) / 2),
        HasDerivAt (fun u : ℝ ↦ u ^ (q - 1)) ((q - 1) * s ^ ((q - 1) - 1)) s :=
      fun s hs ↦ Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl (ht0.trans hs.1).ne')
    obtain ⟨ξ, ⟨hξt, hξmid⟩, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun u : ℝ ↦ u ^ (q - 1)) (fun s ↦ (q - 1) * s ^ ((q - 1) - 1)) hlt_mid hcont hdif
    have hξ_pow : 1 ≤ ξ ^ ((q - 1) - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (ht0.trans hξt) (hξmid.le.trans (by linarith))
        (by linarith)
    have hdiff_ge : (q - 1) * ((1 - t) / 2) ≤ ((1 + t) / 2) ^ (q - 1) - t ^ (q - 1) := by
      have hsub_pos : 0 < (1 + t) / 2 - t := by linarith
      have hslope_mul := (eq_div_iff hsub_pos.ne').mp hslope
      have h1 : (q - 1) ≤ (q - 1) * ξ ^ ((q - 1) - 1) :=
        le_mul_of_one_le_right (sub_nonneg.mpr hq1.le) hξ_pow
      calc (q - 1) * ((1 - t) / 2)
          ≤ ((q - 1) * ξ ^ ((q - 1) - 1)) * ((1 - t) / 2) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = ((q - 1) * ξ ^ ((q - 1) - 1)) * ((1 + t) / 2 - t) := by ring
        _ = ((1 + t) / 2) ^ (q - 1) - t ^ (q - 1) := hslope_mul
    have hq0 : 0 < q := zero_lt_one.trans hq1
    dsimp only [c]; nlinarith
  have hcont_h : ContinuousOn h (Icc v 1) := by
    intro t ⟨hvt, _⟩
    have ht0 : 0 < t := hv0.trans_le hvt
    have hmid0 : 0 < (1 + t) / 2 := by linarith
    refine ((((continuousAt_const.add
      (Real.continuousAt_rpow_const t q (Or.inl ht0.ne'))).div_const 2).sub
      (ContinuousAt.comp (Real.continuousAt_rpow_const ((1 + t) / 2) q (Or.inl hmid0.ne'))
        ((continuousAt_const.add continuousAt_id).div_const 2))).sub
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))).continuousWithinAt
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope h
    (fun t ↦ (q / 2) * (t ^ (q - 1) - ((1 + t) / 2) ^ (q - 1)) + 2 * c * (1 - t))
    hv_lt1 hcont_h (fun t ht ↦ hderiv t (Ioo_subset_Ico_self ht))
  have h1v : 0 < 1 - v := sub_pos.mpr hv_lt1
  have hle0 : (h 1 - h v) / (1 - v) ≤ 0 := hmvt ▸ hderiv_nonpos ξ hξ
  have hnum : h 1 - h v ≤ 0 := by
    simpa [h1v.ne'] using mul_nonpos_of_nonpos_of_nonneg hle0 h1v.le
  have hh1 : h 1 = 0 := by simp [h]
  linarith

private lemma rpow_midpoint_add_mul_le_gap {p_min κ γ q : ℝ} (hp_min1 : 1 < p_min)
    (hγ0 : 0 < γ) (hκ2 : 2 * κ ≤ (1 - (2 : ℝ) ^ (1 - p_min)) / 2)
    (hκ3 : 2 * κ ≤ (p_min * (p_min - 1) / 8) * γ ^ 2)
    (hq : p_min ≤ q) (hq1 : 1 < q) (hq_lt2 : q < 2) :
    ∀ a b : ℝ, γ * max |a| |b| ≤ |a - b| →
      2 * κ * (max |a| |b|) ^ q ≤ (|a| ^ q + |b| ^ q) / 2 - |(a + b) / 2| ^ q := by
  intro a b hsep
  wlog hab : |b| ≤ |a| generalizing a b
  · have hsep' : γ * max |b| |a| ≤ |b - a| := by rwa [max_comm, abs_sub_comm]
    have hres := this b a hsep' (le_of_not_ge hab)
    have hmax_c : max |a| |b| = max |b| |a| := max_comm _ _
    have hadd_c1 : |a| ^ q + |b| ^ q = |b| ^ q + |a| ^ q := add_comm _ _
    have hadd_c2 : a + b = b + a := add_comm _ _
    rw [hmax_c, hadd_c1, hadd_c2]
    exact hres
  have hp_min0 : 0 < p_min := zero_lt_one.trans hp_min1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := abs_eq_zero.mp (le_antisymm (by simpa [ha0] using hab) (abs_nonneg b))
    rw [ha0, hb0]; simp [hq0.ne']
  wlog ha_pos : 0 < a generalizing a b
  · have hneg_a : 0 < -a := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp ha_pos) ha0)
    have hsep' : γ * max |-a| |-b| ≤ |-a - -b| := by
      simpa only [abs_neg, neg_sub_neg, abs_sub_comm] using hsep
    have hres := this (-a) (-b) hsep' (by simpa only [abs_neg] using hab)
      (neg_ne_zero.mpr ha0) hneg_a
    have hneg_add : |(-a + -b) / 2| = |(a + b) / 2| := by
      have h_eq : (-a + -b) / 2 = -((a + b) / 2) := by ring
      rw [h_eq, abs_neg]
    simpa only [abs_neg, hneg_add] using hres
  have hMa : max |a| |b| = a := by rw [max_eq_left hab, abs_of_pos ha_pos]
  set v : ℝ := b / a
  have hv_abs : |v| ≤ 1 := by
    rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]; simpa [abs_of_pos ha_pos] using hab
  have hv_sep : γ ≤ 1 - v := by
    have h1 : γ * a ≤ |a - b| := by
      calc γ * a = γ * max |a| |b| := by rw [hMa]
        _ ≤ |a - b| := hsep
    have hab2 : b ≤ a := (le_abs_self b).trans (hab.trans_eq (abs_of_pos ha_pos))
    rw [abs_of_nonneg (sub_nonneg.mpr hab2)] at h1
    rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ ha_pos]
    have hmul : (γ + v) * a = γ * a + b := by
      dsimp only [v]; rw [add_mul, div_mul_cancel₀ _ ha_pos.ne']
    linarith
  have hv1 : v ≤ 1 - γ := by linarith
  have hscale_gap : (|a| ^ q + |b| ^ q) / 2 - |(a + b) / 2| ^ q =
      a ^ q * ((1 + |v| ^ q) / 2 - |(1 + v) / 2| ^ q) := by
    have hb_eq : b = a * v := (mul_div_cancel₀ b ha_pos.ne').symm
    rw [abs_of_pos ha_pos]
    conv_lhs => rw [hb_eq, abs_mul, abs_of_pos ha_pos, Real.mul_rpow ha_pos.le (abs_nonneg v)]
    have hsum_eq : (a + a * v) / 2 = a * ((1 + v) / 2) := by ring
    rw [hsum_eq, abs_mul, abs_of_pos ha_pos, Real.mul_rpow ha_pos.le (abs_nonneg _)]; ring
  rw [hscale_gap, hMa]
  have h_pt_rhs : 2 * κ ≤ (1 + |v| ^ q) / 2 - |(1 + v) / 2| ^ q := by
    rcases le_or_gt v 0 with hv_le0 | hv_gt0
    · have hmid_nn : 0 ≤ (1 + v) / 2 := by linarith [(abs_le.mp hv_abs).1]
      have hmid_pow : |(1 + v) / 2| ^ q ≤ (1 / 2 : ℝ) ^ q := by
        rw [abs_of_nonneg hmid_nn]; exact Real.rpow_le_rpow hmid_nn (by linarith) hq0.le
      have h2pow_q : (1 / 2 : ℝ) ^ q ≤ 1 / 2 * (2 : ℝ) ^ (1 - p_min) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        have h1 : (2 : ℝ) ^ (-q) ≤ (2 : ℝ) ^ (-p_min) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hq)
        have h2 : (2 : ℝ) ^ (-p_min) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (1 - p_min) := by
          rw [Real.rpow_sub zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two]; ring
        exact (h1.trans_eq h2).trans_eq (by ring)
      have hvq_nn : 0 ≤ |v| ^ q := Real.rpow_nonneg (abs_nonneg _) _
      linarith
    · have hv_le1 : v ≤ 1 := hv1.trans (sub_le_self 1 hγ0.le)
      have hmid_nn : 0 ≤ (1 + v) / 2 := by linarith
      have h_sub := rpow_sub_midpoint_rpow_ge_subcase hq1 hq_lt2 hv_gt0 hv_le1
      rw [abs_of_pos hv_gt0, abs_of_nonneg hmid_nn]
      have h_quad : (p_min * (p_min - 1) / 8) * γ ^ 2 ≤ (q * (q - 1) / 8) * (1 - v) ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
          (sq_le_sq' (by linarith) hv_sep) (sq_nonneg γ)
          (div_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hq1.le)) (by norm_num))
      linarith
  have h_lhs : 2 * κ * a ^ q = a ^ q * (2 * κ) := by ring
  rw [h_lhs]
  exact mul_le_mul_of_nonneg_left h_pt_rhs (Real.rpow_nonneg ha_pos.le q)

/-- Quantitative pointwise Clarkson inequality: for `1 < p_min ≤ q` and `0 < γ`,
there exists `κ > 0` depending only on `p_min` and `γ` such that
`|(a + b) / 2| ^ q + κ * |(a - b) / 2| ^ q ≤ (|a| ^ q + |b| ^ q) / 2` whenever
`γ * max |a| |b| ≤ |a - b|`. -/
lemma rpow_midpoint_add_mul_le {p_min : ℝ} (hp_min1 : 1 < p_min)
    {γ : ℝ} (hγ0 : 0 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {q : ℝ}, p_min ≤ q → ∀ a b : ℝ,
      γ * max |a| |b| ≤ |a - b| →
      |(a + b) / 2| ^ q + κ * |(a - b) / 2| ^ q ≤ (|a| ^ q + |b| ^ q) / 2 := by
  set a₁ : ℝ := (1 - (2 : ℝ) ^ (1 - p_min)) / 4
  set a₂ : ℝ := (p_min * (p_min - 1) / 16) * γ ^ 2
  set κ : ℝ := min (1 / 4) (min a₁ a₂)
  have hp_min0 : 0 < p_min := zero_lt_one.trans hp_min1
  have h2pow : (2 : ℝ) ^ (1 - p_min) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hp_min1)
  have ha₁0 : 0 < a₁ := by dsimp only [a₁]; linarith
  have ha₂0 : 0 < a₂ :=
    mul_pos (div_pos (mul_pos hp_min0 (sub_pos.mpr hp_min1)) (by norm_num))
      (sq_pos_of_pos hγ0)
  have hκ0 : 0 < κ := lt_min (by norm_num) (lt_min ha₁0 ha₂0)
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hκ12 : κ ≤ min a₁ a₂ := min_le_right _ _
  have hκ2 : 2 * κ ≤ (1 - (2 : ℝ) ^ (1 - p_min)) / 2 := by
    have h1 : κ ≤ a₁ := hκ12.trans (min_le_left a₁ a₂)
    dsimp only [a₁] at h1; linarith
  have hκ3 : 2 * κ ≤ (p_min * (p_min - 1) / 8) * γ ^ 2 := by
    have h1 : κ ≤ a₂ := hκ12.trans (min_le_right a₁ a₂)
    dsimp only [a₂] at h1; linarith
  refine ⟨κ, hκ0, fun {q} hq a b hsep ↦ ?_⟩
  rcases le_or_gt 2 q with hq2 | hq_lt2
  · have hclark := TauCeti.norm_add_rpow_add_norm_sub_rpow_le hq2 a b
    have hdiv : |a + b| ^ q / (2 : ℝ) ^ q + |a - b| ^ q / (2 : ℝ) ^ q ≤
        (2 ^ (q - 1) * (|a| ^ q + |b| ^ q)) / (2 : ℝ) ^ q := by
      simpa only [Real.norm_eq_abs, add_div] using
        div_le_div_of_nonneg_right hclark (Real.rpow_nonneg zero_le_two q)
    have h_eq1 : |(a + b) / 2| ^ q = |a + b| ^ q / (2 : ℝ) ^ q := by
      rw [abs_div, abs_two, Real.div_rpow (abs_nonneg _) zero_le_two]
    have h_eq2 : |(a - b) / 2| ^ q = |a - b| ^ q / (2 : ℝ) ^ q := by
      rw [abs_div, abs_two, Real.div_rpow (abs_nonneg _) zero_le_two]
    have h_eq3 : (2 ^ (q - 1) * (|a| ^ q + |b| ^ q)) / (2 : ℝ) ^ q =
        (|a| ^ q + |b| ^ q) / 2 := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
      have h2q0 : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two q).ne'
      field_simp [h2q0]
    rw [← h_eq1, ← h_eq2, h_eq3] at hdiv
    have hκ_sub : κ * |(a - b) / 2| ^ q ≤ |(a - b) / 2| ^ q :=
      mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hκ1
    linarith
  · have hq1 : 1 < q := hp_min1.trans_le hq
    have hq0 : 0 < q := zero_lt_one.trans hq1
    have h_gap := rpow_midpoint_add_mul_le_gap hp_min1 hγ0 hκ2 hκ3 hq hq1 hq_lt2 a b hsep
    have hdiff_le : |(a - b) / 2| ^ q ≤ (|a| ^ q + |b| ^ q) / 2 := by
      simpa [sub_eq_add_neg, abs_neg] using rpow_midpoint_le_arith_mean hq1.le a (-b)
    have h_avg_le_max : (|a| ^ q + |b| ^ q) / 2 ≤ (max |a| |b|) ^ q := by
      have ha_le : |a| ^ q ≤ (max |a| |b|) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) hq0.le
      have hb_le : |b| ^ q ≤ (max |a| |b|) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) hq0.le
      linarith
    have h1 : κ * |(a - b) / 2| ^ q ≤ κ * (max |a| |b|) ^ q :=
      mul_le_mul_of_nonneg_left (hdiff_le.trans h_avg_le_max) hκ0.le
    have h2 : κ * (max |a| |b|) ^ q ≤ 2 * κ * (max |a| |b|) ^ q :=
      mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (le_max_of_le_left (abs_nonneg _)) _)
    linarith

/-- Midpoint identity in `ℝ≥0∞` for non-negative real numbers. -/
lemma ennreal_ofReal_midpoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal ((a + b) / 2) = (ENNReal.ofReal a + ENNReal.ofReal b) * (2 : ℝ≥0∞)⁻¹ := by
  have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by simp
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (add_nonneg ha hb), ENNReal.ofReal_add ha hb,
    ← one_div, h2]

/-- Integrated Clarkson midpoint inequality on `E ∩ B` for variable exponents `p`. -/
lemma lintegral_midpoint_add_mul_le {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hp : IsDomExponent E p) {p_min κ : ℝ} (hp_min1 : 1 ≤ p_min) (hκ0 : 0 < κ)
    {f₀ g₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₀ : Measurable f₀) (hg₀ : Measurable g₀)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hp_min_ae : ∀ᵐ x ∂(volume.restrict E), p_min ≤ (p x).toReal)
    (h_pt_sep : ∀ {q : ℝ}, p_min ≤ q → ∀ a b : ℝ,
      ∀ x ∈ B, f₀ x = a → g₀ x = b →
      |(a + b) / 2| ^ q + κ * |(a - b) / 2| ^ q ≤ (|a| ^ q + |b| ^ q) / 2)
    (hmod_f : (∫⁻ x in E, ENNReal.ofReal |f₀ x| ^ (p x).toReal) ≤ 1)
    (hmod_g : (∫⁻ x in E, ENNReal.ofReal |g₀ x| ^ (p x).toReal) ≤ 1) :
    (∫⁻ x in E, ENNReal.ofReal |(f₀ x + g₀ x) / 2| ^ (p x).toReal) +
      ENNReal.ofReal κ *
        (∫⁻ x in E ∩ B, ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal) ≤ 1 := by
  have hF_meas : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ, Measurable h →
      AEMeasurable (fun x ↦ ENNReal.ofReal |h x| ^ (p x).toReal) (volume.restrict E) :=
    fun h hh ↦
      (ENNReal.measurable_ofReal.comp_aemeasurable hh.aestronglyMeasurable.norm.aemeasurable).pow
        hp.1.ennreal_toReal
  have h_split : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      (∫⁻ x in E, F x) = (∫⁻ x in E ∩ B, F x) + ∫⁻ x in E \ B, F x := fun F ↦ by
    rw [← lintegral_add_compl _ hB, Measure.restrict_restrict hB, Set.inter_comm B E,
      Measure.restrict_restrict hB.compl, Set.sdiff_eq, Set.inter_comm Bᶜ E]
  have hB_pt :
      (∫⁻ x in E ∩ B,
          ENNReal.ofReal |(f₀ x + g₀ x) / 2| ^ (p x).toReal +
            ENNReal.ofReal κ * ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal) ≤
        ∫⁻ x in E ∩ B,
          (ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) *
            (2 : ℝ≥0∞)⁻¹ := by
    refine lintegral_mono_ae ?_
    filter_upwards
      [hp_min_ae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
        ae_restrict_mem hB |>.filter_mono
          (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))] with x hqx hxB
    have hq0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have hpt := h_pt_sep hqx (f₀ x) (g₀ x) x hxB rfl rfl
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
      ← ENNReal.ofReal_mul hκ0.le, ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg hκ0.le (Real.rpow_nonneg (abs_nonneg _) _)),
      ← ennreal_ofReal_midpoint (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hpt
  have hA_pt :
      (∫⁻ x in E \ B, ENNReal.ofReal |(f₀ x + g₀ x) / 2| ^ (p x).toReal) ≤
        ∫⁻ x in E \ B,
          (ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) *
            (2 : ℝ≥0∞)⁻¹ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hp_min_ae.filter_mono (ae_mono (Measure.restrict_mono sdiff_subset le_rfl))]
      with x hqx
    have hq0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have hpt := rpow_midpoint_le_arith_mean (hp_min1.trans hqx) (f₀ x) (g₀ x)
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
      ← ennreal_ofReal_midpoint (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hpt
  have hB_add_meas : AEMeasurable (fun x ↦ ENNReal.ofReal |(f₀ x + g₀ x) / 2| ^ (p x).toReal)
      (volume.restrict (E ∩ B)) :=
    (hF_meas _ ((hf₀.add hg₀).div_const 2)).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  have hB_sub_meas : AEMeasurable (fun x ↦ ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal)
      (volume.restrict (E ∩ B)) :=
    (hF_meas _ ((hf₀.sub hg₀).div_const 2)).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  rw [lintegral_add_left' hB_add_meas _, lintegral_const_mul'' _ hB_sub_meas] at hB_pt
  have h_total_rhs :
      (∫⁻ x in E ∩ B,
          (ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) *
            (2 : ℝ≥0∞)⁻¹) +
        (∫⁻ x in E \ B,
          (ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) *
            (2 : ℝ≥0∞)⁻¹) ≤ 1 := by
    rw [← h_split]
    have h_fn1 : ∀ x,
        (ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) *
          (2 : ℝ≥0∞)⁻¹ =
          ((fun y ↦ ENNReal.ofReal |f₀ y| ^ (p y).toReal) +
            fun y ↦ ENNReal.ofReal |g₀ y| ^ (p y).toReal) x * (2 : ℝ≥0∞)⁻¹ := fun _ ↦ rfl
    simp_rw [h_fn1]
    rw [lintegral_mul_const'' _ ((hF_meas f₀ hf₀).add (hF_meas g₀ hg₀))]
    have h_fn2 : ∀ x,
        ((fun y ↦ ENNReal.ofReal |f₀ y| ^ (p y).toReal) +
          fun y ↦ ENNReal.ofReal |g₀ y| ^ (p y).toReal) x =
        ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal := fun _ ↦ rfl
    simp_rw [h_fn2]
    rw [lintegral_add_left' (hF_meas f₀ hf₀) _]
    have h_sum_le2 : (∫⁻ x in E, ENNReal.ofReal |f₀ x| ^ (p x).toReal) +
        (∫⁻ x in E, ENNReal.ofReal |g₀ x| ^ (p x).toReal) ≤ 2 :=
      (add_le_add hmod_f hmod_g).trans_eq one_add_one_eq_two
    calc ((∫⁻ x in E, ENNReal.ofReal |f₀ x| ^ (p x).toReal) +
            (∫⁻ x in E, ENNReal.ofReal |g₀ x| ^ (p x).toReal)) * (2 : ℝ≥0∞)⁻¹
        ≤ 2 * (2 : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_right h_sum_le2 (by positivity)
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top
  rw [h_split]
  calc ((∫⁻ x in E ∩ B, ENNReal.ofReal |(f₀ x + g₀ x) / 2| ^ (p x).toReal) +
          (∫⁻ x in E \ B, ENNReal.ofReal |(f₀ x + g₀ x) / 2| ^ (p x).toReal)) +
        ENNReal.ofReal κ *
          (∫⁻ x in E ∩ B, ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal)
      = ((∫⁻ x in E ∩ B, ENNReal.ofReal |(f₀ x + g₀ x) / 2| ^ (p x).toReal) +
          ENNReal.ofReal κ * (∫⁻ x in E ∩ B,
            ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal)) +
        (∫⁻ x in E \ B, ENNReal.ofReal |(f₀ x + g₀ x) / 2| ^ (p x).toReal) := by abel
    _ ≤ _ := (add_le_add hB_pt hA_pt).trans h_total_rhs

end MeasureTheory.VariableLebesgue
