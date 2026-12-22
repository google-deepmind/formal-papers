module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import Mathlib.MeasureTheory.Function.Floor

/-!
# One-Sided Hardy–Littlewood–Karamata Power-Series Tauberian Theorem

Building on `PaperLib.Analysis.Asymptotics.RegularVariation`,
`PaperLib.Analysis.Asymptotics.Tauberian.Abelian`, and
`PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood`, this module establishes:

1. **Discrete Abelian power-series theorem for regularly varying sequences**: for a Borel measurable
   slowly varying function $L$ and $\rho > 0$, the power series
   $\sum_{n=1}^\infty n^{\rho - 1} L(n) r^n$ converges absolutely for $|r| < 1$ and satisfies
   $(\sum_{n=1}^\infty n^{\rho - 1} L(n) r^n) /
   ((1 - r)^{-\rho} L((1 - r)^{-1})) \to \Gamma(\rho)$ as $r \to 1^-$.
2. **One-sided Hardy–Littlewood–Karamata power-series Tauberian theorems**: relaxing $a_n \ge 0$
   of `PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood` to $a_n \le C n^{\rho - 1} L(n)$
   or $-C n^{\rho - 1} L(n) \le a_n$ for $\rho > 0$ (Korevaar, Chapter I, Theorem 7.4), both for
   `Finset.range` and `Finset.Iic` partial sums, plus asymptotic-equivalence forms when $A > 0$.
3. **Constant-$L$ power-law corollaries** ($L \equiv 1$).
4. **Non-vacuity and sharpness witnesses**: an infinitely often sign-changing sequence at
   $\rho = 1/2$ realizing the limit $\Gamma(1/2) / \Gamma(3/2) = 2$, and the sharpness
   counterexample $a_n = (-1)^n (n + 1)$ at $\rho = 1$.

## Main declarations

- `Asymptotics.IsSlowlyVarying.summable_powerSeries_rpow_sub_one`,
  `Asymptotics.IsSlowlyVarying.tendsto_powerSeries_rpow_sub_one_div`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_powerSeries_rpow_sub_one`,
  `Asymptotics.summable_powerSeries_rpow_sub_one`,
  `Asymptotics.tendsto_powerSeries_rpow_sub_one`,
  `Asymptotics.isEquivalent_powerSeries_rpow_sub_one`: discrete Abelian theorem for
  $n^{\rho - 1} L(n)$ and $n^{\rho - 1}$.
- `Asymptotics.IsSlowlyVarying.tendsto_sum_range_div_of_tendsto_powerSeries_le`,
  `Asymptotics.IsSlowlyVarying.tendsto_sum_range_div_of_tendsto_powerSeries_ge`,
  `Asymptotics.IsSlowlyVarying.tendsto_sum_Iic_div_of_tendsto_powerSeries_le`,
  `Asymptotics.IsSlowlyVarying.tendsto_sum_Iic_div_of_tendsto_powerSeries_ge`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_sum_range_of_isEquivalent_powerSeries_le`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_sum_range_of_isEquivalent_powerSeries_ge`:
  one-sided Hardy–Littlewood–Karamata power-series Tauberian theorems for slowly varying $L$.
- `Asymptotics.tendsto_sum_range_div_rpow_of_tendsto_powerSeries_le`,
  `Asymptotics.tendsto_sum_range_div_rpow_of_tendsto_powerSeries_ge`,
  `Asymptotics.tendsto_sum_Iic_div_rpow_of_tendsto_powerSeries_le`,
  `Asymptotics.tendsto_sum_Iic_div_rpow_of_tendsto_powerSeries_ge`,
  `Asymptotics.isEquivalent_sum_range_of_isEquivalent_powerSeries_rpow_le`,
  `Asymptotics.isEquivalent_sum_range_of_isEquivalent_powerSeries_rpow_ge`:
  constant-$L$ power-series Tauberian corollaries.
- `Asymptotics.exists_signChanging_oneSided_powerSeries_tauberian`,
  `Asymptotics.hasSum_neg_one_pow_mul_add_one_mul_pow`,
  `Asymptotics.tendsto_tsum_neg_one_pow_mul_add_one_div`,
  `Asymptotics.not_exists_tendsto_sum_range_neg_one_pow_mul_add_one`,
  `Asymptotics.not_exists_oneSided_bound_neg_one_pow_mul_add_one`:
  non-vacuity and sharpness witnesses.

## References

* Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*,
  arXiv:2410.10334 (2024) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### Auxiliary Helpers -/

private lemma isEquivalent_of_tendsto_div_const {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) :
    f ~[l] (fun x ↦ c * g x) := by
  refine isEquivalent_of_tendsto_one ?_
  have h1 := h.div_const c
  rw [div_self hc] at h1
  exact h1.congr fun x ↦ by dsimp only [Pi.div_apply]; rw [div_div, mul_comm (g x) c]

private lemma tendsto_div_of_isEquivalent_const_mul {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    {c : ℝ} (hc : c ≠ 0) (hg : ∀ᶠ x in l, g x ≠ 0)
    (heq : f ~[l] (fun x ↦ c * g x)) :
    Tendsto (fun x ↦ f x / g x) l (𝓝 c) := by
  have h1 := ((isEquivalent_iff_tendsto_one (hg.mono fun _ hx ↦ mul_ne_zero hc hx)).mp
    heq).const_mul c
  rw [mul_one] at h1
  exact h1.congr fun x ↦ by dsimp only [Pi.div_apply]; field_simp [hc]

private lemma tendsto_one_sub_inv_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun r (hr : r < 1) ↦ sub_pos.mpr hr))
  have h0 : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝[<] 1) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (continuous_id.tendsto 1 |>.mono_left nhdsWithin_le_nhds)
  rwa [sub_self] at h0

private lemma IsSlowlyVarying.eventually_one_sub_denom_ne_zero {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (ρ : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (1 - r) ^ (-ρ) * L (1 - r)⁻¹ ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,
    tendsto_one_sub_inv_nhdsLT_one.eventually hL.eventually_ne_zero]
    with r (hr : r < 1) hLr
  exact mul_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr hr) (-ρ)).ne' hLr

private lemma IsSlowlyVarying.tendsto_one_sub_rpow_mul_nhdsLT_one {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ ↦ (1 - r) ^ (-ρ) * L (1 - r)⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
  refine ((hL.tendsto_rpow_mul_atTop hmeas hρ).comp tendsto_one_sub_inv_nhdsLT_one).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow h1r.le, ← Real.rpow_neg h1r.le]

private lemma IsSlowlyVarying.tendsto_finset_sum_div_nhdsLT_one {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ : ℝ} (hρ : 0 < ρ)
    (c : ℕ → ℝ) (M₀ : ℕ) :
    Tendsto (fun r : ℝ ↦
      (∑ n ∈ Finset.range M₀, c n * r ^ n) / ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h_num : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range M₀, c n * r ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.range M₀, c n * (1 : ℝ) ^ n)) :=
    (tendsto_finsetSum (Finset.range M₀) fun n _ ↦
      (tendsto_const_nhds (x := c n)).mul
        ((continuous_id.pow n).tendsto (1 : ℝ))).mono_left nhdsWithin_le_nhds
  exact h_num.div_atTop (hL.tendsto_one_sub_rpow_mul_nhdsLT_one hmeas hρ)

private lemma Ioo_mem_nhdsLT_one : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
  mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩

private lemma summable_ite_lt_mul_pow (c : ℕ → ℝ) (M₀ : ℕ) (r : ℝ) :
    Summable (fun n ↦ (if n < M₀ then c n else 0) * r ^ n) :=
  summable_of_ne_finset_zero (s := Finset.range M₀) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; rw [ite_eq_right (not_lt.mpr hn), zero_mul]

private lemma tsum_ite_lt_mul_pow (c : ℕ → ℝ) (M₀ : ℕ) (r : ℝ) :
    ∑' n : ℕ, (if n < M₀ then c n else 0) * r ^ n = ∑ n ∈ Finset.range M₀, c n * r ^ n := by
  rw [tsum_eq_sum (s := Finset.range M₀) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; rw [ite_eq_right (not_lt.mpr hn), zero_mul]]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [Finset.mem_range] at hn; rw [ite_eq_left hn]

private lemma IsSlowlyVarying.tendsto_const_div_nat_rpow_mul_atTop {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ) :
    Tendsto (fun N : ℕ ↦ C / ((N : ℝ) ^ ρ * L N)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((hL.tendsto_rpow_mul_atTop hmeas hρ).comp tendsto_natCast_atTop_atTop)

private lemma stepSeq_locallyIntegrableOn {a : ℕ → ℝ} :
    LocallyIntegrableOn (fun t : ℝ ↦ a ⌊t⌋₊) (Ici 0) volume := by
  have hmeas : Measurable (fun t : ℝ ↦ a ⌊t⌋₊) :=
    (measurable_of_countable a).comp Nat.measurable_floor
  refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr fun K _ hK ↦ ?_
  obtain ⟨B, hB⟩ := hK.bddAbove
  refine (integrableOn_const (C := ∑ k ∈ Finset.range (⌊max B 0⌋₊ + 1), |a k|)
    (hs := hK.measure_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (a k)) (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.floor_mono ((hB ht).trans (le_max_left B 0)))))

private lemma intervalIntegral_exp_neg_mul {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Real.exp (-s * t) =
      ((1 - Real.exp (-s)) / s) * (Real.exp (-s)) ^ n := by
  have hderiv : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x ↦ -Real.exp (-s * x) / s) (Real.exp (-s * t)) t := fun t _ ↦
    (((hasDerivAt_id' t).const_mul (-s)).exp.neg.div_const s).congr_deriv (by field_simp [hs.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).rexp.intervalIntegrable _ _), ← Real.exp_natCast_mul,
    show Real.exp (-s * ((n + 1 : ℕ) : ℝ)) = Real.exp (n * -s) * Real.exp (-s) by
      rw [← Real.exp_add]; congr 1; push_cast; ring,
    show Real.exp (-s * (n : ℝ)) = Real.exp (n * -s) by congr 1; ring]
  field_simp [hs.ne']; ring

private lemma stepSeq_laplace_of_abs_summable {a : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
    (h_abs_summ : Summable (fun n : ℕ ↦ |a n| * (Real.exp (-s)) ^ n)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * a ⌊t⌋₊) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * a ⌊t⌋₊ =
        ((1 - Real.exp (-s)) / s) * ∑' n : ℕ, a n * (Real.exp (-s)) ^ n := by
  let r : ℝ := Real.exp (-s)
  let S : ℕ → Set ℝ := fun n ↦ Ico (n : ℝ) ((n + 1 : ℕ) : ℝ)
  have h_iUnion : Ici (0 : ℝ) = ⋃ n : ℕ, S n := by
    ext x; simp only [S, mem_Ici, mem_iUnion, mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋₊, Nat.floor_le hx, by exact_mod_cast Nat.lt_floor_add_one x⟩,
      fun ⟨n, hn, _⟩ ↦ (Nat.cast_nonneg n).trans hn⟩
  have hS_disj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hlt
      linarith [hxi.2, hxj.1]
    · have : ((j + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hgt
      linarith [hxj.2, hxi.1]
  have h_piece_int : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * a ⌊t⌋₊)
      (S n) volume := fun n ↦ by
    have hf_int := (stepSeq_locallyIntegrableOn (a := a).integrableOn_compact_subset
      (fun x (hx : x ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) ↦ (Nat.cast_nonneg n).trans hx.1)
      isCompact_Icc).mono_set Ico_subset_Icc_self
    refine hf_int.norm.mono' (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
      ((measurable_of_countable a).comp Nat.measurable_floor).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [(Nat.cast_nonneg n).trans ht.1]))
  have h_piece_exp (n : ℕ) : ∫ t in S n, Real.exp (-s * t) = ((1 - r) / s) * r ^ n := by
    rw [show S n = Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) from rfl, integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by exact_mod_cast n.le_succ),
      intervalIntegral_exp_neg_mul hs n]
  have h_piece_val : ∀ n : ℕ, ∫ t in S n, Real.exp (-s * t) * a ⌊t⌋₊ =
      ((1 - r) / s) * (a n * r ^ n) := fun n ↦ by
    rw [show ∫ t in S n, Real.exp (-s * t) * a ⌊t⌋₊ = a n * ∫ t in S n, Real.exp (-s * t) by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
        rw [(Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ht.1)).mpr ⟨ht.1, by exact_mod_cast ht.2⟩,
          mul_comm], h_piece_exp n]; ring
  have h_norm_summ : Summable (fun n : ℕ ↦ ∫ t in S n, ‖Real.exp (-s * t) * a ⌊t⌋₊‖) := by
    refine (h_abs_summ.mul_left ((1 - r) / s)).congr fun n ↦ ?_
    rw [show ∫ t in S n, ‖Real.exp (-s * t) * a ⌊t⌋₊‖ = |a n| * ∫ t in S n, Real.exp (-s * t) by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ht.1)).mpr ⟨ht.1, by exact_mod_cast ht.2⟩,
          mul_comm], h_piece_exp n]; ring
  have h_int_Ici : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * a ⌊t⌋₊) (Ici 0) volume :=
    h_iUnion ▸ integrableOn_iUnion_of_summable_integral_norm h_piece_int h_norm_summ
  exact ⟨h_int_Ici.mono_set Ioi_subset_Ici_self, by
    rw [← integral_Ici_eq_integral_Ioi, h_iUnion,
      (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hS_disj
        (h_iUnion ▸ h_int_Ici)).tsum_eq.symm, tsum_congr h_piece_val, tsum_mul_left]⟩

private lemma IsSlowlyVarying.tendsto_div_comp_of_tendsto_one {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {α : Type*} {l : Filter α}
    {f g : α → ℝ} (hg : Tendsto g l atTop)
    (hratio : Tendsto (fun x ↦ f x / g x) l (𝓝 1)) :
    Tendsto (fun x ↦ L (f x) / L (g x)) l (𝓝 1) := by
  have h_uct := hL.tendstoUniformlyOn_div hmeas (a := 1 / 2) (b := 2) (by norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_uct ε hε)
  have h_Icc : Icc (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hratio.eventually h_Icc, hg.eventually (eventually_ge_atTop (max 1 X))]
    with x hc_mem hg_ge
  have hg_pos : 0 < g x := zero_lt_one.trans_le ((le_max_left 1 X).trans hg_ge)
  have h_step := hX (g x) ((le_max_right 1 X).trans hg_ge) (f x / g x) hc_mem
  rwa [div_mul_cancel₀ _ hg_pos.ne', dist_comm] at h_step

private lemma IsSlowlyVarying.tendsto_sum_Iic_div_of_tendsto_sum_range_div {L : ℝ → ℝ}
    {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ B : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / ((N : ℝ) ^ ρ * L N))
      atTop (𝓝 B)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Iic N, a n) / ((N : ℝ) ^ ρ * L N)) atTop (𝓝 B) := by
  have h_ratio_nat : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    push_cast; field_simp [hN_pos.ne']
  have h_rpow_ratio : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) / N) ^ ρ) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using h_ratio_nat.rpow_const (Or.inl one_ne_zero)
  have h_L_ratio : Tendsto (fun N : ℕ ↦ L (N + 1 : ℕ) / L N) atTop (𝓝 1) :=
    hL.tendsto_div_comp_of_tendsto_one hmeas tendsto_natCast_atTop_atTop h_ratio_nat
  have h_prod := ((hlim.comp (tendsto_add_atTop_nat 1)).mul h_rpow_ratio).mul h_L_ratio
  rw [mul_one, mul_one] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hL.eventually_ne_zero,
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1)).eventually hL.eventually_ne_zero] with N hN hLN hLN1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hIic : Finset.Iic N = Finset.range (N + 1) := by
    ext k; simp [Finset.mem_Iic, Finset.mem_range]
  dsimp only [Function.comp_apply] at hLN1 ⊢
  rw [hIic, Real.div_rpow hN1_pos.le hN_pos.le]
  field_simp [(Real.rpow_pos_of_pos hN_pos ρ).ne', (Real.rpow_pos_of_pos hN1_pos ρ).ne',
    hLN, hLN1]

/-! ### 1. Discrete Abelian Power-Series Theorem for Regularly Varying Sequences -/

private lemma IsSlowlyVarying.summable_abs_powerSeries_rpow_sub_one {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) (ρ : ℝ) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ |(if n = 0 then 0 else (n : ℝ) ^ (ρ - 1) * L n) * r ^ n|) := by
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (ρ - 1) * L n
  obtain ⟨T₀, hT₀_pos, hpos_L, hpot_L⟩ := hL.exists_potter_bound hmeas one_lt_two zero_lt_one
  let N₁ : ℕ := max 1 ⌈T₀⌉₊
  let k : ℕ := ⌈max (ρ - 1) 0⌉₊
  have hk_ge : ρ - 1 ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  let C₀ : ℝ := 2 * L T₀ / T₀
  let M : ℝ := max C₀ (∑ n ∈ Finset.range N₁, |b n|)
  have hM_nonneg : 0 ≤ M :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (le_max_right _ _)
  have h_dom : Summable (fun n : ℕ ↦ M * ((n : ℝ) ^ (k + 1) * |r| ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one (k + 1) (r := |r|)
      (by rwa [Real.norm_eq_abs, abs_abs])).mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h_dom
  rw [abs_mul, abs_pow]
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg r) n)).trans_eq (mul_assoc _ _ _)
  rcases lt_or_ge n N₁ with hn_lt | hn_ge
  · have h_sum := (Finset.single_le_sum (fun m _ ↦ abs_nonneg (b m))
      (Finset.mem_range.mpr hn_lt)).trans (le_max_right C₀ _)
    have h_pow : (1 : ℝ) ≤ (n : ℝ) ^ (k + 1) := one_le_pow₀ hn_ge1
    exact h_sum.trans (le_mul_of_one_le_right hM_nonneg h_pow)
  · have hn_T₀ : T₀ ≤ (n : ℝ) :=
      (Nat.le_ceil T₀).trans (by exact_mod_cast (le_max_right 1 _).trans hn_ge)
    have hLn_pos : 0 < L n := hpos_L n hn_T₀
    have hLT₀_pos : 0 < L T₀ := hpos_L T₀ le_rfl
    have h_pot := hpot_L T₀ le_rfl (n : ℝ) hn_T₀
    rw [max_rpow_eq_of_one_le ((one_le_div hT₀_pos).mpr hn_T₀) zero_lt_one, Real.rpow_one] at h_pot
    have hLn_le : L n ≤ C₀ * (n : ℝ) := by
      have h1 := (div_le_iff₀ hLT₀_pos).mp h_pot
      dsimp only [C₀]; linarith [show 2 * ((n : ℝ) / T₀) * L T₀ = (2 * L T₀ / T₀) * n by ring]
    have hb_eq : |b n| = (n : ℝ) ^ (ρ - 1) * L n := by
      dsimp only [b]
      rw [ite_eq_right hn0, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos _) hLn_pos)]
    have h_rpow_le : (n : ℝ) ^ (ρ - 1) ≤ (n : ℝ) ^ k := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn_ge1 hk_ge
    calc |b n|
        = (n : ℝ) ^ (ρ - 1) * L n := hb_eq
      _ ≤ (n : ℝ) ^ k * (C₀ * (n : ℝ)) :=
          mul_le_mul h_rpow_le hLn_le hLn_pos.le (pow_nonneg hn_pos.le k)
      _ = C₀ * (n : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ M * (n : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hn_pos.le (k + 1))

/-- Absolute summability inside the unit disk for power series with coefficients
$b_n = n^{\rho - 1} L(n)$ ($n \ge 1$) and $b_0 = 0$, where $L$ is Borel measurable and slowly
varying at $+\infty$. -/
public theorem IsSlowlyVarying.summable_powerSeries_rpow_sub_one {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) (ρ : ℝ) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ (if n = 0 then 0 else (n : ℝ) ^ (ρ - 1) * L n) * r ^ n) :=
  (hL.summable_abs_powerSeries_rpow_sub_one hmeas ρ hr).of_norm

/-- Discrete Abelian theorem for power series with regularly varying coefficients: if $L$ is Borel
measurable and slowly varying at $+\infty$ and $\rho > 0$, then
$$
  \lim_{r \to 1^-} \frac{1}{(1 - r)^{-\rho} L((1 - r)^{-1})}
    \sum_{n = 1}^{\infty} n^{\rho - 1} L(n) r^n = \Gamma(\rho).
$$ -/
public theorem IsSlowlyVarying.tendsto_powerSeries_rpow_sub_one_div {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ ↦
      (∑' n : ℕ, (if n = 0 then 0 else (n : ℝ) ^ (ρ - 1) * L n) * r ^ n) /
        ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma ρ)) := by
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (ρ - 1) * L n
  let f : ℝ → ℝ := fun t ↦ b ⌊t⌋₊
  have h_floor_div : Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) := by
    have h_lo : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h_lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      rw [le_div_iff₀ ht_pos, sub_mul, one_mul, inv_mul_cancel₀ ht_pos.ne']
      linarith [Nat.lt_floor_add_one t]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      exact (div_le_one ht_pos).mpr (Nat.floor_le ht_pos.le)
  have h_L_floor : Tendsto (fun t : ℝ ↦ L ⌊t⌋₊ / L t) atTop (𝓝 1) :=
    hL.tendsto_div_comp_of_tendsto_one hmeas tendsto_id h_floor_div
  have h_f_lim : Tendsto (fun t : ℝ ↦ b ⌊t⌋₊ / (t ^ (ρ - 1) * L t)) atTop (𝓝 1) := by
    have h_prod := (h_floor_div.rpow_const (p := ρ - 1) (Or.inl one_ne_zero)).mul h_L_floor
    rw [Real.one_rpow, mul_one] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), hL.eventually_ne_zero] with t ht hLt
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hfl_ne : ⌊t⌋₊ ≠ 0 := (Nat.floor_pos.mpr ht).ne'
    dsimp only [b]
    rw [ite_eq_right hfl_ne, Real.div_rpow (Nat.cast_nonneg _) ht_pos.le]
    field_simp [(Real.rpow_pos_of_pos ht_pos (ρ - 1)).ne', hLt]
  have h_lap := hL.tendsto_integral_exp_neg_mul_div hmeas (by linarith : -1 < ρ - 1)
    stepSeq_locallyIntegrableOn h_f_lim
  rw [sub_add_cancel, one_mul] at h_lap
  have h_log_nhds : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun r : ℝ ↦ -Real.log r) 1 :=
        (Real.continuousAt_log one_ne_zero).neg
      simpa only [Real.log_one, neg_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT_one] with r hr
      exact neg_pos.mpr (Real.log_neg hr.1 hr.2)
  have h_log_ratio : Tendsto (fun r : ℝ ↦ (-Real.log r) / (1 - r)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hslope := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
    rw [inv_one] at hslope
    have h_nhdsNE : Tendsto (fun r : ℝ ↦ slope Real.log 1 r) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      hslope.mono_left (nhdsWithin_mono 1 fun _ (hr : _ < 1) ↦ ne_of_lt hr)
    refine h_nhdsNE.congr' (eventually_mem_nhdsWithin.mono fun r (hr : r < 1) ↦ ?_)
    rw [slope_def_field, Real.log_one, sub_zero]
    have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr).ne'
    have hr1 : r - 1 ≠ 0 := (sub_neg.mpr hr).ne
    field_simp [h1r, hr1]; ring
  have h_L_ratio : Tendsto (fun r : ℝ ↦ L (-Real.log r)⁻¹ / L (1 - r)⁻¹)
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    refine hL.tendsto_div_comp_of_tendsto_one hmeas tendsto_one_sub_inv_nhdsLT_one ?_
    have h_inv : Tendsto (fun r : ℝ ↦ (1 - r) / (-Real.log r)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa only [inv_div, inv_one] using h_log_ratio.inv₀ one_ne_zero
    refine h_inv.congr' (Ioo_mem_nhdsLT_one.mono fun r hr ↦ ?_)
    have hlog_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    dsimp only; field_simp [hlog_pos.ne', h1r_pos.ne']
  have h_prod := ((h_log_ratio.mul (h_log_ratio.rpow_const (p := -ρ) (Or.inl one_ne_zero))).mul
    h_L_ratio).mul (h_lap.comp h_log_nhds)
  rw [Real.one_rpow, one_mul, one_mul, one_mul] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT_one, hL.eventually_one_sub_denom_ne_zero ρ,
    (tendsto_inv_nhdsGT_zero.comp h_log_nhds).eventually hL.eventually_ne_zero]
    with r ⟨hr0, hr1⟩ h_den1 h_den_log
  have hs : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hexp : Real.exp (-(-Real.log r)) = r := by rw [neg_neg, Real.exp_log hr0]
  have h_abs_summ : Summable (fun n : ℕ ↦ |b n| * (Real.exp (-(-Real.log r))) ^ n) := by
    have h_raw := hL.summable_abs_powerSeries_rpow_sub_one hmeas ρ (r := r)
      (by rwa [abs_of_pos hr0])
    refine h_raw.congr fun n ↦ ?_
    rw [hexp, abs_mul, abs_pow, abs_of_pos hr0]
  have h_lap_eq := (stepSeq_laplace_of_abs_summable hs h_abs_summ).2
  rw [hexp] at h_lap_eq
  dsimp only [Function.comp_apply] at h_den_log ⊢
  let Ls : ℝ := L (-Real.log r)⁻¹
  let L1r : ℝ := L (1 - r)⁻¹
  have hLs_ne : Ls ≠ 0 := h_den_log
  have hL1r_ne : L1r ≠ 0 := fun h0 ↦ by simp [L1r, h0] at h_den1
  change (-Real.log r / (1 - r)) * (-Real.log r / (1 - r)) ^ (-ρ) * (Ls / L1r) *
      ((∫ t in Ioi (0 : ℝ), Real.exp (-(-Real.log r) * t) * b ⌊t⌋₊) /
        ((-Real.log r) ^ (-ρ) * Ls)) =
    (∑' n : ℕ, b n * r ^ n) / ((1 - r) ^ (-ρ) * L1r)
  rw [h_lap_eq, Real.div_rpow hs.le h1r.le]
  field_simp [hs.ne', h1r.ne', (Real.rpow_pos_of_pos hs (-ρ)).ne',
    (Real.rpow_pos_of_pos h1r (-ρ)).ne', hLs_ne, hL1r_ne, (Real.log_neg hr0 hr1).ne]

/-- Asymptotic-equivalence form of the discrete Abelian theorem for power series with
coefficients $n^{\rho - 1} L(n)$ ($\rho > 0$). -/
public theorem IsSlowlyVarying.isEquivalent_powerSeries_rpow_sub_one {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ : ℝ} (hρ : 0 < ρ) :
    (fun r : ℝ ↦ ∑' n : ℕ, (if n = 0 then 0 else (n : ℝ) ^ (ρ - 1) * L n) * r ^ n) ~[𝓝[<] 1]
      (fun r ↦ Real.Gamma ρ * (1 - r) ^ (-ρ) * L (1 - r)⁻¹) :=
  (isEquivalent_of_tendsto_div_const (Real.Gamma_pos_of_pos hρ).ne'
    (hL.tendsto_powerSeries_rpow_sub_one_div hmeas hρ)).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring)

/-- Absolute summability inside the unit disk for $\sum_{n=1}^\infty n^{\rho - 1} r^n$. -/
public theorem summable_powerSeries_rpow_sub_one (ρ : ℝ) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ (if n = 0 then 0 else (n : ℝ) ^ (ρ - 1)) * r ^ n) := by
  simpa only [mul_one] using
    (isSlowlyVarying_const zero_lt_one).summable_powerSeries_rpow_sub_one measurable_const ρ hr

/-- Constant-$L$ specialization of the discrete Abelian power-series theorem: for $\rho > 0$,
$$
  \lim_{r \to 1^-} \frac{1}{(1 - r)^{-\rho}} \sum_{n=1}^{\infty} n^{\rho - 1} r^n = \Gamma(\rho).
$$ -/
public theorem tendsto_powerSeries_rpow_sub_one {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ ↦
      (∑' n : ℕ, (if n = 0 then 0 else (n : ℝ) ^ (ρ - 1)) * r ^ n) / (1 - r) ^ (-ρ))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma ρ)) := by
  simpa only [mul_one] using
    (isSlowlyVarying_const zero_lt_one).tendsto_powerSeries_rpow_sub_one_div measurable_const hρ

/-- Asymptotic-equivalence form of `tendsto_powerSeries_rpow_sub_one` for $\rho > 0$. -/
public theorem isEquivalent_powerSeries_rpow_sub_one {ρ : ℝ} (hρ : 0 < ρ) :
    (fun r : ℝ ↦ ∑' n : ℕ, (if n = 0 then 0 else (n : ℝ) ^ (ρ - 1)) * r ^ n) ~[𝓝[<] 1]
      (fun r ↦ Real.Gamma ρ * (1 - r) ^ (-ρ)) :=
  (isEquivalent_of_tendsto_div_const (Real.Gamma_pos_of_pos hρ).ne'
    (tendsto_powerSeries_rpow_sub_one hρ))

/-! ### 2. One-Sided Hardy–Littlewood–Karamata Power-Series Tauberian Theorems -/

/-- **One-sided Hardy–Littlewood–Karamata power-series Tauberian theorem** (upper-bounded form):
if $L$ is Borel measurable and slowly varying at $+\infty$, $\rho > 0$,
$a_n \le C n^{\rho - 1} L(n)$ for all $n \ge N_0$, $\sum_{n=0}^\infty a_n r^n$ converges on
$(0, 1)$, and
$\lim_{r \to 1^-} (\sum_{n=0}^\infty a_n r^n) / ((1 - r)^{-\rho} L((1 - r)^{-1})) = A$,
then $\lim_{N \to \infty} (\sum_{n < N} a_n) / (N^\rho L(N)) = A / \Gamma(\rho + 1)$. -/
public theorem IsSlowlyVarying.tendsto_sum_range_div_of_tendsto_powerSeries_le {L : ℝ → ℝ}
    {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C A : ℝ}
    (hρ : 0 < ρ) {N₀ : ℕ} (ha_le : ∀ n ≥ N₀, a n ≤ C * (n : ℝ) ^ (ρ - 1) * L n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / ((N : ℝ) ^ ρ * L N)) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) := by
  let M : ℝ := max (max C 1) ((A + 1) / Real.Gamma ρ)
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_trans (le_max_right C 1) (le_max_left _ _))
  have hCM : C ≤ M := (le_max_left C 1).trans (le_max_left _ _)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL.eventually_pos
  let M₀ : ℕ := max (max N₀ 1) ⌈T₀⌉₊
  have hM₀_ge1 : 1 ≤ M₀ := (le_max_right N₀ 1).trans (le_max_left _ _)
  have hM₀_N₀ : N₀ ≤ M₀ := (le_max_left N₀ 1).trans (le_max_left _ _)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (ρ - 1) * L n
  let b' : ℕ → ℝ := fun n ↦ if n < M₀ then 0 else M * b n
  let d : ℕ → ℝ := fun n ↦ if n < M₀ then 0 else M * b n - a n
  have h_pos_M₀ : ∀ n ≥ M₀, (0 : ℝ) < n ∧ 0 < L n := fun n hn ↦
    ⟨by exact_mod_cast hM₀_ge1.trans hn,
      hT₀ n ((Nat.le_ceil T₀).trans (by exact_mod_cast (le_max_right _ _).trans hn))⟩
  have hb'_nonneg : ∀ n, 0 ≤ b' n := fun n ↦ by
    dsimp only [b']; split_ifs with hn
    · exact le_rfl
    · obtain ⟨hn_pos, hLn⟩ := h_pos_M₀ n (not_lt.mp hn)
      dsimp only [b]; rw [ite_eq_right (by omega)]
      exact mul_nonneg hM_nonneg (mul_nonneg (Real.rpow_pos_of_pos hn_pos _).le hLn.le)
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n ↦ by
    dsimp only [d]; split_ifs with hn
    · exact le_rfl
    · have hn_ge : M₀ ≤ n := not_lt.mp hn
      obtain ⟨hn_pos, hLn⟩ := h_pos_M₀ n hn_ge
      have h_mul : C * (n : ℝ) ^ (ρ - 1) * L n ≤ M * ((n : ℝ) ^ (ρ - 1) * L n) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hCM (mul_nonneg (Real.rpow_pos_of_pos hn_pos _).le hLn.le)
      dsimp only [b]; rw [ite_eq_right (by omega)]; linarith [ha_le n (hM₀_N₀.trans hn_ge)]
  have hb'_eq : ∀ n, b' n = M * b n - (if n < M₀ then M * b n else 0) := fun n ↦ by
    dsimp only [b']; split_ifs <;> ring
  have hd_eq : ∀ n, d n = b' n - a n + (if n < M₀ then a n else 0) := fun n ↦ by
    dsimp only [d, b']; split_ifs <;> ring
  have hsum_b' : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ b' n * r ^ n) := fun r hr ↦ by
    have h1 : Summable (fun n ↦ M * (b n * r ^ n)) :=
      (hL.summable_powerSeries_rpow_sub_one hmeas ρ
        (by rw [abs_of_pos hr.1]; exact hr.2)).mul_left M
    exact (h1.sub (summable_ite_lt_mul_pow (fun n ↦ M * b n) M₀ r)).congr fun n ↦ by
      rw [hb'_eq n]; ring
  have hsum_d : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ d n * r ^ n) := fun r hr ↦
    (((hsum_b' r hr).sub (hsum r hr)).add (summable_ite_lt_mul_pow a M₀ r)).congr fun n ↦ by
      rw [hd_eq n]; ring
  have hlim_b' : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, b' n * r ^ n) / ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 (M * Real.Gamma ρ)) := by
    have h_sub := ((hL.tendsto_powerSeries_rpow_sub_one_div hmeas hρ).const_mul M).sub
      (hL.tendsto_finset_sum_div_nhdsLT_one hmeas hρ (fun n ↦ M * b n) M₀)
    rw [sub_zero] at h_sub
    refine h_sub.congr' (Ioo_mem_nhdsLT_one.mono fun r hr ↦ Eq.symm ?_)
    have h1 : Summable (fun n ↦ M * (b n * r ^ n)) :=
      (hL.summable_powerSeries_rpow_sub_one hmeas ρ
        (by rw [abs_of_pos hr.1]; exact hr.2)).mul_left M
    have h_tsum : ∑' n : ℕ, b' n * r ^ n =
        M * (∑' n : ℕ, b n * r ^ n) - ∑ n ∈ Finset.range M₀, (M * b n) * r ^ n := by
      have hcongr : ∑' n : ℕ, b' n * r ^ n =
          ∑' n : ℕ, (M * (b n * r ^ n) - (if n < M₀ then M * b n else 0) * r ^ n) :=
        tsum_congr fun n ↦ by rw [hb'_eq n]; ring
      rw [hcongr, h1.tsum_sub (summable_ite_lt_mul_pow (fun n ↦ M * b n) M₀ r),
        tsum_mul_left, tsum_ite_lt_mul_pow]
    dsimp only; rw [h_tsum, sub_div, mul_div_assoc]
  have hlim_d : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, d n * r ^ n) / ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 (M * Real.Gamma ρ - A)) := by
    have h_comb := (hlim_b'.sub hlim).add (hL.tendsto_finset_sum_div_nhdsLT_one hmeas hρ a M₀)
    rw [add_zero] at h_comb
    refine h_comb.congr' (Ioo_mem_nhdsLT_one.mono fun r hr ↦ Eq.symm ?_)
    have h_tsum : ∑' n : ℕ, d n * r ^ n = (∑' n : ℕ, b' n * r ^ n) -
        (∑' n : ℕ, a n * r ^ n) + ∑ n ∈ Finset.range M₀, a n * r ^ n := by
      have hcongr : ∑' n : ℕ, d n * r ^ n =
          ∑' n : ℕ, ((b' n * r ^ n - a n * r ^ n) + (if n < M₀ then a n else 0) * r ^ n) :=
        tsum_congr fun n ↦ by rw [hd_eq n]; ring
      rw [hcongr, ((hsum_b' r hr).sub (hsum r hr)).tsum_add (summable_ite_lt_mul_pow a M₀ r),
        (hsum_b' r hr).tsum_sub (hsum r hr), tsum_ite_lt_mul_pow]
    dsimp only; rw [h_tsum, add_div, sub_div]
  have h_sum_b' :=
    hL.tendsto_sum_range_div_of_tendsto_powerSeries hmeas hρ.le hb'_nonneg hsum_b' hlim_b'
  have h_sum_d :=
    hL.tendsto_sum_range_div_of_tendsto_powerSeries hmeas hρ.le hd_nonneg hsum_d hlim_d
  have h_fin_head := hL.tendsto_const_div_nat_rpow_mul_atTop hmeas hρ (∑ n ∈ Finset.range M₀, a n)
  have h_final := (h_sum_b'.sub h_sum_d).add h_fin_head
  rw [add_zero, sub_div, sub_sub_cancel] at h_final
  refine h_final.congr' ((eventually_ge_atTop M₀).mono fun N hN ↦ ?_)
  have h_id : (∑ n ∈ Finset.range N, b' n) - (∑ n ∈ Finset.range N, d n) +
      ∑ n ∈ Finset.range M₀, a n = ∑ n ∈ Finset.range N, a n := by
    have h_range_eq : ∑ n ∈ Finset.range M₀, (b' n - d n) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [Finset.mem_range] at hn; dsimp only [b', d]; simp [hn]
    have h_ico_eq : ∑ n ∈ Finset.Ico M₀ N, (b' n - d n) = ∑ n ∈ Finset.Ico M₀ N, a n :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [Finset.mem_Ico] at hn; dsimp only [b', d]; simp [not_lt.mpr hn.1]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico (fun n ↦ b' n - d n) hN,
      h_range_eq, zero_add, h_ico_eq, add_comm, Finset.sum_range_add_sum_Ico a hN]
  dsimp only; rw [← sub_div, ← add_div, h_id]

/-- **One-sided Hardy–Littlewood–Karamata power-series Tauberian theorem** (lower-bounded form):
if $L$ is Borel measurable and slowly varying at $+\infty$, $\rho > 0$,
$-C n^{\rho - 1} L(n) \le a_n$ for all $n \ge N_0$, $\sum_{n=0}^\infty a_n r^n$ converges on
$(0, 1)$, and
$\lim_{r \to 1^-} (\sum_{n=0}^\infty a_n r^n) / ((1 - r)^{-\rho} L((1 - r)^{-1})) = A$,
then $\lim_{N \to \infty} (\sum_{n < N} a_n) / (N^\rho L(N)) = A / \Gamma(\rho + 1)$. -/
public theorem IsSlowlyVarying.tendsto_sum_range_div_of_tendsto_powerSeries_ge {L : ℝ → ℝ}
    {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C A : ℝ}
    (hρ : 0 < ρ) {N₀ : ℕ} (ha_ge : ∀ n ≥ N₀, -C * (n : ℝ) ^ (ρ - 1) * L n ≤ a n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / ((N : ℝ) ^ ρ * L N)) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) := by
  have ha_neg : ∀ n ≥ N₀, -a n ≤ C * (n : ℝ) ^ (ρ - 1) * L n := fun n hn ↦ by
    linarith [ha_ge n hn]
  have hsum_neg : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ (-a n) * r ^ n) := fun r hr ↦
    (hsum r hr).neg.congr fun n ↦ by ring
  have hlim_neg : Tendsto (fun r : ℝ ↦
      (∑' n : ℕ, (-a n) * r ^ n) / ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 (-A)) := by
    refine hlim.neg.congr fun r ↦ ?_
    rw [show (∑' n : ℕ, (-a n) * r ^ n) = -(∑' n : ℕ, a n * r ^ n) by
      rw [← tsum_neg]; exact tsum_congr fun n ↦ by ring, neg_div]
  have hres := (hL.tendsto_sum_range_div_of_tendsto_powerSeries_le hmeas hρ ha_neg hsum_neg
    hlim_neg).neg
  rw [neg_div, neg_neg] at hres
  refine hres.congr fun N ↦ ?_
  rw [Finset.sum_neg_distrib, neg_div, neg_neg]

/-- Inclusive-endpoint (`Finset.Iic`) form of the upper-bounded one-sided power-series Tauberian
theorem. -/
public theorem IsSlowlyVarying.tendsto_sum_Iic_div_of_tendsto_powerSeries_le {L : ℝ → ℝ}
    {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C A : ℝ}
    (hρ : 0 < ρ) {N₀ : ℕ} (ha_le : ∀ n ≥ N₀, a n ≤ C * (n : ℝ) ^ (ρ - 1) * L n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Iic N, a n) / ((N : ℝ) ^ ρ * L N)) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) :=
  hL.tendsto_sum_Iic_div_of_tendsto_sum_range_div hmeas
    (hL.tendsto_sum_range_div_of_tendsto_powerSeries_le hmeas hρ ha_le hsum hlim)

/-- Inclusive-endpoint (`Finset.Iic`) form of the lower-bounded one-sided power-series Tauberian
theorem. -/
public theorem IsSlowlyVarying.tendsto_sum_Iic_div_of_tendsto_powerSeries_ge {L : ℝ → ℝ}
    {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C A : ℝ}
    (hρ : 0 < ρ) {N₀ : ℕ} (ha_ge : ∀ n ≥ N₀, -C * (n : ℝ) ^ (ρ - 1) * L n ≤ a n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Iic N, a n) / ((N : ℝ) ^ ρ * L N)) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) :=
  hL.tendsto_sum_Iic_div_of_tendsto_sum_range_div hmeas
    (hL.tendsto_sum_range_div_of_tendsto_powerSeries_ge hmeas hρ ha_ge hsum hlim)

/-- Asymptotic-equivalence form of the upper-bounded one-sided power-series Tauberian theorem when
$A > 0$. -/
public theorem IsSlowlyVarying.isEquivalent_sum_range_of_isEquivalent_powerSeries_le {L : ℝ → ℝ}
    {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C A : ℝ}
    (hρ : 0 < ρ) (hA : 0 < A) {N₀ : ℕ} (ha_le : ∀ n ≥ N₀, a n ≤ C * (n : ℝ) ^ (ρ - 1) * L n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (heq : (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) ~[𝓝[<] 1]
      (fun r ↦ A * (1 - r) ^ (-ρ) * L (1 - r)⁻¹)) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) ~[atTop]
      (fun N : ℕ ↦ (A / Real.Gamma (ρ + 1)) * (N : ℝ) ^ ρ * L N) := by
  have hlimA := tendsto_div_of_isEquivalent_const_mul hA.ne'
    (hL.eventually_one_sub_denom_ne_zero ρ)
    (heq.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring))
  exact (isEquivalent_of_tendsto_div_const
    (div_pos hA (Real.Gamma_pos_of_pos (by linarith))).ne'
    (hL.tendsto_sum_range_div_of_tendsto_powerSeries_le hmeas hρ ha_le hsum hlimA)).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring)

/-- Asymptotic-equivalence form of the lower-bounded one-sided power-series Tauberian theorem when
$A > 0$. -/
public theorem IsSlowlyVarying.isEquivalent_sum_range_of_isEquivalent_powerSeries_ge {L : ℝ → ℝ}
    {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C A : ℝ}
    (hρ : 0 < ρ) (hA : 0 < A) {N₀ : ℕ} (ha_ge : ∀ n ≥ N₀, -C * (n : ℝ) ^ (ρ - 1) * L n ≤ a n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (heq : (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) ~[𝓝[<] 1]
      (fun r ↦ A * (1 - r) ^ (-ρ) * L (1 - r)⁻¹)) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) ~[atTop]
      (fun N : ℕ ↦ (A / Real.Gamma (ρ + 1)) * (N : ℝ) ^ ρ * L N) :=
  (isEquivalent_of_tendsto_div_const
    (div_pos hA (Real.Gamma_pos_of_pos (by linarith))).ne'
    (hL.tendsto_sum_range_div_of_tendsto_powerSeries_ge hmeas hρ ha_ge hsum
      (tendsto_div_of_isEquivalent_const_mul hA.ne' (hL.eventually_one_sub_denom_ne_zero ρ)
        (heq.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring))))).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring)

/-! ### 3. Constant-`L` (`L ≡ 1`) Power-Series Corollaries -/

/-- Constant-$L$ upper-bounded one-sided power-series Tauberian theorem: if $\rho > 0$,
$a_n \le C n^{\rho - 1}$ for all $n \ge N_0$, $\sum_{n=0}^\infty a_n r^n$ converges on $(0, 1)$,
and $\lim_{r \to 1^-} (\sum_{n=0}^\infty a_n r^n) / (1 - r)^{-\rho} = A$, then
$\lim_{N \to \infty} (\sum_{n < N} a_n) / N^\rho = A / \Gamma(\rho + 1)$. -/
public theorem tendsto_sum_range_div_rpow_of_tendsto_powerSeries_le {a : ℕ → ℝ} {ρ C A : ℝ}
    (hρ : 0 < ρ) {N₀ : ℕ} (ha_le : ∀ n ≥ N₀, a n ≤ C * (n : ℝ) ^ (ρ - 1))
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / (1 - r) ^ (-ρ))
      (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / (N : ℝ) ^ ρ) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) := by
  simpa only [mul_one] using
    (isSlowlyVarying_const zero_lt_one).tendsto_sum_range_div_of_tendsto_powerSeries_le
      measurable_const hρ (fun n hn ↦ by simpa only [mul_one] using ha_le n hn) hsum
      (by simpa only [mul_one] using hlim)

/-- Constant-$L$ lower-bounded one-sided power-series Tauberian theorem: if $\rho > 0$,
$-C n^{\rho - 1} \le a_n$ for all $n \ge N_0$, $\sum_{n=0}^\infty a_n r^n$ converges on $(0, 1)$,
and $\lim_{r \to 1^-} (\sum_{n=0}^\infty a_n r^n) / (1 - r)^{-\rho} = A$, then
$\lim_{N \to \infty} (\sum_{n < N} a_n) / N^\rho = A / \Gamma(\rho + 1)$. -/
public theorem tendsto_sum_range_div_rpow_of_tendsto_powerSeries_ge {a : ℕ → ℝ} {ρ C A : ℝ}
    (hρ : 0 < ρ) {N₀ : ℕ} (ha_ge : ∀ n ≥ N₀, -C * (n : ℝ) ^ (ρ - 1) ≤ a n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / (1 - r) ^ (-ρ))
      (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / (N : ℝ) ^ ρ) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) := by
  simpa only [mul_one] using
    (isSlowlyVarying_const zero_lt_one).tendsto_sum_range_div_of_tendsto_powerSeries_ge
      measurable_const hρ (fun n hn ↦ by simpa only [mul_one] using ha_ge n hn) hsum
      (by simpa only [mul_one] using hlim)

/-- Inclusive-endpoint (`Finset.Iic`) form of
`tendsto_sum_range_div_rpow_of_tendsto_powerSeries_le`. -/
public theorem tendsto_sum_Iic_div_rpow_of_tendsto_powerSeries_le {a : ℕ → ℝ} {ρ C A : ℝ}
    (hρ : 0 < ρ) {N₀ : ℕ} (ha_le : ∀ n ≥ N₀, a n ≤ C * (n : ℝ) ^ (ρ - 1))
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / (1 - r) ^ (-ρ))
      (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Iic N, a n) / (N : ℝ) ^ ρ) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) := by
  simpa only [mul_one] using
    (isSlowlyVarying_const zero_lt_one).tendsto_sum_Iic_div_of_tendsto_powerSeries_le
      measurable_const hρ (fun n hn ↦ by simpa only [mul_one] using ha_le n hn) hsum
      (by simpa only [mul_one] using hlim)

/-- Inclusive-endpoint (`Finset.Iic`) form of
`tendsto_sum_range_div_rpow_of_tendsto_powerSeries_ge`. -/
public theorem tendsto_sum_Iic_div_rpow_of_tendsto_powerSeries_ge {a : ℕ → ℝ} {ρ C A : ℝ}
    (hρ : 0 < ρ) {N₀ : ℕ} (ha_ge : ∀ n ≥ N₀, -C * (n : ℝ) ^ (ρ - 1) ≤ a n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / (1 - r) ^ (-ρ))
      (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Iic N, a n) / (N : ℝ) ^ ρ) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) := by
  simpa only [mul_one] using
    (isSlowlyVarying_const zero_lt_one).tendsto_sum_Iic_div_of_tendsto_powerSeries_ge
      measurable_const hρ (fun n hn ↦ by simpa only [mul_one] using ha_ge n hn) hsum
      (by simpa only [mul_one] using hlim)

/-- Asymptotic-equivalence form of `tendsto_sum_range_div_rpow_of_tendsto_powerSeries_le` when
$A > 0$. -/
public theorem isEquivalent_sum_range_of_isEquivalent_powerSeries_rpow_le {a : ℕ → ℝ} {ρ C A : ℝ}
    (hρ : 0 < ρ) (hA : 0 < A) {N₀ : ℕ} (ha_le : ∀ n ≥ N₀, a n ≤ C * (n : ℝ) ^ (ρ - 1))
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (heq : (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) ~[𝓝[<] 1] (fun r ↦ A * (1 - r) ^ (-ρ))) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) ~[atTop]
      (fun N : ℕ ↦ (A / Real.Gamma (ρ + 1)) * (N : ℝ) ^ ρ) := by
  simpa only [mul_one] using
    (isSlowlyVarying_const zero_lt_one).isEquivalent_sum_range_of_isEquivalent_powerSeries_le
      measurable_const hρ hA (fun n hn ↦ by simpa only [mul_one] using ha_le n hn) hsum
      (by simpa only [mul_one] using heq)

/-- Asymptotic-equivalence form of `tendsto_sum_range_div_rpow_of_tendsto_powerSeries_ge` when
$A > 0$. -/
public theorem isEquivalent_sum_range_of_isEquivalent_powerSeries_rpow_ge {a : ℕ → ℝ} {ρ C A : ℝ}
    (hρ : 0 < ρ) (hA : 0 < A) {N₀ : ℕ} (ha_ge : ∀ n ≥ N₀, -C * (n : ℝ) ^ (ρ - 1) ≤ a n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (heq : (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) ~[𝓝[<] 1] (fun r ↦ A * (1 - r) ^ (-ρ))) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) ~[atTop]
      (fun N : ℕ ↦ (A / Real.Gamma (ρ + 1)) * (N : ℝ) ^ ρ) := by
  simpa only [mul_one] using
    (isSlowlyVarying_const zero_lt_one).isEquivalent_sum_range_of_isEquivalent_powerSeries_ge
      measurable_const hρ hA (fun n hn ↦ by simpa only [mul_one] using ha_ge n hn) hsum
      (by simpa only [mul_one] using heq)

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for the one-sided power-series Tauberian theorem at $\rho = 1/2$:
the infinitely often sign-changing sequence $a_0 = 0$, $a_n = (1 + 2(-1)^n) n^{-1/2}$ ($n \ge 1$)
satisfies $a_1 = -1 < 0$, $a_{2k+1} < 0$ for all $k \ge 0$, the one-sided bound
$a_n \le 3 n^{-1/2}$, power-series limit $\Gamma(1/2)$, and partial-sum limit
$\Gamma(1/2) / \Gamma(3/2) = 2$. -/
public theorem exists_signChanging_oneSided_powerSeries_tauberian :
    ∃ a : ℕ → ℝ, a 1 < 0 ∧ (∀ N : ℕ, ∃ n ≥ N, a n < 0) ∧
      (∀ n ≥ 1, a n ≤ 3 * (n : ℝ) ^ (1 / 2 - 1 : ℝ)) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n)) ∧
      Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / (1 - r) ^ (-1 / 2 : ℝ))
        (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma (1 / 2))) ∧
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / (N : ℝ) ^ (1 / 2 : ℝ))
        atTop (𝓝 2) := by
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (1 / 2 - 1 : ℝ)
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (-1 : ℝ) ^ n * (n : ℝ) ^ (1 / 2 - 1 : ℝ)
  let a : ℕ → ℝ := fun n ↦ b n + 2 * c n
  have ha_1 : a 1 < 0 := by
    dsimp only [a, b, c]; norm_num
  have ha_neg_inf : ∀ N : ℕ, ∃ n ≥ N, a n < 0 := fun N ↦ by
    refine ⟨2 * N + 1, by omega, ?_⟩
    have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) ^ (1 / 2 - 1 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    dsimp only [a, b, c]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hodd]
    linarith
  have ha_le : ∀ n ≥ 1, a n ≤ 3 * (n : ℝ) ^ (1 / 2 - 1 : ℝ) := fun n hn ↦ by
    have hpow_le : (-1 : ℝ) ^ n ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ n with h | h
      · rw [h]
      · rw [h]; norm_num
    have hnn : 0 ≤ (n : ℝ) ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    dsimp only [a, b, c]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; nlinarith
  have hsum_b : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ b n * r ^ n) := fun r hr ↦
    summable_powerSeries_rpow_sub_one (1 / 2) (by rw [abs_of_pos hr.1]; exact hr.2)
  have hsum_c : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ c n * r ^ n) := fun r hr ↦ by
    refine (summable_powerSeries_rpow_sub_one (1 / 2) (r := r)
      (by rw [abs_of_pos hr.1]; exact hr.2)).norm.of_norm_bounded fun n ↦ ?_
    dsimp only [b, c]
    split_ifs with hn
    · simp
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul]
  have hsum_a : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n) := fun r hr ↦
    ((hsum_b r hr).add ((hsum_c r hr).mul_left 2)).congr fun n ↦ by dsimp only [a]; ring
  have hc_bound : ∀ r ∈ Ioo (0 : ℝ) 1, |∑' n : ℕ, c n * r ^ n| ≤ 1 := fun r hr ↦ by
    let f : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (1 / 2 - 1 : ℝ) * r ^ (k + 1)
    have hf_anti : Antitone f := antitone_nat_of_succ_le fun k ↦ mul_le_mul
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_succ (k + 1))
        (by norm_num))
      (pow_le_pow_of_le_one hr.1.le hr.2.le (Nat.le_succ (k + 1)))
      (pow_nonneg hr.1.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hf_summ : Summable f := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg hr.1.le _)) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one hr.1.le hr.2).comp_injective Nat.succ_injective)
      dsimp only [Function.comp_apply, f]
      exact mul_le_of_le_one_left (pow_nonneg hr.1.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (x := ((k + 1 : ℕ) : ℝ)) (z := (1 / 2 - 1 : ℝ))
          (by exact_mod_cast Nat.succ_pos k) (by norm_num))
    have herr := alternating_series_error_bound f hf_anti hf_summ 0
    rw [Finset.range_zero, Finset.sum_empty, sub_zero] at herr
    have hc_eq : ∑' n : ℕ, c n * r ^ n = -∑' k : ℕ, (-1 : ℝ) ^ k * f k := by
      rw [(hsum_c r hr).tsum_eq_zero_add, show c 0 * r ^ 0 = 0 by simp [c], zero_add, ← tsum_neg]
      exact tsum_congr fun k ↦ by
        dsimp only [c, f]; rw [ite_eq_right (Nat.succ_ne_zero k), pow_succ']; ring
    rw [hc_eq, abs_neg]; exact herr.trans (by dsimp only [f]; simpa using hr.2.le)
  have hlim_c : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, c n * r ^ n) / (1 - r) ^ (-1 / 2 : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h_pos : Tendsto (fun r : ℝ ↦ (1 - r) ^ (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h1r : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        rw [show (0 : ℝ) = 1 - 1 by norm_num]
        exact ((continuous_const.sub continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        h1r.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
    refine squeeze_zero_norm' (Ioo_mem_nhdsLT_one.mono fun r hr ↦ ?_) h_pos
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos h1r _),
      div_le_iff₀ (Real.rpow_pos_of_pos h1r _), ← Real.rpow_add h1r,
      show (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero]
    exact hc_bound r hr
  have hlim_b : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, b n * r ^ n) / (1 - r) ^ (-1 / 2 : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma (1 / 2))) :=
    (tendsto_powerSeries_rpow_sub_one (ρ := (1 / 2 : ℝ)) (by norm_num)).congr fun r ↦ by
      dsimp only [b]; rw [show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by norm_num,
        show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by norm_num]
  have hlim_a : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / (1 - r) ^ (-1 / 2 : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma (1 / 2))) := by
    have h_comb := hlim_b.add (hlim_c.const_mul 2)
    rw [mul_zero, add_zero] at h_comb
    refine h_comb.congr' (Ioo_mem_nhdsLT_one.mono fun r hr ↦ Eq.symm ?_)
    have hcongr : ∑' n : ℕ, a n * r ^ n = ∑' n : ℕ, (b n * r ^ n + 2 * (c n * r ^ n)) :=
      tsum_congr fun n ↦ by dsimp only [a]; ring
    have h_tsum : ∑' n : ℕ, a n * r ^ n =
        (∑' n : ℕ, b n * r ^ n) + 2 * (∑' n : ℕ, c n * r ^ n) := by
      rw [hcongr, (hsum_b r hr).tsum_add ((hsum_c r hr).mul_left 2), tsum_mul_left]
    dsimp only; rw [h_tsum, add_div, mul_div_assoc]
  have h_sum_lim := tendsto_sum_range_div_rpow_of_tendsto_powerSeries_le (ρ := (1 / 2 : ℝ))
    (by norm_num) ha_le hsum_a (hlim_a.congr fun r ↦ by
      rw [show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by norm_num])
  have hΓ : Real.Gamma (1 / 2) / Real.Gamma (1 / 2 + 1) = 2 := by
    rw [Real.Gamma_add_one (by norm_num)]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
  rw [hΓ] at h_sum_lim
  exact ⟨a, ha_1, ha_neg_inf, ha_le, hsum_a, hlim_a, h_sum_lim⟩

/-- Sharpness counterexample power-series identity: for $|r| < 1$,
$\sum_{n=0}^{\infty} (-1)^n (n + 1) r^n = (1 + r)^{-2}$. -/
public theorem hasSum_neg_one_pow_mul_add_one_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ n * ((n : ℝ) + 1)) * r ^ n) ((1 + r) ^ (-2 : ℝ)) := by
  have hr' : ‖-r‖ < 1 := by rwa [norm_neg, Real.norm_eq_abs]
  have h_choose := hasSum_choose_mul_geometric_of_norm_lt_one (k := 1) hr'
  have h_eq : (1 : ℝ) / (1 - -r) ^ (1 + 1) = (1 + r) ^ (-2 : ℝ) := by
    have hpos : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
    rw [sub_neg_eq_add, show (1 + 1 : ℕ) = 2 by norm_num,
      show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
      one_div]
  rw [h_eq] at h_choose
  refine h_choose.congr_fun fun n ↦ ?_
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, neg_eq_neg_one_mul, mul_pow]
  ring

/-- Sharpness counterexample Abelian limit: for $a_n = (-1)^n (n + 1)$,
$\lim_{r \to 1^-} \bigl(\sum_{n=0}^\infty a_n r^n\bigr) / (1 - r)^{-1} = 0$. -/
public theorem tendsto_tsum_neg_one_pow_mul_add_one_div :
    Tendsto (fun r : ℝ ↦
      (∑' n : ℕ, ((-1 : ℝ) ^ n * ((n : ℝ) + 1)) * r ^ n) / (1 - r) ^ (-1 : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hcont : Tendsto (fun r : ℝ ↦ (1 - r) / (1 + r) ^ 2) (𝓝[<] (1 : ℝ))
      (𝓝 ((1 - 1) / (1 + 1) ^ 2)) :=
    ((continuousAt_const.sub continuousAt_id).div
      ((continuousAt_const.add continuousAt_id).pow 2) (by norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds
  norm_num at hcont
  refine hcont.congr' ?_
  have hIoo : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Ioi (-1), isOpen_Ioi, by norm_num, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩
  filter_upwards [hIoo] with r hr
  have hr_abs : |r| < 1 := abs_lt.mpr hr
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h1pr : 0 < 1 + r := by linarith [hr.1]
  rw [(hasSum_neg_one_pow_mul_add_one_mul_pow hr_abs).tsum_eq,
    Real.rpow_neg_one, div_inv_eq_mul,
    show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h1pr.le, Real.rpow_natCast,
    inv_mul_eq_div]

private lemma sum_range_two_mul_neg_one_pow_mul_add_one (k : ℕ) :
    ∑ n ∈ Finset.range (2 * k), (-1 : ℝ) ^ n * ((n : ℝ) + 1) = -(k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hev : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [pow_succ, hev, one_mul]; push_cast; ring

end Asymptotics

public section

namespace Asymptotics

/-- Sharpness counterexample failure of partial-sum convergence: for $a_n = (-1)^n (n + 1)$,
the ratios $\bigl(\sum_{n < N} a_n\bigr) / N$ fail to converge to any real limit (they accumulate
at both $-1/2$ and $+1/2$). -/
theorem not_exists_tendsto_sum_range_neg_one_pow_mul_add_one :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((n : ℝ) + 1)) / (N : ℝ) ^ (1 : ℝ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hev_sub : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun k hk ↦ by omega⟩
  have hodd_sub : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun k hk ↦ by omega⟩
  have hev_lim : Tendsto (fun k : ℕ ↦
      (∑ n ∈ Finset.range (2 * k), (-1 : ℝ) ^ n * ((n : ℝ) + 1)) / ((2 * k : ℕ) : ℝ) ^ (1 : ℝ))
      atTop (𝓝 (-1 / 2)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    dsimp only; rw [sum_range_two_mul_neg_one_pow_mul_add_one k, Real.rpow_one]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hk_ne]
  have hodd_lim : Tendsto (fun k : ℕ ↦
      (∑ n ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ n * ((n : ℝ) + 1)) /
        ((2 * k + 1 : ℕ) : ℝ) ^ (1 : ℝ))
      atTop (𝓝 (1 / 2)) := by
    have h_num : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have h_den : Tendsto (fun k : ℕ ↦ (2 : ℝ) + (k : ℝ)⁻¹) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h_num h_den
    refine (h_num.div h_den two_ne_zero).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.div_apply]
    rw [Finset.sum_range_succ, sum_range_two_mul_neg_one_pow_mul_add_one k,
      show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul, Real.rpow_one]
    push_cast; field_simp [hk_ne]; ring
  linarith [tendsto_nhds_unique (hL.comp hev_sub) hev_lim,
    tendsto_nhds_unique (hL.comp hodd_sub) hodd_lim]

/-- Sharpness counterexample failure of both one-sided Tauberian bounds: $a_n = (-1)^n (n + 1)$
satisfies neither an eventual upper bound $a_n \le C$ nor an eventual lower bound $-C \le a_n$. -/
theorem not_exists_oneSided_bound_neg_one_pow_mul_add_one :
    (¬ ∃ (C : ℝ) (N₀ : ℕ), ∀ n ≥ N₀,
      (-1 : ℝ) ^ n * ((n : ℝ) + 1) ≤ C * (n : ℝ) ^ (1 - 1 : ℝ)) ∧
    (¬ ∃ (C : ℝ) (N₀ : ℕ), ∀ n ≥ N₀,
      -C * (n : ℝ) ^ (1 - 1 : ℝ) ≤ (-1 : ℝ) ^ n * ((n : ℝ) + 1)) := by
  have h_gt : ∀ C : ℝ, ∀ N₀ : ℕ, ∃ k : ℕ, N₀ ≤ 2 * k ∧ C < 2 * (k : ℝ) + 1 := fun C N₀ ↦ by
    refine ⟨max N₀ (⌈C⌉₊ + 1), by omega, ?_⟩
    have h_real : ((⌈C⌉₊ + 1 : ℕ) : ℝ) ≤ (2 * max N₀ (⌈C⌉₊ + 1) : ℕ) := by
      exact_mod_cast (by omega : ⌈C⌉₊ + 1 ≤ 2 * max N₀ (⌈C⌉₊ + 1))
    push_cast at h_real ⊢; linarith [Nat.le_ceil C]
  refine ⟨fun ⟨C, N₀, hC⟩ ↦ ?_, fun ⟨C, N₀, hC⟩ ↦ ?_⟩
  · obtain ⟨k, hk_ge, hk_gt⟩ := h_gt C N₀
    have h_at := hC (2 * k) hk_ge
    rw [show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul, neg_one_sq, one_pow],
      one_mul, sub_self, Real.rpow_zero, mul_one] at h_at
    push_cast at h_at; linarith
  · obtain ⟨k, hk_ge, hk_gt⟩ := h_gt C N₀
    have h_at := hC (2 * k + 1) (by omega)
    rw [show (-1 : ℝ) ^ (2 * k + 1) = -1 by
      rw [pow_succ, show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul],
      sub_self, Real.rpow_zero, mul_one] at h_at
    push_cast at h_at; linarith

end Asymptotics
