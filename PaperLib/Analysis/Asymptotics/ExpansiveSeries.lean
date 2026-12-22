module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Expansive Power Series and Bose–Einstein Singular Sums

Reusable Layer 3 asymptotic theorems built on `PaperLib.Analysis.Asymptotics.RegularVariation`,
`PaperLib.Analysis.Asymptotics.Tauberian.Abelian`, and
`TauCeti.MeasureTheory.Integral.RpowLaplace`.

## Main declarations

* `Asymptotics.IsSlowlyVarying.summable_nat_rpow_mul_exp`,
  `Asymptotics.IsSlowlyVarying.summable_rpow_mul_exp`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_tsum_rpow_mul_exp`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_tsum_pow_mul_rpow_mul_exp`
* `Asymptotics.IsSlowlyVarying.isEquivalent_setIntegral_Ioi_rpow_exp_of_tendsto_nhds`,
  `Asymptotics.isEquivalent_setIntegral_Ioi_rpow_exp_atTop`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_setIntegral_Ioi_rpow_exp_of_tendsto_atTop`,
  `Asymptotics.IsSlowlyVarying.isBigO_tsum_tail_rpow_exp`
* `Asymptotics.boseEinsteinSum`, `Asymptotics.boseEinsteinSum_def`,
  `Asymptotics.summable_boseEinsteinTerm`, `Asymptotics.boseEinsteinSum_pos`,
  `Asymptotics.integrableOn_boseEinsteinKernel`, `Asymptotics.setIntegral_boseEinsteinKernel_pos`,
  `Asymptotics.isEquivalent_boseEinsteinSum_of_lt`,
  `Asymptotics.isEquivalent_boseEinsteinSum_of_eq`,
  `Asymptotics.isEquivalent_boseEinsteinSum_of_gt`,
  `Asymptotics.tsum_pnat_rpow_inv_eq_riemannZeta_re`
* `Asymptotics.exists_tsum_rpow_exp_sin_sq_lower_bound`

## References

* Konstantinos Panagiotou, Leon Ramzews, *Cluster Statistics in Expansive Combinatorial
  Structures*, arXiv:2208.00925 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### Shared Elementary Helpers -/

private lemma one_sub_exp_neg_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))

private lemma exp_sub_one_eq (u : ℝ) : Real.exp u - 1 = Real.exp u * (1 - Real.exp (-u)) := by
  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma isEquivalent_of_tendsto_div_const {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) : f ~[l] (fun x ↦ c * g x) :=
  isEquivalent_of_tendsto_one <| (div_self hc ▸ h.div_const c).congr fun x ↦ by
    dsimp only [Pi.div_apply]; rw [div_div, mul_comm (g x) c]

private lemma div_one_add_le_one_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ 1 - Real.exp (-u) := by
  have h1 : 0 < 1 + u := by linarith
  have := Real.exp_neg u ▸ inv_anti₀ h1 (by linarith [Real.add_one_le_exp u])
  linarith [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp [h1.ne']; ring]

private lemma inv_one_sub_exp_neg_half_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 - Real.exp (-(x / 2)))⁻¹ ≤ 3 * x⁻¹ := by
  have hlow : x / 3 ≤ 1 - Real.exp (-(x / 2)) :=
    (by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith :
      x / 3 ≤ (x / 2) / (1 + x / 2)).trans (div_one_add_le_one_sub_exp_neg (by linarith))
  simpa [inv_div, div_eq_mul_inv] using inv_anti₀ (by linarith : (0 : ℝ) < x / 3) hlow

private lemma one_le_div_one_sub_exp_neg {u : ℝ} (hu : 0 < u) : 1 ≤ u / (1 - Real.exp (-u)) :=
  (one_le_div (one_sub_exp_neg_pos hu)).mpr (by linarith [Real.add_one_le_exp (-u)])

private lemma div_one_sub_exp_neg_le_exp {u : ℝ} (hu : 0 < u) :
    u / (1 - Real.exp (-u)) ≤ Real.exp u := by
  rw [div_le_iff₀ (one_sub_exp_neg_pos hu), ← exp_sub_one_eq]; linarith [Real.add_one_le_exp u]

private lemma one_sub_exp_neg_rpow_neg_le {u c : ℝ} (hc : 0 < c) (hcu : c ≤ u) (β : ℝ) :
    ((1 - Real.exp (-u)) ^ β)⁻¹ ≤ max 1 (((1 - Real.exp (-c)) ^ β)⁻¹) := by
  have hc1 := one_sub_exp_neg_pos hc
  have hu1 : 1 - Real.exp (-c) ≤ 1 - Real.exp (-u) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hcu)) 1
  rcases le_total 0 β with hβ | hβ
  · exact (inv_anti₀ (Real.rpow_pos_of_pos hc1 β) (Real.rpow_le_rpow hc1.le hu1 hβ)).trans
      (le_max_right _ _)
  · have hle := Real.rpow_le_rpow_of_nonpos (hc1.trans_le hu1)
      (by linarith [Real.exp_pos (-u)] : 1 - Real.exp (-u) ≤ (1 : ℝ)) hβ
    rw [Real.one_rpow] at hle; exact (inv_le_one_of_one_le₀ hle).trans (le_max_left _ _)

private lemma one_sub_exp_neg_rpow_neg_le_small {u A : ℝ} (hu0 : 0 < u) (huA : u ≤ A - 1) (β : ℝ) :
    ((1 - Real.exp (-u)) ^ β)⁻¹ ≤ max 1 (A ^ β) * u ^ (-β) := by
  rcases le_total 0 β with hβ | hβ
  · have hA : 0 < A := by linarith
    have hlow : u / A ≤ 1 - Real.exp (-u) := (div_le_div_of_nonneg_left hu0.le (by linarith)
      (by linarith)).trans (div_one_add_le_one_sub_exp_neg hu0.le)
    have h1 := inv_anti₀ (Real.rpow_pos_of_pos (div_pos hu0 hA) β)
      (Real.rpow_le_rpow (div_pos hu0 hA).le hlow hβ)
    rw [Real.div_rpow hu0.le hA.le, inv_div, div_eq_mul_inv, ← Real.rpow_neg hu0.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu0.le _))
  · have h1 := inv_anti₀ (Real.rpow_pos_of_pos hu0 β) (Real.rpow_le_rpow_of_nonpos
      (one_sub_exp_neg_pos hu0) (by linarith [Real.add_one_le_exp (-u)]) hβ)
    rw [← Real.rpow_neg hu0.le] at h1
    exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hu0.le _) (le_max_left _ _))

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
      ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg (0 : ℝ)))
  simpa [sub_zero, div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ hx.ne'))

private lemma exists_const_rpow_mul_exp_neg_le (M : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ u ≥ 0, (1 + u) ^ M * Real.exp (-c * u) ≤ C := by
  let n : ℕ := ⌈max M 0⌉₊
  refine ⟨Real.exp c * (n.factorial : ℝ) / c ^ n, by positivity, fun u hu ↦ ?_⟩
  have hpow : (1 + u) ^ M ≤ (1 + u) ^ n := Real.rpow_natCast (1 + u) n ▸
    Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_max_left M 0).trans (Nat.le_ceil _))
  have hexp := Real.pow_div_factorial_le_exp (c * (1 + u)) (by positivity) n
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)),
    show c * (1 + u) = c + c * u by ring, Real.exp_add] at hexp
  have h1 := mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (-c * u))
  have hec : Real.exp (c * u) * Real.exp (-c * u) = 1 := by
    rw [← Real.exp_add, show c * u + -c * u = 0 by ring, Real.exp_zero]
  rw [show Real.exp c * Real.exp (c * u) * (n.factorial : ℝ) * Real.exp (-c * u) =
    Real.exp c * (n.factorial : ℝ) * (Real.exp (c * u) * Real.exp (-c * u)) by ring, hec,
    mul_one, mul_assoc] at h1
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans
    ((le_div_iff₀' (pow_pos hc n)).mpr h1)

private lemma integrableOn_rpow_mul_exp_neg_Ioi_pos {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ γ * Real.exp (-x)) (Ioi c) volume := by
  refine (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := max γ 0 + 1)
      (by linarith [le_max_right γ 0]) zero_lt_one).mono_set (Ioi_subset_Ioi hc.le)).const_mul
      (c ^ (γ - max γ 0))).mono'
    (((continuousOn_id.rpow_const fun _ (hx : c < _) ↦ Or.inl (hc.trans hx).ne').mul
      continuousOn_id.neg.rexp).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : c < x) ↦ ?_)
  have hx0 : 0 < x := hc.trans hx
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx0 γ) (Real.exp_pos _)),
    add_sub_cancel_right, one_mul]
  have hle := Real.rpow_le_rpow_of_exponent_le ((one_le_div hc).mpr hx.le) (le_max_left γ 0)
  rw [Real.div_rpow hx0.le hc.le, Real.div_rpow hx0.le hc.le,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hc _)] at hle
  have : x ^ γ ≤ c ^ (γ - max γ 0) * x ^ max γ 0 := by
    rw [Real.rpow_sub hc, div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hc _)]; linarith
  nlinarith [Real.exp_pos (-x)]

private lemma rpow_le_one_add_max {u : ℝ} (hu : 1 ≤ u) (γ : ℝ) : u ^ γ ≤ (1 + u) ^ max γ 0 :=
  (Real.rpow_le_rpow_of_exponent_le hu (le_max_left γ 0)).trans
    (Real.rpow_le_rpow (zero_le_one.trans hu) (by linarith) (le_max_right γ 0))

private lemma summable_rpow_mul_exp_nat (α : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ α * Real.exp (-χ * (k : ℝ))) := by
  obtain ⟨C, _, hC⟩ := exists_const_rpow_mul_exp_neg_le (max α 0) (half_pos hχ)
  refine Summable.of_norm_bounded_eventually_nat ((summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (by linarith : -(χ / 2) < 0))).mul_left C)
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hk0 _) (Real.exp_pos _)),
    ← Real.exp_natCast_mul, show Real.exp (-χ * (k : ℝ)) = Real.exp (-(χ / 2) * (k : ℝ)) *
      Real.exp ((k : ℝ) * -(χ / 2)) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (rpow_le_one_add_max (by exact_mod_cast hk) α) (Real.exp_nonneg _)).trans (hC _ hk0.le))
    (Real.exp_nonneg _)

private lemma IsSlowlyVarying.exists_linear_potter {h : ℝ → ℝ} (hh : IsSlowlyVarying h)
    (hmeas : Measurable h) :
    ∃ T > 0, (∀ x ≥ T, 0 < h x) ∧ ∀ x ≥ T, ∀ y ≥ x, h y / h x ≤ 2 * (y / x) := by
  obtain ⟨T, hT, hpos, hpot⟩ := hh.exists_potter_bound hmeas one_lt_two zero_lt_one
  refine ⟨T, hT, hpos, fun x hx y hxy ↦ ?_⟩
  have h1 := hpot x hx y (hx.trans hxy)
  rwa [max_rpow_eq_of_one_le ((one_le_div (hT.trans_le hx)).mpr hxy) zero_lt_one,
    Real.rpow_one] at h1

private lemma IsSlowlyVarying.tendsto_div_comp {ι : Type*} {l : Filter ι} {h : ℝ → ℝ}
    (hh : IsSlowlyVarying h) (hmeas : Measurable h) {c x : ι → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : Tendsto c l (𝓝 c₀)) (hx : Tendsto x l atTop) :
    Tendsto (fun i ↦ h (c i * x i) / h (x i)) l (𝓝 1) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hh.tendstoUniformlyOn_div hmeas (half_pos hc₀) (b := 2 * c₀))
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hc.eventually (Ioo_mem_nhds (half_lt_self hc₀) (show c₀ < 2 * c₀ by linarith)),
    hx.eventually (hunif ε hε)] with i hci hxi
  exact dist_comm (1 : ℝ) _ ▸ hxi (c i) ⟨hci.1.le, hci.2.le⟩

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, f (i + 1) = ∑ k ∈ Finset.Icc 1 N, f k :=
  Finset.sum_nbij (· + 1)
    (fun _ hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr
      (by have := Finset.mem_Icc.mp hk; omega), Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩)
    (fun _ _ ↦ rfl)

private lemma setIntegral_Ioi_pos_of_pos {f : ℝ → ℝ} {c : ℝ}
    (hf : IntegrableOn f (Ioi c) volume) (hpos : ∀ x > c, 0 < f x) : 0 < ∫ x in Ioi c, f x :=
  (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun x hx ↦ (hpos x hx).le) hf).mpr <| lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact
      ENNReal.zero_lt_top) (measure_mono fun x hx ↦ ⟨(hpos x hx).ne', hx⟩)

/-! ### 1. Discrete Karamata Abelian Theorem -/

/-- For a Borel measurable slowly varying function $h$, any $\alpha \in \mathbb{R}$, and
$\chi > 0$, the series $\sum_{k \in \mathbb{N}} h(k) k^{\alpha - 1} \mathrm{e}^{-\chi k}$
is summable. -/
theorem IsSlowlyVarying.summable_nat_rpow_mul_exp {h : ℝ → ℝ} (hh : IsSlowlyVarying h)
    (hmeas : Measurable h) (α : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    Summable (fun k : ℕ ↦ h (k : ℝ) * (k : ℝ) ^ (α - 1) * Real.exp (-χ * (k : ℝ))) := by
  obtain ⟨T, hT, hpos, hpot⟩ := hh.exists_linear_potter hmeas
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_rpow_mul_exp_nat α hχ).mul_left (2 * h T / T))
    ((eventually_ge_atTop ⌈max T 1⌉₊).mono fun k hk ↦ ?_)
  have hk_T : T ≤ (k : ℝ) := (le_max_left T 1).trans ((Nat.le_ceil _).trans (by exact_mod_cast hk))
  have hk0 : (0 : ℝ) < (k : ℝ) := hT.trans_le hk_T
  have hhk : h (k : ℝ) ≤ 2 * h T / T * (k : ℝ) := by
    have := (div_le_iff₀ (hpos T le_rfl)).mp (hpot T le_rfl (k : ℝ) hk_T)
    linarith [show 2 * ((k : ℝ) / T) * h T = 2 * h T / T * (k : ℝ) by ring]
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos (hpos _ hk_T)
    (Real.rpow_pos_of_pos hk0 _)) (Real.exp_pos _)),
    show 2 * h T / T * ((k : ℝ) ^ α * Real.exp (-χ * (k : ℝ))) =
      2 * h T / T * (k : ℝ) * (k : ℝ) ^ (α - 1) * Real.exp (-χ * (k : ℝ)) by
      rw [mul_assoc (2 * h T / T), mul_comm (k : ℝ), ← Real.rpow_add_one hk0.ne',
        sub_add_cancel, mul_assoc]]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hhk (Real.rpow_nonneg hk0.le _)) (Real.exp_nonneg _)

/-- For a Borel measurable slowly varying function $h$, any $\alpha \in \mathbb{R}$, and
$\chi > 0$, the positive-integer series $\sum_{k \ge 1} h(k) k^{\alpha - 1} \mathrm{e}^{-\chi k}$
is summable. -/
theorem IsSlowlyVarying.summable_rpow_mul_exp {h : ℝ → ℝ} (hh : IsSlowlyVarying h)
    (hmeas : Measurable h) (α : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    Summable (fun k : ℕ+ ↦ h (k : ℝ) * (k : ℝ) ^ (α - 1) * Real.exp (-χ * (k : ℝ))) :=
  (hh.summable_nat_rpow_mul_exp hmeas α hχ).comp_injective PNat.coe_injective

/-- **Discrete Karamata Abelian Theorem**: if $h$ is Borel measurable and slowly varying at
$+\infty$ and $\alpha > 0$, then $\sum_{k \ge 1} h(k) k^{\alpha - 1} \mathrm{e}^{-\chi k} \sim
\Gamma(\alpha) h(\chi^{-1}) \chi^{-\alpha}$ as $\chi \to 0^+$. -/
theorem IsSlowlyVarying.isEquivalent_tsum_rpow_mul_exp {h : ℝ → ℝ} (hh : IsSlowlyVarying h)
    (hmeas : Measurable h) {α : ℝ} (hα : 0 < α) :
    (fun χ : ℝ ↦ ∑' k : ℕ+, h (k : ℝ) * (k : ℝ) ^ (α - 1) * Real.exp (-χ * (k : ℝ))) ~[𝓝[>] 0]
      (fun χ : ℝ ↦ Real.Gamma α * h χ⁻¹ * χ ^ (-α)) := by
  let f : ℝ → ℝ := fun t ↦ if 1 ≤ t then h (⌊t⌋₊ : ℝ) * (⌊t⌋₊ : ℝ) ^ (α - 1) else 0
  have hfl_meas : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp Nat.measurable_floor
  have hloc : LocallyIntegrableOn f (Ici 0) volume := by
    rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]; intro K _ hKc
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℝ)
    refine (integrableOn_const (hs := hKc.measure_lt_top.ne)
      (C := ∑ k ∈ Finset.range (⌊max R 0⌋₊ + 1), |h (k : ℝ) * (k : ℝ) ^ (α - 1)|)).mono'
      (((hmeas.comp hfl_meas).mul (hfl_meas.pow_const (α - 1))).ite measurableSet_Ici
        measurable_const).aestronglyMeasurable
      ((ae_restrict_mem hKc.measurableSet).mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [f]; split_ifs with h1
    · have htR : t ≤ max R 0 := by
        have := Metric.mem_closedBall.mp (hR ht); rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self t).trans (this.trans (le_max_left R 0))
      exact Finset.single_le_sum (f := fun k : ℕ ↦ |h (k : ℝ) * (k : ℝ) ^ (α - 1)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono htR)))
    · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hfeq : f ~[atTop] (fun t ↦ t ^ (α - 1) * h t) := by
    rw [isEquivalent_iff_tendsto_one <| (eventually_gt_atTop (0 : ℝ)).mp <|
      hh.eventually_ne_zero.mono fun _ hht ht ↦ mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hht]
    have hc_lim : Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t : ℝ ↦ 1 - t⁻¹) (h := fun _ ↦ 1)
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero)
        tendsto_const_nhds ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
          have ht0 : 0 < t := zero_lt_one.trans_le ht
          rw [show (1 : ℝ) - t⁻¹ = (t - 1) / t by field_simp [ht0.ne']]
          exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one t]) ht0.le)
        ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
          (div_le_one (zero_lt_one.trans_le ht)).mpr (Nat.floor_le (by linarith)))
    have hpow : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ : ℝ) / t) ^ (α - 1)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const (1 : ℝ) (α - 1) (Or.inl one_ne_zero)).tendsto.comp hc_lim
    have hh_lim : Tendsto (fun t : ℝ ↦ h (⌊t⌋₊ : ℝ) / h t) atTop (𝓝 1) :=
      (hh.tendsto_div_comp hmeas zero_lt_one hc_lim tendsto_id).congr' <|
        (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
          dsimp only [id_eq]; rw [div_mul_cancel₀ _ ht.ne']
    exact (mul_one (1 : ℝ) ▸ hh_lim.mul hpow).congr' <| (eventually_ge_atTop (1 : ℝ)).mono
      fun t ht ↦ by
        dsimp only [Pi.div_apply, f]
        rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim,
          Real.div_rpow (Nat.cast_nonneg _) (zero_lt_one.trans_le ht).le]; ring
  have h_abel := hh.isEquivalent_integral_exp_neg_mul hmeas (ρ := α - 1) (by linarith) hloc hfeq
  rw [sub_add_cancel] at h_abel
  have h_eq : (fun χ : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-χ * t) * f t) =ᶠ[𝓝[>] 0]
      (fun χ : ℝ ↦ ((1 - Real.exp (-χ)) / χ) *
        ∑' k : ℕ+, h (k : ℝ) * (k : ℝ) ^ (α - 1) * Real.exp (-χ * (k : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with χ (hχ : 0 < χ)
    have h_int := hh.integrableOn_exp_neg_mul_of_isBigO hmeas hloc hfeq.isBigO hχ
    have h_union : Ici (1 : ℝ) = ⋃ k : ℕ+, Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext t; simp only [mem_Ici, mem_iUnion, mem_Ico]
      exact ⟨fun ht ↦ ⟨⟨⌊t⌋₊, Nat.floor_pos.mpr ht⟩, Nat.floor_le (by linarith),
        Nat.lt_floor_add_one t⟩,
        fun ⟨k, hk1, _⟩ ↦ (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast k.pos).trans hk1⟩
    have h_disj : Pairwise (Function.onFun Disjoint fun k : ℕ+ ↦ Ico (k : ℝ) ((k : ℝ) + 1)) :=
      fun i j hij ↦ Set.disjoint_left.mpr fun t hti htj ↦ hij <| PNat.eq <|
        ((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hti.1)).mpr hti).symm.trans
          ((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans htj.1)).mpr htj)
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, setIntegral_union (disjoint_left.mpr fun _
        (h1 : _ ∈ Ioo (0 : ℝ) 1) (h2 : _ ∈ Ici (1 : ℝ)) ↦ not_lt_of_ge h2 h1.2) measurableSet_Ici
        (h_int.mono_set Ioo_subset_Ioi_self) (h_int.mono_set (Ici_subset_Ioi.mpr zero_lt_one)),
      setIntegral_eq_zero_of_forall_eq_zero
        (fun t ht ↦ by dsimp only [f]; simp [not_le_of_gt ht.2]),
      zero_add, h_union, integral_iUnion (fun _ ↦ measurableSet_Ico) h_disj
        (h_union ▸ h_int.mono_set (Ici_subset_Ioi.mpr zero_lt_one)), ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hcongr : ∫ t in Ico (k : ℝ) ((k : ℝ) + 1), Real.exp (-χ * t) * f t =
        (∫ t in (k : ℝ)..((k : ℝ) + 1), Real.exp (-χ * t)) * (h (k : ℝ) * (k : ℝ) ^ (α - 1)) := by
      rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by linarith),
        setIntegral_congr_set Ico_ae_eq_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioc <|
        (show ∀ᵐ t ∂volume, t ≠ (k : ℝ) + 1 from by rw [ae_iff]; simp).mono fun t hne ht ↦ ?_
      have ht' : t ∈ Ico (k : ℝ) ((k : ℝ) + 1) := ⟨ht.1.le, lt_of_le_of_ne ht.2 hne⟩
      have hfl : ⌊t⌋₊ = (k : ℕ) := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans ht'.1)).mpr ht'
      dsimp only [f]; simp [(show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast k.pos).trans ht'.1, hfl]
    have h_exp : ∫ t in (k : ℝ)..((k : ℝ) + 1), Real.exp (-χ * t) =
        ((1 - Real.exp (-χ)) / χ) * Real.exp (-χ * (k : ℝ)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ ↦ Real.exp (-χ * y) / (-χ)) (f' := fun y : ℝ ↦ Real.exp (-χ * y))
        (a := (k : ℝ)) (b := (k : ℝ) + 1)
        (fun t _ ↦ by
          have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-χ * y)) (-χ * Real.exp (-χ * t)) t := by
            simpa [Function.comp_def, mul_comm] using
              (Real.hasDerivAt_exp (-χ * t)).comp t ((hasDerivAt_id t).const_mul (-χ))
          convert h1.div_const (-χ) using 1
          field_simp [hχ.ne'])
        ((continuous_const.mul continuous_id).rexp.intervalIntegrable _ _)
      rw [hftc, show -χ * ((k : ℝ) + 1) = -χ * (k : ℝ) + (-χ) by ring, Real.exp_add]
      field_simp [hχ.ne']; ring
    rw [hcongr, h_exp]; ring
  have h2 : (fun χ : ℝ ↦ (1 - Real.exp (-χ)) / χ) ~[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isEquivalent_of_tendsto_one (tendsto_one_sub_exp_neg_div.congr fun x ↦ by
      dsimp only [Pi.div_apply]; rw [div_one])
  exact ((EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ (one_mul _).symm).trans
    (h2.symm.mul IsEquivalent.refl)).trans (((EventuallyEq.isEquivalent h_eq.symm).trans
    h_abel).trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring))

/-- Power-shifted Discrete Karamata Abelian Theorem: for a Borel measurable slowly varying
function $h$, $\alpha > 0$, and $s \in \mathbb{N}$,
$\sum_{k \ge 1} k^s h(k) k^{\alpha - 1} \mathrm{e}^{-\chi k} \sim
\Gamma(\alpha + s) h(\chi^{-1}) \chi^{-(\alpha + s)}$ as $\chi \to 0^+$. -/
theorem IsSlowlyVarying.isEquivalent_tsum_pow_mul_rpow_mul_exp {h : ℝ → ℝ}
    (hh : IsSlowlyVarying h) (hmeas : Measurable h) {α : ℝ} (hα : 0 < α) (s : ℕ) :
    (fun χ : ℝ ↦ ∑' k : ℕ+,
        (k : ℝ) ^ s * h (k : ℝ) * (k : ℝ) ^ (α - 1) * Real.exp (-χ * (k : ℝ))) ~[𝓝[>] 0]
      (fun χ : ℝ ↦ Real.Gamma (α + s) * h χ⁻¹ * χ ^ (-(α + s))) := by
  refine (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ tsum_congr fun k ↦ ?_).trans
    (hh.isEquivalent_tsum_rpow_mul_exp hmeas (by positivity : 0 < α + (s : ℝ)))
  rw [← Real.rpow_natCast (k : ℝ) s, mul_comm ((k : ℝ) ^ (s : ℝ)) (h (k : ℝ)),
    mul_assoc (h (k : ℝ)), ← Real.rpow_add (Nat.cast_pos.mpr k.pos),
    show (s : ℝ) + (α - 1) = α + (s : ℝ) - 1 by ring]

/-! ### 2. Moving-Cutoff Slowly Varying Gamma Integral Asymptotics and Discrete Tail Bound -/

/-- **Moving-cutoff slowly varying Gamma integral asymptotics (finite cutoff limit)**: if $h$ is
Borel measurable and slowly varying at $+\infty$, $\gamma \in \mathbb{R}$, $b_n \to b_0 > 0$, and
$b_n t_n \to +\infty$, then $\int_{b_n}^{\infty} h(x t_n) x^\gamma \mathrm{e}^{-x}\,\mathrm{d}x
\sim h(b_n t_n) \int_{b_n}^{\infty} x^\gamma \mathrm{e}^{-x}\,\mathrm{d}x$ as $n \to \infty$. -/
theorem IsSlowlyVarying.isEquivalent_setIntegral_Ioi_rpow_exp_of_tendsto_nhds {h : ℝ → ℝ}
    (hh : IsSlowlyVarying h) (hmeas : Measurable h) (γ : ℝ) {b t : ℕ → ℝ} {b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : Tendsto b atTop (𝓝 b₀))
    (hbt : Tendsto (fun n ↦ b n * t n) atTop atTop) :
    (fun n ↦ ∫ x in Ioi (b n), h (x * t n) * x ^ γ * Real.exp (-x)) ~[atTop]
      (fun n ↦ h (b n * t n) * ∫ x in Ioi (b n), x ^ γ * Real.exp (-x)) := by
  let c : ℝ := b₀ / 2; have hc : 0 < c := half_pos hb₀; have hcb₀ : c < b₀ := half_lt_self hb₀
  let μ : Measure ℝ := volume.restrict (Ioi c)
  have hI_pos : 0 < ∫ x in Ioi b₀, x ^ γ * Real.exp (-x) :=
    setIntegral_Ioi_pos_of_pos (integrableOn_rpow_mul_exp_neg_Ioi_pos hb₀ γ)
      fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (hb₀.trans hx) γ) (Real.exp_pos _)
  have h_conv (L : ℝ → ℝ) (hL : IsSlowlyVarying L) (hLmeas : Measurable L) :
      Tendsto (fun n ↦ (∫ x in Ioi (b n), L (x * t n) * x ^ γ * Real.exp (-x)) / L (b n * t n))
        atTop (𝓝 (∫ x in Ioi b₀, x ^ γ * Real.exp (-x))) := by
    obtain ⟨TL, hTL, hposL, hpotL⟩ := hL.exists_linear_potter hLmeas
    let F : ℕ → ℝ → ℝ := fun n x ↦
      (Ioi (b n)).indicator (fun x ↦ (L (x * t n) / L (b n * t n)) * x ^ γ * Real.exp (-x)) x
    have hF_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ := Eventually.of_forall fun n ↦
      ((((hLmeas.comp (measurable_id.mul_const (t n))).div_const _).mul
        (measurable_id.pow_const γ)).mul measurable_id.neg.exp).indicator
        measurableSet_Ioi |>.aestronglyMeasurable
    have hF_le : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖ ≤ (2 / c) * (x ^ (γ + 1) * Real.exp (-x)) := by
      filter_upwards [hb.eventually (Ioi_mem_nhds hcb₀),
        hbt.eventually (eventually_ge_atTop TL)] with n hbn hbtn
      have hbn0 : 0 < b n := hc.trans hbn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : c < x)
      have hx0 : 0 < x := hc.trans hx
      dsimp only [F]; by_cases hmem : b n < x
      · rw [indicator_of_mem (s := Ioi (b n)) hmem]
        have hxt_eq : x * t n = (x / b n) * (b n * t n) := by field_simp [hbn0.ne']
        have hxt_ge : b n * t n ≤ x * t n := hxt_eq ▸
          le_mul_of_one_le_left (hTL.trans_le hbtn).le ((one_le_div hbn0).mpr hmem.le)
        have hLp := hpotL (b n * t n) hbtn (x * t n) hxt_ge
        rw [hxt_eq, mul_div_cancel_right₀ _ (hTL.trans_le hbtn).ne', ← hxt_eq] at hLp
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos (div_pos (hposL _ (hbtn.trans hxt_ge))
          (hposL _ hbtn)) (Real.rpow_pos_of_pos hx0 γ)) (Real.exp_pos _)),
          show (2 / c) * (x ^ (γ + 1) * Real.exp (-x)) = ((2 / c) * x) * x ^ γ * Real.exp (-x) by
            rw [mul_assoc (2 / c), mul_comm x, ← Real.rpow_add_one hx0.ne', mul_assoc]]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hLp.trans <| by
          have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 * x by positivity) hc hbn.le
          linarith [show 2 * (x / b n) = (2 * x) / b n by ring,
            show (2 / c) * x = (2 * x) / c by ring])
          (Real.rpow_nonneg hx0.le γ)) (Real.exp_nonneg _)
      · rw [indicator_of_notMem (s := Ioi (b n)) hmem, norm_zero]; positivity
    have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop
        (𝓝 ((Ioi b₀).indicator (fun x ↦ x ^ γ * Real.exp (-x)) x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (show ∀ᵐ x ∂volume, x ≠ b₀ from by rw [ae_iff]; simp)] with x _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [indicator_of_notMem (not_lt_of_ge hlt.le)]
        exact tendsto_const_nhds.congr' <| (hb.eventually (Ioi_mem_nhds hlt)).mono fun n hbn ↦ by
          dsimp only [F]; rw [indicator_of_notMem (not_lt_of_ge hbn.le)]
      · rw [indicator_of_mem (s := Ioi b₀) hgt]
        have hL_lim : Tendsto (fun n ↦ L (x * t n) / L (b n * t n)) atTop (𝓝 1) :=
          (hL.tendsto_div_comp hLmeas (div_pos (hb₀.trans hgt) hb₀)
            (tendsto_const_nhds.div hb hb₀.ne') hbt).congr' <|
            (hb.eventually (Ioi_mem_nhds hcb₀)).mono fun n hbn ↦ by
              dsimp only [Pi.div_apply]
              rw [show x / b n * (b n * t n) = x * t n by field_simp [(hc.trans hbn).ne']]
        exact (one_mul (x ^ γ) ▸ (hL_lim.mul_const (x ^ γ)).mul_const (Real.exp (-x))).congr' <|
          (hb.eventually (Iio_mem_nhds hgt)).mono fun n hbn ↦ by
            dsimp only [F]; rw [indicator_of_mem (s := Ioi (b n)) hbn]
    have hdct := tendsto_integral_filter_of_dominated_convergence _ hF_meas hF_le
      ((integrableOn_rpow_mul_exp_neg_Ioi_pos hc (γ + 1)).const_mul (2 / c)) hF_lim
    rw [show ∫ x, (Ioi b₀).indicator (fun x ↦ x ^ γ * Real.exp (-x)) x ∂μ =
        ∫ x in Ioi b₀, x ^ γ * Real.exp (-x) by
      dsimp only [μ]; rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi hcb₀.le)]] at hdct
    refine hdct.congr' <| (hb.eventually (Ioi_mem_nhds hcb₀)).mono fun n hbn ↦ ?_
    dsimp only [F, μ]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hbn.le),
      ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have h2 := h_conv (fun _ ↦ 1) (isSlowlyVarying_const zero_lt_one) measurable_const
  simp only [one_mul, div_one] at h2
  exact isEquivalent_of_tendsto_one
    ((div_self hI_pos.ne' ▸ (h_conv h hh hmeas).div h2 hI_pos.ne').congr fun n ↦ by
      dsimp only [Pi.div_apply]; rw [div_div, mul_comm (h (b n * t n))])

private lemma isEquivalent_setIntegral_Ioi_rpow_exp_atTop_aux {h : ℝ → ℝ}
    (hh : IsSlowlyVarying h) (hmeas : Measurable h) (γ : ℝ) {b t : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) (hbt : Tendsto (fun n ↦ b n * t n) atTop atTop) :
    (fun n ↦ ∫ x in Ioi (b n), h (x * t n) * x ^ γ * Real.exp (-x)) ~[atTop]
      (fun n ↦ h (b n * t n) * (b n) ^ γ * Real.exp (-b n)) := by
  obtain ⟨T, hT, hpos, hpot⟩ := hh.exists_linear_potter hmeas
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n u ↦
    (h ((1 + u / b n) * (b n * t n)) / h (b n * t n)) * (1 + u / b n) ^ γ * Real.exp (-u)
  let bound : ℝ → ℝ := fun u ↦ 2 * ((1 + u) ^ (max γ 0 + 1) * Real.exp (-u))
  have h_bound_int : Integrable bound μ := by
    have hcomp : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (max γ 0 + 1) * Real.exp (-(1 + u)))
        (Ioi 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine (((integrable_indicator_iff measurableSet_Ioi).mpr
        (integrableOn_rpow_mul_exp_neg_Ioi_pos zero_lt_one (max γ 0 + 1))).comp_add_left 1).congr
        (Eventually.of_forall fun u ↦ by
          change (Ioi (1 : ℝ)).indicator _ (1 + u) = (Ioi (0 : ℝ)).indicator _ u
          by_cases hu : 0 < u <;> simp [indicator, hu])
    refine (hcomp.const_mul (2 * Real.exp 1)).congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only [bound]
    rw [show -(1 + u) = -1 + (-u) by ring, Real.exp_add,
      show 2 * Real.exp 1 * ((1 + u) ^ (max γ 0 + 1) * (Real.exp (-1) * Real.exp (-u))) =
        (Real.exp 1 * Real.exp (-1)) * (2 * ((1 + u) ^ (max γ 0 + 1) * Real.exp (-u))) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hF_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ := Eventually.of_forall fun n ↦
    ((((hmeas.comp (((measurable_const.add (measurable_id.div_const (b n))).mul_const
      (b n * t n)))).div_const _).mul
      ((measurable_const.add (measurable_id.div_const (b n))).pow_const γ)).mul
      measurable_id.neg.exp).aestronglyMeasurable
  have hF_le : ∀ᶠ n in atTop, ∀ᵐ u ∂μ, ‖F n u‖ ≤ bound u := by
    filter_upwards [hb.eventually (eventually_ge_atTop (1 : ℝ)),
      hbt.eventually (eventually_ge_atTop T)] with n hbn hbtn
    have hbn0 : 0 < b n := zero_lt_one.trans_le hbn; have hbt0 : 0 < b n * t n := hT.trans_le hbtn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hu1 : 1 ≤ 1 + u / b n := by linarith [div_pos hu hbn0]
    have hu_le : 1 + u / b n ≤ 1 + u := by linarith [div_le_self hu.le hbn]
    have harg : b n * t n ≤ (1 + u / b n) * (b n * t n) := le_mul_of_one_le_left hbt0.le hu1
    have hLp := hpot (b n * t n) hbtn _ harg; rw [mul_div_cancel_right₀ _ hbt0.ne'] at hLp
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos (div_pos (hpos _ (hbtn.trans harg))
      (hpos _ hbtn)) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu1) γ)) (Real.exp_pos _))]
    dsimp only [F, bound]
    rw [show 2 * ((1 + u) ^ (max γ 0 + 1) * Real.exp (-u)) =
      (2 * (1 + u)) * (1 + u) ^ max γ 0 * Real.exp (-u) by
      rw [Real.rpow_add_one (by linarith : (1 + u : ℝ) ≠ 0)]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hLp.trans
      (mul_le_mul_of_nonneg_left hu_le two_pos.le))
      ((Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left γ 0)).trans
        (Real.rpow_le_rpow (zero_lt_one.trans_le hu1).le hu_le (le_max_right γ 0)))
      (Real.rpow_nonneg (zero_lt_one.trans_le hu1).le γ) (by positivity)) (Real.exp_nonneg _)
  have hF_lim : ∀ᵐ u ∂μ, Tendsto (fun n ↦ F n u) atTop (𝓝 (Real.exp (-u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have h1u : Tendsto (fun n ↦ 1 + u / b n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hb)
    have hpow : Tendsto (fun n ↦ (1 + u / b n) ^ γ) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const (1 : ℝ) γ (Or.inl one_ne_zero)).tendsto.comp h1u
    simpa only [one_mul] using
      ((hh.tendsto_div_comp hmeas zero_lt_one h1u hbt).mul hpow).mul_const (Real.exp (-u))
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le h_bound_int
    hF_lim
  rw [show ∫ u, Real.exp (-u) ∂μ = 1 by simpa [μ] using integral_exp_neg_Ioi_zero] at hdct
  refine isEquivalent_of_tendsto_one (hdct.congr' ?_)
  filter_upwards [hb.eventually (eventually_ge_atTop (1 : ℝ)),
    hbt.eventually (eventually_ge_atTop T)] with n hbn hbtn
  have hbn0 : 0 < b n := zero_lt_one.trans_le hbn
  dsimp only [Pi.div_apply, μ, F]
  rw [show ∫ x in Ioi (b n), h (x * t n) * x ^ γ * Real.exp (-x) =
      ∫ u in Ioi (0 : ℝ), h ((b n + u) * t n) * (b n + u) ^ γ * Real.exp (-(b n + u)) by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (μ := volume) ((Ioi (b n)).indicator _) (b n)]
    congr 1; ext u; by_cases hu : 0 < u <;> simp [indicator, hu], ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [show (b n + u) * t n = (1 + u / b n) * (b n * t n) by field_simp [hbn0.ne'],
    show (b n + u) ^ γ = (b n) ^ γ * (1 + u / b n) ^ γ by
      rw [show b n + u = b n * (1 + u / b n) by field_simp [hbn0.ne'],
        Real.mul_rpow hbn0.le (by positivity)], neg_add, Real.exp_add]
  field_simp [(hpos _ hbtn).ne', (Real.rpow_pos_of_pos hbn0 γ).ne', (Real.exp_pos (-b n)).ne']

/-- Asymptotics of the incomplete Gamma integral at $+\infty$ for arbitrary $\gamma \in \mathbb{R}$:
if $b_n \to +\infty$, then $\int_{b_n}^{\infty} x^\gamma \mathrm{e}^{-x}\,\mathrm{d}x \sim
b_n^\gamma \mathrm{e}^{-b_n}$. -/
theorem isEquivalent_setIntegral_Ioi_rpow_exp_atTop (γ : ℝ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) :
    (fun n ↦ ∫ x in Ioi (b n), x ^ γ * Real.exp (-x)) ~[atTop]
      (fun n ↦ (b n) ^ γ * Real.exp (-b n)) := by
  simpa only [one_mul, mul_one] using isEquivalent_setIntegral_Ioi_rpow_exp_atTop_aux
    (h := fun _ ↦ 1) (isSlowlyVarying_const zero_lt_one) measurable_const γ (t := fun _ ↦ 1) hb
    (by simpa only [mul_one] using hb)

/-- **Moving-cutoff slowly varying Gamma integral asymptotics (diverging cutoff)**: if $h$ is
Borel measurable and slowly varying at $+\infty$, $\gamma \in \mathbb{R}$, $b_n \to +\infty$, and
$b_n t_n \to +\infty$, then $\int_{b_n}^{\infty} h(x t_n) x^\gamma \mathrm{e}^{-x}\,\mathrm{d}x
\sim h(b_n t_n) \int_{b_n}^{\infty} x^\gamma \mathrm{e}^{-x}\,\mathrm{d}x$ as $n \to \infty$. -/
theorem IsSlowlyVarying.isEquivalent_setIntegral_Ioi_rpow_exp_of_tendsto_atTop {h : ℝ → ℝ}
    (hh : IsSlowlyVarying h) (hmeas : Measurable h) (γ : ℝ) {b t : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) (hbt : Tendsto (fun n ↦ b n * t n) atTop atTop) :
    (fun n ↦ ∫ x in Ioi (b n), h (x * t n) * x ^ γ * Real.exp (-x)) ~[atTop]
      (fun n ↦ h (b n * t n) * ∫ x in Ioi (b n), x ^ γ * Real.exp (-x)) :=
  (isEquivalent_setIntegral_Ioi_rpow_exp_atTop_aux hh hmeas γ hb hbt).trans <|
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ mul_assoc _ _ _).trans <|
      (IsEquivalent.refl (u := fun n ↦ h (b n * t n))).mul
        (isEquivalent_setIntegral_Ioi_rpow_exp_atTop γ hb).symm

/-- **Discrete moving-cutoff tail bound**: if $h$ is Borel measurable and slowly varying at
$+\infty$, $\gamma \in \mathbb{R}$, $\beta_n \to 0^+$, and $\beta_n s_n \to +\infty$, then
$\sum_{k > s_n} |h(k)| k^\gamma \mathrm{e}^{-\beta_n k} =
O\bigl(h(s_n) s_n^\gamma \mathrm{e}^{-\beta_n s_n} \beta_n^{-1}\bigr)$ as $n \to \infty$. -/
theorem IsSlowlyVarying.isBigO_tsum_tail_rpow_exp {h : ℝ → ℝ} (hh : IsSlowlyVarying h)
    (hmeas : Measurable h) (γ : ℝ) {β s : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝[>] 0)) (hβs : Tendsto (fun n ↦ β n * s n) atTop atTop) :
    (fun n ↦ ∑' k : ℕ,
        if s n < (k : ℝ) then |h (k : ℝ)| * (k : ℝ) ^ γ * Real.exp (-β n * (k : ℝ)) else 0)
      =O[atTop] (fun n ↦ h (s n) * (s n) ^ γ * Real.exp (-β n * s n) * (β n)⁻¹) := by
  obtain ⟨T, hT, hpos, hpot⟩ := hh.exists_linear_potter hmeas
  let M : ℝ := max γ 0 + 1; have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨C, hC_pos, hC⟩ := exists_const_rpow_mul_exp_neg_le M (by norm_num : (0 : ℝ) < 1 / 2)
  have hs_top : Tendsto s atTop atTop :=
    (hβs.atTop_mul_atTop₀ (tendsto_inv_nhdsGT_zero.comp hβ)).congr' <|
      (hβ.eventually self_mem_nhdsWithin).mono fun n (hβn : 0 < β n) ↦ by
        dsimp only [Function.comp_apply]; field_simp [hβn.ne']
  rw [Asymptotics.isBigO_iff]; refine ⟨6 * 2 ^ M * C, ?_⟩
  filter_upwards [hβ.eventually self_mem_nhdsWithin,
    hβ.eventually (tendsto_nhdsWithin_iff.mp tendsto_id |>.1.eventually (Iio_mem_nhds one_pos)),
    hs_top.eventually (eventually_ge_atTop (max T 1)),
    hβs.eventually (eventually_ge_atTop (1 : ℝ))] with n (hβ0 : 0 < β n) (hβ1 : β n < 1) hsn hβsn
  have hsn_T : T ≤ s n := (le_max_left T 1).trans hsn
  have hsn0 : 0 < s n := zero_lt_one.trans_le ((le_max_right T 1).trans hsn)
  have hbase_pos : 0 < h (s n) * (s n) ^ γ * Real.exp (-β n * s n) :=
    mul_pos (mul_pos (hpos _ hsn_T) (Real.rpow_pos_of_pos hsn0 γ)) (Real.exp_pos _)
  let k₀ : ℕ := ⌊s n⌋₊ + 1
  have hk₀_gt : s n < (k₀ : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (s n)
  have hk₀_le : (k₀ : ℝ) ≤ s n + 1 := by have := Nat.floor_le hsn0.le; push_cast [k₀]; linarith
  have h_shift : (∑' k : ℕ, if s n < (k : ℝ) then
        |h (k : ℝ)| * (k : ℝ) ^ γ * Real.exp (-β n * (k : ℝ)) else 0) =
      ∑' m : ℕ, |h ((k₀ + m : ℕ) : ℝ)| * ((k₀ + m : ℕ) : ℝ) ^ γ *
        Real.exp (-β n * ((k₀ + m : ℕ) : ℝ)) := by
    have hsum_if : Summable (fun k : ℕ ↦ if s n < (k : ℝ) then
        |h (k : ℝ)| * (k : ℝ) ^ γ * Real.exp (-β n * (k : ℝ)) else 0) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ by
        split_ifs with hk
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.rpow_pos_of_pos (hsn0.trans hk) _), add_sub_cancel_right]
        · exact norm_nonneg _) (hh.summable_nat_rpow_mul_exp hmeas (γ + 1) hβ0).norm
    rw [← Summable.sum_add_tsum_nat_add k₀ hsum_if, Finset.sum_eq_zero (fun i hi ↦ by
        simp [not_lt_of_ge <| (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
          (Nat.floor_le hsn0.le)]), zero_add]
    exact tsum_congr fun m ↦ by
      have hgt : s n < ((k₀ + m : ℕ) : ℝ) :=
        hk₀_gt.trans_le (Nat.cast_le.mpr (Nat.le_add_right k₀ m))
      rw [add_comm m k₀, ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]
  have hgeom : Summable (fun m : ℕ ↦ (2 * 2 ^ M * C *
      (h (s n) * (s n) ^ γ * Real.exp (-β n * s n))) * Real.exp (-(β n / 2)) ^ m) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  have hterm (m : ℕ) : |h ((k₀ + m : ℕ) : ℝ)| * ((k₀ + m : ℕ) : ℝ) ^ γ *
      Real.exp (-β n * ((k₀ + m : ℕ) : ℝ)) ≤ (2 * 2 ^ M * C *
        (h (s n) * (s n) ^ γ * Real.exp (-β n * s n))) * Real.exp (-(β n / 2)) ^ m := by
    let x : ℝ := ((k₀ + m : ℕ) : ℝ)
    have hx_gt : s n < x := hk₀_gt.trans_le (Nat.cast_le.mpr (Nat.le_add_right k₀ m))
    have hx0 : 0 < x := hsn0.trans hx_gt; have hxs0 : 0 < x / s n := div_pos hx0 hsn0
    have hhx : |h x| ≤ 2 * (x / s n) * h (s n) := by
      rw [abs_of_pos (hpos x (hsn_T.trans hx_gt.le))]
      exact (div_le_iff₀ (hpos _ hsn_T)).mp (hpot (s n) hsn_T x hx_gt.le)
    have hpow : x ^ γ ≤ (s n) ^ γ * (x / s n) ^ max γ 0 := by
      have := Real.rpow_le_rpow_of_exponent_le ((one_le_div hsn0).mpr hx_gt.le) (le_max_left γ 0)
      rw [Real.div_rpow hx0.le hsn0.le, div_le_iff₀ (Real.rpow_pos_of_pos hsn0 γ)] at this; linarith
    have hratio : x / s n ≤ 2 * (1 + β n * (m : ℝ)) := by
      have hx_le : x ≤ s n + 1 + (m : ℝ) := by dsimp only [x]; push_cast; linarith
      have hm_le : (1 + (m : ℝ)) / s n ≤ β n * (1 + (m : ℝ)) :=
        (div_le_iff₀ hsn0).mpr (by nlinarith [show (0 : ℝ) ≤ 1 + (m : ℝ) by positivity])
      have h1 : x / s n ≤ 1 + (1 + (m : ℝ)) / s n := by
        rw [show 1 + (1 + (m : ℝ)) / s n = (s n + (1 + (m : ℝ))) / s n by field_simp [hsn0.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hsn0.le
      nlinarith
    have hexp_le : Real.exp (-β n * x) ≤ Real.exp (-β n * s n) *
        Real.exp (-(1 / 2) * (β n * (m : ℝ))) * Real.exp (-(β n / 2)) ^ m := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have : s n + (m : ℝ) ≤ x := by dsimp only [x]; push_cast; linarith
        nlinarith)
    have hM_mul : (x / s n) ^ M * Real.exp (-(1 / 2) * (β n * (m : ℝ))) ≤ 2 ^ M * C := by
      have hpowM : (x / s n) ^ M ≤ 2 ^ M * (1 + β n * (m : ℝ)) ^ M := by
        rw [← Real.mul_rpow two_pos.le (by positivity)]
        exact Real.rpow_le_rpow hxs0.le hratio hM_nn
      refine (mul_le_mul_of_nonneg_right hpowM (Real.exp_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC _ (mul_nonneg hβ0.le (Nat.cast_nonneg m)))
        (Real.rpow_nonneg two_pos.le M)
    have hnn1 : 0 ≤ 2 * (x / s n) * h (s n) :=
      mul_nonneg (mul_nonneg two_pos.le hxs0.le) (hpos _ hsn_T).le
    have hnn2 : 0 ≤ (2 * (x / s n) * h (s n)) * ((s n) ^ γ * (x / s n) ^ max γ 0) :=
      mul_nonneg hnn1 (mul_nonneg (Real.rpow_nonneg hsn0.le γ) (Real.rpow_nonneg hxs0.le _))
    have h1 := (mul_le_mul (mul_le_mul hhx hpow (Real.rpow_nonneg hx0.le γ) hnn1)
      hexp_le (Real.exp_nonneg _) hnn2).trans_eq (by
        rw [show (x / s n) ^ M = (x / s n) ^ max γ 0 * (x / s n) by
          dsimp only [M]; rw [Real.rpow_add_one hxs0.ne']]; ring :
        (2 * (x / s n) * h (s n)) * ((s n) ^ γ * (x / s n) ^ max γ 0) *
          (Real.exp (-β n * s n) * Real.exp (-(1 / 2) * (β n * (m : ℝ))) *
            Real.exp (-(β n / 2)) ^ m) =
        2 * (h (s n) * (s n) ^ γ * Real.exp (-β n * s n)) *
          ((x / s n) ^ M * Real.exp (-(1 / 2) * (β n * (m : ℝ)))) *
          Real.exp (-(β n / 2)) ^ m)
    exact h1.trans <| (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_mul (mul_pos two_pos hbase_pos).le)
      (pow_nonneg (Real.exp_nonneg _) m)).trans_eq (by ring)
  have htsum_le := ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hgeom).tsum_le_tsum
    hterm hgeom).trans_eq <| by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hbase_pos (inv_pos.mpr hβ0)),
    abs_of_nonneg (tsum_nonneg fun _ ↦ by split_ifs <;> positivity), h_shift]
  exact (htsum_le.trans (mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_half_le hβ0 hβ1.le)
    (by positivity))).trans_eq (by ring)

/-! ### 3. Three-Regime Bose–Einstein / Hurwitz Singular Series Asymptotics -/

/-- The Bose–Einstein / Hurwitz singular series
$\sum_{k \ge 1} k^\gamma \mathrm{e}^{-\chi k} / (1 - \mathrm{e}^{-\chi k})^\beta$. -/
noncomputable def boseEinsteinSum (γ β χ : ℝ) : ℝ :=
  ∑' k : ℕ+, (k : ℝ) ^ γ * Real.exp (-χ * (k : ℝ)) / (1 - Real.exp (-χ * (k : ℝ))) ^ β

/-- Definitional unfolding of `boseEinsteinSum`. -/
lemma boseEinsteinSum_def (γ β χ : ℝ) :
    boseEinsteinSum γ β χ =
      ∑' k : ℕ+, (k : ℝ) ^ γ * Real.exp (-χ * (k : ℝ)) / (1 - Real.exp (-χ * (k : ℝ))) ^ β := rfl

/-- For all $\gamma, \beta \in \mathbb{R}$ and $\chi > 0$, the Bose–Einstein series
$\sum_{k \ge 1} k^\gamma \mathrm{e}^{-\chi k} / (1 - \mathrm{e}^{-\chi k})^\beta$ is summable. -/
theorem summable_boseEinsteinTerm (γ β : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    Summable (fun k : ℕ+ ↦
      (k : ℝ) ^ γ * Real.exp (-χ * (k : ℝ)) / (1 - Real.exp (-χ * (k : ℝ))) ^ β) := by
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (by positivity)
    (Real.rpow_nonneg (by
      have := (one_sub_exp_neg_pos (mul_pos hχ (Nat.cast_pos.mpr k.pos))).le
      rwa [← neg_mul] at this) β)) (fun k ↦ by
      dsimp only [Function.comp_apply]; rw [div_eq_mul_inv, mul_comm (max _ _), neg_mul]
      exact mul_le_mul_of_nonneg_left (one_sub_exp_neg_rpow_neg_le hχ
        (le_mul_of_one_le_right hχ.le (by exact_mod_cast k.pos)) β) (by positivity))
    (((summable_rpow_mul_exp_nat γ hχ).comp_injective PNat.coe_injective).mul_left
      (max 1 (((1 - Real.exp (-χ)) ^ β)⁻¹)))

/-- For all $\gamma, \beta \in \mathbb{R}$ and $\chi > 0$, `boseEinsteinSum γ β χ > 0`. -/
theorem boseEinsteinSum_pos (γ β : ℝ) {χ : ℝ} (hχ : 0 < χ) : 0 < boseEinsteinSum γ β χ := by
  rw [boseEinsteinSum_def]
  refine (summable_boseEinsteinTerm γ β hχ).tsum_pos (fun k ↦ div_nonneg (by positivity)
    (Real.rpow_nonneg (by
      have := (one_sub_exp_neg_pos (mul_pos hχ (Nat.cast_pos.mpr k.pos))).le
      rwa [← neg_mul] at this) β)) (1 : ℕ+) ?_
  have h1 : 0 < 1 - Real.exp (-χ * ((1 : ℕ+) : ℝ)) := by simpa using one_sub_exp_neg_pos hχ
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < ((1 : ℕ+) : ℝ)) γ)
    (Real.exp_pos _)) (Real.rpow_pos_of_pos h1 β)

/-- Integrability of the Bose–Einstein kernel on $(0, \infty)$ for $\beta < 1 + \gamma$. -/
theorem integrableOn_boseEinsteinKernel {γ β : ℝ} (hβ : β < 1 + γ) :
    IntegrableOn (fun t : ℝ ↦ t ^ γ * Real.exp (-t) / (1 - Real.exp (-t)) ^ β) (Ioi 0) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ * Real.exp (-t) / (1 - Real.exp (-t)) ^ β) (Ioi 0) :=
    ((continuousOn_id.rpow_const fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
      continuousOn_id.neg.rexp).div
      ((continuousOn_const.sub continuousOn_id.neg.rexp).rpow_const fun _ (ht : 0 < _) ↦
        Or.inl (one_sub_exp_neg_pos ht).ne')
      fun _ (ht : 0 < _) ↦ (Real.rpow_pos_of_pos (one_sub_exp_neg_pos ht) β).ne'
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; refine integrableOn_union.mpr ⟨?_, ?_⟩
  · refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - β)).1.const_mul
      (max 1 (2 ^ β))).mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have h1 := one_sub_exp_neg_pos ht.1
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos (Real.rpow_pos_of_pos ht.1 γ)
      (Real.exp_pos _)) (Real.rpow_pos_of_pos h1 β)), div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
      (Real.rpow_nonneg ht.1.le γ)) (one_sub_exp_neg_rpow_neg_le_small (A := 2) ht.1
      (by linarith [ht.2]) β) (inv_nonneg.mpr (Real.rpow_nonneg h1.le β))
      (mul_nonneg (Real.rpow_nonneg ht.1.le γ) zero_le_one)).trans_eq
      (by rw [mul_one, mul_left_comm, ← Real.rpow_add ht.1, sub_eq_add_neg])
  · refine ((integrableOn_rpow_mul_exp_neg_Ioi_pos zero_lt_one γ).const_mul
      (max 1 (((1 - Real.exp (-1)) ^ β)⁻¹))).mono' ((hcont.mono (Ioi_subset_Ioi
      zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) ↦ ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos (Real.rpow_pos_of_pos ht0 γ)
      (Real.exp_pos _)) (Real.rpow_pos_of_pos (one_sub_exp_neg_pos ht0) β)), div_eq_mul_inv,
      mul_comm (max _ _)]
    exact mul_le_mul_of_nonneg_left
      (one_sub_exp_neg_rpow_neg_le zero_lt_one ht.le β) (by positivity)

/-- Positivity of the Bose–Einstein kernel integral on $(0, \infty)$ for $\beta < 1 + \gamma$. -/
theorem setIntegral_boseEinsteinKernel_pos {γ β : ℝ} (hβ : β < 1 + γ) :
    0 < ∫ t in Ioi (0 : ℝ), t ^ γ * Real.exp (-t) / (1 - Real.exp (-t)) ^ β :=
  setIntegral_Ioi_pos_of_pos (integrableOn_boseEinsteinKernel hβ) fun _ ht ↦
    div_pos (mul_pos (Real.rpow_pos_of_pos ht γ) (Real.exp_pos _))
      (Real.rpow_pos_of_pos (one_sub_exp_neg_pos ht) β)

/-- **Bose–Einstein subcritical regime** ($\beta < 1 + \gamma$): as $\chi \to 0^+$,
`boseEinsteinSum γ β χ ~ (∫₀^∞ t^γ e^{-t} / (1 - e^{-t})^β dt) * χ^{-(γ + 1)}`. -/
theorem isEquivalent_boseEinsteinSum_of_lt {γ β : ℝ} (hβ : β < 1 + γ) :
    boseEinsteinSum γ β ~[𝓝[>] 0]
      fun χ ↦ (∫ t in Ioi (0 : ℝ), t ^ γ * Real.exp (-t) / (1 - Real.exp (-t)) ^ β) *
        χ ^ (-(γ + 1)) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ γ * Real.exp (-t) / (1 - Real.exp (-t)) ^ β
  let F : ℝ → ℝ → ℝ := fun χ t ↦ φ (χ * ((⌊t / χ⌋₊ + 1 : ℕ) : ℝ))
  let C₁ : ℝ := max 1 (3 ^ β)
  let C₂ : ℝ := max 1 (((1 - Real.exp (-1)) ^ β)⁻¹) * 2 ^ max γ 0
  let bound : ℝ → ℝ := fun t ↦
    if t ≤ 1 then C₁ * (t ^ (γ - β) + 2 ^ (γ - β)) else C₂ * (t ^ max γ 0 * Real.exp (-t))
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hbound_int : Integrable bound μ := by
    change IntegrableOn bound (Ioi 0) volume; rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact integrableOn_union.mpr
      ⟨IntegrableOn.congr_fun ((((intervalIntegral.intervalIntegrable_rpow'
          (by linarith : -1 < γ - β)).1.add (integrableOn_const (C := (2 : ℝ) ^ (γ - β))
          (hs := measure_Ioc_lt_top.ne))).const_mul C₁) : IntegrableOn _ _ _)
          (fun t ht ↦ by dsimp only [bound, Pi.add_apply]; simp [ht.2]) measurableSet_Ioc,
        IntegrableOn.congr_fun (((integrableOn_rpow_mul_exp_neg_Ioi_pos zero_lt_one
          (max γ 0)).const_mul C₂) : IntegrableOn _ _ _)
          (fun t (ht : 1 < t) ↦ by dsimp only [bound]; simp [not_le_of_gt ht]) measurableSet_Ioi⟩
  have hF_meas : ∀ᶠ χ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F χ) μ :=
    Eventually.of_forall fun χ ↦ ((((measurable_id.pow_const γ).mul measurable_id.neg.exp).div
      ((measurable_const.sub measurable_id.neg.exp).pow_const β)).comp (measurable_const.mul
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        ((Nat.measurable_floor.comp (measurable_id.div_const χ)).add
          measurable_const)))).aestronglyMeasurable
  have hF_le : ∀ᶠ χ in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂μ, ‖F χ t‖ ≤ bound t := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with χ (hχ : 0 < χ) (hχ1 : χ < 1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    let u : ℝ := χ * ((⌊t / χ⌋₊ + 1 : ℕ) : ℝ)
    have htu : t < u := by
      have := (div_lt_iff₀ hχ).mp (Nat.lt_floor_add_one (t / χ))
      dsimp only [u]; push_cast; linarith
    have hu_le : u ≤ t + 1 := by
      have := (le_div_iff₀ hχ).mp (Nat.floor_le (div_nonneg ht.le hχ.le))
      dsimp only [u]; push_cast; nlinarith
    have hu0 : 0 < u := ht.trans htu; have h1u := one_sub_exp_neg_pos hu0
    change ‖φ u‖ ≤ bound t
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hu0 γ)
      (Real.exp_pos _)) (Real.rpow_pos_of_pos h1u β))]
    dsimp only [bound, φ]; split_ifs with ht1
    · have hpow : u ^ (γ - β) ≤ t ^ (γ - β) + 2 ^ (γ - β) := by
        rcases le_total 0 (γ - β) with h | h
        · exact (Real.rpow_le_rpow hu0.le (by linarith) h).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))
        · exact (Real.rpow_le_rpow_of_nonpos ht htu.le h).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg two_pos.le _))
      rw [div_eq_mul_inv]
      refine ((mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
        (Real.rpow_nonneg hu0.le γ)) (one_sub_exp_neg_rpow_neg_le_small (A := 3) hu0
          (by linarith) β)
        (inv_nonneg.mpr (Real.rpow_nonneg h1u.le β)) (by positivity)).trans_eq (by
          rw [mul_one, mul_left_comm, ← Real.rpow_add hu0, sub_eq_add_neg])).trans
        (mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one (le_max_left _ _)))
    · have hu_ge1 : 1 ≤ u := (lt_of_not_ge ht1).le.trans htu.le
      have hpow : u ^ γ ≤ 2 ^ max γ 0 * t ^ max γ 0 := by
        rw [← Real.mul_rpow two_pos.le ht.le]
        exact (Real.rpow_le_rpow_of_exponent_le hu_ge1 (le_max_left γ 0)).trans
          (Real.rpow_le_rpow hu0.le (by linarith [lt_of_not_ge ht1]) (le_max_right γ 0))
      rw [div_eq_mul_inv]
      exact (mul_le_mul (mul_le_mul hpow (Real.exp_le_exp.mpr (neg_le_neg htu.le))
        (Real.exp_nonneg _) (by positivity)) (one_sub_exp_neg_rpow_neg_le zero_lt_one hu_ge1 β)
        (inv_nonneg.mpr (Real.rpow_nonneg h1u.le β)) (by positivity)).trans_eq
        (by dsimp only [C₂]; ring)
  have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun χ ↦ F χ t) (𝓝[>] 0) (𝓝 (φ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hcont_t : ContinuousAt φ t :=
      ((continuousAt_id.rpow_const (Or.inl ht.ne')).mul
        (Real.continuous_exp.continuousAt.comp continuousAt_id.neg)).div
        ((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
          continuousAt_id.neg)).rpow_const (Or.inl (one_sub_exp_neg_pos ht).ne'))
        (Real.rpow_pos_of_pos (one_sub_exp_neg_pos ht) β).ne'
    exact hcont_t.tendsto.comp <| tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ t)
      (h := fun χ ↦ t + χ) tendsto_const_nhds (by
        simpa using (tendsto_const_nhds (x := t)).add
          ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds))
      (eventually_mem_nhdsWithin.mono fun χ (hχ : 0 < χ) ↦ by
        push_cast; linarith [(div_lt_iff₀ hχ).mp (Nat.lt_floor_add_one (t / χ))])
      (eventually_mem_nhdsWithin.mono fun χ (hχ : 0 < χ) ↦ by
        push_cast; linarith [(le_div_iff₀ hχ).mp (Nat.floor_le (div_nonneg ht.le hχ.le))])
  refine isEquivalent_of_tendsto_div_const (setIntegral_boseEinsteinKernel_pos hβ).ne'
    ((tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le hbound_int
      hF_lim).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, hF_meas, hF_le] with χ (hχ : 0 < χ) hmeasχ hleχ
  have h_union : Ioi (0 : ℝ) = ⋃ k : ℕ+, Ioc (((k : ℕ) - 1 : ℕ) * χ) ((k : ℝ) * χ) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun ht ↦ ?_, fun ⟨_, hk1, _⟩ ↦
      lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hχ.le) hk1⟩
    let m : ℕ := ⌈t / χ⌉₊; have hm : 0 < m := Nat.ceil_pos.mpr (div_pos ht hχ)
    refine ⟨⟨m, hm⟩, (lt_div_iff₀ hχ).mp ?_, (div_le_iff₀ hχ).mp (Nat.le_ceil _)⟩
    by_contra hle; push Not at hle; have : m ≤ m - 1 := Nat.ceil_le.mpr hle; omega
  have h_disj : Pairwise (Function.onFun Disjoint
      fun k : ℕ+ ↦ Ioc (((k : ℕ) - 1 : ℕ) * χ) ((k : ℝ) * χ)) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro t hti htj
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this hij.symm htj hti (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hij (PNat.eq h.symm))
    have : (i : ℝ) ≤ ((j : ℕ) - 1 : ℕ) := by exact_mod_cast Nat.le_sub_one_of_lt hlt
    nlinarith [hti.2, htj.1]
  dsimp only [μ]
  rw [h_union, integral_iUnion (fun _ ↦ measurableSet_Ioc) h_disj
    (h_union ▸ hbound_int.mono' hmeasχ hleχ), boseEinsteinSum_def, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  have hk_add : (((k : ℕ) - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel k.pos
  have h_ae : ∀ᵐ t ∂volume.restrict (Ioc (((k : ℕ) - 1 : ℕ) * χ) ((k : ℝ) * χ)),
      F χ t = φ (χ * (k : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ (k : ℝ) * χ from by rw [ae_iff]; simp)]
      with t ht hne
    have hfl : ⌊t / χ⌋₊ = (k : ℕ) - 1 := by
      rw [Nat.floor_eq_iff (div_nonneg (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hχ.le)
        ht.1).le hχ.le)]
      exact ⟨(le_div_iff₀ hχ).mpr ht.1.le, (div_lt_iff₀ hχ).mpr (hk_add ▸ lt_of_le_of_ne ht.2 hne)⟩
    dsimp only [F]; rw [hfl, Nat.sub_add_cancel k.pos]
  rw [integral_congr_ae h_ae, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by nlinarith), show (k : ℝ) * χ - (((k : ℕ) - 1 : ℕ) : ℝ) * χ = χ by
      nlinarith]
  dsimp only [φ]
  rw [Real.mul_rpow hχ.le (Nat.cast_nonneg _), Real.rpow_neg hχ.le, div_inv_eq_mul,
    Real.rpow_add_one hχ.ne', neg_mul]; ring

/-- **Bose–Einstein critical regime** ($\beta = 1 + \gamma$): as $\chi \to 0^+$,
`boseEinsteinSum γ (1 + γ) χ ~ χ^{-(γ + 1)} * log χ⁻¹`. -/
theorem isEquivalent_boseEinsteinSum_of_eq {γ β : ℝ} (hβ : β = 1 + γ) :
    boseEinsteinSum γ β ~[𝓝[>] 0] fun χ ↦ χ ^ (-(γ + 1)) * Real.log χ⁻¹ := by
  subst hβ
  let φ : ℝ → ℝ := fun u ↦ u ^ γ * Real.exp (-u) / (1 - Real.exp (-u)) ^ (1 + γ)
  let M : ℝ := |γ| + 1; have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hhead_est (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) : |φ u - u⁻¹| ≤ M * Real.exp M := by
    have hu0 : 0 < u := hu.1; have h1u := one_sub_exp_neg_pos hu0
    let q : ℝ := u / (1 - Real.exp (-u))
    have hq1 : 1 ≤ q := one_le_div_one_sub_exp_neg hu0
    have hqe : q ≤ Real.exp u := div_one_sub_exp_neg_le_exp hu0
    have hφ_eq : φ u = u⁻¹ * (Real.exp (-u) * q ^ (1 + γ)) := by
      dsimp only [φ, q]
      rw [Real.div_rpow hu0.le h1u.le, add_comm (1 : ℝ) γ, Real.rpow_add_one hu0.ne']
      field_simp [hu0.ne', (Real.rpow_pos_of_pos hu0 γ).ne', (Real.rpow_pos_of_pos h1u (γ + 1)).ne']
    have hq_up : Real.exp (-u) * q ^ (1 + γ) ≤ Real.exp (M * u) :=
      (mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans hq1) _)
        (Real.exp_le_one_iff.mpr (by linarith))).trans <|
        (Real.rpow_le_rpow_of_exponent_le hq1
          (by dsimp only [M]; linarith [le_abs_self γ])).trans <|
          (Real.rpow_le_rpow (zero_le_one.trans hq1) hqe hM_pos.le).trans_eq
            (by rw [← Real.exp_mul, mul_comm])
    have hq_low : Real.exp (-M * u) ≤ Real.exp (-u) * q ^ (1 + γ) := by
      rw [show -M * u = -u + -(M - 1) * u by ring, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rcases le_total 0 (1 + γ) with h | h
      · exact (Real.exp_le_one_iff.mpr (by dsimp only [M]; nlinarith [abs_nonneg γ])).trans
          (Real.one_le_rpow hq1 h)
      · exact ((by rw [← Real.exp_mul, mul_comm] : Real.exp (-(M - 1) * u) =
            (Real.exp u) ^ (-(M - 1))).le.trans (Real.rpow_le_rpow_of_exponent_le
          (Real.one_le_exp hu0.le) (by dsimp only [M]; linarith [neg_abs_le γ]))).trans
          (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hq1) hqe h)
    have hexp_up : Real.exp (M * u) - 1 ≤ M * Real.exp M * u := by
      obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp (mul_pos hM_pos hu0)
        Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
      rw [Real.exp_zero, sub_zero, eq_div_iff (mul_pos hM_pos hu0).ne'] at hs
      have hcu : c ≤ M := hc.2.le.trans (by nlinarith [hu.2, hM_pos])
      nlinarith [Real.exp_le_exp.mpr hcu, mul_pos hM_pos hu0]
    have hdiff : |Real.exp (-u) * q ^ (1 + γ) - 1| ≤ M * Real.exp M * u := abs_le.mpr
      ⟨by nlinarith [Real.add_one_le_exp (-M * u), Real.one_le_exp hM_pos.le, hu0], by linarith⟩
    rw [hφ_eq, show u⁻¹ * (Real.exp (-u) * q ^ (1 + γ)) - u⁻¹ =
      u⁻¹ * (Real.exp (-u) * q ^ (1 + γ) - 1) by ring, abs_mul, abs_of_pos (inv_pos.mpr hu0)]
    exact (mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr hu0).le).trans_eq (by field_simp [hu0.ne'])
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_const_rpow_mul_exp_neg_le (max γ 0)
    (by norm_num : (0 : ℝ) < 1 / 2)
  let Ctail : ℝ := max 1 (((1 - Real.exp (-1)) ^ (1 + γ))⁻¹) * C₀
  have hCtail_pos : 0 < Ctail := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hC₀_pos
  have htail_est (u : ℝ) (hu : 1 ≤ u) : φ u ≤ Ctail * Real.exp (-(1 / 2) * u) := by
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have h1 : u ^ γ * Real.exp (-u) ≤ C₀ * Real.exp (-(1 / 2) * u) := by
      rw [show Real.exp (-u) = Real.exp (-(1 / 2) * u) * Real.exp (-(1 / 2) * u) by
        rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (rpow_le_one_add_max hu γ)
        (Real.exp_nonneg _)).trans (hC₀ u hu0.le)) (Real.exp_nonneg _)
    dsimp only [φ, Ctail]; rw [div_eq_mul_inv]
    exact (mul_le_mul h1 (one_sub_exp_neg_rpow_neg_le zero_lt_one hu (1 + γ))
      (inv_nonneg.mpr (Real.rpow_nonneg (one_sub_exp_neg_pos hu0).le _)) (by positivity)).trans_eq
      (by ring)
  have hharm (N : ℕ) (hN : 1 ≤ N) : |∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) - Real.log N| ≤ 1 := by
    have hstep (k : ℕ) (hk : 1 ≤ k) : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) -
        Real.log (k : ℝ) ∧ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
      have h2 := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
      rw [Real.log_div hk0.ne' hk1.ne'] at h1; rw [Real.log_div hk1.ne' hk0.ne'] at h2
      have h1' : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hk1.ne']; ring
      have h2' : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by
        push_cast; field_simp [hk0.ne']; ring
      exact ⟨by linarith, by linarith⟩
    have htel : ∑ k ∈ Finset.Ico 1 N, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
        Real.log N := by simpa using Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) hN
    have hsplit : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) =
        1 + ∑ k ∈ Finset.Ico 1 N, (((k + 1 : ℕ) : ℝ)⁻¹) := by
      clear htel hstep; induction N, hN using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hm, ih]; ring
    exact abs_le.mpr ⟨by linarith [htel ▸ (Finset.sum_le_sum fun k hk ↦
        (hstep k (Finset.mem_Ico.mp hk).1).2).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩)
        fun _ _ _ ↦ by positivity)],
      by linarith [htel ▸ Finset.sum_le_sum fun k hk ↦ (hstep k (Finset.mem_Ico.mp hk).1).1]⟩
  let Ctot : ℝ := M * Real.exp M + 3 * Ctail + 1 + Real.log 2
  have hdiff_bdd : ∀ᶠ χ in 𝓝[>] (0 : ℝ),
      |boseEinsteinSum γ (1 + γ) χ / χ ^ (-(γ + 1)) - Real.log χ⁻¹| ≤ Ctot := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with χ (hχ : 0 < χ) (hχ2 : χ < 1 / 2)
    let N : ℕ := ⌊χ⁻¹⌋₊
    have hN1 : 1 ≤ N := Nat.floor_pos.mpr (by rw [one_le_inv₀ hχ]; linarith)
    have hN_le : (N : ℝ) ≤ χ⁻¹ := Nat.floor_le (inv_pos.mpr hχ).le
    have hterm_eq (k : ℕ) : (((k + 1 : ℕ) : ℝ) ^ γ * Real.exp (-χ * ((k + 1 : ℕ) : ℝ)) /
        (1 - Real.exp (-χ * ((k + 1 : ℕ) : ℝ))) ^ (1 + γ)) / χ ^ (-(γ + 1)) =
        χ * φ (χ * ((k + 1 : ℕ) : ℝ)) := by
      dsimp only [φ]; rw [Real.mul_rpow hχ.le (Nat.cast_nonneg _), Real.rpow_neg hχ.le,
        div_inv_eq_mul, Real.rpow_add_one hχ.ne', neg_mul]; ring
    have hsum_k : Summable (fun k : ℕ ↦ χ * φ (χ * ((k + 1 : ℕ) : ℝ))) :=
      (((summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ (k : ℝ) ^ γ *
        Real.exp (-χ * (k : ℝ)) / (1 - Real.exp (-χ * (k : ℝ))) ^ (1 + γ))).mp
        (summable_boseEinsteinTerm γ (1 + γ) hχ)).div_const _).congr hterm_eq
    rw [boseEinsteinSum_def, tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ (k : ℝ) ^ γ *
        Real.exp (-χ * (k : ℝ)) / (1 - Real.exp (-χ * (k : ℝ))) ^ (1 + γ)),
      ← tsum_div_const, tsum_congr hterm_eq, ← Summable.sum_add_tsum_nat_add N hsum_k,
      sum_range_succ_eq_sum_Icc (fun k ↦ χ * φ (χ * (k : ℝ))) N]
    have h_head : |∑ k ∈ Finset.Icc 1 N, χ * φ (χ * (k : ℝ)) - ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹)| ≤
        M * Real.exp M := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ χ * (M * Real.exp M)) fun k hk ↦ ?_).trans (by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          have : (N : ℝ) * χ ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hN_le hχ.le; rwa [inv_mul_cancel₀ hχ.ne'] at this
          nlinarith [mul_pos hM_pos (Real.exp_pos M)])
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have hχk1 : χ * (k : ℝ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans hN_le)
          hχ.le
        rwa [mul_inv_cancel₀ hχ.ne'] at this
      rw [show χ * φ (χ * (k : ℝ)) - (k : ℝ)⁻¹ = χ * (φ (χ * (k : ℝ)) - (χ * (k : ℝ))⁻¹) by
        field_simp [hχ.ne', hk0.ne'], abs_mul, abs_of_pos hχ]
      exact mul_le_mul_of_nonneg_left (hhead_est _ ⟨mul_pos hχ hk0, hχk1⟩) hχ.le
    have h_tail : |∑' m : ℕ, χ * φ (χ * ((m + N + 1 : ℕ) : ℝ))| ≤ 3 * Ctail := by
      have hgeom : Summable (fun m : ℕ ↦ (χ * Ctail) * Real.exp (-(χ / 2)) ^ m) :=
        (summable_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (by linarith : -(χ / 2) < 0))).mul_left _
      have hle (m : ℕ) : χ * φ (χ * ((m + N + 1 : ℕ) : ℝ)) ≤
          (χ * Ctail) * Real.exp (-(χ / 2)) ^ m := by
        have hu1 : 1 ≤ χ * ((m + N + 1 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left (show χ⁻¹ ≤ ((m + N + 1 : ℕ) : ℝ) by
            have := Nat.lt_floor_add_one χ⁻¹; push_cast; linarith) hχ.le
          rwa [mul_inv_cancel₀ hχ.ne'] at this
        have hexp : Real.exp (-(1 / 2) * (χ * ((m + N + 1 : ℕ) : ℝ))) ≤
            Real.exp (-(χ / 2)) ^ m := by
          rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
        exact ((mul_le_mul_of_nonneg_left (htail_est _ hu1) hχ.le).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left hexp (mul_pos hχ hCtail_pos).le)
      have hnn (m : ℕ) : 0 ≤ χ * φ (χ * ((m + N + 1 : ℕ) : ℝ)) :=
        mul_nonneg hχ.le (div_nonneg (by positivity)
          (Real.rpow_nonneg (one_sub_exp_neg_pos (by positivity)).le _))
      rw [abs_of_nonneg (tsum_nonneg hnn)]
      have htsum := ((Summable.of_nonneg_of_le hnn hle hgeom).tsum_le_tsum hle hgeom).trans_eq <| by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (by linarith : -(χ / 2) < 0))]
      exact (htsum.trans (mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_half_le hχ (by linarith))
        (mul_pos hχ hCtail_pos).le)).trans_eq (by field_simp [hχ.ne'])
    have hlog_diff : |Real.log N - Real.log χ⁻¹| ≤ Real.log 2 := by
      have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hhalf : χ⁻¹ / 2 ≤ (N : ℝ) := by
        have : 2 < χ⁻¹ := by rw [lt_inv_comm₀ two_pos hχ]; linarith
        linarith [Nat.lt_floor_add_one χ⁻¹]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hN0 hN_le)),
        ← Real.log_div (inv_pos.mpr hχ).ne' hN0.ne']
      exact Real.log_le_log (div_pos (inv_pos.mpr hχ) hN0) ((div_le_iff₀ hN0).mpr (by linarith))
    rw [show ∑ k ∈ Finset.Icc 1 N, χ * φ (χ * (k : ℝ)) +
        ∑' m : ℕ, χ * φ (χ * ((m + N + 1 : ℕ) : ℝ)) - Real.log χ⁻¹ =
        ((∑ k ∈ Finset.Icc 1 N, χ * φ (χ * (k : ℝ)) - ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹)) +
          ∑' m : ℕ, χ * φ (χ * ((m + N + 1 : ℕ) : ℝ))) +
        ((∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) - Real.log N) + (Real.log N - Real.log χ⁻¹)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h_head h_tail))
      ((abs_add_le _ _).trans (add_le_add (hharm N hN1) hlog_diff)))).trans_eq
      (by dsimp only [Ctot]; ring)
  have hlog_top : Tendsto (fun χ : ℝ ↦ Real.log χ⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h_zero : Tendsto (fun χ : ℝ ↦ (boseEinsteinSum γ (1 + γ) χ / χ ^ (-(γ + 1)) -
      Real.log χ⁻¹) / Real.log χ⁻¹) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' ((hdiff_bdd.and (hlog_top.eventually_gt_atTop 0)).mono fun χ ⟨hχ, hl⟩ ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]; exact div_le_div_of_nonneg_right hχ hl.le)
      ((tendsto_const_nhds (x := Ctot)).div_atTop hlog_top)
  exact isEquivalent_of_tendsto_one <| (add_zero (1 : ℝ) ▸ h_zero.const_add 1).congr' <|
    (hlog_top.eventually_gt_atTop 0).mono fun χ hl ↦ by
      dsimp only [Pi.div_apply]; rw [div_mul_eq_div_div, sub_div, div_self hl.ne']; ring

/-- **Bose–Einstein supercritical regime** ($\beta > 1 + \gamma$): as $\chi \to 0^+$,
`boseEinsteinSum γ β χ ~ (∑' k : ℕ+, ((k : ℝ) ^ (β - γ))⁻¹) * χ ^ (-β)`. -/
theorem isEquivalent_boseEinsteinSum_of_gt {γ β : ℝ} (hβ : 1 + γ < β) :
    boseEinsteinSum γ β ~[𝓝[>] 0]
      fun χ ↦ (∑' k : ℕ+, ((k : ℝ) ^ (β - γ))⁻¹) * χ ^ (-β) := by
  obtain ⟨C₁, _, hC₁⟩ := exists_const_rpow_mul_exp_neg_le (max β 0) zero_lt_one
  let C : ℝ := max (Real.exp |β|) (max 1 (((1 - Real.exp (-1)) ^ β)⁻¹) * C₁)
  have hC_bound (u : ℝ) (hu : 0 < u) : Real.exp (-u) * (u / (1 - Real.exp (-u))) ^ β ≤ C := by
    have h1u := one_sub_exp_neg_pos hu
    by_cases hu1 : u ≤ 1
    · have hq1 : 1 ≤ u / (1 - Real.exp (-u)) := one_le_div_one_sub_exp_neg hu
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans hq1) _)
        (Real.exp_le_one_iff.mpr (by linarith))).trans <|
        ((Real.rpow_le_rpow_of_exponent_le hq1 (le_abs_self β)).trans <|
          (Real.rpow_le_rpow (zero_le_one.trans hq1) ((div_one_sub_exp_neg_le_exp hu).trans
            (Real.exp_le_exp.mpr hu1)) (abs_nonneg β)).trans_eq
            (by rw [← Real.exp_mul, one_mul])).trans (le_max_left _ _)
    · have hu_ge1 : 1 ≤ u := le_of_not_ge hu1
      rw [Real.div_rpow hu.le h1u.le, div_eq_mul_inv,
        show Real.exp (-u) * (u ^ β * ((1 - Real.exp (-u)) ^ β)⁻¹) =
          (u ^ β * Real.exp (-u)) * ((1 - Real.exp (-u)) ^ β)⁻¹ by ring]
      exact (mul_le_mul ((mul_le_mul_of_nonneg_right (rpow_le_one_add_max hu_ge1 β)
        (Real.exp_nonneg _)).trans (by simpa only [neg_one_mul] using hC₁ u hu.le))
        (one_sub_exp_neg_rpow_neg_le zero_lt_one hu_ge1 β)
        (inv_nonneg.mpr (Real.rpow_nonneg h1u.le β)) (by positivity)).trans
        ((mul_comm _ _).le.trans (le_max_right _ _))
  have hsum_zeta : Summable (fun k : ℕ+ ↦ ((k : ℝ) ^ (β - γ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < β - γ)).comp_injective PNat.coe_injective
  have hzeta_pos : 0 < ∑' k : ℕ+, ((k : ℝ) ^ (β - γ))⁻¹ :=
    hsum_zeta.tsum_pos (fun _ ↦ by positivity) (1 : ℕ+) (by simp)
  have htlim : Tendsto (fun χ : ℝ ↦ ∑' k : ℕ+, ((k : ℝ) ^ (β - γ))⁻¹ *
      (Real.exp (-χ * (k : ℝ)) * ((χ * (k : ℝ)) / (1 - Real.exp (-χ * (k : ℝ)))) ^ β))
      (𝓝[>] 0) (𝓝 (∑' k : ℕ+, ((k : ℝ) ^ (β - γ))⁻¹)) := by
    refine tendsto_tsum_of_dominated_convergence (hsum_zeta.mul_left C) (fun k ↦ ?_) ?_
    · have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
      have harg : Tendsto (fun χ : ℝ ↦ χ * (k : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using ((continuous_mul_const (k : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun χ (hχ : 0 < χ) ↦ mul_pos hχ hk0)
      have hq : Tendsto (fun χ : ℝ ↦ (χ * (k : ℝ)) / (1 - Real.exp (-χ * (k : ℝ))))
          (𝓝[>] 0) (𝓝 1) :=
        (inv_one (G := ℝ) ▸ (tendsto_one_sub_exp_neg_div.comp harg).inv₀ one_ne_zero).congr
          fun χ ↦ by dsimp only [Function.comp_apply]; rw [inv_div, neg_mul]
      have hexp : Tendsto (fun χ : ℝ ↦ Real.exp (-χ * (k : ℝ))) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((((continuous_mul_const (k : ℝ)).comp continuous_neg).rexp).tendsto
          0).mono_left nhdsWithin_le_nhds
      have hpow : Tendsto (fun χ : ℝ ↦ ((χ * (k : ℝ)) / (1 - Real.exp (-χ * (k : ℝ)))) ^ β)
          (𝓝[>] 0) (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          (Real.continuousAt_rpow_const (1 : ℝ) β (Or.inl one_ne_zero)).tendsto.comp hq
      simpa using (tendsto_const_nhds (x := ((k : ℝ) ^ (β - γ))⁻¹)).mul (hexp.mul hpow)
    · filter_upwards [self_mem_nhdsWithin] with χ (hχ : 0 < χ) k
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
      have h1 : 0 < 1 - Real.exp (-χ * (k : ℝ)) := by
        have := one_sub_exp_neg_pos (mul_pos hχ hk0); rwa [← neg_mul] at this
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hk0 _))
        (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (div_pos (mul_pos hχ hk0) h1) β))),
        mul_comm C]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [neg_mul] using hC_bound (χ * (k : ℝ)) (mul_pos hχ hk0)) (by positivity)
  refine isEquivalent_of_tendsto_div_const hzeta_pos.ne' (htlim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with χ (hχ : 0 < χ)
  rw [boseEinsteinSum_def, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have h1 : 0 < 1 - Real.exp (-χ * (k : ℝ)) := by
    have := one_sub_exp_neg_pos (mul_pos hχ hk0); rwa [← neg_mul] at this
  rw [Real.div_rpow (mul_pos hχ hk0).le h1.le, Real.mul_rpow hχ.le hk0.le, Real.rpow_neg hχ.le,
    div_inv_eq_mul, Real.rpow_sub hk0]
  field_simp [(Real.rpow_pos_of_pos hk0 β).ne', (Real.rpow_pos_of_pos hk0 γ).ne',
    (Real.rpow_pos_of_pos h1 β).ne']

/-- Bridge between the real positive-integer $p$-series and the Riemann zeta function:
for $s > 1$, $\sum_{k \ge 1} (k^s)^{-1} = \mathrm{Re}\,\zeta(s)$. -/
theorem tsum_pnat_rpow_inv_eq_riemannZeta_re {s : ℝ} (hs : 1 < s) :
    (∑' k : ℕ+, ((k : ℝ) ^ s)⁻¹) = (riemannZeta (s : ℂ)).re := by
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ)) :=
    Summable.of_norm_bounded ((Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective)
      fun n ↦ by
        have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        rw [norm_div, norm_one, one_div, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by
          push_cast; rfl, ← Complex.ofReal_cpow hn.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hn s)]
        exact le_rfl
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := (s : ℂ)) (by simpa using hs),
    Complex.re_tsum hsum, tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ ((k : ℝ) ^ s)⁻¹)]
  refine tsum_congr fun n ↦ ?_
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [one_div, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hn.le, ← Complex.ofReal_inv, Complex.ofReal_re]

/-! ### 4. Freiman–Granovsky Trigonometric Exponential-Decay Lower Bound -/

/-- **Freiman–Granovsky trigonometric exponential-decay lower bound**: if $\alpha_1 > 0$,
$\delta > 0$, and $2\delta < \alpha_1$, then there exist $f > 0$ and $\chi_0 > 0$ such that
$\chi^{-f} \le \sum_{k \ge 1} k^{\alpha_1 - 1} \mathrm{e}^{-\chi k} \sin^2(\theta k / 2)$
for all $\chi \in (0, \chi_0]$ and $\theta \in \mathbb{R}$ with $\chi^{1 + \delta} \le |\theta|
\le \pi$. -/
theorem exists_tsum_rpow_exp_sin_sq_lower_bound {α₁ δ : ℝ} (hα₁ : 0 < α₁) (hδ : 0 < δ)
    (h2δ : 2 * δ < α₁) :
    ∃ f > (0 : ℝ), ∃ χ₀ > (0 : ℝ), ∀ χ ∈ Ioc 0 χ₀, ∀ θ : ℝ,
      χ ^ (1 + δ) ≤ |θ| → |θ| ≤ Real.pi →
      χ ^ (-f) ≤ ∑' k : ℕ+, (k : ℝ) ^ (α₁ - 1) * Real.exp (-χ * (k : ℝ)) *
        Real.sin (θ * (k : ℝ) / 2) ^ 2 := by
  let f : ℝ := (α₁ - 2 * δ) / 2; have hf : 0 < f := by dsimp only [f]; linarith
  let cA : ℝ := Real.exp (-1) / Real.pi ^ 2 * (1 / 32) * (1 / 32) ^ (α₁ + 1) * (1 / 2) ^ (α₁ + 2)
  let cB : ℝ := Real.exp (-1) * min 1 (2 ^ (1 - α₁)) * (1 / 8) * (1 / 2) ^ α₁
  let c₀ : ℝ := min cA cB
  have hmin_pos : 0 < min (1 : ℝ) (2 ^ (1 - α₁)) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by dsimp only [cB]; positivity)
  have hlim : Tendsto (fun χ : ℝ ↦ c₀ * χ ^ (-f)) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_atTop hf).comp tendsto_inv_nhdsGT_zero |>.const_mul_atTop hc₀).congr' <|
      eventually_mem_nhdsWithin.mono fun χ (hχ : 0 < χ) ↦ by
        dsimp only [Function.comp_apply]; rw [Real.inv_rpow hχ.le, ← Real.rpow_neg hχ.le]
  obtain ⟨χ₁, hχ₁, hχ₁_ge⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hlim.eventually_ge_atTop 1))
  refine ⟨f, hf, min (1 / 64) (χ₁ / 2), lt_min (by norm_num) (half_pos hχ₁),
    fun χ hχ θ hθ_low hθ_up ↦ ?_⟩
  have hχ_pos : 0 < χ := hχ.1; have hχ_64 : χ ≤ 1 / 64 := hχ.2.trans (min_le_left _ _)
  have hc₀_ge : 1 ≤ c₀ * χ ^ (-f) := hχ₁_ge (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hχ_pos]
    exact lt_of_le_of_lt (hχ.2.trans (min_le_right _ _)) (half_lt_self hχ₁)) hχ_pos
  have hsin_abs (k : ℕ) : Real.sin (θ * (k : ℝ) / 2) ^ 2 = Real.sin (|θ| * (k : ℝ) / 2) ^ 2 := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, neg_div, Real.sin_neg, neg_sq]
  have hsum_nat : Summable (fun k : ℕ ↦
      (k : ℝ) ^ (α₁ - 1) * Real.exp (-χ * (k : ℝ)) * Real.sin (θ * (k : ℝ) / 2) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ mul_le_of_le_one_right
      (by positivity) (by nlinarith [Real.sin_sq_le_one (θ * (k : ℝ) / 2)]))
      (summable_rpow_mul_exp_nat (α₁ - 1) hχ_pos)
  let N : ℕ := ⌊χ⁻¹⌋₊
  have hN_ge : 64 ≤ N := Nat.le_floor (by rw [le_inv_comm₀ (by norm_num) hχ_pos]; linarith)
  have hN_le : (N : ℝ) ≤ χ⁻¹ := Nat.floor_le (inv_pos.mpr hχ_pos).le
  have hN_low : (1 / 2 : ℝ) * χ⁻¹ ≤ (N : ℝ) := by
    have : 2 ≤ χ⁻¹ := by rw [le_inv_comm₀ two_pos hχ_pos]; linarith
    linarith [Nat.lt_floor_add_one χ⁻¹]
  have hsub_le (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ N) :
      Real.exp (-1) * ∑ k ∈ S, (k : ℝ) ^ (α₁ - 1) * Real.sin (|θ| * (k : ℝ) / 2) ^ 2 ≤
        ∑' k : ℕ+, (k : ℝ) ^ (α₁ - 1) * Real.exp (-χ * (k : ℝ)) *
          Real.sin (θ * (k : ℝ) / 2) ^ 2 := by
    rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ (k : ℝ) ^ (α₁ - 1) * Real.exp (-χ * (k : ℝ)) *
      Real.sin (θ * (k : ℝ) / 2) ^ 2), show ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (α₁ - 1) *
        Real.exp (-χ * ((k + 1 : ℕ) : ℝ)) * Real.sin (θ * ((k + 1 : ℕ) : ℝ) / 2) ^ 2 =
      ∑' k : ℕ, (k : ℝ) ^ (α₁ - 1) * Real.exp (-χ * (k : ℝ)) * Real.sin (θ * (k : ℝ) / 2) ^ 2 by
        rw [hsum_nat.tsum_eq_zero_add]; simp, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (hsum_nat.sum_le_tsum S fun _ _ ↦ by positivity)
    have hχk : χ * (k : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (hS k hk).2).trans hN_le) hχ_pos.le
      rwa [mul_inv_cancel₀ hχ_pos.ne'] at this
    rw [hsin_abs k, mul_left_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)
  have hθ_pos : 0 < |θ| := lt_of_lt_of_le (Real.rpow_pos_of_pos hχ_pos _) hθ_low
  have hsq_f : χ ^ (-f) * χ ^ (-f) = χ ^ (-(α₁ - 2 * δ)) := by
    rw [← Real.rpow_add hχ_pos]; congr 1; dsimp only [f]; ring
  by_cases hcase : |θ| * (N : ℝ) ≤ 8 * Real.pi
  · let N₁ : ℕ := N / 8; let S : Finset ℕ := Finset.Ioc (N₁ / 2) N₁
    have hcard : (N : ℝ) / 32 ≤ (S.card : ℝ) := by
      have : (N : ℝ) ≤ 32 * ((N₁ - N₁ / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp only [N₁]; omega : N ≤ 32 * (N₁ - N₁ / 2))
      simpa [S, Nat.card_Ioc] using (by linarith : (N : ℝ) / 32 ≤ ((N₁ - N₁ / 2 : ℕ) : ℝ))
    have hterm_low : ∀ k ∈ S, (|θ| ^ 2 / Real.pi ^ 2) * ((1 / 32 : ℝ) * (N : ℝ)) ^ (α₁ + 1) ≤
        (k : ℝ) ^ (α₁ - 1) * Real.sin (|θ| * (k : ℝ) / 2) ^ 2 := fun k hk ↦ by
      have hkm := Finset.mem_Ioc.mp hk; have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_le : (k : ℝ) ≤ (N : ℝ) / 8 := by
        have : 8 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp [N₁] at hkm; omega : 8 * k ≤ N)
        linarith
      have hk_ge : (1 / 32 : ℝ) * (N : ℝ) ≤ (k : ℝ) := by
        have : (N : ℝ) ≤ 32 * (k : ℝ) := by
          exact_mod_cast (by dsimp [N₁] at hkm; omega : N ≤ 32 * k)
        linarith
      have hjord : |θ| * (k : ℝ) / Real.pi ≤ Real.sin (|θ| * (k : ℝ) / 2) := by
        have := Real.mul_le_sin (x := |θ| * (k : ℝ) / 2) (by positivity)
          (by nlinarith [Real.pi_pos])
        linarith [show 2 / Real.pi * (|θ| * (k : ℝ) / 2) = |θ| * (k : ℝ) / Real.pi by ring]
      have hsq : (|θ| ^ 2 / Real.pi ^ 2) * (k : ℝ) ^ 2 ≤ Real.sin (|θ| * (k : ℝ) / 2) ^ 2 := by
        have := sq_le_sq' (by linarith [show 0 ≤ |θ| * (k : ℝ) / Real.pi by positivity]) hjord
        linarith [show (|θ| * (k : ℝ) / Real.pi) ^ 2 =
          (|θ| ^ 2 / Real.pi ^ 2) * (k : ℝ) ^ 2 by ring]
      refine ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk_ge (by linarith))
        (by positivity)).trans_eq (by
          rw [show (k : ℝ) ^ (α₁ + 1) = (k : ℝ) ^ (α₁ - 1) * (k : ℝ) ^ (2 : ℝ) by
            rw [← Real.rpow_add hk0]; congr 1; ring, Real.rpow_two]; ring)).trans
        (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hk0.le _))
    have hsum_low : cA * χ ^ (-(α₁ - 2 * δ)) ≤
        Real.exp (-1) * ∑ k ∈ S, (k : ℝ) ^ (α₁ - 1) * Real.sin (|θ| * (k : ℝ) / 2) ^ 2 := by
      have h1 := Finset.sum_le_sum hterm_low; rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hθsq : χ ^ (2 + 2 * δ) ≤ |θ| ^ 2 := by
        have := sq_le_sq' (by linarith [Real.rpow_pos_of_pos hχ_pos (1 + δ)]) hθ_low
        rwa [← Real.rpow_natCast (χ ^ (1 + δ)) 2, ← Real.rpow_mul hχ_pos.le,
          show (1 + δ) * (2 : ℕ) = 2 + 2 * δ by push_cast; ring] at this
      rw [show cA * χ ^ (-(α₁ - 2 * δ)) = Real.exp (-1) * ((1 / 32 : ℝ) * ((1 / Real.pi ^ 2) *
          (1 / 32 : ℝ) ^ (α₁ + 1) * (χ ^ (2 + 2 * δ) * ((1 / 2 : ℝ) * χ⁻¹) ^ (α₁ + 2)))) by
        dsimp only [cA]; rw [Real.mul_rpow (by positivity) (inv_pos.mpr hχ_pos).le,
          Real.inv_rpow hχ_pos.le, ← Real.rpow_neg hχ_pos.le, ← mul_assoc (χ ^ (2 + 2 * δ)),
          mul_comm (χ ^ (2 + 2 * δ)), mul_assoc ((1 / 2 : ℝ) ^ (α₁ + 2)), ← Real.rpow_add hχ_pos,
          show 2 + 2 * δ + -(α₁ + 2) = -(α₁ - 2 * δ) by ring]; ring]
      exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul hθsq (Real.rpow_le_rpow (by positivity) hN_low (by linarith)) (by positivity)
          (by positivity)) (by positivity)) (by positivity)) (Real.exp_nonneg _)).trans_eq (by
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
          show (N : ℝ) ^ (α₁ + 2) = (N : ℝ) * (N : ℝ) ^ (α₁ + 1) by
            rw [mul_comm, ← Real.rpow_add_one (Nat.cast_pos.mpr (by omega)).ne']; congr 1; ring]
        ring)).trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcard
        (by positivity)).trans h1) (Real.exp_nonneg _))
    exact ((by nlinarith [Real.rpow_pos_of_pos hχ_pos (-f)] : χ ^ (-f) ≤
      c₀ * χ ^ (-(α₁ - 2 * δ))).trans (mul_le_mul_of_nonneg_right (min_le_left cA cB)
        (Real.rpow_nonneg hχ_pos.le _))).trans (hsum_low.trans (hsub_le S fun k hk ↦ by
          have := Finset.mem_Ioc.mp hk; dsimp only [N₁] at this; omega))
  · push Not at hcase; let M : ℕ := (N + 1) / 2; let S : Finset ℕ := Finset.Ico M (N + 1)
    have hcos_sum : |∑ k ∈ S, Real.cos (|θ| * (k : ℝ))| ≤ Real.pi / |θ| := by
      have hsin_low : |θ| / Real.pi ≤ Real.sin (|θ| / 2) := by
        have := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
        linarith [show 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi by ring]
      have hsin0 : 0 < Real.sin (|θ| / 2) := lt_of_lt_of_le (div_pos hθ_pos Real.pi_pos) hsin_low
      have htel : 2 * Real.sin (|θ| / 2) * ∑ k ∈ S, Real.cos (|θ| * (k : ℝ)) =
          Real.sin (|θ| * (((N + 1 : ℕ) : ℝ) - 1 / 2)) - Real.sin (|θ| * ((M : ℝ) - 1 / 2)) := by
        rw [Finset.mul_sum, ← Finset.sum_Ico_sub
          (fun k : ℕ ↦ Real.sin (|θ| * ((k : ℝ) - 1 / 2))) (by dsimp only [M]; omega)]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show |θ| * (((k + 1 : ℕ) : ℝ) - 1 / 2) = |θ| * (k : ℝ) + |θ| / 2 by push_cast; ring,
            show |θ| * ((k : ℝ) - 1 / 2) = |θ| * (k : ℝ) - |θ| / 2 by ring,
            Real.sin_add, Real.sin_sub]; ring
      have habs : |2 * Real.sin (|θ| / 2) * ∑ k ∈ S, Real.cos (|θ| * (k : ℝ))| ≤ 2 :=
        htel ▸ (abs_sub _ _).trans (by
          linarith [Real.abs_sin_le_one (|θ| * (((N + 1 : ℕ) : ℝ) - 1 / 2)),
            Real.abs_sin_le_one (|θ| * ((M : ℝ) - 1 / 2))])
      rw [abs_mul, abs_of_pos (mul_pos two_pos hsin0)] at habs
      exact ((le_div_iff₀ hsin0).mpr (by linarith)).trans
        ((one_div_le_one_div_of_le (div_pos hθ_pos Real.pi_pos) hsin_low).trans_eq
          (by field_simp [hθ_pos.ne']))
    have hsin_sum : (N : ℝ) / 8 ≤ ∑ k ∈ S, Real.sin (|θ| * (k : ℝ) / 2) ^ 2 := by
      have h1 (k : ℕ) : Real.sin (|θ| * (k : ℝ) / 2) ^ 2 = (1 - Real.cos (|θ| * (k : ℝ))) / 2 := by
        have := Real.cos_two_mul (|θ| * (k : ℝ) / 2)
        have := Real.sin_sq_add_cos_sq (|θ| * (k : ℝ) / 2)
        rw [show 2 * (|θ| * (k : ℝ) / 2) = |θ| * (k : ℝ) by ring] at *; linarith
      simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have hL : (N : ℝ) / 2 ≤ ((N + 1 - M : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ 2 * ((N + 1 - M : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp only [M]; omega : N ≤ 2 * (N + 1 - M))
        linarith
      have hpi : Real.pi / |θ| ≤ (N : ℝ) / 8 := (div_le_iff₀ hθ_pos).mpr (by linarith)
      rw [show (S.card : ℝ) = ((N + 1 - M : ℕ) : ℝ) by simp [S, Nat.card_Ico]]
      linarith [(le_abs_self _).trans hcos_sum, hL, hpi]
    have hpow_min (k : ℕ) (hk : k ∈ S) : min 1 (2 ^ (1 - α₁)) * (N : ℝ) ^ (α₁ - 1) ≤
        (k : ℝ) ^ (α₁ - 1) := by
      have hkm := Finset.mem_Ico.mp hk; have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by dsimp only [M] at hkm; omega)
      rcases le_total 0 (α₁ - 1) with h | h
      · have hk_ge : (N : ℝ) / 2 ≤ (k : ℝ) := by
          have : (N : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by dsimp [M] at hkm; omega : N ≤ 2 * k)
          linarith
        have hstep : min 1 (2 ^ (1 - α₁)) * (N : ℝ) ^ (α₁ - 1) ≤ ((N : ℝ) / 2) ^ (α₁ - 1) := by
          rw [Real.div_rpow hN0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
            neg_sub, mul_comm ((N : ℝ) ^ _)]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hN0.le _)
        exact hstep.trans (Real.rpow_le_rpow (by positivity) hk_ge h)
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hN0.le _)).trans
          (by rw [one_mul]; exact Real.rpow_le_rpow_of_nonpos hk0 (by exact_mod_cast
            (by omega : k ≤ N)) h)
    have hsum_low : cB * χ ^ (-α₁) ≤
        Real.exp (-1) * ∑ k ∈ S, (k : ℝ) ^ (α₁ - 1) * Real.sin (|θ| * (k : ℝ) / 2) ^ 2 := by
      rw [show cB * χ ^ (-α₁) = Real.exp (-1) *
          (min 1 (2 ^ (1 - α₁)) * (1 / 8) * ((1 / 2 : ℝ) * χ⁻¹) ^ α₁) by
        dsimp only [cB]; rw [Real.mul_rpow (by positivity) (inv_pos.mpr hχ_pos).le,
          Real.inv_rpow hχ_pos.le, ← Real.rpow_neg hχ_pos.le]; ring]
      have hstep : Real.exp (-1) * (min 1 (2 ^ (1 - α₁)) * (1 / 8) * (N : ℝ) ^ α₁) =
          Real.exp (-1) * ((min 1 (2 ^ (1 - α₁)) * (N : ℝ) ^ (α₁ - 1)) * ((N : ℝ) / 8)) := by
        rw [show (N : ℝ) ^ α₁ = (N : ℝ) ^ (α₁ - 1) * (N : ℝ) by
          rw [← Real.rpow_add_one (Nat.cast_pos.mpr (by omega)).ne', sub_add_cancel]]; ring
      refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by positivity) hN_low hα₁.le) (by positivity)) (Real.exp_nonneg _)).trans_eq hstep).trans
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsin_sum (by positivity)).trans <| by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_right (hpow_min k hk) (sq_nonneg _)) (Real.exp_nonneg _))
    have hpow_cmp : χ ^ (-f) ≤ c₀ * χ ^ (-α₁) := by
      have := Real.rpow_le_rpow_of_exponent_ge hχ_pos (hχ_64.trans (by norm_num))
        (by linarith : -α₁ ≤ -(α₁ - 2 * δ))
      nlinarith [Real.rpow_pos_of_pos hχ_pos (-f)]
    exact (hpow_cmp.trans (mul_le_mul_of_nonneg_right (min_le_right cA cB)
      (Real.rpow_nonneg hχ_pos.le _))).trans (hsum_low.trans (hsub_le S fun k hk ↦ by
        have := Finset.mem_Ico.mp hk; dsimp only [M] at this; omega))

end Asymptotics
