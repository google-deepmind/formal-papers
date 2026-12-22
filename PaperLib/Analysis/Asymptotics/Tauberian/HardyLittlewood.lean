module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
import PaperLib.Analysis.Asymptotics.Tauberian.PolynomialSqueeze
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Hardy–Littlewood–Karamata Tauberian and Equivalence Theorems

Building on `PaperLib.Analysis.Asymptotics.Tauberian.Abelian` and
`PaperLib.Analysis.Asymptotics.Tauberian.PolynomialSqueeze`, this module proves the continuous
Laplace and discrete power-series Hardy–Littlewood–Karamata Tauberian theorems for nonnegative
integrands and sequences, together with the full Laplace–integral equivalence via Tonelli/Fubini
and Karamata's Abelian theorem.

## Main declarations

- `Asymptotics.IsSlowlyVarying.tendsto_integral_div_of_tendsto_laplace`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_integral_of_isEquivalent_laplace`: continuous
  Hardy–Littlewood–Karamata Tauberian theorem for Laplace integrals of nonnegative functions.
- `Asymptotics.IsSlowlyVarying.integrableOn_and_isEquivalent_laplace_iff_isEquivalent_integral`:
  full continuous Hardy–Littlewood–Karamata equivalence between Laplace transform asymptotics as
  $s \to 0^+$ and integral asymptotics as $T \to +\infty$.
- `Asymptotics.IsSlowlyVarying.tendsto_sum_range_div_of_tendsto_powerSeries`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_sum_range_of_isEquivalent_powerSeries`: discrete
  Hardy–Littlewood–Karamata Tauberian theorem for nonnegative power series.

## References

* Azam Imomov, *On conditioned limit structure of the Markov branching process without finite
  second moment*, arXiv:2201.01941 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Polynomial
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### Hardy–Littlewood–Karamata Tauberian and Equivalence Theorems -/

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

private lemma laplace_poly_expand {f : ℝ → ℝ} (P : ℝ[X]) (s t : ℝ) :
    Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t) := by
  rw [P.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.exp_natCast_mul]
  have hexp : Real.exp (-s * t) * Real.exp (j * (-s * t)) =
      Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc Real.exp (-s * t) * (P.coeff j * Real.exp (j * (-s * t))) * f t
      = P.coeff j * ((Real.exp (-s * t) * Real.exp (j * (-s * t))) * f t) := by ring
    _ = P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t) := by rw [hexp]

private lemma integrableOn_laplace_poly_mul {f : ℝ → ℝ}
    (hint : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (P : ℝ[X]) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t)
      (Ioi 0) volume := by
  have hsum : IntegrableOn
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t)) (Ioi 0) volume :=
    integrable_finsetSum _ fun j _ ↦
      (hint (((j + 1 : ℕ) : ℝ) * s) (by positivity)).const_mul (P.coeff j)
  exact hsum.congr_fun (fun t _ ↦ (laplace_poly_expand P s t).symm) measurableSet_Ioi

private lemma tendsto_laplace_polynomial_eval {L f : ℝ → ℝ} (hL : IsSlowlyVarying L)
    {ρ C : ℝ}
    (hint : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hlim : Tendsto (fun s : ℝ ↦ (∫ t in Ioi 0, Real.exp (-s * t) * f t) / (s ^ (-ρ) * L s⁻¹))
      (𝓝[>] 0) (𝓝 C))
    (P : ℝ[X]) :
    Tendsto (fun s : ℝ ↦
      (∫ t in Ioi 0, Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t) /
        (s ^ (-ρ) * L s⁻¹))
      (𝓝[>] 0)
      (𝓝 (C * P.sum (fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ)))) := by
  rw [P.sum_over_range (f := fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ))
    (fun j ↦ zero_mul (((j + 1 : ℕ) : ℝ) ^ (-ρ)))]
  have h_term : ∀ j : ℕ, Tendsto (fun s : ℝ ↦
      P.coeff j * ((∫ t in Ioi 0, Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t) /
        (s ^ (-ρ) * L s⁻¹)))
      (𝓝[>] 0) (𝓝 (P.coeff j * (C * ((j + 1 : ℕ) : ℝ) ^ (-ρ)))) := fun j ↦ by
    let c : ℝ := (j + 1 : ℕ)
    have hc_pos : 0 < c := by positivity
    have h_map : Tendsto (fun s : ℝ ↦ c * s) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (continuous_const_mul c).tendsto (0 : ℝ)),
        eventually_mem_nhdsWithin.mono fun s hs ↦ mul_pos hc_pos hs⟩
    have h_sv : Tendsto (fun s : ℝ ↦ L (c * s)⁻¹ / L s⁻¹) (𝓝[>] 0) (𝓝 1) :=
      ((hL.tendsto_div (inv_pos.mpr hc_pos)).comp tendsto_inv_nhdsGT_zero).congr fun s ↦ by
        change L (c⁻¹ * s⁻¹) / L s⁻¹ = L (c * s)⁻¹ / L s⁻¹; rw [mul_inv_rev, mul_comm]
    have h_lap : Tendsto
        (fun s : ℝ ↦ (∫ t in Ioi 0, Real.exp (-(c * s) * t) * f t) / ((c * s) ^ (-ρ) * L (c * s)⁻¹))
        (𝓝[>] 0) (𝓝 C) := hlim.comp h_map
    have h_prod := (h_lap.mul h_sv).const_mul (c ^ (-ρ))
    rw [mul_one, mul_comm (c ^ (-ρ))] at h_prod
    refine (h_prod.const_mul (P.coeff j)).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually hL.eventually_ne_zero,
      h_map.eventually (tendsto_inv_nhdsGT_zero.eventually hL.eventually_ne_zero)]
      with s (hs : 0 < s) hLs hLcs
    let I : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-(c * s) * t) * f t
    let Lcs : ℝ := L (c * s)⁻¹
    let Ls : ℝ := L s⁻¹
    have hLcs' : Lcs ≠ 0 := hLcs
    have hLs' : Ls ≠ 0 := hLs
    change P.coeff j * (c ^ (-ρ) * (I / ((c * s) ^ (-ρ) * Lcs) * (Lcs / Ls))) =
      P.coeff j * (I / (s ^ (-ρ) * Ls))
    rw [Real.mul_rpow hc_pos.le hs.le]
    field_simp [(Real.rpow_pos_of_pos hc_pos (-ρ)).ne', (Real.rpow_pos_of_pos hs (-ρ)).ne',
      hLs', hLcs']
  have h_sum := tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j _ ↦ h_term j
  rw [show (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (C * ((j + 1 : ℕ) : ℝ) ^ (-ρ))) =
    C * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * ((j + 1 : ℕ) : ℝ) ^ (-ρ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ laplace_poly_expand P s t),
    integral_finsetSum _ fun j _ ↦
      (hint (((j + 1 : ℕ) : ℝ) * s) (by positivity)).const_mul (P.coeff j),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, mul_div_assoc]

private lemma exp_step_mul_eq_indicator {f : ℝ → ℝ} {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    (if Real.exp (-1) ≤ Real.exp (-T⁻¹ * t) then (1 : ℝ) else 0) * f t =
      (Ioc (0 : ℝ) T).indicator f t := by
  have h_iff : Real.exp (-1) ≤ Real.exp (-T⁻¹ * t) ↔ t ≤ T := by
    rw [Real.exp_le_exp]
    exact ⟨fun h ↦ by
      have hm := mul_le_mul_of_nonneg_left h hT.le
      rwa [mul_neg, mul_one, ← mul_assoc, mul_neg, mul_inv_cancel₀ hT.ne', neg_one_mul,
        neg_le_neg_iff] at hm,
      fun h ↦ by have hd := (div_le_one hT).mpr h; rw [div_eq_inv_mul] at hd; linarith⟩
  by_cases htT : t ≤ T
  · rw [ite_eq_left (h_iff.mpr htT), one_mul, indicator_of_mem (s := Ioc (0 : ℝ) T) ⟨ht, htT⟩]
  · rw [ite_eq_right (mt h_iff.mp htT), zero_mul,
      indicator_of_notMem (s := Ioc (0 : ℝ) T) (fun h ↦ htT h.2)]

private lemma integrableOn_exp_step_mul {f : ℝ → ℝ}
    (hloc : LocallyIntegrableOn f (Ici 0) volume) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t ↦ (if Real.exp (-1) ≤ Real.exp (-T⁻¹ * t) then (1 : ℝ) else 0) * f t)
      (Ioi 0) volume := by
  have h_f_T : IntegrableOn ((Ioc (0 : ℝ) T).indicator f) (Ioi 0) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
    change IntegrableOn f (Ioc 0 T) (volume.restrict (Ioi 0))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  exact h_f_T.congr_fun (fun t ht ↦ (exp_step_mul_eq_indicator hT ht).symm) measurableSet_Ioi

/-- Continuous Hardy–Littlewood–Karamata Tauberian Theorem: if $f$ is locally integrable on
$[0, \infty)$, $f(t) \ge 0$ for all $t > 0$, $\mathrm{e}^{-s t} f(t)$ is integrable on $(0, \infty)$
for every $s > 0$, $L$ is slowly varying at $+\infty$, $\rho \ge 0$, and
$\lim_{s \to 0^+} (\int_0^\infty \mathrm{e}^{-s t} f(t)\,\mathrm{d}t) / (s^{-\rho} L(s^{-1})) = C$,
then $\lim_{T \to +\infty} (\int_0^T f(t)\,\mathrm{d}t) / (T^\rho L(T)) = C / \Gamma(\rho + 1)$. -/
theorem IsSlowlyVarying.tendsto_integral_div_of_tendsto_laplace {L f : ℝ → ℝ}
    (hL : IsSlowlyVarying L) {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hloc : LocallyIntegrableOn f (Ici 0) volume)
    (hint : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hf0 : ∀ t > 0, 0 ≤ f t)
    (hlim : Tendsto (fun s : ℝ ↦ (∫ t in Ioi 0, Real.exp (-s * t) * f t) / (s ^ (-ρ) * L s⁻¹))
      (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f t) / (T ^ ρ * L T)) atTop
      (𝓝 (C / Real.Gamma (ρ + 1))) := by
  have hC_nonneg : 0 ≤ C := ge_of_tendsto hlim <| by
    filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually hL.eventually_pos] with s (hs : 0 < s) hLs
    exact div_nonneg
      (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg (Real.exp_nonneg _) (hf0 t ht))
      (mul_pos (Real.rpow_pos_of_pos hs _) hLs).le
  have h_step_eq : ∀ T > (0 : ℝ), ∫ t in (0 : ℝ)..T, f t =
      ∫ t in Ioi (0 : ℝ), (if Real.exp (-1) ≤ Real.exp (-T⁻¹ * t) then (1 : ℝ) else 0) * f t :=
    fun T hT ↦ by
      rw [intervalIntegral.integral_of_le hT.le,
        setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ exp_step_mul_eq_indicator hT ht),
        setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with T hT hLT
      rw [intervalIntegral.integral_of_le hT.le]
      exact ha0.trans_le (div_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hf0 t ht.1)
        (mul_pos (Real.rpow_pos_of_pos hT ρ) hLT).le)
    · have hC_pos : 0 < C := by
        by_contra hC0; rw [le_antisymm (not_lt.mp hC0) hC_nonneg, zero_div] at ha; linarith
      let η : ℝ := (C / Real.Gamma (ρ + 1) - a) / (2 * C)
      obtain ⟨P, hP_le, hP_sum⟩ :=
        exists_polynomial_le_exp_step_div hρ (div_pos (sub_pos.mpr ha) (by positivity) : 0 < η)
      have h_lim_P := (tendsto_laplace_polynomial_eval hL hint hlim P).comp
        tendsto_inv_atTop_nhdsGT_zero
      have h_target_gt : a < C * P.sum (fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ)) := by
        have h1 := mul_le_mul_of_nonneg_left hP_sum hC_pos.le
        have h2 : C * ((Real.Gamma (ρ + 1))⁻¹ - η) = (a + C / Real.Gamma (ρ + 1)) / 2 := by
          dsimp only [η]; rw [mul_sub, ← div_eq_mul_inv]; field_simp [hC_pos.ne']; ring
        linarith
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
        h_lim_P.eventually (lt_mem_nhds h_target_gt)] with T hT hLT hTP
      dsimp only [Function.comp_apply] at hTP
      rw [inv_inv, Real.inv_rpow hT.le, Real.rpow_neg hT.le, inv_inv] at hTP
      refine hTP.trans_le (div_le_div_of_nonneg_right ?_
        (mul_pos (Real.rpow_pos_of_pos hT ρ) hLT).le)
      rw [h_step_eq T hT]
      exact setIntegral_mono_on (integrableOn_laplace_poly_mul hint P (inv_pos.mpr hT))
        (integrableOn_exp_step_mul hloc hT) measurableSet_Ioi fun t ht ↦
        mul_le_mul_of_nonneg_right (hP_le _ ⟨Real.exp_nonneg _,
          Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr hT, show (0 : ℝ) < t from ht])⟩)
          (hf0 t ht)
  · let η : ℝ := (b - C / Real.Gamma (ρ + 1)) / (2 * (C + 1))
    obtain ⟨P, hP_ge, hP_sum⟩ :=
      exists_polynomial_ge_exp_step_div hρ (div_pos (sub_pos.mpr hb) (by positivity) : 0 < η)
    have h_lim_P := (tendsto_laplace_polynomial_eval hL hint hlim P).comp
      tendsto_inv_atTop_nhdsGT_zero
    have h_target_lt : C * P.sum (fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ)) < b := by
      have h1 := mul_le_mul_of_nonneg_left hP_sum hC_nonneg
      rw [mul_add, ← div_eq_mul_inv] at h1
      have h2 : C * η < b - C / Real.Gamma (ρ + 1) := by
        dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [sub_pos.mpr hb]
      linarith
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
      h_lim_P.eventually (gt_mem_nhds h_target_lt)] with T hT hLT hTP
    dsimp only [Function.comp_apply] at hTP
    rw [inv_inv, Real.inv_rpow hT.le, Real.rpow_neg hT.le, inv_inv] at hTP
    refine (div_le_div_of_nonneg_right ?_
      (mul_pos (Real.rpow_pos_of_pos hT ρ) hLT).le).trans_lt hTP
    rw [h_step_eq T hT]
    exact setIntegral_mono_on (integrableOn_exp_step_mul hloc hT)
      (integrableOn_laplace_poly_mul hint P (inv_pos.mpr hT)) measurableSet_Ioi fun t ht ↦
      mul_le_mul_of_nonneg_right (hP_ge _ ⟨Real.exp_nonneg _,
        Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr hT, show (0 : ℝ) < t from ht])⟩)
        (hf0 t ht)

/-- Asymptotic-equivalence form of the continuous Hardy–Littlewood–Karamata Tauberian Theorem when
$C > 0$. -/
theorem IsSlowlyVarying.isEquivalent_integral_of_isEquivalent_laplace {L f : ℝ → ℝ}
    (hL : IsSlowlyVarying L) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 < C)
    (hloc : LocallyIntegrableOn f (Ici 0) volume)
    (hint : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hf0 : ∀ t > 0, 0 ≤ f t)
    (heq : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * f t) ~[𝓝[>] 0]
      (fun s ↦ C * s ^ (-ρ) * L s⁻¹)) :
    (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) ~[atTop]
      (fun T ↦ (C / Real.Gamma (ρ + 1)) * T ^ ρ * L T) := by
  have hg_ne : ∀ᶠ s : ℝ in 𝓝[>] 0, s ^ (-ρ) * L s⁻¹ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually hL.eventually_ne_zero] with s (hs : 0 < s) hLs
    exact mul_ne_zero (Real.rpow_pos_of_pos hs (-ρ)).ne' hLs
  have hlimC := tendsto_div_of_isEquivalent_const_mul hC.ne' hg_ne
    (heq.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring))
  exact (isEquivalent_of_tendsto_div_const
    (div_pos hC (Real.Gamma_pos_of_pos (by linarith))).ne'
    (hL.tendsto_integral_div_of_tendsto_laplace hρ hloc hint hf0 hlimC)).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring)

private lemma locallyIntegrableOn_primitive {f : ℝ → ℝ}
    (hloc : LocallyIntegrableOn f (Ici 0) volume) :
    LocallyIntegrableOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (Ici 0) volume := by
  refine ContinuousOn.locallyIntegrableOn (fun x hx ↦ ?_) measurableSet_Ici
  have hx0 : 0 ≤ x := hx
  have h_int : IntervalIntegrable f volume 0 (x + 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
  have h_cont : ContinuousOn (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, f t) (Icc 0 (x + 1)) :=
    uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1) ▸
      intervalIntegral.continuousOn_primitive_interval' h_int left_mem_uIcc
  exact (h_cont x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
      fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩)

private lemma laplace_fubini_iff {f : ℝ → ℝ} (hloc : LocallyIntegrableOn f (Ici 0) volume)
    (hf0 : ∀ t > 0, 0 ≤ f t) {s : ℝ} (hs : 0 < s) :
    (IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume ↔
      IntegrableOn (fun x ↦ Real.exp (-s * x) * ∫ t in (0 : ℝ)..x, f t) (Ioi 0) volume) ∧
    (IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume →
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t =
        s * ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * ∫ t in (0 : ℝ)..x, f t) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g : ℝ → ℝ → ℝ := fun t x ↦ if t < x then s * Real.exp (-s * x) * f t else 0
  have hg_meas : AEStronglyMeasurable (Function.uncurry g) (μ.prod μ) := by
    rw [show Function.uncurry g =
      {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ s * Real.exp (-s * p.2) * f p.1) by
        ext ⟨t, x⟩; simp [g, indicator]]
    exact (((continuous_const.mul
      ((continuous_const.mul continuous_snd).rexp)).aestronglyMeasurable).mul
      (hloc.mono_set Ioi_subset_Ici_self).aestronglyMeasurable.comp_fst).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h_col_eq_ind : ∀ x : ℝ,
      (fun t ↦ g t x) = (Iio x).indicator (fun t ↦ (s * Real.exp (-s * x)) * f t) := fun x ↦ by
    ext t; dsimp only [g]
    by_cases ht : t < x
    · rw [ite_eq_left ht, indicator_of_mem ht]
    · rw [ite_eq_right ht, indicator_of_notMem ht]
  have h_row_eq_ind : ∀ t : ℝ,
      (fun x ↦ g t x) = (Ioi t).indicator (fun x ↦ (s * f t) * Real.exp ((-s) * x)) := fun t ↦ by
    ext x; dsimp only [g]
    by_cases hx : t < x
    · rw [ite_eq_left hx, indicator_of_mem hx]; ring
    · rw [ite_eq_right hx, indicator_of_notMem hx]
  have h_col_int : ∀ x > (0 : ℝ), Integrable (fun t ↦ g t x) μ := fun x _ ↦ by
    rw [h_col_eq_ind x, integrable_indicator_iff measurableSet_Iio]
    change IntegrableOn (fun t ↦ (s * Real.exp (-s * x)) * f t) (Iio x) (volume.restrict (Ioi 0))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact ((hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioo_subset_Icc_self).const_mul _
  have h_row_int : ∀ t > (0 : ℝ), Integrable (fun x ↦ g t x) μ := fun t ht ↦ by
    rw [h_row_eq_ind t, integrable_indicator_iff measurableSet_Ioi]
    change IntegrableOn (fun x ↦ (s * f t) * Real.exp ((-s) * x)) (Ioi t) (volume.restrict (Ioi 0))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi ht.le)]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) t).const_mul _
  have h_col_eq : ∀ x > (0 : ℝ), ∫ t, g t x ∂μ =
      s * (Real.exp (-s * x) * ∫ t in (0 : ℝ)..x, f t) := fun x hx ↦ by
    rw [h_col_eq_ind x, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]; ring
  have h_row_eq : ∀ t > (0 : ℝ), ∫ x, g t x ∂μ = Real.exp (-s * t) * f t := fun t ht ↦ by
    rw [h_row_eq_ind t, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ht.le),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) t]
    field_simp [hs.ne']
  have hg_nonneg : ∀ t > (0 : ℝ), ∀ x > (0 : ℝ), ‖g t x‖ = g t x := fun t ht x _ ↦ by
    dsimp only [g]; split_ifs with htx
    · rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg hs.le (Real.exp_nonneg _)) (hf0 t ht))]
    · exact norm_zero
  have h_left : Integrable (Function.uncurry g) (μ.prod μ) ↔
      IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume := by
    refine ⟨fun hG ↦
      hG.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono h_row_eq),
      fun hint ↦ (integrable_prod_iff hg_meas).mpr
        ⟨(ae_restrict_mem measurableSet_Ioi).mono h_row_int, hint.norm.congr ?_⟩⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖Real.exp (-s * t) * f t‖ = ∫ x, ‖g t x‖ ∂μ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf0 t ht)),
      ← h_row_eq t ht,
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hg_nonneg t ht x hx).symm]
  have h_right : Integrable (Function.uncurry g) (μ.prod μ) ↔
      IntegrableOn (fun x ↦ Real.exp (-s * x) * ∫ t in (0 : ℝ)..x, f t) (Ioi 0) volume := by
    refine ⟨fun hG ↦ (hG.integral_prod_right.const_mul s⁻¹).congr ?_,
      fun hint ↦ (integrable_prod_iff' hg_meas).mpr
        ⟨(ae_restrict_mem measurableSet_Ioi).mono h_col_int, (hint.norm.const_mul s).congr ?_⟩⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change s⁻¹ * ∫ t, g t x ∂μ = Real.exp (-s * x) * ∫ t in (0 : ℝ)..x, f t
      rw [h_col_eq x hx, inv_mul_cancel_left₀ hs.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hF0 : 0 ≤ ∫ t in (0 : ℝ)..x, f t := by
        rw [intervalIntegral.integral_of_le hx.le]
        exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hf0 t ht.1
      change s * ‖Real.exp (-s * x) * ∫ t in (0 : ℝ)..x, f t‖ = ∫ t, ‖g t x‖ ∂μ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hF0), ← h_col_eq x hx,
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hg_nonneg t ht x hx).symm]
  refine ⟨h_left.symm.trans h_right, fun hint ↦ ?_⟩
  have hswap := integral_integral_swap (h_left.mpr hint)
  have h1 : ∫ t, (∫ x, g t x ∂μ) ∂μ = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h_row_eq t ht
  have h2 : ∫ x, (∫ t, g t x ∂μ) ∂μ =
      s * ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * ∫ t in (0 : ℝ)..x, f t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ h_col_eq x hx
  exact h1.symm.trans (hswap.trans h2)

/-- Full Hardy–Littlewood–Karamata Equivalence Theorem: for $f$ locally integrable on $[0, \infty)$
with $f(t) \ge 0$ for all $t > 0$, Borel measurable slowly varying $L$, $\rho \ge 0$, and $C > 0$,
global Laplace integrability together with
$\int_0^\infty \mathrm{e}^{-s t} f(t)\,\mathrm{d}t \sim C s^{-\rho} L(s^{-1})$ as $s \to 0^+$ holds
if and only if $\int_0^T f(t)\,\mathrm{d}t \sim \frac{C}{\Gamma(\rho + 1)} T^\rho L(T)$ as
$T \to +\infty$. -/
theorem IsSlowlyVarying.integrableOn_and_isEquivalent_laplace_iff_isEquivalent_integral
    {L f : ℝ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hC : 0 < C)
    (hloc : LocallyIntegrableOn f (Ici 0) volume) (hf0 : ∀ t > 0, 0 ≤ f t) :
    ((∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume) ∧
      ((fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * f t) ~[𝓝[>] 0]
        (fun s ↦ C * s ^ (-ρ) * L s⁻¹))) ↔
      ((fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) ~[atTop]
        (fun T ↦ (C / Real.Gamma (ρ + 1)) * T ^ ρ * L T)) := by
  refine ⟨fun ⟨hint, heq⟩ ↦
    hL.isEquivalent_integral_of_isEquivalent_laplace hρ hC hloc hint hf0 heq, fun heq_int ↦ ?_⟩
  let F : ℝ → ℝ := fun T ↦ ∫ t in (0 : ℝ)..T, f t
  have hF_loc : LocallyIntegrableOn F (Ici 0) volume := locallyIntegrableOn_primitive hloc
  have hΓ_pos : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hg_ne : ∀ᶠ T : ℝ in atTop, T ^ ρ * L T ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero] with T hT hLT
    exact mul_ne_zero (Real.rpow_pos_of_pos hT ρ).ne' hLT
  have hF_lim := tendsto_div_of_isEquivalent_const_mul (div_pos hC hΓ_pos).ne' hg_ne
    (heq_int.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring))
  have hF_bigO : F =O[atTop] (fun T ↦ T ^ ρ * L T) := (heq_int.isBigO).trans
    (by simpa only [mul_assoc] using
      (isBigO_refl (fun T : ℝ ↦ T ^ ρ * L T) atTop).const_mul_left (C / Real.Gamma (ρ + 1)))
  have hint_f : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume :=
    fun s hs ↦ (laplace_fubini_iff hloc hf0 hs).1.mpr
      (hL.integrableOn_exp_neg_mul_of_isBigO hmeas hF_loc hF_bigO hs)
  refine ⟨hint_f, ?_⟩
  have hab_F := hL.tendsto_integral_exp_neg_mul_div hmeas (by linarith : -1 < ρ) hF_loc hF_lim
  rw [div_mul_cancel₀ C hΓ_pos.ne'] at hab_F
  refine isEquivalent_of_tendsto_one ?_
  have h_one := hab_F.div_const C
  rw [div_self hC.ne'] at h_one
  refine h_one.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have h_ibp := (laplace_fubini_iff hloc hf0 hs).2 (hint_f s hs)
  dsimp only [F, Pi.div_apply]
  rw [h_ibp, show -(ρ + 1) = -1 + -ρ by ring, Real.rpow_add hs, Real.rpow_neg_one]
  field_simp [hs.ne', hC.ne']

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

private lemma stepSeq_intervalIntegral_nat (a : ℕ → ℝ) (N : ℕ) :
    ∫ t in (0 : ℝ)..(N : ℝ), a ⌊t⌋₊ = ∑ n ∈ Finset.range N, a n := by
  have hint : ∀ k < N,
      IntervalIntegrable (fun t : ℝ ↦ a ⌊t⌋₊) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun k _ ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by exact_mod_cast k.le_succ)).mpr
      (stepSeq_locallyIntegrableOn.integrableOn_compact_subset
        (fun x hx ↦ (Nat.cast_nonneg k).trans hx.1) isCompact_Icc)
  have h_adj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
    (n := N) hint
  rw [Nat.cast_zero] at h_adj; rw [← h_adj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by exact_mod_cast k.le_succ), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ congr_arg a
      ((Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1.le)).mpr
        ⟨ht.1.le, by exact_mod_cast ht.2⟩),
    setIntegral_const, Real.volume_real_Ioo,
    show ((k + 1 : ℕ) : ℝ) - k = 1 by push_cast; ring, max_eq_left zero_le_one, one_smul]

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

private lemma stepSeq_laplace {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * a ⌊t⌋₊) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * a ⌊t⌋₊ =
        ((1 - Real.exp (-s)) / s) * ∑' n : ℕ, a n * (Real.exp (-s)) ^ n := by
  let r : ℝ := Real.exp (-s)
  have h_summ : Summable (fun n : ℕ ↦ a n * r ^ n) :=
    hsum r ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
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
  have h_piece_val : ∀ n : ℕ, ∫ t in S n, Real.exp (-s * t) * a ⌊t⌋₊ =
      ((1 - r) / s) * (a n * r ^ n) := fun n ↦ by
    have h_eq : ∫ t in S n, Real.exp (-s * t) * a ⌊t⌋₊ = a n * ∫ t in S n, Real.exp (-s * t) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
      rw [(Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ht.1)).mpr ⟨ht.1, by exact_mod_cast ht.2⟩,
        mul_comm]
    rw [h_eq, show S n = Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) from rfl, integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by exact_mod_cast n.le_succ),
      intervalIntegral_exp_neg_mul hs n]; ring
  have h_norm_summ : Summable (fun n : ℕ ↦ ∫ t in S n, ‖Real.exp (-s * t) * a ⌊t⌋₊‖) := by
    refine (h_summ.mul_left ((1 - r) / s)).congr fun n ↦ ?_
    rw [← h_piece_val n]; refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
    rw [Real.norm_eq_abs, (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ht.1)).mpr
      ⟨ht.1, by exact_mod_cast ht.2⟩, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (ha0 n))]
  have h_int_Ici : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * a ⌊t⌋₊) (Ici 0) volume :=
    h_iUnion ▸ integrableOn_iUnion_of_summable_integral_norm h_piece_int h_norm_summ
  refine ⟨h_int_Ici.mono_set Ioi_subset_Ici_self, ?_⟩
  rw [← integral_Ici_eq_integral_Ioi, h_iUnion,
    (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hS_disj
      (h_iUnion ▸ h_int_Ici)).tsum_eq.symm,
    tsum_congr h_piece_val, tsum_mul_left]

/-- Discrete Hardy–Littlewood–Karamata Power-Series Tauberian Theorem: for a nonnegative sequence
$(a_n)$ whose power series $\sum_{n=0}^\infty a_n r^n$ converges on $(0, 1)$, a Borel measurable
slowly varying function $L$, and $\rho \ge 0$, if
$\lim_{r \to 1^-} (\sum_{n=0}^\infty a_n r^n) / ((1 - r)^{-\rho} L((1 - r)^{-1})) = C$, then
$\lim_{N \to \infty} (\sum_{n < N} a_n) / (N^\rho L(N)) = C / \Gamma(\rho + 1)$. -/
theorem IsSlowlyVarying.tendsto_sum_range_div_of_tendsto_powerSeries {L : ℝ → ℝ} {a : ℕ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (ha0 : ∀ n, 0 ≤ a n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (hlim : Tendsto (fun r : ℝ ↦ (∑' n : ℕ, a n * r ^ n) / ((1 - r) ^ (-ρ) * L (1 - r)⁻¹))
      (𝓝[<] 1) (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / ((N : ℝ) ^ ρ * L N)) atTop
      (𝓝 (C / Real.Gamma (ρ + 1))) := by
  have h_exp_div : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) 1 0 :=
      (((hasDerivAt_neg' (0 : ℝ)).exp).neg).congr_deriv (by simp)
    refine hd.tendsto_slope_zero_right.congr' (eventually_mem_nhdsWithin.mono fun s _ ↦ ?_)
    dsimp only
    rw [zero_add, neg_zero, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]; ring
  have h_L_ratio : Tendsto (fun s : ℝ ↦ L (1 - Real.exp (-s))⁻¹ / L s⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h_uct := hL.tendstoUniformlyOn_div hmeas (a := 1 / 2) (b := 2) (by norm_num)
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_uct ε hε)
    have h_c_lim : Tendsto (fun s : ℝ ↦ s / (1 - Real.exp (-s))) (𝓝[>] 0) (𝓝 1) := by
      simpa using h_exp_div.inv₀ one_ne_zero
    have h_Icc : Icc (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    have h_ev := (h_c_lim.eventually h_Icc).and
      (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop X))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
    obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
    refine ⟨δ, hδ_pos, fun s hs_pos hs_dist ↦ ?_⟩
    obtain ⟨hc_Icc, hX_le⟩ := hδ hs_dist hs_pos
    have hs0 : 0 < s := hs_pos
    have h_step := hX s⁻¹ hX_le (s / (1 - Real.exp (-s))) hc_Icc
    have h1 : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs0))
    rwa [show s / (1 - Real.exp (-s)) * s⁻¹ = (1 - Real.exp (-s))⁻¹ by
      field_simp [hs0.ne', h1.ne'], dist_comm] at h_step
  have h_rmap : Tendsto (fun s : ℝ ↦ Real.exp (-s)) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.rexp.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have h_inv1_top : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s))⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))))
    have h0 : Tendsto (fun s : ℝ ↦ (1 : ℝ) - Real.exp (-s)) (𝓝[>] 0) (𝓝 (1 - Real.exp (-0))) :=
      tendsto_const_nhds.sub ((continuous_neg.rexp.tendsto 0).mono_left nhdsWithin_le_nhds)
    rwa [neg_zero, Real.exp_zero, sub_self] at h0
  have h_lap_lim : Tendsto (fun s : ℝ ↦
      (∫ t in Ioi 0, Real.exp (-s * t) * a ⌊t⌋₊) / (s ^ (-ρ) * L s⁻¹)) (𝓝[>] 0) (𝓝 C) := by
    have h_pow : Tendsto (fun s : ℝ ↦ ((1 - Real.exp (-s)) / s) ^ (1 - ρ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using h_exp_div.rpow_const (Or.inl one_ne_zero)
    have h_prod := (h_pow.mul h_L_ratio).mul (hlim.comp h_rmap)
    rw [one_mul, one_mul] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually hL.eventually_ne_zero,
      h_inv1_top.eventually hL.eventually_ne_zero] with s (hs : 0 < s) hLs hL1s
    dsimp only [Function.comp_apply] at hL1s ⊢
    rw [(stepSeq_laplace ha0 hsum hs).2]
    have h1s_pos : 0 < 1 - Real.exp (-s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
    rw [show 1 - ρ = 1 + -ρ by ring, Real.rpow_add (div_pos h1s_pos hs), Real.rpow_one,
      Real.div_rpow h1s_pos.le hs.le]
    field_simp [hs.ne', h1s_pos.ne', (Real.rpow_pos_of_pos hs (-ρ)).ne',
      (Real.rpow_pos_of_pos h1s_pos (-ρ)).ne', hLs, hL1s]
  exact ((hL.tendsto_integral_div_of_tendsto_laplace hρ stepSeq_locallyIntegrableOn
    (fun s hs ↦ (stepSeq_laplace ha0 hsum hs).1) (fun t _ ↦ ha0 ⌊t⌋₊) h_lap_lim).comp
    tendsto_natCast_atTop_atTop).congr fun N ↦ by
      dsimp only [Function.comp_apply]; rw [stepSeq_intervalIntegral_nat]

/-- Asymptotic-equivalence form of the discrete Hardy–Littlewood–Karamata Power-Series Tauberian
Theorem when $C > 0$. -/
theorem IsSlowlyVarying.isEquivalent_sum_range_of_isEquivalent_powerSeries {L : ℝ → ℝ}
    {a : ℕ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hC : 0 < C) (ha0 : ∀ n, 0 ≤ a n)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n ↦ a n * r ^ n))
    (heq : (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) ~[𝓝[<] 1]
      (fun r ↦ C * (1 - r) ^ (-ρ) * L (1 - r)⁻¹)) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) ~[atTop]
      (fun N : ℕ ↦ (C / Real.Gamma (ρ + 1)) * (N : ℝ) ^ ρ * L N) := by
  have h_inv_top : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun r (hr : r < 1) ↦ sub_pos.mpr hr))
    have h0 : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (continuous_id.tendsto 1 |>.mono_left nhdsWithin_le_nhds)
    rwa [sub_self] at h0
  have hg_ne : ∀ᶠ r : ℝ in 𝓝[<] 1, (1 - r) ^ (-ρ) * L (1 - r)⁻¹ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, h_inv_top.eventually hL.eventually_ne_zero]
      with r (hr : r < 1) hLr
    exact mul_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr hr) (-ρ)).ne' hLr
  have hlimC := tendsto_div_of_isEquivalent_const_mul hC.ne' hg_ne
    (heq.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring))
  exact (isEquivalent_of_tendsto_div_const
    (div_pos hC (Real.Gamma_pos_of_pos (by linarith))).ne'
    (hL.tendsto_sum_range_div_of_tendsto_powerSeries hmeas hρ ha0 hsum hlimC)).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring)

end Asymptotics
