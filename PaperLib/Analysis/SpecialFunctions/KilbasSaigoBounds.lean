module

public import PaperLib.Analysis.SpecialFunctions.KilbasSaigo

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Kilbas–Saigo Three-Parameter Mittag-Leffler Parameter Shifts and Fractional ODE Uniqueness

Develops parameter-shift recurrences and scalar Riemann–Liouville fractional differential equation
uniqueness for the real Kilbas–Saigo three-parameter Mittag-Leffler function
$$E_{\alpha, m, l}(z) = \sum_{k=0}^\infty c_k(\alpha, m, l) z^k, \qquad
c_k(\alpha, m, l) =
  \prod_{j=0}^{k-1} \frac{\Gamma(\alpha(jm + l) + 1)}{\Gamma(\alpha(jm + l + 1) + 1)}.$$

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Real.kilbasSaigoCoeff_sub_self_succ`, `Real.kilbasSaigo_sub_self_eq`,
  `Real.kilbasSaigo_sub_self_neg`: parameter-shift identities relating $E_{\alpha, m, l - m}$ and
  $E_{\alpha, m, l}$.
- `Real.eq_zero_of_riemannLiouvilleDeriv_add_rpow_mul_eq_zero`: uniqueness of solutions to the
  homogeneous scalar Riemann–Liouville fractional differential equation
  $(D_{0^+}^\alpha y)(t) + \lambda t^\beta y(t) = 0$ on $(0, T]$ with vanishing boundary trace
  $(I_{0^+}^{1 - \alpha} y)(0) = 0$.

## References

* Ravshan Ashurov, Yusuf Fayziev, Muattar Khudoykulova, *Forward and Inverse Problems for
  Subdiffusion Equation with Time-Dependent Coefficients*, arXiv:2304.00998 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

open PaperLib.Real

/-! ### Parameter-Shift Identities -/

/-- Parameter-shift coefficient recurrence: for all $\alpha, m, l \in \mathbb{R}$ and
$k \in \mathbb{N}$, $c_{k+1}(\alpha, m, l - m) =
\frac{\Gamma(1 + \alpha(l - m))}{\Gamma(1 + \alpha(l - m + 1))} c_k(\alpha, m, l)$. -/
theorem kilbasSaigoCoeff_sub_self_succ {α m l : ℝ} (k : ℕ) :
    kilbasSaigoCoeff α m (l - m) (k + 1) =
      (Real.Gamma (1 + α * (l - m)) / Real.Gamma (1 + α * (l - m + 1))) *
        kilbasSaigoCoeff α m l k := by
  rw [kilbasSaigoCoeff_def, Finset.prod_range_succ', kilbasSaigoCoeff_def, mul_comm]
  congr 1
  · simp only [Nat.cast_zero, zero_mul, zero_add]
    ring_nf
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2 <;> · push_cast; ring

/-- Parameter-shift function identity: for $\alpha > 0$, $m > 0$, and $l, x \in \mathbb{R}$,
$E_{\alpha, m, l - m}(x) =
1 + \frac{\Gamma(1 + \alpha(l - m))}{\Gamma(1 + \alpha(l - m + 1))} x\,E_{\alpha, m, l}(x)$. -/
theorem kilbasSaigo_sub_self_eq {α m l : ℝ} (hα : 0 < α) (hm : 0 < m) (x : ℝ) :
    kilbasSaigo α m (l - m) x =
      1 + (Real.Gamma (1 + α * (l - m)) / Real.Gamma (1 + α * (l - m + 1))) * x *
        kilbasSaigo α m l x := by
  have hsum : Summable fun k : ℕ ↦ kilbasSaigoCoeff α m (l - m) k * x ^ k :=
    Summable.of_norm (summable_norm_kilbasSaigo_term hα hm (l - m) x)
  rw [kilbasSaigo_eq_tsum, hsum.tsum_eq_zero_add, kilbasSaigo_eq_tsum, ← tsum_mul_left]
  simp only [kilbasSaigoCoeff_zero, pow_zero, mul_one]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [kilbasSaigoCoeff_sub_self_succ k, pow_succ]
  ring

/-- Parameter-shift identity at negative argument $-t$: for $\alpha > 0$, $m > 0$, and
$l, t \in \mathbb{R}$,
$E_{\alpha, m, l - m}(-t) =
1 - \frac{\Gamma(1 + \alpha(l - m))}{\Gamma(1 + \alpha(l - m + 1))} t\,E_{\alpha, m, l}(-t)$. -/
theorem kilbasSaigo_sub_self_neg {α m l : ℝ} (hα : 0 < α) (hm : 0 < m) (t : ℝ) :
    kilbasSaigo α m (l - m) (-t) =
      1 - (Real.Gamma (1 + α * (l - m)) / Real.Gamma (1 + α * (l - m + 1))) * t *
        kilbasSaigo α m l (-t) := by
  rw [kilbasSaigo_sub_self_eq hα hm (-t)]
  ring

/-! ### Scalar Riemann–Liouville Fractional ODE Uniqueness -/

private lemma integrableOn_Ioo_of_rlIntegrable {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Set.Ioc 0 T))
    (hy_int : ∀ s ∈ Set.Ioc 0 T, MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 y s)
    (ht : t ∈ Set.Ioc 0 T) :
    MeasureTheory.IntegrableOn y (Set.Ioo 0 t) := by
  have ht0 : 0 < t := ht.1
  have hint_rl := MeasureTheory.riemannLiouvilleIntegrable_iff.mp (hy_int t ht)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hmeas_prod : MeasureTheory.AEStronglyMeasurable
      (fun r : ℝ ↦ (t - r) ^ (-α) * y r) (MeasureTheory.volume.restrict (Set.Ioo 0 t)) := by
    have h1 := hint_rl.aestronglyMeasurable.const_mul (Real.Gamma (1 - α))
    refine h1.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r _
    rw [show (1 - α) - 1 = -α by ring, smul_eq_mul]
    field_simp [hG.ne']
  have hmeas_y : MeasureTheory.AEStronglyMeasurable y
      (MeasureTheory.volume.restrict (Set.Ioo 0 t)) := by
    have hpow_meas : MeasureTheory.AEStronglyMeasurable (fun r : ℝ ↦ (t - r) ^ α)
        (MeasureTheory.volume.restrict (Set.Ioo 0 t)) :=
      ((ContinuousOn.rpow_const (s := Set.Ioo 0 t) (continuousOn_const.sub continuousOn_id)
        fun r hr ↦ Or.inl (sub_ne_zero.mpr hr.2.ne')).aestronglyMeasurable measurableSet_Ioo)
    refine (hpow_meas.mul hmeas_prod).congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
    have htr : 0 < t - r := sub_pos.mpr hr.2
    change (t - r) ^ α * ((t - r) ^ (-α) * y r) = y r
    rw [← mul_assoc, ← Real.rpow_add htr, add_neg_cancel, Real.rpow_zero, one_mul]
  have h0 : MeasureTheory.IntegrableOn y (Set.Ioo 0 (t / 2)) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun r : ℝ ↦ (t ^ α * Real.Gamma (1 - α)) *
          ‖((t - r) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • y r‖)
        (Set.Ioo 0 (t / 2)) :=
      (hint_rl.mono_set (Set.Ioo_subset_Ioo_right (by linarith))).norm.const_mul _
    refine hdom.mono' (hmeas_y.mono_set (Set.Ioo_subset_Ioo_right (by linarith))) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
    have htr0 : 0 < t - r := by linarith [hr.2]
    have htr_le : t - r ≤ t := by linarith [hr.1]
    have hrpow : t ^ (-α) ≤ (t - r) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos htr0 htr_le (by linarith)
    rw [Real.norm_eq_abs, smul_eq_mul, show (1 - α) - 1 = -α by ring, norm_mul, norm_div,
      Real.norm_of_nonneg (Real.rpow_nonneg htr0.le _), Real.norm_of_nonneg hG.le]
    calc |y r| = (t ^ α * t ^ (-α)) * |y r| := by
          rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (t ^ α * (t - r) ^ (-α)) * |y r| := by gcongr
      _ = (t ^ α * Real.Gamma (1 - α)) * ((t - r) ^ (-α) / Real.Gamma (1 - α) * ‖y r‖) := by
          rw [Real.norm_eq_abs]
          field_simp [hG.ne']
  have h2 : MeasureTheory.IntegrableOn y (Set.Ico (t / 2) t) := by
    have hsub : Set.Icc (t / 2) t ⊆ Set.Ioc 0 T := fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans ht.2⟩
    exact ((hy_cont.mono hsub).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hunion : Set.Ioo 0 t = Set.Ioo 0 (t / 2) ∪ Set.Ico (t / 2) t := by
    ext r
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · intro ⟨h1, h2'⟩
      rcases lt_or_ge r (t / 2) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2'⟩
    · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hunion]
  exact h0.union h2

private lemma riemannLiouvilleIntegral_two_eq_setIntegral {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Set.Ioc 0 T))
    (hy_int : ∀ s ∈ Set.Ioc 0 T, MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 y s)
    (ht : t ∈ Set.Ioc 0 T) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) t = ∫ r in Set.Ioo 0 t, y r := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hy_Ioo : MeasureTheory.IntegrableOn y (Set.Ioo 0 t) :=
    integrableOn_Ioo_of_rlIntegrable hα0 hα1 hy_cont hy_int ht
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
    (((t - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (-α) / Real.Gamma (1 - α))) * y p.2
  have hbeta_id : ∀ r ∈ Set.Ioo 0 t,
      (∫ s in Set.Ioo r t, ((t - s) ^ (α - 1) / Real.Gamma α) *
        ((s - r) ^ (-α) / Real.Gamma (1 - α))) = 1 := by
    intro r hr
    have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow
      (α := α) (β := -α) (a := r) (x := t) hα0 (by linarith) hr.2
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
    have hsim : (∫ s in Set.Ioo r t, ((t - s) ^ (α - 1) / Real.Gamma α) *
        ((s - r) ^ (-α) / Real.Gamma (1 - α))) =
        (Real.Gamma (1 - α))⁻¹ *
          ∫ s in Set.Ioo r t, ((t - s) ^ (α - 1) / Real.Gamma α) • (s - r) ^ (-α) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul]; ring
    rw [hsim, hrl, show -α + 1 = 1 - α by ring, show α + -α + 1 = 1 by ring,
      show α + -α = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
      inv_mul_cancel₀ hG1α.ne']
  have hK_meas : MeasureTheory.AEStronglyMeasurable K (μ.prod μ) := by
    refine MeasureTheory.AEStronglyMeasurable.indicator ?_ hS
    have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) / Real.Gamma α :=
      ((measurable_const.sub measurable_fst).pow_const _).div_const _
    have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (-α) / Real.Gamma (1 - α) :=
      ((measurable_fst.sub measurable_snd).pow_const _).div_const _
    exact (hm1.mul hm2).aestronglyMeasurable.mul
      (hy_Ioo.aestronglyMeasurable.comp_snd (ν := μ))
  have hK_slice_r : ∀ r ∈ Set.Ioo 0 t, ∀ s ∈ Set.Ioo 0 t, K (s, r) = (Set.Ioo r t).indicator
      (fun s ↦ (((t - s) ^ (α - 1) / Real.Gamma α) *
        ((s - r) ^ (-α) / Real.Gamma (1 - α))) * y r) s := by
    intro r _ s hs
    by_cases hrs : r < s
    · simp [K, S, hrs, Set.indicator_of_mem (show s ∈ Set.Ioo r t from ⟨hrs, hs.2⟩)]
    · simp [K, S, hrs]
  have hK_slice_s : ∀ s ∈ Set.Ioo 0 t, ∀ r ∈ Set.Ioo 0 t, K (s, r) = (Set.Ioo 0 s).indicator
      (fun r ↦ ((t - s) ^ (α - 1) / Real.Gamma α) *
        (((s - r) ^ (-α) / Real.Gamma (1 - α)) * y r)) r := by
    intro s _ r hr
    by_cases hrs : r < s
    · simp [K, S, hrs, Set.indicator_of_mem (show r ∈ Set.Ioo 0 s from ⟨hr.1, hrs⟩), mul_assoc]
    · simp [K, S, hrs]
  have hK_int : MeasureTheory.Integrable K (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      have hsub : Set.Ioo r t ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_left hr.1.le
      have hint : MeasureTheory.Integrable
          ((Set.Ioo r t).indicator fun s ↦ (((t - s) ^ (α - 1) / Real.Gamma α) *
            ((s - r) ^ (-α) / Real.Gamma (1 - α))) * y r) μ := by
        rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo, MeasureTheory.IntegrableOn,
          MeasureTheory.Measure.restrict_restrict_of_subset hsub]
        have hrt : r < t := hr.2
        have hmid : r < (r + t) / 2 ∧ (r + t) / 2 < t := ⟨by linarith, by linarith⟩
        have hmeas_f : MeasureTheory.AEStronglyMeasurable
            (fun s : ℝ ↦ (((t - s) ^ (α - 1) / Real.Gamma α) *
              ((s - r) ^ (-α) / Real.Gamma (1 - α))) * y r)
            (MeasureTheory.volume.restrict (Set.Ioo r t)) := by
          refine ((((ContinuousOn.rpow_const (s := Set.Ioo r t)
                (continuousOn_const.sub continuousOn_id)
                fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).mul
              ((ContinuousOn.rpow_const (s := Set.Ioo r t)
                (continuousOn_id.sub continuousOn_const)
                fun s hs ↦ Or.inl (sub_pos.mpr hs.1).ne').div_const _)).mul
              continuousOn_const).aestronglyMeasurable measurableSet_Ioo
        have hleft : MeasureTheory.IntegrableOn
            (fun s : ℝ ↦ (((t - s) ^ (α - 1) / Real.Gamma α) *
              ((s - r) ^ (-α) / Real.Gamma (1 - α))) * y r) (Set.Ioo r ((r + t) / 2)) := by
          have hbase : MeasureTheory.IntegrableOn (fun s : ℝ ↦ (s - r) ^ (-α))
              (Set.Ioo r ((r + t) / 2)) := by
            have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α))
                MeasureTheory.volume 0 ((r + t) / 2 - r) :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have hi2 := hi.comp_sub_right r
            simp only [zero_add, sub_add_cancel] at hi2
            exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hi2
          let C_l : ℝ := (((t - r) / 2) ^ (α - 1) / Real.Gamma α) *
            (|y r| / Real.Gamma (1 - α))
          refine (hbase.const_mul C_l).mono'
            (hmeas_f.mono_set (Set.Ioo_subset_Ioo_right hmid.2.le)) ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : (t - r) / 2 ≤ t - s := by linarith [hs.2]
          have hts0 : 0 < (t - r) / 2 := half_pos (sub_pos.mpr hrt)
          have hsr0 : 0 < s - r := sub_pos.mpr hs.1
          have hpow1 : (t - s) ^ (α - 1) ≤ ((t - r) / 2) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hts0 hts (by linarith)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
            abs_of_pos (Real.rpow_pos_of_pos hsr0 _),
            abs_of_pos hGα, abs_of_pos hG1α]
          calc ((t - s) ^ (α - 1) / Real.Gamma α) * ((s - r) ^ (-α) / Real.Gamma (1 - α)) * |y r|
              ≤ (((t - r) / 2) ^ (α - 1) / Real.Gamma α) *
                  ((s - r) ^ (-α) / Real.Gamma (1 - α)) * |y r| := by gcongr
            _ = C_l * (s - r) ^ (-α) := by dsimp only [C_l]; ring
        have hright : MeasureTheory.IntegrableOn
            (fun s : ℝ ↦ (((t - s) ^ (α - 1) / Real.Gamma α) *
              ((s - r) ^ (-α) / Real.Gamma (1 - α))) * y r) (Set.Ico ((r + t) / 2) t) := by
          have hrl := MeasureTheory.riemannLiouvilleIntegrable_iff.mp
            (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := r) (x := t)
              hα0 (continuousOn_const (c := (1 : ℝ))))
          let C_r : ℝ := (((t - r) / 2) ^ (-α) / Real.Gamma (1 - α)) * |y r|
          refine ((hrl.mono_set (Set.Ico_subset_Ioo_left hmid.1)).const_mul C_r).mono'
            (hmeas_f.mono_set (Set.Ico_subset_Ioo_left hmid.1)) ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ico] with s hs
          have hsr : (t - r) / 2 ≤ s - r := by linarith [hs.1]
          have hsr0 : 0 < (t - r) / 2 := half_pos (sub_pos.mpr hrt)
          have hts0 : 0 < t - s := sub_pos.mpr hs.2
          have hpow2 : (s - r) ^ (-α) ≤ ((t - r) / 2) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hsr0 hsr (by linarith)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hts0 _),
            abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
            abs_of_pos hGα, abs_of_pos hG1α, smul_eq_mul, mul_one]
          calc ((t - s) ^ (α - 1) / Real.Gamma α) * ((s - r) ^ (-α) / Real.Gamma (1 - α)) * |y r|
              ≤ ((t - s) ^ (α - 1) / Real.Gamma α) *
                  (((t - r) / 2) ^ (-α) / Real.Gamma (1 - α)) * |y r| := by gcongr
            _ = C_r * ((t - s) ^ (α - 1) / Real.Gamma α) := by dsimp only [C_r]; ring
        have hunion : Set.Ioo r t = Set.Ioo r ((r + t) / 2) ∪ Set.Ico ((r + t) / 2) t := by
          ext s; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]; constructor
          · intro ⟨h1, h2⟩; rcases lt_or_ge s ((r + t) / 2) with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        rw [hunion]
        exact hleft.union hright
      exact hint.congr (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
        exact (hK_slice_r r hr s hs).symm)
    · have hK_swap : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K (p.2, p.1))
          (μ.prod μ) := by
        have h1 : MeasureTheory.AEStronglyMeasurable K
            (MeasureTheory.Measure.map Prod.swap (μ.prod μ)) := by
          rw [MeasureTheory.Measure.prod_swap]; exact hK_meas
        exact h1.comp_measurable measurable_swap
      refine hy_Ioo.norm.congr' hK_swap.norm.integral_prod_right' ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      have hsub : Set.Ioo r t ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_left hr.1.le
      have hnn : 0 ≤ ∫ s, ‖K (s, r)‖ ∂μ := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
      change ‖‖y r‖‖ = ‖∫ s, ‖K (s, r)‖ ∂μ‖
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hnn]
      have heq : ∫ s, ‖K (s, r)‖ ∂μ =
          (∫ s in Set.Ioo r t, ((t - s) ^ (α - 1) / Real.Gamma α) *
            ((s - r) ^ (-α) / Real.Gamma (1 - α))) * ‖y r‖ := by
        calc ∫ s, ‖K (s, r)‖ ∂μ
            = ∫ s, (Set.Ioo r t).indicator (fun s ↦ (((t - s) ^ (α - 1) / Real.Gamma α) *
                ((s - r) ^ (-α) / Real.Gamma (1 - α))) * ‖y r‖) s ∂μ := by
              refine MeasureTheory.integral_congr_ae ?_
              filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
              rw [hK_slice_r r hr s hs, norm_indicator_eq_indicator_norm]
              by_cases hmem : s ∈ Set.Ioo r t
              · have hts : 0 < t - s := sub_pos.mpr hmem.2
                have hsr : 0 < s - r := sub_pos.mpr hmem.1
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, norm_mul, norm_mul,
                  norm_div, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _),
                  Real.norm_of_nonneg (Real.rpow_nonneg hsr.le _),
                  Real.norm_of_nonneg hGα.le, Real.norm_of_nonneg hG1α.le]
              · simp [Set.indicator_of_notMem hmem]
          _ = _ := by
            rw [MeasureTheory.integral_indicator measurableSet_Ioo,
              MeasureTheory.Measure.restrict_restrict_of_subset hsub,
              MeasureTheory.integral_mul_const]
      rw [heq, hbeta_id r hr, one_mul]
  rw [MeasureTheory.riemannLiouvilleIntegral_def]
  have hlhs : (∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) •
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y s) = ∫ s, ∫ r, K (s, r) ∂μ ∂μ := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Set.Ioo 0 s ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_right hs.2.le
    have hslice : ∫ r, K (s, r) ∂μ = ∫ r in Set.Ioo 0 s,
        ((t - s) ^ (α - 1) / Real.Gamma α) * (((s - r) ^ (-α) / Real.Gamma (1 - α)) * y r) := by
      calc ∫ r, K (s, r) ∂μ
          = ∫ r, (Set.Ioo 0 s).indicator (fun r ↦ ((t - s) ^ (α - 1) / Real.Gamma α) *
              (((s - r) ^ (-α) / Real.Gamma (1 - α)) * y r)) r ∂μ := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
            exact hK_slice_s s hs r hr
        _ = _ := by
          rw [MeasureTheory.integral_indicator measurableSet_Ioo,
            MeasureTheory.Measure.restrict_restrict_of_subset hsub]
    rw [hslice, MeasureTheory.integral_const_mul, MeasureTheory.riemannLiouvilleIntegral_def,
      smul_eq_mul]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [show (1 - α) - 1 = -α by ring, smul_eq_mul]
  rw [hlhs, MeasureTheory.integral_integral_swap (f := fun s r ↦ K (s, r)) hK_int]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hsub : Set.Ioo r t ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_left hr.1.le
  have hslice : ∫ s, K (s, r) ∂μ = ∫ s in Set.Ioo r t,
      (((t - s) ^ (α - 1) / Real.Gamma α) * ((s - r) ^ (-α) / Real.Gamma (1 - α))) * y r := by
    calc ∫ s, K (s, r) ∂μ
        = ∫ s, (Set.Ioo r t).indicator (fun s ↦ (((t - s) ^ (α - 1) / Real.Gamma α) *
            ((s - r) ^ (-α) / Real.Gamma (1 - α))) * y r) s ∂μ := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
          exact hK_slice_r r hr s hs
      _ = _ := by
        rw [MeasureTheory.integral_indicator measurableSet_Ioo,
          MeasureTheory.Measure.restrict_restrict_of_subset hsub]
  rw [hslice, MeasureTheory.integral_mul_const, hbeta_id r hr, one_mul]

private lemma hasDerivAt_riemannLiouvilleIntegral_two {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Set.Ioc 0 T))
    (hy_int : ∀ s ∈ Set.Ioc 0 T, MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 y s)
    (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (MeasureTheory.riemannLiouvilleIntegral α 0
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y)) (y t) t := by
  have hy_Ioo : MeasureTheory.IntegrableOn y (Set.Ioo 0 t) :=
    integrableOn_Ioo_of_rlIntegrable hα0 hα1 hy_cont hy_int ⟨ht.1, ht.2.le⟩
  have hint_t : IntervalIntegrable y MeasureTheory.volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr hy_Ioo
  have hcont_at : ContinuousAt y t :=
    (hy_cont.mono Set.Ioo_subset_Ioc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hd := intervalIntegral.integral_hasDerivAt_right hint_t
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo (fun x hx ↦
      (hy_cont.mono Set.Ioo_subset_Ioc_self).continuousAt (isOpen_Ioo.mem_nhds hx)) t ht)
    hcont_at
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [riemannLiouvilleIntegral_two_eq_setIntegral hα0 hα1 hy_cont hy_int ⟨hs.1, hs.2.le⟩,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.1.le]

private lemma continuousOn_zWeighted {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T) {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc 0 T)) (hF_zero : F 0 = 0) :
    ContinuousOn (fun t : ℝ ↦ if 0 < t then
      t ^ (-α) * MeasureTheory.riemannLiouvilleIntegral α 0 F t else 0) (Set.Icc 0 T) := by
  let Y : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral α 0 F
  let Z : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (-α) * Y t else 0
  have hY_cont : ContinuousOn Y (Set.Icc 0 T) :=
    MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hT.le hF_cont
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hZ0 : Z 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)
    change ContinuousWithinAt Z (Set.Icc 0 T) 0
    rw [ContinuousWithinAt, hZ0, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hF0 : ContinuousWithinAt F (Set.Icc 0 T) 0 := hF_cont 0 ht
    rw [ContinuousWithinAt, hF_zero, Metric.tendsto_nhdsWithin_nhds] at hF0
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hF0 (ε * Real.Gamma (α + 1) / 2) (by positivity)
    refine ⟨δ₀, hδ₀_pos, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist ⊢
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simpa [Z] using hε
    · have hbound : |Y s| ≤ (ε * Real.Gamma (α + 1) / 2) * s ^ α / Real.Gamma (α + 1) := by
        simpa [Y, Real.norm_eq_abs] using
          MeasureTheory.norm_riemannLiouvilleIntegral_le (E := ℝ) (a := 0) (x := s)
            (M := ε * Real.Gamma (α + 1) / 2) hα0 hs0.le fun r hr ↦ by
              have hr_mem : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.le.trans hs.2⟩
              have hr_dist : dist r 0 < δ₀ := by
                rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
                exact hr.2.trans (lt_of_le_of_lt (le_abs_self s) hdist)
              have hFr := hδ₀ hr_mem hr_dist
              rw [Real.dist_eq, sub_zero] at hFr
              exact hFr.le
      have hZ_eq : |Z s| = s ^ (-α) * |Y s| := by
        simp only [Z, ite_eq_left_iff.mpr fun h ↦ absurd hs0 h,
          abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
      rw [hZ_eq]
      calc s ^ (-α) * |Y s|
          ≤ s ^ (-α) * ((ε * Real.Gamma (α + 1) / 2) * s ^ α / Real.Gamma (α + 1)) := by gcongr
        _ = (s ^ (-α) * s ^ α) * (ε / 2) := by field_simp [hG.ne']
        _ = ε / 2 := by rw [← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, one_mul]
        _ < ε := half_lt_self hε
  · have hcont_pos : ContinuousOn (fun s : ℝ ↦ s ^ (-α) * Y s) (Set.Ioc 0 T) :=
      (ContinuousOn.rpow_const (s := Set.Ioc 0 T) continuousOn_id
        fun s hs ↦ Or.inl hs.1.ne').mul (hY_cont.mono Set.Ioc_subset_Icc_self)
    have hZ_eq : Set.EqOn Z (fun s : ℝ ↦ s ^ (-α) * Y s) (Set.Ioc 0 T) :=
      fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h
    have hcont_at : ContinuousWithinAt Z (Set.Ioc 0 T) t :=
      (hcont_pos t ⟨ht0, ht.2⟩).congr hZ_eq (hZ_eq ⟨ht0, ht.2⟩)
    rw [ContinuousWithinAt] at hcont_at ⊢
    refine hcont_at.mono_left ?_
    rw [nhdsWithin_le_iff]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self ht0))]
      with s hs1 hs2
    exact ⟨by linarith [Set.mem_Ioi.mp hs2], hs1.2⟩

private lemma tendsto_intervalIntegral_nhdsWithin_zero {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ}
    (hg : MeasureTheory.IntegrableOn g (Set.Ioo 0 s)) :
    Tendsto (fun ε : ℝ ↦ ∫ r in ε..s, g r) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ r in Set.Ioo 0 s, g r)) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo 0 s)
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ r, (Set.Ioo ε s).indicator g r ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ r, g r ∂μ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖g r‖) ?_ ?_
      hg.norm ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs)] with ε _
      exact hg.aestronglyMeasurable.indicator measurableSet_Ioo
    · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun r ↦ ?_
      by_cases hr : r ∈ Set.Ioo ε s
      · simp [Set.indicator_of_mem hr]
      · simp [Set.indicator_of_notMem hr]
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr.1)]
        with ε _ hεr
      have hmem : r ∈ Set.Ioo ε s := ⟨Set.mem_Iio.mp hεr, hr.2⟩
      exact (Set.indicator_of_mem hmem g).symm
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs)] with ε hε0 hεs
  have hsub : Set.Ioo ε s ⊆ Set.Ioo 0 s :=
    Set.Ioo_subset_Ioo_left (Set.mem_Ioi.mp hε0).le
  rw [MeasureTheory.integral_indicator measurableSet_Ioo,
    MeasureTheory.Measure.restrict_restrict_of_subset hsub,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (Set.mem_Iio.mp hεs).le]

private lemma integral_rpow_sub_mul_setIntegral_Ioo {α t : ℝ} (hα0 : 0 < α) (_ht : 0 < t)
    {g : ℝ → ℝ} (hg : MeasureTheory.IntegrableOn g (Set.Ioo 0 t)) :
    MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * ∫ r in Set.Ioo 0 s, g r) (Set.Ioo 0 t) ∧
    (∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * ∫ r in Set.Ioo 0 s, g r) =
      ∫ r in Set.Ioo 0 t, ((t - r) ^ α / Real.Gamma (α + 1)) * g r := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦ ((t - p.1) ^ (α - 1) / Real.Gamma α) * g p.2
  have hinner_int : ∀ r ∈ Set.Ioo 0 t,
      (∫ s in Set.Ioo r t, (t - s) ^ (α - 1) / Real.Gamma α) =
        (t - r) ^ α / Real.Gamma (α + 1) := by
    intro r hr
    have hrl := MeasureTheory.riemannLiouvilleIntegral_const (E := ℝ) (a := r) (x := t)
      hα0 hr.2.le (1 : ℝ)
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
    simpa [smul_eq_mul] using hrl
  have hK_meas : MeasureTheory.AEStronglyMeasurable K (μ.prod μ) := by
    refine MeasureTheory.AEStronglyMeasurable.indicator ?_ hS
    have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) / Real.Gamma α :=
      ((measurable_const.sub measurable_fst).pow_const _).div_const _
    exact hm1.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_snd (ν := μ))
  have hK_slice_r : ∀ r ∈ Set.Ioo 0 t, ∀ s ∈ Set.Ioo 0 t, K (s, r) = (Set.Ioo r t).indicator
      (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * g r) s := by
    intro r _ s hs
    by_cases hrs : r < s
    · simp [K, S, hrs, Set.indicator_of_mem (show s ∈ Set.Ioo r t from ⟨hrs, hs.2⟩)]
    · simp [K, S, hrs]
  have hK_slice_s : ∀ s ∈ Set.Ioo 0 t, ∀ r ∈ Set.Ioo 0 t, K (s, r) = (Set.Ioo 0 s).indicator
      (fun r ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * g r) r := by
    intro s _ r hr
    by_cases hrs : r < s
    · simp [K, S, hrs, Set.indicator_of_mem (show r ∈ Set.Ioo 0 s from ⟨hr.1, hrs⟩)]
    · simp [K, S, hrs]
  have hK_int : MeasureTheory.Integrable K (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      have hsub : Set.Ioo r t ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_left hr.1.le
      have hint : MeasureTheory.Integrable
          ((Set.Ioo r t).indicator fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * g r) μ := by
        rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo, MeasureTheory.IntegrableOn,
          MeasureTheory.Measure.restrict_restrict_of_subset hsub]
        have hrl := MeasureTheory.riemannLiouvilleIntegrable_iff.mp
          (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := r) (x := t)
            hα0 (continuousOn_const (c := (1 : ℝ))))
        simpa [smul_eq_mul] using hrl.mul_const (g r)
      exact hint.congr (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
        exact (hK_slice_r r hr s hs).symm)
    · have hK_swap :
          MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K (p.2, p.1)) (μ.prod μ) := by
        have h1 : MeasureTheory.AEStronglyMeasurable K
            (MeasureTheory.Measure.map Prod.swap (μ.prod μ)) := by
          rw [MeasureTheory.Measure.prod_swap]; exact hK_meas
        exact h1.comp_measurable measurable_swap
      refine (hg.norm.const_mul (t ^ α / Real.Gamma (α + 1))).mono'
        hK_swap.norm.integral_prod_right' ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      have hsub : Set.Ioo r t ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_left hr.1.le
      have hnn : 0 ≤ ∫ s, ‖K (s, r)‖ ∂μ := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
      change ‖∫ s, ‖K (s, r)‖ ∂μ‖ ≤ _
      rw [Real.norm_of_nonneg hnn]
      have heq : ∫ s, ‖K (s, r)‖ ∂μ =
          (∫ s in Set.Ioo r t, (t - s) ^ (α - 1) / Real.Gamma α) * ‖g r‖ := by
        calc ∫ s, ‖K (s, r)‖ ∂μ
            = ∫ s, (Set.Ioo r t).indicator
                (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * ‖g r‖) s ∂μ := by
              refine MeasureTheory.integral_congr_ae ?_
              filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
              rw [hK_slice_r r hr s hs, norm_indicator_eq_indicator_norm]
              by_cases hmem : s ∈ Set.Ioo r t
              · have hts : 0 < t - s := sub_pos.mpr hmem.2
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, norm_mul, norm_div,
                  Real.norm_of_nonneg (Real.rpow_nonneg hts.le _), Real.norm_of_nonneg hGα.le]
              · simp [Set.indicator_of_notMem hmem]
          _ = _ := by
            rw [MeasureTheory.integral_indicator measurableSet_Ioo,
              MeasureTheory.Measure.restrict_restrict_of_subset hsub,
              MeasureTheory.integral_mul_const]
      rw [heq, hinner_int r hr]
      have htr_le : (t - r) ^ α ≤ t ^ α :=
        Real.rpow_le_rpow (sub_pos.mpr hr.2).le (by linarith [hr.1]) hα0.le
      gcongr
  have hslice_s_eq : ∀ s ∈ Set.Ioo 0 t,
      (∫ r, K (s, r) ∂μ) = ((t - s) ^ (α - 1) / Real.Gamma α) * ∫ r in Set.Ioo 0 s, g r := by
    intro s hs
    have hsub : Set.Ioo 0 s ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_right hs.2.le
    calc ∫ r, K (s, r) ∂μ
        = ∫ r, (Set.Ioo 0 s).indicator
            (fun r ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * g r) r ∂μ := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
          exact hK_slice_s s hs r hr
      _ = ((t - s) ^ (α - 1) / Real.Gamma α) * ∫ r in Set.Ioo 0 s, g r := by
          rw [MeasureTheory.integral_indicator measurableSet_Ioo,
            MeasureTheory.Measure.restrict_restrict_of_subset hsub,
            MeasureTheory.integral_const_mul]
  refine ⟨?_, ?_⟩
  · refine hK_int.integral_prod_left.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
    exact hslice_s_eq s hs
  · have hlhs : (∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * ∫ r in Set.Ioo 0 s, g r) =
        ∫ s, ∫ r, K (s, r) ∂μ ∂μ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hslice_s_eq s hs).symm
    rw [hlhs, MeasureTheory.integral_integral_swap (f := fun s r ↦ K (s, r)) hK_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hsub : Set.Ioo r t ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_left hr.1.le
    have hslice : ∫ s, K (s, r) ∂μ =
        ∫ s in Set.Ioo r t, ((t - s) ^ (α - 1) / Real.Gamma α) * g r := by
      calc ∫ s, K (s, r) ∂μ
          = ∫ s, (Set.Ioo r t).indicator
              (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * g r) s ∂μ := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s hs
            exact hK_slice_r r hr s hs
        _ = _ := by
          rw [MeasureTheory.integral_indicator measurableSet_Ioo,
            MeasureTheory.Measure.restrict_restrict_of_subset hsub]
    rw [hslice, MeasureTheory.integral_mul_const, hinner_int r hr]

private lemma riemannLiouvilleIntegral_two_eq_kernel {α β lam T t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hT : 0 < T)
    {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Ioc 0 T))
    (hy_int : ∀ s ∈ Set.Ioc 0 T, MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 y s)
    (hy_F_cont : ContinuousOn (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) (Set.Icc 0 T))
    (hy_F_diff : DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) (Set.Ioc 0 T))
    (hy_F_zero : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y 0 = 0)
    (hy_ode : ∀ s ∈ Set.Ioc 0 T,
      MeasureTheory.riemannLiouvilleDeriv α 0 y s + lam * s ^ β * y s = 0)
    (ht : t ∈ Set.Ioo 0 T) :
    MeasureTheory.riemannLiouvilleIntegral α 0
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) t =
      (lam / Real.Gamma (α + 1)) * ∫ r in Set.Ioo 0 t,
        (-α * (t - r) ^ (α - 1) * r ^ (α + β) +
          β * (t - r) ^ α * r ^ (α + β - 1)) *
          (if 0 < r then r ^ (-α) * MeasureTheory.riemannLiouvilleIntegral α 0
            (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) r else 0) := by
  let F : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y
  let Y : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral α 0 F
  let Z : ℝ → ℝ := fun r ↦ if 0 < r then r ^ (-α) * Y r else 0
  have hZ_cont : ContinuousOn Z (Set.Icc 0 T) := continuousOn_zWeighted hα0 hT hy_F_cont hy_F_zero
  have hZ_zero : Z 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hαβ_pos : 0 < α + β := by linarith
  have hF_rep : ∀ s ∈ Set.Ioo 0 T,
      F s = -lam * s ^ (α + β) * Z s + lam * β * ∫ r in Set.Ioo 0 s, r ^ (α + β - 1) * Z r := by
    intro s hs
    have hZ_int_s : MeasureTheory.IntegrableOn
        (fun r : ℝ ↦ r ^ (α + β - 1) * Z r) (Set.Ioo 0 s) := by
      have hp : MeasureTheory.IntegrableOn (fun r : ℝ ↦ r ^ (α + β - 1)) (Set.Ioo 0 s) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hZ_cont.mono (Set.Icc_subset_Icc_right hs.2.le))
      refine (hp.const_mul M).mono' ?_ ?_
      · refine ((ContinuousOn.rpow_const (s := Set.Ioo 0 s) continuousOn_id
          fun r hr ↦ Or.inl hr.1.ne').mul
          (hZ_cont.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2.le))))
          |>.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _),
          mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM r ⟨hr.1.le, hr.2.le⟩)
          (Real.rpow_nonneg hr.1.le _)
    have hlim_F : Tendsto (fun ε : ℝ ↦ F s - F ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (F s)) := by
      have h0 : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hFc : ContinuousWithinAt F (Set.Icc 0 T) 0 := hy_F_cont 0 ⟨le_rfl, hT.le⟩
        have hF0 : F 0 = 0 := hy_F_zero
        rw [ContinuousWithinAt, hF0] at hFc
        refine hFc.mono_left ?_
        rw [nhdsWithin_le_iff]
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT)] with r hr1 hr2
        exact ⟨(Set.mem_Ioi.mp hr1).le, (Set.mem_Iio.mp hr2).le⟩
      simpa using tendsto_const_nhds.sub h0
    have hlim_rhs : Tendsto (fun ε : ℝ ↦
        -lam * s ^ (α + β) * Z s + lam * ε ^ (α + β) * Z ε +
          lam * β * ∫ r in ε..s, r ^ (α + β - 1) * Z r)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (-lam * s ^ (α + β) * Z s + lam * β * ∫ r in Set.Ioo 0 s, r ^ (α + β - 1) * Z r)) := by
      have hpow0 : Tendsto (fun ε : ℝ ↦ ε ^ (α + β)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        (continuousAt_rpow_const 0 (α + β) (Or.inr hαβ_pos.le)).tendsto.mono_left
          nhdsWithin_le_nhds |>.trans (by simp [Real.zero_rpow hαβ_pos.ne'])
      have hZ0 : Tendsto Z (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hZc : ContinuousWithinAt Z (Set.Icc 0 T) 0 := hZ_cont 0 ⟨le_rfl, hT.le⟩
        rw [ContinuousWithinAt, hZ_zero] at hZc
        refine hZc.mono_left ?_
        rw [nhdsWithin_le_iff]
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT)] with r hr1 hr2
        exact ⟨(Set.mem_Ioi.mp hr1).le, (Set.mem_Iio.mp hr2).le⟩
      have hmid : Tendsto (fun ε : ℝ ↦ lam * ε ^ (α + β) * Z ε)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hpow0).mul hZ0
      have hint_lim := (tendsto_intervalIntegral_nhdsWithin_zero hs.1 hZ_int_s).const_mul (lam * β)
      simpa using (tendsto_const_nhds.add hmid).add hint_lim
    refine tendsto_nhds_unique hlim_F (hlim_rhs.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.1)] with ε hε0 hεs
    have hε0' : 0 < ε := Set.mem_Ioi.mp hε0
    have hεs' : ε < s := Set.mem_Iio.mp hεs
    have hsub_Icc : Set.Icc ε s ⊆ Set.Ioo 0 T :=
      fun r hr ↦ ⟨lt_of_lt_of_le hε0' hr.1, lt_of_le_of_lt hr.2 hs.2⟩
    have hF_deriv : ∀ r ∈ Set.uIcc ε s, HasDerivAt F (-lam * r ^ β * y r) r := by
      intro r hr
      rw [Set.uIcc_of_le hεs'.le] at hr
      have hr_oo : r ∈ Set.Ioo 0 T := hsub_Icc hr
      have hdF : DifferentiableAt ℝ F r :=
        (hy_F_diff.mono Set.Ioo_subset_Ioc_self).differentiableAt (isOpen_Ioo.mem_nhds hr_oo)
      have heq_d : deriv F r = -lam * r ^ β * y r := by
        have hode := hy_ode r ⟨hr_oo.1, hr_oo.2.le⟩
        rw [MeasureTheory.riemannLiouvilleDeriv_def] at hode
        linarith
      rw [← heq_d]
      exact hdF.hasDerivAt
    have hF_cont_int : ContinuousOn (fun r : ℝ ↦ -lam * r ^ β * y r) (Set.Icc ε s) :=
      (continuousOn_const.mul (ContinuousOn.rpow_const (s := Set.Icc ε s) continuousOn_id
        fun r hr ↦ Or.inl (lt_of_lt_of_le hε0' hr.1).ne')).mul
        (hy_cont.mono (hsub_Icc.trans Set.Ioo_subset_Ioc_self))
    have hFTC : F s - F ε = ∫ r in ε..s, -lam * r ^ β * y r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        (hF_cont_int.intervalIntegrable_of_Icc hεs'.le)).symm
    have hu_deriv : ∀ r ∈ Set.uIcc ε s,
        HasDerivAt (fun x : ℝ ↦ -lam * x ^ β) (-lam * (β * r ^ (β - 1))) r := by
      intro r hr
      rw [Set.uIcc_of_le hεs'.le] at hr
      have hr0 : 0 < r := (hsub_Icc hr).1
      simpa using ((hasDerivAt_id' r).rpow_const (p := β) (Or.inl hr0.ne')).const_mul (-lam)
    have hv_deriv : ∀ r ∈ Set.uIcc ε s, HasDerivAt Y (y r) r := by
      intro r hr
      rw [Set.uIcc_of_le hεs'.le] at hr
      exact hasDerivAt_riemannLiouvilleIntegral_two hα0 hα1 hy_cont hy_int (hsub_Icc hr)
    have hu'_int : IntervalIntegrable (fun r : ℝ ↦ -lam * (β * r ^ (β - 1)))
        MeasureTheory.volume ε s := by
      refine ContinuousOn.intervalIntegrable_of_Icc hεs'.le ?_
      exact continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.rpow_const (s := Set.Icc ε s) continuousOn_id
          fun r hr ↦ Or.inl (lt_of_lt_of_le hε0' hr.1).ne'))
    have hv'_int : IntervalIntegrable y MeasureTheory.volume ε s :=
      (hy_cont.mono (hsub_Icc.trans Set.Ioo_subset_Ioc_self)).intervalIntegrable_of_Icc hεs'.le
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
    have hmul_congr : (∫ r in ε..s, -lam * r ^ β * y r) =
        ∫ r in ε..s, (-lam * r ^ β) * y r := rfl
    rw [hFTC, hmul_congr, hibp]
    have hYs : Y s = s ^ α * Z s := by
      change Y s = s ^ α * if 0 < s then s ^ (-α) * Y s else 0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h, ← mul_assoc, ← Real.rpow_add hs.1,
        add_neg_cancel, Real.rpow_zero, one_mul]
    have hYε : Y ε = ε ^ α * Z ε := by
      change Y ε = ε ^ α * if 0 < ε then ε ^ (-α) * Y ε else 0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hε0' h, ← mul_assoc, ← Real.rpow_add hε0',
        add_neg_cancel, Real.rpow_zero, one_mul]
    have hs_pow : s ^ β * (s ^ α * Z s) = s ^ (α + β) * Z s := by
      rw [← mul_assoc, ← Real.rpow_add hs.1, add_comm β α]
    have hε_pow : ε ^ β * (ε ^ α * Z ε) = ε ^ (α + β) * Z ε := by
      rw [← mul_assoc, ← Real.rpow_add hε0', add_comm β α]
    have hint_congr : (∫ r in ε..s, -lam * (β * r ^ (β - 1)) * Y r) =
        -(lam * β * ∫ r in ε..s, r ^ (α + β - 1) * Z r) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hεs'.le] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hε0' hr.1
      change -lam * (β * r ^ (β - 1)) * Y r = -(lam * β * (r ^ (α + β - 1) *
        if 0 < r then r ^ (-α) * Y r else 0))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr0 h]
      have hrp : r ^ (α + β - 1) * r ^ (-α) = r ^ (β - 1) := by
        rw [← Real.rpow_add hr0]
        congr 1; ring
      calc -lam * (β * r ^ (β - 1)) * Y r
          = -(lam * β * ((r ^ (α + β - 1) * r ^ (-α)) * Y r)) := by rw [hrp]; ring
        _ = -(lam * β * (r ^ (α + β - 1) * (r ^ (-α) * Y r))) := by ring
    rw [hYs, hYε, hint_congr]
    simp only [mul_assoc, hs_pow, hε_pow]
    ring
  change Y t = (lam / Real.Gamma (α + 1)) * ∫ r in Set.Ioo 0 t,
    (-α * (t - r) ^ (α - 1) * r ^ (α + β) + β * (t - r) ^ α * r ^ (α + β - 1)) * Z r
  obtain ⟨MZ, hMZ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hZ_cont.mono (Set.Icc_subset_Icc_right ht.2.le))
  have hZ_bnd : ∀ r ∈ Set.Ioo 0 t, |Z r| ≤ MZ :=
    fun r hr ↦ hMZ r ⟨hr.1.le, hr.2.le⟩
  have hterm1_int : MeasureTheory.IntegrableOn
      (fun r : ℝ ↦ (-α * (t - r) ^ (α - 1) * r ^ (α + β)) * Z r) (Set.Ioo 0 t) := by
    have hbase : MeasureTheory.IntegrableOn (fun r : ℝ ↦ (t - r) ^ (α - 1)) (Set.Ioo 0 t) := by
      have hrl := MeasureTheory.riemannLiouvilleIntegrable_iff.mp
        (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := 0) (x := t)
          hα0 (continuousOn_const (c := (1 : ℝ))))
      refine MeasureTheory.IntegrableOn.congr_fun (hrl.const_mul (Real.Gamma α)) (fun r _ ↦ ?_)
        measurableSet_Ioo
      rw [smul_eq_mul]; field_simp [hGα.ne']
    refine (hbase.const_mul (α * t ^ (α + β) * MZ)).mono' ?_ ?_
    · refine (((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          (s := Set.Ioo 0 t) fun r hr ↦ Or.inl (sub_pos.mpr hr.2).ne')).mul
        (ContinuousOn.rpow_const (s := Set.Ioo 0 t) continuousOn_id
          fun r hr ↦ Or.inl hr.1.ne')).mul
        (hZ_cont.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2.le))))
        |>.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      have htr : 0 < t - r := sub_pos.mpr hr.2
      have hr_le : r ^ (α + β) ≤ t ^ (α + β) :=
        Real.rpow_le_rpow hr.1.le hr.2.le hαβ_pos.le
      calc ‖(-α * (t - r) ^ (α - 1) * r ^ (α + β)) * Z r‖
          = α * (t - r) ^ (α - 1) * r ^ (α + β) * |Z r| := by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hα0,
              abs_of_pos (Real.rpow_pos_of_pos htr _), abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
        _ ≤ α * (t - r) ^ (α - 1) * t ^ (α + β) * MZ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le
                (mul_nonneg hα0.le (Real.rpow_nonneg htr.le _)))
              (hZ_bnd r hr) (abs_nonneg _)
              (by
                have h2 : 0 ≤ t ^ (α + β) := Real.rpow_nonneg ht.1.le _
                positivity)
        _ = α * t ^ (α + β) * MZ * (t - r) ^ (α - 1) := by ring
  have hterm2_int : MeasureTheory.IntegrableOn
      (fun r : ℝ ↦ (β * (t - r) ^ α * r ^ (α + β - 1)) * Z r) (Set.Ioo 0 t) := by
    have hbase : MeasureTheory.IntegrableOn (fun r : ℝ ↦ r ^ (α + β - 1)) (Set.Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hbase.const_mul (|β| * t ^ α * MZ)).mono' ?_ ?_
    · refine (((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          (s := Set.Ioo 0 t) fun r hr ↦ Or.inl (sub_pos.mpr hr.2).ne')).mul
        (ContinuousOn.rpow_const (s := Set.Ioo 0 t) continuousOn_id
          fun r hr ↦ Or.inl hr.1.ne')).mul
        (hZ_cont.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2.le))))
        |>.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      have htr : 0 < t - r := sub_pos.mpr hr.2
      have htr_le : (t - r) ^ α ≤ t ^ α :=
        Real.rpow_le_rpow htr.le (by linarith [hr.1]) hα0.le
      calc ‖(β * (t - r) ^ α * r ^ (α + β - 1)) * Z r‖
          = |β| * (t - r) ^ α * r ^ (α + β - 1) * |Z r| := by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos htr _), abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
        _ ≤ |β| * t ^ α * r ^ (α + β - 1) * MZ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr_le (abs_nonneg _))
              (Real.rpow_nonneg hr.1.le _)) (hZ_bnd r hr) (abs_nonneg _)
              (by
                have h1 : 0 ≤ t ^ α := Real.rpow_nonneg ht.1.le _
                have h2 : 0 ≤ r ^ (α + β - 1) := Real.rpow_nonneg hr.1.le _
                positivity)
        _ = |β| * t ^ α * MZ * r ^ (α + β - 1) := by ring
  have hg2_int : MeasureTheory.IntegrableOn
      (fun r : ℝ ↦ r ^ (α + β - 1) * Z r) (Set.Ioo 0 t) := by
    have hbase : MeasureTheory.IntegrableOn (fun r : ℝ ↦ r ^ (α + β - 1)) (Set.Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hbase.const_mul MZ).mono' ?_ ?_
    · refine ((ContinuousOn.rpow_const (s := Set.Ioo 0 t) continuousOn_id
          fun r hr ↦ Or.inl hr.1.ne').mul
        (hZ_cont.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2.le))))
        |>.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _), mul_comm MZ]
      exact mul_le_mul_of_nonneg_left (hZ_bnd r hr) (Real.rpow_nonneg hr.1.le _)
  obtain ⟨hfub_int, hfub_eq⟩ := integral_rpow_sub_mul_setIntegral_Ioo hα0 ht.1 hg2_int
  have hpart2 : (∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) *
      (lam * β * ∫ r in Set.Ioo 0 s, r ^ (α + β - 1) * Z r)) =
      (lam / Real.Gamma (α + 1)) * ∫ r in Set.Ioo 0 t,
        (β * (t - r) ^ α * r ^ (α + β - 1)) * Z r := by
    calc (∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) *
          (lam * β * ∫ r in Set.Ioo 0 s, r ^ (α + β - 1) * Z r))
        = (lam * β) * ∫ s in Set.Ioo 0 t,
            ((t - s) ^ (α - 1) / Real.Gamma α) * ∫ r in Set.Ioo 0 s, r ^ (α + β - 1) * Z r := by
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      _ = (lam * β) * ∫ r in Set.Ioo 0 t,
            ((t - r) ^ α / Real.Gamma (α + 1)) * (r ^ (α + β - 1) * Z r) := by rw [hfub_eq]
      _ = (lam / Real.Gamma (α + 1)) * ∫ r in Set.Ioo 0 t,
            (β * (t - r) ^ α * r ^ (α + β - 1)) * Z r := by
          rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring
  have hpart1 : (∫ s in Set.Ioo 0 t,
      ((t - s) ^ (α - 1) / Real.Gamma α) * (-lam * s ^ (α + β) * Z s)) =
      (lam / Real.Gamma (α + 1)) * ∫ r in Set.Ioo 0 t,
        (-α * (t - r) ^ (α - 1) * r ^ (α + β)) * Z r := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [Real.Gamma_add_one hα0.ne']
    field_simp [hα0.ne', hGα.ne']
  have hpart1_int : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * (-lam * s ^ (α + β) * Z s))
      (Set.Ioo 0 t) := by
    refine MeasureTheory.IntegrableOn.congr_fun
      (hterm1_int.const_mul (lam / Real.Gamma (α + 1))) (fun s _ ↦ ?_) measurableSet_Ioo
    rw [Real.Gamma_add_one hα0.ne']
    field_simp [hα0.ne', hGα.ne']
  have hpart2_int : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) *
        (lam * β * ∫ r in Set.Ioo 0 s, r ^ (α + β - 1) * Z r)) (Set.Ioo 0 t) :=
    MeasureTheory.IntegrableOn.congr_fun
      (hfub_int.const_mul (lam * β)) (fun s _ ↦ by ring) measurableSet_Ioo
  calc Y t = ∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • F s := rfl
    _ = ∫ s in Set.Ioo 0 t,
          (((t - s) ^ (α - 1) / Real.Gamma α) * (-lam * s ^ (α + β) * Z s) +
            ((t - s) ^ (α - 1) / Real.Gamma α) *
              (lam * β * ∫ r in Set.Ioo 0 s, r ^ (α + β - 1) * Z r)) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          rw [smul_eq_mul, hF_rep s ⟨hs.1, hs.2.trans ht.2⟩, mul_add]
    _ = (∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * (-lam * s ^ (α + β) * Z s)) +
          (∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) *
            (lam * β * ∫ r in Set.Ioo 0 s, r ^ (α + β - 1) * Z r)) :=
          MeasureTheory.integral_add hpart1_int hpart2_int
    _ = (lam / Real.Gamma (α + 1)) * ∫ r in Set.Ioo 0 t,
          (-α * (t - r) ^ (α - 1) * r ^ (α + β) + β * (t - r) ^ α * r ^ (α + β - 1)) * Z r := by
          rw [hpart1, hpart2, ← mul_add, ← MeasureTheory.integral_add hterm1_int hterm2_int]
          congr 1
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring

private lemma zWeighted_eq_zero_on_Icc {α β lam T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hT : 0 < T)
    {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Ioc 0 T))
    (hy_int : ∀ s ∈ Set.Ioc 0 T, MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 y s)
    (hy_F_cont : ContinuousOn (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) (Set.Icc 0 T))
    (hy_F_diff : DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) (Set.Ioc 0 T))
    (hy_F_zero : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y 0 = 0)
    (hy_ode : ∀ s ∈ Set.Ioc 0 T,
      MeasureTheory.riemannLiouvilleDeriv α 0 y s + lam * s ^ β * y s = 0) :
    ∀ t ∈ Set.Icc 0 T,
      (if 0 < t then t ^ (-α) * MeasureTheory.riemannLiouvilleIntegral α 0
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) t else 0) = 0 := by
  let F : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y
  let Y : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral α 0 F
  let Z : ℝ → ℝ := fun r ↦ if 0 < r then r ^ (-α) * Y r else 0
  have hZ_cont : ContinuousOn Z (Set.Icc 0 T) := continuousOn_zWeighted hα0 hT hy_F_cont hy_F_zero
  have hZ_zero : Z 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hαβ_pos : 0 < α + β := by linarith
  have hker_cont : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun r : ℝ ↦
      (-α * (t - r) ^ (α - 1) * r ^ (α + β) + β * (t - r) ^ α * r ^ (α + β - 1)) * Z r)
      (Set.Ioo 0 t) := by
    intro t ht
    exact (((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          (s := Set.Ioo 0 t) fun r hr ↦ Or.inl (sub_pos.mpr hr.2).ne')).mul
        (ContinuousOn.rpow_const (s := Set.Ioo 0 t) continuousOn_id
          fun r hr ↦ Or.inl hr.1.ne')).add
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          (s := Set.Ioo 0 t) fun r hr ↦ Or.inl (sub_pos.mpr hr.2).ne')).mul
        (ContinuousOn.rpow_const (s := Set.Ioo 0 t) continuousOn_id
          fun r hr ↦ Or.inl hr.1.ne'))).mul
      (hZ_cont.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2.le)))
  have hdom1_int : ∀ a t : ℝ, a ≤ t → ∀ A : ℝ,
      MeasureTheory.IntegrableOn (fun r : ℝ ↦ A * (t - r) ^ (α - 1)) (Set.Ioo a t) := by
    intro a t _ A
    have hrl := MeasureTheory.riemannLiouvilleIntegrable_iff.mp
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := a) (x := t)
        hα0 (continuousOn_const (c := (1 : ℝ))))
    refine MeasureTheory.IntegrableOn.congr_fun
      (hrl.const_mul (Real.Gamma α * A)) (fun r _ ↦ ?_) measurableSet_Ioo
    rw [smul_eq_mul]; field_simp [hGα.ne']
  have heval1 : ∀ a t : ℝ, a ≤ t →
      (∫ r in Set.Ioo a t, (t - r) ^ (α - 1)) = (t - a) ^ α / α := by
    intro a t hat
    have hrl := MeasureTheory.riemannLiouvilleIntegral_const (E := ℝ) (a := a) (x := t)
      hα0 hat (1 : ℝ)
    rw [MeasureTheory.riemannLiouvilleIntegral_def, Real.Gamma_add_one hα0.ne', smul_eq_mul] at hrl
    have hsim : (∫ r in Set.Ioo a t, ((t - r) ^ (α - 1) / Real.Gamma α) • (1 : ℝ)) =
        (Real.Gamma α)⁻¹ * ∫ r in Set.Ioo a t, (t - r) ^ (α - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [smul_eq_mul]; ring
    rw [hsim] at hrl; field_simp [hα0.ne', hGα.ne'] at hrl ⊢; linarith
  have hker_bnd0 : ∀ t ∈ Set.Ioo 0 T, ∀ M : ℝ, 0 ≤ M → (∀ r ∈ Set.Ioo 0 t, |Z r| ≤ M) →
      |∫ r in Set.Ioo 0 t, (-α * (t - r) ^ (α - 1) * r ^ (α + β) +
        β * (t - r) ^ α * r ^ (α + β - 1)) * Z r| ≤
      (t ^ α * t ^ (α + β) * (1 + |β| / (α + β))) * M := by
    intro t ht M hM hZM
    have hd1 := hdom1_int 0 t ht.1.le (α * t ^ (α + β) * M)
    have hd2 : MeasureTheory.IntegrableOn (fun r : ℝ ↦ (|β| * t ^ α * M) * r ^ (α + β - 1))
        (Set.Ioo 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    have hle : ∀ r ∈ Set.Ioo 0 t,
        |(-α * (t - r) ^ (α - 1) * r ^ (α + β) + β * (t - r) ^ α * r ^ (α + β - 1)) * Z r| ≤
        (α * t ^ (α + β) * M) * (t - r) ^ (α - 1) + (|β| * t ^ α * M) * r ^ (α + β - 1) := by
      intro r hr
      have htr : 0 < t - r := sub_pos.mpr hr.2
      have hr_le : r ^ (α + β) ≤ t ^ (α + β) := Real.rpow_le_rpow hr.1.le hr.2.le hαβ_pos.le
      have htr_le : (t - r) ^ α ≤ t ^ α := Real.rpow_le_rpow htr.le (by linarith [hr.1]) hα0.le
      have h1 : α * (t - r) ^ (α - 1) * r ^ (α + β) ≤ α * (t - r) ^ (α - 1) * t ^ (α + β) :=
        mul_le_mul_of_nonneg_left hr_le (mul_nonneg hα0.le (Real.rpow_nonneg htr.le _))
      have h2 : |β| * (t - r) ^ α * r ^ (α + β - 1) ≤ |β| * t ^ α * r ^ (α + β - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr_le (abs_nonneg _))
          (Real.rpow_nonneg hr.1.le _)
      calc |(-α * (t - r) ^ (α - 1) * r ^ (α + β) +
              β * (t - r) ^ α * r ^ (α + β - 1)) * Z r|
          = |-α * (t - r) ^ (α - 1) * r ^ (α + β) +
              β * (t - r) ^ α * r ^ (α + β - 1)| * |Z r| := abs_mul _ _
        _ ≤ (|-α * (t - r) ^ (α - 1) * r ^ (α + β)| +
              |β * (t - r) ^ α * r ^ (α + β - 1)|) * M :=
            mul_le_mul (abs_add_le _ _) (hZM r hr) (abs_nonneg _) (by positivity)
        _ = (α * (t - r) ^ (α - 1) * r ^ (α + β) +
              |β| * (t - r) ^ α * r ^ (α + β - 1)) * M := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα0,
              abs_of_pos (Real.rpow_pos_of_pos htr _),
              abs_of_pos (Real.rpow_pos_of_pos hr.1 _), abs_mul, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos htr _),
              abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
        _ ≤ (α * (t - r) ^ (α - 1) * t ^ (α + β) + |β| * t ^ α * r ^ (α + β - 1)) * M :=
            mul_le_mul_of_nonneg_right (add_le_add h1 h2) hM
        _ = (α * t ^ (α + β) * M) * (t - r) ^ (α - 1) + (|β| * t ^ α * M) * r ^ (α + β - 1) := by
            ring
    have hm := MeasureTheory.setIntegral_mono_on
      ((hd1.add hd2).mono'
        ((hker_cont t ht).norm.aestronglyMeasurable measurableSet_Ioo)
        (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
            rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]; exact hle r hr))
      (hd1.add hd2) measurableSet_Ioo hle
    simp only [Pi.add_apply] at hm
    have he2 : (∫ r in Set.Ioo 0 t, r ^ (α + β - 1)) = t ^ (α + β) / (α + β) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hαβ_pos.ne', sub_zero]
    rw [MeasureTheory.integral_add hd1 hd2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, heval1 0 t ht.1.le, sub_zero, he2] at hm
    refine MeasureTheory.abs_integral_le_integral_abs.trans (hm.trans_eq ?_)
    field_simp [hα0.ne', hαβ_pos.ne']
  let C₀ : ℝ := (|lam| / Real.Gamma (α + 1)) * (1 + |β| / (α + β)) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let δ₀ : ℝ := min (T / 2) ((1 / (2 * C₀)) ^ (1 / (α + β)))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hT) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ₀_lt_T : δ₀ < T := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT)
  have hC₀_δ₀ : C₀ * δ₀ ^ (α + β) ≤ 1 / 2 := by
    have h1 : δ₀ ≤ (1 / (2 * C₀)) ^ (1 / (α + β)) := min_le_right _ _
    calc C₀ * δ₀ ^ (α + β) ≤ C₀ * ((1 / (2 * C₀)) ^ (1 / (α + β))) ^ (α + β) := by gcongr
      _ = C₀ * (1 / (2 * C₀)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hαβ_pos.ne', Real.rpow_one]
      _ = 1 / 2 := by field_simp [hC₀_pos.ne']
  have hstep0 : ∀ t ∈ Set.Icc 0 δ₀, Z t = 0 := by
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hδ₀_pos.le) (hZ_cont.norm.mono (Set.Icc_subset_Icc_right hδ₀_lt_T.le))
    have ht₀_le : ‖Z t₀‖ ≤ (1 / 2) * ‖Z t₀‖ := by
      rcases eq_or_lt_of_le ht₀_mem.1 with h0 | ht0
      · rw [← h0, hZ_zero, norm_zero]; norm_num
      · have ht_oo : t₀ ∈ Set.Ioo 0 T := ⟨ht0, lt_of_le_of_lt ht₀_mem.2 hδ₀_lt_T⟩
        have hker := riemannLiouvilleIntegral_two_eq_kernel hα0 hα1 hαβ hT
          hy_cont hy_int hy_F_cont hy_F_diff hy_F_zero hy_ode ht_oo
        have hZ_eq : Z t₀ = t₀ ^ (-α) * Y t₀ := ite_eq_left_iff.mpr fun h ↦ absurd ht0 h
        have hMZ : ∀ r ∈ Set.Ioo 0 t₀, |Z r| ≤ ‖Z t₀‖ := fun r hr ↦ by
          simpa [Real.norm_eq_abs] using ht₀_max ⟨hr.1.le, hr.2.le.trans ht₀_mem.2⟩
        have hbnd := hker_bnd0 t₀ ht_oo ‖Z t₀‖ (norm_nonneg _) hMZ
        conv_lhs => rw [Real.norm_eq_abs, hZ_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        dsimp only [Y]
        rw [hker, abs_mul, abs_div, abs_of_pos hGα1]
        calc t₀ ^ (-α) * ((|lam| / Real.Gamma (α + 1)) *
              |∫ r in Set.Ioo 0 t₀, (-α * (t₀ - r) ^ (α - 1) * r ^ (α + β) +
                β * (t₀ - r) ^ α * r ^ (α + β - 1)) * Z r|)
            ≤ t₀ ^ (-α) * ((|lam| / Real.Gamma (α + 1)) *
              ((t₀ ^ α * t₀ ^ (α + β) * (1 + |β| / (α + β))) * ‖Z t₀‖)) := by gcongr
          _ = (t₀ ^ (-α) * t₀ ^ α) * ((|lam| / Real.Gamma (α + 1)) * (1 + |β| / (α + β))) *
                t₀ ^ (α + β) * ‖Z t₀‖ := by ring
          _ ≤ 1 * C₀ * δ₀ ^ (α + β) * ‖Z t₀‖ := by
              rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
              have hCle : (|lam| / Real.Gamma (α + 1)) * (1 + |β| / (α + β)) ≤ C₀ := by
                dsimp only [C₀]; linarith
              have hpow : t₀ ^ (α + β) ≤ δ₀ ^ (α + β) :=
                Real.rpow_le_rpow ht0.le ht₀_mem.2 hαβ_pos.le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hCle zero_le_one) hpow
                  (by positivity) (by positivity))
                (norm_nonneg _)
          _ = (C₀ * δ₀ ^ (α + β)) * ‖Z t₀‖ := by ring
          _ ≤ (1 / 2) * ‖Z t₀‖ := mul_le_mul_of_nonneg_right hC₀_δ₀ (norm_nonneg _)
    have ht₀_zero : ‖Z t₀‖ = 0 := by linarith [norm_nonneg (Z t₀)]
    intro t ht
    have h1 : ‖Z t‖ ≤ ‖Z t₀‖ := ht₀_max ht
    rw [ht₀_zero, norm_le_zero_iff] at h1
    exact h1
  let C_pow : ℝ := max (δ₀ ^ (α + β - 1)) (T ^ (α + β - 1))
  let C₁ : ℝ := (|lam| / Real.Gamma (α + 1)) * δ₀ ^ (-α) *
    (T ^ (α + β) + |β| * T ^ α * C_pow) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  let δ₁ : ℝ := min (min (T / 2) 1) ((1 / (2 * C₁)) ^ (1 / α))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (lt_min (half_pos hT) zero_lt_one) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ₁_pow : δ₁ ^ α ≤ 1 / (2 * C₁) := by
    have h2 : δ₁ ≤ (1 / (2 * C₁)) ^ (1 / α) := min_le_right _ _
    calc δ₁ ^ α ≤ ((1 / (2 * C₁)) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδ₁_pos.le h2 hα0.le
      _ = 1 / (2 * C₁) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hδ₁_le : δ₁ ≤ 1 / (2 * C₁) := by
    have h1 : δ₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    simpa using (Real.rpow_le_rpow_of_exponent_ge hδ₁_pos h1 hα1.le).trans hδ₁_pow
  have hstep_ind : ∀ s : ℝ, s < T → ∀ a : ℝ, δ₀ ≤ a → a ≤ s → (∀ r ∈ Set.Icc 0 a, Z r = 0) →
      ∀ t ∈ Set.Icc 0 (min (a + δ₁) s), Z t = 0 := by
    intro s hsT a ha0 ha_s hZa
    let b : ℝ := min (a + δ₁) s
    have hab : a ≤ b := le_min (by linarith) ha_s
    have hbs : b ≤ s := min_le_right _ _
    obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hab)
      (hZ_cont.norm.mono (Set.Icc_subset_Icc (by linarith) (hbs.trans hsT.le)))
    have ht₁_le : ‖Z t₁‖ ≤ (1 / 2) * ‖Z t₁‖ := by
      rcases eq_or_lt_of_le ht₁_mem.1 with h_eq | hat
      · rw [← h_eq, hZa a ⟨by linarith, le_rfl⟩, norm_zero]; norm_num
      · have ht0 : 0 < t₁ := lt_of_lt_of_le hδ₀_pos (ha0.trans ht₁_mem.1)
        have ht_oo : t₁ ∈ Set.Ioo 0 T := ⟨ht0, lt_of_le_of_lt (ht₁_mem.2.trans hbs) hsT⟩
        have hker := riemannLiouvilleIntegral_two_eq_kernel hα0 hα1 hαβ hT
          hy_cont hy_int hy_F_cont hy_F_diff hy_F_zero hy_ode ht_oo
        have hZ_eq : Z t₁ = t₁ ^ (-α) * Y t₁ := ite_eq_left_iff.mpr fun h ↦ absurd ht0 h
        have hMZ : ∀ r ∈ Set.Ioo a t₁, |Z r| ≤ ‖Z t₁‖ := fun r hr ↦ by
          simpa [Real.norm_eq_abs] using ht₁_max ⟨hr.1.le, hr.2.le.trans ht₁_mem.2⟩
        obtain ⟨MZ_all, hMZ_all⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hZ_cont.mono (Set.Icc_subset_Icc_right ht_oo.2.le))
        have hint_all : MeasureTheory.IntegrableOn
            (fun r : ℝ ↦ (-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
              β * (t₁ - r) ^ α * r ^ (α + β - 1)) * Z r) (Set.Ioo 0 t₁) := by
          have hd1 := hdom1_int 0 t₁ ht0.le (α * t₁ ^ (α + β) * max MZ_all 0)
          have hd2 : MeasureTheory.IntegrableOn
              (fun r : ℝ ↦ (|β| * t₁ ^ α * max MZ_all 0) * r ^ (α + β - 1)) (Set.Ioo 0 t₁) :=
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp
              (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
          refine (hd1.add hd2).mono'
            ((hker_cont t₁ ht_oo).aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
          have htr : 0 < t₁ - r := sub_pos.mpr hr.2
          have hr_le : r ^ (α + β) ≤ t₁ ^ (α + β) :=
            Real.rpow_le_rpow hr.1.le hr.2.le hαβ_pos.le
          have htr_le : (t₁ - r) ^ α ≤ t₁ ^ α :=
            Real.rpow_le_rpow htr.le (by linarith [hr.1]) hα0.le
          have h1 : α * (t₁ - r) ^ (α - 1) * r ^ (α + β) ≤
              α * (t₁ - r) ^ (α - 1) * t₁ ^ (α + β) :=
            mul_le_mul_of_nonneg_left hr_le (mul_nonneg hα0.le (Real.rpow_nonneg htr.le _))
          have h2 : |β| * (t₁ - r) ^ α * r ^ (α + β - 1) ≤
              |β| * t₁ ^ α * r ^ (α + β - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr_le (abs_nonneg _))
              (Real.rpow_nonneg hr.1.le _)
          calc ‖(-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
                  β * (t₁ - r) ^ α * r ^ (α + β - 1)) * Z r‖
              = |-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
                  β * (t₁ - r) ^ α * r ^ (α + β - 1)| * |Z r| := by
                rw [Real.norm_eq_abs, abs_mul]
            _ ≤ (|-α * (t₁ - r) ^ (α - 1) * r ^ (α + β)| +
                  |β * (t₁ - r) ^ α * r ^ (α + β - 1)|) * max MZ_all 0 :=
                mul_le_mul (abs_add_le _ _)
                  ((hMZ_all r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left _ _))
                  (abs_nonneg _) (by positivity)
            _ = (α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
                  |β| * (t₁ - r) ^ α * r ^ (α + β - 1)) * max MZ_all 0 := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα0,
                  abs_of_pos (Real.rpow_pos_of_pos htr _),
                  abs_of_pos (Real.rpow_pos_of_pos hr.1 _), abs_mul, abs_mul,
                  abs_of_pos (Real.rpow_pos_of_pos htr _),
                  abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
            _ ≤ (α * (t₁ - r) ^ (α - 1) * t₁ ^ (α + β) +
                  |β| * t₁ ^ α * r ^ (α + β - 1)) * max MZ_all 0 :=
                mul_le_mul_of_nonneg_right (add_le_add h1 h2) (le_max_right _ _)
            _ = (α * t₁ ^ (α + β) * max MZ_all 0) * (t₁ - r) ^ (α - 1) +
                  (|β| * t₁ ^ α * max MZ_all 0) * r ^ (α + β - 1) := by ring
        have hsplit : (∫ r in Set.Ioo 0 t₁, (-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
              β * (t₁ - r) ^ α * r ^ (α + β - 1)) * Z r) =
            ∫ r in Set.Ioo a t₁, (-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
              β * (t₁ - r) ^ α * r ^ (α + β - 1)) * Z r := by
          have hunion : Set.Ioo 0 t₁ = Set.Ioc 0 a ∪ Set.Ioo a t₁ := by
            ext r; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]; constructor
            · intro ⟨h1, h2⟩; rcases le_or_gt r a with h | h
              · exact Or.inl ⟨h1, h⟩
              · exact Or.inr ⟨h, h2⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
          have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioo a t₁) :=
            Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc 0 a) (h2 : _ ∈ Set.Ioo a t₁) ↦
              not_lt_of_ge h1.2 h2.1
          rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioo
            (hint_all.mono_set (by rw [hunion]; exact Set.subset_union_left))
            (hint_all.mono_set (by rw [hunion]; exact Set.subset_union_right))]
          have hzero_int : (∫ r in Set.Ioc 0 a, (-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
              β * (t₁ - r) ^ α * r ^ (α + β - 1)) * Z r) = 0 :=
            MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
              rw [hZa r ⟨hr.1.le, hr.2⟩, mul_zero]
          rw [hzero_int, zero_add]
        have hd1 := hdom1_int a t₁ hat.le (α * T ^ (α + β) * ‖Z t₁‖)
        have hd2 : MeasureTheory.IntegrableOn
            (fun _ : ℝ ↦ |β| * T ^ α * C_pow * ‖Z t₁‖) (Set.Ioo a t₁) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have hle2 : ∀ r ∈ Set.Ioo a t₁,
            |(-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) + β * (t₁ - r) ^ α * r ^ (α + β - 1)) * Z r| ≤
            (α * T ^ (α + β) * ‖Z t₁‖) * (t₁ - r) ^ (α - 1) + |β| * T ^ α * C_pow * ‖Z t₁‖ := by
          intro r hr
          have htr : 0 < t₁ - r := sub_pos.mpr hr.2
          have hr0 : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le hδ₀_pos ha0) hr.1.le
          have hrT : r ≤ T := hr.2.le.trans ht_oo.2.le
          have hr_le : r ^ (α + β) ≤ T ^ (α + β) := Real.rpow_le_rpow hr0.le hrT hαβ_pos.le
          have htr_le : (t₁ - r) ^ α ≤ T ^ α :=
            Real.rpow_le_rpow htr.le (by linarith [hr.1, ht_oo.2]) hα0.le
          have hr_pow : r ^ (α + β - 1) ≤ C_pow := by
            rcases le_or_gt (α + β - 1) 0 with hexp | hexp
            · exact (Real.rpow_le_rpow_of_nonpos hδ₀_pos (ha0.trans hr.1.le) hexp).trans
                (le_max_left _ _)
            · exact (Real.rpow_le_rpow hr0.le hrT hexp.le).trans (le_max_right _ _)
          have h1 : α * (t₁ - r) ^ (α - 1) * r ^ (α + β) ≤ α * (t₁ - r) ^ (α - 1) * T ^ (α + β) :=
            mul_le_mul_of_nonneg_left hr_le (mul_nonneg hα0.le (Real.rpow_nonneg htr.le _))
          have h2 : |β| * (t₁ - r) ^ α * r ^ (α + β - 1) ≤ |β| * T ^ α * C_pow :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr_le (abs_nonneg _))
              (Real.rpow_nonneg hr0.le _)).trans (mul_le_mul_of_nonneg_left hr_pow (by positivity))
          calc |(-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
                  β * (t₁ - r) ^ α * r ^ (α + β - 1)) * Z r|
              = |-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
                  β * (t₁ - r) ^ α * r ^ (α + β - 1)| * |Z r| := abs_mul _ _
            _ ≤ (|-α * (t₁ - r) ^ (α - 1) * r ^ (α + β)| +
                  |β * (t₁ - r) ^ α * r ^ (α + β - 1)|) * ‖Z t₁‖ :=
                mul_le_mul (abs_add_le _ _) (hMZ r hr) (abs_nonneg _) (by positivity)
            _ = (α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
                  |β| * (t₁ - r) ^ α * r ^ (α + β - 1)) * ‖Z t₁‖ := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα0,
                  abs_of_pos (Real.rpow_pos_of_pos htr _),
                  abs_of_pos (Real.rpow_pos_of_pos hr0 _), abs_mul, abs_mul,
                  abs_of_pos (Real.rpow_pos_of_pos htr _),
                  abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
            _ ≤ (α * (t₁ - r) ^ (α - 1) * T ^ (α + β) + |β| * T ^ α * C_pow) * ‖Z t₁‖ :=
                mul_le_mul_of_nonneg_right (add_le_add h1 h2) (norm_nonneg _)
            _ = (α * T ^ (α + β) * ‖Z t₁‖) * (t₁ - r) ^ (α - 1) +
                  |β| * T ^ α * C_pow * ‖Z t₁‖ := by ring
        have hm2 := MeasureTheory.setIntegral_mono_on
          ((hd1.add hd2).mono'
            (((hker_cont t₁ ht_oo).mono (Set.Ioo_subset_Ioo_left (by linarith)))
              |>.norm.aestronglyMeasurable measurableSet_Ioo)
            (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
                rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]; exact hle2 r hr))
          (hd1.add hd2) measurableSet_Ioo hle2
        simp only [Pi.add_apply] at hm2
        rw [MeasureTheory.integral_add hd1 hd2, MeasureTheory.integral_const_mul,
          heval1 a t₁ hat.le, MeasureTheory.setIntegral_const, smul_eq_mul,
          MeasureTheory.measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hat.le)] at hm2
        have hta_le : t₁ - a ≤ δ₁ := by
          have h1 : t₁ ≤ a + δ₁ := ht₁_mem.2.trans (min_le_left _ _)
          linarith
        have hta_pow : (t₁ - a) ^ α ≤ δ₁ ^ α :=
          Real.rpow_le_rpow (sub_nonneg.mpr hat.le) hta_le hα0.le
        have hint2 : |∫ r in Set.Ioo a t₁, (-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
              β * (t₁ - r) ^ α * r ^ (α + β - 1)) * Z r| ≤
            (T ^ (α + β) * δ₁ ^ α + |β| * T ^ α * C_pow * δ₁) * ‖Z t₁‖ := by
          refine MeasureTheory.abs_integral_le_integral_abs.trans (hm2.trans ?_)
          have h1 : (α * T ^ (α + β) * ‖Z t₁‖) * ((t₁ - a) ^ α / α) ≤
              (T ^ (α + β) * δ₁ ^ α) * ‖Z t₁‖ := by
            rw [show (α * T ^ (α + β) * ‖Z t₁‖) * ((t₁ - a) ^ α / α) =
              (T ^ (α + β) * (t₁ - a) ^ α) * ‖Z t₁‖ by field_simp [hα0.ne']]; gcongr
          have h2 : (t₁ - a) * (|β| * T ^ α * C_pow * ‖Z t₁‖) ≤
              (|β| * T ^ α * C_pow * δ₁) * ‖Z t₁‖ := by
            rw [show (t₁ - a) * (|β| * T ^ α * C_pow * ‖Z t₁‖) =
              (|β| * T ^ α * C_pow * (t₁ - a)) * ‖Z t₁‖ by ring]; gcongr
          linarith
        conv_lhs => rw [Real.norm_eq_abs, hZ_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        dsimp only [Y]
        rw [hker, abs_mul, abs_div, abs_of_pos hGα1, hsplit]
        have htr_neg : t₁ ^ (-α) ≤ δ₀ ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hδ₀_pos (ha0.trans ht₁_mem.1) (by linarith)
        calc t₁ ^ (-α) * ((|lam| / Real.Gamma (α + 1)) *
              |∫ r in Set.Ioo a t₁, (-α * (t₁ - r) ^ (α - 1) * r ^ (α + β) +
                β * (t₁ - r) ^ α * r ^ (α + β - 1)) * Z r|)
            ≤ δ₀ ^ (-α) * ((|lam| / Real.Gamma (α + 1)) *
              ((T ^ (α + β) * δ₁ ^ α + |β| * T ^ α * C_pow * δ₁) * ‖Z t₁‖)) := by gcongr
          _ = ((|lam| / Real.Gamma (α + 1)) * δ₀ ^ (-α) *
                (T ^ (α + β) * δ₁ ^ α + |β| * T ^ α * C_pow * δ₁)) * ‖Z t₁‖ := by ring
          _ ≤ ((|lam| / Real.Gamma (α + 1)) * δ₀ ^ (-α) *
                (T ^ (α + β) * (1 / (2 * C₁)) + |β| * T ^ α * C_pow * (1 / (2 * C₁)))) *
                ‖Z t₁‖ := by gcongr
          _ ≤ (C₁ / (2 * C₁)) * ‖Z t₁‖ := by
              have hCle : (|lam| / Real.Gamma (α + 1)) * δ₀ ^ (-α) *
                  (T ^ (α + β) + |β| * T ^ α * C_pow) ≤ C₁ := by dsimp only [C₁]; linarith
              calc ((|lam| / Real.Gamma (α + 1)) * δ₀ ^ (-α) *
                    (T ^ (α + β) * (1 / (2 * C₁)) + |β| * T ^ α * C_pow * (1 / (2 * C₁)))) * ‖Z t₁‖
                  = (((|lam| / Real.Gamma (α + 1)) * δ₀ ^ (-α) *
                      (T ^ (α + β) + |β| * T ^ α * C_pow)) / (2 * C₁)) * ‖Z t₁‖ := by ring
                _ ≤ (C₁ / (2 * C₁)) * ‖Z t₁‖ := by gcongr
          _ = (1 / 2) * ‖Z t₁‖ := by
              have hdiv : C₁ / (2 * C₁) = 1 / 2 := by field_simp [hC₁_pos.ne']
              rw [hdiv]
    have ht₁_zero : ‖Z t₁‖ = 0 := by linarith [norm_nonneg (Z t₁)]
    intro t ht
    rcases le_or_gt t a with hta | hat
    · exact hZa t ⟨ht.1, hta⟩
    · have h1 : ‖Z t‖ ≤ ‖Z t₁‖ := ht₁_max ⟨hat.le, ht.2⟩
      rw [ht₁_zero, norm_le_zero_iff] at h1
      exact h1
  have hZ_lt_T : ∀ s : ℝ, s < T → ∀ t ∈ Set.Icc 0 s, Z t = 0 := by
    intro s hsT
    have hnat : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 (min (δ₀ + (k : ℝ) * δ₁) s), Z t = 0 := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact fun t ht ↦ hstep0 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      | succ k ih =>
        rcases le_or_gt s (δ₀ + (k : ℝ) * δ₁) with hle | hgt
        · rw [min_eq_right hle] at ih
          rw [min_eq_right (by push_cast; linarith)]
          exact ih
        · rw [min_eq_left hgt.le] at ih
          rw [show min (δ₀ + ((k + 1 : ℕ) : ℝ) * δ₁) s = min ((δ₀ + (k : ℝ) * δ₁) + δ₁) s by
            congr 1; push_cast; ring]
          exact hstep_ind s hsT (δ₀ + (k : ℝ) * δ₁)
            (by linarith [show (0 : ℝ) ≤ (k : ℝ) * δ₁ by positivity]) hgt.le ih
    obtain ⟨K, hK⟩ := exists_nat_gt ((s - δ₀) / δ₁)
    have hK_ge : s ≤ δ₀ + (K : ℝ) * δ₁ := by
      have h1 := (div_lt_iff₀ hδ₁_pos).mp hK; linarith
    simpa [min_eq_right hK_ge] using hnat K
  intro t ht
  rcases lt_or_eq_of_le ht.2 with htT | ht_eq
  · exact hZ_lt_T t htT t ⟨ht.1, le_rfl⟩
  · rw [ht_eq]
    have hlim_T : Tendsto Z (nhdsWithin T (Set.Iio T)) (𝓝 (Z T)) :=
      (hZ_cont T ⟨hT.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hT))]
          with s hs1 hs2
        exact ⟨by linarith [Set.mem_Ioi.mp hs2], (Set.mem_Iio.mp hs1).le⟩))
    refine tendsto_nhds_unique hlim_T (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hT))]
      with s hs1 hs2
    exact (hZ_lt_T s (Set.mem_Iio.mp hs1) s ⟨by linarith [Set.mem_Ioi.mp hs2], le_rfl⟩).symm

/-- **Uniqueness for the homogeneous scalar Riemann–Liouville fractional differential equation**
(Kilbas–Srivastava–Trujillo, Theorem 3.1): if $0 < \alpha < 1$, $\beta > -\alpha$, $T > 0$,
$y$ is continuous on $(0, T]$ with $(I_{0^+}^{1-\alpha} y)(t)$ finite for $t \in (0, T]$,
$I_{0^+}^{1-\alpha} y$ is continuous on $[0, T]$, differentiable on $(0, T]$, vanishes at $0$, and
satisfies $(D_{0^+}^\alpha y)(t) + \lambda t^\beta y(t) = 0$ on $(0, T]$, then $y(t) = 0$ for all
$t \in (0, T]$. -/
theorem eq_zero_of_riemannLiouvilleDeriv_add_rpow_mul_eq_zero
    {α β lam T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαβ : -α < β) (hT : 0 < T)
    {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Ioc 0 T))
    (hy_int : ∀ t ∈ Set.Ioc 0 T, MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 y t)
    (hy_F_cont : ContinuousOn (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) (Set.Icc 0 T))
    (hy_F_diff : DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y) (Set.Ioc 0 T))
    (hy_F_zero : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y 0 = 0)
    (hy_ode : ∀ t ∈ Set.Ioc 0 T,
      MeasureTheory.riemannLiouvilleDeriv α 0 y t + lam * t ^ β * y t = 0) :
    ∀ t ∈ Set.Ioc 0 T, y t = 0 := by
  let Y : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral α 0
    (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 y)
  have hZ :=
    zWeighted_eq_zero_on_Icc hα0 hα1 hαβ hT hy_cont hy_int hy_F_cont hy_F_diff hy_F_zero hy_ode
  have hY_zero : ∀ t ∈ Set.Ioo 0 T, Y t = 0 := by
    intro t ht
    have hZt : (if 0 < t then t ^ (-α) * Y t else 0) = 0 := hZ t ⟨ht.1.le, ht.2.le⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h] at hZt
    exact (mul_eq_zero.mp hZt).resolve_left (Real.rpow_pos_of_pos ht.1 (-α)).ne'
  have hy_oo : ∀ t ∈ Set.Ioo 0 T, y t = 0 := by
    intro t ht
    have hd := hasDerivAt_riemannLiouvilleIntegral_two hα0 hα1 hy_cont hy_int ht
    have hd0 : HasDerivAt Y 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hY_zero s hs)
    exact hd.unique hd0
  intro t ht
  rcases lt_or_eq_of_le ht.2 with htT | ht_eq
  · exact hy_oo t ⟨ht.1, htT⟩
  · rw [ht_eq]
    have hlim_T : Tendsto y (nhdsWithin T (Set.Iio T)) (𝓝 (y T)) :=
      (hy_cont T ⟨hT, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hT))]
          with s hs1 hs2
        exact ⟨by linarith [Set.mem_Ioi.mp hs2], (Set.mem_Iio.mp hs1).le⟩))
    refine tendsto_nhds_unique hlim_T (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hT))]
      with s hs1 hs2
    exact (hy_oo s ⟨by linarith [Set.mem_Ioi.mp hs2], Set.mem_Iio.mp hs1⟩).symm

end Real
