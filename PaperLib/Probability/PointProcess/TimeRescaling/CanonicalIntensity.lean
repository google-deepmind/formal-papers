module

public import PaperLib.Probability.PointProcess.TimeRescaling.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Intensity of the Canonical Inverse-Time-Rescaling Process

Proves `ProbabilityTheory.isStochasticIntensity_invRescale`: on the full-measure non-explosive
positive domain `↥(nonexplosivePosSeq Λ)` equipped with the comap probability measure
`(Measure.infinitePi fun _ ↦ nnrealExpMeasure 1).comap Subtype.val`, the canonical inverse
counting measure `invRescaleMeasure Λ` has stochastic intensity `invRescaleIntensity Λ` with
respect to its natural restriction filtration `poissonRestrictionFiltration`.

## Main declarations

- `ProbabilityTheory.isStochasticIntensity_invRescale`

## References

* Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori, *Self-exciting negative
  binomial distribution process and critical properties of intensity distribution*,
  arXiv:2301.06726 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Exponential Martingale-Increment Cancellation Lemmas -/

private lemma measurable_restrict_set {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) : Measurable (fun μ : Measure α ↦ μ.restrict s) :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private lemma integral_indicator_le_sub_min_expMeasure {d : ℝ} (hd : 0 ≤ d) :
    ∫ x : ℝ, ((if x ≤ d then (1 : ℝ) else 0) - min x d) ∂(expMeasure 1) = 0 := by
  rw [integral_expMeasure_eq_integral_Ioi zero_lt_one]; simp only [one_mul, smul_eq_mul]
  have hIoc : IntegrableOn (fun x : ℝ ↦ (1 - x) * Real.exp (-x)) (Ioc 0 d) :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun x : ℝ ↦ (-d) * Real.exp (-x)) (Ioi d) :=
    (integrableOn_exp_neg_Ioi d).const_mul (-d)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 d ∪ Ioi d := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hx ↦ (le_or_gt x d).imp (fun h ↦ ⟨hx, h⟩) id, fun h ↦ h.elim (·.1) (hd.trans_lt ·)⟩
  have h1 : ∫ x in Ioc 0 d, Real.exp (-x) * ((if x ≤ d then (1 : ℝ) else 0) - min x d) =
      d * Real.exp (-d) := by
    have heq : ∫ x in Ioc 0 d, Real.exp (-x) * ((if x ≤ d then (1 : ℝ) else 0) - min x d) =
        ∫ x in Ioc 0 d, (1 - x) * Real.exp (-x) := setIntegral_congr_fun measurableSet_Ioc
      fun x hx ↦ by rw [ite_eq_left hx.2, min_eq_left hx.2]; ring
    rw [heq, ← intervalIntegral.integral_of_le hd, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by
        have h := (hasDerivAt_id x).mul (by simpa using (hasDerivAt_neg x).exp)
        convert h using 1; simp only [id_eq]; ring)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mpr hIoc)]; simp
  have h2 : ∫ x in Ioi d, Real.exp (-x) * ((if x ≤ d then (1 : ℝ) else 0) - min x d) =
      -(d * Real.exp (-d)) := by
    have heq : ∫ x in Ioi d, Real.exp (-x) * ((if x ≤ d then (1 : ℝ) else 0) - min x d) =
        ∫ x in Ioi d, (-d) * Real.exp (-x) := setIntegral_congr_fun measurableSet_Ioi
      fun x hx ↦ by rw [ite_eq_right (not_le.mpr hx), min_eq_right (le_of_lt hx)]; ring
    rw [heq, integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ by
        convert (hasDerivAt_neg x).exp.const_mul d using 1; ring) hIoi
      (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul d)]; ring
  have htot : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) *
      ((if x ≤ d then (1 : ℝ) else 0) - min x d)) (Ioi 0) := hsplit ▸ IntegrableOn.union
    (hIoc.congr_fun (fun x hx ↦ by rw [ite_eq_left hx.2, min_eq_left hx.2]; ring) measurableSet_Ioc)
    (hIoi.congr_fun (fun x hx ↦ by
      rw [ite_eq_right (not_le.mpr hx), min_eq_right (le_of_lt hx)]; ring) measurableSet_Ioi)
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (htot.mono_set (hsplit ▸ subset_union_left)) (htot.mono_set (hsplit ▸ subset_union_right)),
    h1, h2, add_neg_cancel]

private lemma integral_Ioi_indicator_sub_min_expMeasure {c₀ d : ℝ} (hc₀ : 0 ≤ c₀) (hd : 0 ≤ d) :
    ∫ x in Ioi c₀, ((if x - c₀ ≤ d then (1 : ℝ) else 0) - min (x - c₀) d) ∂(expMeasure 1) = 0 := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have htail : expMeasure 1 (Ioi c₀) ≠ 0 := by
    rw [measure_Ioi_expMeasure zero_lt_one, ite_eq_left hc₀]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  let g : ℝ → ℝ := fun u ↦ (if u ≤ d then (1 : ℝ) else 0) - min u d
  have hg : Measurable g := (measurable_const.ite measurableSet_Iic measurable_const).sub
    (measurable_id.min measurable_const)
  have h1 : ∫ u, g u ∂(expMeasure 1) =
      ∫ u, g u ∂((cond (expMeasure 1) (Ioi c₀)).map (· - c₀)) := by
    rw [map_sub_cond_expMeasure zero_lt_one hc₀ (r := 1)]
  rw [integral_map (measurable_sub_const c₀).aemeasurable hg.aestronglyMeasurable,
    cond, integral_smul_measure, ENNReal.toReal_inv,
    integral_indicator_le_sub_min_expMeasure hd] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left
    (inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨htail, measure_ne_top _ _⟩))

private lemma setIntegral_prefix_exp_eq_zero {n : ℕ} {C : Set (Fin n → ℝ≥0)}
    (hC : MeasurableSet C) {g : (Fin n → ℝ≥0) → ℝ → ℝ} (hg : Measurable (uncurry g))
    (hint : Integrable (fun e : ℕ → ℝ≥0 ↦ (C ×ˢ (univ : Set ℝ)).indicator (uncurry g)
      (fun i : Fin n ↦ e i.val, (e n : ℝ))) (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1))
    (hzero : ∀ w ∈ C, ∫ x : ℝ, g w x ∂(expMeasure 1) = 0) :
    ∫ e : ℕ → ℝ≥0, (C ×ˢ (univ : Set ℝ)).indicator (uncurry g)
      (fun i : Fin n ↦ e i.val, (e n : ℝ))
      ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1) = 0 := by
  let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let π : (ℕ → ℝ≥0) → (Fin n → ℝ≥0) := fun e i ↦ e i.val
  have hπ : Measurable π := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hprod_law : P_exp.map (fun e ↦ (π e, e n)) = (P_exp.map π).prod (nnrealExpMeasure 1) := by
    have hind := indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1)
      (S := {k | k < n}) (T := {n}) (Set.disjoint_singleton_right.mpr (by simp))
    let f1 : (↥({k : ℕ | k < n}) → ℝ≥0) → (Fin n → ℝ≥0) := fun z i ↦ z ⟨i.val, i.isLt⟩
    have hf1 : Measurable f1 := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    let f2 : (↥({n} : Set ℕ) → ℝ≥0) → ℝ≥0 := fun z ↦ z ⟨n, mem_singleton _⟩
    have hf2 : Measurable f2 := measurable_pi_apply _
    have hind' : IndepFun π (fun e : ℕ → ℝ≥0 ↦ e n) P_exp := hind.comp hf1 hf2
    have hcomp := hind'.map_prod_eq_prod_map_map hπ.aemeasurable
      (measurable_pi_apply n).aemeasurable
    rwa [Measure.infinitePi_map_eval] at hcomp
  let F : (Fin n → ℝ≥0) × ℝ≥0 → ℝ := fun p ↦
    (C ×ˢ (univ : Set ℝ)).indicator (uncurry g) (p.1, (p.2 : ℝ))
  have hF_meas : Measurable F := (hg.indicator (hC.prod MeasurableSet.univ)).comp
    (measurable_fst.prodMk (measurable_coe_nnreal_real.comp measurable_snd))
  have hF_int : Integrable F ((P_exp.map π).prod (nnrealExpMeasure 1)) := by
    rwa [← hprod_law, integrable_map_measure hF_meas.aestronglyMeasurable
      (hπ.prodMk (measurable_pi_apply n)).aemeasurable]
  rw [show (fun e : ℕ → ℝ≥0 ↦ (C ×ˢ (univ : Set ℝ)).indicator (uncurry g) (π e, (e n : ℝ))) =
      fun e ↦ F (π e, e n) from rfl,
    ← integral_map (hπ.prodMk (measurable_pi_apply n)).aemeasurable hF_meas.aestronglyMeasurable,
    hprod_law, integral_prod _ hF_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hw : w ∈ C
  · have hFw : (fun x : ℝ≥0 ↦ F (w, x)) = fun x : ℝ≥0 ↦ g w (x : ℝ) := funext fun x ↦ by
      simp [F, Set.indicator_of_mem (mk_mem_prod hw (mem_univ (x : ℝ)))]
    have hgw : Measurable (g w) := hg.comp (measurable_const.prodMk measurable_id)
    rw [hFw, ← integral_map measurable_coe_nnreal_real.aemeasurable hgw.aestronglyMeasurable,
      map_nnrealExpMeasure_toReal]; exact hzero w hw
  · have hFw : (fun x : ℝ≥0 ↦ F (w, x)) = 0 := funext fun x ↦ by
      have hnot : (w, (x : ℝ)) ∉ C ×ˢ (univ : Set ℝ) := fun h ↦ hw h.1
      simp [F, Set.indicator_of_notMem hnot]
    simp [hFw]

private lemma measurable_integratedIntensity_aux {α : Type*} (m₀ : MeasurableSpace α)
    {M : α → Measure ℝ} {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
    {t : ℝ} (ht : 0 < t)
    (hord : ∀ y : α, ((M y).restrict (Ioi 0)).IsIntegerValued ∧
      (∀ x > 0, M y {x} ≤ 1) ∧ (∀ T ≥ 0, M y (Ioc 0 T) < ∞))
    (hmin_meas : ∀ k : ℕ, Measurable[m₀]
      (fun y ↦ min (countingJumpTime (M y) k) (ENNReal.ofReal t))) :
    Measurable[m₀] (fun y ↦ ∫ s in Ioc 0 t,
      Λ ⌊(M y).real (Ioc 0 s)⌋₊ s (fun j ↦ countingJumpTime (M y) j)) := by
  let cnt_part (K : ℕ) (p : α × ℝ) : ℝ := if p.2 ∈ Ioo 0 t then ∑ k ∈ Finset.range K,
      if min (countingJumpTime (M p.1) k) (ENNReal.ofReal t) ≤ ENNReal.ofReal p.2 then 1 else 0
    else 0
  have hcnt_part_meas (K : ℕ) : Measurable (cnt_part K) :=
    (Finset.measurable_sum _ fun k _ ↦ measurable_const.ite (measurableSet_le
      ((hmin_meas k).comp measurable_fst)
      (ENNReal.continuous_ofReal.measurable.comp measurable_snd))
      measurable_const).ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)) measurable_const
  let cnt_lim (p : α × ℝ) : ℝ := if p.2 ∈ Ioo 0 t then (M p.1).real (Ioc 0 p.2) else 0
  have hcnt_tendsto : ∀ p, Tendsto (fun K ↦ cnt_part K p) atTop (𝓝 (cnt_lim p)) := fun ⟨y, s⟩ ↦ by
    by_cases hs : s ∈ Ioo 0 t
    · obtain ⟨hint, _, hfin⟩ := hord y; obtain ⟨n, _, hn_eq⟩ := orderly_count_nat hint hfin hs.1.le
      have hn_char := (orderly_count_eq_iff hint hfin n hs.1.le).mp hn_eq
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun K hK ↦ ?_
      dsimp only [cnt_part, cnt_lim]; rw [ite_eq_left hs, ite_eq_left hs, hn_eq]
      have hiff (k : ℕ) :
          min (countingJumpTime (M y) k) (ENNReal.ofReal t) ≤ ENNReal.ofReal s ↔ k < n := by
        rw [min_le_iff, or_iff_left ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hs.2).not_ge]
        exact ⟨fun hle ↦ by by_contra hk; exact (hn_char.2.trans_le
            (monotone_countingJumpTime (M y) (not_lt.mp hk))).not_ge hle,
          fun hk ↦ hn_char.1 ⟨k, hk⟩⟩
      have hsum : ∑ k ∈ Finset.range K, (if min (countingJumpTime (M y) k) (ENNReal.ofReal t) ≤
            ENNReal.ofReal s then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range K, (if k < n then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k < n <;> simp [hiff k, hk]
      rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
        show (Finset.range K).filter (· < n) = Finset.range n by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
        Finset.card_range, nsmul_eq_mul, mul_one]
    · exact tendsto_const_nhds.congr fun K ↦ by
        dsimp only [cnt_part, cnt_lim]; rw [ite_eq_right hs, ite_eq_right hs]
  have hNmap_meas : Measurable (fun p ↦ ⌊cnt_lim p⌋₊) := Nat.measurable_floor.comp
    (measurable_of_tendsto_metrizable' atTop hcnt_part_meas (tendsto_pi_nhds.mpr hcnt_tendsto))
  let g_part (K : ℕ) (p : α × ℝ) : ℝ := if p.2 ∈ Ioo 0 t then ∑ n ∈ Finset.range K,
      if ⌊cnt_lim p⌋₊ = n then
        Λ n p.2 (fun j ↦ min (countingJumpTime (M p.1) j) (ENNReal.ofReal t))
      else 0 else 0
  have hg_part_meas (K : ℕ) : Measurable (g_part K) :=
    (Finset.measurable_sum _ fun n _ ↦ ((hΛ_meas n).comp (measurable_snd.prodMk
      ((measurable_pi_iff.mpr fun j ↦ hmin_meas j.val).comp measurable_fst))).ite
      (measurableSet_eq_fun hNmap_meas measurable_const) measurable_const).ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)) measurable_const
  let g_lim (p : α × ℝ) : ℝ := if p.2 ∈ Ioo 0 t then
    Λ ⌊(M p.1).real (Ioc 0 p.2)⌋₊ p.2 (fun j ↦ countingJumpTime (M p.1) j) else 0
  have hg_lim : ∀ p, Tendsto (fun K ↦ g_part K p) atTop (𝓝 (g_lim p)) := fun ⟨y, s⟩ ↦ by
    by_cases hs : s ∈ Ioo 0 t
    · have hN_eq : ⌊cnt_lim (y, s)⌋₊ = ⌊(M y).real (Ioc 0 s)⌋₊ := by
        dsimp only [cnt_lim]; rw [ite_eq_left hs]
      have htrunc_eq (j : Fin ⌊(M y).real (Ioc 0 s)⌋₊) :
          min (countingJumpTime (M y) j.val) (ENNReal.ofReal t) = countingJumpTime (M y) j.val := by
        obtain ⟨hint, _, hfin⟩ := hord y
        obtain ⟨n, _, hn_eq⟩ := orderly_count_nat hint hfin hs.1.le
        have hle_n : ⌊(M y).real (Ioc 0 s)⌋₊ ≤ n := by rw [hn_eq]; simp
        exact min_eq_left (((orderly_count_eq_iff hint hfin n hs.1.le).mp hn_eq).1
          ⟨j.val, lt_of_lt_of_le j.isLt hle_n⟩ |>.trans (ENNReal.ofReal_le_ofReal hs.2.le))
      refine tendsto_atTop_of_eventually_const (i₀ := ⌊cnt_lim (y, s)⌋₊ + 1) fun K hK ↦ ?_
      dsimp only [g_part, g_lim]; rw [ite_eq_left hs, ite_eq_left hs,
        Finset.sum_eq_single ⌊cnt_lim (y, s)⌋₊ (fun _ _ hn ↦ ite_eq_right hn.symm)
          (fun hn ↦ absurd (Finset.mem_range.mpr hK) hn), ite_eq_left rfl, hN_eq]
      congr 1; funext j; exact htrunc_eq j
    · exact tendsto_const_nhds.congr fun K ↦ by
        dsimp only [g_part, g_lim]; rw [ite_eq_right hs, ite_eq_right hs]
  have hg_meas := measurable_of_tendsto_metrizable' atTop hg_part_meas (tendsto_pi_nhds.mpr hg_lim)
  rw [show (fun y ↦ ∫ s in Ioc 0 t,
        Λ ⌊(M y).real (Ioc 0 s)⌋₊ s (fun j ↦ countingJumpTime (M y) j)) =
      fun y ↦ ∫ s, g_lim (y, s) from funext fun y ↦ by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
    congr 1; ext s; dsimp only [g_lim]; by_cases hs : s ∈ Ioo 0 t <;> simp [hs]]
  exact hg_meas.stronglyMeasurable.integral_prod_right.measurable

/-! ### Jump-by-Jump Martingale Decomposition -/

section JumpCompDecomposition
variable {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
  (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
  (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
  (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
  (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop)
  (hΛ_lin : ∀ T ≥ 0, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n t v, t ∈ Ioc 0 T → Λ n t v ≤ A + B * n)

private def jumpCompTerm (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ)
    (n : ℕ) (t : ℝ) (e : ℕ → ℝ≥0) : ℝ :=
  (if (invRescaleTime Λ e n).toReal ≤ t then 1 else 0) -
    ∫ u in Ioc (min (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) t)
               (min (invRescaleTime Λ e n).toReal t), Λ n u (invRescalePrefix Λ e n)

private lemma jumpCompTerm_eq_zero_of_lt {n : ℕ} {t : ℝ} {e : ℕ → ℝ≥0}
    (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop)
    (hlt : t < (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal)) :
    jumpCompTerm Λ n t e = 0 := by
  have hle_n : (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) ≤
      (invRescaleTime Λ e n).toReal := by
    cases n with
    | zero => simp [ENNReal.toReal_nonneg]
    | succ m =>
      exact ENNReal.toReal_mono (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e (m + 1))
        (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e (Nat.le_succ m))
  have h1 : ¬ ((invRescaleTime Λ e n).toReal ≤ t) := (hlt.trans_le hle_n).not_ge
  have h2 : min (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) t = t :=
    min_eq_right hlt.le
  have h3 : min (invRescaleTime Λ e n).toReal t = t := min_eq_right (hlt.le.trans hle_n)
  simp [jumpCompTerm, h1, h2, h3]

private lemma jumpCompTerm_eq_sub_min {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {e : ℕ → ℝ≥0}
    (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop)
    (hprev : (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) ≤ t) :
    let d := ∫ u in Ioc (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) t,
      Λ n u (invRescalePrefix Λ e n)
    jumpCompTerm Λ n t e = (if (e n : ℝ) ≤ d then (1 : ℝ) else 0) - min (e n : ℝ) d := by
  intro d; have hle_iff := invRescaleTime_le_real_iff hΛ_pos hΛ_loc hΛ_div e n ht hprev
  have hint_eq : ∫ u in Ioc (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal)
      (invRescaleTime Λ e n).toReal, Λ n u (invRescalePrefix Λ e n) = (e n : ℝ) := by
    cases n with
    | zero =>
      rw [show invRescalePrefix Λ e 0 = Fin.elim0 from rfl]
      simpa using integral_invRescaleTime_zero hΛ_pos hΛ_loc hΛ_div e
    | succ m =>
      have hpref : invRescalePrefix Λ e (m + 1) = fun j : Fin (m + 1) ↦ invRescaleTime Λ e j.val :=
        funext (invRescalePrefix_eq_invRescaleTime Λ e (m + 1))
      simpa [hpref] using integral_invRescaleTime_succ hΛ_pos hΛ_loc hΛ_div e m
  simp only [jumpCompTerm, min_eq_left hprev]
  by_cases hle : (invRescaleTime Λ e n).toReal ≤ t
  · have hle' := hle_iff.mp hle
    rw [ite_eq_left hle, ite_eq_left hle', min_eq_left hle, min_eq_left hle', hint_eq]
  · have hlt' := not_le.mp ((mt hle_iff.mpr) hle)
    rw [ite_eq_right hle, ite_eq_right hlt'.not_ge, min_eq_right (le_of_not_ge hle),
      min_eq_right hlt'.le]

private lemma abs_jumpCompTerm_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (e : ℕ → ℝ≥0)
    (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop) :
    ‖jumpCompTerm Λ n t e‖ ≤ (1 + (e n : ℝ)) *
      (if (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) ≤ t then 1 else 0) := by
  rw [Real.norm_eq_abs]
  by_cases hp : (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) ≤ t
  · rw [ite_eq_left hp, mul_one, jumpCompTerm_eq_sub_min ht hΛ_pos hΛ_loc hΛ_div hp]
    have hprev_nn : 0 ≤ (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) := by
      cases n <;> simp [ENNReal.toReal_nonneg]
    have hd_nn : 0 ≤ ∫ u in Ioc (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) t,
        Λ n u (invRescalePrefix Λ e n) := setIntegral_nonneg measurableSet_Ioc
      fun u hu ↦ (hΛ_pos n u (invRescalePrefix Λ e n) (hprev_nn.trans hu.1.le)).le
    have h1 : |(if (e n : ℝ) ≤ ∫ u in Ioc (if n = 0 then 0 else
        (invRescaleTime Λ e (n - 1)).toReal) t, Λ n u (invRescalePrefix Λ e n)
        then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |min (e n : ℝ) (∫ u in Ioc (if n = 0 then 0 else
        (invRescaleTime Λ e (n - 1)).toReal) t, Λ n u (invRescalePrefix Λ e n))| ≤ (e n : ℝ) := by
      rw [abs_of_nonneg (le_min (e n).coe_nonneg hd_nn)]; exact min_le_left _ _
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · rw [ite_eq_right hp, mul_zero, jumpCompTerm_eq_zero_of_lt hΛ_pos hΛ_loc hΛ_div (not_le.mp hp),
      abs_zero]

private lemma measurable_jumpCompTerm (n : ℕ) (t : ℝ)
    (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
    (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop) :
    Measurable (jumpCompTerm Λ n t) := by
  have hτ (k : ℕ) : Measurable (fun e : ℕ → ℝ≥0 ↦ (invRescaleTime Λ e k).toReal) :=
    (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div k).ennreal_toReal
  have ha : Measurable (fun e : ℕ → ℝ≥0 ↦
      min (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) t) := by
    cases n with
    | zero => simp only [↓reduceIte]; exact measurable_const
    | succ m => exact (hτ m).min measurable_const
  have hpref : Measurable (fun e : ℕ → ℝ≥0 ↦ invRescalePrefix Λ e n) :=
    measurable_pi_iff.mpr fun j ↦ by
      simp_rw [invRescalePrefix_eq_invRescaleTime]
      exact measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div j.val
  exact (measurable_const.ite (measurableSet_le (hτ n) measurable_const) measurable_const).sub
    (measurable_setIntegral_Ioc_endpoints ha ((hτ n).min measurable_const)
      ((hΛ_meas n).comp (measurable_fst.prodMk (hpref.comp measurable_snd))))

include hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin

private lemma integrable_and_summable_jumpCompTerm {t : ℝ} (ht : 0 ≤ t) :
    (∀ n, Integrable (jumpCompTerm Λ n t) (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1)) ∧
    Summable fun n ↦ ∫ e, ‖jumpCompTerm Λ n t e‖
      ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1) := by
  let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have hlaw_e (n : ℕ) : Integrable (fun e : ℕ → ℝ≥0 ↦ 1 + (e n : ℝ)) P_exp ∧
      ∫ e : ℕ → ℝ≥0, (1 + (e n : ℝ)) ∂P_exp = 2 := by
    have hl := hasLaw_coe_eval_expMeasure_one n
    have hi_id : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
      simpa using integrable_pow_expMeasure zero_lt_one 1
    have hi : Integrable (fun e : ℕ → ℝ≥0 ↦ (e n : ℝ)) P_exp := hl.integrable_comp hi_id
    refine ⟨(integrable_const 1).add hi, ?_⟩
    rw [integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul,
      show ∫ a : ℕ → ℝ≥0, (a n : ℝ) ∂P_exp = ∫ x : ℝ, x ∂expMeasure 1 from
        hl.integral_comp (f := id) measurable_id.aestronglyMeasurable,
      integral_id_expMeasure zero_lt_one]; norm_num
  have hbd_int (n : ℕ) : Integrable (fun e : ℕ → ℝ≥0 ↦ (1 + (e n : ℝ)) *
      (if (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) ≤ t then 1 else 0)) P_exp := by
    have hm : Measurable (fun e : ℕ → ℝ≥0 ↦
        if (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) ≤ t then (1 : ℝ) else 0) :=
      measurable_const.ite (measurableSet_le (by cases n <;> [exact measurable_const;
        exact (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div _).ennreal_toReal])
        measurable_const) measurable_const
    exact ((hlaw_e n).1.bdd_mul hm.aestronglyMeasurable (c := 1) (ae_of_all P_exp fun e ↦ by
      rw [Real.norm_eq_abs]; split_ifs <;> norm_num)).congr (ae_of_all P_exp fun _ ↦ mul_comm _ _)
  have hint (n : ℕ) : Integrable (jumpCompTerm Λ n t) P_exp :=
    (hbd_int n).mono'
      (measurable_jumpCompTerm n t hΛ_meas hΛ_pos hΛ_loc hΛ_div).aestronglyMeasurable
      (ae_of_all P_exp fun e ↦ abs_jumpCompTerm_le n ht e hΛ_pos hΛ_loc hΛ_div)
  refine ⟨hint, ?_⟩
  have hle_sum (m : ℕ) : ∫ e, ‖jumpCompTerm Λ (m + 1) t e‖ ∂P_exp ≤
      2 * P_exp.real {e | invRescaleTime Λ e m ≤ ENNReal.ofReal t} := by
    have hτ_fin (e : ℕ → ℝ≥0) := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e m
    have heq : (fun e : ℕ → ℝ≥0 ↦
        if (if m + 1 = 0 then 0 else (invRescaleTime Λ e (m + 1 - 1)).toReal) ≤ t
          then (1 : ℝ) else 0) =
        {e | invRescaleTime Λ e m ≤ ENNReal.ofReal t}.indicator (1 : (ℕ → ℝ≥0) → ℝ) := by
      ext e; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]
      by_cases h : (invRescaleTime Λ e m).toReal ≤ t
      · simp [h, (ENNReal.ofReal_toReal (hτ_fin e)) ▸ ENNReal.ofReal_le_ofReal h]
      · have h' : ¬ (invRescaleTime Λ e m ≤ ENNReal.ofReal t) := fun hle ↦ h <| by
          simpa [ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        simp [h, h']
    have hind : IndepFun (fun e : ℕ → ℝ≥0 ↦ 1 + (e (m + 1) : ℝ))
        (fun e : ℕ → ℝ≥0 ↦
          {e' | invRescaleTime Λ e' m ≤ ENNReal.ofReal t}.indicator (1 : (ℕ → ℝ≥0) → ℝ) e)
        P_exp := by
      have hind_pi := indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1)
        (S := {m + 1}) (T := {k | k < m + 1}) (Set.disjoint_singleton_left.mpr (by simp))
      let toF (z : ↥({k : ℕ | k < m + 1}) → ℝ≥0) : Fin (m + 1) → ℝ≥0 := fun i ↦ z ⟨i.val, i.isLt⟩
      have htoF : Measurable toF := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      let f1 : (↥({m + 1} : Set ℕ) → ℝ≥0) → ℝ := fun z ↦ 1 + (z ⟨m + 1, mem_singleton _⟩ : ℝ)
      have hf1 : Measurable f1 := by fun_prop
      let f2 : (↥({k : ℕ | k < m + 1}) → ℝ≥0) → ℝ := fun z ↦
        {e' | invRescaleTime Λ e' m ≤ ENNReal.ofReal t}.indicator (1 : (ℕ → ℝ≥0) → ℝ)
          (truncPrefix (m + 1) (toF z))
      have hf2 : Measurable f2 := (measurable_const.indicator (measurableSet_le
        (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div m) measurable_const)).comp
        ((measurable_truncPrefix (m + 1)).comp htoF)
      refine (hind_pi.comp hf1 hf2).congr EventuallyEq.rfl (Eventually.of_forall fun e ↦ ?_)
      have heq_t : invRescaleTime Λ (truncPrefix (m + 1) (toF ({k | k < m + 1}.domRestrict e))) m =
          invRescaleTime Λ e m := invRescaleTime_eq_of_eq_le fun k hk ↦ by
        rw [truncPrefix_of_lt _ (Nat.lt_succ_of_le hk)]; rfl
      dsimp only [Function.comp_def, f2]; by_cases h : invRescaleTime Λ e m ≤ ENNReal.ofReal t
      · simp [heq_t, h]
      · simp [heq_t, h]
    have hmul_int : ∫ e, (1 + (e (m + 1) : ℝ)) *
        (if (if m + 1 = 0 then 0 else (invRescaleTime Λ e (m + 1 - 1)).toReal) ≤ t
          then 1 else 0) ∂P_exp = 2 * P_exp.real {e | invRescaleTime Λ e m ≤ ENNReal.ofReal t} := by
      rw [show (fun e : ℕ → ℝ≥0 ↦ (1 + (e (m + 1) : ℝ)) *
          (if (if m + 1 = 0 then 0 else (invRescaleTime Λ e (m + 1 - 1)).toReal) ≤ t
            then (1 : ℝ) else 0)) = fun e ↦ (1 + (e (m + 1) : ℝ)) *
          ({e' | invRescaleTime Λ e' m ≤ ENNReal.ofReal t}.indicator (1 : (ℕ → ℝ≥0) → ℝ) e)
          from funext fun e ↦ by rw [congrFun heq e],
        hind.integral_fun_mul_eq_mul_integral (hlaw_e (m + 1)).1.aestronglyMeasurable
        ((measurable_const.indicator (measurableSet_le
          (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div m)
          measurable_const)).aestronglyMeasurable), (hlaw_e (m + 1)).2,
        integral_indicator_one (measurableSet_le
          (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div m) measurable_const)]
    exact (integral_mono (hint (m + 1)).norm (hbd_int (m + 1))
      fun e ↦ abs_jumpCompTerm_le (m + 1) ht e hΛ_pos hΛ_loc hΛ_div).trans_eq hmul_int
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle_sum
    ((summable_measureReal_invRescaleTime_le hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin ht).mul_left 2)

omit hΛ_meas hΛ_lin in
private lemma tsum_jumpCompTerm_eq {e : ℕ → ℝ≥0} (he : e ∈ nonexplosivePosSeq Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∃ N : ℕ, ∀ n > N, jumpCompTerm Λ n t e = 0) ∧
    ∑' n : ℕ, jumpCompTerm Λ n t e =
      (invRescaleMeasure Λ e).real (Ioc 0 t) - integratedIntensity (invRescaleIntensity Λ) t e := by
  obtain ⟨hint, _, hfin, hjump⟩ := invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div he
  have hτ_fin := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e
  obtain ⟨N, _, hN_eq⟩ := orderly_count_nat hint hfin ht
  have hN_char := (orderly_count_eq_iff hint hfin N ht).mp hN_eq
  have hzero (n : ℕ) (hn : n ∉ Finset.range (N + 1)) : jumpCompTerm Λ n t e = 0 := by
    refine jumpCompTerm_eq_zero_of_lt hΛ_pos hΛ_loc hΛ_div ?_
    have hNn : N + 1 ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
    rw [ite_eq_right_iff.mpr (by omega)]
    have hgt : ENNReal.ofReal t < invRescaleTime Λ e (n - 1) := (hjump N ▸ hN_char.2).trans_le
      (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e (by omega))
    simpa [ENNReal.toReal_ofReal ht] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hτ_fin (n - 1))).mpr hgt
  refine ⟨⟨N, fun n hn ↦ hzero n (by simp [Finset.mem_range]; omega)⟩, ?_⟩
  rw [tsum_eq_sum hzero]; simp_rw [jumpCompTerm, Finset.sum_sub_distrib]; congr 1
  · have h1 (n : ℕ) (_ : n ∈ Finset.range (N + 1)) :
        (if (invRescaleTime Λ e n).toReal ≤ t then (1 : ℝ) else 0) = if n < N then 1 else 0 := by
      by_cases hnN : n < N
      · have hle_r := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hjump n ▸ hN_char.1 ⟨n, hnN⟩)
        rw [ENNReal.toReal_ofReal ht] at hle_r; simp [hnN, hle_r]
      · have hgt : ENNReal.ofReal t < invRescaleTime Λ e n := (hjump N ▸ hN_char.2).trans_le
          (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e (not_lt.mp hnN))
        have hgt_r : t < (invRescaleTime Λ e n).toReal := by
          simpa [ENNReal.toReal_ofReal ht] using
            (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hτ_fin n)).mpr hgt
        simp [hnN, hgt_r.not_ge]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, show (Finset.range (N + 1)).filter (· < N) = Finset.range N by ext k; simp; omega,
      Finset.card_range, nsmul_eq_mul, mul_one, hN_eq]
  · rw [integratedIntensity_apply]
    let pt (k : ℕ) : ℝ := if k = 0 then 0 else (invRescaleTime Λ e (k - 1)).toReal
    have hpt_mono : Monotone pt := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      cases k with
      | zero => simp [pt, ENNReal.toReal_nonneg]
      | succ m =>
        have hm := ENNReal.toReal_mono (hτ_fin (m + 1))
          (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e (Nat.le_succ m))
        simpa [pt] using hm
    have hpt_N : pt N ≤ t := by
      cases N with
      | zero => simpa [pt] using ht
      | succ m =>
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (hjump m ▸ hN_char.1 ⟨m, Nat.lt_succ_self m⟩)
        rwa [ENNReal.toReal_ofReal ht] at hle
    have hpt_N1 : t < (invRescaleTime Λ e N).toReal := by
      have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hτ_fin N)).mpr
        (hjump N ▸ hN_char.2)
      rwa [ENNReal.toReal_ofReal ht] at hlt
    have hint_lam := integrableOn_invRescaleIntensity_of_mem hΛ_pos hΛ_loc hΛ_div he ht
    have hterm_eq (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
        (∫ u in Ioc (min (pt n) t) (min (invRescaleTime Λ e n).toReal t),
          Λ n u (invRescalePrefix Λ e n)) =
        ∫ u in Ioc (min (pt n) t) (min (invRescaleTime Λ e n).toReal t),
          invRescaleIntensity Λ u e := by
      have ha_eq : min (pt n) t = pt n :=
        min_eq_left ((hpt_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans hpt_N)
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hcnt : (invRescaleMeasure Λ e).real (Ioc 0 u) = (n : ℝ) := by
        have hpt0 : 0 ≤ pt n := by cases n <;> simp [pt, ENNReal.toReal_nonneg]
        have hu0 : 0 ≤ u := (le_min hpt0 ht).trans hu.1.le
        have hle_pt (j : Fin n) : (invRescaleTime Λ e j.val).toReal ≤ pt n := by
          cases n with
          | zero => exact Fin.elim0 j
          | succ m =>
            have hm := ENNReal.toReal_mono (hτ_fin m)
              (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e (Nat.le_of_lt_succ j.isLt))
            simpa [pt] using hm
        refine (orderly_count_eq_iff hint hfin n hu0).mpr ⟨fun j ↦ ?_, ?_⟩
        · rw [hjump j.val, ← ENNReal.ofReal_toReal (hτ_fin j.val)]
          exact ENNReal.ofReal_le_ofReal ((hle_pt j).trans (ha_eq ▸ hu.1.le))
        · have hpos_n : 0 < (invRescaleTime Λ e n).toReal :=
            hu0.trans_lt (hu.2.trans_le (min_le_left _ _))
          rw [hjump n, ← ENNReal.ofReal_toReal (hτ_fin n)]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos_n).mpr (hu.2.trans_le (min_le_left _ _))
      have hpref : invRescalePrefix Λ e n =
          fun j : Fin n ↦ countingJumpTime (invRescaleMeasure Λ e) j :=
        funext fun j ↦ by rw [invRescalePrefix_eq_invRescaleTime, hjump j.val]
      rw [invRescaleIntensity_def, hcnt, Nat.floor_natCast]; exact congrArg (Λ n u) hpref
    have hteles (k : ℕ) (hk : k ≤ N) :
        ∑ j ∈ Finset.range (k + 1), ∫ u in Ioc (min (pt j) t)
            (min (invRescaleTime Λ e j).toReal t), invRescaleIntensity Λ u e =
          ∫ u in Ioc 0 (min (invRescaleTime Λ e k).toReal t), invRescaleIntensity Λ u e := by
      induction k with
      | zero => simp [pt, min_eq_left ht]
      | succ j ihj =>
        have hjm : (invRescaleTime Λ e j).toReal ≤ t := by
          have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (hjump j ▸ hN_char.1 ⟨j, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hk⟩)
          rwa [ENNReal.toReal_ofReal ht] at h
        have hj_hi : (invRescaleTime Λ e j).toReal ≤
            min (invRescaleTime Λ e (j + 1)).toReal t := le_min
          (ENNReal.toReal_mono (hτ_fin (j + 1))
            (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e (Nat.le_succ j))) hjm
        have hptj : min (pt (j + 1)) t = (invRescaleTime Λ e j).toReal := by
          simpa [pt] using min_eq_left hjm
        rw [Finset.sum_range_succ, ihj (Nat.le_of_lt hk), min_eq_left hjm, hptj,
          ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint_lam.mono_set (Ioc_subset_Ioc_right hjm))
            (hint_lam.mono_set (Ioc_subset_Ioc ENNReal.toReal_nonneg (min_le_right _ _))),
          Ioc_union_Ioc_eq_Ioc ENNReal.toReal_nonneg hj_hi]
    have hsum_eq : ∑ x ∈ Finset.range (N + 1),
        ∫ u in Ioc (min (if x = 0 then 0 else (invRescaleTime Λ e (x - 1)).toReal) t)
          (min (invRescaleTime Λ e x).toReal t), Λ x u (invRescalePrefix Λ e x) =
        ∑ x ∈ Finset.range (N + 1),
          ∫ u in Ioc (min (pt x) t) (min (invRescaleTime Λ e x).toReal t),
            invRescaleIntensity Λ u e := Finset.sum_congr rfl fun n hn ↦ hterm_eq n hn
    rw [hsum_eq, hteles N le_rfl, min_eq_right hpt_N1.le]

private lemma setIntegral_jumpCompTerm_eq {E : Set (Measure ℝ)} (hE : MeasurableSet E)
    (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    let B := (fun e : ℕ → ℝ≥0 ↦ (invRescaleMeasure Λ e).restrict (Ioc 0 s)) ⁻¹' E
    ∫ e in B, jumpCompTerm Λ n t e ∂P_exp = ∫ e in B, jumpCompTerm Λ n s e ∂P_exp := by
  intro P_exp B
  have := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have hS_ae := ae_mem_nonexplosivePosSeq hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
  have hB_meas : MeasurableSet B := ((measurable_restrict_set measurableSet_Ioc).comp
    (measurable_invRescaleMeasure hΛ_meas hΛ_pos hΛ_loc hΛ_div)) hE
  have hτ_meas (k : ℕ) : Measurable (fun e : ℕ → ℝ≥0 ↦ (invRescaleTime Λ e k).toReal) :=
    (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div k).ennreal_toReal
  have hint_t := (integrable_and_summable_jumpCompTerm
    hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin (hs.trans hst)).1 n
  have hint_s := (integrable_and_summable_jumpCompTerm
    hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hs).1 n
  let prev (e : ℕ → ℝ≥0) : ℝ := if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal
  have hprev_meas : Measurable prev := by
    cases n with | zero => simp [prev] | succ m => simpa [prev] using hτ_meas m
  let A₁ : Set (ℕ → ℝ≥0) := B ∩ {e | (invRescaleTime Λ e n).toReal ≤ s}
  let A₂ : Set (ℕ → ℝ≥0) := B ∩ {e | s < prev e}
  let A₃ : Set (ℕ → ℝ≥0) := B ∩ {e | prev e ≤ s ∧ s < (invRescaleTime Λ e n).toReal}
  have hA₁ : MeasurableSet A₁ := hB_meas.inter (measurableSet_le (hτ_meas n) measurable_const)
  have hA₂ : MeasurableSet A₂ := hB_meas.inter (measurableSet_lt measurable_const hprev_meas)
  have hA₃ : MeasurableSet A₃ := hB_meas.inter
    ((measurableSet_le hprev_meas measurable_const).inter
      (measurableSet_lt measurable_const (hτ_meas n)))
  have hsplit : B = (A₁ ∪ A₂) ∪ A₃ := by
    ext e; simp only [A₁, A₂, A₃, mem_union, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hB ↦ ?_, fun h ↦ h.elim (fun h12 ↦ h12.elim (·.1) (·.1)) (·.1)⟩
    by_cases h1 : (invRescaleTime Λ e n).toReal ≤ s
    · exact Or.inl (Or.inl ⟨hB, h1⟩)
    · by_cases h2 : s < prev e <;> [exact Or.inl (Or.inr ⟨hB, h2⟩);
        exact Or.inr ⟨hB, not_lt.mp h2, not_le.mp h1⟩]
  have hprev_le (e : ℕ → ℝ≥0) : prev e ≤ (invRescaleTime Λ e n).toReal := by
    cases n with
    | zero => simp [prev, ENNReal.toReal_nonneg]
    | succ m =>
      have hmono := ENNReal.toReal_mono (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e (m + 1))
        (monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e (Nat.le_succ m))
      simpa [prev] using hmono
  have hd₁₂ : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun e h1 h2 ↦
    not_lt_of_ge ((hprev_le e).trans h1.2) h2.2
  have hd₁₂₃ : Disjoint (A₁ ∪ A₂) A₃ := Set.disjoint_left.mpr fun e h12 h3 ↦
    h12.elim (fun h1 ↦ h3.2.2.not_ge h1.2) (fun h2 ↦ h3.2.1.not_gt h2.2)
  rw [hsplit, setIntegral_union hd₁₂₃ hA₃ hint_t.integrableOn hint_t.integrableOn,
    setIntegral_union hd₁₂ hA₂ hint_t.integrableOn hint_t.integrableOn,
    setIntegral_union hd₁₂₃ hA₃ hint_s.integrableOn hint_s.integrableOn,
    setIntegral_union hd₁₂ hA₂ hint_s.integrableOn hint_s.integrableOn]
  have heq₁ : ∫ e in A₁, jumpCompTerm Λ n t e ∂P_exp = ∫ e in A₁, jumpCompTerm Λ n s e ∂P_exp :=
    setIntegral_congr_fun hA₁ fun e he ↦ by
      have hp : prev e ≤ s := (hprev_le e).trans he.2
      have h1 : (invRescaleTime Λ e n).toReal ≤ s := he.2
      have h2 : (invRescaleTime Λ e n).toReal ≤ t := h1.trans hst
      simp only [jumpCompTerm, h1, h2, ↓reduceIte,
        show min (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) t = prev e from
          min_eq_left (hp.trans hst),
        show min (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) s = prev e from
          min_eq_left hp,
        min_eq_left h1, min_eq_left h2]
  have heq₂_s : ∫ e in A₂, jumpCompTerm Λ n s e ∂P_exp = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun e he ↦
      jumpCompTerm_eq_zero_of_lt hΛ_pos hΛ_loc hΛ_div he.2
  rw [heq₁, heq₂_s, add_zero]
  let π : (ℕ → ℝ≥0) → (Fin n → ℝ≥0) := fun e i ↦ e i.val
  let τw (w : Fin n → ℝ≥0) (j : ℕ) : ℝ≥0∞ := invRescaleTime Λ (truncPrefix n w) j
  have hτw_meas (j : ℕ) : Measurable (fun w ↦ τw w j) :=
    (measurable_invRescaleTime hΛ_meas hΛ_pos hΛ_loc hΛ_div j).comp (measurable_truncPrefix n)
  have hτw_eq (e : ℕ → ℝ≥0) {j : ℕ} (hj : j < n) : τw (π e) j = invRescaleTime Λ e j :=
    invRescaleTime_eq_of_eq_le fun k hk ↦ truncPrefix_of_lt (π e) (hk.trans_lt hj)
  have hpref_eq (e : ℕ → ℝ≥0) :
      invRescalePrefix Λ e n = invRescalePrefix Λ (truncPrefix n (π e)) n := by
    funext j; rw [invRescalePrefix_eq_invRescaleTime, invRescalePrefix_eq_invRescaleTime]
    exact (hτw_eq e j.isLt).symm
  have hpref_w_meas : Measurable (fun w ↦ invRescalePrefix Λ (truncPrefix n w) n) :=
    measurable_pi_iff.mpr fun j ↦ by
      simp_rw [invRescalePrefix_eq_invRescaleTime]; exact hτw_meas j.val
  let Φ (m : ℕ) (w : Fin n → ℝ≥0) : Measure ℝ :=
    (Measure.sum fun k : Fin m ↦ Measure.dirac (τw w k.val).toReal).restrict (Ioc 0 s)
  have hΦ_meas (m : ℕ) : Measurable (Φ m) := (measurable_restrict_set measurableSet_Ioc).comp <|
    Measure.measurable_sum.comp (measurable_pi_iff.mpr fun k ↦
      Measure.measurable_dirac.comp (hτw_meas k.val).ennreal_toReal)
  have hrestrict_eq {m : ℕ} (hm : m ≤ n) (e : ℕ → ℝ≥0) (hlt : s < (invRescaleTime Λ e m).toReal) :
      (invRescaleMeasure Λ e).restrict (Ioc 0 s) = Φ m (π e) := by
    have hfin := invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e
    have hmono := monotone_invRescaleTime hΛ_pos hΛ_loc hΛ_div e
    ext U hU; dsimp only [Φ]
    rw [Measure.restrict_apply hU, invRescaleMeasure_def, measureOfJumpTimes_def,
      Measure.sum_apply _ (hU.inter measurableSet_Ioc), Measure.restrict_apply hU,
      Measure.sum_apply _ (hU.inter measurableSet_Ioc),
      tsum_eq_sum (s := Finset.range m) fun k hk ↦ ?_, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ite_eq_left (hfin k.val), hτw_eq e (k.isLt.trans_le hm)]
    · have hlt_k := hlt.trans_le (ENNReal.toReal_mono (hfin k)
        (hmono (not_lt.mp (Finset.mem_range.not.mp hk))))
      have hnot : (invRescaleTime Λ e k).toReal ∉ U ∩ Ioc 0 s := fun hm' ↦ hlt_k.not_ge hm'.2.2
      rw [ite_eq_left (hfin k), Measure.dirac_apply' _ (hU.inter measurableSet_Ioc),
        Set.indicator_of_notMem hnot]
  let prevW (w : Fin n → ℝ≥0) : ℝ := if h : n = 0 then 0 else (τw w (n - 1)).toReal
  have hprevW_meas : Measurable prevW := by
    by_cases hn : n = 0 <;>
      [simp [prevW, hn]; simpa [prevW, hn] using (hτw_meas (n - 1)).ennreal_toReal]
  have hprevW_eq (e : ℕ → ℝ≥0) : prevW (π e) = prev e := by
    by_cases hn : n = 0
    · simp [prevW, prev, hn]
    · simp [prevW, prev, hn, hτw_eq e (Nat.sub_lt (Nat.pos_of_ne_zero hn) one_pos)]
  have heq₂_t : ∫ e in A₂, jumpCompTerm Λ n t e ∂P_exp = 0 := by
    by_cases hn : n = 0
    · rw [show A₂ = ∅ from eq_empty_of_forall_notMem fun e he ↦ by
        have hlt : s < 0 := by simpa only [A₂, prev, hn, ↓reduceIte, mem_inter_iff,
          mem_ofPred_eq] using he.2
        exact hs.not_gt hlt, setIntegral_empty]
    · have hlt_n1 (e : ℕ → ℝ≥0) (hlt : s < prev e) : s < (invRescaleTime Λ e (n - 1)).toReal := by
        simpa [prev, hn] using hlt
      let C₂ : Set (Fin n → ℝ≥0) := {w | s < prevW w ∧ Φ (n - 1) w ∈ E}
      let d₂ (w : Fin n → ℝ≥0) : ℝ :=
        max 0 (∫ u in Ioc (prevW w) t, Λ n u (invRescalePrefix Λ (truncPrefix n w) n))
      let g₂ (w : Fin n → ℝ≥0) (x : ℝ) : ℝ := (if x ≤ d₂ w then (1 : ℝ) else 0) - min x (d₂ w)
      have hd₂_meas : Measurable d₂ := measurable_const.max <|
        measurable_setIntegral_Ioc_endpoints hprevW_meas measurable_const
          ((hΛ_meas n).comp (measurable_fst.prodMk (hpref_w_meas.comp measurable_snd)))
      have hae₂ : A₂.indicator (jumpCompTerm Λ n t) =ᵐ[P_exp]
          fun e ↦ (C₂ ×ˢ (univ : Set ℝ)).indicator (uncurry g₂) (π e, (e n : ℝ)) := by
        filter_upwards [hS_ae] with e he
        by_cases hmem : π e ∈ C₂
        · have hs_lt : s < prev e := by rw [← hprevW_eq e]; exact hmem.1
          have heA₂ : e ∈ A₂ := ⟨by
            change (invRescaleMeasure Λ e).restrict (Ioc 0 s) ∈ E
            rw [hrestrict_eq (Nat.sub_le n 1) e (hlt_n1 e hs_lt)]; exact hmem.2, hs_lt⟩
          rw [Set.indicator_of_mem heA₂,
            Set.indicator_of_mem (mk_mem_prod hmem (mem_univ (e n : ℝ)))]; dsimp [uncurry, g₂]
          by_cases hmt : prev e ≤ t
          · have hprev_nn : 0 ≤ prev e := by cases n <;> simp [prev, ENNReal.toReal_nonneg]
            have hnn : 0 ≤ ∫ u in Ioc (prev e) t, Λ n u (invRescalePrefix Λ e n) :=
              setIntegral_nonneg measurableSet_Ioc fun u hu ↦
                (hΛ_pos n u (invRescalePrefix Λ e n) (hprev_nn.trans hu.1.le)).le
            rw [show d₂ (π e) = ∫ u in Ioc (prev e) t, Λ n u (invRescalePrefix Λ e n) by
              dsimp only [d₂]; rw [hprevW_eq e, ← hpref_eq e, max_eq_right hnn]]
            exact jumpCompTerm_eq_sub_min (hs.trans hst) hΛ_pos hΛ_loc hΛ_div hmt
          · have hlt_m : t < prev e := not_le.mp hmt
            rw [show d₂ (π e) = 0 by simp [d₂, hprevW_eq e, Ioc_eq_empty (not_lt.mpr hlt_m.le)],
              jumpCompTerm_eq_zero_of_lt hΛ_pos hΛ_loc hΛ_div hlt_m]
            simp [show ¬ ((e n : ℝ) ≤ 0) by exact_mod_cast (he.1 n).not_ge]
        · have henot : e ∉ A₂ := fun ⟨hB_m, hlt⟩ ↦ hmem ⟨(hprevW_eq e).symm ▸ hlt, by
            rwa [← hrestrict_eq (Nat.sub_le n 1) e (hlt_n1 e hlt)]⟩
          have hnotp : (π e, (e n : ℝ)) ∉ C₂ ×ˢ (univ : Set ℝ) := fun h ↦ hmem h.1
          rw [Set.indicator_of_notMem henot, Set.indicator_of_notMem hnotp]
      rw [← integral_indicator hA₂, integral_congr_ae hae₂]
      exact setIntegral_prefix_exp_eq_zero
        ((measurableSet_lt measurable_const hprevW_meas).inter ((hΦ_meas (n - 1)) hE))
        ((measurable_const.ite (measurableSet_le measurable_snd (hd₂_meas.comp measurable_fst))
          measurable_const).sub (measurable_snd.min (hd₂_meas.comp measurable_fst)))
        ((hint_t.indicator hA₂).congr hae₂)
        fun w _ ↦ integral_indicator_le_sub_min_expMeasure (le_max_left _ _)
  have heq₃ : ∫ e in A₃, jumpCompTerm Λ n t e ∂P_exp = ∫ e in A₃, jumpCompTerm Λ n s e ∂P_exp := by
    let C₃ : Set (Fin n → ℝ≥0) := {w | prevW w ≤ s ∧ Φ n w ∈ E}
    let c₀ (w : Fin n → ℝ≥0) : ℝ :=
      ∫ u in Ioc (prevW w) s, Λ n u (invRescalePrefix Λ (truncPrefix n w) n)
    let d₃ (w : Fin n → ℝ≥0) : ℝ :=
      ∫ u in Ioc s t, Λ n u (invRescalePrefix Λ (truncPrefix n w) n)
    have hc₀_meas : Measurable c₀ :=
      measurable_setIntegral_Ioc_endpoints hprevW_meas measurable_const
        ((hΛ_meas n).comp (measurable_fst.prodMk (hpref_w_meas.comp measurable_snd)))
    have hd₃_meas : Measurable d₃ :=
      measurable_setIntegral_Ioc_endpoints measurable_const measurable_const
        ((hΛ_meas n).comp (measurable_fst.prodMk (hpref_w_meas.comp measurable_snd)))
    let g₃ (w : Fin n → ℝ≥0) (x : ℝ) : ℝ :=
      if c₀ w < x then (if x - c₀ w ≤ d₃ w then (1 : ℝ) else 0) - min (x - c₀ w) (d₃ w) else 0
    have hae₃ : A₃.indicator (fun e ↦ jumpCompTerm Λ n t e - jumpCompTerm Λ n s e) =ᵐ[P_exp]
        fun e ↦ (C₃ ×ˢ (univ : Set ℝ)).indicator (uncurry g₃) (π e, (e n : ℝ)) := by
      filter_upwards [hS_ae] with e _
      have hc₀_eq : c₀ (π e) = ∫ u in Ioc (prev e) s, Λ n u (invRescalePrefix Λ e n) := by
        simp [c₀, hprevW_eq e, hpref_eq e]
      have hd₃_eq : d₃ (π e) = ∫ u in Ioc s t, Λ n u (invRescalePrefix Λ e n) := by
        simp [d₃, hpref_eq e]
      have hlt_iff (hp : prev e ≤ s) :
          s < (invRescaleTime Λ e n).toReal ↔ c₀ (π e) < (e n : ℝ) := by
        simpa [hc₀_eq] using not_congr (invRescaleTime_le_real_iff hΛ_pos hΛ_loc hΛ_div e n hs hp)
      by_cases hC : π e ∈ C₃
      · have hp : prev e ≤ s := by rw [← hprevW_eq e]; exact hC.1
        rw [Set.indicator_of_mem (mk_mem_prod hC (mem_univ (e n : ℝ)))]; dsimp [uncurry, g₃]
        by_cases hlt_c : c₀ (π e) < (e n : ℝ)
        · have hlt_s := (hlt_iff hp).mpr hlt_c
          have heA₃ : e ∈ A₃ := ⟨by
            change (invRescaleMeasure Λ e).restrict (Ioc 0 s) ∈ E
            rw [hrestrict_eq le_rfl e hlt_s]; exact hC.2, hp, hlt_s⟩
          rw [Set.indicator_of_mem heA₃, ite_eq_left hlt_c]
          have hs_term : jumpCompTerm Λ n s e = -c₀ (π e) := by
            simp [jumpCompTerm, prev, hlt_s.not_ge, min_eq_left hp, min_eq_right hlt_s.le, hc₀_eq]
          have hp_nn : 0 ≤ prev e := by cases n <;> simp [prev, ENNReal.toReal_nonneg]
          have hcd : c₀ (π e) + d₃ (π e) =
              ∫ u in Ioc (prev e) t, Λ n u (invRescalePrefix Λ e n) := by
            rw [hc₀_eq, hd₃_eq, ← Ioc_union_Ioc_eq_Ioc hp hst,
              setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                ((hΛ_loc n _ s hs).mono_set (Ioc_subset_Ioc_left hp_nn))
                ((hΛ_loc n _ t (hs.trans hst)).mono_set (Ioc_subset_Ioc_left hs))]
          have ht_term := jumpCompTerm_eq_sub_min (hs.trans hst) hΛ_pos hΛ_loc hΛ_div (hp.trans hst)
          rw [show (if n = 0 then 0 else (invRescaleTime Λ e (n - 1)).toReal) = prev e from rfl,
            ← hcd] at ht_term
          have hmin : min (e n : ℝ) (c₀ (π e) + d₃ (π e)) =
              c₀ (π e) + min ((e n : ℝ) - c₀ (π e)) (d₃ (π e)) := by
            rw [← min_add_add_left (c₀ (π e)) ((e n : ℝ) - c₀ (π e)) (d₃ (π e)), add_sub_cancel]
          have hif : ((e n : ℝ) ≤ c₀ (π e) + d₃ (π e)) ↔ ((e n : ℝ) - c₀ (π e) ≤ d₃ (π e)) :=
            sub_le_iff_le_add'.symm
          rw [ht_term, hs_term, hmin]; simp only [hif]; ring
        · have henot : e ∉ A₃ := fun ⟨_, _, hlt_s⟩ ↦ hlt_c ((hlt_iff hp).mp hlt_s)
          rw [Set.indicator_of_notMem henot, ite_eq_right hlt_c]
      · have henot : e ∉ A₃ := fun ⟨hB_m, hp, hlt_s⟩ ↦ hC
          ⟨hprevW_eq e ▸ hp, by rwa [← hrestrict_eq le_rfl e hlt_s]⟩
        have hnotp : (π e, (e n : ℝ)) ∉ C₃ ×ˢ (univ : Set ℝ) := fun h ↦ hC h.1
        rw [Set.indicator_of_notMem henot, Set.indicator_of_notMem hnotp]
    rw [← sub_eq_zero, ← integral_sub hint_t.integrableOn hint_s.integrableOn,
      ← integral_indicator hA₃, integral_congr_ae hae₃]
    refine setIntegral_prefix_exp_eq_zero
      ((measurableSet_le hprevW_meas measurable_const).inter ((hΦ_meas n) hE))
      (((measurable_const.ite (measurableSet_le (measurable_snd.sub (hc₀_meas.comp measurable_fst))
        (hd₃_meas.comp measurable_fst)) measurable_const).sub
        ((measurable_snd.sub (hc₀_meas.comp measurable_fst)).min
          (hd₃_meas.comp measurable_fst))).ite
        (measurableSet_lt (hc₀_meas.comp measurable_fst) measurable_snd) measurable_const)
      (((hint_t.sub hint_s).indicator hA₃).congr hae₃) fun w _ ↦ ?_
    have hprev_nn : 0 ≤ prevW w := by
      by_cases hn : n = 0 <;> simp [prevW, hn, ENNReal.toReal_nonneg]
    have hg_ind : (fun x : ℝ ↦ g₃ w x) = (Ioi (c₀ w)).indicator
        (fun y ↦ (if y - c₀ w ≤ d₃ w then (1 : ℝ) else 0) - min (y - c₀ w) (d₃ w)) :=
      funext fun x ↦ by by_cases hx : c₀ w < x <;> simp [g₃, hx]
    rw [hg_ind, integral_indicator measurableSet_Ioi]
    exact integral_Ioi_indicator_sub_min_expMeasure
      (setIntegral_nonneg measurableSet_Ioc fun u hu ↦ (hΛ_pos n u _ (hprev_nn.trans hu.1.le)).le)
      (setIntegral_nonneg measurableSet_Ioc fun u hu ↦ (hΛ_pos n u _ (hs.trans hu.1.le)).le)
  rw [heq₂_t, add_zero, heq₃]

/-- **Canonical stochastic-intensity theorem** on `↥(nonexplosivePosSeq Λ)` equipped with
`(Measure.infinitePi fun _ ↦ nnrealExpMeasure 1).comap Subtype.val`: `invRescaleMeasure Λ` has
`IsStochasticIntensity` with respect to `poissonRestrictionFiltration` and `invRescaleIntensity Λ`.
-/
theorem isStochasticIntensity_invRescale :
    let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    let P_can : Measure ↥(nonexplosivePosSeq Λ) := P_exp.comap Subtype.val
    let M_can : ↥(nonexplosivePosSeq Λ) → Measure ℝ := fun y ↦ invRescaleMeasure Λ y.val
    IsStochasticIntensity (poissonRestrictionFiltration M_can) P_can
      (fun t y ↦ (M_can y).real (Ioc 0 t)) (fun t y ↦ invRescaleIntensity Λ t y.val) := by
  intro P_exp P_can M_can
  obtain ⟨_, hS_emb, hProb_can, hP_map⟩ :=
    nonexplosivePosSeq_prob_data hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
  have := hProb_can
  have hM_meas : Measurable M_can :=
    (measurable_invRescaleMeasure hΛ_meas hΛ_pos hΛ_loc hΛ_div).comp measurable_subtypeVal
  let ℱ_can := poissonRestrictionFiltration (m := inferInstance) M_can
  let lam_can : ℝ → ↥(nonexplosivePosSeq Λ) → ℝ := fun t y ↦ invRescaleIntensity Λ t y.val
  let H_can : ℝ → ↥(nonexplosivePosSeq Λ) → ℝ := fun t y ↦ (M_can y).real (Ioc 0 t)
  have hadap_M := adapted_measureReal_Ioc_poissonRestrictionFiltration hM_meas
  have hadap_int : Adapted ℱ_can (integratedIntensity lam_can) := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [show integratedIntensity lam_can t = 0 by
        ext y; exact integratedIntensity_eq_zero_of_nonpos _ ht y]
      exact @measurable_const ℝ _ _ (ℱ_can t) _
    · exact measurable_integratedIntensity_aux (ℱ_can t) hΛ_meas ht
        (fun y ↦ let ⟨h1, h2, h3, _⟩ :=
          invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div y.property; ⟨h1, h2, h3⟩)
        (fun k ↦ measurable_min_countingJumpTime_of_adapted
          (fun s _ ↦ adapted_Ioc_poissonRestrictionFiltration hM_meas s) k ht.le)
  have hcomp_meas (t : ℝ) : Measurable (compensatedCount H_can lam_can t) :=
    ((hadap_M.stronglyAdapted t).sub (hadap_int.stronglyAdapted t)).measurable.mono
      (ℱ_can.le t) le_rfl
  let f_exp (t : ℝ) : (ℕ → ℝ≥0) → ℝ :=
    Function.extend Subtype.val (compensatedCount H_can lam_can t) 0
  have hcomp_int : ∀ t : ℝ, Integrable (compensatedCount H_can lam_can t) P_can := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · exact (integrable_zero _ ℝ P_can).congr (Eventually.of_forall fun y ↦ by
        simp [compensatedCount_apply, H_can, Ioc_eq_empty (not_lt.mpr ht)])
    · have hs := integrable_and_summable_jumpCompTerm hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin ht.le
      have hf_meas : Measurable (f_exp t) :=
        hS_emb.measurable_extend (hcomp_meas t) measurable_const
      have hfin_int : HasFiniteIntegral (f_exp t) P_exp := by
        rw [hasFiniteIntegral_iff_eNorm]
        have hae : (fun e ↦ ‖f_exp t e‖ₑ) ≤ᵐ[P_exp]
            fun e ↦ ∑' n : ℕ, ‖jumpCompTerm Λ n t e‖ₑ := by
          filter_upwards [ae_mem_nonexplosivePosSeq hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin] with e he
          obtain ⟨⟨N, hN⟩, hts⟩ := tsum_jumpCompTerm_eq hΛ_pos hΛ_loc hΛ_div he ht.le
          have hfin_sum : ∑' n : ℕ, jumpCompTerm Λ n t e =
              ∑ n ∈ Finset.range (N + 1), jumpCompTerm Λ n t e :=
            tsum_eq_sum fun n hn ↦ hN n (by simp only [Finset.mem_range, not_lt] at hn; omega)
          have hf_eq : f_exp t e = ∑ n ∈ Finset.range (N + 1), jumpCompTerm Λ n t e := by
            rw [← hfin_sum, hts]
            exact hS_emb.injective.extend_apply _ _ (⟨e, he⟩ : ↥(nonexplosivePosSeq Λ))
          rw [hf_eq]; exact (eNorm_sum_le _ _).trans (sum_le_tsum (Finset.range (N + 1)))
        refine (lintegral_mono_ae hae).trans_lt ?_
        rw [lintegral_tsum fun n ↦ (hs.1 n).aestronglyMeasurable.eNorm]
        have h1 (n : ℕ) : ∫⁻ e, ‖jumpCompTerm Λ n t e‖ₑ ∂P_exp =
            ENNReal.ofReal (∫ e, ‖jumpCompTerm Λ n t e‖ ∂P_exp) := by
          change ∫⁻ e, ‖jumpCompTerm Λ n t e‖ₑ ∂(Measure.infinitePi fun _ ↦ nnrealExpMeasure 1) =
            ENNReal.ofReal
              (∫ e, ‖jumpCompTerm Λ n t e‖ ∂(Measure.infinitePi fun _ ↦ nnrealExpMeasure 1))
          rw [ofReal_integral_eq_lintegral_ofReal (hs.1 n).norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
          congr 1; ext e; rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
        rw [tsum_congr h1,
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hs.2]
        exact ENNReal.ofReal_lt_top
      have hf_int : Integrable (f_exp t) (P_can.map Subtype.val) := by
        rw [hP_map]; exact ⟨hf_meas.aestronglyMeasurable, hfin_int⟩
      rw [integrable_map_measure hf_meas.aestronglyMeasurable
        hS_emb.measurable.aemeasurable] at hf_int
      exact hf_int.congr (Eventually.of_forall fun y ↦ hS_emb.injective.extend_apply _ _ y)
  have hlam_int : ∀ t : ℝ, Integrable (integratedIntensity lam_can t) P_can := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · exact (integrable_zero _ ℝ P_can).congr (Eventually.of_forall fun y ↦ by
        simp [integratedIntensity_apply, Ioc_eq_empty (not_lt.mpr ht)])
    · have h0 : Integrable (fun e ↦ (invRescaleMeasure Λ e).real (Ioc 0 t))
          (P_can.map Subtype.val) := by
        rw [hP_map]
        exact integrable_invRescaleMeasure_real_Ioc hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin ht.le
      have hm0 : Measurable (fun e ↦ (invRescaleMeasure Λ e).real (Ioc 0 t)) :=
        ((Measure.measurable_coe measurableSet_Ioc).comp
          (measurable_invRescaleMeasure hΛ_meas hΛ_pos hΛ_loc hΛ_div)).ennreal_toReal
      rw [integrable_map_measure hm0.aestronglyMeasurable hS_emb.measurable.aemeasurable] at h0
      exact (h0.sub (hcomp_int t)).congr (Eventually.of_forall fun y ↦ by
        simp only [Pi.sub_apply, Function.comp_apply, compensatedCount_apply, H_can, M_can]; ring)
  refine ⟨fun t ht y ↦ (hΛ_pos _ t _ ht).le, fun t ht y ↦
      integrableOn_invRescaleIntensity_of_mem hΛ_pos hΛ_loc hΛ_div y.property ht, hadap_int,
          hlam_int,
      (hadap_M.stronglyAdapted.sub hadap_int.stronglyAdapted), fun {s t} hst ↦ ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · have h1 : compensatedCount H_can lam_can t = 0 := by
      ext y; simp [compensatedCount_apply, H_can, Ioc_eq_empty (not_lt.mpr ht)]
    have h2 : compensatedCount H_can lam_can s = 0 := by
      ext y; simp [compensatedCount_apply, H_can, Ioc_eq_empty (not_lt.mpr (hst.trans ht))]
    rw [h1, h2]; exact EventuallyEq.of_eq condExp_zero
  · have hstep {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
        P_can[compensatedCount H_can lam_can v | ℱ_can u] =ᵐ[P_can]
          compensatedCount H_can lam_can u := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ_can.le u) (hcomp_int v)
        (fun B hB _ ↦ (hcomp_int u).integrableOn) ?_
        ((hadap_M.stronglyAdapted.sub hadap_int.stronglyAdapted) u).aestronglyMeasurable).symm
      intro B hB _; rw [poissonRestrictionFiltration_apply_of_measurable hM_meas u] at hB
      obtain ⟨E, hE, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
      let B_exp := (fun e : ℕ → ℝ≥0 ↦ (invRescaleMeasure Λ e).restrict (Ioc 0 u)) ⁻¹' E
      have hB_exp : MeasurableSet B_exp := ((measurable_restrict_set measurableSet_Ioc).comp
        (measurable_invRescaleMeasure hΛ_meas hΛ_pos hΛ_loc hΛ_div)) hE
      have hset_eq (r : ℝ) (hr : 0 ≤ r) :
          ∫ y in (fun y : ↥(nonexplosivePosSeq Λ) ↦ (M_can y).restrict (Ioc 0 u)) ⁻¹' E,
            compensatedCount H_can lam_can r y ∂P_can =
          ∑' n : ℕ, ∫ e in B_exp, jumpCompTerm Λ n r e ∂P_exp := by
        have hhs := integrable_and_summable_jumpCompTerm hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hr
        have hsum_B : Summable fun n ↦ ∫ e in B_exp, ‖jumpCompTerm Λ n r e‖ ∂P_exp :=
          Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (fun n ↦ setIntegral_le_integral (hhs.1 n).norm (ae_of_all _ fun _ ↦ norm_nonneg _))
            hhs.2
        have hts_eq : ∫ e in B_exp, ∑' n : ℕ, jumpCompTerm Λ n r e ∂P_exp =
            ∑' n : ℕ, ∫ e in B_exp, jumpCompTerm Λ n r e ∂P_exp :=
          (hasSum_integral_of_summable_integral_norm
            (fun n ↦ (hhs.1 n).integrableOn) hsum_B).tsum_eq.symm
        rw [← hts_eq, ← integral_indicator hB_exp]
        have hf_meas : Measurable (f_exp r) :=
          hS_emb.measurable_extend (hcomp_meas r) measurable_const
        have h_ae : B_exp.indicator (f_exp r) =ᵐ[P_exp]
            B_exp.indicator (fun e ↦ ∑' n : ℕ, jumpCompTerm Λ n r e) := by
          filter_upwards [ae_mem_nonexplosivePosSeq hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin] with e he
          by_cases hmem : e ∈ B_exp
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
              (tsum_jumpCompTerm_eq hΛ_pos hΛ_loc hΛ_div he hr).2]
            exact hS_emb.injective.extend_apply _ _ (⟨e, he⟩ : ↥(nonexplosivePosSeq Λ))
          · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
        rw [show (fun y : ↥(nonexplosivePosSeq Λ) ↦ (M_can y).restrict (Ioc 0 u)) ⁻¹' E =
            Subtype.val ⁻¹' B_exp from rfl, ← integral_indicator (hS_emb.measurable hB_exp),
          show (Subtype.val ⁻¹' B_exp).indicator (compensatedCount H_can lam_can r) =
            fun y ↦ (B_exp.indicator (f_exp r)) y.val from funext fun y ↦ by
              by_cases hy : y.val ∈ B_exp
              · rw [Set.indicator_of_mem hy,
                  Set.indicator_of_mem (show y ∈ Subtype.val ⁻¹' B_exp from hy)]
                exact (hS_emb.injective.extend_apply _ _ y).symm
              · rw [Set.indicator_of_notMem hy,
                  Set.indicator_of_notMem (show y ∉ Subtype.val ⁻¹' B_exp from hy)],
          ← integral_map hS_emb.measurable.aemeasurable
            (hf_meas.indicator hB_exp).aestronglyMeasurable,
          hP_map, integral_congr_ae h_ae]
      rw [hset_eq v (hu.trans huv), hset_eq u hu]
      exact tsum_congr fun n ↦
        (setIntegral_jumpCompTerm_eq hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hE n hu huv).symm
    rcases le_or_gt 0 s with hs | hs
    · exact hstep hs hst
    · refine (condExp_condExp_of_le (ℱ_can.mono hs.le) (ℱ_can.le 0)).symm.trans ?_
      have h0 : compensatedCount H_can lam_can 0 = 0 := by
        ext y; simp [compensatedCount_apply, H_can]
      have hs0 : compensatedCount H_can lam_can s = 0 := by
        ext y; simp [compensatedCount_apply, H_can, Ioc_eq_empty (not_lt.mpr hs.le)]
      exact (condExp_congr_ae (hstep le_rfl ht.le)).trans
        (by rw [h0, hs0]; exact EventuallyEq.of_eq condExp_zero)

end JumpCompDecomposition

end ProbabilityTheory
