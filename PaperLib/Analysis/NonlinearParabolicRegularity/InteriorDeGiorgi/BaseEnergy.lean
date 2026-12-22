module

public import PaperLib.Analysis.NonlinearParabolicRegularity.InteriorDeGiorgi.CylinderCutoff

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Base Energy Bound and Single De Giorgi Recurrence Step

Provides truncation energy cutoff bounds, the small-time absorption base energy estimate
`PDE.base_energy_from_L2`, and the single-step nonlinear recurrence `PDE.degiorgi_iteration_step`
for interior parabolic De Giorgi regularity.

## Main declarations

* `PDE.bddAbove_trunc_sup`, `PDE.integral_sq_Dw_le`, `PDE.setIntegral_inner_grad_le_cutoff`,
  `PDE.setIntegral_inner_slice_le_cutoff`, `PDE.caccioppoli_cutoff_drift_term_le`
* `PDE.base_energy_from_L2`:
  small-time absorption lifting unit-slab `L^2` bounds into a uniform base energy bound
  on `(t₀ - τ₀ / 2, t₀) × B_{3R/4}`.
* `PDE.degiorgi_iteration_step`:
  single-step nonlinear De Giorgi energy recurrence across nested parabolic cylinders.

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Module Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Shared truncation energy helpers -/

section EnergyHelpers

/-- Upper bound for `f_sup t = ∫_{B_R} (max (v t x - k) 0 * (ζ t * η x))²` on `Icc t_a t_b`. -/
lemma bddAbove_trunc_sup {N : ℕ} {R k r₁ r₂ t_a t_b : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {ζ : ℝ → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v) (hk : 0 ≤ k)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (ht_a : 0 < t_a)
    (hζ_Icc : ∀ s, ζ s ∈ Icc (0 : ℝ) 1) :
    BddAbove ((fun t ↦ ∫ x in ball 0 R,
      (max (v t x - k) 0 * (ζ t * caccioppoliSpatialCutoff r₁ r₂ x)) ^ 2) '' Icc t_a t_b) := by
  let E := EuclideanSpace ℝ (Fin N)
  let η : E → ℝ := caccioppoliSpatialCutoff r₁ r₂
  have hK_cpt : IsCompact (Icc t_a t_b ×ˢ closedBall (0 : E) r₂) :=
    isCompact_Icc.prod (isCompact_closedBall 0 r₂)
  have hK_sub : Icc t_a t_b ×ˢ closedBall (0 : E) r₂ ⊆ Ioi 0 ×ˢ ball 0 R :=
    Set.prod_mono (fun s hs ↦ lt_of_lt_of_le ht_a hs.1) (closedBall_subset_ball hr₂R)
  have hη0_out : ∀ x ∉ closedBall (0 : E) r₂, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦
      hx (tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂ h)
  obtain ⟨Mv, hMv⟩ := hK_cpt.exists_bound_of_continuousOn (hv.1.mono hK_sub)
  refine ⟨(max Mv 0 + k) ^ 2 * (volume (ball (0 : E) R)).toReal, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hpt : ∀ x ∈ ball (0 : E) R,
      (max (v t x - k) 0 * (ζ t * η x)) ^ 2 ≤ (max Mv 0 + k) ^ 2 := fun x _ ↦ by
    by_cases hx : x ∈ closedBall (0 : E) r₂
    · have hv_bd : |v t x| ≤ max Mv 0 :=
        (show |v t x| ≤ Mv by simpa [Real.norm_eq_abs] using hMv (t, x) ⟨ht, hx⟩).trans
          (le_max_left _ _)
      have hm : max (v t x - k) 0 ≤ max Mv 0 + k :=
        max_le (by linarith [le_abs_self (v t x)]) (by linarith [le_max_right Mv 0])
      have hφ2 : (ζ t * η x) ^ 2 ≤ 1 := by
        have ha := hζ_Icc t; have hb := caccioppoliSpatialCutoff_mem_Icc r₁ r₂ x
        have h1 : 0 ≤ ζ t * η x := mul_nonneg ha.1 hb.1
        have h2 : ζ t * η x ≤ 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
        nlinarith
      rw [mul_pow]
      calc (max (v t x - k) 0) ^ 2 * (ζ t * η x) ^ 2
          ≤ (max (v t x - k) 0) ^ 2 * 1 := mul_le_mul_of_nonneg_left hφ2 (sq_nonneg _)
        _ ≤ (max Mv 0 + k) ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ (le_max_right _ _) hm 2
    · rw [hη0_out x hx, mul_zero, mul_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hint_t : IntegrableOn (fun x ↦ (max (v t x - k) 0 * (ζ t * η x)) ^ 2) (ball 0 R) volume :=
    integrableOn_ball_of_supp_closedBall hr₂R
      ((((continuous_id.max continuous_const).comp_continuousOn
        (((hv.2.1 t (lt_of_lt_of_le ht_a ht.1)).continuousOn.mono
          (closedBall_subset_ball hr₂R)).sub continuousOn_const)).mul
        (continuousOn_const.mul
          (contDiff_caccioppoliSpatialCutoff _ _).continuous.continuousOn)).pow 2)
      fun x hx ↦ by simp [hη0_out x hx]
  have hle := setIntegral_mono_on hint_t
    (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)) measurableSet_ball hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at hle
  exact hle

/-- Bound `∫∫ ‖Dw‖² ≤ 2 * ∫∫ 1_{v > k} |∇v|² φ² + 2 K_grad² ∫∫_{B_{r₂}} (v - k)_+²`. -/
lemma integral_sq_Dw_le {N : ℕ} {R k r₁ r₂ t_a t_b : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {ζ : ℝ → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (ht_a : 0 < t_a)
    (hζ_cont : Continuous ζ) (hζ_Icc : ∀ s, ζ s ∈ Icc (0 : ℝ) 1)
    {S_val : ℝ}
    (hS_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂).indicator
        (fun x ↦ (max (v z.1 x - k) 0) ^ 2) z.2)
      ((volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R))))
    (hS_le : ∫ s in Ioo t_a t_b, ∫ x in ball 0 R,
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂).indicator
        (fun y ↦ (max (v s y - k) 0) ^ 2) x ≤ S_val) :
    let E := EuclideanSpace ℝ (Fin N)
    let η : E → ℝ := caccioppoliSpatialCutoff r₁ r₂
    let K_grad : ℝ := caccioppoliCutoffConst / (r₂ - r₁)
    ∫ s in Ioo t_a t_b, ∫ x in ball 0 R,
      ‖(if k < v s x then (ζ s * η x) • ∇ (v s) x else 0) +
        (max (v s x - k) 0 * ζ s) • ∇ η x‖ ^ 2 ≤
    2 * (∫ s in Ioo t_a t_b, ∫ x in ball 0 R,
      (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2) +
    2 * K_grad ^ 2 * S_val := by
  intro E η K_grad
  let μ_B : Measure E := (volume : Measure E).restrict (ball 0 R)
  let ν_I : Measure ℝ := (volume : Measure ℝ).restrict (Ioo t_a t_b)
  have hsub_0 : Ioo t_a t_b ⊆ Ioi 0 := fun s hs ↦ lt_trans ht_a hs.1
  have hμQ_eq : ν_I.prod μ_B = (volume : Measure (ℝ × E)).restrict (Ioo t_a t_b ×ˢ ball 0 R) := by
    change (volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R)) =
      (volume.prod volume).restrict (Ioo t_a t_b ×ˢ ball 0 R)
    exact Measure.prod_restrict _ _
  have hE_int : Integrable (fun z : ℝ × E ↦
      (if k < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0) * (ζ z.1 * η z.2) ^ 2) (ν_I.prod μ_B) :=
    integrable_grad_trunc_cutoff hv hr₁ hr₁₂ hr₂R ht_a hζ_cont hζ_Icc
  have hηg0_out : ∀ x ∉ closedBall (0 : E) r₂, ∇ η x = 0 := fun x hx ↦
    TauCeti.gradient_of_notMem_tsupport fun h ↦
      hx (tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂ h)
  have hpt : ∀ s ∈ Ioo t_a t_b, ∀ x ∈ ball (0 : E) R,
      ‖(if k < v s x then (ζ s * η x) • ∇ (v s) x else 0) +
          (max (v s x - k) 0 * ζ s) • ∇ η x‖ ^ 2 ≤
        2 * ((if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2) +
        2 * K_grad ^ 2 *
          (closedBall (0 : E) r₂).indicator (fun y ↦ (max (v s y - k) 0) ^ 2) x :=
    fun s _ x _ ↦ by
      have ha : ‖if k < v s x then (ζ s * η x) • ∇ (v s) x else 0‖ ^ 2 =
          (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2 := by
        split_ifs
        · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
        · simp
      have hb_term : ‖(max (v s x - k) 0 * ζ s) • ∇ η x‖ ^ 2 ≤
          K_grad ^ 2 *
            (closedBall (0 : E) r₂).indicator (fun y ↦ (max (v s y - k) 0) ^ 2) x := by
        by_cases hx : x ∈ closedBall (0 : E) r₂
        · rw [indicator_of_mem hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
          have hζ2 : (ζ s) ^ 2 ≤ 1 := by have h := hζ_Icc s; nlinarith [h.1, h.2]
          have hηg2 : ‖∇ η x‖ ^ 2 ≤ K_grad ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_gradient_caccioppoliSpatialCutoff_le hr₁ hr₁₂ x) 2
          calc (max (v s x - k) 0) ^ 2 * (ζ s) ^ 2 * ‖∇ η x‖ ^ 2
              ≤ (max (v s x - k) 0) ^ 2 * 1 * K_grad ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hζ2 (sq_nonneg _)) hηg2 (sq_nonneg _)
                  (mul_nonneg (sq_nonneg _) zero_le_one)
            _ = K_grad ^ 2 * (max (v s x - k) 0) ^ 2 := by ring
        · rw [indicator_of_notMem hx, hηg0_out x hx, smul_zero, norm_zero, zero_pow two_ne_zero,
            mul_zero]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (if k < v s x then (ζ s * η x) • ∇ (v s) x else 0)
          ((max (v s x - k) 0 * ζ s) • ∇ η x)) 2
      have h2 : (‖if k < v s x then (ζ s * η x) • ∇ (v s) x else 0‖ -
          ‖(max (v s x - k) 0 * ζ s) • ∇ η x‖) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [ha, hb_term, h1, h2]
  have hDw_int : Integrable (fun z : ℝ × E ↦
      ‖(if k < v z.1 z.2 then (ζ z.1 * η z.2) • ∇ (v z.1) z.2 else 0) +
        (max (v z.1 z.2 - k) 0 * ζ z.1) • ∇ η z.2‖ ^ 2) (ν_I.prod μ_B) := by
    have hmv : AEStronglyMeasurable (fun z : ℝ × E ↦ v z.1 z.2) (ν_I.prod μ_B) := by
      rw [hμQ_eq]
      exact (hv.1.mono (Set.prod_mono hsub_0 subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_ball)
    have ht1_m : AEStronglyMeasurable (fun z : ℝ × E ↦ (ζ z.1 * η z.2) • ∇ (v z.1) z.2)
        (ν_I.prod μ_B) := by
      rw [hμQ_eq]
      have hc1 : ContinuousOn (fun z : ℝ × E ↦ ζ z.1 * η z.2) (Ioo t_a t_b ×ˢ ball 0 R) :=
        ((hζ_cont.comp continuous_fst).mul
          ((contDiff_caccioppoliSpatialCutoff _ _).continuous.comp continuous_snd)).continuousOn
      exact (hc1.smul (hv.2.2.1.mono (Set.prod_mono hsub_0 subset_rfl))).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_ball)
    have ht1_ind : AEStronglyMeasurable
        (fun z : ℝ × E ↦ if k < v z.1 z.2 then (ζ z.1 * η z.2) • ∇ (v z.1) z.2 else 0)
        (ν_I.prod μ_B) :=
      (ht1_m.indicator₀ (nullMeasurableSet_lt (aemeasurable_const (b := k))
        hmv.aemeasurable)).congr
        (Eventually.of_forall fun z ↦ by by_cases h : k < v z.1 z.2 <;> simp [h])
    have hηg_c : Continuous (∇ η) :=
      ((contDiff_caccioppoliSpatialCutoff (N := N) r₁ r₂).of_le
        (by simp)).continuous_gradient one_ne_zero
    have ht2_m : AEStronglyMeasurable
        (fun z : ℝ × E ↦ (max (v z.1 z.2 - k) 0 * ζ z.1) • ∇ η z.2) (ν_I.prod μ_B) := by
      rw [hμQ_eq]
      have hc1 : ContinuousOn (fun z : ℝ × E ↦ max (v z.1 z.2 - k) 0 * ζ z.1)
          (Ioo t_a t_b ×ˢ ball 0 R) :=
        ((continuous_id.max continuous_const).comp_continuousOn
          ((hv.1.mono (Set.prod_mono hsub_0 subset_rfl)).sub continuousOn_const)).mul
          (hζ_cont.comp continuous_fst).continuousOn
      exact (hc1.smul (hηg_c.comp continuous_snd).continuousOn).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_ball)
    refine ((hE_int.const_mul 2).add (hS_int.const_mul (2 * K_grad ^ 2))).mono'
      ((ht1_ind.add ht2_m).norm.pow 2) ?_
    rw [hμQ_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
      with ⟨s, x⟩ ⟨hs, hx⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt s hs x hx
  have hle := integral_mono_ae hDw_int
    ((hE_int.const_mul 2).add (hS_int.const_mul (2 * K_grad ^ 2)))
    (by
      rw [hμQ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
        with ⟨s, x⟩ ⟨hs, hx⟩
      exact hpt s hs x hx)
  simp only [Pi.add_apply] at hle
  rw [integral_prod _ hDw_int,
    integral_add (hE_int.const_mul 2) (hS_int.const_mul (2 * K_grad ^ 2)),
    integral_const_mul, integral_const_mul, integral_prod _ hE_int,
    integral_prod _ hS_int] at hle
  exact hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS_le (by positivity)))

/-- Restrict an iterated gradient integral with cutoff `ζ * η` from `Ioo t_a t_b × B_R` to the
inner cylinder `Ioo t_a' t_b × B_{r₁}` where `ζ = 1` and `η = 1`. -/
lemma setIntegral_inner_grad_le_cutoff {N : ℕ} {R k r₁ r₂ t_a t_a' t_b : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (ht_a : 0 < t_a) (ht_a' : t_a < t_a') :
    ∫ s in Ioo t_a' t_b, ∫ x in ball 0 r₁, (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) ≤
    ∫ s in Ioo t_a t_b, ∫ x in ball 0 R,
      (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) *
        (caccioppoliTimeCutoff t_a t_a' s * caccioppoliSpatialCutoff r₁ r₂ x) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin N)
  let η : E → ℝ := caccioppoliSpatialCutoff r₁ r₂
  let ζ : ℝ → ℝ := caccioppoliTimeCutoff t_a t_a'
  have hE_int := integrable_grad_trunc_cutoff (k := k) (t_b := t_b) hv hr₁ hr₁₂ hr₂R ht_a
    (contDiff_caccioppoliTimeCutoff t_a t_a').continuous (caccioppoliTimeCutoff_mem_Icc t_a t_a')
  have hsub_t : Ioo t_a' t_b ⊆ Ioo t_a t_b := Ioo_subset_Ioo_left ht_a'.le
  have hslice_int : ∀ᵐ s ∂volume.restrict (Ioo t_a' t_b),
      IntegrableOn (fun x ↦ (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2)
        (ball 0 R) volume := by
    have hsub_int :=
      hE_int.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl) le_rfl)
    exact ((integrable_prod_iff hsub_int.aestronglyMeasurable).mp hsub_int).1
  have hsub_B : IntegrableOn (fun s ↦ ∫ x in ball 0 r₁,
      (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0)) (Ioo t_a' t_b) volume := by
    have hsub_int : Integrable (fun z : ℝ × E ↦
        (if k < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0))
        ((volume.restrict (Ioo t_a' t_b)).prod (volume.restrict (ball 0 r₁))) := by
      have hsub1 := hE_int.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl)
        (Measure.restrict_mono (ball_subset_ball (hr₁₂.le.trans hr₂R.le)) le_rfl))
      refine hsub1.congr ?_
      have hEqM : (volume.restrict (Ioo t_a' t_b)).prod (volume.restrict (ball (0 : E) r₁)) =
          volume.restrict (Ioo t_a' t_b ×ˢ ball 0 r₁) := by
        change (volume.restrict (Ioo t_a' t_b)).prod (volume.restrict (ball 0 r₁)) =
          (volume.prod volume).restrict (Ioo t_a' t_b ×ˢ ball 0 r₁)
        exact Measure.prod_restrict _ _
      rw [hEqM]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
        with ⟨s, x⟩ ⟨hs, hx⟩
      rw [caccioppoliTimeCutoff_eq_one ht_a' hs.1.le,
        caccioppoliSpatialCutoff_eq_one hr₁ hr₁₂ (mem_ball_zero_iff.mp hx).le,
        one_mul, one_pow, mul_one]
    exact hsub_int.integral_prod_left
  have h1 : ∫ s in Ioo t_a' t_b, ∫ x in ball 0 r₁, (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) ≤
      ∫ s in Ioo t_a' t_b, ∫ x in ball 0 R,
        (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2 := by
    refine integral_mono_ae hsub_B
      (hE_int.integral_prod_left.mono_measure (Measure.restrict_mono hsub_t le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hslice_int] with s hs hsi
    have hζ1 : ζ s = 1 := caccioppoliTimeCutoff_eq_one ht_a' hs.1.le
    simp only [hζ1, one_mul] at hsi ⊢
    exact setIntegral_ball_le_cutoff hr₁ hr₁₂ hr₂R (fun _ _ ↦ by split_ifs <;> positivity) hsi
  have h2 : ∫ s in Ioo t_a' t_b, ∫ x in ball 0 R,
      (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2 ≤
      ∫ s in Ioo t_a t_b, ∫ x in ball 0 R,
        (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2 :=
    setIntegral_mono_set hE_int.integral_prod_left
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦
        mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _))
      (Eventually.of_forall hsub_t)
  exact h1.trans h2

/-- Restrict a spatial slice integral with cutoff `ζ * η` to `ball 0 r₁` when `t_a' ≤ t`. -/
lemma setIntegral_inner_slice_le_cutoff {N : ℕ} {R k r₁ r₂ t_a t_a' t : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (ht_a : 0 < t_a)
    (ht_a' : t_a < t_a') (ht : t_a' ≤ t) :
    ∫ x in ball 0 r₁, (max (v t x - k) 0) ^ 2 ≤
    ∫ x in ball 0 R,
      (max (v t x - k) 0 * (caccioppoliTimeCutoff t_a t_a' t * caccioppoliSpatialCutoff r₁ r₂ x)) ^
        2 := by
  let E := EuclideanSpace ℝ (Fin N)
  let η : E → ℝ := caccioppoliSpatialCutoff r₁ r₂
  have hζ1 : caccioppoliTimeCutoff t_a t_a' t = 1 := caccioppoliTimeCutoff_eq_one ht_a' ht
  have hη0_out : ∀ x ∉ closedBall (0 : E) r₂, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦
      hx (tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂ h)
  have hhint : IntegrableOn (fun x ↦ (max (v t x - k) 0) ^ 2 * (η x) ^ 2) (ball 0 R) volume :=
    integrableOn_ball_of_supp_closedBall hr₂R
      ((((continuous_id.max continuous_const).comp_continuousOn
        (((hv.2.1 t (by linarith)).continuousOn.mono
          (closedBall_subset_ball hr₂R)).sub continuousOn_const)).pow 2).mul
        ((contDiff_caccioppoliSpatialCutoff _ _).continuous.continuousOn.pow 2))
      fun x hx ↦ by simp [hη0_out x hx]
  have hlow := setIntegral_ball_le_cutoff hr₁ hr₁₂ hr₂R (fun _ _ ↦ sq_nonneg _) hhint
  refine hlow.trans_eq (setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_)
  rw [hζ1, one_mul, mul_pow]

/-- Uniform bound on the cutoff + drift Caccioppoli RHS term over `Ioo t_a t` (`t ≤ t_b`). -/
lemma caccioppoli_cutoff_drift_term_le {N : ℕ} {R μ₁ k r₁ r₂ t_a t_a' t_b t : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R)
    (ht_a : 0 < t_a) (ht_a' : t_a < t_a') (ht_le : t ≤ t_b)
    {dom : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {M_dom : ℝ}
    (hdom_int : Integrable (Function.uncurry dom)
      ((volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R))))
    (hdom_pt : ∀ s ∈ Ioo t_a t_b, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂).indicator
        (fun y ↦ (max (v s y - k) 0) ^ 2) x ≤ dom s x)
    (hdom_le : ∫ s in Ioo t_a t_b, ∫ x in ball 0 R, dom s x ≤ M_dom) :
    let η := caccioppoliSpatialCutoff (N := N) r₁ r₂
    let ζ := caccioppoliTimeCutoff t_a t_a'
    let K_grad := caccioppoliCutoffConst / (r₂ - r₁)
    let K_time := caccioppoliCutoffConst / (t_a' - t_a)
    ∫ s in Ioo t_a t, ∫ x in ball 0 R,
      (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
        2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2 ≤
    (8 * K_grad ^ 2 + K_time + 2 * μ₁ ^ 2) * M_dom := by
  intro η ζ K_grad K_time
  let E := EuclideanSpace ℝ (Fin N)
  let μ_B : Measure E := (volume : Measure E).restrict (ball 0 R)
  let ν_I : Measure ℝ := (volume : Measure ℝ).restrict (Ioo t_a t_b)
  have hsub_0 : Ioo t_a t_b ⊆ Ioi 0 := fun s hs ↦ lt_trans ht_a hs.1
  have hK_sub : Icc t_a t_b ×ˢ closedBall (0 : E) r₂ ⊆ Ioi 0 ×ˢ ball 0 R :=
    Set.prod_mono (fun s hs ↦ lt_of_lt_of_le ht_a hs.1) (closedBall_subset_ball hr₂R)
  have hμQ_eq : ν_I.prod μ_B = (volume : Measure (ℝ × E)).restrict (Ioo t_a t_b ×ˢ ball 0 R) := by
    change (volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R)) =
      (volume.prod volume).restrict (Ioo t_a t_b ×ˢ ball 0 R)
    exact Measure.prod_restrict _ _
  have hη0_out : ∀ x ∉ closedBall (0 : E) r₂, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦
      hx (tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂ h)
  have hηg0_out : ∀ x ∉ closedBall (0 : E) r₂, ∇ η x = 0 := fun x hx ↦
    TauCeti.gradient_of_notMem_tsupport fun h ↦
      hx (tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂ h)
  have hK_grad_nn : 0 ≤ K_grad := div_nonneg caccioppoliCutoffConst_pos.le (sub_pos.mpr hr₁₂).le
  have hK_time_nn : 0 ≤ K_time := div_nonneg caccioppoliCutoffConst_pos.le (sub_pos.mpr ht_a').le
  have hC_nn : 0 ≤ 8 * K_grad ^ 2 + K_time + 2 * μ₁ ^ 2 := by positivity
  have hpt : ∀ s ∈ Ioo t_a t_b, ∀ x ∈ ball (0 : E) R,
      (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
        2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2 ≤
      (8 * K_grad ^ 2 + K_time + 2 * μ₁ ^ 2) * dom s x := fun s hs x hxB ↦ by
    have hdom_x := hdom_pt s hs x hxB
    by_cases hx : x ∈ closedBall (0 : E) r₂
    · rw [indicator_of_mem hx] at hdom_x
      have hζI := caccioppoliTimeCutoff_mem_Icc t_a t_a' s
      have hηI := caccioppoliSpatialCutoff_mem_Icc r₁ r₂ x
      have hζ2 : (ζ s) ^ 2 ≤ 1 := by nlinarith [hζI.1, hζI.2]
      have hη2 : (η x) ^ 2 ≤ 1 := by nlinarith [hηI.1, hηI.2]
      have hφ2 : (ζ s * η x) ^ 2 ≤ 1 := by
        rw [mul_pow]; nlinarith [sq_nonneg (ζ s), sq_nonneg (η x)]
      have hηg2 : ‖∇ η x‖ ^ 2 ≤ K_grad ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_caccioppoliSpatialCutoff_le hr₁ hr₁₂ x) 2
      have hdt : |deriv ζ s| ≤ K_time := abs_deriv_caccioppoliTimeCutoff_le ht_a' s
      have h1 : 8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 ≤ 8 * K_grad ^ 2 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hηg2 (by norm_num)) hζ2 (sq_nonneg _)
          (by positivity)).trans_eq (mul_one _)
      have h2 : |deriv ζ s| * ζ s * (η x) ^ 2 ≤ K_time :=
        (mul_le_mul (mul_le_mul hdt hζI.2 hζI.1 hK_time_nn) hη2 (sq_nonneg _)
          (mul_nonneg hK_time_nn zero_le_one)).trans_eq (by ring)
      have h3 : 2 * μ₁ ^ 2 * (ζ s * η x) ^ 2 ≤ 2 * μ₁ ^ 2 :=
        (mul_le_mul_of_nonneg_left hφ2 (by positivity)).trans_eq (mul_one _)
      exact mul_le_mul (by linarith) hdom_x (sq_nonneg _) hC_nn
    · rw [indicator_of_notMem hx] at hdom_x
      simp only [hη0_out x hx, hηg0_out x hx, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
        zero_mul]
      exact mul_nonneg hC_nn hdom_x
  have hζ_cd := contDiff_caccioppoliTimeCutoff t_a t_a'
  have hη_cd := contDiff_caccioppoliSpatialCutoff (N := N) r₁ r₂
  have hζ'_c : Continuous (deriv ζ) :=
    ((hζ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv' (n := 1)).continuous
  have hηg_c : Continuous (∇ η) :=
    (hη_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_gradient one_ne_zero
  have hcoeff_c : Continuous (fun z : ℝ × E ↦
      8 * ‖∇ η z.2‖ ^ 2 * (ζ z.1) ^ 2 + |deriv ζ z.1| * ζ z.1 * (η z.2) ^ 2 +
        2 * μ₁ ^ 2 * (ζ z.1 * η z.2) ^ 2) :=
    (((continuous_const.mul ((hηg_c.comp continuous_snd).norm.pow 2)).mul
        ((hζ_cd.continuous.comp continuous_fst).pow 2)).add
      (((hζ'_c.comp continuous_fst).abs.mul (hζ_cd.continuous.comp continuous_fst)).mul
        ((hη_cd.continuous.comp continuous_snd).pow 2))).add
      (continuous_const.mul (((hζ_cd.continuous.comp continuous_fst).mul
        (hη_cd.continuous.comp continuous_snd)).pow 2))
  have hA_int : Integrable (fun z : ℝ × E ↦
      (8 * ‖∇ η z.2‖ ^ 2 * (ζ z.1) ^ 2 + |deriv ζ z.1| * ζ z.1 * (η z.2) ^ 2 +
        2 * μ₁ ^ 2 * (ζ z.1 * η z.2) ^ 2) * (max (v z.1 z.2 - k) 0) ^ 2) (ν_I.prod μ_B) :=
    integrable_prod_of_supp_closedBall
      (hcoeff_c.continuousOn.mul (((continuous_id.max continuous_const).comp_continuousOn
        ((hv.1.mono (Set.prod_mono hsub_0 subset_rfl)).sub continuousOn_const)).pow 2))
      (hcoeff_c.continuousOn.mul (((continuous_id.max continuous_const).comp_continuousOn
        ((hv.1.mono hK_sub).sub continuousOn_const)).pow 2))
      fun _ x hx ↦ by simp [hη0_out x hx, hηg0_out x hx]
  have hmono_t : ∫ s in Ioo t_a t, ∫ x in ball 0 R,
      (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
        2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2 ≤
      ∫ s in Ioo t_a t_b, ∫ x in ball 0 R,
      (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
        2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2 :=
    setIntegral_mono_set hA_int.integral_prod_left
      (Eventually.of_forall fun s ↦ setIntegral_nonneg measurableSet_ball fun x _ ↦
        mul_nonneg (by have := (caccioppoliTimeCutoff_mem_Icc t_a t_a' s).1; positivity)
          (sq_nonneg _))
      (Eventually.of_forall (Ioo_subset_Ioo_right ht_le))
  have hle_full := integral_mono_ae hA_int
    (hdom_int.const_mul (8 * K_grad ^ 2 + K_time + 2 * μ₁ ^ 2))
    (by
      rw [hμQ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
        with ⟨s, x⟩ ⟨hs, hx⟩
      exact hpt s hs x hx)
  rw [integral_prod _ hA_int, integral_const_mul, integral_prod _ hdom_int] at hle_full
  exact hmono_t.trans (hle_full.trans (mul_le_mul_of_nonneg_left hdom_le hC_nn))

end EnergyHelpers

/-! ### Step 1: Base energy bound from `L^2` via small-time absorption -/

section BaseEnergy

/-- **Base energy estimate from `L^2`**: Choose `τ₀ ∈ (0, min (τ/2) 1]` so that the forcing term
`g * (v_0 φ)²` absorbs into the left-hand side of Caccioppoli at level `k = 0`, yielding a uniform
bound `C_init > 0` on the base truncated energy over `(t₀ - τ₀ / 2, t₀) × B_{3R/4}`. -/
lemma base_energy_from_L2 {N : ℕ} {R τ β' μ₁ μ₂ μ₃ : ℝ}
    {p_α p_β α₁ β₁ q_s r_s : ℝ≥0∞}
    [ENNReal.HolderConjugate p_α α₁] [ENNReal.HolderConjugate p_β β₁]
    (hR : 0 < R) (hτ : 0 < τ) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃)
    (hβ₁0 : β₁ ≠ 0) (hα_eq : ENNReal.ofReal 2 * α₁ = q_s) (hβ_le : ENNReal.ofReal 2 * β₁ ≤ r_s)
    (hκ_pos : 0 < 2 * (((ENNReal.ofReal 2 * β₁)⁻¹).toReal - (r_s⁻¹).toReal))
    (hqs_pair : IsParabolicSobolevPair (finrank ℝ (EuclideanSpace ℝ (Fin N))) q_s r_s) :
    let E := EuclideanSpace ℝ (Fin N)
    ∃ τ₀ C_init : ℝ, 0 < τ₀ ∧ τ₀ ≤ min (τ / 2) 1 ∧ 0 < C_init ∧
      ∀ (b : ℝ → E → E) (H g v : ℝ → E → ℝ),
        IsClassicalParabolicDriftSolOn R b H v →
        (∀ t > 0, ∀ x ∈ ball 0 R, ‖b t x‖ ≤ μ₁) →
        (∀ t > 0, ∀ x ∈ ball 0 R, |H t x| ≤ g t x * (|v t x| + 1)) →
        (∀ t > 0, ∀ x ∈ ball 0 R, 0 ≤ g t x) →
        AEStronglyMeasurable (Function.uncurry g)
          ((volume.restrict (Ioi 0)).prod (volume.restrict (ball 0 R))) →
        (∀ t > 0, eMixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β
          (volume.restrict (ball 0 R)) (volume.restrict (Ioo t (t + 1))) ≤
          ENNReal.ofReal (μ₂ ^ (1 / β'))) →
        (∀ t > 0, eLpNorm (Function.uncurry v) 2
          ((volume.restrict (Ioo t (t + 1))).prod (volume.restrict (ball 0 R))) ≤
          ENNReal.ofReal (Real.sqrt μ₃)) →
        ∀ t₀ > τ,
          (∀ t ∈ Ioo (t₀ - τ₀ / 2) t₀,
            ∫ x in ball 0 (3 * R / 4), (max (v t x) 0) ^ 2 ≤ C_init) ∧
          ∫ s in Ioo (t₀ - τ₀ / 2) t₀, ∫ x in ball 0 (3 * R / 4),
            (if 0 < v s x then ‖∇ (v s) x‖ ^ 2 else 0) ≤ C_init := by
  intro E
  let C_GN : ℝ := parabolicSobolevConst (volume : Measure E) q_s hqs_pair.isDirichletGNExponent.1
  let κ : ℝ := 2 * (((ENNReal.ofReal 2 * β₁)⁻¹).toReal - (r_s⁻¹).toReal)
  have hC_GN_pos : 0 < C_GN := parabolicSobolevConst_pos _
  set M_g : ℝ := μ₂ ^ (1 / β')
  have hMg_nn : 0 ≤ M_g := Real.rpow_nonneg hμ₂ _
  set A_abs : ℝ := 128 * M_g * C_GN ^ 2 + 1
  have hA_abs_pos : 0 < A_abs := by positivity
  set τ₀ : ℝ := min (min (τ / 2) 1) ((1 / (2 * A_abs)) ^ (1 / κ))
  have hτ₀_pos : 0 < τ₀ := lt_min (lt_min (by positivity) one_pos)
    (Real.rpow_pos_of_pos (by positivity) _)
  have hτ₀_le_min : τ₀ ≤ min (τ / 2) 1 := min_le_left _ _
  have hτ₀_le_one : τ₀ ≤ 1 := hτ₀_le_min.trans (min_le_right _ _)
  have hτ₀_le_half : τ₀ ≤ τ / 2 := hτ₀_le_min.trans (min_le_left _ _)
  have hτ₀_abs : 128 * M_g * C_GN ^ 2 * τ₀ ^ κ ≤ 1 / 2 := by
    have h2 : τ₀ ^ κ ≤ ((1 / (2 * A_abs)) ^ (1 / κ)) ^ κ :=
      Real.rpow_le_rpow hτ₀_pos.le (min_le_right _ _) hκ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ_pos.ne', Real.rpow_one] at h2
    calc 128 * M_g * C_GN ^ 2 * τ₀ ^ κ
        ≤ A_abs * (1 / (2 * A_abs)) := mul_le_mul (by dsimp [A_abs]; linarith) h2
          (Real.rpow_nonneg hτ₀_pos.le _) hA_abs_pos.le
      _ = 1 / 2 := by field_simp [hA_abs_pos.ne']
  set K_grad : ℝ := caccioppoliCutoffConst / (7 * R / 8 - 3 * R / 4)
  set K_time : ℝ := caccioppoliCutoffConst / (τ₀ / 2)
  set K_coeff : ℝ := 4 * (8 * K_grad ^ 2 + K_time + 2 * μ₁ ^ 2) + K_grad ^ 2
  set K_g1 : ℝ := 4 * M_g * ((volume (ball (0 : E) R)).toReal ^ (α₁⁻¹).toReal * τ₀ ^ (β₁⁻¹).toReal)
  set C_init : ℝ := 4 * (K_coeff * μ₃ + K_g1) + 1
  have hK_grad_nn : 0 ≤ K_grad := div_nonneg caccioppoliCutoffConst_pos.le (by linarith)
  have hK_time_nn : 0 ≤ K_time := div_nonneg caccioppoliCutoffConst_pos.le (by positivity)
  have hK_coeff_nn : 0 ≤ K_coeff := by dsimp [K_coeff]; positivity
  have hK_g1_nn : 0 ≤ K_g1 := mul_nonneg (mul_nonneg (by norm_num) hMg_nn)
    (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hτ₀_pos.le _))
  have hC_init_pos : 0 < C_init := by dsimp [C_init]; linarith [mul_nonneg hK_coeff_nn hμ₃]
  refine ⟨τ₀, C_init, hτ₀_pos, hτ₀_le_min, hC_init_pos,
    fun b H g v hv hb hH hg_nn hg_meas hg_bd hv_L2 t₀ ht₀ ↦ ?_⟩
  set t_a : ℝ := t₀ - τ₀
  set t_a' : ℝ := t₀ - τ₀ / 2
  have ht_a_pos : 0 < t_a := by dsimp [t_a]; linarith
  have ht_a'_lt : t_a < t_a' := by dsimp [t_a, t_a']; linarith
  have ht_b_ge : t_a' ≤ t₀ := by dsimp [t_a']; linarith
  have ht_len : t₀ - t_a = τ₀ := by dsimp [t_a]; ring
  have hr₁ : 0 < 3 * R / 4 := by positivity
  have hr₁₂ : 3 * R / 4 < 7 * R / 8 := by linarith
  have hr₂R : 7 * R / 8 < R := by linarith
  let η : E → ℝ := caccioppoliSpatialCutoff (3 * R / 4) (7 * R / 8)
  let ζ : ℝ → ℝ := caccioppoliTimeCutoff t_a t_a'
  let μ_B : Measure E := (volume : Measure E).restrict (ball 0 R)
  let ν_I : Measure ℝ := (volume : Measure ℝ).restrict (Ioo t_a t₀)
  have hsub_I : Ioo t_a t₀ ⊆ Ioo t_a (t_a + 1) := Ioo_subset_Ioo_right (by dsimp [t_a]; linarith)
  have hsub_0 : Ioo t_a t₀ ⊆ Ioi 0 := fun s hs ↦ lt_trans ht_a_pos hs.1
  have hμQ_eq : ν_I.prod μ_B = (volume : Measure (ℝ × E)).restrict (Ioo t_a t₀ ×ˢ ball 0 R) := by
    change (volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball 0 R)) =
      (volume.prod volume).restrict (Ioo t_a t₀ ×ˢ ball 0 R)
    exact Measure.prod_restrict _ _
  have hg_meas_I : AEStronglyMeasurable (fun z : E × ℝ ↦ g z.2 z.1) (μ_B.prod ν_I) :=
    (hg_meas.mono_measure
      (Measure.prod_mono (Measure.restrict_mono hsub_0 le_rfl) le_rfl)).prod_swap
  have hg_emix_I : eMixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I ≤
      ENNReal.ofReal M_g :=
    (eMixedLpNorm_mono_measure hg_meas_I le_rfl (Measure.restrict_mono hsub_I le_rfl)
      p_α p_β).trans (hg_bd t_a ht_a_pos)
  have hg_mem_I : MemMixedLp (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I :=
    ⟨hg_meas_I, hg_emix_I.trans_lt ENNReal.ofReal_lt_top⟩
  have hg_norm_I : mixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I ≤ M_g := by
    rw [mixedLpNorm_def]
    simpa [ENNReal.toReal_ofReal hMg_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_emix_I
  have hg_l1 := integrable_and_integral_g_le (p_α := p_α) (p_β := p_β) (α₁ := α₁) (β₁ := β₁)
    (by linarith : t_a ≤ t₀) hg_mem_I (fun s hs x hx ↦ hg_nn s (lt_trans ht_a_pos hs.1) x hx)
  have hg_forc_int := integrableOn_forcing_truncation (t_a' := t_a') hv le_rfl hr₁ hr₁₂ hr₂R
    ht_a_pos hg_l1.1
  have hv_sq_I : Integrable (fun z : ℝ × E ↦ (v z.1 z.2) ^ 2) (ν_I.prod μ_B) ∧
      ∫ s in Ioo t_a t₀, ∫ x in ball 0 R, (v s x) ^ 2 ≤ μ₃ := by
    have hv_meas_I : AEStronglyMeasurable (Function.uncurry v) (ν_I.prod μ_B) := by
      rw [hμQ_eq]
      exact (hv.1.mono (Set.prod_mono hsub_0 subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_ball)
    have hv_e2 :
        eLpNorm (Function.uncurry v) 2 (ν_I.prod μ_B) ≤ ENNReal.ofReal (Real.sqrt μ₃) :=
      (eLpNorm_mono_measure _
        (Measure.prod_mono (Measure.restrict_mono hsub_I le_rfl) le_rfl)).trans
        (hv_L2 t_a ht_a_pos)
    obtain ⟨hint, hle⟩ := integrable_sq_and_integral_sq_le_of_eLpNorm_two hv_meas_I hμ₃ hv_e2
    exact ⟨hint, by rwa [integral_prod _ hint] at hle⟩
  let f_sup : ℝ → ℝ := fun t ↦ ∫ x in ball 0 R, (max (v t x - 0) 0 * (ζ t * η x)) ^ 2
  let E_grad : ℝ := ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
    (if 0 < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2
  have hE_grad_nn : 0 ≤ E_grad := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    setIntegral_nonneg measurableSet_ball fun _ _ ↦
      mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)
  have hf_sup_bdd : BddAbove (f_sup '' Icc t_a t₀) :=
    bddAbove_trunc_sup hv le_rfl hr₁ hr₁₂ hr₂R ht_a_pos (caccioppoliTimeCutoff_mem_Icc t_a t_a')
  set E_sup : ℝ := sSup (f_sup '' Icc t_a t₀)
  have hE_sup_ge : ∀ t ∈ Icc t_a t₀, f_sup t ≤ E_sup := fun t ht ↦ le_csSup hf_sup_bdd ⟨t, ht, rfl⟩
  have hE_sup_nn : 0 ≤ E_sup :=
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _).trans
      (hE_sup_ge t_a ⟨le_rfl, by linarith⟩)
  have hS_int : Integrable (fun z : ℝ × E ↦
      (closedBall (0 : E) (7 * R / 8)).indicator (fun y ↦ (max (v z.1 y - 0) 0) ^ 2) z.2)
      (ν_I.prod μ_B) := by
    have hm : AEStronglyMeasurable (fun z : ℝ × E ↦ (max (v z.1 z.2 - 0) 0) ^ 2)
        (ν_I.prod μ_B) := by
      rw [hμQ_eq]
      exact (((continuous_id.max continuous_const).comp_continuousOn
        ((hv.1.mono (Set.prod_mono hsub_0 subset_rfl)).sub continuousOn_const)).pow
        2).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
    refine hv_sq_I.1.mono'
      ((hm.indicator (MeasurableSet.univ.prod measurableSet_closedBall)).congr
        (Eventually.of_forall fun ⟨s, x⟩ ↦ by
          dsimp only
          by_cases hx : x ∈ closedBall (0 : E) (7 * R / 8)
          · rw [indicator_of_mem (show (s, x) ∈ univ ×ˢ closedBall (0 : E) (7 * R / 8)
              from ⟨trivial, hx⟩), indicator_of_mem hx]
          · rw [indicator_of_notMem (show (s, x) ∉ univ ×ˢ closedBall (0 : E) (7 * R / 8)
              from fun h ↦ hx h.2), indicator_of_notMem hx]))
      (Eventually.of_forall fun ⟨s, x⟩ ↦ by
        dsimp only; by_cases hx : x ∈ closedBall (0 : E) (7 * R / 8)
        · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _), sub_zero]
          by_cases h : 0 ≤ v s x
          · rw [max_eq_left h]
          · rw [max_eq_right (le_of_not_ge h), zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [indicator_of_notMem hx, norm_zero]; exact sq_nonneg _)
  have hS_le : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      (closedBall (0 : E) (7 * R / 8)).indicator (fun y ↦ (max (v s y - 0) 0) ^ 2) x ≤ μ₃ := by
    have hle := integral_mono_ae hS_int hv_sq_I.1 (Eventually.of_forall fun ⟨s, x⟩ ↦ by
      dsimp only; by_cases hx : x ∈ closedBall (0 : E) (7 * R / 8)
      · rw [indicator_of_mem hx, sub_zero]
        by_cases h : 0 ≤ v s x
        · rw [max_eq_left h]
        · rw [max_eq_right (le_of_not_ge h), zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [indicator_of_notMem hx]; exact sq_nonneg _)
    rw [integral_prod _ hS_int, integral_prod _ hv_sq_I.1] at hle
    exact hle.trans hv_sq_I.2
  have hDw_grad_bd : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      ‖(if 0 < v s x then (ζ s * η x) • ∇ (v s) x else 0) +
        (max (v s x - 0) 0 * ζ s) • ∇ η x‖ ^ 2 ≤ 2 * E_grad + 2 * K_grad ^ 2 * μ₃ :=
    integral_sq_Dw_le hv hr₁ hr₁₂ hr₂R ht_a_pos
      (contDiff_caccioppoliTimeCutoff t_a t_a').continuous (caccioppoliTimeCutoff_mem_Icc t_a t_a')
      hS_int hS_le
  obtain ⟨hslices, hw_mem, hDw_mem, hv2_le⟩ := hasParabolicW1p0Slices_and_v2_bound hv le_rfl
    hr₁ hr₁₂ hr₂R ht_a_pos (contDiff_caccioppoliTimeCutoff t_a t_a').continuous
    (caccioppoliTimeCutoff_mem_Icc t_a t_a')
    (fun s hs ↦ hE_sup_ge s ⟨hs.1.le, hs.2.le⟩) hDw_grad_bd
  let w : E × ℝ → ℝ := fun z ↦ max (v z.2 z.1 - 0) 0 * (ζ z.2 * η z.1)
  let Dw : E × ℝ → E := fun z ↦
    (if 0 < v z.2 z.1 then (ζ z.2 * η z.1) • ∇ (v z.2) z.1 else 0) +
      (max (v z.2 z.1 - 0) 0 * ζ z.2) • ∇ η z.1
  have hgw2 := integral_mul_rpow_le_mixedLpNorm_parabolicV2Norm (p := 2)
    (p_α := p_α) (p_β := p_β) (α₁ := α₁) (β₁ := β₁) (q := q_s) (r := r_s)
    two_pos (by linarith : t_a ≤ t₀) hβ₁0 hα_eq hβ_le hqs_pair hg_mem_I
    (fun s hs x hx ↦ hg_nn s (lt_trans ht_a_pos hs.1) x hx)
    (fun z ↦ mul_nonneg (le_max_right _ _) (mul_nonneg
      (caccioppoliTimeCutoff_mem_Icc t_a t_a' z.2).1
      (caccioppoliSpatialCutoff_mem_Icc _ _ z.1).1))
    hslices hw_mem hDw_mem
  have hgw2_bound : 8 * ∫ s in Ioo t_a t₀, ∫ x in ball 0 R, g s x * (w (x, s)) ^ 2 ≤
      (1 / 4) * (E_sup + E_grad) + K_grad ^ 2 * μ₃ := by
    have h1 := hgw2.2; simp only [Real.rpow_two, ht_len] at h1
    have hv2_le' : parabolicV2Norm w Dw μ_B ν_I ≤
        Real.sqrt E_sup + Real.sqrt (2 * E_grad + 2 * K_grad ^ 2 * μ₃) := hv2_le
    have hv2_sq : (parabolicV2Norm w Dw μ_B ν_I) ^ 2 ≤
        2 * E_sup + 4 * E_grad + 4 * K_grad ^ 2 * μ₃ := by
      have hsq := pow_le_pow_left₀ (parabolicV2Norm_nonneg _ _ _ _) hv2_le' 2
      have ham : (Real.sqrt E_sup + Real.sqrt (2 * E_grad + 2 * K_grad ^ 2 * μ₃)) ^ 2 ≤
          2 * (Real.sqrt E_sup) ^ 2 + 2 * (Real.sqrt (2 * E_grad + 2 * K_grad ^ 2 * μ₃)) ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt E_sup - Real.sqrt (2 * E_grad + 2 * K_grad ^ 2 * μ₃))]
      rw [Real.sq_sqrt hE_sup_nn, Real.sq_sqrt (by positivity)] at ham
      linarith
    have hcoeff_le : 8 * M_g * τ₀ ^ κ * C_GN ^ 2 ≤ 1 / 32 := by linarith [hτ₀_abs]
    have h2 : 8 * ∫ s in Ioo t_a t₀, ∫ x in ball 0 R, g s x * (w (x, s)) ^ 2 ≤
        8 * M_g * τ₀ ^ κ * C_GN ^ 2 * (2 * E_sup + 4 * E_grad + 4 * K_grad ^ 2 * μ₃) := by
      calc 8 * ∫ s in Ioo t_a t₀, ∫ x in ball 0 R, g s x * (w (x, s)) ^ 2
          ≤ 8 * (mixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I * τ₀ ^ κ *
              (C_GN * parabolicV2Norm w Dw μ_B ν_I) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 8 * (M_g * τ₀ ^ κ * (C_GN ^ 2 * (2 * E_sup + 4 * E_grad + 4 * K_grad ^ 2 * μ₃))) := by
            rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hg_norm_I (Real.rpow_nonneg hτ₀_pos.le _))
              (mul_le_mul_of_nonneg_left hv2_sq (sq_nonneg C_GN)) (by positivity)
              (mul_nonneg hMg_nn (Real.rpow_nonneg hτ₀_pos.le _))
        _ = _ := by ring
    have h3 : (1 / 32) * (2 * E_sup + 4 * E_grad + 4 * K_grad ^ 2 * μ₃) ≤
        (1 / 4) * (E_sup + E_grad) + K_grad ^ 2 * μ₃ := by
      have : 0 ≤ K_grad ^ 2 * μ₃ := mul_nonneg (sq_nonneg _) hμ₃; linarith
    exact h2.trans ((mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans h3)
  have hRHS_bound : ∀ t ∈ Icc t_a t₀,
      4 * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
          (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
            2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - 0) 0) ^ 2) +
      4 * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
          g s x * (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2) ≤
      (1 / 4) * (E_sup + E_grad) + K_coeff * μ₃ + K_g1 := by
    intro t ht
    have hA : 4 * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
        (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
          2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - 0) 0) ^ 2) ≤
        4 * (8 * K_grad ^ 2 + K_time + 2 * μ₁ ^ 2) * μ₃ := by
      have hcut := caccioppoli_cutoff_drift_term_le (μ₁ := μ₁) (k := 0)
        (dom := fun s x ↦ (v s x) ^ 2) hv hr₁ hr₁₂ hr₂R ht_a_pos ht_a'_lt ht.2 hv_sq_I.1
        (fun s _ x _ ↦ by
          by_cases hx : x ∈ closedBall (0 : E) (7 * R / 8)
          · rw [indicator_of_mem hx, sub_zero]
            by_cases h : 0 ≤ v s x
            · rw [max_eq_left h]
            · rw [max_eq_right (le_of_not_ge h), zero_pow two_ne_zero]; exact sq_nonneg _
          · rw [indicator_of_notMem hx]; exact sq_nonneg _)
        hv_sq_I.2
      have hkt : caccioppoliCutoffConst / (t_a' - t_a) = K_time := by
        dsimp [K_time, t_a, t_a']; ring_nf
      rw [hkt] at hcut
      linarith
    have hB : 4 * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
        g s x * (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2) ≤
        (1 / 4) * (E_sup + E_grad) + K_grad ^ 2 * μ₃ + K_g1 := by
      have hforc_prod : Integrable (fun z : ℝ × E ↦
          g z.1 z.2 * (|v z.1 z.2| + 1) * max (v z.1 z.2 - 0) 0 * (ζ z.1 * η z.2) ^ 2)
          (ν_I.prod μ_B) := by rwa [hμQ_eq]
      have hmono_t : ∫ s in Ioo t_a t, ∫ x in ball 0 R,
          g s x * (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2 ≤
          ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
          g s x * (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2 := by
        refine setIntegral_mono_set hforc_prod.integral_prod_left ?_
          (Eventually.of_forall (Ioo_subset_Ioo_right ht.2))
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact setIntegral_nonneg measurableSet_ball fun x hx ↦
          mul_nonneg (mul_nonneg (mul_nonneg (hg_nn s (lt_trans ht_a_pos hs.1) x hx)
            (by positivity)) (le_max_right _ _)) (sq_nonneg _)
      have hptB : ∀ s ∈ Ioo t_a t₀, ∀ x ∈ ball (0 : E) R,
          g s x * (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2 ≤
            2 * (g s x * (w (x, s)) ^ 2) + g s x := fun s hs x hx ↦ by
        have hgs := hg_nn s (lt_trans ht_a_pos hs.1) x hx
        have hφ2 : (ζ s * η x) ^ 2 ≤ 1 := by
          have ha := caccioppoliTimeCutoff_mem_Icc t_a t_a' s
          have hb := caccioppoliSpatialCutoff_mem_Icc (3 * R / 4) (7 * R / 8) x
          have h1 : 0 ≤ ζ s * η x := mul_nonneg ha.1 hb.1
          have h2 : ζ s * η x ≤ 1 := (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (mul_one _)
          exact (pow_le_pow_left₀ h1 h2 2).trans_eq (one_pow 2)
        have hscalar : (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2 ≤
            2 * (w (x, s)) ^ 2 + 1 := by
          dsimp only [w]; rw [sub_zero]
          by_cases hv0 : 0 ≤ v s x
          · rw [abs_of_nonneg hv0, max_eq_left hv0]
            have h1 : (v s x + 1) * v s x ≤ 2 * (v s x) ^ 2 + 1 := by
              have : 0 ≤ (v s x - 1) ^ 2 := sq_nonneg _; linarith
            calc (v s x + 1) * v s x * (ζ s * η x) ^ 2
                ≤ (2 * (v s x) ^ 2 + 1) * (ζ s * η x) ^ 2 :=
                  mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              _ = 2 * (v s x * (ζ s * η x)) ^ 2 + (ζ s * η x) ^ 2 := by ring
              _ ≤ 2 * (v s x * (ζ s * η x)) ^ 2 + 1 := add_le_add le_rfl hφ2
          · rw [max_eq_right (le_of_not_ge hv0)]; norm_num
        calc g s x * (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2
            = g s x * ((|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2) := by ring
          _ ≤ g s x * (2 * (w (x, s)) ^ 2 + 1) := mul_le_mul_of_nonneg_left hscalar hgs
          _ = 2 * (g s x * (w (x, s)) ^ 2) + g s x := by ring
      have hle_full := integral_mono_ae hforc_prod ((hgw2.1.const_mul 2).add hg_l1.1)
        (by
          rw [hμQ_eq]
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
            with ⟨s, x⟩ ⟨hs, hx⟩
          simpa only [Pi.add_apply, Real.rpow_two] using hptB s hs x hx)
      simp only [Pi.add_apply] at hle_full
      rw [integral_prod _ hforc_prod, integral_add (hgw2.1.const_mul 2) hg_l1.1,
        integral_const_mul, integral_prod _ hgw2.1, integral_prod _ hg_l1.1] at hle_full
      simp only [Real.rpow_two] at hle_full
      have h4g : 4 * ∫ s in Ioo t_a t₀, ∫ x in ball 0 R, g s x ≤ K_g1 := by
        have h1 := hg_l1.2; rw [ht_len] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_right hg_norm_I
          (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hτ₀_pos.le _)))
        dsimp [K_g1]; linarith
      have hcomb : 4 * ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
          g s x * (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2 ≤
          8 * (∫ s in Ioo t_a t₀, ∫ x in ball 0 R, g s x * (w (x, s)) ^ 2) +
          4 * (∫ s in Ioo t_a t₀, ∫ x in ball 0 R, g s x) := by linarith [hle_full]
      have hmono4 : 4 * ∫ s in Ioo t_a t, ∫ x in ball 0 R,
          g s x * (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2 ≤
          4 * ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
          g s x * (|v s x| + 1) * max (v s x - 0) 0 * (ζ s * η x) ^ 2 :=
        mul_le_mul_of_nonneg_left hmono_t (by norm_num)
      exact hmono4.trans (hcomb.trans (by linarith [hgw2_bound, h4g]))
    dsimp only [K_coeff]; linarith [hA, hB]
  have hcacc := caccioppoli_energy_truncation hv hμ₁ hb hH hg_nn le_rfl hr₁ hr₁₂ hr₂R
    ht_a_pos ht_a'_lt ht_b_ge hg_forc_int
  have hE_sup_le : E_sup ≤ (1 / 4) * (E_sup + E_grad) + K_coeff * μ₃ + K_g1 := by
    refine csSup_le (Set.Nonempty.image f_sup ⟨t_a, ⟨le_rfl, by linarith⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hgrad_nn : 0 ≤ ∫ s in Ioo t_a t, ∫ x in ball 0 R,
        (if 0 < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        setIntegral_nonneg measurableSet_ball fun _ _ ↦
          mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)
    linarith [hcacc t ht, hRHS_bound t ht]
  have hE_grad_le : E_grad ≤ (1 / 4) * (E_sup + E_grad) + K_coeff * μ₃ + K_g1 := by
    have hval_nn : 0 ≤ ∫ x in ball 0 R, (max (v t₀ x - 0) 0 * (ζ t₀ * η x)) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    linarith [hcacc t₀ ⟨by linarith, le_rfl⟩, hRHS_bound t₀ ⟨by linarith, le_rfl⟩]
  have hsum_le : E_sup + E_grad ≤ C_init := by dsimp [C_init]; linarith
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hlow :=
      setIntegral_inner_slice_le_cutoff (k := 0) hv hr₁ hr₁₂ hr₂R ht_a_pos ht_a'_lt ht.1.le
    simp only [sub_zero] at hlow
    have hge := hE_sup_ge t ⟨(lt_trans ht_a'_lt ht.1).le, ht.2.le⟩
    dsimp only [f_sup] at hge; simp only [sub_zero] at hge
    linarith
  · exact (setIntegral_inner_grad_le_cutoff (k := 0) hv hr₁ hr₁₂ hr₂R ht_a_pos ht_a'_lt).trans
      (by linarith)

end BaseEnergy


section DeGiorgiStep

/-- Algebraic Chebyshev bound: on `v > k₂` (`0 ≤ k₁ < k₂`),
`(v - k₂)_+^2 ≤ (k₂ - k₁)^{-2 γ} * (v - k₁)_+^{2 + 2 γ}` for any `γ > 0`. -/
private lemma posPart_sq_le_chebyshev {u k₁ k₂ γ : ℝ} (hdk : 0 < k₂ - k₁) (hγ : 0 < γ) :
    (max (u - k₂) 0) ^ 2 ≤ (k₂ - k₁) ^ (-(2 * γ)) * (max (u - k₁) 0) ^ (2 + 2 * γ) := by
  by_cases hu : k₂ < u
  · have h1 : 0 < u - k₂ := sub_pos.mpr hu
    have h2 : k₂ - k₁ < u - k₁ := by linarith
    have h2pos : 0 < u - k₁ := lt_trans hdk h2
    rw [max_eq_left h1.le, max_eq_left h2pos.le]
    have hpow2 : (1 : ℝ) ≤ ((u - k₁) / (k₂ - k₁)) ^ (2 * γ) :=
      Real.one_le_rpow ((one_le_div hdk).mpr h2.le) (by positivity)
    rw [Real.div_rpow h2pos.le hdk.le, le_div_iff₀ (Real.rpow_pos_of_pos hdk _)] at hpow2
    have hpow3 : 1 ≤ (k₂ - k₁) ^ (-(2 * γ)) * (u - k₁) ^ (2 * γ) := by
      have hmul := mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg hdk.le (-(2 * γ)))
      rwa [one_mul, ← Real.rpow_add hdk, neg_add_cancel, Real.rpow_zero] at hmul
    calc (u - k₂) ^ 2 ≤ (u - k₁) ^ 2 * 1 := by
          rw [mul_one]; exact pow_le_pow_left₀ h1.le (by linarith) 2
      _ ≤ (u - k₁) ^ 2 * ((k₂ - k₁) ^ (-(2 * γ)) * (u - k₁) ^ (2 * γ)) :=
          mul_le_mul_of_nonneg_left hpow3 (sq_nonneg _)
      _ = (k₂ - k₁) ^ (-(2 * γ)) * (u - k₁) ^ (2 + 2 * γ) := by
          rw [← Real.rpow_two (u - k₁), mul_left_comm, ← Real.rpow_add h2pos]
  · rw [max_eq_right (by linarith : u - k₂ ≤ 0), zero_pow two_ne_zero]
    exact mul_nonneg (Real.rpow_nonneg hdk.le _) (Real.rpow_nonneg (le_max_right _ _) _)

/-- Algebraic Chebyshev bound for the linear forcing term: for `k₂ ≥ 1` and `k₁ < k₂`,
`(|u| + 1) * (u - k₂)_+ ≤ 3 * k₂^2 * (k₂ - k₁)^{-(2 + 2 γ)} * (u - k₁)_+^{2 + 2 γ}`. -/
private lemma forcing_le_chebyshev {u k₁ k₂ γ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hdk : 0 < k₂ - k₁) (hγ : 0 < γ) :
    (|u| + 1) * max (u - k₂) 0 ≤
      3 * k₂ ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * γ)) * (max (u - k₁) 0) ^ (2 + 2 * γ) := by
  by_cases hu : k₂ < u
  · have hu_pos : 0 < u := lt_of_lt_of_le (lt_of_lt_of_le one_pos hk₂) hu.le
    have h1 : 0 < u - k₂ := sub_pos.mpr hu
    have h2 : k₂ - k₁ < u - k₁ := by linarith
    have h2pos : 0 < u - k₁ := lt_trans hdk h2
    rw [abs_of_pos hu_pos, max_eq_left h1.le, max_eq_left h2pos.le]
    have hstep1 : (u + 1) * (u - k₂) ≤ 2 * (u - k₂) ^ 2 + k₂ ^ 2 := by
      nlinarith [sq_nonneg (u - k₂ - k₂)]
    have hratio : 1 ≤ (k₂ - k₁) ^ (-(2 + 2 * γ)) * (u - k₁) ^ (2 + 2 * γ) := by
      have hp : (1 : ℝ) ≤ ((u - k₁) / (k₂ - k₁)) ^ (2 + 2 * γ) :=
        Real.one_le_rpow ((one_le_div hdk).mpr h2.le) (by positivity)
      rw [Real.div_rpow h2pos.le hdk.le, le_div_iff₀ (Real.rpow_pos_of_pos hdk _)] at hp
      have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hdk.le (-(2 + 2 * γ)))
      rwa [one_mul, ← Real.rpow_add hdk, neg_add_cancel, Real.rpow_zero] at hmul
    have hterm_a : (u - k₂) ^ 2 ≤
        k₂ ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * γ)) * (u - k₁) ^ (2 + 2 * γ) := by
      have hch := posPart_sq_le_chebyshev (u := u) hdk hγ
      rw [max_eq_left h1.le, max_eq_left h2pos.le] at hch
      have hfac : (k₂ - k₁) ^ (-(2 * γ)) ≤ k₂ ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * γ)) := by
        rw [show (k₂ - k₁) ^ (-(2 * γ)) = (k₂ - k₁) ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * γ)) by
          rw [← Real.rpow_two, ← Real.rpow_add hdk]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdk.le (by linarith) 2)
          (Real.rpow_nonneg hdk.le _)
      exact hch.trans ((mul_le_mul_of_nonneg_right hfac
        (Real.rpow_nonneg h2pos.le _)).trans_eq (by ring))
    have hterm_b : k₂ ^ 2 ≤ k₂ ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * γ)) * (u - k₁) ^ (2 + 2 * γ) :=
      (mul_one (k₂ ^ 2)).symm.le.trans
        ((mul_le_mul_of_nonneg_left hratio (sq_nonneg _)).trans_eq (by ring))
    linarith
  · rw [max_eq_right (by linarith : u - k₂ ≤ 0), mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (Real.rpow_nonneg hdk.le _)) (Real.rpow_nonneg (le_max_right _ _) _)

/-- Power-of-product helper `(C * V)^{2 + 2γ} ≤ (C * A)^{2 + 2γ} * Y^{1 + γ}` for `V ≤ A √Y`. -/
private lemma rpow_mul_v2_le {C V A Y γ : ℝ} (hC : 0 ≤ C) (hV0 : 0 ≤ V)
    (hV : V ≤ A * Real.sqrt Y) (hA : 0 ≤ A) (hY : 0 ≤ Y) (hγ : 0 < γ) :
    (C * V) ^ (2 + 2 * γ) ≤ (C * A) ^ (2 + 2 * γ) * Y ^ (1 + γ) := by
  calc (C * V) ^ (2 + 2 * γ)
      ≤ (C * A * Real.sqrt Y) ^ (2 + 2 * γ) := by
        rw [mul_assoc]
        exact Real.rpow_le_rpow (mul_nonneg hC hV0) (mul_le_mul_of_nonneg_left hV hC)
          (by positivity)
    _ = (C * A) ^ (2 + 2 * γ) * Y ^ (1 + γ) := by
        rw [Real.mul_rpow (mul_nonneg hC hA) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hY]
        congr 2; ring

private lemma step_v2_scalar_le {c Y : ℝ} (j : ℕ) (hY : 0 ≤ Y) :
    Real.sqrt Y + Real.sqrt ((2 + 2 * (c * (2 : ℝ) ^ j) ^ 2) * Y) ≤
      (1 + Real.sqrt (2 + 2 * c ^ 2)) * (2 : ℝ) ^ j * Real.sqrt Y := by
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hsq : (2 + 2 * (c * (2 : ℝ) ^ j) ^ 2) * Y ≤
      (2 + 2 * c ^ 2) * ((2 : ℝ) ^ j) ^ 2 * Y := by
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 := one_le_pow₀ h2j_ge1
    refine mul_le_mul_of_nonneg_right ?_ hY
    rw [mul_pow]; nlinarith [sq_nonneg c]
  have hrt : Real.sqrt ((2 + 2 * (c * (2 : ℝ) ^ j) ^ 2) * Y) ≤
      Real.sqrt (2 + 2 * c ^ 2) * (2 : ℝ) ^ j * Real.sqrt Y := by
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)]
  calc Real.sqrt Y + Real.sqrt ((2 + 2 * (c * (2 : ℝ) ^ j) ^ 2) * Y)
      ≤ (2 : ℝ) ^ j * Real.sqrt Y + Real.sqrt (2 + 2 * c ^ 2) * (2 : ℝ) ^ j * Real.sqrt Y :=
        add_le_add
          ((one_mul (Real.sqrt Y)).symm.le.trans
            (mul_le_mul_of_nonneg_right h2j_ge1 (Real.sqrt_nonneg Y)))
          hrt
    _ = (1 + Real.sqrt (2 + 2 * c ^ 2)) * (2 : ℝ) ^ j * Real.sqrt Y := by ring

private lemma step_cutoff_coeff_le {c₁ c₂ μ₁ : ℝ} (hc₂ : 0 ≤ c₂) (j : ℕ) :
    8 * (c₁ * (2 : ℝ) ^ j) ^ 2 + c₂ * (2 : ℝ) ^ j + 2 * μ₁ ^ 2 ≤
      (8 * c₁ ^ 2 + c₂ + 2 * μ₁ ^ 2) * (2 : ℝ) ^ (2 * j) := by
  have h1_le_sq : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * j) := one_le_pow₀ (by norm_num)
  have h2j_le_sq : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * j) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left j two_pos)
  have hsq : ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (2 * j) := by rw [← pow_mul, mul_comm]
  have ht : c₂ * (2 : ℝ) ^ j ≤ c₂ * (2 : ℝ) ^ (2 * j) := mul_le_mul_of_nonneg_left h2j_le_sq hc₂
  have hm : 2 * μ₁ ^ 2 ≤ 2 * μ₁ ^ 2 * (2 : ℝ) ^ (2 * j) :=
    (mul_one (2 * μ₁ ^ 2)).symm.le.trans (mul_le_mul_of_nonneg_left h1_le_sq (by positivity))
  rw [mul_pow, hsq]; linarith

/-- Midpoint-cutoff `V_2` slice regularity and norm bound on `(t_a, t₀) × B_R` from step-`j`
energy bounds on `(t_a, t₀) × B_{r₂}` when `t₀ - t_a ≤ 1`. -/
private lemma hasParabolicW1p0Slices_step_mid {N : ℕ} {R k_j r_mid r₂ t_a t₀ Y_j : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 1 ≤ N) (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hk : 0 ≤ k_j) (hrmid : 0 < r_mid) (hrmid_r₂ : r_mid < r₂) (hr₂_R : r₂ < R)
    (ht_a : 0 < t_a) (ht_ab : t_a ≤ t₀) (ht_len : t₀ - t_a ≤ 1) (hYj_nn : 0 ≤ Y_j)
    (hYj_sup : ∀ s ∈ Ioo t_a t₀, ∫ x in ball 0 r₂, (max (v s x - k_j) 0) ^ 2 ≤ Y_j)
    (hYj_grad : ∫ s in Ioo t_a t₀, ∫ x in ball 0 r₂,
      (if k_j < v s x then ‖∇ (v s) x‖ ^ 2 else 0) ≤ Y_j) :
    let E := EuclideanSpace ℝ (Fin N)
    let μ_B : Measure E := (volume : Measure E).restrict (ball 0 R)
    let ν_I : Measure ℝ := (volume : Measure ℝ).restrict (Ioo t_a t₀)
    let η_mid : E → ℝ := caccioppoliSpatialCutoff r_mid r₂
    let w_j : E × ℝ → ℝ := fun z ↦ max (v z.2 z.1 - k_j) 0 * ((1 : ℝ) * η_mid z.1)
    let Dw_j : E × ℝ → E := fun z ↦
      (if k_j < v z.2 z.1 then ((1 : ℝ) * η_mid z.1) • ∇ (v z.2) z.1 else 0) +
        (max (v z.2 z.1 - k_j) 0 * (1 : ℝ)) • ∇ η_mid z.1
    HasParabolicW1p0Slices w_j Dw_j volume ⟨ball 0 R, isOpen_ball⟩ ν_I ∧
      MemMixedLp w_j 2 ∞ μ_B ν_I ∧ MemLp Dw_j 2 (μ_B.prod ν_I) ∧
      parabolicV2Norm w_j Dw_j μ_B ν_I ≤
        Real.sqrt Y_j +
          Real.sqrt ((2 + 2 * (caccioppoliCutoffConst / (r₂ - r_mid)) ^ 2) * Y_j) := by
  intro E μ_B ν_I η_mid w_j Dw_j
  have hsub_0 : Ioo t_a t₀ ⊆ Ioi 0 := fun s hs ↦ lt_trans ht_a hs.1
  have hμQ_eq : ν_I.prod μ_B = (volume : Measure (ℝ × E)).restrict (Ioo t_a t₀ ×ˢ ball 0 R) := by
    change (volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball 0 R)) =
      (volume.prod volume).restrict (Ioo t_a t₀ ×ˢ ball 0 R)
    exact Measure.prod_restrict _ _
  have hη_mid_eq0 : ∀ x ∉ ball (0 : E) r₂, η_mid x = 0 := fun x hx ↦
    caccioppoliSpatialCutoff_eq_zero hrmid hrmid_r₂
      (le_of_not_gt (by simpa [mem_ball_zero_iff] using hx))
  set r₃ : ℝ := (r₂ + R) / 2
  have hr₂_pos : 0 < r₂ := lt_trans hrmid hrmid_r₂
  have hr₂₃ : r₂ < r₃ := by dsimp [r₃]; linarith
  have hr₃R : r₃ < R := by dsimp [r₃]; linarith
  have hwj_sup : ∀ s ∈ Ioo t_a t₀,
      ∫ x in ball 0 R, (max (v s x - k_j) 0 * ((1 : ℝ) * η_mid x)) ^ 2 ≤ Y_j := fun s hs ↦ by
    have h1 : ∫ x in ball 0 R, (max (v s x - k_j) 0 * (1 * η_mid x)) ^ 2 =
        ∫ x in ball 0 r₂, (max (v s x - k_j) 0 * (1 * η_mid x)) ^ 2 := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball (0 : E) r₂
      · simp [indicator_of_mem hx, indicator_of_mem (ball_subset_ball hr₂_R.le hx)]
      · simp [indicator_of_notMem hx, hη_mid_eq0 x hx]
    rw [h1]
    have hint_r₂ : IntegrableOn (fun x ↦ (max (v s x - k_j) 0) ^ 2) (ball 0 r₂) volume :=
      ((((continuous_id.max continuous_const).comp_continuousOn
        (((hv.2.1 s (lt_trans ht_a hs.1)).continuousOn.mono
          (closedBall_subset_ball hr₂_R)).sub continuousOn_const)).pow 2).integrableOn_compact
        (isCompact_closedBall 0 r₂)).mono_set ball_subset_closedBall
    have hmono : ∫ x in ball 0 r₂, (max (v s x - k_j) 0 * (1 * η_mid x)) ^ 2 ≤
        ∫ x in ball 0 r₂, (max (v s x - k_j) 0) ^ 2 := by
      refine setIntegral_mono_on ?_ hint_r₂ measurableSet_ball fun x _ ↦ ?_
      · exact ((((continuous_id.max continuous_const).comp_continuousOn
          (((hv.2.1 s (lt_trans ht_a hs.1)).continuousOn.mono
            (closedBall_subset_ball hr₂_R)).sub continuousOn_const)).mul
          (continuousOn_const.mul
            (contDiff_caccioppoliSpatialCutoff _ _).continuous.continuousOn)).pow
          2).integrableOn_compact (isCompact_closedBall 0 r₂) |>.mono_set ball_subset_closedBall
      · rw [one_mul, mul_pow]
        have hη2 : (η_mid x) ^ 2 ≤ 1 := by
          have h := caccioppoliSpatialCutoff_mem_Icc r_mid r₂ x; nlinarith [h.1, h.2]
        exact (mul_le_mul_of_nonneg_left hη2 (sq_nonneg _)).trans_eq (mul_one _)
    exact hmono.trans (hYj_sup s hs)
  have hSj_int : Integrable (fun z : ℝ × E ↦
      (closedBall (0 : E) r₂).indicator (fun y ↦ (max (v z.1 y - k_j) 0) ^ 2) z.2)
      (ν_I.prod μ_B) := by
    let η_out : E → ℝ := caccioppoliSpatialCutoff r₂ r₃
    have hη_c := (contDiff_caccioppoliSpatialCutoff (N := N) r₂ r₃).continuous
    have hK_sub : Icc t_a t₀ ×ˢ closedBall (0 : E) r₃ ⊆ Ioi 0 ×ˢ ball 0 R :=
      Set.prod_mono (fun s hs ↦ lt_of_lt_of_le ht_a hs.1) (closedBall_subset_ball hr₃R)
    have hdom : Integrable (fun z : ℝ × E ↦ (max (v z.1 z.2 - k_j) 0 * η_out z.2) ^ 2)
        (ν_I.prod μ_B) :=
      integrable_prod_of_supp_closedBall
        ((((continuous_id.max continuous_const).comp_continuousOn
          ((hv.1.mono (Set.prod_mono hsub_0 subset_rfl)).sub continuousOn_const)).mul
          (hη_c.comp continuous_snd).continuousOn).pow 2)
        ((((continuous_id.max continuous_const).comp_continuousOn
          ((hv.1.mono hK_sub).sub continuousOn_const)).mul
          (hη_c.comp continuous_snd).continuousOn).pow 2)
        fun _ x hx ↦ by
          have h0 : η_out x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
            hx (tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₂_pos hr₂₃ h)
          simp [h0]
    have hm : AEStronglyMeasurable (fun z : ℝ × E ↦ (max (v z.1 z.2 - k_j) 0) ^ 2)
        (ν_I.prod μ_B) := by
      rw [hμQ_eq]
      exact (((continuous_id.max continuous_const).comp_continuousOn
        ((hv.1.mono (Set.prod_mono hsub_0 subset_rfl)).sub continuousOn_const)).pow
        2).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
    refine hdom.mono' ((hm.indicator (MeasurableSet.univ.prod measurableSet_closedBall)).congr
      (Eventually.of_forall fun ⟨s, x⟩ ↦ by
        dsimp only
        by_cases hx : x ∈ closedBall (0 : E) r₂
        · rw [indicator_of_mem (show (s, x) ∈ univ ×ˢ closedBall (0 : E) r₂ from ⟨trivial, hx⟩),
            indicator_of_mem hx]
        · rw [indicator_of_notMem
            (show (s, x) ∉ univ ×ˢ closedBall (0 : E) r₂ from fun h ↦ hx h.2),
            indicator_of_notMem hx])) (Eventually.of_forall fun ⟨s, x⟩ ↦ ?_)
    dsimp only [η_out]
    by_cases hx : x ∈ closedBall (0 : E) r₂
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _),
        caccioppoliSpatialCutoff_eq_one hr₂_pos hr₂₃ (mem_closedBall_zero_iff.mp hx), mul_one]
    · rw [indicator_of_notMem hx, norm_zero]; exact sq_nonneg _
  have hSj_le : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      (closedBall (0 : E) r₂).indicator (fun y ↦ (max (v s y - k_j) 0) ^ 2) x ≤ Y_j := by
    have hnt : Nontrivial E := ⟨⟨0, (EuclideanSpace.equiv (Fin N) ℝ).symm (fun _ ↦ 1),
      fun h ↦ by have h0 := congr_arg (fun z : E ↦ z ⟨0, hN⟩) h; norm_num at h0⟩⟩
    have hae : (ball (0 : E) r₂ : Set E) =ᵐ[volume] closedBall (0 : E) r₂ :=
      ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty],
        by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume 0 r₂⟩
    have hslice_le : ∀ s ∈ Ioo t_a t₀,
        ∫ x in ball 0 R, (closedBall (0 : E) r₂).indicator (fun y ↦ (max (v s y - k_j) 0) ^ 2) x ≤
          Y_j := fun s hs ↦ by
      rw [setIntegral_indicator measurableSet_closedBall,
        inter_eq_right.mpr (closedBall_subset_ball hr₂_R), ← setIntegral_congr_set hae]
      exact hYj_sup s hs
    have hle := setIntegral_mono_on hSj_int.integral_prod_left
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo hslice_le
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht_ab)] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_right ht_len hYj_nn).trans_eq (one_mul _))
  have hEgrad_j_le : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      (if k_j < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * ((1 : ℝ) * η_mid x) ^ 2 ≤ Y_j := by
    have hEj_int := integrable_grad_trunc_cutoff (k := k_j) (t_b := t₀) (ζ := fun _ ↦ (1 : ℝ)) hv
      hrmid hrmid_r₂ hr₂_R ht_a continuous_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    have hE_outer := integrable_grad_trunc_cutoff (k := k_j) (r₁ := r₂) (r₂ := r₃) (t_b := t₀)
      (ζ := fun _ ↦ (1 : ℝ)) hv hr₂_pos hr₂₃ hr₃R ht_a continuous_const
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    have hsub_int : Integrable (fun z : ℝ × E ↦
        (if k_j < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0))
        ((volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball 0 r₂))) := by
      refine (hE_outer.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (ball_subset_ball hr₂_R.le) le_rfl))).congr ?_
      rw [show (volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball (0 : E) r₂)) =
        volume.restrict (Ioo t_a t₀ ×ˢ ball 0 r₂) from Measure.prod_restrict _ _]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
        with ⟨_, x⟩ ⟨_, hx⟩
      rw [caccioppoliSpatialCutoff_eq_one hr₂_pos hr₂₃ (mem_ball_zero_iff.mp hx).le,
        one_mul, one_pow, mul_one]
    have hslice_int := ((integrable_prod_iff hsub_int.aestronglyMeasurable).mp hsub_int).1
    have hEj_sl := ((integrable_prod_iff hEj_int.aestronglyMeasurable).mp hEj_int).1
    refine (integral_mono_ae hEj_int.integral_prod_left hsub_int.integral_prod_left ?_).trans
      hYj_grad
    filter_upwards [hEj_sl, hslice_int] with s hs1 hs2
    have heq_r₂ : ∫ x in ball 0 R,
          (if k_j < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * ((1 : ℝ) * η_mid x) ^ 2 =
        ∫ x in ball 0 r₂,
          (if k_j < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * ((1 : ℝ) * η_mid x) ^ 2 := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball (0 : E) r₂
      · simp [indicator_of_mem hx, indicator_of_mem (ball_subset_ball hr₂_R.le hx)]
      · simp [indicator_of_notMem hx, hη_mid_eq0 x hx]
    rw [heq_r₂]
    refine setIntegral_mono_on
      (hs1.mono_measure (Measure.restrict_mono (ball_subset_ball hr₂_R.le) le_rfl))
      hs2 measurableSet_ball fun x _ ↦ ?_
    rw [one_mul]
    have ha := caccioppoliSpatialCutoff_mem_Icc r_mid r₂ x
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ha.1 ha.2 2).trans_eq (one_pow 2))
      (by split_ifs <;> positivity)).trans_eq (mul_one _)
  have hDwj_bd : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      ‖(if k_j < v s x then ((1 : ℝ) * η_mid x) • ∇ (v s) x else 0) +
        (max (v s x - k_j) 0 * (1 : ℝ)) • ∇ η_mid x‖ ^ 2 ≤
      (2 + 2 * (caccioppoliCutoffConst / (r₂ - r_mid)) ^ 2) * Y_j := by
    have h1 := integral_sq_Dw_le hv hrmid hrmid_r₂ hr₂_R ht_a
      continuous_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hSj_int hSj_le
    have h2 : 2 * (∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
        (if k_j < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * ((1 : ℝ) * η_mid x) ^ 2) ≤ 2 * Y_j :=
      mul_le_mul_of_nonneg_left hEgrad_j_le zero_le_two
    linarith
  exact hasParabolicW1p0Slices_and_v2_bound hv hk hrmid hrmid_r₂ hr₂_R ht_a
    continuous_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hwj_sup hDwj_bd

/-- Chebyshev amplification and Caccioppoli energy bound from level `k₁` to `k₂` on
`(t_a', t₀) × B_{r₁}`. -/
private lemma caccioppoli_step_from_chebyshev {N : ℕ}
    {R μ₁ k₁ k₂ M r₁ r_mid r₂ t_a t_a' t₀ γ_d σ K_cut D_A D_B : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H g v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v) (hμ₁ : 0 ≤ μ₁)
    (hb : ∀ t > 0, ∀ x ∈ ball 0 R, ‖b t x‖ ≤ μ₁)
    (hH : ∀ t > 0, ∀ x ∈ ball 0 R, |H t x| ≤ g t x * (|v t x| + 1))
    (hg_nn : ∀ t > 0, ∀ x ∈ ball 0 R, 0 ≤ g t x)
    (hk₁ : 0 ≤ k₁) (hk₂_ge1 : 1 ≤ k₂) (hk₂_le : k₂ ≤ 2 * M) (hdk : 0 < k₂ - k₁)
    (hr₁ : 0 < r₁) (hr₁_mid : r₁ < r_mid) (hrmid_r₂ : r_mid < r₂) (hr₂_R : r₂ < R)
    (ht_a : 0 < t_a) (ht_a' : t_a < t_a') (ht_b_ge : t_a' ≤ t₀)
    (hγ_d : 0 < γ_d) (hσ : 0 < σ)
    (hK_cut : 8 * (caccioppoliCutoffConst / (r_mid - r₁)) ^ 2 +
      caccioppoliCutoffConst / (t_a' - t_a) + 2 * μ₁ ^ 2 ≤ K_cut)
    (hDA_nn : 0 ≤ D_A)
    (hdiag_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (max (v z.1 z.2 - k₁) 0 * ((1 : ℝ) * caccioppoliSpatialCutoff r_mid r₂ z.2)) ^
        (2 + 2 * γ_d))
      ((volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball 0 R))))
    (hdiag_bd : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      (max (v s x - k₁) 0 * ((1 : ℝ) * caccioppoliSpatialCutoff r_mid r₂ x)) ^
        (2 + 2 * γ_d) ≤ D_A)
    (hgwσ_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      g z.1 z.2 * (max (v z.1 z.2 - k₁) 0 * ((1 : ℝ) * caccioppoliSpatialCutoff r_mid r₂ z.2)) ^
        (2 + 2 * σ))
      ((volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball 0 R))))
    (hgwσ_bd : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      g s x * (max (v s x - k₁) 0 * ((1 : ℝ) * caccioppoliSpatialCutoff r_mid r₂ x)) ^
        (2 + 2 * σ) ≤ D_B)
    (hg_l1 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ g z.1 z.2)
      ((volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball 0 R)))) :
    let B := 4 * K_cut * (k₂ - k₁) ^ (-(2 * γ_d)) * D_A +
      48 * M ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * σ)) * D_B
    (∀ t ∈ Ioo t_a' t₀, ∫ x in ball 0 r₁, (max (v t x - k₂) 0) ^ 2 ≤ B) ∧
    (∫ s in Ioo t_a' t₀, ∫ x in ball 0 r₁,
      (if k₂ < v s x then ‖∇ (v s) x‖ ^ 2 else 0) ≤ B) := by
  intro B
  let E := EuclideanSpace ℝ (Fin N)
  let μ_B : Measure E := (volume : Measure E).restrict (ball 0 R)
  let ν_I : Measure ℝ := (volume : Measure ℝ).restrict (Ioo t_a t₀)
  let η_mid : E → ℝ := caccioppoliSpatialCutoff r_mid r₂
  let w_j : E × ℝ → ℝ := fun z ↦ max (v z.2 z.1 - k₁) 0 * ((1 : ℝ) * η_mid z.1)
  have hrmid_R : r_mid < R := lt_trans hrmid_r₂ hr₂_R
  have hk₂_nn : 0 ≤ k₂ := zero_le_one.trans hk₂_ge1
  have hwj_nn : ∀ z : E × ℝ, 0 ≤ w_j z := fun z ↦
    mul_nonneg (le_max_right _ _)
      (mul_nonneg zero_le_one (caccioppoliSpatialCutoff_mem_Icc r_mid r₂ z.1).1)
  have hμQ_eq : ν_I.prod μ_B = (volume : Measure (ℝ × E)).restrict (Ioo t_a t₀ ×ˢ ball 0 R) := by
    change (volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball 0 R)) =
      (volume.prod volume).restrict (Ioo t_a t₀ ×ˢ ball 0 R)
    exact Measure.prod_restrict _ _
  have hg_forc_int := integrableOn_forcing_truncation (t_a' := t_a') hv hk₂_nn hr₁
    hr₁_mid hrmid_R ht_a hg_l1
  have hcacc := caccioppoli_energy_truncation hv hμ₁ hb hH hg_nn hk₂_nn
    hr₁ hr₁_mid hrmid_R ht_a ht_a' ht_b_ge hg_forc_int
  have hA_dom_int : Integrable (fun z : ℝ × E ↦
      (k₂ - k₁) ^ (-(2 * γ_d)) * (w_j (z.2, z.1)) ^ (2 + 2 * γ_d)) (ν_I.prod μ_B) :=
    hdiag_int.const_mul ((k₂ - k₁) ^ (-(2 * γ_d)))
  have hA_dom_le : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      (k₂ - k₁) ^ (-(2 * γ_d)) * (w_j (x, s)) ^ (2 + 2 * γ_d) ≤
      (k₂ - k₁) ^ (-(2 * γ_d)) * D_A := by
    simp_rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hdiag_bd (Real.rpow_nonneg hdk.le _)
  have hforc_prod : Integrable (fun z : ℝ × E ↦
      g z.1 z.2 * (|v z.1 z.2| + 1) * max (v z.1 z.2 - k₂) 0 *
        (caccioppoliTimeCutoff t_a t_a' z.1 * caccioppoliSpatialCutoff r₁ r_mid z.2) ^ 2)
      (ν_I.prod μ_B) := by rwa [hμQ_eq]
  have hptB : ∀ s ∈ Ioo t_a t₀, ∀ x ∈ ball (0 : E) R,
      g s x * (|v s x| + 1) * max (v s x - k₂) 0 *
          (caccioppoliTimeCutoff t_a t_a' s * caccioppoliSpatialCutoff r₁ r_mid x) ^ 2 ≤
        (12 * M ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * σ))) *
          (g s x * (w_j (x, s)) ^ (2 + 2 * σ)) := fun s hs x hxB ↦ by
    have hgs := hg_nn s (lt_trans ht_a hs.1) x hxB
    by_cases hx : x ∈ closedBall (0 : E) r_mid
    · have hη_mid1 : η_mid x = 1 :=
        caccioppoliSpatialCutoff_eq_one (lt_trans hr₁ hr₁_mid) hrmid_r₂
          (mem_closedBall_zero_iff.mp hx)
      have hw_eq : w_j (x, s) = max (v s x - k₁) 0 := by simp [w_j, hη_mid1]
      have hφ2 : (caccioppoliTimeCutoff t_a t_a' s *
          caccioppoliSpatialCutoff r₁ r_mid x) ^ 2 ≤ 1 := by
        have ha := caccioppoliTimeCutoff_mem_Icc t_a t_a' s
        have hb := caccioppoliSpatialCutoff_mem_Icc r₁ r_mid x
        exact (pow_le_pow_left₀ (mul_nonneg ha.1 hb.1)
          ((mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (mul_one _)) 2).trans_eq (one_pow 2)
      have hch := forcing_le_chebyshev (u := v s x) hk₁ hk₂_ge1 hdk hσ
      have hk2_sq : 3 * k₂ ^ 2 ≤ 12 * M ^ 2 := by
        have h := pow_le_pow_left₀ hk₂_nn hk₂_le 2; linarith
      have hch2 : (|v s x| + 1) * max (v s x - k₂) 0 ≤
          12 * M ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * σ)) * (w_j (x, s)) ^ (2 + 2 * σ) := by
        rw [hw_eq]
        exact hch.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk2_sq (Real.rpow_nonneg hdk.le _))
          (Real.rpow_nonneg (le_max_right _ _) _))
      calc g s x * (|v s x| + 1) * max (v s x - k₂) 0 *
            (caccioppoliTimeCutoff t_a t_a' s * caccioppoliSpatialCutoff r₁ r_mid x) ^ 2
          ≤ g s x * ((|v s x| + 1) * max (v s x - k₂) 0) * 1 := by
            rw [mul_assoc (g s x)]
            exact mul_le_mul_of_nonneg_left hφ2
              (mul_nonneg hgs (mul_nonneg (by positivity) (le_max_right _ _)))
        _ ≤ g s x * (12 * M ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * σ)) *
              (w_j (x, s)) ^ (2 + 2 * σ)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hch2 hgs
        _ = _ := by ring
    · have hη0 : caccioppoliSpatialCutoff r₁ r_mid x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦
          hx (tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁_mid h)
      rw [hη0, mul_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (Real.rpow_nonneg hdk.le _)) (mul_nonneg hgs (Real.rpow_nonneg (hwj_nn _) _))
  have hle_B := integral_mono_ae hforc_prod
    (hgwσ_int.const_mul (12 * M ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * σ))))
    (by
      rw [hμQ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
        with ⟨s, x⟩ ⟨hs, hx⟩
      exact hptB s hs x hx)
  rw [integral_prod _ hforc_prod, integral_const_mul, integral_prod _ hgwσ_int] at hle_B
  have hsum_le : ∀ t ∈ Icc t_a t₀,
      (∫ x in ball 0 R,
          (max (v t x - k₂) 0 *
            (caccioppoliTimeCutoff t_a t_a' t * caccioppoliSpatialCutoff r₁ r_mid x)) ^ 2) +
        ∫ s in Ioo t_a t, ∫ x in ball 0 R,
          (if k₂ < v s x then ‖∇ (v s) x‖ ^ 2 else 0) *
            (caccioppoliTimeCutoff t_a t_a' s * caccioppoliSpatialCutoff r₁ r_mid x) ^ 2 ≤
      B := fun t ht ↦ by
    have hcut := caccioppoli_cutoff_drift_term_le (μ₁ := μ₁) (k := k₂)
      (dom := fun s x ↦ (k₂ - k₁) ^ (-(2 * γ_d)) * (w_j (x, s)) ^ (2 + 2 * γ_d))
      hv hr₁ hr₁_mid hrmid_R ht_a ht_a' ht.2 hA_dom_int
      (fun s _ x _ ↦ by
        by_cases hx : x ∈ closedBall (0 : E) r_mid
        · rw [indicator_of_mem hx]
          have hη_mid1 : η_mid x = 1 :=
            caccioppoliSpatialCutoff_eq_one (lt_trans hr₁ hr₁_mid) hrmid_r₂
              (mem_closedBall_zero_iff.mp hx)
          have hw_eq : w_j (x, s) = max (v s x - k₁) 0 := by simp [w_j, hη_mid1]
          rw [hw_eq]; exact posPart_sq_le_chebyshev hdk hγ_d
        · rw [indicator_of_notMem hx]
          exact mul_nonneg (Real.rpow_nonneg hdk.le _) (Real.rpow_nonneg (hwj_nn _) _))
      hA_dom_le
    have hA1 := (mul_le_mul_of_nonneg_left
      (hcut.trans (mul_le_mul_of_nonneg_right hK_cut
        (mul_nonneg (Real.rpow_nonneg hdk.le _) hDA_nn))) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
      (by ring : 4 * (K_cut * ((k₂ - k₁) ^ (-(2 * γ_d)) * D_A)) =
        4 * K_cut * (k₂ - k₁) ^ (-(2 * γ_d)) * D_A)
    have hmono_B : ∫ s in Ioo t_a t, ∫ x in ball 0 R,
        g s x * (|v s x| + 1) * max (v s x - k₂) 0 *
          (caccioppoliTimeCutoff t_a t_a' s * caccioppoliSpatialCutoff r₁ r_mid x) ^ 2 ≤
        ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
        g s x * (|v s x| + 1) * max (v s x - k₂) 0 *
          (caccioppoliTimeCutoff t_a t_a' s * caccioppoliSpatialCutoff r₁ r_mid x) ^ 2 := by
      refine setIntegral_mono_set hforc_prod.integral_prod_left ?_
        (Eventually.of_forall (Ioo_subset_Ioo_right ht.2))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact setIntegral_nonneg measurableSet_ball fun x hx ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hg_nn s (lt_trans ht_a hs.1) x hx)
          (by positivity)) (le_max_right _ _)) (sq_nonneg _)
    have hB1 := (mul_le_mul_of_nonneg_left ((hmono_B.trans hle_B).trans
      (mul_le_mul_of_nonneg_left hgwσ_bd (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (Real.rpow_nonneg hdk.le _)))) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
      (by ring : 4 * (12 * M ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * σ)) * D_B) =
        48 * M ^ 2 * (k₂ - k₁) ^ (-(2 + 2 * σ)) * D_B)
    exact (hcacc t ht).trans (add_le_add hA1 hB1)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hlow := setIntegral_inner_slice_le_cutoff (k := k₂) hv hr₁ hr₁_mid hrmid_R
      ht_a ht_a' ht.1.le
    have hgrad_nn : 0 ≤ ∫ s in Ioo t_a t, ∫ x in ball 0 R,
        (if k₂ < v s x then ‖∇ (v s) x‖ ^ 2 else 0) *
          (caccioppoliTimeCutoff t_a t_a' s * caccioppoliSpatialCutoff r₁ r_mid x) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        setIntegral_nonneg measurableSet_ball fun _ _ ↦
          mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)
    linarith [hlow, hsum_le t ⟨(lt_trans ht_a' ht.1).le, ht.2.le⟩]
  · have hlow := setIntegral_inner_grad_le_cutoff (k := k₂) (t_b := t₀) hv hr₁ hr₁_mid
      hrmid_R ht_a ht_a'
    have hval_nn : 0 ≤ ∫ x in ball 0 R,
        (max (v t₀ x - k₂) 0 *
          (caccioppoliTimeCutoff t_a t_a' t₀ * caccioppoliSpatialCutoff r₁ r_mid x)) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    linarith [hlow, hsum_le t₀ ⟨ht_a'.le.trans ht_b_ge, le_rfl⟩]

/-- **Single De Giorgi iteration step**: Given `Y_j` bounding the truncated energy of `(v - k_j)_+`
on the cylinder `Q_j = (t_lo j, t₀) × B_{r_j}`, we deduce the nonlinear recurrence for
`Y_{j+1}` on `Q_{j+1} = (t_lo (j+1), t₀) × B_{r_{j+1}}` at level `k_{j+1} = k_j + M / 2^{j+1}`. -/
lemma degiorgi_iteration_step {N : ℕ} {R τ₀ β' μ₁ μ₂ M : ℝ}
    {p_α p_β α₁ β₁ q_σ r_σ : ℝ≥0∞}
    [ENNReal.HolderConjugate p_α α₁] [ENNReal.HolderConjugate p_β β₁]
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H g v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {t₀ σ : ℝ}
    (hN : 1 ≤ N) (hR : 0 < R) (hτ₀ : 0 < τ₀) (hτ₀_le1 : τ₀ ≤ 1)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hM : 1 ≤ M) (ht₀_gt : τ₀ < t₀)
    (hσ : 0 < σ) (hβ₁0 : β₁ ≠ 0)
    (hα_eq : ENNReal.ofReal (2 + 2 * σ) * α₁ = q_σ)
    (hβ_eq : ENNReal.ofReal (2 + 2 * σ) * β₁ = r_σ)
    (hqσ_pair : IsParabolicSobolevPair (finrank ℝ (EuclideanSpace ℝ (Fin N))) q_σ r_σ)
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hb : ∀ t > 0, ∀ x ∈ ball 0 R, ‖b t x‖ ≤ μ₁)
    (hH : ∀ t > 0, ∀ x ∈ ball 0 R, |H t x| ≤ g t x * (|v t x| + 1))
    (hg_nn : ∀ t > 0, ∀ x ∈ ball 0 R, 0 ≤ g t x)
    (hg_meas : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (ball 0 R))))
    (hg_bd : ∀ t > 0, eMixedLpNorm (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ g z.2 z.1) p_α p_β
      (volume.restrict (ball 0 R)) (volume.restrict (Ioo t (t + 1))) ≤
      ENNReal.ofReal (μ₂ ^ (1 / β')))
    (j : ℕ) {Y_j : ℝ} (hYj_nn : 0 ≤ Y_j) :
    let E := EuclideanSpace ℝ (Fin N)
    let r : ℕ → ℝ := fun m ↦ R / 4 + R / (2 * (2 : ℝ) ^ m)
    let t_lo : ℕ → ℝ := fun m ↦ t₀ - τ₀ / 4 - τ₀ / (4 * (2 : ℝ) ^ m)
    let k : ℕ → ℝ := fun m ↦ M * (2 - 1 / (2 : ℝ) ^ m)
    let p_d : ℝ := 2 * ((N : ℝ) + 2) / (N : ℝ)
    let hpair_d : IsParabolicSobolevPair (finrank ℝ E) (ENNReal.ofReal p_d)
      (ENNReal.ofReal p_d) := by
      dsimp only [E]; rw [finrank_euclideanSpace_fin]; exact isParabolicSobolevPair_diag hN
    let C_d : ℝ := parabolicSobolevConst (volume : Measure E) (ENNReal.ofReal p_d)
      hpair_d.isDirichletGNExponent.1
    let C_σ : ℝ := parabolicSobolevConst (volume : Measure E) q_σ
      hqσ_pair.isDirichletGNExponent.1
    let γ_d : ℝ := 2 / (N : ℝ)
    let M_g : ℝ := μ₂ ^ (1 / β')
    let A_V2 : ℝ := 1 + Real.sqrt (2 + 2 * (8 * caccioppoliCutoffConst / R) ^ 2)
    let K_cut0 : ℝ := 8 * (8 * caccioppoliCutoffConst / R) ^ 2 +
      8 * caccioppoliCutoffConst / τ₀ + 2 * μ₁ ^ 2
    (∀ t ∈ Ioo (t_lo j) t₀, ∫ x in ball 0 (r j), (max (v t x - k j) 0) ^ 2 ≤ Y_j) →
    (∫ s in Ioo (t_lo j) t₀, ∫ x in ball 0 (r j),
      (if k j < v s x then ‖∇ (v s) x‖ ^ 2 else 0) ≤ Y_j) →
    let B_j : ℝ :=
      4 * K_cut0 * (2 : ℝ) ^ (2 * j) * ((2 : ℝ) ^ (j + 1) / M) ^ (2 * γ_d) *
        (C_d * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * γ_d) * Y_j ^ (1 + γ_d) +
      48 * M_g * M ^ 2 * ((2 : ℝ) ^ (j + 1) / M) ^ (2 + 2 * σ) *
        (C_σ * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * σ) * Y_j ^ (1 + σ)
    (∀ t ∈ Ioo (t_lo (j + 1)) t₀,
      ∫ x in ball 0 (r (j + 1)), (max (v t x - k (j + 1)) 0) ^ 2 ≤ B_j) ∧
    (∫ s in Ioo (t_lo (j + 1)) t₀, ∫ x in ball 0 (r (j + 1)),
      (if k (j + 1) < v s x then ‖∇ (v s) x‖ ^ 2 else 0) ≤ B_j) := by
  intro E r t_lo k p_d hpair_d C_d C_σ γ_d M_g A_V2 K_cut0 hYj_sup hYj_grad B_j
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hγ_d_pos : 0 < γ_d := by dsimp [γ_d]; positivity
  have hpd_val : 2 * ((N : ℝ) + 2) / (N : ℝ) = 2 + 2 * γ_d := by
    dsimp [γ_d]; field_simp [hN_pos.ne']
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  set r₁ : ℝ := r (j + 1)
  set r₂ : ℝ := r j
  set r_mid : ℝ := (r₁ + r₂) / 2
  have hstep_r : r₂ - r₁ = R / (4 * (2 : ℝ) ^ j) := by
    dsimp [r₁, r₂, r]; rw [pow_succ]; field_simp [h2j_pos.ne']; ring
  have hgap_r : r_mid - r₁ = R / (8 * (2 : ℝ) ^ j) := by
    rw [show r_mid - r₁ = (r₂ - r₁) / 2 by dsimp [r_mid]; ring, hstep_r]; ring
  have hgap_r' : r₂ - r_mid = R / (8 * (2 : ℝ) ^ j) := by
    rw [show r₂ - r_mid = (r₂ - r₁) / 2 by dsimp [r_mid]; ring, hstep_r]; ring
  have hgap_r_pos : 0 < R / (8 * (2 : ℝ) ^ j) := by positivity
  have hr₁_pos : 0 < r₁ := by dsimp [r₁, r]; positivity
  have hr₁_mid : r₁ < r_mid := sub_pos.mp (hgap_r.symm ▸ hgap_r_pos)
  have hrmid_r₂ : r_mid < r₂ := sub_pos.mp (hgap_r'.symm ▸ hgap_r_pos)
  have hr₂_R : r₂ < R := by
    dsimp [r₂, r]
    have h2 : R / (2 * (2 : ℝ) ^ j) ≤ R / 2 := div_le_div_of_nonneg_left hR.le two_pos (by linarith)
    linarith
  set t_a : ℝ := t_lo j
  set t_a' : ℝ := t_lo (j + 1)
  have ht_gap : t_a' - t_a = τ₀ / (8 * (2 : ℝ) ^ j) := by
    dsimp [t_a, t_a', t_lo]; rw [pow_succ]; field_simp [h2j_pos.ne']; ring
  have ht_sub_le : τ₀ / (4 * (2 : ℝ) ^ j) ≤ τ₀ / 4 :=
    div_le_div_of_nonneg_left hτ₀.le (by norm_num) (by linarith)
  have ht_a_pos : 0 < t_a := by dsimp [t_a, t_lo]; linarith
  have ht_a'_lt : t_a < t_a' := sub_pos.mp (ht_gap.symm ▸ (by positivity))
  have ht_b_ge : t_a' ≤ t₀ := by
    dsimp [t_a', t_lo]
    have : 0 < τ₀ / 4 + τ₀ / (4 * (2 : ℝ) ^ (j + 1)) := by positivity
    linarith
  have ht_ab : t_a ≤ t₀ := ht_a'_lt.le.trans ht_b_ge
  have ht_len_le1 : t₀ - t_a ≤ 1 := by dsimp [t_a, t_lo]; linarith
  have hkj_nn : 0 ≤ k j := by
    dsimp [k]
    have h1 : 1 / (2 : ℝ) ^ j ≤ 1 := (div_le_one h2j_pos).mpr h2j_ge1
    exact mul_nonneg (zero_le_one.trans hM) (by linarith)
  have hkj1_ge1 : 1 ≤ k (j + 1) := by
    dsimp [k]
    have h1 : 1 / (2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
      rw [pow_succ']
      exact div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
    nlinarith
  have hkj1_le : k (j + 1) ≤ 2 * M := by
    dsimp [k]
    have hpos : 0 ≤ 1 / (2 : ℝ) ^ (j + 1) := by positivity
    nlinarith [mul_nonneg (zero_le_one.trans hM) hpos]
  have hdk_eq : k (j + 1) - k j = M / (2 : ℝ) ^ (j + 1) := by
    dsimp [k]; rw [pow_succ]; field_simp [h2j_pos.ne']; ring
  have hdk_pos : 0 < k (j + 1) - k j := by rw [hdk_eq]; positivity
  let η_mid : E → ℝ := caccioppoliSpatialCutoff r_mid r₂
  let μ_B : Measure E := (volume : Measure E).restrict (ball 0 R)
  let ν_I : Measure ℝ := (volume : Measure ℝ).restrict (Ioo t_a t₀)
  have hsub_I : Ioo t_a t₀ ⊆ Ioo t_a (t_a + 1) :=
    Ioo_subset_Ioo_right (by linarith [ht_len_le1])
  have hsub_0 : Ioo t_a t₀ ⊆ Ioi 0 := fun s hs ↦ lt_trans ht_a_pos hs.1
  obtain ⟨hslices_j, hwj_mem, hDwj_mem, hv2j_le⟩ :=
    hasParabolicW1p0Slices_step_mid hN hv hkj_nn (lt_trans hr₁_pos hr₁_mid) hrmid_r₂ hr₂_R
      ht_a_pos ht_ab ht_len_le1 hYj_nn hYj_sup hYj_grad
  let w_j : E × ℝ → ℝ := fun z ↦ max (v z.2 z.1 - k j) 0 * ((1 : ℝ) * η_mid z.1)
  let Dw_j : E × ℝ → E := fun z ↦
    (if k j < v z.2 z.1 then ((1 : ℝ) * η_mid z.1) • ∇ (v z.2) z.1 else 0) +
      (max (v z.2 z.1 - k j) 0 * (1 : ℝ)) • ∇ η_mid z.1
  have hA_V2_nn : 0 ≤ A_V2 * (2 : ℝ) ^ j := by dsimp [A_V2]; positivity
  have hv2j_bound : parabolicV2Norm w_j Dw_j μ_B ν_I ≤ A_V2 * (2 : ℝ) ^ j * Real.sqrt Y_j := by
    have hK_mid : caccioppoliCutoffConst / (r₂ - r_mid) =
        (8 * caccioppoliCutoffConst / R) * (2 : ℝ) ^ j := by
      rw [hgap_r']; field_simp [hR.ne', h2j_pos.ne']
    have h1 : parabolicV2Norm w_j Dw_j μ_B ν_I ≤
        Real.sqrt Y_j +
          Real.sqrt ((2 + 2 * ((8 * caccioppoliCutoffConst / R) * (2 : ℝ) ^ j) ^ 2) * Y_j) := by
      simpa only [hK_mid, w_j, Dw_j, η_mid, μ_B, ν_I] using hv2j_le
    exact h1.trans (step_v2_scalar_le j hYj_nn)
  have hwj_nn : ∀ z : E × ℝ, 0 ≤ w_j z := fun z ↦
    mul_nonneg (le_max_right _ _)
      (mul_nonneg zero_le_one (caccioppoliSpatialCutoff_mem_Icc r_mid r₂ z.1).1)
  have hdiag := integral_rpow_diag_le_parabolicV2Norm hN ht_ab hwj_nn hslices_j hwj_mem hDwj_mem
  have hdiag_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (max (v z.1 z.2 - k j) 0 * ((1 : ℝ) * caccioppoliSpatialCutoff r_mid r₂ z.2)) ^
        (2 + 2 * γ_d))
      ((volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball 0 R))) := by
    simpa only [hpd_val, w_j, η_mid] using hdiag.1
  have hCd_pos : 0 < C_d := parabolicSobolevConst_pos _
  have hCσ_pos : 0 < C_σ := parabolicSobolevConst_pos _
  have hdiag_bd : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      (max (v s x - k j) 0 * ((1 : ℝ) * caccioppoliSpatialCutoff r_mid r₂ x)) ^ (2 + 2 * γ_d) ≤
      (C_d * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * γ_d) * Y_j ^ (1 + γ_d) := by
    have h1 : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
        (max (v s x - k j) 0 * ((1 : ℝ) * caccioppoliSpatialCutoff r_mid r₂ x)) ^ (2 + 2 * γ_d) ≤
        (C_d * parabolicV2Norm w_j Dw_j μ_B ν_I) ^ (2 + 2 * γ_d) := by
      simpa only [p_d, hpd_val, w_j, Dw_j, η_mid, μ_B, ν_I, C_d] using hdiag.2
    have h2 := rpow_mul_v2_le hCd_pos.le (parabolicV2Norm_nonneg _ _ _ _)
      hv2j_bound hA_V2_nn hYj_nn hγ_d_pos
    exact h1.trans (by simpa only [mul_assoc] using h2)
  have hg_meas_I : AEStronglyMeasurable (fun z : E × ℝ ↦ g z.2 z.1) (μ_B.prod ν_I) :=
    (hg_meas.mono_measure
      (Measure.prod_mono (Measure.restrict_mono hsub_0 le_rfl) le_rfl)).prod_swap
  have hg_emix_I : eMixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I ≤
      ENNReal.ofReal M_g :=
    (eMixedLpNorm_mono_measure hg_meas_I le_rfl (Measure.restrict_mono hsub_I le_rfl)
      p_α p_β).trans (hg_bd t_a ht_a_pos)
  have hg_mem_I : MemMixedLp (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I :=
    ⟨hg_meas_I, hg_emix_I.trans_lt ENNReal.ofReal_lt_top⟩
  have hg_norm_I : mixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I ≤ M_g := by
    rw [mixedLpNorm_def]
    simpa only [M_g, ENNReal.toReal_ofReal (Real.rpow_nonneg hμ₂ _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_emix_I
  have hgwσ := integral_mul_rpow_le_mixedLpNorm_parabolicV2Norm (p := 2 + 2 * σ)
    (p_α := p_α) (p_β := p_β) (α₁ := α₁) (β₁ := β₁) (q := q_σ) (r := r_σ)
    (by positivity) ht_ab hβ₁0 hα_eq hβ_eq.le hqσ_pair hg_mem_I
    (fun s hs x hx ↦ hg_nn s (lt_trans ht_a_pos hs.1) x hx) hwj_nn hslices_j hwj_mem hDwj_mem
  have hgwσ_bd : ∫ s in Ioo t_a t₀, ∫ x in ball 0 R,
      g s x * (max (v s x - k j) 0 * ((1 : ℝ) * caccioppoliSpatialCutoff r_mid r₂ x)) ^
        (2 + 2 * σ) ≤
      M_g * (C_σ * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * σ) * Y_j ^ (1 + σ) := by
    have h1 := hgwσ.2
    rw [hβ_eq, sub_self, mul_zero, Real.rpow_zero, mul_one] at h1
    have h2 : (C_σ * parabolicV2Norm w_j Dw_j μ_B ν_I) ^ (2 + 2 * σ) ≤
        (C_σ * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * σ) * Y_j ^ (1 + σ) := by
      simpa only [mul_assoc] using rpow_mul_v2_le hCσ_pos.le
        (parabolicV2Norm_nonneg _ _ _ _) hv2j_bound hA_V2_nn hYj_nn hσ
    exact (h1.trans (mul_le_mul hg_norm_I h2
      (Real.rpow_nonneg (mul_nonneg hCσ_pos.le (parabolicV2Norm_nonneg _ _ _ _)) _)
      (Real.rpow_nonneg hμ₂ _))).trans_eq (by ring)
  have hg_l1 := integrable_and_integral_g_le (p_α := p_α) (p_β := p_β) (α₁ := α₁) (β₁ := β₁)
    ht_ab hg_mem_I (fun s hs x hx ↦ hg_nn s (lt_trans ht_a_pos hs.1) x hx)
  have hcoeff_cut : 8 * (caccioppoliCutoffConst / (r_mid - r₁)) ^ 2 +
      caccioppoliCutoffConst / (t_a' - t_a) + 2 * μ₁ ^ 2 ≤ K_cut0 * (2 : ℝ) ^ (2 * j) := by
    rw [show caccioppoliCutoffConst / (r_mid - r₁) =
          (8 * caccioppoliCutoffConst / R) * (2 : ℝ) ^ j by
          rw [hgap_r]; field_simp [hR.ne', h2j_pos.ne'],
      show caccioppoliCutoffConst / (t_a' - t_a) =
          (8 * caccioppoliCutoffConst / τ₀) * (2 : ℝ) ^ j by
          rw [ht_gap]; field_simp [hτ₀.ne', h2j_pos.ne']]
    exact step_cutoff_coeff_le (div_nonneg (mul_nonneg (by norm_num)
      caccioppoliCutoffConst_pos.le) hτ₀.le) j
  have hDA_nn : 0 ≤ (C_d * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * γ_d) * Y_j ^ (1 + γ_d) := by
    have hc : 0 ≤ C_d * A_V2 * (2 : ℝ) ^ j := by dsimp [A_V2]; positivity
    exact mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg hYj_nn _)
  have hgwσ_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      g z.1 z.2 * (max (v z.1 z.2 - k j) 0 * ((1 : ℝ) * caccioppoliSpatialCutoff r_mid r₂ z.2)) ^
        (2 + 2 * σ))
      ((volume.restrict (Ioo t_a t₀)).prod (volume.restrict (ball 0 R))) := by
    simpa only [w_j, η_mid] using hgwσ.1
  have hstep := caccioppoli_step_from_chebyshev
    (R := R) (μ₁ := μ₁) (k₁ := k j) (k₂ := k (j + 1)) (M := M)
    (r₁ := r₁) (r_mid := r_mid) (r₂ := r₂) (t_a := t_a) (t_a' := t_a') (t₀ := t₀)
    (γ_d := γ_d) (σ := σ) (K_cut := K_cut0 * (2 : ℝ) ^ (2 * j))
    (D_A := (C_d * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * γ_d) * Y_j ^ (1 + γ_d))
    (D_B := M_g * (C_σ * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * σ) * Y_j ^ (1 + σ))
    hv hμ₁ hb hH hg_nn hkj_nn hkj1_ge1 hkj1_le hdk_pos
    hr₁_pos hr₁_mid hrmid_r₂ hr₂_R ht_a_pos ht_a'_lt ht_b_ge hγ_d_pos hσ
    hcoeff_cut hDA_nn hdiag_int hdiag_bd hgwσ_int hgwσ_bd hg_l1.1
  have hdk1 : (k (j + 1) - k j) ^ (-(2 * γ_d)) = ((2 : ℝ) ^ (j + 1) / M) ^ (2 * γ_d) := by
    rw [hdk_eq, Real.rpow_neg_eq_inv_rpow, inv_div]
  have hdk2 : (k (j + 1) - k j) ^ (-(2 + 2 * σ)) =
      ((2 : ℝ) ^ (j + 1) / M) ^ (2 + 2 * σ) := by
    rw [hdk_eq, Real.rpow_neg_eq_inv_rpow, inv_div]
  have hB_eq : 4 * (K_cut0 * (2 : ℝ) ^ (2 * j)) * (k (j + 1) - k j) ^ (-(2 * γ_d)) *
        ((C_d * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * γ_d) * Y_j ^ (1 + γ_d)) +
      48 * M ^ 2 * (k (j + 1) - k j) ^ (-(2 + 2 * σ)) *
        (M_g * (C_σ * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * σ) * Y_j ^ (1 + σ)) = B_j := by
    rw [hdk1, hdk2]; dsimp only [B_j]; ring
  exact ⟨fun t ht ↦ (hstep.1 t ht).trans_eq hB_eq, hstep.2.trans_eq hB_eq⟩

end DeGiorgiStep

end PDE
