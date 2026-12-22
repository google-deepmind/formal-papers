module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyContinuum
public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyKernel
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# Maximal Function and Smooth Truncated Cauchy Operator on AD 1-Regular Sets

This module builds the Hardy–Littlewood maximal function inequalities and the smoothly truncated
Cauchy integral operator on Ahlfors–David $1$-regular planar sets $\Gamma \subseteq \mathbb{C}$:

1. **Maximal function on `curveArcLengthMeasure Γ`**: measurability of `TauCeti.maximalFunction`
   for arbitrary Borel measures on $\mathbb{C}$, weak-$(1, 1)$ via Vitali covering and the
   doubling bound `Complex.curveArcLengthMeasure_closedBall_mul_le`, and strong-$(p, p)$
   ($1 < p < \infty$) via Marcinkiewicz interpolation.
2. **Smooth truncated Cauchy operator on $\Gamma$**: `Complex.smoothCauchyOp` and
   `Complex.smoothCauchyMaxOp`, continuity/lower semicontinuity, tail decay and finite $L^p$
   norm for compactly supported integrable densities, and pointwise comparison with the sharp
   truncated Cauchy integral via `TauCeti.maximalFunction`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 1. Hardy–Littlewood maximal function on `curveArcLengthMeasure Γ` -/

private lemma lowerSemicontinuous_measure_ball (ν : Measure ℂ) {r : ℝ} (hr : 0 < r) :
    LowerSemicontinuous (fun x : ℂ ↦ ν (Metric.ball x r)) := by
  intro x₀ a ha
  dsimp only at ha
  let s : ℕ → Set ℂ := fun n ↦ Metric.ball x₀ (r * (1 - ((n : ℝ) + 2)⁻¹))
  have hs_mono : Monotone s := fun m n hmn ↦ Metric.ball_subset_ball <| by
    have h1 : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr)
    nlinarith
  have hs_union : ⋃ n : ℕ, s n = Metric.ball x₀ r := by
    ext y
    simp only [Set.mem_iUnion, Metric.mem_ball, s]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      nlinarith
    · intro hy
      have hgap : 0 < r - dist y x₀ := sub_pos.mpr hy
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist y x₀))
      refine ⟨n, ?_⟩
      have hden : 0 < (n : ℝ) + 2 := by positivity
      have hlt : r / ((n : ℝ) + 2) < r - dist y x₀ := by
        rw [div_lt_iff₀ hden]
        have hlt' : r < (r - dist y x₀) * (n : ℝ) := by
          have := (div_lt_iff₀ hgap).mp hn
          linarith
        nlinarith
      have heq : r * (1 - ((n : ℝ) + 2)⁻¹) = r - r / ((n : ℝ) + 2) := by
        rw [div_eq_mul_inv]; ring
      linarith
  rw [← hs_union, hs_mono.measure_iUnion, gt_iff_lt, lt_iSup_iff] at ha
  obtain ⟨n, hn⟩ := ha
  have hδ : 0 < r * ((n : ℝ) + 2)⁻¹ := by positivity
  filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
  refine hn.trans_le (measure_mono fun y hy ↦ ?_)
  rw [Metric.mem_ball] at hx hy ⊢
  calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
    _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
    _ < r * (1 - ((n : ℝ) + 2)⁻¹) + r * ((n : ℝ) + 2)⁻¹ := add_lt_add hy hx
    _ = r := by ring

/-- The centred Hardy–Littlewood maximal function `TauCeti.maximalFunction μ f` is Borel measurable
for **every** measure `μ` on `ℂ` and every `ENorm`-valued function `f`. -/
theorem measurable_maximalFunction_curve {F : Type*} [ENorm F] (μ : Measure ℂ) (f : ℂ → F) :
    Measurable (TauCeti.maximalFunction μ f) := by
  let ν : Measure ℂ := μ.withDensity (fun y ↦ ‖f y‖ₑ)
  have havg_eq : ∀ (x : ℂ) (r : ℝ),
      (⨍⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ) = ν (Metric.ball x r) / μ (Metric.ball x r) := by
    intro x r
    rw [setLAverage_eq, withDensity_apply (fun y ↦ ‖f y‖ₑ) measurableSet_ball]
  have hrat : TauCeti.maximalFunction μ f =
      fun x ↦ ⨆ q : {q : ℚ // (0 : ℚ) < q},
        ν (Metric.ball x (q : ℝ)) / μ (Metric.ball x (q : ℝ)) := by
    ext x
    apply le_antisymm
    · refine TauCeti.maximalFunction_le fun r hr ↦ ?_
      rw [havg_eq]
      refine le_of_forall_lt fun t ht ↦ ?_
      have hmul : t * μ (Metric.ball x r) < ν (Metric.ball x r) :=
        ENNReal.mul_lt_of_lt_div ht
      have hq_ex : ∀ n : ℕ, ∃ q : ℚ,
          r * (1 - ((n : ℝ) + 2)⁻¹) < (q : ℝ) ∧ (q : ℝ) < r * (1 - ((n : ℝ) + 3)⁻¹) := fun n ↦
        exists_rat_btwn (by
          have h1 : ((n : ℝ) + 3)⁻¹ < ((n : ℝ) + 2)⁻¹ :=
            inv_strictAnti₀ (by positivity) (by linarith)
          nlinarith)
      choose q hq_lo hq_hi using hq_ex
      have hq_pos : ∀ n : ℕ, (0 : ℚ) < q n := fun n ↦ by
        have hpos : (0 : ℝ) < (q n : ℝ) := by
          have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [hq_lo n]
        exact_mod_cast hpos
      have hq_lt_r : ∀ n : ℕ, (q n : ℝ) < r := fun n ↦ by
        have hpos : (0 : ℝ) < ((n : ℝ) + 3)⁻¹ := by positivity
        nlinarith [hq_hi n]
      have hq_mono : Monotone (fun n : ℕ ↦ Metric.ball x (q n : ℝ)) := by
        refine monotone_nat_of_le_succ fun n ↦ Metric.ball_subset_ball ?_
        have h1 := hq_hi n
        have h2 := hq_lo (n + 1)
        push_cast at h2
        have h3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
        rw [h3] at h2
        linarith
      have hq_union : ⋃ n : ℕ, Metric.ball x (q n : ℝ) = Metric.ball x r := by
        ext y
        simp only [Set.mem_iUnion, Metric.mem_ball]
        constructor
        · rintro ⟨n, hn⟩; exact hn.trans (hq_lt_r n)
        · intro hy
          have hgap : 0 < r - dist y x := sub_pos.mpr hy
          obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist y x))
          refine ⟨n, lt_trans ?_ (hq_lo n)⟩
          have hden : 0 < (n : ℝ) + 2 := by positivity
          have hlt : r / ((n : ℝ) + 2) < r - dist y x := by
            rw [div_lt_iff₀ hden]
            have hlt' : r < (r - dist y x) * (n : ℝ) := by
              have := (div_lt_iff₀ hgap).mp hn; linarith
            nlinarith
          have heq : r * (1 - ((n : ℝ) + 2)⁻¹) = r - r / ((n : ℝ) + 2) := by
            rw [div_eq_mul_inv]; ring
          linarith
      have hν_eq : ν (Metric.ball x r) = ⨆ n : ℕ, ν (Metric.ball x (q n : ℝ)) := by
        rw [← hq_union, hq_mono.measure_iUnion]
      rw [hν_eq, lt_iSup_iff] at hmul
      obtain ⟨n, hn⟩ := hmul
      have hμ_le : μ (Metric.ball x (q n : ℝ)) ≤ μ (Metric.ball x r) :=
        measure_mono (Metric.ball_subset_ball (hq_lt_r n).le)
      have hmul' : t * μ (Metric.ball x (q n : ℝ)) < ν (Metric.ball x (q n : ℝ)) :=
        (mul_le_mul_right hμ_le t).trans_lt hn
      have hμ_ne_zero : μ (Metric.ball x (q n : ℝ)) ≠ 0 := by
        intro h0
        have hν0 : ν (Metric.ball x (q n : ℝ)) = 0 := by
          rw [withDensity_apply _ measurableSet_ball, Measure.restrict_eq_zero.mpr h0,
            lintegral_zero_measure]
        rw [hν0] at hmul'
        exact not_lt_zero hmul'
      have hμ_ne_top : μ (Metric.ball x (q n : ℝ)) ≠ ∞ := by
        intro htop
        have htop_r : μ (Metric.ball x r) = ∞ := top_unique (htop ▸ hμ_le)
        rw [htop_r, ENNReal.div_top] at ht
        exact not_lt_zero ht
      have ht_lt : t < ν (Metric.ball x (q n : ℝ)) / μ (Metric.ball x (q n : ℝ)) :=
        (ENNReal.lt_div_iff_mul_lt (.inl hμ_ne_zero) (.inl hμ_ne_top)).mpr hmul'
      exact ht_lt.trans_le (le_iSup (fun q : {q : ℚ // (0 : ℚ) < q} ↦
        ν (Metric.ball x (q : ℝ)) / μ (Metric.ball x (q : ℝ))) ⟨q n, hq_pos n⟩)
    · refine iSup_le fun q ↦ ?_
      have hq : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property
      rw [← havg_eq]
      exact TauCeti.setLAverage_le_maximalFunction μ f x hq
  rw [hrat]
  refine Measurable.iSup fun q ↦ ?_
  have hq : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property
  exact (lowerSemicontinuous_measure_ball ν hq).measurable.div
    (lowerSemicontinuous_measure_ball μ hq).measurable

/-- Weak-$(1, 1)$ maximal inequality on a $(1, D)$-Ahlfors–David regular set $\Gamma \subseteq
\mathbb{C}$. -/
theorem mul_curveArcLengthMeasure_lt_maximalFunction_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {F : Type*} [ENorm F] (f : ℂ → F) (t : ℝ≥0∞) :
    t * curveArcLengthMeasure Γ
        {x : ℂ | t < TauCeti.maximalFunction (curveArcLengthMeasure Γ) f x} ≤
      ENNReal.ofReal (512 * D ^ 2) * ∫⁻ x, ‖f x‖ₑ ∂curveArcLengthMeasure Γ := by
  let μ := curveArcLengthMeasure Γ
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  let S : ℕ → Set ℂ := fun N ↦
    {x ∈ Γ | ∃ r ∈ Set.Ioc (0 : ℝ) (N : ℝ),
      t * μ (Metric.ball x r) < ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ}
  have hS_eq : Γ ∩ {x : ℂ | t < TauCeti.maximalFunction μ f x} = ⋃ N : ℕ, S N := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · rintro ⟨hxΓ, hx⟩
      obtain ⟨r, hr, hlt⟩ := TauCeti.lt_maximalFunction_iff.mp hx
      obtain ⟨N, hN⟩ := exists_nat_ge r
      rw [setLAverage_eq] at hlt
      exact ⟨N, hxΓ, r, ⟨hr, hN⟩, ENNReal.mul_lt_of_lt_div hlt⟩
    · rintro ⟨N, hxΓ, r, hr, hlt⟩
      refine ⟨hxΓ, TauCeti.lt_maximalFunction_iff.mpr ⟨r, hr.1, ?_⟩⟩
      rw [setLAverage_eq]
      have hpos : μ (Metric.ball x r) ≠ 0 := (curveArcLengthMeasure_ball_pos hΓ hxΓ hr.1).ne'
      have htop : μ (Metric.ball x r) ≠ ∞ :=
        ((curveArcLengthMeasure_ball_le hΓ x hr.1.le).trans_lt ENNReal.ofReal_lt_top).ne
      exact (ENNReal.lt_div_iff_mul_lt (.inl hpos) (.inl htop)).mpr hlt
  have hS_mono : Monotone S := fun M N hMN x ⟨hxΓ, r, hr, hlt⟩ ↦
    ⟨hxΓ, r, ⟨hr.1, hr.2.trans (by exact_mod_cast hMN)⟩, hlt⟩
  have hmeas_inter : μ {x : ℂ | t < TauCeti.maximalFunction μ f x} =
      μ (Γ ∩ {x : ℂ | t < TauCeti.maximalFunction μ f x}) := by
    dsimp only [μ]
    rw [curveArcLengthMeasure_def, Measure.restrict_apply' hΓ'.isClosed.measurableSet,
      Measure.restrict_apply' hΓ'.isClosed.measurableSet, Set.inter_assoc, Set.inter_comm _ Γ,
      ← Set.inter_assoc, Set.inter_self, Set.inter_comm]
  rw [show curveArcLengthMeasure Γ {x | t < TauCeti.maximalFunction μ f x} =
      μ (Γ ∩ {x | t < TauCeti.maximalFunction μ f x}) from hmeas_inter,
    hS_eq, hS_mono.measure_iUnion, ENNReal.mul_iSup,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine iSup_le fun N ↦
    TauCeti.mul_measure_le_lintegral_of_forall_exists_ball (ν := μ) (μ := μ) (R := (N : ℝ))
      fun x hx ↦ ?_
  rcases hx with ⟨hxΓ, r, hr, hlt⟩
  refine ⟨r, hr, ?_⟩
  have h4 : μ (Metric.closedBall x (4 * r)) ≤
      ENNReal.ofReal (512 * D ^ 2) * μ (Metric.ball x r) := by
    have := curveArcLengthMeasure_closedBall_mul_le hΓ hxΓ hr.1 (K := 4) (by norm_num)
    simpa only [show (128 * D ^ 2 * 4 : ℝ) = 512 * D ^ 2 by ring] using this
  calc t * μ (Metric.closedBall x (4 * r))
      ≤ t * (ENNReal.ofReal (512 * D ^ 2) * μ (Metric.ball x r)) := mul_le_mul_right h4 t
    _ = ENNReal.ofReal (512 * D ^ 2) * (t * μ (Metric.ball x r)) := by ring
    _ ≤ ENNReal.ofReal (512 * D ^ 2) * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ :=
        mul_le_mul_right hlt.le _
    _ = ∫⁻ y in Metric.ball x r, ENNReal.ofReal (512 * D ^ 2) * ‖f y‖ₑ ∂μ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- Strong-$(p, p)$ maximal inequality on a $(1, D)$-Ahlfors–David regular set $\Gamma \subseteq
\mathbb{C}$ for $1 < p < \infty$. -/
theorem lintegral_rpow_maximalFunction_curve_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {F : Type*} [ENorm F] {f : ℂ → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) (curveArcLengthMeasure Γ)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, TauCeti.maximalFunction (curveArcLengthMeasure Γ) f x ^ p ∂curveArcLengthMeasure Γ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1) * (512 * D ^ 2)) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂curveArcLengthMeasure Γ := by
  let μ := curveArcLengthMeasure Γ
  have hD_pos : 0 < D := (isAhlforsDavidOneRegularSet_iff.mp hΓ).pos_constant
  have hT := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (μ := μ) (ν := μ) (T := fun g : ℂ → ℝ≥0∞ ↦ TauCeti.maximalFunction μ g)
    (A := ENNReal.ofReal (512 * D ^ 2)) (b := 1) (c := 2⁻¹) (d := 2⁻¹)
    (v := fun x ↦ ‖f x‖ₑ) hf (measurable_maximalFunction_curve μ _).aemeasurable hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun g h hg _hh ↦ Filter.Eventually.of_forall fun y ↦
      TauCeti.maximalFunction_add_le (by simpa only [eNorm_eq_self] using hg) y)
    (fun g _hg s ↦ mul_curveArcLengthMeasure_lt_maximalFunction_le hΓ g s)
    (fun g _hg ↦ Filter.Eventually.of_forall fun y ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using TauCeti.maximalFunction_le_eLpNormEssSup μ g y)
  simp only [eNorm_eq_self, TauCeti.maximalFunction_enorm] at hT
  refine hT.trans_eq ?_
  congr 1
  have hpow : (2⁻¹ : ℝ) ^ (1 - p) * 2 = 2 ^ p := by
    rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
    calc (2 : ℝ) ^ (p - 1) * 2 = 2 ^ (p - 1) * 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = 2 ^ ((p - 1) + 1) := (Real.rpow_add two_pos (p - 1) 1).symm
      _ = 2 ^ p := by ring_nf
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [inv_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc p * (2⁻¹ : ℝ) ^ (1 - p) / (p - 1) * (2 * (512 * D ^ 2))
      = p * ((2⁻¹ : ℝ) ^ (1 - p) * 2) / (p - 1) * (512 * D ^ 2) := by ring
    _ = p * 2 ^ p / (p - 1) * (512 * D ^ 2) := by rw [hpow]

/-! ### 2. Smooth truncated Cauchy operator and maximal operator on $\Gamma$ -/

/-- Smoothly truncated Cauchy integral operator on $\Gamma \subseteq \mathbb{C}$ at scale
$\varepsilon > 0$. -/
noncomputable def smoothCauchyOp (Γ : Set ℂ) (ε : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ∫ η : ℂ, smoothCauchyKernel ε (η - ζ) * f η ∂curveArcLengthMeasure Γ

theorem smoothCauchyOp_def (Γ : Set ℂ) (ε : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    smoothCauchyOp Γ ε f ζ =
      ∫ η : ℂ, smoothCauchyKernel ε (η - ζ) * f η ∂curveArcLengthMeasure Γ :=
  rfl

@[simp]
theorem smoothCauchyOp_zero (Γ : Set ℂ) (ε : ℝ) (ζ : ℂ) :
    smoothCauchyOp Γ ε 0 ζ = 0 := by
  simp [smoothCauchyOp_def]

theorem integrable_smoothCauchyKernel_mul_of_integrable {Γ : Set ℂ} {ε : ℝ} (hε : 0 < ε)
    {f : ℂ → ℂ} (hf : Integrable f (curveArcLengthMeasure Γ)) (ζ : ℂ) :
    Integrable (fun η : ℂ ↦ smoothCauchyKernel ε (η - ζ) * f η) (curveArcLengthMeasure Γ) := by
  refine (hf.norm.const_mul ε⁻¹).mono' ?_ (Filter.Eventually.of_forall fun η ↦ ?_)
  · exact ((continuous_smoothCauchyKernel hε).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_smoothCauchyKernel_le_inv_eps hε _) (norm_nonneg _)

theorem smoothCauchyOp_add_of_integrable {Γ : Set ℂ} {ε : ℝ} (hε : 0 < ε) {f g : ℂ → ℂ}
    (hf : Integrable f (curveArcLengthMeasure Γ))
    (hg : Integrable g (curveArcLengthMeasure Γ)) (ζ : ℂ) :
    smoothCauchyOp Γ ε (fun η ↦ f η + g η) ζ =
      smoothCauchyOp Γ ε f ζ + smoothCauchyOp Γ ε g ζ := by
  simp only [smoothCauchyOp_def, mul_add]
  exact integral_add (integrable_smoothCauchyKernel_mul_of_integrable hε hf ζ)
    (integrable_smoothCauchyKernel_mul_of_integrable hε hg ζ)

theorem smoothCauchyOp_sub_of_integrable {Γ : Set ℂ} {ε : ℝ} (hε : 0 < ε) {f g : ℂ → ℂ}
    (hf : Integrable f (curveArcLengthMeasure Γ))
    (hg : Integrable g (curveArcLengthMeasure Γ)) (ζ : ℂ) :
    smoothCauchyOp Γ ε (fun η ↦ f η - g η) ζ =
      smoothCauchyOp Γ ε f ζ - smoothCauchyOp Γ ε g ζ := by
  simp only [smoothCauchyOp_def, mul_sub]
  exact integral_sub (integrable_smoothCauchyKernel_mul_of_integrable hε hf ζ)
    (integrable_smoothCauchyKernel_mul_of_integrable hε hg ζ)

/-- For every integrable density $f \in L^1(\sigma_\Gamma)$ and $\varepsilon > 0$,
`smoothCauchyOp Γ ε f` is continuous on $\mathbb{C}$. -/
theorem continuous_smoothCauchyOp {Γ : Set ℂ} {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℂ}
    (hf : Integrable f (curveArcLengthMeasure Γ)) :
    Continuous (smoothCauchyOp Γ ε f) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun η ↦ ε⁻¹ * ‖f η‖) ?_ ?_
    (hf.norm.const_mul ε⁻¹) ?_
  · intro ζ
    exact (integrable_smoothCauchyKernel_mul_of_integrable hε hf ζ).aestronglyMeasurable
  · intro ζ
    refine Filter.Eventually.of_forall fun η ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_smoothCauchyKernel_le_inv_eps hε _) (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun η ↦ ?_
    exact ((continuous_smoothCauchyKernel hε).comp (continuous_const.sub continuous_id)).mul
      continuous_const

/-- Maximal smooth truncated Cauchy operator above scale $\varepsilon_0$ on $\Gamma$. -/
noncomputable def smoothCauchyMaxOp (Γ : Set ℂ) (ε₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : ε₀ ≤ ε), ‖smoothCauchyOp Γ ε f ζ‖ₑ

theorem smoothCauchyMaxOp_def (Γ : Set ℂ) (ε₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    smoothCauchyMaxOp Γ ε₀ f ζ =
      ⨆ (ε : ℝ) (_ : ε₀ ≤ ε), ‖smoothCauchyOp Γ ε f ζ‖ₑ :=
  rfl

@[simp]
theorem smoothCauchyMaxOp_zero (Γ : Set ℂ) (ε₀ : ℝ) (ζ : ℂ) :
    smoothCauchyMaxOp Γ ε₀ 0 ζ = 0 := by
  simp [smoothCauchyMaxOp_def]

theorem enorm_smoothCauchyOp_le_smoothCauchyMaxOp (Γ : Set ℂ) {ε₀ ε : ℝ} (hε : ε₀ ≤ ε)
    (f : ℂ → ℂ) (ζ : ℂ) :
    ‖smoothCauchyOp Γ ε f ζ‖ₑ ≤ smoothCauchyMaxOp Γ ε₀ f ζ :=
  le_iSup₂ (f := fun ε (_ : ε₀ ≤ ε) ↦ ‖smoothCauchyOp Γ ε f ζ‖ₑ) ε hε

theorem smoothCauchyMaxOp_add_le {Γ : Set ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f g : ℂ → ℂ}
    (hf : Integrable f (curveArcLengthMeasure Γ))
    (hg : Integrable g (curveArcLengthMeasure Γ)) (ζ : ℂ) :
    smoothCauchyMaxOp Γ ε₀ (fun η ↦ f η + g η) ζ ≤
      smoothCauchyMaxOp Γ ε₀ f ζ + smoothCauchyMaxOp Γ ε₀ g ζ := by
  rw [smoothCauchyMaxOp_def]
  refine iSup₂_le fun ε hε₀ε ↦ ?_
  rw [smoothCauchyOp_add_of_integrable (hε₀.trans_le hε₀ε) hf hg ζ]
  exact (eNorm_add_le _ _).trans (add_le_add
    (enorm_smoothCauchyOp_le_smoothCauchyMaxOp Γ hε₀ε f ζ)
    (enorm_smoothCauchyOp_le_smoothCauchyMaxOp Γ hε₀ε g ζ))

theorem lowerSemicontinuous_smoothCauchyMaxOp {Γ : Set ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : ℂ → ℂ}
    (hf : Integrable f (curveArcLengthMeasure Γ)) :
    LowerSemicontinuous (smoothCauchyMaxOp Γ ε₀ f) := by
  have heq : smoothCauchyMaxOp Γ ε₀ f =
      fun ζ ↦ ⨆ ε : {ε : ℝ // ε₀ ≤ ε}, ‖smoothCauchyOp Γ ε.val f ζ‖ₑ := by
    ext ζ; simp [smoothCauchyMaxOp_def, iSup_subtype']
  rw [heq]
  refine lowerSemicontinuous_iSup fun ε ↦ ?_
  exact (continuous_eNorm.comp
    (continuous_smoothCauchyOp (hε₀.trans_le ε.property) hf)).lowerSemicontinuous

theorem measurable_smoothCauchyMaxOp {Γ : Set ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : ℂ → ℂ}
    (hf : Integrable f (curveArcLengthMeasure Γ)) :
    Measurable (smoothCauchyMaxOp Γ ε₀ f) :=
  (lowerSemicontinuous_smoothCauchyMaxOp hε₀ hf).measurable

/-- Uniform upper bound `smoothCauchyMaxOp Γ ε₀ f ζ ≤ ε₀⁻¹ * ∫ ‖f‖`. -/
theorem smoothCauchyMaxOp_le_inv_eps_mul {Γ : Set ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : ℂ → ℂ}
    (ζ : ℂ) :
    smoothCauchyMaxOp Γ ε₀ f ζ ≤
      ENNReal.ofReal ε₀⁻¹ * ∫⁻ η, ‖f η‖ₑ ∂curveArcLengthMeasure Γ := by
  rw [smoothCauchyMaxOp_def]
  refine iSup₂_le fun ε hε₀ε ↦ ?_
  have hε : 0 < ε := hε₀.trans_le hε₀ε
  calc ‖smoothCauchyOp Γ ε f ζ‖ₑ
      ≤ ∫⁻ η, ‖smoothCauchyKernel ε (η - ζ) * f η‖ₑ ∂curveArcLengthMeasure Γ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ η, ENNReal.ofReal ε₀⁻¹ * ‖f η‖ₑ ∂curveArcLengthMeasure Γ := by
        refine lintegral_mono fun η ↦ ?_
        rw [eNorm_mul]
        refine mul_le_mul_left ?_ _
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          ((norm_smoothCauchyKernel_le_inv_eps hε _).trans (inv_anti₀ hε₀ hε₀ε))
    _ = ENNReal.ofReal ε₀⁻¹ * ∫⁻ η, ‖f η‖ₑ ∂curveArcLengthMeasure Γ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Tail decay of `smoothCauchyMaxOp` outside the support of $f$. -/
theorem smoothCauchyMaxOp_le_of_supp {Γ : Set ℂ} {ε₀ R₀ : ℝ} {f : ℂ → ℂ}
    (hsupp : ∀ η : ℂ, R₀ < ‖η‖ → f η = 0) {ζ : ℂ} (hζ : R₀ < ‖ζ‖) :
    smoothCauchyMaxOp Γ ε₀ f ζ ≤
      ENNReal.ofReal (‖ζ‖ - R₀)⁻¹ * ∫⁻ η, ‖f η‖ₑ ∂curveArcLengthMeasure Γ := by
  rw [smoothCauchyMaxOp_def]
  refine iSup₂_le fun ε _ ↦ ?_
  calc ‖smoothCauchyOp Γ ε f ζ‖ₑ
      ≤ ∫⁻ η, ‖smoothCauchyKernel ε (η - ζ) * f η‖ₑ ∂curveArcLengthMeasure Γ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ η, ENNReal.ofReal (‖ζ‖ - R₀)⁻¹ * ‖f η‖ₑ ∂curveArcLengthMeasure Γ := by
        refine lintegral_mono fun η ↦ ?_
        by_cases hη : R₀ < ‖η‖
        · simp [hsupp η hη]
        · push Not at hη
          rw [eNorm_mul]
          refine mul_le_mul_left ?_ _
          rw [← ofReal_norm]
          have hdist : ‖ζ‖ - R₀ ≤ ‖η - ζ‖ := by
            have h1 : ‖ζ‖ - ‖η‖ ≤ ‖ζ - η‖ := norm_sub_norm_le ζ η
            rw [norm_sub_rev] at h1
            linarith
          exact ENNReal.ofReal_le_ofReal
            ((norm_smoothCauchyKernel_le_inv ε _).trans (inv_anti₀ (sub_pos.mpr hζ) hdist))
    _ = ENNReal.ofReal (‖ζ‖ - R₀)⁻¹ * ∫⁻ η, ‖f η‖ₑ ∂curveArcLengthMeasure Γ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Finiteness of `∫⁻ ζ, smoothCauchyMaxOp Γ ε₀ f ζ ^ p ∂σ_Γ` for any compactly supported
integrable $f$, $\varepsilon_0 > 0$, and $p > 1$. -/
theorem lintegral_rpow_smoothCauchyMaxOp_lt_top {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {ε₀ R₀ p : ℝ} (hε₀ : 0 < ε₀) (hp : 1 < p)
    {f : ℂ → ℂ} (hf : Integrable f (curveArcLengthMeasure Γ))
    (hsupp : ∀ η : ℂ, R₀ < ‖η‖ → f η = 0) :
    ∫⁻ ζ, smoothCauchyMaxOp Γ ε₀ f ζ ^ p ∂curveArcLengthMeasure Γ < ⊤ := by
  let μ := curveArcLengthMeasure Γ
  have hD_pos : 0 < D := (isAhlforsDavidOneRegularSet_iff.mp hΓ).pos_constant
  set R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₀_le : R₀ ≤ R₁ := le_max_left _ _
  have hsupp' : ∀ η : ℂ, R₁ < ‖η‖ → f η = 0 := fun η hη ↦ hsupp η (hR₀_le.trans_lt hη)
  set I₁ : ℝ≥0∞ := ∫⁻ η, ‖f η‖ₑ ∂μ
  have hI₁_lt : I₁ < ⊤ := hf.2
  have hp_pos : 0 < p := by linarith
  set B : Set ℂ := Metric.closedBall (0 : ℂ) (2 * R₁)
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  rw [← lintegral_add_compl _ hB_meas]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hle : ∫⁻ ζ in B, smoothCauchyMaxOp Γ ε₀ f ζ ^ p ∂μ ≤
        (ENNReal.ofReal ε₀⁻¹ * I₁) ^ p * μ B := by
      calc ∫⁻ ζ in B, smoothCauchyMaxOp Γ ε₀ f ζ ^ p ∂μ
          ≤ ∫⁻ _ in B, (ENNReal.ofReal ε₀⁻¹ * I₁) ^ p ∂μ :=
            setLIntegral_mono' hB_meas fun ζ _ ↦
              ENNReal.rpow_le_rpow (smoothCauchyMaxOp_le_inv_eps_mul hε₀ ζ) hp_pos.le
        _ = (ENNReal.ofReal ε₀⁻¹ * I₁) ^ p * μ B := setLIntegral_const _ _
    have hμB : μ B < ⊤ :=
      (curveArcLengthMeasure_closedBall_le hΓ 0 (by positivity)).trans_lt ENNReal.ofReal_lt_top
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₁_lt).ne) hμB)
  · have hBc : Bᶜ = {ζ : ℂ | 2 * R₁ < dist ζ 0} := by
      ext ζ; simp [B, Metric.mem_closedBall]
    have hle : ∫⁻ ζ in Bᶜ, smoothCauchyMaxOp Γ ε₀ f ζ ^ p ∂μ ≤
        (2 * I₁) ^ p * ∫⁻ ζ in {ζ : ℂ | 2 * R₁ < dist ζ 0},
          ENNReal.ofReal (dist ζ 0 ^ (-p)) ∂μ := by
      rw [hBc, ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp_pos.le
        (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hI₁_lt).ne).ne]
      refine setLIntegral_mono'
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
        fun ζ hζ ↦ ?_
      have hdist : 2 * R₁ < ‖ζ‖ := by simpa [dist_zero_right] using hζ
      have hζ_pos : 0 < ‖ζ‖ := by linarith
      have hsub_ge : ‖ζ‖ / 2 ≤ ‖ζ‖ - R₁ := by linarith
      have h1 : smoothCauchyMaxOp Γ ε₀ f ζ ≤ (2 * I₁) * ENNReal.ofReal (‖ζ‖⁻¹) := by
        calc smoothCauchyMaxOp Γ ε₀ f ζ
            ≤ ENNReal.ofReal (‖ζ‖ - R₁)⁻¹ * I₁ :=
              smoothCauchyMaxOp_le_of_supp hsupp' (by linarith)
          _ ≤ ENNReal.ofReal (‖ζ‖ / 2)⁻¹ * I₁ :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) hsub_ge)) _
          _ = (2 * I₁) * ENNReal.ofReal ‖ζ‖⁻¹ := by
              rw [inv_div, div_eq_mul_inv, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
              ring
      calc smoothCauchyMaxOp Γ ε₀ f ζ ^ p
          ≤ ((2 * I₁) * ENNReal.ofReal ‖ζ‖⁻¹) ^ p := ENNReal.rpow_le_rpow h1 hp_pos.le
        _ = (2 * I₁) ^ p * ENNReal.ofReal (dist ζ 0 ^ (-p)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (norm_nonneg _)) hp_pos.le,
              Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), dist_zero_right]
    have htail : ∫⁻ ζ in {ζ : ℂ | 2 * R₁ < dist ζ 0},
        ENNReal.ofReal (dist ζ 0 ^ (-p)) ∂μ ≤
        ENNReal.ofReal (64 * D) *
          ENNReal.ofReal (2 ^ (1 : ℝ) / (1 - 2 ^ (1 - p)) * (2 * R₁) ^ (1 - p)) := by
      refine TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (A := ENNReal.ofReal (64 * D))
        (n := 1) (s := p) (R := 2 * R₁) (fun r hr ↦ ?_) hp (by positivity)
      rw [Real.rpow_one, ← ENNReal.ofReal_mul (by positivity)]
      exact curveArcLengthMeasure_ball_le hΓ 0 (lt_trans (by positivity) hr).le
    have hconst_lt : (2 * I₁) ^ p < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg hp_pos.le (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hI₁_lt).ne
    exact hle.trans_lt (ENNReal.mul_lt_top hconst_lt
      (htail.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)))

/-- Pointwise comparison between the sharp $\varepsilon$-truncated Cauchy integral and
`smoothCauchyOp Γ ε f`: their difference is controlled everywhere by
$256 D \, M_{\sigma_\Gamma} f$. -/
theorem enorm_sharpCauchy_sub_smoothCauchyOp_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℂ}
    (hf : Integrable f (curveArcLengthMeasure Γ)) (ζ : ℂ) :
    ‖(∫ η in (Metric.closedBall ζ ε)ᶜ, f η / (η - ζ) ∂curveArcLengthMeasure Γ) -
        smoothCauchyOp Γ ε f ζ‖ₑ ≤
      ENNReal.ofReal (256 * D) * TauCeti.maximalFunction (curveArcLengthMeasure Γ) f ζ := by
  let μ := curveArcLengthMeasure Γ
  have hD_pos : 0 < D := (isAhlforsDavidOneRegularSet_iff.mp hΓ).pos_constant
  have hcompl_meas : MeasurableSet (Metric.closedBall ζ ε)ᶜ :=
    isClosed_closedBall.isOpen_compl.measurableSet
  have hsharp_int : Integrable
      ((Metric.closedBall ζ ε)ᶜ.indicator (fun η ↦ f η / (η - ζ))) μ := by
    refine (hf.norm.const_mul ε⁻¹).mono' ?_ (Filter.Eventually.of_forall fun η ↦ ?_)
    · have hmeas_div : AEStronglyMeasurable (fun η : ℂ ↦ f η / (η - ζ)) μ := by
        simp_rw [div_eq_mul_inv]
        exact hf.aestronglyMeasurable.mul
          (continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable
      exact hmeas_div.indicator hcompl_meas
    · by_cases hη : η ∈ (Metric.closedBall ζ ε)ᶜ
      · rw [Set.indicator_of_mem hη, norm_div, div_eq_mul_inv, mul_comm]
        have hgt : ε < ‖η - ζ‖ := by
          simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm] using hη
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hgt.le) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hη, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg _)
  have hdiff_eq :
      (∫ η in (Metric.closedBall ζ ε)ᶜ, f η / (η - ζ) ∂μ) - smoothCauchyOp Γ ε f ζ =
        ∫ η, ((Metric.closedBall ζ ε)ᶜ.indicator (fun η ↦ f η / (η - ζ)) η -
          smoothCauchyKernel ε (η - ζ) * f η) ∂μ := by
    rw [← integral_indicator hcompl_meas, smoothCauchyOp_def,
      integral_sub hsharp_int (integrable_smoothCauchyKernel_mul_of_integrable hε hf ζ)]
  rw [hdiff_eq]
  have hball_lt_top : μ (Metric.ball ζ (2 * ε)) ≠ ∞ :=
    ((curveArcLengthMeasure_ball_le hΓ ζ (by positivity)).trans_lt ENNReal.ofReal_lt_top).ne
  calc ‖∫ η, ((Metric.closedBall ζ ε)ᶜ.indicator (fun η ↦ f η / (η - ζ)) η -
          smoothCauchyKernel ε (η - ζ) * f η) ∂μ‖ₑ
      ≤ ∫⁻ η, ‖(Metric.closedBall ζ ε)ᶜ.indicator (fun η ↦ f η / (η - ζ)) η -
          smoothCauchyKernel ε (η - ζ) * f η‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ η, (Metric.ball ζ (2 * ε)).indicator
          (fun η ↦ ENNReal.ofReal (2 * ε⁻¹) * ‖f η‖ₑ) η ∂μ := by
        refine lintegral_mono fun η ↦ ?_
        by_cases hsmall : ‖η - ζ‖ ≤ ε
        · have hnot : η ∉ (Metric.closedBall ζ ε)ᶜ := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hsmall
          rw [Set.indicator_of_notMem hnot, smoothCauchyKernel_of_norm_le hε hsmall]
          simp
        · push Not at hsmall
          by_cases hbig : 2 * ε ≤ ‖η - ζ‖
          · have hmem : η ∈ (Metric.closedBall ζ ε)ᶜ := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hsmall
            rw [Set.indicator_of_mem hmem, smoothCauchyKernel_of_two_mul_le hε hbig,
              div_eq_inv_mul, sub_self, eNorm_zero]
            exact zero_le
          · push Not at hbig
            have hmemB : η ∈ Metric.ball ζ (2 * ε) := by
              simpa [Metric.mem_ball, dist_eq_norm] using hbig
            have hmemC : η ∈ (Metric.closedBall ζ ε)ᶜ := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hsmall
            rw [Set.indicator_of_mem hmemB, Set.indicator_of_mem hmemC, div_eq_inv_mul,
              ← sub_mul, eNorm_mul]
            refine mul_le_mul_left ?_ _
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ‖(η - ζ)⁻¹ - smoothCauchyKernel ε (η - ζ)‖
                ≤ ‖(η - ζ)⁻¹‖ + ‖smoothCauchyKernel ε (η - ζ)‖ := norm_sub_le _ _
              _ ≤ ε⁻¹ + ε⁻¹ := by
                  rw [norm_inv]
                  exact add_le_add (inv_anti₀ hε hsmall.le)
                    (norm_smoothCauchyKernel_le_inv_eps hε _)
              _ = 2 * ε⁻¹ := by ring
    _ = ENNReal.ofReal (2 * ε⁻¹) * ∫⁻ η in Metric.ball ζ (2 * ε), ‖f η‖ₑ ∂μ := by
        rw [lintegral_indicator measurableSet_ball,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * ε⁻¹) *
          (μ (Metric.ball ζ (2 * ε)) * TauCeti.maximalFunction μ f ζ) :=
        mul_le_mul_right (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hball_lt_top) _
    _ ≤ ENNReal.ofReal (2 * ε⁻¹) *
          (ENNReal.ofReal (64 * D * (2 * ε)) * TauCeti.maximalFunction μ f ζ) :=
        mul_le_mul_right (mul_le_mul_left (curveArcLengthMeasure_ball_le hΓ ζ (by positivity)) _) _
    _ = ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ f ζ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp; ring

end Complex
