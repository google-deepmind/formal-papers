/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.DeGiorgi
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.SpecificLimits.FastGeometric

/-!
# De Giorgi Classes: Density Decay, Local Lower Bounds, and Expansion of Positivity

Formalizes measure-to-pointwise estimates for $DG^-_p$ classes on Euclidean balls
(Ladyzhenskaya–Ural'tseva, Chapter 2, Lemmas 6.2–6.3 and radial expansion of positivity).

## Main declarations

* `PDE.exists_deGiorgi_density_decay_ball`: De Giorgi density decay lemma on balls
  (Ladyzhenskaya–Ural'tseva, Ch. 2, Lemma 6.2).
* `PDE.exists_deGiorgi_lowerBound_ball`: De Giorgi local lower bound lemma on balls from
  smallness of the sublevel set (Ladyzhenskaya–Ural'tseva, Ch. 2, Lemma 6.3).
* `PDE.exists_deGiorgi_quarter_lowerBound_ball`: quarter-ball lower bound combining density
  decay and the local lower bound lemma.
* `PDE.exists_deGiorgi_expansion_of_positivity_ball`: expansion of positivity from a half-ball
  to the full ball via 16-step radial ball chaining and a countable dense center cover.

## References

* Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva, *A note on the weak Harnack
  inequality for unbounded minimizers of elliptic functionals with generalized Orlicz growth*,
  arXiv:2304.04499 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient NNReal

/-! ### Measure scaling, Lp conversion, and Holder helpers -/

private lemma volume_real_ball_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

private lemma volume_real_ball_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

private lemma volume_real_ball_div_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.real (ball x a) / volume.real (ball y b) = (a / b) ^ n := by
  rw [volume_real_ball_eq x ha, volume_real_ball_eq y hb, div_pow]
  field_simp [(volume_real_ball_pos (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne',
    pow_ne_zero n hb.ne']

private lemma toReal_eLpNorm_rpow_eq_integral_norm_rpow {G : Type*} [NormedAddCommGroup G]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 0 < p)
    {f : α → G} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp) ENNReal.ofReal_ne_top
  have h1 : eLpNorm (fun x ↦ ‖f x‖ ^ p) 1 μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    simpa using eLpNorm_norm_rpow (p := (1 : ℝ≥0∞)) f hf.aestronglyMeasurable hp
  rw [ENNReal.toReal_rpow, ← h1, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

private lemma setIntegral_norm_le_rpow_mul_measureReal_rpow {G α : Type*} [NormedAddCommGroup G]
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    (S : Set α) {g : α → G} (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫ x in S, ‖g x‖ ∂μ ≤ (∫ x, ‖g x‖ ^ p ∂μ) ^ (1 / p) * (μ.real S) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hhol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1p hg.aestronglyMeasurable.restrict
    (μ := μ.restrict S)
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable.restrict,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hg.integrable h1p).integrableOn,
    show (μ.restrict S) Set.univ = μ S by simp] at hhol
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg
      (by rw [div_one, one_div, sub_nonneg]; exact inv_le_one_of_one_le₀ hp.le)
      (measure_ne_top μ S))) (hhol.trans (mul_le_mul_of_nonneg_right
      (eLpNorm_mono_measure g Measure.restrict_le_self) (by simp)))
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← measureReal_def, show (eLpNorm g (ENNReal.ofReal p) μ).toReal =
      (∫ x, ‖g x‖ ^ p ∂μ) ^ (1 / p) by
    rw [← toReal_eLpNorm_rpow_eq_integral_norm_rpow hp0 hg, one_div,
      Real.rpow_rpow_inv ENNReal.toReal_nonneg hp0.ne']] at hreal
  simpa only [one_div, inv_one] using hreal

/-! ### 1. De Giorgi Density Decay Lemma (Ladyzhenskaya–Ural'tseva Ch. 2, Lemma 6.2) -/

/-- **De Giorgi density decay lemma on balls**
(Ladyzhenskaya–Ural'tseva, Ch. 2, Lemma 6.2). -/
theorem exists_deGiorgi_density_decay_ball {n : ℕ}
    {p q Γ α₀ θ : ℝ} (hp : 1 < p) (hΓ : 0 ≤ Γ)
    (hα₀ : α₀ ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1) :
    ∃ J : ℕ, 0 < J ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r m₀ : ℝ}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))},
        0 < r → ball x₀ r ⊆ (Ω : Set _) → 0 < m₀ →
        ∀ (u : W1p volume Ω 1),
          (∀ j < J, let m := m₀ / 2 ^ j
            MemLp (fun x ↦ {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
              (ENNReal.ofReal p) (volume.restrict (ball x₀ (r / 2)))) →
          (∀ j < J, let m := m₀ / 2 ^ j
            ∫ x in ball x₀ (r / 2),
              ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p ∂volume ≤
              Γ * (1 / 2 : ℝ) ^ (-q) * (m / r) ^ p *
                (volume.restrict (ball x₀ r)).real {x | W1p.value u x < m}) →
          α₀ * volume.real (ball x₀ (r / 2)) ≤
            (volume.restrict (ball x₀ (r / 2))).real {x | m₀ ≤ W1p.value u x} →
          (volume.restrict (ball x₀ (r / 2))).real {x | W1p.value u x < m₀ / 2 ^ J} ≤
            θ * volume.real (ball x₀ (r / 2)) := by
  have hα₀_pos : 0 < α₀ := hα₀.1; have hp0 : 0 < p := zero_lt_one.trans hp
  let p' : ℝ := p / (p - 1); have hp' : 0 < p' := div_pos hp0 (sub_pos.2 hp)
  let K₀ : ℝ := (2 : ℝ) ^ n * (((Γ + 1) * (2 : ℝ) ^ (q + n)) ^ (1 / p))
  have hK₀ : 0 < K₀ := by positivity
  let C₀ : ℝ := (K₀ / (α₀ / 2)) ^ p'; let J : ℕ := Nat.ceil (C₀ / θ ^ p') + 1
  refine ⟨J, Nat.succ_pos _, ?_⟩
  intro x₀ r m₀ Ω hr hball hm₀ u hmem henergy halpha
  set B : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ (r / 2)
  set ν : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict B
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hBpos : 0 < volume.real B := volume_real_ball_pos x₀ (half_pos hr)
  have hBr : volume.real (ball x₀ r) = (2 : ℝ) ^ n * volume.real B := by
    have hdiv := volume_real_ball_div_eq x₀ x₀ hr (half_pos hr)
    rw [show r / (r / 2) = 2 by field_simp] at hdiv; exact (div_eq_iff hBpos.ne').1 hdiv
  let A_J : Set (EuclideanSpace ℝ (Fin n)) := {x | W1p.value u x < m₀ / 2 ^ J}
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ {x | m₀ / 2 ^ (j + 1) < W1p.value u x ∧ W1p.value u x < m₀ / 2 ^ j}
  have hm_meas : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦
    (measurableSet_lt measurable_const hm_meas).inter (measurableSet_lt hm_meas measurable_const)
  have hstep : ∀ j ∈ Finset.range J,
      C₀⁻¹ * (ν.real A_J / volume.real B) ^ p' ≤ ν.real (S j) / volume.real B := by
    intro j hj'; have hj : j < J := Finset.mem_range.1 hj'
    set m : ℝ := m₀ / 2 ^ j; set m₁ : ℝ := m₀ / 2 ^ (j + 1)
    have hm : 0 < m := div_pos hm₀ (pow_pos two_pos j)
    have hiso := W1p.sub_mul_measureReal_mul_measureReal_le_of_ball_subset (mu := volume)
      (c := x₀) (R := r / 2) (half_pos hr).le
      ((ball_subset_ball (half_le_self hr.le)).trans hball) u (div_lt_div_of_pos_left hm₀
        (pow_pos two_pos j) (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self j)))
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      {x | W1p.value u x < m}.indicator (W1p.gradient u)
    have hIeq : ∫ x in S j, ‖W1p.gradient u x‖ ∂ν = ∫ x in S j, ‖g x‖ ∂ν := setIntegral_congr_fun
      (hS_meas j) fun x hx ↦ by simp [g, indicator_of_mem (s := {x | W1p.value u x < m}) hx.2]
    have hBrm : (volume.restrict (ball x₀ r)).real {x | W1p.value u x < m} ≤
        (2 : ℝ) ^ n * volume.real B := by
      rw [← hBr, measureReal_restrict_apply (measurableSet_lt hm_meas measurable_const),
        measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have hint_bound : ∫ x in B, ‖g x‖ ^ p ∂volume ≤
        (Γ + 1) * (2 : ℝ) ^ (q + n) * (m / r) ^ p * volume.real B := by
      refine (henergy j hj).trans ?_
      rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
      refine (show Γ * (2 : ℝ) ^ q * (m / r) ^ p *
          (volume.restrict (ball x₀ r)).real {x | W1p.value u x < m} ≤
          (Γ + 1) * (2 : ℝ) ^ q * (m / r) ^ p * ((2 : ℝ) ^ n * volume.real B) by
        gcongr; linarith).trans_eq ?_
      rw [← Real.rpow_natCast (2 : ℝ) n, Real.rpow_add two_pos]; ring
    have hrhs1 : (∫ x in B, ‖g x‖ ^ p ∂volume) ^ (1 / p) ≤
        ((Γ + 1) * (2 : ℝ) ^ (q + n)) ^ (1 / p) * (m / r) * volume.real B ^ (1 / p) := by
      refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_bound
        (one_div_nonneg.2 hp0.le)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hBpos.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (div_nonneg hm.le hr.le), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hdiv : (α₀ / 2) / K₀ * (ν.real A_J / volume.real B) ≤
        (ν.real (S j) / volume.real B) ^ (1 - 1 / p) := by
      have hlow1 : α₀ * volume.real B ≤ ν.real {x | m ≤ W1p.value u x} := halpha.trans
        (measureReal_mono (fun x hx ↦ (div_le_self hm₀.le (one_le_pow₀ one_le_two)).trans hx)
          (measure_ne_top ν _))
      have hlow2 : ν.real A_J ≤ ν.real {x | W1p.value u x ≤ m₁} :=
        measureReal_mono (fun x hx ↦ (lt_of_lt_of_le hx (div_le_div_of_nonneg_left hm₀.le
          (pow_pos two_pos _) (pow_le_pow_right₀ one_le_two hj))).le) (measure_ne_top ν _)
      have hconst : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (2 * (r / 2)) ^ (finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1) =
          (2 : ℝ) ^ n * volume.real B * r := by
        rw [show 2 * (r / 2) = r by ring, finrank_euclideanSpace_fin, pow_succ, ← mul_assoc,
          mul_comm (volume.real _), ← volume_real_ball_eq x₀ hr, hBr]
      rw [div_mul_eq_mul_div, div_le_iff₀ hK₀, ← mul_le_mul_iff_left₀
        (by positivity : 0 < m * volume.real B ^ 2)]
      calc (α₀ / 2 * (ν.real A_J / volume.real B)) * (m * volume.real B ^ 2)
          = (m / 2) * (α₀ * volume.real B) * ν.real A_J := by field_simp [hBpos.ne']
        _ ≤ (m - m₁) * ν.real {x | m ≤ W1p.value u x} * ν.real {x | W1p.value u x ≤ m₁} := by
            rw [show m - m₁ = m / 2 by simp [m₁, m, pow_succ, div_div]; ring]; gcongr
        _ ≤ _ := hiso
        _ = (2 : ℝ) ^ n * volume.real B * r * ∫ x in S j, ‖g x‖ ∂ν := by rw [hconst, hIeq]
        _ ≤ (2 : ℝ) ^ n * volume.real B * r * ((((Γ + 1) * (2 : ℝ) ^ (q + n)) ^ (1 / p) *
              (m / r) * volume.real B ^ (1 / p)) * ν.real (S j) ^ (1 - 1 / p)) := by
            gcongr; exact (setIntegral_norm_le_rpow_mul_measureReal_rpow hp (S j)
              (hmem j hj)).trans (mul_le_mul_of_nonneg_right hrhs1 (by positivity))
        _ = ((ν.real (S j) / volume.real B) ^ (1 - 1 / p) * K₀) * (m * volume.real B ^ 2) := by
            have hBp : volume.real B ^ (1 / p) =
                volume.real B / volume.real B ^ (1 - 1 / p) := by
              rw [eq_div_iff (Real.rpow_pos_of_pos hBpos _).ne', ← Real.rpow_add hBpos,
                add_sub_cancel, Real.rpow_one]
            rw [hBp, Real.div_rpow measureReal_nonneg hBpos.le]
            simp only [K₀]; field_simp [hr.ne', (Real.rpow_pos_of_pos hBpos _).ne']
    have hpow := Real.rpow_le_rpow (by positivity) hdiv hp'.le
    rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      show (1 - 1 / p) * p' = 1 by simp only [p']; field_simp [hp0.ne', (sub_pos.2 hp).ne'],
      Real.rpow_one, show ((α₀ / 2) / K₀) ^ p' = C₀⁻¹ by
        rw [← Real.inv_rpow (by positivity), inv_div]] at hpow
  have hsum_lhs : (J : ℝ) * C₀⁻¹ * (ν.real A_J / volume.real B) ^ p' ≤
      ∑ j ∈ Finset.range J, ν.real (S j) / volume.real B := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using Finset.sum_le_sum hstep
  have hdisj : ((Finset.range J : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hij
    wlog hlt : i < j generalizing i j
    · exact (this hj hi hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    exact disjoint_left.2 fun x hxi hxj ↦ by
      linarith [hxi.1, hxj.2, div_le_div_of_nonneg_left hm₀.le (pow_pos two_pos (i + 1))
        (pow_le_pow_right₀ one_le_two hlt)]
  have hsum_rhs : ∑ j ∈ Finset.range J, ν.real (S j) / volume.real B ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hBpos,
      ← measureReal_biUnion_finset hdisj (fun j _ ↦ hS_meas j) (fun j _ ↦ measure_ne_top ν _)]
    exact (measureReal_mono (subset_univ _) (measure_ne_top ν _)).trans_eq
      (by simp [ν, measureReal_def])
  have hJbound : (ν.real A_J / volume.real B) ^ p' ≤ θ ^ p' := by
    have hJpos : (0 : ℝ) < J := Nat.cast_pos.2 (Nat.succ_pos _)
    have hC₀ : 0 < C₀ := Real.rpow_pos_of_pos (div_pos hK₀ (div_pos hα₀.1 two_pos)) p'
    have hmul := mul_le_mul_of_nonneg_left (hsum_lhs.trans hsum_rhs) (div_pos hC₀ hJpos).le
    rw [show C₀ / J * ((J : ℝ) * C₀⁻¹ * (ν.real A_J / volume.real B) ^ p') =
        (ν.real A_J / volume.real B) ^ p' by field_simp [hJpos.ne', hC₀.ne'], mul_one] at hmul
    have hJceil : C₀ / θ ^ p' ≤ J := (Nat.le_ceil _).trans (by simp [J])
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hθ.1 p')] at hJceil
    exact hmul.trans ((div_le_iff₀ hJpos).2 (by linarith [mul_comm (θ ^ p') (J : ℝ)]))
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg measureReal_nonneg hBpos.le) _)
    hJbound (one_div_nonneg.2 hp'.le)
  rwa [← Real.rpow_mul (div_nonneg measureReal_nonneg hBpos.le), ← Real.rpow_mul hθ.1.le,
    mul_one_div_cancel hp'.ne', Real.rpow_one, Real.rpow_one, div_le_iff₀ hBpos] at hfinal

/-! ### 2. De Giorgi Lower Bound Lemma (Ladyzhenskaya–Ural'tseva Ch. 2, Lemma 6.3) -/

private lemma exists_negTrunc_w1p {n : ℕ} {p : ℝ} (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R₀ l : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hball : ball x₀ R₀ ⊆ (Ω : Set _)) (hl : 0 ≤ l) (u : W1p volume Ω 1)
    (hu_nn : ∀ᵐ x ∂volume.restrict (ball x₀ R₀), 0 ≤ W1p.value u x)
    (hmem : MemLp (fun x ↦ {x | W1p.value u x < l}.indicator (W1p.gradient u) x)
      (ENNReal.ofReal p) (volume.restrict (ball x₀ R₀))) :
    let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ R₀, isOpen_ball⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ v : W1p volume U (ENNReal.ofReal p),
      (∀ᵐ x ∂volume.restrict (ball x₀ R₀), W1p.value v x = max (l - W1p.value u x) 0) ∧
      (∀ᵐ x ∂volume.restrict (ball x₀ R₀),
        W1p.gradient v x = -{x | W1p.value u x < l}.indicator (W1p.gradient u) x) := by
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ R₀, isOpen_ball⟩
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top.ne : volume (ball x₀ R₀) ≠ ⊤)
  let u₀ : W1p volume U 1 := W1p.restrictL hball u
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (l - W1p.value u x) 0
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ -{x | W1p.value u x < l}.indicator (W1p.gradient u) x
  have hv_r : W1p.value u₀ =ᵐ[volume.restrict U] W1p.value u := W1p.value_restrictL_ae hball u
  have hg_r : W1p.gradient u₀ =ᵐ[volume.restrict U] W1p.gradient u :=
    W1p.gradient_restrictL_ae hball u
  have hw_mem : MemLp w (ENNReal.ofReal p) (volume.restrict U) :=
    (memLp_const l).of_le (((continuous_const.sub continuous_id).max
      continuous_const).comp_aestronglyMeasurable ((Lp.aestronglyMeasurable
        (W1p.value u)).mono_measure (Measure.restrict_mono hball le_rfl)))
      (hu_nn.mono fun x hx ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
        Real.norm_eq_abs, abs_of_nonneg hl]; exact max_le (by linarith) hl)
  have hDg_mem : MemLp (fun x ↦ innerSL ℝ (g x)) (ENNReal.ofReal p) (volume.restrict U) :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).comp_memLp' hmem.neg
  have hval_ae : (fun x ↦ max (W1p.value (-u₀) x - -l) 0) =ᵐ[volume.restrict U] w := by
    filter_upwards [W1p.value_neg_ae u₀, hv_r] with x h1 h2
    simp only [w, h1, Pi.neg_apply, h2, sub_neg_eq_add]; ring_nf
  have hgrad_ae :
      (fun x ↦ innerSL ℝ ({x | -l < W1p.value (-u₀) x}.indicator (W1p.gradient (-u₀)) x))
        =ᵐ[volume.restrict U] fun x ↦ innerSL ℝ (g x) := by
    have hneg : ⇑(W1p.gradient (-u₀)) =ᵐ[volume.restrict U] -⇑(W1p.gradient u₀) := by
      rw [map_neg W1p.gradient u₀]; exact Lp.coeFn_neg (W1p.gradient u₀)
    filter_upwards [W1p.value_neg_ae u₀, hv_r, hneg, hg_r] with x hv1 hv2 hg1 hg2
    congr 1; simp only [g, Set.indicator_apply, Set.mem_ofPred_eq, hv1, Pi.neg_apply, hv2,
      hg1, hg2, neg_lt_neg_iff]; split_ifs <;> simp
  have hweak := ((W1p.hasWeakFDerivOn_posPartAbove (mu := volume) (Omega := U) (p := 1)
    ENNReal.one_ne_top (-l) (-u₀)).congr_ae hval_ae).congr_ae_deriv hgrad_ae
  obtain ⟨v, hv_val, hv_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hw_mem hDg_mem hweak
  exact ⟨v, hv_val, hv_grad.mono fun x hx ↦ hx.trans (ext_inner_right ℝ fun y ↦ by
    rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply])⟩

private lemma deGiorgi_lowerBound_recurrence {n : ℕ} [NeZero n]
    {p q Γ c₀ : ℝ} (hp : 1 < p) (hq : 0 ≤ q) (hΓ : 0 ≤ Γ) (hc₀ : 0 ≤ c₀)
    (hc : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (closedBall x₀ r) ∧ tsupport ψ ⊆ closedBall x₀ R ∧
        (∀ x, ‖∇ ψ x‖ ≤ c₀ / (R - r)) ∧ ∀ x, ‖fderiv ℝ (∇ ψ) x‖ ≤ c₀ / (R - r) ^ 2) :
    ∃ α C b : ℝ, 0 < α ∧ 0 < C ∧ 1 < b ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {R₀ k₀ : ℝ}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))},
        0 < R₀ → ball x₀ R₀ ⊆ (Ω : Set _) → 0 < k₀ →
        ∀ (u : W1p volume Ω 1),
          (∀ᵐ x ∂volume.restrict (ball x₀ R₀), 0 ≤ W1p.value u x) →
          (∀ s ∈ Icc (R₀ / 2) R₀, ∀ m ∈ Icc (k₀ / 2) k₀, ∀ σ ∈ Ioo (0 : ℝ) 1,
            MemLp (fun x ↦ {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
              (ENNReal.ofReal p) (volume.restrict (ball x₀ R₀)) ∧
            ∫ x in ball x₀ (s * (1 - σ)),
              ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p ∂volume ≤
              Γ * σ ^ (-q) * (m / s) ^ p *
                (volume.restrict (ball x₀ s)).real {x | W1p.value u x < m}) →
          let r : ℕ → ℝ := fun k ↦ R₀ / 2 * (1 + (2 : ℝ)⁻¹ ^ k)
          let l : ℕ → ℝ := fun k ↦ k₀ / 2 * (1 + (2 : ℝ)⁻¹ ^ k)
          let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
            fun k ↦ ball x₀ (r k) ∩ {x | W1p.value u x < l k}
          ∀ j : ℕ, volume.real (A (j + 1)) / volume.real (ball x₀ R₀) ≤
            C * b ^ j * (volume.real (A j) / volume.real (ball x₀ R₀)) ^ (1 + α) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨hp1⟩
  let vol₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hvol₁ : 0 < vol₁ := volume_real_ball_pos 0 one_pos
  let δ : ℝ := (2 * (n : ℝ) * p)⁻¹
  have hδn : δ < (n : ℝ)⁻¹ := inv_strictAnti₀ hn0 (by nlinarith)
  have hδp : δ < p⁻¹ := inv_strictAnti₀ hp0 (by nlinarith)
  let pStarReal : ℝ := (p⁻¹ - δ)⁻¹; have hpStarReal_gt : p < pStarReal := by
    rw [← inv_inv p]; exact inv_strictAnti₀ (sub_pos.2 hδp) (sub_lt_self p⁻¹ (by positivity))
  have hpStarReal_pos : 0 < pStarReal := hp0.trans hpStarReal_gt
  let pStar : ℝ≥0 := Real.toNNReal pStarReal
  have hpStar_coe : (pStar : ℝ) = pStarReal := Real.coe_toNNReal _ hpStarReal_pos.le
  have hpStar_le : ENNReal.ofReal p ≤ (pStar : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hpStar_coe]; exact ENNReal.ofReal_le_ofReal hpStarReal_gt.le
  let α : ℝ := (2 * (n : ℝ) - 1)⁻¹
  have hα : 0 < α := inv_pos.2 (by linarith); have h2nm1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  let c : ℝ := c₀ + 1; have hc_le : c₀ ≤ c := by linarith
  let Ksob : ℝ := (n : ℝ)⁻¹ * vol₁ ^ (-δ) * ((1 - δ) / ((n : ℝ)⁻¹ - δ)) ^ (1 - δ)
  have hKsob : 0 < Ksob := by
    have := sub_pos.2 (hδp.trans (inv_lt_one_of_one_lt₀ hp)); have := sub_pos.2 hδn; positivity
  let B₁ : ℝ := max 2 ((2 : ℝ) ^ (q / p)); let b : ℝ := (2 * B₁) ^ pStarReal
  let C₁ : ℝ := ((Γ + 1) * (16 : ℝ) ^ q * (2 : ℝ) ^ p) ^ (1 / p) + 8 * c
  let C : ℝ := (4 * Ksob * C₁) ^ pStarReal * vol₁ ^ α
  have hb : 1 < b := Real.one_lt_rpow (by linarith [le_max_left 2 ((2 : ℝ) ^ (q / p))])
    hpStarReal_pos
  refine ⟨α, C, b, hα, by positivity, hb, ?_⟩
  intro x₀ R₀ k₀ Ω hR₀ hball hk₀ u hu_nonneg henergy r l A j
  set U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ R₀, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top.ne : volume (ball x₀ R₀) ≠ ⊤)
  let rTilde : ℕ → ℝ := fun k ↦ R₀ / 2 * (1 + 3 / 4 * (2 : ℝ)⁻¹ ^ k)
  let rHat : ℕ → ℝ := fun k ↦ (rTilde k + r k) / 2
  have hu_meas : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hA_meas : ∀ k, MeasurableSet (A k) :=
    fun k ↦ measurableSet_ball.inter (measurableSet_lt hu_meas measurable_const)
  have hBR₀_pos : 0 < volume.real (ball x₀ R₀) := volume_real_ball_pos x₀ hR₀
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
  have h2j_inv : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  have hpow1 : ∀ k, (2 : ℝ)⁻¹ ^ k ≤ 1 := fun k ↦ pow_le_one₀ (by positivity) (by norm_num)
  have hr_half : R₀ / 2 < r j := lt_mul_of_one_lt_right (half_pos hR₀) (by linarith)
  have hr_le : ∀ k, r k ≤ R₀ := fun k ↦ by dsimp only [r]; nlinarith [hpow1 k]
  have hgap1 : rTilde j - r (j + 1) = R₀ / (8 * 2 ^ j) := by
    simp only [rTilde, r, pow_succ, inv_pow]; field_simp [h2j.ne']; ring
  have hgap2 : r j - rHat j = R₀ / (16 * 2 ^ j) := by
    simp only [rHat, rTilde, r, inv_pow]; field_simp [h2j.ne']; ring
  have hr1_lt : r (j + 1) < rTilde j := by rw [← sub_pos, hgap1]; positivity
  have hrTilde_lt_hat : rTilde j < rHat j := by dsimp only [rHat, rTilde, r]; nlinarith
  have hrHat_lt : rHat j < r j := by rw [← sub_pos, hgap2]; positivity
  have hlgap : l j - l (j + 1) = k₀ / (4 * 2 ^ j) := by
    simp only [l, pow_succ, inv_pow]; field_simp [h2j.ne']; ring
  have hl_half : k₀ / 2 ≤ l j := le_mul_of_one_le_right (half_pos hk₀).le (by linarith)
  have hl_le : l j ≤ k₀ := by dsimp only [l]; nlinarith [hpow1 j]
  let σ : ℝ := (r j - rHat j) / r j
  have hσ_mem : σ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.2 hrHat_lt) (by linarith),
    (div_lt_one (by linarith)).2 (sub_lt_self _ (by dsimp only [rHat, rTilde, r]; positivity))⟩
  have hσ_low : (16 * (2 : ℝ) ^ j)⁻¹ ≤ σ := le_trans
    (by rw [hgap2]; field_simp [hR₀.ne', h2j.ne']; ring_nf; rfl)
    (div_le_div_of_nonneg_left (sub_nonneg.2 hrHat_lt.le) (by linarith) (hr_le j))
  obtain ⟨hmem_j, hen_j⟩ := henergy (r j) ⟨hr_half.le, hr_le j⟩ (l j) ⟨hl_half, hl_le⟩ σ hσ_mem
  rw [show r j * (1 - σ) = rHat j by
    dsimp only [σ]; field_simp [(by linarith only [hR₀, hr_half] : r j ≠ 0)]; ring] at hen_j
  let g_j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ {x | W1p.value u x < l j}.indicator (W1p.gradient u) x
  obtain ⟨v_j, hv_val, hv_grad⟩ :=
    exists_negTrunc_w1p hp hball (by positivity : 0 ≤ l j) u hu_nonneg hmem_j
  obtain ⟨η_j, hη_cd, hη_range, hη_one, hη_ts, hη_grad, -⟩ :=
    hc x₀ (by dsimp only [r]; positivity) hr1_lt
  let M_j : ℝ := max 1 (c / (rTilde j - r (j + 1)))
  have hM_j : 0 ≤ M_j := zero_le_one.trans (le_max_left _ _)
  have hη_abs : ∀ x ∈ U, |η_j x| ≤ M_j := fun x _ ↦ by
    have hx := hη_range (mem_range_self x)
    rw [abs_of_nonneg hx.1]; exact hx.2.trans (le_max_left _ _)
  have hη_gM : ∀ x ∈ U, ‖∇ η_j x‖ ≤ M_j := fun x _ ↦ ((hη_grad x).trans
    (div_le_div_of_nonneg_right hc_le (sub_pos.2 hr1_lt).le)).trans (le_max_right _ _)
  let z_j : W1p volume U (ENNReal.ofReal p) := W1p.contDiffSMul η_j hη_cd hM_j hη_abs hη_gM v_j
  have hz_mem : z_j ∈ w1p0Submodule volume U (ENNReal.ofReal p) :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofReal_ne_top hη_cd hM_j
      hη_abs hη_gM ((isCompact_closedBall x₀ (rTilde j)).of_isClosed_subset
        (isClosed_tsupport η_j) hη_ts) (hη_ts.trans ((closedBall_subset_ball
          (hrTilde_lt_hat.trans hrHat_lt)).trans (ball_subset_ball (hr_le j)))) v_j
  have hsob_enorm := W1p.eLpNorm_value_le_mul_rpow_mul_enorm_gradient_of_eq_ball
    (mu := volume) (Omega := U) rfl hpStar_le (δ := δ)
    (by rw [ENNReal.toReal_ofReal hp0.le, hpStar_coe]; simp only [pStarReal, inv_inv]; ring)
    (by rw [finrank_euclideanSpace_fin]; exact hδn) hz_mem
  rw [finrank_euclideanSpace_fin] at hsob_enorm
  have hsob : (eLpNorm (W1p.value z_j : _ → ℝ) pStar (volume.restrict U)).toReal ≤
      Ksob * R₀ ^ (1 - n * δ) * ‖W1p.gradient z_j‖ := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
      hsob_enorm
    rwa [ENNReal.toReal_mul, toReal_eNorm,
      ENNReal.toReal_ofReal (mul_nonneg hKsob.le (Real.rpow_nonneg hR₀.le _))] at hto
  have h2_mem : MemLp (fun x ↦ max (l j - W1p.value u x) 0 • ∇ η_j x)
      (ENNReal.ofReal p) (volume.restrict U) :=
    (memLp_const (k₀ * M_j)).of_le ((((continuous_const.sub continuous_id).max
      continuous_const).comp_aestronglyMeasurable ((Lp.aestronglyMeasurable
        (W1p.value u)).mono_measure (Measure.restrict_mono hball le_rfl))).smul
      (hη_cd.continuous_gradient (by simp)).aestronglyMeasurable) (by
      filter_upwards [hu_nonneg, ae_restrict_mem U.isOpen.measurableSet] with x hux hxU
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hk₀.le hM_j)]
      exact mul_le_mul (max_le (by linarith only [hux, hl_le]) hk₀.le) (hη_gM x hxU)
        (norm_nonneg _) hk₀.le)
  have hgrad_split : ‖W1p.gradient z_j‖ ≤
      (eLpNorm (fun x ↦ η_j x • (-g_j x)) (ENNReal.ofReal p) (volume.restrict U)).toReal +
      (eLpNorm (fun x ↦ max (l j - W1p.value u x) 0 • ∇ η_j x)
        (ENNReal.ofReal p) (volume.restrict U)).toReal := by
    have h1 : MemLp (fun x ↦ η_j x • (-g_j x)) (ENNReal.ofReal p) (volume.restrict U) :=
      hmem_j.neg.of_le (hη_cd.continuous.aestronglyMeasurable.smul
        hmem_j.neg.aestronglyMeasurable) (.of_forall fun x ↦ by
        have hx := hη_range (mem_range_self x); rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hx.1]; exact mul_le_of_le_one_left (norm_nonneg _) hx.2)
    rw [Lp.norm_def, eLpNorm_congr_ae (by
      filter_upwards [W1p.gradient_contDiffSMul_ae hη_cd hM_j hη_abs hη_gM v_j,
        hv_val, hv_grad] with x h1 h2 h3; rw [h1, h2, h3])]
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.eLpNorm_ne_top,
      h2_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le (f := fun x ↦ η_j x • (-g_j x))
      (g := fun x ↦ max (l j - W1p.value u x) 0 • ∇ η_j x) hp1 (μ := volume.restrict U))
    rwa [ENNReal.toReal_add h1.eLpNorm_ne_top h2_mem.eLpNorm_ne_top] at hreal
  have hterm1 : (eLpNorm (fun x ↦ η_j x • (-g_j x))
        (ENNReal.ofReal p) (volume.restrict U)).toReal ≤
      ((Γ + 1) * (16 : ℝ) ^ q * (2 : ℝ) ^ p) ^ (1 / p) * ((2 : ℝ) ^ (q / p)) ^ j *
        (k₀ / R₀) * volume.real (A j) ^ (1 / p) := by
    have hhat_sub : ball x₀ (rHat j) ⊆ (U : Set _) :=
      ball_subset_ball (hrHat_lt.le.trans (hr_le j))
    have hmem_hat := hmem_j.mono_measure (Measure.restrict_mono hhat_sub le_rfl)
    have hpt : eLpNorm (fun x ↦ η_j x • (-g_j x)) (ENNReal.ofReal p) (volume.restrict U) ≤
        eLpNorm g_j (ENNReal.ofReal p) (volume.restrict (ball x₀ (rHat j))) := by
      rw [← Measure.restrict_restrict_of_subset (μ := volume) hhat_sub,
        ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
      refine eLpNorm_mono_ae (hη_cd.continuous.aestronglyMeasurable.smul
        hmem_j.neg.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball x₀ (rHat j)
      · have hxr := hη_range (mem_range_self x)
        rw [indicator_of_mem hx, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hxr.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hxr.2
      · simp [image_eq_zero_of_notMem_tsupport
          fun h ↦ hx (closedBall_subset_ball hrTilde_lt_hat (hη_ts h))]
    have hq_bound : σ ^ (-q) ≤ (16 : ℝ) ^ q * ((2 : ℝ) ^ q) ^ j :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hσ_low (neg_nonpos.2 hq)).trans_eq (by
        rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul two_pos.le, mul_comm (j : ℝ) q, Real.rpow_mul two_pos.le,
          Real.rpow_natCast])
    have hl_r_bound : (l j / r j) ^ p ≤ (2 : ℝ) ^ p * (k₀ / R₀) ^ p :=
      (Real.rpow_le_rpow (div_nonneg (by positivity) (by positivity))
        ((div_le_div₀ hk₀.le hl_le (half_pos hR₀) hr_half.le).trans_eq (by ring)) hp0.le).trans_eq
        (Real.mul_rpow two_pos.le (div_nonneg hk₀.le hR₀.le))
    have hint_b : ∫ x in ball x₀ (rHat j), ‖g_j x‖ ^ p ∂volume ≤
        ((Γ + 1) * (16 : ℝ) ^ q * (2 : ℝ) ^ p) * ((2 : ℝ) ^ q) ^ j *
          (k₀ / R₀) ^ p * volume.real (A j) := by
      refine hen_j.trans ?_
      rw [measureReal_restrict_apply (measurableSet_lt hu_meas measurable_const), inter_comm]
      exact (show Γ * σ ^ (-q) * (l j / r j) ^ p * volume.real (A j) ≤ (Γ + 1) *
        ((16 : ℝ) ^ q * ((2 : ℝ) ^ q) ^ j) * ((2 : ℝ) ^ p * (k₀ / R₀) ^ p) *
          volume.real (A j) by gcongr; linarith).trans_eq (by ring)
    refine ((ENNReal.toReal_mono hmem_hat.eLpNorm_ne_top hpt).trans_eq (by
      rw [← toReal_eLpNorm_rpow_eq_integral_norm_rpow hp0 hmem_hat, one_div,
        Real.rpow_rpow_inv ENNReal.toReal_nonneg hp0.ne'])).trans
      ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_b
        (one_div_nonneg.2 hp0.le)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) measureReal_nonneg, Real.mul_rpow (by positivity)
      (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (div_nonneg hk₀.le hR₀.le), mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_natCast ((2 : ℝ) ^ q) j, ← Real.rpow_mul (by positivity),
      mul_comm (j : ℝ) (1 / p), Real.rpow_mul (by positivity), Real.rpow_natCast,
      ← Real.rpow_mul two_pos.le, mul_one_div]
  have hterm2 : (eLpNorm (fun x ↦ max (l j - W1p.value u x) 0 • ∇ η_j x)
        (ENNReal.ofReal p) (volume.restrict U)).toReal ≤
      8 * c * (2 : ℝ) ^ j * (k₀ / R₀) * volume.real (A j) ^ (1 / p) := by
    have hgrad_bound : ∀ x, ‖∇ η_j x‖ ≤ 8 * c * (2 : ℝ) ^ j / R₀ := fun x ↦
      ((hη_grad x).trans (div_le_div_of_nonneg_right hc_le (sub_pos.2 hr1_lt).le)).trans_eq
        (by rw [hgap1]; field_simp [hR₀.ne', h2j.ne'])
    have hae : ∀ᵐ x ∂volume.restrict U, ‖max (l j - W1p.value u x) 0 • ∇ η_j x‖ ≤
          (A j).indicator (fun _ ↦ 8 * c * (2 : ℝ) ^ j * (k₀ / R₀)) x := by
      filter_upwards [hu_nonneg] with x hux
      by_cases hxA : x ∈ A j
      · rw [indicator_of_mem hxA, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact (mul_le_mul (max_le (by linarith only [hux, hl_le]) hk₀.le) (hgrad_bound x)
          (norm_nonneg _) hk₀.le).trans_eq (by ring)
      · rw [indicator_of_notMem hxA]
        by_cases hxr : x ∈ ball x₀ (r j)
        · rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun h ↦ hxA ⟨hxr, h⟩)), zero_smul, norm_zero]
        · rw [show ∇ η_j x = 0 from (InnerProductSpace.toDual ℝ _).injective (by
            rw [toDual_gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hxr
              (closedBall_subset_ball (hrTilde_lt_hat.trans hrHat_lt) (hη_ts h)),
              map_zero]), smul_zero, norm_zero]
    have hle := eLpNorm_mono_ae_real (p := ENNReal.ofReal p) h2_mem.aestronglyMeasurable hae
    rw [eLpNorm_indicator_const (hA_meas j).nullMeasurableSet
        (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal (by positivity)] at hle
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp0.le) (measure_ne_top _ _))) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
      ← measureReal_def] at hreal
    refine hreal.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg ?_
      (one_div_nonneg.2 hp0.le)) (by positivity))
    rw [measureReal_restrict_apply (hA_meas j)]; exact measureReal_mono inter_subset_left
      ((measure_mono (inter_subset_left.trans (ball_subset_ball (hr_le j)))).trans_lt
        measure_ball_lt_top).ne
  have hgrad_bound : ‖W1p.gradient z_j‖ ≤
      C₁ * B₁ ^ j * (k₀ / R₀) * volume.real (A j) ^ (1 / p) :=
    (hgrad_split.trans (add_le_add hterm1 hterm2)).trans (by
      calc _ ≤ ((Γ + 1) * (16 : ℝ) ^ q * (2 : ℝ) ^ p) ^ (1 / p) * B₁ ^ j * (k₀ / R₀) *
              volume.real (A j) ^ (1 / p) + 8 * c * B₁ ^ j * (k₀ / R₀) *
              volume.real (A j) ^ (1 / p) := by
            gcongr; exacts [le_max_right _ _, le_max_left _ _]
        _ = _ := by dsimp only [C₁, c]; ring)
  have hcheb : k₀ / (4 * (2 : ℝ) ^ j) * volume.real (A (j + 1)) ^ (1 / pStarReal) ≤
      (eLpNorm (W1p.value z_j : _ → ℝ) pStar (volume.restrict U)).toReal := by
    have hsub : A (j + 1) ⊆ U := inter_subset_left.trans (ball_subset_ball (hr_le (j + 1)))
    have hae : ∀ᵐ x ∂volume.restrict U,
        ‖(A (j + 1)).indicator (fun _ ↦ k₀ / (4 * (2 : ℝ) ^ j)) x‖ ≤ ‖W1p.value z_j x‖ := by
      filter_upwards [W1p.value_contDiffSMul_ae hη_cd hM_j hη_abs hη_gM v_j, hv_val] with x hz hv
      by_cases hx : x ∈ A (j + 1)
      · have hxw : k₀ / (4 * (2 : ℝ) ^ j) ≤ W1p.value z_j x := by
          rw [hz, hη_one (ball_subset_closedBall hx.1), Pi.one_apply, one_smul, hv, ← hlgap]
          exact le_max_of_le_left (sub_le_sub_left hx.2.le _)
        rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (le_trans (by positivity) hxw)]; exact hxw
      · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
    have hle := eLpNorm_mono_ae (p := (pStar : ℝ≥0∞))
      (aestronglyMeasurable_const.indicator (hA_meas (j + 1))) hae
    rw [eLpNorm_indicator_const (hA_meas (j + 1)).nullMeasurableSet (ENNReal.coe_ne_zero.2
        (by rw [← NNReal.coe_ne_zero, hpStar_coe]; exact hpStarReal_pos.ne')) ENNReal.coe_ne_top,
      ENNReal.coe_toReal, hpStar_coe, Real.eNorm_eq_ofReal (by positivity),
      Measure.restrict_apply (hA_meas (j + 1)), inter_eq_self_of_subset_left hsub] at hle
    have hreal := ENNReal.toReal_mono (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hsob_enorm) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
      ← measureReal_def] at hreal
  have hcancel_k : volume.real (A (j + 1)) ^ (1 / pStarReal) ≤
      4 * Ksob * C₁ * (2 * B₁) ^ j * R₀ ^ (-(2 * p)⁻¹) * volume.real (A j) ^ (1 / p) := by
    have hmul := mul_le_mul_of_nonneg_left (hcheb.trans (hsob.trans (mul_le_mul_of_nonneg_left
      hgrad_bound (mul_nonneg hKsob.le (Real.rpow_nonneg hR₀.le _)))))
      (show (0 : ℝ) ≤ 4 * (2 : ℝ) ^ j / k₀ by positivity)
    rw [show 4 * (2 : ℝ) ^ j / k₀ * (k₀ / (4 * (2 : ℝ) ^ j) *
        volume.real (A (j + 1)) ^ (1 / pStarReal)) = volume.real (A (j + 1)) ^ (1 / pStarReal) by
      field_simp [hk₀.ne', h2j.ne']] at hmul
    exact hmul.trans_eq (by
      rw [show 4 * (2 : ℝ) ^ j / k₀ * (Ksob * R₀ ^ (1 - (n : ℝ) * δ) *
            (C₁ * B₁ ^ j * (k₀ / R₀) * volume.real (A j) ^ (1 / p))) =
          4 * Ksob * C₁ * (2 * B₁) ^ j * (R₀ ^ (1 - (n : ℝ) * δ) * R₀⁻¹) *
            volume.real (A j) ^ (1 / p) by rw [mul_pow]; field_simp [hk₀.ne'],
        ← Real.rpow_neg_one, ← Real.rpow_add hR₀, show 1 - (n : ℝ) * δ + -1 = -(2 * p)⁻¹ by
          dsimp only [δ]; field_simp [hn0.ne', hp0.ne']; ring])
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg _)
    hcancel_k hpStarReal_pos.le
  rw [← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hpStarReal_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg measureReal_nonneg _), Real.mul_rpow
      (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 * B₁) j, ← Real.rpow_mul (by positivity),
    mul_comm (j : ℝ) pStarReal, Real.rpow_mul (by positivity), Real.rpow_natCast,
    ← Real.rpow_mul hR₀.le, show -(2 * p)⁻¹ * pStarReal = -((n : ℝ) * α) by
      dsimp only [pStarReal, δ, α]; field_simp [hn0.ne', hp0.ne', h2nm1],
    ← Real.rpow_mul measureReal_nonneg, show (1 / p) * pStarReal = 1 + α by
      dsimp only [pStarReal, δ, α]; field_simp [hn0.ne', hp0.ne', h2nm1]; ring] at hpow
  refine (div_le_div_of_nonneg_right hpow hBR₀_pos.le).trans_eq ?_
  have hR_vol : R₀ ^ (-((n : ℝ) * α)) / volume.real (ball x₀ R₀) =
      vol₁ ^ α / volume.real (ball x₀ R₀) ^ (1 + α) := by
    rw [Real.rpow_neg hR₀.le, volume_real_ball_eq x₀ hR₀,
      Real.rpow_one_add' (mul_nonneg (pow_nonneg hR₀.le n) hvol₁.le) (by positivity),
      Real.mul_rpow (pow_nonneg hR₀.le n) hvol₁.le, ← Real.rpow_natCast R₀ n,
      ← Real.rpow_mul hR₀.le,
      show volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = vol₁ from rfl]
    field_simp [hR₀.ne', hvol₁.ne', (Real.rpow_pos_of_pos hR₀ _).ne',
      (Real.rpow_pos_of_pos hvol₁ _).ne']
  calc _ = (4 * Ksob * C₁) ^ pStarReal * b ^ j * (R₀ ^ (-((n : ℝ) * α)) /
          volume.real (ball x₀ R₀)) * volume.real (A j) ^ (1 + α) := by simp only [b]; ring
    _ = _ := by rw [hR_vol, Real.div_rpow measureReal_nonneg hBR₀_pos.le]; simp only [C]; ring

/-- **De Giorgi local lower bound lemma on balls**
(Ladyzhenskaya–Ural'tseva, Ch. 2, Lemma 6.3). -/
theorem exists_deGiorgi_lowerBound_ball {n : ℕ} [NeZero n]
    {p q Γ : ℝ} (hp : 1 < p) (hq : 0 ≤ q) (hΓ : 0 ≤ Γ) :
    ∃ θStar ∈ Ioo (0 : ℝ) 1,
      ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {R₀ k₀ : ℝ}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))},
        0 < R₀ → ball x₀ R₀ ⊆ (Ω : Set _) → 0 < k₀ →
        ∀ (u : W1p volume Ω 1),
          (∀ᵐ x ∂volume.restrict (ball x₀ R₀), 0 ≤ W1p.value u x) →
          (∀ s ∈ Icc (R₀ / 2) R₀, ∀ m ∈ Icc (k₀ / 2) k₀, ∀ σ ∈ Ioo (0 : ℝ) 1,
            MemLp (fun x ↦ {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
              (ENNReal.ofReal p) (volume.restrict (ball x₀ R₀)) ∧
            ∫ x in ball x₀ (s * (1 - σ)),
              ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p ∂volume ≤
              Γ * σ ^ (-q) * (m / s) ^ p *
                (volume.restrict (ball x₀ s)).real {x | W1p.value u x < m}) →
          (volume.restrict (ball x₀ R₀)).real {x | W1p.value u x < k₀} ≤
            θStar * volume.real (ball x₀ R₀) →
          ∀ᵐ x ∂volume.restrict (ball x₀ (R₀ / 2)), k₀ / 2 ≤ W1p.value u x := by
  obtain ⟨c₀, hc₀, hc⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨α, C, b, hα, hC, hb, hrec⟩ :=
    deGiorgi_lowerBound_recurrence (n := n) hp hq hΓ hc₀ hc
  let θStar : ℝ := min (1 / 2) (C ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹))
  refine ⟨θStar, ⟨lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro x₀ R₀ k₀ Ω hR₀ hball hk₀ u hu_nonneg henergy hsmall
  let r : ℕ → ℝ := fun j ↦ R₀ / 2 * (1 + (2 : ℝ)⁻¹ ^ j)
  let l : ℕ → ℝ := fun j ↦ k₀ / 2 * (1 + (2 : ℝ)⁻¹ ^ j)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ ball x₀ (r j) ∩ {x | W1p.value u x < l j}
  let Y : ℕ → ℝ := fun j ↦ volume.real (A j) / volume.real (ball x₀ R₀)
  have hu_meas : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hBR₀_pos : 0 < volume.real (ball x₀ R₀) := volume_real_ball_pos x₀ hR₀
  have hY0 : Y 0 ≤ C ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹) := by
    rw [show Y 0 = volume.real (ball x₀ R₀ ∩ {x | W1p.value u x < k₀}) /
        volume.real (ball x₀ R₀) by simp [Y, A, r, l]; ring_nf, inter_comm,
      ← measureReal_restrict_apply (measurableSet_lt hu_meas measurable_const),
      div_le_iff₀ hBR₀_pos]
    exact hsmall.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hBR₀_pos.le)
  have hlim := TauCeti.tendsto_atTop_zero_of_le_mul_pow_mul_rpow
    (fun j ↦ div_nonneg measureReal_nonneg hBR₀_pos.le) hb hα hY0
    (hrec hR₀ hball hk₀ u hu_nonneg henergy)
  have hhalf_zero :
      (volume.restrict (ball x₀ (R₀ / 2))).real {x | W1p.value u x < k₀ / 2} = 0 := by
    refine le_antisymm (ge_of_tendsto' (by simpa using hlim.const_mul (volume.real (ball x₀ R₀)))
      fun j ↦ ?_) measureReal_nonneg
    have h2j : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j := by positivity
    rw [measureReal_restrict_apply (measurableSet_lt hu_meas measurable_const), inter_comm,
      show volume.real (ball x₀ R₀) * Y j = volume.real (A j) from mul_div_cancel₀ _ hBR₀_pos.ne']
    exact measureReal_mono (fun x ⟨hx1, hx2⟩ ↦
      ⟨ball_subset_ball (le_mul_of_one_le_right (half_pos hR₀).le (by linarith)) hx1,
        lt_of_lt_of_le hx2 (le_mul_of_one_le_right (half_pos hk₀).le (by linarith))⟩)
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (ball x₀ (R₀ / 2))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  rw [ae_iff]; convert (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hhalf_zero using 2
  ext x; simp [not_le]

/-! ### 3. Quarter-Ball Lower Bound (Combining Lemmas 6.2 and 6.3) -/

/-- **Quarter-ball lower bound from half-ball positivity density.** Combines De Giorgi's density
decay lemma (`PDE.exists_deGiorgi_density_decay_ball`) and local lower bound lemma
(`PDE.exists_deGiorgi_lowerBound_ball`). -/
theorem exists_deGiorgi_quarter_lowerBound_ball {n : ℕ} [NeZero n]
    {p q Γ α₀ : ℝ} (hp : 1 < p) (hq : 0 ≤ q) (hΓ : 0 ≤ Γ)
    (hα₀ : α₀ ∈ Ioo 0 1) :
    ∃ η₁ ∈ Ioo (0 : ℝ) 1,
      ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r m₀ : ℝ}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))},
        0 < r → ball x₀ r ⊆ (Ω : Set _) → 0 < m₀ →
        ∀ (u : W1p volume Ω 1),
          (∀ m ∈ Icc (η₁ * m₀) m₀,
            MemLp (fun x ↦ {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
              (ENNReal.ofReal p) (volume.restrict (ball x₀ (r / 2)))) →
          (∀ s ∈ Icc (r / 4) r, ∀ m ∈ Icc (η₁ * m₀) m₀, ∀ σ ∈ Ioo (0 : ℝ) 1,
            ∫ x in ball x₀ (s * (1 - σ)),
              ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p ∂volume ≤
              Γ * σ ^ (-q) * (m / s) ^ p *
                (volume.restrict (ball x₀ s)).real {x | W1p.value u x < m}) →
          α₀ * volume.real (ball x₀ (r / 2)) ≤
            (volume.restrict (ball x₀ (r / 2))).real {x | m₀ ≤ W1p.value u x} →
          ∀ᵐ x ∂volume.restrict (ball x₀ (r / 4)), η₁ * m₀ ≤ W1p.value u x := by
  obtain ⟨θStar, hθStar, hlower⟩ := exists_deGiorgi_lowerBound_ball (n := n) hp hq hΓ
  obtain ⟨J, -, hdecay⟩ := exists_deGiorgi_density_decay_ball (n := n) (q := q) hp hΓ hα₀ hθStar
  let η₁ : ℝ := 1 / (2 : ℝ) ^ (J + 1)
  refine ⟨η₁, ⟨by positivity,
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero J))⟩, ?_⟩
  intro x₀ r m₀ Ω hr hball hm₀ u hmem henergy halpha
  have hm_range : ∀ j < J, m₀ / 2 ^ j ∈ Icc (η₁ * m₀) m₀ := fun j hj ↦
    ⟨(show η₁ * m₀ = m₀ / 2 ^ (J + 1) by simp [η₁]; ring) ▸ div_le_div_of_nonneg_left hm₀.le
      (pow_pos two_pos j) (pow_le_pow_right₀ one_le_two (by omega)),
      div_le_self hm₀.le (one_le_pow₀ one_le_two)⟩
  have hsmall := hdecay hr hball hm₀ u (fun j hj ↦ hmem _ (hm_range j hj)) (fun j hj ↦
    (show r * (1 - (1 / 2 : ℝ)) = r / 2 by ring) ▸ henergy r ⟨by linarith, le_rfl⟩
      (m₀ / 2 ^ j) (hm_range j hj) (1 / 2) ⟨by norm_num, by norm_num⟩) halpha
  set uPos : W1p volume Ω 1 := W1p.posPart ENNReal.one_ne_top u
  have huPos_val : W1p.value uPos =ᵐ[volume.restrict Ω] fun x ↦ max (W1p.value u x) 0 :=
    (W1p.value_posPart ENNReal.one_ne_top u).symm ▸ Lp.coeFn_posPart (W1p.value u)
  have hball_half : ball x₀ (r / 2) ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans hball
  have huPos_val_half := ae_restrict_of_ae_restrict_of_subset hball_half huPos_val
  have huPos_grad_half : W1p.gradient uPos =ᵐ[volume.restrict (ball x₀ (r / 2))]
      {x | 0 < W1p.value u x}.indicator ⇑(W1p.gradient u) :=
    ae_restrict_of_ae_restrict_of_subset hball_half (W1p.gradient_posPart_ae ENNReal.one_ne_top u)
  let k₀ : ℝ := m₀ / 2 ^ J
  have hk₀ : 0 < k₀ := div_pos hm₀ (pow_pos two_pos J)
  have hk₀_half : k₀ / 2 = η₁ * m₀ := by simp only [k₀, η₁, pow_succ]; ring
  have hmax_lt : ∀ {a x : ℝ}, 0 < a → (max x 0 < a) = (x < a) := fun ha ↦
    propext ⟨fun h ↦ lt_of_le_of_lt (le_max_left _ _) h, fun h ↦ max_lt h ha⟩
  have huPos_energy : ∀ s ∈ Icc ((r / 2) / 2) (r / 2), ∀ m ∈ Icc (k₀ / 2) k₀,
      ∀ σ ∈ Ioo (0 : ℝ) 1,
        MemLp (fun x ↦ {x | W1p.value uPos x < m}.indicator (W1p.gradient uPos) x)
          (ENNReal.ofReal p) (volume.restrict (ball x₀ (r / 2))) ∧
        ∫ x in ball x₀ (s * (1 - σ)),
          ‖{x | W1p.value uPos x < m}.indicator (W1p.gradient uPos) x‖ ^ p ∂volume ≤
          Γ * σ ^ (-q) * (m / s) ^ p *
            (volume.restrict (ball x₀ s)).real {x | W1p.value uPos x < m} := by
    intro s hs m hm σ hσ
    have hm_pos : 0 < m := lt_of_lt_of_le (half_pos hk₀) hm.1
    have hm_mem : m ∈ Icc (η₁ * m₀) m₀ :=
      ⟨hk₀_half ▸ hm.1, hm.2.trans (div_le_self hm₀.le (one_le_pow₀ one_le_two))⟩
    have hmem_m := hmem m hm_mem
    have hae_grad : (fun x ↦ {x | W1p.value uPos x < m}.indicator (W1p.gradient uPos) x)
        =ᵐ[volume.restrict (ball x₀ (r / 2))] {x | 0 < W1p.value u x}.indicator
          (fun x ↦ {x | W1p.value u x < m}.indicator (W1p.gradient u) x) := by
      filter_upwards [huPos_val_half, huPos_grad_half] with x hxv hxg
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hxv, hxg]
      by_cases h1 : W1p.value u x < m <;> by_cases h2 : 0 < W1p.value u x <;>
        simp [h1, h2, max_lt_iff, hm_pos]
    have hmem_pos := (hmem_m.indicator (measurableSet_lt measurable_const
      (Lp.stronglyMeasurable (W1p.value u)).measurable).nullMeasurableSet).ae_eq hae_grad.symm
    have hs_sub : ball x₀ (s * (1 - σ)) ⊆ ball x₀ (r / 2) :=
      ball_subset_ball (by nlinarith [hs.2, hσ.1, hσ.2])
    have hs_ball_sub : ball x₀ s ⊆ (Ω : Set _) :=
      (ball_subset_ball (hs.2.trans (by linarith))).trans hball
    have hset_eq : (volume.restrict (ball x₀ s)).real {x | W1p.value uPos x < m} =
        (volume.restrict (ball x₀ s)).real {x | W1p.value u x < m} :=
      measureReal_congr ((ae_restrict_of_ae_restrict_of_subset hs_ball_sub huPos_val).mono
        fun x hx ↦ by simp only [mem_ofPred_eq, hx, hmax_lt hm_pos])
    have hp0 := zero_lt_one.trans hp
    have hint_rpow : ∀ {f : _ → EuclideanSpace ℝ (Fin n)},
        MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ (r / 2))) →
        Integrable (fun x ↦ ‖f x‖ ^ p) (volume.restrict (ball x₀ (s * (1 - σ)))) := fun hf ↦ by
      simpa [ENNReal.toReal_ofReal hp0.le] using ((hf.mono_measure
        (Measure.restrict_mono hs_sub le_rfl)).integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top)
    refine ⟨hmem_pos, hset_eq ▸ (integral_mono_ae (hint_rpow hmem_pos) (hint_rpow hmem_m)
      ?_).trans (henergy s ⟨by linarith [hs.1], hs.2.trans (by linarith)⟩ m hm_mem σ hσ)⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs_sub hae_grad] with x hx
    rw [hx]; by_cases h0 : 0 < W1p.value u x
    · rw [indicator_of_mem h0]
    · rw [indicator_of_notMem h0, norm_zero, Real.zero_rpow hp0.ne']; positivity
  have huPos_small : (volume.restrict (ball x₀ (r / 2))).real {x | W1p.value uPos x < k₀} ≤
      θStar * volume.real (ball x₀ (r / 2)) :=
    (le_of_eq (measureReal_congr (huPos_val_half.mono fun x hx ↦ by
      simp only [mem_ofPred_eq, hx, hmax_lt hk₀, k₀]))).trans hsmall
  have hres := hlower (half_pos hr) hball_half hk₀ uPos
    (huPos_val_half.mono fun x hx ↦ hx ▸ le_max_right _ _) huPos_energy huPos_small
  rw [show (r / 2) / 2 = r / 4 by ring, hk₀_half] at hres
  filter_upwards [hres, ae_restrict_of_ae_restrict_of_subset
    ((ball_subset_ball (by linarith)).trans hball) huPos_val] with x hx hxv
  rw [hxv] at hx; rcases max_choice (W1p.value u x) 0 with hm | hm <;>
    linarith [mul_pos (by positivity : 0 < η₁) hm₀]

/-! ### 4. Expansion of Positivity on Balls -/

/-- **Expansion of positivity on balls.** Propagates a half-ball lower bound with positive
measure fraction to the full ball via 16-step radial chaining and a countable dense cover. -/
theorem exists_deGiorgi_expansion_of_positivity_ball {n : ℕ} [NeZero n]
    {p q Γ α₀ : ℝ} (hp : 1 < p) (hq : 0 ≤ q) (hΓ : 0 ≤ Γ)
    (hα₀ : α₀ ∈ Ioo 0 1) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r m₀ : ℝ}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))},
        0 < r → ball x₀ (3 * r / 2) ⊆ (Ω : Set _) → 0 < m₀ →
        ∀ (u : W1p volume Ω 1),
          (∀ m ∈ Icc (η₀ * m₀) m₀,
            MemLp (fun x ↦ {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
              (ENNReal.ofReal p) (volume.restrict (ball x₀ (r / 2)))) →
          (∀ s ∈ Icc (r / 4) r, ∀ m ∈ Icc (η₀ * m₀) m₀, ∀ σ ∈ Ioo (0 : ℝ) 1,
            ∫ x in ball x₀ (s * (1 - σ)),
              ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p ∂volume ≤
              Γ * σ ^ (-q) * (m / s) ^ p *
                (volume.restrict (ball x₀ s)).real {x | W1p.value u x < m}) →
          (∀ y ∈ ball x₀ r, ∀ m ∈ Icc (η₀ * m₀) m₀,
            MemLp (fun x ↦ {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
              (ENNReal.ofReal p) (volume.restrict (ball y (r / 4)))) →
          (∀ y ∈ ball x₀ r, ∀ s ∈ Icc (r / 8) (r / 2),
            ∀ m ∈ Icc (η₀ * m₀) m₀, ∀ σ ∈ Ioo (0 : ℝ) 1,
            ∫ x in ball y (s * (1 - σ)),
              ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p ∂volume ≤
              Γ * σ ^ (-q) * (m / s) ^ p *
                (volume.restrict (ball y s)).real {x | W1p.value u x < m}) →
          α₀ * volume.real (ball x₀ (r / 2)) ≤
            (volume.restrict (ball x₀ (r / 2))).real {x | m₀ ≤ W1p.value u x} →
          ∀ᵐ x ∂volume.restrict (ball x₀ r), η₀ * m₀ ≤ W1p.value u x := by
  let α₂ : ℝ := (4⁻¹ : ℝ) ^ n
  obtain ⟨η₁, hη₁, hstep0⟩ := exists_deGiorgi_quarter_lowerBound_ball (n := n) hp hq hΓ hα₀
  obtain ⟨η₂, hη₂, hstepk⟩ := exists_deGiorgi_quarter_lowerBound_ball (n := n) hp hq hΓ (α₀ := α₂)
    ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne n)⟩
  let η₀ : ℝ := η₁ * η₂ ^ 16
  refine ⟨η₀, ⟨mul_pos hη₁.1 (pow_pos hη₂.1 16), by
    have : η₂ ^ 16 ≤ 1 := pow_le_one₀ hη₂.1.le hη₂.2.le; nlinarith [hη₁.1, hη₁.2]⟩, ?_⟩
  intro x₀ r m₀ Ω hr hball hm₀ u hmem0 henergy0 hmemy henergyy halpha
  have hball_r : ball x₀ r ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans hball
  have hη₀_le_η₁ : η₀ ≤ η₁ := mul_le_of_le_one_right hη₁.1.le (pow_le_one₀ hη₂.1.le hη₂.2.le)
  have hbase : ∀ᵐ x ∂volume.restrict (ball x₀ (r / 4)), η₁ * m₀ ≤ W1p.value u x :=
    hstep0 hr hball_r hm₀ u (fun m hm ↦ hmem0 m ⟨le_trans (by gcongr) hm.1, hm.2⟩)
      (fun s hs m hm σ hσ ↦ henergy0 s hs m ⟨le_trans (by gcongr) hm.1, hm.2⟩ σ hσ) halpha
  have hball_z : ∀ z ∈ ball x₀ r,
      ∀ᵐ x ∂volume.restrict (ball z (r / 8)), η₀ * m₀ ≤ W1p.value u x := fun z hz ↦ by
    have hz_dist : ‖z - x₀‖ < r := by simpa [dist_eq_norm] using hz
    let w : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + ((t : ℝ) / 16) • (z - x₀)
    have hchain : ∀ t ≤ 16,
        ∀ᵐ x ∂volume.restrict (ball (w t) (r / 8)), η₁ * η₂ ^ t * m₀ ≤ W1p.value u x := by
      intro t ht
      induction t with
      | zero =>
        simp only [w, Nat.cast_zero, zero_div, zero_smul, add_zero, pow_zero, mul_one]
        exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hbase
      | succ k ih =>
        have hk1_mem : w (k + 1) ∈ ball x₀ r := by
          rw [mem_ball, dist_eq_norm, show w (k + 1) - x₀ = (((k + 1 : ℕ) : ℝ) / 16) •
            (z - x₀) by simp [w], norm_smul, Real.norm_of_nonneg (by positivity)]
          have : ((k + 1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast ht
          nlinarith [norm_nonneg (z - x₀)]
        have hball_step : ball (w (k + 1)) (r / 2) ⊆ (Ω : Set _) := fun y hy ↦ hball (by
          rw [mem_ball] at hy hk1_mem ⊢; linarith [dist_triangle y (w (k + 1)) x₀])
        have hsub_inner : ball (w (k + 1)) (r / 16) ⊆ ball (w k) (r / 8) := fun y hy ↦ by
          have hd : dist (w (k + 1)) (w k) < r / 16 := by
            rw [dist_eq_norm, show w (k + 1) - w k = (1 / 16 : ℝ) • (z - x₀) by
              simp only [w, Nat.cast_add, Nat.cast_one, add_sub_add_left_eq_sub, ← sub_smul]
              congr 1; ring, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
          rw [mem_ball] at hy ⊢; linarith [dist_triangle y (w (k + 1)) (w k)]
        let mk : ℝ := η₁ * η₂ ^ k * m₀
        have hmk : 0 < mk := mul_pos (mul_pos hη₁.1 (pow_pos hη₂.1 k)) hm₀
        have hdensity : α₂ * volume.real (ball (w (k + 1)) ((r / 2) / 2)) ≤
            (volume.restrict (ball (w (k + 1)) ((r / 2) / 2))).real
              {x | mk ≤ W1p.value u x} := by
          rw [show (r / 2) / 2 = r / 4 by ring]
          have hdiv := volume_real_ball_div_eq (w (k + 1)) (w (k + 1))
            (show 0 < r / 16 by linarith) (show 0 < r / 4 by linarith)
          rw [show (r / 16) / (r / 4) = 4⁻¹ by field_simp [hr.ne']; norm_num] at hdiv
          have hscale := ((div_eq_iff (volume_real_ball_pos _ (by linarith)).ne').1 hdiv).symm
          have hfull : (volume.restrict (ball (w (k + 1)) (r / 16))).real
              {x | mk ≤ W1p.value u x} = volume.real (ball (w (k + 1)) (r / 16)) := by
            rw [measureReal_congr (s := {x | mk ≤ W1p.value u x}) (t := univ)
              ((ae_restrict_of_ae_restrict_of_subset hsub_inner (ih (Nat.le_of_succ_le ht))).mono
                fun x hx ↦ ⟨fun _ ↦ mem_univ x, fun _ ↦ hx⟩),
              measureReal_restrict_apply_univ]
          have : IsFiniteMeasure (volume.restrict (ball (w (k + 1)) (r / 4))) :=
            isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
          rw [hscale, ← hfull, measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _)
            (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl _)
        have hmk_le : mk ≤ m₀ := mul_le_of_le_one_left hm₀.le ((mul_le_of_le_one_left
          (pow_nonneg hη₂.1.le k) hη₁.2.le).trans (pow_le_one₀ hη₂.1.le hη₂.2.le))
        have hmk_low : η₀ * m₀ ≤ η₂ * mk := by
          rw [show η₀ * m₀ = η₁ * m₀ * η₂ ^ 16 by simp only [η₀]; ring,
            show η₂ * mk = η₁ * m₀ * η₂ ^ (k + 1) by simp only [mk, pow_succ]; ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη₂.1.le hη₂.2.le ht)
            (mul_nonneg hη₁.1.le hm₀.le)
        have hres := hstepk (r := r / 2) (half_pos hr) hball_step hmk u
          (fun m hm ↦ (show (r / 2) / 2 = r / 4 by ring) ▸
            hmemy (w (k + 1)) hk1_mem m ⟨hmk_low.trans hm.1, hm.2.trans hmk_le⟩)
          (fun s hs m hm σ hσ ↦ henergyy (w (k + 1)) hk1_mem s ⟨by linarith [hs.1], hs.2⟩
            m ⟨hmk_low.trans hm.1, hm.2.trans hmk_le⟩ σ hσ) hdensity
        rw [show (r / 2) / 4 = r / 8 by ring] at hres
        exact hres.mono fun x hx ↦ hx.trans_eq' (by simp only [mk, pow_succ]; ring)
    simpa only [w, Nat.cast_ofNat, div_self (by norm_num : (16 : ℝ) ≠ 0), one_smul,
      add_sub_cancel, η₀] using hchain 16 le_rfl
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  rw [ae_iff, Measure.restrict_apply' measurableSet_ball, inter_comm]
  refine measure_mono_null (t := ⋃ q ∈ D ∩ ball x₀ r,
      ball q (r / 8) ∩ {x | ¬ η₀ * m₀ ≤ W1p.value u x}) (fun x ⟨hxr, hxu⟩ ↦ ?_)
    ((measure_biUnion_null_iff (hD_cnt.mono inter_subset_left)).2 fun q hqQ ↦ ?_)
  · obtain ⟨q, ⟨hqx, hqr⟩, hqD⟩ := hD_dense.inter_open_nonempty _ (isOpen_ball.inter isOpen_ball)
      ⟨x, mem_ball_self (show 0 < r / 8 by linarith), hxr⟩
    exact mem_biUnion ⟨hqD, hqr⟩ ⟨by simpa [mem_ball, dist_comm] using hqx, hxu⟩
  · have hq_ae := hball_z q hqQ.2
    rwa [ae_iff, Measure.restrict_apply' measurableSet_ball, inter_comm] at hq_ae

end PDE
