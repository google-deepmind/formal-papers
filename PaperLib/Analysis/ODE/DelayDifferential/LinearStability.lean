module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Method-of-Steps Fundamental Matrix Solutions and Variation of Constants

Method-of-steps fundamental operator and matrix solutions, left and right (adjoint) delay integral
equations, a priori Grönwall exponential bounds, and variation-of-constants formulas for
discrete-delay linear differential systems $x'(t) = A_0 x(t) + A_1 x(t - \tau) + f(t)$ with
$\tau \ge 0$ (including the zero-delay ODE limit $\tau = 0$).

## Main declarations

* Method-of-steps fundamental operator and matrix: `ODE.fundamentalStep`,
  `ODE.fundamentalStep_zero`, `ODE.fundamentalStep_succ`, `ODE.fundamentalOp`,
  `ODE.fundamentalOp_def`, `ODE.fundamentalOp_of_neg`, `ODE.fundamentalOp_zero`,
  `ODE.fundamentalOp_of_nonpos_delay`, `ODE.fundamentalOp_zero_delay`,
  `ODE.fundamentalOp_eq_fundamentalStep`, `ODE.fundamentalOp_of_mem_Icc_zero`,
  `ODE.fundamentalOp_duhamel`, `ODE.continuousOn_fundamentalOp`,
  `ODE.fundamentalOp_integral_left`, `ODE.fundamentalOp_integral_right`,
  `ODE.norm_fundamentalOp_le_exp`, `ODE.fundamentalMatrix`, `ODE.fundamentalMatrix_def`,
  `ODE.fundamentalMatrix_mulVec`, `ODE.fundamentalMatrix_of_neg`, `ODE.fundamentalMatrix_zero`,
  `ODE.continuousOn_fundamentalMatrix`.
* Variation-of-constants formulas: `ODE.variationOfConstants_of_integral`,
  `ODE.variationOfConstants`, `ODE.variationOfConstants_matrix`.
* Explicit method-of-steps witness: `ODE.fundamentalMatrix_neg_one_witness`.

## References

* Ruqaya Hussein, Sergey Kryzhevich, Khosro Tajbakhsh, *Residual fertility and delay in sterile
  insect population dynamics*, arXiv:2509.17519 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped Interval Matrix Real

namespace ODE

/-! ### Measure-Theoretic and Integration Helpers -/

section Helpers

private lemma ae_ne_real (a : ℝ) : ∀ᵐ s : ℝ ∂volume, s ≠ a := by rw [ae_iff]; simp

private lemma intervalIntegrable_of_continuousOn_Ici_of_neg_eq_zero {F : Type*}
    [NormedAddCommGroup F] {X : ℝ → F}
    (hcont : ContinuousOn X (Ici 0)) (hneg : ∀ t < 0, X t = 0) (a b : ℝ) :
    IntervalIntegrable X volume a b := by
  suffices ∀ u v : ℝ, u ≤ v → IntervalIntegrable X volume u v by
    rcases le_total a b with hab | hba
    · exact this a b hab
    · exact (this b a hba).symm
  intro u v huv
  have hnonpos : ∀ c d : ℝ, c ≤ d → d ≤ 0 → IntervalIntegrable X volume c d := fun c d hcd hd0 ↦ by
    refine (intervalIntegrable_const (c := (0 : F))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (ae_ne_real 0)] with s hs hs0
    rw [uIoc_of_le hcd] at hs
    exact (hneg s (lt_of_le_of_ne (hs.2.trans hd0) hs0)).symm
  by_cases hv0 : v ≤ 0
  · exact hnonpos u v huv hv0
  · have hv_pos : 0 < v := lt_of_not_ge hv0
    by_cases hu0 : 0 ≤ u
    · exact (hcont.mono (uIcc_of_le huv ▸ Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr hu0))).intervalIntegrable
    · exact (hnonpos u 0 (lt_of_not_ge hu0).le le_rfl).trans
        ((hcont.mono (uIcc_of_le hv_pos.le ▸ Icc_subset_Ici_self)).intervalIntegrable)

private lemma aestronglyMeasurable_of_continuousOn_Ici_of_neg_eq_zero {F : Type*}
    [NormedAddCommGroup F] {X : ℝ → F}
    (hcont : ContinuousOn X (Ici 0)) (hneg : ∀ t < 0, X t = 0) :
    AEStronglyMeasurable X volume := by
  refine ((aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr
    (hcont.aestronglyMeasurable measurableSet_Ici)).congr (ae_of_all _ fun t ↦ ?_)
  by_cases ht : 0 ≤ t
  · simp [Set.indicator_of_mem (mem_Ici.mpr ht)]
  · simp [Set.indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge ht)), hneg t (lt_of_not_ge ht)]

private lemma aestronglyMeasurable_comp_sub_right {F : Type*} [NormedAddCommGroup F]
    {X : ℝ → F} (hX : AEStronglyMeasurable X volume) (c : ℝ) :
    AEStronglyMeasurable (fun s ↦ X (s - c)) volume := by
  have h : AEStronglyMeasurable (fun s ↦ X (s + -c)) volume :=
    hX.comp_quasiMeasurePreserving (measurePreserving_add_right volume (-c)).quasiMeasurePreserving
  simpa only [← sub_eq_add_neg] using h

private lemma aestronglyMeasurable_comp_sub_left {F : Type*} [NormedAddCommGroup F]
    {X : ℝ → F} (hX : AEStronglyMeasurable X volume) (c : ℝ) :
    AEStronglyMeasurable (fun s ↦ X (c - s)) volume := by
  have h1 : AEStronglyMeasurable (fun s ↦ X (s + c)) volume :=
    hX.comp_quasiMeasurePreserving (measurePreserving_add_right volume c).quasiMeasurePreserving
  have h2 : AEStronglyMeasurable (fun s ↦ X (-s + c)) volume :=
    h1.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  simpa only [← sub_eq_neg_add] using h2

private lemma exists_norm_bound_on_Icc_of_continuousOn_Ici_of_neg_eq_zero {F : Type*}
    [NormedAddCommGroup F] {X : ℝ → F}
    (hcont : ContinuousOn X (Ici 0)) (hneg : ∀ t < 0, X t = 0) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖X t‖ ≤ M := by
  by_cases hle : a ≤ b
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max b 0)).exists_bound_of_continuousOn
      (hcont.mono Icc_subset_Ici_self)
    refine ⟨max M 0, le_max_right M 0, fun t ht ↦ ?_⟩
    by_cases ht0 : t < 0
    · rw [hneg t ht0, norm_zero]; exact le_max_right M 0
    · exact (hM t ⟨not_lt.mp ht0, ht.2.trans (le_max_left b 0)⟩).trans (le_max_left M 0)
  · exact ⟨0, le_rfl, fun t ht ↦ (hle (ht.1.trans ht.2)).elim⟩

private lemma intervalIntegrable_bilin_of_meas_bdd {B₁ B₂ B₃ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    [NormedAddCommGroup B₃] [NormedSpace ℝ B₃]
    {K₁ : ℝ → B₁} {K₂ : ℝ → B₂} (L : B₁ →L[ℝ] B₂ →L[ℝ] B₃) {a b : ℝ}
    (hK₁_meas : AEStronglyMeasurable K₁ (volume.restrict (Ι a b)))
    (hK₂_meas : AEStronglyMeasurable K₂ (volume.restrict (Ι a b)))
    (hK₁_bdd : ∃ M₁ ≥ 0, ∀ s ∈ uIcc a b, ‖K₁ s‖ ≤ M₁)
    (hK₂_bdd : ∃ M₂ ≥ 0, ∀ s ∈ uIcc a b, ‖K₂ s‖ ≤ M₂) :
    IntervalIntegrable (fun s ↦ L (K₁ s) (K₂ s)) volume a b := by
  obtain ⟨M₁, _, h1⟩ := hK₁_bdd; obtain ⟨M₂, _, h2⟩ := hK₂_bdd
  refine (intervalIntegrable_const (c := ‖L‖ * M₁ * M₂)).mono_fun'
    (L.aestronglyMeasurable_comp₂ hK₁_meas hK₂_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  calc ‖L (K₁ s) (K₂ s)‖ ≤ ‖L‖ * ‖K₁ s‖ * ‖K₂ s‖ := L.le_opNorm₂ _ _
    _ ≤ ‖L‖ * M₁ * M₂ := by gcongr; exacts [h1 s (uIoc_subset_uIcc hs), h2 s (uIoc_subset_uIcc hs)]

private lemma intervalIntegrable_piecewise_comp_sub_left_mul {B₁ B₂ B₃ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    [NormedAddCommGroup B₃] [NormedSpace ℝ B₃]
    {K₁ : ℝ → B₁} {K₂ : ℝ → B₂} (L : B₁ →L[ℝ] B₂ →L[ℝ] B₃)
    (hK₁_cont : ContinuousOn K₁ (Ici 0)) (hK₁_neg : ∀ r < 0, K₁ r = 0)
    (hK₂_meas : AEStronglyMeasurable K₂ volume)
    (hK₂_bdd : ∀ a b : ℝ, ∃ M ≥ 0, ∀ s ∈ Icc a b, ‖K₂ s‖ ≤ M) (c a b : ℝ) :
    IntervalIntegrable (fun s ↦ L (K₁ (c - s)) (K₂ s)) volume a b := by
  have h1_meas : AEStronglyMeasurable (fun s ↦ K₁ (c - s)) (volume.restrict (Ι a b)) :=
    (aestronglyMeasurable_comp_sub_left
      (aestronglyMeasurable_of_continuousOn_Ici_of_neg_eq_zero hK₁_cont hK₁_neg) c).restrict
  obtain ⟨M₁, hM₁, h1⟩ := exists_norm_bound_on_Icc_of_continuousOn_Ici_of_neg_eq_zero
    hK₁_cont hK₁_neg (c - max a b) (c - min a b)
  obtain ⟨M₂, hM₂, h2⟩ := hK₂_bdd (min a b) (max a b)
  exact intervalIntegrable_bilin_of_meas_bdd L h1_meas hK₂_meas.restrict
    ⟨M₁, hM₁, fun s hs ↦ h1 (c - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    ⟨M₂, hM₂, fun s hs ↦ h2 s hs⟩

private lemma integral_triangle_swap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : ℝ → ℝ → F} {t : ℝ} (ht : 0 ≤ t)
    (hmeas : AEStronglyMeasurable (Function.uncurry Φ)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))))
    (hbdd : ∃ C : ℝ, ∀ s ∈ Ioo 0 t, ∀ u ∈ Ioo 0 t, ‖Φ s u‖ ≤ C) :
    ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, Φ s u = ∫ u in (0 : ℝ)..t, ∫ s in u..t, Φ s u := by
  obtain ⟨C, hC⟩ := hbdd
  let μt := volume.restrict (Ioo (0 : ℝ) t)
  let H : ℝ × ℝ → F := ({p : ℝ × ℝ | p.2 < p.1}).indicator (Function.uncurry Φ)
  have hH_int : Integrable H (μt.prod μt) := by
    refine (integrable_const (max C 0)).mono
      (hmeas.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [mem_prod] at hp; rw [Real.norm_of_nonneg (le_max_right C 0)]; dsimp [H]
    by_cases hlt : p.2 < p.1
    · rw [Set.indicator_of_mem hlt]; exact (hC p.1 hp.1 p.2 hp.2).trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem hlt, norm_zero]; exact le_max_right C 0
  have hlhs : ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, Φ s u = ∫ s, (∫ u, H (s, u) ∂μt) ∂μt := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    have h_ind : (fun u ↦ H (s, u)) = (Iio s).indicator (fun u ↦ Φ s u) := by
      ext u; by_cases hu : u < s <;> simp [H, hu]
    rw [h_ind, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right hs.2.le]
  have hrhs : ∫ u in (0 : ℝ)..t, ∫ s in u..t, Φ s u = ∫ u, (∫ s, H (s, u) ∂μt) ∂μt := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [intervalIntegral.integral_of_le hu.2.le, integral_Ioc_eq_integral_Ioo]
    have h_ind : (fun s ↦ H (s, u)) = (Ioi u).indicator (fun s ↦ Φ s u) := by
      ext s; by_cases hs : u < s <;> simp [H, hs]
    rw [h_ind, setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi, max_eq_right hu.1.le]
  exact hlhs.trans ((integral_integral_swap (f := fun s u ↦ H (s, u)) hH_int).trans hrhs.symm)

private lemma intervalIntegral_eq_sub_tail_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → F} {t τ : ℝ}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hG_int : ∀ a b : ℝ, IntervalIntegrable G volume a b)
    (hG_tail : ∀ s, t - τ < s → G s = 0) :
    ∫ s in (0 : ℝ)..t, G s = ∫ s in (0 : ℝ)..(t - τ), G s := by
  by_cases htτ : t ≤ τ
  · have hlhs : ∫ s in (0 : ℝ)..t, G s = 0 := by
      rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hG_tail s (by linarith [hs.1, htτ])
    have hrhs : ∫ s in (0 : ℝ)..(t - τ), G s = 0 := by
      rw [intervalIntegral.integral_symm, neg_eq_zero,
        intervalIntegral.integral_of_le (sub_nonpos.mpr htτ), integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hG_tail s hs.1
    rw [hlhs, hrhs]
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hG_int 0 (t - τ))
      (hG_int (t - τ) t)
    have htail : ∫ s in (t - τ)..t, G s = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : t - τ ≤ t), integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hG_tail s hs.1
    rw [← hsplit, htail, add_zero]

private lemma intervalIntegral_neg_interval_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → F} {τ : ℝ}
    (hτ : 0 ≤ τ) (hG_neg : ∀ u < 0, G u = 0) : ∫ u in (-τ)..0, G u = 0 := by
  rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hτ), integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hG_neg u hu.2

end Helpers

/-! ### Method-of-Steps Fundamental Solution in a Complete Normed Algebra -/

section FundamentalOpDefs

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- Recursive step function for the method of steps on `[0, (k + 1) * τ]` with `τ > 0` in a
normed `ℝ`-algebra `B`. -/
noncomputable def fundamentalStep (A₀ A₁ : B) (τ : ℝ) : ℕ → ℝ → B
  | 0, t => if t < 0 then 0 else exp (t • A₀)
  | k + 1, t =>
      let prev := fundamentalStep A₀ A₁ τ k
      if t ≤ ((k + 1 : ℕ) : ℝ) * τ then prev t
      else
        exp ((t - ((k + 1 : ℕ) : ℝ) * τ) • A₀) * prev (((k + 1 : ℕ) : ℝ) * τ) +
          ∫ s in (((k + 1 : ℕ) : ℝ) * τ)..t,
            exp ((t - s) • A₀) * (A₁ * prev (s - τ))

/-- Unfolding of `ODE.fundamentalStep` at `k = 0`. -/
@[simp, grind =]
theorem fundamentalStep_zero (A₀ A₁ : B) (τ t : ℝ) :
    fundamentalStep A₀ A₁ τ 0 t = if t < 0 then 0 else exp (t • A₀) := rfl

/-- Unfolding of `ODE.fundamentalStep` at `k + 1`. -/
theorem fundamentalStep_succ (A₀ A₁ : B) (τ : ℝ) (k : ℕ) (t : ℝ) :
    fundamentalStep A₀ A₁ τ (k + 1) t =
      if t ≤ ((k + 1 : ℕ) : ℝ) * τ then fundamentalStep A₀ A₁ τ k t
      else
        exp ((t - ((k + 1 : ℕ) : ℝ) * τ) • A₀) *
            fundamentalStep A₀ A₁ τ k (((k + 1 : ℕ) : ℝ) * τ) +
          ∫ s in (((k + 1 : ℕ) : ℝ) * τ)..t,
            exp ((t - s) • A₀) * (A₁ * fundamentalStep A₀ A₁ τ k (s - τ)) := rfl

/-- The fundamental solution `X(t)` of the discrete-delay linear equation
`X'(t) = A₀ * X(t) + A₁ * X(t - τ)` in a normed `ℝ`-algebra `B`. -/
noncomputable def fundamentalOp (A₀ A₁ : B) (τ t : ℝ) : B :=
  if t < 0 then 0
  else if τ ≤ 0 then exp (t • (A₀ + A₁))
  else fundamentalStep A₀ A₁ τ (Nat.floor (t / τ)) t

/-- Definitional unfolding of `ODE.fundamentalOp`. -/
theorem fundamentalOp_def (A₀ A₁ : B) (τ t : ℝ) :
    fundamentalOp A₀ A₁ τ t =
      if t < 0 then 0
      else if τ ≤ 0 then exp (t • (A₀ + A₁))
      else fundamentalStep A₀ A₁ τ (Nat.floor (t / τ)) t := rfl

/-- The fundamental solution vanishes for negative times. -/
@[simp, grind =]
theorem fundamentalOp_of_neg (A₀ A₁ : B) (τ : ℝ) {t : ℝ} (ht : t < 0) :
    fundamentalOp A₀ A₁ τ t = 0 := by simp only [fundamentalOp_def, ht, ↓reduceIte]

/-- At `t = 0`, the fundamental solution equals `1`. -/
@[simp, grind =]
theorem fundamentalOp_zero (A₀ A₁ : B) (τ : ℝ) :
    fundamentalOp A₀ A₁ τ 0 = 1 := by
  simp only [fundamentalOp_def, lt_irrefl, ↓reduceIte]; split_ifs <;> simp

/-- For nonpositive delay `τ ≤ 0` and `t ≥ 0`, `fundamentalOp` reduces to `exp (t • (A₀ + A₁))`. -/
@[simp, grind =]
theorem fundamentalOp_of_nonpos_delay (A₀ A₁ : B) {τ t : ℝ} (hτ : τ ≤ 0) (ht : 0 ≤ t) :
    fundamentalOp A₀ A₁ τ t = exp (t • (A₀ + A₁)) := by
  simp only [fundamentalOp_def, not_lt.mpr ht, hτ, ↓reduceIte]

/-- At zero delay `τ = 0` and `t ≥ 0`, `fundamentalOp` reduces to `exp (t • (A₀ + A₁))`. -/
@[grind =]
theorem fundamentalOp_zero_delay (A₀ A₁ : B) {t : ℝ} (ht : 0 ≤ t) :
    fundamentalOp A₀ A₁ 0 t = exp (t • (A₀ + A₁)) :=
  fundamentalOp_of_nonpos_delay A₀ A₁ le_rfl ht

private lemma fundamentalStep_succ_of_le (A₀ A₁ : B) (τ : ℝ) (k : ℕ) {t : ℝ}
    (ht : t ≤ ((k + 1 : ℕ) : ℝ) * τ) :
    fundamentalStep A₀ A₁ τ (k + 1) t = fundamentalStep A₀ A₁ τ k t := by
  rw [fundamentalStep_succ]; split_ifs; rfl

private lemma fundamentalStep_eq_of_le {A₀ A₁ : B} {τ : ℝ} (hτ : 0 < τ) :
    ∀ {j k : ℕ}, j ≤ k → ∀ {t : ℝ}, t ≤ ((j + 1 : ℕ) : ℝ) * τ →
      fundamentalStep A₀ A₁ τ k t = fundamentalStep A₀ A₁ τ j t := by
  intro j k hjk; induction hjk with
  | refl => intro _ _; rfl
  | @step m hm ih =>
      intro t ht
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
      rw [fundamentalStep_succ_of_le A₀ A₁ τ m
        (ht.trans (mul_le_mul_of_nonneg_right hcast hτ.le))]
      exact ih ht

private lemma fundamentalStep_of_neg {A₀ A₁ : B} {τ : ℝ} (hτ : 0 < τ) :
    ∀ (k : ℕ) {t : ℝ}, t < 0 → fundamentalStep A₀ A₁ τ k t = 0
  | 0, _, ht => by simp [ht]
  | k + 1, t, ht => by
      rw [fundamentalStep_succ_of_le A₀ A₁ τ k (by
        have hnonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * τ := by positivity
        linarith)]
      exact fundamentalStep_of_neg hτ k ht

/-- For `τ > 0` and `0 ≤ t ≤ (k + 1) * τ`, `fundamentalOp` agrees with `fundamentalStep` at step
`k`. -/
theorem fundamentalOp_eq_fundamentalStep {A₀ A₁ : B} {τ : ℝ} (hτ : 0 < τ)
    {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ ((k + 1 : ℕ) : ℝ) * τ) :
    fundamentalOp A₀ A₁ τ t = fundamentalStep A₀ A₁ τ k t := by
  simp only [fundamentalOp_def, not_lt.mpr ht0, not_le.mpr hτ, ↓reduceIte]
  set m := Nat.floor (t / τ)
  have hm_lt : t < ((m + 1 : ℕ) : ℝ) * τ := by
    have h1 : t / τ < ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / τ)
    exact (div_lt_iff₀ hτ).mp h1
  rcases le_total m k with hmk | hkm
  · exact (fundamentalStep_eq_of_le hτ hmk hm_lt.le).symm
  · exact fundamentalStep_eq_of_le hτ hkm htk

/-- On `[0, τ]` with `τ > 0`, `fundamentalOp A₀ A₁ τ t = exp (t • A₀)`. -/
theorem fundamentalOp_of_mem_Icc_zero (A₀ A₁ : B) {τ t : ℝ} (hτ : 0 < τ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ τ) :
    fundamentalOp A₀ A₁ τ t = exp (t • A₀) := by
  have hle : t ≤ ((0 + 1 : ℕ) : ℝ) * τ := by simpa using ht1
  rw [fundamentalOp_eq_fundamentalStep hτ ht0 hle, fundamentalStep_zero]
  simp [not_lt.mpr ht0]

/-- Duhamel step formula on `[(k + 1) * τ, (k + 2) * τ]` for `τ > 0`. -/
theorem fundamentalOp_duhamel (A₀ A₁ : B) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) {t : ℝ}
    (ht1 : ((k + 1 : ℕ) : ℝ) * τ ≤ t) (ht2 : t ≤ ((k + 2 : ℕ) : ℝ) * τ) :
    fundamentalOp A₀ A₁ τ t =
      exp ((t - ((k + 1 : ℕ) : ℝ) * τ) • A₀) * fundamentalOp A₀ A₁ τ (((k + 1 : ℕ) : ℝ) * τ) +
        ∫ s in (((k + 1 : ℕ) : ℝ) * τ)..t,
          exp ((t - s) • A₀) * (A₁ * fundamentalOp A₀ A₁ τ (s - τ)) := by
  have h0t : 0 ≤ t := (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * τ).trans ht1
  have h0k : 0 ≤ ((k + 1 : ℕ) : ℝ) * τ := by positivity
  rw [fundamentalOp_eq_fundamentalStep (A₀ := A₀) (A₁ := A₁) hτ h0t (k := k + 1) ht2,
    fundamentalOp_eq_fundamentalStep (A₀ := A₀) (A₁ := A₁) hτ h0k (k := k) le_rfl,
    fundamentalStep_succ]
  rcases eq_or_lt_of_le ht1 with h_eq | h_lt
  · rw [← h_eq]; split_ifs with h_if
    · rw [sub_self, zero_smul ℝ A₀, NormedSpace.exp_zero, one_mul,
        intervalIntegral.integral_same, add_zero]
    · exact (h_if le_rfl).elim
  · simp only [not_le.mpr h_lt, ↓reduceIte]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht1] at hs
    have hs_nonneg : 0 ≤ s - τ := by
      have hcast : ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
      linarith [hs.1, show (0 : ℝ) ≤ (k : ℝ) * τ by positivity]
    have hs_le : s - τ ≤ ((k + 1 : ℕ) : ℝ) * τ := by
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hst : s ≤ ((k + 2 : ℕ) : ℝ) * τ := hs.2.trans ht2
      rw [hcast, add_mul, one_mul] at hst; linarith
    rw [fundamentalOp_eq_fundamentalStep hτ hs_nonneg hs_le]

private lemma intervalIntegrable_step_rhs (A₀ A₁ : B) {τ : ℝ} (hτ : 0 < τ) (k : ℕ)
    (hprev_cont : ContinuousOn (fundamentalStep A₀ A₁ τ k)
      (Icc 0 (((k + 1 : ℕ) : ℝ) * τ)))
    (t : ℝ) (ht : t ∈ Icc 0 (((k + 1 : ℕ) : ℝ) * τ)) :
    IntervalIntegrable
      (fun s ↦ A₀ * fundamentalStep A₀ A₁ τ k s + A₁ * fundamentalStep A₀ A₁ τ k (s - τ))
      volume 0 t := by
  have h1 : IntervalIntegrable (fun s ↦ A₀ * fundamentalStep A₀ A₁ τ k s) volume 0 t :=
    (continuousOn_const.mul
      (hprev_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2))).intervalIntegrable
  have h2_shift : IntervalIntegrable (fun s ↦ fundamentalStep A₀ A₁ τ k (s - τ)) volume 0 t := by
    by_cases ht_le : t ≤ τ
    · refine (intervalIntegrable_const (c := (0 : B))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        ae_restrict_of_ae (ae_ne_real τ)] with s hs hsτ
      rw [uIoc_of_le ht.1] at hs
      exact (fundamentalStep_of_neg hτ k (sub_neg.mpr (lt_of_le_of_ne (hs.2.trans ht_le) hsτ))).symm
    · refine IntervalIntegrable.trans (b := τ) ?_ ?_
      · refine (intervalIntegrable_const (c := (0 : B))).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc,
          ae_restrict_of_ae (ae_ne_real τ)] with s hs hsτ
        rw [uIoc_of_le hτ.le] at hs
        exact (fundamentalStep_of_neg hτ k (sub_neg.mpr (lt_of_le_of_ne hs.2 hsτ))).symm
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (lt_of_not_ge ht_le).le]
        exact hprev_cont.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
          ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, ht.2, hτ]⟩
  exact h1.add (h2_shift.const_mul A₁)

end FundamentalOpDefs

section FundamentalOpAnalysis

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private lemma continuous_exp_smul (a : B) : Continuous fun t : ℝ ↦ exp (t • a) :=
  (differentiable_exp_smul_const ℝ a).continuous

private lemma exp_sub_smul_eq (a : B) (t s : ℝ) :
    exp ((t - s) • a) = exp (t • a) * exp ((-s) • a) := by rw [sub_eq_add_neg, exp_add_smul]

private lemma exp_smul_mul_exp_neg_smul (a : B) (t : ℝ) :
    exp (t • a) * exp ((-t) • a) = 1 := by rw [← exp_add_smul, add_neg_cancel, zero_smul, exp_zero]

private lemma fundamentalStep_continuous_and_integral (A₀ A₁ : B) {τ : ℝ} (hτ : 0 < τ) :
    ∀ k : ℕ,
      ContinuousOn (fundamentalStep A₀ A₁ τ k) (Icc 0 (((k + 1 : ℕ) : ℝ) * τ)) ∧
      ∀ t ∈ Icc 0 (((k + 1 : ℕ) : ℝ) * τ),
        fundamentalStep A₀ A₁ τ k t =
          1 + ∫ s in (0 : ℝ)..t,
            (A₀ * fundamentalStep A₀ A₁ τ k s + A₁ * fundamentalStep A₀ A₁ τ k (s - τ))
  | 0 => by
      refine ⟨(continuous_exp_smul A₀).continuousOn.congr fun t ht ↦ by simp [not_lt.mpr ht.1],
        fun t ht ↦ ?_⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_exp_smul_const' A₀ s)
        ((continuous_const.mul (continuous_exp_smul A₀)).intervalIntegrable 0 t)
      simp only [zero_smul, exp_zero] at hftc
      rw [fundamentalStep_zero]
      simp only [not_lt.mpr ht.1, ↓reduceIte]
      rw [eq_add_of_sub_eq' hftc.symm]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_real τ] with s hs hmem
      rw [uIoc_of_le ht.1] at hmem
      have hs_lt : s < τ := lt_of_le_of_ne (hmem.2.trans (by simpa using ht.2)) hs
      rw [fundamentalStep_zero]
      simp only [not_lt.mpr hmem.1.le, ↓reduceIte]
      rw [fundamentalStep_of_neg hτ 0 (sub_neg.mpr hs_lt), mul_zero, add_zero]
  | k + 1 => by
      obtain ⟨hprev_cont, hprev_int⟩ := fundamentalStep_continuous_and_integral A₀ A₁ hτ k
      set t₀ : ℝ := ((k + 1 : ℕ) : ℝ) * τ
      set t₁ : ℝ := ((k + 2 : ℕ) : ℝ) * τ
      let prev := fundamentalStep A₀ A₁ τ k
      let cur := fundamentalStep A₀ A₁ τ (k + 1)
      have ht₀_nonneg : 0 ≤ t₀ := by positivity
      have ht₀_le_t₁ : t₀ ≤ t₁ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ (k + 1)) hτ.le
      have hcast_t1 : t₁ = t₀ + τ := by dsimp [t₀, t₁]; push_cast; ring
      have hshift_cont : ContinuousOn (fun s : ℝ ↦ prev (s - τ)) (Icc t₀ t₁) := by
        refine hprev_cont.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦ ?_
        have hkτ : t₀ = (k : ℝ) * τ + τ := by dsimp [t₀]; push_cast; ring
        exact ⟨by linarith [hs.1, hkτ, show (0 : ℝ) ≤ (k : ℝ) * τ by positivity],
          by linarith [hs.2, hcast_t1]⟩
      let g : ℝ → B := fun s ↦ exp ((-s) • A₀) * (A₁ * prev (s - τ))
      have hg_cont : ContinuousOn g (Icc t₀ t₁) :=
        ((continuous_exp_smul A₀).comp continuous_neg).continuousOn.mul
          (continuousOn_const.mul hshift_cont)
      have hg_int : IntervalIntegrable g volume t₀ t₁ :=
        (hg_cont.mono (uIcc_of_le ht₀_le_t₁ ▸ Subset.rfl)).intervalIntegrable
      let Z : ℝ → B := fun t ↦ exp ((-t₀) • A₀) * prev t₀ + ∫ s in t₀..t, g s
      have hZ_cont : ContinuousOn Z (Icc t₀ t₁) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le ht₀_le_t₁ ▸ hg_cont.integrableOn_Icc (μ := volume))
        rw [uIcc_of_le ht₀_le_t₁] at hprim
        exact continuousOn_const.add hprim
      have hcur_eq_mul : ∀ t ∈ Icc t₀ t₁, cur t = exp (t • A₀) * Z t := fun t ht ↦ by
        dsimp [cur, Z]; rw [fundamentalStep_succ]; split_ifs with h_if
        · rw [le_antisymm h_if ht.1, intervalIntegral.integral_same, add_zero, ← mul_assoc,
            exp_smul_mul_exp_neg_smul, one_mul]
        · rw [mul_add, ← mul_assoc (exp (t • A₀)), ← exp_sub_smul_eq]; congr 1
          have hcongr : ∀ s ∈ uIcc t₀ t,
              exp ((t - s) • A₀) * (A₁ * prev (s - τ)) = exp (t • A₀) * g s := fun s _ ↦ by
            dsimp [g]; rw [exp_sub_smul_eq, mul_assoc]
          rw [intervalIntegral.integral_congr hcongr]
          have hg_t := hg_int.mono_set (by
            rw [uIcc_of_le ht.1, uIcc_of_le ht₀_le_t₁]; exact Icc_subset_Icc_right ht.2)
          simpa using (ContinuousLinearMap.mul ℝ B (exp (t • A₀))).intervalIntegral_comp_comm hg_t
      have hcur_cont_right : ContinuousOn cur (Icc t₀ t₁) :=
        (((continuous_exp_smul A₀).continuousOn).mul hZ_cont).congr hcur_eq_mul
      have hcur_cont : ContinuousOn cur (Icc 0 t₁) := by
        have hunion := (hprev_cont.congr fun t ht ↦
          fundamentalStep_succ_of_le A₀ A₁ τ k ht.2).union_of_isClosed hcur_cont_right
          isClosed_Icc isClosed_Icc
        rwa [Icc_union_Icc_eq_Icc ht₀_nonneg ht₀_le_t₁] at hunion
      refine ⟨hcur_cont, fun t ht ↦ ?_⟩
      by_cases ht_le : t ≤ t₀
      · rw [fundamentalStep_succ_of_le A₀ A₁ τ k ht_le, hprev_int t ⟨ht.1, ht_le⟩]
        congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        rw [fundamentalStep_succ_of_le A₀ A₁ τ k (hs.2.trans ht_le),
          fundamentalStep_succ_of_le A₀ A₁ τ k (by linarith [hs.2, ht_le, hτ])]
      · have ht_gt : t₀ < t := lt_of_not_ge ht_le
        have hZ_deriv : ∀ u ∈ Ioo t₀ t, HasDerivAt Z (g u) u := fun u hu ↦
          (intervalIntegral.integral_hasDerivAt_right
            (hg_int.mono_set (by rw [uIcc_of_le hu.1.le, uIcc_of_le ht₀_le_t₁]
                                 exact Icc_subset_Icc_right (hu.2.le.trans ht.2)))
            ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u
              ⟨hu.1, hu.2.trans_le ht.2⟩)
            (hg_cont.continuousAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))).const_add _
        have hrhs_cont : ContinuousOn (fun u : ℝ ↦ A₀ * cur u + A₁ * cur (u - τ)) (Icc t₀ t) :=
          (continuousOn_const.mul (hcur_cont_right.mono (Icc_subset_Icc_right ht.2))).add
            (continuousOn_const.mul ((hshift_cont.mono (Icc_subset_Icc_right ht.2)).congr
              fun u hu ↦ fundamentalStep_succ_of_le A₀ A₁ τ k
                (by linarith [hu.2.trans ht.2, hcast_t1])))
        have hrhs_int : IntervalIntegrable (fun u ↦ A₀ * cur u + A₁ * cur (u - τ)) volume t₀ t :=
          (uIcc_of_le ht_gt.le ▸ hrhs_cont).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_gt.le
          ((continuous_exp_smul A₀).continuousOn.mul (hZ_cont.mono (Icc_subset_Icc_right ht.2)))
          (fun u hu ↦ by
            have h1 : cur u = exp (u • A₀) * Z u := hcur_eq_mul u ⟨hu.1.le, hu.2.le.trans ht.2⟩
            have h2 : cur (u - τ) = prev (u - τ) :=
              fundamentalStep_succ_of_le A₀ A₁ τ k (by linarith [hu.2.le.trans ht.2, hcast_t1])
            rw [h1, h2]
            convert (hasDerivAt_exp_smul_const' A₀ u).mul (hZ_deriv u hu) using 1
            dsimp [g]; rw [mul_assoc A₀, ← mul_assoc (exp (u • A₀)) (exp ((-u) • A₀)),
              exp_smul_mul_exp_neg_smul, one_mul]) hrhs_int
        change ∫ (y : ℝ) in t₀..t, A₀ * cur y + A₁ * cur (y - τ) =
          exp (t • A₀) * Z t - exp (t₀ • A₀) * Z t₀ at hftc
        have ht0_eq : exp (t₀ • A₀) * Z t₀ = prev t₀ :=
          (hcur_eq_mul t₀ ⟨le_rfl, ht₀_le_t₁⟩).symm.trans
            (fundamentalStep_succ_of_le A₀ A₁ τ k le_rfl)
        rw [ht0_eq, (hcur_eq_mul t ⟨ht_gt.le, ht.2⟩).symm] at hftc
        have heq_left : ∀ s ∈ uIcc 0 t₀,
            A₀ * prev s + A₁ * prev (s - τ) = A₀ * cur s + A₁ * cur (s - τ) := fun s hs ↦ by
          rw [uIcc_of_le ht₀_nonneg] at hs; dsimp only [cur, prev]
          rw [fundamentalStep_succ_of_le A₀ A₁ τ k hs.2,
            fundamentalStep_succ_of_le A₀ A₁ τ k (by linarith [hs.2, hτ])]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_step_rhs A₀ A₁ hτ k hprev_cont t₀
            ⟨ht₀_nonneg, le_rfl⟩).congr fun s hs ↦ heq_left s (uIoc_subset_uIcc hs)) hrhs_int
        have hprev_t0 :
            prev t₀ = 1 + ∫ s in (0 : ℝ)..t₀, (A₀ * prev s + A₁ * prev (s - τ)) :=
          hprev_int t₀ ⟨ht₀_nonneg, le_rfl⟩
        change cur t = 1 + ∫ s in (0 : ℝ)..t, (A₀ * cur s + A₁ * cur (s - τ))
        rw [← hsplit, ← intervalIntegral.integral_congr heq_left, hftc]
        calc cur t = prev t₀ + (cur t - prev t₀) := by abel
          _ = 1 + ((∫ s in (0 : ℝ)..t₀, A₀ * prev s + A₁ * prev (s - τ)) + (cur t - prev t₀)) := by
              rw [hprev_t0]; abel

/-- The fundamental solution `fundamentalOp A₀ A₁ τ` is continuous on `[0, ∞)`. -/
theorem continuousOn_fundamentalOp (A₀ A₁ : B) (τ : ℝ) :
    ContinuousOn (fundamentalOp A₀ A₁ τ) (Ici 0) := by
  by_cases hτ : τ ≤ 0
  · exact ((continuous_exp_smul (A₀ + A₁)).continuousOn).congr fun t ht ↦
      fundamentalOp_of_nonpos_delay A₀ A₁ hτ ht
  · have hτ_pos : 0 < τ := lt_of_not_ge hτ
    intro t ht
    obtain ⟨k, hk⟩ := exists_nat_gt (t / τ)
    have htk : t < ((k + 1 : ℕ) : ℝ) * τ :=
      (div_lt_iff₀ hτ_pos).mp (lt_trans hk (by exact_mod_cast Nat.lt_succ_self k))
    have hmem : Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) * τ) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio (((k + 1 : ℕ) : ℝ) * τ), isOpen_Iio, htk,
        fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
    exact (((fundamentalStep_continuous_and_integral A₀ A₁ hτ_pos k).1.congr fun s hs ↦
      fundamentalOp_eq_fundamentalStep hτ_pos hs.1 hs.2) t ⟨ht, htk.le⟩).mono_of_mem_nhdsWithin
      hmem

/-- Left integral equation for the fundamental solution: for `τ ≥ 0` and `t ≥ 0`,
`X(t) = 1 + ∫ s in 0..t, (A₀ * X(s) + A₁ * X(s - τ))`. -/
theorem fundamentalOp_integral_left (A₀ A₁ : B) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    fundamentalOp A₀ A₁ τ t =
      1 + ∫ s in (0 : ℝ)..t,
        (A₀ * fundamentalOp A₀ A₁ τ s + A₁ * fundamentalOp A₀ A₁ τ (s - τ)) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [fundamentalOp_zero_delay A₀ A₁ ht]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_exp_smul_const' (A₀ + A₁) s)
      ((continuous_const.mul (continuous_exp_smul (A₀ + A₁))).intervalIntegrable 0 t)
    simp only [zero_smul, exp_zero] at hftc
    rw [eq_add_of_sub_eq' hftc.symm]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [sub_zero, fundamentalOp_zero_delay A₀ A₁ hs.1, add_mul]
  · obtain ⟨k, hk⟩ := exists_nat_gt (t / τ)
    have htk : t ≤ ((k + 1 : ℕ) : ℝ) * τ :=
      ((div_lt_iff₀ hτ_pos).mp (lt_trans hk (by exact_mod_cast Nat.lt_succ_self k))).le
    rw [fundamentalOp_eq_fundamentalStep hτ_pos ht htk,
      (fundamentalStep_continuous_and_integral A₀ A₁ hτ_pos k).2 t ⟨ht, htk⟩]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have h1 : fundamentalStep A₀ A₁ τ k s = fundamentalOp A₀ A₁ τ s :=
      (fundamentalOp_eq_fundamentalStep hτ_pos hs.1 (hs.2.trans htk)).symm
    have h2 : fundamentalStep A₀ A₁ τ k (s - τ) = fundamentalOp A₀ A₁ τ (s - τ) := by
      by_cases hst : s - τ < 0
      · rw [fundamentalStep_of_neg hτ_pos k hst, fundamentalOp_of_neg _ _ _ hst]
      · exact (fundamentalOp_eq_fundamentalStep hτ_pos (not_lt.mp hst)
          (by linarith [hs.2, htk, hτ_pos])).symm
    rw [h1, h2]

private lemma intervalIntegrable_fundamentalOp (A₀ A₁ : B) (τ a b : ℝ) :
    IntervalIntegrable (fundamentalOp A₀ A₁ τ) volume a b :=
  intervalIntegrable_of_continuousOn_Ici_of_neg_eq_zero (continuousOn_fundamentalOp A₀ A₁ τ)
    (fun _ ht ↦ fundamentalOp_of_neg A₀ A₁ τ ht) a b

private lemma aestronglyMeasurable_fundamentalOp (A₀ A₁ : B) (τ : ℝ) :
    AEStronglyMeasurable (fundamentalOp A₀ A₁ τ) volume :=
  aestronglyMeasurable_of_continuousOn_Ici_of_neg_eq_zero (continuousOn_fundamentalOp A₀ A₁ τ)
    (fun _ ht ↦ fundamentalOp_of_neg A₀ A₁ τ ht)

private lemma fundamentalOp_unop_integral (A₀ A₁ : B) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ) (hr : 0 ≤ r) :
    MulOpposite.unop (fundamentalOp (MulOpposite.op A₀) (MulOpposite.op A₁) τ r) =
      1 + ∫ s in (0 : ℝ)..r,
        (MulOpposite.unop (fundamentalOp (MulOpposite.op A₀) (MulOpposite.op A₁) τ s) * A₀ +
          MulOpposite.unop (fundamentalOp (MulOpposite.op A₀) (MulOpposite.op A₁) τ (s - τ)) *
            A₁) := by
  let Yop : ℝ → Bᵐᵒᵖ := fundamentalOp (MulOpposite.op A₀) (MulOpposite.op A₁) τ
  let unopCLM : Bᵐᵒᵖ →L[ℝ] B :=
    (MulOpposite.opContinuousLinearEquiv ℝ : B ≃L[ℝ] Bᵐᵒᵖ).symm.toContinuousLinearMap
  have hshift : IntervalIntegrable (fun s ↦ Yop (s - τ)) volume 0 r := by
    simpa using (intervalIntegrable_fundamentalOp (MulOpposite.op A₀) (MulOpposite.op A₁) τ
      (0 - τ) (r - τ)).comp_sub_right τ
  have hcomm := unopCLM.intervalIntegral_comp_comm
    (((intervalIntegrable_fundamentalOp (MulOpposite.op A₀) (MulOpposite.op A₁) τ 0 r).const_mul
      (MulOpposite.op A₀)).add (hshift.const_mul (MulOpposite.op A₁)))
  have happly := congrArg MulOpposite.unop
    (fundamentalOp_integral_left (MulOpposite.op A₀) (MulOpposite.op A₁) hτ hr)
  change MulOpposite.unop (Yop r) = 1 + unopCLM (∫ s in (0 : ℝ)..r, _) at happly
  rw [happly, ← hcomm]
  congr 2

private lemma convolution_variation_of_right_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (act : B →L[ℝ] F →L[ℝ] F)
    (hact_one : ∀ v : F, act 1 v = v)
    (hact_mul : ∀ a b : B, ∀ v : F, act (a * b) v = act a (act b v))
    (A₀ A₁ : B) {τ T : ℝ} (hτ : 0 ≤ τ) {Y : ℝ → B}
    (hY_cont : ContinuousOn Y (Ici 0)) (hY_neg : ∀ r < 0, Y r = 0)
    (hY_int : ∀ r ≥ 0, Y r = 1 + ∫ s in (0 : ℝ)..r, (Y s * A₀ + Y (s - τ) * A₁))
    {x f : ℝ → F} (hx_meas : AEStronglyMeasurable x volume)
    (hx_bdd : ∀ a b : ℝ, ∃ M ≥ 0, ∀ s ∈ Icc a b, ‖x s‖ ≤ M)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ a b : ℝ, ∃ M ≥ 0, ∀ s ∈ Icc a b, ‖f s‖ ≤ M)
    (hx_int : ∀ s ∈ Icc 0 T,
      x s = x 0 + ∫ u in (0 : ℝ)..s, (act A₀ (x u) + act A₁ (x (u - τ)) + f u)) :
    ∀ t ∈ Icc 0 T,
      x t = act (Y t) (x 0) +
        (∫ s in (-τ)..0, act (Y (t - s - τ)) (act A₁ (x s))) +
        ∫ s in (0 : ℝ)..t, act (Y (t - s)) (f s) := by
  have hY_meas := aestronglyMeasurable_of_continuousOn_Ici_of_neg_eq_zero hY_cont hY_neg
  have hY_bdd := fun a b ↦ exists_norm_bound_on_Icc_of_continuousOn_Ici_of_neg_eq_zero
    hY_cont hY_neg a b
  let g : ℝ → F := fun u ↦ act A₀ (x u) + act A₁ (x (u - τ)) + f u
  let FY : ℝ → B := fun v ↦ Y v * A₀ + Y (v - τ) * A₁
  have hx_sh_meas := aestronglyMeasurable_comp_sub_right hx_meas τ
  have hg_meas : AEStronglyMeasurable g volume :=
    (((act A₀).continuous.comp_aestronglyMeasurable hx_meas).add
      ((act A₁).continuous.comp_aestronglyMeasurable hx_sh_meas)).add hf_meas
  have hL_bdd : ∀ (L : F →L[ℝ] F) (h : ℝ → F),
      (∀ a b, ∃ M ≥ 0, ∀ s ∈ Icc a b, ‖h s‖ ≤ M) →
      ∀ a b, ∃ M ≥ 0, ∀ s ∈ Icc a b, ‖L (h s)‖ ≤ M := fun L h hb a b ↦ by
    obtain ⟨M, hM, h1⟩ := hb a b
    exact ⟨‖L‖ * M, by positivity, fun s hs ↦
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h1 s hs) (norm_nonneg _))⟩
  have hx_sh_bdd : ∀ a b : ℝ, ∃ M ≥ 0, ∀ s ∈ Icc a b, ‖x (s - τ)‖ ≤ M := fun a b ↦ by
    obtain ⟨M, hM, h1⟩ := hx_bdd (a - τ) (b - τ)
    exact ⟨M, hM, fun s hs ↦ h1 (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hg_bdd : ∀ a b : ℝ, ∃ M ≥ 0, ∀ u ∈ Icc a b, ‖g u‖ ≤ M := fun a b ↦ by
    obtain ⟨M₁, _, h1⟩ := hx_bdd a b; obtain ⟨M₂, _, h2⟩ := hx_sh_bdd a b
    obtain ⟨M₃, _, h3⟩ := hf_bdd a b
    refine ⟨‖act A₀‖ * M₁ + ‖act A₁‖ * M₂ + M₃, by positivity, fun u hu ↦ ?_⟩
    calc ‖act A₀ (x u) + act A₁ (x (u - τ)) + f u‖
        ≤ ‖act A₀ (x u)‖ + ‖act A₁ (x (u - τ))‖ + ‖f u‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖act A₀‖ * M₁ + ‖act A₁‖ * M₂ + M₃ := by
            gcongr; exacts [(act A₀).le_opNorm (x u) |>.trans (mul_le_mul_of_nonneg_left (h1 u hu)
              (norm_nonneg _)), (act A₁).le_opNorm (x (u - τ)) |>.trans
              (mul_le_mul_of_nonneg_left (h2 u hu) (norm_nonneg _)), h3 u hu]
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ by
    obtain ⟨M, _, hM⟩ := hg_bdd (min a b) (max a b)
    refine (intervalIntegrable_const (c := M)).mono_fun' hg_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs; exact hM s (uIoc_subset_uIcc hs)
  have hFY_int : ∀ a b : ℝ, IntervalIntegrable FY volume a b := fun a b ↦ by
    have hsh : IntervalIntegrable (fun s ↦ Y (s - τ)) volume a b := by
      simpa using (intervalIntegrable_of_continuousOn_Ici_of_neg_eq_zero
        hY_cont hY_neg (a - τ) (b - τ)).comp_sub_right τ
    exact ((intervalIntegrable_of_continuousOn_Ici_of_neg_eq_zero
      hY_cont hY_neg a b).mul_const A₀).add (hsh.mul_const A₁)
  have hFY_meas : AEStronglyMeasurable FY volume :=
    (hY_meas.mul_const A₀).add ((aestronglyMeasurable_comp_sub_right hY_meas τ).mul_const A₁)
  have hFY_bdd : ∀ a b : ℝ, ∃ M ≥ 0, ∀ v ∈ Icc a b, ‖FY v‖ ≤ M := fun a b ↦ by
    obtain ⟨M₁, _, h1⟩ := hY_bdd a b; obtain ⟨M₂, _, h2⟩ := hY_bdd (a - τ) (b - τ)
    refine ⟨M₁ * ‖A₀‖ + M₂ * ‖A₁‖, by positivity, fun v hv ↦ ?_⟩
    calc ‖Y v * A₀ + Y (v - τ) * A₁‖
        ≤ ‖Y v‖ * ‖A₀‖ + ‖Y (v - τ)‖ * ‖A₁‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M₁ * ‖A₀‖ + M₂ * ‖A₁‖ := by
            gcongr; exacts [h1 v hv, h2 (v - τ) ⟨by linarith [hv.1], by linarith [hv.2]⟩]
  intro t ht
  have hFY_sub_meas := aestronglyMeasurable_comp_sub_left hFY_meas t
  obtain ⟨MFY, hMFY_nonneg, hMFY⟩ := hFY_bdd 0 t
  obtain ⟨Mg, _, hMg⟩ := hg_bdd 0 t; obtain ⟨Mx, hMx_nonneg, hMx⟩ := hx_bdd 0 t
  have hswap := integral_triangle_swap (Φ := fun s u ↦ act (FY (t - s)) (g u)) ht.1
    (act.aestronglyMeasurable_comp₂ hFY_sub_meas.restrict.comp_fst hg_meas.restrict.comp_snd)
    ⟨‖act‖ * MFY * Mg, fun s hs u hu ↦ (act.le_opNorm₂ _ _).trans (by
      gcongr; exacts [hMFY (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        hMg u ⟨hu.1.le, hu.2.le⟩])⟩
  let I : F := ∫ s in (0 : ℝ)..t, act (Y (t - s)) (g s)
  let J : F := ∫ s in (0 : ℝ)..t, act (FY (t - s)) (x s)
  have hFY_t_int : IntervalIntegrable (fun s ↦ FY (t - s)) volume 0 t := by
    simpa using ((hFY_int (t - t) (t - 0)).comp_sub_left t).symm
  have hJ_int : IntervalIntegrable (fun s ↦ act (FY (t - s)) (x s)) volume 0 t :=
    intervalIntegrable_bilin_of_meas_bdd act hFY_sub_meas.restrict hx_meas.restrict
      ⟨MFY, hMFY_nonneg, fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; exact hMFY (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
      ⟨Mx, hMx_nonneg, fun s hs ↦ by rw [uIcc_of_le ht.1] at hs; exact hMx s hs⟩
  have hFY_x0_int : IntervalIntegrable (fun s ↦ act (FY (t - s)) (x 0)) volume 0 t :=
    ⟨(act.flip (x 0)).integrable_comp hFY_t_int.1, (act.flip (x 0)).integrable_comp hFY_t_int.2⟩
  have hJ_sub_int :
      IntervalIntegrable (fun s ↦ ∫ u in (0 : ℝ)..s, act (FY (t - s)) (g u)) volume 0 t := by
    refine (hJ_int.sub hFY_x0_int).congr fun s hs ↦ ?_
    rw [uIoc_of_le ht.1] at hs
    have hxs := hx_int s ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [show ∫ u in (0 : ℝ)..s, act (FY (t - s)) (g u) = act (FY (t - s)) (x s - x 0) from by
      rw [show x s - x 0 = ∫ u in (0 : ℝ)..s, g u from sub_eq_of_eq_add' hxs]
      exact (act (FY (t - s))).intervalIntegral_comp_comm (hg_int 0 s), map_sub]
  have hJ_expand :
      J = act (Y t) (x 0) - x 0 + ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, act (FY (t - s)) (g u) := by
    have hcongr : ∀ s ∈ uIcc (0 : ℝ) t,
        act (FY (t - s)) (x s) = act (FY (t - s)) (x 0) +
          ∫ u in (0 : ℝ)..s, act (FY (t - s)) (g u) := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; rw [hx_int s ⟨hs.1, hs.2.trans ht.2⟩, map_add]; congr 1
      exact ((act (FY (t - s))).intervalIntegral_comp_comm (hg_int 0 s)).symm
    have hcov : ∫ s in (0 : ℝ)..t, act (FY (t - s)) (x 0) = act (Y t) (x 0) - x 0 := by
      change ∫ s in (0 : ℝ)..t, (act.flip (x 0)) (FY (t - s)) = _
      rw [(act.flip (x 0)).intervalIntegral_comp_comm hFY_t_int,
        show ∫ s in (0 : ℝ)..t, FY (t - s) = ∫ r in (0 : ℝ)..t, FY r from by simp,
        show ∫ r in (0 : ℝ)..t, FY r = Y t - 1 from (sub_eq_of_eq_add' (hY_int t ht.1)).symm]
      simp [map_sub, hact_one]
    rw [show J = ∫ s in (0 : ℝ)..t, (act (FY (t - s)) (x 0) +
        ∫ u in (0 : ℝ)..s, act (FY (t - s)) (g u)) from
      intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hFY_x0_int hJ_sub_int,
      hcov]
  have hI_int :=
    intervalIntegrable_piecewise_comp_sub_left_mul act hY_cont hY_neg hg_meas hg_bdd t 0 t
  have hI_expand : (∫ u in (0 : ℝ)..t, ∫ s in u..t, act (FY (t - s)) (g u)) = I - (x t - x 0) := by
    have hcongr : ∀ u ∈ uIcc (0 : ℝ) t,
        ∫ s in u..t, act (FY (t - s)) (g u) = act (Y (t - u)) (g u) - g u := fun u hu ↦ by
      rw [uIcc_of_le ht.1] at hu
      have hFYu : IntervalIntegrable (fun s ↦ FY (t - s)) volume u t := by
        simpa using ((hFY_int (t - t) (t - u)).comp_sub_left t).symm
      change ∫ s in u..t, (act.flip (g u)) (FY (t - s)) = _
      rw [(act.flip (g u)).intervalIntegral_comp_comm hFYu,
        show ∫ s in u..t, FY (t - s) = ∫ r in (0 : ℝ)..(t - u), FY r from by simp,
        show ∫ r in (0 : ℝ)..(t - u), FY r = Y (t - u) - 1 from
          (sub_eq_of_eq_add' (hY_int (t - u) (sub_nonneg.mpr hu.2))).symm]
      simp [map_sub, hact_one]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hI_int (hg_int 0 t),
      show ∫ u in (0 : ℝ)..t, g u = x t - x 0 from (sub_eq_of_eq_add' (hx_int t ht)).symm]
  have hIA0 := intervalIntegrable_piecewise_comp_sub_left_mul act hY_cont hY_neg
    ((act A₀).continuous.comp_aestronglyMeasurable hx_meas) (hL_bdd (act A₀) x hx_bdd) t 0 t
  have hIA1 := intervalIntegrable_piecewise_comp_sub_left_mul act hY_cont hY_neg
    ((act A₁).continuous.comp_aestronglyMeasurable hx_sh_meas)
    (hL_bdd (act A₁) (fun s ↦ x (s - τ)) hx_sh_bdd) t 0 t
  have hIf := intervalIntegrable_piecewise_comp_sub_left_mul act hY_cont hY_neg hf_meas hf_bdd t 0 t
  have hI_split : I = (∫ s in (0 : ℝ)..t, act (Y (t - s)) (act A₀ (x s))) +
      (∫ s in (0 : ℝ)..t, act (Y (t - s)) (act A₁ (x (s - τ)))) +
      ∫ s in (0 : ℝ)..t, act (Y (t - s)) (f s) := by
    have hcongr : ∀ s, act (Y (t - s)) (g s) = act (Y (t - s)) (act A₀ (x s)) +
        act (Y (t - s)) (act A₁ (x (s - τ))) + act (Y (t - s)) (f s) := fun s ↦ by
      dsimp [g]; simp only [map_add, add_assoc]
    dsimp [I]; simp_rw [hcongr]
    rw [intervalIntegral.integral_add (hIA0.add hIA1) hIf, intervalIntegral.integral_add hIA0 hIA1]
  have hJA1_int : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ act (Y (t - u - τ)) (act A₁ (x u)))
      volume a b := fun a b ↦
    (intervalIntegrable_piecewise_comp_sub_left_mul act hY_cont hY_neg
      ((act A₁).continuous.comp_aestronglyMeasurable hx_meas)
      (hL_bdd (act A₁) x hx_bdd) (t - τ) a b).congr fun u _ ↦ by
        change act (Y (t - τ - u)) (act A₁ (x u)) = act (Y (t - u - τ)) (act A₁ (x u))
        rw [sub_right_comm]
  have hJ_split : J = (∫ s in (0 : ℝ)..t, act (Y (t - s)) (act A₀ (x s))) +
      ∫ s in (0 : ℝ)..t, act (Y (t - s - τ)) (act A₁ (x s)) := by
    have hcongr : ∀ s, act (FY (t - s)) (x s) =
        act (Y (t - s)) (act A₀ (x s)) + act (Y (t - s - τ)) (act A₁ (x s)) := fun s ↦ by
      dsimp [FY]; simp only [map_add, add_apply, hact_mul]
    dsimp [J]; simp_rw [hcongr]; exact intervalIntegral.integral_add hIA0 (hJA1_int 0 t)
  have hA1_diff :
      (∫ s in (0 : ℝ)..t, act (Y (t - s)) (act A₁ (x (s - τ)))) -
        (∫ s in (0 : ℝ)..t, act (Y (t - s - τ)) (act A₁ (x s))) =
      ∫ s in (-τ)..0, act (Y (t - s - τ)) (act A₁ (x s)) := by
    let G : ℝ → F := fun u ↦ act (Y (t - u - τ)) (act A₁ (x u))
    have hcov : ∫ s in (0 : ℝ)..t, act (Y (t - s)) (act A₁ (x (s - τ))) =
        ∫ u in (-τ)..(t - τ), G u := by
      have hcongr : ∀ s, act (Y (t - s)) (act A₁ (x (s - τ))) = G (s - τ) := fun s ↦ by
        dsimp [G]; rw [show t - (s - τ) - τ = t - s by ring]
      simp_rw [hcongr]; simp
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hJA1_int (-τ) 0)
      (hJA1_int 0 (t - τ))
    have htail := intervalIntegral_eq_sub_tail_zero hτ ht.1 hJA1_int fun s hs ↦ by
      rw [hY_neg (t - s - τ) (by linarith), map_zero, zero_apply]
    rw [hcov, ← hsplit, htail, add_sub_cancel_right]
  have hmain : J = act (Y t) (x 0) - x 0 + I - (x t - x 0) := by
    rw [hJ_expand, hswap, hI_expand]; abel
  have hsolve : x t = act (Y t) (x 0) + (I - J) := by
    have h0 : 0 = act (Y t) (x 0) + (I - J) - x t := add_right_cancel (by
      rw [zero_add]
      calc J = act (Y t) (x 0) - x 0 + I - (x t - x 0) := hmain
        _ = (act (Y t) (x 0) + (I - J) - x t) + J := by abel)
    exact (sub_eq_zero.mp h0.symm).symm
  rw [hsolve, hI_split, hJ_split]
  have hcancel : (∫ s in (0 : ℝ)..t, act (Y (t - s)) (act A₀ (x s))) +
      (∫ s in (0 : ℝ)..t, act (Y (t - s)) (act A₁ (x (s - τ)))) +
      (∫ s in (0 : ℝ)..t, act (Y (t - s)) (f s)) -
      ((∫ s in (0 : ℝ)..t, act (Y (t - s)) (act A₀ (x s))) +
        ∫ s in (0 : ℝ)..t, act (Y (t - s - τ)) (act A₁ (x s))) =
      ((∫ s in (0 : ℝ)..t, act (Y (t - s)) (act A₁ (x (s - τ)))) -
        ∫ s in (0 : ℝ)..t, act (Y (t - s - τ)) (act A₁ (x s))) +
        ∫ s in (0 : ℝ)..t, act (Y (t - s)) (f s) := by abel
  rw [hcancel, hA1_diff, add_assoc]

private lemma fundamentalOp_eq_opposite (A₀ A₁ : B) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ t : ℝ, fundamentalOp A₀ A₁ τ t =
      MulOpposite.unop (fundamentalOp (MulOpposite.op A₀) (MulOpposite.op A₁) τ t) := fun t ↦ by
  let Y : ℝ → B := fun r ↦
    MulOpposite.unop (fundamentalOp (MulOpposite.op A₀) (MulOpposite.op A₁) τ r)
  have hY_neg : ∀ r < 0, Y r = 0 := fun r hr ↦ by
    dsimp [Y]; rw [fundamentalOp_of_neg _ _ _ hr, MulOpposite.unop_zero]
  rcases lt_or_ge t 0 with ht_neg | ht
  · exact (fundamentalOp_of_neg A₀ A₁ τ ht_neg).trans (hY_neg t ht_neg).symm
  have hconv := convolution_variation_of_right_integral (ContinuousLinearMap.mul ℝ B)
    (fun v ↦ one_mul v) (fun a b v ↦ mul_assoc a b v) A₀ A₁ hτ
    ((MulOpposite.opContinuousLinearEquiv ℝ : B ≃L[ℝ] Bᵐᵒᵖ).symm.continuous.comp_continuousOn
      (continuousOn_fundamentalOp _ _ τ))
    hY_neg (fun r hr ↦ fundamentalOp_unop_integral A₀ A₁ hτ r hr)
    (aestronglyMeasurable_fundamentalOp A₀ A₁ τ)
    (fun a b ↦ exists_norm_bound_on_Icc_of_continuousOn_Ici_of_neg_eq_zero
      (continuousOn_fundamentalOp A₀ A₁ τ) (fun _ hr ↦ fundamentalOp_of_neg A₀ A₁ τ hr) a b)
    aestronglyMeasurable_const (fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩)
    (T := t) (x := fundamentalOp A₀ A₁ τ) (f := 0) (fun s hs ↦ by
      simpa using fundamentalOp_integral_left A₀ A₁ hτ hs.1) t ⟨ht, le_rfl⟩
  have hneg_zero : ∫ s in (-τ)..0, Y (t - s - τ) * (A₁ * fundamentalOp A₀ A₁ τ s) = 0 :=
    intervalIntegral_neg_interval_eq_zero hτ fun u hu ↦ by
      change Y (t - u - τ) * (A₁ * fundamentalOp A₀ A₁ τ u) = 0
      rw [fundamentalOp_of_neg A₀ A₁ τ hu, mul_zero, mul_zero]
  simpa [Y, hneg_zero] using hconv

/-- Right integral equation (adjoint symmetry) for the fundamental solution: for `τ ≥ 0` and
`t ≥ 0`, `X(t) = 1 + ∫ s in 0..t, (X(s) * A₀ + X(s - τ) * A₁)`. -/
theorem fundamentalOp_integral_right (A₀ A₁ : B) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    fundamentalOp A₀ A₁ τ t =
      1 + ∫ s in (0 : ℝ)..t,
        (fundamentalOp A₀ A₁ τ s * A₀ + fundamentalOp A₀ A₁ τ (s - τ) * A₁) := by
  simpa only [← fundamentalOp_eq_opposite A₀ A₁ hτ] using
    fundamentalOp_unop_integral A₀ A₁ hτ t ht

/-- A priori Grönwall exponential bound on the fundamental solution: for `τ ≥ 0` and `t ≥ 0`,
`‖fundamentalOp A₀ A₁ τ t‖ ≤ ‖(1 : B)‖ * Real.exp ((‖A₀‖ + ‖A₁‖) * t)`. -/
theorem norm_fundamentalOp_le_exp (A₀ A₁ : B) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    ‖fundamentalOp A₀ A₁ τ t‖ ≤ ‖(1 : B)‖ * Real.exp ((‖A₀‖ + ‖A₁‖) * t) := by
  let X : ℝ → B := fundamentalOp A₀ A₁ τ
  have hgron : ∀ r ∈ Icc 0 t,
      ‖X r‖ ≤ ‖(1 : B)‖ + (‖A₀‖ + ‖A₁‖) * ∫ s in (0 : ℝ)..r, ‖X s‖ := fun r hr ↦ by
    have hXr := fundamentalOp_integral_left A₀ A₁ hτ hr.1
    have hX_sh : IntervalIntegrable (fun s ↦ X (s - τ)) volume 0 r := by
      simpa using (intervalIntegrable_fundamentalOp A₀ A₁ τ (0 - τ) (r - τ)).comp_sub_right τ
    have hint_norm : ‖∫ s in (0 : ℝ)..r, (A₀ * X s + A₁ * X (s - τ))‖ ≤
        ‖A₀‖ * (∫ s in (0 : ℝ)..r, ‖X s‖) + ‖A₁‖ * (∫ s in (0 : ℝ)..r, ‖X (s - τ)‖) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          ((intervalIntegrable_fundamentalOp A₀ A₁ τ 0 r).norm.const_mul ‖A₀‖)
          (hX_sh.norm.const_mul ‖A₁‖)]
      refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
        (intervalIntegral.integral_mono_on hr.1
          (((intervalIntegrable_fundamentalOp A₀ A₁ τ 0 r).const_mul A₀).add
            (hX_sh.const_mul A₁)).norm
          (((intervalIntegrable_fundamentalOp A₀ A₁ τ 0 r).norm.const_mul ‖A₀‖).add
            (hX_sh.norm.const_mul ‖A₁‖))
          fun _ _ ↦ (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
    have hdelay_le : ∫ s in (0 : ℝ)..r, ‖X (s - τ)‖ ≤ ∫ s in (0 : ℝ)..r, ‖X s‖ := by
      have hcov : ∫ s in (0 : ℝ)..r, ‖X (s - τ)‖ = ∫ u in (-τ)..(r - τ), ‖X u‖ := by
        simpa using intervalIntegral.integral_comp_sub_right
          (fun u ↦ ‖X u‖) τ (a := (0 : ℝ)) (b := r)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_fundamentalOp A₀ A₁ τ (-τ) 0).norm
        (intervalIntegrable_fundamentalOp A₀ A₁ τ 0 (r - τ)).norm
      have hneg0 : ∫ u in (-τ)..0, ‖X u‖ = 0 :=
        intervalIntegral_neg_interval_eq_zero hτ fun u hu ↦ by
          simp [show X u = 0 from fundamentalOp_of_neg A₀ A₁ τ hu]
      rw [hcov, ← hsplit, hneg0, zero_add]
      by_cases hrτ : r ≤ τ
      · have h0_le : ∫ u in (0 : ℝ)..(r - τ), ‖X u‖ = 0 := by
          rw [intervalIntegral.integral_symm, neg_eq_zero,
            intervalIntegral.integral_of_le (sub_nonpos.mpr hrτ), integral_Ioc_eq_integral_Ioo]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
            simp [show X u = 0 from fundamentalOp_of_neg A₀ A₁ τ hu.2]
        rw [h0_le]; exact intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ norm_nonneg _
      · exact intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr (lt_of_not_ge hrτ).le)
          (by linarith [hτ]) (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (intervalIntegrable_fundamentalOp A₀ A₁ τ 0 r).norm
    have hnorm_add : ‖X r‖ ≤ ‖(1 : B)‖ + ‖∫ s in (0 : ℝ)..r, (A₀ * X s + A₁ * X (s - τ))‖ := by
      change ‖fundamentalOp A₀ A₁ τ r‖ ≤ _; rw [hXr]; exact norm_add_le (1 : B) _
    nlinarith [norm_nonneg A₁]
  have hX_cont : ContinuousOn (fun s ↦ ‖X s‖) (Icc 0 t) :=
    (continuousOn_fundamentalOp A₀ A₁ τ).norm.mono Icc_subset_Ici_self
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral
    hX_cont.integrableOn_Icc (add_nonneg (norm_nonneg _) (norm_nonneg _))
    ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ hgron r hr)
    ⟨ht, le_rfl⟩ (hgron t ⟨ht, le_rfl⟩)

end FundamentalOpAnalysis

/-! ### Matrix Specialization of the Fundamental Solution -/

section FundamentalMatrix

/-- The fundamental matrix solution `X(t) ∈ Matrix (Fin d) (Fin d) ℝ` of the discrete-delay
system `x'(t) = J₀ *ᵥ x(t) + J₁ *ᵥ x(t - τ)`. -/
noncomputable def fundamentalMatrix {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix'
    (fundamentalOp J₀.mulVecLin.toContinuousLinearMap
      J₁.mulVecLin.toContinuousLinearMap τ t).toLinearMap

/-- Definitional unfolding of `ODE.fundamentalMatrix`. -/
theorem fundamentalMatrix_def {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ t : ℝ) :
    fundamentalMatrix J₀ J₁ τ t =
      LinearMap.toMatrix'
        (fundamentalOp J₀.mulVecLin.toContinuousLinearMap
          J₁.mulVecLin.toContinuousLinearMap τ t).toLinearMap := rfl

/-- Action of `fundamentalMatrix` on a vector equals the action of `fundamentalOp`. -/
@[simp, grind =]
theorem fundamentalMatrix_mulVec {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ t : ℝ)
    (v : Fin d → ℝ) :
    fundamentalMatrix J₀ J₁ τ t *ᵥ v =
      fundamentalOp J₀.mulVecLin.toContinuousLinearMap
        J₁.mulVecLin.toContinuousLinearMap τ t v := by
  rw [fundamentalMatrix_def, LinearMap.toMatrix'_mulVec]; rfl

/-- The fundamental matrix vanishes for negative times. -/
@[simp, grind =]
theorem fundamentalMatrix_of_neg {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    {t : ℝ} (ht : t < 0) :
    fundamentalMatrix J₀ J₁ τ t = 0 := by
  rw [fundamentalMatrix_def, fundamentalOp_of_neg _ _ _ ht]; ext i j; simp

/-- At `t = 0`, the fundamental matrix equals the identity matrix `1`. -/
@[simp, grind =]
theorem fundamentalMatrix_zero {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    fundamentalMatrix J₀ J₁ τ 0 = 1 := by
  rw [fundamentalMatrix_def, fundamentalOp_zero]; exact LinearMap.toMatrix'_id

/-- Entrywise continuity of `fundamentalMatrix J₀ J₁ τ` on `[0, ∞)`. -/
theorem continuousOn_fundamentalMatrix {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    ContinuousOn (fundamentalMatrix J₀ J₁ τ) (Ici 0) := by
  change ContinuousOn (fun t i j ↦ fundamentalMatrix J₀ J₁ τ t i j) (Ici 0)
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
  have hcol : ContinuousOn (fun t ↦ fundamentalMatrix J₀ J₁ τ t *ᵥ Pi.single j 1) (Ici 0) :=
    ((ContinuousLinearMap.apply ℝ (Fin d → ℝ) (Pi.single j 1)).continuous.comp_continuousOn
      (continuousOn_fundamentalOp J₀.mulVecLin.toContinuousLinearMap
        J₁.mulVecLin.toContinuousLinearMap τ)).congr fun t _ ↦
      fundamentalMatrix_mulVec J₀ J₁ τ t (Pi.single j 1)
  exact ((continuous_apply i).comp_continuousOn hcol).congr fun t _ ↦ by simp

end FundamentalMatrix

/-! ### Variation-of-Constants Formula for Discrete-Delay Equations -/

section VariationOfConstants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Variation-of-constants formula (integral formulation)**: if `0 ≤ τ`, `0 ≤ T`, `x` is
continuous on `[-τ, T]`, `f` is continuous on `[0, T]`, and `x` satisfies the integral equation
`x t = x 0 + ∫ s in 0..t, (A₀ (x s) + A₁ (x (s - τ)) + f s)` on `[0, T]`, then for all
`t ∈ [0, T]`,
`x t = X(t) (x 0) + (∫ s in (-τ)..0, X(t - s - τ) (A₁ (x s))) + ∫ s in 0..t, X(t - s) (f s)`. -/
theorem variationOfConstants_of_integral (A₀ A₁ : E →L[ℝ] E) {τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) {x f : ℝ → E}
    (hx_cont : ContinuousOn x (Icc (-τ) T)) (hf_cont : ContinuousOn f (Icc 0 T))
    (hx_int : ∀ t ∈ Icc 0 T,
      x t = x 0 + ∫ s in (0 : ℝ)..t, (A₀ (x s) + A₁ (x (s - τ)) + f s)) :
    ∀ t ∈ Icc 0 T,
      x t = fundamentalOp A₀ A₁ τ t (x 0) +
        (∫ s in (-τ)..0, fundamentalOp A₀ A₁ τ (t - s - τ) (A₁ (x s))) +
        ∫ s in (0 : ℝ)..t, fundamentalOp A₀ A₁ τ (t - s) (f s) := by
  let xExt : ℝ → E := fun s ↦ x (projIcc (-τ) T (by linarith) s)
  let fExt : ℝ → E := fun s ↦ f (projIcc 0 T hT s)
  have hxExt_cont : Continuous xExt :=
    hx_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun s ↦ (projIcc (-τ) T (by linarith) s).property
  have hfExt_cont : Continuous fExt :=
    hf_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun s ↦ (projIcc 0 T hT s).property
  have hxExt_eq : ∀ s ∈ Icc (-τ) T, xExt s = x s := fun s hs ↦ by
    dsimp [xExt]; rw [projIcc_of_mem (by linarith) hs]
  have hfExt_eq : ∀ s ∈ Icc 0 T, fExt s = f s := fun s hs ↦ by
    dsimp [fExt]; rw [projIcc_of_mem hT hs]
  have hcont_bdd : ∀ {h : ℝ → E}, Continuous h → ∀ a b : ℝ, ∃ M ≥ 0, ∀ s ∈ Icc a b, ‖h s‖ ≤ M :=
    fun hh a b ↦ by
      by_cases hab : a ≤ b
      · obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
          hh.continuousOn
        exact ⟨max M 0, le_max_right M 0, fun s hs ↦ (hM s hs).trans (le_max_left M 0)⟩
      · exact ⟨0, le_rfl, fun s hs ↦ (hab (hs.1.trans hs.2)).elim⟩
  have hxExt_int : ∀ s ∈ Icc 0 T,
      xExt s = xExt 0 + ∫ u in (0 : ℝ)..s, (A₀ (xExt u) + A₁ (xExt (u - τ)) + fExt u) := by
    intro s hs
    rw [hxExt_eq s ⟨by linarith [hs.1, hτ], hs.2⟩,
      hxExt_eq 0 ⟨neg_nonpos.mpr hτ, hT⟩, hx_int s hs]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs.1] at hu
    rw [hxExt_eq u ⟨by linarith [hu.1, hτ], hu.2.trans hs.2⟩,
      hxExt_eq (u - τ) ⟨by linarith [hu.1], by linarith [hu.2, hs.2, hτ]⟩,
      hfExt_eq u ⟨hu.1, hu.2.trans hs.2⟩]
  have hconv := convolution_variation_of_right_integral (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) A₀ A₁ hτ (continuousOn_fundamentalOp A₀ A₁ τ)
    (fun _ hr ↦ fundamentalOp_of_neg A₀ A₁ τ hr)
    (fun _ hr ↦ fundamentalOp_integral_right A₀ A₁ hτ hr)
    hxExt_cont.aestronglyMeasurable (hcont_bdd hxExt_cont)
    hfExt_cont.aestronglyMeasurable (hcont_bdd hfExt_cont) hxExt_int
  intro t ht
  have ht_res := hconv t ht
  rw [hxExt_eq t ⟨by linarith [ht.1, hτ], ht.2⟩, hxExt_eq 0 ⟨neg_nonpos.mpr hτ, hT⟩] at ht_res
  simp only [ContinuousLinearMap.coe_id', id_eq] at ht_res
  rw [ht_res]; congr 1
  · congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (neg_nonpos.mpr hτ)] at hs; rw [hxExt_eq s ⟨hs.1, hs.2.trans hT⟩]
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; rw [hfExt_eq s ⟨hs.1, hs.2.trans ht.2⟩]

/-- **Variation-of-constants formula (differentiable formulation)**: if `0 ≤ τ`, `0 ≤ T`, `x` is
continuous on `[-τ, T]`, `f` is continuous on `[0, T]`, and
`HasDerivAt x (A₀ (x t) + A₁ (x (t - τ)) + f t) t` for all `t ∈ (0, T)`, then for all `t ∈ [0, T]`,
`x t = X(t) (x 0) + (∫ s in (-τ)..0, X(t - s - τ) (A₁ (x s))) + ∫ s in 0..t, X(t - s) (f s)`. -/
theorem variationOfConstants (A₀ A₁ : E →L[ℝ] E) {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {x f : ℝ → E} (hx_cont : ContinuousOn x (Icc (-τ) T)) (hf_cont : ContinuousOn f (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (A₀ (x t) + A₁ (x (t - τ)) + f t) t) :
    ∀ t ∈ Icc 0 T,
      x t = fundamentalOp A₀ A₁ τ t (x 0) +
        (∫ s in (-τ)..0, fundamentalOp A₀ A₁ τ (t - s - τ) (A₁ (x s))) +
        ∫ s in (0 : ℝ)..t, fundamentalOp A₀ A₁ τ (t - s) (f s) := by
  refine variationOfConstants_of_integral A₀ A₁ hτ hT hx_cont hf_cont fun t ht ↦ ?_
  have hrhs_cont : ContinuousOn (fun s ↦ A₀ (x s) + A₁ (x (s - τ)) + f s) (Icc 0 t) :=
    ((A₀.continuous.comp_continuousOn (hx_cont.mono (Icc_subset_Icc (neg_nonpos.mpr hτ) ht.2))).add
      (A₁.continuous.comp_continuousOn (hx_cont.comp (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ by
          change s - τ ∈ Icc (-τ) T
          exact ⟨by linarith [hs.1], by linarith [hs.2, ht.2, hτ]⟩))).add
      (hf_cont.mono (Icc_subset_Icc_right ht.2))
  exact eq_add_of_sub_eq' (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx_cont.mono (Icc_subset_Icc (neg_nonpos.mpr hτ) ht.2))
    (fun s hs ↦ hx_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (uIcc_of_le ht.1 ▸ hrhs_cont).intervalIntegrable).symm

/-- Matrix specialization of `ODE.variationOfConstants` on `Fin d → ℝ`. -/
theorem variationOfConstants_matrix {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T) {x f : ℝ → Fin d → ℝ}
    (hx_cont : ContinuousOn x (Icc (-τ) T)) (hf_cont : ContinuousOn f (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (J₀ *ᵥ x t + J₁ *ᵥ x (t - τ) + f t) t) :
    ∀ t ∈ Icc 0 T,
      x t = fundamentalMatrix J₀ J₁ τ t *ᵥ x 0 +
        (∫ s in (-τ)..0, fundamentalMatrix J₀ J₁ τ (t - s - τ) *ᵥ (J₁ *ᵥ x s)) +
        ∫ s in (0 : ℝ)..t, fundamentalMatrix J₀ J₁ τ (t - s) *ᵥ f s := by
  have hvoc := variationOfConstants J₀.mulVecLin.toContinuousLinearMap
    J₁.mulVecLin.toContinuousLinearMap hτ hT hx_cont hf_cont hx_deriv
  intro t ht
  simpa only [fundamentalMatrix_mulVec, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply] using hvoc t ht

end VariationOfConstants

/-! ### Explicit Method-of-Steps Witness -/

section Witnesses

/-- **Explicit method-of-steps witness for the scalar delay equation `x'(t) = -x(t - τ)`.**
With `J₀ = 0` and `J₁ = [-1]`:
1. At `τ = 0`, `fundamentalMatrix J₀ J₁ 0 t 0 0 = Real.exp (-t)` for all `t ≥ 0`;
2. For every `τ > 0`, `fundamentalMatrix J₀ J₁ τ t 0 0` equals `0` for `t < 0`, `1` on `[0, τ]`,
   and `1 - (t - τ)` on `[τ, 2 * τ]`. -/
theorem fundamentalMatrix_neg_one_witness :
    let J₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let J₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    (∀ t : ℝ, 0 ≤ t → fundamentalMatrix J₀ J₁ 0 t 0 0 = Real.exp (-t)) ∧
    (∀ τ : ℝ, 0 < τ →
      (∀ t : ℝ, t < 0 → fundamentalMatrix J₀ J₁ τ t 0 0 = 0) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ τ → fundamentalMatrix J₀ J₁ τ t 0 0 = 1) ∧
      (∀ t : ℝ, τ ≤ t → t ≤ 2 * τ → fundamentalMatrix J₀ J₁ τ t 0 0 = 1 - (t - τ))) := by
  intro J₀ J₁
  let A₀ : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := J₀.mulVecLin.toContinuousLinearMap
  let A₁ : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := J₁.mulVecLin.toContinuousLinearMap
  have hA₀ : A₀ = 0 := by ext v i; simp [A₀, J₀]
  have hA₁ : A₁ = -1 := by
    ext v i
    simp [A₁, J₁, Matrix.mulVec, dotProduct, Fin.eq_zero i]
  have entry_eq : ∀ (τ t c : ℝ),
      fundamentalOp A₀ A₁ τ t = c • (1 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) →
      fundamentalMatrix J₀ J₁ τ t 0 0 = c := by
    intro τ t c h
    have hmul : (fundamentalMatrix J₀ J₁ τ t *ᵥ Pi.single 0 1) 0 =
        (fundamentalOp A₀ A₁ τ t (Pi.single 0 1)) 0 :=
      congrFun (fundamentalMatrix_mulVec J₀ J₁ τ t (Pi.single 0 1)) 0
    simpa [h] using hmul
  refine ⟨fun t ht ↦ entry_eq 0 t (Real.exp (-t)) ?_, fun τ hτ ↦ ⟨fun t ht ↦ ?_,
    fun t ht0 ht1 ↦ entry_eq τ t 1 ?_, fun t ht1 ht2 ↦ entry_eq τ t (1 - (t - τ)) ?_⟩⟩
  · rw [fundamentalOp_zero_delay A₀ A₁ ht, hA₀, hA₁, zero_add, smul_neg, ← neg_smul,
      NormedSpace.exp_real_smul_one]
  · rw [fundamentalMatrix_of_neg _ _ _ ht, Matrix.zero_apply]
  · rw [fundamentalOp_of_mem_Icc_zero A₀ A₁ hτ ht0 ht1, hA₀, smul_zero, NormedSpace.exp_zero,
      one_smul]
  · have hk1 : ((0 + 1 : ℕ) : ℝ) * τ = τ := by simp
    have hk2 : ((0 + 2 : ℕ) : ℝ) * τ = 2 * τ := by push_cast; ring
    have hτ_val : fundamentalOp A₀ A₁ τ τ = 1 := by
      rw [fundamentalOp_of_mem_Icc_zero A₀ A₁ hτ hτ.le le_rfl, hA₀, smul_zero, NormedSpace.exp_zero]
    have hcongr : ∀ s ∈ uIcc τ t,
        NormedSpace.exp ((t - s) • A₀) * (A₁ * fundamentalOp A₀ A₁ τ (s - τ)) = -1 := by
      intro s hs
      rw [uIcc_of_le ht1] at hs
      have hsub : fundamentalOp A₀ A₁ τ (s - τ) = 1 := by
        rw [fundamentalOp_of_mem_Icc_zero A₀ A₁ hτ (sub_nonneg.mpr hs.1) (by linarith [hs.2, ht2]),
          hA₀, smul_zero, NormedSpace.exp_zero]
      rw [hsub, mul_one, hA₁, hA₀, smul_zero, NormedSpace.exp_zero, one_mul]
    rw [fundamentalOp_duhamel A₀ A₁ hτ 0 (by rw [hk1]; exact ht1) (by rw [hk2]; exact ht2),
      hk1, hτ_val, intervalIntegral.integral_congr hcongr, hA₀, smul_zero, NormedSpace.exp_zero,
      one_mul, intervalIntegral.integral_const, smul_neg, ← sub_eq_add_neg, sub_smul (1 : ℝ),
      one_smul]

end Witnesses

end ODE
