module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Backstepping Energy Estimates, Moving-Boundary Leibniz Rules, and Volterra Bounds

This module collects core one-dimensional analytic tools used in PDE backstepping stability
analysis on fixed and moving spatial domains, proved entirely under standard Lean axioms.

## Main declarations

* `PDE.Backstepping.sq_integral_mul_le_mul_integral_sq`,
  `PDE.Backstepping.sq_integral_le_mul_integral_sq`,
  `PDE.Backstepping.abs_integral_mul_le_young`: interval Cauchy-Schwarz and Young inequalities
  for continuous functions on `[a, b]`.
* `PDE.Backstepping.agmon_of_right_zero`, `PDE.Backstepping.agmon_left_end_of_right_zero`,
  `PDE.Backstepping.agmon_of_left_zero`, `PDE.Backstepping.poincare_of_right_zero`,
  `PDE.Backstepping.poincare_of_left_zero`: sharp 1D Agmon and Poincare inequalities under
  homogeneous right or left endpoint conditions.
* `PDE.Backstepping.hasDerivAt_integral_moving_upper`,
  `PDE.Backstepping.hasDerivAt_integral_param_const`,
  `PDE.Backstepping.hasDerivAt_integral_moving_lower`,
  `PDE.Backstepping.hasDerivAt_integral_upper_self`,
  `PDE.Backstepping.hasDerivAt_integral_lower_self`: Leibniz differentiation rules for
  parametric and moving-boundary integrals via the mean value theorem and compactness.
* `PDE.Backstepping.exp_decay_of_hasDerivAt_le_moving`,
  `PDE.Backstepping.exp_decay_of_hasDerivAt_le_neg_mul`,
  `PDE.Backstepping.exp_decay_of_hasDerivAt_le_moving_bdd`: Lyapunov differential inequality
  comparison lemmas with moving-boundary growth weights.
* `PDE.Backstepping.integral_sq_volterra_lower_le`,
  `PDE.Backstepping.integral_sq_volterra_upper_le`,
  `PDE.Backstepping.integral_sq_volterra_upper_add_scalar_le`,
  `PDE.Backstepping.integral_sq_double_volterra_lower_le`: `L²` norm bounds for lower, upper,
  scalar-augmented, and iterated Volterra integral operators.

## References

* Shumon Koga, Miroslav Krstic, *State Estimation of the Stefan PDE: A Tutorial on Design and
  Applications to Polar Ice and Batteries*, arXiv:2111.11617 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace PDE.Backstepping

/-! ### 1. Interval Cauchy-Schwarz and Young Inequalities -/

/-- Interval Cauchy-Schwarz inequality for continuous real-valued functions on `[a, b]`. -/
theorem sq_integral_mul_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  set A : ℝ := ∫ x in a..b, g x ^ 2
  set B : ℝ := ∫ x in a..b, f x * g x
  set C : ℝ := ∫ x in a..b, f x ^ 2
  have hfi : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfgi : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hA_nonneg : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ ↦ sq_nonneg (g x))
  have hquad : ∀ t : ℝ, 0 ≤ C + 2 * t * B + t ^ 2 * A := by
    intro t
    have h0 : 0 ≤ ∫ x in a..b, (f x + t * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ ↦ sq_nonneg _)
    have hexp :
        (fun x ↦ (f x + t * g x) ^ 2) =
          fun x ↦ (f x ^ 2 + (2 * t) * (f x * g x)) + t ^ 2 * g x ^ 2 := by
      ext x
      ring
    rw [hexp, intervalIntegral.integral_add (hfi.add (hfgi.const_mul (2 * t)))
        (hgi.const_mul (t ^ 2)),
      intervalIntegral.integral_add hfi (hfgi.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    linarith
  rcases hA_nonneg.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h := hquad (-(C + 1) / (2 * B))
      rw [← hA0] at h
      have hcancel : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by
        field_simp [hBne]
      linarith
    rw [hB0, ← hA0]
    simp
  · have h := hquad (-B / A)
    have hA_ne : A ≠ 0 := hApos.ne'
    have hsimp : C + 2 * (-B / A) * B + (-B / A) ^ 2 * A = C - B ^ 2 / A := by
      field_simp [hA_ne]
      ring
    rw [hsimp] at h
    have hmul := mul_nonneg h hApos.le
    have hmul_eq : (C - B ^ 2 / A) * A = C * A - B ^ 2 := by
      field_simp [hA_ne]
    linarith

/-- Interval Jensen/Cauchy-Schwarz inequality bounding `(∫_a^b f)^2` by `(b - a) ∫_a^b f^2`. -/
theorem sq_integral_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  have h := sq_integral_mul_le_mul_integral_sq hab hf (continuousOn_const (c := (1 : ℝ)))
  simp only [mul_one, one_pow, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- Interval Young inequality with parameter `ε > 0` for continuous functions on `[a, b]`. -/
theorem abs_integral_mul_le_young {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    |∫ x in a..b, f x * g x| ≤
      (ε / 2) * (∫ x in a..b, f x ^ 2) + (1 / (2 * ε)) * (∫ x in a..b, g x ^ 2) := by
  have hfi : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfgi : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hrhs_int :
      IntervalIntegrable (fun x ↦ (ε / 2) * f x ^ 2 + (1 / (2 * ε)) * g x ^ 2) volume a b :=
    (hfi.const_mul (ε / 2)).add (hgi.const_mul (1 / (2 * ε)))
  have hrhs_eq :
      ∫ x in a..b, ((ε / 2) * f x ^ 2 + (1 / (2 * ε)) * g x ^ 2) =
        (ε / 2) * (∫ x in a..b, f x ^ 2) + (1 / (2 * ε)) * (∫ x in a..b, g x ^ 2) := by
    rw [intervalIntegral.integral_add (hfi.const_mul (ε / 2)) (hgi.const_mul (1 / (2 * ε))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hpt : ∀ u v : ℝ,
      |u * v| ≤ (ε / 2) * u ^ 2 + (1 / (2 * ε)) * v ^ 2 := by
    intro u v
    have h2ε : 0 < 2 * ε := by linarith
    rw [abs_le]
    constructor
    · have hsq : 0 ≤ (ε * u + v) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) h2ε.le
      have hid : (ε * u + v) ^ 2 / (2 * ε) =
          (ε / 2) * u ^ 2 + (1 / (2 * ε)) * v ^ 2 + u * v := by
        field_simp [hε.ne']
        ring
      linarith
    · have hsq : 0 ≤ (ε * u - v) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) h2ε.le
      have hid : (ε * u - v) ^ 2 / (2 * ε) =
          (ε / 2) * u ^ 2 + (1 / (2 * ε)) * v ^ 2 - u * v := by
        field_simp [hε.ne']
        ring
      linarith
  rw [abs_le]
  constructor
  · have hfgi_neg : IntervalIntegrable (fun x ↦ -(f x * g x)) volume a b := hfgi.neg
    have hle := intervalIntegral.integral_mono_on hab hfgi_neg hrhs_int
      (fun x _ ↦ neg_le.mp (abs_le.mp (hpt (f x) (g x))).1)
    rw [intervalIntegral.integral_neg, hrhs_eq] at hle
    linarith
  · have hle := intervalIntegral.integral_mono_on hab hfgi hrhs_int
      (fun x _ ↦ (abs_le.mp (hpt (f x) (g x))).2)
    rw [hrhs_eq] at hle
    exact hle

/-! ### 2. One-Dimensional Agmon and Poincare Inequalities -/

private lemma integral_id_eq (a b : ℝ) : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x _ ↦ by
    have h := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2
    convert h using 1
    ring
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume a b := continuous_id.intervalIntegrable a b
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hid
  linarith [show b * b / 2 - a * a / 2 = (b ^ 2 - a ^ 2) / 2 by ring]

/-- One-dimensional Agmon inequality on `[a, b]` when `f b = 0`. -/
theorem agmon_of_right_zero {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hb : f b = 0)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f x ^ 2 ≤ (b - x) * ∫ y in a..b, f' y ^ 2 := by
  have hf_sub : ContinuousOn f (Set.Icc x b) := hf.mono (Set.Icc_subset_Icc_left hx.1)
  have hf'_sub : ContinuousOn f' (Set.Icc x b) := hf'.mono (Set.Icc_subset_Icc_left hx.1)
  have hftc : ∫ y in x..b, f' y = f b - f x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 hf_sub
      (fun y hy ↦ hderiv y ⟨lt_of_le_of_lt hx.1 hy.1, hy.2⟩)
      (hf'_sub.intervalIntegrable_of_Icc hx.2)
  have hfx_sq : f x ^ 2 = (∫ y in x..b, f' y) ^ 2 := by
    rw [hftc, hb]
    ring
  have hcs := sq_integral_le_mul_integral_sq hx.2 hf'_sub
  have hint_le : ∫ y in x..b, f' y ^ 2 ≤ ∫ y in a..b, f' y ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (((hf'.pow 2).mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
        (μ := volume) hx.1)
      ((hf'_sub.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.2)
    simp only [Pi.pow_apply] at hsplit
    have hnonneg : 0 ≤ ∫ y in a..x, f' y ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 (fun y _ ↦ sq_nonneg _)
    linarith
  have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
  calc
    f x ^ 2 = (∫ y in x..b, f' y) ^ 2 := hfx_sq
    _ ≤ (b - x) * ∫ y in x..b, f' y ^ 2 := hcs
    _ ≤ (b - x) * ∫ y in a..b, f' y ^ 2 := mul_le_mul_of_nonneg_left hint_le hbx

/-- Left-endpoint Agmon inequality on `[a, b]` when `f b = 0`. -/
theorem agmon_left_end_of_right_zero {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hb : f b = 0) :
    f a ^ 2 ≤ (b - a) * ∫ y in a..b, f' y ^ 2 :=
  agmon_of_right_zero hf hf' hderiv hb ⟨le_rfl, hab⟩

/-- One-dimensional Agmon inequality on `[a, b]` when `f a = 0`. -/
theorem agmon_of_left_zero {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (ha : f a = 0)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f x ^ 2 ≤ (x - a) * ∫ y in a..b, f' y ^ 2 := by
  have hf_sub : ContinuousOn f (Set.Icc a x) := hf.mono (Set.Icc_subset_Icc_right hx.2)
  have hf'_sub : ContinuousOn f' (Set.Icc a x) := hf'.mono (Set.Icc_subset_Icc_right hx.2)
  have hftc : ∫ y in a..x, f' y = f x - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hf_sub
      (fun y hy ↦ hderiv y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩)
      (hf'_sub.intervalIntegrable_of_Icc hx.1)
  have hfx_sq : f x ^ 2 = (∫ y in a..x, f' y) ^ 2 := by
    rw [hftc, ha, sub_zero]
  have hcs := sq_integral_le_mul_integral_sq hx.1 hf'_sub
  have hint_le : ∫ y in a..x, f' y ^ 2 ≤ ∫ y in a..b, f' y ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hf'_sub.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.1)
      (((hf'.pow 2).mono (Set.Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc
        (μ := volume) hx.2)
    simp only [Pi.pow_apply] at hsplit
    have hnonneg : 0 ≤ ∫ y in x..b, f' y ^ 2 :=
      intervalIntegral.integral_nonneg hx.2 (fun y _ ↦ sq_nonneg _)
    linarith
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  calc
    f x ^ 2 = (∫ y in a..x, f' y) ^ 2 := hfx_sq
    _ ≤ (x - a) * ∫ y in a..x, f' y ^ 2 := hcs
    _ ≤ (x - a) * ∫ y in a..b, f' y ^ 2 := mul_le_mul_of_nonneg_left hint_le hxa

/-- One-dimensional Poincare inequality on `[a, b]` with sharp Agmon-derived constant
`(b - a)^2 / 2` when `f b = 0`. -/
theorem poincare_of_right_zero {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hb : f b = 0) :
    ∫ x in a..b, f x ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ x in a..b, f' x ^ 2 := by
  have hle := intervalIntegral.integral_mono_on hab
    ((hf.pow 2).intervalIntegrable_of_Icc (μ := volume) hab)
    (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc
      (μ := volume) hab)
    (fun x hx ↦ agmon_of_right_zero hf hf' hderiv hb hx)
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, id_eq] at hle
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume a b := continuous_id.intervalIntegrable a b
  have hlin : ∫ x in a..b, (b - x) = (b - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id_eq, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_mul_const, hlin] at hle
  exact hle

/-- One-dimensional Poincare inequality on `[a, b]` with sharp Agmon-derived constant
`(b - a)^2 / 2` when `f a = 0`. -/
theorem poincare_of_left_zero {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (ha : f a = 0) :
    ∫ x in a..b, f x ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ x in a..b, f' x ^ 2 := by
  have hle := intervalIntegral.integral_mono_on hab
    ((hf.pow 2).intervalIntegrable_of_Icc (μ := volume) hab)
    (((continuousOn_id.sub continuousOn_const).mul continuousOn_const).intervalIntegrable_of_Icc
      (μ := volume) hab)
    (fun x hx ↦ agmon_of_left_zero hf hf' hderiv ha hx)
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, id_eq] at hle
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume a b := continuous_id.intervalIntegrable a b
  have hlin : ∫ x in a..b, (x - a) = (b - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub hid intervalIntegrable_const,
      integral_id_eq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_mul_const, hlin] at hle
  exact hle

/-! ### 3. Leibniz Rules for Parametric and Moving-Boundary Integrals -/

private lemma isCompact_movingRegion {a t₀ δ : ℝ} (hδ : 0 < δ) {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc (t₀ - δ) (t₀ + δ))) :
    IsCompact {p : ℝ × ℝ | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ a ≤ p.1 ∧ p.1 ≤ s p.2} := by
  set Iδ := Set.Icc (t₀ - δ) (t₀ + δ)
  have hIδ_ne : Iδ.Nonempty := ⟨t₀, by linarith, by linarith⟩
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn hIδ_ne hs_cont
  set B := Set.Icc a (s t_max) ×ˢ Iδ
  have hB_compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_closed : IsClosed B := isClosed_Icc.prod isClosed_Icc
  have hK_eq :
      {p : ℝ × ℝ | p.2 ∈ Iδ ∧ a ≤ p.1 ∧ p.1 ≤ s p.2} =
        B ∩ (fun p : ℝ × ℝ ↦ s p.2 - p.1) ⁻¹' Set.Ici 0 := by
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_preimage, Set.mem_Ici, sub_nonneg, B]
    constructor
    · rintro ⟨ht, hax, hxs⟩
      exact ⟨⟨⟨hax, hxs.trans (ht_max ht)⟩, ht⟩, hxs⟩
    · rintro ⟨⟨⟨hax, _⟩, ht⟩, hxs⟩
      exact ⟨ht, hax, hxs⟩
  rw [hK_eq]
  have hsub_cont : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2 - p.1) B :=
    (hs_cont.comp continuous_snd.continuousOn (fun p (hp : p ∈ B) ↦ hp.2)).sub continuousOn_fst
  have hK_closed : IsClosed (B ∩ (fun p : ℝ × ℝ ↦ s p.2 - p.1) ⁻¹' Set.Ici 0) :=
    hsub_cont.preimage_isClosed_of_isClosed hB_closed isClosed_Ici
  exact hB_compact.of_isClosed_subset hK_closed Set.inter_subset_left

private lemma abs_le_of_continuousOn_Icc_of_Ico {a b C : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc a b)) (hbdd : ∀ x ∈ Set.Ico a b, |h x| ≤ C) :
    ∀ x ∈ Set.Icc a b, |h x| ≤ C := by
  intro x hx
  rcases hx.2.eq_or_lt with hxb_eq | hxb
  · rw [hxb_eq]
    have hmem_cl : b ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact ⟨hab.le, le_rfl⟩
    have hne : (𝓝[Set.Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    have htend : Tendsto (fun y ↦ |h y|) (𝓝[Set.Ioo a b] b) (𝓝 |h b|) :=
      (hcont.abs b ⟨hab.le, le_rfl⟩).mono_left (nhdsWithin_mono b Set.Ioo_subset_Icc_self)
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hy ↦ hbdd y ⟨hy.1.le, hy.2⟩)
  · exact hbdd x ⟨hx.1, hxb⟩

/-- Leibniz differentiation rule for a moving upper-limit integral `t ↦ ∫ x in a..s t, F x t`.
Proved directly from compactness, uniform continuity, and the mean value theorem without
evaluating `F` outside the closed moving region `{(x, t) | t ∈ [t₀ - δ, t₀ + δ], a ≤ x ≤ s t}`. -/
theorem hasDerivAt_integral_moving_upper {a t₀ δ s' : ℝ} (hδ : 0 < δ) {s : ℝ → ℝ}
    {F Ft : ℝ → ℝ → ℝ}
    (hs_pos : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), a ≤ s t)
    (hs_cont : ContinuousOn s (Set.Icc (t₀ - δ) (t₀ + δ)))
    (hs_deriv : HasDerivAt s s' t₀)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ a ≤ p.1 ∧ p.1 ≤ s p.2})
    (hFt : ContinuousOn (fun p : ℝ × ℝ ↦ Ft p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ a ≤ p.1 ∧ p.1 ≤ s p.2})
    (hderiv : ∀ x t, t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) → a ≤ x → x < s t →
      HasDerivAt (fun τ ↦ F x τ) (Ft x t) t) :
    HasDerivAt (fun t ↦ ∫ x in a..s t, F x t) (s' * F (s t₀) t₀ + ∫ x in a..s t₀, Ft x t₀) t₀ := by
  set Iδ : Set ℝ := Set.Icc (t₀ - δ) (t₀ + δ)
  set K : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Iδ ∧ a ≤ p.1 ∧ p.1 ≤ s p.2}
  have ht₀_Iδ : t₀ ∈ Iδ := ⟨by linarith, by linarith⟩
  have hK_compact : IsCompact K := isCompact_movingRegion hδ hs_cont
  have hK_p0 : (s t₀, t₀) ∈ K := ⟨ht₀_Iδ, hs_pos t₀ ht₀_Iδ, le_rfl⟩
  have hF_slice : ∀ t ∈ Iδ, ContinuousOn (fun x ↦ F x t) (Set.Icc a (s t)) := by
    intro t ht
    exact hF.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx ↦ ⟨ht, hx.1, hx.2⟩)
  have hFt_slice : ∀ t ∈ Iδ, ContinuousOn (fun x ↦ Ft x t) (Set.Icc a (s t)) := by
    intro t ht
    exact hFt.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx ↦ ⟨ht, hx.1, hx.2⟩)
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set Cs : ℝ := |s'| + 1
  have hCs_pos : 0 < Cs := by positivity
  -- Step 1: control `(s t - s t₀) / (t - t₀) - s'` and get local Lipschitz bound for `s`
  have hs_slope : Tendsto (slope s t₀) (𝓝[≠] t₀) (𝓝 s') :=
    hasDerivAt_iff_tendsto_slope.mp hs_deriv
  obtain ⟨r₁, hr₁_pos, hr₁_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hs_slope (min 1 (ε / (5 * (|F (s t₀) t₀| + 1))))
      (lt_min one_pos (by positivity))
  set r₁' : ℝ := min r₁ (δ / 2)
  have hr₁'_pos : 0 < r₁' := lt_min hr₁_pos (by linarith)
  have hs_lip : ∀ τ : ℝ, |τ - t₀| < r₁' → |s τ - s t₀| ≤ Cs * |τ - t₀| := by
    intro τ hτ
    by_cases hτeq : τ = t₀
    · simp [hτeq]
    · have hτdist : dist τ t₀ < r₁ := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hτ (min_le_left _ _)
      have hdist := hr₁_bound hτeq hτdist
      rw [Real.dist_eq, slope_def_field] at hdist
      have hlt1 : |(s τ - s t₀) / (τ - t₀) - s'| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
      have hdiv_le : |(s τ - s t₀) / (τ - t₀)| ≤ Cs := by
        have htri := abs_sub_abs_le_abs_sub ((s τ - s t₀) / (τ - t₀)) s'
        linarith
      rw [abs_div] at hdiv_le
      have hpos : 0 < |τ - t₀| := abs_pos.mpr (sub_ne_zero.mpr hτeq)
      exact (div_le_iff₀ hpos).mp hdiv_le
  -- Step 2: continuity of `F` on `K` at `(s t₀, t₀)`
  set εF : ℝ := ε / (15 * Cs)
  have hεF_pos : 0 < εF := by positivity
  obtain ⟨ηF, hηF_pos, hηF⟩ := Metric.continuousOn_iff.mp hF (s t₀, t₀) hK_p0 εF hεF_pos
  -- Step 3: boundedness and uniform continuity of `Ft` on compact `K`
  obtain ⟨MFt, hMFt⟩ := hK_compact.exists_bound_of_continuousOn hFt
  set MFt' : ℝ := max MFt 0
  have hMFt'_nonneg : 0 ≤ MFt' := le_max_right _ _
  have hMFt_le : ∀ p ∈ K, |Ft p.1 p.2| ≤ MFt' := fun p hp ↦
    (Real.norm_eq_abs _ ▸ hMFt p hp).trans (le_max_left _ _)
  set εFt : ℝ := ε / (5 * (s t₀ - a + 1))
  have hs0_ge : 0 ≤ s t₀ - a := sub_nonneg.mpr (hs_pos t₀ ht₀_Iδ)
  have hεFt_pos : 0 < εFt := by positivity
  obtain ⟨ηFt, hηFt_pos, hηFt⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK_compact.uniformContinuousOn_of_continuous hFt)
      εFt hεFt_pos
  -- Step 4: combine all radius constraints
  set r₂ : ℝ := min r₁' (min ηF (ηF / Cs))
  set r₃ : ℝ := min r₂ (ε / (5 * (MFt' + 1) * Cs))
  set r : ℝ := min r₃ ηFt
  have hr_pos : 0 < r := by
    have hr₂_pos : 0 < r₂ := lt_min hr₁'_pos (lt_min hηF_pos (div_pos hηF_pos hCs_pos))
    have hr₃_pos : 0 < r₃ := lt_min hr₂_pos (by positivity)
    exact lt_min hr₃_pos hηFt_pos
  refine ⟨r, hr_pos, ?_⟩
  intro t ht_ne ht_dist
  rw [Real.dist_eq] at ht_dist ⊢
  have htr : |t - t₀| < r := ht_dist
  have ht_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht_ne)
  have htr₃ : |t - t₀| < r₃ := lt_of_lt_of_le htr (min_le_left _ _)
  have htr₂ : |t - t₀| < r₂ := lt_of_lt_of_le htr₃ (min_le_left _ _)
  have htr₁' : |t - t₀| < r₁' := lt_of_lt_of_le htr₂ (min_le_left _ _)
  have ht_half : |t - t₀| < δ / 2 := lt_of_lt_of_le htr₁' (min_le_right _ _)
  have ht_Iδ : t ∈ Iδ := by
    have habs := abs_lt.mp ht_half
    exact ⟨by linarith, by linarith⟩
  -- Minimize `s` on the closed segment `[min t₀ t, max t₀ t]`
  set It : Set ℝ := Set.Icc (min t₀ t) (max t₀ t)
  have hIt_sub_Ioo : It ⊆ Set.Ioo (t₀ - δ) (t₀ + δ) := by
    intro τ hτ
    have habs := abs_lt.mp ht_half
    have hlo : t₀ - δ / 2 ≤ min t₀ t := le_min (by linarith) (by linarith)
    have hhi : max t₀ t ≤ t₀ + δ / 2 := max_le (by linarith) (by linarith)
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hIt_sub_Iδ : It ⊆ Iδ := hIt_sub_Ioo.trans Set.Ioo_subset_Icc_self
  have hIt_ne : It.Nonempty := ⟨t₀, min_le_left _ _, le_max_left _ _⟩
  obtain ⟨τm, hτm_mem, hτm_min⟩ :=
    isCompact_Icc.exists_isMinOn hIt_ne (hs_cont.mono hIt_sub_Iδ)
  set mt : ℝ := s τm
  have ha_mt : a ≤ mt := hs_pos τm (hIt_sub_Iδ hτm_mem)
  have hmt_st : mt ≤ s t := hτm_min ⟨min_le_right _ _, le_max_right _ _⟩
  have hmt_st₀ : mt ≤ s t₀ := hτm_min ⟨min_le_left _ _, le_max_left _ _⟩
  have hτm_dist : |τm - t₀| ≤ |t - t₀| := by
    rw [abs_le]
    rcases le_total t₀ t with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hτm_mem
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ⟨by linarith [hτm_mem.1], by linarith [hτm_mem.2]⟩
    · rw [min_eq_right hle, max_eq_left hle] at hτm_mem
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      exact ⟨by linarith [hτm_mem.1], by linarith [hτm_mem.2]⟩
  have hst_lip : |s t - s t₀| ≤ Cs * |t - t₀| := hs_lip t htr₁'
  have hmt_lip : s t₀ - mt ≤ Cs * |t - t₀| := by
    have h := hs_lip τm (lt_of_le_of_lt hτm_dist htr₁')
    have h1 : |mt - s t₀| = s t₀ - mt := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmt_st₀)]
    calc
      s t₀ - mt = |mt - s t₀| := h1.symm
      _ ≤ Cs * |τm - t₀| := h
      _ ≤ Cs * |t - t₀| := mul_le_mul_of_nonneg_left hτm_dist hCs_pos.le
  have hst_mt_lip : s t - mt ≤ 2 * Cs * |t - t₀| := by
    have h1 : s t - s t₀ ≤ Cs * |t - t₀| := (le_abs_self _).trans hst_lip
    linarith
  -- Integrability on subintervals `[a, mt]`, `[mt, s t]`, `[mt, s t₀]`
  have hFt_int_am : IntervalIntegrable (fun x ↦ F x t) volume a mt :=
    ((hF_slice t ht_Iδ).mono (Set.Icc_subset_Icc_right hmt_st)).intervalIntegrable_of_Icc ha_mt
  have hFt_int_ms : IntervalIntegrable (fun x ↦ F x t) volume mt (s t) :=
    ((hF_slice t ht_Iδ).mono (Set.Icc_subset_Icc_left ha_mt)).intervalIntegrable_of_Icc hmt_st
  have hFt₀_int_am : IntervalIntegrable (fun x ↦ F x t₀) volume a mt :=
    ((hF_slice t₀ ht₀_Iδ).mono (Set.Icc_subset_Icc_right hmt_st₀)).intervalIntegrable_of_Icc ha_mt
  have hFt₀_int_ms : IntervalIntegrable (fun x ↦ F x t₀) volume mt (s t₀) :=
    ((hF_slice t₀ ht₀_Iδ).mono (Set.Icc_subset_Icc_left ha_mt)).intervalIntegrable_of_Icc hmt_st₀
  have hFtt₀_int_am : IntervalIntegrable (fun x ↦ Ft x t₀) volume a mt :=
    ((hFt_slice t₀ ht₀_Iδ).mono (Set.Icc_subset_Icc_right hmt_st₀)).intervalIntegrable_of_Icc ha_mt
  have hFtt₀_int_ms : IntervalIntegrable (fun x ↦ Ft x t₀) volume mt (s t₀) :=
    ((hFt_slice t₀ ht₀_Iδ).mono (Set.Icc_subset_Icc_left ha_mt)).intervalIntegrable_of_Icc hmt_st₀
  -- Exact five-term decomposition of the slope error
  set T1 : ℝ := ∫ x in a..mt, ((F x t - F x t₀) / (t - t₀) - Ft x t₀)
  set T2 : ℝ := ∫ x in mt..s t₀, Ft x t₀
  set T3 : ℝ := (∫ x in mt..s t, (F x t - F (s t₀) t₀)) / (t - t₀)
  set T4 : ℝ := (∫ x in mt..s t₀, (F x t₀ - F (s t₀) t₀)) / (t - t₀)
  set T5 : ℝ := ((s t - s t₀) / (t - t₀) - s') * F (s t₀) t₀
  have hdecomp :
      slope (fun τ ↦ ∫ x in a..s τ, F x τ) t₀ t -
          (s' * F (s t₀) t₀ + ∫ x in a..s t₀, Ft x t₀) =
        T1 - T2 + T3 - T4 + T5 := by
    rw [slope_def_field]
    have hs1 : ∫ x in a..s t, F x t = (∫ x in a..mt, F x t) + ∫ x in mt..s t, F x t :=
      (intervalIntegral.integral_add_adjacent_intervals hFt_int_am hFt_int_ms).symm
    have hs2 : ∫ x in a..s t₀, F x t₀ = (∫ x in a..mt, F x t₀) + ∫ x in mt..s t₀, F x t₀ :=
      (intervalIntegral.integral_add_adjacent_intervals hFt₀_int_am hFt₀_int_ms).symm
    have hs3 : ∫ x in a..s t₀, Ft x t₀ = (∫ x in a..mt, Ft x t₀) + ∫ x in mt..s t₀, Ft x t₀ :=
      (intervalIntegral.integral_add_adjacent_intervals hFtt₀_int_am hFtt₀_int_ms).symm
    have hT1 : T1 = ((∫ x in a..mt, F x t) - ∫ x in a..mt, F x t₀) / (t - t₀) -
        ∫ x in a..mt, Ft x t₀ := by
      simp only [T1, div_eq_inv_mul]
      rw [intervalIntegral.integral_sub ((hFt_int_am.sub hFt₀_int_am).const_mul (t - t₀)⁻¹)
          hFtt₀_int_am,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hFt_int_am hFt₀_int_am]
    have hT3 : T3 = ((∫ x in mt..s t, F x t) - (s t - mt) * F (s t₀) t₀) / (t - t₀) := by
      simp only [T3]
      rw [intervalIntegral.integral_sub hFt_int_ms intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    have hT4 : T4 = ((∫ x in mt..s t₀, F x t₀) - (s t₀ - mt) * F (s t₀) t₀) / (t - t₀) := by
      simp only [T4]
      rw [intervalIntegral.integral_sub hFt₀_int_ms intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hs1, hs2, hs3, hT1, hT3, hT4]
    have ht_sub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
    simp only [T2, T5]
    field_simp [ht_sub_ne]
    ring
  -- Bound Term 1 (`|T1| < ε / 5`)
  have hT1_lt : |T1| < ε / 5 := by
    rcases ha_mt.eq_or_lt with ha_eq | ha_lt
    · simp only [T1, ha_eq, intervalIntegral.integral_same, abs_zero]
      linarith
    · have hpt_Ico : ∀ x ∈ Set.Ico a mt, |(F x t - F x t₀) / (t - t₀) - Ft x t₀| ≤ εFt := by
        intro x hx
        have hmvt_lt : min t₀ t < max t₀ t := by
          rcases lt_or_gt_of_ne ht_ne with hlt | hgt
          · rw [min_eq_right hlt.le, max_eq_left hlt.le]
            exact hlt
          · rw [min_eq_left hgt.le, max_eq_right hgt.le]
            exact hgt
        have hF_tau_cont : ContinuousOn (fun τ ↦ F x τ) It :=
          hF.comp (continuousOn_const.prodMk continuousOn_id)
            (fun τ hτ ↦ ⟨hIt_sub_Iδ hτ, hx.1, hx.2.le.trans (hτm_min hτ)⟩)
        have hF_tau_deriv :
            ∀ τ ∈ Set.Ioo (min t₀ t) (max t₀ t), HasDerivAt (fun u ↦ F x u) (Ft x τ) τ := by
          intro τ hτ
          have hτ_It : τ ∈ It := Set.Ioo_subset_Icc_self hτ
          exact hderiv x τ (hIt_sub_Ioo hτ_It) hx.1 (lt_of_lt_of_le hx.2 (hτm_min hτ_It))
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
          exists_hasDerivAt_eq_slope (fun τ ↦ F x τ) (fun τ ↦ Ft x τ)
            hmvt_lt hF_tau_cont hF_tau_deriv
        have hslope_eq : (F x t - F x t₀) / (t - t₀) = Ft x ξ := by
          rw [hξ_eq]
          rcases lt_or_gt_of_ne ht_ne with hlt | hgt
          · rw [min_eq_right hlt.le, max_eq_left hlt.le]
            have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
            have hne' : t₀ - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht_ne)
            field_simp [hne, hne']
            ring
          · rw [min_eq_left hgt.le, max_eq_right hgt.le]
        have hξ_It : ξ ∈ It := Set.Ioo_subset_Icc_self hξ_mem
        have hξ_K : (x, ξ) ∈ K := ⟨hIt_sub_Iδ hξ_It, hx.1, hx.2.le.trans (hτm_min hξ_It)⟩
        have ht₀_K : (x, t₀) ∈ K := ⟨ht₀_Iδ, hx.1, hx.2.le.trans hmt_st₀⟩
        have hdist_ξ : dist (x, ξ) (x, t₀) < ηFt := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          have hξ_abs : |ξ - t₀| < |t - t₀| := by
            rcases lt_or_gt_of_ne ht_ne with hlt | hgt
            · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hξ_mem
              rw [abs_of_neg (sub_neg.mpr hξ_mem.2), abs_of_neg (sub_neg.mpr hlt)]
              linarith [hξ_mem.1]
            · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hξ_mem
              rw [abs_of_pos (sub_pos.mpr hξ_mem.1), abs_of_pos (sub_pos.mpr hgt)]
              linarith [hξ_mem.2]
          exact lt_trans hξ_abs (lt_of_lt_of_le htr (min_le_right _ _))
        rw [hslope_eq, ← Real.dist_eq]
        exact (hηFt (x, ξ) hξ_K (x, t₀) ht₀_K hdist_ξ).le
      have hcont_am :
          ContinuousOn (fun x ↦ (F x t - F x t₀) / (t - t₀) - Ft x t₀) (Set.Icc a mt) :=
        ((((hF_slice t ht_Iδ).mono (Set.Icc_subset_Icc_right hmt_st)).sub
          ((hF_slice t₀ ht₀_Iδ).mono (Set.Icc_subset_Icc_right hmt_st₀))).div_const (t - t₀)).sub
          ((hFt_slice t₀ ht₀_Iδ).mono (Set.Icc_subset_Icc_right hmt_st₀))
      have hpt_Icc := abs_le_of_continuousOn_Icc_of_Ico ha_lt hcont_am hpt_Ico
      have hnorm : |T1| ≤ εFt * |mt - a| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := mt) (C := εFt)
            (f := fun x ↦ (F x t - F x t₀) / (t - t₀) - Ft x t₀)
            (fun x hx ↦ by
              rw [Set.uIoc_of_le ha_mt] at hx
              simpa only [Real.norm_eq_abs] using hpt_Icc x ⟨hx.1.le, hx.2⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr ha_mt)] at hnorm
      have hmul_lt : εFt * (mt - a) < ε / 5 := by
        calc
          εFt * (mt - a) ≤ εFt * (s t₀ - a) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hεFt_pos.le
          _ < εFt * (s t₀ - a + 1) := by
            exact mul_lt_mul_of_pos_left (by linarith) hεFt_pos
          _ = ε / 5 := by
            simp only [εFt]
            have hden : s t₀ - a + 1 ≠ 0 := by linarith
            field_simp [hden]
      exact lt_of_le_of_lt hnorm hmul_lt
  -- Bound Term 2 (`|T2| < ε / 5`)
  have hT2_lt : |T2| < ε / 5 := by
    have hnorm : |T2| ≤ MFt' * |s t₀ - mt| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := mt) (b := s t₀) (C := MFt')
          (f := fun x ↦ Ft x t₀)
          (fun x hx ↦ by
            rw [Set.uIoc_of_le hmt_st₀] at hx
            simpa only [Real.norm_eq_abs] using
              hMFt_le (x, t₀) ⟨ht₀_Iδ, ha_mt.trans hx.1.le, hx.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hmt_st₀)] at hnorm
    have ht_lt : |t - t₀| < ε / (5 * (MFt' + 1) * Cs) :=
      lt_of_lt_of_le htr₃ (min_le_right _ _)
    calc
      |T2| ≤ MFt' * (s t₀ - mt) := hnorm
      _ ≤ MFt' * (Cs * |t - t₀|) := mul_le_mul_of_nonneg_left hmt_lip hMFt'_nonneg
      _ < (MFt' + 1) * (Cs * |t - t₀|) := by
        have hpos : 0 < Cs * |t - t₀| := mul_pos hCs_pos ht_pos
        nlinarith
      _ < (MFt' + 1) * (Cs * (ε / (5 * (MFt' + 1) * Cs))) := by
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ht_lt hCs_pos) (by linarith)
      _ = ε / 5 := by
        have h1 : MFt' + 1 ≠ 0 := by linarith
        have h2 : Cs ≠ 0 := hCs_pos.ne'
        field_simp [h1, h2]
  -- Helper distance bounds for Terms 3 and 4
  have hηF_t : |t - t₀| < ηF :=
    lt_of_lt_of_le (lt_of_lt_of_le htr₂ (min_le_right _ _)) (min_le_left _ _)
  have hηF_Cs : Cs * |t - t₀| < ηF := by
    have hlt : |t - t₀| < ηF / Cs :=
      lt_of_lt_of_le (lt_of_lt_of_le htr₂ (min_le_right _ _)) (min_le_right _ _)
    exact (lt_div_iff₀' hCs_pos).mp hlt
  -- Bound Term 3 (`|T3| < ε / 5`)
  have hT3_lt : |T3| < ε / 5 := by
    have hnorm : |∫ x in mt..s t, (F x t - F (s t₀) t₀)| ≤ εF * |s t - mt| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := mt) (b := s t) (C := εF)
          (f := fun x ↦ F x t - F (s t₀) t₀)
          (fun x hx ↦ by
            rw [Set.uIoc_of_le hmt_st] at hx
            have hx_K : (x, t) ∈ K := ⟨ht_Iδ, ha_mt.trans hx.1.le, hx.2⟩
            have hx_dist : |x - s t₀| < ηF := by
              rw [abs_lt]
              have hst_upper : s t - s t₀ ≤ Cs * |t - t₀| := (le_abs_self _).trans hst_lip
              exact ⟨by linarith [hx.1, hmt_lip, hηF_Cs], by linarith [hx.2, hst_upper, hηF_Cs]⟩
            have hdist_p : dist (x, t) (s t₀, t₀) < ηF := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
              exact max_lt hx_dist hηF_t
            have hlt := hηF (x, t) hx_K hdist_p
            rw [Real.dist_eq] at hlt
            simpa only [Real.norm_eq_abs] using hlt.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hmt_st)] at hnorm
    have hdiv : |T3| ≤ εF * (s t - mt) / |t - t₀| := by
      simp only [T3, abs_div]
      exact div_le_div_of_nonneg_right hnorm ht_pos.le
    calc
      |T3| ≤ εF * (s t - mt) / |t - t₀| := hdiv
      _ ≤ εF * (2 * Cs * |t - t₀|) / |t - t₀| := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hst_mt_lip hεF_pos.le) ht_pos.le
      _ = 2 * ε / 15 := by
        simp only [εF]
        have h1 : Cs ≠ 0 := hCs_pos.ne'
        have h2 : |t - t₀| ≠ 0 := ht_pos.ne'
        field_simp [h1, h2]
      _ < ε / 5 := by linarith
  -- Bound Term 4 (`|T4| < ε / 5`)
  have hT4_lt : |T4| < ε / 5 := by
    have hnorm : |∫ x in mt..s t₀, (F x t₀ - F (s t₀) t₀)| ≤ εF * |s t₀ - mt| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := mt) (b := s t₀) (C := εF)
          (f := fun x ↦ F x t₀ - F (s t₀) t₀)
          (fun x hx ↦ by
            rw [Set.uIoc_of_le hmt_st₀] at hx
            have hx_K : (x, t₀) ∈ K := ⟨ht₀_Iδ, ha_mt.trans hx.1.le, hx.2⟩
            have hx_dist : |x - s t₀| < ηF := by
              rw [abs_lt]
              exact ⟨by linarith [hx.1, hmt_lip, hηF_Cs], by linarith [hx.2, hηF_pos]⟩
            have hdist_p : dist (x, t₀) (s t₀, t₀) < ηF := by
              rw [Prod.dist_eq, Real.dist_eq, dist_self]
              exact max_lt hx_dist hηF_pos
            have hlt := hηF (x, t₀) hx_K hdist_p
            rw [Real.dist_eq] at hlt
            simpa only [Real.norm_eq_abs] using hlt.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hmt_st₀)] at hnorm
    have hdiv : |T4| ≤ εF * (s t₀ - mt) / |t - t₀| := by
      simp only [T4, abs_div]
      exact div_le_div_of_nonneg_right hnorm ht_pos.le
    calc
      |T4| ≤ εF * (s t₀ - mt) / |t - t₀| := hdiv
      _ ≤ εF * (Cs * |t - t₀|) / |t - t₀| := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmt_lip hεF_pos.le) ht_pos.le
      _ = ε / 15 := by
        simp only [εF]
        have h1 : Cs ≠ 0 := hCs_pos.ne'
        have h2 : |t - t₀| ≠ 0 := ht_pos.ne'
        field_simp [h1, h2]
      _ < ε / 5 := by linarith
  -- Bound Term 5 (`|T5| < ε / 5`)
  have hT5_lt : |T5| < ε / 5 := by
    have ht_r₁ : dist t t₀ < r₁ := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le htr₁' (min_le_left _ _)
    have hdist := hr₁_bound ht_ne ht_r₁
    rw [Real.dist_eq, slope_def_field] at hdist
    have hlt := lt_of_lt_of_le hdist (min_le_right _ _)
    simp only [T5, abs_mul]
    calc
      |(s t - s t₀) / (t - t₀) - s'| * |F (s t₀) t₀|
          ≤ |(s t - s t₀) / (t - t₀) - s'| * (|F (s t₀) t₀| + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (5 * (|F (s t₀) t₀| + 1))) * (|F (s t₀) t₀| + 1) := by
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ε / 5 := by
        have hden : |F (s t₀) t₀| + 1 ≠ 0 := by positivity
        field_simp [hden]
  -- Combine all five bounds
  rw [hdecomp]
  have htri : |T1 - T2 + T3 - T4 + T5| ≤ |T1| + |T2| + |T3| + |T4| + |T5| := by
    calc
      |T1 - T2 + T3 - T4 + T5| ≤ |T1 - T2 + T3 - T4| + |T5| := abs_add_le _ _
      _ ≤ |T1 - T2 + T3| + |T4| + |T5| := by linarith [abs_sub (T1 - T2 + T3) T4]
      _ ≤ |T1 - T2| + |T3| + |T4| + |T5| := by linarith [abs_add_le (T1 - T2) T3]
      _ ≤ |T1| + |T2| + |T3| + |T4| + |T5| := by linarith [abs_sub T1 T2]
  linarith

/-- Leibniz rule for differentiation under the integral sign with constant endpoints `[a, b]`. -/
theorem hasDerivAt_integral_param_const {a b t₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {F Ft : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (fun p : ℝ × ℝ ↦ Ft p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ F x τ) (Ft x t) t) :
    HasDerivAt (fun t ↦ ∫ x in a..b, F x t) (∫ x in a..b, Ft x t₀) t₀ := by
  have hdom :
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ a ≤ p.1 ∧ p.1 ≤ b} =
        Set.Icc a b ×ˢ Set.Icc (t₀ - δ) (t₀ + δ) := by
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
    tauto
  have h := hasDerivAt_integral_moving_upper (a := a) (t₀ := t₀) (δ := δ) (s' := 0)
    (s := fun _ ↦ b) (F := F) (Ft := Ft) hδ (fun _ _ ↦ hab) continuousOn_const
    (hasDerivAt_const t₀ b) (hdom.symm ▸ hF) (hdom.symm ▸ hFt)
    (fun x t ht hax hxb ↦ hderiv x ⟨hax, hxb.le⟩ t ht)
  simpa only [zero_mul, zero_add] using h

/-- Leibniz differentiation rule for a moving lower-limit integral `t ↦ ∫ x in r t..b, F x t`. -/
theorem hasDerivAt_integral_moving_lower {b t₀ δ r' : ℝ} (hδ : 0 < δ) {r : ℝ → ℝ}
    {F Ft : ℝ → ℝ → ℝ}
    (hr_le : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), r t ≤ b)
    (hr_cont : ContinuousOn r (Set.Icc (t₀ - δ) (t₀ + δ)))
    (hr_deriv : HasDerivAt r r' t₀)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ r p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hFt : ContinuousOn (fun p : ℝ × ℝ ↦ Ft p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ r p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hderiv : ∀ x t, t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) → r t < x → x ≤ b →
      HasDerivAt (fun τ ↦ F x τ) (Ft x t) t) :
    HasDerivAt (fun t ↦ ∫ x in r t..b, F x t) (-r' * F (r t₀) t₀ + ∫ x in r t₀..b, Ft x t₀) t₀ := by
  let G : ℝ → ℝ → ℝ := fun y t ↦ F (-y) t
  let Gt : ℝ → ℝ → ℝ := fun y t ↦ Ft (-y) t
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (-p.1, p.2))
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ -b ≤ p.1 ∧ p.1 ≤ -r p.2}
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ r p.2 ≤ p.1 ∧ p.1 ≤ b} := by
    rintro ⟨y, t⟩ ⟨ht, hby, hyr⟩
    exact ⟨ht, by linarith, by linarith⟩
  have hneg_cont : Continuous (fun p : ℝ × ℝ ↦ (-p.1, p.2)) :=
    continuous_fst.neg.prodMk continuous_snd
  have h := hasDerivAt_integral_moving_upper (a := -b) (t₀ := t₀) (δ := δ) (s' := -r')
    (s := fun t ↦ -r t) (F := G) (Ft := Gt) hδ
    (fun t ht ↦ neg_le_neg (hr_le t ht))
    hr_cont.neg hr_deriv.neg
    (hF.comp hneg_cont.continuousOn hmap)
    (hFt.comp hneg_cont.continuousOn hmap)
    (fun y t ht hby hyr ↦ hderiv (-y) t ht (by linarith) (by linarith))
  have hfun : (fun t ↦ ∫ y in (-b)..(-r t), G y t) = (fun t ↦ ∫ x in r t..b, F x t) := by
    ext t
    simpa only [G, neg_neg] using
      (intervalIntegral.integral_comp_neg (a := -b) (b := -r t) (f := fun x ↦ F x t))
  have hval :
      -r' * G (-r t₀) t₀ + ∫ y in (-b)..(-r t₀), Gt y t₀ =
        -r' * F (r t₀) t₀ + ∫ x in r t₀..b, Ft x t₀ := by
    simp only [G, Gt, neg_neg]
    congr 1
    simpa only [neg_neg] using
      (intervalIntegral.integral_comp_neg (a := -b) (b := -r t₀) (f := fun x ↦ Ft x t₀))
  rw [hfun, hval] at h
  exact h

/-- Leibniz differentiation rule for a spatial Volterra-type integral with upper limit `x`:
`x ↦ ∫ y in a..x, G x y`. -/
theorem hasDerivAt_integral_upper_self {a x₀ δ : ℝ} (hδ : 0 < δ) (hx₀ : a < x₀)
    {G Gx : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x₀ - δ) (x₀ + δ) ∧ a ≤ p.2 ∧ p.2 ≤ p.1})
    (hGx : ContinuousOn (fun p : ℝ × ℝ ↦ Gx p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x₀ - δ) (x₀ + δ) ∧ a ≤ p.2 ∧ p.2 ≤ p.1})
    (hderiv : ∀ x y, x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) → a ≤ y → y < x →
      HasDerivAt (fun ξ ↦ G ξ y) (Gx x y) x) :
    HasDerivAt (fun x ↦ ∫ y in a..x, G x y) (G x₀ x₀ + ∫ y in a..x₀, Gx x₀ y) x₀ := by
  set δ' : ℝ := min δ ((x₀ - a) / 2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_xa : δ' ≤ (x₀ - a) / 2 := min_le_right _ _
  have hmap : MapsTo Prod.swap
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (x₀ - δ') (x₀ + δ') ∧ a ≤ p.1 ∧ p.1 ≤ p.2}
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x₀ - δ) (x₀ + δ) ∧ a ≤ p.2 ∧ p.2 ≤ p.1} := by
    rintro ⟨y, x⟩ ⟨⟨hx1, hx2⟩, hay, hyx⟩
    simp only [Set.mem_ofPred_eq, Prod.swap_prod_mk, Set.mem_Icc] at hx1 hx2 hay hyx ⊢
    exact ⟨⟨by linarith, by linarith⟩, hay, hyx⟩
  have h := hasDerivAt_integral_moving_upper (a := a) (t₀ := x₀) (δ := δ') (s' := 1)
    (s := id) (F := fun y x ↦ G x y) (Ft := fun y x ↦ Gx x y) hδ'
    (fun x hx ↦ by simp only [id_eq]; linarith [hx.1, hδ'_xa])
    continuousOn_id (hasDerivAt_id x₀)
    (hG.comp continuous_swap.continuousOn hmap)
    (hGx.comp continuous_swap.continuousOn hmap)
    (fun y x hx hay hyx ↦ hderiv x y ⟨by linarith [hx.1], by linarith [hx.2]⟩ hay hyx)
  simpa only [id_eq, one_mul] using h

/-- Leibniz differentiation rule for a spatial Volterra-type integral with lower limit `x`:
`x ↦ ∫ y in x..b, G x y`. -/
theorem hasDerivAt_integral_lower_self {b x₀ δ : ℝ} (hδ : 0 < δ) (hx₀ : x₀ < b)
    {G Gx : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x₀ - δ) (x₀ + δ) ∧ p.1 ≤ p.2 ∧ p.2 ≤ b})
    (hGx : ContinuousOn (fun p : ℝ × ℝ ↦ Gx p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x₀ - δ) (x₀ + δ) ∧ p.1 ≤ p.2 ∧ p.2 ≤ b})
    (hderiv : ∀ x y, x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) → x < y → y ≤ b →
      HasDerivAt (fun ξ ↦ G ξ y) (Gx x y) x) :
    HasDerivAt (fun x ↦ ∫ y in x..b, G x y) (-G x₀ x₀ + ∫ y in x₀..b, Gx x₀ y) x₀ := by
  set δ' : ℝ := min δ ((b - x₀) / 2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_bx : δ' ≤ (b - x₀) / 2 := min_le_right _ _
  have hmap : MapsTo Prod.swap
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (x₀ - δ') (x₀ + δ') ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x₀ - δ) (x₀ + δ) ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} := by
    rintro ⟨y, x⟩ ⟨⟨hx1, hx2⟩, hxy, hyb⟩
    simp only [Set.mem_ofPred_eq, Prod.swap_prod_mk, Set.mem_Icc] at hx1 hx2 hxy hyb ⊢
    exact ⟨⟨by linarith, by linarith⟩, hxy, hyb⟩
  have h := hasDerivAt_integral_moving_lower (b := b) (t₀ := x₀) (δ := δ') (r' := 1)
    (r := id) (F := fun y x ↦ G x y) (Ft := fun y x ↦ Gx x y) hδ'
    (fun x hx ↦ by simp only [id_eq]; linarith [hx.2, hδ'_bx])
    continuousOn_id (hasDerivAt_id x₀)
    (hG.comp continuous_swap.continuousOn hmap)
    (hGx.comp continuous_swap.continuousOn hmap)
    (fun y x hx hxy hyb ↦ hderiv x y ⟨by linarith [hx.1], by linarith [hx.2]⟩ hxy hyb)
  simpa only [id_eq, neg_mul, one_mul] using h

/-! ### 4. Moving-Boundary Lyapunov Comparison (Gronwall) -/

/-- Moving-boundary Lyapunov comparison lemma: if `V'(t) ≤ -b V(t) + a s'(t) V(t)` for `t > 0`,
then `V(t) ≤ exp(a (s(t) - s(0))) V(0) exp(-b t)` for all `t ≥ 0`. -/
theorem exp_decay_of_hasDerivAt_le_moving {V V' s s' : ℝ → ℝ} {a b : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici 0)) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hV_deriv : ∀ t > 0, HasDerivAt V (V' t) t) (hs_deriv : ∀ t > 0, HasDerivAt s (s' t) t)
    (hineq : ∀ t > 0, V' t ≤ -b * V t + a * s' t * V t)
    {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ Real.exp (a * (s t - s 0)) * V 0 * Real.exp (-b * t) := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (b * τ - a * s τ) * V τ
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul hs_cont))).mul hV_cont
  have hg_deriv : ∀ τ > 0,
      HasDerivAt g (Real.exp (b * τ - a * s τ) * (V' τ + (b - a * s' τ) * V τ)) τ := by
    intro τ hτ
    have hexp_arg : HasDerivAt (fun u ↦ b * u - a * s u) (b - a * s' τ) τ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ b * u) b τ := by
        simpa only [mul_one] using (hasDerivAt_id' τ).const_mul b
      have h2 : HasDerivAt (fun u : ℝ ↦ a * s u) (a * s' τ) τ := (hs_deriv τ hτ).const_mul a
      exact h1.sub h2
    have hprod := hexp_arg.exp.mul (hV_deriv τ hτ)
    convert hprod using 1
    ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont
    · intro τ hτ
      rw [interior_Ici] at hτ
      exact (hg_deriv τ hτ).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Ici] at hτ
      rw [(hg_deriv τ hτ).deriv]
      have hfactor : V' τ + (b - a * s' τ) * V τ ≤ 0 := by
        linarith [hineq τ hτ]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hfactor
  have hle : g t ≤ g 0 := hg_anti Set.self_mem_Ici ht ht
  simp only [g, mul_zero, zero_sub] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(b * t - a * s t))).le
  have hlhs : Real.exp (-(b * t - a * s t)) * (Real.exp (b * t - a * s t) * V t) = V t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hrhs :
      Real.exp (-(b * t - a * s t)) * (Real.exp (-(a * s 0)) * V 0) =
        Real.exp (a * (s t - s 0)) * V 0 * Real.exp (-b * t) := by
    calc
      Real.exp (-(b * t - a * s t)) * (Real.exp (-(a * s 0)) * V 0)
          = Real.exp (-(b * t - a * s t) + -(a * s 0)) * V 0 := by
        rw [← mul_assoc, ← Real.exp_add]
      _ = Real.exp (a * (s t - s 0) + -b * t) * V 0 := by
        congr 2
        ring
      _ = Real.exp (a * (s t - s 0)) * V 0 * Real.exp (-b * t) := by
        rw [Real.exp_add]
        ring
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Exponential decay comparison lemma: if `V'(t) ≤ -b V(t)` for `t > 0`, then
`V(t) ≤ V(0) exp(-b t)` for all `t ≥ 0`. -/
theorem exp_decay_of_hasDerivAt_le_neg_mul {V V' : ℝ → ℝ} {b : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici 0))
    (hV_deriv : ∀ t > 0, HasDerivAt V (V' t) t)
    (hineq : ∀ t > 0, V' t ≤ -b * V t)
    {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 * Real.exp (-b * t) := by
  have h := exp_decay_of_hasDerivAt_le_moving (V := V) (V' := V')
    (s := fun _ ↦ (0 : ℝ)) (s' := fun _ ↦ (0 : ℝ)) (a := 0) (b := b)
    hV_cont continuousOn_const hV_deriv (fun τ _ ↦ hasDerivAt_const τ (0 : ℝ))
    (fun τ hτ ↦ by simpa only [zero_mul, add_zero] using hineq τ hτ) ht
  simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using h

/-- Bounded-domain corollary of `exp_decay_of_hasDerivAt_le_moving`: when `0 ≤ a`, `0 ≤ V 0`,
`0 ≤ s 0`, and `s t ≤ sr`, we have `V t ≤ exp(a sr) V(0) exp(-b t)`. -/
theorem exp_decay_of_hasDerivAt_le_moving_bdd {V V' s s' : ℝ → ℝ} {a b sr : ℝ}
    (ha : 0 ≤ a) (hV0 : 0 ≤ V 0) (hs0 : 0 ≤ s 0)
    (hV_cont : ContinuousOn V (Set.Ici 0)) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hV_deriv : ∀ t > 0, HasDerivAt V (V' t) t) (hs_deriv : ∀ t > 0, HasDerivAt s (s' t) t)
    (hineq : ∀ t > 0, V' t ≤ -b * V t + a * s' t * V t)
    {t : ℝ} (ht : 0 ≤ t) (hst : s t ≤ sr) :
    V t ≤ Real.exp (a * sr) * V 0 * Real.exp (-b * t) := by
  have h := exp_decay_of_hasDerivAt_le_moving hV_cont hs_cont hV_deriv hs_deriv hineq ht
  have hexp : Real.exp (a * (s t - s 0)) ≤ Real.exp (a * sr) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha)
  have hfac : 0 ≤ V 0 * Real.exp (-b * t) := mul_nonneg hV0 (Real.exp_pos _).le
  calc
    V t ≤ Real.exp (a * (s t - s 0)) * (V 0 * Real.exp (-b * t)) := by linarith
    _ ≤ Real.exp (a * sr) * (V 0 * Real.exp (-b * t)) := mul_le_mul_of_nonneg_right hexp hfac
    _ = Real.exp (a * sr) * V 0 * Real.exp (-b * t) := by ring

/-! ### 5. Volterra `L²` and Double-Integral Bounds -/

private lemma continuousOn_integral_param_square {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ y in a..b, F x y) (Set.Icc a b) := by
  set S := Set.Icc a b ×ˢ Set.Icc a b
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hF_unif := hS_compact.uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  set ε' : ℝ := ε / (b - a + 1)
  have hε' : 0 < ε' := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hF_unif ε' hε'
  refine ⟨η, hη_pos, ?_⟩
  intro x hx hdist
  have hFx_int : IntervalIntegrable (fun y ↦ F x y) volume a b :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy ↦ ⟨hx, hy⟩)).intervalIntegrable_of_Icc hab
  have hFx₀_int : IntervalIntegrable (fun y ↦ F x₀ y) volume a b :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy ↦ ⟨hx₀, hy⟩)).intervalIntegrable_of_Icc hab
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hFx_int hFx₀_int]
  have hnorm : |∫ y in a..b, (F x y - F x₀ y)| ≤ ε' * |b - a| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε')
        (f := fun y ↦ F x y - F x₀ y)
        (fun y hy ↦ by
          rw [Set.uIoc_of_le hab] at hy
          have hy_Icc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2⟩
          have hp_dist : dist (x, y) (x₀, y) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hdist
          have hlt := hη (x, y) ⟨hx, hy_Icc⟩ (x₀, y) ⟨hx₀, hy_Icc⟩ hp_dist
          rw [Real.dist_eq] at hlt
          simpa only [Real.norm_eq_abs] using hlt.le)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
  calc
    |∫ y in a..b, (F x y - F x₀ y)| ≤ ε' * (b - a) := hnorm
    _ < ε' * (b - a + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
    _ = ε := by
      simp only [ε']
      have hden : b - a + 1 ≠ 0 := by linarith
      field_simp [hden]

private lemma continuousOn_integral_lower {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ y in a..x, F x y) (Set.Icc a b) := by
  set S := Set.Icc a b ×ˢ Set.Icc a b
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hF_unif := hS_compact.uniformContinuousOn_of_continuous hF
  obtain ⟨M, hM⟩ := hS_compact.exists_bound_of_continuousOn hF
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right _ _
  have hM_le : ∀ p ∈ S, |F p.1 p.2| ≤ M' := fun p hp ↦
    (Real.norm_eq_abs _ ▸ hM p hp).trans (le_max_left _ _)
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  set ε' : ℝ := ε / (2 * (b - a + 1))
  have hε' : 0 < ε' := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp hF_unif ε' hε'
  set η : ℝ := min η₁ (ε / (2 * (M' + 1)))
  have hη_pos : 0 < η := lt_min hη₁_pos (by positivity)
  refine ⟨η, hη_pos, ?_⟩
  intro x hx hdist
  have hFx_cont : ContinuousOn (fun y ↦ F x y) (Set.Icc a b) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy ↦ ⟨hx, hy⟩)
  have hFx₀_cont : ContinuousOn (fun y ↦ F x₀ y) (Set.Icc a b) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy ↦ ⟨hx₀, hy⟩)
  have hFx_ax₀ : IntervalIntegrable (fun y ↦ F x y) volume a x₀ :=
    (hFx_cont.mono (Set.Icc_subset_Icc_right hx₀.2)).intervalIntegrable_of_Icc hx₀.1
  have hFx₀_ax₀ : IntervalIntegrable (fun y ↦ F x₀ y) volume a x₀ :=
    (hFx₀_cont.mono (Set.Icc_subset_Icc_right hx₀.2)).intervalIntegrable_of_Icc hx₀.1
  have hFx_x₀x : IntervalIntegrable (fun y ↦ F x y) volume x₀ x :=
    (hFx_cont.mono (Set.uIcc_subset_Icc hx₀ hx)).intervalIntegrable
  have hsplit :
      (∫ y in a..x, F x y) - ∫ y in a..x₀, F x₀ y =
        (∫ y in a..x₀, (F x y - F x₀ y)) + ∫ y in x₀..x, F x y := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hFx_ax₀ hFx_x₀x
    rw [← h1, intervalIntegral.integral_sub hFx_ax₀ hFx₀_ax₀]
    ring
  rw [Real.dist_eq, hsplit]
  have h1_bound : |∫ y in a..x₀, (F x y - F x₀ y)| ≤ ε' * (x₀ - a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x₀) (C := ε')
      (f := fun y ↦ F x y - F x₀ y)
      (fun y hy ↦ by
        rw [Set.uIoc_of_le hx₀.1] at hy
        have hy_Icc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2.trans hx₀.2⟩
        have hp_dist : dist (x, y) (x₀, y) < η₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hlt := hη₁ (x, y) ⟨hx, hy_Icc⟩ (x₀, y) ⟨hx₀, hy_Icc⟩ hp_dist
        rw [Real.dist_eq] at hlt
        simpa only [Real.norm_eq_abs] using hlt.le)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx₀.1)] using h
  have h1_lt : |∫ y in a..x₀, (F x y - F x₀ y)| < ε / 2 := by
    calc
      |∫ y in a..x₀, (F x y - F x₀ y)| ≤ ε' * (x₀ - a) := h1_bound
      _ ≤ ε' * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hx₀.2]) hε'.le
      _ < ε' * (b - a + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
      _ = ε / 2 := by
        simp only [ε']
        have hden : b - a + 1 ≠ 0 := by linarith
        field_simp [hden]
  have h2_bound : |∫ y in x₀..x, F x y| ≤ M' * |x - x₀| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x) (C := M')
      (f := fun y ↦ F x y)
      (fun y hy ↦ by
        have hy_Icc : y ∈ Set.Icc a b :=
          Set.uIcc_subset_Icc hx₀ hx (Set.uIoc_subset_uIcc hy)
        simpa only [Real.norm_eq_abs] using hM_le (x, y) ⟨hx, hy_Icc⟩)
    simpa only [Real.norm_eq_abs] using h
  have h2_lt : |∫ y in x₀..x, F x y| < ε / 2 := by
    rw [Real.dist_eq] at hdist
    have hx_lt : |x - x₀| < ε / (2 * (M' + 1)) := lt_of_lt_of_le hdist (min_le_right _ _)
    calc
      |∫ y in x₀..x, F x y| ≤ M' * |x - x₀| := h2_bound
      _ ≤ (M' + 1) * |x - x₀| := by
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M' + 1) * (ε / (2 * (M' + 1))) := mul_lt_mul_of_pos_left hx_lt (by linarith)
      _ = ε / 2 := by
        have hden : M' + 1 ≠ 0 := by linarith
        field_simp [hden]
  calc
    |(∫ y in a..x₀, (F x y - F x₀ y)) + ∫ y in x₀..x, F x y|
        ≤ |∫ y in a..x₀, (F x y - F x₀ y)| + |∫ y in x₀..x, F x y| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
    _ = ε := by ring

private lemma continuousOn_integral_upper {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ y in x..b, F x y) (Set.Icc a b) := by
  have hdiff : ContinuousOn (fun x ↦ (∫ y in a..b, F x y) - ∫ y in a..x, F x y) (Set.Icc a b) :=
    (continuousOn_integral_param_square hab hF).sub (continuousOn_integral_lower hab hF)
  refine hdiff.congr (fun x hx ↦ ?_)
  have hFx_cont : ContinuousOn (fun y ↦ F x y) (Set.Icc a b) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy ↦ ⟨hx, hy⟩)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    ((hFx_cont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1)
    ((hFx_cont.mono (Set.Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc (μ := volume) hx.2)
  linarith

private lemma sq_integral_volterra_lower_pointwise {s C x : ℝ} (hC : 0 ≤ C)
    {w : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 s))
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Icc 0 s ×ˢ Set.Icc 0 s))
    (hK_bdd : ∀ u ∈ Set.Icc 0 s, ∀ y ∈ Set.Icc 0 s, |K u y| ≤ C)
    (hx : x ∈ Set.Icc 0 s) :
    (∫ y in (0 : ℝ)..x, K x y * w y) ^ 2 ≤ C ^ 2 * s * ∫ y in (0 : ℝ)..s, w y ^ 2 := by
  have hKx_cont : ContinuousOn (fun y ↦ K x y) (Set.Icc 0 x) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy ↦ ⟨hx, hy.1, hy.2.trans hx.2⟩)
  have hw_sub : ContinuousOn w (Set.Icc 0 x) := hw.mono (Set.Icc_subset_Icc_right hx.2)
  have hcs := sq_integral_mul_le_mul_integral_sq hx.1 hKx_cont hw_sub
  have hK_int_le : ∫ y in (0 : ℝ)..x, K x y ^ 2 ≤ C ^ 2 * s := by
    have hle := intervalIntegral.integral_mono_on hx.1
      ((hKx_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.1) intervalIntegrable_const
      (fun y hy ↦ by
        have hsq : K x y ^ 2 ≤ C ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg hC]
          exact hK_bdd x hx y ⟨hy.1, hy.2.trans hx.2⟩
        exact hsq)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    simp only [Pi.pow_apply] at hle
    have hx_le : x * C ^ 2 ≤ s * C ^ 2 := mul_le_mul_of_nonneg_right hx.2 (sq_nonneg C)
    linarith
  have hw_int_le : ∫ y in (0 : ℝ)..x, w y ^ 2 ≤ ∫ y in (0 : ℝ)..s, w y ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hw_sub.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.1)
      (((hw.pow 2).mono (Set.Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc
        (μ := volume) hx.2)
    simp only [Pi.pow_apply] at hsplit
    have hnonneg : 0 ≤ ∫ y in x..s, w y ^ 2 :=
      intervalIntegral.integral_nonneg hx.2 (fun y _ ↦ sq_nonneg _)
    linarith
  have hw_int_nonneg : 0 ≤ ∫ y in (0 : ℝ)..x, w y ^ 2 :=
    intervalIntegral.integral_nonneg hx.1 (fun y _ ↦ sq_nonneg _)
  have hCs_nonneg : 0 ≤ C ^ 2 * s := mul_nonneg (sq_nonneg C) (hx.1.trans hx.2)
  calc
    (∫ y in (0 : ℝ)..x, K x y * w y) ^ 2
        ≤ (∫ y in (0 : ℝ)..x, K x y ^ 2) * ∫ y in (0 : ℝ)..x, w y ^ 2 := hcs
    _ ≤ (C ^ 2 * s) * ∫ y in (0 : ℝ)..s, w y ^ 2 :=
      mul_le_mul hK_int_le hw_int_le hw_int_nonneg hCs_nonneg

private lemma sq_integral_volterra_upper_pointwise {s C x : ℝ} (hC : 0 ≤ C)
    {w : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 s))
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Icc 0 s ×ˢ Set.Icc 0 s))
    (hK_bdd : ∀ u ∈ Set.Icc 0 s, ∀ y ∈ Set.Icc 0 s, |K u y| ≤ C)
    (hx : x ∈ Set.Icc 0 s) :
    (∫ y in x..s, K x y * w y) ^ 2 ≤ C ^ 2 * s * ∫ y in (0 : ℝ)..s, w y ^ 2 := by
  have hKx_cont : ContinuousOn (fun y ↦ K x y) (Set.Icc x s) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy ↦ ⟨hx, hx.1.trans hy.1, hy.2⟩)
  have hw_sub : ContinuousOn w (Set.Icc x s) := hw.mono (Set.Icc_subset_Icc_left hx.1)
  have hcs := sq_integral_mul_le_mul_integral_sq hx.2 hKx_cont hw_sub
  have hK_int_le : ∫ y in x..s, K x y ^ 2 ≤ C ^ 2 * s := by
    have hle := intervalIntegral.integral_mono_on hx.2
      ((hKx_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.2) intervalIntegrable_const
      (fun y hy ↦ by
        have hsq : K x y ^ 2 ≤ C ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg hC]
          exact hK_bdd x hx y ⟨hx.1.trans hy.1, hy.2⟩
        exact hsq)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    simp only [Pi.pow_apply] at hle
    have hxs_le : (s - x) * C ^ 2 ≤ s * C ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hx.1]) (sq_nonneg C)
    linarith
  have hw_int_le : ∫ y in x..s, w y ^ 2 ≤ ∫ y in (0 : ℝ)..s, w y ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (((hw.pow 2).mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
        (μ := volume) hx.1)
      ((hw_sub.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.2)
    simp only [Pi.pow_apply] at hsplit
    have hnonneg : 0 ≤ ∫ y in (0 : ℝ)..x, w y ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 (fun y _ ↦ sq_nonneg _)
    linarith
  have hw_int_nonneg : 0 ≤ ∫ y in x..s, w y ^ 2 :=
    intervalIntegral.integral_nonneg hx.2 (fun y _ ↦ sq_nonneg _)
  have hCs_nonneg : 0 ≤ C ^ 2 * s := mul_nonneg (sq_nonneg C) (hx.1.trans hx.2)
  calc
    (∫ y in x..s, K x y * w y) ^ 2
        ≤ (∫ y in x..s, K x y ^ 2) * ∫ y in x..s, w y ^ 2 := hcs
    _ ≤ (C ^ 2 * s) * ∫ y in (0 : ℝ)..s, w y ^ 2 :=
      mul_le_mul hK_int_le hw_int_le hw_int_nonneg hCs_nonneg

/-- `L²` norm bound for a lower-triangular Volterra integral operator on `[0, s]`. -/
theorem integral_sq_volterra_lower_le {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    {w : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 s))
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Icc 0 s ×ˢ Set.Icc 0 s))
    (hK_bdd : ∀ x ∈ Set.Icc 0 s, ∀ y ∈ Set.Icc 0 s, |K x y| ≤ C) :
    ∫ x in (0 : ℝ)..s, (w x + ∫ y in (0 : ℝ)..x, K x y * w y) ^ 2 ≤
      2 * (1 + C ^ 2 * s ^ 2) * ∫ x in (0 : ℝ)..s, w x ^ 2 := by
  set W : ℝ := ∫ x in (0 : ℝ)..s, w x ^ 2
  have hKw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * w p.2)
      (Set.Icc 0 s ×ˢ Set.Icc 0 s) :=
    hK.mul (hw.comp continuousOn_snd (fun p hp ↦ hp.2))
  have hlhs_cont : ContinuousOn (fun x ↦ (w x + ∫ y in (0 : ℝ)..x, K x y * w y) ^ 2)
      (Set.Icc 0 s) :=
    (hw.add (continuousOn_integral_lower hs hKw_cont)).pow 2
  have hwi : IntervalIntegrable (fun x ↦ w x ^ 2) volume 0 s :=
    (hw.pow 2).intervalIntegrable_of_Icc hs
  have hrhs_int : IntervalIntegrable (fun x ↦ 2 * w x ^ 2 + 2 * C ^ 2 * s * W) volume 0 s :=
    (hwi.const_mul 2).add intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on hs
    (hlhs_cont.intervalIntegrable_of_Icc hs) hrhs_int
    (fun x hx ↦ by
      have hpt := sq_integral_volterra_lower_pointwise hC hw hK hK_bdd hx
      nlinarith [sq_nonneg (w x - ∫ y in (0 : ℝ)..x, K x y * w y)])
  rw [intervalIntegral.integral_add (hwi.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hle
  calc
    ∫ x in (0 : ℝ)..s, (w x + ∫ y in (0 : ℝ)..x, K x y * w y) ^ 2
        ≤ 2 * W + s * (2 * C ^ 2 * s * W) := hle
    _ = 2 * (1 + C ^ 2 * s ^ 2) * W := by ring

/-- `L²` norm bound for an upper-triangular Volterra integral operator on `[0, s]`. -/
theorem integral_sq_volterra_upper_le {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    {w : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 s))
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Icc 0 s ×ˢ Set.Icc 0 s))
    (hK_bdd : ∀ x ∈ Set.Icc 0 s, ∀ y ∈ Set.Icc 0 s, |K x y| ≤ C) :
    ∫ x in (0 : ℝ)..s, (w x + ∫ y in x..s, K x y * w y) ^ 2 ≤
      2 * (1 + C ^ 2 * s ^ 2) * ∫ x in (0 : ℝ)..s, w x ^ 2 := by
  set W : ℝ := ∫ x in (0 : ℝ)..s, w x ^ 2
  have hKw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * w p.2)
      (Set.Icc 0 s ×ˢ Set.Icc 0 s) :=
    hK.mul (hw.comp continuousOn_snd (fun p hp ↦ hp.2))
  have hlhs_cont : ContinuousOn (fun x ↦ (w x + ∫ y in x..s, K x y * w y) ^ 2)
      (Set.Icc 0 s) :=
    (hw.add (continuousOn_integral_upper hs hKw_cont)).pow 2
  have hwi : IntervalIntegrable (fun x ↦ w x ^ 2) volume 0 s :=
    (hw.pow 2).intervalIntegrable_of_Icc hs
  have hrhs_int : IntervalIntegrable (fun x ↦ 2 * w x ^ 2 + 2 * C ^ 2 * s * W) volume 0 s :=
    (hwi.const_mul 2).add intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on hs
    (hlhs_cont.intervalIntegrable_of_Icc hs) hrhs_int
    (fun x hx ↦ by
      have hpt := sq_integral_volterra_upper_pointwise hC hw hK hK_bdd hx
      nlinarith [sq_nonneg (w x - ∫ y in x..s, K x y * w y)])
  rw [intervalIntegral.integral_add (hwi.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hle
  calc
    ∫ x in (0 : ℝ)..s, (w x + ∫ y in x..s, K x y * w y) ^ 2
        ≤ 2 * W + s * (2 * C ^ 2 * s * W) := hle
    _ = 2 * (1 + C ^ 2 * s ^ 2) * W := by ring

/-- `L²` norm bound for an upper-triangular Volterra operator augmented by a scalar-coupled term
`ψ(x) h` on `[0, H]`. -/
theorem integral_sq_volterra_upper_add_scalar_le {H C_K C_ψ h : ℝ}
    (hH : 0 ≤ H) (hCK : 0 ≤ C_K) (hCψ : 0 ≤ C_ψ)
    {w ψ : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 H))
    (hψ : ContinuousOn ψ (Set.Icc 0 H))
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Icc 0 H ×ˢ Set.Icc 0 H))
    (hK_bdd : ∀ x ∈ Set.Icc 0 H, ∀ y ∈ Set.Icc 0 H, |K x y| ≤ C_K)
    (hψ_bdd : ∀ x ∈ Set.Icc 0 H, |ψ x| ≤ C_ψ) :
    ∫ x in (0 : ℝ)..H, (w x + (∫ y in x..H, K x y * w y) + ψ x * h) ^ 2 ≤
      3 * (1 + C_K ^ 2 * H ^ 2) * (∫ x in (0 : ℝ)..H, w x ^ 2) +
        3 * C_ψ ^ 2 * H * h ^ 2 := by
  set W : ℝ := ∫ x in (0 : ℝ)..H, w x ^ 2
  have hKw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * w p.2)
      (Set.Icc 0 H ×ˢ Set.Icc 0 H) :=
    hK.mul (hw.comp continuousOn_snd (fun p hp ↦ hp.2))
  have hI_cont : ContinuousOn (fun x ↦ ∫ y in x..H, K x y * w y) (Set.Icc 0 H) :=
    continuousOn_integral_upper hH hKw_cont
  have hlhs_cont :
      ContinuousOn (fun x ↦ (w x + (∫ y in x..H, K x y * w y) + ψ x * h) ^ 2) (Set.Icc 0 H) :=
    ((hw.add hI_cont).add (hψ.mul (continuousOn_const (c := h)))).pow 2
  have hwi : IntervalIntegrable (fun x ↦ w x ^ 2) volume 0 H :=
    (hw.pow 2).intervalIntegrable_of_Icc hH
  have hrhs_int :
      IntervalIntegrable
        (fun x ↦ 3 * w x ^ 2 + (3 * C_K ^ 2 * H * W + 3 * C_ψ ^ 2 * h ^ 2)) volume 0 H :=
    (hwi.const_mul 3).add intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on hH
    (hlhs_cont.intervalIntegrable_of_Icc hH) hrhs_int
    (fun x hx ↦ by
      set I : ℝ := ∫ y in x..H, K x y * w y
      have hpt : I ^ 2 ≤ C_K ^ 2 * H * W :=
        sq_integral_volterra_upper_pointwise hCK hw hK hK_bdd hx
      have hψsq : ψ x ^ 2 ≤ C_ψ ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg hCψ]
        exact hψ_bdd x hx
      have hψh : (ψ x * h) ^ 2 ≤ C_ψ ^ 2 * h ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hψsq (sq_nonneg h)
      nlinarith [sq_nonneg (w x - I), sq_nonneg (I - ψ x * h), sq_nonneg (ψ x * h - w x)])
  rw [intervalIntegral.integral_add (hwi.const_mul 3) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hle
  calc
    ∫ x in (0 : ℝ)..H, (w x + (∫ y in x..H, K x y * w y) + ψ x * h) ^ 2
        ≤ 3 * W + H * (3 * C_K ^ 2 * H * W + 3 * C_ψ ^ 2 * h ^ 2) := hle
    _ = 3 * (1 + C_K ^ 2 * H ^ 2) * W + 3 * C_ψ ^ 2 * H * h ^ 2 := by ring

/-- `L²` norm bound for an iterated (double) lower-triangular Volterra integral operator on
`[0, s]`. -/
theorem integral_sq_double_volterra_lower_le {s C_q C_P : ℝ}
    (hs : 0 ≤ s) (hCq : 0 ≤ C_q) (hCP : 0 ≤ C_P)
    {w : ℝ → ℝ} {q P : ℝ → ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 s))
    (hq : ContinuousOn (fun p : ℝ × ℝ ↦ q p.1 p.2) (Set.Icc 0 s ×ˢ Set.Icc 0 s))
    (hP : ContinuousOn (fun p : ℝ × ℝ ↦ P p.1 p.2) (Set.Icc 0 s ×ˢ Set.Icc 0 s))
    (hq_bdd : ∀ x ∈ Set.Icc 0 s, ∀ y ∈ Set.Icc 0 s, |q x y| ≤ C_q)
    (hP_bdd : ∀ x ∈ Set.Icc 0 s, ∀ y ∈ Set.Icc 0 s, |P x y| ≤ C_P) :
    ∫ x in (0 : ℝ)..s,
        (∫ y in (0 : ℝ)..x, q x y * (w y + ∫ z in (0 : ℝ)..y, P y z * w z)) ^ 2 ≤
      2 * C_q ^ 2 * s ^ 2 * (1 + C_P ^ 2 * s ^ 2) * ∫ x in (0 : ℝ)..s, w x ^ 2 := by
  let u : ℝ → ℝ := fun y ↦ w y + ∫ z in (0 : ℝ)..y, P y z * w z
  have hPw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ P p.1 p.2 * w p.2)
      (Set.Icc 0 s ×ˢ Set.Icc 0 s) :=
    hP.mul (hw.comp continuousOn_snd (fun p hp ↦ hp.2))
  have hu_cont : ContinuousOn u (Set.Icc 0 s) :=
    hw.add (continuousOn_integral_lower hs hPw_cont)
  have hqu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ q p.1 p.2 * u p.2)
      (Set.Icc 0 s ×ˢ Set.Icc 0 s) :=
    hq.mul (hu_cont.comp continuousOn_snd (fun p hp ↦ hp.2))
  have hlhs_cont :
      ContinuousOn (fun x ↦ (∫ y in (0 : ℝ)..x, q x y * u y) ^ 2) (Set.Icc 0 s) :=
    (continuousOn_integral_lower hs hqu_cont).pow 2
  have hle_outer := intervalIntegral.integral_mono_on hs
    (hlhs_cont.intervalIntegrable_of_Icc (μ := volume) hs) intervalIntegrable_const
    (fun x hx ↦ sq_integral_volterra_lower_pointwise hCq hu_cont hq hq_bdd hx)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle_outer
  have hu_bound : ∫ y in (0 : ℝ)..s, u y ^ 2 ≤
      2 * (1 + C_P ^ 2 * s ^ 2) * ∫ x in (0 : ℝ)..s, w x ^ 2 :=
    integral_sq_volterra_lower_le hs hCP hw hP hP_bdd
  have hfac_nonneg : 0 ≤ C_q ^ 2 * s ^ 2 := mul_nonneg (sq_nonneg C_q) (sq_nonneg s)
  calc
    ∫ x in (0 : ℝ)..s, (∫ y in (0 : ℝ)..x, q x y * u y) ^ 2
        ≤ s * (C_q ^ 2 * s * ∫ y in (0 : ℝ)..s, u y ^ 2) := hle_outer
    _ = C_q ^ 2 * s ^ 2 * ∫ y in (0 : ℝ)..s, u y ^ 2 := by ring
    _ ≤ C_q ^ 2 * s ^ 2 * (2 * (1 + C_P ^ 2 * s ^ 2) * ∫ x in (0 : ℝ)..s, w x ^ 2) :=
      mul_le_mul_of_nonneg_left hu_bound hfac_nonneg
    _ = 2 * C_q ^ 2 * s ^ 2 * (1 + C_P ^ 2 * s ^ 2) * ∫ x in (0 : ℝ)..s, w x ^ 2 := by ring

end PDE.Backstepping

end

end
