module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.Calculus.WhitneyOneDim
import PaperLib.Analysis.Real.IntervalComponents
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lusin

/-!
# $C^2$-Lusin Approximation of $C^{1,1}$ and $C^{1,1}_{\mathrm{loc}}$ Functions in One Dimension

This module develops two foundational tools for one-dimensional $C^2$ approximation:

1. **One-point half-line $C^2$ gluing (`Real.patchIci`)**: gluing two globally $C^2$ functions
   `f, g : ℝ → ℝ` across a single point `x₀ : ℝ` (`if x ≤ x₀ then f x else g x`) while preserving
   global `ContDiff ℝ 2` regularity whenever `f`, `g`, their first derivatives, and their second
   derivatives agree at `x₀`.
2. **$C^2$-Lusin approximation of $C^{1,1}$ and $C^{1,1}_{\mathrm{loc}}$ functions
   (`Real.exists_contDiff_two_lusin_of_lipschitz_deriv`,
   `Real.exists_contDiff_two_lusin_of_locally_lipschitz_deriv`)**: combining absolute continuity,
   Lebesgue's differentiation theorem, Egorov's theorem, Lusin's theorem, measure-theoretic
   perfect kernels, and the one-dimensional $C^2$ Whitney extension theorem to approximate any
   $C^{1,1}_{\mathrm{loc}}(a, b)$ function on a bounded open interval `(a, b)` by a globally $C^2$
   function matching `(f, f', f'')` on a compact perfect subset `E ⊆ (a, b)` of arbitrarily small
   complement measure, together with uniform first-derivative Taylor remainder control
   (`Real.exists_compact_c2_egorov_of_lipschitz_deriv`).

## Main declarations

* `Real.patchIci`, `Real.patchIci_def`, `Real.patchIci_of_le`, `Real.patchIci_of_gt`,
  `Real.contDiff_two_patchIci`, `Real.deriv_patchIci_of_differentiable`, `Real.deriv_patchIci`,
  `Real.deriv2_patchIci`.
* `Real.exists_compact_c2_egorov_of_lipschitz`,
  `Real.exists_compact_c2_egorov_of_lipschitz_deriv`.
* `Real.exists_contDiff_two_lusin_of_lipschitz_deriv`,
  `Real.exists_contDiff_two_lusin_of_locally_lipschitz_deriv`.

## References

* Paweł Goldstein, Piotr Hajłasz, *$\mathbf{C^2}$-Lusin approximation of convex functions: one
  variable case*, arXiv:2505.22975 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Real

/-! ### 1. One-Point Half-Line $C^2$ Gluing -/

section PatchIci

/-- Glue `f : ℝ → ℝ` on `Set.Iic x₀` with `g : ℝ → ℝ` on `Set.Ioi x₀`. -/
noncomputable def patchIci (x₀ : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ x₀ then f x else g x

/-- Definitional unfolding of `Real.patchIci`. -/
theorem patchIci_def (x₀ : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    patchIci x₀ f g x = if x ≤ x₀ then f x else g x := by
  rw [patchIci]

@[simp, grind =]
theorem patchIci_of_le {x₀ x : ℝ} (hx : x ≤ x₀) (f g : ℝ → ℝ) :
    patchIci x₀ f g x = f x := by
  simp [patchIci, hx]

@[simp, grind =]
theorem patchIci_of_gt {x₀ x : ℝ} (hx : x₀ < x) (f g : ℝ → ℝ) :
    patchIci x₀ f g x = g x := by
  simp [patchIci, hx.not_ge]

private lemma hasDerivAt_patchIci {x₀ : ℝ} {f f₁ g g₁ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hg : ∀ x, HasDerivAt g (g₁ x) x)
    (h0 : g x₀ = f x₀) (h1 : g₁ x₀ = f₁ x₀) (x : ℝ) :
    HasDerivAt (patchIci x₀ f g) (patchIci x₀ f₁ g₁ x) x := by
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · rw [patchIci_of_le hlt.le]
    exact (hf x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy ↦ patchIci_of_le hy.le f g)
  · rw [patchIci_of_le le_rfl, hasDerivAt_iff_tendsto_slope_left_right]
    refine ⟨?_, ?_⟩
    · refine ((hf x).tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, slope_def_field, patchIci_of_le hy.le, patchIci_of_le le_rfl]
    · refine (h1 ▸ (hg x).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, slope_def_field, patchIci_of_gt hy, patchIci_of_le le_rfl, h0]
  · rw [patchIci_of_gt hgt]
    exact (hg x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy ↦ patchIci_of_gt hy f g)

/-- Global $C^2$ gluing of two globally $C^2$ functions `f` and `g` across a point `x₀` when
`0`th, `1`st, and `2`nd derivatives match at `x₀`. -/
theorem contDiff_two_patchIci (x₀ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (h0 : g x₀ = f x₀) (h1 : deriv g x₀ = deriv f x₀) (h2 : deriv^[2] g x₀ = deriv^[2] f x₀) :
    ContDiff ℝ 2 (patchIci x₀ f g) := by
  have hd1 := hasDerivAt_patchIci
    (fun x ↦ (hf.differentiable (by norm_num) x).hasDerivAt)
    (fun x ↦ (hg.differentiable (by norm_num) x).hasDerivAt) h0 h1
  have hd2 := hasDerivAt_patchIci
    (fun x ↦ (hf.differentiable_deriv_two x).hasDerivAt)
    (fun x ↦ (hg.differentiable_deriv_two x).hasDerivAt) h1 h2
  have hf2_cont : Continuous (deriv^[2] f) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) f from hf)).2.2).continuous_deriv
      (by simp)
  have hg2_cont : Continuous (deriv^[2] g) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) g from hg)).2.2).continuous_deriv
      (by simp)
  have hc2 : Continuous (patchIci x₀ (deriv^[2] f) (deriv^[2] g)) := by
    convert hf2_cont.if_le hg2_cont continuous_id continuous_const
      fun y (hy : y = x₀) ↦ hy ▸ h2.symm
    rfl
  have heq1 : deriv (patchIci x₀ f g) = patchIci x₀ (deriv f) (deriv g) :=
    funext fun x ↦ (hd1 x).deriv
  have heq2 : deriv (deriv (patchIci x₀ f g)) = patchIci x₀ (deriv^[2] f) (deriv^[2] g) := by
    rw [heq1]; exact funext fun x ↦ (hd2 x).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  exact ⟨by rw [heq1]; exact fun x ↦ (hd2 x).differentiableAt, heq2 ▸ hc2⟩

/-- First derivative formula for `Real.patchIci` assuming only differentiability. -/
theorem deriv_patchIci_of_differentiable (x₀ : ℝ) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h0 : g x₀ = f x₀) (h1 : deriv g x₀ = deriv f x₀) (x : ℝ) :
    deriv (patchIci x₀ f g) x = patchIci x₀ (deriv f) (deriv g) x :=
  (hasDerivAt_patchIci (fun y ↦ (hf y).hasDerivAt) (fun y ↦ (hg y).hasDerivAt) h0 h1 x).deriv

/-- First derivative formula for `Real.patchIci`. -/
theorem deriv_patchIci (x₀ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (h0 : g x₀ = f x₀) (h1 : deriv g x₀ = deriv f x₀) (x : ℝ) :
    deriv (patchIci x₀ f g) x = patchIci x₀ (deriv f) (deriv g) x :=
  deriv_patchIci_of_differentiable x₀ (hf.differentiable (by norm_num))
    (hg.differentiable (by norm_num)) h0 h1 x

/-- Second derivative formula for `Real.patchIci`. -/
theorem deriv2_patchIci (x₀ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (h0 : g x₀ = f x₀) (h1 : deriv g x₀ = deriv f x₀) (h2 : deriv^[2] g x₀ = deriv^[2] f x₀)
    (x : ℝ) :
    deriv^[2] (patchIci x₀ f g) x = patchIci x₀ (deriv^[2] f) (deriv^[2] g) x := by
  have heq1 : deriv (patchIci x₀ f g) = patchIci x₀ (deriv f) (deriv g) :=
    funext fun y ↦ deriv_patchIci x₀ hf hg h0 h1 y
  change deriv (deriv (patchIci x₀ f g)) x = patchIci x₀ (deriv^[2] f) (deriv^[2] g) x
  rw [heq1]
  exact (hasDerivAt_patchIci
    (fun y ↦ (hf.differentiable_deriv_two y).hasDerivAt)
    (fun y ↦ (hg.differentiable_deriv_two y).hasDerivAt) h1 h2 x).deriv

end PatchIci

/-! ### 2. Egorov–Lusin Second-Order Approximation for Lipschitz Derivatives -/

section EgorovLusin

private lemma rat_quotient_le_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (x h₀ y : ℝ)
    {M : ℝ} (hM : ∀ q : ℚ, q ≠ 0 → |(q : ℝ)| ≤ |y - x| →
      |(g (x + q) - g x) / (q : ℝ) - h₀| ≤ M) :
    |(g y - g x) - h₀ * (y - x)| ≤ M * |y - x| := by
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · set d : ℝ := y - x
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hyx
    have hcont : ContinuousAt (fun t : ℝ ↦ |(g (x + t) - g x) / t - h₀|) d := by
      refine ContinuousAt.abs ?_
      refine ContinuousAt.sub ?_ continuousAt_const
      refine ContinuousAt.div ?_ continuousAt_id hd_ne
      exact (hg.continuousAt.comp (continuousAt_const.add continuousAt_id)).sub continuousAt_const
    have hmem : d ∈ closure {t : ℝ | ∃ q : ℚ, (q : ℝ) = t ∧ q ≠ 0 ∧ |(q : ℝ)| ≤ |d|} := by
      rw [Metric.mem_closure_iff]
      intro r hr
      rcases lt_trichotomy 0 d with hd0 | hd0 | hd0
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hd0 (sub_lt_self d hr) :
          max 0 (d - r) < d)
        have hq_pos : 0 < (q : ℝ) := (le_max_left 0 (d - r)).trans_lt hq1
        refine ⟨q, ⟨q, rfl, Rat.cast_ne_zero.mp hq_pos.ne', ?_⟩, ?_⟩
        · rw [abs_of_pos hq_pos, abs_of_pos hd0]; exact hq2.le
        · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]
          linarith [le_max_right 0 (d - r)]
      · exact absurd hd0.symm hd_ne
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : d < 0)
          (lt_add_of_pos_right d hr) : d < min 0 (d + r))
        have hq_neg : (q : ℝ) < 0 := hq2.trans_le (min_le_left 0 (d + r))
        refine ⟨q, ⟨q, rfl, Rat.cast_ne_zero.mp hq_neg.ne, ?_⟩, ?_⟩
        · rw [abs_of_neg hq_neg, abs_of_neg hd0]; linarith
        · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq1)]
          linarith [min_le_right 0 (d + r)]
    have hdiv_le : |(g (x + d) - g x) / d - h₀| ≤ M := by
      obtain ⟨q_seq, hq_mem, hq_lim⟩ := mem_closure_iff_seq_limit.mp hmem
      refine le_of_tendsto (hcont.tendsto.comp hq_lim) (Eventually.of_forall fun n ↦ ?_)
      obtain ⟨q, hq_eq, hq0, hqd⟩ := hq_mem n
      simpa [← hq_eq] using hM q hq0 hqd
    have hdiv_eq : |(g y - g x) - h₀ * (y - x)| =
        |(g (x + d) - g x) / d - h₀| * |y - x| := by
      have hxd : x + d = y := by dsimp [d]; ring
      have h1 : ((g (x + d) - g x) / d - h₀) * d = (g y - g x) - h₀ * (y - x) := by
        rw [sub_mul, div_mul_cancel₀ _ hd_ne, hxd]
      rw [← h1, abs_mul]
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg _)

/-- Egorov–Lusin second-order regularity extraction for a globally Lipschitz function `g`:
on any `(a, b)` and for any `η > 0`, there exists a compact set `K₀ ⊆ Set.Ioo a b` with
`MeasureTheory.volume (Set.Ioo a b \ K₀) < ENNReal.ofReal η` such that `g` is differentiable
at every point of `K₀`, `deriv g` is continuous on `K₀`, and the first-order Taylor remainder
of `g` converges uniformly on `K₀`. -/
theorem exists_compact_c2_egorov_of_lipschitz (a b : ℝ)
    {g : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K g)
    {η : ℝ} (hη : 0 < η) :
    ∃ K₀ : Set ℝ, K₀ ⊆ Set.Ioo a b ∧ IsCompact K₀ ∧
      MeasureTheory.volume (Set.Ioo a b \ K₀) < ENNReal.ofReal η ∧
      (∀ x ∈ K₀, HasDerivAt g (deriv g x) x) ∧
      ContinuousOn (deriv g) K₀ ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ K₀, ∀ y : ℝ, |y - x| ≤ δ →
        |g y - g x - deriv g x * (y - x)| ≤ ε * |y - x|) := by
  set h : ℝ → ℝ := deriv g
  have hg_cont : Continuous g := hK.continuous
  have hh_meas : Measurable h := measurable_deriv g
  have hh_int : ∀ u v : ℝ, IntervalIntegrable h volume u v := by
    intro u v
    rcases le_total u v with huv | hvu
    · exact (hK.lipschitzOnWith.mono
        (Set.subset_univ (Set.uIcc u v))).absolutelyContinuousOnInterval.intervalIntegrable_deriv
    · exact ((hK.lipschitzOnWith.mono (Set.subset_univ
        (Set.uIcc v u))).absolutelyContinuousOnInterval.intervalIntegrable_deriv).symm
  have hh_ftc : ∀ u v : ℝ, ∫ t in u..v, h t = g v - g u := by
    intro u v
    rcases le_total u v with huv | hvu
    · exact (hK.lipschitzOnWith.mono
        (Set.subset_univ (Set.uIcc u v))).absolutelyContinuousOnInterval.integral_deriv_eq_sub
    · rw [intervalIntegral.integral_symm, (hK.lipschitzOnWith.mono
        (Set.subset_univ (Set.uIcc v u))).absolutelyContinuousOnInterval.integral_deriv_eq_sub,
        neg_sub]
  have hh_loc : LocallyIntegrable h volume := by
    intro x
    exact ⟨Set.Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith),
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
        (hh_int (x - 1) (x + 1))⟩
  have hg_ae_diff : ∀ᵐ x : ℝ, HasDerivAt g (h x) x := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hh_loc] with x hx
    have h0 := (hasDerivAt_const x (g 0)).add (hx 0)
    have hfun : (fun z ↦ g 0) + (fun z ↦ ∫ t in (0 : ℝ)..z, h t) = g :=
      funext fun y ↦ by simp [hh_ftc 0 y]
    rw [hfun] at h0
    simpa using h0
  let Q : ℕ → Type := fun m ↦ {q : ℚ // q ≠ 0 ∧ |(q : ℝ)| ≤ 1 / ((m : ℝ) + 1)}
  have hQ_ne : ∀ m : ℕ, Nonempty (Q m) := fun m ↦ by
    refine ⟨⟨1 / ((m : ℚ) + 1), one_div_ne_zero (by positivity), ?_⟩⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
      abs_of_pos (one_div_pos.mpr hm_pos)]
  let quotErr : ℝ → ℚ → ℝ := fun x q ↦ |(g (x + q) - g x) / (q : ℝ) - h x|
  let ψ : ℕ → ℝ → ℝ := fun m x ↦ ⨆ q : Q m, quotErr x q.val
  have hquot_meas : ∀ q : ℚ, Measurable (fun x ↦ quotErr x q) := fun q ↦
    continuous_abs.measurable.comp
      ((((hg_cont.measurable.comp (measurable_id.add_const _)).sub hg_cont.measurable).div_const
        (q : ℝ)).sub hh_meas)
  have hquot_bdd : ∀ (m : ℕ) (x : ℝ), BddAbove (Set.range fun q : Q m ↦ quotErr x q.val) := by
    intro m x
    refine ⟨(K : ℝ) + |h x|, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp [quotErr]
    have hq_ne : (q.val : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr q.property.1
    have hq_abs : 0 < |(q.val : ℝ)| := abs_pos.mpr hq_ne
    have hlip : |(g (x + q.val) - g x) / (q.val : ℝ)| ≤ (K : ℝ) := by
      rw [abs_div, div_le_iff₀ hq_abs]
      have h1 := hK.dist_le_mul (x + q.val) x
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at h1
      exact h1
    exact (abs_sub _ _).trans (add_le_add_left hlip |h x|)
  have hψ_meas : ∀ m : ℕ, Measurable (ψ m) := fun m ↦
    Measurable.iSup (fun q : Q m ↦ hquot_meas q.val)
  have hψ_ae_tendsto : ∀ᵐ x : ℝ, Tendsto (fun m ↦ ψ m x) atTop (𝓝 0) := by
    filter_upwards [hg_ae_diff] with x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hx.tendsto_slope (ε / 2)
      (half_pos hε)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hr_pos
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun q ↦ abs_nonneg _)]
    have hsup_le : ψ m x ≤ ε / 2 := by
      refine ciSup_le fun q ↦ ?_
      have hq_ne : (q.val : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr q.property.1
      have hxq_ne : x + (q.val : ℝ) ≠ x := by simp [hq_ne]
      have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have hdist : dist (x + (q.val : ℝ)) x < r := by
        rw [Real.dist_eq, add_sub_cancel_left]
        exact (q.property.2.trans hm1).trans_lt hM
      have h1 := hr hxq_ne hdist
      rw [slope_def_field, add_sub_cancel_left, Real.dist_eq] at h1
      exact h1.le
    exact hsup_le.trans_lt (half_lt_self hε)
  set N₀ : Set ℝ := toMeasurable volume {x : ℝ | ¬ HasDerivAt g (h x) x}
  have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable volume _
  have hN₀_vol : volume N₀ = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hg_ae_diff
  set s : Set ℝ := Set.Ioo a b \ N₀
  have hs_meas : MeasurableSet s := measurableSet_Ioo.diff hN₀_meas
  have hs_ne_top : volume s ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.sdiff_subset)
  have hη3_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 3) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨F₁, hF₁_sub, hF₁_closed, hF₁_vol, hF₁_cont⟩ :=
    hh_meas.exists_isClosed_measure_sdiff_lt_continuousOn hs_meas.nullMeasurableSet hs_ne_top
      hη3_pos.ne'
  obtain ⟨T, hT_sub, hT_meas, hT_vol, hT_unif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto (fun m ↦ (hψ_meas m).stronglyMeasurable)
      stronglyMeasurable_const hs_meas hs_ne_top
      (by filter_upwards [hψ_ae_tendsto] with x hx _; exact hx) hη3_pos
  have hA_meas : MeasurableSet (F₁ \ T) := hF₁_closed.measurableSet.diff hT_meas
  have hA_ne_top : volume (F₁ \ T) ≠ ⊤ :=
    ne_top_of_le_ne_top hs_ne_top (measure_mono (Set.sdiff_subset.trans hF₁_sub))
  obtain ⟨K₀, hK₀_sub, hK₀_compact, hK₀_vol⟩ :=
    hA_meas.exists_isCompact_sdiff_lt hA_ne_top hη3_pos.ne'
  have hK₀_F₁ : K₀ ⊆ F₁ := hK₀_sub.trans Set.sdiff_subset
  have hK₀_s : K₀ ⊆ s := hK₀_F₁.trans hF₁_sub
  refine ⟨K₀, hK₀_s.trans Set.sdiff_subset, hK₀_compact, ?_, ?_, hF₁_cont.mono hK₀_F₁, ?_⟩
  · have hcov : Set.Ioo a b \ K₀ ⊆ N₀ ∪ ((s \ F₁) ∪ (T ∪ ((F₁ \ T) \ K₀))) := by
      intro x ⟨hxab, hxK₀⟩
      by_cases hxN : x ∈ N₀
      · exact Or.inl hxN
      · have hxs : x ∈ s := ⟨hxab, hxN⟩
        by_cases hxF₁ : x ∈ F₁
        · by_cases hxT : x ∈ T
          · exact Or.inr (Or.inr (Or.inl hxT))
          · exact Or.inr (Or.inr (Or.inr ⟨⟨hxF₁, hxT⟩, hxK₀⟩))
        · exact Or.inr (Or.inl ⟨hxs, hxF₁⟩)
    have hsum : volume (Set.Ioo a b \ K₀) ≤
        0 + (volume (s \ F₁) + (ENNReal.ofReal (η / 3) + volume ((F₁ \ T) \ K₀))) := by
      calc volume (Set.Ioo a b \ K₀)
          ≤ volume (N₀ ∪ ((s \ F₁) ∪ (T ∪ ((F₁ \ T) \ K₀)))) := measure_mono hcov
        _ ≤ volume N₀ + volume ((s \ F₁) ∪ (T ∪ ((F₁ \ T) \ K₀))) := measure_union_le _ _
        _ ≤ volume N₀ + (volume (s \ F₁) + volume (T ∪ ((F₁ \ T) \ K₀))) := by
            gcongr; exact measure_union_le _ _
        _ ≤ volume N₀ + (volume (s \ F₁) + (volume T + volume ((F₁ \ T) \ K₀))) := by
            gcongr; exact measure_union_le _ _
        _ ≤ 0 + (volume (s \ F₁) + (ENNReal.ofReal (η / 3) + volume ((F₁ \ T) \ K₀))) := by
            rw [hN₀_vol]; gcongr
    have hlt1 : ENNReal.ofReal (η / 3) + volume ((F₁ \ T) \ K₀) <
        ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
      ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hK₀_vol
    have hlt2 : volume (s \ F₁) + (ENNReal.ofReal (η / 3) + volume ((F₁ \ T) \ K₀)) <
        ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) :=
      ENNReal.add_lt_add hF₁_vol hlt1
    have h3 : (0 : ℝ≥0∞) + (ENNReal.ofReal (η / 3) +
        (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3))) = ENNReal.ofReal η := by
      rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    exact hsum.trans_lt ((ENNReal.add_lt_add_left ENNReal.zero_ne_top hlt2).trans_eq h3)
  · intro x hx
    by_contra hnot
    exact (hK₀_s hx).2 (subset_toMeasurable volume _ hnot)
  · intro ε hε
    have hK₀_diff : K₀ ⊆ s \ T := fun x hx ↦ ⟨hK₀_s hx, (hK₀_sub hx).2⟩
    have hunif := Metric.tendstoUniformlyOn_iff.mp (hT_unif.mono hK₀_diff) ε hε
    rw [eventually_atTop] at hunif
    obtain ⟨m, hm⟩ := hunif
    refine ⟨1 / ((m : ℝ) + 1), by positivity, fun x hx y hy ↦ ?_⟩
    refine rat_quotient_le_of_continuous hg_cont x (h x) y fun q hq0 hqy ↦ ?_
    have hle1 : quotErr x q ≤ ψ m x :=
      le_ciSup (hquot_bdd m x) ⟨q, hq0, hqy.trans hy⟩
    have hle2 : ψ m x < ε := by
      have h1 := hm m le_rfl x hx
      rw [Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (Real.iSup_nonneg fun q' ↦ abs_nonneg _)] at h1
      exact h1
    exact hle1.trans hle2.le

/-- Egorov–Lusin second-order regularity extraction for a function `f` with Lipschitz derivative:
on any `(a, b)` and for any `η > 0`, there exists a compact set `K₀ ⊆ Set.Ioo a b` with
`MeasureTheory.volume (Set.Ioo a b \ K₀) < ENNReal.ofReal η` such that `deriv f` is differentiable
at every point of `K₀`, `deriv (deriv f)` is continuous on `K₀`, and the first-order Taylor
remainder of `deriv f` converges uniformly on `K₀`. -/
theorem exists_compact_c2_egorov_of_lipschitz_deriv (a b : ℝ)
    {f : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K (deriv f))
    {η : ℝ} (hη : 0 < η) :
    ∃ K₀ : Set ℝ, K₀ ⊆ Set.Ioo a b ∧ IsCompact K₀ ∧
      MeasureTheory.volume (Set.Ioo a b \ K₀) < ENNReal.ofReal η ∧
      (∀ x ∈ K₀, HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
      ContinuousOn (deriv (deriv f)) K₀ ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ K₀, ∀ y : ℝ, |y - x| ≤ δ →
        |deriv f y - deriv f x - deriv (deriv f) x * (y - x)| ≤ ε * |y - x|) :=
  exists_compact_c2_egorov_of_lipschitz a b hK hη

end EgorovLusin

/-! ### 3. $C^2$-Lusin Approximation of $C^{1,1}$ and $C^{1,1}_{\mathrm{loc}}$ Functions -/

section C11ToC2

/-- **$C^2$-Lusin approximation for globally $C^{1,1}$ functions**: if `f : ℝ → ℝ` is everywhere
differentiable with `K`-Lipschitz derivative on `ℝ`, then for every bounded open interval `(a, b)`
and `ε > 0`, there exist `u : ℝ → ℝ` with `ContDiff ℝ 2 u` and a compact set `E ⊆ Set.Ioo a b`
without isolated points such that `MeasureTheory.volume (Set.Ioo a b \ E) < ENNReal.ofReal ε`,
`deriv f` is differentiable at every `x ∈ E`, and `(u, deriv u, deriv^[2] u)` agrees with
`(f, deriv f, deriv (deriv f))` on `E`. -/
theorem exists_contDiff_two_lusin_of_lipschitz_deriv (a b : ℝ)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {K : ℝ≥0} (hK : LipschitzWith K (deriv f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ℝ) (E : Set ℝ),
      ContDiff ℝ 2 u ∧ E ⊆ Set.Ioo a b ∧ IsCompact E ∧
      (∀ x ∈ E, ∀ r > 0, ∃ y ∈ E, y ≠ x ∧ |y - x| < r) ∧
      MeasureTheory.volume (Set.Ioo a b \ E) < ENNReal.ofReal ε ∧
      (∀ x ∈ E, HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
      (∀ x ∈ E, u x = f x ∧ deriv u x = deriv f x ∧ deriv^[2] u x = deriv (deriv f) x) := by
  obtain ⟨K₀, hK₀_sub, hK₀_compact, hK₀_vol, hK₀_diff, hK₀_cont, hK₀_unif⟩ :=
    exists_compact_c2_egorov_of_lipschitz_deriv a b hK hε
  set E : Set ℝ := perfectKernel K₀
  have hE_sub_K₀ : E ⊆ K₀ := perfectKernel_subset K₀
  have hE_compact : IsCompact E := isCompact_perfectKernel hK₀_compact
  have hE_vol : MeasureTheory.volume (Set.Ioo a b \ E) < ENNReal.ofReal ε := by
    have hcov : Set.Ioo a b \ E ⊆ (Set.Ioo a b \ K₀) ∪ (K₀ \ E) := fun x ⟨hxab, hxE⟩ ↦
      by_cases (fun hxK₀ : x ∈ K₀ ↦ Or.inr ⟨hxK₀, hxE⟩)
        (fun hxK₀ ↦ Or.inl ⟨hxab, hxK₀⟩)
    calc MeasureTheory.volume (Set.Ioo a b \ E)
        ≤ MeasureTheory.volume ((Set.Ioo a b \ K₀) ∪ (K₀ \ E)) := measure_mono hcov
      _ ≤ MeasureTheory.volume (Set.Ioo a b \ K₀) + MeasureTheory.volume (K₀ \ E) :=
          measure_union_le _ _
      _ = MeasureTheory.volume (Set.Ioo a b \ K₀) := by
          rw [volume_sdiff_perfectKernel_eq_zero K₀, add_zero]
      _ < ENNReal.ofReal ε := hK₀_vol
  have hE_perf : ∀ x ∈ E, ∀ r > 0, ∃ y ∈ E, y ≠ x ∧ |y - x| < r := fun x hx r hr ↦ by
    obtain ⟨y, hy, hyne⟩ := no_isolated_points_perfectKernel K₀ x hx r hr
    exact ⟨y, hy.2, hyne, abs_sub_lt_iff.mpr ⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩⟩
  have hE_diff : ∀ x ∈ E, HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    fun x hx ↦ hK₀_diff x (hE_sub_K₀ hx)
  by_cases hEne : E.Nonempty
  · set F₀ : ℝ → ℝ := f
    set F₁ : ℝ → ℝ := deriv f
    set F₂ : ℝ → ℝ := deriv (deriv f)
    have hF₁_cont : Continuous F₁ := hK.continuous
    have hW : ∀ η > 0, ∃ δ > 0, ∀ x ∈ E, ∀ y ∈ E, |y - x| < δ →
        |F₂ y - F₂ x| ≤ η ∧
        |F₁ y - F₁ x - F₂ x * (y - x)| ≤ η * |y - x| ∧
        |F₀ y - F₀ x - F₁ x * (y - x) - (1 / 2) * F₂ x * (y - x) ^ 2| ≤ η * |y - x| ^ 2 := by
      intro η hη
      obtain ⟨δ₁, hδ₁, hunif1⟩ :=
        Metric.uniformContinuousOn_iff.mp (hK₀_compact.uniformContinuousOn_of_continuous hK₀_cont)
          η hη
      obtain ⟨δ₂, hδ₂, hunif2⟩ := hK₀_unif η hη
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy ↦ ?_⟩
      have h2 : |F₂ y - F₂ x| ≤ η := by
        have hdist : dist x y < δ₁ := by
          rw [Real.dist_eq, abs_sub_comm]; exact hxy.trans_le (min_le_left _ _)
        have h1 := hunif1 x (hE_sub_K₀ hx) y (hE_sub_K₀ hy) hdist
        rw [Real.dist_eq, abs_sub_comm] at h1
        exact h1.le
      have h1 : |F₁ y - F₁ x - F₂ x * (y - x)| ≤ η * |y - x| :=
        hunif2 x (hE_sub_K₀ hx) y (hxy.le.trans (min_le_right _ _))
      have h0 : |F₀ y - F₀ x - F₁ x * (y - x) - (1 / 2) * F₂ x * (y - x) ^ 2| ≤
          η * |y - x| ^ 2 := by
        have hint1 : IntervalIntegrable F₁ volume x y := hF₁_cont.intervalIntegrable x y
        have hint2 : IntervalIntegrable (fun t ↦ F₁ x + F₂ x * (t - x)) volume x y :=
          (by fun_prop : Continuous fun t ↦ F₁ x + F₂ x * (t - x)).intervalIntegrable x y
        have hftc1 : ∫ t in x..y, F₁ t = F₀ y - F₀ x :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ (hf t).hasDerivAt) hint1
        have hftc2 : ∫ t in x..y, (F₁ x + F₂ x * (t - x)) =
            F₁ x * (y - x) + (1 / 2) * F₂ x * (y - x) ^ 2 := by
          have hd : ∀ t ∈ Set.uIcc x y,
              HasDerivAt (fun z ↦ F₁ x * (z - x) + (1 / 2) * F₂ x * (z - x) ^ 2)
                (F₁ x + F₂ x * (t - x)) t := by
            intro t _
            have hlin := (hasDerivAt_id' t).sub_const x
            convert (hlin.const_mul (F₁ x)).add ((hlin.pow 2).const_mul ((1 / 2) * F₂ x)) using 1
            ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
          ring
        have hdiff_int : F₀ y - F₀ x - F₁ x * (y - x) - (1 / 2) * F₂ x * (y - x) ^ 2 =
            ∫ t in x..y, (F₁ t - (F₁ x + F₂ x * (t - x))) := by
          rw [intervalIntegral.integral_sub hint1 hint2, hftc1, hftc2]
          ring
        rw [hdiff_int]
        have hbound : ∀ t ∈ Set.uIoc x y,
            ‖F₁ t - (F₁ x + F₂ x * (t - x))‖ ≤ η * |y - x| := by
          intro t ht
          have htx : |t - x| ≤ |y - x| := by
            rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rw [abs_le] <;> constructor <;> linarith [le_abs_self (y - x), neg_abs_le (y - x)]
          have hty : |F₁ t - F₁ x - F₂ x * (t - x)| ≤ η * |t - x| :=
            hunif2 x (hE_sub_K₀ hx) t ((htx.trans hxy.le).trans (min_le_right _ _))
          rw [Real.norm_eq_abs, show F₁ t - (F₁ x + F₂ x * (t - x)) =
            F₁ t - F₁ x - F₂ x * (t - x) by ring]
          exact hty.trans (mul_le_mul_of_nonneg_left htx hη.le)
        calc |∫ t in x..y, (F₁ t - (F₁ x + F₂ x * (t - x)))|
            = ‖∫ t in x..y, (F₁ t - (F₁ x + F₂ x * (t - x)))‖ := Real.norm_eq_abs _ |>.symm
          _ ≤ (η * |y - x|) * |y - x| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbound
          _ = η * |y - x| ^ 2 := by ring
      exact ⟨h2, h1, h0⟩
    obtain ⟨u, hu_cd, hu_eq⟩ := exists_contDiff_two_eqOn_compact hE_compact hEne F₀ F₁ F₂ hW
    exact ⟨u, E, hu_cd, hE_sub_K₀.trans hK₀_sub, hE_compact, hE_perf, hE_vol, hE_diff, hu_eq⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hEne
    refine ⟨fun _ ↦ 0, ∅, contDiff_const, Set.empty_subset _, isCompact_empty,
      by simp, ?_, by simp, by simp⟩
    simpa [hEne] using hE_vol

/-- **$C^2$-Lusin approximation for $C^{1,1}_{\mathrm{loc}}$ functions on bounded open intervals**:
if `a < b`, `f : ℝ → ℝ` is differentiable on `Set.Ioo a b` with `LocallyLipschitzOn (Set.Ioo a b)
(deriv f)`, and `ε > 0`, then there exist `u : ℝ → ℝ` with `ContDiff ℝ 2 u` and a compact set
`E ⊆ Set.Ioo a b` without isolated points such that
`MeasureTheory.volume (Set.Ioo a b \ E) < ENNReal.ofReal ε`, `deriv f` is differentiable at every
`x ∈ E`, and `(u, deriv u, deriv^[2] u)` agrees with `(f, deriv f, deriv (deriv f))` on `E`. -/
theorem exists_contDiff_two_lusin_of_locally_lipschitz_deriv {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf' : LocallyLipschitzOn (Set.Ioo a b) (deriv f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ℝ) (E : Set ℝ),
      ContDiff ℝ 2 u ∧ E ⊆ Set.Ioo a b ∧ IsCompact E ∧
      (∀ x ∈ E, ∀ r > 0, ∃ y ∈ E, y ≠ x ∧ |y - x| < r) ∧
      MeasureTheory.volume (Set.Ioo a b \ E) < ENNReal.ofReal ε ∧
      (∀ x ∈ E, HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
      (∀ x ∈ E, u x = f x ∧ deriv u x = deriv f x ∧ deriv^[2] u x = deriv (deriv f) x) := by
  set δ : ℝ := min (ε / 4) ((b - a) / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  set α : ℝ := a + δ
  set β : ℝ := b - δ
  have haα : a < α := lt_add_of_pos_right a hδ_pos
  have hαβ : α < β := by dsimp [α, β]; linarith [min_le_right (ε / 4) ((b - a) / 4)]
  have hβb : β < b := sub_lt_self b hδ_pos
  have hsub_Icc : Set.Icc α β ⊆ Set.Ioo a b := fun x hx ↦ ⟨haα.trans_le hx.1, hx.2.trans_lt hβb⟩
  obtain ⟨K, hK_Icc⟩ := (hf'.mono hsub_Icc).exists_lipschitzOnWith_of_compact isCompact_Icc
  let clampFn : ℝ → ℝ := fun x ↦ max α (min β x)
  have hclamp_mem : ∀ x, clampFn x ∈ Set.Icc α β := fun x ↦
    ⟨le_max_left _ _, max_le hαβ.le (min_le_left _ _)⟩
  have hclamp_lip : LipschitzWith 1 clampFn := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [clampFn, NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total β x with hx | hx <;> rcases le_total β y with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy] <;>
      rcases le_total α x with hx' | hx' <;> rcases le_total α y with hy' | hy' <;>
      simp only [max_eq_left, max_eq_right, hx', hy', hαβ.le] <;>
      rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  let g₁ : ℝ → ℝ := fun x ↦ deriv f (clampFn x)
  have hg₁_lip : LipschitzWith K g₁ := fun x y ↦
    (hK_Icc (hclamp_mem x) (hclamp_mem y)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hclamp_lip x y) (bot_le : (0 : ℝ≥0∞) ≤ K))
  have hg₁_cont : Continuous g₁ := hg₁_lip.continuous
  let F₁ : ℝ → ℝ := fun x ↦ f α + ∫ t in α..x, g₁ t
  have hF₁_deriv : ∀ x, HasDerivAt F₁ (g₁ x) x := fun x ↦ by
    simpa [F₁] using (intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable α x)
      hg₁_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg₁_cont.continuousAt).const_add (f α)
  have hF₁_diff : Differentiable ℝ F₁ := fun x ↦ (hF₁_deriv x).differentiableAt
  have hF₁_deriv_eq : deriv F₁ = g₁ := funext fun x ↦ (hF₁_deriv x).deriv
  have hF₁_eq_f : Set.EqOn F₁ f (Set.Icc α β) := by
    intro x hx
    have hf_deriv_Icc : ∀ t ∈ Set.uIcc α x, HasDerivAt f (g₁ t) t := by
      intro t ht
      rw [Set.uIcc_of_le hx.1] at ht
      have ht_Icc : t ∈ Set.Icc α β := ⟨ht.1, ht.2.trans hx.2⟩
      have hclampt : clampFn t = t := by
        dsimp [clampFn]; rw [min_eq_right ht_Icc.2, max_eq_right ht_Icc.1]
      rw [show g₁ t = deriv f t by dsimp [g₁]; rw [hclampt]]
      exact ((hf t (hsub_Icc ht_Icc)).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub_Icc ht_Icc))).hasDerivAt
    have hint : IntervalIntegrable g₁ volume α x := hg₁_cont.intervalIntegrable α x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv_Icc hint
    dsimp [F₁]; linarith
  obtain ⟨u, E, hu_cd, hE_sub, hE_compact, hE_perf, hE_vol, hE_diff, hu_eq⟩ :=
    exists_contDiff_two_lusin_of_lipschitz_deriv α β hF₁_diff
      (hF₁_deriv_eq ▸ hg₁_lip) (half_pos hε)
  refine ⟨u, E, hu_cd, hE_sub.trans (Set.Ioo_subset_Ioo haα.le hβb.le), hE_compact, hE_perf, ?_,
    ?_, ?_⟩
  · have hcov : Set.Ioo a b \ E ⊆ (Set.Ioc a α ∪ Set.Ico β b) ∪ (Set.Ioo α β \ E) := by
      intro x ⟨hxab, hxE⟩
      by_cases h1 : x ≤ α
      · exact Or.inl (Or.inl ⟨hxab.1, h1⟩)
      · by_cases h2 : β ≤ x
        · exact Or.inl (Or.inr ⟨h2, hxab.2⟩)
        · exact Or.inr ⟨⟨lt_of_not_ge h1, lt_of_not_ge h2⟩, hxE⟩
    have hsum : volume (Set.Ioo a b \ E) ≤
        (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) + volume (Set.Ioo α β \ E) := by
      calc volume (Set.Ioo a b \ E)
          ≤ volume ((Set.Ioc a α ∪ Set.Ico β b) ∪ (Set.Ioo α β \ E)) := measure_mono hcov
        _ ≤ volume (Set.Ioc a α ∪ Set.Ico β b) + volume (Set.Ioo α β \ E) :=
            measure_union_le _ _
        _ ≤ (volume (Set.Ioc a α) + volume (Set.Ico β b)) + volume (Set.Ioo α β \ E) := by
            gcongr; exact measure_union_le _ _
        _ ≤ (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) + volume (Set.Ioo α β \ E) := by
            rw [Real.volume_Ioc, Real.volume_Ico]
            gcongr
            · dsimp [α]; linarith [min_le_left (ε / 4) ((b - a) / 4)]
            · dsimp [β]; linarith [min_le_left (ε / 4) ((b - a) / 4)]
    have hfin : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) ≠ ⊤ := by simp [ENNReal.add_eq_top]
    have hsum_eq : (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) + ENNReal.ofReal (ε / 2) =
        ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    exact hsum.trans_lt ((ENNReal.add_lt_add_left hfin hE_vol).trans_eq hsum_eq)
  · intro x hx
    have hxIoo : x ∈ Set.Ioo α β := hE_sub hx
    have hev : deriv F₁ =ᶠ[nhds x] deriv f := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
      rw [hF₁_deriv_eq]
      dsimp [g₁, clampFn]
      rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
    have h1 := (hE_diff x hx).congr_of_eventuallyEq hev.symm
    rwa [hev.deriv.eq_of_nhds] at h1
  · intro x hx
    have hxIoo : x ∈ Set.Ioo α β := hE_sub hx
    obtain ⟨h0, h1, h2⟩ := hu_eq x hx
    have hev0 : F₁ =ᶠ[nhds x] f :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo)
        fun y hy ↦ hF₁_eq_f (Set.Ioo_subset_Icc_self hy)
    have hev1 : deriv F₁ =ᶠ[nhds x] deriv f := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
      rw [hF₁_deriv_eq]
      dsimp [g₁, clampFn]
      rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
    exact ⟨h0.trans hev0.eq_of_nhds, h1.trans hev1.eq_of_nhds, h2.trans hev1.deriv.eq_of_nhds⟩

end C11ToC2

end Real
