module

public import PaperLib.Probability.KacRiceOneDim.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# One-Dimensional Level-Crossing Stabilization and `C¹` Bulinskaya Lemma

Reusable foundations in Lean with standard axioms for one-dimensional level-crossing, upcrossing,
and downcrossing counts on compact intervals, together with Bulinskaya's non-tangential crossing
lemma under `C¹` sample-path regularity:
1. **Dyadic level crossings, upcrossings, and downcrossings**: discrete level-`u` crossing counts
   `dyadicLevelCrossings`, `dyadicUpcrossings`, and `dyadicDowncrossings` on `[a, b]`, their
   additive decomposition and sign-reversal symmetry, monotonicity in the dyadic mesh level `p`
   when grid points avoid `u`, finiteness and strict-derivative partition of non-tangential level
   sets, left-endpoint `Ioc` versus `Icc` cardinality invariance when `f a ≠ u`, upper bounds,
   eventual stabilization to `Set.ncard`, and concrete linear and tangential-parabola witnesses.
2. **`C¹` Bulinskaya's lemma at an arbitrary level `u`**: countable-set level avoidance
   (`ae_ne_level_countable`) and Bulinskaya's 1961 dyadic covering theorem
   (`ae_no_tangential_crossing_Icc`), showing that a process with `C¹` sample paths on an open
   neighborhood of `[a, b]` and univariate Gaussian marginals on `[a, b]` whose variances are
   uniformly bounded below by `c > 0` almost surely has no tangential level crossings on `[a, b]`,
   without requiring `C²` paths or finite derivative variance. We deduce almost-everywhere
   measurability of the exact level-crossing, upcrossing, and downcrossing counts, and exhibit a
   nontrivial `C¹` (non-`C²`) Gaussian process witness.

## Main declarations

- `Real`: `dyadicLevelCrossings`, `dyadicLevelCrossings_def`,
  `dyadicLevelCrossings_eq_dyadicSignChanges_sub`, `dyadicUpcrossings`, `dyadicUpcrossings_def`,
  `dyadicUpcrossings_zero`, `dyadicDowncrossings`, `dyadicDowncrossings_def`,
  `dyadicDowncrossings_zero`, `dyadicLevelCrossings_eq_add`,
  `dyadicDowncrossings_eq_dyadicUpcrossings_neg`, `dyadicUpcrossings_mono_step`,
  `dyadicUpcrossings_mono`, `dyadicDowncrossings_mono`, `dyadicLevelCrossings_mono`,
  `finite_levelSet_of_no_tangential`, `ncard_levelSet_eq_upcrossing_add_downcrossing`,
  `ncard_levelSet_Ioc_eq_Icc`, `ncard_upcrossing_Ioc_eq_Icc`, `ncard_downcrossing_Ioc_eq_Icc`,
  `dyadicUpcrossings_le_ncard`, `dyadicDowncrossings_le_ncard`, `dyadicLevelCrossings_le_ncard`,
  `eventually_dyadicLevelCrossings_eq_ncard`, `eventually_dyadicUpcrossings_eq_ncard`,
  `eventually_dyadicDowncrossings_eq_ncard`, `exists_dyadicUpcrossings_eq_ncard_linear_witness`,
  `not_ncard_levelSet_eq_upcrossing_add_downcrossing_sq_witness`
- `ProbabilityTheory`: `ae_ne_level_countable`, `ae_no_tangential_crossing_Icc`,
  `ae_no_tangential_and_ne_level_countable_Icc`, `aemeasurable_dyadicUpcrossings`,
  `aemeasurable_dyadicDowncrossings`, `aemeasurable_dyadicLevelCrossings`,
  `aemeasurable_ncard_upcrossing_Icc`, `aemeasurable_ncard_downcrossing_Icc`,
  `aemeasurable_ncard_levelSet_Icc`, `exists_isGaussianProcess_c1_no_tangential_crossing_witness`

## References

* Shivang Rawat, Flaviano Morone, David J. Heeger, Stefano Martiniani, *Exact Variance and Fano
  Factor for Arbitrary Level Crossings in Stationary Gaussian Processes*, arXiv:2605.25278
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

/-! ### Deterministic Dyadic Level Crossings, Upcrossings, and Downcrossings -/

namespace Real

private lemma sum_range_two_mul_nat (n : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.range (2 * n), g k = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

/-- Number of strict level-`u` crossings of `f` across adjacent dyadic grid intervals at level `p`
on `[a, b]`. -/
def dyadicLevelCrossings (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ p),
    if (f (dyadicGridPoint a b p k) - u) * (f (dyadicGridPoint a b p (k + 1)) - u) < 0 then 1 else 0

/-- Unfolding equation for `dyadicLevelCrossings`. -/
theorem dyadicLevelCrossings_def (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    dyadicLevelCrossings a b p u f = ∑ k ∈ Finset.range (2 ^ p),
      if (f (dyadicGridPoint a b p k) - u) * (f (dyadicGridPoint a b p (k + 1)) - u) < 0 then 1
      else 0 := rfl

/-- `dyadicLevelCrossings` at level `u` coincides with `dyadicSignChanges` of `t ↦ f t - u`. -/
@[simp, grind =]
theorem dyadicLevelCrossings_eq_dyadicSignChanges_sub (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    dyadicLevelCrossings a b p u f = dyadicSignChanges a b p (fun t ↦ f t - u) := by
  rw [dyadicLevelCrossings_def, dyadicSignChanges_def]

/-- Number of strict dyadic upcrossings of level `u` by `f` across adjacent dyadic grid intervals
at level `p` on `[a, b]`. -/
def dyadicUpcrossings (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ p),
    if f (dyadicGridPoint a b p k) < u ∧ u < f (dyadicGridPoint a b p (k + 1)) then 1 else 0

/-- Unfolding equation for `dyadicUpcrossings`. -/
theorem dyadicUpcrossings_def (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    dyadicUpcrossings a b p u f = ∑ k ∈ Finset.range (2 ^ p),
      if f (dyadicGridPoint a b p k) < u ∧ u < f (dyadicGridPoint a b p (k + 1)) then 1 else 0 :=
  rfl

/-- At dyadic level `0`, `dyadicUpcrossings` tests whether `f a < u ∧ u < f b`. -/
@[simp, grind =]
theorem dyadicUpcrossings_zero (a b : ℝ) (u : ℝ) (f : ℝ → ℝ) :
    dyadicUpcrossings a b 0 u f = if f a < u ∧ u < f b then 1 else 0 := by
  simp only [dyadicUpcrossings_def, pow_zero, Finset.range_one, Finset.sum_singleton,
    dyadicGridPoint_zero]
  rw [show (0 : ℕ) + 1 = 2 ^ 0 from rfl, dyadicGridPoint_pow_two]

/-- Number of strict dyadic downcrossings of level `u` by `f` across adjacent dyadic grid intervals
at level `p` on `[a, b]`. -/
def dyadicDowncrossings (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ p),
    if u < f (dyadicGridPoint a b p k) ∧ f (dyadicGridPoint a b p (k + 1)) < u then 1 else 0

/-- Unfolding equation for `dyadicDowncrossings`. -/
theorem dyadicDowncrossings_def (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    dyadicDowncrossings a b p u f = ∑ k ∈ Finset.range (2 ^ p),
      if u < f (dyadicGridPoint a b p k) ∧ f (dyadicGridPoint a b p (k + 1)) < u then 1 else 0 :=
  rfl

/-- At dyadic level `0`, `dyadicDowncrossings` tests whether `u < f a ∧ f b < u`. -/
@[simp, grind =]
theorem dyadicDowncrossings_zero (a b : ℝ) (u : ℝ) (f : ℝ → ℝ) :
    dyadicDowncrossings a b 0 u f = if u < f a ∧ f b < u then 1 else 0 := by
  simp only [dyadicDowncrossings_def, pow_zero, Finset.range_one, Finset.sum_singleton,
    dyadicGridPoint_zero]
  rw [show (0 : ℕ) + 1 = 2 ^ 0 from rfl, dyadicGridPoint_pow_two]

/-- Every strict dyadic level crossing splits uniquely into either an upcrossing or a
downcrossing. -/
theorem dyadicLevelCrossings_eq_add (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    dyadicLevelCrossings a b p u f =
      dyadicUpcrossings a b p u f + dyadicDowncrossings a b p u f := by
  rw [dyadicLevelCrossings_def, dyadicUpcrossings_def, dyadicDowncrossings_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set x := f (dyadicGridPoint a b p k); set y := f (dyadicGridPoint a b p (k + 1))
  have hiff : (x - u) * (y - u) < 0 ↔ (x < u ∧ u < y) ∨ (u < x ∧ y < u) := by
    rw [mul_neg_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨sub_pos.1 h1, sub_neg.1 h2⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨sub_neg.1 h1, sub_pos.1 h2⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨sub_neg.2 h1, sub_pos.2 h2⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨sub_pos.2 h1, sub_neg.2 h2⟩)⟩
  by_cases hup : x < u ∧ u < y
  · simp [hup, show ¬ (u < x ∧ y < u) from fun h ↦ lt_asymm hup.1 h.1, hiff.2 (Or.inl hup)]
  · by_cases hdn : u < x ∧ y < u
    · simp [hup, hdn, hiff.2 (Or.inr hdn)]
    · simp [hup, hdn, show ¬ ((x - u) * (y - u) < 0) from fun h ↦ (hiff.1 h).elim hup hdn]

/-- Dyadic downcrossings of `f` at level `u` equal dyadic upcrossings of `-f` at level `-u`. -/
theorem dyadicDowncrossings_eq_dyadicUpcrossings_neg (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    dyadicDowncrossings a b p u f = dyadicUpcrossings a b p (-u) (fun t ↦ -f t) := by
  rw [dyadicDowncrossings_def, dyadicUpcrossings_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [neg_lt_neg_iff]

/-- One-step monotonicity of `dyadicUpcrossings` from level `p` to `p + 1` when level-`(p + 1)`
dyadic grid points avoid `u`. -/
theorem dyadicUpcrossings_mono_step (a b : ℝ) (p : ℕ) (u : ℝ) (f : ℝ → ℝ)
    (hgrid : ∀ k ≤ 2 ^ (p + 1), f (dyadicGridPoint a b (p + 1) k) ≠ u) :
    dyadicUpcrossings a b p u f ≤ dyadicUpcrossings a b (p + 1) u f := by
  rw [dyadicUpcrossings_def, dyadicUpcrossings_def, pow_succ', sum_range_two_mul_nat]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < 2 ^ p := Finset.mem_range.1 hk
  have hmid : f (dyadicGridPoint a b (p + 1) (2 * k + 1)) ≠ u := hgrid _ (by omega)
  rw [← dyadicGridPoint_succ_two_mul a b p k, show 2 * k + 1 + 1 = 2 * (k + 1) from by omega,
    dyadicGridPoint_succ_two_mul a b p (k + 1)]
  set x₀ := f (dyadicGridPoint a b (p + 1) (2 * k))
  set x₁ := f (dyadicGridPoint a b (p + 1) (2 * k + 1))
  set x₂ := f (dyadicGridPoint a b p (k + 1))
  by_cases h02 : x₀ < u ∧ u < x₂
  · simp only [h02, and_self, ↓reduceIte]
    rcases lt_or_gt_of_ne hmid with hlt | hgt
    · have h12 : x₁ < u ∧ u < x₂ := ⟨hlt, h02.2⟩
      simp only [h12, and_self, ↓reduceIte]; omega
    · have h01 : x₀ < u ∧ u < x₁ := ⟨h02.1, hgt⟩
      simp only [h01, and_self, ↓reduceIte]; omega
  · simp only [h02, ↓reduceIte, Nat.zero_le]

/-- Monotonicity of `p ↦ dyadicUpcrossings a b p u f` when no dyadic grid point hits `u`. -/
theorem dyadicUpcrossings_mono (a b : ℝ) (u : ℝ) (f : ℝ → ℝ)
    (hgrid : ∀ q k, k ≤ 2 ^ q → f (dyadicGridPoint a b q k) ≠ u) :
    Monotone fun p ↦ dyadicUpcrossings a b p u f :=
  monotone_nat_of_le_succ fun p ↦
    dyadicUpcrossings_mono_step a b p u f fun k hk ↦ hgrid (p + 1) k hk

/-- Monotonicity of `p ↦ dyadicDowncrossings a b p u f` when no dyadic grid point hits `u`. -/
theorem dyadicDowncrossings_mono (a b : ℝ) (u : ℝ) (f : ℝ → ℝ)
    (hgrid : ∀ q k, k ≤ 2 ^ q → f (dyadicGridPoint a b q k) ≠ u) :
    Monotone fun p ↦ dyadicDowncrossings a b p u f := by
  simp_rw [dyadicDowncrossings_eq_dyadicUpcrossings_neg]
  exact dyadicUpcrossings_mono a b (-u) (fun t ↦ -f t) fun q k hk h ↦ hgrid q k hk (neg_inj.1 h)

/-- Monotonicity of `p ↦ dyadicLevelCrossings a b p u f` when no dyadic grid point hits `u`. -/
theorem dyadicLevelCrossings_mono (a b : ℝ) (u : ℝ) (f : ℝ → ℝ)
    (hgrid : ∀ q k, k ≤ 2 ^ q → f (dyadicGridPoint a b q k) ≠ u) :
    Monotone fun p ↦ dyadicLevelCrossings a b p u f := by
  simp_rw [dyadicLevelCrossings_eq_add]
  exact (dyadicUpcrossings_mono a b u f hgrid).add (dyadicDowncrossings_mono a b u f hgrid)

/-- If `f` is continuous on `[a, b]` and has no tangential level-`u` crossings
(`f t = u → deriv f t ≠ 0`), then its level-`u` set, strict upcrossing set, and strict
downcrossing set on `[a, b]` are all finite. -/
theorem finite_levelSet_of_no_tangential {a b u : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0) :
    {t ∈ Set.Icc a b | f t = u}.Finite ∧
      {t ∈ Set.Icc a b | f t = u ∧ 0 < deriv f t}.Finite ∧
      {t ∈ Set.Icc a b | f t = u ∧ deriv f t < 0}.Finite := by
  have hfin_sub : {t ∈ Set.Icc a b | f t - u = 0}.Finite :=
    finite_zeroSet_of_no_double_zero (f := fun t ↦ f t - u) (hf_cont.sub continuousOn_const)
      fun t ht hsub ↦ by rw [deriv_sub_const]; exact hf_ndz t ht (sub_eq_zero.1 hsub)
  have hfin : {t ∈ Set.Icc a b | f t = u}.Finite := by
    convert hfin_sub using 1; ext t; simp [sub_eq_zero]
  exact ⟨hfin, hfin.subset fun _ h ↦ ⟨h.1, h.2.1⟩, hfin.subset fun _ h ↦ ⟨h.1, h.2.1⟩⟩

/-- For a continuous function on `[a, b]` without tangential crossings of `u`, the cardinality of
the level-`u` set equals the sum of the strict upcrossing and downcrossing cardinalities. -/
theorem ncard_levelSet_eq_upcrossing_add_downcrossing {a b u : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0) :
    Set.ncard {t ∈ Set.Icc a b | f t = u} =
      Set.ncard {t ∈ Set.Icc a b | f t = u ∧ 0 < deriv f t} +
        Set.ncard {t ∈ Set.Icc a b | f t = u ∧ deriv f t < 0} := by
  obtain ⟨_, hfin_up, hfin_dn⟩ := finite_levelSet_of_no_tangential hf_cont hf_ndz
  have hunion : {t ∈ Set.Icc a b | f t = u} =
      {t ∈ Set.Icc a b | f t = u ∧ 0 < deriv f t} ∪
        {t ∈ Set.Icc a b | f t = u ∧ deriv f t < 0} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun ⟨ht, hft⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h2 ↦ ⟨h2.1, h2.2.1⟩)⟩
    exact (lt_or_gt_of_ne (hf_ndz t ht hft)).elim (fun hn ↦ Or.inr ⟨ht, hft, hn⟩)
      (fun hp ↦ Or.inl ⟨ht, hft, hp⟩)
  have hdisj : Disjoint {t ∈ Set.Icc a b | f t = u ∧ 0 < deriv f t}
      {t ∈ Set.Icc a b | f t = u ∧ deriv f t < 0} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1.2.2 h2.2.2
  rw [hunion, Set.ncard_union_eq hdisj hfin_up hfin_dn]

private lemma levelSet_pred_Ioc_eq_Icc {a u : ℝ} (b : ℝ) {f : ℝ → ℝ} (P : ℝ → Prop)
    (hfa : f a ≠ u) :
    {t ∈ Set.Ioc a b | f t = u ∧ P t} = {t ∈ Set.Icc a b | f t = u ∧ P t} := by
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1.le, h2⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, hft, hP⟩ ↦ ⟨⟨lt_of_le_of_ne h1 fun heq ↦ hfa (heq ▸ hft), h2⟩, hft, hP⟩⟩

/-- When `f a ≠ u`, the level-`u` cardinality on `(a, b]` equals that on `[a, b]`. -/
theorem ncard_levelSet_Ioc_eq_Icc {a b u : ℝ} {f : ℝ → ℝ} (hfa : f a ≠ u) :
    Set.ncard {t ∈ Set.Ioc a b | f t = u} = Set.ncard {t ∈ Set.Icc a b | f t = u} := by
  have heq := levelSet_pred_Ioc_eq_Icc b (fun _ ↦ True) hfa
  simp only [and_true] at heq; rw [heq]

/-- When `f a ≠ u`, the strict upcrossing cardinality on `(a, b]` equals that on `[a, b]`. -/
theorem ncard_upcrossing_Ioc_eq_Icc {a b u : ℝ} {f : ℝ → ℝ} (hfa : f a ≠ u) :
    Set.ncard {t ∈ Set.Ioc a b | f t = u ∧ 0 < deriv f t} =
      Set.ncard {t ∈ Set.Icc a b | f t = u ∧ 0 < deriv f t} := by
  rw [levelSet_pred_Ioc_eq_Icc b (fun t ↦ 0 < deriv f t) hfa]

/-- When `f a ≠ u`, the strict downcrossing cardinality on `(a, b]` equals that on `[a, b]`. -/
theorem ncard_downcrossing_Ioc_eq_Icc {a b u : ℝ} {f : ℝ → ℝ} (hfa : f a ≠ u) :
    Set.ncard {t ∈ Set.Ioc a b | f t = u ∧ deriv f t < 0} =
      Set.ncard {t ∈ Set.Icc a b | f t = u ∧ deriv f t < 0} := by
  rw [levelSet_pred_Ioc_eq_Icc b (fun t ↦ deriv f t < 0) hfa]

/-- On a nontrivial compact interval `[a, b]` (`a < b`), if `f` is continuous and has no
tangential level-`u` crossings, every dyadic upcrossing subinterval contains a distinct strict
upcrossing point `f z = u ∧ 0 < deriv f z`, so `dyadicUpcrossings` is bounded above by the strict
upcrossing cardinality. -/
theorem dyadicUpcrossings_le_ncard {a b u : ℝ} (hab : a < b) (p : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0) :
    dyadicUpcrossings a b p u f ≤
      Set.ncard {t ∈ Set.Icc a b | f t = u ∧ 0 < deriv f t} := by
  classical
  obtain ⟨_, hfin_up, _⟩ := finite_levelSet_of_no_tangential hf_cont hf_ndz
  let S : Finset ℕ := (Finset.range (2 ^ p)).filter fun k ↦
    f (dyadicGridPoint a b p k) < u ∧ u < f (dyadicGridPoint a b p (k + 1))
  have hcard : dyadicUpcrossings a b p u f = S.card := by
    rw [dyadicUpcrossings_def, Finset.card_filter]
  rw [hcard]
  have hex : ∀ k ∈ S, ∃ z ∈ Set.Ioo (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1)),
      z ∈ Set.Icc a b ∧ f z = u ∧ 0 < deriv f z := fun k hk ↦ by
    have hk_lt : k < 2 ^ p := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    obtain ⟨hfk_lt, hfk1_gt⟩ := (Finset.mem_filter.1 hk).2
    let t₀ := dyadicGridPoint a b p k
    let t₁ := dyadicGridPoint a b p (k + 1)
    have hlt : t₀ < t₁ := dyadicGridPoint_strictMono hab p (Nat.lt_succ_self k)
    have hsub : Set.Icc t₀ t₁ ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (dyadicGridPoint_mem_Icc hab.le p (by omega)).2
    have hcont_sub : ContinuousOn f (Set.Icc t₀ t₁) := hf_cont.mono hsub
    let E : Set ℝ := Set.Icc t₀ t₁ ∩ f ⁻¹' Set.Iic u
    have hE_closed : IsClosed E :=
      hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht₀_E : t₀ ∈ E := ⟨⟨le_rfl, hlt.le⟩, hfk_lt.le⟩
    have hE_ne : E.Nonempty := ⟨t₀, ht₀_E⟩
    have hE_bdd : BddAbove E := ⟨t₁, fun _ hx ↦ hx.1.2⟩
    let z := sSup E
    have hz_E : z ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
    have hz_icc : z ∈ Set.Icc t₀ t₁ := hz_E.1
    have hfz_le : f z ≤ u := hz_E.2
    have hz_lt_t₁ : z < t₁ := lt_of_le_of_ne hz_icc.2 fun heq ↦
      not_lt_of_ge hfz_le (heq.symm ▸ hfk1_gt)
    have hgt_right : ∀ t ∈ Set.Ioo z t₁, u < f t := fun t ht ↦ by
      by_contra hnot
      have ht_E : t ∈ E := ⟨⟨hz_icc.1.trans ht.1.le, ht.2.le⟩, le_of_not_gt hnot⟩
      exact not_le_of_gt ht.1 (le_csSup hE_bdd ht_E)
    have hfz_eq : f z = u := by
      refine le_antisymm hfz_le (le_of_not_gt fun hfz_lt ↦ ?_)
      have hev := (hcont_sub z hz_icc).eventually (Iio_mem_nhds hfz_lt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let w := min ((z + t₁) / 2) (z + δ / 2)
      have hw_gt_z : z < w := lt_min (by linarith) (by linarith)
      have hw_lt_t₁ : w < t₁ := (min_le_left _ _).trans_lt (by linarith)
      have hw_dist : dist w z < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hw_gt_z)]
        exact lt_of_le_of_lt (by linarith [min_le_right ((z + t₁) / 2) (z + δ / 2)])
          (half_lt_self hδ_pos)
      have hw_lt_u : f w < u := hδ hw_dist ⟨hz_icc.1.trans hw_gt_z.le, hw_lt_t₁.le⟩
      exact lt_asymm hw_lt_u (hgt_right w ⟨hw_gt_z, hw_lt_t₁⟩)
    have ht₀_lt_z : t₀ < z := lt_of_le_of_ne hz_icc.1 fun heq ↦
      (ne_of_lt hfk_lt) (by change f t₀ = u; rw [heq, hfz_eq])
    have hz_ab : z ∈ Set.Icc a b := hsub hz_icc
    have hd_ne : deriv f z ≠ 0 := hf_ndz z hz_ab hfz_eq
    have hdiff_z : DifferentiableAt ℝ f z := by
      by_contra hnot; exact hd_ne (deriv_zero_of_not_differentiableAt hnot)
    have hslope_lim : Tendsto (fun t ↦ (f t - f z) / (t - z)) (𝓝[>] z) (𝓝 (deriv f z)) :=
      ((hasDerivAt_iff_tendsto_slope.1 hdiff_z.hasDerivAt).mono_left
        (nhdsWithin_mono z fun _ ht ↦ ne_of_gt ht)).congr fun _ ↦ by simp [slope_def_field]
    have hslope_pos : ∀ᶠ t in 𝓝[>] z, 0 ≤ (f t - f z) / (t - z) := by
      filter_upwards [Ioo_mem_nhdsGT hz_lt_t₁] with t ht
      exact (div_pos (by linarith [hgt_right t ht, hfz_eq]) (sub_pos.2 ht.1)).le
    have hd_nonneg : 0 ≤ deriv f z := ge_of_tendsto hslope_lim hslope_pos
    exact ⟨z, ⟨ht₀_lt_z, hz_lt_t₁⟩, hz_ab, hfz_eq, lt_of_le_of_ne hd_nonneg hd_ne.symm⟩
  choose z hz_ioo hz_ab hfz hdz using fun k (hk : k ∈ S) ↦ hex k hk
  have hinj : ∀ k₁ (hk₁ : k₁ ∈ S) k₂ (hk₂ : k₂ ∈ S), z k₁ hk₁ = z k₂ hk₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq; by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · linarith [(dyadicGridPoint_strictMono hab p).monotone h12,
        (hz_ioo k₁ hk₁).2, (hz_ioo k₂ hk₂).1, heq]
    · linarith [(dyadicGridPoint_strictMono hab p).monotone h21,
        (hz_ioo k₂ hk₂).2, (hz_ioo k₁ hk₁).1, heq]
  rw [Set.ncard_eq_toFinset_card _ hfin_up]
  calc S.card = (S.attach.image fun k ↦ z k.val k.property).card := by
        rw [Finset.card_image_of_injective _ (fun x y hxy ↦
          Subtype.ext (hinj x.val x.property y.val y.property hxy)), Finset.card_attach]
    _ ≤ hfin_up.toFinset.card := Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
        exact hfin_up.mem_toFinset.2
          ⟨hz_ab k.val k.property, hfz k.val k.property, hdz k.val k.property⟩

/-- On `[a, b]` (`a < b`), if `f` is continuous and has no tangential crossings of `u`,
`dyadicDowncrossings` is bounded above by the strict downcrossing cardinality. -/
theorem dyadicDowncrossings_le_ncard {a b u : ℝ} (hab : a < b) (p : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0) :
    dyadicDowncrossings a b p u f ≤
      Set.ncard {t ∈ Set.Icc a b | f t = u ∧ deriv f t < 0} := by
  rw [dyadicDowncrossings_eq_dyadicUpcrossings_neg]
  have hle := dyadicUpcrossings_le_ncard (u := -u) (f := fun t ↦ -f t) hab p hf_cont.neg
    fun t ht hft ↦ by rw [deriv.fun_neg]; exact neg_ne_zero.2 (hf_ndz t ht (neg_inj.1 hft))
  refine hle.trans_eq (congrArg Set.ncard ?_)
  ext t; simp only [Set.mem_ofPred_eq, deriv.fun_neg, neg_inj, Left.neg_pos_iff]

/-- On `[a, b]` (`a < b`), if `f` is continuous and has no tangential crossings of `u`,
`dyadicLevelCrossings` is bounded above by the level-`u` cardinality. -/
theorem dyadicLevelCrossings_le_ncard {a b u : ℝ} (hab : a < b) (p : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0) :
    dyadicLevelCrossings a b p u f ≤ Set.ncard {t ∈ Set.Icc a b | f t = u} := by
  rw [dyadicLevelCrossings_eq_add, ncard_levelSet_eq_upcrossing_add_downcrossing hf_cont hf_ndz]
  exact Nat.add_le_add (dyadicUpcrossings_le_ncard hab p hf_cont hf_ndz)
    (dyadicDowncrossings_le_ncard hab p hf_cont hf_ndz)

/-- Eventual stabilization of `dyadicLevelCrossings` to `Set.ncard {t ∈ [a, b] | f t = u}` when
`f` is continuous on `[a, b]` (`a < b`), has no tangential crossings of `u`, and avoids `u` at all
dyadic grid points. -/
theorem eventually_dyadicLevelCrossings_eq_ncard {a b u : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0)
    (hf_grid : ∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint a b p k) ≠ u) :
    ∃ p₀, ∀ p ≥ p₀, dyadicLevelCrossings a b p u f = Set.ncard {t ∈ Set.Icc a b | f t = u} := by
  obtain ⟨p₀, hp₀⟩ := eventually_dyadicSignChanges_eq_ncard (f := fun t ↦ f t - u) hab
    (hf_cont.sub continuousOn_const)
    (fun t ht hsub ↦ by rw [deriv_sub_const]; exact hf_ndz t ht (sub_eq_zero.1 hsub))
    (fun p k hk ↦ sub_ne_zero.2 (hf_grid p k hk))
  refine ⟨p₀, fun p hp ↦ ?_⟩
  rw [dyadicLevelCrossings_eq_dyadicSignChanges_sub, hp₀ p hp]
  congr 1; ext t; simp [sub_eq_zero]

/-- Eventual stabilization of `dyadicUpcrossings` to
`Set.ncard {t ∈ [a, b] | f t = u ∧ 0 < deriv f t}` when `f` is continuous on `[a, b]` (`a < b`),
has no tangential crossings of `u`, and avoids `u` at all dyadic grid points. -/
theorem eventually_dyadicUpcrossings_eq_ncard {a b u : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0)
    (hf_grid : ∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint a b p k) ≠ u) :
    ∃ p₀, ∀ p ≥ p₀, dyadicUpcrossings a b p u f =
      Set.ncard {t ∈ Set.Icc a b | f t = u ∧ 0 < deriv f t} := by
  obtain ⟨p₀, hp₀⟩ := eventually_dyadicLevelCrossings_eq_ncard hab hf_cont hf_ndz hf_grid
  refine ⟨p₀, fun p hp ↦ ?_⟩
  have hsum := hp₀ p hp
  rw [dyadicLevelCrossings_eq_add,
    ncard_levelSet_eq_upcrossing_add_downcrossing hf_cont hf_ndz] at hsum
  have hup := dyadicUpcrossings_le_ncard hab p hf_cont hf_ndz
  have hdn := dyadicDowncrossings_le_ncard hab p hf_cont hf_ndz
  omega

/-- Eventual stabilization of `dyadicDowncrossings` to
`Set.ncard {t ∈ [a, b] | f t = u ∧ deriv f t < 0}` when `f` is continuous on `[a, b]` (`a < b`),
has no tangential crossings of `u`, and avoids `u` at all dyadic grid points. -/
theorem eventually_dyadicDowncrossings_eq_ncard {a b u : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0)
    (hf_grid : ∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint a b p k) ≠ u) :
    ∃ p₀, ∀ p ≥ p₀, dyadicDowncrossings a b p u f =
      Set.ncard {t ∈ Set.Icc a b | f t = u ∧ deriv f t < 0} := by
  obtain ⟨p₀, hp₀⟩ := eventually_dyadicLevelCrossings_eq_ncard hab hf_cont hf_ndz hf_grid
  refine ⟨p₀, fun p hp ↦ ?_⟩
  have hsum := hp₀ p hp
  rw [dyadicLevelCrossings_eq_add,
    ncard_levelSet_eq_upcrossing_add_downcrossing hf_cont hf_ndz] at hsum
  have hup := dyadicUpcrossings_le_ncard hab p hf_cont hf_ndz
  have hdn := dyadicDowncrossings_le_ncard hab p hf_cont hf_ndz
  omega

/-! ### Deterministic Level-Crossing Witnesses -/

/-- Positive linear witness: `f x = x` at level `u = 1 / 3` on `[0, 1]` has no tangential
crossings, avoids `1 / 3` at all dyadic grid points, and satisfies `dyadicUpcrossings = 1`,
`dyadicDowncrossings = 0`, and strict upcrossing cardinality `1` at every dyadic level `p`. -/
theorem exists_dyadicUpcrossings_eq_ncard_linear_witness :
    let f : ℝ → ℝ := fun x ↦ x
    let u : ℝ := 1 / 3
    ContinuousOn f (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, f t = u → deriv f t ≠ 0) ∧
      (∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint 0 1 p k) ≠ u) ∧
      (∀ p, dyadicUpcrossings 0 1 p u f = 1 ∧
        dyadicDowncrossings 0 1 p u f = 0 ∧
        Set.ncard {t ∈ Set.Icc 0 1 | f t = u ∧ 0 < deriv f t} = 1) := by
  intro f u
  obtain ⟨_, _, hgrid_sub, _⟩ := exists_dyadicSignChanges_eq_ncard_linear_witness
  have hcont : ContinuousOn f (Set.Icc 0 1) := continuous_id.continuousOn
  have hndz : ∀ t ∈ Set.Icc 0 1, f t = u → deriv f t ≠ 0 := fun t _ _ ↦ by simp [f]
  have hgrid : ∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint 0 1 p k) ≠ u := fun p k hk h ↦
    hgrid_sub p k hk (sub_eq_zero.2 h)
  have hset : {t ∈ Set.Icc (0 : ℝ) 1 | f t = u ∧ 0 < deriv f t} = {1 / 3} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f, u, deriv_id'', zero_lt_one, and_true]
    exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨by norm_num, rfl⟩⟩
  have hncard : Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | f t = u ∧ 0 < deriv f t} = 1 := by
    rw [hset, Set.ncard_singleton]
  refine ⟨hcont, hndz, hgrid, fun p ↦ ?_⟩
  have hup0 : dyadicUpcrossings 0 1 0 u f = 1 := by
    rw [dyadicUpcrossings_zero]; simp [f, u]; norm_num
  have hup_ge : 1 ≤ dyadicUpcrossings 0 1 p u f :=
    hup0 ▸ dyadicUpcrossings_mono 0 1 u f hgrid (Nat.zero_le p)
  have hup_le : dyadicUpcrossings 0 1 p u f ≤ 1 :=
    hncard ▸ dyadicUpcrossings_le_ncard (by norm_num : (0 : ℝ) < 1) p hcont hndz
  have hdn_zero : dyadicDowncrossings 0 1 p u f = 0 := by
    rw [dyadicDowncrossings_def, Finset.sum_eq_zero]
    intro k _
    have hlt := dyadicGridPoint_strictMono (by norm_num : (0 : ℝ) < 1) p (Nat.lt_succ_self k)
    simp only [f, ite_eq_right_iff]
    intro ⟨h1, h2⟩; linarith
  exact ⟨le_antisymm hup_le hup_ge, hdn_zero, hncard⟩

/-- Sharpness witness for the no-tangential-crossing hypothesis: `f x = u + x ^ 2` on `[-1, 1]`
touches level `u` tangentially at `0`, so `dyadicUpcrossings = 0`, `dyadicDowncrossings = 0`, and
both strict crossing sets are empty while `{t ∈ [-1, 1] | f t = u}` has cardinality `1`, violating
`ncard_levelSet_eq_upcrossing_add_downcrossing`. -/
theorem not_ncard_levelSet_eq_upcrossing_add_downcrossing_sq_witness (u : ℝ) :
    let f : ℝ → ℝ := fun x ↦ u + x ^ 2
    (∀ p, dyadicUpcrossings (-1) 1 p u f = 0) ∧
      (∀ p, dyadicDowncrossings (-1) 1 p u f = 0) ∧
      Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u} = 1 ∧
      Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u ∧ 0 < deriv f t} = 0 ∧
      Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u ∧ deriv f t < 0} = 0 ∧
      Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u} ≠
        Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u ∧ 0 < deriv f t} +
          Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u ∧ deriv f t < 0} := by
  intro f
  have hf_ge : ∀ x, u ≤ f x := fun x ↦ by dsimp [f]; linarith [sq_nonneg x]
  have hup : ∀ p, dyadicUpcrossings (-1) 1 p u f = 0 := fun p ↦ by
    rw [dyadicUpcrossings_def, Finset.sum_eq_zero]; intro k _; simp [not_lt_of_ge (hf_ge _)]
  have hdn : ∀ p, dyadicDowncrossings (-1) 1 p u f = 0 := fun p ↦ by
    rw [dyadicDowncrossings_def, Finset.sum_eq_zero]; intro k _; simp [not_lt_of_ge (hf_ge _)]
  have hlev : {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u} = {0} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f, add_eq_left, sq_eq_zero_iff]
    exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨by norm_num, rfl⟩⟩
  have hderiv0 : deriv f 0 = 0 :=
    (((hasDerivAt_const (0 : ℝ) u).add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num)).deriv
  have hup_empty : {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u ∧ 0 < deriv f t} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun t ⟨_, hft, hdt⟩ ↦ by
      rw [sq_eq_zero_iff.1 (add_eq_left.1 hft), hderiv0] at hdt; exact lt_irrefl 0 hdt
  have hdn_empty : {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u ∧ deriv f t < 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun t ⟨_, hft, hdt⟩ ↦ by
      rw [sq_eq_zero_iff.1 (add_eq_left.1 hft), hderiv0] at hdt; exact lt_irrefl 0 hdt
  have hn_lev : Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u} = 1 := by
    rw [hlev, Set.ncard_singleton]
  have hn_up : Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u ∧ 0 < deriv f t} = 0 := by
    rw [hup_empty, Set.ncard_empty]
  have hn_dn : Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = u ∧ deriv f t < 0} = 0 := by
    rw [hdn_empty, Set.ncard_empty]
  exact ⟨hup, hdn, hn_lev, hn_up, hn_dn, by rw [hn_lev, hn_up, hn_dn]; decide⟩

end Real

/-! ### `C¹` Bulinskaya's Lemma at an Arbitrary Level -/

namespace ProbabilityTheory

section LevelBulinskaya

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measure_abs_sub_le_of_hasGaussianLaw
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) {c : ℝ} (hc_pos : 0 < c) (hc : c ≤ Var[X; P])
    (u r : ℝ) :
    P {ω | |X ω - u| ≤ r} ≤ ENNReal.ofReal ((√(2 * Real.pi * c))⁻¹ * (2 * r)) := by
  have hv_pos : 0 < Var[X; P] := lt_of_lt_of_le hc_pos hc
  let v : ℝ≥0 := Var[X; P].toNNReal
  have hv_coe : (v : ℝ) = Var[X; P] := Real.coe_toNNReal _ hv_pos.le
  have hv_ne : v ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hv_pos
  let μ : ℝ := ∫ ω, X ω ∂P
  let I : Set ℝ := Set.Icc (u - r) (u + r)
  have hpre : {ω | |X ω - u| ≤ r} = X ⁻¹' I := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, I, Set.mem_Icc, abs_le]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hpdf_le : ∀ x : ℝ, gaussianPDF μ v x ≤ ENNReal.ofReal (√(2 * Real.pi * c))⁻¹ := fun x ↦ by
    rw [gaussianPDF_def, gaussianPDFReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
        (by rw [hv_coe]; positivity))
    have hinv : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≤ (√(2 * Real.pi * c))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (by rw [hv_coe]; nlinarith [Real.pi_pos]))
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans (by simpa using hinv)
  calc P {ω | |X ω - u| ≤ r} = P (X ⁻¹' I) := congrArg P hpre
    _ ≤ (P.map X) I := Measure.le_map_apply hX.aemeasurable I
    _ = ∫⁻ x in I, gaussianPDF μ v x := by
        rw [hX.map_eq_gaussianReal, gaussianReal_of_var_ne_zero _ hv_ne,
          withDensity_apply _ measurableSet_Icc]
    _ ≤ ∫⁻ _ in I, ENNReal.ofReal (√(2 * Real.pi * c))⁻¹ :=
        setLIntegral_mono' measurableSet_Icc fun x _ ↦ hpdf_le x
    _ = ENNReal.ofReal ((√(2 * Real.pi * c))⁻¹ * (2 * r)) := by
        rw [setLIntegral_const, Real.volume_Icc, show u + r - (u - r) = 2 * r by ring,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **Countable-set level avoidance**: if `D : Set ℝ` is countable and each `Y t` (`t ∈ D`) has a
Gaussian law under `P` with strictly positive variance, then almost surely `Y t ω ≠ u` for all
`t ∈ D`. -/
theorem ae_ne_level_countable {Y : ℝ → Ω → ℝ} {D : Set ℝ} (u : ℝ) (hD : D.Countable)
    (hgauss : ∀ t ∈ D, HasGaussianLaw (Y t) P) (hvar : ∀ t ∈ D, 0 < Var[Y t; P]) :
    ∀ᵐ ω ∂P, ∀ t ∈ D, Y t ω ≠ u := by
  rw [ae_ball_iff hD]; intro t ht
  have hv : Var[Y t; P].toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt (hvar t ht)
  have hmap_u : (P.map (Y t)) {u} = 0 := by
    rw [(hgauss t ht).map_eq_gaussianReal, gaussianReal_of_var_ne_zero _ hv,
      withDensity_apply _ (measurableSet_singleton u), Measure.restrict_eq_zero.2 (by simp),
      lintegral_zero_measure]
  have hnull : P {ω | Y t ω = u} = 0 :=
    le_antisymm ((Measure.le_map_apply (hgauss t ht).aemeasurable {u}).trans_eq hmap_u) bot_le
  exact ae_iff.2 (by simpa [ne_eq, not_not] using hnull)

/-- **`C¹` Bulinskaya's Lemma at level `u`**: if `Y` has `C¹` sample paths on an open neighborhood
`U ⊇ [a, b]` (`a ≤ b`) and univariate Gaussian marginals on `[a, b]` whose variances are uniformly
bounded below by `c > 0`, then almost surely `Y` has no tangential crossing of `u` on `[a, b]`. -/
theorem ae_no_tangential_crossing_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {Y : ℝ → Ω → ℝ} (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (Y t) P)
    (hvar : ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ Var[Y t; P]) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc a b, Y t ω = u → deriv (Y · ω) t ≠ 0 := by
  obtain ⟨c, hc_pos, hc⟩ := hvar
  rcases hab.eq_or_lt with rfl | hab_lt
  · have ha := ae_ne_level_countable (Y := Y) (D := {a}) u (Set.countable_singleton a)
      (fun t ht ↦ hgauss t (by rw [Set.mem_singleton_iff.1 ht]; exact ⟨le_rfl, le_rfl⟩))
      (fun t ht ↦ lt_of_lt_of_le hc_pos
        (hc t (by rw [Set.mem_singleton_iff.1 ht]; exact ⟨le_rfl, le_rfl⟩)))
    refine ha.mono fun ω hω t ht hYt ↦ ?_
    rw [Set.Icc_self, Set.mem_singleton_iff] at ht
    exact False.elim (hω a rfl (ht ▸ hYt))
  let E : Set Ω := {ω | ∃ t ∈ Set.Icc a b, Y t ω = u ∧ deriv (Y · ω) t = 0}
  suffices hE_null : P E = 0 by
    rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_) hE_null; push Not at hω; exact hω
  let step : ℕ → ℕ → Set Ω := fun m q ↦ ⋃ j ∈ Finset.range (2 ^ q),
    {ω | |Y (Real.dyadicGridPoint a b q j) ω - u| ≤ (2 / (m : ℝ)) * ((b - a) / (2 ^ q : ℝ))}
  let B : ℕ → ℕ → Set Ω := fun m n ↦ ⋂ q ≥ n, toMeasurable P (step m q)
  have hstep_le : ∀ m : ℕ, 1 ≤ m → ∀ q : ℕ,
      P (step m q) ≤ ENNReal.ofReal ((√(2 * Real.pi * c))⁻¹ * (4 * (b - a) / (m : ℝ))) :=
    fun m hm q ↦ by
      let r : ℝ := (2 / (m : ℝ)) * ((b - a) / (2 ^ q : ℝ))
      calc P (step m q)
          ≤ ∑ j ∈ Finset.range (2 ^ q),
              P {ω | |Y (Real.dyadicGridPoint a b q j) ω - u| ≤ r} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ Finset.range (2 ^ q),
              ENNReal.ofReal ((√(2 * Real.pi * c))⁻¹ * (2 * r)) :=
            Finset.sum_le_sum fun j hj ↦ by
              have ht_mem := Real.dyadicGridPoint_mem_Icc hab q
                (Nat.le_of_lt (Finset.mem_range.1 hj))
              exact measure_abs_sub_le_of_hasGaussianLaw (hgauss _ ht_mem) hc_pos (hc _ ht_mem) u r
        _ = ENNReal.ofReal ((√(2 * Real.pi * c))⁻¹ * (4 * (b - a) / (m : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast (2 ^ q), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; simp only [r, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [(by positivity : (m : ℝ) ≠ 0), (by positivity : (2 ^ q : ℝ) ≠ 0)]; ring
  have hB_mono : ∀ m, Monotone (B m) := fun m n₁ n₂ hn ω hω ↦ by
    simp only [B, Set.mem_iInter] at hω ⊢
    exact fun q hq ↦ hω q (hn.trans hq)
  have hE_cover : ∀ m : ℕ, 1 ≤ m → E ⊆ ⋃ n : ℕ, B m n := fun m hm ω ⟨t, ht_icc, hYt, hdt⟩ ↦ by
    have hm_pos : (0 : ℝ) < m := by positivity
    have hcont_d : ContinuousOn (deriv (Y · ω)) (Set.Icc a b) :=
      ((hpath ω).continuousOn_deriv_of_isOpen hU le_rfl).mono hab_U
    obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont_d) (2 / (m : ℝ)) (by positivity)
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos (sub_pos.2 hab_lt))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine Set.mem_iUnion.2 ⟨n₀, Set.mem_iInter₂.2 fun q hq ↦ subset_toMeasurable P _ ?_⟩
    let h : ℝ := (b - a) / (2 ^ q : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.2 hab_lt) (by positivity)
    have hh_lt_δ : h < δ := by
      have hpow : (2 ^ n₀ : ℝ) ≤ (2 ^ q : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hq
      have hle := div_le_div_of_nonneg_left (sub_pos.2 hab_lt).le (by positivity) hpow
      have hmul := (mul_lt_mul_of_pos_left hn₀ (sub_pos.2 hab_lt)).trans_eq
        (mul_div_cancel₀ δ (sub_pos.2 hab_lt).ne')
      exact hle.trans_lt (by simpa [one_div_pow, div_eq_mul_inv] using hmul)
    have hex_j : ∃ j < 2 ^ q,
        t ∈ Set.Icc (Real.dyadicGridPoint a b q j) (Real.dyadicGridPoint a b q (j + 1)) := by
      rcases ht_icc.2.eq_or_lt with rfl | htb
      · refine ⟨2 ^ q - 1, Nat.sub_lt Nat.one_le_two_pow zero_lt_one,
          (Real.dyadicGridPoint_mem_Icc hab q (Nat.sub_le _ _)).2, ?_⟩
        rw [Nat.sub_add_cancel Nat.one_le_two_pow, Real.dyadicGridPoint_pow_two]
      · let j := Nat.floor ((t - a) / h)
        have hnonneg : 0 ≤ (t - a) / h := div_nonneg (sub_nonneg.2 ht_icc.1) hh_pos.le
        have hlt_pow : (t - a) / h < (2 ^ q : ℝ) := by
          rw [div_lt_iff₀ hh_pos]
          have hqh : (2 ^ q : ℝ) * h = b - a := by
            dsimp [h]; field_simp [(by positivity : (2 ^ q : ℝ) ≠ 0)]
          linarith
        have hj_lt : j < 2 ^ q := (Nat.floor_lt hnonneg).2 (by exact_mod_cast hlt_pow)
        have h1 : (j : ℝ) * h ≤ t - a := (le_div_iff₀ hh_pos).1 (Nat.floor_le hnonneg)
        have h2 : t - a < ((j : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).1 (Nat.lt_floor_add_one _)
        have hgj : Real.dyadicGridPoint a b q j = a + (j : ℝ) * h := by
          rw [Real.dyadicGridPoint_def]; dsimp [h]; ring
        have hgj1 : Real.dyadicGridPoint a b q (j + 1) = a + ((j : ℝ) + 1) * h := by
          rw [Real.dyadicGridPoint_def, Nat.cast_add, Nat.cast_one]; dsimp [h]; ring
        exact ⟨j, hj_lt, by linarith, by linarith⟩
    obtain ⟨j, hj_lt, htj_le, ht_le_j1⟩ := hex_j
    let tj := Real.dyadicGridPoint a b q j
    have hsub_ab : Set.Icc tj t ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc hab q (by omega)).1 ht_icc.2
    have hlen : t - tj ≤ h := by
      have hstep := Real.dyadicGridPoint_sub a b q j
      linarith
    have hd_within : ∀ s ∈ Set.Icc tj t,
        HasDerivWithinAt (Y · ω) (deriv (Y · ω) s) (Set.Icc tj t) s := fun s hs ↦
      (((hpath ω).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hab_U (hsub_ab hs)))).hasDerivAt.hasDerivWithinAt
    have hd_bound : ∀ s ∈ Set.Icc tj t, ‖deriv (Y · ω) s‖ ≤ 2 / (m : ℝ) := fun s hs ↦ by
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
        exact (sub_le_sub_left hs.1 t).trans_lt (hlen.trans_lt hh_lt_δ)
      have hlt := huc s (hsub_ab hs) t ht_icc hdist
      rw [Real.dist_eq, hdt, sub_zero] at hlt
      rw [Real.norm_eq_abs]; exact hlt.le
    have hmvt := (convex_Icc tj t).norm_image_sub_le_of_norm_hasDerivWithin_le hd_within hd_bound
      ⟨le_rfl, htj_le⟩ ⟨htj_le, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, hYt,
      abs_of_nonneg (sub_nonneg.2 htj_le)] at hmvt
    have hbound : |Y tj ω - u| ≤ (2 / (m : ℝ)) * h :=
      hmvt.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    exact Set.mem_biUnion (Finset.mem_range.2 hj_lt) hbound
  have hE_le : ∀ m : ℕ, 1 ≤ m →
      P E ≤ ENNReal.ofReal ((√(2 * Real.pi * c))⁻¹ * (4 * (b - a) / (m : ℝ))) := fun m hm ↦ by
    calc P E ≤ P (⋃ n : ℕ, B m n) := measure_mono (hE_cover m hm)
      _ = ⨆ n : ℕ, P (B m n) := (hB_mono m).measure_iUnion
      _ ≤ ENNReal.ofReal ((√(2 * Real.pi * c))⁻¹ * (4 * (b - a) / (m : ℝ))) :=
          iSup_le fun n ↦ by
            have hsub_n : B m n ⊆ toMeasurable P (step m n) := fun ω hω ↦
              (Set.mem_iInter₂.1 hω) n le_rfl
            exact (measure_mono hsub_n).trans
              ((measure_toMeasurable _).trans_le (hstep_le m hm n))
  have htend0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
      ((√(2 * Real.pi * c))⁻¹ * (4 * (b - a) / (m : ℝ)))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun m : ℕ ↦ (√(2 * Real.pi * c))⁻¹ * (4 * (b - a) / (m : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 4 * (b - a))).div_atTop
        tendsto_natCast_atTop_atTop).const_mul (√(2 * Real.pi * c))⁻¹
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (eventually_atTop.2 ⟨1, hE_le⟩)) bot_le

/-- Combined `C¹` Bulinskaya non-tangential crossing and countable-set level avoidance on
`[a, b]`. -/
theorem ae_no_tangential_and_ne_level_countable_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U) {Y : ℝ → Ω → ℝ}
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U) (hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (Y t) P)
    (hvar : ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ Var[Y t; P])
    {D : Set ℝ} (hD_cnt : D.Countable) (hD_sub : D ⊆ Set.Icc a b) :
    ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc a b, Y t ω = u → deriv (Y · ω) t ≠ 0) ∧ (∀ t ∈ D, Y t ω ≠ u) := by
  have hnt := ae_no_tangential_crossing_Icc hab u hU hab_U hpath hgauss hvar
  obtain ⟨c, hc_pos, hc⟩ := hvar
  exact hnt.and (ae_ne_level_countable u hD_cnt (fun t ht ↦ hgauss t (hD_sub ht))
    fun t ht ↦ lt_of_lt_of_le hc_pos (hc t (hD_sub ht)))

/-! ### Almost-Everywhere Measurability of Level-Crossing and Upcrossing Counts -/

/-- Almost-everywhere measurability of `ω ↦ Real.dyadicUpcrossings a b p u (Y · ω)` when the
dyadic grid evaluations are `P`-a.e. measurable. -/
theorem aemeasurable_dyadicUpcrossings {Y : ℝ → Ω → ℝ} (a b : ℝ) (p : ℕ) (u : ℝ)
    (hmeas : ∀ k ≤ 2 ^ p, AEMeasurable (Y (Real.dyadicGridPoint a b p k)) P) :
    AEMeasurable (fun ω ↦ Real.dyadicUpcrossings a b p u (Y · ω)) P := by
  simp only [Real.dyadicUpcrossings_def]
  refine Finset.aemeasurable_fun_sum (Finset.range (2 ^ p)) fun k hk ↦ ?_
  have hk_lt : k < 2 ^ p := Finset.mem_range.1 hk
  have hpair : AEMeasurable
      (fun ω ↦ (Y (Real.dyadicGridPoint a b p k) ω, Y (Real.dyadicGridPoint a b p (k + 1)) ω)) P :=
    (hmeas k (by omega)).prodMk (hmeas (k + 1) (by omega))
  have hset : MeasurableSet {z : ℝ × ℝ | z.1 < u ∧ u < z.2} :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)
  exact (measurable_const.piecewise hset measurable_const).comp_aemeasurable hpair

/-- Almost-everywhere measurability of `ω ↦ Real.dyadicDowncrossings a b p u (Y · ω)` when the
dyadic grid evaluations are `P`-a.e. measurable. -/
theorem aemeasurable_dyadicDowncrossings {Y : ℝ → Ω → ℝ} (a b : ℝ) (p : ℕ) (u : ℝ)
    (hmeas : ∀ k ≤ 2 ^ p, AEMeasurable (Y (Real.dyadicGridPoint a b p k)) P) :
    AEMeasurable (fun ω ↦ Real.dyadicDowncrossings a b p u (Y · ω)) P := by
  simp only [Real.dyadicDowncrossings_eq_dyadicUpcrossings_neg]
  exact aemeasurable_dyadicUpcrossings a b p (-u) fun k hk ↦ (hmeas k hk).neg

/-- Almost-everywhere measurability of `ω ↦ Real.dyadicLevelCrossings a b p u (Y · ω)` when the
dyadic grid evaluations are `P`-a.e. measurable. -/
theorem aemeasurable_dyadicLevelCrossings {Y : ℝ → Ω → ℝ} (a b : ℝ) (p : ℕ) (u : ℝ)
    (hmeas : ∀ k ≤ 2 ^ p, AEMeasurable (Y (Real.dyadicGridPoint a b p k)) P) :
    AEMeasurable (fun ω ↦ Real.dyadicLevelCrossings a b p u (Y · ω)) P := by
  simp only [Real.dyadicLevelCrossings_eq_add]
  exact (aemeasurable_dyadicUpcrossings a b p u hmeas).add
    (aemeasurable_dyadicDowncrossings a b p u hmeas)

private lemma aemeasurable_ncard_of_dyadic_stabilize {a b : ℝ} (hab : a ≤ b) (u : ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U) {Y : ℝ → Ω → ℝ}
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U) (hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (Y t) P)
    (hvar : ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ Var[Y t; P])
    (Q : (ℝ → ℝ) → ℝ → Prop) (approx : ℕ → (ℝ → ℝ) → ℕ)
    (happrox_meas : ∀ p, (∀ k ≤ 2 ^ p, AEMeasurable (Y (Real.dyadicGridPoint a b p k)) P) →
      AEMeasurable (fun ω ↦ approx p (Y · ω)) P)
    (hstab : a < b → ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0) →
      (∀ p k, k ≤ 2 ^ p → f (Real.dyadicGridPoint a b p k) ≠ u) →
      ∃ p₀, ∀ p ≥ p₀, approx p f = Set.ncard {t ∈ Set.Icc a b | f t = u ∧ Q f t}) :
    AEMeasurable (fun ω ↦ Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ Q (Y · ω) t}) P := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · obtain ⟨c, hc_pos, hc⟩ := hvar
    have hae := ae_ne_level_countable (Y := Y) (D := {a}) u (Set.countable_singleton a)
      (fun t ht ↦ hgauss t (by rw [Set.mem_singleton_iff.1 ht]; exact ⟨le_rfl, le_rfl⟩))
      (fun t ht ↦ lt_of_lt_of_le hc_pos
        (hc t (by rw [Set.mem_singleton_iff.1 ht]; exact ⟨le_rfl, le_rfl⟩)))
    refine (aemeasurable_const (b := (0 : ℕ))).congr (hae.mono fun ω hω ↦ ?_)
    have hemp : {t ∈ Set.Icc a a | Y t ω = u ∧ Q (Y · ω) t} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hω t (by simpa using ht.1) ht.2.1
    dsimp only; rw [hemp, Set.ncard_empty]
  · let D : Set ℝ := ⋃ p : ℕ, (fun k ↦ Real.dyadicGridPoint a b p k) '' {k | k ≤ 2 ^ p}
    have hD_cnt : D.Countable :=
      Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _
    have hD_sub : D ⊆ Set.Icc a b := Set.iUnion_subset fun p ↦ by
      rintro _ ⟨k, hk, rfl⟩; exact Real.dyadicGridPoint_mem_Icc hab p hk
    have hae := ae_no_tangential_and_ne_level_countable_Icc hab u hU hab_U hpath hgauss hvar
      hD_cnt hD_sub
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (fun p ↦ happrox_meas p fun k hk ↦
        (hgauss _ (Real.dyadicGridPoint_mem_Icc hab p hk)).aemeasurable)
      (hae.mono fun ω ⟨hndz, hgrid⟩ ↦ ?_)
    obtain ⟨p₀, hp₀⟩ := hstab hab_lt (Y · ω) ((hpath ω).continuousOn.mono hab_U) hndz
      fun p k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨p, k, hk, rfl⟩)
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨p₀, fun p hp ↦ (hp₀ p hp).symm⟩)

/-- Almost-everywhere measurability of the strict upcrossing count
`ω ↦ Set.ncard {t ∈ [a, b] | Y t ω = u ∧ 0 < deriv (Y · ω) t}` under `C¹` Bulinskaya
hypotheses. -/
theorem aemeasurable_ncard_upcrossing_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U) {Y : ℝ → Ω → ℝ}
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U) (hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (Y t) P)
    (hvar : ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ Var[Y t; P]) :
    AEMeasurable (fun ω ↦ Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t}) P :=
  aemeasurable_ncard_of_dyadic_stabilize hab u hU hab_U hpath hgauss hvar
    (fun f t ↦ 0 < deriv f t) (fun p f ↦ Real.dyadicUpcrossings a b p u f)
    (fun p hmeas ↦ aemeasurable_dyadicUpcrossings a b p u hmeas)
    (fun hab_lt _ hf_cont hf_ndz hf_grid ↦
      Real.eventually_dyadicUpcrossings_eq_ncard hab_lt hf_cont hf_ndz hf_grid)

/-- Almost-everywhere measurability of the strict downcrossing count
`ω ↦ Set.ncard {t ∈ [a, b] | Y t ω = u ∧ deriv (Y · ω) t < 0}` under `C¹` Bulinskaya
hypotheses. -/
theorem aemeasurable_ncard_downcrossing_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U) {Y : ℝ → Ω → ℝ}
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U) (hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (Y t) P)
    (hvar : ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ Var[Y t; P]) :
    AEMeasurable (fun ω ↦ Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ deriv (Y · ω) t < 0}) P :=
  aemeasurable_ncard_of_dyadic_stabilize hab u hU hab_U hpath hgauss hvar
    (fun f t ↦ deriv f t < 0) (fun p f ↦ Real.dyadicDowncrossings a b p u f)
    (fun p hmeas ↦ aemeasurable_dyadicDowncrossings a b p u hmeas)
    (fun hab_lt _ hf_cont hf_ndz hf_grid ↦
      Real.eventually_dyadicDowncrossings_eq_ncard hab_lt hf_cont hf_ndz hf_grid)

/-- Almost-everywhere measurability of the level-`u` count
`ω ↦ Set.ncard {t ∈ [a, b] | Y t ω = u}` under `C¹` Bulinskaya hypotheses. -/
theorem aemeasurable_ncard_levelSet_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U) {Y : ℝ → Ω → ℝ}
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U) (hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (Y t) P)
    (hvar : ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ Var[Y t; P]) :
    AEMeasurable (fun ω ↦ Set.ncard {t ∈ Set.Icc a b | Y t ω = u}) P := by
  have hm := aemeasurable_ncard_of_dyadic_stabilize hab u hU hab_U hpath hgauss hvar
    (fun _ _ ↦ True) (fun p f ↦ Real.dyadicLevelCrossings a b p u f)
    (fun p hmeas ↦ aemeasurable_dyadicLevelCrossings a b p u hmeas)
    (fun hab_lt _ hf_cont hf_ndz hf_grid ↦ by
      simpa only [and_true] using
        Real.eventually_dyadicLevelCrossings_eq_ncard hab_lt hf_cont hf_ndz hf_grid)
  simpa only [and_true] using hm

end LevelBulinskaya

/-! ### Non-Vacuity Witness: Genuine `C¹` (Non-`C²`) Gaussian Process -/

private lemma hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x * |x|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun x : ℝ ↦ x * |x|) =ᶠ[𝓝 t] fun x ↦ -(x ^ 2) := by
      filter_upwards [Iio_mem_nhds ht] with x hx; rw [abs_of_neg hx]; ring
    rw [abs_of_neg ht]
    exact (((hasDerivAt_pow 2 t).neg).congr_of_eventuallyEq hev).congr_deriv (by ring)
  · rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun x : ℝ ↦ |x|) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * |(0 : ℝ)|)) := by
      simpa using ((continuous_abs : Continuous (abs : ℝ → ℝ)).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp
    · simp [slope_def_field, mul_div_cancel_left₀ _ hx]
  · have hev : (fun x : ℝ ↦ x * |x|) =ᶠ[𝓝 t] fun x ↦ x ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx; rw [abs_of_pos hx, sq]
    rw [abs_of_pos ht]
    exact ((hasDerivAt_pow 2 t).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma contDiff_one_mul_abs : ContDiff ℝ 1 (fun x : ℝ ↦ x * |x|) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_mul_abs t).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ x * |x|) = fun x ↦ 2 * |x| from
    funext fun t ↦ (hasDerivAt_mul_abs t).deriv]
  exact continuous_const.mul continuous_abs

private lemma not_contDiffOn_two_mul_abs :
    ¬ ContDiffOn ℝ 2 (fun x : ℝ ↦ x * |x|) (Set.Icc (-1) 1) := by
  intro hcd2
  have hd_cd1 : ContDiffOn ℝ 1 (deriv (fun x : ℝ ↦ x * |x|)) (Set.Ioo (-1) 1) :=
    (hcd2.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd_diff : DifferentiableAt ℝ (deriv (fun x : ℝ ↦ x * |x|)) 0 :=
    (hd_cd1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  rw [show deriv (fun x : ℝ ↦ x * |x|) = fun x ↦ 2 * |x| from
    funext fun t ↦ (hasDerivAt_mul_abs t).deriv] at hd_diff
  have habs_diff : DifferentiableAt ℝ abs (0 : ℝ) := by
    simpa using hd_diff.const_mul (1 / 2 : ℝ)
  have hright : Tendsto (fun x : ℝ ↦ (|x| - |(0 : ℝ)|) / (x - 0)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [abs_zero, sub_zero, sub_zero, abs_of_pos hx, div_self hx.ne'])
  have hleft : Tendsto (fun x : ℝ ↦ (|x| - |(0 : ℝ)|) / (x - 0)) (𝓝[<] 0) (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
      rw [abs_zero, sub_zero, sub_zero, abs_of_neg hx, neg_div, div_self hx.ne])
  have hslope := hasDerivAt_iff_tendsto_slope.1 habs_diff.hasDerivAt
  have hr1 : deriv abs (0 : ℝ) = 1 := tendsto_nhds_unique
    ((hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr
      fun _ ↦ by simp [slope_def_field]) hright
  have hl1 : deriv abs (0 : ℝ) = -1 := tendsto_nhds_unique
    ((hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)).congr
      fun _ ↦ by simp [slope_def_field]) hleft
  linarith

/-- Active non-vacuity witness on a nontrivial probability space (`ℝ × ℝ` with independent standard
Gaussians): `Y t (x, y) = x + y * (t * |t|)` is a centered Gaussian process with globally `C¹`
sample paths that are **not** `C²` on `[-1, 1]`, variance `Var[Y t; P] ≥ 1` on `[-1, 1]`, and
almost surely no tangential level-`u` crossings on `[-1, 1]` for every `u : ℝ`. -/
theorem exists_isGaussianProcess_c1_no_tangential_crossing_witness :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let Y : ℝ → ℝ × ℝ → ℝ := fun t ω ↦ ω.1 + ω.2 * (t * |t|)
    Nontrivial (ℝ × ℝ) ∧
      IsGaussianProcess Y P ∧
      (∀ ω, ContDiffOn ℝ 1 (Y · ω) Set.univ) ∧
      (¬ ∀ ω, ContDiffOn ℝ 2 (Y · ω) (Set.Icc (-1) 1)) ∧
      (∀ t ∈ Set.Icc (-1) 1, 1 ≤ Var[Y t; P]) ∧
      (∀ u : ℝ, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (-1 : ℝ) 1, Y t ω = u → deriv (Y · ω) t ≠ 0) := by
  intro P Y
  have hmap1 : P.map Prod.fst = gaussianReal 0 1 := by simp [P, Measure.map_fst_prod]
  have hmap2 : P.map Prod.snd = gaussianReal 0 1 := by simp [P, Measure.map_snd_prod]
  have hgauss_fst : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) P :=
    ⟨measurable_fst.aemeasurable, by rw [hmap1]; infer_instance⟩
  have hgauss_snd : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) P :=
    ⟨measurable_snd.aemeasurable, by rw [hmap2]; infer_instance⟩
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hpair : HasGaussianLaw (id : ℝ × ℝ → ℝ × ℝ) P :=
    hindep.hasGaussianLaw hgauss_fst hgauss_snd
  have hgp : IsGaussianProcess Y P := by
    refine ⟨fun I ↦ ?_⟩
    let L0 : (ℝ × ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun ω t := ω.1 + ω.2 * (t.val * |t.val|)
        map_add' _ _ := by ext t; simp; ring
        map_smul' _ _ := by ext t; simp; ring }
    rw [show (fun ω ↦ I.restrict (Y · ω)) = L0.toContinuousLinearMap ∘ id by
      ext ω t; simp [L0, Y]]
    exact hpair.map L0.toContinuousLinearMap
  have hpath1 : ∀ ω, ContDiffOn ℝ 1 (Y · ω) Set.univ := fun ω ↦
    (contDiff_const.add (contDiff_const.mul contDiff_one_mul_abs)).contDiffOn
  have hnot_c2 : ¬ ∀ ω, ContDiffOn ℝ 2 (Y · ω) (Set.Icc (-1) 1) := fun hall ↦
    not_contDiffOn_two_mul_abs (by simpa [Y] using hall (0, 1))
  have hvar1 : Var[(Prod.fst : ℝ × ℝ → ℝ); P] = 1 := by
    have hv := variance_map aemeasurable_id measurable_fst.aemeasurable (μ := P)
    rw [hmap1, variance_id_gaussianReal, NNReal.coe_one] at hv
    exact hv.symm
  have hvar_ge : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ Var[Y t; P] := fun t _ ↦ by
    have hind_t : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (fun ω : ℝ × ℝ ↦ ω.2 * (t * |t|)) P :=
      hindep.comp measurable_id (measurable_id.mul_const _)
    have hadd := hind_t.variance_add hgauss_fst.memLp_two
      (hgauss_snd.memLp_two.mul_const (t * |t|))
    have hpt : Y t = (Prod.fst : ℝ × ℝ → ℝ) + fun ω : ℝ × ℝ ↦ ω.2 * (t * |t|) := rfl
    rw [hpt, hadd, hvar1]
    linarith [variance_nonneg (fun ω : ℝ × ℝ ↦ ω.2 * (t * |t|)) P]
  refine ⟨inferInstance, hgp, hpath1, hnot_c2, hvar_ge, fun u ↦ ?_⟩
  exact ae_no_tangential_crossing_Icc (by norm_num : (-1 : ℝ) ≤ 1) u isOpen_univ
    (Set.subset_univ _) hpath1 (fun t _ ↦ hgp.hasGaussianLaw_eval t) ⟨1, zero_lt_one, hvar_ge⟩

end ProbabilityTheory
