/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LanglandsTrace.CongruenceScattering

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Barnes Double Gamma Function and Locally Summable Entire Products

This module provides reusable lemmas for locally uniformly convergent infinite products of entire
functions together with the Barnes double gamma function $G(u)$ and its desingularized quotient
$G_0(u) = G(u) / u$.

## Main Definitions
- `AutomorphicForm.barnesFactor`: Weierstrass factor of the Barnes $G$-function.
- `AutomorphicForm.barnesGPlusOne`, `AutomorphicForm.barnesG`, `AutomorphicForm.barnesGZero`:
  the Barnes $G$-function and its desingularized quotient $G(u) / u$.

## Main Results
- `AutomorphicForm.differentiable_tprod_of_locally_summable`,
  `AutomorphicForm.tprod_eq_zero_iff_of_locally_summable`,
  `AutomorphicForm.logDeriv_tprod_of_locally_summable`,
  `AutomorphicForm.meromorphicOrderAt_tprod_of_locally_summable`: reusable infinite-product API.
- `AutomorphicForm.barnesG_eq_mul_barnesGZero`, `AutomorphicForm.barnesG_eq_zero_iff`,
  `AutomorphicForm.logDeriv_barnesG_add_shift`: factorization, zero set, and digamma identity for
  the Barnes $G$-function.
-/

@[expose] public section

namespace AutomorphicForm

open Complex Filter Topology MeasureTheory Set
open scoped ComplexConjugate

/-! ### Reusable infinite products of entire functions -/

private lemma locally_summable_nat_add {f : ℕ → ℂ → ℂ}
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n) (N : ℕ) :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f (n + N) z - 1‖ ≤ u n := by
  intro R hR
  obtain ⟨u, hu, hle⟩ := hbound R hR
  refine ⟨fun n ↦ u (n + N), (summable_nat_add_iff N).mpr hu, ?_⟩
  rw [Filter.eventually_atTop] at hle ⊢
  obtain ⟨M, hM⟩ := hle
  exact ⟨M, fun n hn ↦ hM (n + N) (by omega)⟩

/-- Pointwise multipliability of a locally uniformly bounded infinite product of entire
functions. -/
theorem multipliable_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n) (z : ℂ) :
    Multipliable (fun n : ℕ ↦ f n z) := by
  obtain ⟨u, hu, hle⟩ := hbound (‖z‖ + 1) (by positivity)
  have hz : z ∈ Metric.closedBall (0 : ℂ) (‖z‖ + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith
  have hsum : Summable (fun n : ℕ ↦ ‖f n z - 1‖) := by
    refine Summable.of_norm_bounded_eventually (g := u) hu ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hle] with n hn
    simpa only [Real.norm_eq_abs, abs_norm] using hn z hz
  have hm := multipliable_one_add_of_summable hsum
  simpa only [add_sub_cancel] using hm

private lemma hasProdLocallyUniformlyOn_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hf : ∀ n : ℕ, Differentiable ℂ (f n))
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n) :
    HasProdLocallyUniformlyOn f (fun z ↦ ∏' n : ℕ, f n z) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : K ⊆ Metric.closedBall (0 : ℂ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨u, hu, hle⟩ := hbound R hR_pos
  have hhp := Summable.hasProdUniformlyOn_nat_one_add (f := fun n z ↦ f n z - 1) hK hu
    (by filter_upwards [hle] with n hn z hz using hn z (hKR hz))
    (fun n ↦ ((hf n).continuous.sub continuous_const).continuousOn)
  simpa only [add_sub_cancel] using hhp

private lemma multipliableLocallyUniformlyOn_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hf : ∀ n : ℕ, Differentiable ℂ (f n))
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n) :
    MultipliableLocallyUniformlyOn f Set.univ :=
  ⟨_, hasProdLocallyUniformlyOn_of_locally_summable hf hbound⟩

private lemma differentiable_finset_prod (s : Finset ℕ) {f : ℕ → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) : Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- An infinite product of entire functions with locally summable bounds is entire. -/
theorem differentiable_tprod_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hf : ∀ n : ℕ, Differentiable ℂ (f n))
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n) :
    Differentiable ℂ (fun z ↦ ∏' n : ℕ, f n z) := by
  have hlu := (hasProdLocallyUniformlyOn_of_locally_summable hf hbound)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hlu
  have hdiff : DifferentiableOn ℂ (fun z ↦ ∏' n : ℕ, f n z) Set.univ :=
    hlu.differentiableOn (Eventually.of_forall fun s ↦
      (differentiable_finset_prod s fun i _ ↦ hf i).differentiableOn) isOpen_univ
  exact differentiableOn_univ.mp hdiff

/-- Zero characterization for a locally summable infinite product of entire functions. -/
theorem tprod_eq_zero_iff_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n) (z : ℂ) :
    (∏' n : ℕ, f n z) = 0 ↔ ∃ n : ℕ, f n z = 0 := by
  constructor
  · intro hzero
    by_contra hne
    push Not at hne
    obtain ⟨u, hu, hle⟩ := hbound (‖z‖ + 1) (by positivity)
    have hz : z ∈ Metric.closedBall (0 : ℂ) (‖z‖ + 1) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; linarith
    have hsum : Summable (fun n : ℕ ↦ ‖f n z - 1‖) := by
      refine Summable.of_norm_bounded_eventually (g := u) hu ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hle] with n hn
      simpa only [Real.norm_eq_abs, abs_norm] using hn z hz
    have hnz : (∏' n : ℕ, (1 + (f n z - 1))) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable (fun n ↦ by simpa only [add_sub_cancel] using hne n) hsum
    simp only [add_sub_cancel] at hnz
    exact hnz hzero
  · rintro ⟨k, hk⟩
    have hm := multipliable_of_locally_summable (locally_summable_nat_add hbound (k + 1)) z
    rw [← hm.prod_mul_tprod_nat_mul']
    have hfp : (∏ i ∈ Finset.range (k + 1), f i z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
    rw [hfp, zero_mul]

/-- Conjugation symmetry of a locally summable infinite product. -/
theorem tprod_conj_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n)
    (hconj : ∀ n : ℕ, ∀ z : ℂ, f n (conj z) = conj (f n z)) (z : ℂ) :
    (∏' n : ℕ, f n (conj z)) = conj (∏' n : ℕ, f n z) := by
  have hm := (multipliable_of_locally_summable hbound z).hasProd
  have hmap := hm.map (starRingEnd ℂ) Complex.continuous_conj
  have heq : ((starRingEnd ℂ) ∘ fun n : ℕ ↦ f n z) = fun n : ℕ ↦ f n (conj z) :=
    funext fun n ↦ (hconj n z).symm
  rw [heq] at hmap
  exact hmap.tprod_eq

/-- Logarithmic derivative of a locally summable infinite product of entire functions. -/
theorem logDeriv_tprod_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hf : ∀ n : ℕ, Differentiable ℂ (f n))
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n)
    {z : ℂ} (hne : ∀ n : ℕ, f n z ≠ 0) (hsum : Summable (fun n : ℕ ↦ logDeriv (f n) z)) :
    logDeriv (fun w ↦ ∏' n : ℕ, f n w) z = ∑' n : ℕ, logDeriv (f n) z := by
  have hnz : (∏' n : ℕ, f n z) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (tprod_eq_zero_iff_of_locally_summable hbound z).mp h0
    exact hne n hn
  exact logDeriv_tprod_eq_tsum isOpen_univ (Set.mem_univ z) hne
    (fun n ↦ (hf n).differentiableOn) hsum
    (multipliableLocallyUniformlyOn_of_locally_summable hf hbound) hnz

/-- Meromorphic order of a locally summable infinite product equals the order of a finite prefix
once all tail factors are nonzero at `z`. -/
theorem meromorphicOrderAt_tprod_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hf : ∀ n : ℕ, Differentiable ℂ (f n))
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n)
    {z : ℂ} {N : ℕ} (htail : ∀ n : ℕ, N ≤ n → f n z ≠ 0) :
    meromorphicOrderAt (fun w ↦ ∏' n : ℕ, f n w) z =
      meromorphicOrderAt (fun w ↦ ∏ n ∈ Finset.range N, f n w) z := by
  have hbound_shift := locally_summable_nat_add hbound N
  have hsplit : (fun w ↦ ∏' n : ℕ, f n w) =
      (fun w ↦ ∏ n ∈ Finset.range N, f n w) * (fun w ↦ ∏' n : ℕ, f (n + N) w) :=
    funext fun w ↦ (multipliable_of_locally_summable hbound_shift w).prod_mul_tprod_nat_mul'.symm
  have htail_diff : Differentiable ℂ (fun w ↦ ∏' n : ℕ, f (n + N) w) :=
    differentiable_tprod_of_locally_summable (fun n ↦ hf (n + N)) hbound_shift
  have htail_an : AnalyticAt ℂ (fun w ↦ ∏' n : ℕ, f (n + N) w) z :=
    (analyticOnNhd_univ_iff_differentiable.mpr htail_diff) z trivial
  have htail_ne : (∏' n : ℕ, f (n + N) z) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (tprod_eq_zero_iff_of_locally_summable hbound_shift z).mp h0
    exact htail (n + N) (Nat.le_add_left N n) hn
  have htail_ord : meromorphicOrderAt (fun w ↦ ∏' n : ℕ, f (n + N) w) z = 0 := by
    rw [htail_an.meromorphicOrderAt_eq, htail_an.analyticOrderAt_eq_zero.mpr htail_ne]; rfl
  have hpre_mer : MeromorphicAt (fun w ↦ ∏ n ∈ Finset.range N, f n w) z :=
    ((analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_finset_prod (Finset.range N) fun i _ ↦ hf i)) z trivial).meromorphicAt
  rw [hsplit, meromorphicOrderAt_mul hpre_mer htail_an.meromorphicAt, htail_ord, add_zero]

/-! ### Barnes double gamma function -/

/-- The $k$-th Weierstrass factor ($k \ge 0$, indexing $m = k + 1$) of the Barnes $G$-function
at $z + 1$. -/
noncomputable def barnesFactor (k : ℕ) (z : ℂ) : ℂ :=
  (1 + z / ((k : ℂ) + 1)) ^ (k + 1) * Complex.exp (-z + z ^ 2 / (2 * ((k : ℂ) + 1)))

/-- Defining formula for `AutomorphicForm.barnesFactor`. -/
lemma barnesFactor_def (k : ℕ) (z : ℂ) :
    barnesFactor k z =
      (1 + z / ((k : ℂ) + 1)) ^ (k + 1) * Complex.exp (-z + z ^ 2 / (2 * ((k : ℂ) + 1))) := rfl

private lemma norm_log_one_add_sub_quadratic_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - w + w ^ 2 / 2‖ ≤ 2 * ‖w‖ ^ 3 := by
  let g : ℝ → ℂ := fun t ↦
    Complex.log (1 + (t : ℂ) * w) - (t : ℂ) * w + ((t : ℂ) ^ 2 * w ^ 2) / 2
  let g' : ℝ → ℂ := fun t ↦ ((t : ℂ) ^ 2 * w ^ 3) / (1 + (t : ℂ) * w)
  have hhalf (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : 1 / 2 ≤ ‖1 + (t : ℂ) * w‖ := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have htw : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.1, ht.2, norm_nonneg w]
    have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * w))
    simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  have hslit (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : 1 + (t : ℂ) * w ∈ Complex.slitPlane := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    apply Or.inl
    have htw : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.1, ht.2, norm_nonneg w]
    have hre : -((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := by
      simpa [neg_re] using (Complex.re_le_norm (-((t : ℂ) * w)))
    simp only [add_re, one_re]; linarith
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have hne : 1 + (t : ℂ) * w ≠ 0 := by
      intro h0; have := hhalf t ht; rw [h0, norm_zero] at this; linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * w) w t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_add (1 : ℂ)
    have hdlog : HasDerivAt (fun x : ℝ ↦ Complex.log (1 + (x : ℂ) * w))
        (w / (1 + (t : ℂ) * w)) t := hd1.clog_real (hslit t ht)
    have hdlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have hdsq : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) ^ 2 * w ^ 2) / 2) ((t : ℂ) * w ^ 2) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (t : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).fun_pow 2
      have h2 := (h1.mul_const (w ^ 2)).div_const (2 : ℂ)
      convert h2 using 1; ring
    convert (hdlog.sub hdlin).add hdsq using 1
    dsimp only [g']; field_simp [hne]; ring
  have hcont : ContinuousOn g' (Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.div ?_ ?_ fun t ht ↦ ?_
    · exact ((Complex.continuous_ofReal.pow 2).mul continuous_const).continuousOn
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    · intro h0; have := hhalf t ht; rw [h0, norm_zero] at this; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  have hg1 : g 1 = Complex.log (1 + w) - w + w ^ 2 / 2 := by simp [g]
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg1, hg0, sub_zero] at hftc
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * ‖w‖ ^ 3 := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact ⟨ht.1.le, ht.2⟩
    have hden := hhalf t ht'
    dsimp only [g']
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hnum : t ^ 2 * ‖w‖ ^ 3 ≤ ‖w‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg w) 3]
    rw [div_le_iff₀ (by linarith : 0 < ‖1 + (t : ℂ) * w‖)]
    nlinarith [pow_nonneg (norm_nonneg w) 3]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hbd
  simpa only [sub_zero, abs_one, mul_one] using hint

private lemma barnesFactor_locally_summable :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ k in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖barnesFactor k z - 1‖ ≤ u k := by
  intro R hR
  refine ⟨fun k ↦ 4 * R ^ 3 / ((k : ℝ) + 1) ^ 2, ?_, ?_⟩
  · have hs : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
      have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h1
      simpa only [Nat.cast_add, Nat.cast_one] using h2
    simpa only [div_eq_mul_inv, one_mul] using hs.mul_left (4 * R ^ 3)
  · rw [Filter.eventually_atTop]
    refine ⟨⌈max (2 * R) (2 * R ^ 3)⌉₊, fun k hk z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    have hm_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_ge : max (2 * R) (2 * R ^ 3) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have hm_ge1 : 2 * R ≤ (k : ℝ) + 1 := by linarith [le_max_left (2 * R) (2 * R ^ 3)]
    have hm_ge2 : 2 * R ^ 3 ≤ (k : ℝ) + 1 := by linarith [le_max_right (2 * R) (2 * R ^ 3)]
    set w : ℂ := z / ((k : ℂ) + 1)
    have hnorm_m : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
    have hw_le : ‖w‖ ≤ 1 / 2 := by
      dsimp only [w]
      rw [norm_div, hnorm_m, div_le_iff₀ hm_pos]
      linarith
    have h1w_ne : 1 + w ≠ 0 := by
      intro h0
      have htri := norm_sub_norm_le (1 : ℂ) (-w)
      simp only [sub_neg_eq_add, norm_one, norm_neg, h0, norm_zero] at htri
      linarith
    have hexp_eq : barnesFactor k z =
        Complex.exp (((k : ℂ) + 1) * (Complex.log (1 + w) - w + w ^ 2 / 2)) := by
      rw [barnesFactor_def]
      have hpow : (1 + w) ^ (k + 1) = Complex.exp (((k : ℂ) + 1) * Complex.log (1 + w)) := by
        rw [show ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℂ)) by push_cast; rfl,
          exp_natCast_mul, Complex.exp_log h1w_ne]
      rw [hpow, ← Complex.exp_add]
      congr 1
      have hmC : ((k : ℂ) + 1) ≠ 0 := by
        rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr hm_pos.ne'
      dsimp only [w]; field_simp [hmC]; ring
    set E : ℂ := ((k : ℂ) + 1) * (Complex.log (1 + w) - w + w ^ 2 / 2)
    have hE_le : ‖E‖ ≤ 2 * R ^ 3 / ((k : ℝ) + 1) ^ 2 := by
      dsimp only [E]
      rw [norm_mul, hnorm_m]
      have hlog := norm_log_one_add_sub_quadratic_le hw_le
      have hw3 : ‖w‖ ^ 3 ≤ R ^ 3 / ((k : ℝ) + 1) ^ 3 := by
        dsimp only [w]
        rw [norm_div, hnorm_m, div_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg z) hz 3) (by positivity)
      calc ((k : ℝ) + 1) * ‖Complex.log (1 + w) - w + w ^ 2 / 2‖
          ≤ ((k : ℝ) + 1) * (2 * ‖w‖ ^ 3) := mul_le_mul_of_nonneg_left hlog hm_pos.le
        _ ≤ ((k : ℝ) + 1) * (2 * (R ^ 3 / ((k : ℝ) + 1) ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw3 (by norm_num)) hm_pos.le
        _ = 2 * R ^ 3 / ((k : ℝ) + 1) ^ 2 := by field_simp [hm_pos.ne']
    have hE_le1 : ‖E‖ ≤ 1 := by
      refine hE_le.trans ?_
      rw [div_le_one (by positivity)]
      have hm1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      nlinarith
    rw [hexp_eq]
    calc ‖Complex.exp E - 1‖ ≤ 2 * ‖E‖ := Complex.norm_exp_sub_one_le hE_le1
      _ ≤ 2 * (2 * R ^ 3 / ((k : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left hE_le (by norm_num)
      _ = 4 * R ^ 3 / ((k : ℝ) + 1) ^ 2 := by ring

private lemma differentiable_barnesFactor (k : ℕ) : Differentiable ℂ (barnesFactor k) := by
  intro z
  unfold barnesFactor
  exact ((differentiableAt_const (1 : ℂ) |>.add
    (differentiableAt_fun_id.div_const ((k : ℂ) + 1))).pow (k + 1)).mul
    (Complex.differentiableAt_exp.comp z
      (differentiableAt_fun_id.neg.add
        ((differentiableAt_fun_id.pow 2).div_const (2 * ((k : ℂ) + 1)))))

private lemma barnesFactor_eq_zero_iff (k : ℕ) (z : ℂ) :
    barnesFactor k z = 0 ↔ z = -((k : ℂ) + 1) := by
  rw [barnesFactor_def, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), pow_eq_zero_iff
    (Nat.succ_ne_zero k)]
  have hm : ((k : ℂ) + 1) ≠ 0 := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  constructor
  · intro h
    have h1 : z / ((k : ℂ) + 1) = -1 := eq_neg_of_add_eq_zero_right h
    rw [div_eq_iff hm] at h1
    simpa using h1
  · intro h; rw [h, neg_div, div_self hm, add_neg_cancel]

private lemma barnesFactor_conj (k : ℕ) (z : ℂ) :
    barnesFactor k (conj z) = conj (barnesFactor k z) := by
  rw [barnesFactor_def, barnesFactor_def]
  simp only [map_mul, map_pow, map_add, map_one, map_div₀, map_natCast, map_neg, map_ofNat,
    ← Complex.exp_conj]

/-- Barnes $G$-function shifted by $1$: `barnesGPlusOne z = G(z + 1)`. -/
noncomputable def barnesGPlusOne (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (z / 2) *
    Complex.exp (-z / 2 - (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * z ^ 2) *
    ∏' k : ℕ, barnesFactor k z

/-- Defining formula for `AutomorphicForm.barnesGPlusOne`. -/
lemma barnesGPlusOne_def (z : ℂ) :
    barnesGPlusOne z =
      (2 * (Real.pi : ℂ)) ^ (z / 2) *
        Complex.exp (-z / 2 - (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * z ^ 2) *
        ∏' k : ℕ, barnesFactor k z := rfl

/-- The Barnes double gamma function $G(u) = G((u - 1) + 1)$. -/
noncomputable def barnesG (u : ℂ) : ℂ := barnesGPlusOne (u - 1)

/-- Defining formula for `AutomorphicForm.barnesG`. -/
lemma barnesG_def (u : ℂ) : barnesG u = barnesGPlusOne (u - 1) := rfl

/-- Desingularized Barnes double gamma function $G_0(u) = G(u) / u$, entire and nonvanishing on
$\{\mathrm{Re}(u) > -1\}$. -/
noncomputable def barnesGZero (u : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ ((u - 1) / 2) *
    Complex.exp (-(u - 1) / 2 -
      (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * (u - 1) ^ 2) *
    Complex.exp (-(u - 1) + (u - 1) ^ 2 / 2) *
    ∏' k : ℕ, barnesFactor (k + 1) (u - 1)

/-- Defining formula for `AutomorphicForm.barnesGZero`. -/
lemma barnesGZero_def (u : ℂ) :
    barnesGZero u =
      (2 * (Real.pi : ℂ)) ^ ((u - 1) / 2) *
        Complex.exp (-(u - 1) / 2 -
          (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * (u - 1) ^ 2) *
        Complex.exp (-(u - 1) + (u - 1) ^ 2 / 2) *
        ∏' k : ℕ, barnesFactor (k + 1) (u - 1) := rfl

private lemma barnesFactor_succ_locally_summable :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ k in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖barnesFactor (k + 1) z - 1‖ ≤ u k :=
  locally_summable_nat_add barnesFactor_locally_summable 1

/-- `barnesGPlusOne` is entire. -/
theorem differentiable_barnesGPlusOne : Differentiable ℂ barnesGPlusOne := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : Differentiable ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (z / 2)) := by
    have heq : (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (z / 2)) =
        fun z : ℂ ↦ (((2 * Real.pi : ℝ) : ℂ)) ^ (z / 2) := by
      funext z; push_cast; rfl
    rw [heq]
    exact (differentiable_ofReal_cpow h2pi).comp (differentiable_id.div_const 2)
  have h2 : Differentiable ℂ (fun z : ℂ ↦
      Complex.exp (-z / 2 - (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * z ^ 2)) :=
    Complex.differentiable_exp.comp
      ((differentiable_id.neg.div_const 2).sub
        ((differentiable_const _).mul (differentiable_id.pow 2)))
  have h3 : Differentiable ℂ (fun z : ℂ ↦ ∏' k : ℕ, barnesFactor k z) :=
    differentiable_tprod_of_locally_summable differentiable_barnesFactor
      barnesFactor_locally_summable
  exact (h1.mul h2).mul h3

/-- `barnesG` is entire. -/
theorem differentiable_barnesG : Differentiable ℂ barnesG :=
  differentiable_barnesGPlusOne.comp (differentiable_id.sub_const 1)

/-- `barnesGZero` is entire. -/
theorem differentiable_barnesGZero : Differentiable ℂ barnesGZero := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : Differentiable ℂ (fun u : ℂ ↦ (2 * (Real.pi : ℂ)) ^ ((u - 1) / 2)) := by
    have heq : (fun u : ℂ ↦ (2 * (Real.pi : ℂ)) ^ ((u - 1) / 2)) =
        fun u : ℂ ↦ (((2 * Real.pi : ℝ) : ℂ)) ^ ((u - 1) / 2) := by
      funext u; push_cast; rfl
    rw [heq]
    exact (differentiable_ofReal_cpow h2pi).comp ((differentiable_id.sub_const 1).div_const 2)
  have h2 : Differentiable ℂ (fun u : ℂ ↦
      Complex.exp (-(u - 1) / 2 -
        (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * (u - 1) ^ 2)) :=
    Complex.differentiable_exp.comp
      (((differentiable_id.sub_const 1).neg.div_const 2).sub
        ((differentiable_const _).mul ((differentiable_id.sub_const 1).pow 2)))
  have h3 : Differentiable ℂ (fun u : ℂ ↦
      Complex.exp (-(u - 1) + (u - 1) ^ 2 / 2)) :=
    Complex.differentiable_exp.comp
      ((differentiable_id.sub_const 1).neg.add
        (((differentiable_id.sub_const 1).pow 2).div_const 2))
  have h4 : Differentiable ℂ (fun u : ℂ ↦ ∏' k : ℕ, barnesFactor (k + 1) (u - 1)) :=
    (differentiable_tprod_of_locally_summable (fun k ↦ differentiable_barnesFactor (k + 1))
      barnesFactor_succ_locally_summable).comp (differentiable_id.sub_const 1)
  exact ((h1.mul h2).mul h3).mul h4

/-- Factorization $G(u) = u \cdot G_0(u)$ for all $u \in \mathbb{C}$. -/
theorem barnesG_eq_mul_barnesGZero (u : ℂ) : barnesG u = u * barnesGZero u := by
  rw [barnesG_def, barnesGPlusOne_def, barnesGZero_def]
  have hm := multipliable_of_locally_summable barnesFactor_succ_locally_summable (u - 1)
  rw [tprod_eq_zero_mul' hm, barnesFactor_def]
  have hfac0 : (1 + (u - 1) / ((0 : ℕ) + 1 : ℂ)) ^ (0 + 1) = u := by norm_num
  have hexp0 : -(u - 1) + (u - 1) ^ 2 / (2 * ((0 : ℕ) + 1 : ℂ)) =
      -(u - 1) + (u - 1) ^ 2 / 2 := by norm_num
  rw [hfac0, hexp0]; ring

/-- The Barnes $G$-function vanishes at $0$: $G(0) = 0$. -/
@[simp] theorem barnesG_zero : barnesG 0 = 0 := by
  rw [barnesG_eq_mul_barnesGZero, zero_mul]

/-- Exact zero set of `barnesG`: $G(u) = 0 \iff u \in \{0, -1, -2, \dots\}$. -/
theorem barnesG_eq_zero_iff (u : ℂ) : barnesG u = 0 ↔ ∃ n : ℕ, u = -(n : ℂ) := by
  rw [barnesG_def, barnesGPlusOne_def]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ^ ((u - 1) / 2) ≠ 0 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))]
    exact Complex.exp_ne_zero _
  rw [mul_eq_zero, or_iff_right (mul_ne_zero h2pi_ne (Complex.exp_ne_zero _)),
    tprod_eq_zero_iff_of_locally_summable barnesFactor_locally_summable]
  constructor
  · rintro ⟨k, hk⟩
    rw [barnesFactor_eq_zero_iff] at hk
    exact ⟨k, by linear_combination hk⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (barnesFactor_eq_zero_iff n (u - 1)).mpr (by rw [hn]; ring)⟩

/-- `barnesG u ≠ 0` whenever $\mathrm{Re}(u) > 0$. -/
theorem barnesG_ne_zero_of_re_pos {u : ℂ} (hu : 0 < u.re) : barnesG u ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := (barnesG_eq_zero_iff u).mp h0
  have : u.re = -(n : ℝ) := by rw [hn]; simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- `barnesGZero u ≠ 0` whenever $\mathrm{Re}(u) > -1$. -/
theorem barnesGZero_ne_zero_of_neg_one_lt_re {u : ℂ} (hu : -1 < u.re) : barnesGZero u ≠ 0 := by
  rw [barnesGZero_def]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ^ ((u - 1) / 2) ≠ 0 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))]
    exact Complex.exp_ne_zero _
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero h2pi_ne (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)) ?_
  intro h0
  obtain ⟨k, hk⟩ := (tprod_eq_zero_iff_of_locally_summable
    barnesFactor_succ_locally_summable (u - 1)).mp h0
  rw [barnesFactor_eq_zero_iff] at hk
  have hu_eq : u = -((k : ℂ) + 1) := by push_cast at hk; linear_combination hk
  have hre : u.re = -((k : ℝ) + 1) := by rw [hu_eq]; simp
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Conjugation symmetry of `barnesG`. -/
theorem barnesG_conj (u : ℂ) : barnesG (conj u) = conj (barnesG u) := by
  rw [barnesG_def, barnesG_def, barnesGPlusOne_def, barnesGPlusOne_def]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsub : conj u - 1 = conj (u - 1) := by simp [map_sub, map_one]
  have hcpow : (2 * (Real.pi : ℂ)) ^ ((conj u - 1) / 2) =
      conj ((2 * (Real.pi : ℂ)) ^ ((u - 1) / 2)) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      hsub, show conj (u - 1) / 2 = conj ((u - 1) / 2) by simp [map_div₀, map_ofNat]]
    exact ofReal_cpow_conj h2pi ((u - 1) / 2)
  have hexp : Complex.exp (-(conj u - 1) / 2 -
      (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * (conj u - 1) ^ 2) =
      conj (Complex.exp (-(u - 1) / 2 -
        (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * (u - 1) ^ 2)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_sub, map_div₀, map_neg, map_mul, map_pow, map_ofNat, map_one,
      Complex.conj_ofReal]
  have htprod : (∏' k : ℕ, barnesFactor k (conj u - 1)) =
      conj (∏' k : ℕ, barnesFactor k (u - 1)) := by
    rw [hsub]
    exact tprod_conj_of_locally_summable barnesFactor_locally_summable barnesFactor_conj (u - 1)
  rw [hcpow, hexp, htprod, map_mul, map_mul]

/-- Conjugation symmetry of `barnesGZero`. -/
theorem barnesGZero_conj (u : ℂ) : barnesGZero (conj u) = conj (barnesGZero u) := by
  rw [barnesGZero_def, barnesGZero_def]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsub : conj u - 1 = conj (u - 1) := by simp [map_sub, map_one]
  have hcpow : (2 * (Real.pi : ℂ)) ^ ((conj u - 1) / 2) =
      conj ((2 * (Real.pi : ℂ)) ^ ((u - 1) / 2)) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      hsub, show conj (u - 1) / 2 = conj ((u - 1) / 2) by simp [map_div₀, map_ofNat]]
    exact ofReal_cpow_conj h2pi ((u - 1) / 2)
  have hexp1 : Complex.exp (-(conj u - 1) / 2 -
      (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * (conj u - 1) ^ 2) =
      conj (Complex.exp (-(u - 1) / 2 -
        (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * (u - 1) ^ 2)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_sub, map_div₀, map_neg, map_mul, map_pow, map_ofNat, map_one,
      Complex.conj_ofReal]
  have hexp2 : Complex.exp (-(conj u - 1) + (conj u - 1) ^ 2 / 2) =
      conj (Complex.exp (-(u - 1) + (u - 1) ^ 2 / 2)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_add, map_sub, map_div₀, map_neg, map_pow, map_ofNat, map_one]
  have htprod : (∏' k : ℕ, barnesFactor (k + 1) (conj u - 1)) =
      conj (∏' k : ℕ, barnesFactor (k + 1) (u - 1)) := by
    rw [hsub]
    exact tprod_conj_of_locally_summable barnesFactor_succ_locally_summable
      (fun k ↦ barnesFactor_conj (k + 1)) (u - 1)
  rw [hcpow, hexp1, hexp2, htprod, map_mul, map_mul, map_mul]

/-- Logarithmic derivative of `barnesGPlusOne z` away from negative integers:
$\frac{G'(z + 1)}{G(z + 1)} = \frac{\log(2\pi)}{2} - \frac{1}{2} - z + z \psi(z + 1)$. -/
theorem logDeriv_barnesGPlusOne {z : ℂ} (hz : ∀ k : ℕ, z ≠ -((k : ℂ) + 1)) :
    logDeriv barnesGPlusOne z =
      Complex.log (2 * (Real.pi : ℂ)) / 2 - 1 / 2 - z + z * Complex.digamma (z + 1) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
  let f1 : ℂ → ℂ := fun w ↦ (2 * (Real.pi : ℂ)) ^ (w / 2)
  let f2 : ℂ → ℂ := fun w ↦
    Complex.exp (-w / 2 - (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * w ^ 2)
  let f3 : ℂ → ℂ := fun w ↦ ∏' k : ℕ, barnesFactor k w
  have hf1_d : DifferentiableAt ℂ f1 z := by
    have heq : f1 = fun w : ℂ ↦ (((2 * Real.pi : ℝ) : ℂ)) ^ (w / 2) := by
      funext w; dsimp only [f1]; push_cast; rfl
    rw [heq]
    exact ((differentiable_ofReal_cpow h2pi_pos) (z / 2)).comp z
      (differentiableAt_fun_id.div_const 2)
  have hf1_ne : f1 z ≠ 0 := by
    dsimp only [f1]; rw [Complex.cpow_def_of_ne_zero h2pi_ne]; exact Complex.exp_ne_zero _
  have hf2_d : DifferentiableAt ℂ f2 z :=
    Complex.differentiableAt_exp.comp z
      ((differentiableAt_fun_id.neg.div_const 2).sub
        ((differentiableAt_const _).mul (differentiableAt_fun_id.pow 2)))
  have hf2_ne : f2 z ≠ 0 := Complex.exp_ne_zero _
  have hf3_d : DifferentiableAt ℂ f3 z :=
    (differentiable_tprod_of_locally_summable differentiable_barnesFactor
      barnesFactor_locally_summable) z
  have hfac_ne : ∀ k : ℕ, barnesFactor k z ≠ 0 := fun k ↦ by
    intro h0; exact hz k ((barnesFactor_eq_zero_iff k z).mp h0)
  have hf3_ne : f3 z ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (tprod_eq_zero_iff_of_locally_summable barnesFactor_locally_summable z).mp h0
    exact hfac_ne k hk
  have hGeq : barnesGPlusOne = fun w ↦ (f1 w * f2 w) * f3 w := funext barnesGPlusOne_def
  rw [hGeq, logDeriv_fun_mul (f := fun w ↦ f1 w * f2 w) (g := f3) z
    (mul_ne_zero hf1_ne hf2_ne) hf3_ne (hf1_d.mul hf2_d) hf3_d,
    logDeriv_fun_mul (f := f1) (g := f2) z hf1_ne hf2_ne hf1_d hf2_d]
  have hld1 : logDeriv f1 z = Complex.log (2 * (Real.pi : ℂ)) / 2 := by
    have heq : f1 = fun w : ℂ ↦ Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (w / 2)) :=
      funext fun w ↦ by dsimp only [f1]; rw [Complex.cpow_def_of_ne_zero h2pi_ne]
    rw [heq, logDeriv_apply]
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (w / 2)))
        (Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (z / 2)) *
          (Complex.log (2 * (Real.pi : ℂ)) / 2)) z := by
      have harg : HasDerivAt (fun w : ℂ ↦ Complex.log (2 * (Real.pi : ℂ)) * (w / 2))
          (Complex.log (2 * (Real.pi : ℂ)) / 2) z := by
        convert ((hasDerivAt_id' z).div_const (2 : ℂ)).const_mul
          (Complex.log (2 * (Real.pi : ℂ))) using 1
        ring
      exact harg.cexp
    rw [hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hld2 : logDeriv f2 z = -1 / 2 - ((Real.eulerMascheroniConstant + 1 : ℝ) : ℂ) * z := by
    rw [logDeriv_apply]
    have harg : HasDerivAt (fun w : ℂ ↦
        -w / 2 - (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * w ^ 2)
        (-1 / 2 - ((Real.eulerMascheroniConstant + 1 : ℝ) : ℂ) * z) z := by
      have ha : HasDerivAt (fun w : ℂ ↦ -w / 2) (-1 / 2) z := by
        simpa using (hasDerivAt_id z).neg.div_const (2 : ℂ)
      have hb : HasDerivAt (fun w : ℂ ↦
          (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * w ^ 2)
          (((Real.eulerMascheroniConstant + 1 : ℝ) : ℂ) * z) z := by
        have hp : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
          simpa using hasDerivAt_pow 2 z
        convert hp.const_mul (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) using 1
        push_cast; ring
      exact ha.sub hb
    rw [harg.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hld_fac (k : ℕ) : logDeriv (barnesFactor k) z =
      z * (1 / ((k : ℂ) + 1) - 1 / ((z + 1) + (k : ℂ))) := by
    have hm : ((k : ℂ) + 1) ≠ 0 := by
      rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hzm : z + ((k : ℂ) + 1) ≠ 0 := by
      intro h0; exact hz k (eq_neg_of_add_eq_zero_left h0)
    have h1zm : 1 + z / ((k : ℂ) + 1) ≠ 0 := by
      intro h0
      have : z + ((k : ℂ) + 1) = 0 := by
        have := congr_arg (· * ((k : ℂ) + 1)) h0
        field_simp [hm] at this; linear_combination this
      exact hzm this
    have hd_pow : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w / ((k : ℂ) + 1)) ^ (k + 1)) z :=
      ((differentiableAt_const (1 : ℂ)).add
        (differentiableAt_fun_id.div_const ((k : ℂ) + 1))).pow (k + 1)
    have hd_exp : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp (-w + w ^ 2 / (2 * ((k : ℂ) + 1)))) z :=
      Complex.differentiableAt_exp.comp z
        (differentiableAt_fun_id.neg.add
          ((differentiableAt_fun_id.pow 2).div_const (2 * ((k : ℂ) + 1))))
    have hfeq : barnesFactor k = fun w : ℂ ↦
        (1 + w / ((k : ℂ) + 1)) ^ (k + 1) *
          Complex.exp (-w + w ^ 2 / (2 * ((k : ℂ) + 1))) := funext (barnesFactor_def k)
    rw [hfeq, logDeriv_fun_mul (f := fun w : ℂ ↦ (1 + w / ((k : ℂ) + 1)) ^ (k + 1))
      (g := fun w : ℂ ↦ Complex.exp (-w + w ^ 2 / (2 * ((k : ℂ) + 1)))) z
      (pow_ne_zero _ h1zm) (Complex.exp_ne_zero _) hd_pow hd_exp]
    have hld_p : logDeriv (fun w : ℂ ↦ (1 + w / ((k : ℂ) + 1)) ^ (k + 1)) z =
        ((k : ℂ) + 1) / (z + ((k : ℂ) + 1)) := by
      rw [logDeriv_apply]
      have harg : HasDerivAt (fun w : ℂ ↦ 1 + w / ((k : ℂ) + 1)) (1 / ((k : ℂ) + 1)) z := by
        simpa using ((hasDerivAt_id z).div_const ((k : ℂ) + 1)).const_add (1 : ℂ)
      have hp := harg.fun_pow (k + 1)
      rw [hp.deriv, Nat.add_sub_cancel, pow_succ]
      have hpow_ne : (1 + z / ((k : ℂ) + 1)) ^ k ≠ 0 := pow_ne_zero k h1zm
      have hcancel :
          (((k + 1 : ℕ) : ℂ) * (1 + z / ((k : ℂ) + 1)) ^ k * (1 / ((k : ℂ) + 1))) /
            ((1 + z / ((k : ℂ) + 1)) ^ k * (1 + z / ((k : ℂ) + 1))) =
          (((k + 1 : ℕ) : ℂ) * (1 / ((k : ℂ) + 1))) / (1 + z / ((k : ℂ) + 1)) := by
        rw [show ((k + 1 : ℕ) : ℂ) * (1 + z / ((k : ℂ) + 1)) ^ k * (1 / ((k : ℂ) + 1)) =
            (1 + z / ((k : ℂ) + 1)) ^ k * (((k + 1 : ℕ) : ℂ) * (1 / ((k : ℂ) + 1))) by ring]
        exact mul_div_mul_left _ _ hpow_ne
      rw [hcancel, Nat.cast_add, Nat.cast_one, mul_one_div_cancel hm,
        show 1 + z / ((k : ℂ) + 1) = (z + ((k : ℂ) + 1)) / ((k : ℂ) + 1) by
          field_simp [hm]; ring,
        one_div_div]
    have hld_e : logDeriv (fun w : ℂ ↦ Complex.exp (-w + w ^ 2 / (2 * ((k : ℂ) + 1)))) z =
        -1 + z / ((k : ℂ) + 1) := by
      rw [logDeriv_apply]
      have harg : HasDerivAt (fun w : ℂ ↦ -w + w ^ 2 / (2 * ((k : ℂ) + 1)))
          (-1 + z / ((k : ℂ) + 1)) z := by
        have ha : HasDerivAt (fun w : ℂ ↦ -w) (-1) z := (hasDerivAt_id z).neg
        have hb : HasDerivAt (fun w : ℂ ↦ w ^ 2 / (2 * ((k : ℂ) + 1)))
            (z / ((k : ℂ) + 1)) z := by
          have hp : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
            simpa using hasDerivAt_pow 2 z
          convert hp.div_const (2 * ((k : ℂ) + 1)) using 1
          field_simp [hm]
        exact ha.add hb
      rw [harg.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    rw [hld_p, hld_e]
    have hsum_ne : (z + 1) + (k : ℂ) ≠ 0 := by
      have : (z + 1) + (k : ℂ) = z + ((k : ℂ) + 1) := by ring
      rw [this]; exact hzm
    field_simp [hm, hzm, hsum_ne]; ring
  have hsum_ld : Summable (fun k : ℕ ↦ logDeriv (barnesFactor k) z) := by
    simp_rw [hld_fac]
    exact (Complex.summable_gaussSeries (z + 1)).mul_left z
  have hld3 : logDeriv f3 z =
      z * (Complex.digamma (z + 1) + (Real.eulerMascheroniConstant : ℂ)) := by
    dsimp only [f3]
    rw [logDeriv_tprod_of_locally_summable differentiable_barnesFactor
      barnesFactor_locally_summable hfac_ne hsum_ld]
    simp_rw [hld_fac]
    rw [tsum_mul_left]
    have hnonpole : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := by
      intro m hm
      exact hz m (by linear_combination hm)
    have hdig := Complex.digamma_eq_gaussSeries hnonpole
    congr 1
    linear_combination -hdig
  rw [hld1, hld2, hld3]
  push_cast; ring

/-- Key identity relating the logarithmic derivatives of $G(u)$ and $G(1 + u)$ to digamma:
$\frac{G'(u)}{G(u)} + \frac{G'(1 + u)}{G(1 + u)} =
\log(2\pi) + 1 - 2 u + (2 u - 1) \psi(u)$. -/
theorem logDeriv_barnesG_add_shift {u : ℂ} (hu : ∀ m : ℕ, u ≠ -(m : ℂ)) :
    logDeriv barnesG u + logDeriv barnesG (1 + u) =
      Complex.log (2 * (Real.pi : ℂ)) + 1 - 2 * u + (2 * u - 1) * Complex.digamma u := by
  have hu_shift1 : ∀ k : ℕ, u - 1 ≠ -((k : ℂ) + 1) := fun k hk ↦
    hu k (by linear_combination hk)
  have hu_shift2 : ∀ k : ℕ, u ≠ -((k : ℂ) + 1) := fun k hk ↦
    hu (k + 1) (by push_cast; linear_combination hk)
  have hld_u : logDeriv barnesG u = logDeriv barnesGPlusOne (u - 1) := by
    have heq : barnesG = fun w : ℂ ↦ barnesGPlusOne (w - 1) := funext barnesG_def
    rw [heq, logDeriv_fun_comp (f := barnesGPlusOne) (g := fun w : ℂ ↦ w - 1)
      (differentiable_barnesGPlusOne (u - 1)) (differentiableAt_fun_id.sub_const (1 : ℂ))]
    simp
  have hld_1u : logDeriv barnesG (1 + u) = logDeriv barnesGPlusOne u := by
    have heq : barnesG = fun w : ℂ ↦ barnesGPlusOne (w - 1) := funext barnesG_def
    rw [heq, logDeriv_fun_comp (f := barnesGPlusOne) (g := fun w : ℂ ↦ w - 1)
      (differentiable_barnesGPlusOne (1 + u - 1)) (differentiableAt_fun_id.sub_const (1 : ℂ))]
    simp
  rw [hld_u, hld_1u, logDeriv_barnesGPlusOne hu_shift1, logDeriv_barnesGPlusOne hu_shift2,
    sub_add_cancel, show u + 1 = u + 1 from rfl, Complex.digamma_apply_add_one u hu]
  have hu0 : u ≠ 0 := by simpa using hu 0
  field_simp [hu0]; ring


end AutomorphicForm
