module

public import PaperLib.NumberTheory.NumberField.LandauForwardDiff
public import PaperLib.NumberTheory.NumberField.LandauMellinIntegral

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.HeckeAnalytic.SecB_1
import PaperLib.NumberTheory.NumberField.LandauAbelSummation
import PaperLib.NumberTheory.NumberField.LandauRieszContour
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.TrivialModulus

/-!
# Forward-Difference Splitting and Tail/Small-$n$ Riesz Estimates

This module establishes the forward-difference linearity and integral-exchange lemmas together
with the large-$n$ and small-$n$ Riesz-sum contour-shift bounds used in Landau's ideal-counting
theorem (Landau 1918, 1949; Narkiewicz 1974).

## Main results

* `PaperLib.NumberField.realFwdDiff_const_mul`, `PaperLib.NumberField.realFwdDiff_add`,
  `PaperLib.NumberField.realFwdDiff_finset_sum`, `PaperLib.NumberField.realFwdDiff_tsum_split`:
  linearity and series-splitting identities for the $r$-th forward difference `realFwdDiff`.
* `PaperLib.NumberField.landau_sum_tail_tsum_bound`:
  contour shift from $\sigma = -1/2$ to $\sigma' = -3/2$ annihilating the pole at $s = -1$ and
  bounding the large-$n$ tail ($n > N$).
* `PaperLib.NumberField.landau_sum_small_n_bound`:
  contour shift from $\sigma = -1/2$ to $\sigma_0 = 1/2 + 1/(2d)$ with order-reduction via
  iterated integrals, bounding the small-$n$ sum ($1 \le n \le N$).

## References

* E. Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. 2 (1918), 52–154.
* E. Landau, *Einführung in die elementare und analytische Theorie der algebraischen Zahlen und
  der Ideale*, 2nd ed., Chelsea Publishing Co., New York, 1949.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne
  57, PWN, Warsaw, 1974.
* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Complex Filter HeckeAnalytic MeasureTheory PaperLib.LSeries Real Set Topology
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField

namespace PaperLib.NumberField

open _root_.LSeries (rieszDenom rieszDenom_def rieszDenom_eq_zero_iff norm_rieszDenom_ge_pow_abs_im)

/-! ### Forward difference and iterated integral helpers -/

section FwdDiffHelpers

/-- Scalar multiplication pulls out of `realFwdDiff`. -/
theorem realFwdDiff_const_mul {r : ℕ} (h : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    realFwdDiff r h (fun t ↦ c * f t) x = c * realFwdDiff r h f x := by
  simp only [realFwdDiff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `realFwdDiff` distributes over pointwise addition. -/
theorem realFwdDiff_add {r : ℕ} (h : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    realFwdDiff r h (fun t ↦ f t + g t) x = realFwdDiff r h f x + realFwdDiff r h g x := by
  simp only [realFwdDiff_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma realFwdDiff_sub {r : ℕ} (h : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    realFwdDiff r h (fun t ↦ f t - g t) x = realFwdDiff r h f x - realFwdDiff r h g x := by
  simp only [realFwdDiff_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `realFwdDiff` commutes with finite sums. -/
theorem realFwdDiff_finset_sum {ι : Type*} {r : ℕ} (h : ℝ) (s : Finset ι)
    (F : ι → ℝ → ℂ) (x : ℝ) :
    realFwdDiff r h (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, realFwdDiff r h (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realFwdDiff_def]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [realFwdDiff_add, ih]

private lemma realFwdDiff_integral_swap {r : ℕ} (h x : ℝ) (F : ℝ → ℝ → ℂ)
    (hF : ∀ j ≤ r, Integrable (fun t : ℝ ↦ F (x + (j : ℝ) * h) t)) :
    realFwdDiff r h (fun y : ℝ ↦ ∫ t : ℝ, F y t) x =
      ∫ t : ℝ, realFwdDiff r h (fun y : ℝ ↦ F y t) x := by
  simp only [realFwdDiff_def]
  have hint_sum : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ r) →
      Integrable (fun t : ℝ ↦
        ∑ k ∈ s, (-1 : ℂ) ^ (r - k) * (r.choose k : ℂ) * F (x + (k : ℝ) * h) t) := by
    intro s hs'
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrable_zero ℝ ℂ volume
    | @insert k s hk ih_int =>
        simp_rw [Finset.sum_insert hk]
        exact ((hF k (hs' k (Finset.mem_insert_self k s))).const_mul _).add
          (ih_int fun m hm ↦ hs' m (Finset.mem_insert_of_mem hm))
  suffices hsum : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ r) →
      (∑ j ∈ s, (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * ∫ t : ℝ, F (x + (j : ℝ) * h) t) =
        ∫ t : ℝ, ∑ j ∈ s, (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * F (x + (j : ℝ) * h) t by
    exact hsum (Finset.range (r + 1)) fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  intro s hs
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have hj_le : j ≤ r := hs j (Finset.mem_insert_self j s)
      have hs_le : ∀ k ∈ s, k ≤ r := fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      have hint_j : Integrable (fun t : ℝ ↦
          (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * F (x + (j : ℝ) * h) t) :=
        (hF j hj_le).const_mul _
      have hint_s : Integrable (fun t : ℝ ↦
          ∑ k ∈ s, (-1 : ℂ) ^ (r - k) * (r.choose k : ℂ) * F (x + (k : ℝ) * h) t) :=
        hint_sum s hs_le
      rw [Finset.sum_insert hj, ← integral_const_mul, ih hs_le]
      simp_rw [Finset.sum_insert hj]
      exact (integral_add hint_j hint_s).symm

/-- Splitting a forward-differenced infinite series at `N` into a finite `Icc 1 N` sum and
a `N < n` tail `tsum`. -/
theorem realFwdDiff_tsum_split {r N : ℕ} (h x' : ℝ) (g : ℕ → ℝ → ℂ)
    (hg0 : ∀ y : ℝ, g 0 y = 0)
    (hg_sum : ∀ j ≤ r, Summable (fun n : ℕ ↦ g n (x' + (j : ℝ) * h))) :
    realFwdDiff r h (fun y : ℝ ↦ ∑' n : ℕ, g n y) x' =
      (∑ n ∈ Finset.Icc 1 N, realFwdDiff r h (g n) x') +
        ∑' n : ℕ, if N < n then realFwdDiff r h (g n) x' else 0 := by
  have hy_split : ∀ j ≤ r,
      (∑' n : ℕ, g n (x' + (j : ℝ) * h)) =
        (∑ n ∈ Finset.Icc 1 N, g n (x' + (j : ℝ) * h)) +
          ∑' n : ℕ, if N < n then g n (x' + (j : ℝ) * h) else 0 := fun j hj ↦ by
    have hfin : (∑ n ∈ Finset.Icc 1 N, g n (x' + (j : ℝ) * h)) =
        ∑' n : ℕ, if 1 ≤ n ∧ n ≤ N then g n (x' + (j : ℝ) * h) else 0 := by
      have hsum_eq : (∑ n ∈ Finset.Icc 1 N,
            if 1 ≤ n ∧ n ≤ N then g n (x' + (j : ℝ) * h) else 0) =
          ∑ n ∈ Finset.Icc 1 N, g n (x' + (j : ℝ) * h) :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [Finset.mem_Icc] at hn
          simp only [hn, and_self, ↓reduceIte]
      rw [← hsum_eq]
      refine (tsum_eq_sum (s := Finset.Icc 1 N) fun n hn ↦ ?_).symm
      rw [Finset.mem_Icc] at hn
      simp only [hn, ↓reduceIte]
    have h1 : Summable (fun n : ℕ ↦ if 1 ≤ n ∧ n ≤ N then g n (x' + (j : ℝ) * h) else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        simp only [hn, ↓reduceIte]
    have h2 : Summable (fun n : ℕ ↦ if N < n then g n (x' + (j : ℝ) * h) else 0) :=
      Summable.of_norm_bounded (hg_sum j hj).norm fun n ↦ by split_ifs <;> simp
    rw [hfin, ← h1.tsum_add h2]
    refine tsum_congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hg0]
    · by_cases hnN : n ≤ N
      · have hnot : ¬ N < n := by omega
        simp [Nat.succ_le_of_lt hn, hnN, hnot]
      · have hlt : N < n := by omega
        simp [hnN, hlt]
  have hdiff_split :
      realFwdDiff r h (fun y ↦ ∑' n : ℕ, g n y) x' =
        realFwdDiff r h (fun y ↦ ∑ n ∈ Finset.Icc 1 N, g n y) x' +
          realFwdDiff r h (fun y ↦ ∑' n : ℕ, if N < n then g n y else 0) x' := by
    simp only [realFwdDiff_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hy_split j hj_le]
    ring
  rw [hdiff_split, realFwdDiff_finset_sum]
  congr 1
  simp only [realFwdDiff_def]
  have hmul : ∀ j ∈ Finset.range (r + 1),
      (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) *
          (∑' n : ℕ, if N < n then g n (x' + (j : ℝ) * h) else 0) =
        ∑' n : ℕ, if N < n then
          (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * g n (x' + (j : ℝ) * h) else 0 := fun j _ ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ by split_ifs <;> ring
  have hsum_tail_s : ∀ t : Finset ℕ, (∀ k ∈ t, k ≤ r) →
      Summable (fun n : ℕ ↦ ∑ k ∈ t, if N < n then
        (-1 : ℂ) ^ (r - k) * (r.choose k : ℂ) * g n (x' + (k : ℝ) * h) else 0) := by
    intro t ht
    classical
    induction t using Finset.induction_on with
    | empty => simp [summable_zero]
    | @insert k t' hk ih_s =>
        have hk_le : k ≤ r := ht k (Finset.mem_insert_self k t')
        have hsub_k : Summable (fun n : ℕ ↦ if N < n then
            (-1 : ℂ) ^ (r - k) * (r.choose k : ℂ) * g n (x' + (k : ℝ) * h) else 0) := by
          have hsub : Summable (fun n : ℕ ↦ if N < n then g n (x' + (k : ℝ) * h) else 0) :=
            Summable.of_norm_bounded (hg_sum k hk_le).norm fun n ↦ by split_ifs <;> simp
          simpa [mul_ite, mul_zero] using
            hsub.const_smul ((-1 : ℂ) ^ (r - k) * (r.choose k : ℂ))
        simp_rw [Finset.sum_insert hk]
        exact hsub_k.add (ih_s fun m hm ↦ ht m (Finset.mem_insert_of_mem hm))
  have hswap : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ r) →
      (∑ j ∈ s, ∑' n : ℕ, if N < n then
          (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * g n (x' + (j : ℝ) * h) else 0) =
        ∑' n : ℕ, ∑ j ∈ s, if N < n then
          (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * g n (x' + (j : ℝ) * h) else 0 := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        have hj_le : j ≤ r := hs j (Finset.mem_insert_self j s)
        have hs_le : ∀ k ∈ s, k ≤ r := fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
        have hsum_tail_j : Summable (fun n : ℕ ↦ if N < n then
            (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * g n (x' + (j : ℝ) * h) else 0) := by
          have hsub : Summable (fun n : ℕ ↦ if N < n then g n (x' + (j : ℝ) * h) else 0) :=
            Summable.of_norm_bounded (hg_sum j hj_le).norm fun n ↦ by split_ifs <;> simp
          simpa [mul_ite, mul_zero] using
            hsub.const_smul ((-1 : ℂ) ^ (r - j) * (r.choose j : ℂ))
        rw [Finset.sum_insert hj, ih hs_le, ← hsum_tail_j.tsum_add (hsum_tail_s s hs_le)]
        refine tsum_congr fun n ↦ ?_
        rw [Finset.sum_insert hj]
  rw [Finset.sum_congr rfl hmul,
    hswap (Finset.range (r + 1)) fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : N < n <;> simp [hn]

private lemma norm_realFwdDiff_le {r : ℕ} (h : ℝ) (f : ℝ → ℂ) (x M : ℝ)
    (hf : ∀ j ≤ r, ‖f (x + (j : ℝ) * h)‖ ≤ M) :
    ‖realFwdDiff r h f x‖ ≤ (2 : ℝ) ^ r * M := by
  rw [realFwdDiff_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range (r + 1),
      ‖(-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * f (x + (j : ℝ) * h)‖ ≤
        (r.choose j : ℝ) * M := fun j hj ↦ by
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hf j hj_le) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private lemma norm_iterIntervalIntegral_le (m : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : ℝ → ℂ)
    {x₀ M : ℝ} (hf : ∀ u ∈ Set.Icc x₀ (x₀ + (m : ℝ) * h), ‖f u‖ ≤ M) :
    ‖iterIntervalIntegral m h f x₀‖ ≤ h ^ m * M := by
  induction m generalizing x₀ with
  | zero =>
      simp only [iterIntervalIntegral_zero, pow_zero, one_mul]
      exact hf x₀ ⟨le_rfl, by simp⟩
  | succ m ih =>
      rw [iterIntervalIntegral_succ, pow_succ']
      have hbound : ∀ v ∈ Set.uIoc (0 : ℝ) h,
          ‖iterIntervalIntegral m h f (x₀ + v)‖ ≤ h ^ m * M := by
        intro v hv
        rw [Set.uIoc_of_le hh] at hv
        refine ih (x₀ := x₀ + v) fun u hu ↦ hf u ?_
        have h1 : x₀ ≤ u := by linarith [hv.1, hu.1]
        have h2 : u ≤ x₀ + ((m + 1 : ℕ) : ℝ) * h := by
          push_cast at hu ⊢; linarith [hv.2, hu.2]
        exact ⟨h1, h2⟩
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq ?_
      rw [sub_zero, abs_of_nonneg hh]
      ring

private noncomputable def safeCpowIter (m : ℕ) (h δ σ₀ y t : ℝ) : ℂ :=
  iterIntervalIntegral m h (fun u : ℝ ↦ ((max u δ : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) y

private lemma continuous_safeCpowIter (m : ℕ) (h δ σ₀ : ℝ) (hδ : 0 < δ) :
    Continuous (fun p : ℝ × ℝ ↦ safeCpowIter m h δ σ₀ p.1 p.2) := by
  induction m with
  | zero =>
      have heq : (fun p : ℝ × ℝ ↦ safeCpowIter 0 h δ σ₀ p.1 p.2) =
          fun p : ℝ × ℝ ↦ Complex.exp ((Real.log (max p.1 δ) : ℂ) *
            ((σ₀ : ℂ) + (p.2 : ℂ) * I)) := by
        ext ⟨y, t⟩
        simp only [safeCpowIter, iterIntervalIntegral_zero]
        have hmax : 0 < max y δ := lt_of_lt_of_le hδ (le_max_right _ _)
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hmax.ne'),
          Complex.ofReal_log hmax.le]
      rw [heq]
      refine Complex.continuous_exp.comp (Continuous.mul ?_ ?_)
      · refine Complex.continuous_ofReal.comp (Continuous.log ?_ fun p ↦
          (lt_of_lt_of_le hδ (le_max_right _ _)).ne')
        exact continuous_fst.max continuous_const
      · exact continuous_const.add (Complex.continuous_ofReal.comp continuous_snd |>.mul
          continuous_const)
  | succ m ih =>
      have heq : (fun p : ℝ × ℝ ↦ safeCpowIter (m + 1) h δ σ₀ p.1 p.2) =
          fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..h, safeCpowIter m h δ σ₀ (p.1 + u) p.2 := by
        ext ⟨y, t⟩
        exact iterIntervalIntegral_succ m h _ y
      rw [heq]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (u : ℝ) ↦ safeCpowIter m h δ σ₀ (p.1 + u) p.2) ?_ 0 h
      exact ih.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)

private lemma safeCpowIter_eq_iterIntervalIntegral (m : ℕ) {h δ σ₀ y : ℝ}
    (hh : 0 ≤ h) (hδ : δ ≤ y) (t : ℝ) :
    safeCpowIter m h δ σ₀ y t =
      iterIntervalIntegral m h (fun u : ℝ ↦ (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) y := by
  induction m generalizing y with
  | zero =>
      simp only [safeCpowIter, iterIntervalIntegral_zero, max_eq_left hδ]
  | succ m ih =>
      simp only [safeCpowIter, iterIntervalIntegral_succ] at ih ⊢
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hh] at hu
      exact ih (by linarith [hu.1])

private lemma iterIntervalIntegral_cpow_swap (m : ℕ) {h y σ₀ : ℝ} (hh : 0 < h) (hy : 0 < y)
    (hσ₀ : 0 ≤ σ₀) (K : ℝ → ℂ) (hK : Integrable K) :
    ∫ t : ℝ, K t * iterIntervalIntegral m h
        (fun u : ℝ ↦ (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) y =
      iterIntervalIntegral m h
        (fun u : ℝ ↦ ∫ t : ℝ, K t * (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) y := by
  induction m generalizing y with
  | zero => simp [iterIntervalIntegral_zero]
  | succ m ih =>
      have hy_pos : 0 < y := hy
      have hcongr1 : ∀ t : ℝ,
          K t * iterIntervalIntegral (m + 1) h
              (fun u : ℝ ↦ (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) y =
            ∫ u in (0 : ℝ)..h,
              K t * iterIntervalIntegral m h
                (fun v : ℝ ↦ (v : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) (y + u) := fun t ↦ by
        rw [iterIntervalIntegral_succ, intervalIntegral.integral_const_mul]
      simp_rw [hcongr1]
      have hswap : (∫ t : ℝ, ∫ u in (0 : ℝ)..h,
            K t * iterIntervalIntegral m h
              (fun v : ℝ ↦ (v : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) (y + u)) =
          ∫ u in (0 : ℝ)..h, ∫ t : ℝ,
            K t * iterIntervalIntegral m h
              (fun v : ℝ ↦ (v : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) (y + u) := by
        simp_rw [intervalIntegral.integral_of_le hh.le]
        have h_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Ioc 0 h))),
            p.2 ∈ Set.Ioc 0 h :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).mpr
            (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
        have hF_meas : AEStronglyMeasurable (Function.uncurry fun (t u : ℝ) ↦
            K t * iterIntervalIntegral m h
              (fun v : ℝ ↦ (v : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) (y + u))
            (volume.prod (volume.restrict (Set.Ioc 0 h))) := by
          have hg_cont : Continuous (fun p : ℝ × ℝ ↦
              safeCpowIter m h y σ₀ (y + max p.2 0) p.1) :=
            (continuous_safeCpowIter m h y σ₀ hy_pos).comp
              ((continuous_const.add (continuous_snd.max continuous_const)).prodMk continuous_fst)
          have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
              K p.1 * safeCpowIter m h y σ₀ (y + max p.2 0) p.1)
              (volume.prod (volume.restrict (Set.Ioc 0 h))) :=
            (hK.aestronglyMeasurable.comp_fst).mul hg_cont.aestronglyMeasurable
          refine hmeas.congr ?_
          filter_upwards [h_ae] with p hp
          dsimp only [Function.uncurry]
          rw [max_eq_left hp.1.le, safeCpowIter_eq_iterIntervalIntegral m hh.le
            (by linarith [hp.1])]
        let B : ℝ := h ^ m * (y + ((m + 1 : ℕ) : ℝ) * h) ^ σ₀
        have hF_dom : Integrable (fun p : ℝ × ℝ ↦ ‖K p.1‖ * B)
            (volume.prod (volume.restrict (Set.Ioc 0 h))) :=
          hK.norm.mul_prod (integrableOn_const (by simp))
        have hF_int : Integrable (Function.uncurry fun (t u : ℝ) ↦
            K t * iterIntervalIntegral m h
              (fun v : ℝ ↦ (v : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) (y + u))
            (volume.prod (volume.restrict (Set.Ioc 0 h))) := by
          refine hF_dom.mono' hF_meas ?_
          filter_upwards [h_ae] with p hp
          dsimp only [Function.uncurry]
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine norm_iterIntervalIntegral_le m hh.le _ fun v hv ↦ ?_
          have hv_pos : 0 < v := by linarith [hp.1, hv.1]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hv_pos]
          have hre : ((σ₀ : ℂ) + (p.1 : ℂ) * I).re = σ₀ := by simp
          rw [hre]
          have hv_le : v ≤ y + ((m + 1 : ℕ) : ℝ) * h := by
            push_cast at hv ⊢; linarith [hp.2, hv.2]
          exact Real.rpow_le_rpow hv_pos.le hv_le hσ₀
        exact MeasureTheory.integral_integral_swap hF_int
      rw [hswap, iterIntervalIntegral_succ]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hh.le] at hu
      exact ih (by linarith [hu.1])

end FwdDiffHelpers

/-! ### Large-n tail and small-n sum contour-shift bounds -/

section RieszSplitBounds

/-- Contour shift from `σ = -1/2` to `σ' = -3/2` for the `n > N` Riesz-sum tail after applying
`realFwdDiff r h`, annihilating the degree-`(r - 1)` pole term at `s = -1`. -/
theorem landau_sum_tail_tsum_bound
    {K : Type*} [Field K] [NumberField K] (hd : 2 ≤ Module.finrank ℚ K)
    (ψ : PrimitiveRayClassCharacter K) :
    let r : ℕ := Module.finrank ℚ K + 1
    ∃ C_lg : ℝ, 0 < C_lg ∧
      (∀ (x : ℝ), 1 ≤ x →
        Summable (fun n : ℕ ↦ if 1 ≤ n then
          ((normCoeff K ψ.character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n /
              (n : ℂ) ^ (r + 1)) *
            ((n * x : ℝ) : ℂ) ^ r *
            landauMellinIntegral ψ r (-1 / 2) (n * x) else 0)) ∧
      (∀ {x h x' : ℝ} {N : ℕ}, 2 ≤ x → 0 < h → (r : ℝ) * h ≤ x / 2 → 1 ≤ N →
        x - (r : ℝ) * h ≤ x' → x' ≤ x →
        ‖∑' n : ℕ, if N < n then
          realFwdDiff r h (fun y : ℝ ↦
            if 1 ≤ n then
              ((normCoeff K ψ.character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n /
                  (n : ℂ) ^ (r + 1)) *
                ((n * y : ℝ) : ℂ) ^ r *
                landauMellinIntegral ψ r (-1 / 2) (n * y)
            else 0) x'
        else 0‖ ≤
          C_lg * x ^ ((r : ℝ) + 1 / 2 - ((r : ℝ) + 1 / 2) / (Module.finrank ℚ K : ℝ)) *
            (N : ℝ) ^ (-1 / 2 - 3 / (2 * (Module.finrank ℚ K : ℝ)))) := by
  classical
  dsimp only
  set d : ℕ := Module.finrank ℚ K
  let r : ℕ := d + 1
  have hr : 1 ≤ r := by omega
  have hr3 : 3 ≤ r := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_ne : ∀ j ≤ r, (-1 / 2 : ℝ) ≠ -(j : ℝ) := fun j _ h ↦ by
    have h2 : (1 : ℝ) = 2 * (j : ℝ) := by linarith
    exact absurd (by exact_mod_cast h2 : (1 : ℕ) = 2 * j) (by omega)
  have hσ'_ne : ∀ j ≤ r, (-3 / 2 : ℝ) ≠ -(j : ℝ) := fun j _ h ↦ by
    have h2 : (3 : ℝ) = 2 * (j : ℝ) := by linarith
    exact absurd (by exact_mod_cast h2 : (3 : ℕ) = 2 * j) (by omega)
  have hp : (d : ℝ) * (1 / 2 - (-1 / 2 : ℝ)) - (r + 1 : ℝ) < -1 := by
    dsimp only [r]; push_cast; linarith
  have hp' : 0 ≤ (d : ℝ) * (1 / 2 - (-3 / 2 : ℝ)) - (r + 1 : ℝ) := by
    dsimp only [r]; push_cast; linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  obtain ⟨C_m, hCm_pos, hmel_bd⟩ :=
    exists_landauMellinIntegral_bound ψ r (σ := -1 / 2) (σ' := -3 / 2)
      (by norm_num) (by norm_num) hσ_ne hσ'_ne hp hp'
  set S_res : Finset ℂ := ((Finset.range (r + 1)).filter
    (fun j : ℕ ↦ (-3 / 2 : ℝ) < -(j : ℝ) ∧ -(j : ℝ) < -1 / 2)).image (fun j : ℕ ↦ -(j : ℂ))
  have hS_res : S_res = {-1} := by
    ext z
    simp only [S_res, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨j, ⟨_, h1, h2⟩, rfl⟩
      have hj1 : j = 1 := by
        have hlt1 : (1 : ℝ) < 2 * (j : ℝ) := by linarith
        have hlt2 : 2 * (j : ℝ) < 3 := by linarith
        have hnat1 : 1 < 2 * j := by exact_mod_cast hlt1
        have hnat2 : 2 * j < 3 := by exact_mod_cast hlt2
        omega
      subst hj1; simp
    · rintro rfl
      refine ⟨1, ⟨by omega, by norm_num, by norm_num⟩, by simp⟩
  let c₁ : ℂ := (rayClassLFunctionData ψ).feFactor (-1) /
    ∏ k ∈ (Finset.range (r + 1)).erase 1, (-1 + (k : ℂ))
  have hres_sum_eq : ∀ {y : ℝ}, 0 < y →
      (∑ ρ ∈ S_res, TauCeti.Contour.residue
        (fun s : ℂ ↦ (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom r s) ρ) =
      c₁ * ((y ^ (-1 : ℝ) : ℝ) : ℂ) := fun {y} hy ↦ by
    rw [hS_res, Finset.sum_singleton]
    have h1_mem : 1 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    simpa [c₁] using residue_feFactor_mul_cpow_div_rieszDenom ψ h1_mem hy
  obtain ⟨C_K, hCK_pos, hS_K⟩ := exists_sum_dedekindZetaCoeff_Icc_le K
  let b : ℕ → ℂ := ⇑(normCoeff K ψ.character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction)
  have hterm_simp : ∀ (n : ℕ) {y : ℝ}, 1 ≤ n → 0 < y →
      (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * y) =
        (b n / (n : ℂ)) * ((y : ℂ) ^ r * landauMellinIntegral ψ r (-1 / 2) (n * y)) := by
    intro n y hn hy
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [mul_pow, pow_succ]
    field_simp [hn_ne]
  have hsummable : ∀ x : ℝ, 1 ≤ x →
      Summable (fun n : ℕ ↦ if 1 ≤ n then
        (b n / (n : ℂ) ^ (r + 1)) * ((n * x : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * x) else 0) := by
    intro x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have htail := (abel_tsum_tail_rpow_neg_le
      (fun m ↦ Nat.cast_nonneg (dedekindZetaCoeff K m)) hS_K
      (by norm_num : (1 : ℝ) < 3 / 2) le_rfl).1
    rw [← summable_norm_iff, ← summable_nat_add_iff 2]
    rw [← summable_nat_add_iff 2] at htail
    let M_x : ℝ := x ^ r * (‖c₁‖ * x⁻¹ + C_m * x ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)))
    have hMx_nn : 0 ≤ M_x := by positivity
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (htail.mul_right M_x)
    have hm1 : 1 < m + 2 := by omega
    have hm0 : 1 ≤ m + 2 := by omega
    have hny1 : 1 ≤ ((m + 2 : ℕ) : ℝ) * x := by
      have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hm0
      nlinarith
    have hny_pos : 0 < ((m + 2 : ℕ) : ℝ) * x := zero_lt_one.trans_le hny1
    have hbd_mel := hmel_bd (y := ((m + 2 : ℕ) : ℝ) * x) hny1
    rw [hres_sum_eq hny_pos] at hbd_mel
    have hmel_norm : ‖landauMellinIntegral ψ r (-1 / 2) (((m + 2 : ℕ) : ℝ) * x)‖ ≤
        ‖c₁‖ * ((((m + 2 : ℕ) : ℝ) * x) ^ (-1 : ℝ)) +
          C_m * (((m + 2 : ℕ) : ℝ) * x) ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)) := by
      have heq : landauMellinIntegral ψ r (-1 / 2) (((m + 2 : ℕ) : ℝ) * x) =
          c₁ * (((((m + 2 : ℕ) : ℝ) * x) ^ (-1 : ℝ) : ℝ) : ℂ) +
            (landauMellinIntegral ψ r (-1 / 2) (((m + 2 : ℕ) : ℝ) * x) -
              c₁ * (((((m + 2 : ℕ) : ℝ) * x) ^ (-1 : ℝ) : ℝ) : ℂ)) := by ring
      calc ‖landauMellinIntegral ψ r (-1 / 2) (((m + 2 : ℕ) : ℝ) * x)‖
          ≤ ‖c₁ * (((((m + 2 : ℕ) : ℝ) * x) ^ (-1 : ℝ) : ℝ) : ℂ)‖ +
              ‖landauMellinIntegral ψ r (-1 / 2) (((m + 2 : ℕ) : ℝ) * x) -
                c₁ * (((((m + 2 : ℕ) : ℝ) * x) ^ (-1 : ℝ) : ℝ) : ℂ)‖ := by
            nth_rw 1 [heq]; exact norm_add_le _ _
        _ ≤ ‖c₁‖ * (((m + 2 : ℕ) : ℝ) * x) ^ (-1 : ℝ) +
              C_m * (((m + 2 : ℕ) : ℝ) * x) ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hny_pos.le _)]
            gcongr
    have hm_ge1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hm0
    have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := zero_lt_one.trans_le hm_ge1
    have hpow1 : (((m + 2 : ℕ) : ℝ) * x) ^ (-1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * x⁻¹ := by
      rw [Real.rpow_neg_one, mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hx_pos.le)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have hpow2 : (((m + 2 : ℕ) : ℝ) * x) ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)) ≤
        ((m + 2 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * x ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)) := by
      rw [Real.mul_rpow hm_pos.le hx_pos.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
      refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
      rw [sub_le_comm, le_div_iff₀ hd_pos]
      dsimp only [r]; push_cast; linarith
    simp only [hm0, hm1, ↓reduceIte]
    rw [hterm_simp (m + 2) hm0 hx_pos, norm_mul, norm_mul, norm_div, Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have hterm_le : ‖b (m + 2)‖ / ((m + 2 : ℕ) : ℝ) *
        (x ^ r * ‖landauMellinIntegral ψ r (-1 / 2) (((m + 2 : ℕ) : ℝ) * x)‖) ≤
        ‖b (m + 2)‖ * ((m + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * M_x := by
      have h1 : ‖landauMellinIntegral ψ r (-1 / 2) (((m + 2 : ℕ) : ℝ) * x)‖ ≤
          ((m + 2 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (‖c₁‖ * x⁻¹ +
            C_m * x ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ))) := by
        refine hmel_norm.trans ?_
        calc ‖c₁‖ * (((m + 2 : ℕ) : ℝ) * x) ^ (-1 : ℝ) +
              C_m * (((m + 2 : ℕ) : ℝ) * x) ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ))
            ≤ ‖c₁‖ * (((m + 2 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * x⁻¹) +
              C_m * (((m + 2 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) *
                x ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ))) := by
              gcongr
          _ = ((m + 2 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) *
              (‖c₁‖ * x⁻¹ + C_m * x ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ))) := by ring
      have hn_split : ((m + 2 : ℕ) : ℝ)⁻¹ * ((m + 2 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) =
          ((m + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one ((m + 2 : ℕ) : ℝ), ← Real.rpow_add hm_pos]
        norm_num
      calc ‖b (m + 2)‖ / ((m + 2 : ℕ) : ℝ) *
            (x ^ r * ‖landauMellinIntegral ψ r (-1 / 2) (((m + 2 : ℕ) : ℝ) * x)‖)
          ≤ ‖b (m + 2)‖ / ((m + 2 : ℕ) : ℝ) *
              (x ^ r * (((m + 2 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) *
                (‖c₁‖ * x⁻¹ + C_m * x ^ (1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ))))) := by
              gcongr
        _ = ‖b (m + 2)‖ * (((m + 2 : ℕ) : ℝ)⁻¹ * ((m + 2 : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) * M_x := by
              dsimp only [M_x]; rw [div_eq_mul_inv]; ring
        _ = ‖b (m + 2)‖ * ((m + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * M_x := by rw [hn_split]
    refine hterm_le.trans ?_
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (norm_normCoeff_unitary_le_dedekind ψ.character⁻¹.toUnitaryIdealWeight (m + 2))
      (Real.rpow_nonneg hm_pos.le _)) hMx_nn
  set exp_d : ℝ := 1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)
  set γ : ℝ := 1 - exp_d
  have hγ_gt1 : 1 < γ := by
    dsimp only [γ, exp_d, r]
    rw [lt_sub_iff_add_lt]
    have h_eq : (1 : ℝ) + (1 / 2 - (((d + 1 : ℕ) : ℝ) + 1 / 2) / (d : ℝ)) =
        3 / 2 - ((d : ℝ) + 3 / 2) / (d : ℝ) := by push_cast; ring
    have h_gt : (1 : ℝ) < ((d : ℝ) + 3 / 2) / (d : ℝ) := by
      rw [lt_div_iff₀ hd_pos]; linarith
    linarith [h_eq, h_gt]
  let C_tail : ℝ := (2 : ℝ) ^ r * (2 ^ r * C_m * (2 : ℝ) ^ (-exp_d)) *
    (C_K * (2 + 1 / (γ - 1)))
  have hexp_neg : exp_d < 0 := by linarith only [hγ_gt1]
  have hC_tail_pos : 0 < C_tail := by positivity
  refine ⟨C_tail, hC_tail_pos, hsummable, fun {x h x' N} hx2 hh hrh hN hx'1 hx'2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx_half_ge1 : 1 ≤ x / 2 := by linarith
  have hx_half_pos : 0 < x / 2 := by linarith
  let R_rem (y : ℝ) : ℂ :=
    landauMellinIntegral ψ r (-1 / 2) y - c₁ * ((y ^ (-1 : ℝ) : ℝ) : ℂ)
  have hterm_diff_eq : ∀ n : ℕ, N < n →
      realFwdDiff r h (fun y : ℝ ↦
        if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x' =
        (b n / (n : ℂ)) * realFwdDiff r h (fun y : ℝ ↦ (y : ℂ) ^ r * R_rem (n * y)) x' := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hcongr_j : ∀ j ≤ r,
        (if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * (x' + (j : ℝ) * h) : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * (x' + (j : ℝ) * h)) else 0) =
          (b n / (n : ℂ)) * (((x' + (j : ℝ) * h : ℝ) : ℂ) ^ r *
            landauMellinIntegral ψ r (-1 / 2) (n * (x' + (j : ℝ) * h))) := fun j _hj ↦ by
      have hy_pos : 0 < x' + (j : ℝ) * h := by
        have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
        linarith [hx'1]
      simp only [hn1, ↓reduceIte]
      exact hterm_simp n hn1 hy_pos
    have hdiff_1 : realFwdDiff r h (fun y : ℝ ↦
        if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x' =
        (b n / (n : ℂ)) * realFwdDiff r h (fun y : ℝ ↦
          (y : ℂ) ^ r * landauMellinIntegral ψ r (-1 / 2) (n * y)) x' := by
      rw [← realFwdDiff_const_mul, realFwdDiff_def, realFwdDiff_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hcongr_j j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hres_kill : realFwdDiff r h (fun y : ℝ ↦
        (y : ℂ) ^ r * (c₁ * (((n * y : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ))) x' = 0 := by
      have hcongr_res : ∀ j ≤ r,
          ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ r *
            (c₁ * ((((n : ℝ) * (x' + (j : ℝ) * h)) ^ (-1 : ℝ) : ℝ) : ℂ)) =
            (c₁ / (n : ℂ)) * ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ (r - 1) := fun j _hj ↦ by
        have hy_pos : 0 < x' + (j : ℝ) * h := by
          have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
          linarith [hx'1]
        have hy_ne : ((x' + (j : ℝ) * h : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hy_pos.ne'
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Real.rpow_neg_one, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_inv, Complex.ofReal_natCast, ← pow_sub_one_mul (by omega : r ≠ 0)]
        field_simp [hn_ne, hy_ne]
      have hfd_eq : realFwdDiff r h (fun y : ℝ ↦
          (y : ℂ) ^ r * (c₁ * (((n * y : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ))) x' =
          realFwdDiff r h (fun y : ℝ ↦ (c₁ / (n : ℂ)) * (y : ℂ) ^ (r - 1)) x' := by
        rw [realFwdDiff_def, realFwdDiff_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hcongr_res j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [hfd_eq, realFwdDiff_const_mul, realFwdDiff_pow_eq_zero_of_lt (by omega : r - 1 < r),
        mul_zero]
    rw [hdiff_1]
    congr 1
    have hsplit_fn : (fun y : ℝ ↦ (y : ℂ) ^ r * R_rem (n * y)) =
        fun y : ℝ ↦ (y : ℂ) ^ r * landauMellinIntegral ψ r (-1 / 2) (n * y) -
          (y : ℂ) ^ r * (c₁ * (((n * y : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)) := by
      ext y; dsimp only [R_rem]; ring
    rw [hsplit_fn, realFwdDiff_sub, hres_kill, sub_zero]
  have hterm_norm_le : ∀ n : ℕ, N < n →
      ‖(b n / (n : ℂ)) * realFwdDiff r h (fun y : ℝ ↦ (y : ℂ) ^ r * R_rem (n * y)) x'‖ ≤
        ((2 : ℝ) ^ r * (2 ^ r * C_m * (2 : ℝ) ^ (-exp_d))) *
          x ^ ((r : ℝ) + exp_d) * (‖b n‖ * (n : ℝ) ^ (-γ)) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_bd : ∀ j ≤ r,
        ‖((x' + (j : ℝ) * h : ℝ) : ℂ) ^ r * R_rem ((n : ℝ) * (x' + (j : ℝ) * h))‖ ≤
          (2 ^ r * C_m * (2 : ℝ) ^ (-exp_d)) * x ^ ((r : ℝ) + exp_d) *
            (n : ℝ) ^ exp_d := fun j hj ↦ by
      have hy_lo : x / 2 ≤ x' + (j : ℝ) * h := by
        have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
        linarith [hx'1]
      have hy_hi : x' + (j : ℝ) * h ≤ 2 * x := by
        have hj_le : (j : ℝ) * h ≤ (r : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le
        linarith [hx'2]
      have hy_pos : 0 < x' + (j : ℝ) * h := lt_of_lt_of_le hx_half_pos hy_lo
      have hny1 : 1 ≤ (n : ℝ) * (x' + (j : ℝ) * h) := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith [hx_half_ge1]
      have hny_pos : 0 < (n : ℝ) * (x' + (j : ℝ) * h) := zero_lt_one.trans_le hny1
      have hmel := hmel_bd (y := (n : ℝ) * (x' + (j : ℝ) * h)) hny1
      rw [hres_sum_eq hny_pos] at hmel
      have hrpow_le : ((n : ℝ) * (x' + (j : ℝ) * h)) ^ exp_d ≤ ((n : ℝ) * (x / 2)) ^ exp_d :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hn_pos hx_half_pos)
          (mul_le_mul_of_nonneg_left hy_lo hn_pos.le) hexp_neg.le
      have hpow_split : ((n : ℝ) * (x / 2)) ^ exp_d =
          (2 : ℝ) ^ (-exp_d) * x ^ exp_d * (n : ℝ) ^ exp_d := by
        rw [Real.mul_rpow hn_pos.le hx_half_pos.le, div_eq_mul_inv,
          Real.mul_rpow hx_pos.le (by positivity), ← Real.rpow_neg_one (2 : ℝ),
          ← Real.rpow_mul two_pos.le, neg_one_mul]
        ring
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
      calc (x' + (j : ℝ) * h) ^ r * ‖R_rem ((n : ℝ) * (x' + (j : ℝ) * h))‖
          ≤ (2 * x) ^ r * (C_m * ((n : ℝ) * (x' + (j : ℝ) * h)) ^ exp_d) := by
            gcongr
        _ ≤ (2 * x) ^ r * (C_m * ((n : ℝ) * (x / 2)) ^ exp_d) := by gcongr
        _ = (2 ^ r * C_m * (2 : ℝ) ^ (-exp_d)) * (x ^ (r : ℝ) * x ^ exp_d) * (n : ℝ) ^ exp_d := by
            rw [mul_pow, hpow_split, Real.rpow_natCast]; ring
        _ = (2 ^ r * C_m * (2 : ℝ) ^ (-exp_d)) * x ^ ((r : ℝ) + exp_d) * (n : ℝ) ^ exp_d := by
            rw [← Real.rpow_add hx_pos]
    have hfd_bd := norm_realFwdDiff_le h
      (fun y : ℝ ↦ (y : ℂ) ^ r * R_rem (n * y)) x'
      ((2 ^ r * C_m * (2 : ℝ) ^ (-exp_d)) * x ^ ((r : ℝ) + exp_d) * (n : ℝ) ^ exp_d)
      hj_bd
    rw [norm_mul, norm_div, Complex.norm_natCast]
    calc (‖b n‖ / (n : ℝ)) *
          ‖realFwdDiff r h (fun y : ℝ ↦ (y : ℂ) ^ r * R_rem (n * y)) x'‖
        ≤ (‖b n‖ / (n : ℝ)) * ((2 : ℝ) ^ r *
            ((2 ^ r * C_m * (2 : ℝ) ^ (-exp_d)) * x ^ ((r : ℝ) + exp_d) * (n : ℝ) ^ exp_d)) := by
          gcongr
      _ = ((2 : ℝ) ^ r * (2 ^ r * C_m * (2 : ℝ) ^ (-exp_d))) *
            x ^ ((r : ℝ) + exp_d) * (‖b n‖ * ((n : ℝ)⁻¹ * (n : ℝ) ^ exp_d)) := by
          rw [div_eq_mul_inv]; ring
      _ = ((2 : ℝ) ^ r * (2 ^ r * C_m * (2 : ℝ) ^ (-exp_d))) *
            x ^ ((r : ℝ) + exp_d) * (‖b n‖ * (n : ℝ) ^ (-γ)) := by
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos,
            show (-1 : ℝ) + exp_d = -γ by dsimp only [γ]; ring]
  have habel := abel_tsum_tail_rpow_neg_le
    (fun m ↦ Nat.cast_nonneg (dedekindZetaCoeff K m)) hS_K hγ_gt1 hN
  have hsum_norm : Summable (fun n : ℕ ↦
      if N < n then ‖realFwdDiff r h (fun y : ℝ ↦
        if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x'‖ else 0) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
      (habel.1.mul_left (((2 : ℝ) ^ r * (2 ^ r * C_m * (2 : ℝ) ^ (-exp_d))) *
        x ^ ((r : ℝ) + exp_d)))
    by_cases hn : N < n
    · simp only [hn, ↓reduceIte, hterm_diff_eq n hn]
      exact (hterm_norm_le n hn).trans (by
        gcongr; exact norm_normCoeff_unitary_le_dedekind _ n)
    · simp [hn]
  have hnorm_if : (fun n : ℕ ↦ ‖if N < n then realFwdDiff r h (fun y : ℝ ↦
        if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x' else 0‖) =
      fun n : ℕ ↦ if N < n then ‖realFwdDiff r h (fun y : ℝ ↦
        if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x'‖ else 0 := by
    ext n; split_ifs <;> simp
  have hsum_norm' : Summable (fun n : ℕ ↦ ‖if N < n then realFwdDiff r h (fun y : ℝ ↦
        if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x' else 0‖) := by
    rwa [hnorm_if]
  refine (norm_tsum_le_tsum_norm hsum_norm').trans ?_
  have htsum_le : ∑' n : ℕ, (if N < n then ‖realFwdDiff r h (fun y : ℝ ↦
        if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x'‖ else 0) ≤
      ∑' n : ℕ, (((2 : ℝ) ^ r * (2 ^ r * C_m * (2 : ℝ) ^ (-exp_d))) *
        x ^ ((r : ℝ) + exp_d)) *
        (if N < n then (dedekindZetaCoeff K n : ℝ) * (n : ℝ) ^ (-γ) else 0) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_norm
      (habel.1.mul_left _)
    by_cases hn : N < n
    · simp only [hn, ↓reduceIte, hterm_diff_eq n hn]
      exact (hterm_norm_le n hn).trans (by
        gcongr; exact norm_normCoeff_unitary_le_dedekind _ n)
    · simp [hn]
  rw [hnorm_if]
  refine htsum_le.trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left habel.2 (by positivity)).trans_eq ?_
  have hexp1 : (r : ℝ) + exp_d = (r : ℝ) + 1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ) := by
    dsimp only [exp_d]; ring
  have hexp2 : 1 - γ = -1 / 2 - 3 / (2 * (d : ℝ)) := by
    dsimp only [γ, exp_d, r]; push_cast; field_simp; ring
  rw [hexp1, hexp2]
  dsimp only [C_tail]
  ring

/-- Contour shift from `σ = -1/2` to `σ₀ = 1/2 + 1/(2d)` for the `1 ≤ n ≤ N` Riesz-sum terms
after applying `realFwdDiff r h` and reducing `rieszDenom r` to `rieszDenom 0` via
iterated integrals. -/
theorem landau_sum_small_n_bound
    {K : Type*} [Field K] [NumberField K] (hd : 2 ≤ Module.finrank ℚ K)
    (ψ : PrimitiveRayClassCharacter K) :
    let r : ℕ := Module.finrank ℚ K + 1
    let d : ℝ := Module.finrank ℚ K
    ∃ C_sm : ℝ, 0 < C_sm ∧
      ∀ {x h x' : ℝ} {N : ℕ}, 2 ≤ x → 0 < h → (r : ℝ) * h ≤ x / 2 → 1 ≤ N →
        x - (r : ℝ) * h ≤ x' → x' ≤ x →
        ‖∑ n ∈ Finset.Icc 1 N,
          realFwdDiff r h (fun y : ℝ ↦
            if 1 ≤ n then
              ((normCoeff K ψ.character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n /
                  (n : ℂ) ^ (r + 1)) *
                ((n * y : ℝ) : ℂ) ^ r *
                landauMellinIntegral ψ r (-1 / 2) (n * y)
            else 0) x'‖ ≤
          C_sm * h ^ r *
            (1 + Real.log N +
              x ^ (1 / 2 - 1 / (2 * d)) * (N : ℝ) ^ (1 / 2 - 1 / (2 * d))) := by
  classical
  dsimp only
  set d : ℕ := Module.finrank ℚ K
  let r : ℕ := d + 1
  have hr : 1 ≤ r := by omega
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  set σ₀ : ℝ := 1 / 2 + 1 / (2 * (d : ℝ))
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_lt : σ₀ < 1 := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [σ₀]; linarith
  have hσ_ne0 : ∀ j : ℕ, j ≤ 0 → σ₀ ≠ -(j : ℝ) := fun j hj ↦ by
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0; simp [hσ₀_pos.ne']
  have hσ'_ne0 : ∀ j : ℕ, j ≤ 0 → (-1 / 2 : ℝ) ≠ -(j : ℝ) := fun j hj ↦ by
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0; norm_num
  have hp0 : (d : ℝ) * (1 / 2 - σ₀) - ((0 : ℕ) + 1 : ℝ) < -1 := by
    dsimp only [σ₀]
    have hmul : (d : ℝ) * (1 / 2 - (1 / 2 + 1 / (2 * (d : ℝ)))) = -1 / 2 := by
      field_simp [hd_pos.ne']; ring
    rw [hmul]; norm_num
  have hp0' : 0 ≤ (d : ℝ) * (1 / 2 - (-1 / 2 : ℝ)) - ((0 : ℕ) + 1 : ℝ) := by
    have : (d : ℝ) * (1 / 2 - (-1 / 2 : ℝ)) - ((0 : ℕ) + 1 : ℝ) = (d : ℝ) - 1 := by ring
    linarith
  obtain ⟨C₀, hC₀_pos, hmel0_bd⟩ :=
    exists_landauMellinIntegral_bound ψ 0 (σ := σ₀) (σ' := -1 / 2)
      (by linarith) hσ₀_lt hσ_ne0 hσ'_ne0 hp0 hp0'
  set S₀ : Finset ℂ := ((Finset.range 1).filter
    (fun j : ℕ ↦ (-1 / 2 : ℝ) < -(j : ℝ) ∧ -(j : ℝ) < σ₀)).image (fun j : ℕ ↦ -(j : ℂ))
  have hS₀ : S₀ = {0} := by
    ext z
    simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨j, ⟨hj, _⟩, rfl⟩
      have : j = 0 := by omega
      subst this; simp
    · rintro rfl
      refine ⟨0, ⟨Nat.zero_lt_one, by norm_num, ?_⟩, by simp⟩
      simpa using hσ₀_pos
  let W₀ : ℂ := (rayClassLFunctionData ψ).feFactor 0
  have hmel0_norm : ∀ {y : ℝ}, 1 ≤ y →
      ‖landauMellinIntegral ψ 0 σ₀ y‖ ≤
        ‖W₀‖ + C₀ * y ^ (1 / 2 - 1 / (2 * (d : ℝ))) := fun {y} hy ↦ by
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hbd := hmel0_bd (y := y) hy
    have hres0 :
        (∑ ρ ∈ S₀, TauCeti.Contour.residue
          (fun s : ℂ ↦ (rayClassLFunctionData ψ).feFactor s * (y : ℂ) ^ s / rieszDenom 0 s)
          ρ) = W₀ := by
      rw [hS₀, Finset.sum_singleton]
      have hres := residue_feFactor_mul_cpow_div_rieszDenom ψ
        (Finset.mem_range.mpr Nat.zero_lt_one) hy_pos
      simpa [W₀] using hres
    rw [hres0] at hbd
    have hpow_eq : (1 / 2 : ℝ) - ((0 : ℕ) + 1 / 2) / (d : ℝ) = 1 / 2 - 1 / (2 * (d : ℝ)) := by
      simp [div_eq_mul_inv]; ring
    rw [hpow_eq] at hbd
    calc ‖landauMellinIntegral ψ 0 σ₀ y‖
        = ‖W₀ + (landauMellinIntegral ψ 0 σ₀ y - W₀)‖ := by ring_nf
      _ ≤ ‖W₀‖ + ‖landauMellinIntegral ψ 0 σ₀ y - W₀‖ := norm_add_le _ _
      _ ≤ ‖W₀‖ + C₀ * y ^ (1 / 2 - 1 / (2 * (d : ℝ))) := by gcongr
  obtain ⟨_, c₂, T_fe, _, hc₂, hT_fe, hfe_bd⟩ :=
    exists_feFactor_strip_bounds_rayClass ψ σ₀ σ₀
  obtain ⟨C_K, hCK_pos, hS_K⟩ := exists_sum_dedekindZetaCoeff_Icc_le K
  let b : ℕ → ℂ := ⇑(normCoeff K ψ.character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction)
  have hriesz_split : ∀ (s : ℂ),
      rieszDenom r s = rieszDenom 0 s * ∏ j ∈ Finset.Icc 1 r, (s + (j : ℂ)) := fun s ↦ by
    rw [rieszDenom_def, rieszDenom_def, Finset.range_one, Finset.prod_singleton,
      Nat.cast_zero, add_zero]
    rw [show Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.prod_insert (by simp)]
    simp
  have hker_int : ∀ (m : ℕ) (n : ℕ), 1 ≤ n →
      Integrable (fun t : ℝ ↦
        ((2 * π : ℝ) : ℂ)⁻¹ *
          ((n : ℂ) ^ r * ((rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
            (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) /
            rieszDenom m ((σ₀ : ℂ) + (t : ℂ) * I)))) := fun m n hn ↦ by
    have hcomp : Continuous (fun t : ℝ ↦ (σ₀ : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hfe_c : Continuous (fun t : ℝ ↦
        (rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I)) :=
      ContinuousOn.comp_continuous (s := {s : ℂ | s.re < 1}) (fun s hs ↦
        (PaperLib.LSeries.analyticAt_rayClassFeFactor_of_re_lt_one
          ψ hs).continuousAt.continuousWithinAt)
        hcomp (fun t ↦ by
          rw [Set.mem_ofPred_eq]
          have hre : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
          linarith [hσ₀_lt])
    have hcp_c : Continuous (fun t : ℝ ↦ (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) := by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (fun t : ℝ ↦ (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ Complex.exp (Complex.log (n : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * I)) := by
        ext t; rw [Complex.cpow_def_of_ne_zero hn_ne]
      rw [heq]
      exact (continuous_const.mul hcomp).cexp
    have hr_ana : ∀ s : ℂ, AnalyticAt ℂ (rieszDenom m) s := fun s ↦ by
      have heq : rieszDenom m = ∏ j ∈ Finset.range (m + 1), (fun z : ℂ ↦ z + (j : ℂ)) := by
        ext z; rw [rieszDenom_def, Finset.prod_apply]
      rw [heq]
      exact Finset.analyticAt_prod _ fun _ _ ↦ analyticAt_id.add analyticAt_const
    have hden_c : Continuous (fun t : ℝ ↦ rieszDenom m ((σ₀ : ℂ) + (t : ℂ) * I)) :=
      (continuous_iff_continuousAt.mpr fun s ↦ (hr_ana s).continuousAt).comp hcomp
    have hden_ne : ∀ t : ℝ, rieszDenom m ((σ₀ : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 ↦ by
      obtain ⟨j, _, hj⟩ := (rieszDenom_eq_zero_iff m _).mp h0
      have hre : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
      rw [hj] at hre
      simp only [neg_re, natCast_re] at hre
      linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity, hσ₀_pos]
    have hcont : Continuous (fun t : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ((n : ℂ) ^ r * ((rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
          (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) /
          rieszDenom m ((σ₀ : ℂ) + (t : ℂ) * I)))) :=
      continuous_const.mul (continuous_const.mul ((hfe_c.mul hcp_c).div hden_c hden_ne))
    have hT₀_pos : 0 < T_fe := zero_lt_one.trans_le hT_fe
    obtain ⟨M_c, hM_c⟩ := (isCompact_Icc (a := -T_fe) (b := T_fe)).exists_bound_of_continuousOn
      hcont.continuousOn
    let C_int : ℝ := (2 * π)⁻¹ * (n : ℝ) ^ r * (c₂ * (n : ℝ) ^ σ₀)
    have hbd : ∀ t : ℝ, T_fe ≤ |t| →
        ‖((2 * π : ℝ) : ℂ)⁻¹ *
          ((n : ℂ) ^ r * ((rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
            (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) /
            rieszDenom m ((σ₀ : ℂ) + (t : ℂ) * I)))‖ ≤ C_int * |t| ^ (-3 / 2 : ℝ) := by
      intro t ht
      have ht1 : 1 ≤ |t| := hT_fe.trans ht
      have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
      have hfe := (hfe_bd σ₀ ⟨le_rfl, le_rfl⟩ t ht).2
      have hexp_fe : (d : ℝ) * (1 / 2 - σ₀) = -1 / 2 := by
        dsimp only [σ₀]; field_simp [hd_pos.ne']; ring
      rw [hexp_fe] at hfe
      have hden : |t| ^ (m + 1 : ℕ) ≤ ‖rieszDenom m ((σ₀ : ℂ) + (t : ℂ) * I)‖ := by
        simpa using norm_rieszDenom_ge_pow_abs_im m ((σ₀ : ℂ) + (t : ℂ) * I)
      have hden_ge1 : |t| ≤ ‖rieszDenom m ((σ₀ : ℂ) + (t : ℂ) * I)‖ := by
        refine le_trans ?_ hden
        exact le_self_pow₀ ht1 (Nat.succ_ne_zero m)
      have hcp_norm : ‖(n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)‖ = (n : ℝ) ^ σ₀ := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_pow, Complex.norm_natCast, hcp_norm]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hfe (by positivity))
          ht_pos hden_ge1) (by positivity)) (by positivity)).trans_eq ?_
      calc (2 * π)⁻¹ * ((n : ℝ) ^ r *
            (c₂ * |t| ^ (-1 / 2 : ℝ) * (n : ℝ) ^ σ₀ / |t|))
          = C_int * (|t| ^ (-1 / 2 : ℝ) * |t|⁻¹) := by
            dsimp only [C_int]; ring
        _ = C_int * (|t| ^ (-1 / 2 : ℝ) * |t| ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]
        _ = C_int * |t| ^ (-3 / 2 : ℝ) := by
            rw [← Real.rpow_add ht_pos, show (-1 / 2 : ℝ) + -1 = -3 / 2 by norm_num]
    let g_dom (t : ℝ) : ℝ := if |t| ≤ T_fe then M_c else max C_int 0 * |t| ^ (-3 / 2 : ℝ)
    have hg_Icc : IntegrableOn g_dom (Set.Icc (-T_fe) T_fe) :=
      (continuousOn_const (c := M_c)).integrableOn_Icc.congr_fun
        (fun t ht ↦ by simp [g_dom, abs_le.mpr ⟨ht.1, ht.2⟩]) measurableSet_Icc
    have hIoi : IntegrableOn (fun t : ℝ ↦ max C_int 0 * t ^ (-3 / 2 : ℝ)) (Set.Ioi T_fe) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hT₀_pos).const_mul (max C_int 0)
    have hIio : IntegrableOn (fun t : ℝ ↦ max C_int 0 * |t| ^ (-3 / 2 : ℝ)) (Set.Iio (-T_fe)) := by
      have hcomp_i : IntegrableOn (fun t : ℝ ↦ max C_int 0 * (-t) ^ (-3 / 2 : ℝ))
          (Set.Iio (-T_fe)) :=
        hIoi.comp_neg.mono_set fun t ht ↦ by
          rw [Set.mem_Iio] at ht; change T_fe < -t; linarith
      exact hcomp_i.congr_fun (fun t ht ↦ by
        rw [Set.mem_Iio] at ht; rw [abs_of_neg (by linarith)]) measurableSet_Iio
    have hIoi_abs : IntegrableOn (fun t : ℝ ↦ max C_int 0 * |t| ^ (-3 / 2 : ℝ))
        (Set.Ioi T_fe) :=
      hIoi.congr_fun (fun t ht ↦ by rw [abs_of_pos (lt_trans hT₀_pos ht)]) measurableSet_Ioi
    have hcomp_eq : (Set.Icc (-T_fe) T_fe)ᶜ = Set.Iio (-T_fe) ∪ Set.Ioi T_fe := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and, not_le]
      constructor
      · intro h; by_cases ht : t < -T_fe
        · exact Or.inl ht
        · exact Or.inr (h (le_of_not_gt ht))
      · rintro (h | h) h1
        · linarith
        · exact h
    have hg_compl : IntegrableOn g_dom (Set.Icc (-T_fe) T_fe)ᶜ := by
      rw [hcomp_eq]
      refine (hIio.congr_fun (fun t ht ↦ ?_) measurableSet_Iio).union
        (hIoi_abs.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi)
      · rw [Set.mem_Iio] at ht
        have hlt : T_fe < |t| := by rw [abs_of_neg (by linarith)]; linarith
        simp [g_dom, not_le.mpr hlt]
      · rw [Set.mem_Ioi] at ht
        have hlt : T_fe < |t| := by rw [abs_of_pos (lt_trans hT₀_pos ht)]; exact ht
        simp [g_dom, not_le.mpr hlt]
    have hg_int : Integrable g_dom := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-T_fe) T_fe)]
      exact hg_Icc.union hg_compl
    refine hg_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    dsimp only [g_dom]
    split_ifs with ht
    · exact hM_c t (abs_le.mp ht)
    · exact (hbd t (not_le.mp ht).le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg t) _))
  set γ₁ : ℝ := 1 / 2 + 1 / (2 * (d : ℝ))
  have hγ₁_nn : 0 ≤ γ₁ := by dsimp only [γ₁]; positivity
  have hγ₁_lt1 : γ₁ < 1 := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [γ₁]; linarith
  let C_sm : ℝ :=
    (2 * ‖W₀‖ * C_K) + (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * C_K * (1 + 1 / (1 - γ₁)))
  have hC_sm_pos : 0 < C_sm := by
    have h1 : 0 ≤ 2 * ‖W₀‖ * C_K := by positivity
    have h2 : 0 < C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * C_K * (1 + 1 / (1 - γ₁)) := by
      have : 0 < 1 - γ₁ := sub_pos.mpr hγ₁_lt1
      positivity
    linarith
  refine ⟨C_sm, hC_sm_pos, fun {x h x' N} hx2 hh hrh hN hx'1 hx'2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx'_ge1 : 1 ≤ x' := by linarith [hx'1, hrh]
  have hx'_pos : 0 < x' := zero_lt_one.trans_le hx'_ge1
  have hterm_bd : ∀ n ∈ Finset.Icc 1 N,
      ‖realFwdDiff r h (fun y : ℝ ↦
        if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x'‖ ≤
        (2 * ‖W₀‖ * h ^ r) * (‖b n‖ * (n : ℝ)⁻¹) +
          (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * h ^ r *
            x ^ (1 / 2 - 1 / (2 * (d : ℝ)))) * (‖b n‖ * (n : ℝ) ^ (-γ₁)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let K_n (t : ℝ) : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
      ((n : ℂ) ^ r * ((rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
        (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) / rieszDenom r ((σ₀ : ℂ) + (t : ℂ) * I)))
    let K'_n (t : ℝ) : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
      ((n : ℂ) ^ r * ((rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
        (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) / rieszDenom 0 ((σ₀ : ℂ) + (t : ℂ) * I)))
    have hK_int : Integrable K_n := hker_int r n hn1
    have hK'_int : Integrable K'_n := hker_int 0 n hn1
    have hterm_eq : ∀ j ≤ r,
        (if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) *
            ((n * (x' + (j : ℝ) * h) : ℝ) : ℂ) ^ r *
            landauMellinIntegral ψ r (-1 / 2) (n * (x' + (j : ℝ) * h)) else 0) =
          (b n / (n : ℂ) ^ (r + 1)) *
            ((∫ t : ℝ, K_n t *
                ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ))) -
              (n : ℂ) ^ r * (W₀ / (r.factorial : ℂ)) *
                ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ r) := by
      intro j _hj
      set y : ℝ := x' + (j : ℝ) * h
      have hy_ge1 : 1 ≤ y := by
        have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
        linarith [hx'_ge1]
      have hy_pos : 0 < y := zero_lt_one.trans_le hy_ge1
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
      have hny_pos : 0 < (n : ℝ) * y := mul_pos hn_pos hy_pos
      simp only [hn1, ↓reduceIte]
      rw [landauMellinIntegral_sub_neg_half ψ (le_refl (d + 1)) hσ₀_pos hσ₀_lt hny_pos]
      have hmel_eq : ((n * y : ℝ) : ℂ) ^ r * landauMellinIntegral ψ r σ₀ (n * y) =
          ∫ t : ℝ, K_n t * (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ)) := by
        rw [landauMellinIntegral_def]
        have hny_cast : ((n * y : ℝ) : ℂ) ^ r = (n : ℂ) ^ r * (y : ℂ) ^ r := by
          rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow]
        have hpull : (n : ℂ) ^ r * (y : ℂ) ^ r *
            (((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
              (rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
                ((n * y : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) /
                rieszDenom r ((σ₀ : ℂ) + (t : ℂ) * I)) =
            ∫ t : ℝ, (y : ℂ) ^ r * (((2 * π : ℝ) : ℂ)⁻¹ * ((n : ℂ) ^ r *
              ((rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
                ((n * y : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) /
                rieszDenom r ((σ₀ : ℂ) + (t : ℂ) * I)))) := by
          rw [mul_left_comm ((n : ℂ) ^ r * (y : ℂ) ^ r), ← mul_assoc,
            ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          ring
        rw [hny_cast, hpull]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        have hcp1 : ((n * y : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) =
            (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hn_pos.le,
            Complex.ofReal_natCast]
        have hcp2 : (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ)) =
            (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ r := by
          rw [Complex.cpow_add _ _ hy_ne, Complex.cpow_natCast]
        rw [hcp1, hcp2]
        dsimp only [K_n]
        ring
      have hsplit : (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
          (landauMellinIntegral ψ r σ₀ (n * y) -
            (rayClassLFunctionData ψ).feFactor 0 / (r.factorial : ℂ)) =
          (b n / (n : ℂ) ^ (r + 1)) *
            (((n * y : ℝ) : ℂ) ^ r * landauMellinIntegral ψ r σ₀ (n * y) -
              ((n * y : ℝ) : ℂ) ^ r * (W₀ / (r.factorial : ℂ))) := by
        dsimp only [W₀]; ring
      rw [hsplit, hmel_eq]
      have hny_cast : ((n * y : ℝ) : ℂ) ^ r = (n : ℂ) ^ r * (y : ℂ) ^ r := by
        rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow]
      rw [hny_cast]
      ring
    have hdiff_eq :
        realFwdDiff r h (fun y : ℝ ↦
          if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
            landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x' =
          (b n / (n : ℂ) ^ (r + 1)) *
            (realFwdDiff r h (fun y : ℝ ↦
                ∫ t : ℝ, K_n t * (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ))) x' -
              (n : ℂ) ^ r * (W₀ / (r.factorial : ℂ)) *
                realFwdDiff r h (fun y : ℝ ↦ (y : ℂ) ^ r) x') := by
      have hfd1 : realFwdDiff r h (fun y : ℝ ↦
            if 1 ≤ n then (b n / (n : ℂ) ^ (r + 1)) * ((n * y : ℝ) : ℂ) ^ r *
              landauMellinIntegral ψ r (-1 / 2) (n * y) else 0) x' =
          realFwdDiff r h (fun y : ℝ ↦
            (b n / (n : ℂ) ^ (r + 1)) *
              ((∫ t : ℝ, K_n t * (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ))) -
                (n : ℂ) ^ r * (W₀ / (r.factorial : ℂ)) * (y : ℂ) ^ r)) x' := by
        rw [realFwdDiff_def, realFwdDiff_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hterm_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [hfd1, realFwdDiff_const_mul, realFwdDiff_sub, realFwdDiff_const_mul]
    have hpole_term : (b n / (n : ℂ) ^ (r + 1)) *
        ((n : ℂ) ^ r * (W₀ / (r.factorial : ℂ)) *
          realFwdDiff r h (fun y : ℝ ↦ (y : ℂ) ^ r) x') =
        (b n / (n : ℂ)) * W₀ * (h : ℂ) ^ r := by
      rw [realFwdDiff_pow_self, pow_succ]
      have hrfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
      have hnr_ne : (n : ℂ) ^ r ≠ 0 := pow_ne_zero r hn_ne
      field_simp [hn_ne, hnr_ne, hrfac]
    have hint_part :
        realFwdDiff r h (fun y : ℝ ↦
            ∫ t : ℝ, K_n t * (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ))) x' =
          (n : ℂ) ^ r * iterIntervalIntegral r h
            (fun u : ℝ ↦ landauMellinIntegral ψ 0 σ₀ (n * u)) x' := by
      have hF_int : ∀ j ≤ r, Integrable (fun t : ℝ ↦
          K_n t * ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ))) := by
        intro j _
        have hy_pos : 0 < x' + (j : ℝ) * h := by
          have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
          linarith [hx'_pos]
        have heq : (fun t : ℝ ↦
            K_n t * ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ))) =
            fun t : ℝ ↦
              (((x' + (j : ℝ) * h : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) *
                ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ r) * K_n t := by
          ext t
          rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy_pos.ne'), Complex.cpow_natCast,
            mul_comm]
        rw [heq]
        refine hK_int.bdd_mul (c := (x' + (j : ℝ) * h) ^ (σ₀ + (r : ℝ))) ?_ ?_
        · have hcomp : Continuous (fun t : ℝ ↦ (σ₀ : ℂ) + (t : ℂ) * I) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          have hcp : Continuous (fun t : ℝ ↦
              ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) := by
            have heq2 : (fun t : ℝ ↦
                  ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) =
                fun t : ℝ ↦ Complex.exp (Complex.log ((x' + (j : ℝ) * h : ℝ) : ℂ) *
                  ((σ₀ : ℂ) + (t : ℂ) * I)) := by
              ext t
              rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne')]
            rw [heq2]
            exact (continuous_const.mul hcomp).cexp
          exact (hcp.mul continuous_const).aestronglyMeasurable
        · refine Eventually.of_forall fun t ↦ le_of_eq ?_
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hy_pos.le]
          have hre : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
          rw [hre, ← Real.rpow_natCast (x' + (j : ℝ) * h) r, ← Real.rpow_add hy_pos]
      rw [realFwdDiff_integral_swap h x'
        (fun y t ↦ K_n t * (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ))) hF_int]
      have hcongr_t : (fun t : ℝ ↦
            realFwdDiff r h (fun y : ℝ ↦ K_n t * (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I + (r : ℂ)))
              x') =
          fun t : ℝ ↦ K'_n t * iterIntervalIntegral r h
            (fun u : ℝ ↦ (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) x' := by
        ext t
        rw [realFwdDiff_const_mul, realFwdDiff_cpow_eq_integral hr hh hx'_pos]
        dsimp only [K_n, K'_n]
        have hden_ne : ∏ j ∈ Finset.Icc 1 r, ((σ₀ : ℂ) + (t : ℂ) * I + (j : ℂ)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun j hj h0 ↦ ?_
          have hre := congrArg Complex.re h0
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, natCast_re, zero_re] at hre
          linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity, hσ₀_pos]
        rw [hriesz_split ((σ₀ : ℂ) + (t : ℂ) * I)]
        field_simp [hden_ne]
      rw [hcongr_t, iterIntervalIntegral_cpow_swap r hh hx'_pos hσ₀_pos.le K'_n hK'_int]
      have hinner : ∀ u ∈ Set.Icc x' (x' + (r : ℝ) * h),
          (∫ t : ℝ, K'_n t * (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) =
            (n : ℂ) ^ r * landauMellinIntegral ψ 0 σ₀ (n * u) := fun u _hu ↦ by
        rw [landauMellinIntegral_def, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        have hcp : (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) * (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) =
            ((n * u : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hn_pos.le,
            Complex.ofReal_natCast]
        dsimp only [K'_n]
        calc ((2 * π : ℝ) : ℂ)⁻¹ *
              ((n : ℂ) ^ r * ((rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
                (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) / rieszDenom 0 ((σ₀ : ℂ) + (t : ℂ) * I))) *
              (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)
            = (n : ℂ) ^ r * (((2 * π : ℝ) : ℂ)⁻¹ *
                ((rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
                  ((n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) * (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) /
                  rieszDenom 0 ((σ₀ : ℂ) + (t : ℂ) * I))) := by ring
          _ = (n : ℂ) ^ r * (((2 * π : ℝ) : ℂ)⁻¹ *
                ((rayClassLFunctionData ψ).feFactor ((σ₀ : ℂ) + (t : ℂ) * I) *
                  ((n * u : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) /
                  rieszDenom 0 ((σ₀ : ℂ) + (t : ℂ) * I))) := by rw [hcp]
      have hcongr_iter : ∀ (m : ℕ) (y₀ : ℝ),
          x' ≤ y₀ → y₀ + (m : ℝ) * h ≤ x' + (r : ℝ) * h →
          iterIntervalIntegral m h
              (fun u : ℝ ↦ ∫ t : ℝ, K'_n t * (u : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) y₀ =
            iterIntervalIntegral m h
              (fun u : ℝ ↦ (n : ℂ) ^ r * landauMellinIntegral ψ 0 σ₀ (n * u)) y₀ := by
        intro m
        induction m with
        | zero =>
            intro y₀ hy1 hy2
            simp only [iterIntervalIntegral_zero]
            exact hinner y₀ ⟨hy1, by simpa using hy2⟩
        | succ m ih_m =>
            intro y₀ hy1 hy2
            simp only [iterIntervalIntegral_succ]
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [Set.uIcc_of_le hh.le] at hu
            exact ih_m (y₀ + u) (by linarith [hu.1]) (by push_cast at hy2 ⊢; linarith [hu.2])
      rw [hcongr_iter r x' le_rfl le_rfl]
      clear hcongr_iter
      suffices hpull : ∀ (m : ℕ) (g : ℝ → ℂ) (y₀ : ℝ),
          iterIntervalIntegral m h (fun u ↦ (n : ℂ) ^ r * g u) y₀ =
            (n : ℂ) ^ r * iterIntervalIntegral m h g y₀ from hpull r _ x'
      intro m g
      induction m with
      | zero => intro y₀; simp [iterIntervalIntegral_zero]
      | succ m ih_m =>
          intro y₀
          simp only [iterIntervalIntegral_succ]
          simp_rw [ih_m]
          rw [intervalIntegral.integral_const_mul]
    rw [hdiff_eq, mul_sub, hpole_term, hint_part]
    have hsplit_nr : (b n / (n : ℂ) ^ (r + 1)) * ((n : ℂ) ^ r *
        iterIntervalIntegral r h (fun u : ℝ ↦ landauMellinIntegral ψ 0 σ₀ (n * u)) x') =
        (b n / (n : ℂ)) *
          iterIntervalIntegral r h (fun u : ℝ ↦ landauMellinIntegral ψ 0 σ₀ (n * u)) x' := by
      rw [pow_succ]; field_simp [hn_ne]
    rw [hsplit_nr]
    let M_n : ℝ := ‖W₀‖ + C₀ * (2 * x) ^ (1 / 2 - 1 / (2 * (d : ℝ))) *
      (n : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ)))
    have hiter_bd : ‖iterIntervalIntegral r h
        (fun u : ℝ ↦ landauMellinIntegral ψ 0 σ₀ (n * u)) x'‖ ≤ h ^ r * M_n := by
      refine norm_iterIntervalIntegral_le r hh.le _ fun u hu ↦ ?_
      have hu_lo : x / 2 ≤ u := by linarith [hx'1, hrh, hu.1]
      have hu_hi : u ≤ 2 * x := by
        have : (r : ℝ) * h ≤ x := by linarith
        linarith [hx'2, hu.2]
      have hnu1 : 1 ≤ (n : ℝ) * u := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hx_half : 1 ≤ x / 2 := by linarith
        nlinarith
      refine (hmel0_norm hnu1).trans ?_
      rw [Real.mul_rpow hn_pos.le (by linarith : 0 ≤ u)]
      have hexp_pos : 0 ≤ 1 / 2 - 1 / (2 * (d : ℝ)) := by
        have : 1 / (2 * (d : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have h1 : u ^ (1 / 2 - 1 / (2 * (d : ℝ))) ≤ (2 * x) ^ (1 / 2 - 1 / (2 * (d : ℝ))) :=
        Real.rpow_le_rpow (by linarith) hu_hi hexp_pos
      dsimp only [M_n]
      calc ‖W₀‖ + C₀ * ((n : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * u ^ (1 / 2 - 1 / (2 * (d : ℝ))))
          ≤ ‖W₀‖ + C₀ * ((n : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) *
              (2 * x) ^ (1 / 2 - 1 / (2 * (d : ℝ)))) := by gcongr
        _ = ‖W₀‖ + C₀ * (2 * x) ^ (1 / 2 - 1 / (2 * (d : ℝ))) *
              (n : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) := by ring
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hh.le, norm_mul, norm_div, Complex.norm_natCast]
    have hsplit_2x : (2 * x) ^ (1 / 2 - 1 / (2 * (d : ℝ))) =
        (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * x ^ (1 / 2 - 1 / (2 * (d : ℝ))) :=
      Real.mul_rpow two_pos.le hx_pos.le
    have hn_exp_split : (n : ℝ)⁻¹ * (n : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) = (n : ℝ) ^ (-γ₁) := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
      congr 1
      dsimp only [γ₁]
      ring
    calc (‖b n‖ / (n : ℝ)) *
          ‖iterIntervalIntegral r h (fun u : ℝ ↦ landauMellinIntegral ψ 0 σ₀ (n * u)) x'‖ +
          ‖b n‖ / (n : ℝ) * ‖W₀‖ * h ^ r
        ≤ (‖b n‖ / (n : ℝ)) * (h ^ r * M_n) + ‖b n‖ / (n : ℝ) * ‖W₀‖ * h ^ r := by gcongr
      _ = (2 * ‖W₀‖ * h ^ r) * (‖b n‖ * (n : ℝ)⁻¹) +
            (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * h ^ r *
              x ^ (1 / 2 - 1 / (2 * (d : ℝ)))) *
              (‖b n‖ * ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))))) := by
            dsimp only [M_n]; rw [hsplit_2x, div_eq_mul_inv]; ring
      _ = (2 * ‖W₀‖ * h ^ r) * (‖b n‖ * (n : ℝ)⁻¹) +
            (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * h ^ r *
              x ^ (1 / 2 - 1 / (2 * (d : ℝ)))) * (‖b n‖ * (n : ℝ) ^ (-γ₁)) := by
            rw [hn_exp_split]
  have hsum1 : ∑ n ∈ Finset.Icc 1 N, ‖b n‖ * (n : ℝ)⁻¹ ≤ C_K * (1 + Real.log N) := by
    refine (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
      (norm_normCoeff_unitary_le_dedekind _ n) (by positivity)).trans ?_
    exact abel_sum_Icc_inv_le (fun n ↦ Nat.cast_nonneg (dedekindZetaCoeff K n)) hS_K hN
  have hsum2 : ∑ n ∈ Finset.Icc 1 N, ‖b n‖ * (n : ℝ) ^ (-γ₁) ≤
      C_K * (1 + 1 / (1 - γ₁)) * (N : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) := by
    refine (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
      (norm_normCoeff_unitary_le_dedekind _ n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    have habel2 := abel_sum_Icc_rpow_neg_lt_one
      (fun n ↦ Nat.cast_nonneg (dedekindZetaCoeff K n)) hS_K hγ₁_nn hγ₁_lt1 hN
    nth_rw 2 [show 1 - γ₁ = 1 / 2 - 1 / (2 * (d : ℝ)) by dsimp only [γ₁]; ring] at habel2
    exact habel2
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hterm_bd).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpart1 : (2 * ‖W₀‖ * h ^ r) * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ * (n : ℝ)⁻¹) ≤
      (2 * ‖W₀‖ * C_K) * h ^ r * (1 + Real.log N) := by
    calc (2 * ‖W₀‖ * h ^ r) * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ * (n : ℝ)⁻¹)
        ≤ (2 * ‖W₀‖ * h ^ r) * (C_K * (1 + Real.log N)) := by gcongr
      _ = (2 * ‖W₀‖ * C_K) * h ^ r * (1 + Real.log N) := by ring
  have hpart2 :
      (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * h ^ r * x ^ (1 / 2 - 1 / (2 * (d : ℝ)))) *
          (∑ n ∈ Finset.Icc 1 N, ‖b n‖ * (n : ℝ) ^ (-γ₁)) ≤
        (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * C_K * (1 + 1 / (1 - γ₁))) * h ^ r *
          (x ^ (1 / 2 - 1 / (2 * (d : ℝ))) * (N : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ)))) := by
    calc (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * h ^ r *
            x ^ (1 / 2 - 1 / (2 * (d : ℝ)))) *
            (∑ n ∈ Finset.Icc 1 N, ‖b n‖ * (n : ℝ) ^ (-γ₁))
        ≤ (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * h ^ r *
            x ^ (1 / 2 - 1 / (2 * (d : ℝ)))) *
            (C_K * (1 + 1 / (1 - γ₁)) * (N : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ)))) := by gcongr
      _ = (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * C_K * (1 + 1 / (1 - γ₁))) * h ^ r *
            (x ^ (1 / 2 - 1 / (2 * (d : ℝ))) * (N : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ)))) := by ring
  have hlog_nn : 0 ≤ 1 + Real.log N := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith [Real.log_nonneg h1N]
  have hxn_nn : 0 ≤ x ^ (1 / 2 - 1 / (2 * (d : ℝ))) * (N : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) := by
    positivity
  calc (2 * ‖W₀‖ * h ^ r) * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ * (n : ℝ)⁻¹) +
        (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * h ^ r *
          x ^ (1 / 2 - 1 / (2 * (d : ℝ)))) *
          (∑ n ∈ Finset.Icc 1 N, ‖b n‖ * (n : ℝ) ^ (-γ₁))
      ≤ (2 * ‖W₀‖ * C_K) * h ^ r * (1 + Real.log N) +
          (C₀ * (2 : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ))) * C_K * (1 + 1 / (1 - γ₁))) * h ^ r *
            (x ^ (1 / 2 - 1 / (2 * (d : ℝ))) * (N : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ)))) :=
          add_le_add hpart1 hpart2
    _ ≤ C_sm * h ^ r * (1 + Real.log N) +
          C_sm * h ^ r *
            (x ^ (1 / 2 - 1 / (2 * (d : ℝ))) * (N : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ)))) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by
              have : 0 < 1 - γ₁ := sub_pos.mpr hγ₁_lt1
              positivity)) (by positivity)) hlog_nn)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left (by positivity)) (by positivity)) hxn_nn)
    _ = C_sm * h ^ r * (1 + Real.log N +
          x ^ (1 / 2 - 1 / (2 * (d : ℝ))) * (N : ℝ) ^ (1 / 2 - 1 / (2 * (d : ℝ)))) := by ring

end RieszSplitBounds

end PaperLib.NumberField
