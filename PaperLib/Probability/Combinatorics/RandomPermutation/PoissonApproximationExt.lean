module

public import PaperLib.Probability.Combinatorics.RandomPermutation.PoissonDomination
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Arratia–Tavaré Total-Variation Poisson Approximation for Cycle Vectors

Non-asymptotic total-variation approximation of the truncated cycle-count law
`((uniformMeasure V).map (cycleVec k))` on `Perm V` by `Equiv.Perm.poissonCycleMeasure k`
(Arratia–Tavaré, *Ann. Probab.* 20(3), 1992, Theorem 2):

1. **Arratia–Tavaré bound function**: `Equiv.Perm.arratiaTavareBound`,
   $F(x) = \sqrt{2 \pi m}\, 2^{m - 1} / (m - 1)! + 1 / m! + 3 (x / e)^{-x}$ with
   $m = \lceil x \rceil_{\mathbb{N}}$.
2. **Exact fiberwise TV identity and superexponential bound**:
   `Equiv.Perm.probTvDist_map_cycleVec_poissonCycleMeasure_eq`,
   `Equiv.Perm.probTvDist_map_cycleVec_poissonCycleMeasure_le` for $1 \le k < |V|$, and logarithmic
   rate `Equiv.Perm.tendsto_log_arratiaTavareBound_div_mul_log` ($\log F(x) / (x \log x) \to -1$).
3. **Concrete `Fin 3` witness**: `Equiv.Perm.exists_measurableSpace_perm_fin_three_poisson_witness`.

## Main declarations

- `Equiv.Perm.arratiaTavareBound`, `Equiv.Perm.arratiaTavareBound_def`,
  `Equiv.Perm.arratiaTavareBound_nonneg`.
- `Equiv.Perm.probTvDist_map_cycleVec_poissonCycleMeasure_eq`,
  `Equiv.Perm.probTvDist_map_cycleVec_poissonCycleMeasure_le`,
  `Equiv.Perm.tendsto_log_arratiaTavareBound_div_mul_log`.
- `Equiv.Perm.exists_measurableSpace_perm_fin_three_poisson_witness`.

## References

* Yihong Wu, Jiaming Xu, Sophie H. Yu, *Testing correlation of unlabeled random graphs*,
  arXiv:2008.10097 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped ENNReal NNReal Finset Topology BigOperators

namespace Equiv.Perm

/-! ### 1. Arratia–Tavaré bound function and analytic saddle-point estimates -/

section ArratiaTavare

/-- The Arratia–Tavaré (1992) upper-bound function
$F(x) = \sqrt{2\pi m}\, \frac{2^{m - 1}}{(m - 1)!} + \frac{1}{m!} + 3 (x / e)^{-x}$,
where $m = \lceil x \rceil$. -/
noncomputable def arratiaTavareBound (x : ℝ) : ℝ :=
  sqrt (2 * π * (Nat.ceil x : ℝ)) * (2 : ℝ) ^ (Nat.ceil x - 1) /
      ((Nat.ceil x - 1).factorial : ℝ) +
    1 / ((Nat.ceil x).factorial : ℝ) + 3 * (x / exp 1) ^ (-x)

/-- Definitional unfolding of `Equiv.Perm.arratiaTavareBound`. -/
theorem arratiaTavareBound_def (x : ℝ) :
    arratiaTavareBound x =
      sqrt (2 * π * (Nat.ceil x : ℝ)) * (2 : ℝ) ^ (Nat.ceil x - 1) /
          ((Nat.ceil x - 1).factorial : ℝ) +
        1 / ((Nat.ceil x).factorial : ℝ) + 3 * (x / exp 1) ^ (-x) := (rfl)

/-- For every $x \ge 0$, `arratiaTavareBound x` is nonnegative. -/
theorem arratiaTavareBound_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ arratiaTavareBound x := by
  unfold arratiaTavareBound
  have h3 : 0 ≤ (x / exp 1) ^ (-x) := rpow_nonneg (by positivity) (-x); positivity

private def cycleBox (b m : ℕ) : Finset (Fin b → ℕ) :=
  (Fintype.piFinset fun _ : Fin b ↦ range (m + 1)).filter fun a ↦ cycleSum b a ≤ m

private lemma mem_cycleBox {b m : ℕ} {a : Fin b → ℕ} : a ∈ cycleBox b m ↔ cycleSum b a ≤ m := by
  simp only [cycleBox, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro hle j
  rw [cycleSum_def] at hle
  have hj : (j.val + 1) * a j ≤ ∑ i : Fin b, (i.val + 1) * a i :=
    single_le_sum (f := fun i : Fin b ↦ (i.val + 1) * a i)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  have h1 : a j ≤ (j.val + 1) * a j := Nat.le_mul_of_pos_left _ (Nat.succ_pos j.val)
  omega

private lemma measureReal_coe_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : _root_.Set α) = ∑ a ∈ s, μ.real {a} := by
  rw [show (s : _root_.Set α) = ⋃ a ∈ s, ({a} : _root_.Set α) by ext a; simp,
    measureReal_biUnion_finset (fun _ _ _ _ hne ↦ _root_.Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _)]

private lemma log_one_add_le_frac {t : ℝ} (ht : 0 ≤ t) :
    log (1 + t) ≤ t * (2 + t) / (2 * (1 + t)) := by
  let f : ℝ → ℝ := fun u ↦ u / 2 + 1 / 2 - (2 * (1 + u))⁻¹ - log (1 + u)
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt f (u ^ 2 / (2 * (1 + u) ^ 2)) u := by
    have h1u : (1 : ℝ) + u ≠ 0 := by linarith
    have hA : HasDerivAt (fun z : ℝ ↦ z / 2 + 1 / 2) (1 / 2) u := by
      simpa using ((hasDerivAt_id u).div_const 2).add_const (1 / 2 : ℝ)
    have hB : HasDerivAt (fun z : ℝ ↦ (2 * (1 + z))⁻¹) (-(2 / (2 * (1 + u)) ^ 2)) u := by
      convert (((hasDerivAt_id' u).const_add 1).const_mul 2).inv (by linarith) using 1; ring
    have hC : HasDerivAt (fun z : ℝ ↦ log (1 + z)) (1 / (1 + u)) u := by
      simpa [one_div] using ((hasDerivAt_id u).const_add 1).log h1u
    convert (hA.sub hB).sub hC using 1; field_simp [h1u]; ring
  have hmono : MonotoneOn f (_root_.Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (by simpa [interior_Ici] using hu : 0 < u).le).differentiableAt
        |>.differentiableWithinAt)
      (fun u hu ↦ by rw [(hd u (by simpa [interior_Ici] using hu : 0 < u).le).deriv]; positivity)
  have hle : f 0 ≤ f t := hmono (by simp) ht ht
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hft : f t = t * (2 + t) / (2 * (1 + t)) - log (1 + t) := by
    dsimp only [f]; field_simp [show (1 : ℝ) + t ≠ 0 by linarith]; ring
  linarith

private lemma exp_div_rpow_eq (c u : ℝ) (hc : 0 < c) (hu : 0 < u) :
    (c / u) ^ u = exp (u * (log c - log u)) := by
  rw [rpow_def_of_pos (div_pos hc hu), log_div hc.ne' hu.ne', mul_comm]

private lemma exp_div_rpow_antitone {c u v : ℝ} (hc : 0 < c) (hu : c / exp 1 ≤ u) (huv : u ≤ v) :
    (c / v) ^ v ≤ (c / u) ^ u := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu; have hv0 := hu0.trans_le huv
  rw [exp_div_rpow_eq c v hc hv0, exp_div_rpow_eq c u hc hu0, exp_le_exp]
  let f : ℝ → ℝ := fun w ↦ w * (log c - log w)
  have hd (w : ℝ) (hw : 0 < w) : HasDerivAt f (log c - log w - 1) w := by
    convert (hasDerivAt_id' w).mul ((hasDerivAt_log hw.ne').const_sub (log c)) using 1
    rw [one_mul, mul_neg, mul_inv_cancel₀ hw.ne']; ring
  exact antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun w hw ↦ (hd w (lt_of_lt_of_le (by positivity) hw)).continuousAt.continuousWithinAt)
    (fun w hw ↦ (hd w (lt_of_lt_of_le (by positivity)
      (by simpa [interior_Ici] using hw : c / exp 1 < w).le)).differentiableAt
      |>.differentiableWithinAt)
    (fun w hw ↦ by
      have hw' : c / exp 1 < w := by simpa [interior_Ici] using hw
      rw [(hd w (lt_of_lt_of_le (by positivity) hw'.le)).deriv]
      have hlog : log c - 1 ≤ log w := by
        rw [← log_exp 1, ← log_div hc.ne' (exp_pos 1).ne']
        exact log_le_log (by positivity) hw'.le
      linarith) hu (hu.trans huv) huv

private lemma pinsker_exp_div_rpow {x t : ℝ} (ht0 : 0 < t) (htx : t < x) :
    (exp 1 / (x - t)) ^ (x - t) * (exp 1 / t) ^ t ≤
      (2 * exp 1 / x) ^ x * exp (-2 * (t - x / 2) ^ 2 / x) := by
  have hx0 : 0 < x := ht0.trans htx; have hxt : 0 < x - t := sub_pos.mpr htx
  set p : unitInterval := ⟨t / x, (div_pos ht0 hx0).le, (div_le_one hx0).mpr htx.le⟩
  set q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hkl := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL p q
  rw [InformationTheory.binaryKL_of_pos_of_lt_one p (by norm_num) (by norm_num)] at hkl
  have hFp : 2 * ((p : ℝ) - 1 / 2) ^ 2 ≤
      (p : ℝ) * log (2 * (p : ℝ)) + (1 - (p : ℝ)) * log (2 * (1 - (p : ℝ))) := by
    have hnn : 0 ≤ (p : ℝ) * log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * log ((1 - (p : ℝ)) / (1 - q)) := by
      by_contra hlt; push Not at hlt
      rw [ENNReal.ofReal_of_nonpos hlt.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hkl
      have h0 : (p : ℝ) = 1 / 2 := by dsimp [q] at hkl; nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
      simp [q, h0] at hlt
    have hr := (ENNReal.ofReal_le_ofReal_iff hnn).mp hkl
    rwa [show (p : ℝ) / q = 2 * p by dsimp [q]; ring,
      show (1 - (p : ℝ)) / (1 - q) = 2 * (1 - p) by dsimp [q]; ring] at hr
  rw [exp_div_rpow_eq _ _ (exp_pos 1) hxt, exp_div_rpow_eq _ _ (exp_pos 1) ht0,
    exp_div_rpow_eq _ _ (by positivity) hx0, ← exp_add, ← exp_add, exp_le_exp]
  have hmul := mul_le_mul_of_nonneg_left hFp hx0.le
  rw [show 2 * (p : ℝ) = 2 * t / x by dsimp [p]; ring,
    log_div (by positivity) hx0.ne', log_mul two_ne_zero ht0.ne',
    show 2 * (1 - (p : ℝ)) = 2 * (x - t) / x by dsimp [p]; field_simp [hx0.ne'],
    log_div (by positivity) hx0.ne', log_mul two_ne_zero hxt.ne'] at hmul
  have hexp : x * ((p : ℝ) * (log 2 + log t - log x) +
      (1 - (p : ℝ)) * (log 2 + log (x - t) - log x) - 2 * ((p : ℝ) - 1 / 2) ^ 2) =
      x * (log 2 + 1 - log x) + (-2 * (t - x / 2) ^ 2 / x) -
      ((x - t) * (1 - log (x - t)) + t * (1 - log t)) := by
    dsimp [p]; field_simp [hx0.ne']; ring
  rw [log_exp, log_mul two_ne_zero (exp_pos 1).ne', log_exp]; linarith

private lemma log_add_inv_div_sqrt_antitone {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (h : y₁ ≤ y₂) :
    (log y₂ + y₂⁻¹) / sqrt y₂ ≤ (log y₁ + y₁⁻¹) / sqrt y₁ := by
  let f : ℝ → ℝ := fun y ↦ (log y + y⁻¹) * y ^ (-(1 / 2 : ℝ))
  have hf_eq (y : ℝ) (hy : 0 < y) : f y = (log y + y⁻¹) / sqrt y := by
    dsimp only [f]; rw [sqrt_eq_rpow, rpow_neg hy.le, div_eq_mul_inv]; ring_nf
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f ((2 - 3 * y⁻¹ - log y) * y ^ (-(3 / 2 : ℝ)) / 2) y := by
    have hA : HasDerivAt (fun z ↦ log z + z⁻¹) (y⁻¹ + (-(y ^ 2)⁻¹)) y :=
      (hasDerivAt_log hy.ne').add (hasDerivAt_inv hy.ne')
    have hB : HasDerivAt (fun z : ℝ ↦ z ^ (-(1 / 2 : ℝ))) (-(1 / 2) * y ^ (-(3 / 2 : ℝ))) y := by
      convert hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hy.ne') using 2; norm_num
    convert hA.mul hB using 1
    have hp : y ^ (-(1 / 2 : ℝ)) = y * y ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_one_add' hy.le (by norm_num)]; congr 1; norm_num
    rw [hp]; field_simp [hy.ne']; ring
  rw [← hf_eq y₁ hy₁, ← hf_eq y₂ (hy₁.trans_le h)]
  exact antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hd y (by simpa [interior_Ioi] using hy)).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by
      have hy' : 0 < y := by simpa [interior_Ioi] using hy
      rw [(hd y hy').deriv]
      have h3 : (1 : ℝ) < log 3 := by rw [lt_log_iff_exp_lt (by norm_num)]; linarith [exp_one_lt_d9]
      have h1 := one_sub_inv_le_log_of_pos (div_pos hy' (by norm_num : (0 : ℝ) < 3))
      rw [inv_div, log_div hy'.ne' (by norm_num), show (3 : ℝ) / y = 3 * y⁻¹ by ring] at h1
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (rpow_nonneg hy'.le _)) (by norm_num))
    hy₁ (hy₁.trans_le h) h

private lemma stirling_factorial_le (k : ℕ) (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤
      sqrt (2 * π * (k : ℝ)) * ((k : ℝ) / exp 1) ^ k * exp (1 / (12 * (k : ℝ))) := by
  have hst_pos (n : ℕ) : 0 < Stirling.stirlingSeq (k + n) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + n ≠ 0)
    exact hm ▸ Stirling.stirlingSeq'_pos m
  have hbound (N : ℕ) : log (Stirling.stirlingSeq k) - log (Stirling.stirlingSeq (k + N)) ≤
      1 / (12 * (k : ℝ)) := by
    let f (j : ℕ) := log (Stirling.stirlingSeq (k + j))
    let g (j : ℕ) := 1 / (12 * ((k : ℝ) + j))
    have hstep (j : ℕ) : f j - f (j + 1) ≤ g j - g (j + 1) := by
      have h2 : 1 / (12 * ((k + j : ℕ) : ℝ) * (((k + j : ℕ) : ℝ) + 1)) = g j - g (j + 1) := by
        dsimp [g]; push_cast; field_simp [show (k : ℝ) + j ≠ 0 by positivity,
          show (k : ℝ) + j + 1 ≠ 0 by positivity]; ring
      simpa [f, Nat.add_assoc] using (Stirling.log_stirlingSeq_sdiff_le (k + j)).trans_eq h2
    have hsum := sum_le_sum fun j (_ : j ∈ range N) ↦ hstep j
    rw [sum_range_sub', sum_range_sub'] at hsum; simp only [f, g, Nat.cast_zero, add_zero] at hsum
    linarith [show (0 : ℝ) ≤ 1 / (12 * ((k : ℝ) + N)) by positivity]
  have hlog := le_of_tendsto (tendsto_const_nhds.sub
    ((continuousAt_log (sqrt_pos.mpr pi_pos).ne').tendsto.comp
      (by simpa [Function.comp_def, Nat.add_comm] using
        Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat k))))
    (Eventually.of_forall hbound)
  have hseq : Stirling.stirlingSeq k ≤ sqrt π * exp (1 / (12 * (k : ℝ))) := by
    rw [← exp_log (sqrt_pos.mpr pi_pos), ← exp_add, ← log_le_iff_le_exp (by simpa using hst_pos 0)]
    linarith
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hseq
  refine hseq.trans_eq ?_
  rw [show 2 * π * (k : ℝ) = π * (2 * (k : ℝ)) by ring, sqrt_mul pi_pos.le]; ring

private lemma arratiaTavareBound_first_ge_rpow {x : ℝ} (hx : 2 < x) :
    (2 * exp 1 / x) ^ x ≤
      sqrt (2 * π * (Nat.ceil x : ℝ)) * (2 : ℝ) ^ (Nat.ceil x - 1) /
        ((Nat.ceil x - 1).factorial : ℝ) := by
  set m := Nat.ceil x; set k := m - 1
  have hm3 : 3 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hx.trans_le (Nat.le_ceil x))
  have hk2 : 2 ≤ k := by omega
  have hkm : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast (by omega : m = k + 1)
  have hkx : (k : ℝ) < x := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfactor : 1 ≤ sqrt ((m : ℝ) / (k : ℝ)) * exp (-(1 / (12 * (k : ℝ)))) := by
    have h1 := one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < m) hk0)
    rw [inv_div, hkm] at h1
    have h2 : 1 / (2 * (k : ℝ)) ≤ 1 - (k : ℝ) / ((k : ℝ) + 1) := by
      rw [one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega); nlinarith
    have hlog1 : 1 / (2 * (k : ℝ)) ≤ log ((m : ℝ) / (k : ℝ)) := by rw [hkm]; linarith
    rw [sqrt_eq_rpow, rpow_def_of_pos (div_pos (by positivity) hk0), ← exp_add]
    have hhalf := (by ring : 1 / (4 * (k : ℝ)) = (1 / (2 * (k : ℝ))) * (1 / 2)).trans_le
      (mul_le_mul_of_nonneg_right hlog1 (by norm_num))
    have h12 : 1 / (12 * (k : ℝ)) ≤ 1 / (4 * (k : ℝ)) := by gcongr; norm_num
    exact one_le_exp (by linarith)
  have hmono : (2 * exp 1 / x) ^ x ≤ (2 * exp 1 / (k : ℝ)) ^ k := by
    rw [← rpow_natCast]
    exact exp_div_rpow_antitone (by positivity)
      (by rw [mul_div_cancel_right₀ _ (exp_pos 1).ne']; exact_mod_cast hk2) hkx.le
  calc (2 * exp 1 / x) ^ x
      ≤ (sqrt ((m : ℝ) / (k : ℝ)) * exp (-(1 / (12 * (k : ℝ))))) * (2 * exp 1 / (k : ℝ)) ^ k :=
        hmono.trans (le_mul_of_one_le_left (by positivity) hfactor)
    _ = sqrt (2 * π * (m : ℝ)) * (2 : ℝ) ^ k /
          (sqrt (2 * π * (k : ℝ)) * ((k : ℝ) / exp 1) ^ k * exp (1 / (12 * (k : ℝ)))) := by
        rw [show sqrt ((m : ℝ) / (k : ℝ)) = sqrt (2 * π * (m : ℝ)) / sqrt (2 * π * (k : ℝ)) by
          rw [← sqrt_div (by positivity), mul_div_mul_left _ _ (by positivity)],
          exp_neg, div_pow, mul_pow, div_pow]
        field_simp [sqrt_pos.mpr (by positivity : 0 < 2 * π * (k : ℝ)), exp_pos 1, hk0]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))
          (stirling_factorial_le k (by omega))

private lemma one_le_arratiaTavareBound_of_le_six {x : ℝ} (hx1 : 1 < x) (hx6 : x ≤ 6) :
    1 ≤ arratiaTavareBound x := by
  have hm_ge : 2 ≤ Nat.ceil x := Nat.succ_le_of_lt (by exact_mod_cast hx1.trans_le (Nat.le_ceil x))
  have hm_le : Nat.ceil x ≤ 6 := Nat.ceil_le.mpr hx6; have hpi := pi_gt_three
  have hcase : Nat.ceil x = 2 ∨ Nat.ceil x = 3 ∨ Nat.ceil x = 4 ∨ Nat.ceil x = 5 ∨
      Nat.ceil x = 6 := by omega
  have ht1 : 1 ≤ sqrt (2 * π * (Nat.ceil x : ℝ)) * (2 : ℝ) ^ (Nat.ceil x - 1) /
      ((Nat.ceil x - 1).factorial : ℝ) := by
    rcases hcase with h | h | h | h | h <;> rw [h] <;>
      simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.factorial] <;> rw [one_le_div (by positivity)]
    · have : (1 : ℝ) ≤ sqrt (2 * π * 2) := one_le_sqrt.mpr (by linarith); norm_num at *; linarith
    · have : (1 : ℝ) ≤ sqrt (2 * π * 3) := one_le_sqrt.mpr (by linarith); norm_num at *; linarith
    · have : (2 : ℝ) ≤ sqrt (2 * π * 4) := le_sqrt_of_sq_le (by linarith); norm_num at *; linarith
    · have : (5 : ℝ) ≤ sqrt (2 * π * 5) := le_sqrt_of_sq_le (by linarith); norm_num at *; linarith
    · have : (6 : ℝ) ≤ sqrt (2 * π * 6) := le_sqrt_of_sq_le (by linarith); norm_num at *; linarith
  have ht2 : 0 ≤ 1 / ((Nat.ceil x).factorial : ℝ) := by positivity
  have ht3 : 0 ≤ 3 * (x / exp 1) ^ (-x) := mul_nonneg (by norm_num) (rpow_nonneg (by positivity) _)
  unfold arratiaTavareBound; linarith

/-! ### 2. Exact fiberwise TV decomposition and Arratia–Tavaré Theorem 2 -/

/-- Exact fiberwise total-variation identity between `((uniformMeasure V).map (cycleVec b))` and
`poissonCycleMeasure b`. -/
theorem probTvDist_map_cycleVec_poissonCycleMeasure_eq (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)] (b : ℕ) :
    probTvDist ((uniformMeasure V).map (cycleVec b)) (poissonCycleMeasure b) =
      (1 / 2 : ℝ) *
        ((poissonCycleMeasure b).real {a : Fin b → ℕ | Fintype.card V < cycleSum b a} +
          ∑ r ∈ range (Fintype.card V + 1),
            (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = r} *
              |1 - exp (harmonic b : ℝ) * noShortCyclesProb b (Fintype.card V - r)|) := by
  set n := Fintype.card V
  have hmeas : Measurable (cycleVec b : Perm V → Fin b → ℕ) := measurable_of_countable _
  have instPM : IsProbabilityMeasure ((uniformMeasure V).map (cycleVec b)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [probTvDist_def, tvDist_eq_tsum_abs_singleton]; congr 1
  have hpt_map (a : Fin b → ℕ) : ((uniformMeasure V).map (cycleVec b)).real {a} =
      (uniformMeasure V).real {σ : Perm V | cycleVec b σ = a} := by
    rw [measureReal_def, Measure.map_apply hmeas (measurableSet_singleton a)]; rfl
  rw [← (summable_abs_measureReal_singleton_sub (μ := (uniformMeasure V).map (cycleVec b))
      (ν := poissonCycleMeasure b)).sum_add_tsum_compl (s := cycleBox b n), add_comm]; congr 1
  · have htail_pt (a : {x : Fin b → ℕ // x ∉ cycleBox b n}) :
        |((uniformMeasure V).map (cycleVec b)).real {a.val} -
            (poissonCycleMeasure b).real {a.val}| =
          (poissonCycleMeasure b).real {a.val} := by
      have hgt : n < ∑ j : Fin b, (j.val + 1) * a.val j := by
        have := mem_cycleBox.not.mp a.property; rw [cycleSum_def] at this; omega
      rw [hpt_map, uniformMeasure_real_cycleVec_eq_zero_of_lt V hgt, zero_sub, abs_neg,
        abs_of_nonneg measureReal_nonneg]
    simp_rw [htail_pt]
    rw [show {a : Fin b → ℕ | n < cycleSum b a} = (cycleBox b n : _root_.Set (Fin b → ℕ))ᶜ by
        ext a; simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_compl_iff, mem_coe, mem_cycleBox]
        omega, probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_coe_finset]
    have h1 : (poissonCycleMeasure b) _root_.Set.univ = ∑' a, (poissonCycleMeasure b) {a} := by
      rw [← lintegral_indicator_one MeasurableSet.univ, lintegral_countable']; simp
    have h2 := congrArg ENNReal.toReal h1
    rw [measure_univ, ENNReal.toReal_one, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)] at h2
    have hsp := (ENNReal.summable_toReal (by rw [← h1]; exact measure_ne_top _ _))
      |>.sum_add_tsum_compl (s := cycleBox b n)
    simp only [measureReal_def] at *
    linarith
  · rw [← sum_fiberwise_of_maps_to
      (fun _ ha ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_cycleBox.mp ha)))]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [show {a : Fin b → ℕ | cycleSum b a = r} =
        (((cycleBox b n).filter fun a ↦ cycleSum b a = r) : _root_.Set (Fin b → ℕ)) by
        ext a; simp only [_root_.Set.mem_ofPred_eq, mem_coe, mem_filter, mem_cycleBox]
        exact ⟨fun h ↦ ⟨h ▸ hrn, h⟩, fun h ↦ h.2⟩, measureReal_coe_finset, sum_mul]
    refine sum_congr rfl fun a ha ↦ ?_
    have har : ∑ j : Fin b, (j.val + 1) * a j = r := by
      simpa [cycleSum_def] using (mem_filter.mp ha).2
    rw [hpt_map, uniformMeasure_real_cycleVec_eq_of_le V (by rw [har]; exact hrn), har]
    have hc : exp (-(harmonic b : ℝ)) * exp (harmonic b : ℝ) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have hp : (∏ j : Fin b, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ))) *
          noShortCyclesProb b (n - r) =
        (poissonCycleMeasure b).real {a} *
          (exp (harmonic b : ℝ) * noShortCyclesProb b (n - r)) := by
      rw [poissonCycleMeasure_real_singleton]
      linear_combination (∏ j : Fin b, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ))) *
        noShortCyclesProb b (n - r) * hc.symm
    rw [hp, show (poissonCycleMeasure b).real {a} *
          (exp (harmonic b : ℝ) * noShortCyclesProb b (n - r)) -
        (poissonCycleMeasure b).real {a} =
        -((poissonCycleMeasure b).real {a} *
          (1 - exp (harmonic b : ℝ) * noShortCyclesProb b (n - r))) by ring,
      abs_neg, abs_mul, abs_of_nonneg measureReal_nonneg]

private noncomputable def decayH (v : ℝ) : ℝ := (7 / 4 : ℝ) * ((exp 1 / v) ^ v / v)

private noncomputable def decayHNegDeriv (v : ℝ) : ℝ :=
  (7 / 4 : ℝ) * ((log v + v⁻¹) / v) * (exp 1 / v) ^ v

private lemma hasDerivAt_decayH_sub {x t : ℝ} (ht : t < x) :
    HasDerivAt (fun s ↦ decayH (x - s)) (decayHNegDeriv (x - t)) t := by
  set v := x - t; have hv : 0 < v := sub_pos.mpr ht
  have hfun : (fun s ↦ decayH (x - s)) =ᶠ[𝓝 t]
      fun s ↦ (7 / 4 : ℝ) * exp ((x - s) * (1 - log (x - s)) - log (x - s)) := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    have hvs : 0 < x - s := sub_pos.mpr hs; dsimp only [decayH]
    rw [exp_div_rpow_eq _ _ (exp_pos 1) hvs, log_exp, div_eq_mul_inv (exp _),
      show (x - s)⁻¹ = exp (-log (x - s)) by rw [exp_neg, exp_log hvs], ← exp_add]; ring_nf
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfun
  have hsub : HasDerivAt (fun s ↦ x - s) (-1) t := by simpa using (hasDerivAt_id' t).const_sub x
  have hlog : HasDerivAt (fun s ↦ log (x - s)) (-(v⁻¹)) t := by
    simpa [neg_div, one_div] using hsub.log hv.ne'
  have h1 : HasDerivAt (fun s ↦ (x - s) * (1 - log (x - s))) (log v) t := by
    convert hsub.mul (hlog.const_sub 1) using 1; dsimp only [v]; field_simp [hv.ne']; ring
  have harg : HasDerivAt (fun s ↦ (x - s) * (1 - log (x - s)) - log (x - s)) (log v + v⁻¹) t := by
    convert h1.sub hlog using 1; ring
  convert harg.exp.const_mul (7 / 4 : ℝ) using 1; dsimp only [decayHNegDeriv]
  rw [exp_div_rpow_eq _ _ (exp_pos 1) hv, log_exp, exp_sub, exp_log hv]; ring

private lemma continuousOn_decayHNegDeriv_sub (x : ℝ) :
    ContinuousOn (fun t ↦ decayHNegDeriv (x - t)) (_root_.Set.Icc 0 (x - 1)) := by
  intro t ht; have hvt : 0 < x - t := by linarith [ht.2]
  have h1 : ContinuousAt (fun s ↦ x - s) t := continuousAt_const.sub continuousAt_id
  have h2 : ContinuousAt (fun s ↦ log (x - s) + (x - s)⁻¹) t :=
    (h1.log hvt.ne').add (h1.inv₀ hvt.ne')
  have heq : (fun s ↦ (exp 1 / (x - s)) ^ (x - s)) =ᶠ[𝓝 t]
      fun s ↦ exp ((x - s) * (1 - log (x - s))) := by
    filter_upwards [eventually_lt_nhds (by linarith [ht.2] : t < x)] with s hs
    rw [exp_div_rpow_eq _ _ (exp_pos 1) (sub_pos.mpr hs), log_exp]
  have hc_exp : ContinuousAt (fun s ↦ exp ((x - s) * (1 - log (x - s)))) t :=
    continuous_exp.continuousAt.comp (h1.mul ((continuousAt_const (y := (1 : ℝ))).sub
      (h1.log hvt.ne')))
  exact (((h2.div h1 hvt.ne').const_mul (7 / 4 : ℝ)).mul
    (hc_exp.congr_of_eventuallyEq heq)).continuousWithinAt

private lemma continuousOn_pinsker_integrand (x : ℝ) :
    ContinuousOn (fun t ↦ decayHNegDeriv (x - t) * (exp (-1) * (exp 1 / t) ^ t))
      (_root_.Set.Icc 1 (x - 1)) := by
  refine ((continuousOn_decayHNegDeriv_sub x).mono
    (_root_.Set.Icc_subset_Icc (by norm_num) le_rfl)).mul (continuousOn_const.mul fun t ht ↦ ?_)
  have ht0 : 0 < t := by linarith [ht.1]
  have heq : (fun s ↦ (exp 1 / s) ^ s) =ᶠ[𝓝 t] fun s ↦ exp (s * (1 - log s)) := by
    filter_upwards [eventually_gt_nhds ht0] with s hs
    rw [exp_div_rpow_eq _ _ (exp_pos 1) hs, log_exp]
  have hc_exp : ContinuousAt (fun s ↦ exp (s * (1 - log s))) t :=
    continuous_exp.continuousAt.comp (continuousAt_id.mul
      ((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_log ht0.ne')))
  exact (hc_exp.congr_of_eventuallyEq heq).continuousWithinAt

private lemma integral_decayH_pinsker_le {x : ℝ} (hx6 : 6 < x) :
    (1 / 2 : ℝ) * (decayH (x - 1) + ∫ t in (1 : ℝ)..(x - 1),
      decayHNegDeriv (x - t) * (exp (-1) * (exp 1 / t) ^ t)) ≤ (2 * exp 1 / x) ^ x := by
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hexp_inv : exp (-1) ≤ 100000 / 271828 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]; linarith [exp_one_gt_d9]
  have hp1 : (1 / 2 : ℝ) * decayH (x - 1) ≤ (30 / 1000 : ℝ) * (2 * exp 1 / x) ^ x := by
    have hlog_x : log (x / (x - 1)) ≤ 1 / (x - 1) := by
      have h := log_le_sub_one_of_pos (div_pos hx0 hxm1)
      have : x / (x - 1) - 1 = 1 / (x - 1) := by rw [div_sub_one hxm1.ne']; ring
      linarith
    have hx_div : x * (1 / (x - 1)) ≤ 6 / 5 := by
      rw [mul_one_div, div_le_div_iff₀ hxm1 (by norm_num)]; linarith
    have hl2 : (69 / 100 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
    have hexp_le : exp ((x - 1) * (1 - log (x - 1)) - log (x - 1)) ≤
        exp (-7 / 2) * exp (x * (log (2 * exp 1) - log x)) := by
      rw [← exp_add, log_mul two_ne_zero (exp_pos 1).ne', log_exp, exp_le_exp]
      have halg : x * (log 2 + 1 - log x) - ((x - 1) * (1 - log (x - 1)) - log (x - 1)) =
          1 + x * log 2 - x * log (x / (x - 1)) := by rw [log_div hx0.ne' hxm1.ne']; ring
      have hmul_x := (mul_le_mul_of_nonneg_left hlog_x hx0.le).trans hx_div
      have hmul_2 : 6 * (69 / 100 : ℝ) ≤ x * log 2 := by nlinarith
      linarith
    have he35 : (1 / 2 : ℝ) * ((7 / 4 : ℝ) * exp (-7 / 2)) ≤ 30 / 1000 := by
      have h1 : (32 : ℝ) ≤ exp (7 / 2) := by
        have h27 : (27 / 10 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
        have hsq : (32 : ℝ) ^ 2 ≤ (exp (7 / 2)) ^ 2 := by
          rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (7 / 2) = ((7 : ℕ) : ℝ) * 1 by norm_num,
            exp_natCast_mul]
          exact (by norm_num : (32 : ℝ) ^ 2 ≤ (27 / 10) ^ 7).trans
            (pow_le_pow_left₀ (by norm_num) h27 7)
        exact le_of_pow_le_pow_left₀ (by norm_num) (exp_pos _).le hsq
      have hm : exp (-7 / 2) * exp (7 / 2) = 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_pos (-7 / 2)]
    have hrew : decayH (x - 1) = (7 / 4 : ℝ) * exp ((x - 1) * (1 - log (x - 1)) - log (x - 1)) := by
      dsimp only [decayH]; rw [exp_div_rpow_eq _ _ (exp_pos 1) hxm1, log_exp,
        div_eq_mul_inv (exp _), show (x - 1)⁻¹ = exp (-log (x - 1)) by rw [exp_neg, exp_log hxm1],
        ← exp_add]; ring_nf
    rw [hrew, exp_div_rpow_eq _ _ (by positivity) hx0]
    calc (1 / 2 : ℝ) * ((7 / 4 : ℝ) * exp ((x - 1) * (1 - log (x - 1)) - log (x - 1)))
        ≤ ((1 / 2 : ℝ) * ((7 / 4 : ℝ) * exp (-7 / 2))) * exp (x * (log (2 * exp 1) - log x)) := by
          nlinarith [hexp_le]
      _ ≤ _ := mul_le_mul_of_nonneg_right he35 (exp_pos _).le
  have hcont := continuousOn_pinsker_integrand x
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont.mono (_root_.Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
      (by linarith : (1 : ℝ) ≤ 3 * x / 4))
    ((hcont.mono (_root_.Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
      (by linarith : 3 * x / 4 ≤ x - 1))).symm
  have hphi_anti (v₁ v₂ : ℝ) (hv1 : 1 ≤ v₁) (h12 : v₁ ≤ v₂) :
      (log v₂ + v₂⁻¹) / v₂ ≤ (log v₁ + v₁⁻¹) / v₁ := by
    have heq (v : ℝ) (hv : 0 < v) : (log v + v⁻¹) / v = ((log v + v⁻¹) / sqrt v) * (sqrt v)⁻¹ := by
      rw [← div_eq_mul_inv, div_div, mul_self_sqrt hv.le]
    rw [heq v₁ (by linarith), heq v₂ (by linarith)]
    exact mul_le_mul (log_add_inv_div_sqrt_antitone (by linarith) h12)
      (inv_anti₀ (sqrt_pos.mpr (by linarith)) (sqrt_le_sqrt h12)) (by positivity)
      (div_nonneg (add_nonneg (log_nonneg hv1) (by positivity)) (sqrt_nonneg _))
  have hp2 : (1 / 2 : ℝ) * (∫ t in (1 : ℝ)..(3 * x / 4),
      decayHNegDeriv (x - t) * (exp (-1) * (exp 1 / t) ^ t)) ≤
      (720 / 1000 : ℝ) * (2 * exp 1 / x) ^ x := by
    have hgauss : ∫ t in (1 : ℝ)..(3 * x / 4), exp (-2 * (t - x / 2) ^ 2 / x) ≤
        sqrt (π * x / 2) := by
      simp_rw [show ∀ t : ℝ, exp (-2 * (t - x / 2) ^ 2 / x) =
        exp (-(2 / x) * (t - x / 2) ^ 2) from fun _ ↦ by congr 1; ring]
      rw [intervalIntegral.integral_of_le (by linarith)]
      calc _ ≤ ∫ t : ℝ, exp (-(2 / x) * (t - x / 2) ^ 2) :=
            setIntegral_le_integral ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right _)
              (Eventually.of_forall fun _ ↦ (exp_pos _).le)
        _ = sqrt (π / (2 / x)) := by
            rw [integral_sub_right_eq_self (fun u : ℝ ↦ exp (-(2 / x) * u ^ 2)) (x / 2),
              integral_gaussian (2 / x)]
        _ = sqrt (π * x / 2) := by congr 1; field_simp [hx0.ne']
    have hmono2 : ∫ t in (1 : ℝ)..(3 * x / 4),
          decayHNegDeriv (x - t) * (exp (-1) * (exp 1 / t) ^ t) ≤
        ((7 / 4 : ℝ) * exp (-1) * ((log (x / 4) + (x / 4)⁻¹) / (x / 4)) * (2 * exp 1 / x) ^ x) *
          ∫ t in (1 : ℝ)..(3 * x / 4), exp (-2 * (t - x / 2) ^ 2 / x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hcont.mono (_root_.Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
          (by linarith))
        ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _) fun t ht ↦ ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have hsub : 0 < x - t := by linarith [ht.2]
      have hphi := hphi_anti (x / 4) (x - t) (by linarith) (by linarith [ht.2])
      have hpin := pinsker_exp_div_rpow (x := x) (t := t) ht0 (by linarith [ht.2])
      dsimp only [decayHNegDeriv]
      calc _ = (7 / 4 : ℝ) * exp (-1) * ((log (x - t) + (x - t)⁻¹) / (x - t)) *
              ((exp 1 / (x - t)) ^ (x - t) * (exp 1 / t) ^ t) := by ring
        _ ≤ (7 / 4 : ℝ) * exp (-1) * ((log (x / 4) + (x / 4)⁻¹) / (x / 4)) *
              ((2 * exp 1 / x) ^ x * exp (-2 * (t - x / 2) ^ 2 / x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hphi (by positivity)) hpin (by positivity)
              (mul_nonneg (by positivity) (div_nonneg
                (add_nonneg (log_nonneg (by linarith)) (by positivity)) (by linarith)))
        _ = _ := by ring
    have hcoeff2 : (1 / 2 : ℝ) * ((7 / 4 : ℝ) * exp (-1) *
        ((log (x / 4) + (x / 4)⁻¹) / (x / 4)) * sqrt (π * x / 2)) ≤ 720 / 1000 := by
      have hsq_alg : ((log (x / 4) + (x / 4)⁻¹) / (x / 4)) * sqrt (π * x / 2) =
          sqrt (2 * π) * ((log (x / 4) + (x / 4)⁻¹) / sqrt (x / 4)) := by
        have h1 : sqrt (π * x / 2) = sqrt (2 * π) * sqrt (x / 4) := by
          rw [← sqrt_mul (by positivity)]; congr 1; ring
        have h2 : sqrt (x / 4) ^ 2 = x / 4 := sq_sqrt (by linarith)
        have hs0 : sqrt (x / 4) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
        rw [h1]; nth_rw 2 [← h2]; field_simp [hs0]; rw [h2]; ring
      have hdecr := log_add_inv_div_sqrt_antitone (by norm_num : (0 : ℝ) < 3 / 2)
        (by linarith : (3 / 2 : ℝ) ≤ x / 4)
      have hlog32 : log (3 / 2 : ℝ) ≤ 5 / 12 := by
        have := log_one_add_le_frac (t := 1 / 2) (by norm_num); norm_num at this; exact this
      have hval32 : (log (3 / 2 : ℝ) + (3 / 2 : ℝ)⁻¹) / sqrt (3 / 2 : ℝ) ≤
          (13 / 12 : ℝ) / sqrt (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num; linarith) (sqrt_nonneg _)
      have hsq_pi : sqrt (2 * π) / sqrt (3 / 2 : ℝ) ≤ 205 / 100 := by
        rw [← sqrt_div (by positivity)]; exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d4]⟩
      have hprod_le : sqrt (2 * π) * ((log (x / 4) + (x / 4)⁻¹) / sqrt (x / 4)) ≤
          (205 / 100 : ℝ) * (13 / 12) :=
        (mul_le_mul_of_nonneg_left (hdecr.trans hval32) (sqrt_nonneg _)).trans
          ((by ring : _ = (sqrt (2 * π) / sqrt (3 / 2 : ℝ)) * (13 / 12)).trans_le
            (mul_le_mul_of_nonneg_right hsq_pi (by norm_num)))
      rw [mul_assoc ((7 / 4 : ℝ) * exp (-1)), hsq_alg]
      have hcomb := mul_le_mul (mul_le_mul_of_nonneg_left hexp_inv (by norm_num : (0 : ℝ) ≤ 7 / 4))
        hprod_le (mul_nonneg (sqrt_nonneg _) (div_nonneg
          (add_nonneg (log_nonneg (by linarith)) (by positivity)) (sqrt_nonneg _))) (by norm_num)
      linarith
    have hnn : 0 ≤ (7 / 4 : ℝ) * exp (-1) * ((log (x / 4) + (x / 4)⁻¹) / (x / 4)) *
        (2 * exp 1 / x) ^ x :=
      mul_nonneg (mul_nonneg (by positivity) (div_nonneg
        (add_nonneg (log_nonneg (by linarith)) (by positivity)) (by linarith))) (by positivity)
    exact ((mul_le_mul_of_nonneg_left (hmono2.trans (mul_le_mul_of_nonneg_left hgauss hnn))
      (by norm_num)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hcoeff2 (by positivity))
  have hp3 : (1 / 2 : ℝ) * (∫ t in (3 * x / 4)..(x - 1),
      decayHNegDeriv (x - t) * (exp (-1) * (exp 1 / t) ^ t)) ≤
      (240 / 1000 : ℝ) * (2 * exp 1 / x) ^ x := by
    have hint3 : ∫ t in (3 * x / 4)..(x - 1),
          decayHNegDeriv (x - t) * (exp (-1) * (exp 1 / t) ^ t) ≤
        ((x - 1) - 3 * x / 4) * ((7 / 4 : ℝ) * exp (-1) * exp (-x / 8) * (2 * exp 1 / x) ^ x) := by
      have h := intervalIntegral.integral_mono_on (a := 3 * x / 4) (b := x - 1) (μ := volume)
        (by linarith)
        ((hcont.mono (_root_.Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
          (by linarith))
        (intervalIntegrable_const (μ := volume)) fun t ht ↦ by
          have ht0 : 0 < t := by linarith [ht.1]
          have hsub : 0 < x - t := by linarith [ht.2]
          have hphi := hphi_anti 1 (x - t) le_rfl (by linarith [ht.2])
          simp only [log_one, inv_one, zero_add, div_one] at hphi
          have hpin := pinsker_exp_div_rpow (x := x) (t := t) ht0 (by linarith [ht.2])
          have hexp8 : exp (-2 * (t - x / 2) ^ 2 / x) ≤ exp (-x / 8) :=
            exp_le_exp.mpr ((div_le_div_iff₀ hx0 (by norm_num)).mpr (by nlinarith [ht.1]))
          dsimp only [decayHNegDeriv]
          calc _ = (7 / 4 : ℝ) * exp (-1) * ((log (x - t) + (x - t)⁻¹) / (x - t)) *
                  ((exp 1 / (x - t)) ^ (x - t) * (exp 1 / t) ^ t) := by ring
            _ ≤ (7 / 4 : ℝ) * exp (-1) * 1 * ((2 * exp 1 / x) ^ x * exp (-x / 8)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hphi (by positivity))
                  (hpin.trans (mul_le_mul_of_nonneg_left hexp8 (by positivity)))
                  (by positivity) (by positivity)
            _ = (7 / 4 : ℝ) * exp (-1) * exp (-x / 8) * (2 * exp 1 / x) ^ x := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at h; exact h.trans_eq (by ring)
    have hwe : (x / 8) * exp (-x / 8) ≤ exp (-1) := by
      have h1 : x / 8 ≤ exp (x / 8 - 1) := by linarith [add_one_le_exp (x / 8 - 1)]
      exact (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq
        (by rw [← exp_add]; congr 1; ring)
    have hcoeff3 : (1 / 2 : ℝ) * (((x - 1) - 3 * x / 4) *
        ((7 / 4 : ℝ) * exp (-1) * exp (-x / 8))) ≤ 240 / 1000 := by
      have hlen : (1 / 2 : ℝ) * ((x - 1) - 3 * x / 4) ≤ x / 8 := by linarith
      have h1 : (1 / 2 : ℝ) * (((x - 1) - 3 * x / 4) * ((7 / 4 : ℝ) * exp (-1) * exp (-x / 8))) ≤
          (7 / 4 : ℝ) * exp (-1) * ((x / 8) * exp (-x / 8)) := by
        calc _ = ((1 / 2 : ℝ) * ((x - 1) - 3 * x / 4)) *
                ((7 / 4 : ℝ) * exp (-1) * exp (-x / 8)) := by ring
          _ ≤ (x / 8) * ((7 / 4 : ℝ) * exp (-1) * exp (-x / 8)) :=
                mul_le_mul_of_nonneg_right hlen (by positivity)
          _ = _ := by ring
      have h2 := mul_le_mul_of_nonneg_left hwe (show 0 ≤ (7 / 4 : ℝ) * exp (-1) by positivity)
      have h3 := mul_le_mul hexp_inv hexp_inv (exp_pos _).le (by norm_num)
      linarith
    exact ((mul_le_mul_of_nonneg_left hint3 (by norm_num)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hcoeff3 (by positivity))
  have hnn : 0 ≤ (2 * exp 1 / x) ^ x := by positivity
  linarith [hsplit, hp1, hp2, hp3]

/-- **Arratia–Tavaré (1992) Theorem 2**: for any finite type $V$ and integer $1 \le k < |V|$, the
normalized total-variation distance between `((uniformMeasure V).map (cycleVec k))` and
`poissonCycleMeasure k` is bounded by `arratiaTavareBound (|V| / k)`. -/
theorem probTvDist_map_cycleVec_poissonCycleMeasure_le (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < Fintype.card V) :
    probTvDist ((uniformMeasure V).map (cycleVec k)) (poissonCycleMeasure k) ≤
      arratiaTavareBound ((Fintype.card V : ℝ) / (k : ℝ)) := by
  set n := Fintype.card V; set x := (n : ℝ) / (k : ℝ)
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 < x := (one_lt_div hk0).mpr (by exact_mod_cast hkn)
  have hmeas : Measurable (cycleVec k : Perm V → Fin k → ℕ) := measurable_of_countable _
  have instPM : IsProbabilityMeasure ((uniformMeasure V).map (cycleVec k)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  by_cases hx6 : x ≤ 6
  · exact (probTvDist_le_one _ _).trans (one_le_arratiaTavareBound_of_le_six hx1 hx6)
  push Not at hx6
  rw [probTvDist_map_cycleVec_poissonCycleMeasure_eq V, sum_range_succ]
  have htail_le : (poissonCycleMeasure k).real {a : Fin k → ℕ | n < cycleSum k a} ≤
      exp (-1) * (exp 1 / x) ^ x :=
    (measureReal_mono fun a ha ↦ by
      simp only [_root_.Set.mem_ofPred_eq] at ha ⊢
      rw [show x * (k : ℝ) = (n : ℝ) from div_mul_cancel₀ _ hk0.ne']; exact_mod_cast ha.le).trans
      (poissonCycleMeasure_real_cycleSum_ge_le hk1 hx1.le)
  have hrn_le : (poissonCycleMeasure k).real {a : Fin k → ℕ | cycleSum k a = n} *
      |1 - exp (harmonic k : ℝ) * noShortCyclesProb k (n - n)| ≤ (exp 1 / x) ^ x := by
    rw [Nat.sub_self, noShortCyclesProb_zero, mul_one]
    have he1 : 1 ≤ exp (harmonic k : ℝ) := one_le_exp (by
      rw [harmonic, Rat.cast_sum]; exact sum_nonneg fun _ _ ↦ by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr he1), neg_sub]
    refine (mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg).trans ?_
    rw [mul_comm]; exact exp_harmonic_mul_poissonCycleMeasure_real_cycleSum_le hk1 (by omega)
  have ht3_part : (1 / 2 : ℝ) *
      ((poissonCycleMeasure k).real {a : Fin k → ℕ | n < cycleSum k a} +
        (poissonCycleMeasure k).real {a : Fin k → ℕ | cycleSum k a = n} *
          |1 - exp (harmonic k : ℝ) * noShortCyclesProb k (n - n)|) ≤
      3 * (x / exp 1) ^ (-x) := by
    rw [show (x / exp 1) ^ (-x) = (exp 1 / x) ^ x by
      rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]]
    nlinarith [exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0),
      show (0 : ℝ) ≤ (exp 1 / x) ^ x by positivity]
  have hcont := continuousOn_decayHNegDeriv_sub x
  have hnn (t : ℝ) (ht : t ≤ x - 1) : 0 ≤ decayHNegDeriv (x - t) := by
    have hxt : 0 < x - t := by linarith
    exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg
      (add_nonneg (log_nonneg (by linarith)) (inv_nonneg.mpr hxt.le)) hxt.le))
      (rpow_nonneg (div_nonneg (exp_pos 1).le hxt.le) _)
  have hr_bd (r : ℕ) (hr : r ∈ range n) :
      |1 - exp (harmonic k : ℝ) * noShortCyclesProb k (n - r)| ≤
      decayH x + ∫ t in (0 : ℝ)..(x - 1),
        (_root_.Set.Iic ((r : ℝ) / (k : ℝ))).indicator (fun t ↦ decayHNegDeriv (x - t)) t := by
    set u := (r : ℝ) / (k : ℝ); set c := min u (x - 1)
    have hc0 : 0 ≤ c := le_min (by positivity) (by linarith)
    have hc1 : c ≤ x - 1 := min_le_right _ _
    have hint1 : IntervalIntegrable (fun t ↦ decayHNegDeriv (x - t)) volume 0 c :=
      (hcont.mono (_root_.Set.Icc_subset_Icc le_rfl hc1)).intervalIntegrable_of_Icc hc0
    have hftc : decayH (x - c) = decayH x + ∫ t in (0 : ℝ)..c, decayHNegDeriv (x - t) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_decayH_sub
          (by rw [_root_.Set.uIcc_of_le hc0] at ht; linarith [ht.2])) hint1
      simp only [sub_zero] at h1; linarith
    have hi1 : IntervalIntegrable
        ((_root_.Set.Iic u).indicator fun t ↦ decayHNegDeriv (x - t)) volume 0 c :=
      hint1.congr fun t ht ↦ by
        rw [_root_.Set.uIoc_of_le hc0] at ht
        have htu : t ∈ _root_.Set.Iic u := ht.2.trans (min_le_left _ _)
        exact (_root_.Set.indicator_of_mem htu (fun t ↦ decayHNegDeriv (x - t))).symm
    have hi2_ae : ∀ t ∈ _root_.Set.uIoc c (x - 1),
        (_root_.Set.Iic u).indicator (fun t ↦ decayHNegDeriv (x - t)) t = 0 := fun t ht ↦ by
      rw [_root_.Set.uIoc_of_le hc1] at ht
      by_cases huc : u < x - 1
      · have : c = u := min_eq_left huc.le
        rw [_root_.Set.indicator_of_notMem
          (by simp only [_root_.Set.mem_Iic, not_le]; linarith [ht.1])]
      · have : c = x - 1 := min_eq_right (not_lt.mp huc); linarith [ht.1, ht.2]
    have hind : ∫ t in (0 : ℝ)..(x - 1),
        (_root_.Set.Iic u).indicator (fun t ↦ decayHNegDeriv (x - t)) t =
        ∫ t in (0 : ℝ)..c, decayHNegDeriv (x - t) := by
      have hi2 := (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))).congr fun t ht ↦
        (hi2_ae t ht).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_congr_ae (a := c) (b := x - 1) (Eventually.of_forall hi2_ae),
        intervalIntegral.integral_zero, add_zero]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [_root_.Set.uIcc_of_le hc0] at ht
        exact _root_.Set.indicator_of_mem (ht.2.trans (min_le_left _ _)) _
    rw [hind, ← hftc]
    by_cases hnr : k < n - r
    · have hu_le : u ≤ x - 1 := by
        dsimp only [u, x]; rw [div_le_iff₀ hk0, sub_mul, one_mul, div_mul_cancel₀ _ hk0.ne']
        linarith [show (r : ℝ) + (k : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : r + k ≤ n)]
      rw [show c = u from min_eq_left hu_le, show x - u = ((n - r : ℕ) : ℝ) / (k : ℝ) by
        dsimp only [u, x]; rw [← sub_div, Nat.cast_sub (by have := mem_range.mp hr; omega)],
        abs_sub_comm]
      exact abs_exp_harmonic_mul_noShortCyclesProb_sub_one_le hk1 hnr
    · push Not at hnr
      have hrp : 1 ≤ n - r := by have := mem_range.mp hr; omega
      have hceq : c = x - 1 := min_eq_right (by
        dsimp only [u, x]; rw [le_div_iff₀ hk0, sub_mul, one_mul, div_mul_cancel₀ _ hk0.ne']
        linarith [show (n : ℝ) ≤ (r : ℝ) + (k : ℝ) by exact_mod_cast (by omega : n ≤ r + k)])
      rw [noShortCyclesProb_eq_zero_of_le hrp hnr, mul_zero, sub_zero, abs_one,
        hceq, sub_sub_cancel]
      unfold decayH; rw [div_one, rpow_one, div_one]; linarith [exp_one_gt_d9]
  have hint_ind (r : ℕ) (a b : ℝ) (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ x - 1) :
      IntervalIntegrable (fun t ↦ (poissonCycleMeasure k).real {z | cycleSum k z = r} *
        (_root_.Set.Iic ((r : ℝ) / (k : ℝ))).indicator (fun t ↦ decayHNegDeriv (x - t)) t)
        volume a b := by
    have hi : IntervalIntegrable (fun t ↦ decayHNegDeriv (x - t)) volume a b :=
      (hcont.mono (_root_.Set.Icc_subset_Icc ha0 hb1)).intervalIntegrable_of_Icc hab
    exact IntervalIntegrable.const_mul
      ⟨hi.1.indicator measurableSet_Iic, hi.2.indicator measurableSet_Iic⟩ _
  have hdisj_k : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ →
      _root_.Disjoint {a : Fin k → ℕ | cycleSum k a = r₁} {a : Fin k → ℕ | cycleSum k a = r₂} :=
    fun _ _ hne ↦ _root_.Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hpt_sum (t : ℝ) (ht : t ≤ x - 1) :
      ∑ r ∈ range n, (poissonCycleMeasure k).real {a | cycleSum k a = r} *
        (_root_.Set.Iic ((r : ℝ) / (k : ℝ))).indicator (fun t ↦ decayHNegDeriv (x - t)) t ≤
      decayHNegDeriv (x - t) *
        (poissonCycleMeasure k).real {a : Fin k → ℕ | t * (k : ℝ) ≤ (cycleSum k a : ℝ)} := by
    have hite (r : ℕ) : (poissonCycleMeasure k).real {a | cycleSum k a = r} *
        (_root_.Set.Iic ((r : ℝ) / (k : ℝ))).indicator (fun t ↦ decayHNegDeriv (x - t)) t =
        (if t ≤ (r : ℝ) / (k : ℝ) then
            (poissonCycleMeasure k).real {a | cycleSum k a = r}
          else 0) * decayHNegDeriv (x - t) := by
      by_cases htr : t ≤ (r : ℝ) / (k : ℝ)
      · rw [_root_.Set.indicator_of_mem htr, ite_eq_left htr]
      · rw [_root_.Set.indicator_of_notMem htr, ite_eq_right htr, mul_zero, zero_mul]
    simp_rw [hite, ← sum_mul, mul_comm _ (decayHNegDeriv (x - t))]
    refine mul_le_mul_of_nonneg_left ?_ (hnn t ht)
    rw [← sum_filter, ← measureReal_biUnion_finset
      (fun r₁ _ r₂ _ hne ↦ hdisj_k r₁ r₂ hne) (fun _ _ ↦ MeasurableSet.of_discrete)]
    refine measureReal_mono fun a ha ↦ ?_
    simp only [_root_.Set.mem_iUnion, mem_filter, _root_.Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨r, ⟨-, htr⟩, heq⟩ := ha; rw [heq]; exact (le_div_iff₀ hk0).mp htr
  have hmain_sum : ∑ r ∈ range n,
      (poissonCycleMeasure k).real {a : Fin k → ℕ | cycleSum k a = r} *
        |1 - exp (harmonic k : ℝ) * noShortCyclesProb k (n - r)| ≤
      decayH (x - 1) + ∫ t in (1 : ℝ)..(x - 1),
        decayHNegDeriv (x - t) * (exp (-1) * (exp 1 / t) ^ t) := by
    have hP1 : ∑ r ∈ range n, (poissonCycleMeasure k).real {a | cycleSum k a = r} ≤ 1 := by
      rw [← measureReal_biUnion_finset (fun r₁ _ r₂ _ hne ↦ hdisj_k r₁ r₂ hne)
        (fun _ _ ↦ MeasurableSet.of_discrete)]
      exact measureReal_le_one
    have h1 : ∑ r ∈ range n,
        (poissonCycleMeasure k).real {a | cycleSum k a = r} *
          |1 - exp (harmonic k : ℝ) * noShortCyclesProb k (n - r)| ≤
        decayH x + ∫ t in (0 : ℝ)..(x - 1), ∑ r ∈ range n,
          (poissonCycleMeasure k).real {a | cycleSum k a = r} *
            (_root_.Set.Iic ((r : ℝ) / (k : ℝ))).indicator (fun t ↦ decayHNegDeriv (x - t)) t := by
      calc _ ≤ ∑ r ∈ range n, ((poissonCycleMeasure k).real {a | cycleSum k a = r} * decayH x +
                ∫ t in (0 : ℝ)..(x - 1), (poissonCycleMeasure k).real {a | cycleSum k a = r} *
                  (_root_.Set.Iic ((r : ℝ) / (k : ℝ))).indicator
                    (fun t ↦ decayHNegDeriv (x - t)) t) :=
            sum_le_sum fun r hr ↦ by
              rw [intervalIntegral.integral_const_mul, ← mul_add]
              exact mul_le_mul_of_nonneg_left (hr_bd r hr) measureReal_nonneg
        _ = (∑ r ∈ range n, (poissonCycleMeasure k).real {a | cycleSum k a = r}) * decayH x +
              ∫ t in (0 : ℝ)..(x - 1), ∑ r ∈ range n,
                (poissonCycleMeasure k).real {a | cycleSum k a = r} *
                  (_root_.Set.Iic ((r : ℝ) / (k : ℝ))).indicator
                    (fun t ↦ decayHNegDeriv (x - t)) t := by
            rw [sum_add_distrib, ← sum_mul, (intervalIntegral.integral_finsetSum
              fun r _ ↦ hint_ind r 0 (x - 1) (by linarith) le_rfl le_rfl).symm]
        _ ≤ _ := add_le_add_left (mul_le_of_le_one_left (by dsimp [decayH]; positivity) hP1) _
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (IntervalIntegrable.sum (range n) fun r _ ↦ hint_ind r 0 1 (by norm_num) le_rfl (by linarith))
      (IntervalIntegrable.sum (range n)
        fun r _ ↦ hint_ind r 1 (x - 1) (by linarith) (by norm_num) le_rfl)).symm
    simp only [Finset.sum_apply] at hsp
    have hi01 : IntervalIntegrable (fun t ↦ decayHNegDeriv (x - t)) volume 0 1 :=
      (hcont.mono (_root_.Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
        (by norm_num)
    have hftc1 : ∫ t in (0 : ℝ)..1, decayHNegDeriv (x - t) = decayH (x - 1) - decayH x := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_decayH_sub
          (by rw [_root_.Set.uIcc_of_le (by norm_num)] at ht; linarith [ht.2])) hi01
    have h01 : ∫ t in (0 : ℝ)..1, ∑ r ∈ range n,
          (poissonCycleMeasure k).real {a | cycleSum k a = r} *
            (_root_.Set.Iic ((r : ℝ) / (k : ℝ))).indicator (fun t ↦ decayHNegDeriv (x - t)) t ≤
        decayH (x - 1) - decayH x := by
      rw [← hftc1]
      exact intervalIntegral.integral_mono_on (by norm_num)
        ((IntervalIntegrable.sum (range n)
          fun r _ ↦ hint_ind r 0 1 (by norm_num) le_rfl (by linarith)).congr
          fun t _ ↦ Finset.sum_apply t _ _) hi01
        fun t ht ↦ (hpt_sum t (by linarith [ht.2])).trans
          (mul_le_of_le_one_right (hnn t (by linarith [ht.2])) measureReal_le_one)
    have h1x : ∫ t in (1 : ℝ)..(x - 1), ∑ r ∈ range n,
          (poissonCycleMeasure k).real {a | cycleSum k a = r} *
            (_root_.Set.Iic ((r : ℝ) / (k : ℝ))).indicator (fun t ↦ decayHNegDeriv (x - t)) t ≤
        ∫ t in (1 : ℝ)..(x - 1), decayHNegDeriv (x - t) * (exp (-1) * (exp 1 / t) ^ t) :=
      intervalIntegral.integral_mono_on (by linarith)
        ((IntervalIntegrable.sum (range n)
          fun r _ ↦ hint_ind r 1 (x - 1) (by linarith) (by norm_num) le_rfl).congr
          fun t _ ↦ Finset.sum_apply t _ _)
        ((continuousOn_pinsker_integrand x).intervalIntegrable_of_Icc (by linarith)) fun t ht ↦
          (hpt_sum t ht.2).trans (mul_le_mul_of_nonneg_left
            (poissonCycleMeasure_real_cycleSum_ge_le hk1 ht.1) (hnn t ht.2))
    linarith
  have ht1_ge := arratiaTavareBound_first_ge_rpow (by linarith : 2 < x)
  have ht2_nn : 0 ≤ 1 / ((Nat.ceil x).factorial : ℝ) := by positivity
  have hpins := integral_decayH_pinsker_le hx6
  unfold arratiaTavareBound; linarith

/-- Logarithmic asymptotic of the Arratia–Tavaré bound:
$\frac{\log(\mathrm{arratiaTavareBound}(x))}{x \log x} \to -1$ as $x \to \infty$. -/
theorem tendsto_log_arratiaTavareBound_div_mul_log :
    Tendsto (fun x : ℝ ↦ log (arratiaTavareBound x) / (x * log x)) atTop (𝓝 (-1)) := by
  have hlower : ∀ᶠ x : ℝ in atTop,
      -1 + log (2 * exp 1) / log x ≤ log (arratiaTavareBound x) / (x * log x) := by
    filter_upwards [eventually_gt_atTop (6 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < log x := log_pos (by linarith)
    have hle : (2 * exp 1 / x) ^ x ≤ arratiaTavareBound x := by
      have ht1 := arratiaTavareBound_first_ge_rpow (by linarith : 2 < x)
      have ht2 : 0 ≤ 1 / ((Nat.ceil x).factorial : ℝ) := by positivity
      have ht3 : 0 ≤ 3 * (x / exp 1) ^ (-x) :=
        mul_nonneg (by norm_num) (rpow_nonneg (by positivity) _)
      unfold arratiaTavareBound; linarith
    have hlog := log_le_log (by positivity) hle
    rw [exp_div_rpow_eq _ _ (by positivity) hx0, log_exp] at hlog
    rw [le_div_iff₀ (mul_pos hx0 hlogx)]
    exact (by field_simp [hlogx.ne']; ring :
      (-1 + log (2 * exp 1) / log x) * (x * log x) = x * (log (2 * exp 1) - log x)).trans_le hlog
  have hupper : ∀ᶠ x : ℝ in atTop, log (arratiaTavareBound x) / (x * log x) ≤
      log 10 / (x * log x) + ((x - 1) / x) * (log (2 * exp 1) / log x - log (x - 1) / log x) := by
    filter_upwards [eventually_gt_atTop (6 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < log x := log_pos (by linarith)
    set m := Nat.ceil x; set k := m - 1
    have hm7 : 7 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hx.trans_le (Nat.le_ceil x))
    have hkm : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast (by omega : m = k + 1)
    have hk_ge : x - 1 ≤ (k : ℝ) := by linarith [Nat.le_ceil x]
    have ht1_le : sqrt (2 * π * (m : ℝ)) * (2 : ℝ) ^ k / (k.factorial : ℝ) ≤
        2 * (2 * exp 1 / (x - 1)) ^ (x - 1) := by
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : sqrt (2 * π * (m : ℝ)) * (2 : ℝ) ^ k / (k.factorial : ℝ) ≤
          sqrt ((m : ℝ) / (k : ℝ)) * (2 * exp 1 / (k : ℝ)) ^ k := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Stirling.le_factorial_stirling k)).trans_eq ?_
        have hsq : sqrt ((m : ℝ) / (k : ℝ)) =
            sqrt (2 * π * (m : ℝ)) / sqrt (2 * π * (k : ℝ)) := by
          rw [← sqrt_div (by positivity), mul_div_mul_left _ _ (by positivity)]
        rw [hsq]; nth_rw 2 [div_pow]; rw [mul_pow, div_pow]
        field_simp [sqrt_pos.mpr (by positivity : 0 < 2 * π * (k : ℝ)), exp_pos 1, hk0]
      have hsq2 : sqrt ((m : ℝ) / (k : ℝ)) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,
        (div_le_iff₀ hk0).mpr
          (by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega); linarith)⟩
      have hanti := exp_div_rpow_antitone (c := 2 * exp 1) (by positivity)
        (by rw [mul_div_cancel_right₀ _ (exp_pos 1).ne']; linarith) hk_ge
      rw [rpow_natCast] at hanti
      exact h1.trans (mul_le_mul hsq2 hanti (by positivity) (by norm_num))
    have ht1_ge := arratiaTavareBound_first_ge_rpow (by linarith : 2 < x)
    have ht2_le : 1 / ((m.factorial : ℝ)) ≤
        sqrt (2 * π * (m : ℝ)) * (2 : ℝ) ^ k / (k.factorial : ℝ) := by
      have hnum : (1 : ℝ) ≤ sqrt (2 * π * (m : ℝ)) * (2 : ℝ) ^ k :=
        one_le_mul_of_one_le_of_one_le
          (one_le_sqrt.mpr
            (by nlinarith [pi_gt_three, show (7 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm7]))
          (one_le_pow₀ (by norm_num))
      exact (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos k))
        (Nat.cast_le.mpr (Nat.factorial_le (by omega)))).trans
        (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _))
    have ht3_le : 3 * (x / exp 1) ^ (-x) ≤
        3 * (sqrt (2 * π * (m : ℝ)) * (2 : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [show (x / exp 1) ^ (-x) = (exp 1 / x) ^ x by
        rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]]
      exact mul_le_mul_of_nonneg_left
        ((rpow_le_rpow (by positivity) (by gcongr; linarith [exp_pos 1]) hx0.le).trans ht1_ge)
        (by norm_num)
    have hF_le : arratiaTavareBound x ≤ 10 * (2 * exp 1 / (x - 1)) ^ (x - 1) := by
      unfold arratiaTavareBound; linarith
    have hF_pos : 0 < arratiaTavareBound x := lt_of_lt_of_le (by positivity) (ht1_ge.trans (by
      have ht2 : 0 ≤ 1 / ((Nat.ceil x).factorial : ℝ) := by positivity
      have ht3 : 0 ≤ 3 * (x / exp 1) ^ (-x) :=
        mul_nonneg (by norm_num) (rpow_nonneg (by positivity) _)
      unfold arratiaTavareBound; linarith))
    have hlog := log_le_log hF_pos hF_le
    rw [log_mul (by norm_num) (rpow_pos_of_pos (div_pos (by positivity) (by linarith)) _).ne',
      exp_div_rpow_eq _ _ (by positivity) (by linarith : 0 < x - 1), log_exp] at hlog
    rw [div_le_iff₀ (mul_pos hx0 hlogx)]
    exact hlog.trans_eq (by field_simp [hx0.ne', hlogx.ne'])
  have hlog_inf := tendsto_log_atTop
  have hinv_log : Tendsto (fun x : ℝ ↦ log (2 * exp 1) / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have h1_sub_inv : Tendsto (fun x : ℝ ↦ (1 : ℝ) - x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have hlog_ratio : Tendsto (fun x : ℝ ↦ log (x - 1) / log x) atTop (𝓝 1) := by
    refine Tendsto.congr' (by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      rw [show x - 1 = x * (1 - x⁻¹) by field_simp [show x ≠ 0 by linarith],
        log_mul (by linarith) (sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ (by linarith)).ne'),
        add_div, div_self (log_pos (by linarith)).ne']) ?_
    have hsub1 : Tendsto (fun x : ℝ ↦ log (1 - x⁻¹)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp h1_sub_inv
    simpa using tendsto_const_nhds.add (hsub1.div_atTop hlog_inf)
  have hxm1 : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 1) :=
    Tendsto.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [sub_div, div_self hx.ne', one_div]) h1_sub_inv
  have hhi_lim : Tendsto (fun x : ℝ ↦ log 10 / (x * log x) +
      ((x - 1) / x) * (log (2 * exp 1) / log x - log (x - 1) / log x)) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ hlog_inf)).add
      (hxm1.mul (hinv_log.sub hlog_ratio))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.add hinv_log) hhi_lim hlower hupper

end ArratiaTavare

/-! ### 3. Concrete `Fin 3` total-variation witness -/

section FinThreeWitness

/-- Non-degenerate concrete witness on `Perm (Fin 3)` with $k = 1$: equipping `Perm (Fin 3)`
locally with `⊤` yields a probability measure whose pushforward along `cycleVec 1` has
strictly positive total-variation distance from `poissonCycleMeasure 1`, bounded above by
`arratiaTavareBound 3`. -/
theorem exists_measurableSpace_perm_fin_three_poisson_witness :
    ∃ (m : MeasurableSpace (Perm (Fin 3))),
      @IsProbabilityMeasure (Perm (Fin 3)) m (@uniformMeasure (Fin 3) m) ∧
      0 < probTvDist ((@uniformMeasure (Fin 3) m).map (cycleVec 1)) (poissonCycleMeasure 1) ∧
      probTvDist ((@uniformMeasure (Fin 3) m).map (cycleVec 1)) (poissonCycleMeasure 1) ≤
        arratiaTavareBound 3 := by
  let instMS : MeasurableSpace (Perm (Fin 3)) := ⊤
  have instMSC : MeasurableSingletonClass (Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  have hmeas : Measurable (cycleVec 1 : Perm (Fin 3) → Fin 1 → ℕ) := measurable_of_countable _
  have instPM : IsProbabilityMeasure ((uniformMeasure (Fin 3)).map (cycleVec 1)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine ⟨⊤, inferInstance, ?_, by
    simpa [Fintype.card_fin] using
      probTvDist_map_cycleVec_poissonCycleMeasure_le (Fin 3) le_rfl (by decide)⟩
  let a : Fin 1 → ℕ := fun _ ↦ 2
  have hμ0 : ((uniformMeasure (Fin 3)).map (cycleVec 1)).real {a} = 0 := by
    rw [measureReal_def, Measure.map_apply hmeas (measurableSet_singleton a)]
    have hpre : cycleVec 1 ⁻¹' {a} = {σ : Perm (Fin 3) | cycleVec 1 σ = a} := rfl
    rw [hpre, ← measureReal_def, uniformMeasure_real_cycleVec_eq_of_le (Fin 3) (by simp [a])]
    simp [a, noShortCyclesProb_eq_zero_of_le le_rfl le_rfl]
  have hνpos : 0 < (poissonCycleMeasure 1).real {a} := by
    rw [poissonCycleMeasure_real_singleton]; positivity
  have hle := abs_measureReal_sub_le_probTvDist
    ((uniformMeasure (Fin 3)).map (cycleVec 1)) (poissonCycleMeasure 1) (measurableSet_singleton a)
  rw [hμ0, zero_sub, abs_neg, abs_of_pos hνpos] at hle; exact lt_of_lt_of_le hνpos hle

end FinThreeWitness

end Equiv.Perm
