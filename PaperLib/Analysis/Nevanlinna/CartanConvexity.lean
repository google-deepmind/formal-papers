module

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Cartan Convexity, Transcendence Quotient Monotonicity, and Order < 1/2 Log-Derivative Vanishing

This module establishes three foundational convexity and growth-rate results in Nevanlinna value
distribution theory on `ℂ`:

1. **Cartan Convexity**: For every meromorphic function `f : ℂ → ℂ`, the map
   `t ↦ characteristic f ⊤ (Real.exp t)` is convex on `[0, ∞)`.
2. **Transcendence Quotient Monotonicity**: For every transcendental meromorphic function `f`,
   `characteristic f ⊤ r / Real.log r → +∞` (characterizing transcendence among meromorphic
   functions), and `r ↦ characteristic f ⊤ r / Real.log r` is strictly increasing on `[R₀, ∞)`
   for some `R₀ > 1`.
3. **Exceptional-Set-Free Logarithmic Derivative Vanishing (`ρ(f) < 1 / 2`)**: When
   `nevanlinnaOrder f < 1 / 2`, the Gol'dberg--Grinshtein `L^{1/2}` estimate with `R = 2 * r`
   yields `proximity (logDeriv f) ⊤ r → 0` and `proximity (iteratedDeriv n f · / f ·) ⊤ r → 0`
   as `r → +∞` without any exceptional set of radii.

## Main declarations

* `ValueDistribution.convexOn_characteristic_comp_exp`
* `ValueDistribution.tendsto_characteristic_div_log_atTop_of_isTranscendental`
* `ValueDistribution.isTranscendental_iff_tendsto_characteristic_div_log`
* `ValueDistribution.strictMonoOn_characteristic_div_log_of_isTranscendental`
* `ValueDistribution.tendsto_proximity_deriv_div_zero_of_nevanlinnaOrder_lt_half`
* `ValueDistribution.tendsto_proximity_iteratedDeriv_div_zero_of_nevanlinnaOrder_lt_half`
-/

@[expose] public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace ValueDistribution

/-! ### Section 1: Cartan Convexity of `t ↦ T(e^t, f)` -/

section CartanConvexity

private lemma max_sub_convex_ineq {u v a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    max (a * u + b * v - c) 0 ≤ a * max (u - c) 0 + b * max (v - c) 0 := by
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
    (mul_nonneg hb (le_max_right _ _)))
  have hlin : a * u + b * v - c = a * (u - c) + b * (v - c) := by
    calc a * u + b * v - c = a * u + b * v - (a + b) * c := by rw [hab, one_mul]
      _ = a * (u - c) + b * (v - c) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

private lemma locallyFinsupp_logCounting_exp_eq_sum {D : Function.locallyFinsupp ℂ ℤ}
    {s M : ℝ} (hs : s ≤ M) {S : Finset ℂ}
    (hS : (D.toClosedBall (Real.exp M)).support ⊆ S) :
    D.logCounting (Real.exp s) =
      (∑ z ∈ S, if z = 0 then (0 : ℝ) else (D z : ℝ) * max (s - Real.log ‖z‖) 0) +
        (D 0 : ℝ) * s := by
  classical
  have hes_pos : 0 < Real.exp s := Real.exp_pos s
  have heM_pos : 0 < Real.exp M := Real.exp_pos M
  have hes_le : Real.exp s ≤ Real.exp M := Real.exp_le_exp.mpr hs
  have habs_s : |Real.exp s| = Real.exp s := abs_of_pos hes_pos
  have habs_M : |Real.exp M| = Real.exp M := abs_of_pos heM_pos
  have hsupp : Function.support (fun z : ℂ ↦
      (D.toClosedBall (Real.exp s) z : ℝ) * Real.log (Real.exp s * ‖z‖⁻¹)) ⊆ S := by
    intro z hz
    rw [Function.mem_support] at hz
    have hDz_ne : D.toClosedBall (Real.exp s) z ≠ 0 := fun h0 ↦ hz (by simp [h0])
    have hmem_s : z ∈ closedBall (0 : ℂ) |Real.exp s| :=
      Function.locallyFinsuppWithin.toClosedBall_support_subset_closedBall D hDz_ne
    have hmem_M : z ∈ closedBall (0 : ℂ) |Real.exp M| :=
      closedBall_subset_closedBall (by rw [habs_s, habs_M]; exact hes_le) hmem_s
    apply hS
    rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem_M]
    rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem_s] at hDz_ne
    exact hDz_ne
  rw [Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Real.log_exp, finsum_eq_sum_of_support_subset _ hsupp]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz0]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    by_cases hzs : ‖z‖ ≤ Real.exp s
    · have hmem : z ∈ closedBall (0 : ℂ) |Real.exp s| := by
        rwa [mem_closedBall_zero_iff, habs_s]
      rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem,
        Real.log_mul hes_pos.ne' (inv_ne_zero hz_pos.ne'), Real.log_inv, Real.log_exp,
        ← sub_eq_add_neg]
      have hsub_nn : 0 ≤ s - Real.log ‖z‖ := by
        have hle := Real.log_le_log hz_pos hzs
        rw [Real.log_exp] at hle
        linarith
      rw [max_eq_left hsub_nn]
    · have hnot : z ∉ closedBall (0 : ℂ) |Real.exp s| := by
        rwa [mem_closedBall_zero_iff, habs_s]
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot, Int.cast_zero, zero_mul]
      have hsub_neg : s - Real.log ‖z‖ < 0 := by
        have hlt := Real.log_lt_log hes_pos (lt_of_not_ge hzs)
        rw [Real.log_exp] at hlt
        linarith
      rw [max_eq_right hsub_neg.le, mul_zero]

private lemma convexOn_locallyFinsupp_logCounting_comp_exp {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) : ConvexOn ℝ Set.univ (fun t : ℝ ↦ D.logCounting (Real.exp t)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  set M := max u v
  have huM : u ≤ M := le_max_left u v
  have hvM : v ≤ M := le_max_right u v
  have htM : a * u + b * v ≤ M := by
    calc a * u + b * v ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left huM ha) (mul_le_mul_of_nonneg_left hvM hb)
      _ = M := by linear_combination M * hab
  have hfin : (D.toClosedBall (Real.exp M)).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall (0 : ℂ) |Real.exp M|)
  set S := hfin.toFinset
  have hS : (D.toClosedBall (Real.exp M)).support ⊆ S := fun z hz ↦ hfin.mem_toFinset.mpr hz
  simp only [smul_eq_mul]
  rw [locallyFinsupp_logCounting_exp_eq_sum htM hS,
    locallyFinsupp_logCounting_exp_eq_sum huM hS,
    locallyFinsupp_logCounting_exp_eq_sum hvM hS]
  simp only [mul_add, Finset.mul_sum]
  have hlin : (D 0 : ℝ) * (a * u + b * v) = a * ((D 0 : ℝ) * u) + b * ((D 0 : ℝ) * v) := by
    ring
  have hsum : (∑ z ∈ S, if z = 0 then (0 : ℝ) else
      (D z : ℝ) * max (a * u + b * v - Real.log ‖z‖) 0) ≤
      (∑ z ∈ S, a * if z = 0 then (0 : ℝ) else (D z : ℝ) * max (u - Real.log ‖z‖) 0) +
      (∑ z ∈ S, b * if z = 0 then (0 : ℝ) else (D z : ℝ) * max (v - Real.log ‖z‖) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp only [hz0, ↓reduceIte]
      have hDz_nn : (0 : ℝ) ≤ (D z : ℝ) := Int.cast_nonneg (hD z)
      calc (D z : ℝ) * max (a * u + b * v - Real.log ‖z‖) 0
          ≤ (D z : ℝ) * (a * max (u - Real.log ‖z‖) 0 + b * max (v - Real.log ‖z‖) 0) :=
            mul_le_mul_of_nonneg_left (max_sub_convex_ineq ha hb hab) hDz_nn
        _ = a * ((D z : ℝ) * max (u - Real.log ‖z‖) 0) +
              b * ((D z : ℝ) * max (v - Real.log ‖z‖) 0) := by ring
  linarith

/-- **Cartan convexity**: for every meromorphic function `f : ℂ → ℂ`, the map
`t ↦ characteristic f ⊤ (Real.exp t)` is convex on `[0, ∞)`. -/
theorem convexOn_characteristic_comp_exp {f : ℂ → ℂ} (hf : Meromorphic f) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ characteristic f ⊤ (Real.exp t)) := by
  obtain ⟨const, hconst⟩ := characteristic_top_eq_circleAverage_add_const hf
  refine ⟨convex_Ici 0, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [hconst _ (Real.exp_pos _).ne', hconst _ (Real.exp_pos _).ne',
    hconst _ (Real.exp_pos _).ne']
  have hi_u : CircleIntegrable (fun x : ℂ ↦ logCounting f x (Real.exp u)) 0 1 :=
    circleIntegrable_logCounting hf
  have hi_v : CircleIntegrable (fun x : ℂ ↦ logCounting f x (Real.exp v)) 0 1 :=
    circleIntegrable_logCounting hf
  have hi_au : CircleIntegrable (fun x : ℂ ↦ a * logCounting f x (Real.exp u)) 0 1 :=
    hi_u.smul a
  have hi_bv : CircleIntegrable (fun x : ℂ ↦ b * logCounting f x (Real.exp v)) 0 1 :=
    hi_v.smul b
  have hi_comb : CircleIntegrable (fun x : ℂ ↦
      a * logCounting f x (Real.exp u) + b * logCounting f x (Real.exp v)) 0 1 :=
    hi_au.add hi_bv
  have havg_le : circleAverage (fun x : ℂ ↦ logCounting f x (Real.exp (a * u + b * v))) 0 1 ≤
      circleAverage (fun x : ℂ ↦
        a * logCounting f x (Real.exp u) + b * logCounting f x (Real.exp v)) 0 1 := by
    refine circleAverage_mono (circleIntegrable_logCounting hf) hi_comb fun x _ ↦ ?_
    rw [logCounting_coe]
    have hconv := (convexOn_locallyFinsupp_logCounting_comp_exp
      (D := (divisor (fun z ↦ f z - x) univ)⁺) (posPart_nonneg _)).2
      (mem_univ u) (mem_univ v) ha hb hab
    simpa [smul_eq_mul] using hconv
  have havg_rhs : circleAverage (fun x : ℂ ↦
        a * logCounting f x (Real.exp u) + b * logCounting f x (Real.exp v)) 0 1 =
      a * circleAverage (fun x : ℂ ↦ logCounting f x (Real.exp u)) 0 1 +
      b * circleAverage (fun x : ℂ ↦ logCounting f x (Real.exp v)) 0 1 := by
    rw [circleAverage_fun_add hi_au hi_bv]
    simp_rw [← smul_eq_mul, circleAverage_fun_smul]
  have hconst_comb : a * const + b * const = const := by
    calc a * const + b * const = (a + b) * const := by ring
      _ = const := by rw [hab, one_mul]
  linarith

end CartanConvexity

/-! ### Section 2: Growth and Strict Monotonicity of `T(r, f) / log r` -/

section TranscendentalQuotient

/-- For a transcendental meromorphic function `f : ℂ → ℂ`, `characteristic f ⊤ r / Real.log r`
tends to `+∞` as `r → +∞`. -/
theorem tendsto_characteristic_div_log_atTop_of_isTranscendental {f : ℂ → ℂ}
    (hf : IsTranscendental f) :
    Tendsto (fun r : ℝ ↦ characteristic f ⊤ r / Real.log r) atTop atTop := by
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < Real.log r / characteristic f ⊤ r := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hf.2.1] with r hr1 hT
    exact div_pos (Real.log_pos hr1) hT
  have hnhds : Tendsto (fun r : ℝ ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf.2.2 hpos
  exact (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun r ↦ by simp [inv_div]

/-- A meromorphic function `f : ℂ → ℂ` is transcendental if and only if
`characteristic f ⊤ r / Real.log r → +∞` as `r → +∞`. -/
theorem isTranscendental_iff_tendsto_characteristic_div_log {f : ℂ → ℂ} (hf : Meromorphic f) :
    IsTranscendental f ↔
      Tendsto (fun r : ℝ ↦ characteristic f ⊤ r / Real.log r) atTop atTop := by
  refine ⟨tendsto_characteristic_div_log_atTop_of_isTranscendental, fun ht ↦ ⟨hf, ?_, ?_⟩⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ), ht.eventually_gt_atTop 0] with r hr1 hdiv
    have hlog : 0 < Real.log r := Real.log_pos hr1
    simpa [zero_mul] using (lt_div_iff₀ hlog).mp hdiv
  · exact (tendsto_inv_atTop_zero.comp ht).congr fun r ↦ by simp [inv_div]

/-- For a transcendental meromorphic function `f : ℂ → ℂ`, the quotient
`r ↦ characteristic f ⊤ r / Real.log r` is strictly increasing on `[R₀, ∞)` for some `R₀ > 1`. -/
theorem strictMonoOn_characteristic_div_log_of_isTranscendental {f : ℂ → ℂ}
    (hf : IsTranscendental f) :
    ∃ R₀ : ℝ, 1 < R₀ ∧
      StrictMonoOn (fun r : ℝ ↦ characteristic f ⊤ r / Real.log r) (Set.Ici R₀) := by
  let φ : ℝ → ℝ := fun t ↦ characteristic f ⊤ (Real.exp t)
  have hconv : ConvexOn ℝ (Set.Ici 0) φ := convexOn_characteristic_comp_exp hf.meromorphic
  have hlim_exp : Tendsto (fun t : ℝ ↦ φ t / t) atTop atTop := by
    have hcomp := (tendsto_characteristic_div_log_atTop_of_isTranscendental hf).comp
      Real.tendsto_exp_atTop
    exact hcomp.congr fun t ↦ by simp [φ, Real.log_exp]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim_exp.eventually_gt_atTop (φ 1))
  set T₀ : ℝ := max 2 T₁
  refine ⟨Real.exp T₀, Real.one_lt_exp_iff.mpr (by linarith [le_max_left 2 T₁]), ?_⟩
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hR₀_pos : 0 < Real.exp T₀ := Real.exp_pos T₀
  have hr₁_pos : 0 < r₁ := hR₀_pos.trans_le hr₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  set u : ℝ := Real.log r₁
  set v : ℝ := Real.log r₂
  have hu_ge : T₀ ≤ u := by
    simpa [u, Real.log_exp] using Real.log_le_log hR₀_pos hr₁
  have huv : u < v := Real.log_lt_log hr₁_pos hr₁₂
  have hu_gt1 : (1 : ℝ) < u := by linarith [le_max_left 2 T₁]
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
  have hv_pos : 0 < v := hu_pos.trans huv
  have hslope_le : (φ u - φ 1) / (u - 1) ≤ (φ v - φ u) / (v - u) :=
    hconv.slope_mono_adjacent (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hv_pos.le) hu_gt1 huv
  have hgt_one : φ 1 < φ u / u := hT₁ u ((le_max_right 2 T₁).trans hu_ge)
  have hslope_gt : φ u / u < (φ u - φ 1) / (u - 1) := by
    have hu1_pos : 0 < u - 1 := sub_pos.mpr hu_gt1
    rw [div_lt_div_iff₀ hu_pos hu1_pos]
    have hmul : u * φ 1 < φ u := by linarith [(lt_div_iff₀ hu_pos).mp hgt_one]
    nlinarith
  have hdiv_lt : φ u / u < φ v / v := by
    have hvu_pos : 0 < v - u := sub_pos.mpr huv
    have h2 : φ u / u < (φ v - φ u) / (v - u) := hslope_gt.trans_le hslope_le
    have hmul := (div_lt_div_iff₀ hu_pos hvu_pos).mp h2
    rw [div_lt_div_iff₀ hu_pos hv_pos]
    nlinarith
  simpa [φ, u, v, Real.exp_log hr₁_pos, Real.exp_log hr₂_pos] using hdiv_lt

end TranscendentalQuotient

/-! ### Section 3: Vanishing of `m(r, f^(n) / f)` for Meromorphic Functions of Order `< 1 / 2` -/

section OrderLtHalf

private lemma sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)), add_sq,
    Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg x)) (Real.sqrt_nonneg y)]

private lemma sqrt_finset_sum_le' {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ a ∈ s, 0 ≤ g a) : √(∑ a ∈ s, g a) ≤ ∑ a ∈ s, √(g a) := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun a _ ↦ Real.sqrt_nonneg _)]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hs_ih := ih (fun x hx ↦ hg x (Finset.mem_cons_of_mem hx))
    have hprod_nn : 0 ≤ 2 * √(g a) * ∑ x ∈ s, √(g x) :=
      mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    have hga := Real.sq_sqrt (hg a (Finset.mem_cons_self a s))
    linarith [add_sq (√(g a)) (∑ x ∈ s, √(g x))]

private lemma posLog_le_two_mul_sqrt' {x : ℝ} (hx : 0 ≤ x) : log⁺ x ≤ 2 * √x := by
  have hle : log⁺ √x ≤ |√x| := posLog_le_abs √x
  rw [abs_of_nonneg (Real.sqrt_nonneg x)] at hle
  calc log⁺ x = log⁺ ((√x) ^ 2) := by rw [Real.sq_sqrt hx]
    _ = 2 * log⁺ √x := by rw [posLog_pow, Nat.cast_ofNat]
    _ ≤ 2 * √x := by linarith

private lemma sqrt_abs_int_le (z : ℤ) : √|(z : ℝ)| ≤ |(z : ℝ)| := by
  by_cases hz : z = 0
  · simp [hz]
  · have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    rw [Real.sqrt_le_left (abs_nonneg _)]
    nlinarith

private lemma proximity_logDeriv_top_le_half_order {f : ℂ → ℂ} (hf : Meromorphic f)
    (htop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤) {r : ℝ} (hr1 : 1 ≤ r) :
    proximity (logDeriv f) ⊤ r ≤
      24 * √((2 * characteristic f ⊤ (2 * r) +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / r) +
      32 * (2 * characteristic f ⊤ (2 * r) +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / √r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  set R : ℝ := 2 * r
  have hrR : r < R := by dsimp [R]; linarith
  have hR0 : 0 < R := hr0.trans hrR
  set R₁ : ℝ := (r + R) / 2
  have hD₁_fin : (divisor f (closedBall 0 R₁)).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall 0 R₁)
  obtain ⟨R', hR'_mem, hR'_not_bad⟩ := (Ioo_infinite (show (r + R₁) / 2 < R₁ by
    dsimp [R₁]; linarith)).exists_notMem_finset (hD₁_fin.toFinset.image fun u : ℂ ↦ ‖u‖)
  have hrR' : r < R' := by dsimp [R₁] at hR'_mem; linarith [hR'_mem.1]
  have hR'R₁ : R' < R₁ := hR'_mem.2
  have hR'R : R' < R := by dsimp [R₁] at hR'R₁; linarith
  have hR'1 : 1 ≤ R' := hr1.trans hrR'.le
  have hR'0 : 0 < R' := zero_lt_one.trans_le hR'1
  have hR'r_ge : r / 4 ≤ R' - r := by dsimp [R₁, R] at hR'_mem; linarith [hR'_mem.1]
  have hRR'_ge : r / 2 ≤ R - R' := by dsimp [R₁, R] at hR'R₁; linarith
  have hsphere : ∀ ζ ∈ sphere (0 : ℂ) R', meromorphicOrderAt f ζ = 0 := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = R' := by simpa using hζ
    by_contra hne
    have hsupp : divisor f (closedBall 0 R₁) ζ ≠ 0 := by
      rw [hf.meromorphicOn.divisor_apply (mem_closedBall_zero_iff.mpr (by linarith))]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (htop ζ)
      rw [← hn, WithTop.untop₀_coe]
      rintro rfl
      exact hne hn.symm
    exact hR'_not_bad (hζ_norm ▸ Finset.mem_image_of_mem _ (hD₁_fin.mem_toFinset.mpr hsupp))
  have hD_fin : (divisor f (closedBall 0 R')).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall 0 R')
  let D := divisor f (closedBall 0 R')
  let S := hD_fin.toFinset
  have hS_lt : ∀ u ∈ S, ‖u‖ < R' := fun u hu ↦ by
    have hu_supp : D u ≠ 0 := hD_fin.mem_toFinset.mp hu
    have hu_CB : u ∈ closedBall (0 : ℂ) R' := D.supportWithinDomain hu_supp
    refine (mem_closedBall_zero_iff.mp hu_CB).lt_of_ne fun heq ↦ hu_supp ?_
    rw [hf.meromorphicOn.divisor_apply hu_CB, hsphere u (by simpa using heq)]
    simp
  let c₀ : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hc₀_nn : 0 ≤ c₀ := le_max_of_le_left (abs_nonneg _)
  let X : ℝ := 2 * characteristic f ⊤ R + c₀
  have hX_nn : 0 ≤ X := add_nonneg (mul_nonneg zero_le_two (characteristic_nonneg (by linarith)))
    hc₀_nn
  let J : ℂ → ℂ := fun w ↦
    circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)) 0 R'
  let S₁ : ℂ → ℂ := fun w ↦ ∑ u ∈ S, (D u : ℂ) / (w - u)
  let S₂ : ℂ → ℂ := fun w ↦ ∑ u ∈ S, (D u : ℂ) * (conj u / ((R' : ℂ) ^ 2 - conj u * w))
  have hsphere_sub_ball : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) R' := fun w hw ↦ by
    rw [abs_of_pos hr0, mem_sphere_zero_iff_norm] at hw
    rwa [mem_ball_zero_iff, hw]
  have hcod_sph : logDeriv f =ᶠ[codiscreteWithin (sphere 0 |r|)] fun w ↦ J w + S₁ w + S₂ w := by
    filter_upwards [codiscreteWithin_mono hsphere_sub_ball
      (logDeriv_eventuallyEq_circleAverage_add_sum hR'0 hf.meromorphicOn
        (fun u ↦ htop u) hsphere hD_fin)] with w hw
    rw [hw]
    simp only [J, S₁, S₂, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      change (D u : ℂ) * ((w - u)⁻¹ + conj u / ((R' : ℂ) ^ 2 - conj u * w)) = _
      rw [mul_add, ← div_eq_mul_inv]
  have hJ_bound : ∀ w ∈ sphere (0 : ℂ) |r|, ‖J w‖ ≤ 64 * (X / r) := fun w hw ↦ by
    have hw_norm : ‖w‖ = r := by simpa [abs_of_pos hr0] using hw
    have hlog_int : CircleIntegrable (fun ζ : ℂ ↦ |Real.log ‖f ζ‖|) 0 R' :=
      hf.meromorphicOn.circleIntegrable_log_norm.abs
    have hker_le : ∀ ζ ∈ sphere (0 : ℂ) |R'|,
        ‖(2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)‖ ≤
          2 * R' / (R' - r) ^ 2 * |Real.log ‖f ζ‖| := fun ζ hζ ↦ by
      have hζ_norm : ‖ζ‖ = R' := by simpa [abs_of_pos hR'0] using hζ
      have hR'r_pos : 0 < R' - r := sub_pos.mpr hrR'
      rw [norm_smul, norm_div, norm_mul, Complex.norm_ofNat, hζ_norm, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hR'r_pos)
          (pow_le_pow_left₀ hR'r_pos.le (by linarith [norm_sub_norm_le ζ w]) 2))
        (abs_nonneg _)
    have hcont_ker : ContinuousOn (fun ζ : ℂ ↦ ‖2 * ζ / (ζ - w) ^ 2‖) (sphere 0 |R'|) :=
      continuous_norm.comp_continuousOn <| ContinuousOn.div (by fun_prop) (by fun_prop)
        fun ζ hζ ↦ pow_ne_zero 2 <| sub_ne_zero.mpr fun h ↦ by
          have hζ_norm : ‖ζ‖ = R' := by simpa [abs_of_pos hR'0] using hζ
          rw [h, hw_norm] at hζ_norm
          linarith
    have hnorm_int : CircleIntegrable
        (fun ζ : ℂ ↦ ‖(2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)‖) 0 R' :=
      (circleIntegrable_congr (fun ζ _ ↦ by simp : EqOn _ _ _)).mp
        (hlog_int.continuousOn_mul hcont_ker)
    have havg_abs_log : circleAverage (fun ζ : ℂ ↦ |Real.log ‖f ζ‖|) 0 R' =
        proximity f ⊤ R' + proximity f⁻¹ ⊤ R' := by
      rw [show (fun ζ : ℂ ↦ |Real.log ‖f ζ‖|) = fun ζ ↦ log⁺ ‖f ζ‖ + log⁺ ‖f ζ‖⁻¹ from
          funext fun ζ ↦ abs_log_eq_posLog_add_posLog_inv ‖f ζ‖,
        circleAverage_fun_add hf.meromorphicOn.circleIntegrable_posLog_norm
          (by simpa using hf.inv.meromorphicOn.circleIntegrable_posLog_norm (R := R'))]
      simp [proximity_top]
    have hm_le_T : proximity f ⊤ R' + proximity f⁻¹ ⊤ R' ≤ X := by
      have hm1 : proximity f ⊤ R' ≤ characteristic f ⊤ R' :=
        le_add_of_nonneg_right (logCounting_nonneg (f := f) (e := ⊤) hR'1)
      have hm2 : proximity f⁻¹ ⊤ R' ≤ characteristic f⁻¹ ⊤ R' :=
        le_add_of_nonneg_right (logCounting_nonneg (f := f⁻¹) (e := ⊤) hR'1)
      linarith [characteristic_sub_characteristic_inv_le hf (R := R'),
        neg_abs_le (characteristic f ⊤ R' - characteristic f⁻¹ ⊤ R'),
        characteristic_monotoneOn hf hR'0 hR0 hR'R.le]
    have hfac_le : 2 * R' / (R' - r) ^ 2 ≤ 64 / r :=
      (div_le_div₀ (by positivity) (show 2 * R' ≤ 2 * (2 * r) by dsimp [R] at hR'R; linarith)
        (by positivity) (pow_le_pow_left₀ (by positivity) hR'r_ge 2)).trans_eq
        (by field_simp [hr0.ne']; ring)
    have hmono := circleAverage_mono hnorm_int
      (hlog_int.const_smul (a := 2 * R' / (R' - r) ^ 2)) fun ζ hζ ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul] using hker_le ζ hζ
    refine (norm_circleAverage_le_circleAverage_norm.trans hmono).trans ?_
    rw [circleAverage_smul, smul_eq_mul, havg_abs_log]
    exact (mul_le_mul hfac_le hm_le_T
      (add_nonneg (proximity_nonneg R') (proximity_nonneg R')) (by positivity)).trans_eq
      (by ring)
  let M : ℝ := ∑ u ∈ S, |(D u : ℝ)|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_le : M ≤ 4 * X :=
    (sum_abs_divisor_closedBall_le_characteristic hf hR'1 hR'R hD_fin).2.trans <|
      (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left hR0.le (by positivity)
        hRR'_ge).trans_eq (by dsimp [R]; field_simp [hr0.ne']; ring)) hX_nn)
  have hS₂_bound : ∀ w ∈ sphere (0 : ℂ) |r|, ‖S₂ w‖ ≤ 16 * (X / r) := fun w hw ↦ by
    have hw_norm : ‖w‖ = r := by simpa [abs_of_pos hr0] using hw
    have hsum_le : ∑ u ∈ S, ‖(D u : ℂ) * (conj u / ((R' : ℂ) ^ 2 - conj u * w))‖ ≤
        ∑ u ∈ S, |(D u : ℝ)| * (4 / r) := Finset.sum_le_sum fun u hu ↦ by
      rw [norm_mul, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_left
        ((norm_conj_div_sq_sub_conj_mul_le (hS_lt u hu) hw_norm.le hrR').trans
          ((one_div_le_one_div_of_le (by positivity) hR'r_ge).trans_eq
            (by field_simp [hr0.ne'])))
        (abs_nonneg _)
    have hle1 : ‖S₂ w‖ ≤ M * (4 / r) :=
      (norm_sum_le S _).trans (hsum_le.trans_eq (by rw [← Finset.sum_mul]))
    exact hle1.trans ((mul_le_mul_of_nonneg_right hM_le (by positivity)).trans_eq (by ring))
  have hS₁_sqrt_bound : ∀ w : ℂ,
      √‖S₁ w‖ ≤ ∑ u ∈ S, √|(D u : ℝ)| * ‖w - u‖ ^ (-(1 / 2 : ℝ)) := fun w ↦ by
    have htri : ‖S₁ w‖ ≤ ∑ u ∈ S, |(D u : ℝ)| * ‖w - u‖⁻¹ :=
      (norm_sum_le S _).trans_eq <| Finset.sum_congr rfl fun u _ ↦ by
        rw [norm_div, Complex.norm_intCast, div_eq_mul_inv]
    refine (Real.sqrt_le_sqrt htri).trans <| (sqrt_finset_sum_le' S _ fun _ _ ↦
      mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (norm_nonneg _))).trans <|
        Finset.sum_le_sum fun u _ ↦ ?_
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow ‖w - u‖⁻¹,
      Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  have hcod_posLog : (fun w : ℂ ↦ log⁺ ‖logDeriv f w‖) =ᶠ[codiscreteWithin (sphere 0 |r|)]
      fun w ↦ log⁺ ‖J w + S₁ w + S₂ w‖ := hcod_sph.mono fun _ hw ↦ congrArg (fun z ↦ log⁺ ‖z‖) hw
  have hsum_int : CircleIntegrable (fun w : ℂ ↦ log⁺ ‖J w + S₁ w + S₂ w‖) 0 r :=
    (circleIntegrable_congr_codiscreteWithin hcod_posLog).mp
      hf.logDeriv.meromorphicOn.circleIntegrable_posLog_norm
  have hint_u : ∀ u ∈ S,
      CircleIntegrable (fun w : ℂ ↦ (2 * √|(D u : ℝ)|) • ‖w - u‖ ^ (-(1 / 2 : ℝ))) 0 r :=
    fun u _ ↦ (circleIntegrable_norm_sub_rpow_neg_half hr0 u).const_smul (a := 2 * √|(D u : ℝ)|)
  have hpw : ∀ w ∈ sphere (0 : ℂ) |r|, log⁺ ‖J w + S₁ w + S₂ w‖ ≤
      24 * √(X / r) + ∑ u ∈ S, (2 * √|(D u : ℝ)|) • ‖w - u‖ ^ (-(1 / 2 : ℝ)) := fun w hw ↦ by
    have h1 : log⁺ ‖J w + S₁ w + S₂ w‖ ≤ 2 * √‖J w + S₁ w + S₂ w‖ :=
      posLog_le_two_mul_sqrt' (norm_nonneg _)
    have h2 : √‖J w + S₁ w + S₂ w‖ ≤ √‖J w‖ + √‖S₁ w‖ + √‖S₂ w‖ := by
      have htri : ‖J w + S₁ w + S₂ w‖ ≤ ‖J w‖ + (‖S₁ w‖ + ‖S₂ w‖) :=
        (norm_add_le _ _).trans
          ((add_le_add (norm_add_le _ _) le_rfl).trans_eq (add_assoc _ _ _))
      have ha1 := sqrt_add_le' (norm_nonneg (J w))
        (add_nonneg (norm_nonneg (S₁ w)) (norm_nonneg (S₂ w)))
      have ha2 := sqrt_add_le' (norm_nonneg (S₁ w)) (norm_nonneg (S₂ w))
      linarith [Real.sqrt_le_sqrt htri]
    have hJ_rt : √‖J w‖ ≤ 8 * √(X / r) := by
      refine (Real.sqrt_le_sqrt (hJ_bound w hw)).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hS₂_rt : √‖S₂ w‖ ≤ 4 * √(X / r) := by
      refine (Real.sqrt_le_sqrt (hS₂_bound w hw)).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hS₁_mul : 2 * √‖S₁ w‖ ≤ ∑ u ∈ S, (2 * √|(D u : ℝ)|) • ‖w - u‖ ^ (-(1 / 2 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left (hS₁_sqrt_bound w) zero_le_two).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [smul_eq_mul]; ring
    linarith
  have havg_sum :
      ∑ u ∈ S, circleAverage (fun w ↦ (2 * √|(D u : ℝ)|) • ‖w - u‖ ^ (-(1 / 2 : ℝ))) 0 r ≤
        32 * X / √r := by
    have hle1 :
        ∑ u ∈ S, circleAverage (fun w ↦ (2 * √|(D u : ℝ)|) • ‖w - u‖ ^ (-(1 / 2 : ℝ))) 0 r ≤
          ∑ u ∈ S, 2 * √|(D u : ℝ)| * (4 / √r) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [circleAverage_fun_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (circleAverage_norm_sub_rpow_neg_half_le hr0 u)
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    have hle2 : ∑ u ∈ S, 2 * √|(D u : ℝ)| * (4 / √r) ≤ ∑ u ∈ S, |(D u : ℝ)| * (8 / √r) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hmul : 2 * √|(D u : ℝ)| * (4 / √r) = √|(D u : ℝ)| * (8 / √r) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right (sqrt_abs_int_le (D u)) (by positivity)
    have hle3 : ∑ u ∈ S, |(D u : ℝ)| * (8 / √r) ≤ 32 * X / √r := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hM_le (by positivity)).trans_eq (by ring)
    exact hle1.trans (hle2.trans hle3)
  rw [proximity_top, circleAverage_congr_codiscreteWithin hcod_posLog hr0.ne']
  refine (circleAverage_mono hsum_int
    ((circleIntegrable_const (24 * √(X / r)) 0 r).add (CircleIntegrable.fun_sum S hint_u))
    hpw).trans ?_
  rw [circleAverage_add (circleIntegrable_const _ 0 r) (CircleIntegrable.fun_sum S hint_u),
    circleAverage_const, circleAverage_fun_sum hint_u]
  linarith

/-- If `f : ℂ → ℂ` is meromorphic of Nevanlinna order `< 1 / 2`, then
`proximity (logDeriv f) ⊤ r → 0` as `r → +∞` without any exceptional set of radii. -/
theorem tendsto_proximity_deriv_div_zero_of_nevanlinnaOrder_lt_half {f : ℂ → ℂ}
    (hf : Meromorphic f) (hord : nevanlinnaOrder f < 1 / 2) :
    Tendsto (fun r : ℝ ↦ proximity (logDeriv f) ⊤ r) atTop (𝓝 0) := by
  by_cases htop : ∃ z : ℂ, meromorphicOrderAt f z = ⊤
  · have hld0 : logDeriv f =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) := by
      filter_upwards [hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp htop] with z hz
      simp [logDeriv_apply, hz]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [proximity_congr_codiscrete hld0 (zero_lt_one.trans_le hr).ne', proximity_top]
    simp [circleAverage_const]
  push Not at htop
  have hne_top : nevanlinnaOrder f ≠ ⊤ := (hord.trans_le le_top).ne
  lift nevanlinnaOrder f to ℝ≥0 using hne_top with ρ hρ
  have hρ_lt : (ρ : ℝ) < 1 / 2 := by
    have hlt_enn : ENNReal.ofReal (ρ : ℝ) < ENNReal.ofReal (1 / 2) := by
      simpa [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_div_of_pos zero_lt_two] using hord
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlt_enn
  set σ : ℝ := ((ρ : ℝ) + 1 / 2) / 2
  have hρσ : (ρ : ℝ) < σ := by dsimp [σ]; linarith
  have hσ_half : σ < 1 / 2 := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := ρ.coe_nonneg.trans_lt hρσ
  have hHas : HasOrderLE f (ρ : ℝ) := nevanlinnaOrder_le_coe_iff.mp hρ.ge
  obtain ⟨C, hC_pos, hC_ev⟩ := (hHas σ hρσ).exists_pos
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Asymptotics.isBigOWith_iff.mp hC_ev)
  set c₀ : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hc₀_nn : 0 ≤ c₀ := le_max_of_le_left (abs_nonneg _)
  set A : ℝ := 2 * C * 2 ^ σ
  have hA_nn : 0 ≤ A := by positivity
  let U : ℝ → ℝ := fun r ↦ 24 * √((A * r ^ σ + c₀) / r) + 32 * (A * r ^ σ + c₀) / √r
  have hbound : ∀ᶠ r : ℝ in atTop,
      0 ≤ proximity (logDeriv f) ⊤ r ∧ proximity (logDeriv f) ⊤ r ≤ U r := by
    filter_upwards [eventually_ge_atTop (max 1 R₀)] with r hr
    have hr1 : 1 ≤ r := (le_max_left 1 R₀).trans hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have h2r_ge : R₀ ≤ 2 * r := ((le_max_right 1 R₀).trans hr).trans (by linarith)
    have hT_le : characteristic f ⊤ (2 * r) ≤ C * (2 * r) ^ σ := by
      have hb := hR₀ (2 * r) h2r_ge
      rwa [Real.norm_of_nonneg (characteristic_nonneg (by linarith)),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hb
    have h2X_le : 2 * characteristic f ⊤ (2 * r) + c₀ ≤ A * r ^ σ + c₀ := by
      have h1 : 2 * (C * (2 * r) ^ σ) = A * r ^ σ := by
        rw [Real.mul_rpow zero_le_two hr0.le]; dsimp [A]; ring
      linarith [h1]
    refine ⟨proximity_nonneg r, (proximity_logDeriv_top_le_half_order hf htop hr1).trans ?_⟩
    dsimp [U]
    gcongr
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have hlim_div_r : Tendsto (fun r : ℝ ↦ (A * r ^ σ + c₀) / r) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ A * r ^ (σ - 1)) atTop (𝓝 0) := by
        have ht := tendsto_rpow_neg_atTop (by linarith : 0 < -(σ - 1))
        simpa [neg_sub] using ht.const_mul A
      have h2 : Tendsto (fun r : ℝ ↦ c₀ / r) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have heq : (fun r : ℝ ↦ (A * r ^ σ + c₀) / r) =ᶠ[atTop]
          fun r : ℝ ↦ A * r ^ (σ - 1) + c₀ / r :=
        (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
          dsimp only
          rw [add_div, Real.rpow_sub hr, Real.rpow_one]
          ring
      simpa using (h1.add h2).congr' heq.symm
    have hlim_sqrt : Tendsto (fun r : ℝ ↦ 24 * √((A * r ^ σ + c₀) / r)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hlim_div_r).const_mul 24
    have hlim_div_sqrt : Tendsto (fun r : ℝ ↦ 32 * (A * r ^ σ + c₀) / √r) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ 32 * A * r ^ (σ - 1 / 2)) atTop (𝓝 0) := by
        have ht := tendsto_rpow_neg_atTop (by linarith : 0 < -(σ - 1 / 2))
        simpa [neg_sub] using ht.const_mul (32 * A)
      have h2 : Tendsto (fun r : ℝ ↦ 32 * c₀ * r ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        have ht := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        simpa using ht.const_mul (32 * c₀)
      have heq : (fun r : ℝ ↦ 32 * (A * r ^ σ + c₀) / √r) =ᶠ[atTop]
          fun r : ℝ ↦ 32 * A * r ^ (σ - 1 / 2) + 32 * c₀ * r ^ (-(1 / 2 : ℝ)) :=
        (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
          dsimp only
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hr.le]
          calc 32 * (A * r ^ σ + c₀) * r ^ (-(1 / 2 : ℝ))
              = 32 * A * (r ^ σ * r ^ (-(1 / 2 : ℝ))) + 32 * c₀ * r ^ (-(1 / 2 : ℝ)) := by ring
            _ = 32 * A * r ^ (σ - 1 / 2) + 32 * c₀ * r ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_add hr, ← sub_eq_add_neg]
      simpa using (h1.add h2).congr' heq.symm
    simpa [U] using hlim_sqrt.add hlim_div_sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- If `f : ℂ → ℂ` is meromorphic of Nevanlinna order `< 1 / 2`, then for every `n : ℕ`,
`proximity (fun z ↦ iteratedDeriv n f z / f z) ⊤ r → 0` as `r → +∞` without any exceptional
set of radii. -/
theorem tendsto_proximity_iteratedDeriv_div_zero_of_nevanlinnaOrder_lt_half {f : ℂ → ℂ}
    (hf : Meromorphic f) (hord : nevanlinnaOrder f < 1 / 2) (n : ℕ) :
    Tendsto (fun r : ℝ ↦ proximity (fun z ↦ iteratedDeriv n f z / f z) ⊤ r) atTop (𝓝 0) := by
  induction n with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    by_cases htop : ∃ z : ℂ, meromorphicOrderAt f z = ⊤
    · have h0 : (fun z : ℂ ↦ iteratedDeriv 0 f z / f z) =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) := by
        filter_upwards [hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp htop]
          with z hz
        simp [hz]
      rw [proximity_congr_codiscrete h0 hr0, proximity_top]
      simp [circleAverage_const]
    · push Not at htop
      have h1 : (fun z : ℂ ↦ iteratedDeriv 0 f z / f z) =ᶠ[codiscrete ℂ] fun _ : ℂ ↦ (1 : ℂ) := by
        filter_upwards [hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
          (fun z _ ↦ htop z)] with z hz
        simp [iteratedDeriv_zero, div_self hz]
      rw [proximity_congr_codiscrete h1 hr0, proximity_const]
      simp
  | succ n ih =>
    let g : ℂ → ℂ := iteratedDeriv n f
    have hg : Meromorphic g := meromorphic_iteratedDeriv hf n
    by_cases htop_g : ∃ z : ℂ, meromorphicOrderAt g z = ⊤
    · have hg0 := hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp htop_g
      have hg'0 : iteratedDeriv (n + 1) f =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) := by
        rw [iteratedDeriv_succ]
        simpa [deriv_const] using hg0.codiscrete_deriv
      have hdiv0 : (fun z ↦ iteratedDeriv (n + 1) f z / f z) =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) :=
        hg'0.mono fun z hz ↦ by simp [hz]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [proximity_congr_codiscrete hdiv0 (zero_lt_one.trans_le hr).ne', proximity_top]
      simp [circleAverage_const]
    · push Not at htop_g
      have hcod_tel : (fun z ↦ iteratedDeriv (n + 1) f z / f z) =ᶠ[codiscrete ℂ]
          logDeriv g * fun z ↦ g z / f z := by
        filter_upwards [hg.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
          (fun z _ ↦ htop_g z)] with z hz
        rw [iteratedDeriv_succ, Pi.mul_apply, logDeriv_apply, div_mul_div_cancel₀ hz]
      have hbound : ∀ᶠ r : ℝ in atTop,
          0 ≤ proximity (fun z ↦ iteratedDeriv (n + 1) f z / f z) ⊤ r ∧
            proximity (fun z ↦ iteratedDeriv (n + 1) f z / f z) ⊤ r ≤
              proximity (logDeriv g) ⊤ r + proximity (fun z ↦ g z / f z) ⊤ r := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        refine ⟨proximity_nonneg r, ?_⟩
        rw [proximity_congr_codiscrete hcod_tel (zero_lt_one.trans_le hr).ne']
        exact proximity_mul_top_le hg.logDeriv (hg.div hf) r
      have hg_ord : nevanlinnaOrder g < 1 / 2 :=
        (nevanlinnaOrder_iteratedDeriv_le hf n).trans_lt hord
      have hsum_lim : Tendsto
          (fun r : ℝ ↦ proximity (logDeriv g) ⊤ r + proximity (fun z ↦ g z / f z) ⊤ r)
          atTop (𝓝 0) := by
        simpa using (tendsto_proximity_deriv_div_zero_of_nevanlinnaOrder_lt_half hg hg_ord).add ih
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
        (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

end OrderLtHalf

end ValueDistribution
