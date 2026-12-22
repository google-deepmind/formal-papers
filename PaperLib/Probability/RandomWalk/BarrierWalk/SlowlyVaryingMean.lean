module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.RandomWalk.BarrierWalk.Renewal
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Mean Asymptotics and Weak Law for Barrier Random Walks with Slowly Varying Truncated Mean

First-order expectation asymptotics and weak laws of large numbers for `walkExceedTime` and
`barrierJumpCount` of a barrier random walk on `ℕ` driven by i.i.d. almost-surely positive steps
with truncated mean `n ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}` equivalent to a slowly
varying function `ℓ: ℝ → ℝ` (without `Measurable ℓ`), proved under standard Lean axioms.

## Main declarations and
* `ProbabilityTheory.integral_walkExceedTime_isEquivalent`,
  `ProbabilityTheory.tendsto_measureReal_abs_walkExceedTime_div_integral_sub_one`,
  `ProbabilityTheory.tendstoInMeasure_walkExceedTime_div_integral`.
*
  `ProbabilityTheory.integral_barrierJumpCount_eq_integral_walkExceedTime_sub_one_add`.
* `ProbabilityTheory.integral_barrierJumpCount_isEquivalent`,
  `ProbabilityTheory.tendsto_measureReal_abs_barrierJumpCount_div_integral_sub_one`,
  `ProbabilityTheory.tendstoInMeasure_barrierJumpCount_div_integral`.
*
  `ProbabilityTheory.exists_barrierJumpCount_slowlyVarying_const_two_witness`,
  `ProbabilityTheory.not_integral_barrierJumpCount_isEquivalent_without_tail_equiv_witness`,
  `ProbabilityTheory.not_integral_barrierJumpCount_isEquivalent_const_zero_witness`.

## References

* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, Cambridge University Press,
  1987.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., 1971.
* A. Iksanov and M. Möhle, *On the number of jumps of random walks with a barrier*, Advances in
  Applied Probability **40** (2008), 206–228.
* Laura Eslava, Sergio I. López, Marco L. Ortiz, *A degree-biased cutting process for random
  recursive trees*, arXiv:2408.05168 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Asymptotics BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Monotone Step-Function Bridge for Discrete Slow Variation -/

section StepSlowBridge

private lemma tendsto_nhds_zero_of_nonneg {α : Type*} {l : Filter α} {f : α → ℝ}
    (h0 : ∀ᶠ x in l, 0 ≤ f x) (hε : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x < ε) : Tendsto f l (𝓝 0) :=
  tendsto_order.mpr ⟨fun _ hb ↦ h0.mono fun _ hx ↦ hb.trans_le hx, hε⟩
private noncomputable def stepSlowFun (m : ℕ → ℝ) (x : ℝ) : ℝ := if x < 1 then 1 else m ⌊x⌋₊
private lemma one_le_stepSlowFun {m : ℕ → ℝ} (hm1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ m n) (x : ℝ) :
    1 ≤ stepSlowFun m x := by
  dsimp only [stepSlowFun]; split_ifs with hx
  · exact le_rfl
  · exact hm1 ⌊x⌋₊ (Nat.le_floor (by simpa using not_lt.mp hx))
private lemma stepSlowFun_pos {m : ℕ → ℝ} (hm1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ m n) (x : ℝ) :
    0 < stepSlowFun m x := zero_lt_one.trans_le (one_le_stepSlowFun hm1 x)
private lemma monotone_stepSlowFun {m : ℕ → ℝ} (hmono : Monotone m)
    (hm1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ m n) : Monotone (stepSlowFun m) := by
  intro x y hxy; dsimp only [stepSlowFun]; split_ifs with hx hy hy
  · exact le_rfl
  · exact hm1 ⌊y⌋₊ (Nat.le_floor (by simpa using not_lt.mp hy))
  · linarith
  · exact hmono (Nat.floor_mono hxy)
private lemma stepSlowFun_natCast {m : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    stepSlowFun m (n : ℝ) = m n := by simp [stepSlowFun, not_lt.mpr (Nat.one_le_cast.mpr hn)]

private lemma tendsto_div_mul_nat_of_isSlowlyVarying {m : ℕ → ℝ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ) (hm : m ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ)))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Tendsto (fun r : ℕ ↦ m (p * r) / m (q * r)) atTop (𝓝 1) := by
  have hℓ_ne := tendsto_natCast_atTop_atTop.eventually hℓ.eventually_ne_zero
  have hm_div := (Asymptotics.isEquivalent_iff_tendsto_one hℓ_ne).mp hm
  have hp_top : Tendsto (p * ·) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have hq_top : Tendsto (q * ·) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have h3 : Tendsto (fun r : ℕ ↦ ℓ ((p * r : ℕ) : ℝ) / ℓ ((q * r : ℕ) : ℝ)) atTop (𝓝 1) := by
    refine ((hℓ.tendsto_div (by positivity : 0 < (p : ℝ) / (q : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp hq_top)).congr' ((eventually_ge_atTop 1).mono fun r _ ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]; congr 2; push_cast
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (q : ℝ) ≠ 0)]
  have h2 := hm_div.comp hq_top; have hprod := ((hm_div.comp hp_top).mul h3).div h2 one_ne_zero
  rw [one_mul, div_one] at hprod; refine hprod.congr' ?_
  filter_upwards [hp_top.eventually hℓ_ne, hq_top.eventually hℓ_ne,
    h2.eventually (eventually_ne_nhds one_ne_zero)] with r hpr hqr hmq
  have hmq0 : m (q * r) ≠ 0 := fun h0 ↦ by simp [h0] at hmq
  change (m (p * r) / ℓ ((p * r : ℕ) : ℝ)) * (ℓ ((p * r : ℕ) : ℝ) / ℓ ((q * r : ℕ) : ℝ)) /
    (m (q * r) / ℓ ((q * r : ℕ) : ℝ)) = m (p * r) / m (q * r)
  field_simp [hpr, hqr, hmq0]

private lemma isSlowlyVarying_stepSlowFun {m : ℕ → ℝ} {ℓ : ℝ → ℝ} (hmono : Monotone m)
    (hm1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ m n) (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : m ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ))) : Asymptotics.IsSlowlyVarying (stepSlowFun m) := by
  refine ⟨Eventually.of_forall (stepSlowFun_pos hm1), fun c hc ↦ ?_⟩
  let q : ℕ := ⌊2 / c⌋₊ + 1; have hq1 : 1 ≤ q := Nat.succ_pos _
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hcq_gt2 : 2 < c * (q : ℝ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hc).mp (by simpa [q] using Nat.lt_floor_add_one (2 / c))
  let p₂ : ℕ := ⌊c * (q : ℝ)⌋₊ + 1; have hp₂1 : 1 ≤ p₂ := Nat.succ_pos _
  have hp₂_gt : c * (q : ℝ) < (p₂ : ℝ) := by simpa [p₂] using Nat.lt_floor_add_one (c * (q : ℝ))
  let r : ℝ → ℕ := fun x ↦ ⌊x / (q : ℝ)⌋₊
  have hr_top : Tendsto r atTop atTop := tendsto_atTop_atTop.mpr fun N ↦
    ⟨(q : ℝ) * (N : ℝ), fun x hx ↦ Nat.le_floor ((le_div_iff₀' hq_pos).mpr hx)⟩
  have hL_nat : ∀ k : ℕ, 1 ≤ k → ∀ {z : ℝ}, (k : ℝ) ≤ z → m k ≤ stepSlowFun m z :=
    fun _ hk _ hkz ↦ (stepSlowFun_natCast (m := m) hk).symm.trans_le
      (monotone_stepSlowFun hmono hm1 hkz)
  have hnat_L : ∀ k : ℕ, 1 ≤ k → ∀ {z : ℝ}, z ≤ (k : ℝ) → stepSlowFun m z ≤ m k :=
    fun _ hk _ hzk ↦ (monotone_stepSlowFun hmono hm1 hzk).trans_eq (stepSlowFun_natCast (m := m) hk)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_div_mul_nat_of_isSlowlyVarying hℓ hm le_rfl hq1).comp
      (tendsto_add_atTop_nat 1 |>.comp hr_top))
    ((tendsto_div_mul_nat_of_isSlowlyVarying hℓ hm hp₂1 hq1).comp hr_top) ?_ ?_
  · filter_upwards [eventually_ge_atTop (q : ℝ), hr_top.eventually
      ((tendsto_natCast_atTop_atTop.const_mul_atTop
        (by linarith : 0 < c * (q : ℝ) - 1)).eventually (eventually_ge_atTop 1))] with x hx hrk
    have hqr_le : (q : ℝ) * (r x : ℝ) ≤ x :=
      (le_div_iff₀' hq_pos).mp (Nat.floor_le (div_nonneg (hq_pos.le.trans hx) hq_pos.le))
    have hx_lt : x ≤ ((q * (r x + 1) : ℕ) : ℝ) := by
      push_cast; exact ((div_lt_iff₀' hq_pos).mp (Nat.lt_floor_add_one (x / (q : ℝ)))).le
    exact div_le_div₀ (stepSlowFun_pos hm1 (c * x)).le
      (hL_nat (1 * (r x + 1)) (by omega) (by push_cast; nlinarith))
      (stepSlowFun_pos hm1 x) (hnat_L (q * (r x + 1)) (Nat.mul_pos hq1 (Nat.succ_pos _)) hx_lt)
  · filter_upwards [eventually_ge_atTop (q : ℝ), hr_top.eventually
      (((tendsto_natCast_atTop_atTop.const_mul_atTop
        (by linarith : 0 < (p₂ : ℝ) - c * (q : ℝ))).eventually
        (eventually_ge_atTop (c * (q : ℝ)))).and (eventually_ge_atTop 1))] with x hx ⟨hrk, hr1⟩
    have hqr_le : ((q * r x : ℕ) : ℝ) ≤ x := by
      push_cast
      exact (le_div_iff₀' hq_pos).mp (Nat.floor_le (div_nonneg (hq_pos.le.trans hx) hq_pos.le))
    have hx_lt : x < (q : ℝ) * ((r x : ℝ) + 1) :=
      (div_lt_iff₀' hq_pos).mp (Nat.lt_floor_add_one (x / (q : ℝ)))
    exact div_le_div₀ (zero_le_one.trans (hm1 _ (Nat.mul_pos hp₂1 hr1)))
      (hnat_L (p₂ * r x) (Nat.mul_pos hp₂1 hr1) (by push_cast; nlinarith))
      (zero_lt_one.trans_le (hm1 _ (Nat.mul_pos hq1 hr1)))
      (hL_nat (q * r x) (Nat.mul_pos hq1 hr1) hqr_le)

end StepSlowBridge

/-! ### 2. Truncated Moments and Pairwise-Independent Chebyshev Bound -/

section TruncatedMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma measureReal_mono_ae_local {s t : Set Ω} (h : s ≤ᵐ[P] t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)
private lemma measureReal_le_one_local (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

omit [IsProbabilityMeasure P] in
private lemma measureReal_biUnion_range_gt_le {ξ : ℕ → Ω → ℕ}
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (k B : ℕ) :
    P.real (⋃ i ∈ Finset.range k, {ω | B < ξ i ω}) ≤ (k : ℝ) * P.real {ω | B < ξ 0 ω} :=
  (measureReal_biUnion_finset_le _ _).trans_eq <| by
    have hsum : ∑ i ∈ Finset.range k, P.real {ω | B < ξ i ω} =
        ∑ _i ∈ Finset.range k, P.real {ω | B < ξ 0 ω} := Finset.sum_congr rfl fun i _ ↦
      congrArg ENNReal.toReal ((hid i).measure_mem_eq (s := {s | B < s}) MeasurableSet.of_discrete)
    rw [hsum]; simp

private noncomputable def truncTailSum (P : Measure Ω) (X : Ω → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}
private lemma monotone_truncTailSum (P : Measure Ω) (X : Ω → ℕ) : Monotone (truncTailSum P X) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) fun _ _ _ ↦
    measureReal_nonneg
private lemma one_le_truncTailSum {X : Ω → ℕ} (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ truncTailSum P X n := by
  have hae : {ω | 1 ≤ X ω} =ᵐ[P] Set.univ := by filter_upwards [hpos] with ω hω; simp [hω]
  exact (measureReal_congr hae ▸ probReal_univ).symm.trans_le <| Finset.single_le_sum
    (f := fun j ↦ P.real {ω | j ≤ X ω}) (fun _ _ ↦ measureReal_nonneg)
    (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
private lemma truncTailSum_pos {X : Ω → ℕ} (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω) {n : ℕ} (hn : 1 ≤ n) :
    0 < truncTailSum P X n := zero_lt_one.trans_le (one_le_truncTailSum hpos hn)
private lemma eventually_nat_div_truncTailSum_ne_zero {X : Ω → ℕ} (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / truncTailSum P X n ≠ 0 :=
  (eventually_ge_atTop 1).mono fun _ hn ↦
    div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (truncTailSum_pos hpos hn).ne'
private lemma isSlowlyVarying_truncTailSum {X : Ω → ℕ} {ℓ : ℝ → ℝ} (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω)
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P X)) :=
  isSlowlyVarying_stepSlowFun (monotone_truncTailSum P X)
    (fun _ hn ↦ one_le_truncTailSum hpos hn) hℓ hm

private lemma tendsto_nat_mul_tail_div_truncTailSum {X : Ω → ℕ} (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω)
    (hL : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P X))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | n < X ω} / truncTailSum P X n) atTop (𝓝 0) := by
  let m := truncTailSum P X
  have hhalf_lim : Tendsto (fun n : ℕ ↦ 2 * (1 - stepSlowFun m ((1 / 2 : ℝ) * (n : ℝ)) /
      stepSlowFun m (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub
      ((hL.tendsto_div (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf_lim
    (Eventually.of_forall fun _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := (by omega); have hm_pos : 0 < m n := truncTailSum_pos hpos hn1
  have hfloor : ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ = n / 2 := Nat.floor_eq_iff (by positivity) |>.mpr
    ⟨by have h : ((2 * (n / 2) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.mul_div_le n 2)
        push_cast at h; linarith,
     by have h : (n : ℝ) < ((2 * (n / 2 + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
        push_cast at h; linarith⟩
  have hL_half : stepSlowFun m ((1 / 2 : ℝ) * (n : ℝ)) = m (n / 2) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    rw [stepSlowFun, ite_eq_right_iff.mpr (fun _ ↦ by linarith), hfloor]
  have hdiff : ((n - n / 2 : ℕ) : ℝ) * P.real {ω | n < X ω} ≤ m n - m (n / 2) := by
    rw [show m n - m (n / 2) = ∑ j ∈ Finset.Icc (n / 2 + 1) n, P.real {ω | j ≤ X ω} from by
      dsimp only [m, truncTailSum]
      rw [← show Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) n = Finset.Icc 1 n from by
          ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega), add_sub_cancel_left]]
    calc ((n - n / 2 : ℕ) : ℝ) * P.real {ω | n < X ω}
        = ∑ _j ∈ Finset.Icc (n / 2 + 1) n, P.real {ω | n < X ω} := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1; exact_mod_cast (by omega : n - n / 2 = n + 1 - (n / 2 + 1))
      _ ≤ ∑ j ∈ Finset.Icc (n / 2 + 1) n, P.real {ω | j ≤ X ω} :=
          Finset.sum_le_sum fun j hj ↦ measureReal_mono fun ω hω ↦ by
            simp only [mem_ofPred_eq] at hω ⊢; have := (Finset.mem_Icc.mp hj).2; omega
  have hn_le : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
  have hnum : (n : ℝ) * P.real {ω | n < X ω} ≤ 2 * (m n - m (n / 2)) := by
    have : 0 ≤ P.real {ω | n < X ω} := measureReal_nonneg; nlinarith
  rw [hL_half, stepSlowFun_natCast hn1]
  exact (div_le_div_of_nonneg_right hnum hm_pos.le).trans_eq (by field_simp [hm_pos.ne'])

private def truncStep (ξ : ℕ → Ω → ℕ) (B i : ℕ) (ω : Ω) : ℝ := ((min (ξ i ω) B : ℕ) : ℝ)
private lemma nat_min_eq_sum_boole (a B : ℕ) :
    ((min a B : ℕ) : ℝ) = ∑ j ∈ Finset.Icc 1 B, if j ≤ a then (1 : ℝ) else 0 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos B), ← ih]
    by_cases h : B + 1 ≤ a
    · simp [h, min_eq_right (by omega : B ≤ a)]
    · simp [h, min_eq_left (by omega : a ≤ B + 1), min_eq_left (by omega : a ≤ B)]
private lemma nat_min_sq_eq_sum_boole (a B : ℕ) :
    ((min a B : ℕ) : ℝ) ^ 2 =
      ∑ j ∈ Finset.Icc 1 B, (2 * (j : ℝ) - 1) * (if j ≤ a then (1 : ℝ) else 0) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos B), ← ih]
    by_cases h : B + 1 ≤ a
    · simp only [h, ↓reduceIte, mul_one, min_eq_right h, min_eq_right (by omega : B ≤ a)]
      push_cast; ring
    · simp [h, min_eq_left (by omega : a ≤ B + 1), min_eq_left (by omega : a ≤ B)]
private lemma measurable_truncStep {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i)) (B i : ℕ) :
    Measurable (truncStep ξ B i) :=
  (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp ((hmeas i).min measurable_const)
private lemma integrable_truncStep {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i)) (B i : ℕ) :
    Integrable (truncStep ξ B i) P :=
  Integrable.of_mem_Icc 0 (B : ℝ) (measurable_truncStep hmeas B i).aemeasurable
    (Eventually.of_forall fun _ ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (min_le_right _ _)⟩)
private lemma integrable_truncStep_sq {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i)) (B i : ℕ) :
    Integrable (fun ω ↦ (truncStep ξ B i ω) ^ 2) P :=
  Integrable.of_mem_Icc 0 ((B : ℝ) ^ 2)
    ((measurable_truncStep hmeas B i).pow_const 2).aemeasurable
    (Eventually.of_forall fun ω ↦ ⟨sq_nonneg _, by
      have h1 : truncStep ξ B i ω ≤ (B : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      have h0 : 0 ≤ truncStep ξ B i ω := Nat.cast_nonneg _; nlinarith⟩)

private lemma integral_sum_Icc_indicator_le {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (c : ℕ → ℝ) (B i : ℕ) :
    ∫ ω, (∑ j ∈ Finset.Icc 1 B, {ω' | j ≤ ξ i ω'}.indicator (fun _ ↦ c j) ω) ∂P =
      ∑ j ∈ Finset.Icc 1 B, c j * P.real {ω | j ≤ ξ 0 ω} := by
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_const _).indicator (measurableSet_le measurable_const (hmeas i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_le measurable_const (hmeas i)), smul_eq_mul,
    mul_comm]
  exact congrArg (c j * ENNReal.toReal ·)
    ((hid i).measure_mem_eq (s := Set.Ici j) MeasurableSet.of_discrete)

private lemma integral_truncStep_eq {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (B i : ℕ) :
    ∫ ω, truncStep ξ B i ω ∂P = truncTailSum P (ξ 0) B := by
  have heq : truncStep ξ B i = fun ω ↦
      ∑ j ∈ Finset.Icc 1 B, {ω' | j ≤ ξ i ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [truncStep, nat_min_eq_sum_boole]; simp [Set.indicator_apply]
  simpa [heq, truncTailSum] using integral_sum_Icc_indicator_le hmeas hid (fun _ ↦ 1) B i

private lemma integral_truncStep_sq_eq {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (B i : ℕ) :
    ∫ ω, (truncStep ξ B i ω) ^ 2 ∂P =
      ∑ j ∈ Finset.Icc 1 B, (2 * (j : ℝ) - 1) * P.real {ω | j ≤ ξ 0 ω} := by
  have heq : (fun ω ↦ (truncStep ξ B i ω) ^ 2) = fun ω ↦
      ∑ j ∈ Finset.Icc 1 B, {ω' | j ≤ ξ i ω'}.indicator (fun _ ↦ 2 * (j : ℝ) - 1) ω := by
    ext ω; rw [truncStep, nat_min_sq_eq_sum_boole]; simp [Set.indicator_apply]
  rw [heq, integral_sum_Icc_indicator_le hmeas hid (fun j ↦ 2 * (j : ℝ) - 1) B i]

private lemma sum_two_mul_sub_one_mul_eq (p : ℕ → ℝ) (B : ℕ) :
    (∑ j ∈ Finset.Icc 1 B, (2 * (j : ℝ) - 1) * p j) =
      (2 * (B : ℝ) - 1) * (∑ j ∈ Finset.Icc 1 B, p j) -
        2 * ∑ j ∈ Finset.Icc 1 (B - 1), ∑ r ∈ Finset.Icc 1 j, p r := by
  induction B with
  | zero => simp
  | succ B ih =>
    rcases B with _ | B
    · simp
    · rw [Finset.sum_Icc_succ_top (Nat.succ_pos (B + 1)), ih,
        Finset.sum_Icc_succ_top (Nat.succ_pos (B + 1)), Nat.add_sub_cancel]
      simp only [Nat.add_sub_cancel]
      conv_rhs =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos B) (f := fun j ↦ ∑ r ∈ Finset.Icc 1 j, p r)]
      push_cast; ring

private lemma tendsto_integral_truncStep_sq_div {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    (hL : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P (ξ 0)))) :
    Tendsto (fun B : ℕ ↦ (∫ ω, (truncStep ξ B 0 ω) ^ 2 ∂P) /
      ((B : ℝ) * truncTailSum P (ξ 0) B)) atTop (𝓝 0) := by
  let m := truncTailSum P (ξ 0); have hm_mono := monotone_truncTailSum P (ξ 0)
  have hm1 : ∀ n, 1 ≤ n → 1 ≤ m n := fun _ hn ↦ one_le_truncTailSum hpos hn
  refine tendsto_nhds_zero_of_nonneg
    ((eventually_ge_atTop 1).mono fun B hB ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg B) (zero_le_one.trans (hm1 B hB)))) fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 5) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have h5δ : 4 * δ < ε := by have : δ ≤ ε / 5 := min_le_left _ _; linarith
  have hlim : Tendsto (fun B : ℕ ↦ ((1 - δ) - 1 / (B : ℝ)) *
      (stepSlowFun m (δ * (B : ℝ)) / stepSlowFun m (B : ℝ))) atTop (𝓝 (1 - δ)) := by
    have h1 : Tendsto (fun B : ℕ ↦ (1 - δ) - 1 / (B : ℝ)) atTop (𝓝 ((1 - δ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using h1.mul ((hL.tendsto_div hδ_pos).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (lt_mem_nhds (by linarith :
    1 - 2 * δ < 1 - δ)), (tendsto_natCast_atTop_atTop.const_mul_atTop hδ_pos).eventually
      (eventually_ge_atTop 1), (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by linarith : 0 < 1 - δ)).eventually (eventually_ge_atTop 4)] with B hB2 hlow hδB1 h1δB
  have hB1 : 1 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
  have hmB_pos : 0 < m B := truncTailSum_pos hpos hB1
  have hBm_pos : 0 < (B : ℝ) * m B := mul_pos hB_pos hmB_pos
  let k : ℕ := ⌈δ * (B : ℝ)⌉₊; have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (zero_lt_one.trans_le hδB1)
  have hk_lt : (k : ℝ) < δ * (B : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlt : (k : ℝ) < ((B - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hB1, Nat.cast_one]; linarith
  have hk_le : k ≤ B - 1 := (Nat.cast_lt.mp hlt).le
  have hsum_low : ((1 - δ) * (B : ℝ) - 1) * stepSlowFun m (δ * (B : ℝ)) ≤
      ∑ j ∈ Finset.Icc 1 (B - 1), m j :=
    calc ((1 - δ) * (B : ℝ) - 1) * stepSlowFun m (δ * (B : ℝ))
        ≤ ((B - k : ℕ) : ℝ) * stepSlowFun m (δ * (B : ℝ)) :=
          mul_le_mul_of_nonneg_right (by rw [Nat.cast_sub (hk_le.trans (Nat.sub_le B 1))]; linarith)
            (stepSlowFun_pos hm1 _).le
      _ = ∑ _j ∈ Finset.Icc k (B - 1), stepSlowFun m (δ * (B : ℝ)) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1; exact_mod_cast (by omega : B - k = B - 1 + 1 - k)
      _ ≤ ∑ j ∈ Finset.Icc k (B - 1), m j := Finset.sum_le_sum fun j hj ↦ by
          have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
          rw [← stepSlowFun_natCast (m := m) (hk1.trans hkj)]
          exact monotone_stepSlowFun hm_mono hm1 ((Nat.le_ceil _).trans (Nat.cast_le.mpr hkj))
      _ ≤ ∑ j ∈ Finset.Icc 1 (B - 1), m j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hk1) fun j hj _ ↦
            zero_le_one.trans (hm1 j (Finset.mem_Icc.mp hj).1)
  have hdiv_low : 1 - 2 * δ < (∑ j ∈ Finset.Icc 1 (B - 1), m j) / ((B : ℝ) * m B) :=
    hlow.trans_le <| (show ((1 - δ) - 1 / (B : ℝ)) * (stepSlowFun m (δ * (B : ℝ)) /
        stepSlowFun m (B : ℝ)) = (((1 - δ) * (B : ℝ) - 1) * stepSlowFun m (δ * (B : ℝ))) /
        ((B : ℝ) * m B) by rw [stepSlowFun_natCast hB1]; field_simp [hB_pos.ne', hmB_pos.ne']) ▸
      div_le_div_of_nonneg_right hsum_low hBm_pos.le
  rw [integral_truncStep_sq_eq hmeas hid B 0, sum_two_mul_sub_one_mul_eq]
  change ((2 * (B : ℝ) - 1) * m B - 2 * ∑ j ∈ Finset.Icc 1 (B - 1), m j) / ((B : ℝ) * m B) < ε
  calc ((2 * (B : ℝ) - 1) * m B - 2 * ∑ j ∈ Finset.Icc 1 (B - 1), m j) / ((B : ℝ) * m B)
      ≤ (2 * ((B : ℝ) * m B) - 2 * ∑ j ∈ Finset.Icc 1 (B - 1), m j) / ((B : ℝ) * m B) :=
        div_le_div_of_nonneg_right (by linarith) hBm_pos.le
    _ = 2 - 2 * ((∑ j ∈ Finset.Icc 1 (B - 1), m j) / ((B : ℝ) * m B)) := by field_simp [hBm_pos.ne']
    _ < ε := by linarith

private lemma measureReal_abs_sum_truncStep_sub_ge_le {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (B k : ℕ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |∑ i ∈ Finset.range k, (truncStep ξ B i ω - truncTailSum P (ξ 0) B)|} ≤
      (k : ℝ) * (∫ ω, (truncStep ξ B 0 ω) ^ 2 ∂P) / t ^ 2 := by
  let mB := truncTailSum P (ξ 0) B; let Y : ℕ → Ω → ℝ := fun i ω ↦ truncStep ξ B i ω - mB
  have hY_meas : ∀ i, Measurable (Y i) :=
    fun i ↦ (measurable_truncStep hmeas B i).sub measurable_const
  have hYY_int : ∀ i j, Integrable (fun ω ↦ Y i ω * Y j ω) P := fun i j ↦ by
    refine Integrable.of_mem_Icc (-((B : ℝ) + |mB|) ^ 2) (((B : ℝ) + |mB|) ^ 2)
      ((hY_meas i).mul (hY_meas j)).aemeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hbd : ∀ r, |Y r ω| ≤ (B : ℝ) + |mB| := fun r ↦ (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (min_le_right _ _)) le_rfl)
    exact abs_le.mp
      (by rw [abs_mul, sq]; exact mul_le_mul (hbd i) (hbd j) (abs_nonneg _) (by positivity))
  have hYY_off : ∀ i j, i ≠ j → ∫ ω, Y i ω * Y j ω ∂P = 0 := fun i j hij ↦ by
    let φ : ℕ → ℝ := fun s ↦ ((min s B : ℕ) : ℝ) - mB
    have hφ : Measurable φ := measurable_from_top
    have hind : IndepFun (Y i) (Y j) P := (hindep.indepFun hij).comp hφ hφ
    have hY0 : ∫ ω, Y i ω ∂P = 0 := by
      dsimp only [Y]; rw [integral_sub (integrable_truncStep hmeas B i) (integrable_const mB),
        integral_truncStep_eq hmeas hid B i, integral_const, probReal_univ, one_smul, sub_self]
    change ∫ ω, (Y i * Y j) ω ∂P = 0
    rw [hind.integral_mul_eq_mul_integral (hY_meas i).aestronglyMeasurable
      (hY_meas j).aestronglyMeasurable, hY0, zero_mul]
  have hYY_diag : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂P ≤ ∫ ω, (truncStep ξ B 0 ω) ^ 2 ∂P := fun i ↦ by
    have hexp : (fun ω ↦ (Y i ω) ^ 2) = fun ω ↦
        ((truncStep ξ B i ω) ^ 2 - (2 * mB) * truncStep ξ B i ω) + mB ^ 2 := by
      ext ω; dsimp only [Y]; ring
    have hint1 : Integrable (fun ω ↦ (truncStep ξ B i ω) ^ 2 - (2 * mB) * truncStep ξ B i ω) P :=
      (integrable_truncStep_sq hmeas B i).sub ((integrable_truncStep hmeas B i).const_mul (2 * mB))
    rw [hexp, integral_add hint1 (integrable_const (mB ^ 2)),
      integral_sub (integrable_truncStep_sq hmeas B i)
        ((integrable_truncStep hmeas B i).const_mul (2 * mB)),
      integral_const_mul, integral_truncStep_eq hmeas hid B i,
      integral_truncStep_sq_eq hmeas hid B i, integral_truncStep_sq_eq hmeas hid B 0,
      integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg mB]
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range k, Y i ω
  have hexp_S : (fun ω ↦ (S ω) ^ 2) = fun ω ↦
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, Y i ω * Y j ω := by
    ext ω; dsimp only [S]; rw [sq, Finset.sum_mul_sum]
  have hS_sq_le : ∫ ω, (S ω) ^ 2 ∂P ≤ (k : ℝ) * ∫ ω, (truncStep ξ B 0 ω) ^ 2 ∂P := by
    rw [hexp_S, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hYY_int i j]
    calc ∑ i ∈ Finset.range k, ∫ ω, (∑ j ∈ Finset.range k, Y i ω * Y j ω) ∂P
        = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, ∫ ω, Y i ω * Y j ω ∂P :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hYY_int i j
      _ = ∑ i ∈ Finset.range k, ∫ ω, (Y i ω) ^ 2 ∂P := Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.sum_eq_single i (fun j _ hji ↦ hYY_off i j hji.symm)
            (fun hni ↦ (hni hi).elim)]; simp_rw [← sq]
      _ ≤ (k : ℝ) * ∫ ω, (truncStep ξ B 0 ω) ^ 2 ∂P :=
          (Finset.sum_le_sum fun i _ ↦ hYY_diag i).trans_eq (by simp)
  rw [show {ω | t ≤ |S ω|} = {ω | t ^ 2 ≤ (S ω) ^ 2} from by
    ext ω; simp only [mem_ofPred_eq, sq_le_sq, abs_of_pos ht]]
  exact (le_div_iff₀' (sq_pos_of_pos ht)).mpr
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hexp_S ▸ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hYY_int i j)
      (t ^ 2)).trans hS_sq_le)

end TruncatedMoments

/-! ### 3. First Exceedance Time Asymptotics and Weak Law -/

section WalkExceedTimeAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private lemma tendsto_nat_div_truncTailSum_atTop {X : Ω → ℕ} (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω)
    (hL : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P X))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / truncTailSum P X n) atTop atTop := by
  have hmeas_L : Measurable (stepSlowFun (truncTailSum P X)) :=
    (monotone_stepSlowFun (monotone_truncTailSum P X)
      fun _ hn ↦ one_le_truncTailSum hpos hn).measurable
  refine ((hL.inv.tendsto_rpow_mul_atTop hmeas_L.inv zero_lt_one).comp
    tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Real.rpow_one, stepSlowFun_natCast hn, div_eq_mul_inv]
private lemma abs_div_sub_one_lt_of_bounds {x μ a δ ε : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 4)
    (hδε : δ ≤ ε / 4) (ha : 0 < a) (hμ_lo : (1 - δ) * a ≤ μ) (hμ_hi : μ ≤ (1 + δ) * a)
    (hx_lo : (1 - δ) * a ≤ x) (hx_hi : x ≤ (1 + δ) * a) : |x / μ - 1| < ε := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le (mul_pos (by linarith) ha) hμ_lo
  have hlo : (1 - δ) / (1 + δ) ≤ x / μ := (div_le_div_iff₀ (by linarith) hμ_pos).mpr (by nlinarith)
  have hhi : x / μ ≤ (1 + δ) / (1 - δ) := (div_le_div_iff₀ hμ_pos (by linarith)).mpr (by nlinarith)
  have h1 : (1 + δ) / (1 - δ) - 1 < ε := by
    rw [show (1 + δ) / (1 - δ) - 1 = 2 * δ / (1 - δ) by
      field_simp [(by linarith : 1 - δ ≠ 0)]; ring, div_lt_iff₀ (by linarith)]; nlinarith
  have h2 : 1 - (1 - δ) / (1 + δ) < ε := by
    rw [show 1 - (1 - δ) / (1 + δ) = 2 * δ / (1 + δ) by
      field_simp [(by linarith : 1 + δ ≠ 0)]; ring, div_lt_iff₀ (by linarith)]; nlinarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
private lemma measureReal_stepPartialSum_mul_lt_le_pow {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (n k : ℕ) :
    ∀ r : ℕ, P.real {ω | stepPartialSum ξ (r * k) ω < n} ≤
      P.real {ω | stepPartialSum ξ k ω < n} ^ r
  | 0 => by rw [zero_mul, pow_zero]; exact measureReal_le_one_local _
  | r + 1 => by
    let A : Set Ω := {ω | stepPartialSum ξ (r * k) ω < n}
    let B : Set Ω := {ω | stepPartialSum (fun i ω' ↦ ξ (r * k + i) ω') k ω < n}
    have hA_m : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Iio (r * k))] A :=
      (@measurable_stepPartialSum_of_lt Ω (TauCeti.Probability.blockSigma ξ (Set.Iio (r * k))) ξ
        (r * k) fun _ ht ↦ TauCeti.Probability.measurable_blockSigma_of_mem ht)
        (MeasurableSet.of_discrete (s := {s | s < n}))
    have hB_m : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Ici (r * k))] B :=
      (@measurable_stepPartialSum_of_lt Ω (TauCeti.Probability.blockSigma ξ (Set.Ici (r * k)))
        (fun i ω' ↦ ξ (r * k + i) ω') k fun i _ ↦
          @TauCeti.Probability.measurable_blockSigma_of_mem Ω ℕ (fun _ ↦ ℕ) (fun _ ↦ inferInstance)
            ξ (Set.Ici (r * k)) (r * k + i) (Set.mem_Ici.mpr (Nat.le_add_right _ _)))
        (MeasurableSet.of_discrete (s := {s | s < n}))
    have hind : P (A ∩ B) = P A * P B :=
      (Indep_iff _ _ P).mp (TauCeti.Probability.indep_blockSigma_of_disjoint hindep hmeas
        (Set.Iio_disjoint_Ici le_rfl)) A B hA_m hB_m
    have hB_eq : P.real B = P.real {ω | stepPartialSum ξ k ω < n} := by
      have hlaw : ∀ m, HasLaw (fun ω (i : ℕ) ↦ ξ (m + i) ω)
          (Measure.infinitePi fun _ : ℕ ↦ P.map (ξ 0)) P := fun m ↦
        ⟨(measurable_pi_iff.mpr fun i ↦ hmeas (m + i)).aemeasurable, by
          rw [(hindep.precomp (add_right_injective m)).map_fun_eq_infinitePi_map
            fun i ↦ hmeas (m + i)]; simp_rw [fun i ↦ (hid (m + i)).map_eq]⟩
      have hid_S : IdentDistrib (stepPartialSum (fun i ω' ↦ ξ (r * k + i) ω') k)
          (stepPartialSum ξ k) P P := by
        simpa only [Function.comp_def, zero_add,
          ← stepPartialSum_comp (fun i (z : ℕ → ℕ) ↦ z i) (fun x i ↦ ξ (r * k + i) x) k,
          ← stepPartialSum_comp (fun i (z : ℕ → ℕ) ↦ z i) (fun x i ↦ ξ i x) k] using
          ((hlaw (r * k)).identDistrib (hlaw 0)).comp
            (measurable_stepPartialSum (fun i ↦ measurable_pi_apply i) k)
      exact congrArg ENNReal.toReal
        (hid_S.measure_mem_eq (s := {s | s < n}) MeasurableSet.of_discrete)
    calc P.real {ω | stepPartialSum ξ ((r + 1) * k) ω < n}
        ≤ P.real (A ∩ B) := measureReal_mono fun ω hω ↦ by
          rw [mem_ofPred_eq, show (r + 1) * k = r * k + k by ring, stepPartialSum_add] at hω
          exact ⟨by simp only [A, mem_ofPred_eq]; omega, by simp only [B, mem_ofPred_eq]; omega⟩
      _ = P.real A * P.real {ω | stepPartialSum ξ k ω < n} := by
          rw [← hB_eq, measureReal_def, hind, ENNReal.toReal_mul]; rfl
      _ ≤ P.real {ω | stepPartialSum ξ k ω < n} ^ (r + 1) :=
          (mul_le_mul_of_nonneg_right
            (measureReal_stepPartialSum_mul_lt_le_pow hmeas hindep hid n k r)
            measureReal_nonneg).trans_eq (by rw [pow_succ])

private lemma tendsto_measureReal_walkExceedTime_gt_upper {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    (hL : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P (ξ 0)))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ⌊(1 + ε) * (n : ℝ) / truncTailSum P (ξ 0) n⌋₊ <
      walkExceedTime ξ n ω}) atTop (𝓝 0) := by
  let m := truncTailSum P (ξ 0); let k : ℕ → ℕ := fun n ↦ ⌊(1 + ε) * (n : ℝ) / m n⌋₊
  have hbound_lim : Tendsto (fun n : ℕ ↦ ((1 + ε) / (ε / 2) ^ 2) *
      ((∫ ω, (truncStep ξ n 0 ω) ^ 2 ∂P) / ((n : ℝ) * m n))) atTop (𝓝 0) := by
    simpa using (tendsto_integral_truncStep_sq_div hmeas hid hpos hL).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_nat_div_truncTailSum_atTop hpos hL).eventually
    (eventually_ge_atTop ((2 / ε) + 2))] with n hn hdiv
  change 2 / ε + 2 ≤ (n : ℝ) / m n at hdiv
  have hm_pos : 0 < m n := truncTailSum_pos hpos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_le : (k n : ℝ) ≤ (1 + ε) * (n : ℝ) / m n := Nat.floor_le (by positivity)
  have hk1 : 1 ≤ k n := Nat.le_floor (by
    have : 0 < 2 / ε := by positivity
    rw [Nat.cast_one, mul_div_assoc]; nlinarith)
  have hdiff_ge : (ε / 2) * (n : ℝ) ≤ (k n : ℝ) * m n - (n : ℝ) := by
    have h1 : (1 + ε) * (n : ℝ) - m n < (k n : ℝ) * m n := by
      have := (mul_lt_mul_iff_left₀ hm_pos).mpr
        (by linarith [Nat.lt_floor_add_one ((1 + ε) * (n : ℝ) / m n)] :
          (1 + ε) * (n : ℝ) / m n - 1 < k n)
      rwa [sub_mul, div_mul_cancel₀ _ hm_pos.ne', one_mul] at this
    have := (div_le_div_iff₀ hε hm_pos).mp (by linarith : 2 / ε ≤ (n : ℝ) / m n); linarith
  have hae_sub : {ω | k n < walkExceedTime ξ n ω} ≤ᵐ[P]
      {ω | (ε / 2) * (n : ℝ) ≤ |∑ i ∈ Finset.range (k n), (truncStep ξ n i ω - m n)|} :=
    (ae_forall_one_le hid hpos).mono fun ω hω hgt ↦ by
      have hlt_S : stepPartialSum ξ (k n) ω < n :=
        not_le.mp fun hge ↦ hgt.not_ge ((walkExceedTime_le_iff hω hn hk1).mpr hge)
      have hsum_le : (∑ i ∈ Finset.range (k n), truncStep ξ n i ω) ≤ (n : ℝ) :=
        (Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (min_le_left _ _)).trans
          (by rw [← Nat.cast_sum, ← stepPartialSum_def]; exact Nat.cast_le.mpr hlt_S.le)
      change (ε / 2) * (n : ℝ) ≤ |∑ i ∈ Finset.range (k n), (truncStep ξ n i ω - m n)|
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact (by linarith : (ε / 2) * (n : ℝ) ≤ -((∑ i ∈ Finset.range (k n), truncStep ξ n i ω) -
        (k n : ℝ) * m n)).trans (neg_le_abs _)
  refine ((measureReal_mono_ae_local hae_sub).trans
    (measureReal_abs_sum_truncStep_sub_ge_le hmeas hindep hid n (k n) (by positivity))).trans ?_
  rw [← show ((1 + ε) * (n : ℝ) / m n) * (∫ ω, (truncStep ξ n 0 ω) ^ 2 ∂P) /
      ((ε / 2) * (n : ℝ)) ^ 2 = ((1 + ε) / (ε / 2) ^ 2) *
        ((∫ ω, (truncStep ξ n 0 ω) ^ 2 ∂P) / ((n : ℝ) * m n)) by
      field_simp [hm_pos.ne', hn_pos.ne', hε.ne']]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk_le (integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _)

private lemma tendsto_measureReal_walkExceedTime_le_lower {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    (hL : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P (ξ 0)))) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω | walkExceedTime ξ n ω ≤
      ⌈(1 - ε) * (n : ℝ) / truncTailSum P (ξ 0) n⌉₊}) atTop (𝓝 0) := by
  let m := truncTailSum P (ξ 0); let k : ℕ → ℕ := fun n ↦ ⌈(1 - ε) * (n : ℝ) / m n⌉₊
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) * P.real {ω | n < ξ 0 ω} / m n) +
      (2 / (ε / 2) ^ 2) * ((∫ ω, (truncStep ξ n 0 ω) ^ 2 ∂P) / ((n : ℝ) * m n))) atTop (𝓝 0) := by
    simpa using ((tendsto_nat_mul_tail_div_truncTailSum hpos hL).const_mul (2 : ℝ)).add
      ((tendsto_integral_truncStep_sq_div hmeas hid hpos hL).const_mul (2 / (ε / 2) ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_nat_div_truncTailSum_atTop hpos hL).eventually
    (eventually_ge_atTop (max (2 / ε) 2))] with n hn hdiv
  change max (2 / ε) 2 ≤ (n : ℝ) / m n at hdiv
  have hm_pos : 0 < m n := truncTailSum_pos hpos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1mε : 0 < 1 - ε := by linarith
  have hk_lt : (k n : ℝ) < (1 - ε) * (n : ℝ) / m n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_le2 : (k n : ℝ) ≤ 2 * ((n : ℝ) / m n) := by
    have := (le_max_right (2 / ε) 2).trans hdiv
    have : (1 - ε) * (n : ℝ) / m n ≤ (n : ℝ) / m n := by rw [mul_div_assoc]; nlinarith
    linarith
  have hk1 : 1 ≤ k n := Nat.ceil_pos.mpr (by positivity)
  have hdiff_ge : (ε / 2) * (n : ℝ) ≤ (n : ℝ) - (k n : ℝ) * m n := by
    have h1 : (k n : ℝ) * m n < (1 - ε) * (n : ℝ) + m n := by
      have := (mul_lt_mul_iff_left₀ hm_pos).mpr hk_lt
      rwa [add_mul, div_mul_cancel₀ _ hm_pos.ne', one_mul] at this
    have := (div_le_div_iff₀ hε hm_pos).mp ((le_max_left (2 / ε) 2).trans hdiv); linarith
  let E_big : Set Ω := ⋃ i ∈ Finset.range (k n), {ω | n < ξ i ω}
  let E_dev : Set Ω :=
    {ω | (ε / 2) * (n : ℝ) ≤ |∑ i ∈ Finset.range (k n), (truncStep ξ n i ω - m n)|}
  have hae_sub : {ω | walkExceedTime ξ n ω ≤ k n} ≤ᵐ[P] E_big ∪ E_dev :=
    (ae_forall_one_le hid hpos).mono fun ω hω hle ↦ by
      by_cases hbig : ω ∈ E_big
      · exact Or.inl hbig
      · right
        have hS_ge : (n : ℝ) ≤ (stepPartialSum ξ (k n) ω : ℝ) :=
          Nat.cast_le.mpr ((walkExceedTime_le_iff hω hn hk1).mp hle)
        change (ε / 2) * (n : ℝ) ≤ |∑ i ∈ Finset.range (k n), (truncStep ξ n i ω - m n)|
        rw [Finset.sum_sub_distrib, show ∑ i ∈ Finset.range (k n), truncStep ξ n i ω =
            (stepPartialSum ξ (k n) ω : ℝ) by
          rw [stepPartialSum_def, Nat.cast_sum]
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp [truncStep, min_eq_left (not_lt.mp fun hgt : n < ξ i ω ↦
              hbig (Set.mem_biUnion hi hgt))],
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact (by linarith : (ε / 2) * (n : ℝ) ≤
          (stepPartialSum ξ (k n) ω : ℝ) - (k n : ℝ) * m n).trans (le_abs_self _)
  have hP_big : P.real E_big ≤ (2 : ℝ) * ((n : ℝ) * P.real {ω | n < ξ 0 ω} / m n) :=
    (measureReal_biUnion_range_gt_le hid (k n) n).trans <|
      (show 2 * ((n : ℝ) / m n) * P.real {ω | n < ξ 0 ω} =
        2 * ((n : ℝ) * P.real {ω | n < ξ 0 ω} / m n) by ring) ▸
      mul_le_mul_of_nonneg_right hk_le2 measureReal_nonneg
  have hP_dev : P.real E_dev ≤
      (2 / (ε / 2) ^ 2) * ((∫ ω, (truncStep ξ n 0 ω) ^ 2 ∂P) / ((n : ℝ) * m n)) := by
    refine (measureReal_abs_sum_truncStep_sub_ge_le hmeas hindep hid n (k n)
      (by positivity)).trans ?_
    rw [← show (2 * ((n : ℝ) / m n)) * (∫ ω, (truncStep ξ n 0 ω) ^ 2 ∂P) /
        ((ε / 2) * (n : ℝ)) ^ 2 = (2 / (ε / 2) ^ 2) *
          ((∫ ω, (truncStep ξ n 0 ω) ^ 2 ∂P) / ((n : ℝ) * m n)) by
        field_simp [hm_pos.ne', hn_pos.ne', hε.ne']]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk_le2 (integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _)
  exact ((measureReal_mono_ae_local hae_sub).trans (measureReal_union_le _ _)).trans
    (add_le_add hP_big hP_dev)

private lemma integral_walkExceedTime_le_div_one_sub {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hp : P.real {ω | k < walkExceedTime ξ n ω} < 1) :
    ∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P ≤
      (k : ℝ) / (1 - P.real {ω | k < walkExceedTime ξ n ω}) := by
  let p : ℝ := P.real {ω | stepPartialSum ξ k ω < n}
  have hp_eq : p = P.real {ω | k < walkExceedTime ξ n ω} := measureReal_congr (by
    filter_upwards [ae_forall_one_le hid hpos] with ω hω
    show stepPartialSum ξ k ω < n ↔ k < walkExceedTime ξ n ω
    rw [← not_le, ← not_le, walkExceedTime_le_iff hω hn hk])
  rw [← hp_eq] at hp ⊢
  have hsum_int : ∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P =
      ∑ j ∈ Finset.range n, P.real {ω | j < walkExceedTime ξ n ω} := by
    have hmlt : ∀ j : ℕ, MeasurableSet {ω | j < walkExceedTime ξ n ω} :=
      fun _ ↦ measurableSet_lt measurable_const (measurable_walkExceedTime hmeas n)
    have hae : (fun ω ↦ (walkExceedTime ξ n ω : ℝ)) =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range n,
        {ω' | j < walkExceedTime ξ n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [ae_walkExceedTime_le hid hpos n] with ω hω
      rw [← show (∑ j ∈ Finset.range n, if j < walkExceedTime ξ n ω then (1 : ℝ) else 0) =
          (walkExceedTime ξ n ω : ℝ) by
        rw [Finset.sum_boole, show (Finset.range n).filter (· < walkExceedTime ξ n ω) =
          Finset.range (walkExceedTime ξ n ω) by ext; simp; omega, Finset.card_range]]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Set.indicator_apply]
    rw [integral_congr_ae hae,
      integral_finsetSum _ fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hmlt j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_indicator_const (1 : ℝ) (hmlt j), smul_eq_mul, mul_one]
  let M : ℕ := n / k + 1
  have hblock : ∀ r : ℕ, ∑ j ∈ Finset.range (r * k), P.real {ω | j < walkExceedTime ξ n ω} ≤
      (k : ℝ) * ∑ t ∈ Finset.range r, p ^ t := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show (r + 1) * k = r * k + k by ring, Finset.sum_range_add, Finset.sum_range_succ,
        mul_add]
      refine add_le_add ih
        ((Finset.sum_le_sum (g := fun _ ↦ P.real {ω | stepPartialSum ξ (r * k) ω < n})
          fun s _ ↦ measureReal_mono_ae_local ((ae_forall_one_le hid hpos).mono fun ω hω hlt ↦ by
            by_cases hrk : r * k = 0
            · simp [hrk]; omega
            · exact not_le.mp fun hge ↦ hlt.not_ge <|
                ((walkExceedTime_le_iff hω hn (Nat.pos_of_ne_zero hrk)).mpr hge).trans
                  (Nat.le_add_right _ _))).trans ?_)
      simpa using mul_le_mul_of_nonneg_left
        (measureReal_stepPartialSum_mul_lt_le_pow hmeas hindep hid n k r) (Nat.cast_nonneg k)
  have hgeom : ∑ t ∈ Finset.range M, p ^ t ≤ (1 - p)⁻¹ := by
    have h1mp : 0 < 1 - p := by linarith
    rw [geom_sum_eq hp.ne, show (p ^ M - 1) / (p - 1) = (1 - p ^ M) / (1 - p) by
      field_simp [h1mp.ne', (by linarith : p - 1 ≠ 0)]; ring]
    exact (div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (measureReal_nonneg : 0 ≤ p) M]) h1mp.le).trans_eq (one_div _)
  rw [div_eq_mul_inv]
  exact (hsum_int.le.trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hk).le : n ≤ M * k))
    fun _ _ _ ↦ measureReal_nonneg).trans (hblock M))).trans
    (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg k))

private lemma integral_walkExceedTime_isEquivalent_truncTailSum {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    (hL : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P (ξ 0)))) :
    (fun n : ℕ ↦ ∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / truncTailSum P (ξ 0) n) := by
  let m := truncTailSum P (ξ 0); let a : ℕ → ℝ := fun n ↦ (n : ℝ) / m n
  rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_nat_div_truncTailSum_ne_zero hpos),
    Metric.tendsto_atTop]
  intro ε hε; let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  rcases eventually_atTop.mp ((eventually_ge_atTop 1).and <|
      ((tendsto_measureReal_walkExceedTime_gt_upper hmeas hindep hid hpos hL hδ_pos).eventually
        (gt_mem_nhds hδ_pos)).and <|
      ((tendsto_measureReal_walkExceedTime_le_lower hmeas hindep hid hpos hL hδ_pos
        hδ_lt1).eventually (gt_mem_nhds hδ_pos)).and
      ((tendsto_nat_div_truncTailSum_atTop hpos hL).eventually (eventually_ge_atTop (4 / δ))))
    with ⟨N, hN⟩
  refine ⟨N, fun n hnN ↦ ?_⟩
  rcases hN n hnN with ⟨hn1, hpu, hpl, hdiv⟩
  have ha_pos : 0 < a n := div_pos (Nat.cast_pos.mpr hn1) (truncTailSum_pos hpos hn1)
  let kUp : ℕ := ⌊(1 + δ) * (n : ℝ) / m n⌋₊; let kLo : ℕ := ⌈(1 - δ) * (n : ℝ) / m n⌉₊
  have hkUp_le : (kUp : ℝ) ≤ (1 + δ) * a n :=
    (Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n))
      (truncTailSum_pos hpos hn1).le)).trans_eq (mul_div_assoc _ _ _)
  have hkUp1 : 1 ≤ kUp := Nat.le_floor (by
    have h4 : (4 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    rw [Nat.cast_one, mul_div_assoc]; nlinarith)
  have hkLo_ge : (1 - δ) * a n ≤ (kLo : ℝ) := (mul_div_assoc _ _ _).symm.trans_le (Nat.le_ceil _)
  have hE_lower : (1 - 2 * δ) * a n ≤ ∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ Nat.cast_nonneg (walkExceedTime ξ n ω))
      (integrable_walkExceedTime hmeas hid hpos n) (kLo : ℝ)
    have hcompl : 1 - δ ≤ P.real {ω | (kLo : ℝ) ≤ (walkExceedTime ξ n ω : ℝ)} := by
      have hc := probReal_compl_eq_one_sub (μ := P) (measurableSet_le
        (measurable_walkExceedTime hmeas n) (measurable_const : Measurable fun _ : Ω ↦ kLo))
      have hmo : P.real {ω | walkExceedTime ξ n ω ≤ kLo}ᶜ ≤
          P.real {ω | (kLo : ℝ) ≤ (walkExceedTime ξ n ω : ℝ)} :=
        measureReal_mono fun _ hω ↦ by
          simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢; exact Nat.cast_le.mpr hω.le
      linarith
    have hk0 : 0 ≤ (kLo : ℝ) := Nat.cast_nonneg kLo; nlinarith [sq_nonneg δ]
  have hE_upper : ∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P ≤ ((1 + δ) / (1 - δ)) * a n :=
    (integral_walkExceedTime_le_div_one_sub hmeas hindep hid hpos hn1 hkUp1
      (hpu.trans hδ_lt1)).trans <|
      (div_le_div₀ (by positivity) hkUp_le (by linarith) (by linarith)).trans_eq
        (div_mul_eq_mul_div (1 + δ) (1 - δ) (a n)).symm
  have hlo_div := (le_div_iff₀ ha_pos).mpr hE_lower
  have hhi_div := (div_le_iff₀ ha_pos).mpr hE_upper
  have hδ_le1 : δ ≤ ε / 4 := min_le_left _ _; have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
  have hhi_lt : (1 + δ) / (1 - δ) - 1 < ε := by
    rw [show (1 + δ) / (1 - δ) - 1 = 2 * δ / (1 - δ) by
      field_simp [(by linarith : 1 - δ ≠ 0)]; ring, div_lt_iff₀ (by linarith)]; nlinarith
  change dist ((∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P) / a n) 1 < ε
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **First-order mean asymptotics for `walkExceedTime`**: under i.i.d. positive steps `ξ` whose
truncated mean sequence `n ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}` is asymptotically
equivalent to a slowly varying function `ℓ`, `E[walkExceedTime ξ n] ~ n / ℓ(n)` as `n → ∞`. -/
theorem integral_walkExceedTime_isEquivalent {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) :
    (fun n : ℕ ↦ ∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P) ~[atTop] (fun n : ℕ ↦ (n : ℝ) / ℓ (n : ℝ)) :=
  (integral_walkExceedTime_isEquivalent_truncTailSum hmeas hindep hid hpos
    (isSlowlyVarying_truncTailSum hpos hℓ hm)).trans
    ((Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).div hm)

/-- **Weak law of large numbers (tail probability form) for `walkExceedTime`**: for every `ε > 0`,
`P(|walkExceedTime ξ n / E[walkExceedTime ξ n] - 1| ≥ ε) → 0` as `n → ∞`. -/
theorem tendsto_measureReal_abs_walkExceedTime_div_integral_sub_one {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(walkExceedTime ξ n ω : ℝ) / (∫ ω', (walkExceedTime ξ n ω' : ℝ) ∂P) - 1|}) atTop (𝓝 0) := by
  let m := truncTailSum P (ξ 0); have hL := isSlowlyVarying_truncTailSum hpos hℓ hm
  let μ : ℕ → ℝ := fun n ↦ ∫ ω', (walkExceedTime ξ n ω' : ℝ) ∂P
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / m n
  have hratio : Tendsto (fun n : ℕ ↦ μ n / a n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (eventually_nat_div_truncTailSum_ne_zero hpos)).mp
      (integral_walkExceedTime_isEquivalent_truncTailSum hmeas hindep hid hpos hL)
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsum_lim : Tendsto (fun n : ℕ ↦
      P.real {ω | ⌊(1 + δ) * (n : ℝ) / m n⌋₊ < walkExceedTime ξ n ω} +
        P.real {ω | walkExceedTime ξ n ω ≤ ⌈(1 - δ) * (n : ℝ) / m n⌉₊}) atTop (𝓝 0) := by
    simpa using (tendsto_measureReal_walkExceedTime_gt_upper hmeas hindep hid hpos hL hδ_pos).add
      (tendsto_measureReal_walkExceedTime_le_lower hmeas hindep hid hpos hL hδ_pos hδ_lt1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,
    hratio.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ_pos)] with n hn hrat
  have ha_pos : 0 < a n := div_pos (Nat.cast_pos.mpr hn) (truncTailSum_pos hpos hn)
  have hrat_abs : |μ n / a n - 1| < δ := by simpa [Real.dist_eq] using hrat
  have hμ_lo : (1 - δ) * a n ≤ μ n :=
    ((lt_div_iff₀ ha_pos).mp (by linarith [(abs_lt.mp hrat_abs).1])).le
  have hμ_hi : μ n ≤ (1 + δ) * a n :=
    ((div_lt_iff₀ ha_pos).mp (by linarith [(abs_lt.mp hrat_abs).2])).le
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  by_contra hnot
  have hτ_le : (walkExceedTime ξ n ω : ℝ) ≤ (1 + δ) * a n :=
    (Nat.cast_le.mpr (not_lt.mp fun h ↦ hnot (Or.inl h))).trans
      ((Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n))
        (truncTailSum_pos hpos hn).le)).trans_eq (mul_div_assoc _ _ _))
  have hτ_ge : (1 - δ) * a n ≤ (walkExceedTime ξ n ω : ℝ) :=
    ((mul_div_assoc _ _ _).symm.trans_le (Nat.le_ceil _)).trans
      (Nat.cast_le.mpr (not_le.mp fun h ↦ hnot (Or.inr h)).le)
  exact (abs_div_sub_one_lt_of_bounds hδ_pos (min_le_right _ _) (min_le_left _ _) ha_pos
    hμ_lo hμ_hi hτ_ge hτ_le).not_ge hω

/-- **Weak law of large numbers (convergence in measure) for `walkExceedTime`**:
`walkExceedTime ξ n / E[walkExceedTime ξ n] → 1` in probability (`TendstoInMeasure`) as `n → ∞`. -/
theorem tendstoInMeasure_walkExceedTime_div_integral {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (walkExceedTime ξ n ω : ℝ) / ∫ ω', (walkExceedTime ξ n ω' : ℝ) ∂P)
      atTop (fun _ ↦ (1 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  exact fun _ hε ↦ by simpa [Real.norm_eq_abs] using
    tendsto_measureReal_abs_walkExceedTime_div_integral_sub_one hmeas hindep hid hpos hℓ hm hε

end WalkExceedTimeAsymptotics

/-! ### 4. Exact Strong-Markov Expectation Decomposition for `barrierJumpCount` -/

section BarrierJumpDecomposition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma measureReal_biUnion_disjoint_local (s : Finset ℕ) (g : ℕ → Set Ω)
    (hm : ∀ k ∈ s, MeasurableSet (g k))
    (hdisj : ∀ k₁ k₂ ω, k₁ ≠ k₂ → ω ∈ g k₁ → ω ∈ g k₂ → False) :
    P.real (⋃ k ∈ s, g k) = ∑ k ∈ s, P.real (g k) :=
  measureReal_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hdisj k₁ k₂ ω hne h1 h2) hm
    (fun _ _ ↦ measure_ne_top P _)
private lemma integral_nat_eq_sum_card {f : Ω → ℕ} (hf : Measurable f) {N : ℕ}
    (hle : ∀ᵐ ω ∂P, f ω ≤ N) :
    ∫ ω, (f ω : ℝ) ∂P = ∑ m ∈ Finset.range (N + 1), (m : ℝ) * P.real {ω | f ω = m} := by
  have hm : ∀ m : ℕ, MeasurableSet {ω' | f ω' = m} := fun m ↦ hf (measurableSet_singleton m)
  have hae : (fun ω ↦ (f ω : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ m ∈ Finset.range (N + 1), {ω' | f ω' = m}.indicator (fun _ ↦ (m : ℝ)) ω := by
    filter_upwards [hle] with ω hω
    rw [Finset.sum_eq_single (f ω) (fun m _ hne ↦ Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
      (fun hni ↦ (hni (Finset.mem_range.mpr (Nat.lt_succ_of_le hω))).elim)]; simp
  rw [integral_congr_ae hae, integral_finsetSum (Finset.range (N + 1)) fun m _ ↦
    (integrable_const (m : ℝ)).indicator (hm m)]
  exact Finset.sum_congr rfl fun m _ ↦
    by rw [integral_indicator_const (m : ℝ) (hm m), smul_eq_mul, mul_comm]
private lemma measureReal_partition_eq {p : Ω → Prop} {f : Ω → ℕ} (s : Finset ℕ)
    (hp : MeasurableSet {ω | p ω}) (hf : Measurable f) (hmem : ∀ᵐ ω ∂P, p ω → f ω ∈ s) :
    P.real {ω | p ω} = ∑ k ∈ s, P.real {ω | f ω = k ∧ p ω} := by
  rw [measureReal_congr (t := ⋃ k ∈ s, {ω | f ω = k ∧ p ω}) (hmem.mono fun ω hω ↦ by
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ha ↦ ⟨f ω, hω ha, rfl, ha⟩, fun ⟨_, _, _, ha⟩ ↦ ha⟩),
    measureReal_biUnion_disjoint_local s (fun k ↦ {ω | f ω = k ∧ p ω})
      (fun k _ ↦ (hf (measurableSet_singleton k)).inter hp)
      (fun _ _ _ hne h1 h2 ↦ hne (h1.1.symm.trans h2.1))]

/-- **Exact strong-Markov expectation decomposition for `barrierJumpCount`**: for i.i.d. positive
steps `ξ` and every barrier `1 ≤ n`, `E[M_n] = (E[τ_n] - 1) + ∑_{k=1}^n P(U_n = k) * E[M_k]`. -/
theorem integral_barrierJumpCount_eq_integral_walkExceedTime_sub_one_add {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P = (∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P - 1) +
      ∑ k ∈ Finset.Icc 1 n, P.real {ω | walkUndershoot ξ n ω = k} *
        ∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P := by
  have hE_pos := ae_forall_one_le hid hpos
  let Z : Ω → ℕ := fun ω ↦ barrierJumpCount ξ n ω - (walkExceedTime ξ n ω - 1)
  have hZ_meas : Measurable Z := (measurable_barrierJumpCount hmeas n).sub
    ((measurable_walkExceedTime hmeas n).sub measurable_const)
  have hZ_le : ∀ᵐ ω ∂P, Z ω ≤ n :=
    (ae_barrierJumpCount_le hid hpos n).mono fun _ hω ↦ (Nat.sub_le _ _).trans hω
  have hae_add : (fun ω ↦ (barrierJumpCount ξ n ω : ℝ)) =ᵐ[P]
      fun ω ↦ ((walkExceedTime ξ n ω : ℝ) - 1) + (Z ω : ℝ) := by
    filter_upwards [hE_pos] with ω hω
    have hc := barrierJumpCount_eq_walkExceedTime_sub_one_add hω hn (ξ := ξ) (ω := ω)
    rw [show (barrierJumpCount ξ n ω : ℝ) = ((walkExceedTime ξ n ω - 1 : ℕ) : ℝ) + (Z ω : ℝ) by
      dsimp only [Z]; exact_mod_cast (Nat.add_sub_of_le (by omega)).symm,
      Nat.cast_sub (walkExceedTime_pos hω hn), Nat.cast_one]
  have hZ_int : Integrable (fun ω ↦ (Z ω : ℝ)) P := Integrable.of_mem_Icc 0 (n : ℝ)
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp hZ_meas).aemeasurable
    (hZ_le.mono fun _ hω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hω⟩)
  have hsub_int : Integrable (fun ω ↦ (walkExceedTime ξ n ω : ℝ) - 1) P :=
    (integrable_walkExceedTime hmeas hid hpos n).sub (integrable_const 1)
  rw [integral_congr_ae hae_add, integral_add hsub_int hZ_int,
    integral_sub (integrable_walkExceedTime hmeas hid hpos n) (integrable_const 1),
    integral_const, probReal_univ, one_smul]
  congr 1
  have hτ_m : Measurable (fun ω ↦ walkExceedTime ξ n ω - 1) :=
    (measurable_walkExceedTime hmeas n).sub measurable_const
  have hτ_mem : ∀ᵐ ω ∂P, walkExceedTime ξ n ω - 1 ∈ Finset.range n := hE_pos.mono fun ω hω ↦ by
    have := walkExceedTime_pos hω hn; have := walkExceedTime_le n hω; simp; omega
  have hZ_law : ∀ r ∈ Finset.range (n + 1), P.real {ω | Z ω = r} = ∑ k ∈ Finset.Icc 1 n,
      P.real {ω | walkUndershoot ξ n ω = k} * P.real {ω | barrierJumpCount ξ k ω = r} := by
    intro r _; have hmZr : MeasurableSet {ω | Z ω = r} := hZ_meas (measurableSet_singleton r)
    rw [measureReal_partition_eq (Finset.Icc 1 n) hmZr (measurable_walkUndershoot hmeas n)
      (hE_pos.mono fun ω hω _ ↦
        Finset.mem_Icc.mpr ⟨walkUndershoot_pos hω hn, walkUndershoot_le ξ n ω⟩)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hmUk : MeasurableSet {ω | walkUndershoot ξ n ω = k} :=
      (measurable_walkUndershoot hmeas n) (measurableSet_singleton k)
    rw [measureReal_partition_eq (p := fun ω ↦ walkUndershoot ξ n ω = k ∧ Z ω = r)
        (Finset.range n) (hmUk.inter hmZr) hτ_m (hτ_mem.mono fun _ h _ ↦ h),
      measureReal_partition_eq (Finset.range n) hmUk hτ_m (hτ_mem.mono fun _ h _ ↦ h),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [measureReal_congr (t := {ω | walkExceedTime ξ n ω - 1 = j ∧
        walkUndershoot ξ n ω = k ∧ barrierJumpCount ξ n ω = j + r}) (hE_pos.mono fun ω hω ↦ by
          have := barrierJumpCount_eq_walkExceedTime_sub_one_add hω hn (ξ := ξ) (ω := ω)
          simp only [mem_ofPred_eq, Z]; exact ⟨fun ⟨hj, hu, hzr⟩ ↦ ⟨hj, hu, by omega⟩,
            fun ⟨hj, hu, hM⟩ ↦ ⟨hj, hu, by omega⟩⟩)]
    simpa [Nat.add_sub_cancel_left] using
      measureReal_walkExceedTime_sub_one_and_undershoot_and_barrierJumpCount
        hmeas hindep hid hpos hk1 hkn (Nat.le_add_right j r)
  rw [integral_nat_eq_sum_card hZ_meas hZ_le]
  calc ∑ r ∈ Finset.range (n + 1), (r : ℝ) * P.real {ω | Z ω = r}
      = ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc 1 n, P.real {ω | walkUndershoot ξ n ω = k} *
          ((r : ℝ) * P.real {ω | barrierJumpCount ξ k ω = r}) :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [hZ_law r hr, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k ∈ Finset.Icc 1 n, P.real {ω | walkUndershoot ξ n ω = k} *
          ∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [← Finset.mul_sum, integral_nat_eq_sum_card (measurable_barrierJumpCount hmeas k)
            ((ae_barrierJumpCount_le hid hpos k).mono fun _ h ↦ h.trans (Finset.mem_Icc.mp hk).2)]

end BarrierJumpDecomposition

/-! ### 5. Undershoot Tightness, Barrier Jump Mean Asymptotics, and Weak Law -/

section BarrierJumpAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tendsto_measureReal_walkUndershoot_gt_mul {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    (hL : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P (ξ 0)))) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)}) atTop (𝓝 0) := by
  let m := truncTailSum P (ξ 0); let k : ℕ → ℕ := fun n ↦ ⌊(2 : ℝ) * (n : ℝ) / m n⌋₊
  have hfl_top : Tendsto (fun n : ℕ ↦ ⌊η * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨⌈(N : ℝ) / η⌉₊, fun n hn ↦
      Nat.le_floor ((div_le_iff₀' hη).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))⟩
  have hlim : Tendsto (fun n : ℕ ↦ P.real {ω | k n < walkExceedTime ξ n ω} +
      2 * ((2 / η) * (stepSlowFun m (η * (n : ℝ)) / stepSlowFun m (n : ℝ)) *
        (((⌊η * (n : ℝ)⌋₊ : ℕ) : ℝ) * P.real {ω | ⌊η * (n : ℝ)⌋₊ < ξ 0 ω} /
          m ⌊η * (n : ℝ)⌋₊))) atTop (𝓝 0) := by
    have hup' : Tendsto (fun n : ℕ ↦ P.real {ω | k n < walkExceedTime ξ n ω}) atTop (𝓝 0) := by
      simpa [k, one_add_one_eq_two] using
        tendsto_measureReal_walkExceedTime_gt_upper hmeas hindep hid hpos hL zero_lt_one
    simpa using hup'.add (((((hL.tendsto_div hη).comp tendsto_natCast_atTop_atTop).const_mul
      (2 / η)).mul ((tendsto_nat_mul_tail_div_truncTailSum hpos hL).comp hfl_top)).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually (eventually_ge_atTop 2)]
    with n hn hηn
  have hm_pos : 0 < m n := truncTailSum_pos hpos hn; let B : ℕ := ⌊η * (n : ℝ)⌋₊
  have hmB_pos : 0 < m B := truncTailSum_pos hpos (Nat.le_floor (by rw [Nat.cast_one]; linarith))
  have hB_ge : η * (n : ℝ) / 2 ≤ (B : ℝ) := by have := Nat.lt_floor_add_one (η * (n : ℝ)); linarith
  have hae_sub : {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)} ≤ᵐ[P]
      {ω | k n < walkExceedTime ξ n ω} ∪ ⋃ i ∈ Finset.range (k n), {ω | B < ξ i ω} :=
    (ae_forall_one_le hid hpos).mono fun ω hω hu ↦ by
      by_cases hgt : k n < walkExceedTime ξ n ω
      · exact Or.inl hgt
      · right; have hle_k := not_lt.mp hgt; have hτ1 := walkExceedTime_pos hω hn
        let i : ℕ := walkExceedTime ξ n ω - 1
        have hS_ge : n ≤ stepPartialSum ξ (i + 1) ω :=
          (Nat.sub_add_cancel hτ1).symm ▸ le_stepPartialSum_walkExceedTime hω
        rw [stepPartialSum_succ] at hS_ge
        have hu_le : walkUndershoot ξ n ω ≤ ξ i ω := by
          rw [walkUndershoot_def]; change n - stepPartialSum ξ i ω ≤ ξ i ω; omega
        exact Set.mem_biUnion (Finset.mem_range.mpr (by omega))
          (Nat.cast_lt.mp ((Nat.floor_le (by positivity)).trans_lt
            (hu.trans_le (Nat.cast_le.mpr hu_le))))
  have hbound : (k n : ℝ) * P.real {ω | B < ξ 0 ω} ≤
      2 * ((2 / η) * (stepSlowFun m (η * (n : ℝ)) / stepSlowFun m (n : ℝ)) *
        ((B : ℝ) * P.real {ω | B < ξ 0 ω} / m B)) := by
    rw [show stepSlowFun m (η * (n : ℝ)) = m B by
        rw [stepSlowFun, ite_eq_right_iff.mpr (fun _ ↦ by linarith)],
      stepSlowFun_natCast hn, show 2 * ((2 / η) * (m B / m n) *
        ((B : ℝ) * P.real {ω | B < ξ 0 ω} / m B)) =
        ((4 / η) * ((B : ℝ) / m n)) * P.real {ω | B < ξ 0 ω} by
          field_simp [hη.ne', hm_pos.ne', hmB_pos.ne']; ring]
    refine mul_le_mul_of_nonneg_right ((Nat.floor_le (by positivity)).trans ?_) measureReal_nonneg
    rw [show 2 * (n : ℝ) / m n = (4 / η) * ((η * (n : ℝ) / 2) / m n) by
      field_simp [hη.ne', hm_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB_ge hm_pos.le) (by positivity)
  exact ((measureReal_mono_ae_local hae_sub).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl ((measureReal_biUnion_range_gt_le hid (k n) B).trans hbound))

private lemma exists_potter_linear_bound {m : ℕ → ℝ} (hmono : Monotone m)
    (hm1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ m n) (hL : Asymptotics.IsSlowlyVarying (stepSlowFun m)) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ n k : ℕ, T₀ ≤ k → k ≤ n →
      ((k : ℝ) / m k) / ((n : ℝ) / m n) ≤ 2 * ((k : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨T, _, _, hpotter⟩ := hL.inv.exists_potter_bound
    (monotone_stepSlowFun hmono hm1).measurable.inv (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨max ⌈T⌉₊ 1, le_max_right _ _, fun n k hkT hkn ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hkT; have hn1 : 1 ≤ n := hk1.trans hkn
  have hk_ge_T : T ≤ (k : ℝ) :=
    (Nat.le_ceil T).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hkT))
  have hpot := hpotter (n : ℝ) (hk_ge_T.trans (Nat.cast_le.mpr hkn)) (k : ℝ) hk_ge_T
  have hu_pos : 0 < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr hn1)
  rw [Asymptotics.max_rpow_eq_of_le_one hu_pos
      ((div_le_one (Nat.cast_pos.mpr hn1)).mpr (Nat.cast_le.mpr hkn))
      (by norm_num : (0 : ℝ) < 1 / 2), stepSlowFun_natCast hk1, stepSlowFun_natCast hn1] at hpot
  rw [show ((k : ℝ) / m k) / ((n : ℝ) / m n) = ((k : ℝ) / (n : ℝ)) * ((m k)⁻¹ / (m n)⁻¹) by
    field_simp [(zero_lt_one.trans_le (hm1 k hk1)).ne', (zero_lt_one.trans_le (hm1 n hn1)).ne',
      (Nat.cast_pos.mpr hn1).ne']]
  exact (mul_le_mul_of_nonneg_left hpot hu_pos.le).trans_eq <| by
    rw [show ((k : ℝ) / (n : ℝ)) * (2 * ((k : ℝ) / (n : ℝ)) ^ (-(1 / 2 : ℝ))) =
      2 * (((k : ℝ) / (n : ℝ)) ^ (1 : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (-(1 / 2 : ℝ))) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hu_pos]; norm_num

private lemma integral_barrierJumpCount_le_nat {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (k : ℕ) :
    ∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P ≤ (k : ℝ) :=
  (integral_mono_ae (integrable_barrierJumpCount hmeas hid hpos k) (integrable_const (k : ℝ))
    ((ae_barrierJumpCount_le hid hpos k).mono fun _ h ↦ Nat.cast_le.mpr h)).trans_eq (by simp)
private lemma sum_measureReal_walkUndershoot_le_one {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (n : ℕ) (S : Finset ℕ) :
    ∑ k ∈ S, P.real {ω | walkUndershoot ξ n ω = k} ≤ 1 :=
  (measureReal_biUnion_disjoint_local S (fun k ↦ {ω | walkUndershoot ξ n ω = k})
    (fun k _ ↦ (measurable_walkUndershoot hmeas n) (measurableSet_singleton k))
    (fun _ _ _ hne h1 h2 ↦ hne (h1.symm.trans h2))).symm.trans_le (measureReal_le_one_local _)
private lemma sum_measureReal_walkUndershoot_gt_le {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) {n : ℕ} {η : ℝ} {S : Finset ℕ}
    (hS : ∀ k ∈ S, η * (n : ℝ) < (k : ℝ)) :
    ∑ k ∈ S, P.real {ω | walkUndershoot ξ n ω = k} ≤
      P.real {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)} :=
  (measureReal_biUnion_disjoint_local S (fun k ↦ {ω | walkUndershoot ξ n ω = k})
    (fun k _ ↦ (measurable_walkUndershoot hmeas n) (measurableSet_singleton k))
    (fun _ _ _ hne h1 h2 ↦ hne (h1.symm.trans h2))).symm.trans_le <| measureReal_mono fun ω hω ↦ by
      rcases Set.mem_iUnion₂.mp hω with ⟨k, hk, hEq⟩
      change walkUndershoot ξ n ω = k at hEq
      change η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ); rw [hEq]; exact hS k hk
private lemma measureReal_walkUndershoot_eq_self_le_gt {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) {n : ℕ} (hn1 : 1 ≤ n) {η : ℝ} (hη1 : η < 1) :
    P.real {ω | walkUndershoot ξ n ω = n} ≤
      P.real {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)} := by
  simpa using sum_measureReal_walkUndershoot_gt_le hmeas (S := {n}) fun k hk ↦ by
    rw [Finset.mem_singleton.mp hk]
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1; nlinarith

private lemma sum_Icc_undershoot_le_of_lt_bound {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {T₀ : ℕ}
    (hpotter : ∀ n k : ℕ, T₀ ≤ k → k ≤ n →
      ((k : ℝ) / truncTailSum P (ξ 0) k) / ((n : ℝ) / truncTailSum P (ξ 0) n) ≤
        2 * ((k : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ))
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (hη1 : η < 1) {n : ℕ} (hn1 : 1 ≤ n) (hnT : T₀ ≤ n)
    (hC_lt : ∀ k < n, 1 ≤ k → ∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P ≤
      C * ((k : ℝ) / truncTailSum P (ξ 0) k)) :
    ∑ k ∈ Finset.Icc 1 n, P.real {ω | walkUndershoot ξ n ω = k} *
        ∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P ≤
      P.real {ω | walkUndershoot ξ n ω = n} * ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P +
        ((T₀ : ℝ) + (2 * C * η ^ (1 / 2 : ℝ) +
          2 * C * P.real {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)}) *
          ((n : ℝ) / truncTailSum P (ξ 0) n)) := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / truncTailSum P (ξ 0) k
  let E_M : ℕ → ℝ := fun k ↦ ∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P
  have ha_pos : 0 < a n := div_pos (Nat.cast_pos.mpr hn1) (truncTailSum_pos hpos hn1)
  let S₁ := (Finset.Icc 1 n).filter (fun k : ℕ ↦ k < T₀)
  let S₂ := (Finset.Icc 1 n).filter (fun k : ℕ ↦ T₀ ≤ k ∧ (k : ℝ) ≤ η * (n : ℝ))
  let S₃ := (Finset.Icc 1 n).filter (fun k : ℕ ↦ T₀ ≤ k ∧ η * (n : ℝ) < (k : ℝ))
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun _ h12 h3 ↦ by
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2.1; omega
    · exact (Finset.mem_filter.mp h2).2.2.not_gt (Finset.mem_filter.mp h3).2.2
  have hS₁ : ∑ k ∈ S₁, P.real {ω | walkUndershoot ξ n ω = k} * E_M k ≤ (T₀ : ℝ) :=
    ((Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      ((integral_barrierJumpCount_le_nat hmeas hid hpos k).trans
        (Nat.cast_le.mpr (Finset.mem_filter.mp hk).2.le)) measureReal_nonneg).trans_eq
      (Finset.sum_mul _ _ _).symm).trans <| (mul_le_mul_of_nonneg_right
        (sum_measureReal_walkUndershoot_le_one hmeas n S₁) (Nat.cast_nonneg _)).trans_eq (one_mul _)
  have hS₂ : ∑ k ∈ S₂, P.real {ω | walkUndershoot ξ n ω = k} * E_M k ≤
      (2 * C * η ^ (1 / 2 : ℝ)) * a n := by
    refine ((Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
      measureReal_nonneg).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (sum_measureReal_walkUndershoot_le_one hmeas n S₂)
        (by positivity)).trans_eq (one_mul _))
    rcases Finset.mem_filter.mp hk with ⟨hk_icc, hkT, hk_le⟩
    rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hpot : a k / a n ≤ 2 * ((k : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := hpotter n k hkT hkn
    have hrpow := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn_pos).mpr hk_le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hak_le : a k ≤ (2 * η ^ (1 / 2 : ℝ)) * a n := (div_le_iff₀ ha_pos).mp (by linarith)
    exact (hC_lt k (Nat.cast_lt.mp (hk_le.trans_lt (by nlinarith))) hk1).trans
      ((mul_le_mul_of_nonneg_left hak_le hC).trans_eq (by ring))
  have hn_mem : n ∈ S₃ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩, hnT,
    by have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1; nlinarith⟩
  have hS₃ : ∑ k ∈ S₃, P.real {ω | walkUndershoot ξ n ω = k} * E_M k ≤
      P.real {ω | walkUndershoot ξ n ω = n} * E_M n +
        P.real {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)} * (2 * C * a n) := by
    refine (Finset.add_sum_erase (s := S₃)
      (f := fun k ↦ P.real {ω | walkUndershoot ξ n ω = k} * E_M k) hn_mem).symm.trans_le
      (add_le_add le_rfl (((Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
        measureReal_nonneg).trans_eq (Finset.sum_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right (sum_measureReal_walkUndershoot_gt_le hmeas fun k hk ↦
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2.2) (by positivity))))
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hk) with ⟨hk_icc, hkT, _⟩
    rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkn⟩
    have hpot : a k / a n ≤ 2 * ((k : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := hpotter n k hkT hkn
    have hrpow : ((k : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one (Nat.cast_pos.mpr hn1)).mpr (Nat.cast_le.mpr hkn)) (by norm_num)
    have hak_le : a k ≤ 2 * a n := (div_le_iff₀ ha_pos).mp (by linarith)
    exact (hC_lt k (lt_of_le_of_ne hkn (Finset.mem_erase.mp hk).1) hk1).trans
      ((mul_le_mul_of_nonneg_left hak_le hC).trans_eq (by ring))
  change ∑ k ∈ Finset.Icc 1 n, P.real {ω | walkUndershoot ξ n ω = k} * E_M k ≤
    P.real {ω | walkUndershoot ξ n ω = n} * E_M n + _
  rw [show Finset.Icc 1 n = (S₁ ∪ S₂) ∪ S₃ by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂, S₃]
      refine ⟨fun hk ↦ ?_, fun h ↦ by rcases h with (h | h) | h <;> exact h.1⟩
      by_cases h1 : k < T₀
      · exact Or.inl (Or.inl ⟨hk, h1⟩)
      · exact if h2 : (k : ℝ) ≤ η * (n : ℝ) then Or.inl (Or.inr ⟨hk, not_lt.mp h1, h2⟩)
          else Or.inr ⟨hk, not_lt.mp h1, not_le.mp h2⟩,
    Finset.sum_union hd123, Finset.sum_union hd12]
  linarith

private lemma exists_integral_barrierJumpCount_le_const_mul {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    (hL : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P (ξ 0)))) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P ≤ C * ((n : ℝ) / truncTailSum P (ξ 0) n) := by
  let m := truncTailSum P (ξ 0); let a : ℕ → ℝ := fun n ↦ (n : ℝ) / m n
  let E_M : ℕ → ℝ := fun n ↦ ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P
  let E_N : ℕ → ℝ := fun n ↦ ∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P
  obtain ⟨T₀, _, hpotter⟩ := exists_potter_linear_bound (monotone_truncTailSum P (ξ 0))
    (fun _ hn ↦ one_le_truncTailSum hpos hn) hL
  have hN_lim := (Asymptotics.isEquivalent_iff_tendsto_one
    (eventually_nat_div_truncTailSum_ne_zero hpos)).mp
    (integral_walkExceedTime_isEquivalent_truncTailSum hmeas hindep hid hpos hL)
  rcases eventually_atTop.mp ((eventually_ge_atTop (max T₀ 1)).and
    (((tendsto_measureReal_walkUndershoot_gt_mul hmeas hindep hid hpos hL
      (by norm_num : (0 : ℝ) < 1 / 64)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
      ((hN_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
        ((tendsto_nat_div_truncTailSum_atTop hpos hL).eventually
          (eventually_ge_atTop (4 * (T₀ : ℝ))))))) with ⟨N₁, hN₁⟩
  let C : ℝ := max 16 (∑ k ∈ Finset.Icc 1 (N₁ + 1), (k : ℝ) * m k)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC_ge16 : 16 ≤ C := le_max_left _ _; refine ⟨C, hC_pos, fun n hn1 ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n ≤ N₁
    · have hm_pos : 0 < m n := truncTailSum_pos hpos hn1
      have hnm_le : (n : ℝ) * m n ≤ C :=
        (Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) * m k) (fun k hk ↦ mul_nonneg
          (Nat.cast_nonneg k)
          (zero_le_one.trans (one_le_truncTailSum hpos (Finset.mem_Icc.mp hk).1)))
          (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)).trans (le_max_right _ _)
      refine (integral_barrierJumpCount_le_nat hmeas hid hpos n).trans
        ((mul_div_assoc' C (n : ℝ) (m n)).symm ▸ (le_div_iff₀ hm_pos).mpr ?_)
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1; nlinarith
    · rcases hN₁ n (by omega) with ⟨hnT, hUn, hNn, htop_n⟩; change 4 * (T₀ : ℝ) ≤ a n at htop_n
      have ha_pos : 0 < a n := div_pos (Nat.cast_pos.mpr hn1) (truncTailSum_pos hpos hn1)
      have hEN_le : E_N n ≤ 2 * a n := ((div_lt_iff₀ ha_pos).mp hNn).le
      have hbd := sum_Icc_undershoot_le_of_lt_bound hmeas hid hpos hpotter hC_pos.le
        (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num : (1 / 64 : ℝ) < 1) hn1
        ((le_max_left _ _).trans hnT) ih
      rw [show ((1 / 64 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 8 by
        rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, show (64 : ℝ) = 8 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num), one_div]] at hbd
      have hP_n : P.real {ω | walkUndershoot ξ n ω = n} ≤ 1 / 8 :=
        (measureReal_walkUndershoot_eq_self_le_gt hmeas hn1 (by norm_num : (1 / 64 : ℝ) < 1)).trans
          hUn.le
      have hP_term : P.real {ω | walkUndershoot ξ n ω = n} * E_M n ≤ (1 / 8 : ℝ) * E_M n :=
        mul_le_mul_of_nonneg_right hP_n (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      have hU_term := mul_le_mul_of_nonneg_right hUn.le ha_pos.le
      have hdecomp := integral_barrierJumpCount_eq_integral_walkExceedTime_sub_one_add
        hmeas hindep hid hpos hn1
      change E_M n = (E_N n - 1) + _ at hdecomp; change E_M n ≤ C * a n; nlinarith

private lemma integral_barrierJumpCount_sub_walkExceedTime_isLittleO {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    (hL : Asymptotics.IsSlowlyVarying (stepSlowFun (truncTailSum P (ξ 0)))) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P - (∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P - 1)) /
        ((n : ℝ) / truncTailSum P (ξ 0) n)) atTop (𝓝 0) := by
  let m := truncTailSum P (ξ 0); let a : ℕ → ℝ := fun n ↦ (n : ℝ) / m n
  let E_M : ℕ → ℝ := fun n ↦ ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P
  let E_N : ℕ → ℝ := fun n ↦ ∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P
  have hE_M_decomp : ∀ n, 1 ≤ n →
      E_M n - (E_N n - 1) = ∑ k ∈ Finset.Icc 1 n, P.real {ω | walkUndershoot ξ n ω = k} * E_M k :=
    fun n hn ↦ by
      have h := integral_barrierJumpCount_eq_integral_walkExceedTime_sub_one_add
        hmeas hindep hid hpos hn
      change E_M n = (E_N n - 1) + _ at h; linarith
  obtain ⟨T₀, _, hpotter⟩ := exists_potter_linear_bound (monotone_truncTailSum P (ξ 0))
    (fun _ hn ↦ one_le_truncTailSum hpos hn) hL
  obtain ⟨C, hC_pos, hC_bd⟩ :=
    exists_integral_barrierJumpCount_le_const_mul hmeas hindep hid hpos hL
  refine tendsto_nhds_zero_of_nonneg ((eventually_ge_atTop 1).mono fun n hn ↦ by
    change 0 ≤ (E_M n - (E_N n - 1)) / a n; rw [hE_M_decomp n hn]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg n) (zero_le_one.trans (one_le_truncTailSum hpos hn))))
    fun ε hε ↦ ?_
  let η : ℝ := min ((ε / (8 * C)) ^ 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (sq_pos_of_pos (by positivity)) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη_sqrt : 2 * C * η ^ (1 / 2 : ℝ) ≤ ε / 4 := by
    have hle := (show ((ε / (8 * C)) ^ 2) ^ (1 / 2 : ℝ) = ε / (8 * C) by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]) ▸
      Real.rpow_le_rpow hη_pos.le (min_le_left _ _) (by norm_num)
    have heq : 2 * C * (ε / (8 * C)) = ε / 4 := by field_simp [hC_pos.ne']; ring
    nlinarith
  filter_upwards [eventually_ge_atTop (max T₀ 1),
    (tendsto_measureReal_walkUndershoot_gt_mul hmeas hindep hid hpos hL hη_pos).eventually
      (gt_mem_nhds (by positivity : 0 < ε / (8 * C))),
    (tendsto_nat_div_truncTailSum_atTop hpos hL).eventually
      (eventually_ge_atTop (4 * (T₀ : ℝ) / ε))] with n hnT hUn htop_n
  change 4 * (T₀ : ℝ) / ε ≤ a n at htop_n; have hn1 : 1 ≤ n := (le_max_right _ _).trans hnT
  have ha_pos : 0 < a n := div_pos (Nat.cast_pos.mpr hn1) (truncTailSum_pos hpos hn1)
  have hbd := sum_Icc_undershoot_le_of_lt_bound hmeas hid hpos hpotter hC_pos.le
    hη_pos hη_lt1 hn1 ((le_max_left _ _).trans hnT) (fun k _ hk1 ↦ hC_bd k hk1)
  have hP_n := measureReal_walkUndershoot_eq_self_le_gt (ξ := ξ) (P := P) hmeas hn1 hη_lt1
  have hU_mul : P.real {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)} * C * a n ≤
      (ε / 8) * a n := by
    have h1 : P.real {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)} * C ≤ ε / 8 := by
      have := mul_le_mul_of_nonneg_right hUn.le hC_pos.le
      have heq : (ε / (8 * C)) * C = ε / 8 := by field_simp [hC_pos.ne']
      linarith
    exact (mul_assoc _ C (a n)).symm ▸ mul_le_mul_of_nonneg_right h1 ha_pos.le
  have hP_term := mul_le_mul hP_n (hC_bd n hn1)
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _) measureReal_nonneg
  have hT₀_le : (T₀ : ℝ) ≤ (ε / 4) * a n := by have := (div_le_iff₀ hε).mp htop_n; linarith
  change (E_M n - (E_N n - 1)) / a n < ε; rw [hE_M_decomp n hn1, div_lt_iff₀ ha_pos]
  have heq2 : (2 * C * P.real {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)}) * a n =
      2 * (P.real {ω | η * (n : ℝ) < (walkUndershoot ξ n ω : ℝ)} * C * a n) := by ring
  nlinarith

/-- **Mean asymptotics for `barrierJumpCount`**: for i.i.d. positive steps `ξ` whose truncated
mean sequence `n ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}` is asymptotically equivalent
to a slowly varying function `ℓ`, `E[barrierJumpCount ξ n] ~ n / ℓ(n)` as `n → ∞`. -/
theorem integral_barrierJumpCount_isEquivalent {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) :
    (fun n : ℕ ↦ ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / ℓ (n : ℝ)) := by
  let m := truncTailSum P (ξ 0); have hL := isSlowlyVarying_truncTailSum hpos hℓ hm
  have ha_ne := eventually_nat_div_truncTailSum_ne_zero hpos
  refine (Asymptotics.isEquivalent_iff_tendsto_one ha_ne |>.mpr ?_).trans
    ((Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).div hm)
  have hsum := ((integral_barrierJumpCount_sub_walkExceedTime_isLittleO hmeas hindep hid hpos
    hL).add ((Asymptotics.isEquivalent_iff_tendsto_one ha_ne).mp
      (integral_walkExceedTime_isEquivalent_truncTailSum hmeas hindep hid hpos hL))).sub
    (tendsto_const_nhds.div_atTop (tendsto_nat_div_truncTailSum_atTop hpos hL) :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) / m n)) atTop (𝓝 0))
  rw [zero_add, sub_zero] at hsum
  exact hsum.congr' (ha_ne.mono fun n hne ↦ by
    change (∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P - (∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P - 1)) /
        ((n : ℝ) / m n) + (∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P) / ((n : ℝ) / m n) -
        1 / ((n : ℝ) / m n) = (∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P) / ((n : ℝ) / m n)
    field_simp [hne]; ring)

/-- **Weak law of large numbers (tail probability form) for `barrierJumpCount`**: for every
`ε > 0`, `P(|barrierJumpCount ξ n / E[barrierJumpCount ξ n] - 1| ≥ ε) → 0` as `n → ∞`. -/
theorem tendsto_measureReal_abs_barrierJumpCount_div_integral_sub_one {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(barrierJumpCount ξ n ω : ℝ) / (∫ ω', (barrierJumpCount ξ n ω' : ℝ) ∂P) - 1|})
      atTop (𝓝 0) := by
  let m := truncTailSum P (ξ 0); have hL := isSlowlyVarying_truncTailSum hpos hℓ hm
  let μM : ℕ → ℝ := fun n ↦ ∫ ω', (barrierJumpCount ξ n ω' : ℝ) ∂P
  let μN : ℕ → ℝ := fun n ↦ ∫ ω', (walkExceedTime ξ n ω' : ℝ) ∂P
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / m n
  have hM_equiv : μM ~[atTop] a :=
    (integral_barrierJumpCount_isEquivalent hmeas hindep hid hpos hℓ hm).trans
      ((Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).div hm.symm)
  have hM_rat : Tendsto (fun n : ℕ ↦ μM n / a n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (eventually_nat_div_truncTailSum_ne_zero hpos)).mp hM_equiv
  have hMN_rat : Tendsto (fun n : ℕ ↦ μN n / μM n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      ((hM_rat.eventually (lt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1) |>.mono
        fun n ⟨hr, hn⟩ ↦ ((div_pos_iff_of_pos_right
          (div_pos (Nat.cast_pos.mpr hn) (truncTailSum_pos hpos hn))).mp hr).ne')).mp
      ((integral_walkExceedTime_isEquivalent_truncTailSum hmeas hindep hid hpos hL).trans
        hM_equiv.symm)
  have hsum_lim : Tendsto (fun n : ℕ ↦
      P.real {ω | ε / 4 ≤ |(walkExceedTime ξ n ω : ℝ) / μN n - 1|} +
        (6 / ε) * ((μM n - (μN n - 1)) / a n)) atTop (𝓝 0) := by
    simpa using (tendsto_measureReal_abs_walkExceedTime_div_integral_sub_one
      hmeas hindep hid hpos hℓ hm (by positivity : 0 < ε / 4)).add
      ((integral_barrierJumpCount_sub_walkExceedTime_isLittleO hmeas hindep hid hpos hL).const_mul
        (6 / ε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,
    hMN_rat.eventually (Metric.ball_mem_nhds (1 : ℝ) (lt_min (by positivity) (by norm_num) :
      0 < min (ε / 8) (1 / 2))),
    hM_rat.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    (tendsto_nat_div_truncTailSum_atTop hpos hL).eventually (eventually_ge_atTop (12 / ε))]
    with n hn hMN hM hbig
  change 12 / ε ≤ a n at hbig
  have ha_pos : 0 < a n := div_pos (Nat.cast_pos.mpr hn) (truncTailSum_pos hpos hn)
  have hμM_ge : (1 / 2 : ℝ) * a n < μM n := (lt_div_iff₀ ha_pos).mp hM
  have hμM_pos : 0 < μM n := (mul_pos (by norm_num) ha_pos).trans hμM_ge
  have hMN_abs : |μN n / μM n - 1| < min (ε / 8) (1 / 2) := by simpa [Real.dist_eq] using hMN
  have hMN_lt1 := hMN_abs.trans_le (min_le_left _ _)
  have hMN_lt2 := hMN_abs.trans_le (min_le_right _ _)
  have hμN_pos : 0 < μN n :=
    (div_pos_iff_of_pos_right hμM_pos).mp (by linarith [(abs_lt.mp hMN_lt2).1])
  have hMN_le : μN n / μM n ≤ 3 / 2 := by linarith [(abs_lt.mp hMN_lt2).2]
  have h1_div_μM : 1 / μM n ≤ ε / 6 := by
    have h6 : 6 / ε ≤ μM n := by have : 6 / ε = (1 / 2 : ℝ) * (12 / ε) := by { ring }; linarith
    rw [div_le_div_iff₀ hμM_pos (by norm_num : (0 : ℝ) < 6)]
    have := (div_le_iff₀ hε).mp h6; linarith
  let Z : Ω → ℝ := fun ω ↦ (barrierJumpCount ξ n ω : ℝ) - ((walkExceedTime ξ n ω : ℝ) - 1)
  have hZ_nonneg : 0 ≤ᵐ[P] Z := (ae_forall_one_le hid hpos).mono fun ω hω ↦ by
    have := barrierJumpCount_eq_walkExceedTime_sub_one_add hω hn (ξ := ξ) (ω := ω)
    have hcast : ((walkExceedTime ξ n ω - 1 : ℕ) : ℝ) ≤ (barrierJumpCount ξ n ω : ℝ) :=
      Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub (walkExceedTime_pos hω hn), Nat.cast_one] at hcast
    change (0 : ℝ) ≤ (barrierJumpCount ξ n ω : ℝ) - ((walkExceedTime ξ n ω : ℝ) - 1); linarith
  have hsub_int : Integrable (fun ω ↦ (walkExceedTime ξ n ω : ℝ) - 1) P :=
    (integrable_walkExceedTime hmeas hid hpos n).sub (integrable_const 1)
  have hZ_mean : ∫ ω, Z ω ∂P = μM n - (μN n - 1) := by
    change ∫ ω, ((barrierJumpCount ξ n ω : ℝ) - ((walkExceedTime ξ n ω : ℝ) - 1)) ∂P =
      μM n - (μN n - 1)
    rw [integral_sub (integrable_barrierJumpCount hmeas hid hpos n) hsub_int,
      integral_sub (integrable_walkExceedTime hmeas hid hpos n) (integrable_const 1),
      integral_const, probReal_univ, one_smul]
  have hae_sub : {ω | ε ≤ |(barrierJumpCount ξ n ω : ℝ) / μM n - 1|} ≤ᵐ[P]
      {ω | ε / 4 ≤ |(walkExceedTime ξ n ω : ℝ) / μN n - 1|} ∪ {ω | (ε / 3) * μM n ≤ Z ω} :=
    hZ_nonneg.mono fun ω hZ0 hε_bd ↦ by
      change 0 ≤ Z ω at hZ0; by_contra hnot
      have hN_small : |(walkExceedTime ξ n ω : ℝ) / μN n - 1| < ε / 4 :=
        not_le.mp fun h ↦ hnot (Or.inl h)
      have h1 : |Z ω / μM n| < ε / 3 := by
        rw [abs_of_nonneg (div_nonneg hZ0 hμM_pos.le), div_lt_iff₀ hμM_pos]
        exact not_le.mp fun h ↦ hnot (Or.inr h)
      have h2 : |1 / μM n| ≤ ε / 6 := by
        rw [abs_of_nonneg (div_nonneg zero_le_one hμM_pos.le)]; exact h1_div_μM
      have h3 : |((walkExceedTime ξ n ω : ℝ) / μN n - 1) * (μN n / μM n)| < (3 / 8) * ε := by
        rw [abs_mul, abs_of_pos (div_pos hμN_pos hμM_pos)]
        have : 0 < μN n / μM n := div_pos hμN_pos hμM_pos
        have : 0 ≤ |(walkExceedTime ξ n ω : ℝ) / μN n - 1| := abs_nonneg _; nlinarith
      refine (lt_of_le_of_lt ?_ (show |Z ω / μM n| + |1 / μM n| +
        |((walkExceedTime ξ n ω : ℝ) / μN n - 1) * (μN n / μM n)| +
        |μN n / μM n - 1| < ε by linarith)).not_ge hε_bd
      rw [show (barrierJumpCount ξ n ω : ℝ) / μM n - 1 = Z ω / μM n - 1 / μM n +
        ((walkExceedTime ξ n ω : ℝ) / μN n - 1) * (μN n / μM n) + (μN n / μM n - 1) by
          dsimp only [Z]; field_simp [hμM_pos.ne', hμN_pos.ne']; ring]
      have ht1 := abs_add_le
        (Z ω / μM n - 1 / μM n + ((walkExceedTime ξ n ω : ℝ) / μN n - 1) * (μN n / μM n))
        (μN n / μM n - 1)
      have ht2 := abs_add_le (Z ω / μM n - 1 / μM n)
        (((walkExceedTime ξ n ω : ℝ) / μN n - 1) * (μN n / μM n))
      have ht3 := abs_sub (Z ω / μM n) (1 / μM n); linarith
  have hP_Z : P.real {ω | (ε / 3) * μM n ≤ Z ω} ≤ (6 / ε) * ((μM n - (μN n - 1)) / a n) := by
    have hmk := (le_div_iff₀' (by positivity : 0 < (ε / 3) * μM n)).mpr
      (mul_meas_ge_le_integral_of_nonneg hZ_nonneg
        ((integrable_barrierJumpCount hmeas hid hpos n).sub hsub_int) ((ε / 3) * μM n))
    rw [hZ_mean] at hmk
    exact hmk.trans <| (div_le_div_of_nonneg_left (hZ_mean ▸ integral_nonneg_of_ae hZ_nonneg)
      (by positivity) (by nlinarith : (ε / 6) * a n ≤ (ε / 3) * μM n)).trans_eq
      (by field_simp [hε.ne', ha_pos.ne'])
  exact ((measureReal_mono_ae_local hae_sub).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl hP_Z)

/-- **Weak law of large numbers (convergence in measure) for `barrierJumpCount`**:
`barrierJumpCount ξ n / E[barrierJumpCount ξ n] → 1` in probability (`TendstoInMeasure`). -/
theorem tendstoInMeasure_barrierJumpCount_div_integral {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (barrierJumpCount ξ n ω : ℝ) / ∫ ω', (barrierJumpCount ξ n ω' : ℝ) ∂P)
      atTop (fun _ ↦ (1 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  exact fun _ hε ↦ by simpa [Real.norm_eq_abs] using
    tendsto_measureReal_abs_barrierJumpCount_div_integral_sub_one hmeas hindep hid hpos hℓ hm hε

end BarrierJumpAsymptotics

/-! ### 6. Concrete Joint Inhabitation and Sharpness Witnesses -/

section ConcreteWitnesses

private lemma truncTailSum_const_two_eq (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (Measure.dirac () : Measure Unit).real
      {ω : Unit | j ≤ (fun (_ : ℕ) (_ : Unit) ↦ 2) 0 ω} = 2 := by
  rw [show Finset.Icc 1 n = ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 n by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega),
    Finset.sum_pair (by decide), show {ω : Unit | 1 ≤ 2} = Set.univ by ext; simp,
    show {ω : Unit | 2 ≤ 2} = Set.univ by ext; simp, probReal_univ,
    Finset.sum_eq_zero fun j hj ↦ by
      have := (Finset.mem_Icc.mp hj).1
      rw [show {ω : Unit | j ≤ 2} = ∅ by ext; simp; omega, measureReal_empty]]
  norm_num

/-- **Joint inhabitation witness**: on `(Unit, Measure.dirac ())` with deterministic step size
`ξ ≡ 2` and `ℓ ≡ 2`, all hypotheses of the slowly-varying-mean theorems hold simultaneously,
`E[barrierJumpCount ξ n] = ⌊(n - 1) / 2⌋`, and `E[barrierJumpCount ξ n] ~ n / 2`. -/
theorem exists_barrierJumpCount_slowlyVarying_const_two_witness :
    let P : Measure Unit := Measure.dirac (); let ξ : ℕ → Unit → ℕ := fun _ _ ↦ 2
    let ℓ : ℝ → ℝ := fun _ ↦ 2
    IsProbabilityMeasure P ∧ (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ P ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧ (∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) ∧ Asymptotics.IsSlowlyVarying ℓ ∧
      ((fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
        (fun n : ℕ ↦ ℓ (n : ℝ))) ∧
      (∀ n, ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P = (((n - 1) / 2 : ℕ) : ℝ)) ∧
      ((fun n : ℕ ↦ ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) / ℓ (n : ℝ))) := by
  intro P ξ ℓ
  rcases exists_iid_barrierWalk_const_two_witness with ⟨hprob, hmeas, hindep, hid, hpos, hM, _⟩
  have hℓ : Asymptotics.IsSlowlyVarying ℓ := Asymptotics.isSlowlyVarying_const two_pos
  have hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ)) :=
    (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ ℓ (n : ℝ))).congr_left
      ((eventually_ge_atTop 2).mono fun n hn ↦ (truncTailSum_const_two_eq n hn).symm)
  exact ⟨hprob, hmeas, hindep, hid, hpos, hℓ, hm, fun n ↦ by dsimp only [P, ξ]; simp [hM n],
    integral_barrierJumpCount_isEquivalent hmeas hindep hid hpos hℓ hm⟩

/-- **Sharpness witness for the truncated-mean equivalence hypothesis**: on
`(Unit, Measure.dirac ())` with `ξ ≡ 2` and `ℓ ≡ 1`, every hypothesis except `m ~ ℓ` holds, yet
`E[barrierJumpCount ξ n]` is not asymptotically equivalent to `n / ℓ(n) = n`. -/
theorem not_integral_barrierJumpCount_isEquivalent_without_tail_equiv_witness :
    let P : Measure Unit := Measure.dirac (); let ξ : ℕ → Unit → ℕ := fun _ _ ↦ 2
    let ℓ : ℝ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧ (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ P ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧ (∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) ∧ Asymptotics.IsSlowlyVarying ℓ ∧
      ¬ ((fun n : ℕ ↦ ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) / ℓ (n : ℝ))) := by
  intro P ξ ℓ
  rcases exists_iid_barrierWalk_const_two_witness with ⟨hprob, hmeas, hindep, hid, hpos, _, _⟩
  refine ⟨hprob, hmeas, hindep, hid, hpos, Asymptotics.isSlowlyVarying_const zero_lt_one,
    fun heqv ↦ ?_⟩
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_ge_atTop 1).mono fun n hn ↦ by positivity)).mp
      (heqv.symm.trans exists_barrierJumpCount_slowlyVarying_const_two_witness.2.2.2.2.2.2.2.2 :
        (fun n : ℕ ↦ (n : ℝ) / 1) ~[atTop] (fun n : ℕ ↦ (n : ℝ) / 2))).congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      change ((n : ℝ) / 1) / ((n : ℝ) / 2) = (2 : ℝ)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn0])
  exact absurd (tendsto_nhds_unique hlim tendsto_const_nhds) (by norm_num)

/-- **Sharpness witness for positivity**: on `(Unit, Measure.dirac ())` with `ξ ≡ 0` and `ℓ ≡ 1`,
`IsProbabilityMeasure`, `Measurable`, `iIndepFun`, `IdentDistrib`, and `IsSlowlyVarying ℓ` hold,
yet `E[barrierJumpCount ξ n] = 0` is not asymptotically equivalent to `n / ℓ(n) = n`. -/
theorem not_integral_barrierJumpCount_isEquivalent_const_zero_witness :
    let P : Measure Unit := Measure.dirac (); let ξ : ℕ → Unit → ℕ := fun _ _ ↦ 0
    let ℓ : ℝ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧ (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ P ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧ Asymptotics.IsSlowlyVarying ℓ ∧
      ¬ ((fun n : ℕ ↦ ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) / ℓ (n : ℝ))) := by
  intro P ξ ℓ
  rcases not_summable_renewalWeight_const_zero_witness with ⟨hprob, hmeas, hindep, hid, _⟩
  refine ⟨hprob, hmeas, hindep, hid, Asymptotics.isSlowlyVarying_const zero_lt_one, fun heqv ↦ ?_⟩
  have hzero : ∀ n : ℕ, ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P = 0 := fun n ↦ by
    have hcnt : barrierJumpCount ξ n () = 0 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [barrierJumpCount_zero]
      · have hbw : ∀ i, barrierWalk ξ n i () = 0 := fun i ↦ by
          induction i with | zero => simp | succ i ih => simp [ξ, ih]
        rw [barrierJumpCount_eq_ncard, show {i : ℕ | barrierWalk ξ n i () + ξ i () < n} =
          Set.univ by ext i; simp [hbw i, ξ, Nat.pos_of_ne_zero hn], Set.infinite_univ.ncard]
    simp [P, hcnt]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds
    (((Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_ge_atTop 1).mono fun _ _ ↦ by positivity)).mp heqv).congr fun n ↦ by
        change (∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P) / ((n : ℝ) / 1) = (0 : ℝ); simp [hzero n]))

end ConcreteWitnesses

end ProbabilityTheory
