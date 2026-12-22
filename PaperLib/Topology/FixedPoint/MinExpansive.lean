module

public import PaperLib.Topology.FixedPoint.ExpansiveBase

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Min-Type $(\varphi, \eta)$-Expansive Fixed-Point Theorems and Counterexample

This module establishes min-type $(\varphi, \eta)$-expansive fixed-point theorems under either a
lower polynomial growth bound near $0^+$ or compactness of the underlying metric space, together
with an explicit fixed-point-free complete metric counterexample on a closed discrete subspace of
$\mathbb{R}$ showing that the min-type fixed-point conclusion fails without growth or compactness
assumptions.

## Main declarations

- `exists_fixedPt_of_min_phi_expansive_growth`: min-type $(\varphi, \eta)$-expansive fixed-point
  theorem on a nonempty complete metric space under a lower polynomial growth bound
  $c t^r \le \varphi(t) - 1$ near $0^+$.
- `exists_fixedPt_of_min_phi_expansive_compact`: min-type $(\varphi, \eta)$-expansive fixed-point
  theorem on a nonempty compact metric space without growth assumptions.
- `minPhiExpansiveCounterexampleSeq`, `minPhiExpansiveCounterexampleSet`,
  `minPhiExpansiveCounterexampleMap`, `minPhiExpansiveCounterexamplePhi`: explicit bi-infinite
  closed discrete non-compact subspace of $\mathbb{R}$, continuous surjective fixed-point-free
  left-shift map, and strictly increasing control function $\varphi$ satisfying
  $\varphi(t) \to 1$ as $t \to 0^+$ while failing `IsJleliSametTheta` and every lower polynomial
  growth bound near $0^+$.
- `strictMonoOn_minPhiExpansiveCounterexamplePhi`, `tendsto_one_minPhiExpansiveCounterexamplePhi`,
  `not_lower_poly_bound_minPhiExpansiveCounterexamplePhi`,
  `not_isJleliSametTheta_minPhiExpansiveCounterexamplePhi`,
  `not_compactSpace_minPhiExpansiveCounterexampleSet`, `exists_min_phi_expansive_fixedPt_free`:
  verified properties of the counterexample and existential fixed-point-free witness.

## References

* Ovidiu Popescu, Cristina Maria Pacurar, *Some remarks on expansive mappings in metric spaces*,
  arXiv:2307.04524 (2023) (source licensed under CC BY 4.0).
-/

section MinPhiExpansiveTheorems

open Set Filter Function
open scoped Topology

private lemma min_phi_expansive_step_tendsto_zero {X : Type*} [MetricSpace X]
    {φ : ℝ → ℝ} {η : ℝ} {U : X → X}
    (hφ_gt : ∀ t > 0, 1 < φ t) (hφ_mono : MonotoneOn φ (Ioi 0)) (hη : 1 < η)
    (hmin : ∀ x z : X, U x ≠ x → U z ≠ z → U x ≠ U z →
      0 < min (dist x z) (min (dist x (U x)) (dist z (U z))) →
      (φ (min (dist x z) (min (dist x (U x)) (dist z (U z))))) ^ η ≤ φ (dist (U x) (U z)))
    (Ustar : X → X) (hinv : ∀ x, U (Ustar x) = x) (x₀ : X) (hnofix : ∀ w : X, U w ≠ w) :
    let d : ℕ → ℝ := fun n ↦ dist (Ustar^[n] x₀) (Ustar^[n + 1] x₀)
    (∀ n, 0 < d n) ∧ (∀ n, (φ (d (n + 1))) ^ η ≤ φ (d n)) ∧ Tendsto d atTop (nhds 0) := by
  let x : ℕ → X := fun n ↦ Ustar^[n] x₀
  let d : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
  have hUx : ∀ n, U (x (n + 1)) = x n := fun n ↦ by
    simp only [x, iterate_succ_apply']; exact hinv (Ustar^[n] x₀)
  have hd_pos : ∀ n, 0 < d n := fun n ↦ dist_pos.mpr fun h ↦
    hnofix (x (n + 1)) (by rw [hUx n, h])
  have hstep : ∀ n, (φ (d (n + 1))) ^ η ≤ φ (d n) := fun n ↦ by
    have hU_ne : U (x (n + 1)) ≠ U (x (n + 2)) := by
      rw [hUx n, hUx (n + 1)]; exact dist_pos.mp (hd_pos n)
    have hm_val : min (dist (x (n + 1)) (x (n + 2)))
        (min (dist (x (n + 1)) (U (x (n + 1)))) (dist (x (n + 2)) (U (x (n + 2))))) =
        min (d (n + 1)) (d n) := by
      have h1 : dist (x (n + 1)) (U (x (n + 1))) = d n := by rw [hUx n, dist_comm]
      have h2 : dist (x (n + 2)) (U (x (n + 2))) = d (n + 1) := by rw [hUx (n + 1), dist_comm]
      rw [h1, h2]
      change min (d (n + 1)) (min (d n) (d (n + 1))) = min (d (n + 1)) (d n)
      rw [min_comm (d n) (d (n + 1)), ← min_assoc, min_self]
    have hm_pos : 0 < min (dist (x (n + 1)) (x (n + 2)))
        (min (dist (x (n + 1)) (U (x (n + 1)))) (dist (x (n + 2)) (U (x (n + 2))))) := by
      rw [hm_val]; exact lt_min (hd_pos (n + 1)) (hd_pos n)
    have hineq := hmin (x (n + 1)) (x (n + 2)) (hnofix _) (hnofix _) hU_ne hm_pos
    rw [hm_val, hUx n, hUx (n + 1)] at hineq
    have hlt_step : d (n + 1) < d n := by
      by_contra hle; push Not at hle; rw [min_eq_right hle] at hineq
      have hpow : φ (d n) < (φ (d n)) ^ η := by
        simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (hφ_gt _ (hd_pos n)) hη
      linarith
    rwa [min_eq_left hlt_step.le] at hineq
  exact ⟨hd_pos, hstep, (tendsto_zero_of_strictAnti_rpow_le hφ_gt hφ_mono hη hd_pos hstep).2⟩

/-- **Min-Type $(\varphi, \eta)$-Expansive Fixed-Point Theorem (Growth Case)**: on a nonempty
complete metric space, a continuous surjective mapping satisfying the min-type
$(\varphi, \eta)$-expansive inequality together with a lower polynomial growth bound
$c t^r \le \varphi(t) - 1$ near $0^+$ ($r, c, \delta > 0$) admits a fixed point. -/
public theorem exists_fixedPt_of_min_phi_expansive_growth {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {φ : ℝ → ℝ} {η : ℝ} {U : X → X}
    (hφ_gt : ∀ t > 0, 1 < φ t) (hφ_mono : MonotoneOn φ (Ioi 0)) (hη : 1 < η)
    (hgrowth : ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ t ∈ Ioo (0 : ℝ) δ, c * t ^ r ≤ φ t - 1)
    (hcont : Continuous U) (hsurj : Surjective U)
    (hmin : ∀ x z : X, U x ≠ x → U z ≠ z → U x ≠ U z →
      0 < min (dist x z) (min (dist x (U x)) (dist z (U z))) →
      (φ (min (dist x z) (min (dist x (U x)) (dist z (U z))))) ^ η ≤ φ (dist (U x) (U z))) :
    ∃ p : X, IsFixedPt U p := by
  by_contra hnofix
  push Not at hnofix
  obtain ⟨Ustar, hinv⟩ := surjective_iff_hasRightInverse.mp hsurj
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let x : ℕ → X := fun n ↦ Ustar^[n] x₀
  let d : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
  have hUx : ∀ n, U (x (n + 1)) = x n := fun n ↦ by
    simp only [x, iterate_succ_apply']; exact hinv (Ustar^[n] x₀)
  obtain ⟨hd_pos, hstep, hd_tend⟩ :=
    min_phi_expansive_step_tendsto_zero hφ_gt hφ_mono hη hmin Ustar hinv x₀ hnofix
  let α : ℝ := 1 / η
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := (div_lt_one (lt_trans zero_lt_one hη)).mpr hη
  have hφ_pow : ∀ k : ℕ, φ (d k) ≤ (φ (d 0)) ^ (α ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hpos_m : 0 < φ (d (m + 1)) := lt_trans zero_lt_one (hφ_gt _ (hd_pos (m + 1)))
      have h1 : φ (d (m + 1)) ≤ (φ (d m)) ^ α := by
        have hr := Real.rpow_le_rpow (by positivity) (hstep m) hα_pos.le
        rwa [← Real.rpow_mul hpos_m.le, mul_one_div_cancel (by linarith), Real.rpow_one] at hr
      have h2 : (φ (d m)) ^ α ≤ ((φ (d 0)) ^ (α ^ m)) ^ α :=
        Real.rpow_le_rpow (lt_trans zero_lt_one (hφ_gt _ (hd_pos m))).le ih hα_pos.le
      rw [← Real.rpow_mul (lt_trans zero_lt_one (hφ_gt _ (hd_pos 0))).le, ← pow_succ] at h2
      exact h1.trans h2
  obtain ⟨r, hr, c, hc, δ, hδ, hgr⟩ := hgrowth
  let L₀ : ℝ := Real.log (φ (d 0))
  have hL₀ : 0 < L₀ := Real.log_pos (hφ_gt _ (hd_pos 0))
  have hα_tend : Tendsto (fun k : ℕ ↦ α ^ k * L₀) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt).mul_const L₀
  have hev_small : ∀ᶠ k in atTop, α ^ k * L₀ ≤ 1 / 2 :=
    hα_tend.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hd_tend.eventually (gt_mem_nhds hδ)).and hev_small)
  let β : ℝ := α ^ (1 / r)
  have hgeom : Summable (fun k : ℕ ↦ (2 * L₀ / c) ^ (1 / r) * β ^ k) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hα_pos.le _)
      (Real.rpow_lt_one hα_pos.le hα_lt (by positivity))).mul_left _
  have hsum_d : Summable d := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun k ↦ (hd_pos (k + N)).le) (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr hgeom)
    obtain ⟨hk_del, hk_u⟩ := hN (k + N) (Nat.le_add_left N k)
    let u : ℝ := α ^ (k + N) * L₀
    have hu_nn : 0 ≤ u := mul_nonneg (pow_nonneg hα_pos.le _) hL₀.le
    have h1u : 0 < 1 - u := by linarith
    have hexp_neg : 1 - u ≤ Real.exp (-u) := by
      have h := Real.add_one_le_exp (-u)
      linarith
    have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos u) h1u, ← Real.exp_neg]; exact hexp_neg
    have hexp_sub : Real.exp u - 1 ≤ 2 * u := by
      have hdiv : (1 - u)⁻¹ - 1 = u / (1 - u) := by
        have hne : 1 - u ≠ 0 := h1u.ne'
        field_simp; ring
      have hfrac : u / (1 - u) ≤ 2 * u := (div_le_iff₀ h1u).mpr (by nlinarith)
      linarith
    have hphi_exp : (φ (d 0)) ^ (α ^ (k + N)) = Real.exp u := by
      rw [Real.rpow_def_of_pos (lt_trans zero_lt_one (hφ_gt _ (hd_pos 0))), mul_comm]
    have hgr_k : c * (d (k + N)) ^ r ≤ φ (d (k + N)) - 1 := hgr _ ⟨hd_pos (k + N), hk_del⟩
    have hpow_le : (d (k + N)) ^ r ≤ (2 * L₀ / c) * α ^ (k + N) := by
      have h1 : c * (d (k + N)) ^ r ≤ 2 * u := by linarith [hφ_pow (k + N)]
      have h2 : c * (d (k + N)) ^ r ≤ c * ((2 * L₀ / c) * α ^ (k + N)) := by
        calc c * (d (k + N)) ^ r ≤ 2 * (α ^ (k + N) * L₀) := h1
          _ = c * ((2 * L₀ / c) * α ^ (k + N)) := by field_simp [hc.ne']
      exact le_of_mul_le_mul_left h2 hc
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hd_pos (k + N)).le r) hpow_le
      (by positivity : 0 ≤ 1 / r)
    rwa [← Real.rpow_mul (hd_pos (k + N)).le, mul_one_div_cancel hr.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (pow_nonneg hα_pos.le _), ← Real.rpow_natCast α (k + N),
      ← Real.rpow_mul hα_pos.le, mul_comm ((k + N : ℕ) : ℝ) (1 / r),
      Real.rpow_mul hα_pos.le, Real.rpow_natCast] at hrpow
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_d)
  have hU_tend : Tendsto (fun n ↦ U (x (n + 1))) atTop (nhds (U p)) :=
    (hcont.tendsto p).comp ((tendsto_add_atTop_iff_nat 1).mpr hp)
  have hU_tend' : Tendsto (fun n ↦ U (x (n + 1))) atTop (nhds p) := by
    simpa only [hUx] using hp
  exact hnofix p (tendsto_nhds_unique hU_tend hU_tend')

/-- **Min-Type $(\varphi, \eta)$-Expansive Fixed-Point Theorem (Compact Case)**: on a nonempty
compact metric space, a continuous surjective mapping satisfying the min-type
$(\varphi, \eta)$-expansive inequality admits a fixed point without any growth bound on $\varphi$.
-/
public theorem exists_fixedPt_of_min_phi_expansive_compact {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {φ : ℝ → ℝ} {η : ℝ} {U : X → X}
    (hφ_gt : ∀ t > 0, 1 < φ t) (hφ_mono : MonotoneOn φ (Ioi 0)) (hη : 1 < η)
    (hcont : Continuous U) (hsurj : Surjective U)
    (hmin : ∀ x z : X, U x ≠ x → U z ≠ z → U x ≠ U z →
      0 < min (dist x z) (min (dist x (U x)) (dist z (U z))) →
      (φ (min (dist x z) (min (dist x (U x)) (dist z (U z))))) ^ η ≤ φ (dist (U x) (U z))) :
    ∃ p : X, IsFixedPt U p := by
  by_contra hnofix
  push Not at hnofix
  obtain ⟨Ustar, hinv⟩ := surjective_iff_hasRightInverse.mp hsurj
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let x : ℕ → X := fun n ↦ Ustar^[n] x₀
  have hUx : ∀ n, U (x (n + 1)) = x n := fun n ↦ by
    simp only [x, iterate_succ_apply']; exact hinv (Ustar^[n] x₀)
  obtain ⟨_, _, hd_tend⟩ :=
    min_phi_expansive_step_tendsto_zero hφ_gt hφ_mono hη hmin Ustar hinv x₀ hnofix
  obtain ⟨p, ψ, hψ_mono, hp_tend⟩ := CompactSpace.tendsto_subseq x
  have hd_sub : Tendsto (fun k ↦ dist (x (ψ k)) (x (ψ k + 1))) atTop (nhds 0) :=
    hd_tend.comp hψ_mono.tendsto_atTop
  have hp_succ : Tendsto (fun k ↦ x (ψ k + 1)) atTop (nhds p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (by simpa only [add_zero] using hd_sub.add (tendsto_iff_dist_tendsto_zero.mp hp_tend))
    rw [dist_comm (x (ψ k)) (x (ψ k + 1))] at *; exact dist_triangle _ _ _
  have hU_tend : Tendsto (fun k ↦ U (x (ψ k + 1))) atTop (nhds (U p)) :=
    (hcont.tendsto p).comp hp_succ
  have hU_tend' : Tendsto (fun k ↦ U (x (ψ k + 1))) atTop (nhds p) := by
    simpa only [Function.comp_def, hUx] using hp_tend
  exact hnofix p (tendsto_nhds_unique hU_tend hU_tend')

end MinPhiExpansiveTheorems

section MinPhiExpansiveCounterexample

open Set Filter Function

/-- Bi-infinite real sequence for the min-type $(\varphi, \eta)$-expansive counterexample:
$a_n = \sum_{i=0}^{n-1} \frac{1}{i+2}$ for $n \ge 0$ and $a_{-m} = -\frac{m(m+1)}{2}$ for $m > 0$.
-/
@[expose] public noncomputable def minPhiExpansiveCounterexampleSeq (k : ℤ) : ℝ :=
  if 0 ≤ k then ∑ i ∈ Finset.range k.toNat, (1 : ℝ) / ((i : ℝ) + 2)
  else -((((-k).toNat : ℝ) * (((-k).toNat : ℝ) + 1)) / 2)

/-- Unfolding identity for `minPhiExpansiveCounterexampleSeq`. -/
public lemma minPhiExpansiveCounterexampleSeq_def :
    minPhiExpansiveCounterexampleSeq = fun k : ℤ ↦
      if 0 ≤ k then ∑ i ∈ Finset.range k.toNat, (1 : ℝ) / ((i : ℝ) + 2)
      else -((((-k).toNat : ℝ) * (((-k).toNat : ℝ) + 1)) / 2) := rfl

private lemma minPhiExpansiveCounterexampleSeq_nat (n : ℕ) :
    minPhiExpansiveCounterexampleSeq (n : ℤ) =
      ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 2) := by
  simp [minPhiExpansiveCounterexampleSeq]

private lemma minPhiExpansiveCounterexampleSeq_neg_succ (m : ℕ) :
    minPhiExpansiveCounterexampleSeq (-(m + 1 : ℤ)) =
      -((((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) / 2) := by
  have hneg : ¬ (0 : ℤ) ≤ -(m + 1 : ℤ) := by omega
  have hto : (-(-(m + 1 : ℤ))).toNat = m + 1 := by omega
  rw [minPhiExpansiveCounterexampleSeq, ite_eq_right_iff.mpr fun h ↦ absurd h hneg, hto]

private noncomputable def counterexampleGap (k : ℤ) : ℝ :=
  if 0 < k then 1 / ((k : ℝ) + 1) else 1 + (-k : ℝ)

private lemma counterexampleGap_pos (k : ℤ) : 0 < counterexampleGap k := by
  unfold counterexampleGap
  split_ifs with hk
  · exact one_div_pos.mpr (by exact_mod_cast (by omega : (0 : ℤ) < k + 1))
  · have hnn : (0 : ℝ) ≤ (-k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ -k)
    linarith

private lemma counterexampleGap_antitone : Antitone counterexampleGap := by
  refine antitone_int_of_succ_le fun k ↦ ?_
  unfold counterexampleGap
  split_ifs with h1 h2 h2
  · exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : (0 : ℤ) < k + 1))
      (by push_cast; linarith)
  · have hk0 : k = 0 := by omega
    subst hk0; norm_num
  · exfalso; omega
  · push_cast; linarith

private lemma minPhiExpansiveCounterexampleSeq_step (k : ℤ) :
    minPhiExpansiveCounterexampleSeq k - minPhiExpansiveCounterexampleSeq (k - 1) =
      counterexampleGap k := by
  rcases le_or_gt 1 k with hk | hk
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n + 1 : ℤ) := ⟨(k - 1).toNat, by omega⟩
    subst hn
    rw [show (n + 1 : ℤ) - 1 = (n : ℤ) by ring, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega,
      minPhiExpansiveCounterexampleSeq_nat, minPhiExpansiveCounterexampleSeq_nat,
      Finset.sum_range_succ, counterexampleGap,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (0 : ℤ) < (n + 1 : ℕ)) h]
    push_cast; ring
  · rcases eq_or_lt_of_le (by omega : k ≤ 0) with rfl | hk_neg
    · have h0 : minPhiExpansiveCounterexampleSeq 0 = 0 := by
        simpa using minPhiExpansiveCounterexampleSeq_nat 0
      have hm1 : minPhiExpansiveCounterexampleSeq (-1) = -1 := by
        simpa using minPhiExpansiveCounterexampleSeq_neg_succ 0
      rw [show (0 : ℤ) - 1 = -1 by norm_num, h0, hm1]; norm_num [counterexampleGap]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m + 1 : ℤ) := ⟨(-k - 1).toNat, by omega⟩
      subst hm
      rw [show -(m + 1 : ℤ) - 1 = -((m + 1 : ℕ) + 1 : ℤ) by push_cast; ring,
        minPhiExpansiveCounterexampleSeq_neg_succ, minPhiExpansiveCounterexampleSeq_neg_succ,
        counterexampleGap, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      push_cast; ring

/-- The counterexample sequence `minPhiExpansiveCounterexampleSeq` is strictly increasing on
$\mathbb{Z}$. -/
public theorem strictMono_minPhiExpansiveCounterexampleSeq :
    StrictMono minPhiExpansiveCounterexampleSeq := by
  refine strictMono_int_of_lt_succ fun k ↦ ?_
  have h := minPhiExpansiveCounterexampleSeq_step (k + 1)
  simp only [add_sub_cancel_right] at h
  linarith [counterexampleGap_pos (k + 1)]

/-- Underlying closed discrete subset of $\mathbb{R}$ for the min-type $(\varphi, \eta)$-expansive
counterexample. -/
@[expose] public noncomputable def minPhiExpansiveCounterexampleSet : Set ℝ :=
  range minPhiExpansiveCounterexampleSeq

/-- Unfolding identity for `minPhiExpansiveCounterexampleSet`. -/
public lemma minPhiExpansiveCounterexampleSet_def :
    minPhiExpansiveCounterexampleSet = range minPhiExpansiveCounterexampleSeq := rfl

private lemma tendsto_minPhiExpansiveCounterexampleSeq_nat_atTop :
    Tendsto (fun n : ℕ ↦ minPhiExpansiveCounterexampleSeq (n : ℤ)) atTop atTop := by
  have hmono : Monotone (fun n : ℕ ↦ minPhiExpansiveCounterexampleSeq (n : ℤ)) := fun a b hab ↦
    strictMono_minPhiExpansiveCounterexampleSeq.monotone (Int.ofNat_le.mpr hab)
  rw [tendsto_atTop_atTop]
  intro M; by_contra hnot; push Not at hnot
  have hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 2) ≤ M := fun n ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨m, hm, hm_lt⟩ := hnot n
    have hle := hmono hm; dsimp only at hle
    rw [minPhiExpansiveCounterexampleSeq_nat] at hle; linarith
  have hsum : Summable (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 2)) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hbound
  have hharm : Summable (fun i : ℕ ↦ (1 : ℝ) / (i : ℝ)) := by
    rw [← summable_nat_add_iff 2]; refine hsum.congr fun i ↦ ?_; push_cast; ring
  exact Real.not_summable_one_div_natCast hharm

/-- `minPhiExpansiveCounterexampleSet` is closed in $\mathbb{R}$. -/
public theorem isClosed_minPhiExpansiveCounterexampleSet :
    IsClosed minPhiExpansiveCounterexampleSet := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  let R : ℝ := |y| + 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_atTop.mp tendsto_minPhiExpansiveCounterexampleSeq_nat_atTop (R + 1))
  let M : ℕ := Int.natAbs ⌈R⌉ + 1
  let K : Finset ℤ := Finset.Icc (-(M : ℤ)) (N : ℤ)
  let F : Set ℝ := ↑(K.image minPhiExpansiveCounterexampleSeq)
  have hy_notF : y ∉ F := by
    intro hyF; rw [Finset.mem_coe, Finset.mem_image] at hyF
    obtain ⟨k, _, rfl⟩ := hyF; exact hy ⟨k, rfl⟩
  have hsub : Ioo (-R) R ∩ minPhiExpansiveCounterexampleSet ⊆ F := by
    rintro _ ⟨⟨hy1, hy2⟩, k, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hk_lt; push Not at hk_lt
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m + 1 : ℤ) := ⟨(-k - 1).toNat, by omega⟩
      have hm_ge : (M : ℝ) ≤ (m + 1 : ℕ) := by
        exact_mod_cast (by omega : (M : ℤ) ≤ (m : ℤ) + 1)
      have hseq_le : minPhiExpansiveCounterexampleSeq k ≤ -((m + 1 : ℕ) : ℝ) := by
        rw [hm, minPhiExpansiveCounterexampleSeq_neg_succ]
        have hm1 : (1 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) / 2 := by
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          linarith
        have hmul : ((m + 1 : ℕ) : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) + 1) / 2) :=
          le_mul_of_one_le_right (by positivity) hm1
        linarith
      have hR_le : R ≤ (M : ℝ) := by
        have hceil := Int.le_ceil R
        have hnat : (⌈R⌉ : ℝ) ≤ (Int.natAbs ⌈R⌉ : ℝ) := by
          have hi : ⌈R⌉ ≤ (Int.natAbs ⌈R⌉ : ℤ) := Int.le_natAbs
          rw [← Int.cast_natCast (Int.natAbs ⌈R⌉)]
          exact Int.cast_le.mpr hi
        have hsucc : (Int.natAbs ⌈R⌉ : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast Nat.le_succ (Int.natAbs ⌈R⌉)
        linarith
      linarith
    · by_contra hk_gt; push Not at hk_gt
      have hle := strictMono_minPhiExpansiveCounterexampleSeq.monotone (by omega : (N : ℤ) ≤ k)
      have hN_ge : R + 1 ≤ minPhiExpansiveCounterexampleSeq (N : ℤ) := hN N le_rfl
      linarith
  have hU_open : IsOpen (Ioo (-R) R \ F) := isOpen_Ioo.sdiff (Finset.finite_toSet _ |>.isClosed)
  have hy_mem : y ∈ Ioo (-R) R \ F :=
    ⟨⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩, hy_notF⟩
  exact Filter.mem_of_superset (hU_open.mem_nhds hy_mem)
    fun _ ⟨hz1, hz2⟩ hzx ↦ hz2 (hsub ⟨hz1, hzx⟩)

/-- `CompleteSpace` instance on `minPhiExpansiveCounterexampleSet`. -/
public instance instCompleteSpaceMinPhiExpansiveCounterexampleSet :
    CompleteSpace minPhiExpansiveCounterexampleSet :=
  isClosed_minPhiExpansiveCounterexampleSet.completeSpace_coe

/-- `Nonempty` instance on `minPhiExpansiveCounterexampleSet`. -/
public instance instNonemptyMinPhiExpansiveCounterexampleSet :
    Nonempty minPhiExpansiveCounterexampleSet :=
  ⟨⟨minPhiExpansiveCounterexampleSeq 0, mem_range_self 0⟩⟩

/-- `minPhiExpansiveCounterexampleSet` is not compact because
`minPhiExpansiveCounterexampleSeq` is unbounded above. -/
public theorem not_compactSpace_minPhiExpansiveCounterexampleSet :
    ¬ CompactSpace minPhiExpansiveCounterexampleSet := by
  intro hc
  have hcomp : IsCompact minPhiExpansiveCounterexampleSet := isCompact_iff_compactSpace.mpr hc
  obtain ⟨B, hB⟩ := hcomp.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_atTop.mp tendsto_minPhiExpansiveCounterexampleSeq_nat_atTop (B + 1))
  have hle : minPhiExpansiveCounterexampleSeq (N : ℤ) ≤ B := hB (mem_range_self (N : ℤ))
  linarith [hN N le_rfl]

/-- Left-shift map $a_k \mapsto a_{k-1}$ on `minPhiExpansiveCounterexampleSet`. -/
@[expose] public noncomputable def minPhiExpansiveCounterexampleMap
    (x : minPhiExpansiveCounterexampleSet) : minPhiExpansiveCounterexampleSet :=
  ⟨minPhiExpansiveCounterexampleSeq (x.property.choose - 1), mem_range_self _⟩

/-- Unfolding identity for `minPhiExpansiveCounterexampleMap`. -/
public lemma minPhiExpansiveCounterexampleMap_def :
    minPhiExpansiveCounterexampleMap = fun x : minPhiExpansiveCounterexampleSet ↦
      ⟨minPhiExpansiveCounterexampleSeq (x.property.choose - 1), mem_range_self _⟩ := rfl

private noncomputable def cePt (k : ℤ) : minPhiExpansiveCounterexampleSet :=
  ⟨minPhiExpansiveCounterexampleSeq k, mem_range_self k⟩

/-- Action of `minPhiExpansiveCounterexampleMap` on the canonical element $a_k$. -/
@[simp, grind =]
public theorem minPhiExpansiveCounterexampleMap_apply_seq (k : ℤ) :
    (minPhiExpansiveCounterexampleMap ⟨minPhiExpansiveCounterexampleSeq k, mem_range_self k⟩ :
      ℝ) = minPhiExpansiveCounterexampleSeq (k - 1) := by
  dsimp only [minPhiExpansiveCounterexampleMap]
  rw [strictMono_minPhiExpansiveCounterexampleSeq.injective
    (Exists.choose_spec (mem_range_self k))]

private lemma minPhiExpansiveCounterexampleMap_seq (k : ℤ) :
    minPhiExpansiveCounterexampleMap (cePt k) = cePt (k - 1) :=
  Subtype.ext (minPhiExpansiveCounterexampleMap_apply_seq k)

/-- `minPhiExpansiveCounterexampleSet` carries the discrete subspace topology. -/
public theorem discreteTopology_minPhiExpansiveCounterexampleSet :
    DiscreteTopology minPhiExpansiveCounterexampleSet := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, k, rfl⟩
  let s := Ioo (minPhiExpansiveCounterexampleSeq (k - 1))
    (minPhiExpansiveCounterexampleSeq (k + 1))
  have hpre : (Subtype.val ⁻¹' s : Set minPhiExpansiveCounterexampleSet) = {cePt k} := by
    ext ⟨_, m, rfl⟩
    simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_singleton_iff, Subtype.ext_iff, s, cePt]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · have := strictMono_minPhiExpansiveCounterexampleSeq.lt_iff_lt.mp h1
      have := strictMono_minPhiExpansiveCounterexampleSeq.lt_iff_lt.mp h2
      rw [show m = k by omega]
    · have hmk := strictMono_minPhiExpansiveCounterexampleSeq.injective h
      subst hmk
      exact ⟨strictMono_minPhiExpansiveCounterexampleSeq (by omega),
        strictMono_minPhiExpansiveCounterexampleSeq (by omega)⟩
  change IsOpen ({cePt k} : Set minPhiExpansiveCounterexampleSet)
  rw [← hpre]
  exact isOpen_Ioo.preimage continuous_subtypeVal

/-- `minPhiExpansiveCounterexampleMap` is continuous on `minPhiExpansiveCounterexampleSet`. -/
theorem continuous_minPhiExpansiveCounterexampleMap :
    Continuous minPhiExpansiveCounterexampleMap :=
  have := discreteTopology_minPhiExpansiveCounterexampleSet
  continuous_of_discreteTopology

/-- `minPhiExpansiveCounterexampleMap` is surjective on `minPhiExpansiveCounterexampleSet`. -/
theorem surjective_minPhiExpansiveCounterexampleMap :
    Surjective minPhiExpansiveCounterexampleMap := by
  rintro ⟨_, k, rfl⟩
  exact ⟨cePt (k + 1), by rw [minPhiExpansiveCounterexampleMap_seq]; simp [cePt]⟩

/-- `minPhiExpansiveCounterexampleMap` has no fixed points. -/
theorem not_isFixedPt_minPhiExpansiveCounterexampleMap (p : minPhiExpansiveCounterexampleSet) :
    ¬ IsFixedPt minPhiExpansiveCounterexampleMap p := by
  rcases p with ⟨_, k, rfl⟩
  intro hp
  change minPhiExpansiveCounterexampleMap (cePt k) = cePt k at hp
  rw [minPhiExpansiveCounterexampleMap_seq, cePt, cePt, Subtype.ext_iff] at hp
  exact (strictMono_minPhiExpansiveCounterexampleSeq (by omega : k - 1 < k)).ne hp

/-- Auxiliary control function $\varphi(t)$ for the min-type counterexample. -/
noncomputable def minPhiExpansiveCounterexamplePhi (t : ℝ) : ℝ :=
  Real.exp (if t ≤ 1 then Real.exp (2 - 1 / t) else Real.exp t)

/-- Unfolding identity for `minPhiExpansiveCounterexamplePhi`. -/
lemma minPhiExpansiveCounterexamplePhi_def :
    minPhiExpansiveCounterexamplePhi = fun t : ℝ ↦
      Real.exp (if t ≤ 1 then Real.exp (2 - 1 / t) else Real.exp t) := rfl

@[simp, grind =]
lemma minPhiExpansiveCounterexamplePhi_apply (t : ℝ) :
    minPhiExpansiveCounterexamplePhi t =
      Real.exp (if t ≤ 1 then Real.exp (2 - 1 / t) else Real.exp t) := rfl

/-- `minPhiExpansiveCounterexamplePhi t > 1` for every real $t$. -/
theorem one_lt_minPhiExpansiveCounterexamplePhi (t : ℝ) :
    1 < minPhiExpansiveCounterexamplePhi t := by
  rw [minPhiExpansiveCounterexamplePhi, Real.one_lt_exp_iff]
  split_ifs <;> exact Real.exp_pos _

/-- `minPhiExpansiveCounterexamplePhi` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_minPhiExpansiveCounterexamplePhi :
    StrictMonoOn minPhiExpansiveCounterexamplePhi (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  rw [minPhiExpansiveCounterexamplePhi_apply, minPhiExpansiveCounterexamplePhi_apply,
    Real.exp_lt_exp]
  split_ifs with ha1 hb1 hb1
  · exact Real.exp_lt_exp.mpr (by linarith [one_div_lt_one_div_of_lt ha hab])
  · exact Real.exp_lt_exp.mpr (by linarith [one_div_le_one_div_of_le ha ha1])
  · exact absurd (hab.le.trans hb1) ha1
  · exact Real.exp_lt_exp.mpr hab

/-- `minPhiExpansiveCounterexamplePhi` tends to $1$ as $t \to 0^+$. -/
theorem tendsto_one_minPhiExpansiveCounterexamplePhi :
    Tendsto minPhiExpansiveCounterexamplePhi (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hinv : Tendsto (fun t : ℝ ↦ 2 - 1 / t) (nhdsWithin 0 (Ioi 0)) atBot := by
    rw [tendsto_atBot]
    intro b
    have hδ : 0 < 1 / max 1 (2 - b) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ⟨ht0, htδ⟩
    have hle : 2 - b ≤ 1 / t := by
      have hmax : 2 - b ≤ max 1 (2 - b) := le_max_right _ _
      have hdiv : max 1 (2 - b) < 1 / t := (lt_one_div ht0 (by positivity)).mp htδ
      linarith
    linarith
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (Real.exp (2 - 1 / t)))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (Real.tendsto_exp_atBot.comp hinv)
  refine hexp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  simp only [minPhiExpansiveCounterexamplePhi_apply, ht.2.le, ↓reduceIte]

/-- For any positive sequence $(u_n)$, $\varphi(u_n) \to 1$ if and only if $u_n \to 0$ for
`minPhiExpansiveCounterexamplePhi`. -/
theorem tendsto_one_minPhiExpansiveCounterexamplePhi_iff {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) :
    Tendsto (fun n ↦ minPhiExpansiveCounterexamplePhi (u n)) atTop (nhds 1) ↔
      Tendsto u atTop (nhds 0) := by
  constructor
  · intro hphi
    rw [Metric.tendsto_atTop] at hphi ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hphi (minPhiExpansiveCounterexamplePhi ε - 1)
      (sub_pos.mpr (one_lt_minPhiExpansiveCounterexamplePhi ε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : minPhiExpansiveCounterexamplePhi (u n) < minPhiExpansiveCounterexamplePhi ε := by
      have h1 : 1 < minPhiExpansiveCounterexamplePhi (u n) :=
        one_lt_minPhiExpansiveCounterexamplePhi (u n)
      have hd := hN n hn
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)] at hd
      linarith
    have hu_lt : u n < ε := by
      by_contra hle
      push Not at hle
      linarith [strictMonoOn_minPhiExpansiveCounterexamplePhi.monotoneOn hε (hu n) hle]
    rw [Real.dist_eq, sub_zero, abs_of_pos (hu n)]
    exact hu_lt
  · intro hu0
    exact tendsto_one_minPhiExpansiveCounterexamplePhi.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0 (Eventually.of_forall hu))

/-- For every $r \in \mathbb{R}$, $(\varphi(t) - 1) / t^r \to 0$ as $t \to 0^+$ for
`minPhiExpansiveCounterexamplePhi`. -/
theorem tendsto_sub_one_div_rpow_minPhiExpansiveCounterexamplePhi (r : ℝ) :
    Tendsto (fun t : ℝ ↦ (minPhiExpansiveCounterexamplePhi t - 1) / t ^ r)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt r
  let C : ℝ := Real.exp (Real.exp 1 + 2) * (k.factorial : ℝ)
  have htop : Tendsto (fun t : ℝ ↦ C * t ^ ((k : ℝ) - r)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [id_eq, mul_zero] using
      (continuousWithinAt_id.tendsto.rpow_const_nhds_zero (sub_pos.mpr hk)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg (sub_nonneg.mpr (one_lt_minPhiExpansiveCounterexamplePhi t).le)
      (Real.rpow_pos_of_pos ht r).le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hphi : minPhiExpansiveCounterexamplePhi t = Real.exp (Real.exp (2 - 1 / t)) := by
      simp only [minPhiExpansiveCounterexamplePhi_apply, ht1.le, ↓reduceIte]
    let u : ℝ := Real.exp (2 - 1 / t)
    have hu_le : u ≤ Real.exp 1 := by
      refine Real.exp_le_exp.mpr ?_
      have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1.le
      linarith
    have hexp_neg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hexp_sub : Real.exp u - 1 ≤ u * Real.exp u := by
      have hmul : (1 - u) * Real.exp u ≤ 1 := by
        calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
              mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos u).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    have hexp_u : Real.exp u - 1 ≤ Real.exp (Real.exp 1) * u := by
      calc Real.exp u - 1 ≤ u * Real.exp u := hexp_sub
        _ ≤ u * Real.exp (Real.exp 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) (Real.exp_pos _).le
        _ = Real.exp (Real.exp 1) * u := mul_comm _ _
    have hpow_exp : (1 / t) ^ k / (k.factorial : ℝ) ≤ Real.exp (1 / t) :=
      Real.pow_div_factorial_le_exp (x := 1 / t) (by positivity) k
    have hexp_inv : Real.exp (-(1 / t)) ≤ (k.factorial : ℝ) * t ^ k := by
      rw [Real.exp_neg]
      have hpos_pow : 0 < (1 / t) ^ k := by positivity
      have hpos_fac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h1 : (Real.exp (1 / t))⁻¹ ≤ ((1 / t) ^ k / (k.factorial : ℝ))⁻¹ :=
        inv_anti₀ (div_pos hpos_pow hpos_fac) hpow_exp
      calc (Real.exp (1 / t))⁻¹ ≤ ((1 / t) ^ k / (k.factorial : ℝ))⁻¹ := h1
        _ = (k.factorial : ℝ) * t ^ k := by
          rw [inv_div, one_div, inv_pow, div_eq_mul_inv, inv_inv]
    have hu_bd : u ≤ Real.exp 2 * ((k.factorial : ℝ) * t ^ k) := by
      have hu_eq : u = Real.exp 2 * Real.exp (-(1 / t)) := by
        dsimp only [u]; rw [← Real.exp_add, sub_eq_add_neg]
      rw [hu_eq]
      exact mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos 2).le
    have hnum : minPhiExpansiveCounterexamplePhi t - 1 ≤ C * t ^ k := by
      rw [hphi]
      calc Real.exp u - 1 ≤ Real.exp (Real.exp 1) * u := hexp_u
        _ ≤ Real.exp (Real.exp 1) * (Real.exp 2 * ((k.factorial : ℝ) * t ^ k)) :=
          mul_le_mul_of_nonneg_left hu_bd (Real.exp_pos _).le
        _ = C * t ^ k := by
          dsimp only [C]; rw [Real.exp_add]; ring
    have hr_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht0 r
    calc (minPhiExpansiveCounterexamplePhi t - 1) / t ^ r
        ≤ (C * t ^ k) / t ^ r := div_le_div_of_nonneg_right hnum hr_pos.le
      _ = C * t ^ ((k : ℝ) - r) := by
          rw [← Real.rpow_natCast t k, mul_div_assoc, ← Real.rpow_sub ht0]

/-- For every $r \in \mathbb{R}$, $c > 0$, and $\delta > 0$, there exists $t \in (0, \delta)$
satisfying $\varphi(t) - 1 < c t^r$ for `minPhiExpansiveCounterexamplePhi`. -/
theorem exists_sub_one_lt_mul_rpow_minPhiExpansiveCounterexamplePhi
    (r : ℝ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ t ∈ Ioo (0 : ℝ) δ, minPhiExpansiveCounterexamplePhi t - 1 < c * t ^ r := by
  have hev := (tendsto_sub_one_div_rpow_minPhiExpansiveCounterexamplePhi r).eventually
    (gt_mem_nhds hc)
  have hmem : {t : ℝ | (minPhiExpansiveCounterexamplePhi t - 1) / t ^ r < c} ∩ Ioo 0 δ ∈
      nhdsWithin (0 : ℝ) (Ioi 0) :=
    inter_mem hev (Ioo_mem_nhdsGT hδ)
  obtain ⟨t, ht_lt, ht_mem⟩ := Filter.nonempty_of_mem hmem
  exact ⟨t, ht_mem, (div_lt_iff₀ (Real.rpow_pos_of_pos ht_mem.1 r)).mp ht_lt⟩

/-- `minPhiExpansiveCounterexamplePhi` fails every lower polynomial growth bound $c t^r \le
\varphi(t) - 1$ near $0^+$. -/
theorem not_lower_poly_bound_minPhiExpansiveCounterexamplePhi :
    ¬ ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ t ∈ Ioo (0 : ℝ) δ, c * t ^ r ≤ minPhiExpansiveCounterexamplePhi t - 1 := by
  rintro ⟨r, _, c, hc, δ, hδ, hbd⟩
  obtain ⟨t, ht, hlt⟩ := exists_sub_one_lt_mul_rpow_minPhiExpansiveCounterexamplePhi r hc hδ
  linarith [hbd t ht]

/-- `minPhiExpansiveCounterexamplePhi` does not belong to the Jleli–Samet class $\Theta$. -/
theorem not_isJleliSametTheta_minPhiExpansiveCounterexamplePhi :
    ¬ IsJleliSametTheta minPhiExpansiveCounterexamplePhi := by
  intro h
  obtain ⟨r, hr, c, hc, δ, hδ, hbd⟩ := h.exists_lower_poly_bound
  exact not_lower_poly_bound_minPhiExpansiveCounterexamplePhi ⟨r, hr.1, c, hc, δ, hδ, hbd⟩

private lemma minPhiExpansiveCounterexamplePhi_gap_ineq (k : ℤ) :
    (minPhiExpansiveCounterexamplePhi (counterexampleGap k)) ^ (2 : ℝ) ≤
      minPhiExpansiveCounterexamplePhi (counterexampleGap (k - 1)) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [minPhiExpansiveCounterexamplePhi, minPhiExpansiveCounterexamplePhi,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm, Real.exp_le_exp]
  rcases le_or_gt 1 k with hk | hk
  · have hk_pos : (0 : ℤ) < k := by omega
    have hgk_le : counterexampleGap k ≤ 1 := by
      simp only [counterexampleGap, hk_pos, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hgp_le : counterexampleGap (k - 1) ≤ 1 := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · norm_num [counterexampleGap]
      · simp only [counterexampleGap, show (0 : ℤ) < k - 1 by omega, ↓reduceIte]
        have hk0 : (0 : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k - 1)
        exact (div_le_one (by linarith)).mpr (by linarith)
    simp only [hgk_le, hgp_le, ↓reduceIte]
    have hg_eq : 1 / counterexampleGap (k - 1) + 1 = 1 / counterexampleGap k := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · norm_num [counterexampleGap]
      · simp only [counterexampleGap, hk_pos, show (0 : ℤ) < k - 1 by omega, ↓reduceIte,
          one_div_one_div]
        push_cast; ring
    have hmul : 2 * Real.exp (2 - 1 / counterexampleGap k) ≤
        Real.exp 1 * Real.exp (2 - 1 / counterexampleGap k) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    rwa [← Real.exp_add, show 1 + (2 - 1 / counterexampleGap k) =
      2 - 1 / counterexampleGap (k - 1) by linarith] at hmul
  · have hgk_ge : 1 ≤ counterexampleGap k := by
      simp only [counterexampleGap, show ¬ (0 : ℤ) < k by omega, ↓reduceIte]
      have : (0 : ℝ) ≤ (-k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ -k)
      linarith
    have hgp_gt : 1 < counterexampleGap (k - 1) := by
      simp only [counterexampleGap, show ¬ (0 : ℤ) < k - 1 by omega, ↓reduceIte]
      have : (1 : ℝ) ≤ (-(k - 1) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -(k - 1))
      push_cast at *; linarith
    have hgp_not : ¬ counterexampleGap (k - 1) ≤ 1 := not_le.mpr hgp_gt
    have hg_succ : counterexampleGap k + 1 = counterexampleGap (k - 1) := by
      simp only [counterexampleGap, show ¬ (0 : ℤ) < k by omega,
        show ¬ (0 : ℤ) < k - 1 by omega, ↓reduceIte]
      push_cast; ring
    have hexp_k : (if counterexampleGap k ≤ 1 then Real.exp (2 - 1 / counterexampleGap k)
        else Real.exp (counterexampleGap k)) = Real.exp (counterexampleGap k) := by
      split_ifs with hle
      · rw [le_antisymm hle hgk_ge]; norm_num
      · rfl
    rw [hexp_k]; simp only [hgp_not, ↓reduceIte]
    have hmul : 2 * Real.exp (counterexampleGap k) ≤
        Real.exp 1 * Real.exp (counterexampleGap k) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    rwa [← Real.exp_add, add_comm 1 (counterexampleGap k), hg_succ] at hmul

private lemma ce_ineq_lt {i j : ℤ} (hij : i < j) :
    (minPhiExpansiveCounterexamplePhi (min (dist (cePt i) (cePt j))
      (min (dist (cePt i) (minPhiExpansiveCounterexampleMap (cePt i)))
        (dist (cePt j) (minPhiExpansiveCounterexampleMap (cePt j)))))) ^ (2 : ℝ) ≤
      minPhiExpansiveCounterexamplePhi
        (dist (minPhiExpansiveCounterexampleMap (cePt i))
          (minPhiExpansiveCounterexampleMap (cePt j))) := by
  rw [minPhiExpansiveCounterexampleMap_seq, minPhiExpansiveCounterexampleMap_seq]
  have hsi : dist (cePt i) (cePt (i - 1)) = counterexampleGap i := by
    rw [cePt, cePt, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by
      rw [minPhiExpansiveCounterexampleSeq_step]; exact counterexampleGap_pos i),
      minPhiExpansiveCounterexampleSeq_step]
  have hsj : dist (cePt j) (cePt (j - 1)) = counterexampleGap j := by
    rw [cePt, cePt, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by
      rw [minPhiExpansiveCounterexampleSeq_step]; exact counterexampleGap_pos j),
      minPhiExpansiveCounterexampleSeq_step]
  have hij_dist : counterexampleGap j ≤ dist (cePt i) (cePt j) := by
    rw [cePt, cePt, Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr
      (strictMono_minPhiExpansiveCounterexampleSeq hij)), ← minPhiExpansiveCounterexampleSeq_step]
    linarith [strictMono_minPhiExpansiveCounterexampleSeq.monotone (by omega : i ≤ j - 1)]
  have hmin_eq : min (dist (cePt i) (cePt j))
      (min (dist (cePt i) (cePt (i - 1))) (dist (cePt j) (cePt (j - 1)))) =
      counterexampleGap j := by
    rw [hsi, hsj, min_eq_right (counterexampleGap_antitone hij.le), min_eq_right hij_dist]
  have hU_ge : counterexampleGap (j - 1) ≤ dist (cePt (i - 1)) (cePt (j - 1)) := by
    rw [cePt, cePt, Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr
      (strictMono_minPhiExpansiveCounterexampleSeq (by omega : i - 1 < j - 1))),
      ← minPhiExpansiveCounterexampleSeq_step]
    linarith [strictMono_minPhiExpansiveCounterexampleSeq.monotone (by omega : i - 1 ≤ j - 1 - 1)]
  rw [hmin_eq]
  exact (minPhiExpansiveCounterexamplePhi_gap_ineq j).trans
    (strictMonoOn_minPhiExpansiveCounterexamplePhi.monotoneOn (counterexampleGap_pos (j - 1))
      (lt_of_lt_of_le (counterexampleGap_pos (j - 1)) hU_ge) hU_ge)

/-- `minPhiExpansiveCounterexampleMap` satisfies the min-type $(\varphi, 2)$-expansive
inequality with `minPhiExpansiveCounterexamplePhi` on `minPhiExpansiveCounterexampleSet`. -/
theorem min_phi_expansive_minPhiExpansiveCounterexampleMap
    {x z : minPhiExpansiveCounterexampleSet}
    (hne : minPhiExpansiveCounterexampleMap x ≠ minPhiExpansiveCounterexampleMap z) :
    (minPhiExpansiveCounterexamplePhi (min (dist x z)
      (min (dist x (minPhiExpansiveCounterexampleMap x))
        (dist z (minPhiExpansiveCounterexampleMap z))))) ^ (2 : ℝ) ≤
      minPhiExpansiveCounterexamplePhi
        (dist (minPhiExpansiveCounterexampleMap x) (minPhiExpansiveCounterexampleMap z)) := by
  rcases x with ⟨_, i, rfl⟩
  rcases z with ⟨_, j, rfl⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ce_ineq_lt hij
  · exact absurd rfl hne
  · have hres := ce_ineq_lt hij
    change (minPhiExpansiveCounterexamplePhi (min (dist (cePt j) (cePt i))
      (min (dist (cePt j) (minPhiExpansiveCounterexampleMap (cePt j)))
        (dist (cePt i) (minPhiExpansiveCounterexampleMap (cePt i)))))) ^ (2 : ℝ) ≤
      minPhiExpansiveCounterexamplePhi
        (dist (minPhiExpansiveCounterexampleMap (cePt j))
          (minPhiExpansiveCounterexampleMap (cePt i))) at hres
    rwa [dist_comm (cePt j) (cePt i), min_comm (dist (cePt j) _),
      dist_comm (minPhiExpansiveCounterexampleMap (cePt j)) _] at hres

/-- **Counterexample to Unrepaired Min-Type $(\varphi, \eta)$-Expansive Fixed-Point Claims**:
on the closed discrete non-compact subspace `minPhiExpansiveCounterexampleSet` of $\mathbb{R}$,
the continuous surjective left shift `minPhiExpansiveCounterexampleMap` satisfies the min-type
$(\varphi, \eta)$-expansive inequality with strictly increasing `minPhiExpansiveCounterexamplePhi`
and $\eta = 2$, yet admits no fixed point because `minPhiExpansiveCounterexamplePhi` fails
$(\theta_3)$ and the space is not compact. -/
theorem exists_min_phi_expansive_fixedPt_free :
    ∃ (X : Type) (m : MetricSpace X) (φ : ℝ → ℝ) (η : ℝ) (U : X → X),
      @CompleteSpace X m.toUniformSpace ∧ Nonempty X ∧
        (∀ t > 0, 1 < φ t) ∧ StrictMonoOn φ (Ioi 0) ∧ 1 < η ∧
        Continuous U ∧ Surjective U ∧
        (∀ x z : X, U x ≠ x → U z ≠ z → U x ≠ U z →
          0 < min (@dist X m.toDist x z)
            (min (@dist X m.toDist x (U x)) (@dist X m.toDist z (U z))) →
          (φ (min (@dist X m.toDist x z)
            (min (@dist X m.toDist x (U x)) (@dist X m.toDist z (U z))))) ^ η ≤
            φ (@dist X m.toDist (U x) (U z))) ∧
        ∀ p : X, ¬ IsFixedPt U p :=
  ⟨minPhiExpansiveCounterexampleSet, inferInstance, minPhiExpansiveCounterexamplePhi, 2,
    minPhiExpansiveCounterexampleMap, inferInstance, inferInstance,
    fun t _ ↦ one_lt_minPhiExpansiveCounterexamplePhi t,
    strictMonoOn_minPhiExpansiveCounterexamplePhi, one_lt_two,
    continuous_minPhiExpansiveCounterexampleMap, surjective_minPhiExpansiveCounterexampleMap,
    fun _ _ _ _ hne _ ↦ min_phi_expansive_minPhiExpansiveCounterexampleMap hne,
    not_isFixedPt_minPhiExpansiveCounterexampleMap⟩

end MinPhiExpansiveCounterexample
