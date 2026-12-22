module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Boyd--Wong Nonlinear Contractions and Fixed-Point Theorem

This module formalizes the Boyd--Wong (1969) nonlinear contraction fixed-point theorem on complete
metric spaces and closed forward-invariant subsets, together with closure rules for Boyd--Wong
comparison gauges, Banach contraction specialization, non-Lipschitz-contractive positive examples,
and sharpness counterexamples showing that neither completeness nor right upper semicontinuity can
be omitted.

## Main declarations

- `IsBoydWongGauge`, `IsBoydWongGauge.exists_lt_eventually_le`,
  `IsBoydWongGauge.of_upperSemicontinuousOn`, `IsBoydWongGauge.of_continuousOn`,
  `isBoydWongGauge_const_mul`, `isBoydWongGauge_mul_div_one_add`, `IsBoydWongGauge.const_mul`:
  Boyd--Wong comparison functions $\varphi : \mathbb{R} \to \mathbb{R}$ satisfying
  $\varphi(t) < t$ and right upper semicontinuity at every $t > 0$.
- `existsUnique_fixedPoint_of_rightLt`, `IsBoydWongGauge.existsUnique_fixedPoint`,
  `IsBoydWongGauge.tendsto_iterate_fixedPoint`, `IsBoydWongGauge.existsUnique_fixedPointOn`,
  `boydWongFixedPoint`, `boydWongFixedPoint_isFixedPt`, `eq_boydWongFixedPoint_of_isFixedPt`,
  `tendsto_iterate_boydWongFixedPoint`: existence, uniqueness, and global Picard iteration
  convergence for Boyd--Wong contractions on complete nonempty metric spaces and closed subsets.
- `sublinearBoydWongMap`, `abs_sublinearBoydWongMap_sub_le`,
  `not_lipschitzWith_sublinearBoydWongMap`, `tendsto_iterate_sublinearBoydWongMap`: genuine
  sublinear Boyd--Wong contraction on $\mathbb{R}$ failing every strict Lipschitz contraction bound
  $k < 1$.
- `exists_no_fixedPoint_boydWong_incomplete`,
  `exists_no_fixedPoint_complete_ultrametric_without_usc`: sharpness counterexamples demonstrating
  that completeness and right upper semicontinuity are each indispensable.

## References

* Aleena Thomas, Abhijith Ajayakumar, Raju K. George, *Controllability of a Class of Nonlinear
  Networked Systems*, arXiv:2412.12135 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

open Filter Function Set Topology
open scoped NNReal

section BoydWongGauge

/-- A real comparison function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *Boyd--Wong gauge* if
for every $t > 0$, $\varphi(t) < t$ and $\varphi$ is upper semicontinuous from the right at $t$
(within $[t, \infty)$). -/
def IsBoydWongGauge (φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → φ t < t ∧ UpperSemicontinuousWithinAt φ (Ici t) t

/-- Equational unfolding of `IsBoydWongGauge`. -/
lemma isBoydWongGauge_def (φ : ℝ → ℝ) :
    IsBoydWongGauge φ =
      (∀ t : ℝ, 0 < t → φ t < t ∧ UpperSemicontinuousWithinAt φ (Ici t) t) :=
  rfl

/-- Characterization expanding `IsBoydWongGauge`. -/
@[simp, grind =]
lemma isBoydWongGauge_iff {φ : ℝ → ℝ} :
    IsBoydWongGauge φ ↔ ∀ t : ℝ, 0 < t → φ t < t ∧ UpperSemicontinuousWithinAt φ (Ici t) t :=
  Iff.rfl

namespace IsBoydWongGauge

/-- Strict sub-identity bound $\varphi(t) < t$ for every $t > 0$. -/
lemma lt {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ) {t : ℝ} (ht : 0 < t) : φ t < t :=
  (hφ t ht).1

/-- Right upper semicontinuity of a Boyd--Wong gauge within $[t, \infty)$ at every $t > 0$. -/
lemma upperSemicontinuousWithinAt {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ) {t : ℝ} (ht : 0 < t) :
    UpperSemicontinuousWithinAt φ (Ici t) t :=
  (hφ t ht).2

/-- At every $t > 0$, a Boyd--Wong gauge satisfies $\varphi(s) \le \eta < t$ for all $s$ near $t$
within $[t, \infty)$ and some constant $\eta < t$. -/
theorem exists_lt_eventually_le {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ) {t : ℝ} (ht : 0 < t) :
    ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η := by
  refine ⟨(φ t + t) / 2, by linarith [hφ.lt ht], ?_⟩
  exact ((hφ.upperSemicontinuousWithinAt ht) ((φ t + t) / 2)
    (by linarith [hφ.lt ht])).mono fun _ hs ↦ hs.le

/-- Any comparison function that is strictly sub-identity and upper semicontinuous on $(0, \infty)$
is a Boyd--Wong gauge. -/
theorem of_upperSemicontinuousOn {φ : ℝ → ℝ} (husc : UpperSemicontinuousOn φ (Ioi 0))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t) : IsBoydWongGauge φ := fun t ht ↦
  ⟨hlt t ht, (husc t ht).mono fun _ hs ↦ ht.trans_le hs⟩

/-- Any comparison function that is strictly sub-identity and continuous on $(0, \infty)$ is a
Boyd--Wong gauge. -/
theorem of_continuousOn {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ioi 0))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t) : IsBoydWongGauge φ :=
  of_upperSemicontinuousOn hcont.upperSemicontinuousOn hlt

end IsBoydWongGauge

/-- The identically zero function is a Boyd--Wong gauge. -/
theorem isBoydWongGauge_zero : IsBoydWongGauge (0 : ℝ → ℝ) :=
  IsBoydWongGauge.of_continuousOn continuousOn_const fun _ ht ↦ ht

/-- Linear scaling $t \mapsto c t$ with $c < 1$ is a Boyd--Wong gauge. -/
theorem isBoydWongGauge_const_mul {c : ℝ} (hc1 : c < 1) :
    IsBoydWongGauge (fun t : ℝ ↦ c * t) :=
  IsBoydWongGauge.of_continuousOn (continuous_const.mul continuous_id).continuousOn
    fun _ ht ↦ by nlinarith

/-- Every `ContractingWith K` Lipschitz contraction induces a linear Boyd--Wong gauge
$t \mapsto (K : \mathbb{R}) t$. -/
theorem isBoydWongGauge_of_contractingWith {α : Type*} [EMetricSpace α] {K : ℝ≥0} {T : α → α}
    (hT : ContractingWith K T) : IsBoydWongGauge (fun t : ℝ ↦ (K : ℝ) * t) :=
  isBoydWongGauge_const_mul (NNReal.coe_lt_one.mpr hT.1)

/-- Sublinear rational comparison gauge $t \mapsto \frac{c t}{1 + a t}$ for $c \le 1$ and $a > 0$ is
a Boyd--Wong gauge. -/
theorem isBoydWongGauge_mul_div_one_add {c a : ℝ} (hc1 : c ≤ 1) (ha : 0 < a) :
    IsBoydWongGauge (fun t : ℝ ↦ c * t / (1 + a * t)) := by
  refine IsBoydWongGauge.of_continuousOn ?_ fun t ht ↦ ?_
  · refine (continuous_const.mul continuous_id).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun t ht ↦ ?_
    have htpos : 0 < t := ht
    exact ne_of_gt (by positivity)
  · have hden : 1 < 1 + a * t := lt_add_of_pos_right 1 (mul_pos ha ht)
    rw [div_lt_iff₀ (by positivity)]
    calc
      c * t ≤ 1 * t := mul_le_mul_of_nonneg_right hc1 ht.le
      _ = t := one_mul t
      _ < t * (1 + a * t) := lt_mul_of_one_lt_right ht hden

/-- Multiplying a nonnegative Boyd--Wong gauge on $(0, \infty)$ by a scalar $c \in [0, 1]$
yields a Boyd--Wong gauge. -/
theorem IsBoydWongGauge.const_mul {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hφ_nn : ∀ t, 0 < t → 0 ≤ φ t) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsBoydWongGauge (fun t ↦ c * φ t) := by
  intro t ht
  refine ⟨by nlinarith [hφ.lt ht, hφ_nn t ht], fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · simp only [zero_mul] at hy ⊢
    exact Eventually.of_forall fun _ ↦ hy
  · have hydiv : φ t < y / c := (lt_div_iff₀' hcpos).mpr hy
    exact ((hφ.upperSemicontinuousWithinAt ht) (y / c) hydiv).mono
      fun _ hs ↦ (lt_div_iff₀' hcpos).mp hs

/-- Positive witness for `IsBoydWongGauge`. -/
theorem exists_isBoydWongGauge : ∃ φ : ℝ → ℝ, IsBoydWongGauge φ :=
  ⟨fun t ↦ (1 / 2 : ℝ) * t, isBoydWongGauge_const_mul (by norm_num)⟩

/-- The identity map fails `IsBoydWongGauge`. -/
theorem not_isBoydWongGauge_id : ¬ IsBoydWongGauge (id : ℝ → ℝ) := fun h ↦
  lt_irrefl (1 : ℝ) (h.lt zero_lt_one)

/-- Piecewise gauge jumping up at $t = 1$ from the right satisfies $\varphi(t) < t$ for all $t > 0$
yet fails `IsBoydWongGauge` due to loss of right upper semicontinuity at $t = 1$. -/
theorem not_isBoydWongGauge_ultrametricJump :
    (∀ t : ℝ, 0 < t → (if t ≤ 1 then t / 2 else (t + 1) / 2) < t) ∧
      ¬ IsBoydWongGauge (fun t : ℝ ↦ if t ≤ 1 then t / 2 else (t + 1) / 2) := by
  refine ⟨fun t ht ↦ ?_, fun h ↦ ?_⟩
  · split_ifs with hle <;> linarith
  · obtain ⟨η, hη, hev⟩ := h.exists_lt_eventually_le zero_lt_one
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδpos, hδ⟩ := hev
    let s : ℝ := 1 + min (δ / 2) ((1 - η) / 2)
    have hmin_pos : 0 < min (δ / 2) ((1 - η) / 2) :=
      lt_min (half_pos hδpos) (half_pos (sub_pos.mpr hη))
    have hs_mem : s ∈ Ici (1 : ℝ) := le_of_lt (by linarith)
    have hs_dist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by dsimp [s]; linarith)]
      have : s - 1 ≤ δ / 2 := by dsimp [s]; linarith [min_le_left (δ / 2) ((1 - η) / 2)]
      linarith
    have hle := hδ hs_dist hs_mem
    have hgt1 : ¬ s ≤ 1 := by dsimp [s]; linarith
    simp only [hgt1, ↓reduceIte] at hle
    linarith [min_le_right (δ / 2) ((1 - η) / 2)]

end BoydWongGauge

section BoydWongFixedPoint

/-- Every map on a metric space satisfying $d(T x, T y) \le \varphi(d(x, y))$ with $\varphi(t) < t$
for $t > 0$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_of_dist_le {α : Type*} [MetricSpace α] {T : α → α} {φ : ℝ → ℝ}
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) (hlt : ∀ t : ℝ, 0 < t → φ t < t) :
    LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | hpos
  · simp only [dist_eq_zero.mp h0.symm, dist_self, le_refl]
  · exact (hT x y).trans (hlt _ hpos).le

private lemma antitone_dist_iterate_succ {α : Type*} [MetricSpace α] {T : α → α}
    {φ : ℝ → ℝ} (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t) (x₀ : α) :
    Antitone (fun n : ℕ ↦ dist (T^[n + 1] x₀) (T^[n] x₀)) := by
  have hlip : LipschitzWith 1 T := lipschitzWith_one_of_dist_le hT hlt
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ_apply' T (n + 1)]
  nth_rw 2 [Function.iterate_succ_apply' T n]
  simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul (T^[n + 1] x₀) (T^[n] x₀)

private lemma tendsto_dist_iterate_succ_zero {α : Type*} [MetricSpace α] {T : α → α}
    {φ : ℝ → ℝ} (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t)
    (hbound : ∀ t : ℝ, 0 < t → ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η) (x₀ : α) :
    Tendsto (fun n : ℕ ↦ dist (T^[n + 1] x₀) (T^[n] x₀)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ dist (T^[n + 1] x₀) (T^[n] x₀)
  have hanti : Antitone a := antitone_dist_iterate_succ hT hlt x₀
  have hbdd : BddBelow (Set.range a) := ⟨0, fun _ ⟨_, hn⟩ ↦ hn ▸ dist_nonneg⟩
  let L : ℝ := sInf (Set.range a)
  have htend : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := le_ciInf fun _ ↦ dist_nonneg
  have hmem : ∀ n : ℕ, a n ∈ Ici L := fun n ↦ ciInf_le hbdd n
  have htend_within : Tendsto a atTop (𝓝[Ici L] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a htend (Eventually.of_forall hmem)
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
  · simpa only [a, L, ← hL0] using htend
  · obtain ⟨η, hη, hev⟩ := hbound L hLpos
    obtain ⟨n, hn⟩ := (htend_within.eventually hev).exists
    have hsucc_le : a (n + 1) ≤ φ (a n) := by
      simpa only [a, Function.iterate_succ_apply'] using hT (T^[n + 1] x₀) (T^[n] x₀)
    have hL_le : L ≤ a (n + 1) := hmem (n + 1)
    exact False.elim (not_lt.mpr (hL_le.trans (hsucc_le.trans hn)) hη)

private lemma cauchySeq_iterate_of_rightLt {α : Type*} [MetricSpace α] {T : α → α} {φ : ℝ → ℝ}
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) (hlt : ∀ t : ℝ, 0 < t → φ t < t)
    (hbound : ∀ t : ℝ, 0 < t → ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η) (x₀ : α) :
    CauchySeq (fun n : ℕ ↦ T^[n] x₀) := by
  classical
  let x : ℕ → α := fun n ↦ T^[n] x₀
  let a : ℕ → ℝ := fun n ↦ dist (x (n + 1)) (x n)
  have ha_tend : Tendsto a atTop (𝓝 0) := tendsto_dist_iterate_succ_zero hT hlt hbound x₀
  by_contra hcauchy
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε, hε, hnot⟩ := hcauchy
  obtain ⟨η, hη, hev⟩ := hbound ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ha_tend) (min (ε / 2) ((ε - η) / 4))
    (lt_min (half_pos hε) (by linarith))
  have hK_half : ∀ n ≥ K, a n < ε / 2 := fun n hn ↦ by
    have h1 := hK n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hpair : ∀ k : ℕ, ∃ m n : ℕ, k ≤ n ∧ n < m ∧ ε ≤ dist (x m) (x n) := fun k ↦ by
    obtain ⟨p, hp, q, hq, hpq⟩ := hnot k
    rcases lt_trichotomy p q with hlt_pq | rfl | hgt_pq
    · exact ⟨q, p, hp, hlt_pq, by rwa [dist_comm]⟩
    · simp only [dist_self] at hpq
      exact False.elim (lt_irrefl 0 (hε.trans_le hpq))
    · exact ⟨p, q, hq, hgt_pq, hpq⟩
  have hstep : ∀ k ≥ K, ∃ m n : ℕ,
      k ≤ n ∧ n + 1 < m ∧ dist (x (m - 1)) (x n) < ε ∧ ε ≤ dist (x m) (x n) := by
    intro k hk
    have hfind : ∀ n : ℕ, (∃ m : ℕ, n < m ∧ ε ≤ dist (x m) (x n)) →
        k ≤ n → ∃ m : ℕ, n + 1 < m ∧ dist (x (m - 1)) (x n) < ε ∧ ε ≤ dist (x m) (x n) := by
      intro n hne hn_ge
      let P : ℕ → Prop := fun m ↦ n < m ∧ ε ≤ dist (x m) (x n)
      have hm_spec : n < Nat.find hne ∧ ε ≤ dist (x (Nat.find hne)) (x n) := Nat.find_spec hne
      have hm_gt_succ : n + 1 < Nat.find hne := by
        by_contra hle
        have heq : Nat.find hne = n + 1 := by omega
        have ha_lt := hK_half n (hk.trans hn_ge)
        have hε_le : ε ≤ a n := by simpa [a, heq] using hm_spec.2
        linarith
      have hprev_lt : dist (x (Nat.find hne - 1)) (x n) < ε := by
        by_contra hge
        have hprev_ge : ε ≤ dist (x (Nat.find hne - 1)) (x n) := not_lt.mp hge
        have hlt_find : Nat.find hne - 1 < Nat.find hne := by omega
        have hnot_P : ¬ P (Nat.find hne - 1) := Nat.find_min hne hlt_find
        exact hnot_P ⟨by omega, hprev_ge⟩
      exact ⟨Nat.find hne, hm_gt_succ, hprev_lt, hm_spec.2⟩
    have hnk : ∃ n : ℕ, k ≤ n ∧ ∃ m : ℕ, n < m ∧ ε ≤ dist (x m) (x n) := by
      obtain ⟨m, n, hn, hnm, hd⟩ := hpair k
      exact ⟨n, hn, m, hnm, hd⟩
    obtain ⟨n, hn_ge, hne⟩ := hnk
    obtain ⟨m, hm1, hm2, hm3⟩ := hfind n hne hn_ge
    exact ⟨m, n, hn_ge, hm1, hm2, hm3⟩
  let mSeq : ℕ → ℕ := fun k ↦ if hk : K ≤ k then (hstep k hk).choose else 0
  let nSeq : ℕ → ℕ := fun k ↦ if hk : K ≤ k then (hstep k hk).choose_spec.choose else 0
  let dSeq : ℕ → ℝ := fun k ↦ dist (x (mSeq k)) (x (nSeq k))
  have hmSeq_eq : ∀ k (hk : K ≤ k), mSeq k = (hstep k hk).choose := fun k hk ↦ by
    simp only [mSeq, hk, ↓reduceDIte]
  have hnSeq_eq : ∀ k (hk : K ≤ k), nSeq k = (hstep k hk).choose_spec.choose := fun k hk ↦ by
    simp only [nSeq, hk, ↓reduceDIte]
  have hd_mem : ∀ᶠ k in atTop, dSeq k ∈ Ici ε := by
    rw [eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    dsimp [dSeq]
    rw [hmSeq_eq k hk, hnSeq_eq k hk]
    exact (hstep k hk).choose_spec.choose_spec.2.2.2
  have hd_tend : Tendsto dSeq atTop (𝓝 ε) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp ha_tend r hr
    refine ⟨max K K₁, fun k hk ↦ ?_⟩
    have hkK : K ≤ k := (le_max_left K K₁).trans hk
    have hkK₁ : K₁ ≤ k := (le_max_right K K₁).trans hk
    have hspec := (hstep k hkK).choose_spec.choose_spec
    have hm_gt : nSeq k + 1 < mSeq k := by
      rw [hmSeq_eq k hkK, hnSeq_eq k hkK]
      exact hspec.2.1
    have hprev_lt : dist (x (mSeq k - 1)) (x (nSeq k)) < ε := by
      rw [hmSeq_eq k hkK, hnSeq_eq k hkK]
      exact hspec.2.2.1
    have hge_ε : ε ≤ dSeq k := by
      dsimp [dSeq]
      rw [hmSeq_eq k hkK, hnSeq_eq k hkK]
      exact hspec.2.2.2
    have hm1_ge : K₁ ≤ mSeq k - 1 := by
      have hn_ge : k ≤ nSeq k := by
        rw [hnSeq_eq k hkK]
        exact hspec.1
      omega
    have ha_lt_r : a (mSeq k - 1) < r := by
      have h1 := hK₁ (mSeq k - 1) hm1_ge
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    have htri : dSeq k ≤ a (mSeq k - 1) + dist (x (mSeq k - 1)) (x (nSeq k)) := by
      have hm_eq : mSeq k - 1 + 1 = mSeq k := by omega
      have htri0 := dist_triangle (x (mSeq k)) (x (mSeq k - 1)) (x (nSeq k))
      simpa [dSeq, a, hm_eq] using htri0
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_ε)]
    linarith
  have hd_within : Tendsto dSeq atTop (𝓝[Ici ε] ε) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within dSeq hd_tend hd_mem
  have hfinal : ∀ᶠ k in atTop, K ≤ k ∧ φ (dSeq k) ≤ η :=
    (eventually_ge_atTop K).and (hd_within.eventually hev)
  obtain ⟨k, hk, hφd⟩ := hfinal.exists
  have hspec := (hstep k hk).choose_spec.choose_spec
  have hn_ge : K ≤ nSeq k := hk.trans (by rw [hnSeq_eq k hk]; exact hspec.1)
  have hm_ge : K ≤ mSeq k := by
    have hm_gt : nSeq k + 1 < mSeq k := by
      rw [hmSeq_eq k hk, hnSeq_eq k hk]
      exact hspec.2.1
    omega
  have ha_m : a (mSeq k) < (ε - η) / 4 := by
    have h1 := hK (mSeq k) hm_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have ha_n : a (nSeq k) < (ε - η) / 4 := by
    have h1 := hK (nSeq k) hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have hge_ε : ε ≤ dSeq k := by
    dsimp [dSeq]
    rw [hmSeq_eq k hk, hnSeq_eq k hk]
    exact hspec.2.2.2
  have htri4 : dSeq k ≤
      a (mSeq k) + dist (x (mSeq k + 1)) (x (nSeq k + 1)) + a (nSeq k) := by
    have h1 := dist_triangle (x (mSeq k)) (x (mSeq k + 1)) (x (nSeq k))
    have h2 := dist_triangle (x (mSeq k + 1)) (x (nSeq k + 1)) (x (nSeq k))
    have hcomm1 : dist (x (mSeq k)) (x (mSeq k + 1)) = a (mSeq k) := dist_comm _ _
    have hcomm2 : dist (x (nSeq k + 1)) (x (nSeq k)) = a (nSeq k) := rfl
    linarith [h1, h2]
  have hstep_T : dist (x (mSeq k + 1)) (x (nSeq k + 1)) ≤ φ (dSeq k) := by
    simpa only [dSeq, x, Function.iterate_succ_apply'] using hT (T^[mSeq k] x₀) (T^[nSeq k] x₀)
  linarith

/-- Generalized Boyd--Wong fixed-point theorem: on a complete nonempty metric space, any map
satisfying $d(T x, T y) \le \varphi(d(x, y))$ with $\varphi(t) < t$ and
$\exists \eta < t,\, \forallᶠ s \in \mathcal{N}_{[t,\infty)}(t),\, \varphi(s) \le \eta$ for all
$t > 0$ has a unique fixed point to which every Picard orbit $T^n(x_0)$ converges. -/
theorem tendsto_iterate_fixedPoint_of_rightLt {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] (T : α → α) (φ : ℝ → ℝ) (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t)
    (hbound : ∀ t : ℝ, 0 < t → ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η) :
    ∃ xStar : α, IsFixedPt T xStar ∧ (∀ y : α, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ : α, Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 xStar) := by
  have hlip : LipschitzWith 1 T := lipschitzWith_one_of_dist_le hT hlt
  have hunique : ∀ x y : α, IsFixedPt T x → IsFixedPt T y → x = y := by
    intro x y hx hy
    by_contra hne
    have hpos : 0 < dist x y := dist_pos.mpr hne
    have h1 := hT x y
    rw [hx.eq, hy.eq] at h1
    exact (hlt (dist x y) hpos).not_ge h1
  obtain ⟨xbase⟩ := ‹Nonempty α›
  have hcauchy0 : CauchySeq (fun n : ℕ ↦ T^[n] xbase) :=
    cauchySeq_iterate_of_rightLt hT hlt hbound xbase
  obtain ⟨xStar, hxStar_tend⟩ := cauchySeq_tendsto_of_complete hcauchy0
  have hfp_of_tend : ∀ {x₀ x : α}, Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 x) → IsFixedPt T x :=
    fun {x₀ x} htx ↦ tendsto_nhds_unique (hlip.continuous.continuousAt.tendsto.comp htx)
      (by simpa only [Function.comp_def, ← Function.iterate_succ_apply'] using
        htx.comp (tendsto_add_atTop_nat 1))
  have hxStar_fp : IsFixedPt T xStar := hfp_of_tend hxStar_tend
  refine ⟨xStar, hxStar_fp, fun y hy ↦ hunique y xStar hy hxStar_fp, fun x₀ ↦ ?_⟩
  obtain ⟨yStar, hyStar_tend⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_iterate_of_rightLt hT hlt hbound x₀)
  have hyStar_fp : IsFixedPt T yStar := hfp_of_tend hyStar_tend
  rwa [hunique yStar xStar hyStar_fp hxStar_fp] at hyStar_tend

/-- Generalized Boyd--Wong uniqueness-and-existence fixed-point statement under the right-limit
upper bound $\exists \eta < t,\, \forallᶠ s \in \mathcal{N}_{[t,\infty)}(t),\, \varphi(s) \le \eta$.
-/
theorem existsUnique_fixedPoint_of_rightLt {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] (T : α → α) (φ : ℝ → ℝ) (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t)
    (hbound : ∀ t : ℝ, 0 < t → ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η) :
    ∃! xStar : α, IsFixedPt T xStar := by
  obtain ⟨xStar, hxStar, hunique, _⟩ :=
    tendsto_iterate_fixedPoint_of_rightLt T φ hT hlt hbound
  exact ⟨xStar, hxStar, hunique⟩

namespace IsBoydWongGauge

/-- **Boyd--Wong Fixed-Point Theorem** (1969): if $(X, d)$ is a complete nonempty metric space,
$\varphi$ is a Boyd--Wong gauge, and $T : X \to X$ satisfies $d(T x, T y) \le \varphi(d(x, y))$
for all $x, y \in X$, then $T$ has a unique fixed point in $X$ and every Picard orbit converges
to it. -/
theorem tendsto_iterate_fixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {T : α → α} {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    ∃ xStar : α, IsFixedPt T xStar ∧ (∀ y : α, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ : α, Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 xStar) :=
  tendsto_iterate_fixedPoint_of_rightLt T φ hT (fun _ ht ↦ hφ.lt ht)
    (fun _ ht ↦ hφ.exists_lt_eventually_le ht)

/-- **Boyd--Wong Fixed-Point Theorem** (existence and uniqueness form): under `IsBoydWongGauge φ`
and $d(T x, T y) \le \varphi(d(x, y))$ on a complete nonempty metric space, $T$ admits a unique
fixed point. -/
theorem existsUnique_fixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {T : α → α} {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    ∃! xStar : α, IsFixedPt T xStar :=
  existsUnique_fixedPoint_of_rightLt T φ hT (fun _ ht ↦ hφ.lt ht)
    (fun _ ht ↦ hφ.exists_lt_eventually_le ht)

/-- Subset Boyd--Wong fixed-point theorem: if $s \subseteq X$ is a closed nonempty
forward-invariant subset of a complete metric space and $T$ satisfies
$d(T x, T y) \le \varphi(d(x, y))$ on $s$ for a Boyd--Wong gauge $\varphi$, then $T$ has a unique
fixed point in $s$ and Picard orbits starting in $s$ converge to it. -/
theorem existsUnique_fixedPointOn {α : Type*} [MetricSpace α] [CompleteSpace α] {s : Set α}
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) {T : α → α} (hmaps : MapsTo T s s)
    {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ φ (dist x y)) :
    ∃ xStar ∈ s, IsFixedPt T xStar ∧ (∀ y ∈ s, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ ∈ s, Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 xStar) := by
  have : Nonempty s := hs_ne.to_subtype
  have : CompleteSpace s := hs_closed.isComplete.completeSpace_coe
  let R : s → s := hmaps.restrict T s s
  obtain ⟨⟨xStar, hxStar_mem⟩, hxStar_fp, hunique, htend⟩ :=
    hφ.tendsto_iterate_fixedPoint (T := R) fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ hT x hx y hy
  refine ⟨xStar, hxStar_mem, Subtype.ext_iff.mp hxStar_fp, ?_, ?_⟩
  · intro y hy hy_fp
    exact Subtype.ext_iff.mp (hunique ⟨y, hy⟩ (Subtype.ext hy_fp))
  · intro x₀ hx₀
    have hcoe := (continuous_subtypeVal.tendsto ⟨xStar, hxStar_mem⟩).comp (htend ⟨x₀, hx₀⟩)
    have hfun : (Subtype.val ∘ fun n ↦ R^[n] ⟨x₀, hx₀⟩) = fun n ↦ T^[n] x₀ := by
      ext n
      dsimp only [comp_apply, R]
      exact (congrArg (fun f : s →
        s ↦ (f ⟨x₀, hx₀⟩).val) (MapsTo.iterate_restrict hmaps n)).trans rfl
    rwa [hfun] at hcoe

end IsBoydWongGauge

/-- The unique fixed point of a Boyd--Wong contraction $T$ on a complete nonempty metric space. -/
noncomputable def boydWongFixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) : α :=
  Classical.choose (hφ.tendsto_iterate_fixedPoint hT)

/-- Defining specification of `boydWongFixedPoint` via `Classical.choose`. -/
lemma boydWongFixedPoint_def {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    boydWongFixedPoint T hφ hT = Classical.choose (hφ.tendsto_iterate_fixedPoint hT) :=
  rfl

/-- `boydWongFixedPoint` is a fixed point of $T$. -/
theorem boydWongFixedPoint_isFixedPt {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    IsFixedPt T (boydWongFixedPoint T hφ hT) :=
  (Classical.choose_spec (hφ.tendsto_iterate_fixedPoint hT)).1

/-- Uniqueness of `boydWongFixedPoint`: every fixed point of $T$ coincides with
`boydWongFixedPoint T hφ hT`. -/
theorem eq_boydWongFixedPoint_of_isFixedPt {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) {y : α} (hy : IsFixedPt T y) :
    y = boydWongFixedPoint T hφ hT :=
  (Classical.choose_spec (hφ.tendsto_iterate_fixedPoint hT)).2.1 y hy

/-- Pointwise evaluation `T (boydWongFixedPoint T hφ hT) = boydWongFixedPoint T hφ hT`. -/
lemma boydWongFixedPoint_apply {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    T (boydWongFixedPoint T hφ hT) = boydWongFixedPoint T hφ hT :=
  boydWongFixedPoint_isFixedPt T hφ hT

/-- Every Picard orbit $T^n(x_0)$ converges to `boydWongFixedPoint T hφ hT`. -/
theorem tendsto_iterate_boydWongFixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) (x₀ : α) :
    Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 (boydWongFixedPoint T hφ hT)) :=
  (Classical.choose_spec (hφ.tendsto_iterate_fixedPoint hT)).2.2 x₀

end BoydWongFixedPoint

section WitnessesAndSharpness

/-- Sublinear self-map $g(s) = \frac{s}{1 + |s|}$ on $\mathbb{R}$, satisfying a genuine Boyd--Wong
contraction with gauge $t \mapsto \frac{t}{1 + t / 2}$ while failing every global strict Lipschitz
bound $k < 1$. -/
noncomputable def sublinearBoydWongMap (s : ℝ) : ℝ :=
  s / (1 + |s|)

/-- Equational unfolding of `sublinearBoydWongMap`. -/
lemma sublinearBoydWongMap_def :
    sublinearBoydWongMap = fun s : ℝ ↦ s / (1 + |s|) :=
  rfl

/-- Pointwise evaluation of `sublinearBoydWongMap`. -/
@[simp, grind =]
lemma sublinearBoydWongMap_apply (s : ℝ) :
    sublinearBoydWongMap s = s / (1 + |s|) :=
  rfl

private lemma sublinearBoydWongMap_bound_nonneg_nonpos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u / (1 + u) + v / (1 + v) ≤ (u + v) / (1 + (u + v) / 2) := by
  have hd1 : 0 < (1 + u) * (1 + v) := by positivity
  have hd2 : 0 < 1 + (u + v) / 2 := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hd1 hd2]
  nlinarith [sq_nonneg (u - v)]

private lemma sublinearBoydWongMap_bound_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u / (1 + u) - v / (1 + v)| ≤ |u - v| / (1 + |u - v| / 2) := by
  have hd1 : 0 < (1 + u) * (1 + v) := by positivity
  have hd2 : 0 < 1 + |u - v| / 2 := by positivity
  have heq : u / (1 + u) - v / (1 + v) = (u - v) / ((1 + u) * (1 + v)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    ring_nf
  rw [heq, abs_div, abs_of_pos hd1]
  rw [div_le_div_iff₀ hd1 hd2]
  have habs : |u - v| ≤ u + v := by
    rw [abs_le]
    constructor <;> linarith
  have h1 : 1 + |u - v| / 2 ≤ (1 + u) * (1 + v) := by nlinarith
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- Exact Boyd--Wong modulus bound for `sublinearBoydWongMap`: for all $s, t \in \mathbb{R}$,
$|g(s) - g(t)| \le \frac{|s - t|}{1 + |s - t| / 2}$. -/
theorem abs_sublinearBoydWongMap_sub_le (s t : ℝ) :
    dist (sublinearBoydWongMap s) (sublinearBoydWongMap t) ≤
      dist s t / (1 + dist s t / 2) := by
  simp only [Real.dist_eq, sublinearBoydWongMap_apply]
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · simp only [abs_of_nonneg hs, abs_of_nonneg ht]
    exact sublinearBoydWongMap_bound_nonneg hs ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have heq : s / (1 + |s|) - t / (1 + |t|) = s / (1 + s) + (-t) / (1 + -t) := by
      rw [abs_of_nonneg hs, abs_of_nonpos ht]
      ring
    have hdiff : |s - t| = s + -t := by
      rw [abs_of_nonneg (sub_nonneg.mpr (ht.trans hs))]
      ring
    rw [heq, abs_of_nonneg (by positivity), hdiff]
    exact sublinearBoydWongMap_bound_nonneg_nonpos hs hnt
  · have hns : 0 ≤ -s := neg_nonneg.mpr hs
    have heq : s / (1 + |s|) - t / (1 + |t|) = -((-s) / (1 + -s) + t / (1 + t)) := by
      rw [abs_of_nonpos hs, abs_of_nonneg ht]
      ring
    have hdiff : |s - t| = -s + t := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity), hdiff]
    exact sublinearBoydWongMap_bound_nonneg_nonpos hns ht
  · have hns : 0 ≤ -s := neg_nonneg.mpr hs
    have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [abs_of_nonpos hs, abs_of_nonpos ht]
    have h1 : s / (1 + -s) - t / (1 + -t) = -((-s) / (1 + -s) - (-t) / (1 + -t)) := by ring
    have h2 : |s - t| = |(-s) - (-t)| := by rw [← abs_neg, neg_sub, sub_eq_add_neg]; ring_nf
    rw [h1, abs_neg, h2]
    exact sublinearBoydWongMap_bound_nonneg hns hnt

/-- `sublinearBoydWongMap` is not a strict Lipschitz contraction for any $k < 1$ (showing that
the Banach fixed-point theorem does not apply globally). -/
theorem not_lipschitzWith_sublinearBoydWongMap {k : ℝ≥0} (hk : k < 1) :
    ¬ LipschitzWith k sublinearBoydWongMap := by
  intro hlip
  have hkpos : (0 : ℝ) < 1 - (k : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hk)
  let r : ℝ := (1 - (k : ℝ)) / (2 * (k : ℝ) + 2)
  have hr_pos : 0 < r := div_pos hkpos (by positivity)
  have hbound := hlip.dist_le_mul r (-r)
  have hnorm : dist (sublinearBoydWongMap r) (sublinearBoydWongMap (-r)) = 2 * r / (1 + r) := by
    rw [Real.dist_eq, sublinearBoydWongMap_apply, sublinearBoydWongMap_apply, abs_neg,
      abs_of_pos hr_pos, neg_div, sub_neg_eq_add, ← two_mul,
      abs_of_pos (by positivity : 0 < 2 * (r / (1 + r)))]
    ring
  have hdist : dist r (-r) = 2 * r := by
    rw [Real.dist_eq, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hnorm, hdist] at hbound
  have hdiv : 2 * r / (1 + r) ≤ (k : ℝ) * (2 * r) ↔ 1 ≤ (k : ℝ) * (1 + r) := by
    have hr1 : 0 < 1 + r := by positivity
    rw [div_le_iff₀ hr1]
    constructor <;> intro h <;> nlinarith
  have hk_mul : (k : ℝ) * (1 + r) < 1 := by
    have hk1 : (k : ℝ) < 1 := NNReal.coe_lt_one.mpr hk
    have hk0 : 0 ≤ (k : ℝ) := k.val_nonneg
    have hr_bound : r ≤ (1 - (k : ℝ)) / 2 := by
      dsimp [r]
      exact div_le_div_of_nonneg_left hkpos.le (by positivity) (by linarith)
    nlinarith
  exact hk_mul.not_ge (hdiv.mp hbound)

/-- Every Picard orbit of `sublinearBoydWongMap` on $\mathbb{R}$ converges to the unique fixed
point $0$, verified via the Boyd--Wong fixed-point theorem with gauge
$t \mapsto \frac{t}{1 + t / 2}$. -/
theorem tendsto_iterate_sublinearBoydWongMap (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ sublinearBoydWongMap^[n] x₀) atTop (𝓝 0) := by
  have hφ : IsBoydWongGauge (fun t : ℝ ↦ 1 * t / (1 + (1 / 2) * t)) :=
    isBoydWongGauge_mul_div_one_add le_rfl (by norm_num)
  have hcontr : ∀ x y : ℝ, dist (sublinearBoydWongMap x) (sublinearBoydWongMap y) ≤
      1 * dist x y / (1 + (1 / 2) * dist x y) := fun x y ↦ by
    simpa [one_mul, div_eq_mul_inv, mul_comm] using abs_sublinearBoydWongMap_sub_le x y
  have hfp0 : IsFixedPt sublinearBoydWongMap 0 := by simp [IsFixedPt]
  have huniq := eq_boydWongFixedPoint_of_isFixedPt sublinearBoydWongMap hφ hcontr hfp0
  simpa only [← huniq] using
    tendsto_iterate_boydWongFixedPoint sublinearBoydWongMap hφ hcontr x₀

/-- Sharpness witness for completeness: the half-open interval $(0, 1] \subseteq \mathbb{R}$ is
nonempty and $x \mapsto x / 2$ contracts with Boyd--Wong gauge $t \mapsto t / 2$, yet has no
fixed point in $(0, 1]$. -/
theorem exists_no_fixedPoint_boydWong_incomplete :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nonempty X) (T : X → X) (φ : ℝ → ℝ),
      IsBoydWongGauge φ ∧ (∀ x y : X, dist (T x) (T y) ≤ φ (dist x y)) ∧
        ∀ x : X, ¬ IsFixedPt T x := by
  let T : Ioc (0 : ℝ) 1 → Ioc (0 : ℝ) 1 :=
    fun x ↦ ⟨x.val / 2, half_pos x.property.1, by linarith [x.property.2]⟩
  refine ⟨Ioc (0 : ℝ) 1, inferInstance, ⟨⟨1, zero_lt_one, le_rfl⟩⟩, T, fun t ↦ (1 / 2 : ℝ) * t,
    isBoydWongGauge_const_mul (by norm_num), ?_, ?_⟩
  · intro x y
    change dist (x.val / 2) (y.val / 2) ≤ (1 / 2 : ℝ) * dist x.val y.val
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_two]
    ring_nf
    exact le_rfl
  · intro ⟨x, hx0, _⟩ hfp
    have heq : x / 2 = x := congrArg Subtype.val hfp
    linarith

private noncomputable def natUltrDist (m n : ℕ) : ℝ :=
  if m = n then 0 else max (1 + (2 : ℝ)⁻¹ ^ m) (1 + (2 : ℝ)⁻¹ ^ n)

private lemma natUltrDist_pos {m n : ℕ} (hmn : m ≠ n) : 1 < natUltrDist m n := by
  simp only [natUltrDist, hmn, ↓reduceIte]
  have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  exact lt_max_of_lt_left (by linarith)

private lemma natUltrDist_nonneg (m n : ℕ) : 0 ≤ natUltrDist m n := by
  by_cases h : m = n
  · simp [natUltrDist, h]
  · exact zero_le_one.trans (natUltrDist_pos h).le

private lemma natUltrDist_triangle (m n k : ℕ) :
    natUltrDist m k ≤ natUltrDist m n + natUltrDist n k := by
  by_cases hmk : m = k
  · subst hmk
    simp only [natUltrDist, ↓reduceIte]
    exact add_nonneg (natUltrDist_nonneg m n) (natUltrDist_nonneg n m)
  · by_cases hmn : m = n
    · subst hmn; simp [natUltrDist]
    · by_cases hnk : n = k
      · subst hnk; simp [natUltrDist]
      · simp only [natUltrDist, hmk, hmn, hnk, ↓reduceIte]
        have h1 : 1 + (2 : ℝ)⁻¹ ^ m ≤
            max (1 + (2 : ℝ)⁻¹ ^ m) (1 + (2 : ℝ)⁻¹ ^ n) +
              max (1 + (2 : ℝ)⁻¹ ^ n) (1 + (2 : ℝ)⁻¹ ^ k) :=
          (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
        have h2 : 1 + (2 : ℝ)⁻¹ ^ k ≤
            max (1 + (2 : ℝ)⁻¹ ^ m) (1 + (2 : ℝ)⁻¹ ^ n) +
              max (1 + (2 : ℝ)⁻¹ ^ n) (1 + (2 : ℝ)⁻¹ ^ k) :=
          (le_max_right _ _).trans (le_add_of_nonneg_left (by positivity))
        exact max_le h1 h2

private structure NatUltr where
  val : ℕ

section NatUltrWitness

@[instance_reducible]
private noncomputable def natUltrMetric : MetricSpace NatUltr where
  dist m n := natUltrDist m.val n.val
  dist_self m := by simp [natUltrDist]
  dist_comm m n := by
    by_cases h : m.val = n.val
    · simp [natUltrDist, h]
    · simp [natUltrDist, h, Ne.symm h, max_comm]
  dist_triangle m n k := natUltrDist_triangle m.val n.val k.val
  eq_of_dist_eq_zero {m n} h := by
    by_contra hne
    have hmnd : m.val ≠ n.val := fun hd ↦ hne (by cases m; cases n; congr)
    exact absurd h (zero_lt_one.trans (natUltrDist_pos hmnd)).ne'

attribute [local instance] natUltrMetric

private lemma completeSpace_natUltrMetric : CompleteSpace NatUltr := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt : natUltrDist (u n).val (u N).val < 1 / 2 := hN n hn N le_rfl
  have heq : (u n).val = (u N).val := by
    by_contra hne
    have hgt : 1 < natUltrDist (u n).val (u N).val := natUltrDist_pos hne
    linarith
  have hueq : u n = u N := by
    cases h1 : u n; cases h2 : u N
    rw [h1, h2] at heq
    exact congrArg NatUltr.mk heq
  simpa [hueq] using hε

end NatUltrWitness

/-- Sharpness witness for right upper semicontinuity: there exist a complete nonempty metric space
$(X, d)$, a gauge $\varphi$ satisfying $\varphi(t) < t$ for every $t > 0$, and a self-map $T$ with
$d(T x, T y) \le \varphi(d(x, y))$ everywhere, yet $T$ has no fixed point. -/
theorem exists_no_fixedPoint_complete_ultrametric_without_usc :
    ∃ (X : Type) (m : MetricSpace X) (_ : @CompleteSpace X m.toUniformSpace) (_ : Nonempty X)
      (T : X → X) (φ : ℝ → ℝ),
      (∀ t : ℝ, 0 < t → φ t < t) ∧
        (∀ x y : X, @dist X m.toDist (T x) (T y) ≤ φ (@dist X m.toDist x y)) ∧
        ∀ x : X, ¬ IsFixedPt T x := by
  let φ : ℝ → ℝ := fun t ↦ if t ≤ 1 then t / 2 else (t + 1) / 2
  refine ⟨NatUltr, natUltrMetric, completeSpace_natUltrMetric, ⟨⟨0⟩⟩,
    fun n ↦ ⟨n.val + 1⟩, φ, not_isBoydWongGauge_ultrametricJump.1, ?_, fun n hfp ↦ ?_⟩
  · intro x y
    change natUltrDist (x.val + 1) (y.val + 1) ≤ φ (natUltrDist x.val y.val)
    by_cases hxy : x.val = y.val
    · simp [natUltrDist, hxy, φ]
    · have hsucc_ne : x.val + 1 ≠ y.val + 1 := Nat.succ_ne_succ_iff.mpr hxy
      have hgt1 : ¬ natUltrDist x.val y.val ≤ 1 := not_le.mpr (natUltrDist_pos hxy)
      have hval : natUltrDist x.val y.val =
          max (1 + (2 : ℝ)⁻¹ ^ x.val) (1 + (2 : ℝ)⁻¹ ^ y.val) := by
        simp only [natUltrDist, hxy, ↓reduceIte]
      have hsval : natUltrDist (x.val + 1) (y.val + 1) =
          max (1 + (2 : ℝ)⁻¹ ^ (x.val + 1)) (1 + (2 : ℝ)⁻¹ ^ (y.val + 1)) := by
        simp only [natUltrDist, hsucc_ne, ↓reduceIte]
      have hphi : φ (natUltrDist x.val y.val) = (natUltrDist x.val y.val + 1) / 2 := by
        simp only [φ, hgt1, ↓reduceIte]
      rw [hphi, hval, hsval, pow_succ, pow_succ, le_div_iff₀ two_pos]
      rcases le_total ((2 : ℝ)⁻¹ ^ x.val) ((2 : ℝ)⁻¹ ^ y.val) with hle | hle
      · have h1 : (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        have hmax1 : max (1 + (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹)
            (1 + (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹) = 1 + (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹ :=
          max_eq_right (by linarith)
        have hmax2 : max (1 + (2 : ℝ)⁻¹ ^ x.val) (1 + (2 : ℝ)⁻¹ ^ y.val) =
            1 + (2 : ℝ)⁻¹ ^ y.val :=
          max_eq_right (by linarith)
        rw [hmax1, hmax2]
        linarith
      · have h1 : (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        have hmax1 : max (1 + (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹)
            (1 + (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹) = 1 + (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹ :=
          max_eq_left (by linarith)
        have hmax2 : max (1 + (2 : ℝ)⁻¹ ^ x.val) (1 + (2 : ℝ)⁻¹ ^ y.val) =
            1 + (2 : ℝ)⁻¹ ^ x.val :=
          max_eq_left (by linarith)
        rw [hmax1, hmax2]
        linarith
  · have := congrArg NatUltr.val hfp
    dsimp at this
    omega

end WitnessesAndSharpness

end Metric
