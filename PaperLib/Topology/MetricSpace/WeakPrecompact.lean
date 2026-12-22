/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.WeakMetric

/-!
# Precompactness, Hereditary Precompactness, and Left K-Cauchy Sequences in Weak Metric Spaces

This module develops precompactness (`Metric.IsWeakPrecompact`) and hereditary precompactness
(`Metric.IsHereditarilyWeakPrecompact`) for binary distance functions and weak metrics
(`Metric.IsWeakMetric`), the sum-symmetrized metric (`Metric.symmetrizeSumDist`,
`Metric.symmetrizeSumMetricSpace`), and the Künzi--Mršević--Reilly--Vamanamurthy (1993)
characterization of hereditary precompactness via left K-Cauchy subsequences
(`Metric.isHereditarilyWeakPrecompact_iff_forall_seq_exists_isWeakCauchy`), all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Metric.IsWeakPrecompact`, `Metric.IsHereditarilyWeakPrecompact`: forward-ball precompactness
  and subspace-hereditary forward-ball precompactness for $\delta : X \to X \to \mathbb{R}$.
* `Metric.symmetrizeSumDist`, `Metric.symmetrizeSumMetricSpace`: sum symmetrization
  $\delta_s(x, y) = \delta(x, y) + \delta(y, x)$ and its canonical `MetricSpace` structure.

## Main results

* `Metric.isWeakPrecompact_dist_iff_totallyBounded`,
  `Metric.isHereditarilyWeakPrecompact_dist_iff_totallyBounded`: equivalence with `TotallyBounded`
  for pseudometric spaces.
* `Metric.symmetrizeDist_le_symmetrizeSumDist`,
  `Metric.symmetrizeSumDist_le_two_mul_symmetrizeDist`: uniform equivalence of
  `symmetrizeSumDist` and `symmetrizeDist`.
* `Metric.IsHereditarilyWeakPrecompact.exists_subseq_isWeakCauchy`,
  `Metric.isHereditarilyWeakPrecompact_of_forall_seq_exists_isWeakCauchy`,
  `Metric.isHereditarilyWeakPrecompact_iff_forall_seq_exists_isWeakCauchy`:
  Künzi--Mršević--Reilly--Vamanamurthy Theorem 3: a premetric space is hereditarily
  weak-precompact iff every sequence admits a forward weak-Cauchy (left K-Cauchy) subsequence.
* `Metric.totallyBounded_symmetrizeSumMetricSpace`: if both $\delta$ and its dual $\delta^*$ are
  hereditarily weak-precompact, then $(X, \delta_s)$ is totally bounded.
* `Metric.IsHereditarilyWeakPrecompact.dual_of_forall_lt_imp_lt`,
  `Metric.IsHereditarilyWeakPrecompact.dual_of_le_mul`: sufficient symmetry conditions transferring
  hereditary weak precompactness from $\delta$ to its dual $\delta^*$.
* `Metric.isHereditarilyWeakPrecompact_Icc_real`,
  `Metric.exists_weakPrecompact_not_isHereditarilyWeakPrecompact`: non-vacuity on $[0, 1]$ and
  separation witness showing precompactness is not hereditary in general weak metric spaces.

## References

* H. P. A. Künzi, M. Mršević, I. L. Reilly, and M. K. Vamanamurthy, *Convergence, precompactness
  and symmetry in quasi-uniform spaces*, Math. Japon. 38 (1993), 239--253.
* [R. Engelking, *General Topology*][engelking1989], 2nd ed., Sigma Series in Pure Mathematics,
  vol. 6, Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4, MR1039321.
* Olesia Zavarzina, *On expand-contract plasticity in quasi-metric spaces*, arXiv:2207.11513
  (2022) (source licensed under CC BY 4.0).

## Tags

weak metric, quasi-metric, precompactness, hereditary precompactness, left K-Cauchy
-/

public section

open Filter Function Set

namespace Metric

section Precompactness

variable {X : Type*}

/-- A binary distance function $\delta : X \to X \to \mathbb{R}$ is *weak-precompact* if for every
$\varepsilon > 0$ there exists a finite subset $Y \subseteq X$ whose forward $\varepsilon$-balls
cover $X$. -/
@[expose] def IsWeakPrecompact (δ : X → X → ℝ) : Prop :=
  ∀ ε > 0, ∃ Y : Finset X, ∀ z : X, ∃ x ∈ Y, δ x z < ε

/-- Definitional unfolding of `Metric.IsWeakPrecompact`. -/
lemma isWeakPrecompact_def (δ : X → X → ℝ) :
    IsWeakPrecompact δ = (∀ ε > 0, ∃ Y : Finset X, ∀ z : X, ∃ x ∈ Y, δ x z < ε) := rfl

/-- Equational characterization of `Metric.IsWeakPrecompact`. -/
lemma isWeakPrecompact_iff {δ : X → X → ℝ} :
    IsWeakPrecompact δ ↔ ∀ ε > 0, ∃ Y : Finset X, ∀ z : X, ∃ x ∈ Y, δ x z < ε := Iff.rfl

/-- `IsWeakPrecompact δ` expressed as covering `Set.univ` by forward open balls. -/
theorem isWeakPrecompact_iff_univ_subset_iUnion_forwardOpenBall {δ : X → X → ℝ} :
    IsWeakPrecompact δ ↔
      ∀ ε > 0, ∃ Y : Finset X,
        (Set.univ : Set X) ⊆ ⋃ x ∈ Y, QuasiUniformity.forwardOpenBall δ x ε := by
  simp [IsWeakPrecompact, Set.subset_def]

/-- A binary distance function $\delta : X \to X \to \mathbb{R}$ is *hereditarily weak-precompact*
if every subset $S \subseteq X$ is weak-precompact with respect to the restricted distance. -/
@[expose] def IsHereditarilyWeakPrecompact (δ : X → X → ℝ) : Prop :=
  ∀ S : Set X, ∀ ε > 0, ∃ Y : Finset S, ∀ z : S, ∃ x ∈ Y, δ x.val z.val < ε

/-- Definitional unfolding of `Metric.IsHereditarilyWeakPrecompact`. -/
lemma isHereditarilyWeakPrecompact_def (δ : X → X → ℝ) :
    IsHereditarilyWeakPrecompact δ =
      (∀ S : Set X, ∀ ε > 0, ∃ Y : Finset S, ∀ z : S, ∃ x ∈ Y, δ x.val z.val < ε) := rfl

/-- Equational characterization of `Metric.IsHereditarilyWeakPrecompact`. -/
lemma isHereditarilyWeakPrecompact_iff {δ : X → X → ℝ} :
    IsHereditarilyWeakPrecompact δ ↔
      ∀ S : Set X, ∀ ε > 0, ∃ Y : Finset S, ∀ z : S, ∃ x ∈ Y, δ x.val z.val < ε := Iff.rfl

/-- Every hereditarily weak-precompact space is weak-precompact. -/
theorem IsHereditarilyWeakPrecompact.isWeakPrecompact {δ : X → X → ℝ}
    (h : IsHereditarilyWeakPrecompact δ) : IsWeakPrecompact δ := by
  classical
  intro ε hε
  obtain ⟨Y, hY⟩ := h Set.univ ε hε
  refine ⟨Y.image Subtype.val, fun z ↦ ?_⟩
  obtain ⟨x, hxY, hxz⟩ := hY ⟨z, Set.mem_univ z⟩
  exact ⟨x.val, Finset.mem_image_of_mem _ hxY, hxz⟩

/-- On any pseudometric space $X$, weak precompactness of `dist` is equivalent to
`TotallyBounded Set.univ`. -/
theorem isWeakPrecompact_dist_iff_totallyBounded [PseudoMetricSpace X] :
    IsWeakPrecompact (dist : X → X → ℝ) ↔ TotallyBounded (Set.univ : Set X) := by
  classical
  rw [Metric.totallyBounded_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨Y, hY⟩ := h ε hε
    refine ⟨(Y : Set X), Y.finite_toSet, fun z _ ↦ ?_⟩
    obtain ⟨x, hxY, hxz⟩ := hY z
    exact Set.mem_iUnion₂.mpr ⟨x, hxY, Metric.mem_ball.mpr (by simpa [dist_comm] using hxz)⟩
  · obtain ⟨t, ht_fin, ht_cov⟩ := h ε hε
    refine ⟨ht_fin.toFinset, fun z ↦ ?_⟩
    obtain ⟨x, hxt, hxz⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ z))
    exact ⟨x, ht_fin.mem_toFinset.mpr hxt, by simpa [dist_comm] using Metric.mem_ball.mp hxz⟩

/-- On any pseudometric space $X$, hereditary weak precompactness of `dist` is equivalent to
`TotallyBounded Set.univ`. -/
theorem isHereditarilyWeakPrecompact_dist_iff_totallyBounded [PseudoMetricSpace X] :
    IsHereditarilyWeakPrecompact (dist : X → X → ℝ) ↔ TotallyBounded (Set.univ : Set X) := by
  classical
  refine ⟨fun h ↦ isWeakPrecompact_dist_iff_totallyBounded.mp h.isWeakPrecompact,
    fun htb S ε hε ↦ ?_⟩
  obtain ⟨t, htS_sub, ht_fin, ht_cov⟩ := totallyBounded_iff_subset.mp
    (htb.subset (Set.subset_univ S)) {p : X × X | dist p.1 p.2 < ε}
    (Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun _ _ h ↦ h⟩)
  let htS : (Subtype.val ⁻¹' t : Set S).Finite := ht_fin.preimage Subtype.val_injective.injOn
  refine ⟨htS.toFinset, fun z ↦ ?_⟩
  obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht_cov z.property)
  exact ⟨⟨x, htS_sub hxt⟩, htS.mem_toFinset.mpr hxt, by simpa [dist_comm] using hzx⟩

end Precompactness

section SumSymmetrization

variable {X : Type*}

/-- Sum symmetrization $\delta_s(x, y) = \delta(x, y) + \delta(y, x)$ of
$\delta : X \to X \to \mathbb{R}$. -/
@[expose] def symmetrizeSumDist (δ : X → X → ℝ) (x y : X) : ℝ := δ x y + δ y x

/-- Definitional unfolding of `Metric.symmetrizeSumDist`. -/
lemma symmetrizeSumDist_def (δ : X → X → ℝ) :
    symmetrizeSumDist δ = fun x y ↦ δ x y + δ y x := rfl

/-- Pointwise evaluation of `Metric.symmetrizeSumDist`. -/
@[simp, grind =]
lemma symmetrizeSumDist_apply (δ : X → X → ℝ) (x y : X) :
    symmetrizeSumDist δ x y = δ x y + δ y x := rfl

/-- Symmetry of `Metric.symmetrizeSumDist`. -/
lemma symmetrizeSumDist_comm (δ : X → X → ℝ) (x y : X) :
    symmetrizeSumDist δ x y = symmetrizeSumDist δ y x := add_comm (δ x y) (δ y x)

/-- Sum symmetrization is invariant under passing to the dual distance. -/
@[simp, grind =]
lemma symmetrizeSumDist_dualPremetric (δ : X → X → ℝ) :
    symmetrizeSumDist (QuasiUniformity.dualPremetric δ) = symmetrizeSumDist δ := by
  ext x y
  exact add_comm (δ y x) (δ x y)

/-- Canonical `MetricSpace` structure on $X$ induced by the sum symmetrization
$\delta_s(x, y) = \delta(x, y) + \delta(y, x)$ of a weak metric $\delta$. -/
@[expose, instance_reducible]
def symmetrizeSumMetricSpace {δ : X → X → ℝ} (hδ : IsWeakMetric δ) : MetricSpace X where
  dist := symmetrizeSumDist δ
  dist_self x := by simp [hδ.self x]
  dist_comm x y := symmetrizeSumDist_comm δ x y
  dist_triangle x y z := by
    simp only [symmetrizeSumDist_apply]
    linarith [hδ.triangle x y z, hδ.triangle z y x]
  eq_of_dist_eq_zero {x y} hxy := by
    simp only [symmetrizeSumDist_apply] at hxy
    have h0 : δ x y = 0 := by linarith [hδ.nonneg x y, hδ.nonneg y x]
    exact hδ.eq_of_eq_zero h0

/-- The distance function of `Metric.symmetrizeSumMetricSpace hδ` is
`Metric.symmetrizeSumDist δ`. -/
@[simp]
theorem dist_symmetrizeSumMetricSpace {δ : X → X → ℝ} (hδ : IsWeakMetric δ) (x y : X) :
    @dist X (symmetrizeSumMetricSpace hδ).toDist x y = symmetrizeSumDist δ x y := rfl

/-- For any premetric $\delta$, $\max(\delta(x, y), \delta(y, x)) \le \delta(x, y) +
\delta(y, x)$. -/
theorem symmetrizeDist_le_symmetrizeSumDist {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsPremetric δ) (x y : X) :
    symmetrizeDist δ x y ≤ symmetrizeSumDist δ x y :=
  max_le (le_add_of_nonneg_right (hδ.nonneg y x)) (le_add_of_nonneg_left (hδ.nonneg x y))

/-- For any binary function $\delta$, $\delta(x, y) + \delta(y, x) \le
2 \max(\delta(x, y), \delta(y, x))$. -/
theorem symmetrizeSumDist_le_two_mul_symmetrizeDist (δ : X → X → ℝ) (x y : X) :
    symmetrizeSumDist δ x y ≤ 2 * symmetrizeDist δ x y := by
  simp only [symmetrizeSumDist_apply, symmetrizeDist_apply]
  linarith [le_max_left (δ x y) (δ y x), le_max_right (δ x y) (δ y x)]

end SumSymmetrization

section KMRVCharacterization

variable {X : Type*}

private lemma one_div_add_one_lt_of_inv_lt {ε : ℝ} {N m : ℕ}
    (hε : 0 < ε) (hN : 1 / ε < (N : ℝ)) (hNm : N ≤ m) :
    1 / ((m : ℝ) + 1) < ε := by
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hle : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hNm
  have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le hN_pos hle
  have h2 : 1 / ((N : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  exact h1.trans_lt h2

private lemma exists_index_and_infinite_subset {X : Type*} {δ : X → X → ℝ}
    (hhp : IsHereditarilyWeakPrecompact δ) (u : ℕ → X) {I : Set ℕ} (hI : I.Infinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ I, ∃ J : Set ℕ, J ⊆ I ∧ J.Infinite ∧ ∀ m ∈ J, n < m ∧ δ (u n) (u m) < ε := by
  obtain ⟨Y, hY⟩ := hhp (u '' I) ε hε
  have hYne : Y.Nonempty := by
    obtain ⟨m₀, hm₀⟩ := hI.nonempty
    obtain ⟨y₀, hy₀, _⟩ := hY ⟨u m₀, ⟨m₀, hm₀, rfl⟩⟩
    exact ⟨y₀, hy₀⟩
  classical
  let pick : I → Y := fun m ↦
    if hm : ∃ y ∈ Y, δ y.val (u m.val) < ε then ⟨hm.choose, hm.choose_spec.1⟩
    else ⟨hYne.choose, hYne.choose_spec⟩
  have hpick : ∀ m : I, δ (pick m).val.val (u m.val) < ε := by
    intro m
    have hm : ∃ y ∈ Y, δ y.val (u m.val) < ε := by
      simpa using hY ⟨u m.val, ⟨m.val, m.property, rfl⟩⟩
    simp only [pick, hm, ↓reduceDIte]
    exact hm.choose_spec.2
  have : Infinite I := hI.to_subtype
  obtain ⟨y₀, hy₀_inf⟩ := Finite.exists_infinite_fiber pick
  obtain ⟨n, hnI, hny⟩ := y₀.val.property
  let J : Set ℕ := {m ∈ I | δ (u n) (u m) < ε} \ Set.Iic n
  have hJ_inf : J.Infinite := by
    have hsub : Subtype.val '' (pick ⁻¹' {y₀}) ⊆ {m ∈ I | δ (u n) (u m) < ε} := by
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨m.property, ?_⟩
      have hpy : pick m = y₀ := hm
      have h1 := hpick m
      rw [hpy, ← hny] at h1
      exact h1
    exact (((Set.infinite_coe_iff.mp hy₀_inf).image Subtype.val_injective.injOn).mono hsub).sdiff
      (Set.finite_le_nat n)
  refine ⟨n, hnI, J, fun _ hm ↦ hm.1.1, hJ_inf, fun m hm ↦ ?_⟩
  exact ⟨not_le.mp hm.2, hm.1.2⟩

/-- **Künzi--Mršević--Reilly--Vamanamurthy Theorem 3 ($\Rightarrow$)**: In a hereditarily
weak-precompact premetric space $(X, \delta)$, every sequence $u : \mathbb{N} \to X$ admits a
strictly monotone subsequence $u \circ \varphi$ that is forward weak-Cauchy (left K-Cauchy). -/
theorem IsHereditarilyWeakPrecompact.exists_subseq_isWeakCauchy {δ : X → X → ℝ}
    (hpre : QuasiUniformity.IsPremetric δ) (hhp : IsHereditarilyWeakPrecompact δ) (u : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeakCauchy δ (u ∘ φ) := by
  -- Step 1: Build a decreasing tower of infinite index sets with radii `1 / (k + 1)`.
  let Step (k : ℕ) :=
    {p : ℕ × Set ℕ //
      p.2.Infinite ∧ ∀ m ∈ p.2, p.1 < m ∧ δ (u p.1) (u m) < 1 / ((k : ℝ) + 1)}
  have h0 : ∃ p : ℕ × Set ℕ,
      p.2.Infinite ∧ ∀ m ∈ p.2, p.1 < m ∧ δ (u p.1) (u m) < 1 / ((0 : ℕ) + 1) := by
    have hpos0 : (0 : ℝ) < 1 / ((0 : ℕ) + 1) := by norm_num
    obtain ⟨n₀, _, J₀, _, hJ₀, hprop₀⟩ :=
      exists_index_and_infinite_subset hhp u Set.infinite_univ hpos0
    exact ⟨(n₀, J₀), hJ₀, hprop₀⟩
  have hsucc : ∀ k (s : Step k),
      ∃ p : ℕ × Set ℕ, p.1 ∈ s.val.2 ∧ p.2 ⊆ s.val.2 ∧
        p.2.Infinite ∧ ∀ m ∈ p.2, p.1 < m ∧ δ (u p.1) (u m) < 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    intro k s
    have hposk : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
    obtain ⟨n', hn', J', hJ'sub, hJ'inf, hprop'⟩ :=
      exists_index_and_infinite_subset hhp u s.property.1 hposk
    exact ⟨(n', J'), hn', hJ'sub, hJ'inf, hprop'⟩
  -- Step 2: Extract `φ k` and verify strict monotonicity via nested membership.
  let tower : ∀ k : ℕ, Step k :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩ fun k s ↦
      ⟨(hsucc k s).choose, (hsucc k s).choose_spec.2.2⟩
  let φ : ℕ → ℕ := fun k ↦ (tower k).val.1
  let J : ℕ → Set ℕ := fun k ↦ (tower k).val.2
  have hφ_mem : ∀ k : ℕ, φ (k + 1) ∈ J k := fun k ↦ (hsucc k (tower k)).choose_spec.1
  have hJ_sub : ∀ k : ℕ, J (k + 1) ⊆ J k := fun k ↦ (hsucc k (tower k)).choose_spec.2.1
  have hJ_le : ∀ {a b : ℕ}, a ≤ b → J b ⊆ J a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hJ_sub _).trans ih
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ ((tower k).property.2 (φ (k + 1)) (hφ_mem k)).1
  -- Step 3: Verify the forward weak-Cauchy bound along `u ∘ φ`.
  refine ⟨φ, hφ_strict, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun m n hNm hmn ↦ ?_⟩
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simpa [hpre.self] using hε
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
    have hmem : φ (m + 1 + k) ∈ J m := by
      have h1 : φ (m + k + 1) ∈ J (m + k) := hφ_mem (m + k)
      rw [Nat.add_right_comm] at h1
      exact hJ_le (Nat.le_add_right m k) h1
    have hlt_m : δ (u (φ m)) (u (φ (m + 1 + k))) < 1 / ((m : ℝ) + 1) :=
      ((tower m).property.2 _ hmem).2
    exact hlt_m.trans (one_div_add_one_lt_of_inv_lt hε hN hNm)

/-- **Künzi--Mršević--Reilly--Vamanamurthy Theorem 3 ($\Leftarrow$)**: If every sequence in $X$
admits a forward weak-Cauchy (left K-Cauchy) subsequence, then $(X, \delta)$ is hereditarily
weak-precompact. -/
theorem isHereditarilyWeakPrecompact_of_forall_seq_exists_isWeakCauchy {δ : X → X → ℝ}
    (hseq : ∀ u : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeakCauchy δ (u ∘ φ)) :
    IsHereditarilyWeakPrecompact δ := by
  classical
  by_contra hnot
  simp only [isHereditarilyWeakPrecompact_iff, not_forall, not_exists] at hnot
  obtain ⟨S, ε, hε, hcover⟩ := hnot
  -- Step 1: Any finite subset of `S` leaves a point in `S` at forward distance ≥ `ε`.
  have hstep : ∀ (u : Finset S), ∃ z : S, ∀ x ∈ u, ε ≤ δ x.val z.val := by
    intro u
    obtain ⟨z, hz⟩ := hcover u
    push Not at hz
    exact ⟨z, hz⟩
  let z₀ : S := (hstep ∅).choose
  -- Step 2: Recursively construct an `ε`-separated sequence `(x n)` in `S`.
  let State (n : ℕ) := {f : ℕ → S // ∀ i j : ℕ, i < j → j < n → ε ≤ δ (f i).val (f j).val}
  have h0 : State 0 := ⟨fun _ ↦ z₀, fun _ _ _ hj0 ↦ by omega⟩
  let nextFn : ∀ n, State n → State (n + 1) := by
    intro n s
    let finSet : Finset S := (Finset.range n).image s.val
    let z : S := (hstep finSet).choose
    have hz : ∀ x ∈ finSet, ε ≤ δ x.val z.val := (hstep finSet).choose_spec
    refine ⟨fun k ↦ if k = n then z else s.val k, fun i j hij hjn ↦ ?_⟩
    have hin : i ≠ n := by omega
    simp only [hin, ↓reduceIte]
    split_ifs with hjn_eq
    · subst hjn_eq
      exact hz _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hij))
    · exact s.property i j hij (by omega)
  let tower : ∀ n : ℕ, State n := Nat.rec h0 nextFn
  have hcompat : ∀ m k, m ≤ k → ∀ i < m, (tower k).val i = (tower m).val i := by
    intro m k hmk i him
    induction hmk with
    | refl => rfl
    | @step m' hle ih =>
      have hk_ne : i ≠ m' := (Nat.lt_of_lt_of_le him hle).ne
      dsimp only [tower, nextFn]
      rw [ite_eq_right (fun h ↦ absurd h hk_ne), ih]
  let x : ℕ → S := fun n ↦ (tower (n + 1)).val n
  have hx : ∀ i j : ℕ, i < j → ε ≤ δ (x i).val (x j).val := by
    intro i j hij
    have hi_eq : (tower (j + 1)).val i = x i :=
      hcompat (i + 1) (j + 1) (Nat.succ_le_succ hij.le) i (Nat.lt_succ_self i)
    change ε ≤ δ (x i).val ((tower (j + 1)).val j).val
    rw [← hi_eq]
    exact (tower (j + 1)).property i j hij (Nat.lt_succ_self j)
  -- Step 3: Contradict the existence of a forward weak-Cauchy subsequence of `(x n)`.
  obtain ⟨φ, hφ, hcauchy⟩ := hseq (fun n ↦ (x n).val)
  obtain ⟨N, hN⟩ := hcauchy ε hε
  have hlt : δ (x (φ N)).val (x (φ (N + 1))).val < ε := hN le_rfl (Nat.le_succ N)
  have hge : ε ≤ δ (x (φ N)).val (x (φ (N + 1))).val := hx _ _ (hφ (Nat.lt_succ_self N))
  linarith

/-- **Künzi--Mršević--Reilly--Vamanamurthy Theorem 3**: A premetric space $(X, \delta)$ is
hereditarily weak-precompact if and only if every sequence in $X$ admits a forward weak-Cauchy
(left K-Cauchy) subsequence. -/
theorem isHereditarilyWeakPrecompact_iff_forall_seq_exists_isWeakCauchy {δ : X → X → ℝ}
    (hpre : QuasiUniformity.IsPremetric δ) :
    IsHereditarilyWeakPrecompact δ ↔
      ∀ u : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeakCauchy δ (u ∘ φ) :=
  ⟨fun h u ↦ h.exists_subseq_isWeakCauchy hpre u,
   isHereditarilyWeakPrecompact_of_forall_seq_exists_isWeakCauchy⟩

end KMRVCharacterization

section SymmetrizedTotalBoundedness

variable {X : Type*}

private lemma totallyBounded_of_forall_seq_exists_cauchySeq [PseudoMetricSpace X]
    (hseq : ∀ u : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)) :
    TotallyBounded (Set.univ : Set X) := by
  rw [← isHereditarilyWeakPrecompact_dist_iff_totallyBounded]
  refine isHereditarilyWeakPrecompact_of_forall_seq_exists_isWeakCauchy fun u ↦ ?_
  obtain ⟨φ, hφ, hc⟩ := hseq u
  exact ⟨φ, hφ, isWeakCauchy_dist_iff_cauchySeq.mpr hc⟩

/-- If $(X, \delta)$ and $(X, \delta^*)$ are both hereditarily weak-precompact weak metric spaces,
then the sum-symmetrized metric space $(X, \delta_s)$ is totally bounded. -/
theorem totallyBounded_symmetrizeSumMetricSpace {δ : X → X → ℝ} (hδ : IsWeakMetric δ)
    (hhp : IsHereditarilyWeakPrecompact δ)
    (hhp_dual : IsHereditarilyWeakPrecompact (QuasiUniformity.dualPremetric δ)) :
    @TotallyBounded X (symmetrizeSumMetricSpace hδ).toUniformSpace (Set.univ : Set X) := by
  let _ : MetricSpace X := symmetrizeSumMetricSpace hδ
  refine totallyBounded_of_forall_seq_exists_cauchySeq fun u ↦ ?_
  obtain ⟨φ₁, hφ₁, hc₁⟩ := hhp.exists_subseq_isWeakCauchy hδ.1.1 u
  obtain ⟨φ₂, hφ₂, hc₂⟩ :=
    hhp_dual.exists_subseq_isWeakCauchy
      (QuasiUniformity.isPremetric_dualPremetric_iff.mpr hδ.1.1) (u ∘ φ₁)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
  rw [← isWeakCauchy_dist_iff_cauchySeq]
  intro ε hε
  have hc₁' : IsWeakCauchy δ ((u ∘ φ₁) ∘ φ₂) := hc₁.subseq hφ₂
  obtain ⟨N₁, hN₁⟩ := hc₁' (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hc₂ (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun m n hm hmn ↦ ?_⟩
  change symmetrizeSumDist δ (u (φ₁ (φ₂ m))) (u (φ₁ (φ₂ n))) < ε
  rw [symmetrizeSumDist_apply]
  have h1 : δ (u (φ₁ (φ₂ m))) (u (φ₁ (φ₂ n))) < ε / 2 :=
    hN₁ ((le_max_left N₁ N₂).trans hm) hmn
  have h2 : δ (u (φ₁ (φ₂ n))) (u (φ₁ (φ₂ m))) < ε / 2 :=
    hN₂ ((le_max_right N₁ N₂).trans hm) hmn
  linarith

/-- If $(X, \delta)$ is hereditarily weak-precompact and small forward $\delta$-balls control
small backward $\delta$-balls uniformly ($\forall \varepsilon > 0, \exists r > 0, \delta(x, y) < r
\implies \delta(y, x) < \varepsilon$), then $(X, \delta^*)$ is also hereditarily
weak-precompact. -/
theorem IsHereditarilyWeakPrecompact.dual_of_forall_lt_imp_lt {δ : X → X → ℝ}
    (hhp : IsHereditarilyWeakPrecompact δ)
    (hsymm : ∀ ε > 0, ∃ r > 0, ∀ x y : X, δ x y < r → δ y x < ε) :
    IsHereditarilyWeakPrecompact (QuasiUniformity.dualPremetric δ) := by
  intro S ε hε
  obtain ⟨r, hr, hrs⟩ := hsymm ε hε
  obtain ⟨Y, hY⟩ := hhp S r hr
  refine ⟨Y, fun z ↦ ?_⟩
  obtain ⟨x, hxY, hxz⟩ := hY z
  exact ⟨x, hxY, hrs x.val z.val hxz⟩

/-- If $(X, \delta)$ is hereditarily weak-precompact and $\delta(x, y) \le C\, \delta(y, x)$ for
some $C > 0$, then $(X, \delta^*)$ is hereditarily weak-precompact. -/
theorem IsHereditarilyWeakPrecompact.dual_of_le_mul {δ : X → X → ℝ}
    (hhp : IsHereditarilyWeakPrecompact δ) {C : ℝ} (hC : 0 < C)
    (hmul : ∀ x y : X, δ x y ≤ C * δ y x) :
    IsHereditarilyWeakPrecompact (QuasiUniformity.dualPremetric δ) := by
  refine hhp.dual_of_forall_lt_imp_lt fun ε hε ↦ ⟨ε / C, div_pos hε hC, fun x y hxy ↦ ?_⟩
  have h1 : C * δ x y < ε := (lt_div_iff₀' hC).mp hxy
  exact (hmul y x).trans_lt h1

end SymmetrizedTotalBoundedness

section Witnesses

private noncomputable def nonHereditaryDist (m n : ℕ) : ℝ :=
  if m = n then 0 else if m = 0 then 1 / ((n : ℝ) + 1) else 1

private lemma nonHereditaryDist_self (m : ℕ) : nonHereditaryDist m m = 0 := by
  simp [nonHereditaryDist]

private lemma nonHereditaryDist_nonneg (m n : ℕ) : 0 ≤ nonHereditaryDist m n := by
  dsimp only [nonHereditaryDist]
  split_ifs <;> positivity

private lemma nonHereditaryDist_le_one (m n : ℕ) : nonHereditaryDist m n ≤ 1 := by
  dsimp only [nonHereditaryDist]
  split_ifs
  · exact zero_le_one
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
    simpa [one_div] using inv_le_one_of_one_le₀ hn1
  · exact le_rfl

private lemma isWeakMetric_nonHereditaryDist : IsWeakMetric nonHereditaryDist := by
  refine ⟨⟨⟨nonHereditaryDist_nonneg, nonHereditaryDist_self⟩, fun m k n ↦ ?_⟩,
    fun m n hmn ↦ ?_⟩
  · by_cases hmn : m = n
    · subst hmn
      rw [nonHereditaryDist_self]
      exact add_nonneg (nonHereditaryDist_nonneg m k) (nonHereditaryDist_nonneg k m)
    · by_cases hmk : m = k
      · subst hmk; rw [nonHereditaryDist_self, zero_add]
      · by_cases hkn : k = n
        · subst hkn; rw [nonHereditaryDist_self, add_zero]
        · have hle1 : nonHereditaryDist m n ≤ 1 := nonHereditaryDist_le_one m n
          by_cases hk0 : k = 0
          · subst hk0
            have hmk1 : nonHereditaryDist m 0 = 1 := by simp [nonHereditaryDist, hmk]
            linarith [nonHereditaryDist_nonneg 0 n]
          · have hkn1 : nonHereditaryDist k n = 1 := by simp [nonHereditaryDist, hkn, hk0]
            linarith [nonHereditaryDist_nonneg m k]
  · dsimp only [nonHereditaryDist] at hmn
    split_ifs at hmn with h1
    · exact h1
    · exact absurd hmn (ne_of_gt (by positivity))
    · norm_num at hmn

private lemma isWeakPrecompact_nonHereditaryDist : IsWeakPrecompact nonHereditaryDist := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨insert 0 (Finset.range (N + 1)), fun z ↦ ?_⟩
  by_cases hz : z ≤ N
  · refine ⟨z, Finset.mem_insert_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hz)), ?_⟩
    simpa [nonHereditaryDist] using hε
  · refine ⟨0, Finset.mem_insert_self 0 _, ?_⟩
    have hz0 : (0 : ℕ) ≠ z := by omega
    simp only [nonHereditaryDist, hz0, ↓reduceIte]
    exact one_div_add_one_lt_of_inv_lt hε hN (Nat.le_of_not_le hz)

private lemma not_isHereditarilyWeakPrecompact_nonHereditaryDist :
    ¬ IsHereditarilyWeakPrecompact nonHereditaryDist := by
  intro hhp
  obtain ⟨Y, hY⟩ := hhp {n : ℕ | 0 < n} (1 / 2) (by norm_num)
  let N : ℕ := Y.sup (fun x ↦ x.val) + 1
  obtain ⟨x, hxY, hxz⟩ := hY ⟨N, Nat.succ_pos _⟩
  have hle : x.val ≤ Y.sup (fun y ↦ y.val) := Finset.le_sup hxY
  have hne : x.val ≠ N := by omega
  have hx0 : x.val ≠ 0 := Nat.ne_of_gt x.property
  simp only [nonHereditaryDist, hne, hx0, ↓reduceIte] at hxz
  linarith

/-- The compact interval $[0, 1] \subset \mathbb{R}$ is hereditarily weak-precompact. -/
theorem isHereditarilyWeakPrecompact_Icc_real :
    IsHereditarilyWeakPrecompact (dist : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ) :=
  isHereditarilyWeakPrecompact_dist_iff_totallyBounded.mpr isCompact_univ.totallyBounded

/-- Weak precompactness is not hereditary for general weak (quasi-)metrics: on $\mathbb{N}$,
setting $\delta(m, m) = 0$, $\delta(0, n) = 1 / (n + 1)$ for $n > 0$, and $\delta(m, n) = 1$
otherwise makes $(\mathbb{N}, \delta)$ weak-precompact while $\{n \in \mathbb{N} \mid 0 < n\}$
fails to be weak-precompact. -/
theorem exists_weakPrecompact_not_isHereditarilyWeakPrecompact :
    ∃ δ : ℕ → ℕ → ℝ, IsWeakMetric δ ∧ IsWeakPrecompact δ ∧ ¬ IsHereditarilyWeakPrecompact δ :=
  ⟨nonHereditaryDist, isWeakMetric_nonHereditaryDist, isWeakPrecompact_nonHereditaryDist,
    not_isHereditarilyWeakPrecompact_nonHereditaryDist⟩

end Witnesses

end Metric
