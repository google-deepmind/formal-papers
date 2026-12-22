module

public import PaperLib.Topology.MetricSpace.QuasiMetric.Basic
public import Mathlib.Topology.Bases

import Mathlib.Topology.UniformSpace.Real

/-!
# Wilson's Quasi-Metric, Compatibility, Forward Cauchy Sequences, and Smyth Completeness

This module develops the forward-ball topology, compatibility with a background topology, Wilson's
quasi-metrization theorem for second-countable $T_0$ spaces, forward Cauchy sequences, Smyth
completeness in the symmetrized metric carrier `Metric.Symmetrized`, and completely
quasi-metrizable spaces on top of the canonical $T_0$-quasi-metric API (`Metric.IsT0QuasiMetric`,
`QuasiUniformity.forwardOpenBall`, `Metric.weakMetricTopology`, `Metric.symmetrizeDist`, and
`Metric.Symmetrized`).

## Main declarations

- `Metric.hasBasis_nhds_nat_weakMetricTopology`,
  `Metric.specializes_iff_eq_zero_weakMetricTopology`, `Metric.t0Space_weakMetricTopology`,
  `Metric.firstCountableTopology_weakMetricTopology`, `Metric.tendsto_symmetrized_iff`,
  `Metric.mem_closure_weakMetricTopology_of_tendsto_symm`: countable neighborhood bases,
  specialization order, $T_0$ separation, first countability, and symmetrized convergence for
  `Metric.weakMetricTopology d`.
- `Metric.IsCompatibleQuasiMetric`, `Metric.isCompatibleQuasiMetric_def`,
  `Metric.isCompatibleQuasiMetric_iff`: compatibility `Metric.weakMetricTopology d = t` of a
  $T_0$-quasi-metric `d` with a background topology `t`, with open-ball, neighborhood,
  specialization, symmetrized-closure, $T_0$, and first-countability projections.
- `Metric.wilsonDist`, `Metric.wilsonDist_nonneg`, `Metric.wilsonDist_self`,
  `Metric.wilsonDist_triangle`, `Metric.isT0QuasiMetric_wilsonDist`,
  `Metric.isCompatibleQuasiMetric_wilsonDist`,
  `Metric.exists_isT0QuasiMetric_isCompatibleQuasiMetric`: Wilson's asymmetric distance
  $d_W(x, y) = \sup (\{0\} \cup \{2^{-n} \mid x \in U_n \wedge y \notin U_n\})$ and Wilson's
  quasi-metrization theorem on second-countable $T_0$ spaces.
- `Metric.IsForwardCauchySeq`, `Metric.IsSmythComplete`,
  `TopologicalSpace.IsCompletelyQuasiMetrizable`,
  `TopologicalSpace.isCompletelyQuasiMetrizable_sierpinskiCube`,
  `TopologicalSpace.not_isCompletelyQuasiMetrizable_top_bool`: forward Cauchy sequences, Smyth
  completeness in `Metric.Symmetrized d`, completely quasi-metrizable spaces, and `[Nontrivial]`
  positive and negative witnesses.

## References

* Hualin Miao, Xiaodong Jia, Ao Shen, Qingguo Li, *$\omega$-well-filtered spaces, revisited*,
  arXiv:2409.01551 (2024) (source licensed under CC0 1.0).
-/

public section

open Filter Function Set Topology TopologicalSpace

open Metric

namespace PaperLib.Metric

/-! ### Forward-ball topology and symmetrized convergence -/

section WeakMetricProperties

variable {X : Type*}

/-- The shrinking forward open balls `QuasiUniformity.forwardOpenBall d x (1 / (n + 1 : ℝ))`
form a countable neighborhood basis at `x` in `Metric.weakMetricTopology d`. -/
theorem hasBasis_nhds_nat_weakMetricTopology (d : X → X → ℝ) [hd : IsT0QuasiMetric d] (x : X) :
    (@nhds X (weakMetricTopology d) x).HasBasis
      (fun _ : ℕ ↦ True) (fun n ↦ QuasiUniformity.forwardOpenBall d x (1 / (n + 1 : ℝ))) := by
  refine ⟨fun s ↦ (mem_nhds_weakMetricTopology_iff hd.isQuasiPseudometric).trans ⟨?_, ?_⟩⟩
  · rintro ⟨ε, hε, hsub⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, trivial, fun y hy ↦ hsub ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hy ⊢
    exact hy.trans_le hn.le
  · rintro ⟨n, -, hsub⟩
    exact ⟨1 / (n + 1 : ℝ), by positivity, hsub⟩

/-- In `Metric.weakMetricTopology d`, specialization `y ⤳ x` holds if and only if
`d x y = 0`. -/
theorem specializes_iff_eq_zero_weakMetricTopology {d : X → X → ℝ} [hd : IsT0QuasiMetric d]
    {x y : X} : @Specializes X (weakMetricTopology d) y x ↔ d x y = 0 := by
  let _ : TopologicalSpace X := weakMetricTopology d
  rw [specializes_iff_forall_open]
  refine ⟨fun h ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (IsT0QuasiMetric.nonneg d x y),
    fun hxy U hU hxU ↦ ?_⟩
  · have hy : y ∈ QuasiUniformity.forwardOpenBall d x ε :=
      h (QuasiUniformity.forwardOpenBall d x ε)
        (isOpen_forwardOpenBall_weakMetricTopology hd.isQuasiPseudometric x ε)
        (QuasiUniformity.mem_forwardOpenBall.mpr (by simpa [IsT0QuasiMetric.self d x] using hε))
    simpa only [zero_add] using (QuasiUniformity.mem_forwardOpenBall.mp hy).le
  · obtain ⟨ε, hε, hsub⟩ := isOpen_weakMetricTopology_iff.mp hU x hxU
    exact hsub (by rw [QuasiUniformity.mem_forwardOpenBall, hxy]; exact hε)

/-- For every $T_0$-quasi-metric `d`, `Metric.weakMetricTopology d` is $T_0$. -/
theorem t0Space_weakMetricTopology (d : X → X → ℝ) [hd : IsT0QuasiMetric d] :
    @T0Space X (weakMetricTopology d) := by
  let _ : TopologicalSpace X := weakMetricTopology d
  refine (t0Space_iff_inseparable X).mpr fun x y h ↦ IsT0QuasiMetric.eq_of_eq_zero (d := d) ?_ ?_
  · exact specializes_iff_eq_zero_weakMetricTopology.mp h.symm.specializes
  · exact specializes_iff_eq_zero_weakMetricTopology.mp h.specializes

/-- For every $T_0$-quasi-metric `d`, `Metric.weakMetricTopology d` is first-countable. -/
theorem firstCountableTopology_weakMetricTopology (d : X → X → ℝ) [hd : IsT0QuasiMetric d] :
    @FirstCountableTopology X (weakMetricTopology d) := by
  let _ : TopologicalSpace X := weakMetricTopology d
  exact ⟨fun x ↦ (hasBasis_nhds_nat_weakMetricTopology d x).isCountablyGenerated⟩

/-- Sequential convergence in the symmetrized metric carrier `Metric.Symmetrized d` is equivalent
to simultaneous forward and backward distance convergence to `0`. -/
theorem tendsto_symmetrized_iff {d : X → X → ℝ} [IsT0QuasiMetric d] {a : ℕ → X} {x : X} :
    Tendsto (fun n ↦ toSymm d (a n)) atTop (nhds (toSymm d x)) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d x (a n) < ε ∧ d (a n) x < ε := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : symmetrizeDist d (a n) x < ε := hN n hn
    rw [symmetrizeDist_comm, symmetrizeDist_apply, max_lt_iff] at hlt
    exact hlt
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    change symmetrizeDist d (a n) x < ε
    rw [symmetrizeDist_comm, symmetrizeDist_apply, max_lt_iff]
    exact hN n hn

/-- If a sequence `a` converges to `x` in `Metric.Symmetrized d`, then `x` lies in the closure of
`Set.range a` with respect to `Metric.weakMetricTopology d`. -/
theorem mem_closure_weakMetricTopology_of_tendsto_symm {d : X → X → ℝ} [IsT0QuasiMetric d]
    {a : ℕ → X} {x : X} (h : Tendsto (fun n ↦ toSymm d (a n)) atTop (nhds (toSymm d x))) :
    x ∈ @closure X (weakMetricTopology d) (Set.range a) := by
  rw [@_root_.mem_closure_iff X (weakMetricTopology d)]
  intro U hU hxU
  obtain ⟨ε, hε, hsub⟩ := isOpen_weakMetricTopology_iff.mp hU x hxU
  obtain ⟨N, hN⟩ := tendsto_symmetrized_iff.mp h ε hε
  exact ⟨a N, hsub (hN N le_rfl).1, mem_range_self N⟩

end WeakMetricProperties

/-! ### Compatibility with a background topology -/

/-- A distance function `d : X → X → ℝ` is *compatible* with a background topology
`[t : TopologicalSpace X]` if its forward-ball topology `Metric.weakMetricTopology d` equals
`t`. -/
@[expose]
def IsCompatibleQuasiMetric {X : Type*} [t : TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  weakMetricTopology d = t

/-- Definitional unfolding of `Metric.IsCompatibleQuasiMetric`. -/
theorem isCompatibleQuasiMetric_def {X : Type*} [t : TopologicalSpace X] (d : X → X → ℝ) :
    IsCompatibleQuasiMetric d = (weakMetricTopology d = t) := rfl

/-- Unfolding equivalence for `Metric.IsCompatibleQuasiMetric`. -/
@[simp, grind =]
theorem isCompatibleQuasiMetric_iff {X : Type*} [t : TopologicalSpace X] {d : X → X → ℝ} :
    IsCompatibleQuasiMetric d ↔ weakMetricTopology d = t := Iff.rfl

section Compatible

variable {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}

/-- Every forward open ball of a compatible $T_0$-quasi-metric is open in the background
topology. -/
theorem IsCompatibleQuasiMetric.isOpen_forwardOpenBall [hd0 : IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) (x : X) (r : ℝ) :
    IsOpen (QuasiUniformity.forwardOpenBall d x r) :=
  hd ▸ isOpen_forwardOpenBall_weakMetricTopology hd0.isQuasiPseudometric x r

/-- Neighborhood characterization in terms of forward open balls of a compatible
$T_0$-quasi-metric. -/
theorem IsCompatibleQuasiMetric.mem_nhds_iff [hd0 : IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ ∃ ε > 0, QuasiUniformity.forwardOpenBall d x ε ⊆ s :=
  hd ▸ mem_nhds_weakMetricTopology_iff hd0.isQuasiPseudometric

/-- Specialization characterization in terms of a compatible $T_0$-quasi-metric:
`y ⤳ x ↔ d x y = 0`. -/
theorem IsCompatibleQuasiMetric.specializes_iff_eq_zero [IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) {x y : X} :
    y ⤳ x ↔ d x y = 0 :=
  hd ▸ specializes_iff_eq_zero_weakMetricTopology

/-- A `Metric.Symmetrized d`-limit of a sequence lies in the closure of its range in the
background topology whenever `d` is a compatible $T_0$-quasi-metric. -/
theorem IsCompatibleQuasiMetric.mem_closure_of_tendsto_symm [IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) {a : ℕ → X} {x : X}
    (h : Tendsto (fun n ↦ toSymm d (a n)) atTop (nhds (toSymm d x))) :
    x ∈ closure (Set.range a) :=
  hd ▸ mem_closure_weakMetricTopology_of_tendsto_symm h

/-- Any topological space admitting a compatible $T_0$-quasi-metric is $T_0$. -/
theorem IsCompatibleQuasiMetric.t0Space [IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) : T0Space X :=
  hd ▸ t0Space_weakMetricTopology d

/-- Any topological space admitting a compatible $T_0$-quasi-metric is first-countable. -/
theorem IsCompatibleQuasiMetric.firstCountableTopology [IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) : FirstCountableTopology X :=
  hd ▸ firstCountableTopology_weakMetricTopology d

end Compatible

/-! ### Wilson's quasi-metric on second-countable $T_0$ spaces -/

section Wilson

variable {X : Type*}

/-- Wilson's asymmetric distance function associated to an `ℕ`-indexed family `U : ℕ → Set X`:
`sSup ({0} ∪ {r | ∃ n, x ∈ U n ∧ y ∉ U n ∧ r = (1 / 2) ^ n})`. -/
@[expose]
noncomputable def wilsonDist (U : ℕ → Set X) (x y : X) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ n : ℕ, x ∈ U n ∧ y ∉ U n ∧ r = (1 / 2 : ℝ) ^ n})

private lemma wilsonDist_bddAbove (U : ℕ → Set X) (x y : X) :
    BddAbove ({0} ∪ {r : ℝ | ∃ n : ℕ, x ∈ U n ∧ y ∉ U n ∧ r = (1 / 2 : ℝ) ^ n}) := by
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨n, -, -, rfl⟩)
  · exact zero_le_one
  · exact pow_le_one₀ (by positivity) (by norm_num)

private lemma wilsonDist_nonempty (U : ℕ → Set X) (x y : X) :
    ({0} ∪ {r : ℝ | ∃ n : ℕ, x ∈ U n ∧ y ∉ U n ∧ r = (1 / 2 : ℝ) ^ n}).Nonempty :=
  ⟨0, Or.inl rfl⟩

/-- `Metric.wilsonDist` is nonnegative. -/
theorem wilsonDist_nonneg (U : ℕ → Set X) (x y : X) : 0 ≤ wilsonDist U x y :=
  le_csSup (wilsonDist_bddAbove U x y) (Or.inl rfl)

/-- `Metric.wilsonDist` vanishes on the diagonal. -/
theorem wilsonDist_self (U : ℕ → Set X) (x : X) : wilsonDist U x x = 0 := by
  refine le_antisymm ?_ (wilsonDist_nonneg U x x)
  refine csSup_le (wilsonDist_nonempty U x x) ?_
  rintro r (rfl | ⟨n, hmem, hnot, rfl⟩)
  · exact le_rfl
  · exact False.elim (hnot hmem)

private lemma le_wilsonDist_of_mem_of_notMem {U : ℕ → Set X} {x y : X} {n : ℕ}
    (hx : x ∈ U n) (hy : y ∉ U n) : (1 / 2 : ℝ) ^ n ≤ wilsonDist U x y :=
  le_csSup (wilsonDist_bddAbove U x y) (Or.inr ⟨n, hx, hy, rfl⟩)

private lemma wilsonDist_le_max (U : ℕ → Set X) (x y z : X) :
    wilsonDist U x z ≤ max (wilsonDist U x y) (wilsonDist U y z) := by
  refine csSup_le (wilsonDist_nonempty U x z) ?_
  rintro r (rfl | ⟨n, hx, hz, rfl⟩)
  · exact le_max_of_le_left (wilsonDist_nonneg U x y)
  · by_cases hy : y ∈ U n
    · exact le_max_of_le_right (le_wilsonDist_of_mem_of_notMem hy hz)
    · exact le_max_of_le_left (le_wilsonDist_of_mem_of_notMem hx hy)

/-- `Metric.wilsonDist` satisfies the directed triangle inequality. -/
theorem wilsonDist_triangle (U : ℕ → Set X) (x y z : X) :
    wilsonDist U x z ≤ wilsonDist U x y + wilsonDist U y z :=
  (wilsonDist_le_max U x y z).trans
    (max_le (le_add_of_nonneg_right (wilsonDist_nonneg U y z))
      (le_add_of_nonneg_left (wilsonDist_nonneg U x y)))

private lemma wilsonDist_lt_of_forall_mem {U : ℕ → Set X} {x y : X} {N : ℕ}
    (h : ∀ n ≤ N, x ∈ U n → y ∈ U n) : wilsonDist U x y ≤ (1 / 2 : ℝ) ^ (N + 1) := by
  refine csSup_le (wilsonDist_nonempty U x y) ?_
  rintro r (rfl | ⟨n, hx, hy, rfl⟩)
  · positivity
  · have hgt : N + 1 ≤ n := by
      by_contra hlt
      exact hy (h n (by omega) hx)
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hgt

/-- **Wilson's quasi-metric**: given a countable open basis `U : ℕ → Set X` on a $T_0$ space `X`,
`wilsonDist U` is a $T_0$-quasi-metric (`Metric.IsT0QuasiMetric`). -/
theorem isT0QuasiMetric_wilsonDist [TopologicalSpace X] [T0Space X]
    (U : ℕ → Set X) (hU : IsTopologicalBasis (Set.range U)) :
    IsT0QuasiMetric (wilsonDist U) where
  isQuasiPseudometric :=
    ⟨⟨wilsonDist_nonneg U, wilsonDist_self U⟩, wilsonDist_triangle U⟩
  eq_of_eq_zero {x y} hxy hyx := by
    refine (t0Space_iff_inseparable X).mp inferInstance x y ?_
    refine inseparable_iff_forall_isOpen.mpr fun W hW ↦ ⟨fun hxW ↦ ?_, fun hyW ↦ ?_⟩
    · obtain ⟨_, ⟨n, rfl⟩, hxUn, hUnW⟩ := hU.exists_subset_of_mem_open hxW hW
      have hyUn : y ∈ U n := by
        by_contra hyUn
        exact not_lt_of_ge (hxy ▸ le_wilsonDist_of_mem_of_notMem hxUn hyUn) (by positivity)
      exact hUnW hyUn
    · obtain ⟨_, ⟨n, rfl⟩, hyUn, hUnW⟩ := hU.exists_subset_of_mem_open hyW hW
      have hxUn : x ∈ U n := by
        by_contra hxUn
        exact not_lt_of_ge (hyx ▸ le_wilsonDist_of_mem_of_notMem hyUn hxUn) (by positivity)
      exact hUnW hxUn

/-- **Wilson's quasi-metrization theorem**: `wilsonDist U` is compatible with the background
topology whenever `Set.range U` is a topological basis. -/
theorem isCompatibleQuasiMetric_wilsonDist [TopologicalSpace X]
    (U : ℕ → Set X) (hU : IsTopologicalBasis (Set.range U)) :
    IsCompatibleQuasiMetric (wilsonDist U) := by
  ext W
  rw [isOpen_weakMetricTopology_iff]
  constructor
  · intro hW
    refine isOpen_iff_forall_mem_open.mpr fun x hxW ↦ ?_
    obtain ⟨ε, hε, hsub⟩ := hW x hxW
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let S : Set ℕ := {n : ℕ | n ≤ N ∧ x ∈ U n}
    let V : Set X := ⋂ n ∈ S, U n
    have hSfin : S.Finite := (finite_le_nat N).subset fun _ hn ↦ hn.1
    have hVopen : IsOpen V := hSfin.isOpen_biInter fun n _ ↦ hU.isOpen (mem_range_self n)
    have hxV : x ∈ V := mem_iInter₂.mpr fun _ hn ↦ hn.2
    refine ⟨V, fun y hyV ↦ hsub ?_, hVopen, hxV⟩
    rw [QuasiUniformity.mem_forwardOpenBall]
    have hle : wilsonDist U x y ≤ (1 / 2 : ℝ) ^ (N + 1) :=
      wilsonDist_lt_of_forall_mem fun n hn hxUn ↦ mem_iInter₂.mp hyV n ⟨hn, hxUn⟩
    have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
    exact (hle.trans hpow).trans_lt hN
  · intro hW x hxW
    obtain ⟨_, ⟨n, rfl⟩, hxUn, hUnW⟩ := hU.exists_subset_of_mem_open hxW hW
    refine ⟨(1 / 2 : ℝ) ^ n, by positivity, fun y hy ↦ hUnW ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hy
    by_contra hyUn
    exact not_le_of_gt hy (le_wilsonDist_of_mem_of_notMem hxUn hyUn)

/-- Every second-countable $T_0$ topological space admits a compatible $T_0$-quasi-metric. -/
theorem exists_isT0QuasiMetric_isCompatibleQuasiMetric {X : Type*} [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] :
    ∃ d : X → X → ℝ, IsT0QuasiMetric d ∧ IsCompatibleQuasiMetric d := by
  obtain ⟨U, hU⟩ := ((countable_countableBasis X).insert Set.univ).exists_eq_range
    (insert_nonempty Set.univ (countableBasis X))
  have hbasis : IsTopologicalBasis (Set.range U) := by
    rw [← hU]
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x W hxW hW ↦ ?_
    · rintro B (rfl | hB)
      · exact isOpen_univ
      · exact isOpen_of_mem_countableBasis hB
    · obtain ⟨B, hBb, hxB, hBW⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hxW hW
      exact ⟨B, mem_insert_of_mem Set.univ hBb, hxB, hBW⟩
  exact ⟨wilsonDist U, isT0QuasiMetric_wilsonDist U hbasis,
    isCompatibleQuasiMetric_wilsonDist U hbasis⟩

end Wilson

/-! ### Forward Cauchy sequences and Smyth completeness -/

section SmythCompleteness

variable {X : Type*}

/-- A sequence `a : ℕ → X` is *forward Cauchy* with respect to `d : X → X → ℝ` if for every
`ε > 0` there exists `N` such that `d (a m) (a n) < ε` whenever `N ≤ m ≤ n`. -/
@[expose]
def IsForwardCauchySeq (d : X → X → ℝ) (a : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → m ≤ n → d (a m) (a n) < ε

/-- Definitional unfolding of `Metric.IsForwardCauchySeq`. -/
theorem isForwardCauchySeq_def (d : X → X → ℝ) (a : ℕ → X) :
    IsForwardCauchySeq d a =
      (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → m ≤ n → d (a m) (a n) < ε) := rfl

/-- Unfolding equivalence for `Metric.IsForwardCauchySeq`. -/
@[grind =]
theorem isForwardCauchySeq_iff {d : X → X → ℝ} {a : ℕ → X} :
    IsForwardCauchySeq d a ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → m ≤ n → d (a m) (a n) < ε :=
  Iff.rfl

/-- Every subsequence of a forward Cauchy sequence is forward Cauchy. -/
theorem IsForwardCauchySeq.comp_strictMono {d : X → X → ℝ} {a : ℕ → X}
    (ha : IsForwardCauchySeq d a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsForwardCauchySeq d (a ∘ φ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  exact ⟨N, fun m n hm hmn ↦ hN (φ m) (φ n) (hm.trans (hφ.id_le m)) (hφ.monotone hmn)⟩

/-- Every constant sequence is forward Cauchy with respect to any $T_0$-quasi-metric. -/
theorem isForwardCauchySeq_const (d : X → X → ℝ) [IsT0QuasiMetric d] (x : X) :
    IsForwardCauchySeq d (fun _ ↦ x) :=
  fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa [IsT0QuasiMetric.self d x] using hε⟩

/-- A $T_0$-quasi-metric `d` is *Smyth-complete* if every forward Cauchy sequence converges in
the symmetrized metric carrier `Metric.Symmetrized d`. -/
@[expose]
def IsSmythComplete (d : X → X → ℝ) [IsT0QuasiMetric d] : Prop :=
  ∀ a : ℕ → X, IsForwardCauchySeq d a →
    ∃ x : X, Tendsto (fun n ↦ toSymm d (a n)) atTop (nhds (toSymm d x))

/-- Definitional unfolding of `Metric.IsSmythComplete`. -/
theorem isSmythComplete_def (d : X → X → ℝ) [IsT0QuasiMetric d] :
    IsSmythComplete d =
      (∀ a : ℕ → X, IsForwardCauchySeq d a →
        ∃ x : X, Tendsto (fun n ↦ toSymm d (a n)) atTop (nhds (toSymm d x))) := rfl

/-- Unfolding equivalence for `Metric.IsSmythComplete`. -/
@[grind =]
theorem isSmythComplete_iff {d : X → X → ℝ} [IsT0QuasiMetric d] :
    IsSmythComplete d ↔
      ∀ a : ℕ → X, IsForwardCauchySeq d a →
        ∃ x : X, Tendsto (fun n ↦ toSymm d (a n)) atTop (nhds (toSymm d x)) :=
  Iff.rfl

end SmythCompleteness

end PaperLib.Metric

namespace PaperLib.TopologicalSpace

open PaperLib

section CompletelyQuasiMetrizable

variable {X : Type*}

/-- A topological space `X` is *completely quasi-metrizable* if it admits a compatible
Smyth-complete $T_0$-quasi-metric. -/
class IsCompletelyQuasiMetrizable (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a compatible Smyth-complete $T_0$-quasi-metric on `X`. -/
  exists_compatible_complete :
    ∃ (d : X → X → ℝ) (_ : Metric.IsT0QuasiMetric d), Metric.IsCompatibleQuasiMetric d ∧
      Metric.IsSmythComplete d

/-- Unfolding equivalence for `TopologicalSpace.IsCompletelyQuasiMetrizable`. -/
@[grind =]
theorem isCompletelyQuasiMetrizable_iff (X : Type*) [TopologicalSpace X] :
    IsCompletelyQuasiMetrizable X ↔
      ∃ (d : X → X → ℝ) (_ : Metric.IsT0QuasiMetric d), Metric.IsCompatibleQuasiMetric d ∧
        Metric.IsSmythComplete d :=
  ⟨fun h ↦ h.exists_compatible_complete, fun h ↦ ⟨h⟩⟩

/-- Every completely quasi-metrizable space is $T_0$. -/
theorem IsCompletelyQuasiMetrizable.t0Space [TopologicalSpace X]
    [IsCompletelyQuasiMetrizable X] : T0Space X := by
  obtain ⟨d, hd0, hd, -⟩ := IsCompletelyQuasiMetrizable.exists_compatible_complete (X := X)
  exact hd.t0Space

/-- Every completely quasi-metrizable space is first-countable. -/
theorem IsCompletelyQuasiMetrizable.firstCountableTopology [TopologicalSpace X]
    [IsCompletelyQuasiMetrizable X] : FirstCountableTopology X := by
  obtain ⟨d, hd0, hd, -⟩ := IsCompletelyQuasiMetrizable.exists_compatible_complete (X := X)
  exact hd.firstCountableTopology

end CompletelyQuasiMetrizable

/-! ### Concrete positive and negative witnesses -/

private lemma eq_univ_of_isOpen_prop_of_false_mem {u : Set Prop} (hu : IsOpen u)
    (hf : False ∈ u) : u = Set.univ := by
  change GenerateOpen {{True}} u at hu
  induction hu with
  | basic _ h => rcases h with rfl; simp at hf
  | univ => rfl
  | inter _ _ _ _ ih1 ih2 => rw [ih1 hf.1, ih2 hf.2, Set.inter_univ]
  | sUnion _ _ ih =>
    obtain ⟨s, hsS, hfs⟩ := hf
    exact Set.eq_univ_of_forall fun p ↦ ⟨s, hsS, (ih s hsS hfs) ▸ trivial⟩

private lemma isTopologicalBasis_sierpinskiCube :
    IsTopologicalBasis (Set.range (fun s : Finset ℕ ↦ ⋂ n ∈ s, {z : ℕ → Prop | z n})) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x W hxW hW ↦ ?_
  · rintro _ ⟨s, rfl⟩
    exact isOpen_biInter_finset fun n _ ↦ continuous_Prop.mp (continuous_apply n)
  · rw [isOpen_pi_iff] at hW
    obtain ⟨I, u, hu, hsub⟩ := hW x hxW
    classical
    let s : Finset ℕ := I.filter fun n ↦ False ∉ u n
    refine ⟨⋂ n ∈ s, {z : ℕ → Prop | z n}, ⟨s, rfl⟩,
      mem_iInter₂.mpr fun n hn ↦ ?_, fun z hz ↦ hsub fun n hnI ↦ ?_⟩
    · have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
      have hxu : x n ∈ u n := (hu n hnI).2
      have hnf : False ∉ u n := (Finset.mem_filter.mp hn).2
      by_contra hxn
      have hxf : x n = False := propext ⟨fun h ↦ False.elim (hxn h), False.elim⟩
      exact hnf (hxf ▸ hxu)
    · by_cases hnf : False ∉ u n
      · have hzn : z n := mem_iInter₂.mp hz n (Finset.mem_filter.mpr ⟨hnI, hnf⟩)
        have hzt : z n = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hzn⟩
        have hxu : x n ∈ u n := (hu n hnI).2
        have hxt : x n = True := propext ⟨fun _ ↦ trivial, fun _ ↦ by
          by_contra hxn
          exact hnf ((propext ⟨fun h ↦ False.elim (hxn h), False.elim⟩ : x n = False) ▸ hxu)⟩
        rw [hzt, ← hxt]
        exact hxu
      · push Not at hnf
        rw [eq_univ_of_isOpen_prop_of_false_mem (hu n hnI).1 hnf]
        trivial

/-- Positive `[Nontrivial]` witness: the countable Sierpiński cube `ℕ → Prop` is completely
quasi-metrizable. -/
theorem isCompletelyQuasiMetrizable_sierpinskiCube :
    IsCompletelyQuasiMetrizable (ℕ → Prop) := by
  classical
  have : T0Space (ℕ → Prop) := (t0Space_iff_inseparable (ℕ → Prop)).mpr fun x y h ↦ by
    funext n
    have hn := h.map (continuous_apply n)
    have hopen : IsOpen ({True} : Set Prop) := by
      have h0 : IsOpen {p : Prop | id p} := continuous_Prop.mp continuous_id
      have heq : ({p : Prop | id p} : Set Prop) = {True} := by
        ext p
        exact ⟨fun hp ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩, fun hp ↦ hp ▸ trivial⟩
      rwa [heq] at h0
    refine propext ⟨fun hxn ↦ ?_, fun hyn ↦ ?_⟩
    · by_contra hyn
      have hne := inseparable_iff_forall_isOpen.mp hn {True} hopen
      have hxt : x n = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hxn⟩
      have hyt : y n = False := propext ⟨fun h ↦ False.elim (hyn h), False.elim⟩
      simp [hxt, hyt] at hne
    · by_contra hxn
      have hne := inseparable_iff_forall_isOpen.mp hn {True} hopen
      have hyt : y n = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hyn⟩
      have hxt : x n = False := propext ⟨fun h ↦ False.elim (hxn h), False.elim⟩
      simp [hxt, hyt] at hne
  obtain ⟨s_seq, hs_range⟩ :=
    (Set.countable_univ : (Set.univ : Set (Finset ℕ)).Countable).exists_eq_range
      Set.univ_nonempty
  let U : ℕ → Set (ℕ → Prop) := fun k ↦ ⋂ n ∈ s_seq k, {z : ℕ → Prop | z n}
  have hU_range : Set.range U =
      Set.range (fun s : Finset ℕ ↦ ⋂ n ∈ s, {z : ℕ → Prop | z n}) := by
    ext S; simp only [U, mem_range]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨s_seq k, hk⟩, fun ⟨s, hs⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Set.ext_iff.mp hs_range s |>.mp (Set.mem_univ s)
    exact ⟨k, hs⟩
  have hU_basis : IsTopologicalBasis (Set.range U) :=
    hU_range ▸ isTopologicalBasis_sierpinskiCube
  let d := Metric.wilsonDist U
  have hd0 : Metric.IsT0QuasiMetric d := Metric.isT0QuasiMetric_wilsonDist U hU_basis
  have hd_compat : Metric.IsCompatibleQuasiMetric d :=
    Metric.isCompatibleQuasiMetric_wilsonDist U hU_basis
  refine ⟨d, hd0, hd_compat, fun a ha ↦ ?_⟩
  let x : ℕ → Prop := fun n ↦ ∃ N : ℕ, ∀ m ≥ N, a m n
  refine ⟨x, Metric.tendsto_symmetrized_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let M : ℕ := ((Finset.range (K + 1)).biUnion s_seq).sup id + 1
  have ha_cauchy : ∀ n < M, ∃ N : ℕ, ∀ m ≥ N, a m n ↔ x n := by
    intro n _
    obtain ⟨k0, hk0⟩ := Set.ext_iff.mp hs_range ({n} : Finset ℕ) |>.mp (Set.mem_univ _)
    obtain ⟨N, hN⟩ := ha ((1 / 2 : ℝ) ^ k0) (by positivity)
    by_cases hxn : x n
    · obtain ⟨N₁, hN₁⟩ := hxn
      exact ⟨N₁, fun m hm ↦ ⟨fun _ ↦ ⟨N₁, hN₁⟩, fun _ ↦ hN₁ m hm⟩⟩
    · refine ⟨N, fun m hm ↦ ⟨fun ham ↦ False.elim (hxn ⟨m, fun r hr ↦ ?_⟩),
        fun h ↦ False.elim (hxn h)⟩⟩
      by_contra harn
      have hmem_m : a m ∈ U k0 := by
        simp only [U, hk0, mem_iInter₂, Finset.mem_singleton, forall_eq]
        exact ham
      have hnot_r : a r ∉ U k0 := by
        simp only [U, hk0, mem_iInter₂, Finset.mem_singleton, forall_eq]
        exact harn
      exact not_lt_of_ge (Metric.le_wilsonDist_of_mem_of_notMem hmem_m hnot_r) (hN m r hm hr)
  choose N_of hN_of using ha_cauchy
  let N_max : ℕ := (Finset.range M).sup (fun n ↦ if hn : n < M then N_of n hn else 0)
  refine ⟨N_max, fun m hm ↦ ?_⟩
  have hagree : ∀ n < M, a m n ↔ x n := fun n hn ↦ by
    have hle : N_of n hn ≤ N_max := by
      have h1 : (if h : n < M then N_of n h else 0) ≤ N_max :=
        Finset.le_sup (f := fun n ↦ if hn : n < M then N_of n hn else 0)
          (Finset.mem_range.mpr hn)
      simpa [hn] using h1
    exact hN_of n hn m (hle.trans hm)
  have hpow : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)
  refine ⟨?_, ?_⟩
  · refine (Metric.wilsonDist_lt_of_forall_mem fun k hk hxk ↦ ?_).trans_lt (hpow.trans_lt hK)
    simp only [U, mem_iInter₂] at hxk ⊢
    intro n hns
    have hnM : n < M := by
      have hmem : n ∈ (Finset.range (K + 1)).biUnion s_seq :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hns⟩
      have hle : n ≤ ((Finset.range (K + 1)).biUnion s_seq).sup id :=
        Finset.le_sup (f := id) hmem
      omega
    exact (hagree n hnM).mpr (hxk n hns)
  · refine (Metric.wilsonDist_lt_of_forall_mem fun k hk hamk ↦ ?_).trans_lt (hpow.trans_lt hK)
    simp only [U, mem_iInter₂] at hamk ⊢
    intro n hns
    have hnM : n < M := by
      have hmem : n ∈ (Finset.range (K + 1)).biUnion s_seq :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hns⟩
      have hle : n ≤ ((Finset.range (K + 1)).biUnion s_seq).sup id :=
        Finset.le_sup (f := id) hmem
      omega
    exact (hagree n hnM).mp (hamk n hns)

/-- Negative `[Nontrivial]` witness: `Bool` equipped with the indiscrete topology `⊤` is not
$T_0$ and hence not completely quasi-metrizable. -/
theorem not_isCompletelyQuasiMetrizable_top_bool :
    ¬ @IsCompletelyQuasiMetrizable Bool ⊤ := by
  let _ : TopologicalSpace Bool := ⊤
  intro _
  have _ : T0Space Bool := IsCompletelyQuasiMetrizable.t0Space
  have hins : Inseparable true false := inseparable_iff_forall_isOpen.mpr fun U hU ↦ by
    rw [TopologicalSpace.isOpen_top_iff] at hU
    rcases hU with rfl | rfl <;> simp
  exact Bool.noConfusion hins.eq

end PaperLib.TopologicalSpace
