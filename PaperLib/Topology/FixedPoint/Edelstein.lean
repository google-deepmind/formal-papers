module

public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Perfect

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Metric Accumulation Points, Period-Two Bridges, and Edelstein's Fixed-Point Theorem

Reusable metric-topological bridges for accumulation points, perfect spaces, prime period-two
points, and sets of cardinality at most two, together with Edelstein contractive mappings,
Edelstein's (1962) fixed-point theorem for orbits with convergent subsequences and compact spaces,
and complete non-compact separating witnesses.

## Main declarations

- `Function.minimalPeriod_eq_two_iff`, `Function.minimalPeriod_ne_two_iff`: prime period-two
  characterizations via `Function.minimalPeriod`.
- `Metric.accPt_top_iff_forall_pos_exists_ne_dist_lt`, `Metric.accPt_top_iff_infinite_ball`,
  `Metric.perfectSpace_iff_forall_accPt_top`, `AccPt.exists_ne_ne_dist_lt`,
  `AccPt.exists_injective_seq_ne_ne_tendsto`, `Metric.continuousAt_of_not_accPt_top`,
  `encard_le_two_of_forall_eq_or_eq_or_eq`: metric accumulation-point, `PerfectSpace`, isolated
  continuity, and two-element cardinality bridges.
- `IsEdelsteinContractive`, `IsEdelsteinContractive.isFixedPt_of_tendsto_subseq`,
  `IsEdelsteinContractive.tendsto_iterate_of_tendsto_subseq`,
  `IsEdelsteinContractive.existsUnique_fixedPt_of_compactSpace`,
  `IsEdelsteinContractive.fixedPoint`: Edelstein contractive mappings and Edelstein's (1962)
  fixed-point theorem.
- `isEdelsteinContractive_half`, `not_isEdelsteinContractive_id`, `edelsteinNoFixedPtMap`:
  positive, negative, and complete non-compact fixed-point-free separating witnesses.
-/

@[expose] public section

section MetricAccumulationAndPeriodTwo

open Set Filter Function
open scoped Topology

/-- A point $x$ has minimal period $2$ under $f$ if and only if $f(f(x)) = x$ and $f(x) \ne x$. -/
theorem Function.minimalPeriod_eq_two_iff {α : Type*} {f : α → α} {x : α} :
    Function.minimalPeriod f x = 2 ↔ f (f x) = x ∧ f x ≠ x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [IsPeriodicPt, IsFixedPt] using
    Function.minimalPeriod_eq_prime_iff (f := f) (x := x) (p := 2)

/-- A point $x$ does not have minimal period $2$ under $f$ if and only if every period-$2$ relation
$f(f(x)) = x$ forces $f(x) = x$. -/
theorem Function.minimalPeriod_ne_two_iff {α : Type*} {f : α → α} {x : α} :
    Function.minimalPeriod f x ≠ 2 ↔ (f (f x) = x → f x = x) := by
  rw [ne_eq, Function.minimalPeriod_eq_two_iff, not_and, not_not]

/-- A point $x$ in a pseudometric space is an accumulation point of the whole space
(`AccPt x ⊤`) if and only if every positive radius admits a distinct point within distance $r$. -/
theorem Metric.accPt_top_iff_forall_pos_exists_ne_dist_lt {X : Type*} [PseudoMetricSpace X]
    {x : X} : AccPt x (⊤ : Filter X) ↔ ∀ r > 0, ∃ y, y ≠ x ∧ dist x y < r := by
  rw [← principal_univ, accPt_iff_nhds]
  constructor
  · intro h r hr
    obtain ⟨y, hy, hne⟩ := h (Metric.ball x r) (Metric.ball_mem_nhds x hr)
    exact ⟨y, hne, by simpa [Metric.mem_ball, dist_comm] using hy.1⟩
  · intro h U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y, hne, hlt⟩ := h r hr
    exact ⟨y, ⟨hball (by simpa [Metric.mem_ball, dist_comm] using hlt), trivial⟩, hne⟩

/-- A point $x$ in a metric space is an accumulation point of the whole space (`AccPt x ⊤`) if and
only if every open ball centered at $x$ of positive radius is infinite. -/
theorem Metric.accPt_top_iff_infinite_ball {X : Type*} [MetricSpace X] {x : X} :
    AccPt x (⊤ : Filter X) ↔ ∀ r > 0, (Metric.ball x r).Infinite := by
  rw [Metric.accPt_top_iff_forall_pos_exists_ne_dist_lt]
  constructor
  · intro h r hr hfin
    classical
    let s : Finset X := (hfin.subset sdiff_subset : (Metric.ball x r \ {x}).Finite).toFinset
    by_cases hs : s.Nonempty
    · let d : ℝ := s.inf' hs (fun y ↦ dist x y)
      have hd : 0 < d := by
        refine (Finset.lt_inf'_iff hs).mpr fun y hy ↦ dist_pos.mpr ?_
        have hy' : y ∈ Metric.ball x r \ {x} := (Set.Finite.mem_toFinset _).mp hy
        exact Ne.symm hy'.2
      obtain ⟨z, hzx, hzlt⟩ := h (min r d) (lt_min hr hd)
      have hzs : z ∈ s := (Set.Finite.mem_toFinset _).mpr
        ⟨by simpa [Metric.mem_ball, dist_comm] using lt_of_lt_of_le hzlt (min_le_left r d), hzx⟩
      exact not_lt_of_ge (Finset.inf'_le (f := fun y ↦ dist x y) hzs)
        (lt_of_lt_of_le hzlt (min_le_right r d))
    · obtain ⟨z, hzx, hzlt⟩ := h r hr
      have hzs : z ∈ s := (Set.Finite.mem_toFinset _).mpr
        ⟨by simpa [Metric.mem_ball, dist_comm] using hzlt, hzx⟩
      exact hs ⟨z, hzs⟩
  · intro h r hr
    obtain ⟨y, hy⟩ := ((h r hr).sdiff (Set.finite_singleton x)).nonempty
    exact ⟨y, hy.2, by simpa [Metric.mem_ball, dist_comm] using hy.1⟩

/-- A topological space is a `PerfectSpace` if and only if every point is an accumulation point of
the whole space (`AccPt x ⊤`). -/
theorem Metric.perfectSpace_iff_forall_accPt_top {X : Type*} [TopologicalSpace X] :
    PerfectSpace X ↔ ∀ x : X, AccPt x (⊤ : Filter X) := by
  simp [perfectSpace_iff_forall_not_isolated, AccPt]

/-- If $x$ is an accumulation point of a metric space (`AccPt x ⊤`), then for any point $y$ and
radius $r > 0$, there exists $z$ distinct from both $x$ and $y$ with $d(x, z) < r$. -/
theorem AccPt.exists_ne_ne_dist_lt {X : Type*} [MetricSpace X] {x : X}
    (hx : AccPt x (⊤ : Filter X)) (y : X) {r : ℝ} (hr : 0 < r) :
    ∃ z : X, z ≠ x ∧ z ≠ y ∧ dist x z < r := by
  by_cases hxy : y = x
  · subst hxy
    obtain ⟨z, hzx, hzlt⟩ := Metric.accPt_top_iff_forall_pos_exists_ne_dist_lt.mp hx r hr
    exact ⟨z, hzx, hzx, hzlt⟩
  · have hpos : 0 < min r (dist x y) := lt_min hr (dist_pos.mpr (Ne.symm hxy))
    obtain ⟨z, hzx, hzlt⟩ :=
      Metric.accPt_top_iff_forall_pos_exists_ne_dist_lt.mp hx (min r (dist x y)) hpos
    refine ⟨z, hzx, ?_, lt_of_lt_of_le hzlt (min_le_left _ _)⟩
    rintro rfl
    exact lt_irrefl _ (lt_of_lt_of_le hzlt (min_le_right _ _))

/-- If $x$ is an accumulation point of a metric space (`AccPt x ⊤`), then for any point $y$ there
exists an injective sequence converging to $x$ that avoids both $x$ and $y$. -/
theorem AccPt.exists_injective_seq_ne_ne_tendsto {X : Type*} [MetricSpace X] {x : X}
    (hx : AccPt x (⊤ : Filter X)) (y : X) :
    ∃ z : ℕ → X, Function.Injective z ∧ (∀ n, z n ≠ x) ∧ (∀ n, z n ≠ y) ∧
      Tendsto z atTop (𝓝 x) := by
  let P : ℕ → Type _ := fun n ↦ { p : X // p ≠ x ∧ p ≠ y ∧ dist x p < 1 / ((n : ℝ) + 1) }
  let z0 : P 0 :=
    let h := hx.exists_ne_ne_dist_lt y (r := 1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)
    ⟨h.choose, h.choose_spec⟩
  let step : ∀ n, P n → P (n + 1) := fun n prev ↦
    let r : ℝ := min (1 / (((n + 1 : ℕ) : ℝ) + 1)) (dist x prev.val)
    have hr : 0 < r := lt_min (by positivity) (dist_pos.mpr (Ne.symm prev.property.1))
    let h := hx.exists_ne_ne_dist_lt y hr
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1,
      lt_of_lt_of_le h.choose_spec.2.2 (min_le_left _ _)⟩
  let seq : ∀ n, P n := Nat.rec z0 step
  have hstep_lt : ∀ n, dist x (seq (n + 1)).val < dist x (seq n).val := fun n ↦ by
    have h := (hx.exists_ne_ne_dist_lt y
      (lt_min (by positivity : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1))
        (dist_pos.mpr (Ne.symm (seq n).property.1)))).choose_spec.2.2
    exact lt_of_lt_of_le h (min_le_right _ _)
  have hanti : StrictAnti (fun n ↦ dist x (seq n).val) := strictAnti_nat_of_succ_lt hstep_lt
  refine ⟨fun n ↦ (seq n).val, fun m n hmn ↦ hanti.injective (by simp [hmn]),
    fun n ↦ (seq n).property.1, fun n ↦ (seq n).property.2.1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  rw [dist_comm]
  exact ((seq n).property.2.2.trans_le hle).trans hN

/-- Every function out of a topological space is continuous at any isolated point
(`¬ AccPt x₀ ⊤`). -/
theorem Metric.continuousAt_of_not_accPt_top {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : X → Y} {x₀ : X} (h : ¬ AccPt x₀ (⊤ : Filter X)) :
    ContinuousAt T x₀ := by
  have hbot : 𝓝[≠] x₀ = ⊥ := Filter.not_neBot.mp (by simpa [AccPt] using h)
  have hpure : 𝓝 x₀ = pure x₀ :=
    (isOpen_singleton_iff_nhds_eq_pure x₀).mp ((isOpen_singleton_iff_punctured_nhds x₀).mpr hbot)
  rw [ContinuousAt, hpure]
  exact pure_le_nhds (T x₀)

/-- If every triple of elements in a set $s$ contains a duplicate, then `s.encard ≤ 2`. -/
theorem encard_le_two_of_forall_eq_or_eq_or_eq {X : Type*} {s : Set X}
    (h : ∀ ⦃x y z : X⦄, x ∈ s → y ∈ s → z ∈ s → x = y ∨ y = z ∨ x = z) :
    s.encard ≤ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rcases (s \ {x}).eq_empty_or_nonempty with hdiff | ⟨y, hy, hyx⟩
    · have hsub : s ⊆ {x} := sdiff_eq_empty.mp hdiff
      exact (Set.encard_le_encard hsub).trans (by simp)
    · have hsub : s ⊆ {x, y} := by
        intro z hz
        rcases h hx hy hz with hxy | hyz | hxz
        · exact absurd hxy.symm hyx
        · exact Or.inr hyz.symm
        · exact Or.inl hxz.symm
      exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_pair (Ne.symm hyx)])

end MetricAccumulationAndPeriodTwo

section EdelsteinContractive

open Set Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ on a pseudometric space is *Edelstein contractive* (strictly
contractive) if $d(Tx, Ty) < d(x, y)$ whenever $x \ne y$. -/
def IsEdelsteinContractive {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → dist (T x) (T y) < dist x y

/-- Unfolding characterization of `IsEdelsteinContractive T`. -/
@[grind =]
lemma isEdelsteinContractive_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsEdelsteinContractive T ↔ ∀ ⦃x y : X⦄, x ≠ y → dist (T x) (T y) < dist x y :=
  Iff.rfl

/-- Every Banach `ContractingWith` self-map on a metric space is Edelstein contractive. -/
theorem _root_.ContractingWith.isEdelsteinContractive {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsEdelsteinContractive T := by
  intro x y hxy
  calc dist (T x) (T y) ≤ (K : ℝ) * dist x y := hT.dist_le_mul x y
    _ < 1 * dist x y := mul_lt_mul_of_pos_right (NNReal.coe_lt_one.mpr hT.1) (dist_pos.mpr hxy)
    _ = dist x y := one_mul _

namespace IsEdelsteinContractive

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- Strict distance contraction $d(Tx, Ty) < d(x, y)$ for distinct points $x \ne y$. -/
theorem dist_lt (hT : IsEdelsteinContractive T) {x y : X} (hxy : x ≠ y) :
    dist (T x) (T y) < dist x y :=
  hT hxy

/-- Nonexpansiveness $d(Tx, Ty) \le d(x, y)$ for all $x, y \in X$. -/
theorem dist_le (hT : IsEdelsteinContractive T) (x y : X) :
    dist (T x) (T y) ≤ dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (hT hxy).le

/-- Every Edelstein contractive map is $1$-Lipschitz. -/
theorem lipschitzWith_one (hT : IsEdelsteinContractive T) : LipschitzWith 1 T :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using hT.dist_le x y

/-- Every Edelstein contractive map is uniformly continuous. -/
theorem uniformContinuous (hT : IsEdelsteinContractive T) : UniformContinuous T :=
  hT.lipschitzWith_one.uniformContinuous

/-- Every Edelstein contractive map is continuous. -/
theorem continuous (hT : IsEdelsteinContractive T) : Continuous T :=
  hT.lipschitzWith_one.continuous

/-- An Edelstein contractive map has at most one fixed point. -/
theorem eq_of_isFixedPt (hT : IsEdelsteinContractive T) {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : x = y := by
  by_contra hxy
  have hlt := hT hxy
  rw [hx.eq, hy.eq] at hlt
  exact lt_irrefl _ hlt

/-- The fixed-point set of an Edelstein contractive map is a subsingleton. -/
theorem subsingleton_fixedPoints (hT : IsEdelsteinContractive T) : (fixedPoints T).Subsingleton :=
  fun _ hx _ hy ↦ hT.eq_of_isFixedPt hx hy

/-- **Edelstein's Fixed-Point Theorem (1962)**: if an Edelstein contractive map $T$ on a
pseudometric space admits an orbit $T^{[n]}(x)$ with a subsequence $T^{[\varphi(k)]}(x)$
converging to $\xi$, then $\xi$ is a fixed point of $T$. -/
theorem isFixedPt_of_tendsto_subseq (hT : IsEdelsteinContractive T) {x ξ : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (fun k ↦ T^[φ k] x) atTop (𝓝 ξ)) : IsFixedPt T ξ := by
  let a : ℕ → ℝ := fun n ↦ dist (T^[n] x) (T^[n + 1] x)
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    simpa only [a, iterate_succ_apply'] using hT.dist_le (T^[n] x) (T^[n + 1] x)
  have ha_bdd : BddBelow (range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have ha_lim : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hTlim : Tendsto (fun k ↦ T (T^[φ k] x)) atTop (𝓝 (T ξ)) :=
    (hT.continuous.tendsto ξ).comp hlim
  have hT2lim : Tendsto (fun k ↦ T (T (T^[φ k] x))) atTop (𝓝 (T (T ξ))) :=
    (hT.continuous.tendsto (T ξ)).comp hTlim
  have hsub0 : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 (dist ξ (T ξ))) := by
    simpa only [a, iterate_succ_apply'] using hlim.dist hTlim
  have hsub1 : Tendsto (fun k ↦ a (φ k + 1)) atTop (𝓝 (dist (T ξ) (T (T ξ)))) := by
    simpa only [a, iterate_succ_apply'] using hTlim.dist hT2lim
  have hφ_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hφ1_top : Tendsto (fun k ↦ φ k + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ_top
  have hL0 : dist ξ (T ξ) = ⨅ n, a n := tendsto_nhds_unique hsub0 (ha_lim.comp hφ_top)
  have hL1 : dist (T ξ) (T (T ξ)) = ⨅ n, a n := tendsto_nhds_unique hsub1 (ha_lim.comp hφ1_top)
  by_contra hne
  have hlt : dist (T ξ) (T (T ξ)) < dist ξ (T ξ) := hT (Ne.symm hne)
  linarith

/-- Characterization of fixed points of an Edelstein contractive map from a convergent orbit
subsequence: $y$ is a fixed point if and only if $y = \xi$. -/
theorem isFixedPt_iff_eq_of_tendsto_subseq (hT : IsEdelsteinContractive T) {x ξ : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (fun k ↦ T^[φ k] x) atTop (𝓝 ξ)) (y : X) :
    IsFixedPt T y ↔ y = ξ :=
  have hξ : IsFixedPt T ξ := hT.isFixedPt_of_tendsto_subseq hφ hlim
  ⟨fun hy ↦ hT.eq_of_isFixedPt hy hξ, fun hy ↦ hy ▸ hξ⟩

/-- Existence and uniqueness of a fixed point for an Edelstein contractive map admitting an orbit
with a convergent subsequence. -/
theorem existsUnique_fixedPt_of_tendsto_subseq (hT : IsEdelsteinContractive T) {x ξ : X}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (fun k ↦ T^[φ k] x) atTop (𝓝 ξ)) :
    ∃! y, IsFixedPt T y :=
  ⟨ξ, hT.isFixedPt_of_tendsto_subseq hφ hlim,
    fun y hy ↦ (hT.isFixedPt_iff_eq_of_tendsto_subseq hφ hlim y).mp hy⟩

/-- Full-orbit convergence in Edelstein's theorem: if a subsequence $T^{[\varphi(k)]}(x)$ of an
orbit of an Edelstein contractive map converges to $\xi$, then the entire orbit $T^{[n]}(x)$
converges to $\xi$. -/
theorem tendsto_iterate_of_tendsto_subseq (hT : IsEdelsteinContractive T) {x ξ : X} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (fun k ↦ T^[φ k] x) atTop (𝓝 ξ)) :
    Tendsto (fun n ↦ T^[n] x) atTop (𝓝 ξ) := by
  have hξ : IsFixedPt T ξ := hT.isFixedPt_of_tendsto_subseq hφ hlim
  let b : ℕ → ℝ := fun n ↦ dist (T^[n] x) ξ
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun n ↦ by
    calc b (n + 1) = dist (T (T^[n] x)) (T ξ) := by simp only [b, iterate_succ_apply', hξ.eq]
      _ ≤ dist (T^[n] x) ξ := hT.dist_le (T^[n] x) ξ
  have hb_bdd : BddBelow (range b) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have hb_lim : Tendsto b atTop (𝓝 (⨅ n, b n)) := tendsto_atTop_ciInf hb_anti hb_bdd
  have hb_sub_zero : Tendsto (fun k ↦ b (φ k)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  have hinf_zero : (⨅ n, b n) = 0 :=
    tendsto_nhds_unique (hb_lim.comp hφ.tendsto_atTop) hb_sub_zero
  rw [hinf_zero] at hb_lim
  exact tendsto_iff_dist_tendsto_zero.mpr hb_lim

end PseudoMetric

section Compact

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X] {T : X → X}

/-- Compact-space Edelstein fixed-point theorem: every Edelstein contractive self-map on a
nonempty compact pseudometric space admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_compactSpace (hT : IsEdelsteinContractive T) :
    ∃! y, IsFixedPt T y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨ξ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq (fun n ↦ T^[n] x₀)
  exact hT.existsUnique_fixedPt_of_tendsto_subseq hφ hlim

/-- Distinguished unique fixed point of an Edelstein contractive self-map on a nonempty compact
pseudometric space. -/
noncomputable def fixedPoint (hT : IsEdelsteinContractive T) : X :=
  hT.existsUnique_fixedPt_of_compactSpace.choose

/-- Explicit definition of `IsEdelsteinContractive.fixedPoint`. -/
lemma fixedPoint_def (hT : IsEdelsteinContractive T) :
    hT.fixedPoint = hT.existsUnique_fixedPt_of_compactSpace.choose :=
  rfl

/-- `IsEdelsteinContractive.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsEdelsteinContractive T) : IsFixedPt T hT.fixedPoint :=
  hT.existsUnique_fixedPt_of_compactSpace.choose_spec.1

/-- Uniqueness characterization of `IsEdelsteinContractive.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hT : IsEdelsteinContractive T) {y : X} (hy : IsFixedPt T y) :
    y = hT.fixedPoint :=
  hT.existsUnique_fixedPt_of_compactSpace.choose_spec.2 y hy

/-- The fixed-point set of an Edelstein contractive self-map on a nonempty compact pseudometric
space is the singleton `{hT.fixedPoint}`. -/
theorem fixedPoints_eq_singleton (hT : IsEdelsteinContractive T) :
    fixedPoints T = {hT.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hy ↦ hT.eq_fixedPoint_of_isFixedPt hy, fun hy ↦ hy.symm ▸ hT.isFixedPt_fixedPoint⟩

/-- Every Picard orbit of an Edelstein contractive self-map on a nonempty compact pseudometric
space converges to `IsEdelsteinContractive.fixedPoint`. -/
theorem tendsto_iterate_of_compactSpace (hT : IsEdelsteinContractive T) (x : X) :
    Tendsto (fun n ↦ T^[n] x) atTop (𝓝 hT.fixedPoint) := by
  obtain ⟨ξ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq (fun n ↦ T^[n] x)
  have hξ : ξ = hT.fixedPoint :=
    hT.eq_fixedPoint_of_isFixedPt (hT.isFixedPt_of_tendsto_subseq hφ hlim)
  exact hξ ▸ hT.tendsto_iterate_of_tendsto_subseq hφ hlim

end Compact

end IsEdelsteinContractive

end EdelsteinContractive

section EdelsteinWitnesses

open Set Filter Function
open scoped NNReal

/-- Positive non-vacuity witness: $x \mapsto x / 2$ on $\mathbb{R}$ is Edelstein contractive. -/
theorem isEdelsteinContractive_half : IsEdelsteinContractive (fun x : ℝ ↦ x / 2) := by
  intro x y hxy
  rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_pos.mpr (sub_ne_zero.mpr hxy)]

/-- Negative witness: the identity map on $\mathbb{R}$ is not Edelstein contractive. -/
theorem not_isEdelsteinContractive_id : ¬ IsEdelsteinContractive (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Complete non-compact separating map $T(x) = x + \frac{1}{x + 1}$ on $[0, \infty)$: Edelstein
contractive, fixed-point-free, and not a Banach contraction for any $K \in \mathbb{R}_{\ge 0}$. -/
noncomputable def edelsteinNoFixedPtMap (x : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨x.val + 1 / (x.val + 1), mem_Ici.mpr (by have hx : 0 ≤ x.val := x.property; positivity)⟩

/-- Explicit unfolding formula for `edelsteinNoFixedPtMap`. -/
lemma edelsteinNoFixedPtMap_def :
    edelsteinNoFixedPtMap =
      fun x : Set.Ici (0 : ℝ) ↦
        ⟨x.val + 1 / (x.val + 1), mem_Ici.mpr (by have hx : 0 ≤ x.val := x.property; positivity)⟩ :=
  rfl

/-- Underlying real value of `edelsteinNoFixedPtMap x`. -/
@[simp, grind =]
lemma coe_edelsteinNoFixedPtMap (x : Set.Ici (0 : ℝ)) :
    (edelsteinNoFixedPtMap x : ℝ) = x.val + 1 / (x.val + 1) :=
  rfl

/-- `edelsteinNoFixedPtMap` is Edelstein contractive on $[0, \infty)$. -/
theorem isEdelsteinContractive_edelsteinNoFixedPtMap :
    IsEdelsteinContractive edelsteinNoFixedPtMap := by
  intro x y hxy
  have hx0 : 0 ≤ x.val := x.property
  have hy0 : 0 ≤ y.val := y.property
  have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
  have hx1 : 0 < x.val + 1 := by linarith
  have hy1 : 0 < y.val + 1 := by linarith
  have hprod : 1 ≤ (x.val + 1) * (y.val + 1) := by nlinarith
  have hinv_pos : 0 < 1 / ((x.val + 1) * (y.val + 1)) := by positivity
  have hinv_le : 1 / ((x.val + 1) * (y.val + 1)) ≤ 1 :=
    (div_le_one (by positivity)).mpr hprod
  have hdiff :
      (x.val + 1 / (x.val + 1)) - (y.val + 1 / (y.val + 1)) =
        (x.val - y.val) * (1 - 1 / ((x.val + 1) * (y.val + 1))) := by
    field_simp
    ring
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_edelsteinNoFixedPtMap, coe_edelsteinNoFixedPtMap,
    Real.dist_eq, Real.dist_eq, hdiff, abs_mul,
    abs_of_nonneg (show 0 ≤ 1 - 1 / ((x.val + 1) * (y.val + 1)) by linarith)]
  have habs : 0 < |x.val - y.val| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- `edelsteinNoFixedPtMap` has no fixed points in $[0, \infty)$. -/
theorem not_isFixedPt_edelsteinNoFixedPtMap (x : Set.Ici (0 : ℝ)) :
    ¬ IsFixedPt edelsteinNoFixedPtMap x := by
  intro hx
  have hval : x.val + 1 / (x.val + 1) = x.val := congr_arg Subtype.val hx
  have hx0 : 0 ≤ x.val := x.property
  have hpos : (0 : ℝ) < 1 / (x.val + 1) := by positivity
  linarith

/-- The fixed-point set of `edelsteinNoFixedPtMap` is empty. -/
theorem fixedPoints_edelsteinNoFixedPtMap_eq_empty : fixedPoints edelsteinNoFixedPtMap = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr not_isFixedPt_edelsteinNoFixedPtMap

/-- `edelsteinNoFixedPtMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_edelsteinNoFixedPtMap (K : ℝ≥0) :
    ¬ ContractingWith K edelsteinNoFixedPtMap := by
  intro hK
  have : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  exact not_isFixedPt_edelsteinNoFixedPtMap _ hK.fixedPoint_isFixedPt

/-- Non-vacuity witness: there exists an Edelstein contractive map on a `Nontrivial` complete
metric space. -/
theorem exists_nontrivial_isEdelsteinContractive :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsEdelsteinContractive X m.toPseudoMetricSpace T :=
  ⟨ℝ, inferInstance, fun x ↦ x / 2, inferInstance, inferInstance, isEdelsteinContractive_half⟩

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ that is not Edelstein
contractive. -/
theorem exists_not_isEdelsteinContractive : ∃ T : ℝ → ℝ, ¬ IsEdelsteinContractive T :=
  ⟨id, not_isEdelsteinContractive_id⟩

/-- Sharpness witness for compactness in Edelstein's fixed-point theorem: there exists a
`Nontrivial` complete metric space and a fixed-point-free Edelstein contractive self-map that is
not a Banach contraction for any $K$. -/
theorem exists_nontrivial_complete_isEdelsteinContractive_fixedPt_free :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsEdelsteinContractive X m.toPseudoMetricSpace T ∧
        (∀ K : ℝ≥0, ¬ @ContractingWith X m.toEMetricSpace K T) ∧ fixedPoints T = ∅ := by
  have hnt : Nontrivial (Set.Ici (0 : ℝ)) :=
    ⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩
  exact ⟨Set.Ici (0 : ℝ), inferInstance, edelsteinNoFixedPtMap, hnt,
    isClosed_Ici.completeSpace_coe, isEdelsteinContractive_edelsteinNoFixedPtMap,
    not_contractingWith_edelsteinNoFixedPtMap, fixedPoints_edelsteinNoFixedPtMap_eq_empty⟩

end EdelsteinWitnesses
