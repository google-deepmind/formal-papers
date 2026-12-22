module

public import PaperLib.Dynamics.Flow.MinimalSet
public import Mathlib.Dynamics.OmegaLimit
public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Dynamics.Flow.Stable

import Mathlib.Data.Set.Card
import Mathlib.Topology.Sequences
import TauCeti.Topology.OmegaLimit

/-!
# Periodic Points, Limit Sets, Non-Wandering Sets, Flow Equivalence, and Morse Optimality

This module builds on `PaperLib.Dynamics.Flow.MinimalSet`, `TauCeti.Dynamics.Flow.ClosedOrbit`,
and `TauCeti.Dynamics.Flow.Stable` to develop qualitative invariants of continuous
$\mathbb{R}$-flows:

1. **Periodic points and critical elements (`Flow.IsPeriodicPoint`, `Flow.IsCriticalElement`)**:
   non-stationary points with a positive return time $T > 0$, equivalence with
   `Nonempty {γ : Flow.PeriodicTrajectory φ // γ.point = x}` and positivity of
   `Flow.minimalPeriod` on $T_1$ spaces, orbit/time-reversal invariance, and critical elements.
2. **$\omega$-limit and $\alpha$-limit sets (`Flow.omegaLimitPt`, `Flow.alphaLimitPt`)**:
   pointwise forward and backward limit sets via Mathlib's `omegaLimit`, `MapClusterPt` and
   sequential characterizations, closedness, invariance, time-reversal duality, and the compact
   Hausdorff characterization `x ∈ stableSet φ p ↔ φ.omegaLimitPt x = {p}`.
3. **Wandering and non-wandering sets (`Flow.IsWandering`, `Flow.nonWanderingSet`)**:
   pointwise wandering criterion and $\Omega(\varphi)$, closedness, invariance, time-reversal
   invariance, inclusions of stationary/periodic points and $\omega$- and $\alpha$-limit sets, and
   `[Nontrivial]` witnesses (`Flow.realAddFlow` vs `Flow.unitAddCircleRotFlow`).
4. **Preservation under flow equivalence and trajectory equivalence (`Flow.TrajectoryEquivalent`)**:
   `IsFlowEquivalence.reverse`, preservation of `IsPeriodicPoint`, `IsCriticalElement`,
   `omegaLimitPt`, `alphaLimitPt`, `stableSet`, and `unstableSet`, preservation of
   `nonWanderingSet` under `IsSemiconjugacy` and `Flow.HasLocallyBoundedReparam`, and
   `Flow.TrajectoryEquivalent` with `¬ TrajectoryEquivalent expScalingFlow expScalingFlow.reverse`.
5. **Morse flow optimality and Poincaré–Hopf critical-point arithmetic**:
   global convergence to finite non-wandering sets on compact Hausdorff spaces, sink/source
   existence under a source/sink/saddle partition, and the Poincaré–Hopf optimality theorem
   characterizing minimal total critical count $4 - \chi$ via $a = b = 1$.

## Main declarations

* `Flow.IsPeriodicPoint`, `Flow.isPeriodicPoint_iff_nonempty_periodicTrajectory`,
  `Flow.isPeriodicPoint_iff_minimalPeriod_pos`, `Flow.IsCriticalElement`.
* `Flow.omegaLimitPt`, `Flow.alphaLimitPt`, `Flow.mem_omegaLimitPt_iff_mapClusterPt`,
  `Flow.mem_alphaLimitPt_iff_mapClusterPt`, `Flow.mem_omegaLimitPt_iff_exists_seq`,
  `Flow.mem_alphaLimitPt_iff_exists_seq`, `Flow.omegaLimitPt_reverse`, `Flow.alphaLimitPt_reverse`,
  `Flow.mem_stableSet_iff_omegaLimitPt_eq_singleton`,
  `Flow.mem_unstableSet_iff_alphaLimitPt_eq_singleton`.
* `Flow.IsWandering`, `Flow.nonWanderingSet`, `Flow.isClosed_nonWanderingSet`,
  `Flow.isInvariant_nonWanderingSet`, `Flow.nonWanderingSet_reverse`,
  `Flow.stationarySet_subset_nonWanderingSet`, `Flow.isPeriodicPoint_mem_nonWanderingSet`,
  `Flow.omegaLimitPt_subset_nonWanderingSet`, `Flow.alphaLimitPt_subset_nonWanderingSet`.
* `Flow.IsFlowEquivalence.reverse`, `Flow.IsFlowEquivalence.isPeriodicPoint_iff`,
  `Flow.IsFlowEquivalence.isCriticalElement_iff`, `Flow.IsFlowEquivalence.image_omegaLimitPt`,
  `Flow.IsFlowEquivalence.image_alphaLimitPt`, `Flow.IsFlowEquivalence.image_stableSet`,
  `Flow.IsFlowEquivalence.image_unstableSet`, `Flow.HasLocallyBoundedReparam`,
  `Flow.image_nonWanderingSet_of_isSemiconjugacy`,
  `Flow.HasLocallyBoundedReparam.image_nonWanderingSet`, `Flow.TrajectoryEquivalent`,
  `Flow.equivalence_trajectoryEquivalent`.
* `Flow.exists_mem_unstableSet_inter_stableSet_of_nonWanderingSet_eq`,
  `Flow.nonempty_sinks_of_nonWanderingSet_partition`,
  `Flow.nonempty_sources_of_nonWanderingSet_partition`,
  `Flow.morse_total_eq_two_mul_sub_eulerChar`, `Flow.le_morse_total_of_poincare_hopf`,
  `Flow.optimal_morse_count_iff`, `Flow.saddle_count_of_optimal_morse`,
  `Flow.saddle_count_orientable_of_optimal_morse`,
  `Flow.saddle_count_nonorientable_of_optimal_morse`.

## References

* Alexandr Prishlyak, *Enumeration of one-cycle signed chord diagrams and their duals for
  optimal Morse flows on closed surfaces*, arXiv:2610.19194 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function Set Topology

namespace Flow

/-! ### Periodic points and critical elements -/

section PeriodicAndCritical

variable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)

/-- A point $x \in X$ is periodic for a continuous $\mathbb{R}$-flow $\varphi$ if it is not
stationary and admits a positive return time $T > 0$ with $\varphi_T(x) = x$. -/
def IsPeriodicPoint (x : X) : Prop :=
  ¬ φ.IsStationaryPt x ∧ ∃ T : ℝ, 0 < T ∧ φ T x = x

lemma isPeriodicPoint_def (x : X) :
    φ.IsPeriodicPoint x = (¬ φ.IsStationaryPt x ∧ ∃ T : ℝ, 0 < T ∧ φ T x = x) := rfl

@[simp, grind =]
lemma isPeriodicPoint_iff {φ : Flow ℝ X} {x : X} :
    φ.IsPeriodicPoint x ↔ ¬ φ.IsStationaryPt x ∧ ∃ T : ℝ, 0 < T ∧ φ T x = x := Iff.rfl

/-- A point $x \in X$ is periodic for $\varphi$ iff there exists a `Flow.PeriodicTrajectory` based
at $x$. -/
theorem isPeriodicPoint_iff_nonempty_periodicTrajectory {x : X} :
    φ.IsPeriodicPoint x ↔ Nonempty {γ : PeriodicTrajectory φ // γ.point = x} := by
  constructor
  · rintro ⟨hns, T, hT, hTx⟩
    rw [isStationaryPt_iff, not_forall] at hns
    exact ⟨⟨⟨x, T, hT, hTx, hns⟩, rfl⟩⟩
  · rintro ⟨⟨γ, rfl⟩⟩
    exact ⟨by rw [isStationaryPt_iff, not_forall]; exact γ.exists_apply_ne,
      γ.period, γ.period_pos, γ.apply_period⟩

/-- On a $T_1$ space, $x$ is periodic for $\varphi$ iff `φ.minimalPeriod x > 0`. -/
theorem isPeriodicPoint_iff_minimalPeriod_pos [T1Space X] {x : X} :
    φ.IsPeriodicPoint x ↔ 0 < φ.minimalPeriod x := by
  rw [φ.minimalPeriod_pos_iff, isPeriodicPoint_iff, isStationaryPt_iff, not_forall]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨T, hT, hTx⟩ ↦ ⟨T, hT.ne', hTx⟩, fun ⟨T, hT0, hTx⟩ ↦ ?_⟩
  rcases lt_or_gt_of_ne hT0 with hneg | hpos
  · refine ⟨-T, neg_pos.mpr hneg, ?_⟩
    exact φ.mem_periods.mp ((φ.periods x).neg_mem (φ.mem_periods.mpr hTx))
  · exact ⟨T, hpos, hTx⟩

theorem isPeriodicPoint_apply_iff (s : ℝ) (x : X) :
    φ.IsPeriodicPoint (φ s x) ↔ φ.IsPeriodicPoint x := by
  simp only [isPeriodicPoint_iff, isStationaryPt_iff, ← φ.mem_periods, φ.periods_apply]

theorem isStationaryPt_reverse_iff (x : X) :
    φ.reverse.IsStationaryPt x ↔ φ.IsStationaryPt x := by
  simp only [isStationaryPt_iff, reverse_apply]
  exact ⟨fun h t ↦ by simpa using h (-t), fun h t ↦ h (-t)⟩

@[simp, grind =]
theorem stationarySet_reverse : φ.reverse.stationarySet = φ.stationarySet :=
  Set.ext fun x ↦ φ.isStationaryPt_reverse_iff x

theorem isPeriodicPoint_reverse_iff (x : X) :
    φ.reverse.IsPeriodicPoint x ↔ φ.IsPeriodicPoint x := by
  simp only [isPeriodicPoint_iff, isStationaryPt_reverse_iff, reverse_apply]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨T, hT, hTx⟩ ↦ ⟨T, hT, ?_⟩, fun ⟨T, hT, hTx⟩ ↦ ⟨T, hT, ?_⟩⟩
  · have hmem : -(-T) ∈ φ.periods x := (φ.periods x).neg_mem (φ.mem_periods.mpr hTx)
    simpa [mem_periods] using hmem
  · exact φ.mem_periods.mp ((φ.periods x).neg_mem (φ.mem_periods.mpr hTx))

/-- A point $x \in X$ is a critical element of $\varphi$ if it is stationary or periodic. -/
def IsCriticalElement (x : X) : Prop :=
  φ.IsStationaryPt x ∨ φ.IsPeriodicPoint x

lemma isCriticalElement_def (x : X) :
    φ.IsCriticalElement x = (φ.IsStationaryPt x ∨ φ.IsPeriodicPoint x) := rfl

@[simp, grind =]
lemma isCriticalElement_iff {φ : Flow ℝ X} {x : X} :
    φ.IsCriticalElement x ↔ φ.IsStationaryPt x ∨ φ.IsPeriodicPoint x := Iff.rfl

/-- A point $x \in X$ is a critical element of $\varphi$ iff it has a positive return time. -/
theorem isCriticalElement_iff_exists_pos_period {x : X} :
    φ.IsCriticalElement x ↔ ∃ T : ℝ, 0 < T ∧ φ T x = x := by
  rw [isCriticalElement_iff, isPeriodicPoint_iff]
  by_cases hs : φ.IsStationaryPt x
  · exact ⟨fun _ ↦ ⟨1, one_pos, hs 1⟩, fun _ ↦ Or.inl hs⟩
  · exact ⟨fun h ↦ h.elim (fun h' ↦ (hs h').elim) And.right, fun h ↦ Or.inr ⟨hs, h⟩⟩

theorem isCriticalElement_reverse_iff (x : X) :
    φ.reverse.IsCriticalElement x ↔ φ.IsCriticalElement x := by
  simp only [isCriticalElement_iff, isStationaryPt_reverse_iff, isPeriodicPoint_reverse_iff]

end PeriodicAndCritical

/-! ### $\omega$-limit and $\alpha$-limit sets of a point -/

section OmegaAlphaLimit

variable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)

private lemma mapClusterPt_comp_tendsto {α β : Type*} {f : α → β} {g : β → X}
    {l₁ : Filter α} {l₂ : Filter β} {y : X}
    (h : MapClusterPt y l₁ (g ∘ f)) (hf : Tendsto f l₁ l₂) :
    MapClusterPt y l₂ g := by
  have hle : map (g ∘ f) l₁ ≤ map g l₂ := by
    rw [← Filter.map_map]
    exact Filter.map_mono hf
  exact Filter.NeBot.mono h (inf_le_inf_left (𝓝 y) hle)

/-- The $\omega$-limit set $\omega_\varphi(x) = \omega(\mathrm{atTop}, \varphi, \{x\})$. -/
def omegaLimitPt (x : X) : Set X :=
  omegaLimit Filter.atTop φ {x}

lemma omegaLimitPt_def (x : X) :
    φ.omegaLimitPt x = omegaLimit Filter.atTop φ {x} := rfl

/-- The $\alpha$-limit set $\alpha_\varphi(x) = \omega(\mathrm{atBot}, \varphi, \{x\})$. -/
def alphaLimitPt (x : X) : Set X :=
  omegaLimit Filter.atBot φ {x}

lemma alphaLimitPt_def (x : X) :
    φ.alphaLimitPt x = omegaLimit Filter.atBot φ {x} := rfl

@[simp, grind =]
theorem mem_omegaLimitPt_iff_mapClusterPt {φ : Flow ℝ X} {x y : X} :
    y ∈ φ.omegaLimitPt x ↔ MapClusterPt y atTop (fun t : ℝ ↦ φ t x) :=
  mem_omegaLimit_singleton_iff_mapClusterPt atTop φ x y

@[simp, grind =]
theorem mem_alphaLimitPt_iff_mapClusterPt {φ : Flow ℝ X} {x y : X} :
    y ∈ φ.alphaLimitPt x ↔ MapClusterPt y atBot (fun t : ℝ ↦ φ t x) :=
  mem_omegaLimit_singleton_iff_mapClusterPt atBot φ x y

/-- The $\omega$-limit set of a point is closed. -/
theorem isClosed_omegaLimitPt (x : X) : IsClosed (φ.omegaLimitPt x) :=
  isClosed_omegaLimit atTop φ {x}

/-- The $\alpha$-limit set of a point is closed. -/
theorem isClosed_alphaLimitPt (x : X) : IsClosed (φ.alphaLimitPt x) :=
  isClosed_omegaLimit atBot φ {x}

/-- The $\omega$-limit set of a point is $\varphi$-invariant. -/
theorem isInvariant_omegaLimitPt (x : X) : IsInvariant φ (φ.omegaLimitPt x) :=
  isInvariant_omegaLimit atTop φ {x} fun t ↦ tendsto_atTop_add_const_left atTop t tendsto_id

/-- The $\alpha$-limit set of a point is $\varphi$-invariant. -/
theorem isInvariant_alphaLimitPt (x : X) : IsInvariant φ (φ.alphaLimitPt x) :=
  isInvariant_omegaLimit atBot φ {x} fun t ↦ tendsto_atBot_add_const_left atBot t tendsto_id

@[simp, grind =]
theorem omegaLimitPt_apply (t : ℝ) (x : X) :
    φ.omegaLimitPt (φ t x) = φ.omegaLimitPt x := by
  simpa only [omegaLimitPt_def, image_singleton] using
    omegaLimit_image_eq atTop φ {x} (fun s ↦ tendsto_atTop_add_const_right atTop s tendsto_id) t

@[simp, grind =]
theorem alphaLimitPt_apply (t : ℝ) (x : X) :
    φ.alphaLimitPt (φ t x) = φ.alphaLimitPt x := by
  simpa only [alphaLimitPt_def, image_singleton] using
    omegaLimit_image_eq atBot φ {x} (fun s ↦ tendsto_atBot_add_const_right atBot s tendsto_id) t

@[simp, grind =]
theorem omegaLimitPt_reverse (x : X) :
    φ.reverse.omegaLimitPt x = φ.alphaLimitPt x := by
  ext y
  rw [mem_omegaLimitPt_iff_mapClusterPt, mem_alphaLimitPt_iff_mapClusterPt]
  simp only [reverse_apply]
  refine ⟨fun h ↦ mapClusterPt_comp_tendsto (f := Neg.neg) (g := fun t : ℝ ↦ φ t x)
    h tendsto_neg_atTop_atBot, fun h ↦ ?_⟩
  have h' : MapClusterPt y atBot ((fun t : ℝ ↦ φ (-t) x) ∘ Neg.neg) := by
    simpa only [Function.comp_def, neg_neg] using h
  exact mapClusterPt_comp_tendsto h' tendsto_neg_atBot_atTop

@[simp, grind =]
theorem alphaLimitPt_reverse (x : X) :
    φ.reverse.alphaLimitPt x = φ.omegaLimitPt x := by
  rw [← φ.reverse.omegaLimitPt_reverse x, reverse_reverse]

/-- Sequential characterization of $\omega_\varphi(x)$ in a first-countable space:
$y \in \omega_\varphi(x)$ iff there exists $t_n \to +\infty$ with $\varphi_{t_n}(x) \to y$. -/
theorem mem_omegaLimitPt_iff_exists_seq [FirstCountableTopology X] {x y : X} :
    y ∈ φ.omegaLimitPt x ↔
      ∃ t : ℕ → ℝ,
        Tendsto t atTop atTop ∧ Tendsto (fun n ↦ φ (t n) x) atTop (𝓝 y) := by
  rw [mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently]
  constructor
  · intro h
    obtain ⟨U, hUbasis⟩ := exists_antitone_basis (𝓝 y)
    have hstep : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) ≤ r ∧ φ r x ∈ U n := fun n ↦
      frequently_atTop.mp (h (U n) (hUbasis.mem n)) (n : ℝ)
    choose t ht_ge ht_mem using hstep
    refine ⟨t, tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop, ?_⟩
    rw [hUbasis.tendsto_right_iff]
    intro N _
    filter_upwards [eventually_ge_atTop N] with n hn using hUbasis.antitone hn (ht_mem n)
  · rintro ⟨t, ht_top, ht_lim⟩ s hs
    rw [frequently_atTop]
    intro a
    obtain ⟨n, hna, hns⟩ :=
      ((ht_top.eventually (eventually_ge_atTop a)).and (ht_lim.eventually hs)).exists
    exact ⟨t n, hna, hns⟩

/-- Sequential characterization of $\alpha_\varphi(x)$ in a first-countable space:
$y \in \alpha_\varphi(x)$ iff there exists $t_n \to -\infty$ with $\varphi_{t_n}(x) \to y$. -/
theorem mem_alphaLimitPt_iff_exists_seq [FirstCountableTopology X] {x y : X} :
    y ∈ φ.alphaLimitPt x ↔
      ∃ t : ℕ → ℝ,
        Tendsto t atTop atBot ∧ Tendsto (fun n ↦ φ (t n) x) atTop (𝓝 y) := by
  rw [← φ.omegaLimitPt_reverse x, φ.reverse.mem_omegaLimitPt_iff_exists_seq]
  exact ⟨fun ⟨t, ht_top, ht_lim⟩ ↦
      ⟨fun n ↦ -t n, tendsto_neg_atTop_atBot.comp ht_top, ht_lim⟩,
    fun ⟨t, ht_bot, ht_lim⟩ ↦ ⟨fun n ↦ -t n, tendsto_neg_atBot_atTop.comp ht_bot,
      by simpa only [reverse_apply, neg_neg] using ht_lim⟩⟩

/-- On a compact Hausdorff space, $x \in W^s(p)$ iff $\omega_\varphi(x) = \{p\}$. -/
theorem mem_stableSet_iff_omegaLimitPt_eq_singleton [CompactSpace X] [T2Space X] {x p : X} :
    x ∈ stableSet φ p ↔ φ.omegaLimitPt x = {p} := by
  rw [mem_stableSet]
  constructor
  · intro h
    ext y
    rw [mem_omegaLimitPt_iff_mapClusterPt, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h.mapClusterPt⟩
    have : (𝓝 y ⊓ map (fun t : ℝ ↦ φ t x) atTop).NeBot := hy
    exact tendsto_nhds_unique (f := id)
      (tendsto_id.mono_left inf_le_left)
      (tendsto_id.mono_left (inf_le_right.trans h))
  · intro h
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ ↦ mem_univ _) fun y _ hy ↦ ?_
    exact mem_singleton_iff.mp (h ▸ mem_omegaLimitPt_iff_mapClusterPt.mpr hy)

/-- On a compact Hausdorff space, $x \in W^u(p)$ iff $\alpha_\varphi(x) = \{p\}$. -/
theorem mem_unstableSet_iff_alphaLimitPt_eq_singleton [CompactSpace X] [T2Space X] {x p : X} :
    x ∈ unstableSet φ p ↔ φ.alphaLimitPt x = {p} := by
  rw [← stableSet_reverse, ← φ.omegaLimitPt_reverse x]
  exact φ.reverse.mem_stableSet_iff_omegaLimitPt_eq_singleton

end OmegaAlphaLimit

/-! ### Wandering points and the non-wandering set -/

section NonWandering

variable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)

/-- A point $p \in X$ is wandering for $\varphi$ if there exist $V \in \mathcal{N}(p)$ and $T > 0$
such that $\varphi_t(V) \cap V = \emptyset$ for all $t \in \mathbb{R}$ with $|t| > T$. -/
def IsWandering (p : X) : Prop :=
  ∃ V ∈ 𝓝 p, ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < |t| → Disjoint (φ t '' V) V

lemma isWandering_def (p : X) :
    φ.IsWandering p =
      (∃ V ∈ 𝓝 p, ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < |t| → Disjoint (φ t '' V) V) :=
  rfl

@[simp, grind =]
lemma isWandering_iff {φ : Flow ℝ X} {p : X} :
    φ.IsWandering p ↔
      ∃ V ∈ 𝓝 p, ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < |t| → Disjoint (φ t '' V) V :=
  Iff.rfl

/-- One-sided characterization of `Flow.IsWandering`: requiring $\varphi_t(V) \cap V = \emptyset$
for $t > T$ is equivalent to requiring it for $|t| > T$. -/
theorem isWandering_iff_pos_time {p : X} :
    φ.IsWandering p ↔
      ∃ V ∈ 𝓝 p, ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < t → Disjoint (φ t '' V) V := by
  refine ⟨fun ⟨V, hV, T, hT, hdisj⟩ ↦ ⟨V, hV, T, hT, fun t ht ↦
      hdisj t (ht.trans_le (le_abs_self t))⟩,
    fun ⟨V, hV, T, hT, hdisj⟩ ↦ ⟨V, hV, T, hT, fun t ht ↦ ?_⟩⟩
  rcases le_or_gt 0 t with hnonneg | hneg
  · exact hdisj t ((abs_of_nonneg hnonneg) ▸ ht)
  · have hpos : T < -t := by rwa [abs_of_neg hneg] at ht
    rw [disjoint_left]
    rintro y ⟨x, hxV, rfl⟩ hyV
    have hmem : x ∈ φ (-t) '' V :=
      ⟨φ t x, hyV, by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]⟩
    exact (disjoint_left.mp (hdisj (-t) hpos)) hmem hxV

/-- The non-wandering set
$\Omega(\varphi) = \{p \in X \mid \neg\,\mathrm{IsWandering}(\varphi, p)\}$
of a continuous $\mathbb{R}$-flow $\varphi$. -/
def nonWanderingSet : Set X :=
  {p : X | ¬ φ.IsWandering p}

lemma nonWanderingSet_def :
    φ.nonWanderingSet = {p : X | ¬ φ.IsWandering p} := rfl

@[simp, grind =]
lemma mem_nonWanderingSet_iff {φ : Flow ℝ X} {p : X} :
    p ∈ φ.nonWanderingSet ↔ ¬ φ.IsWandering p := Iff.rfl

/-- Return-time characterization of `Flow.nonWanderingSet`: $p \in \Omega(\varphi)$ iff every
neighborhood $V \in \mathcal{N}(p)$ returns to itself at arbitrarily large positive times. -/
theorem mem_nonWanderingSet_iff_forall_exists_pos {p : X} :
    p ∈ φ.nonWanderingSet ↔
      ∀ V ∈ 𝓝 p, ∀ T : ℝ, 0 < T →
        ∃ t : ℝ, T < t ∧ (φ t '' V ∩ V).Nonempty := by
  rw [mem_nonWanderingSet_iff, φ.isWandering_iff_pos_time]
  push Not
  simp only [not_disjoint_iff_nonempty_inter]

/-- The non-wandering set $\Omega(\varphi)$ is closed in $X$. -/
theorem isClosed_nonWanderingSet : IsClosed φ.nonWanderingSet := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_
  rw [mem_compl_iff, mem_nonWanderingSet_iff, not_not] at hp
  rcases hp with ⟨V, hV, T, hT, hdisj⟩
  obtain ⟨U, hUV, hUopen, hpU⟩ := mem_nhds_iff.mp hV
  refine ⟨U, fun q hq ↦ ?_, hUopen, hpU⟩
  rw [mem_compl_iff, mem_nonWanderingSet_iff, not_not]
  exact ⟨U, hUopen.mem_nhds hq, T, hT,
    fun t ht ↦ (hdisj t ht).mono (image_mono hUV) hUV⟩

theorem isWandering_reverse_iff (p : X) :
    φ.reverse.IsWandering p ↔ φ.IsWandering p := by
  simp only [isWandering_iff]
  refine exists_congr fun V ↦ and_congr_right fun _ ↦ exists_congr fun T ↦
    and_congr_right fun _ ↦ ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have h' := h (-t) (by simpa only [abs_neg] using ht)
    have himg : φ.reverse (-t) '' V = φ t '' V := by ext y; simp [reverse_apply]
    rwa [himg] at h'
  · have h' := h (-t) (by simpa only [abs_neg] using ht)
    have himg : φ.reverse t '' V = φ (-t) '' V := by ext y; simp [reverse_apply]
    rwa [himg]

@[simp, grind =]
theorem nonWanderingSet_reverse : φ.reverse.nonWanderingSet = φ.nonWanderingSet := by
  ext p; simp only [mem_nonWanderingSet_iff, isWandering_reverse_iff]

/-- The non-wandering set $\Omega(\varphi)$ is $\varphi$-invariant. -/
theorem isInvariant_nonWanderingSet : IsInvariant φ φ.nonWanderingSet := by
  intro s p hp
  rw [mem_nonWanderingSet_iff] at hp ⊢
  rintro ⟨V, hV, T, hT, hdisj⟩
  apply hp
  have hpre : φ s ⁻¹' V ∈ 𝓝 p := (φ.continuous_toFun s).continuousAt.preimage_mem_nhds hV
  refine ⟨φ s ⁻¹' V, hpre, T, hT, fun t ht ↦ ?_⟩
  rw [disjoint_left]
  rintro y ⟨x, hx, rfl⟩ hy
  have hmem : φ t (φ s x) ∈ φ t '' V := ⟨φ s x, hx, rfl⟩
  have heq : φ t (φ s x) = φ s (φ t x) := by rw [← φ.map_add, ← φ.map_add, add_comm]
  exact (disjoint_left.mp (hdisj t ht)) hmem (heq ▸ hy)

/-- Every stationary point belongs to $\Omega(\varphi)$. -/
theorem stationarySet_subset_nonWanderingSet :
    φ.stationarySet ⊆ φ.nonWanderingSet := by
  intro p hp
  rw [mem_nonWanderingSet_iff_forall_exists_pos]
  intro V hV T _
  exact ⟨T + 1, lt_add_one T, p, ⟨p, mem_of_mem_nhds hV, hp (T + 1)⟩, mem_of_mem_nhds hV⟩

/-- Every periodic point belongs to $\Omega(\varphi)$. -/
theorem isPeriodicPoint_mem_nonWanderingSet {p : X} (hp : φ.IsPeriodicPoint p) :
    p ∈ φ.nonWanderingSet := by
  rcases hp with ⟨_, T₀, hT₀, hTp⟩
  rw [mem_nonWanderingSet_iff_forall_exists_pos]
  intro V hV T _
  obtain ⟨n, hn⟩ := exists_nat_gt (T / T₀)
  have hper : φ ((n : ℝ) * T₀) p = p := by
    have hmem : n • T₀ ∈ φ.periods p := (φ.periods p).nsmul_mem (φ.mem_periods.mpr hTp) n
    simpa [nsmul_eq_mul, mem_periods] using hmem
  exact ⟨(n : ℝ) * T₀, (div_lt_iff₀ hT₀).mp hn, p,
    ⟨p, mem_of_mem_nhds hV, hper⟩, mem_of_mem_nhds hV⟩

/-- Every $\omega$-limit set $\omega_\varphi(x)$ is contained in $\Omega(\varphi)$. -/
theorem omegaLimitPt_subset_nonWanderingSet (x : X) :
    φ.omegaLimitPt x ⊆ φ.nonWanderingSet := by
  intro p hp
  rw [mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently] at hp
  rw [mem_nonWanderingSet_iff_forall_exists_pos]
  intro V hV T _
  have hfreq := frequently_atTop.mp (hp V hV)
  obtain ⟨t₁, _, ht₁⟩ := hfreq 0
  obtain ⟨t₂, ht₂_ge, ht₂⟩ := hfreq (t₁ + T + 1)
  refine ⟨t₂ - t₁, by linarith, φ t₂ x, ⟨φ t₁ x, ht₁, ?_⟩, ht₂⟩
  rw [← φ.map_add, sub_add_cancel]

/-- Every $\alpha$-limit set $\alpha_\varphi(x)$ is contained in $\Omega(\varphi)$. -/
theorem alphaLimitPt_subset_nonWanderingSet (x : X) :
    φ.alphaLimitPt x ⊆ φ.nonWanderingSet := by
  rw [← φ.omegaLimitPt_reverse x, ← φ.nonWanderingSet_reverse]
  exact φ.reverse.omegaLimitPt_subset_nonWanderingSet x

end NonWandering

/-! ### Preservation under flow equivalence and trajectory equivalence -/

section FlowEquivalencePreservation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma strictMono_surjective_tendsto_atTop {f : ℝ → ℝ}
    (hmono : StrictMono f) (hsurj : Surjective f) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨a, rfl⟩ := hsurj b
  exact ⟨a, fun t ht ↦ hmono.monotone ht⟩

private lemma homeomorph_image_mem_nhds (h : X ≃ₜ Y) {U : Set X} {p : X} (hU : U ∈ 𝓝 p) :
    h '' U ∈ 𝓝 (h p) := by
  have hpre : h.symm ⁻¹' U ∈ 𝓝 (h p) :=
    h.symm.continuous.continuousAt.preimage_mem_nhds (by simpa only [h.symm_apply_apply] using hU)
  have heq : h '' U = h.symm ⁻¹' U := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦
      by simpa only [mem_preimage, ← hxy, h.symm_apply_apply] using hx,
      fun hy ↦ ⟨h.symm y, hy, h.apply_symm_apply y⟩⟩
  rwa [heq]

/-- Time reversal preserves `Flow.IsFlowEquivalence`. -/
theorem IsFlowEquivalence.reverse {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h φ ψ) :
    IsFlowEquivalence h φ.reverse ψ.reverse := by
  rcases hh with ⟨ρ, hmono, hsurj, hflow⟩
  refine ⟨fun t x ↦ -ρ (-t) x, fun x t₁ t₂ hlt ↦ neg_lt_neg (hmono x (neg_lt_neg hlt)),
    fun x s ↦ ?_, fun t x ↦ by simpa only [reverse_apply, neg_neg] using hflow (-t) x⟩
  obtain ⟨t, ht⟩ := hsurj x (-s)
  exact ⟨-t, by simp [ht]⟩

private lemma IsFlowEquivalence.isPeriodicPoint_mp {h : X ≃ₜ Y} {φ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hh : IsFlowEquivalence h φ ψ) {x : X} (hx : φ.IsPeriodicPoint x) :
    ψ.IsPeriodicPoint (h x) := by
  rcases hx with ⟨hns, T, hTpos, hTx⟩
  refine ⟨fun hst ↦ hns ((hh.isStationaryPt_iff x).mpr hst), ?_⟩
  rcases hh with ⟨ρ, hmono, _, hflow⟩
  refine ⟨ρ T x - ρ 0 x, sub_pos.mpr (hmono x hTpos), ?_⟩
  have h0 : ψ (ρ 0 x) (h x) = h x := by simpa only [φ.map_zero_apply] using (hflow 0 x).symm
  have hT : ψ (ρ T x) (h x) = h x := by simpa only [hTx] using (hflow T x).symm
  have hneg0 : ψ (-ρ 0 x) (h x) = h x :=
    ψ.mem_periods.mp ((ψ.periods (h x)).neg_mem (ψ.mem_periods.mpr h0))
  rw [sub_eq_add_neg, ψ.map_add, hneg0, hT]

/-- A flow equivalence preserves periodic points. -/
theorem IsFlowEquivalence.isPeriodicPoint_iff {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h φ ψ) (x : X) :
    φ.IsPeriodicPoint x ↔ ψ.IsPeriodicPoint (h x) :=
  ⟨hh.isPeriodicPoint_mp, fun hy ↦ by
    simpa only [Homeomorph.symm_apply_apply] using hh.symm.isPeriodicPoint_mp hy⟩

/-- A flow equivalence preserves critical elements. -/
theorem IsFlowEquivalence.isCriticalElement_iff {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h φ ψ) (x : X) :
    φ.IsCriticalElement x ↔ ψ.IsCriticalElement (h x) :=
  or_congr (hh.isStationaryPt_iff x) (hh.isPeriodicPoint_iff x)

private lemma IsFlowEquivalence.image_omegaLimitPt_subset {h : X ≃ₜ Y} {φ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hh : IsFlowEquivalence h φ ψ) (x : X) :
    h '' φ.omegaLimitPt x ⊆ ψ.omegaLimitPt (h x) := by
  rcases hh with ⟨ρ, hmono, hsurj, hflow⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_omegaLimitPt_iff_mapClusterPt] at hz ⊢
  have h1 : MapClusterPt (h z) atTop (fun t : ℝ ↦ h (φ t x)) :=
    hz.map h.continuous.continuousAt (tendsto_map' le_rfl)
  have h2 : MapClusterPt (h z) atTop ((fun s : ℝ ↦ ψ s (h x)) ∘ fun t : ℝ ↦ ρ t x) := by
    simpa only [Function.comp_def, hflow] using h1
  exact mapClusterPt_comp_tendsto h2 (strictMono_surjective_tendsto_atTop (hmono x) (hsurj x))

/-- A flow equivalence maps $\omega_\varphi(x)$ onto $\omega_\psi(h(x))$. -/
theorem IsFlowEquivalence.image_omegaLimitPt {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h φ ψ) (x : X) :
    h '' φ.omegaLimitPt x = ψ.omegaLimitPt (h x) := by
  refine Subset.antisymm (hh.image_omegaLimitPt_subset x) fun y hy ↦ ?_
  have hmem : h.symm y ∈ φ.omegaLimitPt x := by
    have hsub := hh.symm.image_omegaLimitPt_subset (h x) ⟨y, hy, rfl⟩
    simpa only [Homeomorph.symm_apply_apply] using hsub
  exact ⟨h.symm y, hmem, h.apply_symm_apply y⟩

/-- A flow equivalence maps $\alpha_\varphi(x)$ onto $\alpha_\psi(h(x))$. -/
theorem IsFlowEquivalence.image_alphaLimitPt {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h φ ψ) (x : X) :
    h '' φ.alphaLimitPt x = ψ.alphaLimitPt (h x) := by
  rw [← φ.omegaLimitPt_reverse x, ← ψ.omegaLimitPt_reverse (h x)]
  exact hh.reverse.image_omegaLimitPt x

private lemma IsFlowEquivalence.mem_stableSet_mpr {h : X ≃ₜ Y} {φ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hh : IsFlowEquivalence h φ ψ) {x y : X} (hy : y ∈ stableSet φ x) :
    h y ∈ stableSet ψ (h x) := by
  rcases hh with ⟨ρ, hmono, hsurj, hflow⟩
  rw [mem_stableSet] at hy ⊢
  let e : ℝ ≃o ℝ :=
    StrictMono.orderIsoOfSurjective (fun t : ℝ ↦ ρ t y) (hmono y) (hsurj y)
  have htend_e : Tendsto e.symm atTop atTop :=
    strictMono_surjective_tendsto_atTop e.symm.strictMono e.symm.surjective
  refine (((h.continuous.tendsto x).comp hy).comp htend_e).congr fun s ↦ ?_
  dsimp only [Function.comp_def]
  rw [hflow (e.symm s) y]
  have hs : ρ (e.symm s) y = s := e.apply_symm_apply s
  rw [hs]

/-- A flow equivalence preserves membership in stable sets. -/
theorem IsFlowEquivalence.mem_stableSet_iff {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h φ ψ) {x y : X} :
    h y ∈ stableSet ψ (h x) ↔ y ∈ stableSet φ x :=
  ⟨fun hy ↦ by simpa only [Homeomorph.symm_apply_apply] using hh.symm.mem_stableSet_mpr hy,
    hh.mem_stableSet_mpr⟩

/-- A flow equivalence maps `Flow.stableSet φ x` onto `Flow.stableSet ψ (h x)`. -/
theorem IsFlowEquivalence.image_stableSet {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h φ ψ) (x : X) :
    h '' stableSet φ x = stableSet ψ (h x) := by
  ext y
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hh.mem_stableSet_iff.mpr hz, fun hy ↦ ?_⟩
  exact ⟨h.symm y, hh.mem_stableSet_iff.mp (by simpa only [h.apply_symm_apply] using hy),
    h.apply_symm_apply y⟩

/-- A flow equivalence preserves membership in unstable sets. -/
theorem IsFlowEquivalence.mem_unstableSet_iff {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h φ ψ) {x y : X} :
    h y ∈ unstableSet ψ (h x) ↔ y ∈ unstableSet φ x := by
  rw [← stableSet_reverse, ← stableSet_reverse]
  exact hh.reverse.mem_stableSet_iff

/-- A flow equivalence maps `Flow.unstableSet φ x` onto `Flow.unstableSet ψ (h x)`. -/
theorem IsFlowEquivalence.image_unstableSet {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h φ ψ) (x : X) :
    h '' unstableSet φ x = unstableSet ψ (h x) := by
  rw [← stableSet_reverse, ← stableSet_reverse]
  exact hh.reverse.image_stableSet x

/-- A homeomorphism $h \colon X \simeq_{\mathrm{t}} Y$ satisfies `Flow.HasLocallyBoundedReparam`
between $\varphi$ and $\psi$ if it admits an orientation-preserving surjective orbit
reparametrization $\rho$ that is locally bounded on neighborhoods in both forward and inverse
time directions. -/
def HasLocallyBoundedReparam (h : X ≃ₜ Y) (φ : Flow ℝ X) (ψ : Flow ℝ Y) : Prop :=
  ∃ ρ : ℝ → X → ℝ,
    (∀ x : X, StrictMono fun t : ℝ ↦ ρ t x) ∧
      (∀ x : X, Surjective fun t : ℝ ↦ ρ t x) ∧
      (∀ (t : ℝ) (x : X), h (φ t x) = ψ (ρ t x) (h x)) ∧
      (∀ (p : X) (T : ℝ),
        ∃ U ∈ 𝓝 p, ∃ S : ℝ, ∀ x ∈ U, ∀ t : ℝ, |t| ≤ T → |ρ t x| ≤ S) ∧
      (∀ (p : X) (S : ℝ),
        ∃ U ∈ 𝓝 p, ∃ T : ℝ, ∀ x ∈ U, ∀ t : ℝ, |ρ t x| ≤ S → |t| ≤ T)

lemma hasLocallyBoundedReparam_def (h : X ≃ₜ Y) (φ : Flow ℝ X) (ψ : Flow ℝ Y) :
    HasLocallyBoundedReparam h φ ψ =
      (∃ ρ : ℝ → X → ℝ,
        (∀ x : X, StrictMono fun t : ℝ ↦ ρ t x) ∧
          (∀ x : X, Surjective fun t : ℝ ↦ ρ t x) ∧
          (∀ (t : ℝ) (x : X), h (φ t x) = ψ (ρ t x) (h x)) ∧
          (∀ (p : X) (T : ℝ), ∃ U ∈ 𝓝 p, ∃ S : ℝ,
            ∀ x ∈ U, ∀ t : ℝ, |t| ≤ T → |ρ t x| ≤ S) ∧
          (∀ (p : X) (S : ℝ), ∃ U ∈ 𝓝 p, ∃ T : ℝ,
            ∀ x ∈ U, ∀ t : ℝ, |ρ t x| ≤ S → |t| ≤ T)) := rfl

@[simp, grind =]
lemma hasLocallyBoundedReparam_iff {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y} :
    HasLocallyBoundedReparam h φ ψ ↔
      ∃ ρ : ℝ → X → ℝ,
        (∀ x : X, StrictMono fun t : ℝ ↦ ρ t x) ∧
          (∀ x : X, Surjective fun t : ℝ ↦ ρ t x) ∧
          (∀ (t : ℝ) (x : X), h (φ t x) = ψ (ρ t x) (h x)) ∧
          (∀ (p : X) (T : ℝ), ∃ U ∈ 𝓝 p, ∃ S : ℝ,
            ∀ x ∈ U, ∀ t : ℝ, |t| ≤ T → |ρ t x| ≤ S) ∧
          (∀ (p : X) (S : ℝ), ∃ U ∈ 𝓝 p, ∃ T : ℝ,
            ∀ x ∈ U, ∀ t : ℝ, |ρ t x| ≤ S → |t| ≤ T) := Iff.rfl

/-- Every locally bounded reparametrization is a `Flow.IsFlowEquivalence`. -/
theorem HasLocallyBoundedReparam.isFlowEquivalence {h : X ≃ₜ Y} {φ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hh : HasLocallyBoundedReparam h φ ψ) :
    IsFlowEquivalence h φ ψ := by
  rcases hh with ⟨ρ, hmono, hsurj, hflow, _, _⟩
  exact ⟨ρ, hmono, hsurj, hflow⟩

/-- Every homeomorphic conjugacy `Flow.IsSemiconjugacy h φ ψ` has locally bounded
reparametrization (with $\rho(t, x) = t$). -/
theorem HasLocallyBoundedReparam.of_isSemiconjugacy {h : X ≃ₜ Y} {φ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hconj : IsSemiconjugacy h φ ψ) :
    HasLocallyBoundedReparam h φ ψ :=
  ⟨fun t _ ↦ t, fun _ ↦ strictMono_id, fun _ ↦ surjective_id, hconj.semiconj,
    fun _ T ↦ ⟨univ, univ_mem, T, fun _ _ _ ht ↦ ht⟩,
    fun _ S ↦ ⟨univ, univ_mem, S, fun _ _ _ hs ↦ hs⟩⟩

/-- Symmetry of `Flow.HasLocallyBoundedReparam`. -/
theorem HasLocallyBoundedReparam.symm {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : HasLocallyBoundedReparam h φ ψ) : HasLocallyBoundedReparam h.symm ψ φ := by
  rcases hh with ⟨ρ, hmono, hsurj, hflow, hfwd, hbwd⟩
  let e : ∀ x : X, ℝ ≃o ℝ := fun x ↦
    StrictMono.orderIsoOfSurjective (fun t : ℝ ↦ ρ t x) (hmono x) (hsurj x)
  refine ⟨fun s y ↦ (e (h.symm y)).symm s, fun y ↦ (e (h.symm y)).symm.strictMono,
    fun y ↦ (e (h.symm y)).symm.surjective, fun s y ↦ ?_, fun q S ↦ ?_, fun q T ↦ ?_⟩
  · apply h.injective
    rw [h.apply_symm_apply, hflow ((e (h.symm y)).symm s) (h.symm y), h.apply_symm_apply]
    have he : ρ ((e (h.symm y)).symm s) (h.symm y) = s := (e (h.symm y)).apply_symm_apply s
    rw [he]
  · obtain ⟨U, hU, T, hUT⟩ := hbwd (h.symm q) S
    have hnhds : h '' U ∈ 𝓝 q := by
      simpa only [h.apply_symm_apply] using homeomorph_image_mem_nhds h hU
    refine ⟨h '' U, hnhds, T, ?_⟩
    rintro y ⟨x, hxU, rfl⟩ s hs
    dsimp only; rw [h.symm_apply_apply]
    apply hUT x hxU ((e x).symm s)
    have he : ρ ((e x).symm s) x = s := (e x).apply_symm_apply s
    rwa [he]
  · obtain ⟨U, hU, S, hUS⟩ := hfwd (h.symm q) T
    have hnhds : h '' U ∈ 𝓝 q := by
      simpa only [h.apply_symm_apply] using homeomorph_image_mem_nhds h hU
    refine ⟨h '' U, hnhds, S, ?_⟩
    rintro y ⟨x, hxU, rfl⟩ s hs
    dsimp only at hs; rw [h.symm_apply_apply] at hs
    have he : ρ ((e x).symm s) x = s := (e x).apply_symm_apply s
    rw [← he]
    exact hUS x hxU ((e x).symm s) hs

private lemma HasLocallyBoundedReparam.isWandering_mp {h : X ≃ₜ Y} {φ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hh : HasLocallyBoundedReparam h φ ψ) {p : X} (hp : φ.IsWandering p) :
    ψ.IsWandering (h p) := by
  rcases hh with ⟨ρ, _, hsurj, hflow, hbdd, _⟩
  rcases hp with ⟨V, hV, T, _, hdisj⟩
  obtain ⟨U, hU, S, hUS⟩ := hbdd p T
  refine ⟨h '' (V ∩ U), homeomorph_image_mem_nhds h (inter_mem hV hU), max S 1,
    lt_of_lt_of_le one_pos (le_max_right S 1), fun s hs ↦ ?_⟩
  rw [disjoint_left]
  rintro y ⟨z, ⟨x, hxW, rfl⟩, rfl⟩ ⟨w, hwW, hwk⟩
  obtain ⟨t, rfl⟩ := hsurj x s
  have hlt : T < |t| := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge ((hUS x hxW.2 t hle).trans (le_max_left S 1)) hs
  have hφ : φ t x = w := h.injective (by rw [hflow t x, ← hwk])
  exact (disjoint_left.mp (hdisj t hlt)) ⟨x, hxW.1, hφ⟩ hwW.1

/-- A flow equivalence with locally bounded reparametrization preserves wandering points. -/
theorem HasLocallyBoundedReparam.isWandering_iff {h : X ≃ₜ Y} {φ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hh : HasLocallyBoundedReparam h φ ψ) (p : X) :
    φ.IsWandering p ↔ ψ.IsWandering (h p) :=
  ⟨hh.isWandering_mp, fun hq ↦ by
    simpa only [Homeomorph.symm_apply_apply] using hh.symm.isWandering_mp hq⟩

/-- A flow equivalence with locally bounded reparametrization maps $\Omega(\varphi)$ onto
$\Omega(\psi)$. -/
theorem HasLocallyBoundedReparam.image_nonWanderingSet {h : X ≃ₜ Y} {φ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hh : HasLocallyBoundedReparam h φ ψ) :
    h '' φ.nonWanderingSet = ψ.nonWanderingSet := by
  ext y
  simp only [mem_image, mem_nonWanderingSet_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ hwand ↦ hx ((hh.isWandering_iff x).mpr (hxy.symm ▸ hwand)),
    fun hy ↦ ⟨h.symm y, fun hwand ↦ hy ?_, h.apply_symm_apply y⟩⟩
  simpa only [h.apply_symm_apply] using (hh.isWandering_iff (h.symm y)).mp hwand

/-- Any homeomorphic conjugacy `Flow.IsSemiconjugacy h φ ψ` maps $\Omega(\varphi)$ onto
$\Omega(\psi)$. -/
theorem image_nonWanderingSet_of_isSemiconjugacy {h : X ≃ₜ Y} {φ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hconj : IsSemiconjugacy h φ ψ) :
    h '' φ.nonWanderingSet = ψ.nonWanderingSet :=
  (HasLocallyBoundedReparam.of_isSemiconjugacy hconj).image_nonWanderingSet

/-- Two continuous $\mathbb{R}$-flows on $X$ are trajectory equivalent if there exists a
self-homeomorphism $h \colon X \simeq_{\mathrm{t}} X$ with `Flow.IsFlowEquivalence h φ ψ`. -/
def TrajectoryEquivalent (φ ψ : Flow ℝ X) : Prop :=
  ∃ h : X ≃ₜ X, IsFlowEquivalence h φ ψ

lemma trajectoryEquivalent_def (φ ψ : Flow ℝ X) :
    TrajectoryEquivalent φ ψ = ∃ h : X ≃ₜ X, IsFlowEquivalence h φ ψ := rfl

@[simp, grind =]
lemma trajectoryEquivalent_iff {φ ψ : Flow ℝ X} :
    TrajectoryEquivalent φ ψ ↔ ∃ h : X ≃ₜ X, IsFlowEquivalence h φ ψ := Iff.rfl

/-- `Flow.TrajectoryEquivalent` is an equivalence relation on `Flow ℝ X`. -/
theorem equivalence_trajectoryEquivalent :
    Equivalence (TrajectoryEquivalent (X := X)) :=
  ⟨fun φ ↦ ⟨Homeomorph.refl X, IsFlowEquivalence.refl φ⟩,
    fun ⟨h, hh⟩ ↦ ⟨h.symm, hh.symm⟩,
    fun ⟨h, hh⟩ ⟨k, hk⟩ ↦ ⟨h.trans k, hh.trans hk⟩⟩

end FlowEquivalencePreservation

/-! ### Morse flow convergence and Poincaré–Hopf optimality -/

section MorseOptimality

variable {X : Type*} [TopologicalSpace X]

/-- On a compact Hausdorff space, if $\Omega(\varphi) = F$ is finite, then every $x \in X$ lies
in `unstableSet φ p_α ∩ stableSet φ p_ω` for some $p_\alpha, p_\omega \in F$. -/
theorem exists_mem_unstableSet_inter_stableSet_of_nonWanderingSet_eq [CompactSpace X] [T2Space X]
    {φ : Flow ℝ X} {F : Set X} (hΩ : φ.nonWanderingSet = F) (hFfin : F.Finite) (x : X) :
    ∃ p_α ∈ F, ∃ p_ω ∈ F, x ∈ unstableSet φ p_α ∩ stableSet φ p_ω := by
  have hωsub : {y : X | MapClusterPt y atTop (fun t : ℝ ↦ φ t x)} ⊆ F := fun y hy ↦
    hΩ ▸ φ.omegaLimitPt_subset_nonWanderingSet x (mem_omegaLimitPt_iff_mapClusterPt.mpr hy)
  obtain ⟨p_ω, hp_ωF, hp_ωlim⟩ :=
    TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset (a := (0 : ℝ)) isCompact_univ
      (φ.continuous continuous_id continuous_const).continuousOn
      (fun _ _ ↦ mem_univ _) hFfin hωsub
  have hαsub : {y : X | MapClusterPt y atTop (fun t : ℝ ↦ φ.reverse t x)} ⊆ F := by
    intro y hy
    rw [← hΩ, ← φ.nonWanderingSet_reverse]
    exact φ.reverse.omegaLimitPt_subset_nonWanderingSet x
      (mem_omegaLimitPt_iff_mapClusterPt.mpr hy)
  obtain ⟨p_α, hp_αF, hp_αlim⟩ :=
    TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset (a := (0 : ℝ)) isCompact_univ
      (φ.reverse.continuous continuous_id continuous_const).continuousOn
      (fun _ _ ↦ mem_univ _) hFfin hαsub
  refine ⟨p_α, hp_αF, p_ω, hp_ωF, ?_, mem_stableSet.mpr hp_ωlim⟩
  rw [← stableSet_reverse, mem_stableSet]
  exact hp_αlim

/-- If a compact Hausdorff flow has finite $\Omega(\varphi) = S_{\mathrm{src}} \cup S_{\mathrm{snk}}
\cup S_{\mathrm{sad}}$ with $W^s(p) = \{p\}$ on $S_{\mathrm{src}}$, and some $x \notin F$ avoids
all saddle stable sets, then $S_{\mathrm{snk}}$ is nonempty. -/
theorem nonempty_sinks_of_nonWanderingSet_partition [CompactSpace X] [T2Space X]
    {φ : Flow ℝ X} {F S_src S_snk S_sad : Set X}
    (hΩ : φ.nonWanderingSet = F) (hFfin : F.Finite)
    (hpart : F = S_src ∪ S_snk ∪ S_sad)
    (hsrc : ∀ p ∈ S_src, stableSet φ p = {p})
    {x : X} (hxF : x ∉ F) (hxsad : ∀ s ∈ S_sad, x ∉ stableSet φ s) :
    S_snk.Nonempty := by
  obtain ⟨_, _, p, hpF, _, hp_mem⟩ :=
    exists_mem_unstableSet_inter_stableSet_of_nonWanderingSet_eq hΩ hFfin x
  rw [hpart] at hpF
  rcases hpF with (hp_src | hp_snk) | hp_sad
  · have hxp : x = p := mem_singleton_iff.mp ((hsrc p hp_src) ▸ hp_mem)
    exact (hxF (hxp ▸ (hpart ▸ Or.inl (Or.inl hp_src)))).elim
  · exact ⟨p, hp_snk⟩
  · exact (hxsad p hp_sad hp_mem).elim

/-- Under the hypotheses of `Flow.nonempty_sinks_of_nonWanderingSet_partition`,
$1 \le \mathrm{ncard}(S_{\mathrm{snk}})$. -/
theorem one_le_ncard_sinks_of_nonWanderingSet_partition [CompactSpace X] [T2Space X]
    {φ : Flow ℝ X} {F S_src S_snk S_sad : Set X}
    (hΩ : φ.nonWanderingSet = F) (hFfin : F.Finite)
    (hpart : F = S_src ∪ S_snk ∪ S_sad)
    (hsrc : ∀ p ∈ S_src, stableSet φ p = {p})
    {x : X} (hxF : x ∉ F) (hxsad : ∀ s ∈ S_sad, x ∉ stableSet φ s) :
    1 ≤ S_snk.ncard := by
  have hsnk_sub : S_snk ⊆ F := fun p hp ↦ hpart ▸ Or.inl (Or.inr hp)
  have hne := nonempty_sinks_of_nonWanderingSet_partition hΩ hFfin hpart hsrc hxF hxsad
  exact Nat.succ_le_of_lt ((Set.ncard_pos (hFfin.subset hsnk_sub)).mpr hne)

/-- Dual source-existence theorem: under a partition of finite $\Omega(\varphi)$ with
$W^u(p) = \{p\}$ on $S_{\mathrm{snk}}$, any $x \notin F$ avoiding all saddle unstable sets forces
$S_{\mathrm{src}}$ to be nonempty. -/
theorem nonempty_sources_of_nonWanderingSet_partition [CompactSpace X] [T2Space X]
    {φ : Flow ℝ X} {F S_src S_snk S_sad : Set X}
    (hΩ : φ.nonWanderingSet = F) (hFfin : F.Finite)
    (hpart : F = S_src ∪ S_snk ∪ S_sad)
    (hsnk : ∀ p ∈ S_snk, unstableSet φ p = {p})
    {x : X} (hxF : x ∉ F) (hxsad : ∀ s ∈ S_sad, x ∉ unstableSet φ s) :
    S_src.Nonempty := by
  have hpart' : F = S_snk ∪ S_src ∪ S_sad := by rw [hpart, union_comm S_src S_snk]
  exact nonempty_sinks_of_nonWanderingSet_partition (φ := φ.reverse)
    (by simpa only [nonWanderingSet_reverse] using hΩ) hFfin hpart'
    (fun p hp ↦ by simpa only [stableSet_reverse] using hsnk p hp) hxF
    (fun s hs ↦ by simpa only [stableSet_reverse] using hxsad s hs)

/-- Under the hypotheses of `Flow.nonempty_sources_of_nonWanderingSet_partition`,
$1 \le \mathrm{ncard}(S_{\mathrm{src}})$. -/
theorem one_le_ncard_sources_of_nonWanderingSet_partition [CompactSpace X] [T2Space X]
    {φ : Flow ℝ X} {F S_src S_snk S_sad : Set X}
    (hΩ : φ.nonWanderingSet = F) (hFfin : F.Finite)
    (hpart : F = S_src ∪ S_snk ∪ S_sad)
    (hsnk : ∀ p ∈ S_snk, unstableSet φ p = {p})
    {x : X} (hxF : x ∉ F) (hxsad : ∀ s ∈ S_sad, x ∉ unstableSet φ s) :
    1 ≤ S_src.ncard := by
  have hsrc_sub : S_src ⊆ F := fun p hp ↦ hpart ▸ Or.inl (Or.inl hp)
  have hne := nonempty_sources_of_nonWanderingSet_partition hΩ hFfin hpart hsnk hxF hxsad
  exact Nat.succ_le_of_lt ((Set.ncard_pos (hFfin.subset hsrc_sub)).mpr hne)

/-- Poincaré–Hopf identity: if $a + b - k = \chi$, then $a + b + k = 2(a + b) - \chi$. -/
theorem morse_total_eq_two_mul_sub_eulerChar {a b k : ℕ} {χ : ℤ}
    (hph : (a : ℤ) + b - k = χ) :
    (a : ℤ) + b + k = 2 * ((a : ℤ) + b) - χ := by linarith

/-- Poincaré–Hopf lower bound: if $a + b - k = \chi$ with $1 \le a, b$, then
$4 - \chi \le a + b + k$. -/
theorem le_morse_total_of_poincare_hopf {a b k : ℕ} {χ : ℤ}
    (hph : (a : ℤ) + b - k = χ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    4 - χ ≤ (a : ℤ) + b + k := by
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  linarith

/-- **Poincaré–Hopf optimality characterization**: given $a + b - k = \chi$ and $1 \le a, b$,
the minimal total count $4 - \chi$ is attained iff $a = 1 \wedge b = 1$. -/
theorem optimal_morse_count_iff {a b k : ℕ} {χ : ℤ}
    (hph : (a : ℤ) + b - k = χ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℤ) + b + k = 4 - χ ↔ a = 1 ∧ b = 1 := by
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  constructor
  · intro heq
    have ha1 : (a : ℤ) = 1 := by linarith
    have hb1 : (b : ℤ) = 1 := by linarith
    exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
  · rintro ⟨rfl, rfl⟩; push_cast at hph ⊢; linarith

/-- For an optimal Morse flow ($a = b = 1$) with $a + b - k = \chi$, we have $k = 2 - \chi$. -/
theorem saddle_count_of_optimal_morse {a b k : ℕ} {χ : ℤ}
    (hph : (a : ℤ) + b - k = χ) (ha : a = 1) (hb : b = 1) :
    (k : ℤ) = 2 - χ := by
  subst ha; subst hb; push_cast at hph; linarith

/-- On a closed orientable surface of genus $g$ ($\chi = 2 - 2g$), $a = b = 1$ forces $k = 2g$. -/
theorem saddle_count_orientable_of_optimal_morse {a b k g : ℕ} {χ : ℤ}
    (hph : (a : ℤ) + b - k = χ) (hχ : χ = 2 - 2 * (g : ℤ)) (ha : a = 1) (hb : b = 1) :
    k = 2 * g := by
  have hk : (k : ℤ) = 2 - χ := saddle_count_of_optimal_morse hph ha hb
  have hk' : (k : ℤ) = 2 * (g : ℤ) := by linarith
  exact_mod_cast hk'

/-- On a closed non-orientable surface with $h$ crosscaps ($\chi = 2 - h$), $a = b = 1$ forces
$k = h$. -/
theorem saddle_count_nonorientable_of_optimal_morse {a b k h : ℕ} {χ : ℤ}
    (hph : (a : ℤ) + b - k = χ) (hχ : χ = 2 - (h : ℤ)) (ha : a = 1) (hb : b = 1) :
    k = h := by
  have hk : (k : ℤ) = 2 - χ := saddle_count_of_optimal_morse hph ha hb
  have hk' : (k : ℤ) = (h : ℤ) := by linarith
  exact_mod_cast hk'

end MorseOptimality

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- Under `Flow.realAddFlow` on $\mathbb{R}$, every point is wandering, so $\Omega = \emptyset$. -/
theorem nonWanderingSet_realAddFlow :
    realAddFlow.nonWanderingSet = (∅ : Set ℝ) := by
  ext p
  simp only [mem_nonWanderingSet_iff, mem_empty_iff_false, iff_false, not_not]
  refine ⟨Ioo (p - 1) (p + 1), Ioo_mem_nhds (by linarith) (by linarith),
    2, two_pos, fun t ht ↦ ?_⟩
  rw [disjoint_left]
  rintro y ⟨x, hx, rfl⟩ hy
  simp only [realAddFlow_apply, mem_Ioo] at hx hy ⊢
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht; linarith
  · rw [abs_of_neg h0] at ht; linarith

/-- Under `Flow.unitAddCircleRotFlow` on `UnitAddCircle`, every point is periodic. -/
theorem isPeriodicPoint_unitAddCircleRotFlow (y : UnitAddCircle) :
    unitAddCircleRotFlow.IsPeriodicPoint y := by
  refine ⟨fun hstat ↦ ?_, 1, one_pos, by simp [AddCircle.coe_period]⟩
  have hzero : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    have := congrArg (· - y) (hstat (1 / 2))
    simpa only [unitAddCircleRotFlow_apply, add_sub_cancel_right, sub_self] using this
  rw [AddCircle.coe_eq_zero_iff] at hzero
  rcases hzero with ⟨n, hn⟩
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 : ℤ) * n = 1 := by exact_mod_cast (show (2 : ℝ) * (n : ℝ) = 1 by linarith)
  omega

/-- Under `Flow.unitAddCircleRotFlow` on `UnitAddCircle`, $\Omega = \mathrm{univ}$. -/
theorem nonWanderingSet_unitAddCircleRotFlow :
    unitAddCircleRotFlow.nonWanderingSet = (Set.univ : Set UnitAddCircle) :=
  eq_univ_of_forall fun y ↦
    unitAddCircleRotFlow.isPeriodicPoint_mem_nonWanderingSet
      (isPeriodicPoint_unitAddCircleRotFlow y)

/-- Under `Flow.realAddFlow` on $\mathbb{R}$, no point is periodic. -/
theorem not_isPeriodicPoint_realAddFlow (x : ℝ) :
    ¬ realAddFlow.IsPeriodicPoint x := by
  rintro ⟨_, T, hTpos, hTx⟩
  simp only [realAddFlow_apply] at hTx
  linarith

/-- Positive `[Nontrivial]` witness for `Flow.HasLocallyBoundedReparam`. -/
theorem hasLocallyBoundedReparam_refl_realAddFlow :
    HasLocallyBoundedReparam (Homeomorph.refl ℝ) realAddFlow realAddFlow :=
  HasLocallyBoundedReparam.of_isSemiconjugacy
    ((isSemiconjugacy_id_iff_eq realAddFlow realAddFlow).mpr rfl)

/-- Negative `[Nontrivial]` witness for `Flow.HasLocallyBoundedReparam`. -/
theorem not_hasLocallyBoundedReparam_realAddFlow_expScalingFlow :
    ¬ HasLocallyBoundedReparam (Homeomorph.refl ℝ) realAddFlow expScalingFlow :=
  fun h ↦ not_isFlowEquivalence_realAddFlow_expScalingFlow h.isFlowEquivalence

/-- Positive `[Nontrivial]` witness for `Flow.TrajectoryEquivalent`. -/
theorem trajectoryEquivalent_realAddFlow_self :
    TrajectoryEquivalent realAddFlow realAddFlow :=
  equivalence_trajectoryEquivalent.refl realAddFlow

/-- Negative `[Nontrivial]` witness for `Flow.TrajectoryEquivalent`: `Flow.expScalingFlow` on
$\mathbb{R}$ is not trajectory equivalent to its time reversal. -/
theorem not_trajectoryEquivalent_expScalingFlow_reverse :
    ¬ TrajectoryEquivalent expScalingFlow expScalingFlow.reverse := by
  rintro ⟨h, hh⟩
  have hstat0 : expScalingFlow.reverse.IsStationaryPt (h 0) :=
    (hh.isStationaryPt_iff 0).mp isStationaryPt_expScalingFlow_zero
  have hh0 : h 0 = 0 := by
    have h1 : Real.exp (-1 : ℝ) * h 0 = h 0 := by
      simpa only [reverse_apply, expScalingFlow_apply] using hstat0 1
    by_contra hne
    have hexp : Real.exp (-1 : ℝ) = 1 :=
      mul_right_cancel₀ hne (h1.trans (one_mul (h 0)).symm)
    have : (-1 : ℝ) = 0 := Real.exp_injective (hexp.trans Real.exp_zero.symm)
    norm_num at this
  have hstab_rev : h 1 ∈ stableSet expScalingFlow.reverse (h 0) := by
    rw [hh0, mem_stableSet]
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t) * h 1) atTop (𝓝 (0 * h 1)) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (h 1)
    simpa only [reverse_apply, expScalingFlow_apply, zero_mul] using hlim
  have hstab1 : (1 : ℝ) ∈ stableSet expScalingFlow (0 : ℝ) :=
    hh.mem_stableSet_iff.mp hstab_rev
  rw [mem_stableSet] at hstab1
  have hlim1 : Tendsto (fun t : ℝ ↦ Real.exp t) atTop (𝓝 (0 : ℝ)) := by
    simpa only [expScalingFlow_apply, mul_one] using hstab1
  obtain ⟨t, ht0, htlt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hlim1.eventually (gt_mem_nhds one_pos))).exists
  exact not_lt_of_ge (Real.one_le_exp ht0) htlt

end Witnesses

end Flow
