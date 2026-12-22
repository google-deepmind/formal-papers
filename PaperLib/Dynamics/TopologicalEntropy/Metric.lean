module

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct

/-!
# Bowen Dynamical Metrics, Lipschitz Box-Dimension Bounds, and Expansive Entropy

Metric Bowen--Dinaburg topological entropy on pseudometric spaces via Bowen dynamical distances,
Bowen balls, spanning and separated cardinalities, the Lipschitz--Minkowski box-dimension bound,
and Bowen's single-scale entropy realization and periodic-point growth bound for expansive maps.

## Main declarations

- `Dynamics.bowenDist`, `Dynamics.bowenBall`, `Dynamics.bowenClosedBall`,
  `Dynamics.IsMetricSpanning`, `Dynamics.metricSpanMincard`, `Dynamics.IsMetricSeparated`,
  `Dynamics.metricSepMaxcard`, `Dynamics.metricEntourage`: Bowen distances, balls, predicates, and
  cardinalities.
- `Dynamics.metricSpanMincard_eq_coverMincard`, `Dynamics.coverEntropy_eq_sSup_metricSpan`,
  `Dynamics.coverEntropy_eq_sSup_metricSep`, `Dynamics.tendsto_metricSpan_coverEntropy`,
  `Dynamics.tendsto_metricSep_coverEntropy`: Bowen sandwich and metric entropy formulas.
- `Dynamics.coverEntropy_eq_zero_of_dist_le`, `Dynamics.coverEntropy_le_upperBoxDim_mul_log`,
  `Dynamics.coverEntropy_le_dim_mul_log_pi`, `Dynamics.coverEntropy_le_dim_mul_log_euclideanSpace`:
  nonexpansive vanishing and Lipschitz--Minkowski box-dimension bounds.
- `Dynamics.coverEntropy_lt_top_of_compactSpace`,
  `Dynamics.coverEntropy_eq_metricSep_of_isPositivelyExpansiveWith`,
  `Dynamics.coverEntropy_eq_metricSpan_of_isPositivelyExpansiveWith`,
  `Dynamics.expGrowthSup_fixedPoints_le_coverEntropy_of_isPositivelyExpansive`,
  `Dynamics.coverEntropy_eq_metricSep_of_isTwoSidedExpansiveWith`,
  `Dynamics.coverEntropy_eq_metricSpan_of_isTwoSidedExpansiveWith`,
  `Dynamics.expGrowthSup_fixedPoints_le_coverEntropy_of_isTwoSidedExpansive`: expansive entropy.

## References

* A. E. Calderón, E. Villar-Sepúlveda, *Unifying topological entropy notions for piecewise
  continuous maps on the interval*, arXiv:2404.10867 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Bornology UniformSpace ExpGrowth ENNReal
open scoped NNReal ENNReal SetRel Uniformity

section BowenDefs
variable {X : Type*} [PseudoMetricSpace X]

/-- Bowen dynamical distance of order `n`: `0` at `0`, max iterate distance for `n ≥ 1`. -/
def bowenDist (T : X → X) : ℕ → X → X → ℝ
  | 0, _, _ => 0
  | n + 1, x, y => (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty fun k ↦
      dist (T^[(k : ℕ)] x) (T^[(k : ℕ)] y)

/-- Definitional unfolding of `bowenDist`. -/
lemma bowenDist_def (T : X → X) (n : ℕ) (x y : X) : bowenDist T n x y = match n with
  | 0 => 0
  | m + 1 => (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
      dist (T^[(k : ℕ)] x) (T^[(k : ℕ)] y) := by cases n <;> rfl

/-- At horizon `0`, the Bowen dynamical distance is `0`. -/
@[simp, grind =] lemma bowenDist_zero (T : X → X) (x y : X) : bowenDist T 0 x y = 0 := rfl

/-- At horizon `n + 1`, the Bowen dynamical distance is the maximum iterate distance on `0..n`. -/
@[simp, grind =] lemma bowenDist_succ (T : X → X) (n : ℕ) (x y : X) :
    bowenDist T (n + 1) x y = (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty
      fun k ↦ dist (T^[(k : ℕ)] x) (T^[(k : ℕ)] y) := rfl

/-- At horizon `1`, the Bowen dynamical distance equals `dist x y`. -/
lemma bowenDist_one (T : X → X) (x y : X) : bowenDist T 1 x y = dist x y := by simp

private lemma dist_iterate_le_bowenDist {T : X → X} {n k : ℕ} (hk : k < n) (x y : X) :
    dist (T^[k] x) (T^[k] y) ≤ bowenDist T n x y := by
  cases n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m =>
    exact Finset.le_sup' (fun j : Fin (m + 1) ↦ dist (T^[(j : ℕ)] x) (T^[(j : ℕ)] y))
      (Finset.mem_univ ⟨k, hk⟩)

private lemma bowenDist_le_iff {T : X → X} {n : ℕ} (hn : 1 ≤ n) {x y : X} {r : ℝ} :
    bowenDist T n x y ≤ r ↔ ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ r := by
  cases n with
  | zero => omega
  | succ m => rw [bowenDist_succ, Finset.sup'_le_iff]
              exact ⟨fun h k hk ↦ h ⟨k, hk⟩ (Finset.mem_univ _), fun h j _ ↦ h j.val j.isLt⟩

private lemma bowenDist_lt_iff {T : X → X} {n : ℕ} (hn : 1 ≤ n) {x y : X} {r : ℝ} :
    bowenDist T n x y < r ↔ ∀ k < n, dist (T^[k] x) (T^[k] y) < r := by
  cases n with
  | zero => omega
  | succ m => rw [bowenDist_succ, Finset.sup'_lt_iff]
              exact ⟨fun h k hk ↦ h ⟨k, hk⟩ (Finset.mem_univ _), fun h j _ ↦ h j.val j.isLt⟩

/-- Open metric entourage `{(x, y) : X × X | dist x y < ε}` of radius `ε : ℝ`. -/
def metricEntourage (ε : ℝ) : SetRel X X := {p : X × X | dist p.1 p.2 < ε}

/-- Definitional unfolding of `metricEntourage`. -/
lemma metricEntourage_def (ε : ℝ) :
    (metricEntourage ε : SetRel X X) = {p : X × X | dist p.1 p.2 < ε} := rfl

/-- Membership characterization for `metricEntourage ε`. -/
@[simp, grind =] lemma mem_metricEntourage_iff {ε : ℝ} {p : X × X} :
    p ∈ metricEntourage ε ↔ dist p.1 p.2 < ε := Iff.rfl

/-- Symmetry of the open metric entourage `metricEntourage ε`. -/
instance instIsSymmMetricEntourage (ε : ℝ) : (metricEntourage (X := X) ε).IsSymm where
  symm _ _ h := by rwa [mem_metricEntourage_iff, dist_comm]

private lemma metricEntourage_mem_uniformity {ε : ℝ} (hε : 0 < ε) :
    metricEntourage (X := X) ε ∈ 𝓤 X := Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun {_ _} h ↦ h⟩

private lemma metricEntourage_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    metricEntourage (X := X) ε₁ ⊆ metricEntourage ε₂ := fun _ hp ↦ lt_of_lt_of_le hp h

/-- Open Bowen dynamical ball `{y | ∀ k < n, dist (T^[k] y) (T^[k] x) < ε}`. -/
def bowenBall (T : X → X) (n : ℕ) (x : X) (ε : ℝ) : Set X :=
  {y : X | ∀ k < n, dist (T^[k] y) (T^[k] x) < ε}

/-- Definitional unfolding of `bowenBall`. -/
lemma bowenBall_def (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    bowenBall T n x ε = {y : X | ∀ k < n, dist (T^[k] y) (T^[k] x) < ε} := rfl

/-- Membership characterization for `bowenBall T n x ε`. -/
@[simp, grind =] lemma mem_bowenBall_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} :
    y ∈ bowenBall T n x ε ↔ ∀ k < n, dist (T^[k] y) (T^[k] x) < ε := Iff.rfl

/-- At horizon `0`, every open Bowen dynamical ball equals `Set.univ`. -/
@[simp] lemma bowenBall_zero (T : X → X) (x : X) (ε : ℝ) : bowenBall T 0 x ε = Set.univ := by
  ext; simp

/-- For `1 ≤ n`, `y ∈ bowenBall T n x ε` if and only if `bowenDist T n y x < ε`. -/
theorem mem_bowenBall_iff_bowenDist_lt {T : X → X} {n : ℕ} (hn : 1 ≤ n) {x y : X} {ε : ℝ} :
    y ∈ bowenBall T n x ε ↔ bowenDist T n y x < ε := (bowenDist_lt_iff hn).symm

/-- Open Bowen balls coincide with `Dynamics.dynEntourage` balls of `{p | dist p.1 p.2 < ε}`. -/
theorem bowenBall_eq_dynEntourage_ball (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    bowenBall T n x ε = (dynEntourage T {p : X × X | dist p.1 p.2 < ε} n).ball x := by
  ext y; simp [SetRel.mem_ball, mem_dynEntourage]

/-- Closed Bowen dynamical ball `{y | bowenDist T n y x ≤ ε}`. -/
def bowenClosedBall (T : X → X) (n : ℕ) (x : X) (ε : ℝ) : Set X := {y : X | bowenDist T n y x ≤ ε}

/-- Definitional unfolding of `bowenClosedBall`. -/
lemma bowenClosedBall_def (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    bowenClosedBall T n x ε = {y : X | bowenDist T n y x ≤ ε} := rfl

/-- Membership characterization for `bowenClosedBall T n x ε`. -/
@[simp, grind =] lemma mem_bowenClosedBall_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} :
    y ∈ bowenClosedBall T n x ε ↔ bowenDist T n y x ≤ ε := Iff.rfl

/-- External `(n, ε)`-spanning predicate: every `y ∈ F` lies in `bowenBall T n x ε` for `x ∈ s`. -/
def IsMetricSpanning (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) : Prop :=
  ∀ y ∈ F, ∃ x ∈ s, y ∈ bowenBall T n x ε

/-- Definitional unfolding of `IsMetricSpanning`. -/
lemma isMetricSpanning_def (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) :
    IsMetricSpanning T F n ε s = (∀ y ∈ F, ∃ x ∈ s, y ∈ bowenBall T n x ε) := rfl

/-- Characterization of external `(n, ε)`-spanning sets. -/
@[simp, grind =] lemma isMetricSpanning_iff {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ} {s : Set X} :
    IsMetricSpanning T F n ε s ↔ ∀ y ∈ F, ∃ x ∈ s, y ∈ bowenBall T n x ε := Iff.rfl

private lemma isMetricSpanning_iff_isDynCoverOf {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ}
    {s : Set X} : IsMetricSpanning T F n ε s ↔ IsDynCoverOf T F (metricEntourage ε) n s := by
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [bowenBall_eq_dynEntourage_ball, metricEntourage_def]; rfl

/-- Minimal cardinality in `ℕ∞` of a finite external `(n, ε)`-spanning set for `F` in `X`. -/
noncomputable def metricSpanMincard (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (s : Finset X) (_ : IsMetricSpanning T F n ε s), (s.card : ℕ∞)

/-- Definitional unfolding of `metricSpanMincard`. -/
lemma metricSpanMincard_def (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) : metricSpanMincard T F n ε =
    ⨅ (s : Finset X) (_ : IsMetricSpanning T F n ε s), (s.card : ℕ∞) := rfl

private lemma IsMetricSpanning.metricSpanMincard_le_card {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ}
    {s : Finset X} (h : IsMetricSpanning T F n ε s) : metricSpanMincard T F n ε ≤ s.card :=
  iInf₂_le s h

/-- `(n, ε)`-separated predicate: `s ⊆ F` and distinct points separate by `≥ ε` before `n`. -/
def IsMetricSeparated (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) : Prop :=
  s ⊆ F ∧ s.Pairwise fun x y ↦ ∃ k < n, ε ≤ dist (T^[k] x) (T^[k] y)

/-- Definitional unfolding of `IsMetricSeparated`. -/
lemma isMetricSeparated_def (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) :
    IsMetricSeparated T F n ε s =
      (s ⊆ F ∧ s.Pairwise fun x y ↦ ∃ k < n, ε ≤ dist (T^[k] x) (T^[k] y)) := rfl

/-- Characterization of `(n, ε)`-separated subsets of `F`. -/
@[simp, grind =] lemma isMetricSeparated_iff {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ} {s : Set X} :
    IsMetricSeparated T F n ε s ↔
      s ⊆ F ∧ s.Pairwise fun x y ↦ ∃ k < n, ε ≤ dist (T^[k] x) (T^[k] y) := Iff.rfl

/-- For `1 ≤ n`, `(n, ε)`-separation is equivalent to pairwise `ε ≤ bowenDist T n x y`. -/
theorem isMetricSeparated_iff_bowenDist {T : X → X} {F : Set X} {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    {s : Set X} :
    IsMetricSeparated T F n ε s ↔ s ⊆ F ∧ s.Pairwise fun x y ↦ ε ≤ bowenDist T n x y := by
  have hle : ∀ x y : X, (∃ k < n, ε ≤ dist (T^[k] x) (T^[k] y)) ↔ ε ≤ bowenDist T n x y :=
    fun x y ↦ by rw [← not_iff_not]; push Not; exact (bowenDist_lt_iff hn).symm
  exact and_congr_right' ⟨fun h x hx y hy hne ↦ (hle x y).mp (h hx hy hne),
    fun h x hx y hy hne ↦ (hle x y).mpr (h hx hy hne)⟩

/-- At horizon `n = 0`, every finite `(0, ε)`-separated set has cardinality at most `1`. -/
theorem card_le_one_of_isMetricSeparated_zero {T : X → X} {F : Set X} {ε : ℝ} {s : Finset X}
    (hs : IsMetricSeparated T F 0 ε s) : s.card ≤ 1 := Finset.card_le_one.mpr fun _ hx _ hy ↦ by
  by_contra hne; obtain ⟨k, hk, _⟩ := hs.2 hx hy hne; exact Nat.not_lt_zero k hk

/-- Maximal cardinality in `ℕ∞` of a finite `(n, ε)`-separated subset of `F`. -/
noncomputable def metricSepMaxcard (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (s : Finset X) (_ : IsMetricSeparated T F n ε s), (s.card : ℕ∞)

/-- Definitional unfolding of `metricSepMaxcard`. -/
lemma metricSepMaxcard_def (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) : metricSepMaxcard T F n ε =
    ⨆ (s : Finset X) (_ : IsMetricSeparated T F n ε s), (s.card : ℕ∞) := rfl

private lemma IsMetricSeparated.card_le_metricSepMaxcard {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ}
    {s : Finset X} (h : IsMetricSeparated T F n ε s) : (s.card : ℕ∞) ≤ metricSepMaxcard T F n ε :=
  le_iSup₂ (f := fun (s : Finset X) (_ : IsMetricSeparated T F n ε s) ↦ (s.card : ℕ∞)) s h

private lemma metricSepMaxcard_monotone_time (T : X → X) (F : Set X) (ε : ℝ) :
    Monotone fun n : ℕ ↦ metricSepMaxcard T F n ε := fun _ _ hmn ↦ biSup_mono fun _ hs ↦
  ⟨hs.1, fun _ hx _ hy hne ↦
    let ⟨k, hk, hdist⟩ := hs.2 hx hy hne; ⟨k, lt_of_lt_of_le hk hmn, hdist⟩⟩

private lemma metricSepMaxcard_antitone (T : X → X) (F : Set X) (n : ℕ) :
    Antitone fun ε : ℝ ↦ metricSepMaxcard T F n ε := fun _ _ hε ↦ biSup_mono fun _ hs ↦
  ⟨hs.1, fun _ hx _ hy hne ↦ let ⟨k, hk, hdist⟩ := hs.2 hx hy hne; ⟨k, hk, hε.trans hdist⟩⟩
end BowenDefs
section NontrivialWitnesses
variable {X : Type*} [MetricSpace X] [Nontrivial X]

/-- Positive and negative witnesses for `Dynamics.IsMetricSpanning` on nontrivial metric spaces. -/
theorem exists_isMetricSpanning_and_not_isMetricSpanning (T : X → X) :
    ∃ (ε : ℝ) (s₁ s₂ : Set X), 0 < ε ∧
      IsMetricSpanning T Set.univ 1 ε s₁ ∧ ¬ IsMetricSpanning T Set.univ 1 ε s₂ := by
  obtain ⟨x, y, hne⟩ := exists_pair_ne X; have hd : 0 < dist x y := dist_pos.mpr hne
  refine ⟨dist x y / 2, Set.univ, {x}, half_pos hd, fun z _ ↦ ⟨z, trivial, fun k hk ↦ ?_⟩, ?_⟩
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; simp [half_pos hd]
  · intro hspan; obtain ⟨z, hz, hyz⟩ := hspan y trivial
    linarith [show dist x y < dist x y / 2 by
      simpa [Set.mem_singleton_iff.mp hz, dist_comm] using hyz 0 zero_lt_one]

/-- Positive and negative witnesses for `Dynamics.IsMetricSeparated` on nontrivial metric spaces. -/
theorem exists_isMetricSeparated_and_not_isMetricSeparated (T : X → X) :
    ∃ (ε₁ ε₂ : ℝ) (s : Set X), 0 < ε₁ ∧ 0 < ε₂ ∧
      IsMetricSeparated T Set.univ 1 ε₁ s ∧ ¬ IsMetricSeparated T Set.univ 1 ε₂ s := by
  obtain ⟨x, y, hne⟩ := exists_pair_ne X; have hd : 0 < dist x y := dist_pos.mpr hne
  refine ⟨dist x y, 2 * dist x y, {x, y}, hd, by positivity, ?_, fun hsep ↦ ?_⟩
  · refine ⟨Set.subset_univ _, fun a ha b hb hab ↦ ⟨0, zero_lt_one, ?_⟩⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · simp
    · simp [dist_comm]
    · exact absurd rfl hab
  · obtain ⟨k, hk, hge⟩ := hsep.2 (Or.inl rfl) (Or.inr rfl) hne
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; simp at hge; linarith
end NontrivialWitnesses
section BowenEquiv
variable {X : Type*} [PseudoMetricSpace X]

/-- Self-distance under `Dynamics.bowenDist` vanishes at every horizon `n`. -/
@[simp, grind =]
theorem bowenDist_self (T : X → X) (n : ℕ) (x : X) : bowenDist T n x x = 0 := by cases n <;> simp

/-- Symmetry of `Dynamics.bowenDist` at every horizon `n`. -/
theorem bowenDist_comm (T : X → X) (n : ℕ) (x y : X) : bowenDist T n x y = bowenDist T n y x := by
  cases n with
  | zero => rfl
  | succ m => simp only [bowenDist_succ]; congr 1 with k; exact dist_comm _ _

/-- Nonnegativity of `Dynamics.bowenDist` at every horizon `n`. -/
theorem bowenDist_nonneg (T : X → X) (n : ℕ) (x y : X) : 0 ≤ bowenDist T n x y := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact dist_nonneg.trans (dist_iterate_le_bowenDist (Nat.zero_lt_succ m) x y)

/-- Triangle inequality for `Dynamics.bowenDist` at every horizon `n`. -/
theorem bowenDist_triangle (T : X → X) (n : ℕ) (x y z : X) :
    bowenDist T n x z ≤ bowenDist T n x y + bowenDist T n y z := by
  cases n with
  | zero => simp
  | succ m =>
    exact (bowenDist_le_iff (Nat.succ_pos m)).mpr fun k hk ↦
      (dist_triangle (T^[k] x) (T^[k] y) (T^[k] z)).trans
        (add_le_add (dist_iterate_le_bowenDist hk x y) (dist_iterate_le_bowenDist hk y z))

/-- Monotonicity of `n ↦ bowenDist T n x y` in the time horizon `n`. -/
theorem bowenDist_monotone_time (T : X → X) (x y : X) : Monotone fun n : ℕ ↦ bowenDist T n x y :=
  fun m n hmn ↦ by
    cases m with
    | zero => simpa using bowenDist_nonneg T n x y
    | succ m' =>
      exact (bowenDist_le_iff (Nat.succ_pos m')).mpr fun k hk ↦
        dist_iterate_le_bowenDist (lt_of_lt_of_le hk hmn) x y

/-- Exact equality between `Dynamics.metricSpanMincard` and `Dynamics.coverMincard`. -/
theorem metricSpanMincard_eq_coverMincard (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) :
    metricSpanMincard T F n ε = coverMincard T F (metricEntourage ε) n := by
  simp only [metricSpanMincard_def, coverMincard, isMetricSpanning_iff_isDynCoverOf]

private lemma metricSpanMincard_antitone (T : X → X) (F : Set X) (n : ℕ) :
    Antitone fun ε : ℝ ↦ metricSpanMincard T F n ε := fun _ _ hε ↦ by
  dsimp only; rw [metricSpanMincard_eq_coverMincard, metricSpanMincard_eq_coverMincard]
  exact coverMincard_antitone T F n (metricEntourage_mono hε)

/-- Every `(U_ε, n)`-dynamical net is `(n, ε)`-separated for `0 < ε`. -/
theorem netMaxcard_le_metricSepMaxcard (T : X → X) (F : Set X) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    netMaxcard T F (metricEntourage ε) n ≤ metricSepMaxcard T F n ε := by
  refine iSup₂_le fun s hs ↦
    IsMetricSeparated.card_le_metricSepMaxcard ⟨hs.1, fun x hx y hy hne ↦ ?_⟩
  by_contra! hlt
  have hmem_x : x ∈ (dynEntourage T (metricEntourage ε) n).inv.ball x := by
    have : (metricEntourage (X := X) ε).IsRefl := ⟨fun _ ↦ by simp [hε]⟩
    exact SetRel.rfl (dynEntourage T (metricEntourage ε) n)
  have hmem_y : x ∈ (dynEntourage T (metricEntourage ε) n).inv.ball y := by
    simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_metricEntourage_iff]
    exact fun k hk ↦ by rw [dist_comm]; exact hlt k hk
  exact Set.disjoint_left.mp (hs.2 hx hy hne) hmem_x hmem_y

/-- Every `(n, ε)`-separated set is a `(U_{ε/2}, n)`-dynamical net for `0 < ε`. -/
theorem metricSepMaxcard_le_netMaxcard_half (T : X → X) (F : Set X) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    metricSepMaxcard T F n ε ≤ netMaxcard T F (metricEntourage (ε / 2)) n := by
  refine iSup₂_le fun s hs ↦ IsDynNetIn.card_le_netMaxcard
    ⟨hs.1, fun x hx y hy hne ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  obtain ⟨k, hk, hge⟩ := hs.2 hx hy hne
  simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_metricEntourage_iff] at hzx hzy
  have hpos : 0 < dist (T^[k] x) (T^[k] y) := hε.trans_le hge
  linarith [hpos, dist_triangle_right (T^[k] x) (T^[k] y) (T^[k] z), hzx k hk, hzy k hk]

/-- Spanning-separated inequality `r_n(T, F, ε) ≤ s_n(T, F, ε)` for `0 < ε`. -/
theorem metricSpanMincard_le_metricSepMaxcard (T : X → X) (F : Set X) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) : metricSpanMincard T F n ε ≤ metricSepMaxcard T F n ε := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp [metricSpanMincard_eq_coverMincard]
  rcases n.eq_zero_or_pos with rfl | _
  · rw [metricSpanMincard_eq_coverMincard, coverMincard_zero T hF]; obtain ⟨x, hx⟩ := hF
    have hsep : IsMetricSeparated T F 0 ε ({x} : Finset X) := by
      rw [Finset.coe_singleton]; exact ⟨Set.singleton_subset_iff.mpr hx, Set.pairwise_singleton x _⟩
    simpa using hsep.card_le_metricSepMaxcard
  · rcases eq_top_or_lt_top (metricSepMaxcard T F n ε) with htop | hfin
    · exact htop ▸ le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
      have h_bdda : BddAbove (Finset.card '' {s : Finset X | IsMetricSeparated T F n ε s}) :=
        ⟨k, fun _ ⟨s, hs, hcard⟩ ↦ by
          rw [← hcard, ← ENat.natCast_le_natCast, hk]; exact hs.card_le_metricSepMaxcard⟩
      have h_nemp : (Finset.card '' {s : Finset X | IsMetricSeparated T F n ε s}).Nonempty :=
        ⟨0, ∅, by simp [IsMetricSeparated], Finset.card_empty⟩
      obtain ⟨s, hs, hs_max⟩ := Nat.sSup_mem h_nemp h_bdda
      have hs_span : IsMetricSpanning T F n ε s := fun y hy ↦ by
        by_contra! hfar
        have hy_not_mem : y ∉ s := fun hys ↦ by
          have hnot := hfar y hys; rw [mem_bowenBall_iff] at hnot; push Not at hnot
          obtain ⟨_, _, hge⟩ := hnot; rw [dist_self] at hge; exact hge.not_gt hε
        have hins : IsMetricSeparated T F n ε (insert y s : Finset X) := by
          rw [Finset.coe_insert]; refine ⟨Set.insert_subset hy hs.1, fun a ha b hb hab ↦ ?_⟩
          rcases Set.mem_insert_iff.mp ha with rfl | has <;>
            rcases Set.mem_insert_iff.mp hb with rfl | hbs
          · exact absurd rfl hab
          · have hnot := hfar b hbs; rw [mem_bowenBall_iff] at hnot; push Not at hnot; exact hnot
          · have hnot := hfar a has; rw [mem_bowenBall_iff] at hnot; push Not at hnot
            obtain ⟨j, hj, hge⟩ := hnot; exact ⟨j, hj, by rwa [dist_comm]⟩
          · exact hs.2 has hbs hab
        have hle_sup := le_csSup h_bdda ⟨insert y s, hins, rfl⟩
        rw [← hs_max, Finset.card_insert_of_notMem hy_not_mem] at hle_sup; omega
      exact hs_span.metricSpanMincard_le_card.trans hs.card_le_metricSepMaxcard

/-- Separated-spanning inequality `s_n(T, F, ε) ≤ r_n(T, F, ε / 2)` for `0 < ε`. -/
theorem metricSepMaxcard_le_metricSpanMincard_half (T : X → X) (F : Set X) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) : metricSepMaxcard T F n ε ≤ metricSpanMincard T F n (ε / 2) := by
  rw [metricSpanMincard_eq_coverMincard]
  exact (metricSepMaxcard_le_netMaxcard_half T F n hε).trans (netMaxcard_le_coverMincard T F n)

/-- Supremum formula for `coverEntropy T F` via `Dynamics.metricSpanMincard`. -/
theorem coverEntropy_eq_sSup_metricSpan (T : X → X) (F : Set X) : coverEntropy T F =
    sSup ((fun ε : ℝ ↦ expGrowthSup fun n ↦ (metricSpanMincard T F n ε : ℝ≥0∞)) '' Set.Ioi 0) := by
  rw [sSup_image, coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist T F]
  exact biSup_congr fun _ _ ↦ by
    simp only [coverEntropyEntourage, metricSpanMincard_eq_coverMincard, metricEntourage_def]

/-- Supremum formula for `coverEntropyInf T F` via `Dynamics.metricSpanMincard`. -/
theorem coverEntropyInf_eq_sSup_metricSpan (T : X → X) (F : Set X) : coverEntropyInf T F =
    sSup ((fun ε : ℝ ↦ expGrowthInf fun n ↦ (metricSpanMincard T F n ε : ℝ≥0∞)) '' Set.Ioi 0) := by
  rw [sSup_image, coverEntropyInf_eq_iSup_basis Metric.uniformity_basis_dist T F]
  exact biSup_congr fun _ _ ↦ by
    simp only [coverEntropyInfEntourage, metricSpanMincard_eq_coverMincard, metricEntourage_def]

/-- Supremum formula for `coverEntropy T F` via `Dynamics.metricSepMaxcard`. -/
theorem coverEntropy_eq_sSup_metricSep (T : X → X) (F : Set X) : coverEntropy T F =
    sSup ((fun ε : ℝ ↦ expGrowthSup fun n ↦ (metricSepMaxcard T F n ε : ℝ≥0∞)) '' Set.Ioi 0) := by
  rw [coverEntropy_eq_sSup_metricSpan, sSup_image, sSup_image]
  exact le_antisymm
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε <| expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSpanMincard_le_metricSepMaxcard T F n hε))
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le (ε / 2) (half_pos hε) <| expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSepMaxcard_le_metricSpanMincard_half T F n hε))

/-- Supremum formula for `coverEntropyInf T F` via `Dynamics.metricSepMaxcard`. -/
theorem coverEntropyInf_eq_sSup_metricSep (T : X → X) (F : Set X) : coverEntropyInf T F =
    sSup ((fun ε : ℝ ↦ expGrowthInf fun n ↦ (metricSepMaxcard T F n ε : ℝ≥0∞)) '' Set.Ioi 0) := by
  rw [coverEntropyInf_eq_sSup_metricSpan, sSup_image, sSup_image]
  exact le_antisymm
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε <| expGrowthInf_monotone fun n ↦
      ENat.toENNReal_mono (metricSpanMincard_le_metricSepMaxcard T F n hε))
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le (ε / 2) (half_pos hε) <| expGrowthInf_monotone fun n ↦
      ENat.toENNReal_mono (metricSepMaxcard_le_metricSpanMincard_half T F n hε))

/-- Right-hand limit `lim_{ε → 0⁺} expGrowthSup (n ↦ r_n(T, F, ε)) = coverEntropy T F`. -/
theorem tendsto_metricSpan_coverEntropy (T : X → X) (F : Set X) :
    Tendsto (fun ε : ℝ ↦ expGrowthSup fun n ↦ (metricSpanMincard T F n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (coverEntropy T F)) :=
  coverEntropy_eq_sSup_metricSpan T F ▸ AntitoneOn.tendsto_nhdsGT
    (fun _ _ _ _ hε ↦ expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSpanMincard_antitone T F n hε)) (OrderTop.bddAbove _)

/-- Right-hand limit `lim_{ε → 0⁺} expGrowthInf (n ↦ r_n(T, F, ε)) = coverEntropyInf T F`. -/
theorem tendsto_metricSpan_coverEntropyInf (T : X → X) (F : Set X) :
    Tendsto (fun ε : ℝ ↦ expGrowthInf fun n ↦ (metricSpanMincard T F n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (coverEntropyInf T F)) :=
  coverEntropyInf_eq_sSup_metricSpan T F ▸ AntitoneOn.tendsto_nhdsGT
    (fun _ _ _ _ hε ↦ expGrowthInf_monotone fun n ↦
      ENat.toENNReal_mono (metricSpanMincard_antitone T F n hε)) (OrderTop.bddAbove _)

/-- Right-hand limit `lim_{ε → 0⁺} expGrowthSup (n ↦ s_n(T, F, ε)) = coverEntropy T F`. -/
theorem tendsto_metricSep_coverEntropy (T : X → X) (F : Set X) :
    Tendsto (fun ε : ℝ ↦ expGrowthSup fun n ↦ (metricSepMaxcard T F n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (coverEntropy T F)) :=
  coverEntropy_eq_sSup_metricSep T F ▸ AntitoneOn.tendsto_nhdsGT
    (fun _ _ _ _ hε ↦ expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSepMaxcard_antitone T F n hε)) (OrderTop.bddAbove _)

/-- Right-hand limit `lim_{ε → 0⁺} expGrowthInf (n ↦ s_n(T, F, ε)) = coverEntropyInf T F`. -/
theorem tendsto_metricSep_coverEntropyInf (T : X → X) (F : Set X) :
    Tendsto (fun ε : ℝ ↦ expGrowthInf fun n ↦ (metricSepMaxcard T F n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (coverEntropyInf T F)) :=
  coverEntropyInf_eq_sSup_metricSep T F ▸ AntitoneOn.tendsto_nhdsGT
    (fun _ _ _ _ hε ↦ expGrowthInf_monotone fun n ↦
      ENat.toENNReal_mono (metricSepMaxcard_antitone T F n hε)) (OrderTop.bddAbove _)
end BowenEquiv

section LipschitzBoxDim
variable {X : Type*} [PseudoMetricSpace X]
private lemma dist_iterate_le_of_dist_le {T : X → X} {G : Set X} (hG : MapsTo T G G)
    (hnonexp : ∀ x ∈ G, ∀ y ∈ G, dist (T x) (T y) ≤ dist x y) :
    ∀ k : ℕ, ∀ x ∈ G, ∀ y ∈ G, dist (T^[k] x) (T^[k] y) ≤ dist x y
  | 0, _, _, _, _ => le_rfl
  | k + 1, x, hx, y, hy => (hnonexp _ (hG.iterate k hx) _ (hG.iterate k hy)).trans
      (dist_iterate_le_of_dist_le hG hnonexp k x hx y hy) |> fun h ↦ by
        simpa only [Function.iterate_succ_apply'] using h

private lemma dist_iterate_le_pow_mul_of_lipschitzOnWith {T : X → X} {G : Set X} {L : ℝ≥0}
    (hG : MapsTo T G G) (hlip : LipschitzOnWith L T G) :
    ∀ k : ℕ, ∀ x ∈ G, ∀ y ∈ G, dist (T^[k] x) (T^[k] y) ≤ (L : ℝ) ^ k * dist x y
  | 0, _, _, _, _ => by simp
  | k + 1, x, hx, y, hy => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hlip.dist_le_mul _ (hG.iterate k hx) _ (hG.iterate k hy)).trans
        (mul_le_mul_of_nonneg_left
          (dist_iterate_le_pow_mul_of_lipschitzOnWith hG hlip k x hx y hy) L.coe_nonneg)

/-- Distance-nonincreasing maps on `T`-invariant `G ⊇ F` have `coverEntropy T F = 0`. -/
theorem coverEntropy_eq_zero_of_dist_le {T : X → X} {F G : Set X} (hF_ne : F.Nonempty)
    (hF_tb : TotallyBounded F) (hFG : F ⊆ G) (hG : MapsTo T G G)
    (hnonexp : ∀ x ∈ G, ∀ y ∈ G, dist (T x) (T y) ≤ dist x y) : coverEntropy T F = 0 := by
  classical
  refine le_antisymm ?_ (coverEntropy_nonneg T hF_ne)
  rw [coverEntropy_eq_sSup_metricSpan, sSup_image]; refine iSup₂_le fun ε hε ↦ ?_
  rcases Metric.totallyBounded_iff.mp hF_tb (ε / 2) (half_pos hε) with ⟨t, htf, hcov⟩
  let u : Finset X := htf.toFinset.filter fun z ↦ (Metric.ball z (ε / 2) ∩ F).Nonempty
  have hpt : ∀ z ∈ u, (Metric.ball z (ε / 2) ∩ F).Nonempty := fun _ hz ↦ (Finset.mem_filter.mp hz).2
  let s : Finset X := u.attach.image fun z ↦ (hpt z.val z.property).some
  have hspan : ∀ n : ℕ, IsMetricSpanning T F n ε s := fun _ y hy ↦ by
    rcases Set.mem_iUnion₂.mp (hcov hy) with ⟨z, hzt, hyz⟩
    have hzu : z ∈ u := Finset.mem_filter.mpr ⟨htf.mem_toFinset.mpr hzt, ⟨y, hyz, hy⟩⟩
    refine ⟨(hpt z hzu).some, Finset.mem_image.mpr ⟨⟨z, hzu⟩, Finset.mem_attach _ _, rfl⟩,
      fun k _ ↦ (dist_iterate_le_of_dist_le hG hnonexp k y (hFG hy) _
        (hFG (hpt z hzu).some_mem.2)).trans_lt ?_⟩
    linarith [dist_triangle_right y (hpt z hzu).some z, Metric.mem_ball.mp hyz,
      Metric.mem_ball.mp (hpt z hzu).some_mem.1]
  have hle : ∀ n : ℕ, (metricSpanMincard T F n ε : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) * 1 := fun n ↦ by
    rw [mul_one]; exact_mod_cast (hspan n).metricSpanMincard_le_card
  exact (expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top s.card)
    (Eventually.of_forall hle)).trans_eq (expGrowthSup_const one_ne_zero ENNReal.one_ne_top)

/-- Distance-nonincreasing maps on `T`-invariant `G ⊇ F` have `coverEntropyInf T F = 0`. -/
theorem coverEntropyInf_eq_zero_of_dist_le {T : X → X} {F G : Set X} (hF_ne : F.Nonempty)
    (hF_tb : TotallyBounded F) (hFG : F ⊆ G) (hG : MapsTo T G G)
    (hnonexp : ∀ x ∈ G, ∀ y ∈ G, dist (T x) (T y) ≤ dist x y) : coverEntropyInf T F = 0 :=
  le_antisymm ((coverEntropyInf_le_coverEntropy T F).trans_eq
    (coverEntropy_eq_zero_of_dist_le hF_ne hF_tb hFG hG hnonexp)) (coverEntropyInf_nonneg T hF_ne)

/-- `1`-Lipschitz maps on `T`-invariant `G ⊇ F` have `coverEntropy T F = 0`. -/
theorem coverEntropy_eq_zero_of_lipschitzOnWith_one {T : X → X} {F G : Set X} (hF_ne : F.Nonempty)
    (hF_tb : TotallyBounded F) (hFG : F ⊆ G) (hG : MapsTo T G G) (hlip : LipschitzOnWith 1 T G) :
    coverEntropy T F = 0 := coverEntropy_eq_zero_of_dist_le hF_ne hF_tb hFG hG fun x hx y hy ↦ by
  simpa using hlip.dist_le_mul x hx y hy

/-- `1`-Lipschitz maps on `T`-invariant `G ⊇ F` have `coverEntropyInf T F = 0`. -/
theorem coverEntropyInf_eq_zero_of_lipschitzOnWith_one {T : X → X} {F G : Set X}
    (hF_ne : F.Nonempty) (hF_tb : TotallyBounded F) (hFG : F ⊆ G) (hG : MapsTo T G G)
    (hlip : LipschitzOnWith 1 T G) : coverEntropyInf T F = 0 :=
  coverEntropyInf_eq_zero_of_dist_le hF_ne hF_tb hFG hG fun x hx y hy ↦ by
    simpa using hlip.dist_le_mul x hx y hy

/-- Every isometry has zero topological entropy on any nonempty totally bounded subset `F ⊆ X`. -/
theorem coverEntropy_eq_zero_of_isometry {T : X → X} {F : Set X} (hF_ne : F.Nonempty)
    (hF_tb : TotallyBounded F) (hiso : Isometry T) : coverEntropy T F = 0 :=
  coverEntropy_eq_zero_of_dist_le hF_ne hF_tb (Set.subset_univ F) (mapsTo_univ T _)
    fun x _ y _ ↦ (hiso.dist_eq x y).le

/-- Every isometry has zero lower topological entropy on any nonempty totally bounded subset. -/
theorem coverEntropyInf_eq_zero_of_isometry {T : X → X} {F : Set X} (hF_ne : F.Nonempty)
    (hF_tb : TotallyBounded F) (hiso : Isometry T) : coverEntropyInf T F = 0 :=
  coverEntropyInf_eq_zero_of_dist_le hF_ne hF_tb (Set.subset_univ F) (mapsTo_univ T _)
    fun x _ y _ ↦ (hiso.dist_eq x y).le

/-- Every `K`-Lipschitz map (`K ≤ 1`) has `coverEntropy T F = 0` on nonempty totally bounded `F`. -/
theorem coverEntropy_eq_zero_of_lipschitzWith_le_one {T : X → X} {F : Set X} {K : ℝ≥0}
    (hF_ne : F.Nonempty) (hF_tb : TotallyBounded F) (hK : K ≤ 1) (hlip : LipschitzWith K T) :
    coverEntropy T F = 0 := coverEntropy_eq_zero_of_dist_le hF_ne hF_tb (Set.subset_univ F)
  (mapsTo_univ T _) fun x _ y _ ↦ (hlip.dist_le_mul x y).trans
    (mul_le_of_le_one_left dist_nonneg (by exact_mod_cast hK))

/-- Every `K`-Lipschitz map (`K ≤ 1`) has `coverEntropyInf = 0` on nonempty totally bounded `F`. -/
theorem coverEntropyInf_eq_zero_of_lipschitzWith_le_one {T : X → X} {F : Set X} {K : ℝ≥0}
    (hF_ne : F.Nonempty) (hF_tb : TotallyBounded F) (hK : K ≤ 1) (hlip : LipschitzWith K T) :
    coverEntropyInf T F = 0 := coverEntropyInf_eq_zero_of_dist_le hF_ne hF_tb (Set.subset_univ F)
  (mapsTo_univ T _) fun x _ y _ ↦ (hlip.dist_le_mul x y).trans
    (mul_le_of_le_one_left dist_nonneg (by exact_mod_cast hK))

private lemma exists_internal_cover_rpow_of_hasFiniteUpperBoxDim {F : Set X}
    (hF : Metric.HasFiniteUpperBoxDim F) {α : ℝ} (hα : Metric.realUpperBoxDim F < α) :
    ∃ δ₀ > 0, ∀ r, 0 < r → r ≤ δ₀ → ∃ C : Finset X,
      (C : Set X) ⊆ F ∧ Metric.IsCover r.toNNReal F C ∧ (C.card : ℝ) ≤ r ^ (-α) := by
  have hlt : Metric.eUpperBoxDim F < (α : EReal) :=
    hF.coe_realUpperBoxDim ▸ EReal.coe_lt_coe_iff.mpr hα
  rw [Metric.eUpperBoxDim_eq_limsup_coveringNumber hF.totallyBounded] at hlt
  have hcomb : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 < r ∧ r < 1) ∧
      Metric.boxDimScaleRatio (fun s ↦ (Metric.coveringNumber s.toNNReal F).toNat) r < α := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, eventually_lt_of_limsup_lt hlt] with r hr hrat
    exact ⟨hr, hrat⟩
  rcases Metric.mem_nhdsWithin_iff.mp hcomb with ⟨δ₁, hδ₁, hsub⟩
  refine ⟨δ₁ / 2, half_pos hδ₁, fun r hr0 hrδ ↦ ?_⟩
  obtain ⟨⟨_, hr1⟩, hrat⟩ := hsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
    exact hrδ.trans_lt (half_lt_self hδ₁), hr0⟩
  obtain ⟨S, hSF, hSfin, hScov, hScard⟩ := Metric.exists_set_encard_eq_coveringNumber
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
        (Real.toNNReal_pos.mpr hr0) hF.totallyBounded))
  refine ⟨hSfin.toFinset, by simpa using hSF, by simpa using hScov, ?_⟩
  rw [show hSfin.toFinset.card = (Metric.coveringNumber r.toNNReal F).toNat by
    rw [← hScard, hSfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]]
  rcases eq_zero_or_pos (Metric.coveringNumber r.toNNReal F).toNat with h0 | hpos
  · rw [h0, Nat.cast_zero]; exact Real.rpow_nonneg hr0.le _
  · rw [Metric.boxDimScaleRatio_apply, EReal.coe_lt_coe_iff] at hrat
    have hnlog_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    have hlog_lt : Real.log ((Metric.coveringNumber r.toNNReal F).toNat : ℝ) <
        -α * Real.log r := by have := (div_lt_iff₀ hnlog_pos).mp hrat; linarith
    rw [← Real.log_rpow hr0] at hlog_lt
    exact ((Real.log_lt_log_iff (Nat.cast_pos.mpr hpos)
      (Real.rpow_pos_of_pos hr0 _)).mp hlog_lt).le

private lemma coverEntropy_le_alpha_mul_log_of_gt {T : X → X} {F G : Set X} {L : ℝ≥0}
    (hL : 1 < L) (hFG : F ⊆ G) (hG : MapsTo T G G) (hlip : LipschitzOnWith L T G)
    (hF : Metric.HasFiniteUpperBoxDim F) {α : ℝ} (hα : Metric.realUpperBoxDim F < α) :
    coverEntropy T F ≤ (α : EReal) * log (L : ℝ≥0∞) := by
  have hα_pos : 0 < α := (Metric.realUpperBoxDim_nonneg F).trans_lt hα
  have hL_real : (1 : ℝ) < L := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < L := zero_lt_one.trans hL_real
  obtain ⟨δ₀, hδ₀, hcov_scale⟩ := exists_internal_cover_rpow_of_hasFiniteUpperBoxDim hF hα
  rw [coverEntropy_eq_sSup_metricSpan, sSup_image]; refine iSup₂_le fun ε hε ↦ ?_
  have h_tendsto : Tendsto (fun n : ℕ ↦ (ε / 2) * ((L : ℝ)⁻¹) ^ (n - 1)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hL_pos.le)
      (inv_lt_one_of_one_lt₀ hL_real)
    simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := ε / 2)).mul
      (hpow.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ _ ↦ by omega⟩))
  let K_nn : ℝ≥0 := ⟨(2 / ε) ^ α, (Real.rpow_pos_of_pos (div_pos two_pos hε) α).le⟩
  let B_nn : ℝ≥0 := ⟨(L : ℝ) ^ α, Real.rpow_nonneg hL_pos.le α⟩
  have hev_card : (fun n : ℕ ↦ (metricSpanMincard T F n ε : ℝ≥0∞)) ≤ᶠ[atTop]
      fun n ↦ (K_nn : ℝ≥0∞) * (B_nn : ℝ≥0∞) ^ n := by
    filter_upwards [(eventually_ge_atTop 1).and (h_tendsto.eventually (ge_mem_nhds hδ₀))]
      with n ⟨_, hr_le⟩
    let r : ℝ := (ε / 2) * ((L : ℝ)⁻¹) ^ (n - 1)
    have hr_pos : 0 < r := mul_pos (half_pos hε) (pow_pos (inv_pos.mpr hL_pos) _)
    obtain ⟨C, hCF, hCcov, hCcard⟩ := hcov_scale r hr_pos hr_le
    have hCspan : IsMetricSpanning T F n ε C := fun y hy ↦ by
      rcases Set.mem_iUnion₂.mp (hCcov.subset_iUnion_closedBall hy) with ⟨x, hxC, hyx⟩
      have hdist_yx : dist y x ≤ r := by
        simpa [Metric.mem_closedBall, Real.coe_toNNReal r hr_pos.le] using hyx
      refine ⟨x, hxC, fun k hk ↦ ?_⟩
      calc dist (T^[k] y) (T^[k] x)
          ≤ (L : ℝ) ^ k * dist y x :=
            dist_iterate_le_pow_mul_of_lipschitzOnWith hG hlip k y (hFG hy) x (hFG (hCF hxC))
        _ ≤ (L : ℝ) ^ (n - 1) * r := mul_le_mul (pow_le_pow_right₀ hL_real.le (by omega))
            hdist_yx dist_nonneg (by positivity)
        _ = ε / 2 := by
            dsimp [r]; rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hL_pos.ne', one_pow, mul_one]
        _ < ε := half_lt_self hε
    have hr_inv : r⁻¹ = (2 / ε) * (L : ℝ) ^ (n - 1) := by
      dsimp [r]; rw [mul_inv, inv_div, inv_pow, inv_inv]
    have hr_rpow : r ^ (-α) ≤ (K_nn : ℝ) * ((L : ℝ) ^ α) ^ n := by
      rw [Real.rpow_neg hr_pos.le, ← Real.inv_rpow hr_pos.le, hr_inv,
        Real.mul_rpow (div_nonneg zero_le_two hε.le) (pow_nonneg hL_pos.le _),
        ← Real.rpow_natCast (L : ℝ) (n - 1), ← Real.rpow_mul hL_pos.le,
        mul_comm ((n - 1 : ℕ) : ℝ) α, Real.rpow_mul hL_pos.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (Real.one_le_rpow hL_real.le hα_pos.le) (Nat.sub_le n 1)) K_nn.coe_nonneg
    have hcard_nn : (C.card : ℝ≥0) ≤ K_nn * B_nn ^ n := by exact_mod_cast hCcard.trans hr_rpow
    exact (by exact_mod_cast hCspan.metricSpanMincard_le_card :
      (metricSpanMincard T F n ε : ℝ≥0∞) ≤ C.card).trans (by exact_mod_cast hcard_nn)
  exact (expGrowthSup_le_of_eventually_le ENNReal.coe_ne_top hev_card).trans_eq <|
    expGrowthSup_pow.trans <| by
      rw [show (B_nn : ℝ≥0∞) = (L : ℝ≥0∞) ^ α by
        rw [← ENNReal.coe_rpow_of_nonneg L hα_pos.le]; rfl, ENNReal.log_rpow]

/-- **Kushnirenko--Misiurewicz--Przytycki Lipschitz--Minkowski Bound**: if `T` is `L`-Lipschitz
(`1 ≤ L`) on `T`-invariant `G ⊇ F` and `F` has finite upper box-counting dimension, then
`coverEntropy T F ≤ realUpperBoxDim F * log L`. -/
theorem coverEntropy_le_upperBoxDim_mul_log {T : X → X} {F G : Set X} {L : ℝ≥0} (hL : 1 ≤ L)
    (hFG : F ⊆ G) (hG : MapsTo T G G) (hlip : LipschitzOnWith L T G)
    (hF : Metric.HasFiniteUpperBoxDim F) :
    coverEntropy T F ≤ ((Metric.realUpperBoxDim F : ℝ) : EReal) * log (L : ℝ≥0∞) := by
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · simp
  rcases eq_or_lt_of_le hL with rfl | hL_gt
  · simp [coverEntropy_eq_zero_of_lipschitzOnWith_one hF_ne hF.totallyBounded hFG hG hlip]
  · have hlog_eq : log (L : ℝ≥0∞) = ((Real.log (L : ℝ) : ℝ) : EReal) :=
      ENNReal.log_of_nnreal (zero_lt_one.trans hL_gt).ne'
    rw [hlog_eq, ← EReal.coe_mul]; by_contra! hgt
    rcases EReal.exists_between_coe_real hgt with ⟨q, hq_gt, hq_lt⟩
    have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL_gt)
    have hle := coverEntropy_le_alpha_mul_log_of_gt hL_gt hFG hG hlip hF
      ((lt_div_iff₀ hlog_pos).mpr (EReal.coe_lt_coe_iff.mp hq_gt))
    rw [hlog_eq, ← EReal.coe_mul, div_mul_cancel₀ q hlog_pos.ne'] at hle
    exact hle.not_gt hq_lt

private lemma hasFiniteUpperBoxDim_of_isBounded_pi {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : IsBounded F) : Metric.HasFiniteUpperBoxDim F ∧ Metric.realUpperBoxDim F ≤ d := by
  rcases hF.subset_closedBall 0 with ⟨R, hFR⟩; let R' : ℝ := max R 0
  have hcube : ∀ m : ℕ,
      Metric.HasFiniteUpperBoxDim (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-R') R') ∧
      Metric.realUpperBoxDim (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-R') R') ≤ m := fun m ↦ by
    induction m with
    | zero =>
      rw [show (Set.pi Set.univ fun _ : Fin 0 ↦ Set.Icc (-R') R') = {Fin.elim0} by
        ext x; simp [Subsingleton.elim x Fin.elim0]]
      exact ⟨Metric.hasFiniteUpperBoxDim_singleton _, by simp⟩
    | succ m ih =>
      let P := (Set.Icc (-R') R') ×ˢ (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-R') R')
      have hP_fin := (Metric.hasFiniteUpperBoxDim_Icc (-R') R').prod ih.1
      have hP_le : Metric.realUpperBoxDim P ≤ (m + 1 : ℕ) :=
        (Metric.realUpperBoxDim_prod_le (Metric.hasFiniteUpperBoxDim_Icc (-R') R') ih.1).trans
          ((add_le_add (Metric.realUpperBoxDim_Icc_le_one (-R') R') ih.2).trans_eq
            (by push_cast; ring))
      let g : ℝ × (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun p ↦ Fin.cons p.1 p.2
      have hg_iso : ∀ x ∈ P, ∀ y ∈ P, dist (g x) (g y) ≤ 1 * dist x y ^ (1 : ℝ) := fun x _ y _ ↦ by
        rw [one_mul, Real.rpow_one, dist_pi_le_iff dist_nonneg]
        exact fun i ↦ Fin.cases (by simp [g, Prod.dist_eq])
          (fun j ↦ (dist_le_pi_dist x.2 y.2 j).trans (le_max_right _ _)) i
      have himg : g '' P = (Set.pi Set.univ fun _ : Fin (m + 1) ↦ Set.Icc (-R') R') := by
        ext x; refine ⟨?_, fun hx ↦ ⟨⟨x 0, Fin.tail x⟩,
          ⟨hx 0 trivial, fun j _ ↦ hx j.succ trivial⟩, Fin.cons_self_tail x⟩⟩
        rintro ⟨⟨x0, x'⟩, ⟨hx0, hx'⟩, rfl⟩ i _; exact Fin.cases hx0 (fun j ↦ hx' j trivial) i
      rw [← himg]; exact ⟨hP_fin.image_of_dist_le_mul_rpow zero_le_one zero_lt_one hg_iso,
        (Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow zero_le_one zero_lt_one hg_iso
          hP_fin).trans (by simpa using hP_le)⟩
  have hsub : F ⊆ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R') R' := fun x hx i _ ↦
    abs_le.mp ((norm_le_pi_norm x i).trans
      ((mem_closedBall_zero_iff.mp (hFR hx)).trans (le_max_left R 0)))
  exact ⟨(hcube d).1.mono hsub,
    (Metric.realUpperBoxDim_mono_of_hasFiniteUpperBoxDim hsub (hcube d).1).trans (hcube d).2⟩

/-- On `Fin d → ℝ`, any `L`-Lipschitz map (`1 ≤ L`) on a `T`-invariant superset `G` of a bounded
set `F` satisfies `coverEntropy T F ≤ d * log L`. -/
theorem coverEntropy_le_dim_mul_log_pi {d : ℕ} {T : (Fin d → ℝ) → (Fin d → ℝ)}
    {F G : Set (Fin d → ℝ)} {L : ℝ≥0} (hL : 1 ≤ L) (hF_bdd : IsBounded F) (hFG : F ⊆ G)
    (hG : MapsTo T G G) (hlip : LipschitzOnWith L T G) :
    coverEntropy T F ≤ (d : EReal) * log (L : ℝ≥0∞) := by
  obtain ⟨hfin, hdim⟩ := hasFiniteUpperBoxDim_of_isBounded_pi hF_bdd
  exact (coverEntropy_le_upperBoxDim_mul_log hL hFG hG hlip hfin).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hdim)
      (ENNReal.zero_le_log_iff.mpr (ENNReal.one_le_coe_iff.mpr hL)))

/-- On `EuclideanSpace ℝ (Fin d)`, any `L`-Lipschitz map (`1 ≤ L`) on a `T`-invariant superset `G`
of a bounded set `F` satisfies `coverEntropy T F ≤ d * log L`. -/
theorem coverEntropy_le_dim_mul_log_euclideanSpace {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F G : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ≥0} (hL : 1 ≤ L) (hF_bdd : IsBounded F)
    (hFG : F ⊆ G) (hG : MapsTo T G G) (hlip : LipschitzOnWith L T G) :
    coverEntropy T F ≤ (d : EReal) * log (L : ℝ≥0∞) := by
  let A : Set (Fin d → ℝ) := WithLp.ofLp '' F
  obtain ⟨hA_fin, hA_dim⟩ := hasFiniteUpperBoxDim_of_isBounded_pi
    ((PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d ↦ ℝ)).isBounded_image hF_bdd)
  let K : ℝ≥0 := (Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hdist : ∀ x ∈ A, ∀ y ∈ A,
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≤ (K : ℝ) * dist x y ^ (1 : ℝ) := fun x _ y _ ↦ by
    rw [Real.rpow_one]; exact (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d ↦ ℝ)).dist_le_mul x y
  have h_img_eq : WithLp.toLp 2 '' A = F := by ext x; simp [A]
  have hF_fin : Metric.HasFiniteUpperBoxDim F :=
    h_img_eq ▸ hA_fin.image_of_dist_le_mul_rpow K.coe_nonneg zero_lt_one hdist
  have hF_dim : Metric.realUpperBoxDim F ≤ d := by
    rw [← h_img_eq]
    exact (Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow K.coe_nonneg zero_lt_one hdist
      hA_fin).trans (by simpa using hA_dim)
  exact (coverEntropy_le_upperBoxDim_mul_log hL hFG hG hlip hF_fin).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hF_dim)
      (ENNReal.zero_le_log_iff.mpr (ENNReal.one_le_coe_iff.mpr hL)))
end LipschitzBoxDim
section ExpansiveHelpers
private lemma coverEntropy_eq_metricSpan_of_sep {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {c δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (c / 2))
    (hsep : ∀ ε ∈ Set.Ioc 0 c, coverEntropy T Set.univ =
      expGrowthSup fun n ↦ (metricSepMaxcard T Set.univ n ε : ℝ≥0∞)) :
    coverEntropy T Set.univ = expGrowthSup fun n ↦ (metricSpanMincard T Set.univ n δ : ℝ≥0∞) := by
  have h2δ : 2 * δ ∈ Set.Ioc 0 c := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  refine le_antisymm ?_ ?_
  · rw [hsep (2 * δ) h2δ]; refine expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono ?_
    simpa [show 2 * δ / 2 = δ by ring] using
      metricSepMaxcard_le_metricSpanMincard_half T Set.univ n h2δ.1
  · rw [hsep δ ⟨hδ.1, by linarith [hδ.1, hδ.2]⟩]
    exact expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSpanMincard_le_metricSepMaxcard T Set.univ n hδ.1)
end ExpansiveHelpers

section ExpansiveEntropy
variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
private lemma exists_empty_of_antitone_isClosed {K : ℕ → Set (X × X)}
    (hK_closed : ∀ N, IsClosed (K N)) (hK_anti : Antitone K)
    (hK_not_nemp : ¬ (⋂ N, K N).Nonempty) : ∃ N, K N = ∅ := by
  by_contra! hnon
  exact hK_not_nemp (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun N ↦ hK_anti (Nat.le_succ N)) hnon (hK_closed 0).isCompact hK_closed)

private lemma coverEntropy_lt_top_of_span {T : X → X} {c : ℝ} (hc_pos : 0 < c)
    (hspan : coverEntropy T Set.univ =
      expGrowthSup fun n ↦ (metricSpanMincard T Set.univ n (c / 2) : ℝ≥0∞)) :
    coverEntropy T Set.univ < ⊤ := by
  rw [hspan, show (fun n ↦ (metricSpanMincard T Set.univ n (c / 2) : ℝ≥0∞)) =
    fun n ↦ (coverMincard T Set.univ (metricEntourage (c / 2)) n : ℝ≥0∞) by
      ext n; simp [metricSpanMincard_eq_coverMincard]]
  exact coverEntropyEntourage_finite_of_isCompact_invariant isCompact_univ (mapsTo_univ T _)
    (metricEntourage_mem_uniformity (half_pos hc_pos))

/-- On a compact pseudometric space, a continuous `c`-positively expansive map realizes its full
topological entropy via `(n, ε)`-separated sets at every scale `ε ∈ (0, c]`. -/
theorem coverEntropy_eq_metricSep_of_isPositivelyExpansiveWith {T : X → X} (hT : Continuous T)
    {c ε : ℝ} (hexp : IsPositivelyExpansiveWith c T) (hε : ε ∈ Set.Ioc 0 c) :
    coverEntropy T Set.univ = expGrowthSup fun n ↦ (metricSepMaxcard T Set.univ n ε : ℝ≥0∞) := by
  rw [coverEntropy_eq_sSup_metricSep, sSup_image]
  refine le_antisymm (iSup₂_le fun η hη ↦ ?_) (le_iSup₂_of_le ε hε.1 le_rfl)
  let K : ℕ → Set (X × X) := fun N ↦ {p : X × X | η ≤ dist p.1 p.2} ∩
      ⋂ k ∈ Finset.range (N + 1), {p : X × X | dist (T^[k] p.1) (T^[k] p.2) ≤ ε}
  have hK_closed : ∀ N, IsClosed (K N) := fun N ↦
    (isClosed_le continuous_const continuous_dist).inter (isClosed_biInter fun k _ ↦
      isClosed_le (((hT.iterate k).comp continuous_fst).dist
        ((hT.iterate k).comp continuous_snd)) continuous_const)
  have hK_anti : Antitone K := fun _ _ hMN _ hp ↦
    ⟨hp.1, Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hp.2 k
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hMN 1)))⟩
  obtain ⟨N, hN⟩ := exists_empty_of_antitone_isClosed hK_closed hK_anti fun ⟨⟨x, y⟩, hp⟩ ↦ by
    have hxy : x = y := (isPositivelyExpansiveWith_iff.mp hexp).2 fun k ↦
      (Set.mem_iInter₂.mp (Set.mem_iInter.mp hp k).2 k
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hε.2
    have hge : η ≤ dist x y := (Set.mem_iInter.mp hp 0).1
    rw [hxy, dist_self] at hge; exact hge.not_gt hη
  have hcard_le : ∀ n : ℕ, 1 ≤ n →
      metricSepMaxcard T Set.univ n η ≤ metricSepMaxcard T Set.univ (n + N) ε := fun n _ ↦
    biSup_mono fun s hs ↦ ⟨hs.1, fun x hx y hy hne ↦ by
      obtain ⟨j, hj, hge⟩ := hs.2 hx hy hne; by_contra! hlt
      have hmem : (T^[j] x, T^[j] y) ∈ K N := ⟨hge, Set.mem_iInter₂.mpr fun k hk ↦ by
        change dist (T^[k] (T^[j] x)) (T^[k] (T^[j] y)) ≤ ε
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        exact (hlt (k + j) (by have := Finset.mem_range.mp hk; omega)).le⟩
      rw [hN] at hmem; exact hmem⟩
  have hev : (fun n : ℕ ↦ (metricSepMaxcard T Set.univ n η : ℝ≥0∞)) ≤ᶠ[atTop]
      fun n ↦ (metricSepMaxcard T Set.univ (n + N) ε : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop 1] with n hn using ENat.toENNReal_mono (hcard_le n hn)
  exact (expGrowthSup_eventually_monotone hev).trans_eq ((Monotone.expGrowthSup_add_const
    (fun _ _ hmn ↦ ENat.toENNReal_mono (metricSepMaxcard_monotone_time T Set.univ ε hmn)) N))

/-- On a compact pseudometric space, a continuous `c`-positively expansive map realizes its full
topological entropy via `(n, δ)`-spanning sets at every scale `δ ∈ (0, c / 2]`. -/
theorem coverEntropy_eq_metricSpan_of_isPositivelyExpansiveWith {T : X → X} (hT : Continuous T)
    {c δ : ℝ} (hexp : IsPositivelyExpansiveWith c T) (hδ : δ ∈ Set.Ioc 0 (c / 2)) :
    coverEntropy T Set.univ = expGrowthSup fun n ↦ (metricSpanMincard T Set.univ n δ : ℝ≥0∞) :=
  coverEntropy_eq_metricSpan_of_sep hδ fun _ hε ↦
    coverEntropy_eq_metricSep_of_isPositivelyExpansiveWith hT hexp hε

/-- Finiteness of topological entropy for continuous positively expansive maps on compact spaces. -/
theorem coverEntropy_lt_top_of_compactSpace {T : X → X} (hT : Continuous T)
    (hexp : IsPositivelyExpansive T) : coverEntropy T Set.univ < ⊤ := by
  obtain ⟨c, hc⟩ := isPositivelyExpansive_iff.mp hexp
  have hc_pos : 0 < c := (isPositivelyExpansiveWith_iff.mp hc).1
  exact coverEntropy_lt_top_of_span hc_pos
    (coverEntropy_eq_metricSpan_of_isPositivelyExpansiveWith hT hc ⟨half_pos hc_pos, le_rfl⟩)

/-- On a compact pseudometric space, `Function.fixedPoints (T^[n])` (`1 ≤ n`) is finite for any
continuous positively expansive map `T`. -/
theorem finite_fixedPoints_iterate_of_isPositivelyExpansive {T : X → X} (hT : Continuous T)
    (hexp : IsPositivelyExpansive T) {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints (T^[n])).Finite := hexp.finite_isPeriodicPt hT hn

/-- On a compact pseudometric space, the periodic-point growth rate of a continuous positively
expansive map is bounded above by its topological entropy. -/
theorem expGrowthSup_fixedPoints_le_coverEntropy_of_isPositivelyExpansive {T : X → X}
    (hT : Continuous T) (hexp : IsPositivelyExpansive T) :
    expGrowthSup (fun n ↦ (Set.ncard (Function.fixedPoints (T^[n])) : ℝ≥0∞)) ≤
      coverEntropy T Set.univ := by
  obtain ⟨c, hc⟩ := isPositivelyExpansive_iff.mp hexp
  rw [coverEntropy_eq_metricSep_of_isPositivelyExpansiveWith hT hc
    ⟨(isPositivelyExpansiveWith_iff.mp hc).1, le_rfl⟩]
  refine expGrowthSup_eventually_monotone ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfin : (Function.fixedPoints (T^[n])).Finite := hexp.finite_isPeriodicPt hT hn
  have hsep : IsMetricSeparated T Set.univ n c hfin.toFinset := by
    rw [hfin.coe_toFinset]; refine ⟨Set.subset_univ _, fun x hx y hy hne ↦ ?_⟩
    obtain ⟨m, hm_gt⟩ := (isPositivelyExpansiveWith_iff_exists_gt.mp hc).2 hne
    have hmod_eq : ∀ z : X, z ∈ Function.fixedPoints (T^[n]) → T^[m] z = T^[m % n] z :=
      fun z hz ↦ by
        have hper : Function.IsPeriodicPt T n z := hz
        conv_lhs => rw [← Nat.mod_add_div m n]
        rw [Function.iterate_add_apply, (hper.mul_const (m / n)).eq]
    exact ⟨m % n, Nat.mod_lt m hn, by rw [← hmod_eq x hx, ← hmod_eq y hy]; exact hm_gt.le⟩
  have hle : (Set.ncard (Function.fixedPoints (T^[n])) : ℕ∞) ≤ metricSepMaxcard T Set.univ n c := by
    rw [Set.ncard_eq_toFinset_card _ hfin]; exact hsep.card_le_metricSepMaxcard
  exact_mod_cast hle

/-- On a compact pseudometric space, a `c`-two-sided expansive homeomorphism realizes its full
topological entropy via `(n, ε)`-separated sets at every scale `ε ∈ (0, c]`. -/
theorem coverEntropy_eq_metricSep_of_isTwoSidedExpansiveWith {f : X ≃ₜ X} {c ε : ℝ}
    (hexp : IsTwoSidedExpansiveWith c f) (hε : ε ∈ Set.Ioc 0 c) :
    coverEntropy f Set.univ = expGrowthSup fun n ↦ (metricSepMaxcard f Set.univ n ε : ℝ≥0∞) := by
  rw [coverEntropy_eq_sSup_metricSep, sSup_image]
  refine le_antisymm (iSup₂_le fun η hη ↦ ?_) (le_iSup₂_of_le ε hε.1 le_rfl)
  let K : ℕ → Set (X × X) := fun N ↦ {p : X × X | η ≤ dist p.1 p.2} ∩
      ⋂ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), {p : X × X | dist ((f ^ m) p.1) ((f ^ m) p.2) ≤ ε}
  have hK_closed : ∀ N, IsClosed (K N) := fun N ↦
    (isClosed_le continuous_const continuous_dist).inter (isClosed_biInter fun m _ ↦
      isClosed_le (((f ^ m).continuous.comp continuous_fst).dist
        (((f ^ m).continuous.comp continuous_snd))) continuous_const)
  have hK_anti : Antitone K := fun _ _ hMN _ hp ↦
    ⟨hp.1, Set.mem_iInter₂.mpr fun m hm ↦ Set.mem_iInter₂.mp hp.2 m
      (Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))⟩
  obtain ⟨N, hN⟩ := exists_empty_of_antitone_isClosed hK_closed hK_anti fun ⟨⟨x, y⟩, hp⟩ ↦ by
    have hxy : x = y := (isTwoSidedExpansiveWith_iff.mp hexp).2 fun m ↦
      (Set.mem_iInter₂.mp (Set.mem_iInter.mp hp m.natAbs).2 m
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hε.2
    have hge : η ≤ dist x y := (Set.mem_iInter.mp hp 0).1
    rw [hxy, dist_self] at hge; exact hge.not_gt hη
  have hcard_le : ∀ n : ℕ, 1 ≤ n →
      metricSepMaxcard f Set.univ n η ≤ metricSepMaxcard f Set.univ (n + 2 * N) ε := fun n _ ↦ by
    classical
    refine iSup₂_le fun s hs ↦ ?_
    let g : X → X := ⇑(f ^ (-(N : ℤ)))
    have himg_sep : IsMetricSeparated f Set.univ (n + 2 * N) ε (s.image g) := by
      rw [Finset.coe_image]; refine ⟨Set.subset_univ _, ?_⟩
      rintro _ ⟨x, hxs, rfl⟩ _ ⟨y, hys, rfl⟩ hne_g
      obtain ⟨j, hj, hge⟩ := hs.2 hxs hys (fun hxy ↦ hne_g (congrArg g hxy)); by_contra! hlt
      have hmem : ((⇑f)^[j] x, (⇑f)^[j] y) ∈ K N := ⟨hge, Set.mem_iInter₂.mpr fun m hm ↦ by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        let k : ℕ := (m + (j : ℤ) + (N : ℤ)).toNat
        have hk_eq : (k : ℤ) + -(N : ℤ) = m + (j : ℤ) := by omega
        have heval : ∀ z : X, (⇑f)^[k] (g z) = (f ^ m) ((⇑f)^[j] z) := fun z ↦ by
          rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply, hk_eq,
            homeomorph_zpow_add_apply, homeomorph_zpow_natCast_eq_iterate]
        change dist ((f ^ m) ((⇑f)^[j] x)) ((f ^ m) ((⇑f)^[j] y)) ≤ ε
        rw [← heval x, ← heval y]; exact (hlt k (by omega)).le⟩
      rw [hN] at hmem; exact hmem
    rw [← Finset.card_image_of_injective s (f ^ (-(N : ℤ))).injective]
    exact himg_sep.card_le_metricSepMaxcard
  have hev : (fun n : ℕ ↦ (metricSepMaxcard f Set.univ n η : ℝ≥0∞)) ≤ᶠ[atTop]
      fun n ↦ (metricSepMaxcard f Set.univ (n + 2 * N) ε : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop 1] with n hn using ENat.toENNReal_mono (hcard_le n hn)
  exact (expGrowthSup_eventually_monotone hev).trans_eq ((Monotone.expGrowthSup_add_const
    (fun _ _ hmn ↦ ENat.toENNReal_mono (metricSepMaxcard_monotone_time f Set.univ ε hmn))
    (2 * N)))

/-- On a compact pseudometric space, a `c`-two-sided expansive homeomorphism realizes its full
topological entropy via `(n, δ)`-spanning sets at every scale `δ ∈ (0, c / 2]`. -/
theorem coverEntropy_eq_metricSpan_of_isTwoSidedExpansiveWith {f : X ≃ₜ X} {c δ : ℝ}
    (hexp : IsTwoSidedExpansiveWith c f) (hδ : δ ∈ Set.Ioc 0 (c / 2)) :
    coverEntropy f Set.univ = expGrowthSup fun n ↦ (metricSpanMincard f Set.univ n δ : ℝ≥0∞) :=
  coverEntropy_eq_metricSpan_of_sep hδ fun _ hε ↦
    coverEntropy_eq_metricSep_of_isTwoSidedExpansiveWith hexp hε

/-- Finiteness of topological entropy for two-sided expansive homeomorphisms on compact spaces. -/
theorem coverEntropy_lt_top_of_isTwoSidedExpansive {f : X ≃ₜ X} (hexp : IsTwoSidedExpansive f) :
    coverEntropy f Set.univ < ⊤ := by
  obtain ⟨c, hc⟩ := isTwoSidedExpansive_iff.mp hexp
  have hc_pos : 0 < c := (isTwoSidedExpansiveWith_iff.mp hc).1
  exact coverEntropy_lt_top_of_span hc_pos
    (coverEntropy_eq_metricSpan_of_isTwoSidedExpansiveWith hc ⟨half_pos hc_pos, le_rfl⟩)

/-- On a compact pseudometric space, `Function.fixedPoints ((⇑f)^[n])` (`1 ≤ n`) is finite for any
two-sided expansive homeomorphism `f`. -/
theorem finite_fixedPoints_iterate_of_isTwoSidedExpansive {f : X ≃ₜ X}
    (hexp : IsTwoSidedExpansive f) {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints ((⇑f)^[n])).Finite := hexp.finite_isPeriodicPt hn

/-- On a compact pseudometric space, the periodic-point growth rate of a two-sided expansive
homeomorphism is bounded above by its topological entropy. -/
theorem expGrowthSup_fixedPoints_le_coverEntropy_of_isTwoSidedExpansive {f : X ≃ₜ X}
    (hexp : IsTwoSidedExpansive f) :
    expGrowthSup (fun n ↦ (Set.ncard (Function.fixedPoints ((⇑f)^[n])) : ℝ≥0∞)) ≤
      coverEntropy f Set.univ := by
  obtain ⟨c, hc⟩ := isTwoSidedExpansive_iff.mp hexp
  rw [coverEntropy_eq_metricSep_of_isTwoSidedExpansiveWith hc
    ⟨(isTwoSidedExpansiveWith_iff.mp hc).1, le_rfl⟩]
  refine expGrowthSup_eventually_monotone ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfin : (Function.fixedPoints ((⇑f)^[n])).Finite := hexp.finite_isPeriodicPt hn
  have hsep : IsMetricSeparated f Set.univ n c hfin.toFinset := by
    rw [hfin.coe_toFinset]; refine ⟨Set.subset_univ _, fun x hx y hy hne ↦ ?_⟩
    obtain ⟨m, hm_gt⟩ := (isTwoSidedExpansiveWith_iff_exists_gt.mp hc).2 hne
    have hmx := homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt hn hx m
    have hmy := homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt hn hy m
    have hr_lt : (m % (n : ℤ)).toNat < n :=
      (Int.toNat_lt (Int.emod_nonneg m (by omega))).mpr (Int.emod_lt_of_pos m (by omega))
    exact ⟨(m % (n : ℤ)).toNat, hr_lt, by rw [← hmx, ← hmy]; exact hm_gt.le⟩
  have hle : (Set.ncard (Function.fixedPoints ((⇑f)^[n])) : ℕ∞) ≤
      metricSepMaxcard f Set.univ n c := by
    rw [Set.ncard_eq_toFinset_card _ hfin]; exact hsep.card_le_metricSepMaxcard
  exact_mod_cast hle
end ExpansiveEntropy

end Dynamics
