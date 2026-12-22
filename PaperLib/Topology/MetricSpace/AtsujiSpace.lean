module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.MetricSpace.Sequences

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.ClusterPt

/-!
# Atsuji (Lebesgue) Metric Spaces, Pseudo-Cauchy Sequences, and $G$-Completeness

This module develops Atsuji (Lebesgue) metric spaces, pseudo-Cauchy sequences (Toader,
Kundu--Jain), $G$-Cauchy sequences, strong $G$-completeness, and weak $G$-completeness
(Gregori--Miñana--Roig--Sapena) on general metric spaces:

1. **Atsuji / Lebesgue spaces**: `Metric.IsAtsujiSpace X` (every continuous real-valued function on
   `X` is uniformly continuous), `Metric.IsPseudoCauchy x` (pairs `m ≠ n ≥ k` arbitrarily close),
   and Toader's characterization `Metric.isAtsujiSpace_iff_forall_injective_isPseudoCauchy` that
   `X` is Lebesgue iff every pseudo-Cauchy sequence with distinct terms clusters in `X`.
2. **$G$-Cauchy and (weak/strong) $G$-completeness**: `Metric.IsGCauchySeq`,
   `Metric.isGCauchySeq_iff_tendsto_succ`, `Metric.IsStrongGCompleteSpace`,
   `Metric.IsWeakGCompleteSpace` (cluster-point formulation matching Gregori–Miñana–Roig–Sapena),
   the strict hierarchy `CompactSpace → IsAtsujiSpace → IsWeakGCompleteSpace → CompleteSpace`, and
   the counterexample on compact `[0, 1] ⊂ ℝ` showing strong $G$-completeness fails even on
   compact spaces.
3. **Strict separation witnesses**: `ℕ` is Atsuji and strong $G$-complete but not compact, while `ℝ`
   is complete (via harmonic partial sums) yet fails weak $G$-completeness.

## Main declarations

- `Metric.IsAtsujiSpace`, `Metric.isAtsujiSpace_iff`.
- `Metric.IsPseudoCauchy`, `Metric.isPseudoCauchy_iff`,
  `Metric.isAtsujiSpace_iff_forall_injective_isPseudoCauchy`.
- `Metric.IsGCauchySeq`, `Metric.isGCauchySeq_iff_tendsto_succ`,
  `Metric.IsStrongGCompleteSpace`, `Metric.IsWeakGCompleteSpace`.
- `Metric.IsAtsujiSpace.isWeakGCompleteSpace`, `Metric.IsWeakGCompleteSpace.completeSpace`,
  `CompactSpace.isAtsujiSpace`, `CompactSpace.isWeakGCompleteSpace`.
- `Metric.not_isStrongGCompleteSpace_Icc_zero_one`, `Metric.isAtsujiSpace_nat`,
  `Metric.not_isWeakGCompleteSpace_real`.

## References

* Sugata Adhya, A. Deb Ray, *On a Generalization of Quasi-metric Space*, arXiv:2308.09580 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace Metric

section AtsujiAndPseudoCauchy

variable {X : Type*}

private lemma mapClusterPt_atTop_iff_frequently [PseudoMetricSpace X] {c : X} {x : ℕ → X} :
    MapClusterPt c atTop x ↔ ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, x n ∈ ball c ε := by
  rw [_root_.mapClusterPt_iff_frequently]
  refine ⟨fun h ε hε N ↦ ?_, fun h s hs ↦ ?_⟩
  · have hfreq := h (ball c ε) (ball_mem_nhds c hε)
    exact Filter.frequently_atTop.mp hfreq N
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hx⟩ := h ε hε N
    exact ⟨n, hn, hsub hx⟩

/-- A metric space `X` is a *Lebesgue space* (or *Atsuji space*) if every continuous function
`f : X → ℝ` is uniformly continuous. -/
def IsAtsujiSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → UniformContinuous f

lemma isAtsujiSpace_def (X : Type*) [PseudoMetricSpace X] :
    IsAtsujiSpace X = ∀ f : X → ℝ, Continuous f → UniformContinuous f := rfl

@[simp, grind =]
lemma isAtsujiSpace_iff [PseudoMetricSpace X] :
    IsAtsujiSpace X ↔ ∀ f : X → ℝ, Continuous f → UniformContinuous f := Iff.rfl

/-- Every compact pseudometric space is an Atsuji (Lebesgue) space. -/
theorem _root_.CompactSpace.isAtsujiSpace [PseudoMetricSpace X] [CompactSpace X] :
    IsAtsujiSpace X :=
  fun _ hf ↦ CompactSpace.uniformContinuous_of_continuous hf

/-- A sequence `x : ℕ → X` is *pseudo-Cauchy* if for every `ε > 0` and `k : ℕ`, there exist
distinct indices `m ≠ n` with `k ≤ m` and `k ≤ n` satisfying `dist (x m) (x n) < ε`. -/
def IsPseudoCauchy [Dist X] (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∀ k : ℕ, ∃ m n : ℕ, k ≤ m ∧ k ≤ n ∧ m ≠ n ∧ dist (x m) (x n) < ε

lemma isPseudoCauchy_def [Dist X] (x : ℕ → X) :
    IsPseudoCauchy x =
      (∀ ε > 0, ∀ k : ℕ, ∃ m n : ℕ, k ≤ m ∧ k ≤ n ∧ m ≠ n ∧ dist (x m) (x n) < ε) := rfl

@[grind =]
lemma isPseudoCauchy_iff [Dist X] {x : ℕ → X} :
    IsPseudoCauchy x ↔
      ∀ ε > 0, ∀ k : ℕ, ∃ m n : ℕ, k ≤ m ∧ k ≤ n ∧ m ≠ n ∧ dist (x m) (x n) < ε := Iff.rfl

/-- Strictly ordered-index characterization of `Metric.IsPseudoCauchy` in a pseudometric space:
for every `ε > 0` and `k : ℕ`, there exist `m < n` with `k ≤ m` and `dist (x m) (x n) < ε`. -/
theorem isPseudoCauchy_iff_exists_lt [PseudoMetricSpace X] {x : ℕ → X} :
    IsPseudoCauchy x ↔ ∀ ε > 0, ∀ k : ℕ, ∃ m n : ℕ, k ≤ m ∧ m < n ∧ dist (x m) (x n) < ε := by
  refine ⟨fun h ε hε k ↦ ?_, fun h ε hε k ↦ ?_⟩
  · obtain ⟨m, n, hm, hn, hne, hdist⟩ := h ε hε k
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact ⟨m, n, hm, hlt, hdist⟩
    · exact absurd rfl hne
    · exact ⟨n, m, hn, hgt, by rwa [dist_comm]⟩
  · obtain ⟨m, n, hm, hlt, hdist⟩ := h ε hε k
    exact ⟨m, n, hm, hm.trans hlt.le, hlt.ne, hdist⟩

/-- In any pseudometric space, if `f : X → Y` is uniformly continuous and `x` is pseudo-Cauchy,
then `f ∘ x` is pseudo-Cauchy. -/
theorem IsPseudoCauchy.comp_uniformContinuous {Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {x : ℕ → X} (hx : IsPseudoCauchy x) {f : X → Y}
    (hf : UniformContinuous f) : IsPseudoCauchy (f ∘ x) := by
  intro ε hε k
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  obtain ⟨m, n, hm, hn, hne, hdist⟩ := hx δ hδ k
  exact ⟨m, n, hm, hn, hne, hδ_unif hdist⟩

/-- Helper lemma: finite sum over `Finset` of continuous real functions is continuous. -/
private lemma continuous_sum_finset [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun y ↦ ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hg' : ∀ i ∈ s, Continuous (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : (fun y ↦ ∑ i ∈ insert a s, g i y) = fun y ↦ g a y + ∑ i ∈ s, g i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add (ih hg')

/-- Helper: given an injective sequence with no cluster point, every point `x n` is isolated
from `{x m | m ≠ n}`. -/
private lemma exists_pos_dist_avoiding_of_no_cluster [MetricSpace X]
    {x : ℕ → X} (hinj : Function.Injective x) (hno : ∀ c : X, ¬ MapClusterPt c atTop x) (n : ℕ) :
    ∃ r > 0, ∀ m : ℕ, m ≠ n → r ≤ dist (x m) (x n) := by
  classical
  by_contra hall
  push Not at hall
  have hcp : MapClusterPt (x n) atTop x := by
    rw [mapClusterPt_atTop_iff_frequently]
    intro ε hε N
    let F := (Finset.range N).erase n
    have hpos : ∃ δ > 0, δ ≤ ε ∧ ∀ m ∈ F, δ ≤ dist (x m) (x n) := by
      by_cases hne : F.Nonempty
      · refine ⟨min ε (F.inf' hne fun m ↦ dist (x m) (x n)), lt_min hε ?_, min_le_left _ _,
          fun m hm ↦ (min_le_right _ _).trans (Finset.inf'_le (fun j ↦ dist (x j) (x n)) hm)⟩
        rw [Finset.lt_inf'_iff]
        intro m hm
        exact dist_pos.mpr (hinj.ne (Finset.ne_of_mem_erase hm))
      · exact ⟨ε, hε, le_rfl, fun m hm ↦ absurd ⟨m, hm⟩ hne⟩
    obtain ⟨δ, hδ, hδε, havoid⟩ := hpos
    obtain ⟨m, hm_ne, hmdist⟩ := hall δ hδ
    have hm_ge : N ≤ m := by
      by_contra hlt
      push Not at hlt
      have hmF : m ∈ F := Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_range.mpr hlt⟩
      linarith [havoid m hmF]
    exact ⟨m, hm_ge, hmdist.trans_le hδε⟩
  exact hno (x n) hcp

/-- Helper: if an injective sequence has no cluster point and `s k ≤ 1 / (k + 3)`, then every
point has a small ball avoiding all `ball (x (b k)) (s k)` for `k ≥ N`. -/
private lemma exists_radius_finset_of_no_cluster [MetricSpace X] {x : ℕ → X}
    {b : ℕ → ℕ} (hb_strictMono : StrictMono b) {s : ℕ → ℝ}
    (hs_bound : ∀ k : ℕ, s k ≤ 1 / ((k : ℝ) + 3))
    (hno : ∀ c : X, ¬ MapClusterPt c atTop x) (y₀ : X) :
    ∃ δ > 0, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → Disjoint (ball y₀ δ) (ball (x (b k)) (s k)) := by
  have hnotcp : ¬ MapClusterPt y₀ atTop (x ∘ b) := fun hcp ↦
    hno y₀ (hcp.of_comp hb_strictMono.tendsto_atTop)
  rw [mapClusterPt_atTop_iff_frequently] at hnotcp
  push Not at hnotcp
  obtain ⟨η, hη, M, hM⟩ := hnotcp
  have hN_exists : ∃ N₀ : ℕ, 1 / ((N₀ : ℝ) + 3) < η / 2 := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / η)
    refine ⟨N₀, ?_⟩
    have hpos : (0 : ℝ) < (N₀ : ℝ) + 3 := by positivity
    rw [div_lt_iff₀ hpos]
    have hmul : 2 / η * (η / 2) = 1 := by field_simp
    nlinarith [mul_lt_mul_of_pos_right (by linarith : 2 / η < (N₀ : ℝ) + 3) (half_pos hη)]
  obtain ⟨N₀, hN₀⟩ := hN_exists
  refine ⟨η / 2, half_pos hη, max M N₀, fun k hk ↦ Set.disjoint_left.mpr fun z hzy₀ hzk ↦ ?_⟩
  have hkM : M ≤ k := (le_max_left _ _).trans hk
  have hkN₀ : N₀ ≤ k := (le_max_right _ _).trans hk
  have hxb_far : η ≤ dist (x (b k)) y₀ := by
    by_contra hlt
    push Not at hlt
    exact hM k hkM (mem_ball.mpr (by simpa [dist_comm] using hlt))
  have hsk_lt : s k < η / 2 := by
    have h1 : (N₀ : ℝ) + 3 ≤ (k : ℝ) + 3 := by exact_mod_cast Nat.add_le_add_right hkN₀ 3
    have h2 : 1 / ((k : ℝ) + 3) ≤ 1 / ((N₀ : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) h1
    exact ((hs_bound k).trans h2).trans_lt hN₀
  rw [mem_ball] at hzy₀ hzk
  rw [dist_comm z (x (b k))] at hzk
  have htri : dist (x (b k)) y₀ ≤ dist (x (b k)) z + dist z y₀ := dist_triangle _ _ _
  linarith

/-- Forward implication of Toader's theorem: in an Atsuji metric space, every injective
pseudo-Cauchy sequence clusters. -/
private theorem exists_mapClusterPt_of_isAtsujiSpace [MetricSpace X] (hX : IsAtsujiSpace X)
    {x : ℕ → X} (hinj : Function.Injective x) (hpc : IsPseudoCauchy x) :
    ∃ c : X, MapClusterPt c atTop x := by
  classical
  by_contra hno
  push Not at hno
  choose rad hrad_pos hrad_spec using exists_pos_dist_avoiding_of_no_cluster hinj hno
  let nextPair : ℕ → ℕ × ℕ → ℕ × ℕ := fun k p ↦
    let start := max p.1 p.2 + 1
    let h := hpc (1 / ((k : ℝ) + 1)) (by positivity) start
    (h.choose, h.choose_spec.choose)
  let seq : ℕ → ℕ × ℕ := Nat.rec (nextPair 0 (0, 0)) fun k prev ↦ nextPair (k + 1) prev
  let a : ℕ → ℕ := fun k ↦ (seq k).1
  let b : ℕ → ℕ := fun k ↦ (seq k).2
  have hseq_prop : ∀ k : ℕ,
      (∀ j < k, max (a j) (b j) < min (a k) (b k)) ∧
        a k ≠ b k ∧ dist (x (a k)) (x (b k)) < 1 / ((k : ℝ) + 1) := by
    intro k
    induction k with
    | zero =>
      dsimp [seq, nextPair, a, b]
      set h := hpc (1 / (((0 : ℕ) : ℝ) + 1)) (by positivity) (max (0 : ℕ) 0 + 1)
      have hspec := h.choose_spec.choose_spec
      refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_⟩
      simpa using And.intro hspec.2.2.1 hspec.2.2.2
    | succ k ih =>
      dsimp [seq, nextPair, a, b]
      set prev := seq k
      set start := max prev.1 prev.2 + 1
      set h := hpc (1 / (((k + 1 : ℕ) : ℝ) + 1)) (by positivity) start
      have hspec := h.choose_spec.choose_spec
      refine ⟨fun j hj ↦ ?_, fun heq ↦ hspec.2.2.1 heq, hspec.2.2.2⟩
      have hlt_start : max (a j) (b j) < start := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · have hprev := ih.1 j hjk
          exact hprev.trans_le
            (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (Nat.le_succ _)))
        · exact Nat.lt_succ_self _
      exact hlt_start.trans_le (le_min hspec.1 hspec.2.1)
  have ha_ne_b : ∀ k : ℕ, a k ≠ b k := fun k ↦ (hseq_prop k).2.1
  have hab_dist : ∀ k : ℕ, dist (x (a k)) (x (b k)) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ (hseq_prop k).2.2
  have hb_strictMono : StrictMono b := by
    intro i j hij
    have hlt := (hseq_prop j).1 i hij
    have h1 : b i ≤ max (a i) (b i) := le_max_right _ _
    have h2 : min (a j) (b j) ≤ b j := min_le_right _ _
    omega
  have hb_disjoint_a : ∀ i j : ℕ, a i ≠ b j := by
    intro i j heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hlt := (hseq_prop j).1 i hij
      have h1 : a i ≤ max (a i) (b i) := le_max_left _ _
      have h2 : min (a j) (b j) ≤ b j := min_le_right _ _
      omega
    · exact ha_ne_b i heq
    · have hlt := (hseq_prop i).1 j hji
      have h1 : b j ≤ max (a j) (b j) := le_max_right _ _
      have h2 : min (a i) (b i) ≤ a i := min_le_left _ _
      omega
  let s : ℕ → ℝ := fun k ↦ min (rad (b k) / 3) (1 / ((k : ℝ) + 3))
  have hs_pos : ∀ k : ℕ, 0 < s k :=
    fun k ↦ lt_min (by linarith [hrad_pos (b k)]) (by positivity)
  have hs_disj : ∀ j k : ℕ, j ≠ k →
      Disjoint (ball (x (b j)) (s j)) (ball (x (b k)) (s k)) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun z hzj hzk ↦ ?_
    have hbj_ne_bk : b j ≠ b k := hb_strictMono.injective.ne hjk
    have h1 := hrad_spec (b j) (b k) hbj_ne_bk.symm
    have h2 := hrad_spec (b k) (b j) hbj_ne_bk
    have htri : dist (x (b j)) (x (b k)) ≤ dist (x (b j)) z + dist z (x (b k)) :=
      dist_triangle _ _ _
    rw [mem_ball] at hzj hzk
    rw [dist_comm z (x (b j))] at hzj
    have hsj : s j ≤ rad (b j) / 3 := min_le_left _ _
    have hsk : s k ≤ rad (b k) / 3 := min_le_left _ _
    rw [dist_comm] at h1
    rcases le_total (rad (b j)) (rad (b k)) with hle | hle
    · linarith [hrad_pos (b k)]
    · linarith [hrad_pos (b j)]
  let φ : ℕ → X → ℝ := fun k y ↦ max (1 - dist y (x (b k)) / s k) 0
  have hφ_cont : ∀ k : ℕ, Continuous (φ k) := fun k ↦
    Continuous.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const (s k)))
      continuous_const
  have hφ_zero : ∀ k y, y ∉ ball (x (b k)) (s k) → φ k y = 0 := by
    intro k y hy
    rw [mem_ball, not_lt] at hy
    have hle : 1 ≤ dist y (x (b k)) / s k := (one_le_div (hs_pos k)).mpr hy
    exact max_eq_right (sub_nonpos.mpr hle)
  let f : X → ℝ := fun y ↦ if h : ∃ k : ℕ, y ∈ ball (x (b k)) (s k) then φ h.choose y else 0
  have hf_eq_of_mem : ∀ k y, y ∈ ball (x (b k)) (s k) → f y = φ k y := by
    intro k y hy
    have hex : ∃ m : ℕ, y ∈ ball (x (b m)) (s m) := ⟨k, hy⟩
    dsimp [f]
    rw [dite_eq_left hex]
    rcases eq_or_ne hex.choose k with hEq | hNe
    · rw [hEq]
    · exact False.elim ((Set.disjoint_left.mp (hs_disj _ _ hNe) hex.choose_spec) hy)
  have hf_eq_sum : ∀ N : ℕ, ∀ y : X,
      (∀ k : ℕ, N ≤ k → y ∉ ball (x (b k)) (s k)) →
      f y = ∑ k ∈ Finset.range N, φ k y := by
    intro N y havoid
    by_cases hex : ∃ k : ℕ, y ∈ ball (x (b k)) (s k)
    · obtain ⟨k, hk⟩ := hex
      have hk_lt : k < N := by
        by_contra hge
        push Not at hge
        exact havoid k hge hk
      rw [hf_eq_of_mem k y hk]
      symm
      refine Finset.sum_eq_single k ?_ ?_
      · intro j _ hjk
        refine hφ_zero j y fun hj ↦ ?_
        exact (Set.disjoint_left.mp (hs_disj j k hjk) hj) hk
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk_lt) hnot
    · dsimp [f]
      rw [dite_eq_right hex]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ hφ_zero j y fun hj ↦ hex ⟨j, hj⟩
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro y₀
    obtain ⟨δ, hδ, N, hdisj⟩ := exists_radius_finset_of_no_cluster hb_strictMono
      (fun k ↦ min_le_right _ _) hno y₀
    have hcont_sum : Continuous (fun y ↦ ∑ k ∈ Finset.range N, φ k y) :=
      continuous_sum_finset _ φ fun k _ ↦ hφ_cont k
    refine ContinuousAt.congr hcont_sum.continuousAt ?_
    refine Metric.eventually_nhds_iff.mpr
      ⟨δ, hδ, fun {y} hy ↦ (hf_eq_sum N y fun k hk hyk ↦ ?_).symm⟩
    exact (Set.disjoint_left.mp (hdisj k hk) (by simpa [mem_ball] using hy)) hyk
  have hf_xb : ∀ k : ℕ, f (x (b k)) = 1 := by
    intro k
    rw [hf_eq_of_mem k (x (b k)) (mem_ball_self (hs_pos k))]
    simp [φ]
  have hf_xa : ∀ k : ℕ, f (x (a k)) = 0 := by
    intro k
    by_cases hex : ∃ j : ℕ, x (a k) ∈ ball (x (b j)) (s j)
    · obtain ⟨j, hj⟩ := hex
      rw [mem_ball] at hj
      have hj_ne := hrad_spec (b j) (a k) (hb_disjoint_a k j)
      have hsj : s j ≤ rad (b j) / 3 := min_le_left _ _
      linarith [hrad_pos (b j)]
    · dsimp [f]
      exact dite_eq_right hex
  have hunif : UniformContinuous f := hX f hf_cont
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp hunif (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hdist_lt : dist (x (a k)) (x (b k)) < δ := (hab_dist k).trans hk
  have hval := hδ_spec hdist_lt
  rw [hf_xa k, hf_xb k, Real.dist_eq, zero_sub, abs_neg, abs_of_pos zero_lt_one] at hval
  linarith

/-- Disjoint index extraction for a non-clustering pair of sequences whose distances tend to `0`:
inductively extracts strictly increasing `idx : ℕ → ℕ` such that the points
`p (idx 0), q (idx 0), p (idx 1), q (idx 1), ...` are pairwise distinct. -/
private lemma exists_disjoint_pair_subseq {p q : ℕ → X}
    (hp_ne_q : ∀ n : ℕ, p n ≠ q n) (havoid : ∀ S : Finset X, ∃ N : ℕ, ∀ n ≥ N,
      p n ∉ S ∧ q n ∉ S) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧
      Function.Injective (fun m : ℕ ↦ if m % 2 = 0 then p (idx (m / 2)) else q (idx (m / 2))) := by
  classical
  let step : (ℕ × Finset X) → ℕ × Finset X := fun st ↦
    let N := (havoid st.2).choose
    let i := max (st.1 + 1) N
    (i, insert (p i) (insert (q i) st.2))
  let recState : ℕ → ℕ × Finset X := Nat.rec (step (0, ∅)) fun _ prev ↦ step prev
  let idx : ℕ → ℕ := fun k ↦ (recState k).1
  have hstep_fst : ∀ st : ℕ × Finset X, (step st).1 ≥ st.1 + 1 ∧
      p (step st).1 ∉ st.2 ∧ q (step st).1 ∉ st.2 ∧
      (step st).2 = insert (p (step st).1) (insert (q (step st).1) st.2) := by
    intro st
    dsimp [step]
    set N := (havoid st.2).choose
    have hN := (havoid st.2).choose_spec (max (st.1 + 1) N) (le_max_right _ _)
    exact ⟨le_max_left _ _, hN.1, hN.2, rfl⟩
  have hrec_spec : ∀ k : ℕ,
      (∀ j < k, idx j < idx k) ∧
      (∀ j < k, p (idx j) ∈ (recState k).2 ∧ q (idx j) ∈ (recState k).2) ∧
      p (idx k) ∈ (recState k).2 ∧ q (idx k) ∈ (recState k).2 ∧
      (∀ j < k, p (idx k) ≠ p (idx j) ∧ p (idx k) ≠ q (idx j) ∧
        q (idx k) ≠ p (idx j) ∧ q (idx k) ≠ q (idx j)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j),
        fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_, ?_,
        fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      · have hs := (hstep_fst (0, ∅)).2.2.2
        change p (step (0, ∅)).1 ∈ (step (0, ∅)).2
        rw [hs]
        exact Finset.mem_insert_self _ _
      · have hs := (hstep_fst (0, ∅)).2.2.2
        change q (step (0, ∅)).1 ∈ (step (0, ∅)).2
        rw [hs]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    | succ k ih =>
      have hs := hstep_fst (recState k)
      have hidx_eq : idx (k + 1) = (step (recState k)).1 := rfl
      have hset_eq : (recState (k + 1)).2 = (step (recState k)).2 := rfl
      have hlt_k : idx k < idx (k + 1) := by
        rw [hidx_eq]
        exact hs.1
      have hlt_all : ∀ j < k + 1, idx j < idx (k + 1) := fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · exact (ih.1 j hjk).trans hlt_k
        · exact hlt_k
      have hmem_prev : ∀ j < k + 1, p (idx j) ∈ (recState k).2 ∧ q (idx j) ∈ (recState k).2 := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · exact ih.2.1 j hjk
        · exact ⟨ih.2.2.1, ih.2.2.2.1⟩
      refine ⟨hlt_all, fun j hj ↦ ?_, ?_, ?_, fun j hj ↦ ?_⟩
      · rw [hset_eq, hs.2.2.2]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hmem_prev j hj).1),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hmem_prev j hj).2)⟩
      · rw [hset_eq, hs.2.2.2, hidx_eq]
        exact Finset.mem_insert_self _ _
      · rw [hset_eq, hs.2.2.2, hidx_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hp_not : p (idx (k + 1)) ∉ (recState k).2 := hidx_eq ▸ hs.2.1
        have hq_not : q (idx (k + 1)) ∉ (recState k).2 := hidx_eq ▸ hs.2.2.1
        refine ⟨fun heq ↦ hp_not (heq ▸ (hmem_prev j hj).1),
          fun heq ↦ hp_not (heq ▸ (hmem_prev j hj).2),
          fun heq ↦ hq_not (heq ▸ (hmem_prev j hj).1),
          fun heq ↦ hq_not (heq ▸ (hmem_prev j hj).2)⟩
  refine ⟨idx, fun i j hij ↦ (hrec_spec j).1 i hij, ?_⟩
  intro m₁ m₂ heq
  have hmod1 : m₁ % 2 = 0 ∨ m₁ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₁
  have hmod2 : m₂ % 2 = 0 ∨ m₂ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₂
  rcases lt_trichotomy (m₁ / 2) (m₂ / 2) with hlt | hdiv | hgt
  · have hsep := (hrec_spec (m₂ / 2)).2.2.2.2 (m₁ / 2) hlt
    rcases hmod1 with hm1 | hm1 <;> rcases hmod2 with hm2 | hm2 <;>
      simp only [hm1, hm2, ↓reduceIte, Nat.one_ne_zero] at heq
    · exact absurd heq.symm hsep.1
    · exact absurd heq.symm hsep.2.2.1
    · exact absurd heq.symm hsep.2.1
    · exact absurd heq.symm hsep.2.2.2
  · have heq' : (if m₁ % 2 = 0 then p (idx (m₁ / 2)) else q (idx (m₁ / 2))) =
        (if m₂ % 2 = 0 then p (idx (m₁ / 2)) else q (idx (m₁ / 2))) := by
      simpa [hdiv] using heq
    rcases hmod1 with hm1 | hm1 <;> rcases hmod2 with hm2 | hm2 <;>
      simp only [hm1, hm2, ↓reduceIte, Nat.one_ne_zero] at heq'
    · omega
    · exact absurd heq' (hp_ne_q (idx (m₁ / 2)))
    · exact absurd heq'.symm (hp_ne_q (idx (m₁ / 2)))
    · omega
  · have hsep := (hrec_spec (m₁ / 2)).2.2.2.2 (m₂ / 2) hgt
    rcases hmod1 with hm1 | hm1 <;> rcases hmod2 with hm2 | hm2 <;>
      simp only [hm1, hm2, ↓reduceIte, Nat.one_ne_zero] at heq
    · exact absurd heq hsep.1
    · exact absurd heq hsep.2.1
    · exact absurd heq hsep.2.2.1
    · exact absurd heq hsep.2.2.2

/-- Backward implication of Toader's theorem: if every injective pseudo-Cauchy sequence clusters,
then `X` is an Atsuji space. -/
private theorem isAtsujiSpace_of_forall_injective_isPseudoCauchy [MetricSpace X]
    (hX : ∀ x : ℕ → X, Function.Injective x → IsPseudoCauchy x → ∃ c : X, MapClusterPt c atTop x) :
    IsAtsujiSpace X := by
  classical
  intro f hf
  by_contra hnot
  rw [Metric.uniformContinuous_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  choose p q hpq_dist hfpq using fun n : ℕ ↦ hex (1 / ((n : ℝ) + 1)) (by positivity)
  have hp_ne_q : ∀ n : ℕ, p n ≠ q n := by
    intro n heq
    have hfdiff := hfpq n
    rw [heq, dist_self] at hfdiff
    linarith
  have hp_no_cp : ∀ c : X, ¬ MapClusterPt c atTop p := by
    intro c hcp
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨n, hn, hpn_ball⟩ :=
      mapClusterPt_atTop_iff_frequently.mp hcp (δ / 2) (half_pos hδ) N₁
    rw [mem_ball] at hpn_ball
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : dist (p n) (q n) < δ / 2 := (hpq_dist n).trans (h1.trans_lt hN₁)
    have hq_ball : dist (q n) c < δ := by
      calc
        dist (q n) c ≤ dist (q n) (p n) + dist (p n) c := dist_triangle _ _ _
        _ = dist (p n) (q n) + dist (p n) c := by rw [dist_comm]
        _ < δ / 2 + δ / 2 := add_lt_add h2 hpn_ball
        _ = δ := add_halves δ
    have hfp : dist (f (p n)) (f c) < ε / 2 := hδ_ball (hpn_ball.trans (half_lt_self hδ))
    have hfq : dist (f (q n)) (f c) < ε / 2 := hδ_ball hq_ball
    have htri : dist (f (p n)) (f (q n)) ≤ dist (f (p n)) (f c) + dist (f c) (f (q n)) :=
      dist_triangle _ _ _
    rw [dist_comm (f c) (f (q n))] at htri
    linarith [hfpq n]
  have hq_no_cp : ∀ c : X, ¬ MapClusterPt c atTop q := by
    intro c hcp
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨n, hn, hqn_ball⟩ :=
      mapClusterPt_atTop_iff_frequently.mp hcp (δ / 2) (half_pos hδ) N₁
    rw [mem_ball] at hqn_ball
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : dist (p n) (q n) < δ / 2 := (hpq_dist n).trans (h1.trans_lt hN₁)
    have hp_ball : dist (p n) c < δ := by
      calc
        dist (p n) c ≤ dist (p n) (q n) + dist (q n) c := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add h2 hqn_ball
        _ = δ := add_halves δ
    have hfp : dist (f (p n)) (f c) < ε / 2 := hδ_ball hp_ball
    have hfq : dist (f (q n)) (f c) < ε / 2 := hδ_ball (hqn_ball.trans (half_lt_self hδ))
    have htri : dist (f (p n)) (f (q n)) ≤ dist (f (p n)) (f c) + dist (f c) (f (q n)) :=
      dist_triangle _ _ _
    rw [dist_comm (f c) (f (q n))] at htri
    linarith [hfpq n]
  have havoid_seq : ∀ (u : ℕ → X) (_ : ∀ c : X, ¬ MapClusterPt c atTop u) (c : X),
      ∃ N : ℕ, ∀ n ≥ N, u n ≠ c := by
    intro u huno c
    by_contra hno
    push Not at hno
    refine huno c (mapClusterPt_atTop_iff_frequently.mpr fun r hr N ↦ ?_)
    obtain ⟨n, hn, heq⟩ := hno N
    exact ⟨n, hn, heq ▸ mem_ball_self hr⟩
  have havoid : ∀ S : Finset X, ∃ N : ℕ, ∀ n ≥ N, p n ∉ S ∧ q n ∉ S := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ ↦ ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩⟩
    | insert c s _ ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      obtain ⟨Np, hNp⟩ := havoid_seq p hp_no_cp c
      obtain ⟨Nq, hNq⟩ := havoid_seq q hq_no_cp c
      refine ⟨max N₁ (max Np Nq), fun n hn ↦ ?_⟩
      have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
      have hnp : Np ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have hnq : Nq ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
      exact ⟨⟨hNp n hnp, (hN₁ n hn1).1⟩, ⟨hNq n hnq, (hN₁ n hn1).2⟩⟩
  obtain ⟨idx, hidx_mono, hz_inj⟩ := exists_disjoint_pair_subseq hp_ne_q havoid
  let z : ℕ → X := fun m ↦ if m % 2 = 0 then p (idx (m / 2)) else q (idx (m / 2))
  have hz_pc : IsPseudoCauchy z := by
    intro δ hδ k
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    let r := max k K
    refine ⟨2 * r, 2 * r + 1, by omega, by omega, by omega, ?_⟩
    have hmod0 : (2 * r) % 2 = 0 := by omega
    have hmod1 : (2 * r + 1) % 2 = 1 := by omega
    have hdiv0 : (2 * r) / 2 = r := by omega
    have hdiv1 : (2 * r + 1) / 2 = r := by omega
    have hz0 : z (2 * r) = p (idx r) := by simp [z, hmod0, hdiv0]
    have hz1 : z (2 * r + 1) = q (idx r) := by simp [z, hmod1, hdiv1]
    rw [hz0, hz1]
    have hr_le : K ≤ idx r := (le_max_right k K).trans (hidx_mono.id_le r)
    have hk_le : 1 / ((idx r : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hr_le 1)
    exact (hpq_dist (idx r)).trans (hk_le.trans_lt hK)
  obtain ⟨c, hc⟩ := hX z hz_inj hz_pc
  have hcp_or : MapClusterPt c atTop (p ∘ idx) ∨ MapClusterPt c atTop (q ∘ idx) := by
    by_contra hneither
    push Not at hneither
    rw [mapClusterPt_atTop_iff_frequently, mapClusterPt_atTop_iff_frequently] at hneither
    push Not at hneither
    obtain ⟨⟨δ₁, hδ₁, N₁, hN₁⟩, ⟨δ₂, hδ₂, N₂, hN₂⟩⟩ := hneither
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨m, hm, hzm⟩ :=
      mapClusterPt_atTop_iff_frequently.mp hc δ hδ (2 * max N₁ N₂)
    have hmr : max N₁ N₂ ≤ m / 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have hp_mem : p (idx (m / 2)) ∈ ball c δ₁ := by
        have hzm' : z m ∈ ball c δ := hzm
        simp only [z, hm0, ↓reduceIte] at hzm'
        exact ball_subset_ball (min_le_left _ _) hzm'
      exact hN₁ (m / 2) ((le_max_left _ _).trans hmr) hp_mem
    · have hq_mem : q (idx (m / 2)) ∈ ball c δ₂ := by
        have hzm' : z m ∈ ball c δ := hzm
        simp only [z, hm1, ↓reduceIte, Nat.one_ne_zero] at hzm'
        exact ball_subset_ball (min_le_right _ _) hzm'
      exact hN₂ (m / 2) ((le_max_right _ _).trans hmr) hq_mem
  rcases hcp_or with hcp_p | hcp_q
  · exact hp_no_cp c (hcp_p.of_comp hidx_mono.tendsto_atTop)
  · exact hq_no_cp c (hcp_q.of_comp hidx_mono.tendsto_atTop)

/-- **Toader's characterization**: a metric space `X` is an Atsuji (Lebesgue) space iff every
pseudo-Cauchy sequence in `X` having pairwise distinct terms has a cluster point in `X`. -/
theorem isAtsujiSpace_iff_forall_injective_isPseudoCauchy [MetricSpace X] :
    IsAtsujiSpace X ↔
      ∀ x : ℕ → X, Function.Injective x → IsPseudoCauchy x → ∃ c : X, MapClusterPt c atTop x :=
  ⟨fun hX _ hinj hpc ↦ exists_mapClusterPt_of_isAtsujiSpace hX hinj hpc,
    isAtsujiSpace_of_forall_injective_isPseudoCauchy⟩

end AtsujiAndPseudoCauchy

section GCompleteness

variable {X : Type*}

/-- A sequence `x : ℕ → X` is *$G$-Cauchy* (Gregori–Miñana–Roig–Sapena) if
`dist (x (n + p)) (x n)` tends to `0` as `n → ∞` for every `p : ℕ`. -/
def IsGCauchySeq [Dist X] (x : ℕ → X) : Prop :=
  ∀ p : ℕ, Tendsto (fun n ↦ dist (x (n + p)) (x n)) atTop (𝓝 0)

lemma isGCauchySeq_def [Dist X] (x : ℕ → X) :
    IsGCauchySeq x = (∀ p : ℕ, Tendsto (fun n ↦ dist (x (n + p)) (x n)) atTop (𝓝 0)) := rfl

@[grind =]
lemma isGCauchySeq_iff [Dist X] {x : ℕ → X} :
    IsGCauchySeq x ↔ ∀ p : ℕ, Tendsto (fun n ↦ dist (x (n + p)) (x n)) atTop (𝓝 0) := Iff.rfl

/-- Equivalent one-step characterization of `IsGCauchySeq` in a pseudometric space:
`x` is $G$-Cauchy iff `dist (x (n + 1)) (x n) → 0`. -/
theorem isGCauchySeq_iff_tendsto_succ [PseudoMetricSpace X] {x : ℕ → X} :
    IsGCauchySeq x ↔ Tendsto (fun n ↦ dist (x (n + 1)) (x n)) atTop (𝓝 0) := by
  refine ⟨fun h ↦ h 1, fun h p ↦ ?_⟩
  induction p with
  | zero =>
    simp [dist_self]
  | succ p ih =>
    rw [Metric.tendsto_atTop] at ih h ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := ih (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := h (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 : dist (x (n + p)) (x n) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₁ n ((le_max_left _ _).trans hn)
    have h2 : dist (x (n + p + 1)) (x (n + p)) < ε / 2 := by
      have hn' : N₂ ≤ n + p := ((le_max_right N₁ N₂).trans hn).trans (Nat.le_add_right n p)
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₂ (n + p) hn'
    have htri : dist (x (n + (p + 1))) (x n) ≤
        dist (x (n + p + 1)) (x (n + p)) + dist (x (n + p)) (x n) := by
      simpa [Nat.add_assoc] using dist_triangle (x (n + p + 1)) (x (n + p)) (x n)
    have hlt : dist (x (n + (p + 1))) (x n) < ε := by linarith
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hlt

/-- Sequential `ε-N` form of `IsGCauchySeq`. -/
theorem isGCauchySeq_iff_forall_lt [PseudoMetricSpace X] {x : ℕ → X} :
    IsGCauchySeq x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (x n) (x (n + 1)) < ε := by
  rw [isGCauchySeq_iff_tendsto_succ, Metric.tendsto_atTop]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]

/-- Every Cauchy sequence in a pseudometric space is $G$-Cauchy. -/
theorem _root_.CauchySeq.isGCauchySeq [PseudoMetricSpace X] {x : ℕ → X} (hx : CauchySeq x) :
    IsGCauchySeq x := by
  rw [isGCauchySeq_iff_forall_lt]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx ε hε
  exact ⟨N, fun n hn ↦ hN n hn (n + 1) (hn.trans (Nat.le_succ n))⟩

/-- A pseudometric space `X` is *strong $G$-complete* if every $G$-Cauchy sequence in `X`
converges. -/
def IsStrongGCompleteSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ⦃x : ℕ → X⦄, IsGCauchySeq x → ∃ c : X, Tendsto x atTop (𝓝 c)

lemma isStrongGCompleteSpace_def (X : Type*) [PseudoMetricSpace X] :
    IsStrongGCompleteSpace X =
      (∀ ⦃x : ℕ → X⦄, IsGCauchySeq x → ∃ c : X, Tendsto x atTop (𝓝 c)) := rfl

@[simp, grind =]
lemma isStrongGCompleteSpace_iff [PseudoMetricSpace X] :
    IsStrongGCompleteSpace X ↔
      ∀ ⦃x : ℕ → X⦄, IsGCauchySeq x → ∃ c : X, Tendsto x atTop (𝓝 c) := Iff.rfl

/-- A pseudometric space `X` is *weak $G$-complete* (Gregori–Miñana–Roig–Sapena) if every
$G$-Cauchy sequence in `X` has a cluster point in `X`. -/
def IsWeakGCompleteSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ⦃x : ℕ → X⦄, IsGCauchySeq x → ∃ c : X, MapClusterPt c atTop x

lemma isWeakGCompleteSpace_def (X : Type*) [PseudoMetricSpace X] :
    IsWeakGCompleteSpace X =
      (∀ ⦃x : ℕ → X⦄, IsGCauchySeq x → ∃ c : X, MapClusterPt c atTop x) := rfl

@[simp, grind =]
lemma isWeakGCompleteSpace_iff [PseudoMetricSpace X] :
    IsWeakGCompleteSpace X ↔
      ∀ ⦃x : ℕ → X⦄, IsGCauchySeq x → ∃ c : X, MapClusterPt c atTop x := Iff.rfl

/-- Strong $G$-completeness implies weak $G$-completeness. -/
theorem IsStrongGCompleteSpace.isWeakGCompleteSpace [PseudoMetricSpace X]
    (h : IsStrongGCompleteSpace X) : IsWeakGCompleteSpace X := fun _ hx ↦
  let ⟨c, hc⟩ := h hx
  ⟨c, hc.mapClusterPt⟩

/-- Every weak $G$-complete metric space is complete. -/
theorem IsWeakGCompleteSpace.completeSpace [PseudoMetricSpace X] (h : IsWeakGCompleteSpace X) :
    CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := h hx.isGCauchySeq
  exact ⟨c, le_nhds_of_cauchy_adhp hx hc⟩

/-- In an Atsuji metric space, every $G$-Cauchy sequence has a cluster point. -/
theorem IsAtsujiSpace.isWeakGCompleteSpace [MetricSpace X] (hX : IsAtsujiSpace X) :
    IsWeakGCompleteSpace X := by
  classical
  intro x hx
  by_cases hrep : ∃ c : X, ∀ N : ℕ, ∃ n ≥ N, x n = c
  · obtain ⟨c, hc⟩ := hrep
    refine ⟨c, mapClusterPt_atTop_iff_frequently.mpr fun ε hε N ↦ ?_⟩
    obtain ⟨n, hn, rfl⟩ := hc N
    exact ⟨n, hn, mem_ball_self hε⟩
  · push Not at hrep
    by_cases hne_inf : ∃ N : ℕ, ∀ n ≥ N, x n = x (n + 1)
    · obtain ⟨N, hN⟩ := hne_inf
      have hconst : ∀ n ≥ N, x n = x N := by
        intro n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, ← hN (N + k) (Nat.le_add_right N k)]
          exact ih (Nat.le_add_right N k)
      refine ⟨x N, mapClusterPt_atTop_iff_frequently.mpr fun ε hε M ↦ ?_⟩
      exact ⟨max M N, le_max_left _ _,
        by rw [hconst _ (le_max_right _ _)]; exact mem_ball_self hε⟩
    · push Not at hne_inf
      have havoid_fin : ∀ S : Finset X, ∃ N : ℕ, ∀ n ≥ N, x n ∉ S := by
        intro S
        induction S using Finset.induction_on with
        | empty => exact ⟨0, fun _ _ ↦ Finset.notMem_empty _⟩
        | insert a s _ ih =>
          obtain ⟨N₁, hN₁⟩ := ih
          obtain ⟨N₂, hN₂⟩ := hrep a
          exact ⟨max N₁ N₂, fun n hn ↦ by
            rw [Finset.mem_insert, not_or]
            exact ⟨hN₂ n ((le_max_right _ _).trans hn),
              hN₁ n ((le_max_left _ _).trans hn)⟩⟩
      have hpick : ∀ (k N₀ : ℕ) (S : Finset X), ∃ n ≥ N₀,
          x n ∉ S ∧ x (n + 1) ∉ S ∧ x n ≠ x (n + 1) ∧
            dist (x n) (x (n + 1)) < 1 / ((k : ℝ) + 1) := by
        intro k N₀ S
        obtain ⟨N₁, hN₁⟩ := havoid_fin S
        obtain ⟨N₂, hN₂⟩ := isGCauchySeq_iff_forall_lt.mp hx (1 / ((k : ℝ) + 1)) (by positivity)
        obtain ⟨n, hn, hne⟩ := hne_inf (max N₀ (max N₁ N₂))
        have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
        have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        exact ⟨n, hn0, hN₁ n hn1, hN₁ (n + 1) (hn1.trans (Nat.le_succ n)), hne, hN₂ n hn2⟩
      let step : ℕ → (ℕ × Finset X) → ℕ × Finset X := fun k st ↦
        let h := hpick k (st.1 + 2) st.2
        (h.choose, insert (x h.choose) (insert (x (h.choose + 1)) st.2))
      let recState : ℕ → ℕ × Finset X :=
        Nat.rec (step 0 (0, ∅)) fun k prev ↦ step (k + 1) prev
      let idx : ℕ → ℕ := fun k ↦ (recState k).1
      have hrec_spec : ∀ k : ℕ,
          (∀ j < k, idx j + 1 < idx k) ∧
          (∀ j < k, x (idx j) ∈ (recState k).2 ∧ x (idx j + 1) ∈ (recState k).2) ∧
          x (idx k) ∈ (recState k).2 ∧ x (idx k + 1) ∈ (recState k).2 ∧
          x (idx k) ≠ x (idx k + 1) ∧
          dist (x (idx k)) (x (idx k + 1)) < 1 / ((k : ℝ) + 1) ∧
          (∀ j < k, x (idx k) ≠ x (idx j) ∧ x (idx k) ≠ x (idx j + 1) ∧
            x (idx k + 1) ≠ x (idx j) ∧ x (idx k + 1) ≠ x (idx j + 1)) := by
        intro k
        induction k with
        | zero =>
          have hs := (hpick 0 2 ∅).choose_spec
          have hidx0 : idx 0 = (hpick 0 2 ∅).choose := rfl
          have hset0 : (recState 0).2 =
              insert (x (idx 0)) (insert (x (idx 0 + 1)) ∅) := rfl
          refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j),
            fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_, ?_,
            hidx0 ▸ hs.2.2.2.1, hidx0 ▸ hs.2.2.2.2, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
          · rw [hset0]; exact Finset.mem_insert_self _ _
          · rw [hset0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        | succ k ih =>
          have hs := (hpick (k + 1) ((recState k).1 + 2) (recState k).2).choose_spec
          have hidx1 : idx (k + 1) = (hpick (k + 1) ((recState k).1 + 2) (recState k).2).choose :=
            rfl
          have hset1 : (recState (k + 1)).2 =
              insert (x (idx (k + 1))) (insert (x (idx (k + 1) + 1)) (recState k).2) := rfl
          have hstep_lt : idx k + 1 < idx (k + 1) := by
            have hle : idx k + 2 ≤ idx (k + 1) := hidx1 ▸ hs.1
            omega
          have hlt_all : ∀ j < k + 1, idx j + 1 < idx (k + 1) := fun j hj ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
            · exact lt_trans (ih.1 j hjk) (Nat.lt_trans (Nat.lt_succ_self _) hstep_lt)
            · exact hstep_lt
          have hmem_prev : ∀ j < k + 1,
              x (idx j) ∈ (recState k).2 ∧ x (idx j + 1) ∈ (recState k).2 := by
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
            · exact ih.2.1 j hjk
            · exact ⟨ih.2.2.1, ih.2.2.2.1⟩
          refine ⟨hlt_all, fun j hj ↦ ?_, ?_, ?_, hidx1 ▸ hs.2.2.2.1, hidx1 ▸ hs.2.2.2.2,
            fun j hj ↦ ?_⟩
          · rw [hset1]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hmem_prev j hj).1),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hmem_prev j hj).2)⟩
          · rw [hset1]; exact Finset.mem_insert_self _ _
          · rw [hset1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hnot1 : x (idx (k + 1)) ∉ (recState k).2 := hidx1 ▸ hs.2.1
            have hnot2 : x (idx (k + 1) + 1) ∉ (recState k).2 := hidx1 ▸ hs.2.2.1
            refine ⟨fun h ↦ hnot1 (h ▸ (hmem_prev j hj).1),
              fun h ↦ hnot1 (h ▸ (hmem_prev j hj).2),
              fun h ↦ hnot2 (h ▸ (hmem_prev j hj).1),
              fun h ↦ hnot2 (h ▸ (hmem_prev j hj).2)⟩
      let φ : ℕ → ℕ := fun m ↦ if m % 2 = 0 then idx (m / 2) else idx (m / 2) + 1
      have hφ_strictMono : StrictMono φ := by
        refine strictMono_nat_of_lt_succ fun m ↦ ?_
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm
        · have hm1 : (m + 1) % 2 = 1 := by omega
          have hd1 : (m + 1) / 2 = m / 2 := by omega
          simp only [φ, hm, hm1, hd1, ↓reduceIte, Nat.one_ne_zero]
          exact Nat.lt_succ_self _
        · have hm1 : (m + 1) % 2 = 0 := by omega
          have hd1 : (m + 1) / 2 = m / 2 + 1 := by omega
          simp only [φ, hm, hm1, hd1, ↓reduceIte, Nat.one_ne_zero]
          have hlt := (hrec_spec (m / 2 + 1)).1 (m / 2) (Nat.lt_succ_self _)
          exact hlt
      have hy_inj : Function.Injective (x ∘ φ) := by
        intro m₁ m₂ heq
        have hmod1 : m₁ % 2 = 0 ∨ m₁ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₁
        have hmod2 : m₂ % 2 = 0 ∨ m₂ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₂
        rcases lt_trichotomy (m₁ / 2) (m₂ / 2) with hlt | hdiv | hgt
        · have hsep := (hrec_spec (m₂ / 2)).2.2.2.2.2.2 (m₁ / 2) hlt
          rcases hmod1 with hm1 | hm1 <;> rcases hmod2 with hm2 | hm2 <;>
            simp only [Function.comp_apply, φ, hm1, hm2, ↓reduceIte, Nat.one_ne_zero] at heq
          · exact absurd heq.symm hsep.1
          · exact absurd heq.symm hsep.2.2.1
          · exact absurd heq.symm hsep.2.1
          · exact absurd heq.symm hsep.2.2.2
        · have heq' : x (if m₁ % 2 = 0 then idx (m₁ / 2) else idx (m₁ / 2) + 1) =
              x (if m₂ % 2 = 0 then idx (m₁ / 2) else idx (m₁ / 2) + 1) := by
            simpa [Function.comp_apply, φ, hdiv] using heq
          have hne := (hrec_spec (m₁ / 2)).2.2.2.2.1
          rcases hmod1 with hm1 | hm1 <;> rcases hmod2 with hm2 | hm2 <;>
            simp only [hm1, hm2, ↓reduceIte, Nat.one_ne_zero] at heq'
          · omega
          · exact absurd heq' hne
          · exact absurd heq'.symm hne
          · omega
        · have hsep := (hrec_spec (m₁ / 2)).2.2.2.2.2.2 (m₂ / 2) hgt
          rcases hmod1 with hm1 | hm1 <;> rcases hmod2 with hm2 | hm2 <;>
            simp only [Function.comp_apply, φ, hm1, hm2, ↓reduceIte, Nat.one_ne_zero] at heq
          · exact absurd heq hsep.1
          · exact absurd heq hsep.2.1
          · exact absurd heq hsep.2.2.1
          · exact absurd heq hsep.2.2.2
      have hy_pc : IsPseudoCauchy (x ∘ φ) := by
        intro ε hε k
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        let r := max k K
        refine ⟨2 * r, 2 * r + 1, by omega, by omega, by omega, ?_⟩
        have hmod0 : (2 * r) % 2 = 0 := by omega
        have hmod1 : (2 * r + 1) % 2 = 1 := by omega
        have hdiv0 : (2 * r) / 2 = r := by omega
        have hdiv1 : (2 * r + 1) / 2 = r := by omega
        have h1 : (x ∘ φ) (2 * r) = x (idx r) := by simp [φ, hmod0, hdiv0]
        have h2 : (x ∘ φ) (2 * r + 1) = x (idx r + 1) := by simp [φ, hmod1, hdiv1]
        rw [h1, h2]
        have hr_le : K ≤ r := le_max_right _ _
        have hk_le : 1 / ((r : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hr_le 1)
        exact (hrec_spec r).2.2.2.2.2.1.trans (hk_le.trans_lt hK)
      obtain ⟨c, hc⟩ := exists_mapClusterPt_of_isAtsujiSpace hX hy_inj hy_pc
      exact ⟨c, hc.of_comp hφ_strictMono.tendsto_atTop⟩

/-- Every compact pseudometric space is weak $G$-complete. -/
theorem _root_.CompactSpace.isWeakGCompleteSpace [MetricSpace X] [CompactSpace X] :
    IsWeakGCompleteSpace X :=
  (CompactSpace.isAtsujiSpace).isWeakGCompleteSpace

end GCompleteness

section Witnesses

/-- On the compact unit interval `[0, 1] ⊂ ℝ`, strong $G$-completeness fails: the slow cosine
walk `x n = (1 + cos (∑ k ∈ Finset.range n, 1 / (k + 1))) / 2` is $G$-Cauchy yet visits both
`[3 / 4, 1]` and `[0, 1 / 4]` infinitely often and therefore cannot converge. -/
theorem not_isStrongGCompleteSpace_Icc_zero_one :
    ¬ IsStrongGCompleteSpace (Set.Icc (0 : ℝ) 1) := by
  intro hstrong
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)
  have hs_succ : ∀ n : ℕ, s (n + 1) = s n + 1 / ((n : ℝ) + 1) := fun n ↦
    Finset.sum_range_succ (fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)) n
  have hs_mem : ∀ n : ℕ, ((1 + Real.cos (s n)) / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    have hcos : -1 ≤ Real.cos (s n) ∧ Real.cos (s n) ≤ 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    constructor <;> linarith
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨(1 + Real.cos (s n)) / 2, hs_mem n⟩
  have hx_gc : IsGCauchySeq x := by
    rw [isGCauchySeq_iff_forall_lt]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist_coe : dist (x n) (x (n + 1)) = |((x n : ℝ) - (x (n + 1) : ℝ))| := rfl
    rw [hdist_coe]
    have hdiff : ((x n : ℝ) - (x (n + 1) : ℝ)) = (Real.cos (s n) - Real.cos (s (n + 1))) / 2 := by
      dsimp [x]; ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcos_le := Real.abs_cos_sub_cos_le (s n) (s (n + 1))
    have hs_diff : |s n - s (n + 1)| = 1 / ((n : ℝ) + 1) := by
      rw [hs_succ, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hlt : 1 / ((n : ℝ) + 1) < ε := h1.trans_lt hN
    linarith
  obtain ⟨c, hc⟩ := hstrong hx_gc
  have hc_real : Tendsto (fun n ↦ (x n : ℝ)) atTop (𝓝 (c : ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hc
  have hs_tendsto : Tendsto s atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hhit : ∀ (M : ℕ) (offset : ℝ), ∃ n ≥ M, ∃ m : ℕ,
      |s n - ((m : ℝ) * (2 * Real.pi) + offset)| ≤ 1 / 3 := by
    classical
    intro M offset
    let M' := max M 2
    obtain ⟨m, hm⟩ := exists_nat_gt ((s M' - offset) / (2 * Real.pi))
    let target : ℝ := (m : ℝ) * (2 * Real.pi) + offset
    have htarget_gt : s M' < target := by
      have hmul : s M' - offset < (m : ℝ) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp hm
      dsimp [target]
      linarith
    have hex_min : ∃ n, M' ≤ n ∧ target ≤ s n := by
      obtain ⟨B, hB⟩ := (Filter.tendsto_atTop.mp hs_tendsto target).exists_forall_of_atTop
      exact ⟨max M' B, le_max_left _ _, hB _ (le_max_right _ _)⟩
    let n₀ := Nat.find hex_min
    have hn₀_spec : M' ≤ n₀ ∧ target ≤ s n₀ := Nat.find_spec hex_min
    have hn₀_gt : M' < n₀ := by
      rcases eq_or_lt_of_le hn₀_spec.1 with heq | hlt
      · exfalso; rw [← heq] at hn₀_spec; linarith [hn₀_spec.2]
      · exact hlt
    have hn₀_pos : 1 ≤ n₀ := Nat.one_le_of_lt hn₀_gt
    have hn₀_prev_lt : s (n₀ - 1) < target := by
      by_contra hge
      push Not at hge
      exact Nat.find_min hex_min (Nat.sub_lt hn₀_pos zero_lt_one) ⟨Nat.le_pred_of_lt hn₀_gt, hge⟩
    have hstep_sn : s n₀ - s (n₀ - 1) = 1 / (((n₀ - 1 : ℕ) : ℝ) + 1) := by
      have hsucc : s n₀ = s (n₀ - 1) + 1 / (((n₀ - 1 : ℕ) : ℝ) + 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn₀_pos, hs_succ]
      linarith
    have hge3 : 3 ≤ n₀ := lt_of_le_of_lt (le_max_right M 2) hn₀_gt
    have hstep_le : 1 / (((n₀ - 1 : ℕ) : ℝ) + 1) ≤ 1 / 3 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      have hsub : 2 ≤ n₀ - 1 := by omega
      exact_mod_cast Nat.add_le_add_right hsub 1
    refine ⟨n₀, (le_max_left M 2).trans hn₀_spec.1, m, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hn₀_spec.2)]
    linarith
  have hfreq_hi : ∀ M : ℕ, ∃ n ≥ M, (3 : ℝ) / 4 ≤ (x n : ℝ) := by
    intro M
    obtain ⟨n, hn, m, hclose⟩ := hhit M 0
    have hcos_t : Real.cos ((m : ℝ) * (2 * Real.pi) + 0) = 1 := by
      simpa [mul_comm] using Real.cos_nat_mul_two_pi m
    have hcos_le := Real.abs_cos_sub_cos_le (s n) ((m : ℝ) * (2 * Real.pi) + 0)
    rw [hcos_t] at hcos_le
    have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos (s n) := by
      linarith [(abs_le.mp (hcos_le.trans hclose)).1]
    have hx_ge : (3 : ℝ) / 4 ≤ (x n : ℝ) := by
      change (3 : ℝ) / 4 ≤ (1 + Real.cos (s n)) / 2
      linarith
    exact ⟨n, hn, hx_ge⟩
  have hfreq_lo : ∀ M : ℕ, ∃ n ≥ M, (x n : ℝ) ≤ 1 / 4 := by
    intro M
    obtain ⟨n, hn, m, hclose⟩ := hhit M Real.pi
    have hcos_t : Real.cos ((m : ℝ) * (2 * Real.pi) + Real.pi) = -1 := by
      have h1 : Real.cos ((m : ℝ) * (2 * Real.pi) + Real.pi) =
          -Real.cos ((m : ℝ) * (2 * Real.pi)) := Real.cos_add_pi _
      have h2 : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
        simpa [mul_comm] using Real.cos_nat_mul_two_pi m
      linarith
    have hcos_le := Real.abs_cos_sub_cos_le (s n) ((m : ℝ) * (2 * Real.pi) + Real.pi)
    rw [hcos_t] at hcos_le
    have hcos_le_neg : Real.cos (s n) ≤ -(1 : ℝ) / 2 := by
      linarith [(abs_le.mp (hcos_le.trans hclose)).2]
    have hx_le : (x n : ℝ) ≤ 1 / 4 := by
      change (1 + Real.cos (s n)) / 2 ≤ 1 / 4
      linarith
    exact ⟨n, hn, hx_le⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc_real (1 / 8) (by norm_num)
  obtain ⟨n₁, hn₁, hx₁⟩ := hfreq_hi N
  obtain ⟨n₂, hn₂, hx₂⟩ := hfreq_lo N
  have h1 := hN n₁ hn₁
  have h2 := hN n₂ hn₂
  rw [Real.dist_eq] at h1 h2
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  linarith

/-- Discrete metric space `ℕ` is Atsuji (every function on `ℕ` is uniformly continuous with
`δ = 1 / 2`) and even strong $G$-complete, yet not compact. -/
theorem isAtsujiSpace_nat : IsAtsujiSpace ℕ := by
  intro f _
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨1 / 2, by norm_num, fun {m n} hmn ↦ ?_⟩
  rw [Nat.dist_eq] at hmn
  have heq : m = n := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt))]
        have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        linarith
      · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt))]
        have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
        linarith
    linarith
  subst heq
  simpa using hε

/-- Discrete metric space `ℕ` is strong $G$-complete because every $G$-Cauchy sequence in `ℕ` is
eventually constant. -/
theorem isStrongGCompleteSpace_nat : IsStrongGCompleteSpace ℕ := by
  intro x hx
  obtain ⟨N, hN⟩ := isGCauchySeq_iff_forall_lt.mp hx (1 / 2) (by norm_num)
  have hconst : ∀ n ≥ N, x n = x N := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hN (N + k) (Nat.le_add_right N k)
      rw [Nat.dist_eq] at hstep
      have heq : x (N + k) = x (N + k + 1) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt))] at hstep
          have h' : (x (N + k) : ℝ) + 1 ≤ x (N + k + 1) := by exact_mod_cast hlt
          linarith
        · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt))] at hstep
          have h' : (x (N + k + 1) : ℝ) + 1 ≤ x (N + k) := by exact_mod_cast hgt
          linarith
      rw [← Nat.add_assoc, ← heq]
      exact ih (Nat.le_add_right N k)
  refine ⟨x N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ hconst n hn⟩

/-- Euclidean `ℝ` is complete, yet fails weak $G$-completeness via the divergent harmonic walk. -/
theorem not_isWeakGCompleteSpace_real : ¬ IsWeakGCompleteSpace ℝ := by
  intro hweak
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)
  have hs_gc : IsGCauchySeq s := by
    rw [isGCauchySeq_iff_forall_lt]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff : dist (s n) (s (n + 1)) = 1 / ((n : ℝ) + 1) := by
      rw [Real.dist_eq]
      dsimp [s]
      rw [Finset.sum_range_succ, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
    rw [hdiff]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact h1.trans_lt hN
  obtain ⟨c, hc⟩ := hweak hs_gc
  have hs_tendsto : Tendsto s atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hs_tendsto (c + 2)).exists_forall_of_atTop
  obtain ⟨n, hn, hball⟩ := mapClusterPt_atTop_iff_frequently.mp hc 1 zero_lt_one N
  rw [mem_ball, Real.dist_eq] at hball
  have h1 := hN n hn
  have h2 := (abs_lt.mp hball).2
  linarith

end Witnesses

end Metric
