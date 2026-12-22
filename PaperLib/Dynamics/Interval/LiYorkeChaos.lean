/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Interval.Horseshoe.Basic
public import PaperLib.Dynamics.Interval.Horseshoe.LiYorke
public import PaperLib.Dynamics.IntervalMap.Sharkovskii
public import Mathlib.Order.LiminfLimsup

import PaperLib.Dynamics.Interval.Covering
import PaperLib.Dynamics.Interval.Horseshoe.SymbolicEntropy
import PaperLib.Dynamics.IntervalMap.MonotoneBranch
import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Li--Yorke Period-Three Chaos Theorem

This module formalizes the complete Li--Yorke (1975) "Period Three Implies Chaos" theorem for
continuous interval self-maps on $\mathbb{R}$, building directly on the covering-chain period
forcing of `PaperLib.Dynamics.IntervalMap.Sharkovskii` and the topological horseshoe
scrambled-set machinery of `PaperLib.Dynamics.Interval.Horseshoe.LiYorke`.

## Main declarations

* `Dynamics.IsLiYorkeChaosOn` (`_def`, `_iff`, `IsLiYorkeChaosOn.isLiYorkeChaoticOn`): full
  Li--Yorke chaos predicate on a subset $F \subseteq X$ of a pseudometric space, requiring periodic
  points of every minimal period $k \ge 1$ in $F$ and an uncountable scrambled set $S \subseteq F$
  containing no periodic points whose trajectories remain frequently separated from every periodic
  point in $F$.
* `Dynamics.isMetricLiYorkePair_iff_liminf_limsup`: equivalence between
  `Dynamics.IsMetricLiYorkePair` and
  $\liminf_{n \to \infty} d(f^n x, f^n y) = 0 < \limsup_{n \to \infty} d(f^n x, f^n y)$
  for bounded trajectories.
* `Dynamics.frequently_le_dist_iff_lt_limsup`: equivalence between frequent $\delta$-separation and
  $0 < \limsup_{n \to \infty} d(f^n x, f^n p)$ for bounded trajectories.
* `Dynamics.exists_minimalPeriod_of_liYorkeTriple`: existence of points of every minimal period
  $k \ge 1$ in $[L, U]$ from a Li--Yorke period-three inequality
  $f^3(x_0) \le x_0 < f(x_0) < f^2(x_0)$ (or its reversal).
* `Dynamics.isLiYorkeChaosOn_of_liYorkeTriple`: **Li--Yorke Period-Three Theorem**, proving
  `Dynamics.IsLiYorkeChaosOn f (Set.Icc L U)` from a continuous self-map of $[L, U]$ satisfying
  the Li--Yorke triple inequality.
* `Dynamics.exists_isLiYorkeChaosOn_real`, `Dynamics.exists_not_isLiYorkeChaosOn_real`:
  `[Nontrivial]` positive and negative witnesses on $[0, 1] \subseteq \mathbb{R}$.

## References

* Stefanos Leonardos, Barnabé Monnot, Daniël Reijsbergen, Stratis Skoulakis, Georgios Piliouras,
  *Dynamical Analysis of the EIP-1559 Ethereum Fee Market*, arXiv:2102.10567 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function Set

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- Full Li--Yorke (1975) chaos of $f : X \to X$ on a subset $F \subseteq X$:
1. $F$ contains a periodic point of minimal period $k$ for every $k \ge 1$;
2. $F$ contains an uncountable set $S$ containing no periodic points such that every distinct pair
   in $S$ is a metric Li--Yorke pair (`Dynamics.IsMetricLiYorkePair`) and every $x \in S$ is
   frequently bounded away from every periodic point $p \in F$ along its forward orbit. -/
def IsLiYorkeChaosOn (f : X → X) (F : Set X) : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ z ∈ F, minimalPeriod f z = k) ∧
    ∃ S ⊆ F, ¬ S.Countable ∧ (∀ x ∈ S, x ∉ periodicPts f) ∧
      IsScrambledSet f S ∧
      ∀ x ∈ S, ∀ p ∈ F, p ∈ periodicPts f →
        ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (f^[n] x) (f^[n] p)

/-- Definitional unfolding of `Dynamics.IsLiYorkeChaosOn`. -/
theorem isLiYorkeChaosOn_def (f : X → X) (F : Set X) :
    IsLiYorkeChaosOn f F =
      ((∀ k : ℕ, 1 ≤ k → ∃ z ∈ F, minimalPeriod f z = k) ∧
        ∃ S ⊆ F, ¬ S.Countable ∧ (∀ x ∈ S, x ∉ periodicPts f) ∧
          IsScrambledSet f S ∧
          ∀ x ∈ S, ∀ p ∈ F, p ∈ periodicPts f →
            ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (f^[n] x) (f^[n] p)) := by
  rfl

/-- Logical characterization of `Dynamics.IsLiYorkeChaosOn`. -/
@[simp, grind =]
theorem isLiYorkeChaosOn_iff {f : X → X} {F : Set X} :
    IsLiYorkeChaosOn f F ↔
      (∀ k : ℕ, 1 ≤ k → ∃ z ∈ F, minimalPeriod f z = k) ∧
        ∃ S ⊆ F, ¬ S.Countable ∧ (∀ x ∈ S, x ∉ periodicPts f) ∧
          IsScrambledSet f S ∧
          ∀ x ∈ S, ∀ p ∈ F, p ∈ periodicPts f →
            ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (f^[n] x) (f^[n] p) := by
  exact Iff.rfl

/-- `Dynamics.IsLiYorkeChaosOn` implies `Dynamics.IsLiYorkeChaoticOn`. -/
theorem IsLiYorkeChaosOn.isLiYorkeChaoticOn {f : X → X} {F : Set X}
    (h : IsLiYorkeChaosOn f F) : IsLiYorkeChaoticOn f F :=
  let ⟨S, hSF, hcnt, _, hscr, _⟩ := h.2
  isLiYorkeChaoticOn_iff.mpr ⟨S, hSF, hcnt, hscr⟩

/-- Equivalence between frequent $\delta$-separation and
$0 < \limsup_{n \to \infty} d(f^n x, f^n p)$ whenever the orbit distance sequence is bounded above.
-/
theorem frequently_le_dist_iff_lt_limsup {f : X → X} {x p : X}
    (hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ dist (f^[n] x) (f^[n] p))) :
    (∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (f^[n] x) (f^[n] p)) ↔
      0 < limsup (fun n ↦ dist (f^[n] x) (f^[n] p)) atTop := by
  let u : ℕ → ℝ := fun n ↦ dist (f^[n] x) (f^[n] p)
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) u :=
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ dist_nonneg)).isCoboundedUnder_le
  constructor
  · rintro ⟨δ, hδ, hfreq⟩
    have hfreq' : ∃ᶠ n in atTop, δ ≤ u n := frequently_atTop.mpr hfreq
    exact lt_of_lt_of_le hδ (le_limsup_of_frequently_le hfreq' hbdd)
  · intro hpos
    have hlt : (0 : ℝ) < limsup u atTop / 2 := half_pos hpos
    have hfreq := frequently_lt_of_lt_limsup hcob (half_lt_self hpos)
    refine ⟨limsup u atTop / 2, hlt, fun N ↦ ?_⟩
    obtain ⟨n, hn, hnu⟩ := frequently_atTop.mp hfreq N
    exact ⟨n, hn, hnu.le⟩

/-- Equivalence between `Dynamics.IsMetricLiYorkePair` and the `Filter.liminf` / `Filter.limsup`
characterization whenever the orbit distance sequence is bounded above. -/
theorem isMetricLiYorkePair_iff_liminf_limsup {f : X → X} {x y : X}
    (hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ dist (f^[n] x) (f^[n] y))) :
    IsMetricLiYorkePair f x y ↔
      liminf (fun n ↦ dist (f^[n] x) (f^[n] y)) atTop = 0 ∧
        0 < limsup (fun n ↦ dist (f^[n] x) (f^[n] y)) atTop := by
  let u : ℕ → ℝ := fun n ↦ dist (f^[n] x) (f^[n] y)
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ dist_nonneg)
  have hcob_ge : atTop.IsCoboundedUnder (· ≥ ·) u := hbdd.isCoboundedUnder_ge
  rw [isMetricLiYorkePair_iff, frequently_le_dist_iff_lt_limsup hbdd]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro hprox
    refine le_antisymm ?_ (le_liminf_of_le hcob_ge (Eventually.of_forall fun _ ↦ dist_nonneg))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hfreq : ∃ᶠ n in atTop, u n ≤ ε :=
      frequently_atTop.mpr fun N ↦ let ⟨n, hn, hlt⟩ := hprox ε hε N; ⟨n, hn, hlt.le⟩
    exact liminf_le_of_frequently_le hfreq hbdd_ge
  · intro hzero ε hε N
    have hlt : liminf u atTop < ε := hzero ▸ hε
    exact frequently_atTop.mp (frequently_lt_of_liminf_lt hcob_ge hlt) N

end Definitions

section ClampHelpers

private noncomputable def clampIcc (L U x : ℝ) : ℝ :=
  max L (min U x)

private lemma continuous_clampIcc (L U : ℝ) : Continuous (clampIcc L U) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIcc_mem {L U : ℝ} (hLU : L ≤ U) (x : ℝ) :
    clampIcc L U x ∈ Icc L U :=
  ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩

private lemma clampIcc_eq {L U : ℝ} {x : ℝ} (hx : x ∈ Icc L U) :
    clampIcc L U x = x := by
  simp only [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma iterate_clamp_eq {f : ℝ → ℝ} {L U : ℝ} (hmaps : MapsTo f (Icc L U) (Icc L U)) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Icc L U →
      (fun y ↦ f (clampIcc L U y))^[n] x = f^[n] x := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hx]
    exact congrArg f (clampIcc_eq ((hmaps.iterate n) hx))

private lemma minimalPeriod_clamp_eq {f : ℝ → ℝ} {L U x : ℝ}
    (hmaps : MapsTo f (Icc L U) (Icc L U)) (hx : x ∈ Icc L U) :
    minimalPeriod (fun y ↦ f (clampIcc L U y)) x = minimalPeriod f x := by
  let g : ℝ → ℝ := fun y ↦ f (clampIcc L U y)
  have hiter : ∀ n, g^[n] x = f^[n] x := fun n ↦ iterate_clamp_eq hmaps n hx
  have hper_iff : ∀ n, IsPeriodicPt g n x ↔ IsPeriodicPt f n x := fun n ↦ by
    simp only [IsPeriodicPt, IsFixedPt, hiter]
  by_cases hp : x ∈ periodicPts f
  · rcases hp with ⟨k, hk_pos, hk_per⟩
    have hg_per : IsPeriodicPt g k x := (hper_iff k).mpr hk_per
    have hp' : x ∈ periodicPts f := ⟨k, hk_pos, hk_per⟩
    refine le_antisymm ?_ ?_
    · exact ((hper_iff _).mpr (isPeriodicPt_minimalPeriod f x)).minimalPeriod_le
        (minimalPeriod_pos_of_mem_periodicPts hp')
    · exact ((hper_iff _).mp (isPeriodicPt_minimalPeriod g x)).minimalPeriod_le
        (hg_per.minimalPeriod_pos hk_pos)
  · have hnot_g : x ∉ periodicPts g := fun ⟨k, hk_pos, hgk⟩ ↦ hp ⟨k, hk_pos, (hper_iff k).mp hgk⟩
    rw [minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hnot_g,
      minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hp]

end ClampHelpers

section PeriodForcing

private lemma exists_minimalPeriod_of_liYorkeTriple_up {f : ℝ → ℝ} {L U x₀ : ℝ}
    (hf : ContinuousOn f (Icc L U)) (hmaps : MapsTo f (Icc L U) (Icc L U))
    (hx₀ : x₀ ∈ Icc L U)
    (htriple : f^[3] x₀ ≤ x₀ ∧ x₀ < f x₀ ∧ f x₀ < f^[2] x₀)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ z ∈ Icc L U, minimalPeriod f z = k := by
  have hLU : L ≤ U := hx₀.1.trans hx₀.2
  let g : ℝ → ℝ := fun y ↦ f (clampIcc L U y)
  have hg_cont : Continuous g := hf.comp_continuous (continuous_clampIcc L U) (clampIcc_mem hLU)
  have hx₁ : f x₀ ∈ Icc L U := hmaps hx₀
  have hx₂ : f^[2] x₀ ∈ Icc L U := (hmaps.iterate 2) hx₀
  have hg1 : g x₀ = f x₀ := by simp only [g, clampIcc_eq hx₀]
  have hg2 : g (f x₀) = f^[2] x₀ := by
    simp only [g, clampIcc_eq hx₁]
    exact (Function.iterate_succ_apply' f 1 x₀).symm
  have hg3 : g (f^[2] x₀) = f^[3] x₀ := by
    simp only [g, clampIcc_eq hx₂]
    exact (Function.iterate_succ_apply' f 2 x₀).symm
  have hcov01 : CoversInterval g (Icc x₀ (f x₀)) (Icc (f x₀) (f^[2] x₀)) :=
    coversInterval_Icc_of_le_of_le htriple.2.1.le hg_cont.continuousOn hg1.le hg2.ge
  have hcov10 : CoversInterval g (Icc (f x₀) (f^[2] x₀)) (Icc x₀ (f x₀)) :=
    coversInterval_Icc_of_ge_of_le htriple.2.2.le hg_cont.continuousOn
      (hg3.le.trans htriple.1) (htriple.2.2.le.trans hg2.ge)
  have hcov11 : CoversInterval g (Icc (f x₀) (f^[2] x₀)) (Icc (f x₀) (f^[2] x₀)) :=
    coversInterval_Icc_of_ge_of_le htriple.2.2.le hg_cont.continuousOn
      (hg3.le.trans (htriple.1.trans htriple.2.1.le)) hg2.ge
  have hbdy : ∀ y ∈ Icc x₀ (f x₀) ∩ Icc (f x₀) (f^[2] x₀),
      ¬(g y ∈ Icc (f x₀) (f^[2] x₀) ∧ g^[2] y ∈ Icc (f x₀) (f^[2] x₀)) ∧
      ¬(g^[2] y = y ∧ g y ∈ Icc (f x₀) (f^[2] x₀)) := by
    rintro y ⟨⟨_, hy1⟩, ⟨h1y, _⟩⟩
    obtain rfl : y = f x₀ := le_antisymm hy1 h1y
    have hgy2 : g^[2] (f x₀) = f^[3] x₀ := by
      change g (g (f x₀)) = f^[3] x₀; rw [hg2, hg3]
    rw [hgy2]
    exact ⟨fun ⟨_, hmem⟩ ↦ by linarith [htriple.1, htriple.2.1, hmem.1],
      fun ⟨heq, _⟩ ↦ by linarith [htriple.1, htriple.2.1, heq]⟩
  obtain ⟨z, hz_mem, hz_per⟩ := exists_minimalPeriod_of_periodThreePattern hg_cont
    htriple.2.1.le htriple.2.2.le hcov01 hcov10 hcov11 hbdy hk
  have hz_sub : Icc x₀ (f x₀) ∪ Icc (f x₀) (f^[2] x₀) ⊆ Icc L U := by
    rw [Icc_union_Icc_eq_Icc htriple.2.1.le htriple.2.2.le]
    exact Icc_subset_Icc hx₀.1 hx₂.2
  have hzIcc : z ∈ Icc L U := hz_sub hz_mem
  exact ⟨z, hzIcc, (minimalPeriod_clamp_eq hmaps hzIcc).symm.trans hz_per⟩

/-- **Existence of all minimal periods from a Li--Yorke triple**: if $f$ is continuous on
$[L, U]$ with $f([L, U]) \subseteq [L, U]$ and there exists $x_0 \in [L, U]$ satisfying
$f^3(x_0) \le x_0 < f(x_0) < f^2(x_0)$ (or $f^2(x_0) < f(x_0) < x_0 \le f^3(x_0)$), then for every
$k \ge 1$ there exists $z \in [L, U]$ of minimal period $k$ under $f$. -/
theorem exists_minimalPeriod_of_liYorkeTriple {f : ℝ → ℝ} {L U x₀ : ℝ}
    (hf : ContinuousOn f (Icc L U)) (hmaps : MapsTo f (Icc L U) (Icc L U))
    (hx₀ : x₀ ∈ Icc L U)
    (htriple : (f^[3] x₀ ≤ x₀ ∧ x₀ < f x₀ ∧ f x₀ < f^[2] x₀) ∨
      (f^[2] x₀ < f x₀ ∧ f x₀ < x₀ ∧ x₀ ≤ f^[3] x₀))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ z ∈ Icc L U, minimalPeriod f z = k := by
  rcases htriple with hup | hdown
  · exact exists_minimalPeriod_of_liYorkeTriple_up hf hmaps hx₀ hup hk
  · let h : ℝ → ℝ := fun y ↦ -f (-y)
    have hcont : ContinuousOn h (Icc (-U) (-L)) :=
      continuousOn_neg.comp (hf.comp continuousOn_neg fun y hy ↦ ⟨by linarith [hy.2],
        by linarith [hy.1]⟩) fun _ _ ↦ mem_univ _
    have hmaps_h : MapsTo h (Icc (-U) (-L)) (Icc (-U) (-L)) := fun y hy ↦ by
      have hm : f (-y) ∈ Icc L U := hmaps ⟨by linarith [hy.2], by linarith [hy.1]⟩
      dsimp only [h]
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hiter_h : ∀ n y, h^[n] y = -f^[n] (-y) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih y]
        simp [h]
    have hx₀_h : -x₀ ∈ Icc (-U) (-L) := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
    have hup_h : h^[3] (-x₀) ≤ -x₀ ∧ -x₀ < h (-x₀) ∧ h (-x₀) < h^[2] (-x₀) := by
      have h1 : h (-x₀) = -f x₀ := by simp [h]
      have h2 : h^[2] (-x₀) = -f^[2] x₀ := by simpa using hiter_h 2 (-x₀)
      have h3 : h^[3] (-x₀) = -f^[3] x₀ := by simpa using hiter_h 3 (-x₀)
      rw [h1, h2, h3]
      exact ⟨by linarith [hdown.2.2], by linarith [hdown.2.1], by linarith [hdown.1]⟩
    obtain ⟨w, hw_mem, hw_per⟩ :=
      exists_minimalPeriod_of_liYorkeTriple_up hcont hmaps_h hx₀_h hup_h hk
    refine ⟨-w, ⟨by linarith [hw_mem.2], by linarith [hw_mem.1]⟩, ?_⟩
    have hper_w : IsPeriodicPt f k (-w) := by
      rw [IsPeriodicPt, IsFixedPt]
      have hk_eq : h^[k] w = w := hw_per ▸ (isPeriodicPt_minimalPeriod h w).eq
      have hiter_w := hiter_h k w
      rw [hk_eq] at hiter_w
      linarith
    refine le_antisymm (hper_w.minimalPeriod_le hk) ?_
    have hpos_f : 0 < minimalPeriod f (-w) := hper_w.minimalPeriod_pos hk
    have hper_h : IsPeriodicPt h (minimalPeriod f (-w)) w := by
      rw [IsPeriodicPt, IsFixedPt, hiter_h, (isPeriodicPt_minimalPeriod f (-w)).eq, neg_neg]
    rw [← hw_per]
    exact hper_h.minimalPeriod_le hpos_f

end PeriodForcing

section ScrambledPeriodicSeparation

private def blockCoord (n : ℕ) : ℕ × ℕ :=
  match n with
  | 0 => (0, 0)
  | n + 1 =>
    let p := blockCoord n
    if p.2 < 2 * p.1 + 1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private lemma blockCoord_snd_le (n : ℕ) : (blockCoord n).2 ≤ 2 * (blockCoord n).1 + 1 := by
  induction n with
  | zero => simp [blockCoord]
  | succ n ih => dsimp only [blockCoord]; split_ifs <;> omega

private lemma blockCoord_formula (n : ℕ) :
    (blockCoord n).1 * ((blockCoord n).1 + 1) + (blockCoord n).2 = n := by
  induction n with
  | zero => simp [blockCoord]
  | succ n ih =>
    have hle := blockCoord_snd_le n
    dsimp only [blockCoord]
    split_ifs with h
    · dsimp; omega
    · dsimp; have heq : (blockCoord n).2 = 2 * (blockCoord n).1 + 1 := by omega
      nlinarith

private lemma blockCoord_at (k t : ℕ) (ht : t ≤ 2 * k + 1) :
    blockCoord (k * (k + 1) + t) = (k, t) := by
  have h1 := blockCoord_formula (k * (k + 1) + t)
  have h2 := blockCoord_snd_le (k * (k + 1) + t)
  set k' := (blockCoord (k * (k + 1) + t)).1
  have hk : k' = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : k' + 1 ≤ k := hlt; nlinarith
    · have : k + 1 ≤ k' := hgt; nlinarith
  exact Prod.ext hk (by rw [hk] at h1; omega)

private lemma not_countable_range_of_inj {X : Type*} {φ : Set ℕ → X}
    (hinj : Injective φ) : ¬ (range φ).Countable := fun hcnt ↦ by
  have : Countable (range φ) := hcnt.to_subtype
  have : Countable (Set ℕ) := Injective.countable (rangeFactorization_injective.mpr hinj)
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective g hg

private lemma exists_div_two_pow_lt {L ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, L / (2 : ℝ) ^ k < ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max (N : ℝ) (L / ε))
  refine ⟨r, by exact_mod_cast (le_max_left (N : ℝ) (L / ε)).trans hr.le, ?_⟩
  have h2r : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self
  rw [div_lt_iff₀ (by positivity)]
  have hL : L / ε < (2 : ℝ) ^ r := (le_max_right (N : ℝ) (L / ε)).trans_lt (hr.trans h2r)
  rwa [div_lt_iff₀ hε, mul_comm] at hL

private lemma disjoint_Icc_lt_or_lt {u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂)
    (hdisj : Disjoint (Icc u₁ v₁) (Icc u₂ v₂)) : v₁ < u₂ ∨ v₂ < u₁ := by
  by_contra! hboth
  exact Disjoint.notMem_of_mem_left hdisj
    ⟨le_max_left _ _, max_le h₁ hboth.1⟩ ⟨le_max_right _ _, max_le hboth.2 h₂⟩

private lemma exists_shrinking_blocks {g : ℝ → ℝ} {a b : Bool → ℝ}
    (hh : IsIntervalHorseshoe g a b) :
    ∃ c d : ℕ → ℕ → ℝ, ∀ k : ℕ,
      a false ≤ c k 0 ∧ c k 0 ≤ d k 0 ∧ d k 0 ≤ b false ∧
      d k 0 - c k 0 ≤ (b false - a false) / (2 : ℝ) ^ k ∧
      c k (2 * k) = a false ∧ d k (2 * k) = b false ∧
      (∀ t ≤ 2 * k, c k t ≤ d k t ∧
        Icc (c k t) (d k t) ⊆ Icc (a false) (b false) ∪ Icc (a true) (b true) ∧
        ContinuousOn g (Icc (c k t) (d k t))) ∧
      (∀ t < 2 * k, IntervalCovers g (c k t) (d k t) (c k (t + 1)) (d k (t + 1))) := by
  suffices hall : ∀ k : ℕ, ∃ ck dk : ℕ → ℝ,
      a false ≤ ck 0 ∧ ck 0 ≤ dk 0 ∧ dk 0 ≤ b false ∧
      dk 0 - ck 0 ≤ (b false - a false) / (2 : ℝ) ^ k ∧
      ck (2 * k) = a false ∧ dk (2 * k) = b false ∧
      (∀ t ≤ 2 * k, ck t ≤ dk t ∧
        Icc (ck t) (dk t) ⊆ Icc (a false) (b false) ∪ Icc (a true) (b true) ∧
        ContinuousOn g (Icc (ck t) (dk t))) ∧
      (∀ t < 2 * k, IntervalCovers g (ck t) (dk t) (ck (t + 1)) (dk (t + 1))) by
    choose c d hcd using hall; exact ⟨c, d, hcd⟩
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ a false, fun _ ↦ b false, le_rfl, hh.le false, le_rfl, by simp, rfl, rfl,
      fun t ht ↦ ?_, fun _ ht ↦ by omega⟩
    rcases Nat.le_zero.mp ht with rfl
    exact ⟨hh.le false, subset_union_left, hh.continuousOn false⟩
  | succ k ih =>
    obtain ⟨ck, dk, hck0, hcd0, hdk0, _, hck_end, hdk_end, hstep_mem, hstep_cov⟩ := ih
    let seqA (r : Bool) (t : ℕ) : ℝ :=
      if t ≤ 2 * k then ck t else if t = 2 * k + 1 then a r else a false
    let seqB (r : Bool) (t : ℕ) : ℝ :=
      if t ≤ 2 * k then dk t else if t = 2 * k + 1 then b r else b false
    have hcont_r : ∀ (r : Bool), ∀ t < 2 * k + 2, ContinuousOn g (Icc (seqA r t) (seqB r t)) := by
      intro r t ht
      by_cases ht_le : t ≤ 2 * k
      · simpa only [seqA, seqB, ht_le, ↓reduceIte] using (hstep_mem t ht_le).2.2
      · have ht_eq : t = 2 * k + 1 := by omega
        subst ht_eq
        simpa only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega, ↓reduceIte] using
          hh.continuousOn r
    have hbranch : ∀ r : Bool, ∃ p q : ℝ, ck 0 ≤ p ∧ p ≤ q ∧ q ≤ dk 0 ∧
        (∀ t ≤ 2 * k + 2, g^[t] '' Icc p q ⊆ Icc (seqA r t) (seqB r t)) ∧
        g^[2 * k + 2] '' Icc p q = Icc (a false) (b false) := fun r ↦ by
      have hcov_r : ∀ t < 2 * k + 2,
          IntervalCovers g (seqA r t) (seqB r t) (seqA r (t + 1)) (seqB r (t + 1)) := by
        intro t ht
        by_cases ht_lt : t < 2 * k
        · have ht_le : t ≤ 2 * k := ht_lt.le
          have ht1_le : t + 1 ≤ 2 * k := ht_lt
          simpa only [seqA, seqB, ht_le, ht1_le, ↓reduceIte] using hstep_cov t ht_lt
        · by_cases ht_eq : t = 2 * k
          · subst ht_eq
            simpa only [seqA, seqB, le_rfl, ↓reduceIte, show ¬ 2 * k + 1 ≤ 2 * k by omega,
              hck_end, hdk_end] using hh.intervalCovers false r
          · have ht_eq1 : t = 2 * k + 1 := by omega
            subst ht_eq1
            simpa only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega,
              show ¬ 2 * k + 2 ≤ 2 * k by omega, show 2 * k + 2 ≠ 2 * k + 1 by omega,
              ↓reduceIte] using hh.intervalCovers r false
      obtain ⟨p, q, hp, hpq, hq, _, hsub_r, heq_r⟩ :=
        exists_subinterval_of_chain_intervalCovers (n := 2 * k + 2)
          (by simpa [seqA, seqB] using hcd0) (hcont_r r) hcov_r
      have hlastA : seqA r (2 * k + 2) = a false := by
        simp [seqA, show ¬ 2 * k + 2 ≤ 2 * k by omega]
      have hlastB : seqB r (2 * k + 2) = b false := by
        simp [seqB, show ¬ 2 * k + 2 ≤ 2 * k by omega]
      exact ⟨p, q, hp, hpq, hq, hsub_r, hlastA ▸ hlastB ▸ heq_r⟩
    obtain ⟨p₀, q₀, hp₀, hpq₀, hq₀, hsub₀, heq₀⟩ := hbranch false
    obtain ⟨p₁, q₁, hp₁, hpq₁, hq₁, hsub₁, heq₁⟩ := hbranch true
    have hdisj_W : Disjoint (Icc p₀ q₀) (Icc p₁ q₁) := disjoint_left.mpr fun x hx₀ hx₁ ↦ by
      have hx₀' : g^[2 * k + 1] x ∈ Icc (a false) (b false) := by
        simpa only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega, ↓reduceIte] using
          hsub₀ (2 * k + 1) (by omega) (mem_image_of_mem _ hx₀)
      have hx₁' : g^[2 * k + 1] x ∈ Icc (a true) (b true) := by
        simpa only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega, ↓reduceIte] using
          hsub₁ (2 * k + 1) (by omega) (mem_image_of_mem _ hx₁)
      exact Disjoint.notMem_of_mem_left (hh.disjoint Bool.false_ne_true) hx₀' hx₁'
    have hsum_len : (q₀ - p₀) + (q₁ - p₁) ≤ dk 0 - ck 0 := by
      rcases disjoint_Icc_lt_or_lt hpq₀ hpq₁ hdisj_W with hlt_sep | hlt_sep <;> linarith
    have hex_short : ∃ r : Bool, ∃ p q : ℝ, ck 0 ≤ p ∧ p ≤ q ∧ q ≤ dk 0 ∧
        q - p ≤ (dk 0 - ck 0) / 2 ∧
        (∀ t ≤ 2 * k + 2, g^[t] '' Icc p q ⊆ Icc (seqA r t) (seqB r t)) ∧
        g^[2 * k + 2] '' Icc p q = Icc (a false) (b false) := by
      by_cases hle0 : q₀ - p₀ ≤ (dk 0 - ck 0) / 2
      · exact ⟨false, p₀, q₀, hp₀, hpq₀, hq₀, hle0, hsub₀, heq₀⟩
      · exact ⟨true, p₁, q₁, hp₁, hpq₁, hq₁, by linarith, hsub₁, heq₁⟩
    obtain ⟨r, p, q, hp, hpq, hq, hqp_half, hsub_pq, heq_pq⟩ := hex_short
    have hiter_cont_pq : ∀ t ≤ 2 * k + 2, ContinuousOn (g^[t]) (Icc p q) := fun t ht ↦ by
      induction t with
      | zero => exact continuousOn_id
      | succ t iht =>
        have ht_lt : t < 2 * k + 2 := Nat.lt_of_succ_le ht
        rw [Function.iterate_succ']
        exact (hcont_r r t ht_lt).comp (iht ht_lt.le)
          (mapsTo_iff_image_subset.mpr (hsub_pq t ht_lt.le))
    let ck1 (t : ℕ) : ℝ :=
      if t = 0 then p else if t = 2 * k + 2 then a false else sInf (g^[t] '' Icc p q)
    let dk1 (t : ℕ) : ℝ :=
      if t = 0 then q else if t = 2 * k + 2 then b false else sSup (g^[t] '' Icc p q)
    have himg_eq : ∀ t ≤ 2 * k + 2, g^[t] '' Icc p q = Icc (ck1 t) (dk1 t) := fun t ht ↦ by
      by_cases ht0 : t = 0
      · subst ht0; simp [ck1, dk1]
      · by_cases hte : t = 2 * k + 2
        · subst hte; simpa [ck1, dk1] using heq_pq
        · simp only [ck1, dk1, ht0, hte, ↓reduceIte]
          exact (hiter_cont_pq t ht).image_Icc hpq
    have hseq_sub_union : ∀ t ≤ 2 * k + 2,
        Icc (seqA r t) (seqB r t) ⊆ Icc (a false) (b false) ∪ Icc (a true) (b true) := fun t ht ↦ by
      by_cases ht_le : t ≤ 2 * k
      · simpa only [seqA, seqB, ht_le, ↓reduceIte] using (hstep_mem t ht_le).2.1
      · by_cases ht_eq : t = 2 * k + 1
        · subst ht_eq; simp only [seqA, seqB, show ¬ 2 * k + 1 ≤ 2 * k by omega, ↓reduceIte]
          cases r; exacts [subset_union_left, subset_union_right]
        · have ht_eq2 : t = 2 * k + 2 := by omega
          subst ht_eq2; simp only [seqA, seqB, show ¬ 2 * k + 2 ≤ 2 * k by omega,
            show 2 * k + 2 ≠ 2 * k + 1 by omega, ↓reduceIte]; exact subset_union_left
    have hck1_le_dk1 : ∀ t ≤ 2 * k + 2, ck1 t ≤ dk1 t := fun t ht ↦
      nonempty_Icc.mp ((himg_eq t ht) ▸ (nonempty_Icc.mpr hpq).image _)
    have htwo : 2 * (k + 1) = 2 * k + 2 := by omega
    refine ⟨ck1, dk1, by simpa [ck1] using hck0.trans hp, by simpa [ck1, dk1] using hpq,
      by simpa [dk1] using hq.trans hdk0, ?_, by simp [ck1, htwo], by simp [dk1, htwo], ?_, ?_⟩
    · simp only [ck1, dk1, ↓reduceIte]
      calc q - p ≤ (dk 0 - ck 0) / 2 := hqp_half
        _ ≤ ((b false - a false) / (2 : ℝ) ^ k) / 2 := by linarith
        _ = (b false - a false) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ, div_div]
    · intro t ht
      rw [htwo] at ht
      have hu_sub : Icc (ck1 t) (dk1 t) ⊆ Icc (a false) (b false) ∪ Icc (a true) (b true) :=
        ((himg_eq t ht).symm ▸ hsub_pq t ht).trans (hseq_sub_union t ht)
      have hcont_union := (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
        ⟨hh.continuousOn false, hh.continuousOn true⟩
      exact ⟨hck1_le_dk1 t ht, hu_sub, hcont_union.mono hu_sub⟩
    · intro t ht
      rw [htwo] at ht
      refine intervalCovers_iff.mpr ⟨hck1_le_dk1 t ht.le, hck1_le_dk1 (t + 1) ht, ?_⟩
      rw [← himg_eq t ht.le, ← himg_eq (t + 1) ht, Function.iterate_succ', image_comp]

private noncomputable def liYorkeBit (A : Set ℕ) (k : ℕ) : Bool := by
  classical
  exact if k % 2 = 0 then if (Nat.unpair (k / 2)).1 ∈ A then true else false
    else decide (Nat.log 2 ((k + 1) / 2) % 2 = 0)

private lemma exists_multiple_in_dyadic_band {p m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ 2 ^ m) :
    ∃ r : ℕ, 2 ^ m ≤ r ∧ r < 2 ^ (m + 1) ∧ p ∣ r := by
  let q := (2 ^ m + p - 1) / p
  have h2pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hmul : 2 ^ m ≤ q * p := by
    dsimp only [q]
    have hlt : 2 ^ m + p - 1 < ((2 ^ m + p - 1) / p) * p + p := Nat.lt_div_mul_add hp
    omega
  have hle : q * p ≤ 2 ^ m + p - 1 := Nat.div_mul_le_self (2 ^ m + p - 1) p
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
  exact ⟨q * p, hmul, by omega, dvd_mul_left p q⟩

private lemma exists_liYorkeBit_odd_multiple {A : Set ℕ} {p N : ℕ} (hp : 1 ≤ p) (b : Bool) :
    ∃ k : ℕ, N ≤ k * (k + 1) ∧ p ∣ k * (k + 1) ∧ liYorkeBit A k = b := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (max p N)
  have hpow : 2 * m₀ < 2 ^ (2 * m₀) := Nat.lt_two_pow_self
  have hm₀_le : m₀ ≤ 2 ^ (2 * m₀) := (Nat.le_mul_of_pos_left m₀ (by decide)).trans hpow.le
  have hpm : p ≤ 2 ^ (2 * m₀) := (le_max_left p N).trans (hm₀.trans hm₀_le)
  have hNm : N ≤ 2 ^ (2 * m₀) := (le_max_right p N).trans (hm₀.trans hm₀_le)
  let e := if b then 2 * m₀ else 2 * m₀ + 1
  have hpe : p ≤ 2 ^ e := by
    cases b <;> simp only [e, Bool.false_eq_true, ↓reduceIte]
    · exact hpm.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hpm
  have hNe : N ≤ 2 ^ e := by
    cases b <;> simp only [e, Bool.false_eq_true, ↓reduceIte]
    · exact hNm.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hNm
  obtain ⟨r, hr_lo, hr_hi, hr_dvd⟩ := exists_multiple_in_dyadic_band hp hpe
  have hr_pos : 1 ≤ r := le_trans (Nat.one_le_pow e 2 (by decide)) hr_lo
  let k := 2 * r - 1
  have hk_odd : k % 2 = 1 := by omega
  have hk1 : k + 1 = 2 * r := by omega
  have hdiv : (k + 1) / 2 = r := by omega
  have hlog : Nat.log 2 r = e :=
    Nat.log_eq_iff (Or.inr (by omega)) |>.mpr ⟨hr_lo, hr_hi⟩
  have hbit : liYorkeBit A k = b := by
    simp only [liYorkeBit, hk_odd, one_ne_zero, ↓reduceIte, hdiv, hlog]
    cases b <;> simp [e, Nat.add_mod]
  have hdvd : p ∣ k * (k + 1) := dvd_mul_of_dvd_right (hk1 ▸ dvd_mul_of_dvd_right hr_dvd 2) k
  have hkN : N ≤ k * (k + 1) := by
    have hk_ge1 : 1 ≤ k := by omega
    have hle_k : r ≤ k * (k + 1) := by
      calc r ≤ 2 * r := by omega
        _ = k + 1 := hk1.symm
        _ = 1 * (k + 1) := (one_mul _).symm
        _ ≤ k * (k + 1) := Nat.mul_le_mul_right _ hk_ge1
    exact hNe.trans (hr_lo.trans hle_k)
  exact ⟨k, hkN, hdvd, hbit⟩

private lemma exists_scrambled_avoiding_periodic_of_horseshoe
    {f : ℝ → ℝ} {F : Set ℝ} {a b : Fin 2 → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hh : IsIntervalHorseshoe (f^[m]) a b) (hsub : (⋃ i : Fin 2, Icc (a i) (b i)) ⊆ F) :
    ∃ S ⊆ F, ¬ S.Countable ∧ (∀ x ∈ S, x ∉ periodicPts f) ∧ IsScrambledSet f S ∧
      ∀ x ∈ S, ∀ p : ℝ, p ∈ periodicPts f →
        ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (f^[n] x) (f^[n] p) := by
  set g : ℝ → ℝ := f^[m]
  let a₂ : Bool → ℝ := fun r ↦ if r then a 1 else a 0
  let b₂ : Bool → ℝ := fun r ↦ if r then b 1 else b 0
  have hh₂ : IsIntervalHorseshoe g a₂ b₂ := isIntervalHorseshoe_iff.mpr
    ⟨fun r₁ r₂ hr ↦ by cases r₁ <;> cases r₂ <;>
        first | exact (hr rfl).elim | exact hh.disjoint (by decide),
      fun r ↦ by cases r; exacts [hh.continuousOn 0, hh.continuousOn 1],
      fun r₁ r₂ ↦ by cases r₁ <;> cases r₂ <;> exact hh.intervalCovers _ _⟩
  have hsub₂ : Icc (a₂ false) (b₂ false) ∪ Icc (a₂ true) (b₂ true) ⊆ F :=
    union_subset ((subset_iUnion (fun i : Fin 2 ↦ Icc (a i) (b i)) 0).trans hsub)
      ((subset_iUnion (fun i : Fin 2 ↦ Icc (a i) (b i)) 1).trans hsub)
  have hsep_lt :=
    disjoint_Icc_lt_or_lt (hh₂.le false) (hh₂.le true) (hh₂.disjoint Bool.false_ne_true)
  let δ : ℝ := max (a₂ true - b₂ false) (a₂ false - b₂ true)
  have hδ_pos : 0 < δ := hsep_lt.elim
    (fun hlt ↦ lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _))
    (fun hlt ↦ lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_right _ _))
  have hδ_sep : ∀ x ∈ Icc (a₂ false) (b₂ false), ∀ y ∈ Icc (a₂ true) (b₂ true),
      δ ≤ dist x y := fun x hx y hy ↦ by
    rw [Real.dist_eq]
    rcases hsep_lt with hlt | hlt
    · rw [show δ = a₂ true - b₂ false from max_eq_left (by linarith [hh₂.le false, hh₂.le true]),
        abs_of_nonpos (sub_nonpos.mpr (hx.2.trans (hlt.le.trans hy.1)))]
      linarith [hx.2, hy.1]
    · rw [show δ = a₂ false - b₂ true from max_eq_right (by linarith [hh₂.le false, hh₂.le true]),
        abs_of_nonneg (sub_nonneg.mpr (hy.2.trans (hlt.le.trans hx.1)))]
      linarith [hx.1, hy.2]
  obtain ⟨c, d, hcd⟩ := exists_shrinking_blocks hh₂
  classical
  let seqC (A : Set ℕ) (n : ℕ) : ℝ :=
    if (blockCoord n).2 = 0 then a₂ (liYorkeBit A (blockCoord n).1)
    else c (blockCoord n).1 ((blockCoord n).2 - 1)
  let seqD (A : Set ℕ) (n : ℕ) : ℝ :=
    if (blockCoord n).2 = 0 then b₂ (liYorkeBit A (blockCoord n).1)
    else d (blockCoord n).1 ((blockCoord n).2 - 1)
  have hex_pt : ∀ A : Set ℕ, ∃ x ∈ F, ∀ n : ℕ, g^[n] x ∈ Icc (seqC A n) (seqD A n) := fun A ↦ by
    have hcontA : ∀ n : ℕ, ContinuousOn g (Icc (seqC A n) (seqD A n)) := fun n ↦ by
      dsimp only [seqC, seqD]
      split_ifs with h0
      · exact hh₂.continuousOn (liYorkeBit A (blockCoord n).1)
      · exact ((hcd (blockCoord n).1).2.2.2.2.2.2.1 ((blockCoord n).2 - 1) (by
          have := blockCoord_snd_le n; omega)).2.2
    have hcovA : ∀ n : ℕ, IntervalCovers g (seqC A n) (seqD A n)
        (seqC A (n + 1)) (seqD A (n + 1)) := fun n ↦ by
      have hform := blockCoord_formula n
      have hle := blockCoord_snd_le n
      let k := (blockCoord n).1
      let t := (blockCoord n).2
      have hk_def : (blockCoord n).1 = k := rfl
      have ht_def : (blockCoord n).2 = t := rfl
      have hn_eq : n = k * (k + 1) + t := hform.symm
      by_cases ht_lt : t < 2 * k + 1
      · have hp1 : blockCoord (n + 1) = (k, t + 1) := by
          rw [hn_eq, Nat.add_assoc]; exact blockCoord_at k (t + 1) ht_lt
        by_cases ht0 : t = 0
        · have hspec := hcd k
          have hcov0 :=
            (hh₂.intervalCovers (liYorkeBit A k) false).mono_right hspec.1 hspec.2.2.1 hspec.2.1
          simpa only [seqC, seqD, hk_def, ht_def, hp1, ht0, ↓reduceIte, Nat.succ_ne_zero,
            Nat.add_sub_cancel] using hcov0
        · have hcov_step := (hcd k).2.2.2.2.2.2.2 (t - 1) (by omega)
          have ht_sub : t - 1 + 1 = t := Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)
          simpa only [seqC, seqD, hk_def, ht_def, hp1, ht0, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, ht_sub] using hcov_step
      · have ht_eq : t = 2 * k + 1 := by omega
        have hn1_eq : n + 1 = (k + 1) * ((k + 1) + 1) + 0 := by rw [hn_eq, ht_eq]; ring
        have hp1 : blockCoord (n + 1) = (k + 1, 0) := by
          rw [hn1_eq]; exact blockCoord_at (k + 1) 0 (by omega)
        have hspec := hcd k
        simpa only [seqC, seqD, hk_def, ht_def, hp1, ht_eq, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1] using
          hh₂.intervalCovers false (liYorkeBit A (k + 1))
    obtain ⟨x, hx0, hmem⟩ := exists_infinite_itinerary_of_intervalCovers hcontA hcovA
    have hxF : x ∈ F := by
      have hp0 : blockCoord 0 = (0, 0) := rfl
      simp only [seqC, seqD, hp0, ↓reduceIte] at hx0
      rcases Bool.dichotomy (liYorkeBit A 0) with hb | hb <;> rw [hb] at hx0
      · exact hsub₂ (Or.inl hx0)
      · exact hsub₂ (Or.inr hx0)
    exact ⟨x, hxF, hmem⟩
  choose xA hxAF hxA_mem using hex_pt
  have hpair_g : ∀ A B : Set ℕ, A ≠ B → IsMetricLiYorkePair g (xA A) (xA B) := fun A B hAB ↦ by
    refine isMetricLiYorkePair_iff.mpr ⟨fun ε hε N ↦ ?_, δ, hδ_pos, fun N ↦ ?_⟩
    · obtain ⟨k, hkN, hk_lt⟩ := exists_div_two_pow_lt (L := b₂ false - a₂ false) hε N
      let n := k * (k + 1) + 1
      have hnN : N ≤ n := hkN.trans
        ((Nat.mul_one k).symm.le.trans ((Nat.mul_le_mul_left k (Nat.le_add_left 1 k)).trans
          (Nat.le_succ _)))
      have hcoord : blockCoord n = (k, 1) := blockCoord_at k 1 (by omega)
      have hx_in : g^[n] (xA A) ∈ Icc (c k 0) (d k 0) := by
        simpa only [seqC, seqD, hcoord, one_ne_zero, ↓reduceIte, Nat.sub_self] using hxA_mem A n
      have hy_in : g^[n] (xA B) ∈ Icc (c k 0) (d k 0) := by
        simpa only [seqC, seqD, hcoord, one_ne_zero, ↓reduceIte, Nat.sub_self] using hxA_mem B n
      have hlen_k := (hcd k).2.2.2.1
      refine ⟨n, hnN, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx_in.1, hx_in.2, hy_in.1, hy_in.2, hlen_k, hk_lt]
    · have hex_diff : ∃ j : ℕ, (j ∈ A ∧ j ∉ B) ∨ (j ∈ B ∧ j ∉ A) := by
        by_contra! hiff; exact hAB (Set.ext fun j ↦ ⟨(hiff j).1, (hiff j).2⟩)
      obtain ⟨j, hj⟩ := hex_diff
      let s := Nat.pair j N
      let k := 2 * s
      have hk_even : k % 2 = 0 := by omega
      have hk_div : k / 2 = s := by omega
      have hunpair : (Nat.unpair (k / 2)).1 = j := by simp [hk_div, s]
      let n := k * (k + 1)
      have hnN : N ≤ n := (Nat.right_le_pair j N).trans (by
        have hsk : s ≤ k := by omega
        have hk1 : 1 ≤ k + 1 := by omega
        calc s ≤ k := hsk
          _ = k * 1 := (mul_one k).symm
          _ ≤ k * (k + 1) := Nat.mul_le_mul_left k hk1)
      have hcoord : blockCoord n = (k, 0) := by
        simpa only [Nat.add_zero] using blockCoord_at k 0 (by omega)
      have hx_in : g^[n] (xA A) ∈ Icc (a₂ (liYorkeBit A k)) (b₂ (liYorkeBit A k)) := by
        simpa only [seqC, seqD, hcoord, ↓reduceIte] using hxA_mem A n
      have hy_in : g^[n] (xA B) ∈ Icc (a₂ (liYorkeBit B k)) (b₂ (liYorkeBit B k)) := by
        simpa only [seqC, seqD, hcoord, ↓reduceIte] using hxA_mem B n
      refine ⟨n, hnN, ?_⟩
      rcases hj with ⟨hjA, hjB⟩ | ⟨hjB, hjA⟩
      · have hbitA : liYorkeBit A k = true := by
          simp only [liYorkeBit, hk_even, ↓reduceIte, hunpair]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hjA h
        have hbitB : liYorkeBit B k = false := by
          simp only [liYorkeBit, hk_even, ↓reduceIte, hunpair]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hjB
        rw [hbitA] at hx_in; rw [hbitB] at hy_in
        exact dist_comm (g^[n] (xA B)) (g^[n] (xA A)) ▸ hδ_sep _ hy_in _ hx_in
      · have hbitA : liYorkeBit A k = false := by
          simp only [liYorkeBit, hk_even, ↓reduceIte, hunpair]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hjA
        have hbitB : liYorkeBit B k = true := by
          simp only [liYorkeBit, hk_even, ↓reduceIte, hunpair]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hjB h
        rw [hbitA] at hx_in; rw [hbitB] at hy_in
        exact hδ_sep _ hx_in _ hy_in
  have hsep_per : ∀ A : Set ℕ, ∀ p : ℝ, p ∈ periodicPts f →
      ∃ δ' > 0, ∀ N : ℕ, ∃ n ≥ N, δ' ≤ dist (f^[n] (xA A)) (f^[n] p) := by
    intro A p hp
    obtain ⟨q, hq_pos, hq_per⟩ := hp
    refine ⟨δ / 2, half_pos hδ_pos, fun N ↦ ?_⟩
    obtain ⟨k₁, hk₁N, hk₁_dvd, hbit₁⟩ :=
      exists_liYorkeBit_odd_multiple (A := A) (N := N) hq_pos true
    obtain ⟨k₂, hk₂N, hk₂_dvd, hbit₂⟩ :=
      exists_liYorkeBit_odd_multiple (A := A) (N := N) hq_pos false
    have hx₁ : f^[m * (k₁ * (k₁ + 1))] (xA A) ∈ Icc (a₂ true) (b₂ true) := by
      have hmem := hxA_mem A (k₁ * (k₁ + 1))
      have hc : blockCoord (k₁ * (k₁ + 1)) = (k₁, 0) := by
        simpa only [Nat.add_zero] using blockCoord_at k₁ 0 (by omega)
      simp only [seqC, seqD, hc, ↓reduceIte, hbit₁] at hmem
      have hiter : f^[m * (k₁ * (k₁ + 1))] (xA A) = g^[k₁ * (k₁ + 1)] (xA A) := by
        rw [Function.iterate_mul, mul_comm]
      exact hiter ▸ hmem
    have hx₂ : f^[m * (k₂ * (k₂ + 1))] (xA A) ∈ Icc (a₂ false) (b₂ false) := by
      have hmem := hxA_mem A (k₂ * (k₂ + 1))
      have hc : blockCoord (k₂ * (k₂ + 1)) = (k₂, 0) := by
        simpa only [Nat.add_zero] using blockCoord_at k₂ 0 (by omega)
      simp only [seqC, seqD, hc, ↓reduceIte, hbit₂] at hmem
      have hiter : f^[m * (k₂ * (k₂ + 1))] (xA A) = g^[k₂ * (k₂ + 1)] (xA A) := by
        rw [Function.iterate_mul, mul_comm]
      exact hiter ▸ hmem
    have hp₁ : f^[m * (k₁ * (k₁ + 1))] p = p := by
      obtain ⟨c₁, hc₁⟩ := hk₁_dvd
      rw [hc₁, ← mul_assoc, mul_comm m q, mul_assoc, mul_comm q (m * c₁), Function.iterate_mul]
      exact (hq_per.iterate (m * c₁)).eq
    have hp₂ : f^[m * (k₂ * (k₂ + 1))] p = p := by
      obtain ⟨c₂, hc₂⟩ := hk₂_dvd
      rw [hc₂, ← mul_assoc, mul_comm m q, mul_assoc, mul_comm q (m * c₂), Function.iterate_mul]
      exact (hq_per.iterate (m * c₂)).eq
    by_contra! hsmall
    have h1 := hsmall (m * (k₁ * (k₁ + 1))) (hk₁N.trans (Nat.le_mul_of_pos_left _ hm))
    have h2 := hsmall (m * (k₂ * (k₂ + 1))) (hk₂N.trans (Nat.le_mul_of_pos_left _ hm))
    rw [hp₁] at h1
    rw [hp₂] at h2
    have htri := dist_triangle_right (f^[m * (k₂ * (k₂ + 1))] (xA A))
      (f^[m * (k₁ * (k₁ + 1))] (xA A)) p
    have hsep := hδ_sep _ hx₂ _ hx₁
    linarith
  have hnonper : ∀ A : Set ℕ, xA A ∉ periodicPts f := fun A hper ↦ by
    obtain ⟨δ', hδ', hsep⟩ := hsep_per A (xA A) hper
    obtain ⟨n, _, hle⟩ := hsep 0
    rw [dist_self] at hle
    linarith
  have hinj : Injective xA := fun A B hEq ↦ by
    by_contra hAB
    exact (hpair_g A B hAB).ne hEq
  refine ⟨range xA, ?_, not_countable_range_of_inj hinj, ?_, isScrambledSet_iff.mpr ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩; exact hxAF A
  · rintro _ ⟨A, rfl⟩; exact hnonper A
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne
    exact (hpair_g A B fun hAB ↦ hne (congrArg xA hAB)).of_iterate hm
  · rintro _ ⟨A, rfl⟩ p hp
    exact hsep_per A p hp

end ScrambledPeriodicSeparation

section MainTheorem

/-- **Li--Yorke Period-Three Chaos Theorem (1975)**: if $f : \mathbb{R} \to \mathbb{R}$ is
continuous on $[L, U]$ with $f([L, U]) \subseteq [L, U]$, and there exists $x_0 \in [L, U]$
satisfying $f^3(x_0) \le x_0 < f(x_0) < f^2(x_0)$ or $f^2(x_0) < f(x_0) < x_0 \le f^3(x_0)$,
then $f$ exhibits full Li--Yorke chaos (`Dynamics.IsLiYorkeChaosOn`) on $[L, U]$. -/
theorem isLiYorkeChaosOn_of_liYorkeTriple {f : ℝ → ℝ} {L U x₀ : ℝ}
    (hf : ContinuousOn f (Icc L U)) (hmaps : MapsTo f (Icc L U) (Icc L U))
    (hx₀ : x₀ ∈ Icc L U)
    (htriple : (f^[3] x₀ ≤ x₀ ∧ x₀ < f x₀ ∧ f x₀ < f^[2] x₀) ∨
      (f^[2] x₀ < f x₀ ∧ f x₀ < x₀ ∧ x₀ ≤ f^[3] x₀)) :
    IsLiYorkeChaosOn f (Icc L U) := by
  have hper : ∀ k : ℕ, 1 ≤ k → ∃ z ∈ Icc L U, minimalPeriod f z = k :=
    fun k hk ↦ exists_minimalPeriod_of_liYorkeTriple hf hmaps hx₀ htriple hk
  obtain ⟨z₀, hz₀, hper3⟩ := hper 3 (by decide)
  obtain ⟨a, b, hh, hsub⟩ :=
    exists_horseshoe_iterate_three_of_minimalPeriod_three_of_mapsTo hf hmaps hz₀ hper3
  obtain ⟨S, hSF, hcnt, hnonper, hscr, hsep⟩ :=
    exists_scrambled_avoiding_periodic_of_horseshoe (m := 3) (by decide) hh hsub
  exact isLiYorkeChaosOn_iff.mpr
    ⟨hper, S, hSF, hcnt, hnonper, hscr, fun x hx p _ hp ↦ hsep x hx p hp⟩

end MainTheorem

section ConcreteWitnesses

/-- Positive `[Nontrivial]` witness for `Dynamics.IsLiYorkeChaosOn` on
$[0, 1] \subseteq \mathbb{R}$:
the full symmetric tent map $T(x) = 1 - |2x - 1|$ satisfies $T^3(2/7) = 2/7 < 4/7 < 6/7$ and
therefore exhibits full Li--Yorke chaos on $[0, 1]$. -/
theorem exists_isLiYorkeChaosOn_real :
    ∃ (f : ℝ → ℝ) (F : Set ℝ), F.Nontrivial ∧ IsLiYorkeChaosOn f F := by
  refine ⟨tentMap, Icc 0 1, ⟨0, by norm_num, 1, by norm_num, by norm_num⟩, ?_⟩
  have h1 : tentMap (2 / 7 : ℝ) = 4 / 7 := by rw [tentMap_apply]; norm_num
  have h2 : tentMap^[2] (2 / 7 : ℝ) = 6 / 7 := by
    change tentMap (tentMap (2 / 7)) = 6 / 7
    rw [h1, tentMap_apply]; norm_num
  have h3 : tentMap^[3] (2 / 7 : ℝ) = 2 / 7 := by
    change tentMap (tentMap^[2] (2 / 7)) = 2 / 7
    rw [h2, tentMap_apply]; norm_num
  exact isLiYorkeChaosOn_of_liYorkeTriple continuous_tentMap.continuousOn mapsTo_tentMap_Icc
    (by norm_num) (Or.inl ⟨h3.le, by rw [h1]; norm_num, by rw [h1, h2]; norm_num⟩)

/-- Negative `[Nontrivial]` witness for `Dynamics.IsLiYorkeChaosOn` on
$[0, 1] \subseteq \mathbb{R}$:
the identity map admits no point of minimal period $2$ and hence fails full Li--Yorke chaos on
$[0, 1]$. -/
theorem exists_not_isLiYorkeChaosOn_real :
    ∃ (f : ℝ → ℝ) (F : Set ℝ), F.Nontrivial ∧ ¬ IsLiYorkeChaosOn f F := by
  refine ⟨id, Icc 0 1, ⟨0, by norm_num, 1, by norm_num, by norm_num⟩, fun hchaos ↦ ?_⟩
  obtain ⟨z, _, hz⟩ := (isLiYorkeChaosOn_iff.mp hchaos).1 2 (by decide)
  rw [minimalPeriod_id] at hz
  omega

end ConcreteWitnesses

end Dynamics
