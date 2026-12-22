module

public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.Topological.Expansivity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Positive Local Expansion and Infinite Specification

This module develops positive local distance expansion (`PaperLib.Dynamics.IsLocallyExpandingWith`,
`PaperLib.Dynamics.IsLocallyExpanding`), finite and infinite orbit specification
(`PaperLib.Dynamics.HasOrbitSpecification`, `PaperLib.Dynamics.HasInfiniteOrbitSpecification`),
segment-shifted infinite specification (`PaperLib.Dynamics.HasInfiniteSpecification`), and
block-pattern shadowing (`PaperLib.Dynamics.specBlockStart`) for discrete-time dynamical systems
on pseudometric spaces.

## Main definitions

- `PaperLib.Dynamics.IsLocallyExpandingWith`, `PaperLib.Dynamics.IsLocallyExpanding`: uniform
  local expansion of distances below `η` by a factor `lam > 1`.
- `PaperLib.Dynamics.HasOrbitSpecification`,
  `PaperLib.Dynamics.HasInfiniteOrbitSpecification`,
  `PaperLib.Dynamics.HasInfiniteSpecification`: orbit-matching finite and countable specification
  properties together with the segment-shifted countable specification property.
- `PaperLib.Dynamics.specBlockStart`: block start offsets with fixed-size `M`-gaps.

## Main results

- Monotonicity in `η` and `lam`, exponential orbit contraction
  (`PaperLib.Dynamics.IsLocallyExpandingWith.dist_lt_div_of_forall_iterate_dist_lt`,
  `PaperLib.Dynamics.IsLocallyExpandingWith.dist_lt_of_forall_iterate_dist_lt`), sequential
  closeness convergence
  (`PaperLib.Dynamics.IsLocallyExpandingWith.tendsto_of_forall_iterate_dist_lt`), and the
  implication to positive expansivity on metric spaces
  (`PaperLib.Dynamics.IsLocallyExpandingWith.isPositivelyExpansiveWith`,
  `PaperLib.Dynamics.IsLocallyExpanding.isPositivelyExpansive`).
- Equivalences of orbit-matching and segment-shifted specification with
  `Dynamics.HasSpecification` and with each other under surjectivity
  (`PaperLib.Dynamics.hasOrbitSpecification_iff_hasSpecification`,
  `PaperLib.Dynamics.hasInfiniteOrbitSpecification_iff_hasInfiniteSpecification`), downward
  restrictions (`PaperLib.Dynamics.HasInfiniteOrbitSpecification.hasOrbitSpecification`,
  `PaperLib.Dynamics.HasInfiniteSpecification.hasSpecification`), and upward lifting on compact
  spaces (`PaperLib.Dynamics.hasInfiniteOrbitSpecification_of_hasOrbitSpecification`,
  `PaperLib.Dynamics.hasInfiniteSpecification_of_hasSpecification`).
- Exhaustive partition of `ℕ` into controlled blocks and gap intervals
  (`PaperLib.Dynamics.nat_classify_specBlock`) and infinite block-pattern shadowing
  (`PaperLib.Dynamics.shadow_pattern_of_infiniteOrbitSpec`,
  `PaperLib.Dynamics.HasInfiniteSpecification.shadow_pattern`,
  `PaperLib.Dynamics.HasInfiniteOrbitSpecification.shadow_pattern`).
- Nontrivial positive and negative witnesses
  (`PaperLib.Dynamics.isLocallyExpandingWith_two_mul_real`,
  `PaperLib.Dynamics.isLocallyExpanding_two_mul_real`,
  `PaperLib.Dynamics.hasInfiniteSpecification_twoSidedShift_bool_weighted`,
  `PaperLib.Dynamics.hasInfiniteOrbitSpecification_twoSidedShift_bool_weighted` for
  `Dynamics.shiftWeightedMetricSpace`, `PaperLib.Dynamics.not_isLocallyExpanding_id`,
  `PaperLib.Dynamics.not_isLocallyExpanding_id_of_connected`,
  `PaperLib.Dynamics.not_isLocallyExpanding_id_real`,
  `PaperLib.Dynamics.not_hasOrbitSpecification_id`,
  `PaperLib.Dynamics.not_hasInfiniteOrbitSpecification_id`).

## References

- R. Bowen, *Periodic Points and Measures for Axiom A Diffeomorphisms*, Trans. Amer. Math. Soc.
  **154** (1971), 377–397, doi:10.1090/S0002-9947-1971-0282372-0.
- M. Lampart and P. Oprocha, *Shift spaces, ω-chaos and specification property*, Topology Appl.
  **156** (2009), 2979–2985, doi:10.1016/j.topol.2009.04.063.
- D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, doi:10.1017/9781108899727, ISBN 978-1-108-89972-7.
- P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics, Springer, 1982,
  doi:10.1007/978-1-4612-5775-2, ISBN 978-0-387-95152-2.
* Cordell Hammon, Jonathan Meddaugh, Jasmin Mohn, Brian Raines, *Specification and
  $\omega$-chaos in non-compact systems*, arXiv:2305.16168 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Dynamics

open Filter _root_.Dynamics
open scoped Topology

/-! ### Positive local distance expansion -/

section LocalExpansion

variable {X : Type*} [PseudoMetricSpace X]

/-- Positive local distance expansion of `f : X → X` with radius `η > 0` and factor `lam > 1`:
any distinct-distance pair `0 < dist x y < η` satisfies `lam * dist x y < dist (f x) (f y)`. -/
def IsLocallyExpandingWith (f : X → X) (η lam : ℝ) : Prop :=
  0 < η ∧ 1 < lam ∧
    ∀ ⦃x y : X⦄, 0 < dist x y → dist x y < η → lam * dist x y < dist (f x) (f y)

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyExpandingWith`. -/
lemma isLocallyExpandingWith_def (f : X → X) (η lam : ℝ) :
    IsLocallyExpandingWith f η lam =
      (0 < η ∧ 1 < lam ∧
        ∀ ⦃x y : X⦄, 0 < dist x y → dist x y < η → lam * dist x y < dist (f x) (f y)) := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyExpandingWith`. -/
lemma isLocallyExpandingWith_iff {f : X → X} {η lam : ℝ} :
    IsLocallyExpandingWith f η lam ↔
      0 < η ∧ 1 < lam ∧
        ∀ ⦃x y : X⦄, 0 < dist x y → dist x y < η → lam * dist x y < dist (f x) (f y) := Iff.rfl

/-- Existence of a positive radius `η` and factor `lam > 1` for which `f : X → X` is locally
distance expanding. -/
def IsLocallyExpanding (f : X → X) : Prop := ∃ η lam : ℝ, IsLocallyExpandingWith f η lam

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyExpanding`. -/
lemma isLocallyExpanding_def (f : X → X) :
    IsLocallyExpanding f = ∃ η lam : ℝ, IsLocallyExpandingWith f η lam := by rfl

/-- Characterization of `PaperLib.Dynamics.IsLocallyExpanding`. -/
lemma isLocallyExpanding_iff {f : X → X} :
    IsLocallyExpanding f ↔ ∃ η lam : ℝ, IsLocallyExpandingWith f η lam := Iff.rfl

/-- Decreasing the local expansion radius `η` preserves
`PaperLib.Dynamics.IsLocallyExpandingWith`. -/
theorem IsLocallyExpandingWith.mono_eta {f : X → X} {η₁ η₂ lam : ℝ}
    (h : IsLocallyExpandingWith f η₂ lam) (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) :
    IsLocallyExpandingWith f η₁ lam :=
  ⟨hη₁, h.2.1, fun _ _ hpos hlt ↦ h.2.2 hpos (lt_of_lt_of_le hlt hη)⟩

/-- Decreasing the expansion factor `lam` above `1` preserves
`PaperLib.Dynamics.IsLocallyExpandingWith`. -/
theorem IsLocallyExpandingWith.mono_lam {f : X → X} {η lam₁ lam₂ : ℝ}
    (h : IsLocallyExpandingWith f η lam₂) (hlam₁ : 1 < lam₁) (hlam : lam₁ ≤ lam₂) :
    IsLocallyExpandingWith f η lam₁ :=
  ⟨h.1, hlam₁, fun _ _ hpos hlt ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlam dist_nonneg) (h.2.2 hpos hlt)⟩

/-- If iterates `f^[i] p` and `f^[i] q` remain within distance `< η` for all `i ≤ j`, then
`dist p q < η / lam ^ j`. -/
theorem IsLocallyExpandingWith.dist_lt_div_of_forall_iterate_dist_lt {f : X → X} {η lam : ℝ}
    (h : IsLocallyExpandingWith f η lam) {p q : X} {j : ℕ}
    (hdist : ∀ i ≤ j, dist (f^[i] p) (f^[i] q) < η) :
    dist p q < η / lam ^ j := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one h.2.1
  have hpow_pos : 0 < lam ^ j := pow_pos hlam_pos j
  rw [lt_div_iff₀ hpow_pos]
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with h0 | hpos
  · rw [← h0, zero_mul]; exact h.1
  · have hind : ∀ i ≤ j, lam ^ i * dist p q ≤ dist (f^[i] p) (f^[i] q) := fun i ↦ by
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hi_le : i ≤ j := Nat.le_of_succ_le hi
        have hprev : lam ^ i * dist p q ≤ dist (f^[i] p) (f^[i] q) := ih hi_le
        have hd_pos : 0 < dist (f^[i] p) (f^[i] q) :=
          lt_of_lt_of_le (mul_pos (pow_pos hlam_pos i) hpos) hprev
        have hd_lt : dist (f^[i] p) (f^[i] q) < η := hdist i hi_le
        have hexp := h.2.2 hd_pos hd_lt
        rw [← Function.iterate_succ_apply' f i p, ← Function.iterate_succ_apply' f i q] at hexp
        calc lam ^ (i + 1) * dist p q
            = lam * (lam ^ i * dist p q) := by rw [pow_succ']; ring
          _ ≤ lam * dist (f^[i] p) (f^[i] q) := mul_le_mul_of_nonneg_left hprev hlam_pos.le
          _ ≤ dist (f^[i + 1] p) (f^[i + 1] q) := hexp.le
    calc dist p q * lam ^ j = lam ^ j * dist p q := mul_comm _ _
      _ ≤ dist (f^[j] p) (f^[j] q) := hind j le_rfl
      _ < η := hdist j le_rfl

/-- If iterates `f^[i] p` and `f^[i] q` remain within distance `< η` for all `i ≤ j`, then
`dist p q < η * lam ^ (-(j : ℤ))`. -/
theorem IsLocallyExpandingWith.dist_lt_of_forall_iterate_dist_lt {f : X → X} {η lam : ℝ}
    (h : IsLocallyExpandingWith f η lam) {p q : X} {j : ℕ}
    (hdist : ∀ i ≤ j, dist (f^[i] p) (f^[i] q) < η) :
    dist p q < η * lam ^ (-(j : ℤ)) := by
  simpa only [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg] using
    h.dist_lt_div_of_forall_iterate_dist_lt hdist

/-- If `f^[i] (q n)` stays within distance `< η` of `f^[i] p` for all `i ≤ j n` with
`j n → ∞`, then `q n → p`. -/
theorem IsLocallyExpandingWith.tendsto_of_forall_iterate_dist_lt {f : X → X} {η lam : ℝ}
    (h : IsLocallyExpandingWith f η lam) {p : X} {q : ℕ → X} {j : ℕ → ℕ}
    (hdist : ∀ n : ℕ, ∀ i ≤ j n, dist (f^[i] p) (f^[i] (q n)) < η)
    (hj : Tendsto j atTop atTop) : Tendsto q atTop (𝓝 p) := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one h.2.1
  have hinv_pos : 0 < 1 / lam := div_pos zero_lt_one hlam_pos
  have hinv_lt : 1 / lam < 1 := (div_lt_one hlam_pos).mpr h.2.1
  have hpow : Tendsto (fun m : ℕ ↦ (1 / lam) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_pos.le hinv_lt
  have hcomp : Tendsto (fun n : ℕ ↦ η * (1 / lam) ^ j n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hpow.comp hj).const_mul η
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hcomp)
  rw [dist_comm, one_div, inv_pow, ← div_eq_mul_inv]
  exact (h.dist_lt_div_of_forall_iterate_dist_lt (hdist n)).le

end LocalExpansion

section LocalExpansionMetric

variable {X : Type*} [MetricSpace X]

/-- Every locally expanding map `f : X → X` with radius `η` on a metric space is positively
expansive with any constant `c ∈ Set.Ioo 0 η`. -/
theorem IsLocallyExpandingWith.isPositivelyExpansiveWith {f : X → X} {η lam c : ℝ}
    (h : IsLocallyExpandingWith f η lam) (hc : c ∈ Set.Ioo (0 : ℝ) η) :
    IsPositivelyExpansiveWith c f := by
  rw [isPositivelyExpansiveWith_iff]
  refine ⟨hc.1, fun x y hxy ↦ eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)⟩
  have hlam_pos : 0 < lam := lt_trans zero_lt_one h.2.1
  have hpow : Tendsto (fun m : ℕ ↦ (1 / lam) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos zero_lt_one hlam_pos).le
      ((div_lt_one hlam_pos).mpr h.2.1)
  have htend : Tendsto (fun j : ℕ ↦ η / lam ^ j) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, ← div_eq_mul_inv, mul_zero] using hpow.const_mul η
  refine ge_of_tendsto htend (Eventually.of_forall fun j ↦ ?_)
  exact (h.dist_lt_div_of_forall_iterate_dist_lt fun i _ ↦ (hxy i).trans_lt hc.2).le

/-- Every locally expanding map `f : X → X` on a metric space is positively expansive. -/
theorem IsLocallyExpanding.isPositivelyExpansive {f : X → X} (h : IsLocallyExpanding f) :
    IsPositivelyExpansive f := by
  obtain ⟨η, lam, h'⟩ := h
  rw [isPositivelyExpansive_iff]
  exact ⟨η / 2, h'.isPositivelyExpansiveWith ⟨half_pos h'.1, half_lt_self h'.1⟩⟩

end LocalExpansionMetric

/-! ### Orbit specification, infinite orbit specification, and segment-shifted specification -/

section SpecificationDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Finite orbit-matching specification property for `f : X → X`: for every `δ > 0`, there is a
positive gap `N > 0` such that any finite family of points `x i` and separated intervals
`[a i, b i]` with `b i + N ≤ a (i + 1)` can be `δ`-shadowed along `f^[j] (x i)` by a single
point `p : X`. -/
def HasOrbitSpecification (f : X → X) : Prop :=
  ∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ),
    (∀ i : Fin k, a i ≤ b i) →
    (∀ (i : ℕ) (hi : i + 1 < k),
      b ⟨i, Nat.lt_of_succ_lt hi⟩ < a ⟨i + 1, hi⟩ ∧
        b ⟨i, Nat.lt_of_succ_lt hi⟩ + N ≤ a ⟨i + 1, hi⟩) →
    ∃ p : X, ∀ (i : Fin k) (j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < δ

/-- Definitional unfolding of `PaperLib.Dynamics.HasOrbitSpecification`. -/
lemma hasOrbitSpecification_def (f : X → X) :
    HasOrbitSpecification f =
      (∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ),
        (∀ i : Fin k, a i ≤ b i) →
        (∀ (i : ℕ) (hi : i + 1 < k),
          b ⟨i, Nat.lt_of_succ_lt hi⟩ < a ⟨i + 1, hi⟩ ∧
            b ⟨i, Nat.lt_of_succ_lt hi⟩ + N ≤ a ⟨i + 1, hi⟩) →
        ∃ p : X, ∀ (i : Fin k) (j : ℕ), a i ≤ j → j ≤ b i →
          dist (f^[j] p) (f^[j] (x i)) < δ) := by rfl

/-- Characterization of `PaperLib.Dynamics.HasOrbitSpecification`. -/
lemma hasOrbitSpecification_iff {f : X → X} :
    HasOrbitSpecification f ↔
      ∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ),
        (∀ i : Fin k, a i ≤ b i) →
        (∀ (i : ℕ) (hi : i + 1 < k),
          b ⟨i, Nat.lt_of_succ_lt hi⟩ < a ⟨i + 1, hi⟩ ∧
            b ⟨i, Nat.lt_of_succ_lt hi⟩ + N ≤ a ⟨i + 1, hi⟩) →
        ∃ p : X, ∀ (i : Fin k) (j : ℕ), a i ≤ j → j ≤ b i →
          dist (f^[j] p) (f^[j] (x i)) < δ := Iff.rfl

/-- Infinite orbit-matching specification property (ISP) for `f : X → X`: for every `δ > 0`, there
is a positive gap `N > 0` such that any countable sequence of points `x : ℕ → X` and separated
intervals `[a i, b i]` with `b i + N ≤ a (i + 1)` can be `δ`-shadowed along `f^[j] (x i)` by a
single point `p : X`. -/
def HasInfiniteOrbitSpecification (f : X → X) : Prop :=
  ∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (x : ℕ → X) (a b : ℕ → ℕ),
    (∀ i : ℕ, a i ≤ b i) → (∀ i : ℕ, b i < a (i + 1) ∧ b i + N ≤ a (i + 1)) →
    ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < δ

/-- Definitional unfolding of `PaperLib.Dynamics.HasInfiniteOrbitSpecification`. -/
lemma hasInfiniteOrbitSpecification_def (f : X → X) :
    HasInfiniteOrbitSpecification f =
      (∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (x : ℕ → X) (a b : ℕ → ℕ),
        (∀ i : ℕ, a i ≤ b i) → (∀ i : ℕ, b i < a (i + 1) ∧ b i + N ≤ a (i + 1)) →
        ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < δ) := by rfl

/-- Characterization of `PaperLib.Dynamics.HasInfiniteOrbitSpecification`. -/
lemma hasInfiniteOrbitSpecification_iff {f : X → X} :
    HasInfiniteOrbitSpecification f ↔
      ∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (x : ℕ → X) (a b : ℕ → ℕ),
        (∀ i : ℕ, a i ≤ b i) → (∀ i : ℕ, b i < a (i + 1) ∧ b i + N ≤ a (i + 1)) →
        ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < δ := Iff.rfl

/-- Segment-shifted infinite specification property for `f : X → X`: for every `δ > 0`, there is a
positive gap `N > 0` such that any countable sequence of orbit segments `f^[j - a i] (x i)` on
separated intervals `[a i, b i]` with `b i + N ≤ a (i + 1)` can be `δ`-shadowed by a single point
`p : X`. -/
def HasInfiniteSpecification (f : X → X) : Prop :=
  ∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (x : ℕ → X) (a b : ℕ → ℕ),
    (∀ i : ℕ, a i ≤ b i) → (∀ i : ℕ, b i < a (i + 1) ∧ b i + N ≤ a (i + 1)) →
    ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j - a i] (x i)) < δ

/-- Definitional unfolding of `PaperLib.Dynamics.HasInfiniteSpecification`. -/
lemma hasInfiniteSpecification_def (f : X → X) :
    HasInfiniteSpecification f =
      (∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (x : ℕ → X) (a b : ℕ → ℕ),
        (∀ i : ℕ, a i ≤ b i) → (∀ i : ℕ, b i < a (i + 1) ∧ b i + N ≤ a (i + 1)) →
        ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i →
          dist (f^[j] p) (f^[j - a i] (x i)) < δ) := by rfl

/-- Characterization of `PaperLib.Dynamics.HasInfiniteSpecification`. -/
lemma hasInfiniteSpecification_iff {f : X → X} :
    HasInfiniteSpecification f ↔
      ∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (x : ℕ → X) (a b : ℕ → ℕ),
        (∀ i : ℕ, a i ≤ b i) → (∀ i : ℕ, b i < a (i + 1) ∧ b i + N ≤ a (i + 1)) →
        ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i →
          dist (f^[j] p) (f^[j - a i] (x i)) < δ := Iff.rfl

/-- Characterization of `PaperLib.Dynamics.HasOrbitSpecification` omitting the redundant strict
inequality `b i < a (i + 1)` (already implied by `0 < N` and `b i + N ≤ a (i + 1)`). -/
theorem hasOrbitSpecification_iff_exists_gap {f : X → X} :
    HasOrbitSpecification f ↔
      ∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ),
        (∀ i : Fin k, a i ≤ b i) →
        (∀ (i : ℕ) (hi : i + 1 < k), b ⟨i, Nat.lt_of_succ_lt hi⟩ + N ≤ a ⟨i + 1, hi⟩) →
        ∃ p : X, ∀ (i : Fin k) (j : ℕ), a i ≤ j → j ≤ b i →
          dist (f^[j] p) (f^[j] (x i)) < δ := by
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · obtain ⟨N, hN, hsp⟩ := hasOrbitSpecification_iff.mp h δ hδ
    exact ⟨N, hN, fun k hk x a b hab hgap ↦
      hsp k hk x a b hab fun i hi ↦ ⟨by have := hgap i hi; omega, hgap i hi⟩⟩
  · obtain ⟨N, hN, hsp⟩ := h δ hδ
    exact ⟨N, hN, fun k hk x a b hab hgap ↦ hsp k hk x a b hab fun i hi ↦ (hgap i hi).2⟩

/-- Characterization of `PaperLib.Dynamics.HasInfiniteOrbitSpecification` omitting the redundant
strict inequality `b i < a (i + 1)`. -/
theorem hasInfiniteOrbitSpecification_iff_exists_gap {f : X → X} :
    HasInfiniteOrbitSpecification f ↔
      ∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (x : ℕ → X) (a b : ℕ → ℕ),
        (∀ i : ℕ, a i ≤ b i) → (∀ i : ℕ, b i + N ≤ a (i + 1)) →
        ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < δ := by
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · obtain ⟨N, hN, hsp⟩ := hasInfiniteOrbitSpecification_iff.mp h δ hδ
    exact ⟨N, hN, fun x a b hab hgap ↦
      hsp x a b hab fun i ↦ ⟨by have := hgap i; omega, hgap i⟩⟩
  · obtain ⟨N, hN, hsp⟩ := h δ hδ
    exact ⟨N, hN, fun x a b hab hgap ↦ hsp x a b hab fun i ↦ (hgap i).2⟩

/-- Characterization of `PaperLib.Dynamics.HasInfiniteSpecification` omitting the redundant strict
inequality `b i < a (i + 1)`. -/
theorem hasInfiniteSpecification_iff_exists_gap {f : X → X} :
    HasInfiniteSpecification f ↔
      ∀ δ > 0, ∃ N : ℕ, 0 < N ∧ ∀ (x : ℕ → X) (a b : ℕ → ℕ),
        (∀ i : ℕ, a i ≤ b i) → (∀ i : ℕ, b i + N ≤ a (i + 1)) →
        ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i →
          dist (f^[j] p) (f^[j - a i] (x i)) < δ := by
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · obtain ⟨N, hN, hsp⟩ := hasInfiniteSpecification_iff.mp h δ hδ
    exact ⟨N, hN, fun x a b hab hgap ↦
      hsp x a b hab fun i ↦ ⟨by have := hgap i; omega, hgap i⟩⟩
  · obtain ⟨N, hN, hsp⟩ := h δ hδ
    exact ⟨N, hN, fun x a b hab hgap ↦ hsp x a b hab fun i ↦ (hgap i).2⟩

omit [PseudoMetricSpace X] in
private lemma iterate_sub_add_eq {f : X → X} {a j : ℕ} (h : a ≤ j) (x : X) :
    f^[j - a] (f^[a] x) = f^[j] x := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]

/-- Metric specification `Dynamics.HasSpecification` implies orbit specification
`PaperLib.Dynamics.HasOrbitSpecification`. -/
theorem HasSpecification.hasOrbitSpecification {f : X → X} (h : HasSpecification f) :
    HasOrbitSpecification f := by
  rw [hasOrbitSpecification_iff]
  intro δ hδ
  obtain ⟨M, hM⟩ := hasSpecification_iff_exists_gap.mp h δ hδ
  refine ⟨max M 1, by omega, fun k hk x a b hab hgap ↦ ?_⟩
  obtain ⟨p, hp⟩ := hM k hk (fun i ↦ f^[a i] (x i)) a b hab fun i hi ↦ by
    have hg := (hgap i hi).2
    omega
  refine ⟨p, fun i j hi1 hi2 ↦ ?_⟩
  simpa only [iterate_sub_add_eq hi1] using hp i j hi1 hi2

/-- A surjective map with orbit specification `PaperLib.Dynamics.HasOrbitSpecification` satisfies
metric specification `Dynamics.HasSpecification`. -/
theorem HasOrbitSpecification.hasSpecification {f : X → X} (h : HasOrbitSpecification f)
    (hsurj : Function.Surjective f) : HasSpecification f := by
  rw [hasSpecification_iff_exists_gap]
  intro δ hδ
  obtain ⟨N, hN, hspec⟩ := hasOrbitSpecification_iff.mp h δ hδ
  refine ⟨N, fun k hk x a b hab hgap ↦ ?_⟩
  choose y hy using fun i : Fin k ↦ hsurj.iterate (a i) (x i)
  obtain ⟨p, hp⟩ := hspec k hk y a b hab fun i hi ↦ ⟨by have := hgap i hi; omega, hgap i hi⟩
  refine ⟨p, fun i j hi1 hi2 ↦ ?_⟩
  have hstep := hp i j hi1 hi2
  rwa [← iterate_sub_add_eq hi1 (y i), hy i] at hstep

/-- Under surjectivity of `f`, `PaperLib.Dynamics.HasOrbitSpecification` is equivalent to
`Dynamics.HasSpecification`. -/
theorem hasOrbitSpecification_iff_hasSpecification {f : X → X} (hsurj : Function.Surjective f) :
    HasOrbitSpecification f ↔ HasSpecification f :=
  ⟨fun h ↦ h.hasSpecification hsurj, HasSpecification.hasOrbitSpecification⟩

/-- Segment-shifted infinite specification `PaperLib.Dynamics.HasInfiniteSpecification` implies
infinite orbit specification `PaperLib.Dynamics.HasInfiniteOrbitSpecification`. -/
theorem HasInfiniteSpecification.hasInfiniteOrbitSpecification {f : X → X}
    (h : HasInfiniteSpecification f) : HasInfiniteOrbitSpecification f := by
  rw [hasInfiniteOrbitSpecification_iff]
  intro δ hδ
  obtain ⟨N, hN, hspec⟩ := hasInfiniteSpecification_iff.mp h δ hδ
  refine ⟨N, hN, fun x a b hab hgap ↦ ?_⟩
  obtain ⟨p, hp⟩ := hspec (fun i ↦ f^[a i] (x i)) a b hab hgap
  refine ⟨p, fun i j hi1 hi2 ↦ ?_⟩
  simpa only [iterate_sub_add_eq hi1] using hp i j hi1 hi2

/-- A surjective map with infinite orbit specification
`PaperLib.Dynamics.HasInfiniteOrbitSpecification` satisfies segment-shifted infinite specification
`PaperLib.Dynamics.HasInfiniteSpecification`. -/
theorem HasInfiniteOrbitSpecification.hasInfiniteSpecification {f : X → X}
    (h : HasInfiniteOrbitSpecification f) (hsurj : Function.Surjective f) :
    HasInfiniteSpecification f := by
  rw [hasInfiniteSpecification_iff]
  intro δ hδ
  obtain ⟨N, hN, hspec⟩ := hasInfiniteOrbitSpecification_iff.mp h δ hδ
  refine ⟨N, hN, fun x a b hab hgap ↦ ?_⟩
  choose y hy using fun i : ℕ ↦ hsurj.iterate (a i) (x i)
  obtain ⟨p, hp⟩ := hspec y a b hab hgap
  refine ⟨p, fun i j hi1 hi2 ↦ ?_⟩
  have hstep := hp i j hi1 hi2
  rwa [← iterate_sub_add_eq hi1 (y i), hy i] at hstep

/-- Under surjectivity of `f`, `PaperLib.Dynamics.HasInfiniteOrbitSpecification` is equivalent to
`PaperLib.Dynamics.HasInfiniteSpecification`. -/
theorem hasInfiniteOrbitSpecification_iff_hasInfiniteSpecification {f : X → X}
    (hsurj : Function.Surjective f) :
    HasInfiniteOrbitSpecification f ↔ HasInfiniteSpecification f :=
  ⟨fun h ↦ h.hasInfiniteSpecification hsurj,
    HasInfiniteSpecification.hasInfiniteOrbitSpecification⟩

omit [PseudoMetricSpace X] in
private lemma extend_fin_spec_blocks {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (a b : Fin k → ℕ) (hab : ∀ i : Fin k, a i ≤ b i)
    (hgap : ∀ (i : ℕ) (hi : i + 1 < k), b ⟨i, Nat.lt_of_succ_lt hi⟩ + N ≤ a ⟨i + 1, hi⟩) :
    let last := b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    let a' : ℕ → ℕ := fun i ↦ if hi : i < k then a ⟨i, hi⟩ else last + (i - k + 1) * N
    let b' : ℕ → ℕ := fun i ↦ if hi : i < k then b ⟨i, hi⟩ else last + (i - k + 1) * N
    (∀ i : ℕ, a' i ≤ b' i) ∧ (∀ i : ℕ, b' i < a' (i + 1) ∧ b' i + N ≤ a' (i + 1)) := by
  intro last a' b'
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i < k
    · simp only [a', b', dite_eq_left hi]; exact hab ⟨i, hi⟩
    · simp only [a', b', dite_eq_right hi, le_rfl]
  · by_cases hi1 : i + 1 < k
    · have hi : i < k := Nat.lt_of_succ_lt hi1
      simp only [a', b', dite_eq_left hi, dite_eq_left hi1]
      have hg := hgap i hi1
      exact ⟨by omega, hg⟩
    · by_cases hi : i < k
      · have hik : i = k - 1 := by omega
        have hfin : (⟨i, hi⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := Fin.ext hik
        have hsub : i + 1 - k + 1 = 1 := by omega
        simp only [a', b', dite_eq_left hi, dite_eq_right hi1, hfin, hsub, one_mul]
        change last < last + N ∧ last + N ≤ last + N
        exact ⟨by omega, le_rfl⟩
      · have hsub : i + 1 - k + 1 = (i - k + 1) + 1 := by omega
        have hmul : (i + 1 - k + 1) * N = (i - k + 1) * N + N := by
          rw [hsub, add_mul, one_mul]
        dsimp only [a', b']
        rw [dite_eq_right hi, dite_eq_right hi1, hmul]
        exact ⟨by omega, by omega⟩

/-- Infinite orbit specification implies finite orbit specification. -/
theorem HasInfiniteOrbitSpecification.hasOrbitSpecification {f : X → X}
    (h : HasInfiniteOrbitSpecification f) : HasOrbitSpecification f := by
  rw [hasOrbitSpecification_iff]
  intro δ hδ
  obtain ⟨N, hN, hisp⟩ := hasInfiniteOrbitSpecification_iff.mp h δ hδ
  refine ⟨N, hN, fun k hk x a b hab hgap ↦ ?_⟩
  let last := b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let x' : ℕ → X := fun i ↦ if hi : i < k then x ⟨i, hi⟩ else x ⟨0, hk⟩
  let a' : ℕ → ℕ := fun i ↦ if hi : i < k then a ⟨i, hi⟩ else last + (i - k + 1) * N
  let b' : ℕ → ℕ := fun i ↦ if hi : i < k then b ⟨i, hi⟩ else last + (i - k + 1) * N
  have hext := extend_fin_spec_blocks hN hk a b hab fun i hi ↦ (hgap i hi).2
  obtain ⟨p, hp⟩ := hisp x' a' b' hext.1 hext.2
  refine ⟨p, fun i j hi1 hi2 ↦ ?_⟩
  have hstep := hp i.val j (by simpa only [a', dite_eq_left i.isLt] using hi1)
    (by simpa only [b', dite_eq_left i.isLt] using hi2)
  simpa only [x', dite_eq_left i.isLt] using hstep

/-- Segment-shifted infinite specification implies finite metric specification. -/
theorem HasInfiniteSpecification.hasSpecification {f : X → X}
    (h : HasInfiniteSpecification f) : HasSpecification f := by
  rw [hasSpecification_iff_exists_gap]
  intro δ hδ
  obtain ⟨N, hN, hisp⟩ := hasInfiniteSpecification_iff.mp h δ hδ
  refine ⟨N, fun k hk x a b hab hgap ↦ ?_⟩
  let last := b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let x' : ℕ → X := fun i ↦ if hi : i < k then x ⟨i, hi⟩ else x ⟨0, hk⟩
  let a' : ℕ → ℕ := fun i ↦ if hi : i < k then a ⟨i, hi⟩ else last + (i - k + 1) * N
  let b' : ℕ → ℕ := fun i ↦ if hi : i < k then b ⟨i, hi⟩ else last + (i - k + 1) * N
  have hext := extend_fin_spec_blocks hN hk a b hab hgap
  obtain ⟨p, hp⟩ := hisp x' a' b' hext.1 hext.2
  refine ⟨p, fun i j hi1 hi2 ↦ ?_⟩
  have hstep := hp i.val j (by simpa only [a', dite_eq_left i.isLt] using hi1)
    (by simpa only [b', dite_eq_left i.isLt] using hi2)
  simpa only [x', a', dite_eq_left i.isLt] using hstep

end SpecificationDefs

section CompactSpecification

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

private lemma exists_shadow_nat_of_forall_fin_compact {f : X → X} (hf : Continuous f) {δ : ℝ}
    (hδ : 0 < δ) (a b : ℕ → ℕ) (y : ℕ → ℕ → X)
    (hfin : ∀ n : ℕ, ∃ p : X, ∀ i ≤ n, ∀ j : ℕ, a i ≤ j → j ≤ b i →
      dist (f^[j] p) (y i j) < δ / 2) :
    ∃ q : X, ∀ i j : ℕ, a i ≤ j → j ≤ b i → dist (f^[j] q) (y i j) < δ := by
  choose p hp using hfin
  obtain ⟨q, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq fun n ↦ Set.mem_univ (p n)
  refine ⟨q, fun i j hi1 hi2 ↦ ?_⟩
  have hcont : Continuous (fun z : X ↦ dist (f^[j] z) (y i j)) :=
    (hf.iterate j).dist continuous_const
  have hlim : Tendsto (fun k : ℕ ↦ dist (f^[j] (p (φ k))) (y i j)) atTop
      (𝓝 (dist (f^[j] q) (y i j))) :=
    (hcont.tendsto q).comp hφ_tend
  have hev : ∀ᶠ k in atTop, dist (f^[j] (p (φ k))) (y i j) ≤ δ / 2 :=
    eventually_atTop.mpr ⟨i, fun k hk ↦
      (hp (φ k) i (hk.trans (hφ_mono.id_le k)) j hi1 hi2).le⟩
  exact lt_of_le_of_lt (le_of_tendsto hlim hev) (half_lt_self hδ)

/-- On a compact pseudometric space, any continuous map with finite orbit specification
`PaperLib.Dynamics.HasOrbitSpecification` satisfies infinite orbit specification
`PaperLib.Dynamics.HasInfiniteOrbitSpecification`. -/
theorem hasInfiniteOrbitSpecification_of_hasOrbitSpecification {f : X → X} (hf : Continuous f)
    (h : HasOrbitSpecification f) : HasInfiniteOrbitSpecification f := by
  rw [hasInfiniteOrbitSpecification_iff]
  intro δ hδ
  obtain ⟨N, hN, hsp⟩ := hasOrbitSpecification_iff.mp h (δ / 2) (half_pos hδ)
  refine ⟨N, hN, fun x a b hab hgap ↦ exists_shadow_nat_of_forall_fin_compact hf hδ a b
    (fun i j ↦ f^[j] (x i)) fun n ↦ ?_⟩
  obtain ⟨p, hp⟩ := hsp (n + 1) (Nat.succ_pos n) (fun i ↦ x i.val) (fun i ↦ a i.val)
    (fun i ↦ b i.val) (fun i ↦ hab i.val) fun i _ ↦ hgap i
  refine ⟨p, fun i hi j hj1 hj2 ↦ ?_⟩
  exact hp ⟨i, Nat.lt_succ_of_le hi⟩ j hj1 hj2

/-- On a compact pseudometric space, any continuous map with `Dynamics.HasSpecification` satisfies
segment-shifted infinite specification `PaperLib.Dynamics.HasInfiniteSpecification`. -/
theorem hasInfiniteSpecification_of_hasSpecification {f : X → X} (hf : Continuous f)
    (h : HasSpecification f) : HasInfiniteSpecification f := by
  rw [hasInfiniteSpecification_iff]
  intro δ hδ
  obtain ⟨M, hsp⟩ := hasSpecification_iff_exists_gap.mp h (δ / 2) (half_pos hδ)
  refine ⟨max M 1, by omega, fun x a b hab hgap ↦ exists_shadow_nat_of_forall_fin_compact hf hδ a b
    (fun i j ↦ f^[j - a i] (x i)) fun n ↦ ?_⟩
  obtain ⟨p, hp⟩ := hsp (n + 1) (Nat.succ_pos n) (fun i ↦ x i.val) (fun i ↦ a i.val)
    (fun i ↦ b i.val) (fun i ↦ hab i.val) fun i _ ↦ by
      have hg := (hgap i).2; dsimp only; omega
  refine ⟨p, fun i hi j hj1 hj2 ↦ ?_⟩
  exact hp ⟨i, Nat.lt_succ_of_le hi⟩ j hj1 hj2

end CompactSpecification

/-! ### Block-pattern shadowing -/

section BlockPattern

/-- Start index of the `n`-th controlled block in a specification pattern with block upper bounds
`c : ℕ → ℕ` (so block `n` covers `c n + 1` steps `0, ..., c n`) separated by gaps of `M`
uncontrolled steps. -/
def specBlockStart (c : ℕ → ℕ) (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => specBlockStart c M n + c n + 1 + M

/-- At index `0`, `PaperLib.Dynamics.specBlockStart` equals `0`. -/
@[simp, grind =]
lemma specBlockStart_zero (c : ℕ → ℕ) (M : ℕ) : specBlockStart c M 0 = 0 := by rfl

/-- Recursive step formula for `PaperLib.Dynamics.specBlockStart`. -/
@[simp, grind =]
lemma specBlockStart_succ (c : ℕ → ℕ) (M n : ℕ) :
    specBlockStart c M (n + 1) = specBlockStart c M n + c n + 1 + M := by rfl

/-- `PaperLib.Dynamics.specBlockStart c M` is strictly monotone. -/
theorem specBlockStart_strictMono (c : ℕ → ℕ) (M : ℕ) : StrictMono (specBlockStart c M) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [specBlockStart_succ]; omega

/-- Monotonicity of `PaperLib.Dynamics.specBlockStart` with respect to an additive offset
`n + k`. -/
theorem specBlockStart_le_add (c : ℕ → ℕ) (M n k : ℕ) :
    specBlockStart c M n ≤ specBlockStart c M (n + k) :=
  (specBlockStart_strictMono c M).monotone (Nat.le_add_right n k)

/-- Every natural number `t : ℕ` lies either in a controlled block
`[specBlockStart c M n, specBlockStart c M n + c n]` or in the `M`-step gap strictly between
`specBlockStart c M n + c n` and `specBlockStart c M (n + 1)` (within `M` steps of the next block
start). -/
theorem nat_classify_specBlock (c : ℕ → ℕ) (M t : ℕ) :
    (∃ n : ℕ, specBlockStart c M n ≤ t ∧ t ≤ specBlockStart c M n + c n) ∨
      (∃ n : ℕ, specBlockStart c M n + c n < t ∧ t < specBlockStart c M (n + 1) ∧
        specBlockStart c M (n + 1) - t ≤ M) := by
  have hex : ∃ n : ℕ, t < specBlockStart c M (n + 1) :=
    ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ((specBlockStart_strictMono c M).id_le (t + 1))⟩
  have hlt : t < specBlockStart c M (Nat.find hex + 1) := Nat.find_spec hex
  have hle : specBlockStart c M (Nat.find hex) ≤ t := by
    cases hn : Nat.find hex with
    | zero => rw [specBlockStart_zero]; exact Nat.zero_le t
    | succ m =>
      refine Nat.le_of_not_lt (Nat.find_min hex ?_)
      rw [hn]; exact Nat.lt_succ_self m
  set n := Nat.find hex
  rcases le_or_gt t (specBlockStart c M n + c n) with hblk | hgap
  · exact Or.inl ⟨n, hle, hblk⟩
  · refine Or.inr ⟨n, hgap, hlt, ?_⟩
    rw [specBlockStart_succ] at hlt ⊢
    omega

/-- Block-pattern shadowing from a single gap-`N` witness of infinite orbit specification and
surjectivity of `f`: for any target points `z : ℕ → X`, block durations `c : ℕ → ℕ`, and gap
size `M ≥ N`, there exists `p : X` whose orbit `δ`-shadows `f^[j] (z n)` at times
`specBlockStart c M n + j` for all `j ≤ c n`. -/
theorem shadow_pattern_of_infiniteOrbitSpec {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hsurj : Function.Surjective f) {δ : ℝ} {N : ℕ}
    (hisp : ∀ (x : ℕ → X) (a b : ℕ → ℕ), (∀ i : ℕ, a i ≤ b i) →
      (∀ i : ℕ, b i < a (i + 1) ∧ b i + N ≤ a (i + 1)) →
      ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < δ)
    (z : ℕ → X) (c : ℕ → ℕ) (M : ℕ) (hMN : N ≤ M) :
    ∃ p : X, ∀ n j : ℕ, j ≤ c n →
      dist (f^[specBlockStart c M n + j] p) (f^[j] (z n)) < δ := by
  let a : ℕ → ℕ := specBlockStart c M
  let b : ℕ → ℕ := fun n ↦ specBlockStart c M n + c n
  choose x hx using fun n : ℕ ↦ hsurj.iterate (a n) (z n)
  obtain ⟨p, hp⟩ := hisp x a b (fun n ↦ Nat.le_add_right _ _) fun n ↦ by
    dsimp only [a, b]
    rw [specBlockStart_succ]
    exact ⟨by omega, by omega⟩
  refine ⟨p, fun n j hj ↦ ?_⟩
  have hstep := hp n (a n + j) (Nat.le_add_right _ _) (Nat.add_le_add_left hj _)
  have hiter : f^[a n + j] (x n) = f^[j] (z n) := by
    rw [add_comm, Function.iterate_add_apply, hx n]
  rwa [hiter] at hstep

/-- Block-pattern shadowing extracted directly from
`PaperLib.Dynamics.HasInfiniteSpecification` without requiring surjectivity of `f`. -/
theorem HasInfiniteSpecification.shadow_pattern {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (h : HasInfiniteSpecification f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (z : ℕ → X) (c : ℕ → ℕ) (M : ℕ), N ≤ M →
      ∃ p : X, ∀ n j : ℕ, j ≤ c n →
        dist (f^[specBlockStart c M n + j] p) (f^[j] (z n)) < δ := by
  obtain ⟨N, hN, hisp⟩ := hasInfiniteSpecification_iff.mp h δ hδ
  refine ⟨N, hN, fun z c M hMN ↦ ?_⟩
  let a : ℕ → ℕ := specBlockStart c M
  let b : ℕ → ℕ := fun n ↦ specBlockStart c M n + c n
  obtain ⟨p, hp⟩ := hisp z a b (fun n ↦ Nat.le_add_right _ _) fun n ↦ by
    dsimp only [a, b]
    rw [specBlockStart_succ]
    exact ⟨by omega, by omega⟩
  refine ⟨p, fun n j hj ↦ ?_⟩
  have hstep := hp n (a n + j) (Nat.le_add_right _ _) (Nat.add_le_add_left hj _)
  rwa [Nat.add_sub_cancel_left] at hstep

/-- Block-pattern shadowing extracted directly from
`PaperLib.Dynamics.HasInfiniteOrbitSpecification` and surjectivity of `f`. -/
theorem HasInfiniteOrbitSpecification.shadow_pattern {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (h : HasInfiniteOrbitSpecification f) (hsurj : Function.Surjective f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (z : ℕ → X) (c : ℕ → ℕ) (M : ℕ), N ≤ M →
      ∃ p : X, ∀ n j : ℕ, j ≤ c n →
        dist (f^[specBlockStart c M n + j] p) (f^[j] (z n)) < δ :=
  (h.hasInfiniteSpecification hsurj).shadow_pattern hδ

end BlockPattern

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- **Positive witness**: multiplication by `2` on `ℝ` is locally distance expanding with radius
`1` and factor `3 / 2`. -/
theorem isLocallyExpandingWith_two_mul_real :
    IsLocallyExpandingWith (fun x : ℝ ↦ 2 * x) 1 (3 / 2) := by
  refine ⟨zero_lt_one, by norm_num, fun x y hpos _ ↦ ?_⟩
  rw [Real.dist_eq] at hpos
  simp only [Real.dist_eq]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **Positive witness**: multiplication by `2` on `ℝ` is locally distance expanding. -/
theorem isLocallyExpanding_two_mul_real : IsLocallyExpanding (fun x : ℝ ↦ 2 * x) :=
  ⟨1, 3 / 2, isLocallyExpandingWith_two_mul_real⟩

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with the dyadically weighted
metric `Dynamics.shiftWeightedMetricSpace Bool` satisfies
`PaperLib.Dynamics.HasInfiniteSpecification`. -/
theorem hasInfiniteSpecification_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasInfiniteSpecification ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  hasInfiniteSpecification_of_hasSpecification (twoSidedShift Bool).continuous
    hasSpecification_twoSidedShift_bool_weighted

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with the dyadically weighted
metric `Dynamics.shiftWeightedMetricSpace Bool` satisfies
`PaperLib.Dynamics.HasInfiniteOrbitSpecification`. -/
theorem hasInfiniteOrbitSpecification_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasInfiniteOrbitSpecification ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  (hasInfiniteOrbitSpecification_iff_hasInfiniteSpecification
    (twoSidedShift Bool).surjective).mpr hasInfiniteSpecification_twoSidedShift_bool_weighted

/-- **Negative witness**: on any non-discrete metric space `X`, `id : X → X` is not locally
expanding. (Non-discreteness is necessary: on a discrete `0-1` metric space such as `Bool`, `id`
satisfies `IsLocallyExpandingWith id (1 / 2) 2` vacuously.) -/
theorem not_isLocallyExpanding_id {X : Type*} [MetricSpace X] (hnd : ¬ DiscreteTopology X) :
    ¬ IsLocallyExpanding (id : X → X) := by
  rintro ⟨η, lam, hη, hlam, hexp⟩
  have hex : ∃ x : X, ¬ IsOpen ({x} : Set X) := by
    by_contra hopen
    push Not at hopen
    exact hnd (discreteTopology_iff_isOpen_singleton.mpr hopen)
  obtain ⟨x, hx⟩ := hex
  have hsub : ¬ Metric.ball x η ⊆ {x} := fun hball ↦ hx <| by
    have heq : Metric.ball x η = {x} :=
      Set.Subset.antisymm hball (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hη))
    rw [← heq]
    exact Metric.isOpen_ball
  rw [Set.not_subset] at hsub
  obtain ⟨y, hy_ball, hy_ne⟩ := hsub
  have hpos : 0 < dist x y := dist_pos.mpr (Ne.symm (Set.mem_singleton_iff.not.mp hy_ne))
  have hlt : dist x y < η := by rw [dist_comm]; exact Metric.mem_ball.mp hy_ball
  have hgrow := hexp hpos hlt
  simp only [id_eq] at hgrow
  nlinarith

/-- **Negative witness**: on any nontrivial connected metric space `X`, `id : X → X` is not locally
expanding. -/
theorem not_isLocallyExpanding_id_of_connected {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [Nontrivial X] : ¬ IsLocallyExpanding (id : X → X) := by
  refine not_isLocallyExpanding_id fun hdisc ↦ ?_
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hclopen : IsClopen ({x₀} : Set X) := ⟨isClosed_singleton, isOpen_discrete {x₀}⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact (Set.singleton_nonempty x₀).ne_empty hempty
  · have hmem : x₁ ∈ ({x₀} : Set X) := by rw [huniv]; exact Set.mem_univ x₁
    exact hne (Set.mem_singleton_iff.mp hmem).symm

/-- **Negative witness**: the identity map on `ℝ` is not locally expanding. -/
theorem not_isLocallyExpanding_id_real : ¬ IsLocallyExpanding (id : ℝ → ℝ) :=
  fun h ↦ not_isPositivelyExpansive_id_real h.isPositivelyExpansive

/-- **Negative witness**: on any nontrivial metric space `X`, `id : X → X` does not satisfy
`PaperLib.Dynamics.HasOrbitSpecification`. -/
theorem not_hasOrbitSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasOrbitSpecification (id : X → X) := by
  intro h
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  obtain ⟨N, hN, hsp⟩ := h (dist x₀ x₁ / 2) (half_pos (dist_pos.mpr hne))
  let x : Fin 2 → X := ![x₀, x₁]
  let a : Fin 2 → ℕ := ![0, N]
  obtain ⟨p, hp⟩ := hsp 2 (by omega) x a a (fun _ ↦ le_rfl) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    simpa [a] using hN
  have h0 := hp 0 0 (by simp [a]) (by simp [a])
  have h1 := hp 1 N (by simp [a]) (by simp [a])
  simp only [Function.iterate_id, id_eq, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  linarith [dist_triangle_left x₀ x₁ p]

/-- **Negative witness**: on any nontrivial metric space `X`, `id : X → X` does not satisfy
`PaperLib.Dynamics.HasInfiniteOrbitSpecification`. -/
theorem not_hasInfiniteOrbitSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasInfiniteOrbitSpecification (id : X → X) :=
  fun h ↦ not_hasOrbitSpecification_id h.hasOrbitSpecification

end Witnesses

end PaperLib.Dynamics
