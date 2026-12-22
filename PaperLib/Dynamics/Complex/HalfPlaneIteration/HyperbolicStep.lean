/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.HalfPlaneIteration.Herglotz
public import PaperLib.Dynamics.HolomorphicSemigroup.FiniteShift

/-!
# Finite Shift, Hyperbolic Step, and Basepoint Independence on `ℍ` and `𝔻`

Shift and hyperbolic-step classifications for parabolic self-maps of `ℍ = upperHalfPlaneSet` at
`∞` and `𝔻 = Metric.ball (0 : ℂ) 1` at `τ ∈ ∂𝔻`: dichotomies, Schwarz–Pick step monotonicity,
Cayley transfers (`uhpToDiscConj`, `discToUHPConj`), basepoint independence on `ℍ` and `𝔻`, a
bridge from `IsFiniteShiftSemigroup`, and translation witnesses (`z + β`, `z + I`).

## Main declarations

- Shift & step predicates and dichotomies: `Complex.IsFiniteShiftUHP`,
  `Complex.IsInfiniteShiftUHP`, `Complex.IsFiniteShiftDiscAt`, `Complex.IsInfiniteShiftDiscAt`,
  `Complex.IsParabolicAtInf.finiteShift_or_infiniteShift`,
  `Complex.IsParabolicDiscAt.finiteShift_or_infiniteShift`, `Complex.IsZeroHyperbolicStepUHP`,
  `Complex.IsPositiveHyperbolicStepUHP`, `Complex.IsZeroHyperbolicStepDiscAt`,
  `Complex.IsPositiveHyperbolicStepDiscAt`,
  `Complex.IsParabolicAtInf.zeroHyperbolicStep_or_positiveHyperbolicStep`,
  `Complex.IsParabolicDiscAt.zeroHyperbolicStep_or_positiveHyperbolicStep`.
- Monotonicity, Cayley transfers, basepoint, semigroup bridge, and witnesses:
  `Complex.IsParabolicAtInf.antitone_uhpPseudoHyperbolicDist_iterate`,
  `Complex.IsParabolicAtInf.exists_tendsto_uhpPseudoHyperbolicDist_iterate`,
  `Complex.isParabolicDiscAt_iff_isParabolicAtInf`,
  `Complex.isZeroHyperbolicStepUHP_iff_isZeroHyperbolicStepDiscAt`,
  `Complex.isPositiveHyperbolicStepUHP_iff_isPositiveHyperbolicStepDiscAt`,
  `Complex.isZeroHyperbolicStepDiscAt_iff_isZeroHyperbolicStepUHP`,
  `Complex.isPositiveHyperbolicStepDiscAt_iff_isPositiveHyperbolicStepUHP`,
  `Complex.mem_horodisk_iff_inv_lt_im_cayleyToUHP`,
  `Complex.notMem_horodisk_iff_im_cayleyToUHP_le`, `Complex.IsFiniteShiftUHP.bddAbove_im_iterate`,
  `Complex.IsFiniteShiftUHP.tendsto_im_iterate`,
  `Complex.IsInfiniteShiftUHP.tendsto_im_iterate_atTop`,
  `Complex.IsFiniteShiftDiscAt.forall_exists_horodisk_disjoint`,
  `Complex.isFiniteShiftUHP_iff_isFiniteShiftDiscAt`,
  `Complex.isFiniteShiftDiscAt_iff_isFiniteShiftUHP`,
  `Complex.IsFiniteShiftSemigroup.isParabolicDiscAt_one`,
  `Complex.IsFiniteShiftSemigroup.isFiniteShiftDiscAt_one`, `Complex.isFiniteShiftUHP_add_real`,
  `Complex.isPositiveHyperbolicStepUHP_add_real`, `Complex.isParabolicAtInf_add_I`,
  `Complex.isInfiniteShiftUHP_add_I`, `Complex.isZeroHyperbolicStepUHP_add_I`.

## References

* Francisco J. Cruz-Zamorano, *Characterization of finite shift via Herglotz's representation*,
  arXiv:2407.10664 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate OnePoint

namespace Complex

/-! ### Section 1: Shift and Hyperbolic-Step Predicates and Dichotomies -/

section ShiftAndStepPredicates

private lemma prop_dichotomy {P Q : Prop} (hnp : P → ¬ Q) (hpn : ¬ P → Q) :
    (P ∨ Q) ∧ ¬ (P ∧ Q) := by
  by_cases h : P
  · exact ⟨Or.inl h, fun ⟨_, hq⟩ ↦ hnp h hq⟩
  · exact ⟨Or.inr (hpn h), fun ⟨hp, _⟩ ↦ h hp⟩

/-- A parabolic map `f` at `∞` has **finite shift** if some orbit `(f^[n] z₀).im` is bounded. -/
@[expose] def IsFiniteShiftUHP (f : ℂ → ℂ) : Prop :=
  IsParabolicAtInf f ∧ ∃ z₀ ∈ upperHalfPlaneSet, BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im)

/-- Definitional formula for `Complex.IsFiniteShiftUHP`. -/
theorem isFiniteShiftUHP_def (f : ℂ → ℂ) : IsFiniteShiftUHP f ↔ IsParabolicAtInf f ∧
    ∃ z₀ ∈ upperHalfPlaneSet, BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im) := Iff.rfl

/-- Characterization of `Complex.IsFiniteShiftUHP`. -/
@[simp, grind =] theorem isFiniteShiftUHP_iff {f : ℂ → ℂ} : IsFiniteShiftUHP f ↔
    IsParabolicAtInf f ∧ ∃ z₀ ∈ upperHalfPlaneSet,
      BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im) := Iff.rfl

/-- A parabolic map `f` at `∞` has **infinite shift** if every `(f^[n] z₀).im` is unbounded. -/
@[expose] def IsInfiniteShiftUHP (f : ℂ → ℂ) : Prop :=
  IsParabolicAtInf f ∧ ∀ z₀ ∈ upperHalfPlaneSet, ¬ BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im)

/-- Definitional formula for `Complex.IsInfiniteShiftUHP`. -/
theorem isInfiniteShiftUHP_def (f : ℂ → ℂ) : IsInfiniteShiftUHP f ↔ IsParabolicAtInf f ∧
    ∀ z₀ ∈ upperHalfPlaneSet, ¬ BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im) := Iff.rfl

/-- Characterization of `Complex.IsInfiniteShiftUHP`. -/
@[simp, grind =] theorem isInfiniteShiftUHP_iff {f : ℂ → ℂ} : IsInfiniteShiftUHP f ↔
    IsParabolicAtInf f ∧ ∀ z₀ ∈ upperHalfPlaneSet,
      ¬ BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im) := Iff.rfl

/-- Dichotomy for parabolic maps at `∞`: finite shift vs. infinite shift. -/
theorem IsParabolicAtInf.finiteShift_or_infiniteShift {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    (IsFiniteShiftUHP f ∨ IsInfiniteShiftUHP f) ∧
      ¬ (IsFiniteShiftUHP f ∧ IsInfiniteShiftUHP f) :=
  prop_dichotomy (fun ⟨_, z₀, hz₀, hb⟩ ⟨_, hinf⟩ ↦ hinf z₀ hz₀ hb) fun hn ↦
    ⟨hf, fun z₀ hz₀ hb ↦ hn ⟨hf, z₀, hz₀, hb⟩⟩

/-- A parabolic disc map `g` at `τ` has **finite shift** if some orbit avoids some horodisk. -/
@[expose] def IsFiniteShiftDiscAt (g : ℂ → ℂ) (τ : ℂ) : Prop := IsParabolicDiscAt g τ ∧
  ∃ w₀ ∈ ball (0 : ℂ) 1, ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, g^[n] w₀ ∉ horodisk τ R

/-- Definitional formula for `Complex.IsFiniteShiftDiscAt`. -/
theorem isFiniteShiftDiscAt_def (g : ℂ → ℂ) (τ : ℂ) : IsFiniteShiftDiscAt g τ ↔
    IsParabolicDiscAt g τ ∧ ∃ w₀ ∈ ball (0 : ℂ) 1,
      ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, g^[n] w₀ ∉ horodisk τ R := Iff.rfl

/-- Characterization of `Complex.IsFiniteShiftDiscAt`. -/
@[simp, grind =] theorem isFiniteShiftDiscAt_iff {g : ℂ → ℂ} {τ : ℂ} :
    IsFiniteShiftDiscAt g τ ↔ IsParabolicDiscAt g τ ∧
      ∃ w₀ ∈ ball (0 : ℂ) 1, ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, g^[n] w₀ ∉ horodisk τ R := Iff.rfl

/-- A parabolic disc map `g` at `τ` has **infinite shift** if every orbit hits every horodisk. -/
@[expose] def IsInfiniteShiftDiscAt (g : ℂ → ℂ) (τ : ℂ) : Prop := IsParabolicDiscAt g τ ∧
  ∀ w₀ ∈ ball (0 : ℂ) 1, ∀ R : ℝ, 0 < R → ∃ n : ℕ, g^[n] w₀ ∈ horodisk τ R

/-- Definitional formula for `Complex.IsInfiniteShiftDiscAt`. -/
theorem isInfiniteShiftDiscAt_def (g : ℂ → ℂ) (τ : ℂ) : IsInfiniteShiftDiscAt g τ ↔
    IsParabolicDiscAt g τ ∧ ∀ w₀ ∈ ball (0 : ℂ) 1,
      ∀ R : ℝ, 0 < R → ∃ n : ℕ, g^[n] w₀ ∈ horodisk τ R := Iff.rfl

/-- Characterization of `Complex.IsInfiniteShiftDiscAt`. -/
@[simp, grind =] theorem isInfiniteShiftDiscAt_iff {g : ℂ → ℂ} {τ : ℂ} :
    IsInfiniteShiftDiscAt g τ ↔ IsParabolicDiscAt g τ ∧
      ∀ w₀ ∈ ball (0 : ℂ) 1, ∀ R : ℝ, 0 < R → ∃ n : ℕ, g^[n] w₀ ∈ horodisk τ R := Iff.rfl

/-- Dichotomy for parabolic disc maps at `τ`: finite shift vs. infinite shift. -/
theorem IsParabolicDiscAt.finiteShift_or_infiniteShift {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsParabolicDiscAt g τ) :
    (IsFiniteShiftDiscAt g τ ∨ IsInfiniteShiftDiscAt g τ) ∧
      ¬ (IsFiniteShiftDiscAt g τ ∧ IsInfiniteShiftDiscAt g τ) :=
  prop_dichotomy
    (fun ⟨_, w₀, hw₀, R, hR, hav⟩ ⟨_, hinf⟩ ↦ let ⟨n, hn⟩ := hinf w₀ hw₀ R hR; hav n hn)
    fun hn ↦ ⟨hg, fun w₀ hw₀ R hR ↦ by
      by_contra hno; push Not at hno; exact hn ⟨hg, w₀, hw₀, R, hR, hno⟩⟩

/-- A parabolic map `f` at `∞` has **zero hyperbolic step** if step distances tend to `0`. -/
@[expose] def IsZeroHyperbolicStepUHP (f : ℂ → ℂ) : Prop :=
  IsParabolicAtInf f ∧ ∃ z₀ ∈ upperHalfPlaneSet,
    Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0)

/-- Definitional formula for `Complex.IsZeroHyperbolicStepUHP`. -/
theorem isZeroHyperbolicStepUHP_def (f : ℂ → ℂ) : IsZeroHyperbolicStepUHP f ↔
    IsParabolicAtInf f ∧ ∃ z₀ ∈ upperHalfPlaneSet,
      Tendsto (fun n ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0) := Iff.rfl

/-- Characterization of `Complex.IsZeroHyperbolicStepUHP`. -/
@[simp, grind =] theorem isZeroHyperbolicStepUHP_iff {f : ℂ → ℂ} : IsZeroHyperbolicStepUHP f ↔
    IsParabolicAtInf f ∧ ∃ z₀ ∈ upperHalfPlaneSet,
      Tendsto (fun n ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0) := Iff.rfl

/-- A parabolic map `f` at `∞` has **positive hyperbolic step** if no orbit's step tends to `0`. -/
@[expose] def IsPositiveHyperbolicStepUHP (f : ℂ → ℂ) : Prop :=
  IsParabolicAtInf f ∧ ∀ z₀ ∈ upperHalfPlaneSet,
    ¬ Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0)

/-- Definitional formula for `Complex.IsPositiveHyperbolicStepUHP`. -/
theorem isPositiveHyperbolicStepUHP_def (f : ℂ → ℂ) : IsPositiveHyperbolicStepUHP f ↔
    IsParabolicAtInf f ∧ ∀ z₀ ∈ upperHalfPlaneSet,
      ¬ Tendsto (fun n ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0) := Iff.rfl

/-- Characterization of `Complex.IsPositiveHyperbolicStepUHP`. -/
@[simp, grind =] theorem isPositiveHyperbolicStepUHP_iff {f : ℂ → ℂ} :
    IsPositiveHyperbolicStepUHP f ↔ IsParabolicAtInf f ∧ ∀ z₀ ∈ upperHalfPlaneSet,
      ¬ Tendsto (fun n ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0) := Iff.rfl

/-- Dichotomy for parabolic maps at `∞`: zero hyperbolic step vs. positive hyperbolic step. -/
theorem IsParabolicAtInf.zeroHyperbolicStep_or_positiveHyperbolicStep {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) :
    (IsZeroHyperbolicStepUHP f ∨ IsPositiveHyperbolicStepUHP f) ∧
      ¬ (IsZeroHyperbolicStepUHP f ∧ IsPositiveHyperbolicStepUHP f) :=
  prop_dichotomy (fun ⟨_, z₀, hz₀, ht⟩ ⟨_, hpos⟩ ↦ hpos z₀ hz₀ ht) fun hn ↦
    ⟨hf, fun z₀ hz₀ ht ↦ hn ⟨hf, z₀, hz₀, ht⟩⟩

/-- A parabolic disc map `g` at `τ` has **zero hyperbolic step** if step distances tend to `0`. -/
@[expose] def IsZeroHyperbolicStepDiscAt (g : ℂ → ℂ) (τ : ℂ) : Prop :=
  IsParabolicDiscAt g τ ∧ ∃ w₀ ∈ ball (0 : ℂ) 1,
    Tendsto (fun n : ℕ ↦ TauCeti.pseudoHyperbolicExpr (g^[n + 1] w₀) (g^[n] w₀)) atTop (𝓝 0)

/-- Definitional formula for `Complex.IsZeroHyperbolicStepDiscAt`. -/
theorem isZeroHyperbolicStepDiscAt_def (g : ℂ → ℂ) (τ : ℂ) : IsZeroHyperbolicStepDiscAt g τ ↔
    IsParabolicDiscAt g τ ∧ ∃ w₀ ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ TauCeti.pseudoHyperbolicExpr (g^[n + 1] w₀) (g^[n] w₀))
        atTop (𝓝 0) := Iff.rfl

/-- Characterization of `Complex.IsZeroHyperbolicStepDiscAt`. -/
@[simp, grind =] theorem isZeroHyperbolicStepDiscAt_iff {g : ℂ → ℂ} {τ : ℂ} :
    IsZeroHyperbolicStepDiscAt g τ ↔ IsParabolicDiscAt g τ ∧ ∃ w₀ ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ TauCeti.pseudoHyperbolicExpr (g^[n + 1] w₀) (g^[n] w₀))
        atTop (𝓝 0) := Iff.rfl

/-- A parabolic disc map `g` at `τ` has **positive hyperbolic step** if no step tends to `0`. -/
@[expose] def IsPositiveHyperbolicStepDiscAt (g : ℂ → ℂ) (τ : ℂ) : Prop :=
  IsParabolicDiscAt g τ ∧ ∀ w₀ ∈ ball (0 : ℂ) 1,
    ¬ Tendsto (fun n : ℕ ↦ TauCeti.pseudoHyperbolicExpr (g^[n + 1] w₀) (g^[n] w₀)) atTop (𝓝 0)

/-- Definitional formula for `Complex.IsPositiveHyperbolicStepDiscAt`. -/
theorem isPositiveHyperbolicStepDiscAt_def (g : ℂ → ℂ) (τ : ℂ) :
    IsPositiveHyperbolicStepDiscAt g τ ↔ IsParabolicDiscAt g τ ∧ ∀ w₀ ∈ ball (0 : ℂ) 1,
      ¬ Tendsto (fun n ↦ TauCeti.pseudoHyperbolicExpr (g^[n + 1] w₀) (g^[n] w₀))
        atTop (𝓝 0) := Iff.rfl

/-- Characterization of `Complex.IsPositiveHyperbolicStepDiscAt`. -/
@[simp, grind =] theorem isPositiveHyperbolicStepDiscAt_iff {g : ℂ → ℂ} {τ : ℂ} :
    IsPositiveHyperbolicStepDiscAt g τ ↔ IsParabolicDiscAt g τ ∧ ∀ w₀ ∈ ball (0 : ℂ) 1,
      ¬ Tendsto (fun n ↦ TauCeti.pseudoHyperbolicExpr (g^[n + 1] w₀) (g^[n] w₀))
        atTop (𝓝 0) := Iff.rfl

/-- Dichotomy for parabolic disc maps at `τ`: zero vs. positive hyperbolic step. -/
theorem IsParabolicDiscAt.zeroHyperbolicStep_or_positiveHyperbolicStep {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsParabolicDiscAt g τ) :
    (IsZeroHyperbolicStepDiscAt g τ ∨ IsPositiveHyperbolicStepDiscAt g τ) ∧
      ¬ (IsZeroHyperbolicStepDiscAt g τ ∧ IsPositiveHyperbolicStepDiscAt g τ) :=
  prop_dichotomy (fun ⟨_, w₀, hw₀, ht⟩ ⟨_, hpos⟩ ↦ hpos w₀ hw₀ ht) fun hn ↦
    ⟨hg, fun w₀ hw₀ ht ↦ hn ⟨hg, w₀, hw₀, ht⟩⟩

end ShiftAndStepPredicates

/-! ### Section 2: Schwarz–Pick Monotonicity and Cayley Transfer of Hyperbolic Step -/

section HyperbolicStepTransfer

private lemma uhpPoincareDist_iterate_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) {z w : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    ∀ n : ℕ, uhpPoincareDist (f^[n] z) (f^[n] w) ≤ uhpPoincareDist z w
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (uhpPoincareDist_map_le hd hm (hm.iterate n hz) (hm.iterate n hw)).trans
      (uhpPoincareDist_iterate_le hd hm hz hw n)

private lemma hyperbolicDist_iterate_le {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1)
    (hv : v ∈ ball (0 : ℂ) 1) :
    ∀ n : ℕ, TauCeti.hyperbolicDist (g^[n] u) (g^[n] v) ≤ TauCeti.hyperbolicDist u v
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (TauCeti.hyperbolicDist_map_le hd hm (hm.iterate n hu) (hm.iterate n hv)).trans
      (hyperbolicDist_iterate_le hd hm hu hv n)

/-- **Schwarz–Pick monotonicity of step distances on `ℍ`**: for any `IsParabolicAtInf f` and
`z ∈ upperHalfPlaneSet`, `n ↦ uhpPseudoHyperbolicDist (f^[n + 1] z) (f^[n] z)` is antitone. -/
theorem IsParabolicAtInf.antitone_uhpPseudoHyperbolicDist_iterate {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Antitone (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z) (f^[n] z)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h := uhpPseudoHyperbolicDist_map_le hf.1.1 hf.1.2.1
    (hf.1.2.1.iterate (n + 1) hz) (hf.1.2.1.iterate n hz)
  rwa [← Function.iterate_succ_apply' f (n + 1) z, ← Function.iterate_succ_apply' f n z] at h

/-- **Existence of the limiting hyperbolic step**: for `IsParabolicAtInf f` and
`z ∈ upperHalfPlaneSet`, `uhpPseudoHyperbolicDist (f^[n + 1] z) (f^[n] z)` tends to `L ∈ [0, 1)`. -/
theorem IsParabolicAtInf.exists_tendsto_uhpPseudoHyperbolicDist_iterate {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∃ L ∈ Ico (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z) (f^[n] z)) atTop (𝓝 L) := by
  let a : ℕ → ℝ := fun n ↦ uhpPseudoHyperbolicDist (f^[n + 1] z) (f^[n] z)
  have hbdd : BddBelow (Set.range a) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact uhpPseudoHyperbolicDist_nonneg _ _⟩
  exact ⟨⨅ n : ℕ, a n, ⟨le_ciInf fun n ↦ uhpPseudoHyperbolicDist_nonneg _ _,
      (ciInf_le hbdd 0).trans_lt
        (by simpa [a] using uhpPseudoHyperbolicDist_lt_one (hf.1.2.1 hz) hz)⟩,
    tendsto_atTop_ciInf (hf.antitone_uhpPseudoHyperbolicDist_iterate hz) hbdd⟩

private lemma pseudoHyperbolicExpr_iterate_uhpToDiscConj {f : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (n : ℕ) :
    TauCeti.pseudoHyperbolicExpr ((uhpToDiscConj τ f)^[n + 1] w) ((uhpToDiscConj τ f)^[n] w) =
      uhpPseudoHyperbolicDist (f^[n + 1] (cayleyToUHP τ w)) (f^[n] (cayleyToUHP τ w)) := by
  rw [iterate_uhpToDiscConj hτ hm (n + 1) w hw, iterate_uhpToDiscConj hτ hm n w hw]
  have hz : cayleyToUHP τ w ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP hτ).mapsTo hw
  exact pseudoHyperbolicExpr_uhpToDisc hτ (hm.iterate (n + 1) hz) (hm.iterate n hz)

private lemma uhpPseudoHyperbolicDist_iterate_uhpToDisc {f : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (n : ℕ) :
    uhpPseudoHyperbolicDist (f^[n + 1] z) (f^[n] z) =
      TauCeti.pseudoHyperbolicExpr ((uhpToDiscConj τ f)^[n + 1] (uhpToDisc τ z))
        ((uhpToDiscConj τ f)^[n] (uhpToDisc τ z)) := by
  rw [pseudoHyperbolicExpr_iterate_uhpToDiscConj hτ hm ((bijOn_uhpToDisc hτ).mapsTo hz) n,
    cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg hz.le)]

private lemma uhpToDiscConj_discToUHPConj_eqOn {g : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hm : MapsTo g (ball 0 1) (ball 0 1)) :
    EqOn (uhpToDiscConj τ (discToUHPConj τ g)) g (ball (0 : ℂ) 1) := fun w hw ↦ by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hw_ne : w ≠ τ := fun h ↦ (mem_ball_zero_iff.mp hw).ne (by rw [h, hτ])
  have hgw_ne : g w ≠ τ := fun h ↦ (mem_ball_zero_iff.mp (hm hw)).ne (by rw [h, hτ])
  rw [uhpToDiscConj_def, discToUHPConj_def, uhpToDisc_cayleyToUHP hτ0 hw_ne,
    uhpToDisc_cayleyToUHP hτ0 hgw_ne]

private lemma iterate_eqOn_of_eqOn {g₁ g₂ : ℂ → ℂ} (hm₁ : MapsTo g₁ (ball 0 1) (ball 0 1))
    (heq : EqOn g₁ g₂ (ball (0 : ℂ) 1)) :
    ∀ n : ℕ, EqOn (g₁^[n]) (g₂^[n]) (ball (0 : ℂ) 1)
  | 0, _, _ => rfl
  | n + 1, w, hw => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iterate_eqOn_of_eqOn hm₁ heq n hw,
        heq (by rw [← iterate_eqOn_of_eqOn hm₁ heq n hw]; exact hm₁.iterate n hw)]

private lemma isParabolicDiscAt_of_eqOn {g₁ g₂ : ℂ → ℂ} {τ : ℂ}
    (heq : EqOn g₁ g₂ (ball (0 : ℂ) 1)) (hg₁ : IsParabolicDiscAt g₁ τ) :
    IsParabolicDiscAt g₂ τ := by
  obtain ⟨hd, hm, hnf, hang⟩ := isParabolicDiscAt_iff.mp hg₁
  obtain ⟨hτ, _, hlim⟩ := hasAngularDerivAt_iff.mp hang
  refine isParabolicDiscAt_iff.mpr ⟨hd.congr heq.symm, fun w hw ↦ heq hw ▸ hm hw,
    fun w hw ↦ heq hw ▸ hnf w hw, hasAngularDerivAt_iff.mpr ⟨hτ, hτ, hasNontangentialLimit_iff.mpr
      fun M hM ↦ ((hasNontangentialLimit_iff.mp hlim) M hM).congr' ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with w hw; rw [heq (stolzRegion_subset_ball τ M hw)]

/-- **Cayley parabolicity equivalence (`discToUHPConj`)**: `g` is parabolic at `τ` iff
`discToUHPConj τ g` is parabolic at `∞`. -/
theorem isParabolicDiscAt_iff_isParabolicAtInf {g : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hm : MapsTo g (ball 0 1) (ball 0 1)) :
    IsParabolicDiscAt g τ ↔ IsParabolicAtInf (discToUHPConj τ g) := by
  have heq := uhpToDiscConj_discToUHPConj_eqOn hτ hm
  have hpar := isParabolicAtInf_iff_isParabolicDiscAt hτ
    (differentiableOn_discToUHPConj hτ hd hm) (mapsTo_discToUHPConj hτ hm)
  exact ⟨fun hg ↦ hpar.mpr (isParabolicDiscAt_of_eqOn heq.symm hg),
    fun hf ↦ isParabolicDiscAt_of_eqOn heq (hpar.mp hf)⟩

/-- **Cayley transfer of zero hyperbolic step (`uhpToDiscConj`)**. -/
theorem isZeroHyperbolicStepUHP_iff_isZeroHyperbolicStepDiscAt {f : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    IsZeroHyperbolicStepUHP f ↔ IsZeroHyperbolicStepDiscAt (uhpToDiscConj τ f) τ := by
  have hp_iff := isParabolicAtInf_iff_isParabolicDiscAt hτ hd hm
  exact ⟨fun ⟨hf, z₀, hz₀, ht⟩ ↦ ⟨hp_iff.mp hf, uhpToDisc τ z₀, (bijOn_uhpToDisc hτ).mapsTo hz₀,
      ht.congr fun n ↦ uhpPseudoHyperbolicDist_iterate_uhpToDisc hτ hm hz₀ n⟩,
    fun ⟨hg, w₀, hw₀, ht⟩ ↦ ⟨hp_iff.mpr hg, cayleyToUHP τ w₀, (bijOn_cayleyToUHP hτ).mapsTo hw₀,
      ht.congr fun n ↦ pseudoHyperbolicExpr_iterate_uhpToDiscConj hτ hm hw₀ n⟩⟩

/-- **Cayley transfer of positive hyperbolic step (`uhpToDiscConj`)**. -/
theorem isPositiveHyperbolicStepUHP_iff_isPositiveHyperbolicStepDiscAt {f : ℂ → ℂ} {τ : ℂ}
    (hτ : ‖τ‖ = 1) (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    IsPositiveHyperbolicStepUHP f ↔ IsPositiveHyperbolicStepDiscAt (uhpToDiscConj τ f) τ := by
  have hp_iff := isParabolicAtInf_iff_isParabolicDiscAt hτ hd hm
  exact ⟨fun ⟨hf, hpos⟩ ↦ ⟨hp_iff.mp hf, fun w₀ hw₀ ht ↦ hpos (cayleyToUHP τ w₀)
      ((bijOn_cayleyToUHP hτ).mapsTo hw₀)
      (ht.congr fun n ↦ pseudoHyperbolicExpr_iterate_uhpToDiscConj hτ hm hw₀ n)⟩,
    fun ⟨hg, hpos⟩ ↦ ⟨hp_iff.mpr hg, fun z₀ hz₀ ht ↦ hpos (uhpToDisc τ z₀)
      ((bijOn_uhpToDisc hτ).mapsTo hz₀)
      (ht.congr fun n ↦ uhpPseudoHyperbolicDist_iterate_uhpToDisc hτ hm hz₀ n)⟩⟩

/-- **Cayley transfer of zero hyperbolic step (`discToUHPConj`)**. -/
theorem isZeroHyperbolicStepDiscAt_iff_isZeroHyperbolicStepUHP {g : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hm : MapsTo g (ball 0 1) (ball 0 1)) :
    IsZeroHyperbolicStepDiscAt g τ ↔ IsZeroHyperbolicStepUHP (discToUHPConj τ g) := by
  have heq := uhpToDiscConj_discToUHPConj_eqOn hτ hm
  have hit := iterate_eqOn_of_eqOn (mapsTo_uhpToDiscConj hτ (mapsTo_discToUHPConj hτ hm)) heq
  rw [isZeroHyperbolicStepUHP_iff_isZeroHyperbolicStepDiscAt hτ
    (differentiableOn_discToUHPConj hτ hd hm) (mapsTo_discToUHPConj hτ hm)]
  exact ⟨fun ⟨hg, w₀, hw₀, ht⟩ ↦ ⟨isParabolicDiscAt_of_eqOn heq.symm hg, w₀, hw₀,
      ht.congr fun n ↦ by rw [hit (n + 1) hw₀, hit n hw₀]⟩,
    fun ⟨hg, w₀, hw₀, ht⟩ ↦ ⟨isParabolicDiscAt_of_eqOn heq hg, w₀, hw₀,
      ht.congr fun n ↦ by rw [hit (n + 1) hw₀, hit n hw₀]⟩⟩

/-- **Cayley transfer of positive hyperbolic step (`discToUHPConj`)**. -/
theorem isPositiveHyperbolicStepDiscAt_iff_isPositiveHyperbolicStepUHP {g : ℂ → ℂ} {τ : ℂ}
    (hτ : ‖τ‖ = 1) (hd : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) :
    IsPositiveHyperbolicStepDiscAt g τ ↔ IsPositiveHyperbolicStepUHP (discToUHPConj τ g) := by
  have heq := uhpToDiscConj_discToUHPConj_eqOn hτ hm
  have hit := iterate_eqOn_of_eqOn (mapsTo_uhpToDiscConj hτ (mapsTo_discToUHPConj hτ hm)) heq
  rw [isPositiveHyperbolicStepUHP_iff_isPositiveHyperbolicStepDiscAt hτ
    (differentiableOn_discToUHPConj hτ hd hm) (mapsTo_discToUHPConj hτ hm)]
  exact ⟨fun ⟨hg, hpos⟩ ↦ ⟨isParabolicDiscAt_of_eqOn heq.symm hg, fun w₀ hw₀ ht ↦
      hpos w₀ hw₀ (ht.congr fun n ↦ by rw [hit (n + 1) hw₀, hit n hw₀])⟩,
    fun ⟨hg, hpos⟩ ↦ ⟨isParabolicDiscAt_of_eqOn heq hg, fun w₀ hw₀ ht ↦
      hpos w₀ hw₀ (ht.congr fun n ↦ by rw [hit (n + 1) hw₀, hit n hw₀])⟩⟩

end HyperbolicStepTransfer

/-! ### Section 3: Basepoint Independence and Cayley Horodisk Equivalence -/

section BasepointIndependence

/-- **Cayley horodisk equivalence**: for `‖τ‖ = 1`,
`w ∈ ball 0 1`, and `R > 0`, `w ∈ horodisk τ R ↔ R⁻¹ < (cayleyToUHP τ w).im`. -/
theorem mem_horodisk_iff_inv_lt_im_cayleyToUHP {τ w : ℂ} (hτ : ‖τ‖ = 1)
    (hw : w ∈ ball (0 : ℂ) 1) {R : ℝ} (hR : 0 < R) :
    w ∈ horodisk τ R ↔ R⁻¹ < (cayleyToUHP τ w).im := by
  rw [mem_horodisk_iff_inv_lt_re_cayley hτ hw hR, im_cayleyToUHP_eq_re]

/-- Negated Cayley horodisk equivalence: `w ∉ horodisk τ R ↔ (cayleyToUHP τ w).im ≤ R⁻¹`. -/
theorem notMem_horodisk_iff_im_cayleyToUHP_le {τ w : ℂ} (hτ : ‖τ‖ = 1)
    (hw : w ∈ ball (0 : ℂ) 1) {R : ℝ} (hR : 0 < R) :
    w ∉ horodisk τ R ↔ (cayleyToUHP τ w).im ≤ R⁻¹ := by
  rw [mem_horodisk_iff_inv_lt_im_cayleyToUHP hτ hw hR, not_lt]

/-- **Basepoint independence of finite shift on `ℍ`**:
if `f` has finite shift at infinity, then `(f^[n] z).im` is bounded above for every `z ∈ ℍ`. -/
theorem IsFiniteShiftUHP.bddAbove_im_iterate {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    BddAbove (Set.range fun n : ℕ ↦ (f^[n] z).im) := by
  obtain ⟨hp, z₀, hz₀, B, hB⟩ := isFiniteShiftUHP_iff.mp hf
  refine ⟨B * Real.exp (2 * uhpPoincareDist z₀ z), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hz₀_n : f^[n] z₀ ∈ upperHalfPlaneSet := hp.1.2.1.iterate n hz₀
  have hsp := uhpPoincareDist_iterate_le hp.1.1 hp.1.2.1 hz₀ hz n
  exact (im_le_im_mul_exp_two_mul_uhpPoincareDist hz₀_n (hp.1.2.1.iterate n hz)).trans
    (mul_le_mul (hB ⟨n, rfl⟩) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (le_trans hz₀_n.le (hB ⟨n, rfl⟩)))

/-- **Orbit imaginary-part convergence (finite shift)**: for `IsFiniteShiftUHP f` and `z ∈ ℍ`,
`(f^[n] z).im` converges monotonically to a finite limit `Y > 0` bounding all `(f^[n] z).im`. -/
theorem IsFiniteShiftUHP.tendsto_im_iterate {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∃ Y : ℝ, 0 < Y ∧ Tendsto (fun n : ℕ ↦ (f^[n] z).im) atTop (𝓝 Y) ∧
      ∀ n : ℕ, (f^[n] z).im ≤ Y := by
  have hbdd := hf.bddAbove_im_iterate hz
  refine ⟨⨆ n : ℕ, (f^[n] z).im, lt_of_lt_of_le hz (by simpa using le_ciSup hbdd 0),
    tendsto_atTop_ciSup (hf.1.im_iterate_monotone hz) hbdd, fun n ↦ le_ciSup hbdd n⟩

/-- **Orbit imaginary-part divergence (infinite shift)**: `(f^[n] z).im → +∞` on `ℍ`. -/
theorem IsInfiniteShiftUHP.tendsto_im_iterate_atTop {f : ℂ → ℂ} (hf : IsInfiniteShiftUHP f)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ (f^[n] z).im) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M ≤ (f^[n] z).im := by
    by_contra hlt; push Not at hlt
    exact hf.2 z hz ⟨M, by rintro _ ⟨n, rfl⟩; exact (hlt n).le⟩
  exact eventually_atTop.mpr ⟨n, fun m hm ↦ hn.trans (hf.1.im_iterate_monotone hz hm)⟩

/-- **Basepoint independence of finite shift on `𝔻`**: every orbit avoids some `horodisk τ R`. -/
theorem IsFiniteShiftDiscAt.forall_exists_horodisk_disjoint {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsFiniteShiftDiscAt g τ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, g^[n] w ∉ horodisk τ R := by
  obtain ⟨hp, w₀, hw₀, R₀, hR₀, havoid⟩ := isFiniteShiftDiscAt_iff.mp hg
  obtain ⟨hd, hm, _, hang⟩ := isParabolicDiscAt_iff.mp hp
  have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp hang).1
  set C := Real.exp (2 * TauCeti.hyperbolicDist w₀ w)
  have hC_pos : 0 < C := Real.exp_pos _
  refine ⟨R₀ / C, div_pos hR₀ hC_pos, fun n ↦ ?_⟩
  rw [notMem_horodisk_iff_re_cayley_le hτ (hm.iterate n hw) (div_pos hR₀ hC_pos)]
  have hsp := hyperbolicDist_iterate_le hd hm hw₀ hw n
  have hpos0 : 0 ≤ ((τ + g^[n] w₀) / (τ - g^[n] w₀)).re := by
    rw [← im_cayleyToUHP_eq_re]; exact (im_cayleyToUHP_pos hτ (hm.iterate n hw₀)).le
  calc ((τ + g^[n] w) / (τ - g^[n] w)).re
      ≤ Real.exp (2 * TauCeti.hyperbolicDist (g^[n] w₀) (g^[n] w)) *
          ((τ + g^[n] w₀) / (τ - g^[n] w₀)).re :=
        re_cayley_le_exp_two_mul_hyperbolicDist hτ (hm.iterate n hw₀) (hm.iterate n hw)
    _ ≤ C * R₀⁻¹ := mul_le_mul (Real.exp_le_exp.mpr (by linarith))
        ((notMem_horodisk_iff_re_cayley_le hτ (hm.iterate n hw₀) hR₀).mp (havoid n))
        hpos0 hC_pos.le
    _ = (R₀ / C)⁻¹ := by field_simp [hR₀.ne', hC_pos.ne']

/-- **Cayley equivalence of finite shift (`uhpToDiscConj`)**. -/
theorem isFiniteShiftUHP_iff_isFiniteShiftDiscAt {f : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    IsFiniteShiftUHP f ↔ IsFiniteShiftDiscAt (uhpToDiscConj τ f) τ := by
  have hp_iff := isParabolicAtInf_iff_isParabolicDiscAt hτ hd hm
  constructor
  · rintro ⟨hf, z₀, hz₀, B, hB⟩
    have hM_pos : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right B 1)
    have hw₀ : uhpToDisc τ z₀ ∈ ball (0 : ℂ) 1 := (bijOn_uhpToDisc hτ).mapsTo hz₀
    refine ⟨hp_iff.mp hf, uhpToDisc τ z₀, hw₀, (max B 1)⁻¹, inv_pos.mpr hM_pos, fun n ↦ ?_⟩
    rw [notMem_horodisk_iff_im_cayleyToUHP_le hτ ((mapsTo_uhpToDiscConj hτ hm).iterate n hw₀)
        (inv_pos.mpr hM_pos), inv_inv, iterate_uhpToDiscConj hτ hm n _ hw₀,
      cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg hz₀.le),
      cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg (hm.iterate n hz₀).le)]
    exact (hB ⟨n, rfl⟩).trans (le_max_left B 1)
  · rintro ⟨hg, w₀, hw₀, R, hR, havoid⟩
    have hz₀ : cayleyToUHP τ w₀ ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP hτ).mapsTo hw₀
    refine ⟨hp_iff.mpr hg, cayleyToUHP τ w₀, hz₀, R⁻¹, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle := (notMem_horodisk_iff_im_cayleyToUHP_le hτ
      ((mapsTo_uhpToDiscConj hτ hm).iterate n hw₀) hR).mp (havoid n)
    rwa [iterate_uhpToDiscConj hτ hm n w₀ hw₀,
      cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg (hm.iterate n hz₀).le)] at hle

/-- **Cayley equivalence of finite shift (`discToUHPConj`)**. -/
theorem isFiniteShiftDiscAt_iff_isFiniteShiftUHP {g : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hm : MapsTo g (ball 0 1) (ball 0 1)) :
    IsFiniteShiftDiscAt g τ ↔ IsFiniteShiftUHP (discToUHPConj τ g) := by
  have heq := uhpToDiscConj_discToUHPConj_eqOn hτ hm
  have hit := iterate_eqOn_of_eqOn (mapsTo_uhpToDiscConj hτ (mapsTo_discToUHPConj hτ hm)) heq
  rw [isFiniteShiftUHP_iff_isFiniteShiftDiscAt hτ (differentiableOn_discToUHPConj hτ hd hm)
    (mapsTo_discToUHPConj hτ hm)]
  exact ⟨fun ⟨hg, w₀, hw₀, R, hR, hav⟩ ↦ ⟨isParabolicDiscAt_of_eqOn heq.symm hg, w₀, hw₀, R, hR,
      fun n ↦ by simpa only [hit n hw₀] using hav n⟩,
    fun ⟨hg, w₀, hw₀, R, hR, hav⟩ ↦ ⟨isParabolicDiscAt_of_eqOn heq hg, w₀, hw₀, R, hR,
      fun n ↦ by simpa only [← hit n hw₀] using hav n⟩⟩

end BasepointIndependence

/-! ### Section 4: Semigroup Bridge -/

section SemigroupBridge

private lemma iterate_one_eq_apply {φ : ℝ → ℂ → ℂ} (hφ : IsHolomorphicSemigroup φ) :
    ∀ (n : ℕ) {w : ℂ}, w ∈ ball (0 : ℂ) 1 → (φ 1)^[n] w = φ (n : ℝ) w
  | 0, w, hw => by simpa using (hφ.zero_apply hw).symm
  | n + 1, w, hw => by
      rw [Function.iterate_succ_apply', iterate_one_eq_apply hφ n hw,
        ← hφ.add_apply zero_le_one (Nat.cast_nonneg n) hw]
      push_cast; rw [add_comm]

/-- For `IsFiniteShiftSemigroup φ`, the time-one map `φ 1` is parabolic at `denjoyWolffPt φ`. -/
theorem IsFiniteShiftSemigroup.isParabolicDiscAt_one {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) : IsParabolicDiscAt (φ 1) (denjoyWolffPt φ) := by
  have hne := hφ.1; have hsemi := hne.isHolomorphicSemigroup
  refine isParabolicDiscAt_iff.mpr ⟨hsemi.differentiableOn zero_le_one,
    hsemi.mapsTo zero_le_one, fun _ hw ↦ hne.apply_ne_self one_pos hw, ?_⟩
  have hang := (hne.hasAngularDerivAt_denjoyWolffPt zero_le_one).1
  rwa [hφ.isParabolicSemigroup.2, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one] at hang

/-- For `IsFiniteShiftSemigroup φ`, the time-one map `φ 1` has finite shift at `denjoyWolffPt φ`. -/
theorem IsFiniteShiftSemigroup.isFiniteShiftDiscAt_one {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) : IsFiniteShiftDiscAt (φ 1) (denjoyWolffPt φ) := by
  obtain ⟨hne, w₀, hw₀, R, hR, havoid⟩ := isFiniteShiftSemigroup_iff.mp hφ
  refine ⟨hφ.isParabolicDiscAt_one, w₀, hw₀, R, hR, fun n ↦ ?_⟩
  rw [iterate_one_eq_apply hne.isHolomorphicSemigroup n hw₀]
  exact havoid n (Nat.cast_nonneg n)

end SemigroupBridge

/-! ### Section 5: Concrete Finite/Infinite Shift and Step Witnesses -/

section Witnesses

private lemma iterate_add_const (b z₀ : ℂ) (n : ℕ) :
    (fun z : ℂ ↦ z + b)^[n] z₀ = z₀ + (n : ℂ) * b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

/-- For nonzero `β : ℝ`, `z ↦ z + β` has finite shift at `∞`. -/
theorem isFiniteShiftUHP_add_real {β : ℝ} (hβ : β ≠ 0) :
    IsFiniteShiftUHP (fun z : ℂ ↦ z + (β : ℂ)) := by
  refine ⟨(isParabolicAtInf_add_real hβ).1, I, by simp, 1, ?_⟩
  rintro _ ⟨n, rfl⟩; dsimp only; rw [iterate_add_const]; simp

/-- For nonzero `β : ℝ`, `z ↦ z + β` has positive hyperbolic step at `∞`. -/
theorem isPositiveHyperbolicStepUHP_add_real {β : ℝ} (hβ : β ≠ 0) :
    IsPositiveHyperbolicStepUHP (fun z : ℂ ↦ z + (β : ℂ)) := by
  have hp := (isParabolicAtInf_add_real hβ).1
  refine ⟨hp, fun z₀ hz₀ htend ↦ ?_⟩
  have hconst : ∀ n : ℕ,
      uhpPseudoHyperbolicDist ((fun z : ℂ ↦ z + (β : ℂ))^[n + 1] z₀)
        ((fun z : ℂ ↦ z + (β : ℂ))^[n] z₀) = uhpPseudoHyperbolicDist (z₀ + (β : ℂ)) z₀ :=
    fun n ↦ by
      rw [iterate_add_const, iterate_add_const,
        show z₀ + ((n + 1 : ℕ) : ℂ) * (β : ℂ) = (z₀ + (β : ℂ)) + (((n : ℝ) * β : ℝ) : ℂ) by
          push_cast; ring,
        show z₀ + (n : ℂ) * (β : ℂ) = z₀ + (((n : ℝ) * β : ℝ) : ℂ) by push_cast; ring,
        uhpPseudoHyperbolicDist_add_real]
  have heq0 : uhpPseudoHyperbolicDist (z₀ + (β : ℂ)) z₀ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (htend.congr hconst)
  rw [uhpPseudoHyperbolicDist_eq_zero_iff (hp.1.2.1 hz₀) hz₀] at heq0
  exact hβ (Complex.ofReal_injective (add_eq_left.mp heq0))

/-- The vertical translation `z ↦ z + I` is parabolic with Denjoy–Wolff point at `∞`. -/
theorem isParabolicAtInf_add_I : IsParabolicAtInf (fun z : ℂ ↦ z + I) := by
  let f : ℂ → ℂ := fun z ↦ z + I
  have hf_ne : IsNonEllipticUHP f := by
    refine ⟨(differentiable_id.add_const I).differentiableOn, fun z hz ↦ ?_,
      fun _ _ hfix ↦ Complex.I_ne_zero (add_eq_left.mp hfix)⟩
    change 0 < (z + I).im; have hz_im : 0 < z.im := hz; simp only [add_im, I_im]; linarith
  have hinf : uhpDenjoyWolffPt f = ∞ := by
    rcases hf_ne.uhpDenjoyWolffPt_spec.1 with hinf | ⟨t, ht⟩
    · exact hinf
    · exfalso
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
        ((hf_ne.uhpDenjoyWolffPt_spec.2.2.1 t ht).tendsto_at
          (show I ∈ upperHalfPlaneSet by simp)) 1 one_pos)
      set n : ℕ := max N 1
      have hlt1 : ‖f^[n] I - (t : ℂ)‖ < 1 := by simpa [Complex.dist_eq] using hN n (le_max_left N 1)
      have him_eq : (f^[n] I - (t : ℂ)).im = (n : ℝ) + 1 := by
        dsimp [f]; rw [iterate_add_const]; simp [add_comm]
      have him_le : (n : ℝ) + 1 ≤ ‖f^[n] I - (t : ℂ)‖ :=
        (by rw [him_eq, abs_of_nonneg (by positivity)] :
          (n : ℝ) + 1 = |(f^[n] I - (t : ℂ)).im|).trans_le (Complex.abs_im_le_norm _)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_max_right N 1
      linarith
  refine ⟨hf_ne, hinf, fun δ _ ↦ ?_⟩
  have hI0 : Tendsto (fun z : ℂ ↦ I / z) (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_const_nhds.div_atTop (tendsto_norm_uhpInfCone δ)).congr fun z ↦ by
        rw [norm_div, Complex.norm_I])
  have hsum := (tendsto_const_nhds (x := (1 : ℂ))).add hI0
  rw [add_zero] at hsum
  refine hsum.congr' (eventually_inf_principal.mpr (Eventually.of_forall fun z hz ↦ ?_))
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have : 0 < z.im := (mem_uhpInfCone_iff.mp hz).1; simp [h0] at this
  dsimp [f]; field_simp [hz_ne]

/-- Infinite-shift witness: `z ↦ z + I` has infinite shift at `∞`. -/
theorem isInfiniteShiftUHP_add_I : IsInfiniteShiftUHP (fun z : ℂ ↦ z + I) := by
  refine ⟨isParabolicAtInf_add_I, fun z₀ hz₀ ⟨B, hB⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hle : ((fun z : ℂ ↦ z + I)^[n] z₀).im ≤ B := hB ⟨n, rfl⟩
  rw [iterate_add_const] at hle
  simp only [add_im, mul_im, natCast_re, natCast_im, I_re, I_im, mul_one, mul_zero,
    add_zero] at hle
  have hz₀_im : 0 < z₀.im := hz₀; linarith

/-- Zero-hyperbolic-step witness: `z ↦ z + I` has zero hyperbolic step at `∞`. -/
theorem isZeroHyperbolicStepUHP_add_I : IsZeroHyperbolicStepUHP (fun z : ℂ ↦ z + I) := by
  refine ⟨isParabolicAtInf_add_I, I, by simp, ?_⟩
  have hstep : ∀ n : ℕ,
      uhpPseudoHyperbolicDist ((fun z : ℂ ↦ z + I)^[n + 1] I) ((fun z : ℂ ↦ z + I)^[n] I) =
        1 / (2 * (n : ℝ) + 3) := fun n ↦ by
    rw [uhpPseudoHyperbolicDist_def, iterate_add_const, iterate_add_const]
    have hnum : I + ((n + 1 : ℕ) : ℂ) * I - (I + (n : ℂ) * I) = I := by push_cast; ring
    have hden : I + ((n + 1 : ℕ) : ℂ) * I - starRingEnd ℂ (I + (n : ℂ) * I) =
        ((2 * (n : ℝ) + 3 : ℝ) : ℂ) * I := by
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_natCast]; push_cast; ring
    rw [hnum, hden, norm_div, Complex.norm_I, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)).congr
    fun n ↦ (hstep n).symm

end Witnesses

end Complex
