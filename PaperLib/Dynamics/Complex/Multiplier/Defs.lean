module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multipliers and Periodic-Point Classification Definitions

This module defines differential multipliers of fixed and periodic points over nontrivially normed
fields together with the five dynamical fixed- and periodic-point classification predicates
(superattracting, attracting, indifferent, parabolic, and repelling) equipped with explicit
differentiability and period-positivity guards, plus their basic definitional and boundary API.

## Main declarations

- `Dynamics.fixedPtMultiplier`, `Dynamics.periodicMultiplier`, `Dynamics.minimalMultiplier`:
  derivatives of $f$, $f^{[n]}$, and the minimal-period iterate at $z \in \mathbb{K}$.
- `Dynamics.IsSuperattractingFixedPt`, `Dynamics.IsAttractingFixedPt`,
  `Dynamics.IsIndifferentFixedPt`, `Dynamics.IsParabolicFixedPt`, `Dynamics.IsRepellingFixedPt`:
  dynamical classification predicates at a fixed point.
- `Dynamics.IsSuperattractingPeriodicPt`, `Dynamics.IsAttractingPeriodicPt`,
  `Dynamics.IsIndifferentPeriodicPt`, `Dynamics.IsParabolicPeriodicPt`,
  `Dynamics.IsRepellingPeriodicPt`: positive-period counterparts and period-$0$/period-$1$ API.

## References

* U. A. Rozikov, *$p$-adic dynamical systems of the function $a x^{-2}$*, arXiv:2101.05750
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section MultiplierAndClassification

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The multiplier $\mu(f, z) := f'(z)$ of $f \colon \mathbb{K} \to \mathbb{K}$ at $z$. -/
noncomputable def fixedPtMultiplier (f : 𝕜 → 𝕜) (z : 𝕜) : 𝕜 := deriv f z

/-- Definitional unfolding of `Dynamics.fixedPtMultiplier`. -/
lemma fixedPtMultiplier_def (f : 𝕜 → 𝕜) : fixedPtMultiplier f = deriv f := rfl

/-- Pointwise evaluation of `Dynamics.fixedPtMultiplier` as `deriv f z`. -/
@[simp, grind =] lemma fixedPtMultiplier_apply (f : 𝕜 → 𝕜) (z : 𝕜) :
    fixedPtMultiplier f z = deriv f z := rfl

/-- The $n$-periodic multiplier $\mu_n(f, z) := (f^{[n]})'(z)$ of $f$ at $z \in \mathbb{K}$. -/
noncomputable def periodicMultiplier (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) : 𝕜 := deriv (f^[n]) z

/-- Definitional unfolding of `Dynamics.periodicMultiplier`. -/
lemma periodicMultiplier_def (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) :
    periodicMultiplier f n z = deriv (f^[n]) z := rfl

/-- The $0$-periodic multiplier of any map $f \colon \mathbb{K} \to \mathbb{K}$ equals $1$. -/
@[simp, grind =] lemma periodicMultiplier_zero (f : 𝕜 → 𝕜) (z : 𝕜) :
    periodicMultiplier f 0 z = 1 := by simp [periodicMultiplier_def]

/-- The $1$-periodic multiplier of $f \colon \mathbb{K} \to \mathbb{K}$ at $z$ equals $f'(z)$. -/
@[simp, grind =] lemma periodicMultiplier_one (f : 𝕜 → 𝕜) (z : 𝕜) :
    periodicMultiplier f 1 z = deriv f z := rfl

/-- The $1$-periodic multiplier coincides with `Dynamics.fixedPtMultiplier`. -/
lemma periodicMultiplier_one_eq_fixedPtMultiplier (f : 𝕜 → 𝕜) (z : 𝕜) :
    periodicMultiplier f 1 z = fixedPtMultiplier f z := rfl

/-- The minimal multiplier $\mu_{\mathrm{min}}(f, z) := \mu_p(f, z)$ where $p$ is
`Function.minimalPeriod f z`. -/
noncomputable def minimalMultiplier (f : 𝕜 → 𝕜) (z : 𝕜) : 𝕜 :=
  periodicMultiplier f (Function.minimalPeriod f z) z

/-- Definitional unfolding of `Dynamics.minimalMultiplier`. -/
lemma minimalMultiplier_def (f : 𝕜 → 𝕜) (z : 𝕜) :
    minimalMultiplier f z = periodicMultiplier f (Function.minimalPeriod f z) z := rfl

/-- The minimal multiplier of the identity map at any $z \in \mathbb{K}$ equals $1$. -/
@[simp, grind =] lemma minimalMultiplier_id (z : 𝕜) :
    minimalMultiplier (id : 𝕜 → 𝕜) z = 1 := by simp [minimalMultiplier_def]

/-- At $z \notin \mathrm{periodicPts}(f)$, `Dynamics.minimalMultiplier` equals $1$. -/
lemma minimalMultiplier_of_notMem_periodicPts {f : 𝕜 → 𝕜} {z : 𝕜}
    (hz : z ∉ Function.periodicPts f) : minimalMultiplier f z = 1 := by
  rw [minimalMultiplier_def, Function.minimalPeriod_eq_zero_of_notMem_periodicPts hz,
    periodicMultiplier_zero]

/-- At a fixed point $z$ of $f$, `Dynamics.minimalMultiplier` equals `Dynamics.fixedPtMultiplier`.
-/
lemma minimalMultiplier_of_isFixedPt {f : 𝕜 → 𝕜} {z : 𝕜} (hz : Function.IsFixedPt f z) :
    minimalMultiplier f z = fixedPtMultiplier f z := by
  rw [minimalMultiplier_def, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hz,
    periodicMultiplier_one_eq_fixedPtMultiplier]

/-- A superattracting fixed point satisfies $f(z) = z$, differentiability at $z$, and $f'(z) = 0$.
-/
def IsSuperattractingFixedPt (f : 𝕜 → 𝕜) (z : 𝕜) : Prop :=
  Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ deriv f z = 0

/-- Definitional unfolding of `Dynamics.IsSuperattractingFixedPt`. -/
lemma isSuperattractingFixedPt_def (f : 𝕜 → 𝕜) (z : 𝕜) :
    IsSuperattractingFixedPt f z =
      (Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ deriv f z = 0) := rfl

/-- Characterization of `Dynamics.IsSuperattractingFixedPt`. -/
@[simp, grind =] lemma isSuperattractingFixedPt_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsSuperattractingFixedPt f z ↔
      Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ deriv f z = 0 := Iff.rfl

/-- A superattracting fixed point $z$ of $f$ has vanishing derivative $f'(z) = 0$. -/
lemma IsSuperattractingFixedPt.deriv_eq_zero {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsSuperattractingFixedPt f z) : deriv f z = 0 := h.2.2

/-- A fixed point $z$ of $f$ with derivative $0$ is a superattracting fixed point. -/
lemma _root_.HasDerivAt.isSuperattractingFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (hfix : Function.IsFixedPt f z) (hd : HasDerivAt f 0 z) : IsSuperattractingFixedPt f z :=
  ⟨hfix, hd.differentiableAt, hd.deriv⟩

/-- An attracting fixed point satisfies $f(z) = z$, differentiability at $z$, and
$\lVert f'(z) \rVert < 1$. -/
def IsAttractingFixedPt (f : 𝕜 → 𝕜) (z : 𝕜) : Prop :=
  Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ ‖deriv f z‖ < 1

/-- Definitional unfolding of `Dynamics.IsAttractingFixedPt`. -/
lemma isAttractingFixedPt_def (f : 𝕜 → 𝕜) (z : 𝕜) :
    IsAttractingFixedPt f z =
      (Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ ‖deriv f z‖ < 1) := rfl

/-- Characterization of `Dynamics.IsAttractingFixedPt`. -/
@[simp, grind =] lemma isAttractingFixedPt_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsAttractingFixedPt f z ↔
      Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ ‖deriv f z‖ < 1 := Iff.rfl

/-- An attracting fixed point $z$ of $f$ is fixed by $f$. -/
lemma IsAttractingFixedPt.isFixedPt {f : 𝕜 → 𝕜} {z : 𝕜} (h : IsAttractingFixedPt f z) :
    Function.IsFixedPt f z := h.1

/-- An attracting fixed point $z$ of $f$ is a point of differentiability of $f$. -/
lemma IsAttractingFixedPt.differentiableAt {f : 𝕜 → 𝕜} {z : 𝕜} (h : IsAttractingFixedPt f z) :
    DifferentiableAt 𝕜 f z := h.2.1

/-- An attracting fixed point $z$ of $f$ satisfies $\lVert f'(z) \rVert < 1$. -/
lemma IsAttractingFixedPt.norm_deriv_lt_one {f : 𝕜 → 𝕜} {z : 𝕜} (h : IsAttractingFixedPt f z) :
    ‖deriv f z‖ < 1 := h.2.2

/-- An indifferent fixed point satisfies $f(z) = z$, differentiability at $z$, and
$\lVert f'(z) \rVert = 1$. -/
def IsIndifferentFixedPt (f : 𝕜 → 𝕜) (z : 𝕜) : Prop :=
  Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ ‖deriv f z‖ = 1

/-- Definitional unfolding of `Dynamics.IsIndifferentFixedPt`. -/
lemma isIndifferentFixedPt_def (f : 𝕜 → 𝕜) (z : 𝕜) :
    IsIndifferentFixedPt f z =
      (Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ ‖deriv f z‖ = 1) := rfl

/-- Characterization of `Dynamics.IsIndifferentFixedPt`. -/
@[simp, grind =] lemma isIndifferentFixedPt_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsIndifferentFixedPt f z ↔
      Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ ‖deriv f z‖ = 1 := Iff.rfl

/-- A parabolic fixed point satisfies $f(z) = z$, differentiability at $z$, and $f'(z)^m = 1$ for
some $m \ge 1$. -/
def IsParabolicFixedPt (f : 𝕜 → 𝕜) (z : 𝕜) : Prop :=
  Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ ∃ m : ℕ, 0 < m ∧ deriv f z ^ m = 1

/-- Definitional unfolding of `Dynamics.IsParabolicFixedPt`. -/
lemma isParabolicFixedPt_def (f : 𝕜 → 𝕜) (z : 𝕜) :
    IsParabolicFixedPt f z =
      (Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ ∃ m : ℕ, 0 < m ∧ deriv f z ^ m = 1) := rfl

/-- Characterization of `Dynamics.IsParabolicFixedPt`. -/
@[simp, grind =] lemma isParabolicFixedPt_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsParabolicFixedPt f z ↔
      Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ ∃ m : ℕ, 0 < m ∧ deriv f z ^ m = 1 :=
  Iff.rfl

/-- A repelling fixed point satisfies $f(z) = z$, differentiability at $z$, and
$1 < \lVert f'(z) \rVert$. -/
def IsRepellingFixedPt (f : 𝕜 → 𝕜) (z : 𝕜) : Prop :=
  Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ 1 < ‖deriv f z‖

/-- Definitional unfolding of `Dynamics.IsRepellingFixedPt`. -/
lemma isRepellingFixedPt_def (f : 𝕜 → 𝕜) (z : 𝕜) :
    IsRepellingFixedPt f z =
      (Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ 1 < ‖deriv f z‖) := rfl

/-- Characterization of `Dynamics.IsRepellingFixedPt`. -/
@[simp, grind =] lemma isRepellingFixedPt_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsRepellingFixedPt f z ↔
      Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ 1 < ‖deriv f z‖ := Iff.rfl

/-- A repelling fixed point $z$ of $f$ is fixed by $f$. -/
lemma IsRepellingFixedPt.isFixedPt {f : 𝕜 → 𝕜} {z : 𝕜} (h : IsRepellingFixedPt f z) :
    Function.IsFixedPt f z := h.1

/-- A repelling fixed point $z$ of $f$ is a point of differentiability of $f$. -/
lemma IsRepellingFixedPt.differentiableAt {f : 𝕜 → 𝕜} {z : 𝕜} (h : IsRepellingFixedPt f z) :
    DifferentiableAt 𝕜 f z := h.2.1

/-- A repelling fixed point $z$ of $f$ satisfies $1 < \lVert f'(z) \rVert$. -/
lemma IsRepellingFixedPt.one_lt_norm_deriv {f : 𝕜 → 𝕜} {z : 𝕜} (h : IsRepellingFixedPt f z) :
    1 < ‖deriv f z‖ := h.2.2

/-- A superattracting $n$-periodic point has $n \ge 1$ and is a superattracting fixed point of
$f^{[n]}$. -/
def IsSuperattractingPeriodicPt (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) : Prop :=
  0 < n ∧ IsSuperattractingFixedPt (f^[n]) z

/-- Definitional unfolding of `Dynamics.IsSuperattractingPeriodicPt`. -/
lemma isSuperattractingPeriodicPt_def (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) :
    IsSuperattractingPeriodicPt f n z = (0 < n ∧ IsSuperattractingFixedPt (f^[n]) z) := rfl

/-- Characterization of `Dynamics.IsSuperattractingPeriodicPt`. -/
@[simp, grind =] lemma isSuperattractingPeriodicPt_iff {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜} :
    IsSuperattractingPeriodicPt f n z ↔ 0 < n ∧ IsSuperattractingFixedPt (f^[n]) z := Iff.rfl

/-- An attracting $n$-periodic point has $n \ge 1$ and is an attracting fixed point of $f^{[n]}$.
-/
def IsAttractingPeriodicPt (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) : Prop :=
  0 < n ∧ IsAttractingFixedPt (f^[n]) z

/-- Definitional unfolding of `Dynamics.IsAttractingPeriodicPt`. -/
lemma isAttractingPeriodicPt_def (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) :
    IsAttractingPeriodicPt f n z = (0 < n ∧ IsAttractingFixedPt (f^[n]) z) := rfl

/-- Characterization of `Dynamics.IsAttractingPeriodicPt`. -/
@[simp, grind =] lemma isAttractingPeriodicPt_iff {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜} :
    IsAttractingPeriodicPt f n z ↔ 0 < n ∧ IsAttractingFixedPt (f^[n]) z := Iff.rfl

/-- An indifferent $n$-periodic point has $n \ge 1$ and is an indifferent fixed point of $f^{[n]}$.
-/
def IsIndifferentPeriodicPt (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) : Prop :=
  0 < n ∧ IsIndifferentFixedPt (f^[n]) z

/-- Definitional unfolding of `Dynamics.IsIndifferentPeriodicPt`. -/
lemma isIndifferentPeriodicPt_def (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) :
    IsIndifferentPeriodicPt f n z = (0 < n ∧ IsIndifferentFixedPt (f^[n]) z) := rfl

/-- Characterization of `Dynamics.IsIndifferentPeriodicPt`. -/
@[simp, grind =] lemma isIndifferentPeriodicPt_iff {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜} :
    IsIndifferentPeriodicPt f n z ↔ 0 < n ∧ IsIndifferentFixedPt (f^[n]) z := Iff.rfl

/-- A parabolic $n$-periodic point has $n \ge 1$ and is a parabolic fixed point of $f^{[n]}$. -/
def IsParabolicPeriodicPt (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) : Prop :=
  0 < n ∧ IsParabolicFixedPt (f^[n]) z

/-- Definitional unfolding of `Dynamics.IsParabolicPeriodicPt`. -/
lemma isParabolicPeriodicPt_def (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) :
    IsParabolicPeriodicPt f n z = (0 < n ∧ IsParabolicFixedPt (f^[n]) z) := rfl

/-- Characterization of `Dynamics.IsParabolicPeriodicPt`. -/
@[simp, grind =] lemma isParabolicPeriodicPt_iff {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜} :
    IsParabolicPeriodicPt f n z ↔ 0 < n ∧ IsParabolicFixedPt (f^[n]) z := Iff.rfl

/-- A repelling $n$-periodic point has $n \ge 1$ and is a repelling fixed point of $f^{[n]}$. -/
def IsRepellingPeriodicPt (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) : Prop :=
  0 < n ∧ IsRepellingFixedPt (f^[n]) z

/-- Definitional unfolding of `Dynamics.IsRepellingPeriodicPt`. -/
lemma isRepellingPeriodicPt_def (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) :
    IsRepellingPeriodicPt f n z = (0 < n ∧ IsRepellingFixedPt (f^[n]) z) := rfl

/-- Characterization of `Dynamics.IsRepellingPeriodicPt`. -/
@[simp, grind =] lemma isRepellingPeriodicPt_iff {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜} :
    IsRepellingPeriodicPt f n z ↔ 0 < n ∧ IsRepellingFixedPt (f^[n]) z := Iff.rfl

/-- Period-$1$ superattracting periodicity coincides with `Dynamics.IsSuperattractingFixedPt`. -/
lemma isSuperattractingPeriodicPt_one_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsSuperattractingPeriodicPt f 1 z ↔ IsSuperattractingFixedPt f z := by simp

/-- Period-$1$ attracting periodicity coincides with `Dynamics.IsAttractingFixedPt`. -/
lemma isAttractingPeriodicPt_one_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsAttractingPeriodicPt f 1 z ↔ IsAttractingFixedPt f z := by simp

/-- Period-$1$ indifferent periodicity coincides with `Dynamics.IsIndifferentFixedPt`. -/
lemma isIndifferentPeriodicPt_one_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsIndifferentPeriodicPt f 1 z ↔ IsIndifferentFixedPt f z := by simp

/-- Period-$1$ parabolic periodicity coincides with `Dynamics.IsParabolicFixedPt`. -/
lemma isParabolicPeriodicPt_one_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsParabolicPeriodicPt f 1 z ↔ IsParabolicFixedPt f z := by simp

/-- Period-$1$ repelling periodicity coincides with `Dynamics.IsRepellingFixedPt`. -/
lemma isRepellingPeriodicPt_one_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsRepellingPeriodicPt f 1 z ↔ IsRepellingFixedPt f z := by simp

/-- Period-$0$ is excluded from `Dynamics.IsSuperattractingPeriodicPt`. -/
lemma not_isSuperattractingPeriodicPt_zero (f : 𝕜 → 𝕜) (z : 𝕜) :
    ¬ IsSuperattractingPeriodicPt f 0 z := by simp

/-- Period-$0$ is excluded from `Dynamics.IsAttractingPeriodicPt`. -/
lemma not_isAttractingPeriodicPt_zero (f : 𝕜 → 𝕜) (z : 𝕜) :
    ¬ IsAttractingPeriodicPt f 0 z := by simp

/-- Period-$0$ is excluded from `Dynamics.IsIndifferentPeriodicPt`. -/
lemma not_isIndifferentPeriodicPt_zero (f : 𝕜 → 𝕜) (z : 𝕜) :
    ¬ IsIndifferentPeriodicPt f 0 z := by simp

/-- Period-$0$ is excluded from `Dynamics.IsParabolicPeriodicPt`. -/
lemma not_isParabolicPeriodicPt_zero (f : 𝕜 → 𝕜) (z : 𝕜) :
    ¬ IsParabolicPeriodicPt f 0 z := by simp

/-- Period-$0$ is excluded from `Dynamics.IsRepellingPeriodicPt`. -/
lemma not_isRepellingPeriodicPt_zero (f : 𝕜 → 𝕜) (z : 𝕜) :
    ¬ IsRepellingPeriodicPt f 0 z := by simp

/-- A superattracting $n$-periodic point is $n$-periodic. -/
lemma IsSuperattractingPeriodicPt.isPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsSuperattractingPeriodicPt f n z) : Function.IsPeriodicPt f n z := h.2.1

/-- An attracting $n$-periodic point is $n$-periodic. -/
lemma IsAttractingPeriodicPt.isPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsAttractingPeriodicPt f n z) : Function.IsPeriodicPt f n z := h.2.1

/-- An indifferent $n$-periodic point is $n$-periodic. -/
lemma IsIndifferentPeriodicPt.isPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsIndifferentPeriodicPt f n z) : Function.IsPeriodicPt f n z := h.2.1

/-- A parabolic $n$-periodic point is $n$-periodic. -/
lemma IsParabolicPeriodicPt.isPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsParabolicPeriodicPt f n z) : Function.IsPeriodicPt f n z := h.2.1

/-- A repelling $n$-periodic point is $n$-periodic. -/
lemma IsRepellingPeriodicPt.isPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsRepellingPeriodicPt f n z) : Function.IsPeriodicPt f n z := h.2.1

/-- Over any nontrivially normed field $\mathbb{K}$, the identity map fixes every $z \in \mathbb{K}$
as a parabolic and indifferent fixed point that is neither superattracting, attracting, nor
repelling. -/
theorem isParabolicFixedPt_id_and_not_attracting_repelling (z : 𝕜) :
    IsParabolicFixedPt (id : 𝕜 → 𝕜) z ∧ IsIndifferentFixedPt (id : 𝕜 → 𝕜) z ∧
      ¬ IsSuperattractingFixedPt (id : 𝕜 → 𝕜) z ∧ ¬ IsAttractingFixedPt (id : 𝕜 → 𝕜) z ∧
      ¬ IsRepellingFixedPt (id : 𝕜 → 𝕜) z := by
  refine ⟨⟨rfl, differentiableAt_id, 1, Nat.one_pos, by simp⟩,
    ⟨rfl, differentiableAt_id, by simp⟩, ?_, ?_, ?_⟩
  · intro h; simp at h
  · intro h; simp at h
  · intro h; simp at h

/-- Over any nontrivially normed field $\mathbb{K}$, $z \mapsto z \cdot z$ fixes $0$ as a
superattracting and attracting fixed point that is neither indifferent, parabolic, nor repelling.
-/
theorem isSuperattractingFixedPt_mul_self_zero :
    IsSuperattractingFixedPt (fun z : 𝕜 ↦ z * z) 0 ∧
      IsAttractingFixedPt (fun z : 𝕜 ↦ z * z) 0 ∧
      ¬ IsIndifferentFixedPt (fun z : 𝕜 ↦ z * z) 0 ∧
      ¬ IsParabolicFixedPt (fun z : 𝕜 ↦ z * z) 0 ∧
      ¬ IsRepellingFixedPt (fun z : 𝕜 ↦ z * z) 0 := by
  have hd : HasDerivAt (fun z : 𝕜 ↦ z * z) 0 0 := by
    simpa using (hasDerivAt_id (0 : 𝕜)).fun_mul (hasDerivAt_id (0 : 𝕜))
  refine ⟨hd.isSuperattractingFixedPt (by simp [Function.IsFixedPt]),
    ⟨by simp [Function.IsFixedPt], hd.differentiableAt, by rw [hd.deriv]; simp⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨_, _, h1⟩; rw [hd.deriv, norm_zero] at h1; exact zero_ne_one h1
  · rintro ⟨_, _, m, hm, hpow⟩; rw [hd.deriv, zero_pow hm.ne'] at hpow; exact zero_ne_one hpow
  · rintro ⟨_, _, h1⟩; rw [hd.deriv, norm_zero] at h1; exact not_lt_of_ge zero_le_one h1

/-- Over any nontrivially normed field $\mathbb{K}$, there exists a linear map $z \mapsto c z$
fixing $0$ as a repelling fixed point that is neither attracting nor indifferent. -/
theorem exists_isRepellingFixedPt_and_not_isAttractingFixedPt :
    ∃ f : 𝕜 → 𝕜, IsRepellingFixedPt f 0 ∧ ¬ IsAttractingFixedPt f 0 ∧
      ¬ IsIndifferentFixedPt f 0 := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hd : HasDerivAt (fun z : 𝕜 ↦ c * z) c 0 := by
    simpa using (hasDerivAt_id (0 : 𝕜)).const_mul c
  refine ⟨fun z ↦ c * z, ⟨by simp [Function.IsFixedPt], hd.differentiableAt, hd.deriv.symm ▸ hc⟩,
    ?_, ?_⟩
  · rintro ⟨_, _, hlt⟩; rw [hd.deriv] at hlt; exact (hc.trans hlt).false
  · rintro ⟨_, _, heq⟩; rw [hd.deriv] at heq; exact hc.ne' heq

/-- Over any nontrivially normed field $\mathbb{K}$, each of the five positive-period classification
predicates (`n = 1`) admits both a positive and a negative witness at $0$. -/
theorem exists_periodicPt_classification_witnesses :
    (∃ f : 𝕜 → 𝕜, IsSuperattractingPeriodicPt f 1 0) ∧
      (∃ f : 𝕜 → 𝕜, ¬ IsSuperattractingPeriodicPt f 1 0) ∧
      (∃ f : 𝕜 → 𝕜, IsAttractingPeriodicPt f 1 0) ∧
      (∃ f : 𝕜 → 𝕜, ¬ IsAttractingPeriodicPt f 1 0) ∧
      (∃ f : 𝕜 → 𝕜, IsIndifferentPeriodicPt f 1 0) ∧
      (∃ f : 𝕜 → 𝕜, ¬ IsIndifferentPeriodicPt f 1 0) ∧
      (∃ f : 𝕜 → 𝕜, IsParabolicPeriodicPt f 1 0) ∧
      (∃ f : 𝕜 → 𝕜, ¬ IsParabolicPeriodicPt f 1 0) ∧
      (∃ f : 𝕜 → 𝕜, IsRepellingPeriodicPt f 1 0) ∧
      (∃ f : 𝕜 → 𝕜, ¬ IsRepellingPeriodicPt f 1 0) := by
  rcases isParabolicFixedPt_id_and_not_attracting_repelling (𝕜 := 𝕜) 0 with
    ⟨hpar, hind, hnsup, hnatt, hnrep⟩
  rcases isSuperattractingFixedPt_mul_self_zero (𝕜 := 𝕜) with
    ⟨hsup, hatt, hnind, hnpar, _⟩
  rcases exists_isRepellingFixedPt_and_not_isAttractingFixedPt (𝕜 := 𝕜) with ⟨g, hrep, _, _⟩
  exact ⟨⟨_, isSuperattractingPeriodicPt_one_iff.mpr hsup⟩,
    ⟨_, mt isSuperattractingPeriodicPt_one_iff.mp hnsup⟩,
    ⟨_, isAttractingPeriodicPt_one_iff.mpr hatt⟩,
    ⟨_, mt isAttractingPeriodicPt_one_iff.mp hnatt⟩,
    ⟨_, isIndifferentPeriodicPt_one_iff.mpr hind⟩,
    ⟨_, mt isIndifferentPeriodicPt_one_iff.mp hnind⟩,
    ⟨_, isParabolicPeriodicPt_one_iff.mpr hpar⟩,
    ⟨_, mt isParabolicPeriodicPt_one_iff.mp hnpar⟩,
    ⟨_, isRepellingPeriodicPt_one_iff.mpr hrep⟩,
    ⟨_, mt isRepellingPeriodicPt_one_iff.mp hnrep⟩⟩

end MultiplierAndClassification

end Dynamics

end
