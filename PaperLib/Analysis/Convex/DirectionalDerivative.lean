/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic

import Mathlib.Analysis.Convex.Cone.Extension

/-!
# One-Sided Directional Derivatives, Max-Formula, and Gâteaux Singleton Criterion

Convex functions on real vector spaces enjoy unconditional one-sided first-order regularity:
difference quotients along every ray are monotone in the step length, so forward and backward
directional derivatives exist as infima and suprema of secant slopes whenever the base point is
radially internal to the domain. On real topological vector spaces, continuity at an interior point
connects these sublinear directional derivatives to continuous linear subgradients through the
Moreau–Rockafellar support-function max-formula and characterizes singleton subdifferentials via
two-sided Gâteaux line differentiability.

## Main declarations

* `TauCeti.rightDirDerivOn`, `TauCeti.leftDirDerivOn`, `TauCeti.rightDirDeriv`, and
  `TauCeti.leftDirDeriv`: right and left directional derivatives on `S : Set E` and `Set.univ`.
* `TauCeti.secant_mono_forward` and `TauCeti.secant_backward_le_forward`: algebraic monotonicity of
  forward secant quotients and dominance of forward slopes over backward slopes.
* `TauCeti.leftDirDerivOn_eq_neg_rightDirDerivOn_neg`, `TauCeti.leftDirDerivOn_le_rightDirDerivOn`,
  `TauCeti.tendsto_rightDirDerivOn`, and `TauCeti.tendsto_leftDirDerivOn`: duality, sandwich
  bounds, and right-hand limits `t → 0⁺` under two-sided ray membership or radial internality.
* `TauCeti.rightDirDerivOn_zero_right`, `TauCeti.rightDirDerivOn_smul_of_nonneg`,
  `TauCeti.rightDirDerivOn_add_le`, `TauCeti.convexOn_rightDirDerivOn`, and
  `TauCeti.concaveOn_leftDirDerivOn`: sublinearity, convexity, and concavity in direction.
* `TauCeti.mem_subdifferential_ite_iff_forall_le_rightDirDerivOn` and
  `TauCeti.mem_subdifferential_ite_iff_forall_leftDirDerivOn_le_and_le`: subgradient
  characterizations via directional derivatives on a real topological vector space.
* `TauCeti.continuous_rightDirDerivOn`, `TauCeti.nonempty_subdifferential_ite`, and
  `TauCeti.exists_mem_subdifferential_ite_eval_eq`: continuity of `v ↦ rightDirDerivOn f S x v`,
  nonemptiness of `∂f_S(x)`, and intermediate-slope realization.
* `TauCeti.isGreatest_eval_subdifferential_ite` and `TauCeti.isLeast_eval_subdifferential_ite`:
  Moreau–Rockafellar max-formula and min-formula representations.
* `TauCeti.subdifferential_ite_eq_singleton_tfae`: equivalence between singleton subdifferential
  `∂f_S(x) = {ℓ₀}`, directional-derivative equality, and two-sided `HasLineDerivAt`.
* `TauCeti.exists_norm_leftDirDeriv_lt_rightDirDeriv_and_nonsingleton_subdifferential` and
  `TauCeti.subdifferential_coe_continuousLinearMap_eq_singleton`: `[Nontrivial]` separation and
  non-vacuity witnesses contrasting `‖·‖` at `0` with continuous linear functionals.

## References

* Zhou Wei, Michel Théra, Jen-Chih Yao, *Primal Characterizations of Stability of Error Bounds
  for Semi-infinite Convex Constraint Systems in Banach Spaces*, arXiv:2302.02279 (2023) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace TauCeti

/-! ### One-sided directional derivatives on real vector spaces -/

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The right directional derivative of `f : E → ℝ` at `x` relative to `S : Set E` in direction
`v : E`, defined as `sInf` of `(f (x + t • v) - f x) / t` over `t > 0` with `x + t • v ∈ S`. -/
def rightDirDerivOn (f : E → ℝ) (S : Set E) (x v : E) : ℝ :=
  sInf ((fun t : ℝ ↦ (f (x + t • v) - f x) / t) '' {t : ℝ | 0 < t ∧ x + t • v ∈ S})

/-- The left directional derivative of `f : E → ℝ` at `x` relative to `S : Set E` in direction
`v : E`, defined as `sSup` of `(f x - f (x - t • v)) / t` over `t > 0` with `x - t • v ∈ S`. -/
def leftDirDerivOn (f : E → ℝ) (S : Set E) (x v : E) : ℝ :=
  sSup ((fun t : ℝ ↦ (f x - f (x - t • v)) / t) '' {t : ℝ | 0 < t ∧ x - t • v ∈ S})

/-- The global right directional derivative `rightDirDerivOn f Set.univ x v`. -/
def rightDirDeriv (f : E → ℝ) (x v : E) : ℝ :=
  rightDirDerivOn f Set.univ x v

/-- The global left directional derivative `leftDirDerivOn f Set.univ x v`. -/
def leftDirDeriv (f : E → ℝ) (x v : E) : ℝ :=
  leftDirDerivOn f Set.univ x v

/-- Explicit formula for `rightDirDerivOn`. -/
theorem rightDirDerivOn_def (f : E → ℝ) (S : Set E) (x v : E) :
    rightDirDerivOn f S x v =
      sInf ((fun t : ℝ ↦ (f (x + t • v) - f x) / t) '' {t : ℝ | 0 < t ∧ x + t • v ∈ S}) := (rfl)

/-- Explicit formula for `leftDirDerivOn`. -/
theorem leftDirDerivOn_def (f : E → ℝ) (S : Set E) (x v : E) :
    leftDirDerivOn f S x v =
      sSup ((fun t : ℝ ↦ (f x - f (x - t • v)) / t) '' {t : ℝ | 0 < t ∧ x - t • v ∈ S}) := (rfl)

/-- Explicit formula for `rightDirDeriv`. -/
theorem rightDirDeriv_def (f : E → ℝ) (x v : E) :
    rightDirDeriv f x v = sInf ((fun t : ℝ ↦ (f (x + t • v) - f x) / t) '' Ioi (0 : ℝ)) := by
  simp [rightDirDeriv, rightDirDerivOn, Ioi]

/-- Explicit formula for `leftDirDeriv`. -/
theorem leftDirDeriv_def (f : E → ℝ) (x v : E) :
    leftDirDeriv f x v = sSup ((fun t : ℝ ↦ (f x - f (x - t • v)) / t) '' Ioi (0 : ℝ)) := by
  simp [leftDirDeriv, leftDirDerivOn, Ioi]

/-- On `Set.univ`, `rightDirDerivOn` simplifies to the global right directional derivative
`rightDirDeriv`. -/
@[simp, grind =]
theorem rightDirDerivOn_univ (f : E → ℝ) (x v : E) :
    rightDirDerivOn f Set.univ x v = rightDirDeriv f x v := (rfl)

/-- On `Set.univ`, `leftDirDerivOn` simplifies to the global left directional derivative
`leftDirDeriv`. -/
@[simp, grind =]
theorem leftDirDerivOn_univ (f : E → ℝ) (x v : E) :
    leftDirDerivOn f Set.univ x v = leftDirDeriv f x v := (rfl)

/-- Relation between `rightDirDeriv` and `rightDirDerivOn` on `Set.univ`. -/
theorem rightDirDeriv_eq_rightDirDerivOn_univ (f : E → ℝ) (x v : E) :
    rightDirDeriv f x v = rightDirDerivOn f Set.univ x v := (rfl)

/-- Relation between `leftDirDeriv` and `leftDirDerivOn` on `Set.univ`. -/
theorem leftDirDeriv_eq_leftDirDerivOn_univ (f : E → ℝ) (x v : E) :
    leftDirDeriv f x v = leftDirDerivOn f Set.univ x v := (rfl)

/-- At a point `x ∈ S`, the right directional derivative in direction `0` vanishes. -/
@[simp, grind =]
theorem rightDirDerivOn_zero_right (f : E → ℝ) {S : Set E} {x : E} (hx : x ∈ S) :
    rightDirDerivOn f S x 0 = 0 := by
  have hset : ((fun t : ℝ ↦ (f (x + t • (0 : E)) - f x) / t) ''
      {t : ℝ | 0 < t ∧ x + t • (0 : E) ∈ S}) = {(0 : ℝ)} := by
    ext r
    simp only [smul_zero, add_zero, hx, and_true, sub_self, zero_div, mem_image, mem_ofPred_eq,
      mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨1, zero_lt_one, hr.symm⟩⟩
  rw [rightDirDerivOn_def, hset, csInf_singleton]

/-- At a point `x ∈ S`, the left directional derivative in direction `0` vanishes. -/
@[simp, grind =]
theorem leftDirDerivOn_zero_right (f : E → ℝ) {S : Set E} {x : E} (hx : x ∈ S) :
    leftDirDerivOn f S x 0 = 0 := by
  have hset : ((fun t : ℝ ↦ (f x - f (x - t • (0 : E))) / t) ''
      {t : ℝ | 0 < t ∧ x - t • (0 : E) ∈ S}) = {(0 : ℝ)} := by
    ext r
    simp only [smul_zero, sub_zero, hx, and_true, sub_self, zero_div, mem_image, mem_ofPred_eq,
      mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨1, zero_lt_one, hr.symm⟩⟩
  rw [leftDirDerivOn_def, hset, csSup_singleton]

/-- The global right directional derivative of `f : E → ℝ` in direction `0` vanishes at every
point `x`. -/
@[simp, grind =]
theorem rightDirDeriv_zero_right (f : E → ℝ) (x : E) : rightDirDeriv f x 0 = 0 :=
  rightDirDerivOn_zero_right f (mem_univ x)

/-- The global left directional derivative of `f : E → ℝ` in direction `0` vanishes at every
point `x`. -/
@[simp, grind =]
theorem leftDirDeriv_zero_right (f : E → ℝ) (x : E) : leftDirDeriv f x 0 = 0 :=
  leftDirDerivOn_zero_right f (mem_univ x)

/-- Unconditional algebraic identity `leftDirDerivOn f S x v = -rightDirDerivOn f S x (-v)`,
valid because `sSup (-A) = -sInf A` holds for every subset `A ⊆ ℝ` in Mathlib. -/
theorem leftDirDerivOn_eq_neg_rightDirDerivOn_neg (f : E → ℝ) (S : Set E) (x v : E) :
    leftDirDerivOn f S x v = -rightDirDerivOn f S x (-v) := by
  rw [leftDirDerivOn_def, rightDirDerivOn_def, ← Real.sSup_neg]
  congr 1
  ext y
  simp only [mem_image, mem_ofPred_eq, Set.mem_neg, smul_neg, ← sub_eq_add_neg]
  refine ⟨fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, by rw [← hy]; ring⟩, fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, ?_⟩⟩
  have hneg : (f x - f (x - t • v)) / t = -((f (x - t • v) - f x) / t) := by ring
  rw [hneg, hy, neg_neg]

/-- Global unconditional identity `leftDirDeriv f x v = -rightDirDeriv f x (-v)`. -/
theorem leftDirDeriv_eq_neg_rightDirDeriv_neg (f : E → ℝ) (x v : E) :
    leftDirDeriv f x v = -rightDirDeriv f x (-v) :=
  leftDirDerivOn_eq_neg_rightDirDerivOn_neg f Set.univ x v

/-- Positive homogeneity `rightDirDerivOn f S x (c • v) = c * rightDirDerivOn f S x v` for `c > 0`
(valid for arbitrary `f` and `S` by rescaling `s = c * t`). -/
theorem rightDirDerivOn_smul_of_pos (f : E → ℝ) (S : Set E) (x v : E) {c : ℝ} (hc : 0 < c) :
    rightDirDerivOn f S x (c • v) = c * rightDirDerivOn f S x v := by
  rw [rightDirDerivOn_def, rightDirDerivOn_def, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc.le]
  congr 1
  ext y
  simp only [mem_image, mem_ofPred_eq, mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨t, ⟨ht, hmem⟩, rfl⟩
    refine ⟨(f (x + (t * c) • v) - f x) / (t * c),
      ⟨t * c, ⟨mul_pos ht hc, by rwa [mul_smul]⟩, rfl⟩, ?_⟩
    rw [mul_smul]; field_simp [hc.ne', ht.ne']
  · rintro ⟨_, ⟨s, ⟨hs, hmem⟩, rfl⟩, rfl⟩
    refine ⟨s / c, ⟨div_pos hs hc, by rwa [← mul_smul, div_mul_cancel₀ _ hc.ne']⟩, ?_⟩
    rw [← mul_smul, div_mul_cancel₀ _ hc.ne']; field_simp [hc.ne', hs.ne']

/-- Nonnegative homogeneity `rightDirDerivOn f S x (c • v) = c * rightDirDerivOn f S x v` for
`0 ≤ c` at any point `x ∈ S`. -/
theorem rightDirDerivOn_smul_of_nonneg (f : E → ℝ) {S : Set E} {x : E} (hx : x ∈ S) (v : E)
    {c : ℝ} (hc : 0 ≤ c) :
    rightDirDerivOn f S x (c • v) = c * rightDirDerivOn f S x v := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [hx]
  · exact rightDirDerivOn_smul_of_pos f S x v hc_pos

/-- Nonnegative homogeneity of `leftDirDerivOn` for `0 ≤ c` at any point `x ∈ S`. -/
theorem leftDirDerivOn_smul_of_nonneg (f : E → ℝ) {S : Set E} {x : E} (hx : x ∈ S) (v : E)
    {c : ℝ} (hc : 0 ≤ c) :
    leftDirDerivOn f S x (c • v) = c * leftDirDerivOn f S x v := by
  rw [leftDirDerivOn_eq_neg_rightDirDerivOn_neg, ← smul_neg,
    rightDirDerivOn_smul_of_nonneg f hx (-v) hc, leftDirDerivOn_eq_neg_rightDirDerivOn_neg]
  ring

/-- Global nonnegative homogeneity of `rightDirDeriv`. -/
theorem rightDirDeriv_smul_of_nonneg (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 ≤ c) :
    rightDirDeriv f x (c • v) = c * rightDirDeriv f x v :=
  rightDirDerivOn_smul_of_nonneg f (mem_univ x) v hc

/-- Global nonnegative homogeneity of `leftDirDeriv`. -/
theorem leftDirDeriv_smul_of_nonneg (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 ≤ c) :
    leftDirDeriv f x (c • v) = c * leftDirDeriv f x v :=
  leftDirDerivOn_smul_of_nonneg f (mem_univ x) v hc

end Defs

/-! ### Monotonicity of secant quotients and sublinear calculus -/

section Calculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {f : E → ℝ} {x : E}

/-- Convexity of `S` preserves ray membership for shorter positive steps: if `x ∈ S`,
`x + t • v ∈ S`, and `0 ≤ s ≤ t` with `0 < t`, then `x + s • v ∈ S`. -/
theorem add_smul_mem_of_le (hS : Convex ℝ S) (hx : x ∈ S) {v : E} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) (hxt : x + t • v ∈ S) :
    x + s • v ∈ S := by
  have hcomb : (1 - s / t) • x + (s / t) • (x + t • v) = x + s • v := by
    rw [smul_add, smul_smul, div_mul_cancel₀ s ht.ne', sub_smul, one_smul]; abel
  exact hcomb ▸ hS hx hxt (sub_nonneg.2 ((div_le_one ht).2 hst)) (div_nonneg hs ht.le)
    (sub_add_cancel 1 (s / t))

/-- **Forward secant monotonicity.** For `f` convex on `S`, `x ∈ S`, and `0 < s ≤ t` with
`x + t • v ∈ S`, one has `(f (x + s • v) - f x) / s ≤ (f (x + t • v) - f x) / t`. -/
theorem secant_mono_forward (hf : ConvexOn ℝ S f) (hx : x ∈ S) {v : E} {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hxt : x + t • v ∈ S) :
    (f (x + s • v) - f x) / s ≤ (f (x + t • v) - f x) / t := by
  have ht : 0 < t := hs.trans_le hst
  have hcomb : (1 - s / t) • x + (s / t) • (x + t • v) = x + s • v := by
    rw [smul_add, smul_smul, div_mul_cancel₀ s ht.ne', sub_smul, one_smul]; abel
  have hconv := hf.2 hx hxt (sub_nonneg.2 ((div_le_one ht).2 hst)) (div_nonneg hs.le ht.le)
    (sub_add_cancel 1 (s / t))
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  rw [div_le_iff₀ hs]
  calc f (x + s • v) - f x ≤ s / t * (f (x + t • v) - f x) := by linarith
    _ = (f (x + t • v) - f x) / t * s := by ring

/-- **Backward-to-forward secant inequality.** For `f` convex on `S`, `r > 0` with `x - r • v ∈ S`,
and `t > 0` with `x + t • v ∈ S`, `(f x - f (x - r • v)) / r ≤ (f (x + t • v) - f x) / t`. -/
theorem secant_backward_le_forward (hf : ConvexOn ℝ S f) {v : E} {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hxr : x - r • v ∈ S) (hxt : x + t • v ∈ S) :
    (f x - f (x - r • v)) / r ≤ (f (x + t • v) - f x) / t := by
  have hrt : 0 < r + t := add_pos hr ht
  have hab : t / (r + t) + r / (r + t) = 1 := by
    rw [← add_div, add_comm t r, div_self hrt.ne']
  have hcomb : (t / (r + t)) • (x - r • v) + (r / (r + t)) • (x + t • v) = x := by
    rw [smul_sub, smul_add, smul_smul, smul_smul]
    have hcoeff : -(t / (r + t) * r) + r / (r + t) * t = 0 := by ring
    have h1 : (t / (r + t)) • x - (t / (r + t) * r) • v +
        ((r / (r + t)) • x + (r / (r + t) * t) • v) =
        (t / (r + t) + r / (r + t)) • x + (-(t / (r + t) * r) + r / (r + t) * t) • v := by
      rw [add_smul, add_smul, neg_smul]; abel
    rw [h1, hab, hcoeff, one_smul, zero_smul, add_zero]
  have hconv := hf.2 hxr hxt (div_nonneg ht.le hrt.le) (div_nonneg hr.le hrt.le) hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hmul : (r + t) * f x ≤ t * f (x - r • v) + r * f (x + t • v) :=
    (mul_le_mul_of_nonneg_left hconv hrt.le).trans_eq (by field_simp [hrt.ne'])
  rw [div_le_div_iff₀ hr ht]
  linarith

/-- Whenever `x - r • u ∈ S` for some `r > 0`, the set of forward secant slopes along `u` is
bounded below by `(f x - f (x - r • u)) / r`. -/
theorem bddBelow_forward_secants (hf : ConvexOn ℝ S f) {u : E}
    (hback : ∃ r : ℝ, 0 < r ∧ x - r • u ∈ S) :
    BddBelow ((fun t : ℝ ↦ (f (x + t • u) - f x) / t) '' {t : ℝ | 0 < t ∧ x + t • u ∈ S}) := by
  obtain ⟨r, hr, hxr⟩ := hback
  refine ⟨(f x - f (x - r • u)) / r, ?_⟩
  rintro _ ⟨t, ⟨ht, hxt⟩, rfl⟩
  exact secant_backward_le_forward hf hr ht hxr hxt

/-- Whenever `x + t • u ∈ S` for some `t > 0`, the set of backward secant slopes along `u` is
bounded above by `(f (x + t • u) - f x) / t`. -/
theorem bddAbove_backward_secants (hf : ConvexOn ℝ S f) {u : E}
    (hfwd : ∃ t : ℝ, 0 < t ∧ x + t • u ∈ S) :
    BddAbove ((fun r : ℝ ↦ (f x - f (x - r • u)) / r) '' {r : ℝ | 0 < r ∧ x - r • u ∈ S}) := by
  obtain ⟨t, ht, hxt⟩ := hfwd
  refine ⟨(f (x + t • u) - f x) / t, ?_⟩
  rintro _ ⟨r, ⟨hr, hxr⟩, rfl⟩
  exact secant_backward_le_forward hf hr ht hxr hxt

/-- The right directional derivative bounds every forward secant slope from below whenever `S`
contains a backward step along `u`. -/
theorem rightDirDerivOn_le_secant (hf : ConvexOn ℝ S f) {u : E}
    (hback : ∃ r : ℝ, 0 < r ∧ x - r • u ∈ S) {t : ℝ} (ht : 0 < t) (hxt : x + t • u ∈ S) :
    rightDirDerivOn f S x u ≤ (f (x + t • u) - f x) / t :=
  csInf_le (bddBelow_forward_secants hf hback) ⟨t, ⟨ht, hxt⟩, rfl⟩

/-- Every backward secant slope bounds the left directional derivative from below whenever `S`
contains a forward step along `u`. -/
theorem secant_le_leftDirDerivOn (hf : ConvexOn ℝ S f) {u : E}
    (hfwd : ∃ t : ℝ, 0 < t ∧ x + t • u ∈ S) {r : ℝ} (hr : 0 < r) (hxr : x - r • u ∈ S) :
    (f x - f (x - r • u)) / r ≤ leftDirDerivOn f S x u :=
  le_csSup (bddAbove_backward_secants hf hfwd) ⟨r, ⟨hr, hxr⟩, rfl⟩

/-- Under two-sided ray membership (`x - r • u ∈ S` and `x + t • u ∈ S` for positive steps),
`leftDirDerivOn f S x u ≤ rightDirDerivOn f S x u`. -/
theorem leftDirDerivOn_le_rightDirDerivOn (hf : ConvexOn ℝ S f) {u : E}
    (hback : ∃ r : ℝ, 0 < r ∧ x - r • u ∈ S) (hfwd : ∃ t : ℝ, 0 < t ∧ x + t • u ∈ S) :
    leftDirDerivOn f S x u ≤ rightDirDerivOn f S x u := by
  obtain ⟨r₀, hr₀, hxr₀⟩ := hback
  obtain ⟨t₀, ht₀, hxt₀⟩ := hfwd
  refine csSup_le ⟨_, ⟨r₀, ⟨hr₀, hxr₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨r, ⟨hr, hxr⟩, rfl⟩
  refine le_csInf ⟨_, ⟨t₀, ⟨ht₀, hxt₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ⟨ht, hxt⟩, rfl⟩
  exact secant_backward_le_forward hf hr ht hxr hxt

/-- Global inequality `leftDirDeriv f x u ≤ rightDirDeriv f x u` for `f` convex on `Set.univ`. -/
theorem leftDirDeriv_le_rightDirDeriv (hf : ConvexOn ℝ Set.univ f) (x u : E) :
    leftDirDeriv f x u ≤ rightDirDeriv f x u :=
  leftDirDerivOn_le_rightDirDerivOn hf ⟨1, zero_lt_one, mem_univ _⟩ ⟨1, zero_lt_one, mem_univ _⟩

/-- **Right-hand limit formula for `rightDirDerivOn`.** If `f` is convex on `S`, `x ∈ S`, and
there exists `δ > 0` with `x - δ • u ∈ S` and `x + δ • u ∈ S`, then `(f (x + t • u) - f x) / t`
converges to `rightDirDerivOn f S x u` as `t → 0⁺`. -/
theorem tendsto_rightDirDerivOn (hf : ConvexOn ℝ S f) (hx : x ∈ S) {u : E}
    (hseg : ∃ δ : ℝ, 0 < δ ∧ x - δ • u ∈ S ∧ x + δ • u ∈ S) :
    Tendsto (fun t : ℝ ↦ (f (x + t • u) - f x) / t) (𝓝[>] 0) (𝓝 (rightDirDerivOn f S x u)) := by
  obtain ⟨δ, hδ, hx_neg, hx_pos⟩ := hseg
  have hne : (((fun t : ℝ ↦ (f (x + t • u) - f x) / t) ''
      {t : ℝ | 0 < t ∧ x + t • u ∈ S})).Nonempty := ⟨_, ⟨δ, ⟨hδ, hx_pos⟩, rfl⟩⟩
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun m hm ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have hxt : x + t • u ∈ S := add_smul_mem_of_le hf.1 hx ht.1.le ht.2.le hδ hx_pos
    exact hl.trans_le (rightDirDerivOn_le_secant hf ⟨δ, hδ, hx_neg⟩ ht.1 hxt)
  · obtain ⟨_, ⟨t₁, ⟨ht₁, hxt₁⟩, rfl⟩, ht₁m⟩ := exists_lt_of_csInf_lt hne hm
    filter_upwards [Ioo_mem_nhdsGT (lt_min ht₁ hδ)] with t ht
    exact (secant_mono_forward hf hx ht.1 (ht.2.le.trans (min_le_left t₁ δ)) hxt₁).trans_lt ht₁m

/-- **Right-hand limit formula for `leftDirDerivOn`.** If `f` is convex on `S`, `x ∈ S`, and
there exists `δ > 0` with `x - δ • u ∈ S` and `x + δ • u ∈ S`, then `(f x - f (x - t • u)) / t`
converges to `leftDirDerivOn f S x u` as `t → 0⁺`. -/
theorem tendsto_leftDirDerivOn (hf : ConvexOn ℝ S f) (hx : x ∈ S) {u : E}
    (hseg : ∃ δ : ℝ, 0 < δ ∧ x - δ • u ∈ S ∧ x + δ • u ∈ S) :
    Tendsto (fun t : ℝ ↦ (f x - f (x - t • u)) / t) (𝓝[>] 0) (𝓝 (leftDirDerivOn f S x u)) := by
  obtain ⟨δ, hδ, hx_neg, hx_pos⟩ := hseg
  have hseg_neg : ∃ δ' : ℝ, 0 < δ' ∧ x - δ' • (-u) ∈ S ∧ x + δ' • (-u) ∈ S :=
    ⟨δ, hδ, by simpa [smul_neg, ← sub_eq_add_neg] using hx_pos,
      by simpa [smul_neg, ← sub_eq_add_neg] using hx_neg⟩
  rw [leftDirDerivOn_eq_neg_rightDirDerivOn_neg]
  refine (tendsto_rightDirDerivOn hf hx hseg_neg).neg.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [smul_neg, ← sub_eq_add_neg]; ring

private lemma mem_of_radially_internal
    (hrad : ∀ u : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • u ∈ S) : x ∈ S := by
  obtain ⟨δ, hδ, hmem⟩ := hrad 0
  simpa using hmem 0 (by simp [hδ.le])

private lemma seg_of_radially_internal
    (hrad : ∀ u : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • u ∈ S) (u : E) :
    ∃ δ : ℝ, 0 < δ ∧ x - δ • u ∈ S ∧ x + δ • u ∈ S := by
  obtain ⟨δ, hδ, hmem⟩ := hrad u
  refine ⟨δ, hδ, ?_, hmem δ (by rw [abs_of_pos hδ])⟩
  simpa [sub_eq_add_neg, neg_smul] using hmem (-δ) (by rw [abs_neg, abs_of_pos hδ])

/-- **Subadditivity of `rightDirDerivOn`.** When `f` is convex on `S` and `x` is radially internal
to `S`, `rightDirDerivOn f S x (u + w) ≤ rightDirDerivOn f S x u + rightDirDerivOn f S x w`. -/
theorem rightDirDerivOn_add_le (hf : ConvexOn ℝ S f)
    (hrad : ∀ u : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • u ∈ S) (u w : E) :
    rightDirDerivOn f S x (u + w) ≤ rightDirDerivOn f S x u + rightDirDerivOn f S x w := by
  have hx : x ∈ S := mem_of_radially_internal hrad
  obtain ⟨δu, hδu, hmu⟩ := hrad u
  obtain ⟨δw, hδw, hmw⟩ := hrad w
  have h2 : Tendsto (2 * ·) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_comap.mono_left (comap_mulLeft_nhdsGT_zero (zero_lt_two (α := ℝ))).ge
  have htu := (tendsto_rightDirDerivOn hf hx (seg_of_radially_internal hrad u)).comp h2
  have htw := (tendsto_rightDirDerivOn hf hx (seg_of_radially_internal hrad w)).comp h2
  have htuw := tendsto_rightDirDerivOn hf hx (seg_of_radially_internal hrad (u + w))
  refine le_of_tendsto_of_tendsto htuw (htu.add htw) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min hδu hδw))] with t ht
  have ht_pos : 0 < t := ht.1
  have h2t_pos : 0 < 2 * t := mul_pos zero_lt_two ht_pos
  have h2tu : x + (2 * t) • u ∈ S := hmu (2 * t) (by
    rw [abs_of_pos h2t_pos]; linarith [ht.2, min_le_left δu δw])
  have h2tw : x + (2 * t) • w ∈ S := hmw (2 * t) (by
    rw [abs_of_pos h2t_pos]; linarith [ht.2, min_le_right δu δw])
  have hmid : (1 / 2 : ℝ) • (x + (2 * t) • u) + (1 / 2 : ℝ) • (x + (2 * t) • w) =
      x + t • (u + w) := by
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul,
      show (1 / 2 : ℝ) * (2 * t) = t by ring]
    calc (1 / 2 : ℝ) • x + t • u + ((1 / 2 : ℝ) • x + t • w)
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • x + (t • u + t • w) := by rw [add_smul]; abel
      _ = x + (t • u + t • w) := by norm_num
  have hconv := hf.2 h2tu h2tw (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
  dsimp only [Function.comp_apply]
  have hdiv : (f (x + t • (u + w)) - f x) / t ≤
      (1 / 2 * f (x + (2 * t) • u) + 1 / 2 * f (x + (2 * t) • w) - f x) / t :=
    div_le_div_of_nonneg_right (by linarith) ht_pos.le
  refine hdiv.trans_eq ?_
  field_simp [ht_pos.ne']; ring

/-- **Superadditivity of `leftDirDerivOn`.** When `f` is convex on `S` and `x` is radially internal
to `S`, `leftDirDerivOn f S x u + leftDirDerivOn f S x w ≤ leftDirDerivOn f S x (u + w)`. -/
theorem leftDirDerivOn_add_ge (hf : ConvexOn ℝ S f)
    (hrad : ∀ u : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • u ∈ S) (u w : E) :
    leftDirDerivOn f S x u + leftDirDerivOn f S x w ≤ leftDirDerivOn f S x (u + w) := by
  rw [leftDirDerivOn_eq_neg_rightDirDerivOn_neg, leftDirDerivOn_eq_neg_rightDirDerivOn_neg,
    leftDirDerivOn_eq_neg_rightDirDerivOn_neg, neg_add]
  linarith [rightDirDerivOn_add_le hf hrad (-u) (-w)]

/-- **Convexity of `u ↦ rightDirDerivOn f S x u`.** Under radial internality of `x` in `S`, the
right directional derivative is convex on `E`. -/
theorem convexOn_rightDirDerivOn (hf : ConvexOn ℝ S f)
    (hrad : ∀ u : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • u ∈ S) :
    ConvexOn ℝ Set.univ (rightDirDerivOn f S x) := by
  have hx : x ∈ S := mem_of_radially_internal hrad
  refine ⟨convex_univ, fun u _ w _ a b ha hb _ ↦ ?_⟩
  calc rightDirDerivOn f S x (a • u + b • w)
      ≤ rightDirDerivOn f S x (a • u) + rightDirDerivOn f S x (b • w) :=
        rightDirDerivOn_add_le hf hrad (a • u) (b • w)
    _ = a • rightDirDerivOn f S x u + b • rightDirDerivOn f S x w := by
        rw [rightDirDerivOn_smul_of_nonneg f hx u ha, rightDirDerivOn_smul_of_nonneg f hx w hb,
          smul_eq_mul, smul_eq_mul]

/-- **Concavity of `u ↦ leftDirDerivOn f S x u`.** Under radial internality of `x` in `S`, the
left directional derivative is concave on `E`. -/
theorem concaveOn_leftDirDerivOn (hf : ConvexOn ℝ S f)
    (hrad : ∀ u : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • u ∈ S) :
    ConcaveOn ℝ Set.univ (leftDirDerivOn f S x) := by
  have hx : x ∈ S := mem_of_radially_internal hrad
  refine ⟨convex_univ, fun u _ w _ a b ha hb _ ↦ ?_⟩
  calc a • leftDirDerivOn f S x u + b • leftDirDerivOn f S x w
      = leftDirDerivOn f S x (a • u) + leftDirDerivOn f S x (b • w) := by
        rw [leftDirDerivOn_smul_of_nonneg f hx u ha, leftDirDerivOn_smul_of_nonneg f hx w hb,
          smul_eq_mul, smul_eq_mul]
    _ ≤ leftDirDerivOn f S x (a • u + b • w) :=
        leftDirDerivOn_add_ge hf hrad (a • u) (b • w)

end Calculus

/-! ### Moreau–Rockafellar max-formula and Gâteaux singleton criterion -/

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private lemma continuous_linearMap_of_le_continuous [IsTopologicalAddGroup E] (g : E →ₗ[ℝ] ℝ)
    {p : E → ℝ} (hp0 : p 0 = 0) (hp : Continuous p) (hgp : ∀ u, g u ≤ p u) :
    Continuous g := by
  refine continuous_of_continuousAt_zero g ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ u in 𝓝 (0 : E), p u < ε :=
    (hp.continuousAt (x := (0 : E))).eventually (by rw [hp0]; exact gt_mem_nhds hε)
  have h2 : ∀ᶠ u in 𝓝 (0 : E), p (-u) < ε :=
    ((hp.comp continuous_neg).continuousAt (x := (0 : E))).eventually
      (by dsimp only [Function.comp_apply]; rw [neg_zero, hp0]; exact gt_mem_nhds hε)
  filter_upwards [h1, h2] with u hu1 hu2
  rw [Real.dist_0_eq_abs, abs_lt]
  refine ⟨?_, (hgp u).trans_lt hu1⟩
  have hneg := (hgp (-u)).trans_lt hu2
  rw [map_neg] at hneg; linarith

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Every interior point `x ∈ interior S` of a set `S` in a real topological vector space is
radially internal to `S`. -/
theorem radially_internal_of_mem_interior {S : Set E} {x : E} (hx : x ∈ interior S) (u : E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • u ∈ S := by
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • u) 0 := by fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hx))
  refine ⟨r / 2, half_pos hr, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_0_eq_abs]; linarith

/-- At an interior point `x ∈ interior S` of a convex set `S`, a continuous linear functional
`ℓ : StrongDual ℝ E` belongs to `subdifferential (topDualPairing ℝ E).flip f_S x` if and only if
`ℓ v ≤ rightDirDerivOn f S x v` for every direction `v : E`. -/
theorem mem_subdifferential_ite_iff_forall_le_rightDirDerivOn {S : Set E} [DecidablePred (· ∈ S)]
    {f : E → ℝ} (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) {ℓ : StrongDual ℝ E} :
    ℓ ∈ subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x ↔
      ∀ v : E, ℓ v ≤ rightDirDerivOn f S x v := by
  have hxS : x ∈ S := interior_subset hx
  have hrad := radially_internal_of_mem_interior hx
  rw [mem_subdifferential_ite_iff (topDualPairing ℝ E).flip hxS]
  constructor
  · intro hℓ v
    obtain ⟨δ, hδ, -, hx_pos⟩ := seg_of_radially_internal hrad v
    rw [rightDirDerivOn_def]
    refine le_csInf ⟨_, ⟨δ, ⟨hδ, hx_pos⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ⟨ht, hxt⟩, rfl⟩
    have hineq : f x + ℓ ((x + t • v) - x) ≤ f (x + t • v) := hℓ (x + t • v) hxt
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hineq
    rw [le_div_iff₀ ht]; linarith
  · intro hℓ z hz
    obtain ⟨δ, hδ, hx_neg, -⟩ := seg_of_radially_internal hrad (z - x)
    have hsec := rightDirDerivOn_le_secant hf ⟨δ, hδ, hx_neg⟩ zero_lt_one
      (by simpa using hz : x + (1 : ℝ) • (z - x) ∈ S)
    simp only [one_smul, add_sub_cancel, div_one] at hsec
    have hle : ℓ (z - x) ≤ f z - f x := (hℓ (z - x)).trans hsec
    change f x + ℓ (z - x) ≤ f z; linarith

/-- **Two-sided subgradient characterization.**
At an interior point `x ∈ interior S` of a convex set `S`, `ℓ ∈ ∂f_S(x)` if and only if
`leftDirDerivOn f S x v ≤ ℓ v ∧ ℓ v ≤ rightDirDerivOn f S x v` for every `v : E`. -/
theorem mem_subdifferential_ite_iff_forall_leftDirDerivOn_le_and_le {S : Set E}
    [DecidablePred (· ∈ S)] {f : E → ℝ} (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S)
    {ℓ : StrongDual ℝ E} :
    ℓ ∈ subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x ↔
      ∀ v : E, leftDirDerivOn f S x v ≤ ℓ v ∧ ℓ v ≤ rightDirDerivOn f S x v := by
  rw [mem_subdifferential_ite_iff_forall_le_rightDirDerivOn hf hx]
  refine ⟨fun h v ↦ ⟨?_, h v⟩, fun h v ↦ (h v).2⟩
  rw [leftDirDerivOn_eq_neg_rightDirDerivOn_neg]
  have hneg := h (-v); rw [map_neg] at hneg; linarith

/-- **Continuity of `v ↦ rightDirDerivOn f S x v`.** If `f` is convex on `S` and
continuous at `x ∈ interior S`, then `rightDirDerivOn f S x` is continuous on `E`. -/
theorem continuous_rightDirDerivOn {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) {x : E}
    (hx : x ∈ interior S) (hcont : ContinuousAt f x) :
    Continuous (rightDirDerivOn f S x) := by
  have hrad := radially_internal_of_mem_interior hx
  set U := S ∩ {z : E | f z ≤ f x + 1}
  have hU_mem : U ∈ 𝓝 x := Filter.inter_mem (mem_interior_iff_mem_nhds.1 hx)
    (hcont.eventually (ge_mem_nhds (by linarith : f x < f x + 1)))
  have hadd0 : ContinuousAt (fun u : E ↦ x + u) 0 := by fun_prop
  have hsub0 : ContinuousAt (fun u : E ↦ x - u) 0 := by fun_prop
  set W := ((fun u : E ↦ x + u) ⁻¹' U) ∩ ((fun u : E ↦ x - u) ⁻¹' U)
  have hW_nhds : W ∈ 𝓝 (0 : E) :=
    Filter.inter_mem (hadd0.preimage_mem_nhds (by simpa using hU_mem))
      (hsub0.preimage_mem_nhds (by simpa using hU_mem))
  have hW_symm : ∀ u ∈ W, -u ∈ W := fun u ⟨hu1, hu2⟩ ↦
    ⟨by simpa [sub_eq_add_neg] using hu2, by simpa [sub_eq_add_neg] using hu1⟩
  have hW_bnd : ∀ u ∈ W, rightDirDerivOn f S x u ≤ 1 := by
    rintro u ⟨⟨hxuS, hfxu⟩, ⟨hxnuS, -⟩⟩
    have hsec := rightDirDerivOn_le_secant hf
      ⟨1, zero_lt_one, by simpa using hxnuS⟩ zero_lt_one (by simpa using hxuS)
    simp only [one_smul, div_one] at hsec
    have hfxu' : f (x + u) ≤ f x + 1 := hfxu
    linarith
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsmulW : (ε / 2) • W ∈ 𝓝 (0 : E) := set_smul_mem_nhds_zero_iff (ne_of_gt hε2) |>.2 hW_nhds
  have hsub_u0 : ContinuousAt (fun u : E ↦ u - u₀) u₀ := by fun_prop
  filter_upwards [hsub_u0.preimage_mem_nhds (by simpa using hsmulW)] with u hu
  rw [Real.dist_eq]
  rcases mem_smul_set.1 (mem_preimage.1 hu) with ⟨w, hwW, hwu⟩
  have hstep (a b d : E) (hd : d ∈ W) (hab : a = b + (ε / 2) • d) :
      rightDirDerivOn f S x a - rightDirDerivOn f S x b ≤ ε / 2 := by
    calc rightDirDerivOn f S x a - rightDirDerivOn f S x b
        ≤ rightDirDerivOn f S x b + rightDirDerivOn f S x ((ε / 2) • d) -
            rightDirDerivOn f S x b := by
          rw [hab]; exact sub_le_sub_right (rightDirDerivOn_add_le hf hrad b ((ε / 2) • d)) _
      _ = (ε / 2) * rightDirDerivOn f S x d := by
          rw [add_sub_cancel_left, rightDirDerivOn_smul_of_pos f S x d hε2]
      _ ≤ ε / 2 := by nlinarith [hW_bnd d hd]
  have h1 := hstep u u₀ w hwW (by rw [hwu]; abel)
  have h2 := hstep u₀ u (-w) (hW_symm w hwW) (by rw [smul_neg, ← sub_eq_add_neg, hwu]; abel)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **Continuity of `v ↦ leftDirDerivOn f S x v`.** If `f` is convex on `S` and continuous at
`x ∈ interior S`, then `leftDirDerivOn f S x` is continuous on `E`. -/
theorem continuous_leftDirDerivOn {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) {x : E}
    (hx : x ∈ interior S) (hcont : ContinuousAt f x) :
    Continuous (leftDirDerivOn f S x) := by
  rw [show leftDirDerivOn f S x = fun v ↦ -rightDirDerivOn f S x (-v) from
    funext (leftDirDerivOn_eq_neg_rightDirDerivOn_neg f S x)]
  exact ((continuous_rightDirDerivOn hf hx hcont).comp continuous_neg).neg

/-- **Intermediate-slope realization.** If `f` is convex on `S` and continuous at
`x ∈ interior S`, then for every direction `v : E` and every scalar
`α ∈ [leftDirDerivOn f S x v, rightDirDerivOn f S x v]`, there exists a continuous linear
subgradient `ℓ ∈ ∂f_S(x)` with `ℓ v = α`. -/
theorem exists_mem_subdifferential_ite_eval_eq {S : Set E} [DecidablePred (· ∈ S)] {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) (hcont : ContinuousAt f x) (v : E)
    {α : ℝ} (hα : α ∈ Set.Icc (leftDirDerivOn f S x v) (rightDirDerivOn f S x v)) :
    ∃ ℓ ∈ subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x, ℓ v = α := by
  have hxS : x ∈ S := interior_subset hx
  have hrad := radially_internal_of_mem_interior hx
  set p := rightDirDerivOn f S x
  have hp0 : p 0 = 0 := rightDirDerivOn_zero_right f hxS
  have hphom : ∀ c : ℝ, 0 < c → ∀ u, p (c • u) = c * p u :=
    fun c hc u ↦ rightDirDerivOn_smul_of_pos f S x u hc
  have hpadd : ∀ u w, p (u + w) ≤ p u + p w := rightDirDerivOn_add_le hf hrad
  have hpcont : Continuous p := continuous_rightDirDerivOn hf hx hcont
  have hlo : -p (-v) ≤ α := by simpa [p, leftDirDerivOn_eq_neg_rightDirDerivOn_neg] using hα.1
  have hhi : α ≤ p v := hα.2
  let φ : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' v α fun c hc ↦ by
    rcases eq_or_ne c 0 with rfl | hc_ne
    · simp
    · have hv0 : v = 0 := (smul_eq_zero.1 hc).resolve_left hc_ne
      have hα0 : α = 0 := by
        rw [hv0, neg_zero, hp0, neg_zero] at hlo; rw [hv0, hp0] at hhi; linarith
      simp [hα0]
  have hφ_le : ∀ z : φ.domain, φ z ≤ p z := by
    rintro ⟨u, hu⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul]
    change c * α ≤ p (c • v)
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hpos : 0 < -c := neg_pos.2 hc
      have h1 : p (c • v) = (-c) * p (-v) := by
        rw [show c • v = (-c) • (-v) by rw [smul_neg, neg_smul, neg_neg], hphom (-c) hpos (-v)]
      nlinarith
    · simp [hp0]
    · rw [hphom c hc v]; exact mul_le_mul_of_nonneg_left hhi hc.le
  obtain ⟨g, hgφ, hgp⟩ := exists_extension_of_le_sublinear φ p hphom hpadd hφ_le
  have hgv : g v = α :=
    (hgφ ⟨v, Submodule.mem_span_singleton_self v⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)
  let ℓ : StrongDual ℝ E := ⟨g, continuous_linearMap_of_le_continuous g hp0 hpcont hgp⟩
  exact ⟨ℓ, (mem_subdifferential_ite_iff_forall_le_rightDirDerivOn hf hx).2 hgp, hgv⟩

/-- **Nonemptiness of the subdifferential at interior continuity points.**
If `f` is convex on `S` and continuous at `x ∈ interior S`, then `∂f_S(x)` is nonempty. -/
theorem nonempty_subdifferential_ite {S : Set E} [DecidablePred (· ∈ S)] {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) (hcont : ContinuousAt f x) :
    (subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x).Nonempty := by
  have hxS : x ∈ S := interior_subset hx
  obtain ⟨ℓ, hℓ, -⟩ := exists_mem_subdifferential_ite_eval_eq hf hx hcont 0
    (by simp [hxS] : (0 : ℝ) ∈ Set.Icc (leftDirDerivOn f S x 0) (rightDirDerivOn f S x 0))
  exact ⟨ℓ, hℓ⟩

/-- **Moreau–Rockafellar max-formula.** At an interior continuity point
`x ∈ interior S` of a convex function `f` on `S`, `rightDirDerivOn f S x v` is the greatest value
of `ℓ v` over `ℓ ∈ ∂f_S(x)`. -/
theorem isGreatest_eval_subdifferential_ite {S : Set E} [DecidablePred (· ∈ S)] {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) (hcont : ContinuousAt f x) (v : E) :
    IsGreatest ((fun ℓ : StrongDual ℝ E ↦ ℓ v) ''
      subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x)
      (rightDirDerivOn f S x v) := by
  obtain ⟨δ, hδ, hx_neg, hx_pos⟩ := seg_of_radially_internal
    (radially_internal_of_mem_interior hx) v
  have hle := leftDirDerivOn_le_rightDirDerivOn hf ⟨δ, hδ, hx_neg⟩ ⟨δ, hδ, hx_pos⟩
  obtain ⟨ℓ, hℓ, hℓv⟩ := exists_mem_subdifferential_ite_eval_eq hf hx hcont v ⟨hle, le_rfl⟩
  refine ⟨⟨ℓ, hℓ, hℓv⟩, ?_⟩
  rintro _ ⟨ℓ', hℓ', rfl⟩
  exact (mem_subdifferential_ite_iff_forall_le_rightDirDerivOn hf hx).1 hℓ' v

/-- **Moreau–Rockafellar min-formula.** At an interior continuity point
`x ∈ interior S` of a convex function `f` on `S`, `leftDirDerivOn f S x v` is the least value of
`ℓ v` over `ℓ ∈ ∂f_S(x)`. -/
theorem isLeast_eval_subdifferential_ite {S : Set E} [DecidablePred (· ∈ S)] {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) (hcont : ContinuousAt f x) (v : E) :
    IsLeast ((fun ℓ : StrongDual ℝ E ↦ ℓ v) ''
      subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x)
      (leftDirDerivOn f S x v) := by
  obtain ⟨δ, hδ, hx_neg, hx_pos⟩ := seg_of_radially_internal
    (radially_internal_of_mem_interior hx) v
  have hle := leftDirDerivOn_le_rightDirDerivOn hf ⟨δ, hδ, hx_neg⟩ ⟨δ, hδ, hx_pos⟩
  obtain ⟨ℓ, hℓ, hℓv⟩ := exists_mem_subdifferential_ite_eval_eq hf hx hcont v ⟨le_rfl, hle⟩
  refine ⟨⟨ℓ, hℓ, hℓv⟩, ?_⟩
  rintro _ ⟨ℓ', hℓ', rfl⟩
  exact ((mem_subdifferential_ite_iff_forall_leftDirDerivOn_le_and_le hf hx).1 hℓ' v).1

/-- Equal left and right directional derivatives `a` along `v` yield `HasLineDerivAt ℝ f a x v`. -/
theorem hasLineDerivAt_of_leftDirDerivOn_eq_rightDirDerivOn {S : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) {v : E} {a : ℝ}
    (hl : leftDirDerivOn f S x v = a) (hr : rightDirDerivOn f S x v = a) :
    HasLineDerivAt ℝ f a x v := by
  have hxS : x ∈ S := interior_subset hx
  have hseg := seg_of_radially_internal (radially_internal_of_mem_interior hx) v
  have htr : Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) (𝓝 a) :=
    hr ▸ tendsto_rightDirDerivOn hf hxS hseg
  have htl : Tendsto (fun t : ℝ ↦ (f x - f (x - t • v)) / t) (𝓝[>] 0) (𝓝 a) :=
    hl ▸ tendsto_leftDirDerivOn hf hxS hseg
  rw [hasLineDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT (0 : ℝ), tendsto_sup]
  refine ⟨?_, ?_⟩
  · have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2
        ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
         by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0) using neg_pos.2 ht⟩
    refine (htl.comp hneg).congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [neg_smul, sub_neg_eq_add, smul_eq_mul]; ring
  · refine htr.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_eq_mul, div_eq_inv_mul]

/-- Conversely, if `f` is convex on `S`, `x ∈ interior S`, and `HasLineDerivAt ℝ f a x v`, then
both `leftDirDerivOn f S x v` and `rightDirDerivOn f S x v` equal `a`. -/
theorem leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt {S : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) {v : E} {a : ℝ}
    (hd : HasLineDerivAt ℝ f a x v) :
    leftDirDerivOn f S x v = a ∧ rightDirDerivOn f S x v = a := by
  have hxS : x ∈ S := interior_subset hx
  have hseg := seg_of_radially_internal (radially_internal_of_mem_interior hx) v
  have hr_lim : Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) (𝓝 a) := by
    refine hd.tendsto_slope_zero_right.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_eq_mul, inv_mul_eq_div]
  have hl_lim : Tendsto (fun t : ℝ ↦ (f x - f (x - t • v)) / t) (𝓝[>] 0) (𝓝 a) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2
        ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
         by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using neg_lt_zero.2 ht⟩
    refine (hd.tendsto_slope_zero_left.comp hneg).congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [neg_smul, ← sub_eq_add_neg, smul_eq_mul]; ring
  exact ⟨tendsto_nhds_unique (tendsto_leftDirDerivOn hf hxS hseg) hl_lim,
    tendsto_nhds_unique (tendsto_rightDirDerivOn hf hxS hseg) hr_lim⟩

/-- Pairwise `iff` between singleton subdifferential `∂f_S(x) = {ℓ₀}` and equality of left and
right directional derivatives with `ℓ₀`. -/
theorem subdifferential_ite_eq_singleton_iff_dirDeriv_eq {S : Set E} [DecidablePred (· ∈ S)]
    {f : E → ℝ} (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) (hcont : ContinuousAt f x)
    (ℓ₀ : StrongDual ℝ E) :
    subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x = {ℓ₀} ↔
      ∀ v : E, leftDirDerivOn f S x v = ℓ₀ v ∧ rightDirDerivOn f S x v = ℓ₀ v := by
  constructor
  · intro hsing v
    have hmax := isGreatest_eval_subdifferential_ite hf hx hcont v
    have hmin := isLeast_eval_subdifferential_ite hf hx hcont v
    rw [hsing, image_singleton] at hmax hmin
    exact ⟨(isLeast_singleton.unique hmin).symm, (isGreatest_singleton.unique hmax).symm⟩
  · intro hdir
    ext ℓ
    rw [mem_subdifferential_ite_iff_forall_leftDirDerivOn_le_and_le hf hx, mem_singleton_iff]
    refine ⟨fun hℓ ↦ ?_, ?_⟩
    · ext v
      have hv := hℓ v
      rw [(hdir v).1, (hdir v).2] at hv
      exact le_antisymm hv.2 hv.1
    · rintro rfl v
      rw [(hdir v).1, (hdir v).2]
      exact ⟨le_rfl, le_rfl⟩

/-- Pairwise `iff` between singleton subdifferential `∂f_S(x) = {ℓ₀}` and two-sided Gâteaux line
differentiability `∀ v, HasLineDerivAt ℝ f (ℓ₀ v) x v`. -/
theorem subdifferential_ite_eq_singleton_iff_hasLineDerivAt {S : Set E} [DecidablePred (· ∈ S)]
    {f : E → ℝ} (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) (hcont : ContinuousAt f x)
    (ℓ₀ : StrongDual ℝ E) :
    subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x = {ℓ₀} ↔
      ∀ v : E, HasLineDerivAt ℝ f (ℓ₀ v) x v := by
  rw [subdifferential_ite_eq_singleton_iff_dirDeriv_eq hf hx hcont ℓ₀]
  exact ⟨fun h v ↦ hasLineDerivAt_of_leftDirDerivOn_eq_rightDirDerivOn hf hx (h v).1 (h v).2,
    fun h v ↦ leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt hf hx (h v)⟩

/-- **Gâteaux differentiability characterization of singleton subdifferentials.**
At an interior continuity point `x ∈ interior S` of a convex function `f` on `S`, for any
`ℓ₀ : StrongDual ℝ E`, the following three conditions are equivalent:
1. `subdifferential (topDualPairing ℝ E).flip f_S x = {ℓ₀}`;
2. `leftDirDerivOn f S x v = ℓ₀ v ∧ rightDirDerivOn f S x v = ℓ₀ v` for all `v : E`;
3. `HasLineDerivAt ℝ f (ℓ₀ v) x v` for all `v : E`. -/
theorem subdifferential_ite_eq_singleton_tfae {S : Set E} [DecidablePred (· ∈ S)] {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {x : E} (hx : x ∈ interior S) (hcont : ContinuousAt f x)
    (ℓ₀ : StrongDual ℝ E) :
    List.TFAE
      [subdifferential (topDualPairing ℝ E).flip
          (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x = {ℓ₀},
       ∀ v : E, leftDirDerivOn f S x v = ℓ₀ v ∧ rightDirDerivOn f S x v = ℓ₀ v,
       ∀ v : E, HasLineDerivAt ℝ f (ℓ₀ v) x v] := by
  tfae_have 1 ↔ 2 := subdifferential_ite_eq_singleton_iff_dirDeriv_eq hf hx hcont ℓ₀
  tfae_have 1 ↔ 3 := subdifferential_ite_eq_singleton_iff_hasLineDerivAt hf hx hcont ℓ₀
  tfae_finish

/-! ### Global specializations (`S = Set.univ`, `fun z ↦ (f z : EReal)`) -/

/-- Global subgradient characterization for a finite convex function `f : E → ℝ` coerced to
`EReal`. -/
theorem mem_subdifferential_coe_iff_forall_le_rightDirDeriv {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : E} {ℓ : StrongDual ℝ E} :
    ℓ ∈ subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x ↔
      ∀ v : E, ℓ v ≤ rightDirDeriv f x v := by
  classical
  simpa using mem_subdifferential_ite_iff_forall_le_rightDirDerivOn (S := Set.univ) hf
    (by simp : x ∈ interior (Set.univ : Set E)) (ℓ := ℓ)

/-- Global two-sided subgradient characterization for `f : E → ℝ` convex on `Set.univ`. -/
theorem mem_subdifferential_coe_iff_forall_leftDirDeriv_le_and_le {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : E} {ℓ : StrongDual ℝ E} :
    ℓ ∈ subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x ↔
      ∀ v : E, leftDirDeriv f x v ≤ ℓ v ∧ ℓ v ≤ rightDirDeriv f x v := by
  classical
  simpa using mem_subdifferential_ite_iff_forall_leftDirDerivOn_le_and_le (S := Set.univ) hf
    (by simp : x ∈ interior (Set.univ : Set E)) (ℓ := ℓ)

/-- Global Moreau–Rockafellar max-formula for `f : E → ℝ` convex on `Set.univ` and continuous at
`x`. -/
theorem isGreatest_eval_subdifferential_coe {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E}
    (hcont : ContinuousAt f x) (v : E) :
    IsGreatest ((fun ℓ : StrongDual ℝ E ↦ ℓ v) ''
      subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x)
      (rightDirDeriv f x v) := by
  classical
  simpa using isGreatest_eval_subdifferential_ite (S := Set.univ) hf
    (by simp : x ∈ interior (Set.univ : Set E)) hcont v

/-- Global Moreau–Rockafellar min-formula for `f : E → ℝ` convex on `Set.univ` and continuous at
`x`. -/
theorem isLeast_eval_subdifferential_coe {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E}
    (hcont : ContinuousAt f x) (v : E) :
    IsLeast ((fun ℓ : StrongDual ℝ E ↦ ℓ v) ''
      subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x)
      (leftDirDeriv f x v) := by
  classical
  simpa using isLeast_eval_subdifferential_ite (S := Set.univ) hf
    (by simp : x ∈ interior (Set.univ : Set E)) hcont v

/-- Global Gâteaux singleton `List.TFAE` for `f : E → ℝ` convex on `Set.univ` and continuous at
`x`. -/
theorem subdifferential_coe_eq_singleton_tfae {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E}
    (hcont : ContinuousAt f x) (ℓ₀ : StrongDual ℝ E) :
    List.TFAE
      [subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x = {ℓ₀},
       ∀ v : E, leftDirDeriv f x v = ℓ₀ v ∧ rightDirDeriv f x v = ℓ₀ v,
       ∀ v : E, HasLineDerivAt ℝ f (ℓ₀ v) x v] := by
  classical
  simpa using subdifferential_ite_eq_singleton_tfae (S := Set.univ) hf
    (by simp : x ∈ interior (Set.univ : Set E)) hcont ℓ₀

end TopologicalVectorSpace

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Every continuous linear functional `ℓ₀ : StrongDual ℝ E` has exact directional derivatives
equal to `ℓ₀ v` and singleton subdifferential `{ℓ₀}` at every point `x : E`. -/
theorem subdifferential_coe_continuousLinearMap_eq_singleton {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (ℓ₀ : StrongDual ℝ E) (x : E) :
    leftDirDeriv ℓ₀ x = ℓ₀ ∧ rightDirDeriv ℓ₀ x = ℓ₀ ∧
      subdifferential (topDualPairing ℝ E).flip (fun z ↦ (ℓ₀ z : EReal)) x = {ℓ₀} := by
  have hconv : ConvexOn ℝ Set.univ (ℓ₀ : E → ℝ) := ℓ₀.toLinearMap.convexOn convex_univ
  have hcont : ContinuousAt (ℓ₀ : E → ℝ) x := ℓ₀.continuous.continuousAt
  have hr : ∀ v : E, rightDirDeriv ℓ₀ x v = ℓ₀ v := fun v ↦ by
    have hset : ((fun t : ℝ ↦ (ℓ₀ (x + t • v) - ℓ₀ x) / t) '' Ioi (0 : ℝ)) = {ℓ₀ v} := by
      ext y
      simp only [map_add, map_smul, smul_eq_mul, add_sub_cancel_left, mem_image, mem_Ioi,
        mem_singleton_iff]
      refine ⟨fun ⟨t, ht, hy⟩ ↦ ?_, fun hy ↦ ⟨1, zero_lt_one, by simp [hy]⟩⟩
      rw [mul_div_cancel_left₀ _ ht.ne'] at hy; exact hy.symm
    rw [rightDirDeriv_def, hset, csInf_singleton]
  have hl : ∀ v : E, leftDirDeriv ℓ₀ x v = ℓ₀ v := fun v ↦ by
    rw [leftDirDeriv_eq_neg_rightDirDeriv_neg, hr (-v), map_neg, neg_neg]
  have hsing : subdifferential (topDualPairing ℝ E).flip (fun z ↦ (ℓ₀ z : EReal)) x = {ℓ₀} := by
    classical
    simpa using (subdifferential_ite_eq_singleton_iff_dirDeriv_eq (S := Set.univ) hconv
      (by simp : x ∈ interior (Set.univ : Set E)) hcont ℓ₀).2 fun v ↦ ⟨hl v, hr v⟩
  exact ⟨funext hl, funext hr, hsing⟩

/-- On any seminormed real vector space `F`, the norm `z ↦ ‖z‖` at `0` satisfies
`rightDirDeriv norm 0 v = ‖v‖` and `leftDirDeriv norm 0 v = -‖v‖` for every direction `v : F`. -/
theorem leftDirDeriv_and_rightDirDeriv_norm_zero {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (v : F) :
    leftDirDeriv (norm : F → ℝ) 0 v = -‖v‖ ∧ rightDirDeriv (norm : F → ℝ) 0 v = ‖v‖ := by
  have hr : ∀ u : F, rightDirDeriv (norm : F → ℝ) 0 u = ‖u‖ := fun u ↦ by
    have hset : ((fun t : ℝ ↦ (‖(0 : F) + t • u‖ - ‖(0 : F)‖) / t) '' Ioi (0 : ℝ)) = {‖u‖} := by
      ext y
      simp only [zero_add, norm_zero, sub_zero, mem_image, mem_Ioi, mem_singleton_iff]
      refine ⟨fun ⟨t, ht, hy⟩ ↦ ?_, fun hy ↦ ⟨1, zero_lt_one, by simp [hy]⟩⟩
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_div_cancel_left₀ _ ht.ne'] at hy
      exact hy.symm
    rw [rightDirDeriv_def, hset, csInf_singleton]
  exact ⟨by rw [leftDirDeriv_eq_neg_rightDirDeriv_neg, hr (-v), norm_neg], hr v⟩

/-- **Nonsmooth separation witness on any nontrivial real normed space `F`.**
For `f = norm` at `x = 0`, there exist a nonzero direction `v : F` and two distinct continuous
linear subgradients `ℓ₁, ℓ₂ ∈ ∂(‖·‖)(0)` such that `leftDirDeriv norm 0 v < rightDirDeriv norm 0 v`,
`ℓ₁ v = -‖v‖`, `ℓ₂ v = ‖v‖`, `ℓ₁ ≠ ℓ₂`, and `norm` is not line-differentiable at `0` along `v`. -/
theorem exists_norm_leftDirDeriv_lt_rightDirDeriv_and_nonsingleton_subdifferential
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    ∃ (v : F) (ℓ₁ ℓ₂ : StrongDual ℝ F),
      v ≠ 0 ∧
      leftDirDeriv (norm : F → ℝ) 0 v < rightDirDeriv (norm : F → ℝ) 0 v ∧
      ℓ₁ ∈ subdifferential (topDualPairing ℝ F).flip (fun z : F ↦ (‖z‖ : EReal)) 0 ∧
      ℓ₂ ∈ subdifferential (topDualPairing ℝ F).flip (fun z : F ↦ (‖z‖ : EReal)) 0 ∧
      ℓ₁ v = leftDirDeriv (norm : F → ℝ) 0 v ∧
      ℓ₂ v = rightDirDeriv (norm : F → ℝ) 0 v ∧
      ℓ₁ ≠ ℓ₂ ∧
      ¬ LineDifferentiableAt ℝ (norm : F → ℝ) 0 v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hconv : ConvexOn ℝ Set.univ (norm : F → ℝ) := convexOn_univ_norm
  have hcont : ContinuousAt (norm : F → ℝ) 0 := continuous_norm.continuousAt
  have hdir := leftDirDeriv_and_rightDirDeriv_norm_zero v
  have hlt : leftDirDeriv (norm : F → ℝ) 0 v < rightDirDeriv (norm : F → ℝ) 0 v := by
    rw [hdir.1, hdir.2]; linarith
  obtain ⟨ℓ₁, hℓ₁, hℓ₁v⟩ := (isLeast_eval_subdifferential_coe hconv hcont v).1
  obtain ⟨ℓ₂, hℓ₂, hℓ₂v⟩ := (isGreatest_eval_subdifferential_coe hconv hcont v).1
  have hne : ℓ₁ ≠ ℓ₂ := fun heq ↦ hlt.ne ((hℓ₁v.symm.trans (congrArg (· v) heq)).trans hℓ₂v)
  have hnot_diff : ¬ LineDifferentiableAt ℝ (norm : F → ℝ) 0 v := fun hdiff ↦ by
    have hd := leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt (S := Set.univ) hconv
      (by simp : (0 : F) ∈ interior (Set.univ : Set F)) hdiff.hasLineDerivAt
    simp only [leftDirDerivOn_univ, rightDirDerivOn_univ] at hd
    exact hlt.ne (hd.1.trans hd.2.symm)
  exact ⟨v, ℓ₁, ℓ₂, hv, hlt, hℓ₁, hℓ₂, hℓ₁v, hℓ₂v, hne, hnot_diff⟩

end Witnesses

end TauCeti

end

end
