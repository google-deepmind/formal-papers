/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sublevel Representation and Bisection for Quasiconvex Optimization

Coordinate-free foundations of the bisection method for constrained quasiconvex optimization via
convex sublevel feasibility problems:

1. **Convex sublevel representations**: `PaperLib.Optimization.IsConvexSublevelRep` formalizing a
   family of convex functions `φ : ℝ → E → ℝ` whose zero-sublevel sets `{x ∈ D | φ z x ≤ 0}`
   coincide with the `z`-sublevel sets `{x ∈ D | Φ x ≤ z}` of a quasiconvex objective `Φ`, proving
   convexity of the combined constrained feasibility set `{x ∈ Ω | φ z x ≤ 0}`.
2. **Bisection step and iterates**: `PaperLib.Optimization.bisectionStep`,
   `PaperLib.Optimization.bisectionIter`, and `PaperLib.Optimization.bisectionMidpoint` driven by
   an arbitrary feasibility predicate `P : ℝ → Prop`.
3. **Exact width halving, bracket invariants, and convergence**: geometric width decay
   `u_k - l_k = (u_0 - l_0) / 2 ^ k`, monotonicity of lower and upper brackets, optimal-value
   bracketing `l_k ≤ sInf (Φ '' Ω) ≤ u_k`, existence of feasible `ε`-optimal iterates, finite
   termination to any prescribed tolerance `ε > 0`, and exact trajectory invariance under logically
   equivalent feasibility predicates.

## Main declarations

* Convex sublevel representations: `PaperLib.Optimization.IsConvexSublevelRep`,
  `PaperLib.Optimization.isConvexSublevelRep_iff`,
  `PaperLib.Optimization.IsConvexSublevelRep.quasiconvexOn`,
  `PaperLib.Optimization.IsConvexSublevelRep.convex_feasibleSet`.
* Bisection recursion: `PaperLib.Optimization.bisectionStep`,
  `PaperLib.Optimization.bisectionIter`, `PaperLib.Optimization.bisectionMidpoint`,
  `PaperLib.Optimization.bisectionStep_def`, `PaperLib.Optimization.bisectionIter_zero`,
  `PaperLib.Optimization.bisectionIter_succ`.
* Convergence and equivalence: `PaperLib.Optimization.bisectionIter_width`,
  `PaperLib.Optimization.bisectionIter_fst_le_snd`,
  `PaperLib.Optimization.bisectionIter_fst_mono`,
  `PaperLib.Optimization.bisectionIter_snd_anti`,
  `PaperLib.Optimization.bisectionIter_brackets_sInf`,
  `PaperLib.Optimization.bisectionIter_exists_feasible_le`,
  `PaperLib.Optimization.bisectionIter_suboptimality_le`,
  `PaperLib.Optimization.exists_bisectionIter_width_lt`,
  `PaperLib.Optimization.bisectionIter_congr`.

## References

* Vinesha Peiris, Nadezda Sukhorukova, *The extension of linear inequality method for
  generalised rational Chebyshev approximation to approximation by general quasilinear
  functions*, arXiv:2011.07731 (2020) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.Optimization

/-! ### 1. Convex Sublevel Representations -/

section SublevelRep

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A family `φ : ℝ → E → ℝ` is a convex sublevel representation of `Φ : E → ℝ` on `D` if each
`φ z` is convex on `D` and `φ z x ≤ 0 ↔ Φ x ≤ z` for every `x ∈ D` and `z : ℝ`. -/
def IsConvexSublevelRep (D : Set E) (Φ : E → ℝ) (φ : ℝ → E → ℝ) : Prop :=
  (∀ z : ℝ, ConvexOn ℝ D (φ z)) ∧ ∀ z : ℝ, ∀ x ∈ D, (φ z x ≤ 0 ↔ Φ x ≤ z)

/-- Unfolding identity for `PaperLib.Optimization.IsConvexSublevelRep`. -/
theorem isConvexSublevelRep_def (D : Set E) (Φ : E → ℝ) (φ : ℝ → E → ℝ) :
    IsConvexSublevelRep D Φ φ =
      ((∀ z : ℝ, ConvexOn ℝ D (φ z)) ∧ ∀ z : ℝ, ∀ x ∈ D, (φ z x ≤ 0 ↔ Φ x ≤ z)) := by
  unfold IsConvexSublevelRep; rfl

theorem isConvexSublevelRep_iff {D : Set E} {Φ : E → ℝ} {φ : ℝ → E → ℝ} :
    IsConvexSublevelRep D Φ φ ↔
      (∀ z : ℝ, ConvexOn ℝ D (φ z)) ∧ ∀ z : ℝ, ∀ x ∈ D, (φ z x ≤ 0 ↔ Φ x ≤ z) := by
  unfold IsConvexSublevelRep; rfl

/-- Any objective admitting a convex sublevel representation on `D` is quasiconvex on `D`. -/
theorem IsConvexSublevelRep.quasiconvexOn {D : Set E} {Φ : E → ℝ} {φ : ℝ → E → ℝ}
    (hrep : IsConvexSublevelRep D Φ φ) : QuasiconvexOn ℝ D Φ := by
  intro z
  have hset : {x ∈ D | Φ x ≤ z} = {x ∈ D | φ z x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq]
    exact and_congr_right fun hx ↦ (hrep.2 z x hx).symm
  rw [hset]
  exact (hrep.1 z).convex_le 0

/-- Given a convex sublevel representation `φ` of `Φ` on `D` and a convex feasible region
`Ω ⊆ D`, the `z`-level feasibility set `{x ∈ Ω | φ z x ≤ 0}` is convex and equals
`{x ∈ Ω | Φ x ≤ z}`. -/
theorem IsConvexSublevelRep.convex_feasibleSet {D Ω : Set E} {Φ : E → ℝ} {φ : ℝ → E → ℝ}
    (hrep : IsConvexSublevelRep D Φ φ) (hΩD : Ω ⊆ D) (hΩ : Convex ℝ Ω) (z : ℝ) :
    Convex ℝ {x ∈ Ω | φ z x ≤ 0} ∧ {x ∈ Ω | φ z x ≤ 0} = {x ∈ Ω | Φ x ≤ z} := by
  have heq : {x ∈ Ω | φ z x ≤ 0} = {x ∈ Ω | Φ x ≤ z} := by
    ext x
    simp only [mem_ofPred_eq]
    exact and_congr_right fun hx ↦ hrep.2 z x (hΩD hx)
  have hconv : Convex ℝ {x ∈ Ω | Φ x ≤ z} := by
    have hsub : {x ∈ Ω | Φ x ≤ z} = Ω ∩ {x ∈ D | Φ x ≤ z} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun ⟨hx, hΦ⟩ ↦ ⟨hx, hΩD hx, hΦ⟩, fun ⟨hx, _, hΦ⟩ ↦ ⟨hx, hΦ⟩⟩
    rw [hsub]
    exact hΩ.inter (hrep.quasiconvexOn z)
  exact ⟨heq ▸ hconv, heq⟩

/-- A constrained feasible region defined by convex inequality constraints `Φᵢ x ≤ 0` and linear
equality constraints `A x = b` inside a convex domain `D` is convex. -/
theorem convex_constrainedFeasibleSet {ι F : Type*} [AddCommMonoid F] [Module ℝ F]
    {D : Set E} (hD : Convex ℝ D) (Φc : ι → E → ℝ) (hΦc : ∀ i, ConvexOn ℝ D (Φc i))
    (A : E →ₗ[ℝ] F) (b : F) :
    Convex ℝ {x ∈ D | (∀ i, Φc i x ≤ 0) ∧ A x = b} := by
  have hset : {x ∈ D | (∀ i, Φc i x ≤ 0) ∧ A x = b} =
      D ∩ (⋂ i, {x ∈ D | Φc i x ≤ 0}) ∩ {x | A x = b} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hxD, hle, hA⟩
      exact ⟨⟨hxD, fun i ↦ ⟨hxD, hle i⟩⟩, hA⟩
    · rintro ⟨⟨hxD, hle⟩, hA⟩
      exact ⟨hxD, fun i ↦ (hle i).2, hA⟩
  rw [hset]
  refine (hD.inter (convex_iInter fun i ↦ (hΦc i).convex_le 0)).inter ?_
  intro x hx y hy a b' _ _ hab
  simp only [mem_ofPred_eq, map_add, map_smul] at hx hy ⊢
  rw [hx, hy, ← add_smul, hab, one_smul]

end SublevelRep

/-! ### 2. Bisection Step, Iterates, and Convergence -/

section Bisection

/-- One step of quasiconvex bisection driven by a feasibility predicate `P : ℝ → Prop`:
if the midpoint `(l + u) / 2` is feasible, lower the upper bound to the midpoint; otherwise raise
the lower bound to the midpoint. -/
noncomputable def bisectionStep (P : ℝ → Prop) (lu : ℝ × ℝ) : ℝ × ℝ :=
  let _ := Classical.decPred P
  let z := (lu.1 + lu.2) / 2
  if P z then (lu.1, z) else (z, lu.2)

/-- Unfolding identity for `PaperLib.Optimization.bisectionStep`. -/
theorem bisectionStep_def (P : ℝ → Prop) (lu : ℝ × ℝ) :
    bisectionStep P lu =
      let _ := Classical.decPred P
      if P ((lu.1 + lu.2) / 2) then (lu.1, (lu.1 + lu.2) / 2)
      else ((lu.1 + lu.2) / 2, lu.2) := by
  unfold bisectionStep; rfl

/-- Evaluation of `PaperLib.Optimization.bisectionStep` when the midpoint is feasible. -/
theorem bisectionStep_of_pos {P : ℝ → Prop} {l u : ℝ} (h : P ((l + u) / 2)) :
    bisectionStep P (l, u) = (l, (l + u) / 2) := by
  classical
  rw [bisectionStep_def]
  simp only [ite_eq_left_iff]
  exact fun hc ↦ absurd h hc

/-- Evaluation of `PaperLib.Optimization.bisectionStep` when the midpoint is infeasible. -/
theorem bisectionStep_of_neg {P : ℝ → Prop} {l u : ℝ} (h : ¬ P ((l + u) / 2)) :
    bisectionStep P (l, u) = ((l + u) / 2, u) := by
  classical
  rw [bisectionStep_def]
  simp only [ite_eq_right_iff]
  exact fun hc ↦ absurd hc h

/-- The `k`-th bisection bracket `(l_k, u_k)` starting from `(l₀, u₀)`. -/
noncomputable def bisectionIter (P : ℝ → Prop) (l₀ u₀ : ℝ) (k : ℕ) : ℝ × ℝ :=
  (bisectionStep P)^[k] (l₀, u₀)

/-- Unfolding identity for `PaperLib.Optimization.bisectionIter`. -/
theorem bisectionIter_def (P : ℝ → Prop) (l₀ u₀ : ℝ) (k : ℕ) :
    bisectionIter P l₀ u₀ k = (bisectionStep P)^[k] (l₀, u₀) := by
  unfold bisectionIter; rfl

@[simp, grind =]
theorem bisectionIter_zero (P : ℝ → Prop) (l₀ u₀ : ℝ) :
    bisectionIter P l₀ u₀ 0 = (l₀, u₀) := by
  unfold bisectionIter; rfl

@[simp, grind =]
theorem bisectionIter_succ (P : ℝ → Prop) (l₀ u₀ : ℝ) (k : ℕ) :
    bisectionIter P l₀ u₀ (k + 1) = bisectionStep P (bisectionIter P l₀ u₀ k) :=
  Function.iterate_succ_apply' (bisectionStep P) k (l₀, u₀)

/-- The midpoint `(l_k + u_k) / 2` of the `k`-th bisection bracket. -/
noncomputable def bisectionMidpoint (P : ℝ → Prop) (l₀ u₀ : ℝ) (k : ℕ) : ℝ :=
  ((bisectionIter P l₀ u₀ k).1 + (bisectionIter P l₀ u₀ k).2) / 2

/-- Unfolding identity for `PaperLib.Optimization.bisectionMidpoint`. -/
theorem bisectionMidpoint_def (P : ℝ → Prop) (l₀ u₀ : ℝ) (k : ℕ) :
    bisectionMidpoint P l₀ u₀ k =
      ((bisectionIter P l₀ u₀ k).1 + (bisectionIter P l₀ u₀ k).2) / 2 := by
  unfold bisectionMidpoint; rfl

/-- When the `k`-th midpoint is feasible, the `(k + 1)`-th bracket updates the upper bound to
the midpoint. -/
theorem bisectionIter_succ_of_pos {P : ℝ → Prop} {l₀ u₀ : ℝ} {k : ℕ}
    (h : P (bisectionMidpoint P l₀ u₀ k)) :
    bisectionIter P l₀ u₀ (k + 1) =
      ((bisectionIter P l₀ u₀ k).1, bisectionMidpoint P l₀ u₀ k) := by
  rw [bisectionMidpoint_def] at h ⊢
  rw [bisectionIter_succ]
  exact bisectionStep_of_pos h

/-- When the `k`-th midpoint is infeasible, the `(k + 1)`-th bracket updates the lower bound to
the midpoint. -/
theorem bisectionIter_succ_of_neg {P : ℝ → Prop} {l₀ u₀ : ℝ} {k : ℕ}
    (h : ¬ P (bisectionMidpoint P l₀ u₀ k)) :
    bisectionIter P l₀ u₀ (k + 1) =
      (bisectionMidpoint P l₀ u₀ k, (bisectionIter P l₀ u₀ k).2) := by
  rw [bisectionMidpoint_def] at h ⊢
  rw [bisectionIter_succ]
  exact bisectionStep_of_neg h

/-- Exact geometric width halving: `u_k - l_k = (u₀ - l₀) / 2 ^ k`. -/
theorem bisectionIter_width (P : ℝ → Prop) (l₀ u₀ : ℝ) (k : ℕ) :
    (bisectionIter P l₀ u₀ k).2 - (bisectionIter P l₀ u₀ k).1 = (u₀ - l₀) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bisectionIter_succ]
    set lu := bisectionIter P l₀ u₀ k
    by_cases h : P ((lu.1 + lu.2) / 2)
    · rw [bisectionStep_of_pos h]
      calc (lu.1 + lu.2) / 2 - lu.1 = (lu.2 - lu.1) / 2 := by ring
        _ = (u₀ - l₀) / (2 : ℝ) ^ k / 2 := by rw [ih]
        _ = (u₀ - l₀) / (2 : ℝ) ^ (k + 1) := by rw [div_div, pow_succ]
    · rw [bisectionStep_of_neg h]
      calc lu.2 - (lu.1 + lu.2) / 2 = (lu.2 - lu.1) / 2 := by ring
        _ = (u₀ - l₀) / (2 : ℝ) ^ k / 2 := by rw [ih]
        _ = (u₀ - l₀) / (2 : ℝ) ^ (k + 1) := by rw [div_div, pow_succ]

/-- Whenever `l₀ ≤ u₀`, every bisection bracket satisfies `l_k ≤ u_k`. -/
theorem bisectionIter_fst_le_snd (P : ℝ → Prop) {l₀ u₀ : ℝ} (hlu : l₀ ≤ u₀) (k : ℕ) :
    (bisectionIter P l₀ u₀ k).1 ≤ (bisectionIter P l₀ u₀ k).2 := by
  have hdiff : 0 ≤ (bisectionIter P l₀ u₀ k).2 - (bisectionIter P l₀ u₀ k).1 := by
    rw [bisectionIter_width]
    exact div_nonneg (sub_nonneg.mpr hlu) (by positivity)
  linarith

/-- Whenever `l₀ ≤ u₀`, the lower bracket `l_k` lies at or below the `k`-th midpoint. -/
theorem bisectionIter_fst_le_midpoint (P : ℝ → Prop) {l₀ u₀ : ℝ} (hlu : l₀ ≤ u₀) (k : ℕ) :
    (bisectionIter P l₀ u₀ k).1 ≤ bisectionMidpoint P l₀ u₀ k := by
  rw [bisectionMidpoint_def]
  have hle := bisectionIter_fst_le_snd P hlu k
  linarith

/-- Whenever `l₀ ≤ u₀`, the `k`-th midpoint lies at or below the upper bracket `u_k`. -/
theorem bisectionMidpoint_le_snd (P : ℝ → Prop) {l₀ u₀ : ℝ} (hlu : l₀ ≤ u₀) (k : ℕ) :
    bisectionMidpoint P l₀ u₀ k ≤ (bisectionIter P l₀ u₀ k).2 := by
  rw [bisectionMidpoint_def]
  have hle := bisectionIter_fst_le_snd P hlu k
  linarith

/-- Whenever `l₀ ≤ u₀`, the lower bracket sequence `k ↦ l_k` is monotone. -/
theorem bisectionIter_fst_mono (P : ℝ → Prop) {l₀ u₀ : ℝ} (hlu : l₀ ≤ u₀) :
    Monotone (fun k ↦ (bisectionIter P l₀ u₀ k).1) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [bisectionIter_succ]
  set lu := bisectionIter P l₀ u₀ k
  have hle : lu.1 ≤ lu.2 := bisectionIter_fst_le_snd P hlu k
  by_cases h : P ((lu.1 + lu.2) / 2)
  · rw [bisectionStep_of_pos h]
  · rw [bisectionStep_of_neg h]
    linarith

/-- Whenever `l₀ ≤ u₀`, the upper bracket sequence `k ↦ u_k` is antitone. -/
theorem bisectionIter_snd_anti (P : ℝ → Prop) {l₀ u₀ : ℝ} (hlu : l₀ ≤ u₀) :
    Antitone (fun k ↦ (bisectionIter P l₀ u₀ k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [bisectionIter_succ]
  set lu := bisectionIter P l₀ u₀ k
  have hle : lu.1 ≤ lu.2 := bisectionIter_fst_le_snd P hlu k
  by_cases h : P ((lu.1 + lu.2) / 2)
  · rw [bisectionStep_of_pos h]
    linarith
  · rw [bisectionStep_of_neg h]

/-- Trajectory invariance of `PaperLib.Optimization.bisectionStep` under logically equivalent
feasibility predicates. -/
theorem bisectionStep_congr {P₁ P₂ : ℝ → Prop} (hiff : ∀ z, P₁ z ↔ P₂ z) (lu : ℝ × ℝ) :
    bisectionStep P₁ lu = bisectionStep P₂ lu := by
  by_cases h : P₁ ((lu.1 + lu.2) / 2)
  · rw [bisectionStep_of_pos h, bisectionStep_of_pos ((hiff _).mp h)]
  · rw [bisectionStep_of_neg h, bisectionStep_of_neg (mt (hiff _).mpr h)]

/-- Exact trajectory invariance of `PaperLib.Optimization.bisectionIter` under logically equivalent
feasibility predicates. -/
theorem bisectionIter_congr {P₁ P₂ : ℝ → Prop} (hiff : ∀ z, P₁ z ↔ P₂ z)
    (l₀ u₀ : ℝ) (k : ℕ) :
    bisectionIter P₁ l₀ u₀ k = bisectionIter P₂ l₀ u₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bisectionIter_succ, bisectionIter_succ, ih, bisectionStep_congr hiff]

/-- Exact invariance of `PaperLib.Optimization.bisectionMidpoint` under logically equivalent
feasibility predicates. -/
theorem bisectionMidpoint_congr {P₁ P₂ : ℝ → Prop} (hiff : ∀ z, P₁ z ↔ P₂ z)
    (l₀ u₀ : ℝ) (k : ℕ) :
    bisectionMidpoint P₁ l₀ u₀ k = bisectionMidpoint P₂ l₀ u₀ k := by
  rw [bisectionMidpoint_def, bisectionMidpoint_def, bisectionIter_congr hiff]

/-- Bracket invariant for quasiconvex bisection: if `P z ↔ ∃ x ∈ Ω, Φ x ≤ z`, `Ω` is nonempty,
`Φ '' Ω` is bounded below, `l₀ ≤ sInf (Φ '' Ω)`, and `P u₀` holds, then every iterate `k`
satisfies `l_k ≤ sInf (Φ '' Ω) ≤ u_k` and `P u_k`. -/
theorem bisectionIter_brackets_sInf {E : Type*} {Ω : Set E} {Φ : E → ℝ} {P : ℝ → Prop}
    {l₀ u₀ : ℝ}
    (hΩ : Ω.Nonempty) (hbdd : BddBelow (Φ '' Ω))
    (hP : ∀ z, P z ↔ ∃ x ∈ Ω, Φ x ≤ z)
    (hl₀ : l₀ ≤ sInf (Φ '' Ω)) (hu₀ : P u₀) (k : ℕ) :
    (bisectionIter P l₀ u₀ k).1 ≤ sInf (Φ '' Ω) ∧
      sInf (Φ '' Ω) ≤ (bisectionIter P l₀ u₀ k).2 ∧
      P (bisectionIter P l₀ u₀ k).2 := by
  induction k with
  | zero =>
    obtain ⟨x₀, hx₀, hΦ₀⟩ := (hP u₀).mp hu₀
    exact ⟨hl₀, le_trans (csInf_le hbdd ⟨x₀, hx₀, rfl⟩) hΦ₀, hu₀⟩
  | succ k ih =>
    rcases ih with ⟨hlk, huk, hPuk⟩
    rw [bisectionIter_succ]
    set lu := bisectionIter P l₀ u₀ k
    set m := (lu.1 + lu.2) / 2
    by_cases hm : P m
    · rw [bisectionStep_of_pos hm]
      obtain ⟨x, hx, hΦx⟩ := (hP m).mp hm
      exact ⟨hlk, le_trans (csInf_le hbdd ⟨x, hx, rfl⟩) hΦx, hm⟩
    · rw [bisectionStep_of_neg hm]
      have hm_le : m ≤ sInf (Φ '' Ω) := by
        refine le_csInf (hΩ.image Φ) ?_
        rintro _ ⟨x, hx, rfl⟩
        by_contra hlt
        exact hm ((hP m).mpr ⟨x, hx, le_of_not_ge hlt⟩)
      exact ⟨hm_le, huk, hPuk⟩

/-- Suboptimality bound for the `k`-th bisection upper bound `u_k` relative to `sInf (Φ '' Ω)`. -/
theorem bisectionIter_suboptimality_le {E : Type*} {Ω : Set E} {Φ : E → ℝ} {P : ℝ → Prop}
    {l₀ u₀ : ℝ}
    (hΩ : Ω.Nonempty) (hbdd : BddBelow (Φ '' Ω))
    (hP : ∀ z, P z ↔ ∃ x ∈ Ω, Φ x ≤ z)
    (hl₀ : l₀ ≤ sInf (Φ '' Ω)) (hu₀ : P u₀) (k : ℕ) :
    (bisectionIter P l₀ u₀ k).2 - sInf (Φ '' Ω) ≤ (u₀ - l₀) / (2 : ℝ) ^ k := by
  have hbr := bisectionIter_brackets_sInf hΩ hbdd hP hl₀ hu₀ k
  have hw := bisectionIter_width P l₀ u₀ k
  linarith

/-- At every iteration `k`, there exists a feasible point `x ∈ Ω` achieving
`Φ x ≤ sInf (Φ '' Ω) + (u₀ - l₀) / 2 ^ k`. -/
theorem bisectionIter_exists_feasible_le {E : Type*} {Ω : Set E} {Φ : E → ℝ} {P : ℝ → Prop}
    {l₀ u₀ : ℝ}
    (hΩ : Ω.Nonempty) (hbdd : BddBelow (Φ '' Ω))
    (hP : ∀ z, P z ↔ ∃ x ∈ Ω, Φ x ≤ z)
    (hl₀ : l₀ ≤ sInf (Φ '' Ω)) (hu₀ : P u₀) (k : ℕ) :
    ∃ x ∈ Ω, Φ x ≤ (bisectionIter P l₀ u₀ k).2 ∧
      Φ x ≤ sInf (Φ '' Ω) + (u₀ - l₀) / (2 : ℝ) ^ k := by
  have hbr := bisectionIter_brackets_sInf hΩ hbdd hP hl₀ hu₀ k
  have hsub := bisectionIter_suboptimality_le hΩ hbdd hP hl₀ hu₀ k
  obtain ⟨x, hx, hΦx⟩ := (hP _).mp hbr.2.2
  exact ⟨x, hx, hΦx, by linarith⟩

/-- Explicit finite termination: whenever `u₀ - l₀ < ε * 2 ^ N`, the `N`-th bisection bracket has
strictly smaller width than `ε`. -/
theorem bisectionIter_width_lt_of_lt_mul_pow (P : ℝ → Prop) {l₀ u₀ ε : ℝ} {N : ℕ}
    (hbound : u₀ - l₀ < ε * (2 : ℝ) ^ N) :
    (bisectionIter P l₀ u₀ N).2 - (bisectionIter P l₀ u₀ N).1 < ε := by
  rw [bisectionIter_width, div_lt_iff₀ (by positivity)]
  exact hbound

/-- Finite termination of bisection: for any tolerance `ε > 0`, there exists `N : ℕ` such that
`u_N - l_N < ε` (and therefore `u_N - sInf (Φ '' Ω) < ε` whenever the bracket invariant holds). -/
theorem exists_bisectionIter_width_lt (P : ℝ → Prop) (l₀ u₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (bisectionIter P l₀ u₀ N).2 - (bisectionIter P l₀ u₀ N).1 < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((u₀ - l₀) / ε)
  refine ⟨N, bisectionIter_width_lt_of_lt_mul_pow P ?_⟩
  have hpow : (N : ℝ) < (2 : ℝ) ^ N := by
    exact_mod_cast Nat.lt_two_pow_self (n := N)
  have hdiv : (u₀ - l₀) / ε < (2 : ℝ) ^ N := lt_trans hN hpow
  rwa [div_lt_iff₀ hε, mul_comm] at hdiv

end Bisection

end PaperLib.Optimization
