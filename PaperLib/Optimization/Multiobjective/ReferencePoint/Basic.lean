/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reference Point Goal Programming and Signed Achievement Scalarization

This module develops Wierzbicki–Ogryczak signed achievement scalarization, augmented reference
point goal programming (`rgpObj`), exact linear epigraph reformulation, and Pareto / proper
efficiency characterizations over a decision space `U`, feasible set `S : Set U`, finite nonempty
criterion index type `ι`, objective map `J : U → ι → ℝ`, weights `w : ι → ℝ`, and reference
point `g : ι → ℝ`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

- **Signed achievement and RGP scalarizations**: `achievementObj` and `rgpObj` over `[Fintype ι]`
  `[Nonempty ι]`, supremum attainment, self-vanishing, scaling invariance, comparison with
  `Multiobjective.chebyshevObj`, and unconditional monotonicity for arbitrary `g : ι → ℝ`.
- **Efficiency and Ogryczak's proper efficiency theorem**: weak and unique-minimizer efficiency
  of `achievementObj` minimizers, weak efficiency of `rgpObj` minimizers, and unconditional
  Geoffrion and Benson proper efficiency of feasible `rgpObj` minimizers (`∀ i, 0 < w i`, `0 < ε`).
- **Non-convex completeness**: weak efficiency via `achievementObj w (J uStar) J` and
  `rgpObj` reciprocal weights, and Geoffrion/Benson proper efficiency via `rgpObj w (J uStar) ε J`.
- **RGP epigraph LP reformulation**: `IsRgpEpigraphFeasible` and `rgpEpigraphObj`, canonical lift,
  lower bound, exact minimizer equivalence, and Pareto / proper efficiency of epigraph minimizers.
- **Separation and sharpness witnesses**: attainable-goal separation (`chebyshevObj` vs `rgpObj`),
  `ε = 0` and zero-weight sharpness, non-convex capture, and nontrivial witnesses.

## Main definitions

* `Multiobjective.achievementObj`: signed Wierzbicki–Ogryczak achievement scalarization
  `max_{i ∈ ι} w i * (J u i - g i)`.
* `Multiobjective.rgpObj`: augmented reference point goal programming scalarization
  `achievementObj w g J u + ε * ∑ i, w i * (J u i - g i)`.
* `Multiobjective.IsRgpEpigraphFeasible`, `Multiobjective.rgpEpigraphObj`: linear-programming
  epigraph feasibility predicate and objective for reference point goal programming.

## Main results

* `Multiobjective.achievementObj_le_chebyshevObj`, `Multiobjective.achievementObj_mono`,
  `Multiobjective.rgpObj_mono`, `Multiobjective.rgpObj_lt_of_stronglyDominates`,
  `Multiobjective.rgpObj_lt_of_lt`: Chebyshev comparison and unconditional dominance monotonicity.
* `Multiobjective.isWeaklyEfficient_of_isMinOn_achievementObj`,
  `Multiobjective.isEfficient_of_unique_isMinOn_achievementObj`,
  `Multiobjective.isWeaklyEfficient_of_isMinOn_rgpObj`,
  `Multiobjective.isEfficient_of_isMinOn_rgpObj`,
  `Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_rgpObj`,
  `Multiobjective.isBensonProperlyEfficient_of_isMinOn_rgpObj`: weak, strict, Geoffrion, and
  Benson proper efficiency of signed achievement and RGP minimizers.
* `Multiobjective.isWeaklyEfficient_iff_isMinOn_achievementObj_self`,
  `Multiobjective.isMinOn_achievementObj_inv_sub_of_isWeaklyEfficient`,
  `Multiobjective.isGeoffrionProperlyEfficient_iff_exists_eps_pos_isMinOn_rgpObj_self`,
  `Multiobjective.isBensonProperlyEfficient_iff_exists_eps_pos_isMinOn_rgpObj_self`:
  unconditional non-convex completeness characterizations.
* `Multiobjective.rgpObj_le_rgpEpigraphObj`,
  `Multiobjective.isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff`,
  `Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_rgpEpigraph`,
  `Multiobjective.isBensonProperlyEfficient_of_isMinOn_rgpEpigraph`: exact RGP epigraph LP
  minimizer equivalence and efficiency transfer.

## References

* A. P. Wierzbicki, *The use of reference objectives in multiobjective optimization*, in
  *Multiple Criteria Decision Making Theory and Application*, Springer, Berlin, 1980.
* W. Ogryczak, *A goal programming model of the reference point method*, Ann. Oper. Res. **51**
  (1994), 33–44.
* K. Miettinen, *Nonlinear Multiobjective Optimization*, Kluwer Academic Publishers, 1999.
* M. Ehrgott, *Multicriteria Optimization*, 2nd ed., Springer, Berlin, 2005.
* Babooshka Shavazipour, Theodor J.Stewart, *A novel multi-stage multi-scenario multi-objective
  optimisation framework for adaptive robust decision-making under deep uncertainty*,
  arXiv:2312.11745 (2023) (source licensed under CC BY 4.0).

## Tags

multiobjective optimization, reference point method, achievement scalarization, goal programming,
Ogryczak proper efficiency, epigraph reformulation
-/

public section

namespace Multiobjective

/-! ### Signed achievement and reference point goal programming objectives -/

section Definitions

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- Signed Wierzbicki–Ogryczak achievement scalarization `max_{i ∈ ι} w i * (J u i - g i)`
relative to weights `w` and reference point `g`. -/
@[expose] noncomputable def achievementObj (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (J u i - g i)

theorem achievementObj_def (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) : achievementObj w g J u =
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (J u i - g i) := rfl

@[simp, grind =] theorem achievementObj_apply (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    achievementObj w g J u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (J u i - g i) := rfl

/-- Every weighted signed deviation `w i * (J u i - g i)` is bounded above by `achievementObj`. -/
theorem le_achievementObj (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) (i : ι) :
    w i * (J u i - g i) ≤ achievementObj w g J u :=
  Finset.le_sup' (fun j ↦ w j * (J u j - g j)) (Finset.mem_univ i)

/-- Upper-bound characterization of `achievementObj w g J u ≤ c`. -/
theorem achievementObj_le_iff {w g : ι → ℝ} {J : U → ι → ℝ} {u : U} {c : ℝ} :
    achievementObj w g J u ≤ c ↔ ∀ i, w i * (J u i - g i) ≤ c := by
  simp only [achievementObj_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Strict upper-bound characterization of `achievementObj w g J u < c`. -/
theorem achievementObj_lt_iff {w g : ι → ℝ} {J : U → ι → ℝ} {u : U} {c : ℝ} :
    achievementObj w g J u < c ↔ ∀ i, w i * (J u i - g i) < c := by
  simp only [achievementObj_apply, Finset.sup'_lt_iff, Finset.mem_univ, forall_const]

/-- Attainment of `achievementObj w g J u` at some criterion index `i : ι`. -/
theorem exists_eq_achievementObj (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    ∃ i, w i * (J u i - g i) = achievementObj w g J u := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ w j * (J u j - g j))
  exact ⟨i, hi.symm⟩

/-- Two-criterion expansion of `achievementObj` on `Fin 2`. -/
theorem achievementObj_fin_two (w g : Fin 2 → ℝ) (J : U → Fin 2 → ℝ) (u : U) :
    achievementObj w g J u = max (w 0 * (J u 0 - g 0)) (w 1 * (J u 1 - g 1)) := by
  refine le_antisymm ?_ (max_le (le_achievementObj w g J u 0) (le_achievementObj w g J u 1))
  rw [achievementObj_le_iff]; intro i
  fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- Augmented reference point goal programming (RGP) scalarization
`max_{i ∈ ι} w i * (J u i - g i) + ε * ∑ i, w i * (J u i - g i)`. -/
@[expose] noncomputable def rgpObj (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (u : U) : ℝ :=
  achievementObj w g J u + ε * ∑ i, w i * (J u i - g i)

theorem rgpObj_def (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (u : U) :
    rgpObj w g ε J u = achievementObj w g J u + ε * ∑ i, w i * (J u i - g i) := rfl

@[simp, grind =] theorem rgpObj_apply (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (u : U) :
    rgpObj w g ε J u = achievementObj w g J u + ε * ∑ i, w i * (J u i - g i) := rfl

/-- At augmentation parameter `ε = 0`, `rgpObj` reduces to `achievementObj`. -/
theorem rgpObj_zero_eps (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    rgpObj w g 0 J u = achievementObj w g J u := by
  simp only [rgpObj_apply, zero_mul, add_zero]

/-- Bridge expressing `rgpObj w g ε J u` via `weightedObj w (fun x i ↦ J x i - g i) u`. -/
theorem rgpObj_eq_achievementObj_add_eps_weightedObj_sub (w g : ι → ℝ) (ε : ℝ)
    (J : U → ι → ℝ) (u : U) :
    rgpObj w g ε J u = achievementObj w g J u + ε * weightedObj w (fun x i ↦ J x i - g i) u := by
  rw [rgpObj_def, weightedObj_apply]

/-- Two-criterion expansion of `rgpObj` on `Fin 2`. -/
theorem rgpObj_fin_two (w g : Fin 2 → ℝ) (ε : ℝ) (J : U → Fin 2 → ℝ) (u : U) :
    rgpObj w g ε J u = max (w 0 * (J u 0 - g 0)) (w 1 * (J u 1 - g 1)) +
      ε * (w 0 * (J u 0 - g 0) + w 1 * (J u 1 - g 1)) := by
  rw [rgpObj_def, achievementObj_fin_two, Fin.sum_univ_two]

end Definitions

/-! ### Scaling, Chebyshev comparison, and unconditional monotonicity -/

section AlgebraAndMonotonicity

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- At the reference point `g = J u`, `achievementObj w (J u) J u = 0` for arbitrary `w`. -/
theorem achievementObj_self (w : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    achievementObj w (J u) J u = 0 := by
  simp only [achievementObj_apply, sub_self, mul_zero, Finset.sup'_const]

/-- At the reference point `g = J u`, `rgpObj w (J u) ε J u = 0` for arbitrary `w` and `ε`. -/
theorem rgpObj_self (w : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (u : U) :
    rgpObj w (J u) ε J u = 0 := by
  simp only [rgpObj_apply, achievementObj_self, sub_self, mul_zero, Finset.sum_const_zero,
    add_zero]

/-- Nonnegative scalar homogeneity (`0 ≤ c`) of `achievementObj` in the weights. -/
theorem achievementObj_smul_left {c : ℝ} (hc : 0 ≤ c) (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    achievementObj (fun i ↦ c * w i) g J u = c * achievementObj w g J u := by
  refine le_antisymm ?_ ?_
  · rw [achievementObj_le_iff]; refine fun i ↦ ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_achievementObj w g J u i) hc
  · obtain ⟨i, hi⟩ := exists_eq_achievementObj w g J u
    rw [← hi, ← mul_assoc]; exact le_achievementObj (fun j ↦ c * w j) g J u i

/-- Nonnegative scalar homogeneity (`0 ≤ c`) of `rgpObj` in the weights. -/
theorem rgpObj_smul_left {c : ℝ} (hc : 0 ≤ c) (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (u : U) :
    rgpObj (fun i ↦ c * w i) g ε J u = c * rgpObj w g ε J u := by
  rw [rgpObj_def, rgpObj_def, achievementObj_smul_left hc]
  have hsum : ∑ i, c * w i * (J u i - g i) = c * ∑ i, w i * (J u i - g i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

/-- Positive weight-scaling invariance (`0 < c`) of `IsMinOn (achievementObj w g J)`. -/
theorem isMinOn_achievementObj_smul_left_iff {S : Set U} {w g : ι → ℝ} {J : U → ι → ℝ}
    {uStar : U} {c : ℝ} (hc : 0 < c) :
    IsMinOn (achievementObj (fun i ↦ c * w i) g J) S uStar ↔
      IsMinOn (achievementObj w g J) S uStar := by
  simp only [isMinOn_iff, achievementObj_smul_left hc.le, mul_le_mul_iff_right₀ hc]

/-- Positive weight-scaling invariance (`0 < c`) of `IsMinOn (rgpObj w g ε J)`. -/
theorem isMinOn_rgpObj_smul_left_iff {S : Set U} {w g : ι → ℝ} {ε : ℝ} {J : U → ι → ℝ}
    {uStar : U} {c : ℝ} (hc : 0 < c) :
    IsMinOn (rgpObj (fun i ↦ c * w i) g ε J) S uStar ↔
      IsMinOn (rgpObj w g ε J) S uStar := by
  simp only [isMinOn_iff, rgpObj_smul_left hc.le, mul_le_mul_iff_right₀ hc]

/-- Under nonnegative weights (`∀ i, 0 ≤ w i`), `achievementObj w g J u ≤ chebyshevObj w g J u`. -/
theorem achievementObj_le_chebyshevObj {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (g : ι → ℝ)
    (J : U → ι → ℝ) (u : U) : achievementObj w g J u ≤ chebyshevObj w g J u := by
  rw [achievementObj_le_iff]
  exact fun i ↦ (mul_le_mul_of_nonneg_left (le_abs_self _) (hw i)).trans (le_chebyshevObj w g J u i)

/-- Whenever `∀ i, g i ≤ J u i`, `achievementObj w g J u` coincides with `chebyshevObj w g J u`. -/
theorem achievementObj_eq_chebyshevObj_of_le {w g : ι → ℝ} {J : U → ι → ℝ} {u : U}
    (hg : ∀ i, g i ≤ J u i) : achievementObj w g J u = chebyshevObj w g J u := by
  rw [achievementObj_def, chebyshevObj_eq_sup'_sub hg]

/-- Monotonicity of `achievementObj w g J` under `J u ≤ J v` when `∀ i, 0 ≤ w i`, for
arbitrary `g : ι → ℝ`. -/
theorem achievementObj_mono {w g : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {J : U → ι → ℝ} {u v : U}
    (huv : J u ≤ J v) : achievementObj w g J u ≤ achievementObj w g J v := by
  rw [achievementObj_le_iff]
  exact fun i ↦ (mul_le_mul_of_nonneg_left (sub_le_sub_right (huv i) _) (hw i)).trans
    (le_achievementObj w g J v i)

/-- Strict monotonicity of `achievementObj w g J` under `StronglyDominates (J u) (J v)` when
`∀ i, 0 < w i`, for arbitrary `g : ι → ℝ`. -/
theorem achievementObj_lt_of_stronglyDominates {w g : ι → ℝ} (hw : ∀ i, 0 < w i)
    {J : U → ι → ℝ} {u v : U} (huv : StronglyDominates (J u) (J v)) :
    achievementObj w g J u < achievementObj w g J v := by
  rw [achievementObj_lt_iff]
  exact fun i ↦ (mul_lt_mul_of_pos_left (sub_lt_sub_right (huv i) _) (hw i)).trans_le
    (le_achievementObj w g J v i)

/-- Monotonicity of `rgpObj w g ε J` under `J u ≤ J v` when `∀ i, 0 ≤ w i` and `0 ≤ ε`, for
arbitrary `g : ι → ℝ`. -/
theorem rgpObj_mono {w g : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i) (hε : 0 ≤ ε)
    {J : U → ι → ℝ} {u v : U} (huv : J u ≤ J v) : rgpObj w g ε J u ≤ rgpObj w g ε J v := by
  rw [rgpObj_eq_achievementObj_add_eps_weightedObj_sub,
    rgpObj_eq_achievementObj_add_eps_weightedObj_sub]
  exact add_le_add (achievementObj_mono hw huv)
    (mul_le_mul_of_nonneg_left (weightedObj_mono hw (fun i ↦ sub_le_sub_right (huv i) _)) hε)

/-- Strict monotonicity of `rgpObj w g ε J` under `StronglyDominates (J u) (J v)` when
`∀ i, 0 ≤ w i`, `∃ i₀, 0 < w i₀`, and `0 < ε`, for arbitrary `g : ι → ℝ`. -/
theorem rgpObj_lt_of_stronglyDominates {w g : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) (hε : 0 < ε) {J : U → ι → ℝ} {u v : U}
    (huv : StronglyDominates (J u) (J v)) : rgpObj w g ε J u < rgpObj w g ε J v := by
  rw [rgpObj_eq_achievementObj_add_eps_weightedObj_sub,
    rgpObj_eq_achievementObj_add_eps_weightedObj_sub]
  exact add_lt_add_of_le_of_lt (achievementObj_mono hw huv.le) (mul_lt_mul_of_pos_left
    (weightedObj_lt_of_stronglyDominates hw hw_pos (fun i ↦ sub_lt_sub_right (huv i) _)) hε)

/-- Strict monotonicity of `rgpObj w g ε J` under `StronglyDominates (J u) (J v)` when
`∀ i, 0 < w i` and `0 ≤ ε`, for arbitrary `g : ι → ℝ`. -/
theorem rgpObj_lt_of_stronglyDominates_of_pos_weights {w g : ι → ℝ} {ε : ℝ}
    (hw : ∀ i, 0 < w i) (hε : 0 ≤ ε) {J : U → ι → ℝ} {u v : U}
    (huv : StronglyDominates (J u) (J v)) : rgpObj w g ε J u < rgpObj w g ε J v := by
  rw [rgpObj_eq_achievementObj_add_eps_weightedObj_sub,
    rgpObj_eq_achievementObj_add_eps_weightedObj_sub]
  exact add_lt_add_of_lt_of_le (achievementObj_lt_of_stronglyDominates hw huv)
    (mul_le_mul_of_nonneg_left
      (weightedObj_mono (fun i ↦ (hw i).le) (fun i ↦ sub_le_sub_right (huv i).le _)) hε)

/-- Strict monotonicity of `rgpObj w g ε J` under `J u < J v` when `∀ i, 0 < w i` and `0 < ε`,
for arbitrary `g : ι → ℝ`. -/
theorem rgpObj_lt_of_lt {w g : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    {J : U → ι → ℝ} {u v : U} (huv : J u < J v) : rgpObj w g ε J u < rgpObj w g ε J v := by
  rw [rgpObj_eq_achievementObj_add_eps_weightedObj_sub,
    rgpObj_eq_achievementObj_add_eps_weightedObj_sub]
  obtain ⟨hle, i₀, hlt⟩ := Pi.lt_def.mp huv
  have hsub_lt : (fun i ↦ J u i - g i) < (fun i ↦ J v i - g i) :=
    Pi.lt_def.mpr ⟨fun i ↦ sub_le_sub_right (hle i) _, i₀, sub_lt_sub_right hlt _⟩
  exact add_lt_add_of_le_of_lt (achievementObj_mono (fun i ↦ (hw i).le) hle)
    (mul_lt_mul_of_pos_left (weightedObj_strictMono_of_pos hw hsub_lt) hε)

end AlgebraAndMonotonicity

/-! ### Pareto and Ogryczak proper efficiency of RGP minimizers -/

section EfficiencyAndOgryczak

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- Feasible minimizers of `achievementObj w g J` for strictly positive weights (`∀ i, 0 < w i`)
and arbitrary `g : ι → ℝ` are weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_isMinOn_achievementObj {S : Set U} {w g : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i)
    (hmin : IsMinOn (achievementObj w g J) S uStar) : IsWeaklyEfficient S J uStar :=
  ⟨huStar, fun _ hu hdom ↦ not_lt_of_ge (hmin hu) (achievementObj_lt_of_stronglyDominates hw hdom)⟩

/-- Objective-unique minimizer Pareto efficiency for `achievementObj w g J` under nonnegative
weights (`∀ i, 0 ≤ w i`) and arbitrary `g : ι → ℝ`. -/
theorem isEfficient_of_isMinOn_achievementObj_of_obj_eq {S : Set U} {w g : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hmin : IsMinOn (achievementObj w g J) S uStar)
    (huniq : ∀ u ∈ S, achievementObj w g J u = achievementObj w g J uStar → J u = J uStar) :
    IsEfficient S J uStar := isEfficient_iff.mpr ⟨huStar, fun u hu hlt ↦
  lt_irrefl (J uStar) (huniq u hu (le_antisymm (achievementObj_mono hw hlt.le) (hmin hu)) ▸ hlt)⟩

/-- Unique-minimizer Pareto efficiency for `achievementObj w g J` under nonnegative weights
(`∀ i, 0 ≤ w i`) and arbitrary `g : ι → ℝ`. -/
theorem isEfficient_of_unique_isMinOn_achievementObj {S : Set U} {w g : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hmin : IsMinOn (achievementObj w g J) S uStar)
    (huniq : ∀ u ∈ S, IsMinOn (achievementObj w g J) S u → u = uStar) :
    IsEfficient S J uStar :=
  isEfficient_of_isMinOn_achievementObj_of_obj_eq huStar hw hmin fun u hu heq ↦ by
    rw [huniq u hu fun v hv ↦ heq ▸ hmin hv]

/-- Feasible minimizers of `rgpObj w g ε J` under nonnegative nonzero weights (`∀ i, 0 ≤ w i`,
`∃ i₀, 0 < w i₀`) and `0 < ε` are weakly Pareto efficient for arbitrary `g : ι → ℝ`. -/
theorem isWeaklyEfficient_of_isMinOn_rgpObj {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) (hε : 0 < ε) (hmin : IsMinOn (rgpObj w g ε J) S uStar) :
    IsWeaklyEfficient S J uStar :=
  ⟨huStar, fun _ hu hdom ↦
    not_lt_of_ge (hmin hu) (rgpObj_lt_of_stronglyDominates hw hw_pos hε hdom)⟩

/-- Feasible minimizers of `rgpObj w g ε J` under strictly positive weights (`∀ i, 0 < w i`) and
`0 ≤ ε` are weakly Pareto efficient for arbitrary `g : ι → ℝ`. -/
theorem isWeaklyEfficient_of_isMinOn_rgpObj_of_pos_weights {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hε : 0 ≤ ε)
    (hmin : IsMinOn (rgpObj w g ε J) S uStar) : IsWeaklyEfficient S J uStar :=
  ⟨huStar, fun _ hu hdom ↦
    not_lt_of_ge (hmin hu) (rgpObj_lt_of_stronglyDominates_of_pos_weights hw hε hdom)⟩

/-- Feasible minimizers of `rgpObj w g ε J` under strictly positive weights (`∀ i, 0 < w i`) and
`0 < ε` are Pareto efficient for arbitrary `g : ι → ℝ`. -/
theorem isEfficient_of_isMinOn_rgpObj {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    (hmin : IsMinOn (rgpObj w g ε J) S uStar) : IsEfficient S J uStar :=
  isEfficient_iff.mpr ⟨huStar, fun _ hu hlt ↦ not_lt_of_ge (hmin hu) (rgpObj_lt_of_lt hw hε hlt)⟩

/-- Unique-minimizer Pareto efficiency for `rgpObj w g ε J` under nonnegative weights
(`∀ i, 0 ≤ w i`) and `0 ≤ ε` for arbitrary `g : ι → ℝ`. -/
theorem isEfficient_of_unique_isMinOn_rgpObj {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i) (hε : 0 ≤ ε)
    (hmin : IsMinOn (rgpObj w g ε J) S uStar)
    (huniq : ∀ u ∈ S, IsMinOn (rgpObj w g ε J) S u → u = uStar) : IsEfficient S J uStar := by
  refine isEfficient_iff.mpr ⟨huStar, fun u hu hlt ↦ ?_⟩
  have heq : rgpObj w g ε J u = rgpObj w g ε J uStar :=
    le_antisymm (rgpObj_mono hw hε hlt.le) (hmin hu)
  exact lt_irrefl (J uStar) ((huniq u hu fun v hv ↦ heq ▸ hmin hv) ▸ hlt)

/-- **Ogryczak (1994) proper efficiency theorem**: any feasible minimizer of `rgpObj w g ε J` with
strictly positive weights (`∀ i, 0 < w i`) and augmentation parameter `0 < ε` is Geoffrion
properly efficient on `S` for `J`, unconditionally in `g : ι → ℝ` and without convexity. -/
theorem isGeoffrionProperlyEfficient_of_isMinOn_rgpObj {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    (hmin : IsMinOn (rgpObj w g ε J) S uStar) : IsGeoffrionProperlyEfficient S J uStar := by
  classical
  -- Step 1: Pareto efficiency and positive trade-off constant `M`.
  refine isGeoffrionProperlyEfficient_iff.mpr
    ⟨isEfficient_of_isMinOn_rgpObj huStar hw hε hmin, ?_⟩
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hw r
  have hwMin_le : ∀ r, wMin ≤ w r := fun r ↦ Finset.inf'_le w (Finset.mem_univ r)
  have hW_pos : 0 < ∑ r, w r := Finset.sum_pos (fun r _ ↦ hw r) Finset.univ_nonempty
  refine ⟨((1 + ε) * ∑ r, w r) / (ε * wMin), by positivity, fun u hu i hi ↦ ?_⟩
  -- Step 2: Bound the achievement difference by the compensating index set `P`.
  let P : Finset ι := Finset.univ.filter fun r ↦ J uStar r < J u r
  have hP_nn : ∀ r ∈ P, 0 ≤ w r * (J u r - J uStar r) := fun r hr ↦
    mul_nonneg (hw r).le (sub_nonneg.mpr ((Finset.mem_filter.mp hr).2.le))
  have hach_bound :
      achievementObj w g J u - achievementObj w g J uStar ≤ ∑ r ∈ P, w r * (J u r - J uStar r) := by
    obtain ⟨k, _⟩ := exists_eq_achievementObj w g J u
    refine (show achievementObj w g J u - achievementObj w g J uStar ≤
        w k * (J u k - J uStar k) by linarith [le_achievementObj w g J uStar k]).trans ?_
    by_cases hkP : k ∈ P
    · exact Finset.single_le_sum hP_nn hkP
    · exact (mul_nonpos_of_nonneg_of_nonpos (hw k).le
        (sub_nonpos.mpr (not_lt.mp fun hk ↦
          hkP (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)))).trans
        (Finset.sum_nonneg hP_nn)
  -- Step 3: Expand `rgpObj uStar ≤ rgpObj u` and isolate `P` vs `Pᶜ`.
  have hdiff_rgp : 0 ≤ (achievementObj w g J u - achievementObj w g J uStar) +
      ε * ∑ r, w r * (J u r - J uStar r) := by
    have hle := isMinOn_iff.mp hmin u hu; rw [rgpObj_def, rgpObj_def] at hle
    have hsum_sub : ∑ r, w r * (J u r - J uStar r) =
        ∑ r, w r * (J u r - g r) - ∑ r, w r * (J uStar r - g r) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_sub, mul_sub]; linarith
  have hPc_le : ∑ r ∈ Pᶜ, w r * (J u r - J uStar r) ≤ w i * (J u i - J uStar i) := by
    have hneg : -(w i * (J u i - J uStar i)) ≤ ∑ r ∈ Pᶜ, -(w r * (J u r - J uStar r)) := by
      refine Finset.single_le_sum (f := fun r ↦ -(w r * (J u r - J uStar r))) (fun r hr ↦ ?_)
        (Finset.mem_compl.mpr fun hmem ↦ hi.not_gt (Finset.mem_filter.mp hmem).2)
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw r).le
        (sub_nonpos.mpr (not_lt.mp fun hlt ↦
          Finset.mem_compl.mp hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩))))
    rw [Finset.sum_neg_distrib] at hneg; linarith
  have hP_ge : ε * (w i * (J uStar i - J u i)) ≤ (1 + ε) * ∑ r ∈ P, w r * (J u r - J uStar r) := by
    have hsplit := Finset.sum_add_sum_compl P (fun r ↦ w r * (J u r - J uStar r))
    have hmul_Pc := mul_le_mul_of_nonneg_left hPc_le hε.le
    rw [← hsplit, mul_add] at hdiff_rgp; linarith
  -- Step 4: Pick `j ∈ P` maximizing `J u r - J uStar r` and conclude the trade-off bound.
  have hP_pos : 0 < ∑ r ∈ P, w r * (J u r - J uStar r) := by
    have hpos_lhs := mul_pos hε (mul_pos (hw i) (sub_pos.mpr hi)); nlinarith
  have hP_ne : P.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hP_pos; exact lt_irrefl 0 hP_pos
  obtain ⟨j, hjP, hjmax⟩ := Finset.exists_max_image P (fun r ↦ J u r - J uStar r) hP_ne
  have hj_lt : J uStar j < J u j := (Finset.mem_filter.mp hjP).2
  refine ⟨j, hj_lt, ?_⟩
  have hP_le : ∑ r ∈ P, w r * (J u r - J uStar r) ≤ (∑ r, w r) * (J u j - J uStar j) :=
    (Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hjmax r hr) (hw r).le).trans
      ((Finset.sum_mul ..).symm.le.trans (mul_le_mul_of_nonneg_right
        (Finset.sum_le_univ_sum_of_nonneg fun r ↦ (hw r).le) (sub_pos.mpr hj_lt).le))
  have h1 : ε * wMin * (J uStar i - J u i) ≤ ε * (w i * (J uStar i - J u i)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hwMin_le i) (sub_pos.mpr hi).le)
      hε.le
  have h2 := mul_le_mul_of_nonneg_left hP_le (by positivity : 0 ≤ 1 + ε)
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hε hwMin_pos)]; linarith

/-- **Ogryczak (1994) Benson proper efficiency theorem**: any feasible minimizer of
`rgpObj w g ε J` with strictly positive weights (`∀ i, 0 < w i`) and `0 < ε` is Benson properly
efficient on `S` for `J`, unconditionally in `g : ι → ℝ` and without convexity. -/
theorem isBensonProperlyEfficient_of_isMinOn_rgpObj {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    (hmin : IsMinOn (rgpObj w g ε J) S uStar) : IsBensonProperlyEfficient S J uStar :=
  isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient.mp
    (isGeoffrionProperlyEfficient_of_isMinOn_rgpObj huStar hw hε hmin)

end EfficiencyAndOgryczak

/-! ### Non-convex completeness of signed achievement and RGP scalarization -/

section Completeness

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- Any weakly Pareto-efficient decision `uStar` minimizes `achievementObj w (J uStar) J` on `S`
for every nonnegative weight vector `w` (`∀ i, 0 ≤ w i`), without convexity. -/
theorem isMinOn_achievementObj_self_of_isWeaklyEfficient {S : Set U} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {J : U → ι → ℝ} {uStar : U} (hW : IsWeaklyEfficient S J uStar) :
    IsMinOn (achievementObj w (J uStar) J) S uStar := by
  intro u hu; rw [achievementObj_self]
  obtain ⟨i₀, hi₀⟩ := (isWeaklyEfficient_iff_exists_le.mp hW).2 u hu
  exact (mul_nonneg (hw i₀) (sub_nonneg.mpr hi₀)).trans (le_achievementObj w (J uStar) J u i₀)

/-- Exact non-convex characterization of weak Pareto efficiency via the self-referenced
achievement objective `achievementObj w (J uStar) J` for any fixed positive weight vector `w`. -/
theorem isWeaklyEfficient_iff_isMinOn_achievementObj_self {S : Set U} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {J : U → ι → ℝ} {uStar : U} :
    IsWeaklyEfficient S J uStar ↔
      uStar ∈ S ∧ IsMinOn (achievementObj w (J uStar) J) S uStar :=
  ⟨fun hW ↦ ⟨hW.mem, isMinOn_achievementObj_self_of_isWeaklyEfficient (fun i ↦ (hw i).le) hW⟩,
    fun ⟨huStar, hmin⟩ ↦ isWeaklyEfficient_of_isMinOn_achievementObj huStar hw hmin⟩

private lemma achievementObj_inv_sub_self {g : ι → ℝ} {J : U → ι → ℝ} {uStar : U}
    (hg : ∀ i, g i < J uStar i) :
    achievementObj (fun i ↦ (J uStar i - g i)⁻¹) g J uStar = 1 := by
  refine le_antisymm ?_ ?_
  · rw [achievementObj_le_iff]
    exact fun i ↦ by rw [inv_mul_cancel₀ (sub_pos.mpr (hg i)).ne']
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    calc (1 : ℝ) = (J uStar i₀ - g i₀)⁻¹ * (J uStar i₀ - g i₀) :=
          (inv_mul_cancel₀ (sub_pos.mpr (hg i₀)).ne').symm
      _ ≤ achievementObj (fun i ↦ (J uStar i - g i)⁻¹) g J uStar :=
          le_achievementObj (fun i ↦ (J uStar i - g i)⁻¹) g J uStar i₀

/-- For any reference point `g` strictly below `J uStar` (`∀ i, g i < J uStar i`, with no
requirement at other feasible points), every weakly Pareto-efficient decision minimizes
`achievementObj (fun i ↦ (J uStar i - g i)⁻¹) g J` on `S`. -/
theorem isMinOn_achievementObj_inv_sub_of_isWeaklyEfficient {S : Set U} {g : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (hW : IsWeaklyEfficient S J uStar)
    (hg : ∀ i, g i < J uStar i) :
    IsMinOn (achievementObj (fun i ↦ (J uStar i - g i)⁻¹) g J) S uStar := by
  intro u hu; rw [achievementObj_inv_sub_self hg]
  obtain ⟨i₀, hi₀⟩ := (isWeaklyEfficient_iff_exists_le.mp hW).2 u hu
  have hpos : 0 < J uStar i₀ - g i₀ := sub_pos.mpr (hg i₀)
  calc (1 : ℝ) = (J uStar i₀ - g i₀)⁻¹ * (J uStar i₀ - g i₀) := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ (J uStar i₀ - g i₀)⁻¹ * (J u i₀ - g i₀) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hi₀ _) (inv_nonneg.mpr hpos.le)
    _ ≤ achievementObj (fun i ↦ (J uStar i - g i)⁻¹) g J u :=
        le_achievementObj (fun i ↦ (J uStar i - g i)⁻¹) g J u i₀

/-- **Non-convex completeness for Geoffrion proper efficiency**: for any strictly positive weight
vector `w` (`∀ i, 0 < w i`), every Geoffrion properly efficient decision `uStar` minimizes
`rgpObj w (J uStar) ε J` on `S` for some sufficiently small `ε > 0`, with no convexity. -/
theorem exists_eps_pos_isMinOn_rgpObj_self_of_isGeoffrionProperlyEfficient {S : Set U}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {J : U → ι → ℝ} {uStar : U}
    (hG : IsGeoffrionProperlyEfficient S J uStar) :
    ∃ ε > 0, IsMinOn (rgpObj w (J uStar) ε J) S uStar := by
  classical
  -- Step 1: Extract the Geoffrion trade-off bound `M > 0` and set `ε := wMin / (W * M) > 0`.
  obtain ⟨_, M, hM, hbound⟩ := isGeoffrionProperlyEfficient_iff.mp hG
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hw r
  have hwMin_le : ∀ r, wMin ≤ w r := fun r ↦ Finset.inf'_le w (Finset.mem_univ r)
  have hW_pos : 0 < ∑ r, w r := Finset.sum_pos (fun r _ ↦ hw r) Finset.univ_nonempty
  let ε : ℝ := wMin / ((∑ r, w r) * M)
  have hε_pos : 0 < ε := div_pos hwMin_pos (mul_pos hW_pos hM)
  refine ⟨ε, hε_pos, isMinOn_iff.mpr fun u hu ↦ ?_⟩
  rw [rgpObj_self]
  -- Step 2: Split on whether `u` strictly improves some index `D := {i | J u i < J uStar i}`.
  let D : Finset ι := Finset.univ.filter fun i ↦ J u i < J uStar i
  by_cases hD : D.Nonempty
  · have hsum_Dc_nn : 0 ≤ ∑ r ∈ Dᶜ, w r * (J u r - J uStar r) := Finset.sum_nonneg fun r hr ↦
      mul_nonneg (hw r).le (sub_nonneg.mpr (not_lt.mp fun hlt ↦
        Finset.mem_compl.mp hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)))
    have hex_j : ∀ i ∈ D, ∃ j, J uStar j < J u j ∧ J uStar i - J u i ≤ M * (J u j - J uStar j) :=
      fun i hi ↦ hbound u hu i (Finset.mem_filter.mp hi).2
    have hach_nn : 0 ≤ achievementObj w (J uStar) J u := by
      obtain ⟨i₀, hi₀⟩ := hD; obtain ⟨j₀, hj₀_lt, _⟩ := hex_j i₀ hi₀
      exact (mul_pos (hw j₀) (sub_pos.mpr hj₀_lt)).le.trans (le_achievementObj w (J uStar) J u j₀)
    -- Step 3: Bound the shortfall sum on `D` by `((∑ r, w r) * M / wMin) * achievementObj`.
    have hD_le : ∑ i ∈ D, w i * (J uStar i - J u i) ≤
        ((∑ r, w r) * M / wMin) * achievementObj w (J uStar) J u := by
      have hterm_le : ∀ i ∈ D,
          wMin * (J uStar i - J u i) ≤ M * achievementObj w (J uStar) J u := fun i hi ↦ by
        obtain ⟨j, hj_lt, hratio⟩ := hex_j i hi
        have hwj : wMin * (J u j - J uStar j) ≤ achievementObj w (J uStar) J u :=
          (mul_le_mul_of_nonneg_right (hwMin_le j) (sub_pos.mpr hj_lt).le).trans
            (le_achievementObj w (J uStar) J u j)
        calc wMin * (J uStar i - J u i) ≤ wMin * (M * (J u j - J uStar j)) :=
              mul_le_mul_of_nonneg_left hratio hwMin_pos.le
          _ ≤ M * achievementObj w (J uStar) J u := by
              rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hwj hM.le
      calc ∑ i ∈ D, w i * (J uStar i - J u i)
          ≤ ∑ i ∈ D, w i * ((M / wMin) * achievementObj w (J uStar) J u) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (by rw [div_mul_eq_mul_div, le_div_iff₀ hwMin_pos, mul_comm]; exact hterm_le i hi)
              (hw i).le
        _ ≤ (∑ r, w r) * ((M / wMin) * achievementObj w (J uStar) J u) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Finset.sum_le_univ_sum_of_nonneg fun r ↦ (hw r).le) (by positivity)
        _ = ((∑ r, w r) * M / wMin) * achievementObj w (J uStar) J u := by ring
    have hsplit := Finset.sum_add_sum_compl D (fun i ↦ w i * (J u i - J uStar i))
    have hD_neg : ∑ i ∈ D, w i * (J u i - J uStar i) = -∑ i ∈ D, w i * (J uStar i - J u i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have heps_mul : ε * ((∑ r, w r) * M / wMin) = 1 := by
      dsimp [ε]; field_simp [hwMin_pos.ne', hW_pos.ne', hM.ne']
    have hbound_eps : ε * ∑ i ∈ D, w i * (J uStar i - J u i) ≤ achievementObj w (J uStar) J u :=
      (mul_le_mul_of_nonneg_left hD_le hε_pos.le).trans_eq (by rw [← mul_assoc, heps_mul, one_mul])
    rw [rgpObj_def]; nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    have hle : ∀ i, J uStar i ≤ J u i := fun i ↦ by
      by_contra hlt
      have him : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hlt⟩
      rw [hD] at him; exact Finset.notMem_empty i him
    have hterm : ∀ i, 0 ≤ w i * (J u i - J uStar i) := fun i ↦
      mul_nonneg (hw i).le (sub_nonneg.mpr (hle i))
    obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [rgpObj_def]
    exact add_nonneg ((hterm i₀).trans (le_achievementObj w (J uStar) J u i₀))
      (mul_nonneg hε_pos.le (Finset.sum_nonneg fun i _ ↦ hterm i))

/-- **Exact non-convex characterization of Geoffrion proper efficiency via RGP**: for any strictly
positive weight vector `w` (`∀ i, 0 < w i`), `uStar` is Geoffrion properly efficient on `S` for `J`
if and only if `uStar ∈ S` and `uStar` minimizes `rgpObj w (J uStar) ε J` on `S` for some
`ε > 0`. -/
theorem isGeoffrionProperlyEfficient_iff_exists_eps_pos_isMinOn_rgpObj_self {S : Set U}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {J : U → ι → ℝ} {uStar : U} :
    IsGeoffrionProperlyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ ε > 0, IsMinOn (rgpObj w (J uStar) ε J) S uStar :=
  ⟨fun hG ↦ ⟨hG.mem, exists_eps_pos_isMinOn_rgpObj_self_of_isGeoffrionProperlyEfficient hw hG⟩,
    fun ⟨huStar, _, hε, hmin⟩ ↦ isGeoffrionProperlyEfficient_of_isMinOn_rgpObj huStar hw hε hmin⟩

/-- **Non-convex completeness for Benson proper efficiency**: for any strictly positive weight
vector `w` (`∀ i, 0 < w i`), every Benson properly efficient decision `uStar` minimizes
`rgpObj w (J uStar) ε J` on `S` for some `ε > 0`. -/
theorem exists_eps_pos_isMinOn_rgpObj_self_of_isBensonProperlyEfficient {S : Set U} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {J : U → ι → ℝ} {uStar : U} (hB : IsBensonProperlyEfficient S J uStar) :
    ∃ ε > 0, IsMinOn (rgpObj w (J uStar) ε J) S uStar :=
  exists_eps_pos_isMinOn_rgpObj_self_of_isGeoffrionProperlyEfficient hw
    (isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient.mpr hB)

/-- **Exact non-convex characterization of Benson proper efficiency via RGP**: for any strictly
positive weight vector `w` (`∀ i, 0 < w i`), `uStar` is Benson properly efficient on `S` for `J`
if and only if `uStar ∈ S` and `uStar` minimizes `rgpObj w (J uStar) ε J` on `S` for some
`ε > 0`. -/
theorem isBensonProperlyEfficient_iff_exists_eps_pos_isMinOn_rgpObj_self {S : Set U} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {J : U → ι → ℝ} {uStar : U} :
    IsBensonProperlyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ ε > 0, IsMinOn (rgpObj w (J uStar) ε J) S uStar := by
  rw [← isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient]
  exact isGeoffrionProperlyEfficient_iff_exists_eps_pos_isMinOn_rgpObj_self hw

/-- Reciprocal-weight RGP completeness for any reference point `g` strictly below `J uStar`
(`∀ i, g i < J uStar i`). -/
theorem exists_eps_pos_isMinOn_rgpObj_inv_sub_of_isGeoffrionProperlyEfficient {S : Set U}
    {g : ι → ℝ} {J : U → ι → ℝ} {uStar : U} (hG : IsGeoffrionProperlyEfficient S J uStar)
    (hg : ∀ i, g i < J uStar i) :
    ∃ ε > 0, IsMinOn (rgpObj (fun i ↦ (J uStar i - g i)⁻¹) g ε J) S uStar := by
  let w : ι → ℝ := fun i ↦ (J uStar i - g i)⁻¹
  obtain ⟨ε, hε, hmin⟩ := exists_eps_pos_isMinOn_rgpObj_self_of_isGeoffrionProperlyEfficient
    (fun i ↦ inv_pos.mpr (sub_pos.mpr (hg i))) hG
  have hshift : ∀ u, rgpObj w g ε J u = 1 + ε * (Fintype.card ι : ℝ) + rgpObj w (J uStar) ε J u :=
    fun u ↦ by
    have hterm : ∀ i, w i * (J u i - g i) = 1 + w i * (J u i - J uStar i) := fun i ↦ by
      calc w i * (J u i - g i) = w i * (J uStar i - g i) + w i * (J u i - J uStar i) := by ring
        _ = 1 + w i * (J u i - J uStar i) := by
          dsimp [w]; rw [inv_mul_cancel₀ (sub_pos.mpr (hg i)).ne']
    have hach : achievementObj w g J u = 1 + achievementObj w (J uStar) J u := by
      refine le_antisymm (achievementObj_le_iff.mpr fun i ↦ ?_) ?_
      · rw [hterm i]; exact add_le_add le_rfl (le_achievementObj w (J uStar) J u i)
      · obtain ⟨i, hi⟩ := exists_eq_achievementObj w (J uStar) J u
        rw [← hi, ← hterm i]; exact le_achievementObj w g J u i
    have hsum : ∑ i, w i * (J u i - g i) =
        (Fintype.card ι : ℝ) + ∑ i, w i * (J u i - J uStar i) := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
    rw [rgpObj_def, rgpObj_def, hach, hsum]; ring
  refine ⟨ε, hε, isMinOn_iff.mpr fun u hu ↦ ?_⟩
  rw [hshift uStar, hshift u]; exact add_le_add le_rfl (hmin hu)

end Completeness

/-! ### RGP epigraph linear-programming reformulation -/

section EpigraphDefs

variable {U ι : Type*}

/-- Epigraph feasibility predicate for the linearized reference point goal programming formulation:
`u ∈ S`, `J u i - δ i = g i` for every `i : ι`, and `w i * δ i - φ ≤ 0` for every `i : ι`. -/
@[expose] def IsRgpEpigraphFeasible (S : Set U) (w g : ι → ℝ) (J : U → ι → ℝ) (u : U)
    (δ : ι → ℝ) (φ : ℝ) : Prop :=
  u ∈ S ∧ (∀ i, J u i - δ i = g i) ∧ ∀ i, w i * δ i - φ ≤ 0

theorem isRgpEpigraphFeasible_def (S : Set U) (w g : ι → ℝ) (J : U → ι → ℝ) (u : U)
    (δ : ι → ℝ) (φ : ℝ) : IsRgpEpigraphFeasible S w g J u δ φ =
      (u ∈ S ∧ (∀ i, J u i - δ i = g i) ∧ ∀ i, w i * δ i - φ ≤ 0) := rfl

@[simp, grind =] theorem isRgpEpigraphFeasible_iff {S : Set U} {w g : ι → ℝ} {J : U → ι → ℝ}
    {u : U} {δ : ι → ℝ} {φ : ℝ} : IsRgpEpigraphFeasible S w g J u δ φ ↔
      u ∈ S ∧ (∀ i, J u i - δ i = g i) ∧ ∀ i, w i * δ i - φ ≤ 0 := Iff.rfl

/-- Decision-feasibility projection for `IsRgpEpigraphFeasible`. -/
theorem IsRgpEpigraphFeasible.mem {S : Set U} {w g : ι → ℝ} {J : U → ι → ℝ} {u : U}
    {δ : ι → ℝ} {φ : ℝ} (h : IsRgpEpigraphFeasible S w g J u δ φ) : u ∈ S := h.1

/-- Deviation-equality projection `δ i = J u i - g i` for `IsRgpEpigraphFeasible`. -/
theorem IsRgpEpigraphFeasible.delta_eq {S : Set U} {w g : ι → ℝ} {J : U → ι → ℝ} {u : U}
    {δ : ι → ℝ} {φ : ℝ} (h : IsRgpEpigraphFeasible S w g J u δ φ) (i : ι) :
    δ i = J u i - g i := by linarith [h.2.1 i]

/-- Epigraph inequality projection `w i * δ i ≤ φ` for `IsRgpEpigraphFeasible`. -/
theorem IsRgpEpigraphFeasible.weighted_delta_le {S : Set U} {w g : ι → ℝ} {J : U → ι → ℝ}
    {u : U} {δ : ι → ℝ} {φ : ℝ} (h : IsRgpEpigraphFeasible S w g J u δ φ) (i : ι) :
    w i * δ i ≤ φ := sub_nonpos.mp (h.2.2 i)

end EpigraphDefs

section EpigraphObjDef

variable {ι : Type*} [Fintype ι]

/-- Linear epigraph objective `φ + ε * ∑ i, w i * δ i` for reference point goal programming. -/
@[expose] def rgpEpigraphObj (w : ι → ℝ) (ε : ℝ) (δ : ι → ℝ) (φ : ℝ) : ℝ :=
  φ + ε * ∑ i, w i * δ i

theorem rgpEpigraphObj_def (w : ι → ℝ) (ε : ℝ) (δ : ι → ℝ) (φ : ℝ) :
    rgpEpigraphObj w ε δ φ = φ + ε * ∑ i, w i * δ i := rfl

@[simp, grind =] theorem rgpEpigraphObj_apply (w : ι → ℝ) (ε : ℝ) (δ : ι → ℝ) (φ : ℝ) :
    rgpEpigraphObj w ε δ φ = φ + ε * ∑ i, w i * δ i := rfl

end EpigraphObjDef

section EpigraphEquivalence

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- Canonical epigraph lift: every feasible decision `u ∈ S` gives an epigraph-feasible triple
`(u, fun i ↦ J u i - g i, achievementObj w g J u)`. -/
theorem isRgpEpigraphFeasible_canonical {S : Set U} (w g : ι → ℝ) (J : U → ι → ℝ) {u : U}
    (hu : u ∈ S) :
    IsRgpEpigraphFeasible S w g J u (fun i ↦ J u i - g i) (achievementObj w g J u) :=
  ⟨hu, fun i ↦ by ring, fun i ↦ sub_nonpos.mpr (le_achievementObj w g J u i)⟩

/-- Value identity at the canonical epigraph lift. -/
theorem rgpEpigraphObj_canonical (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (u : U) :
    rgpEpigraphObj w ε (fun i ↦ J u i - g i) (achievementObj w g J u) = rgpObj w g ε J u := by
  rw [rgpEpigraphObj_def, rgpObj_def]

/-- Lower bound: for any epigraph-feasible triple `(u, δ, φ)`, `rgpObj w g ε J u` is at most
`rgpEpigraphObj w ε δ φ` (without sign restrictions on `w` or `ε`). -/
theorem rgpObj_le_rgpEpigraphObj {S : Set U} {w g : ι → ℝ} (ε : ℝ) {J : U → ι → ℝ} {u : U}
    {δ : ι → ℝ} {φ : ℝ} (hfeas : IsRgpEpigraphFeasible S w g J u δ φ) :
    rgpObj w g ε J u ≤ rgpEpigraphObj w ε δ φ := by
  have hδ : ∀ i, δ i = J u i - g i := hfeas.delta_eq
  have hach : achievementObj w g J u ≤ φ := by
    rw [achievementObj_le_iff]; exact fun i ↦ hδ i ▸ hfeas.weighted_delta_le i
  have hsum : ∑ i, w i * (J u i - g i) = ∑ i, w i * δ i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hδ i]
  rw [rgpObj_def, rgpEpigraphObj_def, hsum]; exact add_le_add hach le_rfl

/-- Exact equality characterization `rgpObj w g ε J u = rgpEpigraphObj w ε δ φ ↔`
`φ = achievementObj w g J u` on any epigraph-feasible triple `(u, δ, φ)`. -/
theorem rgpObj_eq_rgpEpigraphObj_iff {S : Set U} {w g : ι → ℝ} (ε : ℝ) {J : U → ι → ℝ}
    {u : U} {δ : ι → ℝ} {φ : ℝ} (hfeas : IsRgpEpigraphFeasible S w g J u δ φ) :
    rgpObj w g ε J u = rgpEpigraphObj w ε δ φ ↔ φ = achievementObj w g J u := by
  have hsum : ∑ i, w i * (J u i - g i) = ∑ i, w i * δ i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hfeas.delta_eq i]
  rw [rgpObj_def, rgpEpigraphObj_def, hsum, add_right_cancel_iff]; exact eq_comm

/-- **Exact epigraph minimizer equivalence**: `(uStar, δStar, φStar)` is epigraph-feasible and
minimizes `rgpEpigraphObj w ε` over all epigraph-feasible triples if and only if `uStar ∈ S`,
`uStar` minimizes `rgpObj w g ε J` on `S`, `δStar = fun i ↦ J uStar i - g i`, and
`φStar = achievementObj w g J uStar`. -/
theorem isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff {S : Set U} {w g : ι → ℝ}
    {ε : ℝ} {J : U → ι → ℝ} {uStar : U} {δStar : ι → ℝ} {φStar : ℝ} :
    (IsRgpEpigraphFeasible S w g J uStar δStar φStar ∧
        IsMinOn (fun p : U × (ι → ℝ) × ℝ ↦ rgpEpigraphObj w ε p.2.1 p.2.2)
          {p : U × (ι → ℝ) × ℝ | IsRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}
          (uStar, δStar, φStar)) ↔
      uStar ∈ S ∧ IsMinOn (rgpObj w g ε J) S uStar ∧
        δStar = (fun i ↦ J uStar i - g i) ∧ φStar = achievementObj w g J uStar := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hδ : δStar = fun i ↦ J uStar i - g i := funext hfeas.delta_eq
    have hcan_le : rgpEpigraphObj w ε δStar φStar ≤ rgpObj w g ε J uStar := by
      simpa [rgpEpigraphObj_canonical] using isMinOn_iff.mp hmin
        (uStar, fun i ↦ J uStar i - g i, achievementObj w g J uStar)
        (isRgpEpigraphFeasible_canonical w g J hfeas.mem)
    have hrgp_eq := le_antisymm (rgpObj_le_rgpEpigraphObj ε hfeas) hcan_le
    refine ⟨hfeas.mem, fun u hu ↦ ?_, hδ, (rgpObj_eq_rgpEpigraphObj_iff ε hfeas).mp hrgp_eq⟩
    exact hrgp_eq ▸ (isMinOn_iff.mp hmin (u, fun i ↦ J u i - g i, achievementObj w g J u)
      (isRgpEpigraphFeasible_canonical w g J hu)).trans_eq (rgpEpigraphObj_canonical w g ε J u)
  · rintro ⟨huStar, hmin, rfl, rfl⟩
    refine ⟨isRgpEpigraphFeasible_canonical w g J huStar, isMinOn_iff.mpr ?_⟩
    rintro ⟨u, δ, φ⟩ hfeas; dsimp only; rw [rgpEpigraphObj_canonical]
    exact (hmin hfeas.mem).trans (rgpObj_le_rgpEpigraphObj ε hfeas)

/-- Existential epigraph equivalence for feasible `rgpObj` minimization. -/
theorem mem_and_isMinOn_rgpObj_iff_epigraph {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} :
    (uStar ∈ S ∧ IsMinOn (rgpObj w g ε J) S uStar) ↔
      ∃ (δStar : ι → ℝ) (φStar : ℝ), IsRgpEpigraphFeasible S w g J uStar δStar φStar ∧
        IsMinOn (fun p : U × (ι → ℝ) × ℝ ↦ rgpEpigraphObj w ε p.2.1 p.2.2)
          {p : U × (ι → ℝ) × ℝ | IsRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}
          (uStar, δStar, φStar) :=
  ⟨fun ⟨hu, hm⟩ ↦ ⟨fun i ↦ J uStar i - g i, achievementObj w g J uStar,
      isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff.mpr ⟨hu, hm, rfl, rfl⟩⟩,
    fun ⟨_, _, hf, hm⟩ ↦ let ⟨hu, hmr, _⟩ :=
      isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff.mp ⟨hf, hm⟩; ⟨hu, hmr⟩⟩

/-- Geoffrion proper efficiency of epigraph-feasible minimizers (`∀ i, 0 < w i`, `0 < ε`). -/
theorem isGeoffrionProperlyEfficient_of_isMinOn_rgpEpigraph {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} {δStar : ι → ℝ} {φStar : ℝ}
    (hfeas : IsRgpEpigraphFeasible S w g J uStar δStar φStar) (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    (hmin : IsMinOn (fun p : U × (ι → ℝ) × ℝ ↦ rgpEpigraphObj w ε p.2.1 p.2.2)
      {p : U × (ι → ℝ) × ℝ | IsRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}
      (uStar, δStar, φStar)) : IsGeoffrionProperlyEfficient S J uStar :=
  let ⟨huStar, hmin_rgp, _⟩ := isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff.mp ⟨hfeas, hmin⟩
  isGeoffrionProperlyEfficient_of_isMinOn_rgpObj huStar hw hε hmin_rgp

/-- Benson proper efficiency of epigraph-feasible minimizers (`∀ i, 0 < w i`, `0 < ε`). -/
theorem isBensonProperlyEfficient_of_isMinOn_rgpEpigraph {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} {δStar : ι → ℝ} {φStar : ℝ}
    (hfeas : IsRgpEpigraphFeasible S w g J uStar δStar φStar) (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    (hmin : IsMinOn (fun p : U × (ι → ℝ) × ℝ ↦ rgpEpigraphObj w ε p.2.1 p.2.2)
      {p : U × (ι → ℝ) × ℝ | IsRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}
      (uStar, δStar, φStar)) : IsBensonProperlyEfficient S J uStar :=
  isGeoffrionProperlyEfficient_iff_isBensonProperlyEfficient.mp
    (isGeoffrionProperlyEfficient_of_isMinOn_rgpEpigraph hfeas hw hε hmin)

/-- Pareto efficiency of epigraph-feasible minimizers (`∀ i, 0 < w i`, `0 < ε`). -/
theorem isEfficient_of_isMinOn_rgpEpigraph {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} {δStar : ι → ℝ} {φStar : ℝ}
    (hfeas : IsRgpEpigraphFeasible S w g J uStar δStar φStar) (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    (hmin : IsMinOn (fun p : U × (ι → ℝ) × ℝ ↦ rgpEpigraphObj w ε p.2.1 p.2.2)
      {p : U × (ι → ℝ) × ℝ | IsRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}
      (uStar, δStar, φStar)) : IsEfficient S J uStar :=
  (isGeoffrionProperlyEfficient_of_isMinOn_rgpEpigraph hfeas hw hε hmin).isEfficient

/-- Weak Pareto efficiency of epigraph minimizers (`∀ i, 0 ≤ w i`, `∃ i₀, 0 < w i₀`, `0 < ε`). -/
theorem isWeaklyEfficient_of_isMinOn_rgpEpigraph {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} {δStar : ι → ℝ} {φStar : ℝ}
    (hfeas : IsRgpEpigraphFeasible S w g J uStar δStar φStar) (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) (hε : 0 < ε)
    (hmin : IsMinOn (fun p : U × (ι → ℝ) × ℝ ↦ rgpEpigraphObj w ε p.2.1 p.2.2)
      {p : U × (ι → ℝ) × ℝ | IsRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}
      (uStar, δStar, φStar)) : IsWeaklyEfficient S J uStar :=
  let ⟨huStar, hmin_rgp, _⟩ := isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff.mp ⟨hfeas, hmin⟩
  isWeaklyEfficient_of_isMinOn_rgpObj huStar hw hw_pos hε hmin_rgp

/-- Weak Pareto efficiency of epigraph minimizers (`∀ i, 0 < w i`, `0 ≤ ε`). -/
theorem isWeaklyEfficient_of_isMinOn_rgpEpigraph_of_pos_weights {S : Set U} {w g : ι → ℝ}
    {ε : ℝ} {J : U → ι → ℝ} {uStar : U} {δStar : ι → ℝ} {φStar : ℝ}
    (hfeas : IsRgpEpigraphFeasible S w g J uStar δStar φStar) (hw : ∀ i, 0 < w i) (hε : 0 ≤ ε)
    (hmin : IsMinOn (fun p : U × (ι → ℝ) × ℝ ↦ rgpEpigraphObj w ε p.2.1 p.2.2)
      {p : U × (ι → ℝ) × ℝ | IsRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}
      (uStar, δStar, φStar)) : IsWeaklyEfficient S J uStar :=
  let ⟨huStar, hmin_rgp, _⟩ := isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff.mp ⟨hfeas, hmin⟩
  isWeaklyEfficient_of_isMinOn_rgpObj_of_pos_weights huStar hw hε hmin_rgp

end EpigraphEquivalence

/-! ### Separation, sharpness, and non-vacuity witnesses -/

section Witnesses

private lemma mem_boxGeOne_one_one :
    (![1, 1] : Fin 2 → ℝ) ∈ {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} := ⟨le_rfl, le_rfl⟩

private lemma mem_boxGeOne_three_three :
    (![3, 3] : Fin 2 → ℝ) ∈ {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} := ⟨by norm_num, by norm_num⟩

private lemma pos_ones_fin_two : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma chebyshev_ones_three_zero :
    chebyshevObj (![1, 1] : Fin 2 → ℝ) ![3, 3] id ![3, 3] ≤ 0 := by
  rw [chebyshevObj_le_iff]; intro i; fin_cases i <;> norm_num

/-- On `{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}` with attainable goal `(3, 3)`, `(3, 3)` minimizes
`chebyshevObj ![1, 1] ![3, 3] id`. -/
theorem isMinOn_chebyshevObj_attainableGoal_witness :
    IsMinOn (chebyshevObj (![1, 1] : Fin 2 → ℝ) ![3, 3] id)
      {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} ![3, 3] := fun v _ ↦
  chebyshev_ones_three_zero.trans ((mul_nonneg (by norm_num) (abs_nonneg _)).trans
    (le_chebyshevObj (![1, 1] : Fin 2 → ℝ) ![3, 3] id v 0))

/-- On `{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}`, `(3, 3)` fails weak Pareto efficiency. -/
theorem not_isWeaklyEfficient_attainableGoal_witness :
    ¬ IsWeaklyEfficient {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} id ![3, 3] := fun hW ↦
  hW.not_stronglyDominates mem_boxGeOne_one_one
    (stronglyDominates_fin_two.mpr ⟨by norm_num, by norm_num⟩)

/-- For `0 ≤ ε`, `(3, 3)` fails to minimize `rgpObj ![1, 1] ![3, 3] ε id` on `[1, ∞)²`. -/
theorem not_isMinOn_rgpObj_attainableGoal_witness {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ IsMinOn (rgpObj (![1, 1] : Fin 2 → ℝ) ![3, 3] ε id)
      {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} ![3, 3] := fun hmin ↦ by
  have hle := isMinOn_iff.mp hmin ![1, 1] mem_boxGeOne_one_one
  simp only [rgpObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  norm_num at hle; linarith

/-- For `0 ≤ ε`, `(1, 1)` minimizes `rgpObj ![1, 1] ![3, 3] ε id` on `[1, ∞)²`. -/
theorem isMinOn_rgpObj_attainableGoal_witness {ε : ℝ} (hε : 0 ≤ ε) :
    IsMinOn (rgpObj (![1, 1] : Fin 2 → ℝ) ![3, 3] ε id)
      {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} ![1, 1] := fun v hv ↦ by
  simp only [rgpObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hmax : -2 ≤ max (v 0 - 3) (v 1 - 3) :=
    (by linarith [hv.1] : -2 ≤ v 0 - 3).trans (le_max_left _ _)
  nlinarith [hv.1, hv.2]

/-- `(1, 1)` fails to minimize `chebyshevObj ![1, 1] ![3, 3] id` on `[1, ∞)²`. -/
theorem not_isMinOn_chebyshevObj_attainableGoal_witness :
    ¬ IsMinOn (chebyshevObj (![1, 1] : Fin 2 → ℝ) ![3, 3] id)
      {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} ![1, 1] := fun hmin ↦ by
  have hle := isMinOn_iff.mp hmin ![3, 3] mem_boxGeOne_three_three
  have h2 : (2 : ℝ) ≤ chebyshevObj (![1, 1] : Fin 2 → ℝ) ![3, 3] id ![1, 1] :=
    (by norm_num : (2 : ℝ) = (![1, 1] : Fin 2 → ℝ) 0 *
      |id (![1, 1] : Fin 2 → ℝ) 0 - (![3, 3] : Fin 2 → ℝ) 0|).le.trans
      (le_chebyshevObj _ _ _ _ 0)
  linarith [chebyshev_ones_three_zero]

/-- Bundled separation witness between `chebyshevObj` and `rgpObj` at an attainable goal. -/
theorem exists_isMinOn_chebyshevObj_not_isMinOn_rgpObj_attainableGoal :
    ∃ (S : Set (Fin 2 → ℝ)) (w g : Fin 2 → ℝ) (ε : ℝ) (uBad uGood : Fin 2 → ℝ),
      (∀ i, 0 < w i) ∧ 0 < ε ∧ uBad ∈ S ∧ uGood ∈ S ∧
        IsMinOn (chebyshevObj w g id) S uBad ∧ ¬ IsWeaklyEfficient S id uBad ∧
        ¬ IsMinOn (rgpObj w g ε id) S uBad ∧
        IsMinOn (rgpObj w g ε id) S uGood ∧ ¬ IsMinOn (chebyshevObj w g id) S uGood :=
  ⟨{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, ![1, 1], ![3, 3], 1, ![3, 3], ![1, 1],
    pos_ones_fin_two, zero_lt_one, mem_boxGeOne_three_three, mem_boxGeOne_one_one,
    isMinOn_chebyshevObj_attainableGoal_witness, not_isWeaklyEfficient_attainableGoal_witness,
    not_isMinOn_rgpObj_attainableGoal_witness zero_le_one,
    isMinOn_rgpObj_attainableGoal_witness zero_le_one,
    not_isMinOn_chebyshevObj_attainableGoal_witness⟩

/-- Sharpness witness for `0 < ε` in `isEfficient_of_isMinOn_rgpObj`: at `ε = 0` with strictly
positive weights, `(1, 2)` minimizes `rgpObj ![1, 1] ![1, 2] 0 id` and is weakly efficient, yet
fails Pareto efficiency. -/
theorem exists_isMinOn_rgpObj_zero_eps_not_isEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (w g : Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      (∀ i, 0 < w i) ∧ uStar ∈ S ∧ IsMinOn (rgpObj w g 0 id) S uStar ∧
        IsWeaklyEfficient S id uStar ∧ ¬ IsEfficient S id uStar := by
  refine ⟨{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, ![1, 1], ![1, 2], ![1, 2],
    pos_ones_fin_two, ⟨by norm_num, by norm_num⟩, isMinOn_iff.mpr fun v hv ↦ ?_,
    isWeaklyEfficient_boxGeOne_witness, not_isEfficient_boxGeOne_witness⟩
  have hv0 : 1 ≤ v 0 := hv.1
  simp only [rgpObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
    one_mul, sub_self, max_self]
  exact le_max_iff.mpr (Or.inl (by linarith))

/-- Sharpness witness for `∀ i, 0 < w i` in `isEfficient_of_isMinOn_rgpObj`: with `w = ![1, 0]`
and `ε = 1 > 0`, `(1, 2)` minimizes `rgpObj ![1, 0] ![1, 1] 1 id` yet fails Pareto efficiency. -/
theorem exists_isMinOn_rgpObj_zero_weight_not_isEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (w g : Fin 2 → ℝ) (ε : ℝ) (uStar : Fin 2 → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∃ i₀, 0 < w i₀) ∧ 0 < ε ∧ uStar ∈ S ∧
        IsMinOn (rgpObj w g ε id) S uStar ∧ ¬ IsEfficient S id uStar := by
  refine ⟨{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, ![1, 0], ![1, 1], 1, ![1, 2],
    fun i ↦ by fin_cases i <;> norm_num, ⟨0, by norm_num⟩, zero_lt_one,
    ⟨by norm_num, by norm_num⟩, isMinOn_iff.mpr fun v hv ↦ ?_, not_isEfficient_boxGeOne_witness⟩
  have hv0 : 0 ≤ v 0 - 1 := sub_nonneg.mpr hv.1
  simp only [rgpObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
    add_zero, sub_self, max_self]
  rw [max_eq_left hv0]; linarith

/-- Sharpness witness for `0 < ε` in `isWeaklyEfficient_of_isMinOn_rgpObj` and `∀ i, 0 < w i` in
`isWeaklyEfficient_of_isMinOn_achievementObj` and
`isWeaklyEfficient_of_isMinOn_rgpObj_of_pos_weights`. -/
theorem exists_isMinOn_rgpObj_zero_weight_zero_eps_not_isWeaklyEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (w g : Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∃ i₀, 0 < w i₀) ∧ uStar ∈ S ∧
        IsMinOn (rgpObj w g 0 id) S uStar ∧ ¬ IsWeaklyEfficient S id uStar := by
  refine ⟨{v : Fin 2 → ℝ | 0 ≤ v 0 ∧ 0 ≤ v 1}, ![1, 0], ![1, 2], ![1, 2],
    fun i ↦ by fin_cases i <;> norm_num, ⟨0, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    isMinOn_iff.mpr fun v _ ↦ ?_, fun hW ↦ hW.not_stronglyDominates (u := ![0, 0])
      ⟨le_rfl, le_rfl⟩ (stronglyDominates_fin_two.mpr ⟨by norm_num, by norm_num⟩)⟩
  simp only [rgpObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
    add_zero, sub_self, max_self]
  exact le_max_right _ _

/-- On the non-convex three-point set `{(1, 5), (5, 1), (4, 4)}`, `(4, 4)` minimizes
`rgpObj ![1, 1] ![4, 4] (1 / 4) id`. -/
theorem isMinOn_rgpObj_nonscalarizable_fin_two :
    IsMinOn (rgpObj (![1, 1] : Fin 2 → ℝ) ![4, 4] (1 / 4) id)
      ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) ![4, 4] := by
  rintro v (rfl | rfl | rfl) <;>
    simp only [rgpObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

private lemma epigraph_feas_neg_one : IsRgpEpigraphFeasible
    {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} (![1, 1] : Fin 2 → ℝ) ![3, 3] id ![1, 1] ![-2, -2] (-1) :=
  ⟨mem_boxGeOne_one_one, fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Nontrivial positive witness for `IsMinOn (achievementObj w g J) S uStar`. -/
theorem exists_nontrivial_isMinOn_achievementObj :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (_ : Fintype ι) (S : Set U)
      (w g : ι → ℝ) (J : U → ι → ℝ) (uStar : U),
      (∀ i, 0 < w i) ∧ uStar ∈ S ∧ IsMinOn (achievementObj w g J) S uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance, inferInstance, _, ![1, 1], ![3, 3], id,
    ![1, 1], pos_ones_fin_two, mem_boxGeOne_one_one, isMinOn_iff.mpr fun v hv ↦ by
      simpa only [← rgpObj_zero_eps] using
        isMinOn_iff.mp (isMinOn_rgpObj_attainableGoal_witness le_rfl) v hv⟩

/-- Nontrivial negative witness for `IsMinOn (achievementObj w g J) S uStar`. -/
theorem exists_nontrivial_not_isMinOn_achievementObj :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (_ : Fintype ι) (S : Set U)
      (w g : ι → ℝ) (J : U → ι → ℝ) (uStar : U),
      (∀ i, 0 < w i) ∧ uStar ∈ S ∧ ¬ IsMinOn (achievementObj w g J) S uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, ![1, 1], ![3, 3], id, ![3, 3], pos_ones_fin_two,
    mem_boxGeOne_three_three, fun hmin ↦ not_isMinOn_rgpObj_attainableGoal_witness le_rfl
      (isMinOn_iff.mpr fun v hv ↦ by simpa only [rgpObj_zero_eps] using isMinOn_iff.mp hmin v hv)⟩

/-- Nontrivial positive witness for `IsMinOn (rgpObj w g ε J) S uStar`. -/
theorem exists_nontrivial_isMinOn_rgpObj :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (_ : Fintype ι) (S : Set U)
      (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (uStar : U),
      (∀ i, 0 < w i) ∧ 0 < ε ∧ uStar ∈ S ∧ IsMinOn (rgpObj w g ε J) S uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, ![1, 1], ![3, 3], 1, id, ![1, 1], pos_ones_fin_two,
    zero_lt_one, mem_boxGeOne_one_one, isMinOn_rgpObj_attainableGoal_witness zero_le_one⟩

/-- Nontrivial negative witness for `IsMinOn (rgpObj w g ε J) S uStar`. -/
theorem exists_nontrivial_not_isMinOn_rgpObj :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (_ : Fintype ι) (S : Set U)
      (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (uStar : U),
      (∀ i, 0 < w i) ∧ 0 < ε ∧ uStar ∈ S ∧ ¬ IsMinOn (rgpObj w g ε J) S uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, ![1, 1], ![3, 3], 1, id, ![3, 3], pos_ones_fin_two,
    zero_lt_one, mem_boxGeOne_three_three, not_isMinOn_rgpObj_attainableGoal_witness zero_le_one⟩

/-- Nontrivial positive witness for `IsRgpEpigraphFeasible`. -/
theorem exists_nontrivial_isRgpEpigraphFeasible :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (w g : ι → ℝ)
      (J : U → ι → ℝ) (u : U) (δ : ι → ℝ) (φ : ℝ),
      (∀ i, 0 < w i) ∧ IsRgpEpigraphFeasible S w g J u δ φ :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance, _, ![1, 1], ![3, 3], id, ![1, 1], ![-2, -2], -1,
    pos_ones_fin_two, epigraph_feas_neg_one⟩

/-- Nontrivial negative witness for `IsRgpEpigraphFeasible`. -/
theorem exists_nontrivial_not_isRgpEpigraphFeasible :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (w g : ι → ℝ)
      (J : U → ι → ℝ) (u : U) (δ : ι → ℝ) (φ : ℝ),
      (∀ i, 0 < w i) ∧ u ∈ S ∧ ¬ IsRgpEpigraphFeasible S w g J u δ φ :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance, {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, ![1, 1],
    ![3, 3], id, ![1, 1], ![-2, -2], -3, pos_ones_fin_two, mem_boxGeOne_one_one,
    fun h ↦ by have h0 := h.2.2 0; norm_num at h0⟩

/-- Nontrivial positive witness for an RGP epigraph minimizer with `w > 0` and `ε > 0`. -/
theorem exists_nontrivial_isMinOn_rgpEpigraph :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (_ : Fintype ι) (S : Set U)
      (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (uStar : U) (δStar : ι → ℝ) (φStar : ℝ),
      (∀ i, 0 < w i) ∧ 0 < ε ∧ IsRgpEpigraphFeasible S w g J uStar δStar φStar ∧
        IsMinOn (fun p : U × (ι → ℝ) × ℝ ↦ rgpEpigraphObj w ε p.2.1 p.2.2)
          {p : U × (ι → ℝ) × ℝ | IsRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}
          (uStar, δStar, φStar) :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, ![1, 1], ![3, 3], 1, id, ![1, 1], ![-2, -2], -2,
    pos_ones_fin_two, zero_lt_one, isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff.mpr
      ⟨mem_boxGeOne_one_one, isMinOn_rgpObj_attainableGoal_witness zero_le_one,
        by ext i; fin_cases i <;> norm_num, by rw [achievementObj_fin_two]; norm_num⟩⟩

/-- Nontrivial negative witness for an RGP epigraph minimizer on an epigraph-feasible triple. -/
theorem exists_nontrivial_not_isMinOn_rgpEpigraph :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (_ : Fintype ι) (S : Set U)
      (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (uStar : U) (δStar : ι → ℝ) (φStar : ℝ),
      (∀ i, 0 < w i) ∧ 0 < ε ∧ IsRgpEpigraphFeasible S w g J uStar δStar φStar ∧
        ¬ IsMinOn (fun p : U × (ι → ℝ) × ℝ ↦ rgpEpigraphObj w ε p.2.1 p.2.2)
          {p : U × (ι → ℝ) × ℝ | IsRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}
          (uStar, δStar, φStar) :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance, inferInstance, _, ![1, 1], ![3, 3], 1, id,
    ![1, 1], ![-2, -2], -1, pos_ones_fin_two, zero_lt_one, epigraph_feas_neg_one, fun hmin ↦ by
    have h1 := (isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff.mp
      ⟨epigraph_feas_neg_one, hmin⟩).2.2.2
    rw [achievementObj_fin_two] at h1; norm_num at h1⟩

end Witnesses

end Multiobjective
