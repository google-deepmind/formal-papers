/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.FirstOrder.UniversalWeights
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log

/-!
# `s^ν`-Weighted Ergodic Primal Recovery for Lagrangian Dual Subgradient Methods

Convergence theory for `s^ν`-weighted ergodic primal recovery (`ν > 0`) under projected dual
subgradient iterates `ε₀ / (t + 1)` (`ε₀ > 0`) for concave maximization on compact convex `X`
subject to `g j x ≤ 0` (`j : κ`).

Concrete `Fin 2` unique-optimum convergence and non-uniqueness oscillation sharpness witnesses on
`EuclideanSpace ℝ (Fin 2)` are verified as `private` theorems.

## Main definitions

* `PaperLib.Optimization.powerWeightSum`: 1-based cumulative weight sum `∑_{s = 1}^t s^ν`.
* `PaperLib.Optimization.powerErgodicAvg`: `s^ν`-weighted ergodic average of a primal sequence.
* `PaperLib.Optimization.dualDistSq`: squared Euclidean distance `∑ j, (u j - v j) ^ 2` on
  `κ → ℝ`.
* `PaperLib.Optimization.lagrangianMax`: Lagrangian dual objective
  `sup_{x ∈ X} (f x - ∑ j, μ j * g j x)`.
* `PaperLib.Optimization.IsDualSubgradTraj`: 1-based projected dual subgradient trajectory with
  harmonic step sizes `ε₀ / (t + 1)`.
* `PaperLib.Optimization.primalOptSet`: constrained primal optimal solution set.

## Main results

* **Power weight sums and ergodic averages**:
  `PaperLib.Optimization.powerWeightSum_def`, `PaperLib.Optimization.powerWeightSum_zero`,
  `PaperLib.Optimization.powerWeightSum_one`, `PaperLib.Optimization.powerWeightSum_succ`,
  `PaperLib.Optimization.powerWeightSum_nonneg`, `PaperLib.Optimization.powerWeightSum_pos`,
  `PaperLib.Optimization.powerWeightSum_ge_of_nonneg`,
  `PaperLib.Optimization.powerWeightSum_le_of_nonneg`,
  `PaperLib.Optimization.powerErgodicAvg_def`, `PaperLib.Optimization.powerErgodicAvg_zero`,
  `PaperLib.Optimization.powerErgodicAvg_one`, `PaperLib.Optimization.powerErgodicAvg_of_pos`,
  `PaperLib.Optimization.powerErgodicAvg_eq_sum_div`,
  `PaperLib.Optimization.powerErgodicAvg_succ`, `PaperLib.Optimization.powerErgodicAvg_mem`.
* **Dual metric, Lagrangian dual API, and trajectory properties**:
  `PaperLib.Optimization.dualDistSq_def`, `PaperLib.Optimization.dualDistSq_self`,
  `PaperLib.Optimization.dualDistSq_comm`, `PaperLib.Optimization.dualDistSq_nonneg`,
  `PaperLib.Optimization.dualDistSq_eq_zero_iff`, `PaperLib.Optimization.sq_sub_le_dualDistSq`,
  `PaperLib.Optimization.dualDistSq_eq_norm_sq`, `PaperLib.Optimization.lagrangianMax_def`,
  `PaperLib.Optimization.le_lagrangianMax`, `PaperLib.Optimization.lagrangianMax_eq_of_isMaxOn`,
  `PaperLib.Optimization.continuous_lagrangianMax`, `PaperLib.Optimization.isDualSubgradTraj_def`,
  `PaperLib.Optimization.isDualSubgradTraj_iff`, `PaperLib.Optimization.IsDualSubgradTraj.mem`,
  `PaperLib.Optimization.IsDualSubgradTraj.isMaxOn`,
  `PaperLib.Optimization.IsDualSubgradTraj.dual_nonneg`,
  `PaperLib.Optimization.IsDualSubgradTraj.dual_succ`, `PaperLib.Optimization.primalOptSet_def`,
  `PaperLib.Optimization.mem_primalOptSet_iff`.
* **Dual convergence and ergodic primal recovery**:
  `PaperLib.Optimization.tendsto_dual_of_isDualSubgradTraj`,
  `PaperLib.Optimization.tendsto_powerErgodicAvg_feas_and_obj`,
  `PaperLib.Optimization.tendsto_comp_powerErgodicAvg_of_eqOn`,
  `PaperLib.Optimization.tendsto_powerErgodicAvg_of_unique_opt`.

## References

* B. T. Polyak, *Minimization of unsmooth functionals*, USSR Computational Mathematics and
  Mathematical Physics 9 (1969), 14–29. DOI: `10.1016/0041-5553(69)90061-5`.
* T. Larsson, M. Patriksson, and A.-B. Strömberg, *Ergodic, primal convergence in dual subgradient
  schemes for convex programming*, Mathematical Programming 86 (1999), 283–312.
  DOI: `10.1007/s101070050090`.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  DOI: `10.1017/cbo9780511804441`.
* M. S. Bazaraa, H. D. Sherali, and C. M. Shetty, *Nonlinear Programming*, Wiley, 2005.
  DOI: `10.1002/0471787779`.
* A. Nedić and A. Ozdaglar, *Approximate Primal Solutions and Rate Analysis for Dual Subgradient
  Methods*, SIAM Journal on Optimization 19 (2009), 1757–1780. DOI: `10.1137/070708111`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, CMS Books in Mathematics, Springer, 2017. DOI: `10.1007/978-3-319-48311-5`.
* Zezu Liang, Yuan Liu, Tat-Ming Lok, Kaibin Huang, *Multi-Cell Mobile Edge Computing: Joint
  Service Migration and Resource Allocation*, arXiv:2102.03036 (2021) (source licensed under CC
  BY 4.0).
-/

public section
open Filter Set Topology
open Optimization
  (sum_Icc_two_rpow_ge sum_Icc_one_rpow_le_of_nonneg sum_Icc_one_rpow_le_of_neg_one_lt)
namespace PaperLib.Optimization
/-! ### 1. `s^ν` power weights and recursive ergodic averaging -/
/-- 1-based `s^ν` cumulative weight sum `∑_{s = 1}^t s^ν`. -/
noncomputable def powerWeightSum (ν : ℝ) (t : ℕ) : ℝ := ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν

/-- Defining formula for `PaperLib.Optimization.powerWeightSum`. -/
theorem powerWeightSum_def (ν : ℝ) (t : ℕ) :
    powerWeightSum ν t = ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν := by rfl

/-- Base value `powerWeightSum ν 0 = 0`. -/
@[simp, grind =] theorem powerWeightSum_zero (ν : ℝ) :
    powerWeightSum ν 0 = 0 := by simp [powerWeightSum_def]

/-- Base value `powerWeightSum ν 1 = 1`. -/
@[simp, grind =] theorem powerWeightSum_one (ν : ℝ) :
    powerWeightSum ν 1 = 1 := by simp [powerWeightSum_def]

/-- One-step recurrence `powerWeightSum ν (t + 1) = powerWeightSum ν t + ((t : ℝ) + 1) ^ ν`. -/
theorem powerWeightSum_succ (ν : ℝ) (t : ℕ) :
    powerWeightSum ν (t + 1) = powerWeightSum ν t + ((t : ℝ) + 1) ^ ν := by
  rw [powerWeightSum_def, powerWeightSum_def, Finset.sum_Icc_succ_top (by omega)]; push_cast; rfl

/-- Nonnegativity of `powerWeightSum ν t`. -/
theorem powerWeightSum_nonneg (ν : ℝ) (t : ℕ) : 0 ≤ powerWeightSum ν t :=
  powerWeightSum_def ν t ▸ Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) ν

/-- Strict positivity of `powerWeightSum ν t` for `t ≥ 1`. -/
theorem powerWeightSum_pos {ν : ℝ} {t : ℕ} (ht : 1 ≤ t) : 0 < powerWeightSum ν t :=
  lt_of_lt_of_le (by simp) <| (powerWeightSum_def ν t).symm ▸ Finset.single_le_sum
    (fun s _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) ν) (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩)

/-- Lower bound `powerWeightSum ν t ≥ (1 / (2 * (ν + 1))) * (t : ℝ) ^ (ν + 1)` (`ν ≥ 0`). -/
theorem powerWeightSum_ge_of_nonneg {ν : ℝ} {t : ℕ} (hν : 0 ≤ ν) (ht : 1 ≤ t) :
    (1 / (2 * (ν + 1))) * (t : ℝ) ^ (ν + 1) ≤ powerWeightSum ν t := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [powerWeightSum_one, Nat.cast_one, Real.one_rpow, mul_one, one_div]
    exact inv_le_one_of_one_le₀ (by linarith)
  · exact (powerWeightSum_def ν t).symm ▸ (sum_Icc_two_rpow_ge hν ht2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
        fun s _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) ν)

/-- Upper bound `powerWeightSum ν t ≤ (1 / (ν + 1)) * ((t : ℝ) + 1) ^ (ν + 1)` (`ν ≥ 0`). -/
theorem powerWeightSum_le_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) (t : ℕ) :
    powerWeightSum ν t ≤ (1 / (ν + 1)) * ((t : ℝ) + 1) ^ (ν + 1) :=
  (powerWeightSum_def ν t).symm ▸ sum_Icc_one_rpow_le_of_nonneg hν t
section PowerErgodicAvg
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- `s^ν`-weighted ergodic average of `x` over `1 ≤ s ≤ t` (defaulting to `x 0` at `0`). -/
noncomputable def powerErgodicAvg (ν : ℝ) (x : ℕ → E) (t : ℕ) : E :=
  if t = 0 then x 0 else (powerWeightSum ν t)⁻¹ • ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν • x s

/-- Defining formula for `PaperLib.Optimization.powerErgodicAvg`. -/
theorem powerErgodicAvg_def (ν : ℝ) (x : ℕ → E) (t : ℕ) : powerErgodicAvg ν x t = if t = 0
    then x 0 else (powerWeightSum ν t)⁻¹ • ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν • x s := by rfl

/-- Base value `powerErgodicAvg ν x 0 = x 0`. -/
@[simp, grind =] theorem powerErgodicAvg_zero (ν : ℝ) (x : ℕ → E) :
    powerErgodicAvg ν x 0 = x 0 := by simp [powerErgodicAvg_def]

/-- Base value `powerErgodicAvg ν x 1 = x 1`. -/
@[simp, grind =] theorem powerErgodicAvg_one (ν : ℝ) (x : ℕ → E) :
    powerErgodicAvg ν x 1 = x 1 := by simp [powerErgodicAvg_def]

/-- Weighted-sum formula for `powerErgodicAvg ν x t` when `1 ≤ t`. -/
theorem powerErgodicAvg_of_pos (ν : ℝ) (x : ℕ → E) {t : ℕ} (ht : 1 ≤ t) :
    powerErgodicAvg ν x t = (powerWeightSum ν t)⁻¹ • ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν • x s :=
  (powerErgodicAvg_def ν x t).trans (ite_eq_right_iff.mpr fun h ↦ by omega)

/-- Convex-combination form `powerErgodicAvg ν x t = ∑ s ∈ Icc 1 t, ((s : ℝ)^ν / S_t) • x s`. -/
theorem powerErgodicAvg_eq_sum_div (ν : ℝ) (x : ℕ → E) {t : ℕ} (ht : 1 ≤ t) :
    powerErgodicAvg ν x t = ∑ s ∈ Finset.Icc 1 t, ((s : ℝ) ^ ν / powerWeightSum ν t) • x s :=
  (powerErgodicAvg_of_pos ν x ht).trans (Finset.smul_sum.trans <|
    Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, inv_mul_eq_div])

/-- Recursive update formula for `powerErgodicAvg ν x (t + 1)` when `1 ≤ t`. -/
theorem powerErgodicAvg_succ (ν : ℝ) (x : ℕ → E) {t : ℕ} (ht : 1 ≤ t) :
    powerErgodicAvg ν x (t + 1) = (1 - ((t : ℝ) + 1) ^ ν / powerWeightSum ν (t + 1)) •
      powerErgodicAvg ν x t + (((t : ℝ) + 1) ^ ν / powerWeightSum ν (t + 1)) • x (t + 1) := by
  have hS1 := powerWeightSum_pos (ν := ν) ht
  have hS2 := powerWeightSum_pos (ν := ν) (show 1 ≤ t + 1 by omega)
  rw [powerErgodicAvg_of_pos ν x (by omega), Finset.sum_Icc_succ_top (by omega),
    show ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν • x s = powerWeightSum ν t • powerErgodicAvg ν x t
      by rw [powerErgodicAvg_of_pos ν x ht, smul_inv_smul₀ hS1.ne'], smul_add, smul_smul,
    smul_smul, show 1 - ((t : ℝ) + 1) ^ ν / powerWeightSum ν (t + 1) =
      powerWeightSum ν t / powerWeightSum ν (t + 1) by
        rw [powerWeightSum_succ]; field_simp [hS2.ne']; linarith [powerWeightSum_succ ν t],
    Nat.cast_add, Nat.cast_one, inv_mul_eq_div, inv_mul_eq_div]

/-- Convex-set invariance: `powerErgodicAvg ν x t ∈ X` when `X` is convex and `x s ∈ X`. -/
theorem powerErgodicAvg_mem {X : Set E} (hX : Convex ℝ X) {ν : ℝ} {x : ℕ → E} {t : ℕ} (ht : 1 ≤ t)
    (hx : ∀ s ∈ Finset.Icc 1 t, x s ∈ X) : powerErgodicAvg ν x t ∈ X :=
  (powerErgodicAvg_eq_sum_div ν x ht).symm ▸ hX.sum_mem (fun s _ ↦ div_nonneg (Real.rpow_nonneg
    (Nat.cast_nonneg s) ν) (powerWeightSum_pos (ν := ν) ht).le) (by rw [← Finset.sum_div,
      ← powerWeightSum_def, div_self (powerWeightSum_pos (ν := ν) ht).ne']) hx
end PowerErgodicAvg

/-! ### 2. Dual metric, Lagrangian dual function, and dual subgradient trajectories -/
section DualDist
variable {κ : Type*} [Fintype κ]
/-- Squared Euclidean distance `∑ j, (u j - v j) ^ 2` between dual vectors `u, v : κ → ℝ`. -/
def dualDistSq (u v : κ → ℝ) : ℝ := ∑ j : κ, (u j - v j) ^ 2

/-- Defining formula for `PaperLib.Optimization.dualDistSq`. -/
theorem dualDistSq_def (u v : κ → ℝ) : dualDistSq u v = ∑ j : κ, (u j - v j) ^ 2 := by rfl

/-- Zero self-distance for `PaperLib.Optimization.dualDistSq`. -/
@[simp, grind =] theorem dualDistSq_self (u : κ → ℝ) :
    dualDistSq u u = 0 := by simp [dualDistSq_def]

/-- Symmetry of `PaperLib.Optimization.dualDistSq`. -/
theorem dualDistSq_comm (u v : κ → ℝ) : dualDistSq u v = dualDistSq v u :=
  dualDistSq_def u v ▸ dualDistSq_def v u ▸ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `PaperLib.Optimization.dualDistSq`. -/
theorem dualDistSq_nonneg (u v : κ → ℝ) : 0 ≤ dualDistSq u v :=
  dualDistSq_def u v ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Characterization `dualDistSq u v = 0 ↔ u = v`. -/
@[simp, grind =] theorem dualDistSq_eq_zero_iff {u v : κ → ℝ} : dualDistSq u v = 0 ↔ u = v := by
  rw [dualDistSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j))),
    fun h ↦ by subst h; simp⟩

/-- Coordinatewise square bound `(u j - v j) ^ 2 ≤ dualDistSq u v`. -/
theorem sq_sub_le_dualDistSq (u v : κ → ℝ) (j : κ) : (u j - v j) ^ 2 ≤ dualDistSq u v :=
  dualDistSq_def u v ▸ Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i - v i)) (Finset.mem_univ j)

/-- Canonical `EuclideanSpace ℝ κ` compatibility for `dualDistSq`. -/
theorem dualDistSq_eq_norm_sq (u v : κ → ℝ) :
    dualDistSq u v = ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 := by
  rw [dualDistSq_def, EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
end DualDist
/-- Lagrangian dual objective `θ(μ) = sup_{x ∈ X} (f x - ∑ j, μ j * g j x)`. -/
noncomputable def lagrangianMax {E κ : Type*} [Fintype κ] (f : E → ℝ) (g : κ → E → ℝ)
    (X : Set E) (μ : κ → ℝ) : ℝ := sSup ((fun x ↦ f x - ∑ j, μ j * g j x) '' X)

/-- Defining formula for `PaperLib.Optimization.lagrangianMax`. -/
theorem lagrangianMax_def {E κ : Type*} [Fintype κ] (f : E → ℝ) (g : κ → E → ℝ) (X : Set E)
    (μ : κ → ℝ) : lagrangianMax f g X μ = sSup ((fun x ↦ f x - ∑ j, μ j * g j x) '' X) := by rfl

/-- Pointwise Lagrangian lower bound `f x - ∑ j, μ j * g j x ≤ lagrangianMax f g X μ`. -/
theorem le_lagrangianMax {E κ : Type*} [TopologicalSpace E] [Fintype κ] {f : E → ℝ}
    {g : κ → E → ℝ} {X : Set E} (hX_cp : IsCompact X) (hf : ContinuousOn f X)
    (hg : ∀ j, ContinuousOn (g j) X) (μ : κ → ℝ) {x : E} (hx : x ∈ X) :
    f x - ∑ j, μ j * g j x ≤ lagrangianMax f g X μ :=
  (lagrangianMax_def f g X μ).symm ▸ le_csSup (hX_cp.bddAbove_image (hf.sub
    (continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul (hg j)))) ⟨x, hx, rfl⟩

/-- Exact evaluation `lagrangianMax f g X μ = f x - ∑ j, μ j * g j x` at any maximizer `x ∈ X`. -/
theorem lagrangianMax_eq_of_isMaxOn {E κ : Type*} [Fintype κ] {f : E → ℝ} {g : κ → E → ℝ}
    {X : Set E} {μ : κ → ℝ} {x : E} (hx : x ∈ X)
    (hmax : IsMaxOn (fun z ↦ f z - ∑ j, μ j * g j z) X x) :
    lagrangianMax f g X μ = f x - ∑ j, μ j * g j x :=
  (lagrangianMax_def f g X μ).symm ▸ le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨x, hx⟩) fun _ ⟨_, hz, h⟩ ↦ h ▸ hmax hz)
    (le_csSup ⟨f x - ∑ j, μ j * g j x, fun _ ⟨_, hz, h⟩ ↦ h ▸ hmax hz⟩ ⟨x, hx, rfl⟩)

private lemma exists_sum_sq_le_on_compact {E κ : Type*} [TopologicalSpace E] [Fintype κ]
    {g : κ → E → ℝ} {X : Set E} (hX_cp : IsCompact X) (hg : ∀ j, ContinuousOn (g j) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ X, ∑ j : κ, (g j z) ^ 2 ≤ C :=
  let ⟨C, hC⟩ := hX_cp.bddAbove_image (continuousOn_finsetSum Finset.univ fun j _ ↦ (hg j).pow 2)
  ⟨max 0 C, le_max_left _ _, fun z hz ↦ (hC ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩

/-- Continuity of `lagrangianMax f g X` on `κ → ℝ` for nonempty compact `X`, continuous `f, g`. -/
theorem continuous_lagrangianMax {E κ : Type*} [TopologicalSpace E] [Fintype κ] {f : E → ℝ}
    {g : κ → E → ℝ} {X : Set E} (hX_ne : X.Nonempty) (hX_cp : IsCompact X)
    (hf : ContinuousOn f X) (hg : ∀ j, ContinuousOn (g j) X) :
    Continuous (lagrangianMax f g X) := by
  obtain ⟨C, _, hC⟩ := exists_sum_sq_le_on_compact hX_cp hg
  have hle (u v : κ → ℝ) : lagrangianMax f g X u ≤ lagrangianMax f g X v +
      Real.sqrt C * ∑ j : κ, |u j - v j| := by
    refine (lagrangianMax_def f g X u).symm ▸ csSup_le (hX_ne.image _) fun _ ⟨z, hz, h⟩ ↦ h ▸ ?_
    have hsum : ∑ j, (v j - u j) * g j z ≤ Real.sqrt C * ∑ j : κ, |u j - v j| := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm, mul_comm (Real.sqrt C)]
      exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ((Finset.single_le_sum
        (fun i _ ↦ sq_nonneg (g i z)) (Finset.mem_univ j)).trans (hC z hz))) (abs_nonneg _)
    linarith [le_lagrangianMax hX_cp hf hg v hz, show (f z - ∑ j, u j * g j z) -
      (f z - ∑ j, v j * g j z) = ∑ j, (v j - u j) * g j z by
        simp_rw [sub_mul, Finset.sum_sub_distrib]; ring]
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont : Continuous fun u : κ → ℝ ↦ Real.sqrt C * ∑ j : κ, |u j - u₀ j| :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).sub continuous_const).abs)
  refine ((by simpa using hcont.tendsto u₀ : Tendsto (fun u : κ → ℝ ↦ Real.sqrt C * ∑ j : κ,
    |u j - u₀ j|) (𝓝 u₀) (𝓝 0)).eventually (gt_mem_nhds hε)).mono fun u hu ↦ ?_
  have h2 := hle u₀ u; rw [Finset.sum_congr rfl fun j _ ↦ abs_sub_comm (u₀ j) (u j)] at h2
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hle u u₀], by linarith⟩

/-- 1-based projected dual subgradient trajectory with harmonic step sizes `ε₀ / (t + 1)`. -/
def IsDualSubgradTraj {E κ : Type*} [Fintype κ] (f : E → ℝ) (g : κ → E → ℝ) (X : Set E)
    (ε₀ : ℝ) (x : ℕ → E) (μ : ℕ → κ → ℝ) : Prop :=
  (∀ t, 1 ≤ t → x t ∈ X) ∧ (∀ t, 1 ≤ t → IsMaxOn (fun z ↦ f z - ∑ j, μ t j * g j z) X (x t)) ∧
    (∀ j, 0 ≤ μ 1 j) ∧
    (∀ t, 1 ≤ t → ∀ j, μ (t + 1) j = max 0 (μ t j + (ε₀ / ((t : ℝ) + 1)) * g j (x t)))

/-- Defining formula for `PaperLib.Optimization.IsDualSubgradTraj`. -/
theorem isDualSubgradTraj_def {E κ : Type*} [Fintype κ] (f : E → ℝ) (g : κ → E → ℝ) (X : Set E)
    (ε₀ : ℝ) (x : ℕ → E) (μ : ℕ → κ → ℝ) : IsDualSubgradTraj f g X ε₀ x μ =
      ((∀ t, 1 ≤ t → x t ∈ X) ∧ (∀ t, 1 ≤ t → IsMaxOn (fun z ↦ f z - ∑ j, μ t j * g j z) X
        (x t)) ∧ (∀ j, 0 ≤ μ 1 j) ∧ (∀ t, 1 ≤ t → ∀ j, μ (t + 1) j =
          max 0 (μ t j + (ε₀ / ((t : ℝ) + 1)) * g j (x t)))) := by rfl
section TrajAPI
variable {E κ : Type*} [Fintype κ] {f : E → ℝ} {g : κ → E → ℝ} {X : Set E}
  {ε₀ : ℝ} {x : ℕ → E} {μ : ℕ → κ → ℝ}
/-- Unfolding equivalence for `PaperLib.Optimization.IsDualSubgradTraj`. -/
@[grind =] theorem isDualSubgradTraj_iff : IsDualSubgradTraj f g X ε₀ x μ ↔
    (∀ t, 1 ≤ t → x t ∈ X) ∧ (∀ t, 1 ≤ t → IsMaxOn (fun z ↦ f z - ∑ j, μ t j * g j z) X (x t)) ∧
      (∀ j, 0 ≤ μ 1 j) ∧ (∀ t, 1 ≤ t → ∀ j,
        μ (t + 1) j = max 0 (μ t j + (ε₀ / ((t : ℝ) + 1)) * g j (x t))) := by rfl

/-- Primal feasibility in `X` along `IsDualSubgradTraj` for `t ≥ 1`. -/
theorem IsDualSubgradTraj.mem (h : IsDualSubgradTraj f g X ε₀ x μ) {t : ℕ} (ht : 1 ≤ t) :
    x t ∈ X := (isDualSubgradTraj_iff.mp h).1 t ht

/-- Relaxed maximization property along `IsDualSubgradTraj` for `t ≥ 1`. -/
theorem IsDualSubgradTraj.isMaxOn (h : IsDualSubgradTraj f g X ε₀ x μ) {t : ℕ} (ht : 1 ≤ t) :
    IsMaxOn (fun z ↦ f z - ∑ j, μ t j * g j z) X (x t) := (isDualSubgradTraj_iff.mp h).2.1 t ht

/-- Nonnegativity of dual iterates along `IsDualSubgradTraj` for `t ≥ 1`. -/
theorem IsDualSubgradTraj.dual_nonneg (h : IsDualSubgradTraj f g X ε₀ x μ) {t : ℕ}
    (ht : 1 ≤ t) (j : κ) : 0 ≤ μ t j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with | zero => exact (isDualSubgradTraj_iff.mp h).2.2.1 j | succ k _ =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, (isDualSubgradTraj_iff.mp h).2.2.2 (k + 1)
      (by omega) j]; exact le_max_left _ _

/-- Dual update formula along `IsDualSubgradTraj` for `t ≥ 1`. -/
theorem IsDualSubgradTraj.dual_succ (h : IsDualSubgradTraj f g X ε₀ x μ) {t : ℕ}
    (ht : 1 ≤ t) (j : κ) : μ (t + 1) j = max 0 (μ t j + (ε₀ / ((t : ℝ) + 1)) * g j (x t)) :=
  (isDualSubgradTraj_iff.mp h).2.2.2 t ht j
end TrajAPI
/-- Set of constrained primal optimal points `{z ∈ X | (∀ j, g j z ≤ 0) ∧ f z = optVal}`. -/
noncomputable def primalOptSet {E κ : Type*} (f : E → ℝ) (g : κ → E → ℝ) (X : Set E) : Set E :=
  {z ∈ X | (∀ j, g j z ≤ 0) ∧ f z = sSup (f '' {w ∈ X | ∀ j, g j w ≤ 0})}

/-- Defining formula for `PaperLib.Optimization.primalOptSet`. -/
theorem primalOptSet_def {E κ : Type*} (f : E → ℝ) (g : κ → E → ℝ) (X : Set E) :
    primalOptSet f g X =
      {z ∈ X | (∀ j, g j z ≤ 0) ∧ f z = sSup (f '' {w ∈ X | ∀ j, g j w ≤ 0})} := by rfl

/-- Membership characterization for `PaperLib.Optimization.primalOptSet`. -/
@[grind =] theorem mem_primalOptSet_iff {E κ : Type*} {f : E → ℝ} {g : κ → E → ℝ}
    {X : Set E} {z : E} : z ∈ primalOptSet f g X ↔
      z ∈ X ∧ (∀ j, g j z ≤ 0) ∧ f z = sSup (f '' {w ∈ X | ∀ j, g j w ≤ 0}) := by rfl

/-! ### 3. Dual subgradient convergence -/
section DualConvergence

private lemma subseq_of_forall_exists {P : ℕ → ℕ → Prop} (h : ∀ k N : ℕ, 1 ≤ N → ∃ t ≥ N, P k t) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, 1 ≤ ψ k ∧ P k (ψ k) := by
  let ψ : ℕ → ℕ := Nat.rec (h 0 1 le_rfl).choose
    fun k p ↦ (h (k + 1) (p + 1) (by omega)).choose
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le
    (h (k + 1) (ψ k + 1) (by omega)).choose_spec.1, fun k ↦ ?_⟩
  cases k with | zero => exact (h 0 1 le_rfl).choose_spec | succ k =>
    have hs := (h (k + 1) (ψ k + 1) (by omega)).choose_spec
    have : ψ k + 1 ≤ ψ (k + 1) := hs.1; exact ⟨by omega, hs.2⟩

private lemma dual_step_sq_bound {E κ : Type*} [Fintype κ] {f : E → ℝ} {g : κ → E → ℝ}
    {X : Set E} {ε₀ C : ℝ} {x : ℕ → E} {μ : ℕ → κ → ℝ}
    (hC : ∀ z ∈ X, ∑ j : κ, (g j z) ^ 2 ≤ C) (htraj : IsDualSubgradTraj f g X ε₀ x μ)
    {u : κ → ℝ} (hu : ∀ j, 0 ≤ u j) {t : ℕ} (ht : 1 ≤ t) :
    dualDistSq (μ (t + 1)) u ≤ dualDistSq (μ t) u + 2 * (ε₀ / ((t : ℝ) + 1)) *
      ∑ j : κ, (μ t j - u j) * g j (x t) + (ε₀ / ((t : ℝ) + 1)) ^ 2 * C := by
  let α := ε₀ / ((t : ℝ) + 1); rw [dualDistSq_def, dualDistSq_def]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (by
    rw [show ∑ j, (μ t j + α * g j (x t) - u j) ^ 2 = (∑ j, (μ t j - u j) ^ 2) + 2 * α *
        ∑ j, (μ t j - u j) * g j (x t) + α ^ 2 * ∑ j, (g j (x t)) ^ 2 from by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    gcongr; exact hC (x t) (htraj.mem ht))
  rw [htraj.dual_succ ht j]; rcases le_or_gt 0 (μ t j + α * g j (x t)) with ha | ha <;>
    [rw [max_eq_right ha]; (rw [max_eq_left ha.le]; nlinarith [hu j])]

private lemma fejer_telescope_bound {E κ : Type*} [TopologicalSpace E] [Fintype κ] {f : E → ℝ}
    {g : κ → E → ℝ} {X : Set E} {ε₀ C : ℝ} {x : ℕ → E} {μ : ℕ → κ → ℝ} (hX_cp : IsCompact X)
    (hf : ContinuousOn f X) (hg : ∀ j, ContinuousOn (g j) X) (hε₀ : 0 ≤ ε₀)
    (hC : ∀ z ∈ X, ∑ j : κ, (g j z) ^ 2 ≤ C) (htraj : IsDualSubgradTraj f g X ε₀ x μ)
    {u : κ → ℝ} (hu : ∀ j, 0 ≤ u j) {N m : ℕ} (hN : 1 ≤ N) :
    dualDistSq (μ (N + m)) u + 2 * ∑ t ∈ Finset.Ico N (N + m), (ε₀ / ((t : ℝ) + 1)) *
        (lagrangianMax f g X (μ t) - lagrangianMax f g X u) ≤
      dualDistSq (μ N) u + ∑ t ∈ Finset.Ico N (N + m), (ε₀ / ((t : ℝ) + 1)) ^ 2 * C := by
  induction m with | zero => simp | succ k ih =>
    have ht : 1 ≤ N + k := by omega
    have h1 := mul_le_mul_of_nonneg_left (show ∑ j, (μ (N + k) j - u j) * g j (x (N + k)) ≤
        -(lagrangianMax f g X (μ (N + k)) - lagrangianMax f g X u) by
      have heq : ∑ j, (μ (N + k) j - u j) * g j (x (N + k)) = (f (x (N + k)) - ∑ j, u j *
          g j (x (N + k))) - (f (x (N + k)) - ∑ j, μ (N + k) j * g j (x (N + k))) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
      linarith [lagrangianMax_eq_of_isMaxOn (htraj.mem ht) (htraj.isMaxOn ht),
        le_lagrangianMax hX_cp hf hg u (htraj.mem ht)])
      (by positivity : 0 ≤ 2 * (ε₀ / (((N + k : ℕ) : ℝ) + 1)))
    rw [show N + (k + 1) = (N + k) + 1 from rfl, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega)]; linarith [dual_step_sq_bound hC htraj hu ht]

/-- **Dual subgradient convergence:** along any 1-based projected dual subgradient trajectory with
harmonic step sizes `ε₀ / (t + 1)` (`ε₀ > 0`), `μ` converges to a nonnegative dual minimizer. -/
theorem tendsto_dual_of_isDualSubgradTraj {E κ : Type*} [TopologicalSpace E] [Fintype κ]
    {f : E → ℝ} {g : κ → E → ℝ} {X : Set E} {ε₀ : ℝ} {x : ℕ → E} {μ : ℕ → κ → ℝ}
    (hX_ne : X.Nonempty) (hX_cp : IsCompact X) (hf_cont : ContinuousOn f X)
    (hg_cont : ∀ j, ContinuousOn (g j) X) (hε₀ : 0 < ε₀)
    (hmin : ∃ μStar : κ → ℝ, (∀ j, 0 ≤ μStar j) ∧
      IsMinOn (lagrangianMax f g X) {u | ∀ j, 0 ≤ u j} μStar)
    (htraj : IsDualSubgradTraj f g X ε₀ x μ) :
    ∃ μLim : κ → ℝ, (∀ j, 0 ≤ μLim j) ∧
      IsMinOn (lagrangianMax f g X) {u | ∀ j, 0 ≤ u j} μLim ∧ Tendsto μ atTop (𝓝 μLim) := by
  obtain ⟨μStar, hμStar_nn, hμStar_min⟩ := hmin; obtain ⟨C, _, hC⟩ := exists_sum_sq_le_on_compact
    hX_cp hg_cont; let err : ℕ → ℝ := fun t ↦ (ε₀ / ((t : ℝ) + 1)) ^ 2 * C
  have herr_sum : Summable err := ((((summable_nat_add_iff (k := 1) (f := fun n : ℕ ↦
    ((n : ℝ) ^ (2 : ℕ))⁻¹)).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left
    (ε₀ ^ 2 * C)).congr fun t ↦ by dsimp [err]; rw [Nat.cast_add, Nat.cast_one, div_pow]; ring)
  have hθ_min (t : ℕ) (ht : 1 ≤ t) := hμStar_min fun j ↦ htraj.dual_nonneg ht j
  have hfejer {u : κ → ℝ} (hu : ∀ j, 0 ≤ u j) (hmin_u : ∀ t, 1 ≤ t → lagrangianMax f g X u ≤
      lagrangianMax f g X (μ t)) {N m : ℕ} (hN : 1 ≤ N) : dualDistSq (μ (N + m)) u ≤
      dualDistSq (μ N) u + ∑ s ∈ Finset.Ico N (N + m), err s :=
    have hnn : 0 ≤ ∑ s ∈ Finset.Ico N (N + m), (ε₀ / ((s : ℝ) + 1)) * (lagrangianMax f g X (μ s)
        - lagrangianMax f g X u) := Finset.sum_nonneg fun s hs ↦ mul_nonneg (by positivity)
      (sub_nonneg.mpr (hmin_u s (hN.trans (Finset.mem_Ico.mp hs).1)))
    by linarith [fejer_telescope_bound hX_cp hf_cont hg_cont hε₀.le hC htraj hu hN (m := m)]
  let R : ℝ := dualDistSq (μ 1) μStar + ∑' t, err t
  obtain ⟨ψ, hψ_mono, hψ_spec⟩ := subseq_of_forall_exists (P := fun k t ↦ lagrangianMax f g X (μ t)
      - lagrangianMax f g X μStar < 1 / ((k : ℝ) + 1)) fun k N hN ↦ by
    by_contra! hge; let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hdiv : Summable fun j : ℕ ↦ ε₀ / (((N + j : ℕ) : ℝ) + 1) := summable_of_sum_range_le
      (c := (dualDistSq (μ N) μStar + ∑' t, err t) / (2 * δ)) (fun _ ↦ by positivity) fun M ↦ by
      have hlow : 2 * δ * ∑ t ∈ Finset.Ico N (N + M), ε₀ / ((t : ℝ) + 1) ≤ 2 * ∑ t ∈ Finset.Ico N
          (N + M), (ε₀ / ((t : ℝ) + 1)) * (lagrangianMax f g X (μ t) -
            lagrangianMax f g X μStar) := by
        rw [mul_assoc, Finset.mul_sum]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum
          fun t ht ↦ ?_) zero_le_two
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hge t (Finset.mem_Ico.mp ht).1)
          (by positivity)
      have hbij : ∑ i ∈ Finset.range M, ε₀ / (((N + i : ℕ) : ℝ) + 1) = ∑ t ∈ Finset.Ico N
          (N + M), ε₀ / ((t : ℝ) + 1) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      rw [hbij, le_div_iff₀ (by positivity)]
      linarith [fejer_telescope_bound hX_cp hf_cont hg_cont hε₀.le hC htraj hμStar_nn hN (m := M),
        dualDistSq_nonneg (μ (N + M)) μStar,
        herr_sum.sum_le_tsum (Finset.Ico N (N + M)) fun t _ ↦ (by positivity : 0 ≤ err t)]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (N + 1)).mp ((hdiv.mul_left
      ε₀⁻¹).congr fun j ↦ by
        rw [show ((N + j : ℕ) : ℝ) + 1 = ((j + (N + 1) : ℕ) : ℝ) by push_cast; ring]
        field_simp [hε₀.ne']))
  obtain ⟨μLim, _, ρ, hρ_mono, hρ_lim⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq
    (x := fun k ↦ μ (ψ k)) (s := Set.univ.pi fun j ↦ Set.Icc (μStar j - Real.sqrt R)
      (μStar j + Real.sqrt R)) fun k j _ ↦ by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hψ_spec k).1
        have hbd : dualDistSq (μ (ψ k)) μStar ≤ R := hm ▸ by
          linarith [hfejer hμStar_nn hθ_min le_rfl (m := m), herr_sum.sum_le_tsum
            (Finset.Ico 1 (1 + m)) fun s _ ↦ (by positivity : 0 ≤ err s)]
        have habs := Real.abs_le_sqrt ((sq_sub_le_dualDistSq _ _ j).trans hbd)
        rw [abs_sub_le_iff] at habs; exact ⟨by linarith, by linarith⟩
  have hμLim_nn (j : κ) : 0 ≤ μLim j :=
    ge_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hρ_lim)
      (Eventually.of_forall fun k ↦ htraj.dual_nonneg (hψ_spec (ρ k)).1 j)
  have hupper : Tendsto (fun k ↦ lagrangianMax f g X μStar + 1 / ((ρ k : ℝ) + 1)) atTop
      (𝓝 (lagrangianMax f g X μStar)) := by
    simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x :=
      lagrangianMax f g X μStar)).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        hρ_mono.tendsto_atTop)
  have hμLim_min : IsMinOn (lagrangianMax f g X) {u | ∀ j, 0 ≤ u j} μLim := fun u hu ↦
    (tendsto_nhds_unique ((continuous_lagrangianMax hX_ne hX_cp hf_cont
      hg_cont).continuousAt.tendsto.comp hρ_lim) (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper (fun k ↦ hθ_min _ (hψ_spec (ρ k)).1) fun k ↦ by
        dsimp only [Function.comp_apply]; linarith [(hψ_spec (ρ k)).2])).symm ▸ hμStar_min hu
  have hdist_lim : Tendsto (fun t ↦ dualDistSq (μ t) μLim) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp herr_sum.hasSum.tendsto_sum_nat.cauchySeq
      (η / 2) (half_pos hη)
    have hcont : Continuous fun u : κ → ℝ ↦ dualDistSq u μLim := by
      simp only [dualDistSq_def]; exact continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j : Continuous fun u : κ → ℝ ↦ u j).sub continuous_const).pow 2
    have hρd := hcont.continuousAt.tendsto.comp hρ_lim; rw [dualDistSq_self] at hρd
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hρd (η / 2) (half_pos hη)
    let k₀ := max K N₁; let N := ψ (ρ k₀)
    have hN_ge_N₁ : N₁ ≤ N := (le_max_right K N₁).trans ((hψ_mono.comp hρ_mono).id_le k₀)
    have hN_dist : dualDistSq (μ N) μLim < η / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (dualDistSq_nonneg _ _)] using hK k₀ (le_max_left K N₁)
    refine ⟨N, fun t ht ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualDistSq_nonneg _ _)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    have herr_tail : ∑ s ∈ Finset.Ico N (N + m), err s < η / 2 := by
      have h1 := hN₁ (N + m) (by omega) N hN_ge_N₁
      rwa [Real.dist_eq, ← eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico err
        (by omega : N ≤ N + m)), abs_of_nonneg (Finset.sum_nonneg fun s _ ↦ by positivity)] at h1
    linarith [hfejer hμLim_nn (fun s hs ↦ hμLim_min fun j ↦ htraj.dual_nonneg hs j)
      (hψ_spec (ρ k₀)).1 (m := m)]
  refine ⟨μLim, hμLim_nn, hμLim_min, tendsto_pi_nhds.mpr fun j ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using
    (Real.continuous_sqrt.tendsto 0).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hdist_lim (fun _ ↦ sq_nonneg _)
      fun t ↦ sq_sub_le_dualDistSq (μ t) μLim j)
end DualConvergence

/-! ### 4. `s^ν`-weighted ergodic primal convergence and projection uniqueness -/
section PrimalRecovery

private lemma tendsto_inv_powerWeightSum {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℕ ↦ (powerWeightSum ν t)⁻¹) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 2 * (ν + 1))).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun t ↦ inv_nonneg.mpr (powerWeightSum_nonneg ν t))
    (eventually_atTop.mpr ⟨1, fun t ht ↦ (inv_anti₀ (by positivity) ((mul_le_mul_of_nonneg_left
      ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ht)
        (by linarith))) (by positivity)).trans (powerWeightSum_ge_of_nonneg hν.le ht))).trans_eq
      (by field_simp)⟩)

private lemma tendsto_sum_Icc_rpow_div_add_one_div_powerWeightSum {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℕ ↦ (∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν / ((s : ℝ) + 1)) /
      powerWeightSum ν t) atTop (𝓝 0) := by
  have hsum_le (t : ℕ) : ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν / ((s : ℝ) + 1) ≤
      ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (ν - 1) := Finset.sum_le_sum fun s hs ↦ by
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
    exact (div_le_div_of_nonneg_left (by positivity) hs0 (by linarith)).trans_eq
      (Real.rpow_sub_one hs0.ne' ν).symm
  obtain ⟨K, _, hK_bd⟩ : ∃ K ≥ 0, ∀ t : ℕ, 1 ≤ t →
      ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (ν - 1) ≤ K * (t : ℝ) ^ ν := by
    rcases le_or_gt 1 ν with hν1 | hν1
    · refine ⟨(2 : ℝ) ^ ν / ν, by positivity, fun t ht ↦ ?_⟩
      have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have hpow : ((t : ℝ) + 1) ^ ν ≤ (2 : ℝ) ^ ν * (t : ℝ) ^ ν := by
        rw [← Real.mul_rpow zero_le_two ht0.le]; exact Real.rpow_le_rpow (by positivity)
          (by linarith [show (1 : ℝ) ≤ t by exact_mod_cast ht]) hν.le
      have h1 := sum_Icc_one_rpow_le_of_nonneg (p := ν - 1) (by linarith) t
      rw [sub_add_cancel] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))
    · refine ⟨1 + 1 / ν, by positivity, fun t ht ↦ ?_⟩
      simpa only [sub_add_cancel] using
        sum_Icc_one_rpow_le_of_neg_one_lt (p := ν - 1) (by linarith) (by linarith) ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 2 * (ν + 1) * K)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun t ↦ div_nonneg (Finset.sum_nonneg fun s _ ↦ by positivity)
      (powerWeightSum_nonneg ν t)) (eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩)
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  exact (div_le_div₀ (by positivity) ((hsum_le t).trans (hK_bd t (by omega))) (by positivity)
    (powerWeightSum_ge_of_nonneg hν.le (by omega))).trans_eq
      (by rw [Real.rpow_add ht0 ν 1, Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos ht0 _).ne'])

private lemma sum_Icc_mul_sub_eq_abp (w y : ℕ → ℝ) {a t : ℕ} (ha : a ≤ t) :
    ∑ s ∈ Finset.Icc a t, w s * (y (s + 1) - y s) = w t * y (t + 1) - w a * y a -
      ∑ s ∈ Finset.Ico a t, (w (s + 1) - w s) * y (s + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction m with | zero => simp; ring | succ k ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      ih (by omega)]; ring

private lemma tendsto_sum_Icc_rpow_mul_add_one {ν : ℝ} (hν : 0 < ν) {z : ℕ → ℝ} {zLim : ℝ}
    (hz : Tendsto z atTop (𝓝 zLim)) : Tendsto (fun t : ℕ ↦ (∑ s ∈ Finset.Icc 1 t,
      ((s : ℝ) ^ ν * ((s : ℝ) + 1)) * (z (s + 1) - z s)) / powerWeightSum ν t) atTop (𝓝 0) := by
  let w : ℕ → ℝ := fun s ↦ (s : ℝ) ^ ν * ((s : ℝ) + 1); have hw_nn (s : ℕ) : 0 ≤ w s := by
    positivity
  have hw_mono : Monotone w := monotone_nat_of_le_succ fun s ↦ mul_le_mul (Real.rpow_le_rpow
    (Nat.cast_nonneg s) (by push_cast; linarith) hν.le) (by push_cast; linarith) (by positivity)
    (by positivity)
  let B := 4 * (ν + 1); have hB : 0 < B := by positivity
  have hw_bdd (t : ℕ) (ht : 2 ≤ t) : w t / powerWeightSum ν t ≤ B := by
    have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hle1 : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by linarith [show (2 : ℝ) ≤ t by exact_mod_cast ht]
    have hw_le : w t ≤ 2 * (t : ℝ) ^ (ν + 1) := (mul_le_mul_of_nonneg_left hle1
      (by positivity)).trans_eq (by rw [Real.rpow_add ht0 ν 1, Real.rpow_one]; ring)
    exact (div_le_div₀ (by positivity) hw_le (by positivity) (powerWeightSum_ge_of_nonneg hν.le
      (by omega))).trans_eq (by field_simp [(Real.rpow_pos_of_pos ht0 _).ne']; ring)
  rw [Metric.tendsto_atTop]; intro η hη; let y : ℕ → ℝ := fun s ↦ z s - zLim
  obtain ⟨T₀', hT₀'⟩ := Metric.tendsto_atTop.mp (by simpa [y, abs_zero] using
    (hz.sub_const zLim).abs : Tendsto (fun s ↦ |y s|) atTop (𝓝 0)) (η / (4 * B)) (by positivity)
  let T₀ := max 2 T₀'; let C₀ := |∑ s ∈ Finset.Icc 1 (T₀ - 1), w s * (z (s + 1) - z s)|
  have hC₀_nn : 0 ≤ C₀ := abs_nonneg _
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp
    ((tendsto_inv_powerWeightSum hν).const_mul C₀) (η / 4) (by positivity)
  refine ⟨max T₀ T₁, fun t ht ↦ ?_⟩; have ht0 : T₀ ≤ t := (le_max_left T₀ T₁).trans ht
  have hS_pos := powerWeightSum_pos (ν := ν) (by omega : 1 ≤ t)
  have hy_tail (s : ℕ) (hs : T₀ ≤ s) : |y s| ≤ η / (4 * B) := by
    simpa [Real.dist_eq, abs_abs] using (hT₀' s ((le_max_right 2 T₀').trans hs)).le
  have hsplit : ∑ s ∈ Finset.Icc 1 t, w s * (z (s + 1) - z s) = (∑ s ∈ Finset.Icc 1 (T₀ - 1),
      w s * (z (s + 1) - z s)) + ∑ s ∈ Finset.Icc T₀ t, w s * (z (s + 1) - z s) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega)]; congr 1; ext s; simp [Finset.mem_Icc]; omega
  have hsum_tail : ∑ s ∈ Finset.Icc T₀ t, w s * (z (s + 1) - z s) = w t * y (t + 1) -
      w T₀ * y T₀ - ∑ s ∈ Finset.Ico T₀ t, (w (s + 1) - w s) * y (s + 1) := by
    rw [Finset.sum_congr rfl fun s _ ↦ show w s * (z (s + 1) - z s) = w s * (y (s + 1) - y s) by
      dsimp [y]; ring, sum_Icc_mul_sub_eq_abp w y ht0]
  have htail : |∑ s ∈ Finset.Ico T₀ t, (w (s + 1) - w s) * y (s + 1)| ≤ (η / (4 * B)) * w t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun s ↦
      (w (s + 1) - w s) * (η / (4 * B))) fun s hs ↦ ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw_mono (Nat.le_succ s)))]
      exact mul_le_mul_of_nonneg_left (hy_tail _ (by have := (Finset.mem_Ico.mp hs).1; omega))
        (sub_nonneg.mpr (hw_mono (Nat.le_succ s)))
    · rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range]; simp_rw [add_assoc]
      rw [Finset.sum_range_sub (fun i ↦ w (T₀ + i)), Nat.add_sub_of_le ht0, mul_comm]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (hw_nn T₀)) (by positivity)
  have hwt : |w t * y (t + 1)| ≤ (η / (4 * B)) * w t := by
    rw [abs_mul, abs_of_nonneg (hw_nn t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hy_tail _ (by omega)) (hw_nn t)
  have hwT : |w T₀ * y T₀| ≤ (η / (4 * B)) * w t := by
    rw [abs_mul, abs_of_nonneg (hw_nn T₀), mul_comm]
    exact (mul_le_mul_of_nonneg_right (hy_tail T₀ le_rfl) (hw_nn T₀)).trans
      (mul_le_mul_of_nonneg_left (hw_mono ht0) (by positivity))
  have hC₀_lt : C₀ < (η / 4) * powerWeightSum ν t := by
    rw [← div_lt_iff₀ hS_pos, div_eq_mul_inv]; simpa [Real.dist_eq, abs_of_nonneg hC₀_nn,
      abs_of_pos hS_pos] using hT₁ t ((le_max_right T₀ T₁).trans ht)
  have hB_lt : 3 * (η / (4 * B)) * w t ≤ (3 * η / 4) * powerWeightSum ν t := by
    rw [← div_le_iff₀ hS_pos, mul_div_assoc]; exact (mul_le_mul_of_nonneg_left (hw_bdd t
      (le_trans (le_max_left 2 T₀') ht0)) (by positivity)).trans_eq (by field_simp [hB.ne'])
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hS_pos, div_lt_iff₀ hS_pos, hsplit, hsum_tail]
  linarith [abs_add_le (∑ s ∈ Finset.Icc 1 (T₀ - 1), w s * (z (s + 1) - z s)) (w t * y (t + 1) -
    w T₀ * y T₀ - ∑ s ∈ Finset.Ico T₀ t, (w (s + 1) - w s) * y (s + 1)), abs_sub (w t * y (t + 1)
    - w T₀ * y T₀) (∑ s ∈ Finset.Ico T₀ t, (w (s + 1) - w s) * y (s + 1)),
    abs_sub (w t * y (t + 1)) (w T₀ * y T₀)]

section PrimalVars
variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

private lemma primal_feas_coord {f : E → ℝ} {g : κ → E → ℝ} {X : Set E} {ε₀ ν : ℝ}
    {x : ℕ → E} {μ : ℕ → κ → ℝ} {μLim : κ → ℝ} (hg_cvx : ∀ j, ConvexOn ℝ X (g j))
    (hε₀ : 0 < ε₀) (hν : 0 < ν) (htraj : IsDualSubgradTraj f g X ε₀ x μ)
    (hμ_lim : Tendsto μ atTop (𝓝 μLim)) (j : κ) :
    Tendsto (fun t ↦ max 0 (g j (powerErgodicAvg ν x t))) atTop (𝓝 0) := by
  have hupper := by simpa only [mul_zero, max_self, Function.comp_apply] using
    (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_sum_Icc_rpow_mul_add_one hν
      ((continuous_apply j).continuousAt.tendsto.comp hμ_lim)).const_mul ε₀⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ le_max_left _ _) (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  refine max_le_max_left 0 ?_; have hS_pos := powerWeightSum_pos (ν := ν) ht
  have hjens := (hg_cvx j).map_sum_le (fun s _ ↦ div_nonneg (Real.rpow_nonneg
    (Nat.cast_nonneg s) ν) hS_pos.le) (by rw [← Finset.sum_div, ← powerWeightSum_def,
      div_self hS_pos.ne']) fun s hs ↦ htraj.mem (Finset.mem_Icc.mp hs).1
  rw [← powerErgodicAvg_eq_sum_div ν x ht] at hjens
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hjens
  rw [← mul_div_assoc, Finset.mul_sum]; refine hjens.trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun s hs ↦ ?_) hS_pos.le)
  have hmul := mul_le_mul_of_nonneg_left (show (ε₀ / ((s : ℝ) + 1)) * g j (x s) ≤ μ (s + 1) j -
    μ s j by linarith [htraj.dual_succ (Finset.mem_Icc.mp hs).1 j, le_max_right 0 (μ s j +
      (ε₀ / ((s : ℝ) + 1)) * g j (x s))]) (by positivity : 0 ≤ ε₀⁻¹ * ((s : ℝ) ^ ν * ((s : ℝ) + 1)))
  rw [show (s : ℝ) ^ ν * g j (x s) = ε₀⁻¹ * ((s : ℝ) ^ ν * ((s : ℝ) + 1)) * ((ε₀ / ((s : ℝ) + 1))
    * g j (x s)) by field_simp [hε₀.ne']]; exact hmul.trans_eq (mul_assoc _ _ _)

private lemma primal_obj_lower_bound {f : E → ℝ} {g : κ → E → ℝ} {X : Set E} {ε₀ ν C optVal : ℝ}
    {x : ℕ → E} {μ : ℕ → κ → ℝ} {μStar : κ → ℝ} (hf_conc : ConcaveOn ℝ X f) (hε₀ : 0 < ε₀)
    (hC : ∀ z ∈ X, ∑ j : κ, (g j z) ^ 2 ≤ C)
    (hμStar_min : IsMinOn (lagrangianMax f g X) {u | ∀ j, 0 ≤ u j} μStar)
    (hstrong : lagrangianMax f g X μStar = optVal) (htraj : IsDualSubgradTraj f g X ε₀ x μ)
    {t : ℕ} (ht : 1 ≤ t) : optVal + (2 * ε₀)⁻¹ * ((∑ s ∈ Finset.Icc 1 t, ((s : ℝ) ^ ν *
      ((s : ℝ) + 1)) * (dualDistSq (μ (s + 1)) 0 - dualDistSq (μ s) 0)) / powerWeightSum ν t) -
      (C * ε₀ / 2) * ((∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν / ((s : ℝ) + 1)) /
        powerWeightSum ν t) ≤ f (powerErgodicAvg ν x t) := by
  have hS_pos := powerWeightSum_pos (ν := ν) ht
  have hjens := hf_conc.le_map_sum (fun s _ ↦ div_nonneg (Real.rpow_nonneg
    (Nat.cast_nonneg s) ν) hS_pos.le) (by rw [← Finset.sum_div, ← powerWeightSum_def,
      div_self hS_pos.ne']) fun s hs ↦ htraj.mem (Finset.mem_Icc.mp hs).1
  rw [← powerErgodicAvg_eq_sum_div ν x ht] at hjens
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hjens
  have hstep_f (s : ℕ) (hs : 1 ≤ s) : (s : ℝ) ^ ν * optVal + (2 * ε₀)⁻¹ * ((s : ℝ) ^ ν *
      ((s : ℝ) + 1) * (dualDistSq (μ (s + 1)) 0 - dualDistSq (μ s) 0)) -
      (C * ε₀ / 2) * ((s : ℝ) ^ ν / ((s : ℝ) + 1)) ≤ (s : ℝ) ^ ν * f (x s) := by
    have hθs : optVal ≤ f (x s) - ∑ j : κ, μ s j * g j (x s) :=
      (hstrong ▸ hμStar_min fun j ↦ htraj.dual_nonneg hs j).trans_eq
        (lagrangianMax_eq_of_isMaxOn (htraj.mem hs) (htraj.isMaxOn hs))
    have hnorm := dual_step_sq_bound hC htraj (u := 0) (fun _ ↦ le_rfl) hs
    simp only [sub_zero, Pi.zero_apply] at hnorm
    have hmul := mul_le_mul_of_nonneg_left (show dualDistSq (μ (s + 1)) 0 - dualDistSq (μ s) 0 -
        (ε₀ / ((s : ℝ) + 1)) ^ 2 * C ≤ 2 * (ε₀ / ((s : ℝ) + 1)) * ∑ j : κ, μ s j * g j (x s) by
      linarith) (by positivity : 0 ≤ (2 * ε₀)⁻¹ * ((s : ℝ) ^ ν * ((s : ℝ) + 1)))
    rw [mul_sub, mul_assoc, show (2 * ε₀)⁻¹ * ((s : ℝ) ^ ν * ((s : ℝ) + 1)) *
      ((ε₀ / ((s : ℝ) + 1)) ^ 2 * C) = (C * ε₀ / 2) * ((s : ℝ) ^ ν / ((s : ℝ) + 1)) by
        field_simp [hε₀.ne'], show (2 * ε₀)⁻¹ * ((s : ℝ) ^ ν * ((s : ℝ) + 1)) *
      (2 * (ε₀ / ((s : ℝ) + 1)) * ∑ j : κ, μ s j * g j (x s)) =
        (s : ℝ) ^ ν * ∑ j : κ, μ s j * g j (x s) by field_simp [hε₀.ne']] at hmul
    have hvs_f := mul_le_mul_of_nonneg_left hθs (Real.rpow_nonneg (Nat.cast_nonneg s) ν)
    rw [mul_sub] at hvs_f; linarith
  have hdiv := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.Icc 1 t) fun s hs ↦
    hstep_f s (Finset.mem_Icc.mp hs).1) hS_pos.le
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← powerWeightSum_def] at hdiv
  rw [sub_div, add_div, mul_div_cancel_left₀ _ hS_pos.ne', mul_div_assoc, mul_div_assoc] at hdiv
  exact hdiv.trans hjens

section PrimalMain
variable {f : E → ℝ} {g : κ → E → ℝ} {X : Set E} {ε₀ ν : ℝ} {x : ℕ → E} {μ : ℕ → κ → ℝ}
/-- **Ergodic primal recovery:** under dual attainment, strong duality, concavity of `f`, convexity
of `g j`, and `ν > 0`, `powerErgodicAvg ν x` achieves asymptotic feasibility, objective optimality,
and cluster inclusion in `primalOptSet f g X`. -/
theorem tendsto_powerErgodicAvg_feas_and_obj (hX_ne : X.Nonempty) (hX_cp : IsCompact X)
    (hX_cvx : Convex ℝ X) (hf_cont : ContinuousOn f X) (hf_conc : ConcaveOn ℝ X f)
    (hg_cont : ∀ j, ContinuousOn (g j) X) (hg_cvx : ∀ j, ConvexOn ℝ X (g j)) (hε₀ : 0 < ε₀)
    (hν : 0 < ν) (hmin : ∃ μStar : κ → ℝ, (∀ j, 0 ≤ μStar j) ∧
      IsMinOn (lagrangianMax f g X) {u | ∀ j, 0 ≤ u j} μStar ∧
      lagrangianMax f g X μStar = sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0}))
    (htraj : IsDualSubgradTraj f g X ε₀ x μ) :
    (∀ j, Tendsto (fun t ↦ max 0 (g j (powerErgodicAvg ν x t))) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ f (powerErgodicAvg ν x t)) atTop (𝓝 (sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0})))
      ∧ ∀ (xInf : E) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun k ↦ powerErgodicAvg ν x (φ k)) atTop (𝓝 xInf) → xInf ∈ primalOptSet f g X := by
  obtain ⟨μStar, hμStar_nn, hμStar_min, hstrong⟩ := hmin; obtain ⟨μLim, _, _, hμ_lim⟩ :=
    tendsto_dual_of_isDualSubgradTraj hX_ne hX_cp hf_cont hg_cont hε₀ ⟨μStar, hμStar_nn,
      hμStar_min⟩ htraj; obtain ⟨C, _, hC⟩ := exists_sum_sq_le_on_compact hX_cp hg_cont
  let optVal := sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0})
  have hmem_avg (t : ℕ) (ht : 1 ≤ t) : powerErgodicAvg ν x t ∈ X :=
    powerErgodicAvg_mem hX_cvx ht fun s hs ↦ htraj.mem (Finset.mem_Icc.mp hs).1
  have hfeas := primal_feas_coord hg_cvx hε₀ hν htraj hμ_lim
  have hobj : Tendsto (fun t ↦ f (powerErgodicAvg ν x t)) atTop (𝓝 optVal) := by
    have hd_lim : Tendsto (fun s ↦ dualDistSq (μ s) 0) atTop (𝓝 (dualDistSq μLim 0)) := by
      rw [dualDistSq_def]; exact tendsto_finsetSum Finset.univ fun j _ ↦
        (((continuous_apply j).continuousAt.tendsto.comp hμ_lim).sub_const 0).pow 2
    have hlower_lim : Tendsto (fun t : ℕ ↦ optVal + (2 * ε₀)⁻¹ *
        ((∑ s ∈ Finset.Icc 1 t, ((s : ℝ) ^ ν * ((s : ℝ) + 1)) *
          (dualDistSq (μ (s + 1)) 0 - dualDistSq (μ s) 0)) / powerWeightSum ν t) -
        (C * ε₀ / 2) * ((∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ν / ((s : ℝ) + 1)) /
          powerWeightSum ν t)) atTop (𝓝 optVal) := by
      simpa only [mul_zero, add_zero, sub_zero] using Tendsto.sub
        ((tendsto_const_nhds (x := optVal)).add
          ((tendsto_sum_Icc_rpow_mul_add_one hν hd_lim).const_mul (2 * ε₀)⁻¹))
        ((tendsto_sum_Icc_rpow_div_add_one_div_powerWeightSum hν).const_mul (C * ε₀ / 2))
    have hupper_lim : Tendsto (fun t ↦ optVal + ∑ j : κ, μStar j *
        max 0 (g j (powerErgodicAvg ν x t))) atTop (𝓝 optVal) := by
      simpa only [mul_zero, Finset.sum_const_zero, add_zero] using
        (tendsto_const_nhds (x := optVal)).add
          (tendsto_finsetSum Finset.univ fun j _ ↦ (hfeas j).const_mul (μStar j))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim (eventually_atTop.mpr
      ⟨1, fun t ht ↦ primal_obj_lower_bound hf_conc hε₀ hC hμStar_min hstrong htraj ht⟩)
      (eventually_atTop.mpr ⟨1, fun t ht ↦ by
        have hlag := le_lagrangianMax hX_cp hf_cont hg_cont μStar (hmem_avg t ht)
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ mul_le_mul_of_nonneg_left
          (le_max_right 0 (g j (powerErgodicAvg ν x t))) (hμStar_nn j)
        dsimp only [optVal]; linarith⟩)
  refine ⟨hfeas, hobj, fun xInf φ hφ_mono hφ_lim ↦ ?_⟩
  have hmem_ev : ∀ᶠ k in atTop, powerErgodicAvg ν x (φ k) ∈ X :=
    eventually_atTop.mpr ⟨1, fun k hk ↦ hmem_avg (φ k) (hk.trans (hφ_mono.id_le k))⟩
  have hxInf_mem : xInf ∈ X := hX_cp.isClosed.mem_of_tendsto hφ_lim hmem_ev
  have hφ_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim hmem_ev
  exact ⟨hxInf_mem, fun j ↦ le_of_max_le_right (tendsto_nhds_unique
    ((continuous_const.max continuous_id).continuousAt.tendsto.comp ((hg_cont j xInf
      hxInf_mem).tendsto.comp hφ_within)) ((hfeas j).comp hφ_mono.tendsto_atTop)).le,
    tendsto_nhds_unique ((hf_cont xInf hxInf_mem).tendsto.comp hφ_within)
      (hobj.comp hφ_mono.tendsto_atTop)⟩

/-- **Projection uniqueness:** if `π : E → F` is continuous on `X` and constant `= v₀` on
`primalOptSet f g X`, then `π (powerErgodicAvg ν x t)` converges to `v₀`. -/
theorem tendsto_comp_powerErgodicAvg_of_eqOn {F : Type*} [TopologicalSpace F] {π : E → F}
    {v₀ : F} (hX_ne : X.Nonempty) (hX_cp : IsCompact X) (hX_cvx : Convex ℝ X)
    (hf_cont : ContinuousOn f X) (hf_conc : ConcaveOn ℝ X f) (hg_cont : ∀ j, ContinuousOn (g j) X)
    (hg_cvx : ∀ j, ConvexOn ℝ X (g j)) (hε₀ : 0 < ε₀) (hν : 0 < ν)
    (hmin : ∃ μStar : κ → ℝ, (∀ j, 0 ≤ μStar j) ∧
      IsMinOn (lagrangianMax f g X) {u | ∀ j, 0 ≤ u j} μStar ∧
      lagrangianMax f g X μStar = sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0}))
    (htraj : IsDualSubgradTraj f g X ε₀ x μ)
    (hπ_cont : ContinuousOn π X) (hπ_const : ∀ z ∈ primalOptSet f g X, π z = v₀) :
    Tendsto (fun t ↦ π (powerErgodicAvg ν x t)) atTop (𝓝 v₀) := by
  by_contra hnot; obtain ⟨U, hU_nhds, hU_freq⟩ :=
    Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨φ, hφ_mono, hφ_spec⟩ := subseq_of_forall_exists (P := fun _ t ↦ π (powerErgodicAvg ν x t)
    ∉ U) fun _ N _ ↦ Filter.frequently_atTop.mp hU_freq N
  have hmem_φ (k : ℕ) : powerErgodicAvg ν x (φ k) ∈ X :=
    powerErgodicAvg_mem hX_cvx (hφ_spec k).1 fun s hs ↦ htraj.mem (Finset.mem_Icc.mp hs).1
  obtain ⟨xInf, hxInf_mem, ρ, hρ_mono, hρ_lim⟩ := hX_cp.tendsto_subseq hmem_φ
  have hπ_lim : Tendsto (fun k ↦ π (powerErgodicAvg ν x (φ (ρ k)))) atTop (𝓝 v₀) :=
    hπ_const xInf ((tendsto_powerErgodicAvg_feas_and_obj hX_ne hX_cp hX_cvx hf_cont hf_conc hg_cont
      hg_cvx hε₀ hν hmin htraj).2.2 xInf (φ ∘ ρ) (hφ_mono.comp hρ_mono) hρ_lim) ▸
      (hπ_cont xInf hxInf_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ hρ_lim (Eventually.of_forall fun k ↦ hmem_φ (ρ k)))
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hπ_lim.eventually hU_nhds)
  exact (hφ_spec (ρ k)).2 (hk k le_rfl)

/-- **Singleton-optimum convergence:** if `primalOptSet f g X ⊆ {xStar}`, then
`powerErgodicAvg ν x` converges pointwise to `xStar`. -/
theorem tendsto_powerErgodicAvg_of_unique_opt {xStar : E} (hX_ne : X.Nonempty)
    (hX_cp : IsCompact X) (hX_cvx : Convex ℝ X) (hf_cont : ContinuousOn f X)
    (hf_conc : ConcaveOn ℝ X f) (hg_cont : ∀ j, ContinuousOn (g j) X)
    (hg_cvx : ∀ j, ConvexOn ℝ X (g j)) (hε₀ : 0 < ε₀) (hν : 0 < ν)
    (hmin : ∃ μStar : κ → ℝ, (∀ j, 0 ≤ μStar j) ∧
      IsMinOn (lagrangianMax f g X) {u | ∀ j, 0 ≤ u j} μStar ∧
      lagrangianMax f g X μStar = sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0}))
    (htraj : IsDualSubgradTraj f g X ε₀ x μ) (huniq : ∀ z ∈ primalOptSet f g X, z = xStar) :
    Tendsto (powerErgodicAvg ν x) atTop (𝓝 xStar) :=
  tendsto_comp_powerErgodicAvg_of_eqOn hX_ne hX_cp hX_cvx hf_cont hf_conc hg_cont hg_cvx
    hε₀ hν hmin htraj continuousOn_id huniq
end PrimalMain
end PrimalVars
end PrimalRecovery

/-! ### 5. Base-case and non-uniqueness sharpness witnesses -/
section Witnesses

private lemma isCompact_fin2_box (a b : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc a b} :=
  (show {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc a b} =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm '' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc a b) by
    ext z; exact ⟨fun hz ↦ ⟨WithLp.ofLp z, fun i _ ↦ by fin_cases i <;> [exact hz.1; exact hz.2],
      rfl⟩, fun ⟨w, hw, h⟩ ↦ h ▸ ⟨hw 0 (Set.mem_univ _), hw 1 (Set.mem_univ _)⟩⟩) ▸
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

private lemma convex_fin2_box (a b : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc a b} :=
  fun _ hu _ hv _ _ ha hb hab ↦
    ⟨convex_Icc a b hu.1 hv.1 ha hb hab, convex_Icc a b hu.2 hv.2 ha hb hab⟩

/-- **Unique-optimum convergence witness on `EuclideanSpace ℝ (Fin 2)`:** for every `ν > 0`,
`-((z 0 - 2)^2 + (z 1)^2)` on `[0, 2]^2` subject to `z 0 - 1 ≤ 0` has unique optimum `(1, 0)`
and converging `s^ν`-ergodic averages. -/
private theorem exists_fin2_uniqueOpt_powerErgodicAvg_witness {ν : ℝ} (hν : 0 < ν) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (μ : ℕ → Fin 1 → ℝ) (xStar : EuclideanSpace ℝ (Fin 2)),
      X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ ContinuousOn f X ∧ ConcaveOn ℝ X f ∧
      (∀ j, ContinuousOn (g j) X) ∧ (∀ j, ConvexOn ℝ X (g j)) ∧
      (∃ μStar : Fin 1 → ℝ, (∀ j, 0 ≤ μStar j) ∧
        IsMinOn (lagrangianMax f g X) {u | ∀ j, 0 ≤ u j} μStar ∧
        lagrangianMax f g X μStar = sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0})) ∧
      IsDualSubgradTraj f g X 1 x μ ∧ primalOptSet f g X = {xStar} ∧
      Tendsto (powerErgodicAvg ν x) atTop (𝓝 xStar) := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Set.Icc 0 2 ∧ z 1 ∈ Set.Icc 0 2}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -((z 0 - 2) ^ 2 + (z 1) ^ 2)
  let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦ z 0 - 1
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]; let μStar : Fin 1 → ℝ := fun _ ↦ 2
  have hxStar : xStar ∈ X := by simp [X, xStar]
  have hXc := isCompact_fin2_box 0 2; have hX_cvx := convex_fin2_box 0 2
  have hf_cont : ContinuousOn f X := ContinuousOn.neg (((((EuclideanSpace.proj (𝕜 := ℝ)
    0).continuous.sub continuous_const).pow 2).add ((EuclideanSpace.proj (𝕜 := ℝ)
      1).continuous.pow 2)).continuousOn)
  have hf_conc : ConcaveOn ℝ X f := ⟨hX_cvx, fun u _ v _ a b ha hb hab ↦ by
    have hsq (p q : ℝ) : (a * p + b * q) ^ 2 ≤ a * p ^ 2 + b * q ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p - q)), show a * p ^ 2 + b * q ^ 2 -
        (a * p + b * q) ^ 2 = a * b * (p - q) ^ 2 by rw [show b = 1 - a by linarith]; ring]
    have h0 := hsq (u 0 - 2) (v 0 - 2)
    rw [show a * (u 0 - 2) + b * (v 0 - 2) = a * u 0 + b * v 0 - 2 by linarith] at h0
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [hsq (u 1) (v 1)]⟩
  have hg_cont (j : Fin 1) : ContinuousOn (g j) X :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const).continuousOn
  have hg_cvx (j : Fin 1) : ConvexOn ℝ X (g j) := ⟨hX_cvx, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  have hfx : f xStar = -1 := by simp [f, xStar]; norm_num
  have hfeas : xStar ∈ {z ∈ X | ∀ j, g j z ≤ 0} := ⟨hxStar, fun _ ↦ by simp [g, xStar]⟩
  have hopt : sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0}) = -1 :=
    have hub : ∀ y ∈ f '' {z ∈ X | ∀ j, g j z ≤ 0}, y ≤ -1 := fun _ ⟨z, ⟨_, hzg⟩, h⟩ ↦ h ▸ by
      have h0 : z 0 ≤ 1 := by simpa [g] using hzg 0
      dsimp [f]; nlinarith [sq_nonneg (z 1), sq_nonneg (z 0 - 1)]
    le_antisymm (csSup_le ⟨-1, xStar, hfeas, hfx⟩ hub) (le_csSup ⟨-1, hub⟩ ⟨xStar, hfeas, hfx⟩)
  have hmax (z : EuclideanSpace ℝ (Fin 2)) (_ : z ∈ X) : f z - ∑ j, μStar j * g j z ≤
      f xStar - ∑ j, μStar j * g j xStar := by
    simp only [Fin.sum_univ_one, f, g, μStar, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1)]
  have hmin : ∃ μS : Fin 1 → ℝ, (∀ j, 0 ≤ μS j) ∧ IsMinOn (lagrangianMax f g X)
      {u | ∀ j, 0 ≤ u j} μS ∧ lagrangianMax f g X μS = sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0}) :=
    have hθ : lagrangianMax f g X μStar = -1 := by
      rw [lagrangianMax_eq_of_isMaxOn hxStar hmax]; simp [f, g, μStar, xStar]; norm_num
    ⟨μStar, fun _ ↦ by norm_num, fun u _ ↦ (by rw [hθ]; simp [f, g, xStar]; norm_num :
      lagrangianMax f g X μStar ≤ f xStar - ∑ j, u j * g j xStar).trans
        (le_lagrangianMax hXc hf_cont hg_cont u hxStar), hθ.trans hopt.symm⟩
  have htraj : IsDualSubgradTraj f g X 1 (fun _ ↦ xStar) (fun _ ↦ μStar) :=
    ⟨fun _ _ ↦ hxStar, fun _ _ ↦ hmax, fun _ ↦ by norm_num, fun _ _ _ ↦ by simp [g, xStar, μStar]⟩
  have hopt_set : primalOptSet f g X = {xStar} := by
    ext z; rw [mem_primalOptSet_iff, hopt, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hzg, hfz⟩ ↦ ?_, fun h ↦ h ▸ ⟨hxStar, hfeas.2, hfx⟩⟩
    have h0 : z 0 ≤ 1 := by simpa [g] using hzg 0
    dsimp [f] at hfz; have hz0 : z 0 = 1 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 0 - 1)]
    have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 1)]
    ext i; fin_cases i <;> simp [xStar, hz0, hz1]
  exact ⟨X, f, g, fun _ ↦ xStar, fun _ ↦ μStar, xStar, ⟨xStar, hxStar⟩, hXc, hX_cvx, hf_cont,
    hf_conc, hg_cont, hg_cvx, hmin, htraj, hopt_set, tendsto_powerErgodicAvg_of_unique_opt
      ⟨xStar, hxStar⟩ hXc hX_cvx hf_cont hf_conc hg_cont hg_cvx one_pos hν hmin htraj fun z hz ↦
      by simpa [hopt_set] using hz⟩

private lemma fin2_osc_log_bounds (k : ℕ) :
    let c : ℕ → ℝ := fun s ↦ if Nat.log 2 s % 2 = 0 then 1 else 0
    (3 / 4 : ℝ) ≤ (∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * k + 1) - 1), (s : ℝ) * c s) /
        ∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * k + 1) - 1), (s : ℝ) ∧
      (∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * k + 2) - 1), (s : ℝ) * c s) /
        ∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * k + 2) - 1), (s : ℝ) < 1 / 4 := by
  intro c
  have hsum (n : ℕ) : ∑ s ∈ Finset.Icc 1 n, (s : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    induction n with | zero => simp | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  have hsplit (h : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) : ∑ s ∈ Finset.Icc 1 (2 * M - 1), h s =
      (∑ s ∈ Finset.Icc 1 (M - 1), h s) + ∑ s ∈ Finset.Icc M (2 * M - 1), h s := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega)]; congr 1; ext s; simp [Finset.mem_Icc]; omega
  have hlog (m s : ℕ) (hlo : 2 ^ m ≤ s) (hhi : s < 2 ^ (m + 1)) : Nat.log 2 s = m :=
    have hs0 : s ≠ 0 := by have := Nat.one_le_two_pow (n := m); omega
    Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow one_lt_two hs0).mpr hhi))
      ((Nat.le_log_iff_pow_le one_lt_two hs0).mpr hlo)
  have h2M (M : ℕ) (hM : 1 ≤ M) : ∑ s ∈ Finset.Icc 1 (2 * M - 1), (s : ℝ) =
      (2 * (M : ℝ) - 1) * (M : ℝ) := by rw [hsum, Nat.cast_sub (by omega)]; push_cast; ring
  have hM1 (M : ℕ) (hM : 1 ≤ M) : ∑ s ∈ Finset.Icc 1 (M - 1), (s : ℝ) =
      ((M : ℝ) - 1) * (M : ℝ) / 2 := by rw [hsum, Nat.cast_sub hM, Nat.cast_one]; ring
  refine ⟨?_, ?_⟩
  · let M := 2 ^ (2 * k); have h1 : 1 ≤ M := Nat.one_le_two_pow
    have hMc : (1 : ℝ) ≤ M := by exact_mod_cast h1
    rw [show 2 ^ (2 * k + 1) = 2 * M by dsimp [M]; ring, h2M M h1, le_div_iff₀ (by nlinarith)]
    have hlow : ∑ s ∈ Finset.Icc M (2 * M - 1), (s : ℝ) ≤ ∑ s ∈ Finset.Icc 1 (2 * M - 1),
        (s : ℝ) * c s := (Finset.sum_congr rfl fun s hs ↦ by
      rw [Finset.mem_Icc] at hs; simp [c, hlog (2 * k) s hs.1 (by omega)]).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
        fun s _ _ ↦ by dsimp [c]; split_ifs <;> positivity)
    have hs := hsplit (fun s ↦ (s : ℝ)) h1; rw [h2M M h1, hM1 M h1] at hs; linarith
  · let M := 2 ^ (2 * k + 1); have h1 : 1 ≤ M := Nat.one_le_two_pow
    have hMc : (1 : ℝ) ≤ M := by exact_mod_cast h1
    rw [show 2 ^ (2 * k + 2) = 2 * M by dsimp [M]; ring, h2M M h1, div_lt_iff₀ (by nlinarith)]
    have hs := hsplit (fun s ↦ (s : ℝ) * c s) h1
    have ht0 : ∑ s ∈ Finset.Icc M (2 * M - 1), (s : ℝ) * c s = 0 := Finset.sum_eq_zero fun s hs ↦
      by rw [Finset.mem_Icc] at hs; simp [c, hlog (2 * k + 1) s hs.1 (by omega)]
    have hhd : ∑ s ∈ Finset.Icc 1 (M - 1), (s : ℝ) * c s ≤ ∑ s ∈ Finset.Icc 1 (M - 1), (s : ℝ) :=
      Finset.sum_le_sum fun s _ ↦ by dsimp [c]; split_ifs <;> linarith
    rw [ht0, add_zero] at hs; rw [hM1 M h1] at hhd; nlinarith

/-- **Non-uniqueness sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`:** on `[0, 1]^2` with
`f z = z 1`, `g 0 z = z 1`, and `g 1 z = z 0 + z 1 - 1`, `μ t ≡ (1, 0)` stays constant at
`μStar`, yet `primalOptSet` is non-singleton and `powerErgodicAvg 1 x` fails to converge. -/
private theorem exists_fin2_nonUnique_oscillating_powerErgodicAvg_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (μ : ℕ → Fin 2 → ℝ),
      X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ ContinuousOn f X ∧ ConcaveOn ℝ X f ∧
      (∀ j, ContinuousOn (g j) X) ∧ (∀ j, ConvexOn ℝ X (g j)) ∧
      (∃ μStar : Fin 2 → ℝ, (∀ j, 0 ≤ μStar j) ∧
        IsMinOn (lagrangianMax f g X) {u | ∀ j, 0 ≤ u j} μStar ∧
        lagrangianMax f g X μStar = sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0}) ∧
        ∀ t ≥ 1, μ t = μStar) ∧
      IsDualSubgradTraj f g X 1 x μ ∧
      (∃ a ∈ primalOptSet f g X, ∃ b ∈ primalOptSet f g X, a ≠ b) ∧
      (∀ k : ℕ, (3 / 4 : ℝ) ≤ (powerErgodicAvg 1 x (2 ^ (2 * k + 1) - 1)) 0 ∧
        (powerErgodicAvg 1 x (2 ^ (2 * k + 2) - 1)) 0 < 1 / 4) ∧
      ¬ ∃ xLim : EuclideanSpace ℝ (Fin 2), Tendsto (powerErgodicAvg 1 x) atTop (𝓝 xLim) := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Set.Icc 0 1 ∧ z 1 ∈ Set.Icc 0 1}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j z ↦ if j.val = 0 then z 1 else z 0 + z 1 - 1
  let μStar : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 else 0
  let c : ℕ → ℝ := fun s ↦ if Nat.log 2 s % 2 = 0 then 1 else 0
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![c s, 0]
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp0 : p0 ∈ X := by simp [X, p0]
  have hp1 : p1 ∈ X := by simp [X, p1]
  have hXc := isCompact_fin2_box 0 1; have hX_cvx := convex_fin2_box 0 1
  have hf_cont : ContinuousOn f X := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousOn
  have hf_conc : ConcaveOn ℝ X f := ⟨hX_cvx, fun _ _ _ _ _ _ _ _ _ ↦ by simp [f]⟩
  have hg_cont (j : Fin 2) : ContinuousOn (g j) X := by
    fin_cases j <;> [simpa [g] using (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousOn;
      (dsimp [g]; exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).sub continuous_const).continuousOn)]
  have hg_cvx (j : Fin 2) : ConvexOn ℝ X (g j) := ⟨hX_cvx, fun u _ v _ a b _ _ hab ↦ by
    fin_cases j <;> simp only [g, ↓reduceIte, Nat.one_ne_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] <;> linarith⟩
  have hp0_feas : p0 ∈ {z ∈ X | ∀ j, g j z ≤ 0} := ⟨hp0, fun j ↦ by fin_cases j <;> simp [g, p0]⟩
  have hopt : sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0}) = 0 :=
    have hub : ∀ y ∈ f '' {z ∈ X | ∀ j, g j z ≤ 0}, y ≤ 0 := fun _ ⟨z, ⟨_, hzg⟩, h⟩ ↦ h ▸ by
      simpa [f, g] using hzg 0
    le_antisymm (csSup_le ⟨0, p0, hp0_feas, by simp [f, p0]⟩ hub)
      (le_csSup ⟨0, hub⟩ ⟨p0, hp0_feas, by simp [f, p0]⟩)
  have hslice (z : EuclideanSpace ℝ (Fin 2)) : f z - ∑ j, μStar j * g j z = 0 := by
    rw [Fin.sum_univ_two]; simp [f, g, μStar]
  have hmin : ∃ μS : Fin 2 → ℝ, (∀ j, 0 ≤ μS j) ∧ IsMinOn (lagrangianMax f g X)
      {u | ∀ j, 0 ≤ u j} μS ∧ lagrangianMax f g X μS = sSup (f '' {z ∈ X | ∀ j, g j z ≤ 0}) ∧
      ∀ t ≥ 1, (fun _ ↦ μStar) t = μS :=
    have hθ : lagrangianMax f g X μStar = 0 := (lagrangianMax_eq_of_isMaxOn hp0 fun z _ ↦
      show f z - ∑ j, μStar j * g j z ≤ f p0 - ∑ j, μStar j * g j p0 by
        rw [hslice, hslice]).trans (hslice p0)
    ⟨μStar, fun j ↦ by fin_cases j <;> norm_num [μStar], fun u hu ↦ by
      have h0 : f p0 - ∑ j, u j * g j p0 = u 1 := by rw [Fin.sum_univ_two]; simp [f, g, p0]
      exact (by linarith [hu 1] : lagrangianMax f g X μStar ≤ f p0 - ∑ j, u j * g j p0).trans
        (le_lagrangianMax hXc hf_cont hg_cont u hp0), by rw [hθ, hopt], fun _ _ ↦ rfl⟩
  have htraj : IsDualSubgradTraj f g X 1 x (fun _ ↦ μStar) :=
    ⟨fun s _ ↦ ⟨by simpa [x] using (by dsimp [c]; split_ifs <;> norm_num : c s ∈ Set.Icc 0 1),
      by simp [x]⟩, fun s _ z _ ↦ show f z - ∑ j, μStar j * g j z ≤ f (x s) - ∑ j, μStar j *
        g j (x s) by rw [hslice, hslice], fun j ↦ by fin_cases j <;> norm_num [μStar],
      fun s _ j ↦ by
        fin_cases j
        · simp [g, x, μStar]
        · by_cases hlog : Nat.log 2 s % 2 = 0
          · simp [g, x, μStar, c, hlog]
          · suffices (0 : ℝ) ≤ (s : ℝ) + 1 by simpa [g, x, μStar, c, hlog]
            positivity⟩
  have hcoord0 (t : ℕ) (ht : 1 ≤ t) : (powerErgodicAvg 1 x t) 0 =
      (∑ s ∈ Finset.Icc 1 t, (s : ℝ) * c s) / ∑ s ∈ Finset.Icc 1 t, (s : ℝ) := by
    have hS : powerWeightSum 1 t = ∑ s ∈ Finset.Icc 1 t, (s : ℝ) :=
      (powerWeightSum_def 1 t).trans (Finset.sum_congr rfl fun s _ ↦ Real.rpow_one _)
    change (EuclideanSpace.projₗ 0) (powerErgodicAvg 1 x t) = _
    rw [powerErgodicAvg_of_pos 1 x ht, hS, map_smul, map_sum, smul_eq_mul, div_eq_mul_inv, mul_comm]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, smul_eq_mul, Real.rpow_one]; rfl
  have hosc (k : ℕ) : (3 / 4 : ℝ) ≤ (powerErgodicAvg 1 x (2 ^ (2 * k + 1) - 1)) 0 ∧
      (powerErgodicAvg 1 x (2 ^ (2 * k + 2) - 1)) 0 < 1 / 4 := by
    rw [hcoord0 _ (Nat.le_sub_of_add_le (Nat.one_lt_two_pow (by omega))),
      hcoord0 _ (Nat.le_sub_of_add_le (Nat.one_lt_two_pow (by omega)))]
    exact fin2_osc_log_bounds k
  refine ⟨X, f, g, x, fun _ ↦ μStar, ⟨p0, hp0⟩, hXc, hX_cvx, hf_cont, hf_conc, hg_cont, hg_cvx,
    hmin, htraj, ⟨p0, by rw [mem_primalOptSet_iff, hopt]; exact ⟨hp0, hp0_feas.2, by simp [f, p0]⟩,
      p1, by rw [mem_primalOptSet_iff, hopt]; exact ⟨hp1, fun j ↦ by fin_cases j <;>
        simp [g, p1], by simp [f, p1]⟩, fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        simp [p0, p1] at this⟩, hosc, ?_⟩
  rintro ⟨xLim, hlim⟩
  have hsub (m : ℕ → ℕ) (hm : ∀ k, k ≤ m k) : Tendsto (fun k ↦ (powerErgodicAvg 1 x (m k)) 0)
      atTop (𝓝 (xLim 0)) := (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.tendsto xLim).comp
        hlim).comp (tendsto_atTop_mono hm tendsto_id)
  linarith [ge_of_tendsto (hsub _ fun k ↦ by have := Nat.lt_two_pow_self (n := 2 * k + 1); omega)
      (Eventually.of_forall fun k ↦ (hosc k).1),
    le_of_tendsto (hsub _ fun k ↦ by have := Nat.lt_two_pow_self (n := 2 * k + 2); omega)
      (Eventually.of_forall fun k ↦ (hosc k).2.le)]

end Witnesses
end PaperLib.Optimization
