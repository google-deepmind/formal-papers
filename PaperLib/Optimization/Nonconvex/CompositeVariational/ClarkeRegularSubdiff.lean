/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AsymptoticFunction
public import PaperLib.Optimization.VariationalAnalysis.DirectionalLipschitz
public import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Composite Variational Programs, Attentive Convergence, and Subdifferential Calculus

Foundational definitions, smooth augmented-Lagrangian penalty calculus, and Mordukhovich limiting
subdifferential rules for constrained composite optimization programs of the form
$$\min_{x \in \mathbb{R}^n} f(x) + \varphi(x) \quad \text{s.t.} \quad g(x) \le 0, \quad h(x) = 0,$$
where $f$, $g$, and $h$ are continuously differentiable ($C^1$) and $\varphi$ is locally Lipschitz.
All results are stated over canonical `Mathlib` and `VariationalAnalysis` carriers (`v⁺`,
`effectiveDomain`, `IsProperPotential`, `nhdsAttentive`, `innerFrechetSubdiff`,
`innerLimitingSubdiff`) and proved under standard Lean axioms.

## Main declarations

### `Optimization`
- `Optimization.CompositeProgram`: constrained composite optimization program on
  `EuclideanSpace ℝ (Fin n)` with `m` inequality constraints and `p` equality constraints.
- `Optimization.CompositeProgram.IsRegular`, `Optimization.CompositeProgram.IsFeasible`,
  `Optimization.CompositeProgram.feasibleSet`, `Optimization.CompositeProgram.activeSet`:
  standing $C^1$ plus locally Lipschitz regularity, feasibility, feasible region, and active
  inequality index set.
- `Optimization.norm_posPart_sub_le`, `Optimization.norm_posPart_le`, `Optimization.l0Scalar`:
  nonexpansiveness of the nonnegative-orthant projection `v ↦ v⁺` and scalar counting indicator.
- `Optimization.contDiff_euclideanSpace_iff`, `Optimization.hasDerivAt_half_posPart_sq`,
  `Optimization.contDiff_half_posPart_sq`, `Optimization.hasGradientAt_comp_real`,
  `Optimization.hasGradientAt_sum`, `Optimization.hasGradientAt_inner_const_left`,
  `Optimization.contDiff_and_hasGradientAt_augIneq`,
  `Optimization.contDiff_and_hasGradientAt_augEq`: $C^1$ regularity and exact gradients for
  augmented-Lagrangian inequality and equality penalty terms.
- `Optimization.exists_nontrivial_compositeProgram`, `Optimization.not_isFeasible_of_gt_zero`:
  non-degenerate joint inhabitation and negative feasibility witnesses.

### `VariationalAnalysis`
- `VariationalAnalysis.ne_top_of_mem_effectiveDomain`,
  `VariationalAnalysis.IsProperPotential.ne_bot_and_ne_top_of_mem`,
  `VariationalAnalysis.TendstoAttentive`,
  `VariationalAnalysis.tendstoAttentive_iff_tendsto_nhdsAttentive`:
  finiteness helpers on `effectiveDomain` / `IsProperPotential` and sequential $\varphi$-attentive
  convergence bridged to `nhdsAttentive` and `.toReal`.
- `VariationalAnalysis.mem_innerFrechetSubdiff_iff_liminf`,
  `VariationalAnalysis.fermat_rule_frechet`, `VariationalAnalysis.fermat_rule_limiting`,
  `VariationalAnalysis.fermat_rule`: primal $\liminf$ characterization of the Fréchet
  subdifferential and generalized Fermat optimality rules.
- `VariationalAnalysis.IsEpsStationary`, `VariationalAnalysis.IsEpsStationaryReal`,
  `VariationalAnalysis.isEpsStationary_coe_iff`: Mordukhovich $\varepsilon$-stationarity for
  extended-real and real-valued functions.
- `VariationalAnalysis.innerLimitingSubdiff_eq_limsup_attentive`,
  `VariationalAnalysis.innerFrechetSubdiff_add_coe`,
  `VariationalAnalysis.innerLimitingSubdiff_add_coe`,
  `VariationalAnalysis.innerLimitingSubdiff_add_coe_of_contDiffAt`,
  `VariationalAnalysis.norm_le_of_mem_innerLimitingSubdiff_real`,
  `VariationalAnalysis.norm_le_of_mem_innerLimitingSubdiff`: graph robustness under attentive
  convergence, smooth sum rules, and local Lipschitz subgradient norm bounds.
- `VariationalAnalysis.exists_nontrivial_isEpsStationary`,
  `VariationalAnalysis.not_isEpsStationary_of_not_mem_effectiveDomain`,
  `VariationalAnalysis.not_mem_innerLimitingSubdiff_of_gt_lipschitz`: non-vacuity and sharpness
  witnesses for $\varepsilon$-stationarity and Lipschitz subgradient bounds.

## References

* Christian Kanzow, Jannis Krüger, *Convergence of the Safeguarded Augmented Lagrangian Method
  under the Polyak-Lojasiewicz constraint qualification for Constrained Composite Optimization*,
  arXiv:2606.25567 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set InnerProductSpace VariationalAnalysis
open scoped Topology Gradient

namespace Optimization

/-! ### Constrained Composite Optimization Problems -/

/-- A constrained composite optimization program on `ℝ^n` with `m` inequality constraints
`g(x) ≤ 0` and `p` equality constraints `h(x) = 0`. -/
@[ext]
structure CompositeProgram (n m p : ℕ) where
  /-- Smooth objective term `f : ℝ^n → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonsmooth objective term `φ : ℝ^n → ℝ`. -/
  φ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint map `g : ℝ^n → ℝ^m`. -/
  g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- Equality constraint map `h : ℝ^n → ℝ^p`. -/
  h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)

namespace CompositeProgram

variable {n m p : ℕ}

/-- Standing regularity assumptions: `f`, `g`, `h` are `C^1` and `φ` is locally Lipschitz. -/
@[expose] def IsRegular (P : CompositeProgram n m p) : Prop :=
  ContDiff ℝ 1 P.f ∧ ContDiff ℝ 1 P.g ∧ ContDiff ℝ 1 P.h ∧ LocallyLipschitz P.φ

/-- Definitional unfolding of `CompositeProgram.IsRegular`. -/
theorem isRegular_def (P : CompositeProgram n m p) :
    P.IsRegular =
      (ContDiff ℝ 1 P.f ∧ ContDiff ℝ 1 P.g ∧ ContDiff ℝ 1 P.h ∧ LocallyLipschitz P.φ) := rfl

/-- Characterization of `CompositeProgram.IsRegular`. -/
@[simp, grind =]
theorem isRegular_iff {P : CompositeProgram n m p} :
    P.IsRegular ↔
      ContDiff ℝ 1 P.f ∧ ContDiff ℝ 1 P.g ∧ ContDiff ℝ 1 P.h ∧ LocallyLipschitz P.φ := Iff.rfl

/-- Smoothness (`C^1`) of the smooth objective term `P.f` under `P.IsRegular`. -/
theorem IsRegular.contDiff_f {P : CompositeProgram n m p} (hP : P.IsRegular) :
    ContDiff ℝ 1 P.f := hP.1

/-- Smoothness (`C^1`) of the inequality constraint map `P.g` under `P.IsRegular`. -/
theorem IsRegular.contDiff_g {P : CompositeProgram n m p} (hP : P.IsRegular) :
    ContDiff ℝ 1 P.g := hP.2.1

/-- Smoothness (`C^1`) of the equality constraint map `P.h` under `P.IsRegular`. -/
theorem IsRegular.contDiff_h {P : CompositeProgram n m p} (hP : P.IsRegular) :
    ContDiff ℝ 1 P.h := hP.2.2.1

/-- Local Lipschitz continuity of the nonsmooth objective term `P.φ` under `P.IsRegular`. -/
theorem IsRegular.locallyLipschitz_φ {P : CompositeProgram n m p} (hP : P.IsRegular) :
    LocallyLipschitz P.φ := hP.2.2.2

/-- Feasibility of `x` for `P`: `g_i(x) ≤ 0` for all `i` and `h(x) = 0`. -/
@[expose] def IsFeasible (P : CompositeProgram n m p) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m, P.g x i ≤ 0) ∧ P.h x = 0

/-- Definitional unfolding of `CompositeProgram.IsFeasible`. -/
theorem isFeasible_def (P : CompositeProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = ((∀ i : Fin m, P.g x i ≤ 0) ∧ P.h x = 0) := rfl

/-- Characterization of `CompositeProgram.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff {P : CompositeProgram n m p} {x : EuclideanSpace ℝ (Fin n)} :
    P.IsFeasible x ↔ (∀ i : Fin m, P.g x i ≤ 0) ∧ P.h x = 0 := Iff.rfl

/-- The feasible set `{x | P.IsFeasible x}` of `P`. -/
@[expose] def feasibleSet (P : CompositeProgram n m p) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsFeasible x}

/-- Definitional unfolding of `CompositeProgram.feasibleSet`. -/
theorem feasibleSet_def (P : CompositeProgram n m p) :
    P.feasibleSet = {x | P.IsFeasible x} := rfl

/-- Membership characterization for `CompositeProgram.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {P : CompositeProgram n m p} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- Active inequality constraint index set `{i | P.g x i = 0}` at `x`. -/
@[expose] noncomputable def activeSet (P : CompositeProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ P.g x i = 0) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `CompositeProgram.activeSet`. -/
theorem activeSet_def (P : CompositeProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.activeSet x = @Finset.filter (Fin m) (fun i ↦ P.g x i = 0) (Classical.decPred _)
      Finset.univ := rfl

/-- Membership characterization for `CompositeProgram.activeSet`. -/
@[simp, grind =]
theorem mem_activeSet_iff {P : CompositeProgram n m p} {x : EuclideanSpace ℝ (Fin n)}
    {i : Fin m} : i ∈ P.activeSet x ↔ P.g x i = 0 := by
  classical
  simp [activeSet]

end CompositeProgram

/-! ### Orthant Projection Bounds and Counting Indicator -/

/-- Nonexpansiveness of the nonnegative-orthant projection `v ↦ v⁺` on `ℝ^k`. -/
theorem norm_posPart_sub_le {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ‖u⁺ - v⁺‖ ≤ ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change (max (u i) 0 - max (v i) 0) ^ 2 ≤ (u i - v i) ^ 2
  rcases le_total 0 (u i) with hu | hu <;> rcases le_total 0 (v i) with hv | hv
  · rw [max_eq_left hu, max_eq_left hv]
  · rw [max_eq_left hu, max_eq_right hv, sub_zero]
    nlinarith
  · rw [max_eq_right hu, max_eq_left hv, zero_sub, neg_sq]
    nlinarith
  · rw [max_eq_right hu, max_eq_right hv, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Norm bound `‖v⁺‖ ≤ ‖v‖` for the nonnegative-orthant projection on `ℝ^k`. -/
theorem norm_posPart_le {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ‖v⁺‖ ≤ ‖v‖ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin k))⁺ = 0 := by ext i; exact max_self 0
  simpa [h0] using norm_posPart_sub_le v 0

/-- Scalar counting term `|a|_0`, equal to `0` if `a = 0` and `1` otherwise. -/
@[expose] noncomputable def l0Scalar (a : ℝ) : ℝ :=
  @ite ℝ (a = 0) (Classical.propDecidable _) 0 1

/-- Definitional unfolding of `l0Scalar`. -/
theorem l0Scalar_def (a : ℝ) :
    l0Scalar a = @ite ℝ (a = 0) (Classical.propDecidable _) 0 1 := rfl

/-- Evaluation of `l0Scalar` at `0`. -/
@[simp, grind =]
theorem l0Scalar_zero : l0Scalar 0 = 0 := by
  classical
  simp [l0Scalar]

/-- Evaluation of `l0Scalar` away from `0`. -/
theorem l0Scalar_of_ne_zero {a : ℝ} (ha : a ≠ 0) : l0Scalar a = 1 := by
  classical
  simp [l0Scalar, ha]

/-- Nonnegativity of `l0Scalar`. -/
theorem l0Scalar_nonneg (a : ℝ) : 0 ≤ l0Scalar a := by
  classical
  unfold l0Scalar
  split_ifs <;> norm_num

/-- Upper bound `l0Scalar a ≤ 1`. -/
theorem l0Scalar_le_one (a : ℝ) : l0Scalar a ≤ 1 := by
  classical
  unfold l0Scalar
  split_ifs <;> norm_num

/-! ### Smooth Calculus Helpers for Composite Programs -/

/-- Coordinatewise `C^1` characterization for maps into `EuclideanSpace ℝ (Fin m)`. -/
theorem contDiff_euclideanSpace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {g : E → EuclideanSpace ℝ (Fin m)} :
    ContDiff ℝ 1 g ↔ ∀ i : Fin m, ContDiff ℝ 1 (fun x ↦ g x i) := by
  have h1 : ContDiff ℝ 1 g ↔ ContDiff ℝ 1 ((EuclideanSpace.equiv (Fin m) ℝ) ∘ g) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).comp_contDiff_iff).symm
  rw [h1, contDiff_pi]
  rfl

/-- Derivative of `t ↦ (1 / 2) * (max 0 t) ^ 2` on `ℝ`. -/
theorem hasDerivAt_half_posPart_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 s) ^ 2) (max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 s) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      have hs0 : max 0 s = 0 := max_eq_left (le_of_lt hs)
      simp [hs0]
    rw [max_eq_left (le_of_lt ht)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with h hh
    rw [mem_ball_zero_iff] at hh
    have hmax : |max 0 h| ≤ ‖h‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 h)]
      exact max_le (abs_nonneg h) (le_abs_self h)
    calc ‖(1 / 2 : ℝ) * (max 0 h) ^ 2‖
        = (1 / 2 : ℝ) * |max 0 h| ^ 2 := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_pow]
      _ ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by gcongr
      _ = ((1 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
          linarith
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 s) ^ 2) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_right (le_of_lt hs)]
    rw [max_eq_right (le_of_lt ht)]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) ((1 / 2 : ℝ) * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
    have hmul : (1 / 2 : ℝ) * (2 * t) = t := by ring
    rw [hmul] at hd
    exact hd.congr_of_eventuallyEq hev

/-- Global `C^1` smoothness of `t ↦ (1 / 2) * (max 0 t) ^ 2` on `ℝ`. -/
theorem contDiff_half_posPart_sq :
    ContDiff ℝ 1 (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 t) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_half_posPart_sq t).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 t) ^ 2) = fun t : ℝ ↦ max 0 t :=
    funext fun t ↦ (hasDerivAt_half_posPart_sq t).deriv
  rw [hderiv]
  exact continuous_const.max continuous_id

/-- Chain rule for gradients with a scalar outer derivative. -/
theorem hasGradientAt_comp_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {k : ℝ → ℝ} {g : H → ℝ} {k' : ℝ} {g' x : H}
    (hk : HasDerivAt k k' (g x)) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ k (g y)) (k' • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  have hcomp : HasFDerivAt (fun y ↦ k (g y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) k').comp (toDual ℝ H g')) x :=
    hk.hasFDerivAt.comp x hg
  convert hcomp using 1
  ext v
  simp [smul_eq_mul, mul_comm]

/-- Sum rule for gradients over a finite index type. -/
theorem hasGradientAt_sum {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (s : Finset ι) {f : ι → H → ℝ} {f' : ι → H} {x : H}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (∑ i ∈ s, f i) (∑ i ∈ s, toDual ℝ H (f' i)) x :=
    HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt
  convert hsum using 1
  · ext y; simp
  · rw [map_sum]

/-- Gradient of `x ↦ ⟪c, g x⟫_ℝ` for a constant vector `c : ℝ^m` and `C^1` map `g : ℝ^n → ℝ^m`. -/
theorem hasGradientAt_inner_const_left {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 1 g) (c : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ ⟪c, g y⟫_ℝ)
      (∑ i : Fin m, c i • gradient (fun y ↦ g y i) x) x := by
  have heq : (fun y ↦ ⟪c, g y⟫_ℝ) = fun y ↦ ∑ i : Fin m, c i * g y i := by
    ext y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [heq]
  refine hasGradientAt_sum Finset.univ fun i _ ↦ ?_
  have hgi : HasGradientAt (fun y ↦ g y i) (gradient (fun y ↦ g y i) x) x :=
    ((contDiff_euclideanSpace_iff.1 hg i).contDiffAt.differentiableAt one_ne_zero).hasGradientAt
  have hmul : HasDerivAt (fun s : ℝ ↦ c i * s) (c i) (g x i) := by
    have hd := (hasDerivAt_id (g x i)).const_mul (c i)
    rwa [mul_one] at hd
  exact hasGradientAt_comp_real (k := fun s ↦ c i * s) (g := fun y ↦ g y i) hmul hgi

/-- Continuous differentiability and gradient of `x ↦ (ρ / 2) * ‖(g x + ρ⁻¹ • u)⁺‖ ^ 2`. -/
theorem contDiff_and_hasGradientAt_augIneq {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 1 g) {ρ : ℝ} (hρ : 0 < ρ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun y ↦ (ρ / 2) * ‖(g y + ρ⁻¹ • u)⁺‖ ^ 2) ∧
      HasGradientAt (fun y ↦ (ρ / 2) * ‖(g y + ρ⁻¹ • u)⁺‖ ^ 2)
        (∑ i : Fin m, max 0 (u i + ρ * g x i) • gradient (fun y ↦ g y i) x) x := by
  have heq : (fun y ↦ (ρ / 2) * ‖(g y + ρ⁻¹ • u)⁺‖ ^ 2) =
      fun y ↦ ∑ i : Fin m, ρ⁻¹ * ((1 / 2 : ℝ) * (max 0 (u i + ρ * g y i)) ^ 2) := by
    ext y
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((g y + ρ⁻¹ • u)⁺) i = max 0 (g y i + ρ⁻¹ * u i) := by
      change max (g y i + ρ⁻¹ * u i) 0 = max 0 (g y i + ρ⁻¹ * u i)
      exact max_comm _ _
    rw [hcoord]
    have hmax : max 0 (u i + ρ * g y i) = ρ * max 0 (g y i + ρ⁻¹ * u i) := by
      rw [mul_max_of_nonneg _ _ hρ.le, mul_zero]
      congr 1
      field_simp [hρ.ne']
      ring
    rw [hmax]
    field_simp [hρ.ne']
  rw [heq]
  have hterm_cd : ∀ i : Fin m,
      ContDiff ℝ 1 (fun y ↦ ρ⁻¹ * ((1 / 2 : ℝ) * (max 0 (u i + ρ * g y i)) ^ 2)) := by
    intro i
    have hlin : ContDiff ℝ 1 (fun y ↦ u i + ρ * g y i) :=
      contDiff_const.add (contDiff_const.mul (contDiff_euclideanSpace_iff.1 hg i))
    exact contDiff_const.mul (contDiff_half_posPart_sq.comp hlin)
  refine ⟨ContDiff.sum fun i _ ↦ hterm_cd i, hasGradientAt_sum Finset.univ fun i _ ↦ ?_⟩
  have hgi : HasGradientAt (fun y ↦ g y i) (gradient (fun y ↦ g y i) x) x :=
    ((contDiff_euclideanSpace_iff.1 hg i).contDiffAt.differentiableAt one_ne_zero).hasGradientAt
  have hlin_d : HasDerivAt (fun s : ℝ ↦ u i + ρ * s) ρ (g x i) := by
    have hd := (hasDerivAt_const (g x i) (u i)).add ((hasDerivAt_id (g x i)).const_mul ρ)
    rwa [zero_add, mul_one] at hd
  have hinner : HasGradientAt (fun y ↦ u i + ρ * g y i) (ρ • gradient (fun y ↦ g y i) x) x :=
    hasGradientAt_comp_real (k := fun s ↦ u i + ρ * s) (g := fun y ↦ g y i) hlin_d hgi
  have hquad := hasGradientAt_comp_real (k := fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 s) ^ 2)
    (g := fun y ↦ u i + ρ * g y i) (hasDerivAt_half_posPart_sq (u i + ρ * g x i)) hinner
  have hmul_d : HasDerivAt (fun s : ℝ ↦ ρ⁻¹ * s) ρ⁻¹
      ((1 / 2 : ℝ) * max 0 (u i + ρ * g x i) ^ 2) := by
    have hd := (hasDerivAt_id ((1 / 2 : ℝ) * max 0 (u i + ρ * g x i) ^ 2)).const_mul ρ⁻¹
    rwa [mul_one] at hd
  have hfull := hasGradientAt_comp_real (k := fun s ↦ ρ⁻¹ * s)
    (g := fun y ↦ (1 / 2 : ℝ) * (max 0 (u i + ρ * g y i)) ^ 2) hmul_d hquad
  convert hfull using 1
  rw [← mul_smul, ← mul_smul]
  congr 1
  field_simp [hρ.ne']

/-- Continuous differentiability and gradient of `x ↦ (ρ / 2) * ‖h x + ρ⁻¹ • v‖ ^ 2`. -/
theorem contDiff_and_hasGradientAt_augEq {n p : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hh : ContDiff ℝ 1 h) {ρ : ℝ} (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun y ↦ (ρ / 2) * ‖h y + ρ⁻¹ • v‖ ^ 2) ∧
      HasGradientAt (fun y ↦ (ρ / 2) * ‖h y + ρ⁻¹ • v‖ ^ 2)
        (∑ j : Fin p, (v j + ρ * h x j) • gradient (fun y ↦ h y j) x) x := by
  have heq : (fun y ↦ (ρ / 2) * ‖h y + ρ⁻¹ • v‖ ^ 2) =
      fun y ↦ ∑ j : Fin p, ρ⁻¹ * ((1 / 2 : ℝ) * (v j + ρ * h y j) ^ 2) := by
    ext y
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hρ.ne']
    ring
  rw [heq]
  have hterm_cd : ∀ j : Fin p,
      ContDiff ℝ 1 (fun y ↦ ρ⁻¹ * ((1 / 2 : ℝ) * (v j + ρ * h y j) ^ 2)) := by
    intro j
    have hlin : ContDiff ℝ 1 (fun y ↦ v j + ρ * h y j) :=
      contDiff_const.add (contDiff_const.mul (contDiff_euclideanSpace_iff.1 hh j))
    exact contDiff_const.mul (contDiff_const.mul (hlin.pow 2))
  refine ⟨ContDiff.sum fun j _ ↦ hterm_cd j, hasGradientAt_sum Finset.univ fun j _ ↦ ?_⟩
  have hhj : HasGradientAt (fun y ↦ h y j) (gradient (fun y ↦ h y j) x) x :=
    ((contDiff_euclideanSpace_iff.1 hh j).contDiffAt.differentiableAt one_ne_zero).hasGradientAt
  have hlin_d : HasDerivAt (fun s : ℝ ↦ v j + ρ * s) ρ (h x j) := by
    have hd := (hasDerivAt_const (h x j) (v j)).add ((hasDerivAt_id (h x j)).const_mul ρ)
    rwa [zero_add, mul_one] at hd
  have hinner : HasGradientAt (fun y ↦ v j + ρ * h y j) (ρ • gradient (fun y ↦ h y j) x) x :=
    hasGradientAt_comp_real (k := fun s ↦ v j + ρ * s) (g := fun y ↦ h y j) hlin_d hhj
  have hsq_deriv : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) (v j + ρ * h x j)
      (v j + ρ * h x j) := by
    have hd := (hasDerivAt_pow 2 (v j + ρ * h x j)).const_mul (1 / 2 : ℝ)
    convert hd using 1
    ring
  have hquad := hasGradientAt_comp_real (k := fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
    (g := fun y ↦ v j + ρ * h y j) hsq_deriv hinner
  have hmul_d : HasDerivAt (fun s : ℝ ↦ ρ⁻¹ * s) ρ⁻¹ ((1 / 2 : ℝ) * (v j + ρ * h x j) ^ 2) := by
    have hd := (hasDerivAt_id ((1 / 2 : ℝ) * (v j + ρ * h x j) ^ 2)).const_mul ρ⁻¹
    rwa [mul_one] at hd
  have hfull := hasGradientAt_comp_real (k := fun s ↦ ρ⁻¹ * s)
    (g := fun y ↦ (1 / 2 : ℝ) * (v j + ρ * h y j) ^ 2) hmul_d hquad
  convert hfull using 1
  rw [← mul_smul, ← mul_smul]
  congr 1
  field_simp [hρ.ne']

/-! ### Non-Degeneracy and Sharpness Witnesses for Composite Programs -/

/-- Non-degenerate inhabitation witness for a regular composite optimization program with
non-trivial objectives and active inequality constraints. -/
theorem exists_nontrivial_compositeProgram :
    ∃ (P : CompositeProgram 2 1 1) (x : EuclideanSpace ℝ (Fin 2)),
      P.IsRegular ∧ P.IsFeasible x ∧ P.activeSet x = Finset.univ ∧ P.f x ≠ 0 ∧ P.φ x ≠ 0 := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 0, fun _ ↦ 0⟩, 0, ?_, ?_, ?_, one_ne_zero, two_ne_zero⟩
  · exact ⟨contDiff_const, contDiff_const, contDiff_const,
      (LipschitzWith.const (2 : ℝ)).locallyLipschitz⟩
  · exact ⟨fun _ ↦ le_rfl, rfl⟩
  · ext i
    simp only [CompositeProgram.mem_activeSet_iff, Finset.mem_univ, iff_true]
    rfl

/-- Negative feasibility witness: if a single inequality constraint satisfies `0 < P.g x i`,
then `x` is not feasible for `P`. -/
theorem not_isFeasible_of_gt_zero {n m p : ℕ} {P : CompositeProgram n m p}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin m) (hi : 0 < P.g x i) :
    ¬ P.IsFeasible x :=
  fun hfeas ↦ not_le_of_gt hi (hfeas.1 i)

end Optimization

namespace VariationalAnalysis

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

/-! ### Extended-Real Domains, Attentive Convergence, and Subdifferentials -/

/-- Any point in `effectiveDomain φ` satisfies `φ x ≠ ⊤`. -/
theorem ne_top_of_mem_effectiveDomain {E : Type*} {φ : E → EReal} {x : E}
    (hx : x ∈ effectiveDomain φ) : φ x ≠ ⊤ :=
  ne_of_lt ((mem_effectiveDomain_iff).1 hx)

/-- At any point in `effectiveDomain φ`, a proper potential takes a finite value. -/
theorem IsProperPotential.ne_bot_and_ne_top_of_mem {E : Type*} {φ : E → EReal}
    (hφ : IsProperPotential φ) {x : E} (hx : x ∈ effectiveDomain φ) :
    φ x ≠ ⊥ ∧ φ x ≠ ⊤ :=
  ⟨hφ.ne_bot x, ne_top_of_mem_effectiveDomain hx⟩

/-- Attentive convergence `u_k →^φ x`: `u_k → x` and `φ(u_k) → φ(x)`. -/
@[expose] def TendstoAttentive {E : Type*} [TopologicalSpace E] (φ : E → EReal) (u : ℕ → E)
    (x : E) : Prop :=
  Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ x))

/-- Definitional unfolding of `TendstoAttentive`. -/
theorem tendstoAttentive_def {E : Type*} [TopologicalSpace E] (φ : E → EReal) (u : ℕ → E)
    (x : E) : TendstoAttentive φ u x =
      (Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ x))) := rfl

/-- Characterization of `TendstoAttentive`. -/
@[simp, grind =]
theorem tendstoAttentive_iff {E : Type*} [TopologicalSpace E] {φ : E → EReal} {u : ℕ → E}
    {x : E} : TendstoAttentive φ u x ↔
      Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ x)) := Iff.rfl

/-- Sequential attentive convergence `TendstoAttentive φ u x` is equivalent to convergence to
the attentive neighborhood filter `nhdsAttentive φ x`. -/
theorem tendstoAttentive_iff_tendsto_nhdsAttentive {E : Type*} [TopologicalSpace E]
    {φ : E → EReal} {u : ℕ → E} {x : E} :
    TendstoAttentive φ u x ↔ Tendsto u atTop (nhdsAttentive φ x) := by
  rw [tendstoAttentive_iff, nhdsAttentive_def, tendsto_inf, tendsto_comap_iff]
  rfl

/-- Bridge between extended-real convergence to a finite limit and real `.toReal` convergence. -/
theorem tendsto_ereal_iff_tendsto_toReal {a : ℕ → EReal} {r : ℝ} :
    Tendsto a atTop (𝓝 (r : EReal)) ↔
      (∀ᶠ k in atTop, a k ≠ ⊥ ∧ a k ≠ ⊤) ∧ Tendsto (fun k ↦ (a k).toReal) atTop (𝓝 r) := by
  constructor
  · intro ha
    have hlt : ∀ᶠ k in atTop, ((r - 1 : ℝ) : EReal) < a k :=
      ha (Ioi_mem_nhds (EReal.coe_lt_coe_iff.2 (sub_lt_self r zero_lt_one)))
    have hgt : ∀ᶠ k in atTop, a k < ((r + 1 : ℝ) : EReal) :=
      ha (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_one r)))
    have hfin : ∀ᶠ k in atTop, a k ≠ ⊥ ∧ a k ≠ ⊤ := by
      filter_upwards [hlt, hgt] with k hk1 hk2
      exact ⟨ne_of_gt (lt_trans (EReal.bot_lt_coe _) hk1),
        ne_of_lt (lt_trans hk2 (EReal.coe_lt_top _))⟩
    refine ⟨hfin, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    have hlo : ∀ᶠ k in atTop, ((r - ε : ℝ) : EReal) < a k :=
      ha (Ioi_mem_nhds (EReal.coe_lt_coe_iff.2 (sub_lt_self r hε)))
    have hhi : ∀ᶠ k in atTop, a k < ((r + ε : ℝ) : EReal) :=
      ha (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r hε)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hfin.and (hlo.and hhi))
    refine ⟨N, fun k hk ↦ ?_⟩
    rcases hN k hk with ⟨⟨hb, ht⟩, h1, h2⟩
    have ha_eq : a k = ((a k).toReal : EReal) := (EReal.coe_toReal ht hb).symm
    rw [ha_eq, EReal.coe_lt_coe_iff] at h1 h2
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hfin, hreal⟩
    have hcoe : Tendsto (fun k ↦ ((a k).toReal : EReal)) atTop (𝓝 (r : EReal)) := by
      rw [tendsto_order]
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · cases x using EReal.rec with
        | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
        | top => exact False.elim (not_top_lt hx)
        | coe x₀ =>
          rw [EReal.coe_lt_coe_iff] at hx
          filter_upwards [hreal (Ioi_mem_nhds hx)] with k hk
          exact EReal.coe_lt_coe_iff.2 hk
      · cases y using EReal.rec with
        | bot => exact False.elim ((EReal.bot_lt_coe r).not_ge hy.le)
        | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
        | coe y₀ =>
          change (r : EReal) < (y₀ : EReal) at hy
          rw [EReal.coe_lt_coe_iff] at hy
          filter_upwards [hreal (Iio_mem_nhds hy)] with k hk
          exact EReal.coe_lt_coe_iff.2 hk
    refine hcoe.congr' ?_
    filter_upwards [hfin] with k ⟨hb, ht⟩
    exact EReal.coe_toReal ht hb

/-- Characterization of `TendstoAttentive` at a finite point in terms of `.toReal`. -/
theorem tendstoAttentive_iff_toReal {E : Type*} [TopologicalSpace E] {φ : E → EReal}
    {u : ℕ → E} {x : E} (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) :
    TendstoAttentive φ u x ↔
      Tendsto u atTop (𝓝 x) ∧ (∀ᶠ k in atTop, φ (u k) ≠ ⊥ ∧ φ (u k) ≠ ⊤) ∧
        Tendsto (fun k ↦ (φ (u k)).toReal) atTop (𝓝 (φ x).toReal) := by
  rw [tendstoAttentive_iff]
  refine and_congr_right fun _ ↦ ?_
  conv_lhs => rw [← EReal.coe_toReal htop hbot]
  exact tendsto_ereal_iff_tendsto_toReal

/-- Attentive convergence for coerced real functions reduces to value convergence in `ℝ`. -/
theorem tendstoAttentive_coe_iff {E : Type*} [TopologicalSpace E] {φ : E → ℝ}
    {u : ℕ → E} {x : E} :
    TendstoAttentive (fun z ↦ (φ z : EReal)) u x ↔
      Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ x)) := by
  rw [tendstoAttentive_iff]
  refine and_congr_right fun _ ↦ ?_
  have hiff := tendsto_ereal_iff_tendsto_toReal (a := fun k ↦ (φ (u k) : EReal)) (r := φ x)
  simp only [EReal.toReal_coe] at hiff
  refine ⟨fun h ↦ (hiff.1 h).2, fun h ↦ hiff.2 ⟨Eventually.of_forall fun _ ↦
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, h⟩⟩

private lemma ereal_div_coe_eq {d : ℝ} (x : EReal) :
    x / (d : EReal) = ((d⁻¹ : ℝ) : EReal) * x := by
  rw [EReal.div_eq_inv_mul, EReal.coe_inv]

private lemma ereal_le_div_coe {a d : ℝ} (hd : 0 < d) {x : EReal}
    (h : ((a * d : ℝ) : EReal) ≤ x) : (a : EReal) ≤ x / (d : EReal) := by
  rw [ereal_div_coe_eq]
  calc (a : EReal) = ((d⁻¹ * (a * d) : ℝ) : EReal) := by
        congr 1; field_simp [hd.ne']
    _ = ((d⁻¹ : ℝ) : EReal) * ((a * d : ℝ) : EReal) := EReal.coe_mul _ _
    _ ≤ ((d⁻¹ : ℝ) : EReal) * x :=
        mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (inv_pos.2 hd).le)

private lemma ereal_div_coe_le {a d : ℝ} (hd : 0 < d) {x : EReal}
    (h : x ≤ ((a * d : ℝ) : EReal)) : x / (d : EReal) ≤ (a : EReal) := by
  rw [ereal_div_coe_eq]
  calc ((d⁻¹ : ℝ) : EReal) * x
      ≤ ((d⁻¹ : ℝ) : EReal) * ((a * d : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (inv_pos.2 hd).le)
    _ = ((d⁻¹ * (a * d) : ℝ) : EReal) := (EReal.coe_mul _ _).symm
    _ = (a : EReal) := by congr 1; field_simp [hd.ne']

/-- Liminf characterization of the primal Fréchet subdifferential for finite extended-real
functions. -/
theorem mem_innerFrechetSubdiff_iff_liminf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {x v : H}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) :
    v ∈ innerFrechetSubdiff φ x ↔
      ∀ u : ℕ → H, (∀ k, u k ≠ x) → Tendsto u atTop (𝓝 x) →
        (0 : EReal) ≤ liminf
          (fun k ↦ (φ (u k) - φ x - ((⟪v, u k - x⟫_ℝ : ℝ) : EReal)) /
            ((‖u k - x‖ : ℝ) : EReal)) atTop := by
  have hx_eq : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  constructor
  · intro hv u hu_ne hu_lim
    have hfin_bot : ∀ᶠ k in atTop, φ (u k) ≠ ⊥ := by
      obtain ⟨δ₁, hδ₁, hball₁⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.2 1 zero_lt_one
      filter_upwards [hu_lim (Metric.ball_mem_nhds x hδ₁)] with k hk hbot_k
      have hsub := hball₁ (u k) (by simpa [dist_eq_norm] using hk)
      rw [hbot_k] at hsub
      exact (EReal.bot_lt_coe _).not_ge hsub
    rw [le_liminf_iff]
    intro b hb
    cases b using EReal.rec with
    | bot =>
      filter_upwards [hfin_bot] with k hkb
      have hnorm_pos : 0 < ‖u k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hu_ne k))
      rw [ereal_div_coe_eq]
      cases hfk : φ (u k) with
      | bot => exact False.elim (hkb hfk)
      | top =>
        rw [hx_eq, EReal.top_sub_coe, EReal.top_sub_coe,
          EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hnorm_pos))]
        exact bot_lt_iff_ne_bot.2 top_ne_bot
      | coe r =>
        rw [hx_eq, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]
        exact EReal.bot_lt_coe _
    | top => exact False.elim (not_top_lt hb)
    | coe ε_neg =>
      have hε_neg : ε_neg < 0 := EReal.coe_lt_coe_iff.1 hb
      have hε : 0 < -ε_neg / 2 := by linarith
      obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.2 (-ε_neg / 2) hε
      filter_upwards [hu_lim (Metric.ball_mem_nhds x hδ), hfin_bot] with k hk hkb
      have hnorm_pos : 0 < ‖u k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hu_ne k))
      have hnorm_lt : ‖u k - x‖ < δ := by simpa [dist_eq_norm] using hk
      have hsub := hball (u k) hnorm_lt
      have hnum : ((ε_neg / 2 * ‖u k - x‖ : ℝ) : EReal) ≤
          φ (u k) - φ x - ((⟪v, u k - x⟫_ℝ : ℝ) : EReal) := by
        cases hfk : φ (u k) with
        | bot => exact False.elim (hkb hfk)
        | top =>
          rw [hx_eq, EReal.top_sub_coe, EReal.top_sub_coe]
          exact le_top
        | coe r =>
          rw [hfk, EReal.coe_le_coe_iff] at hsub
          rw [hx_eq, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
      exact (EReal.coe_lt_coe_iff.2 (by linarith : ε_neg < ε_neg / 2)).trans_le
        (ereal_le_div_coe hnorm_pos hnum)
  · intro hlim
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
    by_contra! hnot
    have hex : ∀ k : ℕ, ∃ y : H, ‖y - x‖ < 1 / ((k : ℝ) + 1) ∧
        φ y < (((φ x).toReal + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ : ℝ) : EReal) :=
      fun k ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
    choose u hu_norm hu_lt using hex
    have hu_ne : ∀ k, u k ≠ x := by
      intro k hk
      have h1 := hu_lt k
      rw [hk, sub_self, inner_zero_right, norm_zero, mul_zero, add_zero, sub_zero,
        EReal.coe_toReal htop hbot] at h1
      exact lt_irrefl _ h1
    have hu_lim : Tendsto u atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      refine (hu_norm k).trans_le (le_trans ?_ hN.le)
      gcongr
    have hq := hlim u hu_ne hu_lim
    have hle_neg_eps : ∀ k : ℕ,
        (φ (u k) - φ x - ((⟪v, u k - x⟫_ℝ : ℝ) : EReal)) / ((‖u k - x‖ : ℝ) : EReal) ≤
          ((-ε : ℝ) : EReal) := by
      intro k
      have hnorm_pos : 0 < ‖u k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hu_ne k))
      have hlt_k := hu_lt k
      cases hfk : φ (u k) with
      | bot =>
        rw [hx_eq, EReal.bot_sub, EReal.bot_sub, ereal_div_coe_eq]
        have hpos : (0 : ℝ) < ‖u k - x‖⁻¹ := inv_pos.2 hnorm_pos
        rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hpos)]
        exact bot_le
      | top =>
        rw [hfk] at hlt_k
        exact False.elim (not_top_lt hlt_k)
      | coe r =>
        rw [hfk, EReal.coe_lt_coe_iff] at hlt_k
        have hnum : (r : EReal) - φ x - ((⟪v, u k - x⟫_ℝ : ℝ) : EReal) ≤
            ((-ε * ‖u k - x‖ : ℝ) : EReal) := by
          rw [hx_eq, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
        exact ereal_div_coe_le hnorm_pos hnum
    have hliminf_le : liminf (fun k ↦ (φ (u k) - φ x -
        ((⟪v, u k - x⟫_ℝ : ℝ) : EReal)) / ((‖u k - x‖ : ℝ) : EReal)) atTop ≤
        ((-ε : ℝ) : EReal) :=
      liminf_le_of_frequently_le (Eventually.of_forall hle_neg_eps).frequently
        ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩
    have h0_le_neg : (0 : EReal) ≤ ((-ε : ℝ) : EReal) := hq.trans hliminf_le
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0_le_neg
    linarith

/-- Generalized Fermat rule for the Fréchet subdifferential: at a local minimizer `xStar` in the
effective domain of a proper potential `φ`, `0 ∈ innerFrechetSubdiff φ xStar`. -/
theorem fermat_rule_frechet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {xStar : H} (hφ : IsProperPotential φ) (hx : xStar ∈ effectiveDomain φ)
    (hmin : IsLocalMin φ xStar) : (0 : H) ∈ innerFrechetSubdiff φ xStar := by
  rw [mem_innerFrechetSubdiff_iff, map_zero]
  exact zero_mem_frechetSubdiff_of_isLocalMin (hφ.ne_bot xStar)
    (ne_top_of_mem_effectiveDomain hx) hmin

/-- Generalized Fermat rule for the Mordukhovich limiting subdifferential: at a local minimizer
`xStar` in the effective domain of a proper potential `φ`, `0 ∈ innerLimitingSubdiff φ xStar`. -/
theorem fermat_rule_limiting {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {xStar : H} (hφ : IsProperPotential φ) (hx : xStar ∈ effectiveDomain φ)
    (hmin : IsLocalMin φ xStar) : (0 : H) ∈ innerLimitingSubdiff φ xStar :=
  innerFrechetSubdiff_subset_innerLimitingSubdiff φ xStar (fermat_rule_frechet hφ hx hmin)

/-- Combined generalized Fermat rule (`0 ∈ innerFrechetSubdiff φ xStar` and
`0 ∈ innerLimitingSubdiff φ xStar`) for a proper potential at a local minimizer
`xStar ∈ effectiveDomain φ`. -/
theorem fermat_rule {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {xStar : H} (hφ : IsProperPotential φ) (hx : xStar ∈ effectiveDomain φ)
    (hmin : IsLocalMin φ xStar) :
    (0 : H) ∈ innerFrechetSubdiff φ xStar ∧ (0 : H) ∈ innerLimitingSubdiff φ xStar :=
  ⟨fermat_rule_frechet hφ hx hmin, fermat_rule_limiting hφ hx hmin⟩

/-- `ε`-stationarity of `xStar ∈ effectiveDomain φ` for `φ : H → EReal`: there exists
`η ∈ innerLimitingSubdiff φ xStar` with `‖η‖ ≤ ε`. -/
@[expose] def IsEpsStationary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (ε : ℝ) (xStar : H) : Prop :=
  xStar ∈ effectiveDomain φ ∧ ∃ η ∈ innerLimitingSubdiff φ xStar, ‖η‖ ≤ ε

/-- Definitional unfolding of `IsEpsStationary`. -/
theorem isEpsStationary_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (ε : ℝ) (xStar : H) :
    IsEpsStationary φ ε xStar =
      (xStar ∈ effectiveDomain φ ∧ ∃ η ∈ innerLimitingSubdiff φ xStar, ‖η‖ ≤ ε) := rfl

/-- Characterization of `IsEpsStationary`. -/
@[simp, grind =]
theorem isEpsStationary_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {ε : ℝ} {xStar : H} :
    IsEpsStationary φ ε xStar ↔
      xStar ∈ effectiveDomain φ ∧ ∃ η ∈ innerLimitingSubdiff φ xStar, ‖η‖ ≤ ε := Iff.rfl

/-- `ε`-stationarity for a real-valued function `ψ : H → ℝ`. -/
@[expose] def IsEpsStationaryReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : H → ℝ) (ε : ℝ) (xStar : H) : Prop :=
  ∃ η ∈ innerLimitingSubdiff (fun z ↦ (ψ z : EReal)) xStar, ‖η‖ ≤ ε

/-- Definitional unfolding of `IsEpsStationaryReal`. -/
theorem isEpsStationaryReal_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : H → ℝ) (ε : ℝ) (xStar : H) :
    IsEpsStationaryReal ψ ε xStar =
      (∃ η ∈ innerLimitingSubdiff (fun z ↦ (ψ z : EReal)) xStar, ‖η‖ ≤ ε) := rfl

/-- Characterization of `IsEpsStationaryReal`. -/
@[simp, grind =]
theorem isEpsStationaryReal_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → ℝ} {ε : ℝ} {xStar : H} :
    IsEpsStationaryReal ψ ε xStar ↔
      ∃ η ∈ innerLimitingSubdiff (fun z ↦ (ψ z : EReal)) xStar, ‖η‖ ≤ ε := Iff.rfl

/-- Equivalence between `IsEpsStationary (fun z ↦ (ψ z : EReal))` and `IsEpsStationaryReal ψ`. -/
theorem isEpsStationary_coe_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → ℝ} {ε : ℝ} {xStar : H} :
    IsEpsStationary (fun z ↦ (ψ z : EReal)) ε xStar ↔ IsEpsStationaryReal ψ ε xStar := by
  simp [IsEpsStationary, IsEpsStationaryReal]

/-- Robustness (sequential outer semicontinuity with respect to `φ`-attentive convergence) of the
Mordukhovich limiting subdifferential. -/
theorem innerLimitingSubdiff_eq_limsup_attentive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {xBar : H}
    (hφ : IsProperPotential φ) (hx : xBar ∈ effectiveDomain φ) :
    innerLimitingSubdiff φ xBar =
      {v : H | ∃ (u : ℕ → H) (d : ℕ → H),
        TendstoAttentive φ u xBar ∧ Tendsto d atTop (𝓝 v) ∧
          ∀ k, d k ∈ innerLimitingSubdiff φ (u k)} := by
  ext v
  constructor
  · intro hv
    exact ⟨fun _ ↦ xBar, fun _ ↦ v, ⟨tendsto_const_nhds, tendsto_const_nhds⟩,
      tendsto_const_nhds, fun _ ↦ hv⟩
  · rintro ⟨u, d, hatt, hd, hmem⟩
    have hbot : φ xBar ≠ ⊥ := hφ.ne_bot xBar
    have htop : φ xBar ≠ ⊤ := ne_top_of_mem_effectiveDomain hx
    obtain ⟨_, _, hval⟩ := (tendstoAttentive_iff_toReal hbot htop).1 hatt
    have hmem_dual : ∀ k, innerSL ℝ (d k) ∈ limitingSubdiff φ (u k) := fun k ↦
      (mem_innerLimitingSubdiff_iff).1 (hmem k)
    have hlim_dual : Tendsto (fun k ↦ innerSL ℝ (d k)) atTop (𝓝 (innerSL ℝ v)) :=
      (innerSL ℝ).continuous.tendsto v |>.comp hd
    exact (mem_innerLimitingSubdiff_iff).2
      (mem_limitingSubdiff_of_tendsto hbot htop hmem_dual hatt.1 hval hlim_dual)

/-- Smooth sum rule for the Fréchet subdifferential when `f : H → ℝ` is differentiable at
`xBar`. -/
theorem innerFrechetSubdiff_add_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {φ : H → EReal} {xBar : H}
    (hf : DifferentiableAt ℝ f xBar) :
    innerFrechetSubdiff (fun y ↦ (f y : EReal) + φ y) xBar =
      {gradient f xBar + v | v ∈ innerFrechetSubdiff φ xBar} := by
  ext w
  have hfun : (fun y ↦ (f y : EReal) + φ y) = fun y ↦ φ y + (f y : EReal) := by
    ext y; exact add_comm _ _
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f xBar)) xBar := by
    rw [← toDual_eq_innerSL]; exact hf.hasGradientAt.hasFDerivAt
  rw [hfun, mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hfd,
    ← map_sub (innerSL ℝ)]
  constructor
  · intro hw
    exact ⟨w - gradient f xBar, hw, add_sub_cancel _ _⟩
  · rintro ⟨v, hv, rfl⟩
    simpa [add_sub_cancel_left] using hv

/-- Smooth sum rule for the Mordukhovich limiting subdifferential when `f : H → ℝ` is
differentiable near `xBar` and has continuous derivative at `xBar`. -/
theorem innerLimitingSubdiff_add_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {φ : H → EReal} {xBar : H}
    (hdiff : ∀ᶠ y in 𝓝 xBar, DifferentiableAt ℝ f y)
    (hcont : ContinuousAt (fderiv ℝ f) xBar) :
    innerLimitingSubdiff (fun y ↦ (f y : EReal) + φ y) xBar =
      {gradient f xBar + v | v ∈ innerLimitingSubdiff φ xBar} := by
  ext w
  have hfun : (fun y ↦ (f y : EReal) + φ y) = fun y ↦ φ y + (f y : EReal) := by
    ext y; exact add_comm _ _
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f xBar)) xBar := by
    rw [← toDual_eq_innerSL]; exact hdiff.self_of_nhds.hasGradientAt.hasFDerivAt
  rw [hfun, mem_innerLimitingSubdiff_iff,
    mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt hfd hdiff hcont, ← map_sub (innerSL ℝ)]
  constructor
  · intro hw
    exact ⟨w - gradient f xBar, hw, add_sub_cancel _ _⟩
  · rintro ⟨v, hv, rfl⟩
    simpa [add_sub_cancel_left] using hv

/-- Smooth sum rule for the Mordukhovich limiting subdifferential when `f : H → ℝ` is `C^1` at
`xBar`. -/
theorem innerLimitingSubdiff_add_coe_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {φ : H → EReal} {xBar : H}
    (hf : ContDiffAt ℝ 1 f xBar) :
    innerLimitingSubdiff (fun y ↦ (f y : EReal) + φ y) xBar =
      {gradient f xBar + v | v ∈ innerLimitingSubdiff φ xBar} :=
  innerLimitingSubdiff_add_coe
    (hf.eventually (by decide) |>.mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
    (hf.continuousAt_fderiv one_ne_zero)

/-- Boundedness of the Mordukhovich limiting subdifferential for a real-valued locally Lipschitz
function. -/
theorem norm_le_of_mem_innerLimitingSubdiff_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {φ : H → ℝ} {xBar v : H}
    (hlip : IsLocallyLipschitzWithAt L φ xBar)
    (hv : v ∈ innerLimitingSubdiff (fun z ↦ (φ z : EReal)) xBar) :
    ‖v‖ ≤ L := by
  have hmem_lim : innerSL ℝ v ∈ limitingSubdiff (fun z ↦ (φ z : EReal)) xBar :=
    (mem_innerLimitingSubdiff_iff).1 hv
  have hmem_clarke : innerSL ℝ v ∈ clarkeSubdiff φ xBar := by
    rcases (mem_limitingSubdiff_iff).1 hmem_lim with ⟨_, _, u, η, hη, hu, _, hlim⟩
    exact mem_clarkeSubdiff_of_tendsto hlip.isLocallyLipschitzAt hu
      (fun k ↦ frechetSubdiff_coe_subset_clarkeSubdiff φ (u k) (hη k)) hlim
  have hnorm_dual : ‖innerSL ℝ v‖ ≤ L := hlip.norm_le_of_mem_clarkeSubdiff hmem_clarke
  have hiso : ‖innerSL ℝ v‖ = ‖v‖ := by
    rw [← toDual_eq_innerSL, LinearIsometryEquiv.norm_map]
  rwa [hiso] at hnorm_dual

private lemma innerFrechetSubdiff_congr_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ ψ : H → EReal} {x : H} (hfg : φ =ᶠ[𝓝 x] ψ) :
    innerFrechetSubdiff φ x = innerFrechetSubdiff ψ x := by
  have hsub : ∀ {f g : H → EReal}, f =ᶠ[𝓝 x] g →
      innerFrechetSubdiff f x ⊆ innerFrechetSubdiff g x := by
    intro f g heq v hv
    rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff] at hv ⊢
    refine ⟨heq.eq_of_nhds ▸ hv.1, heq.eq_of_nhds ▸ hv.2.1, fun ε hε ↦ ?_⟩
    filter_upwards [hv.2.2 ε hε, heq] with y hy1 hy2
    rwa [← heq.eq_of_nhds, ← hy2]
  exact Subset.antisymm (hsub hfg) (hsub hfg.symm)

/-- Boundedness of the Mordukhovich limiting subdifferential for an extended-real function
that is finite and locally Lipschitz on a neighborhood of `xBar`. -/
theorem norm_le_of_mem_innerLimitingSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {φ : H → EReal} {xBar v : H}
    (hL : 0 ≤ L) (hfin : ∀ᶠ y in 𝓝 xBar, φ y ≠ ⊥ ∧ φ y ≠ ⊤)
    (hlip : ∃ U ∈ 𝓝 xBar, ∀ y ∈ U, ∀ z ∈ U, |(φ y).toReal - (φ z).toReal| ≤ L * ‖y - z‖)
    (hv : v ∈ innerLimitingSubdiff φ xBar) :
    ‖v‖ ≤ L := by
  obtain ⟨U₁, hfinU, hU₁⟩ := eventually_nhds_iff.1 hfin
  rcases hlip with ⟨U₂, hU₂, hlipU⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hU₁.1.mem_nhds hU₁.2) hU₂)
  let ψ : H → ℝ := fun z ↦ (φ z).toReal
  have hψ_lip : IsLocallyLipschitzWithAt L ψ xBar := by
    refine ⟨hL, Metric.ball xBar r, Metric.ball_mem_nhds xBar hr, fun y hy z hz ↦ ?_⟩
    exact hlipU y (hball hy).2 z (hball hz).2
  have heq : φ =ᶠ[𝓝 xBar] fun z ↦ (ψ z : EReal) := by
    filter_upwards [Metric.ball_mem_nhds xBar hr] with y hy
    exact (EReal.coe_toReal (hfinU y (hball hy).1).2 (hfinU y (hball hy).1).1).symm
  have hv_psi : v ∈ innerLimitingSubdiff (fun z ↦ (ψ z : EReal)) xBar := by
    rw [mem_innerLimitingSubdiff_iff_exists_seq] at hv ⊢
    rcases hv with ⟨_, _, u, d, hd, hu, hval, hd_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually heq.eventuallyEq_nhds)
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun k ↦ u (k + N), fun k ↦ d (k + N),
      fun k ↦ ?_, hu.comp (tendsto_add_atTop_nat N), ?_, hd_lim.comp (tendsto_add_atTop_nat N)⟩
    · rw [← innerFrechetSubdiff_congr_nhds (hN (k + N) (Nat.le_add_left N k))]
      exact hd (k + N)
    · change Tendsto (fun k ↦ ((ψ (u (k + N)) : EReal)).toReal) atTop
        (𝓝 ((ψ xBar : EReal)).toReal)
      simp only [EReal.toReal_coe]
      exact hval.comp (tendsto_add_atTop_nat N)
  exact norm_le_of_mem_innerLimitingSubdiff_real hψ_lip hv_psi

/-! ### Non-Degeneracy and Sharpness Witnesses for Subdifferential Calculus -/

/-- Non-degenerate witness separating `(1 / 2)`-stationarity from exact (`0`-)stationarity for a
proper extended-real potential. -/
theorem exists_nontrivial_isEpsStationary :
    ∃ (φ : ℝ → EReal) (x : ℝ),
      IsProperPotential φ ∧ IsEpsStationary φ (1 / 2) x ∧ ¬ IsEpsStationary φ 0 x := by
  let f : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t
  let φ : ℝ → EReal := fun t ↦ (f t : EReal)
  have hzero_sub : innerLimitingSubdiff (fun _ : ℝ ↦ (0 : EReal)) 0 = {(0 : ℝ)} := by
    ext v
    simp only [mem_singleton_iff]
    constructor
    · intro hv
      have hlip0 : IsLocallyLipschitzWithAt (0 : ℝ) (fun _ : ℝ ↦ (0 : ℝ)) 0 :=
        ⟨le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩
      exact norm_le_zero_iff.1 (norm_le_of_mem_innerLimitingSubdiff_real hlip0 hv)
    · rintro rfl
      have hprop0 : IsProperPotential (fun _ : ℝ ↦ (0 : EReal)) :=
        ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      exact fermat_rule_limiting hprop0 ((mem_effectiveDomain_iff).2 (EReal.coe_lt_top _))
        isLocalMin_const
  have hf_cd : ContDiffAt ℝ 1 f 0 :=
    (contDiff_const.mul contDiff_id).contDiffAt
  have hgrad : gradient f 0 = 1 / 2 := by
    have hd : HasDerivAt f (1 / 2 : ℝ) 0 := by
      simpa [f] using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
    exact hd.hasGradientAt.gradient
  have hsum := innerLimitingSubdiff_add_coe_of_contDiffAt
    (φ := fun _ : ℝ ↦ (0 : EReal)) hf_cd
  have hfun_eq : (fun y : ℝ ↦ (f y : EReal) + (0 : EReal)) = φ := by
    ext y
    simp [φ]
  rw [hfun_eq, hzero_sub, hgrad] at hsum
  have hsub_eq : innerLimitingSubdiff φ 0 = {1 / 2} := by
    rw [hsum]
    ext w
    simp
  refine ⟨φ, 0, ?_, ?_, ?_⟩
  · exact ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  · refine ⟨(mem_effectiveDomain_iff).2 (EReal.coe_lt_top _), 1 / 2, ?_, ?_⟩
    · rw [hsub_eq]
      exact mem_singleton _
    · norm_num
  · rintro ⟨_, η, hη, hnorm⟩
    rw [hsub_eq, mem_singleton_iff] at hη
    subst hη
    norm_num at hnorm

/-- Negative stationarity witness: no point outside the effective domain of `φ` can be
`ε`-stationary. -/
theorem not_isEpsStationary_of_not_mem_effectiveDomain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {ε : ℝ} {x : H} (hx : x ∉ effectiveDomain φ) :
    ¬ IsEpsStationary φ ε x :=
  fun hstat ↦ hx hstat.1

/-- Negative subgradient witness: any vector with norm strictly exceeding the local Lipschitz
modulus `L` cannot lie in the Mordukhovich limiting subdifferential. -/
theorem not_mem_innerLimitingSubdiff_of_gt_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {φ : H → ℝ} {xBar v : H}
    (hlip : IsLocallyLipschitzWithAt L φ xBar) (hv : L < ‖v‖) :
    v ∉ innerLimitingSubdiff (fun z ↦ (φ z : EReal)) xBar :=
  fun hmem ↦ not_le_of_gt hv (norm_le_of_mem_innerLimitingSubdiff_real hlip hmem)

end VariationalAnalysis
