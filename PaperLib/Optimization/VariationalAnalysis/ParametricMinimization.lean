/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Parametric Minimization, Subdifferentiation of Value Functions, and Proximal Convergence

This module develops nonsmooth parametric optimization and proximal limit theory on real normed and
inner product spaces, built on `VariationalAnalysis.IsLevelBoundedLocallyUniformly`,
`VariationalAnalysis.frechetSubdiff`, `VariationalAnalysis.limitingSubdiff`,
`VariationalAnalysis.innerLimitingSubdiff`, `VariationalAnalysis.highOrderProxOp`,
`VariationalAnalysis.IsHighOrderProxBounded`, and `VariationalAnalysis.charIndicator`:

1. **Parametric optimal value and argmin mapping**: `VariationalAnalysis.paramValue` and
   `VariationalAnalysis.paramArgmin`, with full attainment, finiteness, and global-minimizer APIs.
2. **Parametric minimization regularity**: under lower semicontinuity and local uniform level
   boundedness in a finite-dimensional decision space `F`, finiteness from below
   (`paramValue_ne_bot`), existence (`nonempty_paramArgmin_of_ne_top`) and compactness
   (`isCompact_paramArgmin`) of argmin sets, lower semicontinuity of the optimal value function
   (`lowerSemicontinuous_paramValue`), outer semicontinuity with value convergence
   (`paramArgmin_outer_semicontinuous`), and uniform/local boundedness of argmin images
   (`isBounded_iUnion_paramArgmin_of_bddAbove`,
   `isBounded_iUnion_paramArgmin_of_isBounded_of_bddAbove`,
   `exists_mem_nhds_isBounded_iUnion_paramArgmin`).
3. **Subdifferentiation of optimal value functions**: `VariationalAnalysis.paramSubdiffSet`,
   `VariationalAnalysis.innerParamSubdiffSet`, Fréchet subdifferential inclusion
   (`frechetSubdiff_paramValue_subset`), limiting and Hilbert primal subdifferential inclusions
   (`limitingSubdiff_paramValue_subset`, `innerLimitingSubdiff_paramValue_subset`), closedness
   (`isClosed_paramSubdiffSet`, `isClosed_innerParamSubdiffSet`), and exact smooth-plus-separable
   splitting (`mem_limitingSubdiff_add_snd_iff`, `mem_paramSubdiffSet_add_snd_iff`,
   `mem_innerParamSubdiffSet_add_snd_iff`,
   `mem_innerParamSubdiffSet_add_snd_iff_of_finiteDimensional`).
4. **Proximal convergence as $\mu \to 0^+$ and metric projections**: uniform boundedness
   (`isBounded_of_mem_highOrderProxOp_two_tendsto_zero`) and convergence to the base point
   (`tendsto_of_mem_highOrderProxOp_two_tendsto_zero`) of order-2 proximal points of proper
   prox-bounded potentials as $\mu \to 0^+$, exact metric-projection characterization of
   `highOrderProxOp (charIndicator D) 2 μ` (`mem_highOrderProxOp_charIndicator_two_iff`), and
   interior fixedness (`eq_of_mem_highOrderProxOp_charIndicator_of_mem_interior`).
5. **Non-vacuity and sharpness witnesses**: nontrivial attainment and subdifferential exactness,
   strict inclusion $\partial(\inf_z P(\cdot, z))(0) \subsetneq S_P(0)$ for a nonconvex parametric
   problem, and failure of lower semicontinuity of `paramValue` when local uniform level
   boundedness fails.

## Main declarations

- `VariationalAnalysis.paramValue`, `VariationalAnalysis.paramArgmin`.
- `VariationalAnalysis.paramValue_ne_bot`, `VariationalAnalysis.nonempty_paramArgmin_of_ne_top`,
  `VariationalAnalysis.isCompact_paramArgmin`,
  `VariationalAnalysis.lowerSemicontinuous_paramValue`,
  `VariationalAnalysis.paramArgmin_outer_semicontinuous`,
  `VariationalAnalysis.isBounded_iUnion_paramArgmin_of_bddAbove`,
  `VariationalAnalysis.isBounded_iUnion_paramArgmin_of_isBounded_of_bddAbove`,
  `VariationalAnalysis.exists_mem_nhds_isBounded_iUnion_paramArgmin`.
- `VariationalAnalysis.paramSubdiffSet`, `VariationalAnalysis.innerParamSubdiffSet`,
  `VariationalAnalysis.frechetSubdiff_paramValue_subset`,
  `VariationalAnalysis.limitingSubdiff_paramValue_subset`,
  `VariationalAnalysis.innerLimitingSubdiff_paramValue_subset`,
  `VariationalAnalysis.isClosed_paramSubdiffSet`,
  `VariationalAnalysis.isClosed_innerParamSubdiffSet`,
  `VariationalAnalysis.mem_limitingSubdiff_add_snd_iff`,
  `VariationalAnalysis.mem_paramSubdiffSet_add_snd_iff`,
  `VariationalAnalysis.mem_innerParamSubdiffSet_add_snd_iff`,
  `VariationalAnalysis.mem_innerParamSubdiffSet_add_snd_iff_of_finiteDimensional`.
- `VariationalAnalysis.isBounded_of_mem_highOrderProxOp_two_tendsto_zero`,
  `VariationalAnalysis.tendsto_of_mem_highOrderProxOp_two_tendsto_zero`,
  `VariationalAnalysis.mem_highOrderProxOp_charIndicator_two_iff`,
  `VariationalAnalysis.eq_of_mem_highOrderProxOp_charIndicator_of_mem_interior`.
- `VariationalAnalysis.exists_nontrivial_paramValue_attainment_and_subdiff`,
  `VariationalAnalysis.exists_nontrivial_limitingSubdiff_paramValue_ssubset`,
  `VariationalAnalysis.exists_nontrivial_not_lowerSemicontinuous_paramValue`.

## References

* Alberto De Marchi, *Implicit augmented Lagrangian and generalized optimization*,
  arXiv:2302.00363 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Parametric Optimal Value and Argmin Mapping -/

section ParamBasic

variable {E F : Type*}

/-- The parametric optimal value function (inf-projection) `p(x) := ⨅ z : F, P (x, z)` associated
with an extended-real bivariate objective `P : E × F → EReal`. -/
noncomputable def paramValue (P : E × F → EReal) (x : E) : EReal :=
  ⨅ z : F, P (x, z)

/-- Definitional unfolding of `VariationalAnalysis.paramValue`. -/
theorem paramValue_def (P : E × F → EReal) :
    paramValue P = fun x ↦ ⨅ z : F, P (x, z) := rfl

/-- Pointwise infimum formula for `VariationalAnalysis.paramValue`. -/
theorem paramValue_eq_iInf (P : E × F → EReal) (x : E) :
    paramValue P x = ⨅ z : F, P (x, z) := rfl

/-- Pointwise upper bound on `paramValue P x` by any feasible decision `z : F`. -/
theorem paramValue_le (P : E × F → EReal) (x : E) (z : F) :
    paramValue P x ≤ P (x, z) :=
  iInf_le (fun w : F ↦ P (x, w)) z

/-- Lower-bound characterization of `paramValue P x`. -/
theorem le_paramValue_iff {P : E × F → EReal} {x : E} {c : EReal} :
    c ≤ paramValue P x ↔ ∀ z : F, c ≤ P (x, z) :=
  le_iInf_iff

/-- The parametric argmin mapping `P_arg(x)`: the set of decisions `z : F` attaining the finite
optimal value `paramValue P x` (empty when `paramValue P x` is `⊥` or `⊤`). -/
def paramArgmin (P : E × F → EReal) (x : E) : Set F :=
  {z : F | paramValue P x ≠ ⊥ ∧ paramValue P x ≠ ⊤ ∧ P (x, z) = paramValue P x}

/-- Definitional unfolding of `VariationalAnalysis.paramArgmin`. -/
theorem paramArgmin_def (P : E × F → EReal) (x : E) :
    paramArgmin P x =
      {z : F | paramValue P x ≠ ⊥ ∧ paramValue P x ≠ ⊤ ∧ P (x, z) = paramValue P x} := rfl

/-- Membership characterization for `VariationalAnalysis.paramArgmin`. -/
@[simp, grind =]
theorem mem_paramArgmin_iff {P : E × F → EReal} {x : E} {z : F} :
    z ∈ paramArgmin P x ↔
      paramValue P x ≠ ⊥ ∧ paramValue P x ≠ ⊤ ∧ P (x, z) = paramValue P x := Iff.rfl

/-- Any parameter admitting an element in `paramArgmin P x` satisfies `paramValue P x ≠ ⊥`. -/
theorem paramValue_ne_bot_of_mem_paramArgmin {P : E × F → EReal} {x : E} {z : F}
    (hz : z ∈ paramArgmin P x) : paramValue P x ≠ ⊥ := hz.1

/-- Any parameter admitting an element in `paramArgmin P x` satisfies `paramValue P x ≠ ⊤`. -/
theorem paramValue_ne_top_of_mem_paramArgmin {P : E × F → EReal} {x : E} {z : F}
    (hz : z ∈ paramArgmin P x) : paramValue P x ≠ ⊤ := hz.2.1

/-- At any `z ∈ paramArgmin P x`, the objective value satisfies `P (x, z) ≠ ⊥`. -/
theorem apply_ne_bot_of_mem_paramArgmin {P : E × F → EReal} {x : E} {z : F}
    (hz : z ∈ paramArgmin P x) : P (x, z) ≠ ⊥ := hz.2.2.symm ▸ hz.1

/-- At any `z ∈ paramArgmin P x`, the objective value satisfies `P (x, z) ≠ ⊤`. -/
theorem apply_ne_top_of_mem_paramArgmin {P : E × F → EReal} {x : E} {z : F}
    (hz : z ∈ paramArgmin P x) : P (x, z) ≠ ⊤ := hz.2.2.symm ▸ hz.2.1

/-- Every `z ∈ paramArgmin P x` globally minimizes `w ↦ P (x, w)` over `F`. -/
theorem isMinOn_of_mem_paramArgmin {P : E × F → EReal} {x : E} {z : F}
    (hz : z ∈ paramArgmin P x) : IsMinOn (fun w : F ↦ P (x, w)) Set.univ z :=
  isMinOn_univ_iff.2 fun w ↦ hz.2.2.le.trans (paramValue_le P x w)

/-- A global minimizer of `w ↦ P (x, w)` with finite value belongs to `paramArgmin P x`. -/
theorem mem_paramArgmin_of_isMinOn {P : E × F → EReal} {x : E} {z : F}
    (hbot : P (x, z) ≠ ⊥) (htop : P (x, z) ≠ ⊤)
    (hmin : IsMinOn (fun w : F ↦ P (x, w)) Set.univ z) : z ∈ paramArgmin P x := by
  have heq : P (x, z) = paramValue P x :=
    le_antisymm (le_paramValue_iff.2 fun w ↦ isMinOn_univ_iff.1 hmin w) (paramValue_le P x z)
  exact ⟨heq ▸ hbot, heq ▸ htop, heq⟩

/-- Real-valued attainment identity for `z ∈ paramArgmin P x`. -/
theorem toReal_paramValue_eq_of_mem_paramArgmin {P : E × F → EReal} {x : E} {z : F}
    (hz : z ∈ paramArgmin P x) : (paramValue P x).toReal = (P (x, z)).toReal :=
  congrArg EReal.toReal hz.2.2.symm

end ParamBasic

/-! ### Parametric Minimization Regularity -/

section ParamRegularity

private lemma exists_mem_closedBall_isMinOn_of_levelBounded
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P : E × F → EReal}
    (hbot : ∀ q, P q ≠ ⊥) (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) {x : E} (hx_top : paramValue P x ≠ ⊤) :
    (paramArgmin P x).Nonempty := by
  have hex : ∃ z₀ : F, P (x, z₀) ≠ ⊤ := by
    by_contra hall; push Not at hall
    exact hx_top (le_antisymm le_top (le_paramValue_iff.2 fun z ↦ (hall z).symm.le))
  obtain ⟨z₀, hz₀⟩ := hex
  let α : ℝ := (P (x, z₀)).toReal
  have hz₀_val : P (x, z₀) = (α : EReal) := (EReal.coe_toReal hz₀ (hbot (x, z₀))).symm
  obtain ⟨V, hV, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1 hlb) x α
  have hz₀_mem : z₀ ∈ Metric.closedBall (0 : F) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR x (mem_of_mem_nhds hV) z₀ hz₀_val.le
  have hlsc_z : LowerSemicontinuous (fun z : F ↦ P (x, z)) :=
    hlsc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z, _, hz_min⟩ :=
    (hlsc_z.lowerSemicontinuousOn (Metric.closedBall (0 : F) R)).exists_isMinOn
      ⟨z₀, hz₀_mem⟩ (isCompact_closedBall (0 : F) R)
  have hglobal : IsMinOn (fun w : F ↦ P (x, w)) Set.univ z := isMinOn_univ_iff.2 fun w ↦ by
    by_cases hw : P (x, w) ≤ (α : EReal)
    · refine hz_min ?_
      simpa [Metric.mem_closedBall, dist_zero_right] using hR x (mem_of_mem_nhds hV) w hw
    · push Not at hw
      exact (hz_min hz₀_mem).trans (hz₀_val.le.trans hw.le)
  exact ⟨z, mem_paramArgmin_of_isMinOn (hbot (x, z))
    (ne_top_of_le_ne_top (EReal.coe_ne_top α) ((hz_min hz₀_mem).trans hz₀_val.le)) hglobal⟩

/-- **Existence of parametric minimizers**: if `P : E × F → EReal` never takes `⊥`, is lower
semicontinuous, and is locally uniformly level-bounded in the finite-dimensional decision variable
`F`, then `paramArgmin P x` is nonempty whenever `paramValue P x ≠ ⊤`. -/
theorem nonempty_paramArgmin_of_ne_top
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P : E × F → EReal}
    (hbot : ∀ q, P q ≠ ⊥) (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) {x : E} (hx_top : paramValue P x ≠ ⊤) :
    (paramArgmin P x).Nonempty :=
  exists_mem_closedBall_isMinOn_of_levelBounded hbot hlsc hlb hx_top

/-- **Finiteness from below of `paramValue`**: if `P : E × F → EReal` never takes `⊥`, is lower
semicontinuous, and is locally uniformly level-bounded in the finite-dimensional decision
variable `F`, then `paramValue P x ≠ ⊥` for every `x : E`. -/
theorem paramValue_ne_bot
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P : E × F → EReal}
    (hbot : ∀ q, P q ≠ ⊥) (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) (x : E) :
    paramValue P x ≠ ⊥ := by
  by_cases htop : paramValue P x = ⊤
  · rw [htop]; exact top_ne_bot
  · obtain ⟨_, hz⟩ := nonempty_paramArgmin_of_ne_top hbot hlsc hlb htop
    exact paramValue_ne_bot_of_mem_paramArgmin hz

/-- **Compactness of `paramArgmin P x`**: under lower semicontinuity and local uniform level
boundedness in the finite-dimensional decision variable `F`, `paramArgmin P x` is compact for every
`x : E`. -/
theorem isCompact_paramArgmin
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P : E × F → EReal}
    (hlsc : LowerSemicontinuous P) (hlb : IsLevelBoundedLocallyUniformly P) (x : E) :
    IsCompact (paramArgmin P x) := by
  by_cases hbot : paramValue P x = ⊥
  · have hempty : paramArgmin P x = ∅ := eq_empty_of_forall_notMem fun _ hz ↦ hz.1 hbot
    rw [hempty]; exact isCompact_empty
  by_cases htop : paramValue P x = ⊤
  · have hempty : paramArgmin P x = ∅ := eq_empty_of_forall_notMem fun _ hz ↦ hz.2.1 htop
    rw [hempty]; exact isCompact_empty
  let α : ℝ := (paramValue P x).toReal
  have hα : (α : EReal) = paramValue P x := EReal.coe_toReal htop hbot
  obtain ⟨V, hV, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1 hlb) x α
  have hsub : paramArgmin P x ⊆ Metric.closedBall (0 : F) R := fun z hz ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hR x (mem_of_mem_nhds hV) z (hz.2.2.trans hα.symm).le
  have hlsc_z : LowerSemicontinuous (fun z : F ↦ P (x, z)) :=
    hlsc.comp (continuous_const.prodMk continuous_id)
  have heq : paramArgmin P x = (fun z : F ↦ P (x, z)) ⁻¹' Set.Iic (paramValue P x) := by
    ext z
    simp only [mem_paramArgmin_iff, Set.mem_preimage, Set.mem_Iic, hbot, htop, ne_eq,
      not_false_eq_true, true_and]
    exact ⟨le_of_eq, fun hle ↦ le_antisymm hle (paramValue_le P x z)⟩
  rw [heq]
  exact (isCompact_closedBall (0 : F) R).of_isClosed_subset
    (hlsc_z.isClosed_preimage _) (heq ▸ hsub)

/-- **Lower semicontinuity of `paramValue`**: if `P : E × F → EReal` never takes `⊥`, is lower
semicontinuous, and is locally uniformly level-bounded in the finite-dimensional decision variable
`F`, then `paramValue P` is lower semicontinuous on `E`. -/
theorem lowerSemicontinuous_paramValue
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P : E × F → EReal}
    (hbot : ∀ q, P q ≠ ⊥) (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) :
    LowerSemicontinuous (paramValue P) := by
  intro x c hc
  induction c with
  | top => exact False.elim (not_top_lt hc)
  | bot =>
    exact Eventually.of_forall fun u ↦
      bot_lt_iff_ne_bot.2 (paramValue_ne_bot hbot hlsc hlb u)
  | coe r =>
    obtain ⟨r', hrr', hr'_lt⟩ : ∃ r' : ℝ, r < r' ∧ (r' : EReal) < paramValue P x := by
      generalize hpx : paramValue P x = w at hc
      induction w with
      | bot => exact False.elim (not_lt_bot hc)
      | top => exact ⟨r + 1, by linarith, EReal.coe_lt_top _⟩
      | coe m =>
        rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hc
        exact ⟨(r + m) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨V, hV, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1 hlb) x r'
    let K : Set F := Metric.closedBall (0 : F) R
    have hK_comp : IsCompact K := isCompact_closedBall (0 : F) R
    have hex : ∀ z : F, ∃ U : Set E, ∃ W : Set F,
        IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ z ∈ W ∧
          ∀ u ∈ U, ∀ w ∈ W, (r' : EReal) < P (u, w) := fun z ↦ by
      have hz_lt : (r' : EReal) < P (x, z) := hr'_lt.trans_le (paramValue_le P x z)
      have hev : ∀ᶠ q : E × F in 𝓝 (x, z), (r' : EReal) < P q := hlsc (x, z) (r' : EReal) hz_lt
      rw [nhds_prod_eq] at hev
      obtain ⟨U₀, hU₀, W₀, hW₀, hsub⟩ := Filter.eventually_prod_iff.1 hev
      obtain ⟨U, hUU₀, hU_open, hxU⟩ := mem_nhds_iff.1 hU₀
      obtain ⟨W, hWW₀, hW_open, hzW⟩ := mem_nhds_iff.1 hW₀
      exact ⟨U, W, hU_open, hxU, hW_open, hzW, fun u hu w hw ↦ hsub (hUU₀ hu) (hWW₀ hw)⟩
    choose U W hU_open hxU hW_open hzW hUW using hex
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover W hW_open fun z _ ↦ Set.mem_iUnion.2 ⟨z, hzW z⟩
    have hU_mem : V ∩ (⋂ z ∈ s, U z) ∈ 𝓝 x :=
      Filter.inter_mem hV ((Filter.biInter_finset_mem s).2 fun z _ ↦ (hU_open z).mem_nhds (hxU z))
    refine Filter.mem_of_superset hU_mem fun u hu ↦ ?_
    refine (EReal.coe_lt_coe_iff.2 hrr').trans_le (le_paramValue_iff.2 fun w ↦ ?_)
    by_cases hwK : w ∈ K
    · obtain ⟨z, hzs, hwW⟩ := Set.mem_iUnion₂.1 (hs hwK)
      have huU : u ∈ U z := (Set.mem_iInter₂.1 hu.2) z hzs
      exact (hUW z u huU w hwW).le
    · by_contra hnot; push Not at hnot
      have hwR : ‖w‖ ≤ R := hR u hu.1 w hnot.le
      exact hwK (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hwR)

/-- **Outer semicontinuity of `paramArgmin` with value convergence**: if `P : E × F → EReal` is
lower semicontinuous and locally uniformly level-bounded, `u k → x` with `paramValue P x` finite and
`(paramValue P (u k)).toReal → (paramValue P x).toReal`, and `z k ∈ paramArgmin P (u k)`, then
`{z k}` is bounded and every convergent subsequence `z (σ k) → z_lim` satisfies
`z_lim ∈ paramArgmin P x` and `(P (u (σ k), z (σ k))).toReal → (P (x, z_lim)).toReal`. -/
theorem paramArgmin_outer_semicontinuous
    {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F] {P : E × F → EReal}
    (hlsc : LowerSemicontinuous P) (hlb : IsLevelBoundedLocallyUniformly P)
    {x : E} {u : ℕ → E} {z : ℕ → F}
    (hu : Tendsto u atTop (𝓝 x))
    (hx_bot : paramValue P x ≠ ⊥) (hx_top : paramValue P x ≠ ⊤)
    (hval : Tendsto (fun k ↦ (paramValue P (u k)).toReal) atTop (𝓝 (paramValue P x).toReal))
    (hz : ∀ k, z k ∈ paramArgmin P (u k)) :
    Bornology.IsBounded (Set.range z) ∧
      (∀ (σ : ℕ → ℕ) (z_lim : F), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 z_lim) →
        z_lim ∈ paramArgmin P x ∧
          Tendsto (fun k ↦ (P (u (σ k), z (σ k))).toReal) atTop (𝓝 (P (x, z_lim)).toReal)) := by
  let m : ℝ := (paramValue P x).toReal
  have hm_eq : (m : EReal) = paramValue P x := EReal.coe_toReal hx_top hx_bot
  obtain ⟨V, hV, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1 hlb) x (m + 1)
  have hev_bdd : ∀ᶠ k in atTop, ‖z k‖ ≤ R := by
    filter_upwards [hu.eventually hV,
      (tendsto_order.1 hval).2 (m + 1) (by linarith)] with k hku hk_lt
    refine hR (u k) hku (z k) ?_
    rw [(hz k).2.2, ← EReal.coe_toReal (paramValue_ne_top_of_mem_paramArgmin (hz k))
      (paramValue_ne_bot_of_mem_paramArgmin (hz k)), EReal.coe_le_coe_iff]
    exact hk_lt.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_bdd
  have hrange_bdd : Bornology.IsBounded (Set.range z) := by
    refine ((Set.finite_lt_nat N).image z |>.isBounded.union
      (Metric.isBounded_closedBall (x := (0 : F)) (r := R))).subset ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (by simpa [Metric.mem_closedBall, dist_zero_right] using hN k (not_lt.1 hk))
  refine ⟨hrange_bdd, fun σ z_lim hσ_mono hz_lim ↦ ?_⟩
  have hle_lim : P (x, z_lim) ≤ paramValue P x := by
    by_contra hgt; push Not at hgt
    obtain ⟨r, hmr, hr_lt⟩ : ∃ r : ℝ, m < r ∧ (r : EReal) < P (x, z_lim) := by
      generalize P (x, z_lim) = w at hgt ⊢
      induction w with
      | bot => exact False.elim (not_lt_bot hgt)
      | top => exact ⟨m + 1, by linarith, EReal.coe_lt_top _⟩
      | coe s =>
        rw [← hm_eq, EReal.coe_lt_coe_iff] at hgt
        exact ⟨(m + s) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have htend : Tendsto (fun k ↦ (u (σ k), z (σ k))) atTop (𝓝 (x, z_lim)) :=
      (hu.comp hσ_mono.tendsto_atTop).prodMk_nhds hz_lim
    have hev_gt : ∀ᶠ k in atTop, r < (paramValue P (u (σ k))).toReal := by
      filter_upwards [htend.eventually (hlsc (x, z_lim) (r : EReal) hr_lt)] with k hk
      rwa [gt_iff_lt, (hz (σ k)).2.2, ← EReal.coe_toReal
        (paramValue_ne_top_of_mem_paramArgmin (hz (σ k)))
        (paramValue_ne_bot_of_mem_paramArgmin (hz (σ k))), EReal.coe_lt_coe_iff] at hk
    linarith [ge_of_tendsto (hval.comp hσ_mono.tendsto_atTop) (hev_gt.mono fun _ h ↦ h.le)]
  have hz_lim_mem : z_lim ∈ paramArgmin P x :=
    ⟨hx_bot, hx_top, le_antisymm hle_lim (paramValue_le P x z_lim)⟩
  refine ⟨hz_lim_mem, ?_⟩
  rw [← toReal_paramValue_eq_of_mem_paramArgmin hz_lim_mem]
  exact (hval.comp hσ_mono.tendsto_atTop).congr fun k ↦
    toReal_paramValue_eq_of_mem_paramArgmin (hz (σ k))

/-- **Uniform boundedness of `paramArgmin` on compact sets where `paramValue P` is bounded above**:
if `P` is locally uniformly level-bounded, `K ⊆ E` is compact, and `paramValue P x ≤ α` on `K`,
then `⋃ x ∈ K, paramArgmin P x` is bounded in `F`. -/
theorem isBounded_iUnion_paramArgmin_of_bddAbove
    {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F] {P : E × F → EReal}
    (hlb : IsLevelBoundedLocallyUniformly P) {K : Set E} (hK : IsCompact K) {α : ℝ}
    (hα : ∀ x ∈ K, paramValue P x ≤ (α : EReal)) :
    Bornology.IsBounded (⋃ x ∈ K, paramArgmin P x) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hopen : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ R : ℝ,
      ∀ u ∈ U, ∀ z : F, P (u, z) ≤ (α : EReal) → ‖z‖ ≤ R := fun x ↦ by
    obtain ⟨V, hV, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1 hlb) x α
    obtain ⟨U, hUV, hU_open, hxU⟩ := mem_nhds_iff.1 hV
    exact ⟨U, hU_open, hxU, R, fun u hu z hz ↦ hR u (hUV hu) z hz⟩
  choose U hU_open hxU R hR using hopen
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩
  have hs_ne : s.Nonempty := let ⟨u, hu, _⟩ := Set.mem_iUnion₂.1 (hs hx₀); ⟨u, hu⟩
  refine (Metric.isBounded_closedBall (x := (0 : F)) (r := s.sup' hs_ne R)).subset fun z hz ↦ ?_
  obtain ⟨x, hxK, hzx⟩ := Set.mem_iUnion₂.1 hz
  obtain ⟨u, hus, hxu⟩ := Set.mem_iUnion₂.1 (hs hxK)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hR u x hxu z (hzx.2.2.trans_le (hα x hxK))).trans (Finset.le_sup' R hus)

/-- **Uniform boundedness of `paramArgmin` on bounded subsets of a finite-dimensional parameter
space**: if `P` is locally uniformly level-bounded, `V ⊆ E` is bounded in finite-dimensional `E`,
and `paramValue P x ≤ α` on `V`, then `⋃ x ∈ V, paramArgmin P x` is bounded in `F`. -/
theorem isBounded_iUnion_paramArgmin_of_isBounded_of_bddAbove
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SeminormedAddCommGroup F] {P : E × F → EReal}
    (hlb : IsLevelBoundedLocallyUniformly P) {V : Set E} (hV : Bornology.IsBounded V) {α : ℝ}
    (hα : ∀ x ∈ V, paramValue P x ≤ (α : EReal)) :
    Bornology.IsBounded (⋃ x ∈ V, paramArgmin P x) := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hopen : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ R : ℝ,
      ∀ u ∈ U, ∀ z : F, P (u, z) ≤ (α : EReal) → ‖z‖ ≤ R := fun x ↦ by
    obtain ⟨W, hW, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1 hlb) x α
    obtain ⟨U, hUW, hU_open, hxU⟩ := mem_nhds_iff.1 hW
    exact ⟨U, hU_open, hxU, R, fun u hu z hz ↦ hR u (hUW hu) z hz⟩
  choose U hU_open hxU R hR using hopen
  have hcomp : IsCompact (closure V) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hV.closure⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover U hU_open fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩
  have hs_ne : s.Nonempty :=
    let ⟨u, hu, _⟩ := Set.mem_iUnion₂.1 (hs (subset_closure hx₀)); ⟨u, hu⟩
  refine (Metric.isBounded_closedBall (x := (0 : F)) (r := s.sup' hs_ne R)).subset fun z hz ↦ ?_
  obtain ⟨x, hxV, hzx⟩ := Set.mem_iUnion₂.1 hz
  obtain ⟨u, hus, hxu⟩ := Set.mem_iUnion₂.1 (hs (subset_closure hxV))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hR u x hxu z (hzx.2.2.trans_le (hα x hxV))).trans (Finset.le_sup' R hus)

/-- **Local boundedness of `paramArgmin`**: if `P` is locally uniformly level-bounded and
`paramValue P` is bounded above by a real constant on a neighborhood of `x₀`, then
`⋃ x ∈ W, paramArgmin P x` is bounded in `F` for some neighborhood `W ∈ 𝓝 x₀`. -/
theorem exists_mem_nhds_isBounded_iUnion_paramArgmin
    {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F] {P : E × F → EReal}
    (hlb : IsLevelBoundedLocallyUniformly P) {x₀ : E} {V : Set E} (hV : V ∈ 𝓝 x₀) {α : ℝ}
    (hα : ∀ x ∈ V, paramValue P x ≤ (α : EReal)) :
    ∃ W ∈ 𝓝 x₀, Bornology.IsBounded (⋃ x ∈ W, paramArgmin P x) := by
  obtain ⟨U, hU, B, hB, hsub⟩ := hlb x₀ α
  refine ⟨V ∩ U, Filter.inter_mem hV hU, hB.subset fun z hz ↦ ?_⟩
  obtain ⟨x, ⟨hxV, hxU⟩, hzx⟩ := Set.mem_iUnion₂.1 hz
  exact hsub x hxU z (hzx.2.2.trans_le (hα x hxV))

end ParamRegularity

/-! ### Subdifferentiation of Optimal Value Functions -/

section ParamSubdiff

section ParamSubdiffDefs

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The parametric subdifferential upper-estimate set
`⋃ z ∈ paramArgmin P x, {ξ | ξ ∘ fst ∈ limitingSubdiff P (x, z)}`. -/
def paramSubdiffSet (P : E × F → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | ∃ z ∈ paramArgmin P x, ξ.comp (ContinuousLinearMap.fst ℝ E F) ∈ limitingSubdiff P (x, z)}

/-- Definitional unfolding of `VariationalAnalysis.paramSubdiffSet`. -/
theorem paramSubdiffSet_def (P : E × F → EReal) (x : E) :
    paramSubdiffSet P x =
      {ξ | ∃ z ∈ paramArgmin P x,
        ξ.comp (ContinuousLinearMap.fst ℝ E F) ∈ limitingSubdiff P (x, z)} := rfl

/-- Membership characterization for `VariationalAnalysis.paramSubdiffSet`. -/
@[simp, grind =]
theorem mem_paramSubdiffSet_iff {P : E × F → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ paramSubdiffSet P x ↔
      ∃ z ∈ paramArgmin P x,
        ξ.comp (ContinuousLinearMap.fst ℝ E F) ∈ limitingSubdiff P (x, z) := Iff.rfl

/-- **Fréchet subdifferential inclusion for optimal value functions**: for any bivariate objective
`P : E × F → EReal`, any `z ∈ paramArgmin P x`, and any `ξ ∈ frechetSubdiff (paramValue P) x`,
the lifted covector `ξ ∘ fst` belongs to `frechetSubdiff P (x, z)`. -/
theorem frechetSubdiff_paramValue_subset {P : E × F → EReal} {x : E} {z : F} {ξ : E →L[ℝ] ℝ}
    (hz : z ∈ paramArgmin P x) (hξ : ξ ∈ frechetSubdiff (paramValue P) x) :
    ξ.comp (ContinuousLinearMap.fst ℝ E F) ∈ frechetSubdiff P (x, z) := by
  refine ⟨apply_ne_bot_of_mem_paramArgmin hz, apply_ne_top_of_mem_paramArgmin hz, fun ε hε ↦ ?_⟩
  have hev := (continuous_fst.continuousAt (x := (x, z))).eventually (hξ.2.2 ε hε)
  filter_upwards [hev] with q hq
  refine le_trans ?_ (hq.trans (paramValue_le P q.1 q.2))
  rw [EReal.coe_le_coe_iff, ← toReal_paramValue_eq_of_mem_paramArgmin hz]
  change (paramValue P x).toReal + ξ (q.1 - x) - ε * ‖q - (x, z)‖ ≤
    (paramValue P x).toReal + ξ (q.1 - x) - ε * ‖q.1 - x‖
  have hle : ‖q.1 - x‖ ≤ ‖q - (x, z)‖ := norm_fst_le (q - (x, z))
  nlinarith

end ParamSubdiffDefs

section InnerParamSubdiffDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The primal (Riesz-identified) parametric subdifferential upper-estimate set in an inner
product parameter space `E`. -/
def innerParamSubdiffSet (P : E × F → EReal) (x : E) : Set E :=
  {v | ∃ z ∈ paramArgmin P x,
    (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E F) ∈ limitingSubdiff P (x, z)}

/-- Definitional unfolding of `VariationalAnalysis.innerParamSubdiffSet`. -/
theorem innerParamSubdiffSet_def (P : E × F → EReal) (x : E) :
    innerParamSubdiffSet P x =
      {v | ∃ z ∈ paramArgmin P x,
        (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E F) ∈ limitingSubdiff P (x, z)} := rfl

/-- Membership characterization for `VariationalAnalysis.innerParamSubdiffSet`. -/
@[simp, grind =]
theorem mem_innerParamSubdiffSet_iff {P : E × F → EReal} {x v : E} :
    v ∈ innerParamSubdiffSet P x ↔
      ∃ z ∈ paramArgmin P x,
        (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E F) ∈ limitingSubdiff P (x, z) := Iff.rfl

/-- Identification of `innerParamSubdiffSet` with the preimage of `paramSubdiffSet` under
`innerSL ℝ`. -/
theorem mem_innerParamSubdiffSet_iff_innerSL_mem {P : E × F → EReal} {x v : E} :
    v ∈ innerParamSubdiffSet P x ↔ innerSL ℝ v ∈ paramSubdiffSet P x := Iff.rfl

end InnerParamSubdiffDefs

section ParamSubdiffInclusion

/-- **Limiting subdifferential inclusion for optimal value functions**: under `∀ q, P q ≠ ⊥`,
lower semicontinuity, and local uniform level boundedness in the finite-dimensional decision
variable `F`, `limitingSubdiff (paramValue P) x ⊆ paramSubdiffSet P x`. -/
theorem limitingSubdiff_paramValue_subset
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : E × F → EReal} (hbot : ∀ q, P q ≠ ⊥) (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) (x : E) :
    limitingSubdiff (paramValue P) x ⊆ paramSubdiffSet P x := by
  rintro ξ ⟨hx_bot, hx_top, u, η, hmem, hu, hval, hη⟩
  choose z hz using fun k ↦ nonempty_paramArgmin_of_ne_top hbot hlsc hlb (hmem k).2.1
  obtain ⟨hbdd, hosc⟩ := paramArgmin_outer_semicontinuous hlsc hlb hu hx_bot hx_top hval hz
  obtain ⟨z_lim, _, σ, hσ_mono, hz_lim⟩ :=
    tendsto_subseq_of_bounded hbdd fun k ↦ Set.mem_range_self k
  obtain ⟨hz_lim_mem, hval_lim⟩ := hosc σ z_lim hσ_mono hz_lim
  have hc_fst : Continuous (fun ζ : E →L[ℝ] ℝ ↦ ζ.comp (ContinuousLinearMap.fst ℝ E F)) :=
    ((ContinuousLinearMap.compL ℝ (E × F) E ℝ).flip (ContinuousLinearMap.fst ℝ E F)).continuous
  refine ⟨z_lim, hz_lim_mem, apply_ne_bot_of_mem_paramArgmin hz_lim_mem,
    apply_ne_top_of_mem_paramArgmin hz_lim_mem,
    fun k ↦ (u (σ k), z (σ k)),
    fun k ↦ (η (σ k)).comp (ContinuousLinearMap.fst ℝ E F),
    fun k ↦ frechetSubdiff_paramValue_subset (hz (σ k)) (hmem (σ k)),
    (hu.comp hσ_mono.tendsto_atTop).prodMk_nhds hz_lim, hval_lim,
    (hc_fst.tendsto ξ).comp (hη.comp hσ_mono.tendsto_atTop)⟩

/-- **Primal limiting subdifferential inclusion for optimal value functions** on an inner product
parameter space `E`. -/
theorem innerLimitingSubdiff_paramValue_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : E × F → EReal} (hbot : ∀ q, P q ≠ ⊥) (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) (x : E) :
    innerLimitingSubdiff (paramValue P) x ⊆ innerParamSubdiffSet P x :=
  fun _ hv ↦ mem_innerParamSubdiffSet_iff_innerSL_mem.2
    (limitingSubdiff_paramValue_subset hbot hlsc hlb x hv)

/-- **Closedness of `paramSubdiffSet P x`**: under lower semicontinuity and local uniform level
boundedness in the finite-dimensional decision variable `F`, `paramSubdiffSet P x` is closed in
`E →L[ℝ] ℝ`. -/
theorem isClosed_paramSubdiffSet
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : E × F → EReal} (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) (x : E) :
    IsClosed (paramSubdiffSet P x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro η ξ hη hlim
  choose z hz hsub using hη
  obtain ⟨z_lim, hz_lim_mem, σ, hσ_mono, hz_lim⟩ :=
    (isCompact_paramArgmin hlsc hlb x).tendsto_subseq hz
  have hc_fst : Continuous (fun ζ : E →L[ℝ] ℝ ↦ ζ.comp (ContinuousLinearMap.fst ℝ E F)) :=
    ((ContinuousLinearMap.compL ℝ (E × F) E ℝ).flip (ContinuousLinearMap.fst ℝ E F)).continuous
  have hval : Tendsto (fun k ↦ (P (x, z (σ k))).toReal) atTop (𝓝 (P (x, z_lim)).toReal) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [← toReal_paramValue_eq_of_mem_paramArgmin hz_lim_mem,
        toReal_paramValue_eq_of_mem_paramArgmin (hz (σ k))]
  exact ⟨z_lim, hz_lim_mem, mem_limitingSubdiff_of_tendsto
    (apply_ne_bot_of_mem_paramArgmin hz_lim_mem) (apply_ne_top_of_mem_paramArgmin hz_lim_mem)
    (fun k ↦ hsub (σ k)) (tendsto_const_nhds.prodMk_nhds hz_lim) hval
    ((hc_fst.tendsto ξ).comp (hlim.comp hσ_mono.tendsto_atTop))⟩

/-- **Closedness of `innerParamSubdiffSet P x`** in an inner product parameter space `E`. -/
theorem isClosed_innerParamSubdiffSet
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : E × F → EReal} (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) (x : E) :
    IsClosed (innerParamSubdiffSet P x) :=
  (isClosed_paramSubdiffSet hlsc hlb x).preimage (innerSL ℝ).continuous

end ParamSubdiffInclusion

section SmoothSeparableSplitting

private lemma mem_frechetSubdiff_comp_snd
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → EReal} {x : E} {z : F} {η : E × F →L[ℝ] ℝ}
    (hη : η ∈ frechetSubdiff (fun q : E × F ↦ g q.2) (x, z)) :
    η.comp (ContinuousLinearMap.inl ℝ E F) = 0 ∧
      η.comp (ContinuousLinearMap.inr ℝ E F) ∈ frechetSubdiff g z := by
  rcases hη with ⟨hbot, htop, hineq⟩
  dsimp only at hbot htop
  refine ⟨?_, ⟨hbot, htop, fun ε hε ↦ ?_⟩⟩
  · have hle : ∀ v : E, η (v, 0) ≤ 0 := fun v ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
      have hε : 0 < δ / (‖v‖ + 1) := div_pos hδ (by positivity)
      have hcont : ContinuousAt (fun t : ℝ ↦ (x + t • v, z)) 0 :=
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
      have hev := hcont.eventually (by simpa only [zero_smul, add_zero] using hineq _ hε)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
      let t : ℝ := r / 2
      have ht : 0 < t := half_pos hr
      have hi := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hr)
      have hsub : (x + t • v, z) - (x, z) = t • (v, (0 : F)) := by ext <;> simp
      have hnorm : ‖t • (v, (0 : F))‖ = t * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, Prod.norm_def, norm_zero,
          max_eq_left (norm_nonneg v)]
      conv_rhs at hi => rw [← EReal.coe_toReal htop hbot]
      rw [hsub, map_smul, smul_eq_mul, hnorm, EReal.coe_le_coe_iff] at hi
      have hdiv : η (v, 0) ≤ (δ / (‖v‖ + 1)) * ‖v‖ := (mul_le_mul_iff_right₀ ht).1 (by linarith)
      have hbd : (δ / (‖v‖ + 1)) * ‖v‖ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
      linarith
    ext v; change η (v, 0) = 0
    exact le_antisymm (hle v) (by
      have hneg := hle (-v)
      have : (-v, (0 : F)) = -(v, (0 : F)) := by ext <;> simp
      rw [this, map_neg] at hneg; linarith)
  · have hcont : ContinuousAt (fun w : F ↦ (x, w)) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually (hineq ε hε)] with w hw
    have hsub : (x, w) - (x, z) = ((0 : E), w - z) := by ext <;> simp
    have hnorm : ‖((0 : E), w - z)‖ = ‖w - z‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    change (((g z).toReal + η ((0 : E), w - z) - ε * ‖w - z‖ : ℝ) : EReal) ≤ g w
    simpa only [hsub, hnorm] using hw

private lemma mem_limitingSubdiff_comp_snd_iff
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → EReal} {x : E} {z : F} {ω : E × F →L[ℝ] ℝ} :
    ω ∈ limitingSubdiff (fun q : E × F ↦ g q.2) (x, z) ↔
      ω.comp (ContinuousLinearMap.inl ℝ E F) = 0 ∧
        ω.comp (ContinuousLinearMap.inr ℝ E F) ∈ limitingSubdiff g z := by
  constructor
  · rintro ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
    have hsplit := fun n ↦ mem_frechetSubdiff_comp_snd (hmem n)
    have hc_inl : Continuous (fun ζ : E × F →L[ℝ] ℝ ↦ ζ.comp (ContinuousLinearMap.inl ℝ E F)) :=
      ((ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip (ContinuousLinearMap.inl ℝ E F)).continuous
    have hc_inr : Continuous (fun ζ : E × F →L[ℝ] ℝ ↦ ζ.comp (ContinuousLinearMap.inr ℝ E F)) :=
      ((ContinuousLinearMap.compL ℝ F (E × F) ℝ).flip (ContinuousLinearMap.inr ℝ E F)).continuous
    refine ⟨tendsto_nhds_unique ((hc_inl.tendsto ω).comp hη)
      (tendsto_const_nhds.congr fun n ↦ (hsplit n).1.symm),
      ⟨hbot, htop, fun n ↦ (u n).2, fun n ↦ (η n).comp (ContinuousLinearMap.inr ℝ E F),
        fun n ↦ (hsplit n).2, (continuous_snd.tendsto (x, z)).comp hu, hval,
        (hc_inr.tendsto ω).comp hη⟩⟩
  · rintro ⟨hinl, hinr⟩
    have h0 : (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff (fun _ : E ↦ (0 : EReal)) x :=
      zero_mem_limitingSubdiff_of_isLocalMin (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
        isLocalMin_const
    have hprod := mem_limitingSubdiff_add_prod h0 hinr
    have hfun : (fun q : E × F ↦ (0 : EReal) + g q.2) = fun q : E × F ↦ g q.2 := by
      ext q; simp
    have hlin : (0 : E →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E F) +
        (ω.comp (ContinuousLinearMap.inr ℝ E F)).comp (ContinuousLinearMap.snd ℝ E F) = ω := by
      apply ContinuousLinearMap.ext; rintro ⟨u, w⟩
      have hdecomp : (u, w) = (u, (0 : F)) + ((0 : E), w) := by ext <;> simp
      have hu0 : ω (u, 0) = 0 := congrArg (· u) hinl
      change 0 + ω (0, w) = ω (u, w)
      conv_rhs => rw [hdecomp, map_add, hu0]
    rwa [hfun, hlin] at hprod

/-- **Smooth-plus-separable limiting subdifferential splitting**: for `F_sm : E × F → ℝ` that is
`C¹` at `(x, z)` and `g : F → EReal`, a lifted covector `ξ ∘ fst` belongs to
`limitingSubdiff (fun q ↦ (F_sm q : EReal) + g q.2) (x, z)` if and only if `ξ` equals the partial
Fréchet derivative `fderiv ℝ (fun u ↦ F_sm (u, z)) x` and
`-(fderiv ℝ (fun w ↦ F_sm (x, w)) z) ∈ limitingSubdiff g z`. -/
theorem mem_limitingSubdiff_add_snd_iff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_sm : E × F → ℝ} {g : F → EReal} {x : E} {z : F} {ξ : E →L[ℝ] ℝ}
    (hF : ContDiffAt ℝ 1 F_sm (x, z)) :
    ξ.comp (ContinuousLinearMap.fst ℝ E F) ∈
        limitingSubdiff (fun q : E × F ↦ (F_sm q : EReal) + g q.2) (x, z) ↔
      ξ = fderiv ℝ (fun u ↦ F_sm (u, z)) x ∧
        -(fderiv ℝ (fun w ↦ F_sm (x, w)) z) ∈ limitingSubdiff g z := by
  have hcomm : (fun q : E × F ↦ (F_sm q : EReal) + g q.2) =
      fun q : E × F ↦ g q.2 + (F_sm q : EReal) := funext fun q ↦ add_comm _ _
  rw [hcomm, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hF, mem_limitingSubdiff_comp_snd_iff]
  have hdiff : HasFDerivAt F_sm (fderiv ℝ F_sm (x, z)) (x, z) :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hfd_x : fderiv ℝ (fun u : E ↦ F_sm (u, z)) x =
      (fderiv ℝ F_sm (x, z)).comp (ContinuousLinearMap.inl ℝ E F) := by
    have hinl : HasFDerivAt (fun u : E ↦ (u, z)) (ContinuousLinearMap.inl ℝ E F) x := by
      simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
    exact (hdiff.comp x hinl).fderiv
  have hfd_z : fderiv ℝ (fun w : F ↦ F_sm (x, w)) z =
      (fderiv ℝ F_sm (x, z)).comp (ContinuousLinearMap.inr ℝ E F) := by
    have hinr : HasFDerivAt (fun w : F ↦ (x, w)) (ContinuousLinearMap.inr ℝ E F) z := by
      simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
    exact (hdiff.comp z hinr).fderiv
  have h1 : (ξ.comp (ContinuousLinearMap.fst ℝ E F) - fderiv ℝ F_sm (x, z)).comp
      (ContinuousLinearMap.inl ℝ E F) = ξ - fderiv ℝ (fun u : E ↦ F_sm (u, z)) x := by
    rw [hfd_x]; ext u; simp
  have h2 : (ξ.comp (ContinuousLinearMap.fst ℝ E F) - fderiv ℝ F_sm (x, z)).comp
      (ContinuousLinearMap.inr ℝ E F) = -(fderiv ℝ (fun w : F ↦ F_sm (x, w)) z) := by
    rw [hfd_z]; ext w; simp
  rw [h1, h2, sub_eq_zero]

/-- Dual-space characterization of `paramSubdiffSet` for a smooth-plus-separable objective
`(x, z) ↦ (F_sm (x, z) : EReal) + g z`. -/
theorem mem_paramSubdiffSet_add_snd_iff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_sm : E × F → ℝ} {g : F → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hF : ∀ z ∈ paramArgmin (fun q : E × F ↦ (F_sm q : EReal) + g q.2) x,
      ContDiffAt ℝ 1 F_sm (x, z)) :
    ξ ∈ paramSubdiffSet (fun q : E × F ↦ (F_sm q : EReal) + g q.2) x ↔
      ∃ z ∈ paramArgmin (fun q : E × F ↦ (F_sm q : EReal) + g q.2) x,
        ξ = fderiv ℝ (fun u ↦ F_sm (u, z)) x ∧
          -(fderiv ℝ (fun w ↦ F_sm (x, w)) z) ∈ limitingSubdiff g z := by
  rw [mem_paramSubdiffSet_iff]
  exact exists_congr fun z ↦ and_congr_right fun hz ↦ mem_limitingSubdiff_add_snd_iff (hF z hz)

private lemma innerSL_gradient_eq_fderiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (x : H) :
    innerSL ℝ (gradient f x) = fderiv ℝ f x := by
  have htoDual : InnerProductSpace.toDual ℝ H (gradient f x) = innerSL ℝ (gradient f x) := by
    ext v; rfl
  rw [← htoDual, gradient, LinearIsometryEquiv.apply_symm_apply]

/-- Hilbert-space characterization of `innerParamSubdiffSet` for a smooth-plus-separable
objective `(x, z) ↦ (F_sm (x, z) : EReal) + g z`. -/
theorem mem_innerParamSubdiffSet_add_snd_iff
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {F_sm : E × F → ℝ} {g : F → EReal} {x v : E}
    (hF : ∀ z ∈ paramArgmin (fun q : E × F ↦ (F_sm q : EReal) + g q.2) x,
      ContDiffAt ℝ 1 F_sm (x, z)) :
    v ∈ innerParamSubdiffSet (fun q : E × F ↦ (F_sm q : EReal) + g q.2) x ↔
      ∃ z ∈ paramArgmin (fun q : E × F ↦ (F_sm q : EReal) + g q.2) x,
        v = gradient (fun u ↦ F_sm (u, z)) x ∧
          -(gradient (fun w ↦ F_sm (x, w)) z) ∈ innerLimitingSubdiff g z := by
  rw [mem_innerParamSubdiffSet_iff_innerSL_mem, mem_paramSubdiffSet_add_snd_iff hF]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [← innerSL_gradient_eq_fderiv]
    exact ⟨fun h ↦ (InnerProductSpace.toDual ℝ E).injective (by ext u; exact congrArg (· u) h),
      fun h ↦ by rw [h]⟩
  · rw [mem_innerLimitingSubdiff_iff, map_neg, innerSL_gradient_eq_fderiv]

/-- Finite-dimensional inner-product characterization of `innerParamSubdiffSet` for a
smooth-plus-separable objective `(x, z) ↦ (F_sm (x, z) : EReal) + g z`. -/
theorem mem_innerParamSubdiffSet_add_snd_iff_of_finiteDimensional
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {F_sm : E × F → ℝ} {g : F → EReal} {x v : E}
    (hF : ∀ z ∈ paramArgmin (fun q : E × F ↦ (F_sm q : EReal) + g q.2) x,
      ContDiffAt ℝ 1 F_sm (x, z)) :
    v ∈ innerParamSubdiffSet (fun q : E × F ↦ (F_sm q : EReal) + g q.2) x ↔
      ∃ z ∈ paramArgmin (fun q : E × F ↦ (F_sm q : EReal) + g q.2) x,
        v = gradient (fun u ↦ F_sm (u, z)) x ∧
          -(gradient (fun w ↦ F_sm (x, w)) z) ∈ innerLimitingSubdiff g z :=
  mem_innerParamSubdiffSet_add_snd_iff hF

end SmoothSeparableSplitting

end ParamSubdiff

/-! ### Proximal Convergence as `μ → 0⁺` and Metric Projections -/

section ProxConvergenceAndProjection

/-- **Uniform boundedness of order-2 proximal points as `μ → 0⁺`**: for a proper, order-2
prox-bounded potential `g : F → EReal`, sequences `μ k > 0` with `μ k → 0`, bounded `v k`, and
`z k ∈ highOrderProxOp g 2 (μ k) (v k)`, the proximal sequence `{z k}` is bounded. -/
theorem isBounded_of_mem_highOrderProxOp_two_tendsto_zero
    {F : Type*} [SeminormedAddCommGroup F] {g : F → EReal}
    (hg : IsProperPotential g) (hpb : IsHighOrderProxBounded g 2)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_zero : Tendsto μ atTop (𝓝 0))
    {v z : ℕ → F} (hv_bdd : Bornology.IsBounded (Set.range v))
    (hz : ∀ k, z k ∈ highOrderProxOp g 2 (μ k) (v k)) :
    Bornology.IsBounded (Set.range z) := by
  obtain ⟨c, hc, b, hmin⟩ := (isHighOrderProxBounded_iff_exists_rpow_lower_bound one_lt_two).1 hpb
  obtain ⟨w₀, hw₀⟩ := hg.exists_ne_top
  obtain ⟨M₀, hM₀⟩ := hv_bdd.subset_closedBall (0 : F)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hv_norm : ∀ k, ‖v k‖ ≤ M := fun k ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ (Set.mem_range_self k) :
      ‖v k‖ ≤ M₀).trans (le_max_left _ _)
  let μ₀ : ℝ := 1 / (8 * (c + 1))
  have hμ₀_pos : 0 < μ₀ := by dsimp only [μ₀]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hμ_zero).2 μ₀ hμ₀_pos)
  let C : ℝ := 2 * μ₀ * |(g w₀).toReal - b| + (M + ‖w₀‖) ^ 2 + M ^ 2
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  let R : ℝ := Real.sqrt (4 * C)
  have hzk_bound : ∀ k ≥ N, ‖z k‖ ≤ R := fun k hk ↦ by
    have hμk_le : μ k ≤ μ₀ := (hN k hk).le
    have hopt := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp (hz k)) w₀
    have hzk_bot := apply_ne_bot_of_mem_highOrderProxOp (hz k)
    have hzk_top := apply_ne_top_of_mem_highOrderProxOp (hz k)
    rw [highOrderProxObj_apply, highOrderProxObj_apply,
      ← EReal.coe_toReal hzk_top hzk_bot, ← EReal.coe_toReal hw₀ (hg.ne_bot w₀),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      Real.rpow_two, Real.rpow_two] at hopt
    have hlb_z : b - c * ‖z k‖ ^ 2 ≤ (g (z k)).toReal := by
      have h1 := hmin (z k)
      rw [← EReal.coe_toReal hzk_top hzk_bot, EReal.coe_le_coe_iff, Real.rpow_two] at h1
      exact h1
    have h2μ_pos : 0 < 2 * μ k := by linarith [hμ_pos k]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      b - c * ‖z k‖ ^ 2 + ‖v k - z k‖ ^ 2 / (2 * μ k) ≤
        (g w₀).toReal + ‖v k - w₀‖ ^ 2 / (2 * μ k)) h2μ_pos.le
    rw [mul_add, mul_add, mul_div_cancel₀ _ h2μ_pos.ne', mul_div_cancel₀ _ h2μ_pos.ne'] at hmul
    have htri_sq : ‖z k‖ ^ 2 ≤ 2 * ‖v k - z k‖ ^ 2 + 2 * ‖v k‖ ^ 2 := by
      have htri : ‖z k‖ ≤ ‖v k - z k‖ + ‖v k‖ := by
        simpa [norm_sub_rev] using norm_le_norm_sub_add (z k) (v k)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖v k - z k‖ - ‖v k‖)]
    have h2μc : 2 * μ k * c ≤ 1 / 4 := by
      have h1 : 2 * μ k * c ≤ 2 * μ₀ * c := by nlinarith
      have h2 : 2 * μ₀ * c ≤ 1 / 4 := by
        dsimp only [μ₀]
        have hrew : 2 * (1 / (8 * (c + 1))) * c = c / (4 * (c + 1)) := by
          field_simp; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact h1.trans h2
    have hdiff_bd : 2 * μ k * ((g w₀).toReal - b) ≤ 2 * μ₀ * |(g w₀).toReal - b| :=
      calc 2 * μ k * ((g w₀).toReal - b) ≤ 2 * μ k * |(g w₀).toReal - b| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) h2μ_pos.le
        _ ≤ 2 * μ₀ * |(g w₀).toReal - b| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hvw_sq : ‖v k - w₀‖ ^ 2 ≤ (M + ‖w₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (v k) w₀).trans (by linarith [hv_norm k])) 2
    have hv_sq : ‖v k‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hv_norm k) 2
    have hzk_sq : ‖z k‖ ^ 2 ≤ 4 * C := by
      dsimp only [C]
      nlinarith [sq_nonneg ‖z k‖]
    exact (Real.sqrt_sq (norm_nonneg (z k))).symm.trans_le (Real.sqrt_le_sqrt hzk_sq)
  refine ((Set.finite_lt_nat N).image z |>.isBounded.union
    (Metric.isBounded_closedBall (x := (0 : F)) (r := R))).subset ?_
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < N
  · exact Or.inl ⟨k, hk, rfl⟩
  · exact Or.inr (by simpa [Metric.mem_closedBall, dist_zero_right] using hzk_bound k (not_lt.1 hk))

/-- **Convergence of order-2 proximal points as `μ → 0⁺`**: for a proper, order-2 prox-bounded
potential `g : F → EReal`, sequences `μ k > 0` with `μ k → 0`, `v k → v₀` with `g v₀ ≠ ⊤`, and
`z k ∈ highOrderProxOp g 2 (μ k) (v k)`, we have `z k → v₀`. -/
theorem tendsto_of_mem_highOrderProxOp_two_tendsto_zero
    {F : Type*} [SeminormedAddCommGroup F] {g : F → EReal}
    (hg : IsProperPotential g) (hpb : IsHighOrderProxBounded g 2)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_zero : Tendsto μ atTop (𝓝 0))
    {v z : ℕ → F} {v₀ : F} (hv : Tendsto v atTop (𝓝 v₀)) (hv₀ : g v₀ ≠ ⊤)
    (hz : ∀ k, z k ∈ highOrderProxOp g 2 (μ k) (v k)) :
    Tendsto z atTop (𝓝 v₀) := by
  have hv_bdd : Bornology.IsBounded (Set.range v) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually (Metric.ball_mem_nhds v₀ zero_lt_one))
    refine ((Set.finite_lt_nat N).image v |>.isBounded.union
      (Metric.isBounded_ball (x := v₀) (r := 1))).subset ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (hN k (not_lt.1 hk))
  have hz_bdd := isBounded_of_mem_highOrderProxOp_two_tendsto_zero hg hpb hμ_pos hμ_zero hv_bdd hz
  obtain ⟨c, hc, b, hmin⟩ := (isHighOrderProxBounded_iff_exists_rpow_lower_bound one_lt_two).1 hpb
  obtain ⟨R₀, hR₀⟩ := hz_bdd.subset_closedBall (0 : F)
  let R : ℝ := max R₀ 0
  have hz_norm : ∀ k, ‖z k‖ ≤ R := fun k ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ (Set.mem_range_self k) :
      ‖z k‖ ≤ R₀).trans (le_max_left _ _)
  let K : ℝ := (g v₀).toReal - (b - c * R ^ 2)
  have hsq_bound : ∀ k, ‖v k - z k‖ ^ 2 ≤ 2 * μ k * K + ‖v k - v₀‖ ^ 2 := fun k ↦ by
    have hopt := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp (hz k)) v₀
    have hzk_bot := apply_ne_bot_of_mem_highOrderProxOp (hz k)
    have hzk_top := apply_ne_top_of_mem_highOrderProxOp (hz k)
    rw [highOrderProxObj_apply, highOrderProxObj_apply,
      ← EReal.coe_toReal hzk_top hzk_bot, ← EReal.coe_toReal hv₀ (hg.ne_bot v₀),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      Real.rpow_two, Real.rpow_two] at hopt
    have hlb_z : b - c * R ^ 2 ≤ (g (z k)).toReal := by
      have h1 := hmin (z k)
      rw [← EReal.coe_toReal hzk_top hzk_bot, EReal.coe_le_coe_iff, Real.rpow_two] at h1
      have hsq_le : ‖z k‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hz_norm k) 2
      nlinarith
    have h2μ_pos : 0 < 2 * μ k := by linarith [hμ_pos k]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      b - c * R ^ 2 + ‖v k - z k‖ ^ 2 / (2 * μ k) ≤
        (g v₀).toReal + ‖v k - v₀‖ ^ 2 / (2 * μ k)) h2μ_pos.le
    rw [mul_add, mul_add, mul_div_cancel₀ _ h2μ_pos.ne', mul_div_cancel₀ _ h2μ_pos.ne'] at hmul
    dsimp only [K]; linarith
  have hv_sub : Tendsto (fun k ↦ ‖v k - v₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hv
  have hrhs_zero : Tendsto (fun k ↦ 2 * μ k * K + ‖v k - v₀‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 2 * μ k * K) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hμ_zero).mul_const K
    have h2 : Tendsto (fun k ↦ ‖v k - v₀‖ ^ 2) atTop (𝓝 0) := by
      simpa using hv_sub.pow 2
    simpa using h1.add h2
  have hsq_zero : Tendsto (fun k ↦ ‖v k - z k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _) hsq_bound hrhs_zero
  have hvz_zero : Tendsto (fun k ↦ ‖v k - z k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (v k - z k))
  refine tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_le_norm_sub_add_norm_sub (z k) (v k) v₀).trans_eq
        (by rw [norm_sub_rev (z k) (v k)]))
      (by simpa using hvz_zero.add hv_sub)

/-- **Metric projection characterization of the order-2 proximal operator of `charIndicator D`**:
for any subset `D : Set F` and `0 < μ`, `z ∈ highOrderProxOp (charIndicator D) 2 μ v` if and only
if `z ∈ D` and `‖v - z‖ ≤ ‖v - w‖` for every `w ∈ D`. -/
theorem mem_highOrderProxOp_charIndicator_two_iff
    {F : Type*} [SeminormedAddCommGroup F] {D : Set F} {μ : ℝ} (hμ : 0 < μ) {v z : F} :
    z ∈ highOrderProxOp (charIndicator D) 2 μ v ↔ z ∈ D ∧ ∀ w ∈ D, ‖v - z‖ ≤ ‖v - w‖ := by
  have h2μ : 0 < 2 * μ := by linarith
  constructor
  · intro hz
    have hzD : z ∈ D := by
      by_contra hnot
      exact apply_ne_top_of_mem_highOrderProxOp hz (charIndicator_of_notMem hnot)
    refine ⟨hzD, fun w hw ↦ ?_⟩
    have hle := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hz) w
    rw [highOrderProxObj_apply, highOrderProxObj_apply,
      charIndicator_of_mem hzD, charIndicator_of_mem hw, zero_add, zero_add,
      EReal.coe_le_coe_iff, Real.rpow_two, Real.rpow_two,
      div_le_div_iff_of_pos_right h2μ] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hle
  · rintro ⟨hzD, hmin⟩
    have hval : highOrderProxObj (charIndicator D) 2 μ v z =
        ((‖v - z‖ ^ (2 : ℝ) / (2 * μ) : ℝ) : EReal) := by
      rw [highOrderProxObj_apply, charIndicator_of_mem hzD, zero_add]
    refine mem_highOrderProxOp_of_isMinOn
      (hval ▸ EReal.coe_ne_bot _) (hval ▸ EReal.coe_ne_top _) (isMinOn_univ_iff.2 fun w ↦ ?_)
    by_cases hw : w ∈ D
    · rw [hval, highOrderProxObj_apply, charIndicator_of_mem hw, zero_add,
        EReal.coe_le_coe_iff, Real.rpow_two, Real.rpow_two]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hmin w hw) 2) h2μ.le
    · rw [hval, highOrderProxObj_apply, charIndicator_of_notMem hw,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- **Interior fixedness of metric projections**: if `z ∈ highOrderProxOp (charIndicator D) 2 μ v`
(`0 < μ`) and `z ∈ interior D`, then `z = v`. -/
theorem eq_of_mem_highOrderProxOp_charIndicator_of_mem_interior
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set F} {μ : ℝ} (hμ : 0 < μ)
    {v z : F} (hz : z ∈ highOrderProxOp (charIndicator D) 2 μ v) (hz_int : z ∈ interior D) :
    z = v := by
  by_contra hne
  have hnorm_pos : 0 < ‖v - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz_int)
  let t : ℝ := min (1 / 2) (r / (2 * ‖v - z‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let w : F := z + t • (v - z)
  have hwD : w ∈ D := hball (by
    rw [Metric.mem_ball, dist_eq_norm, show w - z = t • (v - z) by dsimp only [w]; abel,
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖v - z‖ ≤ (r / (2 * ‖v - z‖)) * ‖v - z‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
      _ = r / 2 := by field_simp [hnorm_pos.ne']
      _ < r := half_lt_self hr)
  have hle := ((mem_highOrderProxOp_charIndicator_two_iff hμ).1 hz).2 w hwD
  have hvw : v - w = (1 - t) • (v - z) := by
    dsimp only [w]; rw [sub_smul, one_smul]; abel
  rw [hvw, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht_lt_one.le)] at hle
  nlinarith

end ProxConvergenceAndProjection

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness for parametric attainment and subdifferential exactness: for
`P (x, z) = (x - z) ^ 2 + z ^ 2` on `ℝ × ℝ`, `P` is lower semicontinuous and locally uniformly
level-bounded, `paramValue P x = x ^ 2 / 2`, `paramArgmin P 1 = {1 / 2}`, and
`limitingSubdiff (paramValue P) 1 = paramSubdiffSet P 1 = {ContinuousLinearMap.id ℝ ℝ}`. -/
theorem exists_nontrivial_paramValue_attainment_and_subdiff :
    ∃ (P : ℝ × ℝ → EReal),
      (∀ q, P q ≠ ⊥) ∧ LowerSemicontinuous P ∧ IsLevelBoundedLocallyUniformly P ∧
      paramArgmin P 1 = {(1 / 2 : ℝ)} ∧
      limitingSubdiff (paramValue P) 1 = {ContinuousLinearMap.id ℝ ℝ} ∧
      paramSubdiffSet P 1 = {ContinuousLinearMap.id ℝ ℝ} := by
  let F_sm : ℝ × ℝ → ℝ := fun q ↦ (q.1 - q.2) ^ 2 + q.2 ^ 2
  let P : ℝ × ℝ → EReal := fun q ↦ (F_sm q : EReal)
  have hbot : ∀ q, P q ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hF_cont : Continuous F_sm := by fun_prop
  have hlsc : LowerSemicontinuous P := (continuous_coe_real_ereal.comp hF_cont).lowerSemicontinuous
  have hlb : IsLevelBoundedLocallyUniformly P :=
    isLevelBoundedLocallyUniformly_iff_exists_norm_le.2 fun _ α ↦
      ⟨Set.univ, Filter.univ_mem, Real.sqrt (max α 0), fun x _ z hz ↦ by
        rw [EReal.coe_le_coe_iff] at hz
        have hsq : z ^ 2 ≤ max α 0 := by
          have : z ^ 2 ≤ α := by nlinarith [sq_nonneg (x - z)]
          exact this.trans (le_max_left _ _)
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq⟩
  have hval : ∀ x : ℝ, paramValue P x = ((x ^ 2 / 2 : ℝ) : EReal) := fun x ↦ by
    refine le_antisymm ?_ (le_paramValue_iff.2 fun z ↦ by
      rw [EReal.coe_le_coe_iff]; dsimp only [F_sm]; nlinarith [sq_nonneg (z - x / 2)])
    refine (paramValue_le P x (x / 2)).trans_eq ?_
    change (((x - x / 2) ^ 2 + (x / 2) ^ 2 : ℝ) : EReal) = ((x ^ 2 / 2 : ℝ) : EReal)
    congr 1; ring
  have harg1 : paramArgmin P 1 = {(1 / 2 : ℝ)} := by
    ext z
    rw [mem_paramArgmin_iff, hval 1, Set.mem_singleton_iff]
    simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, true_and]
    constructor
    · intro hz
      have hreal : (1 - z) ^ 2 + z ^ 2 = (1 : ℝ) ^ 2 / 2 := EReal.coe_eq_coe_iff.1 hz
      nlinarith [sq_nonneg (z - 1 / 2)]
    · rintro rfl
      change ((((1 : ℝ) - 1 / 2) ^ 2 + (1 / 2) ^ 2 : ℝ) : EReal) = (((1 : ℝ) ^ 2 / 2 : ℝ) : EReal)
      congr 1; norm_num
  have hlim1 : limitingSubdiff (paramValue P) 1 = {ContinuousLinearMap.id ℝ ℝ} := by
    have hfun : paramValue P = fun u : ℝ ↦ ((u ^ 2 / 2 : ℝ) : EReal) := funext hval
    have hc1 : ContDiffAt ℝ 1 (fun u : ℝ ↦ u ^ 2 / 2) (1 : ℝ) :=
      (contDiff_id.pow 2).div_const 2 |>.contDiffAt
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) 1 (1 : ℝ) := by
      simpa using ((hasDerivAt_pow 2 (1 : ℝ)).div_const 2)
    have hfd : fderiv ℝ (fun u : ℝ ↦ u ^ 2 / 2) (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      rw [hd.hasFDerivAt.fderiv]; ext; simp
    rw [hfun, limitingSubdiff_coe_eq_singleton_of_contDiffAt hc1, hfd]
  have hpsub1 : paramSubdiffSet P 1 = {ContinuousLinearMap.id ℝ ℝ} := by
    let g0 : ℝ → EReal := fun _ ↦ 0
    have hP_eq : P = fun q : ℝ × ℝ ↦ (F_sm q : EReal) + g0 q.2 := by
      ext q; simp [P, g0]
    have hF_c1 : ContDiff ℝ 1 F_sm := by
      dsimp only [F_sm]
      exact ((contDiff_fst.sub contDiff_snd).pow 2).add (contDiff_snd.pow 2)
    ext ξ
    rw [hP_eq, mem_paramSubdiffSet_add_snd_iff (g := g0) (fun _ _ ↦ hF_c1.contDiffAt),
      ← hP_eq, harg1]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    have hdx : HasDerivAt (fun u : ℝ ↦ F_sm (u, 1 / 2)) 1 (1 : ℝ) := by
      have h1 := (((hasDerivAt_id (1 : ℝ)).sub_const (1 / 2 : ℝ)).pow 2).add_const
        ((1 / 2 : ℝ) ^ 2)
      convert h1 using 1
      · ext u; rfl
      · norm_num
    have hdz : HasDerivAt (fun w : ℝ ↦ F_sm (1, w)) 0 (1 / 2 : ℝ) := by
      have h1 := (((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub
        (hasDerivAt_id (1 / 2 : ℝ))).pow 2).add (hasDerivAt_pow 2 (1 / 2 : ℝ))
      convert h1 using 1
      · ext w; rfl
      · norm_num
    have hfdx : fderiv ℝ (fun u : ℝ ↦ F_sm (u, 1 / 2)) (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      rw [hdx.hasFDerivAt.fderiv]; ext; simp
    have hfdz : fderiv ℝ (fun w : ℝ ↦ F_sm (1, w)) (1 / 2 : ℝ) = 0 := by
      rw [hdz.hasFDerivAt.fderiv]; ext; simp
    rw [hfdx, hfdz, neg_zero]
    have h0_mem : (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff g0 (1 / 2) :=
      zero_mem_limitingSubdiff_of_isLocalMin (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
        isLocalMin_const
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h0_mem⟩⟩
  exact ⟨P, hbot, hlsc, hlb, harg1, hlim1, hpsub1⟩

/-- `[Nontrivial]` sharpness witness for optimal-value subdifferentiation: for the nonconvex
parametric objective `P (x, z) = x * z + charIndicator {-1, 0, 1} z` on `ℝ × ℝ`, `P` satisfies
all hypotheses (`∀ q, P q ≠ ⊥`, lower semicontinuity, and local uniform level boundedness), yet
the inclusion `limitingSubdiff (paramValue P) 0 ⊂ paramSubdiffSet P 0` is strict
(`0 ∈ paramSubdiffSet P 0` while `0 ∉ limitingSubdiff (paramValue P) 0`). -/
theorem exists_nontrivial_limitingSubdiff_paramValue_ssubset :
    ∃ (P : ℝ × ℝ → EReal),
      (∀ q, P q ≠ ⊥) ∧ LowerSemicontinuous P ∧ IsLevelBoundedLocallyUniformly P ∧
      limitingSubdiff (paramValue P) 0 ⊂ paramSubdiffSet P 0 := by
  let D : Set ℝ := {-1, 0, 1}
  let F_sm : ℝ × ℝ → ℝ := fun q ↦ q.1 * q.2
  let P : ℝ × ℝ → EReal := fun q ↦ (F_sm q : EReal) + charIndicator D q.2
  have hbot : ∀ q, P q ≠ ⊥ := fun q ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, charIndicator_ne_bot D q.2⟩
  have hD_cl : IsClosed D := by
    have hD_eq : D = ({-1} ∪ {0}) ∪ {1} := by ext z; simp [D]; tauto
    rw [hD_eq]
    exact (isClosed_singleton.union isClosed_singleton).union isClosed_singleton
  have hlsc : LowerSemicontinuous P := by
    intro q₀ c hc
    have hF_cont : Continuous F_sm := continuous_fst.mul continuous_snd
    by_cases hqD : q₀.2 ∈ D
    · have hval0 : P q₀ = (F_sm q₀ : EReal) := by
        simp [P, charIndicator_of_mem hqD]
      rw [hval0] at hc
      obtain ⟨r, hcr, hr_lt⟩ : ∃ r : ℝ, c < (r : EReal) ∧ r < F_sm q₀ := by
        induction c with
        | bot => exact ⟨F_sm q₀ - 1, EReal.bot_lt_coe _, by linarith⟩
        | top => exact False.elim (not_top_lt hc)
        | coe s =>
          rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hc
          exact ⟨(s + F_sm q₀) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
      filter_upwards [(tendsto_order.1 (hF_cont.tendsto q₀)).1 r hr_lt] with q hq
      have hnonneg : (0 : EReal) ≤ charIndicator D q.2 := charIndicator_nonneg D q.2
      exact hcr.trans_le ((EReal.coe_le_coe_iff.2 hq.le).trans (le_add_of_nonneg_right hnonneg))
    · have htop0 : P q₀ = ⊤ := by
        simp [P, charIndicator_of_notMem hqD]
      rw [htop0] at hc
      have hopen : IsOpen ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Dᶜ) :=
        hD_cl.isOpen_compl.preimage continuous_snd
      filter_upwards [hopen.mem_nhds hqD] with q hq
      have htopq : P q = ⊤ := by simp [P, charIndicator_of_notMem hq]
      rwa [htopq]
  have hlb : IsLevelBoundedLocallyUniformly P :=
    isLevelBoundedLocallyUniformly_iff_exists_norm_le.2 fun _ α ↦
      ⟨Set.univ, Filter.univ_mem, 1, fun x _ z hz ↦ by
        by_cases hzD : z ∈ D
        · rcases hzD with rfl | rfl | rfl <;> norm_num
        · exfalso
          have htop : P (x, z) = ⊤ := by simp [P, charIndicator_of_notMem hzD]
          rw [htop, top_le_iff] at hz
          exact EReal.coe_ne_top α hz⟩
  have hval : ∀ x : ℝ, paramValue P x = ((-|x| : ℝ) : EReal) := fun x ↦ by
    refine le_antisymm ?_ (le_paramValue_iff.2 fun z ↦ ?_)
    · rcases le_total 0 x with hx | hx
      · refine (paramValue_le P x (-1)).trans_eq ?_
        have hmem : (-1 : ℝ) ∈ D := Or.inl rfl
        simp [P, F_sm, charIndicator_of_mem hmem, abs_of_nonneg hx]
      · refine (paramValue_le P x 1).trans_eq ?_
        have hmem : (1 : ℝ) ∈ D := Or.inr (Or.inr rfl)
        simp [P, F_sm, charIndicator_of_mem hmem, abs_of_nonpos hx]
    · by_cases hzD : z ∈ D
      · rw [show P (x, z) = ((x * z : ℝ) : EReal) by simp [P, F_sm, charIndicator_of_mem hzD],
          EReal.coe_le_coe_iff]
        rcases hzD with rfl | rfl | rfl
        · linarith [le_abs_self x]
        · linarith [abs_nonneg x]
        · linarith [neg_le_abs x]
      · rw [show P (x, z) = ⊤ by simp [P, charIndicator_of_notMem hzD]]
        exact le_top
  have hsub := limitingSubdiff_paramValue_subset hbot hlsc hlb 0
  have h0_mem : (0 : ℝ →L[ℝ] ℝ) ∈ paramSubdiffSet P 0 := by
    have hF_c1 : ContDiff ℝ 1 F_sm := contDiff_fst.mul contDiff_snd
    rw [mem_paramSubdiffSet_add_snd_iff (fun _ _ ↦ hF_c1.contDiffAt)]
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [mem_paramArgmin_iff, hval 0]
      have h0D : (0 : ℝ) ∈ D := Or.inr (Or.inl rfl)
      simp [F_sm, charIndicator_of_mem h0D]
    · have hconst : (fun u : ℝ ↦ F_sm (u, 0)) = fun _ ↦ (0 : ℝ) := by ext u; simp [F_sm]
      rw [hconst, fderiv_const_apply]
    · have hconst : (fun w : ℝ ↦ F_sm (0, w)) = fun _ ↦ (0 : ℝ) := by ext w; simp [F_sm]
      rw [hconst, fderiv_const_apply, neg_zero]
      have h0D : (0 : ℝ) ∈ D := Or.inr (Or.inl rfl)
      exact zero_mem_limitingSubdiff_of_isLocalMin (by simp [charIndicator_of_mem h0D])
        (by simp [charIndicator_of_mem h0D])
        (Eventually.of_forall fun w ↦ by
          rw [charIndicator_of_mem h0D]; exact charIndicator_nonneg D w)
  have h0_notMem : (0 : ℝ →L[ℝ] ℝ) ∉ limitingSubdiff (paramValue P) 0 := by
    rintro ⟨_, _, u, η, hmem, -, -, hη⟩
    have hnorm_one : ∀ n, ‖η n‖ = 1 := fun n ↦ by
      have hfn := hmem n
      rw [show paramValue P = fun t : ℝ ↦ ((-|t| : ℝ) : EReal) from funext hval] at hfn
      rcases lt_trichotomy (u n) 0 with hun | hun | hun
      · have hloc : ∀ᶠ t in 𝓝 (u n), ((-|t| : ℝ) : EReal) = (t : EReal) := by
          filter_upwards [Iio_mem_nhds hun] with t ht
          rw [abs_of_neg ht, neg_neg]
        have hfn' : η n ∈ frechetSubdiff (fun t : ℝ ↦ (t : EReal)) (u n) := by
          refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
          filter_upwards [hfn.2.2 ε hε, hloc] with t ht hteq
          have htr : ((u n : ℝ) : EReal).toReal = ((-|u n| : ℝ) : EReal).toReal := by
            rw [abs_of_neg hun, neg_neg]
          rw [← hteq, htr]
          exact ht
        have heq : η n = ContinuousLinearMap.id ℝ ℝ := by
          have hmem_lim := frechetSubdiff_subset_limitingSubdiff _ _ hfn'
          have hsing := limitingSubdiff_coe_eq_singleton_of_contDiffAt
            (g := fun t : ℝ ↦ t) (x := u n) contDiffAt_id
          rw [hsing, Set.mem_singleton_iff, fderiv_fun_id] at hmem_lim
          exact hmem_lim
        rw [heq, ContinuousLinearMap.norm_id]
      · exfalso
        rw [hun, mem_frechetSubdiff_coe_iff] at hfn
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hfn (1 / 2) (by norm_num))
        have hpos := hball (y := δ / 2) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
        have hneg := hball (y := -(δ / 2)) (by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
        rw [abs_zero, neg_zero, zero_add, sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
          at hpos
        rw [abs_zero, neg_zero, zero_add, sub_zero, Real.norm_eq_abs, abs_neg,
          abs_of_pos (half_pos hδ), map_neg] at hneg
        linarith [half_pos hδ]
      · have hloc : ∀ᶠ t in 𝓝 (u n), ((-|t| : ℝ) : EReal) = ((-t : ℝ) : EReal) := by
          filter_upwards [Ioi_mem_nhds hun] with t ht
          rw [abs_of_pos ht]
        have hfn' : η n ∈ frechetSubdiff (fun t : ℝ ↦ ((-t : ℝ) : EReal)) (u n) := by
          refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
          filter_upwards [hfn.2.2 ε hε, hloc] with t ht hteq
          have htr : ((-u n : ℝ) : EReal).toReal = ((-|u n| : ℝ) : EReal).toReal := by
            rw [abs_of_pos hun]
          rw [← hteq, htr]
          exact ht
        have heq : η n = -(ContinuousLinearMap.id ℝ ℝ) := by
          have hmem_lim := frechetSubdiff_subset_limitingSubdiff _ _ hfn'
          have hsing := limitingSubdiff_coe_eq_singleton_of_contDiffAt
            (g := fun t : ℝ ↦ -t) (x := u n) contDiffAt_id.neg
          rw [hsing, Set.mem_singleton_iff] at hmem_lim
          have hfd : fderiv ℝ (fun t : ℝ ↦ -t) (u n) = -(ContinuousLinearMap.id ℝ ℝ) := by
            rw [fderiv_fun_neg, fderiv_fun_id]
          rwa [hfd] at hmem_lim
        rw [heq, norm_neg, ContinuousLinearMap.norm_id]
    have hnorm_lim : Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 (0 : ℝ)) := by
      simpa using hη.norm
    have h10 : (1 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hnorm_one n).symm) hnorm_lim
    norm_num at h10
  exact ⟨P, hbot, hlsc, hlb, Set.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ h0_notMem (heq ▸ h0_mem)⟩⟩

/-- `[Nontrivial]` sharpness witness for local uniform level boundedness: for the smooth bivariate
objective `P (x, z) = (x * z - 1) ^ 2` on `ℝ × ℝ`, `P` is proper and lower semicontinuous, yet
`paramValue P 0 = 1` and `paramValue P x = 0` for all `x ≠ 0`, so `paramValue P` fails lower
semicontinuity at `0` (and `P` fails local uniform level boundedness). -/
theorem exists_nontrivial_not_lowerSemicontinuous_paramValue :
    ∃ (P : ℝ × ℝ → EReal),
      IsProperPotential P ∧ LowerSemicontinuous P ∧
      ¬ LowerSemicontinuous (paramValue P) ∧ ¬ IsLevelBoundedLocallyUniformly P := by
  let P : ℝ × ℝ → EReal := fun q ↦ (((q.1 * q.2 - 1) ^ 2 : ℝ) : EReal)
  have hprop : IsProperPotential P := ⟨fun _ ↦ EReal.coe_ne_bot _, (0, 0), EReal.coe_ne_top _⟩
  have hlsc : LowerSemicontinuous P :=
    (continuous_coe_real_ereal.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1 * q.2 - 1) ^ 2))
      |>.lowerSemicontinuous
  have hval0 : paramValue P 0 = (1 : EReal) := by
    refine le_antisymm ?_ (le_paramValue_iff.2 fun z ↦ by simp [P])
    simpa [P] using paramValue_le P 0 0
  have hval_ne : ∀ x : ℝ, x ≠ 0 → paramValue P x = (0 : EReal) := fun x hx ↦ by
    refine le_antisymm ?_ (le_paramValue_iff.2 fun z ↦
      EReal.coe_nonneg.2 (sq_nonneg (x * z - 1)))
    refine (paramValue_le P x x⁻¹).trans_eq ?_
    have hmul : (x * x⁻¹ - 1) ^ 2 = 0 := by rw [mul_inv_cancel₀ hx]; norm_num
    change (((x * x⁻¹ - 1) ^ 2 : ℝ) : EReal) = 0
    rw [hmul, EReal.coe_zero]
  have hnot_lsc : ¬ LowerSemicontinuous (paramValue P) := fun h ↦ by
    have hev := h 0 ((1 / 2 : ℝ) : EReal) (by
      change ((1 / 2 : ℝ) : EReal) < paramValue P 0
      rw [hval0, ← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hlt : ((1 / 2 : ℝ) : EReal) < paramValue P (r / 2) := hball (y := r / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
    rw [hval_ne (r / 2) (half_pos hr).ne', ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
    norm_num at hlt
  exact ⟨P, hprop, hlsc, hnot_lsc,
    fun hlb ↦ hnot_lsc (lowerSemicontinuous_paramValue hprop.ne_bot hlsc hlb)⟩

end Witnesses

end VariationalAnalysis
