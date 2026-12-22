module

public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Orbit.Continuity
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Fixed-Point Submodules, Cesàro and Abel Averages, and the Mean Ergodic Theorem

This module develops the common fixed-point submodule, Cesàro orbit averages, Abel resolvent
averages, and the continuous-time Mean Ergodic Theorem for `StronglyContinuousSemigroup` and
`ContractionSemigroup` on real normed and Banach spaces.

For any `C₀`-semigroup `S` on `X`, `S.fixedSubmodule` is closed and contained in
`LinearPMap.ker S.generator`; when `X` is complete, `S.fixedSubmodule = LinearPMap.ker S.generator`
and `x ∈ S.fixedSubmodule ↔ (lambda • S.resolvent hb lambda hlambda) x = x` for all `lambda > ω`.
For `t > 0`, `S.cesaroAverage t x = t⁻¹ • ∫_{(0, t]} S(s)x` (extended by `x` for `t ≤ 0`) is
continuous on `ℝ`, maps into `S.domain` with `A (S.cesaroAverage t x) = t⁻¹ • (S(t)x - x)`,
satisfies `x - S.cesaroAverage t x ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure`,
and bundles into `S.cesaroCLM t : X →L[ℝ] X`. Under `S.HasGrowthBound 0 M`, Cesàro convergence,
Abel resolvent convergence, and
`p ∈ S.fixedSubmodule ∧ x - p ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure`
are equivalent, and `S.ergodicSubspace` is closed and equal to
`S.fixedSubmodule ⊔ (PaperLib.LinearPMap.range S.generator).topologicalClosure` with trivial
intersection.

## Main declarations

* `StronglyContinuousSemigroup.fixedSubmodule`,
  `StronglyContinuousSemigroup.fixedSubmodule_eq_ker_generator`,
  `StronglyContinuousSemigroup.mem_fixedSubmodule_iff_smul_resolvent_eq`,
  `StronglyContinuousSemigroup.mem_fixedSubmodule_iff_smul_generator_resolvent_eq`.
* `StronglyContinuousSemigroup.cesaroAverage`, `StronglyContinuousSemigroup.cesaroCLM`,
  `StronglyContinuousSemigroup.sub_cesaroAverage_mem_closure_range_generator`.
* `StronglyContinuousSemigroup.ergodicSubspace`, `StronglyContinuousSemigroup.mean_ergodic_tfae`,
  `StronglyContinuousSemigroup.ergodicSubspace_eq_sup`,
  `StronglyContinuousSemigroup.isClosed_ergodicSubspace`,
  `StronglyContinuousSemigroup.disjoint_fixedSubmodule_closure_range_generator`.
* `ContractionSemigroup.exists_fixedSubmodule_eq_bot_and_ergodicSubspace_eq_top`,
  `StronglyContinuousSemigroup.notMem_ofBounded_one_ergodicSubspace`.

## References

* Nazife Erkurşun-Özcan, Farrukh Mukhamedov, *Residualities and uniform ergodicities of Markov
  semigroups*, arXiv:2410.20741 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti.Semigroups

/-! ### Common fixed-point submodule and generator / resolvent characterizations -/

namespace StronglyContinuousSemigroup

section FixedBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The common fixed-point submodule `{x : X | ∀ t : ℝ≥0, S t x = x}` of a `C₀`-semigroup `S`. -/
def fixedSubmodule (S : StronglyContinuousSemigroup X) : Submodule ℝ X where
  carrier := {x : X | ∀ t : ℝ≥0, S t x = x}
  add_mem' {x y} hx hy t := by rw [(S t).map_add, hx t, hy t]
  zero_mem' t := (S t).map_zero
  smul_mem' c {x} hx t := by rw [(S t).map_smul, hx t]

/-- Carrier-set unfolding equation for `StronglyContinuousSemigroup.fixedSubmodule`. -/
theorem fixedSubmodule_def (S : StronglyContinuousSemigroup X) :
    (S.fixedSubmodule : Set X) = {x : X | ∀ t : ℝ≥0, S t x = x} :=
  (rfl)

/-- A vector `x` belongs to `S.fixedSubmodule` if and only if `S t x = x` for all `t : ℝ≥0`. -/
@[simp, grind =]
theorem mem_fixedSubmodule_iff {S : StronglyContinuousSemigroup X} {x : X} :
    x ∈ S.fixedSubmodule ↔ ∀ t : ℝ≥0, S t x = x :=
  Iff.rfl

/-- Every time operator of `S` fixes each element of `S.fixedSubmodule`. -/
theorem apply_of_mem_fixedSubmodule {S : StronglyContinuousSemigroup X} {x : X}
    (hx : x ∈ S.fixedSubmodule) (t : ℝ≥0) : S t x = x :=
  mem_fixedSubmodule_iff.mp hx t

/-- Real-time characterization of membership in `S.fixedSubmodule` via `S.realOperator`. -/
theorem mem_fixedSubmodule_iff_realOperator (S : StronglyContinuousSemigroup X) (x : X) :
    x ∈ S.fixedSubmodule ↔ ∀ t : ℝ, S.realOperator t x = x := by
  rw [mem_fixedSubmodule_iff]
  exact ⟨fun hx t ↦ S.realOperator_def t ▸ hx t.toNNReal,
    fun hx t ↦ by simpa only [S.realOperator_coe] using hx (t : ℝ)⟩

/-- Real-time evaluation on a fixed point of `S`. -/
theorem realOperator_apply_of_mem_fixedSubmodule {S : StronglyContinuousSemigroup X} {x : X}
    (hx : x ∈ S.fixedSubmodule) (t : ℝ) : S.realOperator t x = x :=
  (S.mem_fixedSubmodule_iff_realOperator x).mp hx t

/-- The common fixed-point submodule of a strongly continuous semigroup is closed. -/
theorem isClosed_fixedSubmodule (S : StronglyContinuousSemigroup X) :
    IsClosed (S.fixedSubmodule : Set X) :=
  S.fixedSubmodule_def ▸ S.isClosed_common_fixed_set

/-- The common fixed-point submodule of the identity semigroup on `X` is `⊤`. -/
@[simp]
theorem id_fixedSubmodule : (StronglyContinuousSemigroup.id X).fixedSubmodule = ⊤ := by
  ext x; simp

/-- Every vector fixed by `S` at all nonnegative times lies in `LinearPMap.ker S.generator`
(without requiring completeness of `X`). -/
theorem fixedSubmodule_le_ker_generator (S : StronglyContinuousSemigroup X) :
    S.fixedSubmodule ≤ LinearPMap.ker S.generator := by
  intro x hx
  have hquot : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t x - x)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr fun t ↦ ?_
    rw [S.realOperator_apply_of_mem_fixedSubmodule hx t, sub_self, smul_zero]
  have hx_dom : x ∈ S.domain := (S.mem_domain_iff_tendsto x).mpr ⟨0, hquot⟩
  exact LinearPMap.mem_ker_iff.mpr
    ⟨⟨x, S.generator_domain ▸ hx_dom⟩, rfl, S.generator_eq_of_tendsto hx_dom hquot⟩

end FixedBasic

section FixedComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- On a Banach space, the common fixed-point submodule of `S` equals `LinearPMap.ker S.generator`.
-/
theorem fixedSubmodule_eq_ker_generator (S : StronglyContinuousSemigroup X) :
    S.fixedSubmodule = LinearPMap.ker S.generator := by
  refine le_antisymm S.fixedSubmodule_le_ker_generator fun x hx ↦ ?_
  rcases LinearPMap.mem_ker_iff.mp hx with ⟨y, rfl, hy0⟩
  have hsol : IsClassicalSolution S.generator (y : X) (fun _ ↦ (y : X)) :=
    isClassicalSolution_iff.mpr
      ⟨rfl, fun _ ↦ 0, continuousOn_const, fun t _ ↦
        ⟨y.property, hasDerivWithinAt_const t (Ici 0) (y : X), hy0.symm⟩⟩
  exact mem_fixedSubmodule_iff.mpr fun t ↦ S.realOperator_coe t ▸
      (hsol.eq_realOperator t.val_nonneg).symm

/-- On a Banach space, `x ∈ S.fixedSubmodule` if and only if `x ∈ LinearPMap.ker S.generator`. -/
theorem mem_fixedSubmodule_iff_mem_ker_generator {S : StronglyContinuousSemigroup X} {x : X} :
    x ∈ S.fixedSubmodule ↔ x ∈ LinearPMap.ker S.generator := by
  rw [S.fixedSubmodule_eq_ker_generator]

/-- Resolvent fixed-point characterization of `S.fixedSubmodule`: for any growth bound `(ω, M)` and
any `lambda > ω` (including `lambda = 0` when `ω < 0`), `x ∈ S.fixedSubmodule` if and only if
`(lambda • S.resolvent hb lambda hlambda) x = x`. -/
theorem mem_fixedSubmodule_iff_smul_resolvent_eq (S : StronglyContinuousSemigroup X)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {lambda : ℝ} (hlambda : ω < lambda) {x : X} :
    x ∈ S.fixedSubmodule ↔ (lambda • S.resolvent hb lambda hlambda) x = x := by
  rw [S.mem_fixedSubmodule_iff_mem_ker_generator, smul_apply]
  constructor
  · intro hx
    rcases LinearPMap.mem_ker_iff.mp hx with ⟨y, rfl, hy0⟩
    let y' : S.domain := ⟨(y : X), S.generator_domain ▸ y.property⟩
    have hleft := S.resolventLeftInv hb lambda hlambda y'
    have hy0' : S.generator ⟨(y' : X), by rw [S.generator_domain]; exact y'.property⟩ = 0 :=
      (congrArg S.generator (Subtype.ext rfl)).trans hy0
    rw [hy0', sub_zero, _root_.map_smul] at hleft
    exact hleft
  · intro hx
    have hr_dom : S.resolvent hb lambda hlambda x ∈ S.generator.domain :=
      S.generator_domain ▸ S.resolvent_mem_domain hb lambda hlambda x
    have hright := S.resolventRightInv hb lambda hlambda x
    rw [hx] at hright
    have hr_ker : S.resolvent hb lambda hlambda x ∈ LinearPMap.ker S.generator :=
      LinearPMap.mem_ker_iff.mpr ⟨⟨_, hr_dom⟩, rfl, sub_eq_self.mp hright⟩
    exact hx ▸ (LinearPMap.ker S.generator).smul_mem lambda hr_ker

/-- Unbounded-operator resolvent spelling of `mem_fixedSubmodule_iff_smul_resolvent_eq` for
`lambda > ω`. -/
theorem mem_fixedSubmodule_iff_smul_generator_resolvent_eq (S : StronglyContinuousSemigroup X)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {lambda : ℝ} (hlambda : ω < lambda) {x : X} :
    x ∈ S.fixedSubmodule ↔ (lambda • LinearPMap.resolvent S.generator lambda) x = x := by
  rw [S.generator_resolvent_eq hb hlambda]
  exact S.mem_fixedSubmodule_iff_smul_resolvent_eq hb hlambda

end FixedComplete

/-! ### Cesàro orbit averages and bundled operators -/

section CesaroBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Cesàro orbit average of `S` at time `t : ℝ`, equal to
`t⁻¹ • ∫ s in Set.Ioc 0 t, S.realOperator s x` for `t > 0` and extended by `x` for `t ≤ 0`. -/
def cesaroAverage (S : StronglyContinuousSemigroup X) (t : ℝ) (x : X) : X :=
  if t ≤ 0 then x else t⁻¹ • ∫ s in Ioc 0 t, S.realOperator s x

/-- Definitional unfolding of `StronglyContinuousSemigroup.cesaroAverage`. -/
theorem cesaroAverage_def (S : StronglyContinuousSemigroup X) (t : ℝ) (x : X) :
    S.cesaroAverage t x = if t ≤ 0 then x else t⁻¹ • ∫ s in Ioc 0 t, S.realOperator s x :=
  (rfl)

/-- For nonpositive times `t ≤ 0`, `S.cesaroAverage t x` evaluates to `x`. -/
theorem cesaroAverage_of_nonpos (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : t ≤ 0) (x : X) :
    S.cesaroAverage t x = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- At time `0`, `S.cesaroAverage 0 x` evaluates to `x`. -/
@[simp]
theorem cesaroAverage_zero (S : StronglyContinuousSemigroup X) (x : X) :
    S.cesaroAverage 0 x = x :=
  S.cesaroAverage_of_nonpos le_rfl x

/-- For positive times `0 < t`, `S.cesaroAverage t x` is the normalized Bochner integral of the
orbit over `(0, t]`. -/
theorem cesaroAverage_of_pos (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 < t) (x : X) :
    S.cesaroAverage t x = t⁻¹ • ∫ s in Ioc 0 t, S.realOperator s x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge

/-- At every time `t : ℝ`, the Cesàro orbit average of `0` is `0`. -/
@[simp]
theorem cesaroAverage_apply_zero (S : StronglyContinuousSemigroup X) (t : ℝ) :
    S.cesaroAverage t 0 = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · exact S.cesaroAverage_of_nonpos ht 0
  · simp [S.cesaroAverage_of_pos ht]

/-- Scalar homogeneity of `S.cesaroAverage t` in the vector argument. -/
theorem cesaroAverage_smul (S : StronglyContinuousSemigroup X) (t : ℝ) (c : ℝ) (x : X) :
    S.cesaroAverage t (c • x) = c • S.cesaroAverage t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [S.cesaroAverage_of_nonpos ht, S.cesaroAverage_of_nonpos ht]
  · rw [S.cesaroAverage_of_pos ht, S.cesaroAverage_of_pos ht]
    simp_rw [ContinuousLinearMap.map_smul]
    rw [integral_smul, smul_comm]

/-- Additivity of `S.cesaroAverage t` in the vector argument. -/
theorem cesaroAverage_add (S : StronglyContinuousSemigroup X) (t : ℝ) (x y : X) :
    S.cesaroAverage t (x + y) = S.cesaroAverage t x + S.cesaroAverage t y := by
  rcases le_or_gt t 0 with ht | ht
  · rw [S.cesaroAverage_of_nonpos ht, S.cesaroAverage_of_nonpos ht, S.cesaroAverage_of_nonpos ht]
  · rw [S.cesaroAverage_of_pos ht, S.cesaroAverage_of_pos ht, S.cesaroAverage_of_pos ht]
    by_cases hX : CompleteSpace X
    · simp_rw [ContinuousLinearMap.map_add]
      rw [integral_add ((S.continuous_realOperator_apply x).integrableOn_Ioc)
        ((S.continuous_realOperator_apply y).integrableOn_Ioc), smul_add]
    · rw [integral_of_not_completeSpace hX, integral_of_not_completeSpace hX,
        integral_of_not_completeSpace hX, smul_zero, add_zero]

/-- Negation commutes with `S.cesaroAverage t`. -/
theorem cesaroAverage_neg (S : StronglyContinuousSemigroup X) (t : ℝ) (x : X) :
    S.cesaroAverage t (-x) = -S.cesaroAverage t x := by
  simpa only [neg_one_smul] using S.cesaroAverage_smul t (-1) x

/-- Subtraction distributes through `S.cesaroAverage t`. -/
theorem cesaroAverage_sub (S : StronglyContinuousSemigroup X) (t : ℝ) (x y : X) :
    S.cesaroAverage t (x - y) = S.cesaroAverage t x - S.cesaroAverage t y := by
  rw [sub_eq_add_neg, S.cesaroAverage_add, S.cesaroAverage_neg, ← sub_eq_add_neg]

/-- Pointwise growth estimate for `S.cesaroAverage t x` under `S.HasGrowthBound ω M`. -/
theorem norm_cesaroAverage_le_of_hasGrowthBound {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (t : ℝ) (x : X) :
    ‖S.cesaroAverage t x‖ ≤ M * Real.exp (max ω 0 * max t 0) * ‖x‖ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [S.cesaroAverage_of_nonpos ht, max_eq_right ht, mul_zero, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg x) hb.one_le
  · rw [S.cesaroAverage_of_pos ht, max_eq_left ht.le, ← intervalIntegral.integral_of_le ht.le,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
    have hpoint : ∀ s ∈ uIoc (0 : ℝ) t,
        ‖S.realOperator s x‖ ≤ M * Real.exp (max ω 0 * t) * ‖x‖ := fun s hs ↦ by
      rw [uIoc_of_le ht.le] at hs
      exact ((S.realOperator s).le_opNorm x).trans (mul_le_mul_of_nonneg_right
        (hb.norm_le_mul_exp_max_zero_mul_of_le hs.1.le hs.2) (norm_nonneg x))
    calc
      t⁻¹ * ‖∫ s in (0 : ℝ)..t, S.realOperator s x‖
          ≤ t⁻¹ * ((M * Real.exp (max ω 0 * t) * ‖x‖) * |t - 0|) :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_of_norm_le_const hpoint) (inv_nonneg.mpr ht.le)
      _ = M * Real.exp (max ω 0 * t) * ‖x‖ := by
        rw [sub_zero, abs_of_pos ht]; field_simp

end CesaroBasic

section CesaroComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every vector in `S.fixedSubmodule` is fixed by all Cesàro orbit averages `S.cesaroAverage t`. -/
theorem cesaroAverage_of_mem_fixedSubmodule {S : StronglyContinuousSemigroup X} {x : X}
    (hx : x ∈ S.fixedSubmodule) (t : ℝ) : S.cesaroAverage t x = x := by
  rcases le_or_gt t 0 with ht | ht
  · exact S.cesaroAverage_of_nonpos ht x
  · rw [S.cesaroAverage_of_pos ht]
    have heq : ∫ s in Ioc 0 t, S.realOperator s x = ∫ _ in (0 : ℝ)..t, x := by
      rw [intervalIntegral.integral_of_le ht.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
        S.realOperator_apply_of_mem_fixedSubmodule hx s
    rw [heq, intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ ht.ne',
      one_smul]

/-- For every `x : X`, `t ↦ S.cesaroAverage t x` is continuous on all of `ℝ`. -/
theorem continuous_cesaroAverage (S : StronglyContinuousSemigroup X) (x : X) :
    Continuous (fun t : ℝ ↦ S.cesaroAverage t x) := by
  have hneg : ContinuousOn (fun t : ℝ ↦ S.cesaroAverage t x) (Iic 0) :=
    continuousOn_const.congr fun t ht ↦ S.cesaroAverage_of_nonpos ht x
  have hpos : ContinuousOn (fun t : ℝ ↦ S.cesaroAverage t x) (Ici 0) := by
    intro t₀ ht₀
    rcases (mem_Ici.mp ht₀).eq_or_lt with rfl | ht₀_pos
    · rw [← insert_Ioi]
      refine continuousWithinAt_insert_self.mpr ?_
      rw [ContinuousWithinAt, S.cesaroAverage_zero]
      refine (S.tendsto_average_orbit_zero x).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [S.cesaroAverage_of_pos ht, one_div]
    · have hprim : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, S.realOperator s x) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (S.continuous_realOperator_apply x).intervalIntegrable a b) 0
      have hat : ContinuousAt (fun t : ℝ ↦ t⁻¹ • ∫ s in (0 : ℝ)..t, S.realOperator s x) t₀ :=
        (continuousAt_id.inv₀ ht₀_pos.ne').smul hprim.continuousAt
      refine (hat.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds ht₀_pos] with t (ht : 0 < t)
      rw [S.cesaroAverage_of_pos ht, intervalIntegral.integral_of_le ht.le]
  simpa only [Iic_union_Ici, continuousOn_univ] using
    hneg.union_of_isClosed hpos isClosed_Iic isClosed_Ici

/-- For every `t > 0`, `S.cesaroAverage t x` belongs to `S.domain`. -/
theorem cesaroAverage_mem_domain (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 < t)
    (x : X) : S.cesaroAverage t x ∈ S.domain := by
  rw [S.cesaroAverage_of_pos ht]
  exact S.domain.smul_mem t⁻¹ (S.integral_orbit_mem_domain x t)

/-- Applying `S.generator` to `S.cesaroAverage t x` (`t > 0`) yields
`t⁻¹ • (S.realOperator t x - x)`. -/
theorem generator_cesaroAverage (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 < t)
    (x : X) :
    S.generator ⟨S.cesaroAverage t x, S.generator_domain ▸ S.cesaroAverage_mem_domain ht x⟩ =
      t⁻¹ • (S.realOperator t x - x) := by
  let u : S.generator.domain :=
    ⟨∫ s in Ioc 0 t, S.realOperator s x, S.generator_domain ▸ S.integral_orbit_mem_domain x t⟩
  have hsub : (⟨S.cesaroAverage t x,
      S.generator_domain ▸ S.cesaroAverage_mem_domain ht x⟩ : S.generator.domain) = t⁻¹ • u :=
    Subtype.ext (S.cesaroAverage_of_pos ht x)
  rw [hsub, S.generator.map_smul]
  exact congrArg (t⁻¹ • ·) (S.generator_integral_orbit x t)

/-- For `x : S.domain` and `t > 0`, the Cesàro orbit average of `S.generator x` equals
`t⁻¹ • (S.realOperator t x - x)`. -/
theorem cesaroAverage_generator_apply (S : StronglyContinuousSemigroup X) (x : S.domain)
    {t : ℝ} (ht : 0 < t) :
    S.cesaroAverage t (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) =
      t⁻¹ • (S.realOperator t x - x) := by
  let z : X := S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le
    ((S.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self)
    (fun u hu ↦ (S.realOperator_hasDerivWithinAt_map_generator x hu.1.le).mono
      Ioi_subset_Ici_self)
    ((S.continuous_realOperator_apply z).intervalIntegrable 0 t)
  rw [S.cesaroAverage_of_pos ht, ← intervalIntegral.integral_of_le ht.le]
  change t⁻¹ • ∫ s in (0 : ℝ)..t, S.realOperator s z = t⁻¹ • (S.realOperator t x - x)
  rw [hftc, S.realOperator_zero_apply]

/-- For every `t : ℝ` and `x : X`, the orbit defect `x - S.realOperator t x` lies in
`PaperLib.LinearPMap.range S.generator`. -/
theorem sub_realOperator_mem_range_generator (S : StronglyContinuousSemigroup X) (t : ℝ)
    (x : X) : x - S.realOperator t x ∈ PaperLib.LinearPMap.range S.generator := by
  let u : S.generator.domain :=
    ⟨∫ s in Ioc 0 t, S.realOperator s x, S.generator_domain ▸ S.integral_orbit_mem_domain x t⟩
  refine PaperLib.LinearPMap.mem_range.mpr ⟨-u, ?_⟩
  rw [S.generator.map_neg]
  exact (congrArg Neg.neg (S.generator_integral_orbit x t)).trans (neg_sub _ _)

/-- For every `t : ℝ` and `x : X`, the Cesàro defect `x - S.cesaroAverage t x` belongs to
`(PaperLib.LinearPMap.range S.generator).topologicalClosure`. -/
theorem sub_cesaroAverage_mem_closure_range_generator (S : StronglyContinuousSemigroup X)
    (t : ℝ) (x : X) :
    x - S.cesaroAverage t x ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure := by
  rcases le_or_gt t 0 with ht | ht
  · rw [S.cesaroAverage_of_nonpos ht, sub_self]
    exact Submodule.zero_mem _
  · let K : Submodule ℝ X := (PaperLib.LinearPMap.range S.generator).topologicalClosure
    have hmem : ∀ s : ℝ, x - S.realOperator s x ∈ K := fun s ↦
      Submodule.le_topologicalClosure _ (S.sub_realOperator_mem_range_generator s x)
    let g : ℝ → K := fun s ↦ ⟨x - S.realOperator s x, hmem s⟩
    have hg_int : IntegrableOn g (Ioc 0 t) :=
      ((continuous_const.sub (S.continuous_realOperator_apply x)).subtype_mk hmem).integrableOn_Ioc
    have hcomm : ∫ s in Ioc 0 t, (x - S.realOperator s x) = K.subtypeL (∫ s in Ioc 0 t, g s) :=
      K.subtypeL.integral_comp_comm hg_int
    have hint_mem : (∫ s in Ioc 0 t, (x - S.realOperator s x)) ∈ K :=
      hcomm ▸ (∫ s in Ioc 0 t, g s).property
    have hsplit : t⁻¹ • ∫ s in Ioc 0 t, (x - S.realOperator s x) = x - S.cesaroAverage t x := by
      rw [← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 t)
          ((S.continuous_realOperator_apply x).intervalIntegrable 0 t),
        intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_of_le ht.le,
        smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, ← S.cesaroAverage_of_pos ht]
    exact hsplit ▸ K.smul_mem t⁻¹ hint_mem

/-- The Cesàro orbit average at time `t : ℝ` bundled as a continuous linear endomorphism
`X →L[ℝ] X`. -/
def cesaroCLM (S : StronglyContinuousSemigroup X) (t : ℝ) : X →L[ℝ] X :=
  let hb := S.existsGrowthBound.choose_spec.choose_spec
  LinearMap.mkContinuous
    { toFun := S.cesaroAverage t
      map_add' := S.cesaroAverage_add t
      map_smul' := fun c x ↦ S.cesaroAverage_smul t c x }
    (S.existsGrowthBound.choose_spec.choose *
      Real.exp (max S.existsGrowthBound.choose 0 * max t 0))
    (S.norm_cesaroAverage_le_of_hasGrowthBound hb t)

/-- Definitional unfolding of `StronglyContinuousSemigroup.cesaroCLM` on vectors. -/
theorem cesaroCLM_def (S : StronglyContinuousSemigroup X) (t : ℝ) :
    (S.cesaroCLM t : X → X) = S.cesaroAverage t :=
  (rfl)

/-- Pointwise evaluation of the bundled Cesàro operator `S.cesaroCLM t` recovers
`S.cesaroAverage t`. -/
@[simp, grind =]
theorem cesaroCLM_apply (S : StronglyContinuousSemigroup X) (t : ℝ) (x : X) :
    S.cesaroCLM t x = S.cesaroAverage t x :=
  (rfl)

/-- Operator-norm growth estimate for `S.cesaroCLM t` under `S.HasGrowthBound ω M`. -/
theorem norm_cesaroCLM_le_of_hasGrowthBound {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (t : ℝ) :
    ‖S.cesaroCLM t‖ ≤ M * Real.exp (max ω 0 * max t 0) :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _))
    (S.norm_cesaroAverage_le_of_hasGrowthBound hb t)

/-- Uniform operator-norm bound `‖S.cesaroCLM t‖ ≤ M` under `S.HasGrowthBound 0 M`. -/
theorem norm_cesaroCLM_le_of_hasGrowthBound_zero {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (t : ℝ) : ‖S.cesaroCLM t‖ ≤ M := by
  simpa using S.norm_cesaroCLM_le_of_hasGrowthBound hb t

end CesaroComplete

end StronglyContinuousSemigroup

/-- For a contraction semigroup on a Banach space, every Cesàro operator `S.cesaroCLM t` is a
contraction (`‖S.cesaroCLM t‖ ≤ 1`). -/
theorem ContractionSemigroup.norm_cesaroCLM_le_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X) (t : ℝ) :
    ‖S.cesaroCLM t‖ ≤ 1 :=
  S.norm_cesaroCLM_le_of_hasGrowthBound_zero S.hasGrowthBound t

/-! ### Continuous-time Mean Ergodic Theorem and Cesàro–Abel equivalence -/

namespace StronglyContinuousSemigroup

section ErgodicBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The ergodic subspace of `S`: the `ℝ`-submodule of vectors `x : X` whose Cesàro orbit averages
`S.cesaroAverage t x` converge as `t → ∞`. -/
def ergodicSubspace (S : StronglyContinuousSemigroup X) : Submodule ℝ X where
  carrier := {x : X | ∃ p : X, Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 p)}
  add_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p + q, by simpa only [S.cesaroAverage_add] using hp.add hq⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' c _ := fun ⟨p, hp⟩ ↦
    ⟨c • p, by simpa only [S.cesaroAverage_smul] using hp.const_smul c⟩

/-- Carrier-set unfolding equation for `StronglyContinuousSemigroup.ergodicSubspace`. -/
theorem ergodicSubspace_def (S : StronglyContinuousSemigroup X) :
    (S.ergodicSubspace : Set X) =
      {x : X | ∃ p : X, Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 p)} :=
  (rfl)

/-- A vector `x` belongs to `S.ergodicSubspace` if and only if `S.cesaroAverage t x` converges
as `t → ∞`. -/
@[simp, grind =]
theorem mem_ergodicSubspace_iff {S : StronglyContinuousSemigroup X} {x : X} :
    x ∈ S.ergodicSubspace ↔
      ∃ p : X, Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 p) :=
  Iff.rfl

private lemma norm_realOperator_apply_le_of_hasGrowthBound_zero
    {S : StronglyContinuousSemigroup X} {M : ℝ} (hb : S.HasGrowthBound 0 M) (s : ℝ) (x : X) :
    ‖S.realOperator s x‖ ≤ M * ‖x‖ := by
  rcases le_or_gt s 0 with hs | hs
  · rw [S.realOperator_of_nonpos_apply hs]
    exact le_mul_of_one_le_left (norm_nonneg x) hb.one_le
  · calc
      ‖S.realOperator s x‖ ≤ ‖S.realOperator s‖ * ‖x‖ := (S.realOperator s).le_opNorm x
      _ ≤ (M * Real.exp (0 * s)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hb.bound s hs.le) (norm_nonneg x)
      _ = M * ‖x‖ := by rw [zero_mul, Real.exp_zero, mul_one]

/-- Equicontinuous extension to the closure for a filter-bounded family of continuous linear
operators. -/
private lemma tendsto_zero_of_mem_closure_of_eventually_opNorm_le {ι : Type*} {l : Filter ι}
    {T : ι → X →L[ℝ] X} {M : ℝ} (hM : 0 < M) (hT : ∀ᶠ i in l, ‖T i‖ ≤ M)
    {D : Set X} (hD : ∀ z ∈ D, Tendsto (fun i ↦ T i z) l (𝓝 0))
    {y : X} (hy : y ∈ closure D) : Tendsto (fun i ↦ T i y) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hzD, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / (2 * M))
    (div_pos hε (mul_pos zero_lt_two hM))
  rw [dist_eq_norm] at hyz
  filter_upwards [hT, (Metric.tendsto_nhds.mp (hD z hzD)) (ε / 2) (half_pos hε)] with i hi_norm hi_z
  rw [dist_zero_right] at hi_z ⊢
  have hsplit : T i y = T i (y - z) + T i z := by rw [← _root_.map_add, sub_add_cancel]
  calc
    ‖T i y‖ ≤ ‖T i (y - z)‖ + ‖T i z‖ := hsplit ▸ norm_add_le _ _
    _ ≤ M * ‖y - z‖ + ‖T i z‖ :=
      add_le_add (((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi_norm (norm_nonneg _)))
        le_rfl
    _ < M * (ε / (2 * M)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hyz hM) hi_z
    _ = ε := by have := hM.ne'; field_simp; ring

end ErgodicBasic

section ErgodicComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every common fixed vector of `S` belongs to `S.ergodicSubspace`. -/
theorem fixedSubmodule_le_ergodicSubspace (S : StronglyContinuousSemigroup X) :
    S.fixedSubmodule ≤ S.ergodicSubspace := fun x hx ↦
  mem_ergodicSubspace_iff.mpr ⟨x, by
    simpa only [S.cesaroAverage_of_mem_fixedSubmodule hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ x) atTop (𝓝 x))⟩

/-- Quantitative shift-invariance defect for Cesàro orbit averages under `S.HasGrowthBound 0 M`:
`‖S h (S.cesaroAverage t x) - S.cesaroAverage t x‖ ≤ 2 * M * (h : ℝ) * ‖x‖ / t` for `t > 0`. -/
theorem norm_map_cesaroAverage_sub_le {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (h : ℝ≥0) {t : ℝ} (ht : 0 < t) (x : X) :
    ‖S h (S.cesaroAverage t x) - S.cesaroAverage t x‖ ≤ 2 * M * (h : ℝ) * ‖x‖ / t := by
  let f : ℝ → X := fun s ↦ S.realOperator s x
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    (S.continuous_realOperator_apply x).intervalIntegrable
  have hpush : S h (∫ s in (0 : ℝ)..t, f s) = ∫ u in (h : ℝ)..t + (h : ℝ), f u := by
    rw [← (S h).intervalIntegral_comp_comm (hf_int 0 t)]
    have hcongr : ∫ s in (0 : ℝ)..t, S h (f s) = ∫ s in (0 : ℝ)..t, f (s + (h : ℝ)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.le] at hs
        dsimp only [f]
        rw [← S.realOperator_coe h,
          ← S.realOperator_add_apply (h : ℝ) s h.val_nonneg hs.1, add_comm]
    rw [hcongr, intervalIntegral.integral_comp_add_right, zero_add]
  have hdiff : S h (S.cesaroAverage t x) - S.cesaroAverage t x =
      t⁻¹ • ((∫ u in t..t + (h : ℝ), f u) - ∫ u in (0 : ℝ)..(h : ℝ), f u) := by
    rw [S.cesaroAverage_of_pos ht, ← intervalIntegral.integral_of_le ht.le, _root_.map_smul,
      ← smul_sub, hpush, intervalIntegral.integral_interval_sub_interval_comm'
        (hf_int (h : ℝ) (t + (h : ℝ))) (hf_int 0 t) (hf_int (h : ℝ) 0)]
  have hf_bound : ∀ u : ℝ, ‖f u‖ ≤ M * ‖x‖ :=
    fun u ↦ S.norm_realOperator_apply_le_of_hasGrowthBound_zero hb u x
  have hb1 : ‖∫ u in t..t + (h : ℝ), f u‖ ≤ M * ‖x‖ * (h : ℝ) := by
    simpa only [add_sub_cancel_left, NNReal.abs_eq] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := t) (b := t + (h : ℝ))
        (C := M * ‖x‖) (fun u _ ↦ hf_bound u)
  have hb2 : ‖∫ u in (0 : ℝ)..(h : ℝ), f u‖ ≤ M * ‖x‖ * (h : ℝ) := by
    simpa only [sub_zero, NNReal.abs_eq] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := (h : ℝ))
        (C := M * ‖x‖) (fun u _ ↦ hf_bound u)
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  calc
    t⁻¹ * ‖(∫ u in t..t + (h : ℝ), f u) - ∫ u in (0 : ℝ)..(h : ℝ), f u‖
        ≤ t⁻¹ * (M * ‖x‖ * (h : ℝ) + M * ‖x‖ * (h : ℝ)) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) (inv_nonneg.mpr ht.le)
    _ = 2 * M * (h : ℝ) * ‖x‖ / t := by ring

/-- Asymptotic shift invariance of Cesàro orbit averages under `S.HasGrowthBound 0 M`:
`S h (S.cesaroAverage t x) - S.cesaroAverage t x → 0` as `t → ∞`. -/
theorem tendsto_map_cesaroAverage_sub_zero {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (h : ℝ≥0) (x : X) :
    Tendsto (fun t : ℝ ↦ S h (S.cesaroAverage t x) - S.cesaroAverage t x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ (2 * M * (h : ℝ) * ‖x‖) / t)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact S.norm_map_cesaroAverage_sub_le hb h ht x

/-- Under `S.HasGrowthBound 0 M`, any limit `p` of `S.cesaroAverage t x` as `t → ∞` belongs to
`S.fixedSubmodule`. -/
theorem mem_fixedSubmodule_of_tendsto_cesaroAverage {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) {x p : X}
    (hp : Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 p)) :
    p ∈ S.fixedSubmodule :=
  mem_fixedSubmodule_iff.mpr fun h ↦
    sub_eq_zero.mp (tendsto_nhds_unique ((((S h).continuous.tendsto p).comp hp).sub hp)
      (S.tendsto_map_cesaroAverage_sub_zero hb h x))

/-- Under `S.HasGrowthBound 0 M`, Cesàro orbit averages vanish at infinity on
`(PaperLib.LinearPMap.range S.generator).topologicalClosure`. -/
theorem tendsto_cesaroAverage_zero_of_mem_closure_range {S : StronglyContinuousSemigroup X}
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {y : X}
    (hy : y ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure) :
    Tendsto (fun t : ℝ ↦ S.cesaroAverage t y) atTop (𝓝 0) := by
  have hcl : y ∈ closure (PaperLib.LinearPMap.range S.generator : Set X) := by
    rwa [← Submodule.topologicalClosure_coe]
  refine tendsto_zero_of_mem_closure_of_eventually_opNorm_le (T := S.cesaroCLM)
    (zero_lt_one.trans_le hb.one_le)
    (Eventually.of_forall (S.norm_cesaroCLM_le_of_hasGrowthBound_zero hb)) ?_ hcl
  intro z hz
  rcases PaperLib.LinearPMap.mem_range.mp hz with ⟨u, rfl⟩
  let u' : S.domain := ⟨(u : X), S.generator_domain ▸ u.property⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ ((M + 1) * ‖(u : X)‖) / t)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hgen_eq : S.generator u =
      S.generator ⟨(u' : X), by rw [S.generator_domain]; exact u'.property⟩ :=
    congrArg S.generator (Subtype.ext rfl)
  rw [cesaroCLM_apply, hgen_eq, S.cesaroAverage_generator_apply u' ht, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  calc
    t⁻¹ * ‖S.realOperator t (u : X) - (u : X)‖ ≤ t⁻¹ * (M * ‖(u : X)‖ + ‖(u : X)‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (S.norm_realOperator_apply_le_of_hasGrowthBound_zero hb t (u : X)) le_rfl))
        (inv_nonneg.mpr ht.le)
    _ = ((M + 1) * ‖(u : X)‖) / t := by ring

/-- Under `S.HasGrowthBound 0 M`, Abel resolvent averages `lambda • S.resolventFun hb lambda y`
tend to `0` along `𝓝[>] 0` for every
`y ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure`. -/
theorem tendsto_smul_resolventFun_zero_of_mem_closure_range {S : StronglyContinuousSemigroup X}
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {y : X}
    (hy : y ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure) :
    Tendsto (fun lambda : ℝ ↦ lambda • S.resolventFun hb lambda y) (𝓝[>] 0) (𝓝 0) := by
  have hcl : y ∈ closure (PaperLib.LinearPMap.range S.generator : Set X) := by
    rwa [← Submodule.topologicalClosure_coe]
  have hbound : ∀ᶠ lambda : ℝ in 𝓝[>] 0, ‖lambda • S.resolventFun hb lambda‖ ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with lambda (hlam : 0 < lambda)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    exact (mul_le_mul_of_nonneg_left (S.resolventFun_norm_le hb hlam) hlam.le).trans_eq
      (by rw [sub_zero, mul_div_cancel₀ M hlam.ne'])
  have hlim := tendsto_zero_of_mem_closure_of_eventually_opNorm_le
    (T := fun lambda : ℝ ↦ lambda • S.resolventFun hb lambda) (zero_lt_one.trans_le hb.one_le)
    hbound ?_ hcl
  · simpa only [smul_apply] using hlim
  · intro z hz
    rcases PaperLib.LinearPMap.mem_range.mp hz with ⟨u, rfl⟩
    let u' : S.domain := ⟨(u : X), S.generator_domain ▸ u.property⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hid : Tendsto (fun lambda : ℝ ↦ lambda) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id'.tendsto 0).mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (fun lambda : ℝ ↦ lambda * ((M + 1) * ‖(u : X)‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hid.mul_const ((M + 1) * ‖(u : X)‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with lambda (hlam : 0 < lambda)
    rw [smul_apply, S.resolventFun_of_lt hb hlam]
    have hleft := S.resolventLeftInv hb lambda hlam u'
    have hgen_eq : S.generator ⟨(u' : X), by rw [S.generator_domain]; exact u'.property⟩ =
        S.generator u := congrArg S.generator (Subtype.ext rfl)
    rw [hgen_eq, _root_.map_sub, _root_.map_smul] at hleft
    have hRu : S.resolvent hb lambda hlam (S.generator u) =
        lambda • S.resolvent hb lambda hlam (u : X) - (u : X) :=
      eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp hleft).symm
    have hRnorm : ‖lambda • S.resolvent hb lambda hlam (u : X)‖ ≤ M * ‖(u : X)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      calc
        lambda * ‖S.resolvent hb lambda hlam (u : X)‖
            ≤ lambda * ((M / (lambda - 0)) * ‖(u : X)‖) :=
          mul_le_mul_of_nonneg_left (((S.resolvent hb lambda hlam).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (S.resolvent_norm_le hb lambda hlam) (norm_nonneg _)))
            hlam.le
        _ = M * ‖(u : X)‖ := by rw [sub_zero, ← mul_assoc, mul_div_cancel₀ M hlam.ne']
    rw [hRu, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hRnorm le_rfl))
      hlam.le).trans_eq (by ring)

/-- Under `S.HasGrowthBound 0 M`, `S.fixedSubmodule` and
`(PaperLib.LinearPMap.range S.generator).topologicalClosure` are disjoint. -/
theorem disjoint_fixedSubmodule_closure_range_generator {S : StronglyContinuousSemigroup X}
    {M : ℝ} (hb : S.HasGrowthBound 0 M) :
    Disjoint S.fixedSubmodule (PaperLib.LinearPMap.range S.generator).topologicalClosure := by
  refine Submodule.disjoint_def.mpr fun x hx_fix hx_cl ↦ ?_
  have h1 : Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 x) := by
    simpa only [S.cesaroAverage_of_mem_fixedSubmodule hx_fix] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ x) atTop (𝓝 x))
  exact tendsto_nhds_unique h1 (S.tendsto_cesaroAverage_zero_of_mem_closure_range hb hx_cl)

/-- Cesàro Mean Ergodic characterization under `S.HasGrowthBound 0 M`: `S.cesaroAverage t x → p`
as `t → ∞` iff `p ∈ S.fixedSubmodule` and
`x - p ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure`. -/
theorem tendsto_cesaroAverage_iff_mem_fixedSubmodule_and_sub_mem
    {S : StronglyContinuousSemigroup X} {M : ℝ} (hb : S.HasGrowthBound 0 M) {x p : X} :
    Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 p) ↔
      p ∈ S.fixedSubmodule ∧
        x - p ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure := by
  constructor
  · exact fun hp ↦ ⟨S.mem_fixedSubmodule_of_tendsto_cesaroAverage hb hp,
      (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (tendsto_const_nhds.sub hp)
        (Eventually.of_forall fun t ↦ S.sub_cesaroAverage_mem_closure_range_generator t x)⟩
  · rintro ⟨hp_fix, hxp⟩
    have hsplit : ∀ t : ℝ, S.cesaroAverage t x = p + S.cesaroAverage t (x - p) := fun t ↦ by
      rw [S.cesaroAverage_sub, S.cesaroAverage_of_mem_fixedSubmodule hp_fix t, add_sub_cancel]
    simpa only [hsplit, add_zero] using
      tendsto_const_nhds.add (S.tendsto_cesaroAverage_zero_of_mem_closure_range hb hxp)

private lemma generator_resolvent_eq_sub {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {lambda : ℝ} (hlam : ω < lambda) (x : X) :
    S.generator ⟨S.resolvent hb lambda hlam x,
      S.generator_domain ▸ S.resolvent_mem_domain hb lambda hlam x⟩ =
      lambda • S.resolvent hb lambda hlam x - x :=
  eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp (S.resolventRightInv hb lambda hlam x)).symm

/-- Abel Mean Ergodic characterization under `S.HasGrowthBound 0 M`:
`lambda • S.resolventFun hb lambda x → p` along `𝓝[>] 0` iff `p ∈ S.fixedSubmodule` and
`x - p ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure`. -/
theorem tendsto_smul_resolventFun_iff_mem_fixedSubmodule_and_sub_mem
    {S : StronglyContinuousSemigroup X} {M : ℝ} (hb : S.HasGrowthBound 0 M) {x p : X} :
    Tendsto (fun lambda : ℝ ↦ lambda • S.resolventFun hb lambda x) (𝓝[>] 0) (𝓝 p) ↔
      p ∈ S.fixedSubmodule ∧
        x - p ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure := by
  constructor
  · intro hp
    have hxp : x - p ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure := by
      refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
        (tendsto_const_nhds.sub hp) ?_
      filter_upwards [self_mem_nhdsWithin] with lambda (hlam : 0 < lambda)
      rw [S.resolventFun_of_lt hb hlam]
      refine Submodule.le_topologicalClosure _ (PaperLib.LinearPMap.mem_range.mpr
        ⟨-⟨S.resolvent hb lambda hlam x,
          S.generator_domain ▸ S.resolvent_mem_domain hb lambda hlam x⟩, ?_⟩)
      rw [S.generator.map_neg, S.generator_resolvent_eq_sub hb hlam x, neg_sub]
    let u : ℝ → X := fun lambda ↦ lambda • S.resolventFun hb lambda x
    have hu_dom : ∀ lambda : ℝ, u lambda ∈ S.generator.domain := fun lambda ↦ by
      rcases le_or_gt lambda 0 with hlam | hlam
      · dsimp only [u]; rw [S.resolventFun_of_le hb hlam, zero_apply, smul_zero]
        exact S.generator.domain.zero_mem
      · dsimp only [u]; rw [S.resolventFun_of_lt hb hlam, S.generator_domain]
        exact S.domain.smul_mem lambda (S.resolvent_mem_domain hb lambda hlam x)
    have hAlim : Tendsto (fun lambda : ℝ ↦ S.generator ⟨u lambda, hu_dom lambda⟩)
        (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun lambda : ℝ ↦ lambda) (𝓝[>] 0) (𝓝 0) :=
        (continuous_id'.tendsto 0).mono_left nhdsWithin_le_nhds
      have hsmul : Tendsto (fun lambda : ℝ ↦ lambda • (u lambda - x)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_smul] using hid.smul (hp.sub tendsto_const_nhds)
      refine hsmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lambda (hlam : 0 < lambda)
      have hsub : (⟨u lambda, hu_dom lambda⟩ : S.generator.domain) =
          lambda • ⟨S.resolvent hb lambda hlam x,
            S.generator_domain ▸ S.resolvent_mem_domain hb lambda hlam x⟩ :=
        Subtype.ext (by dsimp only [u, Submodule.coe_smul]; rw [S.resolventFun_of_lt hb hlam])
      rw [hsub, S.generator.map_smul, S.generator_resolvent_eq_sub hb hlam x]
      dsimp only [u]; rw [S.resolventFun_of_lt hb hlam]
    obtain ⟨hp_dom, hp_gen⟩ := S.isClosed_generator.mem_domain_of_tendsto hu_dom hp hAlim
    exact ⟨S.mem_fixedSubmodule_iff_mem_ker_generator.mpr
      (LinearPMap.mem_ker_iff.mpr ⟨⟨p, hp_dom⟩, rfl, hp_gen⟩), hxp⟩
  · rintro ⟨hp_fix, hxp⟩
    have hlim := tendsto_const_nhds (x := p).add
      (S.tendsto_smul_resolventFun_zero_of_mem_closure_range hb hxp)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lambda (hlam : 0 < lambda)
    have hp_res : lambda • S.resolventFun hb lambda p = p := by
      rw [S.resolventFun_of_lt hb hlam]
      simpa only [smul_apply] using (S.mem_fixedSubmodule_iff_smul_resolvent_eq hb hlam).mp hp_fix
    rw [_root_.map_sub, smul_sub, hp_res, add_sub_cancel]

/-- Cesàro–Abel limit equivalence under `S.HasGrowthBound 0 M`. -/
theorem tendsto_cesaroAverage_iff_tendsto_smul_resolventFun
    {S : StronglyContinuousSemigroup X} {M : ℝ} (hb : S.HasGrowthBound 0 M) {x p : X} :
    Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 p) ↔
      Tendsto (fun lambda : ℝ ↦ lambda • S.resolventFun hb lambda x) (𝓝[>] 0) (𝓝 p) :=
  (S.tendsto_cesaroAverage_iff_mem_fixedSubmodule_and_sub_mem hb).trans
    (S.tendsto_smul_resolventFun_iff_mem_fixedSubmodule_and_sub_mem hb).symm

/-- **Mean Ergodic Theorem (Cesàro–Abel–Decomposition Equivalence)** for uniformly bounded
`C₀`-semigroups (`S.HasGrowthBound 0 M`) on a Banach space `X`. -/
theorem mean_ergodic_tfae {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (x p : X) :
    List.TFAE
      [Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 p),
       Tendsto (fun lambda : ℝ ↦ lambda • S.resolventFun hb lambda x) (𝓝[>] 0) (𝓝 p),
       p ∈ S.fixedSubmodule ∧
         x - p ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure] := by
  tfae_have 1 ↔ 3 := S.tendsto_cesaroAverage_iff_mem_fixedSubmodule_and_sub_mem hb
  tfae_have 2 ↔ 3 := S.tendsto_smul_resolventFun_iff_mem_fixedSubmodule_and_sub_mem hb
  tfae_finish

/-- Under `S.HasGrowthBound 0 M`, `S.ergodicSubspace` equals
`S.fixedSubmodule ⊔ (PaperLib.LinearPMap.range S.generator).topologicalClosure`. -/
theorem ergodicSubspace_eq_sup {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) :
    S.ergodicSubspace =
      S.fixedSubmodule ⊔ (PaperLib.LinearPMap.range S.generator).topologicalClosure := by
  ext x
  rw [mem_ergodicSubspace_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hp_fix, hxp⟩ :=
      (S.tendsto_cesaroAverage_iff_mem_fixedSubmodule_and_sub_mem hb).mp hp
    exact ⟨p, hp_fix, x - p, hxp, add_sub_cancel p x⟩
  · rintro ⟨p, hp_fix, q, hq, rfl⟩
    exact ⟨p, (S.tendsto_cesaroAverage_iff_mem_fixedSubmodule_and_sub_mem hb).mpr
      ⟨hp_fix, by rwa [add_sub_cancel_left]⟩⟩

/-- Abel resolvent characterization of membership in `S.ergodicSubspace` under
`S.HasGrowthBound 0 M`. -/
theorem mem_ergodicSubspace_iff_exists_tendsto_smul_resolventFun
    {S : StronglyContinuousSemigroup X} {M : ℝ} (hb : S.HasGrowthBound 0 M) {x : X} :
    x ∈ S.ergodicSubspace ↔
      ∃ p : X, Tendsto (fun lambda : ℝ ↦ lambda • S.resolventFun hb lambda x) (𝓝[>] 0) (𝓝 p) := by
  simp_rw [mem_ergodicSubspace_iff, S.tendsto_cesaroAverage_iff_tendsto_smul_resolventFun hb]

/-- Under `S.HasGrowthBound 0 M` on a Banach space `X`, `S.ergodicSubspace` is closed. -/
theorem isClosed_ergodicSubspace {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) :
    IsClosed (S.ergodicSubspace : Set X) := by
  have hM : 0 < M := zero_lt_one.trans_le hb.one_le
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_ergodicSubspace_iff]
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / (4 * M))
    (div_pos hε (mul_pos (by norm_num) hM))
  rw [dist_eq_norm] at hxy
  rcases mem_ergodicSubspace_iff.mp hy with ⟨q, hq⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hq (ε / 4) (by linarith)
  refine ⟨(fun t : ℝ ↦ S.cesaroAverage t x) '' Ici T, image_mem_map (Ici_mem_atTop T), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hbound (r : ℝ) : dist (S.cesaroAverage r x) (S.cesaroAverage r y) < ε / 4 := by
    rw [dist_eq_norm, ← S.cesaroAverage_sub, ← cesaroCLM_apply]
    calc
      ‖S.cesaroCLM r (x - y)‖ ≤ M * ‖x - y‖ := ((S.cesaroCLM r).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (S.norm_cesaroCLM_le_of_hasGrowthBound_zero hb r)
          (norm_nonneg _))
      _ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hxy hM
      _ = ε / 4 := by have := hM.ne'; field_simp
  have hty : dist q (S.cesaroAverage t y) < ε / 4 := dist_comm (S.cesaroAverage t y) q ▸ hT t ht
  have htx : dist (S.cesaroAverage t y) (S.cesaroAverage t x) < ε / 4 :=
    dist_comm (S.cesaroAverage t x) (S.cesaroAverage t y) ▸ hbound t
  linarith [dist_triangle4 (S.cesaroAverage s x) (S.cesaroAverage s y) q (S.cesaroAverage t x),
    dist_triangle q (S.cesaroAverage t y) (S.cesaroAverage t x), hbound s, hT s hs]

end ErgodicComplete

end StronglyContinuousSemigroup

/-! ### Contraction-semigroup specializations -/

namespace ContractionSemigroup

section Complete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Resolvent fixed-point characterization for a contraction semigroup at any `lambda > 0`. -/
theorem mem_fixedSubmodule_iff_smul_resolvent_eq (S : ContractionSemigroup X) {lambda : ℝ}
    (hlambda : 0 < lambda) {x : X} :
    x ∈ S.fixedSubmodule ↔ (lambda • S.resolvent lambda hlambda) x = x := by
  rw [S.resolvent_eq_stronglyContinuousSemigroup_resolvent]
  exact S.toStronglyContinuousSemigroup.mem_fixedSubmodule_iff_smul_resolvent_eq
    S.hasGrowthBound hlambda

/-- Cesàro orbit averages of a contraction semigroup vanish at infinity on
`(PaperLib.LinearPMap.range S.generator).topologicalClosure`. -/
theorem tendsto_cesaroAverage_zero_of_mem_closure_range (S : ContractionSemigroup X) {y : X}
    (hy : y ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure) :
    Tendsto (fun t : ℝ ↦ S.cesaroAverage t y) atTop (𝓝 0) :=
  S.toStronglyContinuousSemigroup.tendsto_cesaroAverage_zero_of_mem_closure_range
    S.hasGrowthBound hy

/-- Abel resolvent averages of a contraction semigroup vanish along `𝓝[>] 0` on
`(PaperLib.LinearPMap.range S.generator).topologicalClosure`. -/
theorem tendsto_smul_resolventFun_zero_of_mem_closure_range (S : ContractionSemigroup X) {y : X}
    (hy : y ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure) :
    Tendsto (fun lambda : ℝ ↦ lambda • S.resolventFun lambda y) (𝓝[>] 0) (𝓝 0) :=
  S.resolventFun_eq ▸
    S.toStronglyContinuousSemigroup.tendsto_smul_resolventFun_zero_of_mem_closure_range
      S.hasGrowthBound hy

/-- For a contraction semigroup, `S.fixedSubmodule` and
`(PaperLib.LinearPMap.range S.generator).topologicalClosure` have trivial intersection. -/
theorem disjoint_fixedSubmodule_closure_range_generator (S : ContractionSemigroup X) :
    Disjoint S.fixedSubmodule (PaperLib.LinearPMap.range S.generator).topologicalClosure :=
  S.toStronglyContinuousSemigroup.disjoint_fixedSubmodule_closure_range_generator S.hasGrowthBound

/-- **Mean Ergodic Theorem** for contraction semigroups on Banach spaces. -/
theorem mean_ergodic_tfae (S : ContractionSemigroup X) (x p : X) :
    List.TFAE
      [Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 p),
       Tendsto (fun lambda : ℝ ↦ lambda • S.resolventFun lambda x) (𝓝[>] 0) (𝓝 p),
       p ∈ S.fixedSubmodule ∧
         x - p ∈ (PaperLib.LinearPMap.range S.generator).topologicalClosure] :=
  S.resolventFun_eq ▸ S.toStronglyContinuousSemigroup.mean_ergodic_tfae S.hasGrowthBound x p

/-- For a contraction semigroup, `S.ergodicSubspace` equals
`S.fixedSubmodule ⊔ (PaperLib.LinearPMap.range S.generator).topologicalClosure`. -/
theorem ergodicSubspace_eq_sup (S : ContractionSemigroup X) :
    S.ergodicSubspace =
      S.fixedSubmodule ⊔ (PaperLib.LinearPMap.range S.generator).topologicalClosure :=
  S.toStronglyContinuousSemigroup.ergodicSubspace_eq_sup S.hasGrowthBound

/-- The ergodic subspace of a contraction semigroup on a Banach space is closed. -/
theorem isClosed_ergodicSubspace (S : ContractionSemigroup X) :
    IsClosed (S.ergodicSubspace : Set X) :=
  S.toStronglyContinuousSemigroup.isClosed_ergodicSubspace S.hasGrowthBound

end Complete

end ContractionSemigroup

/-! ### Domain-authentic positive and negative witnesses -/

section Witnesses

private lemma ofBounded_smul_one_realOperator_apply (c t x : ℝ) (ht : 0 ≤ t) :
    (StronglyContinuousSemigroup.ofBounded (c • (1 : ℝ →L[ℝ] ℝ))).realOperator t x =
      Real.exp (c * t) * x := by
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ ht]
  have heig : (t • (c • (1 : ℝ →L[ℝ] ℝ))) x = (c * t) • x := by
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul]; ring
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, ← Real.exp_eq_exp_ℝ, smul_eq_mul]

/-- Positive non-vacuity witness on `ℝ`: the decay semigroup `t ↦ exp (-t)` is a contraction
semigroup with `fixedSubmodule = ⊥`, `PaperLib.LinearPMap.range generator = ⊤`,
`ergodicSubspace = ⊤`, and Cesàro averages converging to `0`, whereas
`(ContractionSemigroup.id ℝ).fixedSubmodule = ⊤`. -/
theorem ContractionSemigroup.exists_fixedSubmodule_eq_bot_and_ergodicSubspace_eq_top :
    ∃ S : ContractionSemigroup ℝ,
      S.fixedSubmodule = ⊥ ∧
        PaperLib.LinearPMap.range S.generator = ⊤ ∧
        S.ergodicSubspace = ⊤ ∧
        (∀ x : ℝ, Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 0)) ∧
        (ContractionSemigroup.id ℝ).fixedSubmodule = ⊤ := by
  let A : ℝ →L[ℝ] ℝ := (-1 : ℝ) • (1 : ℝ →L[ℝ] ℝ)
  let S₀ : StronglyContinuousSemigroup ℝ := StronglyContinuousSemigroup.ofBounded A
  have hS₀_contract : ∀ t : ℝ≥0, ‖S₀ t‖ ≤ 1 := fun t ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.val_nonneg
      have hval : S₀ t x = Real.exp (-1 * (t : ℝ)) * x :=
        S₀.realOperator_coe t ▸ ofBounded_smul_one_realOperator_apply (-1) (t : ℝ) x ht0
      rw [hval, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
      exact mul_le_of_le_one_left (abs_nonneg x) (Real.exp_le_one_iff.mpr (by linarith))
  let S : ContractionSemigroup ℝ := ⟨S₀, hS₀_contract⟩
  have hfix : S.fixedSubmodule = ⊥ := by
    rw [S.toStronglyContinuousSemigroup.fixedSubmodule_eq_ker_generator]
    ext x; simp [S, S₀, A]
  have hrange : PaperLib.LinearPMap.range S.generator = ⊤ := by
    change PaperLib.LinearPMap.range S₀.generator = ⊤
    rw [StronglyContinuousSemigroup.ofBounded_generator, PaperLib.LinearPMap.toPMap_range]
    ext y
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
    exact ⟨-y, by simp [A]⟩
  have hcl_top : (PaperLib.LinearPMap.range S.generator).topologicalClosure = ⊤ := by
    rw [hrange]
    exact eq_top_iff.mpr (Submodule.le_topologicalClosure ⊤)
  have herg : S.ergodicSubspace = ⊤ := by
    rw [S.ergodicSubspace_eq_sup, hfix, hcl_top, bot_sup_eq]
  refine ⟨S, hfix, hrange, herg, fun x ↦ ?_, ?_⟩
  · exact S.tendsto_cesaroAverage_zero_of_mem_closure_range (hcl_top.symm ▸ Submodule.mem_top)
  · rw [ContractionSemigroup.id_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.id_fixedSubmodule]

/-- Negative witness on `ℝ` demonstrating sharpness of uniform boundedness: for
`S = ofBounded (1 : ℝ →L[ℝ] ℝ)` (`t ↦ exp t`), `S.cesaroAverage t 1 = (exp t - 1) / t → +∞`, so
`(1 : ℝ) ∉ S.ergodicSubspace` and `S.ergodicSubspace ≠ ⊤`. -/
theorem StronglyContinuousSemigroup.notMem_ofBounded_one_ergodicSubspace :
    (1 : ℝ) ∉ (StronglyContinuousSemigroup.ofBounded (1 : ℝ →L[ℝ] ℝ)).ergodicSubspace ∧
      (StronglyContinuousSemigroup.ofBounded (1 : ℝ →L[ℝ] ℝ)).ergodicSubspace ≠ ⊤ := by
  let S := StronglyContinuousSemigroup.ofBounded (1 : ℝ →L[ℝ] ℝ)
  have hform : ∀ t : ℝ, 0 < t → S.cesaroAverage t 1 = (Real.exp t - 1) / t := fun t ht ↦ by
    have hS : S = StronglyContinuousSemigroup.ofBounded ((1 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) := by simp [S]
    rw [S.cesaroAverage_of_pos ht, ← intervalIntegral.integral_of_le ht.le]
    have hint_eq : ∫ s in (0 : ℝ)..t, S.realOperator s 1 = ∫ s in (0 : ℝ)..t, Real.exp s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.le] at hs
        rw [hS, ofBounded_smul_one_realOperator_apply 1 s 1 hs.1, one_mul, mul_one]
    rw [hint_eq, integral_exp, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
  have hdiv : Tendsto (fun t : ℝ ↦ S.cesaroAverage t 1) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp t / t) atTop atTop := by
      simpa only [pow_one] using Real.tendsto_exp_div_pow_atTop 1
    have h2 : Tendsto (fun t : ℝ ↦ -((1 : ℝ) / t)) atTop (𝓝 0) := by
      simpa only [neg_zero, id_eq] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).neg
    refine (h1.atTop_add h2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hform t ht, sub_div, sub_eq_add_neg]
  have hnot : (1 : ℝ) ∉ S.ergodicSubspace := by
    rw [StronglyContinuousSemigroup.mem_ergodicSubspace_iff]
    exact fun ⟨p, hp⟩ ↦ not_tendsto_nhds_of_tendsto_atTop hdiv p hp
  exact ⟨hnot, fun htop ↦ hnot (htop ▸ Submodule.mem_top)⟩

end Witnesses

end TauCeti.Semigroups

end
