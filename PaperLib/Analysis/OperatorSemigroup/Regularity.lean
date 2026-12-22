module

public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic
public import TauCeti.Analysis.Semigroups.Similarity
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Eventual and Immediate Norm Continuity and Compactness of Operator Semigroups

This module develops operator-norm continuity and compactness regularity classes for strongly
continuous one-parameter semigroups (`TauCeti.Semigroups.StronglyContinuousSemigroup`) and
contraction semigroups (`TauCeti.Semigroups.ContractionSemigroup`) on real normed and Banach spaces:

1. **Regularity classes**: `IsNormContinuousAfter`, `IsEventuallyNormContinuous`,
   `IsImmediatelyNormContinuous`, `IsCompactAfter`, `IsEventuallyCompact`, and
   `IsImmediatelyCompact`, with `ℝ`, `ℝ≥0`, and `ContinuousOn` `(0, ∞)` characterizations.
2. **Persistence, Ascoli upgrade, and functorial invariance**: single-time compactness persistence,
   F. Riesz characterization at `0`, right-continuity at `t ≥ t₀` and two-sided norm continuity at
   `t > t₀` from compactness at `t₀` via Ascoli's theorem, and invariance under `expShift` and
   `similar`.
3. **Pazy's characterization**: operator-valued Bochner Laplace integral formula for `R(λ, A)`,
   Hahn–Banach Bochner permanence of compact operators, compactness of local operator orbit
   integrals, and the three-way equivalence `isImmediatelyCompact_tfae`.
4. **Infinite-dimensional `ℓ²(ℕ)` separation witnesses**: the diagonal heat semigroup with
   multiplier `m n = n + 1` is immediately compact yet discontinuous in operator norm at `0`, while
   `StronglyContinuousSemigroup.id` on `ℓ²(ℕ)` is uniformly continuous yet not eventually compact.

## Main declarations

* `StronglyContinuousSemigroup.IsNormContinuousAfter`, `IsEventuallyNormContinuous`,
  `IsImmediatelyNormContinuous`, `IsCompactAfter`, `IsEventuallyCompact`, `IsImmediatelyCompact`.
* `StronglyContinuousSemigroup.isCompactOperator_of_le`,
  `isCompactOperator_zero_iff_finiteDimensional`, `tendsto_sub_id_comp_of_isCompactOperator`,
  `continuousWithinAt_Ici_realOperator_of_isCompactOperator`,
  `continuousAt_realOperator_of_isCompactOperator`,
  `IsCompactAfter.isNormContinuousAfter`, `IsEventuallyCompact.isEventuallyNormContinuous`,
  `IsImmediatelyCompact.isImmediatelyNormContinuous`.
* `StronglyContinuousSemigroup.isNormContinuousAfter_expShift_iff`,
  `isNormContinuousAfter_similar_iff`, `isCompactAfter_expShift_iff`, `isCompactAfter_similar_iff`,
  `hasCompactResolvent_generator_expShift_iff`, `hasCompactResolvent_generator_similar_iff`.
* `StronglyContinuousSemigroup.IsImmediatelyNormContinuous.generator_resolvent_eq_integral`,
  `isCompactOperator_intervalIntegral_realOperator`, `isImmediatelyCompact_tfae`,
  `isImmediatelyCompact_iff`, `isImmediatelyCompact_iff_forall_resolventSet`.
* `ContractionSemigroup.ofLpMultiplication_nat_isImmediatelyCompact`,
  `StronglyContinuousSemigroup.not_id_lp_two_nat_isEventuallyCompact`,
  `exists_isImmediatelyCompact_and_not_continuousAt_zero_lp_two`,
  `exists_continuous_and_not_isEventuallyCompact_lp_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology lp

namespace TauCeti.Semigroups

/-! ### 1. Eventual and Immediate Norm Continuity and Compactness -/

namespace StronglyContinuousSemigroup

section RegularityDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Continuity of `S.realOperator` at `(s : ℝ)` is equivalent to continuity of `S` at `s`. -/
theorem continuousAt_realOperator_coe_iff (S : StronglyContinuousSemigroup X) (s : ℝ≥0) :
    ContinuousAt S.realOperator (s : ℝ) ↔ ContinuousAt (fun u : ℝ≥0 ↦ S u) s :=
  ⟨fun h ↦ (h.comp NNReal.continuous_coe.continuousAt).congr
      (Eventually.of_forall fun u ↦ S.realOperator_coe u),
    fun h ↦ (h.comp_of_eq continuous_real_toNNReal.continuousAt Real.toNNReal_coe).congr
      (Eventually.of_forall fun u ↦ (S.realOperator_def u).symm)⟩

/-- `S` is **norm-continuous after `t₀`** if `S.realOperator` is continuous at every `t > t₀`. -/
def IsNormContinuousAfter (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) : Prop :=
  ∀ t : ℝ, (t₀ : ℝ) < t → ContinuousAt S.realOperator t

/-- Unfolding equivalence for `StronglyContinuousSemigroup.IsNormContinuousAfter`. -/
theorem isNormContinuousAfter_def (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) :
    S.IsNormContinuousAfter t₀ ↔ ∀ t : ℝ, (t₀ : ℝ) < t → ContinuousAt S.realOperator t := Iff.rfl

/-- Pointwise continuity characterization of `StronglyContinuousSemigroup.IsNormContinuousAfter`. -/
@[grind =]
theorem isNormContinuousAfter_iff {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0} :
    S.IsNormContinuousAfter t₀ ↔ ∀ t : ℝ, (t₀ : ℝ) < t → ContinuousAt S.realOperator t := Iff.rfl

/-- Characterization of `IsNormContinuousAfter` on nonnegative real times `s : ℝ≥0` (`t₀ < s`). -/
theorem isNormContinuousAfter_iff_nnreal (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) :
    S.IsNormContinuousAfter t₀ ↔ ∀ s : ℝ≥0, t₀ < s → ContinuousAt (fun u : ℝ≥0 ↦ S u) s := by
  rw [isNormContinuousAfter_iff]
  refine ⟨fun h s hs ↦ (S.continuousAt_realOperator_coe_iff s).mp (h s (by exact_mod_cast hs)),
    fun h t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (t₀.coe_nonneg.trans_lt ht).le
  have hs_coe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  rw [← hs_coe]
  exact (S.continuousAt_realOperator_coe_iff t.toNNReal).mpr (h _ (by exact_mod_cast hs_coe ▸ ht))

/-- If `S` is norm-continuous after `t₀`, then `S.realOperator` is continuous on `(t₀, ∞)`. -/
theorem IsNormContinuousAfter.continuousOn_Ioi {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0}
    (h : S.IsNormContinuousAfter t₀) : ContinuousOn S.realOperator (Set.Ioi (t₀ : ℝ)) :=
  fun t ht ↦ (h t ht).continuousWithinAt

/-- Characterization of `IsNormContinuousAfter` by `ContinuousOn S.realOperator (Set.Ioi t₀)`. -/
theorem isNormContinuousAfter_iff_continuousOn_Ioi (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) :
    S.IsNormContinuousAfter t₀ ↔ ContinuousOn S.realOperator (Set.Ioi (t₀ : ℝ)) :=
  ⟨IsNormContinuousAfter.continuousOn_Ioi, fun h _ ht ↦ h.continuousAt (Ioi_mem_nhds ht)⟩

/-- Monotonicity of `IsNormContinuousAfter` in the threshold time `t₀`. -/
theorem IsNormContinuousAfter.mono {S : StronglyContinuousSemigroup X} {t₀ t₁ : ℝ≥0}
    (h : S.IsNormContinuousAfter t₀) (hle : t₀ ≤ t₁) : S.IsNormContinuousAfter t₁ :=
  fun t ht ↦ h t ((NNReal.coe_le_coe.mpr hle).trans_lt ht)

/-- `S` is **eventually norm-continuous** if it is norm-continuous after some `t₀ : ℝ≥0`. -/
def IsEventuallyNormContinuous (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ t₀ : ℝ≥0, S.IsNormContinuousAfter t₀

/-- Unfolding equivalence for `StronglyContinuousSemigroup.IsEventuallyNormContinuous`. -/
theorem isEventuallyNormContinuous_def (S : StronglyContinuousSemigroup X) :
    S.IsEventuallyNormContinuous ↔ ∃ t₀ : ℝ≥0, S.IsNormContinuousAfter t₀ := Iff.rfl

/-- Existential threshold characterization of `IsEventuallyNormContinuous`. -/
@[grind =]
theorem isEventuallyNormContinuous_iff {S : StronglyContinuousSemigroup X} :
    S.IsEventuallyNormContinuous ↔ ∃ t₀ : ℝ≥0, S.IsNormContinuousAfter t₀ := Iff.rfl

/-- Norm continuity after `t₀` implies eventual norm continuity. -/
theorem IsNormContinuousAfter.isEventuallyNormContinuous {S : StronglyContinuousSemigroup X}
    {t₀ : ℝ≥0} (h : S.IsNormContinuousAfter t₀) : S.IsEventuallyNormContinuous := ⟨t₀, h⟩

/-- `S` is **immediately norm-continuous** if it is norm-continuous after `0` (on `(0, ∞)`). -/
def IsImmediatelyNormContinuous (S : StronglyContinuousSemigroup X) : Prop :=
  S.IsNormContinuousAfter 0

/-- Unfolding equivalence for `StronglyContinuousSemigroup.IsImmediatelyNormContinuous`. -/
theorem isImmediatelyNormContinuous_def (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyNormContinuous ↔ S.IsNormContinuousAfter 0 := Iff.rfl

/-- Characterization of `IsImmediatelyNormContinuous` by `ContinuousAt S.realOperator t` for
all `t > 0`. -/
@[grind =]
theorem isImmediatelyNormContinuous_iff_forall_pos {S : StronglyContinuousSemigroup X} :
    S.IsImmediatelyNormContinuous ↔ ∀ t : ℝ, 0 < t → ContinuousAt S.realOperator t := by
  simp only [isImmediatelyNormContinuous_def, isNormContinuousAfter_iff, NNReal.coe_zero]

/-- Characterization of `IsImmediatelyNormContinuous` on strictly positive `s : ℝ≥0`. -/
theorem isImmediatelyNormContinuous_iff_nnreal (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyNormContinuous ↔ ∀ s : ℝ≥0, 0 < s → ContinuousAt (fun u : ℝ≥0 ↦ S u) s :=
  S.isNormContinuousAfter_iff_nnreal 0

/-- Characterization of `IsImmediatelyNormContinuous` by `ContinuousOn` on `Set.Ioi 0`. -/
theorem isImmediatelyNormContinuous_iff_continuousOn_Ioi (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyNormContinuous ↔ ContinuousOn S.realOperator (Set.Ioi 0) := by
  rw [isImmediatelyNormContinuous_def]
  simpa only [NNReal.coe_zero] using S.isNormContinuousAfter_iff_continuousOn_Ioi 0

/-- An immediately norm-continuous semigroup is continuous in operator norm on `(0, ∞)`. -/
theorem IsImmediatelyNormContinuous.continuousOn_Ioi {S : StronglyContinuousSemigroup X}
    (h : S.IsImmediatelyNormContinuous) : ContinuousOn S.realOperator (Set.Ioi 0) :=
  (S.isImmediatelyNormContinuous_iff_continuousOn_Ioi).mp h

/-- Immediate norm continuity implies norm continuity after every threshold `t₀ : ℝ≥0`. -/
theorem IsImmediatelyNormContinuous.isNormContinuousAfter {S : StronglyContinuousSemigroup X}
    (h : S.IsImmediatelyNormContinuous) (t₀ : ℝ≥0) : S.IsNormContinuousAfter t₀ :=
  IsNormContinuousAfter.mono h zero_le

/-- Every immediately norm-continuous semigroup is eventually norm-continuous. -/
theorem IsImmediatelyNormContinuous.isEventuallyNormContinuous {S : StronglyContinuousSemigroup X}
    (h : S.IsImmediatelyNormContinuous) : S.IsEventuallyNormContinuous := ⟨0, h⟩

/-- Every uniformly continuous semigroup is immediately norm-continuous. -/
theorem IsImmediatelyNormContinuous.of_continuous {S : StronglyContinuousSemigroup X}
    (hS : Continuous fun t : ℝ≥0 ↦ S t) : S.IsImmediatelyNormContinuous :=
  (S.isImmediatelyNormContinuous_iff_nnreal).mpr fun _ _ ↦ hS.continuousAt

/-- `S` is **compact after `t₀`** if `S.realOperator t` is compact for every `t > t₀`. -/
def IsCompactAfter (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) : Prop :=
  ∀ t : ℝ, (t₀ : ℝ) < t → IsCompactOperator (S.realOperator t : X → X)

/-- Unfolding equivalence for `StronglyContinuousSemigroup.IsCompactAfter`. -/
theorem isCompactAfter_def (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) :
    S.IsCompactAfter t₀ ↔ ∀ t : ℝ, (t₀ : ℝ) < t → IsCompactOperator (S.realOperator t : X → X) :=
  Iff.rfl

/-- Pointwise compactness characterization of `StronglyContinuousSemigroup.IsCompactAfter`. -/
@[grind =]
theorem isCompactAfter_iff {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0} :
    S.IsCompactAfter t₀ ↔ ∀ t : ℝ, (t₀ : ℝ) < t → IsCompactOperator (S.realOperator t : X → X) :=
  Iff.rfl

/-- Characterization of `IsCompactAfter` on nonnegative real times `t : ℝ≥0` (`t₀ < t`). -/
theorem isCompactAfter_iff_nnreal (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) :
    S.IsCompactAfter t₀ ↔ ∀ t : ℝ≥0, t₀ < t → IsCompactOperator (S t : X → X) := by
  rw [isCompactAfter_iff]
  refine ⟨fun h t ht ↦ by simpa only [S.realOperator_coe] using h t (by exact_mod_cast ht),
    fun h t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (t₀.coe_nonneg.trans_lt ht).le
  have hs_coe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  rw [← hs_coe, S.realOperator_coe]
  exact h t.toNNReal (by exact_mod_cast hs_coe ▸ ht)

/-- Monotonicity of `IsCompactAfter` in the threshold time `t₀`. -/
theorem IsCompactAfter.mono {S : StronglyContinuousSemigroup X} {t₀ t₁ : ℝ≥0}
    (h : S.IsCompactAfter t₀) (hle : t₀ ≤ t₁) : S.IsCompactAfter t₁ :=
  fun t ht ↦ h t ((NNReal.coe_le_coe.mpr hle).trans_lt ht)

/-- `S` is **eventually compact** if it is compact after some `t₀ : ℝ≥0`. -/
def IsEventuallyCompact (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ t₀ : ℝ≥0, S.IsCompactAfter t₀

/-- Unfolding equivalence for `StronglyContinuousSemigroup.IsEventuallyCompact`. -/
theorem isEventuallyCompact_def (S : StronglyContinuousSemigroup X) :
    S.IsEventuallyCompact ↔ ∃ t₀ : ℝ≥0, S.IsCompactAfter t₀ := Iff.rfl

/-- Existential threshold characterization of `IsEventuallyCompact`. -/
@[grind =]
theorem isEventuallyCompact_iff {S : StronglyContinuousSemigroup X} :
    S.IsEventuallyCompact ↔ ∃ t₀ : ℝ≥0, S.IsCompactAfter t₀ := Iff.rfl

/-- Compactness after `t₀` implies eventual compactness. -/
theorem IsCompactAfter.isEventuallyCompact {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0}
    (h : S.IsCompactAfter t₀) : S.IsEventuallyCompact := ⟨t₀, h⟩

/-- `S` is **immediately compact** if `S.realOperator t` is compact for every `t > 0`. -/
def IsImmediatelyCompact (S : StronglyContinuousSemigroup X) : Prop :=
  S.IsCompactAfter 0

/-- Unfolding equivalence for `StronglyContinuousSemigroup.IsImmediatelyCompact`. -/
theorem isImmediatelyCompact_def (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyCompact ↔ S.IsCompactAfter 0 := Iff.rfl

/-- Characterization of `IsImmediatelyCompact` by compactness of `S.realOperator t` for all
`t > 0`. -/
@[grind =]
theorem isImmediatelyCompact_iff_forall_pos {S : StronglyContinuousSemigroup X} :
    S.IsImmediatelyCompact ↔ ∀ t : ℝ, 0 < t → IsCompactOperator (S.realOperator t : X → X) := by
  simp only [isImmediatelyCompact_def, isCompactAfter_iff, NNReal.coe_zero]

/-- Characterization of `IsImmediatelyCompact` on strictly positive `t : ℝ≥0`. -/
theorem isImmediatelyCompact_iff_nnreal (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyCompact ↔ ∀ t : ℝ≥0, 0 < t → IsCompactOperator (S t : X → X) :=
  S.isCompactAfter_iff_nnreal 0

/-- Immediate compactness implies compactness after every threshold `t₀ : ℝ≥0`. -/
theorem IsImmediatelyCompact.isCompactAfter {S : StronglyContinuousSemigroup X}
    (h : S.IsImmediatelyCompact) (t₀ : ℝ≥0) : S.IsCompactAfter t₀ :=
  IsCompactAfter.mono h zero_le

/-- Every immediately compact semigroup is eventually compact. -/
theorem IsImmediatelyCompact.isEventuallyCompact {S : StronglyContinuousSemigroup X}
    (h : S.IsImmediatelyCompact) : S.IsEventuallyCompact := ⟨0, h⟩

end RegularityDefs

/-! ### 2. Persistence, Ascoli Upgrade, and Functorial Invariance -/

section PersistenceAndInvariance

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Single-time persistence of compactness**: compactness at `t₀` persists for all `t ≥ t₀`. -/
theorem isCompactOperator_of_le (S : StronglyContinuousSemigroup X) {t₀ t : ℝ≥0}
    (hc : IsCompactOperator (S t₀ : X → X)) (ht : t₀ ≤ t) :
    IsCompactOperator (S t : X → X) := by
  have heq : S t = (S (t - t₀)).comp (S t₀) := by
    rw [← S.map_add, tsub_add_cancel_of_le ht]
  rw [heq, ContinuousLinearMap.coe_comp]
  exact hc.clm_comp (S (t - t₀))

/-- Real-time form of single-time compactness persistence for `t ≥ t₀`. -/
theorem isCompactOperator_realOperator_of_le (S : StronglyContinuousSemigroup X) {t₀ : ℝ≥0}
    {t : ℝ} (hc : IsCompactOperator (S t₀ : X → X)) (ht : (t₀ : ℝ) ≤ t) :
    IsCompactOperator (S.realOperator t : X → X) := by
  rw [S.realOperator_def]
  exact S.isCompactOperator_of_le hc
    (by exact_mod_cast (Real.coe_toNNReal t (t₀.coe_nonneg.trans ht)).symm ▸ ht)

/-- If `S t₀` is compact at `t₀`, then `S` is compact after `t₀`. -/
theorem isCompactAfter_of_isCompactOperator (S : StronglyContinuousSemigroup X) {t₀ : ℝ≥0}
    (hc : IsCompactOperator (S t₀ : X → X)) : S.IsCompactAfter t₀ :=
  fun _ ht ↦ S.isCompactOperator_realOperator_of_le hc ht.le

/-- Characterization of `IsEventuallyCompact` by compactness at a single nonnegative time `t₀`. -/
theorem isEventuallyCompact_iff_exists_isCompactOperator (S : StronglyContinuousSemigroup X) :
    S.IsEventuallyCompact ↔ ∃ t₀ : ℝ≥0, IsCompactOperator (S t₀ : X → X) :=
  ⟨fun ⟨t₀, ht₀⟩ ↦ ⟨t₀ + 1, (S.isCompactAfter_iff_nnreal t₀).mp ht₀ (t₀ + 1) (lt_add_one t₀)⟩,
    fun ⟨t₀, hc⟩ ↦ ⟨t₀, S.isCompactAfter_of_isCompactOperator hc⟩⟩

/-- **F. Riesz characterization at zero**: `S 0 = id` is compact iff `X` is finite-dimensional. -/
theorem isCompactOperator_zero_iff_finiteDimensional (S : StronglyContinuousSemigroup X) :
    IsCompactOperator (S 0 : X → X) ↔ FiniteDimensional ℝ X := by
  rw [S.map_zero]; exact isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := X)

/-- On a finite-dimensional real normed space, every `C₀`-semigroup is immediately compact. -/
theorem isImmediatelyCompact_of_finiteDimensional [FiniteDimensional ℝ X]
    (S : StronglyContinuousSemigroup X) : S.IsImmediatelyCompact :=
  S.isCompactAfter_of_isCompactOperator ((S.isCompactOperator_zero_iff_finiteDimensional).mpr ‹_›)

/-- **Ascoli precomposition upgrade**: on a Banach space `X`, if `S t₀` is compact, then
`(S.realOperator h - id) ∘ S t₀ → 0` in operator norm as `h → 0⁺`. -/
theorem tendsto_sub_id_comp_of_isCompactOperator [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {t₀ : ℝ≥0}
    (hc : IsCompactOperator (S t₀ : X → X)) :
    Tendsto (fun h : ℝ ↦ (S.realOperator h - ContinuousLinearMap.id ℝ X).comp (S t₀))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let A : ℝ → X →L[ℝ] X := fun h ↦ S.realOperator (min h 1) - ContinuousLinearMap.id ℝ X
  have hclamp : Tendsto (fun h : ℝ ↦ min h 1) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun h : ℝ ↦ min h 1) 0 :=
      continuous_id.continuousAt.min continuous_const.continuousAt
    simpa only [min_eq_left zero_le_one] using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hA_lim : Tendsto (fun h : ℝ ↦ (A h).comp (S t₀)) (𝓝[>] 0) (𝓝 0) := by
    refine ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator
      (C := M * Real.exp (max ω 0 * 1) + 1) ?_ ?_ (S t₀) hc
    · intro h
      refine (norm_sub_le _ _).trans (add_le_add ?_ ContinuousLinearMap.norm_id_le)
      rw [← S.realOperator_max_zero]
      exact hb.norm_le_mul_exp_max_zero_mul_of_le (le_max_right _ _)
        (max_le (min_le_right h 1) zero_le_one)
    · intro x
      have hx : Tendsto (fun u : ℝ ↦ S.realOperator u x - x) (𝓝 0) (𝓝 0) := by
        simpa only [S.realOperator_zero_apply, sub_self] using
          (S.realOperator_continuousAt_zero x).tendsto.sub (tendsto_const_nhds (x := x))
      simpa only [A, Function.comp_def, sub_apply, ContinuousLinearMap.id_apply] using
        hx.comp hclamp
  refine hA_lim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  simp only [A, min_eq_left hh.2]

/-- On a Banach space, compactness at `t₀` implies right-continuity in norm at every `t ≥ t₀`. -/
theorem continuousWithinAt_Ici_realOperator_of_isCompactOperator [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {t₀ : ℝ≥0} {t : ℝ}
    (hc : IsCompactOperator (S t₀ : X → X)) (ht : (t₀ : ℝ) ≤ t) :
    ContinuousWithinAt S.realOperator (Set.Ici t) t := by
  have ht0 : 0 ≤ t := t₀.coe_nonneg.trans ht
  let tn : ℝ≥0 := t.toNNReal
  have htn_coe : (tn : ℝ) = t := Real.coe_toNNReal t ht0
  have hct : IsCompactOperator (S tn : X → X) :=
    S.isCompactOperator_of_le hc (by exact_mod_cast htn_coe.symm ▸ ht)
  have hlim := S.tendsto_sub_id_comp_of_isCompactOperator hct
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  have hshift : Tendsto (fun u : ℝ ↦ u - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [sub_self] using
        ((by fun_prop : ContinuousAt (fun u : ℝ ↦ u - t) t).tendsto.mono_left nhdsWithin_le_nhds),
      by filter_upwards [self_mem_nhdsWithin] with u (hu : t < u) using sub_pos.mpr hu⟩
  refine (hlim.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  simp only [Function.comp_apply]
  have hadd : S.realOperator u = (S.realOperator (u - t)).comp (S.realOperator t) := by
    conv_lhs => rw [← sub_add_cancel u t]
    exact S.realOperator_add (u - t) t (sub_pos.mpr hu).le ht0
  rw [hadd, ← htn_coe, S.realOperator_coe, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.id_comp]

/-- On a Banach space, compactness at `t₀` implies two-sided norm continuity at every `t > t₀`. -/
theorem continuousAt_realOperator_of_isCompactOperator [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {t₀ : ℝ≥0} {t : ℝ}
    (hc : IsCompactOperator (S t₀ : X → X)) (ht : (t₀ : ℝ) < t) :
    ContinuousAt S.realOperator t := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_,
    continuousWithinAt_Ioi_iff_Ici.mpr
      (S.continuousWithinAt_Ici_realOperator_of_isCompactOperator hc ht.le)⟩
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  let δ : ℝ := (t - t₀) / 3
  have hδ : 0 < δ := by change 0 < (t - t₀) / 3; linarith
  let s : ℝ := (t₀ : ℝ) + δ
  have hs0 : 0 ≤ s := add_nonneg t₀.coe_nonneg hδ.le
  let sn : ℝ≥0 := s.toNNReal
  have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s hs0
  have hcs : IsCompactOperator (S sn : X → X) := S.isCompactOperator_of_le hc
    (by exact_mod_cast (by have : s = t₀ + (t - t₀) / 3 := rfl; linarith [hsn_coe] : (t₀ : ℝ) ≤ sn))
  have hsub : Tendsto (fun u : ℝ ↦ t - u) (𝓝[<] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [sub_self] using
        ((by fun_prop : ContinuousAt (fun u : ℝ ↦ t - u) t).tendsto.mono_left nhdsWithin_le_nhds),
      by filter_upwards [self_mem_nhdsWithin] with u (hu : u < t) using sub_pos.mpr hu⟩
  have hnorm_zero : Tendsto (fun u : ℝ ↦ ‖(S.realOperator (t - u) -
      ContinuousLinearMap.id ℝ X).comp (S sn)‖) (𝓝[<] t) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      ((S.tendsto_sub_id_comp_of_isCompactOperator hcs).comp hsub)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let C : ℝ := M * Real.exp (max ω 0 * (t - s))
  refine squeeze_zero' (g := fun u : ℝ ↦ C *
      ‖(S.realOperator (t - u) - ContinuousLinearMap.id ℝ X).comp (S sn)‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hnorm_zero.const_mul C)
  filter_upwards [Ioo_mem_nhdsLT (by linarith : t - δ < t)] with u ⟨hu_low, hu_lt⟩
  have hus : 0 ≤ u - s := by have : δ = (t - t₀) / 3 := rfl; linarith
  have htu : 0 ≤ t - u := (sub_pos.mpr hu_lt).le
  have hu_eq : S.realOperator u = (S.realOperator (u - s)).comp (S sn) := by
    rw [← S.realOperator_coe sn, hsn_coe, ← S.realOperator_add (u - s) s hus hs0, sub_add_cancel]
  have ht_eq : S.realOperator t =
      (S.realOperator (u - s)).comp ((S.realOperator (t - u)).comp (S sn)) := by
    rw [← S.realOperator_coe sn, hsn_coe, ← S.realOperator_add (t - u) s htu hs0,
      ← S.realOperator_add (u - s) (t - u + s) hus (add_nonneg htu hs0)]
    congr 1; ring
  have h_ident : S.realOperator u - S.realOperator t =
      -(S.realOperator (u - s)).comp
        ((S.realOperator (t - u) - ContinuousLinearMap.id ℝ X).comp (S sn)) := by
    rw [hu_eq, ht_eq, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_sub, neg_sub]
  rw [h_ident, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right
      (hb.norm_le_mul_exp_max_zero_mul_of_le hus (by linarith)) (norm_nonneg _))

/-- On a Banach space `X`, if `S t₀` is compact, then `S` is norm-continuous after `t₀`. -/
theorem isNormContinuousAfter_of_isCompactOperator [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {t₀ : ℝ≥0} (hc : IsCompactOperator (S t₀ : X → X)) :
    S.IsNormContinuousAfter t₀ :=
  fun _ ht ↦ S.continuousAt_realOperator_of_isCompactOperator hc ht

/-- On a Banach space `X`, every semigroup compact after `t₀` is norm-continuous after `t₀`. -/
theorem IsCompactAfter.isNormContinuousAfter [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    {t₀ : ℝ≥0} (h : S.IsCompactAfter t₀) : S.IsNormContinuousAfter t₀ := by
  intro t ht
  let mid : ℝ := ((t₀ : ℝ) + t) / 2
  have hmid0 : 0 ≤ mid := by
    have ht₀0 : (0 : ℝ) ≤ t₀ := t₀.coe_nonneg
    change 0 ≤ ((t₀ : ℝ) + t) / 2; linarith
  let sm : ℝ≥0 := mid.toNNReal
  have hsm_coe : (sm : ℝ) = mid := Real.coe_toNNReal mid hmid0
  have hmid_eq : mid = ((t₀ : ℝ) + t) / 2 := rfl
  have hc : IsCompactOperator (S sm : X → X) := by
    simpa only [S.realOperator_coe] using h sm (by linarith [hsm_coe, hmid_eq])
  exact S.continuousAt_realOperator_of_isCompactOperator hc (by linarith [hsm_coe, hmid_eq])

/-- On a Banach space `X`, every eventually compact semigroup is eventually norm-continuous. -/
theorem IsEventuallyCompact.isEventuallyNormContinuous [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (h : S.IsEventuallyCompact) :
    S.IsEventuallyNormContinuous :=
  let ⟨t₀, ht₀⟩ := h; ⟨t₀, ht₀.isNormContinuousAfter⟩

/-- On a Banach space `X`, every immediately compact semigroup is immediately norm-continuous. -/
theorem IsImmediatelyCompact.isImmediatelyNormContinuous [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (h : S.IsImmediatelyCompact) :
    S.IsImmediatelyNormContinuous := IsCompactAfter.isNormContinuousAfter h

/-- Every bounded-generator semigroup `ofBounded A` is immediately norm-continuous. -/
theorem ofBounded_isImmediatelyNormContinuous [CompleteSpace X] (A : X →L[ℝ] X) :
    (ofBounded A).IsImmediatelyNormContinuous :=
  IsImmediatelyNormContinuous.of_continuous (ofBounded_continuous A)

/-- The identity semigroup `StronglyContinuousSemigroup.id X` is immediately norm-continuous. -/
theorem id_isImmediatelyNormContinuous :
    (StronglyContinuousSemigroup.id X).IsImmediatelyNormContinuous :=
  IsImmediatelyNormContinuous.of_continuous (by simpa only [id_apply] using continuous_const)

private theorem isNormContinuousAfter_expShift_of {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0}
    (h : S.IsNormContinuousAfter t₀) (lam : ℝ) : (S.expShift lam).IsNormContinuousAfter t₀ := by
  intro t ht
  have hexp : ContinuousAt (fun u : ℝ ↦ Real.exp (-(lam * u))) t := by fun_prop
  refine (hexp.smul (h t ht)).congr ?_
  filter_upwards [Ioi_mem_nhds (t₀.coe_nonneg.trans_lt ht)] with u (hu : 0 < u)
  exact (S.expShift_realOperator_of_nonneg lam u hu.le).symm

/-- Invariance of `IsNormContinuousAfter` under exponential shifting `S.expShift lam`. -/
theorem isNormContinuousAfter_expShift_iff (S : StronglyContinuousSemigroup X) (lam : ℝ)
    (t₀ : ℝ≥0) : (S.expShift lam).IsNormContinuousAfter t₀ ↔ S.IsNormContinuousAfter t₀ :=
  ⟨fun h ↦ by simpa using isNormContinuousAfter_expShift_of h (-lam),
    fun h ↦ isNormContinuousAfter_expShift_of h lam⟩

/-- Invariance of `IsEventuallyNormContinuous` under exponential shifting `S.expShift lam`. -/
theorem isEventuallyNormContinuous_expShift_iff (S : StronglyContinuousSemigroup X) (lam : ℝ) :
    (S.expShift lam).IsEventuallyNormContinuous ↔ S.IsEventuallyNormContinuous := by
  simp only [isEventuallyNormContinuous_iff, isNormContinuousAfter_expShift_iff]

/-- Invariance of `IsImmediatelyNormContinuous` under exponential shifting `S.expShift lam`. -/
theorem isImmediatelyNormContinuous_expShift_iff (S : StronglyContinuousSemigroup X) (lam : ℝ) :
    (S.expShift lam).IsImmediatelyNormContinuous ↔ S.IsImmediatelyNormContinuous :=
  S.isNormContinuousAfter_expShift_iff lam 0

private theorem isCompactAfter_expShift_of {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0}
    (h : S.IsCompactAfter t₀) (lam : ℝ) : (S.expShift lam).IsCompactAfter t₀ := by
  intro t ht
  rw [S.expShift_realOperator_of_nonneg lam t (t₀.coe_nonneg.trans_lt ht).le]
  exact (h t ht).smul _

/-- Invariance of `IsCompactAfter` under exponential shifting `S.expShift lam`. -/
theorem isCompactAfter_expShift_iff (S : StronglyContinuousSemigroup X) (lam : ℝ) (t₀ : ℝ≥0) :
    (S.expShift lam).IsCompactAfter t₀ ↔ S.IsCompactAfter t₀ :=
  ⟨fun h ↦ by simpa using isCompactAfter_expShift_of h (-lam),
    fun h ↦ isCompactAfter_expShift_of h lam⟩

/-- Invariance of `IsEventuallyCompact` under exponential shifting `S.expShift lam`. -/
theorem isEventuallyCompact_expShift_iff (S : StronglyContinuousSemigroup X) (lam : ℝ) :
    (S.expShift lam).IsEventuallyCompact ↔ S.IsEventuallyCompact := by
  simp only [isEventuallyCompact_iff, isCompactAfter_expShift_iff]

/-- Invariance of `IsImmediatelyCompact` under exponential shifting `S.expShift lam`. -/
theorem isImmediatelyCompact_expShift_iff (S : StronglyContinuousSemigroup X) (lam : ℝ) :
    (S.expShift lam).IsImmediatelyCompact ↔ S.IsImmediatelyCompact :=
  S.isCompactAfter_expShift_iff lam 0

private theorem similar_symm_eq_self (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).similar e.symm = S := by
  ext t x; simp only [similar_apply_apply, e.symm_symm, e.symm_apply_apply]

private theorem isNormContinuousAfter_similar_of {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0}
    (h : S.IsNormContinuousAfter t₀) (e : X ≃L[ℝ] Y) :
    (S.similar e).IsNormContinuousAfter t₀ := by
  intro t ht
  have heq : (S.similar e).realOperator = fun u ↦ e.conjContinuousAlgEquiv (S.realOperator u) := by
    ext u y; exact S.similar_realOperator_apply e u y
  rw [heq]
  exact e.conjContinuousAlgEquiv.continuous.continuousAt.comp (h t ht)

/-- Invariance of `IsNormContinuousAfter` under conjugation by `e : X ≃L[ℝ] Y`. -/
theorem isNormContinuousAfter_similar_iff (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y)
    (t₀ : ℝ≥0) : (S.similar e).IsNormContinuousAfter t₀ ↔ S.IsNormContinuousAfter t₀ :=
  ⟨fun h ↦ S.similar_symm_eq_self e ▸ isNormContinuousAfter_similar_of h e.symm,
    fun h ↦ isNormContinuousAfter_similar_of h e⟩

/-- Invariance of `IsEventuallyNormContinuous` under conjugation by `e : X ≃L[ℝ] Y`. -/
theorem isEventuallyNormContinuous_similar_iff (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).IsEventuallyNormContinuous ↔ S.IsEventuallyNormContinuous := by
  simp only [isEventuallyNormContinuous_iff, isNormContinuousAfter_similar_iff]

/-- Invariance of `IsImmediatelyNormContinuous` under conjugation by `e : X ≃L[ℝ] Y`. -/
theorem isImmediatelyNormContinuous_similar_iff (S : StronglyContinuousSemigroup X)
    (e : X ≃L[ℝ] Y) : (S.similar e).IsImmediatelyNormContinuous ↔ S.IsImmediatelyNormContinuous :=
  S.isNormContinuousAfter_similar_iff e 0

private theorem isCompactAfter_similar_of {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0}
    (h : S.IsCompactAfter t₀) (e : X ≃L[ℝ] Y) : (S.similar e).IsCompactAfter t₀ := by
  intro t ht
  have heq : ((S.similar e).realOperator t : Y → Y) =
      (e.toContinuousLinearMap ∘ (S.realOperator t : X → X)) ∘ e.symm.toContinuousLinearMap := by
    ext y; exact S.similar_realOperator_apply e t y
  rw [heq]
  exact ((h t ht).clm_comp e.toContinuousLinearMap).comp_clm e.symm.toContinuousLinearMap

/-- Invariance of `IsCompactAfter` under conjugation by `e : X ≃L[ℝ] Y`. -/
theorem isCompactAfter_similar_iff (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y)
    (t₀ : ℝ≥0) : (S.similar e).IsCompactAfter t₀ ↔ S.IsCompactAfter t₀ :=
  ⟨fun h ↦ S.similar_symm_eq_self e ▸ isCompactAfter_similar_of h e.symm,
    fun h ↦ isCompactAfter_similar_of h e⟩

/-- Invariance of `IsEventuallyCompact` under conjugation by `e : X ≃L[ℝ] Y`. -/
theorem isEventuallyCompact_similar_iff (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).IsEventuallyCompact ↔ S.IsEventuallyCompact := by
  simp only [isEventuallyCompact_iff, isCompactAfter_similar_iff]

/-- Invariance of `IsImmediatelyCompact` under conjugation by `e : X ≃L[ℝ] Y`. -/
theorem isImmediatelyCompact_similar_iff (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).IsImmediatelyCompact ↔ S.IsImmediatelyCompact :=
  S.isCompactAfter_similar_iff e 0

private theorem hasCompactResolvent_generator_expShift_of {S : StronglyContinuousSemigroup X}
    (h : S.generator.HasCompactResolvent) (lam : ℝ) :
    (S.expShift lam).generator.HasCompactResolvent := by
  rw [S.generator_expShift lam, LinearPMap.hasCompactResolvent_def]
  obtain ⟨mu, hmu, hc⟩ := LinearPMap.hasCompactResolvent_def.mp h
  have hadd : (mu - lam) + lam ∈ S.generator.continuousResolventSet := by rwa [sub_add_cancel]
  refine ⟨mu - lam, TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff.mpr hadd, ?_⟩
  rw [TauCeti.LinearPMap.resolvent_subScalar hadd]
  simpa only [sub_add_cancel] using hc

/-- Exponential shifting preserves compactness of the generator resolvent. -/
theorem hasCompactResolvent_generator_expShift_iff (S : StronglyContinuousSemigroup X) (lam : ℝ) :
    (S.expShift lam).generator.HasCompactResolvent ↔ S.generator.HasCompactResolvent :=
  ⟨fun h ↦ by simpa using hasCompactResolvent_generator_expShift_of h (-lam),
    fun h ↦ hasCompactResolvent_generator_expShift_of h lam⟩

private theorem isResolventAt_generator_similar (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y)
    {lam : ℝ} {R : X →L[ℝ] X} (hR : S.generator.IsResolventAt lam R) :
    (S.similar e).generator.IsResolventAt lam
      ((e.toContinuousLinearMap.comp R).comp e.symm.toContinuousLinearMap) where
  mem_domain y := by
    simpa only [(S.similar e).generator_domain, S.mem_similar_domain_iff,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply,
      ← S.generator_domain] using hR.mem_domain (e.symm y)
  smul_sub_apply y := by
    have hy : ((e.toContinuousLinearMap.comp R).comp e.symm.toContinuousLinearMap) y ∈
        (S.similar e).domain := by
      simpa only [S.mem_similar_domain_iff, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, ← S.generator_domain] using
        hR.mem_domain (e.symm y)
    rw [S.similar_generator_apply e hy]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hsub : (⟨e.symm (e (R (e.symm y))),
        by rw [S.generator_domain]; exact (S.mem_similar_domain_iff e _).mp hy⟩ :
          S.generator.domain) = ⟨R (e.symm y), hR.mem_domain (e.symm y)⟩ :=
      Subtype.ext (e.symm_apply_apply _)
    rw [hsub, ← e.map_smul, ← e.map_sub, hR.smul_sub_apply (e.symm y), e.apply_symm_apply]
  apply_smul_sub := by
    rintro ⟨yv, hyv⟩
    have hy0 : yv ∈ (S.similar e).domain := (S.similar e).generator_domain ▸ hyv
    have hx : e.symm yv ∈ S.generator.domain :=
      S.generator_domain ▸ (S.mem_similar_domain_iff e _).mp hy0
    have hgen : (S.similar e).generator ⟨yv, hyv⟩ = e (S.generator ⟨e.symm yv, hx⟩) :=
      S.similar_generator_apply e hy0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hgen, e.symm.map_sub, e.symm.map_smul, e.symm_apply_apply,
      hR.apply_smul_sub ⟨e.symm yv, hx⟩, e.apply_symm_apply]

private theorem hasCompactResolvent_generator_similar_of {S : StronglyContinuousSemigroup X}
    (h : S.generator.HasCompactResolvent) (e : X ≃L[ℝ] Y) :
    (S.similar e).generator.HasCompactResolvent := by
  obtain ⟨lam, hlam, hc⟩ := LinearPMap.hasCompactResolvent_def.mp h
  have hRe := S.isResolventAt_generator_similar e (LinearPMap.isResolventAt_resolvent hlam)
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    hRe.mem_continuousResolventSet ?_
  rw [LinearPMap.resolvent_eq_of_isResolventAt hRe]
  exact (hc.clm_comp e.toContinuousLinearMap).comp_clm e.symm.toContinuousLinearMap

/-- Topological linear similarity preserves compactness of the generator resolvent. -/
@[simp]
theorem hasCompactResolvent_generator_similar_iff (S : StronglyContinuousSemigroup X)
    (e : X ≃L[ℝ] Y) :
    (S.similar e).generator.HasCompactResolvent ↔ S.generator.HasCompactResolvent :=
  ⟨fun h ↦ S.similar_symm_eq_self e ▸ hasCompactResolvent_generator_similar_of h e.symm,
    fun h ↦ hasCompactResolvent_generator_similar_of h e⟩

end PersistenceAndInvariance

/-! ### 3. Pazy's Characterization of Immediately Compact Semigroups -/

section PazyCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem integral_mem_closed_submodule {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (W : Submodule ℝ E) (hW : IsClosed (W : Set E)) {f : α → E}
    (hf_int : Integrable f μ) (hf_mem : ∀ᵐ a ∂μ, f a ∈ W) :
    ∫ a, f a ∂μ ∈ W := by
  by_contra hnot
  obtain ⟨φ, u, hφW, huφ⟩ := geometric_hahn_banach_closed_point W.convex hW hnot
  have hu_pos : 0 < u := by simpa only [ContinuousLinearMap.map_zero] using hφW 0 W.zero_mem
  have hφ_zero : ∀ w ∈ W, φ w = 0 := fun w hw ↦ by
    apply le_antisymm
    · by_contra hw_pos; push Not at hw_pos
      have hc := hφW (((u + 1) / φ w) • w) (W.smul_mem _ hw)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw_pos.ne'] at hc; linarith
    · by_contra hw_neg; push Not at hw_neg
      have hnw : 0 < φ (-w) := by rw [map_neg]; linarith
      have hc := hφW (((u + 1) / φ (-w)) • (-w)) (W.smul_mem _ (W.neg_mem hw))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hnw.ne'] at hc; linarith
  have hφ_int : φ (∫ a, f a ∂μ) = 0 := by
    rw [← φ.integral_comp_comm hf_int]
    exact integral_eq_zero_of_ae (hf_mem.mono fun a ha ↦ hφ_zero (f a) ha)
  linarith

private theorem tendsto_average_intervalIntegral_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} (hF : ContinuousOn F (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ u in t..t + h, F u) (𝓝[>] 0) (𝓝 (F t)) := by
  have hcontAt : ContinuousAt F t := hF.continuousAt (Ioi_mem_nhds ht)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hcontAt (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (half_pos ht))] with h ⟨hh0, hhδ⟩
  have hh_lt_δ : h < δ := hhδ.trans_le (min_le_left _ _)
  have hint : IntervalIntegrable F volume t (t + h) := by
    refine (hF.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact fun u hu ↦ ht.trans_le hu.1
  have hsub : h⁻¹ • (∫ u in t..t + h, F u) - F t =
      h⁻¹ • ∫ u in t..t + h, (F u - F t) := by
    rw [intervalIntegral.integral_sub hint (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_sub, smul_smul, add_sub_cancel_left,
      inv_mul_cancel₀ hh0.ne', one_smul]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh0]
  have hnorm : ∀ u ∈ Set.uIoc t (t + h), ‖F u - F t‖ ≤ ε / 2 := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hdist : dist u t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2]
    exact (dist_eq_norm (F u) (F t) ▸ hsmall hdist).le
  calc h⁻¹ * ‖∫ u in t..t + h, (F u - F t)‖
      ≤ h⁻¹ * ((ε / 2) * |t + h - t|) := by
        gcongr; exact intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    _ = ε / 2 := by rw [add_sub_cancel_left, abs_of_pos hh0]; field_simp
    _ < ε := half_lt_self hε

omit [CompleteSpace X] in
/-- For an immediately norm-continuous semigroup `S` with growth bound `(ω, M)` and spectral
parameter `lambda > ω`, the operator-valued Laplace integrand
`t ↦ exp(-(lambda * t)) • S.realOperator t` is Bochner integrable on `(0, ∞)` in `X →L[ℝ] X`. -/
theorem IsImmediatelyNormContinuous.integrableOn_resolvent_clm {S : StronglyContinuousSemigroup X}
    (hcont : S.IsImmediatelyNormContinuous) {ω M : ℝ} (hb : S.HasGrowthBound ω M) {lambda : ℝ}
    (hlam : ω < lambda) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lambda * t)) • S.realOperator t) (Set.Ioi 0) := by
  have hpos : 0 < lambda - ω := sub_pos.mpr hlam
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-(lambda * t)) • S.realOperator t)
      (volume.restrict (Set.Ioi 0)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(lambda * t))).continuousOn.smul
      hcont.continuousOn_Ioi).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hpos).integrable.const_mul M) hmeas ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(lambda * t)) * ‖S.realOperator t‖
      ≤ Real.exp (-(lambda * t)) * (M * Real.exp (ω * t)) :=
        mul_le_mul_of_nonneg_left (hb.bound t ht.le) (Real.exp_nonneg _)
    _ = M * Real.exp (-(lambda - ω) * t) := by
        rw [show -(lambda - ω) * t = -(lambda * t) + ω * t by ring, Real.exp_add]; ring

/-- **Operator-valued Bochner Laplace integral representation of the resolvent**: when `S` is
immediately norm-continuous with growth bound `(ω, M)` and `lambda > ω`, `R(lambda, A)` equals the
`X →L[ℝ] X`-valued Bochner integral `∫ t in Set.Ioi 0, exp(-(lambda * t)) • S.realOperator t`. -/
theorem IsImmediatelyNormContinuous.generator_resolvent_eq_integral
    {S : StronglyContinuousSemigroup X} (hcont : S.IsImmediatelyNormContinuous) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {lambda : ℝ} (hlam : ω < lambda) :
    LinearPMap.resolvent S.generator lambda =
      ∫ t in Set.Ioi 0, Real.exp (-(lambda * t)) • S.realOperator t := by
  ext x
  rw [S.generator_resolvent_eq hb hlam, S.resolvent_apply hb lambda hlam x,
    ContinuousLinearMap.integral_apply (hcont.integrableOn_resolvent_clm hb hlam).integrable x]
  rfl

/-- On a Banach space `X`, the infinitesimal generator of any immediately compact semigroup has
compact resolvent (`LinearPMap.HasCompactResolvent`). -/
theorem IsImmediatelyCompact.hasCompactResolvent_generator {S : StronglyContinuousSemigroup X}
    (hcomp : S.IsImmediatelyCompact) : S.generator.HasCompactResolvent := by
  have hcont : S.IsImmediatelyNormContinuous := hcomp.isImmediatelyNormContinuous
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hlam : ω < ω + 1 := lt_add_one ω
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (S.mem_continuousResolventSet_generator hb hlam) ?_
  rw [hcont.generator_resolvent_eq_integral hb hlam]
  change (∫ t in Set.Ioi 0, Real.exp (-((ω + 1) * t)) • S.realOperator t) ∈
    compactOperator (RingHom.id ℝ) X X
  refine integral_mem_closed_submodule _ isClosed_setOfPred_isCompactOperator
    (hcont.integrableOn_resolvent_clm hb hlam).integrable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
    (isImmediatelyCompact_iff_forall_pos.mp hcomp t ht).smul _

/-- **Compactness of local operator-valued orbit integrals**: if `S` is immediately norm-continuous
and its generator has compact resolvent, then for all `0 < a ≤ b`, the Bochner interval integral
`∫ u in a..b, S.realOperator u : X →L[ℝ] X` is a compact operator on `X`. -/
theorem isCompactOperator_intervalIntegral_realOperator (S : StronglyContinuousSemigroup X)
    (hcont : S.IsImmediatelyNormContinuous) (hres : S.generator.HasCompactResolvent)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsCompactOperator (((∫ u in a..b, S.realOperator u) : X →L[ℝ] X) : X → X) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let lambda : ℝ := ω + 1
  have hlam : ω < lambda := lt_add_one ω
  have hR_comp : IsCompactOperator (LinearPMap.resolvent S.generator lambda : X → X) :=
    hres.isCompactOperator_resolvent (S.mem_continuousResolventSet_generator hb hlam)
  let K : X →L[ℝ] X := ∫ u in a..b, S.realOperator u
  have hint_ab : IntervalIntegrable S.realOperator volume a b := by
    refine (hcont.continuousOn_Ioi.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact fun u hu ↦ ha.trans_le hu.1
  have hK_eq : K = (LinearPMap.resolvent S.generator lambda).comp
      (lambda • K - (S.realOperator b - S.realOperator a)) := by
    ext x
    have hKx : K x = (∫ u in Set.Ioc 0 b, S.realOperator u x) -
        (∫ u in Set.Ioc 0 a, S.realOperator u x) := by
      have happly : K x = ∫ u in a..b, S.realOperator u x :=
        ContinuousLinearMap.intervalIntegral_apply hint_ab x
      have hint0a : IntervalIntegrable (fun u ↦ S.realOperator u x) volume 0 a :=
        (S.continuous_realOperator_apply x).intervalIntegrable 0 a
      have hintabx : IntervalIntegrable (fun u ↦ S.realOperator u x) volume a b :=
        (S.continuous_realOperator_apply x).intervalIntegrable a b
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0a hintabx
      rw [happly, eq_sub_of_add_eq' hsplit,
        intervalIntegral.integral_of_le (ha.le.trans hab), intervalIntegral.integral_of_le ha.le]
    let wb : S.generator.domain := ⟨∫ u in Set.Ioc 0 b, S.realOperator u x,
      by rw [S.generator_domain]; exact S.integral_orbit_mem_domain x b⟩
    let wa : S.generator.domain := ⟨∫ u in Set.Ioc 0 a, S.realOperator u x,
      by rw [S.generator_domain]; exact S.integral_orbit_mem_domain x a⟩
    let w : S.generator.domain := wb - wa
    have hw_val : (w : X) = K x := hKx.symm
    have hAw : S.generator w = (S.realOperator b - S.realOperator a) x := by
      rw [S.generator.map_sub, S.generator_integral_orbit x b, S.generator_integral_orbit x a,
        sub_apply]; abel
    have hleft := (LinearPMap.isResolventAt_resolvent
      (S.mem_continuousResolventSet_generator hb hlam)).apply_smul_sub w
    rw [hw_val, hAw] at hleft
    simpa only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply] using hleft.symm
  change IsCompactOperator (K : X → X)
  rw [hK_eq, ContinuousLinearMap.coe_comp]
  exact hR_comp.comp_clm _

/-- **Converse Pazy direction**: on a Banach space `X`, if `S` is immediately norm-continuous and
its generator has compact resolvent, then `S` is immediately compact. -/
theorem isImmediatelyCompact_of_hasCompactResolvent
    {S : StronglyContinuousSemigroup X} (hcont : S.IsImmediatelyNormContinuous)
    (hres : S.generator.HasCompactResolvent) : S.IsImmediatelyCompact := by
  rw [isImmediatelyCompact_iff_forall_pos]
  intro t ht
  refine isCompactOperator_of_tendsto
    (tendsto_average_intervalIntegral_of_continuousOn hcont.continuousOn_Ioi ht) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact (S.isCompactOperator_intervalIntegral_realOperator hcont hres ht (by linarith)).smul h⁻¹

/-- **Pazy's characterization of immediately compact semigroups (`List.TFAE` form)**: on a real
Banach space `X`, the following three conditions on a strongly continuous semigroup `S` with
generator `A = S.generator` are equivalent:
1. `S.IsImmediatelyCompact` (`S(t)` is compact for every `t > 0`);
2. `S.IsImmediatelyNormContinuous ∧ A.HasCompactResolvent`;
3. `S.IsImmediatelyNormContinuous ∧ ∀ λ ∈ A.continuousResolventSet,
   IsCompactOperator (A.resolvent λ)`. -/
theorem isImmediatelyCompact_tfae (S : StronglyContinuousSemigroup X) :
    List.TFAE
      [S.IsImmediatelyCompact,
       S.IsImmediatelyNormContinuous ∧ S.generator.HasCompactResolvent,
       S.IsImmediatelyNormContinuous ∧
         ∀ lam ∈ S.generator.continuousResolventSet,
           IsCompactOperator (LinearPMap.resolvent S.generator lam : X → X)] := by
  tfae_have 1 → 2 := fun h ↦ ⟨h.isImmediatelyNormContinuous, h.hasCompactResolvent_generator⟩
  tfae_have 2 → 3 := fun ⟨hcont, hres⟩ ↦
    ⟨hcont, fun _ hlam ↦ hres.isCompactOperator_resolvent hlam⟩
  tfae_have 3 → 1 := by
    rintro ⟨hcont, hforall⟩
    obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    have hlam : ω + 1 ∈ S.generator.continuousResolventSet :=
      S.mem_continuousResolventSet_generator hb (lt_add_one ω)
    exact isImmediatelyCompact_of_hasCompactResolvent hcont
      (LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hlam (hforall (ω + 1) hlam))
  tfae_finish

/-- **Pazy's characterization of immediately compact semigroups**: `S` is immediately compact iff
`S` is immediately norm-continuous and `S.generator` has compact resolvent. -/
theorem isImmediatelyCompact_iff (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyCompact ↔ S.IsImmediatelyNormContinuous ∧ S.generator.HasCompactResolvent :=
  (S.isImmediatelyCompact_tfae).out 1 2

/-- **Universal-resolvent form of Pazy's theorem**: `S` is immediately compact iff `S` is
immediately norm-continuous and `R(λ, A)` is compact at every
`λ ∈ S.generator.continuousResolventSet`. -/
theorem isImmediatelyCompact_iff_forall_resolventSet (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyCompact ↔ S.IsImmediatelyNormContinuous ∧
      ∀ lam ∈ S.generator.continuousResolventSet,
        IsCompactOperator (LinearPMap.resolvent S.generator lam : X → X) :=
  (S.isImmediatelyCompact_tfae).out 1 3

end PazyCharacterization

end StronglyContinuousSemigroup

/-! ### 4. Infinite-Dimensional `ℓ²(ℕ)` Separation Witnesses -/

section LpWitnesses

/-- For any finite exponent `1 ≤ p < ∞` and any nonnegative multiplier `m : ι → ℝ≥0` tending to
`+∞` along the cofinite filter, the diagonal multiplication contraction semigroup
`ContractionSemigroup.ofLpMultiplication hp m` on `ℓᵖ(ι, ℝ)` is **immediately compact**. -/
theorem ContractionSemigroup.ofLpMultiplication_isImmediatelyCompact_of_cofinite
    {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {m : ι → ℝ≥0}
    (hm : Tendsto (fun i : ι ↦ (m i : ℝ)) cofinite atTop) :
    (ContractionSemigroup.ofLpMultiplication hp
      m).toStronglyContinuousSemigroup.IsImmediatelyCompact := by
  rw [StronglyContinuousSemigroup.isImmediatelyCompact_iff_nnreal]
  intro t ht
  have hd_mem : Memℓp (fun i : ι ↦ Real.exp (-((t : ℝ) * (m i : ℝ)))) ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    change ‖Real.exp (-((t : ℝ) * (m i : ℝ)))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg t.coe_nonneg (m i).coe_nonneg))
  let d : ℓ^∞(ι, ℝ) := ⟨fun i : ι ↦ Real.exp (-((t : ℝ) * (m i : ℝ))), hd_mem⟩
  have heq : (ContractionSemigroup.ofLpMultiplication hp m).toStronglyContinuousSemigroup t =
      lp.diagonalCLM (p := p) d := by
    ext x i
    rw [ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ContractionSemigroup.ofLpMultiplication_apply_apply_apply, lp.diagonalCLM_apply]
    rfl
  rw [heq]
  refine lp.isCompactOperator_diagonalCLM d ?_
  rw [show (fun i : ι ↦ ‖d i‖) = fun i : ι ↦ Real.exp (-((t : ℝ) * (m i : ℝ))) from
    funext fun _ ↦ Real.norm_of_nonneg (Real.exp_nonneg _)]
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hm.const_mul_atTop (by exact_mod_cast ht : (0 : ℝ) < t))

/-- On `ℓᵖ(ℕ, ℝ)` (`p ≠ ∞`), `ofLpMultiplication` for `m n = n + 1` is immediately compact. -/
theorem ContractionSemigroup.ofLpMultiplication_nat_isImmediatelyCompact
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (ContractionSemigroup.ofLpMultiplication hp
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup.IsImmediatelyCompact := by
  apply ContractionSemigroup.ofLpMultiplication_isImmediatelyCompact_of_cofinite hp
  rw [Nat.cofinite_eq_atTop]
  simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))

/-- On `ℓᵖ(ℕ, ℝ)` (`p ≠ ∞`), `ofLpMultiplication` for `m n = n + 1` is immediately
norm-continuous. -/
theorem ContractionSemigroup.ofLpMultiplication_nat_isImmediatelyNormContinuous
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (ContractionSemigroup.ofLpMultiplication hp
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup.IsImmediatelyNormContinuous :=
  (ContractionSemigroup.ofLpMultiplication_nat_isImmediatelyCompact hp).isImmediatelyNormContinuous

/-- On `ℓᵖ(ℕ, ℝ)` (`p ≠ ∞`), the generator of `ofLpMultiplication` (`m n = n + 1`) has compact
resolvent. -/
theorem ContractionSemigroup.ofLpMultiplication_nat_hasCompactResolvent_generator
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (ContractionSemigroup.ofLpMultiplication hp
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup.generator.HasCompactResolvent :=
  (ContractionSemigroup.ofLpMultiplication_nat_isImmediatelyCompact
    hp).hasCompactResolvent_generator

private theorem not_finiteDimensional_lp_nat (p : ℝ≥0∞) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) p) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := p)).finite

/-- On `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`, the identity semigroup is **not** eventually compact. -/
theorem StronglyContinuousSemigroup.not_id_lp_two_nat_isEventuallyCompact :
    ¬ (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)).IsEventuallyCompact := by
  rw [StronglyContinuousSemigroup.isEventuallyCompact_iff_exists_isCompactOperator]
  rintro ⟨t₀, hc⟩; rw [StronglyContinuousSemigroup.id_apply] at hc
  exact not_finiteDimensional_lp_nat 2
    ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mp hc)

/-- **Infinite-dimensional `ℓ²(ℕ)` separation witness (a)**: the diagonal heat semigroup
`m n = n + 1` on `ℓ²(ℕ)` is immediately compact (hence immediately norm-continuous with compact
resolvent), yet not operator-norm continuous at `t = 0`. -/
theorem exists_isImmediatelyCompact_and_not_continuousAt_zero_lp_two :
    let S := (ContractionSemigroup.ofLpMultiplication (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup
    S.IsImmediatelyCompact ∧
      S.IsImmediatelyNormContinuous ∧
      S.generator.HasCompactResolvent ∧
      ¬ ContinuousAt (fun t : ℝ≥0 ↦ S t) 0 :=
  ⟨ContractionSemigroup.ofLpMultiplication_nat_isImmediatelyCompact (by norm_num),
    ContractionSemigroup.ofLpMultiplication_nat_isImmediatelyNormContinuous (by norm_num),
    ContractionSemigroup.ofLpMultiplication_nat_hasCompactResolvent_generator (by norm_num),
    ContractionSemigroup.ofLpMultiplication_nat_not_continuousAt_zero (p := 2) (by norm_num)⟩

/-- **Infinite-dimensional `ℓ²(ℕ)` separation witness (b)**: `StronglyContinuousSemigroup.id` on
`ℓ²(ℕ)` is uniformly continuous on `[0, ∞)` yet neither eventually compact nor of compact
resolvent. -/
theorem exists_continuous_and_not_isEventuallyCompact_lp_two :
    let S := StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)
    Continuous (fun t : ℝ≥0 ↦ S t) ∧
      S.IsImmediatelyNormContinuous ∧
      ¬ S.IsEventuallyCompact ∧
      ¬ S.generator.HasCompactResolvent := by
  let S := StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)
  have hcont : Continuous (fun t : ℝ≥0 ↦ S t) := by
    simpa only [S, StronglyContinuousSemigroup.id_apply] using continuous_const
  have himm : S.IsImmediatelyNormContinuous := .of_continuous hcont
  have hnot_ec : ¬ S.IsEventuallyCompact :=
    StronglyContinuousSemigroup.not_id_lp_two_nat_isEventuallyCompact
  exact ⟨hcont, himm, hnot_ec,
    fun hres ↦ hnot_ec ((S.isImmediatelyCompact_iff.mpr ⟨himm, hres⟩).isEventuallyCompact)⟩

end LpWitnesses

end TauCeti.Semigroups

end
