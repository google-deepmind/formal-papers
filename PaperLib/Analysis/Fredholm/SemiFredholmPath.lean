module

public import PaperLib.Analysis.Fredholm.SemiFredholm
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Peetre Semi-Fredholm Criteria, Path Index Continuation, and Compact Operator Integrals

This module establishes three foundational functional-analytic tools for homotopy and continuity
arguments in Fredholm theory, built on `PaperLib.Analysis.Fredholm.SemiFredholm`,
`TauCeti.Analysis.Normed.Operator.Compact.Estimate`, and `Mathlib.MeasureTheory.Integral`:

1. **Peetre compact-error upper semi-Fredholm criteria**: an a priori estimate
   $\|x\| \le C \|T x\| + \|K x\|$ (or a two-term estimate with two compact error operators),
   even when verified only on a dense subset of the domain, places $T$ in $\Phi_+(E, F)$ without
   requiring completeness of the codomain.
2. **Continuous-family and path stability of `extendedIndex` and Fredholm upgrade**: along any
   continuous family of upper semi-Fredholm, closed-finite-cokernel, or lower semi-Fredholm
   operators, `extendedIndex` is locally constant, hence constant on preconnected parameter sets
   and paths. In particular, if a preconnected family or path in $\Phi_+$ (respectively
   $\widetilde{\Phi}_-$ or $\Phi_-$) contains a single Fredholm operator (such as the identity or
   an invertible operator), every operator in the family is Fredholm with the same integer index.
3. **Compactness of Bochner and interval integrals of compact operators**: because the compact
   operators form a closed subspace in operator norm, the Bochner integral and interval integral
   of a family of compact operators into a Banach space are compact.

## Main declarations

- `ContinuousLinearMap.isUpperSemiFredholm_of_compact_estimate`,
  `ContinuousLinearMap.isUpperSemiFredholm_of_compact_estimate_dense`,
  `ContinuousLinearMap.isUpperSemiFredholm_of_two_compact_estimates`,
  `ContinuousLinearMap.isUpperSemiFredholm_of_two_compact_estimates_dense`
- `ContinuousLinearMap.IsUpperSemiFredholm.isFredholm_and_index_eq_of_extendedIndex_eq`,
  `ContinuousLinearMap.HasClosedFiniteCoker.isFredholm_and_index_eq_of_extendedIndex_eq`,
  `ContinuousLinearMap.IsLowerSemiFredholm.isFredholm_and_index_eq_of_extendedIndex_eq`
- `Continuous.isLocallyConstant_extendedIndex_of_isUpperSemiFredholm`,
  `ContinuousOn.extendedIndex_eq_of_isUpperSemiFredholm_of_isPreconnected`,
  `Path.extendedIndex_eq_of_isUpperSemiFredholm`,
  `ContinuousOn.isFredholm_and_index_eq_of_isUpperSemiFredholm_of_isPreconnected`,
  `Path.isFredholm_and_index_eq_of_isUpperSemiFredholm`,
  `ContinuousOn.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_id`,
  `Path.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_id`,
  `ContinuousOn.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_isInvertible`,
  `Path.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_isInvertible`
- `Continuous.isLocallyConstant_extendedIndex_of_hasClosedFiniteCoker`,
  `ContinuousOn.extendedIndex_eq_of_hasClosedFiniteCoker_of_isPreconnected`,
  `Path.extendedIndex_eq_of_hasClosedFiniteCoker`,
  `ContinuousOn.isFredholm_and_index_eq_of_hasClosedFiniteCoker_of_isPreconnected`,
  `Path.isFredholm_and_index_eq_of_hasClosedFiniteCoker`
- `Continuous.isLocallyConstant_extendedIndex_of_isLowerSemiFredholm`,
  `ContinuousOn.extendedIndex_eq_of_isLowerSemiFredholm_of_isPreconnected`,
  `Path.extendedIndex_eq_of_isLowerSemiFredholm`,
  `ContinuousOn.isFredholm_and_index_eq_of_isLowerSemiFredholm_of_isPreconnected`,
  `Path.isFredholm_and_index_eq_of_isLowerSemiFredholm`
- `MeasureTheory.isCompactOperator_integral`,
  `MeasureTheory.isCompactOperator_intervalIntegral_of_intervalIntegrable`,
  `MeasureTheory.isCompactOperator_intervalIntegral`

## References

* Martin Bauer, Patrick Heslin, Gerard Misiołek, Stephen C. Preston, *Geometric Analysis of the
  Generalized Surface Quasi-Geostrophic Equations*, arXiv:2312.04697 (2023) (source licensed
  under CC BY 4.0).
-/

open Module Submodule Topology Filter MeasureTheory
open scoped ENNReal NNReal InnerProduct

@[expose] public section

/-! ### 1. Peetre Compact-Error Upper Semi-Fredholm Criteria -/

namespace ContinuousLinearMap

section PeetreCriteria

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A continuous linear map `T` with a compact-error estimate `‖x‖ ≤ C * ‖T x‖ + ‖K x‖` on a Banach
space `E` over `ℝ` or `ℂ` is upper semi-Fredholm. No completeness of the codomain `F` or compact
target `G` is required. -/
theorem isUpperSemiFredholm_of_compact_estimate (T : E →L[𝕜] F) {K : E →L[𝕜] G}
    (hK : IsCompactOperator K) {C : ℝ} (hbound : ∀ x, ‖x‖ ≤ C * ‖T x‖ + ‖K x‖) :
    T.IsUpperSemiFredholm := by
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have hker : FiniteDimensional 𝕜 T.ker := T.finiteDimensional_ker_of_compact_estimate hK hbound
  have hcompl : T.ker.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional T.ker
  have hclosed : IsClosed (T.range : Set F) := T.isClosed_range_of_compact_estimate hK hbound
  obtain ⟨M, hMclosed, hMcompl⟩ := hcompl.exists_isClosed_isCompl
  obtain ⟨c, hcpos, hc⟩ :=
    T.exists_pos_mul_norm_le_of_compact_estimate hK hbound hMclosed hMcompl.disjoint
  let A : M →L[𝕜] F := T.comp M.subtypeL
  obtain ⟨D, hD⟩ : ∃ D, AntilipschitzWith D A :=
    antilipschitzWith_iff_exists_mul_le_norm.mpr ⟨c, hcpos, fun m ↦ hc m m.property⟩
  have hrange : Set.range A = Set.range T := by
    ext y
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp
      (hMcompl.codisjoint.eq_top ▸ (Submodule.mem_top : x ∈ ⊤))
    exact ⟨⟨m, hm⟩, by simpa [A, show T k = 0 from hk] using hx⟩
  have hA_emb : IsEmbedding A :=
    ⟨(hD.isUniformInducing A.uniformContinuous).isInducing, hD.injective⟩
  let e : M ≃ₜ Set.range T := hA_emb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let s : Set.range T → E := fun y ↦ (e.symm y : E)
  have hs_cont : Continuous s := continuous_subtypeVal.comp e.symm.continuous
  have hs_right : Set.rangeFactorization T ∘ s = id := funext fun y ↦ Subtype.ext <| by
    change T (e.symm y : E) = (y : F)
    exact congrArg Subtype.val (e.apply_symm_apply y)
  have hstrict : IsStrictMap T := by
    rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization]
    exact IsQuotientMap.of_comp hs_cont (T.continuous.subtype_mk _) (hs_right ▸ IsQuotientMap.id)
  exact ⟨hstrict, hclosed, hker, hcompl⟩

/-- Peetre's upper semi-Fredholm criterion from a compact-error estimate verified on a dense subset
`D` of the Banach space `E`. -/
theorem isUpperSemiFredholm_of_compact_estimate_dense (T : E →L[𝕜] F) {K : E →L[𝕜] G}
    (hK : IsCompactOperator K) {D : Set E} (hD : Dense D) {C : ℝ}
    (hbound : ∀ x ∈ D, ‖x‖ ≤ C * ‖T x‖ + ‖K x‖) :
    T.IsUpperSemiFredholm := by
  have hclosed : IsClosed {x : E | ‖x‖ ≤ C * ‖T x‖ + ‖K x‖} :=
    isClosed_le continuous_norm
      ((continuous_const.mul (continuous_norm.comp T.continuous)).add
        (continuous_norm.comp K.continuous))
  have hall : ∀ x : E, ‖x‖ ≤ C * ‖T x‖ + ‖K x‖ := fun x ↦
    (hD.closure_eq ▸ hclosed.closure_subset_iff.mpr hbound) (Set.mem_univ x)
  exact T.isUpperSemiFredholm_of_compact_estimate hK hall

/-- Peetre's upper semi-Fredholm criterion with two compact error operators `K₁` and `K₂` and
arbitrary real coefficients `C`, `C₁`, `C₂`. -/
theorem isUpperSemiFredholm_of_two_compact_estimates (T : E →L[𝕜] F)
    {G₁ G₂ : Type*} [SeminormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
    [SeminormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]
    {K₁ : E →L[𝕜] G₁} {K₂ : E →L[𝕜] G₂}
    (hK₁ : IsCompactOperator K₁) (hK₂ : IsCompactOperator K₂)
    {C C₁ C₂ : ℝ} (hbound : ∀ x, ‖x‖ ≤ C * ‖T x‖ + C₁ * ‖K₁ x‖ + C₂ * ‖K₂ x‖) :
    T.IsUpperSemiFredholm := by
  let := IsRCLikeNormedField.rclike 𝕜
  let Q₀ : E →L[𝕜] G₁ × G₂ := (inl 𝕜 G₁ G₂).comp K₁ + (inr 𝕜 G₁ G₂).comp K₂
  let M : ℝ := max C₁ 0 + max C₂ 0
  have hM : 0 ≤ M := add_nonneg (le_max_right _ _) (le_max_right _ _)
  let Q : E →L[𝕜] G₁ × G₂ := (M : 𝕜) • Q₀
  have hQ₀ : IsCompactOperator Q₀ := by
    change IsCompactOperator
      (((inl 𝕜 G₁ G₂).comp K₁ : E → G₁ × G₂) + ((inr 𝕜 G₁ G₂).comp K₂ : E → G₁ × G₂))
    exact (hK₁.clm_comp (inl 𝕜 G₁ G₂)).add (hK₂.clm_comp (inr 𝕜 G₁ G₂))
  have hQ : IsCompactOperator Q := by simpa [Q] using hQ₀.smul (M : 𝕜)
  refine T.isUpperSemiFredholm_of_compact_estimate hQ (C := C) fun x ↦ ?_
  have hQ₀x : Q₀ x = (K₁ x, K₂ x) := by ext <;> simp [Q₀]
  have h1 : ‖K₁ x‖ ≤ ‖Q₀ x‖ := hQ₀x ▸ norm_fst_le (K₁ x, K₂ x)
  have h2 : ‖K₂ x‖ ≤ ‖Q₀ x‖ := hQ₀x ▸ norm_snd_le (K₁ x, K₂ x)
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hQx : ‖Q x‖ = M * ‖Q₀ x‖ := by
    simp [Q, norm_smul, abs_of_nonneg hM]
  rw [hQx]
  calc ‖x‖ ≤ C * ‖T x‖ + C₁ * ‖K₁ x‖ + C₂ * ‖K₂ x‖ := hbound x
    _ ≤ C * ‖T x‖ + max C₁ 0 * ‖K₁ x‖ + max C₂ 0 * ‖K₂ x‖ := by
        gcongr <;> exact le_max_left _ _
    _ ≤ C * ‖T x‖ + max C₁ 0 * ‖Q₀ x‖ + max C₂ 0 * ‖Q₀ x‖ := by gcongr
    _ = C * ‖T x‖ + M * ‖Q₀ x‖ := by dsimp [M]; ring

/-- Peetre's upper semi-Fredholm criterion with two compact error operators `K₁` and `K₂`,
verified on a dense subset `D` of the Banach space `E`. -/
theorem isUpperSemiFredholm_of_two_compact_estimates_dense (T : E →L[𝕜] F)
    {G₁ G₂ : Type*} [SeminormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
    [SeminormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]
    {K₁ : E →L[𝕜] G₁} {K₂ : E →L[𝕜] G₂}
    (hK₁ : IsCompactOperator K₁) (hK₂ : IsCompactOperator K₂)
    {D : Set E} (hD : Dense D) {C C₁ C₂ : ℝ}
    (hbound : ∀ x ∈ D, ‖x‖ ≤ C * ‖T x‖ + C₁ * ‖K₁ x‖ + C₂ * ‖K₂ x‖) :
    T.IsUpperSemiFredholm := by
  have hclosed : IsClosed {x : E | ‖x‖ ≤ C * ‖T x‖ + C₁ * ‖K₁ x‖ + C₂ * ‖K₂ x‖} :=
    isClosed_le continuous_norm
      (((continuous_const.mul (continuous_norm.comp T.continuous)).add
        (continuous_const.mul (continuous_norm.comp K₁.continuous))).add
        (continuous_const.mul (continuous_norm.comp K₂.continuous)))
  have hall : ∀ x : E, ‖x‖ ≤ C * ‖T x‖ + C₁ * ‖K₁ x‖ + C₂ * ‖K₂ x‖ := fun x ↦
    (hD.closure_eq ▸ hclosed.closure_subset_iff.mpr hbound) (Set.mem_univ x)
  exact T.isUpperSemiFredholm_of_two_compact_estimates hK₁ hK₂ hall

end PeetreCriteria

/-! ### 2. Extended-Index Fredholm Upgrade Lemmas -/

section ExtendedIndexUpgrade

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- An upper semi-Fredholm operator whose extended index agrees with that of a Fredholm operator
`T₀` is itself Fredholm with the same integer index. -/
theorem IsUpperSemiFredholm.isFredholm_and_index_eq_of_extendedIndex_eq {T T₀ : E →L[𝕜] F}
    (hT : T.IsUpperSemiFredholm) (hT₀ : T₀.IsFredholm) (hidx : T.extendedIndex = T₀.extendedIndex) :
    T.IsFredholm ∧ T.index = T₀.index := by
  have hval : T.extendedIndex = ((T₀.index : ℝ) : EReal) :=
    hidx.trans (extendedIndex_of_isFredholm hT₀)
  have hcoker : T.range.CoFG := by
    by_contra hnot
    have hbot : T.extendedIndex = ⊥ := (extendedIndex_eq_bot_iff T).mpr ⟨hT.finite_ker, hnot⟩
    rw [hbot] at hval
    exact EReal.bot_ne_coe _ hval
  have hfred : T.IsFredholm :=
      ⟨hT.isStrictMap, hT.isClosed_range, hT.finite_ker, hcoker, hT.closedComplemented_ker⟩
  refine ⟨hfred, ?_⟩
  rw [extendedIndex_of_isFredholm hfred] at hval
  exact_mod_cast EReal.coe_injective hval

/-- A lower semi-Fredholm operator whose extended index agrees with that of a Fredholm operator
`T₀` is itself Fredholm with the same integer index. -/
theorem IsLowerSemiFredholm.isFredholm_and_index_eq_of_extendedIndex_eq {T T₀ : E →L[𝕜] F}
    (hT : T.IsLowerSemiFredholm) (hT₀ : T₀.IsFredholm) (hidx : T.extendedIndex = T₀.extendedIndex) :
    T.IsFredholm ∧ T.index = T₀.index := by
  have hval : T.extendedIndex = ((T₀.index : ℝ) : EReal) :=
    hidx.trans (extendedIndex_of_isFredholm hT₀)
  have hker : FiniteDimensional 𝕜 T.ker := by
    by_contra hnot
    have htop : T.extendedIndex = ⊤ := (extendedIndex_eq_top_iff T).mpr ⟨hnot, hT.finite_coker⟩
    rw [htop] at hval
    exact EReal.top_ne_coe _ hval
  have hfred : T.IsFredholm :=
      ⟨hT.isStrictMap, hT.isClosed_range, hker, hT.finite_coker, hT.closedComplemented_ker⟩
  refine ⟨hfred, ?_⟩
  rw [extendedIndex_of_isFredholm hfred] at hval
  exact_mod_cast EReal.coe_injective hval

end ExtendedIndexUpgrade

section ExtendedIndexUpgradeBanach

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Over a normed space `E` over `ℝ` or `ℂ`, an operator with closed finite-codimension range whose
extended index agrees with that of a Fredholm operator `T₀` is itself Fredholm with the same
integer index. -/
theorem HasClosedFiniteCoker.isFredholm_and_index_eq_of_extendedIndex_eq {T T₀ : E →L[𝕜] F}
    (hT : T.HasClosedFiniteCoker) (hT₀ : T₀.IsFredholm)
    (hidx : T.extendedIndex = T₀.extendedIndex) :
    T.IsFredholm ∧ T.index = T₀.index := by
  have hval : T.extendedIndex = ((T₀.index : ℝ) : EReal) :=
    hidx.trans (extendedIndex_of_isFredholm hT₀)
  have hker : FiniteDimensional 𝕜 T.ker := by
    by_contra hnot
    have htop : T.extendedIndex = ⊤ := (extendedIndex_eq_top_iff T).mpr ⟨hnot, hT.finite_coker⟩
    rw [htop] at hval
    exact EReal.top_ne_coe _ hval
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have hcompl : T.ker.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional T.ker
  have hfred : T.IsFredholm := ⟨hT.isStrictMap, hT.isClosed_range, hker, hT.finite_coker, hcompl⟩
  refine ⟨hfred, ?_⟩
  rw [extendedIndex_of_isFredholm hfred] at hval
  exact_mod_cast EReal.coe_injective hval

end ExtendedIndexUpgradeBanach

end ContinuousLinearMap

/-! ### 3. Continuous-Family and Path Stability of Extended Index -/

section BanachSemiFredholmFamilies

variable {𝕜 E F X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [TopologicalSpace X]

/-- The extended Fredholm index of a continuous family of upper semi-Fredholm operators between
Banach spaces is locally constant on the parameter space. -/
theorem Continuous.isLocallyConstant_extendedIndex_of_isUpperSemiFredholm
    {A : X → E →L[𝕜] F} (hA : Continuous A) (hup : ∀ x, (A x).IsUpperSemiFredholm) :
    IsLocallyConstant fun x ↦ (A x).extendedIndex := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨ε, hε, hball⟩ := (hup x).exists_pos_norm_sub_lt
  filter_upwards [hA.continuousAt.tendsto (Metric.ball_mem_nhds (A x) hε)] with y hy
  exact (hball (A y) (by simpa [dist_eq_norm] using hy)).2.2

/-- Along a continuous family of upper semi-Fredholm operators, parameters in the same preconnected
set have equal extended Fredholm index. -/
theorem ContinuousOn.extendedIndex_eq_of_isUpperSemiFredholm_of_isPreconnected
    {A : X → E →L[𝕜] F} {s : Set X} (hA : ContinuousOn A s)
    (hup : ∀ x ∈ s, (A x).IsUpperSemiFredholm) (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (A x).extendedIndex = (A y).extendedIndex := by
  let := Subtype.preconnectedSpace hs
  exact (Continuous.isLocallyConstant_extendedIndex_of_isUpperSemiFredholm hA.domRestrict
    (fun z ↦ hup z z.property)).apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- A continuous family of upper semi-Fredholm operators over a preconnected parameter space has
constant extended Fredholm index. -/
theorem Continuous.extendedIndex_eq_of_isUpperSemiFredholm_of_preconnectedSpace
    [PreconnectedSpace X] {A : X → E →L[𝕜] F} (hA : Continuous A)
    (hup : ∀ x, (A x).IsUpperSemiFredholm) (x y : X) :
    (A x).extendedIndex = (A y).extendedIndex :=
  (hA.isLocallyConstant_extendedIndex_of_isUpperSemiFredholm hup).apply_eq_of_preconnectedSpace x y

/-- The endpoints of a continuous path of upper semi-Fredholm operators have the same extended
Fredholm index. -/
theorem Path.extendedIndex_eq_of_isUpperSemiFredholm {T S : E →L[𝕜] F} (A : Path T S)
    (hup : ∀ t, (A t).IsUpperSemiFredholm) :
    T.extendedIndex = S.extendedIndex := by
  simpa only [A.source, A.target] using
    A.continuous.extendedIndex_eq_of_isUpperSemiFredholm_of_preconnectedSpace hup 0 1

/-- **Preconnected upper semi-Fredholm upgrade**: if a continuous family `A` on a preconnected set
`s` lies in $\Phi_+(E, F)$ and `A x₀` is Fredholm for some `x₀ ∈ s`, then `A x` is Fredholm with
`(A x).index = (A x₀).index` for every `x ∈ s`. -/
theorem ContinuousOn.isFredholm_and_index_eq_of_isUpperSemiFredholm_of_isPreconnected
    {A : X → E →L[𝕜] F} {s : Set X} (hA : ContinuousOn A s)
    (hup : ∀ x ∈ s, (A x).IsUpperSemiFredholm) (hs : IsPreconnected s)
    {x₀ : X} (hx₀ : x₀ ∈ s) (hfred₀ : (A x₀).IsFredholm) {x : X} (hx : x ∈ s) :
    (A x).IsFredholm ∧ (A x).index = (A x₀).index :=
  (hup x hx).isFredholm_and_index_eq_of_extendedIndex_eq hfred₀
    (hA.extendedIndex_eq_of_isUpperSemiFredholm_of_isPreconnected hup hs hx hx₀)

/-- **Path-to-Fredholm upgrade in $\Phi_+$**: if a continuous path in $\Phi_+(E, F)$ starts at a
Fredholm operator `T`, then its endpoint `S` is Fredholm with `S.index = T.index`. -/
theorem Path.isFredholm_and_index_eq_of_isUpperSemiFredholm {T S : E →L[𝕜] F} (A : Path T S)
    (hup : ∀ t, (A t).IsUpperSemiFredholm) (hT : T.IsFredholm) :
    S.IsFredholm ∧ S.index = T.index :=
  (A.target ▸ hup 1).isFredholm_and_index_eq_of_extendedIndex_eq hT
    (A.extendedIndex_eq_of_isUpperSemiFredholm hup).symm

/-- If a continuous family on a preconnected set `s` lies in $\Phi_+(E, F)$ and takes an invertible
value at some `x₀ ∈ s`, then every `A x` (`x ∈ s`) is Fredholm of index `0`. -/
theorem ContinuousOn.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_isInvertible
    {A : X → E →L[𝕜] F} {s : Set X} (hA : ContinuousOn A s)
    (hup : ∀ x ∈ s, (A x).IsUpperSemiFredholm) (hs : IsPreconnected s)
    {x₀ : X} (hx₀ : x₀ ∈ s) (hinv : (A x₀).IsInvertible) {x : X} (hx : x ∈ s) :
    (A x).IsFredholm ∧ (A x).index = 0 := by
  have h := hA.isFredholm_and_index_eq_of_isUpperSemiFredholm_of_isPreconnected hup hs hx₀
    hinv.isFredholm hx
  exact ⟨h.1, h.2.trans (ContinuousLinearMap.index_eq_zero_of_bijective (A x₀) hinv.bijective)⟩

/-- If a continuous family of endomorphisms on a preconnected set `s` lies in $\Phi_+(E)$ and equals
the identity at some `x₀ ∈ s`, then every `A x` (`x ∈ s`) is Fredholm of index `0`. -/
theorem ContinuousOn.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_id
    {A : X → E →L[𝕜] E} {s : Set X} (hA : ContinuousOn A s)
    (hup : ∀ x ∈ s, (A x).IsUpperSemiFredholm) (hs : IsPreconnected s)
    {x₀ : X} (hx₀ : x₀ ∈ s) (hid : A x₀ = ContinuousLinearMap.id 𝕜 E)
    {x : X} (hx : x ∈ s) :
    (A x).IsFredholm ∧ (A x).index = 0 := by
  refine hA.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_isInvertible hup hs hx₀ ?_ hx
  rw [hid]
  exact ⟨ContinuousLinearEquiv.refl 𝕜 E, rfl⟩

/-- If a continuous path in $\Phi_+(E, F)$ connects an invertible operator `T` to `S`, then `S` is
Fredholm of index `0`. -/
theorem Path.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_isInvertible
    {T S : E →L[𝕜] F} (A : Path T S) (hup : ∀ t, (A t).IsUpperSemiFredholm)
    (hT : T.IsInvertible) :
    S.IsFredholm ∧ S.index = 0 := by
  have h := A.isFredholm_and_index_eq_of_isUpperSemiFredholm hup hT.isFredholm
  exact ⟨h.1, h.2.trans (ContinuousLinearMap.index_eq_zero_of_bijective T hT.bijective)⟩

/-- If a continuous path in $\Phi_+(E)$ connects `ContinuousLinearMap.id 𝕜 E` to `T`, then `T` is
Fredholm of index `0`. -/
theorem Path.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_id
    {T : E →L[𝕜] E} (A : Path (ContinuousLinearMap.id 𝕜 E) T)
    (hup : ∀ t, (A t).IsUpperSemiFredholm) :
    T.IsFredholm ∧ T.index = 0 :=
  A.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_isInvertible hup
    ⟨ContinuousLinearEquiv.refl 𝕜 E, rfl⟩

/-- The extended Fredholm index of a continuous family of operators with closed finite-codimension
range ($\widetilde{\Phi}_-(E, F)$) between Banach spaces is locally constant. -/
theorem Continuous.isLocallyConstant_extendedIndex_of_hasClosedFiniteCoker
    {A : X → E →L[𝕜] F} (hA : Continuous A) (hcoker : ∀ x, (A x).HasClosedFiniteCoker) :
    IsLocallyConstant fun x ↦ (A x).extendedIndex := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨ε, hε, hball⟩ := (hcoker x).exists_pos_norm_sub_lt
  filter_upwards [hA.continuousAt.tendsto (Metric.ball_mem_nhds (A x) hε)] with y hy
  exact (hball (A y) (by simpa [dist_eq_norm] using hy)).2.2

/-- Along a continuous family in $\widetilde{\Phi}_-(E, F)$, parameters in the same preconnected set
have equal extended Fredholm index. -/
theorem ContinuousOn.extendedIndex_eq_of_hasClosedFiniteCoker_of_isPreconnected
    {A : X → E →L[𝕜] F} {s : Set X} (hA : ContinuousOn A s)
    (hcoker : ∀ x ∈ s, (A x).HasClosedFiniteCoker) (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (A x).extendedIndex = (A y).extendedIndex := by
  let := Subtype.preconnectedSpace hs
  exact (Continuous.isLocallyConstant_extendedIndex_of_hasClosedFiniteCoker hA.domRestrict
    (fun z ↦ hcoker z z.property)).apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- The endpoints of a continuous path in $\widetilde{\Phi}_-(E, F)$ have the same extended Fredholm
index. -/
theorem Path.extendedIndex_eq_of_hasClosedFiniteCoker {T S : E →L[𝕜] F} (A : Path T S)
    (hcoker : ∀ t, (A t).HasClosedFiniteCoker) :
    T.extendedIndex = S.extendedIndex := by
  simpa only [A.source, A.target] using
    (A.continuous.isLocallyConstant_extendedIndex_of_hasClosedFiniteCoker
      hcoker).apply_eq_of_preconnectedSpace 0 1

/-- **Preconnected $\widetilde{\Phi}_-$ Fredholm upgrade**: if a continuous family `A` on a
preconnected set `s` lies in $\widetilde{\Phi}_-(E, F)$ and `A x₀` is Fredholm for some `x₀ ∈ s`,
then `A x` is Fredholm with `(A x).index = (A x₀).index` for every `x ∈ s`. -/
theorem ContinuousOn.isFredholm_and_index_eq_of_hasClosedFiniteCoker_of_isPreconnected
    {A : X → E →L[𝕜] F} {s : Set X} (hA : ContinuousOn A s)
    (hcoker : ∀ x ∈ s, (A x).HasClosedFiniteCoker) (hs : IsPreconnected s)
    {x₀ : X} (hx₀ : x₀ ∈ s) (hfred₀ : (A x₀).IsFredholm) {x : X} (hx : x ∈ s) :
    (A x).IsFredholm ∧ (A x).index = (A x₀).index :=
  (hcoker x hx).isFredholm_and_index_eq_of_extendedIndex_eq hfred₀
    (hA.extendedIndex_eq_of_hasClosedFiniteCoker_of_isPreconnected hcoker hs hx hx₀)

/-- **Path-to-Fredholm upgrade in $\widetilde{\Phi}_-$**: if a continuous path in
$\widetilde{\Phi}_-(E, F)$ starts at a Fredholm operator `T`, then its endpoint `S` is Fredholm
with `S.index = T.index`. -/
theorem Path.isFredholm_and_index_eq_of_hasClosedFiniteCoker {T S : E →L[𝕜] F} (A : Path T S)
    (hcoker : ∀ t, (A t).HasClosedFiniteCoker) (hT : T.IsFredholm) :
    S.IsFredholm ∧ S.index = T.index :=
  (A.target ▸ hcoker 1).isFredholm_and_index_eq_of_extendedIndex_eq hT
    (A.extendedIndex_eq_of_hasClosedFiniteCoker hcoker).symm

end BanachSemiFredholmFamilies

section HilbertLowerSemiFredholmFamilies

variable {𝕜 E F X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [TopologicalSpace X]

/-- The extended Fredholm index of a continuous family of lower semi-Fredholm operators between
Hilbert spaces is locally constant on the parameter space. -/
theorem Continuous.isLocallyConstant_extendedIndex_of_isLowerSemiFredholm
    {A : X → E →L[𝕜] F} (hA : Continuous A) (hlow : ∀ x, (A x).IsLowerSemiFredholm) :
    IsLocallyConstant fun x ↦ (A x).extendedIndex :=
  hA.isLocallyConstant_extendedIndex_of_hasClosedFiniteCoker fun x ↦ (hlow x).hasClosedFiniteCoker

/-- Along a continuous family of lower semi-Fredholm operators between Hilbert spaces, parameters
in the same preconnected set have equal extended Fredholm index. -/
theorem ContinuousOn.extendedIndex_eq_of_isLowerSemiFredholm_of_isPreconnected
    {A : X → E →L[𝕜] F} {s : Set X} (hA : ContinuousOn A s)
    (hlow : ∀ x ∈ s, (A x).IsLowerSemiFredholm) (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (A x).extendedIndex = (A y).extendedIndex :=
  hA.extendedIndex_eq_of_hasClosedFiniteCoker_of_isPreconnected
    (fun z hz ↦ (hlow z hz).hasClosedFiniteCoker) hs hx hy

/-- The endpoints of a continuous path of lower semi-Fredholm operators between Hilbert spaces have
the same extended Fredholm index. -/
theorem Path.extendedIndex_eq_of_isLowerSemiFredholm {T S : E →L[𝕜] F} (A : Path T S)
    (hlow : ∀ t, (A t).IsLowerSemiFredholm) :
    T.extendedIndex = S.extendedIndex :=
  A.extendedIndex_eq_of_hasClosedFiniteCoker fun t ↦ (hlow t).hasClosedFiniteCoker

/-- **Preconnected lower semi-Fredholm upgrade**: if a continuous family `A` on a preconnected set
`s` lies in $\Phi_-(E, F)$ between Hilbert spaces and `A x₀` is Fredholm for some `x₀ ∈ s`, then
`A x` is Fredholm with `(A x).index = (A x₀).index` for every `x ∈ s`. -/
theorem ContinuousOn.isFredholm_and_index_eq_of_isLowerSemiFredholm_of_isPreconnected
    {A : X → E →L[𝕜] F} {s : Set X} (hA : ContinuousOn A s)
    (hlow : ∀ x ∈ s, (A x).IsLowerSemiFredholm) (hs : IsPreconnected s)
    {x₀ : X} (hx₀ : x₀ ∈ s) (hfred₀ : (A x₀).IsFredholm) {x : X} (hx : x ∈ s) :
    (A x).IsFredholm ∧ (A x).index = (A x₀).index :=
  (hlow x hx).isFredholm_and_index_eq_of_extendedIndex_eq hfred₀
    (hA.extendedIndex_eq_of_isLowerSemiFredholm_of_isPreconnected hlow hs hx hx₀)

/-- **Path-to-Fredholm upgrade in $\Phi_-$**: if a continuous path in $\Phi_-(E, F)$ between
Hilbert spaces starts at a Fredholm operator `T`, then its endpoint `S` is Fredholm with
`S.index = T.index`. -/
theorem Path.isFredholm_and_index_eq_of_isLowerSemiFredholm {T S : E →L[𝕜] F} (A : Path T S)
    (hlow : ∀ t, (A t).IsLowerSemiFredholm) (hT : T.IsFredholm) :
    S.IsFredholm ∧ S.index = T.index :=
  (A.target ▸ hlow 1).isFredholm_and_index_eq_of_extendedIndex_eq hT
    (A.extendedIndex_eq_of_isLowerSemiFredholm hlow).symm

end HilbertLowerSemiFredholmFamilies

/-! ### 4. Compactness of Bochner and Interval Integrals of Compact Operators -/

namespace MeasureTheory

section CompactIntegral

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [SMulCommClass 𝕜 ℝ F]
  [CompleteSpace F]

private lemma integral_mem_of_isClosed_submodule {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (W : Submodule ℝ V) (hW : IsClosed (W : Set V)) {f : α → V}
    (hf_int : Integrable f μ) (hf_mem : ∀ᵐ a ∂μ, f a ∈ W) :
    ∫ a, f a ∂μ ∈ W := by
  have : IsClosed (W : Set V) := hW
  rw [← Submodule.Quotient.mk_eq_zero]
  change W.mkQL (∫ a, f a ∂μ) = 0
  rw [← W.mkQL.integral_comp_comm hf_int]
  exact integral_eq_zero_of_ae (hf_mem.mono fun a ha ↦ (Submodule.Quotient.mk_eq_zero W).mpr ha)

/-- The Bochner integral of an integrable family of compact operators into a Banach space over `ℝ`
or `ℂ` is a compact operator. -/
theorem isCompactOperator_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : α → E →L[𝕜] F} (hK_int : Integrable K μ) (hK_comp : ∀ᵐ t ∂μ, IsCompactOperator (K t)) :
    IsCompactOperator ⇑(∫ t, K t ∂μ) := by
  let W : Submodule ℝ (E →L[𝕜] F) := (compactOperator (RingHom.id 𝕜) E F).restrictScalars ℝ
  have hW : IsClosed (W : Set (E →L[𝕜] F)) := isClosed_setOfPred_isCompactOperator
  exact integral_mem_of_isClosed_submodule W hW hK_int hK_comp

/-- The Bochner interval integral of an interval-integrable family of compact operators (a.e. on
`Set.uIoc a b`) into a Banach space over `ℝ` or `ℂ` is a compact operator. -/
theorem isCompactOperator_intervalIntegral_of_intervalIntegrable {a b : ℝ} {μ : Measure ℝ}
    {K : ℝ → E →L[𝕜] F} (hK_int : IntervalIntegrable K μ a b)
    (hK_comp : ∀ᵐ t ∂μ, t ∈ Set.uIoc a b → IsCompactOperator (K t)) :
    IsCompactOperator ⇑(∫ t in a..b, K t ∂μ) := by
  rw [intervalIntegral]
  have h1 : ∀ᵐ t ∂(μ.restrict (Set.Ioc a b)), IsCompactOperator (K t) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (hK_comp.mono fun t ht hmem ↦ ht (Set.Ioc_subset_uIoc hmem))
  have h2 : ∀ᵐ t ∂(μ.restrict (Set.Ioc b a)), IsCompactOperator (K t) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (hK_comp.mono fun t ht hmem ↦ ht (Set.Ioc_subset_uIoc' hmem))
  exact (isCompactOperator_integral hK_int.1 h1).sub (isCompactOperator_integral hK_int.2 h2)

/-- The Bochner interval integral of a norm-continuous family of compact operators on `Set.uIcc a b`
into a Banach space over `ℝ` or `ℂ` is a compact operator. -/
theorem isCompactOperator_intervalIntegral {a b : ℝ} {K : ℝ → E →L[𝕜] F}
    (hK_cont : ContinuousOn K (Set.uIcc a b))
    (hK_comp : ∀ t ∈ Set.uIcc a b, IsCompactOperator (K t)) :
    IsCompactOperator ⇑(∫ t in a..b, K t) :=
  isCompactOperator_intervalIntegral_of_intervalIntegrable hK_cont.intervalIntegrable
    (.of_forall fun t ht ↦ hK_comp t (Set.uIoc_subset_uIcc ht))

end CompactIntegral

end MeasureTheory

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def lpRealRankOne :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 0 (1 : ℝ))).smulRight
    (lp.single 2 0 (1 : ℝ))

private lemma isCompactOperator_lpRealRankOne :
    IsCompactOperator (lpRealRankOne : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  rw [LinearMap.HasFiniteRange, Submodule.fg_iff_finiteDimensional]
  have hle : LinearMap.range (lpRealRankOne : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ≤
      Submodule.span ℝ ({lp.single 2 0 (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rintro _ ⟨f, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact Submodule.finiteDimensional_of_le hle

private lemma lpRealRankOne_ne_zero : lpRealRankOne ≠ 0 := by
  intro h0
  have hval := congrArg (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦
    (T (lp.single 2 0 (1 : ℝ))) 0) h0
  have h1 : (lpRealRankOne (lp.single 2 0 (1 : ℝ))) 0 = 1 := by
    simp [lpRealRankOne, InnerProductSpace.toDual_apply_apply, lp.single_apply]
  rw [h1] at hval
  simp at hval

/-- Positive non-vacuity witness on $\ell^2(\mathbb{N}; \mathbb{R})$: there exists a nonzero
compact operator $K$ such that the path $t \mapsto I + t K$ stays in $\Phi_+$, proving via
`Path.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_id` that $I + K$ is Fredholm of index
$0$. -/
theorem ContinuousLinearMap.exists_path_isFredholm_and_index_zero_witness :
    ∃ K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
      K ≠ 0 ∧ IsCompactOperator K ∧
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + K).IsFredholm ∧
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + K).index = 0 := by
  let I : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := ContinuousLinearMap.id ℝ _
  let A : Path I (I + lpRealRankOne) :=
    { toFun := fun t ↦ I + (t : ℝ) • lpRealRankOne
      continuous_toFun := continuous_const.add (continuous_subtypeVal.smul continuous_const)
      source' := by simp
      target' := by simp }
  have hup : ∀ t : unitInterval, (A t).IsUpperSemiFredholm := fun t ↦ by
    have hI : I.IsUpperSemiFredholm :=
      (ContinuousLinearMap.IsInvertible.isFredholm
        ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩).isUpperSemiFredholm
    exact hI.add_of_isCompactOperator (by simpa using isCompactOperator_lpRealRankOne.smul (t : ℝ))
  obtain ⟨hfred, hidx⟩ := A.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_id hup
  exact ⟨lpRealRankOne, lpRealRankOne_ne_zero, isCompactOperator_lpRealRankOne, hfred, hidx⟩

/-- Positive non-vacuity witness for Bochner interval integrals of compact operators on
$\ell^2(\mathbb{N}; \mathbb{R})$: the operator integral $\int_0^1 t K \, dt$ of a nonzero compact
operator $K$ is nonzero and compact. -/
theorem MeasureTheory.exists_isCompactOperator_intervalIntegral_witness :
    ∃ K : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
      ContinuousOn K (Set.uIcc 0 1) ∧
      (∀ t ∈ Set.uIcc (0 : ℝ) 1, IsCompactOperator (K t)) ∧
      (∫ t in (0 : ℝ)..1, K t) ≠ 0 ∧
      IsCompactOperator ⇑(∫ t in (0 : ℝ)..1, K t) := by
  let K : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ t • lpRealRankOne
  have hcont : ContinuousOn K (Set.uIcc 0 1) := (continuous_id.smul continuous_const).continuousOn
  have hcomp : ∀ t ∈ Set.uIcc (0 : ℝ) 1, IsCompactOperator (K t) := fun t _ ↦ by
    simpa [K] using isCompactOperator_lpRealRankOne.smul t
  have hint_id : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
    have hsym : (∫ t in (0 : ℝ)..1, (1 - t)) = ∫ t in (0 : ℝ)..1, t := by
      simpa using intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) (1 : ℝ) (a := 0) (b := 1)
    have hadd : (∫ t in (0 : ℝ)..1, t) + (∫ t in (0 : ℝ)..1, (1 - t)) = 1 := by
      rw [← intervalIntegral.integral_add (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ 1 - t)
        (continuous_id.intervalIntegrable _ _)
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
      simp
    linarith
  have hint_eq : (∫ t in (0 : ℝ)..1, K t) = (1 / 2 : ℝ) • lpRealRankOne := by
    rw [intervalIntegral.integral_smul_const (f := fun t : ℝ ↦ t) lpRealRankOne, hint_id]
  have hne : (∫ t in (0 : ℝ)..1, K t) ≠ 0 := by
    rw [hint_eq]
    exact smul_ne_zero (by norm_num) lpRealRankOne_ne_zero
  exact ⟨K, hcont, hcomp, hne, isCompactOperator_intervalIntegral hcont hcomp⟩

/-- Sharpness witness for the Fredholm-endpoint hypothesis in $\Phi_+$ path upgrade: the constant
path at `lpDoubleShift` stays in $\Phi_+$ with constant extended index $-\infty$ (`⊥`) and is never
Fredholm. -/
theorem ContinuousLinearMap.lpDoubleShift_path_sharpness_witness :
    ∃ A : Path lpDoubleShift lpDoubleShift,
      (∀ t, (A t).IsUpperSemiFredholm) ∧
      (∀ t, (A t).extendedIndex = ⊥) ∧
      (∀ t, ¬ (A t).IsFredholm) :=
  ⟨Path.refl lpDoubleShift, fun _ ↦ isUpperSemiFredholm_lpDoubleShift,
    fun _ ↦ extendedIndex_lpDoubleShift, fun _ ↦ not_isFredholm_lpDoubleShift⟩

/-- Dual sharpness witness for the Fredholm-endpoint hypothesis in $\Phi_-$ path upgrade: the
constant path at `lpDoubleShift†` stays in $\Phi_-$ with constant extended index $+\infty$ (`⊤`)
and is never Fredholm. -/
theorem ContinuousLinearMap.adjoint_lpDoubleShift_path_sharpness_witness :
    ∃ A : Path (lpDoubleShift†) (lpDoubleShift†),
      (∀ t, (A t).IsLowerSemiFredholm) ∧
      (∀ t, (A t).extendedIndex = ⊤) ∧
      (∀ t, ¬ (A t).IsFredholm) :=
  ⟨Path.refl (lpDoubleShift†), fun _ ↦ isLowerSemiFredholm_adjoint_lpDoubleShift,
    fun _ ↦ extendedIndex_adjoint_lpDoubleShift, fun _ ↦ not_isFredholm_adjoint_lpDoubleShift⟩

end Witnesses
