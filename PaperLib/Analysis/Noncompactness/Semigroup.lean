module

public import PaperLib.Analysis.Noncompactness.Operator
public import PaperLib.Analysis.OperatorSemigroup.Regularity
public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Analysis.Semigroups.Spectral

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

/-!
# Essential Growth Bound and Compact Perturbations of `C₀`-Semigroups

This module develops the Hausdorff essential growth bound (essential growth abscissa)
`ω_ess(S)` for strongly continuous one-parameter semigroups (`StronglyContinuousSemigroup`) on
real normed and Banach spaces, following Engel–Nagel (Section IV.2.9–IV.2.10), Webb (1979), and
Voigt (1980).

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.HasEssentialGrowthBound`: exponential bound
  `χ(S.realOperator t) ≤ M * exp (ω * t)` for all `t ≥ 0`, with monotonicity, growth-bound
  comparison (`HasGrowthBound.hasEssentialGrowthBound`), exponential-shift invariance
  (`HasEssentialGrowthBound.expShift`, `hasEssentialGrowthBound_expShift_iff`), and similarity
  transport (`HasEssentialGrowthBound.similar`).
* `TauCeti.Semigroups.StronglyContinuousSemigroup.essentialGrowthBound`: extended-real essential
  growth bound `ω_ess(S) = sInf { (ω : EReal) | ∃ M, S.HasEssentialGrowthBound ω M }`, with
  `essentialGrowthBound_le_of_hasEssentialGrowthBound`,
  `exists_hasEssentialGrowthBound_of_essentialGrowthBound_lt`,
  `essentialGrowthBound_le_growthBound`, `essentialGrowthBound_lt_top`,
  `essentialGrowthBound_subsingleton`, `essentialGrowthBound_eq_bot_of_finiteDimensional`,
  `essentialGrowthBound_id_of_not_finiteDimensional`,
  `ContractionSemigroup.essentialGrowthBound_nonpos`, `essentialGrowthBound_ofBounded_le`,
  `essentialGrowthBound_expShift`, and `essentialGrowthBound_similar`.
* Single-time essential growth bound theorem (on complete normed spaces, using submultiplicativity
  of `ContinuousLinearMap.hausdorffNoncompactness`):
  `exists_hasEssentialGrowthBound_of_hausdorffNoncompactness_le_exp`,
  `essentialGrowthBound_le_of_hausdorffNoncompactness_le_exp`,
  `exists_hasEssentialGrowthBound_of_hausdorffNoncompactness_le_const`,
  `essentialGrowthBound_le_log_div_of_hausdorffNoncompactness_le`,
  `essentialGrowthBound_le_log_hausdorffNoncompactness_div`,
  `essentialGrowthBound_lt_zero_of_hausdorffNoncompactness_lt_one`,
  `essentialGrowthBound_lt_zero_tfae`,
  `essentialGrowthBound_eq_bot_of_hausdorffNoncompactness_eq_zero`,
  `essentialGrowthBound_eq_bot_of_isCompactOperator`, and
  `IsEventuallyCompact.essentialGrowthBound_eq_bot`.
* Compact-perturbation invariance (Webb–Voigt theorem):
  `hausdorffNoncompactness_realOperator_eq_of_isCompactOperator_sub`,
  `hasEssentialGrowthBound_iff_of_isCompactOperator_sub`,
  `essentialGrowthBound_eq_of_isCompactOperator_sub`,
  `isCompactOperator_realOperator_sub_of_duhamel`,
  `essentialGrowthBound_eq_of_duhamel`,
  `isCompactOperator_realOperator_sub_of_generator_eq_vadd`,
  `hausdorffNoncompactness_realOperator_eq_of_generator_eq_vadd`,
  `essentialGrowthBound_eq_of_generator_eq_vadd`, and
  `exists_generator_eq_vadd_essentialGrowthBound_eq`.
* Domain-authentic positive, negative, and compact-perturbation separation witnesses on `ℝ` and
  `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`.

## References

* Pierre Magal, *A return-to-home model with commuting people and workers*, arXiv:2309.17030
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology lp Pointwise

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

section EssentialGrowthBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exponential essential growth bound `(ω, M)` for a strongly continuous semigroup `S` on `X`:
`(S.realOperator t).hausdorffNoncompactness ≤ M * Real.exp (ω * t)` for all `t ≥ 0`. -/
def HasEssentialGrowthBound (S : StronglyContinuousSemigroup X) (ω M : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (S.realOperator t).hausdorffNoncompactness ≤ M * Real.exp (ω * t)

/-- Equational unfolding of `StronglyContinuousSemigroup.HasEssentialGrowthBound`. -/
theorem hasEssentialGrowthBound_def (S : StronglyContinuousSemigroup X) (ω M : ℝ) :
    S.HasEssentialGrowthBound ω M =
      (∀ t : ℝ, 0 ≤ t → (S.realOperator t).hausdorffNoncompactness ≤ M * Real.exp (ω * t)) :=
  (rfl)

/-- Logical unfolding of `StronglyContinuousSemigroup.HasEssentialGrowthBound`. -/
@[simp, grind =]
theorem hasEssentialGrowthBound_iff (S : StronglyContinuousSemigroup X) (ω M : ℝ) :
    S.HasEssentialGrowthBound ω M ↔
      ∀ t : ℝ, 0 ≤ t → (S.realOperator t).hausdorffNoncompactness ≤ M * Real.exp (ω * t) :=
  Iff.rfl

/-- Evaluation of `HasEssentialGrowthBound` at a nonnegative time `t ≥ 0`. -/
theorem HasEssentialGrowthBound.bound {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasEssentialGrowthBound ω M) (t : ℝ) (ht : 0 ≤ t) :
    (S.realOperator t).hausdorffNoncompactness ≤ M * Real.exp (ω * t) :=
  hb t ht

/-- Any constant `M` in `HasEssentialGrowthBound ω M` is nonnegative. -/
theorem HasEssentialGrowthBound.nonneg_const {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasEssentialGrowthBound ω M) : 0 ≤ M := by
  have h0 := hb.bound 0 le_rfl
  rw [mul_zero, Real.exp_zero, mul_one] at h0
  exact ((S.realOperator 0).hausdorffNoncompactness_nonneg).trans h0

/-- Weakening `HasEssentialGrowthBound` by increasing both exponent `ω` and constant `M`. -/
theorem HasEssentialGrowthBound.mono {S : StronglyContinuousSemigroup X} {ω M ω' M' : ℝ}
    (hb : S.HasEssentialGrowthBound ω M) (hω : ω ≤ ω') (hM : M ≤ M') :
    S.HasEssentialGrowthBound ω' M' := fun t ht ↦ by
  have hM0 : 0 ≤ M := hb.nonneg_const
  have hexp : Real.exp (ω * t) ≤ Real.exp (ω' * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hω ht)
  exact (hb.bound t ht).trans
    (mul_le_mul hM hexp (Real.exp_nonneg _) (hM0.trans hM))

/-- Weakening `HasEssentialGrowthBound` by increasing the exponential rate `ω`. -/
theorem HasEssentialGrowthBound.mono_omega {S : StronglyContinuousSemigroup X} {ω M ω' : ℝ}
    (hb : S.HasEssentialGrowthBound ω M) (hω : ω ≤ ω') :
    S.HasEssentialGrowthBound ω' M :=
  hb.mono hω le_rfl

/-- Weakening `HasEssentialGrowthBound` by increasing the multiplicative constant `M`. -/
theorem HasEssentialGrowthBound.mono_const {S : StronglyContinuousSemigroup X} {ω M M' : ℝ}
    (hb : S.HasEssentialGrowthBound ω M) (hM : M ≤ M') :
    S.HasEssentialGrowthBound ω M' :=
  hb.mono le_rfl hM

/-- Uniform bound on `χ(S.realOperator t)` over `[0, t₀]` from `HasEssentialGrowthBound`. -/
theorem HasEssentialGrowthBound.le_mul_exp_max_zero_mul_of_le
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hb : S.HasEssentialGrowthBound ω M)
    {t t₀ : ℝ} (ht : 0 ≤ t) (htt₀ : t ≤ t₀) :
    (S.realOperator t).hausdorffNoncompactness ≤ M * Real.exp (max ω 0 * t₀) :=
  ((hb.mono_omega (le_max_left ω 0)).bound t ht).trans <|
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htt₀ (le_max_right ω 0)))
      hb.nonneg_const

/-- Every uniform growth bound `(ω, M)` induces an essential growth bound `(ω, M)`. -/
theorem HasGrowthBound.hasEssentialGrowthBound {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) : S.HasEssentialGrowthBound ω M :=
  fun t ht ↦ (S.realOperator t).hausdorffNoncompactness_le_opNorm.trans (hb.bound t ht)

/-- Exponential shifting by `lambda` shifts an essential growth exponent `ω` to `ω - lambda`. -/
theorem HasEssentialGrowthBound.expShift {S : StronglyContinuousSemigroup X} {ω M lambda : ℝ}
    (hb : S.HasEssentialGrowthBound ω M) :
    (S.expShift lambda).HasEssentialGrowthBound (ω - lambda) M := fun t ht ↦ by
  rw [S.expShift_realOperator_of_nonneg lambda t ht,
    ContinuousLinearMap.hausdorffNoncompactness_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(lambda * t)) * (S.realOperator t).hausdorffNoncompactness
      ≤ Real.exp (-(lambda * t)) * (M * Real.exp (ω * t)) :=
        mul_le_mul_of_nonneg_left (hb.bound t ht) (Real.exp_nonneg _)
    _ = M * (Real.exp (-(lambda * t)) * Real.exp (ω * t)) := by ring
    _ = M * Real.exp ((ω - lambda) * t) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Exact shift invariance of `HasEssentialGrowthBound` under `S.expShift lambda`. -/
theorem hasEssentialGrowthBound_expShift_iff (S : StronglyContinuousSemigroup X)
    {ω M lambda : ℝ} :
    (S.expShift lambda).HasEssentialGrowthBound ω M ↔
      S.HasEssentialGrowthBound (ω + lambda) M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hback := h.expShift (lambda := -lambda)
    simpa only [expShift_expShift, add_neg_cancel, expShift_zero, sub_neg_eq_add] using hback
  · simpa only [add_sub_cancel_right] using h.expShift (lambda := lambda)

/-- Similarity along `e : X ≃L[ℝ] Y` transports an essential growth bound `(ω, M)` to
`(ω, ‖e‖ * ‖e.symm‖ * M)`. -/
theorem HasEssentialGrowthBound.similar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hb : S.HasEssentialGrowthBound ω M)
    (e : X ≃L[ℝ] Y) :
    (S.similar e).HasEssentialGrowthBound ω
      (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M) := fun t ht ↦ by
  have heq : (S.similar e).realOperator t =
      ((e : X →L[ℝ] Y).comp (S.realOperator t)).comp (e.symm : Y →L[ℝ] X) := by
    ext y
    exact S.similar_realOperator_apply e t y
  rw [heq]
  calc (((e : X →L[ℝ] Y).comp (S.realOperator t)).comp (e.symm : Y →L[ℝ] X)).hausdorffNoncompactness
      ≤ ((e : X →L[ℝ] Y).comp (S.realOperator t)).hausdorffNoncompactness *
          (e.symm : Y →L[ℝ] X).hausdorffNoncompactness :=
        ContinuousLinearMap.hausdorffNoncompactness_comp_le _ _
    _ ≤ ((e : X →L[ℝ] Y).hausdorffNoncompactness * (S.realOperator t).hausdorffNoncompactness) *
          (e.symm : Y →L[ℝ] X).hausdorffNoncompactness :=
        mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.hausdorffNoncompactness_comp_le _ _)
          (ContinuousLinearMap.hausdorffNoncompactness_nonneg _)
    _ ≤ (‖(e : X →L[ℝ] Y)‖ * (M * Real.exp (ω * t))) * ‖(e.symm : Y →L[ℝ] X)‖ := by
        refine mul_le_mul
          (mul_le_mul (e : X →L[ℝ] Y).hausdorffNoncompactness_le_opNorm (hb.bound t ht)
            (ContinuousLinearMap.hausdorffNoncompactness_nonneg _) (norm_nonneg _))
          (e.symm : Y →L[ℝ] X).hausdorffNoncompactness_le_opNorm
          (ContinuousLinearMap.hausdorffNoncompactness_nonneg _)
          (mul_nonneg (norm_nonneg _) (mul_nonneg hb.nonneg_const (Real.exp_nonneg _)))
    _ = ‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M * Real.exp (ω * t) := by ring

/-- The Hausdorff essential growth bound (essential growth abscissa) of a strongly continuous
semigroup `S` on `X`, valued in `EReal`:
`ω_ess(S) = inf {ω ∈ ℝ | ∃ M, S.HasEssentialGrowthBound ω M}`. -/
noncomputable def essentialGrowthBound (S : StronglyContinuousSemigroup X) : EReal :=
  sInf ((fun ω : ℝ ↦ (ω : EReal)) '' {ω : ℝ | ∃ M : ℝ, S.HasEssentialGrowthBound ω M})

/-- Unfolding equation for `StronglyContinuousSemigroup.essentialGrowthBound`. -/
theorem essentialGrowthBound_def (S : StronglyContinuousSemigroup X) :
    S.essentialGrowthBound =
      sInf ((fun ω : ℝ ↦ (ω : EReal)) '' {ω : ℝ | ∃ M : ℝ, S.HasEssentialGrowthBound ω M}) :=
  (rfl)

/-- Every valid essential growth exponent `ω` of `S` bounds `S.essentialGrowthBound` from above. -/
theorem essentialGrowthBound_le_of_hasEssentialGrowthBound
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hb : S.HasEssentialGrowthBound ω M) :
    S.essentialGrowthBound ≤ (ω : EReal) :=
  sInf_le ⟨ω, ⟨M, hb⟩, rfl⟩

/-- Every real number `ω` strictly above `S.essentialGrowthBound` is a valid essential growth
exponent for `S`. -/
theorem exists_hasEssentialGrowthBound_of_essentialGrowthBound_lt
    {S : StronglyContinuousSemigroup X} {ω : ℝ} (h : S.essentialGrowthBound < (ω : EReal)) :
    ∃ M : ℝ, S.HasEssentialGrowthBound ω M := by
  obtain ⟨_, ⟨ω', ⟨M, hb⟩, rfl⟩, hy⟩ := sInf_lt_iff.mp h
  exact ⟨M, hb.mono_omega (EReal.coe_lt_coe_iff.mp hy).le⟩

/-- The essential growth bound is always at most the uniform growth bound:
`S.essentialGrowthBound ≤ S.growthBound`. -/
theorem essentialGrowthBound_le_growthBound (S : StronglyContinuousSemigroup X) :
    S.essentialGrowthBound ≤ S.growthBound := by
  rw [S.growthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  exact S.essentialGrowthBound_le_of_hasEssentialGrowthBound hb.hasEssentialGrowthBound

/-- On a complete normed space, the essential growth bound of any `C₀`-semigroup is `< ⊤`. -/
theorem essentialGrowthBound_lt_top [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    S.essentialGrowthBound < ⊤ :=
  (S.essentialGrowthBound_le_growthBound).trans_lt S.growthBound_lt_top

/-- On a subsingleton space, every `C₀`-semigroup has essential growth bound `⊥`. -/
@[simp]
theorem essentialGrowthBound_subsingleton [Subsingleton X] (S : StronglyContinuousSemigroup X) :
    S.essentialGrowthBound = ⊥ :=
  eq_bot_iff.mpr (S.essentialGrowthBound_le_growthBound.trans_eq S.growthBound_subsingleton)

/-- On a finite-dimensional real normed space, every `C₀`-semigroup has essential growth bound
`⊥`. -/
theorem essentialGrowthBound_eq_bot_of_finiteDimensional [FiniteDimensional ℝ X]
    (S : StronglyContinuousSemigroup X) :
    S.essentialGrowthBound = ⊥ := by
  rw [eq_bot_iff, le_bot_iff, EReal.eq_bot_iff_forall_lt]
  intro ω
  have hb : S.HasEssentialGrowthBound (ω - 1) 0 := fun t ht ↦ by
    have hcomp : IsCompactOperator (S.realOperator t) := by
      have h0 : IsCompactOperator (S (0 : ℝ≥0) : X → X) :=
        (S.isCompactOperator_zero_iff_finiteDimensional).mpr ‹_›
      exact S.isCompactOperator_realOperator_of_le h0 ht
    rw [ContinuousLinearMap.hausdorffNoncompactness_eq_zero_of_isCompactOperator hcomp, zero_mul]
  exact (S.essentialGrowthBound_le_of_hasEssentialGrowthBound hb).trans_lt
    (EReal.coe_lt_coe_iff.mpr (sub_one_lt ω))

/-- On an infinite-dimensional normed space, the identity semigroup has essential growth bound
`0`. -/
theorem essentialGrowthBound_id_of_not_finiteDimensional (hinf : ¬ FiniteDimensional ℝ X) :
    (StronglyContinuousSemigroup.id X).essentialGrowthBound = 0 := by
  refine le_antisymm ?_ ?_
  · have hb : (StronglyContinuousSemigroup.id X).HasEssentialGrowthBound 0 1 :=
      (id_hasGrowthBound).hasEssentialGrowthBound
    simpa only [EReal.coe_zero] using essentialGrowthBound_le_of_hasEssentialGrowthBound hb
  · refine le_sInf ?_
    rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra! hω
    have hid_chi : ∀ t : ℝ,
        ((StronglyContinuousSemigroup.id X).realOperator t).hausdorffNoncompactness = 1 :=
      fun t ↦ by
        rw [realOperator_def, id_apply, ContinuousLinearMap.hausdorffNoncompactness_def,
          ContinuousLinearMap.coe_id', image_id]
        exact Metric.hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional hinf 0
    have hM_ge : 1 ≤ M := by
      have h0 := hb.bound 0 le_rfl
      simpa only [hid_chi 0, mul_zero, Real.exp_zero, mul_one] using h0
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
    set t : ℝ := (Real.log M + 1) / (-ω)
    have ht_pos : 0 < t := div_pos (by positivity [Real.log_nonneg hM_ge]) (neg_pos.mpr hω)
    have hbound := hb.bound t ht_pos.le
    have hexp : ω * t = -(Real.log M + 1) := by
      dsimp only [t]
      field_simp [hω.ne]
    rw [hid_chi t, hexp, Real.exp_neg, Real.exp_add, Real.exp_log hM_pos, mul_inv_rev,
      mul_comm (Real.exp 1)⁻¹, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hbound
    linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)]

end EssentialGrowthBound

end StronglyContinuousSemigroup

/-- Every contraction semigroup has nonpositive essential growth bound `ω_ess(S) ≤ 0`. -/
theorem ContractionSemigroup.essentialGrowthBound_nonpos {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S : ContractionSemigroup X) :
    S.toStronglyContinuousSemigroup.essentialGrowthBound ≤ 0 :=
  S.toStronglyContinuousSemigroup.essentialGrowthBound_le_growthBound.trans
    S.growthBound_nonpos

namespace StronglyContinuousSemigroup

section EssentialGrowthBoundCalculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The uniformly continuous semigroup generated by `A : X →L[ℝ] X` has essential growth bound
`≤ ‖A‖`. -/
theorem essentialGrowthBound_ofBounded_le [CompleteSpace X] (A : X →L[ℝ] X) :
    (ofBounded A).essentialGrowthBound ≤ (‖A‖ : EReal) :=
  (ofBounded A).essentialGrowthBound_le_growthBound.trans (growthBound_ofBounded_le A)

private theorem essentialGrowthBound_expShift_le (S : StronglyContinuousSemigroup X)
    (lambda : ℝ) :
    (S.expShift lambda).essentialGrowthBound ≤ S.essentialGrowthBound - (lambda : EReal) := by
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot lambda)) (.inl (EReal.coe_ne_top lambda)),
    essentialGrowthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  calc (S.expShift lambda).essentialGrowthBound + (lambda : EReal)
      ≤ ((ω - lambda : ℝ) : EReal) + (lambda : EReal) :=
        add_le_add_left (essentialGrowthBound_le_of_hasEssentialGrowthBound
          (hb.expShift (lambda := lambda))) _
    _ = (ω : EReal) := by rw [← EReal.coe_add, sub_add_cancel]

/-- Exponentially shifting `S` by `lambda` (`t ↦ exp (-lambda t) S(t)`) shifts its essential
growth bound by `-lambda`. -/
@[simp]
theorem essentialGrowthBound_expShift (S : StronglyContinuousSemigroup X) (lambda : ℝ) :
    (S.expShift lambda).essentialGrowthBound = S.essentialGrowthBound - (lambda : EReal) := by
  refine le_antisymm (essentialGrowthBound_expShift_le S lambda) ?_
  have hback := essentialGrowthBound_expShift_le (S.expShift lambda) (-lambda)
  rw [expShift_expShift, add_neg_cancel, expShift_zero, sub_eq_add_neg, ← EReal.coe_neg,
    neg_neg] at hback
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot lambda))
    (.inl (EReal.coe_ne_top lambda))).mpr hback

/-- Shifted-sign form of `essentialGrowthBound_expShift`: `S.expShift (-r)` (which scales by
`exp (r t)`) shifts the essential growth bound by `+ r`. -/
theorem essentialGrowthBound_expShift_neg (S : StronglyContinuousSemigroup X) (r : ℝ) :
    (S.expShift (-r)).essentialGrowthBound = (r : EReal) + S.essentialGrowthBound := by
  rw [essentialGrowthBound_expShift, sub_eq_add_neg, ← EReal.coe_neg, neg_neg, add_comm]

private theorem essentialGrowthBound_similar_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).essentialGrowthBound ≤ S.essentialGrowthBound := by
  rw [S.essentialGrowthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  exact essentialGrowthBound_le_of_hasEssentialGrowthBound (hb.similar e)

/-- Similar semigroups have identical essential growth bounds. -/
@[simp]
theorem essentialGrowthBound_similar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).essentialGrowthBound = S.essentialGrowthBound := by
  refine le_antisymm (essentialGrowthBound_similar_le S e) ?_
  have hsymm : (S.similar e).similar e.symm = S := by ext t x; simp
  simpa only [hsymm] using essentialGrowthBound_similar_le (S.similar e) e.symm

end EssentialGrowthBoundCalculus

section SingleTimeEssentialGrowth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma hausdorffNoncompactness_pow_le (L : X →L[ℝ] X) {C : ℝ}
    (hL : L.hausdorffNoncompactness ≤ C) (n : ℕ) :
    (L ^ n).hausdorffNoncompactness ≤ C ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
    exact (ContinuousLinearMap.id ℝ X).hausdorffNoncompactness_le_opNorm.trans
      ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def]
    exact (L.hausdorffNoncompactness_comp_le (L ^ k)).trans <|
      mul_le_mul hL ih (ContinuousLinearMap.hausdorffNoncompactness_nonneg _)
        ((ContinuousLinearMap.hausdorffNoncompactness_nonneg L).trans hL)

variable [CompleteSpace X]

/-- On a complete normed space, a single-time Hausdorff noncompactness estimate
`(S.realOperator t₀).hausdorffNoncompactness ≤ exp (ω * t₀)` at `t₀ > 0` propagates to a global
essential growth bound `ω`. -/
theorem exists_hasEssentialGrowthBound_of_hausdorffNoncompactness_le_exp
    {S : StronglyContinuousSemigroup X} {t₀ ω : ℝ} (ht₀ : 0 < t₀)
    (h : (S.realOperator t₀).hausdorffNoncompactness ≤ Real.exp (ω * t₀)) :
    ∃ M : ℝ, S.HasEssentialGrowthBound ω M := by
  obtain ⟨ω₁, M₁, hb₁⟩ := S.existsGrowthBound
  set B : ℝ := M₁ * Real.exp (max ω₁ 0 * t₀)
  have hB_pos : 0 < B := mul_pos (zero_lt_one.trans_le hb₁.one_le) (Real.exp_pos _)
  set M : ℝ := B * Real.exp (max (-ω) 0 * t₀)
  refine ⟨M, fun t ht ↦ ?_⟩
  set n : ℕ := ⌊t / t₀⌋₊
  set r : ℝ := t - (n : ℝ) * t₀
  have hr_nn : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ ht₀).mp (Nat.floor_le (div_nonneg ht ht₀.le)))
  have hr_lt : r < t₀ := by
    have hmul : t < ((n : ℝ) + 1) * t₀ := (div_lt_iff₀ ht₀).mp (Nat.lt_floor_add_one (t / t₀))
    dsimp only [r]
    linarith
  have ht_decomp : t = r + (n : ℝ) * t₀ := by dsimp only [r]; ring
  have hr_bound : (S.realOperator r).hausdorffNoncompactness ≤ B :=
    (S.realOperator r).hausdorffNoncompactness_le_opNorm.trans
      (hb₁.norm_le_mul_exp_max_zero_mul_of_le hr_nn hr_lt.le)
  have hn_bound :
      (S.realOperator ((n : ℝ) * t₀)).hausdorffNoncompactness ≤ Real.exp (ω * (n : ℝ) * t₀) := by
    have hcoe : ((n • t₀.toNNReal : ℝ≥0) : ℝ) = (n : ℝ) * t₀ := by
      rw [NNReal.coe_nsmul, Real.coe_toNNReal t₀ ht₀.le, nsmul_eq_mul]
    have hS : S.realOperator ((n : ℝ) * t₀) = (S.realOperator t₀) ^ n := by
      rw [← hcoe, S.realOperator_coe, S.map_nsmul,
        ← S.realOperator_coe t₀.toNNReal, Real.coe_toNNReal t₀ ht₀.le]
    rw [hS]
    exact (hausdorffNoncompactness_pow_le (S.realOperator t₀) h n).trans_eq
      (by rw [← Real.exp_natCast_mul]; congr 1; ring)
  have hneg_omega : -ω * r ≤ max (-ω) 0 * t₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn).trans
      (mul_le_mul_of_nonneg_left hr_lt.le (le_max_right _ _))
  have hexp_split : Real.exp (ω * (n : ℝ) * t₀) = Real.exp (-ω * r) * Real.exp (ω * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [r]; ring
  calc (S.realOperator t).hausdorffNoncompactness
      = (S.realOperator (r + (n : ℝ) * t₀)).hausdorffNoncompactness := by rw [← ht_decomp]
    _ = ((S.realOperator r).comp (S.realOperator ((n : ℝ) * t₀))).hausdorffNoncompactness := by
        rw [S.realOperator_add r ((n : ℝ) * t₀) hr_nn (by positivity)]
    _ ≤ (S.realOperator r).hausdorffNoncompactness *
          (S.realOperator ((n : ℝ) * t₀)).hausdorffNoncompactness :=
        ContinuousLinearMap.hausdorffNoncompactness_comp_le _ _
    _ ≤ B * Real.exp (ω * (n : ℝ) * t₀) :=
        mul_le_mul hr_bound hn_bound (ContinuousLinearMap.hausdorffNoncompactness_nonneg _)
          hB_pos.le
    _ = (B * Real.exp (-ω * r)) * Real.exp (ω * t) := by rw [hexp_split]; ring
    _ ≤ (B * Real.exp (max (-ω) 0 * t₀)) * Real.exp (ω * t) := by gcongr

/-- On a complete normed space, `(S.realOperator t₀).hausdorffNoncompactness ≤ exp (ω * t₀)`
(`t₀ > 0`) implies `S.essentialGrowthBound ≤ ω`. -/
theorem essentialGrowthBound_le_of_hausdorffNoncompactness_le_exp
    {S : StronglyContinuousSemigroup X} {t₀ ω : ℝ} (ht₀ : 0 < t₀)
    (h : (S.realOperator t₀).hausdorffNoncompactness ≤ Real.exp (ω * t₀)) :
    S.essentialGrowthBound ≤ (ω : EReal) := by
  obtain ⟨M, hb⟩ := S.exists_hasEssentialGrowthBound_of_hausdorffNoncompactness_le_exp ht₀ h
  exact S.essentialGrowthBound_le_of_hasEssentialGrowthBound hb

/-- On a complete normed space, a bound `(S.realOperator t₀).hausdorffNoncompactness ≤ C` at
`t₀ > 0` with `0 < C` propagates to an essential growth bound with exponent `Real.log C / t₀`. -/
theorem exists_hasEssentialGrowthBound_of_hausdorffNoncompactness_le_const
    {S : StronglyContinuousSemigroup X} {t₀ C : ℝ} (ht₀ : 0 < t₀) (hC : 0 < C)
    (h : (S.realOperator t₀).hausdorffNoncompactness ≤ C) :
    ∃ M : ℝ, S.HasEssentialGrowthBound (Real.log C / t₀) M := by
  refine S.exists_hasEssentialGrowthBound_of_hausdorffNoncompactness_le_exp ht₀ ?_
  rwa [div_mul_cancel₀ _ ht₀.ne', Real.exp_log hC]

/-- Logarithmic upper bound on `S.essentialGrowthBound` from
`(S.realOperator t₀).hausdorffNoncompactness ≤ C` at `t₀ > 0` with `0 < C`. -/
theorem essentialGrowthBound_le_log_div_of_hausdorffNoncompactness_le
    {S : StronglyContinuousSemigroup X} {t₀ C : ℝ} (ht₀ : 0 < t₀) (hC : 0 < C)
    (h : (S.realOperator t₀).hausdorffNoncompactness ≤ C) :
    S.essentialGrowthBound ≤ ((Real.log C / t₀ : ℝ) : EReal) := by
  obtain ⟨M, hb⟩ :=
    S.exists_hasEssentialGrowthBound_of_hausdorffNoncompactness_le_const ht₀ hC h
  exact S.essentialGrowthBound_le_of_hasEssentialGrowthBound hb

/-- Exact logarithmic upper bound on `S.essentialGrowthBound` at `t₀ > 0` when
`0 < (S.realOperator t₀).hausdorffNoncompactness`. -/
theorem essentialGrowthBound_le_log_hausdorffNoncompactness_div
    {S : StronglyContinuousSemigroup X} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hpos : 0 < (S.realOperator t₀).hausdorffNoncompactness) :
    S.essentialGrowthBound ≤
      ((Real.log (S.realOperator t₀).hausdorffNoncompactness / t₀ : ℝ) : EReal) :=
  S.essentialGrowthBound_le_log_div_of_hausdorffNoncompactness_le ht₀ hpos le_rfl

/-- On a complete normed space, `(S.realOperator t₀).hausdorffNoncompactness < 1` at some `t₀ > 0`
implies `S.essentialGrowthBound < 0`. -/
theorem essentialGrowthBound_lt_zero_of_hausdorffNoncompactness_lt_one
    {S : StronglyContinuousSemigroup X} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hlt : (S.realOperator t₀).hausdorffNoncompactness < 1) :
    S.essentialGrowthBound < 0 := by
  set r : ℝ := max (S.realOperator t₀).hausdorffNoncompactness (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt_one : r < 1 := max_lt hlt (by norm_num)
  have hlog_neg : Real.log r / t₀ < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg hr_pos hr_lt_one) ht₀
  exact (S.essentialGrowthBound_le_log_div_of_hausdorffNoncompactness_le ht₀ hr_pos
    (le_max_left _ _)).trans_lt
    (by simpa only [EReal.coe_zero] using EReal.coe_lt_coe_iff.mpr hlog_neg)

omit [CompleteSpace X] in
private lemma exists_hausdorffNoncompactness_lt_one_of_tendsto_zero
    {S : StronglyContinuousSemigroup X}
    (htend : Filter.Tendsto (fun t : ℝ≥0 ↦ (S t).hausdorffNoncompactness) Filter.atTop (𝓝 0)) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ (S t₀).hausdorffNoncompactness < 1 := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨T + 1, add_pos_of_nonneg_of_pos T.coe_nonneg zero_lt_one,
    hT (T + 1) (le_add_right le_rfl)⟩

omit [CompleteSpace X] in
private lemma tendsto_hausdorffNoncompactness_zero_of_exists_neg_hasEssentialGrowthBound
    {S : StronglyContinuousSemigroup X}
    (h : ∃ ε > 0, ∃ M : ℝ, S.HasEssentialGrowthBound (-ε) M) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ (S t).hausdorffNoncompactness) Filter.atTop (𝓝 0) := by
  obtain ⟨ε, hε, M, hb⟩ := h
  refine squeeze_zero (g := fun t : ℝ≥0 ↦ M * Real.exp (-ε * (t : ℝ)))
    (fun t ↦ (S t).hausdorffNoncompactness_nonneg)
    (fun t ↦ by simpa only [S.realOperator_coe] using hb.bound (t : ℝ) t.coe_nonneg) ?_
  have hcoe : Filter.Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) Filter.atTop Filter.atTop :=
    NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id
  have hmul : Filter.Tendsto (fun x : ℝ ↦ ε * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hε
  have hexp : Filter.Tendsto (fun t : ℝ≥0 ↦ Real.exp (-ε * (t : ℝ))) Filter.atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hmul.comp hcoe)).congr fun t ↦ by
      simp only [Function.comp_apply, neg_mul]
  simpa only [mul_zero] using hexp.const_mul M

omit [CompleteSpace X] in
private lemma exists_neg_hasEssentialGrowthBound_of_essentialGrowthBound_lt_zero
    {S : StronglyContinuousSemigroup X} (hlt : S.essentialGrowthBound < 0) :
    ∃ ε > 0, ∃ M : ℝ, S.HasEssentialGrowthBound (-ε) M := by
  rcases eq_or_ne S.essentialGrowthBound ⊥ with hbot | hne_bot
  · exact ⟨1, zero_lt_one,
      S.exists_hasEssentialGrowthBound_of_essentialGrowthBound_lt
        (hbot ▸ EReal.bot_lt_coe (-1))⟩
  · have hne_top : S.essentialGrowthBound ≠ ⊤ := (hlt.trans (by simp)).ne
    set g : ℝ := S.essentialGrowthBound.toReal
    have hg_coe : (g : EReal) = S.essentialGrowthBound := EReal.coe_toReal hne_top hne_bot
    have hg_neg : g < 0 := by rwa [← EReal.coe_lt_coe_iff, hg_coe, EReal.coe_zero]
    refine ⟨-g / 2, by linarith,
      S.exists_hasEssentialGrowthBound_of_essentialGrowthBound_lt ?_⟩
    rw [← hg_coe, EReal.coe_lt_coe_iff]
    linarith

/-- Four-way characterization of `S.essentialGrowthBound < 0` on a complete normed space:
(1) `S.essentialGrowthBound < 0`; (2) existence of `ε > 0` and `M` with
`S.HasEssentialGrowthBound (-ε) M`; (3) `(S t).hausdorffNoncompactness → 0` as `t → ∞`;
(4) `∃ t₀ > 0, (S t₀).hausdorffNoncompactness < 1`. -/
theorem essentialGrowthBound_lt_zero_tfae (S : StronglyContinuousSemigroup X) :
    List.TFAE
      [ S.essentialGrowthBound < 0,
        ∃ ε > 0, ∃ M : ℝ, S.HasEssentialGrowthBound (-ε) M,
        Filter.Tendsto (fun t : ℝ≥0 ↦ (S t).hausdorffNoncompactness) Filter.atTop (𝓝 0),
        ∃ t₀ : ℝ≥0, 0 < t₀ ∧ (S t₀).hausdorffNoncompactness < 1 ] := by
  tfae_have 1 → 2 := exists_neg_hasEssentialGrowthBound_of_essentialGrowthBound_lt_zero
  tfae_have 2 → 3 := tendsto_hausdorffNoncompactness_zero_of_exists_neg_hasEssentialGrowthBound
  tfae_have 3 → 4 := exists_hausdorffNoncompactness_lt_one_of_tendsto_zero
  tfae_have 4 → 1 := by
    rintro ⟨t₀, ht₀, hlt⟩
    exact S.essentialGrowthBound_lt_zero_of_hausdorffNoncompactness_lt_one
      (NNReal.coe_pos.mpr ht₀) (by simpa only [S.realOperator_coe] using hlt)
  tfae_finish

/-- On a complete normed space, `S.essentialGrowthBound < 0` iff
`∃ t₀ > 0, (S.realOperator t₀).hausdorffNoncompactness < 1`. -/
theorem essentialGrowthBound_lt_zero_iff_exists_hausdorffNoncompactness_lt_one
    (S : StronglyContinuousSemigroup X) :
    S.essentialGrowthBound < 0 ↔
      ∃ t₀ : ℝ, 0 < t₀ ∧ (S.realOperator t₀).hausdorffNoncompactness < 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨t₀, ht₀, hlt⟩ ↦
    S.essentialGrowthBound_lt_zero_of_hausdorffNoncompactness_lt_one ht₀ hlt⟩
  obtain ⟨t₀, ht₀, hlt⟩ := (S.essentialGrowthBound_lt_zero_tfae.out 1 4).mp h
  exact ⟨(t₀ : ℝ), NNReal.coe_pos.mpr ht₀, by simpa only [S.realOperator_coe] using hlt⟩

/-- On a complete normed space, if `(S.realOperator t₀).hausdorffNoncompactness = 0` at some
`t₀ > 0`, then `S.essentialGrowthBound = ⊥`. -/
theorem essentialGrowthBound_eq_bot_of_hausdorffNoncompactness_eq_zero
    {S : StronglyContinuousSemigroup X} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hzero : (S.realOperator t₀).hausdorffNoncompactness = 0) :
    S.essentialGrowthBound = ⊥ := by
  rw [eq_bot_iff, le_bot_iff, EReal.eq_bot_iff_forall_lt]
  intro ω
  have hle : (S.realOperator t₀).hausdorffNoncompactness ≤ Real.exp ((ω - 1) * t₀) := by
    rw [hzero]
    exact (Real.exp_pos _).le
  exact (S.essentialGrowthBound_le_of_hausdorffNoncompactness_le_exp ht₀ hle).trans_lt
    (EReal.coe_lt_coe_iff.mpr (sub_one_lt ω))

/-- On a complete normed space, if `S.realOperator t₀` is compact at some nonnegative time
`t₀ ≥ 0`, then `S.essentialGrowthBound = ⊥`. -/
theorem essentialGrowthBound_eq_bot_of_isCompactOperator
    {S : StronglyContinuousSemigroup X} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hc : IsCompactOperator (S.realOperator t₀)) :
    S.essentialGrowthBound = ⊥ := by
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · have : FiniteDimensional ℝ X := by
      have h0 : IsCompactOperator (S (0 : ℝ≥0) : X → X) := by
        rw [← S.realOperator_coe 0, NNReal.coe_zero]
        exact hc
      exact (S.isCompactOperator_zero_iff_finiteDimensional).mp h0
    exact S.essentialGrowthBound_eq_bot_of_finiteDimensional
  · exact S.essentialGrowthBound_eq_bot_of_hausdorffNoncompactness_eq_zero ht₀_pos
      (ContinuousLinearMap.hausdorffNoncompactness_eq_zero_of_isCompactOperator hc)

/-- Every semigroup compact after `t₀` on a complete normed space has essential growth bound
`⊥`. -/
theorem IsCompactAfter.essentialGrowthBound_eq_bot {S : StronglyContinuousSemigroup X}
    {t₀ : ℝ≥0} (h : S.IsCompactAfter t₀) :
    S.essentialGrowthBound = ⊥ :=
  S.essentialGrowthBound_eq_bot_of_isCompactOperator (by linarith [t₀.coe_nonneg])
    (isCompactAfter_iff.mp h ((t₀ : ℝ) + 1) (lt_add_one (t₀ : ℝ)))

/-- Every eventually compact `C₀`-semigroup on a complete normed space has essential growth bound
`⊥`. -/
theorem IsEventuallyCompact.essentialGrowthBound_eq_bot {S : StronglyContinuousSemigroup X}
    (h : S.IsEventuallyCompact) :
    S.essentialGrowthBound = ⊥ := by
  obtain ⟨t₀, ht₀⟩ := isEventuallyCompact_iff.mp h
  exact ht₀.essentialGrowthBound_eq_bot

end SingleTimeEssentialGrowth

section CompactPerturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `T.realOperator t - S.realOperator t` is compact at time `t`, then `T.realOperator t` and
`S.realOperator t` have the same operator Hausdorff measure of noncompactness. -/
theorem hausdorffNoncompactness_realOperator_eq_of_isCompactOperator_sub
    {S T : StronglyContinuousSemigroup X} {t : ℝ}
    (hK : IsCompactOperator (T.realOperator t - S.realOperator t)) :
    (T.realOperator t).hausdorffNoncompactness = (S.realOperator t).hausdorffNoncompactness := by
  have heq : T.realOperator t = S.realOperator t + (T.realOperator t - S.realOperator t) := by
    abel
  rw [heq]
  exact (S.realOperator t).hausdorffNoncompactness_add_of_isCompactOperator hK

/-- If `T.realOperator t - S.realOperator t` is compact for all `t > 0`, then `T` and `S` share
the exact same essential growth bounds `(ω, M)`. -/
theorem hasEssentialGrowthBound_iff_of_isCompactOperator_sub
    {S T : StronglyContinuousSemigroup X}
    (hK : ∀ t : ℝ, 0 < t → IsCompactOperator (T.realOperator t - S.realOperator t))
    {ω M : ℝ} :
    T.HasEssentialGrowthBound ω M ↔ S.HasEssentialGrowthBound ω M := by
  have hchi : ∀ t : ℝ, 0 ≤ t →
      (T.realOperator t).hausdorffNoncompactness = (S.realOperator t).hausdorffNoncompactness := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [T.realOperator_zero, S.realOperator_zero]
    · exact hausdorffNoncompactness_realOperator_eq_of_isCompactOperator_sub (hK t ht_pos)
  simp only [hasEssentialGrowthBound_iff]
  exact ⟨fun h t ht ↦ hchi t ht ▸ h t ht, fun h t ht ↦ hchi t ht ▸ h t ht⟩

/-- **Webb–Voigt essential growth bound invariance**: if `T.realOperator t - S.realOperator t` is
compact for all `t > 0`, then `T.essentialGrowthBound = S.essentialGrowthBound`. -/
theorem essentialGrowthBound_eq_of_isCompactOperator_sub
    {S T : StronglyContinuousSemigroup X}
    (hK : ∀ t : ℝ, 0 < t → IsCompactOperator (T.realOperator t - S.realOperator t)) :
    T.essentialGrowthBound = S.essentialGrowthBound := by
  simp only [essentialGrowthBound_def,
    hasEssentialGrowthBound_iff_of_isCompactOperator_sub hK]

variable [CompleteSpace X]

/-- **Duhamel compact-perturbation lemma**: on a Banach space `X`, if `B : X →L[ℝ] X` is compact
and `T.realOperator t x = S.realOperator t x + ∫ s in Ioc 0 t, S.realOperator (t - s) ...`
(for `t ≥ 0` and all `x : X`), then `T.realOperator t - S.realOperator t` is compact. -/
theorem isCompactOperator_realOperator_sub_of_duhamel
    {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X} (hB : IsCompactOperator B)
    {t : ℝ} (ht : 0 ≤ t)
    (hduhamel : ∀ x : X, T.realOperator t x = S.realOperator t x +
      ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (T.realOperator s x))) :
    IsCompactOperator (T.realOperator t - S.realOperator t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [T.realOperator_zero, S.realOperator_zero, sub_self]
    exact isCompactOperator_zero
  · obtain ⟨ωT, MT, hbT⟩ := T.existsGrowthBound
    let R : ℝ := MT * Real.exp (max ωT 0 * t)
    let K₁ : Set X := closure (B '' Metric.closedBall (0 : X) R)
    have hK₁_compact : IsCompact K₁ :=
      (hB.totallyBounded_image_closedBall (f := (B : X →ₗ[ℝ] X)) R).closure.isCompact_of_isClosed
        isClosed_closure
    let Φ : ℝ × X → X := fun p ↦ S.realOperator (t - p.1) p.2
    have hΦ_cont : Continuous Φ := by
      rw [← continuousOn_univ]
      exact S.continuousOn_realOperator_apply
        (continuous_const.sub continuous_fst).continuousOn continuous_snd.continuousOn
    let K₂ : Set X := Φ '' (Set.Icc 0 t ×ˢ K₁)
    have hK₂_compact : IsCompact K₂ := (isCompact_Icc.prod hK₁_compact).image hΦ_cont
    have hK₂_chi : Metric.hausdorffNoncompactness K₂ = 0 :=
      Metric.hausdorffNoncompactness_eq_zero_of_totallyBounded hK₂_compact.totallyBounded
    have hconv_chi : Metric.hausdorffNoncompactness (convexHull ℝ K₂) = 0 := by
      rw [Metric.hausdorffNoncompactness_convexHull hK₂_compact.isBounded, hK₂_chi]
    have hK₃_compact : IsCompact (closure (convexHull ℝ K₂)) :=
      (Metric.hausdorffNoncompactness_eq_zero_iff_isCompact_closure
        (isBounded_convexHull.mpr hK₂_compact.isBounded)).mp hconv_chi
    have hK_compact : IsCompact (t • closure (convexHull ℝ K₂)) :=
      hK₃_compact.smul t
    have himg : (T.realOperator t - S.realOperator t) '' Metric.closedBall (0 : X) 1 ⊆
        t • closure (convexHull ℝ K₂) := by
      rintro _ ⟨x, hx, rfl⟩
      have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      let g : ℝ → X := fun s ↦ S.realOperator (t - s) (B (T.realOperator s x))
      have hg_cont : Continuous g := by
        rw [← continuousOn_univ]
        exact S.continuousOn_realOperator_apply
          (continuous_const.sub continuous_id).continuousOn
          (B.continuous.comp (T.continuous_realOperator_apply x)).continuousOn
      have hg_int : IntegrableOn g (Set.Ioc 0 t) volume :=
        (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hg_mem : ∀ s ∈ Set.Ioc 0 t, g s ∈ convexHull ℝ K₂ := fun s hs ↦ by
        refine subset_convexHull ℝ K₂ ?_
        refine ⟨(s, B (T.realOperator s x)), ⟨⟨hs.1.le, hs.2⟩, subset_closure ?_⟩, rfl⟩
        refine ⟨T.realOperator s x, ?_, rfl⟩
        rw [mem_closedBall_zero_iff]
        calc ‖T.realOperator s x‖
            ≤ ‖T.realOperator s‖ * ‖x‖ := (T.realOperator s).le_opNorm x
          _ ≤ ‖T.realOperator s‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
          _ = ‖T.realOperator s‖ := mul_one _
          _ ≤ R := hbT.norm_le_mul_exp_max_zero_mul_of_le hs.1.le hs.2
      have hvol0 : volume (Set.Ioc 0 t) ≠ 0 := by
        rw [Real.volume_Ioc, sub_zero]
        exact (ENNReal.ofReal_pos.mpr ht_pos).ne'
      have havg_mem : (⨍ s in Set.Ioc 0 t, g s ∂volume) ∈ closure (convexHull ℝ K₂) :=
        (convex_convexHull ℝ K₂).set_average_mem_closure hvol0 measure_Ioc_lt_top.ne
          (ae_restrict_of_forall_mem measurableSet_Ioc hg_mem) hg_int
      have hvol_real : volume.real (Set.Ioc 0 t) = t := by
        rw [Real.volume_real_Ioc_of_le ht_pos.le, sub_zero]
      have hdiff_eq : (T.realOperator t - S.realOperator t) x =
          t • (⨍ s in Set.Ioc 0 t, g s ∂volume) := by
        rw [setAverage_eq, hvol_real, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
          sub_apply, hduhamel x, add_sub_cancel_left]
      rw [hdiff_eq]
      exact Set.smul_mem_smul_set havg_mem
    exact (isCompactOperator_iff_totallyBounded_image_closedBall
      ((T.realOperator t - S.realOperator t : X →L[ℝ] X) : X →ₗ[ℝ] X) zero_lt_one).mpr
      (hK_compact.totallyBounded.subset himg)

/-- **Duhamel essential growth bound invariance**: on a Banach space `X`, if `B : X →L[ℝ] X` is
compact and `T` satisfies Duhamel's variation-of-parameters equation relative to `S` and `B`, then
`T.essentialGrowthBound = S.essentialGrowthBound`. -/
theorem essentialGrowthBound_eq_of_duhamel
    {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X} (hB : IsCompactOperator B)
    (hduhamel : ∀ t : ℝ, 0 ≤ t → ∀ x : X, T.realOperator t x = S.realOperator t x +
      ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (T.realOperator s x))) :
    T.essentialGrowthBound = S.essentialGrowthBound :=
  essentialGrowthBound_eq_of_isCompactOperator_sub fun t ht ↦
    isCompactOperator_realOperator_sub_of_duhamel hB ht.le (hduhamel t ht.le)

/-- **Webb–Voigt generator-perturbation compactness lemma**: on a Banach space `X`, if
`B : X →L[ℝ] X` is compact and `T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator`, then
`T.realOperator t - S.realOperator t` is compact for every `t ≥ 0`. -/
theorem isCompactOperator_realOperator_sub_of_generator_eq_vadd
    {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X} (hB : IsCompactOperator B)
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) {t : ℝ} (ht : 0 ≤ t) :
    IsCompactOperator (T.realOperator t - S.realOperator t) :=
  isCompactOperator_realOperator_sub_of_duhamel hB ht fun x ↦ by
    simpa only [S.duhamel_apply] using S.realOperator_eq_duhamel_of_generator_eq_vadd hgen x ht

/-- Compact generator perturbations leave the operator Hausdorff measure of noncompactness
invariant at every nonnegative time `t ≥ 0`. -/
theorem hausdorffNoncompactness_realOperator_eq_of_generator_eq_vadd
    {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X} (hB : IsCompactOperator B)
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) {t : ℝ} (ht : 0 ≤ t) :
    (T.realOperator t).hausdorffNoncompactness = (S.realOperator t).hausdorffNoncompactness :=
  hausdorffNoncompactness_realOperator_eq_of_isCompactOperator_sub
    (isCompactOperator_realOperator_sub_of_generator_eq_vadd hB hgen ht)

/-- **Webb–Voigt compact perturbation theorem**: on a Banach space `X`, if `B : X →L[ℝ] X` is
compact and `T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator`, then
`T.essentialGrowthBound = S.essentialGrowthBound`. -/
theorem essentialGrowthBound_eq_of_generator_eq_vadd
    {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X} (hB : IsCompactOperator B)
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) :
    T.essentialGrowthBound = S.essentialGrowthBound :=
  essentialGrowthBound_eq_of_isCompactOperator_sub fun _ ht ↦
    isCompactOperator_realOperator_sub_of_generator_eq_vadd hB hgen ht.le

/-- Existence of a perturbed `C₀`-semigroup generated by `B +ᵥ S.generator` with identical
essential growth bound when `B` is compact on a Banach space. -/
theorem exists_generator_eq_vadd_essentialGrowthBound_eq
    (S : StronglyContinuousSemigroup X) {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    {B : X →L[ℝ] X} (hB : IsCompactOperator B) :
    ∃ T : StronglyContinuousSemigroup X,
      T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator ∧
        T.HasGrowthBound (ω + M * ‖B‖) M ∧
        T.essentialGrowthBound = S.essentialGrowthBound := by
  obtain ⟨T, hgen, hbound⟩ := S.exists_generator_eq_vadd hb B
  exact ⟨T, hgen, hbound, essentialGrowthBound_eq_of_generator_eq_vadd hB hgen⟩

end CompactPerturbation

end StronglyContinuousSemigroup

section Witnesses

/-- Finite-dimensional witness: on `ℝ`, the identity semigroup has essential growth bound `⊥`
(strictly smaller than its uniform growth bound `0`). -/
theorem essentialGrowthBound_id_real :
    (StronglyContinuousSemigroup.id ℝ).essentialGrowthBound = ⊥ :=
  (StronglyContinuousSemigroup.id ℝ).essentialGrowthBound_eq_bot_of_finiteDimensional

private lemma not_finiteDimensional_lp_two_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite

/-- Infinite-dimensional witness: on `ℓ²(ℕ)`, the identity semigroup has essential growth bound
`0`. -/
theorem essentialGrowthBound_id_lp_two_nat :
    (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)).essentialGrowthBound = 0 :=
  StronglyContinuousSemigroup.essentialGrowthBound_id_of_not_finiteDimensional
    not_finiteDimensional_lp_two_nat

/-- Positive witness: `expShift (-1)` of `id` on `ℓ²(ℕ)` (`t ↦ exp t • id`) has strictly positive
essential growth bound `1`. -/
theorem essentialGrowthBound_expShift_neg_one_id_lp_two_nat :
    ((StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)).expShift (-1)).essentialGrowthBound =
      (1 : EReal) := by
  rw [StronglyContinuousSemigroup.essentialGrowthBound_expShift_neg,
    essentialGrowthBound_id_lp_two_nat, add_zero, EReal.coe_one]

/-- Negative witness: `expShift 1` of `id` on `ℓ²(ℕ)` (`t ↦ exp (-t) • id`) has strictly negative
essential growth bound `-1`. -/
theorem essentialGrowthBound_expShift_one_id_lp_two_nat :
    ((StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)).expShift 1).essentialGrowthBound =
      (-1 : EReal) := by
  rw [StronglyContinuousSemigroup.essentialGrowthBound_expShift,
    essentialGrowthBound_id_lp_two_nat, zero_sub]
  rfl

/-- Infinite-dimensional immediately compact witness: the diagonal multiplication semigroup
`m n = n + 1` on `ℓ²(ℕ)` has essential growth bound `⊥`. -/
theorem essentialGrowthBound_ofLpMultiplication_nat_eq_bot :
    (ContractionSemigroup.ofLpMultiplication (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup.essentialGrowthBound = ⊥ :=
  (ContractionSemigroup.ofLpMultiplication_nat_isImmediatelyCompact
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).isEventuallyCompact.essentialGrowthBound_eq_bot

private lemma le_growthBound_of_exp_le_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : StronglyContinuousSemigroup X} {r : ℝ}
    (hle : ∀ t : ℝ, 0 < t → Real.exp (r * t) ≤ ‖S.realOperator t‖) :
    (r : EReal) ≤ S.growthBound := by
  rw [StronglyContinuousSemigroup.growthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra! hω
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  set t : ℝ := (Real.log M + 1) / (r - ω)
  have ht_pos : 0 < t := div_pos (by positivity [Real.log_nonneg hb.one_le]) (sub_pos.mpr hω)
  have hbound := (hle t ht_pos).trans (hb.bound t ht_pos.le)
  have hmul_lt : 1 ≤ M * Real.exp ((ω - r) * t) := by
    calc (1 : ℝ) = Real.exp (-(r * t)) * Real.exp (r * t) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ Real.exp (-(r * t)) * (M * Real.exp (ω * t)) :=
          mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
      _ = M * (Real.exp (-(r * t)) * Real.exp (ω * t)) := by ring
      _ = M * Real.exp ((ω - r) * t) := by rw [← Real.exp_add]; congr 2; ring
  have hexp : (ω - r) * t = -(Real.log M + 1) := by
    dsimp only [t]
    have hne : r - ω ≠ 0 := (sub_pos.mpr hω).ne'
    field_simp [hne]
    ring
  rw [hexp, Real.exp_neg, Real.exp_add, Real.exp_log hM_pos, mul_inv_rev,
    mul_comm (Real.exp 1)⁻¹, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hmul_lt
  linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)]

/-- Separation between `essentialGrowthBound = ⊥` and `growthBound = -1` on `ℓ²(ℕ)` for the
diagonal multiplication semigroup `m n = n + 1`. -/
theorem growthBound_ofLpMultiplication_nat_eq_neg_one :
    (ContractionSemigroup.ofLpMultiplication (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup.growthBound = (-1 : EReal) := by
  let S := (ContractionSemigroup.ofLpMultiplication (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup
  refine le_antisymm ?_ ?_
  · have hb : S.HasGrowthBound (-1) 1 := by
      refine StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
      rw [one_mul, neg_one_mul]
      conv_lhs => rw [← Real.coe_toNNReal t ht, S.realOperator_coe]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
      refine lp.norm_le_of_forall_sum_le (by norm_num)
        (mul_nonneg (Real.exp_nonneg _) (norm_nonneg x)) fun s ↦ ?_
      simp only [ENNReal.toReal_ofNat]
      have hterm : ∀ i ∈ s,
          ‖S t.toNNReal x i‖ ^ (2 : ℝ) ≤ (Real.exp (-t) * ‖x i‖) ^ (2 : ℝ) := fun i _ ↦ by
        have happ : S t.toNNReal x i =
            Real.exp (-((t.toNNReal : ℝ) * ((i : ℝ) + 1))) * x i := by
          simp [S]
        rw [happ, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.coe_toNNReal t ht]
        have hexp : Real.exp (-(t * ((i : ℝ) + 1))) ≤ Real.exp (-t) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : t ≤ t * ((i : ℝ) + 1) := le_mul_of_one_le_right ht (by linarith)
          linarith
        exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
          (by norm_num)
      calc ∑ i ∈ s, ‖S t.toNNReal x i‖ ^ (2 : ℝ)
          ≤ ∑ i ∈ s, (Real.exp (-t) * ‖x i‖) ^ (2 : ℝ) := Finset.sum_le_sum hterm
        _ = (Real.exp (-t)) ^ (2 : ℝ) * ∑ i ∈ s, ‖x i‖ ^ (2 : ℝ) := by
            simp_rw [Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _), Finset.mul_sum]
        _ ≤ (Real.exp (-t)) ^ (2 : ℝ) * ‖x‖ ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (lp.sum_rpow_le_norm_rpow (by norm_num) x s) (by positivity)
        _ = (Real.exp (-t) * ‖x‖) ^ (2 : ℝ) :=
            (Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg x)).symm
    simpa only [EReal.coe_neg, EReal.coe_one] using
      StronglyContinuousSemigroup.growthBound_le_of_hasGrowthBound hb
  · have hge : ((-1 : ℝ) : EReal) ≤ S.growthBound := le_growthBound_of_exp_le_norm fun t ht ↦ by
      let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      have happly : S.realOperator t e₀ 0 = Real.exp (-t) := by
        rw [← Real.coe_toNNReal t ht.le, S.realOperator_coe]
        have happ := ContractionSemigroup.ofLpMultiplication_apply_apply_apply
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun n : ℕ ↦ (n : ℝ≥0) + 1) t.toNNReal e₀ 0
        simp [S, e₀, Real.coe_toNNReal t ht.le]
      calc Real.exp (-1 * t) = Real.exp (-t) := by ring_nf
        _ = ‖S.realOperator t e₀ 0‖ := by rw [happly, Real.norm_of_nonneg (Real.exp_nonneg _)]
        _ ≤ ‖S.realOperator t e₀‖ := lp.norm_apply_le_norm (by norm_num) _ 0
        _ ≤ ‖S.realOperator t‖ * ‖e₀‖ := (S.realOperator t).le_opNorm e₀
        _ = ‖S.realOperator t‖ := by rw [he₀_norm, mul_one]
    exact hge.trans_eq' (by simp)

private lemma lpTwo_rankOne_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    (((lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0).comp
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0)) x) i = if i = 0 then x 0 else 0 := by
  change (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) x)) i = _
  rw [lp.singleContinuousLinearMap_apply, lp.evalCLM_apply]
  by_cases hi : i = 0
  · subst hi; simp [lp.single_apply]
  · simp [lp.single_apply, hi]

/-- **Compact-perturbation separation witness on `ℓ²(ℕ)`**: perturbing `id.expShift 1`
(which has `ω_ess = ω₀ = -1`) by the rank-one compact operator `B = 2 P₀` (twice the orthogonal
coordinate projection onto the `0`-th coordinate) preserves the essential growth bound
`ω_ess(T) = -1 < 0`, while shifting the uniform growth bound strictly up to `ω₀(T) = 1 > 0`
(destroying uniform exponential stability). -/
theorem compact_perturbation_rankOne_essentialGrowthBound_lt_growthBound_lp_two_nat :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let P : X →L[ℝ] X :=
      (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0).comp
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0)
    let B : X →L[ℝ] X := (2 : ℝ) • P
    let S : StronglyContinuousSemigroup X := (StronglyContinuousSemigroup.id X).expShift 1
    let T : StronglyContinuousSemigroup X :=
      StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ X + B)
    IsCompactOperator B ∧
      T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator ∧
      T.essentialGrowthBound = (-1 : EReal) ∧
      T.growthBound = (1 : EReal) ∧
      ¬ T.IsUniformlyExponentiallyStable := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let P : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0).comp
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0)
  let B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := (2 : ℝ) • P
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (-1 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + B
  let S : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2) :=
    (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)).expShift 1
  let T : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2) :=
    StronglyContinuousSemigroup.ofBounded A
  have hB_apply : ∀ (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ),
      B x i = (2 : ℝ) * (if i = 0 then x 0 else 0) := fun x i ↦ by
    change ((2 : ℝ) • P x) i = _
    change (2 : ℝ) * P x i = _
    rw [lpTwo_rankOne_apply x i]
  have hB_rank :
      ((B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).HasFiniteRange := by
    change (B : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).range.FG
    have hle :
        (B : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).range ≤
          Submodule.span ℝ ({e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
      rintro _ ⟨x, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨(2 : ℝ) * x 0, ?_⟩
      ext i
      change ((2 : ℝ) * x 0) * (e₀ i) = B x i
      rw [hB_apply x i]
      by_cases hi : i = 0
      · subst hi
        have he0 : e₀ 0 = 1 := by simp [e₀]
        simp [he0]
      · have hei : e₀ i = 0 := by simp [e₀, hi]
        simp [hi, hei]
    have hfd_span :
        FiniteDimensional ℝ (Submodule.span ℝ ({e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e₀)
    have hfd_range :
        FiniteDimensional ℝ
          (B : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).range :=
      FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact (Submodule.fg_iff_finiteDimensional
      (B : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).range).mpr hfd_range
  have hB_comp : IsCompactOperator B := hB_rank.isCompactOperator
  have hgen : T.generator =
      (B : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) +ᵥ S.generator := by
    rw [StronglyContinuousSemigroup.ofBounded_generator,
      StronglyContinuousSemigroup.generator_expShift,
      StronglyContinuousSemigroup.id_generator_eq_zero]
    refine LinearPMap.ext ?_ ?_
    · simp [LinearPMap.vadd_domain]
    · intro x hx1 hx2
      simp only [LinearPMap.vadd_apply, LinearPMap.subScalar_apply]
      have h0 :
          ((0 : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ⟨x, by simp⟩) = 0 := rfl
      rw [h0]
      change A x = B x + (0 - (1 : ℝ) • x)
      simp only [A, zero_sub, neg_smul, one_smul]
      abel_nf
      simp [add_comm]
  have hTess : T.essentialGrowthBound = (-1 : EReal) := by
    rw [StronglyContinuousSemigroup.essentialGrowthBound_eq_of_generator_eq_vadd hB_comp hgen]
    exact essentialGrowthBound_expShift_one_id_lp_two_nat
  have hA_apply : ∀ (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ),
      A x i = -x i + 2 * (if i = 0 then x 0 else 0) := fun x i ↦ by
    change ((-1 : ℝ) • x + B x) i = _
    change (-1 : ℝ) * x i + B x i = _
    rw [hB_apply x i]
    ring
  have hA_norm : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) fun s ↦ ?_
    simp only [ENNReal.toReal_ofNat]
    have hterm : ∀ i ∈ s, ‖A x i‖ ^ (2 : ℝ) = ‖x i‖ ^ (2 : ℝ) := fun i _ ↦ by
      rw [hA_apply x i]
      by_cases hi : i = 0
      · subst hi; simp [show -x 0 + 2 * x 0 = x 0 by ring]
      · simp [hi]
    rw [Finset.sum_congr rfl hterm]
    exact lp.sum_rpow_le_norm_rpow (by norm_num) x s
  have hT_growth_le : T.growthBound ≤ (1 : EReal) :=
    (StronglyContinuousSemigroup.growthBound_ofBounded_le A).trans
      (by simpa only [EReal.coe_one] using EReal.coe_le_coe_iff.mpr hA_norm)
  have hAe₀ : A e₀ = e₀ := by
    ext i
    rw [hA_apply e₀ i]
    by_cases hi : i = 0
    · subst hi
      have he0 : e₀ 0 = 1 := by simp [e₀]
      simp [he0]; ring
    · have hei : e₀ i = 0 := by simp [e₀, hi]
      simp [hi, hei]
  have hTe₀ : ∀ t : ℝ, 0 ≤ t → T.realOperator t e₀ = Real.exp t • e₀ := fun t ht ↦ by
    have hpow : ∀ n : ℕ, ((t • A) ^ n) e₀ = (t ^ n) • e₀ := fun n ↦ by
      induction n with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ k ih =>
          rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
            hAe₀, map_smul, ih, smul_smul, ← pow_succ']
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg A ht]
    have heval := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
      (ContinuousLinearMap.apply ℝ (lp (fun _ : ℕ ↦ ℝ) 2) e₀)
      (ContinuousLinearMap.continuous _)
    have hscalar := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).smul_const e₀
    rw [← Real.exp_eq_exp_ℝ] at hscalar
    refine heval.unique (hscalar.congr_fun fun n ↦ ?_)
    change (((n.factorial : ℝ)⁻¹ • (t • A) ^ n) e₀) = ((n.factorial : ℝ)⁻¹ • t ^ n) • e₀
    rw [smul_apply, hpow n, smul_smul, smul_eq_mul]
  have hge : ((1 : ℝ) : EReal) ≤ T.growthBound := le_growthBound_of_exp_le_norm fun t ht ↦ by
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    calc Real.exp (1 * t) = Real.exp t := by rw [one_mul]
      _ = ‖Real.exp t • e₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), he₀_norm, mul_one]
      _ = ‖T.realOperator t e₀‖ := by rw [hTe₀ t ht.le]
      _ ≤ ‖T.realOperator t‖ * ‖e₀‖ := (T.realOperator t).le_opNorm e₀
      _ = ‖T.realOperator t‖ := by rw [he₀_norm, mul_one]
  have hT_growth_ge : (1 : EReal) ≤ T.growthBound := hge.trans_eq' (by simp)
  have hT_growth : T.growthBound = (1 : EReal) := le_antisymm hT_growth_le hT_growth_ge
  have hnot_stab : ¬ T.IsUniformlyExponentiallyStable := by
    rw [StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
      hT_growth]
    exact not_lt_of_ge (by simp)
  exact ⟨hB_comp, hgen, hTess, hT_growth, hnot_stab⟩

end Witnesses

end TauCeti.Semigroups

end
