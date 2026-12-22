module

public import PaperLib.Probability.SublinearExpectation.Independence

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-!
# Maximal Distributions, Topological Product Realizations, and Empirical Fixed-Point Invariance

This module develops Peng's maximal distributions on compact real intervals `[a, b]` over the
Banach algebra `Ω →ᵇ ℝ` of bounded continuous observables, point-to-interval distance calculus
(`sublinearDistIcc`), canonical interval and Tychonoff infinite-product topological realizations
(`Set.Icc a b →ᵇ ℝ` and `(ℕ → Set.Icc a b) →ᵇ ℝ`), Minkowski reproductive stability (`add` and
`smul_of_nonneg`), and the exact empirical-mean fixed-point theorem for both finite
(`IsFinSeqSublinearIndep`) and countable (`IsSeqSublinearIndep`) sequentially sublinearly
independent maximal families.

## Main declarations

* `ProbabilityTheory.maximalExpectation`, `ProbabilityTheory.IsMaximalDistributed`,
  `ProbabilityTheory.sublinearDistIcc`: maximal interval expectation, maximal distribution
  predicate on `Ω →ᵇ ℝ`, and orthogonal-hinge point-to-interval distance.
* `ProbabilityTheory.iccMaximalSpaceExp`, `ProbabilityTheory.iccSubtypeValBCF`,
  `ProbabilityTheory.iccSeqMaximalExp`, `ProbabilityTheory.coordIccBCF`,
  `ProbabilityTheory.isSeqSublinearIndep_coordIccBCF`: canonical compact interval and Tychonoff
  product sublinear expectation realizations.
* `ProbabilityTheory.IsMaximalDistributed.smul_of_nonneg`,
  `ProbabilityTheory.IsMaximalDistributed.add`,
  `ProbabilityTheory.bcfEmpiricalMean`,
  `ProbabilityTheory.IsFinSeqSublinearIndep.isMaximalDistributed_empiricalMean`,
  `ProbabilityTheory.IsSeqSublinearIndep.isMaximalDistributed_empiricalMean`,
  `ProbabilityTheory.exists_not_isMaximalDistributed`: Minkowski reproductive stability, finite and
  countable empirical fixed-point invariance, and non-tautology witness.
-/

public section

open Set
open scoped BoundedContinuousFunction NNReal Pointwise

namespace ProbabilityTheory

/-! ### 1. Maximal distributions on `Ω →ᵇ ℝ` and point-to-interval distance -/

section MaximalAndDistIcc
variable {Ω : Type*} [TopologicalSpace Ω]

/-- **Maximal expectation** `sup_{v ∈ [a, b]} φ(v)` on `ℝ →ᵇ ℝ` over `[a, b]`. -/
noncomputable def maximalExpectation (a b : ℝ) (φ : ℝ →ᵇ ℝ) : ℝ := sSup ((⇑φ) '' Set.Icc a b)

/-- Definitional equation unfolding `maximalExpectation a b` as a supremum over `Set.Icc a b`. -/
theorem maximalExpectation_def (a b : ℝ) :
    maximalExpectation a b = fun φ : ℝ →ᵇ ℝ ↦ sSup ((⇑φ) '' Set.Icc a b) := by rfl

/-- Evaluation of `maximalExpectation a b` at `φ : ℝ →ᵇ ℝ` as `sSup ((⇑φ) '' Set.Icc a b)`. -/
@[simp, grind =] theorem maximalExpectation_apply (a b : ℝ) (φ : ℝ →ᵇ ℝ) :
    maximalExpectation a b φ = sSup ((⇑φ) '' Set.Icc a b) := by rfl

/-- **Maximal distribution predicate** on `[a, b]` for `X : Ω →ᵇ ℝ`:
`ε (φ.compContinuous X.toContinuousMap) = sup_{v ∈ [a, b]} φ(v)` for all `φ : ℝ →ᵇ ℝ`. -/
def IsMaximalDistributed (ε : (Ω →ᵇ ℝ) → ℝ) (a b : ℝ) (X : Ω →ᵇ ℝ) : Prop :=
  ∀ φ : ℝ →ᵇ ℝ, ε (φ.compContinuous X.toContinuousMap) = maximalExpectation a b φ

/-- Definitional equation unfolding `IsMaximalDistributed ε a b X`. -/
theorem isMaximalDistributed_def (ε : (Ω →ᵇ ℝ) → ℝ) (a b : ℝ) (X : Ω →ᵇ ℝ) :
    IsMaximalDistributed ε a b X =
      (∀ φ : ℝ →ᵇ ℝ, ε (φ.compContinuous X.toContinuousMap) = maximalExpectation a b φ) := by rfl

/-- `X` is maximally distributed on `[a, b]` iff its induced sublinear distribution equals
`maximalExpectation a b`. -/
@[simp, grind =] theorem isMaximalDistributed_iff {ε : (Ω →ᵇ ℝ) → ℝ} {a b : ℝ} {X : Ω →ᵇ ℝ} :
    IsMaximalDistributed ε a b X ↔ sublinearDist ε X.toContinuousMap = maximalExpectation a b :=
  ⟨fun h ↦ funext fun φ ↦ (sublinearDist_apply ε X.toContinuousMap φ).trans (h φ),
   fun h φ ↦ (sublinearDist_apply ε X.toContinuousMap φ).symm.trans (congr_fun h φ)⟩

/-- Pointwise evaluation of a maximally distributed observable on a bounded continuous test
function `φ : ℝ →ᵇ ℝ`. -/
theorem IsMaximalDistributed.compContinuous_eq {ε : (Ω →ᵇ ℝ) → ℝ} {a b : ℝ} {X : Ω →ᵇ ℝ}
    (hX : IsMaximalDistributed ε a b X) (φ : ℝ →ᵇ ℝ) :
    ε (φ.compContinuous X.toContinuousMap) = maximalExpectation a b φ := hX φ

/-- Conjugate lower expectation formula `lowerExpectation ε (φ ∘ X) = sInf (φ '' Set.Icc a b)` for
a maximally distributed observable `X : Ω →ᵇ ℝ` on `[a, b]` (`a ≤ b`). -/
theorem IsMaximalDistributed.lowerExpectation_comp_eq_sInf {ε : (Ω →ᵇ ℝ) → ℝ} {a b : ℝ}
    (hab : a ≤ b) {X : Ω →ᵇ ℝ} (hX : IsMaximalDistributed ε a b X) (φ : ℝ →ᵇ ℝ) :
    lowerExpectation ε (φ.compContinuous X.toContinuousMap) = sInf ((⇑φ) '' Set.Icc a b) := by
  have hneg : -(φ.compContinuous X.toContinuousMap) = (-φ).compContinuous X.toContinuousMap := by
    ext; rfl
  rw [lowerExpectation_apply, hneg, hX (-φ), maximalExpectation_apply,
    show (⇑(-φ)) '' Set.Icc a b = -((⇑φ) '' Set.Icc a b) by
      rw [FunLike.coe_neg, ← Set.image_neg_eq_neg, ← Set.image_comp]; rfl,
    csSup_neg ((Set.nonempty_Icc.mpr hab).image _) (φ.isBounded_image _).bddBelow, neg_neg]

private def clampIdBCF (M : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun v : ℝ ↦ max (-|M|) (min |M| v))
    (continuous_const.max (continuous_const.min continuous_id)) |M|
    (fun _v ↦ (Real.norm_eq_abs _).trans_le
      (abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg M)) (min_le_left _ _)⟩))

private lemma clampIdBCF_eq_of_abs_le {M v : ℝ} (hv : |v| ≤ |M|) : clampIdBCF M v = v := by
  rcases abs_le.mp hv with ⟨hl, hu⟩; simp [clampIdBCF, min_eq_right hu, max_eq_right hl]

/-- Every observable `X : Ω →ᵇ ℝ` maximally distributed on `[a, b]` (`a ≤ b`) has upper mean
`ε X = b`. -/
theorem IsMaximalDistributed.apply_eq {ε : (Ω →ᵇ ℝ) → ℝ} {a b : ℝ} (hab : a ≤ b)
    {X : Ω →ᵇ ℝ} (hX : IsMaximalDistributed ε a b X) : ε X = b := by
  let M : ℝ := max ‖X‖ (max |a| |b|)
  have hX_eq : (clampIdBCF M).compContinuous X.toContinuousMap = X := by
    ext ω
    have hnorm : |X ω| ≤ ‖X‖ := by simpa [Real.norm_eq_abs] using X.norm_coe_le_norm ω
    exact clampIdBCF_eq_of_abs_le (hnorm.trans ((le_max_left _ _).trans (le_abs_self M)))
  have hmem : ∀ v ∈ Set.Icc a b, clampIdBCF M v = v := fun v hv ↦ clampIdBCF_eq_of_abs_le
    ((abs_le.mpr ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hv.1),
      hv.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩).trans
      ((le_max_right ‖X‖ _).trans (le_abs_self M)))
  rw [← hX_eq, hX (clampIdBCF M), maximalExpectation_apply]
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hab).image _)
      fun _ ⟨v, hv, hr⟩ ↦ hr ▸ (hmem v hv).trans_le hv.2) ?_
  have hb_le : clampIdBCF M b ≤ sSup ((⇑(clampIdBCF M)) '' Set.Icc a b) :=
    le_csSup ((clampIdBCF M).isBounded_image _).bddAbove ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  rwa [hmem b ⟨hab, le_rfl⟩] at hb_le

/-- Every observable `X : Ω →ᵇ ℝ` maximally distributed on `[a, b]` (`a ≤ b`) has conjugate lower
mean `lowerExpectation ε X = a`. -/
theorem IsMaximalDistributed.lowerExpectation_eq {ε : (Ω →ᵇ ℝ) → ℝ} {a b : ℝ} (hab : a ≤ b)
    {X : Ω →ᵇ ℝ} (hX : IsMaximalDistributed ε a b X) : lowerExpectation ε X = a := by
  have hneg : IsMaximalDistributed ε (-b) (-a) (-X) := fun φ ↦ by
    let φn : ℝ →ᵇ ℝ := φ.compContinuous ⟨Neg.neg, continuous_neg⟩
    have hc : φ.compContinuous (-X).toContinuousMap = φn.compContinuous X.toContinuousMap := by
      ext; rfl
    rw [hc, hX φn, maximalExpectation_apply, maximalExpectation_apply]
    congr 1; ext r; simp only [φn, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk, mem_image, mem_Icc]
    exact ⟨fun ⟨v, ⟨hv1, hv2⟩, hr⟩ ↦ ⟨-v, ⟨by linarith, by linarith⟩, hr⟩,
      fun ⟨w, ⟨hw1, hw2⟩, hr⟩ ↦ ⟨-w, ⟨by linarith, by linarith⟩, by simpa using hr⟩⟩
  rw [lowerExpectation_apply, hneg.apply_eq (neg_le_neg hab), neg_neg]

/-- **Point-to-interval distance** `max (x - b) (max (a - x) 0)` to `[a, b]`. -/
def sublinearDistIcc (a b x : ℝ) : ℝ := max (x - b) (max (a - x) 0)

/-- Definitional equation unfolding `sublinearDistIcc a b`. -/
theorem sublinearDistIcc_def (a b : ℝ) :
    sublinearDistIcc a b = fun x ↦ max (x - b) (max (a - x) 0) := by rfl

/-- Pointwise evaluation of `sublinearDistIcc a b x` as `max (x - b) (max (a - x) 0)`. -/
@[simp, grind =] theorem sublinearDistIcc_apply (a b x : ℝ) :
    sublinearDistIcc a b x = max (x - b) (max (a - x) 0) := by rfl

/-- Continuity of `sublinearDistIcc a b` on `ℝ`. -/
theorem continuous_sublinearDistIcc (a b : ℝ) : Continuous (sublinearDistIcc a b) := by
  rw [sublinearDistIcc_def]
  exact (continuous_id.sub continuous_const).max
    ((continuous_const.sub continuous_id).max continuous_const)

/-- Nonnegativity `0 ≤ sublinearDistIcc a b x`. -/
theorem sublinearDistIcc_nonneg (a b x : ℝ) : 0 ≤ sublinearDistIcc a b x :=
  (le_max_right (a - x) 0).trans (le_max_right (x - b) _)

/-- For `a ≤ b`, `sublinearDistIcc a b x = max (x - b) 0 + max (a - x) 0`. -/
theorem sublinearDistIcc_eq_add {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    sublinearDistIcc a b x = max (x - b) 0 + max (a - x) 0 := by
  rw [sublinearDistIcc_apply]; rcases le_or_gt x a with hxa | hax
  · have hxb : x - b ≤ 0 := by linarith
    have hax0 : 0 ≤ a - x := by linarith
    rw [max_eq_left hax0, max_eq_right (hxb.trans hax0), max_eq_right hxb, zero_add]
  · rw [max_eq_right (show a - x ≤ 0 by linarith), add_zero]

/-- For `a ≤ b`, `sublinearDistIcc a b x = 0 ↔ x ∈ Set.Icc a b`. -/
theorem sublinearDistIcc_eq_zero_iff {a b : ℝ} (hab : a ≤ b) {x : ℝ} :
    sublinearDistIcc a b x = 0 ↔ x ∈ Set.Icc a b := by
  rw [sublinearDistIcc_eq_add hab, Set.mem_Icc]
  refine ⟨fun h ↦ ?_, fun ⟨hax, hxb⟩ ↦ by
    rw [max_eq_right (by linarith), max_eq_right (by linarith), add_zero]⟩
  have hx1 : x - b ≤ 0 := (le_max_left (x - b) 0).trans (by linarith [le_max_right (a - x) 0])
  have hx2 : a - x ≤ 0 := (le_max_left (a - x) 0).trans (by linarith [le_max_right (x - b) 0])
  exact ⟨by linarith, by linarith⟩

/-- Distance from `x` to its clamping `max a (min b x) ∈ [a, b]` (`a ≤ b`) equals
`sublinearDistIcc a b x`. -/
theorem abs_sub_clamp_eq_sublinearDistIcc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    |x - max a (min b x)| = sublinearDistIcc a b x := by
  rw [sublinearDistIcc_eq_add hab]; rcases lt_or_ge x a with hxa | hax
  · rw [min_eq_right (hxa.le.trans hab), max_eq_left hxa.le, abs_of_neg (by linarith),
      max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_or_gt x b with hxb | hbx
    · rw [min_eq_right hxb, max_eq_right hax, sub_self, abs_zero, max_eq_right (by linarith),
        max_eq_right (by linarith), add_zero]
    · rw [min_eq_left hbx.le, max_eq_right hab, abs_of_pos (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith), add_zero]

/-- Orthogonal hinge square decomposition `(sublinearDistIcc a b x) ^ 2 = max (x - b) 0 ^ 2 +
max (a - x) 0 ^ 2` when `a ≤ b`. -/
theorem sublinearDistIcc_sq_eq_add_sq {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    (sublinearDistIcc a b x) ^ 2 = max (x - b) 0 ^ 2 + max (a - x) 0 ^ 2 := by
  rw [sublinearDistIcc_eq_add hab]
  have horth : max (x - b) 0 * max (a - x) 0 = 0 := by
    rcases le_or_gt x b with hxb | hbx
    · rw [max_eq_right (show x - b ≤ 0 by linarith), zero_mul]
    · rw [max_eq_right (show a - x ≤ 0 by linarith), mul_zero]
  nlinarith [horth]

end MaximalAndDistIcc

/-! ### 2. Topological realizations and reproductive stability of maximal laws -/

private lemma isSublinearExpectation_sSup_image_bcf {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : s.Nonempty) :
    IsSublinearExpectation (1 : α →ᵇ ℝ) (fun Z : α →ᵇ ℝ ↦ sSup ((⇑Z) '' s)) := by
  let evalP (ω : α) : (α →ᵇ ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (BoundedContinuousFunction.evalCLM ℝ ω).toLinearMap (fun Z hZ ↦ hZ ω)
  let 𝓜 : Set ((α →ᵇ ℝ) →ₚ[ℝ] ℝ) := evalP '' s
  have heq : (fun Z : α →ᵇ ℝ ↦ sSup ((⇑Z) '' s)) = upperLinearEnvelope 𝓜 := by
    ext Z; rw [upperLinearEnvelope_apply]; congr 1; ext r
    exact ⟨fun ⟨ω, hω, h⟩ ↦ ⟨evalP ω, ⟨ω, hω, rfl⟩, h⟩, fun ⟨_, ⟨ω, hω, rfl⟩, h⟩ ↦ ⟨ω, hω, h⟩⟩
  exact heq ▸ isSublinearExpectation_upperLinearEnvelope (hs.image evalP)
    (by rintro _ ⟨ω, _, rfl⟩; rfl)
    (fun Z ↦ ⟨‖Z‖, by rintro _ ⟨_, ⟨ω, _, rfl⟩, rfl⟩; exact Z.apply_le_norm ω⟩)

section MaximalReproductive

/-- Attainment of `maximalExpectation a b φ` on `Set.Icc a b` when `a ≤ b`. -/
theorem exists_mem_Icc_eq_maximalExpectation {a b : ℝ} (hab : a ≤ b) (φ : ℝ →ᵇ ℝ) :
    ∃ v ∈ Set.Icc a b, φ v = maximalExpectation a b φ := by
  obtain ⟨v, hv, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) φ.continuous.continuousOn
  exact ⟨v, hv, le_antisymm (le_csSup (φ.isBounded_image _).bddAbove ⟨v, hv, rfl⟩)
    (csSup_le ((Set.nonempty_Icc.mpr hab).image _) fun _ ⟨w, hw, hr⟩ ↦ hr ▸ hmax hw)⟩

/-- For `a ≤ b`, `maximalExpectation a b` is a sublinear expectation on `(ℝ →ᵇ ℝ, 1)`. -/
theorem isSublinearExpectation_maximalExpectation {a b : ℝ} (hab : a ≤ b) :
    IsSublinearExpectation (1 : ℝ →ᵇ ℝ) (maximalExpectation a b) := by
  rw [maximalExpectation_def]
  exact isSublinearExpectation_sSup_image_bcf (Set.nonempty_Icc.mpr hab)

/-- Conjugate lower expectation of `maximalExpectation a b` equals `sInf (φ '' Set.Icc a b)`
when `a ≤ b`. -/
theorem lowerExpectation_maximalExpectation_apply {a b : ℝ} (hab : a ≤ b) (φ : ℝ →ᵇ ℝ) :
    lowerExpectation (maximalExpectation a b) φ = sInf ((⇑φ) '' Set.Icc a b) := by
  rw [lowerExpectation_apply, maximalExpectation_apply,
    show (⇑(-φ)) '' Set.Icc a b = -((⇑φ) '' Set.Icc a b) by
      rw [FunLike.coe_neg, ← Set.image_neg_eq_neg, ← Set.image_comp]; rfl,
    csSup_neg ((Set.nonempty_Icc.mpr hab).image _) (φ.isBounded_image _).bddBelow, neg_neg]

/-- Canonical upper expectation `Z ↦ sSup (Set.range Z)` on `Set.Icc a b →ᵇ ℝ`. -/
noncomputable def iccMaximalSpaceExp (a b : ℝ) (Z : Set.Icc a b →ᵇ ℝ) : ℝ := sSup (Set.range Z)

/-- Definitional equation unfolding `iccMaximalSpaceExp a b`. -/
theorem iccMaximalSpaceExp_def (a b : ℝ) :
    iccMaximalSpaceExp a b = fun Z : Set.Icc a b →ᵇ ℝ ↦ sSup (Set.range Z) := by rfl

/-- Evaluation of `iccMaximalSpaceExp a b` at `Z` as `sSup (Set.range Z)`. -/
@[simp, grind =] theorem iccMaximalSpaceExp_apply (a b : ℝ) (Z : Set.Icc a b →ᵇ ℝ) :
    iccMaximalSpaceExp a b Z = sSup (Set.range Z) := by rfl

/-- For `a ≤ b` (including `a < b`), `iccMaximalSpaceExp a b` is a genuine sublinear expectation
on `(Set.Icc a b →ᵇ ℝ, 1)`. -/
theorem isSublinearExpectation_iccMaximalSpaceExp {a b : ℝ} (hab : a ≤ b) :
    IsSublinearExpectation (1 : Set.Icc a b →ᵇ ℝ) (iccMaximalSpaceExp a b) := by
  have hne : (Set.univ : Set (Set.Icc a b)).Nonempty := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, trivial⟩
  simpa only [iccMaximalSpaceExp_def, Set.image_univ] using
    isSublinearExpectation_sSup_image_bcf hne

/-- Coordinate inclusion `v ↦ v.val` as a bounded continuous observable in `Set.Icc a b →ᵇ ℝ`. -/
noncomputable def iccSubtypeValBCF (a b : ℝ) : Set.Icc a b →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨Subtype.val, continuous_subtypeVal⟩

/-- Definitional equation unfolding the coercion of `iccSubtypeValBCF a b` to `Subtype.val`. -/
theorem iccSubtypeValBCF_def (a b : ℝ) :
    (iccSubtypeValBCF a b : Set.Icc a b → ℝ) = Subtype.val := by rfl

/-- Pointwise evaluation of `iccSubtypeValBCF a b` at `v : Set.Icc a b` as `v.val`. -/
@[simp, grind =] theorem iccSubtypeValBCF_apply (a b : ℝ) (v : Set.Icc a b) :
    iccSubtypeValBCF a b v = v.val := by rfl

/-- Canonical realization of `maximalExpectation a b` (`a ≤ b`) on `Set.Icc a b →ᵇ ℝ`: under the
sublinear expectation `iccMaximalSpaceExp a b`, `iccSubtypeValBCF a b` is maximally distributed on
`[a, b]`. -/
theorem isMaximalDistributed_iccSubtypeValBCF {a b : ℝ} (hab : a ≤ b) :
    IsSublinearExpectation (1 : Set.Icc a b →ᵇ ℝ) (iccMaximalSpaceExp a b) ∧
      IsMaximalDistributed (iccMaximalSpaceExp a b) a b (iccSubtypeValBCF a b) := by
  refine ⟨isSublinearExpectation_iccMaximalSpaceExp hab, fun φ ↦ ?_⟩
  rw [iccMaximalSpaceExp_apply, maximalExpectation_apply]; congr 1; ext r
  exact ⟨fun ⟨⟨v, hv⟩, h⟩ ↦ ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv⟩, h⟩⟩

/-- Canonical product upper expectation `Z ↦ sSup (Set.range Z)` on `(ℕ → Set.Icc a b) →ᵇ ℝ`. -/
noncomputable def iccSeqMaximalExp (a b : ℝ) (Z : (ℕ → Set.Icc a b) →ᵇ ℝ) : ℝ := sSup (Set.range Z)

/-- Definitional equation unfolding `iccSeqMaximalExp a b`. -/
theorem iccSeqMaximalExp_def (a b : ℝ) :
    iccSeqMaximalExp a b = fun Z : (ℕ → Set.Icc a b) →ᵇ ℝ ↦ sSup (Set.range Z) := by rfl

/-- Evaluation of `iccSeqMaximalExp a b` at `Z` as `sSup (Set.range Z)`. -/
@[simp, grind =] theorem iccSeqMaximalExp_apply (a b : ℝ) (Z : (ℕ → Set.Icc a b) →ᵇ ℝ) :
    iccSeqMaximalExp a b Z = sSup (Set.range Z) := by rfl

/-- For `a ≤ b` (including `a < b`), `iccSeqMaximalExp a b` is a genuine sublinear expectation on
`((ℕ → Set.Icc a b) →ᵇ ℝ, 1)`. -/
theorem isSublinearExpectation_iccSeqMaximalExp {a b : ℝ} (hab : a ≤ b) :
    IsSublinearExpectation (1 : (ℕ → Set.Icc a b) →ᵇ ℝ) (iccSeqMaximalExp a b) := by
  have hne : (Set.univ : Set (ℕ → Set.Icc a b)).Nonempty :=
    ⟨fun _ ↦ ⟨a, Set.left_mem_Icc.mpr hab⟩, trivial⟩
  simpa only [iccSeqMaximalExp_def, Set.image_univ] using
    isSublinearExpectation_sSup_image_bcf hne

/-- `i`-th coordinate projection `ω ↦ (ω i).val` in `(ℕ → Set.Icc a b) →ᵇ ℝ`. -/
noncomputable def coordIccBCF (a b : ℝ) (i : ℕ) : (ℕ → Set.Icc a b) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun ω : ℕ → Set.Icc a b ↦ (ω i).val, continuous_subtypeVal.comp (continuous_apply i)⟩

/-- Definitional equation unfolding the coercion of `coordIccBCF a b i`. -/
theorem coordIccBCF_def (a b : ℝ) (i : ℕ) :
    (coordIccBCF a b i : (ℕ → Set.Icc a b) → ℝ) = fun ω ↦ (ω i).val := by rfl

/-- Pointwise evaluation of `coordIccBCF a b i` at `ω : ℕ → Set.Icc a b` as `(ω i).val`. -/
@[simp, grind =] theorem coordIccBCF_apply (a b : ℝ) (i : ℕ) (ω : ℕ → Set.Icc a b) :
    coordIccBCF a b i ω = (ω i).val := by rfl

/-- On the Tychonoff product `ℕ → Set.Icc a b` (`a ≤ b`), the coordinate projections
`coordIccBCF a b` are sequentially sublinearly independent under `iccSeqMaximalExp a b`. -/
theorem isSeqSublinearIndep_coordIccBCF {a b : ℝ} (hab : a ≤ b) :
    IsSeqSublinearIndep (iccSeqMaximalExp a b) (coordIccBCF a b) := by
  have hε := isSublinearExpectation_iccSeqMaximalExp hab
  have : Nonempty (ℕ → Set.Icc a b) := ⟨fun _ ↦ ⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  refine isSeqSublinearIndep_iff.mpr fun k _ ↦ hε.isSublinearIndep_iff.mpr fun φ ↦ ?_
  let Ω := ℕ → Set.Icc a b
  let Xk : Ω →ᵇ (Fin k → ℝ) := bcfTuple fun j : Fin k ↦ coordIccBCF a b j.val
  let Yk : Ω →ᵇ ℝ := coordIccBCF a b k
  rw [iccSeqMaximalExp_apply, iccSeqMaximalExp_apply]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
  · rintro _ ⟨ω, rfl⟩
    have hin : bcfPairComp φ Xk.toContinuousMap Yk.toContinuousMap ω ≤
        hε.bcfIteratedSlice φ Xk Yk ω := by
      rw [IsSublinearExpectation.bcfIteratedSlice_apply, iccSeqMaximalExp_apply]
      have heq_in : bcfSlice φ Yk.toContinuousMap (Xk ω) ω =
          bcfPairComp φ Xk.toContinuousMap Yk.toContinuousMap ω := by simp
      exact le_csSup (bcfSlice φ Yk.toContinuousMap (Xk ω)).isBounded_range.bddAbove ⟨ω, heq_in⟩
    exact hin.trans (le_csSup (hε.bcfIteratedSlice φ Xk Yk).isBounded_range.bddAbove ⟨ω, rfl⟩)
  · rintro _ ⟨ω, rfl⟩
    rw [IsSublinearExpectation.bcfIteratedSlice_apply, iccSeqMaximalExp_apply]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ω', rfl⟩
    let ω'' : Ω := fun m ↦ if m = k then ω' k else ω m
    have hval : bcfSlice φ Yk.toContinuousMap (Xk ω) ω' =
        bcfPairComp φ Xk.toContinuousMap Yk.toContinuousMap ω'' := by
      rw [bcfSlice_apply, bcfPairComp_apply]
      exact congrArg φ (Prod.ext
        (funext fun j ↦ by
          simp only [Xk, bcfTuple_apply, BoundedContinuousFunction.coe_toContinuousMap, ω'']
          rw [coordIccBCF_apply, coordIccBCF_apply,
            ite_eq_right_iff.mpr fun hjk ↦ (Nat.ne_of_lt j.isLt hjk).elim])
        (by
          simp only [Yk, BoundedContinuousFunction.coe_toContinuousMap, ω'']
          rw [coordIccBCF_apply, coordIccBCF_apply, ite_eq_left_iff.mpr fun hkk ↦ (hkk rfl).elim]))
    exact hval.trans_le
      (le_csSup (bcfPairComp φ Xk.toContinuousMap Yk.toContinuousMap).isBounded_range.bddAbove
        ⟨ω'', rfl⟩)

/-- Each coordinate `coordIccBCF a b i` (`a ≤ b`) is maximally distributed on `[a, b]` under
`iccSeqMaximalExp a b`. -/
theorem isMaximalDistributed_coordIccBCF {a b : ℝ} (hab : a ≤ b) (i : ℕ) :
    IsMaximalDistributed (iccSeqMaximalExp a b) a b (coordIccBCF a b i) := fun φ ↦ by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  rw [iccSeqMaximalExp_apply, maximalExpectation_apply]; congr 1; ext r
  exact ⟨fun ⟨ω, h⟩ ↦ ⟨(ω i).val, (ω i).property, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨fun _ ↦ ⟨v, hv⟩, h⟩⟩

/-- Nonnegative scalar homogeneity of maximal distributions on `Ω →ᵇ ℝ`: if `X` is maximal on
`[a, b]` (`a ≤ b`) and `0 ≤ c`, then `c • X` is maximal on `[c * a, c * b]`. -/
theorem IsMaximalDistributed.smul_of_nonneg {Ω : Type*} [TopologicalSpace Ω]
    {ε : (Ω →ᵇ ℝ) → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) {X : Ω →ᵇ ℝ}
    (hX : IsMaximalDistributed ε a b X) :
    IsMaximalDistributed ε (c * a) (c * b) (c • X) := fun φ ↦ by
  let φ_c : ℝ →ᵇ ℝ := φ.compContinuous ⟨fun v ↦ c * v, continuous_const.mul continuous_id⟩
  have hcomp : φ.compContinuous (c • X).toContinuousMap =
      φ_c.compContinuous X.toContinuousMap := by ext; rfl
  rw [hcomp, hX φ_c, maximalExpectation_apply, maximalExpectation_apply]
  congr 1; ext r
  simp only [φ_c, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    mem_image, mem_Icc]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · exact ⟨fun ⟨_, _, h⟩ ↦ ⟨0, ⟨by simp, by simp⟩, by simpa using h⟩,
      fun ⟨w, ⟨hw1, hw2⟩, h⟩ ↦ ⟨a, ⟨le_rfl, hab⟩, by simp [show w = 0 by linarith, ← h]⟩⟩
  · exact ⟨fun ⟨v, ⟨hv1, hv2⟩, h⟩ ↦
      ⟨c * v, ⟨mul_le_mul_of_nonneg_left hv1 hc, mul_le_mul_of_nonneg_left hv2 hc⟩, h⟩,
      fun ⟨w, ⟨hw1, hw2⟩, h⟩ ↦ ⟨w / c, ⟨(le_div_iff₀ hc_pos).mpr (by linarith),
        (div_le_iff₀ hc_pos).mpr (by linarith)⟩,
        (congrArg φ (mul_div_cancel₀ w hc_pos.ne')).trans h⟩⟩

private noncomputable def maximalShiftBCF {a b : ℝ} (hab : a ≤ b) (φ : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ sSup ((fun v ↦ φ (x + v)) '' Set.Icc a b))
    (continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.continuousAt_iff.mpr fun r hr ↦ by
      have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
      have huc : UniformContinuousOn φ (Set.Icc (x₀ + a - 1) (x₀ + b + 1)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous φ.continuous.continuousOn
      obtain ⟨δ₀, hδ₀, hφ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (r / 3) (by linarith)
      refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun {x} hx ↦ ?_⟩
      rw [Real.dist_eq] at hx ⊢
      have hx1 : |x - x₀| < 1 := hx.trans_le (min_le_right _ _)
      have hxδ : |x - x₀| < δ₀ := hx.trans_le (min_le_left _ _)
      have hdiff : ∀ v ∈ Set.Icc a b, |φ (x + v) - φ (x₀ + v)| ≤ r / 3 := fun v hv ↦ by
        rcases abs_lt.mp hx1 with ⟨hl, hu⟩
        exact (hφ_uc (x + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
          (x₀ + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
          (by simpa [Real.dist_eq, add_sub_add_right_eq_sub] using hxδ)).le
      let Sx : ℝ := sSup ((fun v ↦ φ (x + v)) '' Set.Icc a b)
      let Sx0 : ℝ := sSup ((fun v ↦ φ (x₀ + v)) '' Set.Icc a b)
      have hbdd (y : ℝ) : BddAbove ((fun v ↦ φ (y + v)) '' Set.Icc a b) :=
        ⟨‖φ‖, by rintro _ ⟨v, _, rfl⟩; exact φ.apply_le_norm (y + v)⟩
      have hle1 : Sx ≤ Sx0 + r / 3 := csSup_le (hne.image _) (by
        rintro _ ⟨v, hv, rfl⟩
        linarith [le_csSup (hbdd x₀) ⟨v, hv, rfl⟩, (abs_le.mp (hdiff v hv)).2])
      have hle2 : Sx0 ≤ Sx + r / 3 := csSup_le (hne.image _) (by
        rintro _ ⟨v, hv, rfl⟩
        linarith [le_csSup (hbdd x) ⟨v, hv, rfl⟩, (abs_le.mp (hdiff v hv)).1])
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    ‖φ‖
    (fun x ↦ by
      have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
      rcases hne with ⟨v, hv⟩
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(φ.neg_norm_le_apply (x + v)).trans
        (le_csSup ⟨‖φ‖, by rintro _ ⟨w, _, rfl⟩; exact φ.apply_le_norm (x + w)⟩ ⟨v, hv, rfl⟩),
        csSup_le ((Set.nonempty_Icc.mpr hab).image _)
          (by rintro _ ⟨w, _, rfl⟩; exact φ.apply_le_norm (x + w))⟩)

/-- **Minkowski interval additivity of maximal distributions** on `Ω →ᵇ ℝ`: if `X` is maximal on
`[a₁, b₁]` (`a₁ ≤ b₁`), `Y` is maximal on `[a₂, b₂]` (`a₂ ≤ b₂`), and `Y` is sublinearly
independent from `X`, then `X + Y` is maximal on `[a₁ + a₂, b₁ + b₂]`. -/
theorem IsMaximalDistributed.add {Ω : Type*} [TopologicalSpace Ω] {ε : (Ω →ᵇ ℝ) → ℝ}
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) {X Y : Ω →ᵇ ℝ}
    (hX : IsMaximalDistributed ε a₁ b₁ X) (hY : IsMaximalDistributed ε a₂ b₂ Y)
    (hind : IsSublinearIndep ε X.toContinuousMap Y.toContinuousMap) :
    IsMaximalDistributed ε (a₁ + a₂) (b₁ + b₂) (X + Y) := fun φ ↦ by
  let ψ : (ℝ × ℝ) →ᵇ ℝ := φ.compContinuous ⟨fun p : ℝ × ℝ ↦ p.1 + p.2, continuous_add⟩
  obtain ⟨ξ, hξ, hdec⟩ := isSublinearIndep_iff.mp hind ψ
  have hslice : ∀ x : ℝ, ε (bcfSlice ψ Y.toContinuousMap x) = maximalShiftBCF h₂ φ x := fun x ↦ by
    let φ_x : ℝ →ᵇ ℝ := φ.compContinuous ⟨fun y ↦ x + y, continuous_const.add continuous_id⟩
    have heq : bcfSlice ψ Y.toContinuousMap x = φ_x.compContinuous Y.toContinuousMap := by
      ext ω'; simp [ψ, φ_x]
    rw [heq, hY φ_x, maximalExpectation_apply]; rfl
  have hξ_eq : ξ = (maximalShiftBCF h₂ φ).compContinuous X.toContinuousMap := by
    ext ω; exact (hξ ω).trans (hslice (X ω))
  have hlhs : φ.compContinuous (X + Y).toContinuousMap =
      bcfPairComp ψ X.toContinuousMap Y.toContinuousMap := by ext ω; simp [ψ]
  rw [hlhs, hdec, hξ_eq, hX (maximalShiftBCF h₂ φ),
    maximalExpectation_apply, maximalExpectation_apply]
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr h₁).image _) ?_)
    (csSup_le ((Set.nonempty_Icc.mpr (add_le_add h₁ h₂)).image _) ?_)
  · rintro _ ⟨v₁, hv₁, rfl⟩
    refine csSup_le ((Set.nonempty_Icc.mpr h₂).image _) fun _ ⟨v₂, hv₂, hr⟩ ↦
      hr ▸ le_csSup (φ.isBounded_image _).bddAbove
        ⟨v₁ + v₂, ⟨add_le_add hv₁.1 hv₂.1, add_le_add hv₁.2 hv₂.2⟩, rfl⟩
  · rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    let v₁ : ℝ := min b₁ (max a₁ (w - a₂)); let v₂ : ℝ := w - v₁
    have hv₁ : v₁ ∈ Set.Icc a₁ b₁ := ⟨le_min h₁ (le_max_left _ _), min_le_left _ _⟩
    have hv₂ : v₂ ∈ Set.Icc a₂ b₂ := by
      dsimp [v₂, v₁]; rcases le_or_gt (w - a₂) a₁ with hwa | hwa
      · rw [max_eq_left hwa, min_eq_right h₁]; exact ⟨by linarith, by linarith⟩
      · rw [max_eq_right hwa.le]; rcases le_or_gt b₁ (w - a₂) with hbw | hbw
        · rw [min_eq_left hbw]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right hbw.le]; exact ⟨by linarith, by linarith⟩
    rw [show w = v₁ + v₂ by dsimp [v₂]; ring]
    have h1_le : φ (v₁ + v₂) ≤ maximalShiftBCF h₂ φ v₁ :=
      le_csSup ⟨‖φ‖, by rintro _ ⟨u, _, rfl⟩; exact φ.apply_le_norm (v₁ + u)⟩
        (Set.mem_image_of_mem (fun v ↦ φ (v₁ + v)) hv₂)
    exact h1_le.trans
      (le_csSup ((maximalShiftBCF h₂ φ).isBounded_image _).bddAbove ⟨v₁, hv₁, rfl⟩)

/-- **Finite-family reproductive sum theorem**: if `X : Fin n → Ω →ᵇ ℝ` (`1 ≤ n`) satisfies
`IsFinSeqSublinearIndep ε X` and each `X i` is maximal on `[a, b]` (`a ≤ b`), then
`∑ i : Fin n, X i` is maximal on `[n * a, n * b]`. -/
theorem IsFinSeqSublinearIndep.isMaximalDistributed_sum {Ω : Type*} [TopologicalSpace Ω]
    {n : ℕ} {ε : (Ω →ᵇ ℝ) → ℝ} {a b : ℝ} (hab : a ≤ b) {X : Fin n → Ω →ᵇ ℝ}
    (hind : IsFinSeqSublinearIndep ε X) (hmax : ∀ i : Fin n, IsMaximalDistributed ε a b (X i))
    (hn : 1 ≤ n) :
    IsMaximalDistributed ε ((n : ℝ) * a) ((n : ℝ) * b) (∑ i : Fin n, X i) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Fin.sum_univ_one]; simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hmax 0
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let Xinit : Fin k → Ω →ᵇ ℝ := fun i ↦ X i.castSucc
      have htake : IsFinSeqSublinearIndep ε Xinit := hind.take (Nat.le_succ k)
      have hsum_init : IsMaximalDistributed ε ((k : ℝ) * a) ((k : ℝ) * b) (∑ i : Fin k, Xinit i) :=
        ih htake (fun i ↦ hmax i.castSucc) hk1
      have hind_step : IsSublinearIndep ε (∑ i : Fin k, Xinit i).toContinuousMap
          (X (Fin.last k)).toContinuousMap := by
        let sumMap : C(Fin k → ℝ, ℝ) :=
          ⟨fun v ↦ ∑ i : Fin k, v i,
            continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i⟩
        have hc := (isFinSeqSublinearIndep_iff.mp hind k (Nat.lt_succ_self k)
          hk1).comp_continuous_left sumMap
        have heq : sumMap.comp
            (bcfTuple fun i : Fin k ↦
              X ⟨i.val, i.isLt.trans (Nat.lt_succ_self k)⟩).toContinuousMap =
            (∑ i : Fin k, Xinit i).toContinuousMap := by
          ext ω; simp [sumMap, Xinit]; rfl
        rwa [heq] at hc
      have hadd := hsum_init.add (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k)) hab
        (hmax (Fin.last k)) hind_step
      have hsum_eq : (∑ i : Fin k, Xinit i) + X (Fin.last k) = ∑ i : Fin (k + 1), X i := by
        ext ω; simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, Xinit]
        exact (Fin.sum_univ_castSucc fun i : Fin (k + 1) ↦ X i ω).symm
      rwa [hsum_eq, show (k : ℝ) * a + a = ((k + 1 : ℕ) : ℝ) * a by push_cast; ring,
        show (k : ℝ) * b + b = ((k + 1 : ℕ) : ℝ) * b by push_cast; ring] at hadd

/-- **Finite-family empirical fixed-point theorem**: if `X : Fin n → Ω →ᵇ ℝ` (`1 ≤ n`) satisfies
`IsFinSeqSublinearIndep ε X` and each `X i` is maximal on `[a, b]` (`a ≤ b`), then the empirical
average `(n : ℝ)⁻¹ • ∑ i : Fin n, X i` is maximal on `[a, b]`. -/
theorem IsFinSeqSublinearIndep.isMaximalDistributed_empiricalMean {Ω : Type*}
    [TopologicalSpace Ω] {n : ℕ} {ε : (Ω →ᵇ ℝ) → ℝ} {a b : ℝ} (hab : a ≤ b)
    {X : Fin n → Ω →ᵇ ℝ} (hind : IsFinSeqSublinearIndep ε X)
    (hmax : ∀ i : Fin n, IsMaximalDistributed ε a b (X i)) (hn : 1 ≤ n) :
    IsMaximalDistributed ε a b ((n : ℝ)⁻¹ • ∑ i : Fin n, X i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hscaled := (hind.isMaximalDistributed_sum hab hmax hn).smul_of_nonneg
    (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n)) (inv_nonneg.mpr hn_pos.le)
  rwa [inv_mul_cancel_left₀ hn_pos.ne' a, inv_mul_cancel_left₀ hn_pos.ne' b] at hscaled

/-- Empirical average `(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i` in `Ω →ᵇ ℝ`. -/
noncomputable def bcfEmpiricalMean {Ω : Type*} [TopologicalSpace Ω]
    (X : ℕ → Ω →ᵇ ℝ) (n : ℕ) : Ω →ᵇ ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i

/-- Definitional equation unfolding `bcfEmpiricalMean X n`. -/
theorem bcfEmpiricalMean_def {Ω : Type*} [TopologicalSpace Ω] (X : ℕ → Ω →ᵇ ℝ) (n : ℕ) :
    bcfEmpiricalMean X n = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i := by rfl

/-- Pointwise evaluation of `bcfEmpiricalMean X n` at `ω : Ω` as `(∑ i ∈ range n, X i ω) / n`. -/
@[simp, grind =] theorem bcfEmpiricalMean_apply {Ω : Type*} [TopologicalSpace Ω]
    (X : ℕ → Ω →ᵇ ℝ) (n : ℕ) (ω : Ω) :
    bcfEmpiricalMean X n ω = (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) := by
  rw [bcfEmpiricalMean_def, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- Partial sums `∑ i ∈ Finset.range n, X i` (`1 ≤ n`) of a countable sequentially sublinearly
independent maximal sequence `X : ℕ → Ω →ᵇ ℝ` on `[a, b]` (`a ≤ b`) are maximal on
`[n * a, n * b]`. -/
theorem IsSeqSublinearIndep.isMaximalDistributed_sum_range {Ω : Type*} [TopologicalSpace Ω]
    {ε : (Ω →ᵇ ℝ) → ℝ} {a b : ℝ} (hab : a ≤ b) {X : ℕ → Ω →ᵇ ℝ}
    (hind : IsSeqSublinearIndep ε X) (hmax : ∀ i, IsMaximalDistributed ε a b (X i))
    {n : ℕ} (hn : 1 ≤ n) :
    IsMaximalDistributed ε ((n : ℝ) * a) ((n : ℝ) * b) (∑ i ∈ Finset.range n, X i) := by
  have hfin := (hind.isFinSeqSublinearIndep n).isMaximalDistributed_sum hab
    (fun i ↦ hmax i.val) hn
  rwa [Fin.sum_univ_eq_sum_range X n] at hfin

/-- **Exact empirical fixed-point theorem** for countable maximal sequences `X : ℕ → Ω →ᵇ ℝ`
(`1 ≤ n`, `a ≤ b`). -/
theorem IsSeqSublinearIndep.isMaximalDistributed_empiricalMean {Ω : Type*} [TopologicalSpace Ω]
    {ε : (Ω →ᵇ ℝ) → ℝ} {a b : ℝ} (hab : a ≤ b) {X : ℕ → Ω →ᵇ ℝ}
    (hind : IsSeqSublinearIndep ε X) (hmax : ∀ i, IsMaximalDistributed ε a b (X i))
    {n : ℕ} (hn : 1 ≤ n) :
    IsMaximalDistributed ε a b (bcfEmpiricalMean X n) := by
  have hfin := (hind.isFinSeqSublinearIndep n).isMaximalDistributed_empiricalMean hab
    (fun i ↦ hmax i.val) hn
  rwa [show ((n : ℝ)⁻¹ • ∑ i : Fin n, X i.val) = bcfEmpiricalMean X n by
    rw [bcfEmpiricalMean_def, Fin.sum_univ_eq_sum_range X n]] at hfin

/-- **Negative non-tautology witness for `IsMaximalDistributed`** on `Fin 2 →ᵇ ℝ`: for every
`[a, b]` (`a ≤ b`), there exist a sublinear expectation `ε` and an observable `X : Fin 2 →ᵇ ℝ` not
maximally distributed on `[a, b]`. -/
theorem exists_not_isMaximalDistributed {a b : ℝ} (hab : a ≤ b) :
    ∃ (ε : (Fin 2 →ᵇ ℝ) → ℝ) (X : Fin 2 →ᵇ ℝ),
      IsSublinearExpectation 1 ε ∧ ¬ IsMaximalDistributed ε a b X := by
  have hcoord : ∀ i : Fin 2, IsSublinearExpectation (1 : Fin 2 →ᵇ ℝ) (fun Z ↦ Z i) := fun i ↦
    isSublinearExpectation_iff.mpr ⟨isNonlinearExpectation_iff.mpr ⟨fun _ _ h ↦ h i, fun _ ↦ by
      simp⟩, Subadditive.isSublinear_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ by simp⟩⟩
  have hε : IsSublinearExpectation (1 : Fin 2 →ᵇ ℝ) (fun Z ↦ max (Z 0) (Z 1)) :=
    (hcoord 0).max (hcoord 1)
  refine ⟨fun Z ↦ max (Z 0) (Z 1), (b + 1) • (1 : Fin 2 →ᵇ ℝ), hε, fun hmax ↦ ?_⟩
  linarith [hmax.apply_eq hab, hε.map_smul_unit (b + 1)]

end MaximalReproductive

end ProbabilityTheory
