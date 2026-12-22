module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Smooth Open Sets in Finite-Dimensional Real Inner Product Spaces

For a finite-dimensional real inner product space `E`, this module defines smooth open subsets
`PaperLib.FractionalSobolev.IsSmoothOpenSet` via local `C^∞` boundary defining functions with
nonvanishing gradient along `frontier U`, without imposing boundedness. This covers both bounded
smooth domains (such as open balls) and unbounded smooth exterior sets (such as complements of
closed balls, open half-spaces, and the whole space `Set.univ`), as required in nonlocal exterior
Calderón and unique continuation problems.

## Main declarations

* `PaperLib.FractionalSobolev.IsSmoothOpenSet`,
  `PaperLib.FractionalSobolev.isSmoothOpenSet_def`,
  `PaperLib.FractionalSobolev.isSmoothOpenSet_iff`,
  `PaperLib.FractionalSobolev.IsSmoothOpenSet.isOpen`:
  predicate for smooth open subsets of `E`, unfolding lemmas, and openness projection.
* `PaperLib.FractionalSobolev.isSmoothOpenSet_empty`,
  `PaperLib.FractionalSobolev.isSmoothOpenSet_univ`,
  `PaperLib.FractionalSobolev.isSmoothOpenSet_of_global_defining`,
  `PaperLib.FractionalSobolev.isSmoothOpenSet_ball`,
  `PaperLib.FractionalSobolev.isSmoothOpenSet_compl_closedBall`,
  `PaperLib.FractionalSobolev.isSmoothOpenSet_halfSpace`,
  `PaperLib.FractionalSobolev.isSmoothOpenSet_union_of_disjoint_closure`:
  basic constructors, global sublevel criterion, open balls, exterior complements of closed balls,
  open half-spaces, and unions with disjoint closures.
* `PaperLib.FractionalSobolev.not_isSmoothOpenSet_compl_singleton`:
  negative sharpness witness showing that punctured spaces `{x₀}ᶜ` fail `IsSmoothOpenSet` in any
  nontrivial finite-dimensional real inner product space.

## References

* Giovanni Covi, *Uniqueness for the fractional Calderón problem with quasilocal perturbations*,
  arXiv:2110.11063 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.FractionalSobolev

open Metric Set
open scoped ContDiff Gradient InnerProductSpace Topology

section SmoothOpenSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subset `U` of a finite-dimensional real inner product space `E` is a smooth open set if `U`
is open and every boundary point `x₀ ∈ frontier U` admits an open neighborhood `V` and a `C^∞`
defining function `φ : E → ℝ` satisfying `φ x₀ = 0`, `∇ φ x₀ ≠ 0`, and
`V ∩ U = V ∩ {x | φ x < 0}`. -/
def IsSmoothOpenSet (U : Set E) : Prop :=
  IsOpen U ∧
    ∀ x₀ ∈ frontier U,
      ∃ (V : Set E) (φ : E → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
          gradient φ x₀ ≠ 0 ∧ V ∩ U = V ∩ {x | φ x < 0}

/-- Definitional expansion of `IsSmoothOpenSet`. -/
theorem isSmoothOpenSet_def (U : Set E) :
    IsSmoothOpenSet U =
      (IsOpen U ∧
        ∀ x₀ ∈ frontier U,
          ∃ (V : Set E) (φ : E → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ U = V ∩ {x | φ x < 0}) := by
  rfl

/-- Characterization of `IsSmoothOpenSet` by openness and local `C^∞` boundary defining functions
with nonvanishing gradient. -/
@[grind =]
theorem isSmoothOpenSet_iff {U : Set E} :
    IsSmoothOpenSet U ↔
      IsOpen U ∧
        ∀ x₀ ∈ frontier U,
          ∃ (V : Set E) (φ : E → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ U = V ∩ {x | φ x < 0} :=
  Iff.rfl

/-- Every smooth open set is open. -/
theorem IsSmoothOpenSet.isOpen {U : Set E} (hU : IsSmoothOpenSet U) : IsOpen U :=
  hU.1

/-- The empty set is a smooth open set. -/
theorem isSmoothOpenSet_empty : IsSmoothOpenSet (∅ : Set E) := by
  refine ⟨isOpen_empty, fun x₀ hx₀ ↦ ?_⟩
  simp at hx₀

/-- The whole space `Set.univ` is a smooth open set. -/
theorem isSmoothOpenSet_univ : IsSmoothOpenSet (Set.univ : Set E) := by
  refine ⟨isOpen_univ, fun x₀ hx₀ ↦ ?_⟩
  simp at hx₀

/-- Global smooth defining-function criterion: if `φ : E → ℝ` is `C^∞`, `U = {x | φ x < 0}`, and
`gradient φ x ≠ 0` at every zero of `φ`, then `IsSmoothOpenSet U`. -/
theorem isSmoothOpenSet_of_global_defining {U : Set E} {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hU : U = {x | φ x < 0})
    (hreg : ∀ x, φ x = 0 → gradient φ x ≠ 0) :
    IsSmoothOpenSet U := by
  subst hU
  have hopen : IsOpen {x | φ x < 0} := isOpen_lt hφ.continuous continuous_const
  refine ⟨hopen, fun x₀ hx₀ ↦ ?_⟩
  have hnot : ¬ φ x₀ < 0 := by
    simpa [frontier, hopen.interior_eq] using hx₀.2
  have hle : φ x₀ ≤ 0 :=
    closure_minimal (fun x hx ↦ show φ x ≤ 0 from le_of_lt hx)
      (isClosed_le hφ.continuous continuous_const) hx₀.1
  have hval : φ x₀ = 0 := le_antisymm hle (not_lt.mp hnot)
  exact ⟨Set.univ, φ, isOpen_univ, Set.mem_univ x₀, hφ, hval, hreg x₀ hval, rfl⟩

end SmoothOpenSet

section NormSqHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem contDiff_norm_sq_sub (c : E) :
    ContDiff ℝ ∞ (fun x : E ↦ ‖x - c‖ ^ 2) := by
  have hfn : (fun x : E ↦ ‖x - c‖ ^ 2) = fun x ↦ ⟪x - c, x - c⟫_ℝ := by
    ext x
    exact (real_inner_self_eq_norm_sq (x - c)).symm
  rw [hfn]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

end NormSqHelper

section SmoothOpenSetExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every open metric ball of positive radius `0 < R` is a smooth open set. -/
theorem isSmoothOpenSet_ball (c : E) {R : ℝ} (hR : 0 < R) :
    IsSmoothOpenSet (Metric.ball c R) := by
  let φ : E → ℝ := fun x ↦ ‖x - c‖ ^ 2 - R ^ 2
  have hball : Metric.ball c R = {x : E | φ x < 0} := by
    ext x
    simp only [Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq, φ]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (x - c)],
      fun h ↦ by nlinarith [norm_nonneg (x - c)]⟩
  refine isSmoothOpenSet_of_global_defining ((contDiff_norm_sq_sub c).sub contDiff_const) hball
    fun x hx ↦ ?_
  have hgrad : gradient φ x = (2 : ℝ) • (x - c) := by
    have hsub : φ = (fun y : E ↦ ‖y - c‖ ^ 2) - fun _ ↦ R ^ 2 := rfl
    rw [hsub, TauCeti.gradient_sub ((contDiff_norm_sq_sub c).differentiable (by simp) x)
      (differentiableAt_const _), TauCeti.gradient_norm_sq_sub]
    simp [gradient]
  rw [hgrad]
  refine smul_ne_zero two_ne_zero fun hzero ↦ ?_
  change ‖x - c‖ ^ 2 - R ^ 2 = 0 at hx
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hx
  nlinarith

/-- The exterior `(Metric.closedBall c R)ᶜ` of any closed ball of positive radius `0 < R` is a
smooth open set. -/
theorem isSmoothOpenSet_compl_closedBall (c : E) {R : ℝ} (hR : 0 < R) :
    IsSmoothOpenSet (Metric.closedBall c R)ᶜ := by
  let φ : E → ℝ := fun x ↦ R ^ 2 - ‖x - c‖ ^ 2
  have hcompl : (Metric.closedBall c R)ᶜ = {x : E | φ x < 0} := by
    ext x
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le,
      Set.mem_ofPred_eq, φ]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (x - c)],
      fun h ↦ by nlinarith [norm_nonneg (x - c)]⟩
  refine isSmoothOpenSet_of_global_defining (contDiff_const.sub (contDiff_norm_sq_sub c)) hcompl
    fun x hx ↦ ?_
  have hgrad : gradient φ x = -((2 : ℝ) • (x - c)) := by
    have hsub : φ = (fun _ : E ↦ R ^ 2) - fun y : E ↦ ‖y - c‖ ^ 2 := rfl
    rw [hsub, TauCeti.gradient_sub (differentiableAt_const _)
      ((contDiff_norm_sq_sub c).differentiable (by simp) x), TauCeti.gradient_norm_sq_sub]
    simp [gradient]
  rw [hgrad, neg_ne_zero]
  refine smul_ne_zero two_ne_zero fun hzero ↦ ?_
  change R ^ 2 - ‖x - c‖ ^ 2 = 0 at hx
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hx
  nlinarith

/-- Every open half-space `{x : E | a < ⟪v, x⟫_ℝ}` with nonzero normal vector `v ≠ 0` is a smooth
open set. -/
theorem isSmoothOpenSet_halfSpace {v : E} (hv : v ≠ 0) (a : ℝ) :
    IsSmoothOpenSet {x : E | a < ⟪v, x⟫_ℝ} := by
  let φ : E → ℝ := fun x ↦ a - ⟪v, x⟫_ℝ
  have hset : {x : E | a < ⟪v, x⟫_ℝ} = {x : E | φ x < 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, φ, sub_neg]
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    contDiff_const.sub (contDiff_const.inner ℝ contDiff_id)
  refine isSmoothOpenSet_of_global_defining hφ_smooth hset fun x _ ↦ ?_
  have hgrad_inner : HasGradientAt (fun y : E ↦ ⟪v, y⟫_ℝ) v x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ v).hasFDerivAt
  have hgrad : gradient φ x = -v := by
    have hsub : φ = (fun _ : E ↦ a) - fun y : E ↦ ⟪v, y⟫_ℝ := rfl
    rw [hsub, TauCeti.gradient_sub (differentiableAt_const a) hgrad_inner.differentiableAt,
      hgrad_inner.gradient]
    simp [gradient]
  rw [hgrad, neg_ne_zero]
  exact hv

/-- The union of two smooth open sets with disjoint closures is a smooth open set. -/
theorem isSmoothOpenSet_union_of_disjoint_closure {U₁ U₂ : Set E}
    (h₁ : IsSmoothOpenSet U₁) (h₂ : IsSmoothOpenSet U₂)
    (hdisj : Disjoint (closure U₁) (closure U₂)) :
    IsSmoothOpenSet (U₁ ∪ U₂) := by
  have chart_of_left :
      ∀ {A B : Set E},
        IsSmoothOpenSet A → Disjoint (closure A) (closure B) →
        ∀ x₀ ∈ frontier A,
          ∃ (V : Set E) (φ : E → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ (A ∪ B) = V ∩ {x | φ x < 0} := by
    intro A B hA hAB x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ := hA.2 x₀ hx₀
    have hx₀notB : x₀ ∉ closure B := Set.disjoint_left.mp hAB hx₀.1
    refine ⟨V ∩ (closure B)ᶜ, φ, hV.inter isClosed_closure.isOpen_compl,
      ⟨hx₀V, hx₀notB⟩, hφ, hφ0, hgrad, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨hxV, hxnotB⟩, hxA | hxB⟩
      · have hxφ : x ∈ V ∩ {y | φ y < 0} := hchart ▸ ⟨hxV, hxA⟩
        exact ⟨⟨hxV, hxnotB⟩, hxφ.2⟩
      · exact (hxnotB (subset_closure hxB)).elim
    · rintro ⟨⟨hxV, hxnotB⟩, hxφ⟩
      have hxA : x ∈ V ∩ A := hchart.symm ▸ ⟨hxV, hxφ⟩
      exact ⟨⟨hxV, hxnotB⟩, Or.inl hxA.2⟩
  refine ⟨h₁.isOpen.union h₂.isOpen, fun x₀ hx₀ ↦ ?_⟩
  rcases frontier_union_subset U₁ U₂ hx₀ with hx₁ | hx₂
  · exact chart_of_left h₁ hdisj x₀ hx₁.1
  · obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      chart_of_left h₂ hdisj.symm x₀ hx₂.2
    exact ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, by simpa [Set.union_comm] using hchart⟩

/-- Negative sharpness witness: in any nontrivial finite-dimensional real inner product space `E`,
the punctured space `{x₀}ᶜ` is open with `x₀ ∈ frontier ({x₀}ᶜ)`, yet is not a smooth open set
because any local defining function would attain a local maximum at `x₀` and hence have vanishing
gradient there. -/
theorem not_isSmoothOpenSet_compl_singleton [Nontrivial E] (x₀ : E) :
    ¬ IsSmoothOpenSet ({x₀}ᶜ : Set E) := by
  intro hsmooth
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hx₀_cl : x₀ ∈ closure ({x₀}ᶜ : Set E) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := ε / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hε (mul_pos zero_lt_two hv_pos)
    refine ⟨x₀ + t • v, ?_, ?_⟩
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
      exact smul_ne_zero ht_pos.ne' hv
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hcalc : t * ‖v‖ = ε / 2 := by
        change (ε / (2 * ‖v‖)) * ‖v‖ = ε / 2
        field_simp [hv_pos.ne']
      linarith
  have hx₀_not_int : x₀ ∉ interior ({x₀}ᶜ : Set E) := by
    rw [isClosed_singleton.isOpen_compl.interior_eq]
    simp
  obtain ⟨V, φ, hV, hx₀V, _, hφ0, hgrad, hchart⟩ := hsmooth.2 x₀ ⟨hx₀_cl, hx₀_not_int⟩
  have hloc : IsLocalMax φ x₀ := by
    filter_upwards [hV.mem_nhds hx₀V] with x hxV
    by_cases hx : x = x₀
    · rw [hx]
    · have hx_in : x ∈ V ∩ ({x₀}ᶜ : Set E) := ⟨hxV, hx⟩
      rw [hchart] at hx_in
      exact (hx_in.2.trans_eq hφ0.symm).le
  exact hgrad (TauCeti.gradient_eq_zero_iff.mpr hloc.fderiv_eq_zero)

end SmoothOpenSetExamples

end PaperLib.FractionalSobolev
