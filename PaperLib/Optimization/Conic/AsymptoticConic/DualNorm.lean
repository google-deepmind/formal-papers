/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Real.Pointwise
import TauCeti.Analysis.Convex.SquareRootSeminorm

/-!
# Definite Seminorms, Finite-Dimensional Dual Norms, and Ellipsoidal Norms

This module develops finite-dimensional seminorm equivalence, dual norms on `StrongDual ℝ X`,
norming directions and sphere minimization, and positive-definite matrix ellipsoidal norms on
`EuclideanSpace ℝ (Fin n)`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Convex.IsDefiniteNorm`: predicate `∀ x, ρ x = 0 → x = 0` characterizing definite real
  seminorms.
- `PaperLib.Convex.dualNorm`: the dual norm `sSup ((fun z ↦ b z) '' {z | ρ z ≤ 1})` of a
  continuous linear functional `b : StrongDual ℝ X` with respect to a seminorm `ρ`.
- `PaperLib.Convex.normingDirections`: unit `ρ`-sphere vectors `u` attaining `b u = dualNorm ρ b`.
- `PaperLib.Convex.ellipsoidSeminorm`: the ellipsoidal norm `x ↦ √(xᵀ H x)` induced by a
  positive-definite real matrix `H` on `EuclideanSpace ℝ (Fin n)`.

## Main results

- Definite seminorms: `PaperLib.Convex.isDefiniteNorm_def`, `PaperLib.Convex.isDefiniteNorm_iff`,
  `PaperLib.Convex.IsDefiniteNorm.eq_zero_iff`, `PaperLib.Convex.IsDefiniteNorm.pos_iff`,
  `PaperLib.Convex.normSeminorm_isDefiniteNorm`.
- Finite-dimensional norm equivalence and compactness:
  `PaperLib.Convex.exists_le_mul_norm_of_seminorm`, `PaperLib.Convex.lipschitzWith_of_seminorm`,
  `PaperLib.Convex.continuous_of_seminorm`,
  `PaperLib.Convex.exists_pos_mul_norm_le_of_isDefiniteNorm`,
  `PaperLib.Convex.isCompact_seminormClosedBall`, `PaperLib.Convex.isCompact_seminormSphere`,
  `PaperLib.Convex.seminormSphere_nonempty`.
- Dual-norm calculus and continuity: `PaperLib.Convex.dualNorm_def`,
  `PaperLib.Convex.dualNorm_nonneg`, `PaperLib.Convex.bddAbove_dualNorm_image`,
  `PaperLib.Convex.apply_le_dualNorm_mul`, `PaperLib.Convex.abs_apply_le_dualNorm_mul`,
  `PaperLib.Convex.dualNorm_le_iff`, `PaperLib.Convex.le_dualNorm_iff`,
  `PaperLib.Convex.dualNorm_zero`, `PaperLib.Convex.dualNorm_neg`,
  `PaperLib.Convex.dualNorm_smul`, `PaperLib.Convex.dualNorm_add_le`,
  `PaperLib.Convex.dualNorm_eq_zero_iff`, `PaperLib.Convex.dualNorm_normSeminorm_eq_norm`,
  `PaperLib.Convex.continuous_dualNorm`.
- Norming directions and sphere minimization: `PaperLib.Convex.normingDirections_def`,
  `PaperLib.Convex.mem_normingDirections_iff`, `PaperLib.Convex.isCompact_normingDirections`,
  `PaperLib.Convex.nonempty_normingDirections`, `PaperLib.Convex.normingDirections_zero`,
  `PaperLib.Convex.isLeast_apply_on_seminormSphere`,
  `PaperLib.Convex.apply_eq_neg_mul_dualNorm_iff`.
- Ellipsoidal matrix norms: `PaperLib.Convex.ellipsoidSeminorm_apply`,
  `PaperLib.Convex.isDefiniteNorm_ellipsoidSeminorm`,
  `PaperLib.Convex.dualNorm_ellipsoidSeminorm`.

## References

- R. T. Rockafellar, *Level Sets and Continuity of Conjugate Convex Functions*,
  Trans. Amer. Math. Soc. **123** (1966), no. 1, 46–63, DOI: `10.1090/s0002-9947-1966-0192318-x`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, Princeton, NJ, 1970,
  ISBN `0-691-08069-0`, DOI: `10.1515/9781400873173`.
- A. Auslender, R. Cominetti, and J.-P. Crouzeix, *Convex Functions with Unbounded Level Sets and
  Applications to Duality Theory*, SIAM J. Optim. **3** (1993), no. 4, 669–687,
  DOI: `10.1137/0803034`.
- J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer, 2001,
  DOI: `10.1007/978-3-642-56468-0`.
* Vinh Nguyen, *Attainment Boundaries and Escape Rates in Asymptotically Conic Optimization*,
  arXiv:2608.10341 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Matrix NNReal Pointwise RealInnerProductSpace

namespace PaperLib.Convex

/-! ### 1. Definite Seminorms -/

section DefiniteNorm

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A real seminorm `ρ` on `X` is a *definite norm* if `ρ x = 0` implies `x = 0`. -/
def IsDefiniteNorm (ρ : Seminorm ℝ X) : Prop :=
  ∀ x : X, ρ x = 0 → x = 0

/-- Definitional equality for `PaperLib.Convex.IsDefiniteNorm`. -/
lemma isDefiniteNorm_def (ρ : Seminorm ℝ X) :
    IsDefiniteNorm ρ = ∀ x : X, ρ x = 0 → x = 0 := by
  rw [IsDefiniteNorm]

/-- Characterization of `PaperLib.Convex.IsDefiniteNorm`. -/
@[grind =]
lemma isDefiniteNorm_iff {ρ : Seminorm ℝ X} :
    IsDefiniteNorm ρ ↔ ∀ x : X, ρ x = 0 → x = 0 := by
  rw [IsDefiniteNorm]

/-- For a definite norm `ρ`, `ρ x = 0` holds if and only if `x = 0`. -/
theorem IsDefiniteNorm.eq_zero_iff {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ) {x : X} :
    ρ x = 0 ↔ x = 0 :=
  ⟨hρ x, fun h ↦ by simp [h]⟩

/-- For a definite norm `ρ`, `0 < ρ x` holds if and only if `x ≠ 0`. -/
theorem IsDefiniteNorm.pos_iff {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ) {x : X} :
    0 < ρ x ↔ x ≠ 0 := by
  refine ⟨fun h hx ↦ by simp [hx] at h, fun hx ↦ ?_⟩
  exact lt_of_le_of_ne (apply_nonneg ρ x) (fun h0 ↦ hx (hρ x h0.symm))

end DefiniteNorm

/-- The ambient norm seminorm `normSeminorm ℝ X` on any real normed space is a definite norm. -/
theorem normSeminorm_isDefiniteNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsDefiniteNorm (normSeminorm ℝ X) :=
  fun _ hx ↦ norm_eq_zero.mp (by simpa [coe_normSeminorm] using hx)

/-! ### 2. Finite-Dimensional Norm Equivalence and Compactness -/

section FiniteDimensionalEquivalence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
private lemma seminorm_sum_le (ρ : Seminorm ℝ X) {ι : Type*} (s : Finset ι) (f : ι → X) :
    ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add ρ _ _).trans (add_le_add_right ih _)

/-- Every real seminorm on a finite-dimensional real normed space is linearly dominated by the
ambient norm: there exists `M > 0` such that `ρ x ≤ M * ‖x‖` for all `x`. -/
theorem exists_le_mul_norm_of_seminorm (ρ : Seminorm ℝ X) :
    ∃ M > 0, ∀ x : X, ρ x ≤ M * ‖x‖ := by
  let b := Module.finBasis ℝ X
  let c : Fin (Module.finrank ℝ X) → ℝ :=
    fun i ↦ ‖(b.coord i).toContinuousLinearMap‖ * ρ (b i)
  refine ⟨(∑ i, c i) + 1, ?_, fun x ↦ ?_⟩
  · have hsum : 0 ≤ ∑ i, c i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg ρ (b i))
    linarith
  · have hx : ∑ i, (b.coord i x) • b i = x := by simp [Module.Basis.coord_apply]
    have htri : ρ x ≤ ∑ i, ρ ((b.coord i x) • b i) := by
      conv_lhs => rw [← hx]
      exact seminorm_sum_le ρ Finset.univ _
    have hbound : ∑ i, ρ ((b.coord i x) • b i) ≤ (∑ i, c i) * ‖x‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [map_smul_eq_mul, Real.norm_eq_abs]
      have hcoord : |b.coord i x| ≤ ‖(b.coord i).toContinuousLinearMap‖ * ‖x‖ := by
        simpa [Real.norm_eq_abs] using (b.coord i).toContinuousLinearMap.le_opNorm x
      calc
        |b.coord i x| * ρ (b i) ≤ (‖(b.coord i).toContinuousLinearMap‖ * ‖x‖) * ρ (b i) :=
          mul_le_mul_of_nonneg_right hcoord (apply_nonneg ρ (b i))
        _ = c i * ‖x‖ := by dsimp [c]; ring
    have hle1 : (∑ i, c i) * ‖x‖ ≤ ((∑ i, c i) + 1) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
    exact htri.trans (hbound.trans hle1)

/-- Every real seminorm on a finite-dimensional real normed space is globally Lipschitz. -/
theorem lipschitzWith_of_seminorm (ρ : Seminorm ℝ X) :
    ∃ K : ℝ≥0, LipschitzWith K ρ := by
  obtain ⟨M, hM, hle⟩ := exists_le_mul_norm_of_seminorm ρ
  refine ⟨⟨M, hM.le⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : ρ x - ρ y ≤ M * ‖x - y‖ := by
    have hadd := map_add_le_add ρ y (x - y)
    rw [add_sub_cancel] at hadd
    linarith [hle (x - y)]
  have h2 : ρ y - ρ x ≤ M * ‖x - y‖ := by
    have hadd := map_add_le_add ρ x (y - x)
    rw [add_sub_cancel] at hadd
    have hrev := hle (y - x)
    rw [norm_sub_rev] at hrev
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Every real seminorm on a finite-dimensional real normed space is continuous. -/
theorem continuous_of_seminorm (ρ : Seminorm ℝ X) : Continuous ρ :=
  let ⟨_, hK⟩ := lipschitzWith_of_seminorm ρ
  hK.continuous

/-- Every definite norm on a finite-dimensional real normed space dominates a positive multiple of
the ambient norm: there exists `m > 0` such that `m * ‖x‖ ≤ ρ x` for all `x`. -/
theorem exists_pos_mul_norm_le_of_isDefiniteNorm {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ) :
    ∃ m > 0, ∀ x : X, m * ‖x‖ ≤ ρ x := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero]
    exact apply_nonneg ρ 0
  · obtain ⟨u, hu_mem, hu_min⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) (continuous_of_seminorm ρ).continuousOn
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
    have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
    have hu_pos : 0 < ρ u := (hρ.pos_iff).mpr hu_ne
    refine ⟨ρ u, hu_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsph : ‖x‖⁻¹ • x ∈ sphere (0 : X) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hmin : ρ u ≤ ‖x‖⁻¹ * ρ x := by
        simpa [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] using hu_min hsph
      exact (mul_comm _ _).le.trans ((le_inv_mul_iff₀ hx_pos).mp hmin)

/-- Closed balls `{x : X | ρ x ≤ r}` of a definite norm `ρ` on a finite-dimensional real normed
space are compact for every `r : ℝ`. -/
theorem isCompact_seminormClosedBall {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ) (r : ℝ) :
    IsCompact {x : X | ρ x ≤ r} := by
  obtain ⟨m, hm, hle⟩ := exists_pos_mul_norm_le_of_isDefiniteNorm hρ
  have hclosed : IsClosed {x : X | ρ x ≤ r} :=
    isClosed_le (continuous_of_seminorm ρ) continuous_const
  have hsub : {x : X | ρ x ≤ r} ⊆ closedBall (0 : X) (max (r / m) 0) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact ((le_div_iff₀' hm).mpr ((hle x).trans hx)).trans (le_max_left _ _)
  exact isCompact_of_isClosed_isBounded hclosed (isBounded_closedBall.subset hsub)

/-- Spheres `{x : X | ρ x = r}` of a definite norm `ρ` on a finite-dimensional real normed space
are compact for every `r : ℝ`. -/
theorem isCompact_seminormSphere {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ) (r : ℝ) :
    IsCompact {x : X | ρ x = r} :=
  (isCompact_seminormClosedBall hρ r).of_isClosed_subset
    (isClosed_eq (continuous_of_seminorm ρ) continuous_const) (fun _ hx ↦ le_of_eq hx)

omit [FiniteDimensional ℝ X] in
/-- On a nontrivial real normed space, the `ρ`-sphere `{x : X | ρ x = r}` of a definite norm `ρ`
is nonempty for every `r ≥ 0`. -/
theorem seminormSphere_nonempty [Nontrivial X] {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    {r : ℝ} (hr : 0 ≤ r) : {x : X | ρ x = r}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ρ v := hρ.pos_iff.mpr hv
  refine ⟨(r / ρ v) • v, ?_⟩
  rw [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_of_nonneg (div_nonneg hr hv_pos.le),
    div_mul_cancel₀ _ hv_pos.ne']

end FiniteDimensionalEquivalence

/-! ### 3. Dual Norms and Norming Directions -/

section DualNormBasic

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- The dual norm of a continuous linear functional `b : StrongDual ℝ X` with respect to a
seminorm `ρ : Seminorm ℝ X`, defined as `sSup ((fun z ↦ b z) '' {z : X | ρ z ≤ 1})`. -/
noncomputable def dualNorm (ρ : Seminorm ℝ X) (b : StrongDual ℝ X) : ℝ :=
  sSup ((fun z : X ↦ b z) '' {z : X | ρ z ≤ 1})

/-- Definitional formula for `PaperLib.Convex.dualNorm`. -/
lemma dualNorm_def (ρ : Seminorm ℝ X) (b : StrongDual ℝ X) :
    dualNorm ρ b = sSup ((fun z : X ↦ b z) '' {z : X | ρ z ≤ 1}) := by
  rw [dualNorm]

/-- `PaperLib.Convex.dualNorm ρ b` is always nonnegative. -/
theorem dualNorm_nonneg (ρ : Seminorm ℝ X) (b : StrongDual ℝ X) : 0 ≤ dualNorm ρ b := by
  refine Real.sSup_nonneg' ⟨0, ⟨0, ?_, map_zero b⟩, le_rfl⟩
  simp

/-- The dual norm of the zero functional is zero. -/
@[simp, grind =]
theorem dualNorm_zero (ρ : Seminorm ℝ X) : dualNorm ρ (0 : StrongDual ℝ X) = 0 := by
  have himg : (fun z : X ↦ (0 : StrongDual ℝ X) z) '' {z : X | ρ z ≤ 1} = {0} := by
    ext y
    simp only [zero_apply, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, by simp, h.symm⟩⟩
  rw [dualNorm_def, himg, csSup_singleton]

/-- `PaperLib.Convex.dualNorm` is invariant under negation of the functional. -/
@[simp, grind =]
theorem dualNorm_neg (ρ : Seminorm ℝ X) (b : StrongDual ℝ X) :
    dualNorm ρ (-b) = dualNorm ρ b := by
  have himg : (fun z : X ↦ (-b) z) '' {z : X | ρ z ≤ 1} =
      (fun z : X ↦ b z) '' {z : X | ρ z ≤ 1} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, neg_apply]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨-z, ?_, ?_⟩, fun ⟨z, hz, hzy⟩ ↦ ⟨-z, ?_, ?_⟩⟩
    · simpa [map_neg_eq_map] using hz
    · simpa [map_neg] using hzy
    · simpa [map_neg_eq_map] using hz
    · simpa [map_neg] using hzy
  rw [dualNorm_def, dualNorm_def, himg]

/-- `PaperLib.Convex.dualNorm` is absolutely homogeneous with respect to scalar multiplication. -/
@[simp, grind =]
theorem dualNorm_smul (ρ : Seminorm ℝ X) (c : ℝ) (b : StrongDual ℝ X) :
    dualNorm ρ (c • b) = |c| * dualNorm ρ b := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hneg : c • b = (-c) • (-b) := by simp [smul_neg, neg_smul]
    have hc_pos : 0 ≤ -c := neg_nonneg.mpr hc.le
    have himg : (fun z : X ↦ ((-c) • (-b)) z) '' {z : X | ρ z ≤ 1} =
        (-c) • ((fun z : X ↦ (-b) z) '' {z : X | ρ z ≤ 1}) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, smul_apply, smul_eq_mul,
        Set.mem_smul_set]
      exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨(-b) z, ⟨z, hz, rfl⟩, h⟩,
        fun ⟨_, ⟨z, hz, hw⟩, h⟩ ↦ ⟨z, hz, hw ▸ h⟩⟩
    rw [dualNorm_def, hneg, himg, Real.sSup_smul_of_nonneg hc_pos, smul_eq_mul, ← dualNorm_def,
      dualNorm_neg, abs_of_neg hc]
  · simp [dualNorm_zero]
  · have himg : (fun z : X ↦ (c • b) z) '' {z : X | ρ z ≤ 1} =
        c • ((fun z : X ↦ b z) '' {z : X | ρ z ≤ 1}) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, smul_apply, smul_eq_mul,
        Set.mem_smul_set]
      exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨b z, ⟨z, hz, rfl⟩, h⟩,
        fun ⟨_, ⟨z, hz, hw⟩, h⟩ ↦ ⟨z, hz, hw ▸ h⟩⟩
    rw [dualNorm_def, himg, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul, ← dualNorm_def,
      abs_of_pos hc]

/-- The set of norming directions of `b : StrongDual ℝ X` with respect to `ρ`: unit `ρ`-sphere
vectors `u` attaining `b u = dualNorm ρ b`. -/
def normingDirections (ρ : Seminorm ℝ X) (b : StrongDual ℝ X) : Set X :=
  {u | ρ u = 1 ∧ b u = dualNorm ρ b}

/-- Definitional set equality for `PaperLib.Convex.normingDirections`. -/
lemma normingDirections_def (ρ : Seminorm ℝ X) (b : StrongDual ℝ X) :
    normingDirections ρ b = {u | ρ u = 1 ∧ b u = dualNorm ρ b} := by
  rw [normingDirections]

/-- Characterization of membership in `PaperLib.Convex.normingDirections`. -/
@[simp, grind =]
lemma mem_normingDirections_iff {ρ : Seminorm ℝ X} {b : StrongDual ℝ X} {u : X} :
    u ∈ normingDirections ρ b ↔ ρ u = 1 ∧ b u = dualNorm ρ b := by
  rw [normingDirections]
  rfl

/-- The norming directions of the zero functional form the entire unit `ρ`-sphere. -/
@[simp, grind =]
theorem normingDirections_zero (ρ : Seminorm ℝ X) :
    normingDirections ρ (0 : StrongDual ℝ X) = {u : X | ρ u = 1} := by
  ext u
  simp [mem_normingDirections_iff]

/-- Scaling criterion for norming directions: for `r > 0` and `ρ z = r`, `b z = -r * dualNorm ρ b`
holds if and only if `-r⁻¹ • z ∈ normingDirections ρ b`. -/
theorem apply_eq_neg_mul_dualNorm_iff (ρ : Seminorm ℝ X) (b : StrongDual ℝ X) {r : ℝ}
    (hr : 0 < r) {z : X} (hz : ρ z = r) :
    b z = -r * dualNorm ρ b ↔ (-r⁻¹ • z) ∈ normingDirections ρ b := by
  rw [mem_normingDirections_iff]
  have hnorm : ρ (-r⁻¹ • z) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hr), hz,
      inv_mul_cancel₀ hr.ne']
  have heval : b (-r⁻¹ • z) = -r⁻¹ * b z := by
    rw [map_smul, smul_eq_mul]
  refine ⟨fun h ↦ ⟨hnorm, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · rw [heval, h]
    field_simp [hr.ne']
  · rw [heval] at h
    calc
      b z = (-r) * (-r⁻¹ * b z) := by field_simp [hr.ne']
      _ = -r * dualNorm ρ b := by rw [h]

end DualNormBasic

section DualNormAmbient

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- With respect to the ambient `normSeminorm ℝ X`, `PaperLib.Convex.dualNorm` coincides with the
operator norm `‖b‖` on any real normed space. -/
theorem dualNorm_normSeminorm_eq_norm (b : StrongDual ℝ X) :
    dualNorm (normSeminorm ℝ X) b = ‖b‖ := by
  have hbdd : BddAbove ((fun z : X ↦ b z) '' {z : X | normSeminorm ℝ X z ≤ 1}) := by
    refine ⟨‖b‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ ≤ 1 := by simpa [coe_normSeminorm] using hz
    have hbz : b z ≤ ‖b‖ * ‖z‖ :=
      (le_abs_self (b z)).trans (by simpa [Real.norm_eq_abs] using b.le_opNorm z)
    exact hbz.trans (mul_le_of_le_one_right (norm_nonneg b) hz')
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, by simp, map_zero b⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ ≤ 1 := by simpa [coe_normSeminorm] using hz
    have hbz : b z ≤ ‖b‖ * ‖z‖ :=
      (le_abs_self (b z)).trans (by simpa [Real.norm_eq_abs] using b.le_opNorm z)
    exact hbz.trans (mul_le_of_le_one_right (norm_nonneg b) hz')
  · refine b.opNorm_le_bound (dualNorm_nonneg _ _) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpos_mem : normSeminorm ℝ X (‖x‖⁻¹ • x) ≤ 1 := by
        simp [coe_normSeminorm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hneg_mem : normSeminorm ℝ X (‖x‖⁻¹ • (-x)) ≤ 1 := by
        simp [coe_normSeminorm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have h1 : b (‖x‖⁻¹ • x) ≤ dualNorm (normSeminorm ℝ X) b :=
        le_csSup hbdd ⟨‖x‖⁻¹ • x, hpos_mem, rfl⟩
      have h2 : b (‖x‖⁻¹ • (-x)) ≤ dualNorm (normSeminorm ℝ X) b :=
        le_csSup hbdd ⟨‖x‖⁻¹ • (-x), hneg_mem, rfl⟩
      rw [map_smul, smul_eq_mul] at h1
      rw [map_smul, map_neg, smul_eq_mul] at h2
      have h1' : b x ≤ dualNorm (normSeminorm ℝ X) b * ‖x‖ := by
        calc
          b x = ‖x‖ * (‖x‖⁻¹ * b x) := by field_simp [hx_pos.ne']
          _ ≤ ‖x‖ * dualNorm (normSeminorm ℝ X) b :=
            mul_le_mul_of_nonneg_left h1 hx_pos.le
          _ = dualNorm (normSeminorm ℝ X) b * ‖x‖ := mul_comm _ _
      have h2' : -b x ≤ dualNorm (normSeminorm ℝ X) b * ‖x‖ := by
        have h2a : ‖x‖⁻¹ * (-b x) ≤ dualNorm (normSeminorm ℝ X) b := by linarith
        calc
          -b x = ‖x‖ * (‖x‖⁻¹ * (-b x)) := by field_simp [hx_pos.ne']
          _ ≤ ‖x‖ * dualNorm (normSeminorm ℝ X) b :=
            mul_le_mul_of_nonneg_left h2a hx_pos.le
          _ = dualNorm (normSeminorm ℝ X) b * ‖x‖ := mul_comm _ _
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, h1'⟩

end DualNormAmbient

section DualNormFiniteDim

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- For a definite norm `ρ` on a finite-dimensional real normed space, the image of the closed
unit `ρ`-ball under any `b : StrongDual ℝ X` is bounded above. -/
theorem bddAbove_dualNorm_image {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    (b : StrongDual ℝ X) :
    BddAbove ((fun z : X ↦ b z) '' {z : X | ρ z ≤ 1}) := by
  obtain ⟨m, hm, hle⟩ := exists_pos_mul_norm_le_of_isDefiniteNorm hρ
  refine ⟨‖b‖ / m, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz_norm : ‖z‖ ≤ 1 / m := (le_div_iff₀' hm).mpr ((hle z).trans hz)
  have hbz : b z ≤ ‖b‖ * ‖z‖ :=
    (le_abs_self (b z)).trans (by simpa [Real.norm_eq_abs] using b.le_opNorm z)
  exact hbz.trans ((mul_le_mul_of_nonneg_left hz_norm (norm_nonneg b)).trans_eq (by ring))

/-- **One-sided dual-norm Cauchy--Schwarz inequality**: for any definite norm `ρ` on a
finite-dimensional real normed space, `b x ≤ dualNorm ρ b * ρ x`. -/
theorem apply_le_dualNorm_mul {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    (b : StrongDual ℝ X) (x : X) :
    b x ≤ dualNorm ρ b * ρ x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpx : 0 < ρ x := hρ.pos_iff.mpr hx
    have hmem : (ρ x)⁻¹ • x ∈ {z : X | ρ z ≤ 1} := by
      rw [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpx.le),
        inv_mul_cancel₀ hpx.ne']
    have hsup : b ((ρ x)⁻¹ • x) ≤ dualNorm ρ b :=
      le_csSup (bddAbove_dualNorm_image hρ b) ⟨(ρ x)⁻¹ • x, hmem, rfl⟩
    rw [map_smul, smul_eq_mul] at hsup
    exact ((inv_mul_le_iff₀ hpx).mp hsup).trans_eq (mul_comm _ _)

/-- **Two-sided dual-norm Cauchy--Schwarz inequality**: for any definite norm `ρ` on a
finite-dimensional real normed space, `|b x| ≤ dualNorm ρ b * ρ x`. -/
theorem abs_apply_le_dualNorm_mul {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    (b : StrongDual ℝ X) (x : X) :
    |b x| ≤ dualNorm ρ b * ρ x := by
  refine abs_le.mpr ⟨?_, apply_le_dualNorm_mul hρ b x⟩
  have hneg := apply_le_dualNorm_mul hρ b (-x)
  rw [map_neg, map_neg_eq_map] at hneg
  linarith

/-- Universal characterization of `dualNorm ρ b ≤ C` when `ρ` is a definite norm. -/
theorem dualNorm_le_iff {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    {b : StrongDual ℝ X} {C : ℝ} :
    dualNorm ρ b ≤ C ↔ ∀ z : X, ρ z ≤ 1 → b z ≤ C := by
  rw [dualNorm_def, csSup_le_iff (bddAbove_dualNorm_image hρ b) ⟨0, 0, by simp, map_zero b⟩]
  simp

/-- Existential attainment characterization of `C ≤ dualNorm ρ b` in finite dimensions when `ρ`
is a definite norm. -/
theorem le_dualNorm_iff {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    {b : StrongDual ℝ X} {C : ℝ} :
    C ≤ dualNorm ρ b ↔ ∃ z : X, ρ z ≤ 1 ∧ C ≤ b z := by
  refine ⟨fun hC ↦ ?_, fun ⟨z, hz, hCz⟩ ↦ ?_⟩
  · obtain ⟨z₀, hz₀, hz₀_max⟩ := (isCompact_seminormClosedBall hρ 1).exists_isMaxOn
      ⟨0, by simp⟩ b.continuous.continuousOn
    have heq : dualNorm ρ b = b z₀ := by
      refine le_antisymm ?_ (le_csSup (bddAbove_dualNorm_image hρ b) ⟨z₀, hz₀, rfl⟩)
      exact (dualNorm_le_iff hρ).mpr fun z hz ↦ hz₀_max hz
    exact ⟨z₀, hz₀, hC.trans_eq heq⟩
  · exact hCz.trans (le_csSup (bddAbove_dualNorm_image hρ b) ⟨z, hz, rfl⟩)

/-- Subadditivity of `PaperLib.Convex.dualNorm` for a definite norm on a finite-dimensional
space. -/
theorem dualNorm_add_le {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    (b₁ b₂ : StrongDual ℝ X) :
    dualNorm ρ (b₁ + b₂) ≤ dualNorm ρ b₁ + dualNorm ρ b₂ := by
  refine (dualNorm_le_iff hρ).mpr fun z hz ↦ ?_
  have h1 : b₁ z ≤ dualNorm ρ b₁ :=
    le_csSup (bddAbove_dualNorm_image hρ b₁) ⟨z, hz, rfl⟩
  have h2 : b₂ z ≤ dualNorm ρ b₂ :=
    le_csSup (bddAbove_dualNorm_image hρ b₂) ⟨z, hz, rfl⟩
  exact add_le_add h1 h2

/-- Definiteness of `PaperLib.Convex.dualNorm`: `dualNorm ρ b = 0` iff `b = 0`. -/
theorem dualNorm_eq_zero_iff {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ) {b : StrongDual ℝ X} :
    dualNorm ρ b = 0 ↔ b = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h ↦ by simp [h]⟩
  have hle := abs_apply_le_dualNorm_mul hρ b x
  rw [h, zero_mul] at hle
  exact abs_nonpos_iff.mp hle

/-- Continuity of `PaperLib.Convex.dualNorm ρ : StrongDual ℝ X → ℝ` for any definite norm `ρ` on a
finite-dimensional real normed space. -/
theorem continuous_dualNorm {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ) :
    Continuous (dualNorm ρ) := by
  obtain ⟨m, hm, hle⟩ := exists_pos_mul_norm_le_of_isDefiniteNorm hρ
  have hbound : ∀ b : StrongDual ℝ X, dualNorm ρ b ≤ m⁻¹ * ‖b‖ := by
    intro b
    refine (dualNorm_le_iff hρ).mpr fun z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ m⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_div_iff₀' hm).mpr ((hle z).trans hz)
    have hbz : b z ≤ ‖b‖ * ‖z‖ :=
      (le_abs_self (b z)).trans (by simpa [Real.norm_eq_abs] using b.le_opNorm z)
    exact hbz.trans ((mul_le_mul_of_nonneg_left hz_norm (norm_nonneg b)).trans_eq (mul_comm _ _))
  refine (LipschitzWith.of_dist_le_mul (K := ⟨m⁻¹, inv_nonneg.mpr hm.le⟩) fun b₁ b₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : dualNorm ρ b₁ - dualNorm ρ b₂ ≤ dualNorm ρ (b₁ - b₂) := by
    have htri := dualNorm_add_le hρ b₂ (b₁ - b₂)
    rw [add_sub_cancel] at htri
    linarith
  have h2 : dualNorm ρ b₂ - dualNorm ρ b₁ ≤ dualNorm ρ (b₁ - b₂) := by
    have htri := dualNorm_add_le hρ b₁ (b₂ - b₁)
    rw [add_sub_cancel, ← neg_sub b₁ b₂, dualNorm_neg] at htri
    linarith
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hbound (b₁ - b₂))

/-- The set of norming directions `PaperLib.Convex.normingDirections ρ b` is compact when `ρ` is a
definite norm on a finite-dimensional real normed space. -/
theorem isCompact_normingDirections {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    (b : StrongDual ℝ X) :
    IsCompact (normingDirections ρ b) := by
  have heq : normingDirections ρ b = {u : X | ρ u = 1} ∩ b ⁻¹' {dualNorm ρ b} := by
    ext u
    simp [mem_normingDirections_iff]
  rw [heq]
  exact (isCompact_seminormSphere hρ 1).inter_right (isClosed_singleton.preimage b.continuous)

/-- On a nontrivial finite-dimensional real normed space, every functional `b : StrongDual ℝ X`
admits at least one norming direction with respect to any definite norm `ρ`. -/
theorem nonempty_normingDirections [Nontrivial X] {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    (b : StrongDual ℝ X) :
    (normingDirections ρ b).Nonempty := by
  by_cases hb : b = 0
  · subst hb
    rw [normingDirections_zero]
    exact seminormSphere_nonempty hρ zero_le_one
  · obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := (isCompact_seminormClosedBall hρ 1).exists_isMaxOn
      ⟨0, by simp⟩ b.continuous.continuousOn
    have hdual_eq : dualNorm ρ b = b u₀ :=
      le_antisymm ((dualNorm_le_iff hρ).mpr fun z hz ↦ hu₀_max hz)
        (le_csSup (bddAbove_dualNorm_image hρ b) ⟨u₀, hu₀_mem, rfl⟩)
    have hdual_pos : 0 < dualNorm ρ b :=
      lt_of_le_of_ne (dualNorm_nonneg ρ b) (fun h ↦ hb ((dualNorm_eq_zero_iff hρ).mp h.symm))
    have hbu₀_pos : 0 < b u₀ := hdual_eq ▸ hdual_pos
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hbu₀_pos
    have hpu₀_pos : 0 < ρ u₀ := hρ.pos_iff.mpr hu₀_ne
    have hpu₀_eq : ρ u₀ = 1 := by
      refine le_antisymm hu₀_mem ?_
      by_contra hlt
      push Not at hlt
      have hunit : (ρ u₀)⁻¹ • u₀ ∈ {z : X | ρ z ≤ 1} := by
        rw [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpu₀_pos.le),
          inv_mul_cancel₀ hpu₀_pos.ne']
      have hmax : b ((ρ u₀)⁻¹ • u₀) ≤ b u₀ := hu₀_max hunit
      rw [map_smul, smul_eq_mul] at hmax
      have hstrict : b u₀ < (ρ u₀)⁻¹ * b u₀ :=
        lt_mul_left hbu₀_pos ((one_lt_inv₀ hpu₀_pos).mpr hlt)
      linarith
    exact ⟨u₀, hpu₀_eq, hdual_eq.symm⟩

/-- **Sphere minimization attainment**: on a nontrivial finite-dimensional real normed space, for
any definite norm `ρ`, `b : StrongDual ℝ X`, and `r ≥ 0`, the minimum of `b` over the `ρ`-sphere
`{z : X | ρ z = r}` is `-r * dualNorm ρ b` and is attained. -/
theorem isLeast_apply_on_seminormSphere [Nontrivial X] {ρ : Seminorm ℝ X} (hρ : IsDefiniteNorm ρ)
    (b : StrongDual ℝ X) {r : ℝ} (hr : 0 ≤ r) :
    IsLeast ((fun z : X ↦ b z) '' {z : X | ρ z = r}) (-r * dualNorm ρ b) := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · refine ⟨0, by simp, by simp⟩
    · obtain ⟨u, hu⟩ := nonempty_normingDirections hρ b
      rw [mem_normingDirections_iff] at hu
      refine ⟨(-r) • u, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos,
          hu.1, mul_one]
      · dsimp only
        rw [map_smul, smul_eq_mul, hu.2]
  · rintro _ ⟨z, hz, rfl⟩
    have hneg := apply_le_dualNorm_mul hρ b (-z)
    rw [map_neg, map_neg_eq_map, hz] at hneg
    linarith

end DualNormFiniteDim

/-! ### 4. Ellipsoidal Matrix Norms and Their Duals -/

section EllipsoidNorm

open Matrix

private lemma convexOn_quadForm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : ∀ u v : Fin n → ℝ, u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := fun u v ↦ by
    rw [dotProduct_mulVec, dotProduct_comm (u ᵥ* H) v, ← mulVec_transpose,
      (by simpa [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq : Hᵀ = H)]
  have hpos : 0 ≤ (x.ofLp - y.ofLp) ⬝ᵥ (H *ᵥ (x.ofLp - y.ofLp)) :=
    hH.posSemidef.dotProduct_mulVec_nonneg (x.ofLp - y.ofLp)
  have hexpand :
      (a • x.ofLp + b • y.ofLp) ⬝ᵥ (H *ᵥ (a • x.ofLp + b • y.ofLp)) =
        a ^ 2 * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) +
          2 * (a * b) * (x.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) +
          b ^ 2 * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hxy : y.ofLp ⬝ᵥ (H *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (H *ᵥ y.ofLp) := hsymm y.ofLp x.ofLp
    rw [hxy]
    ring
  have hdiff :
      (x.ofLp - y.ofLp) ⬝ᵥ (H *ᵥ (x.ofLp - y.ofLp)) =
        x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) - 2 * (x.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) +
          y.ofLp ⬝ᵥ (H *ᵥ y.ofLp) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm y.ofLp x.ofLp]
    ring
  have hcomb : (a • x + b • y).ofLp = a • x.ofLp + b • y.ofLp := by
    ext i
    simp
  have hnonneg : 0 ≤ a * b * ((x.ofLp - y.ofLp) ⬝ᵥ (H *ᵥ (x.ofLp - y.ofLp))) :=
    mul_nonneg (mul_nonneg ha hb) hpos
  dsimp only
  rw [hcomb, hexpand, smul_eq_mul, smul_eq_mul]
  rw [hdiff] at hnonneg
  have hsub :
      a * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + b * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) -
          (a ^ 2 * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + 2 * (a * b) * (x.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) +
            b ^ 2 * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp))) =
        a * b * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) - 2 * (x.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) +
          y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) := by
    calc
      a * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + b * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) -
          (a ^ 2 * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + 2 * (a * b) * (x.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) +
            b ^ 2 * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)))
          = (a * (a + b) - a ^ 2) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) -
              2 * (a * b) * (x.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) +
              (b * (a + b) - b ^ 2) * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) := by rw [hab]; ring
      _ = a * b * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) - 2 * (x.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) +
            y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)) := by ring
  linarith

private lemma smul_quadForm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (c • x).ofLp ⬝ᵥ (H *ᵥ (c • x).ofLp) = c ^ 2 * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) := by
  have hof : (c • x).ofLp = c • x.ofLp := by ext i; simp
  rw [hof, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The ellipsoidal norm `x ↦ √(xᵀ H x)` induced by a positive-definite real matrix `H` on
`EuclideanSpace ℝ (Fin n)`, constructed via `TauCeti.squareRootSeminorm`. -/
noncomputable def ellipsoidSeminorm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.squareRootSeminorm (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⬝ᵥ (H *ᵥ x.ofLp))
    (convexOn_quadForm hH) (smul_quadForm H)

/-- Evaluation formula for `PaperLib.Convex.ellipsoidSeminorm`. -/
@[simp, grind =]
theorem ellipsoidSeminorm_apply {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidSeminorm hH x = Real.sqrt (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) :=
  TauCeti.squareRootSeminorm_apply (convexOn_quadForm hH) (smul_quadForm H) x

/-- The ellipsoidal seminorm of a positive-definite matrix is a definite norm. -/
theorem isDefiniteNorm_ellipsoidSeminorm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    IsDefiniteNorm (ellipsoidSeminorm hH) := by
  intro x hx
  rw [ellipsoidSeminorm_apply] at hx
  have hnonneg : 0 ≤ x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) := hH.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hzero : x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) = 0 := (Real.sqrt_eq_zero hnonneg).mp hx
  by_contra hne
  have hof : x.ofLp ≠ 0 := fun h ↦ hne ((WithLp.equiv 2 (Fin n → ℝ)).injective h)
  exact (hH.dotProduct_mulVec_pos hof).ne' hzero

/-- **Dual norm of an ellipsoidal norm**: for `H.PosDef` and `b : EuclideanSpace ℝ (Fin n)`, the
dual norm of `InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b` with respect to
`ellipsoidSeminorm hH` equals `√(bᵀ H⁻¹ b)`. -/
theorem dualNorm_ellipsoidSeminorm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) :
    dualNorm (ellipsoidSeminorm hH)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b) =
      Real.sqrt (b.ofLp ⬝ᵥ (H⁻¹ *ᵥ b.ofLp)) := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hof_ne : b.ofLp ≠ 0 := fun h ↦ hb ((WithLp.equiv 2 (Fin n → ℝ)).injective h)
    have ha_pos : 0 < b.ofLp ⬝ᵥ (H⁻¹ *ᵥ b.ofLp) := hH.inv.dotProduct_mulVec_pos hof_ne
    set a : ℝ := b.ofLp ⬝ᵥ (H⁻¹ *ᵥ b.ofLp)
    have hdet_unit : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH.isUnit
    have hmul_inv : H *ᵥ (H⁻¹ *ᵥ b.ofLp) = b.ofLp := by
      rw [mulVec_mulVec, mul_nonsing_inv H hdet_unit, one_mulVec]
    have hinv_symm' : (H⁻¹ *ᵥ b.ofLp) ⬝ᵥ b.ofLp = a := by
      rw [dotProduct_comm]
    have hinner : ∀ z : EuclideanSpace ℝ (Fin n),
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b z = b.ofLp ⬝ᵥ z.ofLp := fun z ↦ by
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      simp [dotProduct, mul_comm]
    refine le_antisymm ?_ ?_
    · refine (dualNorm_le_iff (isDefiniteNorm_ellipsoidSeminorm hH)).mpr fun z hz ↦ ?_
      rw [ellipsoidSeminorm_apply] at hz
      have hc_nonneg : 0 ≤ z.ofLp ⬝ᵥ (H *ᵥ z.ofLp) := hH.posSemidef.dotProduct_mulVec_nonneg z.ofLp
      have hc_le : z.ofLp ⬝ᵥ (H *ᵥ z.ofLp) ≤ 1 := by
        have := Real.sq_sqrt hc_nonneg
        nlinarith [Real.sqrt_nonneg (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp))]
      let p : ℝ := b.ofLp ⬝ᵥ z.ofLp
      let t : ℝ := p / a
      let w : Fin n → ℝ := t • (H⁻¹ *ᵥ b.ofLp) - z.ofLp
      have hw_nonneg : 0 ≤ w ⬝ᵥ (H *ᵥ w) := hH.posSemidef.dotProduct_mulVec_nonneg w
      have hHw : H *ᵥ w = t • b.ofLp - H *ᵥ z.ofLp := by
        dsimp [w]
        rw [mulVec_sub, mulVec_smul, hmul_inv]
      have hsymm_bz : (H⁻¹ *ᵥ b.ofLp) ⬝ᵥ (H *ᵥ z.ofLp) = p := by
        rw [dotProduct_mulVec, ← mulVec_transpose,
          (by simpa [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq : Hᵀ = H),
          hmul_inv]
      have hw_eq : w ⬝ᵥ (H *ᵥ w) = t ^ 2 * a - 2 * t * p + (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp)) := by
        dsimp [w]
        have hp_comm : z.ofLp ⬝ᵥ b.ofLp = b.ofLp ⬝ᵥ z.ofLp := dotProduct_comm z.ofLp b.ofLp
        rw [hHw, sub_dotProduct, dotProduct_sub, dotProduct_sub]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hinv_symm', hsymm_bz, hp_comm]
        change t * (t * a) - t * p - (t * p - z.ofLp ⬝ᵥ (H *ᵥ z.ofLp)) = _
        ring
      have hp_sq : p ^ 2 ≤ a := by
        have hq : 0 ≤ t ^ 2 * a - 2 * t * p + (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp)) := hw_eq ▸ hw_nonneg
        have hqa : t ^ 2 * a - 2 * t * p = -(p ^ 2 / a) := by
          dsimp [t]
          field_simp [ha_pos.ne']
          ring
        rw [hqa] at hq
        have hdiv : p ^ 2 / a ≤ z.ofLp ⬝ᵥ (H *ᵥ z.ofLp) := by linarith
        exact (div_le_iff₀ ha_pos).mp (hdiv.trans hc_le) |>.trans_eq (one_mul a)
      rw [hinner z]
      exact (le_abs_self p).trans (Real.abs_le_sqrt hp_sq)
    · let u : EuclideanSpace ℝ (Fin n) := (Real.sqrt a)⁻¹ • WithLp.toLp 2 (H⁻¹ *ᵥ b.ofLp)
      have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hu_norm : ellipsoidSeminorm hH u ≤ 1 := by
        rw [ellipsoidSeminorm_apply]
        have hu_of : u.ofLp = (Real.sqrt a)⁻¹ • (H⁻¹ *ᵥ b.ofLp) := by
          ext i
          simp [u]
        have hu_quad : u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) = 1 := by
          rw [hu_of, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            hmul_inv, hinv_symm']
          have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_pos.le
          calc
            (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a)
                = (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a)) := by rw [hsq]
            _ = 1 := by field_simp [hsqrt_pos.ne']
        rw [hu_quad, Real.sqrt_one]
      have hu_eval : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b u = Real.sqrt a := by
        rw [hinner u]
        have hu_of : u.ofLp = (Real.sqrt a)⁻¹ • (H⁻¹ *ᵥ b.ofLp) := by
          ext i
          simp [u]
        rw [hu_of, dotProduct_smul, smul_eq_mul, dotProduct_comm b.ofLp _, hinv_symm']
        have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_pos.le
        calc
          (Real.sqrt a)⁻¹ * a = (Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a) := by rw [hsq]
          _ = Real.sqrt a := by field_simp [hsqrt_pos.ne']
      exact (le_dualNorm_iff (isDefiniteNorm_ellipsoidSeminorm hH)).mpr
        ⟨u, hu_norm, hu_eval.ge⟩

end EllipsoidNorm

/-! ### 5. Concrete Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private theorem weighted_ellipsoidSeminorm_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 12]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, 4 / 15]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 2, -4 / 3]
    ∃ hH : H.PosDef,
      IsDefiniteNorm (ellipsoidSeminorm hH) ∧
      ellipsoidSeminorm hH (EuclideanSpace.single 0 1) ≠
        normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) ∧
      dualNorm (ellipsoidSeminorm hH)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b) = 5 ∧
      u ∈ normingDirections (ellipsoidSeminorm hH)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b) ∧
      ellipsoidSeminorm hH z = 5 ∧
      IsLeast ((fun w ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b w) ''
        {w | ellipsoidSeminorm hH w = 5})
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b z) := by
  intro H b u z
  have hH : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdef : IsDefiniteNorm (ellipsoidSeminorm hH) := isDefiniteNorm_ellipsoidSeminorm hH
  have hne_euclid :
      ellipsoidSeminorm hH (EuclideanSpace.single 0 1) ≠
        normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) := by
    have h1 : ellipsoidSeminorm hH (EuclideanSpace.single 0 1) = 2 := by
      rw [ellipsoidSeminorm_apply]
      have hdot : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp ⬝ᵥ
          (H *ᵥ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp) = 4 := by
        simp [H, dotProduct, Matrix.mulVec_diagonal, EuclideanSpace.single]
      rw [hdot, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) = 1 := by
      simp [coe_normSeminorm]
    rw [h1, h2]
    norm_num
  have hdual :
      dualNorm (ellipsoidSeminorm hH)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b) = 5 := by
    rw [dualNorm_ellipsoidSeminorm]
    have hinv : H⁻¹ = Matrix.diagonal ![(4 : ℝ)⁻¹, 9⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [show H = Matrix.diagonal ![4, 9] from rfl, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i <;> simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    have hdot : b.ofLp ⬝ᵥ (H⁻¹ *ᵥ b.ofLp) = 25 := by
      rw [hinv]
      simp [b, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      norm_num
    rw [hdot, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu_mem :
      u ∈ normingDirections (ellipsoidSeminorm hH)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b) := by
    rw [mem_normingDirections_iff, hdual]
    refine ⟨?_, ?_⟩
    · rw [ellipsoidSeminorm_apply]
      have hdot : u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) = 1 := by
        simp [H, u, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
        norm_num
      rw [hdot, Real.sqrt_one]
    · rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      simp [b, u, Fin.sum_univ_two]
      norm_num
  have hz_norm : ellipsoidSeminorm hH z = 5 := by
    rw [ellipsoidSeminorm_apply]
    have hdot : z.ofLp ⬝ᵥ (H *ᵥ z.ofLp) = 25 := by
      simp [H, z, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      norm_num
    rw [hdot, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz_eval : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b z = -25 := by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp [b, z, Fin.sum_univ_two]
    norm_num
  have hleast :
      IsLeast ((fun w ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b w) ''
        {w | ellipsoidSeminorm hH w = 5})
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b z) := by
    have h0 := isLeast_apply_on_seminormSphere hdef
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) b) (show (0 : ℝ) ≤ 5 by norm_num)
    rwa [hdual, show (-5 : ℝ) * 5 = -25 by norm_num, ← hz_eval] at h0
  exact ⟨hH, hdef, hne_euclid, hdual, hu_mem, hz_norm, hleast⟩

private theorem not_isDefiniteNorm_coordSeminorm_witness :
    let ρ₀ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (normSeminorm ℝ ℝ).comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap
    let b₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 1)
    ¬ IsDefiniteNorm ρ₀ ∧
      (¬ ∃ m > 0, ∀ x : EuclideanSpace ℝ (Fin 2), m * ‖x‖ ≤ ρ₀ x) ∧
      ¬ IsCompact {x : EuclideanSpace ℝ (Fin 2) | ρ₀ x ≤ 1} ∧
      ¬ BddAbove ((fun z ↦ b₁ z) '' {z : EuclideanSpace ℝ (Fin 2) | ρ₀ z ≤ 1}) := by
  intro ρ₀ b₁
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp [e₁] at h1
  have hρ₀_e₁ : ρ₀ e₁ = 0 := by
    simp [ρ₀, e₁, Seminorm.comp_apply, coe_normSeminorm]
  have hnot_def : ¬ IsDefiniteNorm ρ₀ := fun h ↦ he₁_ne (h e₁ hρ₀_e₁)
  have hnot_lower : ¬ ∃ m > 0, ∀ x : EuclideanSpace ℝ (Fin 2), m * ‖x‖ ≤ ρ₀ x := by
    rintro ⟨m, hm, hle⟩
    have h0 := hle e₁
    rw [hρ₀_e₁] at h0
    have hnorm : 0 < ‖e₁‖ := norm_pos_iff.mpr he₁_ne
    linarith [mul_pos hm hnorm]
  have hnot_bdd : ¬ BddAbove ((fun z ↦ b₁ z) '' {z : EuclideanSpace ℝ (Fin 2) | ρ₀ z ≤ 1}) := by
    rintro ⟨C, hC⟩
    let t : ℝ := max C 0 + 1
    have hmem : t • e₁ ∈ {z : EuclideanSpace ℝ (Fin 2) | ρ₀ z ≤ 1} := by
      rw [Set.mem_ofPred_eq, map_smul_eq_mul, hρ₀_e₁, mul_zero]
      exact zero_le_one
    have hle := hC ⟨t • e₁, hmem, rfl⟩
    have heval : b₁ (t • e₁) = t := by
      rw [map_smul, smul_eq_mul]
      have h1 : b₁ e₁ = 1 := by
        simp [b₁, e₁, InnerProductSpace.toDual_apply_apply]
      rw [h1, mul_one]
    dsimp only at hle
    rw [heval] at hle
    linarith [le_max_left C 0]
  have hnot_compact : ¬ IsCompact {x : EuclideanSpace ℝ (Fin 2) | ρ₀ x ≤ 1} := fun hcomp ↦
    hnot_bdd (hcomp.image b₁.continuous).bddAbove
  exact ⟨hnot_def, hnot_lower, hnot_compact, hnot_bdd⟩

end Witnesses

end PaperLib.Convex
