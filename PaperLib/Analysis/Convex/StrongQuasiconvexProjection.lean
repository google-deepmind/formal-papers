/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Strongly Quasiconvex Functions, Generalized Projections, and Closed Cone Hulls

This module develops strongly quasiconvex potentials, strictly convex sets, generalized
`φ`-projections onto convex sets and proper cones, first-order gradient characterizations, and
closed convex cone hulls:

1. **Strictly convex sets and strongly quasiconvex functions**: `Convex.IsStrictlyConvexSet` and
   `Convex.IsStronglyQuasiconvex`, their sublevel characterization for continuous functions,
   preservation under strictly monotone postcomposition, inner-product norm and squared-norm
   witnesses, and uniqueness of minimizers on convex sets.
2. **Generalized `φ`-projection and `φ`-distance**: `Convex.generalizedProj` and
   `Convex.generalizedDist`, idempotence, fixed-point and zero-distance characterizations,
   invariance under strictly monotone postcomposition, existence and uniqueness in proper normed
   spaces under bounded sublevel sets (in particular coercivity along `Filter.cocompact`), and
   agreement with the Euclidean metric projection on complete real inner product spaces.
3. **First-order gradient optimality characterizations**: necessary variational inequality on convex
   sets, sharp sufficient condition under nonvanishing gradient (or zero residual), and exact
   characterizations for convex sets and `ProperCone`s, accompanied by a smooth coercive strongly
   quasiconvex counterexample (`Convex.flatStationaryPotential`) showing sharpness of the
   nonvanishing-gradient hypothesis.
4. **Closed convex cone hull**: `Convex.closedConvexConeHull`, minimality among `ProperCone`s, and
   exact description of its polar cone `ProperCone.polar`.

## Main declarations

* `Convex.IsStrictlyConvexSet`, `Convex.IsStronglyQuasiconvex`,
  `Convex.isStronglyQuasiconvex_iff_isStrictlyConvexSet_sublevel_and_interior_lt`,
  `Convex.IsStronglyQuasiconvex.unique_isMinOn_sub`.
* `Convex.generalizedProj`, `Convex.generalizedDist`, `Convex.eq_generalizedProj_iff_isMinOn`,
  `Convex.generalizedProj_comp_eq`, `Convex.existsUnique_isMinOn_sub_of_isBounded_sublevel`,
  `Convex.eq_generalizedProj_norm_iff_inner_le_zero`,
  `Convex.generalizedProj_norm_properCone_eq_proj`.
* `Convex.isMinOn_sub_iff_inner_gradient_le_zero`,
  `Convex.eq_generalizedProj_iff_inner_gradient_le_zero`,
  `Convex.isMinOn_sub_properCone_iff_gradient`,
  `Convex.eq_generalizedProj_properCone_iff_gradient`, `Convex.flatStationaryPotential`.
* `Convex.closedConvexConeHull`, `Convex.closedConvexConeHull_minimal`,
  `Convex.mem_polar_closedConvexConeHull_iff`.
-/

@[expose] public section

open scoped Topology

namespace Convex

/-! ### Strictly convex sets and strongly quasiconvex functions -/

section StrictlyConvexSet
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- A subset `C` of a real topological vector space is *strictly convex* if it is convex and every
open segment between distinct points of `C` lies in `interior C`. -/
def IsStrictlyConvexSet (C : Set E) : Prop :=
  Convex ℝ C ∧
    ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → u ≠ v → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      t • u + (1 - t) • v ∈ interior C

/-- Definitional equality for `Convex.IsStrictlyConvexSet`. -/
lemma isStrictlyConvexSet_def (C : Set E) :
    IsStrictlyConvexSet C =
      (Convex ℝ C ∧ ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → u ≠ v → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        t • u + (1 - t) • v ∈ interior C) := rfl

/-- Characterization of `Convex.IsStrictlyConvexSet`. -/
@[simp, grind =] lemma isStrictlyConvexSet_iff {C : Set E} :
    IsStrictlyConvexSet C ↔
      Convex ℝ C ∧ ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → u ≠ v → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        t • u + (1 - t) • v ∈ interior C := .rfl
end StrictlyConvexSet

section StronglyQuasiconvex
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A real-valued function `φ` on a real vector space is *strongly quasiconvex* if for every pair
of distinct points `x ≠ y` and every `t ∈ (0, 1)`, `φ (t • x + (1 - t) • y) < max (φ x) (φ y)`. -/
def IsStronglyQuasiconvex (φ : E → ℝ) : Prop :=
  ∀ ⦃x y : E⦄, x ≠ y → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → φ (t • x + (1 - t) • y) < max (φ x) (φ y)

/-- Definitional equality for `Convex.IsStronglyQuasiconvex`. -/
lemma isStronglyQuasiconvex_def (φ : E → ℝ) :
    IsStronglyQuasiconvex φ =
      ∀ ⦃x y : E⦄, x ≠ y → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        φ (t • x + (1 - t) • y) < max (φ x) (φ y) := rfl

/-- Characterization of `Convex.IsStronglyQuasiconvex`. -/
@[simp, grind =] lemma isStronglyQuasiconvex_iff {φ : E → ℝ} :
    IsStronglyQuasiconvex φ ↔
      ∀ ⦃x y : E⦄, x ≠ y → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        φ (t • x + (1 - t) • y) < max (φ x) (φ y) := .rfl

/-- Every strongly quasiconvex function is quasiconvex on `Set.univ`. -/
theorem IsStronglyQuasiconvex.quasiconvexOn {φ : E → ℝ} (hφ : IsStronglyQuasiconvex φ) :
    QuasiconvexOn ℝ Set.univ φ := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [← add_smul, hab, one_smul, max_self]
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · rw [add_zero] at hab; subst hab; simp
      · have hba : b = 1 - a := by linarith
        subst hba; exact (hφ hxy ha' (by linarith)).le

/-- Every sublevel set `{x | φ x ≤ a}` of a strongly quasiconvex function is convex. -/
theorem IsStronglyQuasiconvex.convex_sublevel {φ : E → ℝ} (hφ : IsStronglyQuasiconvex φ) (a : ℝ) :
    Convex ℝ {x | φ x ≤ a} := by simpa using hφ.quasiconvexOn a

/-- Every globally strictly convex function is strongly quasiconvex. -/
theorem StrictConvexOn.isStronglyQuasiconvex {φ : E → ℝ} (hφ : StrictConvexOn ℝ Set.univ φ) :
    IsStronglyQuasiconvex φ := by
  intro x y hxy t ht0 ht1
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hlt := hφ.2 trivial trivial hxy ht0 h1t (add_sub_cancel t 1)
  have hle : t * φ x + (1 - t) * φ y ≤ max (φ x) (φ y) := by
    nlinarith [le_max_left (φ x) (φ y), le_max_right (φ x) (φ y)]
  simpa [smul_eq_mul] using hlt.trans_le hle

/-- Postcomposing a strongly quasiconvex function `φ` with a function strictly monotone on a set
containing `Set.range φ` preserves strong quasiconvexity. -/
theorem IsStronglyQuasiconvex.comp_strictMonoOn {φ : E → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hφ : IsStronglyQuasiconvex φ) (hf : StrictMonoOn f s) (hmem : ∀ x, φ x ∈ s) :
    IsStronglyQuasiconvex (f ∘ φ) := by
  intro x y hxy t ht0 ht1
  have hlt : φ (t • x + (1 - t) • y) < max (φ x) (φ y) := hφ hxy ht0 ht1
  rcases le_total (φ x) (φ y) with hle | hle
  · rw [max_eq_right hle] at hlt
    exact (hf (hmem _) (hmem y) hlt).trans_le (le_max_right _ _)
  · rw [max_eq_left hle] at hlt
    exact (hf (hmem _) (hmem x) hlt).trans_le (le_max_left _ _)

/-- A nonnegative strongly quasiconvex function vanishing at `0` is strictly positive away from
`0`. -/
theorem IsStronglyQuasiconvex.pos_of_ne_zero {φ : E → ℝ} (hφ : IsStronglyQuasiconvex φ)
    (hnonneg : ∀ z, 0 ≤ φ z) (hzero : φ 0 = 0) {z : E} (hz : z ≠ 0) : 0 < φ z := by
  by_contra hle
  have hφz : φ z = 0 := le_antisymm (not_lt.mp hle) (hnonneg z)
  have hlt := hφ hz (t := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  rw [hφz, hzero, max_self] at hlt
  linarith [hnonneg ((2⁻¹ : ℝ) • z + (1 - 2⁻¹ : ℝ) • (0 : E))]

/-- A strongly quasiconvex function has at most one minimizer on any convex set. -/
theorem IsStronglyQuasiconvex.unique_isMinOn {φ : E → ℝ} (hφ : IsStronglyQuasiconvex φ)
    {C : Set E} (hC : Convex ℝ C) {p q : E} (hp : p ∈ C) (hq : q ∈ C)
    (hminp : IsMinOn φ C p) (hminq : IsMinOn φ C q) : p = q := by
  by_contra hpq
  have hm : (2⁻¹ : ℝ) • p + (1 - 2⁻¹ : ℝ) • q ∈ C :=
    hC hp hq (by norm_num) (by norm_num) (by norm_num)
  have hlt : φ ((2⁻¹ : ℝ) • p + (1 - 2⁻¹ : ℝ) • q) < max (φ p) (φ q) :=
    hφ hpq (by norm_num) (by norm_num)
  have heq : φ p = φ q := le_antisymm (hminp hq) (hminq hp)
  rw [heq, max_self] at hlt
  exact not_lt_of_ge (hminq hm) hlt
end StronglyQuasiconvex

section StronglyQuasiconvexGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Translating and reflecting a strongly quasiconvex function `φ` by `y ↦ x - y` preserves strong
quasiconvexity. -/
theorem IsStronglyQuasiconvex.comp_sub_left {φ : E → ℝ} (hφ : IsStronglyQuasiconvex φ) (x : E) :
    IsStronglyQuasiconvex (fun y ↦ φ (x - y)) := by
  intro y₁ y₂ hy t ht0 ht1
  have hne : x - y₁ ≠ x - y₂ := fun h ↦ hy (sub_right_inj.mp h)
  have hcomb : x - (t • y₁ + (1 - t) • y₂) = t • (x - y₁) + (1 - t) • (x - y₂) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, add_sub_cancel, one_smul]
  dsimp only
  rw [hcomb]
  exact hφ hne ht0 ht1

/-- For a strongly quasiconvex function `φ`, the displacement function `y ↦ φ (x - y)` has at most
one minimizer on any convex set `C`. -/
theorem IsStronglyQuasiconvex.unique_isMinOn_sub {φ : E → ℝ} (hφ : IsStronglyQuasiconvex φ)
    {C : Set E} (hC : Convex ℝ C) {x p q : E} (hp : p ∈ C) (hq : q ∈ C)
    (hminp : IsMinOn (fun y ↦ φ (x - y)) C p) (hminq : IsMinOn (fun y ↦ φ (x - y)) C q) :
    p = q :=
  (hφ.comp_sub_left x).unique_isMinOn hC hp hq hminp hminq
end StronglyQuasiconvexGroup

section SublevelTopology

/-- Every sublevel set of a continuous strongly quasiconvex function is strictly convex. -/
theorem IsStronglyQuasiconvex.isStrictlyConvexSet_sublevel {E : Type*} [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace E] {φ : E → ℝ} (hcont : Continuous φ)
    (hφ : IsStronglyQuasiconvex φ) (a : ℝ) : IsStrictlyConvexSet {x | φ x ≤ a} := by
  refine ⟨hφ.convex_sublevel a, fun u hu v hv huv t ht0 ht1 ↦ ?_⟩
  refine mem_interior.mpr ⟨{x | φ x < a}, fun _ hz ↦ Set.mem_ofPred_eq.mpr (le_of_lt hz),
    isOpen_lt hcont continuous_const, ?_⟩
  exact (hφ huv ht0 ht1).trans_le (max_le hu hv)

/-- Sublevel characterization of continuous strongly quasiconvex functions on a nontrivial real
topological vector space: `φ` is strongly quasiconvex if and only if every sublevel set
`{x | φ x ≤ a}` is strictly convex and its interior is contained in `{x | φ x < a}`. -/
theorem isStronglyQuasiconvex_iff_isStrictlyConvexSet_sublevel_and_interior_lt {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [Nontrivial E] {φ : E → ℝ} (hcont : Continuous φ) :
    IsStronglyQuasiconvex φ ↔
      (∀ a : ℝ, IsStrictlyConvexSet {x | φ x ≤ a}) ∧
        ∀ a : ℝ, interior {x | φ x ≤ a} ⊆ {x | φ x < a} := by
  refine ⟨fun hφ ↦ ⟨hφ.isStrictlyConvexSet_sublevel hcont, fun a x hx ↦ ?_⟩, fun ⟨hsc, hint⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hcont_line : Continuous (fun t : ℝ ↦ x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ ↦ x + t • v) ⁻¹' {z | φ z ≤ a} ∈ 𝓝 (0 : ℝ) := by
      have h0 : x + (0 : ℝ) • v ∈ interior {z | φ z ≤ a} := by simpa using hx
      exact hcont_line.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h0)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hpos : x + (ε / 2) • v ∈ {z | φ z ≤ a} := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith)
    have hneg : x + (-(ε / 2)) • v ∈ {z | φ z ≤ a} :=
      hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (by positivity)]
        linarith)
    have hne : x + (ε / 2) • v ≠ x + (-(ε / 2)) • v := by
      intro heq
      have hsub : ε • v = 0 := by
        have h1 : (ε / 2) • v = (-(ε / 2)) • v := add_left_cancel heq
        have h2 : (ε / 2) • v - (-(ε / 2)) • v = 0 := sub_eq_zero.mpr h1
        rwa [neg_smul, sub_neg_eq_add, ← add_smul, add_halves] at h2
      rcases smul_eq_zero.mp hsub with hε0 | hv0
      · exact hε.ne' hε0
      · exact hv hv0
    have hmid : (2⁻¹ : ℝ) • (x + (ε / 2) • v) + (1 - 2⁻¹ : ℝ) • (x + (-(ε / 2)) • v) = x := by
      module
    have hlt := hφ hne (t := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
    rw [hmid] at hlt
    exact hlt.trans_le (max_le hpos hneg)
  · intro x y hxy t ht0 ht1
    let a := max (φ x) (φ y)
    have hx : x ∈ {z | φ z ≤ a} := Set.mem_ofPred_eq.mpr (le_max_left _ _)
    have hy : y ∈ {z | φ z ≤ a} := Set.mem_ofPred_eq.mpr (le_max_right _ _)
    exact hint a ((hsc a).2 hx hy hxy ht0 ht1)
end SublevelTopology

section InnerProductWitnesses

private lemma norm_sq_convex_comb_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (t : ℝ) :
    ‖t • x + (1 - t) • y‖ ^ 2 =
      t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Every closed ball `Metric.closedBall c r` in a real inner product space is strictly convex. -/
theorem isStrictlyConvexSet_closedBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : H) (r : ℝ) : IsStrictlyConvexSet (Metric.closedBall c r) := by
  refine ⟨convex_closedBall c r, fun u hu v hv huv t ht0 ht1 ↦ ?_⟩
  refine interior_mono Metric.ball_subset_closedBall ?_
  rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_eq_norm]
  rw [Metric.mem_closedBall, dist_eq_norm] at hu hv
  have hr : 0 ≤ r := (norm_nonneg _).trans hu
  have hsub : t • u + (1 - t) • v - c = t • (u - c) + (1 - t) • (v - c) := by module
  have hne : u - c ≠ v - c := fun h ↦ huv (sub_left_inj.mp h)
  have hdiff_pos : 0 < ‖(u - c) - (v - c)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsq : ‖t • u + (1 - t) • v - c‖ ^ 2 < r ^ 2 := by
    rw [hsub, norm_sq_convex_comb_eq]
    have hu2 : ‖u - c‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (u - c)]
    have hv2 : ‖v - c‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (v - c)]
    nlinarith [mul_pos (mul_pos ht0 h1t) hdiff_pos]
  nlinarith [norm_nonneg (t • u + (1 - t) • v - c)]

/-- The nonnegative orthant in `EuclideanSpace ℝ (Fin 2)` is a nontrivial closed convex set that is
not strictly convex. -/
theorem not_isStrictlyConvexSet_nonnegOrthant :
    ¬ IsStrictlyConvexSet
      (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hsc
  let u : EuclideanSpace ℝ (Fin 2) := 0
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu : u ∈ ProperCone.nonnegOrthant (Fin 2) := (ProperCone.nonnegOrthant (Fin 2)).zero_mem
  have hv : v ∈ ProperCone.nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> simp [v]
  have huv : u ≠ v := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    simp [u, v] at h0
  have hmem := hsc.2 hu hv huv (t := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  have hpos := (ProperCone.mem_interior_nonnegOrthant_iff.mp hmem) 1
  simp [u, v] at hpos

/-- The squared norm `x ↦ ‖x‖ ^ 2` on a real inner product space is strongly quasiconvex. -/
theorem isStronglyQuasiconvex_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsStronglyQuasiconvex (fun x : H ↦ ‖x‖ ^ 2) := by
  intro x y hxy t ht0 ht1
  dsimp only
  rw [norm_sq_convex_comb_eq]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hdiff : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hmax : t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 ≤ max (‖x‖ ^ 2) (‖y‖ ^ 2) := by
    nlinarith [le_max_left (‖x‖ ^ 2) (‖y‖ ^ 2), le_max_right (‖x‖ ^ 2) (‖y‖ ^ 2)]
  nlinarith [mul_pos (mul_pos ht0 h1t) hdiff]

/-- The norm `x ↦ ‖x‖` on a real inner product space is strongly quasiconvex. -/
theorem isStronglyQuasiconvex_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsStronglyQuasiconvex (fun x : H ↦ ‖x‖) := by
  have hcomp : (fun x : H ↦ ‖x‖) = Real.sqrt ∘ (fun x : H ↦ ‖x‖ ^ 2) := by
    ext x; simp [Real.sqrt_sq (norm_nonneg x)]
  rw [hcomp]
  exact isStronglyQuasiconvex_norm_sq.comp_strictMonoOn (s := Set.Ici 0)
    (fun _ ha _ _ hab ↦ Real.sqrt_lt_sqrt ha hab) (fun x ↦ Set.mem_Ici.mpr (sq_nonneg ‖x‖))

/-- Every sublevel set of the constant-zero function on `ℝ` is strictly convex. -/
theorem isStrictlyConvexSet_sublevel_const_zero (a : ℝ) :
    IsStrictlyConvexSet {_x : ℝ | (0 : ℝ) ≤ a} := by
  by_cases ha : 0 ≤ a
  · have hset : {_x : ℝ | (0 : ℝ) ≤ a} = Set.univ := by ext x; simp [ha]
    rw [hset]; exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ ↦ by simp⟩
  · have hset : {_x : ℝ | (0 : ℝ) ≤ a} = ∅ := by ext x; simp [ha]
    rw [hset]; exact ⟨convex_empty, fun _ hu ↦ False.elim hu⟩

/-- The constant-zero function on `ℝ` is not strongly quasiconvex (showing that strict convexity of
all sublevel sets alone does not imply strong quasiconvexity). -/
theorem not_isStronglyQuasiconvex_const_zero : ¬ IsStronglyQuasiconvex (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro h
  have hlt := h (x := (0 : ℝ)) (y := 1) zero_ne_one (t := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  simp at hlt
end InnerProductWitnesses

/-! ### Generalized `φ`-projection and `φ`-distance -/

section GeneralizedProjDefs
variable {E : Type*} [Sub E]

/-- The generalized `φ`-projection of `x` onto `C`, selecting a minimizer of `y ↦ φ (x - y)` over
`C` when one exists and defaulting to `x` otherwise. -/
noncomputable def generalizedProj (φ : E → ℝ) (C : Set E) (x : E) : E :=
  @dite E (∃ p ∈ C, IsMinOn (fun y ↦ φ (x - y)) C p) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ x)

/-- Definitional formula for `Convex.generalizedProj`. -/
lemma generalizedProj_def (φ : E → ℝ) (C : Set E) (x : E) :
    generalizedProj φ C x =
      @dite E (∃ p ∈ C, IsMinOn (fun y ↦ φ (x - y)) C p) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ x) :=
  rfl

/-- Whenever `y ↦ φ (x - y)` attains a minimum on `C`, `generalizedProj φ C x` lies in `C`. -/
theorem generalizedProj_mem {φ : E → ℝ} {C : Set E} {x : E}
    (h : ∃ p ∈ C, IsMinOn (fun y ↦ φ (x - y)) C p) : generalizedProj φ C x ∈ C := by
  simp only [generalizedProj_def, h, ↓reduceDIte]; exact h.choose_spec.1

/-- Whenever `y ↦ φ (x - y)` attains a minimum on `C`, `generalizedProj φ C x` minimizes
`y ↦ φ (x - y)` on `C`. -/
theorem isMinOn_sub_generalizedProj {φ : E → ℝ} {C : Set E} {x : E}
    (h : ∃ p ∈ C, IsMinOn (fun y ↦ φ (x - y)) C p) :
    IsMinOn (fun y ↦ φ (x - y)) C (generalizedProj φ C x) := by
  simp only [generalizedProj_def, h, ↓reduceDIte]; exact h.choose_spec.2

/-- Outside the attainment locus of `y ↦ φ (x - y)` on `C`, `generalizedProj φ C x` defaults to
`x`. -/
lemma generalizedProj_of_not_exists {φ : E → ℝ} {C : Set E} {x : E}
    (h : ¬ ∃ p ∈ C, IsMinOn (fun y ↦ φ (x - y)) C p) : generalizedProj φ C x = x := by
  simp only [generalizedProj_def, h, ↓reduceDIte]

/-- The generalized `φ`-distance from `x` to `C`, defined as `φ (x - generalizedProj φ C x)`. -/
noncomputable def generalizedDist (φ : E → ℝ) (C : Set E) (x : E) : ℝ :=
  φ (x - generalizedProj φ C x)

/-- Definitional equality for `Convex.generalizedDist`. -/
lemma generalizedDist_def (φ : E → ℝ) (C : Set E) (x : E) :
    generalizedDist φ C x = φ (x - generalizedProj φ C x) := rfl

/-- If `φ` is everywhere nonnegative, then `generalizedDist φ C x` is nonnegative. -/
theorem generalizedDist_nonneg {φ : E → ℝ} (hnonneg : ∀ z, 0 ≤ φ z) (C : Set E) (x : E) :
    0 ≤ generalizedDist φ C x :=
  hnonneg _
end GeneralizedProjDefs

section GeneralizedProjAPI
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Uniqueness characterization of `generalizedProj φ C x` for a strongly quasiconvex potential `φ`
on a convex set `C`. -/
theorem eq_generalizedProj_iff_isMinOn {φ : E → ℝ} {C : Set E} {x p : E}
    (hφ : IsStronglyQuasiconvex φ) (hC : Convex ℝ C)
    (hex : ∃ q ∈ C, IsMinOn (fun y ↦ φ (x - y)) C q) :
    p = generalizedProj φ C x ↔ p ∈ C ∧ IsMinOn (fun y ↦ φ (x - y)) C p := by
  refine ⟨?_, fun ⟨hp, hmin⟩ ↦ hφ.unique_isMinOn_sub hC hp (generalizedProj_mem hex) hmin
    (isMinOn_sub_generalizedProj hex)⟩
  rintro rfl
  exact ⟨generalizedProj_mem hex, isMinOn_sub_generalizedProj hex⟩

/-- For a nonnegative strongly quasiconvex potential `φ` with `φ 0 = 0`, points in a convex set `C`
are fixed by `generalizedProj φ C`. -/
theorem generalizedProj_eq_self_of_mem {φ : E → ℝ} {C : Set E} {x : E}
    (hnonneg : ∀ z, 0 ≤ φ z) (hzero : φ 0 = 0) (hφ : IsStronglyQuasiconvex φ) (hC : Convex ℝ C)
    (hx : x ∈ C) : generalizedProj φ C x = x := by
  have hmin : IsMinOn (fun y ↦ φ (x - y)) C x := fun y _ ↦ by
    change φ (x - x) ≤ φ (x - y); rw [sub_self, hzero]; exact hnonneg _
  exact ((eq_generalizedProj_iff_isMinOn hφ hC ⟨x, hx, hmin⟩).mpr ⟨hx, hmin⟩).symm

/-- Idempotence of `generalizedProj φ C` wherever a minimizer exists. -/
theorem generalizedProj_idem {φ : E → ℝ} {C : Set E} {x : E}
    (hnonneg : ∀ z, 0 ≤ φ z) (hzero : φ 0 = 0) (hφ : IsStronglyQuasiconvex φ) (hC : Convex ℝ C)
    (hex : ∃ q ∈ C, IsMinOn (fun y ↦ φ (x - y)) C q) :
    generalizedProj φ C (generalizedProj φ C x) = generalizedProj φ C x :=
  generalizedProj_eq_self_of_mem hnonneg hzero hφ hC (generalizedProj_mem hex)

/-- Fixed-point characterization of `generalizedProj φ C`: `generalizedProj φ C x = x ↔ x ∈ C`. -/
theorem generalizedProj_eq_self_iff {φ : E → ℝ} {C : Set E} {x : E}
    (hnonneg : ∀ z, 0 ≤ φ z) (hzero : φ 0 = 0) (hφ : IsStronglyQuasiconvex φ) (hC : Convex ℝ C)
    (hex : ∃ q ∈ C, IsMinOn (fun y ↦ φ (x - y)) C q) :
    generalizedProj φ C x = x ↔ x ∈ C :=
  ⟨fun h ↦ h ▸ generalizedProj_mem hex, generalizedProj_eq_self_of_mem hnonneg hzero hφ hC⟩

/-- Zero-distance characterization: `generalizedDist φ C x = 0 ↔ x ∈ C`. -/
theorem generalizedDist_eq_zero_iff {φ : E → ℝ} {C : Set E} {x : E}
    (hnonneg : ∀ z, 0 ≤ φ z) (hzero : φ 0 = 0) (hφ : IsStronglyQuasiconvex φ) (hC : Convex ℝ C)
    (hex : ∃ q ∈ C, IsMinOn (fun y ↦ φ (x - y)) C q) :
    generalizedDist φ C x = 0 ↔ x ∈ C := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ ?_⟩
  · rw [generalizedDist_def] at h0
    have hsub : x - generalizedProj φ C x = 0 := by
      by_contra hne; exact (hφ.pos_of_ne_zero hnonneg hzero hne).ne' h0
    rw [sub_eq_zero.mp hsub]; exact generalizedProj_mem hex
  · rw [generalizedDist_def, generalizedProj_eq_self_of_mem hnonneg hzero hφ hC hx, sub_self, hzero]

/-- Invariance of the generalized projection under postcomposition with a strictly monotone scalar
function on a set containing `Set.range φ`. -/
theorem generalizedProj_comp_eq {φ : E → ℝ} {f : ℝ → ℝ} {s : Set ℝ} {C : Set E} {x : E}
    (hf : StrictMonoOn f s) (hmem : ∀ z, φ z ∈ s) (hφ : IsStronglyQuasiconvex φ)
    (hC : Convex ℝ C) (hex : ∃ q ∈ C, IsMinOn (fun y ↦ φ (x - y)) C q) :
    generalizedProj (f ∘ φ) C x = generalizedProj φ C x := by
  have hmin : IsMinOn (fun y ↦ (f ∘ φ) (x - y)) C (generalizedProj φ C x) := fun y hy ↦
    hf.monotoneOn (hmem _) (hmem _) (isMinOn_sub_generalizedProj hex hy)
  have hex' : ∃ q ∈ C, IsMinOn (fun y ↦ (f ∘ φ) (x - y)) C q :=
    ⟨generalizedProj φ C x, generalizedProj_mem hex, hmin⟩
  exact ((eq_generalizedProj_iff_isMinOn (hφ.comp_strictMonoOn hf hmem) hC hex').mpr
    ⟨generalizedProj_mem hex, hmin⟩).symm
end GeneralizedProjAPI

section GeneralizedProjExistence

/-- If `φ : E → ℝ` tends to `+∞` along `Filter.cocompact E`, then every sublevel set
`{z : E | φ z ≤ a}` is bounded. -/
theorem isBounded_sublevel_of_tendsto_cocompact {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ}
    (hφ : Filter.Tendsto φ (Filter.cocompact E) Filter.atTop) (a : ℝ) :
    Bornology.IsBounded {z : E | φ z ≤ a} := by
  have hmem : {z : E | a + 1 ≤ φ z} ∈ Filter.cocompact E := Filter.tendsto_atTop.mp hφ (a + 1)
  obtain ⟨K, hKcomp, hKsub⟩ := Filter.mem_cocompact.mp hmem
  refine hKcomp.isBounded.subset fun z hz ↦ ?_
  by_contra hzK
  have hge : a + 1 ≤ φ z := hKsub hzK
  linarith [show φ z ≤ a from hz]

/-- Existence and uniqueness of generalized `φ`-projections onto nonempty closed convex sets in a
proper real normed space (in particular, any finite-dimensional real normed space) when `φ` is
continuous, strongly quasiconvex, and has bounded sublevel sets. -/
theorem existsUnique_isMinOn_sub_of_isBounded_sublevel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} {C : Set E}
    (hcont : Continuous φ) (hφ : IsStronglyQuasiconvex φ)
    (hbdd : ∀ a, Bornology.IsBounded {z : E | φ z ≤ a})
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) (x : E) :
    ∃! p, p ∈ C ∧ IsMinOn (fun y ↦ φ (x - y)) C p := by
  obtain ⟨y₀, hy₀⟩ := hCne
  let a : ℝ := φ (x - y₀)
  let S : Set E := C ∩ {y : E | φ (x - y) ≤ a}
  have hSne : S.Nonempty := ⟨y₀, hy₀, Set.mem_ofPred_eq.mpr le_rfl⟩
  have hScl : IsClosed S :=
    hCcl.inter (isClosed_Iic.preimage (hcont.comp (continuous_const.sub continuous_id)))
  have hSbdd : Bornology.IsBounded S := by
    have hsub : S ⊆ (fun z ↦ x - z) '' {z : E | φ z ≤ a} := fun y hy ↦
      ⟨x - y, hy.2, sub_sub_cancel x y⟩
    have hlip : LipschitzWith 1 (fun z : E ↦ x - z) := by
      simpa using (LipschitzWith.const x).sub LipschitzWith.id
    exact (hlip.isBounded_image (hbdd a)).subset hsub
  have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hScl hSbdd
  obtain ⟨p, hpS, hpmin⟩ :=
    hScomp.exists_isMinOn hSne (hcont.comp (continuous_const.sub continuous_id)).continuousOn
  have hpminC : IsMinOn (fun y ↦ φ (x - y)) C p := fun y hy ↦ by
    by_cases hya : φ (x - y) ≤ a
    · exact hpmin ⟨hy, hya⟩
    · exact le_trans hpS.2 (le_of_not_ge hya)
  exact ⟨p, ⟨hpS.1, hpminC⟩, fun q ⟨hq, hqmin⟩ ↦ hφ.unique_isMinOn_sub hC hq hpS.1 hqmin hpminC⟩

/-- In a proper real normed space, if `φ` is continuous, strongly quasiconvex, and has bounded
sublevel sets, then the generalized `φ`-distance `Convex.generalizedDist φ C` to any nonempty
closed convex set `C` is continuous. -/
theorem continuous_generalizedDist_of_isBounded_sublevel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} {C : Set E}
    (hcont : Continuous φ) (hφ : IsStronglyQuasiconvex φ)
    (hbdd : ∀ a, Bornology.IsBounded {z : E | φ z ≤ a})
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) :
    Continuous (generalizedDist φ C) := by
  have hex : ∀ x : E, ∃ p ∈ C, IsMinOn (fun y ↦ φ (x - y)) C p := fun x ↦
    let ⟨p, hp, _⟩ := existsUnique_isMinOn_sub_of_isBounded_sublevel hcont hφ hbdd hCne hCcl hC x
    ⟨p, hp.1, hp.2⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set p₀ := generalizedProj φ C x₀
  have hp₀_mem : p₀ ∈ C := generalizedProj_mem (hex x₀)
  -- Upper bound: `generalizedDist φ C x ≤ φ (x - p₀) < generalizedDist φ C x₀ + ε` near `x₀`.
  have hupper : ∀ᶠ x in nhds x₀, generalizedDist φ C x < generalizedDist φ C x₀ + ε := by
    have hcx : ContinuousAt (fun x : E ↦ φ (x - p₀)) x₀ :=
      (hcont.comp (continuous_id.sub continuous_const)).continuousAt
    have hlt : φ (x₀ - p₀) < generalizedDist φ C x₀ + ε := by
      rw [generalizedDist_def]
      linarith
    filter_upwards [hcx.eventually (gt_mem_nhds hlt)] with x hx
    exact lt_of_le_of_lt (isMinOn_sub_generalizedProj (hex x) hp₀_mem) hx
  -- Lower bound: if `generalizedDist φ C x ≤ generalizedDist φ C x₀ - ε` along `x_n → x₀`,
  -- compactness of sublevel sets yields a cluster point `p ∈ C` with `φ (x₀ - p) ≤ d(x₀) - ε`.
  have hlower : ∀ᶠ x in nhds x₀, generalizedDist φ C x₀ - ε < generalizedDist φ C x := by
    by_contra hnot
    have hfreq : ∀ n : ℕ, ∃ x : E,
        dist x x₀ < (1 : ℝ) / ((n : ℝ) + 1) ∧
          generalizedDist φ C x ≤ generalizedDist φ C x₀ - ε := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      by_contra hall
      push Not at hall
      refine hnot (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hpos) fun x hx ↦ ?_)
      exact hall x (Metric.mem_ball.mp hx)
    choose u hu_dist hu_le using hfreq
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds x₀) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn ↦ lt_trans (hu_dist n) ?_⟩
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hn1]
      have h1 : 1 < δ * (N : ℝ) := (div_lt_iff₀ hδ).mp hN |>.trans_eq (mul_comm _ _)
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    let p : ℕ → E := fun n ↦ generalizedProj φ C (u n)
    have hp_mem : ∀ n, p n ∈ C := fun n ↦ generalizedProj_mem (hex (u n))
    let a : ℝ := generalizedDist φ C x₀ - ε
    have hz_mem : ∀ n, u n - p n ∈ {z : E | φ z ≤ a} := fun n ↦ hu_le n
    have hz_cl : IsClosed {z : E | φ z ≤ a} := isClosed_Iic.preimage hcont
    have hz_comp : IsCompact {z : E | φ z ≤ a} :=
      Metric.isCompact_of_isClosed_isBounded hz_cl (hbdd a)
    obtain ⟨z₀, hz₀_mem, φsub, hφsub_mono, hz_tendsto⟩ :=
      hz_comp.tendsto_subseq (x := fun n ↦ u n - p n) hz_mem
    have hp_tendsto : Filter.Tendsto (fun n ↦ p (φsub n)) Filter.atTop (nhds (x₀ - z₀)) := by
      have hsub := (hu_tendsto.comp hφsub_mono.tendsto_atTop).sub hz_tendsto
      simpa only [Function.comp_apply, sub_sub_cancel] using hsub
    have hxz_mem : x₀ - z₀ ∈ C :=
      hCcl.mem_of_tendsto hp_tendsto (Filter.Eventually.of_forall fun n ↦ hp_mem (φsub n))
    have hmin_x₀ : generalizedDist φ C x₀ ≤ φ (x₀ - (x₀ - z₀)) :=
      isMinOn_sub_generalizedProj (hex x₀) hxz_mem
    rw [sub_sub_cancel] at hmin_x₀
    have hz₀_le : φ z₀ ≤ generalizedDist φ C x₀ - ε := hz₀_mem
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hupper.and hlower)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨hup, hlo⟩ := hball hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end GeneralizedProjExistence

section EuclideanAgreement
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence and uniqueness of the Euclidean norm minimizer on any nonempty closed convex subset of
a complete real inner product space. -/
theorem existsUnique_isMinOn_norm_sub {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) (x : H) : ∃! p, p ∈ C ∧ IsMinOn (fun y ↦ ‖x - y‖) C p := by
  obtain ⟨p, hp, hinf⟩ := exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hC x
  have hmin : IsMinOn (fun y ↦ ‖x - y‖) C p := fun y hy ↦ by
    change ‖x - p‖ ≤ ‖x - y‖; rw [hinf]
    exact ciInf_le (f := fun w : C ↦ ‖x - w.val‖) ⟨(0 : ℝ), fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩
      ⟨y, hy⟩
  exact ⟨p, ⟨hp, hmin⟩, fun q ⟨hq, hqmin⟩ ↦
    isStronglyQuasiconvex_norm.unique_isMinOn_sub hC hq hp hqmin hmin⟩

/-- Variational inequality characterization of the generalized projection with respect to the
Hilbert norm. -/
theorem eq_generalizedProj_norm_iff_inner_le_zero {C : Set H} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hC : Convex ℝ C) {x p : H} :
    p = generalizedProj (fun z : H ↦ ‖z‖) C x ↔ p ∈ C ∧ ∀ y ∈ C, inner ℝ (x - p) (y - p) ≤ 0 := by
  have hex : ∃ q ∈ C, IsMinOn (fun y ↦ ‖x - y‖) C q :=
    let ⟨q, hq, _⟩ := existsUnique_isMinOn_norm_sub hCne hCcl hC x; ⟨q, hq⟩
  rw [eq_generalizedProj_iff_isMinOn isStronglyQuasiconvex_norm hC hex]
  refine and_congr_right fun hp ↦ ?_
  rw [← norm_eq_iInf_iff_real_inner_le_zero hC hp]
  have : Nonempty C := hCne.to_subtype
  have hbdd : BddBelow (Set.range fun w : C ↦ ‖x - w.val‖) :=
    ⟨(0 : ℝ), fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩
  refine ⟨fun hmin ↦ le_antisymm (le_ciInf fun w ↦ hmin w.property) (ciInf_le hbdd ⟨p, hp⟩),
    fun heq y hy ↦ by change ‖x - p‖ ≤ ‖x - y‖; rw [heq]; exact ciInf_le hbdd ⟨y, hy⟩⟩

/-- On a proper cone `K` in a complete real inner product space, the norm generalized projection
coincides with `ProperCone.proj`. -/
theorem generalizedProj_norm_properCone_eq_proj (K : ProperCone ℝ H) (x : H) :
    generalizedProj (fun z : H ↦ ‖z‖) (K : Set H) x = K.proj x := by
  symm; rw [eq_generalizedProj_norm_iff_inner_le_zero K.nonempty K.isClosed K.convex]
  exact ProperCone.eq_proj_iff_inner_le_zero.mp rfl

/-- The squared-norm generalized projection agrees with the norm generalized projection on every
nonempty closed convex set in a complete real inner product space. -/
theorem generalizedProj_norm_sq_eq_generalizedProj_norm {C : Set H} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hC : Convex ℝ C) (x : H) :
    generalizedProj (fun z : H ↦ ‖z‖ ^ 2) C x = generalizedProj (fun z : H ↦ ‖z‖) C x := by
  have hex : ∃ q ∈ C, IsMinOn (fun y ↦ ‖x - y‖) C q :=
    let ⟨q, hq, _⟩ := existsUnique_isMinOn_norm_sub hCne hCcl hC x; ⟨q, hq⟩
  exact generalizedProj_comp_eq (f := fun r : ℝ ↦ r ^ 2) (s := Set.Ici 0)
    (fun _ ha _ _ hab ↦ by nlinarith [Set.mem_Ici.mp ha]) (fun z ↦ norm_nonneg z)
    isStronglyQuasiconvex_norm hC hex
end EuclideanAgreement

/-! ### First-order gradient characterizations -/

section GradientCharacterization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_line_gradient {φ : H → ℝ} {a d : H} (hdiff : DifferentiableAt ℝ φ a) :
    HasDerivAt (fun t : ℝ ↦ φ (a + t • d)) (inner ℝ (gradient φ a) d) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ a + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add a
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (a + t • d)) (fderiv ℝ φ a d) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hcomp

private lemma deriv_nonneg_of_eventually_ge {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 ≤ g t) : 0 ≤ d := by
  have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 d) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg
    exact (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ by
      simp [smul_eq_mul]
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, hge] with t ht hgt
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr hgt)

private lemma deriv_nonpos_of_eventually_le {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0) : d ≤ 0 := by
  have hneg : 0 ≤ -d := deriv_nonneg_of_eventually_ge hg.neg (hle.mono fun _ ht ↦ neg_le_neg ht)
  linarith

/-- Necessary first-order variational inequality at a minimizer of `y ↦ φ (x - y)` on a convex set
`C`. -/
theorem inner_gradient_sub_le_zero_of_isMinOn {φ : H → ℝ} {C : Set H} {x p : H}
    (hC : Convex ℝ C) (hp : p ∈ C) (hmin : IsMinOn (fun y ↦ φ (x - y)) C p)
    (hdiff : DifferentiableAt ℝ φ (x - p)) :
    ∀ q ∈ C, inner ℝ (gradient φ (x - p)) (q - p) ≤ 0 := by
  intro q hq
  have hg := hasDerivAt_line_gradient (d := -(q - p)) hdiff
  have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      φ ((x - p) + (0 : ℝ) • (-(q - p))) ≤ φ ((x - p) + t • (-(q - p))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hmem : (1 - t) • p + t • q ∈ C :=
      hC hp hq (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hsub : (x - p) + t • (-(q - p)) = x - ((1 - t) • p + t • q) := by module
    rw [zero_smul, add_zero, hsub]; exact hmin hmem
  have h0 := deriv_nonneg_of_eventually_ge hg hge
  rwa [inner_neg_right, neg_nonneg] at h0

/-- Sharp sufficient first-order variational condition for minimizing `y ↦ φ (x - y)` on a subset
`C` when `φ` is continuous, nonnegative, strongly quasiconvex, vanishes at `0`, and satisfies
`x - p = 0 ∨ gradient φ (x - p) ≠ 0`. -/
theorem isMinOn_sub_of_inner_gradient_le_zero {φ : H → ℝ} {C : Set H} {x p : H}
    (hcont : Continuous φ) (hφ : IsStronglyQuasiconvex φ)
    (hnonneg : ∀ z, 0 ≤ φ z) (hzero : φ 0 = 0)
    (hdiff : DifferentiableAt ℝ φ (x - p)) (hne : x - p = 0 ∨ gradient φ (x - p) ≠ 0)
    (hgrad : ∀ q ∈ C, inner ℝ (gradient φ (x - p)) (q - p) ≤ 0) :
    IsMinOn (fun y ↦ φ (x - y)) C p := by
  intro q hq; change φ (x - p) ≤ φ (x - q)
  rcases hne with hxp | hv
  · rw [hxp, hzero]; exact hnonneg _
  · by_contra hlt; push Not at hlt
    set v : H := gradient φ (x - p)
    have hcont_eps : Continuous (fun ε : ℝ ↦ φ ((x - q) + ε • v)) :=
      hcont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hnhds : {ε : ℝ | φ ((x - q) + ε • v) < φ (x - p)} ∈ 𝓝 (0 : ℝ) :=
      hcont_eps.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hlt))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let ε : ℝ := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hφ_eps : φ ((x - q) + ε • v) < φ (x - p) := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε.le]; dsimp only [ε]; linarith)
    have hne_pt : (x - q) + ε • v ≠ x - p := fun heq ↦ by
      rw [heq] at hφ_eps; exact lt_irrefl _ hφ_eps
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        φ ((x - p) + t • ((p - q) + ε • v)) ≤ φ ((x - p) + (0 : ℝ) • ((p - q) + ε • v)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have hcomb : (x - p) + t • ((p - q) + ε • v) =
          t • ((x - q) + ε • v) + (1 - t) • (x - p) := by module
      have hstrict := hφ hne_pt ht0 ht1
      rw [← hcomb, max_eq_right hφ_eps.le] at hstrict; simpa using hstrict.le
    have hd_nonpos : inner ℝ v ((p - q) + ε • v) ≤ 0 :=
      deriv_nonpos_of_eventually_le (hasDerivAt_line_gradient hdiff) hle
    have hpos : 0 < ε * ‖v‖ ^ 2 := mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have hexpand : inner ℝ v ((p - q) + ε • v) = -inner ℝ v (q - p) + ε * ‖v‖ ^ 2 := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        show p - q = -(q - p) by abel, inner_neg_right]
    linarith [hgrad q hq]

/-- Full first-order gradient characterization of minimizers of `y ↦ φ (x - y)` on a convex set
`C`. -/
theorem isMinOn_sub_iff_inner_gradient_le_zero {φ : H → ℝ} {C : Set H} {x p : H}
    (hcont : Continuous φ) (hφ : IsStronglyQuasiconvex φ) (hnonneg : ∀ z, 0 ≤ φ z)
    (hzero : φ 0 = 0) (hC : Convex ℝ C) (hp : p ∈ C)
    (hdiff : DifferentiableAt ℝ φ (x - p)) (hne : x - p = 0 ∨ gradient φ (x - p) ≠ 0) :
    IsMinOn (fun y ↦ φ (x - y)) C p ↔ ∀ q ∈ C, inner ℝ (gradient φ (x - p)) (q - p) ≤ 0 :=
  ⟨fun hmin ↦ inner_gradient_sub_le_zero_of_isMinOn hC hp hmin hdiff,
    isMinOn_sub_of_inner_gradient_le_zero hcont hφ hnonneg hzero hdiff hne⟩

/-- Full first-order gradient characterization of `generalizedProj φ C x` on a convex set `C`. -/
theorem eq_generalizedProj_iff_inner_gradient_le_zero {φ : H → ℝ} {C : Set H} {x p : H}
    (hcont : Continuous φ) (hφ : IsStronglyQuasiconvex φ) (hnonneg : ∀ z, 0 ≤ φ z)
    (hzero : φ 0 = 0) (hC : Convex ℝ C) (hex : ∃ q ∈ C, IsMinOn (fun y ↦ φ (x - y)) C q)
    (hdiff : DifferentiableAt ℝ φ (x - p)) (hne : x - p = 0 ∨ gradient φ (x - p) ≠ 0) :
    p = generalizedProj φ C x ↔ p ∈ C ∧ ∀ q ∈ C, inner ℝ (gradient φ (x - p)) (q - p) ≤ 0 := by
  rw [eq_generalizedProj_iff_isMinOn hφ hC hex]
  exact and_congr_right fun hp ↦
    isMinOn_sub_iff_inner_gradient_le_zero hcont hφ hnonneg hzero hC hp hdiff hne

private lemma forall_inner_sub_le_zero_properCone_iff {K : ProperCone ℝ H} {p g : H} (hp : p ∈ K) :
    (∀ q ∈ (K : Set H), inner ℝ g (q - p) ≤ 0) ↔ g ∈ K.polar ∧ inner ℝ g p = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hpol, h0⟩ q hq ↦ ?_⟩
  · rw [ProperCone.mem_polar_iff]; intro y hy
    have hle := h (y + p) (K.add_mem hy hp); rwa [add_sub_cancel_right, real_inner_comm] at hle
  · have h1 := h 0 K.zero_mem
    have h2 := h ((2 : ℝ) • p) (K.smul_mem hp zero_le_two)
    rw [zero_sub, inner_neg_right] at h1; rw [show (2 : ℝ) • p - p = p by module] at h2; linarith
  · rw [inner_sub_right, h0, sub_zero, real_inner_comm]
    exact ProperCone.mem_polar_iff.mp hpol q hq

/-- Full first-order gradient complementarity characterization of minimizers of `y ↦ φ (x - y)` on
a proper cone `K`. -/
theorem isMinOn_sub_properCone_iff_gradient {φ : H → ℝ} {K : ProperCone ℝ H} {x p : H}
    (hcont : Continuous φ) (hφ : IsStronglyQuasiconvex φ) (hnonneg : ∀ z, 0 ≤ φ z)
    (hzero : φ 0 = 0) (hp : p ∈ K) (hdiff : DifferentiableAt ℝ φ (x - p))
    (hne : x - p = 0 ∨ gradient φ (x - p) ≠ 0) :
    IsMinOn (fun y ↦ φ (x - y)) (K : Set H) p ↔
      gradient φ (x - p) ∈ K.polar ∧ inner ℝ (gradient φ (x - p)) p = 0 := by
  rw [isMinOn_sub_iff_inner_gradient_le_zero hcont hφ hnonneg hzero K.convex hp hdiff hne,
    forall_inner_sub_le_zero_properCone_iff hp]

/-- Full first-order gradient complementarity characterization of `generalizedProj φ (K : Set H) x`
on a proper cone `K`. -/
theorem eq_generalizedProj_properCone_iff_gradient {φ : H → ℝ} {K : ProperCone ℝ H} {x p : H}
    (hcont : Continuous φ) (hφ : IsStronglyQuasiconvex φ) (hnonneg : ∀ z, 0 ≤ φ z)
    (hzero : φ 0 = 0) (hex : ∃ q ∈ (K : Set H), IsMinOn (fun y ↦ φ (x - y)) (K : Set H) q)
    (hdiff : DifferentiableAt ℝ φ (x - p)) (hne : x - p = 0 ∨ gradient φ (x - p) ≠ 0) :
    p = generalizedProj φ (K : Set H) x ↔
      p ∈ K ∧ gradient φ (x - p) ∈ K.polar ∧ inner ℝ (gradient φ (x - p)) p = 0 := by
  rw [eq_generalizedProj_iff_inner_gradient_le_zero hcont hφ hnonneg hzero K.convex hex hdiff hne]
  exact and_congr_right fun hp ↦ forall_inner_sub_le_zero_properCone_iff hp
end GradientCharacterization

/-! ### Sharpness counterexample for nonvanishing gradient -/

section FlatStationaryCounterexample

/-- The smooth coercive strongly quasiconvex potential `x ↦ (x ^ 2 - 1) ^ 3 + 1` on `ℝ`, which has
a flat stationary point at `x = 1` and witnesses sharpness of `x - p = 0 ∨ gradient φ (x - p) ≠ 0`
in the first-order optimality characterization. -/
def flatStationaryPotential (x : ℝ) : ℝ := (x ^ 2 - 1) ^ 3 + 1

/-- Definitional formula for `Convex.flatStationaryPotential`. -/
lemma flatStationaryPotential_def (x : ℝ) : flatStationaryPotential x = (x ^ 2 - 1) ^ 3 + 1 := rfl

/-- `flatStationaryPotential` is continuous on `ℝ`. -/
theorem continuous_flatStationaryPotential : Continuous flatStationaryPotential :=
  show Continuous fun x : ℝ ↦ (x ^ 2 - 1) ^ 3 + 1 by fun_prop

/-- `flatStationaryPotential` is everywhere differentiable on `ℝ`. -/
theorem differentiable_flatStationaryPotential : Differentiable ℝ flatStationaryPotential :=
  show Differentiable ℝ fun x : ℝ ↦ (x ^ 2 - 1) ^ 3 + 1 by fun_prop

/-- `flatStationaryPotential` is everywhere nonnegative on `ℝ`. -/
theorem flatStationaryPotential_nonneg (x : ℝ) : 0 ≤ flatStationaryPotential x := by
  rw [flatStationaryPotential_def]
  have h1 : (-1 : ℝ) ≤ x ^ 2 - 1 := by nlinarith [sq_nonneg x]
  have h3 : (-1 : ℝ) ^ 3 ≤ (x ^ 2 - 1) ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr h1
  linarith

/-- `flatStationaryPotential` vanishes at `0`. -/
@[simp] lemma flatStationaryPotential_zero : flatStationaryPotential 0 = 0 := by
  norm_num [flatStationaryPotential_def]

/-- `flatStationaryPotential` is strongly quasiconvex on `ℝ`. -/
theorem isStronglyQuasiconvex_flatStationaryPotential :
    IsStronglyQuasiconvex flatStationaryPotential := by
  have hcomp : flatStationaryPotential =
      (fun t : ℝ ↦ (t - 1) ^ 3 + 1) ∘ (fun x : ℝ ↦ ‖x‖ ^ 2) := by
    ext x; simp [flatStationaryPotential_def]
  rw [hcomp]
  refine isStronglyQuasiconvex_norm_sq.comp_strictMonoOn (s := Set.univ) ?_ (fun _ ↦ trivial)
  intro a _ b _ hab
  have hcube : (a - 1) ^ 3 < (b - 1) ^ 3 := Odd.strictMono_pow (by decide : Odd 3) (by linarith)
  linarith

/-- Every sublevel set of `flatStationaryPotential` is bounded. -/
theorem isBounded_sublevel_flatStationaryPotential (a : ℝ) :
    Bornology.IsBounded {x : ℝ | flatStationaryPotential x ≤ a} := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max 2 (|a| + 2))).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_contra hgt; push Not at hgt
  have h2 : 2 < |x| := lt_of_le_of_lt (le_max_left _ _) hgt
  have ha : |a| + 2 < |x| := lt_of_le_of_lt (le_max_right _ _) hgt
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hbase : |a| + 1 < x ^ 2 - 1 := by nlinarith [abs_nonneg a]
  have hcube : (|a| + 1) ^ 3 < (x ^ 2 - 1) ^ 3 := Odd.strictMono_pow (by decide : Odd 3) hbase
  have hbound : a < (|a| + 1) ^ 3 + 1 := by
    nlinarith [le_abs_self a, abs_nonneg a, sq_nonneg (|a| + 1)]
  have hle : (x ^ 2 - 1) ^ 3 + 1 ≤ a := hx
  linarith

/-- The gradient of `flatStationaryPotential` vanishes at `1`. -/
@[simp] theorem gradient_flatStationaryPotential_one :
    gradient flatStationaryPotential (1 : ℝ) = 0 := by
  rw [gradient_eq_deriv']
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * (1 : ℝ) ^ (2 - 1)) 1 :=
    (hasDerivAt_pow 2 (1 : ℝ)).sub_const 1
  have h3 : HasDerivAt flatStationaryPotential
      (3 * ((1 : ℝ) ^ 2 - 1) ^ (3 - 1) * (2 * (1 : ℝ) ^ (2 - 1))) 1 :=
    (h1.pow 3).add_const (1 : ℝ)
  simpa using h3.deriv

/-- At `x = 1` and `p = 0`, `flatStationaryPotential` satisfies the first-order variational
inequality on `Set.Icc (0 : ℝ) 1`, yet `0` is not a minimizer of
`y ↦ flatStationaryPotential (1 - y)`. -/
theorem not_isMinOn_flatStationaryPotential_Icc :
    (∀ q ∈ Set.Icc (0 : ℝ) 1,
        inner ℝ (gradient flatStationaryPotential (1 - 0)) (q - 0) ≤ 0) ∧
      ¬ IsMinOn (fun y ↦ flatStationaryPotential (1 - y)) (Set.Icc (0 : ℝ) 1) 0 := by
  refine ⟨fun q _ ↦ by simp, fun hmin ↦ ?_⟩
  have hle : flatStationaryPotential (1 - 0) ≤ flatStationaryPotential (1 - 1) :=
    hmin (Set.right_mem_Icc.mpr zero_le_one)
  norm_num [flatStationaryPotential_def] at hle

/-- On `Set.Icc (0 : ℝ) 1`, `0 ≠ generalizedProj flatStationaryPotential (Set.Icc 0 1) 1`. -/
theorem zero_ne_generalizedProj_flatStationaryPotential_Icc :
    (0 : ℝ) ≠ generalizedProj flatStationaryPotential (Set.Icc (0 : ℝ) 1) 1 := by
  rw [generalizedProj_eq_self_of_mem flatStationaryPotential_nonneg flatStationaryPotential_zero
    isStronglyQuasiconvex_flatStationaryPotential (convex_Icc 0 1)
    (Set.right_mem_Icc.mpr zero_le_one)]
  exact zero_ne_one

/-- On `ProperCone.positive ℝ ℝ` at `x = 1` and `p = 0`, `flatStationaryPotential` satisfies the
cone gradient complementarity conditions, yet `0` is not a minimizer of
`y ↦ flatStationaryPotential (1 - y)`. -/
theorem not_isMinOn_flatStationaryPotential_positive :
    (gradient flatStationaryPotential (1 - 0) ∈ (ProperCone.positive ℝ ℝ).polar ∧
        inner ℝ (gradient flatStationaryPotential (1 - 0)) (0 : ℝ) = 0) ∧
      ¬ IsMinOn (fun y ↦ flatStationaryPotential (1 - y))
        (ProperCone.positive ℝ ℝ : Set ℝ) 0 := by
  refine ⟨⟨by simp, by simp⟩, fun hmin ↦ ?_⟩
  have hle : flatStationaryPotential (1 - 0) ≤ flatStationaryPotential (1 - 1) :=
    hmin (show (1 : ℝ) ∈ ProperCone.positive ℝ ℝ from zero_le_one)
  norm_num [flatStationaryPotential_def] at hle

/-- On `ProperCone.positive ℝ ℝ`,
`0 ≠ generalizedProj flatStationaryPotential (ProperCone.positive ℝ ℝ) 1`. -/
theorem zero_ne_generalizedProj_flatStationaryPotential_positive :
    (0 : ℝ) ≠ generalizedProj flatStationaryPotential (ProperCone.positive ℝ ℝ : Set ℝ) 1 := by
  rw [generalizedProj_eq_self_of_mem flatStationaryPotential_nonneg flatStationaryPotential_zero
    isStronglyQuasiconvex_flatStationaryPotential (ProperCone.positive ℝ ℝ).convex
    (show (1 : ℝ) ∈ ProperCone.positive ℝ ℝ from zero_le_one)]
  exact zero_ne_one
end FlatStationaryCounterexample

/-! ### Closed convex cone hull -/

section ClosedConvexConeHull
variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
  [Module ℝ E] [ContinuousConstSMul ℝ E]

/-- The smallest closed convex pointed cone (`ProperCone ℝ E`) containing `C : Set E`, constructed
as the topological closure of `PointedCone.hull ℝ C`. -/
def closedConvexConeHull (C : Set E) : ProperCone ℝ E where
  toSubmodule := (PointedCone.hull ℝ C).closure
  isClosed' := isClosed_closure

/-- Definitional carrier equality for `Convex.closedConvexConeHull`. -/
lemma closedConvexConeHull_def (C : Set E) :
    (closedConvexConeHull C : Set E) = closure (PointedCone.hull ℝ C : Set E) := rfl

/-- Every set `C` is contained in its closed convex cone hull `closedConvexConeHull C`. -/
theorem subset_closedConvexConeHull (C : Set E) : C ⊆ (closedConvexConeHull C : Set E) :=
  PointedCone.subset_hull.trans subset_closure

/-- Minimality of `closedConvexConeHull C`: any proper cone containing `C` contains
`closedConvexConeHull C`. -/
theorem closedConvexConeHull_minimal {C : Set E} {K : ProperCone ℝ E} (hCK : C ⊆ (K : Set E)) :
    closedConvexConeHull C ≤ K := by
  change closure (PointedCone.hull ℝ C : Set E) ⊆ (K : Set E)
  exact K.isClosed.closure_subset_iff.mpr (Submodule.span_le.mpr hCK)

/-- Membership in the polar cone of `closedConvexConeHull C` is equivalent to having nonpositive
inner product with every element of `C`. -/
theorem mem_polar_closedConvexConeHull_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} {g : H} :
    g ∈ (closedConvexConeHull C).polar ↔ ∀ z ∈ C, inner ℝ g z ≤ 0 := by
  refine ⟨fun hg z hz ↦ ?_, fun hg ↦ ?_⟩
  · rw [real_inner_comm]
    exact ProperCone.mem_polar_iff.mp hg z (subset_closedConvexConeHull C hz)
  · have hsub : C ⊆ (ProperCone.innerDual ({-g} : Set H) : Set H) := fun z hz ↦ by
      rw [SetLike.mem_coe, ProperCone.mem_innerDual]; rintro y rfl
      rw [inner_neg_left, neg_nonneg]; exact hg z hz
    have hle := closedConvexConeHull_minimal hsub
    rw [ProperCone.mem_polar_iff]; intro x hx
    have h0 : 0 ≤ inner ℝ (-g) x := ProperCone.mem_innerDual.mp (hle hx) rfl
    rwa [inner_neg_left, neg_nonneg, real_inner_comm] at h0
end ClosedConvexConeHull

end Convex
