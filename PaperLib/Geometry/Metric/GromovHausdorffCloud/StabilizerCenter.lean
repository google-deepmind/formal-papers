/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import Mathlib.Logic.Small.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import PaperLib.Topology.MetricSpace.PointedHausdorff
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Completeness, Proper-Class Size, Stabilizers, and Centers of Gromov–Hausdorff Clouds

This module develops the foundational set-theoretic, completeness, and scaling-group structure of
Gromov–Hausdorff clouds `Metric.GHCloud`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Nesterov's point-attached unit simplex construction `Metric.SimplexAttach`, showing that every
  closed ball of radius $\ge 1/2$ around `Metric.GHCloud.basepoint` (and hence every nonempty cloud
  `Metric.GHCloud.{u} X₀`) is not `Small.{u}` (proper-class size).
- The Bogatyi–Tuzhilin completeness theorem `Metric.GHCloud.instCompleteSpace`, proving that every
  Gromov–Hausdorff cloud is a complete metric space via consecutive metric pushouts into a
  completion and Hausdorff convergence in `TopologicalSpace.Closeds`.
- Positive homotheties `Metric.GHCloud.scale`, cloud stabilizer subgroups
  `Metric.GHCloud.stabilizer`, stabilizer self-actions `Metric.GHCloud.stabilizerAct`, cloud
  centers `Metric.GHCloud.IsCenter`, the Bogataya–Bogatyi–Redkozubov–Tuzhilin fixed-point center
  theorem `Metric.GHCloud.existsUnique_isCenter`, discrete subgroup unboundedness helpers, and
  concrete stabilizer and center characterizations for `BoundedGHCloud` and $\mathbb{R}$.

## Main definitions

- `Metric.SimplexAttach`, `Metric.SimplexAttach.inl`, `Metric.SimplexAttach.inr`,
  `Metric.SimplexAttach.instMetricSpace`: point-attached unit simplex construction
  $X \sqcup_{x_0} I$.
- `Metric.GHCloud.cast`, `Metric.GHCloud.castIsometryEquiv`, `Metric.GHCloud.scale`:
  cloud transport and positive homothety maps.
- `Metric.GHCloud.stabilizer`, `Metric.GHCloud.stabilizerAct`, `Metric.GHCloud.IsCenter`,
  `Metric.GHCloud.center`: cloud stabilizer subgroup
  $\mathrm{St}([X_0]) \le \mathbb{R}_{>0}^\times$, stabilizer self-action, center predicate, and
  canonical center.

## Main results

- `Metric.SimplexAttach.correspondenceEGHDist_le_half`,
  `Metric.SimplexAttach.cardinal_lift_le_of_correspondenceEGHDist_lt_half`,
  `Metric.GHCloud.not_small_closedBall`, `Metric.GHCloud.not_small`: proper-class size of
  nonempty Gromov–Hausdorff clouds and closed balls of radius $\ge 1/2$.
- `Metric.GHCloud.isEmpty_of_isEmpty`, `Metric.GHCloud.instCompleteSpace`: completeness of every
  Gromov–Hausdorff cloud.
- `Metric.GHCloud.exists_one_lt_zpow_mem_of_ne_bot`, `Metric.GHCloud.exists_mem_gt_of_ne_bot`,
  `Metric.GHCloud.existsUnique_isCenter`, `Metric.GHCloud.isCenter_center`,
  `Metric.GHCloud.eq_center_of_isCenter`: nontriviality properties of $\mathbb{R}_{>0}^\times$
  subgroups and existence and uniqueness of cloud centers.
- `Metric.GHCloud.stabilizer_ulift_punit`, `Metric.GHCloud.isCenter_boundedGHCloud_basepoint`,
  `Metric.GHCloud.stabilizer_real`, `Metric.GHCloud.isCenter_real_basepoint`: stabilizer and
  center benchmarks for `BoundedGHCloud` and $\mathbb{R}$.

## References

- Bogatyi and Tuzhilin (2021), *arXiv:2110.06101* (completeness of Gromov–Hausdorff clouds).
- Bogataya, Bogatyi, Redkozubov, and Tuzhilin (2022), *arXiv:2202.07337* (positive homotheties,
  stabilizer subgroups, and cloud centers).
- Nesterov (2025), simplex wedge construction and proper-class cardinality of clouds.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI, 2001, Ch. 7,
  ISBN 0-8218-2712-X.
* B. A. Nesterov, *On the Gromov-Hausdorff distance between the cloud of bounded metric spaces
  and a cloud with nontrivial stabilizer*, arXiv:2505.23563 (2025) (source licensed under CC BY
  4.0).

## Tags

Gromov-Hausdorff cloud, completeness, proper class, homothety, stabilizer, cloud center
-/

public section
noncomputable section

open scoped ENNReal NNReal Topology Cardinal

universe u v w

namespace Metric

/-! ### Preliminary Helpers on Nonemptiness and `ScaledMetric` Equivalences -/

/-- If `X` is nonempty and `correspondenceEGHDist X Y < ⊤`, then `Y` is nonempty. -/
theorem nonempty_of_correspondenceEGHDist_lt_top {X Y : Type*} [PseudoMetricSpace X]
    [Nonempty X] [PseudoMetricSpace Y] (h : correspondenceEGHDist X Y < ⊤) : Nonempty Y := by
  by_contra hY
  have htop : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) = ⊤ :=
    iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun hR ↦
      False.elim (hY (hR.nonempty_iff.mp ‹Nonempty X›))
  rw [correspondenceEGHDist_def, htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] at h
  exact lt_irrefl ⊤ h

/-- If `Y` is nonempty and `correspondenceEGHDist X Y < ⊤`, then `X` is nonempty. -/
theorem nonempty_left_of_correspondenceEGHDist_lt_top {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Nonempty Y] (h : correspondenceEGHDist X Y < ⊤) : Nonempty X :=
  nonempty_of_correspondenceEGHDist_lt_top (correspondenceEGHDist_comm X Y ▸ h)

/-- Two empty pseudometric spaces have zero correspondence Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_eq_zero_of_isEmpty {X Y : Type*} [PseudoMetricSpace X] [IsEmpty X]
    [PseudoMetricSpace Y] [IsEmpty Y] : correspondenceEGHDist X Y = 0 := by
  rw [correspondenceEGHDist_def]
  have hle : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) ≤ 0 :=
    iInf₂_le_of_le ∅ (isCorrespondence_empty_iff.mpr ⟨‹IsEmpty X›, ‹IsEmpty Y›⟩)
      edistortion_empty.le
  rw [nonpos_iff_eq_zero.mp hle, ENNReal.zero_div]

namespace ScaledMetric

/-- Canonical isometric equivalence `ScaledMetric 1 X ≃ᵢ X`. -/
@[expose] def oneIsometryEquiv (X : Type*) [PseudoMetricSpace X] : ScaledMetric 1 X ≃ᵢ X where
  toFun := val
  invFun := ofVal 1
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by simp [dist_eq]

@[simp] theorem oneIsometryEquiv_apply {X : Type*} [PseudoMetricSpace X]
    (x : ScaledMetric 1 X) : oneIsometryEquiv X x = x.val := rfl

@[simp] theorem oneIsometryEquiv_symm_apply {X : Type*} [PseudoMetricSpace X] (x : X) :
    (oneIsometryEquiv X).symm x = ofVal 1 x := rfl

/-- Canonical isometric equivalence `ScaledMetric (a * b) X ≃ᵢ ScaledMetric a (ScaledMetric b X)`.
-/
@[expose] def mulIsometryEquiv (a b : ℝ≥0) (X : Type*) [PseudoMetricSpace X] :
    ScaledMetric (a * b) X ≃ᵢ ScaledMetric a (ScaledMetric b X) where
  toFun x := ⟨⟨x.val⟩⟩
  invFun x := ⟨x.val.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_eq, NNReal.coe_mul, mul_assoc]

@[simp] theorem mulIsometryEquiv_apply {a b : ℝ≥0} {X : Type*} [PseudoMetricSpace X]
    (x : ScaledMetric (a * b) X) : mulIsometryEquiv a b X x = ⟨⟨x.val⟩⟩ := rfl

/-- Canonical isometric equivalence for `ℝ≥0ˣ` multiplication on `ScaledMetric`. -/
@[expose] def mulUnitsIsometryEquiv (r s : ℝ≥0ˣ) (X : Type*) [PseudoMetricSpace X] :
    ScaledMetric ((r * s : ℝ≥0ˣ) : ℝ≥0) X ≃ᵢ ScaledMetric (r : ℝ≥0) (ScaledMetric (s : ℝ≥0) X) :=
  mulIsometryEquiv (r : ℝ≥0) (s : ℝ≥0) X

/-- Canonical isometric equivalence
`ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) (ScaledMetric (r : ℝ≥0) X) ≃ᵢ X`. -/
@[expose] def invMulUnitsIsometryEquiv (r : ℝ≥0ˣ) (X : Type*) [PseudoMetricSpace X] :
    ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) (ScaledMetric (r : ℝ≥0) X) ≃ᵢ X where
  toFun x := x.val.val
  invFun x := ⟨⟨x⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq, dist_eq, ← mul_assoc, ← NNReal.coe_mul]
    have hmul : (((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) * (r : ℝ≥0)) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hmul, NNReal.coe_one, one_mul]

/-- Canonical isometric equivalence
`ScaledMetric (r : ℝ≥0) (ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) X) ≃ᵢ X`. -/
@[expose] def mulInvUnitsIsometryEquiv (r : ℝ≥0ˣ) (X : Type*) [PseudoMetricSpace X] :
    ScaledMetric (r : ℝ≥0) (ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) X) ≃ᵢ X where
  toFun x := x.val.val
  invFun x := ⟨⟨x⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq, dist_eq, ← mul_assoc, ← NNReal.coe_mul]
    have hmul : ((r : ℝ≥0) * ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hmul, NNReal.coe_one, one_mul]

/-- Any scaling of a subsingleton pseudometric space is isometric to the original space. -/
@[expose] def subsingletonIsometryEquiv (r : ℝ≥0) (X : Type*) [PseudoMetricSpace X]
    [Subsingleton X] : ScaledMetric r X ≃ᵢ X where
  toFun := val
  invFun := ofVal r
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [Subsingleton.elim x y, dist_self, dist_self]

/-- Positive rescaling of `ℝ` by `r : ℝ≥0ˣ` is isometric to `ℝ` via `x ↦ r * x`. -/
@[expose] def realIsometryEquiv (r : ℝ≥0ˣ) : ScaledMetric (r : ℝ≥0) ℝ ≃ᵢ ℝ where
  toFun x := ((r : ℝ≥0) : ℝ) * x.val
  invFun y := ⟨((r : ℝ≥0) : ℝ)⁻¹ * y⟩
  left_inv x := by
    ext
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr (Units.ne_zero r)), one_mul]
  right_inv y := by
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr (Units.ne_zero r)), one_mul]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (r : ℝ≥0).coe_nonneg, ← Real.dist_eq,
      dist_eq]

/-- Positive rescaling of `ULift.{u} ℝ` by `r : ℝ≥0ˣ` is isometric to `ULift.{u} ℝ`. -/
@[expose] def uliftRealIsometryEquiv (r : ℝ≥0ˣ) :
    ScaledMetric (r : ℝ≥0) (ULift.{u} ℝ) ≃ᵢ ULift.{u} ℝ where
  toFun x := ⟨((r : ℝ≥0) : ℝ) * x.val.down⟩
  invFun y := ⟨⟨((r : ℝ≥0) : ℝ)⁻¹ * y.down⟩⟩
  left_inv x := by
    ext
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr (Units.ne_zero r)), one_mul]
  right_inv y := by
    ext
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr (Units.ne_zero r)), one_mul]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (((r : ℝ≥0) : ℝ) * x.val.down) (((r : ℝ≥0) : ℝ) * y.val.down) =
      ((r : ℝ≥0) : ℝ) * dist x.val.down y.val.down
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (r : ℝ≥0).coe_nonneg, ← Real.dist_eq]

end ScaledMetric

/-! ### Part 1: Point-Attached Unit Simplex and Proper-Class Size -/

/-- Disjoint union $X \sqcup I$ equipped with a unit discrete simplex on $I$ attached to
basepoint $x_0 \in X$ at cross-distance $d(x, i) = d_X(x, x_0) + 1$. -/
@[ext] structure SimplexAttach {X : Type u} (x₀ : X) (I : Type v) : Type (max u v) where
  /-- Underlying element of the disjoint union `X ⊕ I`. -/
  toSum : X ⊕ I

namespace SimplexAttach

section Base
variable {X : Type u} {x₀ : X} {I : Type v}

/-- Canonical left embedding `X → SimplexAttach x₀ I`. -/
@[expose] def inl (x : X) : SimplexAttach x₀ I := ⟨Sum.inl x⟩

/-- Canonical right embedding `I → SimplexAttach x₀ I`. -/
@[expose] def inr (i : I) : SimplexAttach x₀ I := ⟨Sum.inr i⟩

/-- Equational unfolding of `Metric.SimplexAttach.inl`. -/
theorem inl_def (x : X) : (inl x : SimplexAttach x₀ I) = ⟨Sum.inl x⟩ := rfl

/-- Equational unfolding of `Metric.SimplexAttach.inr`. -/
theorem inr_def (i : I) : (inr i : SimplexAttach x₀ I) = ⟨Sum.inr i⟩ := rfl

@[simp, grind =] theorem toSum_inl (x : X) : (inl x : SimplexAttach x₀ I).toSum = Sum.inl x := rfl

@[simp, grind =] theorem toSum_inr (i : I) : (inr i : SimplexAttach x₀ I).toSum = Sum.inr i := rfl

@[simp, grind =] theorem inl_inj {x y : X} :
    (inl x : SimplexAttach x₀ I) = inl y ↔ x = y := by
  simp [SimplexAttach.ext_iff]

@[simp, grind =] theorem inr_inj {i j : I} :
    (inr i : SimplexAttach x₀ I) = inr j ↔ i = j := by
  simp [SimplexAttach.ext_iff]

@[simp] theorem inl_ne_inr (x : X) (i : I) :
    (inl x : SimplexAttach x₀ I) ≠ inr i := by
  intro h; have := congrArg toSum h; simp at this

@[simp] theorem inr_ne_inl (i : I) (x : X) :
    (inr i : SimplexAttach x₀ I) ≠ inl x :=
  (inl_ne_inr x i).symm

/-- `SimplexAttach x₀ I` is always nonempty via `inl x₀`. -/
instance instNonempty : Nonempty (SimplexAttach x₀ I) := ⟨inl x₀⟩

/-- `SimplexAttach.inl` is injective. -/
theorem inl_injective : Function.Injective (inl : X → SimplexAttach x₀ I) :=
  fun _ _ h ↦ inl_inj.mp h

/-- `SimplexAttach.inr` is injective. -/
theorem inr_injective : Function.Injective (inr : I → SimplexAttach x₀ I) :=
  fun _ _ h ↦ inr_inj.mp h

/-- Cardinality lower bound `#I ≤ #(SimplexAttach x₀ I)` up to universe lifting. -/
theorem mk_le_mk_simplexAttach :
    Cardinal.lift.{max u v, v} #I ≤ Cardinal.lift.{v, max u v} #(SimplexAttach x₀ I) :=
  Cardinal.lift_mk_le'.mpr ⟨⟨(inr : I → SimplexAttach x₀ I), inr_injective⟩⟩

end Base

/-- Raw distance function on `SimplexAttach x₀ I`. -/
@[expose] def simplexDist {X : Type u} [PseudoMetricSpace X] (x₀ : X) {I : Type v}
    (a b : SimplexAttach x₀ I) : ℝ := by
  classical
  exact match a.toSum, b.toSum with
  | Sum.inl x, Sum.inl y => dist x y
  | Sum.inr i, Sum.inr j => if i = j then 0 else 1
  | Sum.inl x, Sum.inr _ => dist x x₀ + 1
  | Sum.inr _, Sum.inl y => dist y x₀ + 1

private lemma simplexDist_self {X : Type u} [PseudoMetricSpace X] (x₀ : X) {I : Type v}
    (a : SimplexAttach x₀ I) : simplexDist x₀ a a = 0 := by
  classical
  rcases a with ⟨x | i⟩ <;> simp [simplexDist]

private lemma simplexDist_comm {X : Type u} [PseudoMetricSpace X] (x₀ : X) {I : Type v}
    (a b : SimplexAttach x₀ I) : simplexDist x₀ a b = simplexDist x₀ b a := by
  classical
  rcases a with ⟨x | i⟩ <;> rcases b with ⟨y | j⟩
  · exact dist_comm x y
  · rfl
  · rfl
  · by_cases hij : i = j
    · simp only [simplexDist, hij, ↓reduceIte]
    · simp only [simplexDist, hij, Ne.symm hij, ↓reduceIte]

private lemma simplexDist_triangle {X : Type u} [PseudoMetricSpace X] (x₀ : X) {I : Type v}
    (a b c : SimplexAttach x₀ I) :
    simplexDist x₀ a c ≤ simplexDist x₀ a b + simplexDist x₀ b c := by
  classical
  rcases a with ⟨x | i⟩ <;> rcases b with ⟨y | j⟩ <;> rcases c with ⟨z | k⟩ <;>
    simp only [simplexDist]
  · exact dist_triangle x y z
  · linarith [dist_triangle x y x₀]
  · linarith [dist_triangle x x₀ z, dist_comm x₀ z]
  · have hjk : (0 : ℝ) ≤ if j = k then 0 else 1 := by split_ifs <;> norm_num
    linarith
  · linarith [dist_triangle z y x₀, dist_comm z y, dist_comm y z]
  · have hik : (if i = k then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    linarith [dist_nonneg (x := y) (y := x₀)]
  · have hij : (0 : ℝ) ≤ if i = j then 0 else 1 := by split_ifs <;> norm_num
    linarith
  · by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k <;> simp_all

/-- Pseudometric space structure on `SimplexAttach x₀ I`. -/
instance instPseudoMetricSpace {X : Type u} [PseudoMetricSpace X] {x₀ : X} {I : Type v} :
    PseudoMetricSpace (SimplexAttach x₀ I) where
  dist := simplexDist x₀
  dist_self a := by exact simplexDist_self x₀ a
  dist_comm a b := by exact simplexDist_comm x₀ a b
  dist_triangle a b c := by exact simplexDist_triangle x₀ a b c

section MetricAPI
variable {X : Type u} [PseudoMetricSpace X] {x₀ : X} {I : Type v}

@[simp, grind =] theorem dist_inl_inl (x y : X) :
    dist (inl x : SimplexAttach x₀ I) (inl y) = dist x y := rfl

@[simp, grind =] theorem dist_inr_inr (i j : I) :
    dist (inr i : SimplexAttach x₀ I) (inr j) =
      @ite ℝ (i = j) (Classical.propDecidable _) 0 1 := rfl

theorem dist_inr_inr_of_ne {i j : I} (hij : i ≠ j) :
    dist (inr i : SimplexAttach x₀ I) (inr j) = 1 := by
  simp [dist_inr_inr, hij]

@[simp, grind =] theorem dist_inl_inr (x : X) (i : I) :
    dist (inl x : SimplexAttach x₀ I) (inr i) = dist x x₀ + 1 := rfl

@[simp, grind =] theorem dist_inr_inl (i : I) (x : X) :
    dist (inr i : SimplexAttach x₀ I) (inl x) = dist x x₀ + 1 := rfl

/-- The canonical left embedding `SimplexAttach.inl : X → SimplexAttach x₀ I` is an isometry. -/
theorem isometry_inl : Isometry (inl : X → SimplexAttach x₀ I) :=
  Isometry.of_dist_eq dist_inl_inl

/-- The point-attached unit simplex `SimplexAttach x₀ I` lies at Gromov–Hausdorff distance at
most `1 / 2` from `X`. -/
theorem correspondenceEGHDist_le_half (x₀ : X) (I : Type v) :
    correspondenceEGHDist (SimplexAttach x₀ I) X ≤ 2⁻¹ := by
  let R : Set (SimplexAttach x₀ I × X) :=
    {p | p.1 = inl p.2 ∨ ∃ i : I, p.1 = inr i ∧ p.2 = x₀}
  have hR : IsCorrespondence R := by
    refine ⟨fun a ↦ ?_, fun x ↦ ⟨inl x, Or.inl rfl⟩⟩
    rcases a with ⟨x | i⟩
    · exact ⟨x, Or.inl rfl⟩
    · exact ⟨x₀, Or.inr ⟨i, rfl, rfl⟩⟩
  have hmem_inl : ∀ {x z : X}, (inl x, z) ∈ R → x = z := fun {x z} h ↦ by
    rcases h with h1 | ⟨i, h1, _⟩
    · exact inl_inj.mp h1
    · exact absurd h1 (inl_ne_inr _ _)
  have hmem_inr : ∀ {i : I} {z : X}, (inr i, z) ∈ R → z = x₀ := fun {i z} h ↦ by
    rcases h with h1 | ⟨k, _, hz⟩
    · exact absurd h1 (inr_ne_inl _ _)
    · exact hz
  have hed : edistortion R ≤ 1 := by
    rw [edistortion_le_iff]
    rintro ⟨a, x⟩ ha ⟨b, y⟩ hb
    rcases a with ⟨x₁ | i⟩ <;> rcases b with ⟨x₂ | j⟩
    · simp only [← inl_def] at ha hb ⊢
      rw [hmem_inl ha, hmem_inl hb]
      simp
    · simp only [← inl_def] at ha ⊢; simp only [← inr_def] at hb ⊢
      rw [hmem_inl ha, hmem_inr hb, edist_dist, Real.dist_eq, dist_inl_inr]
      norm_num
    · simp only [← inr_def] at ha ⊢; simp only [← inl_def] at hb ⊢
      rw [hmem_inr ha, hmem_inl hb, edist_dist, Real.dist_eq, dist_inr_inl, dist_comm x₀ y]
      norm_num
    · simp only [← inr_def] at ha hb ⊢
      rw [hmem_inr ha, hmem_inr hb, edist_dist, Real.dist_eq, dist_self, sub_zero]
      by_cases hij : i = j
      · simp [hij]
      · simp [dist_inr_inr_of_ne hij]
  calc
    correspondenceEGHDist (SimplexAttach x₀ I) X
      ≤ edistortion R / 2 := by
        rw [correspondenceEGHDist_def]; gcongr; exact iInf₂_le R hR
    _ ≤ 1 / 2 := by gcongr
    _ = 2⁻¹ := one_div 2

/-- The point-attached unit simplex `SimplexAttach x₀ I` lies at Gromov–Hausdorff distance at
most `1` from `X`. -/
theorem correspondenceEGHDist_le_one (x₀ : X) (I : Type v) :
    correspondenceEGHDist (SimplexAttach x₀ I) X ≤ 1 :=
  (correspondenceEGHDist_le_half x₀ I).trans (by norm_num)

/-- Any space at Gromov–Hausdorff distance strictly less than `1 / 2` from `SimplexAttach x₀ I`
has cardinality at least `#I` (up to universe lifting). -/
theorem cardinal_lift_le_of_correspondenceEGHDist_lt_half {Y : Type w} [PseudoMetricSpace Y]
    (h : correspondenceEGHDist (SimplexAttach x₀ I) Y < 2⁻¹) :
    Cardinal.lift.{w, v} #I ≤ Cardinal.lift.{v, w} #Y := by
  rw [correspondenceEGHDist_def] at h
  have hinf : (⨅ (R : Set (SimplexAttach x₀ I × Y)) (_ : IsCorrespondence R),
      edistortion R) < 1 := by
    by_contra hge
    push Not at hge
    have hcontra : (2⁻¹ : ℝ≥0∞) ≤
        (⨅ (R : Set (SimplexAttach x₀ I × Y)) (_ : IsCorrespondence R), edistortion R) / 2 := by
      rw [← one_div]
      exact ENNReal.div_le_div_right hge 2
    exact hcontra.not_gt h
  obtain ⟨R, hR⟩ := iInf_lt_iff.mp hinf
  obtain ⟨hR_corr, hR_lt⟩ := iInf_lt_iff.mp hR
  let f : I → Y := fun i ↦ (hR_corr.1 (inr i)).choose
  have hf_spec : ∀ i : I, (inr i, f i) ∈ R := fun i ↦ (hR_corr.1 (inr i)).choose_spec
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hdist : edist (dist (inr i : SimplexAttach x₀ I) (inr j)) (dist (f i) (f j)) ≤
        edistortion R :=
      edist_dist_le_edistortion (hf_spec i) (hf_spec j)
    rw [dist_inr_inr_of_ne hne, hij, dist_self, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg zero_le_one, ENNReal.ofReal_one] at hdist
    exact hdist.not_gt hR_lt
  exact Cardinal.lift_mk_le'.mpr ⟨⟨f, hf_inj⟩⟩

/-- Same-universe cardinality lower bound: if `I Y : Type u` and
`correspondenceEGHDist (SimplexAttach x₀ I) Y < 2⁻¹`, then `#I ≤ #Y`. -/
theorem cardinal_le_of_correspondenceEGHDist_lt_half {I Y : Type u} [PseudoMetricSpace Y]
    {x₀ : X} (h : correspondenceEGHDist (SimplexAttach x₀ I) Y < 2⁻¹) : #I ≤ #Y := by
  simpa only [Cardinal.lift_id] using cardinal_lift_le_of_correspondenceEGHDist_lt_half h

end MetricAPI

/-- Metric space structure on `SimplexAttach x₀ I` whenever `X` is a metric space. -/
instance instMetricSpace {X : Type u} [MetricSpace X] {x₀ : X} {I : Type v} :
    MetricSpace (SimplexAttach x₀ I) where
  eq_of_dist_eq_zero {a b} h := by
    rcases a with ⟨x | i⟩ <;> rcases b with ⟨y | j⟩
    · simp only [← inl_def, dist_inl_inl] at h
      rw [← inl_def, ← inl_def, eq_of_dist_eq_zero h]
    · simp only [← inl_def, ← inr_def, dist_inl_inr] at h
      linarith [dist_nonneg (x := x) (y := x₀)]
    · simp only [← inr_def, ← inl_def, dist_inr_inl] at h
      linarith [dist_nonneg (x := y) (y := x₀)]
    · have hij : i = j := by
        by_contra hne
        simp only [← inr_def, dist_inr_inr_of_ne hne] at h
        norm_num at h
      rw [← inr_def, ← inr_def, hij]

end SimplexAttach

namespace GHCloud

/-- Every element of `GHCloud.{u} X₀` admits a nonempty metric space representative in `Type u`
at finite Gromov–Hausdorff distance from `X₀`. -/
theorem exists_rep {X₀ : Type u} [MetricSpace X₀] (c : GHCloud.{u} X₀) :
    ∃ (M : NonemptyMetricSpace.{u}) (hM : correspondenceEGHDist M.Carrier X₀ < ⊤),
      mkOfFinite M.Carrier hM = c :=
  Quotient.inductionOn c fun M ↦ ⟨M.val, M.property, rfl⟩

/-- No closed ball of radius $r \ge 1 / 2$ around `basepoint` in a nonempty cloud `GHCloud.{u} X₀`
is `Small.{u}`. -/
theorem not_small_closedBall {X₀ : Type u} [MetricSpace X₀] [Nonempty X₀] {r : ℝ}
    (hr : 1 / 2 ≤ r) : ¬ Small.{u} (Metric.closedBall (basepoint : GHCloud.{u} X₀) r) := by
  intro hSmall
  -- Step 1: Index representatives of the closed ball by a `Type u` shrink `S`.
  let S : Type u := Shrink.{u} (Metric.closedBall (basepoint : GHCloud.{u} X₀) r)
  let e : Metric.closedBall (basepoint : GHCloud.{u} X₀) r ≃ S := equivShrink _
  let rep : S → NonemptyMetricSpace.{u} := fun s ↦ (exists_rep (e.symm s).val).choose
  have hrep_fin : ∀ s : S, correspondenceEGHDist (rep s).Carrier X₀ < ⊤ :=
    fun s ↦ (exists_rep (e.symm s).val).choose_spec.choose
  have hrep_eq : ∀ s : S, mkOfFinite (rep s).Carrier (hrep_fin s) = (e.symm s).val :=
    fun s ↦ (exists_rep (e.symm s).val).choose_spec.choose_spec
  -- Step 2: Attach a unit simplex of strictly larger cardinality `κ` to `X₀`.
  let κ : Cardinal.{u} := Order.succ (Cardinal.sum fun s : S ↦ #(rep s).Carrier)
  let I : Type u := κ.out
  let x₀ : X₀ := Classical.arbitrary X₀
  let M := SimplexAttach x₀ I
  have hM_half : correspondenceEGHDist M X₀ ≤ 2⁻¹ :=
    SimplexAttach.correspondenceEGHDist_le_half x₀ I
  have hM_fin : correspondenceEGHDist M X₀ < ⊤ := hM_half.trans_lt (by simp)
  let c : GHCloud.{u} X₀ := mkOfFinite M hM_fin
  have hc_mem : c ∈ Metric.closedBall (basepoint : GHCloud.{u} X₀) r := by
    rw [Metric.mem_closedBall, basepoint_def]
    change dist (mkOfFinite M hM_fin) (mkOfFinite X₀ (by simp)) ≤ r
    rw [dist_mkOfFinite]
    refine (ENNReal.toReal_mono (by simp) hM_half).trans ?_
    simpa using hr
  -- Step 3: Compare `M` against its representative in `S` to derive `κ < κ`.
  let s₀ : S := e ⟨c, hc_mem⟩
  have hmk_eq : mkOfFinite (rep s₀).Carrier (hrep_fin s₀) = mkOfFinite M hM_fin := by
    rw [hrep_eq s₀]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨c, hc_mem⟩)
  have hdist0 : correspondenceEGHDist M (rep s₀).Carrier = 0 := by
    rw [correspondenceEGHDist_comm]
    exact (mkOfFinite_eq_iff (hrep_fin s₀) hM_fin).mp hmk_eq
  have hdist_lt : correspondenceEGHDist M (rep s₀).Carrier < 2⁻¹ := by
    rw [hdist0]
    simp
  have hcard : #I ≤ #(rep s₀).Carrier :=
    SimplexAttach.cardinal_le_of_correspondenceEGHDist_lt_half hdist_lt
  have hlt : κ < κ := calc
    κ = #I := (Cardinal.mk_out κ).symm
    _ ≤ #(rep s₀).Carrier := hcard
    _ ≤ Cardinal.sum (fun s : S ↦ #(rep s).Carrier) := Cardinal.le_sum _ s₀
    _ < κ := Order.lt_succ _
  exact lt_irrefl κ hlt

/-- No nonempty Gromov–Hausdorff cloud `GHCloud.{u} X₀` is `Small.{u}`. -/
theorem not_small (X₀ : Type u) [MetricSpace X₀] [Nonempty X₀] :
    ¬ Small.{u} (GHCloud.{u} X₀) :=
  fun _ ↦ not_small_closedBall (X₀ := X₀) (r := 1 / 2) le_rfl
    (small_of_injective Subtype.val_injective)

/-! ### Part 2: Completeness of Gromov–Hausdorff Clouds -/

/-- When `X₀` is empty, `GHCloud.{u} X₀` is empty. -/
theorem isEmpty_of_isEmpty {X₀ : Type u} [MetricSpace X₀] [IsEmpty X₀] :
    IsEmpty (GHCloud.{u} X₀) :=
  ⟨fun c ↦ let ⟨_, hM, _⟩ := exists_rep c
    ‹IsEmpty X₀›.false (nonempty_of_correspondenceEGHDist_lt_top hM).some⟩

private lemma hausdorffEDist_range_eq_of_dist_eq {X Y Z₁ Z₂ : Type*}
    [PseudoMetricSpace Z₁] [PseudoMetricSpace Z₂]
    {φ₁ : X → Z₁} {φ₂ : Y → Z₁} {f : X → Z₂} {g : Y → Z₂}
    (hdist : ∀ u v, dist (φ₁ u) (φ₂ v) = dist (f u) (g v)) :
    hausdorffEDist (Set.range φ₁) (Set.range φ₂) = hausdorffEDist (Set.range f) (Set.range g) := by
  have hed : ∀ u v, edist (φ₁ u) (φ₂ v) = edist (f u) (g v) := fun u v ↦ by
    rw [edist_dist, edist_dist, hdist u v]
  have hed' : ∀ v u, edist (φ₂ v) (φ₁ u) = edist (g v) (f u) := fun v u ↦ by
    rw [edist_comm, hed u v, edist_comm]
  simp only [hausdorffEDist_def, infEDist, iSup_range, iInf_range, hed, hed']

/-- Every Gromov–Hausdorff cloud `GHCloud.{u} X₀` is a complete metric space. -/
instance instCompleteSpace (X₀ : Type u) [MetricSpace X₀] : CompleteSpace (GHCloud.{u} X₀) := by
  rcases isEmpty_or_nonempty X₀ with hEmpty | hNonempty
  · exact Metric.complete_of_cauchySeq_tendsto fun u _ ↦
      False.elim (isEmpty_of_isEmpty.false (u 0))
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun _ ↦ by positivity) fun u hu ↦ ?_
  -- Step 1: Choose representatives `X i` and consecutive realizations `M i` with `d_H < (1/2)^i`.
  let Xrep : ℕ → NonemptyMetricSpace.{u} := fun i ↦ (exists_rep (u i)).choose
  have hXfin : ∀ i : ℕ, correspondenceEGHDist (Xrep i).Carrier X₀ < ⊤ :=
    fun i ↦ (exists_rep (u i)).choose_spec.choose
  have hXeq : ∀ i : ℕ, mkOfFinite (Xrep i).Carrier (hXfin i) = u i :=
    fun i ↦ (exists_rep (u i)).choose_spec.choose_spec
  let X : ℕ → Type u := fun i ↦ (Xrep i).Carrier
  have hM_ex : ∀ i : ℕ, ∃ M : GHRealization (X i) (X (i + 1)),
      hausdorffEDist M.X' M.Y' < ENNReal.ofReal ((1 / 2 : ℝ) ^ i) := fun i ↦ by
    have hlt_real : (correspondenceEGHDist (X i) (X (i + 1))).toReal < (1 / 2 : ℝ) ^ i := by
      have hdist_eq :
          dist (u i) (u (i + 1)) = (correspondenceEGHDist (X i) (X (i + 1))).toReal := by
        rw [← hXeq i, ← hXeq (i + 1), dist_mkOfFinite]
      rw [← hdist_eq]
      exact hu i i (i + 1) le_rfl (Nat.le_succ i)
    have hne_top : correspondenceEGHDist (X i) (X (i + 1)) ≠ ⊤ :=
      correspondenceEGHDist_ne_top_of_lt_top (hXfin i) (hXfin (i + 1))
    have hlt_edist :
        realizationEGHDist (X i) (X (i + 1)) < ENNReal.ofReal ((1 / 2 : ℝ) ^ i) := by
      rw [realizationEGHDist_eq_correspondenceEGHDist, ← ENNReal.ofReal_toReal hne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real
    rw [realizationEGHDist_eq_iInf_hausdorffEDist] at hlt_edist
    exact iInf_lt_iff.mp hlt_edist
  let M : ∀ i : ℕ, GHRealization (X i) (X (i + 1)) := fun i ↦ (hM_ex i).choose
  have hM_lt : ∀ i : ℕ, hausdorffEDist (M i).X' (M i).Y' < ENNReal.ofReal ((1 / 2 : ℝ) ^ i) :=
    fun i ↦ (hM_ex i).choose_spec
  -- Step 2: Glue consecutive realizations into `Z₀` and embed into the completion `Zhat`.
  let Zpair : ℕ → Type u := fun i ↦ (M i).Z
  let f : ∀ i : ℕ, X i → Zpair i := fun i ↦ Subtype.val ∘ (M i).isoX
  let g : ∀ i : ℕ, X (i + 1) → Zpair i := fun i ↦ Subtype.val ∘ (M i).isoY
  have hf : ∀ i, Isometry (f i) := fun i ↦ isometry_subtypeVal.comp (M i).isoX.isometry
  have hg : ∀ i, Isometry (g i) := fun i ↦ isometry_subtypeVal.comp (M i).isoY.isometry
  obtain ⟨Z₀, instMZ₀, φ, hφ, hconsec, _⟩ :=
    exists_metricSpace_glue_seq_consecutive f g hf hg
  let Zhat : Type u := UniformSpace.Completion Z₀
  let ψ : ∀ i : ℕ, X i → Zhat := fun i ↦ ((↑) : Z₀ → Zhat) ∘ φ i
  have hψ : ∀ i, Isometry (ψ i) := fun i ↦ UniformSpace.Completion.coe_isometry.comp (hφ i)
  -- Step 3: Obtain a Cauchy limit `L` in `Closeds Zhat`, show `L` is nonempty and in the cloud.
  let S : ℕ → TopologicalSpace.Closeds Zhat :=
    fun i ↦ ⟨closure (Set.range (ψ i)), isClosed_closure⟩
  have hS_step : ∀ i : ℕ, edist (S i) (S (i + 1)) ≤ 1 / (2 : ℝ≥0∞) ^ i := fun i ↦ by
    have hrf : Set.range (f i) = (M i).X' := by
      rw [Set.range_comp, (M i).isoX.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    have hrg : Set.range (g i) = (M i).Y' := by
      rw [Set.range_comp, (M i).isoY.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    have hrange_eq : hausdorffEDist (Set.range (ψ i)) (Set.range (ψ (i + 1))) =
        hausdorffEDist (M i).X' (M i).Y' := by
      dsimp only [ψ]
      rw [Set.range_comp, Set.range_comp,
        hausdorffEDist_image UniformSpace.Completion.coe_isometry,
        hausdorffEDist_range_eq_of_dist_eq (hconsec i), hrf, hrg]
    have hbound : ENNReal.ofReal ((1 / 2 : ℝ) ^ i) = 1 / (2 : ℝ≥0∞) ^ i := by
      rw [one_div, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat, ← ENNReal.inv_pow, one_div]
    rw [TopologicalSpace.Closeds.edist_eq]
    change hausdorffEDist (closure (Set.range (ψ i))) (closure (Set.range (ψ (i + 1)))) ≤ _
    rw [hausdorffEDist_closure, hrange_eq, ← hbound]
    exact (hM_lt i).le
  have hS_cauchy : CauchySeq S := cauchySeq_of_edist_le_geometric_two 1 ENNReal.one_ne_top hS_step
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  have hL_edist_lt : ∃ N₀ : ℕ, edist (S N₀) L < 1 := by
    obtain ⟨N₀, hN₀⟩ := (EMetric.tendsto_atTop.mp hL) 1 zero_lt_one
    exact ⟨N₀, hN₀ N₀ le_rfl⟩
  obtain ⟨N₀, hN₀⟩ := hL_edist_lt
  have hL_nonempty : (L : Set Zhat).Nonempty := by
    have hS_ne : (S N₀ : Set Zhat).Nonempty := (Set.range_nonempty (ψ N₀)).closure
    have hfin : hausdorffEDist (S N₀ : Set Zhat) (L : Set Zhat) ≠ ⊤ := by
      rw [← TopologicalSpace.Closeds.edist_eq]
      exact (hN₀.trans_le le_top).ne
    exact nonempty_of_hausdorffEDist_ne_top hS_ne hfin
  let _ : Nonempty ↥(L : Set Zhat) := hL_nonempty.to_subtype
  have h_le_edist :
      ∀ i : ℕ, correspondenceEGHDist (X i) ↥(L : Set Zhat) ≤ edist (S i) L := fun i ↦ by
    have hle := correspondenceEGHDist_le_hausdorffEDist_of_isometry (hψ i)
      (isometry_subtypeVal : Isometry (Subtype.val : ↥(L : Set Zhat) → Zhat))
    rw [Subtype.range_coe, ← hausdorffEDist_closure_left] at hle
    exact hle
  have hL_fin : correspondenceEGHDist ↥(L : Set Zhat) X₀ < ⊤ := by
    have hLN₀ : correspondenceEGHDist ↥(L : Set Zhat) (X N₀) < ⊤ := by
      rw [correspondenceEGHDist_comm]
      exact (h_le_edist N₀).trans_lt (hN₀.trans_le le_top)
    exact (correspondenceEGHDist_triangle _ (X N₀) X₀).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hLN₀, hXfin N₀⟩)
  -- Step 4: Conclude `u n → [L]` from `edist (u n) [L] ≤ edist (S n) L`.
  refine ⟨mkOfFinite ↥(L : Set Zhat) hL_fin, EMetric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := EMetric.tendsto_atTop.mp hL ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← hXeq n, edist_mkOfFinite]
  exact (h_le_edist n).trans_lt (hN n hn)

/-! ### Part 3: Positive Scaling, Cloud Stabilizers, and Cloud Centers -/

/-- Transitivity helper for finite Gromov–Hausdorff distance membership in clouds. -/
theorem correspondenceEGHDist_lt_top_trans {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] (hXY : correspondenceEGHDist X Y < ⊤)
    (hYZ : correspondenceEGHDist Y Z < ⊤) : correspondenceEGHDist X Z < ⊤ :=
  (correspondenceEGHDist_triangle X Y Z).trans_lt (ENNReal.add_lt_top.mpr ⟨hXY, hYZ⟩)

/-- Rescaling by `r : ℝ≥0ˣ` preserves finite Gromov–Hausdorff distance from `X₀`. -/
theorem correspondenceEGHDist_scaledMetric_lt_top {X₀ M : Type*} [MetricSpace X₀]
    [MetricSpace M] (r : ℝ≥0ˣ) (hM : correspondenceEGHDist M X₀ < ⊤) :
    @correspondenceEGHDist (ScaledMetric (r : ℝ≥0) M) (ScaledMetric (r : ℝ≥0) X₀)
      MetricSpace.toPseudoMetricSpace MetricSpace.toPseudoMetricSpace < ⊤ := by
  change correspondenceEGHDist (ScaledMetric (r : ℝ≥0) M) (ScaledMetric (r : ℝ≥0) X₀) < ⊤
  rcases isEmpty_or_nonempty M with _ | _
  · by_cases hX : Nonempty X₀
    · exact False.elim (not_nonempty_iff.mpr ‹IsEmpty M›
        (nonempty_left_of_correspondenceEGHDist_lt_top hM))
    · let _ : IsEmpty X₀ := not_nonempty_iff.mp hX
      let _ : IsEmpty (ScaledMetric (r : ℝ≥0) M) := (ScaledMetric.equivVal _ M).isEmpty
      let _ : IsEmpty (ScaledMetric (r : ℝ≥0) X₀) := (ScaledMetric.equivVal _ X₀).isEmpty
      exact correspondenceEGHDist_eq_zero_of_isEmpty.trans_lt (by simp)
  · have _ : Nonempty X₀ := nonempty_of_correspondenceEGHDist_lt_top hM
    rw [correspondenceEGHDist_scaledMetric]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hM

section CastAndScale

/-- Transport map `GHCloud.{u} X₀ → GHCloud.{u} Y₀` along `correspondenceEGHDist X₀ Y₀ < ⊤`. -/
@[expose] def cast {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    (hXY : correspondenceEGHDist X₀ Y₀ < ⊤) (A : GHCloud.{u} X₀) : GHCloud.{u} Y₀ :=
  Quotient.liftOn A
    (fun M ↦ mkOfFinite M.val.Carrier (correspondenceEGHDist_lt_top_trans M.property hXY))
    fun _ _ hM ↦ (mkOfFinite_eq_iff _ _).mpr hM

/-- Equational unfolding of `Metric.GHCloud.cast`. -/
theorem cast_def {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    (hXY : correspondenceEGHDist X₀ Y₀ < ⊤) (A : GHCloud.{u} X₀) :
    cast hXY A = Quotient.liftOn A
      (fun M ↦ mkOfFinite M.val.Carrier (correspondenceEGHDist_lt_top_trans M.property hXY))
      fun _ _ hM ↦ (mkOfFinite_eq_iff _ _).mpr hM := rfl

@[simp, grind =] theorem cast_mkOfFinite {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    (hXY : correspondenceEGHDist X₀ Y₀ < ⊤) (M : Type u) [MetricSpace M] [Nonempty M]
    (hM : correspondenceEGHDist M X₀ < ⊤) :
    cast hXY (mkOfFinite M hM) = mkOfFinite M (correspondenceEGHDist_lt_top_trans hM hXY) := rfl

@[simp, grind =] theorem edist_cast {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    (hXY : correspondenceEGHDist X₀ Y₀ < ⊤) (A B : GHCloud.{u} X₀) :
    edist (cast hXY A) (cast hXY B) = edist A B := by
  obtain ⟨M₁, h₁, rfl⟩ := exists_rep A
  obtain ⟨M₂, h₂, rfl⟩ := exists_rep B
  simp

@[simp, grind =] theorem dist_cast {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    (hXY : correspondenceEGHDist X₀ Y₀ < ⊤) (A B : GHCloud.{u} X₀) :
    dist (cast hXY A) (cast hXY B) = dist A B := by
  simp only [dist_edist, edist_cast]

@[simp] theorem cast_self {X₀ : Type u} [MetricSpace X₀]
    (hXX : correspondenceEGHDist X₀ X₀ < ⊤) (A : GHCloud.{u} X₀) :
    cast hXX A = A := by
  obtain ⟨M, hM, rfl⟩ := exists_rep A
  simp

@[simp] theorem cast_trans {X₀ Y₀ Z₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    [MetricSpace Z₀] (hXY : correspondenceEGHDist X₀ Y₀ < ⊤)
    (hYZ : correspondenceEGHDist Y₀ Z₀ < ⊤) (A : GHCloud.{u} X₀) :
    cast hYZ (cast hXY A) = cast (correspondenceEGHDist_lt_top_trans hXY hYZ) A := by
  obtain ⟨M, hM, rfl⟩ := exists_rep A
  simp

/-- Isometric equivalence `GHCloud.{u} X₀ ≃ᵢ GHCloud.{u} Y₀` whenever
`correspondenceEGHDist X₀ Y₀ < ⊤`. -/
@[expose] def castIsometryEquiv {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    (hXY : correspondenceEGHDist X₀ Y₀ < ⊤) : GHCloud.{u} X₀ ≃ᵢ GHCloud.{u} Y₀ where
  toFun := cast hXY
  invFun := cast (correspondenceEGHDist_comm X₀ Y₀ ▸ hXY)
  left_inv A := by rw [cast_trans, cast_self]
  right_inv B := by rw [cast_trans, cast_self]
  isometry_toFun := Isometry.of_dist_eq (dist_cast hXY)

/-- Positive homothety $H_\lambda : [X_0] \to [\lambda X_0]$ for $\lambda > 0$. -/
@[expose] def scale {X₀ : Type u} [MetricSpace X₀] (r : ℝ≥0ˣ) (A : GHCloud.{u} X₀) :
    GHCloud.{u} (ScaledMetric (r : ℝ≥0) X₀) :=
  Quotient.liftOn A
    (fun M ↦ mkOfFinite (ScaledMetric (r : ℝ≥0) M.val.Carrier)
      (correspondenceEGHDist_scaledMetric_lt_top r M.property))
    fun M₁ M₂ hM ↦ by
      let _ : Nonempty X₀ := nonempty_of_correspondenceEGHDist_lt_top M₁.property
      rw [mkOfFinite_eq_iff, correspondenceEGHDist_scaledMetric, hM, mul_zero]

/-- Equational unfolding of `Metric.GHCloud.scale`. -/
theorem scale_def {X₀ : Type u} [MetricSpace X₀] (r : ℝ≥0ˣ) (A : GHCloud.{u} X₀) :
    scale r A = Quotient.liftOn A
      (fun M ↦ mkOfFinite (ScaledMetric (r : ℝ≥0) M.val.Carrier)
        (correspondenceEGHDist_scaledMetric_lt_top r M.property))
      fun M₁ M₂ hM ↦ by
        let _ : Nonempty X₀ := nonempty_of_correspondenceEGHDist_lt_top M₁.property
        rw [mkOfFinite_eq_iff, correspondenceEGHDist_scaledMetric, hM, mul_zero] := rfl

@[simp, grind =] theorem scale_mkOfFinite {X₀ : Type u} [MetricSpace X₀]
    (r : ℝ≥0ˣ) (M : Type u) [MetricSpace M] [Nonempty M]
    (hM : correspondenceEGHDist M X₀ < ⊤) :
    scale r (mkOfFinite M hM) =
      mkOfFinite (ScaledMetric (r : ℝ≥0) M) (correspondenceEGHDist_scaledMetric_lt_top r hM) := rfl

@[simp, grind =] theorem edist_scale {X₀ : Type u} [MetricSpace X₀] (r : ℝ≥0ˣ)
    (A B : GHCloud.{u} X₀) :
    edist (scale r A) (scale r B) = (r : ℝ≥0∞) * edist A B := by
  obtain ⟨M₁, h₁, rfl⟩ := exists_rep A
  obtain ⟨M₂, h₂, rfl⟩ := exists_rep B
  rw [scale_mkOfFinite, scale_mkOfFinite, edist_mkOfFinite, edist_mkOfFinite,
    correspondenceEGHDist_scaledMetric]

@[simp, grind =] theorem dist_scale {X₀ : Type u} [MetricSpace X₀] (r : ℝ≥0ˣ)
    (A B : GHCloud.{u} X₀) :
    dist (scale r A) (scale r B) = ((r : ℝ≥0) : ℝ) * dist A B := by
  rw [dist_edist, dist_edist, edist_scale, ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Transport of `scale 1 A` back to `GHCloud.{u} X₀` equals `A`. -/
theorem cast_scale_one {X₀ : Type u} [MetricSpace X₀] (A : GHCloud.{u} X₀)
    (h1 : correspondenceEGHDist (ScaledMetric ((1 : ℝ≥0ˣ) : ℝ≥0) X₀) X₀ < ⊤ :=
      (correspondenceEGHDist_eq_zero_of_isometryEquiv (ScaledMetric.oneIsometryEquiv X₀)).trans_lt
        (by simp)) :
    cast h1 (scale 1 A) = A := by
  obtain ⟨M, hM, rfl⟩ := exists_rep A
  rw [scale_mkOfFinite, cast_mkOfFinite, mkOfFinite_eq_iff]
  exact correspondenceEGHDist_eq_zero_of_isometryEquiv (ScaledMetric.oneIsometryEquiv M.Carrier)

/-- Transport of `scale (r * s) A` matches `scale r (scale s A)` along
`ScaledMetric ((r * s : ℝ≥0ˣ) : ℝ≥0) X₀ ≃ᵢ ScaledMetric r (ScaledMetric s X₀)`. -/
theorem cast_scale_mul {X₀ : Type u} [MetricSpace X₀] (r s : ℝ≥0ˣ) (A : GHCloud.{u} X₀)
    (hmul : correspondenceEGHDist (ScaledMetric ((r * s : ℝ≥0ˣ) : ℝ≥0) X₀)
      (ScaledMetric (r : ℝ≥0) (ScaledMetric (s : ℝ≥0) X₀)) < ⊤ :=
      (correspondenceEGHDist_eq_zero_of_isometryEquiv
        (ScaledMetric.mulUnitsIsometryEquiv r s X₀)).trans_lt (by simp)) :
    cast hmul (scale (r * s) A) = scale r (scale s A) := by
  obtain ⟨M, hM, rfl⟩ := exists_rep A
  rw [scale_mkOfFinite, cast_mkOfFinite, scale_mkOfFinite, scale_mkOfFinite, mkOfFinite_eq_iff]
  exact correspondenceEGHDist_eq_zero_of_isometryEquiv
    (ScaledMetric.mulUnitsIsometryEquiv r s M.Carrier)

/-- `GHCloud.scale r` is injective for every `r : ℝ≥0ˣ`. -/
theorem scale_injective {X₀ : Type u} [MetricSpace X₀] (r : ℝ≥0ˣ) :
    Function.Injective (scale r : GHCloud.{u} X₀ → GHCloud.{u} (ScaledMetric (r : ℝ≥0) X₀)) :=
  fun A B h ↦ eq_of_dist_eq_zero <| by
    have hdist : ((r : ℝ≥0) : ℝ) * dist A B = 0 := by rw [← dist_scale r A B, h, dist_self]
    exact (mul_eq_zero.mp hdist).resolve_left (NNReal.coe_ne_zero.mpr (Units.ne_zero r))

/-- `GHCloud.scale r` is surjective for every `r : ℝ≥0ˣ`. -/
theorem scale_surjective {X₀ : Type u} [MetricSpace X₀] (r : ℝ≥0ˣ) :
    Function.Surjective (scale r : GHCloud.{u} X₀ → GHCloud.{u} (ScaledMetric (r : ℝ≥0) X₀)) :=
  fun B ↦ by
    obtain ⟨N, hN, rfl⟩ := exists_rep B
    let eX : ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) (ScaledMetric (r : ℝ≥0) X₀) ≃ᵢ X₀ :=
      ScaledMetric.invMulUnitsIsometryEquiv r X₀
    have hM_fin : correspondenceEGHDist (ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) N.Carrier) X₀ < ⊤ := by
      rw [correspondenceEGHDist_isometryEquiv_right eX.symm]
      exact correspondenceEGHDist_scaledMetric_lt_top r⁻¹ hN
    refine ⟨mkOfFinite (ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) N.Carrier) hM_fin, ?_⟩
    rw [scale_mkOfFinite, mkOfFinite_eq_iff]
    exact correspondenceEGHDist_eq_zero_of_isometryEquiv
      (ScaledMetric.mulInvUnitsIsometryEquiv r N.Carrier)

/-- `GHCloud.scale r` is bijective for every `r : ℝ≥0ˣ`. -/
theorem scale_bijective {X₀ : Type u} [MetricSpace X₀] (r : ℝ≥0ˣ) :
    Function.Bijective (scale r : GHCloud.{u} X₀ → GHCloud.{u} (ScaledMetric (r : ℝ≥0) X₀)) :=
  ⟨scale_injective r, scale_surjective r⟩

end CastAndScale

section StabilizerAndCenter

/-- Cloud stabilizer subgroup $\mathrm{St}([X_0]) = \{r \in \mathbb{R}_{>0}^\times \mid
\mathrm{ed}_{\mathrm{GH}}(r X_0, X_0) < \infty\} \le \mathbb{R}_{>0}^\times$. -/
@[expose] def stabilizer (X₀ : Type u) [MetricSpace X₀] : Subgroup ℝ≥0ˣ where
  carrier := {r : ℝ≥0ˣ | correspondenceEGHDist (ScaledMetric (r : ℝ≥0) X₀) X₀ < ⊤}
  one_mem' := (correspondenceEGHDist_eq_zero_of_isometryEquiv
    (ScaledMetric.oneIsometryEquiv X₀)).trans_lt (by simp)
  mul_mem' {r s} hr hs := by
    change correspondenceEGHDist (ScaledMetric ((r * s : ℝ≥0ˣ) : ℝ≥0) X₀) X₀ < ⊤
    change correspondenceEGHDist (ScaledMetric (r : ℝ≥0) X₀) X₀ < ⊤ at hr
    change correspondenceEGHDist (ScaledMetric (s : ℝ≥0) X₀) X₀ < ⊤ at hs
    rcases isEmpty_or_nonempty X₀ with _ | _
    · let _ : IsEmpty (ScaledMetric ((r * s : ℝ≥0ˣ) : ℝ≥0) X₀) :=
        (ScaledMetric.equivVal _ X₀).isEmpty
      exact correspondenceEGHDist_eq_zero_of_isEmpty.trans_lt (by simp)
    rw [correspondenceEGHDist_isometryEquiv_left (ScaledMetric.mulUnitsIsometryEquiv r s X₀)]
    exact correspondenceEGHDist_lt_top_trans (correspondenceEGHDist_scaledMetric_lt_top r hs) hr
  inv_mem' {r} hr := by
    change correspondenceEGHDist (ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) X₀) X₀ < ⊤
    change correspondenceEGHDist (ScaledMetric (r : ℝ≥0) X₀) X₀ < ⊤ at hr
    rcases isEmpty_or_nonempty X₀ with _ | _
    · let _ : IsEmpty (ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) X₀) :=
        (ScaledMetric.equivVal _ X₀).isEmpty
      exact correspondenceEGHDist_eq_zero_of_isEmpty.trans_lt (by simp)
    have h1 : correspondenceEGHDist (ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) X₀)
        (ScaledMetric ((r⁻¹ : ℝ≥0ˣ) : ℝ≥0) (ScaledMetric (r : ℝ≥0) X₀)) < ⊤ := by
      rw [correspondenceEGHDist_comm]
      exact correspondenceEGHDist_scaledMetric_lt_top r⁻¹ hr
    rwa [correspondenceEGHDist_isometryEquiv_right
      (ScaledMetric.invMulUnitsIsometryEquiv r X₀)] at h1

@[simp, grind =] theorem mem_stabilizer_iff {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ} :
    r ∈ stabilizer X₀ ↔ correspondenceEGHDist (ScaledMetric (r : ℝ≥0) X₀) X₀ < ⊤ := Iff.rfl

/-- `stabilizer X₀` depends only on the cloud `[X₀]`: if `correspondenceEGHDist X₀ Y₀ < ⊤`,
then `stabilizer X₀ = stabilizer Y₀`. -/
theorem stabilizer_congr {X₀ Y₀ : Type u} [MetricSpace X₀] [MetricSpace Y₀]
    (hXY : correspondenceEGHDist X₀ Y₀ < ⊤) : stabilizer X₀ = stabilizer Y₀ := by
  ext r
  simp only [mem_stabilizer_iff]
  rcases isEmpty_or_nonempty X₀ with _ | _
  · have _ : IsEmpty Y₀ := not_nonempty_iff.mp fun _ ↦
      ‹IsEmpty X₀›.false (nonempty_left_of_correspondenceEGHDist_lt_top hXY).some
    let _ : IsEmpty (ScaledMetric (r : ℝ≥0) X₀) := (ScaledMetric.equivVal _ X₀).isEmpty
    let _ : IsEmpty (ScaledMetric (r : ℝ≥0) Y₀) := (ScaledMetric.equivVal _ Y₀).isEmpty
    simp [correspondenceEGHDist_eq_zero_of_isEmpty]
  · have _ : Nonempty Y₀ := nonempty_of_correspondenceEGHDist_lt_top hXY
    have h_imp : ∀ {A B : Type u} [MetricSpace A] [Nonempty A] [MetricSpace B] [Nonempty B],
        correspondenceEGHDist A B < ⊤ →
        correspondenceEGHDist (ScaledMetric (r : ℝ≥0) A) A < ⊤ →
        correspondenceEGHDist (ScaledMetric (r : ℝ≥0) B) B < ⊤ := fun {A B} _ _ _ _ hAB hA ↦
      correspondenceEGHDist_lt_top_trans
        (correspondenceEGHDist_scaledMetric_lt_top r (correspondenceEGHDist_comm A B ▸ hAB))
        (correspondenceEGHDist_lt_top_trans hA hAB)
    exact ⟨h_imp hXY, h_imp (correspondenceEGHDist_comm X₀ Y₀ ▸ hXY)⟩

/-- Induced stabilizer self-map $\widetilde{H}_r : [X_0] \to [X_0]$ for $r \in \mathrm{St}([X_0])$,
sending `[M]` to `[r M]`. -/
@[expose] def stabilizerAct {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ} (hr : r ∈ stabilizer X₀)
    (A : GHCloud.{u} X₀) : GHCloud.{u} X₀ :=
  cast (mem_stabilizer_iff.mp hr) (scale r A)

/-- Equational unfolding of `Metric.GHCloud.stabilizerAct`. -/
theorem stabilizerAct_def {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ} (hr : r ∈ stabilizer X₀)
    (A : GHCloud.{u} X₀) :
    stabilizerAct hr A = cast (Y₀ := X₀) (mem_stabilizer_iff.mp hr) (scale r A) :=
  rfl

@[simp, grind =] theorem stabilizerAct_mkOfFinite {X₀ : Type u} [MetricSpace X₀]
    {r : ℝ≥0ˣ} (hr : r ∈ stabilizer X₀) (M : Type u) [MetricSpace M] [Nonempty M]
    (hM : correspondenceEGHDist M X₀ < ⊤) :
    stabilizerAct hr (mkOfFinite M hM) =
      mkOfFinite (ScaledMetric (r : ℝ≥0) M)
        (correspondenceEGHDist_lt_top_trans (correspondenceEGHDist_scaledMetric_lt_top r hM)
          (mem_stabilizer_iff.mp hr)) := by
  rw [stabilizerAct_def, scale_mkOfFinite, cast_mkOfFinite]

@[simp, grind =] theorem edist_stabilizerAct {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ}
    (hr : r ∈ stabilizer X₀) (A B : GHCloud.{u} X₀) :
    edist (stabilizerAct hr A) (stabilizerAct hr B) = (r : ℝ≥0∞) * edist A B := by
  rw [stabilizerAct_def, stabilizerAct_def, edist_cast, edist_scale]

@[simp, grind =] theorem dist_stabilizerAct {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ}
    (hr : r ∈ stabilizer X₀) (A B : GHCloud.{u} X₀) :
    dist (stabilizerAct hr A) (stabilizerAct hr B) = ((r : ℝ≥0) : ℝ) * dist A B := by
  rw [stabilizerAct_def, stabilizerAct_def, dist_cast, dist_scale]

@[simp] theorem stabilizerAct_one {X₀ : Type u} [MetricSpace X₀] (A : GHCloud.{u} X₀) :
    stabilizerAct (one_mem (stabilizer X₀)) A = A := by
  rw [stabilizerAct_def]
  exact cast_scale_one A

/-- Congruence of `stabilizerAct` under equal scale parameters. -/
theorem stabilizerAct_congr {X₀ : Type u} [MetricSpace X₀] {r s : ℝ≥0ˣ} (hrs : r = s)
    (hr : r ∈ stabilizer X₀) (hs : s ∈ stabilizer X₀) (A : GHCloud.{u} X₀) :
    stabilizerAct hr A = stabilizerAct hs A := by
  subst hrs; rfl

/-- Multiplicativity of the stabilizer action:
`stabilizerAct (mul_mem hr hs) A = stabilizerAct hr (stabilizerAct hs A)`. -/
theorem stabilizerAct_mul {X₀ : Type u} [MetricSpace X₀] {r s : ℝ≥0ˣ}
    (hr : r ∈ stabilizer X₀) (hs : s ∈ stabilizer X₀) (A : GHCloud.{u} X₀) :
    stabilizerAct (mul_mem hr hs) A = stabilizerAct hr (stabilizerAct hs A) := by
  obtain ⟨M, hM, rfl⟩ := exists_rep A
  rw [stabilizerAct_mkOfFinite, stabilizerAct_mkOfFinite, stabilizerAct_mkOfFinite,
    mkOfFinite_eq_iff]
  exact correspondenceEGHDist_eq_zero_of_isometryEquiv
    (ScaledMetric.mulUnitsIsometryEquiv r s M.Carrier)

/-- Commutativity of the stabilizer action for any two elements of `stabilizer X₀`. -/
theorem stabilizerAct_comm {X₀ : Type u} [MetricSpace X₀] {r s : ℝ≥0ˣ}
    (hr : r ∈ stabilizer X₀) (hs : s ∈ stabilizer X₀) (A : GHCloud.{u} X₀) :
    stabilizerAct hr (stabilizerAct hs A) = stabilizerAct hs (stabilizerAct hr A) := by
  rw [← stabilizerAct_mul hr hs A, ← stabilizerAct_mul hs hr A]
  exact stabilizerAct_congr (mul_comm r s) (mul_mem hr hs) (mul_mem hs hr) A

/-- Left inverse law for the stabilizer action. -/
@[simp] theorem stabilizerAct_inv_left {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ}
    (hr : r ∈ stabilizer X₀) (A : GHCloud.{u} X₀) :
    stabilizerAct (inv_mem hr) (stabilizerAct hr A) = A := by
  rw [← stabilizerAct_mul (inv_mem hr) hr A,
    stabilizerAct_congr (inv_mul_cancel r) (mul_mem (inv_mem hr) hr) (one_mem _)]
  exact stabilizerAct_one A

/-- Right inverse law for the stabilizer action. -/
theorem stabilizerAct_inv_right {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ}
    (hr : r ∈ stabilizer X₀) (A : GHCloud.{u} X₀) :
    stabilizerAct hr (stabilizerAct (inv_mem hr) A) = A := by
  rw [← stabilizerAct_mul hr (inv_mem hr) A,
    stabilizerAct_congr (mul_inv_cancel r) (mul_mem hr (inv_mem hr)) (one_mem _)]
  exact stabilizerAct_one A

/-- `stabilizerAct hr` is bijective on `GHCloud.{u} X₀`. -/
theorem stabilizerAct_bijective {X₀ : Type u} [MetricSpace X₀] {r : ℝ≥0ˣ}
    (hr : r ∈ stabilizer X₀) :
    Function.Bijective (stabilizerAct hr : GHCloud.{u} X₀ → GHCloud.{u} X₀) :=
  ⟨fun _ _ h ↦ by
    have := congrArg (stabilizerAct (inv_mem hr)) h
    simpa only [stabilizerAct_inv_left] using this,
   fun B ↦ ⟨stabilizerAct (inv_mem hr) B, stabilizerAct_inv_right hr B⟩⟩

/-- Predicate asserting that `C : GHCloud.{u} X₀` is a center of the cloud `[X₀]`, i.e., fixed
by `stabilizerAct hr` for every $r \in \mathrm{St}([X_0])$. -/
@[expose] def IsCenter {X₀ : Type u} [MetricSpace X₀] (C : GHCloud.{u} X₀) : Prop :=
  ∀ ⦃r : ℝ≥0ˣ⦄ (hr : r ∈ stabilizer X₀), stabilizerAct hr C = C

/-- Equational unfolding of `Metric.GHCloud.IsCenter`. -/
theorem isCenter_def {X₀ : Type u} [MetricSpace X₀] (C : GHCloud.{u} X₀) :
    IsCenter C = ∀ ⦃r : ℝ≥0ˣ⦄ (hr : r ∈ stabilizer X₀), stabilizerAct hr C = C := rfl

@[simp, grind =] theorem isCenter_iff {X₀ : Type u} [MetricSpace X₀] {C : GHCloud.{u} X₀} :
    IsCenter C ↔ ∀ ⦃r : ℝ≥0ˣ⦄ (hr : r ∈ stabilizer X₀), stabilizerAct hr C = C := Iff.rfl

/-- Representative characterization of `IsCenter`: `[M]` is a cloud center iff
`correspondenceEGHDist (ScaledMetric r M) M = 0` for all `r ∈ stabilizer X₀`. -/
theorem isCenter_mkOfFinite_iff {X₀ : Type u} [MetricSpace X₀]
    (M : Type u) [MetricSpace M] [Nonempty M] (hM : correspondenceEGHDist M X₀ < ⊤) :
    IsCenter (mkOfFinite M hM) ↔
      ∀ ⦃r : ℝ≥0ˣ⦄, r ∈ stabilizer X₀ →
        correspondenceEGHDist (ScaledMetric (r : ℝ≥0) M) M = 0 := by
  simp only [isCenter_iff, stabilizerAct_mkOfFinite, mkOfFinite_eq_iff]

/-- Every nonempty cloud `GHCloud.{u} X₀` with nontrivial stabilizer admits a unique cloud center.
-/
theorem existsUnique_isCenter {X₀ : Type u} [MetricSpace X₀] [Nonempty X₀]
    (hSt : stabilizer X₀ ≠ ⊥) : ∃! C : GHCloud.{u} X₀, IsCenter C := by
  obtain ⟨⟨r₀, hr₀⟩, hr₀_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hSt
  have hr₀_ne1 : r₀ ≠ 1 := fun h ↦ hr₀_ne (Subtype.ext h)
  let r : ℝ≥0ˣ := if (r₀ : ℝ≥0) < 1 then r₀ else r₀⁻¹
  have hr : r ∈ stabilizer X₀ := by
    dsimp only [r]
    split_ifs
    · exact hr₀
    · exact inv_mem hr₀
  have hr_lt_one : (r : ℝ≥0) < 1 := by
    dsimp only [r]
    split_ifs with hlt
    · exact hlt
    · have hgt : (1 : ℝ≥0) < (r₀ : ℝ≥0) :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (Units.val_injective.ne hr₀_ne1))
      simpa only [Units.val_inv_eq_inv_val] using inv_lt_one_of_one_lt₀ hgt
  let f : GHCloud.{u} X₀ → GHCloud.{u} X₀ := stabilizerAct hr
  have hf : ContractingWith (r : ℝ≥0) f :=
    ⟨hr_lt_one, fun A B ↦ (edist_stabilizerAct hr A B).le⟩
  let C : GHCloud.{u} X₀ := hf.fixedPoint f
  have hfC : f C = C := hf.fixedPoint_isFixedPt
  have hC : IsCenter C := fun μ hμ ↦ by
    have hfix : Function.IsFixedPt f (stabilizerAct hμ C) := by
      change f (stabilizerAct hμ C) = stabilizerAct hμ C
      dsimp only [f]
      rw [stabilizerAct_comm hr hμ C]
      exact congrArg (stabilizerAct hμ) hfC
    exact hf.fixedPoint_unique hfix
  refine ⟨C, hC, fun C' hC' ↦ ?_⟩
  exact hf.fixedPoint_unique (hC' hr)

/-- The canonical center of a nonempty cloud with nontrivial stabilizer. -/
@[expose] def center {X₀ : Type u} [MetricSpace X₀] [Nonempty X₀] (hSt : stabilizer X₀ ≠ ⊥) :
    GHCloud.{u} X₀ :=
  (existsUnique_isCenter hSt).choose

/-- `GHCloud.center hSt` satisfies `GHCloud.IsCenter`. -/
theorem isCenter_center {X₀ : Type u} [MetricSpace X₀] [Nonempty X₀] (hSt : stabilizer X₀ ≠ ⊥) :
    IsCenter (center hSt) :=
  (existsUnique_isCenter hSt).choose_spec.1

/-- Any cloud center in `GHCloud.{u} X₀` equals `GHCloud.center hSt`. -/
theorem eq_center_of_isCenter {X₀ : Type u} [MetricSpace X₀] [Nonempty X₀]
    (hSt : stabilizer X₀ ≠ ⊥) {C : GHCloud.{u} X₀} (hC : IsCenter C) :
    C = center hSt :=
  (existsUnique_isCenter hSt).choose_spec.2 C hC

/-- Every nontrivial subgroup `S ≤ ℝ≥0ˣ` contains an element `l > 1` together with all of its
integer powers `l ^ j` (`j : ℤ`). -/
theorem exists_one_lt_zpow_mem_of_ne_bot {S : Subgroup ℝ≥0ˣ} (hS : S ≠ ⊥) :
    ∃ l : ℝ≥0ˣ, 1 < ((l : ℝ≥0) : ℝ) ∧ ∀ j : ℤ, l ^ j ∈ S := by
  obtain ⟨⟨r, hr⟩, hr_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hS
  have hr_ne1 : r ≠ 1 := fun h ↦ hr_ne (Subtype.ext h)
  let l : ℝ≥0ˣ := if 1 < ((r : ℝ≥0) : ℝ) then r else r⁻¹
  have hl_mem : l ∈ S := by
    dsimp only [l]; split_ifs
    · exact hr
    · exact inv_mem hr
  have hl_gt : 1 < ((l : ℝ≥0) : ℝ) := by
    dsimp only [l]
    split_ifs with hgt
    · exact hgt
    · have hr_pos : (0 : ℝ) < ((r : ℝ≥0) : ℝ) :=
        NNReal.coe_pos.mpr (pos_of_ne_zero (Units.ne_zero r))
      have hr_ne_one : ((r : ℝ≥0) : ℝ) ≠ 1 := by
        intro h
        apply hr_ne1
        apply Units.ext
        exact NNReal.coe_injective (by simpa using h)
      have hr_lt : ((r : ℝ≥0) : ℝ) < 1 := lt_of_le_of_ne (not_lt.mp hgt) hr_ne_one
      rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
      exact (one_lt_inv₀ hr_pos).mpr hr_lt
  exact ⟨l, hl_gt, fun j ↦ S.zpow_mem hl_mem j⟩

/-- Every nontrivial subgroup `S ≤ ℝ≥0ˣ` is unbounded above in `ℝ`. -/
theorem exists_mem_gt_of_ne_bot {S : Subgroup ℝ≥0ˣ} (hS : S ≠ ⊥) (B : ℝ) :
    ∃ k : ℝ≥0ˣ, k ∈ S ∧ B < ((k : ℝ≥0) : ℝ) := by
  obtain ⟨l, hl_gt, hl_pow⟩ := exists_one_lt_zpow_mem_of_ne_bot hS
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hl_gt
  refine ⟨l ^ n, ?_, ?_⟩
  · simpa only [zpow_natCast] using hl_pow n
  · simpa only [Units.val_pow_eq_pow_val, NNReal.coe_pow] using hn

/-- If `stabilizer X₀ ≠ ⊥`, there exists `l > 1` with `l ^ j ∈ stabilizer X₀` for all `j : ℤ`. -/
theorem exists_one_lt_zpow_mem_stabilizer {X₀ : Type u} [MetricSpace X₀]
    (hSt : stabilizer X₀ ≠ ⊥) :
    ∃ l : ℝ≥0ˣ, 1 < ((l : ℝ≥0) : ℝ) ∧ ∀ j : ℤ, l ^ j ∈ stabilizer X₀ :=
  exists_one_lt_zpow_mem_of_ne_bot hSt

/-- If `stabilizer X₀ ≠ ⊥`, then `stabilizer X₀` is unbounded above in `ℝ`. -/
theorem exists_mem_stabilizer_gt {X₀ : Type u} [MetricSpace X₀] (hSt : stabilizer X₀ ≠ ⊥)
    (B : ℝ) : ∃ k : ℝ≥0ˣ, k ∈ stabilizer X₀ ∧ B < ((k : ℝ≥0) : ℝ) :=
  exists_mem_gt_of_ne_bot hSt B

/-! ### Benchmark Stabilizers and Centers for `[Δ₁]` and `[ℝ]` -/

private lemma subgroup_top_ne_bot : (⊤ : Subgroup ℝ≥0ˣ) ≠ ⊥ := by
  intro h
  have hmem : Units.mk0 (2 : ℝ≥0) two_ne_zero ∈ (⊥ : Subgroup ℝ≥0ˣ) := h ▸ Subgroup.mem_top _
  rw [Subgroup.mem_bot] at hmem
  have h2 : (2 : ℝ≥0) = 1 := congrArg Units.val hmem
  norm_num at h2

/-- General self-similar criterion: if `correspondenceEGHDist (ScaledMetric r X₀) X₀ = 0` for
all `r : ℝ≥0ˣ`, then `stabilizer X₀ = ⊤`. -/
theorem stabilizer_eq_top_of_forall_correspondenceEGHDist_zero {X₀ : Type u} [MetricSpace X₀]
    (h : ∀ r : ℝ≥0ˣ, correspondenceEGHDist (ScaledMetric (r : ℝ≥0) X₀) X₀ = 0) :
    stabilizer X₀ = ⊤ := by
  rw [eq_top_iff]
  intro r _
  rw [mem_stabilizer_iff, h r]
  simp

/-- If `X₀` is nonempty and `correspondenceEGHDist (ScaledMetric r X₀) X₀ = 0` for all `r : ℝ≥0ˣ`,
then `GHCloud.basepoint` is the (unique) cloud center of `GHCloud.{u} X₀`. -/
theorem isCenter_basepoint_of_forall_correspondenceEGHDist_zero {X₀ : Type u} [MetricSpace X₀]
    [Nonempty X₀] (h : ∀ r : ℝ≥0ˣ, correspondenceEGHDist (ScaledMetric (r : ℝ≥0) X₀) X₀ = 0) :
    IsCenter (basepoint : GHCloud.{u} X₀) := by
  rw [basepoint_def, isCenter_mkOfFinite_iff]
  exact fun r _ ↦ h r

/-- Any subsingleton metric space has full stabilizer `⊤`. -/
theorem stabilizer_eq_top_of_subsingleton (X₀ : Type u) [MetricSpace X₀] [Subsingleton X₀] :
    stabilizer X₀ = ⊤ :=
  stabilizer_eq_top_of_forall_correspondenceEGHDist_zero fun r ↦
    correspondenceEGHDist_eq_zero_of_isometryEquiv
      (ScaledMetric.subsingletonIsometryEquiv (r : ℝ≥0) X₀)

/-- Any subsingleton metric space has nontrivial stabilizer. -/
theorem stabilizer_ne_bot_of_subsingleton (X₀ : Type u) [MetricSpace X₀] [Subsingleton X₀] :
    stabilizer X₀ ≠ ⊥ :=
  (stabilizer_eq_top_of_subsingleton X₀) ▸ subgroup_top_ne_bot

/-- For any nonempty subsingleton metric space `X₀`, `GHCloud.basepoint` is the center of
`GHCloud.{u} X₀`. -/
theorem isCenter_basepoint_of_subsingleton (X₀ : Type u) [MetricSpace X₀] [Nonempty X₀]
    [Subsingleton X₀] : IsCenter (basepoint : GHCloud.{u} X₀) :=
  isCenter_basepoint_of_forall_correspondenceEGHDist_zero fun r ↦
    correspondenceEGHDist_eq_zero_of_isometryEquiv
      (ScaledMetric.subsingletonIsometryEquiv (r : ℝ≥0) X₀)

/-- The stabilizer of the bounded cloud `BoundedGHCloud.{u}` (`ULift.{u} PUnit`) is `⊤`. -/
@[simp] theorem stabilizer_ulift_punit : stabilizer (ULift.{u} PUnit) = ⊤ :=
  stabilizer_eq_top_of_subsingleton (ULift.{u} PUnit)

/-- `GHCloud.basepoint` is the unique cloud center of `BoundedGHCloud.{u}`. -/
theorem isCenter_boundedGHCloud_basepoint :
    IsCenter (basepoint : BoundedGHCloud.{u}) :=
  isCenter_basepoint_of_subsingleton (ULift.{u} PUnit)

/-- The cloud stabilizer of `ℝ` is `⊤`. -/
@[simp] theorem stabilizer_real : stabilizer ℝ = ⊤ :=
  stabilizer_eq_top_of_forall_correspondenceEGHDist_zero fun r ↦
    correspondenceEGHDist_eq_zero_of_isometryEquiv (ScaledMetric.realIsometryEquiv r)

/-- The cloud stabilizer of `ℝ` is nontrivial. -/
theorem stabilizer_real_ne_bot : stabilizer ℝ ≠ ⊥ :=
  stabilizer_real ▸ subgroup_top_ne_bot

/-- `GHCloud.basepoint : GHCloud.{0} ℝ` is the unique cloud center of `[ℝ]`. -/
theorem isCenter_real_basepoint : IsCenter (basepoint : GHCloud.{0} ℝ) :=
  isCenter_basepoint_of_forall_correspondenceEGHDist_zero fun r ↦
    correspondenceEGHDist_eq_zero_of_isometryEquiv (ScaledMetric.realIsometryEquiv r)

/-- The cloud stabilizer of `ULift.{u} ℝ` is `⊤`. -/
@[simp] theorem stabilizer_ulift_real : stabilizer (ULift.{u} ℝ) = ⊤ :=
  stabilizer_eq_top_of_forall_correspondenceEGHDist_zero fun r ↦
    correspondenceEGHDist_eq_zero_of_isometryEquiv (ScaledMetric.uliftRealIsometryEquiv r)

/-- The cloud stabilizer of `ULift.{u} ℝ` is nontrivial. -/
theorem stabilizer_ulift_real_ne_bot : stabilizer (ULift.{u} ℝ) ≠ ⊥ :=
  stabilizer_ulift_real ▸ subgroup_top_ne_bot

/-- `GHCloud.basepoint : GHCloud.{u} (ULift.{u} ℝ)` is the unique cloud center of `[ℝ]`. -/
theorem isCenter_ulift_real_basepoint : IsCenter (basepoint : GHCloud.{u} (ULift.{u} ℝ)) :=
  isCenter_basepoint_of_forall_correspondenceEGHDist_zero fun r ↦
    correspondenceEGHDist_eq_zero_of_isometryEquiv (ScaledMetric.uliftRealIsometryEquiv r)

end StabilizerAndCenter

end GHCloud

end Metric
