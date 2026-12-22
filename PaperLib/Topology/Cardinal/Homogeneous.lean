/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Real.Cardinality

/-!
# Cardinality Homogeneous Topological Spaces

A topological space $X$ is *cardinality homogeneous*
(`PaperLib.TopologicalSpace.IsCardinalityHomogeneous`) if every nonempty open subset $U \subseteq X$
satisfies $\#U = \#X$.

This module establishes the basic API for `PaperLib.TopologicalSpace.IsCardinalityHomogeneous`:
subsingleton spaces, restriction to open subsets, infinitude of nontrivial $T_1$ cardinality
homogeneous spaces, cardinality of positive-radius open balls in pseudometric and pseudoemetric
spaces, invariance under homeomorphisms, the theorem that every real topological vector space
(more generally, any `AddCommGroup` equipped with a continuous `ℝ`-module action and continuous
addition) is cardinality homogeneous, and concrete witnesses on $\mathbb{R}$ and `Bool`. All
results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.TopologicalSpace.IsCardinalityHomogeneous`: predicate asserting that every nonempty
  open subset of $X$ has cardinality $\#X$.

## Main results

- `PaperLib.TopologicalSpace.IsCardinalityHomogeneous.of_subsingleton`,
  `PaperLib.TopologicalSpace.IsCardinalityHomogeneous.of_isOpen`,
  `PaperLib.TopologicalSpace.IsCardinalityHomogeneous.infinite_of_nontrivial_t1Space`:
  subsingleton spaces, open-subset heredity, and infinitude of nontrivial $T_1$ spaces.
- `PaperLib.TopologicalSpace.IsCardinalityHomogeneous.mk_ball_eq`,
  `PaperLib.TopologicalSpace.IsCardinalityHomogeneous.mk_eball_eq`:
  cardinalities of positive-radius open balls in pseudometric and pseudoemetric spaces.
- `PaperLib.TopologicalSpace.IsCardinalityHomogeneous.of_homeomorph`,
  `PaperLib.Homeomorph.isCardinalityHomogeneous_iff`:
  transfer and invariance of cardinality homogeneity under homeomorphisms.
- `PaperLib.TopologicalSpace.isCardinalityHomogeneous_of_continuousSMul_real`:
  every topological space with continuous addition and a continuous `ℝ`-module action is
  cardinality homogeneous.
- `PaperLib.TopologicalSpace.isCardinalityHomogeneous_real`,
  `PaperLib.TopologicalSpace.not_isCardinalityHomogeneous_bool`:
  concrete results on $\mathbb{R}$ and `Bool`.

## References

- R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics 6, Heldermann
  Verlag, Berlin, 1989, ISBN `3-88538-006-4`.
- I. Juhász, *Cardinal Functions in Topology — Ten Years Later*, Mathematical Centre Tracts 123,
  Mathematisch Centrum, Amsterdam, 1980.
- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Addison-Wesley, Reading, MA,
  1966.
* S. A. Bogatyi, E. A. Reznichenko, A. A. Tuzhilin, *Surjective Mappings in the Hyers--Ulam
  Theorem and the Gromov--Hausdorff Distance*, arXiv:2512.22776 (2025) (source licensed under
  CC0 1.0).
-/

public section

namespace PaperLib

namespace TopologicalSpace

section Basic

open Cardinal ENNReal Filter Pointwise Set Topology

/-- A topological space $X$ is *cardinality homogeneous* if every nonempty open subset
$U \subseteq X$ has the same cardinality as $X$. -/
@[expose]
def IsCardinalityHomogeneous (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → #U = #X

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsCardinalityHomogeneous`. -/
lemma isCardinalityHomogeneous_def (X : Type*) [TopologicalSpace X] :
    IsCardinalityHomogeneous X = ∀ U : Set X, IsOpen U → U.Nonempty → #U = #X :=
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.IsCardinalityHomogeneous`. -/
lemma isCardinalityHomogeneous_iff {X : Type*} [TopologicalSpace X] :
    IsCardinalityHomogeneous X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → #U = #X :=
  Iff.rfl

/-- In a cardinality homogeneous space $X$, every nonempty open subset $U \subseteq X$ satisfies
$\#U = \#X$. -/
lemma IsCardinalityHomogeneous.card_eq {X : Type*} [TopologicalSpace X]
    (hX : IsCardinalityHomogeneous X) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    #U = #X :=
  hX U hU hne

/-- Every subsingleton topological space is cardinality homogeneous. -/
theorem IsCardinalityHomogeneous.of_subsingleton {X : Type*} [TopologicalSpace X]
    [Subsingleton X] : IsCardinalityHomogeneous X := by
  intro U _ ⟨x, hx⟩
  have hU : U = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
  rw [hU, Cardinal.mk_univ]

/-- Every open subset of a cardinality homogeneous topological space is cardinality homogeneous in
the subspace topology. -/
theorem IsCardinalityHomogeneous.of_isOpen {X : Type*} [TopologicalSpace X]
    (hX : IsCardinalityHomogeneous X) {U : Set X} (hU : IsOpen U) :
    IsCardinalityHomogeneous U := by
  intro V hV ⟨x, hxV⟩
  rcases isOpen_induced_iff.mp hV with ⟨W, hW, rfl⟩
  have himg : Subtype.val '' (Subtype.val ⁻¹' W : Set ↥U) = W ∩ U := by
    rw [Subtype.image_preimage_val, Set.inter_comm]
  have hWU : #(W ∩ U : Set X) = #X := hX.card_eq (hW.inter hU) ⟨x.val, hxV, x.property⟩
  have hUX : #U = #X := hX.card_eq hU ⟨x.val, x.property⟩
  calc
    #(Subtype.val ⁻¹' W : Set ↥U)
      = #(Subtype.val '' (Subtype.val ⁻¹' W : Set ↥U)) :=
        (Cardinal.mk_image_eq Subtype.val_injective).symm
    _ = #(W ∩ U : Set X) := by rw [himg]
    _ = #X := hWU
    _ = #U := hUX.symm

/-- Every nontrivial cardinality homogeneous $T_1$ topological space is infinite. -/
theorem IsCardinalityHomogeneous.infinite_of_nontrivial_t1Space {X : Type*} [TopologicalSpace X]
    [T1Space X] [Nontrivial X] (hX : IsCardinalityHomogeneous X) : Infinite X := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hU : IsOpen ({y}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.card_eq hU ⟨x, hxy⟩)
  by_contra hfin
  have : Finite X := not_infinite_iff_finite.mp hfin
  have hinj : Function.Injective (fun z : X ↦ (e.symm z).val) :=
    Subtype.val_injective.comp e.symm.injective
  obtain ⟨z, hz⟩ := Finite.injective_iff_surjective.mp hinj y
  exact (e.symm z).property hz

/-- In a cardinality homogeneous pseudometric space $X$, every open ball of positive radius
$r > 0$ has cardinality $\#X$. -/
theorem IsCardinalityHomogeneous.mk_ball_eq {X : Type*} [PseudoMetricSpace X]
    (hX : IsCardinalityHomogeneous X) (x : X) {r : ℝ} (hr : 0 < r) :
    #(Metric.ball x r) = #X :=
  hX.card_eq Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩

/-- In a cardinality homogeneous pseudoemetric space $X$, every extended open ball of positive
radius $r > 0$ has cardinality $\#X$. -/
theorem IsCardinalityHomogeneous.mk_eball_eq {X : Type*} [PseudoEMetricSpace X]
    (hX : IsCardinalityHomogeneous X) (x : X) {r : ℝ≥0∞} (hr : 0 < r) :
    #(Metric.eball x r) = #X :=
  hX.card_eq Metric.isOpen_eball ⟨x, Metric.mem_eball_self hr⟩

section Homeomorph

universe u v

/-- Cardinality homogeneity is preserved under homeomorphisms. -/
theorem IsCardinalityHomogeneous.of_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsCardinalityHomogeneous X) (e : X ≃ₜ Y) :
    IsCardinalityHomogeneous Y := by
  intro V hV ⟨y, hyV⟩
  let U : Set X := e ⁻¹' V
  have hU : #U = #X := hX.card_eq (hV.preimage e.continuous) ⟨e.symm y, by simpa [U] using hyV⟩
  let fUV : ↥U ≃ ↥V :=
    { toFun := fun x ↦ ⟨e x.val, x.property⟩
      invFun := fun z ↦ ⟨e.symm z.val, by simp [U, z.property]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.val) }
  have hUV : Cardinal.lift.{v} #U = Cardinal.lift.{u} #V := Cardinal.lift_mk_eq'.mpr ⟨fUV⟩
  have hXY : Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y := Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv⟩
  rw [hU, hXY] at hUV
  exact Cardinal.lift_inj.mp hUV.symm

end Homeomorph

end Basic

end TopologicalSpace

namespace Homeomorph

universe u v

/-- Homeomorphic topological spaces simultaneously satisfy or fail
`PaperLib.TopologicalSpace.IsCardinalityHomogeneous`. -/
theorem isCardinalityHomogeneous_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsCardinalityHomogeneous X ↔ TopologicalSpace.IsCardinalityHomogeneous Y :=
  ⟨fun hX ↦ hX.of_homeomorph e, fun hY ↦ hY.of_homeomorph e.symm⟩

end Homeomorph

namespace TopologicalSpace

section RealModule

open Cardinal Filter Pointwise Topology

universe u

/-- Every `AddCommGroup` equipped with an `ℝ`-module structure and a topology making addition and
real scalar multiplication continuous is cardinality homogeneous. -/
theorem isCardinalityHomogeneous_of_continuousSMul_real {X : Type u} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X] :
    IsCardinalityHomogeneous X := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · exact IsCardinalityHomogeneous.of_subsingleton
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    have hinj : Function.Injective (fun t : ℝ ↦ t • x₀) := by
      intro t₁ t₂ ht
      dsimp only at ht
      have hsub0 : (t₁ - t₂) • x₀ = 0 := by rw [sub_smul, ht, sub_self]
      rcases smul_eq_zero.mp hsub0 with h0 | hx
      · exact sub_eq_zero.mp h0
      · exact (hx₀ hx).elim
    have hcont_le : (Cardinal.continuum : Cardinal.{u}) ≤ #X := by
      have hle := Cardinal.lift_mk_le'.mpr ⟨⟨fun t : ℝ ↦ t • x₀, hinj⟩⟩
      simpa only [Cardinal.mk_real, Cardinal.lift_continuum, Cardinal.lift_uzero] using hle
    have haleph0_lt : (Cardinal.aleph0 : Cardinal.{u}) < #X :=
      Cardinal.aleph0_lt_continuum.trans_le hcont_le
    intro U hU ⟨x, hxU⟩
    let V : Set X := {v : X | x + v ∈ U}
    have hVopen : IsOpen V := hU.preimage (continuous_const.add continuous_id)
    have h0V : (0 : X) ∈ V := by simpa [V] using hxU
    let eVU : ↥V ≃ ↥U :=
      { toFun := fun v ↦ ⟨x + v.val, v.property⟩
        invFun := fun u ↦ ⟨-x + u.val, by simp [V]⟩
        left_inv := fun v ↦ Subtype.ext (neg_add_cancel_left x v.val)
        right_inv := fun u ↦ Subtype.ext (add_neg_cancel_left x u.val) }
    have hVU : #V = #U := Cardinal.mk_congr eVU
    let S : ℕ → Set X := fun n ↦ (n + 1 : ℝ) • V
    have huniv : (Set.univ : Set X) = ⋃ n : ℕ, S n := by
      refine (Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ?_).symm
      have htend : Tendsto (fun t : ℝ ↦ t • y) (𝓝 (0 : ℝ)) (𝓝 (0 : X)) :=
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).zero_smul_const y
      have hnhds : (fun t : ℝ ↦ t • y) ⁻¹' V ∈ 𝓝 (0 : ℝ) := htend (hVopen.mem_nhds h0V)
      obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hnhds
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδpos
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have hmem_ball : (1 : ℝ) / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hn1_pos)]
        exact hn
      have hty : ((1 : ℝ) / ((n : ℝ) + 1)) • y ∈ V := hδball hmem_ball
      refine ⟨n, Set.mem_smul_set.mpr ⟨_, hty, ?_⟩⟩
      rw [smul_smul, mul_one_div_cancel hn1_pos.ne', one_smul]
    have hX_le : #X ≤ Cardinal.aleph0 * #U := by
      calc
        #X = #(Set.univ : Set X) := (Cardinal.mk_univ).symm
        _ = #(⋃ n : ℕ, S n) := by rw [huniv]
        _ ≤ Cardinal.lift.{u} #ℕ * ⨆ n : ℕ, #(S n) := by
          simpa only [Cardinal.lift_uzero] using Cardinal.mk_iUnion_le_lift S
        _ ≤ Cardinal.aleph0 * #V := by
          rw [Cardinal.mk_nat, Cardinal.lift_aleph0]
          exact mul_le_mul_right (ciSup_le fun n ↦ Cardinal.mk_image_le) _
        _ = Cardinal.aleph0 * #U := by rw [hVU]
    have hX_le_U : #X ≤ #U := by
      have hmax : #X ≤ max (max (Cardinal.aleph0 : Cardinal.{u}) #U) Cardinal.aleph0 :=
        hX_le.trans (Cardinal.mul_le_max Cardinal.aleph0 #U)
      have hmax' : #X ≤ max (Cardinal.aleph0 : Cardinal.{u}) #U := by
        rwa [max_assoc, max_comm #U Cardinal.aleph0, ← max_assoc, max_self] at hmax
      exact (le_max_iff.mp hmax').resolve_left (not_le_of_gt haleph0_lt)
    exact le_antisymm (Cardinal.mk_set_le U) hX_le_U

end RealModule

/-- The real line $\mathbb{R}$ is cardinality homogeneous. -/
theorem isCardinalityHomogeneous_real : IsCardinalityHomogeneous ℝ :=
  isCardinalityHomogeneous_of_continuousSMul_real

/-- The discrete two-point space `Bool` is not cardinality homogeneous. -/
theorem not_isCardinalityHomogeneous_bool : ¬ IsCardinalityHomogeneous Bool := fun h ↦ by
  have : Infinite Bool := h.infinite_of_nontrivial_t1Space
  exact not_finite Bool

end TopologicalSpace

end PaperLib
