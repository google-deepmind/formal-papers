/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ContinuedFractions.AlphaHurwitz.Basic
public import PaperLib.Geometry.Complex.GeneralizedCircle.Basic

import PaperLib.Geometry.Complex.GeneralizedCircle.Partition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# $\alpha$-Hurwitz Cylinders, Null Preservation, and Finite Partitions

Measure-theoretic and topological partition infrastructure for the $\alpha$-Hurwitz Gauss map
`AlphaHurwitzContFract.gaussMap`, proved unconditionally in PaperLib under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **One-step cylinders (`cylinder`) and local inverse**: countable Borel decomposition of
   `puncturedSquare α`, pushforward identity `image_gaussMap_cylinder_inter`, and bijection
   `bijOn_gaussMap_cylinder` with explicit inverse $w \mapsto (w + b)^{-1}$.
2. **Lebesgue null-set preservation**: planar Lebesgue nullness is preserved under complex
   inversion on $\mathbb{C} \setminus \{0\}$ (`volume_image_inv_eq_zero`), forward images
   (`volume_image_gaussMap_eq_zero`), preimages (`volume_preimage_gaussMap_eq_zero`), and
   arbitrary iterates of `gaussMap` (`volume_iterate_image_gaussMap_eq_zero`).
3. **Topological boundary pushforward inclusion**:
   `frontier_image_gaussMap_cylinder_inter_subset`.
4. **Boundary orbit and generalized-circle finiteness criterion**: the boundary forward orbit
   `orbitFrontier α`, finite partitions up to null sets (`IsPartitionUpToNull`,
   `IsFinitePartition`, `isFinitePartition_iff_nonempty_cylinder`), and the main finiteness
   criterion `exists_isFinitePartition_of_orbit_frontier_subset`.
5. **Examples and admissibility**: `one_third_mem_cylinder_three`, `disjoint_cylinder_two_three`,
   and `cylinder_zero_of_mem_admissibleSet`.

## Main definitions

* `AlphaHurwitzContFract.cylinder`: the one-step $\alpha$-Hurwitz cylinder
  $[b]_\alpha = \{z \in U_\alpha^* \mid [z^{-1}]_\alpha = b\}$ for $b \in \mathbb{Z}[i]$.
* `AlphaHurwitzContFract.orbitFrontier`: forward orbit
  $\bigcup_{j=0}^\infty T_\alpha^j(\partial U_\alpha)$ of the fundamental-square boundary.
* `AlphaHurwitzContFract.IsPartitionUpToNull`: finite pairwise-disjoint Borel collection covering
  `square α` up to planar Lebesgue measure zero.
* `AlphaHurwitzContFract.IsFinitePartition`: finite partition of `square α` up to null sets
  stable under `gaussMap α` on each cylinder modulo null sets.

## Main results

* `AlphaHurwitzContFract.mem_cylinder_iff_inv_sub_mem_square`,
  `AlphaHurwitzContFract.disjoint_cylinder`, `AlphaHurwitzContFract.iUnion_cylinder_eq`,
  `AlphaHurwitzContFract.measurableSet_cylinder`,
  `AlphaHurwitzContFract.image_gaussMap_cylinder_inter`,
  `AlphaHurwitzContFract.invOn_gaussMap_cylinder`,
  `AlphaHurwitzContFract.bijOn_gaussMap_cylinder`,
  `AlphaHurwitzContFract.image_gaussMap_cylinder`: cylinder measurability, countable partition,
  pushforward, and local inverse identities.
* `AlphaHurwitzContFract.volume_image_inv_eq_zero`,
  `AlphaHurwitzContFract.volume_image_gaussMap_eq_zero`,
  `AlphaHurwitzContFract.volume_preimage_gaussMap_eq_zero`,
  `AlphaHurwitzContFract.volume_iterate_image_gaussMap_eq_zero`: planar Lebesgue null-set
  preservation under inversion, `gaussMap α`, preimages, and iterates.
* `AlphaHurwitzContFract.frontier_image_gaussMap_cylinder_inter_subset`: topological boundary
  inclusion under cylinder pushforwards.
* `AlphaHurwitzContFract.frontier_square_subset_orbitFrontier`,
  `AlphaHurwitzContFract.image_gaussMap_orbitFrontier_subset`,
  `AlphaHurwitzContFract.isFinitePartition_iff_nonempty_cylinder`,
  `AlphaHurwitzContFract.exists_isFinitePartition_of_orbit_frontier_subset`: generalized-circle
  boundary finiteness criterion for `gaussMap α`.
* `AlphaHurwitzContFract.one_third_mem_cylinder_three`,
  `AlphaHurwitzContFract.disjoint_cylinder_two_three`,
  `AlphaHurwitzContFract.cylinder_zero_of_mem_admissibleSet`: cylinder witnesses and
  admissible zero-cylinder emptiness.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters 1
  and 7, ISBN 0-07-100276-6.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ,
  Chapters 2 and 3, ISBN 0-13-181629-2.
* [V. I. Bogachev, *Measure Theory. Vol. I*][bogachev2007] (2007), Springer-Verlag, Berlin, Chapter
  1 and Section 3.7, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* C. Kalle, F. M. Sélley, and J. M. Thuswaldner, *A finiteness condition for complex continued
  fraction algorithms*, Proc. Amer. Math. Soc. (2025).
* Charlene Kalle, Fanni M. Sélley, Jörg M. Thuswaldner, *A finiteness condition for complex
  continued fraction algorithms*, arXiv:2406.18689 (2024) (source licensed under CC BY 4.0).

## Tags

alpha-Hurwitz continued fractions, cylinder sets, Lebesgue null sets, finite Markov partition,
generalized circles
-/

public section

namespace AlphaHurwitzContFract

open Complex Filter MeasureTheory Set Topology

/-! ### One-step $\alpha$-Hurwitz cylinders and local inverses -/

/-- The one-step $\alpha$-Hurwitz cylinder $[b]_\alpha = \{z \in U_\alpha^* \mid
[z^{-1}]_\alpha = b\}$ associated to a Gaussian integer $b \in \mathbb{Z}[i]$. -/
@[expose] def cylinder (α : ℝ × ℝ) (b : GaussianInt) : Set ℂ :=
  {z ∈ puncturedSquare α | round α z⁻¹ = b}

theorem cylinder_def (α : ℝ × ℝ) (b : GaussianInt) :
    cylinder α b = {z ∈ puncturedSquare α | round α z⁻¹ = b} := rfl

@[simp, grind =] theorem mem_cylinder_iff {α : ℝ × ℝ} {b : GaussianInt} {z : ℂ} :
    z ∈ cylinder α b ↔ z ∈ puncturedSquare α ∧ round α z⁻¹ = b := Iff.rfl

theorem cylinder_subset_puncturedSquare (α : ℝ × ℝ) (b : GaussianInt) :
    cylinder α b ⊆ puncturedSquare α :=
  fun _ hz ↦ hz.1

theorem cylinder_subset_square (α : ℝ × ℝ) (b : GaussianInt) :
    cylinder α b ⊆ square α :=
  (cylinder_subset_puncturedSquare α b).trans (puncturedSquare_subset_square α)

/-- A point $z \in \mathbb{C}$ lies in $[b]_\alpha$ if and only if $z \in U_\alpha^*$ and
$z^{-1} - b \in U_\alpha$. -/
theorem mem_cylinder_iff_inv_sub_mem_square {α : ℝ × ℝ} {b : GaussianInt} {z : ℂ} :
    z ∈ cylinder α b ↔ z ∈ puncturedSquare α ∧ z⁻¹ - (b : ℂ) ∈ square α := by
  rw [mem_cylinder_iff, sub_mem_square_iff_round_eq]

/-- Distinct digits $b_1 \ne b_2$ yield disjoint one-step cylinders. -/
theorem disjoint_cylinder {α : ℝ × ℝ} {b₁ b₂ : GaussianInt} (hne : b₁ ≠ b₂) :
    Disjoint (cylinder α b₁) (cylinder α b₂) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne (hz₁.2.symm.trans hz₂.2)

/-- The one-step cylinders $\{[b]_\alpha : b \in \mathbb{Z}[i]\}$ partition `puncturedSquare α`. -/
theorem iUnion_cylinder_eq (α : ℝ × ℝ) :
    ⋃ b : GaussianInt, cylinder α b = puncturedSquare α := by
  ext z
  exact ⟨fun hz ↦ let ⟨_, hzc⟩ := Set.mem_iUnion.mp hz; hzc.1,
    fun hz ↦ Set.mem_iUnion.mpr ⟨round α z⁻¹, hz, rfl⟩⟩

/-- Every one-step cylinder `cylinder α b` is Borel measurable. -/
theorem measurableSet_cylinder (α : ℝ × ℝ) (b : GaussianInt) :
    MeasurableSet (cylinder α b) := by
  rw [show cylinder α b = puncturedSquare α ∩ (fun z : ℂ ↦ round α z⁻¹) ⁻¹' {b} by
    ext z; simp [Set.mem_preimage]]
  exact (measurableSet_puncturedSquare α).inter
    ((measurableSet_singleton b).preimage ((measurable_round α).comp measurable_inv))

/-- Pushforward characterization of `gaussMap α` on `cylinder α b ∩ X`. -/
theorem image_gaussMap_cylinder_inter (α : ℝ × ℝ) (b : GaussianInt) (X : Set ℂ) :
    gaussMap α '' (cylinder α b ∩ X) =
      {w ∈ square α | w + (b : ℂ) ≠ 0 ∧ (w + (b : ℂ))⁻¹ ∈ X ∩ puncturedSquare α} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz_cyl, hzX⟩, rfl⟩
    have hz_psq : z ∈ puncturedSquare α := hz_cyl.1
    have hz0 : z ≠ 0 := (mem_puncturedSquare_iff.mp hz_psq).2
    have hT : gaussMap α z = z⁻¹ - (b : ℂ) := by
      rw [gaussMap_of_ne_zero α hz0, hz_cyl.2]
    refine ⟨gaussMap_mem_square_of_ne_zero hz0, ?_, ?_⟩
    · rw [hT, sub_add_cancel]
      exact inv_ne_zero hz0
    · rw [hT, sub_add_cancel, inv_inv]
      exact ⟨hzX, hz_psq⟩
  · rintro ⟨hw_sq, hwb0, hwX, hw_psq⟩
    set z : ℂ := (w + (b : ℂ))⁻¹
    have hz0 : z ≠ 0 := (mem_puncturedSquare_iff.mp hw_psq).2
    have hz_round : round α z⁻¹ = b :=
      sub_mem_square_iff_round_eq.mp
        (by dsimp [z]; rw [inv_inv, add_sub_cancel_right]; exact hw_sq)
    refine ⟨z, ⟨⟨hw_psq, hz_round⟩, hwX⟩, ?_⟩
    rw [gaussMap_of_ne_zero α hz0, hz_round]
    dsimp [z]
    rw [inv_inv, add_sub_cancel_right]

/-- On `[b]_\alpha`, $w \mapsto (w + b)^{-1}$ recovers $z$ from $T_\alpha(z)$. -/
theorem inv_add_gaussMap_eq {α : ℝ × ℝ} {b : GaussianInt} {z : ℂ} (hz : z ∈ cylinder α b) :
    (gaussMap α z + (b : ℂ))⁻¹ = z := by
  have hz0 : z ≠ 0 := (mem_puncturedSquare_iff.mp hz.1).2
  rw [gaussMap_of_ne_zero α hz0, hz.2, sub_add_cancel, inv_inv]

/-- On $U_\alpha \setminus \{-b\}$, $T_\alpha$ recovers $w$ from $(w + b)^{-1}$. -/
theorem gaussMap_inv_add_eq {α : ℝ × ℝ} {b : GaussianInt} {w : ℂ} (hw : w ∈ square α)
    (hwb : w + (b : ℂ) ≠ 0) : gaussMap α (w + (b : ℂ))⁻¹ = w := by
  have hzi : (w + (b : ℂ))⁻¹ ≠ 0 := inv_ne_zero hwb
  have hround : round α ((w + (b : ℂ))⁻¹)⁻¹ = b :=
    sub_mem_square_iff_round_eq.mp (by rw [inv_inv, add_sub_cancel_right]; exact hw)
  rw [gaussMap_of_ne_zero α hzi, hround, inv_inv, add_sub_cancel_right]

/-- The translation-inversion map $w \mapsto (w + b)^{-1}$ is a two-sided inverse to
`gaussMap α` between `cylinder α b` and its image. -/
theorem invOn_gaussMap_cylinder (α : ℝ × ℝ) (b : GaussianInt) :
    Set.InvOn (fun w : ℂ ↦ (w + (b : ℂ))⁻¹) (gaussMap α) (cylinder α b)
      {w ∈ square α | w + (b : ℂ) ≠ 0 ∧ (w + (b : ℂ))⁻¹ ∈ puncturedSquare α} :=
  ⟨fun _ hz ↦ inv_add_gaussMap_eq hz, fun _ hw ↦ gaussMap_inv_add_eq hw.1 hw.2.1⟩

/-- `gaussMap α` maps `cylinder α b` bijectively onto
`{w ∈ square α | w + (b : ℂ) ≠ 0 ∧ (w + (b : ℂ))⁻¹ ∈ puncturedSquare α}`, with explicit inverse
`w ↦ (w + (b : ℂ))⁻¹`. -/
theorem bijOn_gaussMap_cylinder (α : ℝ × ℝ) (b : GaussianInt) :
    Set.BijOn (gaussMap α) (cylinder α b)
      {w ∈ square α | w + (b : ℂ) ≠ 0 ∧ (w + (b : ℂ))⁻¹ ∈ puncturedSquare α} := by
  refine (invOn_gaussMap_cylinder α b).bijOn (fun z hz ↦ ?_) (fun w hw ↦ ?_)
  · have hmem : gaussMap α z ∈ gaussMap α '' (cylinder α b ∩ Set.univ) :=
      ⟨z, ⟨hz, Set.mem_univ z⟩, rfl⟩
    rw [image_gaussMap_cylinder_inter] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2.2⟩
  · refine ⟨hw.2.2, sub_mem_square_iff_round_eq.mp ?_⟩
    rw [inv_inv, add_sub_cancel_right]
    exact hw.1

/-- Image characterization of a single cylinder `[b]_\alpha` under `gaussMap α`. -/
theorem image_gaussMap_cylinder (α : ℝ × ℝ) (b : GaussianInt) :
    gaussMap α '' cylinder α b =
      {w ∈ square α | w + (b : ℂ) ≠ 0 ∧ (w + (b : ℂ))⁻¹ ∈ puncturedSquare α} :=
  (bijOn_gaussMap_cylinder α b).image_eq

/-! ### Preservation of planar Lebesgue null sets -/

private lemma volume_image_add_eq_zero {S : Set ℂ} (hS : MeasureTheory.volume S = 0)
    (c : ℂ) : MeasureTheory.volume ((fun u : ℂ ↦ u + c) '' S) = 0 := by
  have heq : (fun u : ℂ ↦ u + c) '' S = (fun w : ℂ ↦ w + (-c)) ⁻¹' S := by
    ext w
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ by rwa [← huw, add_neg_cancel_right],
      fun hw ↦ ⟨w + -c, hw, neg_add_cancel_right w c⟩⟩
  rw [heq, measure_preimage_add_right]
  exact hS

/-- Complex inversion $z \mapsto z^{-1}$ preserves planar Lebesgue null sets on
$\mathbb{C} \setminus \{0\}$. -/
theorem volume_image_inv_eq_zero {N : Set ℂ} (hN : MeasureTheory.volume N = 0) :
    MeasureTheory.volume ((fun z : ℂ ↦ z⁻¹) '' (N \ {0})) = 0 := by
  have hN0 : MeasureTheory.volume (N \ {0}) = 0 := measure_mono_null Set.sdiff_subset hN
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hN0
  intro z hz
  exact ((differentiableAt_inv_iff (𝕜 := ℂ)).mpr hz.2).restrictScalars ℝ |>.differentiableWithinAt

/-- For every $\alpha \in \mathbb{R}^2$, `gaussMap α` maps Lebesgue null sets to Lebesgue null
sets. -/
theorem volume_image_gaussMap_eq_zero (α : ℝ × ℝ) {N : Set ℂ}
    (hN : MeasureTheory.volume N = 0) : MeasureTheory.volume (gaussMap α '' N) = 0 := by
  have hsub : gaussMap α '' N ⊆
      ({0} : Set ℂ) ∪
        ⋃ b : GaussianInt, (fun u : ℂ ↦ u + -(b : ℂ)) '' ((fun z : ℂ ↦ z⁻¹) '' (N \ {0})) := by
    rintro _ ⟨z, hzN, rfl⟩
    by_cases hz0 : z = 0
    · subst hz0; exact Or.inl (by simp)
    · refine Or.inr (Set.mem_iUnion.mpr ⟨round α z⁻¹, z⁻¹, ⟨z, ⟨hzN, hz0⟩, rfl⟩, ?_⟩)
      rw [gaussMap_of_ne_zero α hz0, sub_eq_add_neg]
  exact measure_mono_null hsub
    (measure_union_null (measure_singleton 0)
      (measure_iUnion_null fun b ↦ volume_image_add_eq_zero (volume_image_inv_eq_zero hN) _))

/-- For every $\alpha \in \mathbb{R}^2$, preimages of Lebesgue null sets under `gaussMap α` have
Lebesgue measure zero. -/
theorem volume_preimage_gaussMap_eq_zero (α : ℝ × ℝ) {N : Set ℂ}
    (hN : MeasureTheory.volume N = 0) : MeasureTheory.volume (gaussMap α ⁻¹' N) = 0 := by
  have hsub : gaussMap α ⁻¹' N ⊆
      ({0} : Set ℂ) ∪
        ⋃ b : GaussianInt, (fun w : ℂ ↦ w⁻¹) '' (((fun u : ℂ ↦ u + (b : ℂ)) '' N) \ {0}) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; exact Or.inl (Set.mem_singleton 0)
    · refine Or.inr (Set.mem_iUnion.mpr ⟨round α z⁻¹, z⁻¹, ⟨⟨gaussMap α z, hz, ?_⟩, ?_⟩, ?_⟩)
      · dsimp
        rw [gaussMap_of_ne_zero α hz0, sub_add_cancel]
      · exact inv_ne_zero hz0
      · exact inv_inv z
  exact measure_mono_null hsub
    (measure_union_null (measure_singleton 0)
      (measure_iUnion_null fun b ↦ volume_image_inv_eq_zero (volume_image_add_eq_zero hN _)))

/-- Every iterate `(gaussMap α)^[n]` preserves planar Lebesgue null sets. -/
theorem volume_iterate_image_gaussMap_eq_zero (α : ℝ × ℝ) {N : Set ℂ}
    (hN : MeasureTheory.volume N = 0) (n : ℕ) :
    MeasureTheory.volume ((gaussMap α)^[n] '' N) = 0 := by
  induction n with
  | zero => simpa using hN
  | succ n ih =>
    rw [Function.iterate_succ', Set.image_comp]
    exact volume_image_gaussMap_eq_zero α ih

/-! ### Topological boundary pushforward inclusion -/

/-- For every $\alpha \in \mathbb{R}^2$, $b \in \mathbb{Z}[i]$, and $X \subseteq \mathbb{C}$,
the topological boundary of $T_\alpha([b]_\alpha \cap X)$ lies in
$\partial U_\alpha \cup T_\alpha((\partial X \cup \partial U_\alpha) \setminus \{0\})$. -/
theorem frontier_image_gaussMap_cylinder_inter_subset (α : ℝ × ℝ) (b : GaussianInt)
    (X : Set ℂ) :
    frontier (gaussMap α '' (cylinder α b ∩ X)) ⊆
      frontier (square α) ∪ gaussMap α '' ((frontier X ∪ frontier (square α)) \ {0}) := by
  -- Step 1: Boundedness of `square α` yields a uniform positive lower bound on `‖w + b‖` over
  -- `A := gaussMap α '' (cylinder α b ∩ X)`, extending to `closure A`.
  let A : Set ℂ := gaussMap α '' (cylinder α b ∩ X)
  have hA_eq : A =
      {w ∈ square α | w + (b : ℂ) ≠ 0 ∧ (w + (b : ℂ))⁻¹ ∈ X ∩ puncturedSquare α} :=
    image_gaussMap_cylinder_inter α b X
  have hA_sub : A ⊆ square α := by rw [hA_eq]; exact fun _ hw ↦ hw.1
  have hcl_sub : closure A ⊆ closure (square α) := closure_mono hA_sub
  obtain ⟨R, hR⟩ := (isBounded_square α).subset_closedBall (0 : ℂ)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hA_lb : A ⊆ {w : ℂ | 1 / M ≤ ‖w + (b : ℂ)‖} := by
    intro w hwA
    rw [hA_eq] at hwA
    have hw_sq : (w + (b : ℂ))⁻¹ ∈ square α :=
      puncturedSquare_subset_square α hwA.2.2.2
    have hnorm_inv : ‖(w + (b : ℂ))⁻¹‖ ≤ M := by
      have hball := hR hw_sq
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      exact hball.trans (le_max_left R 1)
    have hwb_pos : 0 < ‖w + (b : ℂ)‖ := norm_pos_iff.mpr hwA.2.1
    rw [norm_inv] at hnorm_inv
    rw [Set.mem_ofPred_eq, one_div]
    exact (inv_le_comm₀ hM_pos hwb_pos).mpr hnorm_inv
  have hlb_closed : IsClosed {w : ℂ | 1 / M ≤ ‖w + (b : ℂ)‖} :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_id.add continuous_const))
  have hcl_lb : closure A ⊆ {w : ℂ | 1 / M ≤ ‖w + (b : ℂ)‖} :=
    closure_minimal hA_lb hlb_closed
  -- Step 2: Any boundary point `w ∈ frontier A \ frontier (square α)` lies in
  -- `interior (square α)` with `w + b ≠ 0`, and `z := (w + b)⁻¹ ∈ closure X ∩ closure (square α)`.
  intro w hw_front
  have hw_cl : w ∈ closure A := hw_front.1
  have hw_not_int : w ∉ interior A := hw_front.2
  by_cases hw_fsq : w ∈ frontier (square α)
  · exact Or.inl hw_fsq
  · right
    have hw_int_sq : w ∈ interior (square α) :=
      by_contra fun hw_not ↦ hw_fsq ⟨hcl_sub hw_cl, hw_not⟩
    have hw_sq : w ∈ square α := interior_subset hw_int_sq
    have hwb0 : w + (b : ℂ) ≠ 0 := by
      have hle : 1 / M ≤ ‖w + (b : ℂ)‖ := hcl_lb hw_cl
      have hpos : 0 < ‖w + (b : ℂ)‖ := lt_of_lt_of_le (one_div_pos.mpr hM_pos) hle
      exact norm_pos_iff.mp hpos
    let φ : ℂ → ℂ := fun u ↦ (u + (b : ℂ))⁻¹
    let z : ℂ := φ w
    have hz0 : z ≠ 0 := inv_ne_zero hwb0
    have hφ_cont : ContinuousAt φ w :=
      ContinuousAt.inv₀ (continuousAt_id.add continuousAt_const) hwb0
    have hφ_image : φ '' A ⊆ X ∩ square α := by
      rintro _ ⟨u, huA, rfl⟩
      rw [hA_eq] at huA
      exact ⟨huA.2.2.1, puncturedSquare_subset_square α huA.2.2.2⟩
    have hz_cl_im : z ∈ closure (φ '' A) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      have hpre : φ ⁻¹' U ∈ 𝓝 w := hφ_cont.preimage_mem_nhds hU
      rcases mem_closure_iff_nhds.mp hw_cl (φ ⁻¹' U) hpre with ⟨u, huU, huA⟩
      exact ⟨φ u, huU, u, huA, rfl⟩
    have hz_cl_inter : z ∈ closure X ∩ closure (square α) :=
      closure_inter_subset_inter_closure X (square α) (closure_mono hφ_image hz_cl_im)
    -- Step 3: Continuity of `φ` at `w` rules out `z ∈ interior X ∩ interior (square α)`, so
    -- `z ∈ (frontier X ∪ frontier (square α)) \ {0}` and `gaussMap α z = w`.
    have hz_not_int : z ∉ interior X ∩ interior (square α) := by
      intro hz_int
      let V : Set ℂ := (interior X ∩ interior (square α)) \ {0}
      have hV_open : IsOpen V :=
        (isOpen_interior.inter isOpen_interior).sdiff isClosed_singleton
      have hV_nhd : V ∈ 𝓝 z := hV_open.mem_nhds ⟨hz_int, hz0⟩
      have hpre_nhd : φ ⁻¹' V ∈ 𝓝 w := hφ_cont.preimage_mem_nhds hV_nhd
      have hU_nhd : interior (square α) ∩ {u : ℂ | u + (b : ℂ) ≠ 0} ∈ 𝓝 w :=
        (isOpen_interior.inter (isOpen_ne.preimage (continuous_id.add continuous_const))).mem_nhds
          ⟨hw_int_sq, hwb0⟩
      rcases mem_nhds_iff.mp (Filter.inter_mem hU_nhd hpre_nhd) with
        ⟨W, hW_sub, hW_open, hwW⟩
      have hW_sub_A : W ⊆ A := by
        intro u huW
        obtain ⟨⟨hu_int, hub0⟩, huV⟩ := hW_sub huW
        rw [hA_eq]
        exact ⟨interior_subset hu_int, hub0, interior_subset huV.1.1,
          interior_subset huV.1.2, huV.2⟩
      exact hw_not_int (interior_maximal hW_sub_A hW_open hwW)
    have hz_front : z ∈ (frontier X ∪ frontier (square α)) \ {0} := by
      refine ⟨?_, hz0⟩
      by_cases hzX : z ∈ interior X
      · right
        exact ⟨hz_cl_inter.2, fun hzsq ↦ hz_not_int ⟨hzX, hzsq⟩⟩
      · left
        exact ⟨hz_cl_inter.1, hzX⟩
    refine ⟨z, hz_front, ?_⟩
    exact gaussMap_inv_add_eq hw_sq hwb0

/-! ### Boundary forward orbit and generalized-circle partition criterion -/

/-- The forward orbit $S = \bigcup_{j=0}^\infty T_\alpha^j(\partial U_\alpha)$ of the
boundary of the fundamental square. -/
@[expose] noncomputable def orbitFrontier (α : ℝ × ℝ) : Set ℂ :=
  ⋃ j : ℕ, (gaussMap α)^[j] '' frontier (square α)

theorem orbitFrontier_def (α : ℝ × ℝ) :
    orbitFrontier α = ⋃ j : ℕ, (gaussMap α)^[j] '' frontier (square α) := rfl

theorem mem_orbitFrontier_iff {α : ℝ × ℝ} {z : ℂ} :
    z ∈ orbitFrontier α ↔ ∃ j : ℕ, ∃ w ∈ frontier (square α), (gaussMap α)^[j] w = z := by
  simp [orbitFrontier_def]

/-- The initial boundary $\partial U_\alpha$ is contained in `orbitFrontier α`. -/
theorem frontier_square_subset_orbitFrontier (α : ℝ × ℝ) :
    frontier (square α) ⊆ orbitFrontier α := fun z hz ↦
  mem_orbitFrontier_iff.mpr ⟨0, z, hz, rfl⟩

/-- `orbitFrontier α` is forward invariant under `gaussMap α`. -/
theorem image_gaussMap_orbitFrontier_subset (α : ℝ × ℝ) :
    gaussMap α '' orbitFrontier α ⊆ orbitFrontier α := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨j, w, hw, rfl⟩ := mem_orbitFrontier_iff.mp hz
  exact mem_orbitFrontier_iff.mpr ⟨j + 1, w, hw, Function.iterate_succ_apply' (gaussMap α) j w⟩

/-- A finite collection `Ps` of Borel subsets of $U_\alpha$ is a *partition of
$U_\alpha$ up to null sets* if its members are pairwise disjoint and their union covers $U_\alpha$
up to Lebesgue measure zero. -/
@[expose] def IsPartitionUpToNull (α : ℝ × ℝ) (Ps : Finset (Set ℂ)) : Prop :=
  (∀ P ∈ Ps, MeasurableSet P ∧ P ⊆ square α) ∧
    (Ps : Set (Set ℂ)).PairwiseDisjoint id ∧
    MeasureTheory.volume (square α \ ⋃ P ∈ Ps, P) = 0

theorem isPartitionUpToNull_def (α : ℝ × ℝ) (Ps : Finset (Set ℂ)) :
    IsPartitionUpToNull α Ps =
      ((∀ P ∈ Ps, MeasurableSet P ∧ P ⊆ square α) ∧
        (Ps : Set (Set ℂ)).PairwiseDisjoint id ∧
        MeasureTheory.volume (square α \ ⋃ P ∈ Ps, P) = 0) := rfl

@[simp, grind =] theorem isPartitionUpToNull_iff {α : ℝ × ℝ} {Ps : Finset (Set ℂ)} :
    IsPartitionUpToNull α Ps ↔
      (∀ P ∈ Ps, MeasurableSet P ∧ P ⊆ square α) ∧
        (Ps : Set (Set ℂ)).PairwiseDisjoint id ∧
        MeasureTheory.volume (square α \ ⋃ P ∈ Ps, P) = 0 := Iff.rfl

/-- A finite partition `Ps` of $U_\alpha$ up to null sets is a *finite partition for
$T_\alpha$* if every image $T_\alpha([b]_\alpha \cap P)$ agrees up to a Lebesgue null set with a
union of elements of `Ps`. -/
@[expose] def IsFinitePartition (α : ℝ × ℝ) (Ps : Finset (Set ℂ)) : Prop :=
  IsPartitionUpToNull α Ps ∧
    ∀ (b : GaussianInt), ∀ P ∈ Ps, ∃ Qs ⊆ Ps,
      MeasureTheory.volume (symmDiff (gaussMap α '' (cylinder α b ∩ P)) (⋃ Q ∈ Qs, Q)) = 0

theorem isFinitePartition_def (α : ℝ × ℝ) (Ps : Finset (Set ℂ)) :
    IsFinitePartition α Ps =
      (IsPartitionUpToNull α Ps ∧
        ∀ (b : GaussianInt), ∀ P ∈ Ps, ∃ Qs ⊆ Ps,
          MeasureTheory.volume (symmDiff (gaussMap α '' (cylinder α b ∩ P)) (⋃ Q ∈ Qs, Q)) = 0) :=
  rfl

@[simp, grind =] theorem isFinitePartition_iff {α : ℝ × ℝ} {Ps : Finset (Set ℂ)} :
    IsFinitePartition α Ps ↔
      IsPartitionUpToNull α Ps ∧
        ∀ (b : GaussianInt), ∀ P ∈ Ps, ∃ Qs ⊆ Ps,
          MeasureTheory.volume (symmDiff (gaussMap α '' (cylinder α b ∩ P)) (⋃ Q ∈ Qs, Q)) = 0 :=
  Iff.rfl

/-- `IsFinitePartition` holds if and only if the stability condition holds for all digits
$b \in \mathbb{Z}[i]$ whose one-step cylinder $[b]_\alpha$ is nonempty. -/
theorem isFinitePartition_iff_nonempty_cylinder {α : ℝ × ℝ} {Ps : Finset (Set ℂ)} :
    IsFinitePartition α Ps ↔
      IsPartitionUpToNull α Ps ∧
        ∀ (b : GaussianInt), (cylinder α b).Nonempty → ∀ P ∈ Ps,
          ∃ Qs ⊆ Ps, MeasureTheory.volume
            (symmDiff (gaussMap α '' (cylinder α b ∩ P)) (⋃ Q ∈ Qs, Q)) = 0 := by
  rw [isFinitePartition_iff]
  constructor
  · rintro ⟨hpart, hstab⟩
    exact ⟨hpart, fun b _ P hP ↦ hstab b P hP⟩
  · rintro ⟨hpart, hstab⟩
    refine ⟨hpart, fun b P hP ↦ ?_⟩
    by_cases hne : (cylinder α b).Nonempty
    · exact hstab b hne P hP
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.empty_inter, Set.image_empty]
      refine ⟨∅, Finset.empty_subset Ps, ?_⟩
      simp

private lemma isPreconnected_subset_or_disjoint {C X : Set ℂ} (hC : IsPreconnected C)
    (hdisj : Disjoint C (frontier X)) : C ⊆ X ∨ Disjoint C X := by
  by_cases hne : (C ∩ X).Nonempty
  · left
    rcases hne with ⟨x, hxC, hxX⟩
    have hx_int : x ∈ interior X :=
      by_contra fun hx_not ↦ hdisj.le_bot ⟨hxC, subset_closure hxX, hx_not⟩
    have hcov : C ⊆ interior X ∪ (closure X)ᶜ := fun y hyC ↦ by
      by_cases hy_int : y ∈ interior X
      · exact Or.inl hy_int
      · right
        intro hy_cl
        exact hdisj.le_bot ⟨hyC, hy_cl, hy_int⟩
    have hC_int : C ⊆ interior X := by
      intro y hyC
      rcases hcov hyC with hy_i | hy_c
      · exact hy_i
      · exfalso
        rcases hC (interior X) (closure X)ᶜ isOpen_interior isClosed_closure.isOpen_compl hcov
          ⟨x, hxC, hx_int⟩ ⟨y, hyC, hy_c⟩ with ⟨z, _, hz_int, hz_compl⟩
        exact hz_compl (subset_closure (interior_subset hz_int))
    exact hC_int.trans interior_subset
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

private lemma symmDiff_image_inter_subset (f : ℂ → ℂ) (K P X : Set ℂ) :
    symmDiff (f '' (K ∩ P)) (f '' (K ∩ X)) ⊆ f '' symmDiff P X := by
  rintro y (⟨⟨x, ⟨hxK, hxP⟩, rfl⟩, hyX⟩ | ⟨⟨x, ⟨hxK, hxX⟩, rfl⟩, hyP⟩)
  · exact ⟨x, Or.inl ⟨hxP, fun hxX ↦ hyX ⟨x, ⟨hxK, hxX⟩, rfl⟩⟩, rfl⟩
  · exact ⟨x, Or.inr ⟨hxX, fun hxP ↦ hyP ⟨x, ⟨hxK, hxP⟩, rfl⟩⟩, rfl⟩

private noncomputable def orbitAlg (α : ℝ × ℝ) (Cs : Finset (Set ℂ)) :
    Finset (Finset (Set ℂ)) := by
  classical
  exact Cs.powerset.filter
    (fun B ↦ ∃ X ⊆ square α, frontier X ⊆ orbitFrontier α ∧ Cs.filter (· ⊆ X) = B)

private noncomputable def orbitAtom (α : ℝ × ℝ) (Cs : Finset (Set ℂ)) (C : Set ℂ) :
    Finset (Set ℂ) := by
  classical
  exact Cs.filter (fun C' ↦ ∀ B ∈ orbitAlg α Cs, C ∈ B → C' ∈ B)

private lemma compFilter_rep {α : ℝ × ℝ} {E : Set ℂ} (hsub : orbitFrontier α ⊆ E)
    {Cs : Finset (Set ℂ)} (hC_pre : ∀ C ∈ Cs, IsPreconnected C)
    (hC_subV : ∀ C ∈ Cs, C ⊆ interior (square α) \ E)
    (hV_cov : ⋃ C ∈ Cs, C = interior (square α) \ E)
    (hUV_vol : MeasureTheory.volume (square α \ (interior (square α) \ E)) = 0)
    {X : Set ℂ} [DecidablePred (· ⊆ X)] (hX_sub : X ⊆ square α)
    (hX_front : frontier X ⊆ orbitFrontier α) :
    X ∩ (interior (square α) \ E) = ⋃ C ∈ Cs.filter (· ⊆ X), C ∧
      MeasureTheory.volume (symmDiff X (⋃ C ∈ Cs.filter (· ⊆ X), C)) = 0 := by
  classical
  let V := interior (square α) \ E
  have hX_E : frontier X ⊆ E := hX_front.trans hsub
  have hXV : X ∩ V = ⋃ C ∈ Cs.filter (· ⊆ X), C := by
    ext z
    constructor
    · rintro ⟨hzX, hzV⟩
      have hz_cov : z ∈ ⋃ C ∈ Cs, C := hV_cov.symm ▸ hzV
      obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz_cov
      have hdisj_f : Disjoint C (frontier X) :=
        Disjoint.mono_left (hC_subV C hC) (disjoint_sdiff_self_left.mono_right hX_E)
      have hCX : C ⊆ X := by
        rcases isPreconnected_subset_or_disjoint (hC_pre C hC) hdisj_f with hsubC | hdisjC
        · exact hsubC
        · exact absurd hzX (hdisjC.notMem_of_mem_left hzC)
      exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hCX⟩, hzC⟩
    · intro hz
      obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz
      rw [Finset.mem_filter] at hC
      exact ⟨hC.2 hzC, hC_subV C hC.1 hzC⟩
  have hsymm_sub : symmDiff X (⋃ C ∈ Cs.filter (· ⊆ X), C) ⊆ square α \ V := by
    rw [← hXV]
    rintro z (⟨hzX, hzXV⟩ | ⟨⟨hzX, _⟩, hnotX⟩)
    · exact ⟨hX_sub hzX, fun hzV ↦ hzXV ⟨hzX, hzV⟩⟩
    · exact absurd hzX hnotX
  exact ⟨hXV, measure_mono_null hsymm_sub hUV_vol⟩

private lemma mem_orbitAlg_self {α : ℝ × ℝ} {Cs : Finset (Set ℂ)}
    (hC_sq : ∀ C ∈ Cs, C ⊆ square α) : Cs ∈ orbitAlg α Cs := by
  classical
  rw [orbitAlg, Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr Subset.rfl, square α, Subset.rfl,
    frontier_square_subset_orbitFrontier α, ?_⟩
  ext C
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.1, fun hC ↦ ⟨hC, hC_sq C hC⟩⟩

private lemma orbitAlg_inter {α : ℝ × ℝ} {Cs B₁ B₂ : Finset (Set ℂ)}
    (hB₁ : B₁ ∈ orbitAlg α Cs) (hB₂ : B₂ ∈ orbitAlg α Cs) :
    B₁ ∩ B₂ ∈ orbitAlg α Cs := by
  classical
  rw [orbitAlg, Finset.mem_filter] at hB₁ hB₂ ⊢
  obtain ⟨_, X₁, hX₁_sub, hX₁_f, rfl⟩ := hB₁
  obtain ⟨_, X₂, hX₂_sub, hX₂_f, rfl⟩ := hB₂
  refine ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.filter_subset _ _)),
    X₁ ∩ X₂, Set.inter_subset_left.trans hX₁_sub,
    (frontier_inter_subset X₁ X₂).trans
      (Set.union_subset (Set.inter_subset_left.trans hX₁_f)
        (Set.inter_subset_right.trans hX₂_f)), ?_⟩
  ext C
  simp only [Finset.mem_inter, Finset.mem_filter, Set.subset_inter_iff]
  tauto

private lemma orbitAlg_sdiff {α : ℝ × ℝ} {E : Set ℂ} (hsub : orbitFrontier α ⊆ E)
    {Cs B : Finset (Set ℂ)} (hC_ne : ∀ C ∈ Cs, C.Nonempty)
    (hC_pre : ∀ C ∈ Cs, IsPreconnected C) (hC_subV : ∀ C ∈ Cs, C ⊆ interior (square α) \ E)
    (hB : B ∈ orbitAlg α Cs) : Cs \ B ∈ orbitAlg α Cs := by
  classical
  rw [orbitAlg, Finset.mem_filter] at hB ⊢
  obtain ⟨_, X, _, hX_f, rfl⟩ := hB
  have hX_E : frontier X ⊆ E := hX_f.trans hsub
  refine ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, square α \ X, Set.sdiff_subset,
    (frontier_inter_subset (square α) Xᶜ).trans
      (Set.union_subset
        (Set.inter_subset_left.trans (frontier_square_subset_orbitFrontier α))
        ((Set.inter_subset_right.trans (frontier_compl X).le).trans hX_f)), ?_⟩
  ext C
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨hC, hC_sub⟩
    refine ⟨hC, fun ⟨_, hCX⟩ ↦ ?_⟩
    obtain ⟨z, hzC⟩ := hC_ne C hC
    exact (hC_sub hzC).2 (hCX hzC)
  · rintro ⟨hC, hnot⟩
    refine ⟨hC, ?_⟩
    have hCV : C ⊆ interior (square α) \ E := hC_subV C hC
    have hC_sq : C ⊆ square α := hCV.trans (Set.sdiff_subset.trans interior_subset)
    have hdisj_f : Disjoint C (frontier X) :=
      Disjoint.mono_left hCV (disjoint_sdiff_self_left.mono_right hX_E)
    rcases isPreconnected_subset_or_disjoint (hC_pre C hC) hdisj_f with hCX | hdisjX
    · exact absurd ⟨hC, hCX⟩ hnot
    · exact fun z hzC ↦ ⟨hC_sq hzC, hdisjX.notMem_of_mem_left hzC⟩

private lemma orbitAtom_mem_orbitAlg {α : ℝ × ℝ} {Cs : Finset (Set ℂ)}
    (hC_sq : ∀ C ∈ Cs, C ⊆ square α) (C : Set ℂ) :
    orbitAtom α Cs C ∈ orbitAlg α Cs := by
  classical
  let T : Finset (Finset (Set ℂ)) := (orbitAlg α Cs).filter (fun B ↦ C ∈ B)
  have : Std.Associative (α := Finset (Set ℂ)) (· ∩ ·) := ⟨Finset.inter_assoc⟩
  have : Std.Commutative (α := Finset (Set ℂ)) (· ∩ ·) := ⟨Finset.inter_comm⟩
  have hfold_in_B : ∀ S : Finset (Finset (Set ℂ)),
      S ⊆ orbitAlg α Cs → S.fold (· ∩ ·) Cs id ∈ orbitAlg α Cs := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa using mem_orbitAlg_self hC_sq
    | @insert B S' hBS' ih =>
      rw [Finset.fold_insert hBS']
      exact orbitAlg_inter (hS (Finset.mem_insert_self B S'))
        (ih (fun B' hB' ↦ hS (Finset.mem_insert_of_mem hB')))
  have hmem_fold : ∀ (S : Finset (Finset (Set ℂ))) (C' : Set ℂ),
      C' ∈ S.fold (· ∩ ·) Cs id ↔ C' ∈ Cs ∧ ∀ B ∈ S, C' ∈ B := by
    intro S C'
    induction S using Finset.induction_on with
    | empty => simp
    | @insert B S' hBS' ih =>
      rw [Finset.fold_insert hBS', Finset.mem_inter, ih, id_eq]
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
  have heq_atom : orbitAtom α Cs C = T.fold (· ∩ ·) Cs id := by
    ext C'
    rw [hmem_fold]
    simp only [orbitAtom, T, Finset.mem_filter]
    exact ⟨fun ⟨hC', h⟩ ↦ ⟨hC', fun B ⟨hB, hCB⟩ ↦ h B hB hCB⟩,
      fun ⟨hC', h⟩ ↦ ⟨hC', fun B hB hCB ↦ h B ⟨hB, hCB⟩⟩⟩
  rw [heq_atom]
  exact hfold_in_B T (Finset.filter_subset _ _)

private lemma orbitAtom_eq_of_mem {α : ℝ × ℝ} {E : Set ℂ} (hsub : orbitFrontier α ⊆ E)
    {Cs : Finset (Set ℂ)} (hC_ne : ∀ C ∈ Cs, C.Nonempty)
    (hC_pre : ∀ C ∈ Cs, IsPreconnected C) (hC_subV : ∀ C ∈ Cs, C ⊆ interior (square α) \ E)
    {C₁ C₂ C₀ : Set ℂ} (hC₁ : C₁ ∈ Cs) (hC₂ : C₂ ∈ Cs)
    (h01 : C₀ ∈ orbitAtom α Cs C₁) (h02 : C₀ ∈ orbitAtom α Cs C₂) :
    orbitAtom α Cs C₁ = orbitAtom α Cs C₂ := by
  classical
  have hiff : ∀ {C : Set ℂ}, C ∈ Cs → C₀ ∈ orbitAtom α Cs C →
      ∀ B ∈ orbitAlg α Cs, C ∈ B ↔ C₀ ∈ B := by
    intro C hC h0C B hB
    refine ⟨fun hCB ↦ (Finset.mem_filter.mp h0C).2 B hB hCB, fun h0B ↦ ?_⟩
    by_contra hC_not
    have hC_sdiff : C ∈ Cs \ B := Finset.mem_sdiff.mpr ⟨hC, hC_not⟩
    have h0_sdiff : C₀ ∈ Cs \ B :=
      (Finset.mem_filter.mp h0C).2 (Cs \ B)
        (orbitAlg_sdiff hsub hC_ne hC_pre hC_subV hB) hC_sdiff
    exact (Finset.mem_sdiff.mp h0_sdiff).2 h0B
  have hiff1 := hiff hC₁ h01
  have hiff2 := hiff hC₂ h02
  ext C'
  simp only [orbitAtom, Finset.mem_filter]
  exact ⟨fun ⟨hC', h1⟩ ↦ ⟨hC', fun B hB h2 ↦ h1 B hB ((hiff1 B hB).mpr ((hiff2 B hB).mp h2))⟩,
    fun ⟨hC', h2⟩ ↦ ⟨hC', fun B hB h1 ↦ h2 B hB ((hiff2 B hB).mpr ((hiff1 B hB).mp h1))⟩⟩

private lemma orbitAlg_biUnion_atom_eq {α : ℝ × ℝ} {Cs B : Finset (Set ℂ)}
    [DecidableEq (Finset (Set ℂ))] [DecidablePred (· ⊆ B)] (hB : B ∈ orbitAlg α Cs) :
    ⋃ A ∈ (Cs.image (orbitAtom α Cs)).filter (· ⊆ B), ⋃ C ∈ A, C = ⋃ C ∈ B, C := by
  classical
  have hB_sub_C : B ⊆ Cs := by
    rw [orbitAlg, Finset.mem_filter] at hB
    exact Finset.mem_powerset.mp hB.1
  ext z
  constructor
  · intro hz
    obtain ⟨A, hA, hzA⟩ := Set.mem_iUnion₂.mp hz
    rw [Finset.mem_filter] at hA
    obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hzA
    exact Set.mem_iUnion₂.mpr ⟨C, hA.2 hC, hzC⟩
  · intro hz
    obtain ⟨C, hCB, hzC⟩ := Set.mem_iUnion₂.mp hz
    have hCC : C ∈ Cs := hB_sub_C hCB
    have hatom_sub_B : orbitAtom α Cs C ⊆ B :=
      fun C' hC' ↦ (Finset.mem_filter.mp hC').2 B hB hCB
    have hC_mem_atom : C ∈ orbitAtom α Cs C :=
      Finset.mem_filter.mpr ⟨hCC, fun _ _ hCB' ↦ hCB'⟩
    exact Set.mem_iUnion₂.mpr ⟨orbitAtom α Cs C,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hCC, hatom_sub_B⟩,
      Set.mem_iUnion₂.mpr ⟨C, hC_mem_atom, hzC⟩⟩

/-- **Generalized-Circle Boundary Finiteness Criterion**: if the boundary forward orbit
`orbitFrontier α` is covered by a finite collection `ℱ` of generalized circles in `ℂ`, then
`gaussMap α` admits a finite partition `Ps` whose atoms are nonempty open subsets of
`interior (square α) \ ⋃ G ∈ ℱ, G`. -/
theorem exists_isFinitePartition_of_orbit_frontier_subset {α : ℝ × ℝ}
    {ℱ : Finset (Set ℂ)} (hℱ : ∀ G ∈ ℱ, Complex.IsGeneralizedCircle G)
    (hsub : orbitFrontier α ⊆ ⋃ G ∈ ℱ, G) :
    ∃ Ps : Finset (Set ℂ), IsFinitePartition α Ps ∧
      ∀ P ∈ Ps, P.Nonempty ∧ IsOpen P ∧ P ⊆ interior (square α) \ ⋃ G ∈ ℱ, G := by
  classical
  -- Step 1: Remove the generalized-circle union `E` from `U := interior (square α)`.
  let U : Set ℂ := interior (square α)
  let E : Set ℂ := ⋃ G ∈ ℱ, G
  let V : Set ℂ := U \ E
  have hU_open : IsOpen U := isOpen_interior_square α
  have hU_bdd : Bornology.IsBounded U := (isBounded_square α).subset interior_subset
  have hfront_U : frontier U ⊆ E := by
    rw [show frontier U = frontier (square α) from frontier_interior_square α]
    exact (frontier_square_subset_orbitFrontier α).trans hsub
  have hV_open : IsOpen V :=
    hU_open.sdiff (ℱ.finite_toSet.isClosed_biUnion fun G hG ↦ (hℱ G hG).isClosed)
  have hE_vol : MeasureTheory.volume E = 0 :=
    (measure_biUnion_null_iff ℱ.finite_toSet.countable).mpr fun G hG ↦ (hℱ G hG).volume_eq_zero
  have hUV_vol : MeasureTheory.volume (square α \ V) = 0 := by
    refine measure_mono_null (fun z ⟨hz_sq, hzV⟩ ↦ ?_)
      (measure_union_null (volume_frontier_square α) hE_vol)
    by_cases hz_int : z ∈ U
    · exact Or.inr (by_contra fun hzE ↦ hzV ⟨hz_int, hzE⟩)
    · exact Or.inl ⟨subset_closure hz_sq, hz_int⟩
  -- Step 2: Apply the planar generalized-circle arrangement theorem to obtain finitely many
  -- open connected components `Cs` of `V`.
  have hfin := Complex.finite_connectedComponentIn_diff_union_of_frontier_subset hU_bdd hU_open hℱ
    hfront_U
  let Cs : Finset (Set ℂ) := hfin.toFinset
  have hC_mem : ∀ C : Set ℂ, C ∈ Cs ↔ ∃ z ∈ V, C = connectedComponentIn V z := fun C ↦
    hfin.mem_toFinset
  have hC_ne : ∀ C ∈ Cs, C.Nonempty := fun C hC ↦
    let ⟨z, hzV, hCeq⟩ := (hC_mem C).mp hC; ⟨z, hCeq ▸ mem_connectedComponentIn hzV⟩
  have hC_open : ∀ C ∈ Cs, IsOpen C := by
    intro C hC
    obtain ⟨_, _, rfl⟩ := (hC_mem C).mp hC
    exact hV_open.connectedComponentIn
  have hC_pre : ∀ C ∈ Cs, IsPreconnected C := by
    intro C hC
    obtain ⟨_, _, rfl⟩ := (hC_mem C).mp hC
    exact isPreconnected_connectedComponentIn
  have hC_subV : ∀ C ∈ Cs, C ⊆ V := fun C hC ↦
    let ⟨z, _, hCeq⟩ := (hC_mem C).mp hC; hCeq ▸ connectedComponentIn_subset V z
  have hC_sq : ∀ C ∈ Cs, C ⊆ square α := fun C hC ↦
    (hC_subV C hC).trans (Set.sdiff_subset.trans interior_subset)
  have hC_disj : (Cs : Set (Set ℂ)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, id_eq, Set.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    obtain ⟨x, hx₁, hx₂⟩ := Set.ne_empty_iff_nonempty.mp hne_int
    obtain ⟨z₁, _, rfl⟩ := (hC_mem C₁).mp hC₁
    obtain ⟨z₂, _, rfl⟩ := (hC_mem C₂).mp hC₂
    exact hne ((connectedComponentIn_eq hx₁).trans (connectedComponentIn_eq hx₂).symm)
  have hV_cov : ⋃ C ∈ Cs, C = V := by
    ext z
    exact ⟨fun hz ↦ let ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz; hC_subV C hC hzC,
      fun hzV ↦ Set.mem_iUnion₂.mpr ⟨connectedComponentIn V z,
        (hC_mem _).mpr ⟨z, hzV, rfl⟩, mem_connectedComponentIn hzV⟩⟩
  -- Step 3: Form the atoms `Ks` of the Boolean subalgebra generated by sets `X` with
  -- `frontier X ⊆ orbitFrontier α`, and realize their component unions as `Ps`.
  let Ks : Finset (Finset (Set ℂ)) := Cs.image (orbitAtom α Cs)
  have hK_disj : ∀ {A₁ A₂ : Finset (Set ℂ)}, A₁ ∈ Ks → A₂ ∈ Ks → A₁ ≠ A₂ → Disjoint A₁ A₂ := by
    intro A₁ A₂ hA₁ hA₂ hne
    rw [Finset.disjoint_left]
    intro C₀ h01 h02
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hA₂
    exact hne (orbitAtom_eq_of_mem hsub hC_ne hC_pre hC_subV hC₁ hC₂ h01 h02)
  have hatom_mem : ∀ C ∈ Cs, C ∈ orbitAtom α Cs C := fun C hC ↦
    Finset.mem_filter.mpr ⟨hC, fun _ _ hCB ↦ hCB⟩
  have hatom_sub : ∀ C : Set ℂ, orbitAtom α Cs C ⊆ Cs := fun C ↦ Finset.filter_subset _ _
  let Ps : Finset (Set ℂ) := Ks.image (fun A ↦ ⋃ C ∈ A, C)
  -- Step 4: Verify that `Ps` is a finite partition of `U_α` for `gaussMap α` into nonempty
  -- open subsets of `V`.
  refine ⟨Ps, ⟨⟨fun P hP ↦ ?_, fun P₁ hP₁ P₂ hP₂ hne ↦ ?_, ?_⟩, fun b P hP ↦ ?_⟩, fun P hP ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨C₀, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨(isOpen_biUnion fun C hC ↦ hC_open C (hatom_sub C₀ hC)).measurableSet,
      Set.iUnion₂_subset fun C hC ↦ hC_sq C (hatom_sub C₀ hC)⟩
  · rw [Function.onFun, id_eq, Set.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    obtain ⟨z, hz₁, hz₂⟩ := Set.ne_empty_iff_nonempty.mp hne_int
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hP₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hP₂
    obtain ⟨C₁, hC₁, hzC₁⟩ := Set.mem_iUnion₂.mp hz₁
    obtain ⟨C₂, hC₂, hzC₂⟩ := Set.mem_iUnion₂.mp hz₂
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hA₂
    have hCeq : C₁ = C₂ := by_contra fun hCne ↦
      (hC_disj (hatom_sub x₁ hC₁) (hatom_sub x₂ hC₂) hCne).le_bot ⟨hzC₁, hzC₂⟩
    exact Finset.disjoint_left.mp (hK_disj hA₁ hA₂ fun heq ↦ hne (by rw [heq]))
      hC₁ (hCeq ▸ hC₂)
  · have hP_cov : ⋃ P ∈ Ps, P = V := by
      ext z
      constructor
      · intro hz
        obtain ⟨P, hP, hzP⟩ := Set.mem_iUnion₂.mp hz
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨C₀, _, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hzP
        exact hC_subV C (hatom_sub C₀ hC) hzC
      · intro hzV
        obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp (hV_cov.symm ▸ hzV)
        exact Set.mem_iUnion₂.mpr ⟨⋃ C' ∈ orbitAtom α Cs C, C',
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hC),
          Set.mem_iUnion₂.mpr ⟨C, hatom_mem C hC, hzC⟩⟩
    rw [hP_cov]
    exact hUV_vol
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, X, hX_sub, hX_f, hΦX⟩ :=
      Finset.mem_filter.mp (orbitAtom_mem_orbitAlg hC_sq C₀)
    have hPX_null : MeasureTheory.volume (symmDiff (⋃ C ∈ orbitAtom α Cs C₀, C) X) = 0 := by
      rw [← hΦX, symmDiff_comm]
      exact (compFilter_rep hsub hC_pre hC_subV hV_cov hUV_vol hX_sub hX_f).2
    let Y : Set ℂ := gaussMap α '' (cylinder α b ∩ X)
    have hPY_null : MeasureTheory.volume
        (symmDiff (gaussMap α '' (cylinder α b ∩ ⋃ C ∈ orbitAtom α Cs C₀, C)) Y) = 0 :=
      measure_mono_null (symmDiff_image_inter_subset (gaussMap α) (cylinder α b) _ X)
        (volume_image_gaussMap_eq_zero α hPX_null)
    have hY_sub : Y ⊆ square α := by
      rintro _ ⟨z, ⟨hz_cyl, _⟩, rfl⟩
      exact gaussMap_mem_square_of_ne_zero (mem_puncturedSquare_iff.mp hz_cyl.1).2
    have hY_front : frontier Y ⊆ orbitFrontier α :=
      (frontier_image_gaussMap_cylinder_inter_subset α b X).trans (Set.union_subset
        (frontier_square_subset_orbitFrontier α) ((Set.image_mono (Set.sdiff_subset.trans
          (Set.union_subset hX_f (frontier_square_subset_orbitFrontier α)))).trans
          (image_gaussMap_orbitFrontier_subset α)))
    have hΦY_in_B : Cs.filter (· ⊆ Y) ∈ orbitAlg α Cs :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Y, hY_sub, hY_front, rfl⟩
    let Qs : Finset (Set ℂ) :=
      (Ks.filter (· ⊆ Cs.filter (· ⊆ Y))).image (fun A' ↦ ⋃ C ∈ A', C)
    refine ⟨Qs, Finset.image_subset_image (Finset.filter_subset _ _), ?_⟩
    have hQ_eq : ⋃ Q ∈ Qs, Q = ⋃ C ∈ Cs.filter (· ⊆ Y), C := by
      rw [← orbitAlg_biUnion_atom_eq hΦY_in_B]
      ext z
      exact ⟨fun hz ↦ let ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.mp hz
          let ⟨A', hA', hAQ⟩ := Finset.mem_image.mp hQ
          Set.mem_iUnion₂.mpr ⟨A', hA', hAQ ▸ hzQ⟩,
        fun hz ↦ let ⟨A', hA', hzA'⟩ := Set.mem_iUnion₂.mp hz
          Set.mem_iUnion₂.mpr ⟨⋃ C ∈ A', C, Finset.mem_image_of_mem _ hA', hzA'⟩⟩
    rw [hQ_eq]
    exact measure_mono_null (symmDiff_triangle _ Y _) (measure_union_null hPY_null
      (compFilter_rep hsub hC_pre hC_subV hV_cov hUV_vol hY_sub hY_front).2)
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨z₀, hz₀⟩ := hC_ne C₀ hC₀
    exact ⟨⟨z₀, Set.mem_iUnion₂.mpr ⟨C₀, hatom_mem C₀ hC₀, hz₀⟩⟩,
      isOpen_biUnion fun C hC ↦ hC_open C (hatom_sub C₀ hC),
      Set.iUnion₂_subset fun C hC ↦ hC_subV C (hatom_sub C₀ hC)⟩

/-! ### Non-vacuity and admissibility witnesses -/

/-- Positive cylinder witness: at the Hurwitz parameter $\alpha = (1/2, 1/2)$, $1/3$ belongs to
the cylinder $[3]_{(1/2, 1/2)}$ and maps to $0$ under `gaussMap`. -/
theorem one_third_mem_cylinder_three :
    ((1 / 3 : ℂ)) ∈ cylinder (1 / 2, 1 / 2) 3 ∧ gaussMap (1 / 2, 1 / 2) (1 / 3 : ℂ) = 0 := by
  have hne : (1 / 3 : ℂ) ≠ 0 := by norm_num
  have hsq : (1 / 3 : ℂ) ∈ square (1 / 2, 1 / 2) := by
    rw [mem_square_iff]
    norm_num
  have hinv : ((1 / 3 : ℂ))⁻¹ = (3 : ℂ) := by norm_num
  have h3 : ((3 : GaussianInt) : ℂ) = (3 : ℂ) := by norm_num [GaussianInt.toComplex_def]
  have hround : round (1 / 2, 1 / 2) ((1 / 3 : ℂ))⁻¹ = 3 := by
    rw [hinv]
    refine sub_mem_square_iff_round_eq.mp ?_
    rw [h3, sub_self, mem_square_iff]
    norm_num
  refine ⟨⟨⟨hsq, hne⟩, hround⟩, ?_⟩
  rw [gaussMap_of_ne_zero _ hne, hround, hinv, h3, sub_self]

/-- Negative disjointness witness: the cylinders $[2]_\alpha$ and $[3]_\alpha$ are disjoint for
every parameter $\alpha \in \mathbb{R}^2$. -/
theorem disjoint_cylinder_two_three (α : ℝ × ℝ) : Disjoint (cylinder α 2) (cylinder α 3) :=
  disjoint_cylinder (by decide)

/-- Admissible emptiness witness: for every admissible parameter $\alpha \in \mathcal{D}$, the
zero cylinder $[0]_\alpha$ is empty. -/
theorem cylinder_zero_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet) :
    cylinder α 0 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  rw [mem_cylinder_iff_inv_sub_mem_square] at hz
  obtain ⟨hz_psq, hzinv_sq⟩ := hz
  obtain ⟨hz_sq, hz0⟩ := mem_puncturedSquare_iff.mp hz_psq
  rw [GaussianInt.toComplex_zero, sub_zero] at hzinv_sq
  have hz_le : ‖z‖ ≤ 1 := norm_le_one_of_mem_square_of_mem_admissibleSet hα hz_sq
  have hzinv_le : ‖z⁻¹‖ ≤ 1 := norm_le_one_of_mem_square_of_mem_admissibleSet hα hzinv_sq
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [norm_inv] at hzinv_le
  have hzn_ge : 1 ≤ ‖z‖ := (inv_le_one_iff₀.mp hzinv_le).resolve_left hzn_pos.not_ge
  have hzn_eq : ‖z‖ = 1 := le_antisymm hz_le hzn_ge
  rcases eq_corner_of_mem_closure_square_inter_sphere hα (subset_closure hz_sq) hzn_eq with
    ⟨_, hzim⟩ | ⟨hzre, _⟩ | ⟨hzre, hzim⟩
  · have hlt := (mem_square_iff.mp hz_sq).2.2
    linarith
  · have hlt := (mem_square_iff.mp hz_sq).1.2
    linarith
  · have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn_eq]
      norm_num
    have hzinv_star : z⁻¹ = starRingEnd ℂ z := (eq_inv_of_mul_eq_one_right hmul).symm
    have him_neg : (z⁻¹).im = -z.im := by rw [hzinv_star, Complex.conj_im]
    have him_lt : (z⁻¹).im < α.2 := (mem_square_iff.mp hzinv_sq).2.2
    have hns := Complex.sq_norm z
    rw [Complex.normSq_apply, hzn_eq, one_pow, hzre, hzim] at hns
    have hsq_eq : (α.1 - 1) ^ 2 + (α.2 - 1) ^ 2 = 1 := by nlinarith
    have h10 := (mem_admissibleSet_iff.mp hα).2.1
    nlinarith

end AlphaHurwitzContFract

end
