/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Polytope Interior Perturbation Stability

This module establishes (under standard Lean axioms) intrinsic and topological interior
characterizations for finitely generated convex hulls (polytopes) in real normed vector spaces,
together with quantitative stability of interior points under vertex perturbations, dense
approximations, and joint vertex and hyperplane perturbations in real inner product spaces.

## Main results

- `Convex.mem_intrinsicInterior_convexHull_range_iff`: strict positive barycentric characterization
  of the intrinsic interior of `convexHull ℝ (Set.range v)`.
- `Convex.mem_interior_convexHull_range_iff`: strict positive barycentric characterization of the
  topological interior when `affineSpan ℝ (Set.range v) = ⊤`.
- `Convex.exists_forall_norm_sub_lt_mem_interior_convexHull`: local stability of membership in
  `interior (convexHull ℝ (Set.range v))` under uniform vertex perturbations.
- `Convex.interior_convexHull_range_subset_of_approx`: inclusion of the interior of a polytope into
  the interior of the convex hull of any approximating set.
- `Convex.halfspace_perturbed_boundary_bound`: quantitative slack bound on a face of a vertex- and
  half-space-perturbed polytope.
- `Convex.halfspace_perturbed_interior_mem`: preservation of strict half-space inequalities for
  deep interior points under joint vertex and hyperplane perturbations.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, Princeton University
  Press, Princeton, NJ, 1970, §§6, 11, doi:10.1515/9781400873173, ISBN 978-0-691-01586-6.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded edition, Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, Cambridge, 2014, §1.1,
  doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7.
* Bijan Mazaheri, Siddharth Jain, Matthew Cook, Jehoshua Bruck, *Omitted Labels Induce
  Nontransitive Paradoxes in Causality*, arXiv:2311.06840 (2023) (source licensed under CC BY
  4.0).

## Tags

convex hull, polytope, intrinsic interior, perturbation stability, half-space
-/

public section

open Filter Metric Set
open scoped Topology

namespace Convex

/-! ### Private convex combination and intrinsic interior helpers -/

private lemma sum_smul_mem_convexHull_range
    {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {v : ι → E} {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    ∑ i, w i • v i ∈ convexHull ℝ (Set.range v) := by
  rw [convexHull_range_eq_exists_affineCombination (R := ℝ) (v := v)]
  exact ⟨Finset.univ, w, fun i _ ↦ hw₀ i, hw₁,
    Finset.univ.affineCombination_eq_linear_combination _ _ hw₁⟩

private lemma exists_pos_weight_convexHull_range
    {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {v : ι → E} {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ ∑ i, c i • v i = y := by
  classical
  rw [convexHull_range_eq_exists_affineCombination (R := ℝ) (v := v)] at hy
  obtain ⟨s, w, hw₀, hw₁, rfl⟩ := hy
  refine ⟨fun i ↦ if i ∈ s then w i else 0,
    fun i ↦ by dsimp; split_ifs with hi; exacts [hw₀ i hi, le_rfl], ?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ s) (fun _ _ hi ↦ by simp [hi])]
    simpa [Finset.sum_ite_of_true fun _ hi ↦ hi] using hw₁
  · dsimp only
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun _ _ hi ↦ by simp [hi]),
      s.affineCombination_eq_linear_combination _ _ hw₁]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

private lemma norm_sum_smul_sub_lt
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u u' : ι → E} {w : ι → ℝ} {ε : ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hu : ∀ i, ‖u' i - u i‖ < ε) :
    ‖(∑ i, w i • u' i) - ∑ i, w i • u i‖ < ε := by
  obtain ⟨i₁, -, hi₁⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (f := w) (by rw [hw₁]; exact one_ne_zero)
  have hlt : ∑ i, w i * ‖u' i - u i‖ < ∑ i, w i * ε :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hu i).le (hw₀ i))
      ⟨i₁, Finset.mem_univ i₁,
        mul_lt_mul_of_pos_left (hu i₁) (lt_of_le_of_ne (hw₀ i₁) (Ne.symm hi₁))⟩
  calc
    ‖(∑ i, w i • u' i) - ∑ i, w i • u i‖ = ‖∑ i, w i • (u' i - u i)‖ := by
      rw [← Finset.sum_sub_distrib]; simp_rw [smul_sub]
    _ ≤ ∑ i, ‖w i • (u' i - u i)‖ := norm_sum_le Finset.univ _
    _ = ∑ i, w i * ‖u' i - u i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw₀ i)]
    _ < ε := by simpa [← Finset.sum_mul, hw₁] using hlt

private lemma intrinsicInterior_eq_interior_of_affineSpan_eq_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : affineSpan ℝ s = ⊤) :
    intrinsicInterior ℝ s = interior s := by
  let e : affineSpan ℝ s ≃ₜ E :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, hs ▸ Set.mem_univ x⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  have hpre : (⇑e ⁻¹' s) = Subtype.val ⁻¹' s := rfl
  ext x
  rw [mem_intrinsicInterior]
  refine ⟨?_, fun hx ↦ ⟨e.symm x, ?_, rfl⟩⟩
  · rintro ⟨y, hy, rfl⟩; change e y ∈ interior s; rwa [← hpre, ← e.preimage_interior s] at hy
  · rwa [← hpre, ← e.preimage_interior s]

/-! ### Intrinsic and topological interior characterizations -/

private lemma mem_intrinsicInterior_convexHull_range_of_pos_weights
    {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ι → E} {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    ∑ i, w i • v i ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range v)) := by
  classical
  set K := convexHull ℝ (Set.range v)
  set x := ∑ i, w i • v i
  have hx_span : x ∈ affineSpan ℝ K :=
    subset_affineSpan ℝ K (sum_smul_mem_convexHull_range (fun i ↦ (hw_pos i).le) hw_sum)
  let x₀ : affineSpan ℝ K := ⟨x, hx_span⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let sumLin : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c ↦ ∑ i, c i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let V₀ : Submodule ℝ (ι → ℝ) := LinearMap.ker sumLin
  let φ : V₀ →ₗ[ℝ] E :=
    { toFun := fun c ↦ ∑ i, (c : ι → ℝ) i • (v i - v i₀)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hrange : LinearMap.range φ = vectorSpan ℝ (Set.range v) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨i₀, rfl⟩
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
      let basis : ι → V₀ := fun m ↦ ⟨fun i ↦ (if i = m then 1 else 0) - if i = i₀ then 1 else 0, by
        change sumLin _ = 0; simp [sumLin, Finset.sum_sub_distrib]⟩
      refine ⟨basis j - basis k, ?_⟩
      simp [φ, basis, sub_smul, Finset.sum_sub_distrib, vsub_eq_sub]
  obtain ⟨s, hs⟩ :=
    φ.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict φ)
  let diffMap : affineSpan ℝ K → LinearMap.range φ := fun y ↦
    ⟨(y : E) - x, by
      rw [hrange, ← direction_affineSpan, ← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction
        (Set.mem_of_mem_of_subset y.property (affineSpan_convexHull (Set.range v)).le)
        (Set.mem_of_mem_of_subset hx_span (affineSpan_convexHull (Set.range v)).le)⟩
  let coeffMap : affineSpan ℝ K → V₀ := s ∘ diffMap
  have hcoeff_cont : Continuous coeffMap :=
    s.continuous_of_finiteDimensional.comp
      ((continuous_subtypeVal.sub continuous_const).subtype_mk _)
  have hcoeff_x₀ : coeffMap x₀ = 0 := by
    have hdx : diffMap x₀ = 0 := Subtype.ext (sub_self x)
    simp [coeffMap, hdx]
  set δ := Finset.univ.inf' Finset.univ_nonempty w
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw_pos i
  have hnhds : ∀ᶠ y in 𝓝 x₀, ‖coeffMap y‖ < δ :=
    (hcoeff_cont.norm.tendsto x₀).eventually (gt_mem_nhds (by simpa [hcoeff_x₀] using hδ))
  rw [mem_intrinsicInterior]
  refine ⟨x₀, mem_interior_iff_mem_nhds.mpr (hnhds.mono fun y hy ↦ ?_), rfl⟩
  let c : ι → ℝ := (coeffMap y : ι → ℝ)
  have hc_sum : ∑ i, c i = 0 := (coeffMap y).property
  have hw'_nonneg : ∀ i, 0 ≤ w i + c i := fun i ↦ by
    have hci : |c i| < w i := lt_of_le_of_lt ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm c i)
      (lt_of_lt_of_le hy (Finset.inf'_le w (Finset.mem_univ i)))
    linarith [(abs_lt.mp hci).1]
  have hy_eq : ∑ i, (w i + c i) • v i = (y : E) := by
    have hφy : (φ (coeffMap y) : E) = (y : E) - x :=
      congrArg Subtype.val (LinearMap.congr_fun hs _)
    have hc_shift : ∑ i, c i • v i = ∑ i, c i • (v i - v i₀) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum, zero_smul, sub_zero]
    calc
      ∑ i, (w i + c i) • v i = (∑ i, w i • v i) + ∑ i, c i • v i := by
        simp_rw [add_smul]; exact Finset.sum_add_distrib
      _ = x + (φ (coeffMap y) : E) := by rw [hc_shift]; rfl
      _ = (y : E) := by rw [hφy, add_sub_cancel]
  rw [← hy_eq]
  exact sum_smul_mem_convexHull_range hw'_nonneg
    (by rw [Finset.sum_add_distrib, hw_sum, hc_sum, add_zero])

/-- A point lies in the intrinsic interior of the convex hull of a nonempty finite family of
points in a real normed space if and only if it can be expressed as a convex combination of those
points with strictly positive weights. -/
theorem mem_intrinsicInterior_convexHull_range_iff
    {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ι → E} {x : E} :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range v)) ↔
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨w, hw_pos, hw_sum, hw_eq⟩ ↦
    hw_eq ▸ mem_intrinsicInterior_convexHull_range_of_pos_weights hw_pos hw_sum⟩
  set K := convexHull ℝ (Set.range v)
  rw [mem_intrinsicInterior] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  let instNonempty : Nonempty (affineSpan ℝ K) := ⟨x₀⟩
  have hray : ∀ j : ι, ∃ t : ℝ, 0 < t ∧ (x₀ : E) + t • ((x₀ : E) - v j) ∈ K := by
    intro j
    let vj₀ : affineSpan ℝ K :=
      ⟨v j, subset_affineSpan ℝ K (subset_convexHull ℝ (Set.range v) ⟨j, rfl⟩)⟩
    let line : ℝ → affineSpan ℝ K := fun t ↦ AffineMap.lineMap x₀ vj₀ (-t)
    have hline_cont : Continuous line :=
      (continuous_neg.smul (continuous_const : Continuous fun _ : ℝ ↦ vj₀ -ᵥ x₀)).vadd
        continuous_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hline_cont.tendsto 0).eventually (isOpen_interior.mem_nhds (by simpa [line] using hx₀)))
    refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
    have hmem : line (δ / 2) ∈ (↑) ⁻¹' K :=
      interior_subset (hδ (by simp [abs_of_pos hδ_pos, half_lt_self hδ_pos]))
    have hline_val : (line (δ / 2) : E) = (x₀ : E) + (δ / 2) • ((x₀ : E) - v j) := by
      simp only [line, AffineMap.lineMap_apply, AffineSubspace.coe_vadd, SetLike.val_smul,
        AffineSubspace.coe_vsub, vj₀, vsub_eq_sub, vadd_eq_add]
      rw [neg_smul, ← smul_neg, neg_sub, add_comm]
    exact hline_val ▸ hmem
  choose t ht_pos ht_mem using hray
  choose c hc_nonneg hc_sum hc_comb using fun j ↦ exists_pos_weight_convexHull_range (ht_mem j)
  let a : ι → ι → ℝ := fun j i ↦ (1 / (1 + t j)) * c j i + if i = j then t j / (1 + t j) else 0
  have ha_nonneg : ∀ j i, 0 ≤ a j i := fun j i ↦ by
    have : 0 < 1 + t j := by linarith [ht_pos j]
    have := hc_nonneg j i; have := ht_pos j; dsimp [a]; split_ifs <;> positivity
  have ha_diag_pos : ∀ j, 0 < a j j := fun j ↦ by
    have hden : 0 < 1 + t j := by linarith [ht_pos j]
    have : 0 ≤ (1 / (1 + t j)) * c j j := by have := hc_nonneg j j; positivity
    have : 0 < t j / (1 + t j) := div_pos (ht_pos j) hden
    simp only [a, ↓reduceIte]; linarith
  have ha_sum : ∀ j, ∑ i, a j i = 1 := fun j ↦ by
    have hden : 1 + t j ≠ 0 := by linarith [ht_pos j]
    simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, hc_sum j, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; field_simp [hden]
  have ha_comb : ∀ j, ∑ i, a j i • v i = (x₀ : E) := fun j ↦ by
    have hden : (1 + t j : ℝ) ≠ 0 := by linarith [ht_pos j]
    calc
      ∑ i, a j i • v i = (1 / (1 + t j)) • (∑ i, c j i • v i) + (t j / (1 + t j)) • v j := by
        simp only [a, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
          ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = (1 / (1 + t j)) • ((x₀ : E) + t j • ((x₀ : E) - v j)) + (t j / (1 + t j)) • v j := by
        rw [hc_comb j]
      _ = ((1 / (1 + t j) + t j / (1 + t j)) • (x₀ : E)) := by
        rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul, one_div_mul_eq_div, add_smul]; abel
      _ = (x₀ : E) := by
        have h1 : 1 / (1 + t j) + t j / (1 + t j) = 1 := by field_simp [hden]
        rw [h1, one_smul]
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun i ↦ N⁻¹ * ∑ j, a j i, fun i ↦ ?_, ?_, ?_⟩
  · exact mul_pos (inv_pos.mpr hN) (lt_of_lt_of_le (ha_diag_pos i)
      (Finset.single_le_sum (fun j _ ↦ ha_nonneg j i) (Finset.mem_univ i)))
  · simp only [← Finset.mul_sum]; rw [Finset.sum_comm]; simp [ha_sum, N]
  · simp only [mul_smul, ← Finset.smul_sum]; simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
    simp only [ha_comb, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN.ne', one_smul]

/-- When a nonempty finite family affinely spans a real normed space, a point lies in the
interior of its convex hull iff it is a strictly positive convex combination. -/
theorem mem_interior_convexHull_range_iff
    {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ι → E} (hspan : affineSpan ℝ (Set.range v) = ⊤) {x : E} :
    x ∈ interior (convexHull ℝ (Set.range v)) ↔
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  have hspanK : affineSpan ℝ (convexHull ℝ (Set.range v)) = ⊤ :=
    (affineSpan_convexHull _).trans hspan
  rw [← intrinsicInterior_eq_interior_of_affineSpan_eq_top hspanK]
  exact mem_intrinsicInterior_convexHull_range_iff

/-! ### Vertex perturbation stability of polytope interiors -/

private noncomputable def affineBasisCombinationEquiv
    {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (ℝ × E) where
  toFun w := (∑ k, w k, ∑ k, w k • b k)
  map_add' _ _ := by ext <;> simp [Finset.sum_add_distrib, add_smul]
  map_smul' _ _ := by ext <;> simp [Finset.mul_sum, mul_smul, Finset.smul_sum]
  invFun p := fun k ↦ p.1 * b.coord k 0 + (b.coord k).linear p.2
  left_inv w := by
    ext k₀
    have hcoord : ∀ k, b.coord k₀ 0 + (b.coord k₀).linear (b k) = b.coord k₀ (b k) := fun k ↦ by
      simpa [add_comm] using ((b.coord k₀).map_vadd 0 (b k)).symm
    calc
      (∑ k, w k) * b.coord k₀ 0 + (b.coord k₀).linear (∑ k, w k • b k)
        = (∑ k, w k) * b.coord k₀ 0 + ∑ k, w k * (b.coord k₀).linear (b k) := by
            simp [map_sum, smul_eq_mul]
      _ = ∑ k, w k * (b.coord k₀ 0 + (b.coord k₀).linear (b k)) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k, w k * b.coord k₀ (b k) := Finset.sum_congr rfl fun k _ ↦ by rw [hcoord k]
      _ = w k₀ := by classical simp [b.coord_apply]
  right_inv := fun ⟨t, y⟩ ↦ by
    have hcoord_y : ∀ k, b.coord k 0 + (b.coord k).linear y = b.coord k y := fun k ↦ by
      simpa [add_comm] using ((b.coord k).map_vadd 0 y).symm
    have hlin_sum : ∑ k, (b.coord k).linear y = 0 := by
      have h1 : ∑ k, (b.coord k 0 + (b.coord k).linear y) = ∑ k, b.coord k y :=
        Finset.sum_congr rfl fun k _ ↦ hcoord_y k
      rw [Finset.sum_add_distrib, b.sum_coord_apply_eq_one 0, b.sum_coord_apply_eq_one y] at h1
      linarith
    have hlin_comb : ∑ k, (b.coord k).linear y • b k = y := by
      have h1 : ∑ k, (b.coord k 0 + (b.coord k).linear y) • b k = ∑ k, b.coord k y • b k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hcoord_y k]
      simp_rw [add_smul] at h1
      rw [Finset.sum_add_distrib, b.linear_combination_coord_eq_self 0,
        b.linear_combination_coord_eq_self y, zero_add] at h1
      exact h1
    ext
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one 0,
        hlin_sum, mul_one, add_zero]
    · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
        b.linear_combination_coord_eq_self 0, smul_zero, zero_add, hlin_comb]

private lemma centroid_fin_succ_eq
    {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (pts : Fin (d + 1) → E) :
    Finset.univ.centroid ℝ pts = ((d + 1 : ℝ))⁻¹ • ∑ k : Fin (d + 1), pts k := by
  rw [Finset.centroid_def, Finset.univ.affineCombination_eq_linear_combination pts
    (Finset.univ.centroidWeights ℝ)
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty)]
  simp [Finset.centroidWeights, Finset.smul_sum]

private lemma exists_affineBasis_centroid_mem_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : E) {r : ℝ} (hr_pos : 0 < r) :
    ∃ b : AffineBasis (Fin (Module.finrank ℝ E + 1)) ℝ E,
      Finset.univ.centroid ℝ b = x ∧ ∀ k, b k ∈ Metric.ball x r := by
  set d := Module.finrank ℝ E
  obtain ⟨b₀⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin (d + 1)) (k := ℝ) (P := E) (Fintype.card_fin (d + 1))
  let c₀ : E := Finset.univ.centroid ℝ b₀
  let M : ℝ := 1 + ∑ k : Fin (d + 1), ‖b₀ k - c₀‖
  have hM : 0 < M := by
    have : 0 ≤ ∑ k : Fin (d + 1), ‖b₀ k - c₀‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let δ : ℝ := r / M
  have hδ : 0 < δ := div_pos hr_pos hM
  let uδ : ℝˣ := Units.mk0 δ hδ.ne'
  let T : E ≃ᵃ[ℝ] E :=
    ((AffineEquiv.vaddConst ℝ (-c₀)).trans
      (AffineEquiv.homothetyUnitsMulHom (0 : E) uδ)).trans (AffineEquiv.vaddConst ℝ x)
  have hT_apply : ∀ y : E, T y = x + δ • (y - c₀) := fun y ↦ by
    simp only [T, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply]
    change (uδ • ((y + -c₀) - (0 : E)) + (0 : E)) + x = x + δ • (y - c₀)
    simp [uδ, Units.smul_def, sub_eq_add_neg, add_comm]
  let b : AffineBasis (Fin (d + 1)) ℝ E :=
    ⟨T ∘ b₀, b₀.ind.map' T.toAffineMap T.injective, by
      rw [eq_top_iff]; intro y _
      obtain ⟨s, w, hw, hcomb⟩ := eq_affineCombination_of_mem_affineSpan
        (b₀.tot.symm ▸ AffineSubspace.mem_top ℝ E (T.symm y))
      have hmap : T.toAffineMap (s.affineCombination ℝ b₀ w) = s.affineCombination ℝ (T ∘ b₀) w :=
        s.map_affineCombination b₀ w hw T.toAffineMap
      have hy_eq : y = s.affineCombination ℝ (T ∘ b₀) w := by
        rw [← hmap, ← hcomb, AffineEquiv.coe_toAffineMap, T.apply_symm_apply]
      rw [hy_eq]; exact affineCombination_mem_affineSpan hw (T ∘ b₀)⟩
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  have hc₀_eq : ((d + 1 : ℝ))⁻¹ • ∑ k : Fin (d + 1), b₀ k = c₀ := (centroid_fin_succ_eq b₀).symm
  refine ⟨b, ?_, fun k ↦ ?_⟩
  · have hsum : ∑ k : Fin (d + 1), b k = (d + 1 : ℝ) • x := by
      calc
        ∑ k : Fin (d + 1), b k = ∑ k : Fin (d + 1), (x + δ • (b₀ k - c₀)) :=
          Finset.sum_congr rfl fun k _ ↦ hT_apply (b₀ k)
        _ = (∑ _ : Fin (d + 1), x) + δ • ∑ k : Fin (d + 1), (b₀ k - c₀) := by
          rw [Finset.sum_add_distrib, Finset.smul_sum]
        _ = (d + 1 : ℝ) • x + δ • ((∑ k : Fin (d + 1), b₀ k) - (d + 1 : ℝ) • c₀) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_cast
        _ = (d + 1 : ℝ) • x := by
          have hsub : ∑ k : Fin (d + 1), b₀ k = (d + 1 : ℝ) • c₀ := by
            rw [← hc₀_eq, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
          rw [hsub, sub_self, smul_zero, add_zero]
    rw [centroid_fin_succ_eq b, hsum, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
  · rw [Metric.mem_ball, dist_eq_norm]; change ‖T (b₀ k) - x‖ < r
    rw [hT_apply, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    have hle : ‖b₀ k - c₀‖ ≤ ∑ j : Fin (d + 1), ‖b₀ j - c₀‖ :=
      Finset.single_le_sum (f := fun j : Fin (d + 1) ↦ ‖b₀ j - c₀‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    have hlt : δ * ‖b₀ k - c₀‖ < δ * M := mul_lt_mul_of_pos_left (by linarith [M]) hδ
    rwa [div_mul_cancel₀ r hM.ne'] at hlt

/-- Any point in the topological interior of the convex hull of a finite family in a
finite-dimensional real normed space remains in the interior under small vertex perturbations. -/
theorem exists_forall_norm_sub_lt_mem_interior_convexHull
    {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : ι → E} {x : E} (hx : x ∈ interior (convexHull ℝ (Set.range v))) :
    ∃ ε > 0, ∀ v' : ι → E, (∀ i, ‖v' i - v i‖ < ε) →
      x ∈ interior (convexHull ℝ (Set.range v')) := by
  cases nonempty_fintype ι
  -- Step 1: Place an affine basis `b` with centroid `x` inside `interior K`.
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set d := Module.finrank ℝ E
  obtain ⟨b, hb_centroid, hb_ball⟩ := exists_affineBasis_centroid_mem_ball x hr_pos
  have hb_mem : ∀ k : Fin (d + 1), b k ∈ convexHull ℝ (Set.range v) :=
    fun k ↦ interior_subset (hr_ball (hb_ball k))
  choose lam hlam_nonneg hlam_sum hlam_comb using
    fun k ↦ exists_pos_weight_convexHull_range (hb_mem k)
  -- Step 2: Set up the continuous barycentric evaluation map `Ψ` around `b`.
  let e₀ : (Fin (d + 1) → ℝ) ≃L[ℝ] (ℝ × E) :=
    (affineBasisCombinationEquiv b).toContinuousLinearEquiv
  let sumCLM : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun w ↦ ∑ k, w k, map_add' := fun _ _ ↦ Finset.sum_add_distrib
       map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] } :
      (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  let Φ₂ₗ : (Fin (d + 1) → E) → ((Fin (d + 1) → ℝ) →ₗ[ℝ] E) := fun pts ↦
    { toFun := fun w ↦ ∑ k, w k • pts k
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  let Φ₂ : (Fin (d + 1) → E) →ₗ[ℝ] ((Fin (d + 1) → ℝ) →L[ℝ] E) :=
    { toFun := fun pts ↦ (Φ₂ₗ pts).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [Φ₂ₗ, smul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp only [Φ₂ₗ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, RingHom.id_apply, FunLike.coe_smul]
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _ }
  let Φ₀ : (Fin (d + 1) → E) →ₗ[ℝ] ((Fin (d + 1) → ℝ) →L[ℝ] (ℝ × E)) :=
    { toFun := fun pts ↦ (0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ).prod (Φ₂ pts)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp) }
  let Φ : (Fin (d + 1) → E) → ((Fin (d + 1) → ℝ) →L[ℝ] (ℝ × E)) :=
    fun pts ↦ sumCLM.prod (Φ₂ pts)
  have hΦ_cont : Continuous Φ := by
    have hΦ_eq : Φ = fun pts ↦ sumCLM.prod 0 + Φ₀ pts := by ext pts w <;> simp [Φ, Φ₀]
    rw [hΦ_eq]; exact continuous_const.add Φ₀.continuous_of_finiteDimensional
  let Ψ : (Fin (d + 1) → E) → ((Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) :=
    fun pts ↦ e₀.symm.toContinuousLinearMap.comp (Φ pts)
  have hΨ_cont : Continuous Ψ :=
    (ContinuousLinearMap.compL ℝ (Fin (d + 1) → ℝ) (ℝ × E) (Fin (d + 1) → ℝ)
      e₀.symm.toContinuousLinearMap).continuous.comp hΦ_cont
  have hΨ_b : Ψ b = 1 := by ext w k; have hΦb : Φ b w = e₀ w := rfl; simp [Ψ, hΦb]
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  let w₀ : Fin (d + 1) → ℝ := fun _ ↦ ((d + 1 : ℝ))⁻¹
  have he₀_w₀ : e₀ w₀ = (1, x) := by
    change (∑ k : Fin (d + 1), w₀ k, ∑ k : Fin (d + 1), w₀ k • b k) = (1, x)
    ext
    · simp [w₀, mul_inv_cancel₀ hd_pos.ne']
    · rw [← Finset.smul_sum, ← centroid_fin_succ_eq b, hb_centroid]
  -- Step 3: Invertibility and positive barycentric weights persist in an `η`-neighborhood of `b`.
  let invEval : (Fin (d + 1) → E) → (Fin (d + 1) → ℝ) :=
    fun pts ↦ Ring.inverse (Ψ pts) (e₀.symm (1, x))
  have hinv_cont : ContinuousAt invEval b := by
    have h0 := NormedRing.inverse_continuousAt
      (1 : ((Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ))ˣ)
    rw [Units.val_one, ← hΨ_b] at h0
    exact (ContinuousLinearMap.apply ℝ (Fin (d + 1) → ℝ)
      (e₀.symm (1, x))).continuous.continuousAt.comp (h0.comp hΨ_cont.continuousAt)
  have hinv_b : invEval b = w₀ := by simp [invEval, hΨ_b, ← he₀_w₀]
  have hev_unit : ∀ᶠ pts in 𝓝 b, IsUnit (Ψ pts) :=
    (hΨ_cont.tendsto b).eventually (Units.isOpen.mem_nhds (by rw [hΨ_b]; exact isUnit_one))
  have hev_pos : ∀ᶠ pts in 𝓝 b, ∀ k, 0 < invEval pts k := by
    have hopen : IsOpen {w : Fin (d + 1) → ℝ | ∀ k, 0 < w k} := by
      have : {w : Fin (d + 1) → ℝ | ∀ k, 0 < w k} = ⋂ k, {w | 0 < w k} := by ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (continuous_apply k)
    exact hinv_cont.eventually (hopen.mem_nhds (hinv_b ▸ fun _ ↦ inv_pos.mpr hd_pos))
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (hev_unit.and hev_pos)
  refine ⟨η, hη_pos, fun v' hv' ↦ ?_⟩
  let b' : Fin (d + 1) → E := fun k ↦ ∑ i, lam k i • v' i
  have hb'_dist : dist b' b < η := by
    rw [dist_pi_lt_iff hη_pos]; intro k; rw [dist_eq_norm, ← hlam_comb k]
    exact norm_sum_smul_sub_lt (hlam_nonneg k) (hlam_sum k) hv'
  obtain ⟨hb'_unit, hw'_pos⟩ := hη hb'_dist
  let w' : Fin (d + 1) → ℝ := invEval b'
  have hΦw' : Φ b' w' = (1, x) := by
    have hΨw' : Ψ b' w' = e₀.symm (1, x) := by
      change (Ψ b' * Ring.inverse (Ψ b')) (e₀.symm (1, x)) = e₀.symm (1, x)
      rw [Ring.mul_inverse_cancel _ hb'_unit, one_apply_eq_self]
    simpa [Ψ] using congrArg e₀ hΨw'
  have hb'_span : affineSpan ℝ (Set.range b') = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨u, hu⟩ := hb'_unit
    let c : Fin (d + 1) → ℝ :=
      (↑u⁻¹ : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) (e₀.symm (1, y))
    have hΦc : Φ b' c = (1, y) := by
      have hΨc : Ψ b' c = e₀.symm (1, y) := by
        change (Ψ b' * ↑u⁻¹) (e₀.symm (1, y)) = _
        rw [← hu, Units.mul_inv, one_apply_eq_self]
      simpa [Ψ] using congrArg e₀ hΨc
    have hc_sum : ∑ k, c k = 1 := congrArg Prod.fst hΦc
    have hc_comb : ∑ k, c k • b' k = y := congrArg Prod.snd hΦc
    rw [← hc_comb, ← Finset.univ.affineCombination_eq_linear_combination b' c hc_sum]
    exact affineCombination_mem_affineSpan hc_sum b'
  have hx_b' : x ∈ interior (convexHull ℝ (Set.range b')) :=
    (mem_interior_convexHull_range_iff hb'_span).mpr
      ⟨w', hw'_pos, congrArg Prod.fst hΦw', congrArg Prod.snd hΦw'⟩
  refine interior_mono (convexHull_min ?_ (convex_convexHull ℝ _)) hx_b'
  rintro _ ⟨k, rfl⟩; exact sum_smul_mem_convexHull_range (hlam_nonneg k) (hlam_sum k)

/-- If every point of a finite family is arbitrarily well-approximated by points of `S'`, then
`interior (convexHull ℝ (Set.range v)) ⊆ interior (convexHull ℝ S')`. -/
theorem interior_convexHull_range_subset_of_approx
    {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : ι → E} {S' : Set E} (happrox : ∀ ε > 0, ∀ i : ι, ∃ y ∈ S', ‖y - v i‖ < ε) :
    interior (convexHull ℝ (Set.range v)) ⊆ interior (convexHull ℝ S') := by
  intro x hx
  obtain ⟨ε, hε, hv'⟩ := exists_forall_norm_sub_lt_mem_interior_convexHull hx
  choose v' hv'S hv'dist using happrox ε hε
  exact interior_mono (convexHull_mono (Set.range_subset_iff.mpr hv'S)) (hv' v' hv'dist)

/-! ### Half-space perturbation stability -/

/-- If `v'` is an `ε`-perturbation of `v` inside `{y | ∀ g, inner ℝ (a' g) y ≤ b' g}`, then
every convex combination `m` of `v '' W` satisfies `inner ℝ (a' g) m < b' g + ε`. -/
theorem halfspace_perturbed_boundary_bound
    {h : ℕ} {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a' : Fin h → E} (ha' : ∀ g, ‖a' g‖ = 1) {b' : Fin h → ℝ}
    {v v' : ι → E} {ε : ℝ} (hv : ∀ i, ‖v' i - v i‖ < ε)
    (hpoly' : convexHull ℝ (Set.range v') ⊆ {y : E | ∀ g, inner ℝ (a' g) y ≤ b' g})
    {W : Finset ι} {m : E} (hm : m ∈ convexHull ℝ (v '' (W : Set ι))) (g : Fin h) :
    inner ℝ (a' g) m < b' g + ε := by
  rw [show v '' (W : Set ι) = Set.range (fun i : W ↦ v i.val) by ext; simp] at hm
  obtain ⟨lam, hlam_nonneg, hlam_sum, hlam_comb⟩ := exists_pos_weight_convexHull_range hm
  let m' : E := ∑ i : W, lam i • v' i.val
  have hm'_mem : m' ∈ convexHull ℝ (Set.range v') := convexHull_mono
    (by rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩) (sum_smul_mem_convexHull_range hlam_nonneg hlam_sum)
  have hdist : ‖m - m'‖ < ε := hlam_comb ▸
    norm_sum_smul_sub_lt hlam_nonneg hlam_sum fun i ↦ by rw [norm_sub_rev]; exact hv i.val
  have hcs : inner ℝ (a' g) (m - m') < ε :=
    lt_of_le_of_lt (real_inner_le_norm _ _) (by simpa [ha' g] using hdist)
  have hsplit : inner ℝ (a' g) m = inner ℝ (a' g) m' + inner ℝ (a' g) (m - m') := by
    rw [← inner_add_right, add_sub_cancel]
  linarith [hpoly' hm'_mem g]

private lemma exists_active_halfspace_of_sSup_mem
    {h : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Fin h → E} {b : Fin h → ℝ} {u x : E}
    (hu : ∀ f : Fin h, inner ℝ (a f) u ≤ 1)
    {S : Set ℝ} (hS_eq : S = {t : ℝ | 0 ≤ t ∧ ∀ f : Fin h, inner ℝ (a f) (x + t • u) ≤ b f})
    {β : ℝ} (hβ_eq : β = sSup S) (hβ_mem : β ∈ S) (hβ_bdd : BddAbove S) :
    ∃ f : Fin h, inner ℝ (a f) (x + β • u) = b f := by
  by_contra! hall
  set m := x + β • u
  have hm_le : ∀ f : Fin h, inner ℝ (a f) m ≤ b f := (hS_eq ▸ hβ_mem).2
  have hstrict : ∀ f : Fin h, 0 < b f - inner ℝ (a f) m :=
    fun f ↦ sub_pos.mpr (lt_of_le_of_ne (hm_le f) (hall f))
  let D : ℝ := 1 + ∑ f : Fin h, (b f - inner ℝ (a f) m)⁻¹
  have hD_pos : 0 < D := by
    have := Finset.sum_nonneg fun (f : Fin h) (_ : f ∈ Finset.univ) ↦
      inv_nonneg.mpr (hstrict f).le
    linarith
  let δ : ℝ := D⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hD_pos
  have hδ_lt : ∀ f : Fin h, δ < b f - inner ℝ (a f) m := fun f ↦ by
    have hle : (b f - inner ℝ (a f) m)⁻¹ ≤ ∑ f' : Fin h, (b f' - inner ℝ (a f') m)⁻¹ :=
      Finset.single_le_sum (f := fun f' : Fin h ↦ (b f' - inner ℝ (a f') m)⁻¹)
        (fun f' _ ↦ inv_nonneg.mpr (hstrict f').le) (Finset.mem_univ f)
    rw [← inv_inv (b f - inner ℝ (a f) m)]
    exact inv_strictAnti₀ (inv_pos.mpr (hstrict f)) (by linarith)
  have hβδ_mem : β + δ ∈ S := by
    rw [hS_eq]
    refine ⟨by linarith [(hS_eq ▸ hβ_mem).1], fun f ↦ ?_⟩
    have hstep : inner ℝ (a f) (x + (β + δ) • u) = inner ℝ (a f) m + δ * inner ℝ (a f) u := by
      simp [m, add_smul, ← add_assoc, inner_add_right, inner_smul_right]
    have hbound : δ * inner ℝ (a f) u ≤ δ := by nlinarith [hu f]
    linarith [hδ_lt f]
  have hle : β + δ ≤ β := hβ_eq ▸ le_csSup hβ_bdd (hβ_eq ▸ hβδ_mem)
  linarith

/-- Under joint `ε`-perturbation of vertices and unit-normal half-space constraints of a compact
polytope whose faces are spanned by active vertices, slack `> ε` preserves strict inequalities. -/
theorem halfspace_perturbed_interior_mem
    {h : ℕ} {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a a' : Fin h → E} (ha : ∀ f, ‖a f‖ = 1) (ha' : ∀ g, ‖a' g‖ = 1)
    {b b' : Fin h → ℝ} {v v' : ι → E} {ε : ℝ} (hε : 0 < ε) (hv : ∀ i, ‖v' i - v i‖ < ε)
    (hpoly : {y : E | ∀ f, inner ℝ (a f) y ≤ b f} = convexHull ℝ (Set.range v))
    (hpoly' : convexHull ℝ (Set.range v') ⊆ {y : E | ∀ g, inner ℝ (a' g) y ≤ b' g})
    (hface : ∀ f : Fin h, ∀ m ∈ convexHull ℝ (Set.range v), inner ℝ (a f) m = b f →
      m ∈ convexHull ℝ (v '' ({i : ι | inner ℝ (a f) (v i) = b f} : Set ι)))
    {x : E} (hx : ∀ f, inner ℝ (a f) x < b f - ε) (g : Fin h) : inner ℝ (a' g) x < b' g := by
  classical
  cases nonempty_fintype ι
  -- Step 1: Shoot a ray from `x` in direction `a' g` to its exit point `m` on `K`.
  set K := convexHull ℝ (Set.range v)
  have hxK : x ∈ K := by rw [← hpoly]; intro f; linarith [hx f]
  have hK_compact : IsCompact K := (Set.finite_range v).isCompact_convexHull ℝ
  obtain ⟨R, hR⟩ := hK_compact.isBounded.exists_norm_le
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • a' g ∈ K}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hxK⟩
  have hS_bdd : BddAbove S := by
    refine ⟨R + ‖x‖, fun t ⟨ht₀, hxt⟩ ↦ ?_⟩
    have := hR _ hxt
    have : t = ‖(x + t • a' g) - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀, ha' g, mul_one]
    linarith [norm_sub_le (x + t • a' g) x]
  have hS_closed : IsClosed S := by
    have hSeq : S = Set.Ici 0 ∩ ((fun t : ℝ ↦ x + t • a' g) ⁻¹' K) := by ext; simp [S]
    rw [hSeq]; exact isClosed_Ici.inter (hK_compact.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  set β := sSup S
  have hβ_mem : β ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hmK : x + β • a' g ∈ K := hβ_mem.2
  set m := x + β • a' g
  -- Step 2: At least one half-space constraint is active at `m`, placing `m` in a vertex face.
  have hcs_aa' : ∀ f : Fin h, inner ℝ (a f) (a' g) ≤ 1 := fun f ↦
    le_trans (real_inner_le_norm _ _) (by rw [ha f, ha' g, mul_one])
  have hS_eq : S = {t : ℝ | 0 ≤ t ∧ ∀ f : Fin h, inner ℝ (a f) (x + t • a' g) ≤ b f} := by
    ext t; simp [S, ← hpoly, K]
  obtain ⟨f, hmf⟩ :=
    exists_active_halfspace_of_sSup_mem (β := β) hcs_aa' hS_eq (by rfl) hβ_mem hS_bdd
  let W : Finset ι := Finset.univ.filter fun i ↦ inner ℝ (a f) (v i) = b f
  have hW_coe : (W : Set ι) = {i : ι | inner ℝ (a f) (v i) = b f} := by ext; simp [W]
  have hm_face : m ∈ convexHull ℝ (v '' (W : Set ι)) := hW_coe ▸ hface f m hmK hmf
  -- Step 3: Combine `ε < β` with the perturbed face bound at `m`.
  have hε_lt_β : ε < β := by
    have : b f = inner ℝ (a f) x + β * inner ℝ (a f) (a' g) := by
      rw [← hmf]; simp [inner_add_right, inner_smul_right]
    have : ε < β * inner ℝ (a f) (a' g) := by linarith [hx f]
    nlinarith [hcs_aa' f, hβ_mem.1]
  have := halfspace_perturbed_boundary_bound ha' hv hpoly' hm_face g
  have : inner ℝ (a' g) m = inner ℝ (a' g) x + β := by
    simp [m, inner_add_right, inner_smul_right, ha' g]
  linarith

end Convex
