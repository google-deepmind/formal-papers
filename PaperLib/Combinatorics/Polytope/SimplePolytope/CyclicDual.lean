/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.SimplePolytope.MomentSeparation
public import PaperLib.Combinatorics.SimplePolytope.NormalFan

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Polar Dual of the Cyclic Polytope and Ray-Pushing Primitives

This module develops the convex-geometric and linear-algebraic infrastructure on compact simple
$H$-polytopes and the centered polar dual cyclic polytope `PaperLib.SimplePolytope.mcDual` used in
the Billera--Lee (1981) geometric realization theorem.

1. **Simple $H$-polytope primitives**: Gram-matrix surjectivity for linearly independent outer
   normals, kernel scalar multiples, perturbation irredundancy from geometric simplicity,
   ray-pushing on bounded $H$-polytopes, and vertex attainment on nonempty faces.
2. **Centered polar dual cyclic polytope**: For strictly monotone parameters `t : Fin n → ℝ`
   (`D + 1 ≤ n`), `mcDual t` in $\mathbb{R}^D$ is bounded, every nonempty face has linearly
   independent active normals, and its `D`-facet vertices biject with Gale-even `D`-subsets of
   `Fin n`.
3. **Dual vertex separation**: Combining `mcDual` with
   `PaperLib.SimplePolytope.exists_momentCurve_separating_blFacets` yields a hyperplane
   `z' ⬝ᵥ w = 1` strictly separating the Billera--Lee vertices (`z' ⬝ᵥ w > 1`) from all other
   vertices (`z' ⬝ᵥ w < 1`).

## Main definitions

- `PaperLib.SimplePolytope.mcCenter`: barycenter of the moment-curve points in $\mathbb{R}^D$.
- `PaperLib.SimplePolytope.mcDual`: polar dual $H$-polytope of the centered cyclic polytope.

## Main results

- `PaperLib.SimplePolytope.exists_activeFacets_eq_singleton_of_geomSimple`,
  `PaperLib.SimplePolytope.ray_push_preserve_set`,
  `PaperLib.SimplePolytope.exists_max_active_vertex_of_card_le`: irredundancy and ray-pushing
  primitives.
- `PaperLib.SimplePolytope.linearIndependent_mcDual_of_faceSet`,
  `PaperLib.SimplePolytope.isBounded_mcDual`,
  `PaperLib.SimplePolytope.exists_mcDual_vertex_of_isGaleEven`,
  `PaperLib.SimplePolytope.isGaleEvenSubset_of_mcDual_vertex`,
  `PaperLib.SimplePolytope.mcDual_vertex_unique`: boundedness, simplicity, and Gale-even vertex
  characterization of `mcDual`.
- `PaperLib.SimplePolytope.mcDual_z_dot_vertex_of_separating`,
  `PaperLib.SimplePolytope.mcDual_z_dot_vertex`: hyperplane separation of `mcDual` vertices from
  a separating point and for any `IsMacaulaySeq k g` with `1 ≤ g 1`.

## References

* L. J. Billera and C. W. Lee, *A proof of the sufficiency of McMullen's conditions for
  $f$-vectors of simplicial convex polytopes*, J. Combin. Theory Ser. A **31** (1981), 237--255.
* D. Gale, *Neighborly and cyclic polytopes*, Proc. Sympos. Pure Math. **7** (1963), 225--232.
* David Allen, José J. La Luz, Guarionex Salivia, Jonathan Hardwick, *Non-detectable patterns
  hidden within sequences of bits*, arXiv:2405.03587 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimplePolytope

open Finset _root_.GeomHPolytope
open scoped Matrix

/-! ### 1. Linear-algebraic, irredundancy, and ray-pushing primitives -/

section Primitives

/-- A real vector `u : Fin d → ℝ` has `u ⬝ᵥ u = 0` if and only if `u = 0`. -/
theorem dotProduct_self_eq_zero_iff {d : ℕ} (u : Fin d → ℝ) : u ⬝ᵥ u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext j
    have hsum : ∑ i : Fin d, u i * u i = 0 := h
    have hsq : u j * u j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (u i)).mp hsum j (mem_univ j)
    exact mul_self_eq_zero.mp hsq
  · rintro rfl; simp

private lemma exists_dotProduct_eq_of_linearIndependent {ι : Type*} [Finite ι] {d : ℕ}
    {v : ι → Fin d → ℝ} (hli : LinearIndependent ℝ v) (b : ι → ℝ) :
    ∃ u : Fin d → ℝ, ∀ i : ι, v i ⬝ᵥ u = b i := by
  have : Fintype ι := Fintype.ofFinite ι
  let M : (ι → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun c ↦ ∑ i : ι, c i • v i
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, mul_smul] }
  let L : (Fin d → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun u i ↦ v i ⬝ᵥ u
      map_add' := fun u₁ u₂ ↦ by ext i; exact dotProduct_add (v i) u₁ u₂
      map_smul' := fun r u ↦ by ext i; simp [dotProduct_smul] }
  have hM_inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro c hc; ext i; exact Fintype.linearIndependent_iff.mp hli c hc i
  have hA_inj : Function.Injective (L.comp M) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hdot : M c ⬝ᵥ M c = 0 := by
      calc M c ⬝ᵥ M c
          = (∑ i : ι, c i • v i) ⬝ᵥ M c := rfl
        _ = ∑ i : ι, c i * (v i ⬝ᵥ M c) := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ i : ι, c i * ((L.comp M) c i) := rfl
        _ = 0 := by rw [hc]; simp
    exact hM_inj (by rw [(dotProduct_self_eq_zero_iff (M c)).mp hdot, map_zero])
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hA_inj) b
  exact ⟨M c, fun i ↦ congrFun hc i⟩

/-- If `z ≠ 0` and `w` is orthogonal to every vector orthogonal to `z`, then `w` is a scalar
multiple of `z`. -/
theorem eq_smul_of_dotProduct_ker {d : ℕ} {z w : Fin d → ℝ} (hz : z ≠ 0)
    (hker : ∀ u : Fin d → ℝ, z ⬝ᵥ u = 0 → w ⬝ᵥ u = 0) :
    ∃ α : ℝ, w = α • z := by
  have hzz : z ⬝ᵥ z ≠ 0 := fun h ↦ hz ((dotProduct_self_eq_zero_iff z).mp h)
  let α : ℝ := (w ⬝ᵥ z) / (z ⬝ᵥ z)
  refine ⟨α, ?_⟩
  let r : Fin d → ℝ := w - α • z
  have hzr : z ⬝ᵥ r = 0 := by
    have hdot : z ⬝ᵥ (w - α • z) = z ⬝ᵥ w - α * (z ⬝ᵥ z) := by
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
    rw [hdot, dotProduct_comm z w]
    dsimp only [α]
    rw [div_mul_cancel₀ _ hzz, sub_self]
  have hwr : w ⬝ᵥ r = 0 := hker r hzr
  have hrr : r ⬝ᵥ r = 0 := by
    have hdot : (w - α • z) ⬝ᵥ r = w ⬝ᵥ r - α * (z ⬝ᵥ r) := by
      simp [dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hdot, hwr, hzr]; ring
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff r).mp hrr)

/-- **Perturbation irredundancy**: in any geometrically simple $H$-polytope `P`, every facet `i`
with nonempty face `P.faceSet {i}` admits a point `x ∈ P.carrier` with `P.activeFacets x = {i}`. -/
theorem exists_activeFacets_eq_singleton_of_geomSimple {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d}
    (hsimple : ∀ σ : Finset F, (P.faceSet σ).Nonempty →
      LinearIndependent ℝ (fun f : σ ↦ P.normal f.val))
    {i : F} (hne : (P.faceSet {i}).Nonempty) :
    ∃ x ∈ P.carrier, P.activeFacets x = {i} := by
  classical
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hyP, hyi⟩ := mem_faceSet_iff.mp hy
  let S := P.activeFacets y
  have hiS : i ∈ S := mem_activeFacets_iff.mpr (hyi i (mem_singleton_self i))
  have hS_ne : (P.faceSet S).Nonempty :=
    ⟨y, mem_faceSet_iff.mpr ⟨hyP, fun f hf ↦ mem_activeFacets_iff.mp hf⟩⟩
  obtain ⟨u, hu⟩ := exists_dotProduct_eq_of_linearIndependent (hsimple S hS_ne)
    (fun f : S ↦ if f.val = i then (0 : ℝ) else -1)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∉ S, δ ≤ P.bound j - P.normal j ⬝ᵥ y := by
    by_cases hne' : Sᶜ.Nonempty
    · let vals := Sᶜ.image (fun j ↦ P.bound j - P.normal j ⬝ᵥ y)
      let δ := vals.min' (hne'.image _)
      obtain ⟨j₀, hj₀, hj₀eq⟩ := mem_image.mp (Finset.min'_mem vals (hne'.image _))
      have hpos : 0 < δ := by
        change 0 < vals.min' (hne'.image _)
        rw [← hj₀eq]
        have hle := mem_carrier_iff.mp hyP j₀
        have hne_eq : P.normal j₀ ⬝ᵥ y ≠ P.bound j₀ := fun h ↦
          (mem_compl.mp hj₀) (mem_activeFacets_iff.mpr h)
        linarith [lt_of_le_of_ne hle hne_eq]
      exact ⟨δ, hpos, fun j hj ↦ Finset.min'_le vals _ (mem_image.mpr ⟨j, mem_compl.mpr hj, rfl⟩)⟩
    · refine ⟨1, zero_lt_one, fun j hj ↦ False.elim (hne' ⟨j, mem_compl.mpr hj⟩)⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
  let denom : ℝ := 1 + ∑ j : F, |P.normal j ⬝ᵥ u|
  have hdenom_pos : 0 < denom := by
    have : (0 : ℝ) ≤ ∑ j : F, |P.normal j ⬝ᵥ u| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [denom]; linarith
  let ε : ℝ := δ / (2 * denom)
  have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
  let x : Fin d → ℝ := y + ε • u
  have hdot_x : ∀ j : F, P.normal j ⬝ᵥ x = P.normal j ⬝ᵥ y + ε * (P.normal j ⬝ᵥ u) := fun j ↦ by
    simp [x, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  have hx_lt : ∀ j : F, j ≠ i → P.normal j ⬝ᵥ x < P.bound j := by
    intro j hji
    rw [hdot_x j]
    by_cases hjS : j ∈ S
    · have h1 : P.normal j ⬝ᵥ y = P.bound j := mem_activeFacets_iff.mp hjS
      have h2 : P.normal j ⬝ᵥ u = -1 := by simpa [hji] using hu ⟨j, hjS⟩
      rw [h1, h2]; linarith
    · have hle_d := hδ_le j hjS
      have habs_le : |P.normal j ⬝ᵥ u| < denom := by
        have h1 : |P.normal j ⬝ᵥ u| ≤ ∑ k : F, |P.normal k ⬝ᵥ u| :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (P.normal k ⬝ᵥ u)) (mem_univ j)
        dsimp only [denom]; linarith
      have hmul_lt : ε * (P.normal j ⬝ᵥ u) < δ := by
        have h1 : ε * (P.normal j ⬝ᵥ u) ≤ ε * |P.normal j ⬝ᵥ u| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        have h2 : ε * |P.normal j ⬝ᵥ u| < ε * denom := mul_lt_mul_of_pos_left habs_le hε_pos
        have h3 : ε * denom = δ / 2 := by dsimp only [ε]; field_simp
        linarith
      linarith
  have hx_i : P.normal i ⬝ᵥ x = P.bound i := by
    rw [hdot_x i, mem_activeFacets_iff.mp hiS]
    have h2 : P.normal i ⬝ᵥ u = 0 := by simpa using hu ⟨i, hiS⟩
    rw [h2]; ring
  refine ⟨x, mem_carrier_iff.mpr fun j ↦
    (eq_or_ne j i).elim (fun h ↦ h ▸ hx_i.le) (fun h ↦ (hx_lt j h).le), ?_⟩
  ext j
  simp only [mem_activeFacets_iff, mem_singleton]
  exact ⟨fun h ↦ by_contra fun hne ↦ (hx_lt j hne).ne h, fun h ↦ h ▸ hx_i⟩

/-- **Ray-pushing lemma**: in a bounded $H$-polytope `P`, moving from `y ∈ P.carrier` along a
nonzero direction `u` orthogonal to `S ⊆ P.activeFacets y` and non-expanding on `P.activeFacets y`
hits a new facet `j ∉ P.activeFacets y` at some positive step `s > 0` while keeping `S` active. -/
theorem ray_push_preserve_set {F : Type*} [Fintype F] {d : ℕ} {P : GeomHPolytope F d}
    (hbd : Bornology.IsBounded P.carrier) {y : Fin d → ℝ} (hy : y ∈ P.carrier)
    {S : Finset F} (hS : S ⊆ P.activeFacets y) {u : Fin d → ℝ} (hu_ne : u ≠ 0)
    (huS : ∀ f ∈ S, P.normal f ⬝ᵥ u = 0)
    (huA : ∀ f ∈ P.activeFacets y, P.normal f ⬝ᵥ u ≤ 0) :
    ∃ (s : ℝ), 0 < s ∧ ∃ j ∉ P.activeFacets y,
      y + s • u ∈ P.carrier ∧
      S ⊆ P.activeFacets (y + s • u) ∧
      j ∈ P.activeFacets (y + s • u) := by
  classical
  have hdot_ray : ∀ (s : ℝ) (f : F),
      P.normal f ⬝ᵥ (y + s • u) = P.normal f ⬝ᵥ y + s * (P.normal f ⬝ᵥ u) := fun s f ↦ by
    simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  let J : Finset F := Finset.univ.filter fun f ↦ 0 < P.normal f ⬝ᵥ u
  have hJne : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ f : F, P.normal f ⬝ᵥ u ≤ 0 := fun f ↦ by
      by_contra hpos
      exact notMem_empty f (hemp ▸ mem_filter.mpr ⟨mem_univ f, not_le.mp hpos⟩)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp hbd
    have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let s : ℝ := (|R| + ‖y‖ + 1) / ‖u‖
    have hs_pos : 0 < s := div_pos (by positivity) hu_norm
    have hmem : y + s • u ∈ P.carrier := mem_carrier_iff.mpr fun f ↦ by
      rw [hdot_ray s f]
      have h1 : s * (P.normal f ⬝ᵥ u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le (hall f)
      linarith [mem_carrier_iff.mp hy f]
    have hnorm_le : ‖y + s • u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have htri : s * ‖u‖ - ‖y‖ ≤ ‖y + s • u‖ := by
      have h2 := norm_sub_norm_le (s • u) (-y)
      simp only [norm_smul, Real.norm_of_nonneg hs_pos.le, norm_neg, sub_neg_eq_add,
        add_comm (s • u) y] at h2
      linarith
    have hsu : s * ‖u‖ = |R| + ‖y‖ + 1 := div_mul_cancel₀ _ hu_norm.ne'
    have hRle : R ≤ |R| := le_abs_self R
    linarith
  let ratio : F → ℝ := fun f ↦ (P.bound f - P.normal f ⬝ᵥ y) / (P.normal f ⬝ᵥ u)
  let s : ℝ := (J.image ratio).min' (hJne.image ratio)
  obtain ⟨j, hjJ, hj_eq⟩ := mem_image.mp (Finset.min'_mem (J.image ratio) (hJne.image ratio))
  have hj_pos : 0 < P.normal j ⬝ᵥ u := (mem_filter.mp hjJ).2
  have hj_notA : j ∉ P.activeFacets y := fun h ↦ not_lt.mpr (huA j h) hj_pos
  have hs_pos : 0 < s := by
    change 0 < (J.image ratio).min' (hJne.image ratio)
    rw [← hj_eq]
    refine div_pos ?_ hj_pos
    have hlt := lt_of_le_of_ne (mem_carrier_iff.mp hy j)
      (fun h ↦ hj_notA (mem_activeFacets_iff.mpr h))
    linarith
  refine ⟨s, hs_pos, j, hj_notA, mem_carrier_iff.mpr fun f ↦ ?_, ?_, ?_⟩
  · rw [hdot_ray s f]
    by_cases hfJ : f ∈ J
    · have hf_pos : 0 < P.normal f ⬝ᵥ u := (mem_filter.mp hfJ).2
      have hs_le : s ≤ ratio f := Finset.min'_le _ _ (mem_image.mpr ⟨f, hfJ, rfl⟩)
      have hmul : s * (P.normal f ⬝ᵥ u) ≤ P.bound f - P.normal f ⬝ᵥ y :=
        (le_div_iff₀ hf_pos).mp hs_le
      linarith
    · have hf_le : P.normal f ⬝ᵥ u ≤ 0 := by
        by_contra hpos; exact hfJ (mem_filter.mpr ⟨mem_univ f, not_le.mp hpos⟩)
      have hmul : s * (P.normal f ⬝ᵥ u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hf_le
      linarith [mem_carrier_iff.mp hy f]
  · intro f hfS
    rw [mem_activeFacets_iff, hdot_ray s f, huS f hfS, mul_zero, add_zero]
    exact mem_activeFacets_iff.mp (hS hfS)
  · rw [mem_activeFacets_iff, hdot_ray s j]
    have hs_eq : s = ratio j := hj_eq.symm
    rw [hs_eq]; dsimp only [ratio]; rw [div_mul_cancel₀ _ hj_pos.ne']; ring

/-- **Vertex attainment on nonempty faces**: if `P` is a bounded $H$-polytope in $\mathbb{R}^d$
with `(P.activeFacets y).card ≤ d` for all `y ∈ P.carrier`, then every nonempty face `P.faceSet σ`
contains a vertex `w` with `(P.activeFacets w).card = d`. -/
theorem exists_max_active_vertex_of_card_le {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} (hbd : Bornology.IsBounded P.carrier)
    (hcard_le : ∀ y ∈ P.carrier, (P.activeFacets y).card ≤ d)
    {σ : Finset F} (hσ : (P.faceSet σ).Nonempty) :
    ∃ w ∈ P.faceSet σ, (P.activeFacets w).card = d := by
  classical
  obtain ⟨y₀, hy₀⟩ := hσ
  suffices ∀ k : ℕ, ∀ y ∈ P.faceSet σ, d - (P.activeFacets y).card = k →
      ∃ w ∈ P.faceSet σ, (P.activeFacets w).card = d by
    exact this (d - (P.activeFacets y₀).card) y₀ hy₀ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y hy hk
    have hyP : y ∈ P.carrier := (mem_faceSet_iff.mp hy).1
    have hle := hcard_le y hyP
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨y, hy, heq⟩
    · let T := P.activeFacets y
      let L : (Fin d → ℝ) →ₗ[ℝ] (T → ℝ) :=
        { toFun := fun u f ↦ P.normal f.val ⬝ᵥ u
          map_add' := fun u₁ u₂ ↦ by ext f; exact dotProduct_add (P.normal f.val) u₁ u₂
          map_smul' := fun r u ↦ by ext f; simp [dotProduct_smul] }
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hbot
        have hrank := LinearMap.finrank_range_add_finrank_ker L
        rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrank
        have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ (P.activeFacets y).card := by
          have h1 := Submodule.finrank_le (LinearMap.range L)
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
          exact h1
        omega
      obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have huT : ∀ f ∈ T, P.normal f ⬝ᵥ u = 0 := fun f hf ↦ by
        have h0 := congrFun (LinearMap.mem_ker.mp hu_ker) ⟨f, hf⟩
        simpa [L] using h0
      obtain ⟨s, _, j, hjT, hy'P, hTsub, hjA⟩ :=
        ray_push_preserve_set hbd hyP Subset.rfl hu_ne huT (fun f hf ↦ (huT f hf).le)
      have hσ_sub : σ ⊆ T := (subset_activeFacets_iff_mem_faceSet hyP).mpr hy
      have hy'_face : y + s • u ∈ P.faceSet σ :=
        (subset_activeFacets_iff_mem_faceSet hy'P).mp (hσ_sub.trans hTsub)
      have hcard_gt : (P.activeFacets y).card < (P.activeFacets (y + s • u)).card := by
        have hsub : insert j T ⊆ P.activeFacets (y + s • u) :=
          Finset.insert_subset_iff.mpr ⟨hjA, hTsub⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hjT] at hc
        exact Nat.lt_of_succ_le hc
      have hle' := hcard_le (y + s • u) hy'P
      exact ih (d - (P.activeFacets (y + s • u)).card) (by omega) (y + s • u) hy'_face rfl

end Primitives

/-! ### 2. Polar dual of the cyclic polytope on the moment curve -/

section MomentCurveDual

/-- Barycenter of the moment-curve points `(t i, (t i)^2, ..., (t i)^D)` in $\mathbb{R}^D$. -/
noncomputable def mcCenter {D n : ℕ} (t : Fin n → ℝ) : Fin D → ℝ :=
  fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (t i) ^ (j.val + 1)

/-- Coordinate formula for `PaperLib.SimplePolytope.mcCenter`. -/
theorem mcCenter_eq {D n : ℕ} (t : Fin n → ℝ) :
    mcCenter (D := D) t = fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (t i) ^ (j.val + 1) := by
  rfl

/-- The polar dual $H$-polytope of the centered cyclic polytope on `t : Fin n → ℝ` in
$\mathbb{R}^D$: facet `i` has outer normal `γ(t i) - mcCenter t` and bound `1`. -/
noncomputable def mcDual {D n : ℕ} (t : Fin n → ℝ) : GeomHPolytope (Fin n) D where
  normal i j := (t i) ^ (j.val + 1) - mcCenter (D := D) t j
  bound _ := 1

/-- Outer normal formula for `PaperLib.SimplePolytope.mcDual`. -/
@[simp]
theorem mcDual_normal {D n : ℕ} (t : Fin n → ℝ) (i : Fin n) (j : Fin D) :
    (mcDual (D := D) t).normal i j = (t i) ^ (j.val + 1) - mcCenter (D := D) t j := by
  rfl

/-- Half-space bound formula for `PaperLib.SimplePolytope.mcDual`. -/
@[simp]
theorem mcDual_bound {D n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    (mcDual (D := D) t).bound i = 1 := by
  rfl

private lemma sum_mcDual_normal {D n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ) :
    ∑ i : Fin n, (mcDual (D := D) t).normal i = 0 := by
  ext j
  simp only [mcDual_normal, mcCenter_eq, Finset.sum_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

private lemma poly_eq_zero_of_eval_on_card {D n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    {S : Finset (Fin n)} (hScard : D + 1 ≤ S.card) {c₀ : ℝ} {c : Fin D → ℝ}
    (heval : ∀ i ∈ S, c₀ + ∑ j : Fin D, c j * (t i) ^ (j.val + 1) = 0) :
    c₀ = 0 ∧ c = 0 := by
  let Q : Polynomial ℝ :=
    Polynomial.C c₀ + ∑ j : Fin D, Polynomial.C (c j) * Polynomial.X ^ (j.val + 1)
  have hQ_eval : ∀ x : ℝ, Q.eval x = c₀ + ∑ j : Fin D, c j * x ^ (j.val + 1) := fun x ↦ by
    have h1 : Q.eval x = Polynomial.evalRingHom x Q := rfl
    rw [h1]; dsimp only [Q]
    rw [map_add, map_sum]
    simp
  have hQ_deg : Q.natDegree ≤ D := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    rw [ite_eq_right_iff.mpr (by omega), zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by have := j.isLt; omega)
  have hQ_zero : Q = 0 := by
    by_contra hne
    have hroots : S.image t ⊆ Q.roots.toFinset := by
      intro x hx
      obtain ⟨i, hiS, rfl⟩ := mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, hQ_eval]
      exact heval i hiS
    have h1 : (S.image t).card ≤ Q.roots.card :=
      (Finset.card_le_card hroots).trans (Multiset.toFinset_card_le _)
    have h2 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    rw [Finset.card_image_of_injective _ ht.injective] at h1
    omega
  constructor
  · have h0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hQ_zero
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h0
    have hz : ∑ j : Fin D, (if (0 : ℕ) = j.val + 1 then c j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)
    linarith
  · ext j
    have hj := congrArg (fun p : Polynomial ℝ ↦ p.coeff (j.val + 1)) hQ_zero
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hj
    rw [ite_eq_right_iff.mpr (by omega), zero_add] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro k _ hkj
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hkj
    · intro h; exact absurd (mem_univ j) h

/-- Every point `y : Fin D → ℝ` activates at most `D` facets of `mcDual t`. -/
theorem card_activeFacets_mcDual_le {D n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    {y : Fin D → ℝ} : ((mcDual (D := D) t).activeFacets y).card ≤ D := by
  by_contra hgt
  have hcard : D + 1 ≤ ((mcDual (D := D) t).activeFacets y).card := by omega
  have heval : ∀ i ∈ (mcDual (D := D) t).activeFacets y,
      (-(1 + mcCenter (D := D) t ⬝ᵥ y)) + ∑ j : Fin D, y j * (t i) ^ (j.val + 1) = 0 := by
    intro i hi
    have h1 : (mcDual (D := D) t).normal i ⬝ᵥ y = 1 := by simpa using mem_activeFacets_iff.mp hi
    have h2 : (mcDual (D := D) t).normal i ⬝ᵥ y =
        (∑ j : Fin D, y j * (t i) ^ (j.val + 1)) - mcCenter (D := D) t ⬝ᵥ y := by
      simp only [mcDual_normal, dotProduct, sub_mul, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  have ⟨hc0, hcy⟩ := poly_eq_zero_of_eval_on_card ht hcard heval
  rw [hcy] at hc0; simp at hc0

/-- The active outer normals of `mcDual t` on any nonempty face `S` are linearly independent. -/
theorem linearIndependent_mcDual_of_faceSet {D n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    {S : Finset (Fin n)} (hS : ((mcDual (D := D) t).faceSet S).Nonempty) :
    LinearIndependent ℝ (fun i : S ↦ (mcDual (D := D) t).normal i.val) := by
  obtain ⟨y, hy⟩ := hS
  obtain ⟨hyP, hyS⟩ := mem_faceSet_iff.mp hy
  have hScard : S.card ≤ D :=
    (Finset.card_le_card ((subset_activeFacets_iff_mem_faceSet hyP).mpr hy)).trans
      (card_activeFacets_mcDual_le ht)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcsum : ∑ i : S, c i = 0 := by
    have hdot : (∑ i : S, c i • (mcDual (D := D) t).normal i.val) ⬝ᵥ y = 0 := by rw [hc]; simp
    have hexp : (∑ i : S, c i • (mcDual (D := D) t).normal i.val) ⬝ᵥ y =
        ∑ i : S, c i * ((mcDual (D := D) t).normal i.val ⬝ᵥ y) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hexp] at hdot
    have hone : ∑ i : S, c i * ((mcDual (D := D) t).normal i.val ⬝ᵥ y) = ∑ i : S, c i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hyS i.val i.property]; simp
    linarith
  have hmom : ∀ j : Fin D, ∑ i : S, c i * (t i.val) ^ (j.val + 1) = 0 := fun j ↦ by
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mcDual_normal, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hcsum, zero_mul, sub_zero, Pi.zero_apply] at hj
    exact hj
  intro i₀
  let L : Polynomial ℝ := ∏ i ∈ S.erase i₀.val, (Polynomial.X - Polynomial.C (t i))
  have hL_deg : L.natDegree < D := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem i₀.property]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀.val, i₀.property⟩
    omega
  have hL_eval : ∀ x : ℝ, L.eval x =
      L.coeff 0 + ∑ j : Fin D, L.coeff (j.val + 1) * x ^ (j.val + 1) :=
    fun x ↦ by
      have hev := Polynomial.eval_eq_sum_range' (p := L) (n := D + 1) (by omega) x
      rw [hev, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ L.coeff (r + 1) * x ^ (r + 1))]
  have hsum_L : ∑ i : S, c i * L.eval (t i.val) = 0 := by
    calc ∑ i : S, c i * L.eval (t i.val)
        = ∑ i : S, (c i * L.coeff 0 +
            ∑ j : Fin D, L.coeff (j.val + 1) * (c i * (t i.val) ^ (j.val + 1))) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hL_eval (t i.val), mul_add, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : S, c i) * L.coeff 0 +
            ∑ j : Fin D, L.coeff (j.val + 1) * (∑ i : S, c i * (t i.val) ^ (j.val + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
      _ = 0 := by
          rw [hcsum, zero_mul, zero_add]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hmom j, mul_zero]
  have hsingle : ∑ i : S, c i * L.eval (t i.val) = c i₀ * L.eval (t i₀.val) := by
    rw [Finset.sum_eq_single i₀]
    · intro i _ hne
      have hmem : i.val ∈ S.erase i₀.val := mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), i.property⟩
      have h0 : L.eval (t i.val) = 0 := by
        simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero hmem (sub_self _)
      rw [h0, mul_zero]
    · intro h; exact absurd (mem_univ i₀) h
  have hL_ne : L.eval (t i₀.val) ≠ 0 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (ht.injective.ne (mem_erase.mp hj).1.symm)
  exact (mul_eq_zero.mp (hsingle.symm.trans hsum_L)).resolve_right hL_ne

/-- The polar dual `(mcDual t).carrier` is bounded whenever `D + 1 ≤ n`. -/
theorem isBounded_mcDual {D n : ℕ} (hn : D + 1 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t) :
    Bornology.IsBounded (mcDual (D := D) t).carrier := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  let gfn : (Fin D → ℝ) → ℝ := fun u ↦ (Finset.univ.image fun i : Fin n ↦
    (mcDual (D := D) t).normal i ⬝ᵥ u).max' (hne.image _)
  have hg_cont : Continuous gfn := by
    have hrec : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
        Continuous (fun u : Fin D → ℝ ↦
          (s.image fun i ↦ (mcDual (D := D) t).normal i ⬝ᵥ u).max' (hs.image _)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd rfl hs.ne_empty
      | insert a s ha ih =>
        intro hs_ins
        let L : (Fin D → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun u ↦ (mcDual (D := D) t).normal a ⬝ᵥ u
            map_add' := fun x y ↦ dotProduct_add _ x y
            map_smul' := fun r x ↦ by simp [dotProduct_smul] }
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · convert L.continuous_of_finiteDimensional using 1
          ext u; simp [L]
        · convert L.continuous_of_finiteDimensional.max (ih hsne) using 1
          ext u
          have h1 : (insert a s).image (fun i ↦ (mcDual (D := D) t).normal i ⬝ᵥ u) =
              insert ((mcDual (D := D) t).normal a ⬝ᵥ u)
                (s.image fun i ↦ (mcDual (D := D) t).normal i ⬝ᵥ u) := Finset.image_insert ..
          have hmax : (insert ((mcDual (D := D) t).normal a ⬝ᵥ u)
              (s.image fun i ↦ (mcDual (D := D) t).normal i ⬝ᵥ u)).max'
                (Finset.insert_nonempty _ _) =
              max ((mcDual (D := D) t).normal a ⬝ᵥ u)
                ((s.image fun i ↦ (mcDual (D := D) t).normal i ⬝ᵥ u).max' (hsne.image _)) := by
            refine le_antisymm ?_ ?_
            · refine Finset.max'_le _ _ _ fun r hr ↦ ?_
              rcases mem_insert.mp hr with rfl | hrs
              · exact le_max_left _ _
              · exact le_trans (Finset.le_max' _ _ hrs) (le_max_right _ _)
            · refine max_le (Finset.le_max' _ _ (mem_insert_self _ _)) ?_
              exact Finset.le_max' _ _ (mem_insert_of_mem (Finset.max'_mem _ (hsne.image _)))
          simpa [h1, L] using hmax
    exact hrec Finset.univ hne
  have hg_pos : ∀ u : Fin D → ℝ, u ≠ 0 → 0 < gfn u := by
    intro u hu
    by_contra hle
    have hall_le : ∀ i : Fin n, (mcDual (D := D) t).normal i ⬝ᵥ u ≤ 0 := fun i ↦
      (Finset.le_max' _ _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)).trans (not_lt.mp hle)
    have hsum0 : ∑ i : Fin n, (mcDual (D := D) t).normal i ⬝ᵥ u = 0 := by
      have h1 : (∑ i : Fin n, (mcDual (D := D) t).normal i) ⬝ᵥ u =
          ∑ i : Fin n, (mcDual (D := D) t).normal i ⬝ᵥ u := by
        simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [← h1, sum_mcDual_normal (by omega) t, zero_dotProduct]
    have hall_eq : ∀ i : Fin n, (mcDual (D := D) t).normal i ⬝ᵥ u = 0 := fun i ↦ by
      by_contra hne0
      have hlt : (mcDual (D := D) t).normal i ⬝ᵥ u < 0 := lt_of_le_of_ne (hall_le i) hne0
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j ↦ (mcDual (D := D) t).normal j ⬝ᵥ u) (mem_univ i)
      have hrest : ∑ j ∈ Finset.univ.erase i, (mcDual (D := D) t).normal j ⬝ᵥ u ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ hall_le j
      linarith
    have heval : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (-(mcCenter (D := D) t ⬝ᵥ u)) + ∑ j : Fin D, u j * (t i) ^ (j.val + 1) = 0 := by
      intro i _
      have h1 := hall_eq i
      have h2 : (mcDual (D := D) t).normal i ⬝ᵥ u =
          (∑ j : Fin D, u j * (t i) ^ (j.val + 1)) - mcCenter (D := D) t ⬝ᵥ u := by
        simp only [mcDual_normal, dotProduct, sub_mul, Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    exact hu (poly_eq_zero_of_eval_on_card ht (by simpa using hn) heval).2
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 0 → ℝ)]
    exact ⟨1, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩
  · have hS_comp : IsCompact (Metric.sphere (0 : Fin D → ℝ) 1) := isCompact_sphere 0 1
    have hS_ne : (Metric.sphere (0 : Fin D → ℝ) 1).Nonempty :=
      ⟨Pi.single ⟨0, hD_pos⟩ 1, by simp [Pi.norm_single]⟩
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.continuousOn
    have hδ_pos : 0 < gfn u₀ := hg_pos u₀ (fun h ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h, norm_zero] at hu₀S; norm_num at hu₀S)
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin D → ℝ)]
    refine ⟨(gfn u₀)⁻¹, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; exact inv_nonneg.mpr hδ_pos.le
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : Fin D → ℝ := ‖x‖⁻¹ • x
      have huS : u ∈ Metric.sphere (0 : Fin D → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
      have hgu_ge : gfn u₀ ≤ gfn u := hu₀_min huS
      have hgu_le : gfn u ≤ ‖x‖⁻¹ := by
        dsimp only [gfn]
        refine Finset.max'_le _ _ _ fun r hr ↦ ?_
        obtain ⟨i, _, rfl⟩ := mem_image.mp hr
        have hdot : (mcDual (D := D) t).normal i ⬝ᵥ u =
            ‖x‖⁻¹ * ((mcDual (D := D) t).normal i ⬝ᵥ x) := by
          simp [u, dotProduct, Finset.mul_sum, mul_left_comm]
        rw [hdot]
        have hxi : (mcDual (D := D) t).normal i ⬝ᵥ x ≤ 1 := by
          simpa using mem_carrier_iff.mp hx i
        calc ‖x‖⁻¹ * ((mcDual (D := D) t).normal i ⬝ᵥ x)
            ≤ ‖x‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hxi (inv_nonneg.mpr hxn.le)
          _ = ‖x‖⁻¹ := mul_one _
      have hmul : gfn u₀ * ‖x‖ ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_right (hgu_ge.trans hgu_le) hxn.le
        rwa [inv_mul_cancel₀ hxn.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul, mul_one] at h2

/-- Every Gale-even `D`-subset `F` of `Fin n` is realized as the active facet set of a vertex
`w` of `mcDual t` whenever `D + 1 ≤ n` and `ht : StrictMono t`, with an explicit affine formula
for `(y - mcCenter t) ⬝ᵥ w` in terms of `facetPoly t F` and a positive scaling factor `0 < s`. -/
theorem exists_mcDual_vertex_of_isGaleEven {D n : ℕ} (hn : D + 1 ≤ n)
    {t : Fin n → ℝ} (ht : StrictMono t) {F : Finset (Fin n)} (hcard : F.card = D)
    (hgale : IsGaleEvenSubset F) :
    let P := facetPoly t F
    ∃ (w : Fin D → ℝ) (s : ℝ),
      0 < s ∧
      w ∈ (mcDual (D := D) t).carrier ∧
      (mcDual (D := D) t).activeFacets w = F ∧
      (IsUpperGaleEven F → ∀ y : Fin D → ℝ,
        (y - mcCenter (D := D) t) ⬝ᵥ w =
          1 + s⁻¹ * ((∑ j : Fin D, P.coeff (j.val + 1) * y j) + P.coeff 0)) ∧
      (¬ IsUpperGaleEven F → ∀ y : Fin D → ℝ,
        (y - mcCenter (D := D) t) ⬝ᵥ w =
          1 - s⁻¹ * ((∑ j : Fin D, P.coeff (j.val + 1) * y j) + P.coeff 0)) := by
  classical
  intro P
  have hP_deg : P.natDegree = D := by rw [natDegree_facetPoly, hcard]
  have hP_eval : ∀ x : ℝ, (∑ j : Fin D, P.coeff (j.val + 1) * x ^ (j.val + 1)) + P.coeff 0 =
      P.eval x := fun x ↦ by
    have hev := Polynomial.eval_eq_sum_range' (p := P) (n := D + 1) (by omega) x
    rw [hev, Finset.sum_range_succ', pow_zero, mul_one]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ P.coeff (r + 1) * x ^ (r + 1))]
  let σ₀ : ℝ := if IsUpperGaleEven F then 1 else -1
  have hσ₀_neg : ∀ i ∉ F, σ₀ * P.eval (t i) < 0 := fun i hi ↦ by
    dsimp only [σ₀]; split_ifs with hU
    · rw [one_mul]; exact eval_facetPoly_neg_of_isUpperGaleEven ht hU hi
    · rw [neg_one_mul, neg_lt_zero]
      exact eval_facetPoly_pos_of_not_isUpperGaleEven ht hgale hU hi
  have hnot_ex : ∃ i₀ : Fin n, i₀ ∉ F := by
    by_contra h; push Not at h
    have hc := congrArg Finset.card (Finset.eq_univ_of_forall h)
    rw [hcard, Finset.card_fin] at hc; omega
  obtain ⟨i₀, hi₀⟩ := hnot_ex
  let L₀ : (Fin D → ℝ) → ℝ := fun y ↦
    σ₀ * ((∑ j : Fin D, P.coeff (j.val + 1) * y j) + P.coeff 0)
  have hL₀_o : L₀ (mcCenter (D := D) t) = (n : ℝ)⁻¹ * ∑ i : Fin n, σ₀ * P.eval (t i) := by
    dsimp only [L₀]; rw [mcCenter_eq]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum1 :
        ∑ j : Fin D, P.coeff (j.val + 1) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (t i) ^ (j.val + 1)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin D, P.coeff (j.val + 1) * (t i) ^ (j.val + 1) := by
      calc ∑ j : Fin D, P.coeff (j.val + 1) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (t i) ^ (j.val + 1))
          = ∑ j : Fin D, ∑ i : Fin n, (n : ℝ)⁻¹ * (P.coeff (j.val + 1) * (t i) ^ (j.val + 1)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin n, ∑ j : Fin D, (n : ℝ)⁻¹ * (P.coeff (j.val + 1) * (t i) ^ (j.val + 1)) :=
            Finset.sum_comm
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin D, P.coeff (j.val + 1) * (t i) ^ (j.val + 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    have hc0 : P.coeff 0 = (n : ℝ)⁻¹ * ∑ _i : Fin n, P.coeff 0 := by
      simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn0]
    rw [hsum1, hc0, ← mul_add, ← Finset.sum_add_distrib]
    simp_rw [hP_eval]
    rw [← mul_assoc, mul_comm σ₀, mul_assoc, Finset.mul_sum]
  have hL₀_o_neg : L₀ (mcCenter (D := D) t) < 0 := by
    rw [hL₀_o]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) ?_
    have hle : ∀ i : Fin n, σ₀ * P.eval (t i) ≤ 0 := fun i ↦ by
      by_cases hi : i ∈ F
      · rw [eval_facetPoly_eq_zero_of_mem t hi, mul_zero]
      · exact (hσ₀_neg i hi).le
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ σ₀ * P.eval (t i)) (mem_univ i₀)
    have hrest : ∑ i ∈ Finset.univ.erase i₀, σ₀ * P.eval (t i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hle i
    linarith [hσ₀_neg i₀ hi₀]
  let s : ℝ := -L₀ (mcCenter (D := D) t)
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  let w : Fin D → ℝ := fun j ↦ s⁻¹ * (σ₀ * P.coeff (j.val + 1))
  have hform₀ : ∀ y : Fin D → ℝ,
      (y - mcCenter (D := D) t) ⬝ᵥ w = 1 + s⁻¹ * L₀ y := fun y ↦ by
    have h1 : (y - mcCenter (D := D) t) ⬝ᵥ w = s⁻¹ * (L₀ y - L₀ (mcCenter (D := D) t)) := by
      have hdiff : L₀ y - L₀ (mcCenter (D := D) t) =
          ∑ j : Fin D, (y j - mcCenter (D := D) t j) * (σ₀ * P.coeff (j.val + 1)) := by
        dsimp only [L₀]
        rw [mul_add, mul_add, add_sub_add_right_eq_sub, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply, w]; ring
    have hs_def : L₀ (mcCenter (D := D) t) = -s := by dsimp only [s]; ring
    rw [h1, hs_def, sub_neg_eq_add, mul_add, inv_mul_cancel₀ hs_pos.ne', add_comm]
  have hdot_i : ∀ i : Fin n,
      (mcDual (D := D) t).normal i ⬝ᵥ w = 1 + s⁻¹ * (σ₀ * P.eval (t i)) := by
    intro i
    have h := hform₀ (fun j ↦ (t i) ^ (j.val + 1))
    have hnorm : (fun j : Fin D ↦ (t i) ^ (j.val + 1)) - mcCenter (D := D) t =
        (mcDual (D := D) t).normal i := by ext j; simp
    rw [hnorm] at h
    rw [h]; dsimp only [L₀]; rw [hP_eval]
  have hwP : w ∈ (mcDual (D := D) t).carrier := mem_carrier_iff.mpr fun i ↦ by
    rw [mcDual_bound, hdot_i i]
    by_cases hi : i ∈ F
    · rw [eval_facetPoly_eq_zero_of_mem t hi, mul_zero, mul_zero, add_zero]
    · have := mul_neg_of_pos_of_neg (inv_pos.mpr hs_pos) (hσ₀_neg i hi); linarith
  have hwA : (mcDual (D := D) t).activeFacets w = F := by
    ext i
    rw [mem_activeFacets_iff, mcDual_bound, hdot_i i]
    constructor
    · intro heq; by_contra hi
      have := mul_neg_of_pos_of_neg (inv_pos.mpr hs_pos) (hσ₀_neg i hi); linarith
    · intro hi; rw [eval_facetPoly_eq_zero_of_mem t hi, mul_zero, mul_zero, add_zero]
  refine ⟨w, s, hs_pos, hwP, hwA, ?_, ?_⟩
  · intro hU y
    rw [hform₀ y]; dsimp only [L₀, σ₀]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hU h, one_mul]
  · intro hnotU y
    rw [hform₀ y]; dsimp only [L₀, σ₀]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotU]; ring

/-- The active facet set of any `D`-facet vertex of `mcDual t` satisfies Gale's evenness
condition. -/
theorem isGaleEvenSubset_of_mcDual_vertex {D n : ℕ} (hn : D + 1 ≤ n)
    {t : Fin n → ℝ} (ht : StrictMono t) {y : Fin D → ℝ}
    (hy : y ∈ (mcDual (D := D) t).carrier)
    (hcard : ((mcDual (D := D) t).activeFacets y).card = D) :
    IsGaleEvenSubset ((mcDual (D := D) t).activeFacets y) := by
  let F := (mcDual (D := D) t).activeFacets y
  let Q : Polynomial ℝ :=
    Polynomial.C (1 + mcCenter (D := D) t ⬝ᵥ y) -
      ∑ j : Fin D, Polynomial.C (y j) * Polynomial.X ^ (j.val + 1)
  have hQ_eval : ∀ i : Fin n, Q.eval (t i) = 1 - (mcDual (D := D) t).normal i ⬝ᵥ y := fun i ↦ by
    have hev : Q.eval (t i) =
        1 + mcCenter (D := D) t ⬝ᵥ y - ∑ j : Fin D, y j * (t i) ^ (j.val + 1) := by
      have h1 : Q.eval (t i) = Polynomial.evalRingHom (t i) Q := rfl
      rw [h1]; dsimp only [Q]
      rw [map_sub, map_sum]
      simp
    have hdot : (mcDual (D := D) t).normal i ⬝ᵥ y =
        (∑ j : Fin D, y j * (t i) ^ (j.val + 1)) - mcCenter (D := D) t ⬝ᵥ y := by
      simp only [mcDual_normal, dotProduct, sub_mul, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  have hQ_deg : Q.natDegree ≤ D := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    rw [ite_eq_right_iff.mpr (by omega), zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by have := j.isLt; omega)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hall : ∀ i : Fin n, i ∈ F := fun i ↦ by
      rw [mem_activeFacets_iff, mcDual_bound]
      have hi := hQ_eval i; rw [h0, Polynomial.eval_zero] at hi; linarith
    have hc := congrArg Finset.card (Finset.eq_univ_of_forall hall)
    rw [hcard, Finset.card_fin] at hc; omega
  have hdvd : facetPoly t F ∣ Q := by
    rw [facetPoly_eq]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C ht.injective hab
    · intro i hi
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hQ_eval i]
      have hact : (mcDual (D := D) t).normal i ⬝ᵥ y = 1 := by simpa using mem_activeFacets_iff.mp hi
      linarith
  obtain ⟨R, hQR⟩ := hdvd
  have hR_ne : R ≠ 0 := fun h ↦ hQ_ne (by rw [hQR, h, mul_zero])
  have hP_ne : facetPoly t F ≠ 0 := (monic_facetPoly t F).ne_zero
  have hR_deg : R.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul hP_ne hR_ne
    rw [← hQR, natDegree_facetPoly, hcard] at hmul_deg
    omega
  have hR_const : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
  let c : ℝ := R.coeff 0
  have hQ_eq : ∀ x : ℝ, Q.eval x = c * (facetPoly t F).eval x := fun x ↦ by
    rw [hQR, hR_const, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rw [isGaleEvenSubset_iff]
  intro u hu v hv huv
  have hu' : u ∉ F := mem_compl.mp hu
  have hv' : v ∉ F := mem_compl.mp hv
  have hQu_pos : 0 < Q.eval (t u) := by
    rw [hQ_eval u]
    have hle : (mcDual (D := D) t).normal u ⬝ᵥ y ≤ 1 := by simpa using mem_carrier_iff.mp hy u
    have hne : (mcDual (D := D) t).normal u ⬝ᵥ y ≠ 1 := fun h ↦
      hu' (mem_activeFacets_iff.mpr (by simpa using h))
    linarith [lt_of_le_of_ne hle hne]
  have hQv_pos : 0 < Q.eval (t v) := by
    rw [hQ_eval v]
    have hle : (mcDual (D := D) t).normal v ⬝ᵥ y ≤ 1 := by simpa using mem_carrier_iff.mp hy v
    have hne : (mcDual (D := D) t).normal v ⬝ᵥ y ≠ 1 := fun h ↦
      hv' (mem_activeFacets_iff.mpr (by simpa using h))
    linarith [lt_of_le_of_ne hle hne]
  have hprod_pos : 0 < (facetPoly t F).eval (t u) * (facetPoly t F).eval (t v) := by
    rw [hQ_eq (t u)] at hQu_pos
    rw [hQ_eq (t v)] at hQv_pos
    have hc_ne : c ≠ 0 := fun h ↦ by rw [h, zero_mul] at hQu_pos; exact lt_irrefl 0 hQu_pos
    have hc2 : 0 < c * c := mul_self_pos.mpr hc_ne
    have hmul : 0 < (c * c) * ((facetPoly t F).eval (t u) * (facetPoly t F).eval (t v)) := by
      have : (c * c) * ((facetPoly t F).eval (t u) * (facetPoly t F).eval (t v)) =
          (c * (facetPoly t F).eval (t u)) * (c * (facetPoly t F).eval (t v)) := by ring
      rw [this]; exact mul_pos hQu_pos hQv_pos
    exact pos_of_mul_pos_right hmul hc2.le
  have hsign : ∀ w ∉ F, 0 < (-1 : ℝ) ^ (F.filter (w < ·)).card * (facetPoly t F).eval (t w) := by
    intro w hw
    rw [eval_facetPoly]
    have hsplit : F = F.filter (· < w) ∪ F.filter (w < ·) := by
      ext k; simp only [mem_union, mem_filter]
      constructor
      · intro hk
        rcases lt_trichotomy k w with hkw | rfl | hwk
        · exact Or.inl ⟨hk, hkw⟩
        · exact absurd hk hw
        · exact Or.inr ⟨hk, hwk⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hdisj : Disjoint (F.filter (· < w)) (F.filter (w < ·)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [show ∏ k ∈ F, (t w - t k) =
        (∏ k ∈ F.filter (· < w), (t w - t k)) * ∏ k ∈ F.filter (w < ·), (t w - t k) by
      rw [← Finset.prod_union hdisj, ← hsplit]]
    have hneg : (-1 : ℝ) ^ (F.filter (w < ·)).card * ∏ k ∈ F.filter (w < ·), (t w - t k) =
        ∏ k ∈ F.filter (w < ·), (t k - t w) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ (F.filter (w < ·)).card), mul_assoc, hneg]
    exact mul_pos
      (Finset.prod_pos fun k hk ↦ sub_pos.mpr (ht (mem_filter.mp hk).2))
      (Finset.prod_pos fun k hk ↦ sub_pos.mpr (ht (mem_filter.mp hk).2))
  have hcomb : 0 < (-1 : ℝ) ^ ((F.filter (u < ·)).card + (F.filter (v < ·)).card) := by
    have h1 := mul_pos (hsign u hu') (hsign v hv')
    have h2 : ((-1 : ℝ) ^ (F.filter (u < ·)).card * (facetPoly t F).eval (t u)) *
        ((-1 : ℝ) ^ (F.filter (v < ·)).card * (facetPoly t F).eval (t v)) =
        (-1 : ℝ) ^ ((F.filter (u < ·)).card + (F.filter (v < ·)).card) *
          ((facetPoly t F).eval (t u) * (facetPoly t F).eval (t v)) := by
      rw [pow_add]; ring
    rw [h2] at h1
    exact pos_of_mul_pos_left h1 hprod_pos.le
  have hsplit_uv : F.filter (u < ·) = (F.filter fun k ↦ u < k ∧ k < v) ∪ F.filter (v < ·) := by
    ext k; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hkF, huk⟩
      rcases lt_trichotomy k v with hkv | rfl | hvk
      · exact Or.inl ⟨hkF, huk, hkv⟩
      · exact absurd hkF hv'
      · exact Or.inr ⟨hkF, hvk⟩
    · rintro (⟨hkF, huk, _⟩ | ⟨hkF, hvk⟩)
      · exact ⟨hkF, huk⟩
      · exact ⟨hkF, huv.trans hvk⟩
  have hdisj_uv : Disjoint (F.filter fun k ↦ u < k ∧ k < v) (F.filter (v < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
  have hcard_uv : (F.filter (u < ·)).card =
      (F.filter fun k ↦ u < k ∧ k < v).card + (F.filter (v < ·)).card := by
    rw [hsplit_uv, Finset.card_union_of_disjoint hdisj_uv]
  rw [hcard_uv, add_assoc, ← two_mul, pow_add, pow_mul] at hcomb
  norm_num at hcomb
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hcomb
  linarith

/-- A vertex of `mcDual t` is uniquely determined by its `D`-element active facet set `F`. -/
theorem mcDual_vertex_unique {D n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    {F : Finset (Fin n)} (hcard : F.card = D)
    {y₁ y₂ : Fin D → ℝ} (h1 : y₁ ∈ (mcDual (D := D) t).faceSet F)
    (h2 : y₂ ∈ (mcDual (D := D) t).faceSet F) : y₁ = y₂ := by
  have hli := linearIndependent_mcDual_of_faceSet ht ⟨y₁, h1⟩
  let M : (F → ℝ) →ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun c ↦ ∑ i : F, c i • (mcDual (D := D) t).normal i.val
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, mul_smul] }
  have hM_inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]; intro c hc; ext i
    exact Fintype.linearIndependent_iff.mp hli c hc i
  have hfr : Module.finrank ℝ (F → ℝ) = Module.finrank ℝ (Fin D → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun, Fintype.card_coe, hcard]
  obtain ⟨c, hc⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hM_inj (y₁ - y₂)
  have hdot : (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by
    calc (y₁ - y₂) ⬝ᵥ (y₁ - y₂)
        = (∑ i : F, c i • (mcDual (D := D) t).normal i.val) ⬝ᵥ (y₁ - y₂) := by rw [← hc]; rfl
      _ = ∑ i : F, c i * ((mcDual (D := D) t).normal i.val ⬝ᵥ (y₁ - y₂)) := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
          have hsub : (mcDual (D := D) t).normal i.val ⬝ᵥ (y₁ - y₂) =
              (mcDual (D := D) t).normal i.val ⬝ᵥ y₁ - (mcDual (D := D) t).normal i.val ⬝ᵥ y₂ :=
            dotProduct_sub _ y₁ y₂
          rw [hsub, (mem_faceSet_iff.mp h1).2 i.val i.property,
              (mem_faceSet_iff.mp h2).2 i.val i.property,
            sub_self, mul_zero]
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff (y₁ - y₂)).mp hdot)

/-- **Separating-hyperplane transfer on `mcDual`**: given strictly monotone `t : Fin n → ℝ` with
`D + 1 ≤ n`, a family `B_even` of upper Gale-even `D`-subsets, and a point `z : Fin D → ℝ` whose
facet-polynomial evaluation separates `B_even` from upper non-members and non-upper Gale-even
`D`-subsets, the centered vector `z' = z - mcCenter t` separates the corresponding vertices of
`mcDual t` across the hyperplane `z' ⬝ᵥ w = 1`. -/
theorem mcDual_z_dot_vertex_of_separating {D n : ℕ} (hn : D + 1 ≤ n)
    {t : Fin n → ℝ} (ht : StrictMono t) {z : Fin D → ℝ}
    {B_even : Finset (Finset (Fin n))} (hB_upper : ∀ F ∈ B_even, IsUpperGaleEven F)
    (hsep : ∀ F : Finset (Fin n), F.card = D → IsGaleEvenSubset F →
      let P := facetPoly t F
      let val := (∑ j : Fin D, P.coeff (j.val + 1) * z j) + P.coeff 0
      (F ∈ B_even → 0 < val) ∧
      (IsUpperGaleEven F → F ∉ B_even → val < 0) ∧
      (¬ IsUpperGaleEven F → 0 < val)) :
    let z' := z - mcCenter (D := D) t
    ∀ F : Finset (Fin n), F.card = D → IsGaleEvenSubset F →
      ∃ w : Fin D → ℝ,
        w ∈ (mcDual (D := D) t).carrier ∧
        (mcDual (D := D) t).activeFacets w = F ∧
        (F ∈ B_even → 1 < z' ⬝ᵥ w) ∧
        (F ∉ B_even → z' ⬝ᵥ w < 1) := by
  classical
  intro z' F hFcard hFgale
  obtain ⟨w, s, hs_pos, hwP, hwA, hformU, hformL⟩ :=
    exists_mcDual_vertex_of_isGaleEven hn ht hFcard hFgale
  refine ⟨w, hwP, hwA, ?_, ?_⟩
  · intro hFB
    have hU : IsUpperGaleEven F := hB_upper F hFB
    change 1 < (z - mcCenter (D := D) t) ⬝ᵥ w
    rw [hformU hU z]
    linarith [mul_pos (inv_pos.mpr hs_pos) ((hsep F hFcard hFgale).1 hFB)]
  · intro hnotFB
    change (z - mcCenter (D := D) t) ⬝ᵥ w < 1
    by_cases hU : IsUpperGaleEven F
    · rw [hformU hU z]
      linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hs_pos)
        ((hsep F hFcard hFgale).2.1 hU hnotFB)]
    · rw [hformL hU z]
      linarith [mul_pos (inv_pos.mpr hs_pos) ((hsep F hFcard hFgale).2.2 hU)]

/-- **Dual vertex separation**: for `hg : IsMacaulaySeq k g` with `1 ≤ g 1`, there exist strictly
monotone `t` and a separating vector `z'` in $\mathbb{R}^{2 k + 1}$ such that every Gale-even
`(2 * k + 1)`-subset `F` corresponds to a vertex `w` of `mcDual t` with `1 < z' ⬝ᵥ w` if `F` lies
in the Billera--Lee facet family and `z' ⬝ᵥ w < 1` otherwise. -/
theorem mcDual_z_dot_vertex {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g) (hm : 1 ≤ g 1) :
    let D := 2 * k + 1
    let m := g 1
    let n := m + 2 * k + 1
    let B_even := (macaulayOrderIdeal k g).image (blFacet (2 * k) m)
    ∃ (t : Fin n → ℝ) (z' : Fin D → ℝ),
      StrictMono t ∧
      ∀ F : Finset (Fin n), F.card = D → IsGaleEvenSubset F →
        ∃ w : Fin D → ℝ,
          w ∈ (mcDual (D := D) t).carrier ∧
          (mcDual (D := D) t).activeFacets w = F ∧
          (F ∈ B_even → 1 < z' ⬝ᵥ w) ∧
          (F ∉ B_even → z' ⬝ᵥ w < 1) := by
  intro D m n B_even
  obtain ⟨t, z, ht, hsep⟩ := exists_momentCurve_separating_blFacets hg hm
  have hB_upper : ∀ F ∈ B_even, IsUpperGaleEven F := by
    intro F hFB
    obtain ⟨e, _, rfl⟩ := mem_image.mp hFB
    exact isUpperGaleEven_blFacet_even k m e
  exact ⟨t, z - mcCenter (D := D) t, ht,
    mcDual_z_dot_vertex_of_separating (by omega) ht hB_upper hsep⟩

end MomentCurveDual

end PaperLib.SimplePolytope
