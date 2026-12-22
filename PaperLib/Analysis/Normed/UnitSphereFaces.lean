/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Maximal Convex Subsets of Unit Spheres and Exposed Dual Representations

This module develops the general theory of maximal convex subsets of the unit sphere of a normed
space (`\mathfrak{F}_E`), including existence by Zorn's lemma, closedness and nonemptiness,
antipodal duality (`F^\diamond = -F`), preservation under surjective sphere isometries
(Cheng--Dong and Tanaka), antipodal symmetry under surjective sphere isometries (Mori), and
representation by extreme points of the dual closed unit ball (Tanaka / Hatori--Oi--Shindo Togashi)
in both real and complex normed spaces.

## Main declarations

* `NormedSpace.maximalConvexSphereSubsets`: the collection of maximal convex subsets of
  `Metric.sphere (0 : E) 1`.
* `NormedSpace.exists_maximalConvexSphereSubset`: every convex subset of `Metric.sphere (0 : E) 1`
  is contained in a maximal convex subset.
* `NormedSpace.isClosed_of_mem_maximalConvexSphereSubsets`,
  `NormedSpace.nonempty_of_mem_maximalConvexSphereSubsets`,
  `NormedSpace.neg_mem_maximalConvexSphereSubsets_iff`: basic topological and symmetry
  properties of maximal convex sphere subsets.
* `NormedSpace.antipodalDual`,
  `NormedSpace.antipodalDual_eq_neg_of_mem_maximalConvexSphereSubsets`: the antipodal set
  `{y \in S(E) | \forall x \in C, dist x y = 2}` equals `-F` when `F` is a maximal convex
  subset of `S(E)`.
* `NormedSpace.sphereImage`, `NormedSpace.convexHull_sphereImage_subset_sphere`,
  `NormedSpace.sphereImage_mem_maximalConvexSphereSubsets`,
  `NormedSpace.sphereImage_neg_eq_neg`: Cheng--Dong--Tanaka invariance of maximal convex unit
  sphere subsets and Mori's negation equivariance under surjective sphere isometries.
* `NormedSpace.convex_sphere_inter_dual_eq_one_real`,
  `NormedSpace.convex_sphere_inter_dual_eq_one_complex`,
  `NormedSpace.exists_extremeDual_real`,
  `NormedSpace.exists_extremeDual_complex`: representation of every nonempty maximal convex subset
  of the unit sphere as `{x \in S(E) | p x = 1}` for an extreme point `p` of the dual closed
  unit ball.
* `NormedSpace.linftyFin2_segment_mem_maximalConvexSphereSubsets`,
  `NormedSpace.linftyFin2_singleton_notMem_maximalConvexSphereSubsets`: nontrivial witness and
  maximality sharpness example on `Fin 2 → ℝ`.

## References

* Osamu Hatori, *The Mazur–Ulam property for uniform algebras*, arXiv:2107.01515 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Set Metric
open scoped Pointwise

namespace NormedSpace

section BasicDefs

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The family of maximal convex subsets of the unit sphere `Metric.sphere (0 : E) 1`. -/
def maximalConvexSphereSubsets : Set (Set E) :=
  {F : Set E | Convex ℝ F ∧ F ⊆ sphere (0 : E) 1 ∧
    ∀ G : Set E, Convex ℝ G → G ⊆ sphere (0 : E) 1 → F ⊆ G → G = F}

theorem maximalConvexSphereSubsets_def :
    maximalConvexSphereSubsets E =
      {F : Set E | Convex ℝ F ∧ F ⊆ sphere (0 : E) 1 ∧
        ∀ G : Set E, Convex ℝ G → G ⊆ sphere (0 : E) 1 → F ⊆ G → G = F} := by
  rfl

@[simp, grind =]
theorem mem_maximalConvexSphereSubsets_iff {F : Set E} :
    F ∈ maximalConvexSphereSubsets E ↔
      Convex ℝ F ∧ F ⊆ sphere (0 : E) 1 ∧
        ∀ G : Set E, Convex ℝ G → G ⊆ sphere (0 : E) 1 → F ⊆ G → G = F := by
  exact Iff.rfl

/-- Every convex subset of the unit sphere is contained in a maximal convex subset of the unit
sphere. -/
theorem exists_maximalConvexSphereSubset {C : Set E} (hC_conv : Convex ℝ C)
    (hC_sph : C ⊆ sphere (0 : E) 1) :
    ∃ F ∈ maximalConvexSphereSubsets E, C ⊆ F := by
  let S : Set (Set E) := {G : Set E | Convex ℝ G ∧ G ⊆ sphere (0 : E) 1}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ z ∈ c, z ⊆ ub := by
    intro c hcS hc_chain ⟨_, _⟩
    refine ⟨⋃₀ c, ⟨?_, sUnion_subset fun z hz ↦ (hcS hz).2⟩, fun z hz ↦ subset_sUnion_of_mem hz⟩
    exact hc_chain.directedOn.convex_sUnion fun z hz ↦ (hcS hz).1
  obtain ⟨F, hCF, hFmax⟩ := zorn_subset_nonempty S hchain C ⟨hC_conv, hC_sph⟩
  exact ⟨F, ⟨hFmax.prop.1, hFmax.prop.2, fun G hGc hGs hFG ↦
    (hFmax.eq_of_subset ⟨hGc, hGs⟩ hFG).symm⟩, hCF⟩

end BasicDefs

section BasicProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every maximal convex subset of the unit sphere is closed. -/
theorem isClosed_of_mem_maximalConvexSphereSubsets {F : Set E}
    (hF : F ∈ maximalConvexSphereSubsets E) : IsClosed F := by
  have hcl_conv : Convex ℝ (closure F) := hF.1.closure
  have hcl_sph : closure F ⊆ sphere (0 : E) 1 := isClosed_sphere.closure_subset_iff.mpr hF.2.1
  have heq : closure F = F := hF.2.2 (closure F) hcl_conv hcl_sph subset_closure
  rw [← heq]
  exact isClosed_closure

/-- In a nontrivial real normed space, every maximal convex subset of the unit sphere is
nonempty. -/
theorem nonempty_of_mem_maximalConvexSphereSubsets [Nontrivial E] {F : Set E}
    (hF : F ∈ maximalConvexSphereSubsets E) : F.Nonempty := by
  obtain ⟨x, hx⟩ := exists_norm_eq (E := E) zero_le_one
  have hx_sph : x ∈ sphere (0 : E) 1 := by simpa [mem_sphere_zero_iff_norm] using hx
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  subst hne
  have := hF.2.2 {x} (convex_singleton x) (singleton_subset_iff.mpr hx_sph) (empty_subset _)
  exact (singleton_nonempty x).ne_empty this

/-- The negation `-F` is a maximal convex subset of the unit sphere if and only if `F` is. -/
theorem neg_mem_maximalConvexSphereSubsets_iff {F : Set E} :
    -F ∈ maximalConvexSphereSubsets E ↔ F ∈ maximalConvexSphereSubsets E := by
  have hneg :
      ∀ G : Set E, G ∈ maximalConvexSphereSubsets E → -G ∈ maximalConvexSphereSubsets E := by
    intro G hG
    refine ⟨hG.1.neg, fun x hx ↦ ?_, fun H hHc hHs hGH ↦ ?_⟩
    · rw [mem_neg] at hx
      simpa [mem_sphere_zero_iff_norm] using hG.2.1 hx
    · have hG_sub : G ⊆ -H := by
        intro x hx
        rw [mem_neg]
        exact hGH (by simpa using hx)
      have h_eq : -H = G := hG.2.2 (-H) hHc.neg (fun x hx ↦ by
        rw [mem_neg] at hx
        simpa [mem_sphere_zero_iff_norm] using hHs hx) hG_sub
      rw [← h_eq, neg_neg]
  exact ⟨fun h ↦ by simpa using hneg (-F) h, hneg F⟩

end BasicProps

section AntipodalDual

variable (E : Type*) [SeminormedAddCommGroup E]

/-- The antipodal set of a subset `C` of the unit sphere: all points `y ∈ S(E)` at distance `2`
from every `x ∈ C`. -/
def antipodalDual (C : Set E) : Set E :=
  {y ∈ sphere (0 : E) 1 | ∀ x ∈ C, dist x y = 2}

theorem antipodalDual_def (C : Set E) :
    antipodalDual E C = {y ∈ sphere (0 : E) 1 | ∀ x ∈ C, dist x y = 2} := by
  rfl

@[simp, grind =]
theorem mem_antipodalDual_iff {C : Set E} {y : E} :
    y ∈ antipodalDual E C ↔ y ∈ sphere (0 : E) 1 ∧ ∀ x ∈ C, dist x y = 2 := by
  exact Iff.rfl

end AntipodalDual

section AntipodalProp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Mori (2018), Proposition 2.3 (antipodal duality)**: for any maximal convex subset `F` of the
unit sphere, its antipodal dual `{y ∈ S(E) | ∀ x ∈ F, dist x y = 2}` equals `-F`. -/
theorem antipodalDual_eq_neg_of_mem_maximalConvexSphereSubsets {F : Set E}
    (hF : F ∈ maximalConvexSphereSubsets E) :
    antipodalDual E F = -F := by
  ext y
  rw [mem_antipodalDual_iff, mem_neg]
  constructor
  · rintro ⟨hy_sph, hdist⟩
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · have hcontr : ({-y} : Set E) = ∅ :=
        hF.2.2 {-y} (convex_singleton (-y)) (singleton_subset_iff.mpr (by
          simpa [mem_sphere_zero_iff_norm] using hy_sph)) (empty_subset _)
      exact ((singleton_nonempty (-y)).ne_empty hcontr).elim
    · let G : Set E :=
        {z : E | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ F, z = t • x + (1 - t) • (-y)}
      have hG_conv : Convex ℝ G := by
        rintro z₁ ⟨t₁, ht₁, x₁, hx₁, rfl⟩ z₂ ⟨t₂, ht₂, x₂, hx₂, rfl⟩ a b ha hb hab
        set t : ℝ := a * t₁ + b * t₂
        have ht0 : 0 ≤ t := add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
        have ht1 : t ≤ 1 := by nlinarith [ht₁.2, ht₂.2]
        rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
        · refine ⟨0, ⟨le_rfl, zero_le_one⟩, x₁, hx₁, ?_⟩
          have hat1 : a * t₁ = 0 := by nlinarith [mul_nonneg ha ht₁.1, mul_nonneg hb ht₂.1]
          have hbt2 : b * t₂ = 0 := by nlinarith [mul_nonneg ha ht₁.1, mul_nonneg hb ht₂.1]
          rw [zero_smul, sub_zero, one_smul, zero_add]
          calc
            a • (t₁ • x₁ + (1 - t₁) • (-y)) + b • (t₂ • x₂ + (1 - t₂) • (-y))
                = (a * t₁) • x₁ + (b * t₂) • x₂ +
                  (a * (1 - t₁) + b * (1 - t₂)) • (-y) := by
                    simp only [smul_add, smul_smul, add_smul]
                    abel
            _ = -y := by
              rw [hat1, hbt2, zero_smul, zero_smul, zero_add, zero_add]
              have hc : a * (1 - t₁) + b * (1 - t₂) = 1 := by linarith
              rw [hc, one_smul]
        · refine ⟨t, ⟨ht0, ht1⟩, (a * t₁ / t) • x₁ + (b * t₂ / t) • x₂,
            hF.1 hx₁ hx₂ (div_nonneg (mul_nonneg ha ht₁.1) ht_pos.le)
              (div_nonneg (mul_nonneg hb ht₂.1) ht_pos.le)
              (by field_simp [ht_pos.ne']; ring), ?_⟩
          have heq1 : t * (a * t₁ / t) = a * t₁ := mul_div_cancel₀ _ ht_pos.ne'
          have heq2 : t * (b * t₂ / t) = b * t₂ := mul_div_cancel₀ _ ht_pos.ne'
          simp only [smul_add, smul_smul, heq1, heq2]
          have hc' : 1 - t = a * (1 - t₁) + b * (1 - t₂) := by dsimp [t]; linarith
          rw [hc', add_smul]
          abel
      have hG_sph : G ⊆ sphere (0 : E) 1 := by
        rintro z ⟨t, ht, x, hx, rfl⟩
        rw [mem_sphere_zero_iff_norm]
        have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hF.2.1 hx)
        have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy_sph
        have hupper : ‖t • x + (1 - t) • (-y)‖ ≤ 1 := by
          calc
            ‖t • x + (1 - t) • (-y)‖ ≤ ‖t • x‖ + ‖(1 - t) • (-y)‖ := norm_add_le _ _
            _ = t * ‖x‖ + (1 - t) * ‖-y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
                Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
            _ = 1 := by rw [hx_norm, norm_neg, hy_norm]; ring
        have hlower : 1 ≤ ‖t • x + (1 - t) • (-y)‖ := by
          have hid : x - y = (t • x + (1 - t) • (-y)) + ((1 - t) • x - t • y) := by
            rw [smul_neg]
            match_scalars <;> ring
          have h2 : ‖x - y‖ = 2 := by rw [← dist_eq_norm]; exact hdist x hx
          have htri : ‖x - y‖ ≤ ‖t • x + (1 - t) • (-y)‖ + ‖(1 - t) • x - t • y‖ := by
            conv_lhs => rw [hid]
            exact norm_add_le _ _
          have hrem : ‖(1 - t) • x - t • y‖ ≤ 1 := by
            calc
              ‖(1 - t) • x - t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_sub_le _ _
              _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                  Real.norm_of_nonneg ht.1]
              _ = 1 := by rw [hx_norm, hy_norm]; ring
          linarith
        exact le_antisymm hupper hlower
      have hFG : F ⊆ G := fun x hx ↦ ⟨1, ⟨zero_le_one, le_rfl⟩, x, hx, by simp⟩
      have heq : G = F := hF.2.2 G hG_conv hG_sph hFG
      rw [← heq]
      obtain ⟨x₀, hx₀⟩ := hFne
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, x₀, hx₀, by simp⟩
  · intro hyF
    have hy_sph : y ∈ sphere (0 : E) 1 := by
      simpa [mem_sphere_zero_iff_norm] using hF.2.1 hyF
    refine ⟨hy_sph, fun x hx ↦ ?_⟩
    have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (-y) ∈ F :=
      hF.1 hx hyF (by norm_num) (by norm_num) (by norm_num)
    have hmid_norm : ‖(2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (-y)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hF.2.1 hmid)
    rw [dist_eq_norm]
    calc
      ‖x - y‖ = ‖(2 : ℝ) • ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (-y))‖ := by
        congr 1; match_scalars <;> ring
      _ = 2 * ‖(2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (-y)‖ := by rw [norm_smul]; norm_num
      _ = 2 := by rw [hmid_norm, mul_one]

end AntipodalProp

section SphereImage

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- The image in `F` of a subset `C ⊆ E` under a sphere map `T : S(E) → S(F)`. -/
def sphereImage (T : sphere (0 : E) 1 → sphere (0 : F) 1) (C : Set E) : Set F :=
  Subtype.val '' (T '' (Subtype.val ⁻¹' C))

theorem sphereImage_def (T : sphere (0 : E) 1 → sphere (0 : F) 1) (C : Set E) :
    sphereImage T C = Subtype.val '' (T '' (Subtype.val ⁻¹' C)) := by
  rfl

@[simp, grind =]
theorem mem_sphereImage_iff {T : sphere (0 : E) 1 → sphere (0 : F) 1} {C : Set E} {y : F} :
    y ∈ sphereImage T C ↔ ∃ x : sphere (0 : E) 1, x.val ∈ C ∧ (T x).val = y := by
  rw [sphereImage_def]
  constructor
  · rintro ⟨w, ⟨x, hxC, rfl⟩, rfl⟩
    exact ⟨x, hxC, rfl⟩
  · rintro ⟨x, hxC, rfl⟩
    exact ⟨T x, ⟨x, hxC, rfl⟩, rfl⟩

theorem sphereImage_subset_sphere (T : sphere (0 : E) 1 → sphere (0 : F) 1) (C : Set E) :
    sphereImage T C ⊆ sphere (0 : F) 1 := by
  rintro y hy
  obtain ⟨x, -, rfl⟩ := mem_sphereImage_iff.mp hy
  exact (T x).property

theorem sphereImage_symm_sphereImage (T : sphere (0 : E) 1 ≃ᵢ sphere (0 : F) 1)
    {C : Set E} (hC : C ⊆ sphere (0 : E) 1) :
    sphereImage T.symm (sphereImage T C) = C := by
  ext x
  rw [mem_sphereImage_iff]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [mem_sphereImage_iff] at hy
    obtain ⟨x₀, hx₀, hy_eq⟩ := hy
    have hy' : y = T x₀ := Subtype.ext hy_eq.symm
    subst hy'
    have hx' : x = x₀.val := by rw [← hyx, T.symm_apply_apply]
    rwa [hx']
  · intro hx
    refine ⟨T ⟨x, hC hx⟩, (mem_sphereImage_iff).mpr ⟨⟨x, hC hx⟩, hx, rfl⟩, ?_⟩
    simp

theorem sphereImage_apply_symm_apply (T : sphere (0 : E) 1 ≃ᵢ sphere (0 : F) 1)
    {M : Set F} (hM : M ⊆ sphere (0 : F) 1) :
    sphereImage T (sphereImage T.symm M) = M := by
  ext y
  rw [mem_sphereImage_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sphereImage_iff] at hx
    obtain ⟨w, hwM, hx_eq⟩ := hx
    have hx' : x = T.symm w := Subtype.ext hx_eq.symm
    rw [hx', T.apply_symm_apply]
    exact hwM
  · intro hy
    refine ⟨T.symm ⟨y, hM hy⟩, (mem_sphereImage_iff).mpr ⟨⟨y, hM hy⟩, hy, rfl⟩, ?_⟩
    simp

theorem sphereImage_mono {T : sphere (0 : E) 1 → sphere (0 : F) 1} {C₁ C₂ : Set E}
    (h : C₁ ⊆ C₂) : sphereImage T C₁ ⊆ sphereImage T C₂ := by
  rintro y hy
  obtain ⟨x, hx, rfl⟩ := mem_sphereImage_iff.mp hy
  exact (mem_sphereImage_iff).mpr ⟨x, h hx, rfl⟩

end SphereImage

section ChengDongTanaka

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Helper for `convexHull_sphereImage_subset_sphere`: every finite strictly-positive convex
combination of points in `sphereImage T C` lies in `sphere (0 : F) 1`. -/
private lemma convexComb_sphereImage_mem_sphere (T : sphere (0 : E) 1 ≃ᵢ sphere (0 : F) 1)
    {C : Set E} (hC_conv : Convex ℝ C) (hC_sph : C ⊆ sphere (0 : E) 1)
    {ι : Type} [Fintype ι] {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) {y : ι → F} (hy : ∀ i, y i ∈ sphereImage T C) :
    ∑ i, w i • y i ∈ sphere (0 : F) 1 := by
  choose x hxC hxy using fun i ↦ (mem_sphereImage_iff).mp (hy i)
  let x₀ : E := ∑ i, w i • (x i).val
  have hx₀C : x₀ ∈ C :=
    hC_conv.sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum fun i _ ↦ hxC i
  let y₀ : F := (T ⟨x₀, hC_sph hx₀C⟩).val
  let F₀ : Submodule ℝ F := Submodule.span ℝ (insert y₀ (Set.range y))
  have hfin : (insert y₀ (Set.range y)).Finite := (Set.finite_range y).insert y₀
  have _ : FiniteDimensional ℝ F₀ := FiniteDimensional.span_of_finite ℝ hfin
  let y₀' : F₀ := ⟨y₀, Submodule.subset_span (mem_insert y₀ _)⟩
  let y' : ι → F₀ := fun i ↦ ⟨y i, Submodule.subset_span (mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  let y_sum' : F₀ := ∑ i, w i • y' i
  have hy_sum'_coe : (y_sum' : F) = ∑ i, w i • y i := by
    simp [y_sum', y']
  suffices hsum_sph : y_sum' ∈ sphere (0 : F₀) 1 by
    rw [mem_sphere_zero_iff_norm] at hsum_sph
    rw [mem_sphere_zero_iff_norm, ← hy_sum'_coe]
    simpa [AddSubgroupClass.coe_norm] using hsum_sph
  have hy₀'_sph : y₀' ∈ sphere (0 : F₀) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact mem_sphere_zero_iff_norm.mp (T ⟨x₀, hC_sph hx₀C⟩).property
  have hy'_sph : ∀ i, y' i ∈ sphere (0 : F₀) 1 := fun i ↦ by
    rw [mem_sphere_zero_iff_norm]
    change ‖y i‖ = 1
    rw [← hxy i]
    exact mem_sphere_zero_iff_norm.mp (T (x i)).property
  have hdist_ineq : ∀ z ∈ sphere (0 : F₀) 1, ‖z - y₀'‖ ≤ ∑ i, w i * ‖z - y' i‖ := by
    intro z hz
    have hzF : (z : F) ∈ sphere (0 : F) 1 := by
      simpa [mem_sphere_zero_iff_norm] using hz
    let v : sphere (0 : E) 1 := T.symm ⟨(z : F), hzF⟩
    have hvz : (T v).val = (z : F) := by simp [v]
    have hdx₀ : ‖z - y₀'‖ = ‖v.val - x₀‖ := by
      change ‖(z : F) - y₀‖ = ‖v.val - x₀‖
      rw [← dist_eq_norm, ← dist_eq_norm, ← hvz]
      change dist (T v) (T ⟨x₀, hC_sph hx₀C⟩) = dist v ⟨x₀, hC_sph hx₀C⟩
      exact T.isometry.dist_eq v ⟨x₀, hC_sph hx₀C⟩
    have hdxi : ∀ i, ‖z - y' i‖ = ‖v.val - (x i).val‖ := fun i ↦ by
      change ‖(z : F) - y i‖ = ‖v.val - (x i).val‖
      rw [← dist_eq_norm, ← dist_eq_norm, ← hvz, ← hxy i]
      change dist (T v) (T (x i)) = dist v (x i)
      exact T.isometry.dist_eq v (x i)
    rw [hdx₀]
    simp_rw [hdxi]
    have hv_sum : v.val - x₀ = ∑ i, w i • (v.val - (x i).val) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, x₀]
    rw [hv_sum]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hw_pos i).le]
  obtain ⟨K, hKmax, hy₀'K⟩ :=
    exists_maximalConvexSphereSubset F₀ (convex_singleton y₀') (singleton_subset_iff.mpr hy₀'_sph)
  have hKne : K.Nonempty := ⟨y₀', hy₀'K (mem_singleton y₀')⟩
  obtain ⟨w₀, hw₀_int⟩ := hKne.intrinsicInterior hKmax.1
  have hw₀K : w₀ ∈ K := intrinsicInterior_subset hw₀_int
  have hw₀_sph : -w₀ ∈ sphere (0 : F₀) 1 := by
    simpa [mem_sphere_zero_iff_norm] using hKmax.2.1 hw₀K
  have hmidK : (2⁻¹ : ℝ) • w₀ + (2⁻¹ : ℝ) • y₀' ∈ K :=
    hKmax.1 hw₀K (hy₀'K (mem_singleton y₀')) (by norm_num) (by norm_num) (by norm_num)
  have hleft2 : ‖-w₀ - y₀'‖ = 2 := by
    have hmid_norm : ‖(2⁻¹ : ℝ) • w₀ + (2⁻¹ : ℝ) • y₀'‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hKmax.2.1 hmidK)
    calc
      ‖-w₀ - y₀'‖ = ‖(2 : ℝ) • ((2⁻¹ : ℝ) • w₀ + (2⁻¹ : ℝ) • y₀')‖ := by
        rw [← norm_neg (-w₀ - y₀')]
        congr 1
        match_scalars <;> ring
      _ = 2 := by rw [norm_smul, hmid_norm]; norm_num
  have hright_le : ∑ i, w i * ‖-w₀ - y' i‖ ≤ 2 := by
    calc
      ∑ i, w i * ‖-w₀ - y' i‖ ≤ ∑ i, w i * 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (hw_pos i).le
        have hn1 : ‖-w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_sph
        have hn2 : ‖y' i‖ = 1 := mem_sphere_zero_iff_norm.mp (hy'_sph i)
        calc
          ‖-w₀ - y' i‖ ≤ ‖-w₀‖ + ‖y' i‖ := norm_sub_le _ _
          _ = 2 := by rw [hn1, hn2]; norm_num
      _ = 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hdist_eq2 : ∀ i, ‖w₀ + y' i‖ = 2 := by
    have hsum0 : ∑ i, w i * (2 - ‖-w₀ - y' i‖) = 0 := by
      have h1 : 2 ≤ ∑ i, w i * ‖-w₀ - y' i‖ := hleft2 ▸ hdist_ineq (-w₀) hw₀_sph
      have hsub : ∑ i, w i * (2 - ‖-w₀ - y' i‖) =
          (∑ i, w i * 2) - ∑ i, w i * ‖-w₀ - y' i‖ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsub, ← Finset.sum_mul, hw_sum, one_mul]
      linarith
    intro i
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ w j * (2 - ‖-w₀ - y' j‖) := fun j _ ↦ by
      refine mul_nonneg (hw_pos j).le ?_
      have hn1 : ‖-w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_sph
      have hn2 : ‖y' j‖ = 1 := mem_sphere_zero_iff_norm.mp (hy'_sph j)
      have hle2 : ‖-w₀ - y' j‖ ≤ 2 := (norm_sub_le (-w₀) (y' j)).trans (by rw [hn1, hn2]; norm_num)
      linarith
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
    have hzero : 2 - ‖-w₀ - y' i‖ = 0 := (mul_eq_zero.mp hi0).resolve_left (hw_pos i).ne'
    have hnorm_neg : ‖w₀ + y' i‖ = ‖-w₀ - y' i‖ := by
      rw [← norm_neg (w₀ + y' i)]
      congr 1; abel
    linarith
  have hy'K : ∀ i, y' i ∈ K := by
    intro i
    set m : F₀ := (2⁻¹ : ℝ) • (w₀ + y' i)
    have hm_norm : ‖m‖ = 1 := by
      rw [norm_smul, hdist_eq2 i]; norm_num
    obtain ⟨q, hq_norm, hqm⟩ := exists_dual_vector ℝ m (by rw [hm_norm]; exact one_ne_zero)
    rw [hm_norm] at hqm
    have hqm1 : q m = 1 := by simpa using hqm
    have hqw₀_le : q w₀ ≤ 1 := (Real.le_norm_self _).trans
      ((q.le_opNorm w₀).trans (by rw [hq_norm, mem_sphere_zero_iff_norm.mp (hKmax.2.1 hw₀K),
        mul_one]))
    have hqy'_le : q (y' i) ≤ 1 := (Real.le_norm_self _).trans
      ((q.le_opNorm (y' i)).trans (by rw [hq_norm, mem_sphere_zero_iff_norm.mp (hy'_sph i),
        mul_one]))
    have hq_avg : (q w₀ + q (y' i)) / 2 = 1 := by
      have hm_eq : q m = 2⁻¹ * (q w₀ + q (y' i)) := by
        dsimp [m]
        rw [map_smul, map_add, smul_eq_mul]
      linarith
    have hqw₀ : q w₀ = 1 := by linarith
    have hqy' : q (y' i) = 1 := by linarith
    let G : Set F₀ := {u ∈ sphere (0 : F₀) 1 | q u = 1}
    have hG_conv : Convex ℝ G := by
      rintro u ⟨hu_sph, hqu⟩ v ⟨hv_sph, hqv⟩ a b ha hb hab
      have hq_comb : q (a • u + b • v) = 1 := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hqu, hqv]; linarith
      refine ⟨?_, hq_comb⟩
      rw [mem_sphere_zero_iff_norm]
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
      have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sph
      refine le_antisymm ?_ ?_
      · calc
          ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
          _ = a * ‖u‖ + b * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ = 1 := by rw [hu_norm, hv_norm]; linarith
      · calc
          (1 : ℝ) = q (a • u + b • v) := hq_comb.symm
          _ ≤ ‖q‖ * ‖a • u + b • v‖ := (Real.le_norm_self _).trans (q.le_opNorm _)
          _ = ‖a • u + b • v‖ := by rw [hq_norm, one_mul]
    have hKG : K ⊆ G := by
      intro u huK
      refine ⟨hKmax.2.1 huK, ?_⟩
      let g : F₀ →ᵃ[ℝ] ℝ := AffineMap.const ℝ F₀ 1 - q.toAffineMap
      have hg_nonneg : ∀ v ∈ K, 0 ≤ g v := fun v hvK ↦ by
        have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hKmax.2.1 hvK)
        have hle := (Real.le_norm_self (q v)).trans ((q.le_opNorm v).trans (by
          rw [hq_norm, hv_norm, mul_one]))
        change 0 ≤ 1 - q v
        linarith
      have hgw₀ : g w₀ = 0 := by change 1 - q w₀ = 0; linarith
      have hgu := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nonneg hw₀_int hgw₀ huK
      change 1 - q u = 0 at hgu
      linarith
    have heq : G = K := hKmax.2.2 G hG_conv (fun _ h ↦ h.1) hKG
    rw [← heq]
    exact ⟨hy'_sph i, hqy'⟩
  have hsum_memK : y_sum' ∈ K :=
    hKmax.1.sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum fun i _ ↦ hy'K i
  exact hKmax.2.1 hsum_memK

/-- The convex hull of the image of a convex subset of `S(E)` under a surjective sphere isometry
`T : S(E) ≃ᵢ S(F)` stays in `S(F)`. -/
theorem convexHull_sphereImage_subset_sphere (T : sphere (0 : E) 1 ≃ᵢ sphere (0 : F) 1)
    {C : Set E} (hC_conv : Convex ℝ C) (hC_sph : C ⊆ sphere (0 : E) 1) :
    convexHull ℝ (sphereImage T C) ⊆ sphere (0 : F) 1 := by
  intro y hy
  rw [mem_convexHull_iff_exists_fintype] at hy
  obtain ⟨ι, _, w, z, hw0, hwsum, hz, rfl⟩ := hy
  let s : Finset ι := Finset.univ.filter fun i ↦ 0 < w i
  let w' : s → ℝ := fun i ↦ w i.val
  let z' : s → F := fun i ↦ z i.val
  have hw'pos : ∀ i : s, 0 < w' i := fun i ↦ (Finset.mem_filter.mp i.property).2
  have hw'sum : ∑ i : s, w' i = 1 := by
    rw [Finset.sum_coe_sort s w, ← hwsum]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [Finset.mem_filter] at hi
    exact le_antisymm (not_lt.mp fun h ↦ hi ⟨Finset.mem_univ _, h⟩) (hw0 i)
  have hz' : ∀ i : s, z' i ∈ sphereImage T C := fun i ↦ hz i.val
  have hsum_eq : ∑ i : ι, w i • z i = ∑ i : s, w' i • z' i := by
    rw [Finset.sum_coe_sort s (fun i ↦ w i • z i)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [Finset.mem_filter] at hi
    have hwi : w i = 0 := le_antisymm (not_lt.mp fun h ↦ hi ⟨Finset.mem_univ _, h⟩) (hw0 i)
    simp [hwi]
  rw [hsum_eq]
  exact convexComb_sphereImage_mem_sphere T hC_conv hC_sph hw'pos hw'sum hz'

/-- **Cheng–Dong (2011, Lemma 5.1) / Tanaka (2014, Lemma 3.5)**: every surjective isometry
between the unit spheres of real normed spaces maps maximal convex subsets of `S(E)` to maximal
convex subsets of `S(F)`. -/
theorem sphereImage_mem_maximalConvexSphereSubsets (T : sphere (0 : E) 1 ≃ᵢ sphere (0 : F) 1)
    {C : Set E} (hC : C ∈ maximalConvexSphereSubsets E) :
    sphereImage T C ∈ maximalConvexSphereSubsets F := by
  have hconv_sub : convexHull ℝ (sphereImage T C) ⊆ sphere (0 : F) 1 :=
    convexHull_sphereImage_subset_sphere T hC.1 hC.2.1
  obtain ⟨M, hMmax, hHM⟩ :=
    exists_maximalConvexSphereSubset F (convex_convexHull ℝ _) hconv_sub
  have hback_conv_sub : convexHull ℝ (sphereImage T.symm M) ⊆ sphere (0 : E) 1 :=
    convexHull_sphereImage_subset_sphere T.symm hMmax.1 hMmax.2.1
  have hCM : C ⊆ convexHull ℝ (sphereImage T.symm M) := by
    have hC1 : C = sphereImage T.symm (sphereImage T C) :=
      (sphereImage_symm_sphereImage T hC.2.1).symm
    rw [hC1]
    exact (sphereImage_mono ((subset_convexHull ℝ _).trans hHM)).trans (subset_convexHull ℝ _)
  have h_eqE : convexHull ℝ (sphereImage T.symm M) = C :=
    hC.2.2 _ (convex_convexHull ℝ _) hback_conv_sub hCM
  have hM_eq : sphereImage T C = M := by
    refine subset_antisymm ((subset_convexHull ℝ _).trans hHM) ?_
    have h1 : sphereImage T.symm M ⊆ C := (subset_convexHull ℝ _).trans h_eqE.subset
    have h2 : sphereImage T (sphereImage T.symm M) ⊆ sphereImage T C := sphereImage_mono h1
    rwa [sphereImage_apply_symm_apply T hMmax.2.1] at h2
  rwa [hM_eq]

/-- **Mori (2018, Proposition 2.3)**: a surjective sphere isometry `T : S(E) ≃ᵢ S(F)` commutes with
negation on maximal convex subsets of the unit sphere: `sphereImage T (-C) = -sphereImage T C`. -/
theorem sphereImage_neg_eq_neg (T : sphere (0 : E) 1 ≃ᵢ sphere (0 : F) 1)
    {C : Set E} (hC : C ∈ maximalConvexSphereSubsets E) :
    sphereImage T (-C) = -sphereImage T C := by
  have hTC : sphereImage T C ∈ maximalConvexSphereSubsets F :=
    sphereImage_mem_maximalConvexSphereSubsets T hC
  rw [← antipodalDual_eq_neg_of_mem_maximalConvexSphereSubsets hC,
    ← antipodalDual_eq_neg_of_mem_maximalConvexSphereSubsets hTC]
  ext y
  rw [mem_sphereImage_iff, mem_antipodalDual_iff]
  constructor
  · rintro ⟨x, ⟨_, hdist⟩, rfl⟩
    refine ⟨(T x).property, fun z hz ↦ ?_⟩
    rw [mem_sphereImage_iff] at hz
    obtain ⟨w, hwC, rfl⟩ := hz
    change dist (T w) (T x) = 2
    rw [T.isometry.dist_eq w x, dist_comm]
    change dist x.val w.val = 2
    rw [dist_comm]
    exact hdist w.val hwC
  · rintro ⟨hy_sph, hdist⟩
    refine ⟨T.symm ⟨y, hy_sph⟩, ⟨(T.symm ⟨y, hy_sph⟩).property, fun w hwC ↦ ?_⟩, by simp⟩
    have hTw : (T ⟨w, hC.2.1 hwC⟩).val ∈ sphereImage T C :=
      (mem_sphereImage_iff).mpr ⟨⟨w, hC.2.1 hwC⟩, hwC, rfl⟩
    have hd : dist (T ⟨w, hC.2.1 hwC⟩).val y = 2 := hdist (T ⟨w, hC.2.1 hwC⟩).val hTw
    have hy_eq : y = (T (T.symm ⟨y, hy_sph⟩)).val := by simp
    rw [hy_eq] at hd
    change dist (T ⟨w, hC.2.1 hwC⟩) (T (T.symm ⟨y, hy_sph⟩)) = 2 at hd
    rw [T.isometry.dist_eq] at hd
    exact hd

end ChengDongTanaka

section DualRepresentation

open scoped ComplexOrder

/-- Convexity of the exposed face `{x ∈ S(E) | q x = 1}` for a real norm-at-most-1 functional. -/
theorem convex_sphere_inter_dual_eq_one_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : StrongDual ℝ E} (hq : ‖q‖ ≤ 1) :
    Convex ℝ {x ∈ sphere (0 : E) 1 | q x = 1} := by
  rintro x ⟨hx_sph, hqx⟩ y ⟨hy_sph, hqy⟩ a b ha hb hab
  have hq_comb : q (a • x + b • y) = 1 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hqx, hqy]; linarith
  refine ⟨?_, hq_comb⟩
  rw [mem_sphere_zero_iff_norm]
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
  have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy_sph
  refine le_antisymm ?_ ?_
  · calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = 1 := by rw [hx_norm, hy_norm]; linarith
  · calc
      (1 : ℝ) = q (a • x + b • y) := hq_comb.symm
      _ ≤ ‖q‖ * ‖a • x + b • y‖ := (Real.le_norm_self _).trans (q.le_opNorm _)
      _ ≤ 1 * ‖a • x + b • y‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = ‖a • x + b • y‖ := one_mul _

/-- Convexity of the exposed face `{x ∈ S(E) | p x = 1}` for a complex norm-at-most-1
functional. -/
theorem convex_sphere_inter_dual_eq_one_complex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {p : StrongDual ℂ E} (hp : ‖p‖ ≤ 1) :
    Convex ℝ {x ∈ sphere (0 : E) 1 | p x = 1} := by
  rintro x ⟨hx_sph, hpx⟩ y ⟨hy_sph, hpy⟩ a b ha hb hab
  have hp_comb : p (a • x + b • y) = 1 := by
    have ha' : (a : ℝ) • x = (a : ℂ) • x := (Complex.coe_smul a x).symm
    have hb' : (b : ℝ) • y = (b : ℂ) • y := (Complex.coe_smul b y).symm
    rw [ha', hb', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpx, hpy]
    norm_cast
    linarith
  refine ⟨?_, hp_comb⟩
  rw [mem_sphere_zero_iff_norm]
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
  have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy_sph
  refine le_antisymm ?_ ?_
  · calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = 1 := by rw [hx_norm, hy_norm]; linarith
  · calc
      (1 : ℝ) = ‖p (a • x + b • y)‖ := by rw [hp_comb, norm_one]
      _ ≤ ‖p‖ * ‖a • x + b • y‖ := p.le_opNorm _
      _ ≤ 1 * ‖a • x + b • y‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = ‖a • x + b • y‖ := one_mul _

/-- **Tanaka (2016, Lemma 3.3) / Hatori–Oi–Shindo Togashi (2021, Lemma 3.1), real case**:
every maximal convex subset `F` of the unit sphere of a real normed space has the form
`{x ∈ S(E) | p x = 1}` for an extreme point `p` of the closed unit ball of `StrongDual ℝ E`. -/
theorem exists_extremeDual_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF : F ∈ maximalConvexSphereSubsets E) :
    ∃ p ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ E) 1),
      F = {x ∈ sphere (0 : E) 1 | p x = 1} := by
  have _ : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
  have hdisj : Disjoint (ball (0 : E) 1) F := by
    rw [Set.disjoint_left]
    intro x hx hxF
    have h1 := mem_ball_zero_iff.mp hx
    have h2 := mem_sphere_zero_iff_norm.mp (hF.2.1 hxF)
    linarith
  obtain ⟨f, u, hfb, hfF⟩ :=
    geometric_hahn_banach_open (convex_ball (0 : E) 1) isOpen_ball hF.1 hdisj
  have hu_pos : 0 < u := by
    have h0 := hfb 0 (mem_ball_self zero_lt_one)
    simpa using h0
  let q₀ : StrongDual ℝ E := u⁻¹ • f
  have hq₀_norm : ‖q₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound q₀ zero_le_one fun x ↦ ?_
    rw [one_mul, Real.norm_eq_abs, abs_le]
    have h_le : ∀ z : E, q₀ z ≤ ‖z‖ := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        set r : ℝ := ‖z‖ + ε
        have hr_pos : 0 < r := by positivity
        have hball : (r⁻¹ : ℝ) • z ∈ ball (0 : E) 1 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
          rw [inv_mul_lt_one₀ hr_pos]
          linarith
        have hlt := hfb _ hball
        have hq_lt : q₀ ((r⁻¹ : ℝ) • z) < 1 := by
          change u⁻¹ * f ((r⁻¹ : ℝ) • z) < 1
          rw [inv_mul_lt_iff₀ hu_pos, mul_one]
          exact hlt
        rw [map_smul, smul_eq_mul, inv_mul_lt_one₀ hr_pos] at hq_lt
        exact hq_lt
    constructor
    · have := h_le (-x)
      rw [map_neg, norm_neg] at this
      linarith
    · exact h_le x
  have hq₀_eq : ∀ x ∈ F, q₀ x = 1 := by
    intro x hxF
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hF.2.1 hxF)
    have hge : 1 ≤ q₀ x := by
      change 1 ≤ u⁻¹ * f x
      rw [le_inv_mul_iff₀ hu_pos]
      linarith [hfF x hxF]
    have hle : q₀ x ≤ 1 := (Real.le_norm_self _).trans ((q₀.le_opNorm x).trans (by
      rw [hx_norm, mul_one]; exact hq₀_norm))
    linarith
  let K : Set (WeakDual ℝ E) :=
    {φ : WeakDual ℝ E | WeakDual.toStrongDual φ ∈ closedBall (0 : StrongDual ℝ E) 1 ∧
      ∀ x ∈ F, φ x = 1}
  have htoWeak : ∀ (q : StrongDual ℝ E) (x : E), (WeakDual.toStrongDual.symm q) x = q x := by
    intro q x
    rw [← WeakDual.toStrongDual_apply, LinearEquiv.apply_symm_apply]
  have hK_ne : K.Nonempty := ⟨WeakDual.toStrongDual.symm q₀, by
    simp only [K, Set.mem_ofPred_eq, LinearEquiv.apply_symm_apply, mem_closedBall_zero_iff,
      hq₀_norm, true_and]
    intro x hx
    rw [htoWeak]
    exact hq₀_eq x hx⟩
  have hK_conv : Convex ℝ K := by
    rintro φ₁ ⟨h1, hf1⟩ φ₂ ⟨h2, hf2⟩ a b ha hb hab
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [map_add, map_smul, map_smul]
      exact (convex_closedBall (0 : StrongDual ℝ E) 1) h1 h2 ha hb hab
    · change a * φ₁ x + b * φ₂ x = 1
      rw [hf1 x hx, hf2 x hx]
      linarith
  have hK_comp : IsCompact K := by
    have hclosed : IsClosed {φ : WeakDual ℝ E | ∀ x ∈ F, φ x = 1} := by
      have heq : {φ : WeakDual ℝ E | ∀ x ∈ F, φ x = 1} =
          ⋂ x : F, {φ : WeakDual ℝ E | φ x.val = 1} := by
        ext φ; simp
      rw [heq]
      exact isClosed_iInter fun x ↦
        isClosed_eq (WeakDual.continuous_eval continuous_id x.val) continuous_const
    have hball_comp : IsCompact (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1) :=
      WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
    exact hball_comp.of_isClosed_subset (hball_comp.isClosed.inter hclosed) fun _ h ↦ h.1
  obtain ⟨φ, hφ_ext⟩ := hK_comp.extremePoints_nonempty hK_ne
  let p : StrongDual ℝ E := WeakDual.toStrongDual φ
  have hp_ball : p ∈ closedBall (0 : StrongDual ℝ E) 1 := hφ_ext.1.1
  have hp_norm : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp_ball
  have hp_F : ∀ x ∈ F, p x = 1 := fun x hx ↦ hφ_ext.1.2 x hx
  have hp_ext : p ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ E) 1) := by
    refine ⟨hp_ball, fun p₁ hp₁ p₂ hp₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hp₁F : ∀ x ∈ F, p₁ x = 1 := by
      intro x hx
      have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hF.2.1 hx)
      have h1_le : p₁ x ≤ 1 := (Real.le_norm_self _).trans ((p₁.le_opNorm x).trans (by
        rw [hx_norm, mul_one]; exact mem_closedBall_zero_iff.mp hp₁))
      have h2_le : p₂ x ≤ 1 := (Real.le_norm_self _).trans ((p₂.le_opNorm x).trans (by
        rw [hx_norm, mul_one]; exact mem_closedBall_zero_iff.mp hp₂))
      have hsum : a * p₁ x + b * p₂ x = 1 := by
        have := congrArg (fun f : StrongDual ℝ E ↦ f x) hcomb
        simpa [hp_F x hx] using this
      nlinarith
    have hp₂F : ∀ x ∈ F, p₂ x = 1 := fun x hx ↦ by
      have hsum : a * p₁ x + b * p₂ x = 1 := by
        have := congrArg (fun f : StrongDual ℝ E ↦ f x) hcomb
        simpa [hp_F x hx] using this
      rw [hp₁F x hx, mul_one] at hsum
      have : b * p₂ x = b := by linarith
      exact mul_left_cancel₀ hb.ne' (this.trans (mul_one b).symm)
    have hφ₁K : WeakDual.toStrongDual.symm p₁ ∈ K :=
      ⟨by simpa using hp₁, fun x hx ↦ by rw [htoWeak]; exact hp₁F x hx⟩
    have hφ₂K : WeakDual.toStrongDual.symm p₂ ∈ K :=
      ⟨by simpa using hp₂, fun x hx ↦ by rw [htoWeak]; exact hp₂F x hx⟩
    have hseg' : φ ∈ openSegment ℝ (WeakDual.toStrongDual.symm p₁)
        (WeakDual.toStrongDual.symm p₂) :=
      ⟨a, b, ha, hb, hab, WeakDual.toStrongDual.injective (by
        simpa only [map_add, map_smul, LinearEquiv.apply_symm_apply] using hcomb)⟩
    have heqφ := hφ_ext.2 hφ₁K hφ₂K hseg'
    have hstrong := congrArg WeakDual.toStrongDual heqφ
    simpa [p] using hstrong
  refine ⟨p, hp_ext, ?_⟩
  have hF_sub : F ⊆ {x ∈ sphere (0 : E) 1 | p x = 1} := fun x hx ↦ ⟨hF.2.1 hx, hp_F x hx⟩
  exact (hF.2.2 _ (convex_sphere_inter_dual_eq_one_real hp_norm)
    (fun _ hx ↦ hx.1) hF_sub).symm

/-- For a complex normed space `E`, real and complex extreme points of subsets of
`StrongDual ℂ E` coincide (since `openSegment ℂ = openSegment ℝ`). -/
private lemma extremePoints_complex_eq_real {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Set V) : Set.extremePoints ℂ s = Set.extremePoints ℝ s := by
  ext x
  simp only [Set.extremePoints, Set.mem_ofPred_eq, openSegment]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    refine h hy hz ⟨(a : ℂ), (b : ℂ), Complex.lt_def.mpr ⟨ha, rfl⟩,
      Complex.lt_def.mpr ⟨hb, rfl⟩, by exact_mod_cast hab, ?_⟩
    simpa [Complex.coe_smul] using hcomb
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    rw [Complex.lt_def] at ha hb
    have ha' : (a.re : ℂ) = a := Complex.ext rfl ha.2
    have hb' : (b.re : ℂ) = b := Complex.ext rfl hb.2
    refine h hy hz ⟨a.re, b.re, by simpa using ha.1, by simpa using hb.1,
      by exact_mod_cast congrArg Complex.re hab, ?_⟩
    rw [← hcomb, ← Complex.coe_smul, ← Complex.coe_smul, ha', hb']

/-- **Tanaka (2016, Lemma 3.3) / Hatori–Oi–Shindo Togashi (2021, Lemma 3.1), complex case**:
every maximal convex subset `F` of the unit sphere of a complex normed space has the form
`{x ∈ S(E) | p x = 1}` for an extreme point `p` of the closed unit ball of `StrongDual ℂ E`. -/
theorem exists_extremeDual_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Set E} (hF : F ∈ maximalConvexSphereSubsets E) :
    ∃ p ∈ Set.extremePoints ℂ (closedBall (0 : StrongDual ℂ E) 1),
      F = {x ∈ sphere (0 : E) 1 | p x = 1} := by
  obtain ⟨q, hq_ext, hFq⟩ := exists_extremeDual_real hF
  let e : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℂ E := StrongDual.extendRCLikeₗᵢ
  let p : StrongDual ℂ E := e q
  have hp_ball : p ∈ closedBall (0 : StrongDual ℂ E) 1 := by
    simpa [p, e, mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hq_ext.1
  have hp_ext : p ∈ Set.extremePoints ℂ (closedBall (0 : StrongDual ℂ E) 1) := by
    rw [extremePoints_complex_eq_real]
    refine ⟨hp_ball, fun p₁ hp₁ p₂ hp₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hq₁ : e.symm p₁ ∈ closedBall (0 : StrongDual ℝ E) 1 := by
      simpa [mem_closedBall_zero_iff, e.symm.norm_map] using mem_closedBall_zero_iff.mp hp₁
    have hq₂ : e.symm p₂ ∈ closedBall (0 : StrongDual ℝ E) 1 := by
      simpa [mem_closedBall_zero_iff, e.symm.norm_map] using mem_closedBall_zero_iff.mp hp₂
    have hseg' : q ∈ openSegment ℝ (e.symm p₁) (e.symm p₂) := by
      refine ⟨a, b, ha, hb, hab, e.injective ?_⟩
      rw [map_add, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply]
      exact hcomb
    have heq := hq_ext.2 hq₁ hq₂ hseg'
    have heq' : e.symm p₁ = e.symm p := by simpa [p] using heq
    exact e.symm.injective heq'
  refine ⟨p, hp_ext, ?_⟩
  rw [hFq]
  ext x
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hx_sph
  constructor
  · intro hqx
    have hre : (p x).re = 1 := by
      have hp_eq : p x = StrongDual.extendRCLike (𝕜 := ℂ) q x := rfl
      rw [hp_eq, StrongDual.extendRCLike_apply]
      simp [hqx]
    have hnorm : ‖p x‖ ≤ 1 := by
      have hp_norm : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp_ball
      have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
      exact (p.le_opNorm x).trans (by rw [hx_norm, mul_one]; exact hp_norm)
    have him : (p x).im = 0 := by
      have hsq : ‖p x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p x)]
      rw [Complex.sq_norm, Complex.normSq_apply, hre] at hsq
      nlinarith [sq_nonneg (p x).im]
    exact Complex.ext hre him
  · intro hpx
    have hre : (p x).re = 1 := by rw [hpx, Complex.one_re]
    have hp_eq : p x = StrongDual.extendRCLike (𝕜 := ℂ) q x := rfl
    rw [hp_eq, StrongDual.extendRCLike_apply] at hre
    simpa using hre

end DualRepresentation

section Witnesses

/-- In `Fin 2 → ℝ` equipped with the supremum norm, the top face `{(1, y) | y ∈ [-1, 1]}` is a
maximal convex subset of the unit sphere containing more than one point. -/
theorem linftyFin2_segment_mem_maximalConvexSphereSubsets :
    ({x : Fin 2 → ℝ | x 0 = 1 ∧ |x 1| ≤ 1} : Set (Fin 2 → ℝ)) ∈
      maximalConvexSphereSubsets (Fin 2 → ℝ) := by
  let F : Set (Fin 2 → ℝ) := {x | x 0 = 1 ∧ |x 1| ≤ 1}
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
    refine ⟨by simp [hx0, hy0, hab], ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc
      |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx1 ha)
          (mul_le_mul_of_nonneg_left hy1 hb)
      _ = 1 := by linarith
  · rintro x ⟨hx0, hx1⟩
    rw [mem_sphere_zero_iff_norm]
    have hle : ‖x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i
      · simp [hx0]
      · simpa [Real.norm_eq_abs] using hx1
    have hge : 1 ≤ ‖x‖ := by
      have h := norm_le_pi_norm x 0
      simpa [Real.norm_eq_abs, hx0] using h
    exact le_antisymm hle hge
  · intro G hG_conv hG_sph hFG
    refine subset_antisymm ?_ hFG
    intro g hgG
    have hg_norm : ‖g‖ = 1 := mem_sphere_zero_iff_norm.mp (hG_sph hgG)
    have hgle : ∀ i : Fin 2, |g i| ≤ 1 := fun i ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm g i).trans hg_norm.le
    refine ⟨?_, hgle 1⟩
    by_contra hg0_ne
    have hg0_lt : g 0 < 1 := lt_of_le_of_ne (le_abs_self _ |>.trans (hgle 0)) hg0_ne
    let u : Fin 2 → ℝ := fun _ ↦ 1
    have huF : u ∈ F := ⟨rfl, by simp [u]⟩
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have hvF : v ∈ F := ⟨rfl, by simp [v]⟩
    have hv0 : v 0 = 1 := rfl
    have hv1 : v 1 = -1 := rfl
    have hg0_ge : -1 ≤ g 0 := (abs_le.mp (hgle 0)).1
    rcases le_or_gt (g 1) 0 with h1neg | h1pos
    · have hmid : (2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • u ∈ G :=
        hG_conv hgG (hFG huF) (by norm_num) (by norm_num) (by norm_num)
      have hmid_norm : ‖(2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • u‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (hG_sph hmid)
      have hpi0 : ‖((2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • u) 0‖ < 1 := by
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs,
          abs_lt]
        simp only [u]
        constructor <;> linarith
      have hpi1 : ‖((2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • u) 1‖ < 1 := by
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs,
          abs_lt]
        have hg1_ge : -1 ≤ g 1 := (abs_le.mp (hgle 1)).1
        simp only [u]
        constructor <;> linarith
      have hlt : ‖(2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • u‖ < 1 := by
        rw [Pi.norm_def]
        exact_mod_cast (Finset.sup_lt_iff (by norm_num : (0 : NNReal) < 1)).mpr fun i _ ↦ by
          fin_cases i
          · exact_mod_cast hpi0
          · exact_mod_cast hpi1
      linarith
    · have hmid : (2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • v ∈ G :=
        hG_conv hgG (hFG hvF) (by norm_num) (by norm_num) (by norm_num)
      have hmid_norm : ‖(2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • v‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (hG_sph hmid)
      have hpi0 : ‖((2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • v) 0‖ < 1 := by
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs,
          abs_lt, hv0]
        constructor <;> linarith
      have hpi1 : ‖((2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • v) 1‖ < 1 := by
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs,
          abs_lt, hv1]
        have hg1_le : g 1 ≤ 1 := (abs_le.mp (hgle 1)).2
        constructor <;> linarith
      have hlt : ‖(2⁻¹ : ℝ) • g + (2⁻¹ : ℝ) • v‖ < 1 := by
        rw [Pi.norm_def]
        exact_mod_cast (Finset.sup_lt_iff (by norm_num : (0 : NNReal) < 1)).mpr fun i _ ↦ by
          fin_cases i
          · exact_mod_cast hpi0
          · exact_mod_cast hpi1
      linarith

/-- Sharpness witness: a convex subset of the unit sphere (even a singleton face point) need not
be maximal convex; here `{(1, 1)}` lies properly inside the maximal segment `{1} × [-1, 1]`. -/
theorem linftyFin2_singleton_notMem_maximalConvexSphereSubsets :
    ({(fun _ : Fin 2 ↦ (1 : ℝ)) } : Set (Fin 2 → ℝ)) ∉
      maximalConvexSphereSubsets (Fin 2 → ℝ) := by
  intro hmax
  let F : Set (Fin 2 → ℝ) := {x | x 0 = 1 ∧ |x 1| ≤ 1}
  have heq : F = {fun _ : Fin 2 ↦ (1 : ℝ)} :=
    hmax.2.2 F linftyFin2_segment_mem_maximalConvexSphereSubsets.1
      linftyFin2_segment_mem_maximalConvexSphereSubsets.2.1
      (singleton_subset_iff.mpr ⟨rfl, by norm_num⟩)
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hwF : w ∈ F := ⟨rfl, by simp [w]⟩
  rw [heq, mem_singleton_iff] at hwF
  have h1 := congrFun hwF 1
  norm_num [w] at h1

end Witnesses

end NormedSpace
