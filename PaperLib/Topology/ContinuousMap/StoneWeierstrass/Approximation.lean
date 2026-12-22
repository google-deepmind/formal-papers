module

public import PaperLib.Topology.ContinuousMap.Cocompact.Order
public import PaperLib.Topology.ContinuousMap.StoneWeierstrass.Unitization

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Locally Compact Stone–Weierstrass Approximation and Sharpness Witnesses

This module establishes the locally compact Stone–Weierstrass approximation theorems on
$C_0(X, \mathbb{R})$ and $C_0(X, \mathbb{K})$ together with sharpness witnesses:

1. **Lattice closure and density on $R_1$ spaces**: On an $R_1$ space $X$, the uniform closure of
   any non-unital $\mathbb{R}$-subalgebra of $C_0(X, \mathbb{R})$ is a sublattice, and any
   non-unital $\mathbb{R}$-subalgebra of $C_0(X, \mathbb{R})$ (or non-unital $\star$-subalgebra of
   $C_0(X, \mathbb{K})$) that separates points and vanishes nowhere is uniformly dense.
2. **Necessary and sufficient characterization on locally compact Hausdorff spaces**: On a locally
   compact Hausdorff space $X$, point separation and nowhere vanishing are both necessary and
   sufficient for uniform density.
3. **Sharpness witnesses on $\mathbb{R}$**: Neither point separation nor nowhere vanishing can be
   omitted, witnessed by `vanishingAtZeroSubalgebra` and `evenSubalgebra`.

## Main declarations

- `ZeroAtInftyContinuousMap.abs_mem_topologicalClosure`,
  `ZeroAtInftyContinuousMap.sup_mem_topologicalClosure`,
  `ZeroAtInftyContinuousMap.inf_mem_topologicalClosure`,
  `ZeroAtInftyContinuousMap.abs_mem_of_isClosed`,
  `ZeroAtInftyContinuousMap.sup_mem_of_isClosed`,
  `ZeroAtInftyContinuousMap.inf_mem_of_isClosed`
- `ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_topologicalClosure_eq_top`,
  `ZeroAtInftyContinuousMap.nonUnitalSubalgebra_topologicalClosure_eq_top`,
  `ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_topologicalClosure_eq_top_iff`,
  `ZeroAtInftyContinuousMap.nonUnitalSubalgebra_topologicalClosure_eq_top_iff`
- `ZeroAtInftyContinuousMap.vanishingAtZeroSubalgebra`,
  `ZeroAtInftyContinuousMap.evenSubalgebra`

## References

* Trevor Camper, Mishko Mitkovski, *A Semi-Classical Szegő-type Limit Theorem for Toeplitz
  Operators*, arXiv:2411.19298 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open OnePoint Set
open scoped ZeroAtInfty

/-! ### Locally compact Stone–Weierstrass theorem and sharpness witnesses -/

namespace ZeroAtInftyContinuousMap

section StoneWeierstrass

private lemma toNonUnitalStarSubalgebraReal {X : Type*} [TopologicalSpace X]
    (A : NonUnitalSubalgebra ℝ C₀(X, ℝ)) :
    ∃ B : NonUnitalStarSubalgebra ℝ C₀(X, ℝ), (B : Set C₀(X, ℝ)) = A :=
  ⟨{ A with
      star_mem' := fun {f} hf ↦ by
        have hstar : star f = f := by
          ext x
          exact star_trivial (f x)
        rwa [hstar] },
    rfl⟩

section R1Space

variable {X : Type*} [TopologicalSpace X] [R1Space X]

private lemma toZeroAtInfty_mul_eq {R : Type*} [TopologicalSpace R] [CommRing R]
    [IsTopologicalRing R] (h₁ h₂ : C(OnePoint X, R)) :
    (h₁ * h₂).toZeroAtInfty =
      h₁.toZeroAtInfty * h₂.toZeroAtInfty + h₁ ∞ • h₂.toZeroAtInfty + h₂ ∞ • h₁.toZeroAtInfty := by
  ext x
  change h₁ x * h₂ x - h₁ ∞ * h₂ ∞ =
    (h₁ x - h₁ ∞) * (h₂ x - h₂ ∞) + h₁ ∞ * (h₂ x - h₂ ∞) + h₂ ∞ * (h₁ x - h₁ ∞)
  ring

private def onePointSubalgebra (A : NonUnitalSubalgebra ℝ C₀(X, ℝ)) :
    Subalgebra ℝ C(OnePoint X, ℝ) where
  carrier := {h : C(OnePoint X, ℝ) | h.toZeroAtInfty ∈ A}
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    change (h₁ * h₂).toZeroAtInfty ∈ A
    rw [toZeroAtInfty_mul_eq]
    exact add_mem (add_mem (mul_mem hh₁ hh₂) (A.toSubmodule.smul_mem (h₁ ∞) hh₂))
      (A.toSubmodule.smul_mem (h₂ ∞) hh₁)
  one_mem' := by
    change (1 : C(OnePoint X, ℝ)).toZeroAtInfty ∈ A
    have h1 : (1 : C(OnePoint X, ℝ)) = ContinuousMap.const (OnePoint X) 1 := rfl
    rw [h1, ContinuousMap.toZeroAtInfty_const]
    exact zero_mem A
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    change (h₁ + h₂).toZeroAtInfty ∈ A
    rw [ContinuousMap.toZeroAtInfty_add]
    exact add_mem hh₁ hh₂
  zero_mem' := by
    change (0 : C(OnePoint X, ℝ)).toZeroAtInfty ∈ A
    rw [ContinuousMap.toZeroAtInfty_zero]
    exact zero_mem A
  algebraMap_mem' r := by
    change (algebraMap ℝ C(OnePoint X, ℝ) r).toZeroAtInfty ∈ A
    have hr : algebraMap ℝ C(OnePoint X, ℝ) r = ContinuousMap.const (OnePoint X) r := rfl
    rw [hr, ContinuousMap.toZeroAtInfty_const]
    exact zero_mem A

private def onePointStarSubalgebra {𝕜 : Type*} [RCLike 𝕜]
    (A : NonUnitalStarSubalgebra 𝕜 C₀(X, 𝕜)) : StarSubalgebra 𝕜 C(OnePoint X, 𝕜) where
  carrier := {h : C(OnePoint X, 𝕜) | h.toZeroAtInfty ∈ A}
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    change (h₁ * h₂).toZeroAtInfty ∈ A
    rw [toZeroAtInfty_mul_eq]
    exact add_mem (add_mem (mul_mem hh₁ hh₂) (A.toSubmodule.smul_mem (h₁ ∞) hh₂))
      (A.toSubmodule.smul_mem (h₂ ∞) hh₁)
  one_mem' := by
    change (1 : C(OnePoint X, 𝕜)).toZeroAtInfty ∈ A
    have h1 : (1 : C(OnePoint X, 𝕜)) = ContinuousMap.const (OnePoint X) 1 := rfl
    rw [h1, ContinuousMap.toZeroAtInfty_const]
    exact zero_mem A
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    change (h₁ + h₂).toZeroAtInfty ∈ A
    rw [ContinuousMap.toZeroAtInfty_add]
    exact add_mem hh₁ hh₂
  zero_mem' := by
    change (0 : C(OnePoint X, 𝕜)).toZeroAtInfty ∈ A
    rw [ContinuousMap.toZeroAtInfty_zero]
    exact zero_mem A
  algebraMap_mem' r := by
    change (algebraMap 𝕜 C(OnePoint X, 𝕜) r).toZeroAtInfty ∈ A
    have hr : algebraMap 𝕜 C(OnePoint X, 𝕜) r = ContinuousMap.const (OnePoint X) r := rfl
    rw [hr, ContinuousMap.toZeroAtInfty_const]
    exact zero_mem A
  star_mem' {h} hh := by
    change (star h).toZeroAtInfty ∈ A
    rw [ContinuousMap.toZeroAtInfty_star]
    exact star_mem hh

/-- If `f` lies in a non-unital `ℝ`-subalgebra `A ⊆ C₀(X, ℝ)` on an `R₁` space `X`, then `|f|`
belongs to the topological closure of `A`. -/
theorem abs_mem_topologicalClosure {A : NonUnitalSubalgebra ℝ C₀(X, ℝ)} {f : C₀(X, ℝ)}
    (hf : f ∈ A) : |f| ∈ A.topologicalClosure := by
  let A₁ := onePointSubalgebra A
  have hf₁ : f.toOnePoint ∈ A₁ := by
    change f.toOnePoint.toZeroAtInfty ∈ A
    rwa [ContinuousMap.toZeroAtInfty_toOnePoint]
  have habs_eq : |f.toOnePoint| = |f|.toOnePoint := by
    ext p
    induction p using OnePoint.rec <;> simp
  have hmem : |f|.toOnePoint ∈ closure (A₁ : Set C(OnePoint X, ℝ)) := by
    rw [← habs_eq]
    exact ContinuousMap.abs_mem_subalgebra_closure A₁ ⟨f.toOnePoint, hf₁⟩
  have hmap : ContinuousMap.toZeroAtInftyCLM X ℝ ℝ |f|.toOnePoint ∈
      closure (ContinuousMap.toZeroAtInftyCLM X ℝ ℝ '' (A₁ : Set C(OnePoint X, ℝ))) :=
    image_closure_subset_closure_image (ContinuousMap.toZeroAtInftyCLM X ℝ ℝ).continuous
      ⟨|f|.toOnePoint, hmem, rfl⟩
  rw [ContinuousMap.toZeroAtInftyCLM_apply, ContinuousMap.toZeroAtInfty_toOnePoint] at hmap
  refine closure_mono ?_ hmap
  rintro _ ⟨h, hh, rfl⟩
  exact hh

/-- If `f, g` lie in a non-unital `ℝ`-subalgebra `A ⊆ C₀(X, ℝ)` on an `R₁` space `X`, then
`f ⊔ g` belongs to the topological closure of `A`. -/
theorem sup_mem_topologicalClosure {A : NonUnitalSubalgebra ℝ C₀(X, ℝ)} {f g : C₀(X, ℝ)}
    (hf : f ∈ A) (hg : g ∈ A) : f ⊔ g ∈ A.topologicalClosure := by
  have h_eq : f ⊔ g = (2⁻¹ : ℝ) • (f + g + |f - g|) := by
    ext x
    change max (f x) (g x) = 2⁻¹ * (f x + g x + |f x - g x|)
    rcases le_total (f x) (g x) with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  rw [h_eq]
  exact A.topologicalClosure.toSubmodule.smul_mem 2⁻¹
    (add_mem (add_mem (A.le_topologicalClosure hf) (A.le_topologicalClosure hg))
      (abs_mem_topologicalClosure (sub_mem hf hg)))

/-- If `f, g` lie in a non-unital `ℝ`-subalgebra `A ⊆ C₀(X, ℝ)` on an `R₁` space `X`, then
`f ⊓ g` belongs to the topological closure of `A`. -/
theorem inf_mem_topologicalClosure {A : NonUnitalSubalgebra ℝ C₀(X, ℝ)} {f g : C₀(X, ℝ)}
    (hf : f ∈ A) (hg : g ∈ A) : f ⊓ g ∈ A.topologicalClosure := by
  have h_eq : f ⊓ g = (2⁻¹ : ℝ) • (f + g - |f - g|) := by
    ext x
    change min (f x) (g x) = 2⁻¹ * (f x + g x - |f x - g x|)
    rcases le_total (f x) (g x) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  rw [h_eq]
  exact A.topologicalClosure.toSubmodule.smul_mem 2⁻¹
    (sub_mem (add_mem (A.le_topologicalClosure hf) (A.le_topologicalClosure hg))
      (abs_mem_topologicalClosure (sub_mem hf hg)))

/-- Every closed non-unital `ℝ`-subalgebra of `C₀(X, ℝ)` on an `R₁` space `X` is closed under
pointwise modulus. -/
theorem abs_mem_of_isClosed {A : NonUnitalSubalgebra ℝ C₀(X, ℝ)}
    (hA : IsClosed (A : Set C₀(X, ℝ))) {f : C₀(X, ℝ)} (hf : f ∈ A) : |f| ∈ A := by
  have hmem : |f| ∈ closure (A : Set C₀(X, ℝ)) := abs_mem_topologicalClosure hf
  rwa [hA.closure_eq] at hmem

/-- Every closed non-unital `ℝ`-subalgebra of `C₀(X, ℝ)` on an `R₁` space `X` is closed under
pointwise binary supremum. -/
theorem sup_mem_of_isClosed {A : NonUnitalSubalgebra ℝ C₀(X, ℝ)}
    (hA : IsClosed (A : Set C₀(X, ℝ))) {f g : C₀(X, ℝ)} (hf : f ∈ A) (hg : g ∈ A) :
    f ⊔ g ∈ A := by
  have hmem : f ⊔ g ∈ closure (A : Set C₀(X, ℝ)) := sup_mem_topologicalClosure hf hg
  rwa [hA.closure_eq] at hmem

/-- Every closed non-unital `ℝ`-subalgebra of `C₀(X, ℝ)` on an `R₁` space `X` is closed under
pointwise binary infimum. -/
theorem inf_mem_of_isClosed {A : NonUnitalSubalgebra ℝ C₀(X, ℝ)}
    (hA : IsClosed (A : Set C₀(X, ℝ))) {f g : C₀(X, ℝ)} (hf : f ∈ A) (hg : g ∈ A) :
    f ⊓ g ∈ A := by
  have hmem : f ⊓ g ∈ closure (A : Set C₀(X, ℝ)) := inf_mem_topologicalClosure hf hg
  rwa [hA.closure_eq] at hmem

/-- **Locally compact Stone–Weierstrass theorem (`RCLike` star-subalgebra form)**: on any `R₁`
topological space `X`, a non-unital `⋆`-subalgebra `A` of `C₀(X, 𝕜)` that separates points of `X`
and vanishes nowhere on `X` is uniformly dense (`A.topologicalClosure = ⊤`). -/
theorem nonUnitalStarSubalgebra_topologicalClosure_eq_top {𝕜 : Type*} [RCLike 𝕜]
    (A : NonUnitalStarSubalgebra 𝕜 C₀(X, 𝕜))
    (hsep : SeparatesPoints (A : Set C₀(X, 𝕜)))
    (hvan : VanishesNowhere (A : Set C₀(X, 𝕜))) :
    A.topologicalClosure = ⊤ := by
  let A₁ := onePointStarSubalgebra A
  have hsep₁ : A₁.SeparatesPoints := by
    intro p q hpq
    induction p using OnePoint.rec <;> induction q using OnePoint.rec
    · exact absurd rfl hpq
    · rename_i y
      obtain ⟨f, hfA, hfy⟩ := hvan y
      refine ⟨⇑f.toOnePoint, ⟨f.toOnePoint, ?_, rfl⟩, ?_⟩
      · change f.toOnePoint.toZeroAtInfty ∈ A
        rwa [ContinuousMap.toZeroAtInfty_toOnePoint]
      · simpa only [toOnePoint_infty, toOnePoint_coe] using hfy.symm
    · rename_i x
      obtain ⟨f, hfA, hfx⟩ := hvan x
      refine ⟨⇑f.toOnePoint, ⟨f.toOnePoint, ?_, rfl⟩, ?_⟩
      · change f.toOnePoint.toZeroAtInfty ∈ A
        rwa [ContinuousMap.toZeroAtInfty_toOnePoint]
      · simpa only [toOnePoint_coe, toOnePoint_infty] using hfx
    · rename_i x y
      have hxy : x ≠ y := fun h ↦ hpq (congrArg OnePoint.some h)
      obtain ⟨f, hfA, hfxy⟩ := hsep hxy
      refine ⟨⇑f.toOnePoint, ⟨f.toOnePoint, ?_, rfl⟩, ?_⟩
      · change f.toOnePoint.toZeroAtInfty ∈ A
        rwa [ContinuousMap.toZeroAtInfty_toOnePoint]
      · simpa only [toOnePoint_coe] using hfxy
  have htop : A₁.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A₁ hsep₁
  rw [NonUnitalStarAlgebra.eq_top_iff]
  intro g
  have hg₁ : g.toOnePoint ∈ closure (A₁ : Set C(OnePoint X, 𝕜)) := by
    change g.toOnePoint ∈ A₁.topologicalClosure
    rw [htop]
    exact StarSubalgebra.mem_top
  have hmap : ContinuousMap.toZeroAtInftyCLM X 𝕜 𝕜 g.toOnePoint ∈
      closure (ContinuousMap.toZeroAtInftyCLM X 𝕜 𝕜 '' (A₁ : Set C(OnePoint X, 𝕜))) :=
    image_closure_subset_closure_image (ContinuousMap.toZeroAtInftyCLM X 𝕜 𝕜).continuous
      ⟨g.toOnePoint, hg₁, rfl⟩
  rw [ContinuousMap.toZeroAtInftyCLM_apply, ContinuousMap.toZeroAtInfty_toOnePoint] at hmap
  refine closure_mono ?_ hmap
  rintro _ ⟨h, hh, rfl⟩
  exact hh

/-- **Locally compact Stone–Weierstrass theorem (real subalgebra form)**: on any `R₁` topological
space `X`, a non-unital `ℝ`-subalgebra `A` of `C₀(X, ℝ)` that separates points of `X` and vanishes
nowhere on `X` is uniformly dense (`A.topologicalClosure = ⊤`). -/
theorem nonUnitalSubalgebra_topologicalClosure_eq_top (A : NonUnitalSubalgebra ℝ C₀(X, ℝ))
    (hsep : SeparatesPoints (A : Set C₀(X, ℝ)))
    (hvan : VanishesNowhere (A : Set C₀(X, ℝ))) :
    A.topologicalClosure = ⊤ := by
  obtain ⟨B, hBA⟩ := toNonUnitalStarSubalgebraReal A
  have hBsep : SeparatesPoints (B : Set C₀(X, ℝ)) := hBA.symm ▸ hsep
  have hBvan : VanishesNowhere (B : Set C₀(X, ℝ)) := hBA.symm ▸ hvan
  have hBtop : B.topologicalClosure = ⊤ :=
    nonUnitalStarSubalgebra_topologicalClosure_eq_top B hBsep hBvan
  apply SetLike.ext'
  change closure (A : Set C₀(X, ℝ)) = univ
  rw [← hBA]
  exact congrArg SetLike.coe hBtop

end R1Space

section LocallyCompactT2

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

private lemma separatesPoints_and_vanishesNowhere_of_dense {𝕜 : Type*} [RCLike 𝕜]
    {S : Set C₀(X, 𝕜)} (hS : Dense S) :
    SeparatesPoints S ∧ VanishesNowhere S := by
  rw [Metric.dense_iff] at hS
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨v, hvx, hvy⟩ := exists_apply_eq_one_apply_eq_zero (𝕜 := 𝕜) hxy
    obtain ⟨f, hfv, hfS⟩ := hS v (1 / 3) (by positivity)
    rw [Metric.mem_ball, dist_eq_norm] at hfv
    refine ⟨f, hfS, fun h_eq ↦ ?_⟩
    have hfx : ‖f x - 1‖ < 1 / 3 := by
      have h1 : ‖(f - v) x‖ ≤ ‖f - v‖ := norm_coe_le_norm (f - v) x
      have h2 : (f - v) x = f x - 1 := by
        change f x - v x = f x - 1
        rw [hvx]
      linarith [h2 ▸ h1]
    have hfy : ‖f y‖ < 1 / 3 := by
      have h1 : ‖(f - v) y‖ ≤ ‖f - v‖ := norm_coe_le_norm (f - v) y
      have h2 : (f - v) y = f y := by
        change f y - v y = f y
        rw [hvy, sub_zero]
      linarith [h2 ▸ h1]
    have htri : (1 : ℝ) ≤ ‖f x - 1‖ + ‖f y‖ := by
      calc
        (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
        _ = ‖(1 - f x) + f y‖ := by rw [h_eq, sub_add_cancel]
        _ ≤ ‖1 - f x‖ + ‖f y‖ := norm_add_le (1 - f x) (f y)
        _ = ‖f x - 1‖ + ‖f y‖ := by rw [norm_sub_rev]
    linarith
  · obtain ⟨u, hux, -⟩ := exists_apply_eq_one (𝕜 := 𝕜) x
    obtain ⟨f, hfu, hfS⟩ := hS u (1 / 2) (by positivity)
    rw [Metric.mem_ball, dist_eq_norm] at hfu
    refine ⟨f, hfS, fun hfx0 ↦ ?_⟩
    have hfx : ‖f x - 1‖ < 1 / 2 := by
      have h1 : ‖(f - u) x‖ ≤ ‖f - u‖ := norm_coe_le_norm (f - u) x
      have h2 : (f - u) x = f x - 1 := by
        change f x - u x = f x - 1
        rw [hux]
      linarith [h2 ▸ h1]
    rw [hfx0, zero_sub, norm_neg, norm_one] at hfx
    linarith

/-- On a locally compact Hausdorff space `X` over `RCLike 𝕜`, a non-unital `⋆`-subalgebra `A` of
`C₀(X, 𝕜)` is uniformly dense if and only if `A` separates points of `X` and vanishes nowhere on
`X`. -/
theorem nonUnitalStarSubalgebra_topologicalClosure_eq_top_iff {𝕜 : Type*} [RCLike 𝕜]
    (A : NonUnitalStarSubalgebra 𝕜 C₀(X, 𝕜)) :
    A.topologicalClosure = ⊤ ↔
      SeparatesPoints (A : Set C₀(X, 𝕜)) ∧ VanishesNowhere (A : Set C₀(X, 𝕜)) := by
  refine ⟨fun htop ↦ ?_, fun ⟨hsep, hvan⟩ ↦
    nonUnitalStarSubalgebra_topologicalClosure_eq_top A hsep hvan⟩
  apply separatesPoints_and_vanishesNowhere_of_dense
  rw [dense_iff_closure_eq]
  exact congrArg SetLike.coe htop

/-- On a locally compact Hausdorff space `X`, a non-unital `ℝ`-subalgebra `A` of `C₀(X, ℝ)` is
uniformly dense if and only if `A` separates points of `X` and vanishes nowhere on `X`. -/
theorem nonUnitalSubalgebra_topologicalClosure_eq_top_iff
    (A : NonUnitalSubalgebra ℝ C₀(X, ℝ)) :
    A.topologicalClosure = ⊤ ↔
      SeparatesPoints (A : Set C₀(X, ℝ)) ∧ VanishesNowhere (A : Set C₀(X, ℝ)) := by
  refine ⟨fun htop ↦ ?_, fun ⟨hsep, hvan⟩ ↦
    nonUnitalSubalgebra_topologicalClosure_eq_top A hsep hvan⟩
  apply separatesPoints_and_vanishesNowhere_of_dense
  rw [dense_iff_closure_eq]
  exact congrArg SetLike.coe htop

end LocallyCompactT2

section SharpnessWitnesses

/-- The closed non-unital subalgebra `{f ∈ C₀(ℝ, ℝ) | f 0 = 0}` on `ℝ`, witnessing that point
separation alone does not imply uniform density when nowhere vanishing fails. -/
def vanishingAtZeroSubalgebra : NonUnitalSubalgebra ℝ C₀(ℝ, ℝ) where
  carrier := {f : C₀(ℝ, ℝ) | f 0 = 0}
  mul_mem' {f g} hf hg := by
    change f 0 * g 0 = 0
    rw [hf, zero_mul]
  zero_mem' := rfl
  add_mem' {f g} hf hg := by
    change f 0 + g 0 = 0
    rw [hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change c • f 0 = 0
    rw [hf, smul_zero]

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.vanishingAtZeroSubalgebra`. -/
lemma vanishingAtZeroSubalgebra_def :
    (vanishingAtZeroSubalgebra : Set C₀(ℝ, ℝ)) = {f : C₀(ℝ, ℝ) | f 0 = 0} :=
  rfl

/-- Membership characterization for `vanishingAtZeroSubalgebra`. -/
@[simp, grind =]
theorem mem_vanishingAtZeroSubalgebra {f : C₀(ℝ, ℝ)} :
    f ∈ vanishingAtZeroSubalgebra ↔ f 0 = 0 :=
  Iff.rfl

/-- The subalgebra `vanishingAtZeroSubalgebra` is closed in `C₀(ℝ, ℝ)`. -/
theorem isClosed_vanishingAtZeroSubalgebra :
    IsClosed (vanishingAtZeroSubalgebra : Set C₀(ℝ, ℝ)) := by
  have hcont : Continuous (fun f : C₀(ℝ, ℝ) ↦ f 0) := by
    simpa only [funext (evalCLM_apply (α := ℝ) (β := ℝ) ℝ 0)] using
      (evalCLM (α := ℝ) (β := ℝ) ℝ 0).continuous
  exact isClosed_eq hcont continuous_const

/-- The subalgebra `vanishingAtZeroSubalgebra` separates all distinct points of `ℝ`. -/
theorem separatesPoints_vanishingAtZeroSubalgebra :
    SeparatesPoints (vanishingAtZeroSubalgebra : Set C₀(ℝ, ℝ)) := by
  intro x y hxy
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨f, hfy, hf0⟩ := exists_apply_eq_one_apply_eq_zero (𝕜 := ℝ) hxy.symm
    exact ⟨f, hf0, by rw [hf0, hfy]; norm_num⟩
  · have hx_sub : ({x} : Set ℝ) ⊆ ({0} ∪ {y})ᶜ := by
      rw [singleton_subset_iff, mem_compl_iff, mem_union, mem_singleton_iff, mem_singleton_iff]
      push Not
      exact ⟨hx0, hxy⟩
    obtain ⟨f, hfx_on, hf_supp, -⟩ :=
      exists_eqOn_one_of_isCompact_subset_isOpen (isCompact_singleton (x := x))
        (isClosed_singleton.union isClosed_singleton).isOpen_compl hx_sub
    have hf0 : f 0 = 0 := by
      by_contra hne
      exact hf_supp hne (Or.inl rfl)
    have hfy : f y = 0 := by
      by_contra hne
      exact hf_supp hne (Or.inr rfl)
    have hfx : f x = 1 := hfx_on (mem_singleton x)
    exact ⟨f, hf0, by rw [hfx, hfy]; norm_num⟩

/-- The subalgebra `vanishingAtZeroSubalgebra` fails to vanish nowhere on `ℝ`. -/
theorem not_vanishesNowhere_vanishingAtZeroSubalgebra :
    ¬ VanishesNowhere (vanishingAtZeroSubalgebra : Set C₀(ℝ, ℝ)) := by
  rw [vanishesNowhere_iff]
  push Not
  exact ⟨0, fun _ hf ↦ hf⟩

/-- The topological closure of `vanishingAtZeroSubalgebra` is a proper subalgebra of `C₀(ℝ, ℝ)`. -/
theorem topologicalClosure_vanishingAtZeroSubalgebra_ne_top :
    vanishingAtZeroSubalgebra.topologicalClosure ≠ ⊤ := fun htop ↦
  not_vanishesNowhere_vanishingAtZeroSubalgebra
    ((nonUnitalSubalgebra_topologicalClosure_eq_top_iff vanishingAtZeroSubalgebra).mp htop).2

/-- The closed non-unital subalgebra `{f ∈ C₀(ℝ, ℝ) | ∀ x, f (-x) = f x}` of even functions on
`ℝ`, witnessing that nowhere vanishing alone does not imply uniform density when point separation
fails. -/
def evenSubalgebra : NonUnitalSubalgebra ℝ C₀(ℝ, ℝ) where
  carrier := {f : C₀(ℝ, ℝ) | ∀ x : ℝ, f (-x) = f x}
  mul_mem' {f g} hf hg x := by
    change f (-x) * g (-x) = f x * g x
    rw [hf x, hg x]
  zero_mem' _ := rfl
  add_mem' {f g} hf hg x := by
    change f (-x) + g (-x) = f x + g x
    rw [hf x, hg x]
  smul_mem' c {f} hf x := by
    change c • f (-x) = c • f x
    rw [hf x]

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.evenSubalgebra`. -/
lemma evenSubalgebra_def :
    (evenSubalgebra : Set C₀(ℝ, ℝ)) = {f : C₀(ℝ, ℝ) | ∀ x : ℝ, f (-x) = f x} :=
  rfl

/-- Membership characterization for `evenSubalgebra`. -/
@[simp, grind =]
theorem mem_evenSubalgebra {f : C₀(ℝ, ℝ)} :
    f ∈ evenSubalgebra ↔ ∀ x : ℝ, f (-x) = f x :=
  Iff.rfl

/-- The subalgebra `evenSubalgebra` is closed in `C₀(ℝ, ℝ)`. -/
theorem isClosed_evenSubalgebra :
    IsClosed (evenSubalgebra : Set C₀(ℝ, ℝ)) := by
  have h_eq : (evenSubalgebra : Set C₀(ℝ, ℝ)) = ⋂ x : ℝ, {f : C₀(ℝ, ℝ) | f (-x) = f x} := by
    ext f
    simp
  rw [h_eq]
  refine isClosed_iInter fun x ↦ ?_
  have hcont1 : Continuous (fun f : C₀(ℝ, ℝ) ↦ f (-x)) := by
    simpa only [funext (evalCLM_apply (α := ℝ) (β := ℝ) ℝ (-x))] using
      (evalCLM (α := ℝ) (β := ℝ) ℝ (-x)).continuous
  have hcont2 : Continuous (fun f : C₀(ℝ, ℝ) ↦ f x) := by
    simpa only [funext (evalCLM_apply (α := ℝ) (β := ℝ) ℝ x)] using
      (evalCLM (α := ℝ) (β := ℝ) ℝ x).continuous
  exact isClosed_eq hcont1 hcont2

/-- The subalgebra `evenSubalgebra` vanishes nowhere on `ℝ`, witnessed by `invOneAddSq`. -/
theorem vanishesNowhere_evenSubalgebra :
    VanishesNowhere (evenSubalgebra : Set C₀(ℝ, ℝ)) := by
  intro x
  refine ⟨invOneAddSq, fun y ↦ ?_, ?_⟩
  · rw [invOneAddSq_apply, invOneAddSq_apply, neg_sq]
  · rw [invOneAddSq_apply]
    positivity

/-- The subalgebra `evenSubalgebra` fails to separate `1` and `-1` in `ℝ`. -/
theorem not_separatesPoints_evenSubalgebra :
    ¬ SeparatesPoints (evenSubalgebra : Set C₀(ℝ, ℝ)) := by
  intro hsep
  obtain ⟨f, hf_even, hne⟩ := hsep (by norm_num : (-1 : ℝ) ≠ 1)
  exact hne (hf_even 1)

/-- The topological closure of `evenSubalgebra` is a proper subalgebra of `C₀(ℝ, ℝ)`. -/
theorem topologicalClosure_evenSubalgebra_ne_top :
    evenSubalgebra.topologicalClosure ≠ ⊤ := fun htop ↦
  not_separatesPoints_evenSubalgebra
    ((nonUnitalSubalgebra_topologicalClosure_eq_top_iff evenSubalgebra).mp htop).1

end SharpnessWitnesses

end StoneWeierstrass

end ZeroAtInftyContinuousMap
