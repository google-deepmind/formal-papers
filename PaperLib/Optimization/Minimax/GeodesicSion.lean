/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Geodesic Convexity and Sion's Minimax Theorem on Geodesic Spaces

Geodesic convexity and quasiconvexity of functions on pseudometric spaces, characterizations along
canonical geodesic bicombings in $\mathrm{CAT}(0)$ spaces and affine segments in real inner product
spaces, and Sion's minimax theorem on geodesic pseudometric spaces (including all $\mathrm{CAT}(0)$
and Hadamard spaces) via Komiya's topological connectivity argument.

## Main declarations

- `Metric.GeodesicConvexOn`, `Metric.GeodesicConcaveOn`, `Metric.GeodesicQuasiconvexOn`,
  `Metric.GeodesicQuasiconcaveOn`: geodesic (quasi-)convexity predicates and segment API.
- `Metric.geodesicConvexOn_iff_catZeroGeodesic`, `Metric.geodesicQuasiconvexOn_iff_catZeroGeodesic`,
  `Metric.IsGeodesicallyConvex.isPreconnected`, `Metric.isGeodesicallyConvex_iff_convex`,
  `Metric.geodesicConvexOn_iff_convexOn`, `Metric.geodesicQuasiconvexOn_iff_quasiconvexOn`:
  $\mathrm{CAT}(0)$, preconnectedness, and inner-product equivalences.
- `Optimization.minimax_of_geodesicQuasiconvexOn`,
  `Optimization.iInf_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn`,
  `Optimization.iSup_iInf_eq_iInf_iSup_of_geodesicQuasiconvexOn`,
  `Optimization.exists_isSaddlePointOn_of_geodesicQuasiconvexOn`,
  `Optimization.maximinValue_eq_minimaxValue_of_geodesicQuasiconvexOn_compact_right`: order,
  `EReal`, saddle-point, and guarded real geodesic Sion minimax theorems.

## References

* Man-Chung Yue, Yves Rychener, Daniel Kuhn, Viet Anh Nguyen, *A Geometric Unification of
  Distributionally Robust Covariance Estimators: Shrinking the Spectrum by Inflating the
  Ambiguity Set*, arXiv:2405.20124 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function OrderDual Set
open scoped Topology

namespace Metric

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

private lemma geodConvex_mem {C : Set X} (hC : IsGeodesicallyConvex C) {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hx : x ∈ C) (hy : y ∈ C) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ C := isGeodesicallyConvex_iff.mp hC hγ hx hy t ht

/-- Geodesic convexity of $f : X \to \mathbb{R}$ along minimizing geodesic segments in $C$. -/
@[expose] def GeodesicConvexOn (C : Set X) (f : X → ℝ) : Prop :=
  IsGeodesicallyConvex C ∧ ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
    TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C → ConvexOn ℝ (Icc 0 1) (f ∘ γ)

/-- Definitional equality for `Metric.GeodesicConvexOn`. -/
theorem geodesicConvexOn_def (C : Set X) (f : X → ℝ) :
    GeodesicConvexOn C f = (IsGeodesicallyConvex C ∧ ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
      TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C → ConvexOn ℝ (Icc 0 1) (f ∘ γ)) := rfl

/-- Logical characterization of `Metric.GeodesicConvexOn`. -/
theorem geodesicConvexOn_iff {C : Set X} {f : X → ℝ} :
    GeodesicConvexOn C f ↔ IsGeodesicallyConvex C ∧ ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
      TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C → ConvexOn ℝ (Icc 0 1) (f ∘ γ) := Iff.rfl

/-- Geodesic concavity of $f : X \to \mathbb{R}$ along minimizing geodesic segments in $C$. -/
@[expose] def GeodesicConcaveOn (C : Set X) (f : X → ℝ) : Prop :=
  IsGeodesicallyConvex C ∧ ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
    TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C → ConcaveOn ℝ (Icc 0 1) (f ∘ γ)

/-- Definitional equality for `Metric.GeodesicConcaveOn`. -/
theorem geodesicConcaveOn_def (C : Set X) (f : X → ℝ) :
    GeodesicConcaveOn C f = (IsGeodesicallyConvex C ∧ ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
      TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C → ConcaveOn ℝ (Icc 0 1) (f ∘ γ)) := rfl

/-- Logical characterization of `Metric.GeodesicConcaveOn`. -/
theorem geodesicConcaveOn_iff {C : Set X} {f : X → ℝ} :
    GeodesicConcaveOn C f ↔ IsGeodesicallyConvex C ∧ ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
      TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C → ConcaveOn ℝ (Icc 0 1) (f ∘ γ) := Iff.rfl

/-- Geodesic concavity of $f$ on $C$ is equivalent to geodesic convexity of $-f$ on $C$. -/
theorem geodesicConcaveOn_iff_neg {C : Set X} {f : X → ℝ} :
    GeodesicConcaveOn C f ↔ GeodesicConvexOn C (fun x ↦ -f x) :=
  and_congr_right' <| forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ neg_convexOn_iff.symm

/-- Pointwise negation turns `GeodesicConcaveOn` into `GeodesicConvexOn`. -/
@[simp] theorem geodesicConcaveOn_neg_iff {C : Set X} {f : X → ℝ} :
    GeodesicConcaveOn C (fun x ↦ -f x) ↔ GeodesicConvexOn C f := by
  rw [geodesicConcaveOn_iff_neg]; simp

/-- Geodesic quasiconvexity of $f : X \to \beta$ on $C$ via geodesically convex sublevel sets. -/
@[expose] def GeodesicQuasiconvexOn {β : Type*} [LE β] (C : Set X) (f : X → β) : Prop :=
  IsGeodesicallyConvex C ∧ ∀ b : β, IsGeodesicallyConvex {x ∈ C | f x ≤ b}

/-- Definitional equality for `Metric.GeodesicQuasiconvexOn`. -/
theorem geodesicQuasiconvexOn_def {β : Type*} [LE β] (C : Set X) (f : X → β) :
    GeodesicQuasiconvexOn C f =
      (IsGeodesicallyConvex C ∧ ∀ b : β, IsGeodesicallyConvex {x ∈ C | f x ≤ b}) := rfl

/-- Logical characterization of `Metric.GeodesicQuasiconvexOn`. -/
theorem geodesicQuasiconvexOn_iff {β : Type*} [LE β] {C : Set X} {f : X → β} :
    GeodesicQuasiconvexOn C f ↔
      IsGeodesicallyConvex C ∧ ∀ b : β, IsGeodesicallyConvex {x ∈ C | f x ≤ b} := Iff.rfl

/-- A function geodesically quasiconvex on $C$ has geodesically convex domain $C$. -/
theorem GeodesicQuasiconvexOn.isGeodesicallyConvex {β : Type*} [LE β] {C : Set X} {f : X → β}
    (hf : GeodesicQuasiconvexOn C f) : IsGeodesicallyConvex C := hf.1

/-- Sublevel sets $\{x \in C \mid f(x) \le b\}$ of `GeodesicQuasiconvexOn` functions are convex. -/
theorem GeodesicQuasiconvexOn.isGeodesicallyConvex_sublevel {β : Type*} [LE β] {C : Set X}
    {f : X → β} (hf : GeodesicQuasiconvexOn C f) (b : β) :
    IsGeodesicallyConvex {x ∈ C | f x ≤ b} := hf.2 b

/-- Geodesic quasiconcavity of $f : X \to \beta$ on $C$ via geodesically convex superlevel sets. -/
@[expose] def GeodesicQuasiconcaveOn {β : Type*} [LE β] (C : Set X) (f : X → β) : Prop :=
  IsGeodesicallyConvex C ∧ ∀ b : β, IsGeodesicallyConvex {x ∈ C | b ≤ f x}

/-- Definitional equality for `Metric.GeodesicQuasiconcaveOn`. -/
theorem geodesicQuasiconcaveOn_def {β : Type*} [LE β] (C : Set X) (f : X → β) :
    GeodesicQuasiconcaveOn C f =
      (IsGeodesicallyConvex C ∧ ∀ b : β, IsGeodesicallyConvex {x ∈ C | b ≤ f x}) := rfl

/-- Logical characterization of `Metric.GeodesicQuasiconcaveOn`. -/
theorem geodesicQuasiconcaveOn_iff {β : Type*} [LE β] {C : Set X} {f : X → β} :
    GeodesicQuasiconcaveOn C f ↔
      IsGeodesicallyConvex C ∧ ∀ b : β, IsGeodesicallyConvex {x ∈ C | b ≤ f x} := Iff.rfl

/-- A function geodesically quasiconcave on $C$ has geodesically convex domain $C$. -/
theorem GeodesicQuasiconcaveOn.isGeodesicallyConvex {β : Type*} [LE β] {C : Set X} {f : X → β}
    (hf : GeodesicQuasiconcaveOn C f) : IsGeodesicallyConvex C := hf.1

/-- Passing to the dual order `βᵒᵈ` turns `GeodesicQuasiconvexOn` into `GeodesicQuasiconcaveOn`. -/
theorem GeodesicQuasiconvexOn.dual {β : Type*} [LE β] {C : Set X} {f : X → β}
    (hf : GeodesicQuasiconvexOn C f) : GeodesicQuasiconcaveOn C (toDual ∘ f) :=
  ⟨hf.1, fun b ↦ hf.2 (ofDual b)⟩

/-- Passing to the dual order `βᵒᵈ` turns `GeodesicQuasiconcaveOn` into `GeodesicQuasiconvexOn`. -/
theorem GeodesicQuasiconcaveOn.dual {β : Type*} [LE β] {C : Set X} {f : X → β}
    (hf : GeodesicQuasiconcaveOn C f) : GeodesicQuasiconvexOn C (toDual ∘ f) :=
  ⟨hf.1, fun b ↦ hf.2 (ofDual b)⟩

/-- Pointwise negation turns real-valued `GeodesicQuasiconcaveOn` into `GeodesicQuasiconvexOn`. -/
@[simp] theorem geodesicQuasiconcaveOn_neg_iff {C : Set X} {f : X → ℝ} :
    GeodesicQuasiconcaveOn C (fun x ↦ -f x) ↔ GeodesicQuasiconvexOn C f := by
  refine and_congr_right' ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩ <;> convert h (-b) using 1 <;> ext x <;>
    exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, by linarith⟩⟩

/-- Two-point geodesic-segment characterization of `Metric.GeodesicConvexOn`. -/
theorem geodesicConvexOn_iff_forall_segment {C : Set X} {f : X → ℝ} :
    GeodesicConvexOn C f ↔ IsGeodesicallyConvex C ∧ ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
      TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C →
        ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f x + t * f y := by
  refine ⟨fun ⟨hC, hf⟩ ↦ ⟨hC, fun γ x y hγ hx hy t ht ↦ ?_⟩,
    fun ⟨hC, hseg⟩ ↦ ⟨hC, fun γ x y hγ hx hy ↦
      ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩⟩⟩
  · simpa only [Function.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add, hγ.source,
      hγ.target] using (hf hγ hx hy).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  · have ha_eq : a = 1 - b := by linarith
    have hline : a * s₁ + b * s₂ = AffineMap.lineMap s₁ s₂ b := by
      rw [AffineMap.lineMap_apply_ring', ha_eq]; ring
    simp only [Function.comp_apply, smul_eq_mul]; rw [hline, ha_eq]
    exact hseg (hγ.comp_lineMap hs₁ hs₂) (geodConvex_mem hC hγ hx hy hs₁)
      (geodConvex_mem hC hγ hx hy hs₂) b ⟨hb, by linarith⟩

/-- Segment characterization $f(\gamma(t)) \le \max(f(x), f(y))$ of `GeodesicQuasiconvexOn`. -/
theorem geodesicQuasiconvexOn_iff_forall_segment {β : Type*} [LinearOrder β] {C : Set X}
    {f : X → β} : GeodesicQuasiconvexOn C f ↔ IsGeodesicallyConvex C ∧ ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
      TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C →
        ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ≤ max (f x) (f y) :=
  ⟨fun ⟨hC, hf⟩ ↦ ⟨hC, fun _ _ _ hγ hx hy _ ht ↦
      (geodConvex_mem (hf (max _ _)) hγ ⟨hx, le_max_left _ _⟩ ⟨hy, le_max_right _ _⟩ ht).2⟩,
    fun ⟨hC, hseg⟩ ↦ ⟨hC, fun _ ↦ isGeodesicallyConvex_iff.mpr fun _ _ _ hγ hx hy t ht ↦
      ⟨geodConvex_mem hC hγ hx.1 hy.1 ht, (hseg hγ hx.1 hy.1 t ht).trans (max_le hx.2 hy.2)⟩⟩⟩

/-- Segment characterization $\min(f(x), f(y)) \le f(\gamma(t))$ of `GeodesicQuasiconcaveOn`. -/
theorem geodesicQuasiconcaveOn_iff_forall_segment {β : Type*} [LinearOrder β] {C : Set X}
    {f : X → β} : GeodesicQuasiconcaveOn C f ↔ IsGeodesicallyConvex C ∧ ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄,
      TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C →
        ∀ t ∈ Icc (0 : ℝ) 1, min (f x) (f y) ≤ f (γ t) :=
  geodesicQuasiconvexOn_iff_forall_segment (β := βᵒᵈ)

/-- Every geodesically convex real-valued function on $C$ is geodesically quasiconvex on $C$. -/
theorem GeodesicConvexOn.geodesicQuasiconvexOn {C : Set X} {f : X → ℝ}
    (hf : GeodesicConvexOn C f) : GeodesicQuasiconvexOn C f := by
  rw [geodesicQuasiconvexOn_iff_forall_segment]; refine ⟨hf.1, fun γ x y hγ hx hy t ht ↦ ?_⟩
  have hle := (geodesicConvexOn_iff_forall_segment.mp hf).2 hγ hx hy t ht
  nlinarith [ht.1, ht.2, le_max_left (f x) (f y), le_max_right (f x) (f y)]

/-- Every geodesically concave real-valued function on $C$ is geodesically quasiconcave on $C$. -/
theorem GeodesicConcaveOn.geodesicQuasiconcaveOn {C : Set X} {f : X → ℝ}
    (hf : GeodesicConcaveOn C f) : GeodesicQuasiconcaveOn C f := by
  simpa using
    geodesicQuasiconcaveOn_neg_iff.mpr (geodesicConcaveOn_iff_neg.mp hf).geodesicQuasiconvexOn

/-- Constant functions are geodesically convex on any geodesically convex subset $C$. -/
theorem geodesicConvexOn_const (c : ℝ) {C : Set X} (hC : IsGeodesicallyConvex C) :
    GeodesicConvexOn C (fun _ ↦ c) := ⟨hC, fun _ _ _ _ _ _ ↦ convexOn_const c (convex_Icc 0 1)⟩

/-- Geodesically convex functions on $C$ are closed under pointwise addition. -/
theorem GeodesicConvexOn.add {C : Set X} {f g : X → ℝ} (hf : GeodesicConvexOn C f)
    (hg : GeodesicConvexOn C g) : GeodesicConvexOn C (fun x ↦ f x + g x) :=
  ⟨hf.1, fun _ _ _ hγ hx hy ↦ (hf.2 hγ hx hy).add (hg.2 hγ hx hy)⟩

/-- Geodesically convex functions on $C$ are closed under nonnegative scalar multiplication. -/
theorem GeodesicConvexOn.smul {C : Set X} {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : GeodesicConvexOn C f) : GeodesicConvexOn C (fun x ↦ c * f x) :=
  ⟨hf.1, fun _ _ _ hγ hx hy ↦ (hf.2 hγ hx hy).smul hc⟩

/-- Adding a real constant on the left preserves `GeodesicConvexOn`. -/
theorem GeodesicConvexOn.const_add {C : Set X} {f : X → ℝ} (c : ℝ) (hf : GeodesicConvexOn C f) :
    GeodesicConvexOn C (fun x ↦ c + f x) := (geodesicConvexOn_const c hf.1).add hf

/-- Restriction of `GeodesicQuasiconvexOn` on $C$ to $C \cap D$ for geodesically convex $D$. -/
theorem GeodesicQuasiconvexOn.restrict {β : Type*} [LE β] {C D : Set X} {f : X → β}
    (hf : GeodesicQuasiconvexOn C f) (hD : IsGeodesicallyConvex D) :
    GeodesicQuasiconvexOn (C ∩ D) f :=
  ⟨hf.1.inter hD, fun b ↦ (show {x ∈ C ∩ D | f x ≤ b} = D ∩ {x ∈ C | f x ≤ b} from Set.ext fun _ ↦
    ⟨fun ⟨⟨hxC, hxD⟩, hle⟩ ↦ ⟨hxD, hxC, hle⟩,
      fun ⟨hxD, hxC, hle⟩ ↦ ⟨⟨hxC, hxD⟩, hle⟩⟩) ▸ hD.inter (hf.2 b)⟩

/-- Monotone post-composition preserves `GeodesicQuasiconvexOn` out of a linear order. -/
theorem GeodesicQuasiconvexOn.monotone_comp {β γ : Type*} [LinearOrder β] [Preorder γ]
    {C : Set X} {f : X → β} {g : β → γ} (hg : Monotone g) (hf : GeodesicQuasiconvexOn C f) :
    GeodesicQuasiconvexOn C (g ∘ f) := by
  refine ⟨hf.1, fun c ↦ isGeodesicallyConvex_iff.mpr fun η x y hη hx hy t ht ↦
    ⟨geodConvex_mem hf.1 hη hx.1 hy.1 ht, ?_⟩⟩
  have hmax := (geodesicQuasiconvexOn_iff_forall_segment.mp hf).2 hη hx.1 hy.1 t ht
  rcases le_total (f x) (f y) with hxy | hyx
  · exact (hg ((max_eq_right hxy ▸ hmax) : f (η t) ≤ f y)).trans hy.2
  · exact (hg ((max_eq_left hyx ▸ hmax) : f (η t) ≤ f x)).trans hx.2

/-- Monotone post-composition preserves `GeodesicQuasiconcaveOn` out of a linear order. -/
theorem GeodesicQuasiconcaveOn.monotone_comp {β γ : Type*} [LinearOrder β] [Preorder γ]
    {C : Set X} {f : X → β} {g : β → γ} (hg : Monotone g) (hf : GeodesicQuasiconcaveOn C f) :
    GeodesicQuasiconcaveOn C (g ∘ f) := (hf.dual.monotone_comp (γ := γᵒᵈ) hg.dual).dual
end PseudoMetricSpace

section GeodesicAndCATZero
/-- Every geodesically convex subset of a geodesic pseudometric space is preconnected. -/
theorem IsGeodesicallyConvex.isPreconnected {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {C : Set X} (hC : IsGeodesicallyConvex C) : IsPreconnected C := by
  intro U V hU hV hUV ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have himg_sub : γ '' Icc (0 : ℝ) 1 ⊆ C :=
    fun _ ⟨t, ht, h⟩ ↦ h ▸ geodConvex_mem hC hγ hxC hyC ht
  obtain ⟨z, hz_img, hzUV⟩ := (isPreconnected_Icc.image γ hγ.continuousOn) U V hU hV
    (himg_sub.trans hUV) ⟨x, ⟨0, left_mem_Icc.2 zero_le_one, hγ.source⟩, hxU⟩
    ⟨y, ⟨1, right_mem_Icc.2 zero_le_one, hγ.target⟩, hyV⟩
  exact ⟨z, himg_sub hz_img, hzUV⟩

/-- In a $\mathrm{CAT}(0)$ space, $x \mapsto d(x, p)^2$ is geodesically convex on $C$. -/
theorem geodesicConvexOn_dist_sq_const {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X]
    {C : Set X} (hC : IsGeodesicallyConvex C) (p : X) :
    GeodesicConvexOn C (fun x ↦ dist x p ^ 2) := by
  rw [geodesicConvexOn_iff_forall_segment]; refine ⟨hC, fun γ x y hγ _ _ t ht ↦ ?_⟩
  have hcmp := hγ.dist_sq_le p ht
  rw [dist_comm p (γ t), dist_comm p x, dist_comm p y] at hcmp
  linarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (dist x y))]

/-- $\mathrm{CAT}(0)$ characterization of `GeodesicConvexOn` along `TauCeti.catZeroGeodesic`. -/
theorem geodesicConvexOn_iff_catZeroGeodesic {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {C : Set X} {f : X → ℝ} :
    GeodesicConvexOn C f ↔ IsGeodesicallyConvex C ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Icc (0 : ℝ) 1,
      f (TauCeti.catZeroGeodesic x y t) ≤ (1 - t) * f x + t * f y := by
  rw [geodesicConvexOn_iff_forall_segment]
  exact and_congr_right' ⟨fun h x hx y hy t ht ↦
    h (TauCeti.isGeodesicSegment_catZeroGeodesic x y) hx hy t ht,
    fun h _ _ _ hγ hx hy t ht ↦ hγ.eq_catZeroGeodesic ht ▸ h _ hx _ hy t ht⟩

/-- $\mathrm{CAT}(0)$ characterization of `GeodesicQuasiconvexOn` via `TauCeti.catZeroGeodesic`. -/
theorem geodesicQuasiconvexOn_iff_catZeroGeodesic {X β : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] [LinearOrder β] {C : Set X} {f : X → β} :
    GeodesicQuasiconvexOn C f ↔ IsGeodesicallyConvex C ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Icc (0 : ℝ) 1,
      f (TauCeti.catZeroGeodesic x y t) ≤ max (f x) (f y) := by
  rw [geodesicQuasiconvexOn_iff_forall_segment]
  exact and_congr_right' ⟨fun h x hx y hy t ht ↦
    h (TauCeti.isGeodesicSegment_catZeroGeodesic x y) hx hy t ht,
    fun h _ _ _ hγ hx hy t ht ↦ hγ.eq_catZeroGeodesic ht ▸ h _ hx _ hy t ht⟩
end GeodesicAndCATZero

section InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, `IsGeodesicallyConvex C` coincides with `Convex ℝ C`. -/
theorem isGeodesicallyConvex_iff_convex {C : Set E} : IsGeodesicallyConvex C ↔ Convex ℝ C := by
  rw [isGeodesicallyConvex_iff]
  refine ⟨fun hC x hx y hy a b ha hb hab ↦ ?_, fun hC γ x y hγ hx hy t ht ↦ ?_⟩
  · have hline : a • x + b • y = AffineMap.lineMap x y b := by
      rw [AffineMap.lineMap_apply_module]; congr 1; exact congrArg (· • x) (by linarith)
    exact hline ▸ hC (TauCeti.isGeodesicSegment_lineMap x y) hx hy b ⟨hb, by linarith⟩
  · rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module]
    exact hC hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- On a real inner product space, `Metric.GeodesicConvexOn C f` coincides with `ConvexOn ℝ C f`. -/
theorem geodesicConvexOn_iff_convexOn {C : Set E} {f : E → ℝ} :
    GeodesicConvexOn C f ↔ ConvexOn ℝ C f := by
  rw [geodesicConvexOn_iff_forall_segment, ConvexOn, isGeodesicallyConvex_iff_convex]
  refine and_congr_right' ⟨fun h x hx y hy a b ha hb hab ↦ ?_, fun h γ x y hγ hx hy t ht ↦ ?_⟩
  · have ha_eq : a = 1 - b := by linarith
    simp only [smul_eq_mul]; rw [show a • x + b • y = AffineMap.lineMap x y b by
      rw [AffineMap.lineMap_apply_module, ha_eq], ha_eq]
    exact h (TauCeti.isGeodesicSegment_lineMap x y) hx hy b ⟨hb, by linarith⟩
  · rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module]
    simpa only [smul_eq_mul] using h hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- On a real inner product space, `GeodesicConcaveOn C f` coincides with `ConcaveOn ℝ C f`. -/
theorem geodesicConcaveOn_iff_concaveOn {C : Set E} {f : E → ℝ} :
    GeodesicConcaveOn C f ↔ ConcaveOn ℝ C f :=
  geodesicConcaveOn_iff_neg.trans <| geodesicConvexOn_iff_convexOn.trans neg_convexOn_iff

/-- On a real inner product space, `GeodesicQuasiconvexOn C f` equals `QuasiconvexOn ℝ C f`. -/
theorem geodesicQuasiconvexOn_iff_quasiconvexOn {β : Type*} [LinearOrder β] {C : Set E}
    {f : E → β} : GeodesicQuasiconvexOn C f ↔ QuasiconvexOn ℝ C f := by
  simp only [GeodesicQuasiconvexOn, QuasiconvexOn, isGeodesicallyConvex_iff_convex]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨QuasiconvexOn.convex h, h⟩⟩

/-- On a real inner product space, `GeodesicQuasiconcaveOn C f` equals `QuasiconcaveOn ℝ C f`. -/
theorem geodesicQuasiconcaveOn_iff_quasiconcaveOn {β : Type*} [LinearOrder β] {C : Set E}
    {f : E → β} : GeodesicQuasiconcaveOn C f ↔ QuasiconcaveOn ℝ C f :=
  geodesicQuasiconvexOn_iff_quasiconvexOn (β := βᵒᵈ)
end InnerProductSpace
end Metric

/-! ### Geodesic Sion minimax theorem via Komiya's connectivity argument -/

namespace Optimization
section KomiyaGeodesicHelpers
variable {E F β : Type*} [LinearOrder β]

private def geodSublevelLeft (X : Set E) (f : E → F → β) (b : β) (z : F) : Set X := {x | f x z ≤ b}

private def geodSegmentSet (X : Set E) (f : E → F → β) (γ : ℝ → F) (b b' : β) (y : F) :
    Set (Icc (0 : ℝ) 1) := {s | geodSublevelLeft X f b (γ s) ⊆ geodSublevelLeft X f b' y}

section FixedSublevel
variable {X : Set E} {Y : Set F} {f : E → F → β}

private lemma monotone_geodSublevelLeft {u v : β} (z : F) (h : u ≤ v) :
    geodSublevelLeft X f u z ⊆ geodSublevelLeft X f v z := fun _ hxu ↦ hxu.trans h

private lemma disjoint_geodSublevelLeft {a : E} {b : β} {y₁ y₂ : F}
    (ha : ∀ x ∈ X, f a y₁ ⊔ f a y₂ ≤ f x y₁ ⊔ f x y₂) (hb : b < f a y₁ ⊔ f a y₂) :
    Disjoint (geodSublevelLeft X f b y₁) (geodSublevelLeft X f b y₂) := by
  rw [Set.disjoint_iff]; rintro ⟨x, hx⟩ ⟨hx₁, hx₂⟩
  exact hb.not_ge ((ha x hx).trans (sup_le hx₁ hx₂))

private lemma nonempty_geodSublevelLeft [TopologicalSpace E] (ne_X : X.Nonempty) (kX : IsCompact X)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X) {y : F} (hy : y ∈ Y) {b : β}
    (hb : ∀ y' ∈ Y, ∃ x ∈ X, f x y' ≤ b) : (geodSublevelLeft X f b y).Nonempty := by
  obtain ⟨x, hx, hx_le⟩ := (hlsc y hy).exists_isMinOn ne_X kX
  obtain ⟨x', hx', hx'b⟩ := hb y hy; exact ⟨⟨x, hx⟩, (hx_le hx').trans hx'b⟩

private lemma isClosed_geodSublevelLeft [TopologicalSpace E]
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X) (b : β) {y : F} (hy : y ∈ Y) :
    IsClosed (geodSublevelLeft X f b y) :=
  lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_restrict_iff.mpr (hlsc y hy)) b

variable [PseudoMetricSpace E] [TauCeti.IsGeodesicSpace E]
private lemma isPreconnected_geodSublevelLeft
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ f x y)) (b : β) {y : F}
    (hy : y ∈ Y) : IsPreconnected (geodSublevelLeft X f b y) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have himg : Subtype.val '' geodSublevelLeft X f b y = {x ∈ X | f x y ≤ b} := by
    ext x; simp [geodSublevelLeft, and_comm]
  exact himg ▸ ((hqconv y hy).isGeodesicallyConvex_sublevel b).isPreconnected

variable [PseudoMetricSpace F]
private lemma geodSublevelLeft_subset_or (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ f x y))
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ f x y))
    (cY : Metric.IsGeodesicallyConvex Y) (a : E) (b : β) {y₁ y₂ : F} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (ha : ∀ x ∈ X, f a y₁ ⊔ f a y₂ ≤ f x y₁ ⊔ f x y₂) (hb : b < f a y₁ ⊔ f a y₂) {γ : ℝ → F}
    (hγ : TauCeti.IsGeodesicSegment γ y₁ y₂) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    geodSublevelLeft X f b (γ s) ⊆ geodSublevelLeft X f b y₁ ∨
      geodSublevelLeft X f b (γ s) ⊆ geodSublevelLeft X f b y₂ := by
  have hγY : γ s ∈ Y := Metric.isGeodesicallyConvex_iff.mp cY hγ hy₁ hy₂ s hs
  have hunion :
      geodSublevelLeft X f b (γ s) ⊆ geodSublevelLeft X f b y₁ ∪ geodSublevelLeft X f b y₂ :=
    fun x hx ↦ inf_le_iff.mp (((Metric.geodesicQuasiconcaveOn_iff_forall_segment.mp
      (hqconc x.val x.property)).2 hγ hy₁ hy₂ s hs).trans hx)
  apply isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_geodSublevelLeft hqconv b hγY) _ _
    (isClosed_geodSublevelLeft hlsc b hy₁) (isClosed_geodSublevelLeft hlsc b hy₂) hunion
  simp [(disjoint_geodSublevelLeft ha hb).inter_eq]

private lemma isClosed_geodSegmentSet (ne_X : X.Nonempty) (kX : IsCompact X)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ f x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ f x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ f x y)) (a : E) (b b' : β)
    {y₁ y₂ : F} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (ha : ∀ x ∈ X, f a y₁ ⊔ f a y₂ ≤ f x y₁ ⊔ f x y₂)
    (hb : ∀ y ∈ Y, ∃ x ∈ X, f x y ≤ b) (hb' : b' < f a y₁ ⊔ f a y₂) (hbb' : b < b') {γ : ℝ → F}
    (hγ : TauCeti.IsGeodesicSegment γ y₁ y₂) : IsClosed (geodSegmentSet X f γ b b' y₁) := by
  rw [isClosed_iff_clusterPt]; intro s hs x hx
  have cY : Metric.IsGeodesicallyConvex Y := (hqconc x.val x.property).isGeodesicallyConvex
  let g : Icc (0 : ℝ) 1 → F := fun r ↦ γ r
  have hg_cont : Continuous g :=
      hγ.continuousOn.comp_continuous continuous_subtypeVal fun r ↦ r.property
  have hg_mem : ∀ r : Icc (0 : ℝ) 1, g r ∈ Y :=
    fun r ↦ Metric.isGeodesicallyConvex_iff.mp cY hγ hy₁ hy₂ r.val r.property
  have hg_within : Tendsto g (𝓝 s) (𝓝[Y] (g s)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg_cont.continuousAt.tendsto, .of_forall hg_mem⟩
  have husc_at : ∀ᶠ y in 𝓝[Y] (g s), f x y < b' :=
    husc x.val x.property (g s) (hg_mem s) b' (hx.trans_lt hbb')
  obtain ⟨r, hrJ, hxr⟩ := ((clusterPt_principal_iff_frequently.mp hs).and_eventually
    (hg_within.eventually husc_at)).exists
  rcases geodSublevelLeft_subset_or hlsc hqconv hqconc cY a b' hy₁ hy₂ ha hb' hγ r.property with
      hr₁ | hr₂
  · exact hr₁ hxr.le
  · refine False.elim ((nonempty_geodSublevelLeft ne_X kX hlsc (hg_mem r) hb).not_subset_empty ?_)
    exact (disjoint_geodSublevelLeft ha hb').inter_eq ▸
      subset_inter hrJ ((monotone_geodSublevelLeft (g r) hbb'.le).trans hr₂)

variable [TauCeti.IsGeodesicSpace F]
private lemma exists_lt_iInf_of_lt_iInf_of_sup_geodesic [DenselyOrdered β] (ne_X : X.Nonempty)
    (kX : IsCompact X) (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ f x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ f x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ f x y)) {y₁ y₂ : F} (hy₁ : y₁ ∈ Y)
    (hy₂ : y₂ ∈ Y) {t : β} (ht : ∀ x ∈ X, t < f x y₁ ⊔ f x y₂) : ∃ y₀ ∈ Y, ∀ x ∈ X, t < f x y₀ := by
  by_contra! hinfi_le
  obtain ⟨a, ha, ha_min⟩ := ((hlsc y₁ hy₁).sup (hlsc y₂ hy₂)).exists_isMinOn ne_X kX
  have cY : Metric.IsGeodesicallyConvex Y := (hqconc a ha).isGeodesicallyConvex
  have ha' : ∀ x ∈ X, f a y₁ ⊔ f a y₂ ≤ f x y₁ ⊔ f x y₂ := isMinOn_iff.mp ha_min
  obtain ⟨t', htt', ht'⟩ := exists_between (ht a ha)
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y₁ y₂
  let J₁ : Set (Icc (0 : ℝ) 1) := geodSegmentSet X f γ t t' y₁
  let symmIcc : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
    fun r ↦ ⟨1 - r.val, sub_nonneg.2 r.property.2, sub_le_self 1 r.property.1⟩
  have hsymm_cont : Continuous symmIcc :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtypeVal) _
  let J₂ : Set (Icc (0 : ℝ) 1) := symmIcc ⁻¹' geodSegmentSet X f (fun r ↦ γ (1 - r)) t t' y₂
  have mem_J₂_iff (s : Icc (0 : ℝ) 1) :
      s ∈ J₂ ↔ geodSublevelLeft X f t (γ s) ⊆ geodSublevelLeft X f t' y₂ := by
    simp [J₂, symmIcc, geodSegmentSet]
  have hJ₁_closed : IsClosed J₁ := isClosed_geodSegmentSet ne_X kX hlsc hqconv husc hqconc a t t'
    hy₁ hy₂ ha' hinfi_le ht' htt' hγ
  have hJ₂_closed : IsClosed J₂ := (isClosed_geodSegmentSet ne_X kX hlsc hqconv husc hqconc
    a t t' hy₂ hy₁ (fun x hx ↦ by simpa only [sup_comm] using ha' x hx) hinfi_le
    (by simpa only [sup_comm] using ht') htt' hγ.reverse).preimage hsymm_cont
  have hJ_disj : J₁ ∩ J₂ = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro s ⟨hs₁, hs₂⟩; rw [mem_J₂_iff] at hs₂
    have hsY : γ s ∈ Y := Metric.isGeodesicallyConvex_iff.mp cY hγ hy₁ hy₂ s.val s.property
    apply (nonempty_geodSublevelLeft ne_X kX hlsc hsY hinfi_le).not_subset_empty
    exact (disjoint_geodSublevelLeft ha' ht').inter_eq ▸ subset_inter hs₁ hs₂
  have hJ_union : (univ : Set (Icc (0 : ℝ) 1)) ⊆ J₁ ∪ J₂ := fun s _ ↦
    (geodSublevelLeft_subset_or hlsc hqconv hqconc cY a t' hy₁ hy₂ ha' ht' hγ s.property).imp
      (fun h₁ ↦ (monotone_geodSublevelLeft (γ s) htt'.le).trans h₁)
      (fun h₂ ↦ (mem_J₂_iff s).mpr ((monotone_geodSublevelLeft (γ s) htt'.le).trans h₂))
  have hpre : IsPreconnected (univ : Set (Icc (0 : ℝ) 1)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.coe_image_univ]
    exact isPreconnected_Icc
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre J₁ J₂ hJ₁_closed hJ₂_closed
    hJ_union (by simp [hJ_disj]) with hsub₁ | hsub₂
  · let s₁ : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    refine eq_empty_iff_forall_notMem.mp hJ_disj s₁ ⟨hsub₁ (mem_univ s₁), (mem_J₂_iff s₁).mpr ?_⟩
    change geodSublevelLeft X f t (γ 1) ⊆ _; rw [hγ.target]
    exact monotone_geodSublevelLeft y₂ htt'.le
  · let s₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    refine eq_empty_iff_forall_notMem.mp hJ_disj s₀ ⟨?_, hsub₂ (mem_univ s₀)⟩
    change geodSublevelLeft X f t (γ 0) ⊆ _; rw [hγ.source]
    exact monotone_geodSublevelLeft y₁ htt'.le
end FixedSublevel

private lemma exists_lt_iInf_of_lt_iInf_of_finite_geodesic [PseudoMetricSpace E]
    [TauCeti.IsGeodesicSpace E] [PseudoMetricSpace F] [TauCeti.IsGeodesicSpace F]
    [DenselyOrdered β] {X : Set E} {Y : Set F} {f : E → F → β} (ne_X : X.Nonempty)
    (kX : IsCompact X) (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ f x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ f x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ f x y)) {s : Set F} (hs : s.Finite)
    (hsY : s ⊆ Y) {t : β} (ht : ∀ x ∈ X, ∃ y ∈ s, t < f x y) : ∃ y₀ ∈ Y, ∀ x ∈ X, t < f x y₀ := by
  induction s, hs using Set.Finite.induction_on generalizing X with
  | empty => simpa using ht _ ne_X.choose_spec
  | @insert b s _ _ hrec =>
    have hb : b ∈ Y := hsY (mem_insert b s)
    let X' : Set E := X ∩ (fun x ↦ f x b) ⁻¹' Iic t
    rcases eq_empty_or_nonempty X' with hX'_empty | hX'_ne
    · exact ⟨b, hb, fun x hx ↦ not_le.mp fun hle ↦
        eq_empty_iff_forall_notMem.mp hX'_empty x ⟨hx, hle⟩⟩
    · have hX'X : X' ⊆ X := inter_subset_left
      have hqconv' : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X' (fun x ↦ f x y) := fun y hy ↦ by
        have hEq : X' = X ∩ {x ∈ X | f x b ≤ t} := by ext x; simp [X']
        exact hEq ▸ (hqconv y hy).restrict ((hqconv b hb).isGeodesicallyConvex_sublevel t)
      have ht_lt : ∀ x ∈ X', ∃ y ∈ s, t < f x y := fun x hx ↦ by
        rcases ht x hx.1 with ⟨y, rfl | hys, hlt⟩; exacts [(hlt.not_ge hx.2).elim, ⟨y, hys, hlt⟩]
      obtain ⟨y₁, hy₁, hty₁⟩ := hrec hX'_ne ((hlsc b hb).isCompact_inter_preimage_Iic kX t)
        (fun y hy ↦ (hlsc y hy).mono hX'X) hqconv' (fun x hx ↦ husc x (hX'X hx))
        (fun x hx ↦ hqconc x (hX'X hx)) ((subset_insert b s).trans hsY) ht_lt
      refine exists_lt_iInf_of_lt_iInf_of_sup_geodesic ne_X kX hlsc hqconv husc hqconc hb hy₁
        fun x hx ↦ ?_
      by_cases hx' : x ∈ X'
      · exact (hty₁ x hx').trans_le le_sup_right
      · exact (not_le.mp fun hle ↦ hx' ⟨hx, hle⟩).trans_le le_sup_left
end KomiyaGeodesicHelpers

/-! ### Order-theoretic and `EReal`-valued geodesic Sion minimax theorems -/

section Minimax

variable {E F β : Type*} [PseudoMetricSpace E] [TauCeti.IsGeodesicSpace E]
  [PseudoMetricSpace F] [TauCeti.IsGeodesicSpace F]

/-- **Geodesic Sion minimax theorem (`IsGLB`/`IsLUB` form)**: on geodesic pseudometric spaces with
nonempty compact $X \subseteq E$ and arbitrary $Y \subseteq F$, any semicontinuous geodesically
quasiconvex--quasiconcave kernel into a dense linear order satisfies $\inf\sup = \sup\inf$. -/
theorem minimax_of_geodesicQuasiconvexOn [LinearOrder β] [DenselyOrdered β]
    {X : Set E} {Y : Set F} {f : E → F → β} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ f x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ f x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ f x y))
    {sup_y : E → β} (hsup_y : ∀ x ∈ X, IsLUB {f x y | y ∈ Y} (sup_y x))
    {inf_sup : β} (hinf_sup : IsGLB {sup_y x | x ∈ X} inf_sup)
    {inf_x : F → β} (hinf_x : ∀ y ∈ Y, IsGLB {f x y | x ∈ X} (inf_x y))
    {sup_inf : β} (hsup_inf : IsLUB {inf_x y | y ∈ Y} sup_inf) : inf_sup = sup_inf := by
  symm; apply le_antisymm
  · rw [le_isGLB_iff hinf_sup, mem_lowerBounds]; rintro _ ⟨x, hx, rfl⟩
    rw [isLUB_le_iff hsup_inf, mem_upperBounds]; rintro _ ⟨y, hy, rfl⟩
    exact ((hinf_x y hy).1 ⟨x, hx, rfl⟩).trans ((hsup_y x hx).1 ⟨y, hy, rfl⟩)
  · rcases eq_empty_or_nonempty Y with rfl | _
    · have hempty₁ : ∀ x, {f x y | y ∈ (∅ : Set F)} = ∅ := fun _ ↦ by simp
      have hempty₂ : {inf_x y | y ∈ (∅ : Set F)} = ∅ := by simp
      have hsup_eq : ∀ x ∈ X, sup_y x = sup_inf := fun x hx ↦
        (hempty₁ x ▸ hsup_y x hx).unique (hempty₂ ▸ hsup_inf)
      have hset : {sup_y x | x ∈ X} = {sup_inf} := Set.ext fun t ↦
        ⟨fun ⟨x, hx, hxt⟩ ↦ hxt ▸ hsup_eq x hx,
          fun ht ↦ ⟨hX_ne.choose, hX_ne.choose_spec, (hsup_eq _ hX_ne.choose_spec).trans ht.symm⟩⟩
      exact ((hset ▸ hinf_sup).unique isGLB_singleton).le
    · obtain ⟨x₀, hx₀⟩ := hX_ne; rw [← forall_lt_iff_le]; intro t ht
      obtain ⟨s, hs⟩ : ∃ s : Finset Y, ∀ x ∈ X, ∃ i ∈ s, t < f x i := by
        rw [← LowerSemicontinuousOn.disjoint_biInter_preimage_Iic_iff_exists_finset hX_comp hlsc,
          Set.disjoint_iff_inter_eq_empty]
        refine eq_empty_of_forall_notMem fun x ⟨hx, hx'⟩ ↦ ?_
        simp only [mem_iInter, mem_preimage, mem_Iic] at hx'
        obtain ⟨c, hc, htc⟩ := (lt_isGLB_iff hinf_sup).mp ht
        have hsup_le : sup_y x ≤ t :=
          (isLUB_le_iff (hsup_y x hx)).mpr fun _ ⟨y, hy, h⟩ ↦ h ▸ hx' y hy
        exact htc.not_ge ((hc ⟨x, hx, rfl⟩).trans hsup_le)
      obtain ⟨y₀, hy₀, ht₀⟩ := exists_lt_iInf_of_lt_iInf_of_finite_geodesic ⟨x₀, hx₀⟩ hX_comp
        hlsc hqconv husc hqconc (toFinite _) (Subtype.coe_image_subset Y ↑s) fun x hx ↦
          let ⟨i, hi, hti⟩ := hs x hx; ⟨i.val, ⟨i, hi, rfl⟩, hti⟩
      obtain ⟨a, ha, hmin⟩ := (hlsc y₀ hy₀).exists_isMinOn ⟨x₀, hx₀⟩ hX_comp
      exact (lt_isLUB_iff hsup_inf).mpr ⟨inf_x y₀, ⟨y₀, hy₀, rfl⟩, (ht₀ a ha).trans_le
        ((le_isGLB_iff (hinf_x y₀ hy₀)).mpr fun _ ⟨x, hx, h⟩ ↦ h ▸ hmin hx)⟩

/-- **Geodesic Sion minimax theorem in complete dense linear orders (compact left domain)**. -/
theorem iInf_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn_complete [CompleteLinearOrder β]
    [DenselyOrdered β] {X : Set E} {Y : Set F} {f : E → F → β} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ f x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ f x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ f x y)) :
    (⨅ x ∈ X, ⨆ y ∈ Y, f x y) = ⨆ y ∈ Y, ⨅ x ∈ X, f x y :=
  minimax_of_geodesicQuasiconvexOn hX_ne hX_comp hlsc hqconv husc hqconc
    (fun _ _ ↦ isLUB_biSup) isGLB_biInf (fun _ _ ↦ isGLB_biInf) isLUB_biSup

/-- **Geodesic Sion minimax theorem in complete dense linear orders (compact right domain)**. -/
theorem iSup_iInf_eq_iInf_iSup_of_geodesicQuasiconvexOn_complete [CompleteLinearOrder β]
    [DenselyOrdered β] {X : Set E} {Y : Set F} {f : E → F → β} (hY_ne : Y.Nonempty)
    (hY_comp : IsCompact Y) (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ f x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ f x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ f x y)) :
    (⨆ y ∈ Y, ⨅ x ∈ X, f x y) = ⨅ x ∈ X, ⨆ y ∈ Y, f x y := by
  simpa only [ofDual_iSup, ofDual_iInf, ofDual_toDual] using congrArg ofDual <|
    iInf_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn_complete (β := βᵒᵈ) (X := Y) (Y := X)
      (f := fun y x ↦ toDual (f x y)) hY_ne hY_comp husc (fun x hx ↦ (hqconc x hx).dual) hlsc
      (fun y hy ↦ (hqconv y hy).dual)

section RealKernel
private lemma lsc_ereal_geod {α : Type*} [TopologicalSpace α] {s : Set α} {g : α → ℝ}
    (hg : LowerSemicontinuousOn g s) : LowerSemicontinuousOn (fun x ↦ (g x : EReal)) s :=
  continuous_coe_real_ereal.comp_lowerSemicontinuousOn hg EReal.coe_strictMono.monotone

private lemma usc_ereal_geod {α : Type*} [TopologicalSpace α] {s : Set α} {g : α → ℝ}
    (hg : UpperSemicontinuousOn g s) : UpperSemicontinuousOn (fun x ↦ (g x : EReal)) s :=
  continuous_coe_real_ereal.comp_upperSemicontinuousOn hg EReal.coe_strictMono.monotone

private lemma ereal_coe_sInf_image_geod {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (g '' s)) :
    ((sInf (g '' s) : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) := by
  apply le_antisymm (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩))
  obtain ⟨x₀, hx₀⟩ := hs; obtain ⟨b, hb⟩ := hbdd
  have htop : (⨅ x ∈ s, (g x : EReal)) ≠ ⊤ :=
    (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)).ne
  have hbot : (⨅ x ∈ s, (g x : EReal)) ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe b)
    (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩))).ne'
  have hm := EReal.coe_toReal htop hbot; rw [← hm]
  exact EReal.coe_le_coe_iff.mpr (le_csInf (Set.Nonempty.image g ⟨x₀, hx₀⟩) fun _ ⟨x, hx, h⟩ ↦
    h ▸ EReal.coe_le_coe_iff.mp (hm.trans_le (iInf₂_le x hx)))

private lemma ereal_coe_sSup_image_geod {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩))
  obtain ⟨x₀, hx₀⟩ := hs; obtain ⟨B, hB⟩ := hbdd
  have hbot : (⨆ x ∈ s, (g x : EReal)) ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
  have htop : (⨆ x ∈ s, (g x : EReal)) ≠ ⊤ := (lt_of_le_of_lt
    (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩)) (EReal.coe_lt_top B)).ne
  have hM := EReal.coe_toReal htop hbot; rw [← hM]
  exact EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image g ⟨x₀, hx₀⟩) fun _ ⟨x, hx, h⟩ ↦
    h ▸ EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans_eq hM.symm))

private lemma ereal_coe_sInf_sSup {α γ : Type*} {X : Set α} {Y : Set γ} {L : α → γ → ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ L x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ L x y) '' Y)) :
    ((sInf ((fun x ↦ sSup ((fun y ↦ L x y) '' Y)) '' X) : ℝ) : EReal) =
      ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal) := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨y₀, hy₀⟩ := hY
  have houter : BddBelow ((fun x ↦ sSup ((fun y ↦ L x y) '' Y)) '' X) :=
    ⟨sInf ((fun x ↦ L x y₀) '' X), fun _ ⟨x, hx, h⟩ ↦ h ▸
      (csInf_le (hbdd_below y₀ hy₀) ⟨x, hx, rfl⟩).trans (le_csSup (hbdd_above x hx) ⟨y₀, hy₀, rfl⟩)⟩
  rw [ereal_coe_sInf_image_geod ⟨x₀, hx₀⟩ houter]
  exact iInf_congr fun x ↦ iInf_congr fun hx ↦
    ereal_coe_sSup_image_geod ⟨y₀, hy₀⟩ (hbdd_above x hx)

private lemma sInf_sSup_eq_of_ereal_eq {α γ : Type*} {X : Set α} {Y : Set γ} {L : α → γ → ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ L x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ L x y) '' Y))
    (hEq : (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) = ⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) :
    sInf ((fun x ↦ sSup ((fun y ↦ L x y) '' Y)) '' X) =
      sSup ((fun y ↦ sInf ((fun x ↦ L x y) '' X)) '' Y) := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨y₀, hy₀⟩ := hY
  have houter_above : BddAbove ((fun y ↦ sInf ((fun x ↦ L x y) '' X)) '' Y) :=
    ⟨sSup ((fun y ↦ L x₀ y) '' Y), fun _ ⟨y, hy, h⟩ ↦ h ▸
      (csInf_le (hbdd_below y hy) ⟨x₀, hx₀, rfl⟩).trans (le_csSup (hbdd_above x₀ hx₀) ⟨y, hy, rfl⟩)⟩
  apply EReal.coe_eq_coe_iff.mp
  rw [ereal_coe_sInf_sSup ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ hbdd_below hbdd_above, hEq,
    ereal_coe_sSup_image_geod ⟨y₀, hy₀⟩ houter_above]
  exact (iSup_congr fun y ↦ iSup_congr fun hy ↦
    ereal_coe_sInf_image_geod ⟨x₀, hx₀⟩ (hbdd_below y hy)).symm

variable {X : Set E} {Y : Set F} {L : E → F → ℝ}

/-- **Geodesic Sion minimax theorem in `EReal` (compact left domain, arbitrary right domain)**. -/
theorem iInf_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ L x y)) :
    (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) = ⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal) :=
  iInf_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn_complete (β := EReal) hX_ne hX_comp
    (fun y hy ↦ lsc_ereal_geod (hlsc y hy))
    (fun y hy ↦ (hqconv y hy).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)
    (fun x hx ↦ usc_ereal_geod (husc x hx))
    (fun x hx ↦ (hqconc x hx).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)

/-- **Outer-infimum attainment in `EReal` (compact left domain)**. -/
theorem exists_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ L x y)) :
    ∃ xStar ∈ X, (⨆ y ∈ Y, (L xStar y : EReal)) = ⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal) := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    (lowerSemicontinuousOn_biSup fun y hy ↦ lsc_ereal_geod (hlsc y hy)).exists_isMinOn hX_ne hX_comp
  rw [← iInf_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn hX_ne hX_comp hlsc hqconv husc hqconc]
  exact ⟨xStar, hxStar, le_antisymm (le_iInf₂ fun x hx ↦ hmin hx) (iInf₂_le xStar hxStar)⟩

/-- **Geodesic Sion minimax theorem in `EReal` (arbitrary left domain, compact right domain)**. -/
theorem iSup_iInf_eq_iInf_iSup_of_geodesicQuasiconvexOn (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ L x y)) :
    (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) = ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal) :=
  iSup_iInf_eq_iInf_iSup_of_geodesicQuasiconvexOn_complete (β := EReal) hY_ne hY_comp
    (fun y hy ↦ lsc_ereal_geod (hlsc y hy))
    (fun y hy ↦ (hqconv y hy).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)
    (fun x hx ↦ usc_ereal_geod (husc x hx))
    (fun x hx ↦ (hqconc x hx).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)

/-- **Outer-supremum attainment in `EReal` (compact right domain)**. -/
theorem exists_iInf_eq_iInf_iSup_of_geodesicQuasiconvexOn (hY_ne : Y.Nonempty)
    (hY_comp : IsCompact Y) (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ L x y)) :
    ∃ yStar ∈ Y, (⨅ x ∈ X, (L x yStar : EReal)) = ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal) := by
  obtain ⟨yStar, hyStar, hmax⟩ :=
    (upperSemicontinuousOn_biInf fun x hx ↦ usc_ereal_geod (husc x hx)).exists_isMaxOn hY_ne hY_comp
  rw [← iSup_iInf_eq_iInf_iSup_of_geodesicQuasiconvexOn hY_ne hY_comp hlsc hqconv husc hqconc]
  exact ⟨yStar, hyStar, le_antisymm (le_iSup₂_of_le yStar hyStar le_rfl)
    (iSup₂_le fun y hy ↦ hmax hy)⟩

/-- **Geodesic Sion saddle-point existence theorem** on nonempty compact subsets $X$ and $Y$. -/
theorem exists_isSaddlePointOn_of_geodesicQuasiconvexOn (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ L x y)) :
    ∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y L a b := by
  obtain ⟨a, ha, ha_eq⟩ :=
    exists_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn hX_ne hX_comp hlsc hqconv husc hqconc
  obtain ⟨b, hb, hb_eq⟩ :=
    exists_iInf_eq_iInf_iSup_of_geodesicQuasiconvexOn hY_ne hY_comp hlsc hqconv husc hqconc
  have hval := iInf_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn hX_ne hX_comp hlsc hqconv husc hqconc
  exact ⟨a, ha, b, hb, fun x hx y hy ↦ EReal.coe_le_coe_iff.mp <| (le_iSup₂_of_le y hy le_rfl).trans
    ((ha_eq.trans (hval.symm.trans hb_eq.symm)).le.trans (iInf₂_le x hx))⟩

/-- **Guarded real-valued `sInf`/`sSup` geodesic Sion minimax equality (compact left domain)**. -/
theorem minimax_sInf_sSup_of_geodesicQuasiconvexOn_compact_left (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (hY_ne : Y.Nonempty)
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ L x y) '' Y))
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ L x y)) :
    sInf ((fun x ↦ sSup ((fun y ↦ L x y) '' Y)) '' X) =
      sSup ((fun y ↦ sInf ((fun x ↦ L x y) '' X)) '' Y) :=
  sInf_sSup_eq_of_ereal_eq hX_ne hY_ne (fun y hy ↦ (hlsc y hy).bddBelow_of_isCompact hX_comp)
    hbdd_above (iInf_iSup_eq_iSup_iInf_of_geodesicQuasiconvexOn hX_ne hX_comp hlsc hqconv husc
      hqconc)

/-- **Guarded real-valued `sInf`/`sSup` geodesic Sion minimax equality (compact right domain)**. -/
theorem minimax_sInf_sSup_of_geodesicQuasiconvexOn_compact_right (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ L x y) '' X))
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ L x y)) :
    sInf ((fun x ↦ sSup ((fun y ↦ L x y) '' Y)) '' X) =
      sSup ((fun y ↦ sInf ((fun x ↦ L x y) '' X)) '' Y) :=
  sInf_sSup_eq_of_ereal_eq hX_ne hY_ne hbdd_below
    (fun x hx ↦ (husc x hx).bddAbove_of_isCompact hY_comp)
    (iSup_iInf_eq_iInf_iSup_of_geodesicQuasiconvexOn hY_ne hY_comp hlsc hqconv husc hqconc).symm

/-- **Guarded `GameTheory.maximinValue` / `GameTheory.minimaxValue` equality**. -/
theorem maximinValue_eq_minimaxValue_of_geodesicQuasiconvexOn_compact_right (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ L x y) '' X))
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, Metric.GeodesicQuasiconvexOn X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, Metric.GeodesicQuasiconcaveOn Y (fun y ↦ L x y)) :
    GameTheory.maximinValue X Y L = GameTheory.minimaxValue X Y L :=
  (minimax_sInf_sSup_of_geodesicQuasiconvexOn_compact_right
    hX_ne hY_ne hY_comp hbdd_below hlsc hqconv husc hqconc).symm
end RealKernel
end Minimax

/-! ### Hypothesis-sharpness counterexamples -/

section Counterexamples
/-- **Sharpness of compactness in geodesic Sion minimax**: on $X = Y = \mathbb{R}$,
$L(x, y) = y - x$ has $\bot < \top$ in `EReal`. -/
theorem sion_geodesic_duality_gap_of_noncompact :
    let L : ℝ → ℝ → ℝ := fun x y ↦ y - x
    (∀ y : ℝ, Metric.GeodesicConvexOn (univ : Set ℝ) (fun x ↦ L x y)) ∧
      (∀ x : ℝ, Metric.GeodesicConcaveOn (univ : Set ℝ) (fun y ↦ L x y)) ∧
      (⨆ y ∈ (univ : Set ℝ), ⨅ x ∈ (univ : Set ℝ), (L x y : EReal)) <
        (⨅ x ∈ (univ : Set ℝ), ⨆ y ∈ (univ : Set ℝ), (L x y : EReal)) := by
  intro L
  have hconv : ∀ y : ℝ, Metric.GeodesicConvexOn (univ : Set ℝ) (fun x ↦ L x y) := fun y ↦ by
    rw [Metric.geodesicConvexOn_iff_convexOn]
    have heq : (fun x : ℝ ↦ L x y) = fun x ↦ y + (-1 : ℝ) * x := by ext x; dsimp [L]; ring
    exact heq ▸ (convexOn_const y convex_univ).add ((LinearMap.mul ℝ ℝ (-1)).convexOn convex_univ)
  have hconc : ∀ x : ℝ, Metric.GeodesicConcaveOn (univ : Set ℝ) (fun y ↦ L x y) := fun x ↦ by
    rw [Metric.geodesicConcaveOn_iff_concaveOn]
    have heq : (fun y : ℝ ↦ L x y) = fun y ↦ y + -x := by ext y; dsimp [L]; ring
    exact heq ▸ (LinearMap.id.concaveOn convex_univ).add (concaveOn_const (-x) convex_univ)
  have hbot : (⨆ y ∈ (univ : Set ℝ), ⨅ x ∈ (univ : Set ℝ), (L x y : EReal)) = ⊥ :=
    eq_bot_iff.mpr <| iSup₂_le fun y _ ↦ le_bot_iff.mpr <| iInf_eq_bot.mpr fun b hb ↦ by
      induction b using EReal.rec with
      | bot => exact absurd hb (lt_irrefl _)
      | coe r => exact ⟨y - r + 1, by simp only [mem_univ, iInf_pos, L]; norm_cast; linarith⟩
      | top => exact ⟨y + 1, by simp [EReal.coe_lt_top]⟩
  have htop : (⨅ x ∈ (univ : Set ℝ), ⨆ y ∈ (univ : Set ℝ), (L x y : EReal)) = ⊤ :=
    eq_top_iff.mpr <| le_iInf₂ fun x _ ↦ top_le_iff.mpr <| iSup_eq_top.mpr fun b hb ↦ by
      induction b using EReal.rec with
      | bot => exact ⟨x, by simp [EReal.bot_lt_coe]⟩
      | coe r => exact ⟨x + r + 1, by simp only [mem_univ, iSup_pos, L]; norm_cast; linarith⟩
      | top => exact absurd hb (lt_irrefl _)
  exact ⟨hconv, hconc, by rw [hbot, htop]; exact bot_lt_top⟩

/-- **Sharpness of geodesic convexity in geodesic Sion minimax**: on compact $X = \{-1, 1\}$ and
$Y = \overline{B}(0, 1)$ with $L(x, y) = x y$, there is a strict duality gap $0 < 1$ in `EReal`. -/
theorem sion_geodesic_duality_gap_of_not_geodesicallyConvex :
    let X : Set ℝ := {-1, 1}
    let Y : Set ℝ := Metric.closedBall (0 : ℝ) 1
    let L : ℝ → ℝ → ℝ := fun x y ↦ x * y
    ¬ Metric.IsGeodesicallyConvex X ∧ Metric.IsGeodesicallyConvex Y ∧
      (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) = 0 ∧
      (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) = 1 ∧
      (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) < (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) := by
  intro X Y L
  have hY_eq : Y = Icc (-1 : ℝ) 1 := by ext y; simp [Y, Metric.mem_closedBall, abs_le]
  have hnot_conv : ¬ Metric.IsGeodesicallyConvex X := fun h ↦ by
    have hmem := Metric.isGeodesicallyConvex_iff.mp h (TauCeti.isGeodesicSegment_lineMap (-1 : ℝ) 1)
      (Or.inl rfl) (Or.inr rfl) (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [AffineMap.lineMap_apply_ring'] at hmem; norm_num [X] at hmem
  have hsup_inf : (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) = 0 := by
    refine le_antisymm (iSup₂_le fun y _ ↦ ?_)
      (le_iSup₂_of_le (0 : ℝ) (by rw [hY_eq]; norm_num) (le_iInf₂ fun x _ ↦ by simp [L]))
    by_cases hy : 0 ≤ y
    · exact iInf₂_le_of_le (-1 : ℝ) (Or.inl rfl)
        (by exact_mod_cast (by dsimp [L]; linarith : L (-1) y ≤ 0))
    · exact iInf₂_le_of_le (1 : ℝ) (Or.inr rfl)
        (by exact_mod_cast (by dsimp [L]; linarith : L 1 y ≤ 0))
  have hinf_sup : (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) = 1 := by
    refine le_antisymm (iInf₂_le_of_le (1 : ℝ) (Or.inr rfl) (iSup₂_le fun y hy ↦ ?_))
      (le_iInf₂ fun x hx ↦ ?_)
    · rw [hY_eq] at hy; exact_mod_cast (by dsimp [L]; linarith [hy.2] : L 1 y ≤ 1)
    · rcases hx with rfl | rfl <;> [
        exact le_iSup₂_of_le (-1 : ℝ) (by rw [hY_eq]; norm_num) (by norm_num [L]);
        exact le_iSup₂_of_le (1 : ℝ) (by rw [hY_eq]; norm_num) (by norm_num [L])]
  exact ⟨hnot_conv, Metric.isGeodesicallyConvex_closedBall _ _, hsup_inf, hinf_sup,
    by rw [hsup_inf, hinf_sup]; exact zero_lt_one⟩
end Counterexamples
end Optimization
