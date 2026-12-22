/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.AbsoluteSum.UnitBallGeometry
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Minkowski's Extreme-Point Theorem and Finite-Span Krein–Milman Representations

Finite-dimensional Minkowski representation and its finite-span extension to arbitrary real
Hausdorff locally convex topological vector spaces, weak-$*$ compact convex sets in `WeakDual`,
and norming-state faces of dual unit spheres:

1. **Finite-dimensional Minkowski / Krein–Milman theorem**:
   - `IsCompact.convexHull_closure_extremePoints`: for a compact convex set `K` in a
     finite-dimensional real Hausdorff LCTVS, `convexHull ℝ (closure (K.extremePoints ℝ)) = K`.
   - `IsCompact.convexHull_extremePoints_of_finiteDimensional`: Minkowski's theorem
     `convexHull ℝ (K.extremePoints ℝ) = K` in any finite-dimensional real Hausdorff TVS.
   - `IsCompact.convexHull_eq_convexHull_extremePoints`: for any compact set `S`,
     `convexHull ℝ ((convexHull ℝ S).extremePoints ℝ) = convexHull ℝ S`.
   - `IsCompact.mem_iff_exists_pos_sum_affineIndependent_extremePoints`,
     `IsCompact.mem_iff_exists_pos_sum_extremePoints`,
     `IsCompact.exists_pos_sum_extremePoints_card_le`: positive finite convex combination
     representations by extreme points, including Carathéodory affine independence and the
     cardinality bound `1 ≤ h ≤ Module.finrank ℝ E + 1`.
2. **Finite-span extreme-point Minkowski theorem in arbitrary LCTVS**:
   - `IsCompact.subset_span_extremePoints`, `IsCompact.span_extremePoints_eq_span`: when `K` is
     compact convex in a Hausdorff LCTVS and `Submodule.span ℝ (K.extremePoints ℝ)` is
     finite-dimensional, `K` lies in that span and `Submodule.span ℝ (K.extremePoints ℝ) =
     Submodule.span ℝ K`.
   - `IsCompact.convexHull_extremePoints_of_finiteDimensional_span_extremePoints`,
     `IsCompact.convexHull_extremePoints_of_finiteDimensional_span`,
     `IsCompact.mem_iff_exists_pos_sum_affineIndependent_extremePoints_of_finiteDimensional_span`,
     `IsCompact.mem_iff_exists_pos_sum_extremePoints_of_finiteDimensional_span`: pulling back `K`
     to the closed finite-dimensional subspace `Submodule.span ℝ (K.extremePoints ℝ)` recovers
     Minkowski representation without assuming `FiniteDimensional ℝ E`.
3. **Weak-$*$ compact convex sets and `BishopPhelpsBollobas.normingStates`**:
   - `WeakDual.convexHull_extremePoints_of_isCompact_of_finiteDimensional_span`,
     `WeakDual.mem_iff_exists_pos_sum_extremePoints_of_isCompact`,
     `WeakDual.mem_iff_exists_pos_sum_affineIndependent_extremePoints_of_isCompact`: weak-$*$
     Minkowski representation for weak-$*$ compact convex subsets of `WeakDual ℝ E`.
   - `BishopPhelpsBollobas.isExposed_normingStates`, `BishopPhelpsBollobas.isExtreme_normingStates`,
     `BishopPhelpsBollobas.extremePoints_normingStates_subset`,
     `BishopPhelpsBollobas.isCompact_weakDual_normingStates`,
     `BishopPhelpsBollobas.convexHull_extremePoints_normingStates_of_span_extremePoints`,
     `BishopPhelpsBollobas.convexHull_extremePoints_normingStates`,
     `BishopPhelpsBollobas.mem_normingStates_iff_exists_pos_sum_extremePoints`,
     `BishopPhelpsBollobas.mem_normingStates_iff_exists_pos_sum_affineIndependent_extremePoints`:
     exposing `normingStates ℝ E x` inside `Metric.closedBall (0 : StrongDual ℝ E) 1`, deriving
     weak-$*$ compactness via Banach–Alaoglu (`WeakDual.isCompact_closedBall`), and decomposing
     any norming state in a finite-dimensional span as a positive convex combination of extreme
     points of `normingStates ℝ E x` (each an extreme point of the dual closed unit ball).
4. **Non-vacuity and sharpness witnesses**:
   - `Convex.extremePoints_l1ClosedBall_fin2`, `Convex.mem_l1ClosedBall_fin2_pos_sum_witness`:
     explicit four-vertex extreme-point characterization of the `ℓ¹` unit ball in `Fin 2 → ℝ`
     and exact decomposition of the interior point `(1 / 2, 1 / 4)`.
   - `BishopPhelpsBollobas.normingStates_lp2_smooth_witness`,
     `BishopPhelpsBollobas.normingStates_l1_fin2_segment_witness`: finite-span norming-state
     Minkowski representations in the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`
     and on the 1-dimensional norming-state face of `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`.
   - `Convex.extremePoints_Ioo_zero_one_eq_empty`, `Convex.convexHull_extremePoints_Ioo_ne`,
     `Convex.convexHull_extremePoints_pair_zero_one_ne`,
     `Convex.infiniteDimensional_compact_convex_convexHull_extremePoints_ne`: sharpness witnesses
     showing compactness, convexity, and finite extreme-point span cannot be omitted.

## References

* Arpita Mal, *An approximation problem in the space of bounded operators*, arXiv:2203.10266
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Finset
open scoped Pointwise Topology

/-! ### Section 1: Finite-Dimensional Minkowski / Krein–Milman Theorem -/

section FiniteDimensionalMinkowski

universe u

private lemma mem_convexHull_of_equiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (e : E ≃L[ℝ] F) (s : Set E) :
    e '' convexHull ℝ s = convexHull ℝ (e '' s) :=
  e.toLinearMap.toAffineMap.image_convexHull s

private lemma pos_sum_of_mem_convexHull {E : Type u} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ (h : ℕ) (w : Fin h → ℝ) (f : Fin h → E),
      AffineIndependent ℝ f ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
        (∀ i, f i ∈ S) ∧ (∑ i, w i • f i = x) := by
  obtain ⟨ι, _, z, w, hz_range, hz_aff, hw_pos, hw_sum, hsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, w ∘ e.symm, z ∘ e.symm, ?_, fun i ↦ hw_pos (e.symm i), ?_,
    fun i ↦ hz_range (Set.mem_range_self (e.symm i)), ?_⟩
  · exact hz_aff.comp_embedding e.symm.toEmbedding
  · simpa [Function.comp_def] using (Equiv.sum_comp e.symm w).trans hw_sum
  · simpa [Function.comp_def] using
      (Equiv.sum_comp e.symm (fun j ↦ w j • z j)).trans hsum

namespace IsCompact

section FiniteDimensional

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real Hausdorff LCTVS, the convex hull of the closure of the extreme
points of a compact convex set `K` equals `K`. -/
theorem convexHull_closure_extremePoints [LocallyConvexSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (hK_conv : Convex ℝ K) :
    _root_.convexHull ℝ (closure (K.extremePoints ℝ)) = K := by
  have hcl_sub : closure (K.extremePoints ℝ) ⊆ K :=
    closure_minimal extremePoints_subset hK.isClosed
  have hcl_comp : IsCompact (closure (K.extremePoints ℝ)) :=
    hK.of_isClosed_subset isClosed_closure hcl_sub
  have hhull_closed : IsClosed (_root_.convexHull ℝ (closure (K.extremePoints ℝ))) :=
    hcl_comp.convexHull.isClosed
  have hsub : closure (_root_.convexHull ℝ (K.extremePoints ℝ)) ⊆
      _root_.convexHull ℝ (closure (K.extremePoints ℝ)) :=
    closure_minimal (convexHull_mono subset_closure) hhull_closed
  rw [closure_convexHull_extremePoints hK hK_conv] at hsub
  exact Subset.antisymm (convexHull_min hcl_sub hK_conv) hsub

/-- **Minkowski's theorem**: in a finite-dimensional real Hausdorff topological vector space, every
compact convex set `K` equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_of_finiteDimensional {K : Set E}
    (hK : IsCompact K) (hK_conv : Convex ℝ K) :
    _root_.convexHull ℝ (K.extremePoints ℝ) = K := by
  refine Subset.antisymm (convexHull_min extremePoints_subset hK_conv) ?_
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have heK_comp : IsCompact (e '' K) := hK.image e.continuous
  have heK_conv : Convex ℝ (e '' K) := hK_conv.linear_image e.toLinearMap
  have heq : _root_.convexHull ℝ ((e '' K).extremePoints ℝ) = e '' K :=
    heK_comp.convexHull_extremePoints heK_conv
  intro x hx
  have hex : e x ∈ _root_.convexHull ℝ ((e '' K).extremePoints ℝ) :=
    heq.symm ▸ mem_image_of_mem e hx
  rw [← image_extremePoints e K, ← mem_convexHull_of_equiv e] at hex
  exact (e.injective.mem_set_image).mp hex

/-- In a finite-dimensional real Hausdorff TVS, the convex hull of a compact set `S` equals the
convex hull of the extreme points of `convexHull ℝ S`. -/
theorem convexHull_eq_convexHull_extremePoints {S : Set E} (hS : IsCompact S) :
    _root_.convexHull ℝ ((_root_.convexHull ℝ S).extremePoints ℝ) = _root_.convexHull ℝ S :=
  hS.convexHull.convexHull_extremePoints_of_finiteDimensional (convex_convexHull ℝ S)

/-- **Carathéodory–Minkowski representation**: in a finite-dimensional real Hausdorff TVS, a point
`x` lies in a compact convex set `K` if and only if `x` is a positive finite convex combination of
an affinely independent family of extreme points of `K`. -/
theorem mem_iff_exists_pos_sum_affineIndependent_extremePoints {K : Set E}
    (hK : IsCompact K) (hK_conv : Convex ℝ K) {x : E} :
    x ∈ K ↔
      ∃ (h : ℕ) (w : Fin h → ℝ) (f : Fin h → E),
        AffineIndependent ℝ f ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, f i ∈ K.extremePoints ℝ) ∧ (∑ i, w i • f i = x) := by
  constructor
  · intro hx
    rw [← hK.convexHull_extremePoints_of_finiteDimensional hK_conv] at hx
    exact pos_sum_of_mem_convexHull hx
  · rintro ⟨h, w, f, -, hw_pos, hw_sum, hf_ext, rfl⟩
    exact hK_conv.sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum
      fun i _ ↦ extremePoints_subset (hf_ext i)

/-- **Minkowski finite convex combination representation**: in a finite-dimensional real Hausdorff
TVS, a point `x` lies in a compact convex set `K` if and only if `x` is a positive finite convex
combination of extreme points of `K`. -/
theorem mem_iff_exists_pos_sum_extremePoints {K : Set E}
    (hK : IsCompact K) (hK_conv : Convex ℝ K) {x : E} :
    x ∈ K ↔
      ∃ (h : ℕ) (w : Fin h → ℝ) (f : Fin h → E),
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, f i ∈ K.extremePoints ℝ) ∧ (∑ i, w i • f i = x) := by
  constructor
  · intro hx
    obtain ⟨h, w, f, -, hw_pos, hw_sum, hf_ext, hsum⟩ :=
      (hK.mem_iff_exists_pos_sum_affineIndependent_extremePoints hK_conv).mp hx
    exact ⟨h, w, f, hw_pos, hw_sum, hf_ext, hsum⟩
  · rintro ⟨h, w, f, hw_pos, hw_sum, hf_ext, rfl⟩
    exact hK_conv.sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum
      fun i _ ↦ extremePoints_subset (hf_ext i)

/-- Carathéodory cardinality bound for Minkowski's theorem: every `x ∈ K` is a positive convex
combination of `h` affinely independent extreme points of `K` with
`1 ≤ h ≤ Module.finrank ℝ E + 1`. -/
theorem exists_pos_sum_extremePoints_card_le {K : Set E}
    (hK : IsCompact K) (hK_conv : Convex ℝ K) {x : E} (hx : x ∈ K) :
    ∃ (h : ℕ) (w : Fin h → ℝ) (f : Fin h → E),
      1 ≤ h ∧ h ≤ Module.finrank ℝ E + 1 ∧ AffineIndependent ℝ f ∧
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
        (∀ i, f i ∈ K.extremePoints ℝ) ∧ (∑ i, w i • f i = x) := by
  obtain ⟨h, w, f, hf_aff, hw_pos, hw_sum, hf_ext, hsum⟩ :=
    (hK.mem_iff_exists_pos_sum_affineIndependent_extremePoints hK_conv).mp hx
  have hh_pos : 1 ≤ h := by
    by_contra h0
    have hz : h = 0 := by omega
    subst hz
    simp at hw_sum
  have hh_le : h ≤ Module.finrank ℝ E + 1 := by
    simpa only [Fintype.card_fin] using
      (hf_aff.card_le_finrank_succ).trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  exact ⟨h, w, f, hh_pos, hh_le, hf_aff, hw_pos, hw_sum, hf_ext, hsum⟩

end FiniteDimensional

end IsCompact

end FiniteDimensionalMinkowski

/-! ### Section 2: Finite-Span Extreme-Point Minkowski Theorem in Arbitrary LCTVS -/

section FiniteSpanMinkowski

namespace IsCompact

section ArbitraryLCTVS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]

/-- In a Hausdorff LCTVS, if `K` is compact convex and `Submodule.span ℝ (K.extremePoints ℝ)` is
finite-dimensional, then `K` is contained in `Submodule.span ℝ (K.extremePoints ℝ)`. -/
theorem subset_span_extremePoints {K : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ))) :
    K ⊆ (Submodule.span ℝ (K.extremePoints ℝ) : Set E) := by
  let S : Submodule ℝ E := Submodule.span ℝ (K.extremePoints ℝ)
  have hS_fin : FiniteDimensional ℝ S := hspan
  have hS_closed : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  have hconv_sub : _root_.convexHull ℝ (K.extremePoints ℝ) ⊆ (S : Set E) :=
    convexHull_min Submodule.subset_span S.convex
  have hcl_sub := closure_minimal hconv_sub hS_closed
  rwa [closure_convexHull_extremePoints hK hK_conv] at hcl_sub

/-- Under the hypotheses of `IsCompact.subset_span_extremePoints`, the linear spans of `K` and
`K.extremePoints ℝ` coincide. -/
theorem span_extremePoints_eq_span {K : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ))) :
    Submodule.span ℝ (K.extremePoints ℝ) = Submodule.span ℝ K :=
  le_antisymm (Submodule.span_mono extremePoints_subset)
    (Submodule.span_le.mpr (hK.subset_span_extremePoints hK_conv hspan))

/-- **Finite-span extreme-point Minkowski theorem** in an arbitrary real Hausdorff LCTVS: if `K` is
compact convex and `Submodule.span ℝ (K.extremePoints ℝ)` is finite-dimensional, then
`convexHull ℝ (K.extremePoints ℝ) = K`. -/
theorem convexHull_extremePoints_of_finiteDimensional_span_extremePoints {K : Set E}
    (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ))) :
    _root_.convexHull ℝ (K.extremePoints ℝ) = K := by
  let S : Submodule ℝ E := Submodule.span ℝ (K.extremePoints ℝ)
  have hS_fin : FiniteDimensional ℝ S := hspan
  have hS_closed : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  have hKS : K ⊆ (S : Set E) := hK.subset_span_extremePoints hK_conv hspan
  let K₀ : Set S := S.subtypeL ⁻¹' K
  have hK₀_comp : IsCompact K₀ := hS_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hK₀_conv : Convex ℝ K₀ := hK_conv.linear_preimage S.subtype
  have hK₀_ext : S.subtype '' K₀.extremePoints ℝ = K.extremePoints ℝ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine mem_extremePoints_iff_left.mpr ⟨hz.1, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
      let z₁ : S := ⟨x₁, hKS hx₁⟩
      let z₂ : S := ⟨x₂, hKS hx₂⟩
      rcases hseg with ⟨a, b, ha, hb, hab, hmix⟩
      have hz_eq : a • z₁ + b • z₂ = z := Subtype.ext hmix
      exact congrArg Subtype.val (hz.2 hx₁ hx₂ ⟨a, b, ha, hb, hab, hz_eq⟩)
    · intro hy
      have hyS : y ∈ S := hKS hy.1
      refine ⟨⟨y, hyS⟩, mem_extremePoints_iff_left.mpr ⟨hy.1, fun z₁ hz₁ z₂ hz₂ hseg ↦ ?_⟩, rfl⟩
      rcases hseg with ⟨a, b, ha, hb, hab, hmix⟩
      have hmixE : a • (z₁ : E) + b • (z₂ : E) = y := congrArg Subtype.val hmix
      exact Subtype.ext (hy.2 hz₁ hz₂ ⟨a, b, ha, hb, hab, hmixE⟩)
  have hhull₀ : _root_.convexHull ℝ (K₀.extremePoints ℝ) = K₀ :=
    hK₀_comp.convexHull_extremePoints_of_finiteDimensional hK₀_conv
  have hS_img : S.subtype '' K₀ = K := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hKS hy⟩, hy, rfl⟩
  have himg : S.subtype '' _root_.convexHull ℝ (K₀.extremePoints ℝ) =
      _root_.convexHull ℝ (S.subtype '' K₀.extremePoints ℝ) :=
    S.subtype.toAffineMap.image_convexHull (K₀.extremePoints ℝ)
  rw [← hK₀_ext, ← himg, hhull₀, hS_img]

/-- Variant of `IsCompact.convexHull_extremePoints_of_finiteDimensional_span_extremePoints`
assuming `FiniteDimensional ℝ (Submodule.span ℝ K)`. -/
theorem convexHull_extremePoints_of_finiteDimensional_span {K : Set E} (hK : IsCompact K)
    (hK_conv : Convex ℝ K) (hspan : FiniteDimensional ℝ (Submodule.span ℝ K)) :
    _root_.convexHull ℝ (K.extremePoints ℝ) = K := by
  have hspan_ext : FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ)) :=
    let _ : FiniteDimensional ℝ (Submodule.span ℝ K) := hspan
    Submodule.finiteDimensional_of_le (Submodule.span_mono extremePoints_subset)
  exact hK.convexHull_extremePoints_of_finiteDimensional_span_extremePoints hK_conv hspan_ext

/-- Carathéodory–Minkowski positive finite convex combination representation in an arbitrary real
Hausdorff LCTVS when `Submodule.span ℝ (K.extremePoints ℝ)` is finite-dimensional. -/
theorem mem_iff_exists_pos_sum_affineIndependent_extremePoints_of_finiteDimensional_span
    {K : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ))) {x : E} :
    x ∈ K ↔
      ∃ (h : ℕ) (w : Fin h → ℝ) (f : Fin h → E),
        AffineIndependent ℝ f ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, f i ∈ K.extremePoints ℝ) ∧ (∑ i, w i • f i = x) := by
  constructor
  · intro hx
    rw [← hK.convexHull_extremePoints_of_finiteDimensional_span_extremePoints hK_conv hspan] at hx
    exact pos_sum_of_mem_convexHull hx
  · rintro ⟨h, w, f, -, hw_pos, hw_sum, hf_ext, rfl⟩
    exact hK_conv.sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum
      fun i _ ↦ extremePoints_subset (hf_ext i)

/-- Positive finite convex combination representation in an arbitrary real Hausdorff LCTVS when
`Submodule.span ℝ (K.extremePoints ℝ)` is finite-dimensional. -/
theorem mem_iff_exists_pos_sum_extremePoints_of_finiteDimensional_span
    {K : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ))) {x : E} :
    x ∈ K ↔
      ∃ (h : ℕ) (w : Fin h → ℝ) (f : Fin h → E),
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, f i ∈ K.extremePoints ℝ) ∧ (∑ i, w i • f i = x) := by
  constructor
  · intro hx
    obtain ⟨h, w, f, -, hw_pos, hw_sum, hf_ext, hsum⟩ :=
      (hK.mem_iff_exists_pos_sum_affineIndependent_extremePoints_of_finiteDimensional_span
        hK_conv hspan).mp hx
    exact ⟨h, w, f, hw_pos, hw_sum, hf_ext, hsum⟩
  · rintro ⟨h, w, f, hw_pos, hw_sum, hf_ext, rfl⟩
    exact hK_conv.sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum
      fun i _ ↦ extremePoints_subset (hf_ext i)

end ArbitraryLCTVS

end IsCompact

end FiniteSpanMinkowski

/-! ### Section 3: Weak-* Compact Convex Sets and `BishopPhelpsBollobas.normingStates` -/

section WeakDualAndNormingStates

namespace WeakDual

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Minkowski representation for weak-$*$ compact convex subsets `K` of `WeakDual ℝ E` whose
extreme points have finite-dimensional span. -/
theorem convexHull_extremePoints_of_isCompact_of_finiteDimensional_span
    {K : Set (WeakDual ℝ E)} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ))) :
    convexHull ℝ (K.extremePoints ℝ) = K :=
  hK.convexHull_extremePoints_of_finiteDimensional_span_extremePoints hK_conv hspan

/-- Positive affinely independent convex combination representation for weak-$*$ compact convex
subsets of `WeakDual ℝ E` with finite-dimensional extreme-point span. -/
theorem mem_iff_exists_pos_sum_affineIndependent_extremePoints_of_isCompact
    {K : Set (WeakDual ℝ E)} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ))) {f : WeakDual ℝ E} :
    f ∈ K ↔
      ∃ (h : ℕ) (w : Fin h → ℝ) (g : Fin h → WeakDual ℝ E),
        AffineIndependent ℝ g ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, g i ∈ K.extremePoints ℝ) ∧ (∑ i, w i • g i = f) :=
  hK.mem_iff_exists_pos_sum_affineIndependent_extremePoints_of_finiteDimensional_span hK_conv hspan

/-- Positive finite convex combination representation for weak-$*$ compact convex subsets of
`WeakDual ℝ E` with finite-dimensional extreme-point span. -/
theorem mem_iff_exists_pos_sum_extremePoints_of_isCompact
    {K : Set (WeakDual ℝ E)} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ))) {f : WeakDual ℝ E} :
    f ∈ K ↔
      ∃ (h : ℕ) (w : Fin h → ℝ) (g : Fin h → WeakDual ℝ E),
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, g i ∈ K.extremePoints ℝ) ∧ (∑ i, w i • g i = f) :=
  hK.mem_iff_exists_pos_sum_extremePoints_of_finiteDimensional_span hK_conv hspan

end WeakDual

namespace BishopPhelpsBollobas

open PaperLib.BishopPhelpsBollobas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `x ≠ 0`, `BishopPhelpsBollobas.normingStates ℝ E x` is an exposed subset of the closed unit
ball `Metric.closedBall (0 : StrongDual ℝ E) 1`, exposed by evaluation at `x`. -/
theorem isExposed_normingStates {x : E} (hx : x ≠ 0) :
    IsExposed ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1) (normingStates ℝ E x) := by
  intro _
  refine ⟨ContinuousLinearMap.apply ℝ ℝ x, ?_⟩
  ext g
  simp only [mem_normingStates_iff, Metric.mem_closedBall, dist_zero_right,
    ContinuousLinearMap.apply_apply, mem_ofPred_eq, RCLike.ofReal_real_eq_id, id_eq]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxne : ‖x‖ ≠ 0 := hxpos.ne'
  constructor
  · rintro ⟨hg1, hgx⟩
    refine ⟨hg1.le, fun y hy ↦ ?_⟩
    calc
      y x ≤ ‖y x‖ := Real.le_norm_self (y x)
      _ ≤ ‖y‖ * ‖x‖ := y.le_opNorm x
      _ ≤ 1 * ‖x‖ := by gcongr
      _ = g x := by rw [one_mul, hgx]
  · rintro ⟨hg1, hmax⟩
    obtain ⟨h₀, hh₀⟩ := normingStates_nonempty_of_norm_ne_zero (𝕜 := ℝ) hxne
    rw [mem_normingStates_iff] at hh₀
    have hh₀_val : h₀ x = ‖x‖ := by simpa using hh₀.2
    have hlow : ‖x‖ ≤ g x := hh₀_val ▸ hmax h₀ hh₀.1.le
    have hhigh : g x ≤ ‖x‖ := by
      calc
        g x ≤ ‖g x‖ := Real.le_norm_self (g x)
        _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
        _ ≤ 1 * ‖x‖ := by gcongr
        _ = ‖x‖ := one_mul _
    have hgx : g x = ‖x‖ := le_antisymm hhigh hlow
    have hge1 : 1 ≤ ‖g‖ := by
      have hle := g.le_opNorm x
      rw [hgx, Real.norm_of_nonneg (norm_nonneg x)] at hle
      exact one_le_of_le_mul_right₀ hxpos hle
    exact ⟨le_antisymm hg1 hge1, hgx⟩

/-- For `x ≠ 0`, `BishopPhelpsBollobas.normingStates ℝ E x` is an extreme subset of the closed unit
ball of `StrongDual ℝ E`. -/
theorem isExtreme_normingStates {x : E} (hx : x ≠ 0) :
    IsExtreme ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1) (normingStates ℝ E x) :=
  (isExposed_normingStates hx).isExtreme

/-- Every extreme point of `BishopPhelpsBollobas.normingStates ℝ E x` (`x ≠ 0`) is an extreme point
of the closed unit ball of `StrongDual ℝ E`. -/
theorem extremePoints_normingStates_subset {x : E} (hx : x ≠ 0) :
    (normingStates ℝ E x).extremePoints ℝ ⊆
      (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ :=
  (isExtreme_normingStates hx).extremePoints_subset_extremePoints

/-- For `x ≠ 0`, the weak-$*$ preimage of `BishopPhelpsBollobas.normingStates ℝ E x` in
`WeakDual ℝ E` is weak-$*$ compact by the Banach–Alaoglu theorem
(`WeakDual.isCompact_closedBall`). -/
theorem isCompact_weakDual_normingStates {x : E} (hx : x ≠ 0) :
    IsCompact (WeakDual.toStrongDual ⁻¹' normingStates ℝ E x) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have heq : WeakDual.toStrongDual ⁻¹' normingStates ℝ E x =
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1) ∩
        {f : WeakDual ℝ E | f x = ‖x‖} := by
    ext f
    simp only [Set.mem_preimage, mem_normingStates_iff, mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right, WeakDual.toStrongDual_apply, mem_ofPred_eq, RCLike.ofReal_real_eq_id, id_eq]
    refine ⟨fun ⟨hn, hv⟩ ↦ ⟨hn.le, hv⟩, fun ⟨hn, hv⟩ ↦ ⟨le_antisymm hn ?_, hv⟩⟩
    have hle := f.toStrongDual.le_opNorm x
    rw [WeakDual.toStrongDual_apply, hv, Real.norm_of_nonneg (norm_nonneg x)] at hle
    exact one_le_of_le_mul_right₀ hxpos hle
  rw [heq]
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1).inter_right
    (isClosed_singleton.preimage (WeakDual.continuous_eval continuous_id x))

/-- Finite-span Minkowski theorem for `BishopPhelpsBollobas.normingStates ℝ E x`: when `x ≠ 0` and
`Submodule.span ℝ ((normingStates ℝ E x).extremePoints ℝ)` is finite-dimensional,
`normingStates ℝ E x` equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_normingStates_of_span_extremePoints {x : E} (hx : x ≠ 0)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ ((normingStates ℝ E x).extremePoints ℝ))) :
    convexHull ℝ ((normingStates ℝ E x).extremePoints ℝ) = normingStates ℝ E x := by
  let D : Set (StrongDual ℝ E) := normingStates ℝ E x
  let e : WeakDual ℝ E ≃ₗ[ℝ] StrongDual ℝ E := WeakDual.toStrongDual
  let Dw : Set (WeakDual ℝ E) := e ⁻¹' D
  have hDw_comp : IsCompact Dw := isCompact_weakDual_normingStates hx
  have hDw_conv : Convex ℝ Dw :=
    (convex_normingStates (𝕜 := ℝ) (norm_ne_zero_iff.mpr hx)).linear_preimage e.toLinearMap
  have hDw_img : e '' Dw = D := e.surjective.image_preimage D
  have hDw_ext : e '' (Dw.extremePoints ℝ) = D.extremePoints ℝ := by
    rw [image_extremePoints, hDw_img]
  have hspan_w : FiniteDimensional ℝ (Submodule.span ℝ (Dw.extremePoints ℝ)) := by
    let eS : Submodule.span ℝ (Dw.extremePoints ℝ) ≃ₗ[ℝ]
        Submodule.span ℝ (D.extremePoints ℝ) := by
      refine
        { toFun := fun v ↦ ⟨e v.val, ?_⟩
          invFun := fun w ↦ ⟨e.symm w.val, ?_⟩
          left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
          right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val)
          map_add' := fun u v ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun r v ↦ Subtype.ext (map_smul _ _ _) }
      · have hv := Submodule.mem_map_of_mem (f := e.toLinearMap) v.property
        rw [LinearMap.map_span] at hv
        have himg_e : e.toLinearMap '' Dw.extremePoints ℝ = D.extremePoints ℝ := hDw_ext
        rwa [himg_e] at hv
      · have hw := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) w.property
        rw [LinearMap.map_span] at hw
        have himg_sym : e.symm.toLinearMap '' D.extremePoints ℝ = Dw.extremePoints ℝ := by
          rw [← hDw_ext]
          ext z
          simp [e]
        rwa [himg_sym] at hw
    let _ : FiniteDimensional ℝ (Submodule.span ℝ (D.extremePoints ℝ)) := hspan
    exact eS.symm.finiteDimensional
  have hDw_hull : convexHull ℝ (Dw.extremePoints ℝ) = Dw :=
    WeakDual.convexHull_extremePoints_of_isCompact_of_finiteDimensional_span hDw_comp hDw_conv
      hspan_w
  have himg_hull : e '' convexHull ℝ (Dw.extremePoints ℝ) =
      convexHull ℝ (e '' Dw.extremePoints ℝ) :=
    e.toLinearMap.toAffineMap.image_convexHull (Dw.extremePoints ℝ)
  rw [← hDw_ext, ← himg_hull, hDw_hull, hDw_img]

/-- Finite-span Minkowski theorem for `BishopPhelpsBollobas.normingStates ℝ E x`: when `x ≠ 0` and
`Submodule.span ℝ (normingStates ℝ E x)` is finite-dimensional, `normingStates ℝ E x` equals the
convex hull of its extreme points. -/
theorem convexHull_extremePoints_normingStates {x : E} (hx : x ≠ 0)
    (hspan : FiniteDimensional ℝ (Submodule.span ℝ (normingStates ℝ E x))) :
    convexHull ℝ ((normingStates ℝ E x).extremePoints ℝ) = normingStates ℝ E x := by
  have hspan_ext : FiniteDimensional ℝ (Submodule.span ℝ ((normingStates ℝ E x).extremePoints ℝ)) :=
    let _ : FiniteDimensional ℝ (Submodule.span ℝ (normingStates ℝ E x)) := hspan
    Submodule.finiteDimensional_of_le (Submodule.span_mono extremePoints_subset)
  exact convexHull_extremePoints_normingStates_of_span_extremePoints hx hspan_ext

/-- Every norming state `f ∈ BishopPhelpsBollobas.normingStates ℝ E x` (`x ≠ 0`, with
finite-dimensional span of `normingStates ℝ E x`) is a positive finite convex combination of an
affinely independent family of extreme points of `normingStates ℝ E x` (which are also extreme
points of the dual closed unit ball). -/
theorem mem_normingStates_iff_exists_pos_sum_affineIndependent_extremePoints {x : E}
    (hx : x ≠ 0) (hspan : FiniteDimensional ℝ (Submodule.span ℝ (normingStates ℝ E x)))
    {f : StrongDual ℝ E} :
    f ∈ normingStates ℝ E x ↔
      ∃ (h : ℕ) (w : Fin h → ℝ) (g : Fin h → StrongDual ℝ E),
        AffineIndependent ℝ g ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, g i ∈ (normingStates ℝ E x).extremePoints ℝ) ∧
          (∀ i, g i ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) ∧
          (∑ i, w i • g i = f) := by
  constructor
  · intro hf
    rw [← convexHull_extremePoints_normingStates hx hspan] at hf
    obtain ⟨h, w, g, hg_aff, hw_pos, hw_sum, hg_ext, hsum⟩ := pos_sum_of_mem_convexHull hf
    exact ⟨h, w, g, hg_aff, hw_pos, hw_sum, hg_ext,
      fun i ↦ extremePoints_normingStates_subset hx (hg_ext i), hsum⟩
  · rintro ⟨h, w, g, -, hw_pos, hw_sum, hg_ext, -, rfl⟩
    have hconv : Convex ℝ (normingStates ℝ E x) :=
      convex_normingStates (𝕜 := ℝ) (norm_ne_zero_iff.mpr hx)
    exact hconv.sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum fun i _ ↦ extremePoints_subset (hg_ext i)

/-- Every norming state `f ∈ BishopPhelpsBollobas.normingStates ℝ E x` (`x ≠ 0`, with
finite-dimensional span of `normingStates ℝ E x`) is a positive finite convex combination of extreme
points of `normingStates ℝ E x` (and hence of `Metric.closedBall (0 : StrongDual ℝ E) 1`). -/
theorem mem_normingStates_iff_exists_pos_sum_extremePoints {x : E}
    (hx : x ≠ 0) (hspan : FiniteDimensional ℝ (Submodule.span ℝ (normingStates ℝ E x)))
    {f : StrongDual ℝ E} :
    f ∈ normingStates ℝ E x ↔
      ∃ (h : ℕ) (w : Fin h → ℝ) (g : Fin h → StrongDual ℝ E),
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, g i ∈ (normingStates ℝ E x).extremePoints ℝ) ∧
          (∀ i, g i ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) ∧
          (∑ i, w i • g i = f) := by
  constructor
  · intro hf
    obtain ⟨h, w, g, -, hw_pos, hw_sum, hg_ext, hg_ball, hsum⟩ :=
      (mem_normingStates_iff_exists_pos_sum_affineIndependent_extremePoints hx hspan).mp hf
    exact ⟨h, w, g, hw_pos, hw_sum, hg_ext, hg_ball, hsum⟩
  · rintro ⟨h, w, g, hw_pos, hw_sum, hg_ext, -, rfl⟩
    have hconv : Convex ℝ (normingStates ℝ E x) :=
      convex_normingStates (𝕜 := ℝ) (norm_ne_zero_iff.mpr hx)
    exact hconv.sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum fun i _ ↦ extremePoints_subset (hg_ext i)

end BishopPhelpsBollobas

end WeakDualAndNormingStates

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace Convex

private lemma l1ClosedBall_fin2_norm_le {x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)} :
    x ∈ Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1 ↔ |x 0| + |x 1| ≤ 1 := by
  simp [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L1, Fin.sum_univ_two]

private lemma l1ClosedBall_fin2_vertex_extreme_aux (s : ℝ) (hs : s = 1 ∨ s = -1)
    (j : Fin 2) :
    WithLp.toLp 1 (Pi.single (M := fun _ : Fin 2 ↦ ℝ) j s) ∈
      (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ := by
  apply exposedPoints_subset_extremePoints
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hmem : WithLp.toLp 1 (Pi.single (M := fun _ : Fin 2 ↦ ℝ) j s) ∈
      Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1 := by
    rw [l1ClosedBall_fin2_norm_le]
    fin_cases j <;> simp [hsabs]
  let f : StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
    s • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) j
  refine ⟨hmem, f, fun y hy ↦ ?_⟩
  have hy1 := l1ClosedBall_fin2_norm_le.mp hy
  have hyj_le : |y j| ≤ |y 0| + |y 1| := by
    fin_cases j
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hbound : s * y j ≤ 1 := by
    calc
      s * y j ≤ |s * y j| := le_abs_self _
      _ = |y j| := by rw [abs_mul, hsabs, one_mul]
      _ ≤ |y 0| + |y 1| := hyj_le
      _ ≤ 1 := hy1
  have hself : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hval_self : f (WithLp.toLp 1 (Pi.single (M := fun _ : Fin 2 ↦ ℝ) j s)) = 1 := by
    change s * Pi.single (M := fun _ : Fin 2 ↦ ℝ) j s j = 1
    rw [Pi.single_eq_same, hself]
  refine ⟨?_, fun hge ↦ ?_⟩
  · rw [hval_self]; exact hbound
  · rw [hval_self] at hge
    change 1 ≤ s * y j at hge
    have hyj_eq : y j = s := by
      have h1 : s * y j = 1 := le_antisymm hbound hge
      rcases hs with rfl | rfl <;> linarith
    refine PiLp.ext fun i ↦ ?_
    fin_cases j
    · change y 0 = s at hyj_eq
      fin_cases i
      · exact hyj_eq
      · have h0 : |y 1| ≤ 0 := by rw [hyj_eq, hsabs] at hy1; linarith
        simpa using abs_nonpos_iff.mp h0
    · change y 1 = s at hyj_eq
      fin_cases i
      · have h0 : |y 0| ≤ 0 := by rw [hyj_eq, hsabs] at hy1; linarith
        simpa using abs_nonpos_iff.mp h0
      · exact hyj_eq

private lemma abs_add_signed_eq {t δ : ℝ} (ht : t ≠ 0) (hδ : 0 ≤ δ) :
    |t + δ * (if 0 < t then 1 else -1)| = |t| + δ := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · simp only [hneg.not_gt, ↓reduceIte, mul_neg, mul_one]
    rw [abs_of_neg hneg, abs_of_neg (by linarith)]; ring
  · exact absurd rfl ht
  · simp only [hpos, ↓reduceIte, mul_one]
    rw [abs_of_pos hpos, abs_of_pos (by linarith)]

private lemma abs_sub_signed_eq {t δ : ℝ} (ht : t ≠ 0) (hδt : δ ≤ |t|) :
    |t - δ * (if 0 < t then 1 else -1)| = |t| - δ := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · simp only [hneg.not_gt, ↓reduceIte, mul_neg, mul_one, sub_neg_eq_add]
    rw [abs_of_neg hneg] at hδt ⊢
    rw [abs_of_nonpos (by linarith)]; ring
  · exact absurd rfl ht
  · simp only [hpos, ↓reduceIte, mul_one]
    rw [abs_of_pos hpos] at hδt ⊢
    rw [abs_of_nonneg (by linarith)]

/-- Positive finite-dimensional benchmark: the extreme points of the closed `ℓ¹` unit ball in
`PiLp 1 (fun _ : Fin 2 ↦ ℝ)` are precisely the four coordinate vertices
`{(1, 0), (-1, 0), (0, 1), (0, -1)}`. -/
theorem extremePoints_l1ClosedBall_fin2 :
    (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ =
      {WithLp.toLp 1 ![(1 : ℝ), 0], WithLp.toLp 1 ![(-1 : ℝ), 0],
       WithLp.toLp 1 ![(0 : ℝ), 1], WithLp.toLp 1 ![(0 : ℝ), -1]} := by
  let B : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := Metric.closedBall 0 1
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    have hxB : |x 0| + |x 1| ≤ 1 := l1ClosedBall_fin2_norm_le.mp hx.1
    have hxsum : |x 0| + |x 1| = 1 := by
      by_contra hlt
      have hlt' : |x 0| + |x 1| < 1 := lt_of_le_of_ne hxB hlt
      let δ : ℝ := (1 - (|x 0| + |x 1|)) / 2
      have hδ_def : δ = (1 - (|x 0| + |x 1|)) / 2 := rfl
      have hδ : 0 < δ := by rw [hδ_def]; linarith
      let y₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![x 0 + δ, x 1]
      let y₂ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![x 0 - δ, x 1]
      have hy₁ : y₁ ∈ B := l1ClosedBall_fin2_norm_le.mpr <| by
        calc
          |y₁ 0| + |y₁ 1| = |x 0 + δ| + |x 1| := by simp [y₁]
          _ ≤ (|x 0| + δ) + |x 1| := by
            gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos hδ])
          _ ≤ 1 := by rw [hδ_def]; linarith
      have hy₂ : y₂ ∈ B := l1ClosedBall_fin2_norm_le.mpr <| by
        calc
          |y₂ 0| + |y₂ 1| = |x 0 - δ| + |x 1| := by simp [y₂]
          _ ≤ (|x 0| + δ) + |x 1| := by
            gcongr; exact (abs_sub_le _ 0 _).trans_eq (by simp [abs_of_pos hδ])
          _ ≤ 1 := by rw [hδ_def]; linarith
      have hseg : x ∈ openSegment ℝ y₁ y₂ := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, PiLp.ext fun i ↦ ?_⟩
        fin_cases i <;> simp [y₁, y₂] <;> ring
      have heq := hx.2 hy₁ hy₂ hseg
      have h0 : x 0 + δ = x 0 := by simpa [y₁] using congrArg (fun z ↦ z 0) heq
      linarith
    have hzero : x 0 = 0 ∨ x 1 = 0 := by
      by_contra hnz
      push Not at hnz
      let d₀ : ℝ := if 0 < x 0 then 1 else -1
      let d₁ : ℝ := if 0 < x 1 then 1 else -1
      let δ : ℝ := min |x 0| |x 1| / 2
      have hδ_def : δ = min |x 0| |x 1| / 2 := rfl
      have hδ : 0 < δ := by
        rw [hδ_def]; exact half_pos (lt_min (abs_pos.mpr hnz.1) (abs_pos.mpr hnz.2))
      have hδ0 : δ ≤ |x 0| := by
        rw [hδ_def]; exact (half_le_self (by positivity)).trans (min_le_left _ _)
      have hδ1 : δ ≤ |x 1| := by
        rw [hδ_def]; exact (half_le_self (by positivity)).trans (min_le_right _ _)
      have hx0_abs : |x 0 + δ * d₀| = |x 0| + δ := abs_add_signed_eq hnz.1 hδ.le
      have hx0_abs' : |x 0 - δ * d₀| = |x 0| - δ := abs_sub_signed_eq hnz.1 hδ0
      have hx1_abs : |x 1 - δ * d₁| = |x 1| - δ := abs_sub_signed_eq hnz.2 hδ1
      have hx1_abs' : |x 1 + δ * d₁| = |x 1| + δ := abs_add_signed_eq hnz.2 hδ.le
      let y₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![x 0 + δ * d₀, x 1 - δ * d₁]
      let y₂ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![x 0 - δ * d₀, x 1 + δ * d₁]
      have hy₁ : y₁ ∈ B := l1ClosedBall_fin2_norm_le.mpr <| by
        calc
          |y₁ 0| + |y₁ 1| = |x 0 + δ * d₀| + |x 1 - δ * d₁| := by simp [y₁]
          _ = |x 0| + |x 1| := by rw [hx0_abs, hx1_abs]; ring
          _ ≤ 1 := hxsum.le
      have hy₂ : y₂ ∈ B := l1ClosedBall_fin2_norm_le.mpr <| by
        calc
          |y₂ 0| + |y₂ 1| = |x 0 - δ * d₀| + |x 1 + δ * d₁| := by simp [y₂]
          _ = |x 0| + |x 1| := by rw [hx0_abs', hx1_abs']; ring
          _ ≤ 1 := hxsum.le
      have hseg : x ∈ openSegment ℝ y₁ y₂ := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, PiLp.ext fun i ↦ ?_⟩
        fin_cases i <;> simp [y₁, y₂] <;> ring
      have heq := hx.2 hy₁ hy₂ hseg
      have h0 : x 0 + δ * d₀ = x 0 := by simpa [y₁] using congrArg (fun z ↦ z 0) heq
      have hd0 : δ * d₀ = 0 := by linarith
      rcases mul_eq_zero.mp hd0 with hδ0' | hd0'
      · exact hδ.ne' hδ0'
      · dsimp only [d₀] at hd0'; split_ifs at hd0' <;> norm_num at hd0'
    rcases hzero with hx0 | hx1
    · rw [hx0, abs_zero, zero_add] at hxsum
      rcases eq_or_eq_neg_of_abs_eq hxsum with h | h
      · right; right; left; refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [hx0, h]
      · right; right; right; refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [hx0, h]
    · rw [hx1, abs_zero, add_zero] at hxsum
      rcases eq_or_eq_neg_of_abs_eq hxsum with h | h
      · left; refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [hx1, h]
      · right; left; refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [hx1, h]
  · rintro (rfl | rfl | rfl | rfl)
    · convert l1ClosedBall_fin2_vertex_extreme_aux 1 (Or.inl rfl) 0 using 1
      refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp
    · convert l1ClosedBall_fin2_vertex_extreme_aux (-1) (Or.inr rfl) 0 using 1
      refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp
    · convert l1ClosedBall_fin2_vertex_extreme_aux 1 (Or.inl rfl) 1 using 1
      refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp
    · convert l1ClosedBall_fin2_vertex_extreme_aux (-1) (Or.inr rfl) 1 using 1
      refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp

/-- Positive `[Nontrivial]` witness: in `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, the interior point
`p = (1 / 2, 1 / 4)` of the `ℓ¹` closed unit ball `B` is not an extreme point of `B`, yet
Minkowski's theorem represents `p` as a positive finite convex combination of affinely independent
extreme points of `B` (and explicitly as `(5 / 8) • (1, 0) + (1 / 4) • (0, 1) + (1 / 8) • (-1, 0)`).
-/
theorem mem_l1ClosedBall_fin2_pos_sum_witness :
    let B : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := Metric.closedBall 0 1
    let p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1 / 2, 1 / 4]
    p ∈ interior B ∧
      p ∉ B.extremePoints ℝ ∧
      (5 / 8 : ℝ) • WithLp.toLp 1 ![1, 0] + (1 / 4 : ℝ) • WithLp.toLp 1 ![0, 1] +
        (1 / 8 : ℝ) • WithLp.toLp 1 ![-1, 0] = p ∧
      ∃ (h : ℕ) (w : Fin h → ℝ) (f : Fin h → PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
        AffineIndependent ℝ f ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, f i ∈ B.extremePoints ℝ) ∧ (∑ i, w i • f i = p) := by
  intro B p
  have hp_norm : ‖p‖ < 1 := by
    rw [PiLp.norm_eq_of_L1]
    simp only [p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  have hp_int : p ∈ interior B := by
    rw [interior_closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (by norm_num : (1 : ℝ) ≠ 0)]
    simpa [Metric.mem_ball, dist_zero_right] using hp_norm
  have hp_not_ext : p ∉ B.extremePoints ℝ := by
    rw [extremePoints_l1ClosedBall_fin2]
    rintro (h | h | h | h) <;>
      · have h0 := congrArg (fun z : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ z 0) h
        norm_num [p] at h0
  have hexpl : (5 / 8 : ℝ) • WithLp.toLp 1 ![1, 0] + (1 / 4 : ℝ) • WithLp.toLp 1 ![0, 1] +
      (1 / 8 : ℝ) • WithLp.toLp 1 ![-1, 0] = p := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> norm_num [p]
  refine ⟨hp_int, hp_not_ext, hexpl, ?_⟩
  exact ((isCompact_closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1)
    |>.mem_iff_exists_pos_sum_affineIndependent_extremePoints (convex_closedBall 0 1)).mp
    (interior_subset hp_int)

/-- Sharpness witness for compactness: `(0, 1) ⊆ ℝ` is nonempty, bounded, and convex, yet has
no extreme points. -/
theorem extremePoints_Ioo_zero_one_eq_empty :
    (Set.Ioo (0 : ℝ) 1).extremePoints ℝ = ∅ := by
  ext x
  simp only [mem_extremePoints_iff_left, mem_empty_iff_false, iff_false]
  rintro ⟨⟨hx0, hx1⟩, hex⟩
  let δ : ℝ := min x (1 - x) / 2
  have hδ_def : δ = min x (1 - x) / 2 := rfl
  have hδ : 0 < δ := by rw [hδ_def]; exact half_pos (lt_min hx0 (sub_pos.mpr hx1))
  have hδx : δ < x := by
    rw [hδ_def]; exact (half_lt_self (lt_min hx0 (sub_pos.mpr hx1))).trans_le (min_le_left _ _)
  have hδ1 : δ < 1 - x := by
    rw [hδ_def]; exact (half_lt_self (lt_min hx0 (sub_pos.mpr hx1))).trans_le (min_le_right _ _)
  have heq := hex (x - δ) ⟨by linarith, by linarith⟩ (x + δ) ⟨by linarith, by linarith⟩
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ring⟩
  linarith

/-- Sharpness witness for compactness: `convexHull ℝ ((Set.Ioo (0 : ℝ) 1).extremePoints ℝ) ≠
Set.Ioo (0 : ℝ) 1`. -/
theorem convexHull_extremePoints_Ioo_ne :
    convexHull ℝ ((Set.Ioo (0 : ℝ) 1).extremePoints ℝ) ≠ Set.Ioo (0 : ℝ) 1 := by
  rw [extremePoints_Ioo_zero_one_eq_empty, convexHull_empty]
  intro h
  have hmem : (1 / 2 : ℝ) ∈ (∅ : Set ℝ) := h.symm ▸ ⟨by norm_num, by norm_num⟩
  exact hmem

/-- Sharpness witness for convexity: `{0, 1} ⊆ ℝ` is compact and nonempty, yet the convex hull of
its extreme points is `[0, 1] ≠ {0, 1}`. -/
theorem convexHull_extremePoints_pair_zero_one_ne :
    convexHull ℝ (({0, 1} : Set ℝ).extremePoints ℝ) = Set.Icc (0 : ℝ) 1 ∧
      convexHull ℝ (({0, 1} : Set ℝ).extremePoints ℝ) ≠ ({0, 1} : Set ℝ) := by
  have hext : ({0, 1} : Set ℝ).extremePoints ℝ = {0, 1} := by
    ext x
    simp only [mem_extremePoints_iff_left, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩⟩
    simp only [smul_eq_mul] at hmix
    rcases hx with rfl | rfl <;> rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;>
      nlinarith
  have hhull : convexHull ℝ (({0, 1} : Set ℝ).extremePoints ℝ) = Set.Icc (0 : ℝ) 1 := by
    rw [hext, convexHull_pair, segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
  refine ⟨hhull, ?_⟩
  rw [hhull]
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ ({0, 1} : Set ℝ) := h ▸ ⟨by norm_num, by norm_num⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hhalf
  norm_num at hhalf

private lemma infinite_seq_one_supp_lt
    {K : Set (ℕ → ℝ)}
    (hK_def : K = {x | (∀ n, 0 ≤ x n) ∧ (∀ n, ∑ k ∈ Finset.range n, x k ≤ 1)})
    {x : ℕ → ℝ} (hx : x ∈ K.extremePoints ℝ) {i j : ℕ} (hlt : i < j) :
    x i = 0 ∨ x j = 0 := by
  subst hK_def
  by_contra hnz
  push Not at hnz
  have hxi : 0 < x i := lt_of_le_of_ne (hx.1.1 i) hnz.1.symm
  have hxj : 0 < x j := lt_of_le_of_ne (hx.1.1 j) hnz.2.symm
  let δ : ℝ := min (x i) (x j) / 2
  have hδ_def : δ = min (x i) (x j) / 2 := rfl
  have hδ : 0 < δ := by rw [hδ_def]; exact half_pos (lt_min hxi hxj)
  have hδi : δ ≤ x i := by
    rw [hδ_def]; exact (half_le_self (by positivity)).trans (min_le_left _ _)
  have hδj : δ ≤ x j := by
    rw [hδ_def]; exact (half_le_self (by positivity)).trans (min_le_right _ _)
  let y₁ : ℕ → ℝ := x + δ • Pi.single i 1 - δ • Pi.single j 1
  let y₂ : ℕ → ℝ := x - δ • Pi.single i 1 + δ • Pi.single j 1
  have hij : i ≠ j := hlt.ne
  have hy₁ : y₁ ∈ {x : ℕ → ℝ | (∀ n, 0 ≤ x n) ∧ (∀ n, ∑ k ∈ Finset.range n, x k ≤ 1)} := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [y₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hni : n = i
      · subst hni; simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hij, mul_zero,
          sub_zero]; linarith
      · by_cases hnj : n = j
        · subst hnj; simp only [Pi.single_eq_of_ne (Ne.symm hij), mul_zero, add_zero,
            Pi.single_eq_same, mul_one]; linarith
        · simp [hni, hnj, hx.1.1 n]
    · have hsum_y₁ : ∀ m, ∑ k ∈ Finset.range m, y₁ k =
          ∑ k ∈ Finset.range m, x k + (if i ∈ Finset.range m then δ else 0) -
            (if j ∈ Finset.range m then δ else 0) := fun m ↦ by
        simp [y₁, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply]
      rw [hsum_y₁ n]
      by_cases hjn : j ∈ Finset.range n
      · have hin : i ∈ Finset.range n := Finset.mem_range.mpr (hlt.trans (Finset.mem_range.mp hjn))
        simp only [hin, hjn, ↓reduceIte, add_sub_cancel_right]; exact hx.1.2 n
      · by_cases hin : i ∈ Finset.range n
        · simp only [hin, hjn, ↓reduceIte, sub_zero]
          have hnj : n ≤ j := by rw [Finset.mem_range, not_lt] at hjn; exact hjn
          have hle_j : ∑ k ∈ Finset.range n, x k + x j ≤ ∑ k ∈ Finset.range (j + 1), x k := by
            have hsub_rng : insert j (Finset.range n) ⊆ Finset.range (j + 1) := by
              intro k hk
              rcases Finset.mem_insert.mp hk with hkj | hkn
              · rw [hkj]; exact Finset.mem_range.mpr (Nat.lt_succ_self j)
              · exact Finset.mem_range.mpr ((Finset.mem_range.mp hkn).trans (Nat.lt_succ_of_le hnj))
            calc
              ∑ k ∈ Finset.range n, x k + x j = ∑ k ∈ insert j (Finset.range n), x k := by
                rw [Finset.sum_insert hjn, add_comm]
              _ ≤ ∑ k ∈ Finset.range (j + 1), x k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun k _ _ ↦ hx.1.1 k
          linarith [hx.1.2 (j + 1)]
        · simp only [hin, hjn, ↓reduceIte, add_zero, sub_zero]; exact hx.1.2 n
  have hy₂ : y₂ ∈ {x : ℕ → ℝ | (∀ n, 0 ≤ x n) ∧ (∀ n, ∑ k ∈ Finset.range n, x k ≤ 1)} := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [y₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hni : n = i
      · subst hni; simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hij, mul_zero,
          add_zero]; linarith
      · by_cases hnj : n = j
        · subst hnj; simp only [Pi.single_eq_of_ne (Ne.symm hij), mul_zero, sub_zero,
            Pi.single_eq_same, mul_one]; linarith [hx.1.1 n]
        · simp [hni, hnj, hx.1.1 n]
    · have hsum_y₂ : ∀ m, ∑ k ∈ Finset.range m, y₂ k =
          ∑ k ∈ Finset.range m, x k - (if i ∈ Finset.range m then δ else 0) +
            (if j ∈ Finset.range m then δ else 0) := fun m ↦ by
        simp [y₂, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply]
      rw [hsum_y₂ n]
      by_cases hjn : j ∈ Finset.range n
      · have hin : i ∈ Finset.range n := Finset.mem_range.mpr (hlt.trans (Finset.mem_range.mp hjn))
        simp only [hin, hjn, ↓reduceIte, sub_add_cancel]; exact hx.1.2 n
      · by_cases hin : i ∈ Finset.range n
        · simp only [hin, hjn, ↓reduceIte, add_zero]; linarith [hx.1.2 n]
        · simp only [hin, hjn, ↓reduceIte, sub_zero, add_zero]; exact hx.1.2 n
  have hseg : x ∈ openSegment ℝ y₁ y₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext n; simp only [y₁, y₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heq := hx.2 hy₁ hy₂ hseg
  have hval := congrFun heq i
  simp only [y₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hij, smul_eq_mul, mul_one, mul_zero, sub_zero] at hval
  linarith

/-- Infinite-dimensional / closure sharpness witness: in the Hausdorff LCTVS `ℕ → ℝ`, the
compact convex set `K = {x | (∀ n, 0 ≤ x n) ∧ ∀ n, ∑ k ∈ Finset.range n, x k ≤ 1}` satisfies
`closure (convexHull ℝ (K.extremePoints ℝ)) = K` by Krein–Milman, has extreme points
`insert 0 (Set.range fun k : ℕ ↦ Pi.single k (1 : ℝ))`, yet `x₀ n = 2⁻¹ ^ (n + 1)` lies in
`K \ convexHull ℝ (K.extremePoints ℝ)`, so `convexHull ℝ (K.extremePoints ℝ) ≠ K` and
`Submodule.span ℝ (K.extremePoints ℝ)` is infinite-dimensional. -/
theorem infiniteDimensional_compact_convex_convexHull_extremePoints_ne :
    let K : Set (ℕ → ℝ) :=
      {x | (∀ n, 0 ≤ x n) ∧ (∀ n, ∑ k ∈ Finset.range n, x k ≤ 1)}
    let x₀ : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
    IsCompact K ∧ Convex ℝ K ∧
      closure (convexHull ℝ (K.extremePoints ℝ)) = K ∧
      K.extremePoints ℝ = insert 0 (Set.range fun k : ℕ ↦ Pi.single k (1 : ℝ)) ∧
      x₀ ∈ K ∧ x₀ ∉ convexHull ℝ (K.extremePoints ℝ) ∧
      convexHull ℝ (K.extremePoints ℝ) ≠ K ∧
      ¬ FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ)) := by
  intro K x₀
  have hK_sub : K ⊆ Set.univ.pi (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) := by
    intro x hx n _
    refine ⟨hx.1 n, ?_⟩
    have hsum := hx.2 (n + 1)
    have hle : x n ≤ ∑ k ∈ Finset.range (n + 1), x k :=
      Finset.single_le_sum (fun k _ ↦ hx.1 k) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hle.trans hsum
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {x : ℕ → ℝ | ∀ n, 0 ≤ x n} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun n ↦ isClosed_Ici.preimage (continuous_apply n)
    have hcont_sum : ∀ n : ℕ, Continuous (fun x : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, x k) := by
      intro n
      induction n with
      | zero => simp [continuous_const]
      | succ n ih =>
        have hsucc : (fun x : ℕ → ℝ ↦ ∑ k ∈ Finset.range (n + 1), x k) =
            fun x ↦ (∑ k ∈ Finset.range n, x k) + x n :=
          funext fun x ↦ Finset.sum_range_succ x n
        rw [hsucc]
        exact ih.add (continuous_apply n)
    have h2 : IsClosed {x : ℕ → ℝ | ∀ n, ∑ k ∈ Finset.range n, x k ≤ 1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun n ↦ isClosed_Iic.preimage (hcont_sum n)
    exact h1.inter h2
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hK_conv : Convex ℝ K := by
    rintro x hx y hy a b ha hb hab
    refine ⟨fun n ↦ add_nonneg (mul_nonneg ha (hx.1 n)) (mul_nonneg hb (hy.1 n)), fun n ↦ ?_⟩
    calc
      ∑ k ∈ Finset.range n, (a * x k + b * y k)
        = a * ∑ k ∈ Finset.range n, x k + b * ∑ k ∈ Finset.range n, y k := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by
        gcongr
        · exact hx.2 n
        · exact hy.2 n
      _ = 1 := by linarith
  have hK_km : closure (convexHull ℝ (K.extremePoints ℝ)) = K :=
    closure_convexHull_extremePoints hK_comp hK_conv
  have h_one_supp : ∀ x ∈ K.extremePoints ℝ, ∀ i j : ℕ, i ≠ j → x i = 0 ∨ x j = 0 := by
    intro x hx i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact infinite_seq_one_supp_lt rfl hx hlt
    · exact absurd rfl hij
    · exact (infinite_seq_one_supp_lt rfl hx hgt).symm
  have hext_eq : K.extremePoints ℝ = insert 0 (Set.range fun k : ℕ ↦ Pi.single k (1 : ℝ)) := by
    ext x
    simp only [mem_insert_iff, Set.mem_range]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        obtain ⟨k, hxk⟩ : ∃ k, x k ≠ 0 := by
          by_contra h
          push Not at h
          exact hx0 (funext h)
        refine ⟨k, funext fun j ↦ ?_⟩
        by_cases hjk : j = k
        · subst hjk
          rw [Pi.single_eq_same]
          have hle1 : x j ≤ 1 := (hK_sub hx.1 j (mem_univ j)).2
          by_contra hne1
          have hlt1 : x j < 1 := lt_of_le_of_ne hle1 (Ne.symm hne1)
          have hpos : 0 < x j := lt_of_le_of_ne (hx.1.1 j) hxk.symm
          have hx_eq : x = (x j) • Pi.single j (1 : ℝ) := by
            ext m
            by_cases hmj : m = j
            · subst hmj; simp
            · have hm0 := (h_one_supp x hx m j hmj).resolve_right hxk
              simp [hmj, hm0]
          have h0K : (0 : ℕ → ℝ) ∈ K := ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩
          have heK : Pi.single j (1 : ℝ) ∈ K := by
            refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
            · by_cases hnj : n = j <;> simp [hnj]
            · simp [Pi.single_apply]; split_ifs <;> norm_num
          have hseg : x ∈ openSegment ℝ (0 : ℕ → ℝ) (Pi.single j (1 : ℝ)) :=
            ⟨1 - x j, x j, sub_pos.mpr hlt1, hpos, by ring,
              by rw [smul_zero, zero_add, ← hx_eq]⟩
          have heq0 := hx.2 h0K heK hseg
          exact hxk (congrFun heq0 j).symm
        · rw [Pi.single_eq_of_ne hjk]
          exact ((h_one_supp x hx j k hjk).resolve_right hxk).symm
    · rintro (rfl | ⟨k, rfl⟩)
      · refine mem_extremePoints_iff_left.mpr ⟨⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩,
          fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
        ext n
        have hn0 : a * x₁ n + b * x₂ n = 0 := congrFun hmix n
        have hax₁ : a * x₁ n = 0 :=
          (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hx₁.1 n))
            (mul_nonneg hb.le (hx₂.1 n))).mp hn0 |>.1
        exact (mul_eq_zero.mp hax₁).resolve_left ha.ne'
      · have heK : Pi.single k (1 : ℝ) ∈ K := by
          refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
          · by_cases hnk : n = k <;> simp [hnk]
          · simp [Pi.single_apply]; split_ifs <;> norm_num
        refine mem_extremePoints_iff_left.mpr ⟨heK,
          fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
        have hxk1 : a * x₁ k + b * x₂ k = 1 := by simpa using congrFun hmix k
        have hx₁_le : x₁ k ≤ 1 := (hK_sub hx₁ k (mem_univ k)).2
        have hx₂_le : x₂ k ≤ 1 := (hK_sub hx₂ k (mem_univ k)).2
        have hx₁_eq : x₁ k = 1 := by nlinarith
        ext n
        by_cases hnk : n = k
        · subst hnk; simp [hx₁_eq]
        · have hle_both : x₁ n + x₁ k ≤ 1 := by
            have hbound := hx₁.2 (max n k + 1)
            have hsub2 : {n, k} ⊆ Finset.range (max n k + 1) := by
              intro m hm
              rcases Finset.mem_insert.mp hm with hmn | hmk
              · rw [hmn]; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
              · rw [Finset.mem_singleton] at hmk; rw [hmk]
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
            calc
              x₁ n + x₁ k = ∑ m ∈ ({n, k} : Finset ℕ), x₁ m := by rw [Finset.sum_pair hnk]
              _ ≤ ∑ m ∈ Finset.range (max n k + 1), x₁ m :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun m _ _ ↦ hx₁.1 m
              _ ≤ 1 := hbound
          have hx₁n : x₁ n = 0 := le_antisymm (by linarith) (hx₁.1 n)
          simp [hnk, hx₁n]
  have hx₀_K : x₀ ∈ K := by
    refine ⟨fun n ↦ by positivity, fun n ↦ ?_⟩
    have hgeom : ∑ k ∈ Finset.range n, x₀ k = 1 - (2 : ℝ)⁻¹ ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; simp only [x₀, pow_succ]; ring
    rw [hgeom]
    have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    linarith
  have hhull_fin : ∀ z ∈ convexHull ℝ (K.extremePoints ℝ), ∃ N : ℕ, ∀ n ≥ N, z n = 0 := by
    intro z hz
    rw [hext_eq] at hz
    refine convexHull_min (s := insert 0 (Set.range fun k : ℕ ↦ Pi.single k (1 : ℝ)))
      (t := {z : ℕ → ℝ | ∃ N : ℕ, ∀ n ≥ N, z n = 0}) ?_ ?_ hz
    · rintro y (rfl | ⟨k, rfl⟩)
      · exact ⟨0, fun _ _ ↦ rfl⟩
      · refine ⟨k + 1, fun n hn ↦ ?_⟩
        have hnk : n ≠ k := by omega
        exact Pi.single_eq_of_ne hnk _
    · rintro u ⟨Nu, hu⟩ v ⟨Nv, hv⟩ a b _ _ _
      exact ⟨max Nu Nv, fun n hn ↦ by
        simp [hu n ((le_max_left Nu Nv).trans hn), hv n ((le_max_right Nu Nv).trans hn)]⟩
  have hx₀_not : x₀ ∉ convexHull ℝ (K.extremePoints ℝ) := by
    intro hx₀_mem
    obtain ⟨N, hN⟩ := hhull_fin x₀ hx₀_mem
    have h0 := hN N le_rfl
    have hpos : (0 : ℝ) < x₀ N := by positivity
    linarith
  have hne : convexHull ℝ (K.extremePoints ℝ) ≠ K := fun h ↦ hx₀_not (h.symm ▸ hx₀_K)
  have hnot_fin : ¬ FiniteDimensional ℝ (Submodule.span ℝ (K.extremePoints ℝ)) := fun hfin ↦
    hne (hK_comp.convexHull_extremePoints_of_finiteDimensional_span_extremePoints hK_conv hfin)
  exact ⟨hK_comp, hK_conv, hK_km, hext_eq, hx₀_K, hx₀_not, hne, hnot_fin⟩

end Convex

namespace BishopPhelpsBollobas

open PaperLib.BishopPhelpsBollobas

/-- Infinite-dimensional positive witness for `normingStates`: in the infinite-dimensional real
Hilbert space `H = lp (fun _ : ℕ ↦ ℝ) 2`, the vector `x = lp.single 2 0 1` satisfies `x ≠ 0` and
has singleton `normingStates ℝ H x` (hence 1-dimensional span), so the finite-span Minkowski
representation theorem applies to `normingStates ℝ H x`. -/
theorem normingStates_lp2_smooth_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let x : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 (0 : ℕ) (1 : ℝ)
    ¬ FiniteDimensional ℝ H ∧
      x ≠ 0 ∧
      normingStates ℝ H x = {InnerProductSpace.toDual ℝ H x} ∧
      FiniteDimensional ℝ (Submodule.span ℝ (normingStates ℝ H x)) ∧
      convexHull ℝ ((normingStates ℝ H x).extremePoints ℝ) = normingStates ℝ H x := by
  intro H x
  have hx_norm : ‖x‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (0 : ℕ) (1 : ℝ)‖ = 1
    rw [lp.norm_single (by norm_num)]
    exact norm_one
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx_norm; exact zero_ne_one hx_norm
  have hnot_fin : ¬ FiniteDimensional ℝ H := by
    intro hfin
    let N : ℕ := Module.finrank ℝ H + 1
    have hli : LinearIndependent ℝ
        (fun i : Fin N ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.val (1 : ℝ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hsum i
      have hval := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (z : ℕ → ℝ) i.val) hsum
      rw [FunLike.coe_sum, Finset.sum_apply] at hval
      simpa [FunLike.coe_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply,
        Fin.val_inj] using hval
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact absurd hle (Nat.not_succ_le_self _)
  have hsingleton : normingStates ℝ H x = {InnerProductSpace.toDual ℝ H x} := by
    ext f
    rw [mem_normingStates_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hf1, hfx⟩
      let u : H := (InnerProductSpace.toDual ℝ H).symm f
      have hu_norm : ‖u‖ = 1 := by simpa [u] using hf1
      have hux : inner ℝ u x = 1 := by
        have hfx' : f x = 1 := by simpa [hx_norm] using hfx
        rw [← hfx']
        have hf_eq : f = InnerProductSpace.toDual ℝ H u :=
          ((InnerProductSpace.toDual ℝ H).apply_symm_apply f).symm
        conv_rhs => rw [hf_eq]
        exact (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := H) (x := u) (y := x)).symm
      have hsq : ‖u - x‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu_norm, hx_norm, hux]; ring
      have hu_eq : u = x := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      calc
        f = InnerProductSpace.toDual ℝ H u :=
          ((InnerProductSpace.toDual ℝ H).apply_symm_apply f).symm
        _ = InnerProductSpace.toDual ℝ H x := by rw [hu_eq]
    · rintro rfl; exact ⟨by simpa using hx_norm, by simp [hx_norm]⟩
  have hspan_fin : FiniteDimensional ℝ (Submodule.span ℝ (normingStates ℝ H x)) := by
    rw [hsingleton]; infer_instance
  exact ⟨hnot_fin, hx_ne, hsingleton, hspan_fin,
    convexHull_extremePoints_normingStates hx_ne hspan_fin⟩

private lemma normingStates_l1_fin2_pm_extreme (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let E := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
    let x : E := WithLp.toLp 1 ![(1 : ℝ), 0]
    let f_s : StrongDual ℝ E :=
      PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 +
        s • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1
    f_s ∈ normingStates ℝ E x →
      (∀ g ∈ normingStates ℝ E x, |g (WithLp.toLp 1 ![(0 : ℝ), 1])| ≤ 1) →
      f_s ∈ (normingStates ℝ E x).extremePoints ℝ := by
  intro E x f_s hf_mem hpair_bound
  have hx_norm : ‖x‖ = 1 := by rw [PiLp.norm_eq_of_L1]; simp [x, Fin.sum_univ_two]
  refine mem_extremePoints_iff_left.mpr ⟨hf_mem, fun g₁ hg₁ g₂ hg₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
  let y₀ : E := WithLp.toLp 1 ![(0 : ℝ), 1]
  have hval := ContinuousLinearMap.ext_iff.mp hmix y₀
  have hfval : f_s y₀ = s := by change y₀ 0 + s * y₀ 1 = s; simp [y₀]
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hfval] at hval
  have hg₁_b := abs_le.mp (hpair_bound g₁ hg₁)
  have hg₂_b := abs_le.mp (hpair_bound g₂ hg₂)
  have hg₁_y : g₁ y₀ = s := by
    rcases hs with rfl | rfl
    · nlinarith [hg₁_b.2, hg₂_b.2]
    · nlinarith [hg₁_b.1, hg₂_b.1]
  have hg₁_x : g₁ x = 1 := by
    rw [mem_normingStates_iff] at hg₁; simpa [hx_norm] using hg₁.2
  ext y
  have hy_decomp : y = y 0 • x + y 1 • y₀ := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · change y 0 = (y 0 • x + y 1 • y₀) 0
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp [x, y₀]
    · change y 1 = (y 0 • x + y 1 • y₀) 1
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp [x, y₀]
  calc
    g₁ y = g₁ (y 0 • x + y 1 • y₀) := by rw [← hy_decomp]
    _ = y 0 * g₁ x + y 1 * g₁ y₀ := by simp [map_add, map_smul]
    _ = y 0 + s * y 1 := by rw [hg₁_x, hg₁_y, mul_one, mul_comm]
    _ = f_s y := rfl

/-- Non-singleton `normingStates` benchmark: in `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` at `x = (1, 0)`,
`normingStates ℝ E x` is a 1-dimensional segment whose extreme points are `f₊(a, b) = a + b` and
`f₋(a, b) = a - b`, both lying in `(Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ`,
while `f₀(a, b) = a` lies in `normingStates ℝ E x \ (normingStates ℝ E x).extremePoints ℝ` and
is recovered as `(1 / 2) • f₊ + (1 / 2) • f₋`. -/
theorem normingStates_l1_fin2_segment_witness :
    let E := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
    let x : E := WithLp.toLp 1 ![(1 : ℝ), 0]
    let f_pos : StrongDual ℝ E :=
      PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 + PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1
    let f_neg : StrongDual ℝ E :=
      PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 - PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1
    let f_mid : StrongDual ℝ E := PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0
    x ≠ 0 ∧
      f_pos ∈ (normingStates ℝ E x).extremePoints ℝ ∧
      f_neg ∈ (normingStates ℝ E x).extremePoints ℝ ∧
      f_pos ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ ∧
      f_neg ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ ∧
      f_mid ∈ normingStates ℝ E x ∧
      f_mid ∉ (normingStates ℝ E x).extremePoints ℝ ∧
      (1 / 2 : ℝ) • f_pos + (1 / 2 : ℝ) • f_neg = f_mid ∧
      convexHull ℝ ((normingStates ℝ E x).extremePoints ℝ) = normingStates ℝ E x := by
  intro E x f_pos f_neg f_mid
  have hx_norm : ‖x‖ = 1 := by rw [PiLp.norm_eq_of_L1]; simp [x, Fin.sum_univ_two]
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx_norm; exact zero_ne_one hx_norm
  have hnorm_le_one : ∀ (s : ℝ), |s| ≤ 1 →
      ‖PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 +
        s • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1‖ ≤ 1 := by
    intro s hs
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, Real.norm_eq_abs]
    calc
      |y 0 + s * y 1| ≤ |y 0| + |s * y 1| := abs_add_le _ _
      _ = |y 0| + |s| * |y 1| := by rw [abs_mul]
      _ ≤ |y 0| + 1 * |y 1| := by gcongr
      _ = |y 0| + |y 1| := by rw [one_mul]
  have hmem_s : ∀ (s : ℝ), |s| ≤ 1 →
      PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 +
        s • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1 ∈ normingStates ℝ E x := by
    intro s hs
    rw [mem_normingStates_iff]
    have hval : (PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 +
        s • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1) x = ‖x‖ := by
      change x 0 + s * x 1 = ‖x‖
      simp [x, hx_norm]
    have hge1 : 1 ≤ ‖PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 +
        s • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1‖ := by
      have hle := (PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 +
        s • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1).le_opNorm x
      rw [hval, hx_norm, norm_one] at hle
      simpa using hle
    exact ⟨le_antisymm (hnorm_le_one s hs) hge1, hval⟩
  have hf_pos_mem : f_pos ∈ normingStates ℝ E x := by
    have h1 := hmem_s 1 (by norm_num); rwa [one_smul] at h1
  have hf_neg_mem : f_neg ∈ normingStates ℝ E x := by
    have h1 := hmem_s (-1) (by norm_num); rwa [neg_one_smul, ← sub_eq_add_neg] at h1
  have hf_mid_mem : f_mid ∈ normingStates ℝ E x := by
    have h1 := hmem_s 0 (by norm_num); rwa [zero_smul, add_zero] at h1
  have hpair_bound : ∀ g ∈ normingStates ℝ E x, |g (WithLp.toLp 1 ![(0 : ℝ), 1])| ≤ 1 := by
    intro g hg
    rw [mem_normingStates_iff] at hg
    calc
      |g (WithLp.toLp 1 ![(0 : ℝ), 1])| = ‖g (WithLp.toLp 1 ![(0 : ℝ), 1])‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ * ‖WithLp.toLp 1 ![(0 : ℝ), 1]‖ := g.le_opNorm _
      _ = 1 * 1 := by rw [hg.1, PiLp.norm_eq_of_L1]; simp [Fin.sum_univ_two]
      _ = 1 := one_mul 1
  have hf_pos_ext : f_pos ∈ (normingStates ℝ E x).extremePoints ℝ := by
    have hf1 : PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 +
        (1 : ℝ) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1 ∈ normingStates ℝ E x := by
      rw [one_smul]; exact hf_pos_mem
    have hex := normingStates_l1_fin2_pm_extreme 1 (Or.inl rfl) hf1 hpair_bound
    rwa [one_smul] at hex
  have hf_neg_ext : f_neg ∈ (normingStates ℝ E x).extremePoints ℝ := by
    have hf1 : PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0 +
        (-1 : ℝ) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 1 ∈ normingStates ℝ E x := by
      rw [neg_one_smul, ← sub_eq_add_neg]; exact hf_neg_mem
    have hex := normingStates_l1_fin2_pm_extreme (-1) (Or.inr rfl) hf1 hpair_bound
    rwa [neg_one_smul, ← sub_eq_add_neg] at hex
  have hmid_comb : (1 / 2 : ℝ) • f_pos + (1 / 2 : ℝ) • f_neg = f_mid := by
    ext y
    change (1 / 2 : ℝ) * (y 0 + y 1) + (1 / 2 : ℝ) * (y 0 - y 1) = y 0
    ring
  have hf_mid_not_ext : f_mid ∉ (normingStates ℝ E x).extremePoints ℝ := by
    intro hmem
    have heq := (mem_extremePoints_iff_left.mp hmem).2 f_pos hf_pos_mem f_neg hf_neg_mem
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid_comb⟩
    have hval := ContinuousLinearMap.ext_iff.mp heq (WithLp.toLp 1 ![(0 : ℝ), 1])
    change (0 : ℝ) + 1 = 0 at hval
    norm_num at hval
  have : FiniteDimensional ℝ (StrongDual ℝ E) :=
    (LinearMap.toContinuousLinearMap (E := E) (F' := ℝ)).finiteDimensional
  have hspan_fin : FiniteDimensional ℝ (Submodule.span ℝ (normingStates ℝ E x)) :=
    Submodule.finiteDimensional_of_le (le_top : _ ≤ (⊤ : Submodule ℝ (StrongDual ℝ E)))
  exact ⟨hx_ne, hf_pos_ext, hf_neg_ext,
    extremePoints_normingStates_subset hx_ne hf_pos_ext,
    extremePoints_normingStates_subset hx_ne hf_neg_ext,
    hf_mid_mem, hf_mid_not_ext, hmid_comb,
    convexHull_extremePoints_normingStates hx_ne hspan_fin⟩

end BishopPhelpsBollobas

end Witnesses
