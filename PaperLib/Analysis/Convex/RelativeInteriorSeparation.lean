/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Linear Images of Relative Interiors and Finite-Dimensional Proper Separation

In finite-dimensional real normed and inner product spaces, the relative interior
(`intrinsicInterior`) commutes with arbitrary linear images (Rockafellar, *Convex Analysis*,
Theorem 6.6), and two nonempty convex sets have disjoint relative interiors if and only if they
can be properly separated by a hyperplane (Rockafellar, *Convex Analysis*, Theorem 11.3).

## Main declarations

* `LinearMap.intrinsicInterior_image`: for any linear map `f : E →ₗ[ℝ] F` between
  finite-dimensional real normed spaces and any convex set `s : Set E`,
  `f '' intrinsicInterior ℝ s = intrinsicInterior ℝ (f '' s)`.
* `Convex.exists_hyperplane_properly_separating_of_disjoint_intrinsicInterior`: two nonempty
  convex subsets `C, D : Set E` of a finite-dimensional real inner product space with disjoint
  relative interiors admit a nonzero normal `u : E` and threshold `β : ℝ` with
  `∀ c ∈ C, inner ℝ u c ≤ β`, `∀ d ∈ D, β ≤ inner ℝ u d`, and
  `∃ c ∈ C, ∃ d ∈ D, inner ℝ u c < inner ℝ u d`.
* `Convex.disjoint_intrinsicInterior_iff_exists_hyperplane_properly_separating`: equivalence
  between disjointness of relative interiors and proper hyperplane separation.

## References

* Matthew S. Scott, *Bilateral facial reduction: qualification-free subdifferential calculus and
  exact duality*, arXiv:2510.12244 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Topology
open scoped Pointwise

section LinearImage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma affineSpan_image_linear (f : E →ₗ[ℝ] F) (s : Set E) :
    affineSpan ℝ (f '' s) = (affineSpan ℝ s).map f.toAffineMap :=
  (AffineSubspace.map_span f.toAffineMap s).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma vectorSpan_image_linear (f : E →ₗ[ℝ] F) (s : Set E) :
    vectorSpan ℝ (f '' s) = (vectorSpan ℝ s).map f := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, vsub_mem_vectorSpan ℝ hx hy, map_sub f x y⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [vectorSpan_def] at hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hv
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [show (fun x1 x2 : E ↦ x1 -ᵥ x2) x y = x - y from rfl, map_sub]
    exact vsub_mem_vectorSpan ℝ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma intrinsicInterior_image_subset (f : E →ₗ[ℝ] F) (s : Set E) :
    f '' intrinsicInterior ℝ s ⊆ intrinsicInterior ℝ (f '' s) := by
  rintro _ ⟨_, hx, rfl⟩
  rw [mem_intrinsicInterior] at hx ⊢
  obtain ⟨xA, hxU, rfl⟩ := hx
  let A := affineSpan ℝ s
  let B := affineSpan ℝ (f '' s)
  have hB : B = A.map f.toAffineMap := affineSpan_image_linear f s
  have hfxB : f (xA : E) ∈ B := hB ▸ ⟨(xA : E), xA.property, rfl⟩
  let g : A.direction →ₗ[ℝ] B.direction :=
    { toFun := fun v ↦ ⟨f v.val, by
        have hv : (v.val : E) ∈ vectorSpan ℝ s := by
          simpa [A, direction_affineSpan] using v.property
        have hfv : f v.val ∈ vectorSpan ℝ (f '' s) := by
          rw [vectorSpan_image_linear]; exact ⟨v.val, hv, rfl⟩
        simpa [B, direction_affineSpan] using hfv⟩
      map_add' := fun u v ↦ by ext; exact map_add f u.val v.val
      map_smul' := fun r v ↦ by ext; exact map_smul f r v.val }
  have hg_surj : Function.Surjective g := by
    rintro ⟨w, hw⟩
    have hw' : w ∈ vectorSpan ℝ (f '' s) := by
      simpa [B, direction_affineSpan] using hw
    rw [vectorSpan_image_linear] at hw'
    obtain ⟨v, hv, rfl⟩ := hw'
    have hvA : v ∈ A.direction := by simpa [A, direction_affineSpan] using hv
    exact ⟨⟨v, hvA⟩, rfl⟩
  have hU_open : IsOpen (interior (((↑) : A → E) ⁻¹' s)) := isOpen_interior
  obtain ⟨W, hW_open, hUW⟩ := isOpen_induced_iff.mp hU_open
  let V0 : Set B.direction := g '' ((fun v : A.direction ↦ (xA : E) + (v : E)) ⁻¹' W)
  have hV0_open : IsOpen V0 :=
    (g.toContinuousLinearMap.isOpenMap hg_surj) _
      (hW_open.preimage (continuous_const.add (Submodule.subtypeL A.direction).continuous))
  let φ : B.direction → B := fun v ↦ ⟨f (xA : E) + (v : F), by
    have hv' : (v : F) +ᵥ f (xA : E) ∈ B := AffineSubspace.vadd_mem_of_mem_direction v.property hfxB
    simpa [vadd_eq_add, add_comm] using hv'⟩
  have hφ_open : IsOpenMap φ := by
    let ψ : B.direction ≃ₜ B :=
      { toFun := φ
        invFun := fun y ↦ ⟨(y : F) - f (xA : E), AffineSubspace.vsub_mem_direction y.property hfxB⟩
        left_inv := fun v ↦ by ext; simp [φ]
        right_inv := fun y ↦ by ext; simp [φ]
        continuous_toFun :=
          (continuous_const.add (Submodule.subtypeL B.direction).continuous).subtype_mk _
        continuous_invFun :=
          (continuous_subtypeVal.sub continuous_const).subtype_mk _ }
    exact ψ.isOpenMap
  have hV_sub : φ '' V0 ⊆ ((↑) : B → F) ⁻¹' (f '' s) := by
    rintro _ ⟨_, ⟨vA, hvW, rfl⟩, rfl⟩
    have hmem_A : (xA : E) + (vA : E) ∈ A := by
      have hv' : (vA : E) +ᵥ (xA : E) ∈ A :=
        AffineSubspace.vadd_mem_of_mem_direction vA.property xA.property
      simpa [vadd_eq_add, add_comm] using hv'
    have hmem_int : (⟨(xA : E) + (vA : E), hmem_A⟩ : A) ∈ interior (((↑) : A → E) ⁻¹' s) := by
      rw [← hUW]; exact hvW
    have hmem_s : (xA : E) + (vA : E) ∈ s := interior_subset (s := ((↑) : A → E) ⁻¹' s) hmem_int
    exact ⟨(xA : E) + (vA : E), hmem_s, by simp [φ, g, map_add]⟩
  refine ⟨⟨f (xA : E), hfxB⟩, ?_, rfl⟩
  refine mem_interior.mpr ⟨φ '' V0, hV_sub, hφ_open _ hV0_open, ⟨0, ⟨0, ?_, by ext; simp [g]⟩, ?_⟩⟩
  · have hx_in : xA ∈ ((↑) : A → E) ⁻¹' W := by rw [hUW]; exact hxU
    simpa using hx_in
  · ext; simp [φ]

/-- **Linear image of the relative interior** (Rockafellar, *Convex Analysis*, Theorem 6.6):
for any linear map `f : E →ₗ[ℝ] F` between finite-dimensional real normed spaces and any convex
set `s : Set E`, `f '' intrinsicInterior ℝ s = intrinsicInterior ℝ (f '' s)`. -/
theorem LinearMap.intrinsicInterior_image (f : E →ₗ[ℝ] F) {s : Set E} (hs : Convex ℝ s) :
    f '' intrinsicInterior ℝ s = intrinsicInterior ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  refine Subset.antisymm (intrinsicInterior_image_subset f s) fun y hy ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hsne.intrinsicInterior hs
  have hfx₀ : f x₀ ∈ intrinsicInterior ℝ (f '' s) :=
    intrinsicInterior_image_subset f s ⟨x₀, hx₀, rfl⟩
  have hv_dir : y - f x₀ ∈ (affineSpan ℝ (f '' s)).direction :=
    AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (f '' s) (intrinsicInterior_subset (𝕜 := ℝ) hy))
      (subset_affineSpan ℝ (f '' s) (intrinsicInterior_subset (𝕜 := ℝ) hfx₀))
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hv_dir
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hmem_img : y + ε • (y - f x₀) ∈ f '' s :=
    hδ (y := ε) (by rw [Real.dist_0_eq_abs, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
  obtain ⟨z, hzs, hfz⟩ := hmem_img
  have h1ε : 0 < 1 + ε := by linarith
  let a : ℝ := ε / (1 + ε)
  let b : ℝ := 1 / (1 + ε)
  have ha : 0 < a := div_pos hε_pos h1ε
  have hb : 0 < b := div_pos zero_lt_one h1ε
  have hab : a + b = 1 := by
    have h1 : a + b = (ε + 1) / (1 + ε) := by simp only [a, b]; ring
    rw [h1, add_comm ε 1, div_self h1ε.ne']
  have hx_seg : a • x₀ + b • z ∈ openSegment ℝ x₀ z :=
    ⟨a, b, ha, hb, hab, rfl⟩
  have hx_int : a • x₀ + b • z ∈ intrinsicInterior ℝ s :=
    hs.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx₀ (subset_intrinsicClosure hzs) hx_seg
  refine ⟨a • x₀ + b • z, hx_int, ?_⟩
  rw [map_add, map_smul, map_smul, hfz]
  have hcoeff : a • f x₀ + b • (y + ε • (y - f x₀)) =
      (b * (1 + ε)) • y + (a - b * ε) • f x₀ := by
    module
  have hb1 : b * (1 + ε) = 1 := by simp only [b]; field_simp [h1ε.ne']
  have ha1 : a - b * ε = 0 := by simp only [a, b]; field_simp [h1ε.ne']; ring
  rw [hcoeff, hb1, ha1, one_smul, zero_smul, add_zero]

end LinearImage

namespace Convex

section ProperSeparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma intrinsicInterior_sub {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    intrinsicInterior ℝ (D - C) = intrinsicInterior ℝ D - intrinsicInterior ℝ C := by
  let subLin : E × E →ₗ[ℝ] E := LinearMap.fst ℝ E E - LinearMap.snd ℝ E E
  have hsub_img : subLin '' (D ×ˢ C) = D - C := by
    ext z; simp only [subLin, mem_image, mem_prod, Prod.exists, LinearMap.sub_apply,
      LinearMap.snd_apply, LinearMap.fst_apply, Set.mem_sub]
    exact ⟨fun ⟨d, c, ⟨hd, hc⟩, hcd⟩ ↦ ⟨d, hd, c, hc, hcd⟩,
      fun ⟨d, hd, c, hc, hcd⟩ ↦ ⟨d, c, ⟨hd, hc⟩, hcd⟩⟩
  have hsub_int : subLin '' (intrinsicInterior ℝ D ×ˢ intrinsicInterior ℝ C) =
      intrinsicInterior ℝ D - intrinsicInterior ℝ C := by
    ext z; simp only [subLin, mem_image, mem_prod, Prod.exists, LinearMap.sub_apply,
      LinearMap.snd_apply, LinearMap.fst_apply, Set.mem_sub]
    exact ⟨fun ⟨d, c, ⟨hd, hc⟩, hcd⟩ ↦ ⟨d, hd, c, hc, hcd⟩,
      fun ⟨d, hd, c, hc, hcd⟩ ↦ ⟨d, c, ⟨hd, hc⟩, hcd⟩⟩
  rw [← hsub_img, ← LinearMap.intrinsicInterior_image subLin (hD.prod hC),
    intrinsicInterior_prod_eq, hsub_int]

omit [FiniteDimensional ℝ E] in
private lemma affineSpan_direction_preimage_eq_top {K : Set E}
    (h0A : (0 : E) ∈ affineSpan ℝ K) :
    affineSpan ℝ (((↑) : (affineSpan ℝ K).direction → E) ⁻¹' K) = ⊤ := by
  have : Nonempty (affineSpan ℝ K) := ⟨⟨0, h0A⟩⟩
  let e := (AffineEquiv.vaddConst ℝ (⟨0, h0A⟩ : affineSpan ℝ K)).symm
  have himg : e '' (((↑) : affineSpan ℝ K → E) ⁻¹' K) =
      (((↑) : (affineSpan ℝ K).direction → E) ⁻¹' K) := by
    ext v; constructor
    · rintro ⟨p, hp, rfl⟩
      change (p : E) - (0 : E) ∈ K
      simpa using hp
    · intro hv
      refine ⟨⟨(v : E), by simpa using AffineSubspace.vadd_mem_of_mem_direction v.property h0A⟩,
        hv, ?_⟩
      ext; simp [e]
  have hKne' : K.Nonempty := by
    by_contra hK_empty
    rw [Set.not_nonempty_iff_eq_empty] at hK_empty
    subst hK_empty
    cases h0A with | intro w hw => exact hw.1
  have : Nonempty K := hKne'.to_subtype
  rw [← himg, show (e : affineSpan ℝ K → (affineSpan ℝ K).direction) =
    (e : affineSpan ℝ K →ᵃ[ℝ] (affineSpan ℝ K).direction) from rfl,
    ← AffineSubspace.map_span, affineSpan_coe_preimage_eq_top, eq_top_iff]
  rintro v _
  exact ⟨e.symm v, trivial, e.apply_symm_apply v⟩

private lemma exists_hyperplane_separating_zero_of_notMem_intrinsicInterior
    {K : Set E} (hK : Convex ℝ K) (hKne : K.Nonempty) (h0 : (0 : E) ∉ intrinsicInterior ℝ K) :
    ∃ u : E, u ≠ 0 ∧ (∀ k ∈ K, 0 ≤ inner ℝ u k) ∧ (∃ k ∈ K, 0 < inner ℝ u k) := by
  by_cases h0A : (0 : E) ∈ affineSpan ℝ K
  · have hmemV : ∀ x : E, x ∈ (affineSpan ℝ K).direction ↔ x ∈ affineSpan ℝ K := fun x ↦
      ⟨fun hx ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction hx h0A,
       fun hx ↦ by simpa using AffineSubspace.vsub_mem_direction hx h0A⟩
    let KV : Set (affineSpan ℝ K).direction := ((↑) : (affineSpan ℝ K).direction → E) ⁻¹' K
    have hKV_conv : Convex ℝ KV := hK.linear_preimage (affineSpan ℝ K).direction.subtype
    have hKV_ne : KV.Nonempty := by
      obtain ⟨k, hk⟩ := hKne
      exact ⟨⟨k, (hmemV k).2 (subset_affineSpan ℝ K hk)⟩, hk⟩
    have h0_not_int : (0 : (affineSpan ℝ K).direction) ∉ interior KV := by
      intro h0int
      apply h0
      rw [mem_intrinsicInterior]
      let e : affineSpan ℝ K ≃ₜ (affineSpan ℝ K).direction :=
        { toFun := fun p ↦ ⟨p.val, (hmemV p.val).2 p.property⟩
          invFun := fun v ↦ ⟨v.val, (hmemV v.val).1 v.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := continuous_subtypeVal.subtype_mk _
          continuous_invFun := continuous_subtypeVal.subtype_mk _ }
      refine ⟨⟨0, h0A⟩, ?_, rfl⟩
      have hpre : ((↑) : affineSpan ℝ K → E) ⁻¹' K = e ⁻¹' KV := rfl
      rw [hpre, ← e.preimage_interior]
      exact h0int
    have hint_ne : (interior KV).Nonempty := by
      rw [Convex.interior_nonempty_iff_affineSpan_eq_top hKV_conv]
      exact affineSpan_direction_preimage_eq_top h0A
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hKV_conv.interior isOpen_interior h0_not_int
    rw [map_zero] at hφ
    obtain ⟨z₀, hz₀⟩ := hint_ne
    have hφz₀ : 0 < φ z₀ := hφ z₀ hz₀
    have hφ_nonneg : ∀ z ∈ KV, 0 ≤ φ z := by
      intro z hz
      by_cases hzz₀ : z = z₀
      · subst hzz₀; exact hφz₀.le
      · have hseg : ∀ n : ℕ, ((1 - (((n : ℝ) + 2)⁻¹)) • z +
            (((n : ℝ) + 2)⁻¹) • z₀) ∈ interior KV := fun n ↦ by
          have ht : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
          have ht1 : ((n : ℝ) + 2)⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]; right; linarith
          refine hKV_conv.openSegment_interior_closure_subset_interior hz₀ (subset_closure hz) ?_
          exact ⟨((n : ℝ) + 2)⁻¹, 1 - ((n : ℝ) + 2)⁻¹, ht, sub_pos.mpr ht1,
            add_sub_cancel _ _, add_comm _ _⟩
        have h0_tend : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹)) Filter.atTop (𝓝 0) := by
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)
          simpa [one_div, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
            one_add_one_eq_two] using h1
        have hpt : Filter.Tendsto (fun n : ℕ ↦ ((1 - (((n : ℝ) + 2)⁻¹)) • z +
            (((n : ℝ) + 2)⁻¹) • z₀)) Filter.atTop (𝓝 z) := by
          have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 - (((n : ℝ) + 2)⁻¹)) • z)
              Filter.atTop (𝓝 ((1 - (0 : ℝ)) • z)) :=
            Filter.Tendsto.smul (M := ℝ)
              (Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) h0_tend)
              (tendsto_const_nhds (x := z))
          have h2 : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹) • z₀)
              Filter.atTop (𝓝 ((0 : ℝ) • z₀)) :=
            Filter.Tendsto.smul (M := ℝ) h0_tend (tendsto_const_nhds (x := z₀))
          simpa using h1.add h2
        exact ge_of_tendsto' ((φ.continuous.tendsto z).comp hpt) fun n ↦ (hφ _ (hseg n)).le
    let uV : (affineSpan ℝ K).direction :=
      (InnerProductSpace.toDual ℝ (affineSpan ℝ K).direction).symm φ
    refine ⟨(uV : E), ?_, fun k hk ↦ ?_, ⟨(z₀ : E), interior_subset (s := KV) hz₀, ?_⟩⟩
    · intro hu0
      have huV0 : uV = 0 := Subtype.ext hu0
      have hφ0 : φ z₀ = 0 := by
        rw [← (InnerProductSpace.toDual ℝ (affineSpan ℝ K).direction).apply_symm_apply φ]
        simp [uV, huV0]
      linarith
    · have hkV : k ∈ (affineSpan ℝ K).direction := (hmemV k).2 (subset_affineSpan ℝ K hk)
      have hinner : inner ℝ (uV : E) k = φ ⟨k, hkV⟩ := by
        change inner ℝ uV ⟨k, hkV⟩ = φ ⟨k, hkV⟩
        exact InnerProductSpace.toDual_symm_apply
      rw [hinner]
      exact hφ_nonneg ⟨k, hkV⟩ hk
    · have hinner : inner ℝ (uV : E) (z₀ : E) = φ z₀ := by
        change inner ℝ uV z₀ = φ z₀
        exact InnerProductSpace.toDual_symm_apply
      rw [hinner]
      exact hφz₀
  · obtain ⟨a₀, ha₀⟩ := hKne
    let V := (affineSpan ℝ K).direction
    let u : E := Vᗮ.starProjection a₀
    have hu_mem : u ∈ Vᗮ := Submodule.starProjection_apply_mem Vᗮ a₀
    have hu_ne : u ≠ 0 := by
      intro hu0
      have ha₀V : a₀ ∈ V := by
        rw [← V.orthogonal_orthogonal, Submodule.mem_orthogonal]
        intro w hw
        have horth : a₀ - u ∈ Vᗮᗮ := Submodule.sub_starProjection_mem_orthogonal a₀
        rw [hu0, sub_zero, V.orthogonal_orthogonal] at horth
        rw [Submodule.mem_orthogonal] at hw
        rw [real_inner_comm]
        exact hw a₀ horth
      apply h0A
      have hsub : (0 : E) = (-a₀) +ᵥ a₀ := by simp
      rw [hsub]
      exact AffineSubspace.vadd_mem_of_mem_direction (V.neg_mem ha₀V)
        (subset_affineSpan ℝ K ha₀)
    have hinner_const : ∀ k ∈ K, inner ℝ u k = ‖u‖ ^ 2 := by
      intro k hk
      have hka₀ : k - a₀ ∈ V :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hk) (subset_affineSpan ℝ K ha₀)
      have horth1 : inner ℝ u (k - a₀) = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal hka₀ hu_mem
      have horth2 : inner ℝ u (a₀ - u) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hu_mem
          (Submodule.sub_starProjection_mem_orthogonal a₀)
      have h1 : inner ℝ u k = inner ℝ u a₀ := by
        rw [inner_sub_right] at horth1; linarith
      have h2 : inner ℝ u a₀ = inner ℝ u u := by
        rw [inner_sub_right] at horth2; linarith
      rw [h1, h2, real_inner_self_eq_norm_sq]
    refine ⟨u, hu_ne, fun k hk ↦ ?_, ⟨a₀, ha₀, ?_⟩⟩
    · rw [hinner_const k hk]; positivity
    · rw [hinner_const a₀ ha₀]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu_ne)

/-- **Proper hyperplane separation of disjoint relative interiors** (Rockafellar, *Convex Analysis*,
Theorem 11.3): if `C, D : Set E` are nonempty convex subsets of a finite-dimensional real inner
product space with `Disjoint (intrinsicInterior ℝ C) (intrinsicInterior ℝ D)`, there exist a
nonzero vector `u : E` and scalar `β : ℝ` such that `inner ℝ u c ≤ β ≤ inner ℝ u d` for all `c ∈ C`,
`d ∈ D`, with strict inequality `inner ℝ u c₀ < inner ℝ u d₀` for at least one pair
`(c₀, d₀) ∈ C × D`. -/
theorem exists_hyperplane_properly_separating_of_disjoint_intrinsicInterior
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hdisj : Disjoint (intrinsicInterior ℝ C) (intrinsicInterior ℝ D)) :
    ∃ (u : E) (β : ℝ), u ≠ 0 ∧
      (∀ c ∈ C, inner ℝ u c ≤ β) ∧
      (∀ d ∈ D, β ≤ inner ℝ u d) ∧
      (∃ c ∈ C, ∃ d ∈ D, inner ℝ u c < inner ℝ u d) := by
  have h0_not_mem : (0 : E) ∉ intrinsicInterior ℝ (D - C) := by
    rw [intrinsicInterior_sub hC hD, Set.mem_sub]
    rintro ⟨d, hd, c, hc, hdc⟩
    have heq : d = c := sub_eq_zero.mp hdc
    exact Set.disjoint_left.mp hdisj hc (heq ▸ hd)
  obtain ⟨u, hu_ne, hnonneg, ⟨k₀, hk₀, hpos⟩⟩ :=
    exists_hyperplane_separating_zero_of_notMem_intrinsicInterior (hD.sub hC) (hDne.sub hCne)
      h0_not_mem
  obtain ⟨d₀, hd₀, c₀, hc₀, rfl⟩ := Set.mem_sub.mp hk₀
  let S : Set ℝ := (fun c ↦ inner ℝ u c) '' C
  have hSne : S.Nonempty := hCne.image _
  have hSbdd : BddAbove S := by
    refine ⟨inner ℝ u d₀, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have h0 := hnonneg (d₀ - c) (Set.sub_mem_sub hd₀ hc)
    rw [inner_sub_right] at h0; linarith
  refine ⟨u, sSup S, hu_ne, fun c hc ↦ le_csSup hSbdd ⟨c, hc, rfl⟩, fun d hd ↦ ?_,
    ⟨c₀, hc₀, d₀, hd₀, ?_⟩⟩
  · refine csSup_le hSne ?_
    rintro _ ⟨c, hc, rfl⟩
    have h0 := hnonneg (d - c) (Set.sub_mem_sub hd hc)
    rw [inner_sub_right] at h0; linarith
  · rw [inner_sub_right] at hpos; linarith

/-- Two nonempty convex subsets of a finite-dimensional real inner product space have disjoint
relative interiors if and only if they can be properly separated by a hyperplane. -/
theorem disjoint_intrinsicInterior_iff_exists_hyperplane_properly_separating
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCne : C.Nonempty) (hDne : D.Nonempty) :
    Disjoint (intrinsicInterior ℝ C) (intrinsicInterior ℝ D) ↔
      ∃ (u : E) (β : ℝ), u ≠ 0 ∧
        (∀ c ∈ C, inner ℝ u c ≤ β) ∧
        (∀ d ∈ D, β ≤ inner ℝ u d) ∧
        (∃ c ∈ C, ∃ d ∈ D, inner ℝ u c < inner ℝ u d) := by
  refine ⟨exists_hyperplane_properly_separating_of_disjoint_intrinsicInterior hC hD hCne hDne, ?_⟩
  rintro ⟨u, β, _, hC_le, hD_ge, ⟨c₀, hc₀, d₀, hd₀, hlt⟩⟩
  rw [Set.disjoint_left]
  intro x hxC hxD
  have h1 : inner ℝ u x = β := by
    have hle : inner ℝ u x ≤ β := hC_le x (intrinsicInterior_subset (𝕜 := ℝ) hxC)
    have hge : β ≤ inner ℝ u x := hD_ge x (intrinsicInterior_subset (𝕜 := ℝ) hxD)
    linarith
  let a : E →ᵃ[ℝ] ℝ :=
    { toFun := fun z ↦ inner ℝ u z
      linear := (innerSL ℝ u).toLinearMap
      map_vadd' := fun p v ↦ by simp [vadd_eq_add, inner_add_right] }
  let b : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E β
  have hxC_hull : x ∈ intrinsicInterior ℝ (convexHull ℝ C) := by
    rwa [hC.convexHull_eq]
  have hxD_hull : x ∈ intrinsicInterior ℝ (convexHull ℝ D) := by
    rwa [hD.convexHull_eq]
  have hc₀_eq : inner ℝ u c₀ = β :=
    TauCeti.eq_of_le_of_mem_intrinsicInterior (s := C) (a := a) (b := b)
      (fun c hc ↦ hC_le c hc) hxC_hull h1 (subset_convexHull ℝ C hc₀)
  have hd₀_eq : β = inner ℝ u d₀ :=
    TauCeti.eq_of_le_of_mem_intrinsicInterior (s := D) (a := b) (b := a)
      (fun d hd ↦ hD_ge d hd) hxD_hull h1.symm (subset_convexHull ℝ D hd₀)
  linarith

end ProperSeparation

end Convex

end
