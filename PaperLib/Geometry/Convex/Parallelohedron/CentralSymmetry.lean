/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Parallelohedron.TilingPolytope
public import PaperLib.Geometry.Convex.Polytope.MinkowskiUniqueness

import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Central Symmetry of Convex Translational Tiles

This module proves the central-symmetry half of McMullen's necessity theorem (McMullen 1980,
Theorem 1): every convex compact body with nonempty interior that tiles a finite-dimensional real
inner product space by a countable family of translates is centrally symmetric
(`IsTranslationalTilingData.isCentrallySymmetric`).

It also provides the facet-interior geometric primitives reused in the facet-symmetry proof:

1. **Inward-step lemma (`exists_pos_inward_mem_interior_facet`)**:
   from any intrinsic interior point `x ∈ intrinsicInterior ℝ F` of a facet `F` with outward unit
   normal `u`, every sufficiently short step `w` with `⟪w, u⟫ < 0` lands in `interior P`.
2. **Pairwise disjointness (`pairwise_disjoint_vadd_intrinsicInterior_facet`)**: for any
   interior-disjoint packing `{t +ᵥ P | t ∈ T}`, the relative interiors `t +ᵥ intrinsicInterior ℝ F`
   are pairwise disjoint.
3. **Opposite-facet matching (`exists_mem_vadd_supportFaceSet_neg_of_frequently`)**: if a ray
   leaving `x ∈ t +ᵥ intrinsicInterior ℝ F` along `+u` meets `⋃ s ∈ T, s +ᵥ P` at arbitrarily
   small positive distances, then `x ∈ s +ᵥ supportFaceSet P (-u)` for some `s ∈ T`, `s ≠ t`.
4. **Equal opposite facet areas and central symmetry**: comparing `(d - 1)`-dimensional Euclidean
   Hausdorff measures on `tileBall T R` vs. `tileBall T (R + 2 * D)` and taking `R → ∞` yields
   equal opposite facet areas and hence `PaperLib.Convex.IsCentrallySymmetric P` via
   `PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq`.

## Main declarations

- `PaperLib.Geometry.Convex.Parallelohedron.exists_pos_inward_mem_interior_facet`
- `PaperLib.Geometry.Convex.Parallelohedron.pairwise_disjoint_vadd_intrinsicInterior_facet`
- `PaperLib.Geometry.Convex.Parallelohedron.exists_mem_vadd_supportFaceSet_neg_of_frequently`
- `PaperLib.Geometry.Convex.Parallelohedron.exists_mem_vadd_supportFaceSet_neg_of_mem_vadd_ri`
- `PaperLib.Geometry.Convex.Parallelohedron.euclideanHausdorffMeasure_intrinsicInterior_facet_eq`
- `PaperLib.Geometry.Convex.Parallelohedron.euclideanHausdorffMeasure_supportFaceSet_lt_top`
- `PaperLib.Geometry.Convex.Parallelohedron.IsTranslationalTilingData.isCentrallySymmetric`

## References

- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121, Theorem 1.
- H. Minkowski, *Allgemeine Lehrsätze über die convexen Polyeder*, Nachr. Ges. Wiss. Göttingen
  Math.-Phys. Kl. (1897), 198--219.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

/-! ### 1. Inward Step and Local Geometry at Facet Relative Interiors -/

section FacetGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Convex combination of a point of a convex set with an interior point stays in the interior. -/
theorem combo_mem_interior_of_mem_of_mem_interior {K : Set E} (hK : Convex ℝ K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ interior K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior K := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  refine mem_interior.mpr ⟨Metric.ball ((1 - t) • x + t • y) (t * ρ), fun z hz ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (mul_pos ht0 hρ)⟩
  let y' : E := y + t⁻¹ • (z - ((1 - t) • x + t • y))
  have hy'_ball : y' ∈ Metric.ball y ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    calc t⁻¹ * ‖z - ((1 - t) • x + t • y)‖ < t⁻¹ * (t * ρ) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = ρ := inv_mul_cancel_left₀ ht0.ne' ρ
  have hy'K : y' ∈ K := interior_subset (hball hy'_ball)
  have hz_eq : z = (1 - t) • x + t • y' := by
    dsimp [y']
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hz_eq]
  exact hK hx hy'K (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)

/-- **Inward-step lemma at a facet relative interior point**: if `F` is a facet of a
full-dimensional polytope `P` with outward unit normal `u` and `x ∈ intrinsicInterior ℝ F`, then
there exists `r > 0` such that `x + w ∈ interior P` for every `w` with `‖w‖ < r` and
`⟪w, u⟫ < 0`. -/
theorem exists_pos_inward_mem_interior_facet
    {P F : Set E} (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ normalCone P F)
    {x : E} (hx : x ∈ intrinsicInterior ℝ F) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : E, ‖w‖ < r → ⟪w, u⟫ < 0 → x + w ∈ interior P := by
  classical
  obtain ⟨uG, cG, hprops, hP_inter⟩ := hP.eq_iInter_facet_halfspace hPint
  let ι := {G : Set E // IsFacet P G}
  let _ : Fintype ι := hP.finite_facets.fintype
  have hF_u : uG ⟨F, hF⟩ = u :=
    (hP.existsUnique_unit_normal_of_isFacet hPint hF).unique
      ⟨(hprops ⟨F, hF⟩).1, (hprops ⟨F, hF⟩).2.1⟩ ⟨hu_norm, hu_mem⟩
  have hxF : x ∈ F := intrinsicInterior_subset hx
  have hxP : x ∈ P := hF.isFace.subset hxF
  have hstrict : ∀ G : ι, G.1 ≠ F → ⟪x, uG G⟫ < cG G := by
    intro G hne
    have hle : ⟪x, uG G⟫ ≤ cG G := by
      have hx' := hP_inter ▸ hxP
      exact Set.mem_iInter.mp hx' G
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    let a : E →ᵃ[ℝ] ℝ :=
      { toFun := fun z ↦ cG G - ⟪z, uG G⟫
        linear := -(innerSL ℝ (uG G)).toLinearMap
        map_vadd' p v := by
          simp only [vadd_eq_add, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
            innerSL_apply_apply, inner_add_left, real_inner_comm v (uG G)]
          ring }
    have ha_nn : ∀ z ∈ F, 0 ≤ a z := fun z hz ↦ by
      have hz' := hP_inter ▸ hF.isFace.subset hz
      have hzg : ⟪z, uG G⟫ ≤ cG G := Set.mem_iInter.mp hz' G
      change 0 ≤ cG G - ⟪z, uG G⟫
      linarith
    have ha_x : a x = 0 := by change cG G - ⟪x, uG G⟫ = 0; linarith
    have hFsubG : F ⊆ G.1 := by
      rw [(hprops G).2.2.1]
      intro z hz
      have hzero := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior ha_nn hx ha_x hz
      change cG G - ⟪z, uG G⟫ = 0 at hzero
      refine ⟨hF.isFace.subset hz, fun y hyP ↦ ?_⟩
      have hy' : ⟪y, uG G⟫ ≤ cG G := Set.mem_iInter.mp (hP_inter ▸ hyP) G
      linarith
    have huG_F : uG G ∈ normalCone P F := by
      rw [mem_normalCone_iff, ← (hprops G).2.2.1]
      exact hFsubG
    have huG_eq : uG G = u :=
      (hP.existsUnique_unit_normal_of_isFacet hPint hF).unique
        ⟨(hprops G).1, huG_F⟩ ⟨hu_norm, hu_mem⟩
    rw [(hprops G).2.2.1, huG_eq, ← hF_u, ← (hprops ⟨F, hF⟩).2.2.1]
  let others : Finset ι := Finset.univ.filter (fun G : ι ↦ G.1 ≠ F)
  let vals : Finset ℝ := insert 1 (others.image (fun G ↦ cG G - ⟪x, uG G⟫))
  have hvals_ne : vals.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let r : ℝ := vals.min' hvals_ne
  have hr_pos : 0 < r := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hv'
      exact sub_pos.mpr (hstrict G (Finset.mem_filter.mp hG).2)
  refine ⟨r, hr_pos, fun w hw_norm hw_inner ↦ ?_⟩
  let U : Set E := ⋂ G : ι, {y : E | ⟪y, uG G⟫ < cG G}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun G ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hU_sub : U ⊆ P := by
    rw [hP_inter]
    exact Set.iInter_mono fun G y (hy : ⟪y, uG G⟫ < cG G) ↦ hy.le
  refine mem_interior.mpr ⟨U, hU_sub, hU_open, Set.mem_iInter.mpr fun G ↦ ?_⟩
  by_cases hGF : G.1 = F
  · have hG_eq : G = ⟨F, hF⟩ := Subtype.ext hGF
    subst hG_eq
    have hx_eq : ⟪x, uG ⟨F, hF⟩⟫ = cG ⟨F, hF⟩ := (hprops ⟨F, hF⟩).2.2.2 x hxF
    rw [Set.mem_ofPred_eq, inner_add_left, hx_eq, hF_u]
    linarith
  · have hr_le : r ≤ cG G - ⟪x, uG G⟫ :=
      Finset.min'_le vals _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hGF⟩)))
    have hwu : ⟪w, uG G⟫ ≤ ‖w‖ := by
      simpa [(hprops G).1] using real_inner_le_norm w (uG G)
    rw [Set.mem_ofPred_eq, inner_add_left]
    linarith

/-- **Pairwise disjointness of facet relative interiors**: in any interior-disjoint packing
`{t +ᵥ P | t ∈ T}` of a full-dimensional polytope `P`, the translates `t +ᵥ intrinsicInterior ℝ F`
of any facet `F` are pairwise disjoint. -/
theorem pairwise_disjoint_vadd_intrinsicInterior_facet
    {P T F : Set E} (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (interior (t₁ +ᵥ P)) (interior (t₂ +ᵥ P)))
    (hF : IsFacet P F) :
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint (t₁ +ᵥ intrinsicInterior ℝ F) (t₂ +ᵥ intrinsicInterior ℝ F) := by
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  intro t₁ ht₁ t₂ ht₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hx₁ hx₂
  obtain ⟨r₁, hr₁, hstep₁⟩ :=
    exists_pos_inward_mem_interior_facet hP hPint hF hu_norm hu_mem hx₁
  obtain ⟨r₂, hr₂, hstep₂⟩ :=
    exists_pos_inward_mem_interior_facet hP hPint hF hu_norm hu_mem hx₂
  let δ : ℝ := min r₁ r₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hr₁ hr₂)
  let w : E := (-δ) • u
  have hw_norm : ‖w‖ = δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos, hu_norm, mul_one]
  have hw_inner : ⟪w, u⟫ < 0 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    linarith
  have hm₁ : x + w ∈ interior (t₁ +ᵥ P) := by
    rw [interior_vadd_set, Set.mem_vadd_set_iff_neg_vadd_mem]
    have hlt : ‖w‖ < r₁ := by
      rw [hw_norm]
      have : min r₁ r₂ ≤ r₁ := min_le_left _ _
      dsimp [δ]; linarith
    have hmem := hstep₁ w hlt hw_inner
    convert hmem using 1
    simp only [vadd_eq_add]; abel
  have hm₂ : x + w ∈ interior (t₂ +ᵥ P) := by
    rw [interior_vadd_set, Set.mem_vadd_set_iff_neg_vadd_mem]
    have hlt : ‖w‖ < r₂ := by
      rw [hw_norm]
      have : min r₁ r₂ ≤ r₂ := min_le_right _ _
      dsimp [δ]; linarith
    have hmem := hstep₂ w hlt hw_inner
    convert hmem using 1
    simp only [vadd_eq_add]; abel
  exact Set.disjoint_left.mp (hdisj t₁ ht₁ t₂ ht₂ hne) hm₁ hm₂

/-- **Opposite-facet matching under frequent positive ray hits**: for a countable interior-disjoint
packing `{t +ᵥ P | t ∈ T}` of a full-dimensional polytope `P`, if `x ∈ t +ᵥ intrinsicInterior ℝ F`
(for a facet `F` with outward unit normal `u`) and `x + ε • u ∈ ⋃ s ∈ T, s +ᵥ P` for arbitrarily
small `ε > 0`, then `x ∈ s +ᵥ supportFaceSet P (-u)` for some `s ∈ T` with `s ≠ t`. -/
theorem exists_mem_vadd_supportFaceSet_neg_of_frequently
    {P T F : Set E} (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hTc : T.Countable)
    (hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (interior (t₁ +ᵥ P)) (interior (t₂ +ᵥ P)))
    (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ normalCone P F)
    {t x : E} (ht : t ∈ T) (hx : x ∈ t +ᵥ intrinsicInterior ℝ F)
    (hfreq : ∃ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • u ∈ ⋃ s ∈ T, s +ᵥ P) :
    ∃ s ∈ T, s ≠ t ∧ x ∈ s +ᵥ Convex.supportFaceSet P (-u) := by
  have hstep_seq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / (n + 1 : ℝ) ∧
      ∃ s ∈ T, x + ε • u ∈ s +ᵥ P := by
    intro n
    have hnhds : Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    obtain ⟨ε, hεcov, hε0, hε1⟩ := (hfreq.and_eventually hnhds).exists
    obtain ⟨s, hsT, hxs⟩ := Set.mem_iUnion₂.mp hεcov
    exact ⟨ε, hε0, hε1, s, hsT, hxs⟩
  choose ε hε_pos hε_lt s hsT hxs using hstep_seq
  let S : Set E := {r ∈ T | ((r +ᵥ P) ∩ Metric.closedBall x 1).Nonempty}
  have hSfin : S.Finite :=
    finite_inter_bounded_of_disjoint_interior hP.isCompact hPint hTc hdisj
      Metric.isBounded_closedBall
  have hsS (n : ℕ) : s n ∈ S := by
    refine ⟨hsT n, x + ε n • u, hxs n, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε_pos n).le, hu_norm, mul_one]
    have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (hε_lt n).le.trans h1
  let _ : Finite S := hSfin.to_subtype
  obtain ⟨⟨s₀, hs₀S⟩, hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨s n, hsS n⟩ : S))
  have hinf_set : ((fun n : ℕ ↦ (⟨s n, hsS n⟩ : S)) ⁻¹' {⟨s₀, hs₀S⟩}).Infinite :=
    Set.infinite_coe_iff.mp hinf
  have hs₀T : s₀ ∈ T := hs₀S.1
  have hne : s₀ ≠ t := by
    obtain ⟨n, hn⟩ := hinf_set.nonempty
    have hsn : s n = s₀ := congrArg Subtype.val hn
    intro heq
    have hmem : x + ε n • u ∈ t +ᵥ P := by
      have h := hxs n
      rwa [hsn, heq] at h
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hmem
    have hxtF : (-t) +ᵥ x ∈ F := intrinsicInterior_subset (Set.mem_vadd_set_iff_neg_vadd_mem.mp hx)
    have hle := (hu_mem hxtF).2 ((-t) + (x + ε n • u)) hmem
    have hrew : (-t) + (x + ε n • u) = ((-t) +ᵥ x) + ε n • u := by simp only [vadd_eq_add]; abel
    rw [hrew, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one] at hle
    linarith [hε_pos n]
  have hxs₀ : x ∈ s₀ +ᵥ P := by
    have hcl : IsClosed (s₀ +ᵥ P) := (hP.isCompact.vadd s₀).isClosed
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hfin_lt : {n : ℕ | n < N}.Finite := Set.finite_lt_nat N
    have hne_diff :
        ((fun n : ℕ ↦ (⟨s n, hsS n⟩ : S)) ⁻¹' {⟨s₀, hs₀S⟩} \ {n : ℕ | n < N}).Nonempty :=
      (hinf_set.sdiff hfin_lt).nonempty
    obtain ⟨n, hn_eq, hn_ge⟩ := hne_diff
    have hsn : s n = s₀ := congrArg Subtype.val hn_eq
    have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hn_ge)
    refine ⟨x + ε n • u, hsn ▸ hxs n, ?_⟩
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε_pos n).le, hu_norm, mul_one]
    have hinv : 1 / (n + 1 : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      nlinarith
    exact (hε_lt n).trans hinv
  refine ⟨s₀, hs₀T, hne, ?_⟩
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_supportFaceSet_iff]
  have hxs₀P : (-s₀) +ᵥ x ∈ P := Set.mem_vadd_set_iff_neg_vadd_mem.mp hxs₀
  refine ⟨hxs₀P, fun y₀ hy₀P ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rw [inner_neg_right, inner_neg_right, neg_lt_neg_iff] at hnot
  have hcl_int : closure (interior P) = P := by
    rw [hP.convex.closure_interior_eq_closure_of_nonempty_interior hPint,
      hP.isCompact.isClosed.closure_eq]
  have hopen_lt : IsOpen {z : E | ⟪z, u⟫ < ⟪(-s₀) +ᵥ x, u⟫} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  obtain ⟨y, hy_int, hy_lt⟩ : ∃ y ∈ interior P, ⟪y, u⟫ < ⟪(-s₀) +ᵥ x, u⟫ := by
    have hmem_cl : y₀ ∈ closure (interior P) := hcl_int.symm ▸ hy₀P
    obtain ⟨y, hy_open, hy_i⟩ := mem_closure_iff.mp hmem_cl _ hopen_lt hnot
    exact ⟨y, hy_i, hy_open⟩
  let w : E := (s₀ + y) - x
  have hw_inner : ⟪w, u⟫ < 0 := by
    have hw_eq : w = y - ((-s₀) +ᵥ x) := by dsimp [w]; abel
    rw [hw_eq, inner_sub_left]
    linarith
  have hxt_int : (-t) +ᵥ x ∈ intrinsicInterior ℝ F := Set.mem_vadd_set_iff_neg_vadd_mem.mp hx
  obtain ⟨r, hr_pos, hstep⟩ :=
    exists_pos_inward_mem_interior_facet hP hPint hF hu_norm hu_mem hxt_int
  let lam : ℝ := min (1 / 2) (r / (2 * (‖w‖ + 1)))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  have hlam_le : lam ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hlamw_norm : ‖lam • w‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have h1 : lam ≤ r / (2 * (‖w‖ + 1)) := min_le_right _ _
    calc lam * ‖w‖ ≤ (r / (2 * (‖w‖ + 1))) * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
      _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖w‖ + 1))]
          nlinarith [norm_nonneg w]
  have hlamw_inner : ⟪lam • w, u⟫ < 0 := by
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg hlam_pos hw_inner
  have hmem_t : x + lam • w ∈ interior (t +ᵥ P) := by
    rw [interior_vadd_set, Set.mem_vadd_set_iff_neg_vadd_mem]
    have hmem := hstep (lam • w) hlamw_norm hlamw_inner
    convert hmem using 1
    simp only [vadd_eq_add]; abel
  have hmem_s : x + lam • w ∈ interior (s₀ +ᵥ P) := by
    have hxw_int : x + w ∈ interior (s₀ +ᵥ P) := by
      rw [interior_vadd_set]
      exact ⟨y, hy_int, by dsimp [w]; abel⟩
    have hcomb : (1 - lam) • x + lam • (x + w) = x + lam • w := by module
    rw [← hcomb]
    exact combo_mem_interior_of_mem_of_mem_interior (hP.convex.vadd s₀) hxs₀ hxw_int hlam_pos
      hlam_le
  exact Set.disjoint_left.mp (hdisj t ht s₀ hs₀T hne.symm) hmem_t hmem_s

/-- Specialization of opposite-facet matching to a full translational tiling: every point in
`t +ᵥ intrinsicInterior ℝ F` belongs to `s +ᵥ supportFaceSet P (-u)` for some `s ∈ T`, `s ≠ t`. -/
theorem exists_mem_vadd_supportFaceSet_neg_of_mem_vadd_ri
    {P T F : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ normalCone P F)
    {t x : E} (ht : t ∈ T) (hx : x ∈ t +ᵥ intrinsicInterior ℝ F) :
    ∃ s ∈ T, s ≠ t ∧ x ∈ s +ᵥ Convex.supportFaceSet P (-u) :=
  exists_mem_vadd_supportFaceSet_neg_of_frequently hP h.nonempty_interior h.countable
    h.disjoint_interior hF hu_norm hu_mem ht hx
    (Filter.Frequently.of_forall fun _ ↦ h.iUnion_vadd_eq_univ ▸ Set.mem_univ _)

end FacetGeometry

/-! ### 2. Hausdorff Measure of Facet Relative Interiors and Supporting Faces -/

section FacetHausdorffMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The intrinsic interior of any subset in a finite-dimensional real inner product space is Borel
measurable. -/
theorem measurableSet_intrinsicInterior (S : Set E) : MeasurableSet (intrinsicInterior ℝ S) := by
  have hcl : IsClosed (affineSpan ℝ S : Set E) := (affineSpan ℝ S).isClosed_of_finiteDimensional
  have hemb := hcl.isClosedEmbedding_subtypeVal.measurableEmbedding
  exact hemb.measurableSet_image.mpr isOpen_interior.measurableSet

/-- Every supporting face in a unit direction of a compact set has finite `(d - 1)`-dimensional
Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_supportFaceSet_lt_top {P : Set E} (hP : IsCompact P)
    {u : E} (hu : ‖u‖ = 1) :
    μHE[Module.finrank ℝ E - 1] (Convex.supportFaceSet P u) < ∞ := by
  by_cases hne : (Convex.supportFaceSet P u).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let c : ℝ := ⟪x₀, u⟫
    have hsub : Convex.supportFaceSet P u ⊆ {x : E | ⟪x, u⟫ = c} := fun x hx ↦
      le_antisymm (hx₀.2 x hx.1) (hx.2 x₀ hx₀.1)
    have hcpt : IsCompact (Convex.supportFaceSet P u) := isCompact_supportFaceSet hP u
    let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ c • u + (w : E)
    have hφ_iso : Isometry φ := TauCeti.isometry_smul_add_coe c
    have hres := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu c
    have h1 : (μHE[Module.finrank ℝ E - 1].restrict {x : E | ⟪x, u⟫ = c})
        (Convex.supportFaceSet P u) = μHE[Module.finrank ℝ E - 1] (Convex.supportFaceSet P u) := by
      rw [Measure.restrict_apply hcpt.isClosed.measurableSet, Set.inter_eq_left.mpr hsub]
    rw [← h1, hres, Measure.map_apply hφ_iso.continuous.measurable hcpt.isClosed.measurableSet]
    exact (hφ_iso.isClosedEmbedding.isCompact_preimage hcpt).measure_lt_top
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact ENNReal.zero_lt_top

/-- The intrinsic interior of a facet of a full-dimensional convex polytope has the same
`(d - 1)`-dimensional Euclidean Hausdorff measure as the facet itself. -/
theorem euclideanHausdorffMeasure_intrinsicInterior_facet_eq {P F : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hF : IsFacet P F) :
    μHE[Module.finrank ℝ E - 1] (intrinsicInterior ℝ F) = μHE[Module.finrank ℝ E - 1] F := by
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  obtain ⟨y₀, hy₀F⟩ := hF.nonempty
  let c : ℝ := ⟪y₀, u⟫
  have hinner : ∀ x ∈ F, ⟪x, u⟫ = c := fun x hxF ↦
    le_antisymm ((hu_mem hy₀F).2 x (hF.isFace.subset hxF))
      ((hu_mem hxF).2 y₀ (hF.isFace.subset hy₀F))
  have hF_cpt : IsCompact F := hF.isFace.isCompact hP.isCompact
  have hF_conv : Convex ℝ F := hF.isFace.convex hP.convex
  let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ c • u + (w : E)
  have hφ_iso : Isometry φ := TauCeti.isometry_smul_add_coe c
  let ψ : (ℝ ∙ u)ᗮ →ᵃⁱ[ℝ] E :=
    (AffineIsometryEquiv.constVAdd ℝ E (c • u)).toAffineIsometry.comp
      (ℝ ∙ u)ᗮ.subtypeₗᵢ.toAffineIsometry
  have hψ_eq : ⇑ψ = φ := funext fun w ↦ by simp [ψ, φ, vadd_eq_add]
  let F₀ : Set (ℝ ∙ u)ᗮ := φ ⁻¹' F
  have hF₀_conv : Convex ℝ F₀ := by
    have h1 : F₀ = ψ ⁻¹' F := by rw [hψ_eq]
    rw [h1]
    exact hF_conv.affine_preimage ψ.toAffineMap
  have himg : φ '' F₀ = F := by
    ext x
    refine ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ?_⟩
    have hx_orth : x - c • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hinner x hx]
      ring
    exact ⟨⟨x - c • u, hx_orth⟩, by simpa [F₀, φ] using hx, by simp [φ]⟩
  have hdim_F : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ E - 1 := by
    have hfac := hF.finrank_vectorSpan
    have htop : affineSpan ℝ P = ⊤ := hP.convex.interior_nonempty_iff_affineSpan_eq_top.mp hPint
    have hdir : vectorSpan ℝ P = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
      rw [hdir, finrank_top]
    omega
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
  have hF₀_ne : F₀.Nonempty := by
    have hy_orth : y₀ - c • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
      ring
    exact ⟨⟨y₀ - c • u, hy_orth⟩, by simpa [F₀, φ] using hy₀F⟩
  have hmap_span : (vectorSpan ℝ F₀).map (ℝ ∙ u)ᗮ.subtype = vectorSpan ℝ F := by
    have himgψ : ψ.toAffineMap '' F₀ = F := by rwa [← hψ_eq] at himg
    rw [← direction_affineSpan, ← direction_affineSpan, ← himgψ, ← AffineSubspace.map_span,
      AffineSubspace.map_direction]
    rfl
  have hfin_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne] at h1
    omega
  have hfin_F₀ : Module.finrank ℝ (vectorSpan ℝ F₀) = Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    rw [← Submodule.finrank_map_subtype_eq (ℝ ∙ u)ᗮ (vectorSpan ℝ F₀), hmap_span, hdim_F,
      hfin_orth]
  have haff_top : affineSpan ℝ F₀ = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (hF₀_ne.mono (subset_affineSpan ℝ F₀))).mp
        (by rw [direction_affineSpan]; exact Submodule.eq_top_of_finrank_eq hfin_F₀)
  have hri_F₀ : intrinsicInterior ℝ F₀ = interior F₀ := by
    ext w
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
    simp [haff_top]
  have hri_F : intrinsicInterior ℝ F = φ '' interior F₀ := by
    have himgψ : ψ '' F₀ = F := by rwa [hψ_eq]
    rw [← himgψ, AffineIsometry.intrinsicInterior_image, hri_F₀, hψ_eq]
  have hres := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu_norm c
  have hmeas_F : μHE[Module.finrank ℝ E - 1] F = volume F₀ := by
    have h1 : (μHE[Module.finrank ℝ E - 1].restrict {x : E | ⟪x, u⟫ = c}) F =
        μHE[Module.finrank ℝ E - 1] F := by
      rw [Measure.restrict_apply hF_cpt.isClosed.measurableSet,
        Set.inter_eq_left.mpr (fun x hx ↦ hinner x hx)]
    rw [← h1, hres, Measure.map_apply hφ_iso.continuous.measurable hF_cpt.isClosed.measurableSet]
  have hmeas_ri : μHE[Module.finrank ℝ E - 1] (intrinsicInterior ℝ F) = volume (interior F₀) := by
    have hsub_ri : intrinsicInterior ℝ F ⊆ {x : E | ⟪x, u⟫ = c} :=
      intrinsicInterior_subset.trans hinner
    have h1 : (μHE[Module.finrank ℝ E - 1].restrict {x : E | ⟪x, u⟫ = c})
        (intrinsicInterior ℝ F) = μHE[Module.finrank ℝ E - 1] (intrinsicInterior ℝ F) := by
      rw [Measure.restrict_apply (measurableSet_intrinsicInterior F),
        Set.inter_eq_left.mpr hsub_ri]
    rw [← h1, hres, Measure.map_apply hφ_iso.continuous.measurable
      (measurableSet_intrinsicInterior F), hri_F, Set.preimage_image_eq _ hφ_iso.injective]
  rw [hmeas_ri, hmeas_F, measure_interior_of_null_frontier (hF₀_conv.addHaar_frontier volume)]

end FacetHausdorffMeasure

/-! ### 3. Opposite Facet Areas and Central Symmetry -/

section CentralSymmetryProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma euclideanHausdorffMeasure_facet_le_opposite
    [MeasurableSpace E] [BorelSpace E]
    {P T F : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ normalCone P F) :
    (μHE[Module.finrank ℝ E - 1]).real F ≤
      (μHE[Module.finrank ℝ E - 1]).real (Convex.supportFaceSet P (-u)) := by
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨D, hD_pos, hD⟩ := h.isCompact.isBounded.exists_pos_norm_le
  have hPD : P ⊆ Metric.closedBall (0 : E) D := fun p hp ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hD p hp
  have hF_fin : μHE[d - 1] F ≠ ∞ :=
    (PaperLib.Convex.euclideanHausdorffMeasure_facet_lt_top hP h.nonempty_interior hF).ne
  have hF'_fin : μHE[d - 1] (Convex.supportFaceSet P (-u)) ≠ ∞ :=
    (euclideanHausdorffMeasure_supportFaceSet_lt_top h.isCompact (by simp [hu_norm])).ne
  have hratio_le : ∀ R : ℝ, D < R →
      (μHE[d - 1]).real F ≤
        (((tileBall T (R + 2 * D)).ncard : ℝ) / ((tileBall T R).ncard : ℝ)) *
          (μHE[d - 1]).real (Convex.supportFaceSet P (-u)) := by
    intro R hDR
    have hfinR : (tileBall T R).Finite := h.tileBall_finite R
    have hfinR' : (tileBall T (R + 2 * D)).Finite := h.tileBall_finite (R + 2 * D)
    have hcov : (⋃ t ∈ hfinR.toFinset, t +ᵥ intrinsicInterior ℝ F) ⊆
        ⋃ s ∈ hfinR'.toFinset, s +ᵥ Convex.supportFaceSet P (-u) := by
      intro x hx
      obtain ⟨t, htfin, hxt⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨htT, htR⟩ := hfinR.mem_toFinset.mp htfin
      obtain ⟨s, hsT, _, hxs⟩ :=
        exists_mem_vadd_supportFaceSet_neg_of_mem_vadd_ri h hP hF hu_norm hu_mem htT hxt
      have hsR' : ‖s‖ ≤ R + 2 * D := by
        obtain ⟨p, hpF, hpt⟩ := hxt
        obtain ⟨q, hqF', hqs⟩ := hxs
        have hpD : ‖p‖ ≤ D := hD p (hF.isFace.subset (intrinsicInterior_subset hpF))
        have hqD : ‖q‖ ≤ D := hD q hqF'.1
        have hs_eq : s = t + p - q := by
          simp only [vadd_eq_add] at hpt hqs
          rw [← hqs] at hpt
          exact eq_sub_of_add_eq hpt.symm
        rw [hs_eq]
        calc ‖t + p - q‖ ≤ ‖t + p‖ + ‖q‖ := norm_sub_le _ _
          _ ≤ (‖t‖ + ‖p‖) + ‖q‖ := add_le_add (norm_add_le t p) le_rfl
          _ ≤ (R + D) + D := add_le_add (add_le_add htR hpD) hqD
          _ = R + 2 * D := by ring
      exact Set.mem_iUnion₂.mpr ⟨s, hfinR'.mem_toFinset.mpr ⟨hsT, hsR'⟩, hxs⟩
    have hdisj_ri : (hfinR.toFinset : Set E).PairwiseDisjoint
        (fun t ↦ t +ᵥ intrinsicInterior ℝ F) := fun t₁ ht₁ t₂ ht₂ hne ↦
      pairwise_disjoint_vadd_intrinsicInterior_facet hP h.nonempty_interior h.disjoint_interior hF
        t₁ (hfinR.mem_toFinset.mp ht₁).1 t₂ (hfinR.mem_toFinset.mp ht₂).1 hne
    have hmeas_ri (t : E) : MeasurableSet (t +ᵥ intrinsicInterior ℝ F) :=
      (Homeomorph.addLeft t).measurableEmbedding.measurableSet_image.mpr
        (measurableSet_intrinsicInterior F)
    have hlhs : μHE[d - 1] (⋃ t ∈ hfinR.toFinset, t +ᵥ intrinsicInterior ℝ F) =
        ((tileBall T R).ncard : ℝ≥0∞) * μHE[d - 1] F := by
      rw [measure_biUnion_finset hdisj_ri (fun t _ ↦ hmeas_ri t)]
      have hterm (t : E) : μHE[d - 1] (t +ᵥ intrinsicInterior ℝ F) = μHE[d - 1] F := by
        rw [measure_vadd, euclideanHausdorffMeasure_intrinsicInterior_facet_eq hP
          h.nonempty_interior hF]
      simp_rw [hterm]
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfinR]
    have hrhs : μHE[d - 1] (⋃ s ∈ hfinR'.toFinset, s +ᵥ Convex.supportFaceSet P (-u)) ≤
        ((tileBall T (R + 2 * D)).ncard : ℝ≥0∞) * μHE[d - 1] (Convex.supportFaceSet P (-u)) := by
      refine (measure_biUnion_finset_le hfinR'.toFinset _).trans_eq ?_
      have hterm (s : E) : μHE[d - 1] (s +ᵥ Convex.supportFaceSet P (-u)) =
          μHE[d - 1] (Convex.supportFaceSet P (-u)) := measure_vadd _ _ _
      simp_rw [hterm]
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfinR']
    have henn : ((tileBall T R).ncard : ℝ≥0∞) * μHE[d - 1] F ≤
        ((tileBall T (R + 2 * D)).ncard : ℝ≥0∞) * μHE[d - 1] (Convex.supportFaceSet P (-u)) := by
      rw [← hlhs]
      exact (measure_mono hcov).trans hrhs
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF'_fin) henn
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      at hreal
    have hpos : (0 : ℝ) < ((tileBall T R).ncard : ℝ) :=
      Nat.cast_pos.mpr (h.tileBall_ncard_pos hPD hDR)
    change ((tileBall T R).ncard : ℝ) * (μHE[d - 1]).real F ≤
      ((tileBall T (R + 2 * D)).ncard : ℝ) * (μHE[d - 1]).real (Convex.supportFaceSet P (-u))
      at hreal
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
    exact hreal
  have htend : Tendsto
      (fun R : ℝ ↦ (((tileBall T (R + 2 * D)).ncard : ℝ) / ((tileBall T R).ncard : ℝ)) *
        (μHE[d - 1]).real (Convex.supportFaceSet P (-u)))
      atTop (𝓝 ((μHE[d - 1]).real (Convex.supportFaceSet P (-u)))) := by
    simpa using (h.tendsto_tileBall_ncard_div (by positivity : (0 : ℝ) ≤ 2 * D)).mul_const
      ((μHE[d - 1]).real (Convex.supportFaceSet P (-u)))
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨D + 1, fun R hR ↦ hratio_le R (by linarith)⟩)

/-- **Central symmetry of convex translational tiles** (McMullen 1980, Theorem 1): every convex
compact body with nonempty interior that tiles a finite-dimensional real inner product space by a
countable family of translates is centrally symmetric. -/
theorem IsTranslationalTilingData.isCentrallySymmetric {P T : Set E}
    (h : IsTranslationalTilingData P T) : PaperLib.Convex.IsCentrallySymmetric P := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hP : IsPolytope P := h.isPolytope
  by_cases hdim1 : Module.finrank ℝ E ≤ 1
  · have haff : affineDim P ≤ 1 := by
      rw [affineDim_def]
      exact (Submodule.finrank_le _).trans hdim1
    exact PaperLib.Convex.isCentrallySymmetric_of_affineDim_le_one h.convex h.isCompact h.nonempty
      haff
  have hdim_pos : 1 ≤ Module.finrank ℝ E := by omega
  refine PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq hP
    h.nonempty_interior fun F hF u hu_norm hu_mem ↦ ?_
  have hle₁ := euclideanHausdorffMeasure_facet_le_opposite h hP hF hu_norm hu_mem
  have hF_pos : 0 < (μHE[Module.finrank ℝ E - 1]).real F :=
    ENNReal.toReal_pos
      (PaperLib.Convex.euclideanHausdorffMeasure_facet_pos hP h.nonempty_interior hF).ne'
      (PaperLib.Convex.euclideanHausdorffMeasure_facet_lt_top hP h.nonempty_interior hF).ne
  have hF'_pos : 0 < μHE[Module.finrank ℝ E - 1] (Convex.supportFaceSet P (-u)) :=
    (ENNReal.toReal_pos_iff.mp (hF_pos.trans_le hle₁)).1
  have hnorm_neg : ‖-u‖ = 1 := by rw [norm_neg, hu_norm]
  have hF'_fac : IsFacet P (Convex.supportFaceSet P (-u)) :=
    PaperLib.Convex.isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos hdim_pos hP
      h.nonempty_interior hnorm_neg hF'_pos
  have hle₂ := euclideanHausdorffMeasure_facet_le_opposite h hP hF'_fac hnorm_neg
    (by rw [mem_normalCone_iff])
  rw [neg_neg, ← (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet h.nonempty_interior hF hu_norm
    hu_mem).1] at hle₂
  exact le_antisymm hle₂ hle₁

end CentralSymmetryProof

end PaperLib.Geometry.Convex.Parallelohedron
