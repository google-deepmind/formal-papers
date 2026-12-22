/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Parallelohedron.GluedComplex

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions

/-!
# Spherical Links, Inductive Local Homeomorphism, and Global Bijectivity of `devMap`

This module completes the inductive covering argument for the developing map
`devMap P : GluedComplex P → E` of a centered parallelohedron `P ⊆ E` in a finite-dimensional real
inner product space `E`:

1. **Subspace spherical links at codimension `k ≥ 3`**: around a point `p₀ = gluedMk ℓ₀ x₀`
   whose minimal face `K₀ := Convex.minimalFace P (x₀ : E)` has orthogonal complement
   `W := (vectorSpan ℝ K₀)ᗮ` of dimension `k ≥ 3`, we define the spherical link
   `sphericalLinkSet P p₀ W t₀ ⊆ GluedComplex P` at radius `t₀ = ρ₀ / 2` together with its
   radial projection `linkMap : sphericalLinkSet P p₀ W t₀ → Metric.sphere (0 : W) 1`.
   - `sphericalLinkSet` is compact, Hausdorff, nonempty, and path-connected.
   - Under the strong induction hypothesis at codimension `< k`, `linkMap` is locally a
     homeomorphism at every point of `sphericalLinkSet P p₀ W t₀`, hence a uniform local
     homeomorphism.
   - Since `Metric.sphere (0 : W) 1` is path-simply connected for `3 ≤ Module.finrank ℝ W`,
     `linkMap` is bijective, which upgrades via radial scaling and `EqvGen (FacetStep P)`
     transport to `IsLocalHomeomorphAt (devMap P) p₀ t₀`.
2. **Strong induction and global bijectivity**:
   - `isLocalHomeomorphAt_devMap`: `devMap P` is a local homeomorphism at every point of
     `GluedComplex P`.
   - `exists_isUniformLocalHomeomorph_devMap`: `devMap P` is a uniform local homeomorphism by
     lattice-translation equivariance over the compact fundamental tile `gluedMk 0 '' P`.
   - `devMap_bijective`: `devMap P : GluedComplex P → E` is a bijection onto the simply
     connected space `E`.

## Main definitions

- `PaperLib.Geometry.Convex.Parallelohedron.sphericalLinkSet`
- `PaperLib.Geometry.Convex.Parallelohedron.linkMap`

## Main results

- `PaperLib.Geometry.Convex.Parallelohedron.isCompact_sphericalLinkSet`
- `PaperLib.Geometry.Convex.Parallelohedron.continuous_linkMap`
- `PaperLib.Geometry.Convex.Parallelohedron.bijective_linkMap`
- `PaperLib.Geometry.Convex.Parallelohedron.isLocalHomeomorphAt_of_codim_ge_three`
- `PaperLib.Geometry.Convex.Parallelohedron.isLocalHomeomorphAt_devMap`
- `PaperLib.Geometry.Convex.Parallelohedron.exists_isUniformLocalHomeomorph_devMap`
- `PaperLib.Geometry.Convex.Parallelohedron.devMap_bijective`

## References

- B. A. Venkov, *On a class of Euclidean polyhedra*, Vestnik Leningrad. Univ. Ser. Mat. Fiz. Him.
  **9** (1954), 11--31.
- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121.
* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).

## Tags

parallelohedron, spherical link, developing map, local homeomorphism, covering map
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped Pointwise RealInnerProductSpace unitInterval

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

/-! ### 1. Orthogonal Projection Helpers and Spherical Link Topology -/

section LinkDefinition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spherical link of `GluedComplex P` at `p₀` in the orthogonal subspace `W` at radius
`t₀`: points of `starClosedBall P p₀ t₀` whose developing image lies on the `W`-sphere of radius
`t₀` centered at `devMap P p₀`. -/
@[expose] def sphericalLinkSet (P : Set E) (p₀ : GluedComplex P) (W : Submodule ℝ E) (t₀ : ℝ) :
    Set (GluedComplex P) :=
  {q ∈ starClosedBall P p₀ t₀ |
    ∃ w : Metric.sphere (0 : W) 1, devMap P q = devMap P p₀ + t₀ • ((w : W) : E)}

private def orthProj [FiniteDimensional ℝ E] (W : Submodule ℝ E) : E →L[ℝ] W :=
  ContinuousLinearMap.codRestrict W.starProjection W (Submodule.starProjection_apply_mem _)

private lemma orthProj_coe_apply [FiniteDimensional ℝ E] (W : Submodule ℝ E) (v : E) :
    ((orthProj W v : W) : E) = W.starProjection v :=
  rfl

private lemma orthProj_mem [FiniteDimensional ℝ E] (W : Submodule ℝ E) (w : W) :
    orthProj W (w : E) = w :=
  Subtype.ext (Submodule.starProjection_mem_subspace_eq_self w)

private lemma inner_orthProj_left [FiniteDimensional ℝ E] (W : Submodule ℝ E) (v : E) (u : W) :
    ⟪(orthProj W v : W), u⟫ = ⟪v, (u : E)⟫ := by
  change ⟪W.starProjection v, (u : E)⟫ = ⟪v, (u : E)⟫
  have h0 := Submodule.starProjection_inner_eq_zero v (u : E) u.property
  rw [inner_sub_left] at h0
  linarith

private lemma orthProj_eq_zero_iff [FiniteDimensional ℝ E] (W : Submodule ℝ E) (v : E) :
    orthProj W v = 0 ↔ v ∈ Wᗮ := by
  constructor
  · intro h0
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hi := inner_orthProj_left W v ⟨u, hu⟩
    rw [h0, inner_zero_left] at hi
    rw [real_inner_comm]
    exact hi.symm
  · intro hv
    apply Subtype.ext
    change W.starProjection v = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have h0 := Submodule.starProjection_inner_eq_zero v (W.starProjection v)
      (Submodule.starProjection_apply_mem W v)
    rw [inner_sub_left] at h0
    have hi : ⟪v, W.starProjection v⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W v).mp hv _ (Submodule.starProjection_apply_mem W v)
    linarith

private lemma sphere_coe_norm {W : Submodule ℝ E} (w : Metric.sphere (0 : W) 1) :
    ‖((w : W) : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp w.property

/-- Radial projection from `sphericalLinkSet P p₀ W t₀` to the unit sphere `Metric.sphere (0 : W) 1`
when `0 < t₀`. -/
def linkMap [FiniteDimensional ℝ E] {P : Set E} {p₀ : GluedComplex P} {W : Submodule ℝ E}
    {t₀ : ℝ} (ht₀ : 0 < t₀) (q : sphericalLinkSet P p₀ W t₀) : Metric.sphere (0 : W) 1 :=
  ⟨t₀⁻¹ • orthProj W (devMap P q.val - devMap P p₀), by
    rcases q.property.2 with ⟨w, hdev⟩
    have hsub : devMap P q.val - devMap P p₀ = t₀ • ((w : W) : E) := by
      rw [hdev, add_sub_cancel_left]
    have hproj : t₀⁻¹ • orthProj W (devMap P q.val - devMap P p₀) = (w : W) := by
      rw [hsub, map_smul, orthProj_mem, smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul]
    rw [hproj]
    exact w.property⟩

/-- Evaluation of `linkMap` when `devMap P q.1 = devMap P p₀ + t₀ • ((w : W) : E)`. -/
theorem linkMap_eq_of_devMap_eq [FiniteDimensional ℝ E] {P : Set E}
    {p₀ : GluedComplex P} {W : Submodule ℝ E} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (q : sphericalLinkSet P p₀ W t₀) {w : Metric.sphere (0 : W) 1}
    (hdev : devMap P q.val = devMap P p₀ + t₀ • ((w : W) : E)) :
    linkMap ht₀ q = w := by
  apply Subtype.ext
  have hsub : devMap P q.val - devMap P p₀ = t₀ • ((w : W) : E) := by
    rw [hdev, add_sub_cancel_left]
  change t₀⁻¹ • orthProj W (devMap P q.val - devMap P p₀) = (w : W)
  rw [hsub, map_smul, orthProj_mem, smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul]

/-- Recovering `devMap P q.1` from `linkMap ht₀ q`. -/
theorem devMap_eq_of_linkMap [FiniteDimensional ℝ E] {P : Set E}
    {p₀ : GluedComplex P} {W : Submodule ℝ E} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (q : sphericalLinkSet P p₀ W t₀) :
    devMap P q.val = devMap P p₀ + t₀ • ((linkMap ht₀ q : W) : E) := by
  rcases q.property.2 with ⟨w, hdev⟩
  rwa [linkMap_eq_of_devMap_eq ht₀ q hdev]

/-- The radial link map `linkMap ht₀` is continuous. -/
@[fun_prop] theorem continuous_linkMap [FiniteDimensional ℝ E] {P : Set E}
    {p₀ : GluedComplex P} {W : Submodule ℝ E} {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Continuous (linkMap (P := P) (p₀ := p₀) (W := W) ht₀) := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.const_smul ((orthProj W).continuous.comp
    (((continuous_devMap P).comp continuous_subtypeVal).sub continuous_const)) t₀⁻¹

/-- The spherical link `sphericalLinkSet P p₀ W t₀` is compact. -/
theorem isCompact_sphericalLinkSet [FiniteDimensional ℝ E] {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    (p₀ : GluedComplex P) (W : Submodule ℝ E) (t₀ : ℝ) :
    IsCompact (sphericalLinkSet P p₀ W t₀) := by
  have heq : sphericalLinkSet P p₀ W t₀ =
      starClosedBall P p₀ t₀ ∩
        devMap P ⁻¹' ((fun w : Metric.sphere (0 : W) 1 ↦
          devMap P p₀ + t₀ • ((w : W) : E)) '' Set.univ) := by
    ext q
    simp only [sphericalLinkSet, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨hq, w, hw⟩ ↦ ⟨hq, w, hw.symm⟩, fun ⟨hq, w, hw⟩ ↦ ⟨hq, w, hw.symm⟩⟩
  rw [heq]
  have : CompactSpace (Metric.sphere (0 : W) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : W) 1)
  have himg_cont : Continuous (fun w : Metric.sphere (0 : W) 1 ↦
      devMap P p₀ + t₀ • ((w : W) : E)) :=
    continuous_const.add
      (continuous_const.smul (continuous_subtypeVal.comp continuous_subtypeVal))
  have himg_cl : IsClosed ((fun w : Metric.sphere (0 : W) 1 ↦
      devMap P p₀ + t₀ • ((w : W) : E)) '' Set.univ) :=
    (isCompact_univ.image himg_cont).isClosed
  exact (isCompact_starClosedBall hP hneg p₀ t₀).inter_right
    (himg_cl.preimage (continuous_devMap P))

end LinkDefinition

/-! ### 2. Local Structure at Codimension `≥ 3` -/

section CodimGeThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma vectorSpan_polytope_eq_top {P : Set E} (hint : (interior P).Nonempty) :
    vectorSpan ℝ P = ⊤ := by
  obtain ⟨p, hp⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hsub : Metric.closedBall p (r / 2) ⊆ P :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans (hball.trans interior_subset)
  have hle : Module.finrank ℝ E ≤ Module.finrank ℝ (vectorSpan ℝ P) := by
    have := Convex.affineDim_mono hsub
    rwa [Convex.affineDim_closedBall_eq_finrank p (half_pos hr), Convex.affineDim_def] at this
  exact Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le (vectorSpan ℝ P)) hle)

omit [FiniteDimensional ℝ E] in
private lemma vectorSpan_vadd_eq_self (v : E) (S : Set E) :
    vectorSpan ℝ (v +ᵥ S) = vectorSpan ℝ S := by
  have hsub : ((v +ᵥ S) -ᵥ (v +ᵥ S) : Set E) = S -ᵥ S := by
    ext z
    simp only [Set.mem_vsub, Set.mem_vadd_set, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by simp⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨v + a, ⟨a, ha, rfl⟩, v + b, ⟨b, hb, rfl⟩, by simp⟩
  rw [vectorSpan_def, hsub, ← vectorSpan_def]

private lemma starTile_minimalFace_vadd_eq {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    {ℓ₀ ℓ : DiscreteLattice P} {x₀ : P} (hℓ : ℓ ∈ starSet P (gluedMk ℓ₀ x₀)) :
    let xℓ : E := devMap P (gluedMk ℓ₀ x₀) - (ℓ.val : E)
    xℓ ∈ P ∧
      (ℓ.val : E) +ᵥ Convex.minimalFace P xℓ =
        (ℓ₀.val : E) +ᵥ Convex.minimalFace P (x₀ : E) ∧
      vectorSpan ℝ (Convex.minimalFace P xℓ) =
        vectorSpan ℝ (Convex.minimalFace P (x₀ : E)) := by
  rcases hℓ with ⟨x, hxp⟩
  have hx_eq : devMap P (gluedMk ℓ₀ x₀) - (ℓ.val : E) = (x : E) := by
    rw [← hxp, devMap_gluedMk, add_sub_cancel_left]
  have hvadd : (ℓ.val : E) +ᵥ Convex.minimalFace P (x : E) =
      (ℓ₀.val : E) +ᵥ Convex.minimalFace P (x₀ : E) :=
    eqvGen_facetStep_minimalFace_eq hP hneg
      ((gluedMk_eq_iff_eqvGen (a := (ℓ, x)) (b := (ℓ₀, x₀))).mp hxp)
  have hspan : vectorSpan ℝ (Convex.minimalFace P (x : E)) =
      vectorSpan ℝ (Convex.minimalFace P (x₀ : E)) := by
    have h1 := congrArg (vectorSpan ℝ) hvadd
    simpa [vectorSpan_vadd_eq_self] using h1
  refine ⟨hx_eq ▸ x.property, hx_eq ▸ hvadd, hx_eq ▸ hspan⟩

private lemma facetNormal_mem_orthogonal_minimalFace {P F : Set E}
    (hP : Convex.IsParallelohedron P) (hF : Convex.IsFacet P F)
    {K : Set E} (hKF : K ⊆ F) :
    facetNormal P F ∈ (vectorSpan ℝ K)ᗮ := by
  have hu := (facetNormal_spec hP.isPolytope hP.nonempty_interior hF).2.1
  have hsub := Convex.normalCone_subset_orthogonal_vectorSpan P F hu
  exact Submodule.orthogonal_le (vectorSpan_mono ℝ hKF) hsub

private lemma localHomeomorphAt_linkMap_of_ih {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    {ℓ₀ : DiscreteLattice P} {x₀ : P}
    (ρ₀ : ℝ) (hρ₀_pos : 0 < ρ₀)
    (hρ₀ : ∀ ℓ ∈ starSet P (gluedMk ℓ₀ x₀),
      let p₀ := gluedMk ℓ₀ x₀
      let xℓ : E := devMap P p₀ - (ℓ.val : E)
      let Kℓ : Set E := Convex.minimalFace P xℓ
      (∀ z : P, dist ((ℓ.val : E) + (z : E)) (devMap P p₀) < ρ₀ →
        (∀ F : Set E, Convex.IsFacet P F → (z : E) ∈ F → Kℓ ⊆ F) ∧
        (∀ (ℓ' : DiscreteLattice P) (z' : P),
          gluedMk ℓ' z' = gluedMk ℓ z → ℓ' ∈ starSet P p₀)) ∧
      (∀ z : E, dist ((ℓ.val : E) + z) (devMap P p₀) < ρ₀ →
        (z ∈ P ↔ ∀ F : Set E, Convex.IsFacet P F → Kℓ ⊆ F →
          ⟪z - xℓ, facetNormal P F⟫ ≤ 0)))
    (hIH : ∀ (ℓ : DiscreteLattice P) (x : P),
      Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x₀ : E))) <
          Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x : E))) →
        ∃ ε : ℝ, IsLocalHomeomorphAt (devMap P) (gluedMk ℓ x) ε)
    (q : sphericalLinkSet P (gluedMk ℓ₀ x₀)
      (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ (ρ₀ / 2)) :
    ∃ ε : ℝ, IsLocalHomeomorphAt
      (linkMap (P := P) (p₀ := gluedMk ℓ₀ x₀)
        (W := (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ)
        (t₀ := ρ₀ / 2) (half_pos hρ₀_pos)) q ε := by
  let p₀ := gluedMk ℓ₀ x₀
  let K₀ := Convex.minimalFace P (x₀ : E)
  let W := (vectorSpan ℝ K₀)ᗮ
  let t₀ : ℝ := ρ₀ / 2
  have ht₀ : 0 < t₀ := half_pos hρ₀_pos
  have ht₀_lt : t₀ < ρ₀ := half_lt_self hρ₀_pos
  let w : Metric.sphere (0 : W) 1 := linkMap ht₀ q
  have hdev_q : devMap P q.val = devMap P p₀ + t₀ • ((w : W) : E) :=
    devMap_eq_of_linkMap ht₀ q
  rcases q.property.1 with ⟨ℓ, hℓ, z, hqz, _⟩
  have htile := starTile_minimalFace_vadd_eq hP hneg hℓ
  let xℓ : E := devMap P p₀ - (ℓ.val : E)
  let Kℓ : Set E := Convex.minimalFace P xℓ
  have hxℓP : xℓ ∈ P := htile.1
  have hspan_eq : vectorSpan ℝ Kℓ = vectorSpan ℝ K₀ := htile.2.2
  have hz_eq : (z : E) = xℓ + t₀ • ((w : W) : E) := by
    have h1 : (ℓ.val : E) + (z : E) = devMap P p₀ + t₀ • ((w : W) : E) := by
      simpa [← hqz, devMap_gluedMk] using hdev_q
    rw [eq_sub_of_add_eq' h1]
    dsimp [xℓ]; abel
  have hnorm_w : ‖((w : W) : E)‖ = 1 := sphere_coe_norm w
  have hz_dist : dist ((ℓ.val : E) + (z : E)) (devMap P p₀) < ρ₀ := by
    rw [← devMap_gluedMk, hqz, hdev_q, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₀.le, hnorm_w, mul_one]
    exact ht₀_lt
  let z' : E := xℓ + ((3 / 2 : ℝ) * t₀) • ((w : W) : E)
  have hz'_dist : dist ((ℓ.val : E) + z') (devMap P p₀) < ρ₀ := by
    have hsub : (ℓ.val : E) + z' - devMap P p₀ = ((3 / 2 : ℝ) * t₀) • ((w : W) : E) := by
      dsimp [z', xℓ]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_w, mul_one]
    dsimp [t₀]; linarith
  have hz'_P : z' ∈ P := by
    rw [(hρ₀ ℓ hℓ).2 z' hz'_dist]
    intro F hF hKF
    have hz_cone := ((hρ₀ ℓ hℓ).2 (z : E) hz_dist).1 z.property F hF hKF
    rw [hz_eq, add_sub_cancel_left, real_inner_smul_left] at hz_cone
    have hw_le : ⟪((w : W) : E), facetNormal P F⟫ ≤ 0 :=
      (mul_nonpos_iff.mp hz_cone).elim (fun h ↦ h.2) (fun h ↦ by linarith)
    have hz'_sub : z' - xℓ = ((3 / 2 : ℝ) * t₀) • ((w : W) : E) := add_sub_cancel_left _ _
    rw [hz'_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ (3 / 2 : ℝ) * t₀) hw_le
  have hz_combo : (1 - (2 / 3 : ℝ)) • xℓ + (2 / 3 : ℝ) • z' = (z : E) := by
    simp only [z', hz_eq]
    module
  have hH_face : Convex.IsFace P (Convex.minimalFace P (z : E)) :=
    Convex.isFace_minimalFace hP.isPolytope z.property
  have hxℓ_H : xℓ ∈ Convex.minimalFace P (z : E) :=
    hH_face.mem_left_of_open_combo hxℓP hz'_P (t := (2 / 3 : ℝ)) (by constructor <;> norm_num)
      (hz_combo.symm ▸ Convex.mem_minimalFace P (z : E))
  have hKℓ_sub : Kℓ ⊆ Convex.minimalFace P (z : E) :=
    Convex.minimalFace_subset hH_face hxℓ_H
  have hspan_le : vectorSpan ℝ Kℓ ≤ vectorSpan ℝ (Convex.minimalFace P (z : E)) :=
    vectorSpan_mono ℝ hKℓ_sub
  have hw_mem_H : t₀ • ((w : W) : E) ∈ vectorSpan ℝ (Convex.minimalFace P (z : E)) := by
    have := vsub_mem_vectorSpan ℝ (Convex.mem_minimalFace P (z : E)) hxℓ_H
    simpa [hz_eq] using this
  have hw_not_Kℓ : t₀ • ((w : W) : E) ∉ vectorSpan ℝ Kℓ := by
    intro hmem
    have hW : t₀ • ((w : W) : E) ∈ (vectorSpan ℝ Kℓ)ᗮ := by
      rw [hspan_eq]
      exact (vectorSpan ℝ K₀)ᗮ.smul_mem t₀ w.val.property
    have h0 : t₀ • ((w : W) : E) = 0 := by
      have hi : ⟪t₀ • ((w : W) : E), t₀ • ((w : W) : E)⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hW _ hmem
      exact inner_self_eq_zero.mp hi
    have hnorm0 : ‖t₀ • ((w : W) : E)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg ht₀.le, hnorm_w, mul_one] at hnorm0
    linarith
  have hspan_lt : vectorSpan ℝ K₀ < vectorSpan ℝ (Convex.minimalFace P (z : E)) := by
    rw [← hspan_eq]
    exact lt_of_le_of_ne hspan_le fun heq ↦ hw_not_Kℓ (heq ▸ hw_mem_H)
  have hrank_lt : Module.finrank ℝ (vectorSpan ℝ K₀) <
      Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (z : E))) :=
    Submodule.finrank_lt_finrank_of_lt hspan_lt
  rcases hIH ℓ z hrank_lt with ⟨ε, hε_pos, U, g, hU_open, hqU, _, hg_cont, hfg, hgf⟩
  rw [hqz] at hqU hg_cont hfg hgf
  have hopen_star : IsOpen (starOpenBall P p₀ ρ₀) :=
    isOpen_starOpenBall fun ℓ₁ hℓ₁ z₁ hdist₁ ℓ₂ z₂ heq ↦ ((hρ₀ ℓ₁ hℓ₁).1 z₁ hdist₁).2 ℓ₂ z₂ heq
  let U' : Set (GluedComplex P) := U ∩ starOpenBall P p₀ ρ₀
  have hU'_open : IsOpen U' := hU_open.inter hopen_star
  have hq_star : q.val ∈ starOpenBall P p₀ ρ₀ :=
    ⟨ℓ, hℓ, z, hqz, by rwa [← hqz, devMap_gluedMk]⟩
  have hqU' : q.val ∈ U' := ⟨hqU, hq_star⟩
  have hg_nhds : ContinuousAt g (devMap P q.val) :=
    (hg_cont (devMap P q.val) (Metric.mem_ball_self hε_pos)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))
  have hgf_q : g (devMap P q.val) = q.val := (hfg q.val hqU).2
  have hev : ∀ᶠ y in 𝓝 (devMap P q.val), g y ∈ U' := by
    rw [← hgf_q] at hqU'
    exact hg_nhds.eventually (hU'_open.mem_nhds hqU')
  rcases Metric.mem_nhds_iff.mp hev with ⟨δ₀, hδ₀_pos, hδ₀_sub⟩
  let δ : ℝ := min δ₀ ε
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hε_pos
  let U'' : Set (GluedComplex P) := U' ∩ devMap P ⁻¹' Metric.ball (devMap P q.val) δ
  have hU''_open : IsOpen U'' :=
    hU'_open.inter (Metric.isOpen_ball.preimage (continuous_devMap P))
  let US : Set (sphericalLinkSet P p₀ W t₀) := Subtype.val ⁻¹' U''
  have hUS_open : IsOpen US := hU''_open.preimage continuous_subtypeVal
  have hq_US : q ∈ US := ⟨hqU', Metric.mem_ball_self hδ_pos⟩
  have hy_ball : ∀ w' : Metric.sphere (0 : W) 1,
      w' ∈ Metric.ball w (δ / t₀) →
      devMap P p₀ + t₀ • ((w' : W) : E) ∈ Metric.ball (devMap P q.val) δ := by
    intro w' hw'
    change dist (w' : W) (w : W) < δ / t₀ at hw'
    rw [dist_eq_norm] at hw'
    change ‖((w' : W) : E) - ((w : W) : E)‖ < δ / t₀ at hw'
    rw [Metric.mem_ball, dist_eq_norm, hdev_q]
    have hdiff : devMap P p₀ + t₀ • ((w' : W) : E) - (devMap P p₀ + t₀ • ((w : W) : E)) =
        t₀ • (((w' : W) : E) - ((w : W) : E)) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀.le]
    exact (mul_lt_mul_of_pos_left hw' ht₀).trans_eq (mul_div_cancel₀ δ ht₀.ne')
  classical
  let gS : Metric.sphere (0 : W) 1 → sphericalLinkSet P p₀ W t₀ := fun w' ↦
    let y' : E := devMap P p₀ + t₀ • ((w' : W) : E)
    if hy : y' ∈ Metric.ball (devMap P q.val) δ then
      ⟨g y', by
        have hgy_U' : g y' ∈ U' := hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hy)
        have hgy_ball : y' ∈ Metric.ball (devMap P q.val) ε :=
          Metric.ball_subset_ball (min_le_right _ _) hy
        have hgy_dev : devMap P (g y') = y' := (hgf y' hgy_ball).2
        rcases hgy_U'.2 with ⟨ℓ', hℓ', z', hmk', _⟩
        have hdist' : dist (devMap P (g y')) (devMap P p₀) ≤ t₀ := by
          rw [hgy_dev, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le,
            sphere_coe_norm w', mul_one]
        exact ⟨⟨ℓ', hℓ', z', hmk', hdist'⟩, w', hgy_dev⟩⟩
    else q
  have hgS_eq : ∀ {w' : Metric.sphere (0 : W) 1},
      (hw' : w' ∈ Metric.ball w (δ / t₀)) →
      (gS w').val = g (devMap P p₀ + t₀ • ((w' : W) : E)) := by
    intro w' hw'
    dsimp [gS]
    split_ifs with h
    · rfl
    · exact (h (hy_ball w' hw')).elim
  have hgS_cont : ContinuousOn gS (Metric.ball w (δ / t₀)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hrestr : (fun w' : Metric.ball w (δ / t₀) ↦
        ((Metric.ball w (δ / t₀)).domRestrict gS w').val) =
        fun w' : Metric.ball w (δ / t₀) ↦ g (devMap P p₀ + t₀ • ((w'.val : W) : E)) := by
      funext w'
      exact hgS_eq w'.property
    change Continuous (fun w' : Metric.ball w (δ / t₀) ↦
      ((Metric.ball w (δ / t₀)).domRestrict gS w').val)
    rw [hrestr]
    have hmap : Continuous (fun w' : Metric.ball w (δ / t₀) ↦
        devMap P p₀ + t₀ • ((w'.val : W) : E)) :=
      continuous_const.add (continuous_const.smul
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)))
    exact hg_cont.comp_continuous hmap fun w' ↦
      Metric.ball_subset_ball (min_le_right _ _) (hy_ball w'.val w'.property)
  refine ⟨δ / t₀, div_pos hδ_pos ht₀, US, gS, hUS_open, hq_US,
    (continuous_linkMap ht₀).continuousOn, hgS_cont, ?_, ?_⟩
  · rintro s ⟨hs_U', hs_ball⟩
    have hsw : linkMap ht₀ s ∈ Metric.ball w (δ / t₀) := by
      change dist (linkMap ht₀ s : W) (w : W) < δ / t₀
      rw [dist_eq_norm]
      change ‖((linkMap ht₀ s : W) : E) - ((w : W) : E)‖ < δ / t₀
      have hdev_s : devMap P s.val = devMap P p₀ + t₀ • ((linkMap ht₀ s : W) : E) :=
        devMap_eq_of_linkMap ht₀ s
      have hs_ball' : ‖devMap P s.val - devMap P q.val‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
      have hdiff : devMap P s.val - devMap P q.val =
          t₀ • (((linkMap ht₀ s : W) : E) - ((w : W) : E)) := by
        rw [hdev_s, hdev_q, add_sub_add_left_eq_sub, ← smul_sub]
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀.le] at hs_ball'
      exact (lt_div_iff₀' ht₀).mpr hs_ball'
    refine ⟨hsw, Subtype.ext ?_⟩
    rw [hgS_eq hsw, ← devMap_eq_of_linkMap ht₀ s]
    exact (hfg s.val hs_U'.1).2
  · intro w' hw'
    have hy' := hy_ball w' hw'
    have hgy'_U' : g (devMap P p₀ + t₀ • ((w' : W) : E)) ∈ U' :=
      hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hy')
    have hgy'_dev : devMap P (g (devMap P p₀ + t₀ • ((w' : W) : E))) =
        devMap P p₀ + t₀ • ((w' : W) : E) :=
      (hgf _ (Metric.ball_subset_ball (min_le_right _ _) hy')).2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hgS_eq hw']
      exact hgy'_U'
    · change devMap P (gS w').val ∈ Metric.ball (devMap P q.val) δ
      rw [hgS_eq hw', hgy'_dev]
      exact hy'
    · apply linkMap_eq_of_devMap_eq ht₀
      rw [hgS_eq hw', hgy'_dev]

end CodimGeThree

/-! ### 3. Path-Connectedness and Bijectivity of `linkMap` -/

section LinkConnectedAndBijective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma normSeg_ne_zero {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {w₁ w₂ : Metric.sphere (0 : W) 1} (hne : (w₁ : W) + (w₂ : W) ≠ 0) (s : I) :
    (1 - (s : ℝ)) • (w₁ : W) + (s : ℝ) • (w₂ : W) ≠ 0 := by
  have hnorm₁ : ‖(w₁ : W)‖ = 1 := mem_sphere_zero_iff_norm.mp w₁.property
  have hnorm₂ : ‖(w₂ : W)‖ = 1 := mem_sphere_zero_iff_norm.mp w₂.property
  intro h0
  have heq : (1 - (s : ℝ)) • (w₁ : W) = -((s : ℝ) • (w₂ : W)) := eq_neg_of_add_eq_zero_left h0
  have hnorms := congrArg norm heq
  rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr s.property.2),
    Real.norm_of_nonneg s.property.1, hnorm₁, hnorm₂, mul_one, mul_one] at hnorms
  have hs : (s : ℝ) = 1 / 2 := by linarith
  rw [hs] at h0
  have hsum : (w₁ : W) + (w₂ : W) = 0 := by
    have h2 := congrArg ((2 : ℝ) • ·) h0
    have hsimp : (2 : ℝ) • ((1 - (1 / 2 : ℝ)) • (w₁ : W) + (1 / 2 : ℝ) • (w₂ : W)) =
        (w₁ : W) + (w₂ : W) := by
      module
    rw [hsimp, smul_zero] at h2
    exact h2
  exact hne hsum

private def normSegPath {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {w₁ w₂ : Metric.sphere (0 : W) 1} (hne : (w₁ : W) + (w₂ : W) ≠ 0) :
    Path w₁ w₂ where
  toFun s :=
    let v := (1 - (s : ℝ)) • (w₁ : W) + (s : ℝ) • (w₂ : W)
    ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (normSeg_ne_zero hne s))])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hv : Continuous (fun s : I ↦ (1 - (s : ℝ)) • (w₁ : W) + (s : ℝ) • (w₂ : W)) :=
      ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
        (continuous_subtypeVal.smul continuous_const)
    exact (hv.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (normSeg_ne_zero hne s)).smul hv
  source' := Subtype.ext (by simp [mem_sphere_zero_iff_norm.mp w₁.property])
  target' := Subtype.ext (by simp [mem_sphere_zero_iff_norm.mp w₂.property])

private lemma tileSphere_nonempty_and_joined {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    {ℓ₀ : DiscreteLattice P} {x₀ : P}
    (hW : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hρ₀ : ∀ ℓ ∈ starSet P (gluedMk ℓ₀ x₀),
      ∀ z : E, dist ((ℓ.val : E) + z) (devMap P (gluedMk ℓ₀ x₀)) < ρ₀ →
        (z ∈ P ↔ ∀ F : Set E, Convex.IsFacet P F →
          Convex.minimalFace P (devMap P (gluedMk ℓ₀ x₀) - (ℓ.val : E)) ⊆ F →
            ⟪z - (devMap P (gluedMk ℓ₀ x₀) - (ℓ.val : E)), facetNormal P F⟫ ≤ 0))
    {ℓ : DiscreteLattice P} (hℓ : ℓ ∈ starSet P (gluedMk ℓ₀ x₀)) :
    let p₀ := gluedMk ℓ₀ x₀
    let W := (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ
    let t₀ := ρ₀ / 2
    let xℓ := devMap P p₀ - (ℓ.val : E)
    let Dℓ := {w : Metric.sphere (0 : W) 1 | xℓ + t₀ • ((w : W) : E) ∈ P}
    Dℓ.Nonempty ∧
      ∀ (w₁ : Metric.sphere (0 : W) 1) (hw₁ : w₁ ∈ Dℓ)
        (w₂ : Metric.sphere (0 : W) 1) (hw₂ : w₂ ∈ Dℓ)
        (hw₁S : gluedMk ℓ ⟨xℓ + t₀ • ((w₁ : W) : E), hw₁⟩ ∈ sphericalLinkSet P p₀ W t₀)
        (hw₂S : gluedMk ℓ ⟨xℓ + t₀ • ((w₂ : W) : E), hw₂⟩ ∈ sphericalLinkSet P p₀ W t₀),
        Joined (⟨gluedMk ℓ ⟨xℓ + t₀ • ((w₁ : W) : E), hw₁⟩, hw₁S⟩ :
            sphericalLinkSet P p₀ W t₀)
          ⟨gluedMk ℓ ⟨xℓ + t₀ • ((w₂ : W) : E), hw₂⟩, hw₂S⟩ := by
  intro p₀ W t₀ xℓ Dℓ
  have ht₀ : 0 < t₀ := half_pos hρ₀_pos
  have ht₀_lt : t₀ < ρ₀ := half_lt_self hρ₀_pos
  have htile := starTile_minimalFace_vadd_eq hP hneg hℓ
  let Kℓ : Set E := Convex.minimalFace P xℓ
  have hxℓP : xℓ ∈ P := htile.1
  have hspan_eq : vectorSpan ℝ Kℓ = vectorSpan ℝ (Convex.minimalFace P (x₀ : E)) := htile.2.2
  have hKℓ_ne : Kℓ ≠ P := by
    intro heq
    have htop := heq ▸ vectorSpan_polytope_eq_top hP.nonempty_interior
    have hbot : W = ⊥ := eq_bot_iff.mpr fun z hz ↦ inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp hz z (by
        change z ∈ vectorSpan ℝ (Convex.minimalFace P (x₀ : E))
        rw [← hspan_eq, htop]; exact Submodule.mem_top))
    have h0 : Module.finrank ℝ W = 0 := by rw [hbot, finrank_bot]
    dsimp [W] at h0
    omega
  have hKℓ_face : Convex.IsFace P Kℓ := Convex.isFace_minimalFace hP.isPolytope hxℓP
  obtain ⟨F₀, hF₀, hKℓF₀⟩ := Convex.exists_isFacet_superset hP.isPolytope hKℓ_face
    (Convex.minimalFace_nonempty P xℓ) hKℓ_ne
  let v : W := orthProj W (-xℓ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hmem : -xℓ ∈ Wᗮ := (orthProj_eq_zero_iff W (-xℓ)).mp h0
    have hu_W : facetNormal P F₀ ∈ W := by
      have := facetNormal_mem_orthogonal_minimalFace hP hF₀ hKℓF₀
      rwa [hspan_eq] at this
    have hi : ⟪-xℓ, facetNormal P F₀⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hmem _ hu_W
    have hx_ht := (facetNormal_spec hP.isPolytope hP.nonempty_interior hF₀).2.2.2 xℓ
      (hKℓF₀ (Convex.mem_minimalFace P xℓ))
    have hpos := facetHeight_pos hP hneg hF₀
    rw [inner_neg_left, hx_ht] at hi
    linarith
  let wℓ : Metric.sphere (0 : W) 1 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)])⟩
  have hwℓ_mem : wℓ ∈ Dℓ := by
    have hdist : dist ((ℓ.val : E) + (xℓ + t₀ • ((wℓ : W) : E))) (devMap P p₀) < ρ₀ := by
      have hsub : (ℓ.val : E) + (xℓ + t₀ • ((wℓ : W) : E)) - devMap P p₀ =
          t₀ • ((wℓ : W) : E) := by
        dsimp [xℓ]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀.le,
        sphere_coe_norm wℓ, mul_one]
      exact ht₀_lt
    change xℓ + t₀ • ((wℓ : W) : E) ∈ P
    rw [hρ₀ ℓ hℓ _ hdist]
    intro F hF hKF
    have hu_W : facetNormal P F ∈ W := by
      have := facetNormal_mem_orthogonal_minimalFace hP hF hKF
      rwa [hspan_eq] at this
    have hvu : ⟪(v : E), facetNormal P F⟫ < 0 := by
      change ⟪((v : W) : E), ((⟨facetNormal P F, hu_W⟩ : W) : E)⟫ < 0
      rw [show ⟪((v : W) : E), ((⟨facetNormal P F, hu_W⟩ : W) : E)⟫ =
        ⟪v, ⟨facetNormal P F, hu_W⟩⟫ from rfl]
      rw [inner_orthProj_left]
      change ⟪-xℓ, facetNormal P F⟫ < 0
      rw [inner_neg_left, (facetNormal_spec hP.isPolytope hP.nonempty_interior hF).2.2.2 xℓ
        (hKF (Convex.mem_minimalFace P xℓ))]
      exact neg_neg_iff_pos.mpr (facetHeight_pos hP hneg hF)
    rw [add_sub_cancel_left, real_inner_smul_left]
    have hwℓ_u : ⟪((wℓ : W) : E), facetNormal P F⟫ < 0 := by
      change ⟪‖v‖⁻¹ • (v : E), facetNormal P F⟫ < 0
      rw [real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hv_ne)) hvu
    exact (mul_neg_of_pos_of_neg ht₀ hwℓ_u).le
  refine ⟨⟨wℓ, hwℓ_mem⟩, fun w₁ hw₁ w₂ hw₂ hS₁ hS₂ ↦ ?_⟩
  have hadd_ne : (w₁ : W) + (w₂ : W) ≠ 0 := by
    intro h0
    have hw₂_eq : ((w₂ : W) : E) = -((w₁ : W) : E) := by
      have := congrArg Subtype.val (eq_neg_of_add_eq_zero_right h0)
      simpa using this
    have hz₁_P : xℓ + t₀ • ((w₁ : W) : E) ∈ P := hw₁
    have hz₂_P : xℓ - t₀ • ((w₁ : W) : E) ∈ P := by
      have hw₂' : xℓ + t₀ • ((w₂ : W) : E) ∈ P := hw₂
      rwa [hw₂_eq, smul_neg, ← sub_eq_add_neg] at hw₂'
    have hmid : (1 - (1 / 2 : ℝ)) • (xℓ + t₀ • ((w₁ : W) : E)) +
        (1 / 2 : ℝ) • (xℓ - t₀ • ((w₁ : W) : E)) = xℓ := by
      module
    have hz₁_Kℓ : xℓ + t₀ • ((w₁ : W) : E) ∈ Kℓ :=
      hKℓ_face.mem_left_of_open_combo hz₁_P hz₂_P (t := (1 / 2 : ℝ)) (by constructor <;> norm_num)
        (hmid.symm ▸ Convex.mem_minimalFace P xℓ)
    have hw₁_span : t₀ • ((w₁ : W) : E) ∈ vectorSpan ℝ Kℓ := by
      have := vsub_mem_vectorSpan ℝ hz₁_Kℓ (Convex.mem_minimalFace P xℓ)
      simpa using this
    have hw₁_orth : t₀ • ((w₁ : W) : E) ∈ (vectorSpan ℝ Kℓ)ᗮ := by
      rw [hspan_eq]
      exact (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ.smul_mem t₀ w₁.val.property
    have hzero : t₀ • ((w₁ : W) : E) = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hw₁_orth _ hw₁_span)
    have hnorm0 : ‖t₀ • ((w₁ : W) : E)‖ = 0 := by rw [hzero, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg ht₀.le, sphere_coe_norm w₁, mul_one] at hnorm0
    linarith
  let γ : Path w₁ w₂ := normSegPath hadd_ne
  have hγ_Dℓ : ∀ s : I, γ s ∈ Dℓ := by
    intro s
    have hdist_s : dist ((ℓ.val : E) + (xℓ + t₀ • ((γ s : W) : E))) (devMap P p₀) < ρ₀ := by
      have hsub : (ℓ.val : E) + (xℓ + t₀ • ((γ s : W) : E)) - devMap P p₀ =
          t₀ • ((γ s : W) : E) := by
        dsimp [xℓ]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀.le,
        sphere_coe_norm (γ s), mul_one]
      exact ht₀_lt
    change xℓ + t₀ • ((γ s : W) : E) ∈ P
    rw [hρ₀ ℓ hℓ _ hdist_s]
    intro F hF hKF
    have hdist₁ : dist ((ℓ.val : E) + (xℓ + t₀ • ((w₁ : W) : E))) (devMap P p₀) < ρ₀ := by
      have hsub : (ℓ.val : E) + (xℓ + t₀ • ((w₁ : W) : E)) - devMap P p₀ =
          t₀ • ((w₁ : W) : E) := by
        dsimp [xℓ]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀.le,
        sphere_coe_norm w₁, mul_one]
      exact ht₀_lt
    have hdist₂ : dist ((ℓ.val : E) + (xℓ + t₀ • ((w₂ : W) : E))) (devMap P p₀) < ρ₀ := by
      have hsub : (ℓ.val : E) + (xℓ + t₀ • ((w₂ : W) : E)) - devMap P p₀ =
          t₀ • ((w₂ : W) : E) := by
        dsimp [xℓ]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀.le,
        sphere_coe_norm w₂, mul_one]
      exact ht₀_lt
    have hw₁_le : ⟪((w₁ : W) : E), facetNormal P F⟫ ≤ 0 := by
      have h := ((hρ₀ ℓ hℓ _ hdist₁).mp hw₁) F hF hKF
      rw [add_sub_cancel_left, real_inner_smul_left] at h
      exact (mul_nonpos_iff.mp h).elim (fun hc ↦ hc.2) (fun hc ↦ by linarith)
    have hw₂_le : ⟪((w₂ : W) : E), facetNormal P F⟫ ≤ 0 := by
      have h := ((hρ₀ ℓ hℓ _ hdist₂).mp hw₂) F hF hKF
      rw [add_sub_cancel_left, real_inner_smul_left] at h
      exact (mul_nonpos_iff.mp h).elim (fun hc ↦ hc.2) (fun hc ↦ by linarith)
    let v_s : W := (1 - (s : ℝ)) • (w₁ : W) + (s : ℝ) • (w₂ : W)
    have hγs : ((γ s : W) : E) = ‖v_s‖⁻¹ • (v_s : E) := rfl
    rw [add_sub_cancel_left, hγs, smul_smul, real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht₀.le (inv_nonneg.mpr (norm_nonneg _))) ?_
    change ⟪(1 - (s : ℝ)) • ((w₁ : W) : E) + (s : ℝ) • ((w₂ : W) : E), facetNormal P F⟫ ≤ 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.property.2) hw₁_le)
      (mul_nonpos_of_nonneg_of_nonpos s.property.1 hw₂_le)
  have hS_γ : ∀ s : I,
      gluedMk ℓ ⟨xℓ + t₀ • ((γ s : W) : E), hγ_Dℓ s⟩ ∈ sphericalLinkSet P p₀ W t₀ := by
    intro s
    have hdev : devMap P (gluedMk ℓ ⟨xℓ + t₀ • ((γ s : W) : E), hγ_Dℓ s⟩) =
        devMap P p₀ + t₀ • ((γ s : W) : E) := by
      rw [devMap_gluedMk]; dsimp [xℓ]; abel
    have hdist_s : dist (devMap P (gluedMk ℓ ⟨xℓ + t₀ • ((γ s : W) : E), hγ_Dℓ s⟩))
        (devMap P p₀) ≤ t₀ := by
      rw [hdev, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le,
        sphere_coe_norm (γ s), mul_one]
    exact ⟨⟨ℓ, hℓ, ⟨xℓ + t₀ • ((γ s : W) : E), hγ_Dℓ s⟩, rfl, hdist_s⟩, γ s, hdev⟩
  let η : I → sphericalLinkSet P p₀ W t₀ := fun s ↦
    ⟨gluedMk ℓ ⟨xℓ + t₀ • ((γ s : W) : E), hγ_Dℓ s⟩, hS_γ s⟩
  have hη_cont : Continuous η := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_gluedMk_right ℓ).comp (Continuous.subtype_mk ?_ _)
    exact continuous_const.add
      (continuous_const.smul
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp γ.continuous)))
  exact ⟨⟨⟨η, hη_cont⟩,
    Subtype.ext (congrArg (gluedMk ℓ) (Subtype.ext (by simp [γ.source]))),
    Subtype.ext (congrArg (gluedMk ℓ) (Subtype.ext (by simp [γ.target])))⟩⟩

private lemma pathConnectedSpace_sphericalLinkSet {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    {ℓ₀ : DiscreteLattice P} {x₀ : P}
    (hW : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hρ₀ : ∀ ℓ ∈ starSet P (gluedMk ℓ₀ x₀),
      ∀ z : E, dist ((ℓ.val : E) + z) (devMap P (gluedMk ℓ₀ x₀)) < ρ₀ →
        (z ∈ P ↔ ∀ F : Set E, Convex.IsFacet P F →
          Convex.minimalFace P (devMap P (gluedMk ℓ₀ x₀) - (ℓ.val : E)) ⊆ F →
            ⟪z - (devMap P (gluedMk ℓ₀ x₀) - (ℓ.val : E)), facetNormal P F⟫ ≤ 0)) :
    PathConnectedSpace (sphericalLinkSet P (gluedMk ℓ₀ x₀)
      (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ (ρ₀ / 2)) := by
  let p₀ := gluedMk ℓ₀ x₀
  let K₀ := Convex.minimalFace P (x₀ : E)
  let W := (vectorSpan ℝ K₀)ᗮ
  let t₀ : ℝ := ρ₀ / 2
  have ht₀ : 0 < t₀ := half_pos hρ₀_pos
  have ht₀_lt : t₀ < ρ₀ := half_lt_self hρ₀_pos
  have hmem_S : ∀ {ℓ : DiscreteLattice P} (hℓ : ℓ ∈ starSet P p₀) (w : Metric.sphere (0 : W) 1)
      (hw : devMap P p₀ - (ℓ.val : E) + t₀ • ((w : W) : E) ∈ P),
      gluedMk ℓ ⟨devMap P p₀ - (ℓ.val : E) + t₀ • ((w : W) : E), hw⟩ ∈
        sphericalLinkSet P p₀ W t₀ := by
    intro ℓ hℓ w hw
    have hdev : devMap P (gluedMk ℓ ⟨devMap P p₀ - (ℓ.val : E) + t₀ • ((w : W) : E), hw⟩) =
        devMap P p₀ + t₀ • ((w : W) : E) := by
      rw [devMap_gluedMk, ← add_assoc, add_sub_cancel]
    have hdist : dist (devMap P (gluedMk ℓ ⟨devMap P p₀ - (ℓ.val : E) + t₀ • ((w : W) : E), hw⟩))
        (devMap P p₀) ≤ t₀ := by
      rw [hdev, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le,
        sphere_coe_norm w, mul_one]
    exact ⟨⟨ℓ, hℓ, ⟨devMap P p₀ - (ℓ.val : E) + t₀ • ((w : W) : E), hw⟩, rfl, hdist⟩, w, hdev⟩
  have hrep : ∀ {ℓ : DiscreteLattice P} (hℓ : ℓ ∈ starSet P p₀),
      ∃ q : sphericalLinkSet P p₀ W t₀, ∃ (w : Metric.sphere (0 : W) 1)
        (hw : devMap P p₀ - (ℓ.val : E) + t₀ • ((w : W) : E) ∈ P),
        q = ⟨gluedMk ℓ ⟨devMap P p₀ - (ℓ.val : E) + t₀ • ((w : W) : E), hw⟩,
          hmem_S hℓ w hw⟩ := by
    intro ℓ hℓ
    obtain ⟨w, hw⟩ := (tileSphere_nonempty_and_joined hP hneg hW hρ₀_pos hρ₀ hℓ).1
    exact ⟨_, w, hw, rfl⟩
  have hstep_joined : ∀ {a b : DiscreteLattice P × P} (hab : FacetStep P a b)
      (ha_p : gluedMk a.1 a.2 = p₀),
      ∀ (qa qb : sphericalLinkSet P p₀ W t₀) (wa wb : Metric.sphere (0 : W) 1)
        (hwa : devMap P p₀ - (a.1.val : E) + t₀ • ((wa : W) : E) ∈ P)
        (hwb : devMap P p₀ - (b.1.val : E) + t₀ • ((wb : W) : E) ∈ P),
        qa = ⟨gluedMk a.1 ⟨devMap P p₀ - (a.1.val : E) + t₀ • ((wa : W) : E), hwa⟩,
          hmem_S ⟨a.2, ha_p⟩ wa hwa⟩ →
        qb = ⟨gluedMk b.1 ⟨devMap P p₀ - (b.1.val : E) + t₀ • ((wb : W) : E), hwb⟩,
          hmem_S ⟨b.2, (gluedMk_eq_of_facetStep hab).symm.trans ha_p⟩ wb hwb⟩ →
        Joined qa qb := by
    rintro a b hab ha_p qa qb wa wb hwa hwb rfl rfl
    rcases hab with ⟨F, hF, haF, hb1, hb2⟩
    have hℓa : a.1 ∈ starSet P p₀ := ⟨a.2, ha_p⟩
    have hb_p : gluedMk b.1 b.2 = p₀ :=
      (gluedMk_eq_of_facetStep ⟨F, hF, haF, hb1, hb2⟩).symm.trans ha_p
    have hℓb : b.1 ∈ starSet P p₀ := ⟨b.2, hb_p⟩
    have hxa : devMap P p₀ - (a.1.val : E) = (a.2 : E) := by
      rw [← ha_p, devMap_gluedMk, add_sub_cancel_left]
    have hxb : devMap P p₀ - (b.1.val : E) = (b.2 : E) := by
      rw [← hb_p, devMap_gluedMk, add_sub_cancel_left]
    have htile_a := starTile_minimalFace_vadd_eq hP hneg hℓa
    let Ka : Set E := Convex.minimalFace P (a.2 : E)
    have hKa_eq : Convex.minimalFace P (devMap P p₀ - (a.1.val : E)) = Ka := by rw [hxa]
    have hspan_a : vectorSpan ℝ Ka = vectorSpan ℝ K₀ := by
      simpa [Ka, K₀, ← hxa, p₀] using htile_a.2.2
    have hKaF : Ka ⊆ F := Convex.minimalFace_subset hF.isFace haF
    have hdim_lt : Module.finrank ℝ (vectorSpan ℝ Ka) < Module.finrank ℝ (vectorSpan ℝ F) := by
      have hcomp := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ K₀)
      have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
        rw [vectorSpan_polytope_eq_top hP.nonempty_interior, finrank_top]
      have hFdim := hF.finrank_vectorSpan
      have hW' : 2 ≤ Module.finrank ℝ (vectorSpan ℝ K₀)ᗮ := hW
      rw [hspan_a]
      omega
    have hex_aF : ∃ c ∈ F, c - (a.2 : E) ∉ vectorSpan ℝ Ka := by
      by_contra hnot
      push Not at hnot
      have hsub : vectorSpan ℝ F ≤ vectorSpan ℝ Ka := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨c, hc, d, hd, rfl⟩
        simpa using (vectorSpan ℝ Ka).sub_mem (hnot c hc) (hnot d hd)
      have := Submodule.finrank_mono hsub
      omega
    rcases hex_aF with ⟨c, hcF, hc_not⟩
    let v : W := orthProj W (c - (a.2 : E))
    have hv_ne : v ≠ 0 := by
      intro h0
      have hmem : c - (a.2 : E) ∈ Wᗮ := (orthProj_eq_zero_iff W _).mp h0
      have hmem_K₀ : c - (a.2 : E) ∈ vectorSpan ℝ K₀ := by
        dsimp [W] at hmem
        simpa using hmem
      rw [← hspan_a] at hmem_K₀
      exact hc_not hmem_K₀
    let wF : Metric.sphere (0 : W) 1 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)])⟩
    have hwF_orth : ⟪((wF : W) : E), facetNormal P F⟫ = 0 := by
      have hu_W : facetNormal P F ∈ W := by
        have := facetNormal_mem_orthogonal_minimalFace hP hF hKaF
        rwa [hspan_a] at this
      have hvu : ⟪(v : E), facetNormal P F⟫ = 0 := by
        change ⟪((v : W) : E), ((⟨facetNormal P F, hu_W⟩ : W) : E)⟫ = 0
        rw [show ⟪((v : W) : E), ((⟨facetNormal P F, hu_W⟩ : W) : E)⟫ =
          ⟪v, ⟨facetNormal P F, hu_W⟩⟫ from rfl]
        rw [inner_orthProj_left]
        change ⟪c - (a.2 : E), facetNormal P F⟫ = 0
        have hspec := (facetNormal_spec hP.isPolytope hP.nonempty_interior hF).2.2.2
        rw [inner_sub_left, hspec c hcF, hspec _ haF, sub_self]
      change ⟪‖v‖⁻¹ • (v : E), facetNormal P F⟫ = 0
      rw [real_inner_smul_left, hvu, mul_zero]
    have hwF_aP : devMap P p₀ - (a.1.val : E) + t₀ • ((wF : W) : E) ∈ P := by
      have hdist : dist ((a.1.val : E) + (devMap P p₀ - (a.1.val : E) + t₀ • ((wF : W) : E)))
          (devMap P p₀) < ρ₀ := by
        have hsub : (a.1.val : E) + (devMap P p₀ - (a.1.val : E) + t₀ • ((wF : W) : E)) -
            devMap P p₀ = t₀ • ((wF : W) : E) := by abel
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀.le,
          sphere_coe_norm wF, mul_one]
        exact ht₀_lt
      rw [hρ₀ a.1 hℓa _ hdist]
      intro F' hF' hKF'
      have hu'_W : facetNormal P F' ∈ W := by
        have := facetNormal_mem_orthogonal_minimalFace hP hF' (hKa_eq ▸ hKF')
        rwa [hspan_a] at this
      have hv_le : ⟪(v : E), facetNormal P F'⟫ ≤ 0 := by
        change ⟪((v : W) : E), ((⟨facetNormal P F', hu'_W⟩ : W) : E)⟫ ≤ 0
        rw [show ⟪((v : W) : E), ((⟨facetNormal P F', hu'_W⟩ : W) : E)⟫ =
          ⟪v, ⟨facetNormal P F', hu'_W⟩⟫ from rfl]
        rw [inner_orthProj_left]
        change ⟪c - (a.2 : E), facetNormal P F'⟫ ≤ 0
        have hspec := (facetNormal_spec hP.isPolytope hP.nonempty_interior hF').2.2.2
        have hle := (mem_polytope_iff_forall_facetNormal hP.isPolytope hP.nonempty_interior).mp
          (hF.isFace.subset hcF) F' hF'
        have haF' := hspec (a.2 : E) (hKF' (hxa ▸ Convex.mem_minimalFace P _))
        rw [inner_sub_left, haF']; linarith
      rw [add_sub_cancel_left, real_inner_smul_left]
      change t₀ * ⟪‖v‖⁻¹ • (v : E), facetNormal P F'⟫ ≤ 0
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos ht₀.le
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hv_le)
    have hwF_in_F : devMap P p₀ - (a.1.val : E) + t₀ • ((wF : W) : E) ∈ F := by
      rw [mem_facet_iff_inner_eq hP.isPolytope hP.nonempty_interior hF hwF_aP,
        inner_add_left, real_inner_smul_left, hwF_orth, mul_zero, add_zero, hxa]
      exact (facetNormal_spec hP.isPolytope hP.nonempty_interior hF).2.2.2 _ haF
    have hwF_bP : devMap P p₀ - (b.1.val : E) + t₀ • ((wF : W) : E) ∈ P := by
      have hsub_eq : devMap P p₀ - (b.1.val : E) + t₀ • ((wF : W) : E) =
          (devMap P p₀ - (a.1.val : E) + t₀ • ((wF : W) : E)) - facetVec F := by
        rw [hxb, hxa, hb2]; abel
      rw [hsub_eq]
      exact (isFacet_neg hneg hF).isFace.subset (minimalFace_sub_facetVec hP hneg hF hwF_in_F).1
    have hglue : gluedMk a.1 ⟨devMap P p₀ - (a.1.val : E) + t₀ • ((wF : W) : E), hwF_aP⟩ =
        gluedMk b.1 ⟨devMap P p₀ - (b.1.val : E) + t₀ • ((wF : W) : E), hwF_bP⟩ :=
      gluedMk_eq_of_facetStep
        (a := (a.1, ⟨devMap P p₀ - (a.1.val : E) + t₀ • ((wF : W) : E), hwF_aP⟩))
        (b := (b.1, ⟨devMap P p₀ - (b.1.val : E) + t₀ • ((wF : W) : E), hwF_bP⟩))
        ⟨F, hF, hwF_in_F, hb1, by
          change devMap P p₀ - (b.1.val : E) + t₀ • ((wF : W) : E) =
            (devMap P p₀ - (a.1.val : E) + t₀ • ((wF : W) : E)) - facetVec F
          rw [hxb, hxa, hb2]; abel⟩
    have hj_a := (tileSphere_nonempty_and_joined hP hneg hW hρ₀_pos hρ₀ hℓa).2
      wa hwa wF hwF_aP (hmem_S hℓa wa hwa) (hmem_S hℓa wF hwF_aP)
    have hj_b := (tileSphere_nonempty_and_joined hP hneg hW hρ₀_pos hρ₀ hℓb).2
      wF hwF_bP wb hwb (hmem_S hℓb wF hwF_bP) (hmem_S hℓb wb hwb)
    have hpt_eq : (⟨gluedMk a.1 ⟨devMap P p₀ - (a.1.val : E) + t₀ • ((wF : W) : E), hwF_aP⟩,
        hmem_S hℓa wF hwF_aP⟩ : sphericalLinkSet P p₀ W t₀) =
        ⟨gluedMk b.1 ⟨devMap P p₀ - (b.1.val : E) + t₀ • ((wF : W) : E), hwF_bP⟩,
          hmem_S hℓb wF hwF_bP⟩ := Subtype.ext hglue
    exact hj_a.trans (hpt_eq ▸ hj_b)
  have hgen_joined : ∀ {a b : DiscreteLattice P × P} (hgen : Relation.EqvGen (FacetStep P) a b)
      (ha_p : gluedMk a.1 a.2 = p₀),
      ∀ (qa qb : sphericalLinkSet P p₀ W t₀) (wa wb : Metric.sphere (0 : W) 1)
        (hwa : devMap P p₀ - (a.1.val : E) + t₀ • ((wa : W) : E) ∈ P)
        (hwb : devMap P p₀ - (b.1.val : E) + t₀ • ((wb : W) : E) ∈ P),
        qa = ⟨gluedMk a.1 ⟨devMap P p₀ - (a.1.val : E) + t₀ • ((wa : W) : E), hwa⟩,
          hmem_S ⟨a.2, ha_p⟩ wa hwa⟩ →
        qb = ⟨gluedMk b.1 ⟨devMap P p₀ - (b.1.val : E) + t₀ • ((wb : W) : E), hwb⟩,
          hmem_S ⟨b.2, (gluedMk_eq_iff_eqvGen.mpr hgen).symm.trans ha_p⟩ wb hwb⟩ →
        Joined qa qb := by
    intro a b hgen
    induction hgen with
    | rel u v huv =>
      intro hu qa qb wa wb hwa hwb hqa hqb
      exact hstep_joined huv hu qa qb wa wb hwa hwb hqa hqb
    | refl u =>
      intro hu qa qb wa wb hwa hwb rfl rfl
      exact (tileSphere_nonempty_and_joined hP hneg hW hρ₀_pos hρ₀ ⟨u.2, hu⟩).2
        wa hwa wb hwb (hmem_S ⟨u.2, hu⟩ wa hwa) (hmem_S ⟨u.2, hu⟩ wb hwb)
    | symm u v huv ih =>
      intro hv qa qb wa wb hwa hwb hqa hqb
      have hu : gluedMk u.1 u.2 = p₀ := (gluedMk_eq_iff_eqvGen.mpr huv).trans hv
      exact (ih hu qb qa wb wa hwb hwa hqb hqa).symm
    | trans u v z huv hvz ih₁ ih₂ =>
      intro hu qa qb wa wb hwa hwb hqa hqb
      have hv : gluedMk v.1 v.2 = p₀ := (gluedMk_eq_iff_eqvGen.mpr huv).symm.trans hu
      rcases hrep ⟨v.2, hv⟩ with ⟨qv, wv, hwv, hqv⟩
      exact (ih₁ hu qa qv wa wv hwa hwv hqa hqv).trans (ih₂ hv qv qb wv wb hwv hwb hqv hqb)
  obtain ⟨q₀, w₀, hw₀, hq₀⟩ := hrep ⟨x₀, rfl⟩
  refine ⟨⟨q₀⟩, fun q₁ q₂ ↦ ?_⟩
  have hjoin_base : ∀ q : sphericalLinkSet P p₀ W t₀, Joined q₀ q := by
    intro q
    rcases q.property.1 with ⟨ℓ, ⟨x, hxp⟩, z, hzq, _⟩
    have hgen : Relation.EqvGen (FacetStep P) (ℓ₀, x₀) (ℓ, x) :=
      (gluedMk_eq_iff_eqvGen (a := (ℓ₀, x₀)) (b := (ℓ, x))).mp hxp.symm
    have hdev_z : devMap P q.val = devMap P p₀ + t₀ • ((linkMap ht₀ q : W) : E) :=
      devMap_eq_of_linkMap ht₀ q
    have hz_eq : (z : E) = devMap P p₀ - (ℓ.val : E) + t₀ • ((linkMap ht₀ q : W) : E) := by
      have h1 : (ℓ.val : E) + (z : E) = devMap P p₀ + t₀ • ((linkMap ht₀ q : W) : E) := by
        simpa [← hzq, devMap_gluedMk] using hdev_z
      rw [eq_sub_of_add_eq' h1]; abel
    have hzw : devMap P p₀ - (ℓ.val : E) + t₀ • ((linkMap ht₀ q : W) : E) ∈ P := by
      rw [← hz_eq]; exact z.property
    have hq_eq : q = ⟨gluedMk ℓ ⟨devMap P p₀ - (ℓ.val : E) + t₀ • ((linkMap ht₀ q : W) : E), hzw⟩,
        hmem_S ⟨x, hxp⟩ (linkMap ht₀ q) hzw⟩ := by
      apply Subtype.ext
      rw [← hzq]
      exact congrArg (gluedMk ℓ) (Subtype.ext hz_eq)
    exact hgen_joined hgen rfl q₀ q w₀ (linkMap ht₀ q) hw₀ hzw hq₀ hq_eq
  exact (hjoin_base q₁).symm.trans (hjoin_base q₂)

/-- Under the strong induction hypothesis below codimension `k ≥ 3`, the radial link map
`linkMap` is a bijection onto `Metric.sphere (0 : W) 1`. -/
theorem bijective_linkMap {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    {ℓ₀ : DiscreteLattice P} {x₀ : P}
    (hW : 3 ≤ Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hρ₀ : ∀ ℓ ∈ starSet P (gluedMk ℓ₀ x₀),
      let p₀ := gluedMk ℓ₀ x₀
      let xℓ : E := devMap P p₀ - (ℓ.val : E)
      let Kℓ : Set E := Convex.minimalFace P xℓ
      (∀ z : P, dist ((ℓ.val : E) + (z : E)) (devMap P p₀) < ρ₀ →
        (∀ F : Set E, Convex.IsFacet P F → (z : E) ∈ F → Kℓ ⊆ F) ∧
        (∀ (ℓ' : DiscreteLattice P) (z' : P),
          gluedMk ℓ' z' = gluedMk ℓ z → ℓ' ∈ starSet P p₀)) ∧
      (∀ z : E, dist ((ℓ.val : E) + z) (devMap P p₀) < ρ₀ →
        (z ∈ P ↔ ∀ F : Set E, Convex.IsFacet P F → Kℓ ⊆ F →
          ⟪z - xℓ, facetNormal P F⟫ ≤ 0)))
    (hIH : ∀ (ℓ : DiscreteLattice P) (x : P),
      Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x₀ : E))) <
          Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x : E))) →
        ∃ ε : ℝ, IsLocalHomeomorphAt (devMap P) (gluedMk ℓ x) ε) :
    Function.Bijective
      (linkMap (P := P) (p₀ := gluedMk ℓ₀ x₀)
        (W := (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ)
        (t₀ := ρ₀ / 2) (half_pos hρ₀_pos)) := by
  let p₀ := gluedMk ℓ₀ x₀
  let W := (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ
  let t₀ : ℝ := ρ₀ / 2
  have ht₀ : 0 < t₀ := half_pos hρ₀_pos
  have : T2Space (GluedComplex P) := t2Space_gluedComplex hP hneg
  have : CompactSpace (sphericalLinkSet P p₀ W t₀) :=
    isCompact_iff_compactSpace.mp (isCompact_sphericalLinkSet hP hneg p₀ W t₀)
  have : PathConnectedSpace (sphericalLinkSet P p₀ W t₀) :=
    pathConnectedSpace_sphericalLinkSet hP hneg (by omega) hρ₀_pos
      fun ℓ hℓ ↦ (hρ₀ ℓ hℓ).2
  obtain ⟨ε, hε⟩ := isUniformLocalHomeomorph_of_compact (continuous_linkMap ht₀)
    (localHomeomorphAt_linkMap_of_ih hP hneg ρ₀ hρ₀_pos hρ₀ hIH)
  exact bijective_of_isUniformLocalHomeomorph hε
    (isSimplyConnectedPath_sphere_of_three_le_finrank W hW)

end LinkConnectedAndBijective

/-! ### 4. Lifting Spherical Link Bijectivity to `IsLocalHomeomorphAt (devMap P)` -/

section CodimGeThreeUpgrade

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma eqvGen_transport {P : Set E}
    (hP : Convex.IsParallelohedron P)
    {p₀ : GluedComplex P} {ρ₀ : ℝ}
    (hρ₀ : ∀ ℓ ∈ starSet P p₀,
      let xℓ : E := devMap P p₀ - (ℓ.val : E)
      let Kℓ : Set E := Convex.minimalFace P xℓ
      (∀ z : P, dist ((ℓ.val : E) + (z : E)) (devMap P p₀) < ρ₀ →
        (∀ F : Set E, Convex.IsFacet P F → (z : E) ∈ F → Kℓ ⊆ F) ∧
        (∀ (ℓ' : DiscreteLattice P) (z' : P),
          gluedMk ℓ' z' = gluedMk ℓ z → ℓ' ∈ starSet P p₀)))
    {v₁ v₂ : E} (hv₁ : ‖v₁‖ < ρ₀)
    (hcone_eq : ∀ ℓ ∈ starSet P p₀, ∀ F : Set E, Convex.IsFacet P F →
      Convex.minimalFace P (devMap P p₀ - (ℓ.val : E)) ⊆ F →
      ⟪v₁, facetNormal P F⟫ = 0 → ⟪v₂, facetNormal P F⟫ = 0)
    (hmem_P : ∀ ℓ ∈ starSet P p₀,
      devMap P p₀ - (ℓ.val : E) + v₁ ∈ P → devMap P p₀ - (ℓ.val : E) + v₂ ∈ P)
    {a b : DiscreteLattice P × P}
    (ha_star : a.1 ∈ starSet P p₀)
    (ha_eq : (a.2 : E) = devMap P p₀ - (a.1.val : E) + v₁)
    (hgen : Relation.EqvGen (FacetStep P) a b) :
    ∃ (_ : b.1 ∈ starSet P p₀)
      (_ : (b.2 : E) = devMap P p₀ - (b.1.val : E) + v₁)
      (haP : devMap P p₀ - (a.1.val : E) + v₂ ∈ P)
      (hbP : devMap P p₀ - (b.1.val : E) + v₂ ∈ P),
      gluedMk a.1 ⟨devMap P p₀ - (a.1.val : E) + v₂, haP⟩ =
        gluedMk b.1 ⟨devMap P p₀ - (b.1.val : E) + v₂, hbP⟩ := by
  have hsum : (a.1.val : E) + (a.2 : E) = devMap P p₀ + v₁ := by
    rw [ha_eq]; abel
  have hclosed_node : ∀ {c : DiscreteLattice P × P},
      Relation.EqvGen (FacetStep P) a c →
      c.1 ∈ starSet P p₀ ∧ (c.2 : E) = devMap P p₀ - (c.1.val : E) + v₁ ∧
        devMap P p₀ - (c.1.val : E) + v₂ ∈ P := by
    intro c hac
    have hc_sum : (c.1.val : E) + (c.2 : E) = devMap P p₀ + v₁ :=
      (eqvGen_facetStep_add_eq hac).symm.trans hsum
    have ha_dist : dist ((a.1.val : E) + (a.2 : E)) (devMap P p₀) < ρ₀ := by
      rw [hsum, dist_eq_norm, add_sub_cancel_left]; exact hv₁
    have hc_star : c.1 ∈ starSet P p₀ :=
      (hρ₀ a.1 ha_star a.2 ha_dist).2 c.1 c.2 (gluedMk_eq_iff_eqvGen.mpr hac).symm
    have hc_eq : (c.2 : E) = devMap P p₀ - (c.1.val : E) + v₁ := by
      rw [← add_sub_cancel_left (c.1.val : E) (c.2 : E), hc_sum]; abel
    have hc_P : devMap P p₀ - (c.1.val : E) + v₂ ∈ P :=
      hmem_P c.1 hc_star (hc_eq ▸ c.2.property)
    exact ⟨hc_star, hc_eq, hc_P⟩
  have hstep : ∀ {x y : DiscreteLattice P × P}
      (hax : Relation.EqvGen (FacetStep P) a x) (hxy : FacetStep P x y),
      gluedMk x.1 ⟨devMap P p₀ - (x.1.val : E) + v₂, (hclosed_node hax).2.2⟩ =
        gluedMk y.1 ⟨devMap P p₀ - (y.1.val : E) + v₂,
          (hclosed_node (Relation.EqvGen.trans _ _ _ hax (Relation.EqvGen.rel _ _ hxy))).2.2⟩ := by
    intro x y hax hxy
    have hx := hclosed_node hax
    have ⟨F, hF, hxF, hy1, _⟩ := hxy
    have hx_dist : dist ((x.1.val : E) + (x.2 : E)) (devMap P p₀) < ρ₀ := by
      have hdiff : (x.1.val : E) + (x.2 : E) - devMap P p₀ = v₁ := by
        rw [hx.2.1]; abel
      rwa [dist_eq_norm, hdiff]
    have hKF := (hρ₀ x.1 hx.1 x.2 hx_dist).1 F hF hxF
    have hx_ℓF : devMap P p₀ - (x.1.val : E) ∈ F := hKF (Convex.mem_minimalFace P _)
    have hv₁_0 : ⟪v₁, facetNormal P F⟫ = 0 := by
      have hspec := (facetNormal_spec hP.isPolytope hP.nonempty_interior hF).2.2.2
      have h1 := hspec (x.2 : E) hxF
      have h2 := hspec (devMap P p₀ - (x.1.val : E)) hx_ℓF
      rw [hx.2.1, inner_add_left, h2] at h1
      linarith
    have hv₂_0 : ⟪v₂, facetNormal P F⟫ = 0 := hcone_eq x.1 hx.1 F hF hKF hv₁_0
    have hv₂_F : devMap P p₀ - (x.1.val : E) + v₂ ∈ F := by
      rw [mem_facet_iff_inner_eq hP.isPolytope hP.nonempty_interior hF hx.2.2,
        inner_add_left, hv₂_0, add_zero]
      exact (facetNormal_spec hP.isPolytope hP.nonempty_interior hF).2.2.2 _ hx_ℓF
    refine gluedMk_eq_of_facetStep
      (a := (x.1, ⟨devMap P p₀ - (x.1.val : E) + v₂, hx.2.2⟩))
      (b := (y.1, ⟨devMap P p₀ - (y.1.val : E) + v₂,
        (hclosed_node (Relation.EqvGen.trans _ _ _ hax (Relation.EqvGen.rel _ _ hxy))).2.2⟩))
      ⟨F, hF, hv₂_F, hy1, by
        change devMap P p₀ - (y.1.val : E) + v₂ = devMap P p₀ - (x.1.val : E) + v₂ - facetVec F
        rw [hy1]; abel⟩
  have hmain : ∀ {u v : DiscreteLattice P × P}
      (hau : Relation.EqvGen (FacetStep P) a u) (huv : Relation.EqvGen (FacetStep P) u v),
      gluedMk u.1 ⟨devMap P p₀ - (u.1.val : E) + v₂, (hclosed_node hau).2.2⟩ =
        gluedMk v.1 ⟨devMap P p₀ - (v.1.val : E) + v₂,
          (hclosed_node (Relation.EqvGen.trans _ _ _ hau huv)).2.2⟩ := by
    intro u v hau huv
    induction huv with
    | rel x y hxy => exact hstep hau hxy
    | refl _ => rfl
    | symm x y hxy ih =>
      exact (ih (Relation.EqvGen.trans _ _ _ hau hxy.symm)).symm
    | trans x y z hxy hyz ih₁ ih₂ =>
      exact (ih₁ hau).trans (ih₂ (Relation.EqvGen.trans _ _ _ hau hxy))
  have hb := hclosed_node hgen
  exact ⟨hb.1, hb.2.1, hmem_P a.1 ha_star (ha_eq ▸ a.2.property), hb.2.2,
    hmain (Relation.EqvGen.refl a) hgen⟩

/-- **Codimension `≥ 3` local homeomorphism**: assuming the induction hypothesis for faces of
strictly larger dimension (equivalently, strictly smaller codimension), `devMap P` is a local
homeomorphism at `gluedMk ℓ₀ x₀`. -/
theorem isLocalHomeomorphAt_of_codim_ge_three {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P)
    (ℓ₀ : DiscreteLattice P) (x₀ : P)
    (hW : 3 ≤ Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x₀ : E)))ᗮ)
    (hIH : ∀ (ℓ : DiscreteLattice P) (x : P),
      Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x₀ : E))) <
          Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x : E))) →
        ∃ ε : ℝ, IsLocalHomeomorphAt (devMap P) (gluedMk ℓ x) ε) :
    ∃ ε : ℝ, IsLocalHomeomorphAt (devMap P) (gluedMk ℓ₀ x₀) ε := by
  let p₀ := gluedMk ℓ₀ x₀
  let K₀ := Convex.minimalFace P (x₀ : E)
  let V := vectorSpan ℝ K₀
  let W := Vᗮ
  rcases starSet_local_closed hP hneg p₀ with ⟨ρ₀, hρ₀_pos, hρ₀⟩
  let t₀ : ℝ := ρ₀ / 2
  have ht₀ : 0 < t₀ := half_pos hρ₀_pos
  have ht₀_lt : t₀ < ρ₀ := half_lt_self hρ₀_pos
  have hbij_link := bijective_linkMap hP hneg hW hρ₀_pos hρ₀ hIH
  have hu_proj : ∀ (u : E) (ℓ : DiscreteLattice P), ℓ ∈ starSet P p₀ →
      ∀ F : Set E, Convex.IsFacet P F →
        Convex.minimalFace P (devMap P p₀ - (ℓ.val : E)) ⊆ F →
        ⟪u, facetNormal P F⟫ = ⟪((orthProj W u : W) : E), facetNormal P F⟫ := by
    intro u ℓ hℓ F hF hKF
    have hspan_eq := (starTile_minimalFace_vadd_eq hP hneg hℓ).2.2
    have hu_W : facetNormal P F ∈ W := by
      have := facetNormal_mem_orthogonal_minimalFace hP hF hKF
      rwa [hspan_eq] at this
    change ⟪u, facetNormal P F⟫ = ⟪((orthProj W u : W) : E), ((⟨facetNormal P F, hu_W⟩ : W) : E)⟫
    rw [show ⟪((orthProj W u : W) : E), ((⟨facetNormal P F, hu_W⟩ : W) : E)⟫ =
      ⟪orthProj W u, ⟨facetNormal P F, hu_W⟩⟫ from rfl, inner_orthProj_left]
  have hclosed_star : ∀ ℓ ∈ starSet P p₀, ∀ z : P,
      dist ((ℓ.val : E) + (z : E)) (devMap P p₀) < t₀ →
      ∀ (ℓ' : DiscreteLattice P) (z' : P), gluedMk ℓ' z' = gluedMk ℓ z → ℓ' ∈ starSet P p₀ :=
    fun ℓ hℓ z hdist ↦ ((hρ₀ ℓ hℓ).1 z (lt_trans hdist ht₀_lt)).2
  have hopen : IsOpen (starOpenBall P p₀ t₀) := isOpen_starOpenBall hclosed_star
  have hmem : p₀ ∈ starOpenBall P p₀ t₀ := ⟨ℓ₀, ⟨x₀, rfl⟩, x₀, rfl, by simpa using ht₀⟩
  refine ⟨t₀, isLocalHomeomorphAt_of_starClosedBall_bijOn hP hneg ht₀ hopen hmem ⟨?_, ?_, ?_⟩⟩
  · rintro q ⟨_, _, _, _, hdist⟩
    exact hdist
  · rintro q₁ ⟨ℓ₁, hℓ₁, z₁, rfl, hdist₁⟩ q₂ ⟨ℓ₂, hℓ₂, z₂, rfl, _⟩ hdev
    let u : E := devMap P (gluedMk ℓ₁ z₁) - devMap P p₀
    have hu_norm : ‖u‖ ≤ t₀ := by simpa only [u, dist_eq_norm] using hdist₁
    have hu_lt : ‖u‖ < ρ₀ := lt_of_le_of_lt hu_norm ht₀_lt
    have hz₁_eq : (z₁ : E) = devMap P p₀ - (ℓ₁.val : E) + u := by
      simp [u, devMap_gluedMk]
    have hz₂_eq : (z₂ : E) = devMap P p₀ - (ℓ₂.val : E) + u := by
      have h1 : (ℓ₂.val : E) + (z₂ : E) = devMap P p₀ + u := by
        simpa [u, devMap_gluedMk] using hdev.symm
      rw [eq_sub_of_add_eq' h1]; abel
    let uW : W := orthProj W u
    by_cases huW : uW = 0
    · have hu_zero : ∀ ℓ ∈ starSet P p₀, ∀ F : Set E, Convex.IsFacet P F →
          Convex.minimalFace P (devMap P p₀ - (ℓ.val : E)) ⊆ F →
          ⟪u, facetNormal P F⟫ = 0 := by
        intro ℓ hℓ F hF hKF
        dsimp [uW] at huW
        rw [hu_proj u ℓ hℓ F hF hKF, huW, ZeroMemClass.coe_zero, inner_zero_left]
      have hP_all : ∀ ℓ ∈ starSet P p₀, devMap P p₀ - (ℓ.val : E) + u ∈ P := by
        intro ℓ hℓ
        have hdist_u : dist ((ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + u)) (devMap P p₀) < ρ₀ := by
          have : (ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + u) - devMap P p₀ = u := by abel
          rw [dist_eq_norm, this]; exact hu_lt
        rw [(hρ₀ ℓ hℓ).2 _ hdist_u]
        intro F hF hKF
        rw [add_sub_cancel_left, hu_zero ℓ hℓ F hF hKF]
      rcases hℓ₁ with ⟨x₁, hx₁⟩
      rcases hℓ₂ with ⟨x₂, hx₂⟩
      have hgen : Relation.EqvGen (FacetStep P) (ℓ₁, x₁) (ℓ₂, x₂) :=
        (gluedMk_eq_iff_eqvGen (a := (ℓ₁, x₁)) (b := (ℓ₂, x₂))).mp (hx₁.trans hx₂.symm)
      have hx₁_eq : (x₁ : E) = devMap P p₀ - (ℓ₁.val : E) + 0 := by
        dsimp [p₀]
        rw [← hx₁, devMap_gluedMk (P := P) ℓ₁ x₁]
        abel
      obtain ⟨_, _, haP, hbP, hglue⟩ := eqvGen_transport hP (fun ℓ hℓ ↦ (hρ₀ ℓ hℓ).1)
        (by simpa using hρ₀_pos) (fun ℓ hℓ F hF hKF _ ↦ hu_zero ℓ hℓ F hF hKF)
        (fun ℓ hℓ _ ↦ hP_all ℓ hℓ) ⟨x₁, hx₁⟩ hx₁_eq hgen
      have h1 : gluedMk ℓ₁ z₁ = gluedMk ℓ₁ ⟨devMap P p₀ - (ℓ₁.val : E) + u, haP⟩ :=
        congrArg (gluedMk ℓ₁) (Subtype.ext hz₁_eq)
      have h2 : gluedMk ℓ₂ z₂ = gluedMk ℓ₂ ⟨devMap P p₀ - (ℓ₂.val : E) + u, hbP⟩ :=
        congrArg (gluedMk ℓ₂) (Subtype.ext hz₂_eq)
      exact h1.trans (hglue.trans h2.symm)
    · let w : Metric.sphere (0 : W) 1 := ⟨‖uW‖⁻¹ • uW, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr huW)])⟩
      let v₁ : E := t₀ • ((w : W) : E)
      have hv₁_norm : ‖v₁‖ = t₀ := by
        rw [norm_smul, Real.norm_of_nonneg ht₀.le, sphere_coe_norm w, mul_one]
      have hv₁_lt : ‖v₁‖ < ρ₀ := hv₁_norm.symm ▸ ht₀_lt
      have hv₁_scale : ∀ ℓ ∈ starSet P p₀, ∀ F : Set E, Convex.IsFacet P F →
          Convex.minimalFace P (devMap P p₀ - (ℓ.val : E)) ⊆ F →
          ⟪u, facetNormal P F⟫ = (‖uW‖ / t₀) * ⟪v₁, facetNormal P F⟫ := by
        intro ℓ hℓ F hF hKF
        rw [hu_proj u ℓ hℓ F hF hKF]
        change ⟪(uW : E), facetNormal P F⟫ =
          (‖uW‖ / t₀) * ⟪t₀ • (‖uW‖⁻¹ • (uW : E)), facetNormal P F⟫
        rw [real_inner_smul_left, real_inner_smul_left]
        have hmul : (‖uW‖ / t₀) * t₀ * ‖uW‖⁻¹ = 1 := by
          field_simp [ht₀.ne', norm_ne_zero_iff.mpr huW]
        rw [← mul_assoc, ← mul_assoc, hmul, one_mul]
      have hscale_pos : 0 < ‖uW‖ / t₀ := div_pos (norm_pos_iff.mpr huW) ht₀
      have hv₁_of_P : ∀ ℓ ∈ starSet P p₀,
          devMap P p₀ - (ℓ.val : E) + u ∈ P → devMap P p₀ - (ℓ.val : E) + v₁ ∈ P := by
        intro ℓ hℓ huP
        have hdu : dist ((ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + u)) (devMap P p₀) < ρ₀ := by
          have : (ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + u) - devMap P p₀ = u := by abel
          rw [dist_eq_norm, this]; exact hu_lt
        have hdv : dist ((ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + v₁)) (devMap P p₀) < ρ₀ := by
          have : (ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + v₁) - devMap P p₀ = v₁ := by abel
          rw [dist_eq_norm, this]; exact hv₁_lt
        rw [(hρ₀ ℓ hℓ).2 _ hdv]
        intro F hF hKF
        have hle := ((hρ₀ ℓ hℓ).2 _ hdu).mp huP F hF hKF
        rw [add_sub_cancel_left, hv₁_scale ℓ hℓ F hF hKF] at hle
        rw [add_sub_cancel_left]
        exact nonpos_of_mul_nonpos_right hle hscale_pos
      have hP_of_v₁ : ∀ ℓ ∈ starSet P p₀,
          devMap P p₀ - (ℓ.val : E) + v₁ ∈ P → devMap P p₀ - (ℓ.val : E) + u ∈ P := by
        intro ℓ hℓ hvP
        have hdu : dist ((ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + u)) (devMap P p₀) < ρ₀ := by
          have : (ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + u) - devMap P p₀ = u := by abel
          rw [dist_eq_norm, this]; exact hu_lt
        have hdv : dist ((ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + v₁)) (devMap P p₀) < ρ₀ := by
          have : (ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + v₁) - devMap P p₀ = v₁ := by abel
          rw [dist_eq_norm, this]; exact hv₁_lt
        rw [(hρ₀ ℓ hℓ).2 _ hdu]
        intro F hF hKF
        have hle := ((hρ₀ ℓ hℓ).2 _ hdv).mp hvP F hF hKF
        rw [add_sub_cancel_left] at hle ⊢
        rw [hv₁_scale ℓ hℓ F hF hKF]
        exact mul_nonpos_of_nonneg_of_nonpos hscale_pos.le hle
      have hv₁_1 : devMap P p₀ - (ℓ₁.val : E) + v₁ ∈ P := hv₁_of_P ℓ₁ hℓ₁ (hz₁_eq ▸ z₁.property)
      have hv₁_2 : devMap P p₀ - (ℓ₂.val : E) + v₁ ∈ P := hv₁_of_P ℓ₂ hℓ₂ (hz₂_eq ▸ z₂.property)
      let z₁' : P := ⟨devMap P p₀ - (ℓ₁.val : E) + v₁, hv₁_1⟩
      let z₂' : P := ⟨devMap P p₀ - (ℓ₂.val : E) + v₁, hv₁_2⟩
      have hdev₁' : devMap P (gluedMk ℓ₁ z₁') = devMap P p₀ + t₀ • ((w : W) : E) := by
        rw [devMap_gluedMk]; change (ℓ₁.val : E) + (devMap P p₀ - (ℓ₁.val : E) + v₁) = _; abel
      have hdev₂' : devMap P (gluedMk ℓ₂ z₂') = devMap P p₀ + t₀ • ((w : W) : E) := by
        rw [devMap_gluedMk]; change (ℓ₂.val : E) + (devMap P p₀ - (ℓ₂.val : E) + v₁) = _; abel
      let s₁ : sphericalLinkSet P p₀ W t₀ := ⟨gluedMk ℓ₁ z₁',
        ⟨⟨ℓ₁, hℓ₁, z₁', rfl, by rw [hdev₁', dist_eq_norm, add_sub_cancel_left]; exact hv₁_norm.le⟩,
          w, hdev₁'⟩⟩
      let s₂ : sphericalLinkSet P p₀ W t₀ := ⟨gluedMk ℓ₂ z₂',
        ⟨⟨ℓ₂, hℓ₂, z₂', rfl, by rw [hdev₂', dist_eq_norm, add_sub_cancel_left]; exact hv₁_norm.le⟩,
          w, hdev₂'⟩⟩
      have hs_eq : s₁ = s₂ := hbij_link.1
        ((linkMap_eq_of_devMap_eq ht₀ s₁ hdev₁').trans (linkMap_eq_of_devMap_eq ht₀ s₂ hdev₂').symm)
      have hgen : Relation.EqvGen (FacetStep P) (ℓ₁, z₁') (ℓ₂, z₂') :=
        (gluedMk_eq_iff_eqvGen (a := (ℓ₁, z₁')) (b := (ℓ₂, z₂'))).mp (congrArg Subtype.val hs_eq)
      obtain ⟨_, _, haP, hbP, hglue⟩ := eqvGen_transport hP (fun ℓ hℓ ↦ (hρ₀ ℓ hℓ).1)
        hv₁_lt (fun ℓ hℓ F hF hKF h0 ↦ by rw [hv₁_scale ℓ hℓ F hF hKF, h0, mul_zero])
        hP_of_v₁ hℓ₁ rfl hgen
      have h1 : gluedMk ℓ₁ z₁ = gluedMk ℓ₁ ⟨devMap P p₀ - (ℓ₁.val : E) + u, haP⟩ :=
        congrArg (gluedMk ℓ₁) (Subtype.ext hz₁_eq)
      have h2 : gluedMk ℓ₂ z₂ = gluedMk ℓ₂ ⟨devMap P p₀ - (ℓ₂.val : E) + u, hbP⟩ :=
        congrArg (gluedMk ℓ₂) (Subtype.ext hz₂_eq)
      exact h1.trans (hglue.trans h2.symm)
  · intro y hy
    let u : E := y - devMap P p₀
    have hu_norm : ‖u‖ ≤ t₀ := by simpa only [u, Metric.mem_closedBall, dist_eq_norm] using hy
    have hu_lt : ‖u‖ < ρ₀ := lt_of_le_of_lt hu_norm ht₀_lt
    let uW : W := orthProj W u
    by_cases huW : uW = 0
    · have huP : (x₀ : E) + u ∈ P := by
        have hx₀_eq : devMap P p₀ - (ℓ₀.val : E) = (x₀ : E) := by
          rw [devMap_gluedMk, add_sub_cancel_left]
        have hdu : dist ((ℓ₀.val : E) + ((x₀ : E) + u)) (devMap P p₀) < ρ₀ := by
          have : (ℓ₀.val : E) + ((x₀ : E) + u) - devMap P p₀ = u := by
            rw [devMap_gluedMk]; abel
          rw [dist_eq_norm, this]; exact hu_lt
        rw [(hρ₀ ℓ₀ ⟨x₀, rfl⟩).2 _ hdu]
        intro F hF hKF
        dsimp [uW] at huW
        rw [hx₀_eq, add_sub_cancel_left, hu_proj u ℓ₀ ⟨x₀, rfl⟩ F hF hKF, huW,
          ZeroMemClass.coe_zero, inner_zero_left]
      let q : GluedComplex P := gluedMk ℓ₀ ⟨(x₀ : E) + u, huP⟩
      have hdev : devMap P q = y := by
        rw [devMap_gluedMk]
        dsimp [u, p₀]
        rw [devMap_gluedMk (P := P) ℓ₀ x₀]
        abel
      exact ⟨q, ⟨ℓ₀, ⟨x₀, rfl⟩, ⟨(x₀ : E) + u, huP⟩, rfl, by simpa [hdev] using hy⟩, hdev⟩
    · let w : Metric.sphere (0 : W) 1 := ⟨‖uW‖⁻¹ • uW, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr huW)])⟩
      obtain ⟨s, hs⟩ := hbij_link.2 w
      have hdev_s : devMap P s.val = devMap P p₀ + t₀ • ((w : W) : E) :=
        hs ▸ devMap_eq_of_linkMap ht₀ s
      rcases s.property.1 with ⟨ℓ, hℓ, z', hsz', _⟩
      have hz'_eq : (z' : E) = devMap P p₀ - (ℓ.val : E) + t₀ • ((w : W) : E) := by
        have h1 : (ℓ.val : E) + (z' : E) = devMap P p₀ + t₀ • ((w : W) : E) := by
          simpa [← hsz', devMap_gluedMk] using hdev_s
        rw [eq_sub_of_add_eq' h1]; abel
      have hdu : dist ((ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + u)) (devMap P p₀) < ρ₀ := by
        have : (ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + u) - devMap P p₀ = u := by abel
        rw [dist_eq_norm, this]; exact hu_lt
      have hdv : dist ((ℓ.val : E) + (z' : E)) (devMap P p₀) < ρ₀ := by
        rw [← devMap_gluedMk, hsz', hdev_s, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht₀.le, sphere_coe_norm w, mul_one]
        exact ht₀_lt
      have hscale_pos : 0 < ‖uW‖ / t₀ := div_pos (norm_pos_iff.mpr huW) ht₀
      have huP : devMap P p₀ - (ℓ.val : E) + u ∈ P := by
        rw [(hρ₀ ℓ hℓ).2 _ hdu]
        intro F hF hKF
        have hle := ((hρ₀ ℓ hℓ).2 _ hdv).mp z'.property F hF hKF
        rw [hz'_eq, add_sub_cancel_left] at hle
        rw [add_sub_cancel_left, hu_proj u ℓ hℓ F hF hKF]
        have hinner_eq : ⟪(uW : E), facetNormal P F⟫ =
            (‖uW‖ / t₀) * ⟪t₀ • ((w : W) : E), facetNormal P F⟫ := by
          change ⟪(uW : E), facetNormal P F⟫ =
            (‖uW‖ / t₀) * ⟪t₀ • (‖uW‖⁻¹ • (uW : E)), facetNormal P F⟫
          rw [real_inner_smul_left, real_inner_smul_left]
          have hmul : (‖uW‖ / t₀) * t₀ * ‖uW‖⁻¹ = 1 := by
            field_simp [ht₀.ne', norm_ne_zero_iff.mpr huW]
          rw [← mul_assoc, ← mul_assoc, hmul, one_mul]
        rw [hinner_eq]
        exact mul_nonpos_of_nonneg_of_nonpos hscale_pos.le hle
      let q : GluedComplex P := gluedMk ℓ ⟨devMap P p₀ - (ℓ.val : E) + u, huP⟩
      have hdev : devMap P q = y := by
        rw [devMap_gluedMk]
        change (ℓ.val : E) + (devMap P p₀ - (ℓ.val : E) + (y - devMap P p₀)) = y
        abel
      exact ⟨q, ⟨ℓ, hℓ, ⟨devMap P p₀ - (ℓ.val : E) + u, huP⟩, rfl, by simpa [hdev] using hy⟩, hdev⟩

end CodimGeThreeUpgrade

/-! ### 5. Strong Induction and Global Bijectivity of `devMap` -/

section GlobalBijectivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma codim_cases {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (ℓ : DiscreteLattice P) (x : P)
    (hIH : ∀ (ℓ' : DiscreteLattice P) (x' : P),
      Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x' : E)))ᗮ <
          Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x : E)))ᗮ →
        ∃ ε : ℝ, IsLocalHomeomorphAt (devMap P) (gluedMk ℓ' x') ε) :
    ∃ ε : ℝ, IsLocalHomeomorphAt (devMap P) (gluedMk ℓ x) ε := by
  let K := Convex.minimalFace P (x : E)
  have hK_face : Convex.IsFace P K := Convex.isFace_minimalFace hP.isPolytope x.property
  have hK_ne : K.Nonempty := Convex.minimalFace_nonempty P (x : E)
  have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    rw [vectorSpan_polytope_eq_top hP.nonempty_interior, finrank_top]
  have hcomp := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ K)
  rcases h012 : Module.finrank ℝ (vectorSpan ℝ K)ᗮ with _ | _ | _ | m
  · have hKP : K = P := by
      by_contra hne
      obtain ⟨F, hF, hKF⟩ := Convex.exists_isFacet_superset hP.isPolytope hK_face hK_ne hne
      have hle : Module.finrank ℝ (vectorSpan ℝ K) ≤ Module.finrank ℝ (vectorSpan ℝ F) :=
        Submodule.finrank_mono (vectorSpan_mono ℝ hKF)
      have hFdim := hF.finrank_vectorSpan
      rw [hdimP] at hFdim
      omega
    have hx_int : (x : E) ∈ interior P := by
      rw [mem_interior_iff_forall_facetNormal_lt hP.isPolytope hP.nonempty_interior]
      intro F hF
      have hle := (mem_polytope_iff_forall_facetNormal hP.isPolytope hP.nonempty_interior).mp
        x.property F hF
      refine lt_of_le_of_ne hle fun heq ↦ hF.ne (Subset.antisymm hF.isFace.subset ?_)
      rw [← hKP]
      exact Convex.minimalFace_subset hF.isFace
        ((mem_facet_iff_inner_eq hP.isPolytope hP.nonempty_interior hF x.property).mpr heq)
    exact isLocalHomeomorphAt_of_codim_zero hP hneg ℓ x hx_int
  · have hK_fac : Convex.IsFacet P K := by
      rw [Convex.isFacet_iff_finrank_vectorSpan]
      refine ⟨hK_face, hK_ne, ?_⟩
      rw [hdimP]
      omega
    exact isLocalHomeomorphAt_of_codim_one hP hneg ℓ x hK_fac
  · have hK_sub : Convex.IsSubfacet P K := by
      refine ⟨hK_face, hK_ne, ?_⟩
      rw [Convex.affineDim_def, Convex.affineDim_def, hdimP]
      omega
    exact isLocalHomeomorphAt_of_codim_two hP hneg ℓ x hK_sub
  · refine isLocalHomeomorphAt_of_codim_ge_three hP hneg ℓ x (by dsimp [K] at h012; omega)
      fun ℓ' x' hlt ↦ ?_
    have hcomp' := Submodule.finrank_add_finrank_orthogonal
      (vectorSpan ℝ (Convex.minimalFace P (x' : E)))
    dsimp [K] at hcomp
    exact hIH ℓ' x' (by omega)

/-- **Local homeomorphism theorem for the developing map**: for every centered parallelohedron
`P` (`-P = P`), `devMap P : GluedComplex P → E` is a local homeomorphism at every point of
`GluedComplex P`. -/
theorem isLocalHomeomorphAt_devMap {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) (p : GluedComplex P) :
    ∃ ε : ℝ, IsLocalHomeomorphAt (devMap P) p ε := by
  have hstrong : ∀ (k : ℕ) (ℓ : DiscreteLattice P) (x : P),
      Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P (x : E)))ᗮ = k →
      ∃ ε : ℝ, IsLocalHomeomorphAt (devMap P) (gluedMk ℓ x) ε := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro ℓ x hk
      exact codim_cases hP hneg ℓ x fun ℓ' x' hlt ↦
        ih _ (hk ▸ hlt) ℓ' x' rfl
  refine GluedComplex.ind (motive := fun q ↦ ∃ ε : ℝ, IsLocalHomeomorphAt (devMap P) q ε)
    (fun ℓ x ↦ hstrong _ ℓ x rfl) p

/-- **Uniform local homeomorphism theorem for the developing map**: for every centered
parallelohedron `P`, `devMap P : GluedComplex P → E` is a uniform local homeomorphism at some
positive scale `ε > 0`. -/
theorem exists_isUniformLocalHomeomorph_devMap {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) :
    ∃ ε : ℝ, IsUniformLocalHomeomorph (devMap P) ε := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isPolytope.isCompact
  let K : Set (GluedComplex P) := (fun x : P ↦ gluedMk (0 : DiscreteLattice P) x) '' Set.univ
  have hK : IsCompact K := isCompact_univ.image (continuous_gluedMk_right 0)
  refine isUniformLocalHomeomorph_of_compact_equivariant (continuous_devMap P) hK
    (fun p _ ↦ isLocalHomeomorphAt_devMap hP hneg p) ?_
  refine GluedComplex.ind (motive := fun q ↦
    ∃ (φ : GluedComplex P ≃ₜ GluedComplex P) (ψ : E ≃ᵢ E),
      φ q ∈ K ∧ ∀ x : GluedComplex P, devMap P (φ x) = ψ (devMap P x)) (fun ℓ x ↦ ?_)
  refine ⟨gluedTranslate P (-ℓ), IsometryEquiv.vaddConst (-(ℓ.val : E)),
    ⟨x, Set.mem_univ _, by simp⟩, fun q ↦ ?_⟩
  rw [devMap_gluedTranslate, DiscreteLattice.val_neg, Submodule.coe_neg,
    IsometryEquiv.vaddConst_apply, vadd_eq_add, add_comm]

/-- **Global bijectivity of the developing map**: for every centered parallelohedron `P` (`-P = P`)
in a finite-dimensional real inner product space `E`, `devMap P : GluedComplex P → E` is a
bijection. -/
theorem devMap_bijective {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) :
    Function.Bijective (devMap P) := by
  have : T2Space (GluedComplex P) := t2Space_gluedComplex hP hneg
  have : PathConnectedSpace (GluedComplex P) := pathConnectedSpace_gluedComplex hP hneg
  obtain ⟨ε, hε⟩ := exists_isUniformLocalHomeomorph_devMap hP hneg
  exact bijective_of_isUniformLocalHomeomorph hε (isSimplyConnectedPath_of_normedSpace E)

end GlobalBijectivity

/-! ### 6. Sanity Witnesses -/

example (P : Set (EuclideanSpace ℝ (Fin 3))) (p₀ : GluedComplex P)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (t₀ : ℝ) :
    sphericalLinkSet P p₀ W t₀ ⊆ starClosedBall P p₀ t₀ :=
  fun _ hq ↦ hq.1

example (P : Set (EuclideanSpace ℝ (Fin 3)))
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) :
    Function.Bijective (devMap P) :=
  devMap_bijective hP hneg

end PaperLib.Geometry.Convex.Parallelohedron
