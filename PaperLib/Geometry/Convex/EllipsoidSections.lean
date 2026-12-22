module

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.MinkowskiNorm
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Analysis.InnerProductSpace.OfNorm

/-!
# Characterization of Ellipsoids by Two-Dimensional Affine Sections

This module proves the classical Brunn–Jordan–von Neumann characterization of ellipsoids via
two-dimensional affine sections: if $K \subseteq E$ is a full-dimensional convex body in a
finite-dimensional real inner product space $E$ with $\dim_{\mathbb{R}} E \ge 2$ such that every
two-dimensional affine section of $K$ through an interior point $p \in \mathrm{int}(K)$ is a planar
ellipsoid, then $K$ itself is an ellipsoid.

## Main declarations

- **Affine sections**: `Convex.twoDimAffineSection`,
  `Convex.twoDimAffineSection_def`, `Convex.mem_twoDimAffineSection_iff`,
  `Convex.IsConvexBody.twoDimAffineSection`, `Convex.IsConvexBody.frontier_twoDimAffineSection`,
  `Convex.IsEllipsoid.twoDimAffineSection`.
- **Central symmetry from planar ellipsoid sections**:
  `Convex.IsConvexBody.exists_center_symmetric_of_forall_twoDim_section`.
- **Ellipsoid characterization**:
  `Convex.isEllipsoid_of_forall_twoDim_affine_section`,
  `Convex.isEllipsoid_of_forall_twoDim_affineSubspace_inter`.
- **Concrete examples**: `Convex.forall_twoDim_affine_section_isEllipsoid_closedBall_three`,
  `Convex.isEllipsoid_closedBall_three_of_sections`,
  `Convex.not_forall_twoDim_affine_section_isEllipsoid_symmUnitCube_three`,
  `Convex.not_isEllipsoid_symmUnitCube_three`.

## References

* Mark Agranovsky, *Domains with radical-polynomial X-ray transform*, arXiv:2102.12275 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### Affine sections of convex bodies and ellipsoids -/

section AffineSections

/-- The affine section of `K : Set E` through `p : E` parallel to a linear subspace
`W : Submodule ℝ E`, regarded as a subset `{w : W | p + (w : E) ∈ K}` of `W`. -/
@[expose] def twoDimAffineSection {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) (p : E) (W : Submodule ℝ E) : Set W :=
  {w : W | p + (w : E) ∈ K}

/-- Definitional equality for `Convex.twoDimAffineSection`. -/
theorem twoDimAffineSection_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) (p : E) (W : Submodule ℝ E) :
    twoDimAffineSection K p W = {w : W | p + (w : E) ∈ K} :=
  rfl

/-- Membership characterization for `Convex.twoDimAffineSection`. -/
@[simp, grind =]
theorem mem_twoDimAffineSection_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {p : E} {W : Submodule ℝ E} {w : W} :
    w ∈ twoDimAffineSection K p W ↔ p + (w : E) ∈ K :=
  Iff.rfl

/-- Every affine section of a convex body through an interior point is a convex body in the
subspace `W`. -/
theorem IsConvexBody.twoDimAffineSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K) {p : E} (hp : p ∈ interior K)
    (W : Submodule ℝ E) : IsConvexBody (Convex.twoDimAffineSection K p W) := by
  let f : W → E := fun w ↦ p + (w : E)
  have hf_cont : Continuous f := continuous_const.add continuous_subtypeVal
  have hpre : Convex.twoDimAffineSection K p W = f ⁻¹' K := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    rw [mem_twoDimAffineSection_iff] at hw₁ hw₂ ⊢
    have hcomb : p + ((a • w₁ + b • w₂ : W) : E) =
        a • (p + (w₁ : E)) + b • (p + (w₂ : E)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
      calc p + (a • (w₁ : E) + b • (w₂ : E))
          = (a + b) • p + (a • (w₁ : E) + b • (w₂ : E)) := by rw [hab, one_smul]
        _ = (a • p + a • (w₁ : E)) + (b • p + b • (w₂ : E)) := by rw [add_smul]; abel
    rw [hcomb]
    exact hK.convex hw₁ hw₂ ha hb hab
  · have hf_emb : IsClosedEmbedding f :=
      (Homeomorph.addLeft p).isClosedEmbedding.comp
        (W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal)
    exact hpre ▸ hf_emb.isCompact_preimage hK.isCompact
  · refine ⟨0, mem_interior.mpr ⟨f ⁻¹' interior K, ?_, isOpen_interior.preimage hf_cont, ?_⟩⟩
    · intro w hw
      change f w ∈ K
      exact interior_subset hw
    · simpa [f] using hp

/-- The frontier of an affine section through an interior point coincides with the intersection of
the affine slice and the frontier of `K`. -/
theorem IsConvexBody.frontier_twoDimAffineSection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    {p : E} (hp : p ∈ interior K) (W : Submodule ℝ E) {w : W} :
    w ∈ frontier (Convex.twoDimAffineSection K p W) ↔ p + (w : E) ∈ frontier K := by
  let S : Set W := Convex.twoDimAffineSection K p W
  have hS : IsConvexBody S := Convex.IsConvexBody.twoDimAffineSection hK hp W
  rw [frontier, hS.isClosed.closure_eq, frontier, hK.isClosed.closure_eq, Set.mem_sdiff,
    Set.mem_sdiff, mem_twoDimAffineSection_iff]
  have hint : w ∈ interior S ↔ p + (w : E) ∈ interior K := by
    constructor
    · intro hw
      have hnhds : S ∈ 𝓝 w := mem_interior_iff_mem_nhds.mp hw
      have hg_cont : Continuous fun t : ℝ ↦ (1 + t) • w :=
        (continuous_const.add continuous_id).smul continuous_const
      have hpre : (fun t : ℝ ↦ (1 + t) • w) ⁻¹' S ∈ 𝓝 (0 : ℝ) :=
        hg_cont.continuousAt.preimage_mem_nhds (by simpa using hnhds)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
      set ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ_pos
      have hmem_ball : ε ∈ ball (0 : ℝ) δ := by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hε_pos.le]
        dsimp only [ε]
        linarith
      have hmem_S : (1 + ε) • w ∈ S := hδ_sub hmem_ball
      have hq : p + (((1 + ε) • w : W) : E) ∈ K := mem_twoDimAffineSection_iff.mp hmem_S
      set a : ℝ := ε / (1 + ε)
      set b : ℝ := 1 / (1 + ε)
      have h1ε : 0 < 1 + ε := by linarith
      have ha : 0 < a := div_pos hε_pos h1ε
      have hb : 0 ≤ b := (div_pos zero_lt_one h1ε).le
      have hab : a + b = 1 := by
        dsimp only [a, b]
        field_simp
        ring
      have hcomb : a • p + b • (p + (((1 + ε) • w : W) : E)) = p + (w : E) := by
        simp only [Submodule.coe_smul, smul_add, smul_smul]
        have h1 : a + b = 1 := hab
        have h2 : b * (1 + ε) = 1 := by
          dsimp only [b]
          field_simp
        calc a • p + (b • p + (b * (1 + ε)) • (w : E))
            = (a + b) • p + (b * (1 + ε)) • (w : E) := by rw [add_smul]; abel
          _ = p + (w : E) := by rw [h1, one_smul, h2, one_smul]
      rw [← hcomb]
      exact hK.convex.combo_interior_self_mem_interior hp hq ha hb hab
    · intro hpw
      let f : W → E := fun u ↦ p + (u : E)
      have hf_cont : Continuous f := continuous_const.add continuous_subtypeVal
      refine mem_interior.mpr ⟨f ⁻¹' interior K, fun _ hu ↦ ?_,
        isOpen_interior.preimage hf_cont, hpw⟩
      change _ ∈ Convex.twoDimAffineSection K p W
      rw [mem_twoDimAffineSection_iff]
      exact interior_subset hu
  exact and_congr Iff.rfl (not_congr hint)

/-- Every affine section of an ellipsoid through an interior point in a finite-dimensional real
inner product space is an ellipsoid in the subspace `W`. -/
theorem IsEllipsoid.twoDimAffineSection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsEllipsoid K)
    {p : E} (hp : p ∈ interior K) (W : Submodule ℝ E) :
    IsEllipsoid (Convex.twoDimAffineSection K p W) := by
  obtain ⟨e, rfl⟩ := isEllipsoid_iff.mp hK
  let q : E := e.symm p
  have hq_norm : ‖q‖ < 1 := by
    rcases subsingleton_or_nontrivial E with hsub | _
    · have hq0 : q = 0 := Subsingleton.elim q 0
      simp [hq0]
    · let he_homeo : E ≃ₜ E := e.toContinuousAffineEquiv.toHomeomorph
      have hp_int : p ∈ interior (he_homeo '' closedBall (0 : E) 1) := hp
      rw [← he_homeo.image_interior (closedBall (0 : E) 1)] at hp_int
      obtain ⟨z, hz, hzp⟩ := hp_int
      have hzq : z = q := by
        dsimp only [q]
        rw [← hzp]
        exact (e.symm_apply_apply z).symm
      rw [hzq, interior_closedBall' (0 : E) 1, mem_ball_zero_iff] at hz
      exact hz
  let L : W →ₗ[ℝ] E := (e.symm.linear : E →ₗ[ℝ] E).comp W.subtype
  have hL_inj : Function.Injective L :=
    e.symm.linear.injective.comp Subtype.coe_injective
  let U : Submodule ℝ E := LinearMap.range L
  let Leq : W ≃ₗ[ℝ] U := LinearEquiv.ofInjective L hL_inj
  have hfin : Module.finrank ℝ W = Module.finrank ℝ U := Leq.finrank_eq
  let qU : U := U.orthogonalProjectionOnto q
  let qPerp : E := q - (qU : E)
  have hqPerp_mem : qPerp ∈ Uᗮ := U.sub_starProjection_mem_orthogonal q
  have hq_sq : ‖(qU : E)‖ ^ 2 + ‖qPerp‖ ^ 2 = ‖q‖ ^ 2 := by
    have h := U.norm_sq_eq_add_norm_sq_starProjection q
    rw [U.starProjection_orthogonal_val q] at h
    change ‖q‖ ^ 2 = ‖(qU : E)‖ ^ 2 + ‖qPerp‖ ^ 2 at h
    exact h.symm
  have hr_sq_pos : 0 < 1 - ‖qPerp‖ ^ 2 := by
    nlinarith [sq_nonneg ‖(qU : E)‖, sq_nonneg ‖q‖, norm_nonneg q]
  let r : ℝ := √(1 - ‖qPerp‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_sq : r ^ 2 = 1 - ‖qPerp‖ ^ 2 := Real.sq_sqrt hr_sq_pos.le
  let w₀ : W := Leq.symm (-qU)
  have hLw₀ : L w₀ = -(qU : E) := by
    have h := Leq.apply_symm_apply (-qU)
    exact congrArg Subtype.val h
  let bW := stdOrthonormalBasis ℝ W
  let bU := stdOrthonormalBasis ℝ U
  let Φ : W ≃ₗᵢ[ℝ] U := bW.equiv bU (finCongr hfin)
  let M : W ≃ₗ[ℝ] W := Leq.trans Φ.symm.toLinearEquiv
  have hM_norm (w : W) : ‖M w‖ = ‖L w‖ := by
    change ‖Φ.symm (Leq w)‖ = ‖L w‖
    rw [Φ.symm.norm_map]
    rfl
  let fLin : W ≃ₗ[ℝ] W :=
    { toFun := fun x ↦ r • M.symm x
      invFun := fun y ↦ r⁻¹ • M y
      left_inv := fun x ↦ by
        simp [smul_smul, hr_pos.ne']
      right_inv := fun y ↦ by
        simp [smul_smul, hr_pos.ne']
      map_add' := fun x y ↦ by simp [smul_add]
      map_smul' := fun c x ↦ by simp [smul_comm r c] }
  let f : W ≃ᵃ[ℝ] W :=
    fLin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ W w₀)
  refine ⟨f, ?_⟩
  ext w
  rw [mem_twoDimAffineSection_iff]
  have hf_mem : w ∈ f '' closedBall (0 : W) 1 ↔ ‖r⁻¹ • M (w - w₀)‖ ≤ 1 := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have hfx : f x - w₀ = r • M.symm x := by
        change (w₀ + r • M.symm x) - w₀ = r • M.symm x
        abel
      rw [hfx, map_smul, M.apply_symm_apply, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      exact hx'
    · intro hw
      refine ⟨r⁻¹ • M (w - w₀), mem_closedBall_zero_iff.mpr hw, ?_⟩
      change w₀ + r • M.symm (r⁻¹ • M (w - w₀)) = w
      rw [map_smul, M.symm_apply_apply, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      abel
  have hnorm_iff : ‖r⁻¹ • M (w - w₀)‖ ≤ 1 ↔ ‖L (w - w₀)‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hM_norm,
      inv_mul_le_one₀ hr_pos]
  have hLw_eq : e.symm (p + (w : E)) = L (w - w₀) + qPerp := by
    have hmap : e.symm (p + (w : E)) = e.symm.linear (w : E) + q := by
      have hv := e.symm.map_vadd p (w : E)
      simpa [q, vadd_eq_add, add_comm] using hv
    have hsub : L (w - w₀) = e.symm.linear (w : E) + (qU : E) := by
      rw [map_sub, hLw₀]
      change e.symm.linear (w : E) - -(qU : E) = e.symm.linear (w : E) + (qU : E)
      abel
    rw [hmap, hsub]
    dsimp only [qPerp]
    abel
  have hpyth : ‖L (w - w₀) + qPerp‖ ^ 2 = ‖L (w - w₀)‖ ^ 2 + ‖qPerp‖ ^ 2 := by
    have horth : ⟪L (w - w₀), qPerp⟫_ℝ = 0 := by
      have hmem : L (w - w₀) ∈ U := ⟨w - w₀, rfl⟩
      exact (Submodule.mem_orthogonal U qPerp).mp hqPerp_mem (L (w - w₀)) hmem
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hmem_K : p + (w : E) ∈ e '' closedBall (0 : E) 1 ↔ ‖L (w - w₀)‖ ≤ r := by
    have himg : p + (w : E) ∈ e '' closedBall (0 : E) 1 ↔
        ‖e.symm (p + (w : E))‖ ≤ 1 := by
      constructor
      · rintro ⟨z, hz, hz_eq⟩
        rw [← hz_eq, e.symm_apply_apply]
        exact mem_closedBall_zero_iff.mp hz
      · intro hz
        refine ⟨e.symm (p + (w : E)), mem_closedBall_zero_iff.mpr hz, e.apply_symm_apply _⟩
    rw [himg, hLw_eq]
    have hsq1 : ‖L (w - w₀) + qPerp‖ ≤ 1 ↔ ‖L (w - w₀) + qPerp‖ ^ 2 ≤ 1 := by
      constructor
      · intro h; nlinarith [norm_nonneg (L (w - w₀) + qPerp)]
      · intro h; nlinarith [norm_nonneg (L (w - w₀) + qPerp)]
    have hsq2 : ‖L (w - w₀)‖ ≤ r ↔ ‖L (w - w₀)‖ ^ 2 ≤ r ^ 2 := by
      constructor
      · intro h; nlinarith [norm_nonneg (L (w - w₀)), hr_pos]
      · intro h; nlinarith [norm_nonneg (L (w - w₀)), hr_pos]
    rw [hsq1, hsq2, hpyth, hr_sq]
    constructor <;> intro h <;> linarith
  exact (hf_mem.trans (hnorm_iff.trans hmem_K.symm)).symm

end AffineSections

/-! ### Central symmetry from two-dimensional ellipsoid sections -/

section CentralSymmetry

private def chordSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) (y : (Submodule.span ℝ {u})ᗮ) : Set ℝ :=
  {t : ℝ | (y : E) + t • u ∈ K}

private def chordDom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) : Set (Submodule.span ℝ {u})ᗮ :=
  {y | ∃ t : ℝ, (y : E) + t • u ∈ interior K}

private noncomputable def chordMid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) (y : (Submodule.span ℝ {u})ᗮ) : ℝ :=
  (sInf (chordSet K u y) + sSup (chordSet K u y)) / 2

private theorem zero_mem_chordDom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (h0 : (0 : E) ∈ interior K) (u : E) :
    (0 : (Submodule.span ℝ {u})ᗮ) ∈ chordDom K u :=
  ⟨0, by simpa using h0⟩

private theorem isOpen_chordDom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) : IsOpen (chordDom K u) := by
  have heq : chordDom K u =
      ⋃ t : ℝ, (fun y : (Submodule.span ℝ {u})ᗮ ↦ (y : E) + t • u) ⁻¹' interior K := by
    ext y
    simp [chordDom]
  rw [heq]
  exact isOpen_iUnion fun t ↦
    isOpen_interior.preimage (continuous_subtypeVal.add continuous_const)

private theorem convex_chordDom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (u : E) : Convex ℝ (chordDom K u) := by
  rintro y₁ ⟨t₁, ht₁⟩ y₂ ⟨t₂, ht₂⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, ?_⟩
  have hcomb : ((a • y₁ + b • y₂ : (Submodule.span ℝ {u})ᗮ) : E) + (a * t₁ + b * t₂) • u =
      a • ((y₁ : E) + t₁ • u) + b • ((y₂ : E) + t₂ • u) := by
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, add_smul, smul_smul]
    abel
  rw [hcomb]
  exact hK.interior ht₁ ht₂ ha hb hab

private theorem convex_chordSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (u : E) (y : (Submodule.span ℝ {u})ᗮ) :
    Convex ℝ (chordSet K u y) := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  change (y : E) + (a * t₁ + b * t₂) • u ∈ K
  have hcomb : (y : E) + (a * t₁ + b * t₂) • u =
      a • ((y : E) + t₁ • u) + b • ((y : E) + t₂ • u) := by
    calc (y : E) + (a * t₁ + b * t₂) • u
        = (a + b) • (y : E) + (a * t₁ + b * t₂) • u := by rw [hab, one_smul]
      _ = a • ((y : E) + t₁ • u) + b • ((y : E) + t₂ • u) := by
          simp only [smul_add, add_smul, smul_smul]; abel
  rw [hcomb]
  exact hK ht₁ ht₂ ha hb hab

private theorem isCompact_chordSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {u : E} (hu : u ≠ 0)
    (y : (Submodule.span ℝ {u})ᗮ) : IsCompact (chordSet K u y) := by
  have hclosed : IsClosed (chordSet K u y) := by
    have hg : Continuous fun t : ℝ ↦ (y : E) + t • u :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hK.isClosed.preimage hg
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set C : ℝ := (R + ‖(y : E)‖) / ‖u‖
  have hsub : chordSet K u y ⊆ Icc (-C) C := by
    intro t ht
    have hmem : ‖(y : E) + t • u‖ ≤ R := mem_closedBall_zero_iff.mp (hR ht)
    have htu : |t| * ‖u‖ ≤ R + ‖(y : E)‖ := by
      have h1 : ‖t • u‖ = |t| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      have h2 : ‖t • u‖ ≤ ‖(y : E) + t • u‖ + ‖(y : E)‖ := by
        calc ‖t • u‖ = ‖((y : E) + t • u) - (y : E)‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖(y : E) + t • u‖ + ‖(y : E)‖ := norm_sub_le _ _
      linarith
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have habs : |t| ≤ C := (le_div_iff₀ hu_pos).mpr htu
    exact abs_le.mp habs
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private theorem chordSet_eq_Icc_of_mem_chordDom {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsConvexBody K) {u : E} (hu : u ≠ 0)
    {y : (Submodule.span ℝ {u})ᗮ} (hy : y ∈ chordDom K u) :
    (chordSet K u y).Nonempty ∧ BddBelow (chordSet K u y) ∧ BddAbove (chordSet K u y) ∧
      sInf (chordSet K u y) < sSup (chordSet K u y) ∧
      chordSet K u y = Icc (sInf (chordSet K u y)) (sSup (chordSet K u y)) := by
  obtain ⟨t₀, ht₀⟩ := hy
  have hcomp : IsCompact (chordSet K u y) := isCompact_chordSet hK hu y
  have hne : (chordSet K u y).Nonempty := ⟨t₀, by
    change (y : E) + t₀ • u ∈ K
    exact interior_subset ht₀⟩
  have hbb : BddBelow (chordSet K u y) := hcomp.bddBelow
  have hba : BddAbove (chordSet K u y) := hcomp.bddAbove
  have hg : Continuous fun t : ℝ ↦ (y : E) + t • u :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre_nhds : (fun t : ℝ ↦ (y : E) + t • u) ⁻¹' interior K ∈ 𝓝 t₀ :=
    hg.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ht₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  have hleft : t₀ - δ / 2 ∈ chordSet K u y := by
    change (y : E) + (t₀ - δ / 2) • u ∈ K
    apply interior_subset
    apply hδ
    rw [mem_ball, Real.dist_eq, show (t₀ - δ / 2) - t₀ = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ_pos)]
    linarith
  have hright : t₀ + δ / 2 ∈ chordSet K u y := by
    change (y : E) + (t₀ + δ / 2) • u ∈ K
    apply interior_subset
    apply hδ
    rw [mem_ball, Real.dist_eq, show (t₀ + δ / 2) - t₀ = δ / 2 by ring,
      abs_of_pos (half_pos hδ_pos)]
    linarith
  have ha_le : sInf (chordSet K u y) ≤ t₀ - δ / 2 := csInf_le hbb hleft
  have hb_ge : t₀ + δ / 2 ≤ sSup (chordSet K u y) := le_csSup hba hright
  have hab_lt : sInf (chordSet K u y) < sSup (chordSet K u y) := by linarith
  have ha_mem : sInf (chordSet K u y) ∈ chordSet K u y := hcomp.isClosed.csInf_mem hne hbb
  have hb_mem : sSup (chordSet K u y) ∈ chordSet K u y := hcomp.isClosed.csSup_mem hne hba
  have heq : chordSet K u y = Icc (sInf (chordSet K u y)) (sSup (chordSet K u y)) := by
    ext t
    exact ⟨fun ht ↦ ⟨csInf_le hbb ht, le_csSup hba ht⟩, fun ht ↦
      (convex_iff_ordConnected.mp (convex_chordSet hK.convex u y)).out ha_mem hb_mem ht⟩
  exact ⟨hne, hbb, hba, hab_lt, heq⟩

private theorem mid_mem_interior_of_mem_chordDom {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsConvexBody K) {u : E} (hu : u ≠ 0)
    {y : (Submodule.span ℝ {u})ᗮ} (hy : y ∈ chordDom K u) :
    (y : E) + chordMid K u y • u ∈ interior K := by
  obtain ⟨t₀, ht₀⟩ := hy
  obtain ⟨hne, hbb, hba, _, _⟩ :=
    chordSet_eq_Icc_of_mem_chordDom hK hu ⟨t₀, ht₀⟩
  have hcomp := isCompact_chordSet hK hu y
  set a : ℝ := sInf (chordSet K u y)
  set b : ℝ := sSup (chordSet K u y)
  set m : ℝ := (a + b) / 2
  have ha_mem : (y : E) + a • u ∈ K := hcomp.isClosed.csInf_mem hne hbb
  have hb_mem : (y : E) + b • u ∈ K := hcomp.isClosed.csSup_mem hne hba
  have ht₀_mem : t₀ ∈ chordSet K u y := by
    change (y : E) + t₀ • u ∈ K
    exact interior_subset ht₀
  have ha_le : a ≤ t₀ := csInf_le hbb ht₀_mem
  have ht₀_le : t₀ ≤ b := le_csSup hba ht₀_mem
  rcases lt_trichotomy m t₀ with hlt | heqm | hgt
  · have ha_lt : a < t₀ := by
      dsimp only [m] at hlt
      linarith
    have hm_gt : a < m := by
      dsimp only [m]
      linarith
    set α : ℝ := (t₀ - m) / (t₀ - a)
    set β : ℝ := (m - a) / (t₀ - a)
    have hα : 0 ≤ α := (div_pos (sub_pos.mpr hlt) (sub_pos.mpr ha_lt)).le
    have hβ : 0 < β := div_pos (sub_pos.mpr hm_gt) (sub_pos.mpr ha_lt)
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp; ring
    have hcomb : (y : E) + m • u =
        α • ((y : E) + a • u) + β • ((y : E) + t₀ • u) := by
      have hm_eq : α * a + β * t₀ = m := by dsimp only [α, β]; field_simp; ring
      calc (y : E) + m • u
          = (α + β) • (y : E) + (α * a + β * t₀) • u := by rw [hαβ, one_smul, hm_eq]
        _ = α • ((y : E) + a • u) + β • ((y : E) + t₀ • u) := by
            simp only [smul_add, add_smul, smul_smul]; abel
    rw [chordMid, hcomb]
    exact hK.convex.combo_self_interior_mem_interior ha_mem ht₀ hα hβ hαβ
  · change (y : E) + m • u ∈ interior K
    rwa [heqm]
  · have ht₀_lt : t₀ < b := by
      dsimp only [m] at hgt
      linarith
    have hm_lt : m < b := by
      dsimp only [m]
      linarith
    set α : ℝ := (b - m) / (b - t₀)
    set β : ℝ := (m - t₀) / (b - t₀)
    have hα : 0 < α := div_pos (sub_pos.mpr hm_lt) (sub_pos.mpr ht₀_lt)
    have hβ : 0 ≤ β := (div_pos (sub_pos.mpr hgt) (sub_pos.mpr ht₀_lt)).le
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp; ring
    have hcomb : (y : E) + m • u =
        α • ((y : E) + t₀ • u) + β • ((y : E) + b • u) := by
      have hm_eq : α * t₀ + β * b = m := by dsimp only [α, β]; field_simp; ring
      calc (y : E) + m • u
          = (α + β) • (y : E) + (α * t₀ + β * b) • u := by rw [hαβ, one_smul, hm_eq]
        _ = α • ((y : E) + t₀ • u) + β • ((y : E) + b • u) := by
            simp only [smul_add, add_smul, smul_smul]; abel
    rw [chordMid, hcomb]
    exact hK.convex.combo_interior_self_mem_interior ht₀ hb_mem hα hβ hαβ

private theorem chordMid_affine_on_chordDom {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    (hsec : ∀ p ∈ interior K, ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsEllipsoid (twoDimAffineSection K p W))
    {u : E} (hu : u ≠ 0) {y₁ y₂ : (Submodule.span ℝ {u})ᗮ}
    (hy₁ : y₁ ∈ chordDom K u) (hy₂ : y₂ ∈ chordDom K u) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    chordMid K u (a • y₁ + b • y₂) = a * chordMid K u y₁ + b * chordMid K u y₂ := by
  by_cases hy_eq : y₁ = y₂
  · subst hy_eq
    have hsum : a • y₁ + b • y₁ = y₁ := by rw [← add_smul, hab, one_smul]
    rw [hsum]
    calc chordMid K u y₁ = (a + b) * chordMid K u y₁ := by rw [hab, one_mul]
      _ = a * chordMid K u y₁ + b * chordMid K u y₁ := add_mul a b _
  let v : (Submodule.span ℝ {u})ᗮ := y₂ - y₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hy_eq)
  have hv_val : (v : E) ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have huv_orth : ⟪u, (v : E)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp v.property
  let t₀ : ℝ := chordMid K u y₁
  let p : E := (y₁ : E) + t₀ • u
  have hp_int : p ∈ interior K := mid_mem_interior_of_mem_chordDom hK hu hy₁
  let W : Submodule ℝ E := Submodule.span ℝ {u, (v : E)}
  have hW_dim : Module.finrank ℝ W = 2 := by
    let f : Fin 2 → E := ![u, (v : E)]
    have hli : LinearIndependent ℝ f := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      have hc' : c 0 • u + c 1 • (v : E) = 0 := by
        simpa [f, Fin.sum_univ_two] using hc
      have huv_orth' : ⟪(v : E), u⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp v.property
      have h0 : c 0 * ⟪u, u⟫_ℝ = 0 := by
        have h := congrArg (fun z ↦ ⟪z, u⟫_ℝ) hc'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_zero_left,
          RCLike.conj_to_real, RCLike.conj_to_real, huv_orth', mul_zero, add_zero] at h
        exact h
      have h1 : c 1 * ⟪(v : E), (v : E)⟫_ℝ = 0 := by
        have h := congrArg (fun z ↦ ⟪z, (v : E)⟫_ℝ) hc'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_zero_left,
          RCLike.conj_to_real, RCLike.conj_to_real, huv_orth, mul_zero, zero_add] at h
        exact h
      have huu : ⟪u, u⟫_ℝ ≠ 0 := (inner_self_ne_zero).mpr hu
      have hvv : ⟪(v : E), (v : E)⟫_ℝ ≠ 0 := (inner_self_ne_zero).mpr hv_val
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right huu
      · exact (mul_eq_zero.mp h1).resolve_right hvv
    have hrange : Set.range f = {u, (v : E)} := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, f, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [show W = Submodule.span ℝ (Set.range f) by rw [hrange], finrank_span_eq_card hli,
      Fintype.card_fin]
  have hW_ell : IsEllipsoid (twoDimAffineSection K p W) := hsec p hp_int W hW_dim
  obtain ⟨A_W, c_W, hS_eq⟩ := isEllipsoid_iff_exists_linearEquiv_add.mp hW_ell
  obtain ⟨P, ⟨hP_symm, hP_pos, hP_eq⟩, -⟩ := IsEllipsoid.eq_setOf_inner_le_one A_W rfl
  have hS_quad (w : W) :
      w ∈ twoDimAffineSection K p W ↔ ⟪w - c_W, P (w - c_W)⟫_ℝ ≤ 1 := by
    rw [hS_eq]
    constructor
    · rintro ⟨z, hz, hz_eq⟩
      dsimp only at hz_eq
      have hw : w - c_W ∈ A_W '' closedBall (0 : W) 1 := by
        refine ⟨z, hz, ?_⟩
        rw [← hz_eq]
        abel
      rw [hP_eq] at hw
      exact hw
    · intro hw
      have hw' : w - c_W ∈ A_W '' closedBall (0 : W) 1 := hP_eq ▸ hw
      obtain ⟨z, hz, hz_eq⟩ := hw'
      refine ⟨z, hz, ?_⟩
      dsimp only
      rw [hz_eq]
      abel
  have hu_W_mem : u ∈ W := Submodule.subset_span (by simp)
  have hv_W_mem : (v : E) ∈ W := Submodule.subset_span (by simp)
  let u_W : W := ⟨u, hu_W_mem⟩
  let v_W : W := ⟨(v : E), hv_W_mem⟩
  have hu_W_ne : u_W ≠ 0 := fun h ↦ hu (congrArg Subtype.val h)
  obtain ⟨β, α, hβα⟩ : ∃ β α : ℝ, β • u_W + α • v_W = c_W := by
    obtain ⟨β, α, h⟩ := Submodule.mem_span_pair.mp c_W.property
    exact ⟨β, α, Subtype.ext h⟩
  let A : ℝ := ⟪u_W, P u_W⟫_ℝ
  let B : ℝ := ⟪u_W, P v_W⟫_ℝ
  let C : ℝ := ⟪v_W, P v_W⟫_ℝ
  have hA_pos : 0 < A := hP_pos u_W hu_W_ne
  have hB_symm : ⟪v_W, P u_W⟫_ℝ = B := by
    dsimp only [B]
    rw [← hP_symm u_W v_W, real_inner_comm]
  have hmid_slice (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      chordMid K u ((1 - θ) • y₁ + θ • y₂) = t₀ + β - (B / A) * (θ - α) := by
    let y_θ : (Submodule.span ℝ {u})ᗮ := (1 - θ) • y₁ + θ • y₂
    have hy_θ_mem : y_θ ∈ chordDom K u :=
      convex_chordDom hK.convex u hy₁ hy₂ (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
    have hy_θ_eq : (y_θ : E) = (y₁ : E) + θ • (v : E) := by
      simp only [y_θ, v, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]
      module
    let t_mid : ℝ := t₀ + β - (B / A) * (θ - α)
    let D : ℝ := (1 - (C - B ^ 2 / A) * (θ - α) ^ 2) / A
    have hquad_iff (t : ℝ) : t ∈ chordSet K u y_θ ↔
        A * (t - t_mid) ^ 2 + (C - B ^ 2 / A) * (θ - α) ^ 2 ≤ 1 := by
      let w : W := (t - t₀) • u_W + θ • v_W
      have hw_eq : p + (w : E) = (y_θ : E) + t • u := by
        simp only [p, w, u_W, v_W, Submodule.coe_add, Submodule.coe_smul, hy_θ_eq]
        module
      have hw_sub : w - c_W = (t - t₀ - β) • u_W + (θ - α) • v_W := by
        rw [← hβα]
        dsimp only [w]
        module
      have hinner : ⟪w - c_W, P (w - c_W)⟫_ℝ =
          A * (t - t_mid) ^ 2 + (C - B ^ 2 / A) * (θ - α) ^ 2 := by
        simp only [hw_sub, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, hB_symm]
        dsimp only [A, B, C, t_mid]
        have hA_ne : ⟪u_W, P u_W⟫_ℝ ≠ 0 := hA_pos.ne'
        field_simp [hA_ne]
        ring
      change (y_θ : E) + t • u ∈ K ↔ _
      rw [← hw_eq, ← mem_twoDimAffineSection_iff, hS_quad w, hinner]
    obtain ⟨t_w, ht_w⟩ := hy_θ_mem
    have ht_w_mem : t_w ∈ chordSet K u y_θ := by
      change (y_θ : E) + t_w • u ∈ K
      exact interior_subset ht_w
    have hD_nonneg : 0 ≤ D := by
      have h1 := (hquad_iff t_w).mp ht_w_mem
      have h2 : 0 ≤ A * (t_w - t_mid) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
      dsimp only [D]
      exact div_nonneg (by linarith) hA_pos.le
    have hchord_Icc : chordSet K u y_θ = Icc (t_mid - √D) (t_mid + √D) := by
      ext t
      rw [hquad_iff t]
      have hsqrt_sq : (√D) ^ 2 = D := Real.sq_sqrt hD_nonneg
      have hA_mul : A * D = 1 - (C - B ^ 2 / A) * (θ - α) ^ 2 := by
        dsimp only [D]
        field_simp [hA_pos.ne']
      have h1 : A * (t - t_mid) ^ 2 + (C - B ^ 2 / A) * (θ - α) ^ 2 ≤ 1 ↔
          (t - t_mid) ^ 2 ≤ (√D) ^ 2 := by
        rw [hsqrt_sq]
        constructor <;> intro h
        · have : A * (t - t_mid) ^ 2 ≤ A * D := by linarith
          exact (mul_le_mul_iff_right₀ hA_pos).mp this
        · have : A * (t - t_mid) ^ 2 ≤ A * D := (mul_le_mul_iff_right₀ hA_pos).mpr h
          linarith
      rw [h1, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg D), abs_le, Set.mem_Icc]
      constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
    have hle_Icc : t_mid - √D ≤ t_mid + √D := by linarith [Real.sqrt_nonneg D]
    change (sInf (chordSet K u y_θ) + sSup (chordSet K u y_θ)) / 2 = t_mid
    rw [hchord_Icc, csInf_Icc hle_Icc, csSup_Icc hle_Icc]
    ring
  have hm0 := hmid_slice 0 ⟨le_rfl, zero_le_one⟩
  have hm1 := hmid_slice 1 ⟨zero_le_one, le_rfl⟩
  have hmb := hmid_slice b ⟨hb, by linarith⟩
  simp only [sub_zero, one_smul, zero_smul, add_zero, zero_add, sub_self] at hm0 hm1
  have hab_y : a • y₁ + b • y₂ = (1 - b) • y₁ + b • y₂ := by rw [show a = 1 - b by linarith]
  rw [hab_y, hmb, hm0, hm1]
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  ring

private theorem exists_linearMap_of_affineOn_open_convex_nhd {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set F} (hΩ_open : IsOpen Ω) (hΩ_zero : (0 : F) ∈ Ω)
    {m : F → ℝ}
    (hm_aff : ∀ y₁ ∈ Ω, ∀ y₂ ∈ Ω, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      m (a • y₁ + b • y₂) = a * m y₁ + b * m y₂) :
    ∃ ℓ : F →ₗ[ℝ] ℝ, ∀ y ∈ Ω, m y = m 0 + ℓ y := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open 0 hΩ_zero
  let g : F → ℝ := fun y ↦ m y - m 0
  have hg0 : g 0 = 0 := sub_self (m 0)
  have hg_aff : ∀ y₁ ∈ Ω, ∀ y₂ ∈ Ω, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g (a • y₁ + b • y₂) = a * g y₁ + b * g y₂ := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    dsimp only [g]
    rw [hm_aff y₁ hy₁ y₂ hy₂ a b ha hb hab]
    have h1 : m 0 = (a + b) * m 0 := by rw [hab, one_mul]
    linarith
  have hg_scale : ∀ y : F, ∀ s t : ℝ, 0 < s → 0 < t → s • y ∈ Ω → t • y ∈ Ω →
      s⁻¹ * g (s • y) = t⁻¹ * g (t • y) := by
    have hle_case : ∀ (y : F) (s t : ℝ), 0 < s → s ≤ t → s • y ∈ Ω → t • y ∈ Ω →
        s⁻¹ * g (s • y) = t⁻¹ * g (t • y) := by
      intro y s t hs hst hs_mem ht_mem
      have ht : 0 < t := lt_of_lt_of_le hs hst
      set α : ℝ := s / t
      have hα_pos : 0 < α := div_pos hs ht
      have hα_le : α ≤ 1 := (div_le_one ht).mpr hst
      have hcomb : s • y = (1 - α) • (0 : F) + α • (t • y) := by
        rw [smul_zero, zero_add, smul_smul]
        congr 1
        dsimp only [α]
        field_simp
      have hg_val := hg_aff 0 hΩ_zero (t • y) ht_mem (1 - α) α (sub_nonneg.mpr hα_le)
        hα_pos.le (sub_add_cancel 1 α)
      rw [← hcomb, hg0, mul_zero, zero_add] at hg_val
      rw [hg_val]
      dsimp only [α]
      field_simp
    intro y s t hs ht hs_mem ht_mem
    rcases le_total s t with hst | hts
    · exact hle_case y s t hs hst hs_mem ht_mem
    · exact (hle_case y t s ht hts ht_mem hs_mem).symm
  let scale : F → ℝ := fun z ↦ r / (2 * (‖z‖ + 1))
  have hscale_pos (z : F) : 0 < scale z := by
    dsimp only [scale]
    positivity
  have hscale_mem (z : F) : scale z • z ∈ Ω := by
    apply hr_sub
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hscale_pos z).le]
    dsimp only [scale]
    have hnorm1 : 0 < ‖z‖ + 1 := by positivity
    calc r / (2 * (‖z‖ + 1)) * ‖z‖
        = (r / 2) * (‖z‖ / (‖z‖ + 1)) := by field_simp
      _ ≤ (r / 2) * 1 := by
          gcongr
          exact (div_le_one hnorm1).mpr (by linarith [norm_nonneg z])
      _ < r := by linarith
  let L : F → ℝ := fun z ↦ (scale z)⁻¹ * g (scale z • z)
  have hL_eq {z : F} {t : ℝ} (ht : 0 < t) (ht_mem : t • z ∈ Ω) : L z = t⁻¹ * g (t • z) :=
    hg_scale z (scale z) t (hscale_pos z) ht (hscale_mem z) ht_mem
  have hL_neg (z : F) : L (-z) = -L z := by
    have hs_pos : 0 < scale z := hscale_pos z
    have hmem_pos : scale z • z ∈ Ω := hscale_mem z
    have hmem_neg : scale z • (-z) ∈ Ω := by
      apply hr_sub
      rw [mem_ball_zero_iff, norm_smul, norm_neg, Real.norm_of_nonneg hs_pos.le]
      dsimp only [scale]
      have hnorm1 : 0 < ‖z‖ + 1 := by positivity
      calc r / (2 * (‖z‖ + 1)) * ‖z‖
          = (r / 2) * (‖z‖ / (‖z‖ + 1)) := by field_simp
        _ ≤ (r / 2) * 1 := by
            gcongr
            exact (div_le_one hnorm1).mpr (by linarith [norm_nonneg z])
        _ < r := by linarith
    have hmid : (0 : F) = (1 / 2 : ℝ) • (scale z • z) + (1 / 2 : ℝ) • (scale z • (-z)) := by
      simp [smul_neg]
    have haff := hg_aff (scale z • z) hmem_pos (scale z • (-z)) hmem_neg (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [← hmid, hg0] at haff
    rw [hL_eq hs_pos hmem_neg]
    have hneg_g : g (scale z • (-z)) = -g (scale z • z) := by linarith
    rw [hneg_g, mul_neg]
  have hL_zero : L 0 = 0 := by
    dsimp only [L]
    rw [smul_zero, hg0, mul_zero]
  have hL_smul (c : ℝ) (z : F) : L (c • z) = c * L z := by
    rcases lt_trichotomy c 0 with hc_lt | rfl | hc_gt
    · have hc_pos : 0 < -c := neg_pos.mpr hc_lt
      have h2 : (scale (c • z) * (-c)) • (-z) = scale (c • z) • (c • z) := by module
      have hmem : (scale (c • z) * (-c)) • (-z) ∈ Ω := by
        rw [h2]
        exact hscale_mem (c • z)
      have h1 : L (-z) = (scale (c • z) * (-c))⁻¹ * g ((scale (c • z) * (-c)) • (-z)) :=
        hL_eq (mul_pos (hscale_pos _) hc_pos) hmem
      rw [h2, hL_neg] at h1
      have h3 : L (c • z) = (scale (c • z))⁻¹ * g (scale (c • z) • (c • z)) := rfl
      have hL_val : L z = -((scale (c • z) * (-c))⁻¹ * g (scale (c • z) • (c • z))) := by
        linarith
      rw [h3, hL_val]
      have hs_ne : scale (c • z) ≠ 0 := (hscale_pos _).ne'
      field_simp [hs_ne, hc_lt.ne]
    · rw [zero_smul, zero_mul, hL_zero]
    · have h2 : (scale (c • z) * c) • z = scale (c • z) • (c • z) := by module
      have hmem : (scale (c • z) * c) • z ∈ Ω := by
        rw [h2]
        exact hscale_mem (c • z)
      have h1 : L z = (scale (c • z) * c)⁻¹ * g ((scale (c • z) * c) • z) :=
        hL_eq (mul_pos (hscale_pos _) hc_gt) hmem
      rw [h2] at h1
      have h3 : L (c • z) = (scale (c • z))⁻¹ * g (scale (c • z) • (c • z)) := rfl
      rw [h3, h1]
      have hs_ne : scale (c • z) ≠ 0 := (hscale_pos _).ne'
      field_simp [hs_ne, hc_gt.ne']
  have hL_add (z₁ z₂ : F) : L (z₁ + z₂) = L z₁ + L z₂ := by
    let t : ℝ := r / (2 * (‖z₁‖ + ‖z₂‖ + 1))
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_bound (w : F) (hw : ‖w‖ ≤ ‖z₁‖ + ‖z₂‖) : t * ‖w‖ ≤ r / 2 := by
      dsimp only [t]
      have hden : 0 < ‖z₁‖ + ‖z₂‖ + 1 := by positivity
      calc r / (2 * (‖z₁‖ + ‖z₂‖ + 1)) * ‖w‖
          = (r / 2) * (‖w‖ / (‖z₁‖ + ‖z₂‖ + 1)) := by field_simp
        _ ≤ (r / 2) * 1 := by
            gcongr
            exact (div_le_one hden).mpr (by linarith)
        _ = r / 2 := mul_one _
    have ht_ball (w : F) (hw : ‖w‖ ≤ ‖z₁‖ + ‖z₂‖) : t • w ∈ Ω := by
      apply hr_sub
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (ht_bound w hw).trans_lt (by linarith)
    have hmem1 : t • z₁ ∈ Ω := ht_ball z₁ (le_add_of_nonneg_right (norm_nonneg z₂))
    have hmem2 : t • z₂ ∈ Ω := ht_ball z₂ (le_add_of_nonneg_left (norm_nonneg z₁))
    have hhalf_eq : (t / 2) • (z₁ + z₂) =
        (1 / 2 : ℝ) • (t • z₁) + (1 / 2 : ℝ) • (t • z₂) := by module
    have hmem12 : (t / 2) • (z₁ + z₂) ∈ Ω := by
      rw [hhalf_eq]
      apply hr_sub
      rw [mem_ball_zero_iff]
      have hnorm : ‖(1 / 2 : ℝ) • (t • z₁) + (1 / 2 : ℝ) • (t • z₂)‖ ≤
          (1 / 2 : ℝ) * (t * ‖z₁‖) + (1 / 2 : ℝ) * (t * ‖z₂‖) := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.norm_of_nonneg ht_pos.le, le_refl]
      have hb1 : t * ‖z₁‖ ≤ r / 2 := ht_bound z₁ (le_add_of_nonneg_right (norm_nonneg z₂))
      have hb2 : t * ‖z₂‖ ≤ r / 2 := ht_bound z₂ (le_add_of_nonneg_left (norm_nonneg z₁))
      linarith
    have haff := hg_aff (t • z₁) hmem1 (t • z₂) hmem2 (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [← hhalf_eq] at haff
    rw [hL_eq (half_pos ht_pos) hmem12, hL_eq ht_pos hmem1, hL_eq ht_pos hmem2, haff]
    field_simp [ht_pos.ne']
  refine ⟨{ toFun := L, map_add' := hL_add, map_smul' := hL_smul }, fun y hy ↦ ?_⟩
  have h1 : L y = (1 : ℝ)⁻¹ * g ((1 : ℝ) • y) := hL_eq zero_lt_one (by simpa using hy)
  simp only [inv_one, one_mul, one_smul, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
  dsimp only [g] at h1
  linarith

private theorem exists_oblique_reflection_preserving_body {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    (h0 : (0 : E) ∈ interior K)
    (hsec : ∀ p ∈ interior K, ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsEllipsoid (twoDimAffineSection K p W))
    {u : E} (hu : u ≠ 0) :
    ∃ σ : E ≃ᵃ[ℝ] E, σ '' K = K ∧ σ 0 = (2 * chordMid K u 0) • u := by
  let U : Submodule ℝ E := Submodule.span ℝ {u}
  have hΩ_open : IsOpen (chordDom K u) := isOpen_chordDom K u
  have hΩ_zero : (0 : Uᗮ) ∈ chordDom K u := zero_mem_chordDom h0 u
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_of_affineOn_open_convex_nhd hΩ_open hΩ_zero
    fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ chordMid_affine_on_chordDom hK hsec hu hy₁ hy₂ ha hb hab
  let m₀ : ℝ := chordMid K u 0
  let projPerp : E →ₗ[ℝ] Uᗮ := Uᗮ.orthogonalProjectionOnto.toLinearMap
  have hprojPerp_apply (x : E) : (projPerp x : E) = x - (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u := by
    have h1 := U.orthogonalProjectionOnto_orthogonal x
    have h2 : (projPerp x : E) = x - U.starProjection x := congrArg Subtype.val h1
    rw [h2]
    change x - (ℝ ∙ u).starProjection x = x - (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u
    rw [Submodule.starProjection_singleton, real_inner_comm]
    rfl
  have hprojPerp_add (y : Uᗮ) (t : ℝ) : projPerp ((y : E) + t • u) = y := by
    apply Subtype.ext
    rw [hprojPerp_apply]
    have hyu : ⟪(y : E), u⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp y.property
    have hinner : ⟪(y : E) + t • u, u⟫_ℝ = t * ‖u‖ ^ 2 := by
      rw [inner_add_left, hyu, zero_add, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
    have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [hinner, mul_div_cancel_right₀ t hu_sq]
    abel
  let tFun : E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ⟪x, u⟫_ℝ / ‖u‖ ^ 2
      map_add' := fun x y ↦ by rw [inner_add_left, add_div]
      map_smul' := fun r x ↦ by
        simp only [inner_smul_left, RCLike.conj_to_real, smul_eq_mul, mul_div_assoc,
          RingHom.id_apply] }
  have hdecomp (x : E) : x = (projPerp x : E) + tFun x • u := by
    rw [hprojPerp_apply]
    change x = (x - (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u) + (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u
    abel
  have htFun_add (y : Uᗮ) (t : ℝ) : tFun ((y : E) + t • u) = t := by
    change ⟪(y : E) + t • u, u⟫_ℝ / ‖u‖ ^ 2 = t
    have hyu : ⟪(y : E), u⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp y.property
    have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [inner_add_left, hyu, zero_add, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, mul_div_cancel_right₀ t hu_sq]
  let φ : E →ₗ[ℝ] ℝ := ℓ.comp projPerp
  let linPart : E →ₗ[ℝ] E :=
    LinearMap.id + (2 : ℝ) • ((LinearMap.toSpanSingleton ℝ E u).comp (φ - tFun))
  have hlin_apply (x : E) : linPart x = x + (2 * (φ x - tFun x)) • u := by
    simp only [linPart, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.toSpanSingleton_apply, smul_smul]
  let σ_fun : E → E := fun x ↦ linPart x + (2 * m₀) • u
  have hσ_apply (x : E) :
      σ_fun x = (projPerp x : E) + (2 * (m₀ + ℓ (projPerp x)) - tFun x) • u := by
    dsimp only [σ_fun]
    rw [hlin_apply]
    conv_lhs => arg 1; arg 1; rw [hdecomp x]
    dsimp only [φ]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    module
  have hσ_invol (x : E) : σ_fun (σ_fun x) = x := by
    rw [hσ_apply x, hσ_apply, hprojPerp_add, htFun_add]
    conv_rhs => rw [hdecomp x]
    congr 2
    ring
  have hlin_invol (x : E) : linPart (linPart x) = x := by
    have hlin0 : linPart 0 = 0 := map_zero linPart
    have hlin_σ : linPart (σ_fun x) = σ_fun (σ_fun x) - (2 * m₀) • u := by
      dsimp only [σ_fun]; abel
    have h1 : linPart (linPart x + (2 * m₀) • u) = x - (2 * m₀) • u := by
      simpa [σ_fun, hσ_invol x] using hlin_σ
    have h2 : linPart ((2 * m₀) • u) = -(2 * m₀) • u := by
      have := hσ_invol 0
      dsimp only [σ_fun] at this
      rw [hlin0, zero_add] at this
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left this
    rw [map_add, h2] at h1
    calc linPart (linPart x) = (linPart (linPart x) + -(2 * m₀) • u) + (2 * m₀) • u := by
          module
      _ = (x - (2 * m₀) • u) + (2 * m₀) • u := by rw [h1]
      _ = x := by abel
  let linEquiv : E ≃ₗ[ℝ] E :=
    { toLinearMap := linPart
      invFun := linPart
      left_inv := hlin_invol
      right_inv := hlin_invol }
  let σ : E ≃ᵃ[ℝ] E :=
    linEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E ((2 * m₀) • u))
  have hσ_eq (x : E) : σ x = σ_fun x := by
    change (2 * m₀) • u + linPart x = linPart x + (2 * m₀) • u
    exact add_comm _ _
  have hσ_int_sub : σ '' interior K ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ_eq, hσ_apply]
    have hy_dom : projPerp x ∈ chordDom K u := ⟨tFun x, by rwa [← hdecomp x]⟩
    have ht_mem : tFun x ∈ chordSet K u (projPerp x) := by
      change (projPerp x : E) + tFun x • u ∈ K
      rw [← hdecomp x]
      exact interior_subset hx
    obtain ⟨_, _, _, _, hIcc⟩ := chordSet_eq_Icc_of_mem_chordDom hK hu hy_dom
    rw [hIcc, Set.mem_Icc] at ht_mem
    have hmid_val : m₀ + ℓ (projPerp x) = chordMid K u (projPerp x) := (hℓ (projPerp x) hy_dom).symm
    have hnew_mem : 2 * (m₀ + ℓ (projPerp x)) - tFun x ∈ chordSet K u (projPerp x) := by
      rw [hmid_val, hIcc, Set.mem_Icc]
      dsimp only [chordMid]
      constructor <;> linarith [ht_mem.1, ht_mem.2]
    exact hnew_mem
  have hσ_sub : σ '' K ⊆ K := by
    have hcl_int : closure (interior K) = K := by
      rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior,
        hK.isClosed.closure_eq]
    have hσ_cont : Continuous σ := σ.toContinuousAffineEquiv.continuous
    calc σ '' K = σ '' closure (interior K) := by rw [hcl_int]
      _ ⊆ closure (σ '' interior K) := image_closure_subset_closure_image hσ_cont
      _ ⊆ closure K := closure_mono hσ_int_sub
      _ = K := hK.isClosed.closure_eq
  have hσ_eq_K : σ '' K = K := by
    refine subset_antisymm hσ_sub fun x hx ↦ ?_
    have hx1 : σ x ∈ K := hσ_sub ⟨x, hx, rfl⟩
    refine ⟨σ x, hx1, ?_⟩
    rw [hσ_eq, hσ_eq, hσ_invol x]
  have hσ0 : σ 0 = (2 * m₀) • u := by
    rw [hσ_eq]
    simp [σ_fun, map_zero]
  exact ⟨σ, hσ_eq_K, hσ0⟩

/-- If every two-dimensional affine section of a convex body `K` through an interior point is an
ellipsoid, then `K` is centrally symmetric about the center of its John ellipsoid. -/
theorem IsConvexBody.exists_center_symmetric_of_forall_twoDim_section {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K)
    (hsec : ∀ p ∈ interior K, ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsEllipsoid (Convex.twoDimAffineSection K p W)) :
    ∃ c ∈ interior K, ∀ x : E, c + x ∈ K ↔ c - x ∈ K := by
  have hNontriv : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).mp (by omega)
  obtain ⟨S, hS, -⟩ :=
    existsUnique_isJohnEllipsoid hK.convex hK.isCompact hK.nonempty_interior
  obtain ⟨A, c, hS_eq⟩ := isEllipsoid_iff_exists_linearEquiv_add.mp hS.isEllipsoid
  have hc_int : c ∈ interior K := by
    have hc_S : c ∈ interior S := by
      let e : E ≃ᵃ[ℝ] E := A.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E c)
      let he_homeo : E ≃ₜ E := e.toContinuousAffineEquiv.toHomeomorph
      have he_eq : he_homeo '' closedBall (0 : E) 1 = S := by
        rw [hS_eq]
        ext y
        have happly (x : E) : he_homeo x = A x + c := by
          change e x = A x + c
          simp only [e, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
            AffineEquiv.constVAdd_apply, vadd_eq_add]
          exact add_comm c (A x)
        simp only [mem_image, happly]
      have h0_mem : (0 : E) ∈ interior (closedBall (0 : E) 1) := by
        rw [interior_closedBall' (0 : E) 1]
        exact mem_ball_self zero_lt_one
      have hmem : e 0 ∈ he_homeo '' interior (closedBall (0 : E) 1) := ⟨0, h0_mem, rfl⟩
      rw [he_homeo.image_interior, he_eq] at hmem
      simpa [e] using hmem
    exact interior_mono hS.subset hc_S
  let tr : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-c)
  let K' : Set E := (-c) +ᵥ K
  let S' : Set E := (-c) +ᵥ S
  have hK' : IsConvexBody K' := hK.vadd (-c)
  have htrK : tr '' K = K' := by
    change (fun x ↦ (-c) +ᵥ x) '' K = K'
    exact image_vadd
  have htrS : tr '' S = S' := by
    change (fun x ↦ (-c) +ᵥ x) '' S = S'
    exact image_vadd
  have h0_int : (0 : E) ∈ interior K' := by
    let htr_homeo : E ≃ₜ E := tr.toContinuousAffineEquiv.toHomeomorph
    have hmem : tr c ∈ htr_homeo '' interior K := ⟨c, hc_int, rfl⟩
    rw [htr_homeo.image_interior] at hmem
    have heq : htr_homeo '' K = K' := htrK
    rw [heq] at hmem
    simpa [tr] using hmem
  have hS'_john : IsJohnEllipsoid K' S' := by
    rw [← htrK, ← htrS]
    exact hS.image_affineEquiv tr
  have hS'_lin : S' = A.toAffineEquiv '' closedBall (0 : E) 1 := by
    rw [show S' = (-c) +ᵥ S from rfl, hS_eq]
    ext y
    simp only [mem_vadd_set, mem_image, LinearEquiv.coe_toAffineEquiv, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by rw [← h]; abel⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨A x + c, ⟨x, hx, rfl⟩, by rw [← h]; abel⟩⟩
  have hsec' : ∀ p ∈ interior K', ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsEllipsoid (Convex.twoDimAffineSection K' p W) := by
    intro p hp W hW
    have hcp : c + p ∈ interior K := by
      let htr_symm_homeo : E ≃ₜ E := tr.symm.toContinuousAffineEquiv.toHomeomorph
      have htr_inv : htr_symm_homeo '' K' = K := by
        have htr_symm_apply (x : E) : htr_symm_homeo x = c + x := by
          change tr.symm x = c + x
          simp [tr, vadd_eq_add]
        ext y
        simp only [mem_image, htr_symm_apply, K', mem_vadd_set, vadd_eq_add]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hy
          refine ⟨-c + y, ⟨y, hy, rfl⟩, by abel⟩
      have hmem : tr.symm p ∈ htr_symm_homeo '' interior K' := ⟨p, hp, rfl⟩
      rw [htr_symm_homeo.image_interior, htr_inv] at hmem
      have htrp : tr.symm p = c + p := by
        simp [tr, vadd_eq_add]
      rwa [htrp] at hmem
    have hsec_eq : Convex.twoDimAffineSection K' p W = Convex.twoDimAffineSection K (c + p) W := by
      ext w
      simp only [mem_twoDimAffineSection_iff, K', mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨y, hy, hy_eq⟩ ↦ by
          have : y = c + p + (w : E) := by
            calc y = c + (-c + y) := by abel
              _ = c + (p + (w : E)) := by rw [hy_eq]
              _ = c + p + (w : E) := by abel
          rwa [← this],
        fun h ↦ ⟨c + p + (w : E), h, by abel⟩⟩
    rw [hsec_eq]
    exact hsec (c + p) hcp W hW
  have hsymm_K' : ∀ u : E, u ∈ K' ↔ -u ∈ K' := by
    have hmem_pos : ∀ u : E, u ∈ K' → -u ∈ K' := by
      intro u hu_K'
      by_cases hu : u = 0
      · simpa [hu] using hu_K'
      obtain ⟨σ, hσ_K', hσ0⟩ := exists_oblique_reflection_preserving_body hK' h0_int hsec' hu
      have hσ_S' : σ '' S' = S' := by
        have h1 : IsJohnEllipsoid K' (σ '' S') := by
          simpa only [hσ_K'] using hS'_john.image_affineEquiv σ
        exact h1.eq_of_isJohnEllipsoid hK'.convex hS'_john
      have hσ0_zero : σ 0 = 0 := by
        have h_eq : (A.toAffineEquiv.trans σ) '' closedBall (0 : E) 1 =
            A.toAffineEquiv '' closedBall (0 : E) 1 := by
          rw [AffineEquiv.coe_trans, image_comp, ← hS'_lin, hσ_S']
        have hzero := IsEllipsoid.affineEquiv_zero_eq h_eq
        simpa using hzero
      have hm0 : chordMid K' u 0 = 0 := by
        have h2m : (2 * chordMid K' u 0) • u = 0 := hσ0.symm.trans hσ0_zero
        have h2 : 2 * chordMid K' u 0 = 0 := (smul_eq_zero.mp h2m).resolve_right hu
        linarith
      obtain ⟨_, _, _, _, hIcc⟩ :=
        chordSet_eq_Icc_of_mem_chordDom hK' hu (zero_mem_chordDom h0_int u)
      have hab_neg : sInf (chordSet K' u 0) = -sSup (chordSet K' u 0) := by
        dsimp only [chordMid] at hm0
        linarith
      have h1_mem : (1 : ℝ) ∈ chordSet K' u 0 := by
        simpa [chordSet] using hu_K'
      rw [hIcc, hab_neg, Set.mem_Icc] at h1_mem
      have hneg1_mem : (-1 : ℝ) ∈ chordSet K' u 0 := by
        rw [hIcc, hab_neg, Set.mem_Icc]
        exact ⟨by linarith [h1_mem.2], by linarith [h1_mem.1]⟩
      simpa [chordSet] using hneg1_mem
    exact fun u ↦ ⟨hmem_pos u, fun hnu ↦ by simpa using hmem_pos (-u) hnu⟩
  refine ⟨c, hc_int, fun x ↦ ?_⟩
  have h1 : c + x ∈ K ↔ x ∈ K' := by
    simp only [K', mem_vadd_set, vadd_eq_add]
    exact ⟨fun h ↦ ⟨c + x, h, by abel⟩, fun ⟨y, hy, hyx⟩ ↦ by
      have : y = c + x := by
        calc y = c + (-c + y) := by abel
          _ = c + x := by rw [hyx]
      rwa [← this]⟩
  have h2 : c - x ∈ K ↔ -x ∈ K' := by
    simp only [K', mem_vadd_set, vadd_eq_add]
    exact ⟨fun h ↦ ⟨c - x, h, by abel⟩, fun ⟨y, hy, hyx⟩ ↦ by
      have : y = c - x := by
        calc y = c + (-c + y) := by abel
          _ = c - x := by rw [hyx]; abel
      rwa [← this]⟩
  exact h1.trans ((hsymm_K' x).trans h2.symm)

end CentralSymmetry

/-! ### Main characterization theorems -/

section Characterization

private theorem isEllipsoid_of_minkowski_parallelogram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K)
    (hpar : ∀ x y : MinkowskiNormedSpace K hK,
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖)) :
    IsEllipsoid K := by
  let M := MinkowskiNormedSpace K hK
  let instIPS : InnerProductSpace ℝ M := InnerProductSpace.ofNorm ℝ hpar
  let bE := stdOrthonormalBasis ℝ E
  let bM := stdOrthonormalBasis ℝ M
  have hfin : Module.finrank ℝ M = Module.finrank ℝ E := MinkowskiNormedSpace.finrank_eq
  let U : M ≃ₗᵢ[ℝ] E := bM.equiv bE (finCongr hfin)
  let T : E ≃ₗ[ℝ] E := U.symm.toLinearEquiv.trans (MinkowskiNormedSpace.linearEquiv K hK)
  refine isEllipsoid_iff_exists_linearEquiv_add.mpr ⟨T, 0, ?_⟩
  ext y
  simp only [add_zero, mem_image, mem_closedBall_zero_iff]
  constructor
  · intro hy
    let z : M := MinkowskiNormedSpace.toMinkowski K hK y
    refine ⟨U z, ?_, ?_⟩
    · rw [U.norm_map]
      exact mem_closedBall_zero_iff.mp (MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mpr hy)
    · simp [T, z]
      rfl
  · rintro ⟨x, hx, rfl⟩
    have hz : ‖U.symm x‖ ≤ 1 := by simpa [U.symm.norm_map] using hx
    exact MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mp (mem_closedBall_zero_iff.mpr hz)

/-- **Characterization of ellipsoids by two-dimensional affine sections.** If `K` is a
full-dimensional convex body in a finite-dimensional real inner product space `E` of dimension at
least `2` such that every two-dimensional affine section `twoDimAffineSection K p W` through an
interior point `p ∈ interior K` is an ellipsoid in `W`, then `K` is an ellipsoid in `E`. -/
theorem isEllipsoid_of_forall_twoDim_affine_section {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : IsConvexBody K)
    (hsec : ∀ p ∈ interior K, ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsEllipsoid (twoDimAffineSection K p W)) :
    IsEllipsoid K := by
  obtain ⟨c, hc_int, hsymm⟩ :=
    hK.exists_center_symmetric_of_forall_twoDim_section hdim hsec
  let K' : Set E := (-c) +ᵥ K
  have hK'_body : IsConvexBody K' := hK.vadd (-c)
  have h0_int : (0 : E) ∈ interior K' := by
    let tr : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-c)
    let htr_homeo : E ≃ₜ E := tr.toContinuousAffineEquiv.toHomeomorph
    have htr : htr_homeo '' K = K' := by
      change (fun x ↦ (-c) +ᵥ x) '' K = K'
      exact image_vadd
    have hmem : tr c ∈ htr_homeo '' interior K := ⟨c, hc_int, rfl⟩
    rw [htr_homeo.image_interior, htr] at hmem
    simpa [tr] using hmem
  have hK'_symm : ∀ x ∈ K', -x ∈ K' := by
    intro x hx
    simp only [K', mem_vadd_set, vadd_eq_add] at hx ⊢
    obtain ⟨y, hy, hyx⟩ := hx
    have hcx : c + x ∈ K := by
      have : y = c + x := by
        calc y = c + (-c + y) := by abel
          _ = c + x := by rw [hyx]
      rwa [← this]
    exact ⟨c - x, (hsymm x).mp hcx, by abel⟩
  have hK'_csb : IsCenteredSymmetricConvexBody K' :=
    ⟨hK'_body.convex, hK'_body.isClosed, hK'_body.isBounded, h0_int, hK'_symm⟩
  let M := MinkowskiNormedSpace K' hK'_csb
  have hpar : ∀ x y : M,
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    intro x y
    let u : E := x.ofMinkowski
    let v : E := y.ofMinkowski
    by_cases hli : LinearIndependent ℝ ![u, v]
    · let W : Submodule ℝ E := Submodule.span ℝ {u, v}
      have hW_dim : Module.finrank ℝ W = 2 := by
        have hrange : Set.range ![u, v] = {u, v} := by
          ext z
          simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [show W = Submodule.span ℝ (Set.range ![u, v]) by rw [hrange],
          finrank_span_eq_card hli, Fintype.card_fin]
      have hS_ell : IsEllipsoid (twoDimAffineSection K' 0 W) := by
        have hsec_eq : twoDimAffineSection K' 0 W = twoDimAffineSection K c W := by
          ext w
          simp only [mem_twoDimAffineSection_iff, zero_add, K', mem_vadd_set, vadd_eq_add]
          exact ⟨fun ⟨z, hz, hzw⟩ ↦ by
              have : z = c + (w : E) := by
                calc z = c + (-c + z) := by abel
                  _ = c + (w : E) := by rw [hzw]
              rwa [← this],
            fun h ↦ ⟨c + (w : E), h, by abel⟩⟩
        rw [hsec_eq]
        exact hsec c hc_int W hW_dim
      obtain ⟨A, c_W, hS_eq⟩ := isEllipsoid_iff_exists_linearEquiv_add.mp hS_ell
      have hS_symm : (fun w ↦ (A.trans (LinearEquiv.neg ℝ)) w + (-c_W)) ''
          closedBall (0 : W) 1 = (fun w ↦ A w + c_W) '' closedBall (0 : W) 1 := by
        have hneg_S : -(twoDimAffineSection K' 0 W) = twoDimAffineSection K' 0 W := by
          ext w
          simp only [Set.mem_neg, mem_twoDimAffineSection_iff, zero_add, Submodule.coe_neg]
          exact ⟨fun h ↦ by simpa using hK'_csb.neg_mem h, fun h ↦ hK'_csb.neg_mem h⟩
        rw [← hS_eq]
        calc (fun w ↦ (A.trans (LinearEquiv.neg ℝ)) w + -c_W) '' closedBall (0 : W) 1
            = -((fun w ↦ A w + c_W) '' closedBall (0 : W) 1) := by
              ext z
              simp only [mem_image, mem_closedBall_zero_iff, Set.mem_neg,
                LinearEquiv.trans_apply, LinearEquiv.neg_apply]
              constructor
              · rintro ⟨w, hw, hzw⟩
                refine ⟨w, hw, ?_⟩
                rw [← hzw]
                abel
              · rintro ⟨w, hw, hzw⟩
                refine ⟨w, hw, ?_⟩
                rw [← neg_eq_iff_eq_neg.mpr hzw]
                abel
          _ = -twoDimAffineSection K' 0 W := by rw [← hS_eq]
          _ = twoDimAffineSection K' 0 W := hneg_S
      have hcW_zero : c_W = 0 := by
        have h2 := IsEllipsoid.center_unique hS_symm
        have : (2 : ℝ) • c_W = 0 := by
          rw [two_smul]
          exact add_eq_zero_iff_eq_neg.mpr h2.symm
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      have hS_lin : twoDimAffineSection K' 0 W = A '' closedBall (0 : W) 1 := by
        simpa [hcW_zero] using hS_eq
      obtain ⟨P, ⟨_, hP_pos, hP_eq⟩, -⟩ := IsEllipsoid.eq_setOf_inner_le_one A hS_lin
      have hgauge_sq (w : W) : gauge K' (w : E) ^ 2 = ⟪w, P w⟫_ℝ := by
        by_cases hw : w = 0
        · simp [hw]
        have hpos : 0 < ⟪w, P w⟫_ℝ := hP_pos w hw
        set r : ℝ := √⟪w, P w⟫_ℝ
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
        have hr_sq : r ^ 2 = ⟪w, P w⟫_ℝ := Real.sq_sqrt hpos.le
        let w₁ : W := r⁻¹ • w
        have hw₁_ne : w₁ ≠ 0 := smul_ne_zero (inv_ne_zero hr_pos.ne') hw
        have hw₁_inner : ⟪w₁, P w₁⟫_ℝ = 1 := by
          dsimp only [w₁]
          rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← hr_sq]
          field_simp
        have hw₁_mem : w₁ ∈ twoDimAffineSection K' 0 W := by
          rw [hP_eq]
          exact hw₁_inner.le
        have hw₁_K' : (w₁ : E) ∈ K' := by
          simpa [mem_twoDimAffineSection_iff] using hw₁_mem
        set g : ℝ := gauge K' (w₁ : E)
        have hg_le : g ≤ 1 := hK'_csb.mem_iff_gauge_le_one.mp hw₁_K'
        have hg_pos : 0 < g :=
          hK'_csb.pos_gauge_of_ne_zero fun h ↦ hw₁_ne (Subtype.ext h)
        have hginv_mem : ((g⁻¹ • w₁ : W) : E) ∈ K' := by
          rw [hK'_csb.mem_iff_gauge_le_one, Submodule.coe_smul,
            hK'_csb.gauge_smul, abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne']
        have hginv_S : g⁻¹ • w₁ ∈ twoDimAffineSection K' 0 W := by
          simpa [mem_twoDimAffineSection_iff] using hginv_mem
        rw [hP_eq] at hginv_S
        have hginv_sq : (g⁻¹) ^ 2 ≤ 1 := by
          have h1 : ⟪g⁻¹ • w₁, P (g⁻¹ • w₁)⟫_ℝ ≤ 1 := hginv_S
          rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hw₁_inner,
            mul_one, ← sq] at h1
          exact h1
        have hg_ge : 1 ≤ g := by
          have : (g⁻¹) ^ 2 ≤ 1 ^ 2 := by simpa using hginv_sq
          have hinv_le : g⁻¹ ≤ 1 := by nlinarith [inv_pos.mpr hg_pos]
          exact (inv_le_one_iff₀.mp hinv_le).resolve_left (by linarith)
        have hg_one : g = 1 := le_antisymm hg_le hg_ge
        have hgauge_w : gauge K' (w : E) = r := by
          have hw_eq : (w : E) = r • (w₁ : E) := by
            dsimp only [w₁]
            rw [Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          rw [hw_eq, hK'_csb.gauge_smul, abs_of_pos hr_pos]
          change r * g = r
          rw [hg_one, mul_one]
        rw [hgauge_w, hr_sq]
      let u_W : W := ⟨u, Submodule.subset_span (by simp)⟩
      let v_W : W := ⟨v, Submodule.subset_span (by simp)⟩
      have h1 : ‖x + y‖ * ‖x + y‖ = ⟪u_W + v_W, P (u_W + v_W)⟫_ℝ := by
        rw [← sq, ← hgauge_sq (u_W + v_W)]
        rfl
      have h2 : ‖x - y‖ * ‖x - y‖ = ⟪u_W - v_W, P (u_W - v_W)⟫_ℝ := by
        rw [← sq, ← hgauge_sq (u_W - v_W)]
        rfl
      have h3 : ‖x‖ * ‖x‖ = ⟪u_W, P u_W⟫_ℝ := by
        rw [← sq, ← hgauge_sq u_W]
        rfl
      have h4 : ‖y‖ * ‖y‖ = ⟪v_W, P v_W⟫_ℝ := by
        rw [← sq, ← hgauge_sq v_W]
        rfl
      rw [h1, h2, h3, h4, map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    · have hdep : ∃ (z : M) (r s : ℝ), x = r • z ∧ y = s • z := by
        rw [Fintype.linearIndependent_iff] at hli
        push Not at hli
        obtain ⟨c, hc_sum, i₀, hi₀⟩ := hli
        have hc' : c 0 • u + c 1 • v = 0 := by
          simpa [Fin.sum_univ_two] using hc_sum
        fin_cases i₀
        · refine ⟨y, -(c 1 / c 0), 1, ?_, (one_smul ℝ y).symm⟩
          apply MinkowskiNormedSpace.ext
          change u = -(c 1 / c 0) • v
          have hc0 : c 0 ≠ 0 := hi₀
          have hmul : c 0 • u = (-c 1) • v := by
            have := eq_neg_of_add_eq_zero_left hc'
            simpa [neg_smul] using this
          calc u = (c 0)⁻¹ • (c 0 • u) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
            _ = (c 0)⁻¹ • ((-c 1) • v) := by rw [hmul]
            _ = -(c 1 / c 0) • v := by rw [smul_smul]; congr 1; ring
        · refine ⟨x, 1, -(c 0 / c 1), (one_smul ℝ x).symm, ?_⟩
          apply MinkowskiNormedSpace.ext
          change v = -(c 0 / c 1) • u
          have hc1 : c 1 ≠ 0 := hi₀
          have hmul : c 1 • v = (-c 0) • u := by
            have := eq_neg_of_add_eq_zero_right hc'
            simpa [neg_smul] using this
          calc v = (c 1)⁻¹ • (c 1 • v) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
            _ = (c 1)⁻¹ • ((-c 0) • u) := by rw [hmul]
            _ = -(c 0 / c 1) • u := by rw [smul_smul]; congr 1; ring
      obtain ⟨z, r, s, rfl, rfl⟩ := hdep
      rw [← add_smul, ← sub_smul, norm_smul, norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hsq (a : ℝ) : |a| * ‖z‖ * (|a| * ‖z‖) = a ^ 2 * (‖z‖ * ‖z‖) := by
        calc |a| * ‖z‖ * (|a| * ‖z‖) = (|a| ^ 2) * (‖z‖ * ‖z‖) := by ring
          _ = a ^ 2 * (‖z‖ * ‖z‖) := by rw [sq_abs]
      rw [hsq (r + s), hsq (r - s), hsq r, hsq s]
      ring
  have hK'_ell : IsEllipsoid K' :=
    isEllipsoid_of_minkowski_parallelogram hK'_csb hpar
  have hK_eq : c +ᵥ K' = K := by
    simp [K', vadd_vadd]
  rw [← hK_eq]
  exact hK'_ell.vadd c

/-- Convenience corollary of `Convex.isEllipsoid_of_forall_twoDim_affine_section` formulated in
terms of two-dimensional affine subspaces `H : AffineSubspace ℝ E` passing through
`p ∈ interior K`. -/
theorem isEllipsoid_of_forall_twoDim_affineSubspace_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : IsConvexBody K)
    (hsec : ∀ H : AffineSubspace ℝ E, Module.finrank ℝ H.direction = 2 →
      ∀ p ∈ H, p ∈ interior K → IsEllipsoid {v : H.direction | p +ᵥ (v : E) ∈ K}) :
    IsEllipsoid K := by
  refine isEllipsoid_of_forall_twoDim_affine_section hdim hK fun p hp W hW ↦ ?_
  let H : AffineSubspace ℝ E := AffineSubspace.mk' p W
  have hdir : H.direction = W := AffineSubspace.direction_mk' p W
  have hH_dim : Module.finrank ℝ H.direction = 2 := by rw [hdir, hW]
  have hp_H : p ∈ H := AffineSubspace.self_mem_mk' p W
  have hH_ell : IsEllipsoid {v : H.direction | p +ᵥ (v : E) ∈ K} :=
    hsec H hH_dim p hp_H hp
  have transfer : ∀ {W₁ W₂ : Submodule ℝ E} (h : W₁ = W₂) {S₁ : Set W₁} {S₂ : Set W₂},
      (∀ x : W₁, x ∈ S₁ ↔
          (⟨x.val, h ▸ x.property⟩ : W₂) ∈ S₂) → IsEllipsoid S₁ → IsEllipsoid S₂ := by
    intro W₁ W₂ h S₁ S₂ hiff hS₁
    subst h
    have heq : S₁ = S₂ := Set.ext hiff
    rwa [← heq]
  exact transfer hdir (fun v ↦ by simp [vadd_eq_add]) hH_ell

end Characterization

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: every two-dimensional affine section of the unit Euclidean ball in `ℝ³`
through an interior point is an ellipsoid. -/
theorem forall_twoDim_affine_section_isEllipsoid_closedBall_three :
    ∀ p ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), Module.finrank ℝ W = 2 →
        IsEllipsoid (twoDimAffineSection (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) p W) :=
  fun _ hp W _ ↦ (isEllipsoid_closedBall_one).twoDimAffineSection hp W

/-- Positive witness: the Euclidean unit ball in `ℝ³` satisfies all hypotheses of
`isEllipsoid_of_forall_twoDim_affine_section` and is an ellipsoid. -/
theorem isEllipsoid_closedBall_three_of_sections :
    IsConvexBody (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∀ p ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
        ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), Module.finrank ℝ W = 2 →
          IsEllipsoid (twoDimAffineSection (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) p W)) ∧
      IsEllipsoid (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨isConvexBody_closedBall 0 one_pos, forall_twoDim_affine_section_isEllipsoid_closedBall_three,
    isEllipsoid_of_forall_twoDim_affine_section (by simp) (isConvexBody_closedBall 0 one_pos)
      forall_twoDim_affine_section_isEllipsoid_closedBall_three⟩

/-- Sharpness witness: the 3-dimensional symmetric unit cube `symmUnitCube 3` fails the
two-dimensional ellipsoid section hypothesis because its central slice `x₂ = 0` is linearly
isometric to `symmUnitCube 2`. -/
theorem not_forall_twoDim_affine_section_isEllipsoid_symmUnitCube_three :
    ¬ ∀ p ∈ interior (symmUnitCube 3),
      ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), Module.finrank ℝ W = 2 →
        IsEllipsoid (twoDimAffineSection (symmUnitCube 3) p W) := by
  intro h
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (2 : Fin 3))
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] W :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 ![x 0, x 1, 0], by
        simp [W, LinearMap.mem_ker, EuclideanSpace.projₗ]⟩
      invFun := fun w ↦ WithLp.toLp 2 ![w.val 0, w.val 1]
      left_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun w ↦ by
        apply Subtype.ext
        ext i
        have hw2 : w.val 2 = 0 := LinearMap.mem_ker.mp w.property
        fin_cases i
        · rfl
        · rfl
        · exact hw2.symm
      map_add' := fun x y ↦ by
        apply Subtype.ext
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x ↦ by
        apply Subtype.ext
        ext i
        fin_cases i <;> simp }
  have hΦ_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖Φ x‖ = ‖x‖ := by
    have hsq : ‖Φ x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖(Φ x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖x‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_two]
      simp [Φ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hW_dim : Module.finrank ℝ W = 2 := by
    rw [← Φ.finrank_eq, finrank_euclideanSpace_fin]
  have h0_int : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (symmUnitCube 3) :=
    interior_mono (closedBall_subset_symmUnitCube 3)
      (by rw [interior_closedBall' (0 : EuclideanSpace ℝ (Fin 3)) 1]; exact mem_ball_self one_pos)
  have hW_ell : IsEllipsoid (twoDimAffineSection (symmUnitCube 3) 0 W) := h 0 h0_int W hW_dim
  obtain ⟨e, he⟩ := isEllipsoid_iff.mp hW_ell
  let Ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] W := Φ.toAffineEquiv
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := (Ψ.trans e).trans Ψ.symm
  have he2 : symmUnitCube 2 = e2 '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    have hball : Ψ '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = closedBall (0 : W) 1 := by
      ext w
      simp only [mem_image, mem_closedBall_zero_iff, Ψ, LinearEquiv.coe_toAffineEquiv]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [hΦ_norm] using hx
      · intro hw
        refine ⟨Φ.symm w, ?_, Φ.apply_symm_apply w⟩
        have h1 : ‖Φ (Φ.symm w)‖ = ‖Φ.symm w‖ := hΦ_norm (Φ.symm w)
        rw [Φ.apply_symm_apply] at h1
        linarith
    have hsec_cube : Ψ.symm '' twoDimAffineSection (symmUnitCube 3) 0 W = symmUnitCube 2 := by
      ext x
      simp only [mem_image, mem_twoDimAffineSection_iff, zero_add, mem_symmUnitCube_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩ i
        change |(Φ.symm w) i| ≤ 1
        fin_cases i
        · exact hw 0
        · exact hw 1
      · intro hx
        refine ⟨Φ x, fun i ↦ ?_, Φ.symm_apply_apply x⟩
        fin_cases i
        · simpa [Φ] using hx 0
        · simpa [Φ] using hx 1
        · simp [Φ]
    calc symmUnitCube 2 = Ψ.symm '' twoDimAffineSection (symmUnitCube 3) 0 W := hsec_cube.symm
      _ = Ψ.symm '' (e '' closedBall (0 : W) 1) := by rw [he]
      _ = Ψ.symm '' (e '' (Ψ '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by rw [hball]
      _ = e2 '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          simp [e2, ← image_comp]
  exact not_isEllipsoid_symmUnitCube_finTwo ⟨e2, he2⟩

/-- Negative witness: the 3-dimensional symmetric unit cube `symmUnitCube 3` is not an ellipsoid. -/
theorem not_isEllipsoid_symmUnitCube_three : ¬ IsEllipsoid (symmUnitCube 3) := fun h ↦
  not_forall_twoDim_affine_section_isEllipsoid_symmUnitCube_three fun _ hp W _ ↦
    h.twoDimAffineSection hp W

end Witnesses

end Convex
