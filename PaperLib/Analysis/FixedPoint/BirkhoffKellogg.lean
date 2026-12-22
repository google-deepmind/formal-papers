module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Birkhoff--Kellogg Eigenvalue Theorems in Cones and Affine Cones

This module develops subspace relative topology operations (`relClosure`, `relInterior`,
`relFrontier`) relative to subsets $K \subseteq X$, affine cone translates `coneTranslate`
($K_y = \{x \in E \mid x - y \in K\} = y + K$), relative cone ball closure and boundary
characterizations, and pure Hahn--Banach and Schauder fixed-point proofs of the centered
Birkhoff--Kellogg eigenvalue theorem (`exists_pos_eigenvalue_birkhoffKellogg_cone`) and the
Calamai--Infante affine-cone Birkhoff--Kellogg eigenvalue theorem
(`exists_pos_eigenvalue_birkhoffKellogg_coneTranslate`) in general real normed spaces without
completeness or topological degree assumptions, together with a concrete two-dimensional affine-cone
realization and hypothesis-sharpness counterexamples.

## Main declarations

- `relClosure`, `relInterior`, `relFrontier`, `relFrontier_open_inter_eq_diff`,
  `nonempty_relFrontier_of_isOpen_of_mem_of_ne`: subspace relative closure, relative interior, and
  relative boundary of $U \subseteq X$ inside $K \subseteq X$, open-intersection difference formula,
  and connectedness nonemptiness on convex sets.
- `coneTranslate`, `coneTranslate_eq_image_add`, `relClosure_coneTranslate_inter_eq`,
  `relFrontier_coneTranslate_inter_eq`: affine cone translates $K_y = y + K$ and translation
  homeomorphism transport identities for relative closures and relative boundaries.
- `relClosure_ball_inter_cone_eq_coneTruncatedBall`, `relFrontier_ball_inter_cone_eq`,
  `relClosure_ball_inter_coneTranslate_eq`, `relFrontier_ball_inter_coneTranslate_eq`: relative
  closure and relative boundary characterizations of open balls intersected with proper closed
  convex cones and affine cone translates.
- `exists_pos_eigenvalue_birkhoffKellogg_cone`,
  `exists_pos_eigenvalue_birkhoffKellogg_coneTranslate`,
  `exists_pos_eigenvalue_birkhoffKellogg_coneTranslate_ball`: centered and affine-cone
  Birkhoff--Kellogg positive eigenvalue theorems in real normed spaces.
- `exists_pos_eigenvalue_prod_Ici_coneTranslate_witness`,
  `not_exists_pos_eigenvalue_birkhoffKellogg_singleton_zero`,
  `not_exists_pos_eigenvalue_birkhoffKellogg_const_zero_Ici`,
  `not_exists_pos_eigenvalue_coneTranslate_of_vertex_notMem`: concrete two-dimensional affine-cone
  realization and hypothesis-sharpness counterexamples.

## References

* Alessandro Calamai, Gennaro Infante, *On fourth order retarded equations with functional
  boundary conditions: a unified approach*, arXiv:2209.04619 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section RelativeConeTopology

open Set Topology

private lemma subtypeVal_preimage_inter_self {X : Type*} (K U : Set X) :
    ((↑) : K → X) ⁻¹' (U ∩ K) = ((↑) : K → X) ⁻¹' U := by
  ext ⟨x, hx⟩; exact and_iff_left hx

private lemma subtypeVal_preimage_self_inter {X : Type*} (K U : Set X) :
    ((↑) : K → X) ⁻¹' (K ∩ U) = ((↑) : K → X) ⁻¹' U := by
  ext ⟨x, hx⟩; exact and_iff_right hx

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- Relative closure $\overline{U}_K = \iota_K(\overline{\iota_K^{-1}(U)})$ in $K \subseteq X$. -/
def relClosure (K U : Set X) : Set X := ((↑) : K → X) '' closure (((↑) : K → X) ⁻¹' U)

/-- Definitional equality expanding `relClosure K U`. -/
lemma relClosure_def (K U : Set X) :
    relClosure K U = ((↑) : K → X) '' closure (((↑) : K → X) ⁻¹' U) := rfl

@[simp, grind =]
lemma mem_relClosure_iff {K U : Set X} {x : X} :
    x ∈ relClosure K U ↔ ∃ hx : x ∈ K, (⟨x, hx⟩ : K) ∈ closure (((↑) : K → X) ⁻¹' U) := by
  simp only [relClosure, mem_image, Subtype.exists, exists_and_right, exists_eq_right]

/-- Relative interior $\mathrm{int}_K(U) = \iota_K(\mathrm{int}(\iota_K^{-1}(U)))$ in $K$. -/
def relInterior (K U : Set X) : Set X := ((↑) : K → X) '' interior (((↑) : K → X) ⁻¹' U)

/-- Definitional equality expanding `relInterior K U`. -/
lemma relInterior_def (K U : Set X) :
    relInterior K U = ((↑) : K → X) '' interior (((↑) : K → X) ⁻¹' U) := rfl

@[simp, grind =]
lemma mem_relInterior_iff {K U : Set X} {x : X} :
    x ∈ relInterior K U ↔ ∃ hx : x ∈ K, (⟨x, hx⟩ : K) ∈ interior (((↑) : K → X) ⁻¹' U) := by
  simp only [relInterior, mem_image, Subtype.exists, exists_and_right, exists_eq_right]

/-- Relative boundary $\partial_K U = \iota_K(\partial(\iota_K^{-1}(U)))$ in $K \subseteq X$. -/
def relFrontier (K U : Set X) : Set X := ((↑) : K → X) '' frontier (((↑) : K → X) ⁻¹' U)

/-- Definitional equality expanding `relFrontier K U`. -/
lemma relFrontier_def (K U : Set X) :
    relFrontier K U = ((↑) : K → X) '' frontier (((↑) : K → X) ⁻¹' U) := rfl

@[simp, grind =]
lemma mem_relFrontier_iff {K U : Set X} {x : X} :
    x ∈ relFrontier K U ↔ ∃ hx : x ∈ K, (⟨x, hx⟩ : K) ∈ frontier (((↑) : K → X) ⁻¹' U) := by
  simp only [relFrontier, mem_image, Subtype.exists, exists_and_right, exists_eq_right]

/-- The relative closure `relClosure K U` is contained in $K$. -/
lemma relClosure_subset_left (K U : Set X) : relClosure K U ⊆ K := by
  rintro x ⟨⟨x, hx⟩, -, rfl⟩; exact hx

/-- The relative interior `relInterior K U` is contained in $K$. -/
lemma relInterior_subset_left (K U : Set X) : relInterior K U ⊆ K := by
  rintro x ⟨⟨x, hx⟩, -, rfl⟩; exact hx

/-- The relative interior `relInterior K U` is contained in $U$. -/
lemma relInterior_subset_self (K U : Set X) : relInterior K U ⊆ U := by
  rintro x ⟨z, hz, rfl⟩; exact mem_preimage.mp (interior_subset hz)

/-- The relative boundary `relFrontier K U` is contained in $K$. -/
lemma relFrontier_subset_left (K U : Set X) : relFrontier K U ⊆ K := by
  rintro x ⟨⟨x, hx⟩, -, rfl⟩; exact hx

/-- The relative boundary `relFrontier K U` is contained in `relClosure K U`. -/
lemma relFrontier_subset_relClosure (K U : Set X) : relFrontier K U ⊆ relClosure K U :=
  image_mono frontier_subset_closure

/-- In any topological space, `relFrontier K U = relClosure K U \ relInterior K U`. -/
lemma relFrontier_eq_diff (K U : Set X) :
    relFrontier K U = relClosure K U \ relInterior K U := by
  rw [relFrontier_def, frontier, image_sdiff Subtype.coe_injective, relClosure_def, relInterior_def]

/-- The intersection $U \cap K$ is contained in `relClosure K U`. -/
lemma inter_subset_relClosure (K U : Set X) : U ∩ K ⊆ relClosure K U :=
  fun x hx ↦ ⟨⟨x, hx.2⟩, subset_closure hx.1, rfl⟩

/-- Intersecting $U$ on the right with $K$ leaves `relClosure K U` unchanged. -/
@[simp]
lemma relClosure_inter_self (K U : Set X) : relClosure K (U ∩ K) = relClosure K U := by
  rw [relClosure_def, subtypeVal_preimage_inter_self, ← relClosure_def]

/-- Intersecting $U$ on the left with $K$ leaves `relClosure K U` unchanged. -/
@[simp]
lemma relClosure_self_inter (K U : Set X) : relClosure K (K ∩ U) = relClosure K U := by
  rw [relClosure_def, subtypeVal_preimage_self_inter, ← relClosure_def]

/-- Intersecting $U$ on the right with $K$ leaves `relInterior K U` unchanged. -/
@[simp]
lemma relInterior_inter_self (K U : Set X) : relInterior K (U ∩ K) = relInterior K U := by
  rw [relInterior_def, subtypeVal_preimage_inter_self, ← relInterior_def]

/-- Intersecting $U$ on the left with $K$ leaves `relInterior K U` unchanged. -/
@[simp]
lemma relInterior_self_inter (K U : Set X) : relInterior K (K ∩ U) = relInterior K U := by
  rw [relInterior_def, subtypeVal_preimage_self_inter, ← relInterior_def]

/-- Intersecting $U$ on the right with $K$ leaves `relFrontier K U` unchanged. -/
@[simp]
lemma relFrontier_inter_self (K U : Set X) : relFrontier K (U ∩ K) = relFrontier K U := by
  rw [relFrontier_def, subtypeVal_preimage_inter_self, ← relFrontier_def]

/-- Intersecting $U$ on the left with $K$ leaves `relFrontier K U` unchanged. -/
@[simp]
lemma relFrontier_self_inter (K U : Set X) : relFrontier K (K ∩ U) = relFrontier K U := by
  rw [relFrontier_def, subtypeVal_preimage_self_inter, ← relFrontier_def]

/-- Ambient closure representation `relClosure K U = K ∩ closure (K ∩ U)`. -/
theorem relClosure_eq_inter_closure (K U : Set X) : relClosure K U = K ∩ closure (K ∩ U) := by
  rw [relClosure_def, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe, Subtype.image_preimage_coe]

/-- When $K$ is closed in $X$ and $U \subseteq K$, `relClosure K U = closure U`. -/
theorem relClosure_eq_closure {K U : Set X} (hK : IsClosed K) (hUK : U ⊆ K) :
    relClosure K U = closure U := by
  rw [relClosure_eq_inter_closure, inter_eq_right.mpr hUK,
    inter_eq_right.mpr (closure_minimal hUK hK)]

/-- When $K$ is closed in $X$, `relClosure K U` is closed in $X$. -/
theorem isClosed_relClosure {K : Set X} (hK : IsClosed K) (U : Set X) :
    IsClosed (relClosure K U) := by
  rw [relClosure_eq_inter_closure]; exact hK.inter isClosed_closure

/-- When $K$ is closed in $X$, `relFrontier K U` is closed in $X$. -/
theorem isClosed_relFrontier {K : Set X} (hK : IsClosed K) (U : Set X) :
    IsClosed (relFrontier K U) :=
  hK.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_frontier

/-- When $D$ is open in $X$, `relFrontier K (D ∩ K) = relClosure K (D ∩ K) \ (D ∩ K)`. -/
theorem relFrontier_open_inter_eq_diff {K D : Set X} (hD : IsOpen D) :
    relFrontier K (D ∩ K) = relClosure K (D ∩ K) \ (D ∩ K) := by
  have hs_open : IsOpen (((↑) : K → X) ⁻¹' (D ∩ K)) := by
    rw [subtypeVal_preimage_inter_self]; exact hD.preimage continuous_subtypeVal
  rw [relFrontier_def, hs_open.frontier_eq, image_sdiff Subtype.coe_injective, ← relClosure_def,
    Subtype.image_preimage_coe, inter_eq_right.mpr inter_subset_right]

end TopologicalSpace

/-- In a real seminormed space $E$, if $K \subseteq E$ is convex, $D \subseteq E$ is open,
$y \in D \cap K$, and `relClosure K (D ∩ K) ≠ K`, then `relFrontier K (D ∩ K)` is nonempty. -/
theorem nonempty_relFrontier_of_isOpen_of_mem_of_ne {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K D : Set E} {y : E} (hK : Convex ℝ K) (hD : IsOpen D)
    (hy : y ∈ D ∩ K) (hne : relClosure K (D ∩ K) ≠ K) :
    (relFrontier K (D ∩ K)).Nonempty := by
  rw [relFrontier_open_inter_eq_diff hD]
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h_empty
  let s : Set K := ((↑) : K → E) ⁻¹' D
  have hs_open : IsOpen s := hD.preimage continuous_subtypeVal
  have hs_closed : IsClosed s := isClosed_of_closure_subset fun z hz ↦ by
    have hz_mem : (z : E) ∈ relClosure K (D ∩ K) := by
      rw [relClosure_inter_self]; exact ⟨z, hz, rfl⟩
    exact (h_empty hz_mem).1
  let _ : PreconnectedSpace K := Subtype.preconnectedSpace hK.isPreconnected
  have hs_univ : s = Set.univ := IsClopen.eq_univ ⟨hs_closed, hs_open⟩ ⟨⟨y, hy.2⟩, hy.1⟩
  apply hne
  rw [relClosure_inter_self, relClosure_def, show ((↑) : K → E) ⁻¹' D = s from rfl, hs_univ,
    closure_univ, Subtype.coe_image_univ]

end RelativeConeTopology

section ConeTranslate

open Metric Set Topology

/-- Affine cone translate $K_y = \{x \in E \mid x - y \in K\}$ with vertex $y \in E$. -/
def coneTranslate {E : Type*} [Sub E] (y : E) (K : Set E) : Set E := {x : E | x - y ∈ K}

/-- Definitional equality expanding `coneTranslate y K` as `{x : E | x - y ∈ K}`. -/
lemma coneTranslate_def {E : Type*} [Sub E] (y : E) (K : Set E) :
    coneTranslate y K = {x : E | x - y ∈ K} := rfl

@[simp, grind =]
lemma mem_coneTranslate_iff {E : Type*} [Sub E] {y x : E} {K : Set E} :
    x ∈ coneTranslate y K ↔ x - y ∈ K := Iff.rfl

/-- Translating $K$ by $0$ in an additive group yields $K$. -/
@[simp]
lemma coneTranslate_zero {E : Type*} [AddGroup E] (K : Set E) : coneTranslate (0 : E) K = K := by
  ext x; simp

/-- Whenever $0 \in K$ in an additive group, the vertex $y$ belongs to `coneTranslate y K`. -/
lemma self_mem_coneTranslate {E : Type*} [AddGroup E] {y : E} {K : Set E} (h0 : (0 : E) ∈ K) :
    y ∈ coneTranslate y K := by simpa using h0

/-- In an additive commutative group, $y + v \in K_y$ if and only if $v \in K$. -/
lemma add_mem_coneTranslate_iff {E : Type*} [AddCommGroup E] {y v : E} {K : Set E} :
    y + v ∈ coneTranslate y K ↔ v ∈ K := by
  rw [mem_coneTranslate_iff, add_sub_cancel_left]

/-- In an additive commutative group, `coneTranslate y K` equals `(y + ·) '' K`. -/
theorem coneTranslate_eq_image_add {E : Type*} [AddCommGroup E] (y : E) (K : Set E) :
    coneTranslate y K = (y + ·) '' K := by
  ext x; simp only [mem_coneTranslate_iff, mem_image]
  exact ⟨fun hx ↦ ⟨x - y, hx, add_sub_cancel y x⟩,
    by rintro ⟨v, hv, rfl⟩; rwa [add_sub_cancel_left]⟩

/-- In a topological additive group, `coneTranslate y K` is closed whenever $K$ is closed. -/
theorem isClosed_coneTranslate {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousSub E]
    {y : E} {K : Set E} (hK : IsClosed K) : IsClosed (coneTranslate y K) :=
  hK.preimage (continuous_id.sub continuous_const)

/-- In a real vector space, `coneTranslate y K` is convex whenever $K$ is convex. -/
theorem convex_coneTranslate {E : Type*} [AddCommGroup E] [Module ℝ E] {y : E} {K : Set E}
    (hK : Convex ℝ K) : Convex ℝ (coneTranslate y K) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_coneTranslate_iff] at hx₁ hx₂ ⊢
  have hsub : a • x₁ + b • x₂ - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc a • x₁ + b • x₂ - y = a • x₁ + b • x₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub]; exact hK hx₁ hx₂ ha hb hab

section TopologicalAddCommGroup

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

private def coneTranslateHomeomorph (y : E) (K : Set E) : K ≃ₜ coneTranslate y K where
  toFun v := ⟨y + v.val, add_mem_coneTranslate_iff.mpr v.property⟩
  invFun x := ⟨x.val - y, x.property⟩
  left_inv v := Subtype.ext (add_sub_cancel_left y v.val)
  right_inv x := Subtype.ext (add_sub_cancel y x.val)
  continuous_toFun := (continuous_const.add continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.sub continuous_const).subtype_mk _

private lemma coneTranslateHomeomorph_apply (y : E) (K : Set E) (v : K) :
    coneTranslateHomeomorph y K v = ⟨y + v.val, add_mem_coneTranslate_iff.mpr v.property⟩ := rfl

private lemma coneTranslateHomeomorph_image_preimage (y : E) (K D : Set E) :
    coneTranslateHomeomorph y K '' (((↑) : K → E) ⁻¹' (((y + ·) ⁻¹' D) ∩ K)) =
      ((↑) : coneTranslate y K → E) ⁻¹' (D ∩ coneTranslate y K) := by
  ext ⟨x, hx⟩
  simp only [mem_image, Subtype.exists, mem_preimage, mem_inter_iff]
  refine ⟨?_, fun h ↦ ⟨x - y, hx, ⟨by simpa [add_sub_cancel] using h.1, hx⟩,
    Subtype.ext (add_sub_cancel y x)⟩⟩
  rintro ⟨v, hvK, ⟨hvD, -⟩, hv_eq⟩
  have hxv : y + v = x :=
    congrArg Subtype.val ((coneTranslateHomeomorph_apply y K ⟨v, hvK⟩).symm.trans hv_eq)
  exact ⟨hxv ▸ hvD, hx⟩

private lemma coe_image_coneTranslateHomeomorph (y : E) (K : Set E) (s : Set K) :
    ((↑) : coneTranslate y K → E) '' (coneTranslateHomeomorph y K '' s) =
      (y + ·) '' (((↑) : K → E) '' s) := by
  rw [← image_comp, ← image_comp]; rfl

/-- Translation homeomorphism transport identity for relative closures in `coneTranslate y K`. -/
theorem relClosure_coneTranslate_inter_eq (y : E) (K D : Set E) :
    relClosure (coneTranslate y K) (D ∩ coneTranslate y K) =
      (y + ·) '' relClosure K (((y + ·) ⁻¹' D) ∩ K) := by
  rw [relClosure_def, ← coneTranslateHomeomorph_image_preimage y K D,
    ← (coneTranslateHomeomorph y K).image_closure, coe_image_coneTranslateHomeomorph,
    ← relClosure_def]

/-- Translation homeomorphism transport identity for relative interiors in `coneTranslate y K`. -/
theorem relInterior_coneTranslate_inter_eq (y : E) (K D : Set E) :
    relInterior (coneTranslate y K) (D ∩ coneTranslate y K) =
      (y + ·) '' relInterior K (((y + ·) ⁻¹' D) ∩ K) := by
  rw [relInterior_def, ← coneTranslateHomeomorph_image_preimage y K D,
    ← (coneTranslateHomeomorph y K).image_interior, coe_image_coneTranslateHomeomorph,
    ← relInterior_def]

/-- Translation homeomorphism transport identity for relative boundaries in `coneTranslate y K`. -/
theorem relFrontier_coneTranslate_inter_eq (y : E) (K D : Set E) :
    relFrontier (coneTranslate y K) (D ∩ coneTranslate y K) =
      (y + ·) '' relFrontier K (((y + ·) ⁻¹' D) ∩ K) := by
  rw [relFrontier_def, ← coneTranslateHomeomorph_image_preimage y K D,
    ← (coneTranslateHomeomorph y K).image_frontier, coe_image_coneTranslateHomeomorph,
    ← relFrontier_def]

/-- Pointwise translation characterization of `relClosure` in `coneTranslate y K`. -/
theorem mem_relClosure_coneTranslate_inter_iff {y x : E} {K D : Set E} :
    x ∈ relClosure (coneTranslate y K) (D ∩ coneTranslate y K) ↔
      x - y ∈ relClosure K (((y + ·) ⁻¹' D) ∩ K) := by
  rw [relClosure_coneTranslate_inter_eq, mem_image]
  exact ⟨by rintro ⟨v, hv, rfl⟩; rwa [add_sub_cancel_left],
    fun hx ↦ ⟨x - y, hx, add_sub_cancel y x⟩⟩

/-- Pointwise translation characterization of `relFrontier` in `coneTranslate y K`. -/
theorem mem_relFrontier_coneTranslate_inter_iff {y x : E} {K D : Set E} :
    x ∈ relFrontier (coneTranslate y K) (D ∩ coneTranslate y K) ↔
      x - y ∈ relFrontier K (((y + ·) ⁻¹' D) ∩ K) := by
  rw [relFrontier_coneTranslate_inter_eq, mem_image]
  exact ⟨by rintro ⟨v, hv, rfl⟩; rwa [add_sub_cancel_left],
    fun hx ↦ ⟨x - y, hx, add_sub_cancel y x⟩⟩

end TopologicalAddCommGroup

end ConeTranslate

section RelativeBallCharacterization

open Filter Metric Set Topology

private lemma preimage_add_ball_self {E : Type*} [SeminormedAddCommGroup E] (y : E) (ρ : ℝ) :
    (y + ·) ⁻¹' Metric.ball y ρ = Metric.ball (0 : E) ρ := by
  ext v; simp only [mem_preimage, mem_ball, dist_self_add_left, dist_zero_right]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a proper closed convex cone $K \subseteq E$ in a real normed space and $\rho > 0$,
`relClosure K (ball 0 ρ ∩ K) = coneTruncatedBall K ρ`. -/
theorem relClosure_ball_inter_cone_eq_coneTruncatedBall {K : Set E} (hK : IsProperConvexCone K)
    {ρ : ℝ} (hρ : 0 < ρ) :
    relClosure K (Metric.ball 0 ρ ∩ K) = coneTruncatedBall K ρ := by
  rw [relClosure_eq_closure hK.isClosed inter_subset_right]
  refine Subset.antisymm (closure_minimal (fun z hz ↦ ⟨hz.2, (mem_ball_zero_iff.mp hz.1).le⟩)
    (isClosed_coneTruncatedBall hK ρ)) fun x hx ↦ ?_
  rw [mem_coneTruncatedBall_iff] at hx
  let t : ℕ → ℝ := fun n ↦ 1 - (2⁻¹ : ℝ) * (1 / ((n : ℝ) + 1))
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n ↦ by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    dsimp only [t]; linarith
  have ht_lt_one : ∀ n, t n < 1 := fun n ↦ by
    have hpos : 0 < (2⁻¹ : ℝ) * (1 / ((n : ℝ) + 1)) :=
      mul_pos (by norm_num) Nat.one_div_pos_of_nat
    dsimp only [t]; linarith
  have ht_lim : Tendsto t atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((2⁻¹ : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub h0
  have hsmul_lim : Tendsto (fun n ↦ t n • x) atTop (𝓝 x) := by
    simpa only [one_smul] using ht_lim.smul_const x
  refine mem_closure_of_tendsto hsmul_lim
    (Eventually.of_forall fun n ↦ ⟨?_, hK.smul_mem (ht_nonneg n) hx.1⟩)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (ht_nonneg n)]
  calc t n * ‖x‖ ≤ t n * ρ := mul_le_mul_of_nonneg_left hx.2 (ht_nonneg n)
    _ < 1 * ρ := mul_lt_mul_of_pos_right (ht_lt_one n) hρ
    _ = ρ := one_mul ρ

/-- For a proper closed convex cone $K \subseteq E$ in a real normed space and $\rho > 0$,
`relFrontier K (ball 0 ρ ∩ K) = {x ∈ K | ‖x‖ = ρ}`. -/
theorem relFrontier_ball_inter_cone_eq {K : Set E} (hK : IsProperConvexCone K) {ρ : ℝ}
    (hρ : 0 < ρ) :
    relFrontier K (Metric.ball 0 ρ ∩ K) = {x ∈ K | ‖x‖ = ρ} := by
  rw [relFrontier_open_inter_eq_diff isOpen_ball,
    relClosure_ball_inter_cone_eq_coneTruncatedBall hK hρ]
  ext x
  simp only [Set.mem_sdiff, mem_coneTruncatedBall_iff, mem_inter_iff, mem_ball_zero_iff,
    mem_ofPred_eq]
  exact ⟨fun ⟨⟨hxK, hxle⟩, hnot⟩ ↦ ⟨hxK, le_antisymm hxle (not_lt.mp fun hlt ↦ hnot ⟨hlt, hxK⟩)⟩,
    fun ⟨hxK, hxeq⟩ ↦ ⟨⟨hxK, hxeq.le⟩, fun h ↦ h.1.ne hxeq⟩⟩

/-- For a proper closed convex cone $K \subseteq E$ in a real normed space, $y \in E$, and
$\rho > 0$, `relClosure K_y (ball y ρ ∩ K_y) = {x ∈ K_y | ‖x - y‖ ≤ ρ}`. -/
theorem relClosure_ball_inter_coneTranslate_eq {K : Set E} (hK : IsProperConvexCone K) (y : E)
    {ρ : ℝ} (hρ : 0 < ρ) :
    relClosure (coneTranslate y K) (Metric.ball y ρ ∩ coneTranslate y K) =
      {x ∈ coneTranslate y K | ‖x - y‖ ≤ ρ} := by
  ext x
  rw [mem_relClosure_coneTranslate_inter_iff, preimage_add_ball_self,
    relClosure_ball_inter_cone_eq_coneTruncatedBall hK hρ, mem_coneTruncatedBall_iff]
  rfl

/-- For a proper closed convex cone $K \subseteq E$ in a real normed space, $y \in E$, and
$\rho > 0$, `relFrontier K_y (ball y ρ ∩ K_y) = {x ∈ K_y | ‖x - y‖ = ρ}`. -/
theorem relFrontier_ball_inter_coneTranslate_eq {K : Set E} (hK : IsProperConvexCone K) (y : E)
    {ρ : ℝ} (hρ : 0 < ρ) :
    relFrontier (coneTranslate y K) (Metric.ball y ρ ∩ coneTranslate y K) =
      {x ∈ coneTranslate y K | ‖x - y‖ = ρ} := by
  ext x
  rw [mem_relFrontier_coneTranslate_inter_iff, preimage_add_ball_self,
    relFrontier_ball_inter_cone_eq hK hρ]
  rfl

end RelativeBallCharacterization

section BirkhoffKelloggEigenvalue

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_strongDual_cone_unit {K D : Set E} (hK : IsProperConvexCone K)
    (h0D : (0 : E) ∈ D) (hne : relClosure K (D ∩ K) ≠ K) :
    ∃ (e : E) (ℓ : StrongDual ℝ E),
      e ∈ K ∧ ‖e‖ = 1 ∧ 0 < ‖ℓ‖ ∧ ∀ w ∈ K, ∀ c : ℝ, 0 ≤ c → c ≤ ‖ℓ‖ * ‖w + c • e‖ := by
  obtain ⟨w₀, hw₀K, hw₀S⟩ := Set.not_subset.mp fun hsub ↦
    hne (Subset.antisymm (relClosure_subset_left K (D ∩ K)) hsub)
  have h0S : (0 : E) ∈ relClosure K (D ∩ K) :=
    inter_subset_relClosure K (D ∩ K) ⟨⟨h0D, hK.zero_mem⟩, hK.zero_mem⟩
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀S (h0 ▸ h0S)
  let e : E := ‖w₀‖⁻¹ • w₀
  have heK : e ∈ K := hK.smul_mem (inv_nonneg.mpr (norm_nonneg w₀)) hw₀K
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  have hneg_e : -e ∉ K := fun hneK ↦ by
    have h0 := hK.eq_zero_of_neg_mem heK hneK
    rw [h0, norm_zero] at he_norm; norm_num at he_norm
  obtain ⟨f, u, hfe_lt, hfu⟩ := geometric_hahn_banach_point_closed hK.convex hK.isClosed hneg_e
  have hu_neg : u < 0 := by simpa only [map_zero] using hfu 0 hK.zero_mem
  have hfe_pos : 0 < f e := by
    have h1 : -f e < u := by simpa only [map_neg] using hfe_lt
    linarith
  have hf_nonneg : ∀ x ∈ K, 0 ≤ f x := by
    intro x hx; by_contra! hneg
    have hpos_neg : 0 < -f x := neg_pos.mpr hneg
    let t : ℝ := (|u| + 1) / (-f x)
    have hft : u < f (t • x) :=
      hfu (t • x) (hK.smul_mem (div_nonneg (by positivity) hpos_neg.le) hx)
    rw [map_smul, smul_eq_mul] at hft
    have hcalc : t * f x = -(|u| + 1) := by
      calc t * f x = -((|u| + 1) / (-f x) * (-f x)) := by dsimp only [t]; ring
        _ = -(|u| + 1) := by rw [div_mul_cancel₀ _ hpos_neg.ne']
    rw [hcalc] at hft; linarith [neg_le_abs u]
  let ℓ : StrongDual ℝ E := (f e)⁻¹ • f
  have hℓ_e : ℓ e = 1 := by simp only [ℓ, smul_apply, smul_eq_mul, inv_mul_cancel₀ hfe_pos.ne']
  have hℓ_nonneg : ∀ x ∈ K, 0 ≤ ℓ x := fun x hx ↦
    mul_nonneg (inv_nonneg.mpr hfe_pos.le) (hf_nonneg x hx)
  have hℓ_norm_pos : 0 < ‖ℓ‖ := by
    have hle := ℓ.le_opNorm e
    rw [hℓ_e, he_norm, Real.norm_eq_abs, abs_one, mul_one] at hle; linarith
  refine ⟨e, ℓ, heK, he_norm, hℓ_norm_pos, fun w hw c _ ↦ ?_⟩
  have h_eq : ℓ (w + c • e) = ℓ w + c := by rw [map_add, map_smul, smul_eq_mul, hℓ_e, mul_one]
  calc c ≤ ℓ w + c := by linarith [hℓ_nonneg w hw]
    _ = ℓ (w + c • e) := h_eq.symm
    _ ≤ ‖ℓ (w + c • e)‖ := le_abs_self _
    _ ≤ ‖ℓ‖ * ‖w + c • e‖ := ℓ.le_opNorm (w + c • e)

private lemma continuousOn_bkCutoff {K D : Set E} (hK : IsProperConvexCone K) (hD_open : IsOpen D)
    {R : ℝ} {e : E} (he_norm : ‖e‖ = 1) {M ε : ℝ} (hM_pos : 0 < M) (hε : 0 < ε)
    {F : E → E} (hF_cont : ContinuousOn F (relClosure K (D ∩ K)))
    (hF_cpt : IsCompact (closure (F '' relClosure K (D ∩ K)))) (k : ℕ) :
    let U : Set E := D ∩ K
    let S : Set E := relClosure K U
    let C : Set E := coneTruncatedBall K R
    let B : Set E := C \ U
    let θ : E → ℝ := fun x ↦ min M (((k : ℝ) + 1) * Metric.infDist x B)
    ContinuousOn (Set.indicator S (fun x ↦ θ x • (F x + ε • e))) C := by
  dsimp only
  let U : Set E := D ∩ K
  let S : Set E := relClosure K U
  let C : Set E := coneTruncatedBall K R
  let B : Set E := C \ U
  let θ : E → ℝ := fun x ↦ min M (((k : ℝ) + 1) * Metric.infDist x B)
  let W : E → E := Set.indicator S (fun x ↦ θ x • (F x + ε • e))
  change ContinuousOn W C
  have hS_closed : IsClosed S := isClosed_relClosure hK.isClosed U
  have hθ_cont : Continuous θ :=
    continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt B))
  have hθ_nonneg : ∀ x, 0 ≤ θ x := fun _ ↦
    le_min hM_pos.le (mul_nonneg (by positivity) Metric.infDist_nonneg)
  obtain ⟨L_raw, hL_raw⟩ := isBounded_iff_forall_norm_le.mp hF_cpt.isBounded
  let L : ℝ := max L_raw 0
  have hL_nonneg : 0 ≤ L := le_max_right L_raw 0
  have hF_norm_le : ∀ x ∈ S, ‖F x‖ ≤ L := fun x hx ↦
    (hL_raw (F x) (subset_closure (mem_image_of_mem F hx))).trans (le_max_left L_raw 0)
  have hW_norm_le : ∀ x, ‖W x‖ ≤ θ x * (L + ε) := fun x ↦ by
    dsimp only [W]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (hθ_nonneg x)]
      refine mul_le_mul_of_nonneg_left ?_ (hθ_nonneg x)
      calc ‖F x + ε • e‖ ≤ ‖F x‖ + ‖ε • e‖ := norm_add_le _ _
        _ ≤ L + ε := by
            rw [norm_smul, Real.norm_of_nonneg hε.le, he_norm, mul_one]
            linarith [hF_norm_le x hx]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (hθ_nonneg x) (by linarith [hL_nonneg])
  intro x₀ hx₀C
  by_cases hx₀S : x₀ ∈ S
  · by_cases hx₀U : x₀ ∈ U
    · have hS_nhds : S ∈ 𝓝[C] x₀ := mem_nhdsWithin.mpr ⟨D, hD_open, hx₀U.1,
        fun z ⟨hzD, hzC⟩ ↦ inter_subset_relClosure K U ⟨⟨hzD, hzC.1⟩, hzC.1⟩⟩
      have hF_x₀ : ContinuousWithinAt F C x₀ :=
        (hF_cont x₀ hx₀S).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, hS_nhds⟩)
      have hg_x₀ : ContinuousWithinAt (fun x ↦ θ x • (F x + ε • e)) C x₀ :=
        hθ_cont.continuousWithinAt.smul (hF_x₀.add continuousWithinAt_const)
      exact hg_x₀.congr_of_eventuallyEq
        (eventually_of_mem hS_nhds fun z hzS ↦ Set.indicator_of_mem hzS _)
        (Set.indicator_of_mem hx₀S _)
    · have hx₀B : x₀ ∈ B := ⟨hx₀C, hx₀U⟩
      have hθ0 : θ x₀ = 0 := by
        dsimp only [θ]; rw [Metric.infDist_zero_of_mem hx₀B, mul_zero, min_eq_right hM_pos.le]
      have hW0 : W x₀ = 0 := by dsimp only [W]; rw [Set.indicator_of_mem hx₀S, hθ0, zero_smul]
      have h_at : ContinuousAt W x₀ := by
        rw [ContinuousAt, hW0]
        exact squeeze_zero_norm hW_norm_le
          (by simpa only [hθ0, zero_mul] using (hθ_cont.tendsto x₀).mul_const (L + ε))
      exact h_at.continuousWithinAt
  · have hSc_nhds : Sᶜ ∈ 𝓝 x₀ := hS_closed.isOpen_compl.mem_nhds hx₀S
    have h_eq : (fun _ : E ↦ (0 : E)) =ᶠ[𝓝 x₀] W :=
      eventually_of_mem hSc_nhds fun z hz ↦ (Set.indicator_of_notMem hz _).symm
    exact (continuousAt_const.congr h_eq).continuousWithinAt

private lemma exists_approx_eigenvalue_birkhoffKellogg {K D : Set E} (hK : IsProperConvexCone K)
    (hD_open : IsOpen D) (h0D : (0 : E) ∈ D) {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hS_norm : ∀ x ∈ relClosure K (D ∩ K), ‖x‖ ≤ R₀)
    {e : E} (heK : e ∈ K) (he_norm : ‖e‖ = 1)
    {ℓ : StrongDual ℝ E} (hℓ_pos : 0 < ‖ℓ‖)
    (hℓ_bound : ∀ w ∈ K, ∀ c : ℝ, 0 ≤ c → c ≤ ‖ℓ‖ * ‖w + c • e‖)
    {F : E → E} (hF_cont : ContinuousOn F (relClosure K (D ∩ K)))
    (hF_maps : Set.MapsTo F (relClosure K (D ∩ K)) K)
    (hF_cpt : IsCompact (closure (F '' relClosure K (D ∩ K))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ relFrontier K (D ∩ K), ∃ μ : ℝ, 0 < μ ∧ x = μ • (F x + ε • e) := by
  let U : Set E := D ∩ K
  let S : Set E := relClosure K U
  let R : ℝ := R₀ + 1
  have hR_pos : 0 < R := by linarith
  let C : Set E := coneTruncatedBall K R
  let B : Set E := C \ U
  have h0U : (0 : E) ∈ U := ⟨h0D, hK.zero_mem⟩
  have h0S : (0 : E) ∈ S := inter_subset_relClosure K U ⟨h0U, hK.zero_mem⟩
  have hS_closed : IsClosed S := isClosed_relClosure hK.isClosed U
  have hC_closed : IsClosed C := isClosed_coneTruncatedBall hK R
  have hB_eq : B = C ∩ Dᶜ := by
    ext x
    simp only [B, C, U, Set.mem_sdiff, mem_coneTruncatedBall_iff, mem_inter_iff, mem_compl_iff]
    exact ⟨fun ⟨hxC, hn⟩ ↦ ⟨hxC, fun hxD ↦ hn ⟨hxD, hxC.1⟩⟩,
      fun ⟨hxC, hnD⟩ ↦ ⟨hxC, fun h ↦ hnD h.1⟩⟩
  have hB_closed : IsClosed B := hB_eq ▸ hC_closed.inter hD_open.isClosed_compl
  have hB_ne : B.Nonempty := by
    refine ⟨R • e, ⟨hK.smul_mem hR_pos.le heK, ?_⟩, fun hxU ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he_norm, mul_one]
    · have hle : ‖R • e‖ ≤ R₀ := hS_norm (R • e) (inter_subset_relClosure K U ⟨hxU, hxU.2⟩)
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he_norm, mul_one] at hle; linarith
  let M : ℝ := (R + 1) * ‖ℓ‖ / ε
  have hM_pos : 0 < M := div_pos (mul_pos (by linarith) hℓ_pos) hε
  have hM_large : ∀ x ∈ S, R < ‖M • (F x + ε • e)‖ := fun x hx ↦ by
    have h1 : M * ε ≤ ‖ℓ‖ * ‖M • F x + (M * ε) • e‖ :=
      hℓ_bound (M • F x) (hK.smul_mem hM_pos.le (hF_maps hx)) (M * ε) (mul_nonneg hM_pos.le hε.le)
    rw [show M • F x + (M * ε) • e = M • (F x + ε • e) by rw [smul_add, smul_smul],
      div_mul_cancel₀ _ hε.ne', mul_comm (R + 1) ‖ℓ‖] at h1
    linarith [le_of_mul_le_mul_left h1 hℓ_pos]
  let θ : ℕ → E → ℝ := fun k x ↦ min M (((k : ℝ) + 1) * Metric.infDist x B)
  let W : ℕ → E → E := fun k ↦ Set.indicator S (fun x ↦ θ k x • (F x + ε • e))
  let H : ℕ → E → E := fun k x ↦ TauCeti.radialRetraction R (W k x)
  have hθ_mem : ∀ k x, θ k x ∈ Set.Icc (0 : ℝ) M := fun _ _ ↦
    ⟨le_min hM_pos.le (mul_nonneg (by positivity) Metric.infDist_nonneg), min_le_left _ _⟩
  have hW_mem_K : ∀ k x, W k x ∈ K := fun k x ↦ by
    dsimp only [W]; by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact hK.smul_mem (hθ_mem k x).1 (hK.add_mem (hF_maps hx) (hK.smul_mem hε.le heK))
    · rw [Set.indicator_of_notMem hx]; exact hK.zero_mem
  have hr_cont : Continuous (TauCeti.radialRetraction (E := E) R) :=
    (TauCeti.lipschitzWith_radialRetraction hR_pos.le).continuous
  let K_W : Set E :=
    (fun p : ℝ × E ↦ p.1 • (p.2 + ε • e)) '' (Set.Icc (0 : ℝ) M ×ˢ closure (F '' S))
  have hKH_cpt : IsCompact (TauCeti.radialRetraction R '' K_W) :=
    ((isCompact_Icc.prod hF_cpt).image
      (continuous_fst.smul (continuous_snd.add continuous_const))).image hr_cont
  have hH_step : ∀ k : ℕ, ∃ x ∈ U,
      x = θ k x • (F x + ε • e) ∧ Metric.infDist x B < M / ((k : ℝ) + 1) := fun k ↦ by
    have hHk_cpt : IsCompact (closure (H k '' C)) := by
      refine hKH_cpt.of_isClosed_subset isClosed_closure
        (closure_minimal (image_subset_iff.mpr fun x _ ↦ ⟨W k x, ?_, rfl⟩) hKH_cpt.isClosed)
      dsimp only [W]; by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        exact ⟨(θ k x, F x), ⟨hθ_mem k x, subset_closure (mem_image_of_mem F hx)⟩, rfl⟩
      · rw [Set.indicator_of_notMem hx]
        exact ⟨(0, F 0), ⟨⟨le_rfl, hM_pos.le⟩, subset_closure (mem_image_of_mem F h0S)⟩,
          zero_smul ℝ _⟩
    have hWk_cont : ContinuousOn (W k) C :=
      continuousOn_bkCutoff hK hD_open he_norm hM_pos hε hF_cont hF_cpt k
    obtain ⟨xk, hxkC, hfp⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn hC_closed
      (convex_coneTruncatedBall hK R) ⟨0, zero_mem_coneTruncatedBall hK hR_pos.le⟩
      (hr_cont.comp_continuousOn hWk_cont)
      (fun x _ ↦ radialRetraction_mem_coneTruncatedBall hK hR_pos.le (hW_mem_K k x)) hHk_cpt
    have hxk_eq : TauCeti.radialRetraction R (W k xk) = xk := hfp.eq
    have hxkU : xk ∈ U := by
      by_contra hxk_notU
      have hxkB : xk ∈ B := ⟨hxkC, hxk_notU⟩
      have hθ0 : θ k xk = 0 := by
        dsimp only [θ]; rw [Metric.infDist_zero_of_mem hxkB, mul_zero, min_eq_right hM_pos.le]
      have hW0 : W k xk = 0 := by
        dsimp only [W]; by_cases hS : xk ∈ S
        · rw [Set.indicator_of_mem hS, hθ0, zero_smul]
        · rw [Set.indicator_of_notMem hS]
      rw [hW0, TauCeti.radialRetraction_of_norm_eq_zero norm_zero] at hxk_eq
      exact hxk_notU (hxk_eq ▸ h0U)
    have hxkS : xk ∈ S := inter_subset_relClosure K U ⟨hxkU, hxkU.2⟩
    have hWk_lt : ‖W k xk‖ < R := by
      by_contra! hge
      have hnormR : ‖xk‖ = R := by
        rw [← hxk_eq, TauCeti.norm_radialRetraction hR_pos.le, min_eq_right hge]
      linarith [hS_norm xk hxkS]
    have hfp_unret : xk = θ k xk • (F xk + ε • e) := by
      rw [TauCeti.radialRetraction_of_norm_le hWk_lt.le] at hxk_eq
      dsimp only [W] at hxk_eq; rw [Set.indicator_of_mem hxkS] at hxk_eq; exact hxk_eq.symm
    have hθ_lt_M : θ k xk < M := lt_of_le_of_ne (hθ_mem k xk).2 fun hEq ↦ by
      have hgt : R < ‖W k xk‖ := by
        dsimp only [W]; rw [Set.indicator_of_mem hxkS, hEq]; exact hM_large xk hxkS
      linarith
    have hprod_lt : ((k : ℝ) + 1) * Metric.infDist xk B < M := by
      by_contra! hge; exact hθ_lt_M.ne (min_eq_left hge)
    exact ⟨xk, hxkU, hfp_unret, (lt_div_iff₀' (by positivity)).mpr hprod_lt⟩
  choose xSeq hxSeqU hxSeq_eq hxSeq_dist using hH_step
  have hxSeqS : ∀ k, xSeq k ∈ S := fun k ↦ inter_subset_relClosure K U ⟨hxSeqU k, (hxSeqU k).2⟩
  obtain ⟨⟨μ_ε, z_ε⟩, ⟨hμ_mem, -⟩, φ, hφ_mono, hpair_lim⟩ :=
    (isCompact_Icc.prod hF_cpt).tendsto_subseq (x := fun k ↦ (θ k (xSeq k), F (xSeq k)))
      fun k ↦ ⟨hθ_mem k (xSeq k), subset_closure (mem_image_of_mem F (hxSeqS k))⟩
  have hθ_sub : Tendsto (fun k ↦ θ (φ k) (xSeq (φ k))) atTop (𝓝 μ_ε) :=
    (continuous_fst.tendsto (μ_ε, z_ε)).comp hpair_lim
  have hF_sub : Tendsto (fun k ↦ F (xSeq (φ k))) atTop (𝓝 z_ε) :=
    (continuous_snd.tendsto (μ_ε, z_ε)).comp hpair_lim
  let x_ε : E := μ_ε • (z_ε + ε • e)
  have hx_sub : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 x_ε) :=
    (hθ_sub.smul (hF_sub.add tendsto_const_nhds)).congr fun k ↦ (hxSeq_eq (φ k)).symm
  have hx_ε_S : x_ε ∈ S :=
    hS_closed.mem_of_tendsto hx_sub (Eventually.of_forall fun k ↦ hxSeqS (φ k))
  have hdist_zero : Tendsto (fun k ↦ Metric.infDist (xSeq (φ k)) B) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun k ↦ M * (1 / ((φ k : ℝ) + 1))) atTop (𝓝 (M * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    rw [mul_zero] at hmaj
    exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun k ↦ by simpa only [mul_one_div] using (hxSeq_dist (φ k)).le) hmaj
  have hx_ε_B : x_ε ∈ B := (hB_closed.mem_iff_infDist_zero hB_ne).mpr <|
    tendsto_nhds_unique (((Metric.continuous_infDist_pt B).tendsto x_ε).comp hx_sub) hdist_zero
  have hx_ε_front : x_ε ∈ relFrontier K U := by
    rw [relFrontier_open_inter_eq_diff hD_open]; exact ⟨hx_ε_S, hx_ε_B.2⟩
  have hz_eq : z_ε = F x_ε := tendsto_nhds_unique hF_sub <|
    (hF_cont x_ε hx_ε_S).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_sub, Eventually.of_forall fun k ↦ hxSeqS (φ k)⟩)
  have hμ_pos : 0 < μ_ε := lt_of_le_of_ne hμ_mem.1 fun h0 ↦
    hx_ε_B.2 ((by simp only [x_ε, ← h0, zero_smul] : x_ε = 0) ▸ h0U)
  refine ⟨x_ε, hx_ε_front, μ_ε, hμ_pos, ?_⟩
  rw [← hz_eq]

/-- **Centered Birkhoff--Kellogg eigenvalue theorem in cones**: in a real normed space $E$, let
$K \subseteq E$ be a proper closed convex cone and let $D \subseteq E$ be an open bounded set with
$0 \in D$ and `relClosure K (D ∩ K) ≠ K`. If $F \colon E \to E$ is continuous on
`relClosure K (D ∩ K)`, maps `relClosure K (D ∩ K)` into $K$ with compact image closure, and
satisfies $\inf_{x \in \partial_K(D \cap K)} \|F(x)\| > 0$, then there exist
$x \in \partial_K(D \cap K)$ and $\mu > 0$ such that $x = \mu F(x)$. -/
theorem exists_pos_eigenvalue_birkhoffKellogg_cone {K D : Set E} (hK : IsProperConvexCone K)
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (h0D : (0 : E) ∈ D)
    (hne : relClosure K (D ∩ K) ≠ K)
    {F : E → E} (hF_cont : ContinuousOn F (relClosure K (D ∩ K)))
    (hF_maps : Set.MapsTo F (relClosure K (D ∩ K)) K)
    (hF_cpt : IsCompact (closure (F '' relClosure K (D ∩ K))))
    (hF_inf : 0 < sInf ((fun x ↦ ‖F x‖) '' relFrontier K (D ∩ K))) :
    ∃ x ∈ relFrontier K (D ∩ K), ∃ μ : ℝ, 0 < μ ∧ x = μ • F x := by
  obtain ⟨e, ℓ, heK, he_norm, hℓ_pos, hℓ_bound⟩ := exists_strongDual_cone_unit hK h0D hne
  obtain ⟨R_raw, hR_raw⟩ := isBounded_iff_forall_norm_le.mp hD_bdd
  let R₀ : ℝ := max R_raw 0 + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let U : Set E := D ∩ K
  let S : Set E := relClosure K U
  have hS_norm : ∀ x ∈ S, ‖x‖ ≤ R₀ := by
    have hsub : S ⊆ closedBall (0 : E) R₀ := by
      rw [show S = K ∩ closure (K ∩ U) from relClosure_eq_inter_closure K U]
      refine inter_subset_right.trans (closure_minimal (fun z hz ↦ ?_) isClosed_closedBall)
      rw [mem_closedBall_zero_iff]; linarith [hR_raw z hz.2.1, le_max_left R_raw 0]
    exact fun x hx ↦ mem_closedBall_zero_iff.mp (hsub hx)
  let c₀ : ℝ := sInf ((fun x ↦ ‖F x‖) '' relFrontier K U)
  have hc₀_pos : 0 < c₀ := hF_inf
  have hbdd_inf : BddBelow ((fun x ↦ ‖F x‖) '' relFrontier K U) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg (F x)⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / c₀)
  let εSeq : ℕ → ℝ := fun n ↦ 1 / (((n + N₀ : ℕ) : ℝ) + 1)
  have hε_pos : ∀ n, 0 < εSeq n := fun _ ↦ Nat.one_div_pos_of_nat
  have hε_le : ∀ n, εSeq n ≤ c₀ / 2 := fun n ↦ by
    have hgt : 2 / c₀ < ((n + N₀ : ℕ) : ℝ) + 1 := by
      push_cast; linarith [hN₀, Nat.cast_nonneg (α := ℝ) n]
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have hmul : 2 < (((n + N₀ : ℕ) : ℝ) + 1) * c₀ := (div_lt_iff₀ hc₀_pos).mp hgt
    linarith [mul_comm c₀ (((n + N₀ : ℕ) : ℝ) + 1)]
  have hε_lim : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N₀)
  choose xSeq hxSeq_front μSeq hμSeq_pos hxSeq_eq using fun n ↦
    exists_approx_eigenvalue_birkhoffKellogg hK hD_open h0D hR₀_pos hS_norm heK he_norm hℓ_pos
      hℓ_bound hF_cont hF_maps hF_cpt (hε_pos n)
  have hxSeq_S : ∀ n, xSeq n ∈ S := fun n ↦ relFrontier_subset_relClosure K U (hxSeq_front n)
  let M_μ : ℝ := 2 * R₀ / c₀
  have hμSeq_mem : ∀ n, μSeq n ∈ Set.Icc (0 : ℝ) M_μ := fun n ↦ by
    refine ⟨(hμSeq_pos n).le, ?_⟩
    have h1 : c₀ ≤ ‖F (xSeq n)‖ := csInf_le hbdd_inf ⟨xSeq n, hxSeq_front n, rfl⟩
    have h2 : ‖F (xSeq n)‖ ≤ ‖F (xSeq n) + εSeq n • e‖ + ‖εSeq n • e‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (F (xSeq n) + εSeq n • e) (εSeq n • e)
    have h3 : ‖εSeq n • e‖ = εSeq n := by
      rw [norm_smul, Real.norm_of_nonneg (hε_pos n).le, he_norm, mul_one]
    have hpert_ge : c₀ / 2 ≤ ‖F (xSeq n) + εSeq n • e‖ := by linarith [hε_le n]
    have hx_norm_ge : μSeq n * (c₀ / 2) ≤ ‖xSeq n‖ := by
      rw [hxSeq_eq n, norm_smul, Real.norm_of_nonneg (hμSeq_pos n).le]
      exact mul_le_mul_of_nonneg_left hpert_ge (hμSeq_pos n).le
    exact (le_div_iff₀ hc₀_pos).mpr (by linarith [hS_norm (xSeq n) (hxSeq_S n)])
  obtain ⟨⟨μ_star, z_star⟩, ⟨hμ_star_mem, -⟩, ψ, hψ_mono, hpair_lim⟩ :=
    (isCompact_Icc.prod hF_cpt).tendsto_subseq (x := fun n ↦ (μSeq n, F (xSeq n)))
      fun n ↦ ⟨hμSeq_mem n, subset_closure (mem_image_of_mem F (hxSeq_S n))⟩
  have hμ_sub : Tendsto (fun k ↦ μSeq (ψ k)) atTop (𝓝 μ_star) :=
    (continuous_fst.tendsto (μ_star, z_star)).comp hpair_lim
  have hF_sub : Tendsto (fun k ↦ F (xSeq (ψ k))) atTop (𝓝 z_star) :=
    (continuous_snd.tendsto (μ_star, z_star)).comp hpair_lim
  have hε_sub : Tendsto (fun k ↦ εSeq (ψ k) • e) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_smul] using
      (hε_lim.comp hψ_mono.tendsto_atTop).smul_const e
  let x_star : E := μ_star • z_star
  have hx_sub : Tendsto (fun k ↦ xSeq (ψ k)) atTop (𝓝 x_star) := by
    have hsmul : Tendsto (fun k ↦ μSeq (ψ k) • (F (xSeq (ψ k)) + εSeq (ψ k) • e)) atTop
        (𝓝 (μ_star • (z_star + 0))) := hμ_sub.smul (hF_sub.add hε_sub)
    rw [add_zero] at hsmul
    exact hsmul.congr fun k ↦ (hxSeq_eq (ψ k)).symm
  have hx_star_front : x_star ∈ relFrontier K U :=
    (isClosed_relFrontier hK.isClosed U).mem_of_tendsto hx_sub
      (Eventually.of_forall fun k ↦ hxSeq_front (ψ k))
  have hx_star_S : x_star ∈ S := relFrontier_subset_relClosure K U hx_star_front
  have hz_eq : z_star = F x_star := tendsto_nhds_unique hF_sub <|
    (hF_cont x_star hx_star_S).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_sub, Eventually.of_forall fun k ↦ hxSeq_S (ψ k)⟩)
  have hμ_star_pos : 0 < μ_star := lt_of_le_of_ne hμ_star_mem.1 fun h0 ↦ by
    have hx0 : x_star = 0 := by simp only [x_star, ← h0, zero_smul]
    have hnotU : x_star ∉ U := ((relFrontier_open_inter_eq_diff hD_open).subset hx_star_front).2
    exact hnotU (hx0 ▸ ⟨h0D, hK.zero_mem⟩)
  refine ⟨x_star, hx_star_front, μ_star, hμ_star_pos, ?_⟩
  rw [← hz_eq]

/-- **Affine-cone Birkhoff--Kellogg eigenvalue theorem (Calamai--Infante)**: in a real normed space
$E$, let $K \subseteq E$ be a proper closed convex cone, let $y \in E$, and let $D \subseteq E$ be
an open bounded set with $y \in D \cap K_y$ and `relClosure K_y (D ∩ K_y) ≠ K_y` (where
$K_y = \text{coneTranslate } y\ K$). If $F \colon E \to E$ is continuous on
`relClosure K_y (D ∩ K_y)`, maps `relClosure K_y (D ∩ K_y)` into $K$ with compact image closure, and
satisfies $\inf_{x \in \partial_{K_y}(D \cap K_y)} \|F(x)\| > 0$, then there exist
$x \in \partial_{K_y}(D \cap K_y)$ and $\mu > 0$ such that $x = y + \mu F(x)$. -/
theorem exists_pos_eigenvalue_birkhoffKellogg_coneTranslate {K D : Set E} {y : E}
    (hK : IsProperConvexCone K) (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hyD : y ∈ D ∩ coneTranslate y K)
    (hne : relClosure (coneTranslate y K) (D ∩ coneTranslate y K) ≠ coneTranslate y K)
    {F : E → E}
    (hF_cont : ContinuousOn F (relClosure (coneTranslate y K) (D ∩ coneTranslate y K)))
    (hF_maps : Set.MapsTo F (relClosure (coneTranslate y K) (D ∩ coneTranslate y K)) K)
    (hF_cpt : IsCompact (closure (F '' relClosure (coneTranslate y K) (D ∩ coneTranslate y K))))
    (hF_inf : 0 < sInf ((fun x ↦ ‖F x‖) ''
      relFrontier (coneTranslate y K) (D ∩ coneTranslate y K))) :
    ∃ x ∈ relFrontier (coneTranslate y K) (D ∩ coneTranslate y K),
      ∃ μ : ℝ, 0 < μ ∧ x = y + μ • F x := by
  let D' : Set E := (y + ·) ⁻¹' D
  let F' : E → E := fun v ↦ F (y + v)
  have hD'_open : IsOpen D' := hD_open.preimage (continuous_const.add continuous_id)
  have hD'_bdd : Bornology.IsBounded D' := by
    rw [isBounded_iff_forall_norm_le] at hD_bdd ⊢
    obtain ⟨C, hC⟩ := hD_bdd
    refine ⟨C + ‖y‖, fun v hv ↦ ?_⟩
    calc ‖v‖ = ‖(y + v) - y‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖y + v‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ C + ‖y‖ := add_le_add_left (hC (y + v) hv) ‖y‖
  have h0D' : (0 : E) ∈ D' := by simpa only [D', mem_preimage, add_zero] using hyD.1
  have hne' : relClosure K (D' ∩ K) ≠ K := fun hEq ↦ hne <| by
    rw [relClosure_coneTranslate_inter_eq, show (y + ·) ⁻¹' D = D' from rfl, hEq,
      ← coneTranslate_eq_image_add]
  have h_img_cl : (y + ·) '' relClosure K (D' ∩ K) =
      relClosure (coneTranslate y K) (D ∩ coneTranslate y K) :=
    (relClosure_coneTranslate_inter_eq y K D).symm
  have h_img_fr : (y + ·) '' relFrontier K (D' ∩ K) =
      relFrontier (coneTranslate y K) (D ∩ coneTranslate y K) :=
    (relFrontier_coneTranslate_inter_eq y K D).symm
  have hF'_cont : ContinuousOn F' (relClosure K (D' ∩ K)) :=
    hF_cont.comp (continuous_const.add continuous_id).continuousOn
      (fun v hv ↦ h_img_cl ▸ mem_image_of_mem (y + ·) hv)
  have hF'_maps : Set.MapsTo F' (relClosure K (D' ∩ K)) K :=
    fun v hv ↦ hF_maps (h_img_cl ▸ mem_image_of_mem (y + ·) hv)
  have hF'_cpt : IsCompact (closure (F' '' relClosure K (D' ∩ K))) := by
    simpa only [F', ← Function.comp_def F (y + ·), image_comp, h_img_cl] using hF_cpt
  have hF'_inf : 0 < sInf ((fun v ↦ ‖F' v‖) '' relFrontier K (D' ∩ K)) := by
    simpa only [F', ← Function.comp_def (fun x ↦ ‖F x‖) (y + ·), image_comp, h_img_fr] using hF_inf
  obtain ⟨v, hv_front, μ, hμ_pos, hv_eq⟩ := exists_pos_eigenvalue_birkhoffKellogg_cone hK
    hD'_open hD'_bdd h0D' hne' hF'_cont hF'_maps hF'_cpt hF'_inf
  exact ⟨y + v, h_img_fr ▸ mem_image_of_mem (y + ·) hv_front, μ, hμ_pos, congrArg (y + ·) hv_eq⟩

/-- Ball specialization of the affine-cone Birkhoff--Kellogg theorem on $D = B(y, \rho)$
($\rho > 0$) for a nontrivial proper closed convex cone $K \subseteq E$. -/
theorem exists_pos_eigenvalue_birkhoffKellogg_coneTranslate_ball {K : Set E} {y : E} {ρ : ℝ}
    (hK : IsProperConvexCone K) (hK_ne : ∃ w ∈ K, w ≠ 0) (hρ : 0 < ρ) {F : E → E}
    (hF_cont : ContinuousOn F {x ∈ coneTranslate y K | ‖x - y‖ ≤ ρ})
    (hF_maps : Set.MapsTo F {x ∈ coneTranslate y K | ‖x - y‖ ≤ ρ} K)
    (hF_cpt : IsCompact (closure (F '' {x ∈ coneTranslate y K | ‖x - y‖ ≤ ρ})))
    (hF_inf : 0 < sInf ((fun x ↦ ‖F x‖) '' {x ∈ coneTranslate y K | ‖x - y‖ = ρ})) :
    ∃ x ∈ coneTranslate y K, ‖x - y‖ = ρ ∧ ∃ μ : ℝ, 0 < μ ∧ x = y + μ • F x := by
  have hcl := relClosure_ball_inter_coneTranslate_eq hK y hρ
  have hfr := relFrontier_ball_inter_coneTranslate_eq hK y hρ
  have hne : relClosure (coneTranslate y K) (Metric.ball y ρ ∩ coneTranslate y K) ≠
      coneTranslate y K := by
    rw [hcl]
    obtain ⟨w, hwK, hw_ne⟩ := hK_ne
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let z : E := y + ((ρ + 1) / ‖w‖) • w
    have hzK : z ∈ coneTranslate y K :=
      add_mem_coneTranslate_iff.mpr (hK.smul_mem (div_nonneg (by positivity) hw_pos.le) hwK)
    intro hEq
    have hz_le : ‖z - y‖ ≤ ρ := (hEq.symm ▸ hzK : z ∈ {x ∈ coneTranslate y K | ‖x - y‖ ≤ ρ}).2
    have hz_norm : ‖z - y‖ = ρ + 1 := by
      dsimp only [z]
      rw [add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg (by positivity) hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
    linarith
  obtain ⟨x, hx_fr, μ, hμ, hx_eq⟩ := exists_pos_eigenvalue_birkhoffKellogg_coneTranslate hK
    isOpen_ball isBounded_ball ⟨mem_ball_self hρ, self_mem_coneTranslate hK.zero_mem⟩ hne
    (hcl.symm ▸ hF_cont) (hcl.symm ▸ hF_maps) (hcl.symm ▸ hF_cpt) (hfr.symm ▸ hF_inf)
  rw [hfr] at hx_fr
  exact ⟨x, hx_fr.1, hx_fr.2, μ, hμ, hx_eq⟩

end BirkhoffKelloggEigenvalue

section WitnessesAndSharpness

open Filter Metric Set Topology

private lemma isCompact_closure_image_const {X Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (s : Set X) (c : Y) : IsCompact (closure ((fun _ : X ↦ c) '' s)) :=
  (isCompact_singleton (x := c)).of_isClosed_subset isClosed_closure
    (closure_minimal (by rintro _ ⟨_, -, rfl⟩; exact mem_singleton c) isClosed_singleton)

/-- Concrete positive two-dimensional realization of the affine-cone Birkhoff--Kellogg theorem on
$K = [0, \infty) \times [0, \infty) \subseteq \mathbb{R} \times \mathbb{R}$ with non-zero vertex
$y = (1, 2)$, open ball $D = B(y, 1)$, and $\mathcal{F}(x_1, x_2) = (x_1^2 + 1,\, x_2^2 + 2)$. -/
theorem exists_pos_eigenvalue_prod_Ici_coneTranslate_witness :
    let K : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
    let y : ℝ × ℝ := (1, 2)
    let D : Set (ℝ × ℝ) := Metric.ball y 1
    let F : ℝ × ℝ → ℝ × ℝ := fun x ↦ (x.1 ^ 2 + 1, x.2 ^ 2 + 2)
    y ≠ 0 ∧
      ∃ x ∈ relFrontier (coneTranslate y K) (D ∩ coneTranslate y K),
        ∃ μ : ℝ, 0 < μ ∧ x = y + μ • F x := by
  dsimp only
  let K : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
  let y : ℝ × ℝ := (1, 2)
  let F : ℝ × ℝ → ℝ × ℝ := fun x ↦ (x.1 ^ 2 + 1, x.2 ^ 2 + 2)
  have hy_ne : y ≠ 0 := by intro h; have := congrArg Prod.fst h; norm_num [y] at this
  refine ⟨hy_ne, ?_⟩
  have hK : IsProperConvexCone K := isProperConvexCone_prod_Ici
  have hK_ne : ∃ w ∈ K, w ≠ 0 :=
    ⟨(1, 0), ⟨by norm_num, by norm_num⟩, by intro h; have := congrArg Prod.fst h; norm_num at this⟩
  have hF_cont : Continuous F :=
    (continuous_fst.pow 2 |>.add continuous_const).prodMk
      (continuous_snd.pow 2 |>.add continuous_const)
  let S : Set (ℝ × ℝ) := {x ∈ coneTranslate y K | ‖x - y‖ ≤ (1 : ℝ)}
  have hS_sub : S ⊆ closedBall y 1 := fun x hx ↦ by rw [mem_closedBall, dist_eq_norm]; exact hx.2
  have hF_cpt : IsCompact (closure (F '' S)) := by
    have hK0 : IsCompact (F '' closedBall y 1) := (isCompact_closedBall y 1).image hF_cont
    exact hK0.of_isClosed_subset isClosed_closure (closure_minimal (image_mono hS_sub) hK0.isClosed)
  have hF_maps : Set.MapsTo F S K :=
    fun _ _ ↦ ⟨Set.mem_Ici.mpr (by positivity), Set.mem_Ici.mpr (by positivity)⟩
  let Fr : Set (ℝ × ℝ) := {x ∈ coneTranslate y K | ‖x - y‖ = (1 : ℝ)}
  have hFr_ne : Fr.Nonempty :=
    ⟨(2, 2), by simp [K, y], by simp only [y, Prod.norm_def]; norm_num⟩
  have hF_inf : 0 < sInf ((fun x ↦ ‖F x‖) '' Fr) := by
    have h1 : (1 : ℝ) ≤ sInf ((fun x ↦ ‖F x‖) '' Fr) := by
      refine le_csInf (hFr_ne.image _) ?_
      rintro _ ⟨x, -, rfl⟩
      have hfst : 1 ≤ |x.1 ^ 2 + 1| := by
        rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg x.1]
      exact hfst.trans (le_max_left _ _)
    linarith
  obtain ⟨x, hxK, hxnorm, μ, hμ, hxeq⟩ := exists_pos_eigenvalue_birkhoffKellogg_coneTranslate_ball
    hK hK_ne zero_lt_one hF_cont.continuousOn hF_maps hF_cpt hF_inf
  refine ⟨x, ?_, μ, hμ, hxeq⟩
  rw [relFrontier_ball_inter_coneTranslate_eq hK y zero_lt_one]
  exact ⟨hxK, hxnorm⟩

/-- The trivial singleton $\{0\} \subseteq E$ in any real normed space is a proper closed convex
cone. -/
lemma isProperConvexCone_singleton_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsProperConvexCone ({(0 : E)} : Set E) :=
  ⟨isClosed_singleton, convex_singleton 0, mem_singleton 0,
    by rintro c - _ rfl; simp, by rintro _ rfl -; rfl⟩

/-- For $K = \{0\} \subseteq \mathbb{R}$ and $D = B(0, 1)$, `relClosure {0} (ball 0 1 ∩ {0}) = {0}`
and `relFrontier {0} (ball 0 1 ∩ {0}) = ∅`. -/
lemma relClosure_ball_inter_singleton_zero_eq :
    relClosure ({(0 : ℝ)} : Set ℝ) (Metric.ball (0 : ℝ) 1 ∩ {(0 : ℝ)}) = {(0 : ℝ)} ∧
      relFrontier ({(0 : ℝ)} : Set ℝ) (Metric.ball (0 : ℝ) 1 ∩ {(0 : ℝ)}) = ∅ := by
  have hcl : relClosure ({(0 : ℝ)} : Set ℝ) (Metric.ball (0 : ℝ) 1 ∩ {(0 : ℝ)}) = {(0 : ℝ)} := by
    rw [relClosure_ball_inter_cone_eq_coneTruncatedBall isProperConvexCone_singleton_zero
      zero_lt_one]
    ext x; simp only [mem_coneTruncatedBall_iff, mem_singleton_iff]
    exact ⟨fun hx ↦ hx.1, by rintro rfl; simp⟩
  refine ⟨hcl, ?_⟩
  rw [relFrontier_ball_inter_cone_eq isProperConvexCone_singleton_zero zero_lt_one]
  ext x; simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
  rintro rfl; norm_num

/-- Sharpness of `relClosure K (D ∩ K) ≠ K`: on $K = \{0\} \subseteq \mathbb{R}$ with
$D = B(0, 1)$ and $F \equiv 0$, $D$ is open and bounded with $0 \in D$, $F$ is continuous into $K$
with compact image closure, and $\|F(x)\| \ge 1$ holds vacuously on `relFrontier K (D ∩ K)`, yet
no $x \in \partial_K(D \cap K)$ and $\mu > 0$ satisfy $x = \mu F(x)$. -/
theorem not_exists_pos_eigenvalue_birkhoffKellogg_singleton_zero :
    let K : Set ℝ := {(0 : ℝ)}
    let D : Set ℝ := Metric.ball (0 : ℝ) 1
    let F : ℝ → ℝ := fun _ ↦ 0
    IsProperConvexCone K ∧ IsOpen D ∧ Bornology.IsBounded D ∧ (0 : ℝ) ∈ D ∧
      ContinuousOn F (relClosure K (D ∩ K)) ∧ Set.MapsTo F (relClosure K (D ∩ K)) K ∧
      IsCompact (closure (F '' relClosure K (D ∩ K))) ∧
      (∀ x ∈ relFrontier K (D ∩ K), (1 : ℝ) ≤ ‖F x‖) ∧
      ¬ (∃ x ∈ relFrontier K (D ∩ K), ∃ μ : ℝ, 0 < μ ∧ x = μ • F x) := by
  dsimp only
  obtain ⟨-, hfr⟩ := relClosure_ball_inter_singleton_zero_eq
  refine ⟨isProperConvexCone_singleton_zero, isOpen_ball, isBounded_ball, mem_ball_self zero_lt_one,
    continuousOn_const, fun _ _ ↦ mem_singleton 0, isCompact_closure_image_const _ 0, ?_, ?_⟩
  · rw [hfr]; rintro _ ⟨⟩
  · rw [hfr]; rintro ⟨_, ⟨⟩, _⟩

/-- Sharpness of $\inf_{\partial_K(D \cap K)} \|F(x)\| > 0$: on $K = [0, \infty) \subseteq
\mathbb{R}$ with $D = B(0, 1)$ and $F \equiv 0$, every other hypothesis of
`exists_pos_eigenvalue_birkhoffKellogg_cone` holds, yet no $x \in \partial_K(D \cap K)$ and
$\mu > 0$ satisfy $x = \mu F(x)$. -/
theorem not_exists_pos_eigenvalue_birkhoffKellogg_const_zero_Ici :
    let K : Set ℝ := Set.Ici (0 : ℝ)
    let D : Set ℝ := Metric.ball (0 : ℝ) 1
    let F : ℝ → ℝ := fun _ ↦ 0
    IsProperConvexCone K ∧ IsOpen D ∧ Bornology.IsBounded D ∧ (0 : ℝ) ∈ D ∧
      relClosure K (D ∩ K) ≠ K ∧ ContinuousOn F (relClosure K (D ∩ K)) ∧
      Set.MapsTo F (relClosure K (D ∩ K)) K ∧
      IsCompact (closure (F '' relClosure K (D ∩ K))) ∧
      ¬ (∃ x ∈ relFrontier K (D ∩ K), ∃ μ : ℝ, 0 < μ ∧ x = μ • F x) := by
  dsimp only
  refine ⟨isProperConvexCone_Ici, isOpen_ball, isBounded_ball, mem_ball_self zero_lt_one, ?_,
    continuousOn_const, fun _ _ ↦ le_rfl, isCompact_closure_image_const _ 0, ?_⟩
  · rw [relClosure_ball_inter_cone_eq_coneTruncatedBall isProperConvexCone_Ici zero_lt_one]
    intro hEq
    have h2 : (2 : ℝ) ∈ coneTruncatedBall (Set.Ici (0 : ℝ)) 1 :=
      hEq.symm ▸ (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
    rw [mem_coneTruncatedBall_iff, Real.norm_eq_abs] at h2; norm_num at h2
  · rw [relFrontier_ball_inter_cone_eq isProperConvexCone_Ici zero_lt_one]
    rintro ⟨x, ⟨-, hxnorm⟩, μ, -, hxeq⟩
    rw [smul_zero] at hxeq; rw [hxeq, norm_zero] at hxnorm; norm_num at hxnorm

/-- Sharpness of $y \in D \cap K_y$ in `exists_pos_eigenvalue_birkhoffKellogg_coneTranslate`: on
$K = [0, \infty) \times [0, \infty) \subseteq \mathbb{R} \times \mathbb{R}$ with $y = (1, 1)$,
$D = B((3, 1), 1)$, and $\mathcal{F} \equiv (0, 1)$, all eight remaining hypotheses hold (including
$0 < \inf_{\partial_{K_y}(D \cap K_y)} \|\mathcal{F}(x)\|$), yet no
$x \in \partial_{K_y}(D \cap K_y)$ and $\mu > 0$ satisfy $x = y + \mu \mathcal{F}(x)$. -/
theorem not_exists_pos_eigenvalue_coneTranslate_of_vertex_notMem :
    let K : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
    let y : ℝ × ℝ := (1, 1)
    let D : Set (ℝ × ℝ) := Metric.ball ((3, 1) : ℝ × ℝ) 1
    let F : ℝ × ℝ → ℝ × ℝ := fun _ ↦ (0, 1)
    IsProperConvexCone K ∧ IsOpen D ∧ Bornology.IsBounded D ∧
      y ∉ D ∩ coneTranslate y K ∧
      relClosure (coneTranslate y K) (D ∩ coneTranslate y K) ≠ coneTranslate y K ∧
      ContinuousOn F (relClosure (coneTranslate y K) (D ∩ coneTranslate y K)) ∧
      Set.MapsTo F (relClosure (coneTranslate y K) (D ∩ coneTranslate y K)) K ∧
      IsCompact (closure (F '' relClosure (coneTranslate y K) (D ∩ coneTranslate y K))) ∧
      0 < sInf ((fun x ↦ ‖F x‖) '' relFrontier (coneTranslate y K) (D ∩ coneTranslate y K)) ∧
      ¬ (∃ x ∈ relFrontier (coneTranslate y K) (D ∩ coneTranslate y K),
        ∃ μ : ℝ, 0 < μ ∧ x = y + μ • F x) := by
  dsimp only
  let K : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
  let y : ℝ × ℝ := (1, 1)
  let c : ℝ × ℝ := (3, 1)
  let D : Set (ℝ × ℝ) := Metric.ball c 1
  let F : ℝ × ℝ → ℝ × ℝ := fun _ ↦ (0, 1)
  have hKy_closed : IsClosed (coneTranslate y K) :=
    isClosed_coneTranslate isProperConvexCone_prod_Ici.isClosed
  have hcl_sub : relClosure (coneTranslate y K) (D ∩ coneTranslate y K) ⊆ closedBall c 1 := by
    rw [relClosure_eq_closure hKy_closed inter_subset_right]
    exact closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨isProperConvexCone_prod_Ici, isOpen_ball, isBounded_ball, ?_, ?_, continuousOn_const,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, isCompact_closure_image_const _ ((0, 1) : ℝ × ℝ), ?_, ?_⟩
  · intro hyD
    have hd : dist y c < 1 := hyD.1
    rw [dist_eq_norm] at hd; simp only [y, c, Prod.norm_def] at hd; norm_num at hd
  · intro hEq
    have h5 : ((5, 1) : ℝ × ℝ) ∈ coneTranslate y K := by simp [K, y]
    have hcb : ((5, 1) : ℝ × ℝ) ∈ closedBall c 1 := hcl_sub (hEq.symm ▸ h5)
    rw [mem_closedBall, dist_eq_norm] at hcb; simp only [c, Prod.norm_def] at hcb; norm_num at hcb
  · have h21_front :
        ((2, 1) : ℝ × ℝ) ∈ relFrontier (coneTranslate y K) (D ∩ coneTranslate y K) := by
      rw [relFrontier_open_inter_eq_diff isOpen_ball,
        relClosure_eq_closure hKy_closed inter_subset_right]
      refine ⟨?_, fun hmem ↦ ?_⟩
      · let z : ℕ → ℝ × ℝ := fun n ↦ (2 + (2⁻¹ : ℝ) * (1 / ((n : ℝ) + 1)), 1)
        have hz_lim : Tendsto z atTop (𝓝 ((2, 1) : ℝ × ℝ)) := by
          have h0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) * (1 / ((n : ℝ) + 1))) atTop
              (𝓝 ((2⁻¹ : ℝ) * 0)) :=
            tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
          have hfst : Tendsto (fun n : ℕ ↦ 2 + (2⁻¹ : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 2) := by
            simpa only [mul_zero, add_zero] using tendsto_const_nhds.add h0
          exact hfst.prodMk_nhds tendsto_const_nhds
        refine mem_closure_of_tendsto hz_lim (Eventually.of_forall fun n ↦ ⟨?_, ?_⟩)
        · rw [mem_ball, dist_eq_norm]
          have hpos : 0 < (2⁻¹ : ℝ) * (1 / ((n : ℝ) + 1)) :=
            mul_pos (by norm_num) Nat.one_div_pos_of_nat
          have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          simp only [z, c, Prod.fst_sub, Prod.snd_sub, sub_self, Prod.norm_def, Real.norm_eq_abs,
            abs_zero, max_lt_iff, zero_lt_one, and_true]
          rw [abs_lt]; constructor <;> linarith
        · simp only [z, y, K, mem_coneTranslate_iff, mem_prod, mem_Ici, Prod.fst_sub, Prod.snd_sub,
            sub_self, le_refl, and_true]
          have hpos : 0 ≤ (2⁻¹ : ℝ) * (1 / ((n : ℝ) + 1)) :=
            mul_nonneg (by norm_num) Nat.one_div_pos_of_nat.le
          linarith
      · have hd : dist ((2, 1) : ℝ × ℝ) c < 1 := hmem.1
        rw [dist_eq_norm] at hd; simp only [c, Prod.norm_def] at hd; norm_num at hd
    have hnormF : ∀ x : ℝ × ℝ, ‖F x‖ = 1 := fun _ ↦ by simp only [F, Prod.norm_def]; norm_num
    have h1 : (1 : ℝ) ≤ sInf ((fun x ↦ ‖F x‖) ''
        relFrontier (coneTranslate y K) (D ∩ coneTranslate y K)) := by
      refine le_csInf ⟨‖F (2, 1)‖, mem_image_of_mem _ h21_front⟩ ?_
      rintro _ ⟨x, -, rfl⟩; exact (hnormF x).ge
    linarith
  · rintro ⟨x, hx_fr, μ, -, hxeq⟩
    have hcb : x ∈ closedBall c 1 :=
      hcl_sub (relFrontier_subset_relClosure (coneTranslate y K) (D ∩ coneTranslate y K) hx_fr)
    rw [mem_closedBall, dist_eq_norm] at hcb
    have hxfst : x.1 = 1 := by
      have := congrArg Prod.fst hxeq
      simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero] using this
    have hdfst : |x.1 - 3| ≤ 1 := by
      have hmax : max ‖x.1 - 3‖ ‖x.2 - 1‖ ≤ 1 := by
        simpa only [c, Prod.norm_def, Prod.fst_sub, Prod.snd_sub] using hcb
      simpa only [Real.norm_eq_abs] using (le_max_left _ _).trans hmax
    rw [hxfst] at hdfst; norm_num at hdfst

end WitnessesAndSharpness
