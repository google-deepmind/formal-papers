module

public import PaperLib.Combinatorics.Polytope.CubeCover.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Affine Hyperplane Geometry, Skew Cube Covers, and Hypercube Edge Slicing

Intrinsic affine-geometric foundation for codimension-one affine hyperplanes, normal vectors in real
inner product spaces, skew hyperplane covers of $\{0, 1\}^\iota \subseteq \mathbb{R}^\iota$, and
edge-slicing families of $[0, 1]^\iota$:

1. **Affine hyperplanes and normal vectors (`PaperLib.AffineSubspace`)**:
   `PaperLib.AffineSubspace.IsHyperplane` (nonempty affine subspaces with coatom direction over any
   division ring), codimension-$1$ characterization under `[FiniteDimensional K V]`, inner-product
   hyperplanes `PaperLib.AffineSubspace.innerEqHyperplane`, normal vectors
   `PaperLib.AffineSubspace.IsNormalVec`, scalar uniqueness of normals in arbitrary real inner
   product spaces, and normal existence in finite dimensions.
2. **Euclidean hypercube vertices, coordinate flips, and skew covers (`PaperLib.BooleanCube`)**:
   `PaperLib.BooleanCube.euclidVertex`, `PaperLib.BooleanCube.hypercubeVertices`,
   `PaperLib.BooleanCube.vecSupport`, `PaperLib.BooleanCube.flipCoord`, active normal coordinates
   `PaperLib.BooleanCube.HasNonzeroNormalCoord` and incident-edge characterizations,
   `PaperLib.BooleanCube.IsAffineCubeCover`, `PaperLib.BooleanCube.IsSkewCubeCover`, minimum cover
   size $2$, and the affine Alon–Füredi non-covering theorem
   `PaperLib.BooleanCube.card_le_of_affine_cover_sdiff_singleton`.
3. **Hypercube edge slicing, monotone normals, integer wiggling, and O'Neil–Saks conjecture**:
   `PaperLib.BooleanCube.IsHypercubeEdge`, `PaperLib.BooleanCube.SlicesEdge`, boundary exclusion and
   sign-change characterization, `PaperLib.BooleanCube.SlicesAllEdges`, $|\iota|$ mid-hyperplane
   witness and $2$-face parity obstruction, monotone-normal bound
   `PaperLib.BooleanCube.card_le_card_of_hasNonnegNormal_slicesAllEdges`, integer-normal
   perturbation `PaperLib.BooleanCube.exists_hasIntNormal_slicesAllEdges_card_le`, and
   `PaperLib.BooleanCube.EdgeSlicingLinearConjecture`.

## Main declarations

- `PaperLib.AffineSubspace.IsHyperplane`,
  `PaperLib.AffineSubspace.isHyperplane_iff_finrank_direction_add_one_eq`,
  `PaperLib.AffineSubspace.innerEqHyperplane`, `PaperLib.AffineSubspace.IsNormalVec`,
  `PaperLib.AffineSubspace.IsNormalVec.exists_smul_eq`,
  `PaperLib.AffineSubspace.IsHyperplane.exists_isNormalVec`.
- `PaperLib.BooleanCube.euclidVertex`, `PaperLib.BooleanCube.hypercubeVertices`,
  `PaperLib.BooleanCube.vecSupport`, `PaperLib.BooleanCube.flipCoord`,
  `PaperLib.BooleanCube.HasNonzeroNormalCoord`, `PaperLib.BooleanCube.IsAffineCubeCover`,
  `PaperLib.BooleanCube.IsSkewCubeCover`,
  `PaperLib.BooleanCube.card_le_of_affine_cover_sdiff_singleton`.
- `PaperLib.BooleanCube.IsHypercubeEdge`, `PaperLib.BooleanCube.SlicesEdge`,
  `PaperLib.BooleanCube.SlicesAllEdges`, `PaperLib.BooleanCube.slicesEdge_innerEqHyperplane_iff`,
  `PaperLib.BooleanCube.two_le_card_of_slicesAllEdges`, `PaperLib.BooleanCube.HasNonnegNormal`,
  `PaperLib.BooleanCube.card_le_card_of_hasNonnegNormal_slicesAllEdges`,
  `PaperLib.BooleanCube.HasIntNormal`,
  `PaperLib.BooleanCube.exists_hasIntNormal_slicesAllEdges_card_le`.
- `PaperLib.BooleanCube.EdgeSlicingLinearConjectureFor`,
  `PaperLib.BooleanCube.EdgeSlicingLinearConjecture`,
  `PaperLib.BooleanCube.edgeSlicingLinearConjecture_iff_hasIntNormal`.

## References

* Lisa Sauermann, Zixuan Xu, *Nondegenerate hyperplane covers of the hypercube*,
  arXiv:2507.00773 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.AffineSubspace

/-! ### 1. Affine Hyperplanes Over Division Rings -/

section DivisionRing
variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- An affine subspace `H` of `P` is an **affine hyperplane** if it is nonempty and its direction
submodule `H.direction` is a coatom in `Submodule K V`. -/
@[expose] def IsHyperplane (H : AffineSubspace K P) : Prop :=
  (H : Set P).Nonempty ∧ IsCoatom H.direction

lemma isHyperplane_def (H : AffineSubspace K P) :
    IsHyperplane H = ((H : Set P).Nonempty ∧ IsCoatom H.direction) := rfl

@[simp, grind =] lemma isHyperplane_iff (H : AffineSubspace K P) :
    IsHyperplane H ↔ (H : Set P).Nonempty ∧ IsCoatom H.direction := Iff.rfl

/-- Every affine hyperplane is nonempty. -/
lemma IsHyperplane.nonempty {H : AffineSubspace K P} (hH : IsHyperplane H) :
    (H : Set P).Nonempty := hH.1

/-- The direction of an affine hyperplane is a coatom in the subspace lattice of `V`. -/
lemma IsHyperplane.isCoatom_direction {H : AffineSubspace K P} (hH : IsHyperplane H) :
    IsCoatom H.direction := hH.2

/-- An affine hyperplane is never equal to the whole affine space `⊤`. -/
lemma IsHyperplane.ne_top {H : AffineSubspace K P} (hH : IsHyperplane H) : H ≠ ⊤ := by
  rintro rfl; obtain ⟨p, _⟩ := hH.nonempty; have : Nonempty P := ⟨p⟩
  exact hH.isCoatom_direction.1 (_root_.AffineSubspace.direction_top K V P)

/-- The empty affine subspace `⊥` is not an affine hyperplane. -/
lemma not_isHyperplane_bot : ¬ IsHyperplane (⊥ : AffineSubspace K P) := by
  rintro ⟨⟨p, hp⟩, _⟩; simp at hp

/-- The whole affine space `⊤` is not an affine hyperplane. -/
lemma not_isHyperplane_top : ¬ IsHyperplane (⊤ : AffineSubspace K P) := fun h ↦ h.ne_top rfl

/-- A subsingleton affine space contains no affine hyperplanes. -/
lemma not_isHyperplane_of_subsingleton [Subsingleton P] (H : AffineSubspace K P) :
    ¬ IsHyperplane H := by
  intro h; obtain ⟨p, _⟩ := h.nonempty
  have htop : H.direction = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have hv : v +ᵥ p = p := Subsingleton.elim _ _
    have hv0 : v = 0 := by rw [← vadd_vsub v p, hv, vsub_self]
    exact hv0 ▸ H.direction.zero_mem
  exact h.isCoatom_direction.1 htop

private lemma isCoatom_iff_finrank_add_one_eq [FiniteDimensional K V] (W : Submodule K V) :
    IsCoatom W ↔ Module.finrank K W + 1 = Module.finrank K V := by
  refine ⟨fun hW ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨v, _, hvW⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hW.1)
    have hv0 : v ≠ 0 := fun h0 ↦ hvW (h0 ▸ W.zero_mem)
    have hsup_gt : W < W ⊔ Submodule.span K ({v} : Set V) :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        hvW (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have hsup_top : W ⊔ Submodule.span K ({v} : Set V) = ⊤ := hW.2 _ hsup_gt
    have hinf_bot : W ⊓ Submodule.span K ({v} : Set V) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · have hv_mem : c⁻¹ • (c • v) ∈ W := W.smul_mem c⁻¹ hx.1
        rw [inv_smul_smul₀ hc] at hv_mem; exact absurd hv_mem hvW
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K ({v} : Set V))
    rw [hsup_top, hinf_bot, finrank_top, finrank_bot, add_zero,
      finrank_span_singleton hv0] at hgrass
    exact hgrass.symm
  · refine ⟨fun htop ↦ by rw [htop, finrank_top] at hfin; omega, fun U hWU ↦ ?_⟩
    have hlt := Submodule.finrank_lt_finrank_of_lt hWU
    have hle := Submodule.finrank_le U
    exact Submodule.eq_top_of_finrank_eq (by omega)

/-- In finite dimensions, an affine subspace `H` is an affine hyperplane if and only if `H` is
nonempty and `Module.finrank K H.direction + 1 = Module.finrank K V`. -/
theorem isHyperplane_iff_finrank_direction_add_one_eq [FiniteDimensional K V]
    (H : AffineSubspace K P) :
    IsHyperplane H ↔
      (H : Set P).Nonempty ∧ Module.finrank K H.direction + 1 = Module.finrank K V := by
  rw [isHyperplane_iff, isCoatom_iff_finrank_add_one_eq]

end DivisionRing

/-! ### 2. Inner-Product Hyperplanes and Normal Vectors -/

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine subspace `{x : E | ⟪a, x⟫ = b}` in a real inner product space `E`. When `a ≠ 0`,
this is an affine hyperplane with normal vector `a`. -/
@[expose] noncomputable def innerEqHyperplane (a : E) (b : ℝ) : AffineSubspace ℝ E where
  carrier := {x : E | ⟪a, x⟫ = b}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ h₁ h₂ h₃ := by
    change ⟪a, t • (p₁ - p₂) + p₃⟫ = b
    rw [inner_add_right, inner_smul_right, inner_sub_right, h₁, h₂, h₃]; ring

lemma innerEqHyperplane_def (a : E) (b : ℝ) :
    (innerEqHyperplane a b : Set E) = {x : E | ⟪a, x⟫ = b} := rfl

@[simp, grind =] lemma mem_innerEqHyperplane_iff {a x : E} {b : ℝ} :
    x ∈ innerEqHyperplane a b ↔ ⟪a, x⟫ = b := Iff.rfl

/-- For `a ≠ 0`, the level subspace `innerEqHyperplane a b` is nonempty. -/
lemma innerEqHyperplane_nonempty {a : E} (ha : a ≠ 0) (b : ℝ) :
    (innerEqHyperplane a b : Set E).Nonempty := by
  refine ⟨(b / ‖a‖ ^ 2) • a, ?_⟩
  rw [SetLike.mem_coe, mem_innerEqHyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ b (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))

/-- For `a ≠ 0`, the direction of `innerEqHyperplane a b` is `LinearMap.ker (innerSL ℝ a)`. -/
lemma direction_innerEqHyperplane {a : E} (ha : a ≠ 0) (b : ℝ) :
    (innerEqHyperplane a b).direction = LinearMap.ker (innerSL ℝ a).toLinearMap := by
  obtain ⟨p₀, hp₀⟩ := innerEqHyperplane_nonempty ha b
  have hp₀' : p₀ ∈ innerEqHyperplane a b := hp₀
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hv' : v +ᵥ p₀ ∈ innerEqHyperplane a b :=
      _root_.AffineSubspace.vadd_mem_of_mem_direction hv hp₀'
    rw [mem_innerEqHyperplane_iff] at hp₀' hv'
    change ⟪a, v⟫ = 0
    have hadd : ⟪a, v + p₀⟫ = b := hv'
    rw [inner_add_right, hp₀'] at hadd; linarith
  · have hv0 : ⟪a, v⟫ = 0 := hv
    have hpv : v + p₀ ∈ innerEqHyperplane a b := by
      rw [mem_innerEqHyperplane_iff, inner_add_right, hv0, zero_add]; exact hp₀'
    simpa [vsub_eq_sub] using _root_.AffineSubspace.vsub_mem_direction hpv hp₀'

/-- For every nonzero vector `a : E` and scalar `b : ℝ`, `innerEqHyperplane a b` is an affine
hyperplane. -/
theorem isHyperplane_innerEqHyperplane {a : E} (ha : a ≠ 0) (b : ℝ) :
    IsHyperplane (innerEqHyperplane a b) := by
  refine ⟨innerEqHyperplane_nonempty ha b, ?_⟩
  rw [direction_innerEqHyperplane ha b]
  refine ⟨fun htop ↦ ?_, fun W hW ↦ ?_⟩
  · have ha_mem : a ∈ LinearMap.ker (innerSL ℝ a).toLinearMap := htop ▸ Submodule.mem_top
    have ha_zero : ⟪a, a⟫ = 0 := ha_mem
    rw [real_inner_self_eq_norm_sq] at ha_zero
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha) ha_zero
  · obtain ⟨w, hwW, hw_ker⟩ := exists_mem_notMem_of_lt hW
    have haw : ⟪a, w⟫ ≠ 0 := hw_ker
    rw [eq_top_iff]; intro x _
    have hx_ker : x - (⟪a, x⟫ / ⟪a, w⟫) • w ∈ LinearMap.ker (innerSL ℝ a).toLinearMap := by
      change ⟪a, x - (⟪a, x⟫ / ⟪a, w⟫) • w⟫ = 0
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ haw, sub_self]
    have hx_mem : (x - (⟪a, x⟫ / ⟪a, w⟫) • w) + (⟪a, x⟫ / ⟪a, w⟫) • w ∈ W :=
      W.add_mem (hW.le hx_ker) (W.smul_mem (⟪a, x⟫ / ⟪a, w⟫) hwW)
    simpa [sub_add_cancel] using hx_mem

/-- With fixed nonzero normal `a`, `innerEqHyperplane a b₁ = innerEqHyperplane a b₂` holds iff
`b₁ = b₂`. -/
lemma innerEqHyperplane_eq_iff {a : E} (ha : a ≠ 0) {b₁ b₂ : ℝ} :
    innerEqHyperplane a b₁ = innerEqHyperplane a b₂ ↔ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨x, hx⟩ := innerEqHyperplane_nonempty ha b₁
  have hx₁ : x ∈ innerEqHyperplane a b₁ := hx
  have hx₂ : x ∈ innerEqHyperplane a b₂ := h ▸ hx₁
  rw [mem_innerEqHyperplane_iff] at hx₁ hx₂; exact hx₁.symm.trans hx₂

/-- A vector `a : E` is a **normal vector** to `H : AffineSubspace ℝ E` if `a ≠ 0` and
`H = innerEqHyperplane a b` for some `b : ℝ`. -/
@[expose] def IsNormalVec (H : AffineSubspace ℝ E) (a : E) : Prop :=
  a ≠ 0 ∧ ∃ b : ℝ, H = innerEqHyperplane a b

lemma isNormalVec_def (H : AffineSubspace ℝ E) (a : E) :
    IsNormalVec H a = (a ≠ 0 ∧ ∃ b : ℝ, H = innerEqHyperplane a b) := rfl

@[grind =] lemma isNormalVec_iff {H : AffineSubspace ℝ E} {a : E} :
    IsNormalVec H a ↔ a ≠ 0 ∧ ∃ b : ℝ, H = innerEqHyperplane a b := Iff.rfl

/-- Every normal vector to an affine subspace is nonzero. -/
lemma IsNormalVec.ne_zero {H : AffineSubspace ℝ E} {a : E} (ha : IsNormalVec H a) : a ≠ 0 := ha.1

/-- Any affine subspace admitting a normal vector is an affine hyperplane. -/
lemma IsNormalVec.isHyperplane {H : AffineSubspace ℝ E} {a : E} (ha : IsNormalVec H a) :
    IsHyperplane H := by
  obtain ⟨ha0, b, rfl⟩ := ha; exact isHyperplane_innerEqHyperplane ha0 b

/-- For `a ≠ 0`, `a` is a normal vector to `innerEqHyperplane a b`. -/
lemma isNormalVec_innerEqHyperplane_self {a : E} (ha : a ≠ 0) (b : ℝ) :
    IsNormalVec (innerEqHyperplane a b) a := ⟨ha, b, rfl⟩

/-- Nonzero scalar multiples of a normal vector to `H` remain normal vectors to `H`. -/
lemma IsNormalVec.smul {H : AffineSubspace ℝ E} {a : E} (ha : IsNormalVec H a) {c : ℝ}
    (hc : c ≠ 0) : IsNormalVec H (c • a) := by
  obtain ⟨ha0, b, rfl⟩ := ha; refine ⟨smul_ne_zero hc ha0, c * b, ?_⟩
  ext x; simp only [mem_innerEqHyperplane_iff, real_inner_smul_left]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hc h⟩

/-- Any two normal vectors to the same affine subspace differ by a nonzero real scalar. -/
theorem IsNormalVec.exists_smul_eq {H : AffineSubspace ℝ E} {a a' : E}
    (ha : IsNormalVec H a) (ha' : IsNormalVec H a') :
    ∃ c : ℝ, c ≠ 0 ∧ a' = c • a := by
  obtain ⟨ha0, b, hHb⟩ := ha; obtain ⟨ha'0, b', hHb'⟩ := ha'
  have hker : LinearMap.ker (innerSL ℝ a).toLinearMap =
      LinearMap.ker (innerSL ℝ a').toLinearMap := by
    rw [← direction_innerEqHyperplane ha0 b, ← direction_innerEqHyperplane ha'0 b', ← hHb, hHb']
  have hnorm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
  let c : ℝ := ⟪a', a⟫ / ‖a‖ ^ 2
  have ha'_eq : a' = c • a := ext_inner_right ℝ fun x ↦ by
    have hx_ker : x - (⟪a, x⟫ / ‖a‖ ^ 2) • a ∈ LinearMap.ker (innerSL ℝ a).toLinearMap := by
      change ⟪a, x - (⟪a, x⟫ / ‖a‖ ^ 2) • a⟫ = 0
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnorm, sub_self]
    have hmem : x - (⟪a, x⟫ / ‖a‖ ^ 2) • a ∈ LinearMap.ker (innerSL ℝ a').toLinearMap :=
      hker ▸ hx_ker
    have hx_ker' : ⟪a', x - (⟪a, x⟫ / ‖a‖ ^ 2) • a⟫ = 0 := hmem
    rw [inner_sub_right, inner_smul_right] at hx_ker'
    rw [real_inner_smul_left]; dsimp only [c]
    have hcomm : ⟪a, x⟫ / ‖a‖ ^ 2 * ⟪a', a⟫ = ⟪a', a⟫ / ‖a‖ ^ 2 * ⟪a, x⟫ := by ring
    linarith
  exact ⟨c, fun hc0 ↦ ha'0 (by rw [ha'_eq, hc0, zero_smul]), ha'_eq⟩

/-- In a finite-dimensional real inner product space, every affine hyperplane admits a normal
vector. -/
theorem IsHyperplane.exists_isNormalVec [FiniteDimensional ℝ E] {H : AffineSubspace ℝ E}
    (hH : IsHyperplane H) : ∃ a : E, IsNormalVec H a := by
  obtain ⟨⟨p, hp⟩, hfin⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H).mp hH
  have hsum := Submodule.finrank_add_finrank_orthogonal H.direction
  have horth_dim : Module.finrank ℝ H.directionᗮ = 1 := by omega
  have horth_ne : H.directionᗮ ≠ ⊥ := fun hb ↦ by
    rw [hb, finrank_bot] at horth_dim; exact Nat.zero_ne_one horth_dim
  obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hspan_eq : Submodule.span ℝ ({a} : Set E) = H.directionᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem))
      (by rw [finrank_span_singleton ha0, horth_dim])
  have hdir_eq : H.direction = (Submodule.span ℝ ({a} : Set E))ᗮ := by
    rw [hspan_eq, Submodule.orthogonal_orthogonal]
  refine ⟨a, ha0, ⟪a, p⟫, ?_⟩; ext x
  rw [mem_innerEqHyperplane_iff,
    ← _root_.AffineSubspace.vsub_right_mem_direction_iff_mem hp, hdir_eq,
    Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, inner_sub_right, sub_eq_zero]

/-- In finite dimensions, `H` is an affine hyperplane iff `H` admits a normal vector. -/
theorem isHyperplane_iff_exists_isNormalVec [FiniteDimensional ℝ E] (H : AffineSubspace ℝ E) :
    IsHyperplane H ↔ ∃ a : E, IsNormalVec H a :=
  ⟨IsHyperplane.exists_isNormalVec, fun ⟨_, ha⟩ ↦ ha.isHyperplane⟩

/-- In finite dimensions, `H` is an affine hyperplane iff `H = innerEqHyperplane a b` for some
`a ≠ 0` and `b : ℝ`. -/
theorem isHyperplane_iff_exists_innerEqHyperplane [FiniteDimensional ℝ E]
    (H : AffineSubspace ℝ E) :
    IsHyperplane H ↔ ∃ (a : E) (b : ℝ), a ≠ 0 ∧ H = innerEqHyperplane a b := by
  rw [isHyperplane_iff_exists_isNormalVec]
  exact ⟨fun ⟨a, ha0, b, hH⟩ ↦ ⟨a, b, ha0, hH⟩, fun ⟨a, b, ha0, hH⟩ ↦ ⟨a, ha0, b, hH⟩⟩

end InnerProduct
end PaperLib.AffineSubspace

namespace PaperLib.BooleanCube
open PaperLib.AffineSubspace

/-! ### 3. Euclidean Hypercube Vertices, Vector Supports, and Coordinate Flips -/

section EuclideanVertices
variable {ι : Type*}

/-- Canonical embedding of Boolean configurations `x : ι → Bool` into `EuclideanSpace ℝ ι`. -/
@[expose] def euclidVertex (x : ι → Bool) : EuclideanSpace ℝ ι := WithLp.toLp 2 (vertex x)

lemma euclidVertex_def (x : ι → Bool) : euclidVertex x = WithLp.toLp 2 (vertex x) := rfl

@[simp, grind =] lemma euclidVertex_apply (x : ι → Bool) (i : ι) :
    euclidVertex x i = if x i then 1 else 0 := rfl

/-- The all-`false` configuration maps to `0` in `EuclideanSpace ℝ ι`. -/
@[simp] lemma euclidVertex_false : euclidVertex (fun _ : ι ↦ false) = 0 := by ext i; simp

/-- The all-`true` configuration maps to the all-ones vector in `EuclideanSpace ℝ ι`. -/
lemma euclidVertex_true : euclidVertex (fun _ : ι ↦ true) = WithLp.toLp 2 1 := by ext i; simp

/-- `PaperLib.BooleanCube.euclidVertex` is injective. -/
lemma euclidVertex_injective : Function.Injective (euclidVertex (ι := ι)) := fun _ _ hxy ↦
  vertex_injective (funext fun i ↦ congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) hxy)

/-- Inner product of `a : EuclideanSpace ℝ ι` with `euclidVertex x` equals `a.ofLp ⬝ᵥ vertex x`. -/
lemma inner_euclidVertex [Fintype ι] (a : EuclideanSpace ℝ ι) (x : ι → Bool) :
    ⟪a, euclidVertex x⟫ = a.ofLp ⬝ᵥ vertex x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; exact dotProduct_comm _ _

private lemma inner_single_left [Fintype ι] [DecidableEq ι] (i : ι) (c : ℝ)
    (v : EuclideanSpace ℝ ι) : ⟪EuclideanSpace.single i c, v⟫ = c * v i := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · have h0 : (EuclideanSpace.single i c : EuclideanSpace ℝ ι) j = 0 := by simp [hj]
    change v j * (EuclideanSpace.single i c : EuclideanSpace ℝ ι) j = 0; rw [h0, mul_zero]
  · have hc : (EuclideanSpace.single i c : EuclideanSpace ℝ ι) i = c := by simp
    change v i * (EuclideanSpace.single i c : EuclideanSpace ℝ ι) i = c * v i; rw [hc, mul_comm]

/-- The set `{0, 1}^ι` of Boolean hypercube vertices inside `EuclideanSpace ℝ ι`. -/
@[expose] def hypercubeVertices (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {v | ∀ i, v i = 0 ∨ v i = 1}

lemma hypercubeVertices_def (ι : Type*) :
    hypercubeVertices ι = {v | ∀ i, v i = 0 ∨ v i = 1} := rfl

@[grind =] lemma mem_hypercubeVertices_iff {v : EuclideanSpace ℝ ι} :
    v ∈ hypercubeVertices ι ↔ ∀ i, v i = 0 ∨ v i = 1 := Iff.rfl

/-- The origin `0` belongs to `hypercubeVertices ι`. -/
lemma zero_mem_hypercubeVertices : (0 : EuclideanSpace ℝ ι) ∈ hypercubeVertices ι :=
  fun _ ↦ Or.inl rfl

/-- Every `euclidVertex x` belongs to `hypercubeVertices ι`. -/
lemma euclidVertex_mem_hypercubeVertices (x : ι → Bool) :
    euclidVertex x ∈ hypercubeVertices ι := fun i ↦ vertex_eq_zero_or_one x i

/-- A vector belongs to `hypercubeVertices ι` iff it is `euclidVertex x` for some `x : ι → Bool`. -/
lemma mem_hypercubeVertices_iff_exists_euclidVertex {v : EuclideanSpace ℝ ι} :
    v ∈ hypercubeVertices ι ↔ ∃ x : ι → Bool, euclidVertex x = v := by
  rw [mem_hypercubeVertices_iff, ← isBoolVec_iff, isBoolVec_iff_exists_vertex]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by ext i; exact congr_fun hx i⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, funext fun i ↦ congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i) hx⟩⟩

/-- Membership in `hypercubeVertices ι` is equivalent to `IsBoolVec v.ofLp`. -/
lemma mem_hypercubeVertices_iff_isBoolVec {v : EuclideanSpace ℝ ι} :
    v ∈ hypercubeVertices ι ↔ IsBoolVec v.ofLp := Iff.rfl

/-- Finite coordinate support `{i : ι | a i ≠ 0}` of a vector `a : EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def vecSupport [Fintype ι] (a : EuclideanSpace ℝ ι) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ a i ≠ 0

lemma vecSupport_def [Fintype ι] (a : EuclideanSpace ℝ ι) :
    vecSupport a = by classical exact Finset.univ.filter fun i ↦ a i ≠ 0 := rfl

@[simp, grind =] lemma mem_vecSupport_iff [Fintype ι] {a : EuclideanSpace ℝ ι} {i : ι} :
    i ∈ vecSupport a ↔ a i ≠ 0 := by classical simp [vecSupport_def]

/-- Coercion of `vecSupport a` to `Set ι` agrees with `Function.support a.ofLp`. -/
lemma coe_vecSupport [Fintype ι] (a : EuclideanSpace ℝ ι) :
    (vecSupport a : Set ι) = Function.support a.ofLp := by ext i; simp [Function.mem_support]

/-- `vecSupport a` is empty if and only if `a = 0`. -/
@[simp] lemma vecSupport_eq_empty_iff [Fintype ι] {a : EuclideanSpace ℝ ι} :
    vecSupport a = ∅ ↔ a = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [mem_vecSupport_iff, not_not]
  exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ by simp [h]⟩

/-- Coordinate flip of `v : EuclideanSpace ℝ ι` at index `i`, replacing `v i` by `1 - v i`. -/
@[expose] noncomputable def flipCoord (v : EuclideanSpace ℝ ι) (i : ι) : EuclideanSpace ℝ ι := by
  classical exact WithLp.toLp 2 (Function.update v.ofLp i (1 - v i))

lemma flipCoord_def (v : EuclideanSpace ℝ ι) (i : ι) :
    flipCoord v i = by classical exact WithLp.toLp 2 (Function.update v.ofLp i (1 - v i)) := rfl

@[simp] lemma flipCoord_apply_self (v : EuclideanSpace ℝ ι) (i : ι) :
    flipCoord v i i = 1 - v i := by
  classical change Function.update v.ofLp i (1 - v i) i = 1 - v i; simp

/-- Away from `i`, `flipCoord v i` agrees with `v`. -/
lemma flipCoord_apply_of_ne (v : EuclideanSpace ℝ ι) {i j : ι} (h : j ≠ i) :
    flipCoord v i j = v j := by classical exact Function.update_of_ne h (1 - v i) v.ofLp

@[simp] lemma flipCoord_flipCoord (v : EuclideanSpace ℝ ι) (i : ι) :
    flipCoord (flipCoord v i) i = v := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · rw [flipCoord_apply_of_ne _ hj, flipCoord_apply_of_ne _ hj]

/-- Flipping coordinate `i` of a Boolean hypercube vertex produces a distinct vector. -/
lemma flipCoord_ne_self {v : EuclideanSpace ℝ ι} (hv : v ∈ hypercubeVertices ι) (i : ι) :
    flipCoord v i ≠ v := by
  intro heq
  have hi : flipCoord v i i = v i := congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i) heq
  rw [flipCoord_apply_self] at hi; rcases hv i with h0 | h1 <;> linarith

/-- Flipping any coordinate preserves membership in `hypercubeVertices ι`. -/
lemma flipCoord_mem_hypercubeVertices {v : EuclideanSpace ℝ ι} (hv : v ∈ hypercubeVertices ι)
    (i : ι) : flipCoord v i ∈ hypercubeVertices ι := by
  intro j; by_cases hj : j = i
  · subst hj; rw [flipCoord_apply_self]
    rcases hv j with h0 | h1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rw [flipCoord_apply_of_ne _ hj]; exact hv j

/-- For any Boolean hypercube vertex `v` and coordinate `i`, flipping `i` changes `⟪a, v⟫` by
magnitude `|a i|`. -/
theorem abs_inner_sub_flipCoord [Fintype ι] (a : EuclideanSpace ℝ ι) {v : EuclideanSpace ℝ ι}
    (hv : v ∈ hypercubeVertices ι) (i : ι) : |⟪a, v⟫ - ⟪a, flipCoord v i⟫| = |a i| := by
  classical
  have hdiff : ⟪a, v⟫ - ⟪a, flipCoord v i⟫ = a i * (2 * v i - 1) := by
    rw [← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · change (v j - flipCoord v i j) * a j = 0; rw [flipCoord_apply_of_ne v hj, sub_self, zero_mul]
    · change (v i - flipCoord v i i) * a i = a i * (2 * v i - 1); rw [flipCoord_apply_self]; ring
  have hpm : |2 * v i - 1| = 1 := by
    rcases hv i with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  rw [hdiff, abs_mul, hpm, mul_one]

end EuclideanVertices

/-! ### 4. Active Normal Coordinates, Skew Covers, and Affine Alon–Füredi -/

section SkewCovers
variable {ι : Type*} [Fintype ι]

/-- An affine subspace `H` in `EuclideanSpace ℝ ι` has **nonzero `i`-th normal coordinate** if some
normal vector `a` to `H` satisfies `a i ≠ 0`. -/
@[expose] def HasNonzeroNormalCoord (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) (i : ι) : Prop :=
  ∃ a : EuclideanSpace ℝ ι, IsNormalVec H a ∧ a i ≠ 0

lemma hasNonzeroNormalCoord_def (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) (i : ι) :
    HasNonzeroNormalCoord H i = (∃ a : EuclideanSpace ℝ ι, IsNormalVec H a ∧ a i ≠ 0) := rfl

@[grind =] lemma hasNonzeroNormalCoord_iff
    {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} {i : ι} :
    HasNonzeroNormalCoord H i ↔ ∃ a : EuclideanSpace ℝ ι, IsNormalVec H a ∧ a i ≠ 0 := Iff.rfl

end SkewCovers
end PaperLib.BooleanCube

namespace PaperLib.AffineSubspace
open PaperLib.BooleanCube

/-- For an affine hyperplane `H`, coordinate `i` is active iff *every* normal vector `a` to `H`
satisfies `a i ≠ 0`. -/
lemma IsHyperplane.hasNonzeroNormalCoord_iff_forall_isNormalVec {ι : Type*} [Fintype ι]
    {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hH : IsHyperplane H) (i : ι) :
    HasNonzeroNormalCoord H i ↔ ∀ a : EuclideanSpace ℝ ι, IsNormalVec H a → a i ≠ 0 := by
  refine ⟨fun ⟨a₀, ha₀, ha₀i⟩ a ha ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨c, hc0, rfl⟩ := ha₀.exists_smul_eq ha; exact mul_ne_zero hc0 ha₀i
  · obtain ⟨a, ha⟩ := hH.exists_isNormalVec; exact ⟨a, ha, hall a ha⟩

end PaperLib.AffineSubspace

namespace PaperLib.BooleanCube
open PaperLib.AffineSubspace

section SkewCovers
variable {ι : Type*} [Fintype ι]

/-- For `a ≠ 0`, `innerEqHyperplane a b` has active coordinate `i` iff `a i ≠ 0`. -/
lemma hasNonzeroNormalCoord_innerEqHyperplane_iff {a : EuclideanSpace ℝ ι} (ha : a ≠ 0)
    (b : ℝ) (i : ι) : HasNonzeroNormalCoord (innerEqHyperplane a b) i ↔ a i ≠ 0 := by
  refine ⟨fun ⟨a', ha', ha'i⟩ ↦ ?_, fun hai ↦ ⟨a, isNormalVec_innerEqHyperplane_self ha b, hai⟩⟩
  obtain ⟨c, _, ha'_eq⟩ := (isNormalVec_innerEqHyperplane_self ha b).exists_smul_eq ha'
  rw [ha'_eq] at ha'i; exact right_ne_zero_of_mul ha'i

/-- Geometric incident-vertex characterization: if `H` is an affine hyperplane containing a
hypercube vertex `v`, then coordinate `i` is active for `H` iff `flipCoord v i ∉ H`. -/
theorem hasNonzeroNormalCoord_iff_flipCoord_notMem
    {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hH : IsHyperplane H)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ hypercubeVertices ι) (hvH : v ∈ H) (i : ι) :
    HasNonzeroNormalCoord H i ↔ flipCoord v i ∉ H := by
  obtain ⟨a, ha0, b, rfl⟩ := hH.exists_isNormalVec
  rw [hasNonzeroNormalCoord_innerEqHyperplane_iff ha0 b i, mem_innerEqHyperplane_iff]
  rw [mem_innerEqHyperplane_iff] at hvH
  have habs := abs_inner_sub_flipCoord a hv i; rw [hvH] at habs
  rw [← abs_ne_zero, ← habs, abs_ne_zero, sub_ne_zero, eq_comm]

/-- Geometric incident-edge characterization: if `H` is an affine hyperplane containing a hypercube
vertex `v`, then coordinate `i` is active for `H` iff the closed edge `segment ℝ v (flipCoord v i)`
is not contained in `H`. -/
theorem hasNonzeroNormalCoord_iff_not_segment_subset
    {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hH : IsHyperplane H)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ hypercubeVertices ι) (hvH : v ∈ H) (i : ι) :
    HasNonzeroNormalCoord H i ↔
      ¬ segment ℝ v (flipCoord v i) ⊆ (H : Set (EuclideanSpace ℝ ι)) := by
  rw [hasNonzeroNormalCoord_iff_flipCoord_notMem hH hv hvH i]
  refine not_congr ⟨fun hflip x hx ↦ ?_, fun hsub ↦ hsub (right_mem_segment ℝ v (flipCoord v i))⟩
  rcases hx with ⟨c₁, c₂, _, _, hc, rfl⟩
  have hlin : c₁ • v + c₂ • flipCoord v i = c₂ • (flipCoord v i -ᵥ v) +ᵥ v := by
    have hc1 : c₁ = 1 - c₂ := by linarith
    rw [hc1, vsub_eq_sub, vadd_eq_add, sub_smul, one_smul, smul_sub]; abel
  rw [SetLike.mem_coe, hlin]; exact H.smul_vsub_vadd_mem c₂ hflip hvH hvH

/-- A finite set `ℋ` of affine subspaces of `EuclideanSpace ℝ ι` is an **affine cube cover** if
every `H ∈ ℋ` is an affine hyperplane and their union covers `hypercubeVertices ι`. -/
@[expose] def IsAffineCubeCover (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) : Prop :=
  (∀ H ∈ ℋ, IsHyperplane H) ∧ ∀ v ∈ hypercubeVertices ι, ∃ H ∈ ℋ, v ∈ H

lemma isAffineCubeCover_def (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    IsAffineCubeCover ℋ =
      ((∀ H ∈ ℋ, IsHyperplane H) ∧ ∀ v ∈ hypercubeVertices ι, ∃ H ∈ ℋ, v ∈ H) := rfl

@[grind =] lemma isAffineCubeCover_iff
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} :
    IsAffineCubeCover ℋ ↔
      (∀ H ∈ ℋ, IsHyperplane H) ∧ ∀ v ∈ hypercubeVertices ι, ∃ H ∈ ℋ, v ∈ H := Iff.rfl

/-- Every affine cube cover has cardinality at least `2` (covering `0 ∈ hypercubeVertices ι` by an
affine hyperplane already forces `ι` to be nonempty). -/
theorem two_le_card_of_isAffineCubeCover
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} (h : IsAffineCubeCover ℋ) :
    2 ≤ ℋ.card := by
  obtain ⟨H₀, hH₀_mem, h0_in⟩ := h.2 0 zero_mem_hypercubeVertices
  obtain ⟨a, ha₀, b, hH₀_eq⟩ := (h.1 H₀ hH₀_mem).exists_isNormalVec
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp (vecSupport_eq_empty_iff.not.mpr ha₀)
  have hact : HasNonzeroNormalCoord H₀ i := ⟨a, ⟨ha₀, b, hH₀_eq⟩, mem_vecSupport_iff.mp hi⟩
  have hnot_in : flipCoord (0 : EuclideanSpace ℝ ι) i ∉ H₀ :=
    (hasNonzeroNormalCoord_iff_flipCoord_notMem (h.1 H₀ hH₀_mem)
      zero_mem_hypercubeVertices h0_in i).mp hact
  obtain ⟨H₁, hH₁_mem, h1_in⟩ :=
    h.2 (flipCoord 0 i) (flipCoord_mem_hypercubeVertices zero_mem_hypercubeVertices i)
  exact Finset.one_lt_card_iff.mpr ⟨H₀, H₁, hH₀_mem, hH₁_mem, fun heq ↦ hnot_in (heq ▸ h1_in)⟩

/-- Over a nonempty coordinate index `ι`, the two parallel coordinate hyperplanes `x_{i₀} = 0` and
`x_{i₀} = 1` form an affine cube cover of cardinality `2`. -/
theorem exists_isAffineCubeCover_card_two [Nonempty ι] :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      IsAffineCubeCover ℋ ∧ ℋ.card = 2 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he : e ≠ 0 := fun h0 ↦ by
    have h1 : e i₀ = 0 := by simp [h0]
    simp [e] at h1
  let H₀ := innerEqHyperplane e 0; let H₁ := innerEqHyperplane e 1
  have hne : H₀ ≠ H₁ := fun heq ↦ zero_ne_one ((innerEqHyperplane_eq_iff he).mp heq)
  refine ⟨{H₀, H₁}, ⟨fun H hH ↦ ?_, fun v hv ↦ ?_⟩, Finset.card_pair hne⟩
  · rcases Finset.mem_insert.mp hH with rfl | hH1
    · exact isHyperplane_innerEqHyperplane he 0
    · rw [Finset.mem_singleton.mp hH1]; exact isHyperplane_innerEqHyperplane he 1
  · have hinner : ⟪e, v⟫ = v i₀ := by rw [inner_single_left, one_mul]
    rcases hv i₀ with h0 | h1
    · exact ⟨H₀, Finset.mem_insert_self H₀ {H₁}, by simp [H₀, hinner, h0]⟩
    · exact ⟨H₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self H₁), by simp [H₁, hinner, h1]⟩

/-- A finite family `ℋ` is a **skew cube cover** of `{0, 1}^ι` if it is an affine cube cover and
every `H ∈ ℋ` has nonzero normal coordinate in every direction `i : ι`. -/
@[expose] def IsSkewCubeCover (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) : Prop :=
  IsAffineCubeCover ℋ ∧ ∀ H ∈ ℋ, ∀ i : ι, HasNonzeroNormalCoord H i

lemma isSkewCubeCover_def (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    IsSkewCubeCover ℋ =
      (IsAffineCubeCover ℋ ∧ ∀ H ∈ ℋ, ∀ i : ι, HasNonzeroNormalCoord H i) := rfl

@[grind =] lemma isSkewCubeCover_iff
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} :
    IsSkewCubeCover ℋ ↔
      IsAffineCubeCover ℋ ∧ ∀ H ∈ ℋ, ∀ i : ι, HasNonzeroNormalCoord H i := Iff.rfl

/-- **Affine Alon–Füredi Cube Non-Covering Theorem**: if a finite family `ℋ` of affine hyperplanes
in `EuclideanSpace ℝ ι` covers `hypercubeVertices ι \ {v₀}` for some `v₀ ∈ hypercubeVertices ι`
while every `H ∈ ℋ` misses `v₀`, then `Fintype.card ι ≤ ℋ.card`. -/
theorem card_le_of_affine_cover_sdiff_singleton
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))}
    {v₀ : EuclideanSpace ℝ ι} (hv₀ : v₀ ∈ hypercubeVertices ι)
    (hH : ∀ H ∈ ℋ, IsHyperplane H)
    (hcov : ∀ v ∈ hypercubeVertices ι, v ≠ v₀ → ∃ H ∈ ℋ, v ∈ H)
    (hmiss : ∀ H ∈ ℋ, v₀ ∉ H) : Fintype.card ι ≤ ℋ.card := by
  obtain ⟨x₀, rfl⟩ := mem_hypercubeVertices_iff_exists_euclidVertex.mp hv₀
  have hex : ∀ H : ℋ, ∃ (a : EuclideanSpace ℝ ι) (b : ℝ),
      H.val = innerEqHyperplane a b := fun H ↦
    let ⟨a, _, b, hEq⟩ := (hH H.val H.property).exists_isNormalVec; ⟨a, b, hEq⟩
  choose aVec bVal hEq using hex
  let w : ℋ → ι → ℝ := fun H ↦ (aVec H).ofLp
  have hle := card_le_of_cover_sdiff_singleton w bVal x₀ (fun x hx ↦ ?_) (fun H ↦ ?_)
  · simpa [Fintype.card_coe] using hle
  · have hne : euclidVertex x ≠ euclidVertex x₀ := fun h ↦ hx (euclidVertex_injective h)
    obtain ⟨H, hH_mem, hx_mem⟩ := hcov (euclidVertex x) (euclidVertex_mem_hypercubeVertices x) hne
    refine ⟨⟨H, hH_mem⟩, ?_⟩
    have hx_inner : euclidVertex x ∈ innerEqHyperplane (aVec ⟨H, hH_mem⟩) (bVal ⟨H, hH_mem⟩) :=
      hEq ⟨H, hH_mem⟩ ▸ hx_mem
    rwa [mem_innerEqHyperplane_iff, inner_euclidVertex] at hx_inner
  · intro hdot; apply hmiss H.val H.property
    rwa [hEq H, mem_innerEqHyperplane_iff, inner_euclidVertex]

/-- Specialization of `card_le_of_affine_cover_sdiff_singleton` to the origin `0`. -/
theorem card_le_of_affine_cover_sdiff_zero
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} (hH : ∀ H ∈ ℋ, IsHyperplane H)
    (hcov : ∀ v ∈ hypercubeVertices ι, v ≠ 0 → ∃ H ∈ ℋ, v ∈ H)
    (hmiss : ∀ H ∈ ℋ, (0 : EuclideanSpace ℝ ι) ∉ H) : Fintype.card ι ≤ ℋ.card :=
  card_le_of_affine_cover_sdiff_singleton zero_mem_hypercubeVertices hH hcov hmiss

/-- `Fin s` specialization of `card_le_of_affine_cover_sdiff_zero`: covering
`hypercubeVertices (Fin s) \ {0}` while missing `0` requires at least `s` affine hyperplanes. -/
theorem card_le_of_affine_cover_sdiff_zero_fin {s : ℕ}
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin s)))} (hH : ∀ H ∈ ℋ, IsHyperplane H)
    (hcov : ∀ v ∈ hypercubeVertices (Fin s), v ≠ 0 → ∃ H ∈ ℋ, v ∈ H)
    (hmiss : ∀ H ∈ ℋ, (0 : EuclideanSpace ℝ (Fin s)) ∉ H) : s ≤ ℋ.card := by
  simpa using card_le_of_affine_cover_sdiff_zero hH hcov hmiss

end SkewCovers

/-! ### 5. Hypercube Edges and Edge Slicing -/

section HypercubeEdges
variable {ι : Type*}

/-- Two vectors `v, v' : EuclideanSpace ℝ ι` form a **hypercube edge** if both belong to
`hypercubeVertices ι` and they differ in a unique coordinate `i : ι`. -/
@[expose] def IsHypercubeEdge (v v' : EuclideanSpace ℝ ι) : Prop :=
  v ∈ hypercubeVertices ι ∧ v' ∈ hypercubeVertices ι ∧ ∃! i : ι, v i ≠ v' i

lemma isHypercubeEdge_def (v v' : EuclideanSpace ℝ ι) :
    IsHypercubeEdge v v' =
      (v ∈ hypercubeVertices ι ∧ v' ∈ hypercubeVertices ι ∧ ∃! i : ι, v i ≠ v' i) := rfl

@[grind =] lemma isHypercubeEdge_iff {v v' : EuclideanSpace ℝ ι} :
    IsHypercubeEdge v v' ↔
      v ∈ hypercubeVertices ι ∧ v' ∈ hypercubeVertices ι ∧ ∃! i : ι, v i ≠ v' i := Iff.rfl

/-- Endpoints of a hypercube edge are distinct. -/
lemma IsHypercubeEdge.ne {v v' : EuclideanSpace ℝ ι} (h : IsHypercubeEdge v v') : v ≠ v' := by
  obtain ⟨_, _, i, hi, _⟩ := h; rintro rfl; exact hi rfl

/-- Symmetry of `PaperLib.BooleanCube.IsHypercubeEdge`. -/
lemma IsHypercubeEdge.symm {v v' : EuclideanSpace ℝ ι} (h : IsHypercubeEdge v v') :
    IsHypercubeEdge v' v := by
  rcases h with ⟨hv, hv', i, hi, huniq⟩
  exact ⟨hv', hv, i, hi.symm, fun j hj ↦ huniq j hj.symm⟩

/-- Every vertex `v ∈ hypercubeVertices ι` and flipped partner `flipCoord v i` form a hypercube
edge. -/
lemma isHypercubeEdge_flipCoord {v : EuclideanSpace ℝ ι} (hv : v ∈ hypercubeVertices ι) (i : ι) :
    IsHypercubeEdge v (flipCoord v i) := by
  refine ⟨hv, flipCoord_mem_hypercubeVertices hv i, i, ?_, fun j hj ↦ ?_⟩
  · dsimp only; rw [flipCoord_apply_self]; rcases hv i with h0 | h1 <;> linarith
  · by_contra hji; exact hj (flipCoord_apply_of_ne v hji).symm

/-- `(v, v')` is a hypercube edge iff `v ∈ hypercubeVertices ι` and `v' = flipCoord v i` for some
coordinate `i : ι`. -/
lemma isHypercubeEdge_iff_exists_flipCoord {v v' : EuclideanSpace ℝ ι} :
    IsHypercubeEdge v v' ↔ v ∈ hypercubeVertices ι ∧ ∃ i : ι, v' = flipCoord v i := by
  refine ⟨fun ⟨hv, hv', i, hi, huniq⟩ ↦ ⟨hv, i, ?_⟩,
    fun ⟨hv, i, hEq⟩ ↦ hEq ▸ isHypercubeEdge_flipCoord hv i⟩
  ext j; by_cases hji : j = i
  · subst hji; rw [flipCoord_apply_self]
    rcases hv j with h0 | h1 <;> rcases hv' j with h0' | h1'
    · exact absurd (h0.trans h0'.symm) hi
    · linarith
    · linarith
    · exact absurd (h1.trans h1'.symm) hi
  · rw [flipCoord_apply_of_ne v hji]; by_contra hne; exact hji (huniq j (Ne.symm hne))

end HypercubeEdges

section EdgeSlicing
variable {ι : Type*} [Fintype ι]

/-- An affine subspace `H` **slices** `(v, v')` if `H` intersects the open segment
`openSegment ℝ v v'` in a unique point. -/
@[expose] def SlicesEdge (H : AffineSubspace ℝ (EuclideanSpace ℝ ι))
    (v v' : EuclideanSpace ℝ ι) : Prop :=
  ∃! x : EuclideanSpace ℝ ι, x ∈ openSegment ℝ v v' ∧ x ∈ H

lemma slicesEdge_def (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) (v v' : EuclideanSpace ℝ ι) :
    SlicesEdge H v v' = ∃! x : EuclideanSpace ℝ ι, x ∈ openSegment ℝ v v' ∧ x ∈ H := rfl

@[grind =] lemma slicesEdge_iff
    {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} {v v' : EuclideanSpace ℝ ι} :
    SlicesEdge H v v' ↔ ∃! x : EuclideanSpace ℝ ι, x ∈ openSegment ℝ v v' ∧ x ∈ H := Iff.rfl

/-- Symmetry of `PaperLib.BooleanCube.SlicesEdge`. -/
lemma SlicesEdge.symm {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} {v v' : EuclideanSpace ℝ ι}
    (h : SlicesEdge H v v') : SlicesEdge H v' v := by rwa [SlicesEdge, openSegment_symm]

/-- Boundary guard: if `v ∈ H` and `v ≠ v'`, then `H` cannot slice `(v, v')`. -/
lemma not_slicesEdge_of_mem_left {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)}
    {v v' : EuclideanSpace ℝ ι} (hv : v ∈ H) (hne : v ≠ v') : ¬ SlicesEdge H v v' := by
  rintro ⟨x, ⟨hx_seg, hxH⟩, huniq⟩
  rw [openSegment_eq_image] at hx_seg; rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  let y : EuclideanSpace ℝ ι := (1 - θ / 2) • v + (θ / 2) • v'
  have hy_seg : y ∈ openSegment ℝ v v' := by
    rw [openSegment_eq_image]; exact ⟨θ / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hy_eq : y = (1 / 2 : ℝ) • (((1 - θ) • v + θ • v') -ᵥ v) +ᵥ v := by
    dsimp only [y]; rw [vsub_eq_sub, vadd_eq_add]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hyx : y = (1 - θ) • v + θ • v' :=
    huniq y ⟨hy_seg, hy_eq ▸ H.smul_vsub_vadd_mem (1 / 2 : ℝ) hxH hv hv⟩
  have hsub : (θ / 2) • (v' - v) = 0 := by
    ext i; have hi := congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i) hyx; dsimp only [y] at hi
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hi ⊢; linarith
  exact hne (sub_eq_zero.mp (smul_eq_zero.mp hsub |>.resolve_left (by linarith))).symm

/-- Right-endpoint boundary guard: if `v' ∈ H` and `v ≠ v'`, then `H` cannot slice `(v, v')`. -/
lemma not_slicesEdge_of_mem_right {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)}
    {v v' : EuclideanSpace ℝ ι} (hv' : v' ∈ H) (hne : v ≠ v') : ¬ SlicesEdge H v v' :=
  fun h ↦ not_slicesEdge_of_mem_left hv' hne.symm h.symm

/-- For distinct points `v ≠ v'`, `innerEqHyperplane a b` slices `(v, v')` if and only if `v` and
`v'` lie on strictly opposite open sides of `innerEqHyperplane a b`. -/
theorem slicesEdge_innerEqHyperplane_iff {a : EuclideanSpace ℝ ι} {b : ℝ}
    {v v' : EuclideanSpace ℝ ι} (hv : v ≠ v') :
    SlicesEdge (innerEqHyperplane a b) v v' ↔ (⟪a, v⟫ - b) * (⟪a, v'⟫ - b) < 0 := by
  set α : ℝ := ⟪a, v⟫ - b; set β : ℝ := ⟪a, v'⟫ - b
  have hparam : ∀ θ : ℝ, ((1 - θ) • v + θ • v' ∈ innerEqHyperplane a b) ↔
      (1 - θ) * α + θ * β = 0 := fun θ ↦ by
    rw [mem_innerEqHyperplane_iff, inner_add_right, inner_smul_right, inner_smul_right]
    dsimp only [α, β]; constructor <;> intro h <;> linarith
  refine ⟨fun hslice ↦ ?_, fun hneg ↦ ?_⟩
  · have hα0 : α ≠ 0 := fun h0 ↦
      not_slicesEdge_of_mem_left (mem_innerEqHyperplane_iff.mpr (sub_eq_zero.mp h0)) hv hslice
    rcases hslice with ⟨x, ⟨hx_seg, hxH⟩, _⟩
    rw [openSegment_eq_image] at hx_seg; rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hlin : (1 - θ) * α + θ * β = 0 := (hparam θ).mp hxH
    have hprod : θ * (α * β) = -(1 - θ) * α ^ 2 := by
      have hθβ : θ * β = -(1 - θ) * α := by linarith
      calc θ * (α * β) = α * (θ * β) := by ring
        _ = α * (-(1 - θ) * α) := by rw [hθβ]
        _ = -(1 - θ) * α ^ 2 := by ring
    nlinarith [sq_pos_of_ne_zero hα0]
  · have hdiff_ne : α - β ≠ 0 := fun heq ↦ by
      rw [sub_eq_zero.mp heq] at hneg; nlinarith [sq_nonneg β]
    let θ₀ : ℝ := α / (α - β)
    have hθ₀_mem : θ₀ ∈ Set.Ioo (0 : ℝ) 1 := by
      rcases mul_neg_iff.mp hneg with ⟨hα_pos, _⟩ | ⟨hα_neg, _⟩
      · have hden : 0 < α - β := by linarith
        exact ⟨div_pos hα_pos hden, (div_lt_one hden).mpr (by linarith)⟩
      · have hden : α - β < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg hα_neg hden, (div_lt_one_of_neg hden).mpr (by linarith)⟩
    refine ⟨(1 - θ₀) • v + θ₀ • v', ⟨?_, ?_⟩, fun y ⟨hy_seg, hyH⟩ ↦ ?_⟩
    · rw [openSegment_eq_image]; exact ⟨θ₀, hθ₀_mem, rfl⟩
    · rw [hparam]; dsimp only [θ₀]
      have h1 : (1 - α / (α - β)) * α + α / (α - β) * β =
          ((α - β) * α - α * (α - β)) / (α - β) := by field_simp [hdiff_ne]; ring
      rw [h1]; ring_nf
    · rw [openSegment_eq_image] at hy_seg; rcases hy_seg with ⟨θ, _, rfl⟩
      have hlin : (1 - θ) * α + θ * β = 0 := (hparam θ).mp hyH
      have hθ_eq : θ = θ₀ := eq_div_of_mul_eq hdiff_ne (by linarith)
      rw [hθ_eq]

end EdgeSlicing
end PaperLib.BooleanCube

namespace PaperLib.AffineSubspace
open PaperLib.BooleanCube

/-- Normal-vector characterization of edge slicing for distinct endpoints `v ≠ v'`. -/
lemma IsNormalVec.slicesEdge_iff {ι : Type*} [Fintype ι]
    {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι} (ha : IsNormalVec H a)
    {v v' : EuclideanSpace ℝ ι} (hv : v ≠ v') :
    SlicesEdge H v v' ↔
      ∃ b : ℝ, H = innerEqHyperplane a b ∧ (⟪a, v⟫ - b) * (⟪a, v'⟫ - b) < 0 := by
  obtain ⟨_, b, rfl⟩ := ha
  exact ⟨fun h ↦ ⟨b, rfl, (slicesEdge_innerEqHyperplane_iff hv).mp h⟩,
    fun ⟨b', hb', hneg⟩ ↦ hb' ▸ (slicesEdge_innerEqHyperplane_iff hv).mpr hneg⟩

end PaperLib.AffineSubspace

namespace PaperLib.BooleanCube
open PaperLib.AffineSubspace

section EdgeSlicing
variable {ι : Type*} [Fintype ι]

/-- A finite family `ℋ` of affine subspaces **slices all edges** of `[0, 1]^ι` if every `H ∈ ℋ` is
an affine hyperplane and every hypercube edge is sliced by at least one `H ∈ ℋ`. -/
@[expose] def SlicesAllEdges (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) : Prop :=
  (∀ H ∈ ℋ, IsHyperplane H) ∧
    ∀ v v' : EuclideanSpace ℝ ι, IsHypercubeEdge v v' → ∃ H ∈ ℋ, SlicesEdge H v v'

lemma slicesAllEdges_def (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    SlicesAllEdges ℋ = ((∀ H ∈ ℋ, IsHyperplane H) ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsHypercubeEdge v v' → ∃ H ∈ ℋ, SlicesEdge H v v') := rfl

@[grind =] lemma slicesAllEdges_iff
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} :
    SlicesAllEdges ℋ ↔ (∀ H ∈ ℋ, IsHyperplane H) ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsHypercubeEdge v v' → ∃ H ∈ ℋ, SlicesEdge H v v' := Iff.rfl

/-- The `|ι|` coordinate mid-hyperplanes `{x_i = 1 / 2}` slice all hypercube edges and have exact
cardinality `Fintype.card ι`. -/
theorem exists_slicesAllEdges_card_eq :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      SlicesAllEdges ℋ ∧ ℋ.card = Fintype.card ι := by
  classical
  let mid : ι → AffineSubspace ℝ (EuclideanSpace ℝ ι) :=
    fun i ↦ innerEqHyperplane (EuclideanSpace.single i 1) (1 / 2 : ℝ)
  have hsingle_ne : ∀ i : ι, (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := fun i h0 ↦ by
    have h1 : (EuclideanSpace.single i (1 : ℝ)) i = 0 := by simp [h0]
    simp at h1
  have hinj : Function.Injective mid := fun i j hij ↦ by
    by_contra hne
    let p : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 / 2 : ℝ)
    have hp_i : p ∈ mid i := by
      rw [mem_innerEqHyperplane_iff, inner_single_left, one_mul]; simp [p]
    have hp_j : p ∈ mid j := hij ▸ hp_i
    rw [mem_innerEqHyperplane_iff, inner_single_left, one_mul] at hp_j
    have hp_zero : p j = 0 := by simp [p, Ne.symm hne]
    linarith
  refine ⟨Finset.univ.image mid, ⟨fun H hH ↦ ?_, fun v v' hedge ↦ ?_⟩, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact isHyperplane_innerEqHyperplane (hsingle_ne i) (1 / 2 : ℝ)
  · have hne := hedge.ne; obtain ⟨hv, i, rfl⟩ := isHypercubeEdge_iff_exists_flipCoord.mp hedge
    refine ⟨mid i, Finset.mem_image_of_mem mid (Finset.mem_univ i), ?_⟩
    rw [slicesEdge_innerEqHyperplane_iff hne, inner_single_left, inner_single_left, one_mul,
      one_mul, flipCoord_apply_self]
    rcases hv i with h0 | h1'
    · rw [h0]; norm_num
    · rw [h1']; norm_num
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- **$2$-Dimensional XOR Face Obstruction**: whenever `2 ≤ Fintype.card ι`, every family `ℋ`
slicing all hypercube edges has cardinality at least `2`. -/
theorem two_le_card_of_slicesAllEdges (hι : 2 ≤ Fintype.card ι)
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} (h : SlicesAllEdges ℋ) :
    2 ≤ ℋ.card := by
  obtain ⟨i₀, i₁, hi₀₁⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let v₀₀ : EuclideanSpace ℝ ι := 0
  let v₁₀ := flipCoord v₀₀ i₀; let v₀₁ := flipCoord v₀₀ i₁; let v₁₁ := flipCoord v₁₀ i₁
  have hv₀₀ : v₀₀ ∈ hypercubeVertices ι := zero_mem_hypercubeVertices
  have he₁ := isHypercubeEdge_flipCoord hv₀₀ i₀
  have he₂ := isHypercubeEdge_flipCoord (flipCoord_mem_hypercubeVertices hv₀₀ i₀) i₁
  have he₄ := isHypercubeEdge_flipCoord hv₀₀ i₁
  obtain ⟨H₀, hH₀_mem, hs₁⟩ := h.2 v₀₀ v₁₀ he₁
  by_contra hlt
  have hsub : ∀ H ∈ ℋ, H = H₀ := fun H hH ↦ by
    by_contra hne; exact hlt (Finset.one_lt_card_iff.mpr ⟨H, H₀, hH, hH₀_mem, hne⟩)
  obtain ⟨H₂, hH₂, hs₂⟩ := h.2 v₁₀ v₁₁ he₂; obtain ⟨H₄, hH₄, hs₄⟩ := h.2 v₀₀ v₀₁ he₄
  rw [hsub H₂ hH₂] at hs₂; rw [hsub H₄ hH₄] at hs₄
  obtain ⟨a, _, b, hH₀_eq⟩ := (h.1 H₀ hH₀_mem).exists_isNormalVec
  rw [hH₀_eq, slicesEdge_innerEqHyperplane_iff he₁.ne] at hs₁
  rw [hH₀_eq, slicesEdge_innerEqHyperplane_iff he₂.ne] at hs₂
  rw [hH₀_eq, slicesEdge_innerEqHyperplane_iff he₄.ne] at hs₄
  have hsum_vec : v₀₀ + v₁₁ = v₁₀ + v₀₁ := by
    ext j; change v₀₀ j + flipCoord v₁₀ i₁ j = v₁₀ j + flipCoord v₀₀ i₁ j
    by_cases hj1 : j = i₁
    · rw [hj1, flipCoord_apply_self, flipCoord_apply_self]
      have hv10 : v₁₀ i₁ = v₀₀ i₁ := flipCoord_apply_of_ne v₀₀ hi₀₁.symm; rw [hv10]
    · rw [flipCoord_apply_of_ne v₁₀ hj1, flipCoord_apply_of_ne v₀₀ hj1, add_comm]
  have hlin : (⟪a, v₀₀⟫ - b) + (⟪a, v₁₁⟫ - b) = (⟪a, v₁₀⟫ - b) + (⟪a, v₀₁⟫ - b) := by
    have hinner : ⟪a, v₀₀ + v₁₁⟫ = ⟪a, v₁₀ + v₀₁⟫ := by rw [hsum_vec]
    rw [inner_add_right, inner_add_right] at hinner; linarith
  rcases lt_or_ge 0 (⟪a, v₀₀⟫ - b) with hpos | hle
  · have h10 : ⟪a, v₁₀⟫ - b < 0 := by nlinarith
    have h11 : 0 < ⟪a, v₁₁⟫ - b := by nlinarith
    have h01 : ⟪a, v₀₁⟫ - b < 0 := by nlinarith
    linarith
  · have h10 : 0 < ⟪a, v₁₀⟫ - b := by nlinarith
    have h11 : ⟪a, v₁₁⟫ - b < 0 := by nlinarith
    have h01 : 0 < ⟪a, v₀₁⟫ - b := by nlinarith
    linarith

/-! ### 6. Non-Negative Normals, Integer Wiggling, and O'Neil–Saks Conjecture -/

/-- An affine subspace `H` has a **non-negative normal vector** if it admits a normal vector `a`
satisfying `0 ≤ a i` for every `i : ι`. -/
@[expose] def HasNonnegNormal (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) : Prop :=
  ∃ a : EuclideanSpace ℝ ι, IsNormalVec H a ∧ ∀ i : ι, 0 ≤ a i

lemma hasNonnegNormal_def (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) :
    HasNonnegNormal H = (∃ a : EuclideanSpace ℝ ι, IsNormalVec H a ∧ ∀ i : ι, 0 ≤ a i) := rfl

@[grind =] lemma hasNonnegNormal_iff {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} :
    HasNonnegNormal H ↔ ∃ a : EuclideanSpace ℝ ι, IsNormalVec H a ∧ ∀ i : ι, 0 ≤ a i := Iff.rfl

/-- **Ahlswede–Cai / Gotsman–Linial Monotone-Normal Bound**: if `ℋ` slices all hypercube edges and
every `H ∈ ℋ` has a non-negative normal vector, then `Fintype.card ι ≤ ℋ.card`. -/
theorem card_le_card_of_hasNonnegNormal_slicesAllEdges
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))}
    (hnonneg : ∀ H ∈ ℋ, HasNonnegNormal H) (hslices : SlicesAllEdges ℋ) :
    Fintype.card ι ≤ ℋ.card := by
  let n : ℕ := Fintype.card ι; let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let chainVert : Fin (n + 1) → EuclideanSpace ℝ ι :=
    fun k ↦ euclidVertex (fun i ↦ decide ((e.symm i).val < k.val))
  have hchain_edge : ∀ r : Fin n, IsHypercubeEdge (chainVert r.castSucc) (chainVert r.succ) := by
    intro r
    have hflip : chainVert r.succ = flipCoord (chainVert r.castSucc) (e r) := by
      ext i; by_cases hi : i = e r
      · subst hi; rw [flipCoord_apply_self]; simp [chainVert]
      · rw [flipCoord_apply_of_ne _ hi]
        have hval : (e.symm i).val ≠ r.val := fun heq ↦
          hi (by simpa using congr_arg e (Fin.ext heq))
        simp [chainVert, le_iff_lt_or_eq, hval]
    rw [hflip]; exact isHypercubeEdge_flipCoord (euclidVertex_mem_hypercubeVertices _) (e r)
  have hchain_mono : ∀ {a : EuclideanSpace ℝ ι}, (∀ i : ι, 0 ≤ a i) →
      Monotone (fun k : Fin (n + 1) ↦ ⟪a, chainVert k⟫) := by
    intro a ha k₁ k₂ hk; dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (ha i)
    change vertex (fun j ↦ decide ((e.symm j).val < k₁.val)) i ≤
      vertex (fun j ↦ decide ((e.symm j).val < k₂.val)) i
    have hk_val : k₁.val ≤ k₂.val := hk
    by_cases h1 : (e.symm i).val < k₁.val
    · simp [h1, lt_of_lt_of_le h1 hk_val]
    · by_cases h2 : (e.symm i).val < k₂.val <;> simp [h1, h2]
  have hex : ∀ r : Fin n, ∃ H : ℋ, SlicesEdge H.val (chainVert r.castSucc) (chainVert r.succ) :=
    fun r ↦ let ⟨H, hH_mem, hs⟩ := hslices.2 _ _ (hchain_edge r); ⟨⟨H, hH_mem⟩, hs⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro r₁ r₂ hfr; by_contra hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this hfr.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨a, ha_norm, ha_pos⟩ := hnonneg (f r₁).val (f r₁).property
    obtain ⟨b, hH_eq, hneg₁⟩ := (ha_norm.slicesEdge_iff (hchain_edge r₁).ne).mp (hf r₁)
    have hf₂ : SlicesEdge (f r₁).val (chainVert r₂.castSucc) (chainVert r₂.succ) := hfr ▸ hf r₂
    rw [hH_eq, slicesEdge_innerEqHyperplane_iff (hchain_edge r₂).ne] at hf₂
    have hm₁ := hchain_mono ha_pos (Fin.castSucc_le_succ r₁)
    have hm₂ := hchain_mono ha_pos (Fin.castSucc_le_succ r₂)
    have hm_mid := hchain_mono ha_pos (Fin.succ_le_castSucc_iff.mpr hlt)
    dsimp only at hm₁ hm₂ hm_mid
    have hb_lt : b < ⟪a, chainVert r₁.succ⟫ := by nlinarith
    have hlt_b : ⟪a, chainVert r₂.castSucc⟫ < b := by nlinarith
    linarith
  simpa [n, Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- An affine subspace `H` has an **integer normal vector** if it admits a normal vector `a` whose
every coordinate is an integer. -/
@[expose] def HasIntNormal (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) : Prop :=
  ∃ a : EuclideanSpace ℝ ι, IsNormalVec H a ∧ ∀ i : ι, ∃ z : ℤ, a i = (z : ℝ)

lemma hasIntNormal_def (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) :
    HasIntNormal H =
      (∃ a : EuclideanSpace ℝ ι, IsNormalVec H a ∧ ∀ i : ι, ∃ z : ℤ, a i = (z : ℝ)) := rfl

@[grind =] lemma hasIntNormal_iff {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} :
    HasIntNormal H ↔
      ∃ a : EuclideanSpace ℝ ι, IsNormalVec H a ∧ ∀ i : ι, ∃ z : ℤ, a i = (z : ℝ) := Iff.rfl

private lemma exists_hasIntNormal_preserves_slicesEdge
    {H : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hH : IsHyperplane H) :
    ∃ H' : AffineSubspace ℝ (EuclideanSpace ℝ ι),
      IsHyperplane H' ∧ HasIntNormal H' ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsHypercubeEdge v v' → SlicesEdge H v v' →
        SlicesEdge H' v v' := by
  classical
  obtain ⟨a, ha₀, b, rfl⟩ := hH.exists_isNormalVec
  obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp (vecSupport_eq_empty_iff.not.mpr ha₀)
  have hai₀ : 0 < |a i₀| := abs_pos.mpr (mem_vecSupport_iff.mp hi₀)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  let T : Finset (ι → Bool) := Finset.univ.filter fun x ↦ ⟪a, euclidVertex x⟫ ≠ b
  let m₂ : ℝ := if hT : T.Nonempty then T.inf' hT (fun x ↦ |⟪a, euclidVertex x⟫ - b|) else 1
  have hm₂_pos : 0 < m₂ := by
    dsimp only [m₂]; split_ifs with hT
    · exact (Finset.lt_inf'_iff _).mpr fun x hx ↦
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hx).2)
    · norm_num
  let ε : ℝ := min |a i₀| (m₂ / Fintype.card ι)
  have hε_pos : 0 < ε := lt_min hai₀ (div_pos hm₂_pos hcard_pos)
  have hrat : ∀ i : ι, ∃ q : ℚ, |(q : ℝ) - a i| < ε / 2 := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : a i - ε / 2 < a i + ε / 2)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  let a' : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (q i : ℝ))
  have ha'0 : a' ≠ 0 := fun h0 ↦ by
    have hqi₀ : (q i₀ : ℝ) = 0 := congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i₀) h0
    have hlt := hq i₀; rw [hqi₀, zero_sub, abs_neg] at hlt
    linarith [min_le_left |a i₀| (m₂ / Fintype.card ι)]
  have hsame_sign : ∀ x ∈ T,
      (0 < ⟪a, euclidVertex x⟫ - b → 0 < ⟪a', euclidVertex x⟫ - b) ∧
      (⟪a, euclidVertex x⟫ - b < 0 → ⟪a', euclidVertex x⟫ - b < 0) := by
    intro x hx
    have hdiff_bound :
        |⟪a', euclidVertex x⟫ - ⟪a, euclidVertex x⟫| < |⟪a, euclidVertex x⟫ - b| := by
      have hinner_sub : ⟪a', euclidVertex x⟫ - ⟪a, euclidVertex x⟫ =
          ∑ i : ι, ((q i : ℝ) - a i) * vertex x i := by
        rw [← inner_sub_left, inner_euclidVertex, dotProduct]; rfl
      have hsum_le : |∑ i : ι, ((q i : ℝ) - a i) * vertex x i| ≤
          ∑ i : ι, |(q i : ℝ) - a i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        have hv_abs : |vertex x i| ≤ 1 := by
          rcases vertex_eq_zero_or_one x i with h0 | h1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
        nlinarith [abs_nonneg ((q i : ℝ) - a i)]
      have hsum_lt : ∑ i : ι, |(q i : ℝ) - a i| < (Fintype.card ι : ℝ) * (ε / 2) :=
        (Finset.sum_lt_sum_of_nonempty ⟨i₀, Finset.mem_univ i₀⟩
          (fun i _ ↦ hq i)).trans_eq (by simp [nsmul_eq_mul])
      have hm₂_le : m₂ ≤ |⟪a, euclidVertex x⟫ - b| := by
        dsimp only [m₂]; split_ifs with hT
        · exact Finset.inf'_le _ hx
        · exact absurd ⟨x, hx⟩ hT
      have hε_le : (Fintype.card ι : ℝ) * ε ≤ m₂ :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hcard_pos.le).trans_eq
          (mul_div_cancel₀ m₂ hcard_pos.ne')
      rw [hinner_sub]; linarith
    rw [abs_lt] at hdiff_bound
    exact ⟨fun hp ↦ by rw [abs_of_pos hp] at hdiff_bound; linarith,
      fun hn ↦ by rw [abs_of_neg hn] at hdiff_bound; linarith⟩
  let H' : AffineSubspace ℝ (EuclideanSpace ℝ ι) := innerEqHyperplane a' b
  have hH'_int : HasIntNormal H' := by
    let D : ℕ := ∏ i : ι, (q i).den
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ (q i).den_pos).ne'
    refine ⟨(D : ℝ) • a', (isNormalVec_innerEqHyperplane_self ha'0 b).smul hD_ne, fun i ↦ ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : ι ↦ (q j).den) (Finset.mem_univ i)
    refine ⟨(q i).num * (k : ℤ), ?_⟩
    have hrat_eq : (D : ℚ) * q i = ((q i).num * (k : ℤ) : ℤ) := by
      calc (D : ℚ) * q i = ((q i).den : ℚ) * (k : ℚ) * q i := by
            dsimp only [D]; rw [hk]; push_cast; ring
        _ = (q i * (q i).den) * (k : ℚ) := by ring
        _ = ((q i).num : ℚ) * (k : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (((q i).num * (k : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    change (D : ℝ) * (q i : ℝ) = (((q i).num * (k : ℤ) : ℤ) : ℝ)
    exact_mod_cast hrat_eq
  refine ⟨H', isHyperplane_innerEqHyperplane ha'0 b, hH'_int, fun v v' hedge hslice ↦ ?_⟩
  rw [slicesEdge_innerEqHyperplane_iff hedge.ne] at hslice ⊢
  obtain ⟨x, rfl⟩ := mem_hypercubeVertices_iff_exists_euclidVertex.mp hedge.1
  obtain ⟨y, rfl⟩ := mem_hypercubeVertices_iff_exists_euclidVertex.mp hedge.2.1
  have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ x,
    fun heq ↦ by rw [heq, sub_self, zero_mul] at hslice; exact lt_irrefl 0 hslice⟩
  have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
    fun heq ↦ by rw [heq, sub_self, mul_zero] at hslice; exact lt_irrefl 0 hslice⟩
  rcases mul_neg_iff.mp hslice with ⟨hx_pos, hy_neg⟩ | ⟨hx_neg, hy_pos⟩
  · exact mul_neg_of_pos_of_neg ((hsame_sign x hxT).1 hx_pos) ((hsame_sign y hyT).2 hy_neg)
  · exact mul_neg_of_neg_of_pos ((hsame_sign x hxT).2 hx_neg) ((hsame_sign y hyT).1 hy_pos)

/-- **Integer-Normal Perturbation ("Wiggling")**: any finite family `ℋ` slicing all edges of
`[0, 1]^ι` can be replaced by a family `ℋ'` of integer-normal hyperplanes slicing all edges of
`[0, 1]^ι` with `ℋ'.card ≤ ℋ.card`. -/
theorem exists_hasIntNormal_slicesAllEdges_card_le
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} (h : SlicesAllEdges ℋ) :
    ∃ ℋ' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      (∀ H ∈ ℋ', HasIntNormal H) ∧ SlicesAllEdges ℋ' ∧ ℋ'.card ≤ ℋ.card := by
  classical
  have hex : ∀ H : ℋ, ∃ H' : AffineSubspace ℝ (EuclideanSpace ℝ ι),
      IsHyperplane H' ∧ HasIntNormal H' ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsHypercubeEdge v v' → SlicesEdge H.val v v' →
        SlicesEdge H' v v' := fun H ↦
    exists_hasIntNormal_preserves_slicesEdge (h.1 H.val H.property)
  choose φ hφ_hyp hφ_int hφ_slice using hex
  refine ⟨ℋ.attach.image φ, fun H' hH' ↦ ?_, ⟨fun H' hH' ↦ ?_, fun v v' hedge ↦ ?_⟩,
    Finset.card_image_le.trans (by rw [Finset.card_attach])⟩
  · obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hH'; exact hφ_int H
  · obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hH'; exact hφ_hyp H
  · obtain ⟨H, hH_mem, hs⟩ := h.2 v v' hedge
    exact ⟨φ ⟨H, hH_mem⟩, Finset.mem_image_of_mem φ (Finset.mem_attach ℋ ⟨H, hH_mem⟩),
      hφ_slice ⟨H, hH_mem⟩ v v' hedge hs⟩

end EdgeSlicing

section Conjecture

/-- Instance of the **O'Neil–Saks linear edge-slicing conjecture** at constant `c` and dimension
`n`: every finite family `ℋ` slicing all edges of `[0, 1]^n` satisfies `c * n ≤ ℋ.card`. -/
@[expose] def EdgeSlicingLinearConjectureFor (c : ℝ) (n : ℕ) : Prop :=
  ∀ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
    SlicesAllEdges ℋ → c * (n : ℝ) ≤ (ℋ.card : ℝ)

lemma edgeSlicingLinearConjectureFor_def (c : ℝ) (n : ℕ) :
    EdgeSlicingLinearConjectureFor c n =
      (∀ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
        SlicesAllEdges ℋ → c * (n : ℝ) ≤ (ℋ.card : ℝ)) := rfl

@[grind =] lemma edgeSlicingLinearConjectureFor_iff {c : ℝ} {n : ℕ} :
    EdgeSlicingLinearConjectureFor c n ↔
      ∀ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
        SlicesAllEdges ℋ → c * (n : ℝ) ≤ (ℋ.card : ℝ) := Iff.rfl

/-- **O'Neil–Saks Linear Edge-Slicing Conjecture**: there exists an absolute constant `c > 0` such
that slicing all edges of `[0, 1]^n` requires at least `c * n` affine hyperplanes for every `n`. -/
@[expose] def EdgeSlicingLinearConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, EdgeSlicingLinearConjectureFor c n

lemma edgeSlicingLinearConjecture_def :
    EdgeSlicingLinearConjecture =
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, EdgeSlicingLinearConjectureFor c n) := rfl

@[grind =] lemma edgeSlicingLinearConjecture_iff :
    EdgeSlicingLinearConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, EdgeSlicingLinearConjectureFor c n := Iff.rfl

/-- Unconditional `n = 0` base case of `EdgeSlicingLinearConjectureFor`. -/
theorem edgeSlicingLinearConjectureFor_zero (c : ℝ) : EdgeSlicingLinearConjectureFor c 0 := by
  intro ℋ _; simp

/-- Unconditional `n = 1` base case of `EdgeSlicingLinearConjectureFor` for `c ≤ 1`. -/
theorem edgeSlicingLinearConjectureFor_one {c : ℝ} (hc : c ≤ 1) :
    EdgeSlicingLinearConjectureFor c 1 := by
  intro ℋ hℋ
  obtain ⟨H, hH_mem, _⟩ :=
    hℋ.2 _ _ (isHypercubeEdge_flipCoord (ι := Fin 1) zero_mem_hypercubeVertices 0)
  have hpos : (1 : ℝ) ≤ (ℋ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨H, hH_mem⟩
  norm_num; linarith

/-- Unconditional `n = 2` base case of `EdgeSlicingLinearConjectureFor` for `c ≤ 1`. -/
theorem edgeSlicingLinearConjectureFor_two {c : ℝ} (hc : c ≤ 1) :
    EdgeSlicingLinearConjectureFor c 2 := by
  intro ℋ hℋ
  have htwo_r : (2 : ℝ) ≤ (ℋ.card : ℝ) := by
    exact_mod_cast two_le_card_of_slicesAllEdges (by simp) hℋ
  norm_num; linarith

/-- Sharpness of the constant `c ≤ 1`: for every `c > 1` and `n ≥ 1`,
`EdgeSlicingLinearConjectureFor c n` is false, witnessed by the `n` coordinate mid-hyperplanes. -/
theorem not_edgeSlicingLinearConjectureFor_of_one_lt {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) :
    ¬ EdgeSlicingLinearConjectureFor c n := by
  intro hconj; obtain ⟨ℋ, hℋ, hcard⟩ := exists_slicesAllEdges_card_eq (ι := Fin n)
  have hle := hconj ℋ hℋ; rw [Fintype.card_fin] at hcard; rw [hcard] at hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Equivalence of `EdgeSlicingLinearConjecture` with its restriction to families of hyperplanes
having integer normal vectors. -/
theorem edgeSlicingLinearConjecture_iff_hasIntNormal :
    EdgeSlicingLinearConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ)
        (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))),
        (∀ H ∈ ℋ, HasIntNormal H) → SlicesAllEdges ℋ → c * (n : ℝ) ≤ (ℋ.card : ℝ) := by
  refine ⟨fun ⟨c, hc, hall⟩ ↦ ⟨c, hc, fun n ℋ _ hℋ ↦ hall n ℋ hℋ⟩,
    fun ⟨c, hc, hint⟩ ↦ ⟨c, hc, fun n ℋ hℋ ↦ ?_⟩⟩
  obtain ⟨ℋ', hℋ'_int, hℋ'_slices, hcard_le⟩ := exists_hasIntNormal_slicesAllEdges_card_le hℋ
  exact (hint n ℋ' hℋ'_int hℋ'_slices).trans (by exact_mod_cast hcard_le)

end Conjecture
end PaperLib.BooleanCube
