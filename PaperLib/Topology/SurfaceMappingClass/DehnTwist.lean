module

public import PaperLib.LinearAlgebra.BilinearForm.Transvection
public import PaperLib.Topology.Homeomorph.Support
public import PaperLib.Topology.SurfaceMappingClass.Defs

/-!
# Admissible Annular Collars, Implanted Dehn Twists, and Picard--Lefschetz Braid Calculus

Point-set and group-theoretic theory of admissible annular collars and implanted Dehn twists in
relative and extended mapping class groups, together with the Picard--Lefschetz transvection braid
and intersection-detection calculus on `LinearMap.BilinForm.IsAlt.symplecticTransvection` over
commutative rings:

1. **Open annular interior, admissible annular collars, and implanted Dehn twists**:
   `TopologicalSpace.annulusInterior`, `TopologicalSpace.IsAnnularCollar`, the Hausdorff
   closed-embedding constructor `TopologicalSpace.IsAnnularCollar.of_injective`, the piecewise
   identity-extended twist `TopologicalSpace.IsAnnularCollar.twistHomeomorph`, `relTwist`,
   `dehnTwistClass`, `dehnTwistHom`, and `mappingClassDehnTwistHom`.
2. **Group law, conjugation transport, disjoint-collar commutativity, and model evaluation**:
   moved-point and support containment, group laws, exact conjugation transport along any
   `h : X ≃ₜ Y` and inner conjugation in `Homeomorph.RelMappingClassGroup X A`, commutativity on
   collars with disjoint open interiors, tautological evaluation on `(CompactAnnulus,
   annulusBoundary)`, and `[Nontrivial]` witnesses on `CompactAnnulus ⊕ CompactAnnulus`.
3. **Picard--Lefschetz braid relation and infinite-order detection**:
   extending `LinearMap.BilinForm.IsAlt.symplecticTransvection` from
   `PaperLib.LinearAlgebra.BilinearForm.Transvection` with vector negation invariance,
   orthogonality commutativity, hyperbolic-pair evaluation, the Artin braid relation,
   non-commutativity over `[Nontrivial R]`, natural/integer power laws, infinite-order detection
   over `[CharZero R]`, and the concrete integral plane witness on `Fin 2 → ℤ` via
   `LinearMap.BilinForm.stdAltFinTwo`.

## Main declarations

- `TopologicalSpace.annulusInterior`, `TopologicalSpace.IsAnnularCollar`,
  `TopologicalSpace.IsAnnularCollar.of_injective`,
  `TopologicalSpace.IsAnnularCollar.twistHomeomorph`, `TopologicalSpace.IsAnnularCollar.relTwist`,
  `TopologicalSpace.IsAnnularCollar.dehnTwistClass`,
  `TopologicalSpace.IsAnnularCollar.dehnTwistHom`,
  `TopologicalSpace.IsAnnularCollar.mappingClassDehnTwistHom`
- `TopologicalSpace.IsAnnularCollar.comp_homeomorph`,
  `TopologicalSpace.IsAnnularCollar.homeoCongr_twistHomeomorph`,
  `TopologicalSpace.IsAnnularCollar.congr_dehnTwistClass`,
  `TopologicalSpace.IsAnnularCollar.conj_dehnTwistClass`,
  `TopologicalSpace.IsAnnularCollar.commute_twistHomeomorph_of_disjoint`,
  `TopologicalSpace.IsAnnularCollar.commute_dehnTwistClass_of_disjoint`
- `TopologicalSpace.isAnnularCollar_id`, `TopologicalSpace.compactAnnulusInl`,
  `TopologicalSpace.compactAnnulusInr`, `TopologicalSpace.isAnnularCollar_inl`,
  `TopologicalSpace.isAnnularCollar_inr`, `TopologicalSpace.not_isAnnularCollar_univ_id`
- `LinearMap.BilinForm.IsAlt.symplecticTransvection_neg_left`,
  `LinearMap.BilinForm.IsAlt.commute_symplecticTransvection_of_apply_eq_zero`,
  `LinearMap.BilinForm.IsAlt.symplecticTransvection_braid`,
  `LinearMap.BilinForm.IsAlt.not_commute_symplecticTransvection`,
  `LinearMap.BilinForm.IsAlt.symplecticTransvection_pow`,
  `LinearMap.BilinForm.IsAlt.symplecticTransvection_zpow`,
  `LinearMap.BilinForm.IsAlt.not_isOfFinOrder_symplecticTransvection`,
  `LinearMap.BilinForm.IsAlt.not_isOfFinOrder_of_map_eq_symplecticTransvection`,
  `LinearMap.BilinForm.symplecticTransvection_stdAltFinTwo_int_witness`
-/

public section

open Set Topology

/-! ### 1. Open Annular Interior, Admissible Collars, and Implanted Dehn Twists -/

namespace TopologicalSpace

/-- The open interior $\mathring{\mathbb{A}} = (\mathbb{R} / \mathbb{Z}) \times (0, 1)$ of the
compact model annulus `CompactAnnulus`. -/
def annulusInterior : Set CompactAnnulus :=
  Set.univ ×ˢ {s : Set.Icc (0 : ℝ) 1 | 0 < s.val ∧ s.val < 1}

/-- Definitional unfolding of `annulusInterior`. -/
theorem annulusInterior_def :
    annulusInterior = Set.univ ×ˢ {s : Set.Icc (0 : ℝ) 1 | 0 < s.val ∧ s.val < 1} := by rfl

/-- Membership criterion for `annulusInterior` on `CompactAnnulus`. -/
@[simp, grind =] theorem mem_annulusInterior_iff (p : CompactAnnulus) :
    p ∈ annulusInterior ↔ 0 < p.2.val ∧ p.2.val < 1 := by simp [annulusInterior_def]

/-- Set-comprehension characterization of `annulusInterior`. -/
theorem annulusInterior_eq_setOf :
    annulusInterior = {p : CompactAnnulus | 0 < p.2.val ∧ p.2.val < 1} :=
  Set.ext mem_annulusInterior_iff

/-- `annulusInterior` is the exact complement of `annulusBoundary` in `CompactAnnulus`. -/
theorem annulusInterior_eq_compl_annulusBoundary : annulusInterior = annulusBoundaryᶜ := by
  ext ⟨θ, s⟩
  rw [mem_annulusInterior_iff, mem_compl_iff, mem_annulusBoundary_iff]
  dsimp only
  refine ⟨fun ⟨h0, h1⟩ hbd ↦ by rcases hbd with hs0 | hs1 <;> linarith, fun hnot ↦ ?_⟩
  push Not at hnot
  exact ⟨lt_of_le_of_ne s.property.1 (Ne.symm hnot.1), lt_of_le_of_ne s.property.2 hnot.2⟩

/-- `annulusBoundary` is the exact complement of `annulusInterior` in `CompactAnnulus`. -/
theorem annulusBoundary_eq_compl_annulusInterior : annulusBoundary = annulusInteriorᶜ := by
  rw [annulusInterior_eq_compl_annulusBoundary, compl_compl]

/-- `annulusInterior` and `annulusBoundary` are disjoint subsets of `CompactAnnulus`. -/
theorem disjoint_annulusInterior_annulusBoundary :
    Disjoint annulusInterior annulusBoundary := by
  rw [annulusInterior_eq_compl_annulusBoundary]; exact disjoint_compl_left

/-- `CompactAnnulus` is partitioned into `annulusInterior` and `annulusBoundary`. -/
@[simp] theorem annulusInterior_union_annulusBoundary :
    annulusInterior ∪ annulusBoundary = Set.univ := by
  rw [annulusInterior_eq_compl_annulusBoundary, compl_union_self]

/-- `annulusInterior` is an open subset of `CompactAnnulus`. -/
theorem isOpen_annulusInterior : IsOpen annulusInterior := by
  rw [annulusInterior_eq_compl_annulusBoundary]; exact isClosed_annulusBoundary.isOpen_compl

/-- `annulusInterior` is nonempty, witnessed by the midpoint `(0, 1 / 2)`. -/
theorem annulusInterior_nonempty : annulusInterior.Nonempty :=
  ⟨(0, ⟨1 / 2, by norm_num, by norm_num⟩), by simp [mem_annulusInterior_iff]; norm_num⟩

/-- Predicate stating that `ι : C(CompactAnnulus, X)` is an *admissible annular collar* in `(X, A)`:
`ι` is a closed embedding of `CompactAnnulus` into `X`, `ι '' annulusInterior` is open in `X`, and
`ι '' annulusInterior` is disjoint from `A`. -/
def IsAnnularCollar {X : Type*} [TopologicalSpace X] (A : Set X)
    (ι : C(CompactAnnulus, X)) : Prop :=
  Topology.IsClosedEmbedding ι ∧ IsOpen (ι '' annulusInterior) ∧
    Disjoint (ι '' annulusInterior) A

/-- Characterization of `IsAnnularCollar A ι` as a closed embedding with open interior disjoint
from `A`. -/
@[grind =] theorem isAnnularCollar_iff {X : Type*} [TopologicalSpace X] {A : Set X}
    {ι : C(CompactAnnulus, X)} :
    IsAnnularCollar A ι ↔
      Topology.IsClosedEmbedding ι ∧ IsOpen (ι '' annulusInterior) ∧
        Disjoint (ι '' annulusInterior) A := Iff.rfl

namespace IsAnnularCollar
section CollarsAndImplantedTwists
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B : Set X} {ι : C(CompactAnnulus, X)}

/-- An admissible annular collar is a closed topological embedding. -/
theorem isClosedEmbedding (hι : IsAnnularCollar A ι) : Topology.IsClosedEmbedding ι := hι.1

/-- An admissible annular collar is a topological embedding. -/
theorem isEmbedding (hι : IsAnnularCollar A ι) : Topology.IsEmbedding ι :=
  hι.isClosedEmbedding.toIsEmbedding

/-- An admissible annular collar is injective. -/
theorem injective (hι : IsAnnularCollar A ι) : Function.Injective ι :=
  hι.isEmbedding.injective

/-- The full collar image `Set.range ι` of an admissible annular collar is closed in `X`. -/
theorem isClosed_range (hι : IsAnnularCollar A ι) : IsClosed (Set.range ι) :=
  hι.isClosedEmbedding.isClosed_range

/-- The open-core image `ι '' annulusInterior` of an admissible annular collar is open in `X`. -/
theorem isOpen_image_annulusInterior (hι : IsAnnularCollar A ι) :
    IsOpen (ι '' annulusInterior) := hι.2.1

/-- The open-core image `ι '' annulusInterior` is disjoint from `A`. -/
theorem disjoint_image_annulusInterior (hι : IsAnnularCollar A ι) :
    Disjoint (ι '' annulusInterior) A := hι.2.2

/-- Antitonicity of `IsAnnularCollar` in the marked subset: if `A ⊆ B`, any collar in `(X, B)` is
a collar in `(X, A)`. -/
theorem mono_set (hAB : A ⊆ B) (hι : IsAnnularCollar B ι) : IsAnnularCollar A ι :=
  ⟨hι.isClosedEmbedding, hι.isOpen_image_annulusInterior,
    hι.disjoint_image_annulusInterior.mono_right hAB⟩

/-- Every admissible annular collar in `(X, A)` is an admissible annular collar in `(X, ∅)`. -/
theorem to_empty (hι : IsAnnularCollar A ι) : IsAnnularCollar (∅ : Set X) ι :=
  hι.mono_set (empty_subset A)

/-- On a Hausdorff target space `X`, any injective continuous map `ι : C(CompactAnnulus, X)` is
automatically a closed embedding by compactness of `CompactAnnulus`, so openness of
`ι '' annulusInterior` and disjointness from `A` suffice for `IsAnnularCollar A ι`. -/
theorem of_injective [T2Space X] (hinj : Function.Injective ι)
    (hopen : IsOpen (ι '' annulusInterior)) (hdisj : Disjoint (ι '' annulusInterior) A) :
    IsAnnularCollar A ι := by
  have : CompactSpace CompactAnnulus := compactSpace_compactAnnulus
  exact ⟨ι.continuous.isClosedEmbedding hinj, hopen, hdisj⟩

private lemma annulusTwistHomeo_apply_of_mem_annulusBoundary (k : ℤ) {p : CompactAnnulus}
    (hp : p ∈ annulusBoundary) : annulusTwistHomeo k p = p :=
  (mem_fixingSubgroup_iff (CompactAnnulus ≃ₜ CompactAnnulus)).mp
    (annulusTwistHomeo_mem_fixingSubgroup k) p hp

private lemma continuous_extendTwist (hι : IsAnnularCollar A ι) (k : ℤ) :
    Continuous (Function.extend ι (fun p ↦ ι (annulusTwistHomeo k p)) id) := by
  let F : X → X := Function.extend ι (fun p ↦ ι (annulusTwistHomeo k p)) id
  have hF_collar (p : CompactAnnulus) : F (ι p) = ι (annulusTwistHomeo k p) :=
    hι.injective.extend_apply _ _ p
  have hF_not_int {x : X} (hx : x ∉ ι '' annulusInterior) : F x = x := by
    by_cases hxr : x ∈ Set.range ι
    · obtain ⟨p, rfl⟩ := hxr
      have hp_not_int : p ∉ annulusInterior := fun hp ↦ hx ⟨p, hp, rfl⟩
      have hp_bd : p ∈ annulusBoundary := by
        rwa [annulusInterior_eq_compl_annulusBoundary, mem_compl_iff, not_not] at hp_not_int
      rw [hF_collar, annulusTwistHomeo_apply_of_mem_annulusBoundary k hp_bd]
    · exact Function.extend_apply' _ _ _ hxr
  have hcover : Set.range ι ∪ (ι '' annulusInterior)ᶜ = Set.univ := by
    ext x; simp only [mem_union, mem_range, mem_compl_iff, mem_image, mem_univ, iff_true]
    by_cases hx : ∃ p ∈ annulusInterior, ι p = x
    · obtain ⟨p, _, hp⟩ := hx; exact Or.inl ⟨p, hp⟩
    · exact Or.inr hx
  have hcont_range : ContinuousOn F (Set.range ι) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e := hι.isEmbedding.toHomeomorph
    have hcomp : (Set.range ι).domRestrict F =
        fun y : Set.range ι ↦ ι (annulusTwistHomeo k (e.symm y)) := by
      ext ⟨_, p, rfl⟩
      change F (ι p) = ι (annulusTwistHomeo k (e.symm ⟨ι p, p, rfl⟩))
      rw [hF_collar, IsEmbedding.toHomeomorph_symm_apply]
    rw [hcomp]
    exact ι.continuous.comp ((annulusTwistHomeo k).continuous.comp e.symm.continuous)
  have hcont_compl : ContinuousOn F (ι '' annulusInterior)ᶜ :=
    continuousOn_id.congr fun _ hx ↦ hF_not_int hx
  exact continuousOn_univ.mp (hcover ▸ hcont_range.union_of_isClosed hcont_compl
    hι.isClosed_range hι.isOpen_image_annulusInterior.isClosed_compl)

/-- The *implanted $k$-th power Dehn twist* self-homeomorphism $T_{\iota, k} \in \mathrm{Homeo}(X)$
along an admissible annular collar `ι : C(CompactAnnulus, X)`, acting as `ι (annulusTwistHomeo k p)`
on collar points `ι p` and as the identity outside `Set.range ι`. -/
noncomputable def twistHomeomorph (hι : IsAnnularCollar A ι) (k : ℤ) : X ≃ₜ X where
  toFun := Function.extend ι (fun p ↦ ι (annulusTwistHomeo k p)) id
  invFun := Function.extend ι (fun p ↦ ι (annulusTwistHomeo (-k) p)) id
  left_inv x := by
    by_cases hxr : x ∈ Set.range ι
    · obtain ⟨p, rfl⟩ := hxr
      change Function.extend ι (fun q ↦ ι (annulusTwistHomeo (-k) q)) id
        (Function.extend ι (fun q ↦ ι (annulusTwistHomeo k q)) id (ι p)) = ι p
      rw [hι.injective.extend_apply, hι.injective.extend_apply, ← Homeomorph.mul_apply,
        ← annulusTwistHomeo_add, neg_add_cancel, annulusTwistHomeo_zero, Homeomorph.one_apply]
    · simp [Function.extend_apply' _ _ _ hxr]
  right_inv x := by
    by_cases hxr : x ∈ Set.range ι
    · obtain ⟨p, rfl⟩ := hxr
      change Function.extend ι (fun q ↦ ι (annulusTwistHomeo k q)) id
        (Function.extend ι (fun q ↦ ι (annulusTwistHomeo (-k) q)) id (ι p)) = ι p
      rw [hι.injective.extend_apply, hι.injective.extend_apply, ← Homeomorph.mul_apply,
        ← annulusTwistHomeo_add, add_neg_cancel, annulusTwistHomeo_zero, Homeomorph.one_apply]
    · simp [Function.extend_apply' _ _ _ hxr]
  continuous_toFun := continuous_extendTwist hι k
  continuous_invFun := continuous_extendTwist hι (-k)

/-- Definitional unfolding of `IsAnnularCollar.twistHomeomorph`. -/
theorem twistHomeomorph_def (hι : IsAnnularCollar A ι) (k : ℤ) :
    (hι.twistHomeomorph k : X → X) =
      Function.extend ι (fun p ↦ ι (annulusTwistHomeo k p)) id := by rfl

/-- Evaluating `hι.twistHomeomorph k` on a collar point `ι p`. -/
@[simp, grind =] theorem twistHomeomorph_apply_collar (hι : IsAnnularCollar A ι) (k : ℤ)
    (p : CompactAnnulus) :
    hι.twistHomeomorph k (ι p) = ι (annulusTwistHomeo k p) :=
  hι.injective.extend_apply (fun q ↦ ι (annulusTwistHomeo k q)) id p

/-- Outside `Set.range ι`, `hι.twistHomeomorph k` acts as the identity. -/
theorem twistHomeomorph_apply_of_notMem_range (hι : IsAnnularCollar A ι) (k : ℤ) {x : X}
    (hx : x ∉ Set.range ι) : hι.twistHomeomorph k x = x :=
  Function.extend_apply' (fun q ↦ ι (annulusTwistHomeo k q)) id x hx

/-- Outside the open annular core `ι '' annulusInterior` (including on `ι '' annulusBoundary`),
`hι.twistHomeomorph k` fixes every point of `X`. -/
theorem twistHomeomorph_apply_of_notMem_interior (hι : IsAnnularCollar A ι) (k : ℤ) {x : X}
    (hx : x ∉ ι '' annulusInterior) : hι.twistHomeomorph k x = x := by
  by_cases hxr : x ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := hxr
    have hp_not_int : p ∉ annulusInterior := fun hp ↦ hx ⟨p, hp, rfl⟩
    have hp_bd : p ∈ annulusBoundary := by
      rwa [annulusInterior_eq_compl_annulusBoundary, mem_compl_iff, not_not] at hp_not_int
    rw [twistHomeomorph_apply_collar, annulusTwistHomeo_apply_of_mem_annulusBoundary k hp_bd]
  · exact hι.twistHomeomorph_apply_of_notMem_range k hxr

/-- Changing the marked subset `A` while keeping `ι` fixed leaves `twistHomeomorph` unchanged. -/
theorem twistHomeomorph_congr_set (hιA : IsAnnularCollar A ι) (hιB : IsAnnularCollar B ι)
    (k : ℤ) : hιA.twistHomeomorph k = hιB.twistHomeomorph k := by ext x; rfl

/-- The moved-point set `Homeomorph.movedPts (hι.twistHomeomorph k)` lies inside
`ι '' annulusInterior`. -/
theorem movedPts_twistHomeomorph_subset (hι : IsAnnularCollar A ι) (k : ℤ) :
    Homeomorph.movedPts (hι.twistHomeomorph k) ⊆ ι '' annulusInterior :=
  fun _ hx ↦ by_contra fun hx_not ↦
    (Homeomorph.mem_movedPts_iff.mp hx) (hι.twistHomeomorph_apply_of_notMem_interior k hx_not)

/-- The closed topological support `Homeomorph.topologicalSupport (hι.twistHomeomorph k)` lies
inside the closed collar image `Set.range ι`. -/
theorem topologicalSupport_twistHomeomorph_subset (hι : IsAnnularCollar A ι) (k : ℤ) :
    Homeomorph.topologicalSupport (hι.twistHomeomorph k) ⊆ Set.range ι :=
  (Homeomorph.topologicalSupport_subset_iff_movedPts_subset hι.isClosed_range).mpr
    ((hι.movedPts_twistHomeomorph_subset k).trans (image_subset_range ι annulusInterior))

/-- Every `hι.twistHomeomorph k` belongs to `Homeomorph.rigidStabilizer (ι '' annulusInterior)`. -/
theorem twistHomeomorph_mem_rigidStabilizer (hι : IsAnnularCollar A ι) (k : ℤ) :
    hι.twistHomeomorph k ∈ Homeomorph.rigidStabilizer (ι '' annulusInterior) :=
  Homeomorph.mem_rigidStabilizer_iff_movedPts_subset.mpr (hι.movedPts_twistHomeomorph_subset k)

/-- Every implanted Dehn twist `hι.twistHomeomorph k` fixes the marked subset `A` pointwise. -/
theorem twistHomeomorph_mem_fixingSubgroup (hι : IsAnnularCollar A ι) (k : ℤ) :
    hι.twistHomeomorph k ∈ fixingSubgroup (X ≃ₜ X) A :=
  (mem_fixingSubgroup_iff (X ≃ₜ X)).mpr fun _ ha ↦
    hι.twistHomeomorph_apply_of_notMem_interior k
      (disjoint_right.mp hι.disjoint_image_annulusInterior ha)

/-- At exponent `0`, the implanted Dehn twist is `1`. -/
@[simp] theorem twistHomeomorph_zero (hι : IsAnnularCollar A ι) : hι.twistHomeomorph 0 = 1 := by
  ext x
  by_cases hxr : x ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := hxr; simp
  · rw [hι.twistHomeomorph_apply_of_notMem_range 0 hxr, Homeomorph.one_apply]

/-- Group law $T_{\iota, k + m} = T_{\iota, k} \circ T_{\iota, m}$ in `X ≃ₜ X`. -/
theorem twistHomeomorph_add (hι : IsAnnularCollar A ι) (k m : ℤ) :
    hι.twistHomeomorph (k + m) = hι.twistHomeomorph k * hι.twistHomeomorph m := by
  ext x
  by_cases hxr : x ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := hxr
    rw [twistHomeomorph_apply_collar, Homeomorph.mul_apply, twistHomeomorph_apply_collar,
      twistHomeomorph_apply_collar, annulusTwistHomeo_add, Homeomorph.mul_apply]
  · rw [hι.twistHomeomorph_apply_of_notMem_range (k + m) hxr, Homeomorph.mul_apply,
      hι.twistHomeomorph_apply_of_notMem_range m hxr,
      hι.twistHomeomorph_apply_of_notMem_range k hxr]

/-- Negating the exponent inverts the implanted Dehn twist in `X ≃ₜ X`. -/
@[simp] theorem twistHomeomorph_neg (hι : IsAnnularCollar A ι) (k : ℤ) :
    hι.twistHomeomorph (-k) = (hι.twistHomeomorph k)⁻¹ := by ext x; rfl

/-- `(hι.twistHomeomorph k).symm` equals `hι.twistHomeomorph (-k)`. -/
@[simp] theorem twistHomeomorph_symm (hι : IsAnnularCollar A ι) (k : ℤ) :
    (hι.twistHomeomorph k).symm = hι.twistHomeomorph (-k) := by ext x; rfl

/-- Evaluating `(hι.twistHomeomorph k).symm` on a collar point `ι p`. -/
theorem twistHomeomorph_symm_apply_collar (hι : IsAnnularCollar A ι) (k : ℤ)
    (p : CompactAnnulus) :
    (hι.twistHomeomorph k).symm (ι p) = ι (annulusTwistHomeo (-k) p) := by
  rw [twistHomeomorph_symm, twistHomeomorph_apply_collar]

/-- Power-`k` implanted Dehn twist bundled in `fixingSubgroup (X ≃ₜ X) A`. -/
noncomputable def relTwist (hι : IsAnnularCollar A ι) (k : ℤ) : fixingSubgroup (X ≃ₜ X) A :=
  ⟨hι.twistHomeomorph k, hι.twistHomeomorph_mem_fixingSubgroup k⟩

/-- Definitional unfolding of `IsAnnularCollar.relTwist`. -/
theorem relTwist_def (hι : IsAnnularCollar A ι) (k : ℤ) :
    hι.relTwist k = ⟨hι.twistHomeomorph k, hι.twistHomeomorph_mem_fixingSubgroup k⟩ := by rfl

/-- Coercion of `hι.relTwist k` to `X ≃ₜ X` equals `hι.twistHomeomorph k`. -/
@[simp, grind =] theorem coe_relTwist (hι : IsAnnularCollar A ι) (k : ℤ) :
    (hι.relTwist k : X ≃ₜ X) = hι.twistHomeomorph k := by rfl

/-- At exponent `0`, `hι.relTwist 0` is the identity in `fixingSubgroup (X ≃ₜ X) A`. -/
@[simp] theorem relTwist_zero (hι : IsAnnularCollar A ι) : hι.relTwist 0 = 1 :=
  Subtype.ext hι.twistHomeomorph_zero

/-- Group law `hι.relTwist (k + m) = hι.relTwist k * hι.relTwist m` in
`fixingSubgroup (X ≃ₜ X) A`. -/
theorem relTwist_add (hι : IsAnnularCollar A ι) (k m : ℤ) :
    hι.relTwist (k + m) = hι.relTwist k * hι.relTwist m :=
  Subtype.ext (hι.twistHomeomorph_add k m)

/-- Negating the exponent inverts `hι.relTwist k`. -/
@[simp] theorem relTwist_neg (hι : IsAnnularCollar A ι) (k : ℤ) :
    hι.relTwist (-k) = (hι.relTwist k)⁻¹ := Subtype.ext (hι.twistHomeomorph_neg k)

/-- Relative mapping class $\tau_\iota^k = [T_{\iota, k}] \in \mathrm{Mod}(X, A)$ of the implanted
$k$-th power Dehn twist. -/
noncomputable def dehnTwistClass (hι : IsAnnularCollar A ι) (k : ℤ) :
    Homeomorph.RelMappingClassGroup X A :=
  Homeomorph.RelMappingClassGroup.mk (hι.relTwist k)

/-- Definitional unfolding of `IsAnnularCollar.dehnTwistClass`. -/
theorem dehnTwistClass_def (hι : IsAnnularCollar A ι) (k : ℤ) :
    hι.dehnTwistClass k = Homeomorph.RelMappingClassGroup.mk (hι.relTwist k) := by rfl

/-- At exponent `0`, `hι.dehnTwistClass 0` is the identity mapping class. -/
@[simp] theorem dehnTwistClass_zero (hι : IsAnnularCollar A ι) : hι.dehnTwistClass 0 = 1 := by
  rw [dehnTwistClass_def, relTwist_zero, map_one]

/-- Group law $\tau_\iota^{k + m} = \tau_\iota^k \tau_\iota^m$ in
`Homeomorph.RelMappingClassGroup X A`. -/
theorem dehnTwistClass_add (hι : IsAnnularCollar A ι) (k m : ℤ) :
    hι.dehnTwistClass (k + m) = hι.dehnTwistClass k * hι.dehnTwistClass m := by
  rw [dehnTwistClass_def, relTwist_add, map_mul, ← dehnTwistClass_def, ← dehnTwistClass_def]

/-- Negating the exponent inverts `hι.dehnTwistClass k`. -/
@[simp] theorem dehnTwistClass_neg (hι : IsAnnularCollar A ι) (k : ℤ) :
    hι.dehnTwistClass (-k) = (hι.dehnTwistClass k)⁻¹ := by
  rw [dehnTwistClass_def, relTwist_neg, map_inv, ← dehnTwistClass_def]

/-- Group homomorphism `Multiplicative ℤ →* Homeomorph.RelMappingClassGroup X A` sending
`Multiplicative.ofAdd k` to `hι.dehnTwistClass k`. -/
noncomputable def dehnTwistHom (hι : IsAnnularCollar A ι) :
    Multiplicative ℤ →* Homeomorph.RelMappingClassGroup X A where
  toFun g := hι.dehnTwistClass (Multiplicative.toAdd g)
  map_one' := by rw [toAdd_one, dehnTwistClass_zero]
  map_mul' g₁ g₂ := by rw [toAdd_mul, dehnTwistClass_add]

/-- Definitional unfolding of `IsAnnularCollar.dehnTwistHom`. -/
theorem dehnTwistHom_def (hι : IsAnnularCollar A ι) :
    (hι.dehnTwistHom : Multiplicative ℤ → Homeomorph.RelMappingClassGroup X A) =
      fun g ↦ hι.dehnTwistClass (Multiplicative.toAdd g) := by rfl

/-- Evaluation of `hι.dehnTwistHom` on `g : Multiplicative ℤ`. -/
@[simp, grind =] theorem dehnTwistHom_apply (hι : IsAnnularCollar A ι) (g : Multiplicative ℤ) :
    hι.dehnTwistHom g = hι.dehnTwistClass (Multiplicative.toAdd g) := by rfl

/-- Evaluation of `hι.dehnTwistHom` on `Multiplicative.ofAdd k`. -/
theorem dehnTwistHom_ofAdd (hι : IsAnnularCollar A ι) (k : ℤ) :
    hι.dehnTwistHom (Multiplicative.ofAdd k) = hι.dehnTwistClass k := by rfl

/-- Integer power law `(hι.dehnTwistClass 1) ^ k = hι.dehnTwistClass k`. -/
theorem dehnTwistClass_one_zpow (hι : IsAnnularCollar A ι) (k : ℤ) :
    (hι.dehnTwistClass 1) ^ k = hι.dehnTwistClass k := by
  have hhom := hι.dehnTwistHom.map_zpow (Multiplicative.ofAdd 1) k
  rw [dehnTwistHom_ofAdd, dehnTwistHom_apply, toAdd_zpow, toAdd_ofAdd, smul_eq_mul,
    mul_one] at hhom
  exact hhom.symm

/-- Group homomorphism `Multiplicative ℤ →* Homeomorph.MappingClassGroup X` into the extended
mapping class group obtained by forgetting the marked subset `A`. -/
noncomputable def mappingClassDehnTwistHom (hι : IsAnnularCollar A ι) :
    Multiplicative ℤ →* Homeomorph.MappingClassGroup X :=
  (Homeomorph.RelMappingClassGroup.toMappingClassGroup A).comp hι.dehnTwistHom

/-- Definitional unfolding of `IsAnnularCollar.mappingClassDehnTwistHom`. -/
theorem mappingClassDehnTwistHom_def (hι : IsAnnularCollar A ι) :
    hι.mappingClassDehnTwistHom =
      (Homeomorph.RelMappingClassGroup.toMappingClassGroup A).comp hι.dehnTwistHom := by rfl

/-- Evaluation of `hι.mappingClassDehnTwistHom` on `g : Multiplicative ℤ`. -/
@[simp, grind =] theorem mappingClassDehnTwistHom_apply (hι : IsAnnularCollar A ι)
    (g : Multiplicative ℤ) :
    hι.mappingClassDehnTwistHom g =
      Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph (Multiplicative.toAdd g)) := by
  rw [mappingClassDehnTwistHom_def, MonoidHom.comp_apply, dehnTwistHom_apply, dehnTwistClass_def,
    Homeomorph.RelMappingClassGroup.toMappingClassGroup_mk, coe_relTwist]

/-- Evaluation of `hι.mappingClassDehnTwistHom` on `Multiplicative.ofAdd k`. -/
theorem mappingClassDehnTwistHom_ofAdd (hι : IsAnnularCollar A ι) (k : ℤ) :
    hι.mappingClassDehnTwistHom (Multiplicative.ofAdd k) =
      Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph k) :=
  hι.mappingClassDehnTwistHom_apply (Multiplicative.ofAdd k)

/-- Subset-forgetting compatibility: forgetting `A ⊆ B` carries `hι.dehnTwistClass k` to
`(hι.mono_set hAB).dehnTwistClass k`. -/
@[simp] theorem forget_dehnTwistClass (hAB : A ⊆ B) (hι : IsAnnularCollar B ι) (k : ℤ) :
    Homeomorph.RelMappingClassGroup.forget hAB (hι.dehnTwistClass k) =
      (hι.mono_set hAB).dehnTwistClass k := by
  rw [dehnTwistClass_def, dehnTwistClass_def, Homeomorph.RelMappingClassGroup.forget_mk]
  exact congrArg Homeomorph.RelMappingClassGroup.mk
    (Subtype.ext (twistHomeomorph_congr_set hι (hι.mono_set hAB) k))

/-! ### 2. Conjugation Transport and Disjoint-Collar Commutativity -/

/-- Postcomposing an admissible annular collar `ι` in `(X, A)` with `h : X ≃ₜ Y` yields an
admissible annular collar `h.toContinuousMap.comp ι` in `(Y, h '' A)`. -/
theorem comp_homeomorph (hι : IsAnnularCollar A ι) (h : X ≃ₜ Y) :
    IsAnnularCollar (h '' A) (h.toContinuousMap.comp ι) := by
  refine ⟨h.isClosedEmbedding.comp hι.isClosedEmbedding, ?_, ?_⟩
  · change IsOpen (((h : X → Y) ∘ ι) '' annulusInterior)
    rw [Set.image_comp]; exact h.isOpenMap _ hι.isOpen_image_annulusInterior
  · change Disjoint (((h : X → Y) ∘ ι) '' annulusInterior) (h '' A)
    rw [Set.image_comp, Set.disjoint_image_iff h.injective]
    exact hι.disjoint_image_annulusInterior

/-- Exact conjugation formula $h \circ T_{\iota, k} \circ h^{-1} = T_{h \circ \iota, k}$ under
transport along any homeomorphism `h : X ≃ₜ Y`. -/
@[simp] theorem homeoCongr_twistHomeomorph (hι : IsAnnularCollar A ι) (h : X ≃ₜ Y) (k : ℤ) :
    Homeomorph.homeoCongr h (hι.twistHomeomorph k) =
      (hι.comp_homeomorph h).twistHomeomorph k := by
  ext y
  rw [Homeomorph.homeoCongr_apply_apply]
  by_cases hy : y ∈ Set.range (h.toContinuousMap.comp ι)
  · obtain ⟨p, rfl⟩ := hy
    change h (hι.twistHomeomorph k (h.symm (h (ι p)))) =
      (hι.comp_homeomorph h).twistHomeomorph k ((h.toContinuousMap.comp ι) p)
    rw [h.symm_apply_apply, twistHomeomorph_apply_collar, twistHomeomorph_apply_collar]; rfl
  · rw [twistHomeomorph_apply_of_notMem_range _ _ hy]
    have hxy : h.symm y ∉ Set.range ι := fun ⟨p, hp⟩ ↦
      hy ⟨p, by change h (ι p) = y; rw [hp, h.apply_symm_apply]⟩
    rw [twistHomeomorph_apply_of_notMem_range _ _ hxy, h.apply_symm_apply]

/-- Self-homeomorphism conjugation formula `h * hι.twistHomeomorph k * h⁻¹ =
(hι.comp_homeomorph h).twistHomeomorph k` in `X ≃ₜ X`. -/
theorem conj_twistHomeomorph (hι : IsAnnularCollar A ι) (h : X ≃ₜ X) (k : ℤ) :
    h * hι.twistHomeomorph k * h⁻¹ = (hι.comp_homeomorph h).twistHomeomorph k := by
  ext x
  change h (hι.twistHomeomorph k (h.symm x)) = (hι.comp_homeomorph h).twistHomeomorph k x
  rw [← Homeomorph.homeoCongr_apply_apply, hι.homeoCongr_twistHomeomorph h k]

/-- Mapping-class transport formula $h_*(\tau_\iota^k) = \tau_{h \circ \iota}^k$ along any
homeomorphism `h : X ≃ₜ Y`. -/
@[simp] theorem congr_dehnTwistClass (hι : IsAnnularCollar A ι) (h : X ≃ₜ Y) (k : ℤ) :
    Homeomorph.RelMappingClassGroup.congr h A (hι.dehnTwistClass k) =
      (hι.comp_homeomorph h).dehnTwistClass k := by
  rw [dehnTwistClass_def, dehnTwistClass_def, Homeomorph.RelMappingClassGroup.congr_mk]
  exact congrArg Homeomorph.RelMappingClassGroup.mk
    (Subtype.ext (hι.homeoCongr_twistHomeomorph h k))

/-- Homomorphism-level transport formula for `dehnTwistHom` along `h : X ≃ₜ Y`. -/
theorem congr_comp_dehnTwistHom (hι : IsAnnularCollar A ι) (h : X ≃ₜ Y) :
    (Homeomorph.RelMappingClassGroup.congr h A).toMonoidHom.comp hι.dehnTwistHom =
      (hι.comp_homeomorph h).dehnTwistHom :=
  MonoidHom.ext fun g ↦ hι.congr_dehnTwistClass h (Multiplicative.toAdd g)

/-- Extended mapping-class transport formula for `mappingClassDehnTwistHom` along `h : X ≃ₜ Y`. -/
theorem congr_comp_mappingClassDehnTwistHom (hι : IsAnnularCollar A ι) (h : X ≃ₜ Y) :
    (Homeomorph.MappingClassGroup.congr h).toMonoidHom.comp hι.mappingClassDehnTwistHom =
      (hι.comp_homeomorph h).mappingClassDehnTwistHom :=
  MonoidHom.ext fun g ↦ by
    simp [mappingClassDehnTwistHom_apply, Homeomorph.MappingClassGroup.congr_mk,
      homeoCongr_twistHomeomorph]

/-- Postcomposing an admissible annular collar `ι` in `(X, A)` with `g : fixingSubgroup (X ≃ₜ X) A`
yields an admissible annular collar in `(X, A)`. -/
theorem comp_fixingSubgroup (hι : IsAnnularCollar A ι) (g : fixingSubgroup (X ≃ₜ X) A) :
    IsAnnularCollar A ((g : X ≃ₜ X).toContinuousMap.comp ι) := by
  have himg : (g : X ≃ₜ X) '' A = A := by
    ext x
    refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨x, hx, (mem_fixingSubgroup_iff
        (X ≃ₜ X)).mp g.property x hx⟩⟩
    have hga : (g : X ≃ₜ X) a = a := (mem_fixingSubgroup_iff (X ≃ₜ X)).mp g.property a ha
    rwa [← hax, hga]
  simpa only [himg] using hι.comp_homeomorph (g : X ≃ₜ X)

/-- Conjugation formula in `fixingSubgroup (X ≃ₜ X) A`:
`g * hι.relTwist k * g⁻¹ = (hι.comp_fixingSubgroup g).relTwist k`. -/
theorem conj_relTwist (hι : IsAnnularCollar A ι) (g : fixingSubgroup (X ≃ₜ X) A) (k : ℤ) :
    g * hι.relTwist k * g⁻¹ = (hι.comp_fixingSubgroup g).relTwist k := by
  apply Subtype.ext
  change (g : X ≃ₜ X) * hι.twistHomeomorph k * (g : X ≃ₜ X)⁻¹ =
    (hι.comp_fixingSubgroup g).twistHomeomorph k
  rw [hι.conj_twistHomeomorph (g : X ≃ₜ X) k]
  exact twistHomeomorph_congr_set (hι.comp_homeomorph (g : X ≃ₜ X)) (hι.comp_fixingSubgroup g) k

/-- Inner conjugation formula $[g]\,\tau_\iota^k\,[g]^{-1} = \tau_{g \circ \iota}^k$ in
`Homeomorph.RelMappingClassGroup X A` for any `g : fixingSubgroup (X ≃ₜ X) A`. -/
theorem conj_dehnTwistClass (hι : IsAnnularCollar A ι) (g : fixingSubgroup (X ≃ₜ X) A) (k : ℤ) :
    Homeomorph.RelMappingClassGroup.mk g * hι.dehnTwistClass k *
        (Homeomorph.RelMappingClassGroup.mk g)⁻¹ =
      (hι.comp_fixingSubgroup g).dehnTwistClass k := by
  rw [dehnTwistClass_def, dehnTwistClass_def, ← map_inv, ← map_mul, ← map_mul, hι.conj_relTwist]

/-- Implanted Dehn twists along two admissible annular collars whose open interiors are disjoint
commute in `X ≃ₜ X`. -/
theorem commute_twistHomeomorph_of_disjoint {A₁ A₂ : Set X} {ι₁ ι₂ : C(CompactAnnulus, X)}
    (hι₁ : IsAnnularCollar A₁ ι₁) (hι₂ : IsAnnularCollar A₂ ι₂)
    (hdisj : Disjoint (ι₁ '' annulusInterior) (ι₂ '' annulusInterior)) (k m : ℤ) :
    Commute (hι₁.twistHomeomorph k) (hι₂.twistHomeomorph m) :=
  Homeomorph.commute_of_disjoint_movedPts
    (hdisj.mono (hι₁.movedPts_twistHomeomorph_subset k) (hι₂.movedPts_twistHomeomorph_subset m))

/-- Implanted relative Dehn twists along two admissible annular collars in `(X, A)` with disjoint
open interiors commute in `fixingSubgroup (X ≃ₜ X) A`. -/
theorem commute_relTwist_of_disjoint {ι₁ ι₂ : C(CompactAnnulus, X)}
    (hι₁ : IsAnnularCollar A ι₁) (hι₂ : IsAnnularCollar A ι₂)
    (hdisj : Disjoint (ι₁ '' annulusInterior) (ι₂ '' annulusInterior)) (k m : ℤ) :
    Commute (hι₁.relTwist k) (hι₂.relTwist m) :=
  Subtype.ext ((commute_twistHomeomorph_of_disjoint hι₁ hι₂ hdisj k m).eq)

/-- Relative Dehn twist mapping classes along two admissible annular collars in `(X, A)` with
disjoint open interiors commute in `Homeomorph.RelMappingClassGroup X A`. -/
theorem commute_dehnTwistClass_of_disjoint {ι₁ ι₂ : C(CompactAnnulus, X)}
    (hι₁ : IsAnnularCollar A ι₁) (hι₂ : IsAnnularCollar A ι₂)
    (hdisj : Disjoint (ι₁ '' annulusInterior) (ι₂ '' annulusInterior)) (k m : ℤ) :
    Commute (hι₁.dehnTwistClass k) (hι₂.dehnTwistClass m) :=
  (commute_relTwist_of_disjoint hι₁ hι₂ hdisj k m).map Homeomorph.RelMappingClassGroup.mk

end CollarsAndImplantedTwists
end IsAnnularCollar

/-! ### 3. Tautological Model Collar and `[Nontrivial]` Collar Witnesses -/

section ModelCollarAndWitnesses

/-- The identity map `ContinuousMap.id CompactAnnulus` is an admissible annular collar in
`(CompactAnnulus, annulusBoundary)`. -/
theorem isAnnularCollar_id :
    IsAnnularCollar annulusBoundary (ContinuousMap.id CompactAnnulus) :=
  ⟨Topology.IsClosedEmbedding.id,
    by simpa only [ContinuousMap.coe_id, image_id] using isOpen_annulusInterior,
    by simpa only [ContinuousMap.coe_id, image_id] using disjoint_annulusInterior_annulusBoundary⟩

/-- For the tautological collar `isAnnularCollar_id` on `(CompactAnnulus, annulusBoundary)`,
`twistHomeomorph k` recovers the model twist `annulusTwistHomeo k`. -/
@[simp] theorem twistHomeomorph_isAnnularCollar_id (k : ℤ) :
    isAnnularCollar_id.twistHomeomorph k = annulusTwistHomeo k :=
  Homeomorph.ext (isAnnularCollar_id.twistHomeomorph_apply_collar k)

/-- On `(CompactAnnulus, annulusBoundary)`, `isAnnularCollar_id.relTwist k = annulusTwist k`. -/
@[simp] theorem relTwist_isAnnularCollar_id (k : ℤ) :
    isAnnularCollar_id.relTwist k = annulusTwist k :=
  Subtype.ext (twistHomeomorph_isAnnularCollar_id k)

/-- On `(CompactAnnulus, annulusBoundary)`, `isAnnularCollar_id.dehnTwistClass k` equals
`annulusTwistHom (Multiplicative.ofAdd k)`. -/
@[simp] theorem dehnTwistClass_isAnnularCollar_id (k : ℤ) :
    isAnnularCollar_id.dehnTwistClass k = annulusTwistHom (Multiplicative.ofAdd k) := by
  rw [IsAnnularCollar.dehnTwistClass_def, relTwist_isAnnularCollar_id, annulusTwistHom_ofAdd]

/-- On `(CompactAnnulus, annulusBoundary)`, `isAnnularCollar_id.dehnTwistHom = annulusTwistHom`. -/
@[simp] theorem dehnTwistHom_isAnnularCollar_id :
    isAnnularCollar_id.dehnTwistHom = annulusTwistHom :=
  MonoidHom.ext fun g ↦ by
    rw [IsAnnularCollar.dehnTwistHom_apply, dehnTwistClass_isAnnularCollar_id, ofAdd_toAdd]

/-- The fundamental Dehn twist `isAnnularCollar_id.dehnTwistClass 1` of the tautological collar
does not have finite order in `Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary`. -/
theorem not_isOfFinOrder_dehnTwistClass_isAnnularCollar_id_one :
    ¬ IsOfFinOrder (isAnnularCollar_id.dehnTwistClass 1) := by
  rw [dehnTwistClass_isAnnularCollar_id]; exact not_isOfFinOrder_annulusTwistHom_one

/-- `isAnnularCollar_id.dehnTwistClass 1` has `orderOf = 0` in
`Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary`. -/
theorem orderOf_dehnTwistClass_isAnnularCollar_id_one :
    orderOf (isAnnularCollar_id.dehnTwistClass 1) = 0 :=
  orderOf_eq_zero_iff.mpr not_isOfFinOrder_dehnTwistClass_isAnnularCollar_id_one

/-- Negative `[Nontrivial]` witness for `IsAnnularCollar`: `ContinuousMap.id CompactAnnulus` is not
an admissible annular collar relative to `Set.univ`. -/
theorem not_isAnnularCollar_univ_id :
    ¬ IsAnnularCollar (Set.univ : Set CompactAnnulus) (ContinuousMap.id CompactAnnulus) := by
  intro h
  obtain ⟨p, hp⟩ := annulusInterior_nonempty
  exact disjoint_left.mp h.disjoint_image_annulusInterior ⟨p, hp, rfl⟩ (mem_univ p)

/-- Left inclusion of `CompactAnnulus` into `CompactAnnulus ⊕ CompactAnnulus`. -/
def compactAnnulusInl : C(CompactAnnulus, CompactAnnulus ⊕ CompactAnnulus) :=
  ⟨Sum.inl, continuous_inl⟩

/-- Definitional unfolding of `compactAnnulusInl`. -/
theorem compactAnnulusInl_def :
    (compactAnnulusInl : CompactAnnulus → CompactAnnulus ⊕ CompactAnnulus) = Sum.inl := by rfl

/-- Evaluation of `compactAnnulusInl` at a point `p : CompactAnnulus`. -/
@[simp, grind =] theorem compactAnnulusInl_apply (p : CompactAnnulus) :
    compactAnnulusInl p = Sum.inl p := by rfl

/-- Right inclusion of `CompactAnnulus` into `CompactAnnulus ⊕ CompactAnnulus`. -/
def compactAnnulusInr : C(CompactAnnulus, CompactAnnulus ⊕ CompactAnnulus) :=
  ⟨Sum.inr, continuous_inr⟩

/-- Definitional unfolding of `compactAnnulusInr`. -/
theorem compactAnnulusInr_def :
    (compactAnnulusInr : CompactAnnulus → CompactAnnulus ⊕ CompactAnnulus) = Sum.inr := by rfl

/-- Evaluation of `compactAnnulusInr` at a point `p : CompactAnnulus`. -/
@[simp, grind =] theorem compactAnnulusInr_apply (p : CompactAnnulus) :
    compactAnnulusInr p = Sum.inr p := by rfl

/-- Left summand inclusion `compactAnnulusInl` is an admissible annular collar in
`CompactAnnulus ⊕ CompactAnnulus` relative to
`Sum.inl '' annulusBoundary ∪ Sum.inr '' annulusBoundary`. -/
theorem isAnnularCollar_inl :
    IsAnnularCollar (Sum.inl '' annulusBoundary ∪ Sum.inr '' annulusBoundary)
      compactAnnulusInl := by
  refine ⟨Topology.IsClosedEmbedding.inl,
    Topology.IsOpenEmbedding.inl.isOpenMap _ isOpen_annulusInterior, disjoint_union_right.mpr ?_⟩
  refine ⟨(Set.disjoint_image_iff Sum.inl_injective).mpr disjoint_annulusInterior_annulusBoundary,
    disjoint_left.mpr ?_⟩
  rintro _ ⟨p, _, rfl⟩ ⟨q, _, h₂⟩
  exact Sum.inl_ne_inr ((compactAnnulusInl_apply p).symm.trans h₂.symm)

/-- Right summand inclusion `compactAnnulusInr` is an admissible annular collar in
`CompactAnnulus ⊕ CompactAnnulus` relative to
`Sum.inl '' annulusBoundary ∪ Sum.inr '' annulusBoundary`. -/
theorem isAnnularCollar_inr :
    IsAnnularCollar (Sum.inl '' annulusBoundary ∪ Sum.inr '' annulusBoundary)
      compactAnnulusInr := by
  refine ⟨Topology.IsClosedEmbedding.inr,
    Topology.IsOpenEmbedding.inr.isOpenMap _ isOpen_annulusInterior, disjoint_union_right.mpr ?_⟩
  refine ⟨disjoint_left.mpr ?_,
    (Set.disjoint_image_iff Sum.inr_injective).mpr disjoint_annulusInterior_annulusBoundary⟩
  rintro _ ⟨p, _, rfl⟩ ⟨q, _, h₂⟩
  exact Sum.inl_ne_inr (h₂.trans (compactAnnulusInr_apply p))

/-- The open interiors of `compactAnnulusInl` and `compactAnnulusInr` are disjoint. -/
theorem disjoint_image_annulusInterior_inl_inr :
    Disjoint (compactAnnulusInl '' annulusInterior) (compactAnnulusInr '' annulusInterior) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨p, _, rfl⟩ ⟨q, _, h₂⟩
  exact Sum.inl_ne_inr ((compactAnnulusInl_apply p).symm.trans
    (h₂.symm.trans (compactAnnulusInr_apply q)))

/-- Active `[Nontrivial]` commutativity witness: implanted Dehn twists along `compactAnnulusInl`
and `compactAnnulusInr` commute in `Homeomorph.RelMappingClassGroup
(CompactAnnulus ⊕ CompactAnnulus) (Sum.inl '' annulusBoundary ∪ Sum.inr '' annulusBoundary)`. -/
theorem commute_dehnTwistClass_inl_inr (k m : ℤ) :
    Commute (isAnnularCollar_inl.dehnTwistClass k) (isAnnularCollar_inr.dehnTwistClass m) :=
  IsAnnularCollar.commute_dehnTwistClass_of_disjoint isAnnularCollar_inl isAnnularCollar_inr
    disjoint_image_annulusInterior_inl_inr k m

/-- Combined `[Nontrivial]` positive and negative witness for `IsAnnularCollar` on
`CompactAnnulus`. -/
theorem exists_isAnnularCollar_and_not_isAnnularCollar :
    (∃ A : Set CompactAnnulus, ∃ ι : C(CompactAnnulus, CompactAnnulus), IsAnnularCollar A ι) ∧
      (∃ A : Set CompactAnnulus, ∃ ι : C(CompactAnnulus, CompactAnnulus), ¬ IsAnnularCollar A ι) :=
  ⟨⟨annulusBoundary, ContinuousMap.id CompactAnnulus, isAnnularCollar_id⟩,
    ⟨Set.univ, ContinuousMap.id CompactAnnulus, not_isAnnularCollar_univ_id⟩⟩

end ModelCollarAndWitnesses
end TopologicalSpace

/-! ### 4. Picard--Lefschetz Braid Relation and Infinite-Order Detection -/

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

section PicardLefschetz

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {ω : BilinForm R M}

/-- Sign invariance in the transvection vector: $\tau_{-v, c} = \tau_{v, c}$. -/
@[simp]
theorem IsAlt.symplecticTransvection_neg_left (hω : ω.IsAlt) (v : M) (c : R) :
    hω.symplecticTransvection (-v) c = hω.symplecticTransvection v c := by
  simpa using symplecticTransvection_smul_left hω (-1 : R) v c

/-- Orthogonality commutativity: if $\omega(u, w) = 0$, then $\tau_{u, a}$ and $\tau_{w, b}$
commute in `M ≃ₗ[R] M` for all `a, b : R`. -/
theorem IsAlt.commute_symplecticTransvection_of_apply_eq_zero (hω : ω.IsAlt) {u w : M}
    (huw : ω u w = 0) (a b : R) :
    Commute (hω.symplecticTransvection u a) (hω.symplecticTransvection w b) := by
  have hwu : ω w u = 0 := by rw [← hω.neg_eq u w, huw, neg_zero]
  rw [commute_iff_eq]; ext x
  simp only [mul_apply_eq_comp, symplecticTransvection_apply, map_add, map_smul, huw, hwu,
    mul_zero, zero_smul, add_zero]
  abel

/-- When $\omega(u, w) = 1$, $\tau_{u, 1}(\tau_{w, 1}(u)) = -w$. -/
theorem IsAlt.symplecticTransvection_apply_symplecticTransvection_left (hω : ω.IsAlt) {u w : M}
    (huw : ω u w = 1) :
    hω.symplecticTransvection u 1 (hω.symplecticTransvection w 1 u) = -w := by
  have hwu : ω w u = -1 := by rw [← hω.neg_eq u w, huw]
  simp only [symplecticTransvection_apply, one_mul, hwu, map_add, map_neg, hω.self_eq_zero, huw,
    neg_smul, one_smul, zero_smul]
  abel

/-- When $\omega(u, w) = 1$, $\tau_{w, 1}(\tau_{u, 1}(w)) = u$. -/
theorem IsAlt.symplecticTransvection_apply_symplecticTransvection_right (hω : ω.IsAlt) {u w : M}
    (huw : ω u w = 1) :
    hω.symplecticTransvection w 1 (hω.symplecticTransvection u 1 w) = u := by
  have hwu : ω w u = -1 := by rw [← hω.neg_eq u w, huw]
  simp only [symplecticTransvection_apply, one_mul, huw, one_smul, map_add, hω.self_eq_zero, hwu,
    zero_smul, neg_smul]
  abel

/-- **Artin braid relation** for symplectic / Picard--Lefschetz transvections: whenever
$\omega(u, w) = 1$,
$\tau_{u, 1} \circ \tau_{w, 1} \circ \tau_{u, 1} = \tau_{w, 1} \circ \tau_{u, 1} \circ \tau_{w, 1}$
in `M ≃ₗ[R] M`. -/
theorem IsAlt.symplecticTransvection_braid (hω : ω.IsAlt) {u w : M} (huw : ω u w = 1) :
    hω.symplecticTransvection u 1 * hω.symplecticTransvection w 1 *
        hω.symplecticTransvection u 1 =
      hω.symplecticTransvection w 1 * hω.symplecticTransvection u 1 *
        hω.symplecticTransvection w 1 := by
  let g : M ≃ₗ[R] M := hω.symplecticTransvection u 1 * hω.symplecticTransvection w 1
  have hg : g ∈ ω.isometryGroup :=
    mul_mem (symplecticTransvection_mem_isometryGroup hω u 1)
      (symplecticTransvection_mem_isometryGroup hω w 1)
  have hconj := mul_symplecticTransvection_inv_of_mem_isometryGroup hω hg u 1
  have hgu : g u = -w := hω.symplecticTransvection_apply_symplecticTransvection_left huw
  rw [hgu, hω.symplecticTransvection_neg_left] at hconj
  calc
    hω.symplecticTransvection u 1 * hω.symplecticTransvection w 1 * hω.symplecticTransvection u 1
      = (g * hω.symplecticTransvection u 1 * g⁻¹) * g := by dsimp [g]; group
    _ = hω.symplecticTransvection w 1 * g := by rw [hconj]
    _ = hω.symplecticTransvection w 1 * hω.symplecticTransvection u 1 *
          hω.symplecticTransvection w 1 := by simp [g, mul_assoc]

/-- Over any nontrivial commutative ring `R`, if $\omega(u, w) = 1$, then $\tau_{u, 1}$ and
$\tau_{w, 1}$ do not commute in `M ≃ₗ[R] M`. -/
theorem IsAlt.not_commute_symplecticTransvection [Nontrivial R] (hω : ω.IsAlt) {u w : M}
    (huw : ω u w = 1) :
    ¬ Commute (hω.symplecticTransvection u 1) (hω.symplecticTransvection w 1) := by
  intro hcomm
  have heval := DFunLike.congr_fun hcomm.eq w
  change hω.symplecticTransvection u 1 (hω.symplecticTransvection w 1 w) =
    hω.symplecticTransvection w 1 (hω.symplecticTransvection u 1 w) at heval
  rw [hω.symplecticTransvection_apply_symplecticTransvection_right huw] at heval
  simp only [symplecticTransvection_apply, hω.self_eq_zero, mul_zero, zero_smul, add_zero, one_mul,
    huw, one_smul] at heval
  have hw0 : w = 0 := by simpa [add_sub_cancel_right] using congrArg (· - u) heval
  rw [hw0, map_zero] at huw
  exact zero_ne_one huw

/-- Natural-number power formula
`(hω.symplecticTransvection v c) ^ n = hω.symplecticTransvection v (n * c)`. -/
theorem IsAlt.symplecticTransvection_pow (hω : ω.IsAlt) (v : M) (c : R) (n : ℕ) :
    (hω.symplecticTransvection v c) ^ n = hω.symplecticTransvection v ((n : R) * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, symplecticTransvection_mul]
    push_cast
    rw [add_one_mul]

/-- Integer power formula
`(hω.symplecticTransvection v c) ^ k = hω.symplecticTransvection v (k * c)`. -/
theorem IsAlt.symplecticTransvection_zpow (hω : ω.IsAlt) (v : M) (c : R) (k : ℤ) :
    (hω.symplecticTransvection v c) ^ k = hω.symplecticTransvection v ((k : R) * c) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, hω.symplecticTransvection_pow, Int.cast_natCast]
  | negSucc n =>
    rw [zpow_negSucc, hω.symplecticTransvection_pow, symplecticTransvection_inv, Int.cast_negSucc,
      neg_mul]

/-- Over a characteristic-zero commutative ring `R`, if $\omega(u, w) = 1$, then $\tau_{u, 1}$ does
not have finite multiplicative order in `M ≃ₗ[R] M`. -/
theorem IsAlt.not_isOfFinOrder_symplecticTransvection [CharZero R] (hω : ω.IsAlt) {u w : M}
    (huw : ω u w = 1) :
    ¬ IsOfFinOrder (hω.symplecticTransvection u 1) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have heval := DFunLike.congr_fun hpow w
  rw [hω.symplecticTransvection_pow, mul_one] at heval
  change w + ((n : R) * ω u w) • u = w at heval
  rw [huw, mul_one] at heval
  have hnu : (n : R) • u = 0 := add_left_cancel (heval.trans (add_zero w).symm)
  have hpair : ω ((n : R) • u) w = 0 := by rw [hnu, map_zero, LinearMap.zero_apply]
  rw [map_smul, LinearMap.smul_apply, huw, smul_eq_mul, mul_one, Nat.cast_eq_zero] at hpair
  exact hn.ne' hpair

/-- Over `[CharZero R]`, if $\omega(u, w) = 1$, then `orderOf (hω.symplecticTransvection u 1) = 0`.
-/
theorem IsAlt.orderOf_symplecticTransvection_eq_zero [CharZero R] (hω : ω.IsAlt) {u w : M}
    (huw : ω u w = 1) :
    orderOf (hω.symplecticTransvection u 1) = 0 :=
  orderOf_eq_zero_iff.mpr (hω.not_isOfFinOrder_symplecticTransvection huw)

/-- Group-homomorphism infinite-order detection: over `[CharZero R]`, if $\omega(u, w) = 1$ and a
group homomorphism `ρ : G →* (M ≃ₗ[R] M)` maps `g : G` to `hω.symplecticTransvection u 1`, then `g`
does not have finite order in `G`. -/
theorem IsAlt.not_isOfFinOrder_of_map_eq_symplecticTransvection [CharZero R] (hω : ω.IsAlt)
    {u w : M} (huw : ω u w = 1) {G : Type*} [Group G] (ρ : G →* (M ≃ₗ[R] M)) {g : G}
    (hg : ρ g = hω.symplecticTransvection u 1) :
    ¬ IsOfFinOrder g := by
  intro hfin
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  refine hω.not_isOfFinOrder_symplecticTransvection huw
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩)
  rw [← hg, ← map_pow, hpow, map_one]

/-- Group-homomorphism `orderOf = 0` detection: over `[CharZero R]`, if $\omega(u, w) = 1$ and
`ρ : G →* (M ≃ₗ[R] M)` maps `g : G` to `hω.symplecticTransvection u 1`, then `orderOf g = 0`. -/
theorem IsAlt.orderOf_eq_zero_of_map_eq_symplecticTransvection [CharZero R] (hω : ω.IsAlt)
    {u w : M} (huw : ω u w = 1) {G : Type*} [Group G] (ρ : G →* (M ≃ₗ[R] M)) {g : G}
    (hg : ρ g = hω.symplecticTransvection u 1) :
    orderOf g = 0 :=
  orderOf_eq_zero_iff.mpr (hω.not_isOfFinOrder_of_map_eq_symplecticTransvection huw ρ hg)

export IsAlt (symplecticTransvection_neg_left commute_symplecticTransvection_of_apply_eq_zero
  symplecticTransvection_apply_symplecticTransvection_left
  symplecticTransvection_apply_symplecticTransvection_right
  symplecticTransvection_braid not_commute_symplecticTransvection
  symplecticTransvection_pow symplecticTransvection_zpow
  not_isOfFinOrder_symplecticTransvection orderOf_symplecticTransvection_eq_zero
  not_isOfFinOrder_of_map_eq_symplecticTransvection
  orderOf_eq_zero_of_map_eq_symplecticTransvection)

end PicardLefschetz

/-! ### 5. Standard Plane Symplectic Braid and Infinite-Order Witness on `Fin 2 → ℤ` -/

section PlaneSymplecticWitness

/-- Concrete `[Nontrivial]` witness on `Fin 2 → ℤ`: the standard basis vectors `e₁ = ![1, 0]` and
`e₂ = ![0, 1]` pair to `1` under `stdAltFinTwo`, so their symplectic transvections satisfy the Artin
braid relation, do not commute, and have infinite order in `(Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)`. -/
theorem symplecticTransvection_stdAltFinTwo_int_witness :
    let hω := isAlt_stdAltFinTwo (R := ℤ)
    let e₁ : Fin 2 → ℤ := ![1, 0]
    let e₂ : Fin 2 → ℤ := ![0, 1]
    stdAltFinTwo e₁ e₂ = 1 ∧
      hω.symplecticTransvection e₁ 1 * hω.symplecticTransvection e₂ 1 *
          hω.symplecticTransvection e₁ 1 =
        hω.symplecticTransvection e₂ 1 * hω.symplecticTransvection e₁ 1 *
          hω.symplecticTransvection e₂ 1 ∧
      ¬ Commute (hω.symplecticTransvection e₁ 1) (hω.symplecticTransvection e₂ 1) ∧
      ¬ IsOfFinOrder (hω.symplecticTransvection e₁ 1) ∧
      orderOf (hω.symplecticTransvection e₁ 1) = 0 := by
  have he : stdAltFinTwo (![(1 : ℤ), 0]) (![(0 : ℤ), 1]) = 1 := by simp
  exact ⟨he, isAlt_stdAltFinTwo.symplecticTransvection_braid he,
    isAlt_stdAltFinTwo.not_commute_symplecticTransvection he,
    isAlt_stdAltFinTwo.not_isOfFinOrder_symplecticTransvection he,
    isAlt_stdAltFinTwo.orderOf_symplecticTransvection_eq_zero he⟩

end PlaneSymplecticWitness
end LinearMap.BilinForm
