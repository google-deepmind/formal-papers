module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.IsManifold.Interior.Boundary

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Regularity Lowering, Open Gluing, Interior Restriction, and Koopman Algebras

Regularity lowering between diffeomorphism groups, open-submanifold restriction and unique gluing
of compatible open-cover families, intrinsic manifold interior open submanifolds with density and
injectivity of interior restriction, and contravariant/covariant Koopman algebra representations on
spaces of `C^n` functions.

## Main declarations

- `Diffeomorph.ofLe`, `Diffeomorph.ofLeHom`, `Diffeomorph.ofLeHom_injective`,
  `Diffeomorph.toHomeomorphHom_comp_ofLeHom`, `Diffeomorph.toPerm_comp_ofLeHom`,
  `Diffeomorph.ofLeHom_comp_ofLeHom`, `Diffeomorph.ofLeHom_rfl`:
  regularity lowering `M ≃ₘ^n⟮I, J⟯ N → M ≃ₘ^m⟮I, J⟯ N` (`m ≤ n`) and forgetful homomorphism.
- `Diffeomorph.restrictOpens`, `Diffeomorph.IsCompatibleOpenCoverFamily`,
  `Diffeomorph.glueOpenDiffeomorph`,
  `Diffeomorph.IsCompatibleOpenCoverFamily.existsUnique_diffeomorph`:
  open-submanifold restriction and unique global gluing of compatible open-cover families.
- `ModelWithCorners.interiorOpens`, `ModelWithCorners.dense_interior_euclideanHalfSpace`,
  `Diffeomorph.restrictInterior`, `Diffeomorph.restrictInteriorHom`,
  `Diffeomorph.restrictInterior_injective_of_dense`,
  `Diffeomorph.restrictInteriorHom_injective_of_dense`,
  `Diffeomorph.restrictInteriorHom_injective`,
  `Diffeomorph.restrictInteriorHom_injective_euclideanHalfSpace`:
  intrinsic interior open submanifold, density of the interior, and injective interior restriction.
- `ContMDiffRing.instNormedAlgebraContMDiffRing`, `Diffeomorph.compRightAlgEquiv_refl`,
  `Diffeomorph.compRightAlgEquiv_trans`, `Diffeomorph.compRightAlgEquiv_symm`,
  `Diffeomorph.koopmanAlgEquiv`, `Diffeomorph.koopmanAlgAutHom`,
  `Diffeomorph.koopmanAlgAutHom_injective`:
  `C^n` ring structure on normed algebras, pullback functoriality, covariant Koopman pushforward
  representation, and smooth faithfulness.
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

/-! ### 1. Regularity Lowering of Diffeomorphisms -/

namespace Diffeomorph

section RegularityLowering

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' H'' : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {k m n : ℕ∞ω}

/-- Lower the differentiability order of `f : M ≃ₘ^n⟮I, J⟯ N` to `C^m` for `m ≤ n`. -/
def ofLe (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) : M ≃ₘ^m⟮I, J⟯ N :=
  ⟨f.toEquiv, f.contMDiff_toFun.of_le hmn, f.contMDiff_invFun.of_le hmn⟩

/-- Explicit constructor unfolding of `Diffeomorph.ofLe`. -/
theorem ofLe_def (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) :
    f.ofLe hmn = ⟨f.toEquiv, f.contMDiff_toFun.of_le hmn, f.contMDiff_invFun.of_le hmn⟩ := rfl

/-- Evaluating `f.ofLe hmn` agrees pointwise with `f`. -/
@[simp, grind =] theorem ofLe_apply (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) (x : M) :
    f.ofLe hmn x = f x := rfl

/-- Regularity lowering preserves the underlying function `⇑f`. -/
@[simp] theorem coe_ofLe (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) : ⇑(f.ofLe hmn) = ⇑f := rfl

/-- Regularity lowering commutes with diffeomorphism inversion. -/
@[simp] theorem ofLe_symm (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) :
    (f.ofLe hmn).symm = f.symm.ofLe hmn := rfl

/-- Lowering the regularity of `Diffeomorph.refl I M n` yields `Diffeomorph.refl I M m`. -/
@[simp] theorem ofLe_refl (hmn : m ≤ n) :
    (Diffeomorph.refl I M n).ofLe hmn = Diffeomorph.refl I M m := rfl

/-- Regularity lowering distributes over `Diffeomorph.trans`. -/
theorem ofLe_trans (f : M ≃ₘ^n⟮I, J⟯ N) (g : N ≃ₘ^n⟮J, K⟯ P) (hmn : m ≤ n) :
    (f.trans g).ofLe hmn = (f.ofLe hmn).trans (g.ofLe hmn) := rfl

/-- Iterated regularity lowering along `k ≤ m ≤ n` composes to `f.ofLe (hkm.trans hmn)`. -/
theorem ofLe_ofLe (f : M ≃ₘ^n⟮I, J⟯ N) (hkm : k ≤ m) (hmn : m ≤ n) :
    (f.ofLe hmn).ofLe hkm = f.ofLe (hkm.trans hmn) := rfl

/-- Lowering regularity along `le_rfl` leaves `f` unchanged. -/
@[simp] theorem ofLe_rfl (f : M ≃ₘ^n⟮I, J⟯ N) : f.ofLe le_rfl = f := rfl

/-- Regularity lowering preserves the underlying homeomorphism. -/
@[simp] theorem toHomeomorph_ofLe (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) :
    (f.ofLe hmn).toHomeomorph = f.toHomeomorph := rfl

/-- Regularity lowering preserves the underlying equivalence. -/
@[simp] theorem toEquiv_ofLe (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) :
    (f.ofLe hmn).toEquiv = f.toEquiv := rfl

/-- Regularity lowering `f ↦ f.ofLe hmn` is injective. -/
theorem ofLe_injective (hmn : m ≤ n) : Injective (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.ofLe hmn) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Forgetful group homomorphism `(M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₘ^m⟮I, I⟯ M)` lowering regularity along
`m ≤ n`. -/
def ofLeHom (hmn : m ≤ n) : (M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₘ^m⟮I, I⟯ M) where
  toFun f := f.ofLe hmn
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Explicit constructor unfolding of `Diffeomorph.ofLeHom`. -/
theorem ofLeHom_def (hmn : m ≤ n) :
    (ofLeHom hmn : (M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₘ^m⟮I, I⟯ M)) =
      { toFun := fun f ↦ f.ofLe hmn, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } := rfl

/-- Evaluating `Diffeomorph.ofLeHom hmn` at `f` yields `f.ofLe hmn`. -/
@[simp, grind =] theorem ofLeHom_apply (hmn : m ≤ n) (f : M ≃ₘ^n⟮I, I⟯ M) :
    ofLeHom hmn f = f.ofLe hmn := rfl

/-- The regularity-lowering group homomorphism `ofLeHom hmn` is injective. -/
theorem ofLeHom_injective (hmn : m ≤ n) :
    Injective (ofLeHom hmn : (M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₘ^m⟮I, I⟯ M)) := ofLe_injective hmn

/-- Regularity lowering commutes with `toHomeomorphHom`. -/
@[simp] theorem toHomeomorphHom_comp_ofLeHom (hmn : m ≤ n) :
    (toHomeomorphHom (I := I) (M := M) (n := m)).comp (ofLeHom hmn) =
      toHomeomorphHom (I := I) (M := M) (n := n) := by ext f x; simp

/-- Regularity lowering commutes with `toPerm`. -/
@[simp] theorem toPerm_comp_ofLeHom (hmn : m ≤ n) :
    (toPerm (I := I) (M := M) (n := m)).comp (ofLeHom hmn) =
      toPerm (I := I) (M := M) (n := n) := by ext f x; simp

/-- Functorial composition law `(ofLeHom hkm).comp (ofLeHom hmn) = ofLeHom (hkm.trans hmn)`. -/
@[simp] theorem ofLeHom_comp_ofLeHom (hkm : k ≤ m) (hmn : m ≤ n) :
    (ofLeHom (I := I) (M := M) hkm).comp (ofLeHom hmn) = ofLeHom (hkm.trans hmn) := rfl

/-- At `n ≤ n`, `ofLeHom le_rfl` is the identity group homomorphism on `M ≃ₘ^n⟮I, I⟯ M`. -/
@[simp] theorem ofLeHom_rfl :
    ofLeHom (I := I) (M := M) (le_rfl : n ≤ n) = MonoidHom.id (M ≃ₘ^n⟮I, I⟯ M) := rfl

end RegularityLowering

/-! ### 2. Open-Submanifold Restriction and Compatible Open-Cover Gluing -/

section OpenRestrictionAndGluing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' H'' : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω}

/-- Restrict `f : M ≃ₘ^n⟮I, J⟯ N` carrying `U : Opens M` onto `V : Opens N` (`f '' U = V`) to a
`C^n` diffeomorphism `U ≃ₘ^n⟮I, J⟯ V`. -/
def restrictOpens (f : M ≃ₘ^n⟮I, J⟯ N) (U : Opens M) (V : Opens N)
    (hUV : f '' (U : Set M) = (V : Set N)) : U ≃ₘ^n⟮I, J⟯ V where
  toFun x := ⟨f x.val,
    by change f x.val ∈ (V : Set N); rw [← hUV]; exact mem_image_of_mem f x.property⟩
  invFun y := ⟨f.symm y.val, by
    rcases (hUV.symm ▸ y.property : y.val ∈ f '' (U : Set M)) with ⟨x, hx, hfx⟩
    exact hfx ▸ (f.symm_apply_apply x).symm ▸ hx⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  contMDiff_toFun := by
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff V _).mp (f.contMDiff.comp contMDiff_subtypeVal)
  contMDiff_invFun := by
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp
      (f.symm.contMDiff.comp contMDiff_subtypeVal)

/-- Explicit evaluation characterization of `Diffeomorph.restrictOpens`. -/
theorem restrictOpens_def (f : M ≃ₘ^n⟮I, J⟯ N) (U : Opens M) (V : Opens N)
    (hUV : f '' (U : Set M) = (V : Set N)) (x : U) :
    f.restrictOpens U V hUV x =
      ⟨f x.val, by change f x.val ∈ (V : Set N); rw [← hUV]; exact mem_image_of_mem f x.property⟩ :=
        rfl

/-- Evaluating `f.restrictOpens U V hUV` at `x : U` agrees with `f x` in `N`. -/
@[simp, grind =] theorem coe_restrictOpens_apply (f : M ≃ₘ^n⟮I, J⟯ N) (U : Opens M) (V : Opens N)
    (hUV : f '' (U : Set M) = (V : Set N)) (x : U) : (f.restrictOpens U V hUV x : N) = f x := rfl

/-- Evaluating `(f.restrictOpens U V hUV).symm` at `y : V` agrees with `f.symm y` in `M`. -/
@[simp] theorem coe_restrictOpens_symm_apply (f : M ≃ₘ^n⟮I, J⟯ N) (U : Opens M) (V : Opens N)
    (hUV : f '' (U : Set M) = (V : Set N)) (y : V) :
    ((f.restrictOpens U V hUV).symm y : M) = f.symm y := rfl

/-- Symmetry of open-submanifold restriction along `f.symm '' V = U`. -/
theorem restrictOpens_symm (f : M ≃ₘ^n⟮I, J⟯ N) (U : Opens M) (V : Opens N)
    (hUV : f '' (U : Set M) = (V : Set N)) :
    (f.restrictOpens U V hUV).symm =
      f.symm.restrictOpens V U (by rw [← hUV, f.symm_image_image]) := by ext y; rfl

/-- Restricting `Diffeomorph.refl` to `U : Opens M` gives `Diffeomorph.refl` on `U`. -/
@[simp] theorem restrictOpens_refl (U : Opens M) :
    (Diffeomorph.refl I M n).restrictOpens U U (by simp) = Diffeomorph.refl I U n := by ext x; rfl

/-- Functoriality of open-submanifold restriction under `Diffeomorph.trans`. -/
theorem restrictOpens_trans (f : M ≃ₘ^n⟮I, J⟯ N) (g : N ≃ₘ^n⟮J, K⟯ P)
    (U : Opens M) (V : Opens N) (W : Opens P)
    (hUV : f '' (U : Set M) = (V : Set N)) (hVW : g '' (V : Set N) = (W : Set P)) :
    (f.trans g).restrictOpens U W (by rw [coe_trans, image_comp, hUV, hVW]) =
      (f.restrictOpens U V hUV).trans (g.restrictOpens V W hVW) := by ext x; rfl

/-- Compatibility predicate for a family `e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i` of `C^n` diffeomorphisms
over open covers `U : ι → Opens M` of `M` and `V : ι → Opens N` of `N`, agreeing on all source
overlaps `U i ∩ U j` and target overlaps `V i ∩ V j`. -/
def IsCompatibleOpenCoverFamily {ι : Type*} (U : ι → Opens M) (V : ι → Opens N)
    (e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i) : Prop :=
  (⋃ i, (U i : Set M)) = univ ∧ (⋃ i, (V i : Set N)) = univ ∧
    (∀ i j {x : M} (hxi : x ∈ U i) (hxj : x ∈ U j), (e i ⟨x, hxi⟩ : N) = (e j ⟨x, hxj⟩ : N)) ∧
    (∀ i j {y : N} (hyi : y ∈ V i) (hyj : y ∈ V j),
      ((e i).symm ⟨y, hyi⟩ : M) = ((e j).symm ⟨y, hyj⟩ : M))

/-- Explicit conjunction unfolding of `Diffeomorph.IsCompatibleOpenCoverFamily`. -/
theorem isCompatibleOpenCoverFamily_def {ι : Type*} (U : ι → Opens M) (V : ι → Opens N)
    (e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i) :
    IsCompatibleOpenCoverFamily U V e =
      ((⋃ i, (U i : Set M)) = univ ∧ (⋃ i, (V i : Set N)) = univ ∧
        (∀ i j {x : M} (hxi : x ∈ U i) (hxj : x ∈ U j), (e i ⟨x, hxi⟩ : N) = (e j ⟨x, hxj⟩ : N)) ∧
        (∀ i j {y : N} (hyi : y ∈ V i) (hyj : y ∈ V j),
          ((e i).symm ⟨y, hyi⟩ : M) = ((e j).symm ⟨y, hyj⟩ : M))) := rfl

/-- Characterization of `Diffeomorph.IsCompatibleOpenCoverFamily` by cover and overlap axioms. -/
@[grind =]
theorem isCompatibleOpenCoverFamily_iff {ι : Type*} {U : ι → Opens M} {V : ι → Opens N}
    {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} :
    IsCompatibleOpenCoverFamily U V e ↔
      (⋃ i, (U i : Set M)) = univ ∧ (⋃ i, (V i : Set N)) = univ ∧
        (∀ i j {x : M} (hxi : x ∈ U i) (hxj : x ∈ U j), (e i ⟨x, hxi⟩ : N) = (e j ⟨x, hxj⟩ : N)) ∧
        (∀ i j {y : N} (hyi : y ∈ V i) (hyj : y ∈ V j),
          ((e i).symm ⟨y, hyi⟩ : M) = ((e j).symm ⟨y, hyj⟩ : M)) := Iff.rfl

namespace IsCompatibleOpenCoverFamily

variable {ι : Type*} {U : ι → Opens M} {V : ι → Opens N} {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i}

/-- Source open sets `U i` of a compatible open-cover family cover `M`. -/
theorem iUnion_source (h : IsCompatibleOpenCoverFamily U V e) : (⋃ i, (U i : Set M)) = univ := h.1

/-- Target open sets `V i` of a compatible open-cover family cover `N`. -/
theorem iUnion_target (h : IsCompatibleOpenCoverFamily U V e) : (⋃ i, (V i : Set N)) = univ := h.2.1

/-- Forward maps of a compatible open-cover family agree on source overlaps. -/
theorem apply_eq (h : IsCompatibleOpenCoverFamily U V e) (i j : ι) {x : M}
    (hxi : x ∈ U i) (hxj : x ∈ U j) : (e i ⟨x, hxi⟩ : N) = (e j ⟨x, hxj⟩ : N) := h.2.2.1 i j hxi hxj

/-- Inverse maps of a compatible open-cover family agree on target overlaps. -/
theorem symm_apply_eq (h : IsCompatibleOpenCoverFamily U V e) (i j : ι) {y : N}
    (hyi : y ∈ V i) (hyj : y ∈ V j) : ((e i).symm ⟨y, hyi⟩ : M) = ((e j).symm ⟨y, hyj⟩ : M) :=
  h.2.2.2 i j hyi hyj

/-- Symmetry of open-cover compatibility under piece-by-piece inversion. -/
theorem symm (h : IsCompatibleOpenCoverFamily U V e) :
    IsCompatibleOpenCoverFamily V U (fun i ↦ (e i).symm) :=
  ⟨h.iUnion_target, h.iUnion_source, h.symm_apply_eq, fun i j {_} hxi hxj ↦ h.apply_eq i j hxi hxj⟩

end IsCompatibleOpenCoverFamily

private theorem contMDiff_of_eq_on_open_cover {ι : Type*} (W : ι → Opens M)
    (hW : ∀ x : M, ∃ i, x ∈ W i) {f : M → N}
    (hf : ∀ i, ContMDiff I J n (f ∘ (Subtype.val : W i → M))) : ContMDiff I J n f := fun x ↦ by
  obtain ⟨i, hxi⟩ := hW x
  exact contMDiffAt_subtype_iff.mp ((hf i).contMDiffAt (x := ⟨x, hxi⟩))

/-- Global `C^n` diffeomorphism `M ≃ₘ^n⟮I, J⟯ N` glued from a compatible open-cover family `e`. -/
noncomputable def glueOpenDiffeomorph {ι : Type*} {U : ι → Opens M} {V : ι → Opens N}
    {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} (h : IsCompatibleOpenCoverFamily U V e) : M ≃ₘ^n⟮I, J⟯ N :=
  let hexU : ∀ x : M, ∃ i, x ∈ U i := fun x ↦ mem_iUnion.mp (h.iUnion_source.symm ▸ mem_univ x)
  let hexV : ∀ y : N, ∃ i, y ∈ V i := fun y ↦ mem_iUnion.mp (h.iUnion_target.symm ▸ mem_univ y)
  let fwd : M → N := fun x ↦ e (hexU x).choose ⟨x, (hexU x).choose_spec⟩
  let bwd : N → M := fun y ↦ (e (hexV y).choose).symm ⟨y, (hexV y).choose_spec⟩
  have hfwd : ∀ i (x : U i), fwd x = e i x := fun i x ↦
    h.apply_eq (hexU x).choose i (hexU x).choose_spec x.property
  have hbwd : ∀ i (y : V i), bwd y = (e i).symm y := fun i y ↦
    h.symm_apply_eq (hexV y).choose i (hexV y).choose_spec y.property
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      obtain ⟨i, hxi⟩ := hexU x
      exact (congrArg bwd (hfwd i ⟨x, hxi⟩)).trans
        ((hbwd i (e i ⟨x, hxi⟩)).trans (congrArg Subtype.val ((e i).symm_apply_apply ⟨x, hxi⟩)))
    right_inv := fun y ↦ by
      obtain ⟨i, hyi⟩ := hexV y
      exact (congrArg fwd (hbwd i ⟨y, hyi⟩)).trans ((hfwd i ((e i).symm ⟨y, hyi⟩)).trans
        (congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hyi⟩)))
    contMDiff_toFun := by
      refine contMDiff_of_eq_on_open_cover U hexU fun i ↦ ?_
      change ContMDiff I J n (fwd ∘ (Subtype.val : U i → M))
      rw [show fwd ∘ (Subtype.val : U i → M) = Subtype.val ∘ e i from funext (hfwd i)]
      exact contMDiff_subtypeVal.comp (e i).contMDiff
    contMDiff_invFun := by
      refine contMDiff_of_eq_on_open_cover V hexV fun i ↦ ?_
      change ContMDiff J I n (bwd ∘ (Subtype.val : V i → N))
      rw [show bwd ∘ (Subtype.val : V i → N) = Subtype.val ∘ (e i).symm from funext (hbwd i)]
      exact contMDiff_subtypeVal.comp (e i).symm.contMDiff }

/-- Explicit evaluation characterization of `Diffeomorph.glueOpenDiffeomorph`. -/
theorem glueOpenDiffeomorph_def {ι : Type*} {U : ι → Opens M} {V : ι → Opens N}
    {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} (h : IsCompatibleOpenCoverFamily U V e) (x : M) :
    glueOpenDiffeomorph h x = e (mem_iUnion.mp (h.iUnion_source.symm ▸ mem_univ x)).choose
      ⟨x, (mem_iUnion.mp (h.iUnion_source.symm ▸ mem_univ x)).choose_spec⟩ := rfl

/-- Evaluating `glueOpenDiffeomorph h` on any `x ∈ U i` agrees with `e i ⟨x, hx⟩`. -/
theorem glueOpenDiffeomorph_apply_mem {ι : Type*} {U : ι → Opens M} {V : ι → Opens N}
    {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} (h : IsCompatibleOpenCoverFamily U V e) (i : ι) {x : M}
    (hx : x ∈ U i) : glueOpenDiffeomorph h x = e i ⟨x, hx⟩ := h.apply_eq _ i _ hx

/-- Evaluating `glueOpenDiffeomorph h` at `x : U i` agrees with `e i x`. -/
@[simp, grind =] theorem glueOpenDiffeomorph_apply_coe {ι : Type*} {U : ι → Opens M}
    {V : ι → Opens N} {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} (h : IsCompatibleOpenCoverFamily U V e)
    (i : ι) (x : U i) : glueOpenDiffeomorph h x = e i x :=
      glueOpenDiffeomorph_apply_mem h i x.property

/-- Evaluating `(glueOpenDiffeomorph h).symm` on any `y ∈ V i` agrees with `(e i).symm ⟨y, hy⟩`. -/
theorem glueOpenDiffeomorph_symm_apply_mem {ι : Type*} {U : ι → Opens M} {V : ι → Opens N}
    {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} (h : IsCompatibleOpenCoverFamily U V e) (i : ι) {y : N}
    (hy : y ∈ V i) : (glueOpenDiffeomorph h).symm y = (e i).symm ⟨y, hy⟩ := h.symm_apply_eq _ i _ hy

/-- Evaluating `(glueOpenDiffeomorph h).symm` at `y : V i` agrees with `(e i).symm y`. -/
@[simp, grind =] theorem glueOpenDiffeomorph_symm_apply_coe {ι : Type*} {U : ι → Opens M}
    {V : ι → Opens N} {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} (h : IsCompatibleOpenCoverFamily U V e)
    (i : ι) (y : V i) : (glueOpenDiffeomorph h).symm y = (e i).symm y :=
  glueOpenDiffeomorph_symm_apply_mem h i y.property

/-- **Unique open-cover gluing of diffeomorphisms**: for every compatible open-cover family `e`,
there exists a unique global `f : M ≃ₘ^n⟮I, J⟯ N` agreeing with `e i` on each piece `U i`. -/
theorem IsCompatibleOpenCoverFamily.existsUnique_diffeomorph {ι : Type*} {U : ι → Opens M}
    {V : ι → Opens N} {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} (h : IsCompatibleOpenCoverFamily U V e) :
    ∃! f : M ≃ₘ^n⟮I, J⟯ N, ∀ i (x : U i), f x = e i x := by
  refine ⟨glueOpenDiffeomorph h, glueOpenDiffeomorph_apply_coe h, fun f hf ↦ ext fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (h.iUnion_source.symm ▸ mem_univ x)
  exact (hf i ⟨x, hxi⟩).trans (glueOpenDiffeomorph_apply_mem h i hxi).symm

/-- Uniqueness characterization: `f = glueOpenDiffeomorph h` iff `f` agrees with every `e i`. -/
theorem eq_glueOpenDiffeomorph_iff {ι : Type*} {U : ι → Opens M} {V : ι → Opens N}
    {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} (h : IsCompatibleOpenCoverFamily U V e) {f : M ≃ₘ^n⟮I, J⟯ N} :
    f = glueOpenDiffeomorph h ↔ ∀ i (x : U i), f x = e i x :=
  ⟨by rintro rfl; exact glueOpenDiffeomorph_apply_coe h,
    fun hf ↦ h.existsUnique_diffeomorph.unique hf (glueOpenDiffeomorph_apply_coe h)⟩

/-- The inverse of `glueOpenDiffeomorph h` is `glueOpenDiffeomorph h.symm`. -/
theorem glueOpenDiffeomorph_symm {ι : Type*} {U : ι → Opens M} {V : ι → Opens N}
    {e : ∀ i, U i ≃ₘ^n⟮I, J⟯ V i} (h : IsCompatibleOpenCoverFamily U V e) :
    (glueOpenDiffeomorph h).symm = glueOpenDiffeomorph h.symm :=
  (eq_glueOpenDiffeomorph_iff h.symm).mpr (glueOpenDiffeomorph_symm_apply_coe h)

end OpenRestrictionAndGluing

end Diffeomorph

/-! ### 3. Intrinsic Manifold Interior as an Open Submanifold and Interior Restriction -/

namespace ModelWithCorners

section InteriorOpens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]

/-- The intrinsic interior `I.interior M` of a `C^n` (`n ≠ 0`) manifold with corners `M`, bundled
as an element of `TopologicalSpace.Opens M` via `ModelWithCorners.isOpen_interior`. -/
def interiorOpens (hn : n ≠ 0) : Opens M := ⟨I.interior M, I.isOpen_interior hn⟩

/-- Explicit constructor unfolding of `ModelWithCorners.interiorOpens`. -/
theorem interiorOpens_def (hn : n ≠ 0) :
    I.interiorOpens M hn = ⟨I.interior M, I.isOpen_interior hn⟩ := rfl

/-- The underlying set of `I.interiorOpens M hn` is `I.interior M`. -/
@[simp] theorem coe_interiorOpens (hn : n ≠ 0) : (I.interiorOpens M hn : Set M) = I.interior M :=
  rfl

/-- Membership in `I.interiorOpens M hn` is membership in `I.interior M`. -/
@[simp, grind =] theorem mem_interiorOpens_iff {hn : n ≠ 0} {x : M} :
    x ∈ I.interiorOpens M hn ↔ x ∈ I.interior M := Iff.rfl

end InteriorOpens

/-- Specialization of `ModelWithCorners.dense_interior` to manifolds with boundary over
`𝓡∂ (d + 1)`. -/
theorem dense_interior_euclideanHalfSpace (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] {n : ℕ∞ω} [IsManifold (𝓡∂ (d + 1)) n M]
    (hn : n ≠ 0) : Dense ((𝓡∂ (d + 1)).interior M) := ModelWithCorners.dense_interior hn

end ModelWithCorners

namespace Diffeomorph

section InteriorRestriction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' H'' : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω}

/-- Intrinsic interior restriction `I.interiorOpens M hn ≃ₘ^n⟮I, J⟯ J.interiorOpens N hn` of a `C^n`
(`n ≠ 0`) diffeomorphism `f : M ≃ₘ^n⟮I, J⟯ N`. -/
def restrictInterior [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0) (f : M ≃ₘ^n⟮I, J⟯ N) :
    (I.interiorOpens M hn) ≃ₘ^n⟮I, J⟯ (J.interiorOpens N hn) :=
  f.restrictOpens (I.interiorOpens M hn) (J.interiorOpens N hn) (f.image_interior hn)

/-- Explicit unfolding of `Diffeomorph.restrictInterior` in terms of `Diffeomorph.restrictOpens`. -/
theorem restrictInterior_def [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    (f : M ≃ₘ^n⟮I, J⟯ N) :
    f.restrictInterior hn =
      f.restrictOpens (I.interiorOpens M hn) (J.interiorOpens N hn) (f.image_interior hn) := rfl

/-- Evaluating `f.restrictInterior hn` at an interior point `x` agrees with `f x` in `N`. -/
@[simp, grind =] theorem coe_restrictInterior_apply [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) (f : M ≃ₘ^n⟮I, J⟯ N) (x : I.interiorOpens M hn) :
    (f.restrictInterior hn x : N) = f x := rfl

/-- Evaluating `(f.restrictInterior hn).symm` at an interior point `y` agrees with `f.symm y` in
`M`. -/
@[simp] theorem coe_restrictInterior_symm_apply [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    (f : M ≃ₘ^n⟮I, J⟯ N) (y : J.interiorOpens N hn) :
    ((f.restrictInterior hn).symm y : M) = f.symm y := rfl

/-- Restricting `Diffeomorph.refl` to the intrinsic interior gives `Diffeomorph.refl`. -/
@[simp] theorem restrictInterior_refl [IsManifold I n M] (hn : n ≠ 0) :
    (Diffeomorph.refl I M n).restrictInterior hn =
      Diffeomorph.refl I (I.interiorOpens M hn) n := by ext x; rfl

/-- Functoriality of intrinsic interior restriction under `Diffeomorph.trans`. -/
theorem restrictInterior_trans [IsManifold I n M] [IsManifold J n N] [IsManifold K n P]
    (hn : n ≠ 0) (f : M ≃ₘ^n⟮I, J⟯ N) (g : N ≃ₘ^n⟮J, K⟯ P) :
    (f.trans g).restrictInterior hn = (f.restrictInterior hn).trans (g.restrictInterior hn) := by
  ext x; rfl

/-- Intrinsic interior restriction commutes with diffeomorphism inversion. -/
@[simp] theorem restrictInterior_symm [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    (f : M ≃ₘ^n⟮I, J⟯ N) : (f.restrictInterior hn).symm = f.symm.restrictInterior hn := by
  ext y; rfl

/-- Group homomorphism restricting `C^n` (`n ≠ 0`) self-diffeomorphisms of `M` to
`I.interiorOpens M hn`. -/
def restrictInteriorHom [IsManifold I n M] (hn : n ≠ 0) :
    (M ≃ₘ^n⟮I, I⟯ M) →* ((I.interiorOpens M hn) ≃ₘ^n⟮I, I⟯ (I.interiorOpens M hn)) where
  toFun f := f.restrictInterior hn
  map_one' := restrictInterior_refl hn
  map_mul' f g := restrictInterior_trans hn g f

/-- Explicit constructor unfolding of `Diffeomorph.restrictInteriorHom`. -/
theorem restrictInteriorHom_def [IsManifold I n M] (hn : n ≠ 0) :
    (restrictInteriorHom hn :
      (M ≃ₘ^n⟮I, I⟯ M) →* ((I.interiorOpens M hn) ≃ₘ^n⟮I, I⟯ (I.interiorOpens M hn))) =
      { toFun := fun f ↦ f.restrictInterior hn, map_one' := restrictInterior_refl hn,
        map_mul' := fun f g ↦ restrictInterior_trans hn g f } := rfl

/-- Evaluating `Diffeomorph.restrictInteriorHom hn` at `f` yields `f.restrictInterior hn`. -/
@[simp, grind =] theorem restrictInteriorHom_apply [IsManifold I n M] (hn : n ≠ 0)
    (f : M ≃ₘ^n⟮I, I⟯ M) : restrictInteriorHom hn f = f.restrictInterior hn := rfl

/-- If `N` is Hausdorff and `I.interior M` is dense in `M`, then `restrictInterior hn` is
injective. -/
theorem restrictInterior_injective_of_dense [IsManifold I n M] [IsManifold J n N] [T2Space N]
    (hn : n ≠ 0) (hdense : Dense (I.interior M)) :
    Injective (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.restrictInterior hn) := fun f g hfg ↦ by
  have hsub : I.interior M ⊆ {x : M | f x = g x} := fun x hx ↦
    congrArg Subtype.val (DFunLike.congr_fun hfg (⟨x, hx⟩ : I.interiorOpens M hn))
  exact ext fun x ↦
    ((isClosed_eq f.continuous g.continuous).closure_subset_iff.mpr hsub) (hdense x)

/-- Equality criterion via interior restriction when `N` is Hausdorff and `I.interior M` is
dense. -/
theorem restrictInterior_eq_iff_of_dense [IsManifold I n M] [IsManifold J n N] [T2Space N]
    (hn : n ≠ 0) (hdense : Dense (I.interior M)) {f g : M ≃ₘ^n⟮I, J⟯ N} :
    f.restrictInterior hn = g.restrictInterior hn ↔ f = g :=
  (restrictInterior_injective_of_dense hn hdense).eq_iff

/-- On a Hausdorff `C^n` (`n ≠ 0`) manifold `M` with dense interior, `restrictInteriorHom hn` is
injective. -/
theorem restrictInteriorHom_injective_of_dense [IsManifold I n M] [T2Space M]
    (hn : n ≠ 0) (hdense : Dense (I.interior M)) :
    Injective (restrictInteriorHom (I := I) (M := M) hn) :=
  restrictInterior_injective_of_dense hn hdense

/-- On any Hausdorff `C^n` (`n ≠ 0`) manifold with corners `M`, `restrictInteriorHom hn` is
injective. -/
theorem restrictInteriorHom_injective [IsManifold I n M] [T2Space M] (hn : n ≠ 0) :
    Injective (restrictInteriorHom (I := I) (M := M) hn) :=
  restrictInteriorHom_injective_of_dense hn (ModelWithCorners.dense_interior hn)

end InteriorRestriction

section InteriorRestrictionHalfSpace

/-- Specialization to Hausdorff `C^n` (`n ≠ 0`) manifolds with boundary modelled on
`𝓡∂ (d + 1)`. -/
theorem restrictInteriorHom_injective_euclideanHalfSpace (d : ℕ) (M : Type*)
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M] {n : ℕ∞ω}
    [IsManifold (𝓡∂ (d + 1)) n M] (hn : n ≠ 0) :
    Injective (restrictInteriorHom (I := 𝓡∂ (d + 1)) (M := M) hn) :=
  restrictInteriorHom_injective_of_dense hn
    (ModelWithCorners.dense_interior_euclideanHalfSpace d M hn)

end InteriorRestrictionHalfSpace


end Diffeomorph

/-! ### 4. Contravariant and Covariant Koopman Algebra Representations -/

namespace ContMDiffRing

/-- Any normed `𝕜`-algebra `A` is a `C^n` ring over `𝓘(𝕜, A)` at every regularity order `n`. -/
instance (priority := 100) instNormedAlgebraContMDiffRing
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
    {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] :
    ContMDiffRing 𝓘(𝕜, A) n A :=
  { instNormedSpaceLieAddGroup with
    contMDiff_mul := by
      rw [contMDiff_iff]
      refine ⟨continuous_mul, fun _ _ ↦ ?_⟩
      simp only [mfld_simps]
      rw [contDiffOn_univ]
      exact contDiff_mul }

end ContMDiffRing

namespace Diffeomorph

section KoopmanAlgebra

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' H'' : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω} (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A]

/-- Contravariant precomposition along `Diffeomorph.refl` is `AlgEquiv.refl`. -/
@[simp] theorem compRightAlgEquiv_refl :
    compRightAlgEquiv 𝕜 A (Diffeomorph.refl I M n) = AlgEquiv.refl := by ext φ x; simp

/-- Contravariant functoriality of `compRightAlgEquiv` under `Diffeomorph.trans`. -/
theorem compRightAlgEquiv_trans (f : M ≃ₘ^n⟮I, J⟯ N) (g : N ≃ₘ^n⟮J, K⟯ P) :
    compRightAlgEquiv 𝕜 A (f.trans g) =
      (compRightAlgEquiv 𝕜 A g).trans (compRightAlgEquiv 𝕜 A f) := by ext φ x; simp

/-- The inverse of `compRightAlgEquiv 𝕜 A f` is `compRightAlgEquiv 𝕜 A f.symm`. -/
@[simp] theorem compRightAlgEquiv_symm (f : M ≃ₘ^n⟮I, J⟯ N) :
    (compRightAlgEquiv 𝕜 A f).symm = compRightAlgEquiv 𝕜 A f.symm := by ext φ y; simp

/-- Covariant **Koopman pushforward `𝕜`-algebra isomorphism** sending `φ ↦ φ ∘ f.symm`. -/
def koopmanAlgEquiv (f : M ≃ₘ^n⟮I, J⟯ N) :
    C^n⟮I, M; 𝓘(𝕜, A), A⟯ ≃ₐ[𝕜] C^n⟮J, N; 𝓘(𝕜, A), A⟯ :=
  compRightAlgEquiv 𝕜 A f.symm

/-- Explicit unfolding of `Diffeomorph.koopmanAlgEquiv`. -/
theorem koopmanAlgEquiv_def (f : M ≃ₘ^n⟮I, J⟯ N) :
    koopmanAlgEquiv 𝕜 A f = compRightAlgEquiv 𝕜 A f.symm := rfl

/-- Evaluating `Diffeomorph.koopmanAlgEquiv 𝕜 A f φ` at `y` gives `φ (f.symm y)`. -/
@[simp, grind =] theorem koopmanAlgEquiv_apply (f : M ≃ₘ^n⟮I, J⟯ N)
    (φ : C^n⟮I, M; 𝓘(𝕜, A), A⟯) (y : N) : koopmanAlgEquiv 𝕜 A f φ y = φ (f.symm y) := by
  rw [koopmanAlgEquiv_def, compRightAlgEquiv_apply]

/-- The inverse of `Diffeomorph.koopmanAlgEquiv 𝕜 A f` is
`Diffeomorph.koopmanAlgEquiv 𝕜 A f.symm`. -/
@[simp] theorem koopmanAlgEquiv_symm (f : M ≃ₘ^n⟮I, J⟯ N) :
    (koopmanAlgEquiv 𝕜 A f).symm = koopmanAlgEquiv 𝕜 A f.symm := by
  ext φ x; rw [koopmanAlgEquiv_def, compRightAlgEquiv_symm, koopmanAlgEquiv_def]

/-- The Koopman pushforward along `Diffeomorph.refl` is `AlgEquiv.refl`. -/
@[simp] theorem koopmanAlgEquiv_refl :
    koopmanAlgEquiv 𝕜 A (Diffeomorph.refl I M n) = AlgEquiv.refl := by ext φ x; simp

/-- Covariant functoriality of `koopmanAlgEquiv` under `Diffeomorph.trans`. -/
theorem koopmanAlgEquiv_trans (f : M ≃ₘ^n⟮I, J⟯ N) (g : N ≃ₘ^n⟮J, K⟯ P) :
    koopmanAlgEquiv 𝕜 A (f.trans g) =
      (koopmanAlgEquiv 𝕜 A f).trans (koopmanAlgEquiv 𝕜 A g) := by ext φ z; simp

/-- Left **Koopman algebra representation** `(M ≃ₘ^n⟮I, I⟯ M) →* Aut_{𝕜-Alg}(C^n(M, A))` sending
`f` to `φ ↦ φ ∘ f.symm`. -/
def koopmanAlgAutHom :
    (M ≃ₘ^n⟮I, I⟯ M) →* (C^n⟮I, M; 𝓘(𝕜, A), A⟯ ≃ₐ[𝕜] C^n⟮I, M; 𝓘(𝕜, A), A⟯) where
  toFun f := koopmanAlgEquiv 𝕜 A f
  map_one' := koopmanAlgEquiv_refl 𝕜 A
  map_mul' f g := by ext φ x; simp [mul_def]

/-- Explicit evaluation unfolding of `Diffeomorph.koopmanAlgAutHom`. -/
theorem koopmanAlgAutHom_def (f : M ≃ₘ^n⟮I, I⟯ M) :
    koopmanAlgAutHom 𝕜 A f = koopmanAlgEquiv 𝕜 A f := rfl

/-- Evaluating `Diffeomorph.koopmanAlgAutHom 𝕜 A f φ` at `x` gives `φ (f.symm x)`. -/
@[simp, grind =] theorem koopmanAlgAutHom_apply_apply (f : M ≃ₘ^n⟮I, I⟯ M)
    (φ : C^n⟮I, M; 𝓘(𝕜, A), A⟯) (x : M) : koopmanAlgAutHom 𝕜 A f φ x = φ (f.symm x) :=
  koopmanAlgEquiv_apply 𝕜 A f φ x

end KoopmanAlgebra

section KoopmanInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- On any Hausdorff smooth (`C^∞`) finite-dimensional real manifold `M` (possibly with boundary or
corners), smooth bump functions separate distinct points, so `koopmanAlgAutHom ℝ ℝ` is
injective. -/
theorem koopmanAlgAutHom_injective :
    Injective (koopmanAlgAutHom ℝ ℝ :
      (M ≃ₘ⟮I, I⟯ M) →* (C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ ≃ₐ[ℝ] C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)) := by
  intro f g hfg
  have hsymm : f.symm = g.symm := by
    ext x
    by_contra hne
    have hcompl : ({g.symm x}ᶜ : Set M) ∈ 𝓝 (f.symm x) := isOpen_compl_singleton.mem_nhds hne
    obtain ⟨χ, hχsub, -⟩ :=
      (SmoothBumpFunction.nhds_basis_support (I := I) hcompl).mem_iff.mp hcompl
    let φ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨χ, χ.contMDiff⟩
    have heval : koopmanAlgAutHom ℝ ℝ f φ x = koopmanAlgAutHom ℝ ℝ g φ x :=
      congrArg (fun α : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ ≃ₐ[ℝ] C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ ↦ α φ x) hfg
    rw [koopmanAlgAutHom_apply_apply, koopmanAlgAutHom_apply_apply] at heval
    have hfx : φ (f.symm x) = 1 := χ.eq_one
    have hgx : φ (g.symm x) = 0 := by
      by_contra hg0; exact hχsub (subset_tsupport χ hg0) rfl
    rw [hfx, hgx] at heval
    exact one_ne_zero heval
  ext y
  calc
    f y = f.symm.symm y := rfl
    _ = g.symm.symm y := by rw [hsymm]
    _ = g y := rfl

end KoopmanInjective

end Diffeomorph
