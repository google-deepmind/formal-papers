module

public import PaperLib.Combinatorics.Quiver.ResolvingMorphism

/-!
# Minimal Images for Right-Resolving Quiver Morphisms

This module develops minimal images for right-resolving quiver morphisms `φ : V ⥤q W` on
universe-polymorphic quivers (`V : Type u`, `W : Type u₁`), building on path lifting, forward
image sets `Prefunctor.imageSet`, the stability relation `Prefunctor.StabilityRel`, and
synchronizing resolvers `Prefunctor.IsSynchronizing`:

1. **Fiberwise path-lift map (`Prefunctor.liftFiber`)**: totalized vertex transport along a
   base path `w : Path x y` acting as `Prefunctor.liftEnd` on `φ.obj ⁻¹' {x}`, together with
   functoriality and `imageSet` image formulas.
2. **Minimal images (`Prefunctor.IsMinimalImage`)**: fiber inclusion, nonemptiness, positive
   cardinality on finite quivers, stability under forward images, injectivity and bijectivity
   of `liftFiber` / `liftEnd` on minimal images, and existence in every vertex fiber of a
   finite strongly connected quiver.
3. **Invariance of minimal-image cardinality and vertex covering**: constancy of `U.ncard`
   across all minimal images and existence of a minimal image containing any prescribed vertex.
4. **Stability from symmetric difference**: if two minimal images in the same fiber have
   symmetric difference `{J₁, J₂}`, then `Prefunctor.StabilityRel hφ J₁ J₂`.
5. **Synchronizing characterization and concrete checks**: a right resolver on a finite
   nonempty strongly connected quiver is synchronizing iff minimal images have cardinality `1`,
   verified on `Quiver.twoResetPrefunctor` (minimal images `{.zero}` and `{.one}`) and
   `Quiver.twoCyclePrefunctor` (unique minimal image `Set.univ` of cardinality `2`).

## Main declarations

* `Prefunctor.liftFiber`: forward path-lift map on the fiber `φ.obj ⁻¹' {x}`.
* `Prefunctor.IsMinimalImage`: predicate characterizing forward images of minimum cardinality.
* `Prefunctor.exists_isMinimalImage_of_finite`: existence of minimal images in every fiber.
* `Prefunctor.isMinimalImage_ncard_eq`, `Prefunctor.exists_isMinimalImage_mem`: equal
  cardinality of all minimal images and covering of every vertex by a minimal image.
* `Prefunctor.stabilityRel_of_symmDiff_isMinimalImage`: stability equivalence of vertices in
  a two-element symmetric difference of same-fiber minimal images.
* `Prefunctor.isSynchronizing_iff_isMinimalImage_ncard_eq_one`: characterization of
  synchronizing right resolvers via minimal images of cardinality `1`.
* `Quiver.isMinimalImage_twoResetPrefunctor_iff`, `Quiver.isMinimalImage_twoCyclePrefunctor_iff`:
  exact classification of minimal images on `twoResetPrefunctor` and `twoCyclePrefunctor`.

## References

* Theo Morrison, *A note on conjectures generalizing the road colouring theorem*,
  arXiv:2209.06304 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ v₁

namespace Prefunctor

open Quiver

section FiberLift

variable {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]

/-- Forward lift of `J : V` along `w : Path x y` when `φ.obj J = x`, and `J` otherwise. -/
noncomputable def liftFiber {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) (J : V) : V := by
  classical
  exact if hJ : φ.obj J = x then liftEnd hφ J (w.cast hJ.symm rfl) else J

lemma liftFiber_def {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y) (J : V) :
    liftFiber hφ w J = by
      classical
      exact if hJ : φ.obj J = x then liftEnd hφ J (w.cast hJ.symm rfl) else J := by rfl

@[simp, grind =] theorem liftFiber_of_obj {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) {J : V} (hJ : φ.obj J = x) :
    liftFiber hφ w J = liftEnd hφ J (w.cast hJ.symm rfl) := by
  classical
  rw [liftFiber_def]; simp [hJ]

/-- Outside the source fiber `φ.obj ⁻¹' {x}`, `liftFiber hφ w` acts as the identity. -/
theorem liftFiber_of_ne {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y) {J : V}
    (hJ : φ.obj J ≠ x) : liftFiber hφ w J = J := by
  classical
  rw [liftFiber_def]; simp [hJ]

@[simp] theorem liftFiber_nil {φ : V ⥤q W} (hφ : φ.IsRightResolver) (x : W) (J : V) :
    liftFiber hφ (Path.nil : Path x x) J = J := by
  by_cases hJ : φ.obj J = x
  · rw [liftFiber_of_obj hφ Path.nil hJ]
    have hx : φ.obj J = x := hJ; subst hx; simp
  · exact liftFiber_of_ne hφ Path.nil hJ

/-- Any vertex in `φ.obj ⁻¹' {x}` maps into `φ.obj ⁻¹' {y}` under `liftFiber hφ w`. -/
theorem obj_liftFiber_of_mem {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y)
    {J : V} (hJ : J ∈ φ.obj ⁻¹' {x}) : φ.obj (liftFiber hφ w J) = y := by
  rw [liftFiber_of_obj hφ w hJ, obj_liftEnd]

/-- Applying `liftFiber` along `v : Path y z` to `liftEnd hφ a u` yields `liftEnd hφ a (u.comp v)`.
-/
theorem liftFiber_liftEnd {φ : V ⥤q W} (hφ : φ.IsRightResolver) {a : V} {y z : W}
    (u : Path (φ.obj a) y) (v : Path y z) :
    liftFiber hφ v (liftEnd hφ a u) = liftEnd hφ a (u.comp v) := by
  rw [liftFiber_of_obj hφ v (obj_liftEnd hφ a u), ← liftEnd_comp]

/-- `liftFiber` respects path concatenation on the source fiber `φ.obj ⁻¹' {x}`. -/
theorem liftFiber_comp {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y z : W} (w₁ : Path x y)
    (w₂ : Path y z) {J : V} (hJ : φ.obj J = x) :
    liftFiber hφ (w₁.comp w₂) J = liftFiber hφ w₂ (liftFiber hφ w₁ J) := by
  rw [liftFiber_of_obj hφ (w₁.comp w₂) hJ, liftFiber_of_obj hφ w₁ hJ]
  have hcast : (w₁.comp w₂).cast hJ.symm rfl = (w₁.cast hJ.symm rfl).comp w₂ := by
    have hx : x = φ.obj J := hJ.symm; subst hx; rfl
  rw [hcast, ← liftFiber_liftEnd]

/-- `imageSet hφ w S` equals the set image of `S ∩ φ.obj ⁻¹' {x}` under `liftFiber hφ w`. -/
theorem imageSet_eq_liftFiber_image {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) (S : Set V) :
    imageSet hφ w S = liftFiber hφ w '' (S ∩ φ.obj ⁻¹' {x}) := by
  ext u
  simp only [mem_imageSet_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨v, hvS, hv, huv⟩ ↦ ⟨v, ⟨hvS, hv⟩, by rw [liftFiber_of_obj hφ w hv, huv]⟩,
    fun ⟨v, ⟨hvS, hv⟩, huv⟩ ↦ ⟨v, hvS, hv, by rw [← liftFiber_of_obj hφ w hv, huv]⟩⟩

/-- When `S ⊆ φ.obj ⁻¹' {x}`, `imageSet hφ w S` equals `liftFiber hφ w '' S`. -/
theorem imageSet_eq_liftFiber_image_of_subset {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) {S : Set V} (hS : S ⊆ φ.obj ⁻¹' {x}) :
    imageSet hφ w S = liftFiber hφ w '' S := by
  rw [imageSet_eq_liftFiber_image, Set.inter_eq_left.mpr hS]

end FiberLift

section MinimalImage

variable {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]

/-- A subset `U : Set V` is a *minimal image* for a right-resolving morphism `φ : V ⥤q W` if
`U = imageSet hφ u (φ.obj ⁻¹' {I})` for some vertices `I, y : W` and path `u : Path I y`, and
every further forward image `imageSet hφ v U` along a path `v : Path y z` preserves `U.ncard`.
-/
def IsMinimalImage {φ : V ⥤q W} (hφ : φ.IsRightResolver) (U : Set V) : Prop :=
  ∃ (I y : W) (u : Path I y),
    U = imageSet hφ u (φ.obj ⁻¹' {I}) ∧
      ∀ (z : W) (v : Path y z), (imageSet hφ v U).ncard = U.ncard

lemma isMinimalImage_def {φ : V ⥤q W} (hφ : φ.IsRightResolver) (U : Set V) :
    IsMinimalImage hφ U =
      ∃ (I y : W) (u : Path I y),
        U = imageSet hφ u (φ.obj ⁻¹' {I}) ∧
          ∀ (z : W) (v : Path y z), (imageSet hφ v U).ncard = U.ncard := by rfl

@[simp, grind =] theorem isMinimalImage_iff {φ : V ⥤q W} (hφ : φ.IsRightResolver) (U : Set V) :
    IsMinimalImage hφ U ↔
      ∃ (I y : W) (u : Path I y),
        U = imageSet hφ u (φ.obj ⁻¹' {I}) ∧
          ∀ (z : W) (v : Path y z), (imageSet hφ v U).ncard = U.ncard := Iff.rfl

/-- Every minimal image is nonempty. -/
theorem IsMinimalImage.nonempty {φ : V ⥤q W} {hφ : φ.IsRightResolver} {U : Set V}
    (hU : IsMinimalImage hφ U) : U.Nonempty := by
  obtain ⟨_, _, u, rfl, _⟩ := (isMinimalImage_iff hφ U).mp hU
  exact imageSet_preimage_nonempty hφ u

/-- Every minimal image is contained in a single vertex fiber `φ.obj ⁻¹' {y}`. -/
theorem IsMinimalImage.subset_fiber {φ : V ⥤q W} {hφ : φ.IsRightResolver} {U : Set V}
    (hU : IsMinimalImage hφ U) : ∃ y : W, U ⊆ φ.obj ⁻¹' {y} := by
  obtain ⟨_, y, u, rfl, _⟩ := (isMinimalImage_iff hφ U).mp hU
  exact ⟨y, imageSet_subset_fiber hφ u _⟩

/-- Two fibers containing the same nonempty set must have the same base vertex. -/
theorem eq_of_subset_fiber_nonempty {φ : V ⥤q W} {U : Set V} (hU : U.Nonempty) {y₁ y₂ : W}
    (h₁ : U ⊆ φ.obj ⁻¹' {y₁}) (h₂ : U ⊆ φ.obj ⁻¹' {y₂}) : y₁ = y₂ := by
  obtain ⟨v, hv⟩ := hU
  exact (Set.mem_singleton_iff.mp (h₁ hv)).symm.trans (Set.mem_singleton_iff.mp (h₂ hv))

/-- The base vertex `y` of a fiber containing a minimal image `U` is unique. -/
theorem IsMinimalImage.eq_of_subset_fiber {φ : V ⥤q W} {hφ : φ.IsRightResolver} {U : Set V}
    (hU : IsMinimalImage hφ U) {y₁ y₂ : W} (h₁ : U ⊆ φ.obj ⁻¹' {y₁})
    (h₂ : U ⊆ φ.obj ⁻¹' {y₂}) : y₁ = y₂ :=
  eq_of_subset_fiber_nonempty hU.nonempty h₁ h₂

/-- A minimal image `U ⊆ φ.obj ⁻¹' {y}` arises as the forward image of some fiber `φ.obj ⁻¹' {I}`
along a path `u : Path I y`, and preserves cardinality along all paths starting at `y`. -/
theorem IsMinimalImage.exists_path_eq {φ : V ⥤q W} {hφ : φ.IsRightResolver} {U : Set V}
    (hU : IsMinimalImage hφ U) {y : W} (hsub : U ⊆ φ.obj ⁻¹' {y}) :
    ∃ (I : W) (u : Path I y),
      U = imageSet hφ u (φ.obj ⁻¹' {I}) ∧
        ∀ (z : W) (v : Path y z), (imageSet hφ v U).ncard = U.ncard := by
  obtain ⟨I, y', u, hu, hmin⟩ := (isMinimalImage_iff hφ U).mp hU
  have hy : y' = y := hU.eq_of_subset_fiber (hu ▸ imageSet_subset_fiber hφ u _) hsub
  subst hy
  exact ⟨I, u, hu, hmin⟩

/-- On a finite quiver, every minimal image has positive cardinality. -/
theorem IsMinimalImage.ncard_pos [Finite V] {φ : V ⥤q W} {hφ : φ.IsRightResolver} {U : Set V}
    (hU : IsMinimalImage hφ U) : 0 < U.ncard :=
  (Set.ncard_pos (Set.toFinite U)).mpr hU.nonempty

/-- Forward images of a minimal image `U ⊆ φ.obj ⁻¹' {y}` along paths from `y` preserve
cardinality. -/
theorem IsMinimalImage.ncard_imageSet {φ : V ⥤q W} {hφ : φ.IsRightResolver} {U : Set V}
    (hU : IsMinimalImage hφ U) {y z : W} (hsub : U ⊆ φ.obj ⁻¹' {y}) (v : Path y z) :
    (imageSet hφ v U).ncard = U.ncard := by
  obtain ⟨_, _, _, hmin⟩ := hU.exists_path_eq hsub
  exact hmin z v

/-- Forward images of a minimal image `U ⊆ φ.obj ⁻¹' {y}` along any path `v : Path y z` are
again minimal images. -/
theorem IsMinimalImage.imageSet {φ : V ⥤q W} {hφ : φ.IsRightResolver} {U : Set V}
    (hU : IsMinimalImage hφ U) {y z : W} (hsub : U ⊆ φ.obj ⁻¹' {y}) (v : Path y z) :
    IsMinimalImage hφ (Prefunctor.imageSet hφ v U) := by
  obtain ⟨I, u, hu, hmin⟩ := hU.exists_path_eq hsub
  refine (isMinimalImage_iff hφ _).mpr ⟨I, z, u.comp v, ?_, fun z' w ↦ ?_⟩
  · rw [imageSet_comp, hu]
  · rw [← imageSet_comp, hmin z' (v.comp w), hmin z v]

/-- On a finite quiver, `liftFiber hφ v` is injective on any minimal image `U ⊆ φ.obj ⁻¹' {y}`.
-/
theorem IsMinimalImage.injOn_liftEnd [Finite V] {φ : V ⥤q W} {hφ : φ.IsRightResolver}
    {U : Set V} (hU : IsMinimalImage hφ U) {y z : W} (hsub : U ⊆ φ.obj ⁻¹' {y}) (v : Path y z) :
    Set.InjOn (liftFiber hφ v) U := by
  have heq : (liftFiber hφ v '' U).ncard = U.ncard := by
    rw [← imageSet_eq_liftFiber_image_of_subset hφ v hsub]
    exact hU.ncard_imageSet hsub v
  exact Set.injOn_of_ncard_image_eq heq (Set.toFinite U)

/-- On a finite quiver, `liftFiber hφ v` restricts to a bijection from a minimal image
`U ⊆ φ.obj ⁻¹' {y}` onto `imageSet hφ v U`. -/
theorem IsMinimalImage.bijOn_liftEnd [Finite V] {φ : V ⥤q W} {hφ : φ.IsRightResolver}
    {U : Set V} (hU : IsMinimalImage hφ U) {y z : W} (hsub : U ⊆ φ.obj ⁻¹' {y}) (v : Path y z) :
    Set.BijOn (liftFiber hφ v) U (Prefunctor.imageSet hφ v U) := by
  rw [imageSet_eq_liftFiber_image_of_subset hφ v hsub]
  exact (hU.injOn_liftEnd hsub v).bijOn_image

/-- Direct `liftEnd` form of `IsMinimalImage.injOn_liftEnd` on a finite quiver. -/
theorem IsMinimalImage.liftEnd_inj [Finite V] {φ : V ⥤q W} {hφ : φ.IsRightResolver}
    {U : Set V} (hU : IsMinimalImage hφ U) {y z : W} (hsub : U ⊆ φ.obj ⁻¹' {y}) (v : Path y z)
    {J₁ J₂ : V} (hJ₁ : J₁ ∈ U) (hJ₂ : J₂ ∈ U) (h₁ : φ.obj J₁ = y) (h₂ : φ.obj J₂ = y)
    (heq : liftEnd hφ J₁ (v.cast h₁.symm rfl) = liftEnd hφ J₂ (v.cast h₂.symm rfl)) :
    J₁ = J₂ := by
  refine hU.injOn_liftEnd hsub v hJ₁ hJ₂ ?_
  rw [liftFiber_of_obj hφ v h₁, liftFiber_of_obj hφ v h₂, heq]

/-- Every fiber `φ.obj ⁻¹' {I}` of a right resolver on a finite quiver maps onto a minimal image
along some path starting at `I`. -/
theorem exists_isMinimalImage_from_of_finite [Finite V] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (I : W) : ∃ (y : W) (u : Path I y), IsMinimalImage hφ (imageSet hφ u (φ.obj ⁻¹' {I})) := by
  classical
  let N : Set ℕ := {n : ℕ | ∃ (y : W) (u : Path I y), (imageSet hφ u (φ.obj ⁻¹' {I})).ncard = n}
  have hN : N.Nonempty := ⟨(imageSet hφ (Path.nil : Path I I) (φ.obj ⁻¹' {I})).ncard, I,
    Path.nil, rfl⟩
  obtain ⟨y, u, hu⟩ := Nat.sInf_mem hN
  refine ⟨y, u, (isMinimalImage_iff hφ _).mpr ⟨I, y, u, rfl, fun z v ↦ ?_⟩⟩
  have hle : (imageSet hφ v (imageSet hφ u (φ.obj ⁻¹' {I}))).ncard ≤
      (imageSet hφ u (φ.obj ⁻¹' {I})).ncard :=
    ncard_imageSet_le hφ v (Set.toFinite _)
  have hge : (imageSet hφ u (φ.obj ⁻¹' {I})).ncard ≤
      (imageSet hφ v (imageSet hφ u (φ.obj ⁻¹' {I}))).ncard := by
    rw [hu, ← imageSet_comp]
    exact Nat.sInf_le ⟨z, u.comp v, rfl⟩
  exact le_antisymm hle hge

/-- On a finite quiver, if the codomain `W` is strongly connected, then every fiber
`φ.obj ⁻¹' {I}` contains a minimal image. -/
theorem exists_isMinimalImage_of_finite [Finite V] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hW : IsStronglyConnected W) (I : W) :
    ∃ U : Set V, U ⊆ φ.obj ⁻¹' {I} ∧ IsMinimalImage hφ U := by
  obtain ⟨y, u, hU⟩ := exists_isMinimalImage_from_of_finite hφ I
  obtain ⟨p⟩ := hW y I
  exact ⟨imageSet hφ p (imageSet hφ u (φ.obj ⁻¹' {I})), imageSet_subset_fiber hφ p _,
    hU.imageSet (imageSet_subset_fiber hφ u _) p⟩

end MinimalImage

section MinImg

variable {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]

private theorem ncard_le_of_isMinimalImage [Finite V] {φ : V ⥤q W} {hφ : φ.IsRightResolver}
    (hW : IsStronglyConnected W) {U₁ U₂ : Set V}
    (hU₁ : IsMinimalImage hφ U₁) (hU₂ : IsMinimalImage hφ U₂) : U₁.ncard ≤ U₂.ncard := by
  obtain ⟨I₁, y₁, u₁, hu₁, hmin₁⟩ := (isMinimalImage_iff hφ U₁).mp hU₁
  obtain ⟨I₂, y₂, u₂, hu₂, _⟩ := (isMinimalImage_iff hφ U₂).mp hU₂
  obtain ⟨p⟩ := hW y₁ I₂
  rw [← hmin₁ y₂ (p.comp u₂), imageSet_comp]
  refine Set.ncard_le_ncard ?_ (Set.toFinite U₂)
  rw [hu₂]
  exact imageSet_mono hφ u₂ (imageSet_subset_fiber hφ p U₁)

/-- On a finite quiver with strongly connected codomain, all minimal images for `φ` have the same
cardinality. -/
theorem IsMinimalImage.ncard_eq [Finite V] {φ : V ⥤q W} {hφ : φ.IsRightResolver}
    (hW : IsStronglyConnected W) {U₁ U₂ : Set V}
    (hU₁ : IsMinimalImage hφ U₁) (hU₂ : IsMinimalImage hφ U₂) : U₁.ncard = U₂.ncard :=
  le_antisymm (ncard_le_of_isMinimalImage hW hU₁ hU₂) (ncard_le_of_isMinimalImage hW hU₂ hU₁)

/-- On a finite strongly connected quiver, all minimal images for a right resolver `φ` have the
same cardinality. -/
theorem isMinimalImage_ncard_eq [Finite V] (hV : IsStronglyConnected V) {φ : V ⥤q W}
    {hφ : φ.IsRightResolver} {U₁ U₂ : Set V}
    (hU₁ : IsMinimalImage hφ U₁) (hU₂ : IsMinimalImage hφ U₂) : U₁.ncard = U₂.ncard :=
  hU₁.ncard_eq (hφ.isStronglyConnected hV) hU₂

/-- Two minimal images on a finite quiver with strongly connected codomain satisfy `U₁ ⊆ U₂` iff
`U₁ = U₂`. -/
theorem IsMinimalImage.eq_of_subset [Finite V] {φ : V ⥤q W} {hφ : φ.IsRightResolver}
    (hW : IsStronglyConnected W) {U₁ U₂ : Set V}
    (hU₁ : IsMinimalImage hφ U₁) (hU₂ : IsMinimalImage hφ U₂) (hsub : U₁ ⊆ U₂) : U₁ = U₂ :=
  Set.eq_of_subset_of_ncard_le hsub (hU₁.ncard_eq hW hU₂).ge (Set.toFinite U₂)

/-- Any minimal image `U` containing `J` lies in the fiber `φ.obj ⁻¹' {φ.obj J}`. -/
theorem IsMinimalImage.subset_fiber_of_mem {φ : V ⥤q W} {hφ : φ.IsRightResolver} {U : Set V}
    (hU : IsMinimalImage hφ U) {J : V} (hJ : J ∈ U) : U ⊆ φ.obj ⁻¹' {φ.obj J} := by
  obtain ⟨y, hy⟩ := hU.subset_fiber
  have heq : φ.obj J = y := Set.mem_singleton_iff.mp (hy hJ)
  exact heq ▸ hy

/-- On a finite strongly connected quiver, every vertex belongs to at least one minimal image. -/
theorem exists_isMinimalImage_mem [Finite V] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hV : IsStronglyConnected V) (J : V) : ∃ U : Set V, IsMinimalImage hφ U ∧ J ∈ U := by
  obtain ⟨y₀, u₀, hU₀⟩ := exists_isMinimalImage_from_of_finite hφ (φ.obj J)
  let U₀ : Set V := imageSet hφ u₀ (φ.obj ⁻¹' {φ.obj J})
  obtain ⟨J₀, hJ₀⟩ := hU₀.nonempty
  have hsub₀ : U₀ ⊆ φ.obj ⁻¹' {y₀} := imageSet_subset_fiber hφ u₀ _
  have hy₀ : φ.obj J₀ = y₀ := Set.mem_singleton_iff.mp (hsub₀ hJ₀)
  obtain ⟨p⟩ := hV J₀ J
  let w : Path y₀ (φ.obj J) := (φ.mapPath p).cast hy₀ rfl
  refine ⟨imageSet hφ w U₀, hU₀.imageSet hsub₀ w, ?_⟩
  refine (mem_imageSet_iff hφ w U₀ J).mpr ⟨J₀, hJ₀, hy₀, ?_⟩
  simp only [w, Path.cast_cast, Path.cast_rfl_rfl, liftEnd_mapPath]

end MinImg

section MinImgStab

variable {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]

private lemma stabilityRel_of_sdiff_eq_singleton [Finite V] {φ : V ⥤q W} {hφ : φ.IsRightResolver}
    (hW : IsStronglyConnected W) {I : W} {U₁ U₂ : Set V}
    (hsub₁ : U₁ ⊆ φ.obj ⁻¹' {I}) (hsub₂ : U₂ ⊆ φ.obj ⁻¹' {I})
    (hU₁ : IsMinimalImage hφ U₁) (hU₂ : IsMinimalImage hφ U₂)
    {a b : V} (hsd₁ : U₁ \ U₂ = {a}) (hsd₂ : U₂ \ U₁ = {b}) : StabilityRel hφ a b := by
  have haU₁ : a ∈ U₁ := (hsd₁.symm.subset (Set.mem_singleton a)).1
  have haU₂ : a ∉ U₂ := (hsd₁.symm.subset (Set.mem_singleton a)).2
  have hbU₂ : b ∈ U₂ := (hsd₂.symm.subset (Set.mem_singleton b)).1
  have hbU₁ : b ∉ U₁ := (hsd₂.symm.subset (Set.mem_singleton b)).2
  have haI : φ.obj a = I := Set.mem_singleton_iff.mp (hsub₁ haU₁)
  have hbI : φ.obj b = I := Set.mem_singleton_iff.mp (hsub₂ hbU₂)
  have hab : φ.obj a = φ.obj b := haI.trans hbI.symm
  refine (stabilityRel_iff hφ a b).mpr ⟨hab, fun {y} u ↦ ?_⟩
  let S : Set V := U₁ ∩ U₂
  have haS : a ∉ S := fun h ↦ haU₂ h.2
  have hbS : b ∉ S := fun h ↦ hbU₁ h.1
  have hU₁_ins : U₁ = insert a S := by
    rw [← Set.singleton_union, ← hsd₁, Set.sdiff_union_inter]
  have hU₂_ins : U₂ = insert b S := by
    rw [← Set.singleton_union, ← hsd₂, show S = U₂ ∩ U₁ from Set.inter_comm _ _,
      Set.sdiff_union_inter]
  let uI : Path I y := u.cast haI rfl
  let U₁' : Set V := imageSet hφ uI U₁
  let U₂' : Set V := imageSet hφ uI U₂
  let S' : Set V := imageSet hφ uI S
  let a' : V := liftEnd hφ a u
  let b' : V := liftEnd hφ b (u.cast hab rfl)
  have ha' : liftFiber hφ uI a = a' := by
    rw [liftFiber_of_obj hφ uI haI]
    simp only [uI, Path.cast_cast, Path.cast_rfl_rfl, a']
  have hb' : liftFiber hφ uI b = b' := by
    rw [liftFiber_of_obj hφ uI hbI]
    exact liftEnd_congr hφ b rfl (by simp [uI])
  have hU₁' : IsMinimalImage hφ U₁' := hU₁.imageSet hsub₁ uI
  have hU₂' : IsMinimalImage hφ U₂' := hU₂.imageSet hsub₂ uI
  have hsub₁' : U₁' ⊆ φ.obj ⁻¹' {y} := imageSet_subset_fiber hφ uI U₁
  have hsub₂' : U₂' ⊆ φ.obj ⁻¹' {y} := imageSet_subset_fiber hφ uI U₂
  have hSsub₁ : S ⊆ φ.obj ⁻¹' {I} := Set.inter_subset_left.trans hsub₁
  have hU₁'_ins : U₁' = insert a' S' := by
    dsimp only [U₁', S']
    rw [imageSet_eq_liftFiber_image_of_subset hφ uI hsub₁,
      imageSet_eq_liftFiber_image_of_subset hφ uI hSsub₁, hU₁_ins, Set.image_insert_eq, ha']
  have hU₂'_ins : U₂' = insert b' S' := by
    dsimp only [U₂', S']
    rw [imageSet_eq_liftFiber_image_of_subset hφ uI hsub₂,
      imageSet_eq_liftFiber_image_of_subset hφ uI hSsub₁, hU₂_ins, Set.image_insert_eq, hb']
  have ha'S' : a' ∉ S' := by
    intro hmem
    obtain ⟨s, hsS, hsI, hs_eq⟩ := (mem_imageSet_iff hφ uI S a').mp hmem
    have hsi : liftFiber hφ uI s = liftFiber hφ uI a := by
      rw [liftFiber_of_obj hφ uI hsI, ha', hs_eq]
    have hmemU : s ∈ U₁ := (Set.inter_subset_left : S ⊆ U₁) hsS
    exact haS (hU₁.injOn_liftEnd hsub₁ uI hmemU haU₁ hsi ▸ hsS)
  by_cases hab' : a' = b'
  · exact ⟨y, Path.nil, by simpa [a', b'] using hab'⟩
  · have ha'U₂' : a' ∉ U₂' := by
      rw [hU₂'_ins, Set.mem_insert_iff]
      exact not_or.mpr ⟨hab', ha'S'⟩
    have hcard_union : (U₁' ∪ U₂').ncard = U₂'.ncard + 1 := by
      have hunion : U₁' ∪ U₂' = insert a' U₂' := by
        rw [hU₁'_ins, hU₂'_ins]
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff]
        tauto
      rw [hunion, Set.ncard_insert_of_notMem ha'U₂' (Set.toFinite U₂')]
    obtain ⟨K, w, hw, _⟩ := hU₂'.exists_path_eq hsub₂'
    obtain ⟨p⟩ := hW y K
    let v : Path y y := p.comp w
    have hmap_sub : liftFiber hφ v '' (U₁' ∪ U₂') ⊆ U₂' := by
      rw [← imageSet_eq_liftFiber_image_of_subset hφ v (Set.union_subset hsub₁' hsub₂'),
        imageSet_comp, hw]
      exact imageSet_mono hφ w (imageSet_subset_fiber hφ p _)
    have hnot_inj : ¬ Set.InjOn (liftFiber hφ v) (U₁' ∪ U₂') := by
      intro hinj
      have hcard_eq : (liftFiber hφ v '' (U₁' ∪ U₂')).ncard = (U₁' ∪ U₂').ncard :=
        hinj.ncard_image
      have hle : (U₁' ∪ U₂').ncard ≤ U₂'.ncard := by
        rw [← hcard_eq]
        exact Set.ncard_le_ncard hmap_sub (Set.toFinite U₂')
      omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hfx, hne⟩ := by
      simpa only [Set.InjOn, not_forall, exists_prop] using hnot_inj
    have hnotS₁ : x₁ ∉ S' := by
      intro hxS
      have hxU₁ : x₁ ∈ U₁' := by rw [hU₁'_ins]; exact Set.mem_insert_of_mem a' hxS
      have hxU₂ : x₁ ∈ U₂' := by rw [hU₂'_ins]; exact Set.mem_insert_of_mem b' hxS
      rcases hx₂ with hx₂U₁ | hx₂U₂
      · exact hne (hU₁'.injOn_liftEnd hsub₁' v hxU₁ hx₂U₁ hfx)
      · exact hne (hU₂'.injOn_liftEnd hsub₂' v hxU₂ hx₂U₂ hfx)
    have hnotS₂ : x₂ ∉ S' := by
      intro hxS
      have hxU₁ : x₂ ∈ U₁' := by rw [hU₁'_ins]; exact Set.mem_insert_of_mem a' hxS
      have hxU₂ : x₂ ∈ U₂' := by rw [hU₂'_ins]; exact Set.mem_insert_of_mem b' hxS
      rcases hx₁ with hx₁U₁ | hx₁U₂
      · exact hne (hU₁'.injOn_liftEnd hsub₁' v hx₁U₁ hxU₁ hfx)
      · exact hne (hU₂'.injOn_liftEnd hsub₂' v hx₁U₂ hxU₂ hfx)
    have hpair₁ : x₁ = a' ∨ x₁ = b' := by
      rcases hx₁ with hx | hx
      · rw [hU₁'_ins, Set.mem_insert_iff] at hx
        exact Or.inl (hx.resolve_right hnotS₁)
      · rw [hU₂'_ins, Set.mem_insert_iff] at hx
        exact Or.inr (hx.resolve_right hnotS₁)
    have hpair₂ : x₂ = a' ∨ x₂ = b' := by
      rcases hx₂ with hx | hx
      · rw [hU₁'_ins, Set.mem_insert_iff] at hx
        exact Or.inl (hx.resolve_right hnotS₂)
      · rw [hU₂'_ins, Set.mem_insert_iff] at hx
        exact Or.inr (hx.resolve_right hnotS₂)
    have hfa'b' : liftFiber hφ v a' = liftFiber hφ v b' := by
      rcases hpair₁ with rfl | rfl <;> rcases hpair₂ with rfl | rfl
      · exact absurd rfl hne
      · exact hfx
      · exact hfx.symm
      · exact absurd rfl hne
    refine ⟨y, v, ?_⟩
    rw [← liftFiber_liftEnd hφ u v, ← liftFiber_liftEnd hφ (u.cast hab rfl) v]
    exact hfa'b'

/-- If two minimal images in the same fiber on a finite quiver with strongly connected codomain
have symmetric difference `{J₁, J₂}`, then `J₁` and `J₂` are stably equivalent. -/
theorem IsMinimalImage.stabilityRel_of_symmDiff [Finite V] {φ : V ⥤q W}
    {hφ : φ.IsRightResolver} (hW : IsStronglyConnected W) {I : W} {U₁ U₂ : Set V}
    (hsub₁ : U₁ ⊆ φ.obj ⁻¹' {I}) (hsub₂ : U₂ ⊆ φ.obj ⁻¹' {I})
    (hU₁ : IsMinimalImage hφ U₁) (hU₂ : IsMinimalImage hφ U₂) {J₁ J₂ : V}
    (hsym : symmDiff U₁ U₂ = ({J₁, J₂} : Set V)) : StabilityRel hφ J₁ J₂ := by
  by_cases hJ : J₁ = J₂
  · subst hJ; exact StabilityRel.refl hφ J₁
  · have hcard : U₁.ncard = U₂.ncard := hU₁.ncard_eq hW hU₂
    have hdisj : Disjoint (U₁ \ U₂) (U₂ \ U₁) := disjoint_sdiff_sdiff
    have hsym_union : (U₁ \ U₂) ∪ (U₂ \ U₁) = ({J₁, J₂} : Set V) := hsym
    have hsum : (U₁ \ U₂).ncard + (U₂ \ U₁).ncard = 2 := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hsym_union,
        Set.ncard_pair hJ]
    have hdiff_eq : (U₁ \ U₂).ncard = (U₂ \ U₁).ncard := by
      have h1 : (U₁ ∩ U₂).ncard + (U₁ \ U₂).ncard = U₁.ncard :=
        Set.ncard_inter_add_ncard_sdiff_eq_ncard U₁ U₂ (Set.toFinite U₁)
      have h2 : (U₁ ∩ U₂).ncard + (U₂ \ U₁).ncard = U₂.ncard := by
        rw [Set.inter_comm]
        exact Set.ncard_inter_add_ncard_sdiff_eq_ncard U₂ U₁ (Set.toFinite U₂)
      omega
    have h1 : (U₁ \ U₂).ncard = 1 := by omega
    have h2 : (U₂ \ U₁).ncard = 1 := by omega
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp h2
    have hpair : ({a, b} : Set V) = {J₁, J₂} := by
      rw [← Set.singleton_union, ← ha, ← hb, hsym_union]
    have ha_mem : a ∈ ({J₁, J₂} : Set V) := hpair ▸ Set.mem_insert a {b}
    have hb_mem : b ∈ ({J₁, J₂} : Set V) := hpair ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    have hab_ne : a ≠ b := by
      intro hab
      have ha_in : a ∈ U₁ \ U₂ := ha.symm ▸ Set.mem_singleton a
      have hb_in : a ∈ U₂ \ U₁ := hb.symm ▸ hab ▸ Set.mem_singleton b
      exact (Set.disjoint_left.mp hdisj ha_in) hb_in
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact absurd rfl hab_ne
    · exact stabilityRel_of_sdiff_eq_singleton hW hsub₁ hsub₂ hU₁ hU₂ ha hb
    · exact (stabilityRel_of_sdiff_eq_singleton hW hsub₁ hsub₂ hU₁ hU₂ ha hb).symm
    · exact absurd rfl hab_ne

/-- On a finite strongly connected quiver, if two minimal images in the same fiber have
symmetric difference `{J₁, J₂}`, then `StabilityRel hφ J₁ J₂`. -/
theorem stabilityRel_of_symmDiff_isMinimalImage [Finite V] {φ : V ⥤q W}
    {hφ : φ.IsRightResolver} (hV : IsStronglyConnected V) {I : W} {U₁ U₂ : Set V}
    (hsub₁ : U₁ ⊆ φ.obj ⁻¹' {I}) (hsub₂ : U₂ ⊆ φ.obj ⁻¹' {I})
    (hU₁ : IsMinimalImage hφ U₁) (hU₂ : IsMinimalImage hφ U₂) {J₁ J₂ : V}
    (hsym : symmDiff U₁ U₂ = ({J₁, J₂} : Set V)) : StabilityRel hφ J₁ J₂ :=
  hU₁.stabilityRel_of_symmDiff (hφ.isStronglyConnected hV) hsub₁ hsub₂ hU₂ hsym

end MinImgStab

section Synchronizing

variable {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]

/-- Any forward image `imageSet hφ u (φ.obj ⁻¹' {I})` of cardinality `1` is a minimal image. -/
theorem isMinimalImage_of_imageSet_ncard_eq_one {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    {I y : W} (u : Path I y) (hcard : (imageSet hφ u (φ.obj ⁻¹' {I})).ncard = 1) :
    IsMinimalImage hφ (imageSet hφ u (φ.obj ⁻¹' {I})) := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
  have ha_obj : φ.obj a = y := by
    have hmem : a ∈ imageSet hφ u (φ.obj ⁻¹' {I}) := ha.symm ▸ rfl
    exact imageSet_subset_fiber hφ u _ hmem
  refine (isMinimalImage_iff hφ _).mpr ⟨I, y, u, rfl, fun z v ↦ ?_⟩
  have hv_img : imageSet hφ v (imageSet hφ u (φ.obj ⁻¹' {I})) =
      {liftEnd hφ a (v.cast ha_obj.symm rfl)} := by
    rw [ha]
    ext b
    simp only [mem_imageSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨c, hc, _, hcb⟩ ↦ by subst hc; exact hcb.symm,
      fun hb ↦ ⟨a, rfl, ha_obj, hb.symm⟩⟩
  rw [hv_img, Set.ncard_singleton, hcard]

/-- On a finite quiver with strongly connected codomain, every minimal image of a synchronizing
right resolver has cardinality `1`. -/
theorem IsSynchronizing.ncard_eq_one_of_isMinimalImage [Finite V] {φ : V ⥤q W}
    {hφ : φ.IsRightResolver} (hW : IsStronglyConnected W) (hsync : IsSynchronizing hφ)
    {U : Set V} (hU : IsMinimalImage hφ U) : U.ncard = 1 := by
  obtain ⟨y, hy⟩ := hU.subset_fiber
  obtain ⟨z, v, hvsub⟩ := (isSynchronizing_iff_forall_exists_singleton_imageSet hφ).mp hsync y
  have hcard : (imageSet hφ v (φ.obj ⁻¹' {y})).ncard = 1 := by
    have hnon := imageSet_preimage_nonempty hφ v
    have hle : (imageSet hφ v (φ.obj ⁻¹' {y})).ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.mpr hvsub
    have hpos : 0 < (imageSet hφ v (φ.obj ⁻¹' {y})).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr hnon
    omega
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
  have hU_one := isMinimalImage_of_imageSet_ncard_eq_one hφ v (by rw [ha, Set.ncard_singleton])
  rw [hU.ncard_eq hW hU_one, ha, Set.ncard_singleton]

/-- On a finite quiver with nonempty strongly connected codomain, a right resolver is
synchronizing iff there exists a minimal image of cardinality `1`. -/
theorem isSynchronizing_iff_isMinimalImage_ncard_eq_one_of_codomain [Finite V]
    (hW : IsStronglyConnected W) [Nonempty V] {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    IsSynchronizing hφ ↔ ∃ U : Set V, IsMinimalImage hφ U ∧ U.ncard = 1 := by
  constructor
  · intro hsync
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨y, u, hu⟩ := exists_isMinimalImage_from_of_finite hφ (φ.obj v₀)
    exact ⟨_, hu, hsync.ncard_eq_one_of_isMinimalImage hW hu⟩
  · rintro ⟨U, hU, hcard⟩
    refine (isSynchronizing_iff_forall_exists_singleton_imageSet hφ).mpr fun x ↦ ?_
    obtain ⟨y, w, hUw⟩ := exists_isMinimalImage_from_of_finite hφ x
    have hcard_w : (imageSet hφ w (φ.obj ⁻¹' {x})).ncard = 1 :=
      (hUw.ncard_eq hW hU).trans hcard
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard_w
    exact ⟨y, w, by rw [ha]; exact Set.subsingleton_singleton⟩

/-- On a finite nonempty strongly connected quiver, a right resolver is synchronizing iff there
exists a minimal image of cardinality `1`. -/
theorem isSynchronizing_iff_isMinimalImage_ncard_eq_one [Finite V]
    (hV : IsStronglyConnected V) [Nonempty V] {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    IsSynchronizing hφ ↔ ∃ U : Set V, IsMinimalImage hφ U ∧ U.ncard = 1 :=
  isSynchronizing_iff_isMinimalImage_ncard_eq_one_of_codomain (hφ.isStronglyConnected hV) hφ

/-- On a finite nonempty strongly connected quiver, a right resolver is synchronizing iff every
minimal image has cardinality `1`. -/
theorem isSynchronizing_iff_forall_isMinimalImage_ncard_eq_one [Finite V]
    (hV : IsStronglyConnected V) [Nonempty V] {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    IsSynchronizing hφ ↔ ∀ U : Set V, IsMinimalImage hφ U → U.ncard = 1 := by
  refine ⟨fun hsync U hU ↦ hsync.ncard_eq_one_of_isMinimalImage (hφ.isStronglyConnected hV) hU,
    fun hforall ↦ (isSynchronizing_iff_isMinimalImage_ncard_eq_one hV hφ).mpr ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨U, _, hU⟩ :=
    exists_isMinimalImage_of_finite hφ (hφ.isStronglyConnected hV) (φ.obj v₀)
  exact ⟨U, hU, hforall U hU⟩

end Synchronizing

end Prefunctor

namespace Quiver

section Examples

private lemma liftEnd_twoResetPrefunctor_hom (u : TwoResetVertex) (i : Fin 2) :
    Prefunctor.liftEnd twoResetPrefunctor_isRightResolver u
      (SingleObj.toHom i).toPath = match i with | 0 => .zero | 1 => .one := by
  rcases i with ⟨n, hn⟩
  rcases n with _ | _ | n
  · exact Prefunctor.liftEnd_eq_of_mapPath twoResetPrefunctor_isRightResolver
      (p := Quiver.Hom.toPath (V := TwoResetVertex) (a := u) (b := .zero) ()) SingleObj.ext
      (by simp)
  · exact Prefunctor.liftEnd_eq_of_mapPath twoResetPrefunctor_isRightResolver
      (p := Quiver.Hom.toPath (V := TwoResetVertex) (a := u) (b := .one) ()) SingleObj.ext
      (by simp)
  · omega

/-- Under `twoResetPrefunctor`, loop `0` collapses `Set.univ` onto `{.zero}`. -/
theorem imageSet_twoResetPrefunctor_zero :
    Prefunctor.imageSet twoResetPrefunctor_isRightResolver
      (SingleObj.toHom (0 : Fin 2)).toPath Set.univ = {.zero} := by
  ext v
  simp only [Prefunctor.mem_imageSet_iff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  refine ⟨?_, fun hv ↦ ⟨.zero, SingleObj.ext, ?_⟩⟩
  · rintro ⟨u, _, rfl⟩
    simp only [Path.cast_rfl_rfl]
    exact liftEnd_twoResetPrefunctor_hom u 0
  · rw [hv]
    simp only [Path.cast_rfl_rfl]
    exact liftEnd_twoResetPrefunctor_hom .zero 0

/-- Under `twoResetPrefunctor`, loop `1` collapses `Set.univ` onto `{.one}`. -/
theorem imageSet_twoResetPrefunctor_one :
    Prefunctor.imageSet twoResetPrefunctor_isRightResolver
      (SingleObj.toHom (1 : Fin 2)).toPath Set.univ = {.one} := by
  ext v
  simp only [Prefunctor.mem_imageSet_iff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  refine ⟨?_, fun hv ↦ ⟨.one, SingleObj.ext, ?_⟩⟩
  · rintro ⟨u, _, rfl⟩
    simp only [Path.cast_rfl_rfl]
    exact liftEnd_twoResetPrefunctor_hom u 1
  · rw [hv]
    simp only [Path.cast_rfl_rfl]
    exact liftEnd_twoResetPrefunctor_hom .one 1

/-- `{.zero}` is a minimal image for `twoResetPrefunctor`. -/
theorem isMinimalImage_twoResetPrefunctor_zero :
    Prefunctor.IsMinimalImage twoResetPrefunctor_isRightResolver {.zero} := by
  have hpre : twoResetPrefunctor.obj ⁻¹' {SingleObj.star (Fin 2)} = Set.univ := by
    ext; simp
  have hcard : (Prefunctor.imageSet twoResetPrefunctor_isRightResolver
      (SingleObj.toHom (0 : Fin 2)).toPath
      (twoResetPrefunctor.obj ⁻¹' {SingleObj.star (Fin 2)})).ncard = 1 := by
    rw [hpre, imageSet_twoResetPrefunctor_zero, Set.ncard_singleton]
  have hmin := Prefunctor.isMinimalImage_of_imageSet_ncard_eq_one
    twoResetPrefunctor_isRightResolver (SingleObj.toHom (0 : Fin 2)).toPath hcard
  rwa [hpre, imageSet_twoResetPrefunctor_zero] at hmin

/-- `{.one}` is a minimal image for `twoResetPrefunctor`. -/
theorem isMinimalImage_twoResetPrefunctor_one :
    Prefunctor.IsMinimalImage twoResetPrefunctor_isRightResolver {.one} := by
  have hpre : twoResetPrefunctor.obj ⁻¹' {SingleObj.star (Fin 2)} = Set.univ := by
    ext; simp
  have hcard : (Prefunctor.imageSet twoResetPrefunctor_isRightResolver
      (SingleObj.toHom (1 : Fin 2)).toPath
      (twoResetPrefunctor.obj ⁻¹' {SingleObj.star (Fin 2)})).ncard = 1 := by
    rw [hpre, imageSet_twoResetPrefunctor_one, Set.ncard_singleton]
  have hmin := Prefunctor.isMinimalImage_of_imageSet_ncard_eq_one
    twoResetPrefunctor_isRightResolver (SingleObj.toHom (1 : Fin 2)).toPath hcard
  rwa [hpre, imageSet_twoResetPrefunctor_one] at hmin

/-- The minimal images of `twoResetPrefunctor` are precisely the singletons `{.zero}` and
`{.one}`, each of cardinality `1`. -/
theorem isMinimalImage_twoResetPrefunctor_iff (U : Set TwoResetVertex) :
    Prefunctor.IsMinimalImage twoResetPrefunctor_isRightResolver U ↔ U = {.zero} ∨ U = {.one} := by
  constructor
  · intro hU
    have hcard : U.ncard = 1 :=
      twoResetPrefunctor_isSynchronizing.ncard_eq_one_of_isMinimalImage
        (twoResetPrefunctor_isRightResolver.isStronglyConnected isStronglyConnected_twoResetVertex)
        hU
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
    cases a <;> simp [ha]
  · rintro (rfl | rfl)
    · exact isMinimalImage_twoResetPrefunctor_zero
    · exact isMinimalImage_twoResetPrefunctor_one

/-- Every minimal image of `twoResetPrefunctor` has cardinality `1`. -/
theorem ncard_eq_one_of_isMinimalImage_twoResetPrefunctor {U : Set TwoResetVertex}
    (hU : Prefunctor.IsMinimalImage twoResetPrefunctor_isRightResolver U) : U.ncard = 1 := by
  rcases (isMinimalImage_twoResetPrefunctor_iff U).mp hU with rfl | rfl <;>
    exact Set.ncard_singleton _

private lemma liftEnd_twoCyclePrefunctor_hom (u : TwoCycleVertex) {y : SingleObj (Fin 1)}
    (e : twoCyclePrefunctor.obj u ⟶ y) :
    Prefunctor.liftEnd twoCyclePrefunctor_isBiResolver.isRightResolver u e.toPath =
      match u with | .zero => .one | .one => .zero := by
  obtain rfl : y = SingleObj.star (Fin 1) := SingleObj.ext
  have he : e = SingleObj.toHom 0 := Subsingleton.elim (α := Fin 1) e 0
  subst he
  cases u
  · let f : TwoCycleVertex.zero ⟶ .one := ()
    exact Prefunctor.liftEnd_eq_of_mapPath _ (p := f.toPath) rfl (by simp)
  · let f : TwoCycleVertex.one ⟶ .zero := ()
    exact Prefunctor.liftEnd_eq_of_mapPath _ (p := f.toPath) rfl (by simp)

/-- Every path in `SingleObj (Fin 1)` maps `Set.univ` onto `Set.univ` under
`twoCyclePrefunctor`. -/
theorem imageSet_twoCyclePrefunctor_univ {y : SingleObj (Fin 1)}
    (v : Path (SingleObj.star (Fin 1)) y) :
    Prefunctor.imageSet twoCyclePrefunctor_isBiResolver.isRightResolver v Set.univ = Set.univ := by
  induction v with
  | nil =>
    rw [Prefunctor.imageSet_nil]
    ext; simp
  | cons p e ih =>
    rw [← Path.comp_toPath_eq_cons, Prefunctor.imageSet_comp, ih]
    ext u
    simp only [Prefunctor.mem_imageSet_iff, Set.mem_univ, true_and, iff_true]
    cases u
    · refine ⟨.one, SingleObj.ext, ?_⟩
      simpa using liftEnd_twoCyclePrefunctor_hom .one e
    · refine ⟨.zero, SingleObj.ext, ?_⟩
      simpa using liftEnd_twoCyclePrefunctor_hom .zero e

/-- `Set.univ` is a minimal image for `twoCyclePrefunctor`. -/
theorem isMinimalImage_twoCyclePrefunctor_univ :
    Prefunctor.IsMinimalImage twoCyclePrefunctor_isBiResolver.isRightResolver Set.univ := by
  have hpre : twoCyclePrefunctor.obj ⁻¹' {SingleObj.star (Fin 1)} = Set.univ := by
    ext; simp
  refine (Prefunctor.isMinimalImage_iff _ _).mpr
    ⟨SingleObj.star (Fin 1), SingleObj.star (Fin 1), Path.nil, ?_, fun z v ↦ ?_⟩
  · rw [hpre, imageSet_twoCyclePrefunctor_univ]
  · rw [imageSet_twoCyclePrefunctor_univ]

/-- The full vertex set of `TwoCycleVertex` has cardinality `2`. -/
theorem ncard_univ_twoCycleVertex : (Set.univ : Set TwoCycleVertex).ncard = 2 := by
  have heq : TwoCycleVertex ≃ Fin 2 :=
    ⟨fun | .zero => 0 | .one => 1, fun | 0 => .zero | 1 => .one,
      fun u ↦ by cases u <;> rfl,
      fun ⟨n, hn⟩ ↦ by
        rcases n with _ | _ | n
        · rfl
        · rfl
        · omega⟩
  rw [Set.ncard_univ, Nat.card_congr heq, Nat.card_fin]

/-- The unique minimal image of `twoCyclePrefunctor` is `Set.univ`, of cardinality `2`. -/
theorem isMinimalImage_twoCyclePrefunctor_iff (U : Set TwoCycleVertex) :
    Prefunctor.IsMinimalImage twoCyclePrefunctor_isBiResolver.isRightResolver U ↔ U = Set.univ := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU ▸ isMinimalImage_twoCyclePrefunctor_univ⟩
  have hcard : U.ncard = (Set.univ : Set TwoCycleVertex).ncard :=
    Prefunctor.isMinimalImage_ncard_eq isStronglyConnected_twoCycleVertex
      hU isMinimalImage_twoCyclePrefunctor_univ
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ U) hcard.ge (Set.toFinite Set.univ)

/-- Every minimal image of `twoCyclePrefunctor` has cardinality `2`. -/
theorem ncard_eq_two_of_isMinimalImage_twoCyclePrefunctor {U : Set TwoCycleVertex}
    (hU : Prefunctor.IsMinimalImage twoCyclePrefunctor_isBiResolver.isRightResolver U) :
    U.ncard = 2 := by
  rw [(isMinimalImage_twoCyclePrefunctor_iff U).mp hU, ncard_univ_twoCycleVertex]

end Examples

end Quiver
