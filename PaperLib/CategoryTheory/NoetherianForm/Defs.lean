module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Noetherian Forms: Axioms and Categorical Duality

This module introduces the foundational axioms of a *noetherian form* (Goswami--Janelidze,
*Duality in non-abelian algebra IV*, Adv. Math. 349, 2019; Dayaram--Goswami--Janelidze,
*Isbell's subfactor projections in a noetherian form*, Adv. Stud. Euro-Tbil. Math. J. 17(3),
2024), expressed natively over Mathlib's `CategoryTheory.Functor.Fiber`:

1. **Forms (`IsAmnestic`, `SubRel`, fiber poset)**: a faithful amnestic functor `F : 𝒳 ⥤ 𝒞` whose
   fibers `Fiber F G` carry the partial order `X ≤ Y ↔ F.SubRel (𝟙 G) X Y` (existence of a
   vertical morphism in `Fiber F G`).
2. **Direct/inverse image Galois connections (`IsGaloisForm`)**: every morphism `f : G ⟶ H` in `𝒞`
   induces an adjoint pair `F.dirImage f ⊣ F.invImage f` characterizing `F.SubRel f`, functorially
   preserving composition and identities (`dirImage_comp`, `dirImage_id`, `invImage_comp`,
   `invImage_id`), together with kernels `F.ker f`, images `F.im f`, and normality/conormality
   (`F.IsNormal`, `F.IsConormal`).
3. **Bounded lattice fibers and modular reciprocity (`IsBoundedLatticeFibers`, `IsModularForm`)**:
   each fiber `Fiber F G` is a bounded lattice satisfying `invImage f (dirImage f X) = X ⊔ ker f`
   and `dirImage f (invImage f Y) = Y ⊓ im f`.
4. **Embeddings, projections, and noetherian forms (`IsEmbedAt`, `IsProjAt`, `IsNoetherianForm`)**:
   universal subgroup embeddings and quotient projections, the epi–mono factorization axiom, and
   closure of normal subgroups under finite joins and conormal subgroups under binary meets.
5. **Functorial duality**: the opposite functor `F.op : 𝒳ᵒᵖ ⥤ 𝒞ᵒᵖ` of any noetherian form is again
   a noetherian form, with fibers order-isomorphic to `(Fiber F G)ᵒᵈ` and `dirImage`/`invImage`,
   `ker`/`im`, `IsNormal`/`IsConormal`, and `IsEmbedAt`/`IsProjAt` interchanged.

## Main declarations

- `CategoryTheory.Functor.IsAmnestic`, `CategoryTheory.Functor.SubRel`,
  `CategoryTheory.NoetherianForm.instPartialOrderFiber`: forms and fiber posets.
- `CategoryTheory.Functor.IsGaloisForm`, `CategoryTheory.Functor.dirImage`,
  `CategoryTheory.Functor.invImage`, `CategoryTheory.Functor.ker`, `CategoryTheory.Functor.im`,
  `CategoryTheory.Functor.IsNormal`, `CategoryTheory.Functor.IsConormal`.
- `CategoryTheory.Functor.IsBoundedLatticeFibers`, `CategoryTheory.Functor.IsModularForm`.
- `CategoryTheory.Functor.IsEmbedAt`, `CategoryTheory.Functor.IsProjAt`,
  `CategoryTheory.Functor.IsEmbed`, `CategoryTheory.Functor.IsProj`,
  `CategoryTheory.Functor.IsNoetherianForm`.
- `CategoryTheory.Functor.fiberOpOrderIso`, `CategoryTheory.Functor.instIsNoetherianFormOp`:
  functorial duality.
-/

@[expose] public section

universe v₁ u₁ v₂ u₂

namespace CategoryTheory

open CategoryTheory.Functor Category IsHomLift

namespace Functor

section FormBase

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]

/-- A functor `F : 𝒳 ⥤ 𝒞` is *amnestic* if every isomorphism in any fiber `Fiber F G` is an
equality of objects and its underlying vertical morphism is the identity. -/
class IsAmnestic (F : 𝒳 ⥤ 𝒞) : Prop where
  /-- Isomorphic objects in the same fiber are equal. -/
  eq_of_iso : ∀ {G : 𝒞} {X Y : Fiber F G}, Nonempty (X ≅ Y) → X = Y
  /-- Automorphisms in a fiber are identity morphisms. -/
  hom_eq_id_of_iso : ∀ {G : 𝒞} {X : Fiber F G} (e : X ≅ X), e.hom = 𝟙 X

/-- For a faithful functor, amnesticity reduces to antisymmetry of isomorphism on each fiber. -/
lemma IsAmnestic.of_faithful {F : 𝒳 ⥤ 𝒞} [F.Faithful]
    (h : ∀ {G : 𝒞} {X Y : Fiber F G}, Nonempty (X ≅ Y) → X = Y) : F.IsAmnestic where
  eq_of_iso := h
  hom_eq_id_of_iso {G X} e := by
    apply Fiber.hom_ext
    apply F.map_injective
    rw [IsHomLift.fac' F (𝟙 G) (Fiber.fiberInclusion.map e.hom),
      IsHomLift.fac' F (𝟙 G) (Fiber.fiberInclusion.map (𝟙 X))]

/-- In a fiber of a faithful functor, hom-types are subsingletons. -/
lemma Fiber.hom_subsingleton {F : 𝒳 ⥤ 𝒞} [F.Faithful] {G : 𝒞} (X Y : Fiber F G) :
    Subsingleton (X ⟶ Y) where
  allEq φ ψ := by
    apply Fiber.hom_ext
    apply F.map_injective
    rw [IsHomLift.fac' F (𝟙 G) (Fiber.fiberInclusion.map φ),
      IsHomLift.fac' F (𝟙 G) (Fiber.fiberInclusion.map ψ)]

/-- `F.SubRel f X Y` holds when there exists a morphism `φ : X.1 ⟶ Y.1` in `𝒳` lifting `f`
along `F` (written $X \subseteq_f Y$). -/
def SubRel (F : 𝒳 ⥤ 𝒞) {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) (Y : Fiber F H) : Prop :=
  ∃ φ : X.val ⟶ Y.val, F.IsHomLift f φ

lemma subRel_def (F : 𝒳 ⥤ 𝒞) {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) (Y : Fiber F H) :
    F.SubRel f X Y = ∃ φ : X.val ⟶ Y.val, F.IsHomLift f φ := rfl

lemma SubRel.id (F : 𝒳 ⥤ 𝒞) {G : 𝒞} (X : Fiber F G) : F.SubRel (𝟙 G) X X :=
  ⟨𝟙 X.val, IsHomLift.id X.property⟩

lemma SubRel.comp {F : 𝒳 ⥤ 𝒞} {E G H : 𝒞} {g : E ⟶ G} {f : G ⟶ H}
    {W : Fiber F E} {X : Fiber F G} {Y : Fiber F H}
    (hg : F.SubRel g W X) (hf : F.SubRel f X Y) : F.SubRel (g ≫ f) W Y := by
  obtain ⟨φ, hφ⟩ := hg
  obtain ⟨ψ, hψ⟩ := hf
  exact ⟨φ ≫ ψ, IsHomLift.comp F g f φ ψ⟩

/-- `F.SubRel (𝟙 G) X Y` holds if and only if there exists a morphism `X ⟶ Y` in `Fiber F G`. -/
lemma subRel_id_iff_nonempty_hom {F : 𝒳 ⥤ 𝒞} {G : 𝒞} {X Y : Fiber F G} :
    F.SubRel (𝟙 G) X Y ↔ Nonempty (X ⟶ Y) :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, hφ⟩⟩, fun ⟨φ⟩ ↦ ⟨φ.val, φ.property⟩⟩

end FormBase

end Functor

namespace NoetherianForm

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]

/-- The partial order on each fiber `Functor.Fiber F G` of a form `F : 𝒳 ⥤ 𝒞`, given by
`X ≤ Y ↔ F.SubRel (𝟙 G) X Y` (equivalently `Nonempty (X ⟶ Y)`). -/
@[instance_reducible]
scoped instance instPartialOrderFiber {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic] (G : 𝒞) :
    PartialOrder (Functor.Fiber F G) where
  le X Y := F.SubRel (𝟙 G) X Y
  le_refl X := Functor.SubRel.id F X
  le_trans X Y Z hXY hYZ := by
    simpa only [Category.comp_id] using hXY.comp hYZ
  le_antisymm X Y hXY hYX := by
    have : ∀ A B : Functor.Fiber F G, Subsingleton (A ⟶ B) :=
      Functor.Fiber.hom_subsingleton
    obtain ⟨f⟩ := Functor.subRel_id_iff_nonempty_hom.1 hXY
    obtain ⟨g⟩ := Functor.subRel_id_iff_nonempty_hom.1 hYX
    exact Functor.IsAmnestic.eq_of_iso ⟨⟨f, g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

end NoetherianForm

namespace Functor

open scoped CategoryTheory.NoetherianForm

section FormOrder

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]

/-- The partial order on `Fiber F G` is `F.SubRel (𝟙 G)`. -/
lemma fiber_le_iff_subRel {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic]
    {G : 𝒞} {X Y : Fiber F G} : X ≤ Y ↔ F.SubRel (𝟙 G) X Y := Iff.rfl

/-- `X ≤ Y` in `Fiber F G` holds if and only if `X ⟶ Y` is nonempty. -/
lemma fiber_le_iff_nonempty_hom {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic]
    {G : 𝒞} {X Y : Fiber F G} : X ≤ Y ↔ Nonempty (X ⟶ Y) :=
  subRel_id_iff_nonempty_hom

/-- Convert `F.SubRel (𝟙 G) X Y` into `X ≤ Y` in `Fiber F G`. -/
lemma SubRel.le_of_id {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic]
    {G : 𝒞} {X Y : Fiber F G} (h : F.SubRel (𝟙 G) X Y) : X ≤ Y := h

/-- Left-monotonicity of `SubRel f` with respect to the fiber order. -/
lemma SubRel.comp_id_left {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic]
    {G H : 𝒞} {f : G ⟶ H} {X X' : Fiber F G} {Y : Fiber F H}
    (hle : X ≤ X') (hf : F.SubRel f X' Y) : F.SubRel f X Y := by
  simpa only [Category.id_comp] using SubRel.comp hle hf

/-- Right-monotonicity of `SubRel f` with respect to the fiber order. -/
lemma SubRel.comp_id_right {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic]
    {G H : 𝒞} {f : G ⟶ H} {X : Fiber F G} {Y Y' : Fiber F H}
    (hf : F.SubRel f X Y) (hle : Y ≤ Y') : F.SubRel f X Y' := by
  simpa only [Category.comp_id] using SubRel.comp hf hle

end FormOrder

section GaloisForm

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]

/-- A form `F : 𝒳 ⥤ 𝒞` satisfies Axiom (D) (`IsGaloisForm`) if every morphism `f : G ⟶ H` in `𝒞`
admits a direct/inverse image Galois connection characterizing `F.SubRel f` that preserves
composition (and hence identities). -/
class IsGaloisForm (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] : Prop where
  /-- Existence of direct and inverse image maps characterizing `SubRel f`. -/
  exists_galois : ∀ {G H : 𝒞} (f : G ⟶ H),
    ∃ (d : Fiber F G → Fiber F H) (u : Fiber F H → Fiber F G),
      (∀ X Y, d X ≤ Y ↔ F.SubRel f X Y) ∧ (∀ X Y, F.SubRel f X Y ↔ X ≤ u Y)
  /-- Opcartesian factorization property encoding `(g ≫ f)(W) = f(g(W))`. -/
  exists_subRel_mid : ∀ {E G H : 𝒞} (g : E ⟶ G) (f : G ⟶ H)
    (W : Fiber F E) (Y : Fiber F H),
      F.SubRel (g ≫ f) W Y → ∃ X : Fiber F G, F.SubRel g W X ∧ F.SubRel f X Y

variable (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]

/-- Direct image map $f(-) : \mathsf{Sub}(G) \to \mathsf{Sub}(H)$ along `f : G ⟶ H`. -/
noncomputable def dirImage {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) : Fiber F H :=
  (IsGaloisForm.exists_galois (F := F) f).choose X

/-- Inverse image map $f^{-1}(-) : \mathsf{Sub}(H) \to \mathsf{Sub}(G)$ along `f : G ⟶ H`. -/
noncomputable def invImage {G H : 𝒞} (f : G ⟶ H) (Y : Fiber F H) : Fiber F G :=
  (IsGaloisForm.exists_galois (F := F) f).choose_spec.choose Y

lemma dirImage_le_iff {G H : 𝒞} {f : G ⟶ H} {X : Fiber F G} {Y : Fiber F H} :
    F.dirImage f X ≤ Y ↔ F.SubRel f X Y :=
  (IsGaloisForm.exists_galois (F := F) f).choose_spec.choose_spec.1 X Y

lemma le_invImage_iff {G H : 𝒞} {f : G ⟶ H} {X : Fiber F G} {Y : Fiber F H} :
    X ≤ F.invImage f Y ↔ F.SubRel f X Y :=
  ((IsGaloisForm.exists_galois (F := F) f).choose_spec.choose_spec.2 X Y).symm

/-- Direct and inverse image along `f` form a monotone Galois connection. -/
lemma galoisConnection_dirImage_invImage {G H : 𝒞} (f : G ⟶ H) :
    GaloisConnection (F.dirImage f) (F.invImage f) :=
  fun _ _ ↦ (F.dirImage_le_iff).trans (F.le_invImage_iff).symm

lemma dirImage_mono {G H : 𝒞} (f : G ⟶ H) : Monotone (F.dirImage f) :=
  (F.galoisConnection_dirImage_invImage f).monotone_l

lemma invImage_mono {G H : 𝒞} (f : G ⟶ H) : Monotone (F.invImage f) :=
  (F.galoisConnection_dirImage_invImage f).monotone_u

lemma subRel_dirImage_self {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) :
    F.SubRel f X (F.dirImage f X) :=
  (F.dirImage_le_iff).1 le_rfl

lemma subRel_invImage_self {G H : 𝒞} (f : G ⟶ H) (Y : Fiber F H) :
    F.SubRel f (F.invImage f Y) Y :=
  (F.le_invImage_iff).1 le_rfl

lemma le_invImage_dirImage {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) :
    X ≤ F.invImage f (F.dirImage f X) :=
  (F.galoisConnection_dirImage_invImage f).le_u_l X

lemma dirImage_invImage_le {G H : 𝒞} (f : G ⟶ H) (Y : Fiber F H) :
    F.dirImage f (F.invImage f Y) ≤ Y :=
  (F.galoisConnection_dirImage_invImage f).l_u_le Y

/-- Any map satisfying the direct-image characterizing adjunction equals `F.dirImage f`. -/
lemma dirImage_unique {G H : 𝒞} (f : G ⟶ H) (d : Fiber F G → Fiber F H)
    (hd : ∀ X Y, d X ≤ Y ↔ F.SubRel f X Y) : d = F.dirImage f := by
  funext X
  exact le_antisymm ((hd X _).2 (F.subRel_dirImage_self f X))
    ((F.dirImage_le_iff).2 ((hd X _).1 le_rfl))

/-- Any map satisfying the inverse-image characterizing adjunction equals `F.invImage f`. -/
lemma invImage_unique {G H : 𝒞} (f : G ⟶ H) (u : Fiber F H → Fiber F G)
    (hu : ∀ X Y, F.SubRel f X Y ↔ X ≤ u Y) : u = F.invImage f := by
  funext Y
  exact le_antisymm ((F.le_invImage_iff).2 ((hu _ Y).2 le_rfl))
    ((hu _ Y).1 (F.subRel_invImage_self f Y))

@[simp]
lemma dirImage_id {G : 𝒞} (X : Fiber F G) : F.dirImage (𝟙 G) X = X :=
  le_antisymm ((F.dirImage_le_iff).2 (le_rfl : X ≤ X)) (F.subRel_dirImage_self (𝟙 G) X)

@[simp]
lemma invImage_id {G : 𝒞} (X : Fiber F G) : F.invImage (𝟙 G) X = X :=
  le_antisymm (F.subRel_invImage_self (𝟙 G) X) ((F.le_invImage_iff).2 (le_rfl : X ≤ X))

@[simp]
lemma dirImage_comp {E G H : 𝒞} (g : E ⟶ G) (f : G ⟶ H) (W : Fiber F E) :
    F.dirImage (g ≫ f) W = F.dirImage f (F.dirImage g W) := by
  refine le_antisymm ?_ ?_
  · rw [F.dirImage_le_iff]
    exact (F.subRel_dirImage_self g W).comp (F.subRel_dirImage_self f (F.dirImage g W))
  · rw [F.dirImage_le_iff]
    obtain ⟨X, hWX, hXY⟩ := IsGaloisForm.exists_subRel_mid g f W _
      (F.subRel_dirImage_self (g ≫ f) W)
    exact SubRel.comp_id_left ((F.dirImage_le_iff).2 hWX) hXY

@[simp]
lemma invImage_comp {E G H : 𝒞} (g : E ⟶ G) (f : G ⟶ H) (Y : Fiber F H) :
    F.invImage (g ≫ f) Y = F.invImage g (F.invImage f Y) := by
  refine le_antisymm ?_ ?_
  · rw [← F.galoisConnection_dirImage_invImage g, ← F.galoisConnection_dirImage_invImage f,
      ← F.dirImage_comp]
    exact F.dirImage_invImage_le (g ≫ f) Y
  · rw [F.le_invImage_iff]
    exact (F.subRel_invImage_self g (F.invImage f Y)).comp (F.subRel_invImage_self f Y)

end GaloisForm

section LatticeFibers

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]

/-- Every fiber `Fiber F G` of a form `F : 𝒳 ⥤ 𝒞` is a bounded lattice (first part of Axiom (A)). -/
class IsBoundedLatticeFibers (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] : Prop where
  /-- Existence of a least subgroup in each fiber. -/
  exists_bot : ∀ (G : 𝒞), ∃ b : Fiber F G, ∀ X : Fiber F G, b ≤ X
  /-- Existence of a greatest subgroup in each fiber. -/
  exists_top : ∀ (G : 𝒞), ∃ t : Fiber F G, ∀ X : Fiber F G, X ≤ t
  /-- Existence of binary meets in each fiber. -/
  exists_inf : ∀ {G : 𝒞} (X Y : Fiber F G), ∃ m : Fiber F G,
    m ≤ X ∧ m ≤ Y ∧ ∀ Z, Z ≤ X → Z ≤ Y → Z ≤ m
  /-- Existence of binary joins in each fiber. -/
  exists_sup : ∀ {G : 𝒞} (X Y : Fiber F G), ∃ j : Fiber F G,
    X ≤ j ∧ Y ≤ j ∧ ∀ Z, X ≤ Z → Y ≤ Z → j ≤ Z

end LatticeFibers

end Functor

namespace NoetherianForm

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic] [F.IsBoundedLatticeFibers] (G : 𝒞)

/-- Lattice structure on each fiber `Functor.Fiber F G` when `F.IsBoundedLatticeFibers`. -/
@[instance_reducible]
noncomputable scoped instance instLatticeFiber : Lattice (Functor.Fiber F G) where
  inf X Y := (Functor.IsBoundedLatticeFibers.exists_inf X Y).choose
  inf_le_left X Y := (Functor.IsBoundedLatticeFibers.exists_inf X Y).choose_spec.1
  inf_le_right X Y := (Functor.IsBoundedLatticeFibers.exists_inf X Y).choose_spec.2.1
  le_inf Z X Y hZX hZY := (Functor.IsBoundedLatticeFibers.exists_inf X Y).choose_spec.2.2 Z hZX hZY
  sup X Y := (Functor.IsBoundedLatticeFibers.exists_sup X Y).choose
  le_sup_left X Y := (Functor.IsBoundedLatticeFibers.exists_sup X Y).choose_spec.1
  le_sup_right X Y := (Functor.IsBoundedLatticeFibers.exists_sup X Y).choose_spec.2.1
  sup_le X Y Z hXZ hYZ := (Functor.IsBoundedLatticeFibers.exists_sup X Y).choose_spec.2.2 Z hXZ hYZ

/-- Bounded order structure on each fiber `Functor.Fiber F G` when `F.IsBoundedLatticeFibers`. -/
@[instance_reducible]
noncomputable scoped instance instBoundedOrderFiber : BoundedOrder (Functor.Fiber F G) where
  bot := (Functor.IsBoundedLatticeFibers.exists_bot (F := F) G).choose
  bot_le X := (Functor.IsBoundedLatticeFibers.exists_bot (F := F) G).choose_spec X
  top := (Functor.IsBoundedLatticeFibers.exists_top (F := F) G).choose
  le_top X := (Functor.IsBoundedLatticeFibers.exists_top (F := F) G).choose_spec X

end NoetherianForm

namespace Functor

open scoped CategoryTheory.NoetherianForm

section KernelsImagesAndModularForm

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]

/-- The kernel $\mathsf{Ker}\, f = f^{-1}(0_H)$ of a morphism `f : G ⟶ H`. -/
noncomputable def ker {G H : 𝒞} (f : G ⟶ H) : Fiber F G :=
  F.invImage f ⊥

/-- The image $\mathsf{Im}\, f = f(1_G)$ of a morphism `f : G ⟶ H`. -/
noncomputable def im {G H : 𝒞} (f : G ⟶ H) : Fiber F H :=
  F.dirImage f ⊤

lemma ker_def {G H : 𝒞} (f : G ⟶ H) : F.ker f = F.invImage f ⊥ := rfl

lemma im_def {G H : 𝒞} (f : G ⟶ H) : F.im f = F.dirImage f ⊤ := rfl

@[simp]
lemma dirImage_bot {G H : 𝒞} (f : G ⟶ H) : F.dirImage f ⊥ = ⊥ :=
  (F.galoisConnection_dirImage_invImage f).l_bot

@[simp]
lemma invImage_top {G H : 𝒞} (f : G ⟶ H) : F.invImage f ⊤ = ⊤ :=
  (F.galoisConnection_dirImage_invImage f).u_top

lemma dirImage_sup {G H : 𝒞} (f : G ⟶ H) (X₁ X₂ : Fiber F G) :
    F.dirImage f (X₁ ⊔ X₂) = F.dirImage f X₁ ⊔ F.dirImage f X₂ :=
  (F.galoisConnection_dirImage_invImage f).l_sup

lemma invImage_inf {G H : 𝒞} (f : G ⟶ H) (Y₁ Y₂ : Fiber F H) :
    F.invImage f (Y₁ ⊓ Y₂) = F.invImage f Y₁ ⊓ F.invImage f Y₂ :=
  (F.galoisConnection_dirImage_invImage f).u_inf

@[simp]
lemma ker_id (G : 𝒞) : F.ker (𝟙 G) = ⊥ := by
  simp [ker_def]

@[simp]
lemma im_id (G : 𝒞) : F.im (𝟙 G) = ⊤ := by
  simp [im_def]

lemma ker_comp {E G H : 𝒞} (g : E ⟶ G) (f : G ⟶ H) :
    F.ker (g ≫ f) = F.invImage g (F.ker f) := by
  simp [ker_def]

lemma im_comp {E G H : 𝒞} (g : E ⟶ G) (f : G ⟶ H) :
    F.im (g ≫ f) = F.dirImage f (F.im g) := by
  simp [im_def]

lemma dirImage_le_im {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) :
    F.dirImage f X ≤ F.im f :=
  F.dirImage_mono f le_top

lemma ker_le_invImage {G H : 𝒞} (f : G ⟶ H) (Y : Fiber F H) :
    F.ker f ≤ F.invImage f Y :=
  F.invImage_mono f bot_le

lemma dirImage_eq_bot_iff_le_ker {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) :
    F.dirImage f X = ⊥ ↔ X ≤ F.ker f := by
  rw [← le_bot_iff, F.galoisConnection_dirImage_invImage f, ker_def]

lemma im_le_iff_invImage_eq_top {G H : 𝒞} (f : G ⟶ H) (Y : Fiber F H) :
    F.im f ≤ Y ↔ F.invImage f Y = ⊤ := by
  rw [← top_le_iff, ← F.galoisConnection_dirImage_invImage f, im_def]

/-- A subgroup `X : Fiber F G` is *normal* if it is the kernel of some morphism out of `G`. -/
def IsNormal {G : 𝒞} (X : Fiber F G) : Prop :=
  ∃ (H : 𝒞) (f : G ⟶ H), F.ker f = X

/-- A subgroup `X : Fiber F G` is *conormal* if it is the image of some morphism into `G`. -/
def IsConormal {G : 𝒞} (X : Fiber F G) : Prop :=
  ∃ (D : 𝒞) (f : D ⟶ G), F.im f = X

lemma isNormal_def {G : 𝒞} (X : Fiber F G) :
    F.IsNormal X = ∃ (H : 𝒞) (f : G ⟶ H), F.ker f = X := rfl

lemma isConormal_def {G : 𝒞} (X : Fiber F G) :
    F.IsConormal X = ∃ (D : 𝒞) (f : D ⟶ G), F.im f = X := rfl

lemma isNormal_ker {G H : 𝒞} (f : G ⟶ H) : F.IsNormal (F.ker f) :=
  ⟨H, f, rfl⟩

lemma isConormal_im {G H : 𝒞} (f : G ⟶ H) : F.IsConormal (F.im f) :=
  ⟨G, f, rfl⟩

lemma isNormal_bot (G : 𝒞) : F.IsNormal (⊥ : Fiber F G) :=
  ⟨G, 𝟙 G, F.ker_id G⟩

lemma isConormal_top (G : 𝒞) : F.IsConormal (⊤ : Fiber F G) :=
  ⟨G, 𝟙 G, F.im_id G⟩

/-- Inverse image preserves normal subgroups. -/
lemma IsNormal.invImage {G H : 𝒞} (f : G ⟶ H) {Y : Fiber F H} (hY : F.IsNormal Y) :
    F.IsNormal (F.invImage f Y) := by
  obtain ⟨E, g, rfl⟩ := hY
  exact ⟨E, f ≫ g, F.ker_comp f g⟩

/-- Direct image preserves conormal subgroups. -/
lemma IsConormal.dirImage {G H : 𝒞} (f : G ⟶ H) {X : Fiber F G} (hX : F.IsConormal X) :
    F.IsConormal (F.dirImage f X) := by
  obtain ⟨D, g, rfl⟩ := hX
  exact ⟨D, g ≫ f, F.im_comp g f⟩

/-- A form `F : 𝒳 ⥤ 𝒞` satisfies Axiom (A) (`IsModularForm`) if
`invImage f (dirImage f X) = X ⊔ ker f` and `dirImage f (invImage f Y) = Y ⊓ im f` for every `f`. -/
class IsModularForm (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]
    [F.IsBoundedLatticeFibers] : Prop where
  /-- Inverse image of direct image equals join with the kernel. -/
  invImage_dirImage : ∀ {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G),
    F.invImage f (F.dirImage f X) = X ⊔ F.ker f
  /-- Direct image of inverse image equals meet with the image. -/
  dirImage_invImage : ∀ {G H : 𝒞} (f : G ⟶ H) (Y : Fiber F H),
    F.dirImage f (F.invImage f Y) = Y ⊓ F.im f

@[simp]
lemma invImage_dirImage [F.IsModularForm] {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) :
    F.invImage f (F.dirImage f X) = X ⊔ F.ker f :=
  IsModularForm.invImage_dirImage f X

@[simp]
lemma dirImage_invImage [F.IsModularForm] {G H : 𝒞} (f : G ⟶ H) (Y : Fiber F H) :
    F.dirImage f (F.invImage f Y) = Y ⊓ F.im f :=
  IsModularForm.dirImage_invImage f Y

end KernelsImagesAndModularForm

section EmbeddingsProjectionsAndNoetherianForm

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]

/-- `F.IsEmbedAt X ι` means `ι : D ⟶ G` is an embedding associated to the subgroup `X : Fiber F G`:
`F.im ι ≤ X` and every `f : H ⟶ G` with `F.im f ≤ X` factors uniquely through `ι`. -/
def IsEmbedAt {G D : 𝒞} (X : Fiber F G) (ι : D ⟶ G) : Prop :=
  F.im ι ≤ X ∧ ∀ ⦃H : 𝒞⦄ (f : H ⟶ G), F.im f ≤ X → ∃! f' : H ⟶ D, f' ≫ ι = f

/-- `F.IsProjAt X π` means `π : G ⟶ Q` is a projection associated to the subgroup `X : Fiber F G`:
`X ≤ F.ker π` and every `h : G ⟶ E` with `X ≤ F.ker h` factors uniquely through `π`. -/
def IsProjAt {G Q : 𝒞} (X : Fiber F G) (π : G ⟶ Q) : Prop :=
  X ≤ F.ker π ∧ ∀ ⦃E : 𝒞⦄ (h : G ⟶ E), X ≤ F.ker h → ∃! h' : Q ⟶ E, π ≫ h' = h

/-- `F.IsEmbed ι` holds when `ι : D ⟶ G` is an embedding associated to its own image `F.im ι`. -/
def IsEmbed {D G : 𝒞} (ι : D ⟶ G) : Prop :=
  F.IsEmbedAt (F.im ι) ι

/-- `F.IsProj π` holds when `π : G ⟶ Q` is a projection associated to its own kernel `F.ker π`. -/
def IsProj {G Q : 𝒞} (π : G ⟶ Q) : Prop :=
  F.IsProjAt (F.ker π) π

lemma isEmbedAt_def {G D : 𝒞} (X : Fiber F G) (ι : D ⟶ G) :
    F.IsEmbedAt X ι =
      (F.im ι ≤ X ∧ ∀ ⦃H : 𝒞⦄ (f : H ⟶ G), F.im f ≤ X → ∃! f' : H ⟶ D, f' ≫ ι = f) := rfl

lemma isProjAt_def {G Q : 𝒞} (X : Fiber F G) (π : G ⟶ Q) :
    F.IsProjAt X π =
      (X ≤ F.ker π ∧ ∀ ⦃E : 𝒞⦄ (h : G ⟶ E), X ≤ F.ker h → ∃! h' : Q ⟶ E, π ≫ h' = h) := rfl

lemma isEmbed_def {D G : 𝒞} (ι : D ⟶ G) : F.IsEmbed ι = F.IsEmbedAt (F.im ι) ι := rfl

lemma isProj_def {G Q : 𝒞} (π : G ⟶ Q) : F.IsProj π = F.IsProjAt (F.ker π) π := rfl

/-- Any embedding associated to a subgroup `X` is an embedding associated to its own image. -/
lemma IsEmbedAt.isEmbed {G D : 𝒞} {X : Fiber F G} {ι : D ⟶ G} (h : F.IsEmbedAt X ι) :
    F.IsEmbed ι :=
  ⟨le_rfl, fun _ f hf ↦ h.2 f (hf.trans h.1)⟩

/-- Any projection associated to a subgroup `X` is a projection associated to its own kernel. -/
lemma IsProjAt.isProj {G Q : 𝒞} {X : Fiber F G} {π : G ⟶ Q} (h : F.IsProjAt X π) :
    F.IsProj π :=
  ⟨le_rfl, fun _ f hf ↦ h.2 f (h.1.trans hf)⟩

/-- An embedding associated to a conormal subgroup has image equal to that subgroup. -/
lemma IsEmbedAt.im_eq {G D : 𝒞} {X : Fiber F G} {ι : D ⟶ G}
    (hι : F.IsEmbedAt X ι) (hX : F.IsConormal X) : F.im ι = X := by
  obtain ⟨H, f, rfl⟩ := hX
  obtain ⟨f', hf', _⟩ := hι.2 f le_rfl
  refine le_antisymm hι.1 ?_
  rw [← hf', F.im_comp]
  exact F.dirImage_le_im ι (F.im f')

/-- A projection associated to a normal subgroup has kernel equal to that subgroup. -/
lemma IsProjAt.ker_eq {G Q : 𝒞} {X : Fiber F G} {π : G ⟶ Q}
    (hπ : F.IsProjAt X π) (hX : F.IsNormal X) : F.ker π = X := by
  obtain ⟨E, h, rfl⟩ := hX
  obtain ⟨h', hh', _⟩ := hπ.2 h le_rfl
  refine le_antisymm ?_ hπ.1
  rw [← hh', F.ker_comp]
  exact F.ker_le_invImage π (F.ker h')

/-- The identity `𝟙 G` is an embedding associated to `⊤ : Fiber F G`. -/
lemma isEmbedAt_id_top (G : 𝒞) : F.IsEmbedAt (⊤ : Fiber F G) (𝟙 G) :=
  ⟨le_top, fun _ f _ ↦ ⟨f, Category.comp_id f, fun _ hg ↦ hg ▸ (Category.comp_id _).symm⟩⟩

/-- The identity `𝟙 G` is a projection associated to `⊥ : Fiber F G`. -/
lemma isProjAt_id_bot (G : 𝒞) : F.IsProjAt (⊥ : Fiber F G) (𝟙 G) :=
  ⟨bot_le, fun _ h _ ↦ ⟨h, Category.id_comp h, fun _ hg ↦ hg ▸ (Category.id_comp _).symm⟩⟩

/-- Any embedding associated to a subgroup is a monomorphism in `𝒞`. -/
lemma IsEmbedAt.mono {G D : 𝒞} {X : Fiber F G} {ι : D ⟶ G} (hι : F.IsEmbedAt X ι) : Mono ι where
  right_cancellation {H} a b hab := by
    have ha : F.im (a ≫ ι) ≤ X := by
      rw [F.im_comp]
      exact (F.dirImage_le_im ι _).trans hι.1
    obtain ⟨_, _, hu⟩ := hι.2 (a ≫ ι) ha
    exact (hu a rfl).trans (hu b hab.symm).symm

/-- Any projection associated to a subgroup is an epimorphism in `𝒞`. -/
lemma IsProjAt.epi {G Q : 𝒞} {X : Fiber F G} {π : G ⟶ Q} (hπ : F.IsProjAt X π) : Epi π where
  left_cancellation {E} a b hab := by
    have ha : X ≤ F.ker (π ≫ a) := by
      rw [F.ker_comp]
      exact hπ.1.trans (F.ker_le_invImage π _)
    obtain ⟨_, _, hu⟩ := hπ.2 (π ≫ a) ha
    exact (hu a rfl).trans (hu b hab.symm).symm

/-- Any two embeddings associated to the same subgroup `X` are canonically isomorphic over `G`. -/
noncomputable def IsEmbedAt.uniqueIso {G D₁ D₂ : 𝒞} {X : Fiber F G} {ι₁ : D₁ ⟶ G} {ι₂ : D₂ ⟶ G}
    (h₁ : F.IsEmbedAt X ι₁) (h₂ : F.IsEmbedAt X ι₂) : D₁ ≅ D₂ := by
  have : Mono ι₁ := h₁.mono
  have : Mono ι₂ := h₂.mono
  exact {
    hom := (h₂.2 ι₁ h₁.1).choose
    inv := (h₁.2 ι₂ h₂.1).choose
    hom_inv_id := by
      rw [← cancel_mono ι₁, Category.assoc, (h₁.2 ι₂ h₂.1).choose_spec.1,
        (h₂.2 ι₁ h₁.1).choose_spec.1, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono ι₂, Category.assoc, (h₂.2 ι₁ h₁.1).choose_spec.1,
        (h₁.2 ι₂ h₂.1).choose_spec.1, Category.id_comp]
  }

@[simp]
lemma IsEmbedAt.uniqueIso_hom_comp {G D₁ D₂ : 𝒞} {X : Fiber F G} {ι₁ : D₁ ⟶ G} {ι₂ : D₂ ⟶ G}
    (h₁ : F.IsEmbedAt X ι₁) (h₂ : F.IsEmbedAt X ι₂) :
    (IsEmbedAt.uniqueIso F h₁ h₂).hom ≫ ι₂ = ι₁ :=
  (h₂.2 ι₁ h₁.1).choose_spec.1

/-- Any two projections associated to the same subgroup `X` are canonically isomorphic under `G`. -/
noncomputable def IsProjAt.uniqueIso {G Q₁ Q₂ : 𝒞} {X : Fiber F G} {π₁ : G ⟶ Q₁} {π₂ : G ⟶ Q₂}
    (h₁ : F.IsProjAt X π₁) (h₂ : F.IsProjAt X π₂) : Q₁ ≅ Q₂ := by
  have : Epi π₁ := h₁.epi
  have : Epi π₂ := h₂.epi
  exact {
    hom := (h₁.2 π₂ h₂.1).choose
    inv := (h₂.2 π₁ h₁.1).choose
    hom_inv_id := by
      rw [← cancel_epi π₁, ← Category.assoc, (h₁.2 π₂ h₂.1).choose_spec.1,
        (h₂.2 π₁ h₁.1).choose_spec.1, Category.comp_id]
    inv_hom_id := by
      rw [← cancel_epi π₂, ← Category.assoc, (h₂.2 π₁ h₁.1).choose_spec.1,
        (h₁.2 π₂ h₂.1).choose_spec.1, Category.comp_id]
  }

@[simp]
lemma IsProjAt.comp_uniqueIso_hom {G Q₁ Q₂ : 𝒞} {X : Fiber F G} {π₁ : G ⟶ Q₁} {π₂ : G ⟶ Q₂}
    (h₁ : F.IsProjAt X π₁) (h₂ : F.IsProjAt X π₂) :
    π₁ ≫ (IsProjAt.uniqueIso F h₁ h₂).hom = π₂ :=
  (h₁.2 π₂ h₂.1).choose_spec.1

/-- A modular Galois form `F : 𝒳 ⥤ 𝒞` is a *noetherian form* (`IsNoetherianForm`) if it satisfies
Axiom (F) (every morphism factors as projection, isomorphism, embedding) and Axiom (B) (normal
subgroups are closed under binary joins and conormal subgroups are closed under binary meets). -/
class IsNoetherianForm (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]
    [F.IsBoundedLatticeFibers] [F.IsModularForm] : Prop where
  /-- Axiom (F): every morphism factors through a projection associated to its kernel, an
  isomorphism, and an embedding associated to its image. -/
  exists_factorization : ∀ {G H : 𝒞} (f : G ⟶ H),
    ∃ (Q I : 𝒞) (π : G ⟶ Q) (h : Q ≅ I) (ι : I ⟶ H),
      F.IsProjAt (F.ker f) π ∧ F.IsEmbedAt (F.im f) ι ∧ π ≫ h.hom ≫ ι = f
  /-- Axiom (B), first half: the join of two normal subgroups is normal. -/
  isNormal_sup : ∀ {G : 𝒞} {X Y : Fiber F G},
    F.IsNormal X → F.IsNormal Y → F.IsNormal (X ⊔ Y)
  /-- Axiom (B), second half: the meet of two conormal subgroups is conormal. -/
  isConormal_inf : ∀ {G : 𝒞} {X Y : Fiber F G},
    F.IsConormal X → F.IsConormal Y → F.IsConormal (X ⊓ Y)

end EmbeddingsProjectionsAndNoetherianForm

section FunctorialDuality

open Opposite

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]

/-- Map a subgroup `X : Fiber F G` to the corresponding subgroup in `Fiber F.op (op G)`. -/
def fiberToOp {F : 𝒳 ⥤ 𝒞} {G : 𝒞} (X : Fiber F G) : Fiber F.op (op G) :=
  ⟨op X.val, congrArg op X.property⟩

/-- Map a subgroup `X : Fiber F.op (op G)` back to `Fiber F G`. -/
def fiberOfOp {F : 𝒳 ⥤ 𝒞} {G : 𝒞} (X : Fiber F.op (op G)) : Fiber F G :=
  ⟨X.val.unop, congrArg unop X.property⟩

@[simp]
lemma fiberOfOp_fiberToOp {F : 𝒳 ⥤ 𝒞} {G : 𝒞} (X : Fiber F G) :
    fiberOfOp (fiberToOp X) = X := rfl

@[simp]
lemma fiberToOp_fiberOfOp {F : 𝒳 ⥤ 𝒞} {G : 𝒞} (X : Fiber F.op (op G)) :
    fiberToOp (fiberOfOp X) = X := rfl

lemma fiberToOp_injective {F : 𝒳 ⥤ 𝒞} {G : 𝒞} :
    Function.Injective (fiberToOp (F := F) (G := G)) :=
  fun _ _ h ↦ congrArg fiberOfOp h

lemma fiberOfOp_injective {F : 𝒳 ⥤ 𝒞} {G : 𝒞} :
    Function.Injective (fiberOfOp (F := F) (G := G)) :=
  fun _ _ h ↦ congrArg fiberToOp h

/-- Functorial duality for `SubRel`:
$X \subseteq_{f^{\mathrm{op}}} Y \iff Y^{\mathrm{op}} \subseteq_f X^{\mathrm{op}}$. -/
lemma subRel_op_iff (F : 𝒳 ⥤ 𝒞) {G H : 𝒞} (f : H ⟶ G)
    (X : Fiber F.op (op G)) (Y : Fiber F.op (op H)) :
    F.op.SubRel f.op X Y ↔ F.SubRel f (fiberOfOp Y) (fiberOfOp X) := by
  constructor
  · rintro ⟨φ, hφ⟩
    rcases X with ⟨⟨x⟩, hx⟩
    rcases Y with ⟨⟨y⟩, hy⟩
    dsimp only [fiberOfOp]
    have hx' : F.obj x = G := congrArg unop hx
    have hy' : F.obj y = H := congrArg unop hy
    refine ⟨φ.unop, IsHomLift.of_commsq F f φ.unop hy' hx' ?_⟩
    have hfac := IsHomLift.eq_of_isHomLift F.op (eqToHom hx ≫ f.op ≫ eqToHom hy.symm) φ
    have hunop := congrArg Quiver.Hom.unop hfac
    dsimp only [Functor.op_map, unop_comp, Quiver.Hom.unop_op] at hunop
    rw [Category.assoc] at hunop
    have h1 : (eqToHom hy.symm).unop = eqToHom hy' := by subst hy'; rfl
    have h2 : (eqToHom hx).unop = eqToHom hx'.symm := by subst hx'; rfl
    rw [h1, h2] at hunop
    subst hx' hy'
    simpa using hunop.symm
  · rintro ⟨φ, hφ⟩
    rcases X with ⟨⟨x⟩, hx⟩
    rcases Y with ⟨⟨y⟩, hy⟩
    dsimp only [fiberOfOp] at φ hφ
    have hx' : F.obj x = G := congrArg unop hx
    have hy' : F.obj y = H := congrArg unop hy
    refine ⟨φ.op, IsHomLift.of_commsq F.op f.op φ.op hx hy ?_⟩
    have hfac := IsHomLift.eq_of_isHomLift F (eqToHom hy' ≫ f ≫ eqToHom hx'.symm) φ
    have hop := congrArg Quiver.Hom.op hfac
    dsimp only [op_comp] at hop
    subst hx' hy'
    change (F.map φ).op ≫ eqToHom hy = eqToHom hx ≫ f.op
    have hy0 : hy = rfl := Subsingleton.elim _ _
    have hx0 : hx = rfl := Subsingleton.elim _ _
    rw [hy0, hx0]
    simpa using hop.symm

/-- The opposite functor `F.op` of an amnestic faithful functor is amnestic. -/
instance instIsAmnesticOp (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] : F.op.IsAmnestic := by
  refine IsAmnestic.of_faithful fun {G'} {X Y} ⟨e⟩ ↦ ?_
  have hXY : F.SubRel (𝟙 G'.unop) (fiberOfOp Y) (fiberOfOp X) :=
    (subRel_op_iff F (𝟙 G'.unop) X Y).1 ⟨e.hom.val, e.hom.property⟩
  have hYX : F.SubRel (𝟙 G'.unop) (fiberOfOp X) (fiberOfOp Y) :=
    (subRel_op_iff F (𝟙 G'.unop) Y X).1 ⟨e.inv.val, e.inv.property⟩
  exact fiberOfOp_injective (le_antisymm (SubRel.le_of_id hYX) (SubRel.le_of_id hXY))

/-- Order isomorphism `Fiber F.op (op G) ≃o (Fiber F G)ᵒᵈ` induced by functorial duality. -/
def fiberOpOrderIso (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] (G : 𝒞) :
    Fiber F.op (op G) ≃o (Fiber F G)ᵒᵈ where
  toFun X := OrderDual.toDual (fiberOfOp X)
  invFun X := fiberToOp (OrderDual.ofDual X)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {X Y} := by
    change F.SubRel (𝟙 G) (fiberOfOp Y) (fiberOfOp X) ↔ F.op.SubRel (𝟙 (op G)) X Y
    exact (subRel_op_iff F (𝟙 G) X Y).symm

private lemma op_fiber_le_iff {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic] {G' : 𝒞ᵒᵖ}
    {X Y : Fiber F.op G'} :
    X ≤ Y ↔ fiberOfOp Y ≤ fiberOfOp X :=
  ⟨fun h ↦ (subRel_op_iff F (𝟙 G'.unop) X Y).1 h,
   fun h ↦ (subRel_op_iff F (𝟙 G'.unop) X Y).2 h⟩

/-- Axiom (D) (`IsGaloisForm`) is self-dual under passing to `F.op`. -/
instance instIsGaloisFormOp (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] :
    F.op.IsGaloisForm where
  exists_galois {G' H'} f := by
    refine ⟨fun X ↦ fiberToOp (F.invImage f.unop (fiberOfOp X)),
      fun Y ↦ fiberToOp (F.dirImage f.unop (fiberOfOp Y)), ?_, ?_⟩
    · intro X Y
      rw [op_fiber_le_iff, fiberOfOp_fiberToOp, ← f.op_unop, subRel_op_iff]
      exact F.le_invImage_iff
    · intro X Y
      rw [← f.op_unop, subRel_op_iff, op_fiber_le_iff, fiberOfOp_fiberToOp]
      exact F.dirImage_le_iff.symm
  exists_subRel_mid {E' G' H'} g f W Y hWY := by
    rw [← (g ≫ f).op_unop, subRel_op_iff, unop_comp] at hWY
    obtain ⟨X, hYX, hXW⟩ := IsGaloisForm.exists_subRel_mid f.unop g.unop
      (fiberOfOp Y) (fiberOfOp W) hWY
    refine ⟨fiberToOp X, ?_, ?_⟩
    · rw [← g.op_unop, subRel_op_iff, fiberOfOp_fiberToOp]
      exact hXW
    · rw [← f.op_unop, subRel_op_iff, fiberOfOp_fiberToOp]
      exact hYX

lemma dirImage_op (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]
    {G H : 𝒞} (f : H ⟶ G) (X : Fiber F G) :
    F.op.dirImage f.op (fiberToOp X) = fiberToOp (F.invImage f X) := by
  have hd := F.op.dirImage_unique f.op (fun A ↦ fiberToOp (F.invImage f (fiberOfOp A))) ?_
  · exact congrFun hd.symm (fiberToOp X)
  · intro A B
    rw [op_fiber_le_iff, fiberOfOp_fiberToOp, subRel_op_iff]
    exact F.le_invImage_iff

lemma invImage_op (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]
    {G H : 𝒞} (f : H ⟶ G) (Y : Fiber F H) :
    F.op.invImage f.op (fiberToOp Y) = fiberToOp (F.dirImage f Y) := by
  have hu := F.op.invImage_unique f.op (fun B ↦ fiberToOp (F.dirImage f (fiberOfOp B))) ?_
  · exact congrFun hu.symm (fiberToOp Y)
  · intro A B
    rw [subRel_op_iff, op_fiber_le_iff, fiberOfOp_fiberToOp]
    exact F.dirImage_le_iff.symm

/-- Bounded lattice fibers (`IsBoundedLatticeFibers`) are self-dual under passing to `F.op`. -/
instance instIsBoundedLatticeFibersOp (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic]
    [F.IsBoundedLatticeFibers] : F.op.IsBoundedLatticeFibers where
  exists_bot G' := ⟨fiberToOp (⊤ : Fiber F G'.unop), fun X ↦ by
    rw [op_fiber_le_iff, fiberOfOp_fiberToOp]
    exact le_top⟩
  exists_top G' := ⟨fiberToOp (⊥ : Fiber F G'.unop), fun X ↦ by
    rw [op_fiber_le_iff, fiberOfOp_fiberToOp]
    exact bot_le⟩
  exists_inf {G'} X Y := ⟨fiberToOp (fiberOfOp X ⊔ fiberOfOp Y),
    by rw [op_fiber_le_iff, fiberOfOp_fiberToOp]; exact le_sup_left,
    by rw [op_fiber_le_iff, fiberOfOp_fiberToOp]; exact le_sup_right,
    fun Z hZX hZY ↦ by
      rw [op_fiber_le_iff, fiberOfOp_fiberToOp]
      exact sup_le (op_fiber_le_iff.1 hZX) (op_fiber_le_iff.1 hZY)⟩
  exists_sup {G'} X Y := ⟨fiberToOp (fiberOfOp X ⊓ fiberOfOp Y),
    by rw [op_fiber_le_iff, fiberOfOp_fiberToOp]; exact inf_le_left,
    by rw [op_fiber_le_iff, fiberOfOp_fiberToOp]; exact inf_le_right,
    fun Z hXZ hYZ ↦ by
      rw [op_fiber_le_iff, fiberOfOp_fiberToOp]
      exact le_inf (op_fiber_le_iff.1 hXZ) (op_fiber_le_iff.1 hYZ)⟩

section DualLatticeOps

variable (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsBoundedLatticeFibers]

@[simp]
lemma fiberOpOrderIso_bot (G : 𝒞) :
    fiberOpOrderIso F G ⊥ = OrderDual.toDual (⊤ : Fiber F G) :=
  (fiberOpOrderIso F G).map_bot

@[simp]
lemma fiberOpOrderIso_top (G : 𝒞) :
    fiberOpOrderIso F G ⊤ = OrderDual.toDual (⊥ : Fiber F G) :=
  (fiberOpOrderIso F G).map_top

@[simp]
lemma fiberToOp_top (G : 𝒞) : fiberToOp (⊤ : Fiber F G) = (⊥ : Fiber F.op (op G)) :=
  (fiberOpOrderIso F G).injective (fiberOpOrderIso_bot F G).symm

@[simp]
lemma fiberToOp_bot (G : 𝒞) : fiberToOp (⊥ : Fiber F G) = (⊤ : Fiber F.op (op G)) :=
  (fiberOpOrderIso F G).injective (fiberOpOrderIso_top F G).symm

@[simp]
lemma fiberToOp_inf (G : 𝒞) (X Y : Fiber F G) :
    fiberToOp (X ⊓ Y) = fiberToOp X ⊔ fiberToOp Y := by
  apply (fiberOpOrderIso F G).injective
  have h := (fiberOpOrderIso F G).map_sup (fiberToOp X) (fiberToOp Y)
  exact h.symm

@[simp]
lemma fiberToOp_sup (G : 𝒞) (X Y : Fiber F G) :
    fiberToOp (X ⊔ Y) = fiberToOp X ⊓ fiberToOp Y := by
  apply (fiberOpOrderIso F G).injective
  have h := (fiberOpOrderIso F G).map_inf (fiberToOp X) (fiberToOp Y)
  exact h.symm

@[simp]
lemma fiberOfOp_bot (G : 𝒞) : fiberOfOp (⊥ : Fiber F.op (op G)) = (⊤ : Fiber F G) := by
  rw [← fiberToOp_top, fiberOfOp_fiberToOp]

@[simp]
lemma fiberOfOp_top (G : 𝒞) : fiberOfOp (⊤ : Fiber F.op (op G)) = (⊥ : Fiber F G) := by
  rw [← fiberToOp_bot, fiberOfOp_fiberToOp]

@[simp]
lemma fiberOfOp_inf (G : 𝒞) (X Y : Fiber F.op (op G)) :
    fiberOfOp (X ⊓ Y) = fiberOfOp X ⊔ fiberOfOp Y := by
  have h := fiberToOp_sup F G (fiberOfOp X) (fiberOfOp Y)
  rw [fiberToOp_fiberOfOp, fiberToOp_fiberOfOp] at h
  rw [← h, fiberOfOp_fiberToOp]

@[simp]
lemma fiberOfOp_sup (G : 𝒞) (X Y : Fiber F.op (op G)) :
    fiberOfOp (X ⊔ Y) = fiberOfOp X ⊓ fiberOfOp Y := by
  have h := fiberToOp_inf F G (fiberOfOp X) (fiberOfOp Y)
  rw [fiberToOp_fiberOfOp, fiberToOp_fiberOfOp] at h
  rw [← h, fiberOfOp_fiberToOp]

end DualLatticeOps

section DualNoetherian

variable (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]

@[simp]
lemma ker_op {G H : 𝒞} (f : H ⟶ G) :
    F.op.ker f.op = fiberToOp (F.im f) := by
  rw [ker_def, ← fiberToOp_top, invImage_op, im_def]

@[simp]
lemma im_op {G H : 𝒞} (f : H ⟶ G) :
    F.op.im f.op = fiberToOp (F.ker f) := by
  rw [im_def, ← fiberToOp_bot, dirImage_op, ker_def]

@[simp]
lemma isNormal_op_iff {G : 𝒞} (X : Fiber F G) :
    F.op.IsNormal (fiberToOp X) ↔ F.IsConormal X := by
  constructor
  · rintro ⟨H', f', hf'⟩
    refine ⟨H'.unop, f'.unop, ?_⟩
    rw [← f'.op_unop, ker_op] at hf'
    exact fiberToOp_injective hf'
  · rintro ⟨D, f, rfl⟩
    exact ⟨op D, f.op, ker_op F f⟩

@[simp]
lemma isConormal_op_iff {G : 𝒞} (X : Fiber F G) :
    F.op.IsConormal (fiberToOp X) ↔ F.IsNormal X := by
  constructor
  · rintro ⟨D', f', hf'⟩
    refine ⟨D'.unop, f'.unop, ?_⟩
    rw [← f'.op_unop, im_op] at hf'
    exact fiberToOp_injective hf'
  · rintro ⟨H, f, rfl⟩
    exact ⟨op H, f.op, im_op F f⟩

/-- Axiom (A) (`IsModularForm`) is self-dual under passing to `F.op`. -/
instance instIsModularFormOp [F.IsModularForm] : F.op.IsModularForm where
  invImage_dirImage {G' H'} f' X := by
    rw [← fiberToOp_fiberOfOp X, ← f'.op_unop, dirImage_op, invImage_op,
      dirImage_invImage, fiberToOp_inf, fiberToOp_fiberOfOp, ker_op]
  dirImage_invImage {G' H'} f' Y := by
    rw [← fiberToOp_fiberOfOp Y, ← f'.op_unop, invImage_op, dirImage_op,
      invImage_dirImage, fiberToOp_sup, fiberToOp_fiberOfOp, im_op]

@[simp]
lemma isEmbedAt_op_iff {G D : 𝒞} (X : Fiber F G) (π : G ⟶ D) :
    F.op.IsEmbedAt (fiberToOp X) π.op ↔ F.IsProjAt X π := by
  constructor
  · rintro ⟨him, huniv⟩
    refine ⟨?_, fun E h hk ↦ ?_⟩
    · rw [im_op] at him
      exact (fiberOpOrderIso F G).le_iff_le.2 him
    · have hk' : F.op.im h.op ≤ fiberToOp X := by
        rw [im_op]
        exact (fiberOpOrderIso F G).le_iff_le.1 hk
      obtain ⟨h', hh', hu⟩ := huniv h.op hk'
      refine ⟨h'.unop, Quiver.Hom.op_inj (by simpa [op_comp] using hh'), fun k hk_eq ↦ ?_⟩
      exact congrArg Quiver.Hom.unop (hu k.op (by simp only [← op_comp, hk_eq]))
  · rintro ⟨hker, huniv⟩
    refine ⟨?_, fun H' f' hf' ↦ ?_⟩
    · rw [im_op]
      exact (fiberOpOrderIso F G).le_iff_le.1 hker
    · have hf : X ≤ F.ker f'.unop := by
        rw [← f'.op_unop, im_op] at hf'
        exact (fiberOpOrderIso F G).le_iff_le.2 hf'
      obtain ⟨h', hh', hu⟩ := huniv f'.unop hf
      refine ⟨h'.op, Quiver.Hom.unop_inj (by simpa [unop_comp] using hh'), fun k hk_eq ↦ ?_⟩
      have hk_unop : π ≫ k.unop = f'.unop := by
        have := congrArg Quiver.Hom.unop hk_eq
        simpa [unop_comp] using this
      exact congrArg Quiver.Hom.op (hu k.unop hk_unop)

@[simp]
lemma isProjAt_op_iff {G Q : 𝒞} (X : Fiber F G) (ι : Q ⟶ G) :
    F.op.IsProjAt (fiberToOp X) ι.op ↔ F.IsEmbedAt X ι := by
  constructor
  · rintro ⟨hker, huniv⟩
    refine ⟨?_, fun H f hf ↦ ?_⟩
    · rw [ker_op] at hker
      exact (fiberOpOrderIso F G).le_iff_le.2 hker
    · have hf' : fiberToOp X ≤ F.op.ker f.op := by
        rw [ker_op]
        exact (fiberOpOrderIso F G).le_iff_le.1 hf
      obtain ⟨f', hf', hu⟩ := huniv f.op hf'
      refine ⟨f'.unop, Quiver.Hom.op_inj (by simpa [op_comp] using hf'), fun k hk_eq ↦ ?_⟩
      exact congrArg Quiver.Hom.unop (hu k.op (by simp only [← op_comp, hk_eq]))
  · rintro ⟨him, huniv⟩
    refine ⟨?_, fun E' h' hh' ↦ ?_⟩
    · rw [ker_op]
      exact (fiberOpOrderIso F G).le_iff_le.1 him
    · have hh : F.im h'.unop ≤ X := by
        rw [← h'.op_unop, ker_op] at hh'
        exact (fiberOpOrderIso F G).le_iff_le.2 hh'
      obtain ⟨f', hf', hu⟩ := huniv h'.unop hh
      refine ⟨f'.op, Quiver.Hom.unop_inj (by simpa [unop_comp] using hf'), fun k hk_eq ↦ ?_⟩
      have hk_unop : k.unop ≫ ι = h'.unop := by
        have := congrArg Quiver.Hom.unop hk_eq
        simpa [unop_comp] using this
      exact congrArg Quiver.Hom.op (hu k.unop hk_unop)

@[simp]
lemma isEmbed_op_iff {G D : 𝒞} (π : G ⟶ D) :
    F.op.IsEmbed π.op ↔ F.IsProj π := by
  rw [isEmbed_def, im_op, isEmbedAt_op_iff, isProj_def]

@[simp]
lemma isProj_op_iff {G Q : 𝒞} (ι : Q ⟶ G) :
    F.op.IsProj ι.op ↔ F.IsEmbed ι := by
  rw [isProj_def, ker_op, isProjAt_op_iff, isEmbed_def]

/-- A functor `F : 𝒳 ⥤ 𝒞` is a noetherian form if and only if its opposite `F.op` is a
noetherian form (`IsNoetherianForm`). -/
instance instIsNoetherianFormOp [F.IsModularForm] [F.IsNoetherianForm] :
    F.op.IsNoetherianForm where
  exists_factorization {G' H'} f' := by
    obtain ⟨Q, I, π, h, ι, hπ, hι, hfac⟩ := IsNoetherianForm.exists_factorization (F := F) f'.unop
    refine ⟨op I, op Q, ι.op, h.op, π.op, ?_, ?_, ?_⟩
    · rw [← f'.op_unop, ker_op]
      exact (isProjAt_op_iff F (F.im f'.unop) ι).2 hι
    · rw [← f'.op_unop, im_op]
      exact (isEmbedAt_op_iff F (F.ker f'.unop) π).2 hπ
    · simpa [← op_comp, Category.assoc] using congrArg Quiver.Hom.op hfac
  isNormal_sup {G'} X Y hX hY := by
    rw [← fiberToOp_fiberOfOp X, ← fiberToOp_fiberOfOp Y, ← fiberToOp_inf, isNormal_op_iff]
    rw [← fiberToOp_fiberOfOp X, isNormal_op_iff] at hX
    rw [← fiberToOp_fiberOfOp Y, isNormal_op_iff] at hY
    exact IsNoetherianForm.isConormal_inf hX hY
  isConormal_inf {G'} X Y hX hY := by
    rw [← fiberToOp_fiberOfOp X, ← fiberToOp_fiberOfOp Y, ← fiberToOp_sup, isConormal_op_iff]
    rw [← fiberToOp_fiberOfOp X, isConormal_op_iff] at hX
    rw [← fiberToOp_fiberOfOp Y, isConormal_op_iff] at hY
    exact IsNoetherianForm.isNormal_sup hX hY

end DualNoetherian

end FunctorialDuality

end Functor

end CategoryTheory
