module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.GroupTheory.Perm.Fin

/-!
# Categories of Points, Split Short Exact Sequences, and Bourn Protomodularity

This module develops categories of points $\mathsf{Pt}_C(B)$, split short exact sequences, Bourn
protomodularity and pointed protomodularity (the Split Short Five Lemma), their equivalence in
pointed categories with kernels and pullbacks, the kernel functor and Bourn--Janelidze internal
action monad $B \flat (-)$ together with its faithful Eilenberg--Moore comparison functor, and
genuine non-abelian instantiations on the category `GrpCat` of groups and semidirect products.

## Main declarations
- `CategoryTheory.PtCat`, `CategoryTheory.PtCat.pullback`, `CategoryTheory.PtCat.zeroEquiv`: the
  category of points over `B`, pullback change of base, and $\mathsf{Pt}_C(0) \simeq C$.
- `CategoryTheory.IsSplitShortExact`, `CategoryTheory.SplitShortExact`: unbundled and bundled split
  short exact sequences and their category.
- `CategoryTheory.IsBournProtomodular`, `CategoryTheory.IsProtomodular`,
  `CategoryTheory.isBournProtomodular_iff_isProtomodular`: Bourn and pointed protomodularity.
- `CategoryTheory.PtCat.kerFunctor`, `CategoryTheory.bFlatMonad`, `CategoryTheory.BFlatAction`,
  `CategoryTheory.PtCat.bFlatComparison`: kernel functor, internal action monad, and comparison.
- `GrpCat.isProtomodular`, `GrpCat.isBournProtomodular`, `GrpCat.semidirectSplitShortExact`:
  non-abelian group protomodularity and semidirect product split extensions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open ZeroObject

namespace CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc

section CategoryOfPoints
variable {C : Type u} [Category.{v} C]

/-- An object of the category of points `PtCat B` over an object `B : C` is a split epimorphism
`(obj, p, s)` over `B` with `s ≫ p = 𝟙 B`. -/
@[ext]
structure PtCat (B : C) where
  /-- The domain object $A$ of the point $(A, p, s)$. -/
  obj : C
  /-- The split epimorphism projection $p : A \to B$. -/
  p : obj ⟶ B
  /-- The section $s : B \to A$ of $p$. -/
  s : B ⟶ obj
  /-- The splitting identity `s ≫ p = 𝟙 B`. -/
  sec : s ≫ p = 𝟙 B := by cat_disch

attribute [reassoc (attr := simp)] PtCat.sec

namespace PtCat
variable {B : C}

/-- A morphism in `PtCat B` from `P` to `Q` is a morphism `P.obj ⟶ Q.obj` in `C` commuting with
both projections and sections. -/
@[ext]
structure Hom (P Q : PtCat B) where
  /-- The underlying morphism $A \to A'$ in $C$. -/
  hom : P.obj ⟶ Q.obj
  /-- Compatibility with projections: `hom ≫ Q.p = P.p`. -/
  w_p : hom ≫ Q.p = P.p := by cat_disch
  /-- Compatibility with sections: `P.s ≫ hom = Q.s`. -/
  w_s : P.s ≫ hom = Q.s := by cat_disch

attribute [reassoc (attr := simp)] Hom.w_p Hom.w_s

variable (B) in
/-- Bundled points over `B` form a category. -/
@[simps]
instance instCategory : Category (PtCat B) where
  Hom := Hom
  id P := ⟨𝟙 P.obj, id_comp P.p, comp_id P.s⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp, by simp⟩

/-- Two morphisms in `PtCat B` are equal if their underlying morphisms in `C` are equal. -/
@[ext] lemma hom_ext {P Q : PtCat B} {f g : P ⟶ Q} (h : f.hom = g.hom) : f = g := Hom.ext h

variable (B) in
/-- The forgetful functor `PtCat B ⥤ C` sending a point `(A, p, s)` to `A`. -/
@[simps]
def forget : PtCat B ⥤ C where
  obj P := P.obj
  map f := f.hom

variable (B) in
/-- The forgetful functor `PtCat.forget B` is faithful. -/
instance instFaithfulForget : (forget B).Faithful := ⟨hom_ext⟩

/-- Construct an isomorphism in `PtCat B` from `e : P.obj ≅ Q.obj` commuting with `p` and `s`. -/
@[simps]
def isoMk {P Q : PtCat B} (e : P.obj ≅ Q.obj) (hp : e.hom ≫ Q.p = P.p := by cat_disch)
    (hs : P.s ≫ e.hom = Q.s := by cat_disch) : P ≅ Q where
  hom := ⟨e.hom, hp, hs⟩
  inv := ⟨e.inv, by rw [Iso.inv_comp_eq, hp], by rw [← hs, assoc, e.hom_inv_id, comp_id]⟩

/-- A morphism `f` in `PtCat B` is an isomorphism whenever `f.hom` is an isomorphism in `C`. -/
lemma isIso_of_isIso_hom {P Q : PtCat B} (f : P ⟶ Q) [IsIso f.hom] : IsIso f :=
  ⟨⟨inv f.hom, by rw [IsIso.inv_comp_eq, f.w_p],
    by rw [← f.w_s, assoc, IsIso.hom_inv_id, comp_id]⟩, hom_ext (by simp), hom_ext (by simp)⟩

/-- `f : P ⟶ Q` in `PtCat B` is an isomorphism if and only if `f.hom` is an isomorphism in `C`. -/
lemma isIso_iff_isIso_hom {P Q : PtCat B} (f : P ⟶ Q) : IsIso f ↔ IsIso f.hom :=
  ⟨fun _ ↦ inferInstanceAs (IsIso ((forget B).map f)), fun _ ↦ isIso_of_isIso_hom f⟩

variable (B) in
/-- The forgetful functor `PtCat.forget B` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget B).ReflectsIsomorphisms :=
  ⟨fun f hf ↦ @isIso_of_isIso_hom _ _ _ _ _ f hf⟩

/-- The pullback change-of-base functor $f^* : \mathsf{Pt}_C(B) \to \mathsf{Pt}_C(E)$ along `f`. -/
@[simps]
noncomputable def pullback {E : C} (f : E ⟶ B) [HasPullbacks C] : PtCat B ⥤ PtCat E where
  obj P := ⟨Limits.pullback P.p f, pullback.snd P.p f,
    pullback.lift (f ≫ P.s) (𝟙 E) (by rw [assoc, P.sec, comp_id, id_comp]),
    pullback.lift_snd _ _ _⟩
  map {P Q} u := ⟨pullback.lift (pullback.fst P.p f ≫ u.hom) (pullback.snd P.p f)
    (by rw [assoc, u.w_p, pullback.condition]), pullback.lift_snd _ _ _,
    pullback.hom_ext (by simp) (by simp)⟩
  map_id _ := hom_ext (pullback.hom_ext (by simp) (by simp))
  map_comp _ _ := hom_ext (pullback.hom_ext (by simp) (by simp))

/-- The inverse functor `C ⥤ PtCat (0 : C)` sending `X` to `(X, 0, 0)` over a zero object. -/
@[simps]
noncomputable def zeroInverse [HasZeroMorphisms C] [HasZeroObject C] : C ⥤ PtCat (0 : C) where
  obj X := ⟨X, 0, 0, by simp⟩
  map f := ⟨f, by simp, by simp⟩

/-- In a pointed category `C`, `PtCat (0 : C)` is equivalent to `C` via `PtCat.forget (0 : C)`. -/
@[simps!]
noncomputable def zeroEquiv [HasZeroMorphisms C] [HasZeroObject C] : PtCat (0 : C) ≌ C where
  functor := PtCat.forget (0 : C)
  inverse := PtCat.zeroInverse
  unitIso :=
    { hom := { app P := ⟨𝟙 P.obj, (isZero_zero C).eq_of_tgt _ _, (isZero_zero C).eq_of_src _ _⟩
               naturality _ _ _ := hom_ext (by dsimp [forget, zeroInverse]; simp) }
      inv := { app P := ⟨𝟙 P.obj, (isZero_zero C).eq_of_tgt _ _, (isZero_zero C).eq_of_src _ _⟩
               naturality _ _ _ := hom_ext (by dsimp [forget, zeroInverse]; simp) }
      hom_inv_id := by ext; dsimp [forget, zeroInverse]; simp
      inv_hom_id := by ext; dsimp [forget, zeroInverse]; simp }
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by dsimp [forget, zeroInverse]; simp

end PtCat
end CategoryOfPoints
section SplitShortExactSequences
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- `(k, f, s)` is split short exact if `k ≫ f = 0`, `k` is a kernel of `f`, and `s ≫ f = 𝟙 B`. -/
def IsSplitShortExact {K A B : C} (k : K ⟶ A) (f : A ⟶ B) (s : B ⟶ A) : Prop :=
  ∃ w : k ≫ f = 0, Nonempty (IsLimit (KernelFork.ofι k w)) ∧ s ≫ f = 𝟙 B

/-- Definitional unfolding of `CategoryTheory.IsSplitShortExact`. -/
@[grind =] lemma isSplitShortExact_iff {K A B : C} (k : K ⟶ A) (f : A ⟶ B) (s : B ⟶ A) :
    IsSplitShortExact k f s ↔
      ∃ w : k ≫ f = 0, Nonempty (IsLimit (KernelFork.ofι k w)) ∧ s ≫ f = 𝟙 B := Iff.rfl

/-- In a split short exact sequence `(k, f, s)`, the composite `k ≫ f` is zero. -/
@[reassoc] lemma IsSplitShortExact.w {K A B : C} {k : K ⟶ A} {f : A ⟶ B} {s : B ⟶ A}
    (h : IsSplitShortExact k f s) : k ≫ f = 0 := h.choose

/-- A choice of limit witness exhibiting `k` as a kernel of `f` in a split short exact sequence. -/
noncomputable def IsSplitShortExact.isKernel {K A B : C} {k : K ⟶ A} {f : A ⟶ B} {s : B ⟶ A}
    (h : IsSplitShortExact k f s) : IsLimit (KernelFork.ofι k h.w) := h.choose_spec.1.some

/-- In a split short exact sequence `(k, f, s)`, `s` is a section of `f`. -/
@[reassoc] lemma IsSplitShortExact.sec {K A B : C} {k : K ⟶ A} {f : A ⟶ B} {s : B ⟶ A}
    (h : IsSplitShortExact k f s) : s ≫ f = 𝟙 B := h.choose_spec.2

variable (C) in
/-- A bundled split short exact sequence $0 \to K \xrightarrow{k} A \rightleftarrows B \to 0$ in a
category `C` with zero morphisms. -/
@[ext]
structure SplitShortExact where
  /-- The kernel object of the split short exact sequence. -/
  {K : C}
  /-- The middle object of the split short exact sequence. -/
  {A : C}
  /-- The quotient object of the split short exact sequence. -/
  {B : C}
  /-- The kernel morphism `K ⟶ A`. -/
  k : K ⟶ A
  /-- The split epimorphism `A ⟶ B`. -/
  f : A ⟶ B
  /-- The splitting section `B ⟶ A`. -/
  s : B ⟶ A
  /-- The zero-composition relation `k ≫ f = 0`. -/
  w : k ≫ f = 0 := by cat_disch
  /-- The morphism `k` is a kernel of `f`. -/
  isKernel : IsLimit (KernelFork.ofι k w)
  /-- The morphism `s` is a section of `f`. -/
  sec : s ≫ f = 𝟙 B := by cat_disch

attribute [reassoc (attr := simp)] SplitShortExact.w SplitShortExact.sec

/-- Every bundled `SplitShortExact` sequence satisfies `IsSplitShortExact`. -/
lemma SplitShortExact.isSplitShortExact (S : SplitShortExact C) :
    IsSplitShortExact S.k S.f S.s := ⟨S.w, ⟨S.isKernel⟩, S.sec⟩

/-- Extract a bundled `SplitShortExact` sequence from a proof of `IsSplitShortExact`. -/
@[simps]
noncomputable def IsSplitShortExact.toSplitShortExact {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    {s : B ⟶ A} (h : IsSplitShortExact k f s) : SplitShortExact C :=
  { K := K, A := A, B := B, k := k, f := f, s := s, w := h.w, isKernel := h.isKernel, sec := h.sec }

namespace SplitShortExact
variable (S : SplitShortExact C)

/-- In any split short exact sequence `S`, the kernel morphism `S.k` is a monomorphism. -/
lemma mono_k : Mono S.k := (Fork.IsLimit.regularMono S.isKernel).mono

/-- In any split short exact sequence `S`, the section `S.s` is a monomorphism. -/
lemma mono_s : Mono S.s := by
  have : IsSplitMono S.s := ⟨⟨{ retraction := S.f, id := S.sec }⟩⟩
  exact (RegularMono.ofIsSplitMono S.s).mono

/-- Lift a morphism `g : W ⟶ S.A` satisfying `g ≫ S.f = 0` to the kernel `S.K`. -/
def lift {W : C} (g : W ⟶ S.A) (hg : g ≫ S.f = 0) : W ⟶ S.K :=
  (KernelFork.IsLimit.lift' S.isKernel g hg).val

/-- Composing the kernel lift `S.lift g hg` with `S.k` recovers `g`. -/
@[reassoc (attr := simp)]
lemma lift_k {W : C} (g : W ⟶ S.A) (hg : g ≫ S.f = 0) : S.lift g hg ≫ S.k = g :=
  (KernelFork.IsLimit.lift' S.isKernel g hg).property

/-- Morphisms into the kernel object `S.K` are determined by postcomposition with `S.k`. -/
lemma hom_ext_k {W : C} {u v : W ⟶ S.K} (h : u ≫ S.k = v ≫ S.k) : u = v := by
  have := S.mono_k; exact (cancel_mono S.k).1 h

/-- Uniqueness of `S.lift g hg` for any morphism `u` satisfying `u ≫ S.k = g`. -/
lemma eq_lift_of_comp_k {W : C} {g : W ⟶ S.A} (hg : g ≫ S.f = 0) {u : W ⟶ S.K}
    (hu : u ≫ S.k = g) : u = S.lift g hg := S.hom_ext_k (by rw [hu, S.lift_k])

/-- A morphism between two split short exact sequences `S₁` and `S₂`. -/
@[ext]
structure Hom (S₁ S₂ : SplitShortExact C) where
  /-- The morphism on kernel objects. -/
  τK : S₁.K ⟶ S₂.K
  /-- The morphism on middle objects. -/
  τA : S₁.A ⟶ S₂.A
  /-- The morphism on quotient objects. -/
  τB : S₁.B ⟶ S₂.B
  /-- Commutativity with the kernel morphisms `k`. -/
  comm_k : τK ≫ S₂.k = S₁.k ≫ τA := by cat_disch
  /-- Commutativity with the projections `f`. -/
  comm_f : τA ≫ S₂.f = S₁.f ≫ τB := by cat_disch
  /-- Commutativity with the sections `s`. -/
  comm_s : τB ≫ S₂.s = S₁.s ≫ τA := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_k Hom.comm_f Hom.comm_s

/-- Split short exact sequences in `C` form a category. -/
@[simps]
instance instCategory : Category (SplitShortExact C) where
  Hom := Hom
  id S := ⟨𝟙 S.K, 𝟙 S.A, 𝟙 S.B, by simp, by simp, by simp⟩
  comp φ ψ := ⟨φ.τK ≫ ψ.τK, φ.τA ≫ ψ.τA, φ.τB ≫ ψ.τB, by simp, by simp, by simp⟩

/-- Given a monomorphism `m : M ⟶ S.A` through which both `S.k` and `S.s` factor, the induced
sequence `(k', m ≫ S.f, s')` is a split short exact sequence. -/
@[simps]
def ofMonoFactorisation {M : C} (m : M ⟶ S.A) [Mono m]
    (k' : S.K ⟶ M) (s' : S.B ⟶ M) (hk : k' ≫ m = S.k) (hs : s' ≫ m = S.s) :
    SplitShortExact C :=
  { K := S.K, A := M, B := S.B, k := k', f := m ≫ S.f, s := s'
    w := by rw [← assoc, hk, S.w]
    isKernel := KernelFork.IsLimit.ofι _ _
      (fun {W} g hg ↦ S.lift (g ≫ m) (by rw [assoc, hg]))
      (fun {W} g hg ↦ by rw [← cancel_mono m, assoc, hk, S.lift_k])
      (fun {W} g hg b hb ↦ S.eq_lift_of_comp_k _ (by rw [← hk, ← assoc, hb]))
    sec := by rw [← assoc, hs, S.sec] }

/-- Pulling back a split short exact sequence `S` along `f : E ⟶ S.B` yields a split short exact
sequence over `E` with the same kernel object `S.K`. -/
@[simps]
noncomputable def pullbackAlong [HasPullbacks C] {E : C} (f : E ⟶ S.B) :
    SplitShortExact C :=
  { K := S.K, A := pullback S.f f, B := E
    k := pullback.lift S.k 0 (by simp), f := pullback.snd S.f f
    s := pullback.lift (f ≫ S.s) (𝟙 E) (by simp), w := pullback.lift_snd _ _ _
    isKernel := KernelFork.IsLimit.ofι _ _
      (fun {W} g hg ↦ S.lift (g ≫ pullback.fst S.f f)
        (by rw [assoc, pullback.condition, ← assoc, hg, zero_comp]))
      (fun {W} g hg ↦ pullback.hom_ext (by simp) (by simp [hg]))
      (fun {W} g hg b hb ↦ S.eq_lift_of_comp_k _ (by simpa using hb =≫ pullback.fst S.f f))
    sec := pullback.lift_snd _ _ _ }

/-- Given a kernel `k : K ⟶ A` of `f : A ⟶ B` (`w : k ≫ f = 0`), lifting `(0, k)` to the kernel
pair `pullback f f` produces a split short exact sequence `(k', pullback.fst f f, δ)`. -/
@[simps]
noncomputable def ofKernelPair {K A B : C} {k : K ⟶ A} {f : A ⟶ B} {w : k ≫ f = 0}
    (hk : IsLimit (KernelFork.ofι k w)) [HasPullback f f] : SplitShortExact C :=
  { K := K, A := pullback f f, B := A
    k := pullback.lift 0 k (by simp [w]), f := pullback.fst f f
    s := pullback.lift (𝟙 A) (𝟙 A) rfl, w := pullback.lift_fst _ _ _
    isKernel := KernelFork.IsLimit.ofι _ _
      (fun {W} x hx ↦ (KernelFork.IsLimit.lift' hk (x ≫ pullback.snd f f)
        (by rw [assoc, ← pullback.condition, ← assoc, hx, zero_comp])).val)
      (fun {W} x hx ↦ pullback.hom_ext
        (by rw [assoc, pullback.lift_fst, comp_zero, hx])
        (by rw [assoc, pullback.lift_snd]; exact (KernelFork.IsLimit.lift' hk _ _).property))
      (fun {W} x hx m hm ↦ Fork.IsLimit.hom_ext hk
        ((by simpa using hm =≫ pullback.snd f f : m ≫ k = x ≫ pullback.snd f f).trans
          (KernelFork.IsLimit.lift' hk _ _).property.symm))
    sec := pullback.lift_fst _ _ _ }

end SplitShortExact

namespace PtCat
variable [HasKernels C] {B : C}

/-- Any point `P : PtCat B` in a category with zero morphisms and kernels defines a split short
exact sequence `0 → ker P.p → P.obj ⇄ B → 0`. -/
@[simps]
noncomputable def toSplitShortExact (P : PtCat B) : SplitShortExact C :=
  { K := kernel P.p, A := P.obj, B := B, k := kernel.ι P.p, f := P.p, s := P.s
    w := kernel.condition P.p, isKernel := kernelIsKernel P.p, sec := P.sec }

/-- Any morphism `u : P ⟶ Q` in `PtCat B` induces a morphism between the associated split short
exact sequences with identity base component `𝟙 B`. -/
@[simps!]
noncomputable def toSplitShortExactHom {P Q : PtCat B} (u : P ⟶ Q) :
    P.toSplitShortExact ⟶ Q.toSplitShortExact :=
  ⟨kernel.lift Q.p (W := kernel P.p) (kernel.ι P.p ≫ u.hom)
    (by rw [assoc, u.w_p, kernel.condition]), u.hom, 𝟙 B,
    by dsimp [toSplitShortExact]; simp, by dsimp [toSplitShortExact]; simp,
    by dsimp [toSplitShortExact]; simp⟩

end PtCat
end SplitShortExactSequences
section PreadditiveSplitShortExact
namespace SplitShortExact
variable {D : Type u} [Category.{v} D] [Preadditive D] (S : SplitShortExact D)

/-- In a preadditive category, any split short exact sequence `S` induces a canonical retraction
`S.retraction : S.A ⟶ S.K` satisfying `S.retraction ≫ S.k = 𝟙 S.A - S.f ≫ S.s`. -/
def retraction : S.A ⟶ S.K := S.lift (𝟙 S.A - S.f ≫ S.s) (by simp)

/-- Definitional unfolding of `CategoryTheory.SplitShortExact.retraction`. -/
lemma retraction_def : S.retraction = S.lift (𝟙 S.A - S.f ≫ S.s) (by simp) := rfl

/-- In a preadditive category, composing `S.retraction` with `S.k` gives `𝟙 S.A - S.f ≫ S.s`. -/
@[reassoc (attr := simp)]
lemma retraction_k : S.retraction ≫ S.k = 𝟙 S.A - S.f ≫ S.s := S.lift_k _ _

/-- Preadditive splitting identity `S.retraction ≫ S.k + S.f ≫ S.s = 𝟙 S.A`. -/
@[reassoc] lemma retraction_k_add_f_s : S.retraction ≫ S.k + S.f ≫ S.s = 𝟙 S.A := by
  rw [S.retraction_k, sub_add_cancel]

/-- In a preadditive category, morphisms of split short exact sequences commute with retractions. -/
@[reassoc] lemma Hom.comm_retraction {S₁ S₂ : SplitShortExact D} (φ : S₁ ⟶ S₂) :
    φ.τA ≫ S₂.retraction = S₁.retraction ≫ φ.τK :=
  S₂.hom_ext_k (by rw [assoc, S₂.retraction_k, comp_sub, comp_id, φ.comm_f_assoc, φ.comm_s,
    assoc, φ.comm_k, S₁.retraction_k_assoc, sub_comp, id_comp, assoc])

/-- In a preadditive category, a morphism `φ : S₁ ⟶ S₂` of split short exact sequences whose outer
components `φ.τK` and `φ.τB` are isomorphisms induces an explicit isomorphism `S₁.A ≅ S₂.A`. -/
@[simps]
noncomputable def Hom.isoτAOfPreadditive {S₁ S₂ : SplitShortExact D}
    (φ : S₁ ⟶ S₂) [IsIso φ.τK] [IsIso φ.τB] : S₁.A ≅ S₂.A where
  hom := φ.τA
  inv := S₂.retraction ≫ inv φ.τK ≫ S₁.k + S₂.f ≫ inv φ.τB ≫ S₁.s
  hom_inv_id := by
    rw [comp_add, φ.comm_retraction_assoc, IsIso.hom_inv_id_assoc,
      φ.comm_f_assoc, IsIso.hom_inv_id_assoc, S₁.retraction_k_add_f_s]
  inv_hom_id := by
    rw [add_comp, assoc, assoc, ← φ.comm_k, IsIso.inv_hom_id_assoc,
      assoc, assoc, ← φ.comm_s, IsIso.inv_hom_id_assoc, S₂.retraction_k_add_f_s]

end SplitShortExact
end PreadditiveSplitShortExact
section BournAndPointedProtomodularity
variable {C : Type u} [Category.{v} C]

variable (C) in
/-- A category `C` with pullbacks is Bourn-protomodular if `PtCat.pullback f` reflects isomorphisms
for every morphism `f : E ⟶ B` in `C`. -/
def IsBournProtomodular [HasPullbacks C] : Prop :=
  ∀ ⦃E B : C⦄ (f : E ⟶ B), (PtCat.pullback f).ReflectsIsomorphisms

/-- Definitional unfolding of `CategoryTheory.IsBournProtomodular`. -/
@[grind =] lemma isBournProtomodular_iff [HasPullbacks C] :
    IsBournProtomodular C ↔ ∀ ⦃E B : C⦄ (f : E ⟶ B), (PtCat.pullback f).ReflectsIsomorphisms :=
  Iff.rfl

variable (C) in
/-- A category `C` with zero morphisms is pointed-protomodular if the Split Short Five Lemma holds
for every morphism between split short exact sequences in `C`. -/
def IsProtomodular [HasZeroMorphisms C] : Prop :=
  ∀ ⦃K₁ A₁ B₁ K₂ A₂ B₂ : C⦄ {k₁ : K₁ ⟶ A₁} {f₁ : A₁ ⟶ B₁} {s₁ : B₁ ⟶ A₁}
    {k₂ : K₂ ⟶ A₂} {f₂ : A₂ ⟶ B₂} {s₂ : B₂ ⟶ A₂} (τK : K₁ ⟶ K₂) (τA : A₁ ⟶ A₂) (τB : B₁ ⟶ B₂),
    IsSplitShortExact k₁ f₁ s₁ → IsSplitShortExact k₂ f₂ s₂ →
    τK ≫ k₂ = k₁ ≫ τA → τA ≫ f₂ = f₁ ≫ τB → τB ≫ s₂ = s₁ ≫ τA → IsIso τK → IsIso τB → IsIso τA

/-- Definitional unfolding of `CategoryTheory.IsProtomodular`. -/
@[grind =] lemma isProtomodular_iff [HasZeroMorphisms C] :
    IsProtomodular C ↔ ∀ ⦃K₁ A₁ B₁ K₂ A₂ B₂ : C⦄ {k₁ : K₁ ⟶ A₁} {f₁ : A₁ ⟶ B₁} {s₁ : B₁ ⟶ A₁}
      {k₂ : K₂ ⟶ A₂} {f₂ : A₂ ⟶ B₂} {s₂ : B₂ ⟶ A₂} (τK : K₁ ⟶ K₂) (τA : A₁ ⟶ A₂) (τB : B₁ ⟶ B₂),
      IsSplitShortExact k₁ f₁ s₁ → IsSplitShortExact k₂ f₂ s₂ → τK ≫ k₂ = k₁ ≫ τA →
      τA ≫ f₂ = f₁ ≫ τB → τB ≫ s₂ = s₁ ≫ τA → IsIso τK → IsIso τB → IsIso τA := Iff.rfl

namespace SplitShortExact
variable [HasZeroMorphisms C]

/-- Bundled Split Short Five Lemma in a pointed-protomodular category with zero morphisms. -/
lemma isIso_τA_of_isProtomodular (hC : IsProtomodular C) {S₁ S₂ : SplitShortExact C}
    (φ : S₁ ⟶ S₂) [IsIso φ.τK] [IsIso φ.τB] : IsIso φ.τA :=
  hC φ.τK φ.τA φ.τB S₁.isSplitShortExact S₂.isSplitShortExact φ.comm_k φ.comm_f φ.comm_s
    inferInstance inferInstance

/-- Establish `IsProtomodular C` from the Split Short Five Lemma on bundled sequences. -/
lemma isProtomodular_of_forall_hom
    (h : ∀ {S₁ S₂ : SplitShortExact C} (φ : S₁ ⟶ S₂) [IsIso φ.τK] [IsIso φ.τB], IsIso φ.τA) :
    IsProtomodular C :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ τK τA τB h₁ h₂ hk hf hs hK hB ↦
    @h h₁.toSplitShortExact h₂.toSplitShortExact ⟨τK, τA, τB, hk, hf, hs⟩ hK hB

/-- In a category with zero morphisms satisfying `IsProtomodular C`, `(S.k, S.s)` are jointly
extremally epimorphic on any split short exact sequence `S`. -/
lemma isIso_of_mono_of_fac_of_isProtomodular (hC : IsProtomodular C) (S : SplitShortExact C)
    {M : C} (m : M ⟶ S.A) [Mono m] (k' : S.K ⟶ M) (s' : S.B ⟶ M)
    (hk : k' ≫ m = S.k) (hs : s' ≫ m = S.s) : IsIso m := by
  let φ : S.ofMonoFactorisation m k' s' hk hs ⟶ S :=
    ⟨𝟙 S.K, m, 𝟙 S.B, by dsimp [ofMonoFactorisation]; simp [hk],
      by dsimp [ofMonoFactorisation]; simp, by dsimp [ofMonoFactorisation]; simp [hs]⟩
  have : IsIso φ.τK := inferInstanceAs (IsIso (𝟙 S.K))
  have : IsIso φ.τB := inferInstanceAs (IsIso (𝟙 S.B))
  exact isIso_τA_of_isProtomodular hC φ

/-- In a category with zero morphisms satisfying `IsProtomodular C`, if `S.k = 0`, then `S.s` is an
isomorphism. -/
lemma isIso_s_of_k_eq_zero_of_isProtomodular (hC : IsProtomodular C) (S : SplitShortExact C)
    (hk : S.k = 0) : IsIso S.s := by
  have := S.mono_s
  exact isIso_of_mono_of_fac_of_isProtomodular hC S S.s 0 (𝟙 S.B)
    (by rw [zero_comp, hk]) (id_comp S.s)

/-- In a category with zero morphisms and equalizers satisfying `IsProtomodular C`, `(S.k, S.s)`
are jointly epimorphic on any split short exact sequence `S`. -/
lemma hom_ext_of_isProtomodular [HasEqualizers C] (hC : IsProtomodular C)
    (S : SplitShortExact C) {Z : C} {g₁ g₂ : S.A ⟶ Z}
    (hk : S.k ≫ g₁ = S.k ≫ g₂) (hs : S.s ≫ g₁ = S.s ≫ g₂) : g₁ = g₂ := by
  have : IsIso (equalizer.ι g₁ g₂) :=
    S.isIso_of_mono_of_fac_of_isProtomodular hC (equalizer.ι g₁ g₂)
      (equalizer.lift S.k hk) (equalizer.lift S.s hs)
      (equalizer.lift_ι S.k hk) (equalizer.lift_ι S.s hs)
  exact (cancel_epi (equalizer.ι g₁ g₂)).mp (equalizer.condition g₁ g₂)

/-- In a category with zero morphisms and pullbacks satisfying `IsProtomodular C`, any morphism `φ`
of split short exact sequences with `[IsIso φ.τK]` has a pullback right-hand square. -/
lemma Hom.isPullback_of_isIso_τK_of_isProtomodular [HasPullbacks C] (hC : IsProtomodular C)
    {S₁ S₂ : SplitShortExact C} (φ : S₁ ⟶ S₂) [IsIso φ.τK] :
    IsPullback φ.τA S₁.f S₂.f φ.τB := by
  let ψ : S₁ ⟶ S₂.pullbackAlong φ.τB :=
    ⟨φ.τK, pullback.lift φ.τA S₁.f φ.comm_f, 𝟙 S₁.B,
      by dsimp [pullbackAlong]; exact pullback.hom_ext (by simp) (by simp),
      by dsimp [pullbackAlong]; simp,
      by dsimp [pullbackAlong]; exact pullback.hom_ext (by simp) (by simp)⟩
  have : IsIso ψ.τK := inferInstanceAs (IsIso φ.τK)
  have : IsIso ψ.τB := inferInstanceAs (IsIso (𝟙 S₁.B))
  have : IsIso (pullback.lift φ.τA S₁.f φ.comm_f) := isIso_τA_of_isProtomodular hC ψ
  exact IsPullback.of_iso_pullback ⟨φ.comm_f⟩ (asIso (pullback.lift φ.τA S₁.f φ.comm_f))
    (by simp) (by simp)

/-- For any morphism `φ` of split short exact sequences in a category with zero morphisms whose
right-hand square is a pullback square, the kernel component `φ.τK` is an isomorphism. -/
lemma Hom.isIso_τK_of_isPullback {S₁ S₂ : SplitShortExact C} (φ : S₁ ⟶ S₂)
    (hpb : IsPullback φ.τA S₁.f S₂.f φ.τB) : IsIso φ.τK := by
  let invK : S₂.K ⟶ S₁.K := S₁.lift (hpb.lift S₂.k 0 (by simp)) (hpb.lift_snd S₂.k 0 (by simp))
  refine ⟨⟨invK, S₁.hom_ext_k ?_, S₂.hom_ext_k (by simp [invK, hpb.lift_fst])⟩⟩
  simpa using hpb.hom_ext
    (by simp [invK, hpb.lift_fst] : (φ.τK ≫ invK ≫ S₁.k) ≫ φ.τA = S₁.k ≫ φ.τA)
    (by simp [invK] : (φ.τK ≫ invK ≫ S₁.k) ≫ S₁.f = S₁.k ≫ S₁.f)

/-- In a category with zero morphisms and pullbacks satisfying `IsProtomodular C`, a morphism of
split short exact sequences induces an isomorphism on kernels if and only if its right-hand square
is a pullback square. -/
lemma Hom.isIso_τK_iff_isPullback_of_isProtomodular [HasPullbacks C] (hC : IsProtomodular C)
    {S₁ S₂ : SplitShortExact C} (φ : S₁ ⟶ S₂) : IsIso φ.τK ↔ IsPullback φ.τA S₁.f S₂.f φ.τB :=
  ⟨fun _ ↦ φ.isPullback_of_isIso_τK_of_isProtomodular hC, φ.isIso_τK_of_isPullback⟩

end SplitShortExact

private lemma isIso_hom_of_isIso_τK_of_isProtomodular [HasZeroMorphisms C] [HasKernels C]
    (hC : IsProtomodular C) {B : C} {P Q : PtCat B} (u : P ⟶ Q)
    [IsIso (PtCat.toSplitShortExactHom u).τK] : IsIso u.hom := by
  have : IsIso (PtCat.toSplitShortExactHom u).τB := by
    dsimp [PtCat.toSplitShortExact, PtCat.toSplitShortExactHom]; infer_instance
  exact SplitShortExact.isIso_τA_of_isProtomodular hC (PtCat.toSplitShortExactHom u)

/-- In a category with zero morphisms, kernels, and pullbacks, pointed protomodularity implies
Bourn protomodularity. -/
lemma IsProtomodular.isBournProtomodular [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
    (hC : IsProtomodular C) : IsBournProtomodular C := by
  refine fun E B f ↦ ⟨fun {P Q} u hu ↦ ?_⟩
  let φf : P.toSplitShortExact.pullbackAlong f ⟶ Q.toSplitShortExact.pullbackAlong f :=
    ⟨(PtCat.toSplitShortExactHom u).τK, ((PtCat.pullback f).map u).hom, 𝟙 E,
      by dsimp [PtCat.toSplitShortExact, PtCat.toSplitShortExactHom,
           SplitShortExact.pullbackAlong, PtCat.pullback]
         exact pullback.hom_ext (by simp) (by simp),
      by dsimp [PtCat.toSplitShortExact, SplitShortExact.pullbackAlong, PtCat.pullback]; simp,
      by dsimp [PtCat.toSplitShortExact, SplitShortExact.pullbackAlong, PtCat.pullback]
         exact pullback.hom_ext (by simp) (by simp)⟩
  have : IsIso φf.τA := inferInstanceAs (IsIso ((PtCat.forget E).map ((PtCat.pullback f).map u)))
  have : IsIso φf.τB := inferInstanceAs (IsIso (𝟙 E))
  have : IsIso (PtCat.toSplitShortExactHom u).τK :=
    φf.isIso_τK_of_isPullback (IsPullback.of_horiz_isIso ⟨φf.comm_f⟩)
  have : IsIso u.hom := isIso_hom_of_isIso_τK_of_isProtomodular hC u
  exact PtCat.isIso_of_isIso_hom u

/-- In a pointed category with pullbacks, Bourn protomodularity implies pointed protomodularity. -/
lemma IsBournProtomodular.isProtomodular [HasZeroMorphisms C] [HasZeroObject C] [HasPullbacks C]
    (hC : IsBournProtomodular C) : IsProtomodular C := by
  refine SplitShortExact.isProtomodular_of_forall_hom fun {S₁ S₂} φ _ _ ↦ ?_
  let P₁ : PtCat S₁.B := ⟨S₁.A, S₁.f, S₁.s, S₁.sec⟩
  let P₂ : PtCat S₁.B := ⟨Limits.pullback S₂.f φ.τB, pullback.snd S₂.f φ.τB,
    pullback.lift (φ.τB ≫ S₂.s) (𝟙 S₁.B) (by simp), by simp⟩
  let u : P₁ ⟶ P₂ := ⟨pullback.lift φ.τA S₁.f φ.comm_f,
    by dsimp [P₁, P₂]; simp, by dsimp [P₁, P₂]; exact pullback.hom_ext (by simp) (by simp)⟩
  have : (PtCat.pullback (0 : (0 : C) ⟶ S₁.B)).ReflectsIsomorphisms := hC (0 : (0 : C) ⟶ S₁.B)
  let eK₁ : S₁.K ≅ Limits.pullback S₁.f (0 : (0 : C) ⟶ S₁.B) :=
    ⟨pullback.lift S₁.k 0 (by simp),
      S₁.lift (pullback.fst S₁.f (0 : (0 : C) ⟶ S₁.B)) (by rw [pullback.condition, comp_zero]),
      S₁.hom_ext_k (by simp), pullback.hom_ext (by simp) ((isZero_zero C).isTerminal.hom_ext _ _)⟩
  let eK₂ : S₂.K ≅ Limits.pullback (pullback.snd S₂.f φ.τB) (0 : (0 : C) ⟶ S₁.B) :=
    ⟨pullback.lift (pullback.lift S₂.k 0 (by simp)) 0 (by simp),
      S₂.lift (pullback.fst (pullback.snd S₂.f φ.τB) (0 : (0 : C) ⟶ S₁.B) ≫
        pullback.fst S₂.f φ.τB)
        (by rw [assoc, pullback.condition, ← assoc, pullback.condition, comp_zero, zero_comp]),
      S₂.hom_ext_k (by simp),
      pullback.hom_ext (pullback.hom_ext (by simp) (by simp [pullback.condition]))
        ((isZero_zero C).isTerminal.hom_ext _ _)⟩
  let u0 : Limits.pullback S₁.f (0 : (0 : C) ⟶ S₁.B) ⟶
      Limits.pullback (pullback.snd S₂.f φ.τB) (0 : (0 : C) ⟶ S₁.B) :=
    pullback.lift (pullback.fst S₁.f 0 ≫ pullback.lift φ.τA S₁.f φ.comm_f) (pullback.snd S₁.f 0)
      (by rw [assoc, pullback.lift_snd, pullback.condition])
  have hu0_eq : eK₁.hom ≫ u0 = φ.τK ≫ eK₂.hom :=
    pullback.hom_ext (pullback.hom_ext (by simp [eK₁, eK₂, u0]) (by simp [eK₁, eK₂, u0]))
      ((isZero_zero C).isTerminal.hom_ext _ _)
  have : IsIso eK₁.hom := eK₁.isIso_hom
  have : IsIso eK₂.hom := eK₂.isIso_hom
  have hIsoU0 : IsIso u0 := IsIso.of_isIso_fac_left hu0_eq
  have : IsIso (((PtCat.pullback (0 : (0 : C) ⟶ S₁.B)).map u).hom) := by
    dsimp [PtCat.pullback, P₁, P₂, u]; exact hIsoU0
  have : IsIso ((PtCat.pullback (0 : (0 : C) ⟶ S₁.B)).map u) := PtCat.isIso_of_isIso_hom _
  have hu : IsIso u := isIso_of_reflects_iso u (PtCat.pullback (0 : (0 : C) ⟶ S₁.B))
  have : IsIso (pullback.lift φ.τA S₁.f φ.comm_f) :=
    inferInstanceAs (IsIso ((PtCat.forget S₁.B).map u))
  have hfac : pullback.lift φ.τA S₁.f φ.comm_f ≫ pullback.fst S₂.f φ.τB = φ.τA := by simp
  rw [← hfac]; infer_instance

/-- In a pointed category with kernels and pullbacks, `IsBournProtomodular` and `IsProtomodular`
coincide. -/
theorem isBournProtomodular_iff_isProtomodular
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasPullbacks C] :
    IsBournProtomodular C ↔ IsProtomodular C :=
  ⟨IsBournProtomodular.isProtomodular, IsProtomodular.isBournProtomodular⟩

variable (C) in
/-- Every preadditive category is pointed-protomodular. -/
lemma isProtomodular_of_preadditive [Preadditive C] : IsProtomodular C :=
  SplitShortExact.isProtomodular_of_forall_hom fun φ _ _ ↦
    (SplitShortExact.Hom.isoτAOfPreadditive φ).isIso_hom

variable (C) in
/-- Every abelian category is pointed-protomodular. -/
lemma isProtomodular_of_abelian [Abelian C] : IsProtomodular C := isProtomodular_of_preadditive C

/-- In a pointed category satisfying `IsProtomodular C`, any morphism `g` possessing a kernel pair
such that `u ≫ g = 0 → u = 0` is a monomorphism. -/
lemma mono_of_zero_kernel_of_isProtomodular [HasZeroMorphisms C] [HasZeroObject C]
    (hC : IsProtomodular C) {X Y : C} (g : X ⟶ Y) [HasPullback g g]
    (hker : ∀ {W : C} (u : W ⟶ X), u ≫ g = 0 → u = 0) : Mono g := by
  have hk0 : IsLimit (KernelFork.ofι (0 : (0 : C) ⟶ X) (zero_comp : (0 : (0 : C) ⟶ X) ≫ g = 0)) :=
    KernelFork.IsLimit.ofι _ _ (fun _ _ ↦ 0) (fun u hu ↦ zero_comp.trans (hker u hu).symm)
      (fun _ _ m _ ↦ (isZero_zero C).eq_of_tgt m 0)
  let S := SplitShortExact.ofKernelPair hk0
  have hZ : IsZero S.K := isZero_zero C
  have hIsIso : IsIso S.s :=
    SplitShortExact.isIso_s_of_k_eq_zero_of_isProtomodular hC S (hZ.eq_of_src S.k 0)
  have : IsIso (pullback.lift (𝟙 X) (𝟙 X) (rfl : 𝟙 X ≫ g = 𝟙 X ≫ g)) := hIsIso
  exact (IsKernelPair.of_hasPullback g).mono_of_eq_fst_snd
    ((cancel_epi (pullback.lift (𝟙 X) (𝟙 X) (rfl : 𝟙 X ≫ g = 𝟙 X ≫ g))).mp (by simp))

end BournAndPointedProtomodularity
section PointedKernelFunctor
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasKernels C]

/-- The kernel functor $\ker : \mathsf{Pt}_C(B) \to C$ sending $(A, p, s)$ to $\ker(p)$. -/
@[simps]
noncomputable def PtCat.kerFunctor (B : C) : PtCat B ⥤ C where
  obj P := kernel P.p
  map {P Q} u := kernel.lift Q.p (kernel.ι P.p ≫ u.hom) (by rw [assoc, u.w_p, kernel.condition])
  map_id _ := equalizer.hom_ext (by simp)
  map_comp _ _ := equalizer.hom_ext (by simp)

/-- In a category with zero morphisms and kernels satisfying `IsProtomodular C`,
`PtCat.kerFunctor B` reflects isomorphisms. -/
lemma IsProtomodular.kerFunctor_reflectsIsomorphisms (hC : IsProtomodular C) (B : C) :
    (PtCat.kerFunctor B).ReflectsIsomorphisms where
  reflects u hu := by
    have : IsIso (PtCat.toSplitShortExactHom u).τK := by
      dsimp [PtCat.toSplitShortExact, PtCat.toSplitShortExactHom]
      dsimp [PtCat.kerFunctor] at hu; exact hu
    have : IsIso u.hom := isIso_hom_of_isIso_τK_of_isProtomodular hC u
    exact PtCat.isIso_of_isIso_hom u

/-- In a category with zero morphisms, kernels, and equalizers satisfying `IsProtomodular C`,
`PtCat.kerFunctor B` is faithful. -/
lemma IsProtomodular.kerFunctor_faithful [HasEqualizers C] (hC : IsProtomodular C) (B : C) :
    (PtCat.kerFunctor B).Faithful where
  map_injective {P Q} {u₁ u₂} h := PtCat.hom_ext (P.toSplitShortExact.hom_ext_of_isProtomodular hC
    (by dsimp [PtCat.toSplitShortExact]; dsimp [PtCat.kerFunctor] at h
        simpa using h =≫ kernel.ι Q.p)
    (by dsimp [PtCat.toSplitShortExact]; rw [u₁.w_s, u₂.w_s]))

end PointedKernelFunctor
section PointedInternalActions
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C]

/-- The canonical retraction morphism `[𝟙 B, 0] : B ⨿ X ⟶ B` on a binary coproduct. -/
noncomputable def bFlatProj (B X : C) : B ⨿ X ⟶ B := coprod.desc (𝟙 B) 0

/-- Definitional unfolding of `CategoryTheory.bFlatProj`. -/
lemma bFlatProj_def (B X : C) : bFlatProj B X = coprod.desc (𝟙 B) 0 := rfl

/-- Composing `coprod.inl` with `bFlatProj B X` yields `𝟙 B`. -/
@[reassoc (attr := simp)]
lemma inl_bFlatProj (B X : C) : coprod.inl ≫ bFlatProj B X = 𝟙 B := coprod.inl_desc (𝟙 B) 0

/-- Composing `coprod.inr` with `bFlatProj B X` yields `0`. -/
@[reassoc (attr := simp)]
lemma inr_bFlatProj (B X : C) : coprod.inr ≫ bFlatProj B X = 0 := coprod.inr_desc (𝟙 B) 0

variable [HasKernels C]

/-- The internal action object $B \flat X := \ker([1_B, 0] : B \sqcup X \to B)$. -/
noncomputable def bFlatObj (B X : C) : C := kernel (bFlatProj B X)

/-- Definitional unfolding of `CategoryTheory.bFlatObj`. -/
lemma bFlatObj_def (B X : C) : bFlatObj B X = kernel (bFlatProj B X) := rfl

/-- The canonical kernel monomorphism $\kappa_{B,X} : B \flat X \rightarrowtail B \sqcup X$. -/
noncomputable def bFlatκ (B X : C) : bFlatObj B X ⟶ B ⨿ X := kernel.ι (bFlatProj B X)

/-- Definitional unfolding of `CategoryTheory.bFlatκ`. -/
lemma bFlatκ_def (B X : C) : bFlatκ B X = kernel.ι (bFlatProj B X) := rfl

/-- The composite `bFlatκ B X ≫ bFlatProj B X` is zero. -/
@[reassoc (attr := simp)]
lemma bFlatκ_bFlatProj (B X : C) : bFlatκ B X ≫ bFlatProj B X = 0 :=
  kernel.condition (bFlatProj B X)

/-- Canonical split short exact sequence `0 → B ♭ X → B ⨿ X ⇄ B → 0`. -/
@[simps]
noncomputable def bFlatSplitShortExact (B X : C) : SplitShortExact C :=
  { K := bFlatObj B X, A := B ⨿ X, B := B, k := bFlatκ B X, f := bFlatProj B X, s := coprod.inl
    w := bFlatκ_bFlatProj B X, isKernel := kernelIsKernel (bFlatProj B X)
    sec := inl_bFlatProj B X }

/-- The left adjoint $B \sqcup (-) : C \to \mathsf{Pt}_C(B)$ to `PtCat.kerFunctor B`. -/
@[simps]
noncomputable def PtCat.coprodSectionFunctor (B : C) : C ⥤ PtCat B where
  obj X := ⟨B ⨿ X, bFlatProj B X, coprod.inl, inl_bFlatProj B X⟩
  map f := ⟨coprod.map (𝟙 B) f, coprod.hom_ext (by simp) (by simp), by simp⟩
  map_id _ := PtCat.hom_ext (coprod.hom_ext (by simp) (by simp))
  map_comp _ _ := PtCat.hom_ext (coprod.hom_ext (by simp) (by simp))

/-- The adjunction `PtCat.coprodSectionFunctor B ⊣ PtCat.kerFunctor B`. -/
@[simps! unit_app counit_app_hom]
noncomputable def PtCat.coprodKerAdj (B : C) :
    PtCat.coprodSectionFunctor B ⊣ PtCat.kerFunctor B :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app X := kernel.lift (bFlatProj B X) (W := X) coprod.inr (inr_bFlatProj B X)
          naturality _ _ _ := by
            dsimp [coprodSectionFunctor, kerFunctor]; exact equalizer.hom_ext (by simp) }
      counit :=
        { app P := ⟨coprod.desc P.s (kernel.ι P.p),
            by dsimp [coprodSectionFunctor, kerFunctor]; refine coprod.hom_ext ?_ ?_ <;> simp,
            by dsimp [coprodSectionFunctor, kerFunctor]; simp⟩
          naturality _ _ _ := PtCat.hom_ext (by
            dsimp [coprodSectionFunctor, kerFunctor]; exact coprod.hom_ext (by simp) (by simp)) }
      left_triangle := NatTrans.ext (funext fun _ ↦ PtCat.hom_ext (by
        dsimp [coprodSectionFunctor, kerFunctor]; exact coprod.hom_ext (by simp) (by simp)))
      right_triangle := NatTrans.ext (funext fun _ ↦ by
        dsimp [coprodSectionFunctor, kerFunctor]; exact equalizer.hom_ext (by simp)) }

/-- The internal action monad $B \flat (-) : C \to C$ generated by `PtCat.coprodKerAdj B`. -/
noncomputable def bFlatMonad (B : C) : Monad C := (PtCat.coprodKerAdj B).toMonad

/-- Definitional unfolding of `CategoryTheory.bFlatMonad`. -/
lemma bFlatMonad_def (B : C) : bFlatMonad B = (PtCat.coprodKerAdj B).toMonad := rfl

/-- On objects, the internal action monad `bFlatMonad B` evaluates to `bFlatObj B X`. -/
@[simp, defeq, grind =] lemma bFlatMonad_obj (B X : C) : (bFlatMonad B).obj X = bFlatObj B X := rfl

/-- The category $\mathsf{Act}_C(B) = C^{B \flat (-)}$ of algebras for `bFlatMonad B`. -/
def BFlatAction (B : C) : Type (max u v) := (bFlatMonad B).Algebra

/-- Eilenberg--Moore algebras for `bFlatMonad B` form a category. -/
noncomputable instance instCategoryBFlatAction (B : C) : Category (BFlatAction B) :=
  inferInstanceAs (Category (bFlatMonad B).Algebra)

/-- The Eilenberg--Moore comparison functor $\mathsf{Pt}_C(B) \to C^{B \flat (-)}$. -/
noncomputable def PtCat.bFlatComparison (B : C) : PtCat B ⥤ BFlatAction B :=
  Monad.comparison (PtCat.coprodKerAdj B)

/-- Definitional unfolding of `CategoryTheory.PtCat.bFlatComparison`. -/
lemma PtCat.bFlatComparison_def (B : C) :
    PtCat.bFlatComparison B = Monad.comparison (PtCat.coprodKerAdj B) := rfl

/-- In a category with zero morphisms, kernels, equalizers, and binary coproducts satisfying
`IsProtomodular C`, `PtCat.bFlatComparison B` is faithful for every `B : C`. -/
lemma IsProtomodular.bFlatComparison_faithful [HasEqualizers C] (hC : IsProtomodular C) (B : C) :
    (PtCat.bFlatComparison B).Faithful where
  map_injective h := by
    have := hC.kerFunctor_faithful B
    exact (PtCat.kerFunctor B).map_injective (congr_arg Monad.Algebra.Hom.f h)

end PointedInternalActions
end CategoryTheory
section NonAbelianGroupProtomodularity
universe u

/-- Multiplicative-distributive actions of a group `G` on a monoid `N` correspond bijectively to
monoid homomorphisms `G →* MulAut N`. -/
@[simps]
def MulDistribMulAction.equivMulAutHom (G N : Type*) [Group G] [Monoid N] :
    MulDistribMulAction G N ≃ (G →* MulAut N) where
  toFun _ := MulDistribMulAction.toMulAut G N
  invFun φ := MulDistribMulAction.compHom N φ
  left_inv _ := MulDistribMulAction.ext rfl
  right_inv _ := MonoidHom.ext fun _ ↦ MulEquiv.ext fun _ ↦ rfl

namespace GrpCat

/-- The category of groups `GrpCat` has zero morphisms given by the trivial homomorphism `1`. -/
instance hasZeroMorphisms : HasZeroMorphisms GrpCat.{u} where
  zero _ _ := ⟨ofHom 1⟩
  zero_comp _ _ _ f := ConcreteCategory.hom_ext _ _ fun _ ↦ f.hom.map_one
  comp_zero _ _ := rfl

/-- The underlying homomorphism of the zero morphism in `GrpCat` is `1`. -/
@[simp, grind =] lemma zero_hom {X Y : GrpCat.{u}} : (0 : X ⟶ Y).hom = 1 := rfl

private lemma exists_ker_lift {K A B : GrpCat.{u}} {k : K ⟶ A} {f : A ⟶ B} {w : k ≫ f = 0}
    (hk : IsLimit (KernelFork.ofι k w)) {a : A} (ha : f a = 1) : ∃ x : K, k x = a := by
  let ι : of f.hom.ker ⟶ A := ofHom f.hom.ker.subtype
  have hι : ι ≫ f = 0 := ConcreteCategory.hom_ext _ _ fun ⟨_, hy⟩ ↦ hy
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hk ι hι
  exact ⟨l ⟨a, ha⟩, ConcreteCategory.congr_hom hl ⟨a, ha⟩⟩

/-- The category `GrpCat` of (not necessarily abelian) groups is pointed-protomodular. -/
theorem isProtomodular : IsProtomodular GrpCat.{u} := by
  refine SplitShortExact.isProtomodular_of_forall_hom fun {S₁ S₂} φ _ _ ↦ ?_
  have mono_k₂ : Mono S₂.k := S₂.mono_k
  have hbij : Function.Bijective ((forget GrpCat).map φ.τA) := by
    refine ⟨(MonoidHom.ker_eq_bot_iff φ.τA.hom).mp (eq_bot_iff.mpr fun a (ha : φ.τA a = 1) ↦ ?_),
      fun y ↦ ?_⟩
    · have h1 : φ.τB (S₁.f a) = 1 :=
        (ConcreteCategory.congr_hom φ.comm_f a).symm.trans
          (by rw [ConcreteCategory.comp_apply, ha, map_one])
      have hfa : S₁.f a = 1 := by
        calc S₁.f a = inv φ.τB (φ.τB (S₁.f a)) :=
              (ConcreteCategory.congr_hom (IsIso.hom_inv_id φ.τB) (S₁.f a)).symm
          _ = 1 := by rw [h1, map_one]
      obtain ⟨x, rfl⟩ := exists_ker_lift S₁.isKernel hfa
      have hkx : S₂.k (φ.τK x) = 1 := (ConcreteCategory.congr_hom φ.comm_k x).trans ha
      have hτKx : φ.τK x = 1 := (mono_iff_injective S₂.k).mp mono_k₂ (hkx.trans (map_one _).symm)
      have hx : x = 1 := by
        calc x = inv φ.τK (φ.τK x) := (ConcreteCategory.congr_hom (IsIso.hom_inv_id φ.τK) x).symm
          _ = 1 := by rw [hτKx, map_one]
      simp [hx]
    · let b₁ : S₁.B := inv φ.τB (S₂.f y)
      have hb₁ : φ.τB b₁ = S₂.f y := ConcreteCategory.congr_hom (IsIso.inv_hom_id φ.τB) (S₂.f y)
      have hy' : S₂.f (y * (S₂.s (S₂.f y))⁻¹) = 1 := by
        have hsec : S₂.f (S₂.s (S₂.f y)) = S₂.f y := ConcreteCategory.congr_hom S₂.sec (S₂.f y)
        rw [map_mul, map_inv, hsec, mul_inv_cancel]
      obtain ⟨x₂, hx₂⟩ := exists_ker_lift S₂.isKernel hy'
      let x₁ : S₁.K := inv φ.τK x₂
      have hx₁ : φ.τK x₁ = x₂ := ConcreteCategory.congr_hom (IsIso.inv_hom_id φ.τK) x₂
      refine ⟨S₁.k x₁ * S₁.s b₁, ?_⟩
      calc φ.τA (S₁.k x₁ * S₁.s b₁)
        _ = (S₁.k ≫ φ.τA) x₁ * (S₁.s ≫ φ.τA) b₁ := map_mul _ _ _
        _ = (φ.τK ≫ S₂.k) x₁ * (φ.τB ≫ S₂.s) b₁ := by rw [← φ.comm_k, ← φ.comm_s]
        _ = S₂.k (φ.τK x₁) * S₂.s (φ.τB b₁) := rfl
        _ = y := by rw [hx₁, hx₂, hb₁, inv_mul_cancel_right]
  have : IsIso ((forget GrpCat).map φ.τA) :=
    (isIso_iff_bijective ((forget GrpCat).map φ.τA)).mpr hbij
  exact isIso_of_reflects_iso φ.τA (forget GrpCat)

/-- The category `GrpCat` of (not necessarily abelian) groups is Bourn-protomodular. -/
theorem isBournProtomodular : IsBournProtomodular GrpCat.{u} :=
  isBournProtomodular_iff_isProtomodular.mpr isProtomodular

/-- Semidirect product split short exact sequence `1 → N → N ⋊[φ] G ⇄ G → 1` in `GrpCat`. -/
@[simps! K A B k f s]
noncomputable def semidirectSplitShortExact {N G : Type u} [Group N] [Group G]
    (φ : G →* MulAut N) : SplitShortExact GrpCat.{u} :=
  { K := of N, A := of (N ⋊[φ] G), B := of G
    k := ofHom SemidirectProduct.inl, f := ofHom SemidirectProduct.rightHom
    s := ofHom SemidirectProduct.inr, w := rfl, sec := rfl
    isKernel := KernelFork.IsLimit.ofι _ _
      (fun {W} u hu ↦ ofHom ⟨⟨fun w ↦ (u w).left, by simp⟩, fun x y ↦ by
        have hx : (u x).right = 1 := by
          simpa [zero_hom] using DFunLike.congr_fun (congr_arg Hom.hom hu) x
        simp [SemidirectProduct.mul_left, hx]⟩)
      (fun {W} u hu ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have hw : (u w).right = 1 := by
          simpa [zero_hom] using DFunLike.congr_fun (congr_arg Hom.hom hu) w
        exact SemidirectProduct.ext rfl hw.symm)
      (fun {W} u hu m hm ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        by simpa using congr_arg SemidirectProduct.left (ConcreteCategory.congr_hom hm w)) }

/-- For every universe `u`, `GrpCat.{u}` is nontrivial, containing `PUnit` and $S_3$. -/
instance nontrivial : Nontrivial GrpCat.{u} :=
  ⟨of PUnit, of (ULift.{u} (Equiv.Perm (Fin 3))), fun h ↦ by
    have hsub : Subsingleton (of (ULift.{u} (Equiv.Perm (Fin 3)))) :=
      isZero_iff_subsingleton.mp (h ▸ isZero_of_subsingleton (of PUnit))
    exact absurd (Subsingleton.elim (ULift.up (1 : Equiv.Perm (Fin 3)))
      (ULift.up (Equiv.swap 0 1))) (by decide)⟩

end GrpCat
end NonAbelianGroupProtomodularity
namespace CategoryTheory
section ProtomodularWitnesses
universe u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-- Positive non-vacuity witness: `GrpCat.{0}` is a nontrivial pointed-protomodular category. -/
lemma exists_nontrivial_isProtomodular :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroMorphisms C) (_ : Nontrivial C),
      IsProtomodular C :=
  ⟨GrpCat.{0}, inferInstance, inferInstance, inferInstance, GrpCat.isProtomodular⟩

/-- Positive non-vacuity witness: `GrpCat.{0}` is a nontrivial Bourn-protomodular category. -/
lemma exists_nontrivial_isBournProtomodular :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasPullbacks C) (_ : Nontrivial C),
      IsBournProtomodular C :=
  ⟨GrpCat.{0}, inferInstance, inferInstance, inferInstance, GrpCat.isBournProtomodular⟩

/-- Positive non-vacuity witness: $S_3 \rtimes S_3$ gives a nontrivial split short exact diagram. -/
lemma exists_nontrivial_isSplitShortExact :
    ∃ (K A B : GrpCat.{0}) (_ : Nontrivial K) (_ : Nontrivial B)
      (k : K ⟶ A) (f : A ⟶ B) (s : B ⟶ A), IsSplitShortExact k f s := by
  have hswap : (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) ≠ 1 := by decide
  have hnt : Nontrivial (GrpCat.of (Equiv.Perm (Fin 3))) := ⟨1, Equiv.swap 0 1, hswap.symm⟩
  let S := GrpCat.semidirectSplitShortExact (MulAut.conj : Equiv.Perm (Fin 3) →* _)
  exact ⟨_, _, _, hnt, hnt, S.k, S.f, S.s, S.isSplitShortExact⟩

/-- Negative non-tautology witness: identity morphisms on $S_3$ are not split short exact. -/
lemma not_isSplitShortExact_id_perm :
    ¬ IsSplitShortExact (𝟙 (GrpCat.of (Equiv.Perm (Fin 3)))) (𝟙 _) (𝟙 _) := fun h ↦ by
  have hswap : (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) ≠ 1 := by decide
  exact hswap (ConcreteCategory.congr_hom h.w (Equiv.swap (0 : Fin 3) 1))

/-- Negative non-tautology witness: the category `Type 0` of sets is not Bourn-protomodular. -/
lemma not_isBournProtomodular_type : ¬ IsBournProtomodular (Type 0) := fun h ↦ by
  let P : PtCat Bool :=
    ⟨Option Bool, TypeCat.ofHom (fun x ↦ Option.getD x true), TypeCat.ofHom some, rfl⟩
  let Q : PtCat Bool := ⟨Bool, 𝟙 Bool, 𝟙 Bool, rfl⟩
  let u : P ⟶ Q := ⟨P.p, comp_id P.p, P.sec⟩
  let f : Bool ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
  have : (PtCat.pullback f).ReflectsIsomorphisms := h f
  let invF0 : Limits.pullback Q.p f ⟶ Limits.pullback P.p f :=
    pullback.lift (pullback.fst Q.p f ≫ P.s) (pullback.snd Q.p f)
      (by rw [assoc, P.sec, ← pullback.condition (f := Q.p) (g := f)])
  let invF : ((PtCat.pullback f).obj Q).obj ⟶ ((PtCat.pullback f).obj P).obj := invF0
  let uF0 : Limits.pullback P.p f ⟶ Limits.pullback Q.p f := ((PtCat.pullback f).map u).hom
  have h_inv_hom : invF ≫ ((PtCat.pullback f).map u).hom = 𝟙 _ := by
    dsimp [PtCat.pullback, invF, invF0]
    exact pullback.hom_ext (by simp [u]) (by simp)
  have h_hom_inv : ((PtCat.pullback f).map u).hom ≫ invF = 𝟙 _ := by
    have hcomp_eq : (uF0 ≫ invF0) ≫ pullback.fst P.p f = pullback.fst P.p f ≫ u.hom ≫ P.s := by
      dsimp [uF0, PtCat.pullback, invF0]; simp
    dsimp [PtCat.pullback, invF, invF0]
    refine pullback.hom_ext (ConcreteCategory.hom_ext _ _ fun x ↦ ?_) (by simp)
    have hx : Option.getD (pullback.fst P.p f x) true = false :=
      ConcreteCategory.congr_hom (pullback.condition (f := P.p) (g := f)) x
    have hfst : pullback.fst P.p f x = some false := by
      rcases hopt : pullback.fst P.p f x with _ | b
      · simp [hopt] at hx
      · exact congr_arg some (by simpa [hopt] using hx)
    have hcomp := ConcreteCategory.congr_hom hcomp_eq x
    dsimp [uF0, PtCat.pullback, invF0] at hcomp
    simp [hfst, P, u] at hcomp ⊢
  have : IsIso ((PtCat.pullback f).map u).hom := ⟨⟨invF, h_hom_inv, h_inv_hom⟩⟩
  have : IsIso ((PtCat.pullback f).map u) := PtCat.isIso_of_isIso_hom _
  have : IsIso u := isIso_of_reflects_iso u (PtCat.pullback f)
  have : IsIso u.hom := inferInstanceAs (IsIso ((PtCat.forget Bool).map u))
  exact Option.some_ne_none true
    ((isIso_iff_bijective u.hom).mp inferInstance |>.1 (rfl : u.hom (some true) = u.hom none))

/-- Zero morphisms on `Pointed` sending every element to the basepoint. -/
@[instance_reducible] def pointedHasZeroMorphisms : HasZeroMorphisms Pointed.{u} where
  zero _ Y := ⟨fun _ ↦ Y.point, rfl⟩
  zero_comp _ _ _ f := Pointed.Hom.ext (funext fun _ ↦ f.map_point)
  comp_zero _ _ := rfl

attribute [local instance] pointedHasZeroMorphisms

/-- Negative non-tautology witness: the category `Pointed` of pointed sets is not protomodular. -/
lemma not_isProtomodular_pointed : ¬ IsProtomodular Pointed.{0} := fun h ↦ by
  let B : Pointed.{0} := Pointed.of false
  let A : Pointed.{0} := Pointed.of (false, false)
  let k : B ⟶ A := ⟨fun b ↦ (false, b), rfl⟩
  let f : A ⟶ B := ⟨_root_.Prod.fst, rfl⟩
  let s : B ⟶ A := ⟨fun b ↦ (b, false), rfl⟩
  have hS : IsSplitShortExact k f s := ⟨rfl, ⟨KernelFork.IsLimit.ofι _ _
    (fun {W} x _ ↦ ⟨fun w ↦ (x.toFun w).2, congr_arg _root_.Prod.snd x.map_point⟩)
    (fun {W} x hx ↦ Pointed.Hom.ext (funext fun w ↦
      _root_.Prod.ext (congr_fun (congr_arg Pointed.Hom.toFun hx) w).symm rfl))
    (fun {W} x _ m hm ↦ Pointed.Hom.ext (funext fun w ↦
      congr_arg _root_.Prod.snd (congr_fun (congr_arg Pointed.Hom.toFun hm) w)))⟩, rfl⟩
  let τA : A ⟶ A := ⟨fun p ↦ (p.1, !p.1 && p.2), rfl⟩
  have : IsIso τA := h (𝟙 B) τA (𝟙 B) hS hS
    (Pointed.Hom.ext (funext fun b ↦ by cases b <;> rfl)) (Pointed.Hom.ext (funext fun _ ↦ rfl))
    (Pointed.Hom.ext (funext fun b ↦ by cases b <;> rfl)) inferInstance inferInstance
  have hbij : Function.Bijective τA.toFun :=
    (isIso_iff_bijective ((forget Pointed.{0}).map τA)).mp inferInstance
  have hinj : (true, true) = (true, false) :=
    hbij.1 (rfl : τA.toFun (true, true) = τA.toFun (true, false))
  exact Bool.noConfusion (_root_.Prod.mk.inj hinj).2

end ProtomodularWitnesses
end CategoryTheory
