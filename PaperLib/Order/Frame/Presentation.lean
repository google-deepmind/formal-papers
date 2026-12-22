module

public import PaperLib.Order.Frame.Regular
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Free Frames, Frame Congruences, Presentations, and Free-Frame Coproducts

Develops the algebraic and universal theory of frames:
1. The free frame `Order.FreeFrame G` on a type of generators `G : Type u` (upward-closed families
   of finite subsets of `G`), its universal property `Order.FreeFrame.lift`, generator
   extensionality `Order.FreeFrame.hom_ext`, compactness of principal and finite-union generators,
   compact generation (`IsCompactlyGenerated`), and continuity (`Order.IsContinuousPreorder`).
2. The Alexandrov lower-set frame `Order.FreePosetFrame P` on a preorder `P : Type u`, its universal
   properties for join-preserving and flat monotone maps (`Order.FreePosetFrame.liftSup`,
   `Order.FreePosetFrame.lift`, `Order.FreePosetFrame.isFlat_iff_exists_frameHom`), and the
   identification of its localic points with filters of `P` / ideals of `Pᵒᵈ`
   (`Order.FreePosetFrame.ptOrderIsoIdealDual`, `Order.FreePosetFrame.ptOrderIsoIdeal`).
3. Frame congruences `Order.FrameCon L`, their complete lattice structure, generated congruences
   `Order.FrameCon.generate`, quotient frames `Order.FrameCon.Quotient`, and frame presentations by
   generators and relations `Order.FramePresentation G R`.
4. The coproduct `Order.FreeFrameCoprod L G` of an arbitrary frame `L` with a free frame
   `Order.FreeFrame G`, modeled by monotone functions `(Finset G, ⊆) → L`, with canonical
   injections `Order.FreeFrameCoprod.inl`, `Order.FreeFrameCoprod.inr` and universal pairing
   `Order.FreeFrameCoprod.lift`.
5. Concrete `[Nontrivial]` non-vacuity witnesses on `FreeFrame Bool`, the Boolean presentation
   `FramePresentation Bool R ≃o (Bool → Prop)`, and `FreeFrameCoprod Prop Bool`.

## Main declarations

- `Order.FreeFrame`, `Order.FreeFrame.of`, `Order.FreeFrame.principal`,
  `Order.FreeFrame.finsetCompact`, `Order.FreeFrame.lift`, `Order.FreeFrame.hom_ext`,
  `Order.FreeFrame.isCompactElement_principal`, `Order.FreeFrame.isCompactElement_finsetCompact`,
  `Order.FreeFrame.instIsCompactlyGenerated`: free frame on a set of generators and its universal
  and compactness properties.
- `Order.FreePosetFrame`, `Order.FreePosetFrame.of`, `Order.FreePosetFrame.IsFlat`,
  `Order.FreePosetFrame.liftSup`, `Order.FreePosetFrame.lift`,
  `Order.FreePosetFrame.isFlat_iff_exists_frameHom`, `Order.FreePosetFrame.liftInfTop`,
  `Order.FreePosetFrame.hom_ext`, `Order.FreePosetFrame.ptOrderIsoIdealDual`,
  `Order.FreePosetFrame.ptOrderIsoIdeal`: Alexandrov lower-set frame on a preorder, flatness
  criterion, and point-ideal duality.
- `Order.FrameCon`, `Order.FrameCon.generate`, `Order.FrameCon.Quotient`,
  `Order.FrameCon.mkHom`, `Order.FrameCon.lift`, `Order.FrameCon.hom_ext`,
  `Order.FrameCon.ker`, `Order.FramePresentation`, `Order.FramePresentation.of`,
  `Order.FramePresentation.rel_eq`, `Order.FramePresentation.lift`,
  `Order.FramePresentation.hom_ext`: frame congruences, quotients, and presentations.
- `Order.FreeFrameCoprod`, `Order.FreeFrameCoprod.inl`, `Order.FreeFrameCoprod.inr`,
  `Order.FreeFrameCoprod.lift`, `Order.FreeFrameCoprod.hom_ext`: coproduct of a frame with a free
  frame.
- `Order.FreeFrame.instNontrivial`, `Order.boolPresentationOrderIso`,
  `Order.FreeFrameCoprod.instNontrivial`: concrete non-vacuity witnesses.

## Source correspondence

- Standard textbook references: P. T. Johnstone, *Stone Spaces*, Cambridge Univ. Press, 1982,
  Ch. II (§1–§2); J. Picado and A. Pultr, *Frames and Locales*, Birkhäuser, 2012, Ch. II–IV.

## References

* Peter F. Faul, Graham Manuell, *Machine Space I: Weak exponentials and quantification over
  compact spaces*, arXiv:2209.11339 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace Order

/-! ### Free frame on a type of generators -/

/-- The free frame on a type `G : Type u`, realized as upward-closed families of finite subsets of
`G` (`LowerSet (Finset G)ᵒᵈ`). -/
@[expose] def FreeFrame (G : Type u) : Type u := LowerSet (Finset G)ᵒᵈ

namespace FreeFrame

section Basic

variable {G : Type u}

/-- `Order.Frame` structure on `FreeFrame G` inherited from `LowerSet (Finset G)ᵒᵈ`. -/
instance instFrame : Order.Frame (FreeFrame G) :=
  inferInstanceAs (Order.Frame (LowerSet (Finset G)ᵒᵈ))

/-- `FreeFrame G` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (FreeFrame G) := ⟨⊥⟩

/-- `SetLike` structure identifying `U : FreeFrame G` with its family of finite subsets. -/
instance instSetLike : SetLike (FreeFrame G) (Finset G) where
  coe U := OrderDual.ofDual ⁻¹' (U : LowerSet (Finset G)ᵒᵈ).carrier
  coe_injective U V h :=
    (@LowerSet.ext (Finset G)ᵒᵈ _ (U : LowerSet (Finset G)ᵒᵈ) (V : LowerSet (Finset G)ᵒᵈ)
      (Set.ext fun x ↦ Set.ext_iff.mp h (OrderDual.ofDual x)) :
      (U : LowerSet (Finset G)ᵒᵈ) = (V : LowerSet (Finset G)ᵒᵈ))

/-- Extensionality for elements of `FreeFrame G`. -/
@[ext] theorem ext {U V : FreeFrame G} (h : ∀ F : Finset G, F ∈ U ↔ F ∈ V) : U = V :=
  SetLike.ext h

/-- Order relation on `FreeFrame G` is inclusion of upward-closed families. -/
theorem le_iff {U V : FreeFrame G} : U ≤ V ↔ ∀ F ∈ U, F ∈ V := Iff.rfl

/-- Upward closure of elements of `FreeFrame G` under `Finset` inclusion. -/
theorem mem_of_subset {U : FreeFrame G} {F F' : Finset G} (hF : F ∈ U) (hsub : F ⊆ F') :
    F' ∈ U :=
  LowerSet.lower (U : LowerSet (Finset G)ᵒᵈ) (OrderDual.toDual_le_toDual.mpr hsub) hF

/-- Every finite subset belongs to `⊤ : FreeFrame G`. -/
@[simp] theorem mem_top (F : Finset G) : F ∈ (⊤ : FreeFrame G) := trivial

/-- No finite subset belongs to `⊥ : FreeFrame G`. -/
@[simp] theorem not_mem_bot (F : Finset G) : F ∉ (⊥ : FreeFrame G) := id

/-- Membership in a binary meet in `FreeFrame G`. -/
@[simp, grind =] theorem mem_inf {U V : FreeFrame G} {F : Finset G} :
    F ∈ U ⊓ V ↔ F ∈ U ∧ F ∈ V := Iff.rfl

/-- Membership in a binary join in `FreeFrame G`. -/
@[simp, grind =] theorem mem_sup {U V : FreeFrame G} {F : Finset G} :
    F ∈ U ⊔ V ↔ F ∈ U ∨ F ∈ V := Iff.rfl

/-- Membership in an arbitrary supremum in `FreeFrame G`. -/
@[simp, grind =] theorem mem_sSup {𝒮 : Set (FreeFrame G)} {F : Finset G} :
    F ∈ sSup 𝒮 ↔ ∃ U ∈ 𝒮, F ∈ U :=
  @LowerSet.mem_sSup_iff (Finset G)ᵒᵈ _ 𝒮 (OrderDual.toDual F)

/-- Membership in an indexed supremum in `FreeFrame G`. -/
@[simp, grind =] theorem mem_iSup {ι : Sort*} {f : ι → FreeFrame G} {F : Finset G} :
    F ∈ (⨆ i, f i) ↔ ∃ i, F ∈ f i := by
  rw [iSup, mem_sSup]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨f i, ⟨i, rfl⟩, hi⟩⟩

/-- Canonical generator embedding `of : G → FreeFrame G`, sending `g` to
`{F : Finset G | g ∈ F}`. -/
def of (g : G) : FreeFrame G :=
  ({ carrier := {x : (Finset G)ᵒᵈ | g ∈ OrderDual.ofDual x}
     lower' := fun a b hle hg ↦
       (OrderDual.toDual_le_toDual.mp
         (show OrderDual.toDual (OrderDual.ofDual b) ≤ OrderDual.toDual (OrderDual.ofDual a) from
           hle)) hg } :
    LowerSet (Finset G)ᵒᵈ)

/-- Unfolding equation for `FreeFrame.of`. -/
theorem of_def (g : G) : (FreeFrame.of g : Set (Finset G)) = {F : Finset G | g ∈ F} := by
  dsimp [of]; rfl

/-- Membership characterization of `FreeFrame.of g`. -/
@[simp, grind =] theorem mem_of_iff (g : G) (F : Finset G) : F ∈ FreeFrame.of g ↔ g ∈ F := by
  dsimp [of]; exact Iff.rfl

/-- Principal upward-closed family `principal F = {F' : Finset G | F ⊆ F'}`. -/
@[expose] def principal (F : Finset G) : FreeFrame G :=
  LowerSet.Iic (OrderDual.toDual F)

/-- Unfolding equation for `FreeFrame.principal`. -/
theorem principal_def (F : Finset G) :
    (FreeFrame.principal F : Set (Finset G)) = {F' : Finset G | F ⊆ F'} := by
  dsimp [principal]; rfl

/-- Membership characterization of `FreeFrame.principal F`. -/
@[simp, grind =] theorem mem_principal_iff (F F' : Finset G) :
    F' ∈ FreeFrame.principal F ↔ F ⊆ F' := by
  dsimp [principal]; exact Iff.rfl

/-- Adjunction characterization `principal F ≤ U ↔ F ∈ U`. -/
theorem principal_le_iff {F : Finset G} {U : FreeFrame G} :
    FreeFrame.principal F ≤ U ↔ F ∈ U :=
  ⟨fun h ↦ h (Finset.Subset.refl F), fun hF _ hsub ↦ U.mem_of_subset hF hsub⟩

/-- `FreeFrame.principal` is antitone with respect to `Finset` inclusion. -/
theorem principal_antitone : Antitone (FreeFrame.principal (G := G)) :=
  fun _ _ hsub _ hF ↦ hsub.trans hF

/-- The principal element of the empty finite set is `⊤`. -/
@[simp] theorem principal_empty : FreeFrame.principal (∅ : Finset G) = ⊤ := by ext F; simp

/-- The principal element of a singleton `{g}` equals `FreeFrame.of g`. -/
@[simp] theorem principal_singleton (g : G) :
    FreeFrame.principal ({g} : Finset G) = FreeFrame.of g := by ext F; simp

/-- `FreeFrame.principal` converts finite unions into binary meets. -/
theorem principal_union [DecidableEq G] (F₁ F₂ : Finset G) :
    FreeFrame.principal (F₁ ∪ F₂) = FreeFrame.principal F₁ ⊓ FreeFrame.principal F₂ := by
  ext F; simp [Finset.union_subset_iff]

/-- Every principal element `principal F` equals the finite meet `F.inf FreeFrame.of`. -/
theorem principal_eq_finset_inf (F : Finset G) :
    FreeFrame.principal F = F.inf FreeFrame.of := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert g s _ ih =>
    rw [Finset.inf_insert, ← ih, ← principal_singleton, ← principal_union,
      Finset.singleton_union]

/-- Every element `U : FreeFrame G` is the supremum of `principal F` for `F ∈ U`. -/
theorem eq_sSup_principal (U : FreeFrame G) :
    U = sSup (FreeFrame.principal '' (U : Set (Finset G))) := by
  ext F'
  simp only [mem_sSup, Set.mem_image, SetLike.mem_coe, exists_exists_and_eq_and,
    mem_principal_iff]
  exact ⟨fun hF' ↦ ⟨F', hF', Finset.Subset.refl F'⟩,
    fun ⟨_, hFU, hsub⟩ ↦ U.mem_of_subset hFU hsub⟩

/-- Finite join of principal elements indexed by `S : Finset (Finset G)`. -/
def finsetCompact (S : Finset (Finset G)) : FreeFrame G :=
  ⨆ F ∈ S, FreeFrame.principal F

/-- Unfolding equation for `FreeFrame.finsetCompact`. -/
theorem finsetCompact_def (S : Finset (Finset G)) :
    FreeFrame.finsetCompact S = ⨆ F ∈ S, FreeFrame.principal F := by
  dsimp [finsetCompact]

/-- Membership characterization of `FreeFrame.finsetCompact S`. -/
@[simp, grind =] theorem mem_finsetCompact_iff (S : Finset (Finset G)) (F' : Finset G) :
    F' ∈ FreeFrame.finsetCompact S ↔ ∃ F ∈ S, F ⊆ F' := by
  simp [finsetCompact_def]

end Basic

section UniversalProperty

variable {G : Type u} {M : Type v} [Order.Frame M]

/-- Universal extension of `f : G → M` to `FrameHom (FreeFrame G) M`, sending
`U ↦ ⨆ F ∈ (U : Set (Finset G)), F.inf f`. -/
def lift (f : G → M) : FrameHom (FreeFrame G) M where
  toFun U := ⨆ F ∈ (U : Set (Finset G)), F.inf f
  map_inf' U V := by
    classical
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun F hF ↦ ?_
      rw [SetLike.mem_coe, mem_inf] at hF
      exact le_inf (le_iSup₂ (f := fun F' (_ : F' ∈ (U : Set (Finset G))) ↦ F'.inf f) F hF.1)
        (le_iSup₂ (f := fun F' (_ : F' ∈ (V : Set (Finset G))) ↦ F'.inf f) F hF.2)
    · rw [iSup₂_inf_eq]; refine iSup₂_le fun F₁ hF₁ ↦ ?_
      rw [inf_iSup₂_eq]; refine iSup₂_le fun F₂ hF₂ ↦ ?_
      have hUV : F₁ ∪ F₂ ∈ ((U ⊓ V : FreeFrame G) : Set (Finset G)) :=
        mem_inf.mpr ⟨U.mem_of_subset hF₁ Finset.subset_union_left,
          V.mem_of_subset hF₂ Finset.subset_union_right⟩
      calc F₁.inf f ⊓ F₂.inf f = (F₁ ∪ F₂).inf f := (Finset.inf_union).symm
        _ ≤ ⨆ F ∈ ((U ⊓ V : FreeFrame G) : Set (Finset G)), F.inf f :=
          le_iSup₂ (f := fun F (_ : F ∈ ((U ⊓ V : FreeFrame G) : Set (Finset G))) ↦ F.inf f)
            (F₁ ∪ F₂) hUV
  map_top' := top_unique <| Finset.inf_empty.symm.trans_le
    (le_iSup₂ (f := fun F (_ : F ∈ ((⊤ : FreeFrame G) : Set (Finset G))) ↦ F.inf f) ∅ (mem_top ∅))
  map_sSup' 𝒮 := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun F hF ↦ ?_
      obtain ⟨U, hU𝒮, hFU⟩ := mem_sSup.mp hF
      exact (le_iSup₂ (f := fun F' (_ : F' ∈ (U : Set (Finset G))) ↦ F'.inf f) F hFU).trans
        (le_sSup ⟨U, hU𝒮, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨U, hU𝒮, rfl⟩
      refine iSup₂_le fun F hFU ↦ ?_
      exact le_iSup₂ (f := fun F' (_ : F' ∈ ((sSup 𝒮 : FreeFrame G) : Set (Finset G))) ↦ F'.inf f)
        F (mem_sSup.mpr ⟨U, hU𝒮, hFU⟩)

/-- Unfolding equation for `FreeFrame.lift`. -/
theorem lift_def (f : G → M) :
    ⇑(FreeFrame.lift f) = fun U : FreeFrame G ↦ ⨆ F ∈ (U : Set (Finset G)), F.inf f := by
  dsimp [lift]

/-- Pointwise evaluation formula for `FreeFrame.lift`. -/
theorem lift_apply (f : G → M) (U : FreeFrame G) :
    FreeFrame.lift f U = ⨆ F ∈ (U : Set (Finset G)), F.inf f := by
  dsimp [lift]

/-- `FreeFrame.lift f` maps a principal element `principal F` to `F.inf f`. -/
@[simp] theorem lift_principal (f : G → M) (F : Finset G) :
    FreeFrame.lift f (FreeFrame.principal F) = F.inf f := by
  rw [lift_apply]
  have hmem : F ∈ (FreeFrame.principal F : Set (Finset G)) :=
    (mem_principal_iff F F).mpr (Finset.Subset.refl F)
  exact le_antisymm (iSup₂_le fun _ hF' ↦ Finset.inf_mono ((mem_principal_iff F _).mp hF'))
    (le_iSup₂ (f := fun F' (_ : F' ∈ (FreeFrame.principal F : Set (Finset G))) ↦ F'.inf f)
      F hmem)

/-- `FreeFrame.lift f` extends `f` along `FreeFrame.of`. -/
@[simp] theorem lift_of (f : G → M) (g : G) :
    FreeFrame.lift f (FreeFrame.of g) = f g := by
  rw [← principal_singleton, lift_principal, Finset.inf_singleton]

/-- Uniqueness of frame homomorphisms out of `FreeFrame G`. -/
theorem hom_ext {φ₁ φ₂ : FrameHom (FreeFrame G) M}
    (h : ∀ g : G, φ₁ (FreeFrame.of g) = φ₂ (FreeFrame.of g)) : φ₁ = φ₂ := by
  have hprin : ∀ F : Finset G, φ₁ (FreeFrame.principal F) = φ₂ (FreeFrame.principal F) := by
    intro F; classical
    induction F using Finset.induction_on with
    | empty => simp
    | insert g s _ ih =>
      rw [← Finset.singleton_union, principal_union, map_inf, map_inf,
        principal_singleton, h g, ih]
  refine DFunLike.ext _ _ fun U ↦ ?_
  rw [eq_sSup_principal U, map_sSup, map_sSup]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨_, ⟨F, hFU, rfl⟩, rfl⟩
    rw [hprin F]
    exact le_sSup ⟨_, ⟨F, hFU, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨F, hFU, rfl⟩, rfl⟩
    rw [← hprin F]
    exact le_sSup ⟨_, ⟨F, hFU, rfl⟩, rfl⟩

end UniversalProperty

section Compactness

variable {G : Type u}

/-- Every principal element `FreeFrame.principal F` is compact in `FreeFrame G`. -/
theorem isCompactElement_principal (F : Finset G) :
    IsCompactElement (FreeFrame.principal F) := by
  intro 𝒮 U _ _ hlub hle
  obtain ⟨V, hV𝒮, hFV⟩ := mem_sSup.mp (hlub.sSup_eq ▸ principal_le_iff.mp hle)
  exact ⟨V, hV𝒮, principal_le_iff.mpr hFV⟩

/-- Every finite join of principal elements `FreeFrame.finsetCompact S` is compact. -/
theorem isCompactElement_finsetCompact (S : Finset (Finset G)) :
    IsCompactElement (FreeFrame.finsetCompact S) := by
  classical
  have heq : FreeFrame.finsetCompact S = S.sup FreeFrame.principal := by
    ext F'; rw [mem_finsetCompact_iff]
    induction S using Finset.induction_on with
    | empty => simp
    | insert F T _ ih =>
      rw [Finset.sup_insert, mem_sup, mem_principal_iff, ← ih]
      simp [or_and_right, exists_or]
  rw [heq]
  clear heq
  induction S using Finset.induction_on with
  | empty => simp [IsCompactElement.bot]
  | insert F T _ ih => rw [Finset.sup_insert]; exact (isCompactElement_principal F).sup ih

/-- Every free frame `FreeFrame G` is compactly generated (`IsCompactlyGenerated`). -/
instance instIsCompactlyGenerated : IsCompactlyGenerated (FreeFrame G) where
  exists_isLUB U :=
    ⟨FreeFrame.principal '' (U : Set (Finset G)),
      by rintro _ ⟨F, _, rfl⟩; exact isCompactElement_principal F,
      by conv_rhs => rw [eq_sSup_principal U]
         exact isLUB_sSup _⟩

end Compactness

end FreeFrame

/-! ### Free frame on a preorder (Alexandrov lower-set frame) -/

/-- The Alexandrov lower-set frame `FreePosetFrame P = LowerSet P` on a preorder `P : Type u`. -/
@[expose] def FreePosetFrame (P : Type u) [Preorder P] : Type u := LowerSet P

namespace FreePosetFrame

section Basic

variable {P : Type u} [Preorder P]

/-- `Order.Frame` structure on `FreePosetFrame P` inherited from `LowerSet P`. -/
instance instFrame : Order.Frame (FreePosetFrame P) :=
  inferInstanceAs (Order.Frame (LowerSet P))

/-- `SetLike` structure identifying `U : FreePosetFrame P` with its underlying lower set. -/
instance instSetLike : SetLike (FreePosetFrame P) P :=
  inferInstanceAs (SetLike (LowerSet P) P)

/-- Extensionality for elements of `FreePosetFrame P`. -/
@[ext] theorem ext {U V : FreePosetFrame P} (h : ∀ p : P, p ∈ U ↔ p ∈ V) : U = V :=
  SetLike.ext h

/-- Order relation on `FreePosetFrame P` is inclusion of lower sets. -/
theorem le_iff {U V : FreePosetFrame P} : U ≤ V ↔ ∀ p ∈ U, p ∈ V := Iff.rfl

/-- Downward closure of elements of `FreePosetFrame P`. -/
theorem mem_of_le {U : FreePosetFrame P} {p q : P} (hp : p ∈ U) (hqp : q ≤ p) : q ∈ U :=
  LowerSet.lower (U : LowerSet P) hqp hp

/-- Every element of `P` belongs to `⊤ : FreePosetFrame P`. -/
@[simp] theorem mem_top (p : P) : p ∈ (⊤ : FreePosetFrame P) := trivial

/-- No element of `P` belongs to `⊥ : FreePosetFrame P`. -/
@[simp] theorem not_mem_bot (p : P) : p ∉ (⊥ : FreePosetFrame P) := id

/-- Membership in a binary meet in `FreePosetFrame P`. -/
@[simp, grind =] theorem mem_inf {U V : FreePosetFrame P} {p : P} :
    p ∈ U ⊓ V ↔ p ∈ U ∧ p ∈ V := Iff.rfl

/-- Membership in a binary join in `FreePosetFrame P`. -/
@[simp, grind =] theorem mem_sup {U V : FreePosetFrame P} {p : P} :
    p ∈ U ⊔ V ↔ p ∈ U ∨ p ∈ V := Iff.rfl

/-- Membership in an arbitrary supremum in `FreePosetFrame P`. -/
@[simp, grind =] theorem mem_sSup {𝒮 : Set (FreePosetFrame P)} {p : P} :
    p ∈ sSup 𝒮 ↔ ∃ U ∈ 𝒮, p ∈ U :=
  LowerSet.mem_sSup_iff

/-- Membership in an indexed supremum in `FreePosetFrame P`. -/
@[simp, grind =] theorem mem_iSup {ι : Sort*} {f : ι → FreePosetFrame P} {p : P} :
    p ∈ (⨆ i, f i) ↔ ∃ i, p ∈ f i := by
  rw [iSup, mem_sSup]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨f i, ⟨i, rfl⟩, hi⟩⟩

/-- Canonical principal lower-set embedding `of : P →o FreePosetFrame P`. -/
def of : P →o FreePosetFrame P where
  toFun p := LowerSet.Iic p
  monotone' _ _ hpq _ hxp := le_trans hxp hpq

/-- Unfolding equation for `FreePosetFrame.of`. -/
theorem of_def : ⇑(FreePosetFrame.of (P := P)) = fun p : P ↦ LowerSet.Iic p := by
  dsimp [of]; rfl

/-- Membership characterization of `FreePosetFrame.of p`. -/
@[simp, grind =] theorem mem_of_iff (p q : P) : q ∈ FreePosetFrame.of p ↔ q ≤ p := by
  dsimp [of]; exact Iff.rfl

/-- Adjunction characterization `FreePosetFrame.of p ≤ U ↔ p ∈ U`. -/
theorem of_le_iff {p : P} {U : FreePosetFrame P} : FreePosetFrame.of p ≤ U ↔ p ∈ U :=
  ⟨fun h ↦ h ((mem_of_iff p p).mpr le_rfl),
   fun hp _ hqp ↦ U.mem_of_le hp ((mem_of_iff p _).mp hqp)⟩

/-- Every element `U : FreePosetFrame P` is the supremum of `FreePosetFrame.of p` for `p ∈ U`. -/
theorem eq_sSup_of (U : FreePosetFrame P) :
    U = sSup (FreePosetFrame.of '' (U : Set P)) := by
  ext q
  simp only [mem_sSup, Set.mem_image, SetLike.mem_coe, exists_exists_and_eq_and, mem_of_iff]
  exact ⟨fun hq ↦ ⟨q, hq, le_rfl⟩, fun ⟨_, hpU, hqp⟩ ↦ U.mem_of_le hpU hqp⟩

/-- Decomposition of `of p ⊓ of q` in `FreePosetFrame P` as the join over common lower bounds. -/
theorem of_inf_of (p q : P) :
    FreePosetFrame.of p ⊓ FreePosetFrame.of q =
      ⨆ r ∈ Set.Iic p ∩ Set.Iic q, FreePosetFrame.of r := by
  ext x
  simp only [mem_inf, mem_of_iff, mem_iSup, Set.mem_inter_iff]
  exact ⟨fun ⟨hxp, hxq⟩ ↦ ⟨x, ⟨hxp, hxq⟩, le_rfl⟩,
    fun ⟨_, ⟨hrp, hrq⟩, hxr⟩ ↦ ⟨hxr.trans hrp, hxr.trans hrq⟩⟩

end Basic

section UniversalProperty

variable {P : Type u} [Preorder P]

/-- Unconditional join-preserving extension of `f : P →o M` to `sSupHom (FreePosetFrame P) M`. -/
def liftSup {M : Type v} [CompleteLattice M] (f : P →o M) :
    sSupHom (FreePosetFrame P) M where
  toFun U := ⨆ p ∈ U, f p
  map_sSup' 𝒮 := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun p hp ↦ ?_
      obtain ⟨U, hU𝒮, hpU⟩ := mem_sSup.mp hp
      exact (le_iSup₂ (f := fun q (_ : q ∈ U) ↦ f q) p hpU).trans (le_sSup ⟨U, hU𝒮, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨U, hU𝒮, rfl⟩
      refine iSup₂_le fun p hpU ↦ ?_
      exact le_iSup₂ (f := fun q (_ : q ∈ sSup 𝒮) ↦ f q) p (mem_sSup.mpr ⟨U, hU𝒮, hpU⟩)

/-- Pointwise evaluation formula for `FreePosetFrame.liftSup`. -/
theorem liftSup_apply {M : Type v} [CompleteLattice M] (f : P →o M)
    (U : FreePosetFrame P) : FreePosetFrame.liftSup f U = ⨆ p ∈ U, f p := by
  dsimp [liftSup]

/-- `FreePosetFrame.liftSup f` extends `f` along `FreePosetFrame.of`. -/
@[simp] theorem liftSup_of {M : Type v} [CompleteLattice M] (f : P →o M) (p : P) :
    FreePosetFrame.liftSup f (FreePosetFrame.of p) = f p := by
  rw [liftSup_apply]
  exact le_antisymm (iSup₂_le fun _ hq ↦ f.monotone ((mem_of_iff p _).mp hq))
    (le_iSup₂ (f := fun q (_ : q ∈ FreePosetFrame.of p) ↦ f q) p ((mem_of_iff p p).mpr le_rfl))

/-- Flatness predicate on `f : P →o M`: `⨆ p, f p = ⊤` and
`f p ⊓ f q ≤ ⨆ r ∈ Set.Iic p ∩ Set.Iic q, f r`. -/
def IsFlat {M : Type v} [Order.Frame M] (f : P →o M) : Prop :=
  (⨆ p : P, f p) = ⊤ ∧ ∀ p q : P, f p ⊓ f q ≤ ⨆ r ∈ Set.Iic p ∩ Set.Iic q, f r

/-- Unfolding equation for `FreePosetFrame.IsFlat`. -/
theorem isFlat_def {M : Type v} [Order.Frame M] (f : P →o M) :
    FreePosetFrame.IsFlat f =
      ((⨆ p : P, f p) = ⊤ ∧ ∀ p q : P, f p ⊓ f q ≤ ⨆ r ∈ Set.Iic p ∩ Set.Iic q, f r) := by
  dsimp [IsFlat]

/-- Equivalence characterization of `FreePosetFrame.IsFlat`. -/
@[simp, grind =] theorem isFlat_iff {M : Type v} [Order.Frame M] {f : P →o M} :
    FreePosetFrame.IsFlat f ↔
      (⨆ p : P, f p) = ⊤ ∧ ∀ p q : P, f p ⊓ f q ≤ ⨆ r ∈ Set.Iic p ∩ Set.Iic q, f r := Iff.rfl

/-- Frame homomorphism extension of a flat monotone map `f : P →o M`. -/
def lift {M : Type v} [Order.Frame M] (f : P →o M) (hf : FreePosetFrame.IsFlat f) :
    FrameHom (FreePosetFrame P) M where
  toFun U := FreePosetFrame.liftSup f U
  map_inf' U V := by
    refine le_antisymm (le_inf (OrderHomClass.mono (FreePosetFrame.liftSup f) inf_le_left)
      (OrderHomClass.mono (FreePosetFrame.liftSup f) inf_le_right)) ?_
    simp only [liftSup_apply]; rw [iSup₂_inf_eq]
    refine iSup₂_le fun p hpU ↦ ?_
    rw [inf_iSup₂_eq]
    refine iSup₂_le fun q hqV ↦ (hf.2 p q).trans (iSup₂_le fun r hr ↦ ?_)
    have hrUV : r ∈ U ⊓ V := mem_inf.mpr ⟨U.mem_of_le hpU hr.1, V.mem_of_le hqV hr.2⟩
    exact le_iSup₂ (f := fun s (_ : s ∈ U ⊓ V) ↦ f s) r hrUV
  map_top' := by
    have htop : (⨆ p ∈ (⊤ : FreePosetFrame P), f p) = ⨆ p : P, f p :=
      le_antisymm (iSup₂_le fun p _ ↦ le_iSup f p)
        (iSup_le fun p ↦ le_iSup₂ (f := fun q (_ : q ∈ (⊤ : FreePosetFrame P)) ↦ f q)
          p (mem_top p))
    exact htop.trans hf.1
  map_sSup' := (FreePosetFrame.liftSup f).map_sSup'

/-- Unfolding equation for `FreePosetFrame.lift`. -/
theorem lift_def {M : Type v} [Order.Frame M] (f : P →o M) (hf : FreePosetFrame.IsFlat f) :
    ⇑(FreePosetFrame.lift f hf) = fun U : FreePosetFrame P ↦ ⨆ p ∈ U, f p := by
  ext U; dsimp [lift]; exact liftSup_apply f U

/-- Pointwise evaluation formula for `FreePosetFrame.lift`. -/
theorem lift_apply {M : Type v} [Order.Frame M] (f : P →o M)
    (hf : FreePosetFrame.IsFlat f) (U : FreePosetFrame P) :
    FreePosetFrame.lift f hf U = ⨆ p ∈ U, f p := by
  dsimp [lift]; exact liftSup_apply f U

/-- `FreePosetFrame.lift f hf` extends `f` along `FreePosetFrame.of`. -/
@[simp] theorem lift_of {M : Type v} [Order.Frame M] (f : P →o M)
    (hf : FreePosetFrame.IsFlat f) (p : P) :
    FreePosetFrame.lift f hf (FreePosetFrame.of p) = f p := by
  rw [lift_apply]; exact liftSup_of f p

/-- `f : P →o M` extends to a frame homomorphism out of `FreePosetFrame P` iff `f` is flat. -/
theorem isFlat_iff_exists_frameHom {M : Type v} [Order.Frame M] (f : P →o M) :
    FreePosetFrame.IsFlat f ↔
      ∃ φ : FrameHom (FreePosetFrame P) M, ∀ p : P, φ (FreePosetFrame.of p) = f p := by
  refine ⟨fun hf ↦ ⟨FreePosetFrame.lift f hf, lift_of f hf⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  refine ⟨?_, fun p q ↦ ?_⟩
  · have htop : (⊤ : FreePosetFrame P) = ⨆ p : P, FreePosetFrame.of p := by
      ext q
      simp only [mem_top, mem_iSup, mem_of_iff, true_iff]
      exact ⟨q, le_rfl⟩
    calc (⨆ p : P, f p) = ⨆ p : P, φ (FreePosetFrame.of p) := by simp only [hφ]
      _ = φ (⨆ p : P, FreePosetFrame.of p) := (map_iSup φ _).symm
      _ = ⊤ := by rw [← htop, map_top]
  · calc f p ⊓ f q = φ (FreePosetFrame.of p ⊓ FreePosetFrame.of q) := by
            rw [map_inf, hφ, hφ]
      _ ≤ ⨆ r ∈ Set.Iic p ∩ Set.Iic q, f r := by
            rw [of_inf_of]; simp only [map_iSup, hφ]; exact le_rfl

/-- Uniqueness of frame homomorphisms out of `FreePosetFrame P`. -/
theorem hom_ext {M : Type v} [Order.Frame M] {φ₁ φ₂ : FrameHom (FreePosetFrame P) M}
    (h : ∀ p : P, φ₁ (FreePosetFrame.of p) = φ₂ (FreePosetFrame.of p)) : φ₁ = φ₂ := by
  refine DFunLike.ext _ _ fun U ↦ ?_
  rw [eq_sSup_of U, map_sSup, map_sSup]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨_, ⟨p, hpU, rfl⟩, rfl⟩
    rw [h p]
    exact le_sSup ⟨_, ⟨p, hpU, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨p, hpU, rfl⟩, rfl⟩
    rw [← h p]
    exact le_sSup ⟨_, ⟨p, hpU, rfl⟩, rfl⟩

/-- When `H` is a meet-semilattice with top, every `InfTopHom H M` extends uniquely to a frame
homomorphism `FreePosetFrame.liftInfTop f`. -/
def liftInfTop {H : Type u} [SemilatticeInf H] [OrderTop H] {M : Type v} [Order.Frame M]
    (f : InfTopHom H M) : FrameHom (FreePosetFrame H) M :=
  FreePosetFrame.lift (OrderHom.ofClass f)
    ⟨top_unique ((map_top f).symm.le.trans (le_iSup (fun x : H ↦ f x) ⊤)), fun p q ↦ by
      change f p ⊓ f q ≤ ⨆ r ∈ Set.Iic p ∩ Set.Iic q, f r
      rw [← map_inf]
      exact le_iSup₂ (f := fun r (_ : r ∈ Set.Iic p ∩ Set.Iic q) ↦ f r) (p ⊓ q)
        ⟨inf_le_left, inf_le_right⟩⟩

/-- `FreePosetFrame.liftInfTop f` extends `f` along `FreePosetFrame.of`. -/
@[simp] theorem liftInfTop_of {H : Type u} [SemilatticeInf H] [OrderTop H] {M : Type v}
    [Order.Frame M] (f : InfTopHom H M) (p : H) :
    FreePosetFrame.liftInfTop f (FreePosetFrame.of p) = f p := by
  dsimp [liftInfTop]; exact lift_of (OrderHom.ofClass f) _ p

end UniversalProperty

section PointDuality

private def ptToIdealDual {P : Type u} [Preorder P] (φ : FrameHom (FreePosetFrame P) Prop) :
    Order.Ideal Pᵒᵈ where
  carrier := {x : Pᵒᵈ | φ (FreePosetFrame.of (OrderDual.ofDual x))}
  lower' _ _ hle hx := by
    have hle' : OrderDual.ofDual _ ≤ OrderDual.ofDual _ := OrderDual.toDual_le_toDual.mp hle
    exact OrderHomClass.mono φ (FreePosetFrame.of.monotone hle') hx
  nonempty' := by
    have htop : (⊤ : FreePosetFrame P) = ⨆ p : P, FreePosetFrame.of p := by
      ext q; simp only [mem_top, mem_iSup, mem_of_iff, true_iff]; exact ⟨q, le_rfl⟩
    have h1 : φ (⨆ p : P, FreePosetFrame.of p) := htop ▸ (map_top φ).symm ▸ trivial
    obtain ⟨p, hp⟩ := by simpa only [map_iSup, iSup_Prop_eq] using h1
    exact ⟨OrderDual.toDual p, hp⟩
  directed' x hx y hy := by
    have hinf : φ (FreePosetFrame.of (OrderDual.ofDual x) ⊓
        FreePosetFrame.of (OrderDual.ofDual y)) := by
      rw [map_inf]; exact ⟨hx, hy⟩
    rw [of_inf_of] at hinf
    simp only [map_iSup, iSup_Prop_eq, Set.mem_inter_iff] at hinf
    obtain ⟨r, ⟨hrx, hry⟩, hr⟩ := hinf
    exact ⟨OrderDual.toDual r, hr, OrderDual.le_toDual.mpr hrx, OrderDual.le_toDual.mpr hry⟩

private def idealDualToPt {P : Type u} [Preorder P] (I : Order.Ideal Pᵒᵈ) :
    FrameHom (FreePosetFrame P) Prop where
  toFun U := ∃ p : P, OrderDual.toDual p ∈ I ∧ p ∈ U
  map_inf' U V := propext
    ⟨fun ⟨p, hpI, hpUV⟩ ↦ ⟨⟨p, hpI, (mem_inf.mp hpUV).1⟩, ⟨p, hpI, (mem_inf.mp hpUV).2⟩⟩,
     fun ⟨⟨p, hpI, hpU⟩, ⟨q, hqI, hqV⟩⟩ ↦ by
       obtain ⟨z, hzI, hpz, hqz⟩ := I.directed (OrderDual.toDual p) hpI (OrderDual.toDual q) hqI
       exact ⟨OrderDual.ofDual z, hzI, mem_inf.mpr
         ⟨U.mem_of_le hpU (OrderDual.toDual_le_toDual.mp hpz),
          V.mem_of_le hqV (OrderDual.toDual_le_toDual.mp hqz)⟩⟩⟩
  map_top' := propext
    ⟨fun _ ↦ trivial, fun _ ↦ by
      obtain ⟨x, hxI⟩ := I.nonempty
      exact ⟨OrderDual.ofDual x, hxI, mem_top _⟩⟩
  map_sSup' 𝒮 := by
    simp only [mem_sSup, sSup_Prop_eq, Set.mem_image, exists_exists_and_eq_and]
    exact propext ⟨fun ⟨p, hpI, U, hU𝒮, hpU⟩ ↦ ⟨U, hU𝒮, p, hpI, hpU⟩,
      fun ⟨U, hU𝒮, p, hpI, hpU⟩ ↦ ⟨p, hpI, U, hU𝒮, hpU⟩⟩

/-- Order isomorphism identifying localic points `FrameHom (FreePosetFrame P) Prop` with filters of
`P`, i.e., order ideals `Order.Ideal Pᵒᵈ` of the order dual. -/
def ptOrderIsoIdealDual (P : Type u) [Preorder P] :
    FrameHom (FreePosetFrame P) Prop ≃o Order.Ideal Pᵒᵈ where
  toFun := ptToIdealDual
  invFun := idealDualToPt
  left_inv φ := by
    refine FreePosetFrame.hom_ext fun p ↦ propext ?_
    dsimp [ptToIdealDual, idealDualToPt]
    simp only [mem_of_iff]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ OrderHomClass.mono φ (FreePosetFrame.of.monotone hqp) hq,
      fun hp ↦ ⟨p, hp, le_rfl⟩⟩
  right_inv I := by
    ext x
    dsimp [ptToIdealDual, idealDualToPt]
    simp only [mem_of_iff]
    exact ⟨fun ⟨q, hqI, hqx⟩ ↦ I.lower (OrderDual.le_toDual.mpr hqx) hqI,
      fun hxI ↦ ⟨OrderDual.ofDual x, hxI, le_rfl⟩⟩
  map_rel_iff' {φ₁ φ₂} := by
    refine ⟨fun h U hU ↦ ?_, fun h x hx ↦ h (FreePosetFrame.of (OrderDual.ofDual x)) hx⟩
    rw [eq_sSup_of U, map_sSup] at hU ⊢
    simp only [sSup_Prop_eq, Set.mem_image, SetLike.mem_coe, exists_exists_and_eq_and] at hU ⊢
    obtain ⟨p, hpU, hp1⟩ := hU
    exact ⟨p, hpU, h hp1⟩

/-- Order isomorphism identifying localic points `FrameHom (FreePosetFrame Pᵒᵈ) Prop` of the dual
Alexandrov frame with order ideals `Order.Ideal P` of `P`. -/
def ptOrderIsoIdeal (P : Type u) [Preorder P] :
    FrameHom (FreePosetFrame Pᵒᵈ) Prop ≃o Order.Ideal P :=
  ptOrderIsoIdealDual Pᵒᵈ

/-- Evaluation characterization of `FreePosetFrame.ptOrderIsoIdealDual`. -/
@[simp, grind =] theorem mem_ptOrderIsoIdealDual_iff {P : Type u} [Preorder P]
    (φ : FrameHom (FreePosetFrame P) Prop) (p : P) :
    OrderDual.toDual p ∈ ptOrderIsoIdealDual P φ ↔ φ (FreePosetFrame.of p) := by
  dsimp [ptOrderIsoIdealDual, ptToIdealDual]; rfl

/-- Evaluation characterization of `FreePosetFrame.ptOrderIsoIdeal`. -/
@[simp, grind =] theorem mem_ptOrderIsoIdeal_iff {P : Type u} [Preorder P]
    (φ : FrameHom (FreePosetFrame Pᵒᵈ) Prop) (p : P) :
    p ∈ ptOrderIsoIdeal P φ ↔ φ (FreePosetFrame.of (OrderDual.toDual p)) := by
  dsimp [ptOrderIsoIdeal]; exact mem_ptOrderIsoIdealDual_iff φ (OrderDual.toDual p)

end PointDuality

end FreePosetFrame

/-! ### Frame congruences and presentations -/

/-- A frame congruence on a frame `L : Type u` is an equivalence relation compatible with binary
meets and arbitrary suprema. -/
@[ext]
structure FrameCon (L : Type u) [Order.Frame L] extends Setoid L where
  /-- Compatibility with binary meets. -/
  inf' : ∀ {a₁ b₁ a₂ b₂ : L}, r a₁ b₁ → r a₂ b₂ → r (a₁ ⊓ a₂) (b₁ ⊓ b₂)
  /-- Compatibility with arbitrary suprema indexed by types in `Type u`. -/
  iSup' : ∀ {ι : Type u} {f g : ι → L}, (∀ i : ι, r (f i) (g i)) → r (⨆ i, f i) (⨆ i, g i)

namespace FrameCon

section CongruenceLattice

variable {L : Type u} [Order.Frame L]

/-- View a frame congruence `c : FrameCon L` as a binary relation `L → L → Prop`. -/
instance instCoeFun : CoeFun (FrameCon L) (fun _ ↦ L → L → Prop) := ⟨fun c ↦ c.r⟩

/-- Reflexivity of a frame congruence. -/
theorem refl (c : FrameCon L) (a : L) : c a a := c.iseqv.refl a

/-- Symmetry of a frame congruence. -/
theorem symm {c : FrameCon L} {a b : L} (h : c a b) : c b a := c.iseqv.symm h

/-- Transitivity of a frame congruence. -/
theorem trans {c : FrameCon L} {a b d : L} (h₁ : c a b) (h₂ : c b d) : c a d :=
  c.iseqv.trans h₁ h₂

/-- Congruence under suprema indexed by an arbitrary `Sort*` universe. -/
theorem iSup_sort (c : FrameCon L) {ι : Sort*} {f g : ι → L} (h : ∀ i : ι, c (f i) (g i)) :
    c (⨆ i, f i) (⨆ i, g i) := by
  let I := {p : L × L // ∃ i : ι, f i = p.1 ∧ g i = p.2}
  have h1 : (⨆ i : ι, f i) = ⨆ x : I, x.val.1 :=
    le_antisymm (iSup_le fun i ↦ le_iSup (fun x : I ↦ x.val.1) ⟨(f i, g i), i, rfl, rfl⟩)
      (iSup_le fun ⟨_, i, h1, _⟩ ↦ h1 ▸ le_iSup f i)
  have h2 : (⨆ i : ι, g i) = ⨆ x : I, x.val.2 :=
    le_antisymm (iSup_le fun i ↦ le_iSup (fun x : I ↦ x.val.2) ⟨(f i, g i), i, rfl, rfl⟩)
      (iSup_le fun ⟨_, i, _, h2⟩ ↦ h2 ▸ le_iSup g i)
  rw [h1, h2]
  refine c.iSup' fun x ↦ ?_
  obtain ⟨_, i, h1', h2'⟩ := x
  dsimp only
  rw [← h1', ← h2']
  exact h i

/-- Compatibility with binary joins. -/
theorem sup' (c : FrameCon L) {a₁ b₁ a₂ b₂ : L} (h₁ : c a₁ b₁) (h₂ : c a₂ b₂) :
    c (a₁ ⊔ a₂) (b₁ ⊔ b₂) := by
  have heq : ∀ x y : L, x ⊔ y = ⨆ b : Bool, cond b x y := fun x y ↦
    le_antisymm (sup_le (le_iSup (fun b : Bool ↦ cond b x y) true)
      (le_iSup (fun b : Bool ↦ cond b x y) false)) (iSup_le fun b ↦ by cases b <;> simp)
  rw [heq a₁ a₂, heq b₁ b₂]
  exact c.iSup_sort fun b ↦ by cases b <;> assumption

/-- Partial order on `FrameCon L` by inclusion of congruence relations. -/
instance instPartialOrder : PartialOrder (FrameCon L) where
  le c₁ c₂ := ∀ a b : L, c₁ a b → c₂ a b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ a b h := h₂₃ a b (h₁₂ a b h)
  le_antisymm _ _ h₁₂ h₂₁ := by ext a b; exact ⟨h₁₂ a b, h₂₁ a b⟩

/-- Order relation on `FrameCon L` is pointwise implication. -/
theorem le_iff {c₁ c₂ : FrameCon L} : c₁ ≤ c₂ ↔ ∀ a b : L, c₁ a b → c₂ a b := Iff.rfl

/-- Infimum of a set of frame congruences. -/
instance instInfSet : InfSet (FrameCon L) where
  sInf 𝒞 :=
    { r := fun a b ↦ ∀ c ∈ 𝒞, c a b
      iseqv := ⟨fun a c _ ↦ c.refl a, fun h c hc ↦ c.symm (h c hc),
        fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc)⟩
      inf' := fun h₁ h₂ c hc ↦ c.inf' (h₁ c hc) (h₂ c hc)
      iSup' := fun h c hc ↦ c.iSup' fun i ↦ h i c hc }

/-- Characterization of `sInf` in `FrameCon L`. -/
theorem rel_sInf_iff {𝒞 : Set (FrameCon L)} {a b : L} :
    sInf 𝒞 a b ↔ ∀ c ∈ 𝒞, c a b := Iff.rfl

/-- Complete lattice structure on `FrameCon L`. -/
instance instCompleteLattice : CompleteLattice (FrameCon L) :=
  completeLatticeOfInf (FrameCon L) fun _ ↦
    ⟨fun _ hc _ _ h ↦ h _ hc, fun _ hb _ _ h _ hc ↦ hb hc _ _ h⟩

/-- The smallest frame congruence on `L` containing a relation `R : Set (L × L)`. -/
def generate (R : Set (L × L)) : FrameCon L :=
  sInf {c : FrameCon L | ∀ p ∈ R, c p.1 p.2}

/-- Unfolding equation for `FrameCon.generate`. -/
theorem generate_def (R : Set (L × L)) :
    FrameCon.generate R = sInf {c : FrameCon L | ∀ p ∈ R, c p.1 p.2} := by
  dsimp [generate]

/-- Every pair `p ∈ R` is related by `FrameCon.generate R`. -/
theorem rel_generate_of_mem {R : Set (L × L)} {p : L × L} (hp : p ∈ R) :
    FrameCon.generate R p.1 p.2 :=
  fun _ hc ↦ hc p hp

/-- Universal property of `FrameCon.generate R`: `generate R ≤ c ↔ ∀ p ∈ R, c p.1 p.2`. -/
theorem generate_le_iff {R : Set (L × L)} {c : FrameCon L} :
    FrameCon.generate R ≤ c ↔ ∀ p ∈ R, c p.1 p.2 :=
  ⟨fun h p hp ↦ h p.1 p.2 (rel_generate_of_mem hp), fun h _ _ hab ↦ hab c h⟩

end CongruenceLattice

section QuotientFrame

variable {L : Type u} [Order.Frame L]

/-- The quotient carrier `c.Quotient` of a frame `L` by a frame congruence `c : FrameCon L`. -/
@[expose] def Quotient (c : FrameCon L) : Type u := _root_.Quotient c.toSetoid

/-- Canonical projection `L → c.Quotient`. -/
@[expose] def toQuotient (c : FrameCon L) (a : L) : c.Quotient := _root_.Quotient.mk c.toSetoid a

/-- Induction principle for `c.Quotient`. -/
@[elab_as_elim]
theorem ind {c : FrameCon L} {motive : c.Quotient → Prop} (h : ∀ a : L, motive (toQuotient c a))
    (q : c.Quotient) : motive q :=
  _root_.Quotient.ind h q

/-- Surjectivity of `FrameCon.toQuotient`. -/
theorem toQuotient_surjective (c : FrameCon L) : Function.Surjective (toQuotient c) :=
  _root_.Quotient.mk_surjective

/-- Soundness of `FrameCon.toQuotient`. -/
theorem sound {c : FrameCon L} {a b : L} (h : c a b) : toQuotient c a = toQuotient c b :=
  _root_.Quotient.sound h

/-- Exactness of `FrameCon.toQuotient`. -/
theorem exact {c : FrameCon L} {a b : L} (h : toQuotient c a = toQuotient c b) : c a b :=
  _root_.Quotient.exact h

/-- Equality characterization in `c.Quotient`. -/
@[simp, grind =] theorem eq_iff {c : FrameCon L} {a b : L} :
    toQuotient c a = toQuotient c b ↔ c a b :=
  ⟨exact, sound⟩

/-- Partial order on `c.Quotient` defined via `q₁ ≤ q₂ ↔ q₁ ⊓ q₂ = q₁`. -/
instance instPartialOrderQuotient (c : FrameCon L) : PartialOrder c.Quotient where
  le q₁ q₂ := _root_.Quotient.lift₂ (fun a b ↦ toQuotient c (a ⊓ b))
    (fun _ _ _ _ h₁ h₂ ↦ sound (c.inf' h₁ h₂)) q₁ q₂ = q₁
  le_refl := ind fun a ↦ congrArg (toQuotient c) (inf_idem a)
  le_trans q₁ q₂ q₃ h₁₂ h₂₃ := by
    let infQ := _root_.Quotient.lift₂ (fun a b ↦ toQuotient c (a ⊓ b))
      (fun _ _ _ _ h₁ h₂ ↦ sound (c.inf' h₁ h₂))
    have hassoc : infQ (infQ q₁ q₂) q₃ = infQ q₁ (infQ q₂ q₃) :=
      ind (fun a ↦ ind (fun b ↦ ind (fun d ↦ congrArg (toQuotient c) (inf_assoc a b d)) q₃) q₂) q₁
    change infQ q₁ q₂ = q₁ at h₁₂
    change infQ q₂ q₃ = q₂ at h₂₃
    change infQ q₁ q₃ = q₁
    calc infQ q₁ q₃ = infQ (infQ q₁ q₂) q₃ := by rw [h₁₂]
      _ = infQ q₁ (infQ q₂ q₃) := hassoc
      _ = infQ q₁ q₂ := by rw [h₂₃]
      _ = q₁ := h₁₂
  le_antisymm q₁ q₂ h₁₂ h₂₁ := by
    let infQ := _root_.Quotient.lift₂ (fun a b ↦ toQuotient c (a ⊓ b))
      (fun _ _ _ _ h₁ h₂ ↦ sound (c.inf' h₁ h₂))
    have hcomm : infQ q₁ q₂ = infQ q₂ q₁ :=
      ind (fun a ↦ ind (fun b ↦ congrArg (toQuotient c) (inf_comm a b)) q₂) q₁
    change infQ q₁ q₂ = q₁ at h₁₂
    change infQ q₂ q₁ = q₂ at h₂₁
    calc q₁ = infQ q₁ q₂ := h₁₂.symm
      _ = infQ q₂ q₁ := hcomm
      _ = q₂ := h₂₁

/-- Order relation on `c.Quotient` expressed via `c (a ⊓ b) a`. -/
theorem toQuotient_le_iff {c : FrameCon L} {a b : L} :
    toQuotient c a ≤ toQuotient c b ↔ c (a ⊓ b) a :=
  eq_iff

/-- Congruence compatibility of suprema of elements below `b`. -/
theorem sSup_rel_aux (c : FrameCon L) (P : L → Prop) (b : L)
    (h : ∀ a : L, P a → c (a ⊓ b) a) : c (sSup {a : L | P a} ⊓ b) (sSup {a : L | P a}) := by
  have hsup : c (⨆ x : {x : L // P x}, x.val ⊓ b) (⨆ x : {x : L // P x}, x.val) :=
    c.iSup_sort fun x ↦ h x.val x.property
  have heq₁ : (⨆ x : {x : L // P x}, x.val) = sSup {x : L | P x} :=
    le_antisymm (iSup_le fun x ↦ le_sSup x.property)
      (sSup_le fun x hx ↦ le_iSup (fun y : {y : L // P y} ↦ y.val) ⟨x, hx⟩)
  have heq₂ : (⨆ x : {x : L // P x}, x.val ⊓ b) = sSup {x : L | P x} ⊓ b := by
    rw [← heq₁, iSup_inf_eq]
  rwa [heq₁, heq₂] at hsup

/-- Complete lattice structure on `c.Quotient`, extending `instPartialOrderQuotient`. -/
noncomputable instance instCompleteLatticeQuotient (c : FrameCon L) :
    CompleteLattice c.Quotient where
  __ := instPartialOrderQuotient c
  sup q₁ q₂ := _root_.Quotient.lift₂ (fun a b ↦ toQuotient c (a ⊔ b))
    (fun _ _ _ _ h₁ h₂ ↦ sound (c.sup' h₁ h₂)) q₁ q₂
  le_sup_left := ind fun a ↦ ind fun b ↦ congrArg (toQuotient c) (inf_of_le_left le_sup_left)
  le_sup_right := ind fun a ↦ ind fun b ↦ congrArg (toQuotient c) (inf_of_le_left le_sup_right)
  sup_le q₁ q₂ q₃ := by
    refine ind (fun a ↦ ind (fun b ↦ ind (fun d h₁ h₂ ↦ toQuotient_le_iff.mpr ?_) q₃) q₂) q₁
    rw [inf_sup_right]
    exact c.sup' (toQuotient_le_iff.mp h₁) (toQuotient_le_iff.mp h₂)
  inf q₁ q₂ := _root_.Quotient.lift₂ (fun a b ↦ toQuotient c (a ⊓ b))
    (fun _ _ _ _ h₁ h₂ ↦ sound (c.inf' h₁ h₂)) q₁ q₂
  inf_le_left := ind fun a ↦ ind fun b ↦
    congrArg (toQuotient c) (by ac_rfl)
  inf_le_right := ind fun a ↦ ind fun b ↦
    congrArg (toQuotient c) (by ac_rfl)
  le_inf q₁ q₂ q₃ := by
    refine ind (fun d ↦ ind (fun a ↦ ind (fun b h₁ h₂ ↦ toQuotient_le_iff.mpr ?_) q₃) q₂) q₁
    have h12 : c ((d ⊓ a) ⊓ (d ⊓ b)) (d ⊓ d) :=
      c.inf' (toQuotient_le_iff.mp h₁) (toQuotient_le_iff.mp h₂)
    have hassoc : (d ⊓ a) ⊓ (d ⊓ b) = d ⊓ (a ⊓ b) := by
      calc (d ⊓ a) ⊓ (d ⊓ b) = (d ⊓ d) ⊓ (a ⊓ b) := by ac_rfl
        _ = d ⊓ (a ⊓ b) := by rw [inf_idem]
    rwa [hassoc, inf_idem] at h12
  sSup S := toQuotient c (sSup {a : L | toQuotient c a ∈ S})
  isLUB_sSup S :=
    ⟨fun q hqS ↦ ind (fun a haS ↦ toQuotient_le_iff.mpr (by
        rw [inf_of_le_left (le_sSup (s := {x : L | toQuotient c x ∈ S}) haS)]))
        q hqS,
     fun q hq ↦ ind (fun b hb ↦ toQuotient_le_iff.mpr
        (sSup_rel_aux c (fun a ↦ toQuotient c a ∈ S) b fun a ha ↦
          toQuotient_le_iff.mp (hb ha))) q hq⟩
  sInf S := toQuotient c (sSup {a : L | ∀ q ∈ S, toQuotient c a ≤ q})
  isGLB_sInf S :=
    ⟨fun q hqS ↦ ind (fun b hbS ↦ toQuotient_le_iff.mpr
        (sSup_rel_aux c (fun a ↦ ∀ r ∈ S, toQuotient c a ≤ r) b fun a ha ↦
          toQuotient_le_iff.mp (ha (toQuotient c b) hbS))) q hqS,
     fun q hq ↦ ind (fun a ha ↦ toQuotient_le_iff.mpr (by
        rw [inf_of_le_left (le_sSup (s := {x : L | ∀ r ∈ S, toQuotient c x ≤ r})
          fun _ hrS ↦ ha hrS)])) q hq⟩
  top := toQuotient c ⊤
  le_top := ind fun a ↦ congrArg (toQuotient c) (inf_top_eq a)
  bot := toQuotient c ⊥
  bot_le := ind fun a ↦ congrArg (toQuotient c) (bot_inf_eq a)

/-- `Order.Frame` structure on the quotient `c.Quotient`. -/
noncomputable instance instFrameQuotient (c : FrameCon L) : Order.Frame c.Quotient :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun q S ↦ by
        refine ind (fun b ↦ ?_) q
        let R : c.Quotient := ⨆ r ∈ S, toQuotient c b ⊓ r
        have hle : (⨆ a ∈ {a : L | toQuotient c a ∈ S}, b ⊓ a) ≤
            sSup {x : L | toQuotient c x ≤ R} :=
          iSup₂_le fun a ha ↦ le_sSup (le_iSup₂ (f := fun r (_ : r ∈ S) ↦ toQuotient c b ⊓ r)
            (toQuotient c a) ha)
        have h1 : toQuotient c (b ⊓ sSup {a : L | toQuotient c a ∈ S}) ≤
            toQuotient c (sSup {x : L | toQuotient c x ≤ R}) := by
          rw [inf_sSup_eq]
          exact toQuotient_le_iff.mpr (by rw [inf_of_le_left hle])
        refine h1.trans ?_
        change toQuotient c (sSup {x : L | toQuotient c x ≤ R}) ≤ R
        refine ind (fun d ↦ toQuotient_le_iff.mpr ?_) R
        exact sSup_rel_aux c (fun x ↦ toQuotient c x ≤ toQuotient c d) d
          fun x hx ↦ toQuotient_le_iff.mp hx }

/-- Canonical surjective quotient frame homomorphism `FrameCon.mkHom c : FrameHom L c.Quotient`. -/
noncomputable def mkHom (c : FrameCon L) : FrameHom L c.Quotient where
  toFun := toQuotient c
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by
    change toQuotient c (sSup S) = toQuotient c (sSup {a : L | toQuotient c a ∈ toQuotient c '' S})
    have hle : sSup S ≤ sSup {a : L | toQuotient c a ∈ toQuotient c '' S} :=
      sSup_le_sSup fun a ha ↦ ⟨a, ha, rfl⟩
    refine sound (c.trans (by rw [← inf_of_le_left hle]) ?_)
    rw [inf_comm]
    refine sSup_rel_aux c (fun a ↦ toQuotient c a ∈ toQuotient c '' S) (sSup S) ?_
    rintro a ⟨b, hbS, hba⟩
    have hab : c a b := c.symm (exact hba)
    have h1 : c (a ⊓ sSup S) (b ⊓ sSup S) := c.inf' hab (c.refl _)
    rw [inf_of_le_left (le_sSup hbS)] at h1
    exact c.trans h1 (c.symm hab)

/-- Pointwise evaluation formula for `FrameCon.mkHom`. -/
theorem mkHom_apply (c : FrameCon L) (a : L) :
    c.mkHom a = toQuotient c a := by
  dsimp [mkHom]; rfl

/-- `FrameCon.mkHom c` is surjective. -/
theorem mkHom_surjective (c : FrameCon L) : Function.Surjective c.mkHom :=
  toQuotient_surjective c

/-- Equality characterization under `FrameCon.mkHom`. -/
theorem mkHom_eq_iff {c : FrameCon L} {a b : L} :
    c.mkHom a = c.mkHom b ↔ c a b := eq_iff

/-- Universal descent of a frame homomorphism `f : FrameHom L M` annihilating `c` to a frame
homomorphism `c.lift f hc : FrameHom c.Quotient M`. -/
noncomputable def lift (c : FrameCon L) {M : Type v} [Order.Frame M] (f : FrameHom L M)
    (hc : ∀ a b : L, c a b → f a = f b) : FrameHom c.Quotient M where
  toFun := _root_.Quotient.lift f hc
  map_inf' q₁ q₂ := ind (fun a ↦ ind (fun b ↦ map_inf f a b) q₂) q₁
  map_top' := map_top f
  map_sSup' S := by
    change f (sSup {a : L | toQuotient c a ∈ S}) = sSup (_root_.Quotient.lift f hc '' S)
    rw [map_sSup]
    refine le_antisymm (sSup_le ?_) (sSup_le ?_)
    · rintro _ ⟨a, ha, rfl⟩; exact le_sSup ⟨toQuotient c a, ha, rfl⟩
    · rintro _ ⟨q, hqS, rfl⟩
      refine ind (fun a haS ↦ ?_) q hqS
      exact le_sSup ⟨a, haS, rfl⟩

/-- `c.lift f hc` factors `f` through `c.mkHom`. -/
@[simp] theorem lift_mkHom (c : FrameCon L) {M : Type v} [Order.Frame M] (f : FrameHom L M)
    (hc : ∀ a b : L, c a b → f a = f b) (a : L) :
    c.lift f hc (c.mkHom a) = f a := by
  dsimp [lift, mkHom]; rfl

/-- Uniqueness of frame homomorphisms out of `c.Quotient`. -/
theorem hom_ext {c : FrameCon L} {M : Type v} [Order.Frame M]
    {φ₁ φ₂ : FrameHom c.Quotient M} (h : ∀ a : L, φ₁ (c.mkHom a) = φ₂ (c.mkHom a)) :
    φ₁ = φ₂ :=
  DFunLike.ext _ _ fun q ↦ ind h q

/-- The kernel frame congruence `Order.FrameCon.ker f` of a frame homomorphism
`f : FrameHom L M`. -/
def ker {M : Type v} [Order.Frame M] (f : FrameHom L M) : FrameCon L where
  r a b := f a = f b
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  inf' h₁ h₂ := by rw [map_inf, map_inf, h₁, h₂]
  iSup' h := by rw [map_iSup, map_iSup]; congr 1; funext i; exact h i

/-- Characterization of `Order.FrameCon.ker`. -/
theorem ker_apply {M : Type v} [Order.Frame M] (f : FrameHom L M) (a b : L) :
    FrameCon.ker f a b ↔ f a = f b := Iff.rfl

end QuotientFrame

end FrameCon

/-- Frame presented by generators `G : Type u` and relations
`R : Set (FreeFrame G × FreeFrame G)`, defined as the quotient `(FrameCon.generate R).Quotient`. -/
@[expose] def FramePresentation (G : Type u) (R : Set (FreeFrame G × FreeFrame G)) : Type u :=
  (FrameCon.generate R).Quotient

namespace FramePresentation

section Basic

variable {G : Type u} {R : Set (FreeFrame G × FreeFrame G)}

/-- `Order.Frame` structure on `FramePresentation G R`. -/
noncomputable instance instFrame : Order.Frame (FramePresentation G R) :=
  FrameCon.instFrameQuotient (FrameCon.generate R)

/-- Canonical surjective quotient homomorphism `FreeFrame G → FramePresentation G R`. -/
noncomputable def quotHom (G : Type u) (R : Set (FreeFrame G × FreeFrame G)) :
    FrameHom (FreeFrame G) (FramePresentation G R) :=
  (FrameCon.generate R).mkHom

/-- Canonical generator image `FramePresentation.of g` in `FramePresentation G R`. -/
noncomputable def of (g : G) : FramePresentation G R :=
  FramePresentation.quotHom G R (FreeFrame.of g)

/-- Unfolding equation for `FramePresentation.of`. -/
theorem of_def (g : G) :
    (FramePresentation.of g : FramePresentation G R) =
      FramePresentation.quotHom G R (FreeFrame.of g) := by
  dsimp [of]

/-- Every defining relation `p ∈ R` holds as an equality in `FramePresentation G R`. -/
theorem rel_eq {p : FreeFrame G × FreeFrame G} (hp : p ∈ R) :
    FramePresentation.quotHom G R p.1 = FramePresentation.quotHom G R p.2 :=
  FrameCon.sound (FrameCon.rel_generate_of_mem hp)

/-- Universal property of `FramePresentation G R`. -/
noncomputable def lift {M : Type v} [Order.Frame M] (f : G → M)
    (hf : ∀ p ∈ R, FreeFrame.lift f p.1 = FreeFrame.lift f p.2) :
    FrameHom (FramePresentation G R) M :=
  (FrameCon.generate R).lift (FreeFrame.lift f)
    ((FrameCon.generate_le_iff (c := FrameCon.ker (FreeFrame.lift f))).mpr hf)

/-- `FramePresentation.lift f hf` factors `FreeFrame.lift f` through `quotHom`. -/
@[simp] theorem lift_quotHom {M : Type v} [Order.Frame M] (f : G → M)
    (hf : ∀ p ∈ R, FreeFrame.lift f p.1 = FreeFrame.lift f p.2) (U : FreeFrame G) :
    FramePresentation.lift f hf (FramePresentation.quotHom G R U) = FreeFrame.lift f U := by
  dsimp [lift, quotHom]
  exact FrameCon.lift_mkHom (FrameCon.generate R) (FreeFrame.lift f) _ U

/-- `FramePresentation.lift f hf` maps each generator `FramePresentation.of g` to `f g`. -/
@[simp] theorem lift_of {M : Type v} [Order.Frame M] (f : G → M)
    (hf : ∀ p ∈ R, FreeFrame.lift f p.1 = FreeFrame.lift f p.2) (g : G) :
    FramePresentation.lift f hf (FramePresentation.of g) = f g := by
  rw [of_def, lift_quotHom, FreeFrame.lift_of]

/-- Uniqueness of frame homomorphisms out of `FramePresentation G R`. -/
theorem hom_ext {M : Type v} [Order.Frame M]
    {φ₁ φ₂ : FrameHom (FramePresentation G R) M}
    (h : ∀ g : G, φ₁ (FramePresentation.of g) = φ₂ (FramePresentation.of g)) : φ₁ = φ₂ := by
  have hcomp : φ₁.comp (FramePresentation.quotHom G R) =
      φ₂.comp (FramePresentation.quotHom G R) := FreeFrame.hom_ext h
  exact FrameCon.hom_ext (c := FrameCon.generate R) fun U ↦ DFunLike.congr_fun hcomp U

end Basic

end FramePresentation

/-! ### Coproduct of a frame with a free frame -/

/-- Coproduct `FreeFrameCoprod L G` of a frame `L : Type u` and the free frame `FreeFrame G` on
`G : Type v`, modeled by monotone functions `(Finset G, ⊆) → L` ordered pointwise. -/
@[ext]
structure FreeFrameCoprod (L : Type u) (G : Type v) [Order.Frame L] : Type (max u v) where
  /-- Underlying monotone function on finite subsets of generators. -/
  toFun : Finset G → L
  /-- Monotonicity with respect to `Finset` inclusion. -/
  monotone' : Monotone toFun

namespace FreeFrameCoprod

section Basic

variable {L : Type u} {G : Type v} [Order.Frame L]

/-- `DFunLike` structure coercing `φ : FreeFrameCoprod L G` to `Finset G → L`. -/
instance instDFunLike : DFunLike (FreeFrameCoprod L G) (Finset G) (fun _ ↦ L) where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

/-- Monotonicity of `φ : FreeFrameCoprod L G`. -/
theorem monotone (φ : FreeFrameCoprod L G) : Monotone φ := φ.monotone'

/-- Pointwise partial order on `FreeFrameCoprod L G`. -/
instance instPartialOrder : PartialOrder (FreeFrameCoprod L G) :=
  PartialOrder.lift (fun φ : FreeFrameCoprod L G ↦ (φ : Finset G → L)) DFunLike.coe_injective

/-- Pointwise order characterization on `FreeFrameCoprod L G`. -/
theorem le_iff {φ ψ : FreeFrameCoprod L G} : φ ≤ ψ ↔ ∀ F : Finset G, φ F ≤ ψ F := Iff.rfl

/-- Pointwise `CompleteLattice` structure on `FreeFrameCoprod L G`. -/
instance instCompleteLattice : CompleteLattice (FreeFrameCoprod L G) where
  sup φ ψ := ⟨fun F ↦ φ F ⊔ ψ F, fun _ _ hsub ↦ sup_le_sup (φ.monotone hsub) (ψ.monotone hsub)⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ F := sup_le (h₁ F) (h₂ F)
  inf φ ψ := ⟨fun F ↦ φ F ⊓ ψ F, fun _ _ hsub ↦ inf_le_inf (φ.monotone hsub) (ψ.monotone hsub)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ F := le_inf (h₁ F) (h₂ F)
  sSup Φ :=
    ⟨fun F ↦ ⨆ φ ∈ Φ, φ F,
     fun _ _ hsub ↦ iSup₂_le fun φ hφ ↦ (φ.monotone hsub).trans
       (le_iSup₂ (f := fun ψ (_ : ψ ∈ Φ) ↦ ψ _) φ hφ)⟩
  isLUB_sSup Φ :=
    ⟨fun _ hφ F ↦ le_iSup₂ (f := fun ψ (_ : ψ ∈ Φ) ↦ ψ F) _ hφ,
     fun _ hψ F ↦ iSup₂_le fun _ hφ ↦ hψ hφ F⟩
  sInf Φ :=
    ⟨fun F ↦ ⨅ φ ∈ Φ, φ F,
     fun _ _ hsub ↦ le_iInf₂ fun φ hφ ↦ (iInf₂_le (f := fun ψ (_ : ψ ∈ Φ) ↦ ψ _) φ hφ).trans
       (φ.monotone hsub)⟩
  isGLB_sInf Φ :=
    ⟨fun _ hφ F ↦ iInf₂_le (f := fun ψ (_ : ψ ∈ Φ) ↦ ψ F) _ hφ,
     fun _ hψ F ↦ le_iInf₂ fun _ hφ ↦ hψ hφ F⟩
  top := ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl⟩
  le_top _ _ := le_top
  bot := ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl⟩
  bot_le _ _ := bot_le

/-- Pointwise evaluation of `⊤` in `FreeFrameCoprod L G`. -/
@[simp, grind =] theorem top_apply (F : Finset G) : (⊤ : FreeFrameCoprod L G) F = ⊤ := rfl

/-- Pointwise evaluation of `⊥` in `FreeFrameCoprod L G`. -/
@[simp, grind =] theorem bot_apply (F : Finset G) : (⊥ : FreeFrameCoprod L G) F = ⊥ := rfl

/-- Pointwise evaluation of `⊓` in `FreeFrameCoprod L G`. -/
@[simp, grind =] theorem inf_apply (φ ψ : FreeFrameCoprod L G) (F : Finset G) :
    (φ ⊓ ψ) F = φ F ⊓ ψ F := rfl

/-- Pointwise evaluation of `⊔` in `FreeFrameCoprod L G`. -/
@[simp, grind =] theorem sup_apply (φ ψ : FreeFrameCoprod L G) (F : Finset G) :
    (φ ⊔ ψ) F = φ F ⊔ ψ F := rfl

/-- Pointwise evaluation of `sSup` in `FreeFrameCoprod L G`. -/
@[simp, grind =] theorem sSup_apply (Φ : Set (FreeFrameCoprod L G)) (F : Finset G) :
    sSup Φ F = ⨆ φ ∈ Φ, φ F := rfl

/-- Pointwise evaluation of `iSup` in `FreeFrameCoprod L G`. -/
@[simp, grind =] theorem iSup_apply {ι : Sort*} (f : ι → FreeFrameCoprod L G) (F : Finset G) :
    (⨆ i, f i) F = ⨆ i, f i F := by
  rw [iSup, sSup_apply]
  refine le_antisymm (iSup₂_le fun _ hi ↦ ?_) (iSup_le fun i ↦ ?_)
  · obtain ⟨i, rfl⟩ := hi
    exact le_iSup (fun j ↦ f j F) i
  · exact le_iSup_of_le (f i)
      (le_iSup (fun (_ : f i ∈ Set.range f) ↦ (f i) F) (Set.mem_range_self i))

/-- `Order.Frame` structure on `FreeFrameCoprod L G`. -/
instance instFrame : Order.Frame (FreeFrameCoprod L G) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun φ Φ F ↦ by
        change (φ ⊓ sSup Φ) F ≤ (⨆ ψ ∈ Φ, φ ⊓ ψ) F
        rw [inf_apply, sSup_apply, inf_iSup₂_eq]
        refine iSup₂_le fun ψ hψ ↦ ?_
        simp only [iSup_apply]
        exact le_iSup₂ (f := fun χ (_ : χ ∈ Φ) ↦ (φ ⊓ χ) F) ψ hψ }

/-- Left coproduct injection `inl : FrameHom L (FreeFrameCoprod L G)`, sending `a ↦ fun _ ↦ a`. -/
def inl : FrameHom L (FreeFrameCoprod L G) where
  toFun a := ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by
    refine DFunLike.ext _ _ fun F ↦ ?_
    rw [sSup_apply, sSup_eq_iSup]
    let g : L → FreeFrameCoprod L G := fun a ↦ ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩
    refine le_antisymm (iSup₂_le fun a haS ↦ ?_) (iSup₂_le fun ψ hψ ↦ ?_)
    · exact le_iSup₂ (f := fun ψ (_ : ψ ∈ g '' S) ↦ ψ F) (g a) ⟨a, haS, rfl⟩
    · obtain ⟨a, haS, rfl⟩ := hψ
      exact le_iSup₂ (f := fun x (_ : x ∈ S) ↦ x) a haS

/-- Pointwise evaluation of `FreeFrameCoprod.inl`. -/
@[simp, grind =] theorem inl_apply (a : L) (F : Finset G) : FreeFrameCoprod.inl a F = a := by
  dsimp [inl]; rfl

/-- Right coproduct injection `inr : FrameHom (FreeFrame G) (FreeFrameCoprod L G)`. -/
noncomputable def inr : FrameHom (FreeFrame G) (FreeFrameCoprod L G) := by
  classical
  let g : FreeFrame G → FreeFrameCoprod L G := fun U ↦
    ⟨fun F ↦ if F ∈ U then (⊤ : L) else ⊥, fun _ _ hsub ↦ by
      dsimp only; split_ifs with h₁ h₂
      · exact le_rfl
      · exact absurd (U.mem_of_subset h₁ hsub) h₂
      · exact bot_le
      · exact le_rfl⟩
  exact
    { toFun := g
      map_inf' := fun U V ↦ by
        refine DFunLike.ext _ _ fun F ↦ ?_
        change (if F ∈ U ⊓ V then (⊤ : L) else ⊥) =
          (if F ∈ U then (⊤ : L) else ⊥) ⊓ (if F ∈ V then (⊤ : L) else ⊥)
        rw [FreeFrame.mem_inf]; split_ifs <;> simp_all
      map_top' := by
        refine DFunLike.ext _ _ fun F ↦ ?_
        change (if F ∈ (⊤ : FreeFrame G) then (⊤ : L) else ⊥) = ⊤; simp
      map_sSup' := fun 𝒮 ↦ by
        refine DFunLike.ext _ _ fun F ↦ ?_
        rw [sSup_apply]
        change (if F ∈ sSup 𝒮 then (⊤ : L) else ⊥) = _
        rw [FreeFrame.mem_sSup]
        split_ifs with h
        · obtain ⟨U, hU𝒮, hFU⟩ := h
          have h1 : g U F = ⊤ := by dsimp [g]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hFU hn
          exact (top_unique (α := L) (h1.symm.trans_le
            (le_iSup₂ (f := fun ψ (_ : ψ ∈ g '' 𝒮) ↦ ψ F) (g U) ⟨U, hU𝒮, rfl⟩))).symm
        · push Not at h
          refine le_antisymm bot_le (iSup₂_le fun ψ hψ ↦ ?_)
          obtain ⟨U, hU𝒮, rfl⟩ := hψ
          exact (ite_eq_right_iff.mpr fun hp ↦ absurd hp (h U hU𝒮)).le }

/-- Pointwise evaluation of `FreeFrameCoprod.inr` when `F ∈ U`. -/
@[simp] theorem inr_apply_of_mem {U : FreeFrame G} {F : Finset G} (hF : F ∈ U) :
    FreeFrameCoprod.inr (L := L) U F = ⊤ := by
  classical
  dsimp [inr]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hF hn

/-- Pointwise evaluation of `FreeFrameCoprod.inr` when `F ∉ U`. -/
@[simp] theorem inr_apply_of_notMem {U : FreeFrame G} {F : Finset G} (hF : F ∉ U) :
    FreeFrameCoprod.inr (L := L) U F = ⊥ := by
  classical
  dsimp [inr]
  exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hF

/-- Canonical decomposition of any `φ : FreeFrameCoprod L G` as a join of basic rectangles
`inl (φ F) ⊓ inr (FreeFrame.principal F)`. -/
theorem eq_iSup_inl_inf_inr_principal (φ : FreeFrameCoprod L G) :
    φ = ⨆ F : Finset G, FreeFrameCoprod.inl (φ F) ⊓
      FreeFrameCoprod.inr (FreeFrame.principal F) := by
  refine DFunLike.ext _ _ fun F' ↦ ?_
  rw [iSup_apply]; simp only [inf_apply, inl_apply]
  refine le_antisymm ?_ (iSup_le fun F ↦ ?_)
  · have h1 : φ F' ⊓ FreeFrameCoprod.inr (L := L) (FreeFrame.principal F') F' = φ F' := by
      rw [inr_apply_of_mem ((FreeFrame.mem_principal_iff F' F').mpr (Finset.Subset.refl F')),
        inf_top_eq]
    exact h1 ▸ le_iSup (fun F : Finset G ↦
      φ F ⊓ FreeFrameCoprod.inr (L := L) (FreeFrame.principal F) F') F'
  · by_cases hsub : F ⊆ F'
    · rw [inr_apply_of_mem ((FreeFrame.mem_principal_iff F F').mpr hsub), inf_top_eq]
      exact φ.monotone hsub
    · rw [inr_apply_of_notMem (fun hm ↦ hsub ((FreeFrame.mem_principal_iff F F').mp hm)),
        inf_bot_eq]; exact bot_le

end Basic

section UniversalProperty

variable {L : Type u} {G : Type v} {M : Type w} [Order.Frame L] [Order.Frame M]

/-- Universal pairing homomorphism `FreeFrameCoprod.lift f h : FrameHom (FreeFrameCoprod L G) M`
induced by `f : FrameHom L M` and `h : FrameHom (FreeFrame G) M`. -/
def lift (f : FrameHom L M) (h : FrameHom (FreeFrame G) M) :
    FrameHom (FreeFrameCoprod L G) M where
  toFun φ := ⨆ F : Finset G, f (φ F) ⊓ h (FreeFrame.principal F)
  map_inf' φ ψ := by
    classical
    refine le_antisymm ?_ ?_
    · refine iSup_le fun F ↦ ?_
      rw [inf_apply, map_inf]
      have hle : (f (φ F) ⊓ f (ψ F)) ⊓ h (FreeFrame.principal F) =
          (f (φ F) ⊓ h (FreeFrame.principal F)) ⊓ (f (ψ F) ⊓ h (FreeFrame.principal F)) := by
        ac_rfl
      rw [hle]
      exact inf_le_inf
        (le_iSup (fun F' : Finset G ↦ f (φ F') ⊓ h (FreeFrame.principal F')) F)
        (le_iSup (fun F' : Finset G ↦ f (ψ F') ⊓ h (FreeFrame.principal F')) F)
    · rw [iSup_inf_eq]; refine iSup_le fun F₁ ↦ ?_
      rw [inf_iSup_eq]; refine iSup_le fun F₂ ↦ ?_
      have hf₁ : f (φ F₁) ≤ f (φ (F₁ ∪ F₂)) :=
        OrderHomClass.mono f (φ.monotone Finset.subset_union_left)
      have hf₂ : f (ψ F₂) ≤ f (ψ (F₁ ∪ F₂)) :=
        OrderHomClass.mono f (ψ.monotone Finset.subset_union_right)
      have hh : h (FreeFrame.principal F₁) ⊓ h (FreeFrame.principal F₂) =
          h (FreeFrame.principal (F₁ ∪ F₂)) := by
        rw [← map_inf, FreeFrame.principal_union]
      calc (f (φ F₁) ⊓ h (FreeFrame.principal F₁)) ⊓ (f (ψ F₂) ⊓ h (FreeFrame.principal F₂))
          = (f (φ F₁) ⊓ f (ψ F₂)) ⊓ (h (FreeFrame.principal F₁) ⊓ h (FreeFrame.principal F₂)) := by
            ac_rfl
        _ ≤ (f (φ (F₁ ∪ F₂)) ⊓ f (ψ (F₁ ∪ F₂))) ⊓ h (FreeFrame.principal (F₁ ∪ F₂)) := by
            rw [hh]; exact inf_le_inf_right _ (inf_le_inf hf₁ hf₂)
        _ = f ((φ ⊓ ψ) (F₁ ∪ F₂)) ⊓ h (FreeFrame.principal (F₁ ∪ F₂)) := by
            rw [inf_apply, map_inf]
        _ ≤ ⨆ F : Finset G, f ((φ ⊓ ψ) F) ⊓ h (FreeFrame.principal F) :=
            le_iSup (fun F : Finset G ↦ f ((φ ⊓ ψ) F) ⊓ h (FreeFrame.principal F)) (F₁ ∪ F₂)
  map_top' := by
    refine top_unique ?_
    have h0 : f ((⊤ : FreeFrameCoprod L G) ∅) ⊓ h (FreeFrame.principal ∅) = ⊤ := by simp
    exact h0 ▸ le_iSup (fun F : Finset G ↦ f ((⊤ : FreeFrameCoprod L G) F) ⊓
      h (FreeFrame.principal F)) ∅
  map_sSup' Φ := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun F ↦ ?_
      have hsf : f (sSup Φ F) = ⨆ φ ∈ Φ, f (φ F) := by
        rw [sSup_apply, ← sSup_image, map_sSup, sSup_image, iSup_image]
      rw [hsf, iSup₂_inf_eq]
      refine iSup₂_le fun φ hφΦ ↦ ?_
      exact (le_iSup (fun F' : Finset G ↦ f (φ F') ⊓ h (FreeFrame.principal F')) F).trans
        (le_sSup ⟨φ, hφΦ, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨φ, hφΦ, rfl⟩
      refine iSup_le fun F ↦ ?_
      have hle : f (φ F) ≤ f (sSup Φ F) := OrderHomClass.mono f (le_sSup hφΦ F)
      exact (inf_le_inf_right _ hle).trans
        (le_iSup (fun F' : Finset G ↦ f (sSup Φ F') ⊓ h (FreeFrame.principal F')) F)

/-- Unfolding equation for `FreeFrameCoprod.lift`. -/
theorem lift_def (f : FrameHom L M) (h : FrameHom (FreeFrame G) M) :
    ⇑(FreeFrameCoprod.lift f h) =
      fun φ : FreeFrameCoprod L G ↦ ⨆ F : Finset G, f (φ F) ⊓ h (FreeFrame.principal F) := by
  dsimp [lift]

/-- Pointwise evaluation formula for `FreeFrameCoprod.lift`. -/
theorem lift_apply (f : FrameHom L M) (h : FrameHom (FreeFrame G) M)
    (φ : FreeFrameCoprod L G) :
    FreeFrameCoprod.lift f h φ = ⨆ F : Finset G, f (φ F) ⊓ h (FreeFrame.principal F) := by
  dsimp [lift]

/-- `FreeFrameCoprod.lift f h` restricts to `f` along `FreeFrameCoprod.inl`. -/
@[simp] theorem lift_inl (f : FrameHom L M) (h : FrameHom (FreeFrame G) M) (a : L) :
    FreeFrameCoprod.lift f h (FreeFrameCoprod.inl a) = f a := by
  rw [lift_apply]
  refine le_antisymm (iSup_le fun _ ↦ inf_le_left) ?_
  have h0 : f (FreeFrameCoprod.inl (G := G) a ∅) ⊓ h (FreeFrame.principal ∅) = f a := by simp
  exact h0 ▸ le_iSup (fun F : Finset G ↦ f (FreeFrameCoprod.inl a F) ⊓
    h (FreeFrame.principal F)) ∅

/-- `FreeFrameCoprod.lift f h` restricts to `h` along `FreeFrameCoprod.inr`. -/
@[simp] theorem lift_inr (f : FrameHom L M) (h : FrameHom (FreeFrame G) M) (U : FreeFrame G) :
    FreeFrameCoprod.lift f h (FreeFrameCoprod.inr U) = h U := by
  rw [lift_apply]
  refine le_antisymm (iSup_le fun F ↦ ?_) ?_
  · by_cases hFU : F ∈ U
    · rw [inr_apply_of_mem hFU, map_top, top_inf_eq]
      exact OrderHomClass.mono h (FreeFrame.principal_le_iff.mpr hFU)
    · rw [inr_apply_of_notMem hFU, map_bot, bot_inf_eq]
      exact bot_le
  · calc h U = h (sSup (FreeFrame.principal '' (U : Set (Finset G)))) :=
        congrArg h (FreeFrame.eq_sSup_principal U)
      _ = sSup (h '' (FreeFrame.principal '' (U : Set (Finset G)))) := map_sSup h _
      _ ≤ ⨆ F : Finset G, f (FreeFrameCoprod.inr (L := L) U F) ⊓
          h (FreeFrame.principal F) := by
        refine sSup_le (α := M) ?_
        rintro _ ⟨_, ⟨F, hFU, rfl⟩, rfl⟩
        have h1 : f (FreeFrameCoprod.inr (L := L) U F) ⊓ h (FreeFrame.principal F) =
            h (FreeFrame.principal F) := by
          rw [inr_apply_of_mem hFU, map_top, top_inf_eq]
        exact h1 ▸ le_iSup (fun F' : Finset G ↦ f (FreeFrameCoprod.inr U F') ⊓
          h (FreeFrame.principal F')) F

/-- Uniqueness of frame homomorphisms out of `FreeFrameCoprod L G`. -/
theorem hom_ext {k₁ k₂ : FrameHom (FreeFrameCoprod L G) M}
    (hl : ∀ a : L, k₁ (FreeFrameCoprod.inl a) = k₂ (FreeFrameCoprod.inl a))
    (hr : ∀ U : FreeFrame G, k₁ (FreeFrameCoprod.inr U) = k₂ (FreeFrameCoprod.inr U)) :
    k₁ = k₂ := by
  refine DFunLike.ext _ _ fun φ ↦ ?_
  rw [eq_iSup_inl_inf_inr_principal φ, map_iSup, map_iSup]
  congr 1; funext F
  rw [map_inf, map_inf, hl (φ F), hr (FreeFrame.principal F)]

end UniversalProperty

end FreeFrameCoprod

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Every free frame `FreeFrame G` is nontrivial (`⊥ ≠ ⊤`, since `∅ ∈ ⊤` while `∅ ∉ ⊥`). -/
instance FreeFrame.instNontrivial {G : Type u} : Nontrivial (FreeFrame G) :=
  ⟨⟨⊥, ⊤, fun h ↦ FreeFrame.not_mem_bot (∅ : Finset G) (h ▸ FreeFrame.mem_top ∅)⟩⟩

/-- Positive `[Nontrivial]` witness: in `FreeFrame Bool`, `of true ≠ of false`. -/
theorem FreeFrame.of_true_ne_of_false :
    FreeFrame.of (true : Bool) ≠ FreeFrame.of (false : Bool) := by
  intro h
  have hmem : ({true} : Finset Bool) ∈ FreeFrame.of (false : Bool) := h ▸ by simp
  simp at hmem

/-- Boolean frame presentation relations on `Bool` forcing `true` and `false` to be complements. -/
def boolPresentationRel : Set (FreeFrame Bool × FreeFrame Bool) :=
  {(FreeFrame.of true ⊓ FreeFrame.of false, ⊥), (FreeFrame.of true ⊔ FreeFrame.of false, ⊤)}

private noncomputable def boolEvalHom :
    FrameHom (FramePresentation Bool boolPresentationRel) (Bool → Prop) :=
  FramePresentation.lift (fun b c ↦ b = c) <| by
    rintro p (rfl | rfl)
    · ext c
      simp only [map_inf, FreeFrame.lift_of, Pi.inf_apply, inf_Prop_eq, map_bot, Pi.bot_apply]
      exact ⟨fun ⟨hct, hcf⟩ ↦ Bool.noConfusion (hct.trans hcf.symm), False.elim⟩
    · ext c
      simp only [map_sup, FreeFrame.lift_of, Pi.sup_apply, sup_Prop_eq, map_top, Pi.top_apply]
      exact ⟨fun _ ↦ trivial, fun _ ↦ by cases c <;> simp⟩

private noncomputable def boolSynthHom :
    FrameHom (Bool → Prop) (FramePresentation Bool boolPresentationRel) where
  toFun p := ⨆ (b : Bool) (_ : p b), FramePresentation.of b
  map_inf' p q := by
    refine le_antisymm (le_inf (iSup₂_le fun b hb ↦ le_iSup₂ (f := fun c (_ : p c) ↦
      FramePresentation.of c) b hb.1)
      (iSup₂_le fun b hb ↦ le_iSup₂ (f := fun c (_ : q c) ↦ FramePresentation.of c) b hb.2)) ?_
    rw [iSup₂_inf_eq]; refine iSup₂_le fun b hb ↦ ?_
    rw [inf_iSup₂_eq]; refine iSup₂_le fun c hc ↦ ?_
    by_cases hbc : b = c
    · subst hbc; rw [inf_idem]
      exact le_iSup₂ (f := fun d (_ : (p ⊓ q) d) ↦ FramePresentation.of d) b ⟨hb, hc⟩
    · have hrel : FramePresentation.of (R := boolPresentationRel) true ⊓
          FramePresentation.of false = ⊥ := by
        simpa [FramePresentation.of] using
          FramePresentation.rel_eq (G := Bool) (R := boolPresentationRel) (Set.mem_insert _ _)
      have hbot : FramePresentation.of (R := boolPresentationRel) b ⊓
          FramePresentation.of c = ⊥ := by
        cases b <;> cases c <;>
          first | exact absurd rfl hbc | exact hrel | (rw [inf_comm]; exact hrel)
      rw [hbot]; exact bot_le
  map_top' := by
    have h1 := FramePresentation.rel_eq (G := Bool) (R := boolPresentationRel)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [map_sup, map_top] at h1
    refine top_unique (h1.symm.trans_le (sup_le ?_ ?_))
    · exact le_iSup₂ (f := fun b (_ : (⊤ : Bool → Prop) b) ↦ FramePresentation.of b) true trivial
    · exact le_iSup₂ (f := fun b (_ : (⊤ : Bool → Prop) b) ↦ FramePresentation.of b) false trivial
  map_sSup' S := by
    refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (sSup_le ?_)
    · simp only [sSup_eq_iSup, iSup_apply, iSup_Prop_eq, exists_prop] at hb
      obtain ⟨p, hpS, hpb⟩ := hb
      exact (le_iSup₂ (f := fun c (_ : p c) ↦ FramePresentation.of c) b hpb).trans
        (le_sSup ⟨p, hpS, rfl⟩)
    · rintro _ ⟨p, hpS, rfl⟩
      refine iSup₂_le fun b hpb ↦ ?_
      have hbs : (sSup S) b := by
        simp only [sSup_eq_iSup, iSup_apply, iSup_Prop_eq, exists_prop]; exact ⟨p, hpS, hpb⟩
      exact le_iSup₂ (f := fun c (_ : (sSup S) c) ↦ FramePresentation.of c) b hbs

/-- Order isomorphism identifying `FramePresentation Bool boolPresentationRel` with
`Bool → Prop`. -/
noncomputable def boolPresentationOrderIso :
    FramePresentation Bool boolPresentationRel ≃o (Bool → Prop) :=
  OrderIso.ofHomInv (OrderHom.ofClass boolEvalHom) (OrderHom.ofClass boolSynthHom)
    (by
      ext p c
      change boolEvalHom (boolSynthHom p) c ↔ p c
      dsimp [boolEvalHom, boolSynthHom]
      simp only [map_iSup, FramePresentation.lift_of, iSup_apply, iSup_Prop_eq, exists_prop]
      exact ⟨fun ⟨b, hpb, hbc⟩ ↦ hbc ▸ hpb, fun hpc ↦ ⟨c, hpc, rfl⟩⟩)
    (by
      have hcomp : boolSynthHom.comp boolEvalHom =
          FrameHom.id (FramePresentation Bool boolPresentationRel) := by
        refine FramePresentation.hom_ext fun b ↦ ?_
        dsimp [boolEvalHom, boolSynthHom]; simp only [FramePresentation.lift_of]
        exact le_antisymm (iSup₂_le fun c hbc ↦ hbc ▸ le_rfl)
          (le_iSup₂ (f := fun c (_ : b = c) ↦ FramePresentation.of c) b rfl)
      ext q; exact DFunLike.congr_fun hcomp q)

/-- Evaluation of `boolPresentationOrderIso` on generators. -/
theorem boolPresentationOrderIso_of (b c : Bool) :
    boolPresentationOrderIso (FramePresentation.of b) c ↔ b = c := by
  change boolEvalHom (FramePresentation.of b) c ↔ b = c
  dsimp [boolEvalHom]
  rw [FramePresentation.lift_of]

/-- Positive `[Nontrivial]` witness: `FramePresentation Bool boolPresentationRel` is nontrivial. -/
noncomputable instance instNontrivialBoolPresentation :
    Nontrivial (FramePresentation Bool boolPresentationRel) :=
  boolPresentationOrderIso.toEquiv.nontrivial

/-- Positive `[Nontrivial]` witness: `FreeFrameCoprod L G` is nontrivial when `L` is nontrivial. -/
instance FreeFrameCoprod.instNontrivial {L : Type u} {G : Type v} [Order.Frame L] [Nontrivial L] :
    Nontrivial (FreeFrameCoprod L G) :=
  ⟨⟨⊥, ⊤, fun h ↦ absurd (congrArg (fun φ : FreeFrameCoprod L G ↦ φ ∅) h) bot_ne_top⟩⟩

/-- Concrete distinctness witness in `FreeFrameCoprod Prop Bool`. -/
theorem FreeFrameCoprod.inl_true_ne_inr_of_true :
    FreeFrameCoprod.inl (G := Bool) True ≠
      FreeFrameCoprod.inr (L := Prop) (FreeFrame.of true) := by
  intro h
  have h0 := congrArg (fun φ : FreeFrameCoprod Prop Bool ↦ φ ∅) h
  rw [inl_apply, inr_apply_of_notMem (by simp)] at h0; simp at h0

end Witnesses
end Order
