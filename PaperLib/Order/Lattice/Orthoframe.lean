module

public import PaperLib.Order.Ortholattice.Basic

/-!
# Orthoframes and Complete Ortholattices of Biorthogonally Closed Sets

An *orthoframe* is a set `X` equipped with an irreflexive, symmetric orthogonality relation `⊥`.
For every subset `U ⊆ X`, its orthogonal polar `U^⊥ = {x ∈ X | ∀ y ∈ U, x ⊥ y}` reverses
inclusion and satisfies `U ⊆ U^{⊥⊥}` and `U^{⊥⊥⊥} = U^⊥`. By Birkhoff's polarity theorem, the
family `B(X)` of biorthogonally closed subsets (`U^{⊥⊥} = U`) forms a complete ortholattice under
intersection, biorthogonally closed union `U ⊔ V = (U ∪ V)^{⊥⊥}`, polar complementation `U^⊥`,
`⊥ = ∅`, and `⊤ = univ`.

## Main declarations

- `PaperLib.Order.Lattice.OrthoframeRel`, `Ortholattice.Orthoframe`, `Ortholattice.Orthoframe.ext`:
  orthogonality relations, orthoframes on `Type*`, and extensionality.
- `Ortholattice.Orthoframe.orthoSet`, `Ortholattice.Orthoframe.IsBiorthogonalClosed`,
  `Ortholattice.Orthoframe.BiorthogonalClosed`: orthogonal polar operator, closedness predicate,
  and `SetLike` subtype of biorthogonally closed sets with complete `@[simp]` polarity calculus.
- `Ortholattice.Orthoframe.BiorthogonalClosed.instCompleteOrtholattice`,
  `Ortholattice.Orthoframe.BiorthogonalClosed.instOrtholattice`: Birkhoff's complete ortholattice
  on `B(X)`.
- `Ortholattice.macLarenOrthoframe`, `Ortholattice.Orthoframe.discrete`,
  `Ortholattice.Orthoframe.macLarenPrincipal`: MacLaren's orthoframe on `A \ {⊥}`, discrete
  orthoframe `x ≠ y`, MacLaren's principal embedding, together with non-distributive and Boolean
  separation witnesses.

## References

* Joseph McDonald, *Orthogonality relations and operators on bounded quasi-implication
  algebras*, arXiv:2507.17724 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order.Lattice

/-- Type of binary orthogonality relations `X → X → Prop` on an orthoframe carrier `X`. -/
@[expose] def OrthoframeRel (X : Type*) : Type _ := X → X → Prop

/-- Pointwise extensionality for `PaperLib.Order.Lattice.OrthoframeRel`. -/
@[ext]
theorem OrthoframeRel.ext {X : Type*} {r₁ r₂ : OrthoframeRel X}
    (h : ∀ x y : X, r₁ x y ↔ r₂ x y) : r₁ = r₂ := by
  funext x y
  exact propext (h x y)

end PaperLib.Order.Lattice

namespace Ortholattice

/-- An *orthoframe* is a type `X` equipped with an irreflexive, symmetric binary relation `ortho`
(written orthogonally as `x ⊥ y`). -/
@[ext]
structure Orthoframe (X : Type*) : Type _ where
  /-- Orthogonality relation on `X` (definitionally `X → X → Prop`). -/
  ortho : PaperLib.Order.Lattice.OrthoframeRel X
  /-- Orthogonality is irreflexive. -/
  irrefl : ∀ x : X, ¬ ortho x x
  /-- Orthogonality is symmetric. -/
  symm : ∀ ⦃x y : X⦄, ortho x y → ortho y x

namespace Orthoframe

section Polarity

variable {X : Type*} (F : Orthoframe X)

/-- Irreflexivity of `F.ortho`. -/
theorem ortho_irrefl (x : X) : ¬ F.ortho x x := F.irrefl x

/-- Symmetry of `F.ortho`. -/
theorem ortho_symm {x y : X} (h : F.ortho x y) : F.ortho y x := F.symm h

/-- Symmetric characterization of `F.ortho`. -/
theorem ortho_comm {x y : X} : F.ortho x y ↔ F.ortho y x :=
  ⟨F.ortho_symm, F.ortho_symm⟩

/-- Orthogonal elements in an orthoframe are distinct. -/
theorem ortho_ne {x y : X} (h : F.ortho x y) : x ≠ y := by
  rintro rfl
  exact F.ortho_irrefl x h

/-- The orthogonal polar `U^⊥ = {x ∈ X | ∀ y ∈ U, x ⊥ y}` of a subset `U : Set X`. -/
@[expose] def orthoSet (U : Set X) : Set X := {x : X | ∀ y ∈ U, F.ortho x y}

/-- Definitional unfolding of `Orthoframe.orthoSet`. -/
theorem orthoSet_def (U : Set X) : F.orthoSet U = {x : X | ∀ y ∈ U, F.ortho x y} := rfl

/-- Membership characterization for `Orthoframe.orthoSet`. -/
@[simp, grind =]
theorem mem_orthoSet_iff {U : Set X} {x : X} : x ∈ F.orthoSet U ↔ ∀ y ∈ U, F.ortho x y :=
  Iff.rfl

/-- The orthogonal polar of `∅` is `Set.univ`. -/
@[simp, grind =]
theorem orthoSet_empty : F.orthoSet ∅ = Set.univ := by
  ext x
  simp

/-- The orthogonal polar of `Set.univ` is `∅` by irreflexivity. -/
@[simp, grind =]
theorem orthoSet_univ : F.orthoSet Set.univ = ∅ := by
  ext x
  simp only [mem_orthoSet_iff, Set.mem_univ, forall_const, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ F.ortho_irrefl x (h x)

/-- The orthogonal polar operation is antitone: `U ⊆ V → V^⊥ ⊆ U^⊥`. -/
theorem orthoSet_antitone {U V : Set X} (h : U ⊆ V) : F.orthoSet V ⊆ F.orthoSet U :=
  fun _ hx y hy ↦ hx y (h hy)

/-- Galois polarity law: `U ⊆ V^⊥ ↔ V ⊆ U^⊥`. -/
theorem subset_orthoSet_iff {U V : Set X} : U ⊆ F.orthoSet V ↔ V ⊆ F.orthoSet U :=
  ⟨fun h _ hy _ hx ↦ F.ortho_symm (h hx _ hy),
   fun h _ hx _ hy ↦ F.ortho_symm (h hy _ hx)⟩

/-- Double orthogonal inflation: `U ⊆ U^{⊥⊥}`. -/
theorem subset_orthoSet_orthoSet (U : Set X) : U ⊆ F.orthoSet (F.orthoSet U) :=
  (F.subset_orthoSet_iff).mp (Set.Subset.refl (F.orthoSet U))

/-- Triple orthogonal identity: `U^{⊥⊥⊥} = U^⊥`. -/
@[simp, grind =]
theorem orthoSet_orthoSet_orthoSet (U : Set X) :
    F.orthoSet (F.orthoSet (F.orthoSet U)) = F.orthoSet U :=
  Set.Subset.antisymm
    (F.orthoSet_antitone (F.subset_orthoSet_orthoSet U))
    (F.subset_orthoSet_orthoSet (F.orthoSet U))

/-- A subset and its orthogonal polar are disjoint. -/
@[simp]
theorem inter_orthoSet_eq_empty (U : Set X) : U ∩ F.orthoSet U = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_orthoSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hperp
  exact F.ortho_irrefl x (hperp x hx)

/-- The orthogonal polar of an indexed union is the intersection of orthogonal polars. -/
@[simp]
theorem orthoSet_iUnion {ι : Sort*} (f : ι → Set X) :
    F.orthoSet (⋃ i, f i) = ⋂ i, F.orthoSet (f i) := by
  ext x
  simp only [mem_orthoSet_iff, Set.mem_iUnion, forall_exists_index, Set.mem_iInter]
  exact ⟨fun h i y hy ↦ h y i hy, fun h y i hy ↦ h i y hy⟩

/-- The orthogonal polar of a binary union is the intersection of orthogonal polars. -/
@[simp, grind =]
theorem orthoSet_union (U V : Set X) :
    F.orthoSet (U ∪ V) = F.orthoSet U ∩ F.orthoSet V := by
  ext x
  simp only [mem_orthoSet_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun y hy ↦ h y (Or.inl hy), fun y hy ↦ h y (Or.inr hy)⟩,
    fun ⟨hU, hV⟩ y hy ↦ hy.elim (hU y) (hV y)⟩

/-- Bi-orthogonality closure of a binary union coincides with the bi-orthogonal closure of the
union of bi-orthogonal closures. -/
theorem orthoSet_union_orthoSet (U V : Set X) :
    F.orthoSet (F.orthoSet (F.orthoSet U) ∪ F.orthoSet (F.orthoSet V)) =
      F.orthoSet (U ∪ V) := by
  rw [orthoSet_union, orthoSet_orthoSet_orthoSet, orthoSet_orthoSet_orthoSet, ← orthoSet_union]

/-- Predicate asserting that `U : Set X` is biorthogonally closed (`U^{⊥⊥} = U`). -/
@[expose] def IsBiorthogonalClosed (U : Set X) : Prop := F.orthoSet (F.orthoSet U) = U

/-- Definitional characterization of `Orthoframe.IsBiorthogonalClosed`. -/
theorem isBiorthogonalClosed_def (U : Set X) :
    F.IsBiorthogonalClosed U = (F.orthoSet (F.orthoSet U) = U) := rfl

/-- Characterization of `Orthoframe.IsBiorthogonalClosed`. -/
@[simp, grind =]
theorem isBiorthogonalClosed_iff {U : Set X} :
    F.IsBiorthogonalClosed U ↔ F.orthoSet (F.orthoSet U) = U := Iff.rfl

/-- Every orthogonal polar `U^⊥` is biorthogonally closed. -/
theorem isBiorthogonalClosed_orthoSet (U : Set X) :
    F.IsBiorthogonalClosed (F.orthoSet U) :=
  F.orthoSet_orthoSet_orthoSet U

/-- `∅` is biorthogonally closed. -/
theorem isBiorthogonalClosed_empty : F.IsBiorthogonalClosed ∅ := by
  rw [isBiorthogonalClosed_iff, orthoSet_empty, orthoSet_univ]

/-- `Set.univ` is biorthogonally closed. -/
theorem isBiorthogonalClosed_univ : F.IsBiorthogonalClosed Set.univ := by
  rw [isBiorthogonalClosed_iff, orthoSet_univ, orthoSet_empty]

/-- Arbitrary intersections of biorthogonally closed sets are biorthogonally closed. -/
theorem isBiorthogonalClosed_sInter {S : Set (Set X)}
    (hS : ∀ U ∈ S, F.IsBiorthogonalClosed U) :
    F.IsBiorthogonalClosed (⋂₀ S) := by
  rw [isBiorthogonalClosed_iff]
  refine Set.Subset.antisymm (fun x hx U hUS ↦ ?_) (F.subset_orthoSet_orthoSet _)
  have hsub : F.orthoSet (⋂₀ S) ⊇ F.orthoSet U :=
    F.orthoSet_antitone (Set.sInter_subset_of_mem hUS)
  have hdouble : F.orthoSet (F.orthoSet (⋂₀ S)) ⊆ F.orthoSet (F.orthoSet U) :=
    F.orthoSet_antitone hsub
  rw [← hS U hUS]
  exact hdouble hx

/-- Binary intersections of biorthogonally closed sets are biorthogonally closed. -/
theorem isBiorthogonalClosed_inter {U V : Set X}
    (hU : F.IsBiorthogonalClosed U) (hV : F.IsBiorthogonalClosed V) :
    F.IsBiorthogonalClosed (U ∩ V) := by
  rw [← Set.sInter_pair]
  exact F.isBiorthogonalClosed_sInter (fun W hW ↦ by rcases hW with rfl | rfl <;> assumption)

/-- Biorthogonally closed subsets `B(X) = {U ⊆ X | U^{⊥⊥} = U}` of an orthoframe `F`. -/
@[ext]
structure BiorthogonalClosed : Type _ where
  /-- Underlying subset of `X`. -/
  carrier : Set X
  /-- Witness that `carrier^{⊥⊥} = carrier`. -/
  closed' : F.orthoSet (F.orthoSet carrier) = carrier

namespace BiorthogonalClosed

variable {F}

/-- `SetLike` instance on `F.BiorthogonalClosed`. -/
instance instSetLike : SetLike F.BiorthogonalClosed X where
  coe U := U.carrier
  coe_injective U V h := by cases U; cases V; congr

/-- `PartialOrder` by inclusion on `F.BiorthogonalClosed`. -/
instance instPartialOrder : PartialOrder F.BiorthogonalClosed :=
  PartialOrder.lift (SetLike.coe : F.BiorthogonalClosed → Set X) SetLike.coe_injective

/-- Membership in `(U : Set X)` agrees with membership in `U`. -/
theorem mem_coe {U : F.BiorthogonalClosed} {x : X} : x ∈ (U : Set X) ↔ x ∈ U := Iff.rfl

/-- Inclusion characterization of `≤` on `F.BiorthogonalClosed`. -/
@[simp, grind =]
theorem le_iff {U V : F.BiorthogonalClosed} : U ≤ V ↔ (U : Set X) ⊆ (V : Set X) := Iff.rfl

/-- Coercion of `⟨s, hs⟩` is `s`. -/
@[simp]
theorem coe_mk (s : Set X) (hs : F.orthoSet (F.orthoSet s) = s) :
    ((⟨s, hs⟩ : F.BiorthogonalClosed) : Set X) = s := rfl

/-- Biorthogonal closure identity for elements of `F.BiorthogonalClosed`. -/
@[simp, grind =]
theorem orthoSet_orthoSet_coe (U : F.BiorthogonalClosed) :
    F.orthoSet (F.orthoSet (U : Set X)) = (U : Set X) := U.closed'

/-- Canonical closure constructor sending any `U : Set X` to `⟨U^{⊥⊥}, ...⟩`. -/
@[expose] def closure (F : Orthoframe X) (U : Set X) : F.BiorthogonalClosed :=
  ⟨F.orthoSet (F.orthoSet U), F.orthoSet_orthoSet_orthoSet (F.orthoSet U)⟩

/-- Coercion of `BiorthogonalClosed.closure F U` is `U^{⊥⊥}`. -/
@[simp, grind =]
theorem coe_closure (F : Orthoframe X) (U : Set X) :
    (closure F U : Set X) = F.orthoSet (F.orthoSet U) := rfl

/-- `closure F U ≤ V ↔ U ⊆ V` for `U : Set X` and `V : F.BiorthogonalClosed`. -/
theorem closure_le_iff {U : Set X} {V : F.BiorthogonalClosed} :
    closure F U ≤ V ↔ U ⊆ (V : Set X) := by
  refine ⟨fun h ↦ (F.subset_orthoSet_orthoSet U).trans (le_iff.mp h), fun h ↦ ?_⟩
  rw [le_iff, coe_closure, ← V.orthoSet_orthoSet_coe]
  exact F.orthoSet_antitone (F.orthoSet_antitone h)

/-- Canonical `Compl` instance on `F.BiorthogonalClosed` given by `U^⊥`. -/
instance instCompl : Compl F.BiorthogonalClosed where
  compl U := ⟨F.orthoSet (U : Set X), F.orthoSet_orthoSet_orthoSet (U : Set X)⟩

/-- Coercion of `Uᶜ` in `F.BiorthogonalClosed` is `F.orthoSet U`. -/
@[simp, grind =]
theorem coe_compl (U : F.BiorthogonalClosed) :
    ((Uᶜ : F.BiorthogonalClosed) : Set X) = F.orthoSet (U : Set X) := rfl

/-- Canonical `CompleteLattice` structure on `F.BiorthogonalClosed` with set intersection as meet
and biorthogonal closure of union as join. -/
instance instCompleteLattice : CompleteLattice F.BiorthogonalClosed where
  sup U V := closure F ((U : Set X) ∪ (V : Set X))
  le_sup_left U V := by
    rw [le_iff, coe_closure]
    exact Set.subset_union_left.trans (F.subset_orthoSet_orthoSet _)
  le_sup_right U V := by
    rw [le_iff, coe_closure]
    exact Set.subset_union_right.trans (F.subset_orthoSet_orthoSet _)
  sup_le U V W hUW hVW := closure_le_iff.mpr (Set.union_subset (le_iff.mp hUW) (le_iff.mp hVW))
  inf U V := ⟨(U : Set X) ∩ (V : Set X), F.isBiorthogonalClosed_inter U.closed' V.closed'⟩
  inf_le_left _ _ := le_iff.mpr Set.inter_subset_left
  inf_le_right _ _ := le_iff.mpr Set.inter_subset_right
  le_inf _ _ _ hWU hWV := le_iff.mpr (Set.subset_inter (le_iff.mp hWU) (le_iff.mp hWV))
  top := ⟨Set.univ, F.isBiorthogonalClosed_univ⟩
  le_top _ := le_iff.mpr (Set.subset_univ _)
  bot := ⟨∅, F.isBiorthogonalClosed_empty⟩
  bot_le _ := le_iff.mpr (Set.empty_subset _)
  sSup S := closure F (⋃ U ∈ S, (U : Set X))
  isLUB_sSup S := by
    constructor
    · intro U hU
      rw [le_iff, coe_closure]
      exact (Set.subset_biUnion_of_mem hU).trans (F.subset_orthoSet_orthoSet _)
    · intro W hW
      exact closure_le_iff.mpr (Set.iUnion₂_subset fun U hU ↦ le_iff.mp (hW hU))
  sInf S :=
    ⟨⋂ U ∈ S, (U : Set X), by
      rw [← Set.sInter_image]
      exact F.isBiorthogonalClosed_sInter (by rintro _ ⟨U, _, rfl⟩; exact U.closed')⟩
  isGLB_sInf S := by
    constructor
    · intro U hU x hx
      exact Set.mem_iInter₂.mp hx U hU
    · intro W hW x hx
      exact Set.mem_iInter₂.mpr fun U hU ↦ hW hU hx

/-- Coercion of `⊥ : F.BiorthogonalClosed` is `∅`. -/
@[simp, grind =]
theorem coe_bot : ((⊥ : F.BiorthogonalClosed) : Set X) = ∅ := rfl

/-- Coercion of `⊤ : F.BiorthogonalClosed` is `Set.univ`. -/
@[simp, grind =]
theorem coe_top : ((⊤ : F.BiorthogonalClosed) : Set X) = Set.univ := rfl

/-- Coercion of `U ⊓ V` in `F.BiorthogonalClosed` is `(U : Set X) ∩ (V : Set X)`. -/
@[simp, grind =]
theorem coe_inf (U V : F.BiorthogonalClosed) :
    ((U ⊓ V : F.BiorthogonalClosed) : Set X) = (U : Set X) ∩ (V : Set X) := rfl

/-- Coercion of `U ⊔ V` in `F.BiorthogonalClosed` is `((U : Set X) ∪ (V : Set X))^{⊥⊥}`. -/
@[simp, grind =]
theorem coe_sup (U V : F.BiorthogonalClosed) :
    ((U ⊔ V : F.BiorthogonalClosed) : Set X) =
      F.orthoSet (F.orthoSet ((U : Set X) ∪ (V : Set X))) := rfl

/-- Coercion of `sInf S` in `F.BiorthogonalClosed` is `⋂ U ∈ S, (U : Set X)`. -/
@[simp, grind =]
theorem coe_sInf (S : Set F.BiorthogonalClosed) :
    ((sInf S : F.BiorthogonalClosed) : Set X) = ⋂ U ∈ S, (U : Set X) := rfl

/-- Coercion of `sSup S` in `F.BiorthogonalClosed` is
`(⋃ U ∈ S, (U : Set X))^{⊥⊥}`. -/
@[simp, grind =]
theorem coe_sSup (S : Set F.BiorthogonalClosed) :
    ((sSup S : F.BiorthogonalClosed) : Set X) =
      F.orthoSet (F.orthoSet (⋃ U ∈ S, (U : Set X))) := rfl

/-- Birkhoff's theorem: `F.BiorthogonalClosed` is a `CompleteOrtholattice`. -/
instance instCompleteOrtholattice : CompleteOrtholattice F.BiorthogonalClosed where
  __ := instCompleteLattice
  __ := instCompl
  compl_compl U := SetLike.coe_injective (U.orthoSet_orthoSet_coe)
  compl_anti {_ _} h := le_iff.mpr (F.orthoSet_antitone (le_iff.mp h))
  inf_compl_eq_bot U := SetLike.coe_injective (F.inter_orthoSet_eq_empty (U : Set X))
  sup_compl_eq_top U := SetLike.coe_injective <| by
    rw [coe_sup, coe_compl, coe_top, Set.Subset.antisymm_iff]
    refine ⟨Set.subset_univ _, fun x _ y hy ↦ ?_⟩
    rw [F.orthoSet_union] at hy
    have hy1 : y ∈ F.orthoSet (U : Set X) := hy.1
    have hy2 : y ∈ F.orthoSet (F.orthoSet (U : Set X)) := hy.2
    rw [U.orthoSet_orthoSet_coe] at hy2
    exact False.elim ((F.inter_orthoSet_eq_empty (U : Set X)).subset ⟨hy2, hy1⟩)

/-- Canonical `Ortholattice` structure on `F.BiorthogonalClosed`. -/
instance instOrtholattice : Ortholattice F.BiorthogonalClosed :=
  CompleteOrtholattice.toOrtholattice

end BiorthogonalClosed

/-- The discrete orthoframe on a type `X`, where `ortho x y ↔ x ≠ y`. Every subset of `X` is
biorthogonally closed, so `B(X)` realizes the Boolean power set lattice. -/
def discrete (X : Type*) : Orthoframe X where
  ortho x y := x ≠ y
  irrefl _ h := h rfl
  symm _ _ h := h.symm

/-- Definitional characterization of `Orthoframe.discrete`. -/
@[simp, grind =]
theorem discrete_ortho {X : Type*} (x y : X) : (discrete X).ortho x y ↔ x ≠ y := Iff.rfl

/-- In `Orthoframe.discrete X`, `orthoSet U` equals the set-theoretic complement `Uᶜ`. -/
@[simp, grind =]
theorem discrete_orthoSet {X : Type*} (U : Set X) : (discrete X).orthoSet U = Uᶜ := by
  ext x
  simp only [mem_orthoSet_iff, discrete_ortho, Set.mem_compl_iff]
  exact ⟨fun h hx ↦ h x hx rfl, fun hx y hy hxy ↦ hx (hxy ▸ hy)⟩

end Polarity

end Orthoframe

/-- MacLaren's orthoframe on `A \ {⊥}` for any ortholattice `A`, with `x ⊥ y ↔ x ≤ yᶜ`. -/
def macLarenOrthoframe (A : Type*) [Ortholattice A] : Orthoframe {x : A // x ≠ ⊥} where
  ortho x y := (x : A) ≤ (y : A)ᶜ
  irrefl x h :=
    x.property (le_bot_iff.mp ((le_inf le_rfl h).trans (inf_compl_eq_bot (x : A)).le))
  symm _ _ h := Ortholattice.le_compl_iff_le_compl.mp h

/-- Characterization of orthogonality in `Ortholattice.macLarenOrthoframe A`. -/
@[simp, grind =]
theorem macLarenOrthoframe_ortho {A : Type*} [Ortholattice A] (x y : {x : A // x ≠ ⊥}) :
    (macLarenOrthoframe A).ortho x y ↔ (x : A) ≤ (y : A)ᶜ := Iff.rfl

namespace Orthoframe

/-- MacLaren's principal embedding of an ortholattice `A` into the complete ortholattice
`(macLarenOrthoframe A).BiorthogonalClosed`, sending `a` to `{x ∈ A \ {⊥} | x ≤ a}`. -/
def macLarenPrincipal {A : Type*} [Ortholattice A] (a : A) :
    (macLarenOrthoframe A).BiorthogonalClosed where
  carrier := {x : {x : A // x ≠ ⊥} | (x : A) ≤ a}
  closed' := by
    ext ⟨u, hu⟩
    simp only [mem_orthoSet_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h ⟨v, hv⟩ hvsub ↦
      (macLarenOrthoframe A).ortho_symm (hvsub ⟨u, hu⟩ h)⟩
    by_cases hac : a = ⊤
    · subst hac; exact le_top
    · have hne : aᶜ ≠ ⊥ := mt Ortholattice.compl_eq_bot.mp hac
      have hc : ⟨aᶜ, hne⟩ ∈ (macLarenOrthoframe A).orthoSet
          {x : {x : A // x ≠ ⊥} | (x : A) ≤ a} := by
        rintro ⟨v, hv⟩ hvle
        rw [macLarenOrthoframe_ortho]
        change v ≤ a at hvle
        exact Ortholattice.le_compl_iff_le_compl.mp
          (by simpa only [Ortholattice.compl_compl] using hvle)
      have huc := h ⟨aᶜ, hne⟩ hc
      rw [macLarenOrthoframe_ortho] at huc
      exact by simpa only [Ortholattice.compl_compl] using huc

/-- Membership in `Orthoframe.macLarenPrincipal a` is `x.1 ≤ a`. -/
@[simp, grind =]
theorem mem_macLarenPrincipal_iff {A : Type*} [Ortholattice A] {a : A}
    {x : {x : A // x ≠ ⊥}} : x ∈ macLarenPrincipal a ↔ (x : A) ≤ a := Iff.rfl

/-- `Orthoframe.macLarenPrincipal` preserves `⊥`. -/
@[simp]
theorem macLarenPrincipal_bot {A : Type*} [Ortholattice A] :
    macLarenPrincipal (⊥ : A) = ⊥ := by
  apply SetLike.coe_injective
  ext ⟨u, hu⟩
  rw [BiorthogonalClosed.coe_bot, BiorthogonalClosed.mem_coe, mem_macLarenPrincipal_iff]
  simp only [Set.mem_empty_iff_false, iff_false, le_bot_iff]
  exact hu

/-- `Orthoframe.macLarenPrincipal` preserves `⊤`. -/
@[simp]
theorem macLarenPrincipal_top {A : Type*} [Ortholattice A] :
    macLarenPrincipal (⊤ : A) = ⊤ := by
  apply SetLike.coe_injective
  ext ⟨u, hu⟩
  rw [BiorthogonalClosed.coe_top, BiorthogonalClosed.mem_coe, mem_macLarenPrincipal_iff]
  simp only [le_top, Set.mem_univ]

/-- `Orthoframe.macLarenPrincipal` preserves binary meets. -/
@[simp]
theorem macLarenPrincipal_inf {A : Type*} [Ortholattice A] (a b : A) :
    macLarenPrincipal (a ⊓ b) = macLarenPrincipal a ⊓ macLarenPrincipal b := by
  apply SetLike.coe_injective
  ext ⟨u, hu⟩
  rw [BiorthogonalClosed.coe_inf, BiorthogonalClosed.mem_coe, Set.mem_inter_iff,
    BiorthogonalClosed.mem_coe, BiorthogonalClosed.mem_coe,
    mem_macLarenPrincipal_iff, mem_macLarenPrincipal_iff, mem_macLarenPrincipal_iff, le_inf_iff]

/-- `Orthoframe.macLarenPrincipal` preserves orthocomplements. -/
@[simp]
theorem macLarenPrincipal_compl {A : Type*} [Ortholattice A] (a : A) :
    macLarenPrincipal aᶜ = (macLarenPrincipal a)ᶜ := by
  apply SetLike.coe_injective
  ext ⟨u, hu⟩
  rw [BiorthogonalClosed.coe_compl, BiorthogonalClosed.mem_coe, mem_macLarenPrincipal_iff,
    mem_orthoSet_iff]
  refine ⟨fun hua ⟨v, _⟩ hv ↦ (macLarenOrthoframe_ortho _ _).mpr <|
      Ortholattice.le_compl_iff_le_compl.mp (hv.trans (Ortholattice.le_compl_iff_le_compl.mp hua)),
    fun h ↦ ?_⟩
  by_cases ha : a = ⊥
  · subst ha; simp only [Ortholattice.compl_bot, le_top]
  · exact (macLarenOrthoframe_ortho _ _).mp (h ⟨a, ha⟩ (mem_macLarenPrincipal_iff.mpr le_rfl))

/-- `Orthoframe.macLarenPrincipal` preserves binary joins. -/
@[simp]
theorem macLarenPrincipal_sup {A : Type*} [Ortholattice A] (a b : A) :
    macLarenPrincipal (a ⊔ b) = macLarenPrincipal a ⊔ macLarenPrincipal b := by
  have hinf := macLarenPrincipal_inf aᶜ bᶜ
  rw [← Ortholattice.compl_sup, macLarenPrincipal_compl, macLarenPrincipal_compl,
    macLarenPrincipal_compl] at hinf
  have hc := congrArg Compl.compl hinf
  simpa only [Ortholattice.compl_compl, Ortholattice.compl_inf] using hc

/-- `Orthoframe.macLarenPrincipal` is injective. -/
theorem macLarenPrincipal_injective {A : Type*} [Ortholattice A] :
    Function.Injective (macLarenPrincipal (A := A)) := by
  intro a b hab
  have hle (u v : A) (huv : macLarenPrincipal u ≤ macLarenPrincipal v) : u ≤ v := by
    by_cases hu : u = ⊥
    · subst hu; exact bot_le
    · exact mem_macLarenPrincipal_iff.mp
        (BiorthogonalClosed.le_iff.mp huv (mem_macLarenPrincipal_iff.mpr le_rfl) :
          (⟨u, hu⟩ : {x : A // x ≠ ⊥}) ∈ macLarenPrincipal v)
  exact le_antisymm (hle a b hab.le) (hle b a hab.ge)

/-- Positive non-distributive `CompleteOrtholattice` witness arising from an orthoframe: the
biorthogonally closed sets of `macLarenOrthoframe BenzeneO6` fail distributivity. -/
theorem not_distrib_biorthogonalClosed_benzeneO6 :
    ∃ x y z : (macLarenOrthoframe BenzeneO6).BiorthogonalClosed,
      x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  refine ⟨macLarenPrincipal .bCompl, macLarenPrincipal .b, macLarenPrincipal .a, ?_⟩
  intro hdist
  rw [← macLarenPrincipal_sup, ← macLarenPrincipal_inf,
    ← macLarenPrincipal_inf, ← macLarenPrincipal_inf, ← macLarenPrincipal_sup] at hdist
  have h2 := macLarenPrincipal_injective hdist
  have hL : BenzeneO6.bCompl ⊓ (BenzeneO6.b ⊔ BenzeneO6.a) = BenzeneO6.bCompl := by decide
  have hR : (BenzeneO6.bCompl ⊓ BenzeneO6.b) ⊔ (BenzeneO6.bCompl ⊓ BenzeneO6.a) = BenzeneO6.a := by
    decide
  rw [hL, hR] at h2
  exact (by decide : BenzeneO6.bCompl ≠ BenzeneO6.a) h2

/-- Positive Boolean witness: on the discrete orthoframe over `Bool`, `B(X)` is nontrivial and
satisfies distributivity. -/
theorem isDistrib_biorthogonalClosed_discrete_bool :
    Nontrivial (discrete Bool).BiorthogonalClosed ∧
      ∀ U V W : (discrete Bool).BiorthogonalClosed, U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W) := by
  refine ⟨⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩, fun U V W ↦ ?_⟩
  · have hm : (true : Bool) ∈ ((⊤ : (discrete Bool).BiorthogonalClosed) : Set Bool) :=
      Set.mem_univ true
    rw [← h, BiorthogonalClosed.coe_bot] at hm
    exact hm
  · apply SetLike.coe_injective
    rw [BiorthogonalClosed.coe_inf, BiorthogonalClosed.coe_sup, discrete_orthoSet,
      discrete_orthoSet, _root_.compl_compl, BiorthogonalClosed.coe_sup, BiorthogonalClosed.coe_inf,
      BiorthogonalClosed.coe_inf, discrete_orthoSet, discrete_orthoSet, _root_.compl_compl,
      Set.inter_union_distrib_left]

end Orthoframe

end Ortholattice
