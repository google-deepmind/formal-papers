module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Topology.Instances.Rat

/-!
# Right Adjoints of Frame Homomorphisms and Subframes

Monotone right adjoints of supremum-preserving and frame homomorphisms (`sSupHom.rightAdjoint`,
`FrameHom.rightAdjoint`), surjectivity and order-reflection Galois insertion/coinsertion criteria,
Frobenius–Heyting reciprocity on frames (`FrameHom.rightAdjoint_himp`), predicate and `SetLike`
bundled subframes (`Order.IsSubframe`, `Subframe`), their complete lattice structure, subframe
closure and structural induction (`Subframe.closure`, `Subframe.gi`, `Subframe.closure_induction`),
covariant and contravariant functoriality (`Subframe.map`, `Subframe.comap`, `FrameHom.range`,
`FrameHom.rangeRestrict`), and `[Nontrivial]` witnesses on `Fin 3` and `Set ℚ`.

## Main declarations

- `sSupHom.rightAdjoint`, `sSupHom.gc`: `sInf`-preserving right adjoint `y ↦ sSup {x | f x ≤ y}` of
  a join-preserving map between complete lattices and its Galois connection.
- `FrameHom.rightAdjoint`, `FrameHom.gc`, `FrameHom.giOfSurjective`,
  `FrameHom.gciOfOrderReflecting`, `FrameHom.map_himp_le`, `FrameHom.rightAdjoint_himp`: right
  adjoint of a frame homomorphism,
  surjectivity and order-reflection characterizations, and Frobenius–Heyting reciprocity.
- `Order.IsSubframe`, `Subframe`, `Subframe.subtype`: predicate and `SetLike` bundled subframes of a
  frame `L`, inheriting `CompleteLattice` and `Order.Frame` with injective `FrameHom` inclusion.
- `Subframe.closure`, `Subframe.gi`, `Subframe.closure_induction`: generated subframe, Galois
  insertion into `Set L`, and structural induction principle.
- `Subframe.map`, `Subframe.comap`, `Subframe.gc_map_comap`, `Subframe.map_closure`,
  `FrameHom.range`, `FrameHom.rangeRestrict`: direct image, preimage, adjunction, closure transport,
  and surjective corestriction onto the homomorphic range.
- `Order.isSubframe_pair_zero_two_fin_three`, `Order.not_isSubframe_pair_zero_one_fin_three`,
  `Order.not_isSubframe_pair_one_two_fin_three`, `Subframe.opensRat`,
  `Subframe.not_mem_opensRat_compl_Ioi_zero`: `[Nontrivial]` witnesses on `Fin 3` and `Set ℚ`.

## References

* Nick Bezhanishvili, Jim de Groot, Yde Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  arXiv:1903.08837 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Right adjoints of join-preserving and frame homomorphisms -/

namespace sSupHom

section CompleteLattice

variable {L M N : Type*} [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]

private lemma gc_rightAdjointFun (f : sSupHom L M) :
    GaloisConnection f (fun y : M ↦ sSup {x : L | f x ≤ y}) := fun _ y ↦
  ⟨fun h ↦ le_sSup h, fun h ↦
    (OrderHomClass.mono f h).trans <| (map_sSup f {z : L | f z ≤ y}).le.trans <|
      sSup_le <| by rintro _ ⟨z, hz, rfl⟩; exact hz⟩

/-- The `sInf`-preserving right adjoint `f_* : sInfHom M L` of a join-preserving homomorphism
`f : sSupHom L M` between complete lattices, sending `y : M` to `sSup {x : L | f x ≤ y}`. -/
def rightAdjoint (f : sSupHom L M) : sInfHom M L where
  toFun y := sSup {x : L | f x ≤ y}
  map_sInf' T := by
    rw [sInf_image]
    exact (gc_rightAdjointFun f).u_sInf

/-- Unfolding equation for `sSupHom.rightAdjoint` on elements. -/
theorem rightAdjoint_def (f : sSupHom L M) :
    ⇑f.rightAdjoint = fun y : M ↦ sSup {x : L | f x ≤ y} := rfl

/-- Pointwise evaluation formula `f.rightAdjoint y = sSup {x : L | f x ≤ y}` for
`sSupHom.rightAdjoint`. -/
@[simp, grind =] lemma rightAdjoint_apply (f : sSupHom L M) (y : M) :
    f.rightAdjoint y = sSup {x : L | f x ≤ y} := rfl

/-- Every `f : sSupHom L M` between complete lattices forms a monotone Galois connection with its
right adjoint `f.rightAdjoint`. -/
theorem gc (f : sSupHom L M) : GaloisConnection f f.rightAdjoint :=
  gc_rightAdjointFun f

/-- Fundamental adjunction equivalence `x ≤ f.rightAdjoint y ↔ f x ≤ y` for `f : sSupHom L M`. -/
lemma le_rightAdjoint_iff (f : sSupHom L M) {x : L} {y : M} :
    x ≤ f.rightAdjoint y ↔ f x ≤ y := (f.gc x y).symm

/-- Unit inequality `x ≤ f.rightAdjoint (f x)` of `sSupHom.gc`. -/
lemma le_rightAdjoint_apply (f : sSupHom L M) (x : L) : x ≤ f.rightAdjoint (f x) :=
  f.gc.le_u_l x

/-- Counit inequality `f (f.rightAdjoint y) ≤ y` of `sSupHom.gc`. -/
lemma apply_rightAdjoint_le (f : sSupHom L M) (y : M) : f (f.rightAdjoint y) ≤ y :=
  f.gc.l_u_le y

/-- The right adjoint of `sSupHom.id L` is `sInfHom.id L`. -/
@[simp] theorem rightAdjoint_id : (sSupHom.id L).rightAdjoint = sInfHom.id L :=
  DFunLike.ext _ _ fun _ ↦ (sSupHom.id L).gc.u_unique GaloisConnection.id fun _ ↦ rfl

/-- Contravariant functoriality of `sSupHom.rightAdjoint` under composition. -/
@[simp] theorem rightAdjoint_comp (g : sSupHom M N) (f : sSupHom L M) :
    (g.comp f).rightAdjoint = f.rightAdjoint.comp g.rightAdjoint :=
  DFunLike.ext _ _ fun _ ↦ (g.comp f).gc.u_unique (f.gc.compose g.gc) fun _ ↦ rfl

end CompleteLattice

end sSupHom

namespace FrameHom

section CompleteLattice

variable {L M N : Type*} [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]

/-- The `sInf`-preserving right adjoint `f_* : sInfHom M L` of a frame homomorphism
`f : FrameHom L M` between complete lattices, sending `y : M` to `sSup {x : L | f x ≤ y}`. -/
def rightAdjoint (f : FrameHom L M) : sInfHom M L :=
  f.tosSupHom.rightAdjoint

/-- Unfolding equation for `FrameHom.rightAdjoint`. -/
theorem rightAdjoint_def (f : FrameHom L M) :
    f.rightAdjoint = f.tosSupHom.rightAdjoint := rfl

/-- Pointwise evaluation formula `f.rightAdjoint y = sSup {x : L | f x ≤ y}` for
`FrameHom.rightAdjoint`. -/
@[simp, grind =] lemma rightAdjoint_apply (f : FrameHom L M) (y : M) :
    f.rightAdjoint y = sSup {x : L | f x ≤ y} := rfl

/-- Every `f : FrameHom L M` between complete lattices forms a monotone Galois connection with its
right adjoint `f.rightAdjoint`. -/
theorem gc (f : FrameHom L M) : GaloisConnection f f.rightAdjoint :=
  f.tosSupHom.gc

/-- Fundamental adjunction equivalence `x ≤ f.rightAdjoint y ↔ f x ≤ y` for `f : FrameHom L M`. -/
theorem le_rightAdjoint_iff (f : FrameHom L M) {x : L} {y : M} :
    x ≤ f.rightAdjoint y ↔ f x ≤ y := (f.gc x y).symm

/-- Unit inequality `x ≤ f.rightAdjoint (f x)` for a frame homomorphism `f`. -/
theorem le_rightAdjoint_apply (f : FrameHom L M) (x : L) : x ≤ f.rightAdjoint (f x) :=
  f.gc.le_u_l x

/-- Counit inequality `f (f.rightAdjoint y) ≤ y` for a frame homomorphism `f`. -/
theorem apply_rightAdjoint_le (f : FrameHom L M) (y : M) : f (f.rightAdjoint y) ≤ y :=
  f.gc.l_u_le y

/-- The right adjoint of `FrameHom.id L` is `sInfHom.id L`. -/
@[simp] theorem rightAdjoint_id : (FrameHom.id L).rightAdjoint = sInfHom.id L :=
  sSupHom.rightAdjoint_id

/-- Contravariant functoriality `(g.comp f).rightAdjoint = f.rightAdjoint.comp g.rightAdjoint` for
frame homomorphisms between complete lattices. -/
@[simp] theorem rightAdjoint_comp (g : FrameHom M N) (f : FrameHom L M) :
    (g.comp f).rightAdjoint = f.rightAdjoint.comp g.rightAdjoint :=
  sSupHom.rightAdjoint_comp g.tosSupHom f.tosSupHom

/-- A frame homomorphism `f : FrameHom L M` is surjective if and only if the counit satisfies
`f (f.rightAdjoint y) = y` for every `y : M`. -/
theorem surjective_iff_apply_rightAdjoint_eq (f : FrameHom L M) :
    Function.Surjective f ↔ ∀ y : M, f (f.rightAdjoint y) = y := by
  refine ⟨fun hf y ↦ ?_, fun h y ↦ ⟨f.rightAdjoint y, h y⟩⟩
  obtain ⟨x, rfl⟩ := hf y
  exact le_antisymm (f.apply_rightAdjoint_le (f x))
    (OrderHomClass.mono f (f.le_rightAdjoint_apply x))

/-- A frame homomorphism `f : FrameHom L M` is surjective if and only if its right adjoint
`f.rightAdjoint` is injective. -/
theorem surjective_iff_rightAdjoint_injective (f : FrameHom L M) :
    Function.Surjective f ↔ Function.Injective f.rightAdjoint := by
  rw [f.surjective_iff_apply_rightAdjoint_eq]
  exact ⟨fun h ↦ Function.LeftInverse.injective h,
    fun hinj y ↦ hinj (f.gc.u_l_u_eq_u y)⟩

/-- A surjective frame homomorphism `f : FrameHom L M` forms a `GaloisInsertion` with
`f.rightAdjoint`. -/
def giOfSurjective {f : FrameHom L M} (hf : Function.Surjective f) :
    GaloisInsertion f f.rightAdjoint :=
  f.gc.toGaloisInsertion fun y ↦ ((f.surjective_iff_apply_rightAdjoint_eq.mp hf) y).symm.le

/-- A frame homomorphism `f : FrameHom L M` is order-reflecting (`f x₁ ≤ f x₂ → x₁ ≤ x₂` for all
`x₁, x₂ : L`) if and only if the unit satisfies `f.rightAdjoint (f x) = x` for every `x : L`. -/
theorem forall_le_iff_rightAdjoint_apply_eq (f : FrameHom L M) :
    (∀ x₁ x₂ : L, f x₁ ≤ f x₂ → x₁ ≤ x₂) ↔ ∀ x : L, f.rightAdjoint (f x) = x := by
  refine ⟨fun hrefl x ↦ le_antisymm ?_ (f.le_rightAdjoint_apply x), fun h x₁ x₂ hle ↦ ?_⟩
  · exact hrefl _ x (f.apply_rightAdjoint_le (f x))
  · rw [← h x₂, f.le_rightAdjoint_iff]
    exact hle

/-- An order-reflecting frame homomorphism `f : FrameHom L M` forms a `GaloisCoinsertion` with
`f.rightAdjoint`. -/
def gciOfOrderReflecting {f : FrameHom L M} (hf : ∀ x₁ x₂ : L, f x₁ ≤ f x₂ → x₁ ≤ x₂) :
    GaloisCoinsertion f f.rightAdjoint :=
  f.gc.toGaloisCoinsertion fun x ↦ ((f.forall_le_iff_rightAdjoint_apply_eq.mp hf) x).le

/-- If `f.rightAdjoint (f x) = x` for every `x : L`, then `f : FrameHom L M` is injective. -/
theorem injective_of_rightAdjoint_apply_eq {f : FrameHom L M}
    (hf : ∀ x : L, f.rightAdjoint (f x) = x) : Function.Injective f :=
  Function.LeftInverse.injective hf

end CompleteLattice

section Frame

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Every frame homomorphism `f : FrameHom L M` between frames is lax-compatible with Heyting
implication: `f (x₁ ⇨ x₂) ≤ f x₁ ⇨ f x₂`. -/
theorem map_himp_le (f : FrameHom L M) (x₁ x₂ : L) :
    f (x₁ ⇨ x₂) ≤ f x₁ ⇨ f x₂ := by
  rw [le_himp_iff, ← map_inf]
  exact OrderHomClass.mono f himp_inf_le

/-- Frobenius–Heyting reciprocity for a frame homomorphism `f : FrameHom L M` between frames:
`f.rightAdjoint (f x ⇨ y) = x ⇨ f.rightAdjoint y`. -/
theorem rightAdjoint_himp (f : FrameHom L M) (x : L) (y : M) :
    f.rightAdjoint (f x ⇨ y) = x ⇨ f.rightAdjoint y :=
  eq_of_forall_le_iff fun z ↦ by
    rw [f.le_rightAdjoint_iff, le_himp_iff, ← map_inf, ← f.le_rightAdjoint_iff, le_himp_iff]

/-- Specialization of Frobenius–Heyting reciprocity to pseudocomplements:
`f.rightAdjoint (f x)ᶜ = x ⇨ f.rightAdjoint ⊥`. -/
theorem rightAdjoint_compl (f : FrameHom L M) (x : L) :
    f.rightAdjoint (f x)ᶜ = x ⇨ f.rightAdjoint ⊥ := by
  rw [← himp_bot, f.rightAdjoint_himp]

end Frame

end FrameHom

/-! ### Subframe predicate, derived closure rules, and bundled `Subframe` -/

namespace Order

section IsSubframe

variable {L : Type*} [Order.Frame L]

/-- A subset `S` of a frame `L` is a subframe if it contains `⊤` and is closed under binary meets
`⊓` and arbitrary joins `sSup`. -/
def IsSubframe (S : Set L) : Prop :=
  ⊤ ∈ S ∧ (∀ ⦃a b : L⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S) ∧ ∀ ⦃U : Set L⦄, U ⊆ S → sSup U ∈ S

/-- Unfolding equation for `Order.IsSubframe`. -/
theorem isSubframe_def (S : Set L) :
    IsSubframe S =
      (⊤ ∈ S ∧ (∀ ⦃a b : L⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S) ∧ ∀ ⦃U : Set L⦄, U ⊆ S → sSup U ∈ S) :=
  rfl

/-- Characterization of `Order.IsSubframe S` via membership of `⊤` and closure under binary meets
and arbitrary joins. -/
@[simp, grind =] lemma isSubframe_iff {S : Set L} :
    IsSubframe S ↔
      ⊤ ∈ S ∧ (∀ ⦃a b : L⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S) ∧ ∀ ⦃U : Set L⦄, U ⊆ S → sSup U ∈ S :=
  Iff.rfl

/-- Every subframe of `L` contains `⊤`. -/
lemma IsSubframe.top_mem {S : Set L} (hS : IsSubframe S) : ⊤ ∈ S := hS.1

/-- Every subframe of `L` is closed under binary meets `⊓`. -/
lemma IsSubframe.inf_mem {S : Set L} (hS : IsSubframe S) {a b : L} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊓ b ∈ S := hS.2.1 ha hb

/-- Every subframe of `L` is closed under arbitrary joins `sSup`. -/
lemma IsSubframe.sSup_mem {S : Set L} (hS : IsSubframe S) {U : Set L} (hU : U ⊆ S) :
    sSup U ∈ S := hS.2.2 hU

/-- Every subframe of `L` contains `⊥ = sSup ∅`. -/
theorem IsSubframe.bot_mem {S : Set L} (hS : IsSubframe S) : ⊥ ∈ S := by
  simpa using hS.sSup_mem (Set.empty_subset S)

/-- Every subframe of `L` is closed under binary joins `a ⊔ b = sSup {a, b}`. -/
theorem IsSubframe.sup_mem {S : Set L} (hS : IsSubframe S) {a b : L} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊔ b ∈ S := by
  rw [← sSup_pair]
  exact hS.sSup_mem (Set.pair_subset ha hb)

/-- Every subframe of `L` is closed under arbitrary indexed joins `⨆ i, g i`. -/
theorem IsSubframe.iSup_mem {ι : Sort*} {S : Set L} (hS : IsSubframe S) {g : ι → L}
    (hg : ∀ i, g i ∈ S) : ⨆ i, g i ∈ S :=
  hS.sSup_mem (Set.range_subset_iff.mpr hg)

/-- Every subframe of `L` is closed under finite meets `t.inf f`. -/
theorem IsSubframe.finset_inf_mem {α : Type*} {S : Set L} (hS : IsSubframe S) (t : Finset α)
    {f : α → L} (hf : ∀ x ∈ t, f x ∈ S) : t.inf f ∈ S := by
  classical
  induction t using Finset.induction with
  | empty => simpa using hS.top_mem
  | insert a t _ ih =>
    rw [Finset.inf_insert]
    exact hS.inf_mem (hf a (Finset.mem_insert_self a t))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Every subframe of `L` is closed under finite joins `t.sup f`. -/
theorem IsSubframe.finset_sup_mem {α : Type*} {S : Set L} (hS : IsSubframe S) (t : Finset α)
    {f : α → L} (hf : ∀ x ∈ t, f x ∈ S) : t.sup f ∈ S := by
  classical
  induction t using Finset.induction with
  | empty => simpa using hS.bot_mem
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    exact hS.sup_mem (hf a (Finset.mem_insert_self a t))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- The entire frame `Set.univ` is a subframe of `L`. -/
lemma isSubframe_univ : IsSubframe (Set.univ : Set L) :=
  ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The two-element subset `{⊥, ⊤}` is a subframe of `L`. -/
lemma isSubframe_pair_bot_top : IsSubframe ({⊥, ⊤} : Set L) := by
  refine ⟨Or.inr rfl, ?_, fun U hU ↦ ?_⟩
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  · by_cases htop : (⊤ : L) ∈ U
    · rw [eq_top_iff.mpr (le_sSup htop)]
      exact Or.inr rfl
    · have hle : sSup U ≤ ⊥ := sSup_le fun u hu ↦ by
        rcases hU hu with rfl | rfl
        · exact le_rfl
        · exact False.elim (htop hu)
      rw [le_bot_iff.mp hle]
      exact Or.inl rfl

/-- For any topological space `X`, the family `{U : Set X | IsOpen U}` of open subsets is a
subframe of the powerset frame `Set X`. -/
theorem isSubframe_setOf_isOpen (X : Type*) [TopologicalSpace X] :
    IsSubframe {U : Set X | IsOpen U} :=
  ⟨isOpen_univ, fun _ _ ha hb ↦ ha.inter hb, fun _ hU ↦ isOpen_sUnion hU⟩

end IsSubframe

end Order

/-- A bundled subframe of a frame `L`, defined as a subset containing `⊤` and closed under binary
meets `⊓` and arbitrary joins `sSup`. -/
structure Subframe (L : Type*) [Order.Frame L] where
  /-- Underlying subset bundled with its `Order.IsSubframe` closure proof. -/
  toSubtype : {s : Set L // Order.IsSubframe s}

namespace Subframe

section Frame

variable {L M N : Type*} [Order.Frame L] [Order.Frame M] [Order.Frame N]

/-- Construct a `Subframe L` from a carrier set and an `Order.IsSubframe` proof. -/
def ofSet (s : Set L) (hs : Order.IsSubframe s) : Subframe L := ⟨⟨s, hs⟩⟩

/-- Unfolding equation for `Subframe.ofSet`. -/
theorem ofSet_def (s : Set L) (hs : Order.IsSubframe s) : ofSet s hs = ⟨⟨s, hs⟩⟩ := rfl

/-- `SetLike` instance on `Subframe L`. -/
instance instSetLike : SetLike (Subframe L) L where
  coe S := S.toSubtype.val
  coe_injective S T h := by cases S; cases T; congr; exact Subtype.ext h

/-- Partial order on `Subframe L` by set inclusion. -/
instance instPartialOrder : PartialOrder (Subframe L) := .ofSetLike (Subframe L)

@[ext] lemma ext {S T : Subframe L} (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T := SetLike.ext h

/-- Two subframes are equal if and only if their underlying carrier sets coincide. -/
lemma coe_inj {S T : Subframe L} : (S : Set L) = T ↔ S = T := SetLike.coe_set_eq

@[simp, norm_cast] lemma coe_ofSet (s : Set L) (hs : Order.IsSubframe s) :
    (ofSet s hs : Set L) = s := rfl

@[simp, grind =] lemma mem_ofSet {s : Set L} (hs : Order.IsSubframe s) {a : L} :
    a ∈ ofSet s hs ↔ a ∈ s := Iff.rfl

/-- Every bundled `Subframe L` satisfies `Order.IsSubframe`. -/
lemma isSubframe (S : Subframe L) : Order.IsSubframe (S : Set L) := S.toSubtype.property

@[simp] lemma top_mem (S : Subframe L) : (⊤ : L) ∈ S := S.isSubframe.top_mem

@[simp] lemma bot_mem (S : Subframe L) : (⊥ : L) ∈ S := S.isSubframe.bot_mem

/-- Every bundled subframe is closed under binary meets `⊓`. -/
lemma inf_mem {S : Subframe L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S :=
  S.isSubframe.inf_mem ha hb

/-- Every bundled subframe is closed under binary joins `⊔`. -/
lemma sup_mem {S : Subframe L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S :=
  S.isSubframe.sup_mem ha hb

/-- Every bundled subframe is closed under arbitrary joins `sSup`. -/
lemma sSup_mem {S : Subframe L} {U : Set L} (hU : U ⊆ S) : sSup U ∈ S :=
  S.isSubframe.sSup_mem hU

/-- Every bundled subframe is closed under arbitrary indexed joins `⨆ i, g i`. -/
lemma iSup_mem {ι : Sort*} {S : Subframe L} {g : ι → L} (hg : ∀ i, g i ∈ S) : ⨆ i, g i ∈ S :=
  S.isSubframe.iSup_mem hg

/-- Every bundled subframe is closed under finite meets `t.inf f`. -/
lemma finset_inf_mem {α : Type*} {S : Subframe L} (t : Finset α) {f : α → L}
    (hf : ∀ x ∈ t, f x ∈ S) : t.inf f ∈ S :=
  S.isSubframe.finset_inf_mem t hf

/-- Every bundled subframe is closed under finite joins `t.sup f`. -/
lemma finset_sup_mem {α : Type*} {S : Subframe L} (t : Finset α) {f : α → L}
    (hf : ∀ x ∈ t, f x ∈ S) : t.sup f ∈ S :=
  S.isSubframe.finset_sup_mem t hf

/-- Partial order on the carrier subtype of a `Subframe L`. -/
instance instPartialOrderCoe (S : Subframe L) : PartialOrder S :=
  PartialOrder.lift _ Subtype.coe_injective

/-- Top element of a subframe. -/
instance instTopCoe (S : Subframe L) : Top S where top := ⟨⊤, S.top_mem⟩

/-- Bottom element of a subframe. -/
instance instBotCoe (S : Subframe L) : Bot S where bot := ⟨⊥, S.bot_mem⟩

/-- Binary join on a subframe. -/
instance instSupCoe (S : Subframe L) : Max S where max a b :=
    ⟨a ⊔ b, S.sup_mem a.property b.property⟩

/-- Binary meet on a subframe. -/
instance instInfCoe (S : Subframe L) : Min S where min a b :=
    ⟨a ⊓ b, S.inf_mem a.property b.property⟩

/-- Arbitrary join on a subframe. -/
instance instSupSetCoe (S : Subframe L) : SupSet S where
  sSup U := ⟨sSup ((↑) '' U), S.sSup_mem (Subtype.coe_image_subset (S : Set L) U)⟩

@[simp, norm_cast] lemma val_top (S : Subframe L) : ((⊤ : S) : L) = ⊤ := rfl

@[simp, norm_cast] lemma val_bot (S : Subframe L) : ((⊥ : S) : L) = ⊥ := rfl

@[simp, norm_cast] lemma val_sup {S : Subframe L} (a b : S) :
    ((a ⊔ b : S) : L) = (a : L) ⊔ b := rfl

@[simp, norm_cast] lemma val_inf {S : Subframe L} (a b : S) :
    ((a ⊓ b : S) : L) = (a : L) ⊓ b := rfl

@[simp, norm_cast] lemma val_sSup {S : Subframe L} (U : Set S) :
    ((sSup U : S) : L) = sSup ((↑) '' U) := rfl

/-- Every `Subframe L` inherits a `CompleteLattice` structure whose top, bottom, binary meets, and
arbitrary joins agree with those of `L`. -/
instance instCompleteLatticeCoe (S : Subframe L) : CompleteLattice S where
  sup := (· ⊔ ·)
  le_sup_left _ _ := Subtype.coe_le_coe.mp le_sup_left
  le_sup_right _ _ := Subtype.coe_le_coe.mp le_sup_right
  sup_le _ _ _ ha hb := Subtype.coe_le_coe.mp (sup_le ha hb)
  inf := (· ⊓ ·)
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ ha hb := Subtype.coe_le_coe.mp (le_inf ha hb)
  top := ⊤
  le_top _ := Subtype.coe_le_coe.mp le_top
  bot := ⊥
  bot_le _ := Subtype.coe_le_coe.mp bot_le
  __ := completeLatticeOfSup S fun U ↦ by
    refine ⟨fun x hx ↦ Subtype.coe_le_coe.mp (le_sSup (Set.mem_image_of_mem _ hx)),
      fun b hb ↦ Subtype.coe_le_coe.mp (sSup_le ?_)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hb hx

@[simp, norm_cast] lemma val_iSup {ι : Sort*} {S : Subframe L} (g : ι → S) :
    ((⨆ i, g i : S) : L) = ⨆ i, (g i : L) := by
  rw [iSup, val_sSup, sSup_image, iSup_range]

/-- Every `Subframe L` inherits an `Order.Frame` structure from the ambient frame `L`. -/
instance instFrameCoe (S : Subframe L) : Order.Frame S :=
  Order.Frame.ofMinimalAxioms <|
    Function.frameMinimalAxioms Order.Frame.MinimalAxioms.of ((↑) : S → L)
      Subtype.coe_le_coe val_inf fun U ↦ by rw [val_sSup, sSup_image]

/-- Canonical subtype inclusion `FrameHom S L` of a subframe `S : Subframe L`. -/
def subtype (S : Subframe L) : FrameHom S L where
  toFun := ((↑) : S → L)
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' _ := rfl

@[simp, norm_cast] lemma coe_subtype (S : Subframe L) : ⇑S.subtype = ((↑) : S → L) := rfl

@[simp, grind =] lemma subtype_apply (S : Subframe L) (x : S) : S.subtype x = (x : L) := rfl

/-- The canonical frame homomorphism `Subframe.subtype : FrameHom S L` is injective. -/
theorem subtype_injective (S : Subframe L) : Function.Injective S.subtype :=
  Subtype.coe_injective

/-! ### Complete lattice of subframes, closure, and structural induction -/

/-- The largest subframe `⊤` of `L` with carrier `Set.univ`. -/
instance instTop : Top (Subframe L) where
  top := ofSet Set.univ Order.isSubframe_univ

/-- The smallest subframe `⊥` of `L` with carrier `{⊥, ⊤}`. -/
instance instBot : Bot (Subframe L) where
  bot := ofSet {⊥, ⊤} Order.isSubframe_pair_bot_top

/-- Binary intersection of subframes. -/
instance instInf : Min (Subframe L) where
  min S T := ofSet ((S : Set L) ∩ T)
    ⟨⟨S.top_mem, T.top_mem⟩,
      fun _ _ ha hb ↦ ⟨S.inf_mem ha.1 hb.1, T.inf_mem ha.2 hb.2⟩,
      fun _ hU ↦
        ⟨S.sSup_mem (hU.trans Set.inter_subset_left),
          T.sSup_mem (hU.trans Set.inter_subset_right)⟩⟩

/-- Arbitrary intersection of a family of subframes. -/
instance instInfSet : InfSet (Subframe L) where
  sInf 𝒮 := ofSet (⋂ S ∈ 𝒮, (S : Set L))
    ⟨Set.mem_iInter₂.mpr fun S _ ↦ S.top_mem,
      fun _ _ ha hb ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.inf_mem (Set.mem_iInter₂.mp ha S hS) (Set.mem_iInter₂.mp hb S hS),
      fun _ hU ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.sSup_mem fun _ hx ↦ Set.mem_iInter₂.mp (hU hx) S hS⟩

/-- `Inhabited` instance on `Subframe L` via `⊥`. -/
instance instInhabited : Inhabited (Subframe L) := ⟨⊥⟩

@[simp, norm_cast] lemma coe_top : ((⊤ : Subframe L) : Set L) = Set.univ := rfl

@[simp, norm_cast] lemma coe_bot : ((⊥ : Subframe L) : Set L) = {⊥, ⊤} := rfl

@[simp, norm_cast] lemma coe_inf (S T : Subframe L) :
    ((S ⊓ T : Subframe L) : Set L) = (S : Set L) ∩ T := rfl

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set (Subframe L)) :
    ((sInf 𝒮 : Subframe L) : Set L) = ⋂ S ∈ 𝒮, (S : Set L) := rfl

@[simp] lemma mem_top (a : L) : a ∈ (⊤ : Subframe L) := trivial

@[simp] lemma mem_bot {a : L} : a ∈ (⊥ : Subframe L) ↔ a = ⊥ ∨ a = ⊤ := Iff.rfl

@[simp] lemma mem_inf {S T : Subframe L} {a : L} : a ∈ S ⊓ T ↔ a ∈ S ∧ a ∈ T := Iff.rfl

@[simp] lemma mem_sInf {𝒮 : Set (Subframe L)} {a : L} :
    a ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, a ∈ S := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

/-- Complete lattice structure on `Subframe L` ordered by inclusion, with set-theoretic
intersections as arbitrary infima, `Set.univ` as `⊤`, and `{⊥, ⊤}` as `⊥`. -/
instance instCompleteLattice : CompleteLattice (Subframe L) where
  bot := ⊥
  bot_le S _ ha := by rcases ha with rfl | rfl; exacts [S.bot_mem, S.top_mem]
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (Subframe L)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

@[simp] lemma eq_top_iff {S : Subframe L} : S = ⊤ ↔ ∀ a : L, a ∈ S :=
  ⟨fun h a ↦ h ▸ mem_top a, fun h ↦ ext fun a ↦ ⟨fun _ ↦ trivial, fun _ ↦ h a⟩⟩

/-- The least subframe `⟨A⟩_Frm` of `L` containing a subset `A : Set L`. -/
def closure (A : Set L) : Subframe L := sInf {S : Subframe L | A ⊆ S}

/-- Unfolding equation for `Subframe.closure`. -/
theorem closure_def (A : Set L) : closure A = sInf {S : Subframe L | A ⊆ S} := rfl

@[simp, grind =] lemma mem_closure {A : Set L} {x : L} :
    x ∈ closure A ↔ ∀ ⦃S : Subframe L⦄, A ⊆ S → x ∈ S := mem_sInf

@[simp] lemma subset_closure (A : Set L) : A ⊆ closure A :=
  fun _ hx ↦ mem_closure.mpr fun _ hS ↦ hS hx

/-- Every generator `x ∈ A` belongs to the generated subframe `Subframe.closure A`. -/
lemma mem_closure_of_mem {A : Set L} {x : L} (hx : x ∈ A) : x ∈ closure A :=
  subset_closure A hx

/-- `Subframe.closure A` is contained in `S` if and only if `A ⊆ S`. -/
@[simp] theorem closure_le {A : Set L} {S : Subframe L} : closure A ≤ S ↔ A ⊆ S :=
  ⟨(subset_closure A).trans, fun h ↦ sInf_le h⟩

/-- `Subframe.closure` is monotone with respect to set inclusion. -/
theorem closure_mono {A B : Set L} (hAB : A ⊆ B) : closure A ≤ closure B :=
  closure_le.mpr (hAB.trans (subset_closure B))

/-- Taking the subframe closure of the underlying set of `S : Subframe L` recovers `S`. -/
@[simp] theorem closure_coe (S : Subframe L) : closure (S : Set L) = S :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (S : Set L))

/-- Galois insertion between `Subframe.closure` and coercion `SetLike.coe : Subframe L → Set L`. -/
def gi : GaloisInsertion (@closure L _) SetLike.coe where
  choice A hA := ofSet A
    (Set.Subset.antisymm hA (subset_closure A) ▸ (closure A).isSubframe)
  gc _ _ := closure_le
  le_l_u S := subset_closure (S : Set L)
  choice_eq A hA := coe_inj.mp (Set.Subset.antisymm hA (subset_closure A)).symm

/-- Structural induction principle for `Subframe.closure A`: any predicate holding on `A` and `⊤`
and closed under binary meets and arbitrary joins holds on all of `Subframe.closure A`. -/
@[elab_as_elim]
theorem closure_induction {A : Set L} {p : (x : L) → x ∈ closure A → Prop}
    (mem : ∀ x (hx : x ∈ A), p x (mem_closure_of_mem hx))
    (top : p ⊤ (closure A).top_mem)
    (inf : ∀ x y hx hy, p x hx → p y hy → p (x ⊓ y) ((closure A).inf_mem hx hy))
    (sSup_mem : ∀ (U : Set L) (hU : U ⊆ closure A),
      (∀ u (hu : u ∈ U), p u (hU hu)) → p (sSup U) ((closure A).sSup_mem hU))
    {x : L} (hx : x ∈ closure A) : p x hx := by
  let P : Subframe L := ofSet {z : L | ∃ hz : z ∈ closure A, p z hz}
    ⟨⟨(closure A).top_mem, top⟩,
      fun _ _ ⟨ha, pa⟩ ⟨hb, pb⟩ ↦ ⟨(closure A).inf_mem ha hb, inf _ _ ha hb pa pb⟩,
      fun U hU ↦
        have hU' : U ⊆ closure A := fun u hu ↦ (hU hu).1
        ⟨(closure A).sSup_mem hU', sSup_mem U hU' fun u hu ↦ (hU hu).2⟩⟩
  exact ((closure_le (S := P)).mpr (fun y hy ↦ ⟨mem_closure_of_mem hy, mem y hy⟩) hx).2

/-! ### Functoriality of subframes along frame homomorphisms -/

/-- Direct image `f(S)` of a `Subframe L` along a `FrameHom L M`. -/
def map (f : FrameHom L M) (S : Subframe L) : Subframe M :=
  ofSet (f '' S)
    ⟨⟨⊤, S.top_mem, map_top f⟩,
      fun _ _ ⟨a, ha, e₁⟩ ⟨b, hb, e₂⟩ ↦ ⟨a ⊓ b, S.inf_mem ha hb, e₁ ▸ e₂ ▸ map_inf f a b⟩,
      fun V hV ↦ by
        let U : Set L := {x : L | x ∈ S ∧ f x ∈ V}
        have hUS : U ⊆ S := fun _ hx ↦ hx.1
        have hfU : f '' U = V := Set.Subset.antisymm
          (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
          (fun v hv ↦ by
            obtain ⟨x, hx, hfx⟩ := hV hv
            exact ⟨x, ⟨hx, hfx.symm ▸ hv⟩, hfx⟩)
        exact ⟨sSup U, S.sSup_mem hUS, by rw [map_sSup, hfU]⟩⟩

@[simp, norm_cast] lemma coe_map (f : FrameHom L M) (S : Subframe L) :
    (S.map f : Set M) = f '' S := rfl

@[simp, grind =] lemma mem_map {f : FrameHom L M} {S : Subframe L} {y : M} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

/-- Preimage `f⁻¹(T)` of a `Subframe M` along a `FrameHom L M`. -/
def comap (f : FrameHom L M) (T : Subframe M) : Subframe L :=
  ofSet (f ⁻¹' T)
    ⟨by rw [Set.mem_preimage, map_top]; exact T.top_mem,
      fun a b ha hb ↦ by rw [Set.mem_preimage, map_inf]; exact T.inf_mem ha hb,
      fun U hU ↦ by
        rw [Set.mem_preimage, map_sSup]
        exact T.sSup_mem (Set.image_subset_iff.mpr hU)⟩

@[simp, norm_cast] lemma coe_comap (f : FrameHom L M) (T : Subframe M) :
    (T.comap f : Set L) = f ⁻¹' T := rfl

@[simp, grind =] lemma mem_comap {f : FrameHom L M} {T : Subframe M} {x : L} :
    x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

/-- Direct image of a subframe along `FrameHom.id L` is itself. -/
@[simp] theorem map_id (S : Subframe L) : S.map (FrameHom.id L) = S :=
  coe_inj.mp (Set.image_id (S : Set L))

/-- Covariant functoriality of `Subframe.map` under composition of frame homomorphisms. -/
@[simp] theorem map_comp (g : FrameHom M N) (f : FrameHom L M) (S : Subframe L) :
    S.map (g.comp f) = (S.map f).map g :=
  coe_inj.mp (Set.image_image g f (S : Set L)).symm

/-- Preimage of a subframe along `FrameHom.id L` is itself. -/
@[simp] theorem comap_id (S : Subframe L) : S.comap (FrameHom.id L) = S :=
  coe_inj.mp rfl

/-- Contravariant functoriality of `Subframe.comap` under composition of frame homomorphisms. -/
@[simp] theorem comap_comp (g : FrameHom M N) (f : FrameHom L M) (U : Subframe N) :
    U.comap (g.comp f) = (U.comap g).comap f :=
  coe_inj.mp rfl

/-- `Subframe.map f` is left adjoint to `Subframe.comap f`: `S.map f ≤ T ↔ S ≤ T.comap f`. -/
lemma map_le_iff_le_comap {f : FrameHom L M} {S : Subframe L} {T : Subframe M} :
    S.map f ≤ T ↔ S ≤ T.comap f := Set.image_subset_iff

/-- Monotone Galois connection between `Subframe.map f` and `Subframe.comap f`. -/
theorem gc_map_comap (f : FrameHom L M) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ map_le_iff_le_comap

/-- Direct image of a generated subframe along `f : FrameHom L M` equals the subframe generated by
the direct image `f '' A`. -/
theorem map_closure (f : FrameHom L M) (A : Set L) :
    (closure A).map f = closure (f '' A) :=
  le_antisymm
    (by
      rw [map_le_iff_le_comap, closure_le, coe_comap, ← Set.image_subset_iff]
      exact subset_closure (f '' A))
    (by
      rw [closure_le, coe_map]
      exact Set.image_mono (subset_closure A))

end Frame

end Subframe

namespace FrameHom

section Range

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- The homomorphic range `ran(f) = f(L)` of a frame homomorphism `f : FrameHom L M` as a
`Subframe M`. -/
def range (f : FrameHom L M) : Subframe M := (⊤ : Subframe L).map f

/-- Unfolding equation for `FrameHom.range`. -/
theorem range_def (f : FrameHom L M) : f.range = (⊤ : Subframe L).map f := rfl

@[simp, norm_cast] lemma coe_range (f : FrameHom L M) :
    (f.range : Set M) = Set.range f := by
  rw [range_def, Subframe.coe_map, Subframe.coe_top, Set.image_univ]

@[simp, grind =] lemma mem_range {f : FrameHom L M} {y : M} :
    y ∈ f.range ↔ ∃ x : L, f x = y := by
  rw [← SetLike.mem_coe, coe_range, Set.mem_range]

/-- Corestriction of a frame homomorphism `f : FrameHom L M` onto its range subframe `f.range`. -/
def rangeRestrict (f : FrameHom L M) : FrameHom L f.range where
  toFun x := ⟨f x, mem_range.mpr ⟨x, rfl⟩⟩
  map_inf' a b := Subtype.ext (map_inf f a b)
  map_top' := Subtype.ext (map_top f)
  map_sSup' U := Subtype.ext <| by
    change f (sSup U) = ((sSup ((fun x ↦ (⟨f x, mem_range.mpr ⟨x, rfl⟩⟩ : f.range)) '' U) :
      f.range) : M)
    rw [Subframe.val_sSup, map_sSup, ← Set.image_comp]
    rfl

@[simp, norm_cast, grind =] lemma coe_rangeRestrict (f : FrameHom L M) (x : L) :
    (f.rangeRestrict x : M) = f x := rfl

/-- The corestriction `f.rangeRestrict : FrameHom L f.range` is surjective. -/
theorem rangeRestrict_surjective (f : FrameHom L M) :
    Function.Surjective f.rangeRestrict := fun ⟨_, hy⟩ ↦
  let ⟨x, hx⟩ := mem_range.mp hy; ⟨x, Subtype.ext hx⟩

end Range

end FrameHom

/-! ### Non-vacuity and non-tautology witnesses on `Fin 3` and `Set ℚ` -/

namespace Order

/-- Non-vacuity witness: on the nontrivial three-element linear frame `Fin 3`, `{0, 2}` satisfies
`Order.IsSubframe`. -/
theorem isSubframe_pair_zero_two_fin_three :
    IsSubframe ({0, 2} : Set (Fin 3)) := isSubframe_pair_bot_top

/-- `{0, 2}` is a proper subset of `Fin 3` since `(1 : Fin 3) ∉ {0, 2}`. -/
theorem pair_zero_two_fin_three_ne_univ :
    ({0, 2} : Set (Fin 3)) ≠ Set.univ := fun h ↦ by
  have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ trivial
  rcases Set.mem_insert_iff.mp h1 with h0 | h2
  · exact absurd h0 (by decide)
  · exact absurd (Set.mem_singleton_iff.mp h2) (by decide)

/-- In `Fin 3`, `{0, 1}` is closed under arbitrary joins `sSup`. -/
theorem sSup_mem_pair_zero_one_fin_three {U : Set (Fin 3)}
    (hU : U ⊆ ({0, 1} : Set (Fin 3))) : sSup U ∈ ({0, 1} : Set (Fin 3)) := by
  have hle : sSup U ≤ 1 := sSup_le fun u hu ↦ by
    rcases hU hu with rfl | h1
    · exact bot_le
    · rw [Set.mem_singleton_iff.mp h1]
  match s : sSup U with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | 2 =>
    rw [s] at hle
    exact absurd hle (by decide)

/-- In `Fin 3`, `{0, 1}` is closed under binary meets `⊓`. -/
theorem inf_mem_pair_zero_one_fin_three {a b : Fin 3}
    (ha : a ∈ ({0, 1} : Set (Fin 3))) (hb : b ∈ ({0, 1} : Set (Fin 3))) :
    a ⊓ b ∈ ({0, 1} : Set (Fin 3)) := by
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact Or.inl rfl
  · rw [Set.mem_singleton_iff.mp hb]; exact Or.inl rfl
  · rw [Set.mem_singleton_iff.mp ha]; exact Or.inl rfl
  · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]; exact Or.inr rfl

/-- Non-tautology witness: in `Fin 3`, `{0, 1}` is closed under `sSup` and `⊓`, yet fails
`Order.IsSubframe` because `⊤ = 2 ∉ {0, 1}`. -/
theorem not_isSubframe_pair_zero_one_fin_three :
    ¬ IsSubframe ({0, 1} : Set (Fin 3)) := fun h ↦ by
  rcases Set.mem_insert_iff.mp h.top_mem with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd (Set.mem_singleton_iff.mp h1) (by decide)

/-- In `Fin 3`, `{1, 2}` contains `⊤ = 2`. -/
theorem top_mem_pair_one_two_fin_three : (⊤ : Fin 3) ∈ ({1, 2} : Set (Fin 3)) :=
  Or.inr rfl

/-- In `Fin 3`, `{1, 2}` is closed under binary meets `⊓`. -/
theorem inf_mem_pair_one_two_fin_three {a b : Fin 3}
    (ha : a ∈ ({1, 2} : Set (Fin 3))) (hb : b ∈ ({1, 2} : Set (Fin 3))) :
    a ⊓ b ∈ ({1, 2} : Set (Fin 3)) := by
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact Or.inl rfl
  · rw [Set.mem_singleton_iff.mp hb]; exact Or.inl rfl
  · rw [Set.mem_singleton_iff.mp ha]; exact Or.inl rfl
  · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]; exact Or.inr rfl

/-- Non-tautology witness: in `Fin 3`, `{1, 2}` contains `⊤` and is closed under `⊓`, yet fails
`Order.IsSubframe` because `sSup ∅ = 0 ∉ {1, 2}`. -/
theorem not_isSubframe_pair_one_two_fin_three :
    ¬ IsSubframe ({1, 2} : Set (Fin 3)) := fun h ↦ by
  rcases Set.mem_insert_iff.mp h.bot_mem with h1 | h2
  · exact absurd h1 (by decide)
  · exact absurd (Set.mem_singleton_iff.mp h2) (by decide)

end Order

namespace Subframe

/-- The subframe `{U : Set ℚ | IsOpen U}` of open subsets inside the powerset frame `Set ℚ`. -/
def opensRat : Subframe (Set ℚ) :=
  ofSet {U : Set ℚ | IsOpen U} (Order.isSubframe_setOf_isOpen ℚ)

/-- Unfolding equation for `Subframe.opensRat`. -/
theorem opensRat_def :
    opensRat = ofSet {U : Set ℚ | IsOpen U} (Order.isSubframe_setOf_isOpen ℚ) := rfl

@[simp, norm_cast] lemma coe_opensRat :
    (opensRat : Set (Set ℚ)) = {U : Set ℚ | IsOpen U} := rfl

@[simp, grind =] lemma mem_opensRat {U : Set ℚ} : U ∈ opensRat ↔ IsOpen U := Iff.rfl

/-- The open upper ray `Set.Ioi (0 : ℚ)` belongs to `Subframe.opensRat`. -/
theorem mem_opensRat_Ioi_zero : Set.Ioi (0 : ℚ) ∈ opensRat :=
  mem_opensRat.mpr isOpen_Ioi

/-- The ambient complement `(Set.Ioi (0 : ℚ))ᶜ = Set.Iic (0 : ℚ)` is not open in `ℚ`, so
`Subframe.opensRat` is not closed under ambient pseudocomplements. -/
theorem not_mem_opensRat_compl_Ioi_zero : (Set.Ioi (0 : ℚ))ᶜ ∉ opensRat := by
  rw [mem_opensRat, Set.compl_Ioi]
  intro hopen
  have h0 : (0 : ℚ) ∈ interior (Set.Iic (0 : ℚ)) := by
    rw [hopen.interior_eq]
    exact Set.mem_Iic.mpr le_rfl
  rw [interior_Iic] at h0
  exact lt_irrefl (0 : ℚ) h0

/-- `Subframe.opensRat` is not closed under ambient Heyting implication `⇨` in `Set ℚ`: both
`Set.Ioi (0 : ℚ)` and `⊥` lie in `Subframe.opensRat`, whereas `Set.Ioi (0 : ℚ) ⇨ ⊥` does not. -/
theorem not_mem_opensRat_himp_Ioi_zero_bot :
    (Set.Ioi (0 : ℚ) ⇨ (⊥ : Set ℚ)) ∉ opensRat := by
  rw [himp_bot]
  exact not_mem_opensRat_compl_Ioi_zero

end Subframe
