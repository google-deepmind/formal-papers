module

public import Mathlib.Topology.Bases

/-!
# Soft Sets, Soft Points, Complete Boolean Algebra, and Soft Topologies

Foundational definitions and lattice-theoretic API for Molodtsov's soft sets, soft points, and
Shabir--Naz soft topologies over arbitrary types `Z : Type u` and `E : Type v`.

A soft set `A : SoftSet Z E` is a parameter-indexed family `A : E → Set Z`, canonically
isomorphic via `SoftSet.orderIsoSet : SoftSet Z E ≃o Set (SoftPoint Z E)` to subsets of soft
points `SoftPoint Z E` (`Z × E`), forming a `CompleteBooleanAlgebra`. The canonical soft topology
carrier `τ : SoftTopology Z E` (with compatibility alias `SoftTopologicalSpace Z E`) is a
predicate `τ.IsOpen : SoftSet Z E → Prop` containing `⊥`, `⊤` and closed under `⊓` and `sSup`,
forming a `CompleteLattice` order-isomorphic to `(TopologicalSpace (SoftPoint Z E))ᵒᵈ`.

## Main declarations

- `SoftSet`, `SoftSet.coe_mk`, `SoftSet.ext`, `SoftSet.ext_iff`, `SoftSet.const`,
  `SoftSet.const_apply`: parameter-indexed soft sets and constant soft sets.
- `SoftPoint`, `SoftPoint.equivProd`, `SoftPoint.equivProdSwap`: soft points over `(Z, E)` and
  their product equivalences.
- `SoftSet.instCompleteBooleanAlgebra`, `SoftSet.singlePoint`, `SoftSet.IsStable`,
  `SoftSet.toPointSet`, `SoftSet.ofPointSet`, `SoftSet.orderIsoSet`: complete Boolean algebra
  structure on `SoftSet Z E`, singleton soft points, stable soft sets, and the order isomorphism
  with `Set (SoftPoint Z E)`.
- `SoftTopology`, `SoftTopologicalSpace`, `SoftTopology.instCompleteLattice`,
  `SoftTopology.indiscrete`, `SoftTopology.discrete`, `SoftTopology.generateFrom`,
  `SoftTopology.join_eq_generateFrom_inter`, `SoftTopology.toTopologicalSpace`,
  `SoftTopology.ofTopologicalSpace`, `SoftTopology.orderIsoTopologicalSpaceDual`,
  `SoftTopology.equivSoftTopologicalSpace`: canonical soft topology carrier, complete lattice of
  soft topologies, generated topologies, joins via meets, and correspondence with crisp topologies.
- `SoftTopology.IsClosed`, `SoftTopology.interior`, `SoftTopology.closure`, `SoftTopology.IsDense`,
  `SoftTopology.IsBase`, `SoftTopology.simpleExtension`, `SoftTopology.sliceTopology`: soft
  closed sets, interior, closure, density, bases, simple extensions, and slice crisp topologies.

## References

* Samer Al Ghour, Zanyar A. Ameen, *Soft Maximal Topologies*, arXiv:2208.07691 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set Topology

universe u v

/-! ### Soft sets -/

/-- A **soft set** over a base type `Z` with parameter type `E` is a parameter-indexed family of
subsets `E → Set Z`. -/
structure SoftSet (Z : Type u) (E : Type v) where
  /-- The underlying parameter-indexed family of subsets of `Z`. -/
  toFun : E → Set Z

/-! ### Soft points -/

/-- A **soft point** over a base type `Z` and parameter type `E`, consisting of a base element
`point : Z` and a parameter `param : E`. -/
@[ext]
structure SoftPoint (Z : Type u) (E : Type v) where
  /-- The underlying base point in `Z`. -/
  point : Z
  /-- The parameter coordinate in `E`. -/
  param : E

namespace SoftPoint

variable {Z : Type u} {E : Type v}

/-- `SoftPoint Z E` is inhabited whenever `Z` and `E` are inhabited. -/
instance instInhabited [Inhabited Z] [Inhabited E] : Inhabited (SoftPoint Z E) :=
  ⟨⟨default, default⟩⟩

/-- Canonical equivalence between `SoftPoint Z E` and `Z × E`. -/
@[expose] def equivProd : SoftPoint Z E ≃ Z × E where
  toFun p := (p.point, p.param)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (p : SoftPoint Z E) :
    equivProd p = (p.point, p.param) := rfl

@[simp, grind =] theorem equivProd_symm_apply (q : Z × E) :
    (equivProd : SoftPoint Z E ≃ Z × E).symm q = ⟨q.1, q.2⟩ := rfl

/-- Canonical equivalence between `SoftPoint Z E` and `E × Z`. -/
@[expose] def equivProdSwap : SoftPoint Z E ≃ E × Z where
  toFun p := (p.param, p.point)
  invFun q := ⟨q.2, q.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProdSwap_apply (p : SoftPoint Z E) :
    equivProdSwap p = (p.param, p.point) := rfl

@[simp, grind =] theorem equivProdSwap_symm_apply (q : E × Z) :
    (equivProdSwap : SoftPoint Z E ≃ E × Z).symm q = ⟨q.2, q.1⟩ := rfl

end SoftPoint

/-! ### Soft sets: soft point membership and complete Boolean algebra -/

namespace SoftSet

section CoercionAndMembership

variable {Z : Type u} {E : Type v}

/-- Coercion viewing a soft set `F : SoftSet Z E` as its underlying map `E → Set Z`. -/
instance instCoeFun : CoeFun (SoftSet Z E) (fun _ ↦ E → Set Z) := ⟨SoftSet.toFun⟩

/-- Evaluating `⟨f⟩ : SoftSet Z E` at parameter `e` yields `f e`. -/
@[simp] theorem coe_mk (f : E → Set Z) (e : E) : (⟨f⟩ : SoftSet Z E) e = f e := rfl

theorem mk_apply (f : E → Set Z) (e : E) : (⟨f⟩ : SoftSet Z E) e = f e := rfl

/-- The coercion from `SoftSet Z E` to `E → Set Z` is injective. -/
theorem coe_injective : Function.Injective (fun A : SoftSet Z E ↦ (A : E → Set Z)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- Two soft sets over `Z` with parameter set `E` are equal if they agree at every parameter
`e : E`. -/
@[ext (iff := false)]
theorem ext {F G : SoftSet Z E} (h : ∀ e : E, F e = G e) : F = G :=
  coe_injective (funext h)

/-- Two soft sets over `Z` with parameter set `E` are equal if and only if they take the same
value at every parameter `e : E`. -/
theorem ext_iff {F G : SoftSet Z E} : F = G ↔ ∀ e : E, F e = G e :=
  ⟨fun h _ ↦ h ▸ rfl, ext⟩

theorem ext_iff_apply {A B : SoftSet Z E} : A = B ↔ ∀ e, A e = B e :=
  ext_iff

/-- Soft point membership `p ∈ A`, meaning `p.point ∈ A p.param`. -/
instance (priority := low) instMembershipSoftPoint : Membership (SoftPoint Z E) (SoftSet Z E) where
  mem A p := p.point ∈ A p.param

theorem mem_softPoint_iff {p : SoftPoint Z E} {A : SoftSet Z E} :
    p ∈ A ↔ p.point ∈ A p.param := Iff.rfl

@[simp, grind =] theorem mem_mk {p : SoftPoint Z E} {f : E → Set Z} :
    p ∈ (⟨f⟩ : SoftSet Z E) ↔ p.point ∈ f p.param := Iff.rfl

/-- Soft sets are equal if and only if they contain the same soft points. -/
theorem ext_iff_mem {A B : SoftSet Z E} : A = B ↔ ∀ p : SoftPoint Z E, p ∈ A ↔ p ∈ B :=
  ⟨fun h _ ↦ h ▸ Iff.rfl, fun h ↦ ext_iff_apply.mpr fun e ↦ Set.ext fun z ↦ h ⟨z, e⟩⟩

end CoercionAndMembership

section Lattice

variable {Z : Type u} {E : Type v}

/-- Pointwise `CompleteBooleanAlgebra` structure on `SoftSet Z E`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (SoftSet Z E) := by
  let le : LE (SoftSet Z E) := ⟨fun A B ↦ ∀ e, A e ⊆ B e⟩
  let lt : LT (SoftSet Z E) := ⟨fun A B ↦ A ≤ B ∧ ¬ B ≤ A⟩
  let bot : Bot (SoftSet Z E) := ⟨⟨fun _ ↦ ∅⟩⟩
  let top : Top (SoftSet Z E) := ⟨⟨fun _ ↦ Set.univ⟩⟩
  let min : Min (SoftSet Z E) := ⟨fun A B ↦ ⟨fun e ↦ A e ∩ B e⟩⟩
  let max : Max (SoftSet Z E) := ⟨fun A B ↦ ⟨fun e ↦ A e ∪ B e⟩⟩
  let compl : Compl (SoftSet Z E) := ⟨fun A ↦ ⟨fun e ↦ (A e)ᶜ⟩⟩
  let sdiff : SDiff (SoftSet Z E) := ⟨fun A B ↦ ⟨fun e ↦ A e \ B e⟩⟩
  let himp : HImp (SoftSet Z E) := ⟨fun A B ↦ ⟨fun e ↦ A e ⇨ B e⟩⟩
  let supSet : SupSet (SoftSet Z E) := ⟨fun S ↦ ⟨fun e ↦ ⋃ A ∈ S, A e⟩⟩
  let infSet : InfSet (SoftSet Z E) := ⟨fun S ↦ ⟨fun e ↦ ⋂ A ∈ S, A e⟩⟩
  exact coe_injective.completeBooleanAlgebra (fun A : SoftSet Z E ↦ (A : E → Set Z))
    (by intro _ _; rfl) (by intro _ _; exact lt_iff_le_not_ge.symm)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ funext fun e ↦ by simp only [iSup_apply, Set.iSup_eq_iUnion]; rfl)
    (fun S ↦ funext fun e ↦ by simp only [iInf_apply, Set.iInf_eq_iInter]; rfl)
    rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `SoftSet Z E` is inhabited by the null soft set `⊥`. -/
instance instInhabited : Inhabited (SoftSet Z E) := ⟨⊥⟩

@[simp, grind =] theorem bot_apply (e : E) : (⊥ : SoftSet Z E) e = ∅ := rfl

@[simp, grind =] theorem top_apply (e : E) : (⊤ : SoftSet Z E) e = Set.univ := rfl

@[simp, grind =] theorem compl_apply (A : SoftSet Z E) (e : E) : Aᶜ e = (A e)ᶜ := rfl

@[simp, grind =] theorem inf_apply (A B : SoftSet Z E) (e : E) : (A ⊓ B) e = A e ∩ B e := rfl

@[simp, grind =] theorem sup_apply (A B : SoftSet Z E) (e : E) : (A ⊔ B) e = A e ∪ B e := rfl

@[simp, grind =] theorem sdiff_apply (A B : SoftSet Z E) (e : E) : (A \ B) e = A e \ B e := rfl

@[simp, grind =] theorem sSup_apply (S : Set (SoftSet Z E)) (e : E) :
    (sSup S) e = ⋃ A ∈ S, A e := rfl

@[simp, grind =] theorem sInf_apply (S : Set (SoftSet Z E)) (e : E) :
    (sInf S) e = ⋂ A ∈ S, A e := rfl

@[simp, grind =] theorem iSup_apply {ι : Sort*} (f : ι → SoftSet Z E) (e : E) :
    (⨆ i, f i) e = ⋃ i, f i e := by simp [iSup]

@[simp, grind =] theorem iInf_apply {ι : Sort*} (f : ι → SoftSet Z E) (e : E) :
    (⨅ i, f i) e = ⋂ i, f i e := by simp [iInf]

@[simp, grind =] theorem mem_bot {p : SoftPoint Z E} : p ∈ (⊥ : SoftSet Z E) ↔ False := Iff.rfl

@[simp] theorem mem_top (p : SoftPoint Z E) : p ∈ (⊤ : SoftSet Z E) := trivial

@[simp, grind =] theorem mem_inf {p : SoftPoint Z E} {A B : SoftSet Z E} :
    p ∈ A ⊓ B ↔ p ∈ A ∧ p ∈ B := Iff.rfl

@[simp, grind =] theorem mem_sup {p : SoftPoint Z E} {A B : SoftSet Z E} :
    p ∈ A ⊔ B ↔ p ∈ A ∨ p ∈ B := Iff.rfl

@[simp, grind =] theorem mem_compl {p : SoftPoint Z E} {A : SoftSet Z E} :
    p ∈ Aᶜ ↔ p ∉ A := Iff.rfl

@[simp, grind =] theorem mem_sdiff {p : SoftPoint Z E} {A B : SoftSet Z E} :
    p ∈ A \ B ↔ p ∈ A ∧ p ∉ B := Iff.rfl

@[simp, grind =] theorem mem_sSup {p : SoftPoint Z E} {S : Set (SoftSet Z E)} :
    p ∈ sSup S ↔ ∃ A ∈ S, p ∈ A := by simp [mem_softPoint_iff]

@[simp, grind =] theorem mem_sInf {p : SoftPoint Z E} {S : Set (SoftSet Z E)} :
    p ∈ sInf S ↔ ∀ A ∈ S, p ∈ A := by simp [mem_softPoint_iff]

@[simp, grind =] theorem mem_iSup {ι : Sort*} {p : SoftPoint Z E} {f : ι → SoftSet Z E} :
    p ∈ ⨆ i, f i ↔ ∃ i, p ∈ f i := by simp [mem_softPoint_iff]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {p : SoftPoint Z E} {f : ι → SoftSet Z E} :
    p ∈ ⨅ i, f i ↔ ∀ i, p ∈ f i := by simp [mem_softPoint_iff]

/-- `SoftSet Z E` is nontrivial whenever `Z` and `E` are both nonempty. -/
@[expose] instance instNontrivial [Nonempty Z] [Nonempty E] : Nontrivial (SoftSet Z E) := by
  obtain ⟨z⟩ := ‹Nonempty Z›; obtain ⟨e⟩ := ‹Nonempty E›
  refine ⟨⊥, ⊤, fun h ↦ ?_⟩
  have hz : z ∈ (⊥ : SoftSet Z E) e := by simp [h]
  exact hz

@[grind =] protected theorem le_iff {A B : SoftSet Z E} : A ≤ B ↔ ∀ e, A e ⊆ B e := Iff.rfl

theorem le_iff_mem {A B : SoftSet Z E} : A ≤ B ↔ ∀ p : SoftPoint Z E, p ∈ A → p ∈ B :=
  ⟨fun h p hp ↦ h p.param hp, fun h e z hz ↦ h ⟨z, e⟩ hz⟩

@[grind =] protected theorem disjoint_iff {A B : SoftSet Z E} :
    Disjoint A B ↔ ∀ e, Disjoint (A e) (B e) := by
  rw [_root_.disjoint_iff, ext_iff_apply]; simp [Set.disjoint_iff_inter_eq_empty]

theorem disjoint_iff_inf_eq_bot {A B : SoftSet Z E} : Disjoint A B ↔ A ⊓ B = ⊥ :=
  _root_.disjoint_iff

theorem ne_bot_iff_exists_mem {A : SoftSet Z E} : A ≠ ⊥ ↔ ∃ p : SoftPoint Z E, p ∈ A := by
  rw [ne_eq, ext_iff_mem]; simp

end Lattice

section PointAndConst

variable {Z : Type u} {E : Type v}

/-- The singleton soft point set `singlePoint z e` containing solely the soft point `⟨z, e⟩`,
defined without requiring `DecidableEq E`. -/
@[expose] def singlePoint (z : Z) (e : E) : SoftSet Z E where
  toFun e' := {w | e' = e ∧ w = z}

/-- Definitional unfolding of `SoftSet.singlePoint`. -/
theorem singlePoint_def (z : Z) (e : E) :
    singlePoint z e = ⟨fun e' ↦ {w | e' = e ∧ w = z}⟩ := rfl

@[simp, grind =] theorem mem_singlePoint_iff {p : SoftPoint Z E} {z : Z} {e : E} :
    p ∈ singlePoint z e ↔ p = ⟨z, e⟩ := by
  rcases p with ⟨w, e'⟩; simp [singlePoint, SoftPoint.ext_iff, and_comm]

@[simp] theorem singlePoint_apply_self (z : Z) (e : E) : singlePoint z e e = {z} := by
  ext _; simp [singlePoint]

@[simp] theorem singlePoint_apply_ne (z : Z) {e e' : E} (h : e' ≠ e) :
    singlePoint z e e' = ∅ := by
  ext _; simp [singlePoint, h]

@[simp] theorem singlePoint_ne_bot (z : Z) (e : E) : singlePoint z e ≠ ⊥ :=
  ne_bot_iff_exists_mem.mpr ⟨⟨z, e⟩, mem_singlePoint_iff.mpr rfl⟩

@[simp] theorem singlePoint_le_iff {z : Z} {e : E} {A : SoftSet Z E} :
    singlePoint z e ≤ A ↔ ⟨z, e⟩ ∈ A := by simp [le_iff_mem]

/-- The constant soft set associated to a crisp subset `U : Set Z`, assigning `U` to every
parameter `e : E`. -/
@[expose] def const (U : Set Z) : SoftSet Z E := ⟨fun _ ↦ U⟩

/-- Evaluating `SoftSet.const U` at any parameter yields `U`. -/
@[simp] theorem const_apply (U : Set Z) (e : E) : (const U : SoftSet Z E) e = U := rfl

/-- Definitional unfolding of `SoftSet.const`. -/
theorem const_def (Y : Set Z) : (const Y : SoftSet Z E) = ⟨fun _ ↦ Y⟩ := rfl

@[simp, grind =] theorem softPoint_mem_const_iff {p : SoftPoint Z E} {Y : Set Z} :
    p ∈ (const Y : SoftSet Z E) ↔ p.point ∈ Y := Iff.rfl

/-- A soft set `A : SoftSet Z E` is **stable** if all of its parameter fibers coincide with a
single subset `Y : Set Z`. -/
@[expose] def IsStable (A : SoftSet Z E) : Prop := ∃ Y : Set Z, ∀ e, A e = Y

/-- Definitional unfolding of `SoftSet.IsStable`. -/
theorem isStable_def (A : SoftSet Z E) : IsStable A = ∃ Y : Set Z, ∀ e, A e = Y := rfl

/-- Equivalence characterization of `SoftSet.IsStable`. -/
@[grind =] theorem isStable_iff {A : SoftSet Z E} :
    IsStable A ↔ ∃ Y : Set Z, ∀ e, A e = Y := Iff.rfl

/-- Every constant soft set is stable. -/
@[simp] theorem isStable_const (Y : Set Z) : IsStable (const Y : SoftSet Z E) := ⟨Y, fun _ ↦ rfl⟩

theorem isStable_iff_exists_const {A : SoftSet Z E} : IsStable A ↔ ∃ Y : Set Z, A = const Y := by
  simp only [isStable_iff, ext_iff_apply, const_apply]
end PointAndConst

section PointSetEquiv

variable {Z : Type u} {E : Type v}

/-- View a soft set `A : SoftSet Z E` as the set `{p : SoftPoint Z E | p ∈ A}` of its soft
points. -/
@[expose] def toPointSet (A : SoftSet Z E) : Set (SoftPoint Z E) := {p | p ∈ A}

/-- View a subset `S : Set (SoftPoint Z E)` as a soft set `e ↦ {z | ⟨z, e⟩ ∈ S}`. -/
@[expose] def ofPointSet (S : Set (SoftPoint Z E)) : SoftSet Z E := ⟨fun e ↦ {z | ⟨z, e⟩ ∈ S}⟩

/-- Definitional unfolding of `SoftSet.toPointSet`. -/
theorem toPointSet_def (A : SoftSet Z E) : A.toPointSet = {p | p ∈ A} := rfl

/-- Definitional unfolding of `SoftSet.ofPointSet`. -/
theorem ofPointSet_def (S : Set (SoftPoint Z E)) :
    ofPointSet S = ⟨fun e ↦ {z | ⟨z, e⟩ ∈ S}⟩ := rfl

@[simp, grind =] theorem mem_toPointSet_iff {p : SoftPoint Z E} {A : SoftSet Z E} :
    p ∈ A.toPointSet ↔ p ∈ A := Iff.rfl

@[simp, grind =] theorem ofPointSet_apply (S : Set (SoftPoint Z E)) (e : E) :
    ofPointSet S e = {z | ⟨z, e⟩ ∈ S} := rfl

@[simp, grind =] theorem mem_ofPointSet_iff {p : SoftPoint Z E} {S : Set (SoftPoint Z E)} :
    p ∈ ofPointSet S ↔ p ∈ S := by cases p; rfl

@[simp] theorem ofPointSet_toPointSet (A : SoftSet Z E) : ofPointSet A.toPointSet = A :=
  ext_iff_apply.mpr fun _ ↦ rfl

@[simp] theorem toPointSet_ofPointSet (S : Set (SoftPoint Z E)) :
    (ofPointSet S).toPointSet = S := by ext _; simp

/-- `SoftSet.toPointSet` is injective. -/
theorem toPointSet_injective :
    Function.Injective (toPointSet : SoftSet Z E → Set (SoftPoint Z E)) :=
  fun _ _ h ↦ by simpa using congrArg ofPointSet h

theorem toPointSet_le_iff {A B : SoftSet Z E} : A.toPointSet ⊆ B.toPointSet ↔ A ≤ B :=
  ⟨fun h ↦ le_iff_mem.mpr fun _ hp ↦ h hp, fun h _ hp ↦ le_iff_mem.mp h _ hp⟩

/-- Order isomorphism between `SoftSet Z E` and `Set (SoftPoint Z E)`. -/
@[expose] def orderIsoSet : SoftSet Z E ≃o Set (SoftPoint Z E) where
  toFun := toPointSet
  invFun := ofPointSet
  left_inv := ofPointSet_toPointSet
  right_inv := toPointSet_ofPointSet
  map_rel_iff' := toPointSet_le_iff

@[simp, grind =] theorem orderIsoSet_apply (A : SoftSet Z E) :
    orderIsoSet A = A.toPointSet := rfl

@[simp, grind =] theorem orderIsoSet_symm_apply (S : Set (SoftPoint Z E)) :
    (orderIsoSet : SoftSet Z E ≃o Set (SoftPoint Z E)).symm S = ofPointSet S := rfl

@[simp] theorem toPointSet_bot : (⊥ : SoftSet Z E).toPointSet = ∅ := by ext _; simp

@[simp] theorem toPointSet_top : (⊤ : SoftSet Z E).toPointSet = Set.univ := by ext _; simp

@[simp] theorem toPointSet_inf (A B : SoftSet Z E) :
    (A ⊓ B).toPointSet = A.toPointSet ∩ B.toPointSet := by ext _; simp

@[simp] theorem toPointSet_sup (A B : SoftSet Z E) :
    (A ⊔ B).toPointSet = A.toPointSet ∪ B.toPointSet := by ext _; simp

@[simp] theorem toPointSet_compl (A : SoftSet Z E) : Aᶜ.toPointSet = A.toPointSetᶜ := by
  ext _; simp

@[simp] theorem toPointSet_sSup (S : Set (SoftSet Z E)) :
    (sSup S).toPointSet = ⋃ A ∈ S, A.toPointSet := by ext _; simp

@[simp] theorem toPointSet_sInf (S : Set (SoftSet Z E)) :
    (sInf S).toPointSet = ⋂ A ∈ S, A.toPointSet := by ext _; simp

@[simp] theorem toPointSet_singlePoint (z : Z) (e : E) :
    (singlePoint z e).toPointSet = {⟨z, e⟩} := by
  ext _; simp

@[simp] theorem ofPointSet_univ : ofPointSet (Set.univ : Set (SoftPoint Z E)) = ⊤ :=
  ext_iff_apply.mpr fun _ ↦ by ext _; simp

@[simp] theorem ofPointSet_inter (S T : Set (SoftPoint Z E)) :
    ofPointSet (S ∩ T) = ofPointSet S ⊓ ofPointSet T :=
  ext_iff_apply.mpr fun _ ↦ by ext _; simp

@[simp] theorem ofPointSet_compl (S : Set (SoftPoint Z E)) :
    ofPointSet Sᶜ = (ofPointSet S)ᶜ := ext_iff_apply.mpr fun _ ↦ by ext _; simp

/-- `ofPointSet` converts `⋃₀ 𝒮` to `sSup (ofPointSet '' 𝒮)`. -/
theorem ofPointSet_sUnion (𝒮 : Set (Set (SoftPoint Z E))) :
    ofPointSet (⋃₀ 𝒮) = sSup (ofPointSet '' 𝒮) := by apply toPointSet_injective; ext _; simp

theorem toPointSet_eq_univ_iff {A : SoftSet Z E} : A.toPointSet = Set.univ ↔ A = ⊤ := by
  rw [← toPointSet_top, toPointSet_injective.eq_iff]

end PointSetEquiv

/-- Predicate family on soft sets over `(Z, E)` (`SoftSet Z E → Prop`). -/
@[expose] def Pred (Z : Type u) (E : Type v) : Type (max u v) :=
  SoftSet Z E → Prop

@[ext] theorem Pred.ext {Z : Type u} {E : Type v} {p q : Pred Z E}
    (h : ∀ U, p U ↔ q U) : p = q :=
  funext fun U ↦ propext (h U)

end SoftSet

/-! ### Soft topologies -/

/-- A **soft topology** on `(Z, E)` is a collection `IsOpen` of soft sets containing `⊥` and `⊤`
and closed under binary intersections (`⊓`) and arbitrary unions (`sSup`). -/
@[ext]
structure SoftTopology (Z : Type u) (E : Type v) where
  /-- Predicate picking out the soft open sets. -/
  IsOpen : SoftSet.Pred Z E
  /-- The null soft set `⊥` is soft open. -/
  isOpen_bot : IsOpen ⊥
  /-- The absolute soft set `⊤` is soft open. -/
  isOpen_top : IsOpen ⊤
  /-- Soft open sets are closed under finite meets. -/
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (U ⊓ V)
  /-- Soft open sets are closed under arbitrary suprema. -/
  isOpen_sSup : ∀ {S : Set (SoftSet Z E)}, (∀ U ∈ S, IsOpen U) → IsOpen (sSup S)

/-- Compatibility alias unifying `SoftTopologicalSpace` with the canonical `SoftTopology`
carrier. -/
abbrev SoftTopologicalSpace (X : Type u) (E : Type v) := SoftTopology X E

namespace SoftTopology

section BasicOpen

variable {Z : Type u} {E : Type v}

theorem ext_iff_isOpen {τ₁ τ₂ : SoftTopology Z E} :
    τ₁ = τ₂ ↔ ∀ U, τ₁.IsOpen U ↔ τ₂.IsOpen U :=
  ⟨fun h _ ↦ h ▸ Iff.rfl, fun h ↦ SoftTopology.ext (funext fun U ↦ propext (h U))⟩

/-- Soft open sets are closed under binary joins. -/
theorem isOpen_sup (τ : SoftTopology Z E) {U V : SoftSet Z E}
    (hU : τ.IsOpen U) (hV : τ.IsOpen V) : τ.IsOpen (U ⊔ V) := by
  rw [← sSup_pair]; exact τ.isOpen_sSup (by rintro W (rfl | rfl) <;> assumption)

/-- Soft open sets are closed under arbitrary indexed suprema. -/
theorem isOpen_iSup (τ : SoftTopology Z E) {ι : Sort*} {f : ι → SoftSet Z E}
    (hf : ∀ i, τ.IsOpen (f i)) : τ.IsOpen (⨆ i, f i) :=
  τ.isOpen_sSup (Set.forall_mem_range.mpr hf)

end BasicOpen

section Lattice

variable {Z : Type u} {E : Type v}

/-- Complete lattice structure on `SoftTopology Z E`, ordered by inclusion of open soft sets
(`τ₁ ≤ τ₂ ↔ ∀ U, τ₁.IsOpen U → τ₂.IsOpen U`). -/
instance instCompleteLattice : CompleteLattice (SoftTopology Z E) where
  le τ₁ τ₂ := ∀ U, τ₁.IsOpen U → τ₂.IsOpen U
  le_refl _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ U hU := h₂₃ U (h₁₂ U hU)
  le_antisymm _ _ h₁₂ h₂₁ := ext_iff_isOpen.mpr fun U ↦ ⟨h₁₂ U, h₂₁ U⟩
  top :=
    { IsOpen := fun _ ↦ True, isOpen_bot := trivial, isOpen_top := trivial
      isOpen_inter := fun _ _ ↦ trivial, isOpen_sSup := fun _ ↦ trivial }
  le_top _ _ _ := trivial
  bot :=
    { IsOpen := fun U ↦ U = ⊥ ∨ U = ⊤, isOpen_bot := Or.inl rfl, isOpen_top := Or.inr rfl
      isOpen_inter := by rintro U V (rfl | rfl) (rfl | rfl) <;> simp
      isOpen_sSup := fun {S} hS ↦ (em ((⊤ : SoftSet Z E) ∈ S)).elim
        (fun htop ↦ Or.inr (top_le_iff.mp (le_sSup htop)))
        (fun hnot ↦ Or.inl (sSup_eq_bot.mpr fun U hU ↦
          (hS U hU).resolve_right fun h ↦ hnot (h ▸ hU))) }
  bot_le τ U := by rintro (rfl | rfl); exacts [τ.isOpen_bot, τ.isOpen_top]
  inf τ₁ τ₂ :=
    { IsOpen := fun U ↦ τ₁.IsOpen U ∧ τ₂.IsOpen U
      isOpen_bot := ⟨τ₁.isOpen_bot, τ₂.isOpen_bot⟩
      isOpen_top := ⟨τ₁.isOpen_top, τ₂.isOpen_top⟩
      isOpen_inter := fun hU hV ↦ ⟨τ₁.isOpen_inter hU.1 hV.1, τ₂.isOpen_inter hU.2 hV.2⟩
      isOpen_sSup := fun hS ↦
        ⟨τ₁.isOpen_sSup fun U hU ↦ (hS U hU).1, τ₂.isOpen_sSup fun U hU ↦ (hS U hU).2⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ U hU := ⟨h₁ U hU, h₂ U hU⟩
  sInf S :=
    { IsOpen := fun U ↦ ∀ τ ∈ S, τ.IsOpen U
      isOpen_bot := fun τ _ ↦ τ.isOpen_bot, isOpen_top := fun τ _ ↦ τ.isOpen_top
      isOpen_inter := fun hU hV τ hτ ↦ τ.isOpen_inter (hU τ hτ) (hV τ hτ)
      isOpen_sSup := fun hT τ hτ ↦ τ.isOpen_sSup fun U hU ↦ hT U hU τ hτ }
  isGLB_sInf _ := ⟨fun _ hτ _ hU ↦ hU _ hτ, fun _ hσ _ hU τ hτ ↦ hσ hτ _ hU⟩
  sup τ₁ τ₂ :=
    { IsOpen := fun U ↦ ∀ τ : SoftTopology Z E,
        (∀ V, τ₁.IsOpen V → τ.IsOpen V) → (∀ V, τ₂.IsOpen V → τ.IsOpen V) → τ.IsOpen U
      isOpen_bot := fun τ _ _ ↦ τ.isOpen_bot, isOpen_top := fun τ _ _ ↦ τ.isOpen_top
      isOpen_inter := fun hU hV τ h₁ h₂ ↦ τ.isOpen_inter (hU τ h₁ h₂) (hV τ h₁ h₂)
      isOpen_sSup := fun hT τ h₁ h₂ ↦ τ.isOpen_sSup fun U hU ↦ hT U hU τ h₁ h₂ }
  le_sup_left _ _ _ hU _ h₁ _ := h₁ _ hU
  le_sup_right _ _ _ hV _ _ h₂ := h₂ _ hV
  sup_le _ _ τ h₁ h₂ U hU := hU τ h₁ h₂
  sSup S :=
    { IsOpen := fun U ↦ ∀ τ : SoftTopology Z E,
        (∀ σ ∈ S, ∀ V, σ.IsOpen V → τ.IsOpen V) → τ.IsOpen U
      isOpen_bot := fun τ _ ↦ τ.isOpen_bot, isOpen_top := fun τ _ ↦ τ.isOpen_top
      isOpen_inter := fun hU hV τ h ↦ τ.isOpen_inter (hU τ h) (hV τ h)
      isOpen_sSup := fun hT τ h ↦ τ.isOpen_sSup fun U hU ↦ hT U hU τ h }
  isLUB_sSup _ := ⟨fun _ hσ _ hU _ h ↦ h _ hσ _ hU, fun _ h _ hU ↦ hU _ fun _ hσ ↦ h hσ⟩

/-- Soft topology inclusion `τ₁ ⊆ τ₂` coincides with the lattice order `τ₁ ≤ τ₂`. -/
instance instHasSubset : HasSubset (SoftTopology Z E) := ⟨(· ≤ ·)⟩

/-- `SoftTopology Z E` is inhabited by the indiscrete soft topology `⊥`. -/
instance instInhabited : Inhabited (SoftTopology Z E) := ⟨⊥⟩

protected theorem le_iff {τ₁ τ₂ : SoftTopology Z E} :
    τ₁ ≤ τ₂ ↔ ∀ U, τ₁.IsOpen U → τ₂.IsOpen U := Iff.rfl

/-- Monotonicity of openness along coarsening/refinement `τ₁ ≤ τ₂`. -/
theorem IsOpen.mono {τ₁ τ₂ : SoftTopology Z E} {U : SoftSet Z E}
    (hU : τ₁.IsOpen U) (h : τ₁ ≤ τ₂) : τ₂.IsOpen U := SoftTopology.le_iff.mp h U hU

@[simp] theorem bot_isOpen_iff {U : SoftSet Z E} :
    (⊥ : SoftTopology Z E).IsOpen U ↔ U = ⊥ ∨ U = ⊤ := Iff.rfl

@[simp] theorem top_isOpen (U : SoftSet Z E) : (⊤ : SoftTopology Z E).IsOpen U := trivial

@[simp] theorem sInf_isOpen_iff {S : Set (SoftTopology Z E)} {U : SoftSet Z E} :
    (sInf S).IsOpen U ↔ ∀ τ ∈ S, τ.IsOpen U := Iff.rfl

@[simp] theorem inf_isOpen_iff {τ₁ τ₂ : SoftTopology Z E} {U : SoftSet Z E} :
    (τ₁ ⊓ τ₂).IsOpen U ↔ τ₁.IsOpen U ∧ τ₂.IsOpen U := Iff.rfl

@[simp] theorem iInf_isOpen_iff {ι : Sort*} {f : ι → SoftTopology Z E} {U : SoftSet Z E} :
    (⨅ i, f i).IsOpen U ↔ ∀ i, (f i).IsOpen U := by
  simp [iInf]

/-- `SoftTopology Z E` is nontrivial whenever `SoftPoint Z E` is nontrivial. -/
@[expose] instance instNontrivial (Z : Type u) (E : Type v) [Nontrivial (SoftPoint Z E)] :
    Nontrivial (SoftTopology Z E) := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (SoftPoint Z E)
  refine ⟨⊥, ⊤, fun h ↦ ?_⟩
  have hopen : (⊥ : SoftTopology Z E).IsOpen (SoftSet.singlePoint p.point p.param) := by
    rw [h]; exact top_isOpen _
  rcases bot_isOpen_iff.mp hopen with hbot | htop
  · exact SoftSet.singlePoint_ne_bot p.point p.param hbot
  · have hq : q ∈ SoftSet.singlePoint p.point p.param := by rw [htop]; trivial
    exact hpq (SoftSet.mem_singlePoint_iff.mp hq).symm

/-- The **indiscrete soft topology** (`⊥`), whose open soft sets are precisely `⊥` and `⊤`. -/
@[expose] def indiscrete : SoftTopology Z E := ⊥

/-- Definitional unfolding of `SoftTopology.indiscrete`. -/
theorem indiscrete_def : (indiscrete : SoftTopology Z E) = ⊥ := rfl

@[simp] theorem indiscrete_eq_bot : (indiscrete : SoftTopology Z E) = ⊥ := rfl

/-- The **discrete soft topology** (`⊤`), in which every soft set is open. -/
@[expose] def discrete : SoftTopology Z E := ⊤

/-- Definitional unfolding of `SoftTopology.discrete`. -/
theorem discrete_def : (discrete : SoftTopology Z E) = ⊤ := rfl

@[simp] theorem discrete_eq_top : (discrete : SoftTopology Z E) = ⊤ := rfl

/-- The smallest soft topology containing a given collection `C : Set (SoftSet Z E)` of soft
sets. -/
@[expose] def generateFrom (C : Set (SoftSet Z E)) : SoftTopology Z E :=
  sInf {τ | ∀ U ∈ C, τ.IsOpen U}

/-- Definitional unfolding of `SoftTopology.generateFrom`. -/
theorem generateFrom_def (C : Set (SoftSet Z E)) :
    generateFrom C = sInf {τ | ∀ U ∈ C, τ.IsOpen U} :=
  rfl

/-- Every member of `C` is open in `generateFrom C`. -/
theorem isOpen_generateFrom_of_mem {C : Set (SoftSet Z E)} {U : SoftSet Z E} (hU : U ∈ C) :
    (generateFrom C).IsOpen U := sInf_isOpen_iff.mpr fun _ hτ ↦ hτ U hU

theorem generateFrom_le_iff {C : Set (SoftSet Z E)} {τ : SoftTopology Z E} :
    generateFrom C ≤ τ ↔ ∀ U ∈ C, τ.IsOpen U :=
  ⟨fun h _ hU ↦ (isOpen_generateFrom_of_mem hU).mono h, fun h ↦ sInf_le h⟩

@[mono, gcongr] theorem generateFrom_mono {C₁ C₂ : Set (SoftSet Z E)} (h : C₁ ⊆ C₂) :
    generateFrom C₁ ≤ generateFrom C₂ :=
  generateFrom_le_iff.mpr fun _ hU ↦ isOpen_generateFrom_of_mem (h hU)

@[simp] theorem generateFrom_isOpen (τ : SoftTopology Z E) :
    generateFrom {U | τ.IsOpen U} = τ :=
  le_antisymm (generateFrom_le_iff.mpr fun _ h ↦ h)
    (SoftTopology.le_iff.mpr fun _ hU ↦ isOpen_generateFrom_of_mem hU)

/-- Existence and uniqueness of the smallest soft topology containing a collection `C`. -/
theorem existsUnique_smallest (C : Set (SoftSet Z E)) :
    ∃! τ : SoftTopology Z E,
      (∀ U ∈ C, τ.IsOpen U) ∧ ∀ σ : SoftTopology Z E, (∀ U ∈ C, σ.IsOpen U) → τ ≤ σ :=
  ⟨generateFrom C,
    ⟨fun _ hU ↦ isOpen_generateFrom_of_mem hU, fun _ hσ ↦ generateFrom_le_iff.mpr hσ⟩,
    fun _ ⟨hC, hmin⟩ ↦ le_antisymm
      (hmin _ fun _ hU ↦ isOpen_generateFrom_of_mem hU) (generateFrom_le_iff.mpr hC)⟩

/-- The supremum `sSup S` of a family of soft topologies equals the soft topology generated by
the union of their open soft sets. -/
theorem sSup_eq_generateFrom (S : Set (SoftTopology Z E)) :
    sSup S = generateFrom (⋃ τ ∈ S, {U | τ.IsOpen U}) := by
  refine le_antisymm ?_ ?_
  · exact sSup_le fun _ hτ ↦ SoftTopology.le_iff.mpr fun _ hU ↦
      isOpen_generateFrom_of_mem (Set.mem_biUnion hτ hU)
  · refine generateFrom_le_iff.mpr fun _ hU ↦ ?_
    simp only [Set.mem_iUnion, exists_prop] at hU
    rcases hU with ⟨τ, hτ, hUτ⟩; exact hUτ.mono (le_sSup hτ)

/-- The join `τ₁ ⊔ τ₂` is generated by the pairwise intersections `{U ⊓ V | U ∈ τ₁, V ∈ τ₂}`. -/
theorem join_eq_generateFrom_inter (τ₁ τ₂ : SoftTopology Z E) :
    τ₁ ⊔ τ₂ = generateFrom {U ⊓ V | (U) (V) (_ : τ₁.IsOpen U) (_ : τ₂.IsOpen V)} := by
  refine le_antisymm ?_ ?_
  · refine sup_le
      (SoftTopology.le_iff.mpr fun U hU ↦
        isOpen_generateFrom_of_mem ⟨U, ⊤, hU, τ₂.isOpen_top, inf_top_eq U⟩)
      (SoftTopology.le_iff.mpr fun V hV ↦
        isOpen_generateFrom_of_mem ⟨⊤, V, τ₁.isOpen_top, hV, top_inf_eq V⟩)
  · refine generateFrom_le_iff.mpr ?_
    rintro _ ⟨U, V, hU, hV, rfl⟩
    exact (τ₁ ⊔ τ₂).isOpen_inter (hU.mono le_sup_left) (hV.mono le_sup_right)

end Lattice

section TopologicalSpaceIso

variable {Z : Type u} {E : Type v}

/-- View a soft topology `τ : SoftTopology Z E` as an ordinary `TopologicalSpace` on
`SoftPoint Z E`. -/
@[expose, instance_reducible]
def toTopologicalSpace (τ : SoftTopology Z E) : TopologicalSpace (SoftPoint Z E) where
  IsOpen S := τ.IsOpen (SoftSet.ofPointSet S)
  isOpen_univ := by simp [τ.isOpen_top]
  isOpen_inter _ _ hS hT := by simpa using τ.isOpen_inter hS hT
  isOpen_sUnion 𝒮 h𝒮 := by
    rw [SoftSet.ofPointSet_sUnion]; exact τ.isOpen_sSup (Set.forall_mem_image.mpr h𝒮)

/-- View an ordinary `TopologicalSpace` on `SoftPoint Z E` as a `SoftTopology Z E`. -/
@[expose]
def ofTopologicalSpace (t : TopologicalSpace (SoftPoint Z E)) : SoftTopology Z E where
  IsOpen U := IsOpen[t] U.toPointSet
  isOpen_bot := by simp [@isOpen_empty _ t]
  isOpen_top := by simp [@isOpen_univ _ t]
  isOpen_inter hU hV := by simpa using @IsOpen.inter _ t _ _ hU hV
  isOpen_sSup hS := by
    rw [SoftSet.toPointSet_sSup, ← Set.sUnion_image]
    exact @isOpen_sUnion _ t _ (by rintro _ ⟨U, hU, rfl⟩; exact hS U hU)

theorem isOpen_toTopologicalSpace_iff (τ : SoftTopology Z E) {S : Set (SoftPoint Z E)} :
    IsOpen[τ.toTopologicalSpace] S ↔ τ.IsOpen (SoftSet.ofPointSet S) := Iff.rfl

theorem isOpen_toTopologicalSpace_toPointSet_iff (τ : SoftTopology Z E) {U : SoftSet Z E} :
    IsOpen[τ.toTopologicalSpace] U.toPointSet ↔ τ.IsOpen U := by
  rw [isOpen_toTopologicalSpace_iff, SoftSet.ofPointSet_toPointSet]

@[simp, grind =] theorem isOpen_ofTopologicalSpace_iff (t : TopologicalSpace (SoftPoint Z E))
    {U : SoftSet Z E} : (ofTopologicalSpace t).IsOpen U ↔ IsOpen[t] U.toPointSet := Iff.rfl

@[simp] theorem ofTopologicalSpace_toTopologicalSpace (τ : SoftTopology Z E) :
    ofTopologicalSpace τ.toTopologicalSpace = τ :=
  ext_iff_isOpen.mpr fun _ ↦
    (isOpen_ofTopologicalSpace_iff _).trans (isOpen_toTopologicalSpace_toPointSet_iff _)

@[simp] theorem toTopologicalSpace_ofTopologicalSpace (t : TopologicalSpace (SoftPoint Z E)) :
    (ofTopologicalSpace t).toTopologicalSpace = t := by
  ext S; rw [isOpen_toTopologicalSpace_iff, isOpen_ofTopologicalSpace_iff,
    SoftSet.toPointSet_ofPointSet]

/-- Order isomorphism between `SoftTopology Z E` and `(TopologicalSpace (SoftPoint Z E))ᵒᵈ`
(reversing inclusion order on open sets). -/
@[expose] def orderIsoTopologicalSpaceDual :
    SoftTopology Z E ≃o (TopologicalSpace (SoftPoint Z E))ᵒᵈ where
  toFun τ := OrderDual.toDual τ.toTopologicalSpace
  invFun t := ofTopologicalSpace (OrderDual.ofDual t)
  left_inv := ofTopologicalSpace_toTopologicalSpace
  right_inv := toTopologicalSpace_ofTopologicalSpace
  map_rel_iff' {τ₁ τ₂} := by
    change τ₂.toTopologicalSpace ≤ τ₁.toTopologicalSpace ↔ τ₁ ≤ τ₂
    rw [SoftTopology.le_iff]
    refine ⟨fun h U hU ↦ ?_, fun h S hS ↦ h _ hS⟩
    exact (isOpen_toTopologicalSpace_toPointSet_iff τ₂).mp
      (h U.toPointSet ((isOpen_toTopologicalSpace_toPointSet_iff τ₁).mpr hU))

@[simp, grind =] theorem orderIsoTopologicalSpaceDual_apply (τ : SoftTopology Z E) :
    orderIsoTopologicalSpaceDual τ = OrderDual.toDual τ.toTopologicalSpace := rfl

@[simp, grind =] theorem orderIsoTopologicalSpaceDual_symm_apply
    (t : (TopologicalSpace (SoftPoint Z E))ᵒᵈ) :
    (orderIsoTopologicalSpaceDual :
      SoftTopology Z E ≃o (TopologicalSpace (SoftPoint Z E))ᵒᵈ).symm t =
        ofTopologicalSpace (OrderDual.ofDual t) := rfl

@[simp] theorem toTopologicalSpace_bot : (⊥ : SoftTopology Z E).toTopologicalSpace = ⊤ :=
  congrArg OrderDual.ofDual (orderIsoTopologicalSpaceDual (Z := Z) (E := E)).map_bot

@[simp] theorem toTopologicalSpace_top : (⊤ : SoftTopology Z E).toTopologicalSpace = ⊥ :=
  congrArg OrderDual.ofDual (orderIsoTopologicalSpaceDual (Z := Z) (E := E)).map_top

/-- `toTopologicalSpace` sends `generateFrom C` to
`TopologicalSpace.generateFrom (SoftSet.toPointSet '' C)`. -/
theorem toTopologicalSpace_generateFrom (C : Set (SoftSet Z E)) :
    (generateFrom C).toTopologicalSpace =
      TopologicalSpace.generateFrom (SoftSet.toPointSet '' C) := by
  refine le_antisymm ?_ ?_
  · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro _ ⟨U, hU, rfl⟩
    exact (isOpen_toTopologicalSpace_toPointSet_iff _).mpr (isOpen_generateFrom_of_mem hU)
  · have hle : generateFrom C ≤
        ofTopologicalSpace (TopologicalSpace.generateFrom (SoftSet.toPointSet '' C)) := by
      refine generateFrom_le_iff.mpr fun U hU ↦ ?_
      rw [isOpen_ofTopologicalSpace_iff]
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, hU, rfl⟩
    exact orderIsoTopologicalSpaceDual.monotone hle

end TopologicalSpaceIso

section ClosedInteriorClosure

variable {Z : Type u} {E : Type v}

/-- A soft set `F` is **soft closed** in `τ` if its complement `Fᶜ` is `τ`-open. -/
@[expose] def IsClosed (τ : SoftTopology Z E) (F : SoftSet Z E) : Prop := τ.IsOpen Fᶜ

/-- Definitional unfolding of `SoftTopology.IsClosed`. -/
theorem isClosed_def (τ : SoftTopology Z E) (F : SoftSet Z E) :
    τ.IsClosed F = τ.IsOpen Fᶜ := rfl

@[simp, grind =] theorem isClosed_compl_iff (τ : SoftTopology Z E) {U : SoftSet Z E} :
    τ.IsClosed Uᶜ ↔ τ.IsOpen U := by simp [IsClosed]

theorem isOpen_compl_iff (τ : SoftTopology Z E) {F : SoftSet Z E} :
    τ.IsOpen Fᶜ ↔ τ.IsClosed F := Iff.rfl

@[simp] theorem isClosed_bot (τ : SoftTopology Z E) : τ.IsClosed ⊥ := by
  simpa [IsClosed] using τ.isOpen_top

@[simp] theorem isClosed_top (τ : SoftTopology Z E) : τ.IsClosed ⊤ := by
  simpa [IsClosed] using τ.isOpen_bot

/-- Soft closed sets are closed under finite joins. -/
theorem isClosed_sup (τ : SoftTopology Z E) {F₁ F₂ : SoftSet Z E}
    (h₁ : τ.IsClosed F₁) (h₂ : τ.IsClosed F₂) : τ.IsClosed (F₁ ⊔ F₂) := by
  simpa [IsClosed, compl_sup] using τ.isOpen_inter h₁ h₂

/-- Soft closed sets are closed under arbitrary infima. -/
theorem isClosed_sInf (τ : SoftTopology Z E) {S : Set (SoftSet Z E)}
    (hS : ∀ F ∈ S, τ.IsClosed F) : τ.IsClosed (sInf S) := by
  rw [IsClosed, compl_sInf']; exact τ.isOpen_sSup (Set.forall_mem_image.mpr hS)

theorem isClosed_toTopologicalSpace_iff (τ : SoftTopology Z E) {S : Set (SoftPoint Z E)} :
    IsClosed[τ.toTopologicalSpace] S ↔ τ.IsClosed (SoftSet.ofPointSet S) := by
  rw [← @_root_.isOpen_compl_iff _ _ τ.toTopologicalSpace, isOpen_toTopologicalSpace_iff,
    SoftSet.ofPointSet_compl, SoftTopology.isOpen_compl_iff]

@[simp] theorem isClosed_ofTopologicalSpace_iff (t : TopologicalSpace (SoftPoint Z E))
    {F : SoftSet Z E} : (ofTopologicalSpace t).IsClosed F ↔ IsClosed[t] F.toPointSet := by
  rw [← @_root_.isOpen_compl_iff _ _ t, SoftTopology.isClosed_def, isOpen_ofTopologicalSpace_iff,
    SoftSet.toPointSet_compl]

/-- The **soft interior** `τ.interior A` of `A : SoftSet Z E`, defined as the supremum of all
`τ`-open soft sets contained in `A`. -/
@[expose] def interior (τ : SoftTopology Z E) (A : SoftSet Z E) : SoftSet Z E :=
  sSup {U | τ.IsOpen U ∧ U ≤ A}

/-- The **soft closure** `τ.closure A` of `A : SoftSet Z E`, defined as the infimum of all
`τ`-closed soft sets containing `A`. -/
@[expose] def closure (τ : SoftTopology Z E) (A : SoftSet Z E) : SoftSet Z E :=
  sInf {F | τ.IsClosed F ∧ A ≤ F}

/-- Definitional unfolding of `SoftTopology.interior`. -/
theorem interior_def (τ : SoftTopology Z E) (A : SoftSet Z E) :
    τ.interior A = sSup {U | τ.IsOpen U ∧ U ≤ A} := rfl

/-- Definitional unfolding of `SoftTopology.closure`. -/
theorem closure_def (τ : SoftTopology Z E) (A : SoftSet Z E) :
    τ.closure A = sInf {F | τ.IsClosed F ∧ A ≤ F} := rfl

/-- The soft interior of `A` is contained in `A`. -/
theorem interior_le (τ : SoftTopology Z E) (A : SoftSet Z E) : τ.interior A ≤ A :=
  sSup_le fun _ h ↦ h.2

/-- Every soft set `A` is contained in its soft closure. -/
theorem le_closure (τ : SoftTopology Z E) (A : SoftSet Z E) : A ≤ τ.closure A :=
  le_sInf fun _ h ↦ h.2

@[simp] theorem isOpen_interior (τ : SoftTopology Z E) (A : SoftSet Z E) :
    τ.IsOpen (τ.interior A) := τ.isOpen_sSup fun _ h ↦ h.1

@[simp] theorem isClosed_closure (τ : SoftTopology Z E) (A : SoftSet Z E) :
    τ.IsClosed (τ.closure A) := τ.isClosed_sInf fun _ h ↦ h.1

/-- Maximality of soft interior: any `τ`-open soft set `U ≤ A` satisfies `U ≤ τ.interior A`. -/
theorem interior_maximal {τ : SoftTopology Z E} {U A : SoftSet Z E}
    (hUA : U ≤ A) (hU : τ.IsOpen U) : U ≤ τ.interior A := le_sSup ⟨hU, hUA⟩

/-- Minimality of soft closure: any `τ`-closed soft set `F ≥ A` satisfies `τ.closure A ≤ F`. -/
theorem closure_minimal {τ : SoftTopology Z E} {A F : SoftSet Z E}
    (hAF : A ≤ F) (hF : τ.IsClosed F) : τ.closure A ≤ F := sInf_le ⟨hF, hAF⟩

theorem interior_eq_iff_isOpen {τ : SoftTopology Z E} {U : SoftSet Z E} :
    τ.interior U = U ↔ τ.IsOpen U :=
  ⟨fun h ↦ h ▸ τ.isOpen_interior U,
    fun h ↦ le_antisymm (τ.interior_le U) (interior_maximal le_rfl h)⟩

theorem closure_eq_iff_isClosed {τ : SoftTopology Z E} {F : SoftSet Z E} :
    τ.closure F = F ↔ τ.IsClosed F :=
  ⟨fun h ↦ h ▸ τ.isClosed_closure F,
    fun h ↦ le_antisymm (closure_minimal le_rfl h) (τ.le_closure F)⟩

@[mono, gcongr] theorem interior_mono {τ : SoftTopology Z E} {A B : SoftSet Z E} (h : A ≤ B) :
    τ.interior A ≤ τ.interior B :=
  interior_maximal ((τ.interior_le A).trans h) (τ.isOpen_interior A)

@[mono, gcongr] theorem closure_mono {τ : SoftTopology Z E} {A B : SoftSet Z E} (h : A ≤ B) :
    τ.closure A ≤ τ.closure B :=
  closure_minimal (h.trans (τ.le_closure B)) (τ.isClosed_closure B)

@[simp] theorem interior_bot (τ : SoftTopology Z E) : τ.interior ⊥ = ⊥ :=
  interior_eq_iff_isOpen.mpr τ.isOpen_bot

@[simp] theorem interior_top (τ : SoftTopology Z E) : τ.interior ⊤ = ⊤ :=
  interior_eq_iff_isOpen.mpr τ.isOpen_top

@[simp] theorem closure_bot (τ : SoftTopology Z E) : τ.closure ⊥ = ⊥ :=
  closure_eq_iff_isClosed.mpr τ.isClosed_bot

@[simp] theorem closure_top (τ : SoftTopology Z E) : τ.closure ⊤ = ⊤ :=
  closure_eq_iff_isClosed.mpr τ.isClosed_top

/-- Duality between soft interior and soft closure under complementation:
`τ.interior Aᶜ = (τ.closure A)ᶜ`. -/
theorem interior_compl (τ : SoftTopology Z E) (A : SoftSet Z E) :
    τ.interior Aᶜ = (τ.closure A)ᶜ := by
  refine le_antisymm ?_ ?_
  · rw [le_compl_iff_le_compl]
    exact closure_minimal (le_compl_iff_le_compl.mp (τ.interior_le Aᶜ))
      ((τ.isClosed_compl_iff).mpr (τ.isOpen_interior Aᶜ))
  · exact interior_maximal (compl_le_compl (τ.le_closure A)) (τ.isClosed_closure A)

/-- Duality between soft closure and soft interior under complementation:
`τ.closure Aᶜ = (τ.interior A)ᶜ`. -/
theorem closure_compl (τ : SoftTopology Z E) (A : SoftSet Z E) :
    τ.closure Aᶜ = (τ.interior A)ᶜ := by
  simpa using (congrArg Compl.compl (τ.interior_compl Aᶜ)).symm

@[simp] theorem toPointSet_interior (τ : SoftTopology Z E) (A : SoftSet Z E) :
    (τ.interior A).toPointSet = @_root_.interior _ τ.toTopologicalSpace A.toPointSet := by
  let := τ.toTopologicalSpace
  refine le_antisymm ?_ ?_
  · exact @_root_.interior_maximal _ τ.toTopologicalSpace _ _
      (SoftSet.toPointSet_le_iff.mpr (τ.interior_le A))
      ((isOpen_toTopologicalSpace_toPointSet_iff τ).mpr (τ.isOpen_interior A))
  · have hsub : SoftSet.ofPointSet (_root_.interior A.toPointSet) ≤ A :=
      SoftSet.toPointSet_le_iff.mp (by simpa using _root_.interior_subset (s := A.toPointSet))
    have hopen : τ.IsOpen (SoftSet.ofPointSet (_root_.interior A.toPointSet)) :=
      (isOpen_toTopologicalSpace_iff τ).mp
        (@_root_.isOpen_interior _ τ.toTopologicalSpace A.toPointSet)
    simpa using SoftSet.toPointSet_le_iff.mpr (interior_maximal hsub hopen)

@[simp] theorem toPointSet_closure (τ : SoftTopology Z E) (A : SoftSet Z E) :
    (τ.closure A).toPointSet = closure[τ.toTopologicalSpace] A.toPointSet := by
  let := τ.toTopologicalSpace
  refine le_antisymm ?_ ?_
  · have hsub : A ≤ SoftSet.ofPointSet (closure[τ.toTopologicalSpace] A.toPointSet) :=
      SoftSet.toPointSet_le_iff.mp (by simpa using _root_.subset_closure (s := A.toPointSet))
    have hclosed : τ.IsClosed (SoftSet.ofPointSet (closure[τ.toTopologicalSpace] A.toPointSet)) :=
      (isClosed_toTopologicalSpace_iff τ).mp
        (@_root_.isClosed_closure _ τ.toTopologicalSpace A.toPointSet)
    simpa using SoftSet.toPointSet_le_iff.mpr (closure_minimal hsub hclosed)
  · exact @_root_.closure_minimal _ τ.toTopologicalSpace _ _
      (SoftSet.toPointSet_le_iff.mpr (τ.le_closure A))
      ((isClosed_toTopologicalSpace_iff τ).mpr (by
        rw [SoftSet.ofPointSet_toPointSet]; exact τ.isClosed_closure A))

end ClosedInteriorClosure

section DensityAndBase

variable {Z : Type u} {E : Type v}

/-- A soft set `D` is **soft dense** in `τ` if its soft closure equals `⊤`. -/
@[expose] def IsDense (τ : SoftTopology Z E) (D : SoftSet Z E) : Prop := τ.closure D = ⊤

/-- Definitional unfolding of `SoftTopology.IsDense`. -/
theorem isDense_def (τ : SoftTopology Z E) (D : SoftSet Z E) :
    τ.IsDense D = (τ.closure D = ⊤) := rfl

theorem isDense_iff_closure_eq_top (τ : SoftTopology Z E) {D : SoftSet Z E} :
    τ.IsDense D ↔ τ.closure D = ⊤ := Iff.rfl

/-- A soft set `D` is soft dense in `τ` if and only if it meets every non-null `τ`-open soft
set. -/
theorem isDense_iff_inter_nonempty (τ : SoftTopology Z E) {D : SoftSet Z E} :
    τ.IsDense D ↔ ∀ U, τ.IsOpen U → U ≠ ⊥ → U ⊓ D ≠ ⊥ := by
  refine ⟨fun h U hU hne hbot ↦ ?_, fun h ↦ ?_⟩
  · have hdisj : Disjoint D U := (SoftSet.disjoint_iff_inf_eq_bot.mpr hbot).symm
    have hle : D ≤ Uᶜ := disjoint_compl_right_iff.mp (by simpa only [compl_compl] using hdisj)
    have hcl : τ.closure D ≤ Uᶜ := closure_minimal hle ((τ.isClosed_compl_iff).mpr hU)
    rw [h, top_le_iff] at hcl; exact hne (compl_eq_top.mp hcl)
  · by_contra hne
    have hc_ne : (τ.closure D)ᶜ ≠ ⊥ := fun hc ↦ hne (compl_eq_bot.mp hc)
    have hbot : (τ.closure D)ᶜ ⊓ D = ⊥ := by
      rw [← SoftSet.disjoint_iff_inf_eq_bot, disjoint_compl_left_iff]; exact τ.le_closure D
    exact h (τ.closure D)ᶜ (τ.isClosed_closure D) hc_ne hbot

/-- A soft set `D` is soft dense in `τ` if and only if `D.toPointSet` is dense in
`τ.toTopologicalSpace`. -/
theorem isDense_iff_dense_toPointSet (τ : SoftTopology Z E) {D : SoftSet Z E} :
    τ.IsDense D ↔ @Dense (SoftPoint Z E) τ.toTopologicalSpace D.toPointSet := by
  let := τ.toTopologicalSpace
  rw [isDense_iff_closure_eq_top, dense_iff_closure_eq, ← toPointSet_closure,
    SoftSet.toPointSet_eq_univ_iff]

@[simp] theorem isDense_top (τ : SoftTopology Z E) : τ.IsDense ⊤ := τ.closure_top

/-- A family `B : Set (SoftSet Z E)` is a **soft base** for `τ` if every member of `B` is `τ`-open
and every `τ`-open soft set is a supremum of a subcollection of `B`. -/
@[expose] def IsBase (τ : SoftTopology Z E) (B : Set (SoftSet Z E)) : Prop :=
  (∀ U ∈ B, τ.IsOpen U) ∧ ∀ U, τ.IsOpen U → ∃ S ⊆ B, U = sSup S

/-- Definitional unfolding of `SoftTopology.IsBase`. -/
theorem isBase_def (τ : SoftTopology Z E) (B : Set (SoftSet Z E)) :
    τ.IsBase B = ((∀ U ∈ B, τ.IsOpen U) ∧ ∀ U, τ.IsOpen U → ∃ S ⊆ B, U = sSup S) := rfl

theorem isBase_iff (τ : SoftTopology Z E) {B : Set (SoftSet Z E)} :
    τ.IsBase B ↔ (∀ U ∈ B, τ.IsOpen U) ∧ ∀ U, τ.IsOpen U → ∃ S ⊆ B, U = sSup S := Iff.rfl

/-- Pointwise neighborhood characterization of a soft base. -/
theorem isBase_iff_mem (τ : SoftTopology Z E) {B : Set (SoftSet Z E)} :
    τ.IsBase B ↔
      (∀ U ∈ B, τ.IsOpen U) ∧ ∀ U, τ.IsOpen U → ∀ p ∈ U, ∃ V ∈ B, p ∈ V ∧ V ≤ U := by
  refine ⟨fun ⟨hopen, hcov⟩ ↦ ⟨hopen, fun U hU p hp ↦ ?_⟩,
    fun ⟨hopen, hpt⟩ ↦ ⟨hopen, fun U hU ↦ ?_⟩⟩
  · rcases hcov U hU with ⟨S, hSB, rfl⟩
    rcases SoftSet.mem_sSup.mp hp with ⟨V, hVS, hpV⟩
    exact ⟨V, hSB hVS, hpV, le_sSup hVS⟩
  · refine ⟨{V | V ∈ B ∧ V ≤ U}, fun _ hV ↦ hV.1, SoftSet.ext_iff_mem.mpr fun p ↦ ?_⟩
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · rcases hpt U hU p hp with ⟨V, hVB, hpV, hVU⟩
      exact SoftSet.mem_sSup.mpr ⟨V, ⟨hVB, hVU⟩, hpV⟩
    · rcases SoftSet.mem_sSup.mp hp with ⟨V, ⟨_, hVU⟩, hpV⟩
      exact SoftSet.le_iff_mem.mp hVU p hpV

/-- A family `B` is a soft base for `τ` if and only if `SoftSet.toPointSet '' B` is a topological
basis for `τ.toTopologicalSpace`. -/
theorem isBase_iff_isTopologicalBasis (τ : SoftTopology Z E) {B : Set (SoftSet Z E)} :
    τ.IsBase B ↔
      @TopologicalSpace.IsTopologicalBasis (SoftPoint Z E) τ.toTopologicalSpace
        (SoftSet.toPointSet '' B) := by
  let := τ.toTopologicalSpace; constructor
  · intro hB; refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hUB, rfl⟩; exact (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr (hB.1 U hUB)
    · intro p S hp hS; rw [isOpen_toTopologicalSpace_iff] at hS
      rcases ((isBase_iff_mem τ).mp hB).2 _ hS p (SoftSet.mem_ofPointSet_iff.mpr hp) with
        ⟨V, hVB, hpV, hVS⟩
      exact ⟨V.toPointSet, ⟨V, hVB, rfl⟩, hpV, by simpa using SoftSet.toPointSet_le_iff.mpr hVS⟩
  · intro hb; rw [isBase_iff_mem]; refine ⟨fun U hUB ↦ ?_, fun U hU p hp ↦ ?_⟩
    · exact (isOpen_toTopologicalSpace_toPointSet_iff τ).mp (hb.isOpen ⟨U, hUB, rfl⟩)
    · have hUopen : IsOpen[τ.toTopologicalSpace] U.toPointSet :=
        (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hU
      rcases hb.isOpen_iff.mp hUopen p hp with ⟨_, ⟨V, hVB, rfl⟩, hpV, hVU⟩
      exact ⟨V, hVB, hpV, SoftSet.toPointSet_le_iff.mp hVU⟩

/-- Characterization of a soft base `B` for `τ` in terms of `generateFrom B`, covering `⊤`, and
pairwise intersections. -/
theorem isBase_iff_generateFrom (τ : SoftTopology Z E) {B : Set (SoftSet Z E)} :
    τ.IsBase B ↔
      (∀ U ∈ B, ∀ V ∈ B, ∀ p ∈ U ⊓ V, ∃ W ∈ B, p ∈ W ∧ W ≤ U ⊓ V) ∧
        sSup B = ⊤ ∧ τ = generateFrom B := by
  rw [isBase_iff_isTopologicalBasis]; let := τ.toTopologicalSpace; constructor
  · intro hb; refine ⟨fun U hUB V hVB p hp ↦ ?_, ?_, ?_⟩
    · rcases hb.exists_subset_inter U.toPointSet ⟨U, hUB, rfl⟩ V.toPointSet ⟨V, hVB, rfl⟩ p
        (by simpa using hp) with ⟨_, ⟨W, hWB, rfl⟩, hpW, hW⟩
      exact ⟨W, hWB, hpW, SoftSet.toPointSet_le_iff.mp (by simpa using hW)⟩
    · rw [← SoftSet.toPointSet_eq_univ_iff, SoftSet.toPointSet_sSup, ← Set.sUnion_image]
      exact hb.sUnion_eq
    · apply orderIsoTopologicalSpaceDual.injective; apply OrderDual.ofDual_inj.mp
      change τ.toTopologicalSpace = (generateFrom B).toTopologicalSpace
      rw [toTopologicalSpace_generateFrom]; exact hb.eq_generateFrom
  · rintro ⟨hinter, hcov, rfl⟩; refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨U, hUB, rfl⟩ _ ⟨V, hVB, rfl⟩ p hp
      rcases hinter U hUB V hVB p (by simpa using hp) with ⟨W, hWB, hpW, hW⟩
      exact ⟨W.toPointSet, ⟨W, hWB, rfl⟩, hpW, by simpa using SoftSet.toPointSet_le_iff.mpr hW⟩
    · rw [Set.sUnion_image, ← SoftSet.toPointSet_sSup, hcov, SoftSet.toPointSet_top]
    · exact toTopologicalSpace_generateFrom B

end DensityAndBase

section SimpleExtensionAndSlice

variable {Z : Type u} {E : Type v}

/-- The **simple extension** (s-extension) `τ[Y]` of a soft topology `τ` by a soft set `Y`,
defined as the soft topology generated by `τ` together with `Y`. -/
@[expose]
def simpleExtension (τ : SoftTopology Z E) (Y : SoftSet Z E) : SoftTopology Z E :=
  generateFrom (insert Y {U | τ.IsOpen U})

/-- Definitional unfolding of `SoftTopology.simpleExtension`. -/
theorem simpleExtension_def (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    τ.simpleExtension Y = generateFrom (insert Y {U | τ.IsOpen U}) := rfl

/-- Every `τ`-open soft set is open in `τ.simpleExtension Y`. -/
theorem le_simpleExtension (τ : SoftTopology Z E) (Y : SoftSet Z E) : τ ≤ τ.simpleExtension Y :=
  SoftTopology.le_iff.mpr fun _ hU ↦ isOpen_generateFrom_of_mem (Set.mem_insert_of_mem Y hU)

@[simp] theorem isOpen_simpleExtension_self (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    (τ.simpleExtension Y).IsOpen Y := isOpen_generateFrom_of_mem (Set.mem_insert Y _)

/-- Universal property of `SoftTopology.simpleExtension`. -/
theorem simpleExtension_le_iff (τ : SoftTopology Z E) (Y : SoftSet Z E)
    {σ : SoftTopology Z E} : τ.simpleExtension Y ≤ σ ↔ τ ≤ σ ∧ σ.IsOpen Y := by
  rw [simpleExtension_def, generateFrom_le_iff]
  exact ⟨fun h ↦ ⟨fun U hU ↦ h U (Set.mem_insert_of_mem _ hU), h Y (Set.mem_insert _ _)⟩,
    fun ⟨hτσ, hY⟩ U hU ↦ by rcases hU with rfl | hU; exacts [hY, hτσ U hU]⟩

private def simpleExtensionWitness (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    SoftTopology Z E where
  IsOpen W := ∃ U V, τ.IsOpen U ∧ τ.IsOpen V ∧ W = U ⊔ (V ⊓ Y)
  isOpen_bot := ⟨⊥, ⊥, τ.isOpen_bot, τ.isOpen_bot, by simp⟩
  isOpen_top := ⟨⊤, ⊥, τ.isOpen_top, τ.isOpen_bot, by simp⟩
  isOpen_inter := by
    rintro _ _ ⟨U₁, V₁, hU₁, hV₁, rfl⟩ ⟨U₂, V₂, hU₂, hV₂, rfl⟩
    refine ⟨U₁ ⊓ U₂, (U₁ ⊓ V₂) ⊔ (V₁ ⊓ U₂) ⊔ (V₁ ⊓ V₂), τ.isOpen_inter hU₁ hU₂,
      τ.isOpen_sup (τ.isOpen_sup (τ.isOpen_inter hU₁ hV₂) (τ.isOpen_inter hV₁ hU₂))
        (τ.isOpen_inter hV₁ hV₂), SoftSet.ext_iff_apply.mpr fun e ↦ ?_⟩
    ext z; simp only [SoftSet.inf_apply, SoftSet.sup_apply, Set.mem_inter_iff, Set.mem_union]; tauto
  isOpen_sSup := by
    rintro S hS; choose U V hUV using fun W : S ↦ hS W.val W.property
    refine ⟨⨆ W : S, U W, ⨆ W : S, V W,
      τ.isOpen_iSup fun W ↦ (hUV W).1, τ.isOpen_iSup fun W ↦ (hUV W).2.1, ?_⟩
    calc
      sSup S = ⨆ W : S, W.val := sSup_eq_iSup' S
      _ = ⨆ W : S, (U W ⊔ (V W ⊓ Y)) := iSup_congr fun W ↦ (hUV W).2.2
      _ = (⨆ W : S, U W) ⊔ ⨆ W : S, (V W ⊓ Y) := iSup_sup_eq
      _ = (⨆ W : S, U W) ⊔ ((⨆ W : S, V W) ⊓ Y) := by rw [iSup_inf_eq]

/-- Characterization of the open sets of a simple extension `τ.simpleExtension Y`: a soft set `W`
is open in `τ.simpleExtension Y` if and only if `W = U ⊔ (V ⊓ Y)` for some `τ`-open `U, V`. -/
theorem isOpen_simpleExtension_iff (τ : SoftTopology Z E) (Y W : SoftSet Z E) :
    (τ.simpleExtension Y).IsOpen W ↔
      ∃ U V, τ.IsOpen U ∧ τ.IsOpen V ∧ W = U ⊔ (V ⊓ Y) := by
  have heq : τ.simpleExtension Y = simpleExtensionWitness τ Y := by
    refine le_antisymm ?_ ?_
    · rw [simpleExtension_le_iff]
      exact ⟨SoftTopology.le_iff.mpr fun U hU ↦ ⟨U, ⊥, hU, τ.isOpen_bot, by simp⟩,
        ⟨⊥, ⊤, τ.isOpen_bot, τ.isOpen_top, by simp⟩⟩
    · refine SoftTopology.le_iff.mpr ?_; rintro _ ⟨U, V, hU, hV, rfl⟩
      exact (τ.simpleExtension Y).isOpen_sup (hU.mono (τ.le_simpleExtension Y))
        ((τ.simpleExtension Y).isOpen_inter (hV.mono (τ.le_simpleExtension Y))
          (τ.isOpen_simpleExtension_self Y))
  rw [heq]; exact Iff.rfl

/-- If `Y` is not `τ`-open, then `τ.simpleExtension Y` is strictly finer than `τ`. -/
theorem simpleExtension_lt_of_not_isOpen {τ : SoftTopology Z E} {Y : SoftSet Z E}
    (hY : ¬ τ.IsOpen Y) : τ < τ.simpleExtension Y :=
  lt_of_le_of_ne (τ.le_simpleExtension Y) fun h ↦ hY (h ▸ τ.isOpen_simpleExtension_self Y)

/-- The crisp topology on `SoftPoint Z E` associated with `τ.simpleExtension Y` is generated by
the `τ.toTopologicalSpace`-open sets together with `Y.toPointSet`. -/
theorem toTopologicalSpace_simpleExtension (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    (τ.simpleExtension Y).toTopologicalSpace =
      TopologicalSpace.generateFrom
        (insert Y.toPointSet {S | IsOpen[τ.toTopologicalSpace] S}) := by
  rw [simpleExtension_def, toTopologicalSpace_generateFrom, Set.image_insert_eq]
  congr 2; ext S
  refine ⟨?_, fun hS ↦ ⟨SoftSet.ofPointSet S, ?_, SoftSet.toPointSet_ofPointSet S⟩⟩
  · rintro ⟨U, hU, rfl⟩; exact (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hU
  · exact (isOpen_toTopologicalSpace_iff τ).mp hS

/-- The parameter-slice crisp topology on `Z` induced by `τ : SoftTopology Z E` at `e : E`,
whose open sets are `{U e | τ.IsOpen U}`. -/
@[expose, instance_reducible]
def sliceTopology (τ : SoftTopology Z E) (e : E) : TopologicalSpace Z where
  IsOpen S := ∃ U, τ.IsOpen U ∧ U e = S
  isOpen_univ := ⟨⊤, τ.isOpen_top, rfl⟩
  isOpen_inter := by
    rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩; exact ⟨U ⊓ V, τ.isOpen_inter hU hV, rfl⟩
  isOpen_sUnion := by
    intro 𝒮 h𝒮
    refine ⟨sSup {U : SoftSet Z E | τ.IsOpen U ∧ U e ∈ 𝒮}, τ.isOpen_sSup fun _ h ↦ h.1, ?_⟩
    ext z
    simp only [SoftSet.sSup_apply, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Set.mem_sUnion]
    refine ⟨fun ⟨U, ⟨_, hUe⟩, hz⟩ ↦ ⟨U e, hUe, hz⟩, fun ⟨S, hS, hz⟩ ↦ ?_⟩
    rcases h𝒮 S hS with ⟨U, hU, rfl⟩; exact ⟨U, ⟨hU, hS⟩, hz⟩

/-- Characterization of open sets in the slice topology `τ.sliceTopology e`. -/
theorem isOpen_sliceTopology_iff (τ : SoftTopology Z E) (e : E) {S : Set Z} :
    IsOpen[τ.sliceTopology e] S ↔ ∃ U, τ.IsOpen U ∧ U e = S := Iff.rfl

/-- `τ.sliceTopology e` is the topology on `Z` induced by `z ↦ ⟨z, e⟩` from
`τ.toTopologicalSpace`. -/
theorem sliceTopology_eq_induced (τ : SoftTopology Z E) (e : E) :
    τ.sliceTopology e =
      τ.toTopologicalSpace.induced (fun z : Z ↦ (⟨z, e⟩ : SoftPoint Z E)) := by
  ext S; rw [isOpen_sliceTopology_iff, @_root_.isOpen_induced_iff _ _ τ.toTopologicalSpace]
  refine ⟨fun ⟨U, hU, hUe⟩ ↦ ⟨U.toPointSet, (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hU,
    ?_⟩, fun ⟨W, hW, hWe⟩ ↦ ⟨SoftSet.ofPointSet W, (isOpen_toTopologicalSpace_iff τ).mp hW, ?_⟩⟩
  · ext z; rw [Set.mem_preimage, SoftSet.mem_toPointSet_iff, SoftSet.mem_softPoint_iff, hUe]
  · ext z; rw [← hWe]; simp

/-- View a `SoftTopology Z E` as a `SoftTopologicalSpace Z E` (which is definitionally identical
to `SoftTopology Z E`). -/
@[expose]
def toSoftTopologicalSpace (τ : SoftTopology Z E) : SoftTopologicalSpace Z E := τ

/-- View a `SoftTopologicalSpace Z E` as a `SoftTopology Z E` (definitionally identical). -/
@[expose]
def ofSoftTopologicalSpace (τ : SoftTopologicalSpace Z E) : SoftTopology Z E := τ

/-- Canonical equivalence between `SoftTopology Z E` and `SoftTopologicalSpace Z E` (now the
identity equivalence after unifying both carriers). -/
@[expose]
def equivSoftTopologicalSpace : SoftTopology Z E ≃ SoftTopologicalSpace Z E := Equiv.refl _

theorem toSoftTopologicalSpace_subset_iff {τ₁ τ₂ : SoftTopology Z E} :
    τ₁.toSoftTopologicalSpace ⊆ τ₂.toSoftTopologicalSpace ↔ τ₁ ≤ τ₂ := Iff.rfl

end SimpleExtensionAndSlice

end SoftTopology
