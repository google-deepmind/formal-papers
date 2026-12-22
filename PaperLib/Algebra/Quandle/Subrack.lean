module

public import PaperLib.Algebra.Quandle.Basic

/-!
# Subshelves, Subracks, Subquandles, and Finite Closure

Complete lattices of subshelves, subracks, and subquandles, closure operators and Galois insertions,
pullbacks and images along shelf homomorphisms, fixed-point subracks, automatic upgrade of finite
subshelves of racks to subracks, and the infinite shift-rack counterexample on `ℤ`.

## Main declarations
- `Subshelf`, `Subshelf.instCompleteLattice`, `Subshelf.closure`, `Subshelf.gi`, `Subshelf.comap`,
  `Subshelf.map`, `ShelfHom.srange`: subshelves, complete lattice structure, closures, preimages,
  images, and homomorphism ranges.
- `Subrack`, `Subquandle`, `Subrack.instCompleteLattice`, `Subrack.closure`, `Subrack.gi`,
  `Subrack.comap`, `Subrack.map`, `ShelfHom.rackRange`, `Rack.fixedPointsSubrack`: subracks and
  subquandles, complete lattice structure, closures, preimages, images, and fixed-point subracks.
- `Subshelf.toSubrackOfFinite`, `Rack.IntShift`, `Rack.IntShift.natSubshelf`,
  `Rack.IntShift.not_invAct_mem_natSubshelf`: upgrade of finite subshelves of racks to subracks and
  the infinite integer shift-rack counterexample witnessing necessity of finiteness.

## References

* Ekaterina Bondarenko, Jose Ceniceros, Mohamed Elhamdadi, Brooke Jones, *Generalized Quandle
  Polynomials and Their Applications to Stuquandles, Stuck Links, and RNA Folding*,
  arXiv:2408.07695 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quandles


/-- A subshelf of a shelf `S` is a subset `carrier ⊆ S` closed under the shelf action `◃`. -/
structure Subshelf (S : Type*) [Shelf S] where
  /-- Underlying subset of `S`. -/
  carrier : Set S
  /-- Closure of `carrier` under the shelf action `◃`. -/
  act_mem' : ∀ {x y : S}, x ∈ carrier → y ∈ carrier → x ◃ y ∈ carrier

namespace Subshelf
variable {S S₁ S₂ : Type*} [Shelf S] [Shelf S₁] [Shelf S₂]

/-- `SetLike` coercion identifying a `Subshelf S` with its underlying `Set S`. -/
instance instSetLike : SetLike (Subshelf S) S where
  coe U := U.carrier; coe_injective U V h := by cases U; cases V; congr

/-- Partial order on `Subshelf S` by set inclusion. -/
instance instPartialOrder : PartialOrder (Subshelf S) := .ofSetLike (Subshelf S)

/-- Membership in `U.carrier` coincides with `x ∈ U` for a subshelf. -/
@[simp, grind =] theorem mem_carrier {U : Subshelf S} {x : S} : x ∈ U.carrier ↔ x ∈ U := Iff.rfl

/-- Membership in a subshelf constructed from `(s, h)`. -/
@[simp, grind =] theorem mem_mk {s : Set S} {h} {x : S} :
    x ∈ (⟨s, h⟩ : Subshelf S) ↔ x ∈ s := Iff.rfl

/-- Two subshelves are equal iff they have the same elements. -/
@[ext] theorem ext {U V : Subshelf S} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h

/-- Closure of a subshelf under `◃`. -/
theorem act_mem (U : Subshelf S) {x y : S} (hx : x ∈ U) (hy : y ∈ U) : x ◃ y ∈ U :=
  U.act_mem' hx hy

/-- Canonical shelf structure on the subtype of a subshelf `U : Subshelf S`. -/
instance instShelf (U : Subshelf S) : Shelf U where
  act x y := ⟨x.val ◃ y.val, U.act_mem x.property y.property⟩; self_distrib :=
      Subtype.ext Shelf.self_distrib

/-- Coercion of `x ◃ y` in a subshelf `U` to `S`. -/
@[simp, grind =] theorem coe_act (U : Subshelf S) (x y : U) :
    ((x ◃ y : U) : S) = (x : S) ◃ (y : S) := rfl

/-- Canonical inclusion shelf homomorphism `U →◃ S` of a subshelf. -/
def subtype (U : Subshelf S) : U →◃ S := ⟨Subtype.val, rfl⟩

/-- Evaluation of the subshelf inclusion `U.subtype`. -/
@[simp, grind =] theorem subtype_apply (U : Subshelf S) (x : U) : U.subtype x = x.val := rfl

/-- Top subshelf `⊤ = Set.univ`. -/
instance instTop : Top (Subshelf S) where top := ⟨Set.univ, fun _ _ ↦ trivial⟩

/-- Bottom subshelf `⊥ = ∅`. -/
instance instBot : Bot (Subshelf S) where bot := ⟨∅, fun hx _ ↦ False.elim hx⟩

/-- `Subshelf S` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Subshelf S) := ⟨⊥⟩

/-- Binary intersection `U ⊓ V` of subshelves. -/
instance instMin : Min (Subshelf S) where
  min U V := ⟨(U : Set S) ∩ V, fun hx hy ↦ ⟨U.act_mem hx.1 hy.1, V.act_mem hx.2 hy.2⟩⟩

/-- Arbitrary intersection `sInf` of a set of subshelves. -/
instance instInfSet : InfSet (Subshelf S) where
  sInf 𝒜 := ⟨⋂ U ∈ 𝒜, (U : Set S), fun hx hy ↦
    Set.mem_iInter₂.2 fun U hU ↦ U.act_mem (Set.mem_iInter₂.1 hx U hU) (Set.mem_iInter₂.1 hy U hU)⟩

/-- Every element of `S` belongs to the top subshelf `⊤`. -/
@[simp] theorem mem_top (x : S) : x ∈ (⊤ : Subshelf S) := trivial

/-- Underlying set of `⊤ : Subshelf S` is `Set.univ`. -/
@[simp] theorem coe_top : ((⊤ : Subshelf S) : Set S) = Set.univ := rfl

/-- No element of `S` belongs to the bottom subshelf `⊥`. -/
@[simp] theorem notMem_bot (x : S) : x ∉ (⊥ : Subshelf S) := id

/-- Underlying set of `⊥ : Subshelf S` is `∅`. -/
@[simp] theorem coe_bot : ((⊥ : Subshelf S) : Set S) = ∅ := rfl

/-- Membership in the binary intersection `U ⊓ V` of subshelves. -/
@[simp, grind =] theorem mem_inf {U V : Subshelf S} {x : S} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

/-- Underlying set of `U ⊓ V` is the set intersection. -/
@[simp] theorem coe_inf (U V : Subshelf S) : ((U ⊓ V : Subshelf S) : Set S) = (U : Set S) ∩ V := rfl

/-- Membership in the arbitrary intersection `sInf 𝒜` of subshelves. -/
@[simp, grind =] theorem mem_sInf {𝒜 : Set (Subshelf S)} {x : S} :
    x ∈ sInf 𝒜 ↔ ∀ U ∈ 𝒜, x ∈ U := Set.mem_iInter₂

/-- Underlying set of `sInf 𝒜` is the indexed intersection over `𝒜`. -/
@[simp] theorem coe_sInf (𝒜 : Set (Subshelf S)) :
    ((sInf 𝒜 : Subshelf S) : Set S) = ⋂ U ∈ 𝒜, (U : Set S) := rfl

/-- Membership in the indexed intersection `⨅ i, U i` of subshelves. -/
@[simp, grind =] theorem mem_iInf {ι : Sort*} {U : ι → Subshelf S} {x : S} :
    x ∈ ⨅ i, U i ↔ ∀ i, x ∈ U i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

/-- Complete lattice structure on `Subshelf S` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (Subshelf S) :=
  { completeLatticeOfInf (Subshelf S) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), bot := ⊥, bot_le := fun _ _ hx ↦ False.elim hx,
    top := ⊤, le_top := fun _ _ _ ↦ trivial, inf := (· ⊓ ·), sInf := InfSet.sInf,
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Smallest subshelf of `S` containing `A : Set S`. -/
def closure (A : Set S) : Subshelf S := sInf {U : Subshelf S | A ⊆ U}

/-- Definitional unfolding of `Subshelf.closure`. -/
theorem closure_def (A : Set S) : closure A = sInf {U : Subshelf S | A ⊆ U} := rfl

/-- Membership in `Subshelf.closure` via quantification over subshelves containing `A`. -/
theorem mem_closure_iff {A : Set S} {x : S} :
    x ∈ closure A ↔ ∀ U : Subshelf S, A ⊆ U → x ∈ U := mem_sInf

/-- Every subset `A` is contained in its subshelf closure `Subshelf.closure A`. -/
@[simp] theorem subset_closure {A : Set S} : A ⊆ (closure A : Set S) :=
  fun _ hx ↦ mem_closure_iff.2 fun _ hU ↦ hU hx

/-- Universal property `Subshelf.closure A ≤ U ↔ A ⊆ U`. -/
@[simp, grind =] theorem closure_le {A : Set S} {U : Subshelf S} :
    closure A ≤ U ↔ A ⊆ U := ⟨Set.Subset.trans subset_closure, fun h ↦ sInf_le h⟩

/-- Monotonicity of `Subshelf.closure`. -/
@[gcongr] theorem closure_mono {A B : Set S} (h : A ⊆ B) : closure A ≤ closure B :=
  closure_le.2 (h.trans subset_closure)

variable (S) in
/-- Galois insertion between `Subshelf.closure` and coercion `Subshelf S → Set S`. -/
def gi : GaloisInsertion (@closure S _) SetLike.coe :=
  ⟨fun A _ ↦ closure A, fun _ _ ↦ closure_le, fun _ ↦ subset_closure, fun _ _ ↦ rfl⟩

/-- Closure of a subshelf's underlying set is the subshelf itself. -/
@[simp] theorem closure_eq (U : Subshelf S) : closure (U : Set S) = U := (gi S).l_u_eq U

/-- Subshelf closure of `∅` is `⊥`. -/
@[simp] theorem closure_empty : closure (∅ : Set S) = ⊥ := (gi S).gc.l_bot

/-- Subshelf closure of `Set.univ` is `⊤`. -/
@[simp] theorem closure_univ : closure (Set.univ : Set S) = ⊤ := eq_top_iff.2 subset_closure

/-- Preimage of a subshelf along a shelf homomorphism `f : S₁ →◃ S₂`. -/
def comap (f : S₁ →◃ S₂) (V : Subshelf S₂) : Subshelf S₁ :=
  ⟨f ⁻¹' V, fun hx hy ↦ by rw [Set.mem_preimage, f.map_act]; exact V.act_mem hx hy⟩

/-- Membership in the preimage subshelf `V.comap f`. -/
@[simp, grind =] theorem mem_comap {f : S₁ →◃ S₂} {V : Subshelf S₂} {x : S₁} :
    x ∈ V.comap f ↔ f x ∈ V := Iff.rfl

/-- Image of a subshelf along a shelf homomorphism `f : S₁ →◃ S₂`. -/
def map (f : S₁ →◃ S₂) (U : Subshelf S₁) : Subshelf S₂ :=
  ⟨f '' U, by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x ◃ y, U.act_mem hx hy, f.map_act⟩⟩

/-- Membership in the image subshelf `U.map f`. -/
@[simp, grind =] theorem mem_map {f : S₁ →◃ S₂} {U : Subshelf S₁} {y : S₂} :
    y ∈ U.map f ↔ ∃ x ∈ U, f x = y := Iff.rfl
end Subshelf

namespace ShelfHom
/-- Range of a shelf homomorphism `f : S₁ →◃ S₂` as a `Subshelf S₂`. -/
def srange {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (f : S₁ →◃ S₂) : Subshelf S₂ :=
  (⊤ : Subshelf S₁).map f

/-- Membership in the subshelf range `f.srange`. -/
@[simp, grind =] theorem mem_srange {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    {f : S₁ →◃ S₂} {y : S₂} : y ∈ f.srange ↔ ∃ x : S₁, f x = y := by simp [srange]

/-- Underlying set of `f.srange` is `Set.range f`. -/
@[simp] theorem coe_srange {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (f : S₁ →◃ S₂) :
    (f.srange : Set S₂) = Set.range f := by ext y; simp
end ShelfHom

/-- A subrack of a rack `R` is a subshelf of `R` closed under the inverse left action `◃⁻¹`. -/
structure Subrack (R : Type*) [Rack R] extends Subshelf R where
  /-- Closure of `carrier` under the inverse rack action `◃⁻¹`. -/
  invAct_mem' : ∀ {x y : R}, x ∈ carrier → y ∈ carrier → x ◃⁻¹ y ∈ carrier

/-- Underlying `Subshelf` of a `Subrack`. -/
add_decl_doc Subrack.toSubshelf
/-- A subquandle of a quandle `Q` is a subrack of `Q` (idempotence holds on subtypes). -/
abbrev Subquandle (Q : Type*) [Quandle Q] := Subrack Q

namespace Subrack
variable {R R₁ R₂ : Type*} [Rack R] [Rack R₁] [Rack R₂]

/-- `SetLike` coercion identifying a `Subrack R` with its underlying `Set R`. -/
instance instSetLike : SetLike (Subrack R) R where
  coe U := U.carrier
  coe_injective U V h := by cases U; cases V; congr; exact SetLike.coe_injective h

/-- Partial order on `Subrack R` by set inclusion. -/
instance instPartialOrder : PartialOrder (Subrack R) := .ofSetLike (Subrack R)

/-- Membership in `U.toSubshelf` coincides with `x ∈ U`. -/
@[simp, grind =] theorem mem_toSubshelf {U : Subrack R} {x : R} :
    x ∈ U.toSubshelf ↔ x ∈ U := Iff.rfl

/-- Membership in `U.carrier` coincides with `x ∈ U`. -/
@[grind =] theorem mem_carrier {U : Subrack R} {x : R} : x ∈ U.carrier ↔ x ∈ U := Iff.rfl

/-- Two subracks are equal iff they contain the same elements. -/
@[ext] theorem ext {U V : Subrack R} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h

/-- Closure of a subrack under `◃`. -/
theorem act_mem (U : Subrack R) {x y : R} (hx : x ∈ U) (hy : y ∈ U) : x ◃ y ∈ U := U.act_mem' hx hy

/-- Closure of a subrack under `◃⁻¹`. -/
theorem invAct_mem (U : Subrack R) {x y : R} (hx : x ∈ U) (hy : y ∈ U) : x ◃⁻¹ y ∈ U :=
  U.invAct_mem' hx hy

/-- Canonical rack structure on the subtype of a subrack `U : Subrack R`. -/
instance instRack (U : Subrack R) : Rack U where
  act x y := ⟨x.val ◃ y.val, U.act_mem x.property y.property⟩; self_distrib :=
      Subtype.ext Rack.self_distrib
  invAct x y := ⟨x.val ◃⁻¹ y.val, U.invAct_mem x.property y.property⟩
  left_inv x y := Subtype.ext (Rack.left_inv x.val y.val)
  right_inv x y := Subtype.ext (Rack.right_inv x.val y.val)

/-- Canonical quandle structure on the subtype of a subquandle `U : Subquandle Q`. -/
instance instQuandle {Q : Type*} [Quandle Q] (U : Subrack Q) : Quandle U :=
  { fix := Subtype.ext Quandle.fix }

/-- Coercion of `x ◃ y` in a subrack `U` to `R`. -/
@[simp, grind =] theorem coe_act (U : Subrack R) (x y : U) :
    ((x ◃ y : U) : R) = (x : R) ◃ (y : R) := rfl

/-- Coercion of `x ◃⁻¹ y` in a subrack `U` to `R`. -/
@[simp, grind =] theorem coe_invAct (U : Subrack R) (x y : U) :
    ((x ◃⁻¹ y : U) : R) = (x : R) ◃⁻¹ (y : R) := rfl

/-- Canonical inclusion shelf homomorphism `U →◃ R` of a subrack. -/
def subtype (U : Subrack R) : U →◃ R := ⟨Subtype.val, rfl⟩

/-- Evaluation of the subrack inclusion `U.subtype`. -/
@[simp, grind =] theorem subtype_apply (U : Subrack R) (x : U) : U.subtype x = x.val := rfl

/-- Top subrack `⊤ = Set.univ`. -/
instance instTop : Top (Subrack R) where top := ⟨⊤, fun _ _ ↦ trivial⟩

/-- Bottom subrack `⊥ = ∅`. -/
instance instBot : Bot (Subrack R) where bot := ⟨⊥, fun hx _ ↦ False.elim hx⟩

/-- `Subrack R` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Subrack R) := ⟨⊥⟩

/-- Binary intersection `U ⊓ V` of subracks. -/
instance instMin : Min (Subrack R) where
  min U V := ⟨U.toSubshelf ⊓ V.toSubshelf,
    fun hx hy ↦ ⟨U.invAct_mem hx.1 hy.1, V.invAct_mem hx.2 hy.2⟩⟩

/-- Arbitrary intersection `sInf` of a set of subracks. -/
instance instInfSet : InfSet (Subrack R) where
  sInf 𝒜 :=
    { carrier := ⋂ U ∈ 𝒜, (U : Set R)
      act_mem' := fun hx hy ↦ Set.mem_iInter₂.2 fun U hU ↦
        U.act_mem (Set.mem_iInter₂.1 hx U hU) (Set.mem_iInter₂.1 hy U hU)
      invAct_mem' := fun hx hy ↦ Set.mem_iInter₂.2 fun U hU ↦
        U.invAct_mem (Set.mem_iInter₂.1 hx U hU) (Set.mem_iInter₂.1 hy U hU) }

/-- Every element of `R` belongs to the top subrack `⊤`. -/
@[simp] theorem mem_top (x : R) : x ∈ (⊤ : Subrack R) := trivial

/-- Underlying set of `⊤ : Subrack R` is `Set.univ`. -/
@[simp] theorem coe_top : ((⊤ : Subrack R) : Set R) = Set.univ := rfl

/-- No element of `R` belongs to the bottom subrack `⊥`. -/
@[simp] theorem notMem_bot (x : R) : x ∉ (⊥ : Subrack R) := id

/-- Underlying set of `⊥ : Subrack R` is `∅`. -/
@[simp] theorem coe_bot : ((⊥ : Subrack R) : Set R) = ∅ := rfl

/-- Membership in the binary intersection `U ⊓ V` of subracks. -/
@[simp, grind =] theorem mem_inf {U V : Subrack R} {x : R} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

/-- Underlying set of `U ⊓ V` is the set intersection. -/
@[simp] theorem coe_inf (U V : Subrack R) : ((U ⊓ V : Subrack R) : Set R) = (U : Set R) ∩ V := rfl

/-- Membership in the arbitrary intersection `sInf 𝒜` of subracks. -/
@[simp, grind =] theorem mem_sInf {𝒜 : Set (Subrack R)} {x : R} :
    x ∈ sInf 𝒜 ↔ ∀ U ∈ 𝒜, x ∈ U := Set.mem_iInter₂

/-- Underlying set of `sInf 𝒜` is the indexed intersection over `𝒜`. -/
@[simp] theorem coe_sInf (𝒜 : Set (Subrack R)) :
    ((sInf 𝒜 : Subrack R) : Set R) = ⋂ U ∈ 𝒜, (U : Set R) := rfl

/-- Membership in the indexed intersection `⨅ i, U i` of subracks. -/
@[simp, grind =] theorem mem_iInf {ι : Sort*} {U : ι → Subrack R} {x : R} :
    x ∈ ⨅ i, U i ↔ ∀ i, x ∈ U i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

/-- Complete lattice structure on `Subrack R` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (Subrack R) :=
  { completeLatticeOfInf (Subrack R) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), bot := ⊥, bot_le := fun _ _ hx ↦ False.elim hx,
    top := ⊤, le_top := fun _ _ _ ↦ trivial, inf := (· ⊓ ·), sInf := InfSet.sInf,
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Smallest subrack of `R` containing `A : Set R`. -/
def closure (A : Set R) : Subrack R := sInf {U : Subrack R | A ⊆ U}

/-- Definitional unfolding of `Subrack.closure`. -/
theorem closure_def (A : Set R) : closure A = sInf {U : Subrack R | A ⊆ U} := rfl

/-- Membership in `Subrack.closure` via quantification over subracks containing `A`. -/
theorem mem_closure_iff {A : Set R} {x : R} :
    x ∈ closure A ↔ ∀ U : Subrack R, A ⊆ U → x ∈ U := mem_sInf

/-- Every subset `A` is contained in its subrack closure `Subrack.closure A`. -/
@[simp] theorem subset_closure {A : Set R} : A ⊆ (closure A : Set R) :=
  fun _ hx ↦ mem_closure_iff.2 fun _ hU ↦ hU hx

/-- Universal property `Subrack.closure A ≤ U ↔ A ⊆ U`. -/
@[simp, grind =] theorem closure_le {A : Set R} {U : Subrack R} :
    closure A ≤ U ↔ A ⊆ U := ⟨Set.Subset.trans subset_closure, fun h ↦ sInf_le h⟩

/-- Monotonicity of `Subrack.closure`. -/
@[gcongr] theorem closure_mono {A B : Set R} (h : A ⊆ B) : closure A ≤ closure B :=
  closure_le.2 (h.trans subset_closure)

variable (R) in
/-- Galois insertion between `Subrack.closure` and coercion `Subrack R → Set R`. -/
def gi : GaloisInsertion (@closure R _) SetLike.coe :=
  ⟨fun A _ ↦ closure A, fun _ _ ↦ closure_le, fun _ ↦ subset_closure, fun _ _ ↦ rfl⟩

/-- Closure of a subrack's underlying set is the subrack itself. -/
@[simp] theorem closure_eq (U : Subrack R) : closure (U : Set R) = U := (gi R).l_u_eq U

/-- Subrack closure of `∅` is `⊥`. -/
@[simp] theorem closure_empty : closure (∅ : Set R) = ⊥ := (gi R).gc.l_bot

/-- Subrack closure of `Set.univ` is `⊤`. -/
@[simp] theorem closure_univ : closure (Set.univ : Set R) = ⊤ := eq_top_iff.2 subset_closure

/-- Preimage of a subrack along a shelf homomorphism `f : R₁ →◃ R₂` between racks. -/
def comap (f : R₁ →◃ R₂) (V : Subrack R₂) : Subrack R₁ :=
  ⟨V.toSubshelf.comap f, fun hx hy ↦ by
    change f (_ ◃⁻¹ _) ∈ V; rw [f.map_invAct]; exact V.invAct_mem hx hy⟩

/-- Membership in the preimage subrack `V.comap f`. -/
@[simp, grind =] theorem mem_comap {f : R₁ →◃ R₂} {V : Subrack R₂} {x : R₁} :
    x ∈ V.comap f ↔ f x ∈ V := Iff.rfl

/-- Image of a subrack along a shelf homomorphism `f : R₁ →◃ R₂` between racks. -/
def map (f : R₁ →◃ R₂) (U : Subrack R₁) : Subrack R₂ :=
  ⟨U.toSubshelf.map f, by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x ◃⁻¹ y, U.invAct_mem hx hy, f.map_invAct x y⟩⟩

/-- Membership in the image subrack `U.map f`. -/
@[simp, grind =] theorem mem_map {f : R₁ →◃ R₂} {U : Subrack R₁} {y : R₂} :
    y ∈ U.map f ↔ ∃ x ∈ U, f x = y := Iff.rfl
end Subrack

namespace ShelfHom
/-- Range of a shelf homomorphism `f : R₁ →◃ R₂` between racks as a `Subrack R₂`. -/
def rackRange {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂) : Subrack R₂ :=
  (⊤ : Subrack R₁).map f

/-- Membership in the subrack range `f.rackRange`. -/
@[simp, grind =] theorem mem_rackRange {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    {f : R₁ →◃ R₂} {y : R₂} : y ∈ f.rackRange ↔ ∃ x : R₁, f x = y := by simp [rackRange]

/-- Underlying set of `f.rackRange` is `Set.range f`. -/
@[simp] theorem coe_rackRange {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂) :
    (f.rackRange : Set R₂) = Set.range f := by ext y; simp
end ShelfHom

namespace Rack
/-- Fixed-point subrack `Fix(x) = {y : R | x ◃ y = y}` of an element `x` in a rack `R`. -/
def fixedPointsSubrack {R : Type*} [Rack R] (x : R) : Subrack R where
  carrier := {y : R | x ◃ y = y}
  act_mem' {y z} hy hz := by change x ◃ (y ◃ z) = y ◃ z; rw [self_distrib, hy, hz]
  invAct_mem' {y z} hy hz := by
    change x ◃ (y ◃⁻¹ z) = y ◃⁻¹ z
    have h := (innerAut x).map_invAct y z; simp only [innerAut_apply] at h; rw [h, hy, hz]

/-- Membership in `Rack.fixedPointsSubrack x` is `x ◃ y = y`. -/
@[simp, grind =] theorem mem_fixedPointsSubrack {R : Type*} [Rack R] {x y : R} :
    y ∈ fixedPointsSubrack x ↔ x ◃ y = y := Iff.rfl
end Rack

namespace Subshelf
/-- Every finite subshelf `U` of a rack `R` is automatically closed under `◃⁻¹` and upgrades to a
`Subrack R`, because each injective left translation `U → U` is surjective. -/
def toSubrackOfFinite {R : Type*} [Rack R] (U : Subshelf R) [Finite U] : Subrack R where
  toSubshelf := U
  invAct_mem' {x y} hx hy := by
    let f : U → U := fun u ↦ ⟨x ◃ u.val, U.act_mem hx u.property⟩
    have hinj : Function.Injective f := fun u₁ u₂ h ↦
      Subtype.ext ((Rack.left_cancel x).mp (congrArg Subtype.val h))
    obtain ⟨u, hu⟩ := Finite.surjective_of_injective hinj ⟨y, hy⟩
    have hy_eq : x ◃ u.val = y := congrArg Subtype.val hu
    rw [← hy_eq, Rack.invAct_act_eq]; exact u.property

/-- Membership in `U.toSubrackOfFinite` coincides with membership in `U`. -/
@[simp, grind =] theorem mem_toSubrackOfFinite {R : Type*} [Rack R] (U : Subshelf R) [Finite U]
    {x : R} : x ∈ U.toSubrackOfFinite ↔ x ∈ U := Iff.rfl

/-- Underlying subshelf of `U.toSubrackOfFinite` is `U`. -/
@[simp] theorem toSubshelf_toSubrackOfFinite {R : Type*} [Rack R] (U : Subshelf R) [Finite U] :
    U.toSubrackOfFinite.toSubshelf = U := rfl
end Subshelf

namespace Rack
/-- Infinite shift rack on `ℤ` with `x ◃ y = y + 1` and `x ◃⁻¹ y = y - 1`, witnessing that an
infinite subshelf (`ℕ ⊆ ℤ`) of a rack need not be a subrack. -/
@[ext] structure IntShift where
  /-- Wraps an integer into `Rack.IntShift`. -/
  ofInt ::
  /-- Underlying integer coordinate of `Rack.IntShift`. -/
  val : ℤ

namespace IntShift
/-- Rack structure on `Rack.IntShift` with `x ◃ y = y + 1` and `x ◃⁻¹ y = y - 1`. -/
instance instRack : Rack IntShift where
  act _ y := ⟨y.val + 1⟩; self_distrib := rfl; invAct _ y := ⟨y.val - 1⟩
  left_inv _ y := IntShift.ext (add_sub_cancel_right y.val 1)
  right_inv _ y := IntShift.ext (sub_add_cancel y.val 1)

/-- Underlying integer value of `x ◃ y` in `Rack.IntShift`. -/
@[simp, grind =] theorem val_act (x y : IntShift) : (x ◃ y).val = y.val + 1 := rfl

/-- Underlying integer value of `x ◃⁻¹ y` in `Rack.IntShift`. -/
@[simp, grind =] theorem val_invAct (x y : IntShift) : (x ◃⁻¹ y).val = y.val - 1 := rfl

/-- Nonnegative integers `{y : IntShift | 0 ≤ y.val}` form a subshelf of `Rack.IntShift`. -/
def natSubshelf : Subshelf IntShift := ⟨{y : IntShift | 0 ≤ y.val}, fun _ hy ↦
  Int.add_nonneg hy (by decide)⟩

/-- Membership in `Rack.IntShift.natSubshelf` is `0 ≤ y.val`. -/
@[simp, grind =] theorem mem_natSubshelf {y : IntShift} : y ∈ natSubshelf ↔ 0 ≤ y.val := Iff.rfl

/-- `Rack.IntShift.natSubshelf` is not closed under `◃⁻¹`: `0 ∈ natSubshelf`, whereas
`0 ◃⁻¹ 0 = -1 ∉ natSubshelf`. -/
theorem not_invAct_mem_natSubshelf :
    ⟨0⟩ ∈ natSubshelf ∧ ((⟨0⟩ : IntShift) ◃⁻¹ ⟨0⟩) ∉ natSubshelf := by simp
end IntShift
end Rack

end
