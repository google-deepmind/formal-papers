module

public import PaperLib.GroupTheory.Semigroup.EnvelopingGroup
public import PaperLib.GroupTheory.Semigroup.GreenRelations

/-!
# Inverse Subsemigroups, Partial Bijections, Maximal Subgroups, and Group Congruences

This module develops structural theory for inverse semigroups on top of
`PaperLib.GroupTheory.Semigroup.GreenRelations`,
`PaperLib.GroupTheory.Semigroup.EnvelopingGroup`, and
`PaperLib.Algebra.Group.PseudogroupQuantale`:

1. **Inverse subsemigroups** (`InverseSemigroup.IsInverseSubsemigroup`,
   `InverseSemigroup.InverseSubsemigroup`): predicate and bundled subobject API with `SetLike`,
   induced `InverseSemigroup` structure, canonical embedding `subtype`, and reflection of
   idempotents, the natural partial order `NaturalLE`, and Green's relations
   $\mathcal{R}, \mathcal{L}, \mathcal{H}$.
2. **Symmetric inverse semigroup $\mathcal{I}(X)$** (`InverseSemigroup.PartialPerm.dom`,
   `InverseSemigroup.PartialPerm.ran`, `InverseSemigroup.PartialPerm.partialId`): domain and range
   sets, partial identities, idempotent characterization, identification of `NaturalLE` with graph
   inclusion, and characterizations of Green's relations $\mathcal{R}, \mathcal{L}, \mathcal{H}$ via
   domains and ranges.
3. **Maximal subgroups and Munn's bisimplicity criterion** (`InverseSemigroup.MaximalSubgroup`,
   `InverseSemigroup.maximalSubgroupConjEquiv`,
   `InverseSemigroup.isBisimple_iff_forall_idempotent`): the group structure on each $\mathcal{H}$-
   class $H_e$ ($e \in E(S)$), maximality among group homomorphic images, conjugation isomorphisms
   between maximal subgroups at $\mathcal{D}$-related idempotents, and Munn's idempotent criterion
   for bisimplicity.
4. **Group congruences and Petrich's characterization** (`Con.IsGroupCongruence`,
   `Con.groupOfIsGroupCongruence`, `Con.isGroupCongruence_iff_exists_group_mulHom`,
   `InverseSemigroup.isGroupCongruence_iff_minGroupCon_le`,
   `InverseSemigroup.isGroupCongruence_iff_forall_idempotent_rel`): group congruences on arbitrary
   semigroups, Petrich's characterization of group congruences on nonempty inverse semigroups by
   $\sigma \le c$ and by collapsing $E(S)$, and concrete `[Nontrivial]` positive and negative
   witnesses on `InverseSemigroup.PartialPerm ℕ`.

## Main declarations

- `InverseSemigroup.IsInverseSubsemigroup`, `InverseSemigroup.InverseSubsemigroup`,
  `InverseSemigroup.InverseSubsemigroup.ofSet`, `InverseSemigroup.InverseSubsemigroup.subtype`,
  `InverseSemigroup.InverseSubsemigroup.mem_idempotents_subtype_iff`,
  `InverseSemigroup.InverseSubsemigroup.naturalLE_subtype_iff`,
  `InverseSemigroup.InverseSubsemigroup.greenR_subtype_iff`,
  `InverseSemigroup.InverseSubsemigroup.greenL_subtype_iff`,
  `InverseSemigroup.InverseSubsemigroup.greenH_subtype_iff`.
- `InverseSemigroup.PartialPerm.dom`, `InverseSemigroup.PartialPerm.ran`,
  `InverseSemigroup.PartialPerm.partialId`,
  `InverseSemigroup.PartialPerm.mul_star_self_eq_partialId_dom`,
  `InverseSemigroup.PartialPerm.star_mul_self_eq_partialId_ran`,
  `InverseSemigroup.PartialPerm.mem_idempotents_iff_eq_partialId`,
  `InverseSemigroup.PartialPerm.naturalLE_iff_le`,
  `InverseSemigroup.PartialPerm.naturalLE_iff_dom_subset_and_eq`,
  `InverseSemigroup.PartialPerm.greenR_iff_dom_eq`,
  `InverseSemigroup.PartialPerm.greenL_iff_ran_eq`,
  `InverseSemigroup.PartialPerm.greenH_iff_dom_ran_eq`.
- `InverseSemigroup.MaximalSubgroup`, `InverseSemigroup.mem_maximalSubgroup_iff`,
  `InverseSemigroup.MaximalSubgroup.instGroup`, `InverseSemigroup.greenH_of_mulHom_group`,
  `InverseSemigroup.maximalSubgroupConjEquiv`,
  `InverseSemigroup.exists_mulEquiv_maximalSubgroup_of_greenD`,
  `InverseSemigroup.exists_mulEquiv_maximalSubgroup_of_isBisimple`,
  `InverseSemigroup.isBisimple_iff_forall_idempotent`.
- `Con.IsGroupCongruence`, `Con.groupOfIsGroupCongruence`,
  `Con.isGroupCongruence_iff_exists_group_mulHom`,
  `InverseSemigroup.isGroupCongruence_iff_minGroupCon_le`,
  `InverseSemigroup.isGroupCongruence_iff_forall_idempotent_rel`.
-/

@[expose] public section

/-! ### 1. Inverse Subsemigroups -/

namespace InverseSemigroup

section InverseSubsemigroupPredicates

variable {S : Type*} [InverseSemigroup S]

/-- A subset $T \subseteq S$ of an inverse semigroup $S$ is an *inverse subsemigroup* if it is
closed under multiplication and the involution `star`. -/
def IsInverseSubsemigroup (T : Set S) : Prop :=
  (∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a * b ∈ T) ∧
    (∀ ⦃a : S⦄, a ∈ T → star a ∈ T)

/-- Definitional unfolding of `InverseSemigroup.IsInverseSubsemigroup`. -/
lemma isInverseSubsemigroup_def (T : Set S) :
    IsInverseSubsemigroup T =
      ((∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a * b ∈ T) ∧
        (∀ ⦃a : S⦄, a ∈ T → star a ∈ T)) := rfl

/-- Characterization of `InverseSemigroup.IsInverseSubsemigroup`. -/
@[simp, grind =]
theorem isInverseSubsemigroup_iff {T : Set S} :
    IsInverseSubsemigroup T ↔
      (∀ ⦃a b : S⦄, a ∈ T → b ∈ T → a * b ∈ T) ∧
        (∀ ⦃a : S⦄, a ∈ T → star a ∈ T) := Iff.rfl

/-- An inverse subsemigroup subset is closed under multiplication. -/
lemma IsInverseSubsemigroup.mul_mem {T : Set S} (hT : IsInverseSubsemigroup T)
    {a b : S} (ha : a ∈ T) (hb : b ∈ T) : a * b ∈ T := hT.1 ha hb

/-- An inverse subsemigroup subset is closed under `star`. -/
lemma IsInverseSubsemigroup.star_mem {T : Set S} (hT : IsInverseSubsemigroup T)
    {a : S} (ha : a ∈ T) : star a ∈ T := hT.2 ha

/-- The whole inverse semigroup `Set.univ` is an inverse subsemigroup. -/
theorem isInverseSubsemigroup_univ : IsInverseSubsemigroup (Set.univ : Set S) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The empty set is an inverse subsemigroup. -/
theorem isInverseSubsemigroup_empty : IsInverseSubsemigroup (∅ : Set S) :=
  ⟨fun _ _ ha _ ↦ False.elim ha, fun _ ha ↦ False.elim ha⟩

/-- The intersection of two inverse subsemigroup subsets is an inverse subsemigroup. -/
theorem IsInverseSubsemigroup.inter {T₁ T₂ : Set S}
    (h₁ : IsInverseSubsemigroup T₁) (h₂ : IsInverseSubsemigroup T₂) :
    IsInverseSubsemigroup (T₁ ∩ T₂) :=
  ⟨fun _ _ ha hb ↦ ⟨h₁.mul_mem ha.1 hb.1, h₂.mul_mem ha.2 hb.2⟩,
    fun _ ha ↦ ⟨h₁.star_mem ha.1, h₂.star_mem ha.2⟩⟩

/-- The image of an inverse subsemigroup under a semigroup homomorphism between inverse semigroups
is an inverse subsemigroup. -/
theorem IsInverseSubsemigroup.image {U : Type*} [InverseSemigroup U] (f : S →ₙ* U) {T : Set S}
    (hT : IsInverseSubsemigroup T) : IsInverseSubsemigroup (f '' T) := by
  refine ⟨?_, ?_⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, hT.mul_mem ha hb, map_mul f a b⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, hT.star_mem ha, map_star f a⟩

/-- The preimage of an inverse subsemigroup under a semigroup homomorphism between inverse
semigroups is an inverse subsemigroup. -/
theorem IsInverseSubsemigroup.preimage {U : Type*} [InverseSemigroup U] (f : S →ₙ* U)
    {T : Set U} (hT : IsInverseSubsemigroup T) : IsInverseSubsemigroup (f ⁻¹' T) :=
  ⟨fun a b ha hb ↦ by
      change f (a * b) ∈ T
      rw [map_mul]
      exact hT.mul_mem ha hb,
    fun a ha ↦ by
      change f (star a) ∈ T
      rw [map_star]
      exact hT.star_mem ha⟩

end InverseSubsemigroupPredicates

/-- The set of idempotents $E(S)$ of an inverse semigroup is an inverse subsemigroup. -/
theorem isInverseSubsemigroup_idempotents (S : Type*) [InverseSemigroup S] :
    IsInverseSubsemigroup (idempotents S) :=
  ⟨fun _ _ ha hb ↦ mul_mem_idempotents ha hb,
    fun _ ha ↦ (star_eq_self_of_mem_idempotents ha).symm ▸ ha⟩

/-- A bundled inverse subsemigroup of an inverse semigroup $S$, consisting of a carrier subset
closed under multiplication and `star`. -/
@[ext] structure InverseSubsemigroup (S : Type*) [InverseSemigroup S] where
  /-- The underlying subset of `S`. -/
  carrier : Set S
  /-- Closure under multiplication. -/
  mul_mem' : ∀ ⦃a b : S⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure under involution `star`. -/
  star_mem' : ∀ ⦃a : S⦄, a ∈ carrier → star a ∈ carrier

namespace InverseSubsemigroup

variable {S : Type*} [InverseSemigroup S]

/-- `SetLike` instance on `InverseSubsemigroup S` via its underlying carrier. -/
instance instSetLike : SetLike (InverseSubsemigroup S) S where
  coe := carrier
  coe_injective _ _ := InverseSubsemigroup.ext

/-- Inclusion order on `InverseSubsemigroup S`. -/
instance instPartialOrder : PartialOrder (InverseSubsemigroup S) :=
  PartialOrder.ofSetLike (InverseSubsemigroup S)

/-- Closure of `InverseSubsemigroup S` under ambient multiplication. -/
instance instMulMemClass : MulMemClass (InverseSubsemigroup S) S where
  mul_mem ha hb := InverseSubsemigroup.mul_mem' _ ha hb

/-- Coercion of `InverseSubsemigroup.mk` to `Set S` returns its carrier. -/
@[simp, grind =]
lemma coe_mk (c : Set S) (hm : ∀ ⦃a b : S⦄, a ∈ c → b ∈ c → a * b ∈ c)
    (hs : ∀ ⦃a : S⦄, a ∈ c → star a ∈ c) :
    ((⟨c, hm, hs⟩ : InverseSubsemigroup S) : Set S) = c := rfl

/-- Membership in `InverseSubsemigroup.mk` is membership in its carrier. -/
@[simp, grind =]
lemma mem_mk {c : Set S} {hm : ∀ ⦃a b : S⦄, a ∈ c → b ∈ c → a * b ∈ c}
    {hs : ∀ ⦃a : S⦄, a ∈ c → star a ∈ c} {a : S} :
    a ∈ (⟨c, hm, hs⟩ : InverseSubsemigroup S) ↔ a ∈ c := Iff.rfl

/-- An inverse subsemigroup is closed under multiplication. -/
lemma mul_mem (T : InverseSubsemigroup S) {a b : S} (ha : a ∈ T) (hb : b ∈ T) : a * b ∈ T :=
  T.mul_mem' ha hb

/-- An inverse subsemigroup is closed under `star`. -/
lemma star_mem (T : InverseSubsemigroup S) {a : S} (ha : a ∈ T) : star a ∈ T :=
  T.star_mem' ha

/-- The carrier of a bundled `InverseSubsemigroup` satisfies `IsInverseSubsemigroup`. -/
theorem isInverseSubsemigroup_coe (T : InverseSubsemigroup S) :
    IsInverseSubsemigroup (T : Set S) :=
  ⟨T.mul_mem', T.star_mem'⟩

/-- Construct a bundled `InverseSubsemigroup S` from a subset satisfying `IsInverseSubsemigroup`. -/
def ofSet {T : Set S} (hT : IsInverseSubsemigroup T) : InverseSubsemigroup S where
  carrier := T
  mul_mem' := hT.1
  star_mem' := hT.2

/-- Definitional unfolding of `InverseSubsemigroup.ofSet`. -/
lemma ofSet_def {T : Set S} (hT : IsInverseSubsemigroup T) :
    ofSet hT = ⟨T, hT.1, hT.2⟩ := rfl

/-- The carrier of `InverseSubsemigroup.ofSet hT` is `T`. -/
@[simp, grind =] lemma coe_ofSet {T : Set S} (hT : IsInverseSubsemigroup T) :
    (ofSet hT : Set S) = T := rfl

/-- Membership in `InverseSubsemigroup.ofSet hT` is membership in `T`. -/
@[simp, grind =] lemma mem_ofSet_iff {T : Set S} (hT : IsInverseSubsemigroup T) {a : S} :
    a ∈ ofSet hT ↔ a ∈ T := Iff.rfl

/-- Induced `Mul` structure on any bundled `InverseSubsemigroup S`. -/
instance instMul (T : InverseSubsemigroup S) : Mul T :=
  ⟨fun a b ↦ ⟨a.val * b.val, T.mul_mem a.property b.property⟩⟩

/-- Induced `Star` structure on any bundled `InverseSubsemigroup S`. -/
instance instStar (T : InverseSubsemigroup S) : Star T :=
  ⟨fun a ↦ ⟨star a.val, T.star_mem a.property⟩⟩

/-- Induced `StarMul` structure on any bundled `InverseSubsemigroup S`. -/
instance instStarMul (T : InverseSubsemigroup S) : StarMul T where
  star_involutive a := Subtype.ext (star_star a.val)
  star_mul a b := Subtype.ext (star_mul a.val b.val)

/-- Induced `InverseSemigroup` structure on any bundled `InverseSubsemigroup S`. -/
instance instInverseSemigroup (T : InverseSubsemigroup S) : InverseSemigroup T where
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  mul_star_mul_self a := Subtype.ext (InverseSemigroup.mul_star_mul_self a.val)
  comm_of_idempotent he hf := Subtype.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg Subtype.val he) (congrArg Subtype.val hf)

/-- Coercion from an inverse subsemigroup commutes with multiplication. -/
@[simp, grind =] lemma coe_mul (T : InverseSubsemigroup S) (a b : T) :
    ((a * b : T) : S) = (a : S) * (b : S) := rfl

/-- Coercion from an inverse subsemigroup commutes with `star`. -/
@[simp, grind =] lemma coe_star (T : InverseSubsemigroup S) (a : T) :
    ((star a : T) : S) = star (a : S) := rfl

/-- Canonical semigroup embedding `T →ₙ* S` of an inverse subsemigroup into its ambient inverse
semigroup. -/
def subtype (T : InverseSubsemigroup S) : T →ₙ* S where
  toFun := Subtype.val
  map_mul' _ _ := rfl

/-- Definitional unfolding of `InverseSubsemigroup.subtype`. -/
lemma subtype_def (T : InverseSubsemigroup S) :
    T.subtype = ⟨Subtype.val, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `InverseSubsemigroup.subtype` is coercion to `S`. -/
@[simp, grind =] lemma subtype_apply (T : InverseSubsemigroup S) (a : T) :
    T.subtype a = (a : S) := rfl

/-- The canonical embedding `InverseSubsemigroup.subtype` is injective. -/
theorem subtype_injective (T : InverseSubsemigroup S) : Function.Injective T.subtype :=
  Subtype.coe_injective

/-- Idempotents of an inverse subsemigroup `T` are precisely the elements of `T` that are idempotent
in `S`. -/
theorem mem_idempotents_subtype_iff (T : InverseSubsemigroup S) {a : T} :
    a ∈ idempotents T ↔ (a : S) ∈ idempotents S := by
  rw [mem_idempotents_iff, mem_idempotents_iff, Subtype.ext_iff, coe_mul]

/-- The natural partial order on an inverse subsemigroup `T` coincides with the restriction of the
natural partial order on `S`. -/
theorem naturalLE_subtype_iff (T : InverseSubsemigroup S) {a b : T} :
    NaturalLE a b ↔ NaturalLE (a : S) (b : S) := by
  rw [naturalLE_iff, naturalLE_iff, Subtype.ext_iff, coe_mul, coe_mul, coe_star]

/-- Green's $\mathcal{R}$-relation on an inverse subsemigroup `T` coincides with the restriction of
$\mathcal{R}$ from `S`. -/
theorem greenR_subtype_iff (T : InverseSubsemigroup S) {a b : T} :
    Semigroup.GreenR a b ↔ Semigroup.GreenR (a : S) (b : S) := by
  rw [greenR_iff_mul_star_eq, greenR_iff_mul_star_eq, Subtype.ext_iff, coe_mul, coe_mul,
    coe_star, coe_star]

/-- Green's $\mathcal{L}$-relation on an inverse subsemigroup `T` coincides with the restriction of
$\mathcal{L}$ from `S`. -/
theorem greenL_subtype_iff (T : InverseSubsemigroup S) {a b : T} :
    Semigroup.GreenL a b ↔ Semigroup.GreenL (a : S) (b : S) := by
  rw [greenL_iff_star_mul_eq, greenL_iff_star_mul_eq, Subtype.ext_iff, coe_mul, coe_mul,
    coe_star, coe_star]

/-- Green's $\mathcal{H}$-relation on an inverse subsemigroup `T` coincides with the restriction of
$\mathcal{H}$ from `S`. -/
theorem greenH_subtype_iff (T : InverseSubsemigroup S) {a b : T} :
    Semigroup.GreenH a b ↔ Semigroup.GreenH (a : S) (b : S) := by
  rw [Semigroup.greenH_iff, Semigroup.greenH_iff, greenL_subtype_iff, greenR_subtype_iff]

end InverseSubsemigroup

/-! ### 2. Symmetric Inverse Semigroup `PartialPerm X` API -/

namespace PartialPerm

section DomainRangeAndPartialId

variable {X : Type*}

/-- The domain $\mathrm{dom}(f) = \{x \in X \mid f(x) \text{ is defined}\}$ of a partial bijection
$f \in \mathcal{I}(X)$. -/
def dom (f : PartialPerm X) : Set X := {x : X | (f.toPEquiv x).isSome}

/-- Definitional unfolding of `PartialPerm.dom`. -/
lemma dom_def (f : PartialPerm X) : f.dom = {x : X | (f.toPEquiv x).isSome} := rfl

/-- Membership in `f.dom` holds iff `f` maps `x` to some element `y : X`. -/
@[simp, grind =]
theorem mem_dom_iff {f : PartialPerm X} {x : X} :
    x ∈ f.dom ↔ ∃ y : X, y ∈ f.toPEquiv x := by
  rw [dom_def, Set.mem_ofPred_eq, Option.isSome_iff_exists]
  rfl

/-- The range $\mathrm{ran}(f) = \{y \in X \mid f^{-1}(y) \text{ is defined}\}$ of a partial
bijection $f \in \mathcal{I}(X)$. -/
def ran (f : PartialPerm X) : Set X := {y : X | (f.toPEquiv.symm y).isSome}

/-- Definitional unfolding of `PartialPerm.ran`. -/
lemma ran_def (f : PartialPerm X) : f.ran = {y : X | (f.toPEquiv.symm y).isSome} := rfl

/-- Membership in `f.ran` holds iff some element `x : X` maps to `y` under `f`. -/
@[simp, grind =]
theorem mem_ran_iff {f : PartialPerm X} {y : X} :
    y ∈ f.ran ↔ ∃ x : X, y ∈ f.toPEquiv x := by
  rw [ran_def, Set.mem_ofPred_eq, Option.isSome_iff_exists]
  exact exists_congr fun x ↦ PEquiv.mem_iff_mem f.toPEquiv

/-- The domain of the inverse partial bijection `star f` is the range of `f`. -/
@[simp, grind =]
theorem dom_star (f : PartialPerm X) : (star f).dom = f.ran :=
  Set.ext fun y ↦ by
    simp only [mem_dom_iff, mem_ran_iff, toPEquiv_star, PEquiv.mem_iff_mem]

/-- The range of the inverse partial bijection `star f` is the domain of `f`. -/
@[simp, grind =]
theorem ran_star (f : PartialPerm X) : (star f).ran = f.dom := by
  rw [← dom_star, star_star]

/-- Membership in the domain of a composite partial bijection `f * g`. -/
theorem mem_dom_mul_iff {f g : PartialPerm X} {x : X} :
    x ∈ (f * g).dom ↔ ∃ y : X, y ∈ f.toPEquiv x ∧ y ∈ g.dom := by
  simp only [mem_dom_iff, toPEquiv_mul, PEquiv.mem_trans]
  exact ⟨fun ⟨z, y, hy, hz⟩ ↦ ⟨y, hy, z, hz⟩,
    fun ⟨y, hy, z, hz⟩ ↦ ⟨z, y, hy, hz⟩⟩

/-- Formula for the domain of a composite partial bijection `f * g`. -/
theorem dom_mul (f g : PartialPerm X) :
    (f * g).dom = {x : X | ∃ y : X, y ∈ f.toPEquiv x ∧ y ∈ g.dom} :=
  Set.ext fun _ ↦ mem_dom_mul_iff

/-- The domain of `f * g` is contained in the domain of `f`. -/
theorem dom_mul_subset (f g : PartialPerm X) : (f * g).dom ⊆ f.dom :=
  fun _ hx ↦ let ⟨y, hy, _⟩ := mem_dom_mul_iff.mp hx; mem_dom_iff.mpr ⟨y, hy⟩

/-- Membership in the range of a composite partial bijection `f * g`. -/
theorem mem_ran_mul_iff {f g : PartialPerm X} {z : X} :
    z ∈ (f * g).ran ↔ ∃ y : X, y ∈ f.ran ∧ z ∈ g.toPEquiv y := by
  simp only [mem_ran_iff, toPEquiv_mul, PEquiv.mem_trans]
  exact ⟨fun ⟨x, y, hy, hz⟩ ↦ ⟨y, ⟨x, hy⟩, hz⟩,
    fun ⟨y, ⟨x, hy⟩, hz⟩ ↦ ⟨x, y, hy, hz⟩⟩

/-- Formula for the range of a composite partial bijection `f * g`. -/
theorem ran_mul (f g : PartialPerm X) :
    (f * g).ran = {z : X | ∃ y : X, y ∈ f.ran ∧ z ∈ g.toPEquiv y} :=
  Set.ext fun _ ↦ mem_ran_mul_iff

/-- The range of `f * g` is contained in the range of `g`. -/
theorem ran_mul_subset (f g : PartialPerm X) : (f * g).ran ⊆ g.ran :=
  fun _ hz ↦ let ⟨y, _, hyz⟩ := mem_ran_mul_iff.mp hz; mem_ran_iff.mpr ⟨y, hyz⟩

/-- The partial identity $\mathrm{id}_A \in \mathcal{I}(X)$ supported on $A \subseteq X$. -/
noncomputable def partialId (A : Set X) : PartialPerm X :=
  ⟨@PEquiv.ofSet X A (Classical.decPred _)⟩

/-- Definitional unfolding of `PartialPerm.partialId`. -/
lemma partialId_def (A : Set X) :
    partialId A = ⟨@PEquiv.ofSet X A (Classical.decPred _)⟩ := rfl

/-- Evaluation of `PartialPerm.partialId A` at `x` equals `some y` iff $x \in A$ and $x = y$. -/
@[simp, grind =]
theorem toPEquiv_partialId_eq_some_iff {A : Set X} {x y : X} :
    (partialId A).toPEquiv x = some y ↔ x ∈ A ∧ x = y := by
  rw [partialId_def, ← Option.mem_def, @PEquiv.mem_ofSet_iff X A (Classical.decPred _)]
  exact ⟨fun ⟨hxy, hyA⟩ ↦ ⟨hxy ▸ hyA, hxy.symm⟩,
    fun ⟨hxA, hxy⟩ ↦ ⟨hxy.symm, hxy ▸ hxA⟩⟩

/-- Graph membership characterization for `PartialPerm.partialId A`. -/
@[grind =]
theorem mem_toPEquiv_partialId_iff {A : Set X} {x y : X} :
    y ∈ (partialId A).toPEquiv x ↔ x ∈ A ∧ x = y :=
  toPEquiv_partialId_eq_some_iff

/-- The domain of `partialId A` is `A`. -/
@[simp, grind =]
theorem dom_partialId (A : Set X) : (partialId A).dom = A :=
  Set.ext fun x ↦ by simp only [mem_dom_iff, mem_toPEquiv_partialId_iff, exists_eq_right']

/-- The range of `partialId A` is `A`. -/
@[simp, grind =]
theorem ran_partialId (A : Set X) : (partialId A).ran = A :=
  Set.ext fun y ↦ by simp only [mem_ran_iff, mem_toPEquiv_partialId_iff, exists_eq_right]

/-- The partial identity map `A ↦ partialId A` is injective. -/
theorem partialId_injective : Function.Injective (partialId (X := X)) := fun A B h ↦ by
  rw [← dom_partialId A, ← dom_partialId B, h]

/-- Two partial identities are equal if and only if their supports coincide. -/
@[simp, grind =]
theorem partialId_inj {A B : Set X} : partialId A = partialId B ↔ A = B :=
  partialId_injective.eq_iff

/-- Multiplication of partial identities corresponds to intersection of supports. -/
@[simp, grind =]
theorem partialId_mul_partialId (A B : Set X) : partialId A * partialId B = partialId (A ∩ B) :=
  ext_mem_iff fun x y ↦ by
    simp only [toPEquiv_mul, PEquiv.mem_trans, mem_toPEquiv_partialId_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨z, ⟨hxA, hxz⟩, hzB, hzy⟩ ↦ ⟨⟨hxA, hxz ▸ hzB⟩, hxz.trans hzy⟩,
      fun ⟨⟨hxA, hxB⟩, hxy⟩ ↦ ⟨x, ⟨hxA, rfl⟩, hxB, hxy⟩⟩

/-- Every partial identity is self-adjoint under `star`. -/
@[simp, grind =]
theorem star_partialId (A : Set X) : star (partialId A) = partialId A :=
  ext_mem_iff fun x y ↦ by
    simp only [toPEquiv_star, PEquiv.mem_iff_mem, mem_toPEquiv_partialId_iff]
    exact ⟨fun ⟨hyA, hyx⟩ ↦ ⟨hyx ▸ hyA, hyx.symm⟩,
      fun ⟨hxA, hxy⟩ ↦ ⟨hxy ▸ hxA, hxy.symm⟩⟩

/-- Every partial identity `partialId A` is an idempotent of `PartialPerm X`. -/
theorem partialId_mem_idempotents (A : Set X) : partialId A ∈ idempotents (PartialPerm X) := by
  rw [mem_idempotents_iff, partialId_mul_partialId, Set.inter_self]

/-- For every partial bijection $f \in \mathcal{I}(X)$, $f f^* = \mathrm{id}_{\mathrm{dom}(f)}$. -/
@[simp, grind =]
theorem mul_star_self_eq_partialId_dom (f : PartialPerm X) : f * star f = partialId f.dom :=
  ext_mem_iff fun x y ↦ by
    simp only [toPEquiv_mul, toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem,
      mem_toPEquiv_partialId_iff, mem_dom_iff]
    exact ⟨fun ⟨z, hzx, hzy⟩ ↦ ⟨⟨z, hzx⟩, f.toPEquiv.inj hzx hzy⟩,
      fun ⟨⟨z, hzx⟩, hxy⟩ ↦ ⟨z, hzx, hxy ▸ hzx⟩⟩

/-- For every partial bijection $f \in \mathcal{I}(X)$, $f^* f = \mathrm{id}_{\mathrm{ran}(f)}$. -/
@[simp, grind =]
theorem star_mul_self_eq_partialId_ran (f : PartialPerm X) : star f * f = partialId f.ran := by
  simpa only [star_star, dom_star] using mul_star_self_eq_partialId_dom (star f)

/-- A partial bijection $e \in \mathcal{I}(X)$ is idempotent if and only if $e =
\mathrm{id}_{\mathrm{dom}(e)}$. -/
theorem mem_idempotents_iff_eq_partialId {e : PartialPerm X} :
    e ∈ idempotents (PartialPerm X) ↔ e = partialId e.dom := by
  refine ⟨fun he ↦ ?_, fun h ↦ h ▸ partialId_mem_idempotents e.dom⟩
  have h1 : e * star e = e := by
    rw [star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he]
  exact h1.symm.trans (mul_star_self_eq_partialId_dom e)

/-- The order on partial identities is inclusion of supports. -/
@[simp, grind =]
theorem partialId_le_partialId_iff {A B : Set X} : partialId A ≤ partialId B ↔ A ⊆ B := by
  rw [le_iff_mem]
  refine ⟨fun h x hxA ↦ (mem_toPEquiv_partialId_iff.mp
      (h x x (mem_toPEquiv_partialId_iff.mpr ⟨hxA, rfl⟩))).1,
    fun hAB x y hxy ↦ ?_⟩
  rcases mem_toPEquiv_partialId_iff.mp hxy with ⟨hxA, hEq⟩
  exact mem_toPEquiv_partialId_iff.mpr ⟨hAB hxA, hEq⟩

/-- On `PartialPerm X`, the natural partial order `NaturalLE` agrees with the graph-inclusion order
`≤`. -/
theorem naturalLE_iff_le (f g : PartialPerm X) : NaturalLE f g ↔ f ≤ g :=
  (Pseudogroup.le_iff_eq_mul_star_self f g).symm

/-- Graph inclusion $f \le g$ holds iff $f$ and $g$ agree pointwise on $\mathrm{dom}(f)$. -/
theorem le_iff_eq_on_dom (f g : PartialPerm X) :
    f ≤ g ↔ ∀ x ∈ f.dom, f.toPEquiv x = g.toPEquiv x := by
  rw [le_iff_mem]
  refine ⟨fun h x hx ↦ ?_, fun h x y hy ↦ ?_⟩
  · obtain ⟨y, hy⟩ := mem_dom_iff.mp hx
    exact (Option.mem_def.mp hy).trans (Option.mem_def.mp (h x y hy)).symm
  · have hEq := h x (mem_dom_iff.mpr ⟨y, hy⟩)
    exact Option.mem_def.mpr (hEq.symm.trans (Option.mem_def.mp hy))

/-- Characterization of `NaturalLE` on `PartialPerm X` by domain inclusion and graph inclusion. -/
theorem naturalLE_iff_dom_subset_and_eq (f g : PartialPerm X) :
    NaturalLE f g ↔
      f.dom ⊆ g.dom ∧ ∀ x y : X, y ∈ f.toPEquiv x → y ∈ g.toPEquiv x := by
  rw [naturalLE_iff_le, le_iff_mem]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, h⟩, And.right⟩
  obtain ⟨y, hy⟩ := mem_dom_iff.mp hx
  exact mem_dom_iff.mpr ⟨y, h x y hy⟩

/-- In $\mathcal{I}(X)$, $f \mathrel{\mathcal{R}} g \iff \mathrm{dom}(f) = \mathrm{dom}(g)$. -/
theorem greenR_iff_dom_eq (f g : PartialPerm X) : Semigroup.GreenR f g ↔ f.dom = g.dom := by
  rw [greenR_iff_mul_star_eq, mul_star_self_eq_partialId_dom, mul_star_self_eq_partialId_dom,
    partialId_inj]

/-- In $\mathcal{I}(X)$, $f \mathrel{\mathcal{L}} g \iff \mathrm{ran}(f) = \mathrm{ran}(g)$. -/
theorem greenL_iff_ran_eq (f g : PartialPerm X) : Semigroup.GreenL f g ↔ f.ran = g.ran := by
  rw [greenL_iff_star_mul_eq, star_mul_self_eq_partialId_ran, star_mul_self_eq_partialId_ran,
    partialId_inj]

/-- In $\mathcal{I}(X)$, $f \mathrel{\mathcal{H}} g \iff \mathrm{dom}(f) = \mathrm{dom}(g) \land
\mathrm{ran}(f) = \mathrm{ran}(g)$. -/
theorem greenH_iff_dom_ran_eq (f g : PartialPerm X) :
    Semigroup.GreenH f g ↔ f.dom = g.dom ∧ f.ran = g.ran := by
  rw [Semigroup.greenH_iff, greenL_iff_ran_eq, greenR_iff_dom_eq, and_comm]

end DomainRangeAndPartialId

end PartialPerm

/-! ### 3. Maximal Subgroups and Munn's Bisimplicity Criterion -/

section MaximalSubgroupsAndBisimplicity

variable {S : Type*} [InverseSemigroup S]

/-- The maximal subgroup $H_e = \{x \in S \mid x \mathrel{\mathcal{H}} e\}$ at an idempotent
$e \in E(S)$ (bundled as `Semigroup.IdempotentPoset S`) of an inverse semigroup $S$. -/
def MaximalSubgroup (e : Semigroup.IdempotentPoset S) : Type _ :=
  {x : S // Semigroup.GreenH x e.val}

/-- Definitional equality between `MaximalSubgroup e` and `{x : S // Semigroup.GreenH x e.val}`. -/
lemma MaximalSubgroup.def_eq (e : Semigroup.IdempotentPoset S) :
    MaximalSubgroup e = {x : S // Semigroup.GreenH x e.val} := rfl

/-- Membership characterization for the maximal subgroup $H_e$:
$x \mathrel{\mathcal{H}} e \iff x x^* = e \land x^* x = e$. -/
theorem mem_maximalSubgroup_iff {e : S} (he : e ∈ idempotents S) {x : S} :
    Semigroup.GreenH x e ↔ x * star x = e ∧ star x * x = e := by
  have he_star : star e = e := star_eq_self_of_mem_idempotents he
  have he_mul : e * e = e := mem_idempotents_iff.mp he
  rw [Semigroup.greenH_iff, greenL_iff_star_mul_eq, greenR_iff_mul_star_eq, he_star, he_mul,
    and_comm]

namespace MaximalSubgroup

variable {e : Semigroup.IdempotentPoset S}

/-- Coercion from the maximal subgroup `MaximalSubgroup e` to its ambient inverse semigroup. -/
instance instCoeOut : CoeOut (MaximalSubgroup e) S := ⟨Subtype.val⟩

/-- Extensionality for elements of `MaximalSubgroup e`. -/
@[ext] theorem ext {a b : MaximalSubgroup e} (h : (a : S) = (b : S)) : a = b :=
  Subtype.ext h

/-- Coercion of a constructor `⟨x, hx⟩` in `MaximalSubgroup e` to `S`. -/
@[simp] lemma coe_mk (x : S) (hx : Semigroup.GreenH x e.val) :
    ((⟨x, hx⟩ : MaximalSubgroup e) : S) = x := rfl

/-- Every element $a \in H_e$ satisfies $a a^* = e$. -/
lemma mul_star_coe (a : MaximalSubgroup e) : (a : S) * star (a : S) = e.val :=
  ((mem_maximalSubgroup_iff e.isIdempotent).mp a.property).1

/-- Every element $a \in H_e$ satisfies $a^* a = e$. -/
lemma star_mul_coe (a : MaximalSubgroup e) : star (a : S) * (a : S) = e.val :=
  ((mem_maximalSubgroup_iff e.isIdempotent).mp a.property).2

/-- Left multiplication by $e$ fixes every element of $H_e$. -/
lemma idempotent_mul_coe (a : MaximalSubgroup e) : e.val * (a : S) = (a : S) := by
  calc e.val * (a : S) = ((a : S) * star (a : S)) * (a : S) := by rw [mul_star_coe a]
    _ = (a : S) := InverseSemigroup.mul_star_mul_self (a : S)

/-- Right multiplication by $e$ fixes every element of $H_e$. -/
lemma coe_mul_idempotent (a : MaximalSubgroup e) : (a : S) * e.val = (a : S) := by
  calc (a : S) * e.val = (a : S) * (star (a : S) * (a : S)) := by rw [star_mul_coe a]
    _ = (a : S) * star (a : S) * (a : S) := (mul_assoc _ _ _).symm
    _ = (a : S) := InverseSemigroup.mul_star_mul_self (a : S)

/-- Group structure on the maximal subgroup $H_e$ at an idempotent $e \in E(S)$ with identity $e$,
ambient multiplication, and inverse `star`. -/
instance instGroup : Group (MaximalSubgroup e) where
  one := ⟨e.val, Semigroup.GreenH.refl e.val⟩
  mul a b := ⟨(a : S) * (b : S), (mem_maximalSubgroup_iff e.isIdempotent).mpr
    ⟨by
        calc ((a : S) * (b : S)) * star ((a : S) * (b : S))
            = (a : S) * ((b : S) * star (b : S)) * star (a : S) := by
              simp only [star_mul, mul_assoc]
          _ = ((a : S) * e.val) * star (a : S) := by rw [mul_star_coe b]
          _ = (a : S) * star (a : S) := by rw [coe_mul_idempotent a]
          _ = e.val := mul_star_coe a,
      by
        calc star ((a : S) * (b : S)) * ((a : S) * (b : S))
            = star (b : S) * (star (a : S) * (a : S)) * (b : S) := by
              simp only [star_mul, mul_assoc]
          _ = star (b : S) * (e.val * (b : S)) := by rw [star_mul_coe a, mul_assoc]
          _ = star (b : S) * (b : S) := by rw [idempotent_mul_coe b]
          _ = e.val := star_mul_coe b⟩⟩
  inv a := ⟨star (a : S), (mem_maximalSubgroup_iff e.isIdempotent).mpr
    ⟨by rw [star_star, star_mul_coe a], by rw [star_star, mul_star_coe a]⟩⟩
  mul_assoc a b c := ext (mul_assoc (a : S) (b : S) (c : S))
  one_mul a := ext (idempotent_mul_coe a)
  mul_one a := ext (coe_mul_idempotent a)
  inv_mul_cancel a := ext (star_mul_coe a)

/-- The identity element of `MaximalSubgroup e` coerces to `e.val`. -/
@[simp] lemma coe_one : ((1 : MaximalSubgroup e) : S) = e.val := rfl

/-- Multiplication in `MaximalSubgroup e` coerces to ambient multiplication in `S`. -/
@[simp, grind =] lemma coe_mul (a b : MaximalSubgroup e) :
    ((a * b : MaximalSubgroup e) : S) = (a : S) * (b : S) := rfl

/-- Inversion in `MaximalSubgroup e` coerces to `star` in `S`. -/
@[simp, grind =] lemma coe_inv (a : MaximalSubgroup e) :
    ((a⁻¹ : MaximalSubgroup e) : S) = star (a : S) := rfl

/-- Canonical semigroup embedding $H_e \hookrightarrow S$. -/
def subtype (e : Semigroup.IdempotentPoset S) : MaximalSubgroup e →ₙ* S where
  toFun := Subtype.val
  map_mul' _ _ := rfl

/-- Definitional unfolding of `MaximalSubgroup.subtype`. -/
lemma subtype_def (e : Semigroup.IdempotentPoset S) :
    subtype e = ⟨Subtype.val, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `MaximalSubgroup.subtype` is coercion to `S`. -/
@[simp, grind =] lemma subtype_apply (a : MaximalSubgroup e) :
    subtype e a = (a : S) := rfl

/-- The canonical embedding `MaximalSubgroup.subtype` is injective. -/
theorem subtype_injective (e : Semigroup.IdempotentPoset S) :
    Function.Injective (subtype e) := Subtype.coe_injective

end MaximalSubgroup

/-- **Maximality of $H_e$**: for any semigroup homomorphism $\varphi : G \to_{\mathrm{n}*} S$ from a
group $G$ into an inverse semigroup $S$ with $\varphi(1) = e$, the entire image of $\varphi$ lies in
the $\mathcal{H}$-class $H_e$. -/
theorem greenH_of_mulHom_group {G : Type*} [Group G] (φ : G →ₙ* S) {e : S} (h1 : φ 1 = e)
    (g : G) : Semigroup.GreenH (φ g) e := by
  have he : e ∈ idempotents S := by
    rw [mem_idempotents_iff, ← h1, ← map_mul, mul_one]
  have hinv : IsSemigroupInverse (φ g) (φ g⁻¹) := by
    rw [isSemigroupInverse_iff]
    refine ⟨?_, ?_⟩
    · rw [← map_mul, ← map_mul, mul_inv_cancel, one_mul]
    · rw [← map_mul, ← map_mul, inv_mul_cancel, one_mul]
  have hstar : star (φ g) = φ g⁻¹ :=
    ((isSemigroupInverse_iff_eq_star (φ g) (φ g⁻¹)).mp hinv).symm
  refine (mem_maximalSubgroup_iff he).mpr ⟨?_, ?_⟩
  · rw [hstar, ← map_mul, mul_inv_cancel, h1]
  · rw [hstar, ← map_mul, inv_mul_cancel, h1]

private lemma conj_mem_maximalSubgroup {e f : Semigroup.IdempotentPoset S} {c : S}
    (hce : c * star c = e.val) (hcf : star c * c = f.val) (x : MaximalSubgroup e) :
    Semigroup.GreenH (star c * (x : S) * c) f.val :=
  (mem_maximalSubgroup_iff f.isIdempotent).mpr
    ⟨by
      calc (star c * (x : S) * c) * star (star c * (x : S) * c)
          = star c * ((x : S) * (c * star c)) * star (x : S) * c := by
            simp only [star_mul, star_star, mul_assoc]
        _ = star c * ((x : S) * e.val) * star (x : S) * c := by rw [hce]
        _ = star c * ((x : S) * star (x : S)) * c := by
            rw [x.coe_mul_idempotent]; simp only [mul_assoc]
        _ = star c * (c * star c) * c := by rw [x.mul_star_coe, hce]
        _ = (star c * c * star c) * c := by simp only [mul_assoc]
        _ = star c * c := by rw [star_mul_self_mul_star]
        _ = f.val := hcf,
    by
      calc star (star c * (x : S) * c) * (star c * (x : S) * c)
          = star c * star (x : S) * ((c * star c) * (x : S)) * c := by
            simp only [star_mul, star_star, mul_assoc]
        _ = star c * star (x : S) * (e.val * (x : S)) * c := by rw [hce]
        _ = star c * (star (x : S) * (x : S)) * c := by
            rw [x.idempotent_mul_coe]; simp only [mul_assoc]
        _ = star c * (c * star c) * c := by rw [x.star_mul_coe, hce]
        _ = (star c * c * star c) * c := by simp only [mul_assoc]
        _ = star c * c := by rw [star_mul_self_mul_star]
        _ = f.val := hcf⟩

/-- Conjugation isomorphism $H_e \simeq^* H_f$ induced by an element $c \in S$ satisfying
$c c^* = e$ and $c^* c = f$, sending $x \mapsto c^* x c$ with inverse $y \mapsto c y c^*$. -/
def maximalSubgroupConjEquiv {e f : Semigroup.IdempotentPoset S}
    (c : S) (hce : c * star c = e.val) (hcf : star c * c = f.val) :
    MaximalSubgroup e ≃* MaximalSubgroup f where
  toFun x := ⟨star c * (x : S) * c, by exact conj_mem_maximalSubgroup hce hcf x⟩
  invFun y := ⟨c * (y : S) * star c, by
    simpa only [star_star] using
      conj_mem_maximalSubgroup (c := star c) (by simpa only [star_star] using hcf)
        (by simpa only [star_star] using hce) y⟩
  left_inv x := MaximalSubgroup.ext <| by
    calc c * (star c * (x : S) * c) * star c
        = (c * star c) * (x : S) * (c * star c) := by simp only [mul_assoc]
      _ = (e.val * (x : S)) * e.val := by rw [hce]
      _ = (x : S) := by rw [x.idempotent_mul_coe, x.coe_mul_idempotent]
  right_inv y := MaximalSubgroup.ext <| by
    calc star c * (c * (y : S) * star c) * c
        = (star c * c) * (y : S) * (star c * c) := by simp only [mul_assoc]
      _ = (f.val * (y : S)) * f.val := by rw [hcf]
      _ = (y : S) := by rw [y.idempotent_mul_coe, y.coe_mul_idempotent]
  map_mul' x₁ x₂ := MaximalSubgroup.ext <| by
    calc star c * ((x₁ : S) * (x₂ : S)) * c
        = star c * ((x₁ : S) * e.val * (x₂ : S)) * c := by rw [x₁.coe_mul_idempotent]
      _ = star c * ((x₁ : S) * (c * star c) * (x₂ : S)) * c := by rw [hce]
      _ = (star c * (x₁ : S) * c) * (star c * (x₂ : S) * c) := by simp only [mul_assoc]

/-- Forward evaluation of `maximalSubgroupConjEquiv`. -/
@[simp, grind =]
lemma maximalSubgroupConjEquiv_apply {e f : Semigroup.IdempotentPoset S}
    (c : S) (hce : c * star c = e.val) (hcf : star c * c = f.val) (x : MaximalSubgroup e) :
    ((maximalSubgroupConjEquiv c hce hcf x : MaximalSubgroup f) : S) =
      star c * (x : S) * c := rfl

/-- Inverse evaluation of `maximalSubgroupConjEquiv`. -/
@[simp, grind =]
lemma maximalSubgroupConjEquiv_symm_apply {e f : Semigroup.IdempotentPoset S}
    (c : S) (hce : c * star c = e.val) (hcf : star c * c = f.val) (y : MaximalSubgroup f) :
    (((maximalSubgroupConjEquiv c hce hcf).symm y : MaximalSubgroup e) : S) =
      c * (y : S) * star c := rfl

/-- Maximal subgroups at $\mathcal{D}$-related idempotents of an inverse semigroup are isomorphic
as groups. -/
theorem exists_mulEquiv_maximalSubgroup_of_greenD {e f : Semigroup.IdempotentPoset S}
    (hD : Semigroup.GreenD e.val f.val) :
    Nonempty (MaximalSubgroup e ≃* MaximalSubgroup f) := by
  obtain ⟨c, hce, hcf⟩ := (greenD_idempotents_iff e.isIdempotent f.isIdempotent).mp hD
  exact ⟨maximalSubgroupConjEquiv c hce hcf⟩

/-- In a bisimple inverse semigroup, all maximal subgroups $H_e$ ($e \in E(S)$) are mutually
isomorphic as groups. -/
theorem exists_mulEquiv_maximalSubgroup_of_isBisimple (hB : Semigroup.IsBisimple S)
    (e f : Semigroup.IdempotentPoset S) :
    Nonempty (MaximalSubgroup e ≃* MaximalSubgroup f) :=
  exists_mulEquiv_maximalSubgroup_of_greenD (hB e.val f.val)

/-- **Munn's bisimplicity criterion**: an inverse semigroup $S$ is bisimple if and only if for any
two idempotents $e, f \in E(S)$ there exists $a \in S$ with $a a^* = e$ and $a^* a = f$. -/
theorem isBisimple_iff_forall_idempotent :
    Semigroup.IsBisimple S ↔
      ∀ e ∈ idempotents S, ∀ f ∈ idempotents S,
        ∃ a : S, a * star a = e ∧ star a * a = f := by
  refine ⟨fun hB e he f hf ↦ (greenD_idempotents_iff he hf).mp (hB e f), fun h a b ↦ ?_⟩
  have ha : Semigroup.GreenD a (a * star a) := (greenR_mul_star_self a).greenD
  have hb : Semigroup.GreenD (b * star b) b := (greenR_mul_star_self b).symm.greenD
  have hab : Semigroup.GreenD (a * star a) (b * star b) :=
    (greenD_idempotents_iff (mul_star_self_mem_idempotents a) (mul_star_self_mem_idempotents b)).mpr
      (h (a * star a) (mul_star_self_mem_idempotents a)
        (b * star b) (mul_star_self_mem_idempotents b))
  exact (ha.trans hab).trans hb

end MaximalSubgroupsAndBisimplicity

end InverseSemigroup

/-! ### 4. Group Congruences and Petrich's Characterization -/

namespace Con

section GroupCongruence

universe u

variable {S : Type u} [Semigroup S]

/-- A multiplicative congruence $c$ on a semigroup $S$ is a *group congruence* if the quotient
semigroup $S / c$ admits a two-sided identity element and two-sided inverses for all elements. -/
def IsGroupCongruence (c : Con S) : Prop :=
  ∃ e : c.Quotient, (∀ q : c.Quotient, e * q = q ∧ q * e = q) ∧
    (∀ q : c.Quotient, ∃ q' : c.Quotient, q' * q = e ∧ q * q' = e)

/-- Definitional unfolding of `Con.IsGroupCongruence`. -/
lemma isGroupCongruence_def (c : Con S) :
    c.IsGroupCongruence =
      (∃ e : c.Quotient, (∀ q : c.Quotient, e * q = q ∧ q * e = q) ∧
        (∀ q : c.Quotient, ∃ q' : c.Quotient, q' * q = e ∧ q * q' = e)) := rfl

/-- Characterization of `Con.IsGroupCongruence`. -/
@[simp, grind =]
theorem isGroupCongruence_iff {c : Con S} :
    c.IsGroupCongruence ↔
      ∃ e : c.Quotient, (∀ q : c.Quotient, e * q = q ∧ q * e = q) ∧
        (∀ q : c.Quotient, ∃ q' : c.Quotient, q' * q = e ∧ q * q' = e) := Iff.rfl

/-- Construct a `Group` structure on `c.Quotient` from a proof that `c` is a group congruence. -/
@[instance_reducible]
noncomputable def groupOfIsGroupCongruence {c : Con S} (hc : c.IsGroupCongruence) :
    Group c.Quotient :=
  let e : c.Quotient := Classical.choose hc
  have he : (∀ q : c.Quotient, e * q = q ∧ q * e = q) ∧
      (∀ q : c.Quotient, ∃ q' : c.Quotient, q' * q = e ∧ q * q' = e) :=
    Classical.choose_spec hc
  { one := e
    inv := fun q ↦ Classical.choose (he.2 q)
    one_mul := fun q ↦ (he.1 q).1
    mul_one := fun q ↦ (he.1 q).2
    inv_mul_cancel := fun q ↦ (Classical.choose_spec (he.2 q)).1 }

/-- A congruence $c$ on a semigroup $S$ is a group congruence if and only if $c = \ker(\varphi)$ for
some surjective semigroup homomorphism $\varphi : S \to_{\mathrm{n}*} G$ onto a group $G$. -/
theorem isGroupCongruence_iff_exists_group_mulHom {c : Con S} :
    c.IsGroupCongruence ↔
      ∃ (G : Type u) (_ : Group G) (φ : S →ₙ* G),
        Function.Surjective φ ∧ Con.ker φ = c := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · let : Group c.Quotient := groupOfIsGroupCongruence hc
    exact ⟨c.Quotient, inferInstance, c.mkMulHom,
      Quotient.mk''_surjective, Con.ker_mkMulHom_eq c⟩
  · rintro ⟨G, _, φ, hsurj, hker⟩
    obtain ⟨a₀, ha₀⟩ := hsurj (1 : G)
    refine ⟨(a₀ : c.Quotient), fun q ↦ ?_, fun q ↦ ?_⟩
    · refine Con.induction_on q fun x ↦ ⟨?_, ?_⟩
      · change ((a₀ * x : S) : c.Quotient) = (x : c.Quotient)
        rw [c.eq, ← hker, Con.ker_rel, map_mul, ha₀, one_mul]
      · change ((x * a₀ : S) : c.Quotient) = (x : c.Quotient)
        rw [c.eq, ← hker, Con.ker_rel, map_mul, ha₀, mul_one]
    · refine Con.induction_on q fun x ↦ ?_
      obtain ⟨y, hy⟩ := hsurj (φ x)⁻¹
      refine ⟨(y : c.Quotient), ?_, ?_⟩
      · change ((y * x : S) : c.Quotient) = (a₀ : c.Quotient)
        rw [c.eq, ← hker, Con.ker_rel, map_mul, hy, inv_mul_cancel, ha₀]
      · change ((x * y : S) : c.Quotient) = (a₀ : c.Quotient)
        rw [c.eq, ← hker, Con.ker_rel, map_mul, hy, mul_inv_cancel, ha₀]

end GroupCongruence

end Con

namespace InverseSemigroup

section PetrichGroupCongruences

variable {S : Type*} [InverseSemigroup S] [Nonempty S]

/-- **Petrich's characterization of group congruences** (minimum group congruence form): on a
nonempty inverse semigroup $S$, a multiplicative congruence $c$ is a group congruence if and only if
$\sigma \le c$. -/
theorem isGroupCongruence_iff_minGroupCon_le {c : Con S} :
    c.IsGroupCongruence ↔ minGroupCon S ≤ c := by
  refine ⟨fun hc ↦ ?_, fun hle ↦ ?_⟩
  · let : Group c.Quotient := Con.groupOfIsGroupCongruence hc
    refine minGroupCon_le_of_idempotents fun e he f hf ↦ ?_
    have hidem_eq_one : ∀ {u : S}, u ∈ idempotents S → (u : c.Quotient) = 1 := by
      intro u hu
      apply mul_left_cancel (a := (u : c.Quotient))
      rw [← Con.coe_mul, mem_idempotents_iff.mp hu, mul_one]
    exact c.eq.mp ((hidem_eq_one he).trans (hidem_eq_one hf).symm)
  · let a₀ : S := Classical.arbitrary S
    let e₀ : S := star a₀ * a₀
    have he₀ : e₀ ∈ idempotents S := star_mul_self_mem_idempotents a₀
    refine ⟨(e₀ : c.Quotient), fun q ↦ Con.induction_on q fun x ↦ ⟨?_, ?_⟩,
      fun q ↦ Con.induction_on q fun x ↦ ⟨((star x : S) : c.Quotient), ?_, ?_⟩⟩
    · change ((e₀ * x : S) : c.Quotient) = (x : c.Quotient)
      rw [c.eq]
      have h1 : c e₀ (x * star x) :=
        hle (minGroupCon_of_mem_idempotents he₀ (mul_star_self_mem_idempotents x))
      have h2 : c (e₀ * x) ((x * star x) * x) := c.mul h1 (c.refl x)
      rwa [InverseSemigroup.mul_star_mul_self] at h2
    · change ((x * e₀ : S) : c.Quotient) = (x : c.Quotient)
      rw [c.eq]
      have h1 : c e₀ (star x * x) :=
        hle (minGroupCon_of_mem_idempotents he₀ (star_mul_self_mem_idempotents x))
      have h2 : c (x * e₀) (x * (star x * x)) := c.mul (c.refl x) h1
      have hself : x * (star x * x) = x :=
        (mul_assoc x (star x) x).symm.trans (InverseSemigroup.mul_star_mul_self x)
      rwa [hself] at h2
    · change ((star x * x : S) : c.Quotient) = (e₀ : c.Quotient)
      exact c.eq.mpr (hle (minGroupCon_of_mem_idempotents (star_mul_self_mem_idempotents x) he₀))
    · change ((x * star x : S) : c.Quotient) = (e₀ : c.Quotient)
      exact c.eq.mpr (hle (minGroupCon_of_mem_idempotents (mul_star_self_mem_idempotents x) he₀))

/-- **Petrich's characterization of group congruences** (idempotent-collapsing form): on a nonempty
inverse semigroup $S$, a multiplicative congruence $c$ is a group congruence if and only if $c$
identifies every pair of idempotents $e, f \in E(S)$. -/
theorem isGroupCongruence_iff_forall_idempotent_rel {c : Con S} :
    c.IsGroupCongruence ↔ ∀ e ∈ idempotents S, ∀ f ∈ idempotents S, c e f := by
  rw [isGroupCongruence_iff_minGroupCon_le]
  exact ⟨fun hle e he f hf ↦ hle (minGroupCon_of_mem_idempotents he hf),
    minGroupCon_le_of_idempotents⟩

end PetrichGroupCongruences

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `PartialPerm ℕ` -/

section NontrivialWitnesses

open PartialPerm

/-- Positive witness on `PartialPerm ℕ`: the idempotent set $E(\mathcal{I}(\mathbb{N}))$ is an
inverse subsemigroup of $\mathcal{I}(\mathbb{N})$. -/
theorem isInverseSubsemigroup_idempotents_partialPerm_nat :
    IsInverseSubsemigroup (idempotents (PartialPerm ℕ)) :=
  isInverseSubsemigroup_idempotents (PartialPerm ℕ)

/-- Negative witness on `PartialPerm ℕ`: the singleton $\{\tau_{0,1}\}$ is not an inverse
subsemigroup of $\mathcal{I}(\mathbb{N})$, as it is not closed under `star`. -/
theorem not_isInverseSubsemigroup_singleton_shift01 :
    ¬ IsInverseSubsemigroup ({shift01} : Set (PartialPerm ℕ)) := by
  intro h
  have hstar : star shift01 ∈ ({shift01} : Set (PartialPerm ℕ)) := h.star_mem rfl
  rw [Set.mem_singleton_iff, star_shift01] at hstar
  exact shift01_ne_shift10 hstar.symm

/-- On `PartialPerm ℕ`, the domain of `shift01` is `{0}` and its range is `{1}`. -/
theorem dom_shift01_and_ran_shift01 :
    shift01.dom = {0} ∧ shift01.ran = {1} := by
  refine ⟨Set.ext fun x ↦ ?_, Set.ext fun y ↦ ?_⟩
  · simp only [mem_dom_iff, toPEquiv_shift01, PEquiv.mem_single_iff, Set.mem_singleton_iff,
      exists_and_left, exists_eq, and_true]
  · simp only [mem_ran_iff, toPEquiv_shift01, PEquiv.mem_single_iff, Set.mem_singleton_iff,
      exists_and_right, exists_eq, true_and]

/-- `PartialPerm ℕ` is not bisimple: `partialId ∅` and `id0` are idempotents that are not
$\mathcal{D}$-related. -/
theorem not_isBisimple_partialPerm_nat : ¬ Semigroup.IsBisimple (PartialPerm ℕ) := by
  rw [isBisimple_iff_forall_idempotent]
  intro h
  obtain ⟨a, ha0, ha1⟩ :=
    h (partialId ∅) (partialId_mem_idempotents ∅) id0 id0_mem_idempotents
  have hdom : a.dom = ∅ := by
    rw [mul_star_self_eq_partialId_dom, partialId_inj] at ha0
    exact ha0
  have hran : a.ran = {0} := by
    have h0 : id0 = partialId {0} := ext_mem_iff fun x y ↦ by
      simp only [toPEquiv_id0, PEquiv.mem_single_iff, mem_toPEquiv_partialId_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, hx.trans hy.symm⟩,
        fun ⟨hx, hxy⟩ ↦ ⟨hx, hxy.symm.trans hx⟩⟩
    rw [star_mul_self_eq_partialId_ran, h0, partialId_inj] at ha1
    exact ha1
  have h0_mem : (0 : ℕ) ∈ a.ran := by rw [hran]; rfl
  obtain ⟨x, hx⟩ := mem_ran_iff.mp h0_mem
  have hx_dom : x ∈ a.dom := mem_dom_iff.mpr ⟨0, hx⟩
  rw [hdom] at hx_dom
  exact hx_dom

/-- Positive witness on `PartialPerm ℕ`: the minimum group congruence
`minGroupCon (PartialPerm ℕ)` is a group congruence. -/
theorem isGroupCongruence_minGroupCon_partialPerm_nat :
    (minGroupCon (PartialPerm ℕ)).IsGroupCongruence :=
  isGroupCongruence_iff_minGroupCon_le.mpr le_rfl

/-- Negative witness on `PartialPerm ℕ`: the equality congruence `⊥` on `PartialPerm ℕ` is not
a group congruence (since `id0 ≠ id1` are distinct idempotents). -/
theorem not_isGroupCongruence_bot_partialPerm_nat :
    ¬ (⊥ : Con (PartialPerm ℕ)).IsGroupCongruence := by
  rw [isGroupCongruence_iff_forall_idempotent_rel]
  intro h
  exact id0_ne_id1 (h id0 id0_mem_idempotents id1 id1_mem_idempotents)

end NontrivialWitnesses

end InverseSemigroup
