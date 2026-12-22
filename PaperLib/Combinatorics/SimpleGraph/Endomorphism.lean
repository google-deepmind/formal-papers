module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Graph Endomorphism Monoids

This module develops the five canonical endomorphism submonoids of a simple graph
`G : SimpleGraph V` inside the diagram-order transformation monoid `(Function.End V)ᵐᵒᵖ`,
where multiplication satisfies `((α * β).unop) x = β.unop (α.unop x)`:

1. **Five endomorphism monoids**: `SimpleGraph.endMonoid`, `SimpleGraph.weakEndMonoid`,
   `SimpleGraph.strongEndMonoid`, `SimpleGraph.strongWeakEndMonoid`, and
   `SimpleGraph.autSubmonoid`, together with `_def` unfoldings, membership iff lemmas,
   extensionality and evaluation helpers, injective reductions, and constant-map memberships.
2. **Inclusion lattice**: the full hierarchy linking `autSubmonoid`, `strongEndMonoid`,
   `endMonoid`, `strongWeakEndMonoid`, and `weakEndMonoid`, the intersection identity
   `G.endMonoid ⊓ G.strongWeakEndMonoid = G.strongEndMonoid`, and unit characterizations.
3. **Bridges to Mathlib morphisms**: `SimpleGraph.endMonoidEquivHom`,
   `SimpleGraph.endMonoidMulEquivHomOp`, the zero-diamond `Group G.autSubmonoid` instance,
   `SimpleGraph.autSubmonoidEquivIso`, `SimpleGraph.autSubmonoidMulEquivIsoOp`, and the
   permutation-subgroup realization `SimpleGraph.autSubgroup`.
4. **Finite-graph bijectivity theorem**: for `[Finite V]`, every bijective weak endomorphism or
   endomorphism belongs to `G.autSubmonoid`
   (`SimpleGraph.bijective_mem_weakEndMonoid_iff_mem_autSubmonoid`,
   `SimpleGraph.bijective_mem_endMonoid_iff_mem_autSubmonoid`), plus injective and surjective
   corollaries.
5. **Isomorphism transport**: conjugation `MulEquiv`s `SimpleGraph.Iso.endMonoidMulEquiv`,
   `SimpleGraph.Iso.weakEndMonoidMulEquiv`, `SimpleGraph.Iso.strongEndMonoidMulEquiv`,
   `SimpleGraph.Iso.strongWeakEndMonoidMulEquiv`, `SimpleGraph.Iso.autSubmonoidMulEquiv`, and
   `SimpleGraph.Iso.autSubgroupMulEquiv` for any `e : G ≃g H`.
6. **Sharpness and separation witnesses**:
   - on `starGraph (0 : Fin 3)`: strict chain
     `autSubmonoid < strongEndMonoid = endMonoid < strongWeakEndMonoid < weakEndMonoid`;
   - on `pathGraph 4`: `strongEndMonoid < endMonoid` and incomparability
     `endMonoid ≠ strongWeakEndMonoid`;
   - on the infinite integer ray graph `SimpleGraph.intRayGraph` on `ℤ`: an explicit bijective
     endomorphism `SimpleGraph.intRayShiftEndOp` that is not an automorphism, proving sharpness of
     `[Finite V]`.

## Main declarations

- `SimpleGraph.endOp_one_apply`, `SimpleGraph.endOp_mul_apply`, `SimpleGraph.endOp_pow_apply`,
  `SimpleGraph.endOp_ext`.
- `SimpleGraph.endMonoid`, `SimpleGraph.weakEndMonoid`, `SimpleGraph.strongEndMonoid`,
  `SimpleGraph.strongWeakEndMonoid`, `SimpleGraph.autSubmonoid` (with `_def`, `mem_*_iff`,
  and `*_ext`).
- `SimpleGraph.mem_weakEndMonoid_iff_mem_endMonoid_of_injective`,
  `SimpleGraph.mem_strongWeakEndMonoid_iff_mem_strongEndMonoid_of_injective`,
  `SimpleGraph.const_mem_strongWeakEndMonoid`, `SimpleGraph.const_mem_weakEndMonoid`,
  `SimpleGraph.const_mem_endMonoid_iff`.
- `SimpleGraph.autSubmonoid_le_strongEndMonoid`, `SimpleGraph.strongEndMonoid_le_endMonoid`,
  `SimpleGraph.strongEndMonoid_le_strongWeakEndMonoid`, `SimpleGraph.endMonoid_le_weakEndMonoid`,
  `SimpleGraph.strongWeakEndMonoid_le_weakEndMonoid`,
  `SimpleGraph.endMonoid_inf_strongWeakEndMonoid_eq_strongEndMonoid`,
  `SimpleGraph.isUnit_endOp_iff_bijective`,
  `SimpleGraph.strongEndMonoid_inf_isUnit_eq_autSubmonoid`.
- `SimpleGraph.endMonoidEquivHom`, `SimpleGraph.endMonoidEquivHom_mul`,
  `SimpleGraph.endMonoidMulEquivHomOp`, `SimpleGraph.instGroupAutSubmonoid`,
  `SimpleGraph.autSubmonoidEquivIso`, `SimpleGraph.autSubmonoidEquivIso_mul`,
  `SimpleGraph.autSubmonoidEquivIso_inv`, `SimpleGraph.autSubmonoidMulEquivIsoOp`,
  `SimpleGraph.autSubgroup`, `SimpleGraph.autSubgroupMulEquivAutSubmonoid`,
  `SimpleGraph.autSubgroupEquivIso`, `SimpleGraph.autSubgroupMulEquivIsoOp`,
  `SimpleGraph.isUnit_endMonoid_iff_mem_autSubmonoid`,
  `SimpleGraph.isUnit_weakEndMonoid_iff_mem_autSubmonoid`.
- `SimpleGraph.bijective_mem_strongEndMonoid_iff_mem_autSubmonoid`,
  `SimpleGraph.bijective_mem_strongWeakEndMonoid_iff_mem_autSubmonoid`,
  `SimpleGraph.bijective_mem_endMonoid_iff_mem_autSubmonoid`,
  `SimpleGraph.bijective_mem_weakEndMonoid_iff_mem_autSubmonoid`,
  `SimpleGraph.injective_mem_endMonoid_iff_mem_autSubmonoid`,
  `SimpleGraph.surjective_mem_endMonoid_iff_mem_autSubmonoid`.
- `SimpleGraph.Iso.endMonoidMulEquiv`, `SimpleGraph.Iso.weakEndMonoidMulEquiv`,
  `SimpleGraph.Iso.strongEndMonoidMulEquiv`, `SimpleGraph.Iso.strongWeakEndMonoidMulEquiv`,
  `SimpleGraph.Iso.autSubmonoidMulEquiv`, `SimpleGraph.Iso.autSubgroupMulEquiv`.
- `SimpleGraph.nontrivial_autSubmonoid_starGraph_fin3`,
  `SimpleGraph.starGraph_fin3_autSubmonoid_lt_strongEndMonoid`,
  `SimpleGraph.starGraph_fin3_strongEndMonoid_eq_endMonoid`,
  `SimpleGraph.starGraph_fin3_endMonoid_lt_strongWeakEndMonoid`,
  `SimpleGraph.starGraph_fin3_strongWeakEndMonoid_lt_weakEndMonoid`,
  `SimpleGraph.nontrivial_autSubmonoid_pathGraph_fin4`,
  `SimpleGraph.pathGraph_fin4_strongEndMonoid_lt_endMonoid`,
  `SimpleGraph.pathGraph_fin4_not_endMonoid_le_strongWeakEndMonoid`,
  `SimpleGraph.pathGraph_fin4_not_strongWeakEndMonoid_le_endMonoid`,
  `SimpleGraph.pathGraph_fin4_endMonoid_ne_strongWeakEndMonoid`,
  `SimpleGraph.intRayGraph`, `SimpleGraph.intRayShiftEndOp`,
  `SimpleGraph.intRayShiftEndOp_bijective`, `SimpleGraph.intRayShiftEndOp_mem_endMonoid`,
  `SimpleGraph.intRayShiftEndOp_mem_weakEndMonoid`,
  `SimpleGraph.intRayShiftEndOp_notMem_strongEndMonoid`,
  `SimpleGraph.intRayShiftEndOp_notMem_autSubmonoid`.

## References

* Vitor H. Fernandes, Jörg Koppitz, Tiwadee Musunthia, *Presentations for monoids of
  endomorphisms of a star graph*, arXiv:2501.00222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Five Graph Endomorphism Submonoids -/

section EndomorphismMonoids

variable {V : Type*}

/-- Evaluation of the identity in `(Function.End V)ᵐᵒᵖ` at a point. -/
theorem endOp_one_apply (v : V) : ((1 : (Function.End V)ᵐᵒᵖ).unop) v = v := rfl

/-- Evaluation of a product in `(Function.End V)ᵐᵒᵖ` follows left-to-right composition
`((α * β).unop) v = β.unop (α.unop v)`. -/
theorem endOp_mul_apply (α β : (Function.End V)ᵐᵒᵖ) (v : V) :
    ((α * β).unop) v = β.unop (α.unop v) := rfl

/-- Evaluation of a natural power in `(Function.End V)ᵐᵒᵖ` equals iteration of `α.unop`. -/
theorem endOp_pow_apply (α : (Function.End V)ᵐᵒᵖ) (n : ℕ) (v : V) :
    ((α ^ n).unop) v = α.unop^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, endOp_mul_apply, ih]
    exact (Function.iterate_succ_apply' (α.unop : V → V) n v).symm

/-- Pointwise extensionality for elements of `(Function.End V)ᵐᵒᵖ`. -/
theorem endOp_ext {α β : (Function.End V)ᵐᵒᵖ} (h : ∀ v : V, α.unop v = β.unop v) : α = β :=
  MulOpposite.unop_injective (funext h)

/-- The **endomorphism monoid** of a simple graph `G`, consisting of self-maps of `V` preserving
adjacency, realized in `(Function.End V)ᵐᵒᵖ` with left-to-right composition. -/
def endMonoid (G : SimpleGraph V) : Submonoid (Function.End V)ᵐᵒᵖ where
  carrier := {α : (Function.End V)ᵐᵒᵖ | ∀ u v, G.Adj u v → G.Adj (α.unop u) (α.unop v)}
  one_mem' _ _ h := h
  mul_mem' hα hβ u v huv := hβ _ _ (hα u v huv)

/-- Definitional carrier formula for `SimpleGraph.endMonoid`. -/
theorem endMonoid_def (G : SimpleGraph V) :
    (G.endMonoid : Set (Function.End V)ᵐᵒᵖ) =
      {α : (Function.End V)ᵐᵒᵖ | ∀ u v, G.Adj u v → G.Adj (α.unop u) (α.unop v)} :=
  rfl

/-- Membership characterization for `SimpleGraph.endMonoid`. -/
theorem mem_endMonoid_iff {G : SimpleGraph V} {α : (Function.End V)ᵐᵒᵖ} :
    α ∈ G.endMonoid ↔ ∀ u v, G.Adj u v → G.Adj (α.unop u) (α.unop v) :=
  Iff.rfl

/-- Pointwise extensionality for elements of `G.endMonoid`. -/
theorem endMonoid_ext {G : SimpleGraph V} {α β : G.endMonoid}
    (h : ∀ v : V, α.val.unop v = β.val.unop v) : α = β :=
  Subtype.ext (endOp_ext h)

/-- The **weak endomorphism monoid** of a simple graph `G`, consisting of self-maps of `V`
preserving adjacency whenever the endpoints have distinct images. -/
def weakEndMonoid (G : SimpleGraph V) : Submonoid (Function.End V)ᵐᵒᵖ where
  carrier :=
    {α : (Function.End V)ᵐᵒᵖ |
      ∀ u v, G.Adj u v → α.unop u ≠ α.unop v → G.Adj (α.unop u) (α.unop v)}
  one_mem' _ _ h _ := h
  mul_mem' {_ β} hα hβ u v huv hne :=
    hβ _ _ (hα u v huv fun heq ↦ hne (congrArg (β.unop : V → V) heq)) hne

/-- Definitional carrier formula for `SimpleGraph.weakEndMonoid`. -/
theorem weakEndMonoid_def (G : SimpleGraph V) :
    (G.weakEndMonoid : Set (Function.End V)ᵐᵒᵖ) =
      {α : (Function.End V)ᵐᵒᵖ |
        ∀ u v, G.Adj u v → α.unop u ≠ α.unop v → G.Adj (α.unop u) (α.unop v)} :=
  rfl

/-- Membership characterization for `SimpleGraph.weakEndMonoid`. -/
theorem mem_weakEndMonoid_iff {G : SimpleGraph V} {α : (Function.End V)ᵐᵒᵖ} :
    α ∈ G.weakEndMonoid ↔
      ∀ u v, G.Adj u v → α.unop u ≠ α.unop v → G.Adj (α.unop u) (α.unop v) :=
  Iff.rfl

/-- Pointwise extensionality for elements of `G.weakEndMonoid`. -/
theorem weakEndMonoid_ext {G : SimpleGraph V} {α β : G.weakEndMonoid}
    (h : ∀ v : V, α.val.unop v = β.val.unop v) : α = β :=
  Subtype.ext (endOp_ext h)

/-- The **strong endomorphism monoid** of a simple graph `G`, consisting of self-maps of `V`
both preserving and reflecting adjacency. -/
def strongEndMonoid (G : SimpleGraph V) : Submonoid (Function.End V)ᵐᵒᵖ where
  carrier := {α : (Function.End V)ᵐᵒᵖ | ∀ u v, G.Adj u v ↔ G.Adj (α.unop u) (α.unop v)}
  one_mem' _ _ := Iff.rfl
  mul_mem' hα hβ u v := (hα u v).trans (hβ _ _)

/-- Definitional carrier formula for `SimpleGraph.strongEndMonoid`. -/
theorem strongEndMonoid_def (G : SimpleGraph V) :
    (G.strongEndMonoid : Set (Function.End V)ᵐᵒᵖ) =
      {α : (Function.End V)ᵐᵒᵖ | ∀ u v, G.Adj u v ↔ G.Adj (α.unop u) (α.unop v)} :=
  rfl

/-- Membership characterization for `SimpleGraph.strongEndMonoid`. -/
theorem mem_strongEndMonoid_iff {G : SimpleGraph V} {α : (Function.End V)ᵐᵒᵖ} :
    α ∈ G.strongEndMonoid ↔ ∀ u v, G.Adj u v ↔ G.Adj (α.unop u) (α.unop v) :=
  Iff.rfl

/-- Pointwise extensionality for elements of `G.strongEndMonoid`. -/
theorem strongEndMonoid_ext {G : SimpleGraph V} {α β : G.strongEndMonoid}
    (h : ∀ v : V, α.val.unop v = β.val.unop v) : α = β :=
  Subtype.ext (endOp_ext h)

/-- The **strong-weak endomorphism monoid** of a simple graph `G`, consisting of self-maps of `V`
satisfying `(G.Adj u v ∧ α.unop u ≠ α.unop v) ↔ G.Adj (α.unop u) (α.unop v)`. -/
def strongWeakEndMonoid (G : SimpleGraph V) : Submonoid (Function.End V)ᵐᵒᵖ where
  carrier :=
    {α : (Function.End V)ᵐᵒᵖ |
      ∀ u v, (G.Adj u v ∧ α.unop u ≠ α.unop v) ↔ G.Adj (α.unop u) (α.unop v)}
  one_mem' _ _ := ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne⟩⟩
  mul_mem' {α β} hα hβ u v := by
    refine ⟨fun ⟨huv, hne⟩ ↦ ?_, fun hadj ↦ ?_⟩
    · have hα_ne : α.unop u ≠ α.unop v := fun heq ↦ hne (congrArg (β.unop : V → V) heq)
      exact (hβ _ _).mp ⟨(hα u v).mp ⟨huv, hα_ne⟩, hne⟩
    · obtain ⟨hmid, hne⟩ := (hβ _ _).mpr hadj
      exact ⟨((hα u v).mpr hmid).1, hne⟩

/-- Definitional carrier formula for `SimpleGraph.strongWeakEndMonoid`. -/
theorem strongWeakEndMonoid_def (G : SimpleGraph V) :
    (G.strongWeakEndMonoid : Set (Function.End V)ᵐᵒᵖ) =
      {α : (Function.End V)ᵐᵒᵖ |
        ∀ u v, (G.Adj u v ∧ α.unop u ≠ α.unop v) ↔ G.Adj (α.unop u) (α.unop v)} :=
  rfl

/-- Membership characterization for `SimpleGraph.strongWeakEndMonoid`. -/
theorem mem_strongWeakEndMonoid_iff {G : SimpleGraph V} {α : (Function.End V)ᵐᵒᵖ} :
    α ∈ G.strongWeakEndMonoid ↔
      ∀ u v, (G.Adj u v ∧ α.unop u ≠ α.unop v) ↔ G.Adj (α.unop u) (α.unop v) :=
  Iff.rfl

/-- Pointwise extensionality for elements of `G.strongWeakEndMonoid`. -/
theorem strongWeakEndMonoid_ext {G : SimpleGraph V} {α β : G.strongWeakEndMonoid}
    (h : ∀ v : V, α.val.unop v = β.val.unop v) : α = β :=
  Subtype.ext (endOp_ext h)

/-- The **automorphism submonoid** of a simple graph `G` inside `(Function.End V)ᵐᵒᵖ`, consisting
of bijective strong endomorphisms. -/
def autSubmonoid (G : SimpleGraph V) : Submonoid (Function.End V)ᵐᵒᵖ where
  carrier :=
    {α : (Function.End V)ᵐᵒᵖ |
      Function.Bijective α.unop ∧ ∀ u v, G.Adj u v ↔ G.Adj (α.unop u) (α.unop v)}
  one_mem' := ⟨Function.bijective_id, fun _ _ ↦ Iff.rfl⟩
  mul_mem' hα hβ := ⟨hβ.1.comp hα.1, fun u v ↦ (hα.2 u v).trans (hβ.2 _ _)⟩

/-- Definitional carrier formula for `SimpleGraph.autSubmonoid`. -/
theorem autSubmonoid_def (G : SimpleGraph V) :
    (G.autSubmonoid : Set (Function.End V)ᵐᵒᵖ) =
      {α : (Function.End V)ᵐᵒᵖ |
        Function.Bijective α.unop ∧ ∀ u v, G.Adj u v ↔ G.Adj (α.unop u) (α.unop v)} :=
  rfl

/-- Membership characterization for `SimpleGraph.autSubmonoid`. -/
theorem mem_autSubmonoid_iff {G : SimpleGraph V} {α : (Function.End V)ᵐᵒᵖ} :
    α ∈ G.autSubmonoid ↔
      Function.Bijective α.unop ∧ ∀ u v, G.Adj u v ↔ G.Adj (α.unop u) (α.unop v) :=
  Iff.rfl

/-- Pointwise extensionality for elements of `G.autSubmonoid`. -/
theorem autSubmonoid_ext {G : SimpleGraph V} {α β : G.autSubmonoid}
    (h : ∀ v : V, α.val.unop v = β.val.unop v) : α = β :=
  Subtype.ext (endOp_ext h)

/-- For an injective self-map, weak endomorphisms coincide with endomorphisms. -/
theorem mem_weakEndMonoid_iff_mem_endMonoid_of_injective {G : SimpleGraph V}
    {α : (Function.End V)ᵐᵒᵖ} (hinj : Function.Injective α.unop) :
    α ∈ G.weakEndMonoid ↔ α ∈ G.endMonoid :=
  ⟨fun h u v huv ↦ h u v huv (hinj.ne huv.ne), fun h u v huv _ ↦ h u v huv⟩

/-- For an injective self-map, strong-weak endomorphisms coincide with strong endomorphisms. -/
theorem mem_strongWeakEndMonoid_iff_mem_strongEndMonoid_of_injective {G : SimpleGraph V}
    {α : (Function.End V)ᵐᵒᵖ} (hinj : Function.Injective α.unop) :
    α ∈ G.strongWeakEndMonoid ↔ α ∈ G.strongEndMonoid :=
  ⟨fun h u v ↦ ⟨fun huv ↦ (h u v).mp ⟨huv, hinj.ne huv.ne⟩, fun huv ↦ ((h u v).mpr huv).1⟩,
    fun h u v ↦ ⟨fun huv ↦ (h u v).mp huv.1, fun huv ↦ ⟨(h u v).mpr huv, huv.ne⟩⟩⟩

/-- Every constant self-map lies in `G.strongWeakEndMonoid`. -/
theorem const_mem_strongWeakEndMonoid (G : SimpleGraph V) (v₀ : V) :
    MulOpposite.op (fun _ : V ↦ v₀) ∈ G.strongWeakEndMonoid := fun _ _ ↦
  ⟨fun ⟨_, hne⟩ ↦ absurd rfl hne, fun hadj ↦ absurd hadj (G.loopless.irrefl v₀)⟩

/-- Every constant self-map lies in `G.weakEndMonoid`. -/
theorem const_mem_weakEndMonoid (G : SimpleGraph V) (v₀ : V) :
    MulOpposite.op (fun _ : V ↦ v₀) ∈ G.weakEndMonoid := by
  intro u v _ hne
  exact absurd rfl hne

/-- A constant self-map lies in `G.endMonoid` if and only if `G` is edgeless (`G = ⊥`). -/
theorem const_mem_endMonoid_iff (G : SimpleGraph V) (v₀ : V) :
    MulOpposite.op (fun _ : V ↦ v₀) ∈ G.endMonoid ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    simp only [bot_adj, iff_false]
    intro huv
    exact G.loopless.irrefl v₀ (h u v huv)
  · subst h
    intro u v huv
    simp at huv

end EndomorphismMonoids

/-! ### 2. Lattice Inclusions and Unit Characterizations -/

section LatticeInclusions

variable {V : Type*} (G : SimpleGraph V)

/-- Every graph automorphism is a strong endomorphism. -/
theorem autSubmonoid_le_strongEndMonoid : G.autSubmonoid ≤ G.strongEndMonoid :=
  fun _ h ↦ h.2

/-- Every strong endomorphism is an endomorphism. -/
theorem strongEndMonoid_le_endMonoid : G.strongEndMonoid ≤ G.endMonoid :=
  fun _ h u v huv ↦ (h u v).mp huv

/-- Every strong endomorphism is a strong-weak endomorphism. -/
theorem strongEndMonoid_le_strongWeakEndMonoid : G.strongEndMonoid ≤ G.strongWeakEndMonoid :=
  fun _ h u v ↦ ⟨fun huv ↦ (h u v).mp huv.1, fun huv ↦ ⟨(h u v).mpr huv, huv.ne⟩⟩

/-- Every endomorphism is a weak endomorphism. -/
theorem endMonoid_le_weakEndMonoid : G.endMonoid ≤ G.weakEndMonoid :=
  fun _ h u v huv _ ↦ h u v huv

/-- Every strong-weak endomorphism is a weak endomorphism. -/
theorem strongWeakEndMonoid_le_weakEndMonoid : G.strongWeakEndMonoid ≤ G.weakEndMonoid :=
  fun _ h u v huv hne ↦ (h u v).mp ⟨huv, hne⟩

/-- Every graph automorphism is an endomorphism. -/
theorem autSubmonoid_le_endMonoid : G.autSubmonoid ≤ G.endMonoid :=
  (autSubmonoid_le_strongEndMonoid G).trans (strongEndMonoid_le_endMonoid G)

/-- Every graph automorphism is a strong-weak endomorphism. -/
theorem autSubmonoid_le_strongWeakEndMonoid : G.autSubmonoid ≤ G.strongWeakEndMonoid :=
  (autSubmonoid_le_strongEndMonoid G).trans (strongEndMonoid_le_strongWeakEndMonoid G)

/-- Every graph automorphism is a weak endomorphism. -/
theorem autSubmonoid_le_weakEndMonoid : G.autSubmonoid ≤ G.weakEndMonoid :=
  (autSubmonoid_le_endMonoid G).trans (endMonoid_le_weakEndMonoid G)

/-- The strong endomorphisms are precisely the endomorphisms that are also strong-weak
endomorphisms: `G.endMonoid ⊓ G.strongWeakEndMonoid = G.strongEndMonoid`. -/
theorem endMonoid_inf_strongWeakEndMonoid_eq_strongEndMonoid :
    G.endMonoid ⊓ G.strongWeakEndMonoid = G.strongEndMonoid := by
  refine le_antisymm ?_ (le_inf (strongEndMonoid_le_endMonoid G)
    (strongEndMonoid_le_strongWeakEndMonoid G))
  rintro α ⟨hend, hsw⟩ u v
  exact ⟨fun huv ↦ hend u v huv, fun huv ↦ ((hsw u v).mpr huv).1⟩

/-- An element of `(Function.End V)ᵐᵒᵖ` is a unit if and only if its underlying function is
bijective. -/
theorem isUnit_endOp_iff_bijective {α : (Function.End V)ᵐᵒᵖ} :
    IsUnit α ↔ Function.Bijective α.unop := by
  rw [isUnit_iff_exists, Function.bijective_iff_has_inverse (f := (α.unop : V → V))]
  constructor
  · rintro ⟨β, hαβ, hβα⟩
    refine ⟨β.unop, fun v ↦ ?_, fun v ↦ ?_⟩
    · exact congrFun (congrArg MulOpposite.unop hαβ) v
    · exact congrFun (congrArg MulOpposite.unop hβα) v
  · rintro ⟨g, hleft, hright⟩
    refine ⟨MulOpposite.op g, endOp_ext fun v ↦ hleft v, endOp_ext fun v ↦ hright v⟩

/-- Intersecting `G.strongEndMonoid` with the unit submonoid of `(Function.End V)ᵐᵒᵖ` recovers
`G.autSubmonoid`. -/
theorem strongEndMonoid_inf_isUnit_eq_autSubmonoid :
    G.strongEndMonoid ⊓ IsUnit.submonoid (Function.End V)ᵐᵒᵖ = G.autSubmonoid := by
  ext α
  rw [Submonoid.mem_inf, mem_strongEndMonoid_iff, IsUnit.mem_submonoid_iff,
    isUnit_endOp_iff_bijective, mem_autSubmonoid_iff, and_comm]

end LatticeInclusions

/-! ### 3. Bridges to `SimpleGraph.Hom`, `SimpleGraph.Iso`, and Automorphism Groups -/

section MorphismBridges

variable {V : Type*} (G : SimpleGraph V)

/-- Equivalence between `G.endMonoid` and Mathlib's graph homomorphism type `G →g G`. -/
def endMonoidEquivHom : G.endMonoid ≃ (G →g G) where
  toFun α := ⟨α.val.unop, fun h ↦ α.property _ _ h⟩
  invFun f := ⟨MulOpposite.op (f : V → V), fun _ _ h ↦ f.map_adj h⟩
  left_inv _ := Subtype.ext (MulOpposite.op_unop _)
  right_inv _ := RelHom.ext fun _ ↦ rfl

/-- Definitional unfolding of `SimpleGraph.endMonoidEquivHom`. -/
theorem endMonoidEquivHom_def (α : G.endMonoid) :
    (endMonoidEquivHom G α : V → V) = α.val.unop :=
  rfl

/-- Pointwise evaluation of `SimpleGraph.endMonoidEquivHom`. -/
@[simp, grind =]
theorem endMonoidEquivHom_apply (α : G.endMonoid) (v : V) :
    endMonoidEquivHom G α v = α.val.unop v :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.endMonoidEquivHom G).symm`. -/
@[simp, grind =]
theorem endMonoidEquivHom_symm_apply (f : G →g G) (v : V) :
    (((endMonoidEquivHom G).symm f : G.endMonoid) : (Function.End V)ᵐᵒᵖ).unop v = f v :=
  rfl

/-- `SimpleGraph.endMonoidEquivHom` sends the identity endomorphism to `SimpleGraph.Hom.id`. -/
@[simp]
theorem endMonoidEquivHom_one : endMonoidEquivHom G 1 = Hom.id :=
  rfl

/-- `SimpleGraph.endMonoidEquivHom` translates left-to-right multiplication in `G.endMonoid` into
diagram-order composition `(endMonoidEquivHom G β).comp (endMonoidEquivHom G α)`. -/
theorem endMonoidEquivHom_mul (α β : G.endMonoid) :
    endMonoidEquivHom G (α * β) = (endMonoidEquivHom G β).comp (endMonoidEquivHom G α) :=
  rfl

/-- Multiplicative isomorphism `G.endMonoid ≃* (G →g G)ᵐᵒᵖ` matching diagram-order
composition. -/
def endMonoidMulEquivHomOp : G.endMonoid ≃* (G →g G)ᵐᵒᵖ where
  toFun α := MulOpposite.op (endMonoidEquivHom G α)
  invFun f := (endMonoidEquivHom G).symm f.unop
  left_inv α := (endMonoidEquivHom G).left_inv α
  right_inv f := MulOpposite.unop_injective ((endMonoidEquivHom G).right_inv f.unop)
  map_mul' _ _ := rfl

/-- Pointwise evaluation of `SimpleGraph.endMonoidMulEquivHomOp`. -/
@[simp, grind =]
theorem endMonoidMulEquivHomOp_apply (α : G.endMonoid) (v : V) :
    (endMonoidMulEquivHomOp G α).unop v = α.val.unop v :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.endMonoidMulEquivHomOp G).symm`. -/
@[simp, grind =]
theorem endMonoidMulEquivHomOp_symm_apply (f : (G →g G)ᵐᵒᵖ) (v : V) :
    (((endMonoidMulEquivHomOp G).symm f : G.endMonoid) : (Function.End V)ᵐᵒᵖ).unop v =
      f.unop v :=
  rfl

/-- Group structure on `G.autSubmonoid`, extending `Submonoid.toMonoid G.autSubmonoid` without
typeclass diamonds. -/
noncomputable instance instGroupAutSubmonoid : Group G.autSubmonoid where
  __ := Submonoid.toMonoid G.autSubmonoid
  inv α :=
    let e : V ≃ V := Equiv.ofBijective α.val.unop α.property.1
    ⟨MulOpposite.op (e.symm : V → V), e.symm.bijective, fun u v ↦ by
      have h := α.property.2 (e.symm u) (e.symm v)
      have hu : α.val.unop (e.symm u) = u := e.apply_symm_apply u
      have hv : α.val.unop (e.symm v) = v := e.apply_symm_apply v
      rw [hu, hv] at h
      exact h.symm⟩
  inv_mul_cancel α :=
    autSubmonoid_ext fun v ↦ Equiv.apply_symm_apply (Equiv.ofBijective α.val.unop α.property.1) v

/-- Left inverse evaluation for elements of `G.autSubmonoid`. -/
@[simp, grind =]
theorem autSubmonoid_inv_apply (α : G.autSubmonoid) (v : V) :
    ((α⁻¹ : G.autSubmonoid) : (Function.End V)ᵐᵒᵖ).unop (α.val.unop v) = v := by
  change (Equiv.ofBijective α.val.unop α.property.1).symm
    (Equiv.ofBijective α.val.unop α.property.1 v) = v
  exact Equiv.symm_apply_apply _ _

/-- Right inverse evaluation for elements of `G.autSubmonoid`. -/
@[simp, grind =]
theorem autSubmonoid_apply_inv (α : G.autSubmonoid) (v : V) :
    α.val.unop (((α⁻¹ : G.autSubmonoid) : (Function.End V)ᵐᵒᵖ).unop v) = v := by
  change (Equiv.ofBijective α.val.unop α.property.1)
    ((Equiv.ofBijective α.val.unop α.property.1).symm v) = v
  exact Equiv.apply_symm_apply _ _

/-- Equivalence between `G.autSubmonoid` and Mathlib's graph automorphism group `G ≃g G`. -/
noncomputable def autSubmonoidEquivIso : G.autSubmonoid ≃ (G ≃g G) where
  toFun α :=
    { toEquiv := Equiv.ofBijective α.val.unop α.property.1
      map_rel_iff' := fun {u v} ↦ (α.property.2 u v).symm }
  invFun e := ⟨MulOpposite.op (e : V → V), e.bijective, fun _ _ ↦ e.map_adj_iff.symm⟩
  left_inv _ := autSubmonoid_ext fun _ ↦ rfl
  right_inv _ := RelIso.ext fun _ ↦ rfl

/-- Definitional unfolding of `SimpleGraph.autSubmonoidEquivIso`. -/
theorem autSubmonoidEquivIso_def (α : G.autSubmonoid) :
    (autSubmonoidEquivIso G α : V → V) = α.val.unop :=
  rfl

/-- Pointwise evaluation of `SimpleGraph.autSubmonoidEquivIso`. -/
@[simp, grind =]
theorem autSubmonoidEquivIso_apply (α : G.autSubmonoid) (v : V) :
    autSubmonoidEquivIso G α v = α.val.unop v :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.autSubmonoidEquivIso G).symm`. -/
@[simp, grind =]
theorem autSubmonoidEquivIso_symm_apply (e : G ≃g G) (v : V) :
    (((autSubmonoidEquivIso G).symm e : G.autSubmonoid) : (Function.End V)ᵐᵒᵖ).unop v = e v :=
  rfl

/-- `SimpleGraph.autSubmonoidEquivIso` sends the identity to `SimpleGraph.Iso.refl`. -/
@[simp]
theorem autSubmonoidEquivIso_one : autSubmonoidEquivIso G 1 = Iso.refl :=
  RelIso.ext fun _ ↦ rfl

/-- `SimpleGraph.autSubmonoidEquivIso` turns multiplication in `G.autSubmonoid` into
diagram-order `RelIso.trans`. -/
theorem autSubmonoidEquivIso_mul (α β : G.autSubmonoid) :
    autSubmonoidEquivIso G (α * β) =
      (autSubmonoidEquivIso G α).trans (autSubmonoidEquivIso G β) :=
  RelIso.ext fun _ ↦ rfl

/-- `SimpleGraph.autSubmonoidEquivIso` sends inverses in `G.autSubmonoid` to inverse
isomorphisms. -/
theorem autSubmonoidEquivIso_inv (α : G.autSubmonoid) :
    autSubmonoidEquivIso G α⁻¹ = (autSubmonoidEquivIso G α).symm := by
  ext v
  apply α.property.1.injective
  have h1 : α.val.unop (autSubmonoidEquivIso G α⁻¹ v) = v := autSubmonoid_apply_inv G α v
  have h2 : α.val.unop ((autSubmonoidEquivIso G α).symm v) = v :=
    (autSubmonoidEquivIso G α).apply_symm_apply v
  exact h1.trans h2.symm

/-- Multiplicative isomorphism `G.autSubmonoid ≃* (G ≃g G)ᵐᵒᵖ`. -/
noncomputable def autSubmonoidMulEquivIsoOp : G.autSubmonoid ≃* (G ≃g G)ᵐᵒᵖ where
  toFun α := MulOpposite.op (autSubmonoidEquivIso G α)
  invFun e := (autSubmonoidEquivIso G).symm e.unop
  left_inv α := (autSubmonoidEquivIso G).left_inv α
  right_inv e := MulOpposite.unop_injective ((autSubmonoidEquivIso G).right_inv e.unop)
  map_mul' _ _ := MulOpposite.unop_injective (RelIso.ext fun _ ↦ rfl)

/-- Pointwise evaluation of `SimpleGraph.autSubmonoidMulEquivIsoOp`. -/
@[simp, grind =]
theorem autSubmonoidMulEquivIsoOp_apply (α : G.autSubmonoid) (v : V) :
    (autSubmonoidMulEquivIsoOp G α).unop v = α.val.unop v :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.autSubmonoidMulEquivIsoOp G).symm`. -/
@[simp, grind =]
theorem autSubmonoidMulEquivIsoOp_symm_apply (e : (G ≃g G)ᵐᵒᵖ) (v : V) :
    (((autSubmonoidMulEquivIsoOp G).symm e : G.autSubmonoid) : (Function.End V)ᵐᵒᵖ).unop v =
      e.unop v :=
  rfl

/-- The **automorphism subgroup** of `G` inside the opposite permutation group
`(Equiv.Perm V)ᵐᵒᵖ`, with computable group operations and left-to-right composition. -/
def autSubgroup : Subgroup (Equiv.Perm V)ᵐᵒᵖ where
  carrier := {σ : (Equiv.Perm V)ᵐᵒᵖ | ∀ u v, G.Adj u v ↔ G.Adj (σ.unop u) (σ.unop v)}
  one_mem' _ _ := Iff.rfl
  mul_mem' hσ hτ u v := (hσ u v).trans (hτ _ _)
  inv_mem' {σ} hσ u v := by
    have h := hσ (σ.unop⁻¹ u) (σ.unop⁻¹ v)
    simpa using h.symm

/-- Definitional carrier formula for `SimpleGraph.autSubgroup`. -/
theorem autSubgroup_def :
    (G.autSubgroup : Set (Equiv.Perm V)ᵐᵒᵖ) =
      {σ : (Equiv.Perm V)ᵐᵒᵖ | ∀ u v, G.Adj u v ↔ G.Adj (σ.unop u) (σ.unop v)} :=
  rfl

/-- Membership characterization for `SimpleGraph.autSubgroup`. -/
theorem mem_autSubgroup_iff {σ : (Equiv.Perm V)ᵐᵒᵖ} :
    σ ∈ G.autSubgroup ↔ ∀ u v, G.Adj u v ↔ G.Adj (σ.unop u) (σ.unop v) :=
  Iff.rfl

/-- Group isomorphism identifying `G.autSubgroup` with `G.autSubmonoid`. -/
noncomputable def autSubgroupMulEquivAutSubmonoid : G.autSubgroup ≃* G.autSubmonoid where
  toFun σ := ⟨MulOpposite.op (σ.val.unop : V → V), σ.val.unop.bijective, σ.property⟩
  invFun α :=
    ⟨MulOpposite.op (Equiv.ofBijective α.val.unop α.property.1), fun u v ↦ α.property.2 u v⟩
  left_inv _ := Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl))
  right_inv _ := autSubmonoid_ext fun _ ↦ rfl
  map_mul' _ _ := autSubmonoid_ext fun _ ↦ rfl

/-- Pointwise evaluation of `SimpleGraph.autSubgroupMulEquivAutSubmonoid`. -/
@[simp, grind =]
theorem autSubgroupMulEquivAutSubmonoid_apply (σ : G.autSubgroup) (v : V) :
    ((autSubgroupMulEquivAutSubmonoid G σ : G.autSubmonoid) : (Function.End V)ᵐᵒᵖ).unop v =
      σ.val.unop v :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.autSubgroupMulEquivAutSubmonoid G).symm`. -/
@[simp, grind =]
theorem autSubgroupMulEquivAutSubmonoid_symm_apply (α : G.autSubmonoid) (v : V) :
    ((autSubgroupMulEquivAutSubmonoid G).symm α : (Equiv.Perm V)ᵐᵒᵖ).unop v = α.val.unop v :=
  rfl

/-- Computable equivalence between `G.autSubgroup` and `G ≃g G`. -/
def autSubgroupEquivIso : G.autSubgroup ≃ (G ≃g G) where
  toFun σ := ⟨σ.val.unop, fun {u v} ↦ (σ.property u v).symm⟩
  invFun e := ⟨MulOpposite.op e.toEquiv, fun _ _ ↦ e.map_adj_iff.symm⟩
  left_inv _ := Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl))
  right_inv _ := RelIso.ext fun _ ↦ rfl

/-- Pointwise evaluation of `SimpleGraph.autSubgroupEquivIso`. -/
@[simp, grind =]
theorem autSubgroupEquivIso_apply (σ : G.autSubgroup) (v : V) :
    autSubgroupEquivIso G σ v = σ.val.unop v :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.autSubgroupEquivIso G).symm`. -/
@[simp, grind =]
theorem autSubgroupEquivIso_symm_apply (e : G ≃g G) (v : V) :
    ((autSubgroupEquivIso G).symm e : (Equiv.Perm V)ᵐᵒᵖ).unop v = e v :=
  rfl

/-- Computable group isomorphism `G.autSubgroup ≃* (G ≃g G)ᵐᵒᵖ`. -/
def autSubgroupMulEquivIsoOp : G.autSubgroup ≃* (G ≃g G)ᵐᵒᵖ where
  toFun σ := MulOpposite.op (autSubgroupEquivIso G σ)
  invFun e := (autSubgroupEquivIso G).symm e.unop
  left_inv σ := (autSubgroupEquivIso G).left_inv σ
  right_inv e := MulOpposite.unop_injective ((autSubgroupEquivIso G).right_inv e.unop)
  map_mul' _ _ := MulOpposite.unop_injective (RelIso.ext fun _ ↦ rfl)

/-- Pointwise evaluation of `SimpleGraph.autSubgroupMulEquivIsoOp`. -/
@[simp, grind =]
theorem autSubgroupMulEquivIsoOp_apply (σ : G.autSubgroup) (v : V) :
    (autSubgroupMulEquivIsoOp G σ).unop v = σ.val.unop v :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.autSubgroupMulEquivIsoOp G).symm`. -/
@[simp, grind =]
theorem autSubgroupMulEquivIsoOp_symm_apply (e : (G ≃g G)ᵐᵒᵖ) (v : V) :
    ((autSubgroupMulEquivIsoOp G).symm e : (Equiv.Perm V)ᵐᵒᵖ).unop v = e.unop v :=
  rfl

/-- The units of `G.endMonoid` are precisely the elements of `G.autSubmonoid`. -/
theorem isUnit_endMonoid_iff_mem_autSubmonoid (α : G.endMonoid) :
    IsUnit α ↔ (α : (Function.End V)ᵐᵒᵖ) ∈ G.autSubmonoid := by
  rw [isUnit_iff_exists, mem_autSubmonoid_iff]
  constructor
  · rintro ⟨β, hαβ, hβα⟩
    have hbij : Function.Bijective α.val.unop :=
      Function.bijective_iff_has_inverse.mpr
        ⟨β.val.unop, fun v ↦ congrFun (congrArg (·.val.unop) hαβ) v,
          fun v ↦ congrFun (congrArg (·.val.unop) hβα) v⟩
    refine ⟨hbij, fun u v ↦ ⟨fun huv ↦ α.property u v huv, fun huv ↦ ?_⟩⟩
    have hback := β.property _ _ huv
    have hu : β.val.unop (α.val.unop u) = u := congrFun (congrArg (·.val.unop) hαβ) u
    have hv : β.val.unop (α.val.unop v) = v := congrFun (congrArg (·.val.unop) hαβ) v
    rwa [hu, hv] at hback
  · rintro ⟨hbij, hadj⟩
    let γ : G.autSubmonoid := ⟨α.val, hbij, hadj⟩
    let β : G.endMonoid :=
      ⟨(γ⁻¹ : G.autSubmonoid).val, fun u v huv ↦ by
        rw [hadj]
        have hu : γ.val.unop ((γ⁻¹ : G.autSubmonoid).val.unop u) = u :=
          autSubmonoid_apply_inv G γ u
        have hv : γ.val.unop ((γ⁻¹ : G.autSubmonoid).val.unop v) = v :=
          autSubmonoid_apply_inv G γ v
        change G.Adj (γ.val.unop ((γ⁻¹ : G.autSubmonoid).val.unop u))
          (γ.val.unop ((γ⁻¹ : G.autSubmonoid).val.unop v))
        rwa [hu, hv]⟩
    refine ⟨β, endMonoid_ext fun v ↦ ?_, endMonoid_ext fun v ↦ ?_⟩
    · exact autSubmonoid_inv_apply G γ v
    · exact autSubmonoid_apply_inv G γ v

/-- The units of `G.weakEndMonoid` are precisely the elements of `G.autSubmonoid`. -/
theorem isUnit_weakEndMonoid_iff_mem_autSubmonoid (α : G.weakEndMonoid) :
    IsUnit α ↔ (α : (Function.End V)ᵐᵒᵖ) ∈ G.autSubmonoid := by
  rw [isUnit_iff_exists, mem_autSubmonoid_iff]
  constructor
  · rintro ⟨β, hαβ, hβα⟩
    have hbij : Function.Bijective α.val.unop :=
      Function.bijective_iff_has_inverse.mpr
        ⟨β.val.unop, fun v ↦ congrFun (congrArg (·.val.unop) hαβ) v,
          fun v ↦ congrFun (congrArg (·.val.unop) hβα) v⟩
    have hα_end : α.val ∈ G.endMonoid :=
      (mem_weakEndMonoid_iff_mem_endMonoid_of_injective hbij.injective).mp α.property
    have hβ_inj : Function.Injective β.val.unop := fun x y hxy ↦ by
      have hx : α.val.unop (β.val.unop x) = x := congrFun (congrArg (·.val.unop) hβα) x
      have hy : α.val.unop (β.val.unop y) = y := congrFun (congrArg (·.val.unop) hβα) y
      rw [← hx, ← hy, hxy]
    have hβ_end : β.val ∈ G.endMonoid :=
      (mem_weakEndMonoid_iff_mem_endMonoid_of_injective hβ_inj).mp β.property
    refine ⟨hbij, fun u v ↦ ⟨fun huv ↦ hα_end u v huv, fun huv ↦ ?_⟩⟩
    have hback := hβ_end _ _ huv
    have hu : β.val.unop (α.val.unop u) = u := congrFun (congrArg (·.val.unop) hαβ) u
    have hv : β.val.unop (α.val.unop v) = v := congrFun (congrArg (·.val.unop) hαβ) v
    rwa [hu, hv] at hback
  · rintro ⟨hbij, hadj⟩
    let γ : G.autSubmonoid := ⟨α.val, hbij, hadj⟩
    let β : G.weakEndMonoid :=
      ⟨(γ⁻¹ : G.autSubmonoid).val, autSubmonoid_le_weakEndMonoid G (γ⁻¹).property⟩
    refine ⟨β, weakEndMonoid_ext fun v ↦ ?_, weakEndMonoid_ext fun v ↦ ?_⟩
    · exact autSubmonoid_inv_apply G γ v
    · exact autSubmonoid_apply_inv G γ v

end MorphismBridges

/-! ### 4. Finite Graph Bijective Endomorphism Theorem -/

section FiniteGraphs

variable {V : Type*} (G : SimpleGraph V)

/-- On an arbitrary vertex type, a bijective strong endomorphism is an automorphism. -/
theorem bijective_mem_strongEndMonoid_iff_mem_autSubmonoid {α : (Function.End V)ᵐᵒᵖ}
    (hbij : Function.Bijective α.unop) :
    α ∈ G.strongEndMonoid ↔ α ∈ G.autSubmonoid :=
  ⟨fun h ↦ ⟨hbij, h⟩, fun h ↦ h.2⟩

/-- On an arbitrary vertex type, a bijective strong-weak endomorphism is an automorphism. -/
theorem bijective_mem_strongWeakEndMonoid_iff_mem_autSubmonoid {α : (Function.End V)ᵐᵒᵖ}
    (hbij : Function.Bijective α.unop) :
    α ∈ G.strongWeakEndMonoid ↔ α ∈ G.autSubmonoid := by
  rw [mem_strongWeakEndMonoid_iff_mem_strongEndMonoid_of_injective hbij.injective,
    bijective_mem_strongEndMonoid_iff_mem_autSubmonoid G hbij]

/-- On a finite vertex type, every bijective graph endomorphism is an automorphism. -/
theorem bijective_mem_endMonoid_iff_mem_autSubmonoid [Finite V] {α : (Function.End V)ᵐᵒᵖ}
    (hbij : Function.Bijective α.unop) :
    α ∈ G.endMonoid ↔ α ∈ G.autSubmonoid := by
  refine ⟨fun hα ↦ ⟨hbij, fun u v ↦ ⟨fun huv ↦ hα u v huv, fun huv ↦ ?_⟩⟩,
    fun hα ↦ autSubmonoid_le_endMonoid G hα⟩
  classical
  let e : Equiv.Perm V := Equiv.ofBijective α.unop hbij
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ e ^ n)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hpow_one : e ^ (j - i) = 1 := by
    apply mul_left_cancel (a := e ^ i)
    rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq]
  have hsub_pos : 0 < j - i := Nat.sub_pos_of_lt hlt
  let m : ℕ := j - i - 1
  have hm_eq : e ^ m * e = 1 := by
    rw [← pow_succ, show m + 1 = j - i from Nat.sub_add_cancel hsub_pos, hpow_one]
  have hpow_mem : α ^ m ∈ G.endMonoid := G.endMonoid.pow_mem hα m
  have hadj_iter := hpow_mem _ _ huv
  have hinv_eq : ∀ x : V, (α ^ m).unop (α.unop x) = x := fun x ↦ by
    rw [endOp_pow_apply]
    change e^[m] (e x) = x
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply, hm_eq, Equiv.Perm.one_apply]
  rwa [hinv_eq u, hinv_eq v] at hadj_iter

/-- On a finite vertex type, every bijective weak endomorphism is an automorphism. -/
theorem bijective_mem_weakEndMonoid_iff_mem_autSubmonoid [Finite V] {α : (Function.End V)ᵐᵒᵖ}
    (hbij : Function.Bijective α.unop) :
    α ∈ G.weakEndMonoid ↔ α ∈ G.autSubmonoid := by
  rw [mem_weakEndMonoid_iff_mem_endMonoid_of_injective hbij.injective,
    bijective_mem_endMonoid_iff_mem_autSubmonoid G hbij]

/-- On a finite vertex type, an injective endomorphism is automatically an automorphism. -/
theorem injective_mem_endMonoid_iff_mem_autSubmonoid [Finite V] {α : (Function.End V)ᵐᵒᵖ}
    (hinj : Function.Injective α.unop) :
    α ∈ G.endMonoid ↔ α ∈ G.autSubmonoid :=
  bijective_mem_endMonoid_iff_mem_autSubmonoid G (Finite.injective_iff_bijective.mp hinj)

/-- On a finite vertex type, a surjective endomorphism is automatically an automorphism. -/
theorem surjective_mem_endMonoid_iff_mem_autSubmonoid [Finite V] {α : (Function.End V)ᵐᵒᵖ}
    (hsurj : Function.Surjective α.unop) :
    α ∈ G.endMonoid ↔ α ∈ G.autSubmonoid :=
  bijective_mem_endMonoid_iff_mem_autSubmonoid G (Finite.surjective_iff_bijective.mp hsurj)

end FiniteGraphs

/-! ### 5. Isomorphism Transport -/

namespace Iso

variable {V W X : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}

/-- Conjugation isomorphism `G.endMonoid ≃* H.endMonoid` induced by `e : G ≃g H`. -/
def endMonoidMulEquiv (e : G ≃g H) : G.endMonoid ≃* H.endMonoid where
  toFun α :=
    ⟨MulOpposite.op (fun w ↦ e (α.val.unop (e.symm w))), fun w₁ w₂ hw ↦ by
      change H.Adj (e (α.val.unop (e.symm w₁))) (e (α.val.unop (e.symm w₂)))
      exact e.map_adj_iff.mpr (α.property _ _ (e.symm.map_adj_iff.mpr hw))⟩
  invFun β :=
    ⟨MulOpposite.op (fun v ↦ e.symm (β.val.unop (e v))), fun u v huv ↦ by
      change G.Adj (e.symm (β.val.unop (e u))) (e.symm (β.val.unop (e v)))
      exact e.symm.map_adj_iff.mpr (β.property _ _ (e.map_adj_iff.mpr huv))⟩
  left_inv α := endMonoid_ext fun v ↦ by
    change e.symm (e (α.val.unop (e.symm (e v)))) = α.val.unop v
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv β := endMonoid_ext fun w ↦ by
    change e (e.symm (β.val.unop (e (e.symm w)))) = β.val.unop w
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' α β := endMonoid_ext fun w ↦ by
    change e (β.val.unop (α.val.unop (e.symm w))) =
      e (β.val.unop (e.symm (e (α.val.unop (e.symm w)))))
    rw [e.symm_apply_apply]

/-- Pointwise evaluation of `SimpleGraph.Iso.endMonoidMulEquiv`. -/
@[simp, grind =]
theorem endMonoidMulEquiv_apply (e : G ≃g H) (α : G.endMonoid) (w : W) :
    (e.endMonoidMulEquiv α : (Function.End W)ᵐᵒᵖ).unop w = e (α.val.unop (e.symm w)) :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.Iso.endMonoidMulEquiv e).symm`. -/
@[simp, grind =]
theorem endMonoidMulEquiv_symm_apply (e : G ≃g H) (β : H.endMonoid) (v : V) :
    (e.endMonoidMulEquiv.symm β : (Function.End V)ᵐᵒᵖ).unop v = e.symm (β.val.unop (e v)) :=
  rfl

/-- `Iso.refl` induces the identity isomorphism on `endMonoid`. -/
@[simp]
theorem endMonoidMulEquiv_refl : (Iso.refl : G ≃g G).endMonoidMulEquiv = MulEquiv.refl _ :=
  MulEquiv.ext fun _ ↦ endMonoid_ext fun _ ↦ rfl

/-- Symmetry of `SimpleGraph.Iso.endMonoidMulEquiv`. -/
@[simp]
theorem endMonoidMulEquiv_symm (e : G ≃g H) :
    e.symm.endMonoidMulEquiv = e.endMonoidMulEquiv.symm :=
  MulEquiv.ext fun _ ↦ endMonoid_ext fun _ ↦ rfl

/-- Functoriality of `SimpleGraph.Iso.endMonoidMulEquiv` under composition. -/
@[simp]
theorem endMonoidMulEquiv_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.endMonoidMulEquiv (e₁.trans e₂) = e₁.endMonoidMulEquiv.trans e₂.endMonoidMulEquiv :=
  MulEquiv.ext fun _ ↦ endMonoid_ext fun _ ↦ rfl

/-- Conjugation isomorphism `G.weakEndMonoid ≃* H.weakEndMonoid` induced by `e : G ≃g H`. -/
def weakEndMonoidMulEquiv (e : G ≃g H) : G.weakEndMonoid ≃* H.weakEndMonoid where
  toFun α :=
    ⟨MulOpposite.op (fun w ↦ e (α.val.unop (e.symm w))), fun w₁ w₂ hw hne ↦ by
      change H.Adj (e (α.val.unop (e.symm w₁))) (e (α.val.unop (e.symm w₂)))
      exact e.map_adj_iff.mpr
        (α.property _ _ (e.symm.map_adj_iff.mpr hw) fun h ↦ hne (congrArg e h))⟩
  invFun β :=
    ⟨MulOpposite.op (fun v ↦ e.symm (β.val.unop (e v))), fun u v huv hne ↦ by
      change G.Adj (e.symm (β.val.unop (e u))) (e.symm (β.val.unop (e v)))
      exact e.symm.map_adj_iff.mpr
        (β.property _ _ (e.map_adj_iff.mpr huv) fun h ↦ hne (congrArg e.symm h))⟩
  left_inv α := weakEndMonoid_ext fun v ↦ by
    change e.symm (e (α.val.unop (e.symm (e v)))) = α.val.unop v
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv β := weakEndMonoid_ext fun w ↦ by
    change e (e.symm (β.val.unop (e (e.symm w)))) = β.val.unop w
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' α β := weakEndMonoid_ext fun w ↦ by
    change e (β.val.unop (α.val.unop (e.symm w))) =
      e (β.val.unop (e.symm (e (α.val.unop (e.symm w)))))
    rw [e.symm_apply_apply]

/-- Pointwise evaluation of `SimpleGraph.Iso.weakEndMonoidMulEquiv`. -/
@[simp, grind =]
theorem weakEndMonoidMulEquiv_apply (e : G ≃g H) (α : G.weakEndMonoid) (w : W) :
    (e.weakEndMonoidMulEquiv α : (Function.End W)ᵐᵒᵖ).unop w = e (α.val.unop (e.symm w)) :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.Iso.weakEndMonoidMulEquiv e).symm`. -/
@[simp, grind =]
theorem weakEndMonoidMulEquiv_symm_apply (e : G ≃g H) (β : H.weakEndMonoid) (v : V) :
    (e.weakEndMonoidMulEquiv.symm β : (Function.End V)ᵐᵒᵖ).unop v = e.symm (β.val.unop (e v)) :=
  rfl

/-- `Iso.refl` induces the identity isomorphism on `weakEndMonoid`. -/
@[simp]
theorem weakEndMonoidMulEquiv_refl :
    (Iso.refl : G ≃g G).weakEndMonoidMulEquiv = MulEquiv.refl _ :=
  MulEquiv.ext fun _ ↦ weakEndMonoid_ext fun _ ↦ rfl

/-- Symmetry of `SimpleGraph.Iso.weakEndMonoidMulEquiv`. -/
@[simp]
theorem weakEndMonoidMulEquiv_symm (e : G ≃g H) :
    e.symm.weakEndMonoidMulEquiv = e.weakEndMonoidMulEquiv.symm :=
  MulEquiv.ext fun _ ↦ weakEndMonoid_ext fun _ ↦ rfl

/-- Functoriality of `SimpleGraph.Iso.weakEndMonoidMulEquiv` under composition. -/
@[simp]
theorem weakEndMonoidMulEquiv_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.weakEndMonoidMulEquiv (e₁.trans e₂) =
      e₁.weakEndMonoidMulEquiv.trans e₂.weakEndMonoidMulEquiv :=
  MulEquiv.ext fun _ ↦ weakEndMonoid_ext fun _ ↦ rfl

/-- Conjugation isomorphism `G.strongEndMonoid ≃* H.strongEndMonoid` induced by `e : G ≃g H`. -/
def strongEndMonoidMulEquiv (e : G ≃g H) : G.strongEndMonoid ≃* H.strongEndMonoid where
  toFun α :=
    ⟨MulOpposite.op (fun w ↦ e (α.val.unop (e.symm w))), fun w₁ w₂ ↦ by
      change H.Adj w₁ w₂ ↔ H.Adj (e (α.val.unop (e.symm w₁))) (e (α.val.unop (e.symm w₂)))
      rw [← e.symm.map_adj_iff, e.map_adj_iff]
      exact α.property _ _⟩
  invFun β :=
    ⟨MulOpposite.op (fun v ↦ e.symm (β.val.unop (e v))), fun u v ↦ by
      change G.Adj u v ↔ G.Adj (e.symm (β.val.unop (e u))) (e.symm (β.val.unop (e v)))
      rw [← e.map_adj_iff, e.symm.map_adj_iff]
      exact β.property _ _⟩
  left_inv α := strongEndMonoid_ext fun v ↦ by
    change e.symm (e (α.val.unop (e.symm (e v)))) = α.val.unop v
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv β := strongEndMonoid_ext fun w ↦ by
    change e (e.symm (β.val.unop (e (e.symm w)))) = β.val.unop w
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' α β := strongEndMonoid_ext fun w ↦ by
    change e (β.val.unop (α.val.unop (e.symm w))) =
      e (β.val.unop (e.symm (e (α.val.unop (e.symm w)))))
    rw [e.symm_apply_apply]

/-- Pointwise evaluation of `SimpleGraph.Iso.strongEndMonoidMulEquiv`. -/
@[simp, grind =]
theorem strongEndMonoidMulEquiv_apply (e : G ≃g H) (α : G.strongEndMonoid) (w : W) :
    (e.strongEndMonoidMulEquiv α : (Function.End W)ᵐᵒᵖ).unop w = e (α.val.unop (e.symm w)) :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.Iso.strongEndMonoidMulEquiv e).symm`. -/
@[simp, grind =]
theorem strongEndMonoidMulEquiv_symm_apply (e : G ≃g H) (β : H.strongEndMonoid) (v : V) :
    (e.strongEndMonoidMulEquiv.symm β : (Function.End V)ᵐᵒᵖ).unop v = e.symm (β.val.unop (e v)) :=
  rfl

/-- `Iso.refl` induces the identity isomorphism on `strongEndMonoid`. -/
@[simp]
theorem strongEndMonoidMulEquiv_refl :
    (Iso.refl : G ≃g G).strongEndMonoidMulEquiv = MulEquiv.refl _ :=
  MulEquiv.ext fun _ ↦ strongEndMonoid_ext fun _ ↦ rfl

/-- Symmetry of `SimpleGraph.Iso.strongEndMonoidMulEquiv`. -/
@[simp]
theorem strongEndMonoidMulEquiv_symm (e : G ≃g H) :
    e.symm.strongEndMonoidMulEquiv = e.strongEndMonoidMulEquiv.symm :=
  MulEquiv.ext fun _ ↦ strongEndMonoid_ext fun _ ↦ rfl

/-- Functoriality of `SimpleGraph.Iso.strongEndMonoidMulEquiv` under composition. -/
@[simp]
theorem strongEndMonoidMulEquiv_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.strongEndMonoidMulEquiv (e₁.trans e₂) =
      e₁.strongEndMonoidMulEquiv.trans e₂.strongEndMonoidMulEquiv :=
  MulEquiv.ext fun _ ↦ strongEndMonoid_ext fun _ ↦ rfl

/-- Conjugation isomorphism `G.strongWeakEndMonoid ≃* H.strongWeakEndMonoid` induced by
`e : G ≃g H`. -/
def strongWeakEndMonoidMulEquiv (e : G ≃g H) :
    G.strongWeakEndMonoid ≃* H.strongWeakEndMonoid where
  toFun α :=
    ⟨MulOpposite.op (fun w ↦ e (α.val.unop (e.symm w))), fun w₁ w₂ ↦ by
      change (H.Adj w₁ w₂ ∧ e (α.val.unop (e.symm w₁)) ≠ e (α.val.unop (e.symm w₂))) ↔
        H.Adj (e (α.val.unop (e.symm w₁))) (e (α.val.unop (e.symm w₂)))
      rw [← e.symm.map_adj_iff, e.map_adj_iff, ne_eq, e.injective.eq_iff]
      exact α.property _ _⟩
  invFun β :=
    ⟨MulOpposite.op (fun v ↦ e.symm (β.val.unop (e v))), fun u v ↦ by
      change (G.Adj u v ∧ e.symm (β.val.unop (e u)) ≠ e.symm (β.val.unop (e v))) ↔
        G.Adj (e.symm (β.val.unop (e u))) (e.symm (β.val.unop (e v)))
      rw [← e.map_adj_iff, e.symm.map_adj_iff, ne_eq, e.symm.injective.eq_iff]
      exact β.property _ _⟩
  left_inv α := strongWeakEndMonoid_ext fun v ↦ by
    change e.symm (e (α.val.unop (e.symm (e v)))) = α.val.unop v
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv β := strongWeakEndMonoid_ext fun w ↦ by
    change e (e.symm (β.val.unop (e (e.symm w)))) = β.val.unop w
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' α β := strongWeakEndMonoid_ext fun w ↦ by
    change e (β.val.unop (α.val.unop (e.symm w))) =
      e (β.val.unop (e.symm (e (α.val.unop (e.symm w)))))
    rw [e.symm_apply_apply]

/-- Pointwise evaluation of `SimpleGraph.Iso.strongWeakEndMonoidMulEquiv`. -/
@[simp, grind =]
theorem strongWeakEndMonoidMulEquiv_apply (e : G ≃g H) (α : G.strongWeakEndMonoid) (w : W) :
    (e.strongWeakEndMonoidMulEquiv α : (Function.End W)ᵐᵒᵖ).unop w =
      e (α.val.unop (e.symm w)) :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.Iso.strongWeakEndMonoidMulEquiv e).symm`. -/
@[simp, grind =]
theorem strongWeakEndMonoidMulEquiv_symm_apply (e : G ≃g H) (β : H.strongWeakEndMonoid)
    (v : V) :
    (e.strongWeakEndMonoidMulEquiv.symm β : (Function.End V)ᵐᵒᵖ).unop v =
      e.symm (β.val.unop (e v)) :=
  rfl

/-- `Iso.refl` induces the identity isomorphism on `strongWeakEndMonoid`. -/
@[simp]
theorem strongWeakEndMonoidMulEquiv_refl :
    (Iso.refl : G ≃g G).strongWeakEndMonoidMulEquiv = MulEquiv.refl _ :=
  MulEquiv.ext fun _ ↦ strongWeakEndMonoid_ext fun _ ↦ rfl

/-- Symmetry of `SimpleGraph.Iso.strongWeakEndMonoidMulEquiv`. -/
@[simp]
theorem strongWeakEndMonoidMulEquiv_symm (e : G ≃g H) :
    e.symm.strongWeakEndMonoidMulEquiv = e.strongWeakEndMonoidMulEquiv.symm :=
  MulEquiv.ext fun _ ↦ strongWeakEndMonoid_ext fun _ ↦ rfl

/-- Functoriality of `SimpleGraph.Iso.strongWeakEndMonoidMulEquiv` under composition. -/
@[simp]
theorem strongWeakEndMonoidMulEquiv_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.strongWeakEndMonoidMulEquiv (e₁.trans e₂) =
      e₁.strongWeakEndMonoidMulEquiv.trans e₂.strongWeakEndMonoidMulEquiv :=
  MulEquiv.ext fun _ ↦ strongWeakEndMonoid_ext fun _ ↦ rfl

/-- Conjugation isomorphism `G.autSubmonoid ≃* H.autSubmonoid` induced by `e : G ≃g H`. -/
def autSubmonoidMulEquiv (e : G ≃g H) : G.autSubmonoid ≃* H.autSubmonoid where
  toFun α :=
    ⟨MulOpposite.op (fun w ↦ e (α.val.unop (e.symm w))),
      ⟨(e.toEquiv.bijective.comp α.property.1).comp e.toEquiv.symm.bijective, fun w₁ w₂ ↦ by
        change H.Adj w₁ w₂ ↔ H.Adj (e (α.val.unop (e.symm w₁))) (e (α.val.unop (e.symm w₂)))
        rw [← e.symm.map_adj_iff, e.map_adj_iff]
        exact α.property.2 _ _⟩⟩
  invFun β :=
    ⟨MulOpposite.op (fun v ↦ e.symm (β.val.unop (e v))),
      ⟨(e.toEquiv.symm.bijective.comp β.property.1).comp e.toEquiv.bijective, fun u v ↦ by
        change G.Adj u v ↔ G.Adj (e.symm (β.val.unop (e u))) (e.symm (β.val.unop (e v)))
        rw [← e.map_adj_iff, e.symm.map_adj_iff]
        exact β.property.2 _ _⟩⟩
  left_inv α := autSubmonoid_ext fun v ↦ by
    change e.symm (e (α.val.unop (e.symm (e v)))) = α.val.unop v
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv β := autSubmonoid_ext fun w ↦ by
    change e (e.symm (β.val.unop (e (e.symm w)))) = β.val.unop w
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' α β := autSubmonoid_ext fun w ↦ by
    change e (β.val.unop (α.val.unop (e.symm w))) =
      e (β.val.unop (e.symm (e (α.val.unop (e.symm w)))))
    rw [e.symm_apply_apply]

/-- Pointwise evaluation of `SimpleGraph.Iso.autSubmonoidMulEquiv`. -/
@[simp, grind =]
theorem autSubmonoidMulEquiv_apply (e : G ≃g H) (α : G.autSubmonoid) (w : W) :
    (e.autSubmonoidMulEquiv α : (Function.End W)ᵐᵒᵖ).unop w = e (α.val.unop (e.symm w)) :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.Iso.autSubmonoidMulEquiv e).symm`. -/
@[simp, grind =]
theorem autSubmonoidMulEquiv_symm_apply (e : G ≃g H) (β : H.autSubmonoid) (v : V) :
    (e.autSubmonoidMulEquiv.symm β : (Function.End V)ᵐᵒᵖ).unop v = e.symm (β.val.unop (e v)) :=
  rfl

/-- `Iso.refl` induces the identity isomorphism on `autSubmonoid`. -/
@[simp]
theorem autSubmonoidMulEquiv_refl :
    (Iso.refl : G ≃g G).autSubmonoidMulEquiv = MulEquiv.refl _ :=
  MulEquiv.ext fun _ ↦ autSubmonoid_ext fun _ ↦ rfl

/-- Symmetry of `SimpleGraph.Iso.autSubmonoidMulEquiv`. -/
@[simp]
theorem autSubmonoidMulEquiv_symm (e : G ≃g H) :
    e.symm.autSubmonoidMulEquiv = e.autSubmonoidMulEquiv.symm :=
  MulEquiv.ext fun _ ↦ autSubmonoid_ext fun _ ↦ rfl

/-- Functoriality of `SimpleGraph.Iso.autSubmonoidMulEquiv` under composition. -/
@[simp]
theorem autSubmonoidMulEquiv_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.autSubmonoidMulEquiv (e₁.trans e₂) =
      e₁.autSubmonoidMulEquiv.trans e₂.autSubmonoidMulEquiv :=
  MulEquiv.ext fun _ ↦ autSubmonoid_ext fun _ ↦ rfl

/-- Conjugation isomorphism `G.autSubgroup ≃* H.autSubgroup` induced by `e : G ≃g H`. -/
def autSubgroupMulEquiv (e : G ≃g H) : G.autSubgroup ≃* H.autSubgroup where
  toFun σ :=
    ⟨MulOpposite.op (e.toEquiv.permCongr σ.val.unop), fun w₁ w₂ ↦ by
      change H.Adj w₁ w₂ ↔ H.Adj (e (σ.val.unop (e.symm w₁))) (e (σ.val.unop (e.symm w₂)))
      rw [← e.symm.map_adj_iff, e.map_adj_iff]
      exact σ.property _ _⟩
  invFun τ :=
    ⟨MulOpposite.op (e.toEquiv.symm.permCongr τ.val.unop), fun u v ↦ by
      change G.Adj u v ↔ G.Adj (e.symm (τ.val.unop (e u))) (e.symm (τ.val.unop (e v)))
      rw [← e.map_adj_iff, e.symm.map_adj_iff]
      exact τ.property _ _⟩
  left_inv σ := Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun v ↦ by
    change e.symm (e (σ.val.unop (e.symm (e v)))) = σ.val.unop v
    rw [e.symm_apply_apply, e.symm_apply_apply]))
  right_inv τ := Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun w ↦ by
    change e (e.symm (τ.val.unop (e (e.symm w)))) = τ.val.unop w
    rw [e.apply_symm_apply, e.apply_symm_apply]))
  map_mul' σ₁ σ₂ := Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun w ↦ by
    change e (σ₂.val.unop (σ₁.val.unop (e.symm w))) =
      e (σ₂.val.unop (e.symm (e (σ₁.val.unop (e.symm w)))))
    rw [e.symm_apply_apply]))

/-- Pointwise evaluation of `SimpleGraph.Iso.autSubgroupMulEquiv`. -/
@[simp, grind =]
theorem autSubgroupMulEquiv_apply (e : G ≃g H) (σ : G.autSubgroup) (w : W) :
    (e.autSubgroupMulEquiv σ : (Equiv.Perm W)ᵐᵒᵖ).unop w = e (σ.val.unop (e.symm w)) :=
  rfl

/-- Pointwise evaluation of `(SimpleGraph.Iso.autSubgroupMulEquiv e).symm`. -/
@[simp, grind =]
theorem autSubgroupMulEquiv_symm_apply (e : G ≃g H) (τ : H.autSubgroup) (v : V) :
    (e.autSubgroupMulEquiv.symm τ : (Equiv.Perm V)ᵐᵒᵖ).unop v = e.symm (τ.val.unop (e v)) :=
  rfl

/-- `Iso.refl` induces the identity isomorphism on `autSubgroup`. -/
@[simp]
theorem autSubgroupMulEquiv_refl :
    (Iso.refl : G ≃g G).autSubgroupMulEquiv = MulEquiv.refl _ :=
  MulEquiv.ext fun _ ↦ Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl))

/-- Symmetry of `SimpleGraph.Iso.autSubgroupMulEquiv`. -/
@[simp]
theorem autSubgroupMulEquiv_symm (e : G ≃g H) :
    e.symm.autSubgroupMulEquiv = e.autSubgroupMulEquiv.symm :=
  MulEquiv.ext fun _ ↦ Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl))

/-- Functoriality of `SimpleGraph.Iso.autSubgroupMulEquiv` under composition. -/
@[simp]
theorem autSubgroupMulEquiv_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.autSubgroupMulEquiv (e₁.trans e₂) =
      e₁.autSubgroupMulEquiv.trans e₂.autSubgroupMulEquiv :=
  MulEquiv.ext fun _ ↦ Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl))

end Iso

/-! ### 6. Concrete `[Nontrivial]` Separation and Sharpness Witnesses -/

section Witnesses

private def starGraphFin3Swap : (Function.End (Fin 3))ᵐᵒᵖ :=
  MulOpposite.op (Equiv.swap (1 : Fin 3) 2 : Fin 3 → Fin 3)

private def starGraphFin3Collapse : (Function.End (Fin 3))ᵐᵒᵖ :=
  MulOpposite.op fun i : Fin 3 ↦ if i = 0 then (0 : Fin 3) else 1

private def starGraphFin3WeakOnly : (Function.End (Fin 3))ᵐᵒᵖ :=
  MulOpposite.op fun i : Fin 3 ↦ if i = 2 then (1 : Fin 3) else 0

/-- The automorphism submonoid of `starGraph (0 : Fin 3)` is nontrivial. -/
theorem nontrivial_autSubmonoid_starGraph_fin3 :
    Nontrivial (starGraph (0 : Fin 3)).autSubmonoid := by
  have hmem : starGraphFin3Swap ∈ (starGraph (0 : Fin 3)).autSubmonoid := by
    refine ⟨(Equiv.swap (1 : Fin 3) 2).bijective, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> decide
  refine ⟨⟨⟨starGraphFin3Swap, hmem⟩, 1, fun h ↦ ?_⟩⟩
  have h1 : starGraphFin3Swap.unop 1 = (1 : Fin 3) :=
    congrFun (congrArg (·.val.unop) h) 1
  revert h1; decide

/-- On `starGraph (0 : Fin 3)`, `autSubmonoid < strongEndMonoid`. -/
theorem starGraph_fin3_autSubmonoid_lt_strongEndMonoid :
    (starGraph (0 : Fin 3)).autSubmonoid < (starGraph (0 : Fin 3)).strongEndMonoid := by
  refine lt_of_le_of_ne (autSubmonoid_le_strongEndMonoid _) fun heq ↦ ?_
  have hmem : starGraphFin3Collapse ∈ (starGraph (0 : Fin 3)).strongEndMonoid := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hmem' : starGraphFin3Collapse ∈ (starGraph (0 : Fin 3)).autSubmonoid := heq ▸ hmem
  have h12 := hmem'.1.injective (by decide : starGraphFin3Collapse.unop 1 =
    starGraphFin3Collapse.unop 2)
  revert h12; decide

/-- On `starGraph (0 : Fin 3)`, `strongEndMonoid = endMonoid`. -/
theorem starGraph_fin3_strongEndMonoid_eq_endMonoid :
    (starGraph (0 : Fin 3)).strongEndMonoid = (starGraph (0 : Fin 3)).endMonoid := by
  refine le_antisymm (strongEndMonoid_le_endMonoid _) fun α hα u v ↦ ?_
  refine ⟨fun huv ↦ hα u v huv, fun huv ↦ ?_⟩
  rw [starGraph_adj]
  refine ⟨fun heq ↦ huv.ne (congrArg (α.unop : Fin 3 → Fin 3) heq), ?_⟩
  have h01 : (starGraph (0 : Fin 3)).Adj (α.unop 0) (α.unop 1) := hα 0 1 (by decide)
  have h02 : (starGraph (0 : Fin 3)).Adj (α.unop 0) (α.unop 2) := hα 0 2 (by decide)
  by_contra! hne
  have hu12 : u = 1 ∨ u = 2 := by
    fin_cases u
    · exact absurd rfl hne.1
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hv12 : v = 1 ∨ v = 2 := by
    fin_cases v
    · exact absurd rfl hne.2
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases h0 : α.unop 0 = 0
  · have hf1 : α.unop 1 ≠ 0 := fun h ↦ h01.ne (h0.trans h.symm)
    have hf2 : α.unop 2 ≠ 0 := fun h ↦ h02.ne (h0.trans h.symm)
    have hnz : ∀ x : Fin 3, x = 1 ∨ x = 2 → α.unop x ≠ 0 := by
      rintro x (rfl | rfl) <;> assumption
    rw [starGraph_adj] at huv
    rcases huv.2 with hz | hz
    · exact hnz u hu12 hz
    · exact hnz v hv12 hz
  · have hf1 : α.unop 1 = 0 := (starGraph_adj.mp h01).2.resolve_left h0
    have hf2 : α.unop 2 = 0 := (starGraph_adj.mp h02).2.resolve_left h0
    have hz : ∀ x : Fin 3, x = 1 ∨ x = 2 → α.unop x = 0 := by
      rintro x (rfl | rfl) <;> assumption
    exact huv.ne ((hz u hu12).trans (hz v hv12).symm)

/-- On `starGraph (0 : Fin 3)`, `endMonoid < strongWeakEndMonoid`. -/
theorem starGraph_fin3_endMonoid_lt_strongWeakEndMonoid :
    (starGraph (0 : Fin 3)).endMonoid < (starGraph (0 : Fin 3)).strongWeakEndMonoid := by
  rw [← starGraph_fin3_strongEndMonoid_eq_endMonoid]
  refine lt_of_le_of_ne (strongEndMonoid_le_strongWeakEndMonoid _) fun heq ↦ ?_
  have hmem : MulOpposite.op (fun _ : Fin 3 ↦ (0 : Fin 3)) ∈
      (starGraph (0 : Fin 3)).strongWeakEndMonoid :=
    const_mem_strongWeakEndMonoid _ 0
  have hmem' : MulOpposite.op (fun _ : Fin 3 ↦ (0 : Fin 3)) ∈
      (starGraph (0 : Fin 3)).strongEndMonoid := heq ▸ hmem
  have h01 := (hmem' 0 1).mp (by decide)
  exact (starGraph (0 : Fin 3)).loopless.irrefl 0 h01

/-- On `starGraph (0 : Fin 3)`, `strongWeakEndMonoid < weakEndMonoid`. -/
theorem starGraph_fin3_strongWeakEndMonoid_lt_weakEndMonoid :
    (starGraph (0 : Fin 3)).strongWeakEndMonoid < (starGraph (0 : Fin 3)).weakEndMonoid := by
  refine lt_of_le_of_ne (strongWeakEndMonoid_le_weakEndMonoid _) fun heq ↦ ?_
  have hmem : starGraphFin3WeakOnly ∈ (starGraph (0 : Fin 3)).weakEndMonoid := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hmem' : starGraphFin3WeakOnly ∈ (starGraph (0 : Fin 3)).strongWeakEndMonoid := heq ▸ hmem
  have h12 := (hmem' 1 2).mpr (by decide)
  revert h12; decide

private def pathGraphFin4Rev : (Function.End (Fin 4))ᵐᵒᵖ :=
  MulOpposite.op (Fin.rev : Fin 4 → Fin 4)

private def pathGraphFin4Fold : (Function.End (Fin 4))ᵐᵒᵖ :=
  MulOpposite.op fun i : Fin 4 ↦ if i = 3 then (1 : Fin 4) else i

/-- The automorphism submonoid of `pathGraph 4` is nontrivial (witnessed by reversal). -/
theorem nontrivial_autSubmonoid_pathGraph_fin4 :
    Nontrivial (pathGraph 4).autSubmonoid := by
  have hmem : pathGraphFin4Rev ∈ (pathGraph 4).autSubmonoid := by
    refine ⟨Fin.revPerm.bijective, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> decide
  refine ⟨⟨⟨pathGraphFin4Rev, hmem⟩, 1, fun h ↦ ?_⟩⟩
  have h0 : pathGraphFin4Rev.unop 0 = (0 : Fin 4) :=
    congrFun (congrArg (·.val.unop) h) 0
  revert h0; decide

/-- On `pathGraph 4`, `strongEndMonoid < endMonoid` (folding `3` onto `1` is an endomorphism
that maps the non-edge `{0, 3}` to the edge `{0, 1}`). -/
theorem pathGraph_fin4_strongEndMonoid_lt_endMonoid :
    (pathGraph 4).strongEndMonoid < (pathGraph 4).endMonoid := by
  refine lt_of_le_of_ne (strongEndMonoid_le_endMonoid _) fun heq ↦ ?_
  have hmem : pathGraphFin4Fold ∈ (pathGraph 4).endMonoid := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hmem' : pathGraphFin4Fold ∈ (pathGraph 4).strongEndMonoid := heq ▸ hmem
  have h03 := (hmem' 0 3).mpr (by decide)
  revert h03; decide

/-- On `pathGraph 4`, `endMonoid` is not contained in `strongWeakEndMonoid`. -/
theorem pathGraph_fin4_not_endMonoid_le_strongWeakEndMonoid :
    ¬ (pathGraph 4).endMonoid ≤ (pathGraph 4).strongWeakEndMonoid := by
  intro hle
  have hmem : pathGraphFin4Fold ∈ (pathGraph 4).endMonoid := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have h03 := ((hle hmem) 0 3).mpr (by decide)
  revert h03; decide

/-- On `pathGraph 4`, `strongWeakEndMonoid` is not contained in `endMonoid`. -/
theorem pathGraph_fin4_not_strongWeakEndMonoid_le_endMonoid :
    ¬ (pathGraph 4).strongWeakEndMonoid ≤ (pathGraph 4).endMonoid := by
  intro hle
  have hmem := hle (const_mem_strongWeakEndMonoid (pathGraph 4) 0)
  have h01 := hmem 0 1 (by decide)
  exact (pathGraph 4).loopless.irrefl 0 h01

/-- On `pathGraph 4`, `endMonoid` and `strongWeakEndMonoid` are distinct (in fact incomparable). -/
theorem pathGraph_fin4_endMonoid_ne_strongWeakEndMonoid :
    (pathGraph 4).endMonoid ≠ (pathGraph 4).strongWeakEndMonoid := fun heq ↦
  pathGraph_fin4_not_endMonoid_le_strongWeakEndMonoid heq.le

/-- The infinite ray graph on `ℤ` with edges `{n, n + 1}` for all `n ≥ 0` and all negative
integers isolated. -/
def intRayGraph : SimpleGraph ℤ where
  Adj a b := (0 ≤ a ∧ b = a + 1) ∨ (0 ≤ b ∧ a = b + 1)
  symm.symm _ _ h := h.symm
  loopless.irrefl a h := by omega

/-- Definitional unfolding of `SimpleGraph.intRayGraph`. -/
theorem intRayGraph_def :
    intRayGraph.Adj = fun a b : ℤ ↦ (0 ≤ a ∧ b = a + 1) ∨ (0 ≤ b ∧ a = b + 1) :=
  rfl

/-- Adjacency characterization for `SimpleGraph.intRayGraph`. -/
@[simp, grind =]
theorem intRayGraph_adj {a b : ℤ} :
    intRayGraph.Adj a b ↔ (0 ≤ a ∧ b = a + 1) ∨ (0 ≤ b ∧ a = b + 1) :=
  Iff.rfl

/-- The forward unit shift `n ↦ n + 1` in `(Function.End ℤ)ᵐᵒᵖ`. -/
def intRayShiftEndOp : (Function.End ℤ)ᵐᵒᵖ :=
  MulOpposite.op (fun n : ℤ ↦ n + 1)

/-- Definitional unfolding of `SimpleGraph.intRayShiftEndOp`. -/
theorem intRayShiftEndOp_def :
    intRayShiftEndOp = MulOpposite.op (fun n : ℤ ↦ n + 1) :=
  rfl

/-- Pointwise evaluation of `SimpleGraph.intRayShiftEndOp`. -/
@[simp, grind =]
theorem intRayShiftEndOp_apply (n : ℤ) : intRayShiftEndOp.unop n = n + 1 :=
  rfl

/-- The shift `SimpleGraph.intRayShiftEndOp` is bijective on `ℤ`. -/
theorem intRayShiftEndOp_bijective : Function.Bijective intRayShiftEndOp.unop :=
  (Equiv.addRight (1 : ℤ)).bijective

/-- The bijective shift `n ↦ n + 1` belongs to `intRayGraph.endMonoid`. -/
theorem intRayShiftEndOp_mem_endMonoid : intRayShiftEndOp ∈ intRayGraph.endMonoid := by
  intro a b hab
  simp only [intRayGraph_adj, intRayShiftEndOp_apply] at hab ⊢
  rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · left; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩

/-- The bijective shift `n ↦ n + 1` belongs to `intRayGraph.weakEndMonoid`. -/
theorem intRayShiftEndOp_mem_weakEndMonoid : intRayShiftEndOp ∈ intRayGraph.weakEndMonoid :=
  endMonoid_le_weakEndMonoid _ intRayShiftEndOp_mem_endMonoid

/-- The bijective shift `n ↦ n + 1` does not belong to `intRayGraph.strongEndMonoid`, as it maps
the non-adjacent pair `(-1, 0)` to the edge `(0, 1)`. -/
theorem intRayShiftEndOp_notMem_strongEndMonoid :
    intRayShiftEndOp ∉ intRayGraph.strongEndMonoid := by
  intro h
  have hneg : intRayGraph.Adj (-1) 0 := (h (-1) 0).mpr (by
    simp only [intRayGraph_adj, intRayShiftEndOp_apply]
    left; omega)
  simp only [intRayGraph_adj] at hneg
  omega

/-- The bijective shift `n ↦ n + 1` does not belong to `intRayGraph.autSubmonoid`, proving that
`[Finite V]` is sharp in `bijective_mem_endMonoid_iff_mem_autSubmonoid` and
`bijective_mem_weakEndMonoid_iff_mem_autSubmonoid`. -/
theorem intRayShiftEndOp_notMem_autSubmonoid :
    intRayShiftEndOp ∉ intRayGraph.autSubmonoid := fun h ↦
  intRayShiftEndOp_notMem_strongEndMonoid (autSubmonoid_le_strongEndMonoid _ h)

end Witnesses

end SimpleGraph
