module

public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Closure Spaces, Closure Operators, and Morphisms

This module develops the foundational theory of closure spaces (`ClosureSpace`), defined via Moore
families of closed subsets preserved under arbitrary set intersections, their complete lattice of
structures ordered by refinement, the closure operation (`ClosureSpace.closure`), order isomorphisms
with order-theoretic closure operators on `Set X` and with Moore families on `X`, open subsets
(`ClosureSpace.IsOpen`), closure maps (`ClosureSpace.IsClosureMap` and bundled
`ClosureSpace.ClosureMap`) with their five-way characterization, closed maps
(`ClosureSpace.IsClosedMap`) with their three-way characterization, open maps
(`ClosureSpace.IsOpenMap`) with their four-way characterization, induced, coinduced, and subspace
closure space structures, canonical constructions from topological spaces and preorders, and
concrete finite separation witnesses on `Fin 3` and `Fin 2`.

## Main declarations

- `ClosureSpace`, `ClosureSpace.IsClosed`, `ClosureSpace.ext`, `ClosureSpace.generateFrom`,
  `ClosureSpace.instCompleteLattice`: closure spaces, extensionality, and the complete lattice of
  closure space structures on `X`.
- `ClosureSpace.closure`, `ClosureSpace.closureOperator`, `ClosureSpace.ofClosureOperator`,
  `ClosureSpace.equivClosureOperator`: closure operation and `ClosureSpace X ≃o ClosureOperator
  (Set X)`.
- `ClosureSpace.IsMooreFamily`, `ClosureSpace.closeds`, `ClosureSpace.ofMooreFamily`,
  `ClosureSpace.equivMooreFamily`: Moore families and `(ClosureSpace X)ᵒᵈ ≃o {𝒞 // IsMooreFamily
  𝒞}`.
- `ClosureSpace.IsOpen`, `ClosureSpace.IsClosureMap`, `ClosureSpace.ClosureMap`,
  `ClosureSpace.isClosureMap_tfae`, `ClosureSpace.IsClosedMap`,
  `ClosureSpace.IsClosureMap.isClosedMap_tfae`, `ClosureSpace.IsOpenMap`,
  `ClosureSpace.IsClosureMap.isOpenMap_tfae`: open sets, morphisms, and multi-way characterizations.
- `ClosureSpace.induced`, `ClosureSpace.coinduced`, `ClosureSpace.instSubtype`,
  `ClosureSpace.coinduced_le_iff_le_induced`, `ClosureSpace.ofTopologicalSpace`,
  `ClosureSpace.ofPreorder`, `ClosureSpace.exists_nontrivial_closure_union_ne`,
  `ClosureSpace.exists_nontrivial_not_isClosed_empty`: (co)induced and subspace structures,
  topological and preorder embeddings, and finite separation witnesses.

## References

* George Janelidze, Manuela Sobral, *Strict monadic topology II: descent for closure spaces*,
  arXiv:2310.16636 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

universe u v w

namespace ClosureSpace

/-- Pointwise partial order on `ClosureOperator α`, defined by `c₁ ≤ c₂ ↔ ∀ x, c₁ x ≤ c₂ x`. -/
scoped instance instPartialOrderClosureOperator {α : Type*} [PartialOrder α] :
    PartialOrder (ClosureOperator α) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Pointwise characterization of the partial order on `ClosureOperator α`. -/
private theorem closureOperator_le_def {α : Type*} [PartialOrder α] {c₁ c₂ : ClosureOperator α} :
    c₁ ≤ c₂ ↔ ∀ x : α, c₁ x ≤ c₂ x := Iff.rfl

@[scoped simp, scoped norm_cast]
theorem closureOperator_coe_le_coe {α : Type*} [PartialOrder α] {c₁ c₂ : ClosureOperator α} :
    (⇑c₁ : α → α) ≤ ⇑c₂ ↔ c₁ ≤ c₂ := Iff.rfl

end ClosureSpace

/-- A *closure space* structure on a type `X` specifies a predicate `IsClosed` of closed subsets of
`X` preserved under arbitrary set intersections `⋂₀ 𝒮` (including `⋂₀ ∅ = Set.univ`). -/
class ClosureSpace (X : Type u) where
  /-- Predicate asserting that a subset of `X` is closed in the closure space. -/
  IsClosed : Set X → Prop
  /-- Arbitrary intersections of closed subsets of `X` are closed. -/
  isClosed_sInter : ∀ 𝒮 : Set (Set X), (∀ s ∈ 𝒮, IsClosed s) → IsClosed (⋂₀ 𝒮)

namespace ClosureSpace

section BasicIntersections

variable {X : Type u}

/-- Two `ClosureSpace` structures on `X` are equal if they have the same closed subsets. -/
@[ext]
theorem ext {t₁ t₂ : ClosureSpace X}
    (h : ∀ s : Set X, @IsClosed X t₁ s ↔ @IsClosed X t₂ s) : t₁ = t₂ := by
  cases t₁; cases t₂; congr; ext s; exact h s

section WithInstance

variable [ClosureSpace X]

/-- The whole carrier `Set.univ` is closed in every closure space, as `⋂₀ ∅ = Set.univ`. -/
@[simp]
theorem isClosed_univ : IsClosed (Set.univ : Set X) := by
  rw [← Set.sInter_empty]; exact isClosed_sInter ∅ fun _ hs ↦ False.elim hs

/-- Binary intersections of closed sets in a closure space are closed. -/
theorem IsClosed.inter {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) : IsClosed (s ∩ t) := by
  rw [← Set.sInter_pair]; refine isClosed_sInter {s, t} fun u hu ↦ ?_
  rcases hu with rfl | rfl <;> assumption

/-- Arbitrary indexed intersections of closed sets in a closure space are closed. -/
theorem isClosed_iInter {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsClosed (f i)) :
    IsClosed (⋂ i, f i) := by
  rw [← Set.sInter_range]; exact isClosed_sInter (Set.range f) (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Bounded indexed intersections of closed sets in a closure space are closed. -/
theorem isClosed_biInter {ι : Sort*} {p : ι → Prop} {f : ∀ i, p i → Set X}
    (hf : ∀ i (hi : p i), IsClosed (f i hi)) : IsClosed (⋂ (i) (hi : p i), f i hi) :=
  isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ hf i hi

end WithInstance

end BasicIntersections

/-! ### Generated closure spaces, complete lattice structure, and Moore families -/

section CompleteLatticeAndMoore

variable {X : Type u}

/-- The closure space structure on `X` generated by `g : Set (Set X)`, whose closed subsets are the
arbitrary intersections `⋂₀ 𝒮` of subcollections `𝒮 ⊆ g`. -/
@[instance_reducible]
def generateFrom (g : Set (Set X)) : ClosureSpace X where
  IsClosed s := ∃ 𝒮 ⊆ g, s = ⋂₀ 𝒮
  isClosed_sInter ℱ hℱ := by
    refine ⟨{u ∈ g | ⋂₀ ℱ ⊆ u}, fun _ hu ↦ hu.1, Set.Subset.antisymm ?_ ?_⟩
    · exact Set.subset_sInter fun _ hu ↦ hu.2
    · intro x hx t ht; obtain ⟨𝒮, h𝒮g, rfl⟩ := hℱ t ht
      exact fun u hu ↦
        hx u ⟨h𝒮g hu, (Set.sInter_subset_of_mem ht).trans (Set.sInter_subset_of_mem hu)⟩

theorem generateFrom_def (g : Set (Set X)) :
    (generateFrom g).IsClosed = fun s ↦ ∃ 𝒮 ⊆ g, s = ⋂₀ 𝒮 := rfl

@[grind norm]
theorem isClosed_generateFrom_iff {g : Set (Set X)} {s : Set X} :
    @IsClosed X (generateFrom g) s ↔ ∃ 𝒮 ⊆ g, s = ⋂₀ 𝒮 := Iff.rfl

/-- Every member of `g` is closed in `ClosureSpace.generateFrom g`. -/
theorem isClosed_generateFrom_of_mem {g : Set (Set X)} {s : Set X} (hs : s ∈ g) :
    @IsClosed X (generateFrom g) s :=
  ⟨{s}, Set.singleton_subset_iff.mpr hs, (Set.sInter_singleton s).symm⟩

/-- Complete lattice of `ClosureSpace` structures on `X` ordered by refinement: `t₁ ≤ t₂` when
every `t₂`-closed subset is `t₁`-closed (`⊥` is discrete; `⊤` is indiscrete). -/
instance instCompleteLattice : CompleteLattice (ClosureSpace X) where
  le t₁ t₂ := ∀ s : Set X, @IsClosed X t₂ s → @IsClosed X t₁ s
  le_refl _ _ hs := hs
  le_trans _ _ _ h₁₂ h₂₃ s hs := h₁₂ s (h₂₃ s hs)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun s ↦ ⟨h₂₁ s, h₁₂ s⟩
  bot := { IsClosed := fun _ ↦ True, isClosed_sInter := fun _ _ ↦ trivial }
  bot_le _ _ _ := trivial
  top := { IsClosed := fun s ↦ s = Set.univ, isClosed_sInter := fun _ h ↦ Set.sInter_eq_univ.mpr h }
  le_top _ _ hs := hs.symm ▸ isClosed_univ
  sup t₁ t₂ :=
    { IsClosed := fun s ↦ @IsClosed X t₁ s ∧ @IsClosed X t₂ s
      isClosed_sInter := fun 𝒮 h ↦
        ⟨@isClosed_sInter X t₁ 𝒮 fun s hs ↦ (h s hs).1,
         @isClosed_sInter X t₂ 𝒮 fun s hs ↦ (h s hs).2⟩ }
  le_sup_left _ _ _ hs := hs.1
  le_sup_right _ _ _ hs := hs.2
  sup_le _ _ _ h₁ h₂ s hs := ⟨h₁ s hs, h₂ s hs⟩
  inf t₁ t₂ := generateFrom {s : Set X | @IsClosed X t₁ s ∨ @IsClosed X t₂ s}
  inf_le_left _ _ _ hs := isClosed_generateFrom_of_mem (Or.inl hs)
  inf_le_right _ _ _ hs := isClosed_generateFrom_of_mem (Or.inr hs)
  le_inf u _ _ h₁ h₂ _ := by
    rintro ⟨𝒮, h𝒮, rfl⟩; exact @isClosed_sInter X u 𝒮 fun v hv ↦ (h𝒮 hv).elim (h₁ v) (h₂ v)
  sSup T :=
    { IsClosed := fun s ↦ ∀ t ∈ T, @IsClosed X t s
      isClosed_sInter := fun 𝒮 h t ht ↦ @isClosed_sInter X t 𝒮 fun s hs ↦ h s hs t ht }
  isLUB_sSup _ := ⟨fun t ht _ hs ↦ hs t ht, fun _ h s hs t ht ↦ h ht s hs⟩
  sInf T := generateFrom {s : Set X | ∃ t ∈ T, @IsClosed X t s}
  isGLB_sInf _ :=
    ⟨fun t ht _ hs ↦ isClosed_generateFrom_of_mem ⟨t, ht, hs⟩,
     fun u h _ ↦ by
       rintro ⟨𝒮, h𝒮, rfl⟩
       exact @isClosed_sInter X u 𝒮 fun v hv ↦ let ⟨_, ht, hvt⟩ := h𝒮 hv; h ht v hvt⟩

/-- Refinement order on `ClosureSpace X`: `t₁ ≤ t₂` iff every `t₂`-closed subset is `t₁`-closed. -/
theorem le_def {t₁ t₂ : ClosureSpace X} :
    t₁ ≤ t₂ ↔ ∀ s : Set X, @IsClosed X t₂ s → @IsClosed X t₁ s := Iff.rfl

/-- Universal property of `ClosureSpace.generateFrom`: `t ≤ generateFrom g` iff every member of `g`
is `t`-closed. -/
theorem le_generateFrom_iff {t : ClosureSpace X} {g : Set (Set X)} :
    t ≤ generateFrom g ↔ ∀ s ∈ g, @IsClosed X t s :=
  ⟨fun h s hs ↦ h s (isClosed_generateFrom_of_mem hs),
   by rintro h _ ⟨𝒮, h𝒮, rfl⟩; exact @isClosed_sInter X t 𝒮 fun u hu ↦ h u (h𝒮 hu)⟩

/-- Every subset of `X` is closed in the discrete closure space `⊥`. -/
@[simp] theorem isClosed_bot (s : Set X) : @IsClosed X ⊥ s := trivial

/-- In the indiscrete closure space `⊤`, a subset `s` is closed if and only if `s = Set.univ`. -/
@[simp] theorem isClosed_top_iff {s : Set X} : @IsClosed X ⊤ s ↔ s = Set.univ := Iff.rfl

/-- A subset `s` is closed in `t₁ ⊔ t₂` iff it is closed in both `t₁` and `t₂`. -/
theorem isClosed_sup_iff {t₁ t₂ : ClosureSpace X} {s : Set X} :
    @IsClosed X (t₁ ⊔ t₂) s ↔ @IsClosed X t₁ s ∧ @IsClosed X t₂ s := Iff.rfl

@[simp] theorem isClosed_sSup_iff {T : Set (ClosureSpace X)} {s : Set X} :
    @IsClosed X (sSup T) s ↔ ∀ t ∈ T, @IsClosed X t s := Iff.rfl

@[simp] theorem isClosed_iSup_iff {ι : Sort*} {t : ι → ClosureSpace X} {s : Set X} :
    @IsClosed X (⨆ i, t i) s ↔ ∀ i, @IsClosed X (t i) s := Set.forall_mem_range

/-- A subset `s` is closed in `t₁ ⊓ t₂` if and only if `s = s₁ ∩ s₂` for some `t₁`-closed `s₁` and
`t₂`-closed `s₂`. -/
theorem isClosed_inf_iff {t₁ t₂ : ClosureSpace X} {s : Set X} :
    @IsClosed X (t₁ ⊓ t₂) s ↔
      ∃ s₁ s₂ : Set X, @IsClosed X t₁ s₁ ∧ @IsClosed X t₂ s₂ ∧ s = s₁ ∩ s₂ := by
  constructor
  · rintro ⟨𝒮, h𝒮, rfl⟩
    refine ⟨⋂₀ {u ∈ 𝒮 | @IsClosed X t₁ u}, ⋂₀ {u ∈ 𝒮 | @IsClosed X t₂ u},
      @isClosed_sInter X t₁ _ fun _ hu ↦ hu.2, @isClosed_sInter X t₂ _ fun _ hu ↦ hu.2, ?_⟩
    ext x; simp only [Set.mem_sInter, Set.mem_inter_iff, Set.mem_ofPred_eq, and_imp]
    exact ⟨fun h ↦ ⟨fun u hu _ ↦ h u hu, fun u hu _ ↦ h u hu⟩,
      fun ⟨h₁, h₂⟩ u hu ↦ (h𝒮 hu).elim (h₁ u hu) (h₂ u hu)⟩
  · rintro ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    exact @IsClosed.inter X (t₁ ⊓ t₂) s₁ s₂
      (le_def.mp inf_le_left s₁ hs₁) (le_def.mp inf_le_right s₂ hs₂)

/-- Closed-set characterization for `sInf T` in `ClosureSpace X`. -/
@[simp] theorem isClosed_sInf_iff {T : Set (ClosureSpace X)} {s : Set X} :
    @IsClosed X (sInf T) s ↔
      ∃ 𝒮 : Set (Set X), (∀ u ∈ 𝒮, ∃ t ∈ T, @IsClosed X t u) ∧ s = ⋂₀ 𝒮 := Iff.rfl

/-- Closed-set characterization for `⨅ i, t i` in `ClosureSpace X`. -/
@[simp] theorem isClosed_iInf_iff {ι : Sort*} {t : ι → ClosureSpace X} {s : Set X} :
    @IsClosed X (⨅ i, t i) s ↔
      ∃ 𝒮 : Set (Set X), (∀ u ∈ 𝒮, ∃ i, @IsClosed X (t i) u) ∧ s = ⋂₀ 𝒮 := by
  rw [iInf, isClosed_sInf_iff]; simp only [Set.mem_range, exists_exists_eq_and]

/-- A collection `𝒞 : Set (Set X)` of subsets of `X` is a *Moore family* if `⋂₀ 𝒮 ∈ 𝒞` for every
subcollection `𝒮 ⊆ 𝒞`. -/
def IsMooreFamily (𝒞 : Set (Set X)) : Prop := ∀ 𝒮 ⊆ 𝒞, ⋂₀ 𝒮 ∈ 𝒞

theorem isMooreFamily_def (𝒞 : Set (Set X)) : IsMooreFamily 𝒞 = (∀ 𝒮 ⊆ 𝒞, ⋂₀ 𝒮 ∈ 𝒞) := rfl

@[grind =]
theorem isMooreFamily_iff {𝒞 : Set (Set X)} : IsMooreFamily 𝒞 ↔ ∀ 𝒮 ⊆ 𝒞, ⋂₀ 𝒮 ∈ 𝒞 := Iff.rfl

/-- Every Moore family on `X` contains `Set.univ`. -/
theorem IsMooreFamily.univ_mem {𝒞 : Set (Set X)} (h𝒞 : IsMooreFamily 𝒞) :
    (Set.univ : Set X) ∈ 𝒞 := by rw [← Set.sInter_empty]; exact h𝒞 ∅ (Set.empty_subset 𝒞)

/-- Every Moore family on `X` is closed under binary intersections. -/
theorem IsMooreFamily.inter_mem {𝒞 : Set (Set X)} (h𝒞 : IsMooreFamily 𝒞) {s t : Set X}
    (hs : s ∈ 𝒞) (ht : t ∈ 𝒞) : s ∩ t ∈ 𝒞 := by
  rw [← Set.sInter_pair]; exact h𝒞 {s, t} (Set.pair_subset hs ht)

/-- The bundled Moore family of closed subsets of a closure space `X`. -/
def closeds (X : Type u) [ClosureSpace X] : {𝒞 : Set (Set X) // IsMooreFamily 𝒞} :=
  ⟨{s : Set X | IsClosed s}, fun 𝒮 h𝒮 ↦ isClosed_sInter 𝒮 h𝒮⟩

theorem closeds_def (X : Type u) [ClosureSpace X] :
    closeds X = ⟨{s : Set X | IsClosed s}, fun 𝒮 h𝒮 ↦ isClosed_sInter 𝒮 h𝒮⟩ := rfl

@[simp, grind =]
theorem mem_closeds_iff [ClosureSpace X] {s : Set X} : s ∈ (closeds X).val ↔ IsClosed s := Iff.rfl

/-- The `ClosureSpace` structure on `X` determined by a bundled Moore family `𝒞`. -/
@[instance_reducible]
def ofMooreFamily (𝒞 : {𝒞 : Set (Set X) // IsMooreFamily 𝒞}) : ClosureSpace X where
  IsClosed s := s ∈ 𝒞.val
  isClosed_sInter 𝒮 h𝒮 := 𝒞.property 𝒮 h𝒮

theorem ofMooreFamily_def (𝒞 : {𝒞 : Set (Set X) // IsMooreFamily 𝒞}) :
    (ofMooreFamily 𝒞).IsClosed = fun s ↦ s ∈ 𝒞.val := rfl

@[simp, grind norm]
theorem isClosed_ofMooreFamily_iff {𝒞 : {𝒞 : Set (Set X) // IsMooreFamily 𝒞}} {s : Set X} :
    @IsClosed X (ofMooreFamily 𝒞) s ↔ s ∈ 𝒞.val := Iff.rfl

@[simp] theorem ofMooreFamily_closeds (t : ClosureSpace X) : ofMooreFamily (@closeds X t) = t :=
  ext fun _ ↦ Iff.rfl

@[simp] theorem closeds_ofMooreFamily (𝒞 : {𝒞 : Set (Set X) // IsMooreFamily 𝒞}) :
    @closeds X (ofMooreFamily 𝒞) = 𝒞 := Subtype.ext rfl

/-- Canonical order isomorphism from `(ClosureSpace X)ᵒᵈ` onto the poset of Moore families
`{𝒞 : Set (Set X) // IsMooreFamily 𝒞}` ordered by subset inclusion. -/
def equivMooreFamily (X : Type u) :
    (ClosureSpace X)ᵒᵈ ≃o {𝒞 : Set (Set X) // IsMooreFamily 𝒞} where
  toFun t := @closeds X (OrderDual.ofDual t)
  invFun 𝒞 := OrderDual.toDual (ofMooreFamily 𝒞)
  left_inv t := congrArg OrderDual.toDual (ofMooreFamily_closeds (OrderDual.ofDual t))
  right_inv := closeds_ofMooreFamily
  map_rel_iff' := Iff.rfl

theorem equivMooreFamily_def (X : Type u) (t : (ClosureSpace X)ᵒᵈ) :
    equivMooreFamily X t = @closeds X (OrderDual.ofDual t) := rfl

@[simp] theorem equivMooreFamily_apply (t : (ClosureSpace X)ᵒᵈ) :
    equivMooreFamily X t = @closeds X (OrderDual.ofDual t) := rfl

@[simp] theorem equivMooreFamily_symm_apply (𝒞 : {𝒞 : Set (Set X) // IsMooreFamily 𝒞}) :
    (equivMooreFamily X).symm 𝒞 = OrderDual.toDual (ofMooreFamily 𝒞) := rfl

end CompleteLatticeAndMoore

/-! ### Closure operation and equivalence with `ClosureOperator (Set X)` -/

section ClosureOperation

variable {X : Type u}

/-- The closure of a subset `s : Set X` in a closure space `X`, defined as the intersection of all
closed supersets of `s`. -/
def closure [ClosureSpace X] (s : Set X) : Set X := ⋂₀ {t : Set X | IsClosed t ∧ s ⊆ t}

section WithClosureSpace

variable [ClosureSpace X]

theorem closure_def (s : Set X) : closure s = ⋂₀ {t : Set X | IsClosed t ∧ s ⊆ t} := rfl

/-- Membership in `ClosureSpace.closure s`: `x ∈ closure s` iff `x` belongs to every closed
superset of `s`. -/
theorem mem_closure_iff {s : Set X} {x : X} :
    x ∈ closure s ↔ ∀ t : Set X, IsClosed t → s ⊆ t → x ∈ t := by
  simp only [closure_def, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

/-- Bounded indexed-intersection formula for `ClosureSpace.closure`. -/
theorem closure_eq_biInter (s : Set X) :
    closure s = ⋂ (t : Set X) (_ : IsClosed t) (_ : s ⊆ t), t := by ext x; simp [mem_closure_iff]

/-- Extensivity of closure: `s ⊆ closure s`. -/
theorem subset_closure {s : Set X} : s ⊆ closure s := fun _ hx _ ht ↦ ht.2 hx

/-- The closure `closure s` of any subset `s` is closed. -/
@[simp] theorem isClosed_closure {s : Set X} : IsClosed (closure s) :=
  isClosed_sInter _ fun _ ht ↦ ht.1

/-- Minimality of `closure s`: if `s ⊆ t` and `t` is closed, then `closure s ⊆ t`. -/
theorem closure_minimal {s t : Set X} (h₁ : s ⊆ t) (h₂ : IsClosed t) : closure s ⊆ t :=
  Set.sInter_subset_of_mem ⟨h₂, h₁⟩

/-- A closed set equals its own closure. -/
theorem IsClosed.closure_eq {s : Set X} (hs : IsClosed s) : closure s = s :=
  Set.Subset.antisymm (closure_minimal Set.Subset.rfl hs) subset_closure

/-- A subset `s` is closed if and only if `closure s = s`. -/
theorem isClosed_iff_closure_eq {s : Set X} : IsClosed s ↔ closure s = s :=
  ⟨IsClosed.closure_eq, fun h ↦ h ▸ isClosed_closure⟩

/-- A subset `s` is closed if and only if `closure s ⊆ s`. -/
theorem isClosed_iff_closure_subset {s : Set X} : IsClosed s ↔ closure s ⊆ s :=
  ⟨fun hs ↦ hs.closure_eq.le, fun h ↦ isClosed_iff_closure_eq.mpr (h.antisymm subset_closure)⟩

/-- Idempotence of closure: `closure (closure s) = closure s`. -/
@[simp] theorem closure_closure (s : Set X) : closure (closure s) = closure s :=
  isClosed_closure.closure_eq

/-- Monotonicity of closure with respect to subset inclusion. -/
@[gcongr, mono]
theorem closure_mono {s t : Set X} (h : s ⊆ t) : closure s ⊆ closure t :=
  closure_minimal (h.trans subset_closure) isClosed_closure

/-- The closure of `Set.univ` is `Set.univ`. -/
@[simp] theorem closure_univ : closure (Set.univ : Set X) = Set.univ := isClosed_univ.closure_eq

end WithClosureSpace

/-- In the discrete closure space `⊥`, every subset equals its closure. -/
@[simp] theorem closure_bot (s : Set X) : @closure X ⊥ s = s := @IsClosed.closure_eq X ⊥ s trivial

/-- In the indiscrete closure space `⊤`, the closure of every subset `s` equals `Set.univ`. -/
@[simp] theorem closure_top (s : Set X) : @closure X ⊤ s = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true, @mem_closure_iff X ⊤]
  intro t ht _; rw [isClosed_top_iff.mp ht]; trivial

/-- In the indiscrete closure space `⊤`, the closure of `∅` is `Set.univ`. -/
theorem closure_top_empty : @closure X ⊤ (∅ : Set X) = Set.univ := closure_top ∅

/-- Order characterization via closures: `t₁ ≤ t₂` iff `closure[t₁] s ⊆ closure[t₂] s` for all
`s : Set X`. -/
theorem le_iff_closure_subset {t₁ t₂ : ClosureSpace X} :
    t₁ ≤ t₂ ↔ ∀ s : Set X, @closure X t₁ s ⊆ @closure X t₂ s :=
  ⟨fun h s ↦ @closure_minimal X t₁ s (@closure X t₂ s)
      (@subset_closure X t₂ s) (h _ (@isClosed_closure X t₂ s)),
   fun h s hs ↦ (@isClosed_iff_closure_subset X t₁ s).mpr
      ((h s).trans (@IsClosed.closure_eq X t₂ s hs).le)⟩

/-- Extensionality of `ClosureSpace` structures via their closure operations. -/
theorem ext_closure {t₁ t₂ : ClosureSpace X}
    (h : ∀ s : Set X, @closure X t₁ s = @closure X t₂ s) : t₁ = t₂ :=
  le_antisymm (le_iff_closure_subset.mpr fun s ↦ (h s).le)
    (le_iff_closure_subset.mpr fun s ↦ (h s).ge)

/-- The order-theoretic `ClosureOperator (Set X)` associated to a `ClosureSpace X`. -/
def closureOperator (X : Type u) [ClosureSpace X] : ClosureOperator (Set X) where
  toFun := closure
  monotone' _ _ h := closure_mono h
  le_closure' _ := subset_closure
  idempotent' := closure_closure
  IsClosed := IsClosed
  isClosed_iff := isClosed_iff_closure_eq

theorem closureOperator_def (X : Type u) [ClosureSpace X] :
    ⇑(closureOperator X) = @closure X _ := rfl

@[simp, grind =]
theorem closureOperator_apply [ClosureSpace X] (s : Set X) : closureOperator X s = closure s := rfl

@[simp, grind =]
theorem isClosed_closureOperator_iff [ClosureSpace X] {s : Set X} :
    (closureOperator X).IsClosed s ↔ IsClosed s := Iff.rfl

/-- The `ClosureSpace X` structure induced by an order-theoretic `ClosureOperator (Set X)`. -/
@[instance_reducible]
def ofClosureOperator (c : ClosureOperator (Set X)) : ClosureSpace X where
  IsClosed := c.IsClosed
  isClosed_sInter _ h := c.sInf_isClosed h

theorem ofClosureOperator_def (c : ClosureOperator (Set X)) :
    (ofClosureOperator c).IsClosed = c.IsClosed := rfl

@[simp, grind norm]
theorem isClosed_ofClosureOperator_iff (c : ClosureOperator (Set X)) {s : Set X} :
    @IsClosed X (ofClosureOperator c) s ↔ c.IsClosed s := Iff.rfl

@[simp, grind norm]
theorem closure_ofClosureOperator (c : ClosureOperator (Set X)) (s : Set X) :
    @closure X (ofClosureOperator c) s = c s :=
  Set.Subset.antisymm
    (@closure_minimal X (ofClosureOperator c) s (c s) (c.le_closure s) (c.isClosed_closure s))
    (c.closure_min (@subset_closure X (ofClosureOperator c) s)
      (@isClosed_closure X (ofClosureOperator c) s))

@[simp] theorem ofClosureOperator_closureOperator (t : ClosureSpace X) :
    ofClosureOperator (@closureOperator X t) = t := ext fun _ ↦ Iff.rfl

@[simp] theorem closureOperator_ofClosureOperator (c : ClosureOperator (Set X)) :
    @closureOperator X (ofClosureOperator c) = c :=
  ClosureOperator.ext _ _ (closure_ofClosureOperator c)

/-- Canonical order isomorphism `ClosureSpace X ≃o ClosureOperator (Set X)` between closure space
structures on `X` (ordered by refinement) and closure operators on `Set X` (ordered pointwise). -/
def equivClosureOperator (X : Type u) : ClosureSpace X ≃o ClosureOperator (Set X) where
  toFun t := @closureOperator X t
  invFun := ofClosureOperator
  left_inv := ofClosureOperator_closureOperator
  right_inv := closureOperator_ofClosureOperator
  map_rel_iff' := le_iff_closure_subset.symm

theorem equivClosureOperator_def (X : Type u) (t : ClosureSpace X) :
    equivClosureOperator X t = @closureOperator X t := rfl

@[simp] theorem equivClosureOperator_apply (t : ClosureSpace X) :
    equivClosureOperator X t = @closureOperator X t := rfl

@[simp] theorem equivClosureOperator_symm_apply (c : ClosureOperator (Set X)) :
    (equivClosureOperator X).symm c = ofClosureOperator c := rfl

end ClosureOperation

/-! ### Open subsets and morphisms (`IsClosureMap`, `ClosureMap`, `IsClosedMap`, `IsOpenMap`) -/

section OpenSetsAndMorphisms

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- A subset `s : Set X` of a closure space `X` is *open* if its complement `sᶜ` is closed. -/
def IsOpen [ClosureSpace X] (s : Set X) : Prop := IsClosed sᶜ

section OpenSets

variable [ClosureSpace X]

theorem isOpen_def (s : Set X) : IsOpen s = IsClosed sᶜ := rfl

theorem isOpen_iff {s : Set X} : IsOpen s ↔ IsClosed sᶜ := Iff.rfl

/-- Complement duality: `sᶜ` is open if and only if `s` is closed. -/
@[simp, grind =]
theorem isOpen_compl_iff {s : Set X} : IsOpen sᶜ ↔ IsClosed s := by rw [isOpen_iff, compl_compl]

/-- Complement duality: `sᶜ` is closed if and only if `s` is open. -/
@[simp, grind =]
theorem isClosed_compl_iff {s : Set X} : IsClosed sᶜ ↔ IsOpen s := Iff.rfl

/-- The empty subset `∅` is open in every closure space, since `∅ᶜ = Set.univ` is closed. -/
@[simp] theorem isOpen_empty : IsOpen (∅ : Set X) := by
  rw [isOpen_iff, Set.compl_empty]; exact isClosed_univ

/-- Binary unions of open sets in a closure space are open. -/
theorem IsOpen.union {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∪ t) := by
  rw [isOpen_iff, Set.compl_union]; exact hs.inter ht

/-- Arbitrary set-indexed unions of open sets in a closure space are open. -/
theorem isOpen_sUnion (𝒮 : Set (Set X)) (h𝒮 : ∀ s ∈ 𝒮, IsOpen s) : IsOpen (⋃₀ 𝒮) := by
  rw [isOpen_iff, Set.compl_sUnion]; refine isClosed_sInter _ ?_
  rintro _ ⟨s, hs, rfl⟩; exact h𝒮 s hs

/-- Arbitrary family-indexed unions of open sets in a closure space are open. -/
theorem isOpen_iUnion {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsOpen (f i)) :
    IsOpen (⋃ i, f i) := by
  rw [isOpen_iff, Set.compl_iUnion]; exact isClosed_iInter fun i ↦ hf i

/-- Bounded indexed unions of open sets in a closure space are open. -/
theorem isOpen_biUnion {ι : Sort*} {p : ι → Prop} {f : ∀ i, p i → Set X}
    (hf : ∀ i (hi : p i), IsOpen (f i hi)) : IsOpen (⋃ (i) (hi : p i), f i hi) :=
  isOpen_iUnion fun i ↦ isOpen_iUnion fun hi ↦ hf i hi

end OpenSets

/-- A function `f : X → Y` between closure spaces is a *closure map* (morphism of closure spaces)
if the preimage `f ⁻¹' s` of every closed subset `s ⊆ Y` is closed in `X`. -/
def IsClosureMap [ClosureSpace X] [ClosureSpace Y] (f : X → Y) : Prop :=
  ∀ s : Set Y, IsClosed s → IsClosed (f ⁻¹' s)

section MorphismDefs

variable [ClosureSpace X] [ClosureSpace Y] [ClosureSpace Z]

theorem isClosureMap_def (f : X → Y) :
    IsClosureMap f = ∀ s : Set Y, IsClosed s → IsClosed (f ⁻¹' s) := rfl

@[grind =]
theorem isClosureMap_iff {f : X → Y} :
    IsClosureMap f ↔ ∀ s : Set Y, IsClosed s → IsClosed (f ⁻¹' s) := Iff.rfl

/-- Open-set preimage characterization of `ClosureSpace.IsClosureMap`. -/
theorem isClosureMap_iff_isOpen_preimage {f : X → Y} :
    IsClosureMap f ↔ ∀ s : Set Y, IsOpen s → IsOpen (f ⁻¹' s) :=
  ⟨fun hf s hs ↦ hf sᶜ hs, fun hf s hs ↦ by simpa using hf sᶜ (isOpen_compl_iff.mpr hs)⟩

/-- Preimages of open sets under a closure map are open. -/
theorem IsClosureMap.isOpen_preimage {f : X → Y} (hf : IsClosureMap f) {s : Set Y}
    (hs : IsOpen s) : IsOpen (f ⁻¹' s) :=
  isClosureMap_iff_isOpen_preimage.mp hf s hs

/-- The identity map on any closure space is a closure map. -/
theorem IsClosureMap.id : IsClosureMap (_root_.id : X → X) := fun _ hs ↦ hs

/-- Composition of closure maps is a closure map. -/
theorem IsClosureMap.comp {g : Y → Z} {f : X → Y}
    (hg : IsClosureMap g) (hf : IsClosureMap f) : IsClosureMap (g ∘ f) :=
  fun s hs ↦ hf (g ⁻¹' s) (hg s hs)

end MorphismDefs

/-- Bundled morphism of closure spaces from `X` to `Y`. -/
@[ext]
structure ClosureMap (X : Type u) (Y : Type v) [ClosureSpace X] [ClosureSpace Y] where
  /-- The underlying function of a morphism of closure spaces. -/
  toFun : X → Y
  /-- Preimages of closed subsets under `toFun` are closed. -/
  isClosureMap' : IsClosureMap toFun

namespace ClosureMap

variable [ClosureSpace X] [ClosureSpace Y] [ClosureSpace Z]

/-- `FunLike` coercion of a bundled `ClosureMap` to its underlying function. -/
instance instFunLike : FunLike (ClosureMap X Y) X Y where
  coe := ClosureMap.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe (f : ClosureMap X Y) : f.toFun = ⇑f := rfl

@[simp, grind =]
theorem coe_mk (f : X → Y) (hf : IsClosureMap f) : ⇑(⟨f, hf⟩ : ClosureMap X Y) = f := rfl

/-- The underlying function of any `ClosureMap` satisfies `ClosureSpace.IsClosureMap`. -/
@[simp] theorem isClosureMap (f : ClosureMap X Y) : IsClosureMap ⇑f := f.isClosureMap'

variable (X) in
/-- Identity bundled morphism on a closure space `X`. -/
def id : ClosureMap X X := ⟨_root_.id, IsClosureMap.id⟩

theorem id_def : ClosureMap.id X = ⟨_root_.id, IsClosureMap.id⟩ := rfl

@[simp, norm_cast] theorem coe_id : ⇑(ClosureMap.id X) = _root_.id := rfl

@[simp] theorem id_apply (x : X) : ClosureMap.id X x = x := rfl

/-- Composition of bundled morphisms of closure spaces. -/
def comp (g : ClosureMap Y Z) (f : ClosureMap X Y) : ClosureMap X Z :=
  ⟨g.toFun ∘ f.toFun, g.isClosureMap'.comp f.isClosureMap'⟩

theorem comp_def (g : ClosureMap Y Z) (f : ClosureMap X Y) :
    g.comp f = ⟨g.toFun ∘ f.toFun, g.isClosureMap'.comp f.isClosureMap'⟩ := rfl

@[simp] theorem coe_comp (g : ClosureMap Y Z) (f : ClosureMap X Y) : ⇑(g.comp f) = ⇑g ∘ ⇑f := rfl

@[simp]
theorem comp_apply (g : ClosureMap Y Z) (f : ClosureMap X Y) (x : X) : g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f : ClosureMap X Y) : f.comp (ClosureMap.id X) = f := rfl

@[simp] theorem id_comp (f : ClosureMap X Y) : (ClosureMap.id Y).comp f = f := rfl

@[simp] theorem comp_assoc {W : Type*} [ClosureSpace W]
    (h : ClosureMap Z W) (g : ClosureMap Y Z) (f : ClosureMap X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end ClosureMap

section Characterizations

variable [ClosureSpace X] [ClosureSpace Y] [ClosureSpace Z]

/-- A map `f : X → Y` is a closure map if and only if `closure (f ⁻¹' s) ⊆ f ⁻¹' closure s` for
every `s : Set Y`. -/
theorem isClosureMap_iff_closure_preimage_subset {f : X → Y} :
    IsClosureMap f ↔ ∀ s : Set Y, closure (f ⁻¹' s) ⊆ f ⁻¹' closure s :=
  ⟨fun hf s ↦ closure_minimal (Set.preimage_mono subset_closure) (hf (closure s) isClosed_closure),
   fun h s hs ↦ isClosed_iff_closure_subset.mpr ((h s).trans (by rw [hs.closure_eq]))⟩

/-- A map `f : X → Y` is a closure map if and only if `f '' closure (f ⁻¹' s) ⊆ closure s` for
every `s : Set Y`. -/
theorem isClosureMap_iff_image_closure_preimage_subset {f : X → Y} :
    IsClosureMap f ↔ ∀ s : Set Y, f '' closure (f ⁻¹' s) ⊆ closure s := by
  simp only [isClosureMap_iff_closure_preimage_subset, Set.image_subset_iff]

/-- A map `f : X → Y` is a closure map if and only if `f '' closure t ⊆ closure (f '' t)` for
every `t : Set X`. -/
theorem isClosureMap_iff_image_closure_subset {f : X → Y} :
    IsClosureMap f ↔ ∀ t : Set X, f '' closure t ⊆ closure (f '' t) := by
  rw [isClosureMap_iff_closure_preimage_subset]
  exact ⟨fun h t ↦ Set.image_subset_iff.mpr
      ((closure_mono (Set.subset_preimage_image f t)).trans (h (f '' t))),
    fun h s ↦ Set.image_subset_iff.mp
      ((h (f ⁻¹' s)).trans (closure_mono (Set.image_preimage_subset f s)))⟩

/-- A map `f : X → Y` is a closure map if and only if `closure t ⊆ f ⁻¹' closure (f '' t)` for
every `t : Set X`. -/
theorem isClosureMap_iff_closure_subset_preimage_closure_image {f : X → Y} :
    IsClosureMap f ↔ ∀ t : Set X, closure t ⊆ f ⁻¹' closure (f '' t) := by
  simp only [isClosureMap_iff_image_closure_subset, Set.image_subset_iff]

/-- Five-way equivalence characterizing `ClosureSpace.IsClosureMap f` for `f : X → Y`. -/
theorem isClosureMap_tfae (f : X → Y) :
    List.TFAE
      [IsClosureMap f,
       ∀ s : Set Y, closure (f ⁻¹' s) ⊆ f ⁻¹' closure s,
       ∀ s : Set Y, f '' closure (f ⁻¹' s) ⊆ closure s,
       ∀ t : Set X, f '' closure t ⊆ closure (f '' t),
       ∀ t : Set X, closure t ⊆ f ⁻¹' closure (f '' t)] := by
  refine List.tfae_of_forall (b := IsClosureMap f) ?_
  rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩)
  · exact Iff.rfl
  · exact isClosureMap_iff_closure_preimage_subset.symm
  · exact isClosureMap_iff_image_closure_preimage_subset.symm
  · exact isClosureMap_iff_image_closure_subset.symm
  · exact isClosureMap_iff_closure_subset_preimage_closure_image.symm

/-- For a closure map `f`, `closure (f ⁻¹' s) ⊆ f ⁻¹' closure s`. -/
theorem IsClosureMap.closure_preimage_subset {f : X → Y} (hf : IsClosureMap f) (s : Set Y) :
    closure (f ⁻¹' s) ⊆ f ⁻¹' closure s := isClosureMap_iff_closure_preimage_subset.mp hf s

/-- For a closure map `f`, `f '' closure (f ⁻¹' s) ⊆ closure s`. -/
theorem IsClosureMap.image_closure_preimage_subset {f : X → Y} (hf : IsClosureMap f) (s : Set Y) :
    f '' closure (f ⁻¹' s) ⊆ closure s := isClosureMap_iff_image_closure_preimage_subset.mp hf s

/-- For a closure map `f`, `f '' closure t ⊆ closure (f '' t)`. -/
theorem IsClosureMap.image_closure_subset {f : X → Y} (hf : IsClosureMap f) (t : Set X) :
    f '' closure t ⊆ closure (f '' t) := isClosureMap_iff_image_closure_subset.mp hf t

/-- For a closure map `f`, `closure t ⊆ f ⁻¹' closure (f '' t)`. -/
theorem IsClosureMap.closure_subset_preimage_closure_image {f : X → Y} (hf : IsClosureMap f)
    (t : Set X) : closure t ⊆ f ⁻¹' closure (f '' t) :=
  isClosureMap_iff_closure_subset_preimage_closure_image.mp hf t

/-- A function `f : X → Y` between closure spaces is a *closed map* if the direct image `f '' t` of
every closed subset `t ⊆ X` is closed in `Y`. -/
def IsClosedMap (f : X → Y) : Prop := ∀ t : Set X, IsClosed t → IsClosed (f '' t)

theorem isClosedMap_def (f : X → Y) :
    IsClosedMap f = ∀ t : Set X, IsClosed t → IsClosed (f '' t) := rfl

@[grind =]
theorem isClosedMap_iff {f : X → Y} :
    IsClosedMap f ↔ ∀ t : Set X, IsClosed t → IsClosed (f '' t) := Iff.rfl

/-- The identity map on any closure space is a closed map. -/
theorem IsClosedMap.id : IsClosedMap (_root_.id : X → X) := fun _ ht ↦ by simpa using ht

/-- Composition of closed maps between closure spaces is a closed map. -/
theorem IsClosedMap.comp {g : Y → Z} {f : X → Y}
    (hg : IsClosedMap g) (hf : IsClosedMap f) : IsClosedMap (g ∘ f) := fun t ht ↦ by
  rw [Set.image_comp]; exact hg (f '' t) (hf t ht)

/-- A map `f : X → Y` between closure spaces is a closed map if and only if
`closure (f '' t) ⊆ f '' closure t` for every `t : Set X`. -/
theorem isClosedMap_iff_closure_image_subset {f : X → Y} :
    IsClosedMap f ↔ ∀ t : Set X, closure (f '' t) ⊆ f '' closure t :=
  ⟨fun hf t ↦ closure_minimal (Set.image_mono subset_closure) (hf (closure t) isClosed_closure),
   fun h t ht ↦ isClosed_iff_closure_subset.mpr ((h t).trans (by rw [ht.closure_eq]))⟩

/-- A closure map `f : X → Y` is a closed map if and only if `f '' closure t = closure (f '' t)`
for every `t : Set X`. -/
theorem IsClosureMap.isClosedMap_iff_image_closure_eq {f : X → Y} (hf : IsClosureMap f) :
    IsClosedMap f ↔ ∀ t : Set X, f '' closure t = closure (f '' t) := by
  rw [isClosedMap_iff_closure_image_subset]
  exact forall_congr' fun t ↦
    ⟨fun h ↦ Set.Subset.antisymm (hf.image_closure_subset t) h, fun h ↦ h.ge⟩

/-- Three-way characterization of closedness for a closure map `f : X → Y`. -/
theorem IsClosureMap.isClosedMap_tfae {f : X → Y} (hf : IsClosureMap f) :
    List.TFAE
      [IsClosedMap f,
       ∀ t : Set X, closure (f '' t) ⊆ f '' closure t,
       ∀ t : Set X, f '' closure t = closure (f '' t)] := by
  refine List.tfae_of_forall (b := IsClosedMap f) ?_
  rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩)
  · exact Iff.rfl
  · exact isClosedMap_iff_closure_image_subset.symm
  · exact (hf.isClosedMap_iff_image_closure_eq).symm

/-- A function `f : X → Y` between closure spaces is an *open map* if the direct image `f '' t` of
every open subset `t ⊆ X` is open in `Y`. -/
def IsOpenMap (f : X → Y) : Prop := ∀ t : Set X, IsOpen t → IsOpen (f '' t)

theorem isOpenMap_def (f : X → Y) :
    IsOpenMap f = ∀ t : Set X, IsOpen t → IsOpen (f '' t) := rfl

@[grind =]
theorem isOpenMap_iff {f : X → Y} :
    IsOpenMap f ↔ ∀ t : Set X, IsOpen t → IsOpen (f '' t) := Iff.rfl

/-- Complement characterization of `ClosureSpace.IsOpenMap`: `f` is open iff `(f '' t)ᶜ` is closed
whenever `tᶜ` is closed. -/
theorem isOpenMap_iff_isClosed_compl {f : X → Y} :
    IsOpenMap f ↔ ∀ t : Set X, IsClosed tᶜ → IsClosed (f '' t)ᶜ := Iff.rfl

/-- The identity map on any closure space is an open map. -/
theorem IsOpenMap.id : IsOpenMap (_root_.id : X → X) := fun _ ht ↦ by simpa using ht

/-- Composition of open maps between closure spaces is an open map. -/
theorem IsOpenMap.comp {g : Y → Z} {f : X → Y}
    (hg : IsOpenMap g) (hf : IsOpenMap f) : IsOpenMap (g ∘ f) := fun t ht ↦ by
  rw [Set.image_comp]; exact hg (f '' t) (hf t ht)

/-- A map `f : X → Y` between closure spaces is an open map if and only if
`closure s ⊆ (f '' (closure (f ⁻¹' s))ᶜ)ᶜ` for every `s : Set Y`. -/
theorem isOpenMap_iff_closure_subset_compl_image {f : X → Y} :
    IsOpenMap f ↔ ∀ s : Set Y, closure s ⊆ (f '' (closure (f ⁻¹' s))ᶜ)ᶜ := by
  constructor
  · intro hf s
    refine closure_minimal ?_ (hf (closure (f ⁻¹' s))ᶜ (isOpen_compl_iff.mpr isClosed_closure))
    rw [Set.subset_compl_comm, Set.image_subset_iff, Set.preimage_compl, Set.compl_subset_compl]
    exact subset_closure
  · intro h t ht; rw [isOpen_iff]
    refine isClosed_iff_closure_subset.mpr ((h (f '' t)ᶜ).trans ?_)
    rw [Set.compl_subset_compl]; refine Set.image_mono ?_; rw [Set.subset_compl_comm]
    refine closure_minimal ?_ ht; rw [Set.preimage_compl, Set.compl_subset_compl]
    exact Set.subset_preimage_image f t

/-- A map `f : X → Y` between closure spaces is an open map if and only if
`f ⁻¹' closure s ⊆ closure (f ⁻¹' s)` for every `s : Set Y`. -/
theorem isOpenMap_iff_preimage_closure_subset {f : X → Y} :
    IsOpenMap f ↔ ∀ s : Set Y, f ⁻¹' closure s ⊆ closure (f ⁻¹' s) := by
  rw [isOpenMap_iff_closure_subset_compl_image]; refine forall_congr' fun s ↦ ?_
  rw [Set.subset_compl_comm, Set.image_subset_iff, Set.preimage_compl, Set.compl_subset_compl]

/-- A closure map `f : X → Y` is an open map if and only if
`closure (f ⁻¹' s) = f ⁻¹' closure s` for every `s : Set Y`. -/
theorem IsClosureMap.isOpenMap_iff_closure_preimage_eq {f : X → Y} (hf : IsClosureMap f) :
    IsOpenMap f ↔ ∀ s : Set Y, closure (f ⁻¹' s) = f ⁻¹' closure s := by
  rw [isOpenMap_iff_preimage_closure_subset]
  exact forall_congr' fun s ↦
    ⟨fun h ↦ Set.Subset.antisymm (hf.closure_preimage_subset s) h, fun h ↦ h.ge⟩

/-- Four-way characterization of openness for a closure map `f : X → Y`. -/
theorem IsClosureMap.isOpenMap_tfae {f : X → Y} (hf : IsClosureMap f) :
    List.TFAE
      [IsOpenMap f,
       ∀ s : Set Y, closure s ⊆ (f '' (closure (f ⁻¹' s))ᶜ)ᶜ,
       ∀ s : Set Y, f ⁻¹' closure s ⊆ closure (f ⁻¹' s),
       ∀ s : Set Y, closure (f ⁻¹' s) = f ⁻¹' closure s] := by
  refine List.tfae_of_forall (b := IsOpenMap f) ?_
  rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩)
  · exact Iff.rfl
  · exact isOpenMap_iff_closure_subset_compl_image.symm
  · exact isOpenMap_iff_preimage_closure_subset.symm
  · exact (hf.isOpenMap_iff_closure_preimage_eq).symm

end Characterizations

end OpenSetsAndMorphisms

/-! ### Induced, coinduced, and subspace closure spaces -/

section InducedCoinducedSubspace

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The *induced* (initial) `ClosureSpace` structure on `X` pulled back along `f : X → Y` from
`tY : ClosureSpace Y`, whose closed subsets are preimages `f ⁻¹' s` of `tY`-closed subsets `s`. -/
@[instance_reducible]
def induced (f : X → Y) (tY : ClosureSpace Y) : ClosureSpace X where
  IsClosed t := ∃ s : Set Y, @IsClosed Y tY s ∧ t = f ⁻¹' s
  isClosed_sInter 𝒮 h𝒮 := by
    refine ⟨⋂₀ {u : Set Y | @IsClosed Y tY u ∧ ⋂₀ 𝒮 ⊆ f ⁻¹' u},
      @isClosed_sInter Y tY _ fun _ hu ↦ hu.1, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx; simp only [Set.mem_preimage, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]
      exact fun u _ hu ↦ hu hx
    · intro x hx t ht; obtain ⟨u, hu, rfl⟩ := h𝒮 t ht
      simp only [Set.mem_preimage, Set.mem_sInter, Set.mem_ofPred_eq, and_imp] at hx
      exact hx u hu (Set.sInter_subset_of_mem ht)

theorem induced_def (f : X → Y) (tY : ClosureSpace Y) :
    (induced f tY).IsClosed = fun t ↦ ∃ s : Set Y, @IsClosed Y tY s ∧ t = f ⁻¹' s := rfl

/-- Closed-subset characterization in `ClosureSpace.induced f tY`. -/
@[grind norm]
theorem isClosed_induced_iff {f : X → Y} {tY : ClosureSpace Y} {t : Set X} :
    @IsClosed X (induced f tY) t ↔ ∃ s : Set Y, @IsClosed Y tY s ∧ t = f ⁻¹' s := Iff.rfl

/-- Explicit formula for the closure of `t : Set X` in `ClosureSpace.induced f tY`. -/
theorem closure_induced (f : X → Y) (tY : ClosureSpace Y) (t : Set X) :
    @closure X (induced f tY) t = f ⁻¹' @closure Y tY (f '' t) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact @closure_minimal X (induced f tY) t _
      ((Set.subset_preimage_image f t).trans (Set.preimage_mono (@subset_closure Y tY (f '' t))))
      ⟨@closure Y tY (f '' t), @isClosed_closure Y tY (f '' t), rfl⟩
  · obtain ⟨s, hs, hcl⟩ := @isClosed_closure X (induced f tY) t
    have hsub : t ⊆ f ⁻¹' s := hcl ▸ @subset_closure X (induced f tY) t
    rw [hcl]
    exact Set.preimage_mono (@closure_minimal Y tY (f '' t) s (Set.image_subset_iff.mpr hsub) hs)

/-- For any `f : X → Y` and `tY : ClosureSpace Y`, `f` is a closure map from `induced f tY` to
`tY`. -/
theorem isClosureMap_induced_dom (f : X → Y) (tY : ClosureSpace Y) :
    @IsClosureMap X Y (induced f tY) tY f := fun s hs ↦ ⟨s, hs, rfl⟩

/-- Universal property of `ClosureSpace.induced`: `g : Z → X` is a closure map into `induced f tY`
if and only if `f ∘ g : Z → Y` is a closure map into `tY`. -/
theorem isClosureMap_induced_iff [tZ : ClosureSpace Z] {f : X → Y} {tY : ClosureSpace Y}
    {g : Z → X} : @IsClosureMap Z X tZ (induced f tY) g ↔ @IsClosureMap Z Y tZ tY (f ∘ g) :=
  ⟨fun hg ↦ @IsClosureMap.comp Z X Y tZ (induced f tY) tY f g
      (isClosureMap_induced_dom f tY) hg,
   by rintro hfg _ ⟨s, hs, rfl⟩; exact hfg s hs⟩

/-- A map `f : X → Y` is a closure map from `tX` to `tY` if and only if `tX ≤ induced f tY`. -/
theorem isClosureMap_iff_le_induced {tX : ClosureSpace X} {tY : ClosureSpace Y} {f : X → Y} :
    @IsClosureMap X Y tX tY f ↔ tX ≤ induced f tY :=
  ⟨by rintro hf _ ⟨s, hs, rfl⟩; exact hf s hs, fun h s hs ↦ h (f ⁻¹' s) ⟨s, hs, rfl⟩⟩

/-- The *coinduced* (final) `ClosureSpace` structure on `Y` pushed forward along `f : X → Y` from
`tX : ClosureSpace X`, whose closed subsets are those `s : Set Y` with `f ⁻¹' s` closed in `tX`. -/
@[instance_reducible]
def coinduced (f : X → Y) (tX : ClosureSpace X) : ClosureSpace Y where
  IsClosed s := @IsClosed X tX (f ⁻¹' s)
  isClosed_sInter 𝒮 h𝒮 := by
    rw [Set.preimage_sInter]; exact @isClosed_biInter X tX _ _ _ fun s hs ↦ h𝒮 s hs

theorem coinduced_def (f : X → Y) (tX : ClosureSpace X) :
    (coinduced f tX).IsClosed = fun s ↦ @IsClosed X tX (f ⁻¹' s) := rfl

/-- Closed-subset characterization in `ClosureSpace.coinduced f tX`. -/
@[grind norm]
theorem isClosed_coinduced_iff {f : X → Y} {tX : ClosureSpace X} {s : Set Y} :
    @IsClosed Y (coinduced f tX) s ↔ @IsClosed X tX (f ⁻¹' s) := Iff.rfl

/-- For any `f : X → Y` and `tX : ClosureSpace X`, `f` is a closure map from `tX` to
`coinduced f tX`. -/
theorem isClosureMap_coinduced_cod (f : X → Y) (tX : ClosureSpace X) :
    @IsClosureMap X Y tX (coinduced f tX) f := fun _ hs ↦ hs

/-- Universal property of `ClosureSpace.coinduced`: `g : Y → Z` is a closure map out of
`coinduced f tX` if and only if `g ∘ f : X → Z` is a closure map out of `tX`. -/
theorem isClosureMap_coinduced_iff [tZ : ClosureSpace Z] {f : X → Y} {tX : ClosureSpace X}
    {g : Y → Z} : @IsClosureMap Y Z (coinduced f tX) tZ g ↔ @IsClosureMap X Z tX tZ (g ∘ f) :=
  Iff.rfl

/-- A map `f : X → Y` is a closure map from `tX` to `tY` if and only if `coinduced f tX ≤ tY`. -/
theorem isClosureMap_iff_coinduced_le {tX : ClosureSpace X} {tY : ClosureSpace Y} {f : X → Y} :
    @IsClosureMap X Y tX tY f ↔ coinduced f tX ≤ tY := Iff.rfl

/-- Adjointness equivalence `coinduced f tX ≤ tY ↔ tX ≤ induced f tY` in the refinement order. -/
theorem coinduced_le_iff_le_induced {f : X → Y} {tX : ClosureSpace X} {tY : ClosureSpace Y} :
    coinduced f tX ≤ tY ↔ tX ≤ induced f tY :=
  (@isClosureMap_iff_coinduced_le X Y tX tY f).symm.trans isClosureMap_iff_le_induced

/-- For every `f : X → Y`, `(coinduced f, induced f)` forms a monotone Galois connection between
`ClosureSpace X` and `ClosureSpace Y`. -/
theorem gc_coinduced_induced (f : X → Y) : GaloisConnection (coinduced f) (induced f) :=
  fun _ _ ↦ coinduced_le_iff_le_induced

/-- Subspace `ClosureSpace` instance on `↥S` (`S : Set X`), induced along `Subtype.val`. -/
instance instSubtype [ClosureSpace X] (S : Set X) : ClosureSpace ↥S :=
  induced Subtype.val ‹ClosureSpace X›

/-- Closed-subset characterization in a subspace `↥S` of a closure space `X`. -/
theorem isClosed_subtype_iff [ClosureSpace X] {S : Set X} {u : Set ↥S} :
    IsClosed u ↔ ∃ s : Set X, IsClosed s ∧ u = Subtype.val ⁻¹' s := Iff.rfl

/-- Closure formula in a subspace `↥S` of a closure space `X`. -/
theorem closure_subtype [ClosureSpace X] {S : Set X} (u : Set ↥S) :
    closure u = Subtype.val ⁻¹' closure (Subtype.val '' u) :=
  closure_induced Subtype.val ‹ClosureSpace X› u

/-- Direct image in `X` of the subspace closure of `u : Set ↥S`:
`Subtype.val '' closure u = S ∩ closure (Subtype.val '' u)`. -/
theorem image_val_closure_subtype [ClosureSpace X] {S : Set X} (u : Set ↥S) :
    Subtype.val '' closure u = S ∩ closure (Subtype.val '' u) := by
  rw [closure_subtype, Subtype.image_preimage_coe]

/-- The subspace inclusion `Subtype.val : ↥S → X` is a closure map. -/
theorem isClosureMap_subtype_val [ClosureSpace X] (S : Set X) :
    IsClosureMap (Subtype.val : ↥S → X) := isClosureMap_induced_dom Subtype.val ‹ClosureSpace X›

end InducedCoinducedSubspace

/-! ### Topological spaces, preorders, and separation witnesses -/

section TopologicalPreorderAndWitnesses

variable {X : Type u} {Y : Type v}

/-- Canonical `ClosureSpace` structure associated to a `TopologicalSpace X`, whose closed subsets
are the topologically closed subsets `_root_.IsClosed`. -/
@[instance_reducible]
def ofTopologicalSpace (X : Type u) [TopologicalSpace X] : ClosureSpace X where
  IsClosed := _root_.IsClosed
  isClosed_sInter _ h := _root_.isClosed_sInter h

theorem ofTopologicalSpace_def (X : Type u) [TopologicalSpace X] :
    (ofTopologicalSpace X).IsClosed = _root_.IsClosed := rfl

@[simp, grind norm]
theorem isClosed_ofTopologicalSpace_iff [TopologicalSpace X] {s : Set X} :
    @IsClosed X (ofTopologicalSpace X) s ↔ _root_.IsClosed s := Iff.rfl

@[simp, grind norm]
theorem isOpen_ofTopologicalSpace_iff [TopologicalSpace X] {s : Set X} :
    @IsOpen X (ofTopologicalSpace X) s ↔ _root_.IsOpen s := _root_.isClosed_compl_iff

@[simp, grind norm]
theorem closure_ofTopologicalSpace_eq [TopologicalSpace X] (s : Set X) :
    @closure X (ofTopologicalSpace X) s = _root_.closure s :=
  Set.Subset.antisymm
    (@closure_minimal X (ofTopologicalSpace X) s (_root_.closure s)
      _root_.subset_closure _root_.isClosed_closure)
    (_root_.closure_minimal
      (@subset_closure X (ofTopologicalSpace X) s) (@isClosed_closure X (ofTopologicalSpace X) s))

/-- Between topological spaces viewed as closure spaces, `IsClosureMap f` is equivalent to
topological continuity `Continuous f`. -/
theorem isClosureMap_ofTopologicalSpace_iff_continuous [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    @IsClosureMap X Y (ofTopologicalSpace X) (ofTopologicalSpace Y) f ↔ Continuous f :=
  continuous_iff_isClosed.symm

/-- Between topological spaces viewed as closure spaces, `ClosureSpace.IsClosedMap f` coincides
with `_root_.IsClosedMap f`. -/
theorem isClosedMap_ofTopologicalSpace_iff [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    @IsClosedMap X Y (ofTopologicalSpace X) (ofTopologicalSpace Y) f ↔ _root_.IsClosedMap f :=
  Iff.rfl

/-- Between topological spaces viewed as closure spaces, `ClosureSpace.IsOpenMap f` coincides with
`_root_.IsOpenMap f`. -/
theorem isOpenMap_ofTopologicalSpace_iff [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    @IsOpenMap X Y (ofTopologicalSpace X) (ofTopologicalSpace Y) f ↔ _root_.IsOpenMap f :=
  forall_congr' fun _ ↦ by simp

/-- Canonical `ClosureSpace` structure associated to a `Preorder X`, whose closed subsets are the
upper sets (`IsUpperSet`). -/
@[instance_reducible]
def ofPreorder (X : Type u) [Preorder X] : ClosureSpace X where
  IsClosed := IsUpperSet
  isClosed_sInter _ h := isUpperSet_sInter h

theorem ofPreorder_def (X : Type u) [Preorder X] : (ofPreorder X).IsClosed = IsUpperSet := rfl

@[simp, grind norm]
theorem isClosed_ofPreorder_iff [Preorder X] {s : Set X} :
    @IsClosed X (ofPreorder X) s ↔ IsUpperSet s := Iff.rfl

@[simp, grind norm]
theorem isOpen_ofPreorder_iff [Preorder X] {s : Set X} :
    @IsOpen X (ofPreorder X) s ↔ IsLowerSet s := isUpperSet_compl

/-- In `ClosureSpace.ofPreorder X`, the closure of `s : Set X` is `(upperClosure s : Set X)`. -/
theorem closure_ofPreorder_eq [Preorder X] (s : Set X) :
    @closure X (ofPreorder X) s = (upperClosure s : Set X) :=
  Set.Subset.antisymm
    (@closure_minimal X (ofPreorder X) s (upperClosure s)
      subset_upperClosure (UpperSet.upper (upperClosure s)))
    (upperClosure_min (@subset_closure X (ofPreorder X) s) (@isClosed_closure X (ofPreorder X) s))

/-- Explicit set-builder formula for closure in `ClosureSpace.ofPreorder X`:
`closure s = {b : X | ∃ x ∈ s, x ≤ b}`. -/
theorem closure_ofPreorder_eq_setOf [Preorder X] (s : Set X) :
    @closure X (ofPreorder X) s = {b : X | ∃ x ∈ s, x ≤ b} := by
  rw [closure_ofPreorder_eq]; ext b; simp

/-- Between preorders viewed as closure spaces via upper sets, `IsClosureMap f` is equivalent to
monotonicity `Monotone f`. -/
theorem isClosureMap_ofPreorder_iff_monotone [Preorder X] [Preorder Y] {f : X → Y} :
    @IsClosureMap X Y (ofPreorder X) (ofPreorder Y) f ↔ Monotone f :=
  ⟨fun hf _ _ hab ↦ hf (Set.Ici _) (IsUpperSet.Ici _) hab (le_refl _),
   fun hf _ hs ↦ hs.preimage hf⟩

/-- Compatibility of `ofPreorder` with `ofTopologicalSpace` and `Topology.lowerSet`: equipping a
preorder `X` with `Topology.lowerSet X` and passing to `ofTopologicalSpace` yields `ofPreorder X`.
-/
theorem ofPreorder_eq_ofTopologicalSpace_lowerSet [Preorder X] :
    ofPreorder X = @ofTopologicalSpace X (Topology.lowerSet X) := by
  let _ : TopologicalSpace X := Topology.lowerSet X
  exact ext fun _ ↦ Topology.IsLowerSet.isClosed_iff_isUpper.symm

/-- Non-vacuity and separation witness on `Fin 3`: there exists a `ClosureSpace (Fin 3)` in which
`{0}` and `{1}` are closed (`closure {0} = {0}` and `closure {1} = {1}`), yet
`closure ({0} ∪ {1}) = Set.univ ≠ closure {0} ∪ closure {1}`, separating closure spaces from
topological and Čech closure spaces. -/
theorem exists_nontrivial_closure_union_ne :
    ∃ t : ClosureSpace (Fin 3),
      @closure (Fin 3) t {0} = {0} ∧
      @closure (Fin 3) t {1} = {1} ∧
      @closure (Fin 3) t ({0} ∪ {1}) = Set.univ ∧
      @closure (Fin 3) t ({0} ∪ {1}) ≠ @closure (Fin 3) t {0} ∪ @closure (Fin 3) t {1} := by
  let t : ClosureSpace (Fin 3) := generateFrom {{0}, {1}}
  have h0 : @closure (Fin 3) t {0} = {0} :=
    @IsClosed.closure_eq (Fin 3) t {0} (isClosed_generateFrom_of_mem (by simp))
  have h1 : @closure (Fin 3) t {1} = {1} :=
    @IsClosed.closure_eq (Fin 3) t {1} (isClosed_generateFrom_of_mem (by simp))
  have huniv : @closure (Fin 3) t ({0} ∪ {1}) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ (@mem_closure_iff (Fin 3) t _ x).mpr ?_
    rintro u ⟨𝒮, h𝒮, rfl⟩ hsub s hs
    rcases h𝒮 hs with rfl | rfl
    · exact absurd (Set.mem_singleton_iff.mp (hsub (Or.inr rfl) {0} hs)) (by decide)
    · exact absurd (Set.mem_singleton_iff.mp (hsub (Or.inl rfl) {1} hs)) (by decide)
  refine ⟨t, h0, h1, huniv, ?_⟩; rw [huniv, h0, h1]; intro heq
  rcases (heq ▸ Set.mem_univ (2 : Fin 3) : (2 : Fin 3) ∈ ({0} ∪ {1} : Set (Fin 3))) with h20 | h21
  · exact absurd (Set.mem_singleton_iff.mp h20) (by decide)
  · exact absurd (Set.mem_singleton_iff.mp h21) (by decide)

/-- On any nonempty type `X`, the empty set `∅` is not closed in the indiscrete closure space `⊤`.
-/
theorem not_isClosed_top_empty [Nonempty X] : ¬ @IsClosed X ⊤ (∅ : Set X) := by
  rw [isClosed_top_iff]; exact Set.empty_ne_univ

/-- Concrete separation witness on the nontrivial type `Fin 2`: `∅` is not closed in `(Fin 2, ⊤)`.
-/
theorem exists_nontrivial_not_isClosed_empty : ¬ @IsClosed (Fin 2) ⊤ (∅ : Set (Fin 2)) :=
  not_isClosed_top_empty

end TopologicalPreorderAndWitnesses

end ClosureSpace
