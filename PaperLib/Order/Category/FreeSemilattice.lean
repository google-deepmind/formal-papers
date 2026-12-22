module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Category.Semilat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Free Join-Semilattices with Bottom and the Finite-Powerset Monad

Constructs the free join-semilattice with bottom `FreeSemilatSup X` on any type `X : Type u` via
finite subsets without requiring decidable equality, builds the free-forgetful adjunction
`SemilatSupCat.free ⊣ forget SemilatSupCat`, identifies the induced finite-powerset monad
`SemilatSupCat.finiteSetTypeMonad` on `Type u`, and proves explicitly that `forget SemilatSupCat`
is monadic via an equivalence `SemilatSupCat ≌ finiteSetTypeMonad.Algebra`.

We also establish the order-theoretic separation theorem for `SupBotHom`, cardinal and isomorphism
rank rigidity for free join-semilattices, a positive freeness witness on `ULift (Fin 2)`, and the
non-freeness of `ULift (Fin 3)`.

## Main declarations

- `FreeSemilatSup`: carrier of finite subsets of `X` equipped with `SemilatticeSup` and `OrderBot`.
- `FreeSemilatSup.singleton`, `FreeSemilatSup.ofFinset`, `FreeSemilatSup.toFinset`,
  `FreeSemilatSup.equivFinset`, `FreeSemilatSup.map`, `FreeSemilatSup.join`,
  `FreeSemilatSup.lift`, `FreeSemilatSup.hom_ext`, `FreeSemilatSup.liftEquiv`: universal property
  and order isomorphism with `Finset X`.
- `SemilatSupCat.free`, `SemilatSupCat.adj`, `SemilatSupCat.finiteSetTypeMonad`,
  `SemilatSupCat.finiteSetTypeMonadEquivFinset`: free functor, free-forgetful adjunction, and
  finite-powerset monad on `Type u`.
- `SemilatSupCat.algebraToSemilatSup`, `SemilatSupCat.algebraEquiv`,
  `SemilatSupCat.instMonadicRightAdjointForget`: explicit equivalence between `SemilatSupCat` and
  Eilenberg-Moore algebras for `finiteSetTypeMonad`, yielding monadicity of `forget SemilatSupCat`.
- `SupBotHom.exists_ne_of_ne`, `SemilatSupCat.exists_hom_ne_of_ne`: separation of distinct elements
  by homomorphisms into any nontrivial join-semilattice with bottom.
- `FreeSemilatSup.natCard_eq_two_pow`, `FreeSemilatSup.cardinal_mk_of_infinite`,
  `FreeSemilatSup.cardinal_mk_eq_iff`, `FreeSemilatSup.nonempty_equiv_iff`,
  `SemilatSupCat.nonempty_iso_free_iff_nonempty_equiv`: cardinality formulas and rank rigidity for
  free join-semilattices.
- `SemilatSupCat.not_nonempty_iso_free_fin_three`, `SemilatSupCat.isoFreePUnitFinTwo`: non-freeness
  of `ULift (Fin 3)` and freeness of `ULift (Fin 2)`.

## References

* Fernando Martin-Maroto, Gonzalo G. de Polavieja, *Algebraic Machine Learning*,
  arXiv:1803.05252 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

open CategoryTheory Cardinal

/-! ### Free join-semilattice with bottom -/

/-- The free join-semilattice with bottom on a type `X`, realized as the collection of finite
subsets of `X` ordered by inclusion, avoiding any decidable-equality assumption on `X`. -/
@[ext]
structure FreeSemilatSup (X : Type u) : Type u where
  /-- The underlying set of elements. -/
  toSet : Set X
  /-- Finiteness of the underlying set. -/
  finite : toSet.Finite

namespace FreeSemilatSup

section Basic

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Membership in `FreeSemilatSup X` is membership in its underlying finite set. -/
instance instMembership : Membership X (FreeSemilatSup X) where
  mem s x := x ∈ s.toSet

lemma mem_def {x : X} {s : FreeSemilatSup X} : x ∈ s ↔ x ∈ s.toSet :=
  Iff.rfl

@[simp, grind =]
lemma mem_toSet {x : X} {s : FreeSemilatSup X} : x ∈ s.toSet ↔ x ∈ s :=
  Iff.rfl

lemma ext_mem_iff {s t : FreeSemilatSup X} : s = t ↔ ∀ x, x ∈ s ↔ x ∈ t := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    ext x
    exact h x

/-- `FreeSemilatSup X` is a join-semilattice under set inclusion and finite union. -/
instance instSemilatticeSup : SemilatticeSup (FreeSemilatSup X) where
  le s t := s.toSet ⊆ t.toSet
  lt s t := s.toSet ⊂ t.toSet
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := Set.ssubset_iff_subset_ne.trans <| by
    constructor
    · rintro ⟨hsub, hne⟩
      exact ⟨hsub, fun hsup ↦ hne (Set.Subset.antisymm hsub hsup)⟩
    · rintro ⟨hsub, hnot⟩
      exact ⟨hsub, fun heq ↦ hnot (heq ▸ Set.Subset.rfl)⟩
  le_antisymm _ _ h₁ h₂ := FreeSemilatSup.ext (Set.Subset.antisymm h₁ h₂)
  sup s t := ⟨s.toSet ∪ t.toSet, s.finite.union t.finite⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset

/-- The empty subset is the bottom element of `FreeSemilatSup X`. -/
instance instOrderBot : OrderBot (FreeSemilatSup X) where
  bot := ⟨∅, Set.finite_empty⟩
  bot_le _ := Set.empty_subset _

/-- `FreeSemilatSup X` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (FreeSemilatSup X) :=
  ⟨⊥⟩

lemma le_iff {s t : FreeSemilatSup X} : s ≤ t ↔ s.toSet ⊆ t.toSet :=
  Iff.rfl

lemma le_iff_forall_mem {s t : FreeSemilatSup X} : s ≤ t ↔ ∀ x, x ∈ s → x ∈ t :=
  Iff.rfl

@[simp, grind =]
lemma toSet_bot : (⊥ : FreeSemilatSup X).toSet = ∅ :=
  rfl

@[simp]
lemma not_mem_bot (x : X) : x ∉ (⊥ : FreeSemilatSup X) :=
  Set.notMem_empty x

@[simp, grind =]
lemma toSet_sup (s t : FreeSemilatSup X) : (s ⊔ t).toSet = s.toSet ∪ t.toSet :=
  rfl

@[simp, grind =]
lemma mem_sup {x : X} {s t : FreeSemilatSup X} : x ∈ s ⊔ t ↔ x ∈ s ∨ x ∈ t :=
  Iff.rfl

/-- Canonical generator embedding `X → FreeSemilatSup X` sending `x` to `{x}`. -/
def singleton (x : X) : FreeSemilatSup X :=
  ⟨{x}, Set.finite_singleton x⟩

lemma singleton_def (x : X) : singleton x = ⟨{x}, Set.finite_singleton x⟩ :=
  rfl

@[simp, grind =]
lemma toSet_singleton (x : X) : (singleton x).toSet = {x} :=
  rfl

@[simp, grind =]
lemma mem_singleton {x y : X} : y ∈ singleton x ↔ y = x :=
  Set.mem_singleton_iff

lemma singleton_ne_bot (x : X) : singleton x ≠ ⊥ := by
  intro h
  have hx : x ∈ (⊥ : FreeSemilatSup X) := h ▸ (mem_singleton.mpr rfl)
  exact not_mem_bot x hx

lemma singleton_injective : Function.Injective (singleton (X := X)) := by
  intro x y h
  exact mem_singleton.mp (h ▸ mem_singleton.mpr rfl)

@[simp, grind =]
lemma singleton_le_iff {x : X} {s : FreeSemilatSup X} : singleton x ≤ s ↔ x ∈ s :=
  Set.singleton_subset_iff

/-- `FreeSemilatSup X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (FreeSemilatSup X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨⟨singleton x, ⊥, singleton_ne_bot x⟩⟩

/-- Convert a `Finset X` into an element of `FreeSemilatSup X`. -/
def ofFinset (s : Finset X) : FreeSemilatSup X :=
  ⟨(s : Set X), s.finite_toSet⟩

lemma ofFinset_def (s : Finset X) : ofFinset s = ⟨(s : Set X), s.finite_toSet⟩ :=
  rfl

@[simp, grind =]
lemma toSet_ofFinset (s : Finset X) : (ofFinset s).toSet = (s : Set X) :=
  rfl

@[simp, grind =]
lemma mem_ofFinset {x : X} {s : Finset X} : x ∈ ofFinset s ↔ x ∈ s :=
  Finset.mem_coe

@[simp, grind =]
lemma ofFinset_empty : ofFinset (∅ : Finset X) = ⊥ := by
  ext x
  simp

@[simp, grind =]
lemma ofFinset_singleton (x : X) : ofFinset ({x} : Finset X) = singleton x := by
  ext y
  simp

lemma ofFinset_cons {x : X} {s : Finset X} (hx : x ∉ s) :
    ofFinset (s.cons x hx) = singleton x ⊔ ofFinset s := by
  ext y
  simp

/-- Every element `ofFinset s` is the finite join of the singletons of its members. -/
lemma ofFinset_eq_sup_singleton (s : Finset X) : ofFinset s = s.sup singleton := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [ofFinset_empty, Finset.sup_empty]
  | cons a s ha ih =>
    rw [ofFinset_cons ha, Finset.sup_cons, ih]

/-- Convert an element of `FreeSemilatSup X` to a `Finset X`. -/
noncomputable def toFinset (s : FreeSemilatSup X) : Finset X :=
  s.finite.toFinset

lemma toFinset_def (s : FreeSemilatSup X) : s.toFinset = s.finite.toFinset :=
  rfl

@[simp, grind =]
lemma coe_toFinset (s : FreeSemilatSup X) : (s.toFinset : Set X) = s.toSet :=
  s.finite.coe_toFinset

@[simp, grind =]
lemma mem_toFinset {x : X} {s : FreeSemilatSup X} : x ∈ s.toFinset ↔ x ∈ s :=
  s.finite.mem_toFinset

@[simp, grind =]
lemma toFinset_ofFinset (s : Finset X) : (ofFinset s).toFinset = s := by
  ext x
  simp

@[simp, grind =]
lemma ofFinset_toFinset (s : FreeSemilatSup X) : ofFinset s.toFinset = s := by
  ext x
  simp

@[simp, grind =]
lemma toFinset_bot : (⊥ : FreeSemilatSup X).toFinset = ∅ := by
  ext x
  simp

@[simp, grind =]
lemma toFinset_singleton (x : X) : (singleton x).toFinset = {x} := by
  ext y
  simp

@[simp, grind =]
lemma toFinset_sup [DecidableEq X] (s t : FreeSemilatSup X) :
    (s ⊔ t).toFinset = s.toFinset ∪ t.toFinset := by
  ext x
  simp

/-- Every element of `FreeSemilatSup X` is the finite join of its singletons. -/
lemma finset_sup_singleton (s : FreeSemilatSup X) : s.toFinset.sup singleton = s := by
  rw [← ofFinset_eq_sup_singleton, ofFinset_toFinset]

/-- Order isomorphism between `FreeSemilatSup X` and `Finset X`. -/
noncomputable def equivFinset (X : Type u) : FreeSemilatSup X ≃o Finset X where
  toFun := toFinset
  invFun := ofFinset
  left_inv := ofFinset_toFinset
  right_inv := toFinset_ofFinset
  map_rel_iff' {s t} := by
    change s.toFinset ⊆ t.toFinset ↔ s ≤ t
    simp only [Finset.subset_iff, mem_toFinset, le_iff_forall_mem]

@[simp, grind =]
lemma equivFinset_apply (s : FreeSemilatSup X) : equivFinset X s = s.toFinset :=
  rfl

@[simp, grind =]
lemma equivFinset_symm_apply (s : Finset X) : (equivFinset X).symm s = ofFinset s :=
  rfl

/-- `FreeSemilatSup X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (FreeSemilatSup X) := by
  have : Fintype X := Fintype.ofFinite X
  exact Finite.of_equiv (Finset X) (equivFinset X).toEquiv.symm

/-- `FreeSemilatSup X` is infinite whenever `X` is infinite. -/
instance instInfinite [Infinite X] : Infinite (FreeSemilatSup X) :=
  Infinite.of_injective singleton singleton_injective

/-- Functorial action of `FreeSemilatSup` on functions via direct image. -/
def map (f : X → Y) : SupBotHom (FreeSemilatSup X) (FreeSemilatSup Y) where
  toFun s := ⟨f '' s.toSet, s.finite.image f⟩
  map_sup' s t := FreeSemilatSup.ext (Set.image_union f s.toSet t.toSet)
  map_bot' := FreeSemilatSup.ext (Set.image_empty f)

lemma map_def (f : X → Y) (s : FreeSemilatSup X) :
    map f s = ⟨f '' s.toSet, s.finite.image f⟩ :=
  rfl

@[simp, grind =]
lemma toSet_map (f : X → Y) (s : FreeSemilatSup X) : (map f s).toSet = f '' s.toSet :=
  rfl

@[simp, grind =]
lemma mem_map {f : X → Y} {s : FreeSemilatSup X} {y : Y} :
    y ∈ map f s ↔ ∃ x ∈ s, f x = y :=
  Iff.rfl

@[simp, grind =]
lemma map_singleton (f : X → Y) (x : X) : map f (singleton x) = singleton (f x) := by
  ext y
  simp

@[simp]
lemma map_id : map (id : X → X) = SupBotHom.id (FreeSemilatSup X) := by
  ext s x
  simp

lemma map_comp (g : Y → Z) (f : X → Y) :
    map (g ∘ f) = (map g).comp (map f) := by
  ext s z
  simp

/-- Monad multiplication `FreeSemilatSup (FreeSemilatSup X) → FreeSemilatSup X` given by finite
union. -/
def join : SupBotHom (FreeSemilatSup (FreeSemilatSup X)) (FreeSemilatSup X) where
  toFun S := ⟨⋃ s ∈ S.toSet, s.toSet, S.finite.biUnion fun s _ ↦ s.finite⟩
  map_sup' S T := by
    ext x
    simp only [toSet_sup, Set.mem_union, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨s, hs, hx⟩ ↦ hs.elim (fun hS ↦ Or.inl ⟨s, hS, hx⟩) (fun hT ↦ Or.inr ⟨s, hT, hx⟩),
      fun h ↦ h.elim (fun ⟨s, hS, hx⟩ ↦ ⟨s, Or.inl hS, hx⟩)
        (fun ⟨s, hT, hx⟩ ↦ ⟨s, Or.inr hT, hx⟩)⟩
  map_bot' := by
    ext x
    simp

lemma join_def (S : FreeSemilatSup (FreeSemilatSup X)) :
    join S = ⟨⋃ s ∈ S.toSet, s.toSet, S.finite.biUnion fun s _ ↦ s.finite⟩ :=
  rfl

@[simp, grind =]
lemma toSet_join (S : FreeSemilatSup (FreeSemilatSup X)) :
    (join S).toSet = ⋃ s ∈ S.toSet, s.toSet :=
  rfl

@[simp, grind =]
lemma mem_join {x : X} {S : FreeSemilatSup (FreeSemilatSup X)} :
    x ∈ join S ↔ ∃ s ∈ S, x ∈ s := by
  change x ∈ ⋃ s ∈ S.toSet, s.toSet ↔ ∃ s ∈ S.toSet, x ∈ s.toSet
  rw [Set.mem_iUnion₂]
  exact ⟨fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, hx⟩, fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, hx⟩⟩

@[simp, grind =]
lemma join_singleton (s : FreeSemilatSup X) : join (singleton s) = s := by
  ext x
  simp

@[simp, grind =]
lemma join_map_singleton (s : FreeSemilatSup X) : join (map singleton s) = s := by
  ext x
  simp

end Basic

section UniversalProperty

variable {X : Type u} {Y : Type v} {S : Type v} {T : Type w}
variable [SemilatticeSup S] [OrderBot S] [SemilatticeSup T] [OrderBot T]

/-- Universal lift of a function `f : X → S` into a join-semilattice with bottom `S`. -/
noncomputable def lift (f : X → S) : SupBotHom (FreeSemilatSup X) S where
  toFun s := s.toFinset.sup f
  map_sup' s t := by
    classical
    rw [toFinset_sup, Finset.sup_union]
  map_bot' := by
    rw [toFinset_bot, Finset.sup_empty]

lemma lift_def (f : X → S) (s : FreeSemilatSup X) : lift f s = s.toFinset.sup f :=
  rfl

@[simp, grind =]
lemma lift_singleton (f : X → S) (x : X) : lift f (singleton x) = f x := by
  rw [lift_def, toFinset_singleton, Finset.sup_singleton]

/-- Two `SupBotHom`s out of `FreeSemilatSup X` are equal if they agree on all singletons. -/
theorem hom_ext {g₁ g₂ : SupBotHom (FreeSemilatSup X) S}
    (h : ∀ x : X, g₁ (singleton x) = g₂ (singleton x)) : g₁ = g₂ := by
  ext s
  rw [← s.finset_sup_singleton, map_finset_sup, map_finset_sup]
  exact Finset.sup_congr rfl fun x _ ↦ h x

@[simp]
lemma lift_comp_singleton (g : SupBotHom (FreeSemilatSup X) S) :
    lift (fun x ↦ g (singleton x)) = g :=
  hom_ext fun x ↦ lift_singleton (fun y ↦ g (singleton y)) x

@[simp]
lemma lift_comp_map (f : X → Y) (g : Y → S) :
    (lift g).comp (map f) = lift (g ∘ f) := by
  refine hom_ext fun x ↦ ?_
  simp

@[simp]
lemma comp_lift (h : SupBotHom S T) (f : X → S) :
    h.comp (lift f) = lift (h ∘ f) := by
  refine hom_ext fun x ↦ ?_
  simp

@[simp]
lemma lift_singleton_eq_id :
    lift (singleton (X := X)) = SupBotHom.id (FreeSemilatSup X) :=
  hom_ext fun x ↦ by simp

@[simp]
lemma lift_id_eq_join :
    lift (id : FreeSemilatSup X → FreeSemilatSup X) = join :=
  hom_ext fun s ↦ by simp

lemma map_eq_lift (f : X → Y) : map f = lift (singleton ∘ f) :=
  hom_ext fun x ↦ by simp

end UniversalProperty

/-- Universal-property equivalence between functions `X → S` and
`SupBotHom (FreeSemilatSup X) S`. -/
noncomputable def liftEquiv (X : Type u) (S : Type v) [SemilatticeSup S] [OrderBot S] :
    (X → S) ≃ SupBotHom (FreeSemilatSup X) S where
  toFun := lift
  invFun g x := g (singleton x)
  left_inv f := funext (lift_singleton f)
  right_inv g := lift_comp_singleton g

@[simp, grind =]
lemma liftEquiv_apply {X : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S] (f : X → S) :
    liftEquiv X S f = lift f :=
  rfl

@[simp, grind =]
lemma liftEquiv_symm_apply {X : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (g : SupBotHom (FreeSemilatSup X) S) (x : X) :
    (liftEquiv X S).symm g x = g (singleton x) :=
  rfl

end FreeSemilatSup

/-! ### Free-forgetful adjunction, finite-powerset monad, and monadicity -/

namespace SemilatSupCat

section AdjunctionAndMonad

/-- The free join-semilattice functor `Type u ⥤ SemilatSupCat.{u}`. -/
def free : Type u ⥤ SemilatSupCat.{u} where
  obj X := SemilatSupCat.of (FreeSemilatSup X)
  map f := FreeSemilatSup.map (f : _ → _)
  map_id _ := FreeSemilatSup.map_id
  map_comp f g := FreeSemilatSup.map_comp (g : _ → _) (f : _ → _)

lemma free_obj (X : Type u) : free.{u}.obj X = SemilatSupCat.of (FreeSemilatSup X) :=
  rfl

@[simp, grind =]
lemma free_map_apply {X Y : Type u} (f : X ⟶ Y) (s : FreeSemilatSup X) :
    free.{u}.map f s = FreeSemilatSup.map f s :=
  rfl

/-- The free-forgetful adjunction `SemilatSupCat.free ⊣ forget SemilatSupCat`. -/
noncomputable def adj : free.{u} ⊣ forget SemilatSupCat.{u} where
  unit :=
    { app X := TypeCat.ofHom FreeSemilatSup.singleton
      naturality _ _ _ := by
        ext x
        exact (FreeSemilatSup.map_singleton _ x).symm }
  counit :=
    { app S := FreeSemilatSup.lift (id : S → S)
      naturality _ _ f := FreeSemilatSup.hom_ext fun x ↦ by
        change FreeSemilatSup.lift id (FreeSemilatSup.map f (FreeSemilatSup.singleton x)) =
          f (FreeSemilatSup.lift id (FreeSemilatSup.singleton x))
        simp }
  left_triangle_components X := FreeSemilatSup.hom_ext fun x ↦ by
    change FreeSemilatSup.lift id (FreeSemilatSup.map FreeSemilatSup.singleton
      (FreeSemilatSup.singleton x)) = FreeSemilatSup.singleton x
    simp
  right_triangle_components S := by
    ext x
    change FreeSemilatSup.lift (id : S → S) (FreeSemilatSup.singleton x) = x
    simp

@[simp, grind =]
lemma adj_unit_app_apply (X : Type u) (x : X) :
    dsimp% adj.{u}.unit.app X x = FreeSemilatSup.singleton x :=
  rfl

@[simp, grind =]
lemma adj_counit_app_apply (S : SemilatSupCat.{u}) (s : FreeSemilatSup S) :
    dsimp% adj.{u}.counit.app S s = FreeSemilatSup.lift (id : S → S) s :=
  rfl

/-- `SemilatSupCat.free` is a left adjoint. -/
noncomputable instance instIsLeftAdjointFree : free.{u}.IsLeftAdjoint :=
  ⟨_, ⟨adj.{u}⟩⟩

/-- `forget SemilatSupCat` is a right adjoint. -/
noncomputable instance instIsRightAdjointForget : (forget SemilatSupCat.{u}).IsRightAdjoint :=
  ⟨_, ⟨adj.{u}⟩⟩

/-- The finite-powerset monad on `Type u` induced by the free-forgetful adjunction for
join-semilattices with bottom. -/
noncomputable def finiteSetTypeMonad : Monad (Type u) :=
  adj.{u}.toMonad

lemma finiteSetTypeMonad_def : finiteSetTypeMonad.{u} = adj.{u}.toMonad :=
  rfl

lemma finiteSetTypeMonad_obj (X : Type u) :
    (finiteSetTypeMonad.{u} : Type u ⥤ Type u).obj X = FreeSemilatSup X :=
  rfl

@[simp, grind =]
lemma finiteSetTypeMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (s : FreeSemilatSup X) :
    (finiteSetTypeMonad.{u} : Type u ⥤ Type u).map f s = FreeSemilatSup.map f s :=
  rfl

@[simp, grind =]
lemma finiteSetTypeMonad_η_app_apply (X : Type u) (x : X) :
    dsimp% finiteSetTypeMonad.{u}.η.app X x = FreeSemilatSup.singleton x :=
  rfl

@[simp, grind =]
lemma finiteSetTypeMonad_μ_app_apply (X : Type u) (S : FreeSemilatSup (FreeSemilatSup X)) :
    dsimp% finiteSetTypeMonad.{u}.μ.app X S = FreeSemilatSup.join S := by
  change FreeSemilatSup.lift (id : FreeSemilatSup X → FreeSemilatSup X) S = FreeSemilatSup.join S
  rw [FreeSemilatSup.lift_id_eq_join]

/-- Explicit equivalence between `(finiteSetTypeMonad : Type u ⥤ Type u).obj X` and `Finset X`. -/
noncomputable def finiteSetTypeMonadEquivFinset (X : Type u) :
    (finiteSetTypeMonad.{u} : Type u ⥤ Type u).obj X ≃ Finset X :=
  (FreeSemilatSup.equivFinset X).toEquiv

@[simp, grind =]
lemma finiteSetTypeMonadEquivFinset_apply (X : Type u) (s : FreeSemilatSup X) :
    finiteSetTypeMonadEquivFinset X s = s.toFinset :=
  rfl

@[simp, grind =]
lemma finiteSetTypeMonadEquivFinset_symm_apply (X : Type u) (s : Finset X) :
    (finiteSetTypeMonadEquivFinset X).symm s = FreeSemilatSup.ofFinset s :=
  rfl

end AdjunctionAndMonad

section Monadicity

/-- Underlying evaluation map `FreeSemilatSup M.A → M.A` of an Eilenberg-Moore algebra `M` for
`finiteSetTypeMonad`. -/
def algebraEval (M : finiteSetTypeMonad.{u}.Algebra) (s : FreeSemilatSup M.A) : M.A :=
  M.a s

lemma algebraEval_def (M : finiteSetTypeMonad.{u}.Algebra) (s : FreeSemilatSup M.A) :
    algebraEval M s = M.a s :=
  rfl

@[simp, grind =]
lemma algebraEval_singleton (M : finiteSetTypeMonad.{u}.Algebra) (x : M.A) :
    algebraEval M (FreeSemilatSup.singleton x) = x :=
  congrArg (fun g : M.A ⟶ M.A ↦ g x) M.unit

lemma algebraEval_join (M : finiteSetTypeMonad.{u}.Algebra)
    (S : FreeSemilatSup (FreeSemilatSup M.A)) :
    algebraEval M (FreeSemilatSup.join S) =
      algebraEval M (FreeSemilatSup.map (algebraEval M) S) := by
  have h := congrArg (fun g : FreeSemilatSup (FreeSemilatSup M.A) ⟶ M.A ↦ g S) M.assoc
  change algebraEval M (finiteSetTypeMonad.{u}.μ.app M.A S) =
    algebraEval M (FreeSemilatSup.map (algebraEval M) S) at h
  rw [finiteSetTypeMonad_μ_app_apply] at h
  exact h

/-- Bottom element `M.a ⊥` induced on the carrier of an Eilenberg-Moore algebra `M` for
`finiteSetTypeMonad`. -/
def algebraBot (M : finiteSetTypeMonad.{u}.Algebra) : M.A :=
  algebraEval M ⊥

lemma algebraBot_def (M : finiteSetTypeMonad.{u}.Algebra) :
    algebraBot M = algebraEval M ⊥ :=
  rfl

/-- Binary join `M.a ({x} ⊔ {y})` induced on the carrier of an Eilenberg-Moore algebra `M` for
`finiteSetTypeMonad`. -/
def algebraSup (M : finiteSetTypeMonad.{u}.Algebra) (x y : M.A) : M.A :=
  algebraEval M (FreeSemilatSup.singleton x ⊔ FreeSemilatSup.singleton y)

lemma algebraSup_def (M : finiteSetTypeMonad.{u}.Algebra) (x y : M.A) :
    algebraSup M x y = algebraEval M (FreeSemilatSup.singleton x ⊔ FreeSemilatSup.singleton y) :=
  rfl

lemma algebraEval_sup (M : finiteSetTypeMonad.{u}.Algebra)
    (s t : FreeSemilatSup M.A) :
    algebraEval M (s ⊔ t) = algebraSup M (algebraEval M s) (algebraEval M t) := by
  let S : FreeSemilatSup (FreeSemilatSup M.A) :=
    FreeSemilatSup.singleton s ⊔ FreeSemilatSup.singleton t
  have hjoin : FreeSemilatSup.join S = s ⊔ t := by
    simp [S]
  have hmap : FreeSemilatSup.map (algebraEval M) S =
      FreeSemilatSup.singleton (algebraEval M s) ⊔
        FreeSemilatSup.singleton (algebraEval M t) := by
    simp [S]
  rw [← hjoin, algebraEval_join, hmap]
  rfl

lemma algebraSup_idem (M : finiteSetTypeMonad.{u}.Algebra) (x : M.A) :
    algebraSup M x x = x := by
  unfold algebraSup
  rw [sup_idem, algebraEval_singleton]

lemma algebraSup_comm (M : finiteSetTypeMonad.{u}.Algebra) (x y : M.A) :
    algebraSup M x y = algebraSup M y x := by
  unfold algebraSup
  rw [sup_comm]

lemma algebraSup_assoc (M : finiteSetTypeMonad.{u}.Algebra) (x y z : M.A) :
    algebraSup M (algebraSup M x y) z = algebraSup M x (algebraSup M y z) := by
  calc
    algebraSup M (algebraSup M x y) z
        = algebraSup M (algebraEval M (FreeSemilatSup.singleton x ⊔ FreeSemilatSup.singleton y))
            (algebraEval M (FreeSemilatSup.singleton z)) := by
          rw [algebraEval_singleton]
          rfl
    _ = algebraEval M ((FreeSemilatSup.singleton x ⊔ FreeSemilatSup.singleton y) ⊔
          FreeSemilatSup.singleton z) := (algebraEval_sup M _ _).symm
    _ = algebraEval M (FreeSemilatSup.singleton x ⊔
          (FreeSemilatSup.singleton y ⊔ FreeSemilatSup.singleton z)) := by
          rw [sup_assoc]
    _ = algebraSup M (algebraEval M (FreeSemilatSup.singleton x))
          (algebraEval M (FreeSemilatSup.singleton y ⊔ FreeSemilatSup.singleton z)) :=
          algebraEval_sup M _ _
    _ = algebraSup M x (algebraSup M y z) := by
          rw [algebraEval_singleton]
          rfl

lemma algebraBot_sup (M : finiteSetTypeMonad.{u}.Algebra) (x : M.A) :
    algebraSup M (algebraBot M) x = x := by
  calc
    algebraSup M (algebraBot M) x
        = algebraSup M (algebraEval M ⊥) (algebraEval M (FreeSemilatSup.singleton x)) := by
          rw [algebraEval_singleton]
          rfl
    _ = algebraEval M (⊥ ⊔ FreeSemilatSup.singleton x) := (algebraEval_sup M _ _).symm
    _ = algebraEval M (FreeSemilatSup.singleton x) := by rw [bot_sup_eq]
    _ = x := algebraEval_singleton M x

/-- Join-semilattice structure induced on the carrier of an Eilenberg-Moore algebra `M` for
`finiteSetTypeMonad`. -/
@[instance_reducible]
def algebraSemilatticeSup (M : finiteSetTypeMonad.{u}.Algebra) :
    SemilatticeSup M.A where
  le x y := algebraSup M x y = y
  lt x y := algebraSup M x y = y ∧ ¬ algebraSup M y x = x
  le_refl := algebraSup_idem M
  le_trans x y z hxy hyz := by
    rw [← hyz, ← algebraSup_assoc, hxy]
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := by
    change algebraSup M x y = y at hxy
    change algebraSup M y x = x at hyx
    rw [← hyx, algebraSup_comm M y x, hxy]
  sup := algebraSup M
  le_sup_left x y := by
    rw [← algebraSup_assoc, algebraSup_idem]
  le_sup_right x y := by
    rw [algebraSup_comm M x y, ← algebraSup_assoc, algebraSup_idem]
  sup_le x y z hxz hyz := by
    change algebraSup M x z = z at hxz
    change algebraSup M y z = z at hyz
    rw [algebraSup_assoc, hyz, hxz]

/-- Bottom-element order structure induced on the carrier of an Eilenberg-Moore algebra `M` for
`finiteSetTypeMonad`. -/
@[instance_reducible]
def algebraOrderBot (M : finiteSetTypeMonad.{u}.Algebra) :
    @OrderBot M.A (algebraSemilatticeSup M).toLE :=
  @OrderBot.mk M.A (algebraSemilatticeSup M).toLE ⟨algebraBot M⟩ (algebraBot_sup M)

/-- The bundled `SemilatSupCat.{u}` object underlying an Eilenberg-Moore algebra `M` for
`finiteSetTypeMonad`. -/
def algebraToSemilatSupObj (M : finiteSetTypeMonad.{u}.Algebra) : SemilatSupCat.{u} :=
  @SemilatSupCat.of M.A (algebraSemilatticeSup M) (algebraOrderBot M)

lemma algebraToSemilatSupObj_def (M : finiteSetTypeMonad.{u}.Algebra) :
    algebraToSemilatSupObj M =
      @SemilatSupCat.of M.A (algebraSemilatticeSup M) (algebraOrderBot M) :=
  rfl

/-- Functor recovering a join-semilattice with bottom from an Eilenberg-Moore algebra of
`finiteSetTypeMonad`. -/
def algebraToSemilatSup : finiteSetTypeMonad.{u}.Algebra ⥤ SemilatSupCat.{u} where
  obj := algebraToSemilatSupObj
  map {M N} f :=
    { toFun := fun x ↦ f.f x
      map_sup' := fun x y ↦ by
        let x' : M.A := x
        let y' : M.A := y
        have h := congrArg (fun g : FreeSemilatSup M.A ⟶ N.A ↦
          g (FreeSemilatSup.singleton x' ⊔ FreeSemilatSup.singleton y')) f.h
        change algebraEval N (FreeSemilatSup.map (fun z : M.A ↦ f.f z)
          (FreeSemilatSup.singleton x' ⊔ FreeSemilatSup.singleton y')) =
          f.f (algebraSup M x' y') at h
        rw [map_sup, FreeSemilatSup.map_singleton, FreeSemilatSup.map_singleton] at h
        exact h.symm
      map_bot' := by
        have h := congrArg (fun g : FreeSemilatSup M.A ⟶ N.A ↦ g ⊥) f.h
        change algebraEval N (FreeSemilatSup.map (fun z : M.A ↦ f.f z) ⊥) = f.f (algebraBot M) at h
        change f.f (algebraBot M) = algebraBot N
        simpa [algebraBot] using h.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =]
lemma algebraToSemilatSup_map_apply {M N : finiteSetTypeMonad.{u}.Algebra}
    (f : M ⟶ N) (x : M.A) :
    algebraToSemilatSup.{u}.map f x = f.f x :=
  rfl

lemma algebra_struct_eq_lift (M : finiteSetTypeMonad.{u}.Algebra)
    (s : FreeSemilatSup M.A) :
    algebraEval M s =
      FreeSemilatSup.lift (S := algebraToSemilatSupObj M) (fun x : M.A ↦ x) s := by
  let h : SupBotHom (FreeSemilatSup M.A) (algebraToSemilatSupObj M) :=
    { toFun := algebraEval M
      map_sup' := algebraEval_sup M
      map_bot' := rfl }
  have hEq : h = FreeSemilatSup.lift (S := algebraToSemilatSupObj M) (fun x : M.A ↦ x) :=
    FreeSemilatSup.hom_ext fun x ↦
      (algebraEval_singleton M x).trans
        (FreeSemilatSup.lift_singleton (S := algebraToSemilatSupObj M) (fun y : M.A ↦ y) x).symm
  exact DFunLike.congr_fun hEq s

/-- Explicit equivalence between `SemilatSupCat.{u}` and Eilenberg-Moore algebras for
`finiteSetTypeMonad.{u}`, whose forward functor is `Monad.comparison SemilatSupCat.adj`. -/
noncomputable def algebraEquiv : SemilatSupCat.{u} ≌ finiteSetTypeMonad.{u}.Algebra where
  functor := Monad.comparison adj.{u}
  inverse := algebraToSemilatSup.{u}
  unitIso := NatIso.ofComponents
    (fun S ↦
      { hom :=
          { toFun := id
            map_sup' := fun x y ↦ by
              change x ⊔ y = FreeSemilatSup.lift (id : S → S)
                (FreeSemilatSup.singleton x ⊔ FreeSemilatSup.singleton y)
              simp
            map_bot' := by
              change (⊥ : S) = FreeSemilatSup.lift (id : S → S) ⊥
              simp }
        inv :=
          { toFun := id
            map_sup' := fun x y ↦ by
              let x' : S := x
              let y' : S := y
              change FreeSemilatSup.lift (id : S → S)
                (FreeSemilatSup.singleton x' ⊔ FreeSemilatSup.singleton y') = x' ⊔ y'
              simp
            map_bot' := by
              change FreeSemilatSup.lift (id : S → S) ⊥ = (⊥ : S)
              simp }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun M ↦
      { hom :=
          { f := 𝟙 M.A
            h := by
              ext s
              change algebraEval M (FreeSemilatSup.map id s) =
                FreeSemilatSup.lift (S := algebraToSemilatSupObj M) (fun x : M.A ↦ x) s
              rw [FreeSemilatSup.map_id]
              exact algebra_struct_eq_lift M s }
        inv :=
          { f := 𝟙 M.A
            h := by
              ext s
              change FreeSemilatSup.lift (S := algebraToSemilatSupObj M) (fun x : M.A ↦ x)
                (FreeSemilatSup.map id s) = algebraEval M s
              rw [FreeSemilatSup.map_id]
              exact (algebra_struct_eq_lift M s).symm }
        hom_inv_id := by
          ext x
          rfl
        inv_hom_id := by
          ext x
          rfl })
    (fun _ ↦ by
      ext x
      rfl)
  functor_unitIso_comp S := by
    apply Monad.Algebra.Hom.ext
    ext x
    rfl

lemma algebraEquiv_functor :
    algebraEquiv.{u}.functor = Monad.comparison adj.{u} :=
  rfl

lemma algebraEquiv_inverse :
    algebraEquiv.{u}.inverse = algebraToSemilatSup.{u} :=
  rfl

/-- The comparison functor `Monad.comparison SemilatSupCat.adj` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceComparison :
    (Monad.comparison adj.{u}).IsEquivalence :=
  algebraEquiv.{u}.isEquivalence_functor

/-- The forgetful functor `forget SemilatSupCat.{u}` is monadic. -/
noncomputable instance instMonadicRightAdjointForget :
    MonadicRightAdjoint (forget SemilatSupCat.{u}) where
  L := free.{u}
  adj := adj.{u}
  eqv := instIsEquivalenceComparison.{u}

end Monadicity

end SemilatSupCat

/-! ### Separation theorem -/

namespace SupBotHom

/-- Distinct elements of a join-semilattice with bottom `B` are separated by a `SupBotHom` into
any nontrivial join-semilattice with bottom `A`. -/
theorem exists_ne_of_ne {B : Type u} {A : Type v}
    [SemilatticeSup B] [OrderBot B] [SemilatticeSup A] [OrderBot A] [Nontrivial A]
    {b₁ b₂ : B} (h : b₁ ≠ b₂) :
    ∃ f : SupBotHom B A, f b₁ ≠ f b₂ := by
  classical
  obtain ⟨a₀, ha₀⟩ := exists_ne (⊥ : A)
  let sep (b₀ : B) : SupBotHom B A :=
    { toFun := fun b ↦ if b ≤ b₀ then ⊥ else a₀
      map_sup' := fun x y ↦ by
        by_cases hx : x ≤ b₀ <;> by_cases hy : y ≤ b₀ <;> simp [hx, hy, sup_le_iff]
      map_bot' := by simp }
  by_cases hle : b₂ ≤ b₁
  · have hnot : ¬ b₁ ≤ b₂ := fun h₁₂ ↦ h (le_antisymm h₁₂ hle)
    refine ⟨sep b₂, ?_⟩
    simp [sep, hnot, ha₀]
  · refine ⟨sep b₁, ?_⟩
    simp [sep, hle, ha₀.symm]

end SupBotHom

namespace SemilatSupCat

/-- Distinct elements of an object `B : SemilatSupCat.{u}` are separated by a morphism `B ⟶ A`
into any nontrivial object `A : SemilatSupCat.{u}`. -/
theorem exists_hom_ne_of_ne {B A : SemilatSupCat.{u}} [Nontrivial A]
    {b₁ b₂ : B} (h : b₁ ≠ b₂) :
    ∃ f : B ⟶ A, f b₁ ≠ f b₂ :=
  SupBotHom.exists_ne_of_ne h

end SemilatSupCat

/-! ### Cardinality, rank rigidity, and freeness witnesses -/

namespace FreeSemilatSup

/-- The cardinality of `FreeSemilatSup X` equals the cardinality of `Finset X`. -/
theorem cardinal_mk_eq_finset (X : Type u) : #(FreeSemilatSup X) = #(Finset X) :=
  Cardinal.mk_congr (equivFinset X).toEquiv

/-- For a finite type `X`, `FreeSemilatSup X` has `2 ^ Nat.card X` elements. -/
theorem natCard_eq_two_pow (X : Type u) [Finite X] :
    Nat.card (FreeSemilatSup X) = 2 ^ Nat.card X := by
  have : Fintype X := Fintype.ofFinite X
  rw [Nat.card_congr (equivFinset X).toEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_finset]

/-- For an infinite type `X`, `FreeSemilatSup X` has the same cardinality as `X`. -/
theorem cardinal_mk_of_infinite (X : Type u) [Infinite X] :
    #(FreeSemilatSup X) = #X := by
  rw [cardinal_mk_eq_finset, Cardinal.mk_finset_of_infinite]

/-- Two free join-semilattices with bottom have the same cardinality if and only if their
generating sets have the same cardinality. -/
theorem cardinal_mk_eq_iff {X Y : Type u} :
    #(FreeSemilatSup X) = #(FreeSemilatSup Y) ↔ #X = #Y := by
  constructor
  · intro h
    rcases finite_or_infinite X with hX | hX <;> rcases finite_or_infinite Y with hY | hY
    · have : Fintype X := Fintype.ofFinite X
      have : Fintype Y := Fintype.ofFinite Y
      have hNat : Nat.card (FreeSemilatSup X) = Nat.card (FreeSemilatSup Y) := by
        rw [Nat.card, Nat.card, h]
      rw [natCard_eq_two_pow X, natCard_eq_two_pow Y] at hNat
      have hcard : Nat.card X = Nat.card Y :=
        Nat.pow_right_injective (by decide : 1 < 2) hNat
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
      rw [Cardinal.mk_fintype, Cardinal.mk_fintype, hcard]
    · exfalso
      have hfin : #(FreeSemilatSup X) < ℵ₀ := mk_lt_aleph0 (FreeSemilatSup X)
      have hinf : ℵ₀ ≤ #(FreeSemilatSup Y) := Cardinal.aleph0_le_mk (FreeSemilatSup Y)
      exact not_lt_of_ge (h ▸ hinf) hfin
    · exfalso
      have hfin : #(FreeSemilatSup Y) < ℵ₀ := mk_lt_aleph0 (FreeSemilatSup Y)
      have hinf : ℵ₀ ≤ #(FreeSemilatSup X) := Cardinal.aleph0_le_mk (FreeSemilatSup X)
      exact not_lt_of_ge (h.symm ▸ hinf) hfin
    · rw [← cardinal_mk_of_infinite X, ← cardinal_mk_of_infinite Y, h]
  · intro h
    obtain ⟨e⟩ := Cardinal.eq.mp h
    exact Cardinal.mk_congr
      ((equivFinset X).toEquiv.trans ((Equiv.finsetCongr e).trans (equivFinset Y).toEquiv.symm))

/-- Two free join-semilattices with bottom are equinumerous if and only if their generating types
are equinumerous. -/
theorem nonempty_equiv_iff {X Y : Type u} :
    Nonempty (FreeSemilatSup X ≃ FreeSemilatSup Y) ↔ Nonempty (X ≃ Y) := by
  rw [← Cardinal.eq, ← Cardinal.eq, cardinal_mk_eq_iff]

end FreeSemilatSup

namespace SemilatSupCat

/-- Rank rigidity for free join-semilattices with bottom: `free.obj X ≅ free.obj Y` in
`SemilatSupCat.{u}` if and only if `X` and `Y` are equinumerous. -/
theorem nonempty_iso_free_iff_nonempty_equiv {X Y : Type u} :
    Nonempty (free.{u}.obj X ≅ free.{u}.obj Y) ↔ Nonempty (X ≃ Y) := by
  constructor
  · rintro ⟨e⟩
    have eType : FreeSemilatSup X ≃ FreeSemilatSup Y :=
      ((forget SemilatSupCat.{u}).mapIso e).toEquiv
    exact FreeSemilatSup.nonempty_equiv_iff.mp ⟨eType⟩
  · rintro ⟨e⟩
    exact ⟨free.{u}.mapIso e.toIso⟩

/-- No free join-semilattice with bottom is isomorphic to the three-element chain
`ULift.{u} (Fin 3)`, because every finite free join-semilattice has cardinality a power of `2`. -/
theorem not_nonempty_iso_free_fin_three (X : Type u) :
    ¬ Nonempty (free.{u}.obj X ≅ SemilatSupCat.of (ULift.{u} (Fin 3))) := by
  rintro ⟨e⟩
  have eType : FreeSemilatSup X ≃ ULift.{u} (Fin 3) :=
    ((forget SemilatSupCat.{u}).mapIso e).toEquiv
  have : Finite (FreeSemilatSup X) := Finite.of_equiv (ULift.{u} (Fin 3)) eType.symm
  have : Finite X := Finite.of_injective FreeSemilatSup.singleton FreeSemilatSup.singleton_injective
  have hcard : 2 ^ Nat.card X = 3 := by
    calc
      2 ^ Nat.card X = Nat.card (FreeSemilatSup X) :=
        (FreeSemilatSup.natCard_eq_two_pow X).symm
      _ = Nat.card (ULift.{u} (Fin 3)) := Nat.card_congr eType
      _ = 3 := by simp
  match hn : Nat.card X with
  | 0 => simp [hn] at hcard
  | 1 => simp [hn] at hcard
  | n + 2 =>
    have hge : 4 ≤ 2 ^ (n + 2) := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_add]
      omega
    rw [hn] at hcard
    omega

/-- The two-element join-semilattice `ULift.{u} (Fin 2)` is freely generated by a single element,
providing a nontrivial positive witness for freeness in `SemilatSupCat.{u}`. -/
noncomputable def isoFreePUnitFinTwo :
    free.{u}.obj PUnit.{u + 1} ≅ SemilatSupCat.of (ULift.{u} (Fin 2)) := by
  classical
  let e : FreeSemilatSup PUnit.{u + 1} ≃o ULift.{u} (Fin 2) :=
    { toFun := fun s ↦ if PUnit.unit ∈ s then ULift.up 1 else ULift.up 0
      invFun := fun x ↦ if x.down = 0 then ⊥ else FreeSemilatSup.singleton PUnit.unit
      left_inv := fun s ↦ by
        by_cases h : PUnit.unit ∈ s
        · simp only [h, ↓reduceIte]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h10, ↓reduceIte]
          ext ⟨⟩
          simp [h]
        · simp only [h, ↓reduceIte]
          ext ⟨⟩
          simp [h]
      right_inv := fun ⟨x⟩ ↦ by
        match x with
        | ⟨0, _⟩ => simp
        | ⟨1, _⟩ => simp
      map_rel_iff' := fun {s t} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        by_cases hs : PUnit.unit ∈ s <;> by_cases ht : PUnit.unit ∈ t
        · simp only [hs, ht, ↓reduceIte, le_rfl, true_iff]
          intro ⟨⟩ _
          exact ht
        · simp only [hs, ht, ↓reduceIte]
          constructor
          · intro hle
            exact absurd (ULift.down_le.mpr hle) (by decide)
          · intro hst
            exact absurd (hst hs) ht
        · simp only [hs, ht, ↓reduceIte]
          constructor
          · intro _ ⟨⟩ hx
            exact absurd hx hs
          · intro _
            exact ULift.down_le.mp (by decide : (0 : Fin 2) ≤ 1)
        · simp only [hs, ht, ↓reduceIte, le_rfl, true_iff]
          intro ⟨⟩ hx
          exact absurd hx hs }
  exact SemilatSupCat.Iso.mk e

@[simp, grind =]
lemma isoFreePUnitFinTwo_hom_bot :
    isoFreePUnitFinTwo.{u}.hom (⊥ : FreeSemilatSup PUnit.{u + 1}) = ULift.up 0 := by
  classical
  change (if PUnit.unit ∈ (⊥ : FreeSemilatSup PUnit.{u + 1}) then ULift.up (1 : Fin 2)
    else ULift.up 0) = ULift.up 0
  simp

@[simp, grind =]
lemma isoFreePUnitFinTwo_hom_singleton :
    isoFreePUnitFinTwo.{u}.hom (FreeSemilatSup.singleton PUnit.unit) = ULift.up 1 := by
  classical
  change (if PUnit.unit ∈ FreeSemilatSup.singleton PUnit.unit then ULift.up (1 : Fin 2)
    else ULift.up 0) = ULift.up 1
  simp

@[simp, grind =]
lemma isoFreePUnitFinTwo_inv_zero :
    isoFreePUnitFinTwo.{u}.inv (ULift.up 0) = (⊥ : FreeSemilatSup PUnit.{u + 1}) :=
  rfl

@[simp, grind =]
lemma isoFreePUnitFinTwo_inv_one :
    isoFreePUnitFinTwo.{u}.inv (ULift.up 1) = FreeSemilatSup.singleton PUnit.unit :=
  rfl

end SemilatSupCat
