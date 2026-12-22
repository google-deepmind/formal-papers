module

public import Mathlib.Data.Set.Card

/-!
# Trellises, Pseudo-Ordered Sets, and Modular Trellises

Foundational theory of pseudo-ordered sets (**psosets**), meet- and join-semitrellises,
**trellises** (Skala 1971), bounded psosets, modular trellises, and complete trellises. A psoset
drops transitivity of `≤`, keeping reflexivity and antisymmetry; a trellis is a psoset in which
every pair admits a greatest lower bound `a ⊓ b` and a least upper bound `a ⊔ b`.

## Main declarations

- **Hierarchy**: `PaperLib.Order.Psoset`, `PaperLib.Order.MeetSemiTrellis`,
  `PaperLib.Order.JoinSemiTrellis`, `PaperLib.Order.Trellis`, `PaperLib.Order.BoundedPsoset`,
  `PaperLib.Order.IsModularTrellis`, `PaperLib.Order.IsCompleteTrellis`.
- **Psoset, reachability & bounds**: `PaperLib.Order.Psoset.*` API, `Reach`, `ReachIn`,
  `reachIn_iff_exists_list`, `IsPseudoChain`, `IsCycle`, `IsPseudoChainType`,
  `IsCycle.exists_three_distinct`, `IsCycle.three_le_ncard`, `IsLowerBound`, `IsUpperBound`,
  `IsGLB`, `IsLUB`, `IsMinimal`, `IsMaximal`, `IsCoatom`.
- **Calculus & algebraic characterization**: `PaperLib.Order.MeetSemiTrellis.*`,
  `PaperLib.Order.JoinSemiTrellis.*`, `PaperLib.Order.Trellis.sup_inf_self`,
  `PaperLib.Order.Trellis.inf_sup_self`, `PaperLib.Order.Trellis.sup_inf_sup_inf`,
  `PaperLib.Order.Trellis.inf_sup_inf_sup`, `PaperLib.Order.BoundedPsoset.*`,
  `PaperLib.Order.Trellis.ofAlgebraicLE`, `PaperLib.Order.Trellis.ofAlgebraicLT`,
  `PaperLib.Order.Trellis.ofAlgebraic`.
- **Substructures, duality & bridges**: `PaperLib.Order.IsMeetSubTrellis`,
  `PaperLib.Order.IsJoinSubTrellis`, `PaperLib.Order.IsSubTrellis`,
  `PaperLib.Order.IsTransitiveOn`, `PaperLib.Order.IsMeetSubLattice`,
  `PaperLib.Order.IsJoinSubLattice`, `PaperLib.Order.IsSubLattice`,
  `PaperLib.Order.instPsosetSubtype`, `PaperLib.Order.MeetSemiTrellis.subtypeMin`,
  `PaperLib.Order.MeetSemiTrellis.subtype`, `PaperLib.Order.JoinSemiTrellis.subtypeMax`,
  `PaperLib.Order.JoinSemiTrellis.subtype`, `PaperLib.Order.Trellis.subtype`, `OrderDual`
  instances, `PaperLib.Order.Psoset.ofPartialOrder`, `PaperLib.Order.Trellis.ofLattice`,
  `PaperLib.Order.Psoset.toPartialOrder`, `PaperLib.Order.Trellis.toLattice`,
  `PaperLib.Order.BoundedPsoset.ofBoundedOrder`, `PaperLib.Order.BoundedPsoset.toBoundedOrder`.
- **Transitivity, modularity & witness**: `PaperLib.Order.Trellis.transitive_tfae`,
  `PaperLib.Order.IsModularTrellis.no_three_cycle`,
  `PaperLib.Order.IsModularTrellis.inf_le_of_le_of_sup_eq_top`, `PaperLib.Order.FiveTrellis`.

## References

- Helen Skala, "Trellis theory", *Algebra Universalis* **1** (1971), 218–233,
  `doi:10.1007/bf02944982`.
- Helen L. Skala, "Trellis theory", *Memoirs of the American Mathematical Society* **121**
  (1972), `doi:10.1090/memo/0121`.
- E. Fried and G. Grätzer, "Some examples of weakly associative lattices",
  *Colloquium Mathematicum* **27** (1973), 215–221, `doi:10.4064/cm-27-2-215-221`.
* Lemnaouar Zedam, Bernard De Baets, *Triangular norms on bounded trellises*, arXiv:2212.02655
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

/-! ### 1. Core Order Classes and Basic Psoset API -/

/-- A **pseudo-ordered set** (**psoset**): reflexive and antisymmetric `≤`, with
`a < b ↔ a ≤ b ∧ a ≠ b`. -/
class Psoset (α : Type*) [LE α] [LT α] : Prop where
  /-- Reflexivity of `≤` in a psoset. -/
  protected le_refl : ∀ a : α, a ≤ a
  /-- Antisymmetry of `≤` in a psoset. -/
  protected le_antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b
  /-- Strict inequality in a psoset coincides with `a ≤ b ∧ a ≠ b`. -/
  protected lt_iff_le_ne : ∀ a b : α, a < b ↔ a ≤ b ∧ a ≠ b

/-- A **meet-semitrellis**: a psoset with binary meets `⊓` giving pairwise GLBs. -/
class MeetSemiTrellis (α : Type*) [LE α] [LT α] [Min α] : Prop extends Psoset α where
  /-- The meet `a ⊓ b` is at most `a`. -/
  protected inf_le_left : ∀ a b : α, a ⊓ b ≤ a
  /-- The meet `a ⊓ b` is at most `b`. -/
  protected inf_le_right : ∀ a b : α, a ⊓ b ≤ b
  /-- Any common lower bound of `b` and `c` lies below `b ⊓ c`. -/
  protected le_inf : ∀ a b c : α, a ≤ b → a ≤ c → a ≤ b ⊓ c

/-- A **join-semitrellis**: a psoset with binary joins `⊔` giving pairwise LUBs. -/
class JoinSemiTrellis (α : Type*) [LE α] [LT α] [Max α] : Prop extends Psoset α where
  /-- `a` is at most the join `a ⊔ b`. -/
  protected le_sup_left : ∀ a b : α, a ≤ a ⊔ b
  /-- `b` is at most the join `a ⊔ b`. -/
  protected le_sup_right : ∀ a b : α, b ≤ a ⊔ b
  /-- The join `a ⊔ b` lies below any common upper bound of `a` and `b`. -/
  protected sup_le : ∀ a b c : α, a ≤ c → b ≤ c → a ⊔ b ≤ c

/-- A **trellis** is a psoset that is both a meet-semitrellis and a join-semitrellis. -/
class Trellis (α : Type*) [LE α] [LT α] [Min α] [Max α] : Prop extends
    MeetSemiTrellis α, JoinSemiTrellis α

/-- A **bounded psoset** is a psoset with a least element `⊥` and a greatest element `⊤`. -/
class BoundedPsoset (α : Type*) [LE α] [Bot α] [Top α] : Prop where
  /-- `⊥` lies below every element. -/
  protected bot_le : ∀ a : α, ⊥ ≤ a
  /-- Every element lies below `⊤`. -/
  protected le_top : ∀ a : α, a ≤ ⊤

/-- A trellis is **modular** if `x ≤ z` implies `x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z` for all `y`. -/
class IsModularTrellis (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α] : Prop where
  /-- The modular identity `x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z` whenever `x ≤ z`. -/
  protected sup_inf_assoc_of_le : ∀ {x y z : α}, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z

namespace Psoset

attribute [simp] Psoset.le_refl

section Basic
variable {α : Type*} [LE α] [LT α] [Psoset α] {a b : α}

lemma le_rfl : a ≤ a := Psoset.le_refl a

lemma le_antisymm_iff : a = b ↔ a ≤ b ∧ b ≤ a :=
  ⟨fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩, fun ⟨hab, hba⟩ ↦ Psoset.le_antisymm a b hab hba⟩

lemma lt_irrefl (a : α) : ¬ a < a := fun h ↦ (Psoset.lt_iff_le_ne a a |>.1 h).2 rfl

@[simp] lemma lt_self_iff_false (a : α) : a < a ↔ False := ⟨lt_irrefl a, False.elim⟩

lemma le_of_lt (h : a < b) : a ≤ b := (Psoset.lt_iff_le_ne a b |>.1 h).1

lemma ne_of_lt (h : a < b) : a ≠ b := (Psoset.lt_iff_le_ne a b |>.1 h).2

lemma lt_of_le_of_ne (hab : a ≤ b) (hne : a ≠ b) : a < b :=
  (Psoset.lt_iff_le_ne a b).2 ⟨hab, hne⟩

lemma lt_asymm (h : a < b) : ¬ b < a := fun hba ↦
  ne_of_lt h (Psoset.le_antisymm a b (le_of_lt h) (le_of_lt hba))

lemma lt_iff_le_not_ge : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  rw [Psoset.lt_iff_le_ne]
  refine ⟨fun ⟨hab, hne⟩ ↦ ⟨hab, fun hba ↦ hne (Psoset.le_antisymm a b hab hba)⟩, ?_⟩
  rintro ⟨hab, hnba⟩; exact ⟨hab, fun h ↦ hnba (h ▸ le_rfl)⟩

end Basic

section PrincipalSets
variable {α : Type*} [LE α] {a x : α}

/-- Principal downset `{x | x ≤ a}` of `a` in a psoset. -/
@[expose] def downset (a : α) : Set α := {x | x ≤ a}

lemma downset_def (a : α) : downset a = {x | x ≤ a} := rfl

/-- Principal upset `{x | a ≤ x}` of `a` in a psoset. -/
@[expose] def upset (a : α) : Set α := {x | a ≤ x}

lemma upset_def (a : α) : upset a = {x | a ≤ x} := rfl

@[simp, grind =] lemma mem_downset : x ∈ downset a ↔ x ≤ a := Iff.rfl

@[simp, grind =] lemma mem_upset : x ∈ upset a ↔ a ≤ x := Iff.rfl

end PrincipalSets

/-! ### 2. Reachability, Pseudo-Chains, and Cycles -/

section Reachability
variable {α : Type*} [LE α] {s t : Set α} {a b c : α}

/-- Reachability `a ≤* b` in a psoset: reflexive-transitive closure of `· ≤ ·`. -/
@[expose] def Reach (a b : α) : Prop := Relation.ReflTransGen (· ≤ ·) a b

lemma reach_def (a b : α) : Reach a b ↔ Relation.ReflTransGen (· ≤ ·) a b := Iff.rfl

@[refl] lemma Reach.refl (a : α) : Reach a a := Relation.ReflTransGen.refl

lemma Reach.rfl : Reach a a := Reach.refl a

lemma Reach.single (h : a ≤ b) : Reach a b := Relation.ReflTransGen.single h

@[trans] lemma Reach.trans (hab : Reach a b) (hbc : Reach b c) : Reach a c :=
  Relation.ReflTransGen.trans hab hbc

/-- Restricted reachability inside `s`: reflexive-transitive closure of `≤`-steps within `s`. -/
@[expose] def ReachIn (s : Set α) (a b : α) : Prop :=
  Relation.ReflTransGen (fun x y ↦ x ∈ s ∧ y ∈ s ∧ x ≤ y) a b

lemma reachIn_def (s : Set α) (a b : α) :
    ReachIn s a b ↔ Relation.ReflTransGen (fun x y ↦ x ∈ s ∧ y ∈ s ∧ x ≤ y) a b := Iff.rfl

@[refl] lemma ReachIn.refl (s : Set α) (a : α) : ReachIn s a a := Relation.ReflTransGen.refl

lemma ReachIn.rfl : ReachIn s a a := ReachIn.refl s a

lemma ReachIn.single (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) : ReachIn s a b :=
  Relation.ReflTransGen.single ⟨ha, hb, hab⟩

@[trans] lemma ReachIn.trans (hab : ReachIn s a b) (hbc : ReachIn s b c) : ReachIn s a c :=
  Relation.ReflTransGen.trans hab hbc

lemma ReachIn.reach (h : ReachIn s a b) : Reach a b :=
  Relation.ReflTransGen.mono (fun _ _ hxy ↦ hxy.2.2) a b h

lemma ReachIn.mono (hst : s ⊆ t) (h : ReachIn s a b) : ReachIn t a b :=
  Relation.ReflTransGen.mono (fun _ _ ⟨hx, hy, hxy⟩ ↦ ⟨hst hx, hst hy, hxy⟩) a b h

@[simp] lemma reachIn_univ (a b : α) : ReachIn Set.univ a b ↔ Reach a b := by
  simp only [ReachIn, Reach, Set.mem_univ, true_and]

private lemma exists_list_of_reachIn_ne (h : ReachIn s a b) (hne : a ≠ b) :
    ∃ l : List α, l.head? = some a ∧ l.getLast? = some b ∧
      (∀ x ∈ l, x ∈ s) ∧ l.IsChain (· ≤ ·) := by
  refine Relation.ReflTransGen.head_induction_on h (fun hne ↦ False.elim (hne rfl)) ?_ hne
  intro u v hstep _ ih huv
  by_cases hvb : v = b
  · subst hvb
    refine ⟨[u, v], rfl, rfl, fun x hx ↦ ?_, List.isChain_pair.mpr hstep.2.2⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hstep.1
    · rcases List.mem_singleton.mp hx' with rfl; exact hstep.2.1
  · obtain ⟨l, hhead, hlast, hmem, hchain⟩ := ih hvb
    cases l with
    | nil => simp at hhead
    | cons w ws =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      refine ⟨u :: w :: ws, rfl, hlast, fun x hx ↦ ?_,
        List.IsChain.cons_cons (hhead ▸ hstep.2.2) hchain⟩
      rcases List.mem_cons.mp hx with rfl | hmem'
      · exact hstep.1
      · exact hmem x hmem'

/-- Exact characterization of `ReachIn s a b` via a finite `≤`-chain inside `s` (or `a = b`). -/
theorem reachIn_iff_exists_list :
    ReachIn s a b ↔
      a = b ∨
        ∃ l : List α, l.head? = some a ∧ l.getLast? = some b ∧
          (∀ x ∈ l, x ∈ s) ∧ l.IsChain (· ≤ ·) := by
  constructor
  · intro h
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr (exists_list_of_reachIn_ne h hab)
  · rintro (rfl | ⟨l, hhead, hlast, hmem, hchain⟩)
    · exact ReachIn.refl s a
    · cases l with
      | nil => simp at hhead
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hlast
        refine List.relationReflTransGen_of_exists_isChain_cons xs ?_ hlast
        exact hchain.imp_of_mem_imp fun u v hu hv huv ↦ ⟨hmem u hu, hmem v hv, huv⟩

private lemma exists_step_of_reachIn_ne (h : ReachIn s a b) (hne : a ≠ b) :
    ∃ u ∈ s, u ≠ a ∧ a ≤ u ∧ ReachIn s u b := by
  refine Relation.ReflTransGen.head_induction_on h (fun hne ↦ False.elim (hne rfl)) ?_ hne
  intro u v hstep hrest ih huv
  by_cases huv_eq : u = v
  · subst huv_eq; exact ih huv
  · exact ⟨v, hstep.2.1, Ne.symm huv_eq, hstep.2.2, hrest⟩

/-- A subset `s` of a psoset is a **pseudo-chain** if every pair in `s` is `ReachIn s`-comparable.
-/
@[expose] def IsPseudoChain (s : Set α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ReachIn s x y ∨ ReachIn s y x

lemma isPseudoChain_iff (s : Set α) :
    IsPseudoChain s ↔ ∀ x ∈ s, ∀ y ∈ s, ReachIn s x y ∨ ReachIn s y x := Iff.rfl

/-- A subset `s` of a psoset is a **cycle** if every pair in `s` is mutually reachable in `s`. -/
@[expose] def IsCycle (s : Set α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ReachIn s x y ∧ ReachIn s y x

lemma isCycle_iff (s : Set α) :
    IsCycle s ↔ ∀ x ∈ s, ∀ y ∈ s, ReachIn s x y ∧ ReachIn s y x := Iff.rfl

lemma IsCycle.isPseudoChain (hs : IsCycle s) : IsPseudoChain s :=
  fun x hx y hy ↦ Or.inl (hs x hx y hy).1

@[simp] lemma isPseudoChain_singleton (a : α) : IsPseudoChain ({a} : Set α) := by
  intro x hx y hy; rw [Set.mem_singleton_iff] at hx hy; rw [hx, hy]
  exact Or.inl (ReachIn.refl {a} a)

@[simp] lemma isCycle_singleton (a : α) : IsCycle ({a} : Set α) := by
  intro x hx y hy; rw [Set.mem_singleton_iff] at hx hy; rw [hx, hy]
  exact ⟨ReachIn.refl {a} a, ReachIn.refl {a} a⟩

section CycleCard
variable {β : Type*} [LE β] [LT β] [Psoset β] {u : Set β}

/-- Every nontrivial cycle in a psoset contains at least three pairwise distinct elements. -/
theorem IsCycle.exists_three_distinct (hs : IsCycle u) (hnt : u.Nontrivial) :
    ∃ x ∈ u, ∃ y ∈ u, ∃ z ∈ u, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x, hx, w, hw, hxw⟩ := hnt
  obtain ⟨y, hy, hyx, hxy, _⟩ := exists_step_of_reachIn_ne (hs x hx w hw).1 hxw
  obtain ⟨z, hz, hzy, hyz, _⟩ := exists_step_of_reachIn_ne (hs y hy x hx).1 hyx
  have hxz : x ≠ z := fun h ↦ hyx (Psoset.le_antisymm x y hxy (h ▸ hyz)).symm
  exact ⟨x, hx, y, hy, z, hz, Ne.symm hyx, hxz, Ne.symm hzy⟩

/-- Every finite nontrivial cycle in a psoset has cardinality at least `3`. -/
theorem IsCycle.three_le_ncard (hs : IsCycle u) (hnt : u.Nontrivial) (hfin : u.Finite) :
    3 ≤ u.ncard := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := hs.exists_three_distinct hnt
  exact (Set.two_lt_ncard hfin).mpr ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩

end CycleCard
end Reachability

section PseudoChainType
/-- A psoset is a **pseudo-chain type** if `Set.univ` is a pseudo-chain. -/
@[expose] def IsPseudoChainType (α : Type*) [LE α] : Prop :=
  IsPseudoChain (Set.univ : Set α)

theorem isPseudoChainType_iff (α : Type*) [LE α] :
    IsPseudoChainType α ↔ ∀ x y : α, Reach x y ∨ Reach y x := by
  simp only [IsPseudoChainType, IsPseudoChain, Set.mem_univ, forall_const, reachIn_univ]
end PseudoChainType

/-! ### 3. Bounds, GLB, LUB, Extremal Elements, and Coatoms -/

section Bounds
variable {α : Type*} [LE α] {s : Set α} {a : α}

/-- `a` is a lower bound of `s` in a psoset if `a ≤ x` for all `x ∈ s`. -/
@[expose] def IsLowerBound (s : Set α) (a : α) : Prop := ∀ x ∈ s, a ≤ x

lemma isLowerBound_iff (s : Set α) (a : α) : IsLowerBound s a ↔ ∀ x ∈ s, a ≤ x := Iff.rfl

/-- `a` is an upper bound of `s` in a psoset if `x ≤ a` for all `x ∈ s`. -/
@[expose] def IsUpperBound (s : Set α) (a : α) : Prop := ∀ x ∈ s, x ≤ a

lemma isUpperBound_iff (s : Set α) (a : α) : IsUpperBound s a ↔ ∀ x ∈ s, x ≤ a := Iff.rfl

/-- `a` is a greatest lower bound (GLB) of `s` in a psoset. -/
@[expose] def IsGLB (s : Set α) (a : α) : Prop :=
  IsLowerBound s a ∧ ∀ b, IsLowerBound s b → b ≤ a

lemma isGLB_iff (s : Set α) (a : α) :
    IsGLB s a ↔ IsLowerBound s a ∧ ∀ b, IsLowerBound s b → b ≤ a := Iff.rfl

/-- `a` is a least upper bound (LUB) of `s` in a psoset. -/
@[expose] def IsLUB (s : Set α) (a : α) : Prop :=
  IsUpperBound s a ∧ ∀ b, IsUpperBound s b → a ≤ b

lemma isLUB_iff (s : Set α) (a : α) :
    IsLUB s a ↔ IsUpperBound s a ∧ ∀ b, IsUpperBound s b → a ≤ b := Iff.rfl

/-- `a` is a minimal element of `s` in a psoset. -/
@[expose] def IsMinimal (s : Set α) (a : α) : Prop := a ∈ s ∧ ∀ x ∈ s, x ≤ a → x = a

lemma isMinimal_iff (s : Set α) (a : α) :
    IsMinimal s a ↔ a ∈ s ∧ ∀ x ∈ s, x ≤ a → x = a := Iff.rfl

/-- `a` is a maximal element of `s` in a psoset. -/
@[expose] def IsMaximal (s : Set α) (a : α) : Prop := a ∈ s ∧ ∀ x ∈ s, a ≤ x → x = a

lemma isMaximal_iff (s : Set α) (a : α) :
    IsMaximal s a ↔ a ∈ s ∧ ∀ x ∈ s, a ≤ x → x = a := Iff.rfl

/-- `a` is a **coatom** if it is maximal in `{x | x ≠ ⊤}`. -/
@[expose] def IsCoatom [Top α] (a : α) : Prop := IsMaximal {x : α | x ≠ ⊤} a

end Bounds

section BoundsPsoset
variable {α : Type*} [LE α] [LT α] [Psoset α] {s : Set α} {a b : α}

/-- A greatest lower bound of `s` in a psoset is unique. -/
theorem IsGLB.unique (ha : IsGLB s a) (hb : IsGLB s b) : a = b :=
  Psoset.le_antisymm a b (hb.2 a ha.1) (ha.2 b hb.1)

/-- A least upper bound of `s` in a psoset is unique. -/
theorem IsLUB.unique (ha : IsLUB s a) (hb : IsLUB s b) : a = b :=
  Psoset.le_antisymm a b (ha.2 b hb.1) (hb.2 a ha.1)

theorem isCoatom_iff [Top α] (a : α) : IsCoatom a ↔ a ≠ ⊤ ∧ ∀ x : α, a < x → x = ⊤ := by
  refine ⟨fun ⟨ha, hmax⟩ ↦ ⟨ha, fun x hax ↦ ?_⟩, fun ⟨ha, htop⟩ ↦ ⟨ha, fun x hx hax ↦ ?_⟩⟩
  · by_contra hx; exact (ne_of_lt hax).symm (hmax x hx (le_of_lt hax))
  · by_contra hxa; exact hx (htop x (lt_of_le_of_ne hax (Ne.symm hxa)))

end BoundsPsoset

end Psoset

/-- A trellis is **complete** if every subset admits both a GLB and a LUB. -/
class IsCompleteTrellis (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α] : Prop where
  /-- Every subset admits a greatest lower bound. -/
  protected exists_isGLB : ∀ s : Set α, ∃ a, Psoset.IsGLB s a
  /-- Every subset admits a least upper bound. -/
  protected exists_isLUB : ∀ s : Set α, ∃ a, Psoset.IsLUB s a

/-! ### 4. Semitrellis, Trellis, and Bounded Calculus -/

namespace MeetSemiTrellis
attribute [simp] MeetSemiTrellis.inf_le_left MeetSemiTrellis.inf_le_right
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] {a b : α}

/-- Commutativity of meet in a meet-semitrellis. -/
theorem inf_comm (a b : α) : a ⊓ b = b ⊓ a :=
  Psoset.le_antisymm (a ⊓ b) (b ⊓ a)
    (MeetSemiTrellis.le_inf (a ⊓ b) b a (MeetSemiTrellis.inf_le_right a b)
      (MeetSemiTrellis.inf_le_left a b))
    (MeetSemiTrellis.le_inf (b ⊓ a) a b (MeetSemiTrellis.inf_le_right b a)
      (MeetSemiTrellis.inf_le_left b a))

@[simp] theorem inf_idem (a : α) : a ⊓ a = a :=
  Psoset.le_antisymm (a ⊓ a) a (MeetSemiTrellis.inf_le_left a a)
    (MeetSemiTrellis.le_inf a a a Psoset.le_rfl Psoset.le_rfl)

@[simp] theorem inf_eq_left_iff : a ⊓ b = a ↔ a ≤ b :=
  ⟨fun h ↦ h ▸ MeetSemiTrellis.inf_le_right a b,
   fun h ↦ Psoset.le_antisymm (a ⊓ b) a (MeetSemiTrellis.inf_le_left a b)
     (MeetSemiTrellis.le_inf a a b Psoset.le_rfl h)⟩

@[simp] theorem inf_eq_right_iff : a ⊓ b = b ↔ b ≤ a := by rw [inf_comm, inf_eq_left_iff]

theorem le_iff_inf_eq_left : a ≤ b ↔ a ⊓ b = a := inf_eq_left_iff.symm

theorem le_iff_inf_eq_right : a ≤ b ↔ b ⊓ a = a := inf_eq_right_iff.symm

lemma isGLB_pair (a b : α) : Psoset.IsGLB {a, b} (a ⊓ b) := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hx with rfl | hxb
    · exact MeetSemiTrellis.inf_le_left _ b
    · rw [Set.mem_singleton_iff] at hxb; subst hxb; exact MeetSemiTrellis.inf_le_right a _
  · exact MeetSemiTrellis.le_inf c a b (hc a (Set.mem_insert a {b}))
      (hc b (Set.mem_insert_of_mem a rfl))
end MeetSemiTrellis

namespace JoinSemiTrellis
attribute [simp] JoinSemiTrellis.le_sup_left JoinSemiTrellis.le_sup_right
variable {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α] {a b : α}

/-- Commutativity of join in a join-semitrellis. -/
theorem sup_comm (a b : α) : a ⊔ b = b ⊔ a :=
  Psoset.le_antisymm (a ⊔ b) (b ⊔ a)
    (JoinSemiTrellis.sup_le a b (b ⊔ a) (JoinSemiTrellis.le_sup_right b a)
      (JoinSemiTrellis.le_sup_left b a))
    (JoinSemiTrellis.sup_le b a (a ⊔ b) (JoinSemiTrellis.le_sup_right a b)
      (JoinSemiTrellis.le_sup_left a b))

@[simp] theorem sup_idem (a : α) : a ⊔ a = a :=
  Psoset.le_antisymm (a ⊔ a) a (JoinSemiTrellis.sup_le a a a Psoset.le_rfl Psoset.le_rfl)
    (JoinSemiTrellis.le_sup_left a a)

@[simp] theorem sup_eq_right_iff : a ⊔ b = b ↔ a ≤ b :=
  ⟨fun h ↦ h ▸ JoinSemiTrellis.le_sup_left a b,
   fun h ↦ Psoset.le_antisymm (a ⊔ b) b (JoinSemiTrellis.sup_le a b b h Psoset.le_rfl)
     (JoinSemiTrellis.le_sup_right a b)⟩

@[simp] theorem sup_eq_left_iff : a ⊔ b = a ↔ b ≤ a := by rw [sup_comm, sup_eq_right_iff]

theorem le_iff_sup_eq_right : a ≤ b ↔ a ⊔ b = b := sup_eq_right_iff.symm

theorem le_iff_sup_eq_left : a ≤ b ↔ b ⊔ a = b := sup_eq_left_iff.symm

lemma isLUB_pair (a b : α) : Psoset.IsLUB {a, b} (a ⊔ b) := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hx with rfl | hxb
    · exact JoinSemiTrellis.le_sup_left _ b
    · rw [Set.mem_singleton_iff] at hxb; subst hxb; exact JoinSemiTrellis.le_sup_right a _
  · exact JoinSemiTrellis.sup_le a b c (hc a (Set.mem_insert a {b}))
      (hc b (Set.mem_insert_of_mem a rfl))
end JoinSemiTrellis

namespace Trellis
section AbsorptionAndPartPreservation
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α]

@[simp] theorem sup_inf_self (a b : α) : a ⊔ (b ⊓ a) = a :=
  JoinSemiTrellis.sup_eq_left_iff.mpr (MeetSemiTrellis.inf_le_right b a)

@[simp] theorem sup_inf_self_left (a b : α) : a ⊔ (a ⊓ b) = a :=
  JoinSemiTrellis.sup_eq_left_iff.mpr (MeetSemiTrellis.inf_le_left a b)

@[simp] theorem inf_sup_self_right (a b : α) : (b ⊓ a) ⊔ a = a :=
  JoinSemiTrellis.sup_eq_right_iff.mpr (MeetSemiTrellis.inf_le_right b a)

@[simp] theorem inf_left_sup_self (a b : α) : (a ⊓ b) ⊔ a = a :=
  JoinSemiTrellis.sup_eq_right_iff.mpr (MeetSemiTrellis.inf_le_left a b)

@[simp] theorem inf_sup_self (a b : α) : a ⊓ (b ⊔ a) = a :=
  MeetSemiTrellis.inf_eq_left_iff.mpr (JoinSemiTrellis.le_sup_right b a)

@[simp] theorem inf_sup_self_left (a b : α) : a ⊓ (a ⊔ b) = a :=
  MeetSemiTrellis.inf_eq_left_iff.mpr (JoinSemiTrellis.le_sup_left a b)

@[simp] theorem sup_inf_self_right (a b : α) : (b ⊔ a) ⊓ a = a :=
  MeetSemiTrellis.inf_eq_right_iff.mpr (JoinSemiTrellis.le_sup_right b a)

@[simp] theorem sup_left_inf_self (a b : α) : (a ⊔ b) ⊓ a = a :=
  MeetSemiTrellis.inf_eq_right_iff.mpr (JoinSemiTrellis.le_sup_left a b)

/-- Skala part-preservation identity `a ⊔ ((a ⊓ b) ⊔ (a ⊓ c)) = a` in a trellis. -/
@[simp] theorem sup_inf_sup_inf (a b c : α) : a ⊔ ((a ⊓ b) ⊔ (a ⊓ c)) = a :=
  JoinSemiTrellis.sup_eq_left_iff.mpr (JoinSemiTrellis.sup_le (a ⊓ b) (a ⊓ c) a
    (MeetSemiTrellis.inf_le_left a b) (MeetSemiTrellis.inf_le_left a c))

/-- Dual Skala part-preservation identity `a ⊓ ((a ⊔ b) ⊓ (a ⊔ c)) = a` in a trellis. -/
@[simp] theorem inf_sup_inf_sup (a b c : α) : a ⊓ ((a ⊔ b) ⊓ (a ⊔ c)) = a :=
  MeetSemiTrellis.inf_eq_left_iff.mpr (MeetSemiTrellis.le_inf a (a ⊔ b) (a ⊔ c)
    (JoinSemiTrellis.le_sup_left a b) (JoinSemiTrellis.le_sup_left a c))

theorem inf_eq_left_iff_sup_eq_right (a b : α) : a ⊓ b = a ↔ a ⊔ b = b := by
  rw [MeetSemiTrellis.inf_eq_left_iff, JoinSemiTrellis.sup_eq_right_iff]
end AbsorptionAndPartPreservation
end Trellis

namespace BoundedPsoset
section PsosetBounds
variable {α : Type*} [LE α] [LT α] [Psoset α] [Bot α] [Top α] [BoundedPsoset α] {a : α}
attribute [simp] BoundedPsoset.bot_le BoundedPsoset.le_top

@[simp] theorem le_bot_iff : a ≤ ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ Psoset.le_antisymm a ⊥ h (BoundedPsoset.bot_le a), fun h ↦ h ▸ Psoset.le_rfl⟩

@[simp] theorem top_le_iff : ⊤ ≤ a ↔ a = ⊤ :=
  ⟨fun h ↦ Psoset.le_antisymm a ⊤ (BoundedPsoset.le_top a) h, fun h ↦ h ▸ Psoset.le_rfl⟩

lemma IsCoatom.lt_top (ha : Psoset.IsCoatom a) : a < ⊤ :=
  Psoset.lt_of_le_of_ne (BoundedPsoset.le_top a) ha.1
end PsosetBounds

section MeetSemiTrellisBounds
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] [Bot α] [Top α] [BoundedPsoset α]
  (a : α)
@[simp] theorem inf_bot_eq : a ⊓ ⊥ = ⊥ := le_bot_iff.mp (MeetSemiTrellis.inf_le_right a ⊥)

@[simp] theorem bot_inf_eq : ⊥ ⊓ a = ⊥ := le_bot_iff.mp (MeetSemiTrellis.inf_le_left ⊥ a)

@[simp] theorem inf_top_eq : a ⊓ ⊤ = a :=
  MeetSemiTrellis.inf_eq_left_iff.mpr (BoundedPsoset.le_top a)

@[simp] theorem top_inf_eq : ⊤ ⊓ a = a :=
  MeetSemiTrellis.inf_eq_right_iff.mpr (BoundedPsoset.le_top a)
end MeetSemiTrellisBounds

section JoinSemiTrellisBounds
variable {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α] [Bot α] [Top α] [BoundedPsoset α]
  (a : α)
@[simp] theorem sup_bot_eq : a ⊔ ⊥ = a :=
  JoinSemiTrellis.sup_eq_left_iff.mpr (BoundedPsoset.bot_le a)

@[simp] theorem bot_sup_eq : ⊥ ⊔ a = a :=
  JoinSemiTrellis.sup_eq_right_iff.mpr (BoundedPsoset.bot_le a)

@[simp] theorem sup_top_eq : a ⊔ ⊤ = ⊤ := top_le_iff.mp (JoinSemiTrellis.le_sup_right a ⊤)

@[simp] theorem top_sup_eq : ⊤ ⊔ a = ⊤ := top_le_iff.mp (JoinSemiTrellis.le_sup_left ⊤ a)
end JoinSemiTrellisBounds
end BoundedPsoset

/-! ### 5. Skala's Algebraic Characterization of Trellises -/

namespace Trellis

/-- Algebraic `≤` relation `a ⊓ b = a` induced by a binary meet operation. -/
@[expose, instance_reducible]
def ofAlgebraicLE (α : Type*) [Min α] : LE α := ⟨fun a b ↦ a ⊓ b = a⟩

/-- Algebraic `<` relation `a ⊓ b = a ∧ a ≠ b` induced by a binary meet operation. -/
@[expose, instance_reducible]
def ofAlgebraicLT (α : Type*) [Min α] : LT α := ⟨fun a b ↦ a ⊓ b = a ∧ a ≠ b⟩

section AlgebraicCharacterization
variable {α : Type*} [Min α] [Max α]

/-- Idempotence of `⊓` derived from join commutativity and the absorption laws. -/
theorem inf_idem_of_algebraic (sup_comm : ∀ a b : α, a ⊔ b = b ⊔ a)
    (sup_inf_self : ∀ a b : α, a ⊔ (b ⊓ a) = a)
    (inf_sup_self : ∀ a b : α, a ⊓ (b ⊔ a) = a) (a : α) : a ⊓ a = a := by
  have h1 : (a ⊓ a) ⊔ a = a := by rw [sup_comm, sup_inf_self a a]
  calc a ⊓ a = a ⊓ ((a ⊓ a) ⊔ a) := by rw [h1]
    _ = a := inf_sup_self a (a ⊓ a)

/-- Idempotence of `⊔` derived from meet commutativity and the absorption laws. -/
theorem sup_idem_of_algebraic (inf_comm : ∀ a b : α, a ⊓ b = b ⊓ a)
    (sup_inf_self : ∀ a b : α, a ⊔ (b ⊓ a) = a)
    (inf_sup_self : ∀ a b : α, a ⊓ (b ⊔ a) = a) (a : α) : a ⊔ a = a := by
  have h1 : (a ⊔ a) ⊓ a = a := by rw [inf_comm, inf_sup_self a a]
  calc a ⊔ a = a ⊔ ((a ⊔ a) ⊓ a) := by rw [h1]
    _ = a := sup_inf_self a (a ⊔ a)

/-- Equivalence `a ⊓ b = a ↔ a ⊔ b = b` derived from join commutativity and absorption. -/
theorem inf_eq_iff_sup_eq_of_algebraic (sup_comm : ∀ a b : α, a ⊔ b = b ⊔ a)
    (sup_inf_self : ∀ a b : α, a ⊔ (b ⊓ a) = a)
    (inf_sup_self : ∀ a b : α, a ⊓ (b ⊔ a) = a) (a b : α) : a ⊓ b = a ↔ a ⊔ b = b := by
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
  · calc a ⊔ b = b ⊔ a := sup_comm a b
      _ = b ⊔ (a ⊓ b) := by rw [hab]
      _ = b := sup_inf_self b a
  · calc a ⊓ b = a ⊓ (a ⊔ b) := by rw [hab]
      _ = a ⊓ (b ⊔ a) := by rw [sup_comm]
      _ = a := inf_sup_self a b

/-- **Skala's algebraic characterization**: construct a `Trellis` from commutative, absorptive,
and part-preserving operations `⊓` and `⊔`, defining `a ≤ b` as `a ⊓ b = a`. -/
theorem ofAlgebraic (inf_comm : ∀ a b : α, a ⊓ b = b ⊓ a)
    (sup_comm : ∀ a b : α, a ⊔ b = b ⊔ a)
    (sup_inf_self : ∀ a b : α, a ⊔ (b ⊓ a) = a)
    (inf_sup_self : ∀ a b : α, a ⊓ (b ⊔ a) = a)
    (sup_inf_sup_inf : ∀ a b c : α, a ⊔ ((a ⊓ b) ⊔ (a ⊓ c)) = a)
    (inf_sup_inf_sup : ∀ a b c : α, a ⊓ ((a ⊔ b) ⊓ (a ⊔ c)) = a) :
    @Trellis α (ofAlgebraicLE α) (ofAlgebraicLT α) _ _ := by
  let _ : LE α := ofAlgebraicLE α
  let _ : LT α := ofAlgebraicLT α
  refine
    { le_refl := inf_idem_of_algebraic sup_comm sup_inf_self inf_sup_self
      le_antisymm := fun a b hab hba ↦ hab.symm.trans ((inf_comm a b).trans hba)
      lt_iff_le_ne := fun _ _ ↦ Iff.rfl
      inf_le_left := fun a b ↦ by
        change (a ⊓ b) ⊓ a = a ⊓ b
        rw [inf_eq_iff_sup_eq_of_algebraic sup_comm sup_inf_self inf_sup_self,
          sup_comm, inf_comm a b, sup_inf_self]
      inf_le_right := fun a b ↦ by
        change (a ⊓ b) ⊓ b = a ⊓ b
        rw [inf_comm a b, inf_eq_iff_sup_eq_of_algebraic sup_comm sup_inf_self inf_sup_self,
          sup_comm, inf_comm b a, sup_inf_self]
      le_inf := fun a b c hab hac ↦ by
        change a ⊓ (b ⊓ c) = a
        have h1 : a ⊔ b = b :=
          (inf_eq_iff_sup_eq_of_algebraic sup_comm sup_inf_self inf_sup_self a b).mp hab
        have h2 : a ⊔ c = c :=
          (inf_eq_iff_sup_eq_of_algebraic sup_comm sup_inf_self inf_sup_self a c).mp hac
        calc a ⊓ (b ⊓ c) = a ⊓ ((a ⊔ b) ⊓ (a ⊔ c)) := by rw [h1, h2]
          _ = a := inf_sup_inf_sup a b c
      le_sup_left := fun a b ↦ by
        change a ⊓ (a ⊔ b) = a; rw [sup_comm, inf_sup_self]
      le_sup_right := fun a b ↦ by
        change b ⊓ (a ⊔ b) = b; exact inf_sup_self b a
      sup_le := fun a b c hac hbc ↦ by
        change (a ⊔ b) ⊓ c = a ⊔ b
        rw [inf_eq_iff_sup_eq_of_algebraic sup_comm sup_inf_self inf_sup_self]
        have ha : c ⊓ a = a := (inf_comm c a).trans hac
        have hb : c ⊓ b = b := (inf_comm c b).trans hbc
        calc (a ⊔ b) ⊔ c = c ⊔ (a ⊔ b) := sup_comm _ c
          _ = c ⊔ ((c ⊓ a) ⊔ (c ⊓ b)) := by rw [ha, hb]
          _ = c := sup_inf_sup_inf c a b }

end AlgebraicCharacterization

@[simp] lemma ofAlgebraic_le_iff {α : Type*} [Min α] (a b : α) :
    @LE.le α (ofAlgebraicLE α) a b ↔ a ⊓ b = a := Iff.rfl

end Trellis

/-! ### 6. Substructures, `Subtype`, `OrderDual`, and Lattice Conversions -/

section Substructures

/-- A subset `s` of a meet-semitrellis is a **meet-subtrellis** if it is closed under `⊓`. -/
@[expose] def IsMeetSubTrellis {α : Type*} [Min α] (s : Set α) : Prop :=
  ∀ ⦃a b : α⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s

lemma isMeetSubTrellis_iff {α : Type*} [Min α] (s : Set α) :
    IsMeetSubTrellis s ↔ ∀ ⦃a b : α⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s := Iff.rfl

/-- A subset `s` of a join-semitrellis is a **join-subtrellis** if it is closed under `⊔`. -/
@[expose] def IsJoinSubTrellis {α : Type*} [Max α] (s : Set α) : Prop :=
  ∀ ⦃a b : α⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s

lemma isJoinSubTrellis_iff {α : Type*} [Max α] (s : Set α) :
    IsJoinSubTrellis s ↔ ∀ ⦃a b : α⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s := Iff.rfl

/-- A subset `s` of a trellis is a **subtrellis** if it is closed under both `⊓` and `⊔`. -/
@[expose] def IsSubTrellis {α : Type*} [Min α] [Max α] (s : Set α) : Prop :=
  IsMeetSubTrellis s ∧ IsJoinSubTrellis s

lemma isSubTrellis_iff {α : Type*} [Min α] [Max α] (s : Set α) :
    IsSubTrellis s ↔ IsMeetSubTrellis s ∧ IsJoinSubTrellis s := Iff.rfl

/-- A subset `s` is **transitive on `s`** if `a ≤ b` and `b ≤ c` imply `a ≤ c` on `s`. -/
@[expose] def IsTransitiveOn {α : Type*} [LE α] (s : Set α) : Prop :=
  ∀ ⦃a b c : α⦄, a ∈ s → b ∈ s → c ∈ s → a ≤ b → b ≤ c → a ≤ c

lemma isTransitiveOn_iff {α : Type*} [LE α] (s : Set α) :
    IsTransitiveOn s ↔ ∀ ⦃a b c : α⦄, a ∈ s → b ∈ s → c ∈ s → a ≤ b → b ≤ c → a ≤ c :=
  Iff.rfl

/-- A subset `s` is a **meet-sublattice** if it is a meet-subtrellis and transitive on `s`. -/
@[expose] def IsMeetSubLattice {α : Type*} [LE α] [Min α] (s : Set α) : Prop :=
  IsMeetSubTrellis s ∧ IsTransitiveOn s

lemma isMeetSubLattice_iff {α : Type*} [LE α] [Min α] (s : Set α) :
    IsMeetSubLattice s ↔ IsMeetSubTrellis s ∧ IsTransitiveOn s := Iff.rfl

/-- A subset `s` is a **join-sublattice** if it is a join-subtrellis and transitive on `s`. -/
@[expose] def IsJoinSubLattice {α : Type*} [LE α] [Max α] (s : Set α) : Prop :=
  IsJoinSubTrellis s ∧ IsTransitiveOn s

lemma isJoinSubLattice_iff {α : Type*} [LE α] [Max α] (s : Set α) :
    IsJoinSubLattice s ↔ IsJoinSubTrellis s ∧ IsTransitiveOn s := Iff.rfl

/-- A subset `s` of a trellis is a **sublattice** if it is a subtrellis and transitive on `s`. -/
@[expose] def IsSubLattice {α : Type*} [LE α] [Min α] [Max α] (s : Set α) : Prop :=
  IsSubTrellis s ∧ IsTransitiveOn s

theorem isSubLattice_iff {α : Type*} [LE α] [Min α] [Max α] (s : Set α) :
    IsSubLattice s ↔ IsMeetSubLattice s ∧ IsJoinSubLattice s :=
  ⟨fun ⟨⟨hm, hj⟩, ht⟩ ↦ ⟨⟨hm, ht⟩, ⟨hj, ht⟩⟩, fun ⟨⟨hm, ht⟩, ⟨hj, _⟩⟩ ↦ ⟨⟨hm, hj⟩, ht⟩⟩

/-- Induced `Psoset` structure on a subtype `Subtype p`. -/
instance instPsosetSubtype {α : Type*} [LE α] [LT α] [Psoset α] (p : α → Prop) :
    Psoset (Subtype p) where
  le_refl a := Psoset.le_refl a.val
  le_antisymm _ _ hab hba := Subtype.ext (Psoset.le_antisymm _ _ hab hba)
  lt_iff_le_ne a b := by
    change a.val < b.val ↔ a.val ≤ b.val ∧ a ≠ b
    rw [Psoset.lt_iff_le_ne, Subtype.coe_ne_coe]

/-- Induced `Min` operation on a meet-subtrellis `s`. -/
@[expose, instance_reducible]
def MeetSemiTrellis.subtypeMin {α : Type*} [Min α] {s : Set α} (hs : IsMeetSubTrellis s) :
    Min s :=
  ⟨fun a b ↦ ⟨a.val ⊓ b.val, hs a.property b.property⟩⟩

/-- Induced `MeetSemiTrellis` structure on a meet-subtrellis `s`. -/
theorem MeetSemiTrellis.subtype {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] {s : Set α}
    (hs : IsMeetSubTrellis s) : @MeetSemiTrellis s _ _ (MeetSemiTrellis.subtypeMin hs) :=
  let _ : Min s := MeetSemiTrellis.subtypeMin hs
  { inf_le_left := fun a b ↦ MeetSemiTrellis.inf_le_left a.val b.val
    inf_le_right := fun a b ↦ MeetSemiTrellis.inf_le_right a.val b.val
    le_inf := fun a b c hab hac ↦ MeetSemiTrellis.le_inf a.val b.val c.val hab hac }

/-- Induced `Max` operation on a join-subtrellis `s`. -/
@[expose, instance_reducible]
def JoinSemiTrellis.subtypeMax {α : Type*} [Max α] {s : Set α} (hs : IsJoinSubTrellis s) :
    Max s :=
  ⟨fun a b ↦ ⟨a.val ⊔ b.val, hs a.property b.property⟩⟩

/-- Induced `JoinSemiTrellis` structure on a join-subtrellis `s`. -/
theorem JoinSemiTrellis.subtype {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α] {s : Set α}
    (hs : IsJoinSubTrellis s) : @JoinSemiTrellis s _ _ (JoinSemiTrellis.subtypeMax hs) :=
  let _ : Max s := JoinSemiTrellis.subtypeMax hs
  { le_sup_left := fun a b ↦ JoinSemiTrellis.le_sup_left a.val b.val
    le_sup_right := fun a b ↦ JoinSemiTrellis.le_sup_right a.val b.val
    sup_le := fun a b c hac hbc ↦ JoinSemiTrellis.sup_le a.val b.val c.val hac hbc }

/-- Induced `Trellis` structure on a subtrellis `s`. -/
theorem Trellis.subtype {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] {s : Set α}
    (hs : IsSubTrellis s) :
    @Trellis s _ _ (MeetSemiTrellis.subtypeMin hs.1) (JoinSemiTrellis.subtypeMax hs.2) :=
  let _ : Min s := MeetSemiTrellis.subtypeMin hs.1
  let _ : Max s := JoinSemiTrellis.subtypeMax hs.2
  { toMeetSemiTrellis := MeetSemiTrellis.subtype hs.1
    le_sup_left := (JoinSemiTrellis.subtype hs.2).le_sup_left
    le_sup_right := (JoinSemiTrellis.subtype hs.2).le_sup_right
    sup_le := (JoinSemiTrellis.subtype hs.2).sup_le }
end Substructures

section OrderDualInstances
/-- Dual `Psoset` structure on `OrderDual α`. -/
instance instPsosetOrderDual {α : Type*} [LE α] [LT α] [Psoset α] : Psoset (OrderDual α) where
  le_refl a := Psoset.le_refl (OrderDual.ofDual a)
  le_antisymm _ _ hab hba := OrderDual.ofDual.injective (Psoset.le_antisymm _ _ hba hab)
  lt_iff_le_ne a b := by
    change OrderDual.ofDual b < OrderDual.ofDual a ↔
      OrderDual.ofDual b ≤ OrderDual.ofDual a ∧ a ≠ b
    rw [Psoset.lt_iff_le_ne, ne_comm]; rfl

/-- Dual `MeetSemiTrellis` on `OrderDual α` induced by `JoinSemiTrellis α`. -/
instance instMeetSemiTrellisOrderDual {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α] :
    MeetSemiTrellis (OrderDual α) where
  inf_le_left a b := JoinSemiTrellis.le_sup_left (OrderDual.ofDual a) (OrderDual.ofDual b)
  inf_le_right a b := JoinSemiTrellis.le_sup_right (OrderDual.ofDual a) (OrderDual.ofDual b)
  le_inf a b c hab hac :=
    JoinSemiTrellis.sup_le (OrderDual.ofDual b) (OrderDual.ofDual c) (OrderDual.ofDual a) hab hac

/-- Dual `JoinSemiTrellis` on `OrderDual α` induced by `MeetSemiTrellis α`. -/
instance instJoinSemiTrellisOrderDual {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] :
    JoinSemiTrellis (OrderDual α) where
  le_sup_left a b := MeetSemiTrellis.inf_le_left (OrderDual.ofDual a) (OrderDual.ofDual b)
  le_sup_right a b := MeetSemiTrellis.inf_le_right (OrderDual.ofDual a) (OrderDual.ofDual b)
  sup_le a b c hac hbc :=
    MeetSemiTrellis.le_inf (OrderDual.ofDual c) (OrderDual.ofDual a) (OrderDual.ofDual b) hac hbc

/-- Dual `Trellis` structure on `OrderDual α`. -/
instance instTrellisOrderDual {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] :
    Trellis (OrderDual α) where

/-- Dual `BoundedPsoset` structure on `OrderDual α`. -/
instance instBoundedPsosetOrderDual {α : Type*} [LE α] [Bot α] [Top α] [BoundedPsoset α] :
    BoundedPsoset (OrderDual α) where
  bot_le a := BoundedPsoset.le_top (OrderDual.ofDual a)
  le_top a := BoundedPsoset.bot_le (OrderDual.ofDual a)

/-- Dual modularity identity in `Trellis α`: if `z ≤ x`, then `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ z`. -/
theorem IsModularTrellis.inf_sup_assoc_of_le {α : Type*} [LE α] [LT α] [Min α] [Max α]
    [Trellis α] [IsModularTrellis α] {x y z : α} (hzx : z ≤ x) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ z := by
  have h := IsModularTrellis.sup_inf_assoc_of_le (y := y) hzx
  rw [JoinSemiTrellis.sup_comm z (y ⊓ x), MeetSemiTrellis.inf_comm y x,
    JoinSemiTrellis.sup_comm z y, MeetSemiTrellis.inf_comm (y ⊔ z) x] at h
  exact h.symm

/-- Dual `IsModularTrellis` instance on `OrderDual α`. -/
instance instIsModularTrellisOrderDual {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α]
    [IsModularTrellis α] : IsModularTrellis (OrderDual α) where
  sup_inf_assoc_of_le {x y z} hxz := by
    apply OrderDual.ofDual.injective
    change OrderDual.ofDual x ⊓ (OrderDual.ofDual y ⊔ OrderDual.ofDual z) =
      (OrderDual.ofDual x ⊓ OrderDual.ofDual y) ⊔ OrderDual.ofDual z
    exact IsModularTrellis.inf_sup_assoc_of_le hxz
end OrderDualInstances

section Conversions
/-- Construct a `Psoset α` from a Mathlib `PartialOrder α`, reusing `≤` and `<`. -/
theorem Psoset.ofPartialOrder {α : Type*} [PartialOrder α] : Psoset α where
  le_refl := _root_.le_refl
  le_antisymm _ _ := _root_.le_antisymm
  lt_iff_le_ne _ _ := _root_.lt_iff_le_and_ne

/-- Construct a `Trellis α` from a Mathlib `Lattice α`, reusing `≤`, `<`, `⊓`, and `⊔`. -/
theorem Trellis.ofLattice {α : Type*} [Lattice α] : Trellis α where
  toPsoset := Psoset.ofPartialOrder
  inf_le_left _ _ := _root_.inf_le_left
  inf_le_right _ _ := _root_.inf_le_right
  le_inf _ _ _ := _root_.le_inf
  le_sup_left _ _ := _root_.le_sup_left
  le_sup_right _ _ := _root_.le_sup_right
  sup_le _ _ _ := _root_.sup_le

/-- Construct a `PartialOrder α` from a transitive `Psoset α`, reusing `≤` and `<`. -/
@[expose, instance_reducible]
def Psoset.toPartialOrder {α : Type*} [LE α] [LT α] [Psoset α]
    (htrans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c) : PartialOrder α where
  toLE := inferInstance
  toLT := inferInstance
  le_refl := Psoset.le_refl
  le_trans := htrans
  le_antisymm := Psoset.le_antisymm
  lt_iff_le_not_ge _ _ := Psoset.lt_iff_le_not_ge

/-- Construct a `Lattice α` from a transitive `Trellis α`, reusing `≤`, `<`, `⊓`, and `⊔`. -/
@[expose, instance_reducible]
def Trellis.toLattice {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α]
    (htrans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c) : Lattice α where
  toPartialOrder := Psoset.toPartialOrder htrans
  sup a b := a ⊔ b
  inf a b := a ⊓ b
  le_sup_left := JoinSemiTrellis.le_sup_left
  le_sup_right := JoinSemiTrellis.le_sup_right
  sup_le := JoinSemiTrellis.sup_le
  inf_le_left := MeetSemiTrellis.inf_le_left
  inf_le_right := MeetSemiTrellis.inf_le_right
  le_inf := MeetSemiTrellis.le_inf

/-- Construct a `BoundedPsoset α` from a `BoundedOrder α`. -/
theorem BoundedPsoset.ofBoundedOrder {α : Type*} [LE α] [BoundedOrder α] : BoundedPsoset α where
  bot_le _ := _root_.bot_le
  le_top _ := _root_.le_top

/-- Construct a `BoundedOrder α` from a `BoundedPsoset α`, reusing `⊥` and `⊤`. -/
@[expose, instance_reducible]
def BoundedPsoset.toBoundedOrder {α : Type*} [LE α] [Bot α] [Top α] [BoundedPsoset α] :
    BoundedOrder α where
  toBot := inferInstance
  toTop := inferInstance
  bot_le := BoundedPsoset.bot_le
  le_top := BoundedPsoset.le_top
end Conversions

/-! ### 7. Transitivity vs. Associativity and Modular Trellis Lemmas -/

namespace Trellis

/-- In any trellis `α`, transitivity of `≤`, joint associativity of `⊓` and `⊔`, associativity of
`⊓` alone, and associativity of `⊔` alone are equivalent. -/
theorem transitive_tfae (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α] :
    List.TFAE
      [IsTrans α (· ≤ ·),
       Std.Associative (α := α) (· ⊓ ·) ∧ Std.Associative (α := α) (· ⊔ ·),
       Std.Associative (α := α) (· ⊓ ·),
       Std.Associative (α := α) (· ⊔ ·)] := by
  tfae_have 1 → 2 := by
    intro htrans
    let _ : Lattice α := Trellis.toLattice htrans.trans
    exact ⟨⟨_root_.inf_assoc⟩, ⟨_root_.sup_assoc⟩⟩
  tfae_have 2 → 3 := And.left
  tfae_have 2 → 4 := And.right
  tfae_have 3 → 1 := by
    rintro ⟨hinf⟩
    refine ⟨fun x y z hxy hyz ↦ ?_⟩
    rw [MeetSemiTrellis.le_iff_inf_eq_left] at hxy hyz ⊢
    calc x ⊓ z = (x ⊓ y) ⊓ z := by rw [hxy]
      _ = x ⊓ (y ⊓ z) := hinf x y z
      _ = x ⊓ y := by rw [hyz]
      _ = x := hxy
  tfae_have 4 → 1 := by
    rintro ⟨hsup⟩
    refine ⟨fun x y z hxy hyz ↦ ?_⟩
    rw [JoinSemiTrellis.le_iff_sup_eq_right] at hxy hyz ⊢
    calc x ⊔ z = x ⊔ (y ⊔ z) := by rw [hyz]
      _ = (x ⊔ y) ⊔ z := (hsup x y z).symm
      _ = y ⊔ z := by rw [hxy]
      _ = z := hyz
  tfae_finish

end Trellis

namespace IsModularTrellis

private lemma not_cycle_three_step {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α]
    [IsModularTrellis α] {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a)
    (hne : a ≠ b) : False := by
  have hmod := IsModularTrellis.sup_inf_assoc_of_le (y := c) hab
  rw [MeetSemiTrellis.inf_eq_right_iff.mpr hbc,
    JoinSemiTrellis.sup_eq_left_iff.mpr hca,
    JoinSemiTrellis.sup_eq_right_iff.mpr hab,
    MeetSemiTrellis.inf_eq_left_iff.mpr hab] at hmod
  exact hne hmod.symm

private lemma cycle_three_next {α : Type*} [LE α] [LT α] [Psoset α] {s : Set α} {a b c : α}
    (hs : s = {a, b, c}) (hc : Psoset.IsCycle s)
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hab : a ≤ b) : b ≤ c := by
  have hb : b ∈ s := by rw [hs]; simp
  have hc_mem : c ∈ s := by rw [hs]; simp
  obtain ⟨v, hv, hvb, hbv, _⟩ := Psoset.exists_step_of_reachIn_ne (hc b hb c hc_mem).1 hbc_ne
  rw [hs] at hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with h | h | h
  · exact False.elim (hab_ne (Psoset.le_antisymm a b hab (h ▸ hbv)))
  · exact False.elim (hvb h)
  · exact h ▸ hbv

/-- No three distinct elements in a modular trellis can form a cycle. -/
theorem no_three_cycle {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] [IsModularTrellis α]
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Psoset.IsCycle ({x, y, z} : Set α) := by
  intro hc
  have hx : x ∈ ({x, y, z} : Set α) := by simp
  have hy : y ∈ ({x, y, z} : Set α) := by simp
  obtain ⟨u, hu, hux, hxu, _⟩ := Psoset.exists_step_of_reachIn_ne (hc x hx y hy).1 hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact hux rfl
  · have hyz_le : u ≤ z := cycle_three_next rfl hc hxy hyz hxu
    have hzx_le : z ≤ x := cycle_three_next (by ext; simp; tauto) hc hyz hxz.symm hyz_le
    exact not_cycle_three_step hxu hyz_le hzx_le hxy
  · have hzy_le : u ≤ y := cycle_three_next (by ext; simp; tauto) hc hxz hyz.symm hxu
    have hyx_le : y ≤ x := cycle_three_next (by ext; simp; tauto) hc hyz.symm hxy.symm hzy_le
    exact not_cycle_three_step hxu hzy_le hyx_le hxz

/-- In a bounded modular trellis, if `x ≤ z` and `x ⊔ y = ⊤`, then `x ⊓ y ≤ z`. -/
theorem inf_le_of_le_of_sup_eq_top {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α]
    [Bot α] [Top α] [BoundedPsoset α] [IsModularTrellis α] {x y z : α} (hxz : x ≤ z)
    (htop : x ⊔ y = ⊤) : x ⊓ y ≤ z := by
  have hz_eq : z = x ⊔ (y ⊓ z) := calc
    z = ⊤ ⊓ z := (BoundedPsoset.top_inf_eq z).symm
    _ = (x ⊔ y) ⊓ z := by rw [htop]
    _ = x ⊔ (y ⊓ z) := (IsModularTrellis.sup_inf_assoc_of_le hxz).symm
  have hxy_le_yz : x ⊓ y ≤ y ⊓ z := by
    rw [MeetSemiTrellis.le_iff_inf_eq_left, Trellis.inf_eq_left_iff_sup_eq_right]
    calc (x ⊓ y) ⊔ (y ⊓ z) = (y ⊓ z) ⊔ (x ⊓ y) := JoinSemiTrellis.sup_comm _ _
      _ = ((y ⊓ z) ⊔ x) ⊓ y :=
        IsModularTrellis.sup_inf_assoc_of_le (MeetSemiTrellis.inf_le_left y z)
      _ = (x ⊔ (y ⊓ z)) ⊓ y := by rw [JoinSemiTrellis.sup_comm]
      _ = z ⊓ y := by rw [← hz_eq]
      _ = y ⊓ z := MeetSemiTrellis.inf_comm z y
  have hy_inter : ((x ⊓ y) ⊔ z) ⊓ y = y ⊓ z := calc
    ((x ⊓ y) ⊔ z) ⊓ y = (x ⊓ y) ⊔ (z ⊓ y) :=
      (IsModularTrellis.sup_inf_assoc_of_le (MeetSemiTrellis.inf_le_right x y)).symm
    _ = (x ⊓ y) ⊔ (y ⊓ z) := by rw [MeetSemiTrellis.inf_comm z y]
    _ = y ⊓ z := JoinSemiTrellis.sup_eq_right_iff.mpr hxy_le_yz
  have hx_le_sup : x ≤ (x ⊓ y) ⊔ z := by
    rw [MeetSemiTrellis.le_iff_inf_eq_right]
    calc ((x ⊓ y) ⊔ z) ⊓ x = (x ⊓ y) ⊔ (z ⊓ x) :=
        (IsModularTrellis.sup_inf_assoc_of_le (MeetSemiTrellis.inf_le_left x y)).symm
      _ = (x ⊓ y) ⊔ x := by
        rw [MeetSemiTrellis.inf_comm z x, MeetSemiTrellis.inf_eq_left_iff.mpr hxz]
      _ = x := Trellis.inf_left_sup_self x y
  have hsup_eq : (x ⊓ y) ⊔ z = z := calc
    (x ⊓ y) ⊔ z = ⊤ ⊓ ((x ⊓ y) ⊔ z) := (BoundedPsoset.top_inf_eq _).symm
    _ = (x ⊔ y) ⊓ ((x ⊓ y) ⊔ z) := by rw [htop]
    _ = x ⊔ (y ⊓ ((x ⊓ y) ⊔ z)) := (IsModularTrellis.sup_inf_assoc_of_le hx_le_sup).symm
    _ = x ⊔ (((x ⊓ y) ⊔ z) ⊓ y) := by rw [MeetSemiTrellis.inf_comm y]
    _ = x ⊔ (y ⊓ z) := by rw [hy_inter]
    _ = z := hz_eq.symm
  exact JoinSemiTrellis.sup_eq_right_iff.mp hsup_eq

end IsModularTrellis

/-! ### 8. Concrete Witness: Five-Element Bounded Modular Non-Transitive Trellis -/

section ConcreteWitness

/-- Five-element bounded modular trellis `{bot, a, b, c, top}` with `bot < a < b < c < top` and
`¬ a ≤ c`, witnessing non-vacuity of `Trellis`, `BoundedPsoset`, `IsModularTrellis`, and
`IsCompleteTrellis` without transitivity. -/
inductive FiveTrellis : Type
  | bot | a | b | c | top

namespace FiveTrellis

/-- Natural-number index of a `FiveTrellis` element. -/
@[expose] def toNat : FiveTrellis → Nat
  | .bot => 0 | .a => 1 | .b => 2 | .c => 3 | .top => 4

/-- Computable decidable equality on `FiveTrellis`. -/
instance instDecidableEq : DecidableEq FiveTrellis :=
  fun x y ↦ decidable_of_iff (x.toNat = y.toNat) (by cases x <;> cases y <;> simp [toNat])

/-- Boolean-valued order relation on `FiveTrellis`. -/
@[expose] def leBool : FiveTrellis → FiveTrellis → Bool
  | .bot, _ | _, .top | .a, .a | .a, .b | .b, .b | .b, .c | .c, .c => true
  | _, _ => false

/-- Decidable `≤` relation on `FiveTrellis`. -/
instance instLE : LE FiveTrellis := ⟨fun x y ↦ leBool x y = true⟩

/-- Decidable `<` relation on `FiveTrellis`. -/
instance instLT : LT FiveTrellis := ⟨fun x y ↦ x ≤ y ∧ x ≠ y⟩

/-- `DecidableRel (· ≤ ·)` instance on `FiveTrellis`. -/
instance instDecidableLE : DecidableRel (α := FiveTrellis) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Meet operation on `FiveTrellis`. -/
instance instMin : Min FiveTrellis where
  min
    | .bot, _ | _, .bot | .a, .c | .c, .a => .bot
    | .top, y => y | x, .top => x
    | .a, .a | .a, .b | .b, .a => .a
    | .b, .b | .b, .c | .c, .b => .b
    | .c, .c => .c

/-- Join operation on `FiveTrellis`. -/
instance instMax : Max FiveTrellis where
  max
    | .top, _ | _, .top | .a, .c | .c, .a => .top
    | .bot, y => y | x, .bot => x
    | .a, .a => .a
    | .a, .b | .b, .a | .b, .b => .b
    | .b, .c | .c, .b | .c, .c => .c

/-- Bottom element of `FiveTrellis`. -/
instance instBot : Bot FiveTrellis := ⟨.bot⟩

/-- Top element of `FiveTrellis`. -/
instance instTop : Top FiveTrellis := ⟨.top⟩

/-- `Trellis` instance on `FiveTrellis`. -/
instance instTrellis : Trellis FiveTrellis where
  le_refl x := by cases x <;> decide
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [LE.le, leBool]
  lt_iff_le_ne _ _ := Iff.rfl
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, min]
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, max]

/-- `BoundedPsoset` instance on `FiveTrellis`. -/
instance instBoundedPsoset : BoundedPsoset FiveTrellis where
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

/-- `IsModularTrellis` instance on `FiveTrellis`. -/
@[expose] instance instIsModularTrellis : IsModularTrellis FiveTrellis where
  sup_inf_assoc_of_le {x y z} hxz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, min, max]

/-- `IsCompleteTrellis` instance on `FiveTrellis`. -/
instance instIsCompleteTrellis : IsCompleteTrellis FiveTrellis where
  exists_isGLB s := by
    classical
    by_cases hbot : FiveTrellis.bot ∈ s
    · exact ⟨.bot, fun x _ ↦ BoundedPsoset.bot_le x, fun u hu ↦ hu .bot hbot⟩
    by_cases ha : FiveTrellis.a ∈ s
    · by_cases hc : FiveTrellis.c ∈ s
      · exact ⟨.bot, fun x _ ↦ BoundedPsoset.bot_le x, fun u hu ↦ by
          have hua := hu .a ha; have huc := hu .c hc; cases u <;> simp_all [LE.le, leBool]⟩
      · exact ⟨.a, fun x hx ↦ by cases x <;> simp_all [LE.le, leBool], fun u hu ↦ hu .a ha⟩
    by_cases hb : FiveTrellis.b ∈ s
    · exact ⟨.b, fun x hx ↦ by cases x <;> simp_all [LE.le, leBool], fun u hu ↦ hu .b hb⟩
    by_cases hc : FiveTrellis.c ∈ s
    · exact ⟨.c, fun x hx ↦ by cases x <;> simp_all [LE.le, leBool], fun u hu ↦ hu .c hc⟩
    exact ⟨.top, fun x hx ↦ by cases x <;> simp_all [LE.le, leBool],
      fun _ _ ↦ BoundedPsoset.le_top _⟩
  exists_isLUB s := by
    classical
    by_cases htop : FiveTrellis.top ∈ s
    · exact ⟨.top, fun x _ ↦ BoundedPsoset.le_top x, fun u hu ↦ hu .top htop⟩
    by_cases hc : FiveTrellis.c ∈ s
    · by_cases ha : FiveTrellis.a ∈ s
      · exact ⟨.top, fun x _ ↦ BoundedPsoset.le_top x, fun u hu ↦ by
          have hau := hu .a ha; have hcu := hu .c hc; cases u <;> simp_all [LE.le, leBool]⟩
      · exact ⟨.c, fun x hx ↦ by cases x <;> simp_all [LE.le, leBool], fun u hu ↦ hu .c hc⟩
    by_cases hb : FiveTrellis.b ∈ s
    · exact ⟨.b, fun x hx ↦ by cases x <;> simp_all [LE.le, leBool], fun u hu ↦ hu .b hb⟩
    by_cases ha : FiveTrellis.a ∈ s
    · exact ⟨.a, fun x hx ↦ by cases x <;> simp_all [LE.le, leBool], fun u hu ↦ hu .a ha⟩
    exact ⟨.bot, fun x hx ↦ by cases x <;> simp_all [LE.le, leBool],
      fun _ _ ↦ BoundedPsoset.bot_le _⟩

/-- `FiveTrellis` fails transitivity (`a ≤ b` and `b ≤ c`, yet `¬ a ≤ c`). -/
theorem not_isTrans : ¬ IsTrans FiveTrellis (· ≤ ·) := fun h ↦
  Bool.noConfusion (h.trans FiveTrellis.a FiveTrellis.b FiveTrellis.c (by decide) (by decide))

/-- Strict chain `bot < a < b < c < top` together with `¬ a ≤ c` in `FiveTrellis`. -/
theorem chain_not_le :
    (FiveTrellis.bot < FiveTrellis.a) ∧ (FiveTrellis.a < FiveTrellis.b) ∧
    (FiveTrellis.b < FiveTrellis.c) ∧ (FiveTrellis.c < FiveTrellis.top) ∧
    ¬ (FiveTrellis.a ≤ FiveTrellis.c) := by
  refine ⟨⟨by decide, fun h ↦ nomatch h⟩, ⟨by decide, fun h ↦ nomatch h⟩,
    ⟨by decide, fun h ↦ nomatch h⟩, ⟨by decide, fun h ↦ nomatch h⟩, fun h ↦ Bool.noConfusion h⟩

end FiveTrellis
end ConcreteWitness
end PaperLib.Order
