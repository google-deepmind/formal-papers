module

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Fintype.Powerset

/-!
# Digital Hyperspaces: Nonempty Finite Subsets, Hyperspace Graphs, Induced Maps, and Retractions

Reusable Layer-3 foundations for digital hyperspaces `(2^X, \kappa')` and connected digital
hyperspaces `K(X, \kappa')` over arbitrary simple graphs `SimpleGraph V`:
1. Nonempty finite subsets `SimpleGraph.NonemptyFinset V` (membership, extensionality, `toSet`,
   `singleton`, `image`, `union`, `insert`, `card`, `subtype`, canonical instances, and
   `SimpleGraph.card_nonemptyFinset`).
2. Digital hyperspaces `SimpleGraph.hyperspaceGraph` and `SimpleGraph.connectedHyperspace` with
   `AdjOrEq`, singleton, pair, and union characterizations.
3. Induced hyperspace maps, characterizations of digital continuity and isomorphism, bundled
   `DigitalMap` functoriality, induced-subgraph isomorphisms, and retraction preservation.
4. Concrete cardinality and `pathGraph 3` hyperspace witnesses.

## Main declarations

- `NonemptyFinset`, `NonemptyFinset.ext`, `NonemptyFinset.toSet`, `NonemptyFinset.singleton`,
  `NonemptyFinset.image`, `NonemptyFinset.union`, `NonemptyFinset.insert`, `NonemptyFinset.card`,
  `NonemptyFinset.subtype`, `card_nonemptyFinset`.
- `hyperspaceAdj`, `hyperspaceGraph`, `hyperspaceGraph_def`, `hyperspaceGraph_adj`,
  `hyperspaceGraph_adjOrEq_iff`, `hyperspaceGraph_singleton_adj_iff`,
  `hyperspaceGraph_singleton_adjOrEq_iff`.
- `connectedSubset`, `mem_connectedSubset_iff`, `singleton_mem_connectedSubset`,
  `pair_mem_connectedSubset_of_adj`, `union_mem_connectedSubset_of_adjOrEq`,
  `connectedHyperspace`, `connectedHyperspace_def`, `connectedHyperspace_adj`,
  `connectedHyperspace_adjOrEq_iff`.
- `hyperspaceMapFun`, `isDigitalContinuous_hyperspaceMapFun_iff`,
  `IsDigitalContinuous.hyperspaceMapFun_mem_connectedSubset`,
  `DigitalMap.hyperspaceMapFun_mem_connectedSubset`,
  `isDigitalContinuous_connectedHyperspaceMapFun_iff`, `DigitalMap.hyperspaceMap`,
  `DigitalMap.connectedHyperspaceMap`, `hyperspaceMap_id`, `hyperspaceMap_comp`,
  `connectedHyperspaceMap_id`, `connectedHyperspaceMap_comp`, `Iso.hyperspace`,
  `Iso.connectedHyperspace`, `isDigitalIso_hyperspaceMapFun_iff`,
  `isDigitalIso_connectedHyperspaceMapFun_iff`, `image_subtypeVal_mem_connectedSubset_iff`,
  `hyperspaceInduceIso`, `connectedHyperspaceInduceIso`, `DigitalMap.hyperspaceRetraction`,
  `DigitalMap.connectedHyperspaceRetraction`, `IsDigitalRetraction.hyperspace`,
  `IsDigitalRetraction.connectedHyperspace`, `IsDigitalRetract.hyperspace`,
  `IsDigitalRetract.connectedHyperspace`, `IsDigitalRetraction.hyperspaceMap_fix`,
  `IsDigitalRetraction.connectedHyperspaceMap_fix`.
- `nonemptyFinset_fin_three_card_witness`, `hyperspaceGraph_pathGraph_three_witness`.

## References

* Laurence Boxer, *Hyperspaces and Function Graphs in Digital Topology*, arXiv:2108.13310 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Nonempty Finite Subsets -/

section NonemptyFinset

/-- A nonempty finite subset of `V`, packaged as a `Finset V` together with a nonemptiness
witness. -/
structure NonemptyFinset (V : Type*) where
  /-- Underlying `Finset V`. -/
  val : Finset V
  /-- Witness that `val` is nonempty. -/
  nonempty : val.Nonempty

namespace NonemptyFinset

section Basic

variable {U V W : Type*}

/-- Membership in a `NonemptyFinset V` is membership in its underlying `Finset V`. -/
instance instMembership : Membership V (NonemptyFinset V) where mem A x := x ∈ A.val

theorem mem_def (A : NonemptyFinset V) (x : V) : (x ∈ A) = (x ∈ A.val) := rfl

@[simp, grind =] theorem mem_mk {s : Finset V} {hs : s.Nonempty} {x : V} :
    x ∈ (⟨s, hs⟩ : NonemptyFinset V) ↔ x ∈ s := Iff.rfl

@[simp, grind =] theorem mem_val {A : NonemptyFinset V} {x : V} : x ∈ A.val ↔ x ∈ A := Iff.rfl

/-- `NonemptyFinset.val` is injective. -/
theorem val_injective : Function.Injective (val : NonemptyFinset V → Finset V) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; subst h; rfl

@[simp] theorem val_inj {A B : NonemptyFinset V} : A.val = B.val ↔ A = B := val_injective.eq_iff

/-- Extensionality for `NonemptyFinset V`: two nonempty finite subsets with the same elements are
equal. -/
@[ext] theorem ext {A B : NonemptyFinset V} (h : ∀ x : V, x ∈ A ↔ x ∈ B) : A = B :=
  val_injective (Finset.ext h)

/-- Every `NonemptyFinset V` contains at least one element. -/
theorem exists_mem (A : NonemptyFinset V) : ∃ x : V, x ∈ A := A.nonempty

/-- View a `NonemptyFinset V` as a `Set V`. -/
def toSet (A : NonemptyFinset V) : Set V := (A.val : Set V)

theorem toSet_def (A : NonemptyFinset V) : A.toSet = (A.val : Set V) := rfl

@[simp, grind =] theorem mem_toSet {A : NonemptyFinset V} {x : V} : x ∈ A.toSet ↔ x ∈ A := Iff.rfl

/-- The underlying set `A.toSet` of a `NonemptyFinset V` is nonempty. -/
theorem toSet_nonempty (A : NonemptyFinset V) : A.toSet.Nonempty := A.nonempty

/-- The underlying set `A.toSet` of a `NonemptyFinset V` is finite. -/
theorem toSet_finite (A : NonemptyFinset V) : A.toSet.Finite := A.val.finite_toSet

/-- `NonemptyFinset.toSet` is injective. -/
theorem toSet_injective : Function.Injective (toSet : NonemptyFinset V → Set V) :=
  fun _ _ h ↦ val_injective (Finset.coe_injective h)

@[simp] theorem toSet_inj {A B : NonemptyFinset V} : A.toSet = B.toSet ↔ A = B :=
  toSet_injective.eq_iff

/-- The singleton nonempty finite subset `{x}` of `V`. -/
def singleton (x : V) : NonemptyFinset V := ⟨{x}, Finset.singleton_nonempty x⟩

theorem singleton_def (x : V) : singleton x = ⟨{x}, Finset.singleton_nonempty x⟩ := rfl

/-- Singleton instance `{x} : NonemptyFinset V`. -/
instance instSingleton : Singleton V (NonemptyFinset V) := ⟨singleton⟩

@[simp, grind =] theorem singleton_eq (x : V) : singleton x = {x} := rfl

@[simp, grind =] theorem val_singleton (x : V) : ({x} : NonemptyFinset V).val = {x} := rfl

@[simp, grind =] theorem mem_singleton {x y : V} : y ∈ ({x} : NonemptyFinset V) ↔ y = x :=
  Finset.mem_singleton

@[simp, grind =] theorem toSet_singleton (x : V) : ({x} : NonemptyFinset V).toSet = {x} := by
  ext; simp

@[simp] theorem singleton_inj {x y : V} : ({x} : NonemptyFinset V) = {y} ↔ x = y :=
  ⟨fun h ↦ mem_singleton.mp (h ▸ mem_singleton.mpr rfl), fun h ↦ h ▸ rfl⟩

/-- Image of a `NonemptyFinset V` under a map `f : V → W`. -/
noncomputable def image (f : V → W) (A : NonemptyFinset V) : NonemptyFinset W :=
  let _ := Classical.decEq W; ⟨A.val.image f, A.nonempty.image f⟩

theorem image_def (f : V → W) (A : NonemptyFinset V) :
    A.image f = let _ := Classical.decEq W; ⟨A.val.image f, A.nonempty.image f⟩ := rfl

@[simp, grind =] theorem mem_image {f : V → W} {A : NonemptyFinset V} {y : W} :
    y ∈ A.image f ↔ ∃ x ∈ A, f x = y := by
  let _ := Classical.decEq W; exact Finset.mem_image

@[simp, grind =] theorem toSet_image (f : V → W) (A : NonemptyFinset V) :
    (A.image f).toSet = f '' A.toSet := by ext; simp

@[simp] theorem image_singleton (f : V → W) (x : V) :
    ({x} : NonemptyFinset V).image f = {f x} := by ext; simp [eq_comm]

@[simp] theorem image_id (A : NonemptyFinset V) : A.image id = A := by ext; simp

@[simp] theorem image_image (g : W → U) (f : V → W) (A : NonemptyFinset V) :
    (A.image f).image g = A.image (g ∘ f) := by ext; simp

/-- Composition law for `NonemptyFinset.image` as functions. -/
theorem image_comp (g : W → U) (f : V → W) :
    NonemptyFinset.image g ∘ NonemptyFinset.image f = NonemptyFinset.image (g ∘ f) :=
  funext (image_image g f)

/-- `NonemptyFinset.image f` is injective whenever `f` is injective. -/
theorem image_injective {f : V → W} (hf : Function.Injective f) :
    Function.Injective (image f) := by
  intro A B h; ext x
  simpa [mem_image, hf.eq_iff] using congrArg (f x ∈ ·) h

/-- `NonemptyFinset.image f` is injective if and only if `f` is injective. -/
theorem image_injective_iff {f : V → W} :
    Function.Injective (image f) ↔ Function.Injective f := by
  refine ⟨fun h x y hxy ↦ ?_, image_injective⟩
  exact singleton_inj.mp (h (by simp [hxy]))

/-- `NonemptyFinset.image f` is surjective whenever `f` is surjective. -/
theorem image_surjective {f : V → W} (hf : Function.Surjective f) :
    Function.Surjective (image f) := by
  intro B; refine ⟨B.image (Function.surjInv hf), ?_⟩
  ext w; simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [Function.surjInv_eq hf]
  · intro hw; exact ⟨Function.surjInv hf w, ⟨w, hw, rfl⟩, Function.surjInv_eq hf w⟩

/-- `NonemptyFinset.image f` is surjective if and only if `f` is surjective. -/
theorem image_surjective_iff {f : V → W} :
    Function.Surjective (image f) ↔ Function.Surjective f := by
  refine ⟨fun h w ↦ ?_, image_surjective⟩
  obtain ⟨A, hA⟩ := h {w}; obtain ⟨v, hv⟩ := A.exists_mem
  have hfw : f v ∈ ({w} : NonemptyFinset W) := by rw [← hA]; exact mem_image.mpr ⟨v, hv, rfl⟩
  exact ⟨v, mem_singleton.mp hfw⟩

/-- `NonemptyFinset.image f` is bijective if and only if `f` is bijective. -/
theorem image_bijective_iff {f : V → W} :
    Function.Bijective (image f) ↔ Function.Bijective f :=
  and_congr image_injective_iff image_surjective_iff

/-- Binary union of two `NonemptyFinset V` values. -/
noncomputable def union (A B : NonemptyFinset V) : NonemptyFinset V :=
  let _ := Classical.decEq V; ⟨A.val ∪ B.val, A.nonempty.mono Finset.subset_union_left⟩

theorem union_def (A B : NonemptyFinset V) :
    A.union B =
      let _ := Classical.decEq V
      ⟨A.val ∪ B.val, A.nonempty.mono Finset.subset_union_left⟩ := rfl

/-- Union instance `A ∪ B` on `NonemptyFinset V`. -/
noncomputable instance instUnion : Union (NonemptyFinset V) := ⟨union⟩

@[simp, grind =] theorem union_eq (A B : NonemptyFinset V) : A.union B = A ∪ B := rfl

@[simp, grind =] theorem mem_union {A B : NonemptyFinset V} {x : V} :
    x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  let _ := Classical.decEq V; exact Finset.mem_union

@[simp, grind =] theorem toSet_union (A B : NonemptyFinset V) :
    (A ∪ B).toSet = A.toSet ∪ B.toSet := by ext; simp

/-- Commutativity of `NonemptyFinset` union. -/
theorem union_comm (A B : NonemptyFinset V) : A ∪ B = B ∪ A := by ext; simp [or_comm]

/-- Associativity of `NonemptyFinset` union. -/
theorem union_assoc (A B C : NonemptyFinset V) : (A ∪ B) ∪ C = A ∪ (B ∪ C) := by
  ext; simp [or_assoc]

@[simp] theorem union_self (A : NonemptyFinset V) : A ∪ A = A := by ext; simp

/-- `NonemptyFinset.image` distributes over `∪`. -/
theorem image_union (f : V → W) (A B : NonemptyFinset V) :
    (A ∪ B).image f = A.image f ∪ B.image f := by
  ext y; simp only [mem_image, mem_union]
  exact ⟨by rintro ⟨x, hx | hx, rfl⟩ <;> [left; right] <;> exact ⟨x, hx, rfl⟩,
    by rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact ⟨x, by simp [hx], rfl⟩⟩

/-- Insert an element `x : V` into a `NonemptyFinset V`. -/
noncomputable def insert (x : V) (A : NonemptyFinset V) : NonemptyFinset V :=
  let _ := Classical.decEq V; ⟨Insert.insert x A.val, Finset.insert_nonempty x A.val⟩

theorem insert_def (x : V) (A : NonemptyFinset V) :
    NonemptyFinset.insert x A =
      let _ := Classical.decEq V
      ⟨Insert.insert x A.val, Finset.insert_nonempty x A.val⟩ := rfl

/-- Insert instance `Insert.insert x A` on `NonemptyFinset V`. -/
noncomputable instance instInsert : Insert V (NonemptyFinset V) := ⟨insert⟩

@[simp, grind =] theorem insert_eq (x : V) (A : NonemptyFinset V) :
    NonemptyFinset.insert x A = Insert.insert x A := rfl

@[simp, grind =] theorem mem_insert {x y : V} {A : NonemptyFinset V} :
    y ∈ Insert.insert x A ↔ y = x ∨ y ∈ A := by
  let _ := Classical.decEq V; exact Finset.mem_insert

@[simp, grind =] theorem toSet_insert (x : V) (A : NonemptyFinset V) :
    (Insert.insert x A).toSet = Insert.insert x A.toSet := by ext; simp

@[simp] theorem insert_eq_of_mem {x : V} {A : NonemptyFinset V} (hx : x ∈ A) :
    Insert.insert x A = A := by
  ext y; simp only [mem_insert, or_iff_right_iff_imp]; rintro rfl; exact hx

/-- Insertion equals union with a singleton. -/
theorem insert_eq_singleton_union (x : V) (A : NonemptyFinset V) :
    Insert.insert x A = {x} ∪ A := by ext; simp

/-- `NonemptyFinset.image` commutes with insertion. -/
theorem image_insert (f : V → W) (x : V) (A : NonemptyFinset V) :
    (Insert.insert x A).image f = Insert.insert (f x) (A.image f) := by
  ext y
  simp only [mem_image, mem_insert]
  exact ⟨by rintro ⟨a, rfl | ha, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨a, ha, rfl⟩],
    by rintro (rfl | ⟨a, ha, rfl⟩); exacts [⟨x, Or.inl rfl, rfl⟩, ⟨a, Or.inr ha, rfl⟩]⟩

/-- Cardinality of a `NonemptyFinset V`. -/
def card (A : NonemptyFinset V) : ℕ := A.val.card

theorem card_def (A : NonemptyFinset V) : A.card = A.val.card := rfl

/-- Every `NonemptyFinset V` has strictly positive cardinality. -/
theorem card_pos (A : NonemptyFinset V) : 0 < A.card := A.nonempty.card_pos

/-- Every `NonemptyFinset V` has cardinality at least `1`. -/
theorem one_le_card (A : NonemptyFinset V) : 1 ≤ A.card := A.card_pos

@[simp, grind =] theorem card_singleton (x : V) : ({x} : NonemptyFinset V).card = 1 :=
  Finset.card_singleton x

/-- A `NonemptyFinset V` has cardinality `1` if and only if it is a singleton. -/
theorem card_eq_one_iff {A : NonemptyFinset V} : A.card = 1 ↔ ∃ x : V, A = {x} := by
  simp only [card_def, Finset.card_eq_one, ← val_inj, val_singleton]

/-- Inserting a fresh element increases `NonemptyFinset.card` by `1`. -/
theorem card_insert_of_notMem {x : V} {A : NonemptyFinset V} (hx : x ∉ A) :
    (Insert.insert x A).card = A.card + 1 := by
  let _ := Classical.decEq V
  change (Insert.insert x A.val).card = A.val.card + 1
  exact Finset.card_insert_of_notMem hx

/-- Restrict a `NonemptyFinset V` to `{x : V // p x}` when every member satisfies `p`. -/
def subtype (p : V → Prop) (A : NonemptyFinset V) (hA : ∀ x ∈ A, p x) :
    NonemptyFinset (Subtype p) :=
  ⟨A.val.attach.map
    ⟨fun x ↦ ⟨x.val, hA x.val x.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩,
    by
      obtain ⟨x, hx⟩ := A.nonempty
      exact ⟨⟨x, hA x hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩⟩

@[simp, grind =] theorem mem_subtype {p : V → Prop} {A : NonemptyFinset V}
    {hA : ∀ x ∈ A, p x} {y : Subtype p} :
    y ∈ A.subtype p hA ↔ y.val ∈ A := by
  simp only [subtype, mem_mk, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ (congrArg Subtype.val hxy) ▸ hx,
    fun hy ↦ ⟨y.val, hy, Subtype.ext rfl⟩⟩

/-- Canonical equivalence between `NonemptyFinset V` and `{ s : Finset V // s.Nonempty }`. -/
def subtypeEquiv : NonemptyFinset V ≃ { s : Finset V // s.Nonempty } where
  toFun A := ⟨A.val, A.nonempty⟩
  invFun s := ⟨s.val, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `NonemptyFinset V` whenever `V` has decidable equality. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (NonemptyFinset V) :=
  fun A B ↦ decidable_of_iff (A.val = B.val) val_inj

/-- Nonemptiness of `NonemptyFinset V` whenever `V` is nonempty. -/
instance instNonempty [Nonempty V] : Nonempty (NonemptyFinset V) :=
  ‹Nonempty V›.map singleton

/-- Finiteness of `NonemptyFinset V` whenever `V` is finite. -/
instance instFinite [Finite V] : Finite (NonemptyFinset V) := by
  cases nonempty_fintype V
  exact Finite.of_injective val val_injective

/-- `Fintype` instance on `NonemptyFinset V` whenever `V` is a `Fintype`. -/
instance instFintype [Fintype V] : Fintype (NonemptyFinset V) :=
  Fintype.ofEquiv { s : Finset V // s.Nonempty } subtypeEquiv.symm

end Basic

end NonemptyFinset

/-- On a finite vertex type `V`, there are exactly `2 ^ Fintype.card V - 1` nonempty finite
subsets. -/
theorem card_nonemptyFinset {V : Type*} [Fintype V] :
    Fintype.card (NonemptyFinset V) = 2 ^ Fintype.card V - 1 := by
  classical
  have h1 : Fintype.card (NonemptyFinset V) = Fintype.card { s : Finset V // s.Nonempty } :=
    Fintype.card_congr NonemptyFinset.subtypeEquiv
  have h2 : Fintype.card { s : Finset V // s.Nonempty } = Fintype.card { s : Finset V // s ≠ ∅ } :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.ne_empty_iff_nonempty.symm)
  have h3 : Fintype.card { s : Finset V // s ≠ ∅ } =
      ((Finset.univ : Finset (Finset V)).erase ∅).card := by
    rw [Fintype.card_subtype]; congr 1; ext s; simp
  rw [h1, h2, h3, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset]

end NonemptyFinset

/-! ### 2. Digital Hyperspaces `(2^X, \kappa')` and `K(X, \kappa')` -/

section HyperspaceGraph

variable {V : Type*}

/-- Hyperspace adjacency between nonempty finite subsets `A` and `B` of a simple graph `G`:
`A ≠ B`, every element of `A` is adjacent or equal to some element of `B`, and every element
of `B` is adjacent or equal to some element of `A`. -/
def hyperspaceAdj (G : SimpleGraph V) (A B : NonemptyFinset V) : Prop :=
  A ≠ B ∧ (∀ a ∈ A, ∃ b ∈ B, G.AdjOrEq a b) ∧ (∀ b ∈ B, ∃ a ∈ A, G.AdjOrEq b a)

theorem hyperspaceAdj_def (G : SimpleGraph V) (A B : NonemptyFinset V) :
    G.hyperspaceAdj A B =
      (A ≠ B ∧ (∀ a ∈ A, ∃ b ∈ B, G.AdjOrEq a b) ∧ (∀ b ∈ B, ∃ a ∈ A, G.AdjOrEq b a)) := rfl

@[simp, grind =] theorem hyperspaceAdj_iff {G : SimpleGraph V} {A B : NonemptyFinset V} :
    G.hyperspaceAdj A B ↔
      A ≠ B ∧ (∀ a ∈ A, ∃ b ∈ B, G.AdjOrEq a b) ∧ (∀ b ∈ B, ∃ a ∈ A, G.AdjOrEq b a) := Iff.rfl

/-- Symmetry of `SimpleGraph.hyperspaceAdj`. -/
theorem hyperspaceAdj_symm {G : SimpleGraph V} {A B : NonemptyFinset V}
    (h : G.hyperspaceAdj A B) : G.hyperspaceAdj B A :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Irreflexivity of `SimpleGraph.hyperspaceAdj`. -/
theorem hyperspaceAdj_irrefl (G : SimpleGraph V) (A : NonemptyFinset V) :
    ¬ G.hyperspaceAdj A A := fun h ↦ h.1 rfl

/-- The full digital hyperspace `(2^X, \kappa')` as a simple graph on `NonemptyFinset V`. -/
def hyperspaceGraph (G : SimpleGraph V) : SimpleGraph (NonemptyFinset V) where
  Adj := G.hyperspaceAdj
  symm.symm _ _ h := hyperspaceAdj_symm h
  loopless.irrefl A h := hyperspaceAdj_irrefl G A h

theorem hyperspaceGraph_def (G : SimpleGraph V) :
    G.hyperspaceGraph =
      { Adj := G.hyperspaceAdj
        symm.symm := fun _ _ h ↦ hyperspaceAdj_symm h
        loopless.irrefl := fun A h ↦ hyperspaceAdj_irrefl G A h } := rfl

@[simp, grind =] theorem hyperspaceGraph_adj {G : SimpleGraph V} {A B : NonemptyFinset V} :
    G.hyperspaceGraph.Adj A B ↔ G.hyperspaceAdj A B := Iff.rfl

/-- Characterization of reflexive adjacency `AdjOrEq` in `G.hyperspaceGraph`. -/
theorem hyperspaceGraph_adjOrEq_iff {G : SimpleGraph V} {A B : NonemptyFinset V} :
    G.hyperspaceGraph.AdjOrEq A B ↔
      (∀ a ∈ A, ∃ b ∈ B, G.AdjOrEq a b) ∧ (∀ b ∈ B, ∃ a ∈ A, G.AdjOrEq b a) := by
  rw [adjOrEq_iff]
  constructor
  · rintro (h | rfl)
    · exact h.2
    · exact ⟨fun a ha ↦ ⟨a, ha, adjOrEq_refl G a⟩, fun b hb ↦ ⟨b, hb, adjOrEq_refl G b⟩⟩
  · intro h; by_cases hAB : A = B
    · exact Or.inr hAB
    · exact Or.inl ⟨hAB, h⟩

/-- Two singletons `{x}` and `{y}` are adjacent in `G.hyperspaceGraph` if and only if `x` and `y`
are adjacent in `G`. -/
theorem hyperspaceGraph_singleton_adj_iff {G : SimpleGraph V} {x y : V} :
    G.hyperspaceGraph.Adj ({x} : NonemptyFinset V) {y} ↔ G.Adj x y := by
  simp only [hyperspaceGraph_adj, hyperspaceAdj_iff, ne_eq, NonemptyFinset.singleton_inj,
    NonemptyFinset.mem_singleton, forall_eq, exists_eq_left]
  constructor
  · rintro ⟨hne, hxy, _⟩; exact (adjOrEq_iff.mp hxy).resolve_right hne
  · intro hxy; exact ⟨G.ne_of_adj hxy, adjOrEq_iff.mpr (Or.inl hxy),
      adjOrEq_iff.mpr (Or.inl hxy.symm)⟩

/-- Two singletons `{x}` and `{y}` satisfy `AdjOrEq` in `G.hyperspaceGraph` if and only if `x`
and `y` satisfy `AdjOrEq` in `G`. -/
theorem hyperspaceGraph_singleton_adjOrEq_iff {G : SimpleGraph V} {x y : V} :
    G.hyperspaceGraph.AdjOrEq ({x} : NonemptyFinset V) {y} ↔ G.AdjOrEq x y := by
  simp only [adjOrEq_iff, hyperspaceGraph_singleton_adj_iff, NonemptyFinset.singleton_inj]

/-- The set of nonempty finite subsets `A` of `V` whose induced subgraph `G.induce A.toSet` is
connected. -/
def connectedSubset (G : SimpleGraph V) : Set (NonemptyFinset V) :=
  { A | (G.induce A.toSet).Connected }

theorem connectedSubset_def (G : SimpleGraph V) :
    G.connectedSubset = { A | (G.induce A.toSet).Connected } := rfl

@[simp, grind =] theorem mem_connectedSubset_iff {G : SimpleGraph V} {A : NonemptyFinset V} :
    A ∈ G.connectedSubset ↔ (G.induce A.toSet).Connected := Iff.rfl

/-- Every singleton `{x}` induces a connected subgraph of `G`. -/
theorem singleton_mem_connectedSubset (G : SimpleGraph V) (x : V) :
    ({x} : NonemptyFinset V) ∈ G.connectedSubset := by
  rw [mem_connectedSubset_iff, NonemptyFinset.toSet_singleton, induce_singleton_eq_top]
  exact connected_top

/-- Any adjacent pair `{x, y}` induces a connected subgraph of `G`. -/
theorem pair_mem_connectedSubset_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    (Insert.insert x ({y} : NonemptyFinset V)) ∈ G.connectedSubset := by
  have hne : Nonempty (Insert.insert x ({y} : NonemptyFinset V)).toSet :=
    (Insert.insert x ({y} : NonemptyFinset V)).toSet_nonempty.to_subtype
  have hadj : (G.induce (Insert.insert x ({y} : NonemptyFinset V)).toSet).Adj
      ⟨x, by simp⟩ ⟨y, by simp⟩ := h
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  simp only [NonemptyFinset.mem_toSet, NonemptyFinset.mem_insert,
    NonemptyFinset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  exacts [Reachable.refl _, hadj.reachable, hadj.symm.reachable, Reachable.refl _]

/-- If `A` and `B` belong to `G.connectedSubset` and satisfy `G.hyperspaceGraph.AdjOrEq A B`, then
their union `A ∪ B` also belongs to `G.connectedSubset`. -/
theorem union_mem_connectedSubset_of_adjOrEq {G : SimpleGraph V} {A B : NonemptyFinset V}
    (hA : A ∈ G.connectedSubset) (hB : B ∈ G.connectedSubset)
    (hadj : G.hyperspaceGraph.AdjOrEq A B) : A ∪ B ∈ G.connectedSubset := by
  have hne : Nonempty (A ∪ B).toSet := (A ∪ B).toSet_nonempty.to_subtype
  obtain ⟨a₀, ha₀⟩ := A.exists_mem
  obtain ⟨b₀, hb₀, hab₀⟩ := (hyperspaceGraph_adjOrEq_iff.mp hadj).1 a₀ ha₀
  let iA : G.induce A.toSet →g G.induce (A ∪ B).toSet :=
    ⟨fun x ↦ ⟨x.val, by simp [x.property]⟩, fun h ↦ h⟩
  let iB : G.induce B.toSet →g G.induce (A ∪ B).toSet :=
    ⟨fun y ↦ ⟨y.val, by simp [y.property]⟩, fun h ↦ h⟩
  have ha₀_mem : a₀ ∈ (A ∪ B).toSet := by simp [ha₀]
  have hb₀_mem : b₀ ∈ (A ∪ B).toSet := by simp [hb₀]
  have hbridge : (G.induce (A ∪ B).toSet).Reachable ⟨a₀, ha₀_mem⟩ ⟨b₀, hb₀_mem⟩ := by
    rcases adjOrEq_iff.mp hab₀ with h | hEq
    · exact (show (G.induce (A ∪ B).toSet).Adj ⟨a₀, ha₀_mem⟩ ⟨b₀, hb₀_mem⟩ from h).reachable
    · exact (Subtype.ext hEq : (⟨a₀, ha₀_mem⟩ : (A ∪ B).toSet) = ⟨b₀, hb₀_mem⟩) ▸
        Reachable.refl _
  have hreach_a₀ : ∀ w : (A ∪ B).toSet,
      (G.induce (A ∪ B).toSet).Reachable w ⟨a₀, ha₀_mem⟩ := by
    rintro ⟨w, hw⟩
    simp only [NonemptyFinset.mem_toSet, NonemptyFinset.mem_union] at hw
    rcases hw with hwA | hwB
    · exact ((mem_connectedSubset_iff.mp hA) ⟨w, hwA⟩ ⟨a₀, ha₀⟩).map iA
    · exact (((mem_connectedSubset_iff.mp hB) ⟨w, hwB⟩ ⟨b₀, hb₀⟩).map iB).trans hbridge.symm
  exact ⟨fun u v ↦ (hreach_a₀ u).trans (hreach_a₀ v).symm⟩

/-- The connected digital hyperspace `K(X, \kappa')`, obtained by inducing `G.hyperspaceGraph` on
`G.connectedSubset`. -/
def connectedHyperspace (G : SimpleGraph V) : SimpleGraph G.connectedSubset :=
  G.hyperspaceGraph.induce G.connectedSubset

theorem connectedHyperspace_def (G : SimpleGraph V) :
    G.connectedHyperspace = G.hyperspaceGraph.induce G.connectedSubset := rfl

@[simp, grind =] theorem connectedHyperspace_adj {G : SimpleGraph V}
    {A B : G.connectedSubset} : G.connectedHyperspace.Adj A B ↔ G.hyperspaceGraph.Adj A.val B.val :=
  Iff.rfl

/-- Characterization of reflexive adjacency `AdjOrEq` in `G.connectedHyperspace`. -/
theorem connectedHyperspace_adjOrEq_iff {G : SimpleGraph V} {A B : G.connectedSubset} :
    G.connectedHyperspace.AdjOrEq A B ↔
      (∀ a ∈ A.val, ∃ b ∈ B.val, G.AdjOrEq a b) ∧ (∀ b ∈ B.val, ∃ a ∈ A.val, G.AdjOrEq b a) := by
  rw [← hyperspaceGraph_adjOrEq_iff, adjOrEq_iff, adjOrEq_iff, connectedHyperspace_adj,
    Subtype.ext_iff]

end HyperspaceGraph

/-! ### 3. Induced Maps, Continuity, Isomorphism, Functoriality, and Retractions -/

section HyperspaceMaps

variable {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- Underlying vertex map `f_* : NonemptyFinset V → NonemptyFinset W` induced by `f : V → W`. -/
noncomputable def hyperspaceMapFun (f : V → W) : NonemptyFinset V → NonemptyFinset W :=
  NonemptyFinset.image f

theorem hyperspaceMapFun_def (f : V → W) :
    hyperspaceMapFun f = NonemptyFinset.image f := rfl

@[simp, grind =] theorem hyperspaceMapFun_apply (f : V → W) (A : NonemptyFinset V) :
    hyperspaceMapFun f A = A.image f := rfl

@[simp] theorem hyperspaceMapFun_id : hyperspaceMapFun (id : V → V) = id :=
  funext NonemptyFinset.image_id

/-- Composition law for `hyperspaceMapFun`. -/
theorem hyperspaceMapFun_comp (g : W → U) (f : V → W) :
    hyperspaceMapFun (g ∘ f) = hyperspaceMapFun g ∘ hyperspaceMapFun f :=
  funext fun A ↦ (NonemptyFinset.image_image g f A).symm

/-- A map `f : V → W` is digitally continuous from `G` to `H` if and only if `hyperspaceMapFun f`
is digitally continuous between the full digital hyperspaces `G.hyperspaceGraph` and
`H.hyperspaceGraph`. -/
theorem isDigitalContinuous_hyperspaceMapFun_iff {f : V → W} :
    G.hyperspaceGraph.IsDigitalContinuous H.hyperspaceGraph (hyperspaceMapFun f) ↔
      G.IsDigitalContinuous H f := by
  rw [isDigitalContinuous_iff_adjOrEq, isDigitalContinuous_iff_adjOrEq]
  constructor
  · intro hf x y hxy
    have hadj : G.hyperspaceGraph.Adj ({x} : NonemptyFinset V) {y} :=
      hyperspaceGraph_singleton_adj_iff.mpr hxy
    have himg := hf hadj
    simp only [hyperspaceMapFun_apply, NonemptyFinset.image_singleton] at himg
    exact hyperspaceGraph_singleton_adjOrEq_iff.mp himg
  · intro hf A B hAB
    have hf' : ∀ ⦃x y : V⦄, G.AdjOrEq x y → H.AdjOrEq (f x) (f y) :=
      isDigitalContinuous_iff_adjOrEq_of_adjOrEq.mp (isDigitalContinuous_iff_adjOrEq.mpr hf)
    obtain ⟨_, hAB₁, hAB₂⟩ := hyperspaceGraph_adj.mp hAB
    rw [hyperspaceGraph_adjOrEq_iff]
    refine ⟨?_, ?_⟩
    · intro y hy; rw [hyperspaceMapFun_apply, NonemptyFinset.mem_image] at hy
      obtain ⟨a, ha, rfl⟩ := hy; obtain ⟨b, hb, hab⟩ := hAB₁ a ha
      exact ⟨f b, by rw [hyperspaceMapFun_apply]; exact NonemptyFinset.mem_image.mpr ⟨b, hb, rfl⟩,
        hf' hab⟩
    · intro z hz; rw [hyperspaceMapFun_apply, NonemptyFinset.mem_image] at hz
      obtain ⟨b, hb, rfl⟩ := hz; obtain ⟨a, ha, hba⟩ := hAB₂ b hb
      exact ⟨f a, by rw [hyperspaceMapFun_apply]; exact NonemptyFinset.mem_image.mpr ⟨a, ha, rfl⟩,
        hf' hba⟩

/-- Any digitally continuous map `f : V → W` maps `G.connectedSubset` into
`H.connectedSubset`. -/
theorem IsDigitalContinuous.hyperspaceMapFun_mem_connectedSubset {f : V → W}
    (hf : G.IsDigitalContinuous H f) :
    Set.MapsTo (hyperspaceMapFun f) G.connectedSubset H.connectedSubset := by
  intro A hA
  rw [mem_connectedSubset_iff, hyperspaceMapFun_apply, NonemptyFinset.toSet_image]
  exact hf.connected_image hA

/-- Every `SimpleGraph.DigitalMap G H` sends connected subsets of `G` into connected subsets of
`H` under `hyperspaceMapFun`. -/
theorem DigitalMap.hyperspaceMapFun_mem_connectedSubset (f : DigitalMap G H) :
    Set.MapsTo (hyperspaceMapFun f) G.connectedSubset H.connectedSubset :=
  f.isDigitalContinuous.hyperspaceMapFun_mem_connectedSubset

/-- If `hyperspaceMapFun f` maps `G.connectedSubset` into `H.connectedSubset`, then the restricted
map `G.connectedSubset → H.connectedSubset` is digitally continuous from `G.connectedHyperspace` to
`H.connectedHyperspace` if and only if `f` is digitally continuous from `G` to `H`. -/
theorem isDigitalContinuous_connectedHyperspaceMapFun_iff {f : V → W}
    (hf : Set.MapsTo (hyperspaceMapFun f) G.connectedSubset H.connectedSubset) :
    G.connectedHyperspace.IsDigitalContinuous H.connectedHyperspace
        (hf.restrict (hyperspaceMapFun f) G.connectedSubset H.connectedSubset) ↔
      G.IsDigitalContinuous H f := by
  rw [isDigitalContinuous_iff_adjOrEq, isDigitalContinuous_iff_adjOrEq]
  constructor
  · intro hcont x y hxy
    have hadj : G.connectedHyperspace.Adj
        ⟨{x}, singleton_mem_connectedSubset G x⟩ ⟨{y}, singleton_mem_connectedSubset G y⟩ :=
      hyperspaceGraph_singleton_adj_iff.mpr hxy
    have himg := hcont hadj
    rw [connectedHyperspace_adjOrEq_iff] at himg
    have hfx : f x ∈ (hf.restrict (hyperspaceMapFun f) G.connectedSubset H.connectedSubset
        ⟨{x}, singleton_mem_connectedSubset G x⟩).val :=
      NonemptyFinset.mem_image.mpr ⟨x, NonemptyFinset.mem_singleton.mpr rfl, rfl⟩
    obtain ⟨z, hz, hxz⟩ := himg.1 (f x) hfx
    obtain ⟨a, ha, rfl⟩ := NonemptyFinset.mem_image.mp hz
    rw [NonemptyFinset.mem_singleton] at ha; subst ha; exact hxz
  · intro hfcont A B hAB
    have hfull : G.hyperspaceGraph.IsDigitalContinuous H.hyperspaceGraph (hyperspaceMapFun f) :=
      isDigitalContinuous_hyperspaceMapFun_iff.mpr (isDigitalContinuous_iff_adjOrEq.mpr hfcont)
    rw [connectedHyperspace_adjOrEq_iff]
    exact hyperspaceGraph_adjOrEq_iff.mp (hfull.adjOrEq (connectedHyperspace_adj.mp hAB))

/-- Bundled `DigitalMap` on full hyperspaces induced by `f : DigitalMap G H`. -/
noncomputable def DigitalMap.hyperspaceMap (f : DigitalMap G H) :
    DigitalMap G.hyperspaceGraph H.hyperspaceGraph where
  toFun := hyperspaceMapFun f
  map_adjOrEq' hadj :=
    (isDigitalContinuous_hyperspaceMapFun_iff.mpr f.isDigitalContinuous).adjOrEq hadj

@[simp] theorem DigitalMap.hyperspaceMap_apply (f : DigitalMap G H) (A : NonemptyFinset V) :
    f.hyperspaceMap A = A.image f := rfl

/-- Bundled `DigitalMap` on connected hyperspaces induced by `f : DigitalMap G H`. -/
noncomputable def DigitalMap.connectedHyperspaceMap (f : DigitalMap G H) :
    DigitalMap G.connectedHyperspace H.connectedHyperspace :=
  f.hyperspaceMap.restrict f.hyperspaceMapFun_mem_connectedSubset

@[simp] theorem DigitalMap.connectedHyperspaceMap_apply (f : DigitalMap G H)
    (A : G.connectedSubset) :
    f.connectedHyperspaceMap A =
        ⟨A.val.image f, f.hyperspaceMapFun_mem_connectedSubset A.property⟩ := rfl

@[simp] theorem hyperspaceMap_id (G : SimpleGraph V) :
    (DigitalMap.id G).hyperspaceMap = DigitalMap.id G.hyperspaceGraph := by ext A; simp

@[simp] theorem hyperspaceMap_comp (g : DigitalMap H K) (f : DigitalMap G H) :
    (g.comp f).hyperspaceMap = g.hyperspaceMap.comp f.hyperspaceMap := by ext A; simp

@[simp] theorem connectedHyperspaceMap_id (G : SimpleGraph V) :
    (DigitalMap.id G).connectedHyperspaceMap = DigitalMap.id G.connectedHyperspace := by
  ext A x; simp

@[simp] theorem connectedHyperspaceMap_comp (g : DigitalMap H K) (f : DigitalMap G H) :
    (g.comp f).connectedHyperspaceMap =
      g.connectedHyperspaceMap.comp f.connectedHyperspaceMap := by ext A x; simp

private lemma hyperspaceAdj_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf_inj : Function.Injective f)
    (hf_adj : ∀ a b : V, H.AdjOrEq (f a) (f b) ↔ G.AdjOrEq a b)
    {A B : NonemptyFinset V} :
    H.hyperspaceAdj (A.image f) (B.image f) ↔ G.hyperspaceAdj A B := by
  rw [hyperspaceAdj_iff, hyperspaceAdj_iff]
  have hne : A.image f ≠ B.image f ↔ A ≠ B := (NonemptyFinset.image_injective hf_inj).ne_iff
  constructor
  · rintro ⟨hAB, h1, h2⟩
    refine ⟨hne.mp hAB, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨y, hy, hay⟩ := h1 (f a) (NonemptyFinset.mem_image.mpr ⟨a, ha, rfl⟩)
      obtain ⟨b, hb, rfl⟩ := NonemptyFinset.mem_image.mp hy
      exact ⟨b, hb, (hf_adj a b).mp hay⟩
    · obtain ⟨x, hx, hbx⟩ := h2 (f b) (NonemptyFinset.mem_image.mpr ⟨b, hb, rfl⟩)
      obtain ⟨a, ha, rfl⟩ := NonemptyFinset.mem_image.mp hx
      exact ⟨a, ha, (hf_adj b a).mp hbx⟩
  · rintro ⟨hAB, h1, h2⟩
    refine ⟨hne.mpr hAB, fun y hy ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := NonemptyFinset.mem_image.mp hy
      obtain ⟨b, hb, hab⟩ := h1 a ha
      exact ⟨f b, NonemptyFinset.mem_image.mpr ⟨b, hb, rfl⟩, (hf_adj a b).mpr hab⟩
    · obtain ⟨b, hb, rfl⟩ := NonemptyFinset.mem_image.mp hz
      obtain ⟨a, ha, hba⟩ := h2 b hb
      exact ⟨f a, NonemptyFinset.mem_image.mpr ⟨a, ha, rfl⟩, (hf_adj b a).mpr hba⟩

/-- Graph isomorphism on full digital hyperspaces induced by a graph isomorphism `e : G ≃g H`. -/
noncomputable def Iso.hyperspace (e : G ≃g H) : G.hyperspaceGraph ≃g H.hyperspaceGraph where
  toFun := hyperspaceMapFun e
  invFun := hyperspaceMapFun e.symm
  left_inv A := by ext x; simp
  right_inv B := by ext y; simp
  map_rel_iff' {A B} := by
    simp only [Equiv.coe_fn_mk, hyperspaceMapFun_apply, hyperspaceGraph_adj]
    exact hyperspaceAdj_image_iff e.injective
      (fun a b ↦ by simp only [adjOrEq_iff, e.map_rel_iff, e.injective.eq_iff])

@[simp] theorem Iso.hyperspace_apply (e : G ≃g H) (A : NonemptyFinset V) :
    e.hyperspace A = A.image e := rfl

@[simp] theorem Iso.hyperspace_symm_apply (e : G ≃g H) (B : NonemptyFinset W) :
    e.hyperspace.symm B = B.image e.symm := rfl

/-- Graph isomorphism on connected digital hyperspaces induced by a graph isomorphism
`e : G ≃g H`. -/
noncomputable def Iso.connectedHyperspace (e : G ≃g H) :
    G.connectedHyperspace ≃g H.connectedHyperspace where
  toFun A := ⟨A.val.image e, e.toDigitalMap.hyperspaceMapFun_mem_connectedSubset A.property⟩
  invFun B := ⟨B.val.image e.symm, e.symm.toDigitalMap.hyperspaceMapFun_mem_connectedSubset
      B.property⟩
  left_inv A := Subtype.ext (by ext x; simp)
  right_inv B := Subtype.ext (by ext y; simp)
  map_rel_iff' {A B} := e.hyperspace.map_rel_iff (a := A.val) (b := B.val)

@[simp] theorem Iso.connectedHyperspace_apply (e : G ≃g H) (A : G.connectedSubset) :
    e.connectedHyperspace A =
      ⟨A.val.image e, e.toDigitalMap.hyperspaceMapFun_mem_connectedSubset A.property⟩ := rfl

@[simp] theorem Iso.connectedHyperspace_symm_apply (e : G ≃g H) (B : H.connectedSubset) :
    e.connectedHyperspace.symm B =
      ⟨B.val.image e.symm, e.symm.toDigitalMap.hyperspaceMapFun_mem_connectedSubset B.property⟩ :=
          rfl

/-- A map `f : V → W` is a digital isomorphism from `G` to `H` if and only if `hyperspaceMapFun f`
is a digital isomorphism from `G.hyperspaceGraph` to `H.hyperspaceGraph`. -/
theorem isDigitalIso_hyperspaceMapFun_iff {f : V → W} :
    G.hyperspaceGraph.IsDigitalIso H.hyperspaceGraph (hyperspaceMapFun f) ↔
      G.IsDigitalIso H f := by
  constructor
  · intro hf
    obtain ⟨hbij, hcont, hinv⟩ := isDigitalIso_iff.mp hf
    refine isDigitalIso_iff.mpr
      ⟨NonemptyFinset.image_bijective_iff.mp hbij,
        isDigitalContinuous_hyperspaceMapFun_iff.mp hcont, fun g hgL hgR ↦ ?_⟩
    have hgL' : Function.LeftInverse (hyperspaceMapFun g) (hyperspaceMapFun f) := fun A ↦ by
      simp only [hyperspaceMapFun_apply, NonemptyFinset.image_image]
      rw [hgL.comp_eq_id, NonemptyFinset.image_id]
    have hgR' : Function.RightInverse (hyperspaceMapFun g) (hyperspaceMapFun f) := fun B ↦ by
      simp only [hyperspaceMapFun_apply, NonemptyFinset.image_image]
      rw [hgR.comp_eq_id, NonemptyFinset.image_id]
    exact isDigitalContinuous_hyperspaceMapFun_iff.mp (hinv (hyperspaceMapFun g) hgL' hgR')
  · intro hf; obtain ⟨e, rfl⟩ := isDigitalIso_iff_exists_iso.mp hf; exact e.hyperspace.isDigitalIso

/-- If `hyperspaceMapFun f` maps `G.connectedSubset` into `H.connectedSubset`, then the restricted
map is a digital isomorphism from `G.connectedHyperspace` to `H.connectedHyperspace` if and only if
`f` is a digital isomorphism from `G` to `H`. -/
theorem isDigitalIso_connectedHyperspaceMapFun_iff {f : V → W}
    (hf : Set.MapsTo (hyperspaceMapFun f) G.connectedSubset H.connectedSubset) :
    G.connectedHyperspace.IsDigitalIso H.connectedHyperspace
        (hf.restrict (hyperspaceMapFun f) G.connectedSubset H.connectedSubset) ↔
      G.IsDigitalIso H f := by
  constructor
  · intro hiso
    obtain ⟨hbij, hcont, hinv⟩ := isDigitalIso_iff.mp hiso
    refine isDigitalIso_iff.mpr
      ⟨⟨?_, ?_⟩, (isDigitalContinuous_connectedHyperspaceMapFun_iff hf).mp hcont, ?_⟩
    · intro x y hxy
      have hEq : hf.restrict (hyperspaceMapFun f) G.connectedSubset H.connectedSubset
          ⟨{x}, singleton_mem_connectedSubset G x⟩ =
          hf.restrict (hyperspaceMapFun f) G.connectedSubset H.connectedSubset
          ⟨{y}, singleton_mem_connectedSubset G y⟩ := Subtype.ext (by simp [hxy])
      exact NonemptyFinset.singleton_inj.mp (congrArg Subtype.val (hbij.1 hEq))
    · intro w
      obtain ⟨A, hA⟩ := hbij.2 ⟨{w}, singleton_mem_connectedSubset H w⟩
      obtain ⟨v, hv⟩ := A.val.exists_mem
      have hfw : f v ∈ ({w} : NonemptyFinset W) := by
        have hval := congrArg Subtype.val hA
        dsimp only [Set.MapsTo.restrict] at hval; rw [← hval]
        exact NonemptyFinset.mem_image.mpr ⟨v, hv, rfl⟩
      exact ⟨v, NonemptyFinset.mem_singleton.mp hfw⟩
    · intro g hgL hgR
      have hg_mem : Set.MapsTo (hyperspaceMapFun g) H.connectedSubset G.connectedSubset := by
        intro B hB; obtain ⟨A, hA⟩ := hbij.2 ⟨B, hB⟩
        have hval : hyperspaceMapFun f A.val = B := congrArg Subtype.val hA
        have hcomp : hyperspaceMapFun g B = A.val := by
          rw [← hval, hyperspaceMapFun_apply, hyperspaceMapFun_apply, NonemptyFinset.image_image,
            hgL.comp_eq_id, NonemptyFinset.image_id]
        exact hcomp ▸ A.property
      have hL' : Function.LeftInverse
          (hg_mem.restrict (hyperspaceMapFun g) H.connectedSubset G.connectedSubset)
          (hf.restrict (hyperspaceMapFun f) G.connectedSubset H.connectedSubset) := by
        intro A; apply Subtype.ext; ext x
        simp only [Set.MapsTo.restrict, Subtype.map, hyperspaceMapFun_apply,
          NonemptyFinset.mem_image]
        exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa [hgL a] using ha,
          fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hgL x⟩⟩
      have hR' : Function.RightInverse
          (hg_mem.restrict (hyperspaceMapFun g) H.connectedSubset G.connectedSubset)
          (hf.restrict (hyperspaceMapFun f) G.connectedSubset H.connectedSubset) := by
        intro B; apply Subtype.ext; ext y
        simp only [Set.MapsTo.restrict, Subtype.map, hyperspaceMapFun_apply,
          NonemptyFinset.mem_image]
        exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa [hgR b] using hb,
          fun hy ↦ ⟨g y, ⟨y, hy, rfl⟩, hgR y⟩⟩
      exact (isDigitalContinuous_connectedHyperspaceMapFun_iff hg_mem).mp (hinv _ hL' hR')
  · intro hf_iso; obtain ⟨e, rfl⟩ := isDigitalIso_iff_exists_iso.mp hf_iso
    exact e.connectedHyperspace.isDigitalIso

/-- Canonical graph isomorphism identifying `(G.induce Y).hyperspaceGraph` with the induced
subgraph of `G.hyperspaceGraph` on nonempty finite subsets contained in `Y`. -/
noncomputable def hyperspaceInduceIso (G : SimpleGraph V) (Y : Set V) :
    (G.induce Y).hyperspaceGraph ≃g
      G.hyperspaceGraph.induce { A : NonemptyFinset V | A.toSet ⊆ Y } where
  toFun A := ⟨A.image Subtype.val, fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ :=
        NonemptyFinset.mem_image.mp (NonemptyFinset.mem_toSet.mp hx); exact y.property⟩
  invFun B := B.val.subtype (· ∈ Y) (fun _ hx ↦ B.property hx)
  left_inv A := by ext y; rw [NonemptyFinset.mem_subtype]; simp [NonemptyFinset.mem_image]
  right_inv B := by
    apply Subtype.ext; ext x
    simp only [NonemptyFinset.mem_image, NonemptyFinset.mem_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, B.property hx⟩, hx, rfl⟩⟩
  map_rel_iff' {A B} := by
    simp only [Equiv.coe_fn_mk, induce_adj, hyperspaceGraph_adj]
    exact hyperspaceAdj_image_iff Subtype.val_injective
      (fun a b ↦ by simp only [adjOrEq_iff, induce_adj, Subtype.ext_iff])

@[simp] theorem hyperspaceInduceIso_apply (G : SimpleGraph V) (Y : Set V)
    (A : NonemptyFinset Y) : (G.hyperspaceInduceIso Y A).val = A.image Subtype.val := rfl

@[simp] theorem hyperspaceInduceIso_symm_apply (G : SimpleGraph V) (Y : Set V)
    (B : { A : NonemptyFinset V | A.toSet ⊆ Y }) :
    (G.hyperspaceInduceIso Y).symm B = B.val.subtype (· ∈ Y) (fun _ hx ↦ B.property hx) := rfl

/-- An induced-subgraph subset `A : NonemptyFinset Y` is connected in `G.induce Y` if and only
if its embedded image `A.image Subtype.val` is connected in `G`. -/
theorem image_subtypeVal_mem_connectedSubset_iff {Y : Set V} {A : NonemptyFinset Y} :
    A.image Subtype.val ∈ G.connectedSubset ↔ A ∈ (G.induce Y).connectedSubset := by
  let e : (G.induce Y).induce A.toSet ≃g G.induce (A.image Subtype.val).toSet :=
    { toFun := fun u ↦ ⟨u.val.val, NonemptyFinset.mem_toSet.mpr (NonemptyFinset.mem_image.mpr
        ⟨u.val, NonemptyFinset.mem_toSet.mp u.property, rfl⟩)⟩
      invFun := fun v ↦
        ⟨⟨v.val, by
            obtain ⟨y, _, hy⟩ :=
                NonemptyFinset.mem_image.mp (NonemptyFinset.mem_toSet.mp v.property)
            exact hy ▸ y.property⟩,
          by
            obtain ⟨⟨y, hyY⟩, hy, hyx⟩ :=
              NonemptyFinset.mem_image.mp (NonemptyFinset.mem_toSet.mp v.property)
            dsimp only at hyx; subst hyx; exact NonemptyFinset.mem_toSet.mpr hy⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  simpa only [mem_connectedSubset_iff] using e.connected_iff.symm

/-- Canonical graph isomorphism identifying `(G.induce Y).connectedHyperspace` with the induced
subgraph of `G.connectedHyperspace` on connected subsets contained in `Y`. -/
noncomputable def connectedHyperspaceInduceIso (G : SimpleGraph V) (Y : Set V) :
    (G.induce Y).connectedHyperspace ≃g
      G.connectedHyperspace.induce { A : G.connectedSubset | A.val.toSet ⊆ Y } where
  toFun A :=
    ⟨⟨A.val.image Subtype.val, image_subtypeVal_mem_connectedSubset_iff.mpr A.property⟩,
      fun _ hx ↦ by
        obtain ⟨y, _, rfl⟩ := NonemptyFinset.mem_image.mp (NonemptyFinset.mem_toSet.mp hx)
        exact y.property⟩
  invFun B :=
    ⟨B.val.val.subtype (· ∈ Y) (fun _ hx ↦ B.property hx), by
      rw [← image_subtypeVal_mem_connectedSubset_iff]
      have heq : (B.val.val.subtype (· ∈ Y) (fun _ hx ↦ B.property hx)).image Subtype.val =
          B.val.val := by
        ext x; simp only [NonemptyFinset.mem_image, NonemptyFinset.mem_subtype]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, B.property hx⟩, hx, rfl⟩⟩
      rw [heq]; exact B.val.property⟩
  left_inv A := Subtype.ext (by
    ext y; rw [NonemptyFinset.mem_subtype]; simp [NonemptyFinset.mem_image])
  right_inv B := Subtype.ext (Subtype.ext (by
    ext x; simp only [NonemptyFinset.mem_image, NonemptyFinset.mem_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, B.property hx⟩, hx, rfl⟩⟩))
  map_rel_iff' {A B} := (G.hyperspaceInduceIso Y).map_rel_iff (a := A.val) (b := B.val)

@[simp] theorem connectedHyperspaceInduceIso_apply_val (G : SimpleGraph V) (Y : Set V)
    (A : (G.induce Y).connectedSubset) :
    (G.connectedHyperspaceInduceIso Y A).val.val = A.val.image Subtype.val := rfl

@[simp] theorem connectedHyperspaceInduceIso_symm_apply_val (G : SimpleGraph V) (Y : Set V)
    (B : { A : G.connectedSubset | A.val.toSet ⊆ Y }) :
    ((G.connectedHyperspaceInduceIso Y).symm B).val =
      B.val.val.subtype (· ∈ Y) (fun _ hx ↦ B.property hx) := rfl

/-- Induced `DigitalMap` from `G.hyperspaceGraph` onto the induced subgraph on subsets contained in
`Y`. -/
noncomputable def DigitalMap.hyperspaceRetraction {Y : Set V}
    (r : DigitalMap G (G.induce Y)) :
    DigitalMap G.hyperspaceGraph
      (G.hyperspaceGraph.induce { A : NonemptyFinset V | A.toSet ⊆ Y }) :=
  (G.hyperspaceInduceIso Y).toDigitalMap.comp r.hyperspaceMap

@[simp] theorem DigitalMap.hyperspaceRetraction_apply {Y : Set V}
    (r : DigitalMap G (G.induce Y)) (A : NonemptyFinset V) :
    (r.hyperspaceRetraction A).val = (A.image r).image Subtype.val := rfl

/-- Induced `DigitalMap` from `G.connectedHyperspace` onto the induced subgraph on connected
subsets contained in `Y`. -/
noncomputable def DigitalMap.connectedHyperspaceRetraction {Y : Set V}
    (r : DigitalMap G (G.induce Y)) :
    DigitalMap G.connectedHyperspace
      (G.connectedHyperspace.induce { A : G.connectedSubset | A.val.toSet ⊆ Y }) :=
  (G.connectedHyperspaceInduceIso Y).toDigitalMap.comp r.connectedHyperspaceMap

@[simp] theorem DigitalMap.connectedHyperspaceRetraction_apply {Y : Set V}
    (r : DigitalMap G (G.induce Y)) (A : G.connectedSubset) :
    (r.connectedHyperspaceRetraction A).val.val = (A.val.image r).image Subtype.val := rfl

/-- The direct induced map
`r.hyperspaceMap : DigitalMap G.hyperspaceGraph (G.induce Y).hyperspaceGraph` acts as the identity
on subsets embedded from `Y`. -/
theorem IsDigitalRetraction.hyperspaceMap_fix {Y : Set V} {r : DigitalMap G (G.induce Y)}
    (hr : G.IsDigitalRetraction Y r) (A : NonemptyFinset Y) :
    r.hyperspaceMap (A.image Subtype.val) = A := by
  ext y; simp only [DigitalMap.hyperspaceMap_apply, NonemptyFinset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [hr z] using hz
  · intro hy; exact ⟨y.val, ⟨y, hy, rfl⟩, hr y⟩

/-- The direct induced map `r.connectedHyperspaceMap` acts as the identity on connected subsets
embedded from `Y`. -/
theorem IsDigitalRetraction.connectedHyperspaceMap_fix {Y : Set V}
    {r : DigitalMap G (G.induce Y)} (hr : G.IsDigitalRetraction Y r)
    (A : (G.induce Y).connectedSubset) :
    r.connectedHyperspaceMap (G.connectedHyperspaceInduceIso Y A).val = A :=
  Subtype.ext (hr.hyperspaceMap_fix A.val)

/-- A digital retraction `r` of `G` onto `Y` induces a digital retraction
`r.hyperspaceRetraction` of `G.hyperspaceGraph` onto `{A : NonemptyFinset V | A.toSet ⊆ Y}`. -/
theorem IsDigitalRetraction.hyperspace {Y : Set V} {r : DigitalMap G (G.induce Y)}
    (hr : G.IsDigitalRetraction Y r) :
    G.hyperspaceGraph.IsDigitalRetraction { A : NonemptyFinset V | A.toSet ⊆ Y }
      r.hyperspaceRetraction := by
  rw [isDigitalRetraction_iff]; intro A; apply Subtype.ext; ext x
  simp only [DigitalMap.hyperspaceRetraction_apply, NonemptyFinset.mem_image]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; rw [congrArg Subtype.val (hr ⟨a, A.property ha⟩)]; exact ha
  · intro hx; exact ⟨⟨x, A.property hx⟩, ⟨x, hx, hr ⟨x, A.property hx⟩⟩, rfl⟩

/-- If `Y` is a digital retract of `G`, then `{A : NonemptyFinset V | A.toSet ⊆ Y}` is a digital
retract of `G.hyperspaceGraph`. -/
theorem IsDigitalRetract.hyperspace {G : SimpleGraph V} {Y : Set V}
    (hY : G.IsDigitalRetract Y) :
    G.hyperspaceGraph.IsDigitalRetract { A : NonemptyFinset V | A.toSet ⊆ Y } := by
  obtain ⟨r, hr⟩ := isDigitalRetract_iff.mp hY; exact hr.hyperspace.isDigitalRetract

/-- A digital retraction `r` of `G` onto `Y` induces a digital retraction
`r.connectedHyperspaceRetraction` of `G.connectedHyperspace` onto
`{A : G.connectedSubset | A.1.toSet ⊆ Y}`. -/
theorem IsDigitalRetraction.connectedHyperspace {Y : Set V} {r : DigitalMap G (G.induce Y)}
    (hr : G.IsDigitalRetraction Y r) :
    G.connectedHyperspace.IsDigitalRetraction { A : G.connectedSubset | A.val.toSet ⊆ Y }
      r.connectedHyperspaceRetraction := by
  rw [isDigitalRetraction_iff]; intro A
  exact Subtype.ext (Subtype.ext (by
    simpa only [DigitalMap.connectedHyperspaceRetraction_apply,
      DigitalMap.hyperspaceRetraction_apply] using
      congrArg Subtype.val (hr.hyperspace ⟨A.val.val, A.property⟩)))

/-- If `Y` is a digital retract of `G`, then `{A : G.connectedSubset | A.1.toSet ⊆ Y}` is a
digital retract of `G.connectedHyperspace`. -/
theorem IsDigitalRetract.connectedHyperspace {G : SimpleGraph V} {Y : Set V}
    (hY : G.IsDigitalRetract Y) :
    G.connectedHyperspace.IsDigitalRetract { A : G.connectedSubset | A.val.toSet ⊆ Y } := by
  obtain ⟨r, hr⟩ := isDigitalRetract_iff.mp hY; exact hr.connectedHyperspace.isDigitalRetract

end HyperspaceMaps

/-! ### 4. Witnesses -/

section Witnesses

/-- Concrete cardinality witness: `Fin 3` has `2^3 - 1 = 7` nonempty finite subsets. -/
theorem nonemptyFinset_fin_three_card_witness :
    Fintype.card (NonemptyFinset (Fin 3)) = 7 := by
  rw [card_nonemptyFinset, Fintype.card_fin]; decide

/-- Concrete hyperspace witness on `pathGraph 3`: `{0}` is adjacent to `{0, 1}`, not adjacent
to `{2}`, `{0, 1}` belongs to `connectedSubset`, and `{0, 2}` does not. -/
theorem hyperspaceGraph_pathGraph_three_witness :
    (pathGraph 3).hyperspaceGraph.Adj ({0} : NonemptyFinset (Fin 3)) {0, 1} ∧
      ¬ (pathGraph 3).hyperspaceGraph.Adj ({0} : NonemptyFinset (Fin 3)) {2} ∧
      ({0, 1} : NonemptyFinset (Fin 3)) ∈ (pathGraph 3).connectedSubset ∧
      ({0, 2} : NonemptyFinset (Fin 3)) ∉ (pathGraph 3).connectedSubset := by
  have hadj01 : (pathGraph 3).hyperspaceGraph.Adj ({0} : NonemptyFinset (Fin 3)) {0, 1} := by
    rw [hyperspaceGraph_adj, hyperspaceAdj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have hmem : (1 : Fin 3) ∈ ({0} : NonemptyFinset (Fin 3)) := h ▸ by simp
      simp at hmem
    · intro a ha; rw [NonemptyFinset.mem_singleton] at ha; subst ha
      exact ⟨0, by simp, adjOrEq_refl _ 0⟩
    · intro b hb
      simp only [NonemptyFinset.mem_insert, NonemptyFinset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact ⟨0, by simp, adjOrEq_refl _ 0⟩
      · exact ⟨0, by simp, adjOrEq_iff.mpr (Or.inl (by decide))⟩
  have hnot02 : ¬ (pathGraph 3).hyperspaceGraph.Adj ({0} : NonemptyFinset (Fin 3)) {2} := by
    rw [hyperspaceGraph_singleton_adj_iff]; decide
  have hconn01 : ({0, 1} : NonemptyFinset (Fin 3)) ∈ (pathGraph 3).connectedSubset :=
    pair_mem_connectedSubset_of_adj (show (pathGraph 3).Adj 0 1 by decide)
  have hnot02_conn : ({0, 2} : NonemptyFinset (Fin 3)) ∉ (pathGraph 3).connectedSubset := by
    intro hconn
    let p0 : ({0, 2} : NonemptyFinset (Fin 3)).toSet := ⟨0, by simp⟩
    let p2 : ({0, 2} : NonemptyFinset (Fin 3)).toSet := ⟨2, by simp⟩
    obtain ⟨w⟩ := mem_connectedSubset_iff.mp hconn p0 p2
    have hne : p0 ≠ p2 := fun h ↦
      absurd (congrArg Subtype.val h : (0 : Fin 3) = 2) (by decide)
    obtain ⟨z, hadj, _⟩ := Walk.exists_eq_cons_of_ne hne w
    have hz := z.property
    simp only [NonemptyFinset.mem_toSet, NonemptyFinset.mem_insert,
      NonemptyFinset.mem_singleton] at hz
    rcases hz with hz | hz
    · simp [p0, hz] at hadj
    · have hadj02 : (pathGraph 3).Adj 0 2 := by simpa [p0, hz] using hadj
      exact absurd hadj02 (by decide)
  exact ⟨hadj01, hnot02, hconn01, hnot02_conn⟩

end Witnesses

end SimpleGraph
