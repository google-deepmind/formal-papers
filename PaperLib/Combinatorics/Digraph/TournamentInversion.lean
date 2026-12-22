module

public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

/-!
# Disjoint Joins, Subset Inversions, and the Inversion Number of Tournaments

This module develops the theory of disjoint joins (dijoins), subset inversions, $\mathbb{F}_2$
vector encodings, and the inversion number of digraphs and tournaments on arbitrary and finite
vertex types, building on `PaperLib.Combinatorics.Digraph.Tournament`:

1. **Disjoint join (dijoin)**:
   `Digraph.dijoin D₁ D₂` on `V ⊕ W`, placing all arcs from `V` to `W` and none from `W` to `V`;
   complete adjacency API (`dijoin_adj_inl_inl`, `dijoin_adj_inr_inr`, `dijoin_adj_inl_inr`,
   `dijoin_adj_inr_inl`), tournament and transitivity equivalences (`dijoin_isTournament_iff`,
   `dijoin_isTrans_iff`), induced-summand isomorphisms (`dijoinInduceInlIso`,
   `dijoinInduceInrIso`), and converse reversal (`dijoinReverseIso`).
2. **Subset inversion, iterated inversion, and $\mathbb{F}_2$ vector encoding**:
   single-subset inversion `Digraph.invertSet D X` reversing all arcs with both endpoints in `X`,
   its involution and commutativity laws (`invertSet_invertSet`, `invertSet_comm`), tournament and
   induced-subdigraph compatibility, and isomorphism equivariance (`Iso.invertSet`); iterated
   inversion `Digraph.invertList D L:= L.foldl Digraph.invertSet D` with self-cancellation
   (`invertList_invertList_self`) and the 3-inversion reversal of a dijoin
   (`invertListDijoinThreeIso`); and binary vector encoding `Digraph.invertVec D v` via
   `dotProduct (v x) (v y) = 1` over `ZMod 2`, with bidirectional correspondence
   (`invertList_ofFn_eq_invertVec`, `invertVec_eq_invertList_ofFn`).
3. **Inversion number and finite tournament bounds**:
   the `k`-invertibility predicate `Digraph.IsInvertibleIn D k` (existence of `≤ k` subset
   inversions yielding a transitive digraph) and the inversion number
   `Digraph.invNum D:= sInf {k | D.IsInvertibleIn k}`, exact characterizations by length-`k`
   lists, $\mathbb{F}_2^k$ vector assignments, and linear-order vector realizations; the finite
   tournament upper bound `IsTournament.isInvertibleIn_card_sub_one` (`inv(T) ≤ |V| - 1`) and
   resulting `invNum` API (`invNum_le_iff`, `invNum_le_card_sub_one`, `invNum_lt_card`,
   `invNum_eq_zero_iff`, `invNum_induce_le`, `Iso.invNum_eq`); the trivial dijoin bounds
   `max D₁.invNum D₂.invNum ≤ (D₁.dijoin D₂).invNum ≤ D₁.invNum + D₂.invNum`; and `[Nontrivial]`
   witnesses showing `invNum = 0` for linear-order tournaments and `invNum = 1` for
   `Digraph.cycTournamentFinThree`.

### Boundary regimes
For empty or one-vertex types `V`, every tournament is already transitive and `invNum D = 0`,
matching `Fintype.card V - 1 = 0` in `ℕ`. On non-tournament or infinite digraphs where
`{k | D.IsInvertibleIn k}` may be empty, `sInf ∅ = 0` in `ℕ`, so all `invNum` characterizations
(`invNum_le_iff`, `invNum_eq_zero_iff`, `invNum_induce_le`, `Iso.invNum_eq`, and the dijoin
inequalities) are stated with explicit finite-tournament hypotheses ensuring nonemptiness of
`{k | D.IsInvertibleIn k}`.

## Main declarations

- `Digraph.dijoin`, `Digraph.dijoin_isTournament_iff`, `Digraph.dijoin_isTrans_iff`,
  `Digraph.dijoinInduceInlIso`, `Digraph.dijoinInduceInrIso`, `Digraph.dijoinReverseIso`
- `Digraph.invertSet`, `Digraph.invertSet_invertSet`, `Digraph.invertSet_comm`,
  `Digraph.invertSet_isTournament_iff`, `Digraph.Iso.invertSet`
- `Digraph.invertList`, `Digraph.invertList_invertList_self`,
  `Digraph.invertListDijoinThreeIso`
- `Digraph.invertVec`, `Digraph.invertList_ofFn_eq_invertVec`,
  `Digraph.invertVec_eq_invertList_ofFn`
- `Digraph.IsInvertibleIn`, `Digraph.invNum`,
  `Digraph.isInvertibleIn_iff_exists_invertVec`,
  `Digraph.IsTournament.isInvertibleIn_iff_exists_linearOrder_invertVec`
- `Digraph.IsTournament.isInvertibleIn_card_sub_one`,
  `Digraph.IsTournament.invNum_le_iff`, `Digraph.IsTournament.invNum_le_card_sub_one`,
  `Digraph.IsTournament.invNum_lt_card`, `Digraph.IsTournament.invNum_eq_zero_iff`,
  `Digraph.IsTournament.max_invNum_le_invNum_dijoin`,
  `Digraph.IsTournament.invNum_dijoin_le_add`
- `Digraph.invNum_ofLinearOrder`, `Digraph.invNum_cycTournamentFinThree`,
  `Digraph.exists_fin_three_invNum_zero_and_one`

## References

* Kada Williams, *Inverting Dependently Random Tournaments*, arXiv:2610.30185 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Digraph

/-! ### 1. Disjoint Join (Dijoin) of Digraphs -/

section Dijoin
variable {V W : Type*}

/-- The disjoint join (dijoin) `D₁.dijoin D₂` of digraphs `D₁` on `V` and `D₂` on `W`, defined on
`V ⊕ W` by keeping internal arcs of `D₁` and `D₂`, adding every arc `(Sum.inl u, Sum.inr w)`, and
having no arc `(Sum.inr w, Sum.inl u)`. -/
def dijoin (D₁ : Digraph V) (D₂ : Digraph W) : Digraph (V ⊕ W) where
  Adj
    | .inl u₁, .inl u₂ => D₁.Adj u₁ u₂
    | .inr v₁, .inr v₂ => D₂.Adj v₁ v₂
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False

/-- Definitional unfolding of `Digraph.dijoin`. -/
lemma dijoin_def (D₁ : Digraph V) (D₂ : Digraph W) :
    D₁.dijoin D₂ =
      ⟨fun x y ↦
        match x, y with
        | .inl u₁, .inl u₂ => D₁.Adj u₁ u₂
        | .inr v₁, .inr v₂ => D₂.Adj v₁ v₂
        | .inl _, .inr _ => True
        | .inr _, .inl _ => False⟩ := rfl

@[simp, grind =] theorem dijoin_adj_inl_inl (D₁ : Digraph V) (D₂ : Digraph W) (u₁ u₂ : V) :
    (D₁.dijoin D₂).Adj (.inl u₁) (.inl u₂) ↔ D₁.Adj u₁ u₂ := .rfl

@[simp, grind =] theorem dijoin_adj_inr_inr (D₁ : Digraph V) (D₂ : Digraph W) (v₁ v₂ : W) :
    (D₁.dijoin D₂).Adj (.inr v₁) (.inr v₂) ↔ D₂.Adj v₁ v₂ := .rfl

@[simp, grind =] theorem dijoin_adj_inl_inr (D₁ : Digraph V) (D₂ : Digraph W) (u : V) (v : W) :
    (D₁.dijoin D₂).Adj (.inl u) (.inr v) ↔ True := .rfl

@[simp, grind =] theorem dijoin_adj_inr_inl (D₁ : Digraph V) (D₂ : Digraph W) (v : W) (u : V) :
    (D₁.dijoin D₂).Adj (.inr v) (.inl u) ↔ False := .rfl

/-- The disjoint join `D₁.dijoin D₂` is a tournament if and only if both `D₁` and `D₂` are
tournaments. -/
theorem dijoin_isTournament_iff {D₁ : Digraph V} {D₂ : Digraph W} :
    (D₁.dijoin D₂).IsTournament ↔ D₁.IsTournament ∧ D₂.IsTournament := by
  simp only [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  constructor
  · rintro ⟨hloop, hdich⟩
    refine ⟨⟨fun u ↦ hloop (.inl u), fun u₁ u₂ hne ↦ ?_⟩,
      ⟨fun v ↦ hloop (.inr v), fun v₁ v₂ hne ↦ ?_⟩⟩
    · exact hdich (Sum.inl_injective.ne hne)
    · exact hdich (Sum.inr_injective.ne hne)
  · rintro ⟨⟨hloop₁, hdich₁⟩, ⟨hloop₂, hdich₂⟩⟩
    refine ⟨?_, ?_⟩
    · rintro (u | v)
      exacts [hloop₁ u, hloop₂ v]
    · rintro (u₁ | v₁) (u₂ | v₂) hne
      · exact hdich₁ fun h ↦ hne (congrArg Sum.inl h)
      · simp
      · simp
      · exact hdich₂ fun h ↦ hne (congrArg Sum.inr h)

/-- The disjoint join of two tournaments is a tournament. -/
theorem IsTournament.dijoin {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsTournament) (h₂ : D₂.IsTournament) : (D₁.dijoin D₂).IsTournament :=
  dijoin_isTournament_iff.mpr ⟨h₁, h₂⟩

/-- The disjoint join `D₁.dijoin D₂` has transitive adjacency if and only if both `D₁` and `D₂`
have transitive adjacency. -/
theorem dijoin_isTrans_iff {D₁ : Digraph V} {D₂ : Digraph W} :
    IsTrans (V ⊕ W) (D₁.dijoin D₂).Adj ↔ IsTrans V D₁.Adj ∧ IsTrans W D₂.Adj := by
  constructor
  · intro h
    exact ⟨⟨fun u₁ u₂ u₃ h₁₂ h₂₃ ↦ h.trans (.inl u₁) (.inl u₂) (.inl u₃) h₁₂ h₂₃⟩,
      ⟨fun v₁ v₂ v₃ h₁₂ h₂₃ ↦ h.trans (.inr v₁) (.inr v₂) (.inr v₃) h₁₂ h₂₃⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x y z hxy hyz ↦ ?_⟩
    rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂ <;> rcases z with u₃ | v₃
    · exact h₁.trans u₁ u₂ u₃ hxy hyz
    · trivial
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact h₂.trans v₁ v₂ v₃ hxy hyz

/-- The induced subdigraph of `D₁.dijoin D₂` on the left summand `Set.range Sum.inl` is
canonically isomorphic to `D₁`. -/
def dijoinInduceInlIso (D₁ : Digraph V) (D₂ : Digraph W) :
    ((D₁.dijoin D₂).induce (Set.range Sum.inl)).Iso D₁ where
  toFun
    | ⟨.inl u, _⟩ => u
    | ⟨.inr _, h⟩ => False.elim (by rcases h with ⟨_, hu⟩; cases hu)
  invFun u := ⟨.inl u, u, rfl⟩
  left_inv x := by
    rcases x with ⟨_, u, rfl⟩
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_, ⟨u₁, rfl⟩⟩ ⟨_, ⟨u₂, rfl⟩⟩
    rw [induce_adj]
    rfl

@[simp] theorem dijoinInduceInlIso_apply_inl (D₁ : Digraph V) (D₂ : Digraph W) (u : V)
    (hu : Sum.inl u ∈ Set.range (Sum.inl : V → V ⊕ W)) :
    dijoinInduceInlIso D₁ D₂ ⟨.inl u, hu⟩ = u := rfl

@[simp] theorem dijoinInduceInlIso_symm_apply (D₁ : Digraph V) (D₂ : Digraph W) (u : V) :
    (dijoinInduceInlIso D₁ D₂).symm u = ⟨.inl u, u, rfl⟩ := rfl

/-- The induced subdigraph of `D₁.dijoin D₂` on the right summand `Set.range Sum.inr` is
canonically isomorphic to `D₂`. -/
def dijoinInduceInrIso (D₁ : Digraph V) (D₂ : Digraph W) :
    ((D₁.dijoin D₂).induce (Set.range Sum.inr)).Iso D₂ where
  toFun
    | ⟨.inl _, h⟩ => False.elim (by rcases h with ⟨_, hv⟩; cases hv)
    | ⟨.inr v, _⟩ => v
  invFun v := ⟨.inr v, v, rfl⟩
  left_inv x := by
    rcases x with ⟨_, v, rfl⟩
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_, ⟨v₁, rfl⟩⟩ ⟨_, ⟨v₂, rfl⟩⟩
    rw [induce_adj]
    rfl

@[simp] theorem dijoinInduceInrIso_apply_inr (D₁ : Digraph V) (D₂ : Digraph W) (v : W)
    (hv : Sum.inr v ∈ Set.range (Sum.inr : W → V ⊕ W)) :
    dijoinInduceInrIso D₁ D₂ ⟨.inr v, hv⟩ = v := rfl

@[simp] theorem dijoinInduceInrIso_symm_apply (D₁ : Digraph V) (D₂ : Digraph W) (v : W) :
    (dijoinInduceInrIso D₁ D₂).symm v = ⟨.inr v, v, rfl⟩ := rfl

/-- Reversing all arcs of `D₁.dijoin D₂` yields a digraph isomorphic to
`D₂.reverse.dijoin D₁.reverse` via `Equiv.sumComm V W`. -/
def dijoinReverseIso (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.dijoin D₂).reverse.Iso (D₂.reverse.dijoin D₁.reverse) where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    rintro (u₁ | v₁) (u₂ | v₂) <;> simp

@[simp] theorem dijoinReverseIso_apply (D₁ : Digraph V) (D₂ : Digraph W) (x : V ⊕ W) :
    dijoinReverseIso D₁ D₂ x = Equiv.sumComm V W x := rfl

@[simp] theorem dijoinReverseIso_symm_apply (D₁ : Digraph V) (D₂ : Digraph W) (x : W ⊕ V) :
    (dijoinReverseIso D₁ D₂).symm x = Equiv.sumComm W V x := rfl

end Dijoin

/-! ### 2. Subset Inversion, Iterated Inversion, and `ZMod 2` Vector Encoding -/

section SubsetInversion
variable {V W : Type*}

/-- The `X`-inversion `D.invertSet X` of a digraph `D` on `V`, reversing every arc whose two
endpoints both belong to `X` and leaving all other arcs unchanged. -/
def invertSet (D : Digraph V) (X : Set V) : Digraph V where
  Adj u v := (u ∈ X ∧ v ∈ X ∧ D.Adj v u) ∨ (¬ (u ∈ X ∧ v ∈ X) ∧ D.Adj u v)

/-- Definitional unfolding of `Digraph.invertSet`. -/
lemma invertSet_def (D : Digraph V) (X : Set V) :
    D.invertSet X =
      ⟨fun u v ↦ (u ∈ X ∧ v ∈ X ∧ D.Adj v u) ∨ (¬ (u ∈ X ∧ v ∈ X) ∧ D.Adj u v)⟩ := rfl

@[simp, grind =] theorem invertSet_adj (D : Digraph V) (X : Set V) (u v : V) :
    (D.invertSet X).Adj u v ↔
      (u ∈ X ∧ v ∈ X ∧ D.Adj v u) ∨ (¬ (u ∈ X ∧ v ∈ X) ∧ D.Adj u v) := .rfl

/-- Inside `X`, adjacency in `D.invertSet X` reverses adjacency in `D`. -/
theorem invertSet_adj_of_mem {D : Digraph V} {X : Set V} {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    (D.invertSet X).Adj u v ↔ D.Adj v u := by
  simp [hu, hv]

/-- When at least one endpoint lies outside `X`, adjacency in `D.invertSet X` agrees with `D`. -/
theorem invertSet_adj_of_not_mem {D : Digraph V} {X : Set V} {u v : V}
    (h : ¬ (u ∈ X ∧ v ∈ X)) : (D.invertSet X).Adj u v ↔ D.Adj u v := by
  rw [invertSet_adj]
  refine ⟨fun hor ↦ hor.elim (fun ⟨hu, hv, _⟩ ↦ (h ⟨hu, hv⟩).elim) (fun h' ↦ h'.2),
    fun huv ↦ .inr ⟨h, huv⟩⟩

@[simp] theorem invertSet_empty (D : Digraph V) : D.invertSet ∅ = D := by
  ext u v; simp

@[simp] theorem invertSet_univ (D : Digraph V) : D.invertSet Set.univ = D.reverse := by
  ext u v; simp

/-- Inverting the same subset `X` twice recovers `D`. -/
@[simp, grind =] theorem invertSet_invertSet (D : Digraph V) (X : Set V) :
    (D.invertSet X).invertSet X = D := by
  ext u v
  by_cases h : u ∈ X ∧ v ∈ X
  · rw [invertSet_adj_of_mem h.1 h.2, invertSet_adj_of_mem h.2 h.1]
  · rw [invertSet_adj_of_not_mem h, invertSet_adj_of_not_mem h]

/-- Subset inversions on `X` and `Y` commute. -/
theorem invertSet_comm (D : Digraph V) (X Y : Set V) :
    (D.invertSet X).invertSet Y = (D.invertSet Y).invertSet X := by
  ext u v
  by_cases hX : u ∈ X ∧ v ∈ X <;> by_cases hY : u ∈ Y ∧ v ∈ Y
  · rw [invertSet_adj_of_mem hY.1 hY.2, invertSet_adj_of_mem hX.2 hX.1,
      invertSet_adj_of_mem hX.1 hX.2, invertSet_adj_of_mem hY.2 hY.1]
  · have hY' : ¬ (v ∈ Y ∧ u ∈ Y) := fun h ↦ hY ⟨h.2, h.1⟩
    rw [invertSet_adj_of_not_mem hY, invertSet_adj_of_mem hX.1 hX.2,
      invertSet_adj_of_mem hX.1 hX.2, invertSet_adj_of_not_mem hY']
  · have hX' : ¬ (v ∈ X ∧ u ∈ X) := fun h ↦ hX ⟨h.2, h.1⟩
    rw [invertSet_adj_of_mem hY.1 hY.2, invertSet_adj_of_not_mem hX',
      invertSet_adj_of_not_mem hX, invertSet_adj_of_mem hY.1 hY.2]
  · rw [invertSet_adj_of_not_mem hY, invertSet_adj_of_not_mem hX,
      invertSet_adj_of_not_mem hX, invertSet_adj_of_not_mem hY]

/-- Subset inversion preserves and reflects tournaments. -/
@[simp] theorem invertSet_isTournament_iff {D : Digraph V} (X : Set V) :
    (D.invertSet X).IsTournament ↔ D.IsTournament := by
  have forward : ∀ E : Digraph V, E.IsTournament → (E.invertSet X).IsTournament := by
    intro E hE
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨fun v ↦ ?_, fun u v hne ↦ ?_⟩
    · by_cases hv : v ∈ X
      · rw [invertSet_adj_of_mem hv hv]; exact hE.isLoopless.not_adj_self v
      · rw [invertSet_adj_of_not_mem fun h ↦ hv h.1]; exact hE.isLoopless.not_adj_self v
    · by_cases h : u ∈ X ∧ v ∈ X
      · rw [invertSet_adj_of_mem h.1 h.2, invertSet_adj_of_mem h.2 h.1]
        exact hE.adj_iff_not_adj hne.symm
      · have h' : ¬ (v ∈ X ∧ u ∈ X) := fun hvu ↦ h ⟨hvu.2, hvu.1⟩
        rw [invertSet_adj_of_not_mem h, invertSet_adj_of_not_mem h']
        exact hE.adj_iff_not_adj hne
  exact ⟨fun h ↦ by simpa using forward (D.invertSet X) h, forward D⟩

/-- Inverting a vertex subset of a tournament yields a tournament. -/
theorem IsTournament.invertSet {D : Digraph V} (h : D.IsTournament) (X : Set V) :
    (D.invertSet X).IsTournament :=
  (invertSet_isTournament_iff X).mpr h

/-- Subset inversion commutes with taking induced subdigraphs. -/
theorem invertSet_induce (D : Digraph V) (X S : Set V) :
    (D.invertSet X).induce S = (D.induce S).invertSet ((↑) ⁻¹' X) := by
  ext u v
  simp

/-- A digraph isomorphism `φ : D.Iso E` induces an isomorphism between `D.invertSet X` and
`E.invertSet (φ '' X)`. -/
def Iso.invertSet {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (X : Set V) :
    (D.invertSet X).Iso (E.invertSet (φ '' X)) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    have hmem : ∀ x : V, φ x ∈ φ '' X ↔ x ∈ X := fun x ↦
      ⟨fun ⟨y, hy, hxy⟩ ↦ φ.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    change (E.invertSet (φ '' X)).Adj (φ u) (φ v) ↔ (D.invertSet X).Adj u v
    simp only [invertSet_adj, hmem, φ.map_rel_iff]

@[simp] theorem Iso.invertSet_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (X : Set V)
    (v : V) : Iso.invertSet φ X v = φ v := rfl

@[simp] theorem Iso.invertSet_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (X : Set V)
    (w : W) : (Iso.invertSet φ X).symm w = φ.symm w := rfl

/-- Iterated subset inversion along a list `L : List (Set V)`, applying `Digraph.invertSet`
sequentially from left to right. -/
def invertList (D : Digraph V) (L : List (Set V)) : Digraph V :=
  L.foldl invertSet D

/-- Definitional unfolding of `Digraph.invertList`. -/
lemma invertList_def (D : Digraph V) (L : List (Set V)) :
    D.invertList L = L.foldl invertSet D := rfl

@[simp, grind =] theorem invertList_nil (D : Digraph V) : D.invertList [] = D := rfl

@[simp, grind =] theorem invertList_cons (D : Digraph V) (X : Set V) (L : List (Set V)) :
    D.invertList (X :: L) = (D.invertSet X).invertList L := rfl

@[simp, grind =] theorem invertList_append (D : Digraph V) (L₁ L₂ : List (Set V)) :
    D.invertList (L₁ ++ L₂) = (D.invertList L₁).invertList L₂ := by
  simp [invertList, List.foldl_append]

/-- Inverting a subset commutes with inverting a list of subsets. -/
theorem invertList_invertSet_comm (D : Digraph V) (X : Set V) (L : List (Set V)) :
    (D.invertSet X).invertList L = (D.invertList L).invertSet X := by
  induction L generalizing D with
  | nil => rfl
  | cons Y L ih =>
    simp only [invertList_cons, invertSet_comm D X Y, ih]

/-- Iterated subset inversion preserves and reflects tournaments. -/
@[simp] theorem invertList_isTournament_iff (D : Digraph V) (L : List (Set V)) :
    (D.invertList L).IsTournament ↔ D.IsTournament := by
  induction L generalizing D with
  | nil => rfl
  | cons X L ih => simp [ih]

/-- Iterated subset inversion of a tournament yields a tournament. -/
theorem IsTournament.invertList {D : Digraph V} (h : D.IsTournament) (L : List (Set V)) :
    (D.invertList L).IsTournament :=
  (invertList_isTournament_iff D L).mpr h

/-- Iterated subset inversion commutes with taking induced subdigraphs. -/
theorem invertList_induce (D : Digraph V) (L : List (Set V)) (S : Set V) :
    (D.invertList L).induce S = (D.induce S).invertList (L.map fun X ↦ (↑) ⁻¹' X) := by
  induction L generalizing D with
  | nil => rfl
  | cons X L ih =>
    simp only [invertList_cons, List.map_cons, ih, invertSet_induce]

/-- Applying the same list of subset inversions twice recovers `D`. -/
@[simp, grind =] theorem invertList_invertList_self (D : Digraph V) (L : List (Set V)) :
    (D.invertList L).invertList L = D := by
  induction L generalizing D with
  | nil => rfl
  | cons X L ih =>
    rw [invertList_cons, invertList_cons, ← invertList_invertSet_comm, invertSet_invertSet, ih]

/-- A digraph isomorphism `φ : D.Iso E` induces an isomorphism between `D.invertList L` and
`E.invertList (L.map (φ '' ·))`. -/
def Iso.invertList {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (L : List (Set V)) :
    (D.invertList L).Iso (E.invertList (L.map (φ '' ·))) :=
  match L with
  | [] => φ
  | X :: L' => Iso.invertList (Iso.invertSet φ X) L'

@[simp] theorem Iso.invertList_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (L : List (Set V)) (v : V) : Iso.invertList φ L v = φ v := by
  induction L generalizing D E with
  | nil => rfl
  | cons X L ih => exact ih (Iso.invertSet φ X)

@[simp] theorem Iso.invertList_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (L : List (Set V)) (w : W) : (Iso.invertList φ L).symm w = φ.symm w := by
  induction L generalizing D E with
  | nil => rfl
  | cons X L ih => exact ih (Iso.invertSet φ X)

/-- Inverting the left summand, the right summand, and the whole vertex set on `D₁.dijoin D₂`
yields a digraph isomorphic to `D₂.dijoin D₁` via `Equiv.sumComm V W`. -/
def invertListDijoinThreeIso (D₁ : Digraph V) (D₂ : Digraph W) :
    ((D₁.dijoin D₂).invertList [Set.range Sum.inl, Set.range Sum.inr, Set.univ]).Iso
      (D₂.dijoin D₁) where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    rintro (u₁ | v₁) (u₂ | v₂) <;> simp

@[simp] theorem invertListDijoinThreeIso_apply (D₁ : Digraph V) (D₂ : Digraph W) (x : V ⊕ W) :
    invertListDijoinThreeIso D₁ D₂ x = Equiv.sumComm V W x := rfl

@[simp] theorem invertListDijoinThreeIso_symm_apply (D₁ : Digraph V) (D₂ : Digraph W)
    (x : W ⊕ V) : (invertListDijoinThreeIso D₁ D₂).symm x = Equiv.sumComm W V x := rfl

/-- The $\mathbb{F}_2$-vector inversion `D.invertVec v` of a digraph `D` on `V` determined by a
vector assignment `v : V → Fin k → ZMod 2`, reversing `(x, y)` precisely when
`dotProduct (v x) (v y) = 1`. -/
def invertVec (D : Digraph V) {k : ℕ} (v : V → Fin k → ZMod 2) : Digraph V where
  Adj x y := if dotProduct (v x) (v y) = 1 then D.Adj y x else D.Adj x y

/-- Definitional unfolding of `Digraph.invertVec`. -/
lemma invertVec_def (D : Digraph V) {k : ℕ} (v : V → Fin k → ZMod 2) :
    D.invertVec v = ⟨fun x y ↦ if dotProduct (v x) (v y) = 1 then D.Adj y x else D.Adj x y⟩ := rfl

@[simp, grind =] theorem invertVec_adj (D : Digraph V) {k : ℕ} (v : V → Fin k → ZMod 2) (x y : V) :
    (D.invertVec v).Adj x y ↔ if dotProduct (v x) (v y) = 1 then D.Adj y x else D.Adj x y := .rfl

/-- When `dotProduct (v x) (v y) = 1`, adjacency in `D.invertVec v` reverses adjacency in `D`. -/
theorem invertVec_adj_of_eq {D : Digraph V} {k : ℕ} {v : V → Fin k → ZMod 2} {x y : V}
    (h : dotProduct (v x) (v y) = 1) : (D.invertVec v).Adj x y ↔ D.Adj y x := by
  simp [h]

/-- When `dotProduct (v x) (v y) ≠ 1`, adjacency in `D.invertVec v` agrees with `D`. -/
theorem invertVec_adj_of_ne {D : Digraph V} {k : ℕ} {v : V → Fin k → ZMod 2} {x y : V}
    (h : dotProduct (v x) (v y) ≠ 1) : (D.invertVec v).Adj x y ↔ D.Adj x y := by
  simp [h]

/-- Applying the same vector assignment `v` twice recovers `D`. -/
@[simp, grind =] theorem invertVec_invertVec_self (D : Digraph V) {k : ℕ}
    (v : V → Fin k → ZMod 2) : (D.invertVec v).invertVec v = D := by
  ext x y
  by_cases h : dotProduct (v x) (v y) = 1
  · have h' : dotProduct (v y) (v x) = 1 := by rwa [dotProduct_comm]
    simp [h, h']
  · simp [h]

/-- Vector inversion preserves and reflects tournaments. -/
@[simp] theorem invertVec_isTournament_iff (D : Digraph V) {k : ℕ} (v : V → Fin k → ZMod 2) :
    (D.invertVec v).IsTournament ↔ D.IsTournament := by
  have forward : ∀ E : Digraph V, E.IsTournament → (E.invertVec v).IsTournament := by
    intro E hE
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
    · by_cases hx : dotProduct (v x) (v x) = 1 <;> simp [hx, hE.isLoopless.not_adj_self x]
    · by_cases h : dotProduct (v x) (v y) = 1
      · have h' : dotProduct (v y) (v x) = 1 := by rwa [dotProduct_comm]
        simp [h, h', hE.adj_iff_not_adj hne.symm]
      · have h' : dotProduct (v y) (v x) ≠ 1 := by rwa [dotProduct_comm]
        simp [h, h', hE.adj_iff_not_adj hne]
  exact ⟨fun h ↦ by simpa using forward (D.invertVec v) h, forward D⟩

/-- Applying a vector inversion to a tournament yields a tournament. -/
theorem IsTournament.invertVec {D : Digraph V} (h : D.IsTournament) {k : ℕ}
    (v : V → Fin k → ZMod 2) : (D.invertVec v).IsTournament :=
  (invertVec_isTournament_iff D v).mpr h

/-- A `0`-dimensional vector assignment leaves `D` unchanged. -/
@[simp] theorem invertVec_zero (D : Digraph V) (v : V → Fin 0 → ZMod 2) :
    D.invertVec v = D := by
  ext x y
  simp [dotProduct]

/-- Vector inversion commutes with taking induced subdigraphs. -/
theorem invertVec_induce (D : Digraph V) {k : ℕ} (v : V → Fin k → ZMod 2) (S : Set V) :
    (D.invertVec v).induce S = (D.induce S).invertVec (fun x : S ↦ v x.val) := by
  ext x y
  simp

/-- In `ZMod 2`, every element equals `0` or `1`. -/
private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact .inl rfl
  · exact .inr rfl

/-- In `ZMod 2`, adding `1` flips equality with `1`. -/
private lemma zmod_two_add_one_eq_one_iff (a : ZMod 2) : a + 1 = 1 ↔ a ≠ 1 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

/-- Appending one inversion set to a vector inversion updates the dot product by the indicator
product of the appended coordinate. -/
private lemma invertVec_snoc (D : Digraph V) {k : ℕ} (v : V → Fin k → ZMod 2) (X : Set V)
    [∀ x, Decidable (x ∈ X)] :
    (D.invertVec v).invertSet X =
      D.invertVec (fun x ↦ Fin.snoc (v x) (if x ∈ X then 1 else 0)) := by
  ext x y
  have hdot :
      dotProduct (Fin.snoc (v x) (if x ∈ X then (1 : ZMod 2) else 0))
          (Fin.snoc (v y) (if y ∈ X then (1 : ZMod 2) else 0)) =
        dotProduct (v x) (v y) +
          (if x ∈ X then (1 : ZMod 2) else 0) * (if y ∈ X then (1 : ZMod 2) else 0) := by
    simp [dotProduct, Fin.sum_univ_castSucc]
  by_cases hX : x ∈ X ∧ y ∈ X
  · rw [invertSet_adj_of_mem hX.1 hX.2, invertVec_adj, invertVec_adj, hdot]
    have hprod :
        (if x ∈ X then (1 : ZMod 2) else 0) * (if y ∈ X then (1 : ZMod 2) else 0) = 1 := by
      simp [hX.1, hX.2]
    rw [hprod]
    simp only [zmod_two_add_one_eq_one_iff, dotProduct_comm (v y) (v x)]
    by_cases hdot_eq : dotProduct (v x) (v y) = 1 <;> simp [hdot_eq]
  · rw [invertSet_adj_of_not_mem hX, invertVec_adj, invertVec_adj, hdot]
    have hprod :
        (if x ∈ X then (1 : ZMod 2) else 0) * (if y ∈ X then (1 : ZMod 2) else 0) = 0 := by
      by_cases hx : x ∈ X
      · have hy : y ∉ X := fun hy ↦ hX ⟨hx, hy⟩
        simp [hx, hy]
      · simp [hx]
    simp [hprod]

/-- Inverting an indexed family `X : Fin k → Set V` via `List.ofFn X` equals the $\mathbb{F}_2$
vector inversion by the indicator vectors `fun x t ↦ if x ∈ X t then 1 else 0`. -/
theorem invertList_ofFn_eq_invertVec (D : Digraph V) {k : ℕ} (X : Fin k → Set V)
    [∀ t x, Decidable (x ∈ X t)] :
    D.invertList (List.ofFn X) = D.invertVec (fun x t ↦ if x ∈ X t then 1 else 0) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hofFn : List.ofFn X = List.ofFn (fun i : Fin k ↦ X i.castSucc) ++ [X (Fin.last k)] := by
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        by_cases hi : i < k
        · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
          rfl
        · have hik : i = k := by simp at h₁; omega
          subst hik
          rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
          simp [Fin.last]
    rw [hofFn, invertList_append, ih (fun i : Fin k ↦ X i.castSucc),
      invertList_cons, invertList_nil, invertVec_snoc]
    congr 1
    funext x t
    refine Fin.lastCases ?_ (fun i ↦ ?_) t
    · simp
    · simp

/-- Every $\mathbb{F}_2$ vector inversion `D.invertVec v` equals the iterated subset inversion
along the coordinate support sets `fun t ↦ {x | v x t = 1}`. -/
theorem invertVec_eq_invertList_ofFn (D : Digraph V) {k : ℕ} (v : V → Fin k → ZMod 2) :
    D.invertVec v = D.invertList (List.ofFn fun t : Fin k ↦ {x : V | v x t = 1}) := by
  classical
  rw [invertList_ofFn_eq_invertVec]
  congr 1
  funext x t
  rcases zmod_two_eq_zero_or_one (v x t) with h0 | h1
  · simp [h0]
  · simp [h1]

end SubsetInversion

/-! ### 3. Inversion Number, Finite Tournament Upper Bound, and Dijoin Bounds -/

section InversionNumber
variable {V W : Type*}

/-- A digraph `D` is `k`-invertible if there exists a list `L` of at most `k` vertex subsets whose
iterated inversion makes `D` transitive. -/
def IsInvertibleIn (D : Digraph V) (k : ℕ) : Prop :=
  ∃ L : List (Set V), L.length ≤ k ∧ IsTrans V (D.invertList L).Adj

/-- Definitional unfolding of `Digraph.IsInvertibleIn`. -/
lemma isInvertibleIn_def (D : Digraph V) (k : ℕ) :
    D.IsInvertibleIn k = ∃ L : List (Set V), L.length ≤ k ∧ IsTrans V (D.invertList L).Adj := rfl

/-- The inversion number `D.invNum` of a digraph `D`, defined as the least `k : ℕ` for which
`D.IsInvertibleIn k` holds (defaulting to `0` via `sInf ∅ = 0` when no finite inversion sequence
exists). -/
noncomputable def invNum (D : Digraph V) : ℕ :=
  sInf {k : ℕ | D.IsInvertibleIn k}

/-- Definitional unfolding of `Digraph.invNum`. -/
lemma invNum_def (D : Digraph V) : D.invNum = sInf {k : ℕ | D.IsInvertibleIn k} := rfl

/-- `IsInvertibleIn` is monotone in the inversion budget `k`. -/
theorem IsInvertibleIn.mono {D : Digraph V} {k₁ k₂ : ℕ} (h : D.IsInvertibleIn k₁)
    (hle : k₁ ≤ k₂) : D.IsInvertibleIn k₂ :=
  let ⟨L, hlen, htrans⟩ := h
  ⟨L, hlen.trans hle, htrans⟩

/-- A digraph is `0`-invertible if and only if its adjacency relation is already transitive. -/
@[simp] theorem isInvertibleIn_zero_iff (D : Digraph V) :
    D.IsInvertibleIn 0 ↔ IsTrans V D.Adj := by
  constructor
  · rintro ⟨L, hlen, htrans⟩
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    simpa [hnil] using htrans
  · intro htrans
    exact ⟨[], le_rfl, htrans⟩

/-- A digraph is `k`-invertible if and only if it can be made transitive by a list of exactly `k`
subset inversions (padding with empty subsets). -/
theorem isInvertibleIn_iff_exists_list_eq (D : Digraph V) (k : ℕ) :
    D.IsInvertibleIn k ↔ ∃ L : List (Set V), L.length = k ∧ IsTrans V (D.invertList L).Adj := by
  constructor
  · rintro ⟨L, hlen, htrans⟩
    refine ⟨L ++ List.replicate (k - L.length) ∅, by simp [Nat.add_sub_of_le hlen], ?_⟩
    have hempty : ∀ (E : Digraph V) (m : ℕ), E.invertList (List.replicate m ∅) = E := by
      intro E m
      induction m generalizing E with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, ih]
    simpa [hempty] using htrans
  · rintro ⟨L, hlen, htrans⟩
    exact ⟨L, hlen.le, htrans⟩

/-- A digraph `D` is `k`-invertible if and only if there exists a vector assignment
`v : V → Fin k → ZMod 2` making `D.invertVec v` transitive. -/
theorem isInvertibleIn_iff_exists_invertVec (D : Digraph V) (k : ℕ) :
    D.IsInvertibleIn k ↔ ∃ v : V → Fin k → ZMod 2, IsTrans V (D.invertVec v).Adj := by
  classical
  rw [isInvertibleIn_iff_exists_list_eq]
  constructor
  · rintro ⟨L, rfl, htrans⟩
    refine ⟨fun x t ↦ if x ∈ L.get t then 1 else 0, ?_⟩
    have hofFn : List.ofFn L.get = L := List.ofFn_get L
    simpa [← invertList_ofFn_eq_invertVec, hofFn] using htrans
  · rintro ⟨v, htrans⟩
    refine ⟨List.ofFn fun t : Fin k ↦ {x : V | v x t = 1}, by simp, ?_⟩
    simpa [← invertVec_eq_invertList_ofFn] using htrans

/-- A tournament `D` on `V` is `k`-invertible if and only if it arises by applying a `k`-dimensional
$\mathbb{F}_2$ vector inversion to some linear-order tournament `ofLinearOrder l`. -/
theorem IsTournament.isInvertibleIn_iff_exists_linearOrder_invertVec {D : Digraph V}
    (hD : D.IsTournament) (k : ℕ) :
    D.IsInvertibleIn k ↔
      ∃ (l : LinearOrder V) (v : V → Fin k → ZMod 2), (ofLinearOrder l).invertVec v = D := by
  rw [isInvertibleIn_iff_exists_invertVec]
  constructor
  · rintro ⟨v, htrans⟩
    have hDv : (D.invertVec v).IsTournament := hD.invertVec v
    refine ⟨hDv.toLinearOrder htrans, v, ?_⟩
    have hof : ofLinearOrder (hDv.toLinearOrder htrans) = D.invertVec v := by
      ext x y; rfl
    rw [hof, invertVec_invertVec_self]
  · rintro ⟨l, v, rfl⟩
    refine ⟨v, ?_⟩
    rw [invertVec_invertVec_self]
    exact isTrans_ofLinearOrder l

/-- `k`-invertibility is hereditary under taking induced subdigraphs. -/
theorem IsInvertibleIn.induce {D : Digraph V} {k : ℕ} (h : D.IsInvertibleIn k) (S : Set V) :
    (D.induce S).IsInvertibleIn k := by
  obtain ⟨L, hlen, htrans⟩ := h
  refine ⟨L.map fun X ↦ (↑) ⁻¹' X, by simpa using hlen, ?_⟩
  rw [← invertList_induce]
  exact ⟨fun u v w huv hvw ↦
    induce_adj.mpr (htrans.trans u.val v.val w.val (induce_adj.mp huv) (induce_adj.mp hvw))⟩

/-- Pushing `k`-invertibility forward along a digraph isomorphism. -/
private lemma isInvertibleIn_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ}
    (h : D.IsInvertibleIn k) : E.IsInvertibleIn k := by
  obtain ⟨L, hlen, htrans⟩ := h
  refine ⟨L.map (φ '' ·), by simpa using hlen, ⟨fun x y z hxy hyz ↦ ?_⟩⟩
  let φL := Iso.invertList φ L
  obtain ⟨u, rfl⟩ := φL.surjective x
  obtain ⟨v, rfl⟩ := φL.surjective y
  obtain ⟨w, rfl⟩ := φL.surjective z
  exact φL.map_rel_iff.mpr (htrans.trans u v w (φL.map_rel_iff.mp hxy) (φL.map_rel_iff.mp hyz))

/-- Digraph isomorphisms preserve and reflect `k`-invertibility. -/
theorem Iso.isInvertibleIn_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (k : ℕ) :
    D.IsInvertibleIn k ↔ E.IsInvertibleIn k :=
  ⟨isInvertibleIn_of_iso φ, isInvertibleIn_of_iso φ.symm⟩

/-- Auxiliary induction proving `(n - 1)`-invertibility for every tournament on a type of
cardinality `n`. -/
private lemma isInvertibleIn_sub_one_of_card_eq :
    ∀ (n : ℕ) (U : Type _) [Fintype U] (E : Digraph U),
      Fintype.card U = n → E.IsTournament → E.IsInvertibleIn (n - 1)
  | 0, U, _, _, hcard, _ => by
    have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
    rw [Nat.zero_sub, isInvertibleIn_zero_iff]
    exact ⟨fun u ↦ hempty.elim u⟩
  | 1, U, _, _, hcard, hE => by
    have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [Nat.sub_self, isInvertibleIn_zero_iff]
    exact ⟨fun u v _ huv _ ↦ (hE.isLoopless.not_adj_self u (Subsingleton.elim u v ▸ huv)).elim⟩
  | m + 2, U, _, E, hcard, hE => by
    classical
    have hne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x⟩ := hne
    let X : Set U := insert x (E.inNeighborSet x)
    let E₁ : Digraph U := E.invertSet X
    have hE₁ : E₁.IsTournament := hE.invertSet X
    have hx_source : ∀ y : U, y ≠ x → E₁.Adj x y := by
      intro y hy
      by_cases hyx : E.Adj y x
      · have hyX : y ∈ X := .inr hyx
        exact (invertSet_adj_of_mem (Set.mem_insert x _) hyX).mpr hyx
      · have hyX : y ∉ X := fun hmem ↦ hmem.elim hy hyx
        have hxy : E.Adj x y := (hE.adj_iff_not_adj hy.symm).mpr hyx
        exact (invertSet_adj_of_not_mem fun h ↦ hyX h.2).mpr hxy
    let S : Set U := {y : U | y ≠ x}
    have hcardS : Fintype.card S = m + 1 := by
      have hcard_compl := Fintype.card_subtype_compl (fun y : U ↦ y = x)
      have hcard_eq : Fintype.card {y : U // y = x} = 1 := by simp
      change Fintype.card {y : U // ¬ y = x} = m + 1
      omega
    obtain ⟨L', hlen', htrans'⟩ :=
      isInvertibleIn_sub_one_of_card_eq (m + 1) S (E₁.induce S) hcardS (hE₁.induce S)
    let L : List (Set U) := X :: L'.map (fun Y : Set S ↦ Subtype.val '' Y)
    have hsub_x : ∀ Y ∈ L'.map (fun Y : Set S ↦ Subtype.val '' Y), x ∉ Y := by
      intro Y hY hxY
      obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hY
      obtain ⟨⟨y, hy⟩, -, hyx⟩ := hxY
      exact hy hyx
    have hsource_pres :
        ∀ (M : List (Set U)) (G : Digraph U),
          (∀ Y ∈ M, x ∉ Y) → (∀ y : U, y ≠ x → G.Adj x y) →
            ∀ y : U, y ≠ x → (G.invertList M).Adj x y := by
      intro M
      induction M with
      | nil => intro G _ hsrc; exact hsrc
      | cons Y M ihM =>
        intro G hM hsrc
        refine ihM (G.invertSet Y) (fun Z hZ ↦ hM Z (List.mem_cons_of_mem Y hZ)) fun y hy ↦ ?_
        exact (invertSet_adj_of_not_mem fun h ↦ hM Y List.mem_cons_self h.1).mpr (hsrc y hy)
    have hfinal_src : ∀ y : U, y ≠ x → (E.invertList L).Adj x y := by
      simpa [L, E₁] using hsource_pres (L'.map (fun Y : Set S ↦ Subtype.val '' Y)) E₁ hsub_x
        hx_source
    have hfinal_tourn : (E.invertList L).IsTournament := hE.invertList L
    have hpreimg :
        (L'.map (fun Y : Set S ↦ Subtype.val '' Y)).map (fun Y : Set U ↦ (↑) ⁻¹' Y) = L' := by
      rw [List.map_map]
      have hcomp : ((fun Y : Set U ↦ (↑) ⁻¹' Y) ∘ fun Y : Set S ↦ Subtype.val '' Y) = id := by
        funext Y
        exact Set.preimage_image_eq Y Subtype.val_injective
      simp [hcomp]
    have hfinal_induce : (E.invertList L).induce S = (E₁.induce S).invertList L' := by
      dsimp only [L, E₁]
      rw [invertList_cons, invertList_induce, hpreimg]
    refine ⟨L, by simp [L]; omega, ⟨fun u v w huv hvw ↦ ?_⟩⟩
    by_cases hu : u = x
    · subst u
      have hwx : w ≠ x := by
        intro hwx
        subst w
        have hvx_ne : v ≠ x := (hfinal_tourn.isLoopless.ne_of_adj huv).symm
        exact hfinal_tourn.isOriented.not_adj_symm (hfinal_src v hvx_ne) hvw
      exact hfinal_src w hwx
    · have hv : v ≠ x := by
        intro hvx
        subst hvx
        exact hfinal_tourn.isOriented.not_adj_symm (hfinal_src u hu) huv
      have hw : w ≠ x := by
        intro hwx
        subst hwx
        exact hfinal_tourn.isOriented.not_adj_symm (hfinal_src v hv) hvw
      have huv' : ((E₁.induce S).invertList L').Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
        rw [← hfinal_induce]; exact induce_adj.mpr huv
      have hvw' : ((E₁.induce S).invertList L').Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
        rw [← hfinal_induce]; exact induce_adj.mpr hvw
      have huw' : ((E₁.induce S).invertList L').Adj ⟨u, hu⟩ ⟨w, hw⟩ :=
        htrans'.trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv' hvw'
      rw [← hfinal_induce] at huw'
      exact induce_adj.mp huw'

/-- Every finite tournament on `V` is `(Fintype.card V - 1)`-invertible. -/
theorem IsTournament.isInvertibleIn_card_sub_one [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) : D.IsInvertibleIn (Fintype.card V - 1) :=
  isInvertibleIn_sub_one_of_card_eq (Fintype.card V) V D rfl hD

/-- Every finite tournament admits a finite inversion sequence making it transitive. -/
theorem IsTournament.exists_isInvertibleIn [Finite V] {D : Digraph V} (hD : D.IsTournament) :
    ∃ k : ℕ, D.IsInvertibleIn k := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V - 1, hD.isInvertibleIn_card_sub_one⟩

/-- A finite tournament `D` achieves transitivity in `D.invNum` subset inversions. -/
theorem IsTournament.isInvertibleIn_invNum [Finite V] {D : Digraph V} (hD : D.IsTournament) :
    D.IsInvertibleIn D.invNum :=
  Nat.sInf_mem (s := {k : ℕ | D.IsInvertibleIn k}) hD.exists_isInvertibleIn

/-- For a finite tournament `D`, `D.invNum ≤ k` holds if and only if `D.IsInvertibleIn k`. -/
theorem IsTournament.invNum_le_iff [Finite V] {D : Digraph V} (hD : D.IsTournament) {k : ℕ} :
    D.invNum ≤ k ↔ D.IsInvertibleIn k :=
  ⟨fun hle ↦ hD.isInvertibleIn_invNum.mono hle, fun hk ↦ Nat.sInf_le hk⟩

/-- Every finite tournament `D` on `V` satisfies `D.invNum ≤ Fintype.card V - 1`. -/
theorem IsTournament.invNum_le_card_sub_one [Fintype V] {D : Digraph V} (hD : D.IsTournament) :
    D.invNum ≤ Fintype.card V - 1 :=
  hD.invNum_le_iff.mpr hD.isInvertibleIn_card_sub_one

/-- Every tournament on a finite nonempty vertex type `V` satisfies
`D.invNum < Fintype.card V`. -/
theorem IsTournament.invNum_lt_card [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) : D.invNum < Fintype.card V :=
  Nat.lt_of_le_of_lt hD.invNum_le_card_sub_one (Nat.sub_lt Fintype.card_pos Nat.one_pos)

/-- A finite tournament has inversion number `0` if and only if it is transitive. -/
theorem IsTournament.invNum_eq_zero_iff [Finite V] {D : Digraph V} (hD : D.IsTournament) :
    D.invNum = 0 ↔ IsTrans V D.Adj := by
  rw [← Nat.le_zero, hD.invNum_le_iff, isInvertibleIn_zero_iff]

/-- Taking an induced subdigraph of a finite tournament cannot increase its inversion number. -/
theorem IsTournament.invNum_induce_le [Finite V] {D : Digraph V} (hD : D.IsTournament)
    (S : Set V) : (D.induce S).invNum ≤ D.invNum :=
  (hD.induce S).invNum_le_iff.mpr (hD.isInvertibleIn_invNum.induce S)

/-- Isomorphic finite tournaments have equal inversion numbers. -/
theorem Iso.invNum_eq [Finite V] [Finite W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (hD : D.IsTournament) : D.invNum = E.invNum := by
  have hE : E.IsTournament := φ.isTournament_iff.mp hD
  refine le_antisymm ?_ ?_
  · exact hD.invNum_le_iff.mpr ((Iso.isInvertibleIn_iff φ E.invNum).mpr hE.isInvertibleIn_invNum)
  · exact hE.invNum_le_iff.mpr ((Iso.isInvertibleIn_iff φ D.invNum).mp hD.isInvertibleIn_invNum)

/-- The inversion number of a dijoin of two finite tournaments is at least the maximum of their
individual inversion numbers. -/
theorem IsTournament.max_invNum_le_invNum_dijoin [Finite V] [Finite W]
    {D₁ : Digraph V} {D₂ : Digraph W} (h₁ : D₁.IsTournament) (h₂ : D₂.IsTournament) :
    max D₁.invNum D₂.invNum ≤ (D₁.dijoin D₂).invNum := by
  have hjoin : (D₁.dijoin D₂).IsTournament := h₁.dijoin h₂
  refine max_le ?_ ?_
  · rw [← Iso.invNum_eq (dijoinInduceInlIso D₁ D₂) (hjoin.induce (Set.range Sum.inl))]
    exact hjoin.invNum_induce_le (Set.range Sum.inl)
  · rw [← Iso.invNum_eq (dijoinInduceInrIso D₁ D₂) (hjoin.induce (Set.range Sum.inr))]
    exact hjoin.invNum_induce_le (Set.range Sum.inr)

/-- Lifting an inversion sequence along `Sum.inl` transforms only the left summand of a dijoin. -/
private lemma invertList_dijoin_map_inl (D₁ : Digraph V) (D₂ : Digraph W) (L : List (Set V)) :
    (D₁.dijoin D₂).invertList (L.map (Sum.inl '' ·)) = (D₁.invertList L).dijoin D₂ := by
  induction L generalizing D₁ with
  | nil => rfl
  | cons X L ih =>
    simp only [List.map_cons, invertList_cons]
    have hstep : (D₁.dijoin D₂).invertSet (Sum.inl '' X) = (D₁.invertSet X).dijoin D₂ := by
      ext x y
      rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂ <;> simp
    rw [hstep, ih]

/-- Lifting an inversion sequence along `Sum.inr` transforms only the right summand of a dijoin. -/
private lemma invertList_dijoin_map_inr (D₁ : Digraph V) (D₂ : Digraph W) (L : List (Set W)) :
    (D₁.dijoin D₂).invertList (L.map (Sum.inr '' ·)) = D₁.dijoin (D₂.invertList L) := by
  induction L generalizing D₂ with
  | nil => rfl
  | cons Y L ih =>
    simp only [List.map_cons, invertList_cons]
    have hstep : (D₁.dijoin D₂).invertSet (Sum.inr '' Y) = D₁.dijoin (D₂.invertSet Y) := by
      ext x y
      rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂ <;> simp
    rw [hstep, ih]

/-- The inversion number of a dijoin of two finite tournaments is at most the sum of their
individual inversion numbers. -/
theorem IsTournament.invNum_dijoin_le_add [Finite V] [Finite W]
    {D₁ : Digraph V} {D₂ : Digraph W} (h₁ : D₁.IsTournament) (h₂ : D₂.IsTournament) :
    (D₁.dijoin D₂).invNum ≤ D₁.invNum + D₂.invNum := by
  obtain ⟨L₁, hlen₁, htrans₁⟩ := h₁.isInvertibleIn_invNum
  obtain ⟨L₂, hlen₂, htrans₂⟩ := h₂.isInvertibleIn_invNum
  refine (h₁.dijoin h₂).invNum_le_iff.mpr
    ⟨L₁.map (Sum.inl '' ·) ++ L₂.map (Sum.inr '' ·), by simp; omega, ?_⟩
  rw [invertList_append, invertList_dijoin_map_inl, invertList_dijoin_map_inr]
  exact dijoin_isTrans_iff.mpr ⟨htrans₁, htrans₂⟩

/-- Every linear-order tournament has inversion number `0`. -/
@[simp] theorem invNum_ofLinearOrder (l : LinearOrder V) : (ofLinearOrder l).invNum = 0 := by
  rw [invNum_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ((isInvertibleIn_zero_iff _).mpr
    (isTrans_ofLinearOrder l)))

/-- The cyclic `3`-tournament `cycTournamentFinThree` has inversion number `1`. -/
theorem invNum_cycTournamentFinThree : cycTournamentFinThree.invNum = 1 := by
  have hle1 : cycTournamentFinThree.invNum ≤ 1 := by
    refine isTournament_cycTournamentFinThree.invNum_le_iff.mpr ⟨[{0, 2}], le_rfl, ⟨?_⟩⟩
    intro u v w huv hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  have hne0 : cycTournamentFinThree.invNum ≠ 0 := by
    intro h0
    exact not_isTrans_cycTournamentFinThree
      (isTournament_cycTournamentFinThree.invNum_eq_zero_iff.mp h0)
  omega

/-- Combined `[Nontrivial]` witness on `Fin 3`: there exist tournaments on `Fin 3` with inversion
number `0` (transitive) and with inversion number `1` (`cycTournamentFinThree`). -/
theorem exists_fin_three_invNum_zero_and_one :
    (∃ D : Digraph (Fin 3), D.IsTournament ∧ D.invNum = 0) ∧
      (∃ D : Digraph (Fin 3), D.IsTournament ∧ D.invNum = 1) :=
  ⟨⟨ofLinearOrder inferInstance, isTournament_ofLinearOrder _, invNum_ofLinearOrder _⟩,
    ⟨cycTournamentFinThree, isTournament_cycTournamentFinThree, invNum_cycTournamentFinThree⟩⟩

end InversionNumber

end Digraph
