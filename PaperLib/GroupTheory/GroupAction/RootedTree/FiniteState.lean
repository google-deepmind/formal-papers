module

public import PaperLib.GroupTheory.GroupAction.RootedTree.Boundary

/-!
# Finite-State Rooted Tree Automorphisms, State Counts, and Self-Similar Closures

This module develops finite-state automorphisms of regular rooted trees `TreeAut X`, their exact
state counts, conjugation invariance under $1$-state automorphisms, and self-similar closures under
standard Lean axioms, building on `PaperLib.GroupTheory.GroupAction.RootedTree.Boundary`:

1. **State sets, $1$-state automorphisms, and finite-state subgroup (`TreeAut.stateSet`,
   `TreeAut.constPermAut`, `TreeAut.IsFiniteState`, `TreeAut.finiteStateSubgroup`)**:
   The set of vertex sections $Q(g) = \{g|_v \mid v \in X^*\}$ (`stateSet`), behavior under
   inversion and multiplication, the embedding `constPermAut : Equiv.Perm X →* TreeAut X` of
   single-state permutations, conjugation invariance of `stateSet`, the self-similar subgroup
   `finiteStateSubgroup X` of finite-state automorphisms, and equivalence with finite-state
   invertible Mealy automata (`isFiniteState_iff_exists_mealyAutomaton`).
2. **State counts, self-similar closures, and concrete benchmarks (`TreeAut.stateCount`,
   `TreeAut.selfSimilarClosure`)**:
   The state count `stateCount g = Nat.card g.stateSet` guarded by `IsFiniteState` (`0 <
   g.stateCount ↔ g.IsFiniteState`), submultiplicativity `(g * h).stateCount ≤ g.stateCount *
   h.stateCount`, conjugation invariance under $1$-state automorphisms, strong-connectivity
   state-count determination `MealyAutomaton.stateCount_toTreeAut_eq_of_injective_of_reachable`,
   the self-similar closure `selfSimilarClosure g`, and positive and negative witnesses on
   `{0, 1}*` (`Fin2.odometer` with `stateCount = 2`, `nonSelfSimilarElem` with `stateCount = 3`,
   and the infinite-state witness `infiniteStateElem`).

## Main declarations

- `TreeAut.stateSet`, `TreeAut.constPermAut`, `TreeAut.IsFiniteState`,
  `TreeAut.finiteStateSubgroup`, `TreeAut.isSelfSimilar_finiteStateSubgroup`,
  `TreeAut.isFiniteState_iff_exists_mealyAutomaton`
- `TreeAut.stateCount`, `TreeAut.stateCount_pos_iff`, `TreeAut.stateCount_mul_le`,
  `TreeAut.stateCount_listProd_le`, `TreeAut.stateCount_conj_constPermAut`,
  `TreeAut.stateCount_eq_one_iff_exists_constPermAut`,
  `TreeAut.MealyAutomaton.stateCount_toTreeAut_eq_of_injective_of_reachable`,
  `TreeAut.selfSimilarClosure`, `TreeAut.isSelfSimilar_selfSimilarClosure`,
  `TreeAut.Fin2.stateCount_odometer`, `TreeAut.stateCount_nonSelfSimilarElem`,
  `TreeAut.infiniteStateElem`, `TreeAut.not_isFiniteState_infiniteStateElem`

## References

* Andriy Oliynyk, Veronika Prokhorchuk, *On a finite state representation of
  $GL(n,\mathbb{Z})$*, arXiv:2309.01241 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace TreeAut

/-! ### 1. State Sets, Constant-Permutation Automorphisms, and Finite-State Subgroup -/

section StateSetsAndFiniteState

variable {X : Type*}

/-- The set $Q(g) = \{g|_v \mid v \in X^*\}$ of vertex sections (states) of a rooted tree
automorphism $g \in \mathrm{Aut}(X^*)$. -/
def stateSet (g : TreeAut X) : Set (TreeAut X) :=
  Set.range g.restrict

/-- Definitional unfolding of `g.stateSet`. -/
theorem stateSet_def (g : TreeAut X) : g.stateSet = Set.range g.restrict := by rfl

/-- Membership in `g.stateSet` means being a vertex section `g.restrict v` for some `v`. -/
@[simp, grind =]
theorem mem_stateSet_iff {g s : TreeAut X} : s ∈ g.stateSet ↔ ∃ v : List X, g.restrict v = s :=
  Iff.rfl

/-- Every automorphism belongs to its own state set (at the root `[]`). -/
theorem self_mem_stateSet (g : TreeAut X) : g ∈ g.stateSet :=
  ⟨[], g.restrict_nil⟩

/-- The state set of any tree automorphism is nonempty. -/
theorem nonempty_stateSet (g : TreeAut X) : g.stateSet.Nonempty :=
  ⟨g, self_mem_stateSet g⟩

/-- Every vertex section `g.restrict v` belongs to `g.stateSet`. -/
theorem restrict_mem_stateSet (g : TreeAut X) (v : List X) : g.restrict v ∈ g.stateSet :=
  ⟨v, rfl⟩

/-- Every single-letter section `g.restrictLetter x` belongs to `g.stateSet`. -/
theorem restrictLetter_mem_stateSet (g : TreeAut X) (x : X) : g.restrictLetter x ∈ g.stateSet :=
  ⟨[x], rfl⟩

/-- The state set of the identity automorphism is the singleton `{1}`. -/
@[simp, grind =]
theorem one_stateSet : (1 : TreeAut X).stateSet = {1} := by
  ext s
  simp [eq_comm]

/-- The state set of any section `g.restrict v` is contained in `g.stateSet`. -/
theorem stateSet_restrict_subset (g : TreeAut X) (v : List X) :
    (g.restrict v).stateSet ⊆ g.stateSet := by
  rintro s ⟨w, rfl⟩
  exact ⟨v ++ w, g.restrict_append v w⟩

/-- The state set of `g⁻¹` is the pointwise inverse image of `g.stateSet`. -/
theorem stateSet_inv (g : TreeAut X) : g⁻¹.stateSet = Inv.inv '' g.stateSet := by
  ext s
  simp only [mem_stateSet_iff, Set.mem_image]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨g.restrict (g⁻¹ v), ⟨g⁻¹ v, rfl⟩, ?_⟩, ?_⟩
  · simpa [restrict_inv] using hv
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨g v, by simp⟩

/-- Equivalence between `g.stateSet` and `g⁻¹.stateSet` induced by inversion. -/
def stateSetInvEquiv (g : TreeAut X) : g.stateSet ≃ g⁻¹.stateSet where
  toFun s := ⟨s.val⁻¹, by rw [stateSet_inv]; exact Set.mem_image_of_mem _ s.property⟩
  invFun s := ⟨s.val⁻¹, by
    rcases s with ⟨x, hx⟩
    rw [stateSet_inv] at hx
    rcases hx with ⟨t, ht, rfl⟩
    simpa using ht⟩
  left_inv s := Subtype.ext (inv_inv s.val)
  right_inv s := Subtype.ext (inv_inv s.val)

/-- The state set of a product `g * h` is contained in the elementwise product of `g.stateSet`
and `h.stateSet`. -/
theorem stateSet_mul_subset (g h : TreeAut X) :
    (g * h).stateSet ⊆ Set.image2 (· * ·) g.stateSet h.stateSet := by
  rintro _ ⟨v, rfl⟩
  exact ⟨g.restrict (h v), ⟨h v, rfl⟩, h.restrict v, ⟨v, rfl⟩, (restrict_mul g h v).symm⟩

/-- Every state of `M.toTreeAut q` lies in `M.stateSet`. -/
theorem MealyAutomaton.stateSet_toTreeAut_subset {Q : Type*} (M : MealyAutomaton Q X) (q : Q) :
    (M.toTreeAut q).stateSet ⊆ M.stateSet := by
  rintro _ ⟨v, rfl⟩
  exact ⟨M.stepWord q v, (M.restrict_toTreeAut q v).symm⟩

/-- If every state of `M` is reachable from `q`, then `(M.toTreeAut q).stateSet = M.stateSet`. -/
theorem MealyAutomaton.stateSet_toTreeAut_eq {Q : Type*} (M : MealyAutomaton Q X) (q : Q)
    (hreach : ∀ s : Q, ∃ v : List X, M.stepWord q v = s) :
    (M.toTreeAut q).stateSet = M.stateSet := by
  refine le_antisymm (M.stateSet_toTreeAut_subset q) ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨v, hv⟩ := hreach s
  exact ⟨v, by rw [M.restrict_toTreeAut, hv]⟩

/-- The $1$-state rooted tree automorphism `constPermAut σ` applying a fixed permutation
$\sigma \in \mathrm{Sym}(X)$ independently to every letter of a word. -/
def constPermAut : Equiv.Perm X →* TreeAut X where
  toFun σ := MealyAutomaton.toTreeAut (Q := Unit) ⟨fun _ ↦ σ, fun _ _ ↦ ()⟩ ()
  map_one' := by
    let M : MealyAutomaton Unit X := ⟨fun _ ↦ 1, fun _ _ ↦ ()⟩
    exact (M.eq_toTreeAut_of_wreathMk (g := fun _ ↦ (1 : TreeAut X))
      (fun _ ↦ by ext1 w; cases w <;> simp [M]) ()).symm
  map_mul' σ₁ σ₂ := by
    let M : MealyAutomaton Unit X := ⟨fun _ ↦ σ₁ * σ₂, fun _ _ ↦ ()⟩
    let c₁ := MealyAutomaton.toTreeAut (Q := Unit) ⟨fun _ ↦ σ₁, fun _ _ ↦ ()⟩ ()
    let c₂ := MealyAutomaton.toTreeAut (Q := Unit) ⟨fun _ ↦ σ₂, fun _ _ ↦ ()⟩ ()
    refine (M.eq_toTreeAut_of_wreathMk (g := fun _ ↦ c₁ * c₂) (fun _ ↦ ?_) ()).symm
    conv_lhs => rw [← wreathMk_firstLevelPerm_restrictLetter (c₁ * c₂)]
    refine congrArg₂ wreathMk ?_ (funext fun x ↦ ?_)
    · simp [c₁, c₂]; rfl
    · simp [c₁, c₂]

/-- Evaluating `constPermAut σ` on a nonempty list `x :: w` yields `σ x :: constPermAut σ w`. -/
@[grind =]
theorem constPermAut_apply_cons (σ : Equiv.Perm X) (x : X) (w : List X) :
    constPermAut σ (x :: w) = σ x :: constPermAut σ w := by rfl

/-- Evaluating `constPermAut σ` on a word `v` maps `σ` over `v`. -/
@[simp, grind =]
theorem constPermAut_apply_map (σ : Equiv.Perm X) (v : List X) :
    constPermAut σ v = v.map σ := by
  induction v with
  | nil => simp
  | cons x w ih => rw [constPermAut_apply_cons, List.map_cons, ih]

/-- The first-level permutation of `constPermAut σ` is `σ`. -/
@[simp, grind =]
theorem firstLevelPerm_constPermAut (σ : Equiv.Perm X) :
    (constPermAut σ).firstLevelPerm = σ :=
  MealyAutomaton.firstLevelPerm_toTreeAut _ ()

/-- Every single-letter section of `constPermAut σ` equals `constPermAut σ`. -/
@[simp, grind =]
theorem restrictLetter_constPermAut (σ : Equiv.Perm X) (x : X) :
    (constPermAut σ).restrictLetter x = constPermAut σ :=
  MealyAutomaton.restrictLetter_toTreeAut _ () x

/-- Every vertex section of `constPermAut σ` equals `constPermAut σ`. -/
@[simp, grind =]
theorem restrict_constPermAut (σ : Equiv.Perm X) (v : List X) :
    (constPermAut σ).restrict v = constPermAut σ :=
  MealyAutomaton.restrict_toTreeAut _ () v

/-- The $1$-state embedding `constPermAut : Equiv.Perm X →* TreeAut X` is injective. -/
theorem constPermAut_injective : Function.Injective (constPermAut (X := X)) := fun σ₁ σ₂ h ↦ by
  simpa using congrArg firstLevelPerm h

/-- The state set of `constPermAut σ` is the singleton `{constPermAut σ}`. -/
@[simp, grind =]
theorem stateSet_constPermAut (σ : Equiv.Perm X) :
    (constPermAut σ).stateSet = {constPermAut σ} := by
  ext s
  simp [eq_comm]

/-- Conjugating an automorphism `g` by an element `h` whose vertex sections all equal `h`
conjugates every element of `g.stateSet` by `h`. -/
theorem stateSet_conj_of_forall_restrict_eq {g h : TreeAut X}
    (hh : ∀ v : List X, h.restrict v = h) :
    (h * g * h⁻¹).stateSet = (fun s ↦ h * s * h⁻¹) '' g.stateSet := by
  ext s
  simp only [mem_stateSet_iff, Set.mem_image]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨g.restrict (h⁻¹ v), ⟨h⁻¹ v, rfl⟩, ?_⟩
    rw [restrict_mul, restrict_mul, hh, restrict_inv, hh]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨h v, ?_⟩
    rw [restrict_mul, restrict_mul, hh, restrict_inv, hh, inv_apply_self]

/-- Conjugating `g` by `constPermAut σ` conjugates `g.stateSet` by `constPermAut σ`. -/
theorem stateSet_conj_constPermAut (σ : Equiv.Perm X) (g : TreeAut X) :
    (constPermAut σ * g * (constPermAut σ)⁻¹).stateSet =
      (fun s ↦ constPermAut σ * s * (constPermAut σ)⁻¹) '' g.stateSet :=
  stateSet_conj_of_forall_restrict_eq (restrict_constPermAut σ)

/-- Equivalence between `g.stateSet` and `(h * g * h⁻¹).stateSet` when every vertex section of
`h` equals `h`. -/
def stateSetConjEquiv {g h : TreeAut X} (hh : ∀ v : List X, h.restrict v = h) :
    g.stateSet ≃ (h * g * h⁻¹).stateSet where
  toFun s := ⟨h * s.val * h⁻¹, by
    rw [stateSet_conj_of_forall_restrict_eq hh]
    exact Set.mem_image_of_mem _ s.property⟩
  invFun s := ⟨h⁻¹ * s.val * h, by
    rcases s with ⟨x, hx⟩
    rw [stateSet_conj_of_forall_restrict_eq hh] at hx
    rcases hx with ⟨t, ht, rfl⟩
    simpa [mul_assoc] using ht⟩
  left_inv s := Subtype.ext (by simp [mul_assoc])
  right_inv s := Subtype.ext (by simp [mul_assoc])

/-- An automorphism $g \in \mathrm{Aut}(X^*)$ is *finite-state* if its set of vertex sections
$Q(g) = \{g|_v \mid v \in X^*\}$ is finite. -/
def IsFiniteState (g : TreeAut X) : Prop :=
  g.stateSet.Finite

/-- Definitional unfolding of `g.IsFiniteState`. -/
theorem isFiniteState_def (g : TreeAut X) : g.IsFiniteState = g.stateSet.Finite := by rfl

/-- `g` is finite-state iff `g.stateSet` is finite. -/
@[grind =]
theorem isFiniteState_iff {g : TreeAut X} : g.IsFiniteState ↔ g.stateSet.Finite := by rfl

/-- The identity automorphism is finite-state. -/
@[simp]
theorem isFiniteState_one : IsFiniteState (1 : TreeAut X) := by
  rw [isFiniteState_iff, one_stateSet]
  exact Set.finite_singleton 1

/-- Every $1$-state constant-permutation automorphism `constPermAut σ` is finite-state. -/
@[simp]
theorem isFiniteState_constPermAut (σ : Equiv.Perm X) : (constPermAut σ).IsFiniteState := by
  rw [isFiniteState_iff, stateSet_constPermAut]
  exact Set.finite_singleton _

/-- The inverse of a finite-state automorphism is finite-state. -/
theorem IsFiniteState.inv {g : TreeAut X} (hg : g.IsFiniteState) : g⁻¹.IsFiniteState := by
  rw [isFiniteState_iff, stateSet_inv]
  exact hg.image Inv.inv

/-- An automorphism `g⁻¹` is finite-state iff `g` is finite-state. -/
@[simp]
theorem isFiniteState_inv_iff {g : TreeAut X} : g⁻¹.IsFiniteState ↔ g.IsFiniteState :=
  ⟨fun h ↦ by simpa using h.inv, IsFiniteState.inv⟩

/-- Every vertex section of a finite-state automorphism is finite-state. -/
theorem IsFiniteState.restrict {g : TreeAut X} (hg : g.IsFiniteState) (v : List X) :
    (g.restrict v).IsFiniteState :=
  hg.subset (stateSet_restrict_subset g v)

/-- Every single-letter section of a finite-state automorphism is finite-state. -/
theorem IsFiniteState.restrictLetter {g : TreeAut X} (hg : g.IsFiniteState) (x : X) :
    (g.restrictLetter x).IsFiniteState :=
  hg.restrict [x]

/-- The product of two finite-state automorphisms is finite-state. -/
theorem IsFiniteState.mul {g h : TreeAut X} (hg : g.IsFiniteState) (hh : h.IsFiniteState) :
    (g * h).IsFiniteState := by
  rw [isFiniteState_iff]
  exact (hg.image2 (· * ·) hh).subset (stateSet_mul_subset g h)

/-- Conjugating a finite-state automorphism by `constPermAut σ` yields a finite-state
automorphism. -/
theorem IsFiniteState.conj_constPermAut {g : TreeAut X} (hg : g.IsFiniteState)
    (σ : Equiv.Perm X) : (constPermAut σ * g * (constPermAut σ)⁻¹).IsFiniteState :=
  ((isFiniteState_constPermAut σ).mul hg).mul (isFiniteState_constPermAut σ).inv

/-- Every state of a Mealy automaton over a finite state space induces a finite-state
automorphism. -/
theorem MealyAutomaton.isFiniteState_toTreeAut {Q : Type*} [Finite Q]
    (M : MealyAutomaton Q X) (q : Q) : (M.toTreeAut q).IsFiniteState :=
  (Set.finite_range M.toTreeAut).subset (M.stateSet_toTreeAut_subset q)

/-- Reindex the state set of an invertible Mealy automaton along a bijection `e : Q' ≃ Q`. -/
def MealyAutomaton.reindex {Q Q' : Type*} (e : Q' ≃ Q) (M : MealyAutomaton Q X) :
    MealyAutomaton Q' X where
  output q' := M.output (e q')
  step q' x := e.symm (M.step (e q') x)

/-- State `q'` in `M.reindex e` induces the same tree automorphism as `e q'` in `M`. -/
@[simp, grind =]
theorem MealyAutomaton.reindex_toTreeAut {Q Q' : Type*} (e : Q' ≃ Q) (M : MealyAutomaton Q X)
    (q' : Q') : (M.reindex e).toTreeAut q' = M.toTreeAut (e q') :=
  ((M.reindex e).eq_toTreeAut_of_wreathMk (g := fun s ↦ M.toTreeAut (e s)) (fun s ↦ by
    rw [M.toTreeAut_eq_wreathMk (e s)]
    refine congrArg (wreathMk (M.output (e s))) (funext fun x ↦ ?_)
    simp [MealyAutomaton.reindex]) q').symm

/-- The canonical Mealy automaton on `g.stateSet` realizing every state of `g`. -/
def toMealyAutomaton (g : TreeAut X) : MealyAutomaton g.stateSet X where
  output s := s.val.firstLevelPerm
  step s x := ⟨s.val.restrictLetter x, by
    obtain ⟨v, hv⟩ := s.property
    exact ⟨v ++ [x], by rw [g.restrict_append v [x], restrict_singleton, hv]⟩⟩

/-- Every state `s` in `g.toMealyAutomaton` induces `s.1 : TreeAut X`. -/
@[simp]
theorem toTreeAut_toMealyAutomaton (g : TreeAut X) (s : g.stateSet) :
    g.toMealyAutomaton.toTreeAut s = s.val :=
  (g.toMealyAutomaton.eq_toTreeAut_of_wreathMk (g := fun t : g.stateSet ↦ t.val)
    (fun t ↦ (wreathMk_firstLevelPerm_restrictLetter t.val).symm) s).symm

/-- An automorphism $g \in \mathrm{Aut}(X^*)$ is finite-state if and only if it is realized by a
state of an invertible Mealy automaton on a finite state set $Q$. -/
theorem isFiniteState_iff_exists_mealyAutomaton {g : TreeAut X} :
    g.IsFiniteState ↔
      ∃ (Q : Type _) (_ : Finite Q) (M : MealyAutomaton Q X) (q : Q), M.toTreeAut q = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have : Finite g.stateSet := hg.to_subtype
    let e : ULift (Fin (Nat.card g.stateSet)) ≃ g.stateSet :=
      Equiv.ulift.trans (Finite.equivFin g.stateSet).symm
    refine ⟨ULift (Fin (Nat.card g.stateSet)), Finite.of_equiv g.stateSet e.symm,
      g.toMealyAutomaton.reindex e, e.symm ⟨g, self_mem_stateSet g⟩, ?_⟩
    rw [MealyAutomaton.reindex_toTreeAut, e.apply_symm_apply, toTreeAut_toMealyAutomaton]
  · rintro ⟨Q, _, M, q, rfl⟩
    exact M.isFiniteState_toTreeAut q

/-- Subgroup $\mathrm{FAut}(X^*) \le \mathrm{Aut}(X^*)$ of all finite-state automorphisms. -/
def finiteStateSubgroup (X : Type*) : Subgroup (TreeAut X) where
  carrier := {g | g.IsFiniteState}
  one_mem' := isFiniteState_one
  mul_mem' hg hh := hg.mul hh
  inv_mem' hg := hg.inv

/-- Membership in `finiteStateSubgroup X` holds iff `g.IsFiniteState`. -/
@[simp, grind =]
theorem mem_finiteStateSubgroup_iff {g : TreeAut X} :
    g ∈ finiteStateSubgroup X ↔ g.IsFiniteState := by rfl

/-- The subgroup `finiteStateSubgroup X` is self-similar. -/
theorem isSelfSimilar_finiteStateSubgroup : IsSelfSimilar (finiteStateSubgroup X) :=
  fun _ hg v ↦ IsFiniteState.restrict hg v

/-- For any invertible Mealy automaton over a finite state set, its automaton group lies inside
`finiteStateSubgroup X`. -/
theorem MealyAutomaton.automatonGroup_le_finiteStateSubgroup {Q : Type*} [Finite Q]
    (M : MealyAutomaton Q X) : M.automatonGroup ≤ finiteStateSubgroup X := by
  rw [MealyAutomaton.automatonGroup_def, Subgroup.closure_le]
  rintro _ ⟨q, rfl⟩
  exact M.isFiniteState_toTreeAut q

end StateSetsAndFiniteState

/-! ### 2. State Counts, Self-Similar Closures, and Concrete Witnesses -/

section StateCountsAndClosure

variable {X : Type*}

/-- Number of states $\lvert Q(g) \rvert \in \mathbb{N}$ of a rooted tree automorphism $g$, using
`Nat.card` (which returns `0` when $Q(g)$ is infinite). -/
noncomputable def stateCount (g : TreeAut X) : ℕ :=
  Nat.card g.stateSet

/-- Definitional unfolding of `g.stateCount`. -/
theorem stateCount_def (g : TreeAut X) : g.stateCount = Nat.card g.stateSet := by rfl

/-- `0 < g.stateCount` holds if and only if `g` is finite-state (since `g.stateSet` is always
nonempty). -/
theorem stateCount_pos_iff {g : TreeAut X} : 0 < g.stateCount ↔ g.IsFiniteState := by
  rw [stateCount, Nat.card_pos_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(nonempty_stateSet g).to_subtype, h⟩⟩

/-- `g.stateCount = 0` holds if and only if `g` is not finite-state. -/
theorem stateCount_eq_zero_iff {g : TreeAut X} : g.stateCount = 0 ↔ ¬ g.IsFiniteState := by
  rw [← stateCount_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- The identity automorphism has `1` state. -/
@[simp, grind =]
theorem stateCount_one : (1 : TreeAut X).stateCount = 1 := by
  rw [stateCount, one_stateSet, Nat.card_unique]

/-- Every constant-permutation automorphism `constPermAut σ` has `1` state. -/
@[simp, grind =]
theorem stateCount_constPermAut (σ : Equiv.Perm X) : (constPermAut σ).stateCount = 1 := by
  rw [stateCount, stateSet_constPermAut, Nat.card_unique]

/-- Inversion preserves exact state count: `g⁻¹.stateCount = g.stateCount`. -/
@[simp, grind =]
theorem stateCount_inv (g : TreeAut X) : g⁻¹.stateCount = g.stateCount :=
  (Nat.card_congr (stateSetInvEquiv g)).symm

/-- For finite-state `g`, any section `g.restrict v` has at most `g.stateCount` states. -/
theorem stateCount_restrict_le {g : TreeAut X} (hg : g.IsFiniteState) (v : List X) :
    (g.restrict v).stateCount ≤ g.stateCount := by
  let _ := hg.to_subtype
  exact Nat.card_mono (Set.toFinite _) (stateSet_restrict_subset g v)

/-- Submultiplicativity of state counts for finite-state automorphisms:
`(g * h).stateCount ≤ g.stateCount * h.stateCount`. -/
theorem stateCount_mul_le {g h : TreeAut X} (hg : g.IsFiniteState) (hh : h.IsFiniteState) :
    (g * h).stateCount ≤ g.stateCount * h.stateCount := by
  let _ := hg.to_subtype
  let _ := hh.to_subtype
  have hsub : (g * h).stateSet ⊆ Set.range
      (fun p : g.stateSet × h.stateSet ↦ p.1.val * p.2.val) := by
    rintro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := stateSet_mul_subset g h hs
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  calc
    (g * h).stateCount ≤
        Nat.card (Set.range (fun p : g.stateSet × h.stateSet ↦ p.1.val * p.2.val)) :=
      Nat.card_mono (Set.finite_range _) hsub
    _ ≤ Nat.card (g.stateSet × h.stateSet) := Finite.card_range_le _
    _ = g.stateCount * h.stateCount := Nat.card_prod _ _

/-- Any list product of finite-state automorphisms is finite-state. -/
theorem isFiniteState_listProd (L : List (TreeAut X)) (hL : ∀ g ∈ L, g.IsFiniteState) :
    L.prod.IsFiniteState := by
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [List.prod_cons]
    exact (hL g List.mem_cons_self).mul (ih fun x hx ↦ hL x (List.mem_cons_of_mem g hx))

/-- State-count submultiplicativity for finite list products of finite-state automorphisms. -/
theorem stateCount_listProd_le (L : List (TreeAut X)) (hL : ∀ g ∈ L, g.IsFiniteState) :
    L.prod.stateCount ≤ (L.map stateCount).prod := by
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    have hg := hL g List.mem_cons_self
    have hrest : ∀ x ∈ L, x.IsFiniteState := fun x hx ↦ hL x (List.mem_cons_of_mem g hx)
    exact (stateCount_mul_le hg (isFiniteState_listProd L hrest)).trans
      (Nat.mul_le_mul_left _ (ih hrest))

/-- Conjugating `g` by an automorphism `h` satisfying `∀ v, h.restrict v = h` preserves exact
state count. -/
theorem stateCount_conj_of_forall_restrict_eq {g h : TreeAut X}
    (hh : ∀ v : List X, h.restrict v = h) :
    (h * g * h⁻¹).stateCount = g.stateCount :=
  (Nat.card_congr (stateSetConjEquiv hh)).symm

/-- Conjugating `g` by a $1$-state automorphism `constPermAut σ` preserves exact state count. -/
@[simp, grind =]
theorem stateCount_conj_constPermAut (σ : Equiv.Perm X) (g : TreeAut X) :
    (constPermAut σ * g * (constPermAut σ)⁻¹).stateCount = g.stateCount :=
  stateCount_conj_of_forall_restrict_eq (restrict_constPermAut σ)

/-- An automorphism has `stateCount = 1` iff every vertex section equals itself. -/
theorem stateCount_eq_one_iff {g : TreeAut X} :
    g.stateCount = 1 ↔ ∀ v : List X, g.restrict v = g := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · have hpos : 0 < g.stateCount := by omega
    have hg : g.IsFiniteState := stateCount_pos_iff.mp hpos
    let _ := hg.to_subtype
    have hsub : Subsingleton g.stateSet := (Nat.card_eq_one_iff_unique.mp h).1
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨g.restrict v, restrict_mem_stateSet g v⟩ : g.stateSet)
        ⟨g, self_mem_stateSet g⟩)
  · have hs : g.stateSet = {g} := by
      ext s
      simp only [mem_stateSet_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨v, hv⟩ ↦ hv.symm.trans (h v), fun hs ↦ ⟨[], hs ▸ g.restrict_nil⟩⟩
    rw [stateCount, hs, Nat.card_unique]

/-- An automorphism has `stateCount = 1` iff it equals `constPermAut σ` for some
$\sigma \in \mathrm{Sym}(X)$. -/
theorem stateCount_eq_one_iff_exists_constPermAut {g : TreeAut X} :
    g.stateCount = 1 ↔ ∃ σ : Equiv.Perm X, g = constPermAut σ := by
  refine ⟨fun h ↦ ⟨g.firstLevelPerm, ?_⟩, fun ⟨σ, hσ⟩ ↦ hσ ▸ stateCount_constPermAut σ⟩
  have hr : ∀ v : List X, g.restrict v = g := stateCount_eq_one_iff.mp h
  ext1 w
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [apply_cons, constPermAut_apply_cons, show g.restrictLetter x = g from hr [x], ih]

/-- Any state of a finite-state Mealy automaton has at most `Nat.card Q` states. -/
theorem MealyAutomaton.stateCount_toTreeAut_le {Q : Type*} [Finite Q]
    (M : MealyAutomaton Q X) (q : Q) : (M.toTreeAut q).stateCount ≤ Nat.card Q :=
  (Nat.card_mono (Set.finite_range M.toTreeAut) (M.stateSet_toTreeAut_subset q)).trans
    (Finite.card_range_le M.toTreeAut)

/-- Strong-connectivity exact state-count criterion: if `M` has pairwise distinct state
automorphisms (`Function.Injective M.toTreeAut`) and every state `s : Q` is reachable from `q`,
then `(M.toTreeAut q).stateCount = Nat.card Q`. -/
theorem MealyAutomaton.stateCount_toTreeAut_eq_of_injective_of_reachable {Q : Type*}
    (M : MealyAutomaton Q X) (q : Q) (hinj : Function.Injective M.toTreeAut)
    (hreach : ∀ s : Q, ∃ v : List X, M.stepWord q v = s) :
    (M.toTreeAut q).stateCount = Nat.card Q := by
  have heq := M.stateSet_toTreeAut_eq q hreach
  rw [stateCount, heq, MealyAutomaton.stateSet_def]
  exact Nat.card_range_of_injective hinj

/-- Self-similar closure $\langle Q(g) \rangle \le \mathrm{Aut}(X^*)$ generated by the state set
of $g$. -/
def selfSimilarClosure (g : TreeAut X) : Subgroup (TreeAut X) :=
  Subgroup.closure g.stateSet

/-- Definitional unfolding of `g.selfSimilarClosure`. -/
theorem selfSimilarClosure_def (g : TreeAut X) :
    g.selfSimilarClosure = Subgroup.closure g.stateSet := by rfl

/-- Every vertex section `g.restrict v` lies in `g.selfSimilarClosure`. -/
theorem restrict_mem_selfSimilarClosure (g : TreeAut X) (v : List X) :
    g.restrict v ∈ g.selfSimilarClosure :=
  Subgroup.subset_closure (restrict_mem_stateSet g v)

/-- Every automorphism `g` belongs to `g.selfSimilarClosure`. -/
theorem self_mem_selfSimilarClosure (g : TreeAut X) : g ∈ g.selfSimilarClosure :=
  Subgroup.subset_closure (self_mem_stateSet g)

/-- The self-similar closure `g.selfSimilarClosure` is a self-similar subgroup of `TreeAut X`. -/
theorem isSelfSimilar_selfSimilarClosure (g : TreeAut X) :
    IsSelfSimilar g.selfSimilarClosure := by
  apply isSelfSimilar_closure_of_forall_restrictLetter_mem
  rintro _ ⟨v, rfl⟩ x
  rw [← restrict_singleton, ← restrict_append]
  exact g.restrict_mem_selfSimilarClosure (v ++ [x])

/-- If `g` is finite-state, its self-similar closure lies in `finiteStateSubgroup X`. -/
theorem selfSimilarClosure_le_finiteStateSubgroup {g : TreeAut X} (hg : g.IsFiniteState) :
    g.selfSimilarClosure ≤ finiteStateSubgroup X := by
  rw [selfSimilarClosure, Subgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  exact hg.restrict v

/-- `g.selfSimilarClosure` is the smallest self-similar subgroup containing `g`. -/
theorem selfSimilarClosure_le_of_isSelfSimilar {g : TreeAut X} {H : Subgroup (TreeAut X)}
    (hg : g ∈ H) (hH : IsSelfSimilar H) : g.selfSimilarClosure ≤ H := by
  rw [selfSimilarClosure, Subgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  exact hH g hg v

/-- If all states of `M` are reachable from `q`, then `(M.toTreeAut q).selfSimilarClosure` equals
`M.automatonGroup`. -/
theorem MealyAutomaton.selfSimilarClosure_toTreeAut_eq_automatonGroup {Q : Type*}
    (M : MealyAutomaton Q X) (q : Q) (hreach : ∀ s : Q, ∃ v : List X, M.stepWord q v = s) :
    (M.toTreeAut q).selfSimilarClosure = M.automatonGroup := by
  rw [selfSimilarClosure, MealyAutomaton.automatonGroup_def, M.stateSet_toTreeAut_eq q hreach]

/-- Positive finite-state witness: the binary odometer `Fin2.odometer` is finite-state with
`stateCount = 2`. -/
theorem Fin2.stateCount_odometer : Fin2.odometer.stateCount = 2 := by
  let M : MealyAutomaton Bool (Fin 2) :=
    ⟨fun b : Bool ↦ if b then Equiv.swap 0 1 else 1, fun b x ↦ b && decide (x = 1)⟩
  have hreach : ∀ s : Bool, ∃ v : List (Fin 2), M.stepWord true v = s := by
    intro s
    cases s
    · exact ⟨[0], rfl⟩
    · exact ⟨[], rfl⟩
  have hinj : Function.Injective M.toTreeAut := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂
    · rfl
    · have hp := congrArg (fun g : TreeAut (Fin 2) ↦ g.firstLevelPerm 0) h
      simp [M] at hp
    · have hp := congrArg (fun g : TreeAut (Fin 2) ↦ g.firstLevelPerm 0) h
      simp [M] at hp
    · rfl
  change (M.toTreeAut true).stateCount = 2
  rw [M.stateCount_toTreeAut_eq_of_injective_of_reachable true hinj hreach,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Positive finite-state witness: `Fin2.odometer` is finite-state. -/
theorem Fin2.isFiniteState_odometer : Fin2.odometer.IsFiniteState :=
  stateCount_pos_iff.mp (by rw [Fin2.stateCount_odometer]; decide)

/-- Non-self-similar cyclic witness `nonSelfSimilarElem` has exact state count `3`. -/
theorem stateCount_nonSelfSimilarElem : nonSelfSimilarElem.stateCount = 3 := by
  have h1 : nonSelfSimilarElem ≠ Fin2.odometer := fun h ↦ by
    have hp := congrArg (fun g : TreeAut (Fin 2) ↦ g.firstLevelPerm 0) h
    simp at hp
  have h2 : nonSelfSimilarElem ≠ 1 := nonSelfSimilarElem_ne_one
  have h3 : Fin2.odometer ≠ 1 := Fin2.odometer_ne_one
  have hs : nonSelfSimilarElem.stateSet = {nonSelfSimilarElem, Fin2.odometer, 1} := by
    ext s
    simp only [mem_stateSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨v, hv⟩ ↦ ?_, ?_⟩
    · cases v with
      | nil => exact Or.inl (by simpa using hv.symm)
      | cons x w =>
        fin_cases x <;> dsimp at hv
        · rw [restrict_cons, restrictLetter_nonSelfSimilarElem_zero] at hv
          have hw : Fin2.odometer.restrict w ∈ Fin2.odometer.stateSet := ⟨w, rfl⟩
          have hw' : Fin2.odometer.restrict w = Fin2.odometer ∨
              Fin2.odometer.restrict w = 1 := by
            let M : MealyAutomaton Bool (Fin 2) :=
              ⟨fun b : Bool ↦ if b then Equiv.swap 0 1 else 1, fun b x ↦ b && decide (x = 1)⟩
            have hsub := M.stateSet_toTreeAut_subset true hw
            obtain ⟨b, hb⟩ := hsub
            cases b
            · right; rw [← hb]; exact Fin2.restrictLetter_odometer_zero
            · left; exact hb.symm
          rcases hw' with hw' | hw'
          · exact Or.inr (Or.inl (hv.symm.trans hw'))
          · exact Or.inr (Or.inr (hv.symm.trans hw'))
        · rw [restrict_cons, restrictLetter_nonSelfSimilarElem_one, one_restrict] at hv
          exact Or.inr (Or.inr hv.symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨[], restrict_nil _⟩
      · exact ⟨[0], restrictLetter_nonSelfSimilarElem_zero⟩
      · exact ⟨[1], restrictLetter_nonSelfSimilarElem_one⟩
  rw [stateCount, hs, Nat.card_coe_set_eq]
  have hpair : nonSelfSimilarElem ∉ ({Fin2.odometer, (1 : TreeAut (Fin 2))} :
      Set (TreeAut (Fin 2))) := by
    simp [h1, h2]
  have hsing : Fin2.odometer ∉ ({(1 : TreeAut (Fin 2))} : Set (TreeAut (Fin 2))) := by
    simp [h3]
  have hfin : ({Fin2.odometer, (1 : TreeAut (Fin 2))} : Set (TreeAut (Fin 2))).Finite :=
    Set.Finite.insert _ (Set.finite_singleton _)
  rw [Set.ncard_insert_of_notMem hpair hfin,
    Set.ncard_insert_of_notMem hsing (Set.finite_singleton _), Set.ncard_singleton]

/-- Auxiliary infinite-state Mealy automaton on `Option (ℕ ⊕ ℕ)`: state `some (inl k)` counts
leading `0`s and transitions on `1` to `some (inr k)`, which counts down `k` steps before
swapping `0` and `1` and entering the trivial sink `none`. -/
def infiniteStateMealy : MealyAutomaton (Option (ℕ ⊕ ℕ)) (Fin 2) where
  output
    | some (Sum.inr 0) => Equiv.swap 0 1
    | _ => 1
  step
    | none, _ => none
    | some (Sum.inl k), x => if x = 0 then some (Sum.inl (k + 1)) else some (Sum.inr k)
    | some (Sum.inr 0), _ => none
    | some (Sum.inr (k + 1)), _ => some (Sum.inr k)

/-- Concrete negative finite-state witness on `{0, 1}^*`: `infiniteStateElem` swaps the bit
immediately after each `0^k 1 0^k` prefix and therefore has infinitely many distinct states. -/
def infiniteStateElem : TreeAut (Fin 2) :=
  infiniteStateMealy.toTreeAut (some (Sum.inl 0))

private theorem stepWord_infiniteStateMealy_inl (a b : ℕ) :
    infiniteStateMealy.stepWord (some (Sum.inl a)) (List.replicate b 0) =
      some (Sum.inl (a + b)) := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ, MealyAutomaton.stepWord_cons]
    have hstep : infiniteStateMealy.step (some (Sum.inl a)) 0 = some (Sum.inl (a + 1)) := by rfl
    rw [hstep, ih (a + 1), Nat.add_assoc, Nat.add_comm 1 b]

private theorem apply_infiniteStateMealy_inr_replicate (k m : ℕ) (hm : m ≤ k) (y : Fin 2) :
    infiniteStateMealy.toTreeAut (some (Sum.inr k)) (List.replicate m y) =
      List.replicate m y := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [List.replicate_succ, MealyAutomaton.toTreeAut_cons]
      have ho : infiniteStateMealy.output (some (Sum.inr (k + 1))) = 1 := by rfl
      have hs : infiniteStateMealy.step (some (Sum.inr (k + 1))) y = some (Sum.inr k) := by rfl
      rw [ho, hs, Equiv.Perm.one_apply, ih k (Nat.le_of_succ_le_succ hm)]

private theorem apply_infiniteStateMealy_inr_flip (k : ℕ) :
    infiniteStateMealy.toTreeAut (some (Sum.inr k)) (List.replicate k 0 ++ [0]) =
      List.replicate k 0 ++ [1] := by
  induction k with
  | zero =>
    rw [List.replicate_zero, List.nil_append, MealyAutomaton.toTreeAut_cons]
    rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, MealyAutomaton.toTreeAut_cons]
    have ho : infiniteStateMealy.output (some (Sum.inr (k + 1))) = 1 := by rfl
    have hs : infiniteStateMealy.step (some (Sum.inr (k + 1))) 0 = some (Sum.inr k) := by rfl
    rw [ho, hs, Equiv.Perm.one_apply, ih, List.cons_append]

private theorem apply_infiniteStateMealy_inr_eq_of_lt {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    infiniteStateMealy.toTreeAut (some (Sum.inr k₂)) (List.replicate k₁ 0 ++ [0]) =
      List.replicate k₁ 0 ++ [0] := by
  have hrep : List.replicate k₁ (0 : Fin 2) ++ [0] = List.replicate (k₁ + 1) (0 : Fin 2) := by
    rw [List.replicate_succ']
  rw [hrep]
  exact apply_infiniteStateMealy_inr_replicate k₂ (k₁ + 1) hlt 0

/-- Negative witness: `infiniteStateElem` is not finite-state (`¬ infiniteStateElem.IsFiniteState`)
and hence `infiniteStateElem.stateCount = 0`. -/
theorem not_isFiniteState_infiniteStateElem : ¬ infiniteStateElem.IsFiniteState := by
  intro hfin
  let _ := hfin.to_subtype
  let f : ℕ → infiniteStateElem.stateSet := fun k ↦
    ⟨infiniteStateElem.restrict (List.replicate k 0 ++ [1]),
      restrict_mem_stateSet infiniteStateElem _⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hval : infiniteStateElem.restrict (List.replicate k₁ 0 ++ [1]) =
        infiniteStateElem.restrict (List.replicate k₂ 0 ++ [1]) := congrArg Subtype.val heq
    have hstep (k : ℕ) : infiniteStateElem.restrict (List.replicate k 0 ++ [1]) =
        infiniteStateMealy.toTreeAut (some (Sum.inr k)) := by
      rw [infiniteStateElem, MealyAutomaton.restrict_toTreeAut, MealyAutomaton.stepWord_append,
        stepWord_infiniteStateMealy_inl, Nat.zero_add, MealyAutomaton.stepWord_cons,
        MealyAutomaton.stepWord_nil]
      rfl
    rw [hstep k₁, hstep k₂] at hval
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
    · have h0 := congrArg (fun g : TreeAut (Fin 2) ↦ g (List.replicate k₁ 0 ++ [0])) hval
      rw [apply_infiniteStateMealy_inr_flip k₁, apply_infiniteStateMealy_inr_eq_of_lt hlt] at h0
      have hcontra := congrArg (fun l : List (Fin 2) ↦ l[k₁]?) h0
      simp at hcontra
    · rfl
    · have h0 := congrArg (fun g : TreeAut (Fin 2) ↦ g (List.replicate k₂ 0 ++ [0])) hval
      rw [apply_infiniteStateMealy_inr_eq_of_lt hlt, apply_infiniteStateMealy_inr_flip k₂] at h0
      have hcontra := congrArg (fun l : List (Fin 2) ↦ l[k₂]?) h0
      simp at hcontra
  exact absurd (Finite.of_injective f hinj) Infinite.not_finite

/-- The infinite-state witness `infiniteStateElem` has `stateCount = 0`. -/
theorem stateCount_infiniteStateElem : infiniteStateElem.stateCount = 0 :=
  stateCount_eq_zero_iff.mpr not_isFiniteState_infiniteStateElem

end StateCountsAndClosure

end TreeAut
