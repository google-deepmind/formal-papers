module

public import PaperLib.Combinatorics.Optimization.StableMatching
public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Two-Sided Stable Matchings, Gale–Shapley Deferred Acceptance, and Rural Hospitals

This module develops classical two-sided one-to-one stable matching theory on canonical
`Mathlib` partial bijections `U ≃. A` (`PEquiv U A`) and family-of-linear-orders rankings
`(Fu : U → LinearOrder A)` and `(Fa : A → LinearOrder U)` (`a < b` meaning `b` is strictly
preferred over `a`), bridged onto `PaperLib.Combinatorics.Optimization.StableMatching`:

1. **Blocking pairs and stability**: `GameTheory.userStrictlyPrefers`,
   `GameTheory.armStrictlyPrefers`, `GameTheory.IsBlockingPair`, `GameTheory.IsStableMatching`,
   and `GameTheory.stableMatchings`, together with `PEquiv.symm` duality exchanging `(Fu, Fa)` with
   `(Fa, Fu)`.
2. **Canonical `StableMatching` bridge**: `GameTheory.reverseLinearOrder` and
   `GameTheory.pequivToFinset` equate `GameTheory.IsBlockingPair` / `GameTheory.IsStableMatching`
   on finite types with `StableMatching.IsBlocking` / `StableMatching.IsStable`.
3. **Gale–Shapley deferred acceptance**: `GameTheory.userOptimalMatching` and
   `GameTheory.armOptimalMatching`, delegating to `StableMatching.galeShapley` to establish
   existence of stable matchings on finite markets
   (`GameTheory.isStableMatching_userOptimalMatching`, `GameTheory.nonempty_stableMatchings`),
   user-optimality and arm-pessimality of `userOptimalMatching`, and user-pessimality and
   arm-optimality of `armOptimalMatching`.
4. **Rural Hospitals / Lone Wolf invariance**: `GameTheory.isSome_eq_of_isStableMatching` and
   `GameTheory.symm_isSome_eq_of_isStableMatching` prove that the set of matched users and matched
   arms is invariant across all stable matchings; `GameTheory.isSome_of_isStableMatching_of_card_le`
   proves that every user is matched whenever `Fintype.card U ≤ Fintype.card A`.
5. **Multiplicity benchmark**: `GameTheory.exists_fin_two_userOptimal_ne_armOptimal` exhibits a
   strict ranking on `Fin 2` where `userOptimalMatching` and `armOptimalMatching` are distinct.

## Main declarations

- `GameTheory.userStrictlyPrefers`, `GameTheory.armStrictlyPrefers`,
  `GameTheory.IsBlockingPair`, `GameTheory.IsStableMatching`, `GameTheory.stableMatchings`.
- `GameTheory.reverseLinearOrder`, `GameTheory.pequivToFinset`,
  `GameTheory.isBlockingPair_iff_stableMatching_isBlocking`,
  `GameTheory.isStableMatching_iff_stableMatching_isStable`,
  `GameTheory.pequivToFinset_userOptimalMatching`.
- `GameTheory.userOptimalMatching`, `GameTheory.armOptimalMatching`,
  `GameTheory.isStableMatching_userOptimalMatching`,
  `GameTheory.isStableMatching_armOptimalMatching`, `GameTheory.nonempty_stableMatchings`.
- `GameTheory.userOptimalMatching_optimal`, `GameTheory.userOptimalMatching_armPessimal`,
  `GameTheory.armOptimalMatching_userPessimal`, `GameTheory.armOptimalMatching_optimal`.
- `GameTheory.isSome_eq_of_isStableMatching`, `GameTheory.symm_isSome_eq_of_isStableMatching`,
  `GameTheory.isSome_of_isStableMatching_of_card_le`,
  `GameTheory.exists_fin_two_userOptimal_ne_armOptimal`.

## References

* Soumya Basu, *Competing Bandits in Matching Markets via Super Stability*, arXiv:2506.15926
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace GameTheory

section Definitions

variable {U A : Type*}

private theorem pequiv_symm_eq_some_iff {M : U ≃. A} {i : U} {j : A} :
    M.symm j = some i ↔ M i = some j := by
  simpa [Option.mem_def] using (M.mem_iff_mem (a := i) (b := j))

/-- User `i` strictly prefers arm `j` over her current partner `M i` under strict user rankings
`Fu : U → LinearOrder A` (with any arm preferred over being unmatched `none`). -/
def userStrictlyPrefers (Fu : U → LinearOrder A) (M : U ≃. A) (i : U) (j : A) : Prop :=
  match M i with
  | none => True
  | some j₀ => @LT.lt A (Fu i).toLT j₀ j

theorem userStrictlyPrefers_def (Fu : U → LinearOrder A) (M : U ≃. A) (i : U) (j : A) :
    userStrictlyPrefers Fu M i j =
      match M i with
      | none => True
      | some j₀ => @LT.lt A (Fu i).toLT j₀ j := by rfl

@[simp]
theorem userStrictlyPrefers_iff {Fu : U → LinearOrder A} {M : U ≃. A} {i : U} {j : A} :
    userStrictlyPrefers Fu M i j ↔
      ∀ j₀ : A, M i = some j₀ → @LT.lt A (Fu i).toLT j₀ j := by
  cases h : M i <;> simp [userStrictlyPrefers, h]

/-- Arm `j` strictly prefers user `i` over its current partner `M.symm j` under strict arm rankings
`Fa : A → LinearOrder U` (with any user preferred over being unmatched `none`). -/
def armStrictlyPrefers (Fa : A → LinearOrder U) (M : U ≃. A) (j : A) (i : U) : Prop :=
  match M.symm j with
  | none => True
  | some i₀ => @LT.lt U (Fa j).toLT i₀ i

theorem armStrictlyPrefers_def (Fa : A → LinearOrder U) (M : U ≃. A) (j : A) (i : U) :
    armStrictlyPrefers Fa M j i =
      match M.symm j with
      | none => True
      | some i₀ => @LT.lt U (Fa j).toLT i₀ i := by rfl

@[simp]
theorem armStrictlyPrefers_iff {Fa : A → LinearOrder U} {M : U ≃. A} {j : A} {i : U} :
    armStrictlyPrefers Fa M j i ↔
      ∀ i₀ : U, M.symm j = some i₀ → @LT.lt U (Fa j).toLT i₀ i := by
  cases h : M.symm j <;> simp [armStrictlyPrefers, h]

theorem userStrictlyPrefers_symm {Fa : A → LinearOrder U} {M : U ≃. A} {j : A} {i : U} :
    userStrictlyPrefers Fa M.symm j i ↔ armStrictlyPrefers Fa M j i := by
  unfold userStrictlyPrefers armStrictlyPrefers
  rfl

theorem armStrictlyPrefers_symm {Fu : U → LinearOrder A} {M : U ≃. A} {i : U} {j : A} :
    armStrictlyPrefers Fu M.symm i j ↔ userStrictlyPrefers Fu M i j := by
  unfold userStrictlyPrefers armStrictlyPrefers
  rw [PEquiv.symm_symm]

/-- Pair `(i, j)` blocks matching `M` under `(Fu, Fa)` if `i` strictly prefers `j` to `M i` and `j`
strictly prefers `i` to `M.symm j`. -/
def IsBlockingPair (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A)
    (i : U) (j : A) : Prop :=
  userStrictlyPrefers Fu M i j ∧ armStrictlyPrefers Fa M j i

theorem isBlockingPair_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A)
    (i : U) (j : A) :
    IsBlockingPair Fu Fa M i j =
      (userStrictlyPrefers Fu M i j ∧ armStrictlyPrefers Fa M j i) := by rfl

@[simp, grind =]
theorem isBlockingPair_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    {i : U} {j : A} :
    IsBlockingPair Fu Fa M i j ↔
      userStrictlyPrefers Fu M i j ∧ armStrictlyPrefers Fa M j i := by rfl

theorem IsBlockingPair.ne_some {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    {i : U} {j : A} (h : IsBlockingPair Fu Fa M i j) : M i ≠ some j := by
  intro hM
  let _ := Fu i
  exact lt_irrefl j (userStrictlyPrefers_iff.mp h.1 j hM)

theorem isBlockingPair_symm {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    {j : A} {i : U} :
    IsBlockingPair Fa Fu M.symm j i ↔ IsBlockingPair Fu Fa M i j := by
  rw [isBlockingPair_iff, isBlockingPair_iff, userStrictlyPrefers_symm, armStrictlyPrefers_symm,
    and_comm]

/-- A matching `M : U ≃. A` is stable under `(Fu, Fa)` if it admits no blocking pair. -/
def IsStableMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A) : Prop :=
  ∀ (i : U) (j : A), ¬ IsBlockingPair Fu Fa M i j

theorem isStableMatching_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) (M : U ≃. A) :
    IsStableMatching Fu Fa M = ∀ (i : U) (j : A), ¬ IsBlockingPair Fu Fa M i j := by rfl

@[simp, grind =]
theorem isStableMatching_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A} :
    IsStableMatching Fu Fa M ↔ ∀ (i : U) (j : A), ¬ IsBlockingPair Fu Fa M i j := by rfl

/-- The set of all stable matchings under strict rankings `(Fu, Fa)`. -/
def stableMatchings (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) : Set (U ≃. A) :=
  {M | IsStableMatching Fu Fa M}

theorem stableMatchings_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    stableMatchings Fu Fa = {M | IsStableMatching Fu Fa M} := by rfl

@[simp]
theorem mem_stableMatchings_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A} :
    M ∈ stableMatchings Fu Fa ↔ IsStableMatching Fu Fa M := by rfl

theorem isStableMatching_symm {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A} :
    IsStableMatching Fa Fu M.symm ↔ IsStableMatching Fu Fa M := by
  simp only [isStableMatching_iff, isBlockingPair_symm]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

end Definitions

section CanonicalBridge

variable {U A : Type*}

/-- Reverses a `LinearOrder` on `α` so that larger elements in `l` become smaller (`a <' b ↔
b < a`), aligning `GameTheory` rankings with `StableMatching` preference conventions. -/
@[expose, instance_reducible] def reverseLinearOrder {α : Type*} (l : LinearOrder α) :
    LinearOrder α :=
  { le := fun a b ↦ l.le b a
    lt := fun a b ↦ l.lt b a
    le_refl := fun a ↦ l.le_refl a
    le_trans := fun _ _ _ hab hbc ↦ l.le_trans _ _ _ hbc hab
    lt_iff_le_not_ge := fun _ _ ↦ l.lt_iff_le_not_ge _ _
    le_antisymm := fun _ _ hab hba ↦ l.le_antisymm _ _ hba hab
    le_total := fun a b ↦ l.le_total b a
    toDecidableLE := fun a b ↦ l.toDecidableLE b a
    toDecidableEq := l.toDecidableEq
    toDecidableLT := fun a b ↦ l.toDecidableLT b a
    min := fun a b ↦ @ite α (l.le b a) (l.toDecidableLE b a) a b
    min_def := fun _ _ ↦ rfl
    max := fun a b ↦ @ite α (l.le b a) (l.toDecidableLE b a) b a
    max_def := fun _ _ ↦ rfl
    compare := fun a b ↦
      @ite Ordering (l.lt b a) (l.toDecidableLT b a) .lt
        (@ite Ordering (a = b) (l.toDecidableEq a b) .eq .gt)
    compare_eq_compareOfLessAndEq := fun a b ↦ by
      let _ : LT α := ⟨fun x y ↦ l.lt y x⟩
      let _ : DecidableLT α := fun x y ↦ l.toDecidableLT y x
      let _ : DecidableEq α := l.toDecidableEq
      rfl }

theorem reverseLinearOrder_le {α : Type*} (l : LinearOrder α) (a b : α) :
    (reverseLinearOrder l).le a b ↔ l.le b a := Iff.rfl

theorem reverseLinearOrder_lt {α : Type*} (l : LinearOrder α) (a b : α) :
    (reverseLinearOrder l).lt a b ↔ l.lt b a := Iff.rfl

/-- Graph of a partial equivalence `M : U ≃. A` as a finset of matched pairs `(u, a)`. -/
def pequivToFinset [Fintype U] [Fintype A] [DecidableEq A]
    (M : U ≃. A) : Finset (U × A) :=
  Finset.univ.filter fun p ↦ M p.1 = some p.2

theorem pequivToFinset_def [Fintype U] [Fintype A] [DecidableEq A]
    (M : U ≃. A) :
    pequivToFinset M = Finset.univ.filter fun p ↦ M p.1 = some p.2 := by rfl

@[simp, grind =]
theorem mem_pequivToFinset [Fintype U] [Fintype A] [DecidableEq A]
    (M : U ≃. A) (u : U) (a : A) :
    (u, a) ∈ pequivToFinset M ↔ M u = some a := by
  simp [pequivToFinset_def]

theorem isMatching_pequivToFinset [Fintype U] [Fintype A] [DecidableEq A]
    (M : U ≃. A) : StableMatching.IsMatching (pequivToFinset M) := by
  rw [StableMatching.isMatching_iff]
  refine ⟨fun u a₁ a₂ h₁ h₂ ↦ ?_, fun u₁ u₂ a h₁ h₂ ↦ ?_⟩
  · rw [mem_pequivToFinset] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)
  · rw [mem_pequivToFinset] at h₁ h₂
    have hs₁ := pequiv_symm_eq_some_iff.mpr h₁
    have hs₂ := pequiv_symm_eq_some_iff.mpr h₂
    exact Option.some.inj (hs₁.symm.trans hs₂)

private noncomputable def pequivOfMatching (M : Finset (U × A)) (hM : StableMatching.IsMatching M) :
    U ≃. A := by
  classical
  exact
    { toFun := fun u ↦ if h : ∃ a, (u, a) ∈ M then some h.choose else none
      invFun := fun a ↦ if h : ∃ u, (u, a) ∈ M then some h.choose else none
      inv := fun u a ↦ by
        have hm := (StableMatching.isMatching_iff M).mp hM
        constructor
        · intro ha
          split_ifs at ha with h
          obtain rfl := Option.some.inj ha
          have h1 : ∃ b, (h.choose, b) ∈ M := ⟨a, h.choose_spec⟩
          simp only [h1, ↓reduceDIte]
          exact congrArg some (hm.1 h.choose _ a h1.choose_spec h.choose_spec)
        · intro hu
          split_ifs at hu with h
          obtain rfl := Option.some.inj hu
          have h1 : ∃ v, (v, h.choose) ∈ M := ⟨u, h.choose_spec⟩
          simp only [h1, ↓reduceDIte]
          exact congrArg some (hm.2 h1.choose u h.choose h1.choose_spec h.choose_spec) }

private theorem pequivOfMatching_apply_eq_some_iff {M : Finset (U × A)}
    (hM : StableMatching.IsMatching M) (u : U) (a : A) :
    pequivOfMatching M hM u = some a ↔ (u, a) ∈ M := by
  classical
  change (if h : ∃ b, (u, b) ∈ M then some h.choose else none) = some a ↔ (u, a) ∈ M
  constructor
  · intro h
    split_ifs at h with hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · intro hua
    have hex : ∃ b, (u, b) ∈ M := ⟨a, hua⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some (((StableMatching.isMatching_iff M).mp hM).1 u hex.choose a
      hex.choose_spec hua)

/-- Equivalence between `GameTheory.IsBlockingPair` and `StableMatching.IsBlocking` on finite
types. -/
theorem isBlockingPair_iff_stableMatching_isBlocking [Fintype U] [Fintype A]
    [DecidableEq A] (Fu : U → LinearOrder A) (Fa : A → LinearOrder U)
    (M : U ≃. A) (i : U) (j : A) :
    IsBlockingPair Fu Fa M i j ↔
      StableMatching.IsBlocking (fun u ↦ reverseLinearOrder (Fu u))
        (fun a ↦ reverseLinearOrder (Fa a)) (fun _ _ ↦ True) (pequivToFinset M) i j := by
  rw [isBlockingPair_iff, StableMatching.isBlocking_iff, userStrictlyPrefers_iff,
    armStrictlyPrefers_iff]
  simp only [mem_pequivToFinset, pequiv_symm_eq_some_iff, reverseLinearOrder_lt, true_and]
  refine ⟨fun ⟨hu, ha⟩ ↦ ⟨fun hij ↦ ?_, hu, ha⟩, fun ⟨_, hu, ha⟩ ↦ ⟨hu, ha⟩⟩
  let _ := Fu i
  exact lt_irrefl j (hu j hij)

/-- Equivalence between `GameTheory.IsStableMatching` and `StableMatching.IsStable` on finite
types. -/
theorem isStableMatching_iff_stableMatching_isStable [Fintype U] [Fintype A]
    [DecidableEq A] (Fu : U → LinearOrder A) (Fa : A → LinearOrder U)
    (M : U ≃. A) :
    IsStableMatching Fu Fa M ↔
      StableMatching.IsStable (fun u ↦ reverseLinearOrder (Fu u))
        (fun a ↦ reverseLinearOrder (Fa a)) (fun _ _ ↦ True) (pequivToFinset M) := by
  rw [isStableMatching_iff, StableMatching.isStable_iff]
  refine ⟨fun h ↦ ⟨isMatching_pequivToFinset M, by simp, fun i j hb ↦ ?_⟩,
    fun ⟨_, _, h⟩ i j hb ↦ ?_⟩
  · exact h i j ((isBlockingPair_iff_stableMatching_isBlocking Fu Fa M i j).mpr hb)
  · exact h i j ((isBlockingPair_iff_stableMatching_isBlocking Fu Fa M i j).mp hb)

end CanonicalBridge

section GaleShapley

variable {U A : Type*} [Fintype U] [Fintype A]

/-- The user-optimal (and arm-pessimal) stable matching produced by user-proposing Gale–Shapley
deferred acceptance under strict rankings `(Fu, Fa)`. -/
noncomputable def userOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    U ≃. A := by
  classical
  exact pequivOfMatching
    (StableMatching.galeShapley (fun u ↦ reverseLinearOrder (Fu u))
      (fun a ↦ reverseLinearOrder (Fa a)) (fun _ _ ↦ True))
    ((StableMatching.isStable_iff _ _ _ _).mp
      (StableMatching.isStable_galeShapley (fun u ↦ reverseLinearOrder (Fu u))
        (fun a ↦ reverseLinearOrder (Fa a)) (fun _ _ ↦ True))).1

/-- The finset graph of `userOptimalMatching Fu Fa` coincides with `StableMatching.galeShapley`. -/
theorem pequivToFinset_userOptimalMatching [DecidableEq A]
    (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    pequivToFinset (userOptimalMatching Fu Fa) =
      @StableMatching.galeShapley U A _ _ (Classical.decEq U) (Classical.decEq A)
        (fun u ↦ reverseLinearOrder (Fu u))
        (fun a ↦ reverseLinearOrder (Fa a)) (fun _ _ ↦ True) := by
  ext ⟨u, a⟩
  rw [mem_pequivToFinset, userOptimalMatching, pequivOfMatching_apply_eq_some_iff]

/-- The arm-optimal (and user-pessimal) stable matching produced by arm-proposing Gale–Shapley
deferred acceptance under strict rankings `(Fu, Fa)`. -/
noncomputable def armOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    U ≃. A :=
  (userOptimalMatching Fa Fu).symm

theorem armOptimalMatching_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    armOptimalMatching Fu Fa = (userOptimalMatching Fa Fu).symm := by rfl

@[simp]
theorem armOptimalMatching_symm (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    (armOptimalMatching Fu Fa).symm = userOptimalMatching Fa Fu := by
  simp [armOptimalMatching]

/-- User-proposing Gale–Shapley deferred acceptance produces a stable matching. -/
theorem isStableMatching_userOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    IsStableMatching Fu Fa (userOptimalMatching Fu Fa) := by
  classical
  let _ := Classical.decEq U
  let _ := Classical.decEq A
  rw [isStableMatching_iff_stableMatching_isStable, pequivToFinset_userOptimalMatching]
  exact StableMatching.isStable_galeShapley _ _ _

/-- Arm-proposing Gale–Shapley deferred acceptance produces a stable matching. -/
theorem isStableMatching_armOptimalMatching (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    IsStableMatching Fu Fa (armOptimalMatching Fu Fa) := by
  rw [← isStableMatching_symm, armOptimalMatching_symm]
  exact isStableMatching_userOptimalMatching Fa Fu

/-- **User-optimality of user-proposing Gale–Shapley**: for every stable matching `M` and every
user `i` matched to `j` in `M`, `userOptimalMatching Fu Fa` matches `i` to an arm at least as
preferred as `j`. -/
theorem userOptimalMatching_optimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    (hM : IsStableMatching Fu Fa M) {i : U} {j : A} (hij : M i = some j) :
    ∃ j' : A, userOptimalMatching Fu Fa i = some j' ∧ @LE.le A (Fu i).toLE j j' := by
  classical
  let _ := Classical.decEq U
  let _ := Classical.decEq A
  rw [isStableMatching_iff_stableMatching_isStable] at hM
  have hij' : (i, j) ∈ pequivToFinset M := (mem_pequivToFinset M i j).mpr hij
  obtain ⟨j', hj', hle⟩ := StableMatching.galeShapley_left_optimal hM hij'
  rw [← pequivToFinset_userOptimalMatching Fu Fa, mem_pequivToFinset] at hj'
  exact ⟨j', hj', (reverseLinearOrder_le (Fu i) j' j).mp hle⟩

/-- **Arm-pessimality of user-proposing Gale–Shapley**: every stable matching `M` matches each
matched arm `j` to a user at least as preferred by `j` as `(userOptimalMatching Fu Fa).symm j`. -/
theorem userOptimalMatching_armPessimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) {j : A} {i₀ : U}
    (hj : (userOptimalMatching Fu Fa).symm j = some i₀) :
    ∃ i : U, M.symm j = some i ∧ @LE.le U (Fa j).toLE i₀ i := by
  classical
  let _ := Classical.decEq U
  let _ := Classical.decEq A
  rw [isStableMatching_iff_stableMatching_isStable] at hM
  have hj' : (i₀, j) ∈ @StableMatching.galeShapley U A _ _ (Classical.decEq U) (Classical.decEq A)
      (fun u ↦ reverseLinearOrder (Fu u))
      (fun a ↦ reverseLinearOrder (Fa a)) (fun _ _ ↦ True) := by
    rw [← pequivToFinset_userOptimalMatching, mem_pequivToFinset]
    exact pequiv_symm_eq_some_iff.mp hj
  obtain ⟨i, hi, hle⟩ := StableMatching.galeShapley_right_pessimal hM hj'
  exact ⟨i, pequiv_symm_eq_some_iff.mpr ((mem_pequivToFinset M i j).mp hi),
    (reverseLinearOrder_le (Fa j) i i₀).mp hle⟩

/-- **User-pessimality of arm-proposing Gale–Shapley**: for every stable matching `M` and every
matched user `i`, `armOptimalMatching Fu Fa` matches `i` to an arm no more preferred by `i` than
`M i`. -/
theorem armOptimalMatching_userPessimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) {i : U} {j₀ : A}
    (hi : armOptimalMatching Fu Fa i = some j₀) :
    ∃ j : A, M i = some j ∧ @LE.le A (Fu i).toLE j₀ j := by
  have hM' : IsStableMatching Fa Fu M.symm := isStableMatching_symm.mpr hM
  have hi' : (userOptimalMatching Fa Fu).symm i = some j₀ := hi
  obtain ⟨j, hj, hle⟩ := userOptimalMatching_armPessimal hM' hi'
  exact ⟨j, by simpa using hj, hle⟩

/-- **Arm-optimality of arm-proposing Gale–Shapley**: for every stable matching `M` and every
arm `j` matched to `i` in `M`, `(armOptimalMatching Fu Fa).symm` matches `j` to a user at least as
preferred by `j` as `i`. -/
theorem armOptimalMatching_optimal {Fu : U → LinearOrder A} {Fa : A → LinearOrder U} {M : U ≃. A}
    (hM : IsStableMatching Fu Fa M) {j : A} {i : U} (hji : M.symm j = some i) :
    ∃ i' : U, (armOptimalMatching Fu Fa).symm j = some i' ∧ @LE.le U (Fa j).toLE i i' := by
  have hM' : IsStableMatching Fa Fu M.symm := isStableMatching_symm.mpr hM
  obtain ⟨i', hi', hle⟩ := userOptimalMatching_optimal hM' hji
  exact ⟨i', by simpa using hi', hle⟩

/-- When `Fintype.card U ≤ Fintype.card A`, every user `i : U` is matched in every stable matching
under `(Fu, Fa)`. -/
theorem isSome_of_isStableMatching_of_card_le {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M : U ≃. A} (hM : IsStableMatching Fu Fa M) (hcard : Fintype.card U ≤ Fintype.card A)
    (i : U) : (M i).isSome := by
  classical
  by_contra hnone
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnone
  have hS := ((StableMatching.isStable_iff _ _ _ _).mp
    ((isStableMatching_iff_stableMatching_isStable Fu Fa M).mp hM)).1
  have hi_not : i ∉ StableMatching.matchedLeft (pequivToFinset M) := by
    simp [StableMatching.mem_matchedLeft_iff, hnone]
  have hL_lt : (StableMatching.matchedLeft (pequivToFinset M)).card < Fintype.card U :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hall ↦ hi_not (hall ▸ Finset.mem_univ i))
  have hR_lt : (StableMatching.matchedRight (pequivToFinset M)).card < Fintype.card A := by
    rw [StableMatching.matchedRight_card hS, ← StableMatching.matchedLeft_card hS]
    exact lt_of_lt_of_le hL_lt hcard
  obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := StableMatching.matchedRight (pequivToFinset M)) (t := Finset.univ) (by simpa using hR_lt)
  have hj_none : M.symm j = none := by
    cases hs : M.symm j with
    | none => rfl
    | some u =>
      exfalso
      apply hj_not
      rw [StableMatching.mem_matchedRight_iff]
      exact ⟨u, (mem_pequivToFinset M u j).mpr (pequiv_symm_eq_some_iff.mp hs)⟩
  exact hM i j ⟨by simp [userStrictlyPrefers, hnone], by simp [armStrictlyPrefers, hj_none]⟩

end GaleShapley

section FiniteInvariance

variable {U A : Type*} [Finite U] [Finite A]

/-- Every finite two-sided market with strict rankings admits at least one stable matching. -/
theorem nonempty_stableMatchings (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    (stableMatchings Fu Fa).Nonempty := by
  cases nonempty_fintype U
  cases nonempty_fintype A
  exact ⟨userOptimalMatching Fu Fa, isStableMatching_userOptimalMatching Fu Fa⟩

/-- **Lone Wolf / Rural Hospitals theorem (users)**: the set of matched users is identical across
all stable matchings under `(Fu, Fa)`. -/
theorem isSome_eq_of_isStableMatching {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M₁ M₂ : U ≃. A} (h₁ : IsStableMatching Fu Fa M₁) (h₂ : IsStableMatching Fu Fa M₂) (i : U) :
    (M₁ i).isSome = (M₂ i).isSome := by
  classical
  cases nonempty_fintype U
  cases nonempty_fintype A
  rw [isStableMatching_iff_stableMatching_isStable] at h₁ h₂
  have hL := StableMatching.matchedLeft_eq_of_isStable h₁ h₂
  have hiff : ∀ M : U ≃. A,
      (M i).isSome ↔ i ∈ StableMatching.matchedLeft (pequivToFinset M) := by
    intro M
    rw [StableMatching.mem_matchedLeft_iff, Option.isSome_iff_exists]
    simp [mem_pequivToFinset]
  exact Bool.eq_iff_iff.mpr ((hiff M₁).trans (by rw [hL]; exact (hiff M₂).symm))

/-- **Lone Wolf / Rural Hospitals theorem (arms)**: the set of matched arms is identical across
all stable matchings under `(Fu, Fa)`. -/
theorem symm_isSome_eq_of_isStableMatching {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {M₁ M₂ : U ≃. A} (h₁ : IsStableMatching Fu Fa M₁) (h₂ : IsStableMatching Fu Fa M₂) (j : A) :
    (M₁.symm j).isSome = (M₂.symm j).isSome := by
  classical
  cases nonempty_fintype U
  cases nonempty_fintype A
  rw [isStableMatching_iff_stableMatching_isStable] at h₁ h₂
  have hR := StableMatching.matchedRight_eq_of_isStable h₁ h₂
  have hiff : ∀ M : U ≃. A,
      (M.symm j).isSome ↔ j ∈ StableMatching.matchedRight (pequivToFinset M) := by
    intro M
    rw [StableMatching.mem_matchedRight_iff, Option.isSome_iff_exists]
    simp [mem_pequivToFinset, pequiv_symm_eq_some_iff]
  exact Bool.eq_iff_iff.mpr ((hiff M₁).trans (by rw [hR]; exact (hiff M₂).symm))

end FiniteInvariance

section Benchmark

/-- On `Fin 2`, there exist strict rankings `(Fu, Fa)` whose user-optimal and arm-optimal stable
matchings are distinct (witnessing non-uniqueness of stable matchings). -/
theorem exists_fin_two_userOptimal_ne_armOptimal :
    ∃ (Fu : Fin 2 → LinearOrder (Fin 2)) (Fa : Fin 2 → LinearOrder (Fin 2)),
      userOptimalMatching Fu Fa ≠ armOptimalMatching Fu Fa ∧
        IsStableMatching Fu Fa (userOptimalMatching Fu Fa) ∧
        IsStableMatching Fu Fa (armOptimalMatching Fu Fa) := by
  let stdOrder : LinearOrder (Fin 2) := inferInstance
  let revOrder : LinearOrder (Fin 2) := LinearOrder.lift' (Equiv.swap (0 : Fin 2) 1)
    (Equiv.injective _)
  have hrev_lt : ∀ a b : Fin 2, @LT.lt (Fin 2) revOrder.toLT a b ↔
      Equiv.swap (0 : Fin 2) 1 a < Equiv.swap (0 : Fin 2) 1 b := fun _ _ ↦ .rfl
  have hrev_le : ∀ a b : Fin 2, @LE.le (Fin 2) revOrder.toLE a b ↔
      Equiv.swap (0 : Fin 2) 1 a ≤ Equiv.swap (0 : Fin 2) 1 b := fun _ _ ↦ .rfl
  let Fu : Fin 2 → LinearOrder (Fin 2) := fun i ↦ if i = 0 then revOrder else stdOrder
  let Fa : Fin 2 → LinearOrder (Fin 2) := fun j ↦ if j = 0 then stdOrder else revOrder
  have hu0 : Fu 0 = revOrder := rfl
  have hu1 : Fu 1 = stdOrder := rfl
  have ha0 : Fa 0 = stdOrder := rfl
  have ha1 : Fa 1 = revOrder := rfl
  refine ⟨Fu, Fa, ?_, isStableMatching_userOptimalMatching Fu Fa,
    isStableMatching_armOptimalMatching Fu Fa⟩
  let M₁ : Fin 2 ≃. Fin 2 := (Equiv.refl (Fin 2)).toPEquiv
  let M₂ : Fin 2 ≃. Fin 2 := (Equiv.swap (0 : Fin 2) 1).toPEquiv
  have hM₁ : IsStableMatching Fu Fa M₁ := by
    intro i j ⟨hu, ha⟩
    fin_cases i <;> fin_cases j
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
    · have hlt := userStrictlyPrefers_iff.mp hu 0 (by decide)
      change @LT.lt (Fin 2) (Fu 0).toLT 0 1 at hlt
      rw [hu0, hrev_lt] at hlt
      exact absurd hlt (by decide)
    · have hlt := userStrictlyPrefers_iff.mp hu 1 (by decide)
      change @LT.lt (Fin 2) (Fu 1).toLT 1 0 at hlt
      rw [hu1] at hlt
      exact absurd hlt (by decide)
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
  have hM₂ : IsStableMatching Fu Fa M₂ := by
    intro i j ⟨hu, ha⟩
    fin_cases i <;> fin_cases j
    · have hlt := armStrictlyPrefers_iff.mp ha 1 (by decide)
      change @LT.lt (Fin 2) (Fa 0).toLT 1 0 at hlt
      rw [ha0] at hlt
      exact absurd hlt (by decide)
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
    · exact IsBlockingPair.ne_some ⟨hu, ha⟩ (by decide)
    · have hlt := armStrictlyPrefers_iff.mp ha 0 (by decide)
      change @LT.lt (Fin 2) (Fa 1).toLT 0 1 at hlt
      rw [ha1, hrev_lt] at hlt
      exact absurd hlt (by decide)
  intro heq
  obtain ⟨j₁, hj₁, hle₁⟩ := userOptimalMatching_optimal hM₁ (i := 0) (j := 0) (by decide)
  obtain ⟨j₂, hj₂, hle₂⟩ := armOptimalMatching_userPessimal hM₂ (i := 0) (j₀ := j₁) (heq ▸ hj₁)
  have hj₂_eq : j₂ = 1 := Option.some.inj (hj₂.symm.trans (by decide : M₂ 0 = some 1))
  subst hj₂_eq
  have h01 : @LE.le (Fin 2) (Fu 0).toLE 0 1 :=
    @le_trans _ (Fu 0).toPreorder _ _ _ hle₁ hle₂
  rw [hu0, hrev_le] at h01
  exact absurd h01 (by decide)

end Benchmark

end GameTheory
