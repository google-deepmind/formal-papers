module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Stable Matchings, Deferred Acceptance, and the Rural Hospitals Theorem

Combinatorial theory of two-sided one-to-one stable matchings under strict linear preferences and
arbitrary pairwise admissibility relations on finite markets `(U, V)`:

1. **Matchings, admissibility, blocking pairs, and stability**: `StableMatching.IsMatching`,
   `StableMatching.matchedLeft`, `StableMatching.matchedRight`, `StableMatching.IsAdmissible`,
   `StableMatching.IsBlocking`, `StableMatching.IsStable`, and `StableMatching.stableMatchings`.
2. **Score-based equivalence**: `StableMatching.IsScoreBlocking`,
   `StableMatching.IsScoreStable`, and `StableMatching.isScoreStable_iff_isStable`.
3. **Sequential deferred acceptance**: `StableMatching.ProposalState`,
   `StableMatching.proposeStep`, termination within `Fintype.card U * Fintype.card V` steps,
   `StableMatching.galeShapley`, `StableMatching.isStable_galeShapley`, and
   `StableMatching.stableMatchings_nonempty`.
4. **Optimality, pessimality, and Rural Hospitals**: `StableMatching.galeShapley_left_optimal`,
   `StableMatching.galeShapley_right_pessimal`, `StableMatching.matchedLeft_eq_of_isStable`,
   `StableMatching.matchedRight_eq_of_isStable`, and `StableMatching.card_eq_of_isStable`.
5. **Total rank and matched-partner invariance**: `StableMatching.totalRankLeft`,
   `StableMatching.totalRankRight`, `StableMatching.totalRankLeft_eq_matchedRight`,
   `StableMatching.totalRankRight_eq_matchedLeft`, `StableMatching.totalRankLeft_galeShapley_le`,
   and `StableMatching.totalRankRight_le_galeShapley`.
6. **Concrete witnesses and sharpness**: finite `Fin 3 × Fin 3` partial-matching and
   `Fin 2 × Fin 2` multi-matching examples.

## Main declarations

- `StableMatching.IsMatching`, `StableMatching.matchedLeft`, `StableMatching.matchedRight`,
  `StableMatching.IsAdmissible`, `StableMatching.IsBlocking`, `StableMatching.IsStable`,
  `StableMatching.stableMatchings`
- `StableMatching.IsScoreBlocking`, `StableMatching.IsScoreStable`,
  `StableMatching.isScoreStable_iff_isStable`
- `StableMatching.ProposalState`, `StableMatching.proposeStep`, `StableMatching.galeShapley`,
  `StableMatching.isStable_galeShapley`, `StableMatching.stableMatchings_nonempty`
- `StableMatching.galeShapley_left_optimal`, `StableMatching.galeShapley_right_pessimal`,
  `StableMatching.matchedLeft_eq_of_isStable`, `StableMatching.matchedRight_eq_of_isStable`,
  `StableMatching.card_eq_of_isStable`
- `StableMatching.totalRankLeft`, `StableMatching.totalRankRight`,
  `StableMatching.totalRankLeft_eq_matchedRight`, `StableMatching.totalRankRight_eq_matchedLeft`,
  `StableMatching.totalRankLeft_galeShapley_le`, `StableMatching.totalRankRight_le_galeShapley`

## References

* Boris Pittel, *On Constrained Matchings, Stable Under Random Preferences*, arXiv:2406.10319
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace StableMatching

universe u v

/-! ### 1. Matchings, Admissibility, Blocking Pairs, and Stability -/

section MatchingDefs

variable {U : Type u} {V : Type v}

/-- A finite set of pairs `M : Finset (U × V)` is a matching if each `u : U` appears at most
once as a first coordinate and each `v : V` appears at most once as a second coordinate. -/
def IsMatching (M : Finset (U × V)) : Prop :=
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1)

theorem isMatching_def (M : Finset (U × V)) :
    IsMatching M ↔
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1) := by
  exact Iff.rfl

@[simp, grind =]
theorem isMatching_iff (M : Finset (U × V)) :
    IsMatching M ↔
      (∀ u v₁ v₂, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
      (∀ u₁ u₂ v, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂) := by
  rw [isMatching_def]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun u v₁ v₂ hv₁ hv₂ ↦ h₁ _ hv₁ _ hv₂ rfl,
      fun u₁ u₂ v hu₁ hu₂ ↦ h₂ _ hu₁ _ hu₂ rfl⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  refine ⟨fun ⟨u₁, v₁⟩ he₁ ⟨u₂, v₂⟩ he₂ hu ↦ ?_, fun ⟨u₁, v₁⟩ he₁ ⟨u₂, v₂⟩ he₂ hv ↦ ?_⟩
  · dsimp only at hu; subst hu; exact h₁ u₁ v₁ v₂ he₁ he₂
  · dsimp only at hv; subst hv; exact h₂ u₁ u₂ v₁ he₁ he₂

instance instDecidableIsMatching [DecidableEq U] [DecidableEq V] (M : Finset (U × V)) :
    Decidable (IsMatching M) :=
  decidable_of_iff _ (isMatching_def M).symm

theorem isMatching_empty : IsMatching (∅ : Finset (U × V)) := by simp

theorem isMatching_subset {M₁ M₂ : Finset (U × V)} (hsub : M₁ ⊆ M₂) (hM : IsMatching M₂) :
    IsMatching M₁ := by
  rw [isMatching_iff] at hM ⊢
  exact ⟨fun u v₁ v₂ hv₁ hv₂ ↦ hM.1 u v₁ v₂ (hsub hv₁) (hsub hv₂),
    fun u₁ u₂ v hu₁ hu₂ ↦ hM.2 u₁ u₂ v (hsub hu₁) (hsub hu₂)⟩

theorem isMatching_insert [DecidableEq U] [DecidableEq V] {M : Finset (U × V)}
    {u : U} {v : V} :
    IsMatching (insert (u, v) M) ↔
      IsMatching M ∧ (∀ v', (u, v') ∈ M → v' = v) ∧ (∀ u', (u', v) ∈ M → u' = u) := by
  simp only [isMatching_iff, Finset.mem_insert, Prod.mk.injEq]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨⟨fun a b₁ b₂ hb₁ hb₂ ↦ hL a b₁ b₂ (.inr hb₁) (.inr hb₂),
      fun a₁ a₂ b ha₁ ha₂ ↦ hR a₁ a₂ b (.inr ha₁) (.inr ha₂)⟩,
      fun v' hv' ↦ hL u v' v (.inr hv') (.inl ⟨rfl, rfl⟩),
      fun u' hu' ↦ hR u' u v (.inr hu') (.inl ⟨rfl, rfl⟩)⟩, ?_⟩
  rintro ⟨⟨hL, hR⟩, hu, hv⟩
  refine ⟨fun a b₁ b₂ hb₁ hb₂ ↦ ?_, fun a₁ a₂ b ha₁ ha₂ ↦ ?_⟩
  · rcases hb₁ with ⟨rfl, rfl⟩ | hb₁ <;> rcases hb₂ with ⟨h1, h2⟩ | hb₂
    · exact h2.symm
    · exact (hu b₂ hb₂).symm
    · subst h1; exact h2 ▸ hu b₁ hb₁
    · exact hL a b₁ b₂ hb₁ hb₂
  · rcases ha₁ with ⟨rfl, rfl⟩ | ha₁ <;> rcases ha₂ with ⟨h1, h2⟩ | ha₂
    · exact h1.symm
    · exact (hv a₂ ha₂).symm
    · subst h2; exact h1 ▸ hv a₁ ha₁
    · exact hR a₁ a₂ b ha₁ ha₂

theorem isMatching_erase [DecidableEq U] [DecidableEq V] {M : Finset (U × V)}
    (hM : IsMatching M) (e : U × V) : IsMatching (M.erase e) :=
  isMatching_subset (Finset.erase_subset e M) hM

/-- The finset of left-side vertices matched by `M`. -/
def matchedLeft [DecidableEq U] (M : Finset (U × V)) : Finset U := M.image Prod.fst

/-- The finset of right-side vertices matched by `M`. -/
def matchedRight [DecidableEq V] (M : Finset (U × V)) : Finset V := M.image Prod.snd

theorem matchedLeft_def [DecidableEq U] (M : Finset (U × V)) :
    matchedLeft M = M.image Prod.fst := by rfl

theorem matchedRight_def [DecidableEq V] (M : Finset (U × V)) :
    matchedRight M = M.image Prod.snd := by rfl

@[simp, grind =]
theorem mem_matchedLeft_iff [DecidableEq U] (M : Finset (U × V)) (u : U) :
    u ∈ matchedLeft M ↔ ∃ v, (u, v) ∈ M := by
  rw [matchedLeft_def, Finset.mem_image]
  exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e.2, h ▸ he⟩, fun ⟨v, hv⟩ ↦ ⟨(u, v), hv, rfl⟩⟩

@[simp, grind =]
theorem mem_matchedRight_iff [DecidableEq V] (M : Finset (U × V)) (v : V) :
    v ∈ matchedRight M ↔ ∃ u, (u, v) ∈ M := by
  rw [matchedRight_def, Finset.mem_image]
  exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e.1, h ▸ he⟩, fun ⟨u, hu⟩ ↦ ⟨(u, v), hu, rfl⟩⟩

@[simp]
theorem matchedLeft_empty [DecidableEq U] : matchedLeft (∅ : Finset (U × V)) = ∅ := by
  rw [matchedLeft_def, Finset.image_empty]

@[simp]
theorem matchedRight_empty [DecidableEq V] : matchedRight (∅ : Finset (U × V)) = ∅ := by
  rw [matchedRight_def, Finset.image_empty]

theorem matchedLeft_card [DecidableEq U] {M : Finset (U × V)} (hM : IsMatching M) :
    (matchedLeft M).card = M.card := by
  rw [matchedLeft_def, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  exact Prod.ext heq (((isMatching_def M).mp hM).1 e₁ he₁ e₂ he₂ heq)

theorem matchedRight_card [DecidableEq V] {M : Finset (U × V)} (hM : IsMatching M) :
    (matchedRight M).card = M.card := by
  rw [matchedRight_def, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  exact Prod.ext (((isMatching_def M).mp hM).2 e₁ he₁ e₂ he₂ heq) heq

theorem card_le_left [Fintype U] {M : Finset (U × V)} (hM : IsMatching M) :
    M.card ≤ Fintype.card U := by
  classical
  rw [← matchedLeft_card hM]
  exact Finset.card_le_univ _

theorem card_le_right [Fintype V] {M : Finset (U × V)} (hM : IsMatching M) :
    M.card ≤ Fintype.card V := by
  classical
  rw [← matchedRight_card hM]
  exact Finset.card_le_univ _

theorem existsUnique_right_of_mem_matchedLeft [DecidableEq U] {M : Finset (U × V)}
    (hM : IsMatching M) {u : U} (hu : u ∈ matchedLeft M) : ∃! v, (u, v) ∈ M := by
  obtain ⟨v, hv⟩ := (mem_matchedLeft_iff M u).mp hu
  exact ⟨v, hv, fun v' hv' ↦ ((isMatching_iff M).mp hM).1 u v' v hv' hv⟩

theorem existsUnique_left_of_mem_matchedRight [DecidableEq V] {M : Finset (U × V)}
    (hM : IsMatching M) {v : V} (hv : v ∈ matchedRight M) : ∃! u, (u, v) ∈ M := by
  obtain ⟨u, hu⟩ := (mem_matchedRight_iff M v).mp hv
  exact ⟨u, hu, fun u' hu' ↦ ((isMatching_iff M).mp hM).2 u' u v hu' hu⟩

/-- A matching `M` is admissible for `adm : U → V → Prop` if every edge `(u, v) ∈ M`
satisfies `adm u v`. -/
def IsAdmissible (adm : U → V → Prop) (M : Finset (U × V)) : Prop :=
  ∀ e ∈ M, adm e.1 e.2

theorem isAdmissible_def (adm : U → V → Prop) (M : Finset (U × V)) :
    IsAdmissible adm M ↔ ∀ e ∈ M, adm e.1 e.2 := by exact Iff.rfl

@[simp, grind =]
theorem isAdmissible_iff (adm : U → V → Prop) (M : Finset (U × V)) :
    IsAdmissible adm M ↔ ∀ u v, (u, v) ∈ M → adm u v := by
  rw [isAdmissible_def]
  exact ⟨fun h u v huv ↦ h (u, v) huv, fun h ⟨u, v⟩ he ↦ h u v he⟩

instance instDecidableIsAdmissible (adm : U → V → Prop) [DecidableRel adm]
    (M : Finset (U × V)) : Decidable (IsAdmissible adm M) :=
  decidable_of_iff _ (isAdmissible_def adm M).symm

theorem isAdmissible_empty (adm : U → V → Prop) : IsAdmissible adm (∅ : Finset (U × V)) := by
  simp

theorem isAdmissible_subset {adm : U → V → Prop} {M₁ M₂ : Finset (U × V)}
    (hsub : M₁ ⊆ M₂) (hM : IsAdmissible adm M₂) : IsAdmissible adm M₁ := by
  rw [isAdmissible_iff] at hM ⊢; exact fun u v huv ↦ hM u v (hsub huv)

/-- An admissible pair `(u, v) ∉ M` blocks `M` under preference orders `rU`, `rV` (where smaller
elements are strictly preferred) if `u` strictly prefers `v` to any current partner in `M` and `v`
strictly prefers `u` to any current partner in `M`. -/
def IsBlocking (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    (M : Finset (U × V)) (u : U) (v : V) : Prop :=
  adm u v ∧ (u, v) ∉ M ∧
    (∀ v', (u, v') ∈ M → (rU u).lt v v') ∧
    (∀ u', (u', v) ∈ M → (rV v).lt u u')

@[simp, grind =]
theorem isBlocking_iff (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    (M : Finset (U × V)) (u : U) (v : V) :
    IsBlocking rU rV adm M u v ↔ adm u v ∧ (u, v) ∉ M ∧
      (∀ v', (u, v') ∈ M → (rU u).lt v v') ∧ (∀ u', (u', v) ∈ M → (rV v).lt u u') := by
  exact Iff.rfl

instance instDecidableIsBlocking [DecidableEq U] [DecidableEq V] (rU : U → LinearOrder V)
    (rV : V → LinearOrder U) (adm : U → V → Prop) [DecidableRel adm]
    (M : Finset (U × V)) (u : U) (v : V) : Decidable (IsBlocking rU rV adm M u v) := by
  let _ := (rU u).toDecidableLT
  let _ := (rV v).toDecidableLT
  refine decidable_of_iff (adm u v ∧ (u, v) ∉ M ∧
    (∀ e ∈ M, e.1 = u → (rU u).lt v e.2) ∧ (∀ e ∈ M, e.2 = v → (rV v).lt u e.1)) ?_
  rw [isBlocking_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    ⟨fun h v' hv' ↦ h (u, v') hv' rfl, fun h e he h' ↦ h e.2 (h' ▸ he)⟩
    ⟨fun h u' hu' ↦ h (u', v) hu' rfl, fun h e he h' ↦ h e.1 (h' ▸ he)⟩

/-- A matching `M` is stable for `(rU, rV, adm)` if it is a matching, admissible, and admits no
blocking pairs. -/
def IsStable (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    (M : Finset (U × V)) : Prop :=
  IsMatching M ∧ IsAdmissible adm M ∧ ∀ u v, ¬ IsBlocking rU rV adm M u v

theorem isStable_iff (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    (M : Finset (U × V)) :
    IsStable rU rV adm M ↔
      IsMatching M ∧ IsAdmissible adm M ∧ ∀ u v, ¬ IsBlocking rU rV adm M u v := by
  exact Iff.rfl

instance instDecidableIsStable [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    [DecidableRel adm] (M : Finset (U × V)) : Decidable (IsStable rU rV adm M) :=
  decidable_of_iff _ (isStable_iff rU rV adm M).symm

/-- The finset of all stable matchings for `(rU, rV, adm)`. -/
def stableMatchings [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    [DecidableRel adm] : Finset (Finset (U × V)) :=
  Finset.univ.filter (fun M ↦ IsStable rU rV adm M)

theorem stableMatchings_def [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    [DecidableRel adm] :
    stableMatchings rU rV adm = Finset.univ.filter (fun M ↦ IsStable rU rV adm M) := by rfl

@[simp, grind =]
theorem mem_stableMatchings_iff [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    [DecidableRel adm] (M : Finset (U × V)) :
    M ∈ stableMatchings rU rV adm ↔ IsStable rU rV adm M := by
  rw [stableMatchings_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ M)

end MatchingDefs

/-! ### 2. Score-Based Blocking and Stability Equivalence -/

section ScoreStability

variable {U : Type u} {V : Type v} {α : Type*} {β : Type*} [LinearOrder α] [LinearOrder β]

/-- Score-based blocking pair predicate using score tables `X : U → V → α` and `Y : U → V → β`
(smaller score indicates stronger preference). -/
def IsScoreBlocking (adm : U → V → Prop) (X : U → V → α) (Y : U → V → β)
    (M : Finset (U × V)) (u : U) (v : V) : Prop :=
  adm u v ∧ (u, v) ∉ M ∧
    (∀ v', (u, v') ∈ M → X u v < X u v') ∧ (∀ u', (u', v) ∈ M → Y u v < Y u' v)

@[simp, grind =]
theorem isScoreBlocking_iff (adm : U → V → Prop) (X : U → V → α) (Y : U → V → β)
    (M : Finset (U × V)) (u : U) (v : V) :
    IsScoreBlocking adm X Y M u v ↔ adm u v ∧ (u, v) ∉ M ∧
      (∀ v', (u, v') ∈ M → X u v < X u v') ∧ (∀ u', (u', v) ∈ M → Y u v < Y u' v) := by
  exact Iff.rfl

/-- Score-based stability predicate for score tables `X : U → V → α` and `Y : U → V → β`. -/
def IsScoreStable (adm : U → V → Prop) (X : U → V → α) (Y : U → V → β)
    (M : Finset (U × V)) : Prop :=
  IsMatching M ∧ IsAdmissible adm M ∧ ∀ u v, ¬ IsScoreBlocking adm X Y M u v

theorem isScoreStable_iff (adm : U → V → Prop) (X : U → V → α) (Y : U → V → β)
    (M : Finset (U × V)) :
    IsScoreStable adm X Y M ↔
      IsMatching M ∧ IsAdmissible adm M ∧ ∀ u v, ¬ IsScoreBlocking adm X Y M u v := by
  exact Iff.rfl

/-- Transfer of `IsScoreBlocking` to `IsBlocking` under preference families whose strict
orders agree with `X` and `Y`. -/
theorem isScoreBlocking_iff_isBlocking_of_lt_iff {rU : U → LinearOrder V}
    {rV : V → LinearOrder U} (adm : U → V → Prop) (X : U → V → α) (Y : U → V → β)
    (hX : ∀ u v₁ v₂, (rU u).lt v₁ v₂ ↔ X u v₁ < X u v₂)
    (hY : ∀ v u₁ u₂, (rV v).lt u₁ u₂ ↔ Y u₁ v < Y u₂ v)
    (M : Finset (U × V)) (u : U) (v : V) :
    IsScoreBlocking adm X Y M u v ↔ IsBlocking rU rV adm M u v := by
  simp only [isScoreBlocking_iff, isBlocking_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun v' _ ↦ (hX u v v').symm)
    (forall₂_congr fun u' _ ↦ (hY v u u').symm)

/-- Transfer of `IsScoreStable` to `IsStable` under preference families whose strict orders
agree with `X` and `Y`. -/
theorem isScoreStable_iff_isStable_of_lt_iff {rU : U → LinearOrder V}
    {rV : V → LinearOrder U} (adm : U → V → Prop) (X : U → V → α) (Y : U → V → β)
    (hX : ∀ u v₁ v₂, (rU u).lt v₁ v₂ ↔ X u v₁ < X u v₂)
    (hY : ∀ v u₁ u₂, (rV v).lt u₁ u₂ ↔ Y u₁ v < Y u₂ v) (M : Finset (U × V)) :
    IsScoreStable adm X Y M ↔ IsStable rU rV adm M := by
  rw [isScoreStable_iff, isStable_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun u v ↦
    not_congr (isScoreBlocking_iff_isBlocking_of_lt_iff adm X Y hX hY M u v)

/-- Equivalence between score-based stability and order-based stability when row and column scores
are injective, using the linear orders induced via `Function.Injective.linearOrder`. -/
theorem isScoreStable_iff_isStable (adm : U → V → Prop) (X : U → V → α) (Y : U → V → β)
    (hX : ∀ u, Function.Injective (X u)) (hY : ∀ v, Function.Injective (fun u ↦ Y u v))
    (M : Finset (U × V)) :
    IsScoreStable adm X Y M ↔
      IsStable (fun u ↦ LinearOrder.lift' (X u) (hX u))
        (fun v ↦ LinearOrder.lift' (fun u ↦ Y u v) (hY v)) adm M :=
  isScoreStable_iff_isStable_of_lt_iff adm X Y (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) M

end ScoreStability

/-! ### 3. Sequential Gale–Shapley Algorithm and Termination -/

section GaleShapley

variable {U : Type u} {V : Type v}

/-- State of the sequential men-propose / women-choose deferred-acceptance algorithm. -/
@[ext]
structure ProposalState (U : Type u) (V : Type v) where
  /-- Pairs `(u, v)` for which `u` has already proposed to `v`. -/
  proposed : Finset (U × V)
  /-- Tentative left-side partner currently held by each `v : V`. -/
  held : V → Option U

/-- Initial proposal state with no proposals made and every right-side agent unmatched. -/
def ProposalState.init : ProposalState U V := ⟨∅, fun _ ↦ none⟩

theorem ProposalState.init_def :
    (ProposalState.init : ProposalState U V) = ⟨∅, fun _ ↦ none⟩ := by rfl

@[simp, grind =]
theorem ProposalState.init_proposed :
    (ProposalState.init : ProposalState U V).proposed = ∅ := by rfl

@[simp, grind =]
theorem ProposalState.init_held (v : V) :
    (ProposalState.init : ProposalState U V).held v = none := by rfl

/-- Matching encoded by the `held` assignment of a `ProposalState`. -/
def ProposalState.toMatching [Fintype V] [DecidableEq U] [DecidableEq V]
    (s : ProposalState U V) : Finset (U × V) :=
  (Finset.univ : Finset V).biUnion fun v ↦
    match s.held v with
    | none => ∅
    | some u => {(u, v)}

theorem ProposalState.toMatching_def [Fintype V] [DecidableEq U] [DecidableEq V]
    (s : ProposalState U V) :
    s.toMatching = (Finset.univ : Finset V).biUnion fun v ↦
      match s.held v with
      | none => ∅
      | some u => {(u, v)} := by rfl

@[simp, grind =]
theorem ProposalState.mem_toMatching_iff [Fintype V] [DecidableEq U] [DecidableEq V]
    (s : ProposalState U V) (u : U) (v : V) :
    (u, v) ∈ s.toMatching ↔ s.held v = some u := by
  rw [ProposalState.toMatching_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨v', hv'⟩ ↦ ?_, fun h ↦ ⟨v, by simp [h]⟩⟩
  cases h : s.held v' with
  | none => simp [h] at hv'
  | some u' =>
    simp only [h, Finset.mem_singleton, Prod.mk.injEq] at hv'
    rcases hv' with ⟨rfl, rfl⟩; exact h

/-- Predicate expressing that some unmatched `u : U` has an admissible unproposed partner. -/
def ProposalState.CanPropose (adm : U → V → Prop) (s : ProposalState U V) : Prop :=
  ∃ u : U, (∀ v : V, s.held v ≠ some u) ∧ ∃ v : V, adm u v ∧ (u, v) ∉ s.proposed

theorem ProposalState.canPropose_def (adm : U → V → Prop) (s : ProposalState U V) :
    s.CanPropose adm ↔
      ∃ u : U, (∀ v : V, s.held v ≠ some u) ∧ ∃ v : V, adm u v ∧ (u, v) ∉ s.proposed := by
  exact Iff.rfl

private noncomputable def bestCandidate [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (adm : U → V → Prop) (s : ProposalState U V) (u : U)
    (hu : ∃ v : V, adm u v ∧ (u, v) ∉ s.proposed) : V := by
  classical
  exact @Finset.min' V (rU u)
    (Finset.univ.filter fun v ↦ adm u v ∧ (u, v) ∉ s.proposed) <| by
      obtain ⟨v, hv⟩ := hu; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

private theorem bestCandidate_mem [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (adm : U → V → Prop) (s : ProposalState U V) (u : U)
    (hu : ∃ v : V, adm u v ∧ (u, v) ∉ s.proposed) :
    adm u (bestCandidate rU adm s u hu) ∧
      (u, bestCandidate rU adm s u hu) ∉ s.proposed := by
  classical
  have hmem := @Finset.min'_mem V (rU u)
    (Finset.univ.filter fun v ↦ adm u v ∧ (u, v) ∉ s.proposed)
    (by obtain ⟨v, hv⟩ := hu; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

private theorem bestCandidate_le [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (adm : U → V → Prop) (s : ProposalState U V) (u : U)
    (hu : ∃ v : V, adm u v ∧ (u, v) ∉ s.proposed) {v' : V} (hadm : adm u v')
    (hnot : (u, v') ∉ s.proposed) :
    (rU u).le (bestCandidate rU adm s u hu) v' := by
  classical
  exact @Finset.min'_le V (rU u)
    (Finset.univ.filter fun v ↦ adm u v ∧ (u, v) ∉ s.proposed) v'
    (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hadm, hnot⟩)

/-- One sequential proposal step of the men-propose / women-choose algorithm. -/
noncomputable def proposeStep [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    (s : ProposalState U V) : ProposalState U V := by
  classical
  by_cases h : s.CanPropose adm
  · let u : U := h.choose
    let v : V := bestCandidate rU adm s u h.choose_spec.2
    let held' : V → Option U :=
      match s.held v with
      | none => Function.update s.held v (some u)
      | some u' => if (rV v).lt u u' then Function.update s.held v (some u) else s.held
    exact ⟨insert (u, v) s.proposed, held'⟩
  · exact s

theorem proposeStep_of_not_canPropose [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) {adm : U → V → Prop}
    {s : ProposalState U V} (h : ¬ s.CanPropose adm) :
    proposeStep rU rV adm s = s := by
  classical
  simp [proposeStep, h]

private theorem proposeStep_proposed_of_canPropose [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) {adm : U → V → Prop}
    {s : ProposalState U V} (h : s.CanPropose adm) :
    (proposeStep rU rV adm s).proposed =
      insert (h.choose, bestCandidate rU adm s h.choose h.choose_spec.2) s.proposed := by
  classical
  simp [proposeStep, h]

private theorem proposeStep_held_ne [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) {adm : U → V → Prop}
    {s : ProposalState U V} (h : s.CanPropose adm) {v : V}
    (hv : v ≠ bestCandidate rU adm s h.choose h.choose_spec.2) :
    (proposeStep rU rV adm s).held v = s.held v := by
  classical
  simp only [proposeStep, h, ↓reduceDIte]
  cases s.held (bestCandidate rU adm s h.choose h.choose_spec.2) with
  | none => exact Function.update_of_ne hv _ _
  | some w =>
    dsimp only
    split_ifs
    · exact Function.update_of_ne hv _ _
    · rfl

private theorem proposeStep_held_at_none [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) {adm : U → V → Prop}
    {s : ProposalState U V} (h : s.CanPropose adm)
    (hnone : s.held (bestCandidate rU adm s h.choose h.choose_spec.2) = none) :
    (proposeStep rU rV adm s).held (bestCandidate rU adm s h.choose h.choose_spec.2) =
      some h.choose := by
  classical
  simp only [proposeStep, h, ↓reduceDIte, hnone, Function.update_self]

private theorem proposeStep_held_at_some [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) {adm : U → V → Prop}
    {s : ProposalState U V} (h : s.CanPropose adm) {w : U}
    (hsome : s.held (bestCandidate rU adm s h.choose h.choose_spec.2) = some w) :
    (proposeStep rU rV adm s).held (bestCandidate rU adm s h.choose h.choose_spec.2) =
      if (rV (bestCandidate rU adm s h.choose h.choose_spec.2)).lt h.choose w
      then some h.choose else some w := by
  classical
  simp only [proposeStep, h, ↓reduceDIte, hsome]
  split_ifs <;> simp [hsome, Function.update_self]

theorem proposeStep_proposed_card_lt [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) {adm : U → V → Prop}
    {s : ProposalState U V} (h : s.CanPropose adm) :
    s.proposed.card < (proposeStep rU rV adm s).proposed.card := by
  rw [proposeStep_proposed_of_canPropose rU rV h,
    Finset.card_insert_of_notMem (bestCandidate_mem rU adm s h.choose h.choose_spec.2).2]
  exact Nat.lt_succ_self _

private theorem canPropose_or_card_le_iterate [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop) (n : ℕ) :
    ¬ ((proposeStep rU rV adm)^[n] ProposalState.init).CanPropose adm ∨
      n ≤ ((proposeStep rU rV adm)^[n] ProposalState.init).proposed.card := by
  induction n with
  | zero => exact .inr (Nat.zero_le _)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with hterm | hcard
    · exact .inl (by rwa [proposeStep_of_not_canPropose rU rV hterm])
    · set s := (proposeStep rU rV adm)^[n] ProposalState.init
      by_cases hcan : s.CanPropose adm
      · exact .inr (Nat.succ_le_of_lt
          (lt_of_le_of_lt hcard (proposeStep_proposed_card_lt rU rV hcan)))
      · exact .inl (by rwa [proposeStep_of_not_canPropose rU rV hcan])

theorem not_canPropose_iterate_card_mul [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop) :
    ¬ ((proposeStep rU rV adm)^[Fintype.card U * Fintype.card V]
        ProposalState.init).CanPropose adm := by
  set n := Fintype.card U * Fintype.card V
  rcases canPropose_or_card_le_iterate rU rV adm n with hterm | hcard
  · exact hterm
  · by_contra hcan
    have hlt := proposeStep_proposed_card_lt rU rV hcan
    have hle : (proposeStep rU rV adm ((proposeStep rU rV adm)^[n]
        ProposalState.init)).proposed.card ≤ n := by
      have : Fintype.card (U × V) = n := Fintype.card_prod U V
      rw [← this]; exact Finset.card_le_univ _
    omega

theorem iterate_proposeStep_eq_of_le [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    {n : ℕ} (hn : Fintype.card U * Fintype.card V ≤ n) :
    (proposeStep rU rV adm)^[n] ProposalState.init =
      (proposeStep rU rV adm)^[Fintype.card U * Fintype.card V] ProposalState.init := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [add_comm, Function.iterate_add_apply]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      proposeStep_of_not_canPropose rU rV (not_canPropose_iterate_card_mul rU rV adm)]

/-- Terminal state of the sequential men-propose Gale–Shapley algorithm after
`Fintype.card U * Fintype.card V` steps. -/
noncomputable def galeShapleyState [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop) :
    ProposalState U V :=
  (proposeStep rU rV adm)^[Fintype.card U * Fintype.card V] ProposalState.init

/-- Matching produced by the sequential men-propose Gale–Shapley algorithm. -/
noncomputable def galeShapley [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop) :
    Finset (U × V) :=
  (galeShapleyState rU rV adm).toMatching

theorem galeShapley_def [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop) :
    galeShapley rU rV adm = (galeShapleyState rU rV adm).toMatching := by rfl

private structure ProposalInvariant (rU : U → LinearOrder V) (rV : V → LinearOrder U)
    (adm : U → V → Prop) (s : ProposalState U V) : Prop where
  held_inj : ∀ u v₁ v₂, s.held v₁ = some u → s.held v₂ = some u → v₁ = v₂
  held_mem_proposed : ∀ u v, s.held v = some u → (u, v) ∈ s.proposed
  proposed_adm : ∀ u v, (u, v) ∈ s.proposed → adm u v
  proposed_best : ∀ u v v',
    (u, v) ∈ s.proposed → adm u v' → (rU u).lt v' v → (u, v') ∈ s.proposed
  held_best : ∀ u v,
    (u, v) ∈ s.proposed → s.held v ≠ some u → ∃ u', s.held v = some u' ∧ (rV v).lt u' u

private theorem proposalInvariant_init (rU : U → LinearOrder V) (rV : V → LinearOrder U)
    (adm : U → V → Prop) : ProposalInvariant rU rV adm ProposalState.init := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

private theorem held_step_cases [Fintype V] [DecidableEq U] [DecidableEq V]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {s : ProposalState U V} (h : s.CanPropose adm) {u : U}
    (hu : (proposeStep rU rV adm s).held
      (bestCandidate rU adm s h.choose h.choose_spec.2) = some u) :
    u = h.choose ∨
      s.held (bestCandidate rU adm s h.choose h.choose_spec.2) = some u := by
  cases hcur : s.held (bestCandidate rU adm s h.choose h.choose_spec.2) with
  | none =>
    rw [proposeStep_held_at_none rU rV h hcur] at hu
    exact .inl (Option.some.inj hu).symm
  | some w =>
    rw [proposeStep_held_at_some rU rV h hcur] at hu
    split_ifs at hu
    · exact .inl (Option.some.inj hu).symm
    · exact .inr (by rw [← hu])

private theorem proposalInvariant_proposeStep [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop)
    {s : ProposalState U V} (hs : ProposalInvariant rU rV adm s) :
    ProposalInvariant rU rV adm (proposeStep rU rV adm s) := by
  by_cases hcan : s.CanPropose adm
  · set u₀ := hcan.choose
    have hfree : ∀ v, s.held v ≠ some u₀ := hcan.choose_spec.1
    have hu₀ := hcan.choose_spec.2
    set v₀ := bestCandidate rU adm s u₀ hu₀
    have hv₀_mem := bestCandidate_mem rU adm s u₀ hu₀
    have hprop_eq := proposeStep_proposed_of_canPropose rU rV hcan
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v₁ v₂ hv₁ hv₂
      have hor : ∀ v, (proposeStep rU rV adm s).held v = some u →
          (v = v₀ ∧ u = u₀) ∨ s.held v = some u := by
        intro v hv
        by_cases hvv₀ : v = v₀
        · subst hvv₀
          rcases held_step_cases hcan hv with rfl | h'
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr h'
        · rw [proposeStep_held_ne rU rV hcan hvv₀] at hv; exact .inr hv
      rcases hor v₁ hv₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases hor v₂ hv₂ with ⟨h2, hu2⟩ | h₂
      · exact h2.symm
      · exact absurd h₂ (hfree v₂)
      · subst hu2; exact absurd h₁ (hfree v₁)
      · exact hs.held_inj u v₁ v₂ h₁ h₂
    · intro u v huv
      rw [hprop_eq]
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        rcases held_step_cases hcan huv with rfl | h'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hs.held_mem_proposed u v₀ h')
      · rw [proposeStep_held_ne rU rV hcan hvv₀] at huv
        exact Finset.mem_insert_of_mem (hs.held_mem_proposed u v huv)
    · intro u v huv
      rw [hprop_eq] at huv
      rcases Finset.mem_insert.mp huv with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hv₀_mem.1
      · exact hs.proposed_adm u v hmem
    · intro u v v' huv hadm hlt
      rw [hprop_eq] at huv ⊢
      rcases Finset.mem_insert.mp huv with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        by_contra hnot
        have hnot' : (u₀, v') ∉ s.proposed := fun hm ↦ hnot (Finset.mem_insert_of_mem hm)
        exact absurd hlt
          (let _ := rU u₀; not_lt_of_ge (bestCandidate_le rU adm s u₀ hu₀ hadm hnot'))
      · exact Finset.mem_insert_of_mem (hs.proposed_best u v v' hmem hadm hlt)
    · intro u v huv hne
      rw [hprop_eq] at huv
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        cases hcur : s.held v₀ with
        | none =>
          rw [proposeStep_held_at_none rU rV hcan hcur] at hne ⊢
          rcases Finset.mem_insert.mp huv with heq | hmem
          · exact absurd (Prod.mk.inj heq).1 (fun h ↦ hne (congrArg some h.symm))
          · obtain ⟨u', hu', _⟩ := hs.held_best u v₀ hmem (by rw [hcur]; simp)
            rw [hcur] at hu'; exact absurd hu' (by simp)
        | some w =>
          rw [proposeStep_held_at_some rU rV hcan hcur] at hne ⊢
          have hw_ne : w ≠ u₀ := fun hw ↦ hfree v₀ (hw ▸ hcur)
          split_ifs at hne ⊢ with hlt
          · rcases Finset.mem_insert.mp huv with heq | hmem
            · exact absurd (Prod.mk.inj heq).1 (fun h ↦ hne (congrArg some h.symm))
            · by_cases huw : u = w
              · exact ⟨u₀, rfl, huw ▸ hlt⟩
              · obtain ⟨u', hu', hlt'⟩ :=
                  hs.held_best u v₀ hmem (by rw [hcur]; simp [Ne.symm huw])
                rw [hcur] at hu'
                exact ⟨u₀, rfl, let _ := rV v₀; lt_trans hlt (Option.some.inj hu'.symm ▸ hlt')⟩
          · have hlt_w : (rV v₀).lt w u₀ :=
              let _ := rV v₀; lt_of_le_of_ne (le_of_not_gt hlt) hw_ne
            rcases Finset.mem_insert.mp huv with heq | hmem
            · exact ⟨w, rfl, (Prod.mk.inj heq).1 ▸ hlt_w⟩
            · rw [← hcur]; exact hs.held_best u v₀ hmem (by rw [hcur]; exact hne)
      · rw [proposeStep_held_ne rU rV hcan hvv₀] at hne ⊢
        rcases Finset.mem_insert.mp huv with heq | hmem
        · exact absurd (Prod.mk.inj heq).2 hvv₀
        · exact hs.held_best u v hmem hne
  · rwa [proposeStep_of_not_canPropose rU rV hcan]

private theorem proposalInvariant_iterate [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop) (n : ℕ) :
    ProposalInvariant rU rV adm ((proposeStep rU rV adm)^[n] ProposalState.init) := by
  induction n with
  | zero => exact proposalInvariant_init rU rV adm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact proposalInvariant_proposeStep rU rV adm ih

private theorem stable_not_rejected_step [Fintype V] [DecidableEq U] [DecidableEq V]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {M : Finset (U × V)} (hM : IsStable rU rV adm M) {s : ProposalState U V}
    (hs : ProposalInvariant rU rV adm s)
    (hrej : ∀ u v, (u, v) ∈ s.proposed → s.held v ≠ some u → (u, v) ∉ M) :
    ∀ u v, (u, v) ∈ (proposeStep rU rV adm s).proposed →
      (proposeStep rU rV adm s).held v ≠ some u → (u, v) ∉ M := by
  intro u v huv hne huvM
  by_cases hcan : s.CanPropose adm
  · set u₀ := hcan.choose
    have hfree : ∀ v, s.held v ≠ some u₀ := hcan.choose_spec.1
    have hu₀ := hcan.choose_spec.2
    set v₀ := bestCandidate rU adm s u₀ hu₀
    have hv₀_mem := bestCandidate_mem rU adm s u₀ hu₀
    rw [proposeStep_proposed_of_canPropose rU rV hcan] at huv
    have hM_match := (isMatching_iff M).mp ((isStable_iff rU rV adm M).mp hM).1
    have hM_adm := (isAdmissible_iff adm M).mp ((isStable_iff rU rV adm M).mp hM).2.1
    have hM_noblock := ((isStable_iff rU rV adm M).mp hM).2.2
    by_cases hvv₀ : v = v₀
    · subst hvv₀
      rcases Finset.mem_insert.mp huv with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, _⟩
        cases hcur : s.held v₀ with
        | none => rw [proposeStep_held_at_none rU rV hcan hcur] at hne; exact hne rfl
        | some w =>
          rw [proposeStep_held_at_some rU rV hcan hcur] at hne
          split_ifs at hne with hlt
          · exact hne rfl
          · have hw_ne : w ≠ u₀ := fun hw ↦ hfree v₀ (hw ▸ hcur)
            refine hM_noblock w v₀ ((isBlocking_iff rU rV adm M w v₀).mpr
              ⟨hs.proposed_adm w v₀ (hs.held_mem_proposed w v₀ hcur),
                fun hwM ↦ hw_ne (hM_match.2 w u₀ v₀ hwM huvM), fun v' hv' ↦ ?_, fun u' hu' ↦ ?_⟩)
            · have hv'_ne : v' ≠ v₀ := fun hv'eq ↦
                hw_ne (hM_match.2 w u₀ v₀ (hv'eq ▸ hv') huvM)
              have hnot_prop : (w, v') ∉ s.proposed := fun hprop ↦
                hrej w v' hprop (fun hheld ↦ hv'_ne (hs.held_inj w v' v₀ hheld hcur)) hv'
              have hle_w : (rU w).le v₀ v' := by
                by_contra hlt'
                exact hnot_prop (hs.proposed_best w v₀ v' (hs.held_mem_proposed w v₀ hcur)
                  (hM_adm w v' hv') (let _ := rU w; lt_of_not_ge hlt'))
              exact let _ := rU w; lt_of_le_of_ne hle_w hv'_ne.symm
            · rw [hM_match.2 u' u₀ v₀ hu' huvM]
              exact let _ := rV v₀; lt_of_le_of_ne (le_of_not_gt hlt) hw_ne
      · by_cases hheld_u : s.held v₀ = some u
        · rw [proposeStep_held_at_some rU rV hcan hheld_u] at hne
          split_ifs at hne with hlt
          · have hu₀_ne : u₀ ≠ u := fun h ↦ hfree v₀ (h ▸ hheld_u)
            refine hM_noblock u₀ v₀ ((isBlocking_iff rU rV adm M u₀ v₀).mpr
              ⟨hv₀_mem.1, fun hu₀M ↦ hu₀_ne (hM_match.2 u₀ u v₀ hu₀M huvM),
                fun v' hv' ↦ ?_, fun u' hu' ↦ ?_⟩)
            · have hv'_ne : v' ≠ v₀ := fun hv'eq ↦
                hu₀_ne (hM_match.2 u₀ u v₀ (hv'eq ▸ hv') huvM)
              have hnot_prop : (u₀, v') ∉ s.proposed :=
                fun hprop ↦ hrej u₀ v' hprop (hfree v') hv'
              exact let _ := rU u₀; lt_of_le_of_ne
                (bestCandidate_le rU adm s u₀ hu₀ (hM_adm u₀ v' hv') hnot_prop) hv'_ne.symm
            · rw [hM_match.2 u' u v₀ hu' huvM]; exact hlt
          · exact hne rfl
        · exact hrej u v₀ hmem hheld_u huvM
    · rw [proposeStep_held_ne rU rV hcan hvv₀] at hne
      rcases Finset.mem_insert.mp huv with heq | hmem
      · exact absurd (Prod.mk.inj heq).2 hvv₀
      · exact hrej u v hmem hne huvM
  · rw [proposeStep_of_not_canPropose rU rV hcan] at huv hne
    exact hrej u v huv hne huvM

private theorem stable_not_rejected_iterate [Fintype V] [DecidableEq U] [DecidableEq V]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {M : Finset (U × V)} (hM : IsStable rU rV adm M) (n : ℕ) :
    ∀ u v, (u, v) ∈ ((proposeStep rU rV adm)^[n] ProposalState.init).proposed →
      ((proposeStep rU rV adm)^[n] ProposalState.init).held v ≠ some u → (u, v) ∉ M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact stable_not_rejected_step hM (proposalInvariant_iterate rU rV adm n) ih

/-- The matching produced by `galeShapley` is always stable. -/
theorem isStable_galeShapley [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop) :
    IsStable rU rV adm (galeShapley rU rV adm) := by
  rw [galeShapley_def, isStable_iff]
  set s := galeShapleyState rU rV adm
  have hinv := proposalInvariant_iterate rU rV adm (Fintype.card U * Fintype.card V)
  have hterm : ¬ s.CanPropose adm := not_canPropose_iterate_card_mul rU rV adm
  refine ⟨?_, ?_, ?_⟩
  · rw [isMatching_iff]
    refine ⟨fun u v₁ v₂ hv₁ hv₂ ↦ ?_, fun u₁ u₂ v hu₁ hu₂ ↦ ?_⟩
    · rw [ProposalState.mem_toMatching_iff] at hv₁ hv₂
      exact hinv.held_inj u v₁ v₂ hv₁ hv₂
    · rw [ProposalState.mem_toMatching_iff] at hu₁ hu₂
      exact Option.some.inj (hu₁.symm.trans hu₂)
  · rw [isAdmissible_iff]
    intro u v huv
    rw [ProposalState.mem_toMatching_iff] at huv
    exact hinv.proposed_adm u v (hinv.held_mem_proposed u v huv)
  · intro u v hblock
    rw [isBlocking_iff] at hblock
    rcases hblock with ⟨hadm, hnotmem, hltU, hltV⟩
    rw [ProposalState.mem_toMatching_iff] at hnotmem
    by_cases hprop : (u, v) ∈ s.proposed
    · obtain ⟨u', hu', hlt⟩ := hinv.held_best u v hprop hnotmem
      have hmem' : (u', v) ∈ s.toMatching := (ProposalState.mem_toMatching_iff s u' v).mpr hu'
      exact let _ := rV v; lt_asymm hlt (hltV u' hmem')
    · by_cases hfree : ∀ v', s.held v' ≠ some u
      · exact hterm ⟨u, hfree, v, hadm, hprop⟩
      · push Not at hfree
        obtain ⟨v', hv'⟩ := hfree
        have hmem' : (u, v') ∈ s.toMatching := (ProposalState.mem_toMatching_iff s u v').mpr hv'
        exact hprop (hinv.proposed_best u v' v (hinv.held_mem_proposed u v' hv') hadm
          (hltU v' hmem'))

/-- Every finite stable matching instance admits at least one stable matching. -/
theorem stableMatchings_nonempty [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (rU : U → LinearOrder V) (rV : V → LinearOrder U) (adm : U → V → Prop) [DecidableRel adm] :
    (stableMatchings rU rV adm).Nonempty :=
  ⟨galeShapley rU rV adm,
    (mem_stableMatchings_iff rU rV adm _).mpr (isStable_galeShapley rU rV adm)⟩

end GaleShapley

/-! ### 4. Optimality, Pessimality, and the Rural Hospitals Theorem -/

section RuralHospitals

variable {U : Type u} {V : Type v}

/-- Left-side optimality of `galeShapley`: every left-side agent matched in any stable matching `M`
is also matched in `galeShapley` to a partner at least as preferred. -/
theorem galeShapley_left_optimal [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {M : Finset (U × V)} (hM : IsStable rU rV adm M) {u : U} {v : V} (huv : (u, v) ∈ M) :
    ∃ v₀, (u, v₀) ∈ galeShapley rU rV adm ∧ (rU u).le v₀ v := by
  set s := galeShapleyState rU rV adm
  have hinv := proposalInvariant_iterate rU rV adm (Fintype.card U * Fintype.card V)
  have hterm : ¬ s.CanPropose adm := not_canPropose_iterate_card_mul rU rV adm
  have hrej := stable_not_rejected_iterate hM (Fintype.card U * Fintype.card V)
  have hadm : adm u v :=
    (isAdmissible_iff adm M).mp ((isStable_iff rU rV adm M).mp hM).2.1 u v huv
  have hmatched : ∃ v₀, s.held v₀ = some u := by
    by_contra hfree; push Not at hfree
    exact hterm ⟨u, hfree, v, hadm, fun hprop ↦ hrej u v hprop (hfree v) huv⟩
  obtain ⟨v₀, hv₀⟩ := hmatched
  refine ⟨v₀, (ProposalState.mem_toMatching_iff s u v₀).mpr hv₀, ?_⟩
  by_contra hlt
  have hlt' : (rU u).lt v v₀ := let _ := rU u; lt_of_not_ge hlt
  have hprop_v : (u, v) ∈ s.proposed :=
    hinv.proposed_best u v₀ v (hinv.held_mem_proposed u v₀ hv₀) hadm hlt'
  have hne_v : s.held v ≠ some u := fun hv ↦
    let _ := rU u; lt_irrefl v ((hinv.held_inj u v v₀ hv hv₀) ▸ hlt')
  exact hrej u v hprop_v hne_v huv

private theorem matchedLeft_subset_galeShapley [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {M : Finset (U × V)} (hM : IsStable rU rV adm M) :
    matchedLeft M ⊆ matchedLeft (galeShapley rU rV adm) := by
  intro u hu
  obtain ⟨v, hv⟩ := (mem_matchedLeft_iff M u).mp hu
  obtain ⟨v₀, hv₀, _⟩ := galeShapley_left_optimal hM hv
  exact (mem_matchedLeft_iff _ u).mpr ⟨v₀, hv₀⟩

private theorem matchedRight_galeShapley_subset [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {M : Finset (U × V)} (hM : IsStable rU rV adm M) :
    matchedRight (galeShapley rU rV adm) ⊆ matchedRight M := by
  intro v hv
  obtain ⟨u₀, hu₀⟩ := (mem_matchedRight_iff _ v).mp hv
  by_contra hnot
  rw [mem_matchedRight_iff] at hnot; push Not at hnot
  have hGS := isStable_galeShapley rU rV adm
  have hadm : adm u₀ v :=
    (isAdmissible_iff adm _).mp ((isStable_iff rU rV adm _).mp hGS).2.1 u₀ v hu₀
  refine ((isStable_iff rU rV adm M).mp hM).2.2 u₀ v ((isBlocking_iff rU rV adm M u₀ v).mpr
    ⟨hadm, hnot u₀, fun v' hv' ↦ ?_, fun u' hu' ↦ absurd hu' (hnot u')⟩)
  obtain ⟨v₁, hv₁, hle⟩ := galeShapley_left_optimal hM hv'
  have hv₁_eq : v₁ = v :=
    ((isMatching_iff _).mp ((isStable_iff rU rV adm _).mp hGS).1).1 u₀ v₁ v hv₁ hu₀
  exact let _ := rU u₀; lt_of_le_of_ne (hv₁_eq ▸ hle) (fun heq ↦ hnot u₀ (heq ▸ hv'))

/-- Rural Hospitals Theorem (left-side invariance): every stable matching matches the exact same
subset of left-side agents. -/
theorem matchedLeft_eq_of_isStable [Finite U] [Finite V] [DecidableEq U]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {M₁ M₂ : Finset (U × V)} (h₁ : IsStable rU rV adm M₁) (h₂ : IsStable rU rV adm M₂) :
    matchedLeft M₁ = matchedLeft M₂ := by
  classical
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  have hGS := isStable_galeShapley rU rV adm
  have h_eq : ∀ {M : Finset (U × V)}, IsStable rU rV adm M →
      matchedLeft M = matchedLeft (galeShapley rU rV adm) := fun hM ↦ by
    refine Finset.eq_of_subset_of_card_le (matchedLeft_subset_galeShapley hM) ?_
    rw [matchedLeft_card ((isStable_iff rU rV adm _).mp hGS).1,
      matchedLeft_card ((isStable_iff rU rV adm _).mp hM).1,
      ← matchedRight_card ((isStable_iff rU rV adm _).mp hGS).1,
      ← matchedRight_card ((isStable_iff rU rV adm _).mp hM).1]
    exact Finset.card_le_card (matchedRight_galeShapley_subset hM)
  exact (h_eq h₁).trans (h_eq h₂).symm

/-- Rural Hospitals Theorem (right-side invariance): every stable matching matches the exact same
subset of right-side agents. -/
theorem matchedRight_eq_of_isStable [Finite U] [Finite V] [DecidableEq V]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {M₁ M₂ : Finset (U × V)} (h₁ : IsStable rU rV adm M₁) (h₂ : IsStable rU rV adm M₂) :
    matchedRight M₁ = matchedRight M₂ := by
  classical
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  have hGS := isStable_galeShapley rU rV adm
  have h_eq : ∀ {M : Finset (U × V)}, IsStable rU rV adm M →
      matchedRight (galeShapley rU rV adm) = matchedRight M := fun hM ↦ by
    refine Finset.eq_of_subset_of_card_le (matchedRight_galeShapley_subset hM) ?_
    rw [matchedRight_card ((isStable_iff rU rV adm _).mp hM).1,
      matchedRight_card ((isStable_iff rU rV adm _).mp hGS).1,
      ← matchedLeft_card ((isStable_iff rU rV adm _).mp hM).1,
      ← matchedLeft_card ((isStable_iff rU rV adm _).mp hGS).1]
    exact Finset.card_le_card (matchedLeft_subset_galeShapley hM)
  exact (h_eq h₁).symm.trans (h_eq h₂)

/-- Rural Hospitals Theorem (cardinality invariance): all stable matchings have the same
cardinality. -/
theorem card_eq_of_isStable [Finite U] [Finite V]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {M₁ M₂ : Finset (U × V)} (h₁ : IsStable rU rV adm M₁) (h₂ : IsStable rU rV adm M₂) :
    M₁.card = M₂.card := by
  classical
  rw [← matchedLeft_card ((isStable_iff rU rV adm M₁).mp h₁).1,
    ← matchedLeft_card ((isStable_iff rU rV adm M₂).mp h₂).1, matchedLeft_eq_of_isStable h₁ h₂]

/-- Right-side pessimality of `galeShapley`: every right-side agent matched to `u₀` in
`galeShapley` is matched in any stable matching `M` to a partner at least as preferred. -/
theorem galeShapley_right_pessimal [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop}
    {M : Finset (U × V)} (hM : IsStable rU rV adm M)
    {u₀ : U} {v : V} (hu₀ : (u₀, v) ∈ galeShapley rU rV adm) :
    ∃ u, (u, v) ∈ M ∧ (rV v).le u u₀ := by
  have hGS := isStable_galeShapley rU rV adm
  have hv_mem : v ∈ matchedRight M := by
    rw [← matchedRight_eq_of_isStable hGS hM, mem_matchedRight_iff]; exact ⟨u₀, hu₀⟩
  obtain ⟨u, hu⟩ := (mem_matchedRight_iff M v).mp hv_mem
  refine ⟨u, hu, ?_⟩
  by_contra hlt
  have hlt' : (rV v).lt u₀ u := let _ := rV v; lt_of_not_ge hlt
  have hu₀_ne : u₀ ≠ u := let _ := rV v; ne_of_lt hlt'
  have hadm : adm u₀ v :=
    (isAdmissible_iff adm _).mp ((isStable_iff rU rV adm _).mp hGS).2.1 u₀ v hu₀
  have hnotmem : (u₀, v) ∉ M := fun hmem ↦
    hu₀_ne (((isMatching_iff M).mp ((isStable_iff rU rV adm M).mp hM).1).2 u₀ u v hmem hu)
  refine ((isStable_iff rU rV adm M).mp hM).2.2 u₀ v ((isBlocking_iff rU rV adm M u₀ v).mpr
    ⟨hadm, hnotmem, fun v' hv' ↦ ?_, fun u' hu' ↦ ?_⟩)
  · obtain ⟨v₁, hv₁, hle⟩ := galeShapley_left_optimal hM hv'
    have hv₁_eq : v₁ = v :=
      ((isMatching_iff _).mp ((isStable_iff rU rV adm _).mp hGS).1).1 u₀ v₁ v hv₁ hu₀
    exact let _ := rU u₀; lt_of_le_of_ne (hv₁_eq ▸ hle) (fun heq ↦ hnotmem (heq ▸ hv'))
  · rw [((isMatching_iff M).mp ((isStable_iff rU rV adm M).mp hM).1).2 u' u v hu' hu]; exact hlt'

end RuralHospitals

/-! ### 5. Total Rank and Matched-Partner Filtering -/

section TotalRank

variable {U : Type u} {V : Type v}

/-- Sum of 1-based preference ranks achieved by left-side partners matched in `M`. -/
def totalRankLeft [Fintype V] (rU : U → LinearOrder V) (adm : U → V → Prop)
    [DecidableRel adm] (M : Finset (U × V)) : ℕ :=
  M.card + ∑ e ∈ M,
    let _ := (rU e.1).toDecidableLT
    (Finset.univ.filter fun v ↦ adm e.1 v ∧ (rU e.1).lt v e.2).card

theorem totalRankLeft_def [Fintype V] (rU : U → LinearOrder V) (adm : U → V → Prop)
    [DecidableRel adm] (M : Finset (U × V)) :
    totalRankLeft rU adm M = M.card + ∑ e ∈ M,
      let _ := (rU e.1).toDecidableLT
      (Finset.univ.filter fun v ↦ adm e.1 v ∧ (rU e.1).lt v e.2).card := by rfl

@[simp]
theorem totalRankLeft_empty [Fintype V] (rU : U → LinearOrder V) (adm : U → V → Prop)
    [DecidableRel adm] : totalRankLeft rU adm (∅ : Finset (U × V)) = 0 := by
  simp [totalRankLeft_def]

/-- Sum of 1-based preference ranks achieved by right-side partners matched in `M`. -/
def totalRankRight [Fintype U] (rV : V → LinearOrder U) (adm : U → V → Prop)
    [DecidableRel adm] (M : Finset (U × V)) : ℕ :=
  M.card + ∑ e ∈ M,
    let _ := (rV e.2).toDecidableLT
    (Finset.univ.filter fun u ↦ adm u e.2 ∧ (rV e.2).lt u e.1).card

theorem totalRankRight_def [Fintype U] (rV : V → LinearOrder U) (adm : U → V → Prop)
    [DecidableRel adm] (M : Finset (U × V)) :
    totalRankRight rV adm M = M.card + ∑ e ∈ M,
      let _ := (rV e.2).toDecidableLT
      (Finset.univ.filter fun u ↦ adm u e.2 ∧ (rV e.2).lt u e.1).card := by rfl

@[simp]
theorem totalRankRight_empty [Fintype U] (rV : V → LinearOrder U) (adm : U → V → Prop)
    [DecidableRel adm] : totalRankRight rV adm (∅ : Finset (U × V)) = 0 := by
  simp [totalRankRight_def]

/-- Under a stable matching `M`, every admissible `v` strictly preferred by a matched `u` over its
partner belongs to `matchedRight M`. -/
theorem mem_matchedRight_of_isStable_lt [DecidableEq V] {rU : U → LinearOrder V}
    {rV : V → LinearOrder U} {adm : U → V → Prop} {M : Finset (U × V)}
    (hM : IsStable rU rV adm M) {u : U} {v₀ v : V} (huv₀ : (u, v₀) ∈ M)
    (hadm : adm u v) (hlt : (rU u).lt v v₀) : v ∈ matchedRight M := by
  by_contra hnot
  rw [mem_matchedRight_iff] at hnot; push Not at hnot
  refine ((isStable_iff rU rV adm M).mp hM).2.2 u v ((isBlocking_iff rU rV adm M u v).mpr
    ⟨hadm, hnot u, fun v' hv' ↦ ?_, fun u' hu' ↦ absurd hu' (hnot u')⟩)
  rw [((isMatching_iff M).mp ((isStable_iff rU rV adm M).mp hM).1).1 u v' v₀ hv' huv₀]; exact hlt

/-- Under a stable matching `M`, every admissible `u` strictly preferred by a matched `v` over its
partner belongs to `matchedLeft M`. -/
theorem mem_matchedLeft_of_isStable_lt [DecidableEq U] {rU : U → LinearOrder V}
    {rV : V → LinearOrder U} {adm : U → V → Prop} {M : Finset (U × V)}
    (hM : IsStable rU rV adm M) {u₀ u : U} {v : V} (hu₀v : (u₀, v) ∈ M)
    (hadm : adm u v) (hlt : (rV v).lt u u₀) : u ∈ matchedLeft M := by
  by_contra hnot
  rw [mem_matchedLeft_iff] at hnot; push Not at hnot
  refine ((isStable_iff rU rV adm M).mp hM).2.2 u v ((isBlocking_iff rU rV adm M u v).mpr
    ⟨hadm, hnot v, fun v' hv' ↦ absurd hv' (hnot v'), fun u' hu' ↦ ?_⟩)
  rw [((isMatching_iff M).mp ((isStable_iff rU rV adm M).mp hM).1).2 u' u₀ v hu' hu₀v]; exact hlt

/-- Under a stable matching `M`, restricting `totalRankLeft` to `v ∈ matchedRight M` gives the
same count. -/
theorem totalRankLeft_eq_matchedRight [Fintype V] [DecidableEq V] {rU : U → LinearOrder V}
    {rV : V → LinearOrder U} {adm : U → V → Prop} [DecidableRel adm]
    {M : Finset (U × V)} (hM : IsStable rU rV adm M) :
    totalRankLeft rU adm M = M.card + ∑ e ∈ M,
      let _ := (rU e.1).toDecidableLT
      ((matchedRight M).filter fun v ↦ adm e.1 v ∧ (rU e.1).lt v e.2).card := by
  rw [totalRankLeft_def]
  refine congrArg (M.card + ·) (Finset.sum_congr rfl fun e he ↦ congrArg Finset.card ?_)
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hadm, hlt⟩ ↦ ⟨mem_matchedRight_of_isStable_lt hM he hadm hlt, hadm, hlt⟩,
    fun ⟨_, hadm, hlt⟩ ↦ ⟨hadm, hlt⟩⟩

/-- Under a stable matching `M`, restricting `totalRankRight` to `u ∈ matchedLeft M` gives the
same count. -/
theorem totalRankRight_eq_matchedLeft [Fintype U] [DecidableEq U] {rU : U → LinearOrder V}
    {rV : V → LinearOrder U} {adm : U → V → Prop} [DecidableRel adm]
    {M : Finset (U × V)} (hM : IsStable rU rV adm M) :
    totalRankRight rV adm M = M.card + ∑ e ∈ M,
      let _ := (rV e.2).toDecidableLT
      ((matchedLeft M).filter fun u ↦ adm u e.2 ∧ (rV e.2).lt u e.1).card := by
  rw [totalRankRight_def]
  refine congrArg (M.card + ·) (Finset.sum_congr rfl fun e he ↦ congrArg Finset.card ?_)
  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hadm, hlt⟩ ↦ ⟨mem_matchedLeft_of_isStable_lt hM he hadm hlt, hadm, hlt⟩,
    fun ⟨_, hadm, hlt⟩ ↦ ⟨hadm, hlt⟩⟩

private theorem sum_matching_le_of_left [DecidableEq U] {M₁ M₂ : Finset (U × V)}
    (h₁ : IsMatching M₁) (h₂ : IsMatching M₂) (hL : matchedLeft M₁ = matchedLeft M₂)
    (f : U → V → ℕ) (hle : ∀ u v₁ v₂, (u, v₁) ∈ M₁ → (u, v₂) ∈ M₂ → f u v₁ ≤ f u v₂) :
    ∑ e ∈ M₁, f e.1 e.2 ≤ ∑ e ∈ M₂, f e.1 e.2 := by
  classical
  let g : Finset (U × V) → U → ℕ := fun M u ↦
    if h : ∃ v, (u, v) ∈ M then f u h.choose else 0
  have hsum : ∀ {M : Finset (U × V)}, IsMatching M →
      ∑ e ∈ M, f e.1 e.2 = ∑ u ∈ matchedLeft M, g M u := fun {M} hM ↦ by
    rw [matchedLeft_def, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hex : ∃ v, (e.1, v) ∈ M := ⟨e.2, he⟩
      have hv : hex.choose = e.2 := ((isMatching_iff M).mp hM).1 e.1 _ e.2 hex.choose_spec he
      dsimp only [g]; split_ifs
      rw [hv]
    · intro e₁ he₁ e₂ he₂ heq
      exact Prod.ext heq (((isMatching_iff M).mp hM).1 e₁.1 e₁.2 e₂.2 he₁ (heq ▸ he₂))
  rw [hsum h₁, hsum h₂, hL]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hex₁ : ∃ v, (u, v) ∈ M₁ := (mem_matchedLeft_iff M₁ u).mp (hL ▸ hu)
  have hex₂ : ∃ v, (u, v) ∈ M₂ := (mem_matchedLeft_iff M₂ u).mp hu
  dsimp only [g]; split_ifs
  exact hle u _ _ hex₁.choose_spec hex₂.choose_spec

private theorem sum_matching_le_of_right [DecidableEq V] {M₁ M₂ : Finset (U × V)}
    (h₁ : IsMatching M₁) (h₂ : IsMatching M₂) (hR : matchedRight M₁ = matchedRight M₂)
    (f : U → V → ℕ) (hle : ∀ u₁ u₂ v, (u₁, v) ∈ M₁ → (u₂, v) ∈ M₂ → f u₁ v ≤ f u₂ v) :
    ∑ e ∈ M₁, f e.1 e.2 ≤ ∑ e ∈ M₂, f e.1 e.2 := by
  classical
  let g : Finset (U × V) → V → ℕ := fun M v ↦
    if h : ∃ u, (u, v) ∈ M then f h.choose v else 0
  have hsum : ∀ {M : Finset (U × V)}, IsMatching M →
      ∑ e ∈ M, f e.1 e.2 = ∑ v ∈ matchedRight M, g M v := fun {M} hM ↦ by
    rw [matchedRight_def, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hex : ∃ u, (u, e.2) ∈ M := ⟨e.1, he⟩
      have hu : hex.choose = e.1 := ((isMatching_iff M).mp hM).2 _ e.1 e.2 hex.choose_spec he
      dsimp only [g]; split_ifs
      rw [hu]
    · intro e₁ he₁ e₂ he₂ heq
      exact Prod.ext (((isMatching_iff M).mp hM).2 e₁.1 e₂.1 e₁.2 he₁ (heq ▸ he₂)) heq
  rw [hsum h₁, hsum h₂, hR]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have hex₁ : ∃ u, (u, v) ∈ M₁ := (mem_matchedRight_iff M₁ v).mp (hR ▸ hv)
  have hex₂ : ∃ u, (u, v) ∈ M₂ := (mem_matchedRight_iff M₂ v).mp hv
  dsimp only [g]; split_ifs
  exact hle _ _ v hex₁.choose_spec hex₂.choose_spec

/-- `galeShapley` minimizes `totalRankLeft` over all stable matchings. -/
theorem totalRankLeft_galeShapley_le [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop} [DecidableRel adm]
    {M : Finset (U × V)} (hM : IsStable rU rV adm M) :
    totalRankLeft rU adm (galeShapley rU rV adm) ≤ totalRankLeft rU adm M := by
  have hGS := isStable_galeShapley rU rV adm
  rw [totalRankLeft_def, totalRankLeft_def, card_eq_of_isStable hGS hM]
  refine Nat.add_le_add_left (sum_matching_le_of_left ((isStable_iff rU rV adm _).mp hGS).1
    ((isStable_iff rU rV adm M).mp hM).1 (matchedLeft_eq_of_isStable hGS hM)
    (fun u v ↦ let _ := (rU u).toDecidableLT;
      (Finset.univ.filter fun w ↦ adm u w ∧ (rU u).lt w v).card)
    fun u v₀ v hv₀ hv ↦ ?_) M.card
  obtain ⟨v₁, hv₁, hle⟩ := galeShapley_left_optimal hM hv
  have hv₁_eq : v₁ = v₀ :=
    ((isMatching_iff _).mp ((isStable_iff rU rV adm _).mp hGS).1).1 u v₁ v₀ hv₁ hv₀
  refine Finset.card_le_card fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact ⟨hw.1, let _ := rU u; lt_of_lt_of_le hw.2 (hv₁_eq ▸ hle)⟩

/-- `galeShapley` maximizes `totalRankRight` over all stable matchings. -/
theorem totalRankRight_le_galeShapley [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {rU : U → LinearOrder V} {rV : V → LinearOrder U} {adm : U → V → Prop} [DecidableRel adm]
    {M : Finset (U × V)} (hM : IsStable rU rV adm M) :
    totalRankRight rV adm M ≤ totalRankRight rV adm (galeShapley rU rV adm) := by
  have hGS := isStable_galeShapley rU rV adm
  rw [totalRankRight_def, totalRankRight_def, card_eq_of_isStable hM hGS]
  refine Nat.add_le_add_left (sum_matching_le_of_right ((isStable_iff rU rV adm M).mp hM).1
    ((isStable_iff rU rV adm _).mp hGS).1 (matchedRight_eq_of_isStable hM hGS)
    (fun u v ↦ let _ := (rV v).toDecidableLT;
      (Finset.univ.filter fun w ↦ adm w v ∧ (rV v).lt w u).card)
    fun u u₀ v hu hu₀ ↦ ?_) (galeShapley rU rV adm).card
  obtain ⟨u₁, hu₁, hle⟩ := galeShapley_right_pessimal hM hu₀
  have hu₁_eq : u₁ = u :=
    ((isMatching_iff M).mp ((isStable_iff rU rV adm M).mp hM).1).2 u₁ u v hu₁ hu
  refine Finset.card_le_card fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact ⟨hw.1, let _ := rV v; lt_of_lt_of_le hw.2 (hu₁_eq ▸ hle)⟩

end TotalRank

/-! ### 6. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Partial stable matching witness on `Fin 3 × Fin 3`: under admissibility `u = 0 ↔ v ≠ 0` and
standard `Fin 3` preference orders, every admissible matching has cardinality at most `2` (no
complete matching exists), `{(0, 1), (1, 0)}` is stable, and `(galeShapley rU rV adm).card = 2`. -/
example :
    let rU : Fin 3 → LinearOrder (Fin 3) := fun _ ↦ inferInstance
    let rV : Fin 3 → LinearOrder (Fin 3) := fun _ ↦ inferInstance
    let adm : Fin 3 → Fin 3 → Prop := fun u v ↦ (u = 0 ↔ v ≠ 0)
    let M₀ : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0)}
    (∀ M : Finset (Fin 3 × Fin 3), IsMatching M → IsAdmissible adm M → M.card ≤ 2) ∧
      IsStable rU rV adm M₀ ∧ (galeShapley rU rV adm).card = 2 := by
  let rU : Fin 3 → LinearOrder (Fin 3) := fun _ ↦ inferInstance
  let rV : Fin 3 → LinearOrder (Fin 3) := fun _ ↦ inferInstance
  let adm : Fin 3 → Fin 3 → Prop := fun u v ↦ (u = 0 ↔ v ≠ 0)
  let M₀ : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0)}
  have hM₀ : IsStable rU rV adm M₀ := by
    refine (isStable_iff rU rV adm M₀).mpr ⟨by decide, by decide, fun u v hblock ↦ ?_⟩
    rw [isBlocking_iff] at hblock
    fin_cases u <;> fin_cases v <;> simp [M₀, adm, rU, rV] at hblock
  refine ⟨?_, hM₀, ?_⟩
  · intro M hM hadm
    have hsub : M ⊆ (M.filter fun e ↦ e.1 = 0) ∪ (M.filter fun e ↦ e.2 = 0) := by
      intro e he
      have hadme := (isAdmissible_iff adm M).mp hadm e.1 e.2 he
      by_cases h0 : e.1 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h0⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨he, by_contra fun hv0 ↦ h0 (hadme.mpr hv0)⟩)
    have hcard₁ : (M.filter fun e ↦ e.1 = 0).card ≤ 1 :=
      Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
        rw [Finset.mem_filter] at he₁ he₂
        exact Prod.ext (he₁.2.trans he₂.2.symm)
          (((isMatching_def M).mp hM).1 e₁ he₁.1 e₂ he₂.1 (he₁.2.trans he₂.2.symm))
    have hcard₂ : (M.filter fun e ↦ e.2 = 0).card ≤ 1 :=
      Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
        rw [Finset.mem_filter] at he₁ he₂
        exact Prod.ext (((isMatching_def M).mp hM).2 e₁ he₁.1 e₂ he₂.1 (he₁.2.trans he₂.2.symm))
          (he₁.2.trans he₂.2.symm)
    calc M.card ≤ ((M.filter fun e ↦ e.1 = 0) ∪ (M.filter fun e ↦ e.2 = 0)).card :=
          Finset.card_le_card hsub
      _ ≤ (M.filter fun e ↦ e.1 = 0).card + (M.filter fun e ↦ e.2 = 0).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hcard₁ hcard₂
  · rw [card_eq_of_isStable (isStable_galeShapley rU rV adm) hM₀]
    simp [M₀]

/-- Multi-matching witness on `Fin 2 × Fin 2` with two distinct stable matchings illustrating
score equivalence, strict left-optimality and right-pessimality of `galeShapley`, and Rural
Hospitals invariance. -/
example :
    let adm : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
    let X : Fin 2 → Fin 2 → ℕ := fun u v ↦ if u = v then 0 else 1
    let Y : Fin 2 → Fin 2 → ℕ := fun u v ↦ if u = v then 1 else 0
    let hX : ∀ u, Function.Injective (X u) := fun u v₁ v₂ h ↦ by
      fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> simp_all [X]
    let hY : ∀ v, Function.Injective (fun u ↦ Y u v) := fun v u₁ u₂ h ↦ by
      fin_cases v <;> fin_cases u₁ <;> fin_cases u₂ <;> simp_all [Y]
    let rU : Fin 2 → LinearOrder (Fin 2) := fun u ↦ LinearOrder.lift' (X u) (hX u)
    let rV : Fin 2 → LinearOrder (Fin 2) := fun v ↦ LinearOrder.lift' (fun u ↦ Y u v) (hY v)
    let M_left : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let M_right : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
    M_left ≠ M_right ∧
      IsScoreStable adm X Y M_left ∧ IsScoreStable adm X Y M_right ∧
      IsStable rU rV adm M_left ∧ IsStable rU rV adm M_right ∧
      galeShapley rU rV adm = M_left ∧
      totalRankLeft rU adm M_left = 2 ∧ totalRankLeft rU adm M_right = 4 ∧
      totalRankRight rV adm M_right = 2 ∧ totalRankRight rV adm M_left = 4 ∧
      matchedLeft M_left = matchedLeft M_right ∧
      matchedRight M_left = matchedRight M_right ∧ M_left.card = M_right.card := by
  let adm : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
  let X : Fin 2 → Fin 2 → ℕ := fun u v ↦ if u = v then 0 else 1
  let Y : Fin 2 → Fin 2 → ℕ := fun u v ↦ if u = v then 1 else 0
  have hX : ∀ u, Function.Injective (X u) := fun u v₁ v₂ h ↦ by
    fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> simp_all [X]
  have hY : ∀ v, Function.Injective (fun u ↦ Y u v) := fun v u₁ u₂ h ↦ by
    fin_cases v <;> fin_cases u₁ <;> fin_cases u₂ <;> simp_all [Y]
  let rU : Fin 2 → LinearOrder (Fin 2) := fun u ↦ LinearOrder.lift' (X u) (hX u)
  let rV : Fin 2 → LinearOrder (Fin 2) := fun v ↦ LinearOrder.lift' (fun u ↦ Y u v) (hY v)
  let M_left : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  let M_right : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
  have hSL : IsScoreStable adm X Y M_left := by
    refine (isScoreStable_iff adm X Y M_left).mpr ⟨by decide, by decide, fun u v h ↦ ?_⟩
    rw [isScoreBlocking_iff] at h; fin_cases u <;> fin_cases v <;> simp [M_left, X] at h
  have hSR : IsScoreStable adm X Y M_right := by
    refine (isScoreStable_iff adm X Y M_right).mpr ⟨by decide, by decide, fun u v h ↦ ?_⟩
    rw [isScoreBlocking_iff] at h; fin_cases u <;> fin_cases v <;> simp [M_right, Y] at h
  have hL := (isScoreStable_iff_isStable adm X Y hX hY M_left).mp hSL
  have hR := (isScoreStable_iff_isStable adm X Y hX hY M_right).mp hSR
  have hGS_eq : galeShapley rU rV adm = M_left := by
    have h0 : (0, 0) ∈ galeShapley rU rV adm := by
      obtain ⟨v₀, hv₀, hle⟩ := galeShapley_left_optimal hL (by simp [M_left] : (0, 0) ∈ M_left)
      fin_cases v₀
      · exact hv₀
      · change X 0 1 ≤ X 0 0 at hle; simp [X] at hle
    have h1 : (1, 1) ∈ galeShapley rU rV adm := by
      obtain ⟨v₁, hv₁, hle⟩ := galeShapley_left_optimal hL (by simp [M_left] : (1, 1) ∈ M_left)
      fin_cases v₁
      · change X 1 0 ≤ X 1 1 at hle; simp [X] at hle
      · exact hv₁
    have hsub : M_left ⊆ galeShapley rU rV adm := fun x hx ↦ by
      simp only [M_left, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub
      (card_eq_of_isStable (isStable_galeShapley rU rV adm) hL).le).symm
  have hrL_L : totalRankLeft rU adm M_left = 2 := by
    rw [totalRankLeft_def]
    dsimp only [M_left]
    rw [Finset.card_pair (by decide : ((0, 0) : Fin 2 × Fin 2) ≠ (1, 1)),
      Finset.sum_pair (by decide : ((0, 0) : Fin 2 × Fin 2) ≠ (1, 1))]
    have h0 : (Finset.univ.filter fun v : Fin 2 ↦ adm 0 v ∧ (rU 0).lt v 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; change ¬ (True ∧ X 0 v < X 0 0); fin_cases v <;> simp [X]
    have h1 : (Finset.univ.filter fun v : Fin 2 ↦ adm 1 v ∧ (rU 1).lt v 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; change ¬ (True ∧ X 1 v < X 1 1); fin_cases v <;> simp [X]
    dsimp only; rw [h0, h1]; rfl
  have hrL_R : totalRankLeft rU adm M_right = 4 := by
    rw [totalRankLeft_def]
    dsimp only [M_right]
    rw [Finset.card_pair (by decide : ((0, 1) : Fin 2 × Fin 2) ≠ (1, 0)),
      Finset.sum_pair (by decide : ((0, 1) : Fin 2 × Fin 2) ≠ (1, 0))]
    have h0 : (Finset.univ.filter fun v : Fin 2 ↦ adm 0 v ∧ (rU 0).lt v 1) = {0} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change (True ∧ X 0 v < X 0 1) ↔ v = 0; fin_cases v <;> simp [X]
    have h1 : (Finset.univ.filter fun v : Fin 2 ↦ adm 1 v ∧ (rU 1).lt v 0) = {1} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change (True ∧ X 1 v < X 1 0) ↔ v = 1; fin_cases v <;> simp [X]
    dsimp only; rw [h0, h1]; simp
  have hrR_R : totalRankRight rV adm M_right = 2 := by
    rw [totalRankRight_def]
    dsimp only [M_right]
    rw [Finset.card_pair (by decide : ((0, 1) : Fin 2 × Fin 2) ≠ (1, 0)),
      Finset.sum_pair (by decide : ((0, 1) : Fin 2 × Fin 2) ≠ (1, 0))]
    have h0 : (Finset.univ.filter fun u : Fin 2 ↦ adm u 1 ∧ (rV 1).lt u 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _; change ¬ (True ∧ Y u 1 < Y 0 1); fin_cases u <;> simp [Y]
    have h1 : (Finset.univ.filter fun u : Fin 2 ↦ adm u 0 ∧ (rV 0).lt u 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _; change ¬ (True ∧ Y u 0 < Y 1 0); fin_cases u <;> simp [Y]
    dsimp only; rw [h0, h1]; rfl
  have hrR_L : totalRankRight rV adm M_left = 4 := by
    rw [totalRankRight_def]
    dsimp only [M_left]
    rw [Finset.card_pair (by decide : ((0, 0) : Fin 2 × Fin 2) ≠ (1, 1)),
      Finset.sum_pair (by decide : ((0, 0) : Fin 2 × Fin 2) ≠ (1, 1))]
    have h0 : (Finset.univ.filter fun u : Fin 2 ↦ adm u 0 ∧ (rV 0).lt u 0) = {1} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change (True ∧ Y u 0 < Y 0 0) ↔ u = 1; fin_cases u <;> simp [Y]
    have h1 : (Finset.univ.filter fun u : Fin 2 ↦ adm u 1 ∧ (rV 1).lt u 1) = {0} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change (True ∧ Y u 1 < Y 1 1) ↔ u = 0; fin_cases u <;> simp [Y]
    dsimp only; rw [h0, h1]; simp
  exact ⟨by decide, hSL, hSR, hL, hR, hGS_eq, hrL_L, hrL_R, hrR_R, hrR_L,
    matchedLeft_eq_of_isStable hL hR, matchedRight_eq_of_isStable hL hR,
    card_eq_of_isStable hL hR⟩

end Witnesses

end StableMatching
