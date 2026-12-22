module

public import PaperLib.Optimization.GameTheory.CondorcetDomain.LinearOrdering
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Tactic.FinCases

/-!
# Condorcet Domains, Never Conditions, and Sen's Value Restriction Theorem

This module develops triple rank positions, never conditions, majority relations, Condorcet
domains, and Sen's value restriction theorem on top of `LinearOrdering` under standard Lean axioms:

1. **Triple rank positions (`RankPos`, `AtTripleRank`)**: position of $x \in \{a, b, c\}$ inside
   a strict linear ordering `w`, with symmetry, reversal, equivalence transport, restriction, and
   uniqueness lemmas (`existsUnique_atTripleRank`, `existsUnique_mem_atTripleRank`).
2. **Never conditions (`SatisfiesNever`, `HasNeverCondition`)**: domain-level triple rank
   forbidding predicates with subset, reversal, and equivalence closure.
3. **Strict majority and Sen's value restriction (`strictMajorityRel`, `IsCondorcet`)**:
   transitivity of strict majority on every odd finite electorate drawn from `D`, proved
   equivalent to `HasNeverCondition` on every distinct triple
   (`isCondorcet_iff_forall_hasNeverCondition`).
4. **Restrictions and alternative deletions (`restrictSet`, `eraseAlt`)**: closure of
   `IsCondorcet` under subset restriction and single-alternative deletion.

## Main definitions

- `PaperLib.CondorcetDomain.RankPos`, `PaperLib.CondorcetDomain.RankPos.reverse`
- `PaperLib.CondorcetDomain.AtTripleRank`
- `PaperLib.CondorcetDomain.SatisfiesNever`, `PaperLib.CondorcetDomain.HasNeverCondition`
- `PaperLib.CondorcetDomain.strictMajorityRel`, `PaperLib.CondorcetDomain.IsCondorcet`
- `PaperLib.CondorcetDomain.restrictSet`, `PaperLib.CondorcetDomain.eraseAlt`

## Main results

- `PaperLib.CondorcetDomain.existsUnique_atTripleRank`,
  `PaperLib.CondorcetDomain.existsUnique_mem_atTripleRank`
- `PaperLib.CondorcetDomain.isCondorcet_iff_forall_hasNeverCondition`
- `PaperLib.CondorcetDomain.IsCondorcet.restrictSet`,
  `PaperLib.CondorcetDomain.IsCondorcet.eraseAlt`

## References

- A. K. Sen, *A Possibility Theorem on Majority Decisions*, Econometrica 34 (1966), 491–499,
  DOI: 10.2307/1909947.
- P. C. Fishburn, *Acyclic sets of linear orders*, Social Choice and Welfare 14 (1996), 113–124,
  DOI: 10.1007/s003550050055.
* Dominic Keehan, Arkadii Slinko, *A composition of Condorcet domains*, arXiv:2412.09852 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.CondorcetDomain

/-- The three relative rank positions of an alternative inside a triple `{a, b, c}`. -/
inductive RankPos : Type
  | first
  | second
  | third
  deriving DecidableEq, Repr

section TripleRank

variable {α β : Type*}

instance : Fintype RankPos where
  elems := {.first, .second, .third}
  complete k := by cases k <;> simp

/-- Reversing a linear order swaps `.first` and `.third` and fixes `.second`. -/
def RankPos.reverse : RankPos → RankPos
  | .first => .third
  | .second => .second
  | .third => .first

/-- Evaluating `RankPos.reverse` on `.first`. -/
@[simp]
theorem RankPos.reverse_first : RankPos.first.reverse = .third := by
  unfold RankPos.reverse; rfl

/-- Evaluating `RankPos.reverse` on `.second`. -/
@[simp]
theorem RankPos.reverse_second : RankPos.second.reverse = .second := by
  unfold RankPos.reverse; rfl

/-- Evaluating `RankPos.reverse` on `.third`. -/
@[simp]
theorem RankPos.reverse_third : RankPos.third.reverse = .first := by
  unfold RankPos.reverse; rfl

/-- Reversing a `RankPos` twice is the identity. -/
@[simp]
theorem RankPos.reverse_reverse (k : RankPos) : k.reverse.reverse = k := by
  cases k <;> simp

/-- `AtTripleRank w x a b c k` asserts `x ∈ {a, b, c}` has rank `k` in `w`. -/
def AtTripleRank (w : LinearOrdering α) (x a b c : α) : RankPos → Prop
  | .first => x ∈ ({a, b, c} : Set α) ∧ ∀ y ∈ ({a, b, c} : Set α), y ≠ x → w.lt x y
  | .second =>
      x ∈ ({a, b, c} : Set α) ∧
        ∃ y ∈ ({a, b, c} : Set α), ∃ z ∈ ({a, b, c} : Set α),
          y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ w.lt y x ∧ w.lt x z
  | .third => x ∈ ({a, b, c} : Set α) ∧ ∀ y ∈ ({a, b, c} : Set α), y ≠ x → w.lt y x

/-- Characterization of `AtTripleRank w x a b c .first`. -/
theorem atTripleRank_first_iff (w : LinearOrdering α) (x a b c : α) :
    AtTripleRank w x a b c .first ↔
      x ∈ ({a, b, c} : Set α) ∧ ∀ y ∈ ({a, b, c} : Set α), y ≠ x → w.lt x y := Iff.rfl

/-- Characterization of `AtTripleRank w x a b c .second`. -/
theorem atTripleRank_second_iff (w : LinearOrdering α) (x a b c : α) :
    AtTripleRank w x a b c .second ↔
      x ∈ ({a, b, c} : Set α) ∧ ∃ y ∈ ({a, b, c} : Set α), ∃ z ∈ ({a, b, c} : Set α),
        y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ w.lt y x ∧ w.lt x z := Iff.rfl

/-- Characterization of `AtTripleRank w x a b c .third`. -/
theorem atTripleRank_third_iff (w : LinearOrdering α) (x a b c : α) :
    AtTripleRank w x a b c .third ↔
      x ∈ ({a, b, c} : Set α) ∧ ∀ y ∈ ({a, b, c} : Set α), y ≠ x → w.lt y x := Iff.rfl

/-- `AtTripleRank` entails membership in `{a, b, c}`. -/
theorem atTripleRank_mem {w : LinearOrdering α} {x a b c : α} {k : RankPos}
    (h : AtTripleRank w x a b c k) : x ∈ ({a, b, c} : Set α) := by
  cases k with
  | first => exact (atTripleRank_first_iff w x a b c).mp h |>.1
  | second => exact (atTripleRank_second_iff w x a b c).mp h |>.1
  | third => exact (atTripleRank_third_iff w x a b c).mp h |>.1

/-- `AtTripleRank` depends only on the unordered set `{a, b, c}`. -/
theorem atTripleRank_congr_set (w : LinearOrdering α) (x : α) {a b c a' b' c' : α}
    (h : ({a, b, c} : Set α) = ({a', b', c'} : Set α)) (k : RankPos) :
    AtTripleRank w x a b c k ↔ AtTripleRank w x a' b' c' k := by
  cases k with
  | first => simp [atTripleRank_first_iff, h]
  | second => simp [atTripleRank_second_iff, h]
  | third => simp [atTripleRank_third_iff, h]

/-- Symmetry of `AtTripleRank` under swapping the first two triple elements. -/
theorem atTripleRank_comm_ab (w : LinearOrdering α) (x a b c : α) (k : RankPos) :
    AtTripleRank w x a b c k ↔ AtTripleRank w x b a c k :=
  atTripleRank_congr_set w x
    (by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) k

/-- Symmetry of `AtTripleRank` under swapping the last two triple elements. -/
theorem atTripleRank_comm_bc (w : LinearOrdering α) (x a b c : α) (k : RankPos) :
    AtTripleRank w x a b c k ↔ AtTripleRank w x a c b k :=
  atTripleRank_congr_set w x
    (by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) k

/-- Cyclic symmetry of `AtTripleRank`. -/
theorem atTripleRank_cycle (w : LinearOrdering α) (x a b c : α) (k : RankPos) :
    AtTripleRank w x a b c k ↔ AtTripleRank w x b c a k :=
  atTripleRank_congr_set w x
    (by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) k

/-- Effect of reversing the linear ordering on `AtTripleRank`. -/
theorem atTripleRank_reverse_iff (w : LinearOrdering α) (x a b c : α) (k : RankPos) :
    AtTripleRank w.reverse x a b c k ↔ AtTripleRank w x a b c k.reverse := by
  cases k with
  | first =>
      rw [atTripleRank_first_iff, RankPos.reverse_first, atTripleRank_third_iff]
      simp [LinearOrdering.reverse_lt]
  | second =>
      rw [atTripleRank_second_iff, RankPos.reverse_second, atTripleRank_second_iff]
      refine ⟨fun ⟨hx, y, hy, z, hz, hyx, hzx, hyz, hyw, hzw⟩ ↦
        ⟨hx, z, hz, y, hy, hzx, hyx, hyz.symm, by simpa using hzw, by simpa using hyw⟩,
        fun ⟨hx, y, hy, z, hz, hyx, hzx, hyz, hyw, hzw⟩ ↦
        ⟨hx, z, hz, y, hy, hzx, hyx, hyz.symm, by simpa using hzw, by simpa using hyw⟩⟩
  | third =>
      rw [atTripleRank_third_iff, RankPos.reverse_third, atTripleRank_first_iff]
      simp [LinearOrdering.reverse_lt]

/-- Characterization of `.first` rank in `w.reverse`. -/
theorem atTripleRank_reverse_first_iff (w : LinearOrdering α) (x a b c : α) :
    AtTripleRank w.reverse x a b c .first ↔ AtTripleRank w x a b c .third :=
  atTripleRank_reverse_iff w x a b c .first

/-- Characterization of `.second` rank in `w.reverse`. -/
theorem atTripleRank_reverse_second_iff (w : LinearOrdering α) (x a b c : α) :
    AtTripleRank w.reverse x a b c .second ↔ AtTripleRank w x a b c .second :=
  atTripleRank_reverse_iff w x a b c .second

/-- Characterization of `.third` rank in `w.reverse`. -/
theorem atTripleRank_reverse_third_iff (w : LinearOrdering α) (x a b c : α) :
    AtTripleRank w.reverse x a b c .third ↔ AtTripleRank w x a b c .first :=
  atTripleRank_reverse_iff w x a b c .third

private theorem atTripleRank_of_emb {f : α → β} (hf : Function.Injective f)
    {w : LinearOrdering α} {w' : LinearOrdering β}
    (hlt : ∀ u v, w'.lt (f u) (f v) ↔ w.lt u v) (x a b c : α) (k : RankPos) :
    AtTripleRank w' (f x) (f a) (f b) (f c) k ↔ AtTripleRank w x a b c k := by
  have hmem : ∀ u, f u ∈ ({f a, f b, f c} : Set β) ↔ u ∈ ({a, b, c} : Set α) := fun u ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hf.eq_iff]
  have hpull : ∀ y ∈ ({f a, f b, f c} : Set β), ∃ u ∈ ({a, b, c} : Set α), f u = y := by
    rintro y (rfl | rfl | rfl) <;> [exact ⟨a, by simp, rfl⟩; exact ⟨b, by simp, rfl⟩;
      exact ⟨c, by simp, rfl⟩]
  cases k with
  | first =>
      rw [atTripleRank_first_iff, atTripleRank_first_iff]
      refine ⟨fun ⟨hx, h⟩ ↦ ⟨(hmem x).mp hx, fun u hu hne ↦
        (hlt x u).mp (h (f u) ((hmem u).mpr hu) (mt (@hf u x) hne))⟩,
        fun ⟨hx, h⟩ ↦ ⟨(hmem x).mpr hx, fun y hy hne ↦ ?_⟩⟩
      obtain ⟨u, hu, rfl⟩ := hpull y hy; exact (hlt x u).mpr (h u hu (mt (congrArg f) hne))
  | second =>
      rw [atTripleRank_second_iff, atTripleRank_second_iff]
      refine ⟨?_, fun ⟨hx, u, hu, v, hv, hux, hvx, huv, huw, hvw⟩ ↦
        ⟨(hmem x).mpr hx, f u, (hmem u).mpr hu, f v, (hmem v).mpr hv,
          mt (@hf u x) hux, mt (@hf v x) hvx, mt (@hf u v) huv,
          (hlt u x).mpr huw, (hlt x v).mpr hvw⟩⟩
      rintro ⟨hx, y, hy, z, hz, hyx, hzx, hyz, hyw, hzw⟩
      obtain ⟨u, hu, rfl⟩ := hpull y hy; obtain ⟨v, hv, rfl⟩ := hpull z hz
      exact ⟨(hmem x).mp hx, u, hu, v, hv, mt (congrArg f) hyx, mt (congrArg f) hzx,
        mt (congrArg f) hyz, (hlt u x).mp hyw, (hlt x v).mp hzw⟩
  | third =>
      rw [atTripleRank_third_iff, atTripleRank_third_iff]
      refine ⟨fun ⟨hx, h⟩ ↦ ⟨(hmem x).mp hx, fun u hu hne ↦
        (hlt u x).mp (h (f u) ((hmem u).mpr hu) (mt (@hf u x) hne))⟩,
        fun ⟨hx, h⟩ ↦ ⟨(hmem x).mpr hx, fun y hy hne ↦ ?_⟩⟩
      obtain ⟨u, hu, rfl⟩ := hpull y hy; exact (hlt u x).mpr (h u hu (mt (congrArg f) hne))

/-- Transport of `AtTripleRank` along an equivalence `e : α ≃ β` evaluated on images. -/
theorem atTripleRank_map_apply_iff (e : α ≃ β) (w : LinearOrdering α) (x a b c : α)
    (k : RankPos) :
    AtTripleRank (w.map e) (e x) (e a) (e b) (e c) k ↔ AtTripleRank w x a b c k :=
  atTripleRank_of_emb e.injective (fun u v ↦ by simp) x a b c k

/-- Transport of `AtTripleRank` along an equivalence `e : α ≃ β`. -/
theorem atTripleRank_map_iff (e : α ≃ β) (w : LinearOrdering α) (y a b c : β) (k : RankPos) :
    AtTripleRank (w.map e) y a b c k ↔
      AtTripleRank w (e.symm y) (e.symm a) (e.symm b) (e.symm c) k := by
  simpa using atTripleRank_map_apply_iff e w (e.symm y) (e.symm a) (e.symm b) (e.symm c) k

/-- Restriction of a linear ordering to `S` preserves `AtTripleRank` on `S`. -/
theorem atTripleRank_restrict_iff (S : Set α) (w : LinearOrdering α) (x a b c : S)
    (k : RankPos) :
    AtTripleRank (w.restrict S) x a b c k ↔ AtTripleRank w x.val a.val b.val c.val k :=
  (atTripleRank_of_emb Subtype.val_injective (fun u v ↦ by simp) x a b c k).symm

private theorem mem_triple_three_distinct {a b c x u v z : α}
    (hx : x ∈ ({a, b, c} : Set α)) (hu : u ∈ ({a, b, c} : Set α)) (hv : v ∈ ({a, b, c} : Set α))
    (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v) (hz : z ∈ ({a, b, c} : Set α)) :
    z = x ∨ z = u ∨ z = v := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hu hv hz
  rcases hx with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> simp_all

private theorem exists_atTripleRank_left (w : LinearOrdering α) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∃ k : RankPos, AtTripleRank w a a b c k := by
  rcases w.lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases w.lt_or_gt_of_ne hac with h₂ | h₂
  · refine ⟨.first, (atTripleRank_first_iff w a a b c).mpr ⟨by simp, fun y hy hne ↦ ?_⟩⟩
    rcases hy with rfl | rfl | rfl <;> simp_all
  · exact ⟨.second, (atTripleRank_second_iff w a a b c).mpr
      ⟨by simp, c, by simp, b, by simp, hac.symm, hab.symm, hbc.symm, h₂, h₁⟩⟩
  · exact ⟨.second, (atTripleRank_second_iff w a a b c).mpr
      ⟨by simp, b, by simp, c, by simp, hab.symm, hac.symm, hbc, h₁, h₂⟩⟩
  · refine ⟨.third, (atTripleRank_third_iff w a a b c).mpr ⟨by simp, fun y hy hne ↦ ?_⟩⟩
    rcases hy with rfl | rfl | rfl <;> simp_all

private theorem atTripleRank_unique_rank {w : LinearOrdering α} {x a b c : α} {k₁ k₂ : RankPos}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : AtTripleRank w x a b c k₁) (h₂ : AtTripleRank w x a b c k₂) : k₁ = k₂ := by
  have hex : ∃ y ∈ ({a, b, c} : Set α), y ≠ x := by
    rcases atTripleRank_mem h₁ with rfl | rfl | rfl
    · exact ⟨b, by simp, hab.symm⟩
    · exact ⟨a, by simp, hab⟩
    · exact ⟨a, by simp, hac⟩
  cases k₁ <;> cases k₂
  · rfl
  · rw [atTripleRank_first_iff] at h₁; rw [atTripleRank_second_iff] at h₂
    rcases h₂ with ⟨_, y, hy, _, _, hyx, _, _, hyw, _⟩
    exact False.elim (w.asymm (h₁.2 y hy hyx) hyw)
  · rw [atTripleRank_first_iff] at h₁; rw [atTripleRank_third_iff] at h₂
    rcases hex with ⟨y, hy, hyx⟩; exact False.elim (w.asymm (h₁.2 y hy hyx) (h₂.2 y hy hyx))
  · rw [atTripleRank_second_iff] at h₁; rw [atTripleRank_first_iff] at h₂
    rcases h₁ with ⟨_, y, hy, _, _, hyx, _, _, hyw, _⟩
    exact False.elim (w.asymm (h₂.2 y hy hyx) hyw)
  · rfl
  · rw [atTripleRank_second_iff] at h₁; rw [atTripleRank_third_iff] at h₂
    rcases h₁ with ⟨_, _, _, z, hz, _, hzx, _, _, hzw⟩
    exact False.elim (w.asymm hzw (h₂.2 z hz hzx))
  · rw [atTripleRank_third_iff] at h₁; rw [atTripleRank_first_iff] at h₂
    rcases hex with ⟨y, hy, hyx⟩; exact False.elim (w.asymm (h₂.2 y hy hyx) (h₁.2 y hy hyx))
  · rw [atTripleRank_third_iff] at h₁; rw [atTripleRank_second_iff] at h₂
    rcases h₂ with ⟨_, _, _, z, hz, _, hzx, _, _, hzw⟩
    exact False.elim (w.asymm hzw (h₁.2 z hz hzx))
  · rfl

/-- Every element of a distinct triple `{a, b, c}` occupies a unique rank position in `w`. -/
theorem existsUnique_atTripleRank (w : LinearOrdering α) {x a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hx : x ∈ ({a, b, c} : Set α)) :
    ∃! k : RankPos, AtTripleRank w x a b c k := by
  have hex : ∃ k : RankPos, AtTripleRank w x a b c k := by
    rcases hx with rfl | rfl | rfl
    · exact exists_atTripleRank_left w hab hac hbc
    · obtain ⟨k, hk⟩ := exists_atTripleRank_left w hab.symm hbc hac
      exact ⟨k, (atTripleRank_comm_ab w _ _ _ _ k).mpr hk⟩
    · obtain ⟨k, hk⟩ := exists_atTripleRank_left w hac.symm hbc.symm hab
      exact ⟨k, ((atTripleRank_cycle w _ _ _ _ k).trans (atTripleRank_cycle w _ _ _ _ k)).mpr hk⟩
  rcases hex with ⟨k, hk⟩; exact ⟨k, hk, fun k' hk' ↦ atTripleRank_unique_rank hab hac hbc hk' hk⟩

/-- Every rank position `k` in a distinct triple `{a, b, c}` is occupied by a unique element. -/
theorem existsUnique_mem_atTripleRank (w : LinearOrdering α) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : RankPos) :
    ∃! x : α, AtTripleRank w x a b c k := by
  have huniq : ∀ {k' : RankPos} (x y : α),
      AtTripleRank w x a b c k' → AtTripleRank w y a b c k' → x = y := by
    intro k' x y hx hy; by_contra hne
    cases k' with
    | first =>
        rw [atTripleRank_first_iff] at hx hy
        exact absurd (hy.2 x hx.1 hne) (w.asymm (hx.2 y hy.1 (Ne.symm hne)))
    | second =>
        rw [atTripleRank_second_iff] at hx
        rcases hx with ⟨hxmem, u, hu, v, hv, hux, hvx, huv, huw, hwv⟩
        have hmem : ∀ z ∈ ({a, b, c} : Set α), z = x ∨ z = u ∨ z = v :=
          fun z hz ↦ mem_triple_three_distinct hxmem hu hv hux hvx huv hz
        rcases (hmem _ (atTripleRank_mem hy)).resolve_left (Ne.symm hne) with rfl | rfl
        · have hyf : AtTripleRank w y a b c .first := (atTripleRank_first_iff w y a b c).mpr
            ⟨hu, fun z hz hzy ↦ by
              rcases hmem z hz with rfl | rfl | rfl
              · exact huw
              · exact absurd rfl hzy
              · exact w.trans huw hwv⟩
          have heq := atTripleRank_unique_rank hab hac hbc hy hyf; cases heq
        · have hyt : AtTripleRank w y a b c .third := (atTripleRank_third_iff w y a b c).mpr
            ⟨hv, fun z hz hzy ↦ by
              rcases hmem z hz with rfl | rfl | rfl
              · exact hwv
              · exact w.trans huw hwv
              · exact absurd rfl hzy⟩
          have heq := atTripleRank_unique_rank hab hac hbc hy hyt; cases heq
    | third =>
        rw [atTripleRank_third_iff] at hx hy
        exact absurd (hy.2 x hx.1 hne) (w.asymm (hx.2 y hy.1 (Ne.symm hne)))
  obtain ⟨ka, hka⟩ := exists_atTripleRank_left w hab hac hbc
  obtain ⟨kb, hkb⟩ := exists_atTripleRank_left w hab.symm hbc hac
  have hkb' : AtTripleRank w b a b c kb := (atTripleRank_comm_ab w b a b c kb).mpr hkb
  obtain ⟨kc, hkc⟩ := exists_atTripleRank_left w hac.symm hbc.symm hab
  have hkc' : AtTripleRank w c a b c kc :=
    ((atTripleRank_cycle w c a b c kc).trans (atTripleRank_cycle w c b c a kc)).mpr hkc
  have hkab : ka ≠ kb := fun h ↦ hab (huniq a b (h ▸ hka) hkb')
  have hkac : ka ≠ kc := fun h ↦ hac (huniq a c (h ▸ hka) hkc')
  have hkbc : kb ≠ kc := fun h ↦ hbc (huniq b c (h ▸ hkb') hkc')
  have hk : k = ka ∨ k = kb ∨ k = kc := by
    cases k <;> cases ka <;> cases kb <;> cases kc <;> simp_all
  rcases hk with rfl | rfl | rfl
  · exact ⟨a, hka, fun y hy ↦ huniq y a hy hka⟩
  · exact ⟨b, hkb', fun y hy ↦ huniq y b hy hkb'⟩
  · exact ⟨c, hkc', fun y hy ↦ huniq y c hy hkc'⟩

end TripleRank

/-! ### Never conditions, majority relation, and Sen's value restriction -/

section SenValueRestriction

variable {α β : Type*}

/-- `D` satisfies the never-`k` condition for `x` on `{a, b, c}`. -/
def SatisfiesNever (D : Set (LinearOrdering α)) (x a b c : α) (k : RankPos) : Prop :=
  ∀ w ∈ D, ¬AtTripleRank w x a b c k

/-- Definitional unfolding of `SatisfiesNever`. -/
theorem satisfiesNever_def (D : Set (LinearOrdering α)) (x a b c : α) (k : RankPos) :
    SatisfiesNever D x a b c k ↔ ∀ w ∈ D, ¬AtTripleRank w x a b c k := Iff.rfl

/-- `SatisfiesNever` depends only on the unordered set `{a, b, c}`. -/
theorem satisfiesNever_congr_set (D : Set (LinearOrdering α)) (x : α) {a b c a' b' c' : α}
    (h : ({a, b, c} : Set α) = ({a', b', c'} : Set α)) (k : RankPos) :
    SatisfiesNever D x a b c k ↔ SatisfiesNever D x a' b' c' k := by
  simp only [satisfiesNever_def, atTripleRank_congr_set _ x h k]

/-- Downward closure of `SatisfiesNever`. -/
theorem satisfiesNever_of_subset {D₁ D₂ : Set (LinearOrdering α)} (hsub : D₁ ⊆ D₂)
    {x a b c : α} {k : RankPos} (h : SatisfiesNever D₂ x a b c k) :
    SatisfiesNever D₁ x a b c k := fun w hw ↦ h w (hsub hw)

/-- Effect of reversing all orderings in `D` on `SatisfiesNever`. -/
theorem satisfiesNever_reverse_iff (D : Set (LinearOrdering α)) (x a b c : α) (k : RankPos) :
    SatisfiesNever (LinearOrdering.reverse '' D) x a b c k ↔
      SatisfiesNever D x a b c k.reverse := by
  simp only [satisfiesNever_def, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, atTripleRank_reverse_iff]

/-- Transport of `SatisfiesNever` along an equivalence `e : α ≃ β`. -/
theorem satisfiesNever_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) (y a b c : β)
    (k : RankPos) :
    SatisfiesNever (LinearOrdering.map e '' D) y a b c k ↔
      SatisfiesNever D (e.symm y) (e.symm a) (e.symm b) (e.symm c) k := by
  simp only [satisfiesNever_def, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, atTripleRank_map_iff]

/-- `{a, b, c}` satisfies at least one never-condition in `D`. -/
def HasNeverCondition (D : Set (LinearOrdering α)) (a b c : α) : Prop :=
  ∃ x ∈ ({a, b, c} : Set α), ∃ k : RankPos, SatisfiesNever D x a b c k

/-- Definitional unfolding of `HasNeverCondition`. -/
theorem hasNeverCondition_def (D : Set (LinearOrdering α)) (a b c : α) :
    HasNeverCondition D a b c ↔
      ∃ x ∈ ({a, b, c} : Set α), ∃ k : RankPos, SatisfiesNever D x a b c k := Iff.rfl

/-- `HasNeverCondition` depends only on the unordered set `{a, b, c}`. -/
theorem hasNeverCondition_congr_set (D : Set (LinearOrdering α)) {a b c a' b' c' : α}
    (h : ({a, b, c} : Set α) = ({a', b', c'} : Set α)) :
    HasNeverCondition D a b c ↔ HasNeverCondition D a' b' c' := by
  simp only [hasNeverCondition_def, h, satisfiesNever_congr_set D _ h]

/-- Downward closure of `HasNeverCondition`. -/
theorem hasNeverCondition_of_subset {D₁ D₂ : Set (LinearOrdering α)} (hsub : D₁ ⊆ D₂)
    {a b c : α} (h : HasNeverCondition D₂ a b c) : HasNeverCondition D₁ a b c := by
  rw [hasNeverCondition_def] at h ⊢
  rcases h with ⟨x, hx, k, hk⟩; exact ⟨x, hx, k, satisfiesNever_of_subset hsub hk⟩

/-- Reversing all orderings in `D` preserves `HasNeverCondition`. -/
theorem hasNeverCondition_reverse_iff (D : Set (LinearOrdering α)) (a b c : α) :
    HasNeverCondition (LinearOrdering.reverse '' D) a b c ↔ HasNeverCondition D a b c := by
  simp only [hasNeverCondition_def]
  refine ⟨fun ⟨x, hx, k, hk⟩ ↦ ⟨x, hx, k.reverse, (satisfiesNever_reverse_iff D x a b c k).mp hk⟩,
    fun ⟨x, hx, k, hk⟩ ↦ ⟨x, hx, k.reverse,
      (satisfiesNever_reverse_iff D x a b c k.reverse).mpr (by simpa using hk)⟩⟩

/-- Transport of `HasNeverCondition` along an equivalence `e : α ≃ β`. -/
theorem hasNeverCondition_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) (a b c : β) :
    HasNeverCondition (LinearOrdering.map e '' D) a b c ↔
      HasNeverCondition D (e.symm a) (e.symm b) (e.symm c) := by
  simp only [hasNeverCondition_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, k, hk⟩
    have hy' : e.symm y ∈ ({e.symm a, e.symm b, e.symm c} : Set α) := by
      rcases hy with rfl | rfl | rfl <;> simp
    exact ⟨e.symm y, hy', k, (satisfiesNever_map_iff e D y a b c k).mp hk⟩
  · rintro ⟨x, hx, k, hk⟩
    have hx' : e x ∈ ({a, b, c} : Set β) := by rcases hx with rfl | rfl | rfl <;> simp
    exact ⟨e x, hx', k, (satisfiesNever_map_iff e D (e x) a b c k).mpr (by simpa using hk)⟩

/-- Strict majority relation induced by a profile `P` on a finite electorate `s`. -/
noncomputable def strictMajorityRel {ι : Type*} (s : Finset ι) (P : ι → LinearOrdering α)
    (x y : α) : Prop :=
  let _ := Classical.decPred (fun i ↦ (P i).lt x y)
  s.card < 2 * (s.filter fun i ↦ (P i).lt x y).card

/-- Characterization of `strictMajorityRel` with an explicit `DecidablePred` instance. -/
theorem strictMajorityRel_iff {ι : Type*} (s : Finset ι) (P : ι → LinearOrdering α)
    (x y : α) [inst : DecidablePred (fun i ↦ (P i).lt x y)] :
    strictMajorityRel s P x y ↔ s.card < 2 * (s.filter fun i ↦ (P i).lt x y).card := by
  change s.card < 2 * (@Finset.filter ι (fun i ↦ (P i).lt x y)
    (Classical.decPred (fun i ↦ (P i).lt x y)) s).card ↔ _
  rw [Subsingleton.elim (Classical.decPred (fun i ↦ (P i).lt x y)) inst]

/-- The strict majority relation is asymmetric. -/
theorem strictMajorityRel_asymm {ι : Type*} (s : Finset ι) (P : ι → LinearOrdering α) {x y : α}
    (h : strictMajorityRel s P x y) : ¬strictMajorityRel s P y x := by
  classical
  rw [strictMajorityRel_iff] at h ⊢; intro hyx
  set A := s.filter fun i ↦ (P i).lt x y; set B := s.filter fun i ↦ (P i).lt y x
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun i _ hi ↦ (P i).asymm hi
  have hcard : A.card + B.card ≤ s.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  omega

/-- The strict majority relation is irreflexive. -/
theorem strictMajorityRel_irrefl {ι : Type*} (s : Finset ι) (P : ι → LinearOrdering α) (x : α) :
    ¬strictMajorityRel s P x x := fun h ↦ strictMajorityRel_asymm s P h h

/-- Elements related by `strictMajorityRel` are distinct. -/
theorem strictMajorityRel_ne_of_rel {ι : Type*} (s : Finset ι) (P : ι → LinearOrdering α) {x y : α}
    (h : strictMajorityRel s P x y) : x ≠ y := by
  rintro rfl; exact strictMajorityRel_irrefl s P x h

/-- For an odd-sized electorate and distinct alternatives, `strictMajorityRel` is total. -/
theorem strictMajorityRel_not_iff_of_odd {ι : Type*} {s : Finset ι} (hs : Odd s.card)
    (P : ι → LinearOrdering α) {x y : α} (hne : x ≠ y) :
    ¬strictMajorityRel s P x y ↔ strictMajorityRel s P y x := by
  classical
  rw [strictMajorityRel_iff, strictMajorityRel_iff]
  set A := s.filter fun i ↦ (P i).lt x y; set B := s.filter fun i ↦ (P i).lt y x
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun i _ hi ↦ (P i).asymm hi
  have hunion : A ∪ B = s := by
    ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦
      ((P i).lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨hi, h⟩) (fun h ↦ Or.inr ⟨hi, h⟩)⟩
  have hcard : A.card + B.card = s.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rcases hs with ⟨k, hk⟩; omega

private theorem strictMajorityRel_inter_nonempty {ι : Type*} {s : Finset ι}
    {P : ι → LinearOrdering α} {x y u v : α}
    (h₁ : strictMajorityRel s P x y) (h₂ : strictMajorityRel s P u v) :
    ∃ i ∈ s, (P i).lt x y ∧ (P i).lt u v := by
  classical
  rw [strictMajorityRel_iff] at h₁ h₂
  set A := s.filter fun i ↦ (P i).lt x y; set B := s.filter fun i ↦ (P i).lt u v
  have hunion : (A ∪ B).card ≤ s.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter : 0 < (A ∩ B).card := by have := Finset.card_union_add_card_inter A B; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hinter
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
  exact ⟨i, hi.1.1, hi.1.2, hi.2.2⟩

/-- `D` is a **Condorcet domain** if `strictMajorityRel s P` is transitive for every odd-sized
electorate drawn from `D`. -/
def IsCondorcet (D : Set (LinearOrdering α)) : Prop :=
  ∀ (s : Finset ℕ) (P : ℕ → LinearOrdering α),
    Odd s.card → (∀ i ∈ s, P i ∈ D) → IsTrans α (strictMajorityRel s P)

/-- Definitional unfolding of `IsCondorcet`. -/
theorem isCondorcet_def (D : Set (LinearOrdering α)) :
    IsCondorcet D ↔
      ∀ (s : Finset ℕ) (P : ℕ → LinearOrdering α),
        Odd s.card → (∀ i ∈ s, P i ∈ D) → IsTrans α (strictMajorityRel s P) := Iff.rfl

private theorem isTrans_strictMajority_of_equiv {ι₁ ι₂ : Type*}
    {s₁ : Finset ι₁} {s₂ : Finset ι₂} {P₁ : ι₁ → LinearOrdering α} {P₂ : ι₂ → LinearOrdering α}
    (e : s₁ ≃ s₂) (hP : ∀ i : s₁, P₂ (e i).val = P₁ i.val)
    (htrans : IsTrans α (strictMajorityRel s₂ P₂)) :
    IsTrans α (strictMajorityRel s₁ P₁) := by
  classical
  have hcard : s₁.card = s₂.card := by simpa using Fintype.card_congr e
  have hrel : ∀ x y : α, strictMajorityRel s₁ P₁ x y ↔ strictMajorityRel s₂ P₂ x y := fun x y ↦ by
    rw [strictMajorityRel_iff, strictMajorityRel_iff, hcard]
    have hcf : (s₁.filter fun i ↦ (P₁ i).lt x y).card =
        (s₂.filter fun j ↦ (P₂ j).lt x y).card := by
      refine Finset.card_bij (fun i hi ↦ (e ⟨i, (Finset.mem_filter.mp hi).1⟩).val) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter] at hi
        exact Finset.mem_filter.mpr ⟨(e ⟨i, hi.1⟩).property, by rw [hP]; exact hi.2⟩
      · intro _ _ _ _ heq; exact congrArg Subtype.val (e.injective (Subtype.ext heq))
      · intro j hj; rw [Finset.mem_filter] at hj
        refine ⟨(e.symm ⟨j, hj.1⟩).val, Finset.mem_filter.mpr ⟨(e.symm ⟨j, hj.1⟩).property, ?_⟩, ?_⟩
        · have := hP (e.symm ⟨j, hj.1⟩); simp only [Equiv.apply_symm_apply] at this
          rw [← this]; exact hj.2
        · simp
    rw [hcf]
  exact ⟨fun x y z hxy hyz ↦ (hrel x z).mpr (htrans.trans x y z ((hrel x y).mp hxy)
    ((hrel y z).mp hyz))⟩

/-- A Condorcet domain gives a transitive strict majority relation on any odd finite electorate. -/
theorem IsCondorcet.isTrans {D : Set (LinearOrdering α)} (hD : IsCondorcet D) {ι : Type*}
    (s : Finset ι) (P : ι → LinearOrdering α) (hs : Odd s.card) (hP : ∀ i ∈ s, P i ∈ D) :
    IsTrans α (strictMajorityRel s P) := by
  classical
  have hsne : s.Nonempty := by rcases hs with ⟨k, hk⟩; exact Finset.card_pos.mp (by omega)
  let e : s ≃ Fin s.card := s.equivFin
  let t : Finset ℕ := Finset.range s.card
  let Q : ℕ → LinearOrdering α := fun n ↦
    if hn : n < s.card then P (e.symm ⟨n, hn⟩).val else P hsne.choose
  have hQ_mem : ∀ n ∈ t, Q n ∈ D := fun n hn ↦ by
    have hlt : n < s.card := Finset.mem_range.mp hn
    dsimp only [Q]; split_ifs; exact hP _ (e.symm ⟨n, hlt⟩).property
  let et : s ≃ t :=
    { toFun := fun i ↦ ⟨(e i).val, Finset.mem_range.mpr (e i).isLt⟩
      invFun := fun n ↦ e.symm ⟨n.val, Finset.mem_range.mp n.property⟩
      left_inv := fun i ↦ by simp
      right_inv := fun n ↦ by ext; simp }
  refine isTrans_strictMajority_of_equiv et (fun i ↦ ?_) (hD t Q (by simpa [t] using hs) hQ_mem)
  dsimp only [et, Q]
  split_ifs with hlt
  · simp
  · exact absurd (e i).isLt hlt

universe v in
/-- Equivalence of `IsCondorcet` with quantification over all `Finset ι` profiles. -/
theorem isCondorcet_iff_forall_finset (D : Set (LinearOrdering α)) :
    IsCondorcet D ↔
      ∀ {ι : Type v} (s : Finset ι) (P : ι → LinearOrdering α),
        Odd s.card → (∀ i ∈ s, P i ∈ D) → IsTrans α (strictMajorityRel s P) := by
  refine ⟨fun hD _ s P hs hP ↦ hD.isTrans s P hs hP, fun h s P hs hP ↦ ?_⟩
  let s' : Finset (ULift.{v} ℕ) := s.map ⟨ULift.up, fun _ _ heq ↦ by cases heq; rfl⟩
  let P' : ULift.{v} ℕ → LinearOrdering α := fun x ↦ P x.down
  let e : s ≃ s' :=
    { toFun := fun i ↦ ⟨ULift.up i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
      invFun := fun j ↦ ⟨j.val.down, by
        obtain ⟨n, hn, hnq⟩ := Finset.mem_map.mp j.property
        exact (congrArg ULift.down hnq) ▸ hn⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl }
  refine isTrans_strictMajority_of_equiv e (fun _ ↦ rfl) (h s' P' ?_ ?_)
  · simpa [s'] using hs
  · intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hj
    exact hP n hn

/-- Equivalence of `IsCondorcet` with quantification over `Fin m` profiles for odd `m`. -/
theorem isCondorcet_iff_forall_fin (D : Set (LinearOrdering α)) :
    IsCondorcet D ↔
      ∀ (m : ℕ) (P : Fin m → LinearOrdering α),
        Odd m → (∀ i, P i ∈ D) → IsTrans α (strictMajorityRel Finset.univ P) := by
  refine ⟨fun hD m P hm hP ↦ hD.isTrans Finset.univ P (by simpa using hm) (fun i _ ↦ hP i), ?_⟩
  intro h s P hs hP
  let e : s ≃ (Finset.univ : Finset (Fin s.card)) :=
    ⟨fun i ↦ ⟨s.equivFin i, Finset.mem_univ _⟩, fun k ↦ s.equivFin.symm k.val,
      fun i ↦ by simp, fun k ↦ by ext; simp⟩
  exact isTrans_strictMajority_of_equiv e (fun i ↦ by simp [e])
    (h s.card (fun k ↦ P (s.equivFin.symm k).val) hs (fun k ↦ hP _ (s.equivFin.symm k).property))

private theorem condorcet_of_hasNever {D : Set (LinearOrdering α)}
    (hNever : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → HasNeverCondition D a b c) :
    IsCondorcet D := by
  rw [isCondorcet_def]
  intro s P hs hP; refine ⟨fun x y z hxy hyz ↦ ?_⟩
  have hxne : x ≠ y := strictMajorityRel_ne_of_rel s P hxy
  have hyne : y ≠ z := strictMajorityRel_ne_of_rel s P hyz
  have hxzne : x ≠ z := by rintro rfl; exact strictMajorityRel_asymm s P hxy hyz
  by_contra hnxz
  have hzx : strictMajorityRel s P z x := (strictMajorityRel_not_iff_of_odd hs P hxzne).mp hnxz
  obtain ⟨u, hu, k, hk⟩ := hNever x y z hxne hxzne hyne
  rw [satisfiesNever_def] at hk
  have hchain : ∀ {p q r : α}, p ≠ q → p ≠ r → q ≠ r →
      ({p, q, r} : Set α) = ({x, y, z} : Set α) →
      strictMajorityRel s P p q → strictMajorityRel s P q r →
      ∃ i ∈ s, AtTripleRank (P i) p x y z .first ∧ AtTripleRank (P i) q x y z .second ∧
        AtTripleRank (P i) r x y z .third := by
    intro p q r hpq hpr hqr hset hpqM hqrM
    obtain ⟨i, his, hlt₁, hlt₂⟩ := strictMajorityRel_inter_nonempty hpqM hqrM
    have hlt₃ : (P i).lt p r := (P i).trans hlt₁ hlt₂
    refine ⟨i, his, ?_, ?_, ?_⟩
    · rw [atTripleRank_congr_set (P i) p hset.symm .first, atTripleRank_first_iff]
      refine ⟨by simp, fun v hv hvp ↦ ?_⟩; rcases hv with rfl | rfl | rfl <;> simp_all
    · rw [atTripleRank_congr_set (P i) q hset.symm .second, atTripleRank_second_iff]
      exact ⟨by simp, p, by simp, r, by simp, hpq, hqr.symm, hpr, hlt₁, hlt₂⟩
    · rw [atTripleRank_congr_set (P i) r hset.symm .third, atTripleRank_third_iff]
      refine ⟨by simp, fun v hv hvr ↦ ?_⟩; rcases hv with rfl | rfl | rfl <;> simp_all
  have hset₂ : ({y, z, x} : Set α) = ({x, y, z} : Set α) := by
    ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hset₃ : ({z, x, y} : Set α) = ({x, y, z} : Set α) := by
    ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  obtain ⟨i₁, hi₁, h1f, h1s, h1t⟩ := hchain hxne hxzne hyne rfl hxy hyz
  obtain ⟨i₂, hi₂, h2f, h2s, h2t⟩ := hchain hyne hxne.symm hxzne.symm hset₂ hyz hzx
  obtain ⟨i₃, hi₃, h3f, h3s, h3t⟩ := hchain hxzne.symm hyne.symm hxne hset₃ hzx hxy
  rcases hu with rfl | rfl | rfl <;> cases k
  · exact hk (P i₁) (hP i₁ hi₁) h1f
  · exact hk (P i₃) (hP i₃ hi₃) h3s
  · exact hk (P i₂) (hP i₂ hi₂) h2t
  · exact hk (P i₂) (hP i₂ hi₂) h2f
  · exact hk (P i₁) (hP i₁ hi₁) h1s
  · exact hk (P i₃) (hP i₃ hi₃) h3t
  · exact hk (P i₃) (hP i₃ hi₃) h3f
  · exact hk (P i₂) (hP i₂ hi₂) h2s
  · exact hk (P i₁) (hP i₁ hi₁) h1t

private theorem three_voter_cycle_absurd {D : Set (LinearOrdering α)} (hD : IsCondorcet D)
    {x y z : α} {w₁ w₂ w₃ : LinearOrdering α}
    (hw₁ : w₁ ∈ D) (hw₂ : w₂ ∈ D) (hw₃ : w₃ ∈ D)
    (h₁ : w₁.lt x y ∧ w₁.lt y z) (h₂ : w₂.lt y z ∧ w₂.lt z x) (h₃ : w₃.lt z x ∧ w₃.lt x y) :
    False := by
  classical
  let s : Finset ℕ := {0, 1, 2}
  let P : ℕ → LinearOrdering α := fun n ↦ if n = 0 then w₁ else if n = 1 then w₂ else w₃
  have hP : ∀ i ∈ s, P i ∈ D := fun i hi ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simpa [P]
  have htrans := hD.isTrans s P ⟨1, by decide⟩ hP
  have hmaj : ∀ a b : α, (w₁.lt a b ∧ w₂.lt a b) ∨ (w₁.lt a b ∧ w₃.lt a b) ∨
      (w₂.lt a b ∧ w₃.lt a b) → strictMajorityRel s P a b := by
    intro a b hpair; rw [strictMajorityRel_iff, show s.card = 3 from by decide]
    have hcard2 : ∀ (i j : ℕ) (t : Finset ℕ), i ≠ j → i ∈ t → j ∈ t → 2 ≤ t.card :=
      fun i j t hij hi hj ↦ by
        rw [show (2 : ℕ) = ({i, j} : Finset ℕ).card from (Finset.card_pair hij).symm]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have := hcard2 0 1 (s.filter fun i ↦ (P i).lt a b) (by decide)
        (Finset.mem_filter.mpr ⟨by simp [s], by simpa [P] using ha⟩)
        (Finset.mem_filter.mpr ⟨by simp [s], by simpa [P] using hb⟩); omega
    · have := hcard2 0 2 (s.filter fun i ↦ (P i).lt a b) (by decide)
        (Finset.mem_filter.mpr ⟨by simp [s], by simpa [P] using ha⟩)
        (Finset.mem_filter.mpr ⟨by simp [s], by simpa [P] using hb⟩); omega
    · have := hcard2 1 2 (s.filter fun i ↦ (P i).lt a b) (by decide)
        (Finset.mem_filter.mpr ⟨by simp [s], by simpa [P] using ha⟩)
        (Finset.mem_filter.mpr ⟨by simp [s], by simpa [P] using hb⟩); omega
  exact strictMajorityRel_asymm s P (htrans.trans x y z
    (hmaj x y (Or.inr (Or.inl ⟨h₁.1, h₃.2⟩))) (hmaj y z (Or.inl ⟨h₁.2, h₂.1⟩)))
    (hmaj z x (Or.inr (Or.inr ⟨h₂.2, h₃.1⟩)))

private theorem not_hasNever_implies_three_cycles {D : Set (LinearOrdering α)}
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hNot : ¬HasNeverCondition D a b c) :
    ((∃ w₁ ∈ D, w₁.lt a b ∧ w₁.lt b c) ∧ (∃ w₂ ∈ D, w₂.lt b c ∧ w₂.lt c a) ∧
        (∃ w₃ ∈ D, w₃.lt c a ∧ w₃.lt a b)) ∨
      ((∃ w₁ ∈ D, w₁.lt a c ∧ w₁.lt c b) ∧ (∃ w₂ ∈ D, w₂.lt c b ∧ w₂.lt b a) ∧
        (∃ w₃ ∈ D, w₃.lt b a ∧ w₃.lt a c)) := by
  have hreal : ∀ x ∈ ({a, b, c} : Set α), ∀ k : RankPos, ∃ w ∈ D, AtTripleRank w x a b c k := by
    intro x hx k; by_contra hnone; push Not at hnone
    exact hNot ((hasNeverCondition_def D a b c).mpr ⟨x, hx, k, fun w hw ↦ hnone w hw⟩)
  have hbranch : ∀ {x y z : α}, x ∈ ({a, b, c} : Set α) → y ∈ ({a, b, c} : Set α) →
      z ∈ ({a, b, c} : Set α) → x ≠ y → x ≠ z → y ≠ z →
      (¬∃ w ∈ D, w.lt x y ∧ w.lt y z) →
      (∃ w₁ ∈ D, w₁.lt x z ∧ w₁.lt z y) ∧ (∃ w₂ ∈ D, w₂.lt z y ∧ w₂.lt y x) ∧
        (∃ w₃ ∈ D, w₃.lt y x ∧ w₃.lt x z) := by
    intro x y z hx hy hz hxy hxz hyz hno
    obtain ⟨w₁, hw₁, h1⟩ := hreal x hx .first
    obtain ⟨w₂, hw₂, h2⟩ := hreal y hy .second
    obtain ⟨w₃, hw₃, h3⟩ := hreal z hz .third
    rw [atTripleRank_first_iff] at h1
    rw [atTripleRank_second_iff] at h2
    rw [atTripleRank_third_iff] at h3
    rcases h2 with ⟨_, u, hu, v, hv, hux, hvx, huv, huw, hwv⟩
    have hu_eq := (mem_triple_three_distinct hy hx hz hxy hyz.symm hxz hu).resolve_left hux
    have hv_eq := (mem_triple_three_distinct hy hx hz hxy hyz.symm hxz hv).resolve_left hvx
    refine ⟨⟨w₁, hw₁, h1.2 z hz hxz.symm, (w₁.lt_or_gt_of_ne hyz).elim
      (fun h ↦ False.elim (hno ⟨w₁, hw₁, h1.2 y hy hxy.symm, h⟩)) id⟩,
      ⟨w₂, hw₂, ?_, ?_⟩,
      ⟨w₃, hw₃, (w₃.lt_or_gt_of_ne hxy).elim
        (fun h ↦ False.elim (hno ⟨w₃, hw₃, h, h3.2 y hy hyz⟩)) id, h3.2 x hx hxz⟩⟩
    · rcases hu_eq with rfl | rfl
      · rcases hv_eq with rfl | rfl
        · exact absurd rfl huv
        · exact False.elim (hno ⟨w₂, hw₂, huw, hwv⟩)
      · exact huw
    · rcases hv_eq with rfl | rfl
      · exact hwv
      · rcases hu_eq with rfl | rfl
        · exact False.elim (hno ⟨w₂, hw₂, huw, hwv⟩)
        · exact absurd rfl huv
  by_cases h_abc : ∃ w ∈ D, w.lt a b ∧ w.lt b c
  · by_cases h_bca : ∃ w ∈ D, w.lt b c ∧ w.lt c a
    · by_cases h_cab : ∃ w ∈ D, w.lt c a ∧ w.lt a b
      · exact Or.inl ⟨h_abc, h_bca, h_cab⟩
      · obtain ⟨hcba, hbac, hacb⟩ :=
          hbranch (by simp) (by simp) (by simp) hac.symm hbc.symm hab h_cab
        exact Or.inr ⟨hacb, hcba, hbac⟩
    · obtain ⟨hbac, hacb, hcba⟩ :=
        hbranch (by simp) (by simp) (by simp) hbc hab.symm hac.symm h_bca
      exact Or.inr ⟨hacb, hcba, hbac⟩
  · exact Or.inr (hbranch (by simp) (by simp) (by simp) hab hac hbc h_abc)

/-- **Sen's Value Restriction Theorem**: `D` is a Condorcet domain iff every distinct triple
satisfies at least one never-condition in `D`. -/
theorem isCondorcet_iff_forall_hasNeverCondition {D : Set (LinearOrdering α)} :
    IsCondorcet D ↔
      ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → HasNeverCondition D a b c := by
  refine ⟨?_, condorcet_of_hasNever⟩
  intro hD a b c hab hac hbc; by_contra hNot
  rcases not_hasNever_implies_three_cycles hab hac hbc hNot with
    ⟨⟨w₁, hw₁, h₁⟩, ⟨w₂, hw₂, h₂⟩, ⟨w₃, hw₃, h₃⟩⟩ |
    ⟨⟨w₁, hw₁, h₁⟩, ⟨w₂, hw₂, h₂⟩, ⟨w₃, hw₃, h₃⟩⟩ <;>
  exact three_voter_cycle_absurd hD hw₁ hw₂ hw₃ h₁ h₂ h₃

/-- Condorcet domains are downward closed under subset inclusion. -/
theorem IsCondorcet.mono {D₁ D₂ : Set (LinearOrdering α)} (hsub : D₁ ⊆ D₂)
    (hD : IsCondorcet D₂) : IsCondorcet D₁ :=
  fun s P hs hP ↦ hD s P hs fun i hi ↦ hsub (hP i hi)

/-- Transport along an equivalence preserves Condorcet domains. -/
theorem isCondorcet_image_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) :
    IsCondorcet (LinearOrdering.map e '' D) ↔ IsCondorcet D := by
  rw [isCondorcet_iff_forall_hasNeverCondition, isCondorcet_iff_forall_hasNeverCondition]
  refine ⟨fun h a b c hab hac hbc ↦ ?_, fun h a b c hab hac hbc ↦ ?_⟩
  · have he := h (e a) (e b) (e c) (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)
    rw [hasNeverCondition_map_iff] at he; simpa using he
  · rw [hasNeverCondition_map_iff]
    exact h (e.symm a) (e.symm b) (e.symm c) (e.symm.injective.ne hab)
      (e.symm.injective.ne hac) (e.symm.injective.ne hbc)

/-- Image of a Condorcet domain under an equivalence is a Condorcet domain. -/
theorem IsCondorcet.image_map {D : Set (LinearOrdering α)} (hD : IsCondorcet D) (e : α ≃ β) :
    IsCondorcet (LinearOrdering.map e '' D) := (isCondorcet_image_map_iff e D).mpr hD

/-- Reversing every ordering in a Condorcet domain yields a Condorcet domain. -/
theorem isCondorcet_image_reverse_iff (D : Set (LinearOrdering α)) :
    IsCondorcet (LinearOrdering.reverse '' D) ↔ IsCondorcet D := by
  rw [isCondorcet_iff_forall_hasNeverCondition, isCondorcet_iff_forall_hasNeverCondition]
  simp only [hasNeverCondition_reverse_iff]

/-- Image of a Condorcet domain under reversal is a Condorcet domain. -/
theorem IsCondorcet.image_reverse {D : Set (LinearOrdering α)} (hD : IsCondorcet D) :
    IsCondorcet (LinearOrdering.reverse '' D) := (isCondorcet_image_reverse_iff D).mpr hD

/-- Restrict every linear ordering in `D` to a subset `S : Set α`. -/
def restrictSet (S : Set α) (D : Set (LinearOrdering α)) : Set (LinearOrdering S) :=
  LinearOrdering.restrict S '' D

/-- Definitional unfolding of `restrictSet`. -/
theorem restrictSet_def (S : Set α) (D : Set (LinearOrdering α)) :
    restrictSet S D = LinearOrdering.restrict S '' D := by
  unfold restrictSet; rfl

/-- Membership characterization for `restrictSet`. -/
@[simp]
theorem mem_restrictSet (S : Set α) (D : Set (LinearOrdering α)) (u : LinearOrdering S) :
    u ∈ restrictSet S D ↔ ∃ w ∈ D, w.restrict S = u := by
  rw [restrictSet_def]; rfl

/-- Delete a single alternative `a : α` from every linear ordering in `D`. -/
def eraseAlt (a : α) (D : Set (LinearOrdering α)) : Set (LinearOrdering {x : α // x ≠ a}) :=
  LinearOrdering.erase a '' D

/-- Definitional unfolding of `eraseAlt`. -/
theorem eraseAlt_def (a : α) (D : Set (LinearOrdering α)) :
    eraseAlt a D = LinearOrdering.erase a '' D := by
  unfold eraseAlt; rfl

/-- Membership characterization for `eraseAlt`. -/
@[simp]
theorem mem_eraseAlt (a : α) (D : Set (LinearOrdering α)) (u : LinearOrdering {x : α // x ≠ a}) :
    u ∈ eraseAlt a D ↔ ∃ w ∈ D, w.erase a = u := by
  rw [eraseAlt_def]; rfl

/-- Restricting a Condorcet domain to any subset yields a Condorcet domain. -/
theorem IsCondorcet.restrictSet {D : Set (LinearOrdering α)} (hD : IsCondorcet D) (S : Set α) :
    IsCondorcet (restrictSet S D) := by
  rw [isCondorcet_iff_forall_hasNeverCondition] at hD ⊢
  intro a b c hab hac hbc
  obtain ⟨x, hx, k, hk⟩ := hD a.val b.val c.val (Subtype.coe_ne_coe.mpr hab)
    (Subtype.coe_ne_coe.mpr hac) (Subtype.coe_ne_coe.mpr hbc)
  have hxS : ∃ x' ∈ ({a, b, c} : Set S), x'.val = x := by
    rcases hx with rfl | rfl | rfl <;> [exact ⟨a, by simp, rfl⟩; exact ⟨b, by simp, rfl⟩;
      exact ⟨c, by simp, rfl⟩]
  rcases hxS with ⟨x', hx', rfl⟩
  rw [hasNeverCondition_def]
  refine ⟨x', hx', k, (satisfiesNever_def _ _ _ _ _ _).mpr fun u hu hat ↦ ?_⟩
  rcases (mem_restrictSet S D u).mp hu with ⟨w, hw, rfl⟩
  rw [atTripleRank_restrict_iff] at hat
  exact (satisfiesNever_def _ _ _ _ _ _).mp hk w hw hat

/-- Deleting an alternative from a Condorcet domain yields a Condorcet domain. -/
theorem IsCondorcet.eraseAlt {D : Set (LinearOrdering α)} (hD : IsCondorcet D) (a : α) :
    IsCondorcet (PaperLib.CondorcetDomain.eraseAlt a D) := by
  have heq : PaperLib.CondorcetDomain.eraseAlt a D =
      PaperLib.CondorcetDomain.restrictSet {x | x ≠ a} D := by
    ext u; rw [mem_eraseAlt, mem_restrictSet]
    have hre : ∀ w : LinearOrdering α, w.restrict {x | x ≠ a} = w.erase a := fun w ↦
      LinearOrdering.ext_lt fun x y ↦
        (LinearOrdering.restrict_lt {x | x ≠ a} w x y).trans (LinearOrdering.erase_lt a w x y).symm
    exact ⟨fun ⟨w, hw, hw'⟩ ↦ ⟨w, hw, (hre w).trans hw'⟩,
      fun ⟨w, hw, hw'⟩ ↦ ⟨w, hw, (hre w).symm.trans hw'⟩⟩
  rw [heq]
  exact hD.restrictSet {x | x ≠ a}

end SenValueRestriction

end PaperLib.CondorcetDomain

end
